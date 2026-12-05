module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Snellman, "Hilbert functions over the
   exterior algebra and f-vectors in higher rank I: Amata-Crupi monomial modules, Kozlov
   polytopes, and r-vectors of simplicial complexes", arXiv:2609.23605,
   https://arxiv.org/abs/2609.23605. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_23605.ExtremalRegimes

/-!
# The Kozlov Extremal Matrix and Six-Case Analysis at Rank Two

Formalization of Section 9.3 and Appendices A.4–A.6 of `arXiv:2609.23605`
(`exterior-convex_article1_latest.tex`):

1. **Notation and binomial-ratio monotonicity (`sec-app-koznot`, `lem-binomial-ratio`)**:
   shared-block coordinate ratio `legRatio`, 1-based binomial ratio `kozlovBinomialRatio`,
   shared-block partial sums `sharedFirstSum` ($Q_{t'}$) and `sharedSecondSum` ($P_{j'}$),
   and positivity plus strict antitone monotonicity of `kozlovBinomialRatio` and
   `legRatio (kozlovVec n)` across `1, ..., m + 1`.
2. **Free shaping (`lem-shape`)**: `free_shaping_strict_max`.
3. **Six-case classification (`sec-app-cases`)**:
   - `prop_row_below` (`prop-row-below`): rows stopping inside the first private block (`i < d`),
   - `prop_col_beyond` (`prop-col-beyond`): columns reaching the second private block
     (`n - d ≤ j`),
   - `prop_diagonal` (`prop-diagonal`): the overlap diagonal (`i = d + j`),
   - `prop_adjacent` (`prop-adjacent`): the two adjacent diagonals (`j = t ± 1` inside the
     overlap),
   - `prop_below_diagonal` (`prop-below-diagonal`): strictly below the diagonal (`j < t`) via
     Abel summation by parts,
   - `prop_gapK` (`prop-gapK`): gap at least two (`t + 2 ≤ j < n - d`) via the explicit midpoint
     functional `gapKWeights` with parameter `gapKDelta` and $\pm 1$ on the private blocks.
4. **Main theorem, vertex count, comparison, and worked example (`thm-kozlov-matrix`,
   `rem-regimes-dependence`, `ex-gapK`)**:
   `thm_kozlov_matrix`, `extremalMatrixEntry_kozlovVec_eq_zero_iff`,
   `ncard_extremePoints_kozlovVec`, `ncard_extremePoints_kozlovVec_sub_onesVec`, and `ex_gapK`.

All results are proved under standard Lean axioms.

## Main declarations

- `legRatio`, `kozlovBinomialRatio`, `sharedFirstSum`, `sharedSecondSum`
- `legRatio_kozlovVec`, `kozlovBinomialRatio_pos_iff`, `kozlovBinomialRatio_strict_anti`,
  `legRatio_kozlovVec_strict_anti`
- `free_shaping_strict_max`
- `prop_row_below`, `prop_col_beyond`, `prop_diagonal`, `prop_adjacent`, `prop_below_diagonal`,
  `gapKDelta`, `gapKWeights`, `prop_gapK`
- `thm_kozlov_matrix`, `extremalMatrixEntry_kozlovVec_eq_zero_iff`,
  `ncard_extremePoints_kozlovVec`, `ncard_extremePoints_kozlovVec_eq_onesVec_add`,
  `ncard_extremePoints_kozlovVec_sub_onesVec`, `ex_gapK`

## Formalization Notes

None.
-/

public section

open Set Finset

namespace Papers.arxiv_2609_23605

/-! ### 1. Notation and Binomial Ratio Monotonicity (`sec-app-koznot`, `lem-binomial-ratio`) -/

section KozlovNotation

/-- Shared-block coordinate ratio $\rho_s = a_{d+s}/a_s$ for `d + s < n`, and `0` beyond the
shared block (`eq:digraph`). -/
noncomputable def legRatio {n : ℕ} (a : Fin n → ℝ) (d : ℕ) (s : Fin n) : ℝ :=
  if h : d + s.val < n then a ⟨d + s.val, h⟩ / a s else 0

theorem legRatio_def {n : ℕ} (a : Fin n → ℝ) (d : ℕ) (s : Fin n) :
    legRatio a d s = if h : d + s.val < n then a ⟨d + s.val, h⟩ / a s else 0 := by
  unfold legRatio; rfl

theorem legRatio_of_lt {n : ℕ} (a : Fin n → ℝ) (d : ℕ) (s : Fin n) (h : d + s.val < n) :
    legRatio a d s = a ⟨d + s.val, h⟩ / a s := by rw [legRatio_def, dite_eq_left h]

theorem legRatio_of_ge {n : ℕ} (a : Fin n → ℝ) (d : ℕ) (s : Fin n) (h : n ≤ d + s.val) :
    legRatio a d s = 0 := by rw [legRatio_def, dite_eq_right (Nat.not_lt.mpr h)]

theorem legRatio_pos {n : ℕ} {a : Fin n → ℝ} (ha : ∀ k : Fin n, 0 < a k) {d : ℕ} {s : Fin n}
    (h : d + s.val < n) : 0 < legRatio a d s := by
  rw [legRatio_of_lt a d s h]; exact div_pos (ha _) (ha _)

theorem mul_legRatio {n : ℕ} {a : Fin n → ℝ} {d : ℕ} {s : Fin n} (ha : a s ≠ 0)
    (h : d + s.val < n) : a s * legRatio a d s = a ⟨d + s.val, h⟩ := by
  rw [legRatio_of_lt a d s h, mul_div_cancel₀ _ ha]

/-- The 1-based binomial ratio $\binom{n}{d+j} / \binom{n}{j}$ (`lem-binomial-ratio`), with
`n.choose s = 0` for `s > n`. -/
noncomputable def kozlovBinomialRatio (n d j : ℕ) : ℝ :=
  (n.choose (d + j) : ℝ) / (n.choose j : ℝ)

theorem kozlovBinomialRatio_def (n d j : ℕ) :
    kozlovBinomialRatio n d j = (n.choose (d + j) : ℝ) / (n.choose j : ℝ) := by
  unfold kozlovBinomialRatio; rfl

/-- For the Kozlov vector `kozlovVec n`, `legRatio` agrees with `kozlovBinomialRatio` at
1-based index `s.val + 1`. -/
theorem legRatio_kozlovVec {n : ℕ} (d : ℕ) (s : Fin n) :
    legRatio (kozlovVec n) d s = kozlovBinomialRatio n d (s.val + 1) := by
  rw [legRatio_def, kozlovBinomialRatio_def]
  split_ifs with h
  · simp only [kozlovVec_apply, Nat.add_assoc]
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_div]

/-- Lemma `lem-binomial-ratio`(1) (vanishing beyond `m = n - d`): `kozlovBinomialRatio n d j = 0`
whenever `n < d + j`. -/
theorem kozlovBinomialRatio_eq_zero_of_lt {n d j : ℕ} (h : n < d + j) :
    kozlovBinomialRatio n d j = 0 := by
  rw [kozlovBinomialRatio_def, Nat.choose_eq_zero_of_lt h, Nat.cast_zero, zero_div]

/-- Lemma `lem-binomial-ratio`(1) (positivity): for `j ≤ n`, `0 < kozlovBinomialRatio n d j` iff
`d + j ≤ n`. -/
theorem kozlovBinomialRatio_pos_iff {n d j : ℕ} (hjn : j ≤ n) :
    0 < kozlovBinomialRatio n d j ↔ d + j ≤ n := by
  rw [kozlovBinomialRatio_def]
  have hden : (0 : ℝ) < (n.choose j : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hjn)
  rw [div_pos_iff_of_pos_right hden, Nat.cast_pos]
  exact ⟨fun h ↦ Nat.le_of_not_lt fun hlt ↦ (Nat.choose_eq_zero_of_lt hlt ▸ h).false,
    Nat.choose_pos⟩

/-- Lemma `lem-binomial-ratio`(1) in `j ≤ n - d` form for `1 ≤ j ≤ n`. -/
theorem kozlovBinomialRatio_pos_iff_le_sub {n d j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    0 < kozlovBinomialRatio n d j ↔ j ≤ n - d := by
  rw [kozlovBinomialRatio_pos_iff hjn]; omega

/-- Lemma `lem-binomial-ratio`(2): for `1 ≤ d` and `d + j ≤ n` (including the endpoint `d + j = n`
where the next ratio vanishes), `kozlovBinomialRatio n d (j + 1) < kozlovBinomialRatio n d j`. -/
theorem kozlovBinomialRatio_strict_anti {n d j : ℕ} (hd : 1 ≤ d) (hdj : d + j ≤ n) :
    kozlovBinomialRatio n d (j + 1) < kozlovBinomialRatio n d j := by
  rw [kozlovBinomialRatio_def, kozlovBinomialRatio_def]
  have hjn : j ≤ n := by omega
  have hc1 : (0 : ℝ) < (n.choose j : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hjn)
  have hc2 : (0 : ℝ) < (n.choose (j + 1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  rw [div_lt_div_iff₀ hc2 hc1, show d + (j + 1) = d + j + 1 by omega]
  suffices hnat : n.choose (d + j + 1) * n.choose j < n.choose (d + j) * n.choose (j + 1) by
    exact_mod_cast hnat
  refine Nat.lt_of_mul_lt_mul_right (a := (d + j + 1) * (j + 1)) ?_
  have hrec1 := Nat.choose_succ_right_eq n (d + j)
  have hrec2 := Nat.choose_succ_right_eq n j
  have hL : n.choose (d + j + 1) * n.choose j * ((d + j + 1) * (j + 1)) =
      n.choose (d + j) * n.choose j * ((n - (d + j)) * (j + 1)) := by
    calc _ = (n.choose (d + j + 1) * (d + j + 1)) * (n.choose j * (j + 1)) := by ring
      _ = (n.choose (d + j) * (n - (d + j))) * (n.choose j * (j + 1)) := by rw [hrec1]
      _ = _ := by ring
  have hR : n.choose (d + j) * n.choose (j + 1) * ((d + j + 1) * (j + 1)) =
      n.choose (d + j) * n.choose j * ((d + j + 1) * (n - j)) := by
    calc _ = (n.choose (d + j) * (d + j + 1)) * (n.choose (j + 1) * (j + 1)) := by ring
      _ = (n.choose (d + j) * (d + j + 1)) * (n.choose j * (n - j)) := by rw [hrec2]
      _ = _ := by ring
  rw [hL, hR]
  have hlt : (n - (d + j)) * (j + 1) < (d + j + 1) * (n - j) := by zify [hdj, hjn]; nlinarith
  exact Nat.mul_lt_mul_of_pos_left hlt (Nat.mul_pos (Nat.choose_pos hdj) (Nat.choose_pos hjn))

/-- Strict antitone monotonicity of `legRatio (kozlovVec n) d` whenever the smaller index lies in
the shared block (`lem-binomial-ratio`). -/
theorem legRatio_kozlovVec_strict_anti {n d : ℕ} (hd : 1 ≤ d) {s₁ s₂ : Fin n} (hlt : s₁ < s₂)
    (hs₁ : d + s₁.val < n) : legRatio (kozlovVec n) d s₂ < legRatio (kozlovVec n) d s₁ := by
  rw [legRatio_kozlovVec, legRatio_kozlovVec]
  by_cases hs₂ : d + s₂.val < n
  · have hstep : ∀ k : ℕ, s₁.val + k + 1 ≤ s₂.val →
        kozlovBinomialRatio n d (s₁.val + k + 2) < kozlovBinomialRatio n d (s₁.val + 1) := by
      intro k; induction k with
      | zero => intro hk; exact kozlovBinomialRatio_strict_anti hd (by omega)
      | succ k ih =>
        intro hk
        exact (kozlovBinomialRatio_strict_anti hd (by omega)).trans (ih (by omega))
    have hlt' := Fin.lt_def.mp hlt
    rw [show s₂.val + 1 = s₁.val + (s₂.val - s₁.val - 1) + 2 by omega]
    exact hstep (s₂.val - s₁.val - 1) (by omega)
  · rw [kozlovBinomialRatio_eq_zero_of_lt (by omega)]
    exact (kozlovBinomialRatio_pos_iff (by omega)).mpr (by omega)

/-- Shared-block contribution $Q_{t'}$ to the first summand (`eq:PQ`). -/
noncomputable def sharedFirstSum {n : ℕ} (a : Fin n → ℝ) (d : ℕ) (φ : Fin (n + d) → ℝ)
    (t' : ℕ) : ℝ :=
  ∑ s ∈ Finset.range t', if h : d + s < n then φ ⟨d + s, by omega⟩ * a ⟨d + s, h⟩ else 0

theorem sharedFirstSum_def {n : ℕ} (a : Fin n → ℝ) (d : ℕ) (φ : Fin (n + d) → ℝ) (t' : ℕ) :
    sharedFirstSum a d φ t' =
      ∑ s ∈ Finset.range t', if h : d + s < n then φ ⟨d + s, by omega⟩ * a ⟨d + s, h⟩ else 0 := by
  unfold sharedFirstSum; rfl

@[simp] theorem sharedFirstSum_zero {n : ℕ} (a : Fin n → ℝ) (d : ℕ) (φ : Fin (n + d) → ℝ) :
    sharedFirstSum a d φ 0 = 0 := by rw [sharedFirstSum_def, Finset.sum_range_zero]

theorem sharedFirstSum_succ_of_lt {n : ℕ} (a : Fin n → ℝ) (d : ℕ) (φ : Fin (n + d) → ℝ)
    {t' : ℕ} (h : d + t' < n) :
    sharedFirstSum a d φ (t' + 1) =
      sharedFirstSum a d φ t' + φ ⟨d + t', by omega⟩ * a ⟨d + t', h⟩ := by
  rw [sharedFirstSum_def, sharedFirstSum_def, Finset.sum_range_succ, dite_eq_left h]

/-- Shared-block contribution $P_{j'}$ to the second summand (`eq:PQ`). -/
noncomputable def sharedSecondSum {n : ℕ} (a : Fin n → ℝ) (d : ℕ) (φ : Fin (n + d) → ℝ)
    (j' : ℕ) : ℝ :=
  ∑ s ∈ Finset.range j', if h : d + s < n then φ ⟨d + s, by omega⟩ * a ⟨s, by omega⟩ else 0

theorem sharedSecondSum_def {n : ℕ} (a : Fin n → ℝ) (d : ℕ) (φ : Fin (n + d) → ℝ) (j' : ℕ) :
    sharedSecondSum a d φ j' =
      ∑ s ∈ Finset.range j', if h : d + s < n then φ ⟨d + s, by omega⟩ * a ⟨s, by omega⟩ else 0 :=
  by unfold sharedSecondSum; rfl

@[simp] theorem sharedSecondSum_zero {n : ℕ} (a : Fin n → ℝ) (d : ℕ) (φ : Fin (n + d) → ℝ) :
    sharedSecondSum a d φ 0 = 0 := by rw [sharedSecondSum_def, Finset.sum_range_zero]

theorem sharedSecondSum_succ_of_lt {n : ℕ} (a : Fin n → ℝ) (d : ℕ) (φ : Fin (n + d) → ℝ)
    {j' : ℕ} (h : d + j' < n) :
    sharedSecondSum a d φ (j' + 1) =
      sharedSecondSum a d φ j' + φ ⟨d + j', by omega⟩ * a ⟨j', by omega⟩ := by
  rw [sharedSecondSum_def, sharedSecondSum_def, Finset.sum_range_succ, dite_eq_left h]

end KozlovNotation

/-! ### 2. Lemma `lem-shape`: Free Shaping of One Summand -/

section FreeShaping

/-- Lemma `lem-shape` (free shaping of one summand): for positive weights `w`, target index `p`,
and arbitrary first coefficient `ψ₀`, the sign pattern `ψ 0 = ψ₀`, `ψ s = 1` for `0 < s ≤ p`, and
`ψ s = -1` for `p < s` strictly maximizes `∑ s ∈ Finset.Iic p', ψ s * w s` uniquely at
`p' = p`. -/
theorem free_shaping_strict_max {n : ℕ} {w : Fin n → ℝ} (hw : ∀ s : Fin n, 0 < w s) (p : Fin n)
    (ψ₀ : ℝ) :
    let ψ : Fin n → ℝ := fun s ↦ if s.val = 0 then ψ₀ else if s ≤ p then 1 else -1
    ∀ p' : Fin n, p' ≠ p →
      ∑ s ∈ Finset.Iic p', ψ s * w s < ∑ s ∈ Finset.Iic p, ψ s * w s := by
  intro ψ p' hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · rw [← Finset.sum_sdiff (Finset.Iic_subset_Iic.mpr hlt.le)]
    have hpos : 0 < ∑ s ∈ Finset.Iic p \ Finset.Iic p', ψ s * w s :=
      Finset.sum_pos (fun s hs ↦ by
        have hsp : s ≤ p := Finset.mem_Iic.mp (Finset.mem_sdiff.mp hs).1
        have hns : ¬ s ≤ p' := fun h ↦ (Finset.mem_sdiff.mp hs).2 (Finset.mem_Iic.mpr h)
        have hs0 : s.val ≠ 0 := by have := Fin.not_le.mp hns; omega
        simp only [ψ, hs0, ite_false, hsp, ite_true, one_mul]; exact hw s)
        ⟨p, Finset.mem_sdiff.mpr ⟨Finset.mem_Iic.mpr le_rfl,
          fun h ↦ hlt.not_ge (Finset.mem_Iic.mp h)⟩⟩
    linarith
  · rw [← Finset.sum_sdiff (Finset.Iic_subset_Iic.mpr hlt.le)]
    have hneg : ∑ s ∈ Finset.Iic p' \ Finset.Iic p, ψ s * w s < 0 :=
      Finset.sum_neg (fun s hs ↦ by
        have hns : ¬ s ≤ p := fun h ↦ (Finset.mem_sdiff.mp hs).2 (Finset.mem_Iic.mpr h)
        have hs0 : s.val ≠ 0 := by have := Fin.not_le.mp hns; omega
        simp only [ψ, hs0, ite_false, hns, ite_false, neg_mul, one_mul, Left.neg_neg_iff]
        exact hw s)
        ⟨p', Finset.mem_sdiff.mpr ⟨Finset.mem_Iic.mpr le_rfl,
          fun h ↦ hlt.not_ge (Finset.mem_Iic.mp h)⟩⟩
    linarith

end FreeShaping

/-! ### 3. Appendix A.5: The Six Cases (`sec-app-cases`) -/

section SixCases

private lemma sum_Iic_sub_Iic_of_succ {n : ℕ} (f : Fin n → ℝ) {p q : Fin n}
    (hpq : p.val + 1 = q.val) :
    (∑ k ∈ Finset.Iic q, f k) - (∑ k ∈ Finset.Iic p, f k) = f q := by
  have hins : Finset.Iic q = insert q (Finset.Iic p) := by
    ext k; simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_def, Fin.ext_iff]; omega
  have hnot : q ∉ Finset.Iic p := by simp only [Finset.mem_Iic, Fin.le_def]; omega
  rw [hins, Finset.sum_insert hnot]; ring

private lemma abel_summation_by_parts (u v : ℕ → ℝ) :
    ∀ m : ℕ,
      ∑ r ∈ Finset.range (m + 1), u r * v r =
        (∑ r ∈ Finset.range (m + 1), u r) * v m +
          ∑ s ∈ Finset.range m, (∑ r ∈ Finset.range (s + 1), u r) * (v s - v (s + 1))
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_range_succ, abel_summation_by_parts u v m,
      Finset.sum_range_succ (fun s ↦ (∑ r ∈ Finset.range (s + 1), u r) * (v s - v (s + 1))),
      Finset.sum_range_succ u (m + 1)]
    ring

private lemma sum_Iic_sdiff_eq_sum_range {n : ℕ} (f : Fin n → ℝ) {p q : Fin n} (hpq : p < q) :
    (∑ k ∈ Finset.Iic q, f k) - (∑ k ∈ Finset.Iic p, f k) =
      ∑ r ∈ Finset.range (q.val - p.val),
        if hr : p.val + 1 + r < n then f ⟨p.val + 1 + r, hr⟩ else 0 := by
  rw [← Finset.sum_sdiff (Finset.Iic_subset_Iic.mpr hpq.le), add_sub_cancel_right]
  refine Finset.sum_bij (fun k _ ↦ k.val - p.val - 1) (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ heq ↦ ?_)
    (fun r hr ↦ ?_) (fun k hk ↦ ?_)
  · have h1 := Fin.le_def.mp (Finset.mem_Iic.mp (Finset.mem_sdiff.mp hk).1)
    have h2 := Fin.not_le.mp fun h ↦ (Finset.mem_sdiff.mp hk).2 (Finset.mem_Iic.mpr h)
    simp only [Finset.mem_range]; omega
  · have h1 := Fin.not_le.mp fun h ↦ (Finset.mem_sdiff.mp hk₁).2 (Finset.mem_Iic.mpr h)
    have h2 := Fin.not_le.mp fun h ↦ (Finset.mem_sdiff.mp hk₂).2 (Finset.mem_Iic.mpr h)
    exact Fin.ext (by omega)
  · have hr' := Finset.mem_range.mp hr
    refine ⟨⟨p.val + 1 + r, by omega⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_Iic.mpr
      (Fin.le_def.mpr (by dsimp only; omega)),
      fun h ↦ by have := Fin.le_def.mp (Finset.mem_Iic.mp h); dsimp only at this; omega⟩,
      by dsimp only; omega⟩
  · have h2 := Fin.not_le.mp fun h ↦ (Finset.mem_sdiff.mp hk).2 (Finset.mem_Iic.mpr h)
    rw [dite_eq_left (by omega)]
    exact congrArg f (Fin.ext (by dsimp only; omega))

private lemma shaping_one_eq_ite {n : ℕ} (p k : Fin n) :
    (if k.val = 0 then (1 : ℝ) else if k ≤ p then 1 else -1) = if k ≤ p then 1 else -1 := by
  by_cases hk : k ≤ p
  · simp [hk]
  · have hk0 : k.val ≠ 0 := fun h0 ↦ hk (Fin.le_def.mpr (by omega))
    simp [hk, hk0]

/-- Proposition `prop-row-below` (rows stopping inside the first private block): for any positive
leg vector `a`, `d ≤ n - 1`, and `i.val < d`, `(i, j)` gives an extreme point of `RA(a; 0, d)`. -/
theorem prop_row_below {n d : ℕ} {a : Fin n → ℝ} (ha : ∀ k : Fin n, 0 < a k)
    (hd : d ≤ n - 1) (i j : Fin n) (hi : i.val < d) : extremalMatrix a d i j := by
  rw [extremalMatrix_iff_exists_weights (fun k _ ↦ (ha k).ne')]
  have hdn : d < n := by have := i.isLt; omega
  let kd : Fin n := ⟨d - 1, by omega⟩
  let dFin : Fin n := ⟨d, hdn⟩
  let S : ℝ := ∑ k : Fin n, a k
  let M : ℝ := (S + 1) / a dFin
  let ψ : Fin n → ℝ := fun s ↦ if s.val = 0 then -M else if s ≤ j then 1 else -1
  let φ : Fin (n + d) → ℝ := fun c ↦
    if c.val < d then (if c.val ≤ i.val then 1 else -1) else ψ ⟨c.val - d, by omega⟩
  refine ⟨φ, fun i' hi' ↦ ?_, fun j' hj' ↦ ?_⟩
  · have h_below : ∀ r : Fin n, r.val < d → r ≠ i →
        ∑ k ∈ Finset.Iic r, φ ⟨k.val, by omega⟩ * a k <
          ∑ k ∈ Finset.Iic i, φ ⟨k.val, by omega⟩ * a k := by
      intro r hr hrne
      have hsub : ∀ p : Fin n, p.val < d →
          ∑ k ∈ Finset.Iic p, φ ⟨k.val, by omega⟩ * a k =
            ∑ k ∈ Finset.Iic p, (if k.val = 0 then 1 else if k ≤ i then 1 else -1) * a k := by
        intro p hp; refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkp : k.val < d := lt_of_le_of_lt (Fin.le_def.mp (Finset.mem_Iic.mp hk)) hp
        rw [shaping_one_eq_ite]; simp only [φ, hkp, ite_true, Fin.le_def]
      rw [hsub r hr, hsub i hi]; exact free_shaping_strict_max ha i 1 r hrne
    by_cases hi'd : i'.val < d
    · exact h_below i' hi'd hi'
    · have hkd_le : ∑ k ∈ Finset.Iic kd, φ ⟨k.val, by omega⟩ * a k ≤
          ∑ k ∈ Finset.Iic i, φ ⟨k.val, by omega⟩ * a k := by
        by_cases hikd : kd = i
        · rw [hikd]
        · exact (h_below kd (by dsimp [kd]; omega) hikd).le
      have hkdi' : kd ≤ i' := Fin.le_def.mpr (by dsimp [kd]; omega)
      rw [← Finset.sum_sdiff (Finset.Iic_subset_Iic.mpr hkdi')]
      have hdmem : dFin ∈ Finset.Iic i' \ Finset.Iic kd :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_Iic.mpr (Fin.le_def.mpr (by dsimp [dFin]; omega)),
          fun h ↦ by have := Fin.le_def.mp (Finset.mem_Iic.mp h); dsimp [dFin, kd] at this; omega⟩
      rw [← Finset.add_sum_erase _ _ hdmem]
      have hdterm : φ ⟨dFin.val, by omega⟩ * a dFin = -(S + 1) := by
        have hnotlt : ¬ dFin.val < d := by dsimp [dFin]; omega
        have hsub0 : dFin.val - d = 0 := by dsimp [dFin]; omega
        simp only [φ, hnotlt, ite_false, ψ, hsub0, ite_true, M, neg_mul,
          div_mul_cancel₀ _ (ha dFin).ne']
      have hrest : ∑ k ∈ (Finset.Iic i' \ Finset.Iic kd).erase dFin,
          φ ⟨k.val, by omega⟩ * a k ≤ S := by
        calc _ ≤ ∑ k ∈ (Finset.Iic i' \ Finset.Iic kd).erase dFin, a k := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              have hkne : k ≠ dFin := (Finset.mem_erase.mp hk).1
              have h1 := Fin.lt_def.mp (Fin.not_le.mp fun h ↦
                (Finset.mem_sdiff.mp (Finset.mem_erase.mp hk).2).2 (Finset.mem_Iic.mpr h))
              have h2 : k.val ≠ d := fun h ↦ hkne (Fin.ext (by dsimp [dFin]; exact h))
              dsimp only [kd] at h1
              have hnotlt : ¬ k.val < d := by omega
              have hnz : k.val - d ≠ 0 := by omega
              simp only [φ, hnotlt, ite_false, ψ, hnz, ite_false]; split_ifs <;> linarith [ha k]
          _ ≤ ∑ k : Fin n, a k := Finset.sum_le_univ_sum_of_nonneg fun k ↦ (ha k).le
      linarith
  · have hsimp : ∀ r : Fin n, ∑ k ∈ Finset.Iic r, φ ⟨d + k.val, by omega⟩ * a k =
        ∑ k ∈ Finset.Iic r, ψ k * a k := fun _ ↦ Finset.sum_congr rfl fun k _ ↦ by
      have hnotlt : ¬ d + k.val < d := by omega
      simp only [φ, hnotlt, ite_false]; congr 2; exact Fin.ext (by dsimp only; omega)
    rw [hsimp j', hsimp j]; exact free_shaping_strict_max ha j (-M) j' hj'

/-- Corollary of `prop_row_below` in `0`/`1` entry form. -/
theorem extremalMatrixEntry_row_below {n d : ℕ} {a : Fin n → ℝ} (ha : ∀ k : Fin n, 0 < a k)
    (hd : d ≤ n - 1) (i j : Fin n) (hi : i.val < d) : extremalMatrixEntry a d i j = 1 :=
  (extremalMatrixEntry_eq_one_iff a d i j).mpr (prop_row_below ha hd i j hi)

/-- Proposition `prop-col-beyond` (columns reaching the second private block): for any positive
leg vector `a` and `n - d ≤ j.val`, `(i, j)` gives an extreme point of `RA(a; 0, d)`. -/
theorem prop_col_beyond {n d : ℕ} {a : Fin n → ℝ} (ha : ∀ k : Fin n, 0 < a k)
    (i j : Fin n) (hj : n - d ≤ j.val) : extremalMatrix a d i j := by
  rw [extremalMatrix_iff_exists_weights (fun k _ ↦ (ha k).ne')]
  let ψ : Fin n → ℝ := fun k ↦ if k.val = 0 then 1 else if k ≤ i then 1 else -1
  let δ : ℝ := Finset.univ.inf' ⟨j, Finset.mem_univ j⟩ a
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff _).mpr fun k _ ↦ ha k
  have hδ_le : ∀ k : Fin n, δ ≤ a k := fun k ↦ Finset.inf'_le a (Finset.mem_univ k)
  let S : ℝ := ∑ k : Fin n, a k
  let Γ : ℝ := (2 * S + 1) / δ
  let φ : Fin (n + d) → ℝ := fun c ↦
    if hc : c.val < n then ψ ⟨c.val, hc⟩ else if c.val - d ≤ j.val then Γ else -Γ
  refine ⟨φ, fun i' hi' ↦ ?_, fun j' hj' ↦ ?_⟩
  · have hsimp : ∀ r : Fin n, ∑ k ∈ Finset.Iic r, φ ⟨k.val, by omega⟩ * a k =
        ∑ k ∈ Finset.Iic r, ψ k * a k := fun _ ↦ Finset.sum_congr rfl fun k _ ↦ by
      simp only [φ, k.isLt, dite_true]
    rw [hsimp i', hsimp i]; exact free_shaping_strict_max ha i 1 i' hi'
  · let P : Fin n → ℝ := fun r ↦
      ∑ k ∈ (Finset.Iic r).filter (fun k : Fin n ↦ d + k.val < n),
        (if hk : d + k.val < n then ψ ⟨d + k.val, hk⟩ * a k else 0)
    let C : Fin n → ℝ := fun r ↦
      ∑ k ∈ (Finset.Iic r).filter (fun k : Fin n ↦ ¬ d + k.val < n),
        (if k ≤ j then 1 else -1) * a k
    have hsplit : ∀ r : Fin n,
        ∑ k ∈ Finset.Iic r, φ ⟨d + k.val, by omega⟩ * a k = P r + Γ * C r := by
      intro r
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Iic r) (fun k : Fin n ↦ d + k.val < n)]
      congr 1
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        simp only [φ, (Finset.mem_filter.mp hk).2, dite_true]
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
        simp only [φ, (Finset.mem_filter.mp hk).2, dite_false, Nat.add_sub_cancel_left]
        change (if k ≤ j then Γ else -Γ) * a k = Γ * ((if k ≤ j then 1 else -1) * a k)
        split_ifs <;> ring
    have hP_abs : ∀ r : Fin n, |P r| ≤ S := fun r ↦
      (Finset.abs_sum_le_sum_abs _ _).trans <|
        (Finset.sum_le_sum fun k _ ↦ by
          split_ifs with hk
          · rw [abs_mul, abs_of_pos (ha k),
              show |ψ ⟨d + k.val, hk⟩| = 1 by simp only [ψ]; split_ifs <;> norm_num, one_mul]
          · simp [(ha k).le]).trans (Finset.sum_le_univ_sum_of_nonneg fun k ↦ (ha k).le)
    have hC_diff : δ ≤ C j - C j' := by
      rcases lt_or_gt_of_ne hj' with hlt | hlt
      · let T := (Finset.Iic j).filter (fun k : Fin n ↦ ¬ d + k.val < n) \
          (Finset.Iic j').filter (fun k : Fin n ↦ ¬ d + k.val < n)
        have hsub := Finset.filter_subset_filter (fun k : Fin n ↦ ¬ d + k.val < n)
          (Finset.Iic_subset_Iic.mpr hlt.le)
        have hjmem : j ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_Iic.mpr le_rfl, by omega⟩,
          fun h ↦ hlt.not_ge (Finset.mem_Iic.mp (Finset.mem_filter.mp h).1)⟩
        have hdiff : C j - C j' = ∑ k ∈ T, (if k ≤ j then 1 else -1) * a k := by
          dsimp only [C, T]; rw [← Finset.sum_sdiff hsub]; ring
        have hle := Finset.single_le_sum (f := fun k : Fin n ↦ (if k ≤ j then 1 else -1) * a k)
          (fun k hk ↦ by
            have hkj : k ≤ j := Finset.mem_Iic.mp (Finset.mem_filter.mp
              (Finset.mem_sdiff.mp hk).1).1
            simp [hkj, (ha k).le]) hjmem
        simp only [le_rfl, ite_true, one_mul] at hle; linarith [hδ_le j]
      · let T := (Finset.Iic j').filter (fun k : Fin n ↦ ¬ d + k.val < n) \
          (Finset.Iic j).filter (fun k : Fin n ↦ ¬ d + k.val < n)
        have hsub := Finset.filter_subset_filter (fun k : Fin n ↦ ¬ d + k.val < n)
          (Finset.Iic_subset_Iic.mpr hlt.le)
        have hj'mem : j' ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_Iic.mpr le_rfl, by have := Fin.lt_def.mp hlt; omega⟩,
          fun h ↦ hlt.not_ge (Finset.mem_Iic.mp (Finset.mem_filter.mp h).1)⟩
        have hdiff : C j - C j' = ∑ k ∈ T, -((if k ≤ j then 1 else -1) * a k) := by
          dsimp only [C, T]; rw [← Finset.sum_sdiff hsub, Finset.sum_neg_distrib]; ring
        have hle := Finset.single_le_sum (f := fun k : Fin n ↦ -((if k ≤ j then 1 else -1) * a k))
          (fun k hk ↦ by
            have hnot : ¬ k ≤ j := fun hkj ↦ (Finset.mem_sdiff.mp hk).2
              (Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hkj,
                (Finset.mem_filter.mp (Finset.mem_sdiff.mp hk).1).2⟩)
            simp [hnot, (ha k).le]) hj'mem
        simp only [hlt.not_ge, ite_false, neg_mul, one_mul, neg_neg] at hle; linarith [hδ_le j']
    have hS_pos : 0 < S := Finset.sum_pos (fun k _ ↦ ha k) ⟨j, Finset.mem_univ j⟩
    have hΓ_pos : 0 < Γ := div_pos (by linarith) hδ_pos
    have hmul : 2 * S + 1 ≤ Γ * (C j - C j') := by
      have h1 : Γ * δ = 2 * S + 1 := div_mul_cancel₀ _ hδ_pos.ne'; nlinarith
    have hP_diff : P j' - P j ≤ 2 * S := by
      linarith [(abs_le.mp (hP_abs j')).2, (abs_le.mp (hP_abs j)).1]
    rw [hsplit j', hsplit j]; linarith

/-- Proposition `prop-diagonal` (the overlap diagonal): for any positive leg vector `a` and
`i.val = d + j.val`, `(i, j)` gives an extreme point of `RA(a; 0, d)`. -/
theorem prop_diagonal {n d : ℕ} {a : Fin n → ℝ} (ha : ∀ k : Fin n, 0 < a k)
    (i j : Fin n) (hij : i.val = d + j.val) : extremalMatrix a d i j := by
  rw [extremalMatrix_iff_exists_weights (fun k _ ↦ (ha k).ne')]
  let φ : Fin (n + d) → ℝ := fun c ↦ if c.val ≤ i.val then 1 else -1
  refine ⟨φ, fun i' hi' ↦ ?_, fun j' hj' ↦ ?_⟩
  · have hsimp : ∀ r : Fin n, ∑ k ∈ Finset.Iic r, φ ⟨k.val, by omega⟩ * a k =
        ∑ k ∈ Finset.Iic r, (if k.val = 0 then 1 else if k ≤ i then 1 else -1) * a k :=
      fun _ ↦ Finset.sum_congr rfl fun k _ ↦ by
        rw [shaping_one_eq_ite]; simp only [φ, Fin.le_def]
    rw [hsimp i', hsimp i]; exact free_shaping_strict_max ha i 1 i' hi'
  · have hsimp : ∀ r : Fin n, ∑ k ∈ Finset.Iic r, φ ⟨d + k.val, by omega⟩ * a k =
        ∑ k ∈ Finset.Iic r, (if k.val = 0 then 1 else if k ≤ j then 1 else -1) * a k :=
      fun _ ↦ Finset.sum_congr rfl fun k _ ↦ by
        rw [shaping_one_eq_ite]; simp only [φ, Fin.le_def, hij, add_le_add_iff_left]
    rw [hsimp j', hsimp j]; exact free_shaping_strict_max ha j 1 j' hj'

/-- Proposition `prop-adjacent` (the two adjacent diagonals): for any positive leg vector `a`,
`d ≤ i.val`, `j.val < n - d`, and `j = t + 1` or `j = t - 1` (with `t = i.val - d`),
`¬ extremalMatrix a d i j`. -/
theorem prop_adjacent {n d : ℕ} {a : Fin n → ℝ} (ha : ∀ k : Fin n, 0 < a k)
    (i j : Fin n) (hi : d ≤ i.val) (hj : j.val < n - d)
    (hadj : j.val = i.val - d + 1 ∨ j.val + 1 = i.val - d) : ¬ extremalMatrix a d i j := by
  rw [extremalMatrix_iff_exists_weights (fun k _ ↦ (ha k).ne')]
  rintro ⟨φ, h1, h2⟩
  rcases hadj with hup | hdn
  · let jPrev : Fin n := ⟨i.val - d, by omega⟩
    let iNext : Fin n := ⟨i.val + 1, by omega⟩
    have hjlt := h2 jPrev (fun h ↦ by have := congrArg Fin.val h; dsimp [jPrev] at this; omega)
    have hilt := h1 iNext (fun h ↦ by have := congrArg Fin.val h; dsimp [iNext] at this; omega)
    have hdiff2 := sum_Iic_sub_Iic_of_succ (fun k : Fin n ↦ φ ⟨d + k.val, by omega⟩ * a k)
      (p := jPrev) (q := j) (by dsimp [jPrev]; omega)
    have hdiff1 := sum_Iic_sub_Iic_of_succ (fun k : Fin n ↦ φ ⟨k.val, by omega⟩ * a k)
      (p := i) (q := iNext) (by dsimp [iNext])
    have hpos : 0 < φ ⟨d + j.val, by omega⟩ * a j := by linarith
    have hneg : φ ⟨iNext.val, by omega⟩ * a iNext < 0 := by linarith
    rw [show (⟨iNext.val, by omega⟩ : Fin (n + d)) = ⟨d + j.val, by omega⟩ from
      Fin.ext (by dsimp [iNext]; omega)] at hneg
    linarith [pos_of_mul_pos_left hpos (ha j).le, neg_of_mul_neg_left hneg (ha iNext).le]
  · let jNext : Fin n := ⟨i.val - d, by omega⟩
    let iPrev : Fin n := ⟨i.val - 1, by omega⟩
    have hjlt := h2 jNext (fun h ↦ by have := congrArg Fin.val h; dsimp [jNext] at this; omega)
    have hilt := h1 iPrev (fun h ↦ by have := congrArg Fin.val h; dsimp [iPrev] at this; omega)
    have hdiff2 := sum_Iic_sub_Iic_of_succ (fun k : Fin n ↦ φ ⟨d + k.val, by omega⟩ * a k)
      (p := j) (q := jNext) (by dsimp [jNext]; omega)
    have hdiff1 := sum_Iic_sub_Iic_of_succ (fun k : Fin n ↦ φ ⟨k.val, by omega⟩ * a k)
      (p := iPrev) (q := i) (by dsimp [iPrev]; omega)
    have hneg : φ ⟨d + jNext.val, by omega⟩ * a jNext < 0 := by linarith
    have hpos : 0 < φ ⟨i.val, by omega⟩ * a i := by linarith
    rw [show (⟨d + jNext.val, by omega⟩ : Fin (n + d)) = ⟨i.val, by omega⟩ from
      Fin.ext (by dsimp [jNext]; omega)] at hneg
    linarith [pos_of_mul_pos_left hpos (ha i).le, neg_of_mul_neg_left hneg (ha jNext).le]

/-- Proposition `prop-below-diagonal` (strictly below the diagonal): for any positive leg vector
`a`, `d ≤ i.val`, `j.val < i.val - d`, and `legRatio a d` strictly antitone up to `i.val - d`,
`¬ extremalMatrix a d i j` (proved via Abel summation by parts, `eq:below-diagonal`). -/
theorem prop_below_diagonal {n d : ℕ} {a : Fin n → ℝ} (ha : ∀ k : Fin n, 0 < a k)
    (i j : Fin n) (hi : d ≤ i.val) (hj : j.val < i.val - d)
    (hanti : ∀ s₁ s₂ : Fin n, s₁ < s₂ → s₂.val ≤ i.val - d →
      legRatio a d s₂ < legRatio a d s₁) : ¬ extremalMatrix a d i j := by
  rw [extremalMatrix_iff_exists_weights (fun k _ ↦ (ha k).ne')]
  rintro ⟨φ, h1, h2⟩
  let K : ℕ := i.val - d - j.val
  have hK : 1 ≤ K := by omega
  let u : ℕ → ℝ := fun r ↦
    if hr : d + (j.val + 1 + r) < n then
      φ ⟨d + (j.val + 1 + r), by omega⟩ * a ⟨j.val + 1 + r, by omega⟩
    else 0
  let v : ℕ → ℝ := fun r ↦
    if hr : j.val + 1 + r < n then legRatio a d ⟨j.val + 1 + r, hr⟩ else 0
  have hB_neg : ∀ s : ℕ, 1 ≤ s → s ≤ K → ∑ r ∈ Finset.range s, u r < 0 := by
    intro s hs1 hsK
    let js : Fin n := ⟨j.val + s, by have := i.isLt; omega⟩
    have hlt := h2 js (fun h ↦ by have := congrArg Fin.val h; dsimp [js] at this; omega)
    have hdiff := sum_Iic_sdiff_eq_sum_range (fun k : Fin n ↦ φ ⟨d + k.val, by omega⟩ * a k)
      (p := j) (q := js) (Fin.lt_def.mpr (by dsimp [js]; omega))
    rw [show js.val - j.val = s by dsimp [js]; omega] at hdiff
    have hcongr : ∑ r ∈ Finset.range s, u r =
        ∑ r ∈ Finset.range s,
          if hr : j.val + 1 + r < n then
            φ ⟨d + (j.val + 1 + r), by omega⟩ * a ⟨j.val + 1 + r, hr⟩
          else 0 := Finset.sum_congr rfl fun r hr ↦ by
      have := Finset.mem_range.mp hr; have := i.isLt
      simp only [u, show d + (j.val + 1 + r) < n by omega, show j.val + 1 + r < n by omega,
        dite_true]
    rw [hcongr, ← hdiff]; linarith
  have hQ_pos : 0 < ∑ r ∈ Finset.range K, u r * v r := by
    let ij : Fin n := ⟨d + j.val, by have := i.isLt; omega⟩
    have hlt := h1 ij (fun h ↦ by have := congrArg Fin.val h; dsimp [ij] at this; omega)
    have hdiff := sum_Iic_sdiff_eq_sum_range (fun k : Fin n ↦ φ ⟨k.val, by omega⟩ * a k)
      (p := ij) (q := i) (Fin.lt_def.mpr (by dsimp [ij]; omega))
    rw [show i.val - ij.val = K by dsimp [ij, K]; omega] at hdiff
    have hcongr : ∑ r ∈ Finset.range K, u r * v r =
        ∑ r ∈ Finset.range K,
          if hr : ij.val + 1 + r < n then
            φ ⟨ij.val + 1 + r, by omega⟩ * a ⟨ij.val + 1 + r, hr⟩
          else 0 := Finset.sum_congr rfl fun r hr ↦ by
      have := Finset.mem_range.mp hr; have := i.isLt
      have hlt1 : d + (j.val + 1 + r) < n := by omega
      simp only [u, v, hlt1, show j.val + 1 + r < n by omega,
        show ij.val + 1 + r < n by dsimp [ij]; omega, dite_true]
      rw [mul_assoc, mul_legRatio (ha _).ne' hlt1]
      congr 2 <;> exact Fin.ext (by dsimp [ij]; omega)
    rw [hcongr, ← hdiff]; linarith
  have hparts := abel_summation_by_parts u v (K - 1)
  rw [show K - 1 + 1 = K by omega] at hparts
  have hterm1 : (∑ r ∈ Finset.range K, u r) * v (K - 1) < 0 := by
    have hvpos : 0 < v (K - 1) := by
      have := i.isLt; simp only [v, show j.val + 1 + (K - 1) < n by omega, dite_true]
      exact legRatio_pos ha (by dsimp only; omega)
    exact mul_neg_of_neg_of_pos (hB_neg K hK le_rfl) hvpos
  have hterm2 : ∑ s ∈ Finset.range (K - 1),
      (∑ r ∈ Finset.range (s + 1), u r) * (v s - v (s + 1)) ≤ 0 :=
    Finset.sum_nonpos fun s hs ↦ by
      have := Finset.mem_range.mp hs; have := i.isLt
      have hlt1 : j.val + 1 + s < n := by omega
      have hlt2 : j.val + 1 + (s + 1) < n := by omega
      have hvdiff : 0 < v s - v (s + 1) := by
        simp only [v, hlt1, hlt2, dite_true]
        exact sub_pos.mpr (hanti ⟨j.val + 1 + s, hlt1⟩ ⟨j.val + 1 + (s + 1), hlt2⟩
          (Fin.lt_def.mpr (by dsimp only; omega)) (by dsimp only; omega))
      exact (mul_neg_of_neg_of_pos (hB_neg (s + 1) (by omega) (by omega)) hvdiff).le
  linarith

/-- The explicit midpoint parameter $\delta = \frac{1}{2}(\rho_{t+1}/\rho_j - 1)$ of Proposition
`prop-gapK` (`eq:gapK-2`). -/
noncomputable def gapKDelta {n : ℕ} (a : Fin n → ℝ) (d : ℕ) (i j : Fin n) : ℝ :=
  if h : i.val - d + 1 < n then
    (legRatio a d ⟨i.val - d + 1, h⟩ / legRatio a d j - 1) / 2
  else 0

theorem gapKDelta_def {n : ℕ} (a : Fin n → ℝ) (d : ℕ) (i j : Fin n) :
    gapKDelta a d i j =
      if h : i.val - d + 1 < n then
        (legRatio a d ⟨i.val - d + 1, h⟩ / legRatio a d j - 1) / 2
      else 0 := by unfold gapKDelta; rfl

theorem gapKDelta_of_lt {n : ℕ} (a : Fin n → ℝ) (d : ℕ) (i j : Fin n) (h : i.val - d + 1 < n) :
    gapKDelta a d i j = (legRatio a d ⟨i.val - d + 1, h⟩ / legRatio a d j - 1) / 2 := by
  rw [gapKDelta_def, dite_eq_left h]

/-- The explicit separating weight vector $\varphi$ of Proposition `prop-gapK` (`eq:gapK-3` and
`eq:gapK-e1`–`eq:gapK-e5`), with $\pm 1$ on the private blocks and no large parameter. -/
noncomputable def gapKWeights {n : ℕ} (a : Fin n → ℝ) (d : ℕ) (i j : Fin n)
    (c : Fin (n + d)) : ℝ :=
  if c.val ≤ i.val then 1
  else if c.val = i.val + 1 then
    if h : i.val - d + 1 < n then -1 / a ⟨i.val - d + 1, h⟩ else 0
  else if c.val < d + j.val then 0
  else if c.val = d + j.val then (1 + gapKDelta a d i j) / a j
  else -1

theorem gapKWeights_def {n : ℕ} (a : Fin n → ℝ) (d : ℕ) (i j : Fin n) (c : Fin (n + d)) :
    gapKWeights a d i j c =
      if c.val ≤ i.val then 1
      else if c.val = i.val + 1 then
        if h : i.val - d + 1 < n then -1 / a ⟨i.val - d + 1, h⟩ else 0
      else if c.val < d + j.val then 0
      else if c.val = d + j.val then (1 + gapKDelta a d i j) / a j
      else -1 := by unfold gapKWeights; rfl

private lemma gapKWeights_of_le {n : ℕ} (a : Fin n → ℝ) (d : ℕ) (i j : Fin n)
    {c : Fin (n + d)} (hc : c.val ≤ i.val) : gapKWeights a d i j c = 1 := by
  rw [gapKWeights_def, ite_eq_left hc]

private lemma gapKWeights_of_succ {n : ℕ} (a : Fin n → ℝ) (d : ℕ) (i j : Fin n)
    {c : Fin (n + d)} (hc : c.val = i.val + 1) (h : i.val - d + 1 < n) :
    gapKWeights a d i j c = -1 / a ⟨i.val - d + 1, h⟩ := by
  rw [gapKWeights_def, ite_eq_right (by omega), ite_eq_left hc, dite_eq_left h]

private lemma gapKWeights_of_mid {n : ℕ} (a : Fin n → ℝ) (d : ℕ) (i j : Fin n)
    {c : Fin (n + d)} (h1 : i.val + 1 < c.val) (h2 : c.val < d + j.val) :
    gapKWeights a d i j c = 0 := by
  rw [gapKWeights_def, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]

private lemma gapKWeights_of_target {n : ℕ} (a : Fin n → ℝ) (d : ℕ) (i j : Fin n)
    {c : Fin (n + d)} (hgap : i.val + 1 < d + j.val) (hc : c.val = d + j.val) :
    gapKWeights a d i j c = (1 + gapKDelta a d i j) / a j := by
  rw [gapKWeights_def, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left hc]

private lemma gapKWeights_of_gt {n : ℕ} (a : Fin n → ℝ) (d : ℕ) (i j : Fin n)
    {c : Fin (n + d)} (hgap : i.val + 1 < d + j.val) (hc : d + j.val < c.val) :
    gapKWeights a d i j c = -1 := by
  rw [gapKWeights_def, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega)]

/-- Proposition `prop-gapK` (gap at least two): for any positive leg vector `a`, `d ≤ i.val`,
`j.val < n - d`, `i.val - d + 2 ≤ j.val`, and the two-endpoint inequality
`legRatio a d j < legRatio a d ⟨i.val - d + 1, _⟩`, the explicit functional `gapKWeights` exposes
`v_i + u_j`, so `extremalMatrix a d i j` holds. -/
theorem prop_gapK {n d : ℕ} {a : Fin n → ℝ} (ha : ∀ k : Fin n, 0 < a k)
    (i j : Fin n) (hi : d ≤ i.val) (hj : j.val < n - d) (hgap : i.val - d + 2 ≤ j.val)
    (hratio : legRatio a d j < legRatio a d ⟨i.val - d + 1, by omega⟩) :
    extremalMatrix a d i j := by
  rw [extremalMatrix_iff_exists_weights (fun k _ ↦ (ha k).ne')]
  have ht1_lt : i.val - d + 1 < n := by omega
  have hgap' : i.val + 1 < d + j.val := by omega
  let tFin : Fin n := ⟨i.val - d, by omega⟩
  let t1Fin : Fin n := ⟨i.val - d + 1, ht1_lt⟩
  let i1Fin : Fin n := ⟨i.val + 1, by omega⟩
  let djFin : Fin n := ⟨d + j.val, by omega⟩
  let ρ1 : ℝ := legRatio a d t1Fin
  let ρj : ℝ := legRatio a d j
  let δ : ℝ := gapKDelta a d i j
  have hρj_pos : 0 < ρj := legRatio_pos ha (by omega)
  have hδ_eq : δ = (ρ1 / ρj - 1) / 2 := gapKDelta_of_lt a d i j ht1_lt
  have hδ_pos : 0 < δ := by
    have hgt : 1 < ρ1 / ρj := (one_lt_div hρj_pos).mpr hratio; linarith
  have h1δρj : (1 + δ) * ρj = (ρ1 + ρj) / 2 := by
    rw [hδ_eq]; field_simp [hρj_pos.ne']; ring
  refine ⟨gapKWeights a d i j, fun i' hi' ↦ ?_, fun j' hj' ↦ ?_⟩
  · have hterm_i1 : gapKWeights a d i j ⟨i1Fin.val, by omega⟩ * a i1Fin = -ρ1 := by
      rw [gapKWeights_of_succ a d i j rfl ht1_lt]
      dsimp only [ρ1]; rw [legRatio_of_lt a d t1Fin (by dsimp [t1Fin]; omega)]
      rw [show (⟨d + t1Fin.val, by dsimp [t1Fin]; omega⟩ : Fin n) = i1Fin from
        Fin.ext (by dsimp [t1Fin, i1Fin]; omega)]; ring
    have hterm_dj : gapKWeights a d i j ⟨djFin.val, by omega⟩ * a djFin = (1 + δ) * ρj := by
      rw [gapKWeights_of_target a d i j hgap' rfl]
      dsimp only [ρj, δ]; rw [legRatio_of_lt a d j (by omega)]
      rw [show (⟨d + j.val, by omega⟩ : Fin n) = djFin from Fin.ext rfl]; ring
    rcases lt_or_gt_of_ne hi' with hlt | hlt
    · rw [← Finset.sum_sdiff (Finset.Iic_subset_Iic.mpr hlt.le)]
      have hpos : 0 < ∑ k ∈ Finset.Iic i \ Finset.Iic i',
          gapKWeights a d i j ⟨k.val, by omega⟩ * a k :=
        Finset.sum_pos (fun k hk ↦ by
          rw [gapKWeights_of_le a d i j (Fin.le_def.mp (Finset.mem_Iic.mp
            (Finset.mem_sdiff.mp hk).1)), one_mul]; exact ha k)
          ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_Iic.mpr le_rfl,
            fun h ↦ hlt.not_ge (Finset.mem_Iic.mp h)⟩⟩
      linarith
    · rw [← Finset.sum_sdiff (Finset.Iic_subset_Iic.mpr hlt.le)]
      have hi1_mem : i1Fin ∈ Finset.Iic i' \ Finset.Iic i :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_Iic.mpr (Fin.le_def.mpr
            (by have := Fin.lt_def.mp hlt; dsimp [i1Fin]; omega)),
          fun h ↦ by have := Fin.le_def.mp (Finset.mem_Iic.mp h); dsimp [i1Fin] at this; omega⟩
      by_cases hi'j : i'.val < d + j.val
      · have hsum_eq : ∑ k ∈ Finset.Iic i' \ Finset.Iic i,
            gapKWeights a d i j ⟨k.val, by omega⟩ * a k = -ρ1 := by
          rw [Finset.sum_eq_single i1Fin (fun k hk hkne ↦ by
            have hk1 := Fin.le_def.mp (Finset.mem_Iic.mp (Finset.mem_sdiff.mp hk).1)
            have hk2 := Fin.not_le.mp fun h ↦ (Finset.mem_sdiff.mp hk).2 (Finset.mem_Iic.mpr h)
            have hkneq : k.val ≠ i.val + 1 := fun h ↦ hkne (Fin.ext h)
            rw [gapKWeights_of_mid a d i j (by dsimp only; omega) (by dsimp only; omega),
              zero_mul]) (fun h ↦ absurd hi1_mem h)]
          exact hterm_i1
        linarith [legRatio_pos ha (d := d) (s := t1Fin) (by dsimp [t1Fin]; omega)]
      · have hdj_mem : djFin ∈ (Finset.Iic i' \ Finset.Iic i).erase i1Fin :=
          Finset.mem_erase.mpr ⟨fun h ↦ by
            have := congrArg Fin.val h; dsimp [djFin, i1Fin] at this; omega,
            Finset.mem_sdiff.mpr ⟨Finset.mem_Iic.mpr (Fin.le_def.mpr (by dsimp [djFin]; omega)),
              fun h ↦ by
                have := Fin.le_def.mp (Finset.mem_Iic.mp h); dsimp [djFin] at this; omega⟩⟩
        rw [← Finset.add_sum_erase _ _ hi1_mem, ← Finset.add_sum_erase _ _ hdj_mem,
          hterm_i1, hterm_dj]
        have htail : ∑ k ∈ ((Finset.Iic i' \ Finset.Iic i).erase i1Fin).erase djFin,
            gapKWeights a d i j ⟨k.val, by omega⟩ * a k ≤ 0 :=
          Finset.sum_nonpos fun k hk ↦ by
            have hne_dj : k.val ≠ d + j.val := fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h)
            have hk' := (Finset.mem_erase.mp hk).2
            have hne_i1 : k.val ≠ i.val + 1 := fun h ↦ (Finset.mem_erase.mp hk').1 (Fin.ext h)
            have hkgt := Fin.not_le.mp fun h ↦
              (Finset.mem_sdiff.mp (Finset.mem_erase.mp hk').2).2 (Finset.mem_Iic.mpr h)
            by_cases hlt_dj : k.val < d + j.val
            · rw [gapKWeights_of_mid a d i j (by dsimp only; omega) hlt_dj, zero_mul]
            · rw [gapKWeights_of_gt a d i j hgap' (by dsimp only; omega)]; linarith [ha k]
        linarith
  · have hterm_t1 : gapKWeights a d i j ⟨d + t1Fin.val, by omega⟩ * a t1Fin = -1 := by
      rw [gapKWeights_of_succ a d i j (by dsimp [t1Fin]; omega) ht1_lt]
      exact div_mul_cancel₀ (-1) (ha t1Fin).ne'
    have hterm_j : gapKWeights a d i j ⟨d + j.val, by omega⟩ * a j = 1 + δ := by
      rw [gapKWeights_of_target a d i j hgap' rfl]
      exact div_mul_cancel₀ (1 + δ) (ha j).ne'
    have hGj_eq : ∑ k ∈ Finset.Iic j, gapKWeights a d i j ⟨d + k.val, by omega⟩ * a k =
        (∑ k ∈ Finset.Iic tFin, gapKWeights a d i j ⟨d + k.val, by omega⟩ * a k) + δ := by
      have htj : tFin ≤ j := Fin.le_def.mpr (by dsimp [tFin]; omega)
      rw [← Finset.sum_sdiff (Finset.Iic_subset_Iic.mpr htj)]
      have ht1_mem : t1Fin ∈ Finset.Iic j \ Finset.Iic tFin :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_Iic.mpr (Fin.le_def.mpr (by dsimp [t1Fin]; omega)),
          fun h ↦ by
            have := Fin.le_def.mp (Finset.mem_Iic.mp h); dsimp [t1Fin, tFin] at this; omega⟩
      have hj_mem : j ∈ (Finset.Iic j \ Finset.Iic tFin).erase t1Fin :=
        Finset.mem_erase.mpr ⟨fun h ↦ by
            have := congrArg Fin.val h; dsimp [t1Fin] at this; omega,
          Finset.mem_sdiff.mpr ⟨Finset.mem_Iic.mpr le_rfl,
            fun h ↦ by have := Fin.le_def.mp (Finset.mem_Iic.mp h); dsimp [tFin] at this; omega⟩⟩
      rw [← Finset.add_sum_erase _ _ ht1_mem, ← Finset.add_sum_erase _ _ hj_mem,
        hterm_t1, hterm_j]
      have hmid : ∑ k ∈ ((Finset.Iic j \ Finset.Iic tFin).erase t1Fin).erase j,
          gapKWeights a d i j ⟨d + k.val, by omega⟩ * a k = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          have hne_j : k.val ≠ j.val := fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h)
          have hk' := (Finset.mem_erase.mp hk).2
          have hne_t1 : k.val ≠ i.val - d + 1 := fun h ↦
            (Finset.mem_erase.mp hk').1 (Fin.ext (by dsimp [t1Fin]; exact h))
          have hkm := (Finset.mem_erase.mp hk').2
          have hkj := Fin.le_def.mp (Finset.mem_Iic.mp (Finset.mem_sdiff.mp hkm).1)
          have hgt : i.val - d < k.val :=
            Fin.not_le.mp fun h ↦ (Finset.mem_sdiff.mp hkm).2 (Finset.mem_Iic.mpr h)
          rw [gapKWeights_of_mid a d i j (by dsimp only; omega) (by dsimp only; omega), zero_mul]
      rw [hmid]; ring
    by_cases hj't : j' ≤ tFin
    · have hle : ∑ k ∈ Finset.Iic j', gapKWeights a d i j ⟨d + k.val, by omega⟩ * a k ≤
          ∑ k ∈ Finset.Iic tFin, gapKWeights a d i j ⟨d + k.val, by omega⟩ * a k := by
        rw [← Finset.sum_sdiff (Finset.Iic_subset_Iic.mpr hj't)]
        have hnn : 0 ≤ ∑ k ∈ Finset.Iic tFin \ Finset.Iic j',
            gapKWeights a d i j ⟨d + k.val, by omega⟩ * a k :=
          Finset.sum_nonneg fun k hk ↦ by
            have hkt : k.val ≤ i.val - d :=
              Fin.le_def.mp (Finset.mem_Iic.mp (Finset.mem_sdiff.mp hk).1)
            rw [gapKWeights_of_le a d i j (by dsimp only; omega), one_mul]; exact (ha k).le
        linarith
      linarith
    · by_cases hj'lt : j' < j
      · have hgt' : i.val - d < j'.val := Fin.not_le.mp hj't
        rw [← Finset.sum_sdiff (Finset.Iic_subset_Iic.mpr (Fin.not_le.mp hj't).le)]
        have ht1_mem : t1Fin ∈ Finset.Iic j' \ Finset.Iic tFin :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_Iic.mpr (Fin.le_def.mpr (by dsimp [t1Fin]; omega)),
            fun h ↦ by
              have := Fin.le_def.mp (Finset.mem_Iic.mp h); dsimp [t1Fin, tFin] at this; omega⟩
        have hdiff_eq : ∑ k ∈ Finset.Iic j' \ Finset.Iic tFin,
            gapKWeights a d i j ⟨d + k.val, by omega⟩ * a k = -1 := by
          rw [Finset.sum_eq_single t1Fin (fun k hk hkne ↦ by
            have hk1 := Fin.le_def.mp (Finset.mem_Iic.mp (Finset.mem_sdiff.mp hk).1)
            have hgt : i.val - d < k.val :=
              Fin.not_le.mp fun h ↦ (Finset.mem_sdiff.mp hk).2 (Finset.mem_Iic.mpr h)
            have hkneq : k.val ≠ i.val - d + 1 := fun h ↦
              hkne (Fin.ext (by dsimp [t1Fin]; exact h))
            have hj'lt' := Fin.lt_def.mp hj'lt
            rw [gapKWeights_of_mid a d i j (by dsimp only; omega) (by dsimp only; omega),
              zero_mul]) (fun h ↦ absurd ht1_mem h)]
          exact hterm_t1
        linarith
      · have hjlt : j < j' := lt_of_le_of_ne (not_lt.mp hj'lt) (Ne.symm hj')
        rw [← Finset.sum_sdiff (Finset.Iic_subset_Iic.mpr hjlt.le)]
        have hneg : ∑ k ∈ Finset.Iic j' \ Finset.Iic j,
            gapKWeights a d i j ⟨d + k.val, by omega⟩ * a k < 0 :=
          Finset.sum_neg (fun k hk ↦ by
            have hkgt := Fin.not_le.mp fun h ↦ (Finset.mem_sdiff.mp hk).2 (Finset.mem_Iic.mpr h)
            rw [gapKWeights_of_gt a d i j hgap' (by dsimp only; omega)]; linarith [ha k])
            ⟨j', Finset.mem_sdiff.mpr ⟨Finset.mem_Iic.mpr le_rfl,
              fun h ↦ hjlt.not_ge (Finset.mem_Iic.mp h)⟩⟩
        linarith

end SixCases

/-! ### 4. Theorem `thm-kozlov-matrix`, Vertex Count, Comparison, and `ex-gapK` -/

section KozlovMain

/-- Theorem `thm-kozlov-matrix` (predicate form, `eq:kozlov-matrix`): for `1 ≤ d ≤ n - 1`,
`(i, j)` fails to yield a vertex of `RA(kozlovVec n; 0, d)` iff `d ≤ i.val`, `j.val < n - d`,
and `j.val < i.val - d ∨ j.val = i.val - d + 1`. -/
theorem thm_kozlov_matrix {n d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ n - 1) (i j : Fin n) :
    ¬ extremalMatrix (kozlovVec n) d i j ↔
      d ≤ i.val ∧ j.val < n - d ∧ (j.val < i.val - d ∨ j.val = i.val - d + 1) := by
  have ha := kozlovVec_pos n
  by_cases hi : i.val < d
  · exact ⟨fun h ↦ absurd (prop_row_below ha hd2 i j hi) h, fun h ↦ by omega⟩
  · have hige : d ≤ i.val := Nat.le_of_not_lt hi
    by_cases hj : n - d ≤ j.val
    · exact ⟨fun h ↦ absurd (prop_col_beyond ha i j hj) h, fun h ↦ by omega⟩
    · have hjlt : j.val < n - d := Nat.lt_of_not_le hj
      by_cases hbelow : j.val < i.val - d
      · have hnot := prop_below_diagonal ha i j hige hbelow fun s₁ s₂ hs₁₂ hs₂ ↦
          legRatio_kozlovVec_strict_anti hd1 hs₁₂ (by have := i.isLt; omega)
        exact ⟨fun _ ↦ ⟨hige, hjlt, Or.inl hbelow⟩, fun _ ↦ hnot⟩
      · by_cases hdiag : j.val = i.val - d
        · exact ⟨fun h ↦ absurd (prop_diagonal ha i j (by omega)) h, fun ⟨_, _, h⟩ ↦ by omega⟩
        · by_cases hadj : j.val = i.val - d + 1
          · exact ⟨fun _ ↦ ⟨hige, hjlt, Or.inr hadj⟩,
              fun _ ↦ prop_adjacent ha i j hige hjlt (Or.inl hadj)⟩
          · have hgap : i.val - d + 2 ≤ j.val := by omega
            have hratio : legRatio (kozlovVec n) d j <
                legRatio (kozlovVec n) d ⟨i.val - d + 1, by omega⟩ :=
              legRatio_kozlovVec_strict_anti hd1 (Fin.lt_def.mpr (by dsimp only; omega))
                (by dsimp only; omega)
            exact ⟨fun h ↦ absurd (prop_gapK ha i j hige hjlt hgap hratio) h,
              fun ⟨_, _, h⟩ ↦ by omega⟩

/-- Theorem `thm-kozlov-matrix` (`0`/`1` entry form): `extremalMatrixEntry (kozlovVec n) d i j`
equals `0` iff `(i, j)` lies in the zero region of `eq:kozlov-matrix`. -/
theorem extremalMatrixEntry_kozlovVec_eq_zero_iff {n d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ n - 1)
    (i j : Fin n) :
    extremalMatrixEntry (kozlovVec n) d i j = 0 ↔
      d ≤ i.val ∧ j.val < n - d ∧ (j.val < i.val - d ∨ j.val = i.val - d + 1) := by
  rw [extremalMatrixEntry_eq_zero_iff, thm_kozlov_matrix hd1 hd2]

/-- Exact parity divisibility for the Kozlov zero-count numerator `(m - 1) * (m + 2)`. -/
theorem two_dvd_kozlovZeroCount (m : ℕ) : 2 ∣ (m - 1) * (m + 2) := by
  cases m with
  | zero => simp
  | succ m =>
    rw [Nat.add_sub_cancel]
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (2 * k + 3), by ring⟩
    · exact ⟨(2 * k + 1) * (k + 2), by ring⟩

private lemma card_kozlovZeroBlock (m : ℕ) :
    2 * (Finset.univ.filter fun q : Fin m × Fin m ↦
      q.2.val < q.1.val ∨ q.2.val = q.1.val + 1).card = (m - 1) * (m + 2) := by
  classical
  let B₁ : Finset (Fin m × Fin m) := Finset.univ.filter fun q ↦ q.2.val < q.1.val
  let B₁' : Finset (Fin m × Fin m) := Finset.univ.filter fun q ↦ q.1.val < q.2.val
  let B₂ : Finset (Fin m × Fin m) := Finset.univ.filter fun q ↦ q.2.val = q.1.val + 1
  let D : Finset (Fin m × Fin m) := Finset.univ.filter fun q ↦ q.1 = q.2
  have hunion : (Finset.univ.filter fun q : Fin m × Fin m ↦
      q.2.val < q.1.val ∨ q.2.val = q.1.val + 1) = B₁ ∪ B₂ := by ext q; simp [B₁, B₂]
  have hdisj : Disjoint B₁ B₂ := Finset.disjoint_left.mpr fun q h1 h2 ↦ by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hcard_swap : B₁.card = B₁'.card :=
    Finset.card_bij (fun q _ ↦ (q.2, q.1))
      (fun q hq ↦ by simpa [B₁'] using (Finset.mem_filter.mp hq).2)
      (fun _ _ _ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      (fun q hq ↦ ⟨(q.2, q.1), by simpa [B₁] using (Finset.mem_filter.mp hq).2, rfl⟩)
  have hdisj1 : Disjoint B₁ B₁' := Finset.disjoint_left.mpr fun q h1 h2 ↦ by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hcardD : D.card = m :=
    (Finset.card_bij (fun q _ ↦ q.1) (fun _ _ ↦ Finset.mem_univ _)
      (fun q₁ hq₁ q₂ hq₂ h ↦ Prod.ext h
        ((Finset.mem_filter.mp hq₁).2.symm.trans (h.trans (Finset.mem_filter.mp hq₂).2)))
      (fun x _ ↦ ⟨(x, x), by simp [D], rfl⟩)).trans (by simp)
  have hunion1 : B₁ ∪ B₁' = Dᶜ := by
    ext q; simp only [B₁, B₁', D, Finset.mem_union, Finset.mem_filter, Finset.mem_compl,
      Finset.mem_univ, true_and, Fin.ext_iff]; omega
  have hcard1 : 2 * B₁.card = m * (m - 1) := by
    have hsum : B₁.card + B₁'.card = (Dᶜ).card := by
      rw [← Finset.card_union_of_disjoint hdisj1, hunion1]
    rw [Finset.card_compl, Fintype.card_prod, Fintype.card_fin, hcardD, ← hcard_swap] at hsum
    cases m with
    | zero => simp [B₁]
    | succ k => rw [Nat.mul_succ, Nat.add_sub_cancel] at hsum; rw [Nat.add_sub_cancel]; omega
  have hcard2 : B₂.card = m - 1 :=
    (Finset.card_bij (fun q hq ↦ (⟨q.1.val, by
        have := (Finset.mem_filter.mp hq).2; have := q.2.isLt; omega⟩ : Fin (m - 1)))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun q₁ hq₁ q₂ hq₂ h ↦ by
        have h1 := (Finset.mem_filter.mp hq₁).2; have h2 := (Finset.mem_filter.mp hq₂).2
        have hv : q₁.1.val = q₂.1.val := congrArg (Fin.val (n := m - 1)) h
        exact Prod.ext (Fin.ext hv) (Fin.ext (by omega)))
      (fun x _ ↦ ⟨(⟨x.val, by omega⟩, ⟨x.val + 1, by omega⟩), by simp [B₂],
        Fin.ext rfl⟩)).trans (by simp)
  rw [hunion, Finset.card_union_of_disjoint hdisj, Nat.mul_add, hcard1, hcard2]
  cases m with
  | zero => simp
  | succ k => simp only [Nat.add_sub_cancel]; ring

/-- Theorem `thm-kozlov-matrix` (vertex count, `eq:vertex-count-kozlov`): for `1 ≤ d ≤ n - 1`,
`RA(kozlovVec n; 0, d)` has exactly `n ^ 2 - (n - d - 1) * (n - d + 2) / 2` vertices. -/
theorem ncard_extremePoints_kozlovVec {n d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ n - 1) :
    ((rightAnglePolytope (kozlovVec n) (rankTwoShifts d) (n + d)
        (rankTwoShifts_bound n d)).extremePoints ℝ).ncard =
      n ^ 2 - (n - d - 1) * (n - d + 2) / 2 := by
  classical
  rw [ncard_extremePoints_rightAnglePolytope_rankTwo (fun k _ ↦ (kozlovVec_pos n k).ne')]
  let S : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p ↦ extremalMatrix (kozlovVec n) d p.1 p.2
  let Z : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p ↦
      d ≤ p.1.val ∧ p.2.val < n - d ∧ (p.2.val < p.1.val - d ∨ p.2.val = p.1.val - d + 1)
  rw [show ({p : Fin n × Fin n | extremalMatrix (kozlovVec n) d p.1 p.2} : Set (Fin n × Fin n)) =
      (S : Set (Fin n × Fin n)) by ext p; simp [S], Set.ncard_coe_finset,
    show S = Zᶜ by
      ext p; simp only [S, Z, Finset.mem_filter, Finset.mem_compl, Finset.mem_univ, true_and]
      rw [← thm_kozlov_matrix hd1 hd2 p.1 p.2, not_not],
    Finset.card_compl, Fintype.card_prod, Fintype.card_fin, ← sq]
  congr 1
  let B : Finset (Fin (n - d) × Fin (n - d)) :=
    Finset.univ.filter fun q ↦ q.2.val < q.1.val ∨ q.2.val = q.1.val + 1
  have hcardZ : Z.card = B.card :=
    Finset.card_bij (fun p hp ↦ (⟨p.1.val - d, by have := (Finset.mem_filter.mp hp).2; omega⟩,
        ⟨p.2.val, (Finset.mem_filter.mp hp).2.2.1⟩))
      (fun p hp ↦ by simpa [B] using (Finset.mem_filter.mp hp).2.2.2)
      (fun p₁ hp₁ p₂ hp₂ heq ↦ by
        have h1 := (Finset.mem_filter.mp hp₁).2; have h2 := (Finset.mem_filter.mp hp₂).2
        have hfst := congrArg (fun q : Fin (n - d) × Fin (n - d) ↦ q.1.val) heq
        have hsnd := congrArg (fun q : Fin (n - d) × Fin (n - d) ↦ q.2.val) heq
        dsimp only at hfst hsnd; exact Prod.ext (Fin.ext (by omega)) (Fin.ext hsnd))
      (fun q hq ↦ ⟨(⟨d + q.1.val, by omega⟩, ⟨q.2.val, by omega⟩), by
        have h := (Finset.mem_filter.mp hq).2
        simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨Nat.le_add_right _ _, q.2.isLt, by simpa [Nat.add_sub_cancel_left] using h⟩,
        Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext rfl)⟩)
  rw [hcardZ, ← card_kozlovZeroBlock (n - d), Nat.mul_div_cancel_left _ (by omega)]

/-- Division-free form of `ncard_extremePoints_kozlovVec`: twice the vertex count equals
`2 * n ^ 2 - (n - d - 1) * (n - d + 2)`. -/
theorem two_mul_ncard_extremePoints_kozlovVec {n d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ n - 1) :
    2 * ((rightAnglePolytope (kozlovVec n) (rankTwoShifts d) (n + d)
        (rankTwoShifts_bound n d)).extremePoints ℝ).ncard =
      2 * n ^ 2 - (n - d - 1) * (n - d + 2) := by
  rw [ncard_extremePoints_kozlovVec hd1 hd2, Nat.mul_sub]
  obtain ⟨k, hk⟩ := two_dvd_kozlovZeroCount (n - d)
  rw [hk, Nat.mul_div_cancel_left _ (by omega)]

/-- Comparison with the all-ones vertex count (`rem-regimes-dependence`, Section 9.3):
for `1 ≤ d ≤ n - 1`, `RA(kozlovVec n; 0, d)` has `(n - d - 1).choose 2` more vertices than
`RA(onesVec n; 0, d)`. -/
theorem ncard_extremePoints_kozlovVec_eq_onesVec_add {n d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ n - 1) :
    ((rightAnglePolytope (kozlovVec n) (rankTwoShifts d) (n + d)
        (rankTwoShifts_bound n d)).extremePoints ℝ).ncard =
      ((rightAnglePolytope (onesVec n) (rankTwoShifts d) (n + d)
        (rankTwoShifts_bound n d)).extremePoints ℝ).ncard + (n - d - 1).choose 2 := by
  rw [ncard_extremePoints_kozlovVec hd1 hd2, ncard_extremePoints_onesVec (by omega) hd1 hd2,
    Nat.choose_two_right]
  have hsq : (n - d) * (n - d - 1) ≤ n ^ 2 := by
    calc (n - d) * (n - d - 1) ≤ n * n := Nat.mul_le_mul (Nat.sub_le n d) (by omega)
      _ = n ^ 2 := by rw [sq]
  obtain ⟨a, ha⟩ := two_dvd_kozlovZeroCount (n - d)
  obtain ⟨b, hb⟩ := (Nat.even_mul_pred_self (n - d - 1)).two_dvd
  rw [ha, hb, Nat.mul_div_cancel_left _ (by omega), Nat.mul_div_cancel_left _ (by omega)]
  have hsum : a + b = (n - d) * (n - d - 1) := by
    have h2 : 2 * (a + b) = 2 * ((n - d) * (n - d - 1)) := by
      have hid : (n - d - 1) * (n - d + 2) + (n - d - 1) * (n - d - 1 - 1) =
          2 * ((n - d) * (n - d - 1)) := by
        cases h : n - d - 1 with
        | zero => simp
        | succ k =>
          have hnd : n - d = k + 2 := by omega
          simp only [Nat.add_sub_cancel]; rw [hnd]; ring
      linarith
    omega
  omega

/-- Subtraction form of the Kozlov vs. all-ones vertex-count comparison: the difference is
`(n - d - 1).choose 2`. -/
theorem ncard_extremePoints_kozlovVec_sub_onesVec {n d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ n - 1) :
    ((rightAnglePolytope (kozlovVec n) (rankTwoShifts d) (n + d)
        (rankTwoShifts_bound n d)).extremePoints ℝ).ncard -
      ((rightAnglePolytope (onesVec n) (rankTwoShifts d) (n + d)
        (rankTwoShifts_bound n d)).extremePoints ℝ).ncard = (n - d - 1).choose 2 := by
  rw [ncard_extremePoints_kozlovVec_eq_onesVec_add hd1 hd2, Nat.add_sub_cancel_left]

/-- The Kozlov and all-ones rank-2 polytopes have the same number of vertices iff `n - d ≤ 2`
(`m ≤ 2`), and strictly differ for `3 ≤ n - d` (`rem-regimes-dependence`). -/
theorem ncard_extremePoints_kozlovVec_eq_onesVec_iff {n d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ n - 1) :
    ((rightAnglePolytope (kozlovVec n) (rankTwoShifts d) (n + d)
        (rankTwoShifts_bound n d)).extremePoints ℝ).ncard =
      ((rightAnglePolytope (onesVec n) (rankTwoShifts d) (n + d)
        (rankTwoShifts_bound n d)).extremePoints ℝ).ncard ↔ n - d ≤ 2 := by
  rw [ncard_extremePoints_kozlovVec_eq_onesVec_add hd1 hd2]
  constructor
  · intro h
    have hlt : n - d - 1 < 2 := by
      by_contra hge
      have hpos : 0 < (n - d - 1).choose 2 := Nat.choose_pos (Nat.le_of_not_lt hge)
      omega
    omega
  · intro hle; have h0 := Nat.choose_eq_zero_of_lt (n := n - d - 1) (k := 2) (by omega); omega

/-- Worked example `ex-gapK`: for `n = 4`, `d = 1`, `a = kozlovVec 4`, `i = 1` (1-based `2`),
`j = 2` (1-based `3`), we have `δ = 5 / 6`, `φ = ![1, 1, -1/6, 11/24, -1]`, vertex values
`⟨φ, v_{i'}⟩ = ![4, 10, 28/3, 235/24]` and `⟨φ, u_{j'}⟩ = ![4, 3, 29/6, 23/6]`,
bookkeeping sums `P = (4, 3, 29/6)` and `Q = (6, 16/3, 139/24)`, `v_2 + u_3 = (4, 10, 6, 4, 0)`
is an extreme point of `RA(kozlovVec 4; 0, 1)`, and the polytope has `11` vertices. -/
theorem ex_gapK :
    let a := kozlovVec 4
    let i : Fin 4 := ⟨1, by omega⟩
    let j : Fin 4 := ⟨2, by omega⟩
    let φ := gapKWeights a 1 i j
    gapKDelta a 1 i j = 5 / 6 ∧
      φ = ![1, 1, -(1 / 6), 11 / 24, -1] ∧
      (fun i' : Fin 4 ↦ weightLinearMap φ (firstLegVertex a 1 i')) = ![4, 10, 28 / 3, 235 / 24] ∧
      (fun j' : Fin 4 ↦ weightLinearMap φ (secondLegVertex a 1 j')) = ![4, 3, 29 / 6, 23 / 6] ∧
      sharedSecondSum a 1 φ 1 = 4 ∧ sharedSecondSum a 1 φ 2 = 3 ∧
      sharedSecondSum a 1 φ 3 = 29 / 6 ∧
      sharedFirstSum a 1 φ 1 = 6 ∧ sharedFirstSum a 1 φ 2 = 16 / 3 ∧
      sharedFirstSum a 1 φ 3 = 139 / 24 ∧
      firstLegVertex a 1 i + secondLegVertex a 1 j = WithLp.toLp 2 ![4, 10, 6, 4, 0] ∧
      firstLegVertex a 1 i + secondLegVertex a 1 j ∈
        (rightAnglePolytope a (rankTwoShifts 1) (4 + 1)
          (rankTwoShifts_bound 4 1)).extremePoints ℝ ∧
      ((rightAnglePolytope a (rankTwoShifts 1) (4 + 1)
          (rankTwoShifts_bound 4 1)).extremePoints ℝ).ncard = 11 := by
  intro a i j φ
  have hδ : gapKDelta a 1 i j = 5 / 6 := by
    rw [gapKDelta_of_lt a 1 i j (by omega), legRatio_kozlovVec, legRatio_kozlovVec,
      kozlovBinomialRatio_def, kozlovBinomialRatio_def]
    norm_num [Nat.choose]
  have hφ : φ = ![1, 1, -(1 / 6), 11 / 24, -1] := by
    ext c; dsimp only [φ]; rw [gapKWeights_def, hδ]
    fin_cases c <;> simp [i, j, a, kozlovVec_apply, Nat.choose] <;> norm_num
  have hIic : ∀ (f : Fin 4 → ℝ) (r : Fin 4),
      ∑ k ∈ Finset.Iic r, f k = ∑ k : Fin 4, if k ≤ r then f k else 0 := fun f r ↦ by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]; congr 1; ext k; simp
  have hfirst : (fun i' : Fin 4 ↦ weightLinearMap φ (firstLegVertex a 1 i')) =
      ![4, 10, 28 / 3, 235 / 24] := by
    ext i'; rw [weightLinearMap_firstLegVertex, hφ, hIic, Fin.sum_univ_four]
    fin_cases i' <;> simp [a, kozlovVec_apply, Nat.choose] <;> norm_num
  have hsecond : (fun j' : Fin 4 ↦ weightLinearMap φ (secondLegVertex a 1 j')) =
      ![4, 3, 29 / 6, 23 / 6] := by
    ext j'; rw [weightLinearMap_secondLegVertex, hφ, hIic, Fin.sum_univ_four]
    fin_cases j' <;> simp [a, kozlovVec_apply, Nat.choose] <;> norm_num
  have hP1 : sharedSecondSum a 1 φ 1 = 4 := by
    rw [sharedSecondSum_def, hφ, Finset.sum_range_one]; simp [a, kozlovVec_apply, Nat.choose]
  have hP2 : sharedSecondSum a 1 φ 2 = 3 := by
    rw [sharedSecondSum_succ_of_lt a 1 φ (by omega), hP1, hφ]
    simp [a, kozlovVec_apply, Nat.choose]; norm_num
  have hP3 : sharedSecondSum a 1 φ 3 = 29 / 6 := by
    rw [sharedSecondSum_succ_of_lt a 1 φ (by omega), hP2, hφ]
    simp [a, kozlovVec_apply, Nat.choose]; norm_num
  have hQ1 : sharedFirstSum a 1 φ 1 = 6 := by
    rw [sharedFirstSum_def, hφ, Finset.sum_range_one]; simp [a, kozlovVec_apply, Nat.choose]
  have hQ2 : sharedFirstSum a 1 φ 2 = 16 / 3 := by
    rw [sharedFirstSum_succ_of_lt a 1 φ (by omega), hQ1, hφ]
    simp [a, kozlovVec_apply, Nat.choose]; norm_num
  have hQ3 : sharedFirstSum a 1 φ 3 = 139 / 24 := by
    rw [sharedFirstSum_succ_of_lt a 1 φ (by omega), hQ2, hφ]
    simp [a, kozlovVec_apply, Nat.choose]; norm_num
  have hsum : firstLegVertex a 1 i + secondLegVertex a 1 j = WithLp.toLp 2 ![4, 10, 6, 4, 0] := by
    ext c; fin_cases c <;>
      simp [firstLegVertex_apply, secondLegVertex_apply, i, j, a, kozlovVec_apply, Nat.choose]
    norm_num
  have hext : firstLegVertex a 1 i + secondLegVertex a 1 j ∈
      (rightAnglePolytope a (rankTwoShifts 1) (4 + 1)
        (rankTwoShifts_bound 4 1)).extremePoints ℝ := by
    rw [← extremalMatrix_def]
    exact prop_gapK (kozlovVec_pos 4) i j (by dsimp [i]; omega) (by dsimp [j]; omega)
      (by dsimp [i, j]; omega)
      (legRatio_kozlovVec_strict_anti (by omega) (Fin.lt_def.mpr (by dsimp [i, j]; omega))
        (by dsimp [i]; omega))
  have hcard : ((rightAnglePolytope a (rankTwoShifts 1) (4 + 1)
      (rankTwoShifts_bound 4 1)).extremePoints ℝ).ncard = 11 := by
    rw [ncard_extremePoints_kozlovVec (by omega) (by omega)]; norm_num
  exact ⟨hδ, hφ, hfirst, hsecond, hP1, hP2, hP3, hQ1, hQ2, hQ3, hsum, hext, hcard⟩

end KozlovMain

end Papers.arxiv_2609_23605

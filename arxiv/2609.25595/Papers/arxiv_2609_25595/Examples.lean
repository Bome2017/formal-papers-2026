module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Roy Hermann,
"Reflection of optimal supports for k-wise independent bits",
arXiv:2609.25595 (v1), https://arxiv.org/abs/2609.25595v1.
Original paper copyright (c) 2026 Roy Hermann, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2609_25595.Transitions

/-!
# Explicit Exceptional Pair $1/3, 2/3$ and Boundary Distributions for $n = 11$, $k = 4$

For $n = 11$ and $k = 4$, this module formalizes the concrete exceptional transition pair
$d = 1/3$ and $1 - d = 2/3$, their adjacent paired dual-feasible supports, their multiplicity-$2$
support transitions, their boundary count distributions, and the non-equality of the reflected
optimal objective values $M(11, 4, 1/3) \neq M(11, 4, 2/3)$:

1. **Four adjacent paired bases and support reflection**:
   verifies `IsPairedBasis 11 4` for $\{1, 2, 4, 5, 11\}$, $\{2, 3, 5, 6, 11\}$,
   $\{4, 5, 7, 8, 11\}$, and $\{5, 6, 8, 9, 11\}$, together with the involutive node reflections
   $\{2, 3, 5, 6, 11\}^* = \{4, 5, 7, 8, 11\}$ and $\{1, 2, 4, 5, 11\}^* = \{5, 6, 8, 9, 11\}$.
2. **One-sided unique optimal supports and exceptional transitions at $p = 1/3$ and $p = 2/3$**:
   expresses the basic weights on $\{1, 2, 4, 5, 11\}$ and $\{2, 3, 5, 6, 11\}$ via their degree-$4$
   Taylor expansions at $p = 1/3$, deduces strict positivity and unique optimality on
   $(3/10, 1/3)$ and $(1/3, 11/30)$, establishes the multiplicity-$2$ transition
   $\{1, 2, 4, 5, 11\} \longrightarrow \{2, 3, 5, 6, 11\}$ at $p = 1/3$, and obtains the reflected
   multiplicity-$2$ transition $\{4, 5, 7, 8, 11\} \longrightarrow \{5, 6, 8, 9, 11\}$ at $p = 2/3$
   via `Papers.arxiv_2609_25595.IsSupportTransition.reflect`.
3. **Exact boundary count probabilities and distinct extremal all-ones probabilities**:
   computes the boundary count distributions $(w_2, w_5, w_{11}) = (110/243, 44/81, 1/243)$ at
   $p = 1/3$ and $(w_5, w_8, w_{11}) = (22/81, 55/81, 4/81)$ at $p = 2/3$ (with vanishing outside
   $\{2, 5, 11\}$ and $\{5, 8, 11\}$ respectively), evaluates
   $M(11, 4, 1/3) = 1/243$ and $M(11, 4, 2/3) = 4/81$, and confirms that
   $M(11, 4, 1/3) \neq M(11, 4, 1 - 1/3)$.

## Main declarations

* `Papers.arxiv_2609_25595.isPairedBasis_eleven_four_1_2_4_5_11`,
  `Papers.arxiv_2609_25595.isPairedBasis_eleven_four_2_3_5_6_11`,
  `Papers.arxiv_2609_25595.isPairedBasis_eleven_four_4_5_7_8_11`,
  `Papers.arxiv_2609_25595.isPairedBasis_eleven_four_5_6_8_9_11`,
  `Papers.arxiv_2609_25595.reflectBasis_eleven_2_3_5_6_11`,
  `Papers.arxiv_2609_25595.reflectBasis_eleven_1_2_4_5_11`,
  `Papers.arxiv_2609_25595.reflectBasis_eleven_4_5_7_8_11`,
  `Papers.arxiv_2609_25595.reflectBasis_eleven_5_6_8_9_11`:
  paired-basis structure and reflection identities for the four adjacent supports.
* `Papers.arxiv_2609_25595.isUniqueOptimalSupport_eleven_four_left_one_third`,
  `Papers.arxiv_2609_25595.isUniqueOptimalSupport_eleven_four_right_one_third`,
  `Papers.arxiv_2609_25595.isUniqueOptimalSupport_eleven_four_left_two_thirds`,
  `Papers.arxiv_2609_25595.isUniqueOptimalSupport_eleven_four_right_two_thirds`,
  `Papers.arxiv_2609_25595.isSupportTransition_eleven_four_one_third`,
  `Papers.arxiv_2609_25595.transitionMultiplicity_eleven_four_one_third`,
  `Papers.arxiv_2609_25595.isExceptionalPoint_eleven_four_one_third`,
  `Papers.arxiv_2609_25595.isSupportTransition_eleven_four_two_thirds`,
  `Papers.arxiv_2609_25595.transitionMultiplicity_eleven_four_two_thirds`,
  `Papers.arxiv_2609_25595.isExceptionalPoint_eleven_four_two_thirds`:
  one-sided unique optimal supports, multiplicity-$2$ transitions, and exceptional points at
  $p = 1/3$ and $p = 2/3$.
* `Papers.arxiv_2609_25595.basicWeight_eleven_1_2_4_5_11_one_third`,
  `Papers.arxiv_2609_25595.basicWeight_eleven_2_3_5_6_11_one_third`,
  `Papers.arxiv_2609_25595.basicWeight_eleven_1_2_4_5_11_one_third_support`,
  `Papers.arxiv_2609_25595.basicWeight_eleven_2_3_5_6_11_one_third_support`,
  `Papers.arxiv_2609_25595.isUniqueOptimalSupport_eleven_four_one_third`,
  `Papers.arxiv_2609_25595.maxAllOnesProb_eleven_four_one_third`,
  `Papers.arxiv_2609_25595.basicWeight_eleven_4_5_7_8_11_two_thirds`,
  `Papers.arxiv_2609_25595.basicWeight_eleven_5_6_8_9_11_two_thirds`,
  `Papers.arxiv_2609_25595.basicWeight_eleven_4_5_7_8_11_two_thirds_support`,
  `Papers.arxiv_2609_25595.basicWeight_eleven_5_6_8_9_11_two_thirds_support`,
  `Papers.arxiv_2609_25595.isUniqueOptimalSupport_eleven_four_two_thirds`,
  `Papers.arxiv_2609_25595.maxAllOnesProb_eleven_four_two_thirds`,
  `Papers.arxiv_2609_25595.maxAllOnesProb_eleven_four_one_third_ne_two_thirds`:
  exact boundary count probabilities, degenerate boundary optimal supports $\{2, 5, 11\}$ and
  $\{5, 8, 11\}$, and distinct extremal objective values at $p = 1/3$ and $p = 2/3$.

## Source correspondence

* `reflection-note.tex`, Section 4 (lines 156–161 & 168–169):
  * Adjacent paired bases and node reflections at $p = 1/3$ and $p = 2/3$:
    `Papers.arxiv_2609_25595.isPairedBasis_eleven_four_1_2_4_5_11`,
    `Papers.arxiv_2609_25595.isPairedBasis_eleven_four_2_3_5_6_11`,
    `Papers.arxiv_2609_25595.isPairedBasis_eleven_four_4_5_7_8_11`,
    `Papers.arxiv_2609_25595.isPairedBasis_eleven_four_5_6_8_9_11`,
    `Papers.arxiv_2609_25595.reflectBasis_eleven_2_3_5_6_11`,
    `Papers.arxiv_2609_25595.reflectBasis_eleven_1_2_4_5_11`,
    `Papers.arxiv_2609_25595.reflectBasis_eleven_4_5_7_8_11`,
    `Papers.arxiv_2609_25595.reflectBasis_eleven_5_6_8_9_11`.
  * Strict positivity on one-sided neighborhoods and multiplicity-$2$ exceptional transitions:
    `Papers.arxiv_2609_25595.isUniqueOptimalSupport_eleven_four_left_one_third`,
    `Papers.arxiv_2609_25595.isUniqueOptimalSupport_eleven_four_right_one_third`,
    `Papers.arxiv_2609_25595.isUniqueOptimalSupport_eleven_four_left_two_thirds`,
    `Papers.arxiv_2609_25595.isUniqueOptimalSupport_eleven_four_right_two_thirds`,
    `Papers.arxiv_2609_25595.isSupportTransition_eleven_four_one_third`,
    `Papers.arxiv_2609_25595.transitionMultiplicity_eleven_four_one_third`,
    `Papers.arxiv_2609_25595.isExceptionalPoint_eleven_four_one_third`,
    `Papers.arxiv_2609_25595.isSupportTransition_eleven_four_two_thirds`,
    `Papers.arxiv_2609_25595.transitionMultiplicity_eleven_four_two_thirds`,
    `Papers.arxiv_2609_25595.isExceptionalPoint_eleven_four_two_thirds`.
* `reflection-note.tex`, Section 3 (lines 150–152) and Section 4
  (lines 161–166):
  * Boundary count distributions at $p = 1/3$ and $p = 2/3$ and non-equality of
    $M(11, 4, 1/3)$ and $M(11, 4, 2/3)$:
    `Papers.arxiv_2609_25595.basicWeight_eleven_1_2_4_5_11_one_third`,
    `Papers.arxiv_2609_25595.basicWeight_eleven_2_3_5_6_11_one_third`,
    `Papers.arxiv_2609_25595.basicWeight_eleven_1_2_4_5_11_one_third_support`,
    `Papers.arxiv_2609_25595.basicWeight_eleven_2_3_5_6_11_one_third_support`,
    `Papers.arxiv_2609_25595.isUniqueOptimalSupport_eleven_four_one_third`,
    `Papers.arxiv_2609_25595.maxAllOnesProb_eleven_four_one_third`,
    `Papers.arxiv_2609_25595.basicWeight_eleven_4_5_7_8_11_two_thirds`,
    `Papers.arxiv_2609_25595.basicWeight_eleven_5_6_8_9_11_two_thirds`,
    `Papers.arxiv_2609_25595.basicWeight_eleven_4_5_7_8_11_two_thirds_support`,
    `Papers.arxiv_2609_25595.basicWeight_eleven_5_6_8_9_11_two_thirds_support`,
    `Papers.arxiv_2609_25595.isUniqueOptimalSupport_eleven_four_two_thirds`,
    `Papers.arxiv_2609_25595.maxAllOnesProb_eleven_four_two_thirds`,
    `Papers.arxiv_2609_25595.maxAllOnesProb_eleven_four_one_third_ne_two_thirds`.
-/

public section

namespace Papers.arxiv_2609_25595

/-! ### The four adjacent paired bases for `n = 11`, `k = 4` and their reflections -/

private lemma isPairedBasis_eleven_four_of_pairs (a₀ a₁ : ℕ) (hsep : a₀ + 2 ≤ a₁)
    (hb₁ : a₁ + 1 < 11) :
    IsPairedBasis 11 4 ({a₀, a₀ + 1, a₁, a₁ + 1, 11} : Finset ℕ) := by
  rw [isPairedBasis_iff]
  refine ⟨⟨2, rfl⟩, by omega, ![a₀, a₁], ?_, ?_, ?_⟩
  · intro i j hij
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
    · exact absurd hij (lt_irrefl _)
    · exact hsep
    · exact absurd hij (by decide)
    · exact absurd hij (lt_irrefl _)
  · intro j
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
    · change a₀ + 1 < 11
      omega
    · exact hb₁
  · ext s
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_biUnion, Finset.mem_univ,
      true_and]
    rw [Fin.exists_fin_two]
    change (s = a₀ ∨ s = a₀ + 1 ∨ s = a₁ ∨ s = a₁ + 1 ∨ s = 11) ↔
      (s = 11 ∨ ((s = a₀ ∨ s = a₀ + 1) ∨ (s = a₁ ∨ s = a₁ + 1)))
    tauto

/-- The node set `{1, 2, 4, 5, 11}` (left-hand optimal support at `p = 1 / 3` for `n = 11`,
`k = 4`) is an even-$k$ paired basis with pair starts `![1, 4]`. -/
theorem isPairedBasis_eleven_four_1_2_4_5_11 :
    IsPairedBasis 11 4 ({1, 2, 4, 5, 11} : Finset ℕ) :=
  isPairedBasis_eleven_four_of_pairs 1 4 (by omega) (by omega)

/-- The node set `{2, 3, 5, 6, 11}` (right-hand optimal support at `p = 1 / 3` for `n = 11`,
`k = 4`) is an even-$k$ paired basis with pair starts `![2, 5]`. -/
theorem isPairedBasis_eleven_four_2_3_5_6_11 :
    IsPairedBasis 11 4 ({2, 3, 5, 6, 11} : Finset ℕ) :=
  isPairedBasis_eleven_four_of_pairs 2 5 (by omega) (by omega)

/-- The node set `{4, 5, 7, 8, 11}` (left-hand optimal support at `p = 2 / 3` for `n = 11`,
`k = 4`) is an even-$k$ paired basis with pair starts `![4, 7]`. -/
theorem isPairedBasis_eleven_four_4_5_7_8_11 :
    IsPairedBasis 11 4 ({4, 5, 7, 8, 11} : Finset ℕ) :=
  isPairedBasis_eleven_four_of_pairs 4 7 (by omega) (by omega)

/-- The node set `{5, 6, 8, 9, 11}` (right-hand optimal support at `p = 2 / 3` for `n = 11`,
`k = 4`) is an even-$k$ paired basis with pair starts `![5, 8]`. -/
theorem isPairedBasis_eleven_four_5_6_8_9_11 :
    IsPairedBasis 11 4 ({5, 6, 8, 9, 11} : Finset ℕ) :=
  isPairedBasis_eleven_four_of_pairs 5 8 (by omega) (by omega)

/-- Reflecting `{2, 3, 5, 6, 11}` on `{0, …, 11}` via `s ↦ 10 - s` (fixing `11`) yields
`{4, 5, 7, 8, 11}`. -/
@[simp, grind =]
theorem reflectBasis_eleven_2_3_5_6_11 :
    reflectBasis 11 ({2, 3, 5, 6, 11} : Finset ℕ) = {4, 5, 7, 8, 11} := by
  rw [reflectBasis_def, reflectNodes_def]
  decide

/-- Reflecting `{1, 2, 4, 5, 11}` on `{0, …, 11}` via `s ↦ 10 - s` (fixing `11`) yields
`{5, 6, 8, 9, 11}`. -/
@[simp, grind =]
theorem reflectBasis_eleven_1_2_4_5_11 :
    reflectBasis 11 ({1, 2, 4, 5, 11} : Finset ℕ) = {5, 6, 8, 9, 11} := by
  rw [reflectBasis_def, reflectNodes_def]
  decide

/-- Reflecting `{4, 5, 7, 8, 11}` on `{0, …, 11}` via `s ↦ 10 - s` (fixing `11`) yields
`{2, 3, 5, 6, 11}`. -/
@[simp, grind =]
theorem reflectBasis_eleven_4_5_7_8_11 :
    reflectBasis 11 ({4, 5, 7, 8, 11} : Finset ℕ) = {2, 3, 5, 6, 11} := by
  rw [reflectBasis_def, reflectNodes_def]
  decide

/-- Reflecting `{5, 6, 8, 9, 11}` on `{0, …, 11}` via `s ↦ 10 - s` (fixing `11`) yields
`{1, 2, 4, 5, 11}`. -/
@[simp, grind =]
theorem reflectBasis_eleven_5_6_8_9_11 :
    reflectBasis 11 ({5, 6, 8, 9, 11} : Finset ℕ) = {1, 2, 4, 5, 11} := by
  rw [reflectBasis_def, reflectNodes_def]
  decide

/-! ### Degree-4 basic weight expansions and exceptional transitions at `1 / 3` and `2 / 3` -/

private lemma eq_basicWeight_eleven_of_five_moments
    {s₀ s₁ s₂ s₃ : ℕ} (h₀₁ : s₀ < s₁) (h₁₂ : s₁ < s₂) (h₂₃ : s₂ < s₃) (h₃ : s₃ < 11)
    {p : ℝ} {w : ℕ → ℝ}
    (hsupp : ∀ s ∉ ({s₀, s₁, s₂, s₃, 11} : Finset ℕ), w s = 0)
    (hmom : ∀ r < 5,
      w s₀ * (s₀.choose r : ℝ) + w s₁ * (s₁.choose r : ℝ) + w s₂ * (s₂.choose r : ℝ) +
        w s₃ * (s₃.choose r : ℝ) + w 11 * ((11 : ℕ).choose r : ℝ) =
      ((11 : ℕ).choose r : ℝ) * p ^ r) :
    basicWeight 11 ({s₀, s₁, s₂, s₃, 11} : Finset ℕ) p = w := by
  have h0 : s₀ ∉ ({s₁, s₂, s₃, 11} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have h1 : s₁ ∉ ({s₂, s₃, 11} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have h2 : s₂ ∉ ({s₃, 11} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have h3 : s₃ ∉ ({11} : Finset ℕ) := by
    simp only [Finset.mem_singleton]
    omega
  have hcard : ({s₀, s₁, s₂, s₃, 11} : Finset ℕ).card = 5 := by
    rw [Finset.card_insert_of_notMem h0, Finset.card_insert_of_notMem h1,
      Finset.card_insert_of_notMem h2, Finset.card_insert_of_notMem h3, Finset.card_singleton]
  refine (eq_basicWeight_of_isSignedMomentSolution ?_).symm
  rw [isSignedMomentSolution_iff, hcard]
  refine ⟨hsupp, fun r hr ↦ ?_⟩
  rw [Finset.sum_insert h0, Finset.sum_insert h1, Finset.sum_insert h2,
    Finset.sum_insert h3, Finset.sum_singleton]
  linarith [hmom r hr]

private lemma cast_choose_eq_descPochhammer (s r : ℕ) :
    (s.choose r : ℝ) = (r.factorial : ℝ)⁻¹ * (descPochhammer ℝ r).eval (s : ℝ) := by
  rw [← eval_binomPoly_nat, binomPoly_def, Polynomial.eval_mul, Polynomial.eval_C]

private noncomputable def leftOneThirdWeight (p : ℝ) (s : ℕ) : ℝ :=
  let t : ℝ := 1 / 3 - p
  if s = 1 then t * (22 / 9 + 11 / 3 * t + 44 * t ^ 2 + 66 * t ^ 3)
  else if s = 2 then
    110 / 243 - 55 / 27 * t + 220 / 27 * t ^ 2 - 715 / 9 * t ^ 3 - 440 / 3 * t ^ 4
  else if s = 4 then t * (440 / 63 - 110 / 3 * t + 55 * t ^ 2 + 1320 / 7 * t ^ 3)
  else if s = 5 then 44 / 81 - 22 / 3 * t + 220 / 9 * t ^ 2 - 55 / 3 * t ^ 3 - 110 * t ^ 4
  else if s = 11 then
    1 / 243 - 11 / 189 * t + 11 / 27 * t ^ 2 - 11 / 9 * t ^ 3 + 44 / 21 * t ^ 4
  else 0

private noncomputable def rightOneThirdWeight (p : ℝ) (s : ℕ) : ℝ :=
  let u : ℝ := p - 1 / 3
  if s = 2 then
    110 / 243 - 55 / 9 * u + 715 / 27 * u ^ 2 - 1375 / 18 * u ^ 3 + 220 / 3 * u ^ 4
  else if s = 3 then u * (55 / 9 - 110 / 3 * u + 605 / 4 * u ^ 2 - 165 * u ^ 3)
  else if s = 5 then 44 / 81 - 44 / 9 * u + 55 / 9 * u ^ 2 - 440 / 3 * u ^ 3 + 220 * u ^ 4
  else if s = 6 then u * (44 / 9 + 11 / 3 * u + 143 / 2 * u ^ 2 - 132 * u ^ 3)
  else if s = 11 then 1 / 243 + 11 / 27 * u ^ 2 + 11 / 36 * u ^ 3 + 11 / 3 * u ^ 4
  else 0

private lemma basicWeight_eleven_1_2_4_5_11_eq (p : ℝ) :
    basicWeight 11 ({1, 2, 4, 5, 11} : Finset ℕ) p = leftOneThirdWeight p := by
  refine eq_basicWeight_eleven_of_five_moments (by omega) (by omega) (by omega) (by omega)
    (fun s hs ↦ ?_) (fun r hr ↦ ?_)
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
    rcases hs with ⟨h1, h2, h4, h5, h11⟩
    simp [leftOneThirdWeight, h1, h2, h4, h5, h11]
  · simp_rw [cast_choose_eq_descPochhammer]
    interval_cases r <;>
      · dsimp only [leftOneThirdWeight]
        norm_num [descPochhammer_succ_eval, descPochhammer_zero, Nat.factorial_succ]
        ring

private lemma basicWeight_eleven_2_3_5_6_11_eq (p : ℝ) :
    basicWeight 11 ({2, 3, 5, 6, 11} : Finset ℕ) p = rightOneThirdWeight p := by
  refine eq_basicWeight_eleven_of_five_moments (by omega) (by omega) (by omega) (by omega)
    (fun s hs ↦ ?_) (fun r hr ↦ ?_)
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
    rcases hs with ⟨h2, h3, h5, h6, h11⟩
    simp [rightOneThirdWeight, h2, h3, h5, h6, h11]
  · simp_rw [cast_choose_eq_descPochhammer]
    interval_cases r <;>
      · dsimp only [rightOneThirdWeight]
        norm_num [descPochhammer_succ_eval, descPochhammer_zero, Nat.factorial_succ]
        ring

private lemma pow_bounds_of_Ioo_thirtieth {v : ℝ} (hv0 : 0 < v) (hv_lt : v < 1 / 30) :
    0 ≤ v ^ 2 ∧ v ^ 2 < 1 / 900 ∧ 0 ≤ v ^ 3 ∧ v ^ 3 < 1 / 27000 ∧
      0 ≤ v ^ 4 ∧ v ^ 4 < 1 / 810000 := by
  have hv2_nn : 0 ≤ v ^ 2 := sq_nonneg v
  have hv2_lt : v ^ 2 < 1 / 900 := by nlinarith
  have hv3_nn : 0 ≤ v ^ 3 := pow_nonneg hv0.le 3
  have hv3_lt : v ^ 3 < 1 / 27000 := by
    have h3 : v ^ 3 = v ^ 2 * v := by ring
    nlinarith
  have hv4_nn : 0 ≤ v ^ 4 := pow_nonneg hv0.le 4
  have hv4_lt : v ^ 4 < 1 / 810000 := by
    have h4 : v ^ 4 = v ^ 3 * v := by ring
    nlinarith
  exact ⟨hv2_nn, hv2_lt, hv3_nn, hv3_lt, hv4_nn, hv4_lt⟩

private lemma forall_basicWeight_pos_1_2_4_5_11_of_mem_Ioo {p : ℝ}
    (hp : p ∈ Set.Ioo (3 / 10 : ℝ) (1 / 3)) :
    ∀ s ∈ ({1, 2, 4, 5, 11} : Finset ℕ),
      0 < basicWeight 11 ({1, 2, 4, 5, 11} : Finset ℕ) p s := by
  let t : ℝ := 1 / 3 - p
  have ht0 : 0 < t := by dsimp [t]; linarith [hp.2]
  have ht_lt : t < 1 / 30 := by dsimp [t]; linarith [hp.1]
  rcases pow_bounds_of_Ioo_thirtieth ht0 ht_lt with
    ⟨ht2_nn, _, ht3_nn, ht3_lt, ht4_nn, ht4_lt⟩
  intro s hs
  rw [basicWeight_eleven_1_2_4_5_11_eq p]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · change 0 < t * (22 / 9 + 11 / 3 * t + 44 * t ^ 2 + 66 * t ^ 3)
    exact mul_pos ht0 (by linarith)
  · change 0 < 110 / 243 - 55 / 27 * t + 220 / 27 * t ^ 2 - 715 / 9 * t ^ 3 - 440 / 3 * t ^ 4
    linarith
  · change 0 < t * (440 / 63 - 110 / 3 * t + 55 * t ^ 2 + 1320 / 7 * t ^ 3)
    exact mul_pos ht0 (by linarith)
  · change 0 < 44 / 81 - 22 / 3 * t + 220 / 9 * t ^ 2 - 55 / 3 * t ^ 3 - 110 * t ^ 4
    linarith
  · change 0 < 1 / 243 - 11 / 189 * t + 11 / 27 * t ^ 2 - 11 / 9 * t ^ 3 + 44 / 21 * t ^ 4
    linarith

private lemma forall_basicWeight_pos_2_3_5_6_11_of_mem_Ioo {p : ℝ}
    (hp : p ∈ Set.Ioo (1 / 3 : ℝ) (11 / 30)) :
    ∀ s ∈ ({2, 3, 5, 6, 11} : Finset ℕ),
      0 < basicWeight 11 ({2, 3, 5, 6, 11} : Finset ℕ) p s := by
  let u : ℝ := p - 1 / 3
  have hu0 : 0 < u := by dsimp [u]; linarith [hp.1]
  have hu_lt : u < 1 / 30 := by dsimp [u]; linarith [hp.2]
  rcases pow_bounds_of_Ioo_thirtieth hu0 hu_lt with
    ⟨hu2_nn, _, hu3_nn, hu3_lt, hu4_nn, _⟩
  intro s hs
  rw [basicWeight_eleven_2_3_5_6_11_eq p]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · change 0 < 110 / 243 - 55 / 9 * u + 715 / 27 * u ^ 2 - 1375 / 18 * u ^ 3 + 220 / 3 * u ^ 4
    linarith
  · change 0 < u * (55 / 9 - 110 / 3 * u + 605 / 4 * u ^ 2 - 165 * u ^ 3)
    exact mul_pos hu0 (by linarith)
  · change 0 < 44 / 81 - 44 / 9 * u + 55 / 9 * u ^ 2 - 440 / 3 * u ^ 3 + 220 * u ^ 4
    linarith
  · change 0 < u * (44 / 9 + 11 / 3 * u + 143 / 2 * u ^ 2 - 132 * u ^ 3)
    exact mul_pos hu0 (by linarith)
  · change 0 < 1 / 243 + 11 / 27 * u ^ 2 + 11 / 36 * u ^ 3 + 11 / 3 * u ^ 4
    linarith

/-- On the open interval `(3 / 10, 1 / 3)`, `{1, 2, 4, 5, 11}` has strictly positive basic weights
and is the unique optimal support for `n = 11`, `k = 4`. -/
theorem isUniqueOptimalSupport_eleven_four_left_one_third {p : ℝ}
    (hp : p ∈ Set.Ioo (3 / 10 : ℝ) (1 / 3)) :
    IsUniqueOptimalSupport 11 4 p ({1, 2, 4, 5, 11} : Finset ℕ) :=
  isPairedBasis_eleven_four_1_2_4_5_11.isUniqueOptimalSupport_of_forall_pos
    (forall_basicWeight_pos_1_2_4_5_11_of_mem_Ioo hp)

/-- On the open interval `(1 / 3, 11 / 30)`, `{2, 3, 5, 6, 11}` has strictly positive basic weights
and is the unique optimal support for `n = 11`, `k = 4`. -/
theorem isUniqueOptimalSupport_eleven_four_right_one_third {p : ℝ}
    (hp : p ∈ Set.Ioo (1 / 3 : ℝ) (11 / 30)) :
    IsUniqueOptimalSupport 11 4 p ({2, 3, 5, 6, 11} : Finset ℕ) :=
  isPairedBasis_eleven_four_2_3_5_6_11.isUniqueOptimalSupport_of_forall_pos
    (forall_basicWeight_pos_2_3_5_6_11_of_mem_Ioo hp)

/-- On the open interval `(19 / 30, 2 / 3)`, `{4, 5, 7, 8, 11}` has strictly positive basic weights
and is the unique optimal support for `n = 11`, `k = 4`. -/
theorem isUniqueOptimalSupport_eleven_four_left_two_thirds {p : ℝ}
    (hp : p ∈ Set.Ioo (19 / 30 : ℝ) (2 / 3)) :
    IsUniqueOptimalSupport 11 4 p ({4, 5, 7, 8, 11} : Finset ℕ) := by
  have h1p : 1 - p ∈ Set.Ioo (1 / 3 : ℝ) (11 / 30) := ⟨by linarith [hp.2], by linarith [hp.1]⟩
  have h1p01 : 1 - p ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hp.2], by linarith [hp.1]⟩
  have hpos := (isPairedBasis_eleven_four_2_3_5_6_11.forall_basicWeight_pos_reflectBasis_iff
    h1p01).mpr (forall_basicWeight_pos_2_3_5_6_11_of_mem_Ioo h1p)
  rw [reflectBasis_eleven_2_3_5_6_11, sub_sub_cancel] at hpos
  exact isPairedBasis_eleven_four_4_5_7_8_11.isUniqueOptimalSupport_of_forall_pos hpos

/-- On the open interval `(2 / 3, 7 / 10)`, `{5, 6, 8, 9, 11}` has strictly positive basic weights
and is the unique optimal support for `n = 11`, `k = 4`. -/
theorem isUniqueOptimalSupport_eleven_four_right_two_thirds {p : ℝ}
    (hp : p ∈ Set.Ioo (2 / 3 : ℝ) (7 / 10)) :
    IsUniqueOptimalSupport 11 4 p ({5, 6, 8, 9, 11} : Finset ℕ) := by
  have h1p : 1 - p ∈ Set.Ioo (3 / 10 : ℝ) (1 / 3) := ⟨by linarith [hp.2], by linarith [hp.1]⟩
  have h1p01 : 1 - p ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hp.2], by linarith [hp.1]⟩
  have hpos := (isPairedBasis_eleven_four_1_2_4_5_11.forall_basicWeight_pos_reflectBasis_iff
    h1p01).mpr (forall_basicWeight_pos_1_2_4_5_11_of_mem_Ioo h1p)
  rw [reflectBasis_eleven_1_2_4_5_11, sub_sub_cancel] at hpos
  exact isPairedBasis_eleven_four_5_6_8_9_11.isUniqueOptimalSupport_of_forall_pos hpos

/-- For `n = 11` and `k = 4`, `p = 1 / 3` is a support transition from `{1, 2, 4, 5, 11}` on its
left to `{2, 3, 5, 6, 11}` on its right. -/
theorem isSupportTransition_eleven_four_one_third :
    IsSupportTransition 11 4 (1 / 3 : ℝ)
      ({1, 2, 4, 5, 11} : Finset ℕ) ({2, 3, 5, 6, 11} : Finset ℕ) := by
  rw [isSupportTransition_iff]
  refine ⟨by norm_num, by decide, 1 / 30, by norm_num, ?_, ?_, ?_⟩
  · intro p hp
    exact ⟨by linarith [hp.1], by linarith [hp.2]⟩
  · intro p hp
    exact isUniqueOptimalSupport_eleven_four_left_one_third
      ⟨by linarith [hp.1], hp.2⟩
  · intro p hp
    exact isUniqueOptimalSupport_eleven_four_right_one_third
      ⟨hp.1, by linarith [hp.2]⟩

/-- The support transition `{1, 2, 4, 5, 11} ⟶ {2, 3, 5, 6, 11}` at `p = 1 / 3` replaces two
nodes (`{1, 4}` by `{3, 6}`) and therefore has multiplicity `2`. -/
theorem transitionMultiplicity_eleven_four_one_third :
    transitionMultiplicity ({1, 2, 4, 5, 11} : Finset ℕ) ({2, 3, 5, 6, 11} : Finset ℕ) = 2 := by
  rw [transitionMultiplicity_def]
  decide

/-- For `n = 11` and `k = 4`, `p = 1 / 3` is an exceptional support-transition point (having
transition multiplicity `2 > 1`). -/
theorem isExceptionalPoint_eleven_four_one_third :
    IsExceptionalPoint 11 4 (1 / 3 : ℝ) := by
  rw [isExceptionalPoint_iff]
  refine ⟨{1, 2, 4, 5, 11}, {2, 3, 5, 6, 11}, isSupportTransition_eleven_four_one_third, ?_⟩
  rw [transitionMultiplicity_eleven_four_one_third]
  omega

/-- By transition reflection from `p = 1 / 3`, `p = 2 / 3` is a support transition for `n = 11`,
`k = 4` from `{4, 5, 7, 8, 11}` on its left to `{5, 6, 8, 9, 11}` on its right. -/
theorem isSupportTransition_eleven_four_two_thirds :
    IsSupportTransition 11 4 (2 / 3 : ℝ)
      ({4, 5, 7, 8, 11} : Finset ℕ) ({5, 6, 8, 9, 11} : Finset ℕ) := by
  have href := isSupportTransition_eleven_four_one_third.reflect ⟨2, rfl⟩ (by omega) (by omega)
  rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num, reflectBasis_eleven_2_3_5_6_11,
    reflectBasis_eleven_1_2_4_5_11] at href
  exact href

/-- The reflected support transition `{4, 5, 7, 8, 11} ⟶ {5, 6, 8, 9, 11}` at `p = 2 / 3` has
multiplicity `2`. -/
theorem transitionMultiplicity_eleven_four_two_thirds :
    transitionMultiplicity ({4, 5, 7, 8, 11} : Finset ℕ) ({5, 6, 8, 9, 11} : Finset ℕ) = 2 := by
  have hmult := isSupportTransition_eleven_four_one_third.transitionMultiplicity_reflectBasis
    ⟨2, rfl⟩ (by omega) (by omega)
  rwa [reflectBasis_eleven_2_3_5_6_11, reflectBasis_eleven_1_2_4_5_11,
    transitionMultiplicity_eleven_four_one_third] at hmult

/-- For `n = 11` and `k = 4`, `p = 2 / 3` is the reflected exceptional partner of `p = 1 / 3`. -/
theorem isExceptionalPoint_eleven_four_two_thirds :
    IsExceptionalPoint 11 4 (2 / 3 : ℝ) := by
  have href := isExceptionalPoint_eleven_four_one_third.reflect ⟨2, rfl⟩ (by omega) (by omega)
  rwa [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num] at href

/-! ### Exact boundary count probabilities and distinct objective values -/

/-- At `p = 1 / 3`, the basic weight distribution of `{1, 2, 4, 5, 11}` assigns probabilities
`110 / 243`, `44 / 81`, and `1 / 243` to counts `2`, `5`, and `11`, and `0` to all other counts. -/
theorem basicWeight_eleven_1_2_4_5_11_one_third (s : ℕ) :
    basicWeight 11 ({1, 2, 4, 5, 11} : Finset ℕ) (1 / 3 : ℝ) s =
      if s = 2 then 110 / 243
      else if s = 5 then 44 / 81
      else if s = 11 then 1 / 243
      else 0 := by
  rw [basicWeight_eleven_1_2_4_5_11_eq (1 / 3 : ℝ)]
  dsimp only [leftOneThirdWeight]
  rw [sub_self]
  by_cases h1 : s = 1
  · subst h1; norm_num
  · by_cases h2 : s = 2
    · subst h2; norm_num
    · by_cases h4 : s = 4
      · subst h4; norm_num
      · by_cases h5 : s = 5
        · subst h5; norm_num
        · by_cases h11 : s = 11
          · subst h11; norm_num
          · simp [h1, h2, h4, h5, h11]

/-- At `p = 1 / 3`, the basic weight distribution of `{2, 3, 5, 6, 11}` assigns probabilities
`110 / 243`, `44 / 81`, and `1 / 243` to counts `2`, `5`, and `11`, and `0` to all other counts. -/
theorem basicWeight_eleven_2_3_5_6_11_one_third (s : ℕ) :
    basicWeight 11 ({2, 3, 5, 6, 11} : Finset ℕ) (1 / 3 : ℝ) s =
      if s = 2 then 110 / 243
      else if s = 5 then 44 / 81
      else if s = 11 then 1 / 243
      else 0 := by
  rw [basicWeight_eleven_2_3_5_6_11_eq (1 / 3 : ℝ)]
  dsimp only [rightOneThirdWeight]
  rw [sub_self]
  by_cases h2 : s = 2
  · subst h2; norm_num
  · by_cases h3 : s = 3
    · subst h3; norm_num
    · by_cases h5 : s = 5
      · subst h5; norm_num
      · by_cases h6 : s = 6
        · subst h6; norm_num
        · by_cases h11 : s = 11
          · subst h11; norm_num
          · simp [h2, h3, h5, h6, h11]

/-- Exact nonzero boundary count probabilities `(110 / 243, 44 / 81, 1 / 243)` on `{2, 5, 11}` and
vanishing outside `{2, 5, 11}` for the left-hand basis `{1, 2, 4, 5, 11}` at `p = 1 / 3`. -/
theorem basicWeight_eleven_1_2_4_5_11_one_third_support :
    (basicWeight 11 ({1, 2, 4, 5, 11} : Finset ℕ) (1 / 3 : ℝ) 2,
      basicWeight 11 ({1, 2, 4, 5, 11} : Finset ℕ) (1 / 3 : ℝ) 5,
      basicWeight 11 ({1, 2, 4, 5, 11} : Finset ℕ) (1 / 3 : ℝ) 11) =
        (110 / 243, 44 / 81, 1 / 243) ∧
      ∀ s ∉ ({2, 5, 11} : Finset ℕ),
        basicWeight 11 ({1, 2, 4, 5, 11} : Finset ℕ) (1 / 3 : ℝ) s = 0 := by
  refine ⟨?_, fun s hs ↦ ?_⟩
  · rw [basicWeight_eleven_1_2_4_5_11_one_third, basicWeight_eleven_1_2_4_5_11_one_third,
      basicWeight_eleven_1_2_4_5_11_one_third]
    norm_num
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
    rcases hs with ⟨h2, h5, h11⟩
    rw [basicWeight_eleven_1_2_4_5_11_one_third]
    simp [h2, h5, h11]

/-- Exact nonzero boundary count probabilities `(110 / 243, 44 / 81, 1 / 243)` on `{2, 5, 11}` and
vanishing outside `{2, 5, 11}` for the right-hand basis `{2, 3, 5, 6, 11}` at `p = 1 / 3`. -/
theorem basicWeight_eleven_2_3_5_6_11_one_third_support :
    (basicWeight 11 ({2, 3, 5, 6, 11} : Finset ℕ) (1 / 3 : ℝ) 2,
      basicWeight 11 ({2, 3, 5, 6, 11} : Finset ℕ) (1 / 3 : ℝ) 5,
      basicWeight 11 ({2, 3, 5, 6, 11} : Finset ℕ) (1 / 3 : ℝ) 11) =
        (110 / 243, 44 / 81, 1 / 243) ∧
      ∀ s ∉ ({2, 5, 11} : Finset ℕ),
        basicWeight 11 ({2, 3, 5, 6, 11} : Finset ℕ) (1 / 3 : ℝ) s = 0 := by
  refine ⟨?_, fun s hs ↦ ?_⟩
  · rw [basicWeight_eleven_2_3_5_6_11_one_third, basicWeight_eleven_2_3_5_6_11_one_third,
      basicWeight_eleven_2_3_5_6_11_one_third]
    norm_num
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
    rcases hs with ⟨h2, h5, h11⟩
    rw [basicWeight_eleven_2_3_5_6_11_one_third]
    simp [h2, h5, h11]

private lemma isFeasibleAt_eleven_1_2_4_5_11_one_third :
    IsFeasibleAt 11 ({1, 2, 4, 5, 11} : Finset ℕ) (1 / 3 : ℝ) := by
  rw [isFeasibleAt_iff]
  intro s _
  rw [basicWeight_eleven_1_2_4_5_11_one_third s]
  split_ifs <;> norm_num

/-- At the boundary parameter `p = 1 / 3` for `n = 11`, `k = 4`, the unique optimal count
distribution is supported on the three-node intersection `{2, 5, 11}`. -/
theorem isUniqueOptimalSupport_eleven_four_one_third :
    IsUniqueOptimalSupport 11 4 (1 / 3 : ℝ) ({2, 5, 11} : Finset ℕ) := by
  rw [isUniqueOptimalSupport_iff]
  refine ⟨basicWeight 11 ({1, 2, 4, 5, 11} : Finset ℕ) (1 / 3 : ℝ),
    fun _ ↦ isPairedBasis_eleven_four_1_2_4_5_11.optimal_countDist_iff
      isFeasibleAt_eleven_1_2_4_5_11_one_third, ?_⟩
  ext s
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
  rw [basicWeight_eleven_1_2_4_5_11_one_third]
  constructor
  · rintro ⟨_, hne⟩
    by_cases h2 : s = 2
    · exact Or.inl h2
    · by_cases h5 : s = 5
      · exact Or.inr (Or.inl h5)
      · by_cases h11 : s = 11
        · exact Or.inr (Or.inr h11)
        · simp [h2, h5, h11] at hne
  · rintro (rfl | rfl | rfl) <;> norm_num

/-- At `p = 1 / 3`, the extremal all-ones probability `M(11, 4, 1 / 3)` equals `1 / 243`. -/
theorem maxAllOnesProb_eleven_four_one_third :
    maxAllOnesProb 11 4 (1 / 3 : ℝ) = 1 / 243 := by
  rw [isPairedBasis_eleven_four_1_2_4_5_11.maxAllOnesProb_eq_basicWeight_last (by omega)
    isFeasibleAt_eleven_1_2_4_5_11_one_third, basicWeight_eleven_1_2_4_5_11_one_third]
  norm_num

private noncomputable def twoThirdsBoundaryWeight (s : ℕ) : ℝ :=
  if s = 5 then 22 / 81
  else if s = 8 then 55 / 81
  else if s = 11 then 4 / 81
  else 0

private lemma basicWeight_two_thirds_of_subset
    {s₀ s₁ s₂ s₃ : ℕ} (h₀₁ : s₀ < s₁) (h₁₂ : s₁ < s₂) (h₂₃ : s₂ < s₃) (h₃ : s₃ < 11)
    (h5 : 5 ∈ ({s₀, s₁, s₂, s₃, 11} : Finset ℕ))
    (h8 : 8 ∈ ({s₀, s₁, s₂, s₃, 11} : Finset ℕ)) :
    basicWeight 11 ({s₀, s₁, s₂, s₃, 11} : Finset ℕ) (2 / 3 : ℝ) = twoThirdsBoundaryWeight := by
  have h0 : s₀ ∉ ({s₁, s₂, s₃, 11} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have h1 : s₁ ∉ ({s₂, s₃, 11} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have h2 : s₂ ∉ ({s₃, 11} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have h3 : s₃ ∉ ({11} : Finset ℕ) := by
    simp only [Finset.mem_singleton]; omega
  have hcard : ({s₀, s₁, s₂, s₃, 11} : Finset ℕ).card = 5 := by
    rw [Finset.card_insert_of_notMem h0, Finset.card_insert_of_notMem h1,
      Finset.card_insert_of_notMem h2, Finset.card_insert_of_notMem h3, Finset.card_singleton]
  have hsub : ({5, 8, 11} : Finset ℕ) ⊆ ({s₀, s₁, s₂, s₃, 11} : Finset ℕ) := by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · exact h5
    · exact h8
    · simp
  refine (eq_basicWeight_of_isSignedMomentSolution ?_).symm
  rw [isSignedMomentSolution_iff, hcard]
  refine ⟨fun s hs ↦ ?_, fun r hr ↦ ?_⟩
  · have hs' : s ∉ ({5, 8, 11} : Finset ℕ) := fun hmem ↦ hs (hsub hmem)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs'
    rcases hs' with ⟨hn5, hn8, hn11⟩
    simp [twoThirdsBoundaryWeight, hn5, hn8, hn11]
  · rw [← Finset.sum_subset hsub (fun s _ hs ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
      rcases hs with ⟨hn5, hn8, hn11⟩
      simp [twoThirdsBoundaryWeight, hn5, hn8, hn11])]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp_rw [cast_choose_eq_descPochhammer]
    interval_cases r <;>
      · dsimp only [twoThirdsBoundaryWeight]
        norm_num [descPochhammer_succ_eval, descPochhammer_zero, Nat.factorial_succ]

/-- At `p = 2 / 3`, the basic weight distribution of `{4, 5, 7, 8, 11}` assigns probabilities
`22 / 81`, `55 / 81`, and `4 / 81` to counts `5`, `8`, and `11`, and `0` to all other counts. -/
theorem basicWeight_eleven_4_5_7_8_11_two_thirds (s : ℕ) :
    basicWeight 11 ({4, 5, 7, 8, 11} : Finset ℕ) (2 / 3 : ℝ) s =
      if s = 5 then 22 / 81
      else if s = 8 then 55 / 81
      else if s = 11 then 4 / 81
      else 0 :=
  congrFun (basicWeight_two_thirds_of_subset (by omega) (by omega) (by omega) (by omega)
    (by decide) (by decide)) s

/-- At `p = 2 / 3`, the basic weight distribution of `{5, 6, 8, 9, 11}` assigns probabilities
`22 / 81`, `55 / 81`, and `4 / 81` to counts `5`, `8`, and `11`, and `0` to all other counts. -/
theorem basicWeight_eleven_5_6_8_9_11_two_thirds (s : ℕ) :
    basicWeight 11 ({5, 6, 8, 9, 11} : Finset ℕ) (2 / 3 : ℝ) s =
      if s = 5 then 22 / 81
      else if s = 8 then 55 / 81
      else if s = 11 then 4 / 81
      else 0 :=
  congrFun (basicWeight_two_thirds_of_subset (by omega) (by omega) (by omega) (by omega)
    (by decide) (by decide)) s

/-- Exact nonzero boundary count probabilities `(22 / 81, 55 / 81, 4 / 81)` on `{5, 8, 11}` and
vanishing outside `{5, 8, 11}` for the left-hand basis `{4, 5, 7, 8, 11}` at `p = 2 / 3`. -/
theorem basicWeight_eleven_4_5_7_8_11_two_thirds_support :
    (basicWeight 11 ({4, 5, 7, 8, 11} : Finset ℕ) (2 / 3 : ℝ) 5,
      basicWeight 11 ({4, 5, 7, 8, 11} : Finset ℕ) (2 / 3 : ℝ) 8,
      basicWeight 11 ({4, 5, 7, 8, 11} : Finset ℕ) (2 / 3 : ℝ) 11) =
        (22 / 81, 55 / 81, 4 / 81) ∧
      ∀ s ∉ ({5, 8, 11} : Finset ℕ),
        basicWeight 11 ({4, 5, 7, 8, 11} : Finset ℕ) (2 / 3 : ℝ) s = 0 := by
  refine ⟨?_, fun s hs ↦ ?_⟩
  · simp [basicWeight_eleven_4_5_7_8_11_two_thirds]
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
    rcases hs with ⟨h5, h8, h11⟩
    simp [basicWeight_eleven_4_5_7_8_11_two_thirds, h5, h8, h11]

/-- Exact nonzero boundary count probabilities `(22 / 81, 55 / 81, 4 / 81)` on `{5, 8, 11}` and
vanishing outside `{5, 8, 11}` for the right-hand basis `{5, 6, 8, 9, 11}` at `p = 2 / 3`. -/
theorem basicWeight_eleven_5_6_8_9_11_two_thirds_support :
    (basicWeight 11 ({5, 6, 8, 9, 11} : Finset ℕ) (2 / 3 : ℝ) 5,
      basicWeight 11 ({5, 6, 8, 9, 11} : Finset ℕ) (2 / 3 : ℝ) 8,
      basicWeight 11 ({5, 6, 8, 9, 11} : Finset ℕ) (2 / 3 : ℝ) 11) =
        (22 / 81, 55 / 81, 4 / 81) ∧
      ∀ s ∉ ({5, 8, 11} : Finset ℕ),
        basicWeight 11 ({5, 6, 8, 9, 11} : Finset ℕ) (2 / 3 : ℝ) s = 0 := by
  refine ⟨?_, fun s hs ↦ ?_⟩
  · simp [basicWeight_eleven_5_6_8_9_11_two_thirds]
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
    rcases hs with ⟨h5, h8, h11⟩
    simp [basicWeight_eleven_5_6_8_9_11_two_thirds, h5, h8, h11]

private lemma isFeasibleAt_eleven_4_5_7_8_11_two_thirds :
    IsFeasibleAt 11 ({4, 5, 7, 8, 11} : Finset ℕ) (2 / 3 : ℝ) := by
  rw [isFeasibleAt_iff]
  intro s _
  rw [basicWeight_eleven_4_5_7_8_11_two_thirds s]
  split_ifs <;> norm_num

/-- At the boundary parameter `p = 2 / 3` for `n = 11`, `k = 4`, the unique optimal count
distribution is supported on the three-node intersection `{5, 8, 11}`. -/
theorem isUniqueOptimalSupport_eleven_four_two_thirds :
    IsUniqueOptimalSupport 11 4 (2 / 3 : ℝ) ({5, 8, 11} : Finset ℕ) := by
  rw [isUniqueOptimalSupport_iff]
  refine ⟨basicWeight 11 ({4, 5, 7, 8, 11} : Finset ℕ) (2 / 3 : ℝ),
    fun _ ↦ isPairedBasis_eleven_four_4_5_7_8_11.optimal_countDist_iff
      isFeasibleAt_eleven_4_5_7_8_11_two_thirds, ?_⟩
  ext s
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton,
    basicWeight_eleven_4_5_7_8_11_two_thirds]
  constructor
  · rintro ⟨_, hne⟩
    by_cases h5 : s = 5
    · exact Or.inl h5
    · by_cases h8 : s = 8
      · exact Or.inr (Or.inl h8)
      · by_cases h11 : s = 11
        · exact Or.inr (Or.inr h11)
        · simp [h5, h8, h11] at hne
  · rintro (rfl | rfl | rfl) <;> norm_num

/-- At `p = 2 / 3`, the extremal all-ones probability `M(11, 4, 2 / 3)` equals `4 / 81`. -/
theorem maxAllOnesProb_eleven_four_two_thirds :
    maxAllOnesProb 11 4 (2 / 3 : ℝ) = 4 / 81 := by
  rw [isPairedBasis_eleven_four_4_5_7_8_11.maxAllOnesProb_eq_basicWeight_last (by omega)
    isFeasibleAt_eleven_4_5_7_8_11_two_thirds]
  simp [basicWeight_eleven_4_5_7_8_11_two_thirds]

/-- Reflection of optimal supports does not equate the extremal objective values at `p` and
`1 - p`: for `n = 11`, `k = 4`, and `p = 1 / 3`, `M(11, 4, 1 / 3) = 1 / 243` differs from
`M(11, 4, 1 - 1 / 3) = 4 / 81`. -/
theorem maxAllOnesProb_eleven_four_one_third_ne_two_thirds :
    maxAllOnesProb 11 4 (1 / 3 : ℝ) ≠ maxAllOnesProb 11 4 (1 - (1 / 3 : ℝ)) := by
  rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num, maxAllOnesProb_eleven_four_one_third,
    maxAllOnesProb_eleven_four_two_thirds]
  norm_num

end Papers.arxiv_2609_25595

end

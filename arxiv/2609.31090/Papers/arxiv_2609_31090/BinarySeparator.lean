module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrés Cristi, Matteo Russo, Jiechen Zhang,
   "Moment Ambiguity and the Limits of Robust Stochastic Optimization", arXiv:2609.31090 (v3),
   https://arxiv.org/abs/2609.31090v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_31090.BinarySeparatorWeights

/-!
# Binary Separator Distributions, All-Moment Matching, and Quantitative Atom Bounds

This module constructs the limiting binary separator probability measures `binaryNu` (`ν`) and
`binaryMu` (`μ`) on disjoint alternating support sets `evenAtomSet` and `oddAtomSet`, proves that
both measures have finite moments of every order and agree on all moments, establishes explicit
normalizer and atom probability bounds, and packages the main binary separator theorems under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_31090.binaryPosNormalizer`,
  `Papers.arxiv_2609_31090.binaryNegNormalizer`,
  `Papers.arxiv_2609_31090.binaryNormalizer`: positive, negative, and common normalizers
  `W^+ = W^- = W ∈ (0, ∞)`.
* `Papers.arxiv_2609_31090.binaryNuProb`, `Papers.arxiv_2609_31090.binaryMuProb`,
  `Papers.arxiv_2609_31090.binaryNu`, `Papers.arxiv_2609_31090.binaryMu`: atom probability
  masses `p_j`, `q_j` and discrete distributions `ν`, `μ` on `evenAtomSet` and `oddAtomSet`.
* `Papers.arxiv_2609_31090.hasAllMoments_binaryNu`,
  `Papers.arxiv_2609_31090.hasAllMoments_binaryMu`,
  `Papers.arxiv_2609_31090.momentEquivalent_binaryMu_binaryNu`: finite moments of every order
  and exact all-moment equivalence.
* `Papers.arxiv_2609_31090.le_binaryNormalizer`,
  `Papers.arxiv_2609_31090.binaryNormalizer_le`,
  `Papers.arxiv_2609_31090.binaryNuProb_two_ge`,
  `Papers.arxiv_2609_31090.binaryNuProb_zero_ge`,
  `Papers.arxiv_2609_31090.binaryMuProb_one_ge`: explicit normalizer and atom probability
  bounds.
* `Papers.arxiv_2609_31090.binary_separator_extended`,
  `Papers.arxiv_2609_31090.binary_separator`,
  `Papers.arxiv_2609_31090.isStieltjesTypeClass_binarySeparator`: extended and main binary
  separator theorems and Stieltjes-type ambiguity witness.

## Source correspondence

* `sections/impossibility.tex` and
  `sections/proofs.tex` in `arXiv:2609.31090v3`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_31090

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

/-! ### Normalizers, Atom Probabilities, and Separator Measures -/

/-- Positive-weight normalizer `W^+ := ∑_{j even} w_j`. -/
noncomputable def binaryPosNormalizer (n B : ℕ) : ℝ :=
  ∑' j : ℕ, if Even j then binaryWeight n B j else 0

theorem binaryPosNormalizer_def (n B : ℕ) :
    binaryPosNormalizer n B = ∑' j : ℕ, if Even j then binaryWeight n B j else 0 := by rfl

/-- Negative-weight normalizer `W^- := ∑_{j odd} |w_j|`. -/
noncomputable def binaryNegNormalizer (n B : ℕ) : ℝ :=
  ∑' j : ℕ, if Odd j then |binaryWeight n B j| else 0

theorem binaryNegNormalizer_def (n B : ℕ) :
    binaryNegNormalizer n B = ∑' j : ℕ, if Odd j then |binaryWeight n B j| else 0 := by rfl

/-- Common normalizer `W := W^+` of the limiting binary separator distributions. -/
noncomputable def binaryNormalizer (n B : ℕ) : ℝ :=
  binaryPosNormalizer n B

theorem binaryNormalizer_def (n B : ℕ) :
    binaryNormalizer n B = binaryPosNormalizer n B := by rfl

/-- Absolute summability of the limiting barycentric weights `w_j` for `3 ≤ n` and `3 ≤ B`. -/
theorem summable_abs_binaryWeight {n B : ℕ} (hn : 3 ≤ n) (hB : 3 ≤ B) :
    Summable (fun j : ℕ ↦ |binaryWeight n B j|) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun j ↦ ?_)
    ((summable_inv_sq_binaryNode hn hB).mul_left (8 * ((n * B : ℕ) : ℝ) ^ 2))
  simpa only [div_eq_mul_inv] using abs_binaryWeight_le_sq hn hB j

private lemma even_binaryWeight_nonneg {n B : ℕ} (hn : 3 ≤ n) (hB : 3 ≤ B) (j : ℕ) :
    0 ≤ if Even j then binaryWeight n B j else 0 := by
  split_ifs with hj
  · exact ((binaryWeight_pos_iff_even hn hB j).mpr hj).le
  · exact le_rfl

private lemma odd_abs_binaryWeight_nonneg (n B j : ℕ) :
    0 ≤ if Odd j then |binaryWeight n B j| else 0 := by
  split_ifs <;> positivity

private lemma summable_even_binaryWeight {n B : ℕ} (hn : 3 ≤ n) (hB : 3 ≤ B) :
    Summable (fun j : ℕ ↦ if Even j then binaryWeight n B j else 0) :=
  Summable.of_nonneg_of_le (even_binaryWeight_nonneg hn hB)
    (fun _ ↦ by split_ifs <;> [exact le_abs_self _; exact abs_nonneg _])
    (summable_abs_binaryWeight hn hB)

private lemma summable_odd_abs_binaryWeight {n B : ℕ} (hn : 3 ≤ n) (hB : 3 ≤ B) :
    Summable (fun j : ℕ ↦ if Odd j then |binaryWeight n B j| else 0) :=
  Summable.of_nonneg_of_le (odd_abs_binaryWeight_nonneg n B)
    (fun _ ↦ by split_ifs <;> [exact le_rfl; exact abs_nonneg _])
    (summable_abs_binaryWeight hn hB)

private lemma even_sub_odd_eq_binaryWeight {n B : ℕ} (hn : 3 ≤ n) (hB : 3 ≤ B) (j : ℕ) :
    (if Even j then binaryWeight n B j else 0) -
      (if Odd j then |binaryWeight n B j| else 0) = binaryWeight n B j := by
  rcases Nat.even_or_odd j with he | ho
  · simp only [he, Nat.not_odd_iff_even.mpr he, ↓reduceIte, sub_zero]
  · have hneg : binaryWeight n B j < 0 := (binaryWeight_neg_iff_odd hn hB j).mpr ho
    simp only [ho, Nat.not_even_iff_odd.mpr ho, ↓reduceIte, zero_sub, abs_of_neg hneg, neg_neg]

private lemma even_add_odd_eq_abs_binaryWeight {n B : ℕ} (hn : 3 ≤ n) (hB : 3 ≤ B) (j : ℕ) :
    (if Even j then binaryWeight n B j else 0) +
      (if Odd j then |binaryWeight n B j| else 0) = |binaryWeight n B j| := by
  rcases Nat.even_or_odd j with he | ho
  · have hpos : 0 < binaryWeight n B j := (binaryWeight_pos_iff_even hn hB j).mpr he
    simp only [he, Nat.not_odd_iff_even.mpr he, ↓reduceIte, add_zero, abs_of_pos hpos]
  · simp only [ho, Nat.not_even_iff_odd.mpr ho, ↓reduceIte, zero_add]

/-- Equality of positive and negative normalizers `W^+ = W^-`. -/
theorem binaryPosNormalizer_eq_binaryNegNormalizer {n B : ℕ} (hn : 3 ≤ n) (hB : 3 ≤ B) :
    binaryPosNormalizer n B = binaryNegNormalizer n B := by
  rw [binaryPosNormalizer_def, binaryNegNormalizer_def]
  have h0 : (∑' j : ℕ, binaryWeight n B j) = 0 := by
    simpa only [pow_zero, mul_one] using tsum_binaryWeight_mul_pow_eq_zero hn hB 0
  have hsub : (∑' j : ℕ, if Even j then binaryWeight n B j else 0) -
      (∑' j : ℕ, if Odd j then |binaryWeight n B j| else 0) = 0 := by
    rw [← (summable_even_binaryWeight hn hB).tsum_sub (summable_odd_abs_binaryWeight hn hB)]
    simpa only [even_sub_odd_eq_binaryWeight hn hB] using h0
  linarith

/-- Strict positivity `0 < W` of the common normalizer. -/
theorem binaryNormalizer_pos {n B : ℕ} (hn : 3 ≤ n) (hB : 3 ≤ B) :
    0 < binaryNormalizer n B := by
  rw [binaryNormalizer_def, binaryPosNormalizer_def]
  have h2 : (1 : ℝ) ≤ if Even (2 : ℕ) then binaryWeight n B 2 else 0 := by
    simp only [show Even (2 : ℕ) from ⟨1, rfl⟩, ↓reduceIte, binaryWeight_two hn hB, le_rfl]
  exact lt_of_lt_of_le zero_lt_one <| h2.trans <|
    (summable_even_binaryWeight hn hB).le_tsum 2 (fun j _ ↦ even_binaryWeight_nonneg hn hB j)

/-- Atom probability `p_j := w_j / W` for even `j` and `0` for odd `j`. -/
noncomputable def binaryNuProb (n B j : ℕ) : ℝ :=
  if Even j then binaryWeight n B j / binaryNormalizer n B else 0

theorem binaryNuProb_def (n B j : ℕ) :
    binaryNuProb n B j = if Even j then binaryWeight n B j / binaryNormalizer n B else 0 := by rfl

/-- Atom probability `q_j := |w_j| / W` for odd `j` and `0` for even `j`. -/
noncomputable def binaryMuProb (n B j : ℕ) : ℝ :=
  if Odd j then |binaryWeight n B j| / binaryNormalizer n B else 0

theorem binaryMuProb_def (n B j : ℕ) :
    binaryMuProb n B j = if Odd j then |binaryWeight n B j| / binaryNormalizer n B else 0 := by rfl

/-- Vanishing `p_j = 0` for odd indices `j`. -/
theorem binaryNuProb_of_odd {n B j : ℕ} (hj : Odd j) : binaryNuProb n B j = 0 := by
  rw [binaryNuProb_def]
  simp only [Nat.not_even_iff_odd.mpr hj, ↓reduceIte]

/-- Vanishing `q_j = 0` for even indices `j`. -/
theorem binaryMuProb_of_even {n B j : ℕ} (hj : Even j) : binaryMuProb n B j = 0 := by
  rw [binaryMuProb_def]
  simp only [Nat.not_odd_iff_even.mpr hj, ↓reduceIte]

/-- Atom mass `q_0 = 0` at `x_0 = 1`. -/
@[simp, grind =]
theorem binaryMuProb_zero (n B : ℕ) : binaryMuProb n B 0 = 0 :=
  binaryMuProb_of_even ⟨0, rfl⟩

/-- Atom mass `p_1 = 0` at `x_1 = B`. -/
@[simp, grind =]
theorem binaryNuProb_one (n B : ℕ) : binaryNuProb n B 1 = 0 :=
  binaryNuProb_of_odd ⟨0, rfl⟩

/-- Atom mass `q_2 = 0` at `x_2 = n B`. -/
@[simp, grind =]
theorem binaryMuProb_two (n B : ℕ) : binaryMuProb n B 2 = 0 :=
  binaryMuProb_of_even ⟨1, rfl⟩

/-- Nonnegativity `0 ≤ p_j` of the `ν` atom probabilities. -/
theorem binaryNuProb_nonneg {n B : ℕ} (hn : 3 ≤ n) (hB : 3 ≤ B) (j : ℕ) :
    0 ≤ binaryNuProb n B j := by
  rw [binaryNuProb_def]
  split_ifs with hj
  · exact div_nonneg ((binaryWeight_pos_iff_even hn hB j).mpr hj).le
      (binaryNormalizer_pos hn hB).le
  · exact le_rfl

/-- Nonnegativity `0 ≤ q_j` of the `μ` atom probabilities. -/
theorem binaryMuProb_nonneg {n B : ℕ} (hn : 3 ≤ n) (hB : 3 ≤ B) (j : ℕ) :
    0 ≤ binaryMuProb n B j := by
  rw [binaryMuProb_def]
  split_ifs
  · exact div_nonneg (abs_nonneg _) (binaryNormalizer_pos hn hB).le
  · exact le_rfl

/-- Signed difference identity `p_j - q_j = w_j / W`. -/
theorem binaryNuProb_sub_binaryMuProb {n B : ℕ} (hn : 3 ≤ n) (hB : 3 ≤ B) (j : ℕ) :
    binaryNuProb n B j - binaryMuProb n B j = binaryWeight n B j / binaryNormalizer n B := by
  rw [binaryNuProb_def, binaryMuProb_def]
  have h := even_sub_odd_eq_binaryWeight hn hB j
  rcases Nat.even_or_odd j with he | ho
  · simp only [he, Nat.not_odd_iff_even.mpr he, ↓reduceIte, sub_zero]
  · simp only [Nat.not_even_iff_odd.mpr ho, ho, ↓reduceIte, zero_sub] at h ⊢
    rw [← neg_div, h]

/-- Combined atom mass identity `p_j + q_j = |w_j| / W`. -/
theorem binaryNuProb_add_binaryMuProb {n B : ℕ} (hn : 3 ≤ n) (hB : 3 ≤ B) (j : ℕ) :
    binaryNuProb n B j + binaryMuProb n B j = |binaryWeight n B j| / binaryNormalizer n B := by
  rw [binaryNuProb_def, binaryMuProb_def]
  have h := even_add_odd_eq_abs_binaryWeight hn hB j
  rcases Nat.even_or_odd j with he | ho
  · simp only [he, Nat.not_odd_iff_even.mpr he, ↓reduceIte, add_zero] at h ⊢
    exact congrArg (· / _) h
  · simp only [ho, Nat.not_even_iff_odd.mpr ho, ↓reduceIte, zero_add]

/-- All-moment decay bound `p_j + q_j ≤ C_M / (W * x_j^M)` for every `M ≥ 1`. -/
theorem binaryNuProb_add_binaryMuProb_le_decay {n B M : ℕ} (hn : 3 ≤ n) (hB : 3 ≤ B)
    (hM : 1 ≤ M) (j : ℕ) :
    binaryNuProb n B j + binaryMuProb n B j ≤
      binaryDecayConst n B M / (binaryNormalizer n B * (binaryNode n B j) ^ M) := by
  rw [binaryNuProb_add_binaryMuProb hn hB j,
    show binaryDecayConst n B M / (binaryNormalizer n B * (binaryNode n B j) ^ M) =
      (binaryDecayConst n B M / (binaryNode n B j) ^ M) / binaryNormalizer n B by
      rw [div_div, mul_comm]]
  exact div_le_div_of_nonneg_right (abs_binaryWeight_le_decay hn hB hM j)
    (binaryNormalizer_pos hn hB).le

/-- Total mass identity `HasSum (binaryNuProb n B) 1`. -/
theorem hasSum_binaryNuProb {n B : ℕ} (hn : 3 ≤ n) (hB : 3 ≤ B) :
    HasSum (binaryNuProb n B) 1 := by
  have hsum : HasSum (fun j : ℕ ↦ (if Even j then binaryWeight n B j else 0) /
      binaryNormalizer n B) (binaryNormalizer n B / binaryNormalizer n B) := by
    rw [binaryNormalizer_def, binaryPosNormalizer_def]
    exact (summable_even_binaryWeight hn hB).hasSum.div_const _
  rw [div_self (binaryNormalizer_pos hn hB).ne'] at hsum
  refine hsum.congr_fun fun j ↦ ?_
  rw [binaryNuProb_def]; split_ifs <;> simp only [zero_div]

/-- Total mass identity `HasSum (binaryMuProb n B) 1`. -/
theorem hasSum_binaryMuProb {n B : ℕ} (hn : 3 ≤ n) (hB : 3 ≤ B) :
    HasSum (binaryMuProb n B) 1 := by
  have hsum : HasSum (fun j : ℕ ↦ (if Odd j then |binaryWeight n B j| else 0) /
      binaryNormalizer n B) (binaryNormalizer n B / binaryNormalizer n B) := by
    rw [binaryNormalizer_def, binaryPosNormalizer_eq_binaryNegNormalizer hn hB,
      binaryNegNormalizer_def]
    exact (summable_odd_abs_binaryWeight hn hB).hasSum.div_const _
  rw [div_self (binaryNormalizer_pos hn hB).ne'] at hsum
  refine hsum.congr_fun fun j ↦ ?_
  rw [binaryMuProb_def]; split_ifs <;> simp only [zero_div]

/-- Summability of `binaryNuProb n B`. -/
theorem summable_binaryNuProb {n B : ℕ} (hn : 3 ≤ n) (hB : 3 ≤ B) :
    Summable (binaryNuProb n B) :=
  (hasSum_binaryNuProb hn hB).summable

/-- Summability of `binaryMuProb n B`. -/
theorem summable_binaryMuProb {n B : ℕ} (hn : 3 ≤ n) (hB : 3 ≤ B) :
    Summable (binaryMuProb n B) :=
  (hasSum_binaryMuProb hn hB).summable

/-- The even-atom binary separator distribution `ν = ∑_{j even} p_j δ_{x_j}`. -/
noncomputable def binaryNu (n B : ℕ) : Measure ℝ :=
  discreteMeasure (binaryNode n B) (binaryNuProb n B)

theorem binaryNu_def (n B : ℕ) :
    binaryNu n B = discreteMeasure (binaryNode n B) (binaryNuProb n B) := by rfl

/-- The odd-atom binary separator distribution `μ = ∑_{j odd} q_j δ_{x_j}`. -/
noncomputable def binaryMu (n B : ℕ) : Measure ℝ :=
  discreteMeasure (binaryNode n B) (binaryMuProb n B)

theorem binaryMu_def (n B : ℕ) :
    binaryMu n B = discreteMeasure (binaryNode n B) (binaryMuProb n B) := by rfl

/-- Support set `{x_j : j even}` of `binaryNu n B`. -/
def evenAtomSet (n B : ℕ) : Set ℝ :=
  {x : ℝ | ∃ j : ℕ, Even j ∧ x = binaryNode n B j}

theorem evenAtomSet_def (n B : ℕ) :
    evenAtomSet n B = {x : ℝ | ∃ j : ℕ, Even j ∧ x = binaryNode n B j} := by rfl

@[simp, grind =]
theorem mem_evenAtomSet_iff {n B : ℕ} {x : ℝ} :
    x ∈ evenAtomSet n B ↔ ∃ j : ℕ, Even j ∧ x = binaryNode n B j := by rfl

/-- Support set `{x_j : j odd}` of `binaryMu n B`. -/
def oddAtomSet (n B : ℕ) : Set ℝ :=
  {x : ℝ | ∃ j : ℕ, Odd j ∧ x = binaryNode n B j}

theorem oddAtomSet_def (n B : ℕ) :
    oddAtomSet n B = {x : ℝ | ∃ j : ℕ, Odd j ∧ x = binaryNode n B j} := by rfl

@[simp, grind =]
theorem mem_oddAtomSet_iff {n B : ℕ} {x : ℝ} :
    x ∈ oddAtomSet n B ↔ ∃ j : ℕ, Odd j ∧ x = binaryNode n B j := by rfl

private lemma measurableSet_evenAtomSet (n B : ℕ) : MeasurableSet (evenAtomSet n B) :=
  ((Set.countable_range (binaryNode n B)).mono fun _ hx ↦ by
    obtain ⟨j, _, rfl⟩ := mem_evenAtomSet_iff.mp hx; exact ⟨j, rfl⟩).measurableSet

private lemma measurableSet_oddAtomSet (n B : ℕ) : MeasurableSet (oddAtomSet n B) :=
  ((Set.countable_range (binaryNode n B)).mono fun _ hx ↦ by
    obtain ⟨j, _, rfl⟩ := mem_oddAtomSet_iff.mp hx; exact ⟨j, rfl⟩).measurableSet

private lemma discreteMeasure_eq_zero_of_forall {x p : ℕ → ℝ} {s : Set ℝ} (hs : MeasurableSet s)
    (h : ∀ j : ℕ, x j ∈ s → p j = 0) : discreteMeasure x p s = 0 := by
  rw [discreteMeasure_apply_set x p hs, tsum_eq_zero_iff]
  intro j
  by_cases hmem : x j ∈ s
  · simp [hmem, h j hmem]
  · simp [hmem]

/-- Disjointness of `evenAtomSet n B` and `oddAtomSet n B` for `3 ≤ n` and `3 ≤ B`. -/
theorem disjoint_evenAtomSet_oddAtomSet {n B : ℕ} (hn : 3 ≤ n) (hB : 3 ≤ B) :
    Disjoint (evenAtomSet n B) (oddAtomSet n B) := by
  refine Set.disjoint_left.mpr fun x ⟨j, hj, hx⟩ ⟨k, hk, hxk⟩ ↦ ?_
  have hEq : j = k := (strictMono_binaryNode hn hB).injective (hx.symm.trans hxk)
  exact Nat.not_odd_iff_even.mpr hj (hEq ▸ hk)

/-- `binaryNu n B` is a probability distribution supported on `[0, ∞)`. -/
theorem isNonnegDist_binaryNu {n B : ℕ} (hn : 3 ≤ n) (hB : 3 ≤ B) :
    IsNonnegDist (binaryNu n B) :=
  isNonnegDist_discreteMeasure (fun j ↦ (binaryNode_pos hn hB j).le)
    (binaryNuProb_nonneg hn hB) (hasSum_binaryNuProb hn hB)

/-- `binaryMu n B` is a probability distribution supported on `[0, ∞)`. -/
theorem isNonnegDist_binaryMu {n B : ℕ} (hn : 3 ≤ n) (hB : 3 ≤ B) :
    IsNonnegDist (binaryMu n B) :=
  isNonnegDist_discreteMeasure (fun j ↦ (binaryNode_pos hn hB j).le)
    (binaryMuProb_nonneg hn hB) (hasSum_binaryMuProb hn hB)

/-- Singleton mass `(binaryNu n B).real {x_j} = p_j`. -/
theorem binaryNu_real_singleton {n B : ℕ} (hn : 3 ≤ n) (hB : 3 ≤ B) (j : ℕ) :
    (binaryNu n B).real {binaryNode n B j} = binaryNuProb n B j :=
  discreteMeasure_real_singleton (strictMono_binaryNode hn hB).injective
    (binaryNuProb_nonneg hn hB) (summable_binaryNuProb hn hB) j

/-- Singleton mass `(binaryMu n B).real {x_j} = q_j`. -/
theorem binaryMu_real_singleton {n B : ℕ} (hn : 3 ≤ n) (hB : 3 ≤ B) (j : ℕ) :
    (binaryMu n B).real {binaryNode n B j} = binaryMuProb n B j :=
  discreteMeasure_real_singleton (strictMono_binaryNode hn hB).injective
    (binaryMuProb_nonneg hn hB) (summable_binaryMuProb hn hB) j

/-- `binaryNu n B` concentrates on `evenAtomSet n B`. -/
theorem binaryNu_compl_evenAtomSet {n B : ℕ} :
    binaryNu n B (evenAtomSet n B)ᶜ = 0 := by
  refine discreteMeasure_eq_zero_of_forall (measurableSet_evenAtomSet n B).compl fun j hj ↦ ?_
  rcases Nat.even_or_odd j with he | ho
  · exact absurd ⟨j, he, rfl⟩ hj
  · exact binaryNuProb_of_odd ho

/-- `binaryMu n B` concentrates on `oddAtomSet n B`. -/
theorem binaryMu_compl_oddAtomSet {n B : ℕ} :
    binaryMu n B (oddAtomSet n B)ᶜ = 0 := by
  refine discreteMeasure_eq_zero_of_forall (measurableSet_oddAtomSet n B).compl fun j hj ↦ ?_
  rcases Nat.even_or_odd j with he | ho
  · exact binaryMuProb_of_even he
  · exact absurd ⟨j, ho, rfl⟩ hj

/-- Distinctness `binaryMu n B ≠ binaryNu n B` for `3 ≤ n` and `3 ≤ B`. -/
theorem binaryMu_ne_binaryNu {n B : ℕ} (hn : 3 ≤ n) (hB : 3 ≤ B) :
    binaryMu n B ≠ binaryNu n B := by
  intro heq
  have h2 := congrArg (fun ψ : Measure ℝ ↦ ψ.real {binaryNode n B 2}) heq
  rw [binaryMu_real_singleton hn hB 2, binaryNu_real_singleton hn hB 2, binaryMuProb_two,
    binaryNuProb_def] at h2
  simp only [show Even (2 : ℕ) from ⟨1, rfl⟩, ↓reduceIte, binaryWeight_two hn hB] at h2
  exact (div_pos zero_lt_one (binaryNormalizer_pos hn hB)).ne h2

/-! ### All-Moments Matching -/

private lemma summable_pow_mul_sum_probs {n B : ℕ} (hn : 3 ≤ n) (hB : 3 ≤ B) (s : ℕ) :
    Summable (fun j : ℕ ↦
      (binaryNode n B j) ^ s * (binaryNuProb n B j + binaryMuProb n B j)) := by
  refine Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (pow_nonneg (binaryNode_pos hn hB j).le s)
      (add_nonneg (binaryNuProb_nonneg hn hB j) (binaryMuProb_nonneg hn hB j))) (fun j ↦ ?_)
    ((summable_inv_sq_binaryNode hn hB).mul_left
      (binaryDecayConst n B (s + 2) / binaryNormalizer n B))
  have hxj := binaryNode_pos hn hB j
  have hW := binaryNormalizer_pos hn hB
  have hdec := binaryNuProb_add_binaryMuProb_le_decay hn hB (M := s + 2) (by omega) j
  refine (mul_le_mul_of_nonneg_left hdec (pow_nonneg hxj.le s)).trans_eq ?_
  rw [pow_add]
  have _ := hxj.ne'; have _ := hW.ne'; field_simp

/-- Summability of `j ↦ x_j^s p_j` for every `s : ℕ`. -/
theorem summable_pow_mul_binaryNuProb {n B : ℕ} (hn : 3 ≤ n) (hB : 3 ≤ B) (s : ℕ) :
    Summable (fun j : ℕ ↦ (binaryNode n B j) ^ s * binaryNuProb n B j) :=
  Summable.of_nonneg_of_le
    (fun j ↦ mul_nonneg (pow_nonneg (binaryNode_pos hn hB j).le s) (binaryNuProb_nonneg hn hB j))
    (fun j ↦ mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (binaryMuProb_nonneg hn hB j))
      (pow_nonneg (binaryNode_pos hn hB j).le s))
    (summable_pow_mul_sum_probs hn hB s)

/-- Summability of `j ↦ x_j^s q_j` for every `s : ℕ`. -/
theorem summable_pow_mul_binaryMuProb {n B : ℕ} (hn : 3 ≤ n) (hB : 3 ≤ B) (s : ℕ) :
    Summable (fun j : ℕ ↦ (binaryNode n B j) ^ s * binaryMuProb n B j) :=
  Summable.of_nonneg_of_le
    (fun j ↦ mul_nonneg (pow_nonneg (binaryNode_pos hn hB j).le s) (binaryMuProb_nonneg hn hB j))
    (fun j ↦ mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (binaryNuProb_nonneg hn hB j))
      (pow_nonneg (binaryNode_pos hn hB j).le s))
    (summable_pow_mul_sum_probs hn hB s)

/-- Exact series moment matching `∑' j, x_j^s p_j = ∑' j, x_j^s q_j`. -/
theorem tsum_pow_mul_binaryNuProb_eq {n B : ℕ} (hn : 3 ≤ n) (hB : 3 ≤ B) (s : ℕ) :
    (∑' j : ℕ, (binaryNode n B j) ^ s * binaryNuProb n B j) =
      ∑' j : ℕ, (binaryNode n B j) ^ s * binaryMuProb n B j := by
  have hsub : (∑' j : ℕ, (binaryNode n B j) ^ s * binaryNuProb n B j) -
      (∑' j : ℕ, (binaryNode n B j) ^ s * binaryMuProb n B j) = 0 := by
    rw [← (summable_pow_mul_binaryNuProb hn hB s).tsum_sub (summable_pow_mul_binaryMuProb hn hB s)]
    have hcongr : (fun j : ℕ ↦ (binaryNode n B j) ^ s * binaryNuProb n B j -
        (binaryNode n B j) ^ s * binaryMuProb n B j) =
        fun j : ℕ ↦ (binaryWeight n B j * (binaryNode n B j) ^ s) * (binaryNormalizer n B)⁻¹ := by
      ext j; rw [← mul_sub, binaryNuProb_sub_binaryMuProb hn hB j, div_eq_mul_inv]; ring
    rw [hcongr, tsum_mul_right, tsum_binaryWeight_mul_pow_eq_zero hn hB s, zero_mul]
  linarith

/-- `binaryNu n B` has finite moments of every order. -/
theorem hasAllMoments_binaryNu {n B : ℕ} (hn : 3 ≤ n) (hB : 3 ≤ B) :
    HasAllMoments (binaryNu n B) :=
  hasAllMoments_discreteMeasure (fun j ↦ (binaryNode_pos hn hB j).le)
    (binaryNuProb_nonneg hn hB)
    (fun k ↦ (summable_pow_mul_binaryNuProb hn hB k).congr fun _ ↦ mul_comm _ _)

/-- `binaryMu n B` has finite moments of every order. -/
theorem hasAllMoments_binaryMu {n B : ℕ} (hn : 3 ≤ n) (hB : 3 ≤ B) :
    HasAllMoments (binaryMu n B) :=
  hasAllMoments_discreteMeasure (fun j ↦ (binaryNode_pos hn hB j).le)
    (binaryMuProb_nonneg hn hB)
    (fun k ↦ (summable_pow_mul_binaryMuProb hn hB k).congr fun _ ↦ mul_comm _ _)

/-- `binaryMu n B` and `binaryNu n B` have all finite moments and agree on every moment. -/
theorem momentEquivalent_binaryMu_binaryNu {n B : ℕ} (hn : 3 ≤ n) (hB : 3 ≤ B) :
    MomentEquivalent (binaryMu n B) (binaryNu n B) := by
  refine momentEquivalent_iff.mpr ⟨hasAllMoments_binaryMu hn hB, hasAllMoments_binaryNu hn hB,
    fun k ↦ ?_⟩
  rw [binaryMu_def, binaryNu_def,
    momentSeq_discreteMeasure (fun j ↦ (binaryNode_pos hn hB j).le) (binaryMuProb_nonneg hn hB)
      ((summable_pow_mul_binaryMuProb hn hB k).congr fun _ ↦ mul_comm _ _),
    momentSeq_discreteMeasure (fun j ↦ (binaryNode_pos hn hB j).le) (binaryNuProb_nonneg hn hB)
      ((summable_pow_mul_binaryNuProb hn hB k).congr fun _ ↦ mul_comm _ _)]
  simpa only [mul_comm] using (tsum_pow_mul_binaryNuProb_eq hn hB k).symm

/-! ### Explicit Support and Atom Bounds -/

private lemma tsum_even_tail_ge_four_lt_one {n B : ℕ} (hn : 3 ≤ n) (hB : 3 ≤ B) :
    (∑' j : ℕ, if Even (j + 4) then binaryWeight n B (j + 4) else 0) < 1 := by
  have hsum_e : Summable (fun j : ℕ ↦ if Even (j + 4) then binaryWeight n B (j + 4) else 0) :=
    (summable_nat_add_iff 4).mpr (summable_even_binaryWeight hn hB)
  have hsum_i : Summable (fun j : ℕ ↦ ((binaryNode n B (j + 4)) ^ 2)⁻¹) :=
    (summable_nat_add_iff 4).mpr (summable_inv_sq_binaryNode hn hB)
  have hle_dom : (∑' j : ℕ, if Even (j + 4) then binaryWeight n B (j + 4) else 0) ≤
      8 * ((n * B : ℕ) : ℝ) ^ 2 * ∑' j : ℕ, ((binaryNode n B (j + 4)) ^ 2)⁻¹ := by
    rw [← tsum_mul_left]
    refine hsum_e.tsum_le_tsum (fun j ↦ ?_) (hsum_i.mul_left _)
    split_ifs
    · simpa only [div_eq_mul_inv] using
        (le_abs_self (binaryWeight n B (j + 4))).trans (abs_binaryWeight_le_sq hn hB (j + 4))
    · positivity
  have hstep1 : (∑' j : ℕ, if Even (j + 4) then binaryWeight n B (j + 4) else 0) ≤
      16 * ((n * B : ℕ) : ℝ) ^ 2 / (binaryNode n B 4) ^ 2 :=
    (hle_dom.trans (mul_le_mul_of_nonneg_left (tsum_inv_sq_binaryNode_add_le hn hB (m := 4)
      (by omega)) (by positivity))).trans_eq (by ring)
  refine hstep1.trans_lt ?_
  have hn3 : (3 : ℝ) ≤ n := mod_cast hn
  have hB3 : (3 : ℝ) ≤ B := mod_cast hB
  have hnb : ((n * B : ℕ) : ℝ) = (n : ℝ) * B := Nat.cast_mul n B
  have hnb9 : (9 : ℝ) ≤ ((n * B : ℕ) : ℝ) := by nlinarith
  have hnb_sq : (81 : ℝ) ≤ ((n * B : ℕ) : ℝ) ^ 2 := by nlinarith
  have hx4_ge : ((n * B : ℕ) : ℝ) ^ 2 ≤ binaryNode n B 4 := by
    change _ ≤ binaryNode n B (2 + 2)
    rw [binaryNode_add_two]
    exact pow_le_pow_right₀ (by linarith) (by nlinarith : 2 ≤ B ^ 2)
  have hx4_sq : ((n * B : ℕ) : ℝ) ^ 4 ≤ (binaryNode n B 4) ^ 2 := by
    nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ ((n * B : ℕ) : ℝ)) 2]
  rw [div_lt_one (pow_pos (binaryNode_pos hn hB 4) 2)]
  nlinarith [show ((n * B : ℕ) : ℝ) ^ 4 = ((n * B : ℕ) : ℝ) ^ 2 * ((n * B : ℕ) : ℝ) ^ 2 by ring]

private lemma binaryNormalizer_eq_add_tail {n B : ℕ} (hn : 3 ≤ n) (hB : 3 ≤ B) :
    binaryNormalizer n B = binaryWeight n B 0 + 1 +
      ∑' j : ℕ, if Even (j + 4) then binaryWeight n B (j + 4) else 0 := by
  have hsplit := (summable_even_binaryWeight hn hB).sum_add_tsum_nat_add 4
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    at hsplit
  simp only [show Even (0 : ℕ) from ⟨0, rfl⟩, show ¬ Even (1 : ℕ) by decide,
    show Even (2 : ℕ) from ⟨1, rfl⟩, show ¬ Even (3 : ℕ) by decide, ↓reduceIte, add_zero,
    binaryWeight_two hn hB] at hsplit
  rw [binaryNormalizer_def, binaryPosNormalizer_def, ← hsplit]

/-- Lower bound `n ≤ W` on the normalizer. -/
theorem le_binaryNormalizer {n B : ℕ} (hn : 3 ≤ n) (hB : 3 ≤ B) :
    (n : ℝ) ≤ binaryNormalizer n B := by
  rw [binaryNormalizer_def, binaryPosNormalizer_eq_binaryNegNormalizer hn hB,
    binaryNegNormalizer_def]
  have h1 : |binaryWeight n B 1| = if Odd (1 : ℕ) then |binaryWeight n B 1| else 0 := by
    simp only [show Odd (1 : ℕ) from ⟨0, rfl⟩, ↓reduceIte]
  exact (le_abs_binaryWeight_one hn hB).trans <| h1.trans_le <|
    (summable_odd_abs_binaryWeight hn hB).le_tsum 1 (fun j _ ↦ odd_abs_binaryWeight_nonneg n B j)

/-- Upper bound `W ≤ 4 * n` on the normalizer. -/
theorem binaryNormalizer_le {n B : ℕ} (hn : 3 ≤ n) (hB : 3 ≤ B) :
    binaryNormalizer n B ≤ 4 * (n : ℝ) := by
  have hn3 : (3 : ℝ) ≤ n := mod_cast hn
  have hw0 := binaryWeight_zero_le hn hB
  have htail := (tsum_even_tail_ge_four_lt_one hn hB).le
  rw [binaryNormalizer_eq_add_tail hn hB]
  linarith

/-- Lower bound `1 / (4 * n) ≤ p_2` on the mass of `ν` at `x_2 = n B`. -/
theorem binaryNuProb_two_ge {n B : ℕ} (hn : 3 ≤ n) (hB : 3 ≤ B) :
    1 / (4 * (n : ℝ)) ≤ binaryNuProb n B 2 := by
  rw [binaryNuProb_def]
  simp only [show Even (2 : ℕ) from ⟨1, rfl⟩, ↓reduceIte, binaryWeight_two hn hB]
  exact one_div_le_one_div_of_le (binaryNormalizer_pos hn hB) (binaryNormalizer_le hn hB)

/-- Lower bound `1 - 2 / n ≤ p_0` on the mass of `ν` at `x_0 = 1`. -/
theorem binaryNuProb_zero_ge {n B : ℕ} (hn : 3 ≤ n) (hB : 3 ≤ B) :
    1 - 2 / (n : ℝ) ≤ binaryNuProb n B 0 := by
  have hW_pos := binaryNormalizer_pos hn hB
  have hW_ge := le_binaryNormalizer hn hB
  have hn_pos : (0 : ℝ) < n := by have : (3 : ℝ) ≤ n := mod_cast hn; linarith
  have hdiff : binaryNormalizer n B - binaryWeight n B 0 ≤ 2 := by
    rw [binaryNormalizer_eq_add_tail hn hB]; linarith [tsum_even_tail_ge_four_lt_one hn hB]
  have h1sub : 1 - binaryNuProb n B 0 =
      (binaryNormalizer n B - binaryWeight n B 0) / binaryNormalizer n B := by
    rw [binaryNuProb_def]; simp only [show Even (0 : ℕ) from ⟨0, rfl⟩, ↓reduceIte]
    have _ := hW_pos.ne'; field_simp
  have hbound : 1 - binaryNuProb n B 0 ≤ 2 / (n : ℝ) := by
    rw [h1sub]
    exact (div_le_div_of_nonneg_right hdiff hW_pos.le).trans
      (div_le_div_of_nonneg_left (by norm_num) hn_pos hW_ge)
  linarith

/-- Lower bound `1 - 1 / (n^2 * B^2) ≤ q_1` on the mass of `μ` at `x_1 = B`. -/
theorem binaryMuProb_one_ge {n B : ℕ} (hn : 3 ≤ n) (hB : 3 ≤ B) :
    1 - 1 / ((n : ℝ) ^ 2 * (B : ℝ) ^ 2) ≤ binaryMuProb n B 1 := by
  have hW_pos := binaryNormalizer_pos hn hB
  have hW_ge := le_binaryNormalizer hn hB
  have hn3 : (3 : ℝ) ≤ n := mod_cast hn
  have hB3 : (3 : ℝ) ≤ B := mod_cast hB
  have hnb : ((n * B : ℕ) : ℝ) = (n : ℝ) * B := Nat.cast_mul n B
  have hsplit := (summable_odd_abs_binaryWeight hn hB).sum_add_tsum_nat_add 3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hsplit
  simp only [show ¬ Odd (0 : ℕ) by decide, show Odd (1 : ℕ) from ⟨0, rfl⟩,
    show ¬ Odd (2 : ℕ) by decide, ↓reduceIte, zero_add, add_zero] at hsplit
  have hsum_o : Summable (fun j : ℕ ↦ if Odd (j + 3) then |binaryWeight n B (j + 3)| else 0) :=
    (summable_nat_add_iff 3).mpr (summable_odd_abs_binaryWeight hn hB)
  have hsum_i : Summable (fun j : ℕ ↦ ((binaryNode n B (j + 3)) ^ 2)⁻¹) :=
    (summable_nat_add_iff 3).mpr (summable_inv_sq_binaryNode hn hB)
  have htail_dom : (∑' j : ℕ, if Odd (j + 3) then |binaryWeight n B (j + 3)| else 0) ≤
      16 * ((n * B : ℕ) : ℝ) ^ 2 / (binaryNode n B 3) ^ 2 := by
    have h1 : (∑' j : ℕ, if Odd (j + 3) then |binaryWeight n B (j + 3)| else 0) ≤
        8 * ((n * B : ℕ) : ℝ) ^ 2 * ∑' j : ℕ, ((binaryNode n B (j + 3)) ^ 2)⁻¹ := by
      rw [← tsum_mul_left]
      refine hsum_o.tsum_le_tsum (fun j ↦ ?_) (hsum_i.mul_left _)
      split_ifs
      · simpa only [div_eq_mul_inv] using abs_binaryWeight_le_sq hn hB (j + 3)
      · positivity
    exact (h1.trans (mul_le_mul_of_nonneg_left
      (tsum_inv_sq_binaryNode_add_le hn hB (m := 3) le_rfl) (by positivity))).trans_eq (by ring)
  have hnb_pos : (0 : ℝ) < ((n * B : ℕ) : ℝ) := by nlinarith
  have hx3_ge : ((n * B : ℕ) : ℝ) ^ 3 ≤ binaryNode n B 3 := by
    change _ ≤ binaryNode n B (1 + 2); rw [binaryNode_add_two, pow_one]
    exact pow_le_pow_right₀ (by nlinarith) hB
  have hx3_sq : ((n * B : ℕ) : ℝ) ^ 6 ≤ (binaryNode n B 3) ^ 2 := by
    nlinarith [pow_nonneg hnb_pos.le 3]
  have hdiff_le : binaryNormalizer n B - |binaryWeight n B 1| ≤ 16 / ((n * B : ℕ) : ℝ) ^ 4 := by
    rw [binaryNormalizer_def, binaryPosNormalizer_eq_binaryNegNormalizer hn hB,
      binaryNegNormalizer_def, ← hsplit, add_sub_cancel_left]
    refine (htail_dom.trans (div_le_div_of_nonneg_left (by positivity)
      (pow_pos hnb_pos 6) hx3_sq)).trans_eq ?_
    have _ := hnb_pos.ne'; field_simp
  have h1sub : 1 - binaryMuProb n B 1 =
      (binaryNormalizer n B - |binaryWeight n B 1|) / binaryNormalizer n B := by
    rw [binaryMuProb_def]; simp only [show Odd (1 : ℕ) from ⟨0, rfl⟩, ↓reduceIte]
    have _ := hW_pos.ne'; field_simp
  have hbound : 1 - binaryMuProb n B 1 ≤ 1 / ((n : ℝ) ^ 2 * (B : ℝ) ^ 2) := by
    rw [h1sub]
    refine ((div_le_div_of_nonneg_right hdiff_le hW_pos.le).trans
      (div_le_div_of_nonneg_left (by positivity) (by linarith) hW_ge)).trans ?_
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity), hnb]
    have hnsq : (9 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have hncube : (27 : ℝ) ≤ (n : ℝ) ^ 3 := by
      nlinarith [show (n : ℝ) ^ 3 = (n : ℝ) * (n : ℝ) ^ 2 by ring]
    have hBsq : (9 : ℝ) ≤ (B : ℝ) ^ 2 := by nlinarith
    have hprod : (27 : ℝ) ≤ (n : ℝ) ^ 3 * (B : ℝ) ^ 2 := by nlinarith
    nlinarith [show ((n : ℝ) * B) ^ 4 * n =
      ((n : ℝ) ^ 3 * (B : ℝ) ^ 2) * ((n : ℝ) ^ 2 * (B : ℝ) ^ 2) by ring]
  linarith

/-! ### Support-Gap and CDF Helpers -/

/-- `binaryNu n B` assigns zero mass to `(-∞, 1)`. -/
theorem binaryNu_Iio_one {n B : ℕ} (hn : 3 ≤ n) (hB : 3 ≤ B) :
    (binaryNu n B) (Set.Iio 1) = 0 :=
  discreteMeasure_eq_zero_of_forall measurableSet_Iio fun j hj ↦
    absurd hj (not_lt_of_ge (binaryNode_ge_one hn hB j))

/-- `binaryMu n B` assigns zero mass to `(-∞, B)`. -/
theorem binaryMu_Iio_B {n B : ℕ} (hn : 3 ≤ n) (hB : 3 ≤ B) :
    (binaryMu n B) (Set.Iio (B : ℝ)) = 0 := by
  refine discreteMeasure_eq_zero_of_forall measurableSet_Iio fun j hj ↦ ?_
  cases j with
  | zero => exact binaryMuProb_zero n B
  | succ k =>
      have hge : (B : ℝ) ≤ binaryNode n B (k + 1) := by
        simpa [binaryNode_one] using
          (strictMono_binaryNode hn hB).monotone (Nat.succ_le_succ k.zero_le)
      exact absurd hj (not_lt_of_ge hge)

/-- `binaryNu n B` assigns zero mass to the open gap `(1, n B)`. -/
theorem binaryNu_Ioo_one_nB {n B : ℕ} (hn : 3 ≤ n) (hB : 3 ≤ B) :
    (binaryNu n B) (Set.Ioo 1 ((n * B : ℕ) : ℝ)) = 0 := by
  refine discreteMeasure_eq_zero_of_forall measurableSet_Ioo fun j hj ↦ ?_
  match j with
  | 0 => exact absurd hj.1 (by simp)
  | 1 => exact binaryNuProb_one n B
  | m + 2 =>
      have hge : ((n * B : ℕ) : ℝ) ≤ binaryNode n B (m + 2) := by
        simpa [binaryNode_two] using
          (strictMono_binaryNode hn hB).monotone (by omega : 2 ≤ m + 2)
      exact absurd hj.2 (not_lt_of_ge hge)

/-- `binaryMu n B` assigns zero mass to the open gap `(B, x_3)`. -/
theorem binaryMu_Ioo_B_x3 {n B : ℕ} (hn : 3 ≤ n) (hB : 3 ≤ B) :
    (binaryMu n B) (Set.Ioo (B : ℝ) (binaryNode n B 3)) = 0 := by
  refine discreteMeasure_eq_zero_of_forall measurableSet_Ioo fun j hj ↦ ?_
  match j with
  | 0 => exact binaryMuProb_zero n B
  | 1 => exact absurd hj.1 (by simp)
  | 2 => exact binaryMuProb_two n B
  | m + 3 =>
      have hge : binaryNode n B 3 ≤ binaryNode n B (m + 3) :=
        (strictMono_binaryNode hn hB).monotone (by omega : 3 ≤ m + 3)
      exact absurd hj.2 (not_lt_of_ge hge)

/-! ### Main Binary Separator Theorems and Stieltjes-Type Ambiguity -/

/-- Extended binary separator construction: finite-`K`
Vandermonde nullspace uniqueness, limiting weights, equal normalizers, disjoint-support
all-moment-equivalent probability distributions, and explicit atom and decay bounds. -/
theorem binary_separator_extended {n B : ℕ} (hn : 3 ≤ n) (hB : 3 ≤ B) :
    (∀ K s : ℕ, s ≤ K + 1 →
      ∑ j ∈ Finset.range (K + 3),
        finiteBinaryWeight n B K j * (binaryNode n B j) ^ s = 0) ∧
    (∀ K : ℕ, finiteBinaryWeight n B K 2 = 1) ∧
    (∀ K : ℕ, ∀ u : ℕ → ℝ,
      (∀ s ≤ K + 1, ∑ j ∈ Finset.range (K + 3), u j * (binaryNode n B j) ^ s = 0) →
      u 2 = 1 → ∀ j ≤ K + 2, u j = finiteBinaryWeight n B K j) ∧
    (∀ j : ℕ,
      Filter.Tendsto (fun K ↦ finiteBinaryWeight n B K j) Filter.atTop
        (nhds (binaryWeight n B j))) ∧
    binaryPosNormalizer n B = binaryNegNormalizer n B ∧
    0 < binaryNormalizer n B ∧
    IsNonnegDist (binaryNu n B) ∧
    IsNonnegDist (binaryMu n B) ∧
    Disjoint (evenAtomSet n B) (oddAtomSet n B) ∧
    binaryNu n B (evenAtomSet n B)ᶜ = 0 ∧
    binaryMu n B (oddAtomSet n B)ᶜ = 0 ∧
    (∀ j : ℕ, (binaryNu n B).real {binaryNode n B j} =
      if Even j then binaryWeight n B j / binaryNormalizer n B else 0) ∧
    (∀ j : ℕ, (binaryMu n B).real {binaryNode n B j} =
      if Odd j then |binaryWeight n B j| / binaryNormalizer n B else 0) ∧
    MomentEquivalent (binaryMu n B) (binaryNu n B) ∧
    (1 - 2 / (n : ℝ) ≤ (binaryNu n B).real {1} ∧ (binaryMu n B).real {1} = 0) ∧
    ((binaryNu n B).real {(B : ℝ)} = 0 ∧
      1 - 1 / ((n : ℝ) ^ 2 * (B : ℝ) ^ 2) ≤ (binaryMu n B).real {(B : ℝ)}) ∧
    (1 / (4 * (n : ℝ)) ≤ (binaryNu n B).real {((n * B : ℕ) : ℝ)} ∧
      (binaryMu n B).real {((n * B : ℕ) : ℝ)} = 0) ∧
    ((n : ℝ) ≤ binaryNormalizer n B ∧
      ∀ j : ℕ, |binaryWeight n B j| ≤ 8 * ((n * B : ℕ) : ℝ) ^ 2 / (binaryNode n B j) ^ 2) := by
  refine ⟨fun K _ hs ↦ finiteBinaryWeight_annihilation hn hB K hs,
    fun K ↦ finiteBinaryWeight_two hn hB K,
    fun K u hann hu2 j hj ↦ finiteBinaryWeight_unique hn hB hann hu2 hj,
    fun j ↦ tendsto_finiteBinaryWeight hn hB j,
    binaryPosNormalizer_eq_binaryNegNormalizer hn hB,
    binaryNormalizer_pos hn hB,
    isNonnegDist_binaryNu hn hB,
    isNonnegDist_binaryMu hn hB,
    disjoint_evenAtomSet_oddAtomSet hn hB,
    binaryNu_compl_evenAtomSet,
    binaryMu_compl_oddAtomSet,
    fun j ↦ by rw [binaryNu_real_singleton hn hB j, binaryNuProb_def],
    fun j ↦ by rw [binaryMu_real_singleton hn hB j, binaryMuProb_def],
    momentEquivalent_binaryMu_binaryNu hn hB,
    ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩,
    ⟨le_binaryNormalizer hn hB, fun j ↦ abs_binaryWeight_le_sq hn hB j⟩⟩
  · have h0 := binaryNu_real_singleton hn hB 0
    rw [binaryNode_zero] at h0; rw [h0]; exact binaryNuProb_zero_ge hn hB
  · have h0 := binaryMu_real_singleton hn hB 0
    rw [binaryNode_zero] at h0; rw [h0]; exact binaryMuProb_zero n B
  · have h1 := binaryNu_real_singleton hn hB 1
    rw [binaryNode_one] at h1; rw [h1]; exact binaryNuProb_one n B
  · have h1 := binaryMu_real_singleton hn hB 1
    rw [binaryNode_one] at h1; rw [h1]; exact binaryMuProb_one_ge hn hB
  · have h2 := binaryNu_real_singleton hn hB 2
    rw [binaryNode_two] at h2; rw [h2]; exact binaryNuProb_two_ge hn hB
  · have h2 := binaryMu_real_singleton hn hB 2
    rw [binaryNode_two] at h2; rw [h2]; exact binaryMuProb_two n B

/-- Main binary separator theorem:
for every `n, B ≥ 3`, there exist weights `(w_j)`, a normalizer `W > 0`, and disjoint-support
all-moment-equivalent nonnegative distributions `μ` and `ν` on `x_j = binaryNode n B j` with the
explicit atom, normalizer, and quadratic weight-decay bounds. -/
theorem binary_separator {n B : ℕ} (hn : 3 ≤ n) (hB : 3 ≤ B) :
    ∃ (w : ℕ → ℝ) (W : ℝ) (μ ν : Measure ℝ) (Sμ Sν : Set ℝ),
      0 < W ∧
      IsNonnegDist μ ∧
      IsNonnegDist ν ∧
      Disjoint Sμ Sν ∧
      Sμ ⊆ oddAtomSet n B ∧
      Sν ⊆ evenAtomSet n B ∧
      μ Sμᶜ = 0 ∧
      ν Sνᶜ = 0 ∧
      (∀ j : ℕ, ν.real {binaryNode n B j} = if Even j then w j / W else 0) ∧
      (∀ j : ℕ, μ.real {binaryNode n B j} = if Odd j then |w j| / W else 0) ∧
      MomentEquivalent μ ν ∧
      1 - 2 / (n : ℝ) ≤ ν.real {binaryNode n B 0} ∧
      1 - 1 / ((n : ℝ) ^ 2 * (B : ℝ) ^ 2) ≤ μ.real {binaryNode n B 1} ∧
      1 / (4 * (n : ℝ)) ≤ ν.real {binaryNode n B 2} ∧
      μ.real {binaryNode n B 0} = 0 ∧
      ν.real {binaryNode n B 1} = 0 ∧
      μ.real {binaryNode n B 2} = 0 ∧
      (n : ℝ) ≤ W ∧
      ∀ j : ℕ, |w j| ≤ 8 * ((n * B : ℕ) : ℝ) ^ 2 / (binaryNode n B j) ^ 2 := by
  obtain ⟨_, _, _, _, _, hWpos, hNu, hMu, hdisj, hNuC, hMuC, hNuS, hMuS, hMom,
    ⟨hp0, hq0⟩, ⟨hp1, hq1⟩, ⟨hp2, hq2⟩, hWge, hdec⟩ := binary_separator_extended hn hB
  refine ⟨binaryWeight n B, binaryNormalizer n B, binaryMu n B, binaryNu n B,
    oddAtomSet n B, evenAtomSet n B, hWpos, hMu, hNu, hdisj.symm, Subset.rfl, Subset.rfl,
    hMuC, hNuC, hNuS, hMuS, hMom,
    ?_, ?_, ?_, ?_, ?_, ?_, hWge, hdec⟩
  · rwa [binaryNode_zero]
  · rwa [binaryNode_one]
  · rwa [binaryNode_two]
  · rwa [binaryNode_zero]
  · rwa [binaryNode_one]
  · rwa [binaryNode_two]

/-- The pair `{binaryMu n B, binaryNu n B}` forms a Stieltjes-type class for
`momentSeq (binaryMu n B)` whenever `3 ≤ n` and `3 ≤ B`. -/
theorem isStieltjesTypeClass_binarySeparator {n B : ℕ} (hn : 3 ≤ n) (hB : 3 ≤ B) :
    IsStieltjesTypeClass (momentSeq (binaryMu n B)) {binaryMu n B, binaryNu n B} := by
  refine isStieltjesTypeClass_iff.mpr
    ⟨?_, ⟨binaryMu n B, by simp, binaryNu n B, by simp, binaryMu_ne_binaryNu hn hB⟩⟩
  rintro ψ (rfl | rfl)
  · exact mem_momentAmbiguityClass_iff.mpr
      ⟨isNonnegDist_binaryMu hn hB, hasAllMoments_binaryMu hn hB, rfl⟩
  · exact mem_momentAmbiguityClass_iff.mpr
      ⟨isNonnegDist_binaryNu hn hB, hasAllMoments_binaryNu hn hB,
        (momentEquivalent_binaryMu_binaryNu hn hB).momentSeq_eq.symm⟩

end Papers.arxiv_2609_31090

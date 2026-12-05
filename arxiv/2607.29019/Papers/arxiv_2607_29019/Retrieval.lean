module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Gao, Gang Quan, Scott Piersall, Qian
   Lou, Dongdong Wang, Liqiang Wang, "GoldenRetriever: Non-Interactive Homomorphic Encrypted
   Retrieval for Privacy-Preserving RAG", arXiv:2607.29019, https://arxiv.org/abs/2607.29019.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_29019.Defs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2607_29019.Polarization

/-!
# GoldenRetriever: Similarity, Threshold Selection, and Exact Token Reconstruction

Formalization of Sections 4.2, 4.3, 4.4 (precision requirement), 4.5, and 6.5 (threshold trade-off)
of `arXiv:2607.29019` (`main.tex`).

## Main results

- `Papers.arxiv_2607_29019.cosineSimilarity_eq_inner_of_unit`,
  `Papers.arxiv_2607_29019.cosineSimilarity_eq_sum_of_unit`,
  `Papers.arxiv_2607_29019.abs_cosineSimilarity_le_one`:
  cosine similarity reduces to inner product / dot product on unit-normalized embeddings and lies
  in `[-1, 1]` (Section 4.2, Eqs. (1)–(3)).
- `Papers.arxiv_2607_29019.thresholdMask_pointwise_indep`,
  `Papers.arxiv_2607_29019.selectedDocs_antitone`,
  `Papers.arxiv_2607_29019.card_selectedDocs_antitone`,
  `Papers.arxiv_2607_29019.retrievalRecall_antitone`:
  pointwise non-interactive independence and threshold-size/recall trade-off monotonicity
  (Section 4.3, Eq. (4); Section 6.5).
- `Papers.arxiv_2607_29019.round_eq_of_abs_sub_lt_half`,
  `Papers.arxiv_2607_29019.round_masked_token_eq`:
  rounding recovery under `|x̃ - bx| < 0.5` and precision threshold `|m - b| ≤ 1 / (2V)`
  (Section 4.4, Eqs. (6)–(9)).
- `Papers.arxiv_2607_29019.goldenRetriever_exact_reconstruction`,
  `Papers.arxiv_2607_29019.goldenRetriever_exact_reconstruction_60000`,
  `Papers.arxiv_2607_29019.goldenRetriever_exists_exact_reconstruction`:
  end-to-end exact recovery of all `B × T` tokens (100% token and document accuracy) under
  approximate homomorphic threshold masks (Sections 4.4–4.5).
- `Papers.arxiv_2607_29019.goldenRetriever_nonvacuity_witness`:
  unconditional non-degenerate intended-domain witness (`B = 3, D = 2, T = 2, V = 60000, δ = 0.02`).
-/

public section

namespace Papers.arxiv_2607_29019

open Polynomial

/-! ### Section 4.2: Cosine Similarity on Unit-Normalized Embeddings -/

/-- For unit-normalized query and document embeddings, cosine similarity reduces to their inner
product `s_i = ⟨q, d_i⟩` (`main.tex`, Section 4.2, Eq. (2)). -/
theorem cosineSimilarity_eq_inner_of_unit {D : ℕ} {q d : EuclideanSpace ℝ (Fin D)}
    (hq : ‖q‖ = 1) (hd : ‖d‖ = 1) :
    cosineSimilarity q d = inner ℝ q d := by
  rw [cosineSimilarity_eq, hq, hd, mul_one, div_one]

/-- Coordinate dot-product form `s_i = qᵀ d_i = ∑_k q_k d_{i, k}` for unit-normalized embeddings
(`main.tex`, Section 4.2, Eq. (2)). -/
theorem cosineSimilarity_eq_sum_of_unit {D : ℕ} {q d : EuclideanSpace ℝ (Fin D)}
    (hq : ‖q‖ = 1) (hd : ‖d‖ = 1) :
    cosineSimilarity q d = ∑ k : Fin D, q k * d k := by
  rw [cosineSimilarity_eq_inner_of_unit hq hd, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [mul_comm]

/-- Cauchy–Schwarz bound: unit-normalized embeddings have cosine similarity in `[-1, 1]`. -/
theorem abs_cosineSimilarity_le_one {D : ℕ} {q d : EuclideanSpace ℝ (Fin D)}
    (hq : ‖q‖ = 1) (hd : ‖d‖ = 1) :
    |cosineSimilarity q d| ≤ 1 := by
  rw [cosineSimilarity_eq_inner_of_unit hq hd]
  calc |inner ℝ q d| ≤ ‖q‖ * ‖d‖ := abs_real_inner_le_norm q d
    _ = 1 := by rw [hq, hd, mul_one]

/-- Every entry of `cosineScores q docs` lies in `[-1, 1]` when `q` and all rows of `docs` are
unit-normalized. -/
theorem abs_cosineScores_le_one {B D : ℕ} {q : EuclideanSpace ℝ (Fin D)}
    {docs : Fin B → EuclideanSpace ℝ (Fin D)} (hq : ‖q‖ = 1) (hd : ∀ i, ‖docs i‖ = 1) (i : Fin B) :
    |cosineScores q docs i| ≤ 1 := by
  rw [cosineScores_apply]
  exact abs_cosineSimilarity_le_one hq (hd i)

/-! ### Section 4.3: Threshold-Based Selection Properties -/

/-- Every entry of the ideal threshold mask lies in `{0, 1}` (`main.tex`, Section 4.3, Eq. (4)). -/
theorem thresholdMask_zero_or_one {B : ℕ} (s : Fin B → ℝ) (τ : ℝ) (i : Fin B) :
    thresholdMask s τ i = 0 ∨ thresholdMask s τ i = 1 := by
  rcases lt_or_ge τ (s i) with h | h
  · exact Or.inr (thresholdMask_of_gt s τ h)
  · exact Or.inl (thresholdMask_of_le s τ h)

/-- **Pointwise independence (`main.tex`, Section 4.3, Non-Interactive Property)**:
the selection decision for document `i` depends solely on `s i` and `τ`, independently of all
other documents' similarity scores. -/
theorem thresholdMask_pointwise_indep {B : ℕ} {s₁ s₂ : Fin B → ℝ} (τ : ℝ) {i : Fin B}
    (h : s₁ i = s₂ i) :
    thresholdMask s₁ τ i = thresholdMask s₂ τ i := by
  rcases lt_or_ge τ (s₁ i) with hlt | hle
  · rw [thresholdMask_of_gt s₁ τ hlt, thresholdMask_of_gt s₂ τ (h ▸ hlt)]
  · rw [thresholdMask_of_le s₁ τ hle, thresholdMask_of_le s₂ τ (h ▸ hle)]

/-- Increasing the threshold `τ` shrinks the selected document set (`main.tex`, Sections 4.3
and 6.5). -/
theorem selectedDocs_antitone {B : ℕ} (s : Fin B → ℝ) {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂) :
    selectedDocs s τ₂ ⊆ selectedDocs s τ₁ := by
  intro i hi
  rw [mem_selectedDocs] at hi ⊢
  exact lt_of_le_of_lt hτ hi

/-- Output size `(selectedDocs s τ).card` is nonincreasing in the threshold `τ` (`main.tex`,
Section 6.5, Table 4). -/
theorem card_selectedDocs_antitone {B : ℕ} (s : Fin B → ℝ) {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂) :
    (selectedDocs s τ₂).card ≤ (selectedDocs s τ₁).card :=
  Finset.card_le_card (selectedDocs_antitone s hτ)

/-- Retrieval recall is nonincreasing in the threshold `τ` (`main.tex`, Section 6.5, Table 4). -/
theorem retrievalRecall_antitone {B : ℕ} (s : Fin B → ℝ) (relevant : Finset (Fin B))
    {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂) :
    retrievalRecall relevant (selectedDocs s τ₂) ≤
      retrievalRecall relevant (selectedDocs s τ₁) := by
  rw [retrievalRecall_eq, retrievalRecall_eq]
  have hsub : relevant ∩ selectedDocs s τ₂ ⊆ relevant ∩ selectedDocs s τ₁ :=
    Finset.inter_subset_inter_left (selectedDocs_antitone s hτ)
  have hcard : ((relevant ∩ selectedDocs s τ₂).card : ℝ) ≤
      ((relevant ∩ selectedDocs s τ₁).card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card hsub)
  exact div_le_div_of_nonneg_right hcard (Nat.cast_nonneg _)

/-- Full recall (`1`) holds whenever every relevant document is selected. -/
theorem retrievalRecall_eq_one_of_subset {B : ℕ} {relevant selected : Finset (Fin B)}
    (hrel : relevant.Nonempty) (hsub : relevant ⊆ selected) :
    retrievalRecall relevant selected = 1 := by
  rw [retrievalRecall_eq, Finset.inter_eq_left.mpr hsub]
  have hpos : (relevant.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hrel)
  exact div_self hpos

/-- Exact recovery of the relevant document set when `τ` separates relevant from non-relevant
scores. -/
theorem selectedDocs_eq_of_separated {B : ℕ} (s : Fin B → ℝ) (relevant : Finset (Fin B)) (τ : ℝ)
    (hpos : ∀ i ∈ relevant, τ < s i) (hneg : ∀ i ∉ relevant, s i ≤ τ) :
    selectedDocs s τ = relevant := by
  ext i
  rw [mem_selectedDocs]
  constructor
  · intro hlt
    by_contra hi
    exact not_lt_of_ge (hneg i hi) hlt
  · exact hpos i

/-! ### Sections 4.4–4.5: Rounding Recovery and End-to-End Exact Reconstruction -/

/-- **Exact integer rounding recovery (`main.tex`, Section 4.4, Eq. (8))**:
if a real value `y` lies strictly within distance `1 / 2` of an integer `z`, then `round y = z`. -/
theorem round_eq_of_abs_sub_lt_half {y : ℝ} {z : ℤ} (h : |y - (z : ℝ)| < 1 / 2) :
    round y = z := by
  rw [round_eq_iff, Set.mem_Ico]
  have habs := abs_lt.mp h
  constructor <;> linarith

/-- **Token precision bound (`main.tex`, Section 4.4, Eqs. (7)–(9) and Eq. (18))**:
for a token ID `x ∈ [0, V)` (`V > 0`), binary target `b ∈ {0, 1}`, and approximate mask `m`
satisfying `|m - b| ≤ 1 / (2V)`, the masked value `m * x` stays strictly within `0.5` of `b * x`. -/
theorem abs_masked_token_sub_lt_half {m b V : ℝ} {x : ℤ} (hV : 0 < V)
    (hx0 : 0 ≤ x) (hxV : (x : ℝ) < V) (hm : |m - b| ≤ 1 / (2 * V)) :
    |m * (x : ℝ) - b * (x : ℝ)| < 1 / 2 := by
  have hx0' : (0 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx0
  have hpos : 0 < 1 / (2 * V) := by positivity
  calc |m * (x : ℝ) - b * (x : ℝ)|
      = |(m - b) * (x : ℝ)| := by ring_nf
    _ = |m - b| * |(x : ℝ)| := abs_mul _ _
    _ = |m - b| * (x : ℝ) := by rw [abs_of_nonneg hx0']
    _ ≤ (1 / (2 * V)) * (x : ℝ) := mul_le_mul_of_nonneg_right hm hx0'
    _ < (1 / (2 * V)) * V := mul_lt_mul_of_pos_left hxV hpos
    _ = 1 / 2 := by field_simp

/-- Exact integer recovery of a selected token (`b = 1`) under `|m - 1| ≤ 1 / (2V)`. -/
theorem round_masked_token_selected {m V : ℝ} {x : ℤ} (hV : 0 < V)
    (hx0 : 0 ≤ x) (hxV : (x : ℝ) < V) (hm : |m - 1| ≤ 1 / (2 * V)) :
    round (m * (x : ℝ)) = x := by
  apply round_eq_of_abs_sub_lt_half
  simpa only [one_mul] using abs_masked_token_sub_lt_half hV hx0 hxV hm

/-- Exact zero recovery of a non-selected token (`b = 0`) under `|m| ≤ 1 / (2V)`. -/
theorem round_masked_token_unselected {m V : ℝ} {x : ℤ} (hV : 0 < V)
    (hx0 : 0 ≤ x) (hxV : (x : ℝ) < V) (hm : |m - 0| ≤ 1 / (2 * V)) :
    round (m * (x : ℝ)) = 0 := by
  apply round_eq_of_abs_sub_lt_half
  simpa only [zero_mul, Int.cast_zero] using abs_masked_token_sub_lt_half hV hx0 hxV hm

/-- **End-to-end exact reconstruction theorem (`main.tex`, Sections 4.4–4.5)**:
if the approximate threshold mask `mHat` has pointwise error at most `δ` from the ideal binary
threshold mask, and the polarization polynomial `p` contracts errors of size `≤ δ` around `{0, 1}`
to at most `1 / (2V)`, then decrypting and rounding every entry of the full-structure `B × T`
masked token matrix exactly recovers every selected document's tokens and zeros every non-selected
document (100% token accuracy and 100% document accuracy). -/
theorem goldenRetriever_exact_reconstruction {B D T : ℕ}
    (q : EuclideanSpace ℝ (Fin D)) (docs : Fin B → EuclideanSpace ℝ (Fin D))
    (tokens : Matrix (Fin B) (Fin T) ℤ) (τ V δ : ℝ) (hV : 0 < V)
    (htok : ∀ i j, 0 ≤ tokens i j ∧ (tokens i j : ℝ) < V)
    (mHat : Fin B → ℝ)
    (hmask : ∀ i, |mHat i - thresholdMask (cosineScores q docs) τ i| ≤ δ)
    (p : ℝ[X])
    (hpol : ∀ b : ℝ, (b = 0 ∨ b = 1) → ∀ ε : ℝ, |ε| ≤ δ → |p.eval (b + ε) - b| ≤ 1 / (2 * V)) :
    reconstructTokenMatrix (maskedTokenMatrix (fun i => p.eval (mHat i)) tokens) =
      expectedMaskedTokenMatrix (cosineScores q docs) tokens τ := by
  ext i j
  rw [reconstructTokenMatrix_apply, maskedTokenMatrix_apply]
  have hmi := hmask i
  have hti := htok i j
  rcases lt_or_ge τ (cosineScores q docs i) with hlt | hle
  · rw [expectedMaskedTokenMatrix_of_gt (cosineScores q docs) tokens τ j hlt]
    rw [thresholdMask_of_gt (cosineScores q docs) τ hlt] at hmi
    have hpol1 := hpol 1 (Or.inr rfl) (mHat i - 1) hmi
    rw [add_sub_cancel] at hpol1
    exact round_masked_token_selected hV hti.1 hti.2 hpol1
  · rw [expectedMaskedTokenMatrix_of_le (cosineScores q docs) tokens τ j hle]
    rw [thresholdMask_of_le (cosineScores q docs) τ hle] at hmi
    have hpol0 := hpol 0 (Or.inl rfl) (mHat i - 0) hmi
    rw [add_sub_cancel] at hpol0
    exact round_masked_token_unselected hV hti.1 hti.2 hpol0

/-- **Concrete GoldenRetriever exact reconstruction for `V = 60,000`, `δ = 0.02`, and the
degree-7 polarization polynomial `f(x) = 35x^4 - 84x^5 + 70x^6 - 20x^7` (`main.tex`,
Sections 4.4–4.5)**. -/
theorem goldenRetriever_exact_reconstruction_60000 {B D T : ℕ}
    (q : EuclideanSpace ℝ (Fin D)) (docs : Fin B → EuclideanSpace ℝ (Fin D))
    (tokens : Matrix (Fin B) (Fin T) ℤ) (τ : ℝ)
    (htok : ∀ i j, 0 ≤ tokens i j ∧ tokens i j < 60000)
    (mHat : Fin B → ℝ)
    (hmask : ∀ i, |mHat i - thresholdMask (cosineScores q docs) τ i| ≤ 0.02) :
    reconstructTokenMatrix (maskedTokenMatrix (fun i => polarizationPoly.eval (mHat i)) tokens) =
      expectedMaskedTokenMatrix (cosineScores q docs) tokens τ := by
  refine goldenRetriever_exact_reconstruction q docs tokens τ 60000 0.02 (by norm_num) ?_ mHat hmask
    polarizationPoly ?_
  · intro i j
    exact ⟨(htok i j).1, by exact_mod_cast (htok i j).2⟩
  · intro b hb ε hε
    have hlt := polarizationPoly_error_lt_true_tolerance hb hε
    have heq : (0.5 : ℝ) / 60000 = 1 / (2 * (60000 : ℝ)) := by norm_num
    exact le_of_lt (heq ▸ hlt)

/-- **Arbitrary-vocabulary end-to-end exact reconstruction (`main.tex`, Section 4.4,
lines 297–306)**: for any vocabulary size `V > 0` and any input error bound `δ ≥ 0` with
`4 δ (1 + δ) < 1`, there exists an order `r ≥ 1` such that `smoothstepPoly r` guarantees exact
reconstruction of the full `B × T` token matrix for every corpus, query, threshold, and
`δ`-accurate approximate mask. -/
theorem goldenRetriever_exists_exact_reconstruction {V δ : ℝ} (hV : 0 < V) (hδ0 : 0 ≤ δ)
    (hδ : 4 * δ * (1 + δ) < 1) :
    ∃ r : ℕ, 1 ≤ r ∧
      ∀ {B D T : ℕ} (q : EuclideanSpace ℝ (Fin D)) (docs : Fin B → EuclideanSpace ℝ (Fin D))
        (tokens : Matrix (Fin B) (Fin T) ℤ) (τ : ℝ),
        (∀ i j, 0 ≤ tokens i j ∧ (tokens i j : ℝ) < V) →
        ∀ mHat : Fin B → ℝ,
        (∀ i, |mHat i - thresholdMask (cosineScores q docs) τ i| ≤ δ) →
        reconstructTokenMatrix
          (maskedTokenMatrix (fun i => (smoothstepPoly r).eval (mHat i)) tokens) =
            expectedMaskedTokenMatrix (cosineScores q docs) tokens τ := by
  obtain ⟨r, hr, hpol⟩ := exists_smoothstepPoly_for_vocab hV hδ0 hδ
  exact ⟨r, hr, fun q docs tokens τ htok mHat hmask =>
    goldenRetriever_exact_reconstruction q docs tokens τ V δ hV htok mHat hmask (smoothstepPoly r)
      fun b hb ε hε => le_of_lt (hpol b hb ε hε)⟩

/-! ### Unconditional Non-Degenerate Intended-Domain Witness -/

/-- Unconditional joint-hypothesis witness on a non-degenerate `B = 3`, `D = 2`, `T = 2` corpus
with unit-normalized embeddings, nontrivial token IDs up to `59,999`, threshold `τ = 0.5`
selecting 2 of 3 documents, and worst-case `±0.02` approximate mask perturbations. -/
theorem goldenRetriever_nonvacuity_witness :
    ∃ (q : EuclideanSpace ℝ (Fin 2)) (docs : Fin 3 → EuclideanSpace ℝ (Fin 2))
      (tokens : Matrix (Fin 3) (Fin 2) ℤ) (mHat : Fin 3 → ℝ),
      ‖q‖ = 1 ∧ (∀ i, ‖docs i‖ = 1) ∧
      (∀ i j, 0 ≤ tokens i j ∧ tokens i j < 60000) ∧
      (∀ i, |mHat i - thresholdMask (cosineScores q docs) (1 / 2) i| ≤ 0.02) ∧
      selectedDocs (cosineScores q docs) (1 / 2) = {0, 1} ∧
      reconstructTokenMatrix
        (maskedTokenMatrix (fun i => polarizationPoly.eval (mHat i)) tokens) =
          expectedMaskedTokenMatrix (cosineScores q docs) tokens (1 / 2) := by
  let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun k => if k = 0 then 1 else 0
  let d0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun k => if k = 0 then 1 else 0
  let d1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun k => if k = 0 then 3 / 5 else 4 / 5
  let d2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun k => if k = 0 then 0 else 1
  let docs : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    fun i => match i with | ⟨0, _⟩ => d0 | ⟨1, _⟩ => d1 | ⟨2, _⟩ => d2
  let tokens : Matrix (Fin 3) (Fin 2) ℤ := Matrix.of fun i j =>
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => 12345
    | ⟨0, _⟩, ⟨1, _⟩ => 59999
    | ⟨1, _⟩, ⟨0, _⟩ => 42
    | ⟨1, _⟩, ⟨1, _⟩ => 31415
    | ⟨2, _⟩, ⟨0, _⟩ => 50000
    | ⟨2, _⟩, ⟨1, _⟩ => 100
  let mHat : Fin 3 → ℝ :=
    fun i => match i with | ⟨0, _⟩ => 0.98 | ⟨1, _⟩ => 1.02 | ⟨2, _⟩ => 0.02
  have hnorm_q : ‖q‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [q]
  have hnorm_d0 : ‖d0‖ = 1 := hnorm_q
  have hnorm_d1 : ‖d1‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp only [d1, Fin.sum_univ_two, ↓reduceIte, Fin.one_eq_zero_iff,
      OfNat.ofNat_ne_one, Real.norm_eq_abs, sq_abs]
    norm_num
  have hnorm_d2 : ‖d2‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [d2, Fin.sum_univ_two]
  have hnorm_docs : ∀ i : Fin 3, ‖docs i‖ = 1 := by
    intro i; fin_cases i
    · exact hnorm_d0
    · exact hnorm_d1
    · exact hnorm_d2
  have hs0 : cosineScores q docs 0 = 1 := by
    rw [cosineScores_apply, cosineSimilarity_eq_sum_of_unit hnorm_q (hnorm_docs 0)]
    simp [q, docs, d0]
  have hs1 : cosineScores q docs 1 = 3 / 5 := by
    rw [cosineScores_apply, cosineSimilarity_eq_sum_of_unit hnorm_q (hnorm_docs 1)]
    simp [q, docs, d1, Fin.sum_univ_two]
  have hs2 : cosineScores q docs 2 = 0 := by
    rw [cosineScores_apply, cosineSimilarity_eq_sum_of_unit hnorm_q (hnorm_docs 2)]
    simp [q, docs, d2, Fin.sum_univ_two]
  have htok : ∀ i j, 0 ≤ tokens i j ∧ tokens i j < 60000 := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [tokens]
  have hmask : ∀ i, |mHat i - thresholdMask (cosineScores q docs) (1 / 2) i| ≤ 0.02 := by
    intro i; fin_cases i
    · change |mHat 0 - thresholdMask (cosineScores q docs) (1 / 2) 0| ≤ 0.02
      rw [thresholdMask_of_gt _ _ (by rw [hs0]; norm_num)]
      norm_num [mHat]
    · change |mHat 1 - thresholdMask (cosineScores q docs) (1 / 2) 1| ≤ 0.02
      rw [thresholdMask_of_gt _ _ (by rw [hs1]; norm_num)]
      norm_num [mHat]
    · change |mHat 2 - thresholdMask (cosineScores q docs) (1 / 2) 2| ≤ 0.02
      rw [thresholdMask_of_le _ _ (by rw [hs2]; norm_num)]
      norm_num [mHat]
  have hsel : selectedDocs (cosineScores q docs) (1 / 2) = {0, 1} := by
    ext i
    rw [mem_selectedDocs]
    fin_cases i
    · simp only [Fin.zero_eta, Finset.mem_insert, Finset.mem_singleton, true_or, iff_true]
      rw [hs0]; norm_num
    · simp only [Fin.mk_one, Finset.mem_insert, Finset.mem_singleton, or_true, iff_true]
      rw [hs1]; norm_num
    · change 1 / 2 < cosineScores q docs 2 ↔ (2 : Fin 3) ∈ ({0, 1} : Finset (Fin 3))
      rw [hs2]
      norm_num
  exact ⟨q, docs, tokens, mHat, hnorm_q, hnorm_docs, htok, hmask, hsel,
    goldenRetriever_exact_reconstruction_60000 q docs tokens (1 / 2) htok mHat hmask⟩

end Papers.arxiv_2607_29019

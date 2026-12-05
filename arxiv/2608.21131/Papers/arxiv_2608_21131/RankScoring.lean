module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isamu Isozaki, Madison Bratina, Edward Kim,
   "Billion-Scale Nearest-Neighbor Search under Fully Homomorphic Encryption on a Single GPU,
   Balancing Leakage and Cost", arXiv:2608.21131, https://arxiv.org/abs/2608.21131. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.InformationTheory.Hamming

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rank-Reduced Cosine Scoring, Norm Recovery, Zero-Padding, and Residual PQ (`arXiv:2608.21131`)

Formalizes the rank-reduction norm-distortion and cosine-recovery analysis (§3.1,
`main.tex:212-258`), Deep1B zero-padding exactness (§4.3, `main.tex:467-469`, `main.tex:579-581`),
and additive/residual product quantization (§3.3, `main.tex:346-375`) from Isozaki, Bratina, and
Kim (`arXiv:2608.21131`).

## Main definitions

* `cosineSim`: cosine similarity `Real.cos (InnerProductGeometry.angle x y)` in any real inner
  product space.
* `projectVec`: linear rank-reduction projection `q ↦ Wᵀ q` from `EuclideanSpace ℝ (Fin d)` to
  `EuclideanSpace ℝ (Fin R)`.
* `zeroPad`: zero-padding embedding `EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D)` for
  `d ≤ D` (used for Deep1B `96 → 128`).
* `residualPQReconstruct`, `pqChunk`, `pqDistTable`: multi-subquantizer residual PQ reconstruction
  and precomputed query–codebook inner-product lookup table.
* `dbLeakAtK`: average top-`k` neighbor recovery fraction from PQ codes (via `hammingDist`).

## Main results

* `projection_distorts_norm`: linear rank projection does not in general preserve unit norm.
* `raw_score_eq_norm_mul_cosine`: for unit projected database vectors, `⟪qR, dR⟫ = ‖qR‖ cos θ`.
* `ranked_score_div_norm_eq_cosine`, `ranked_score_le_iff_cosine_le`: post-decryption division by
  `‖qR‖` recovers exact cosine similarity, and raw scores preserve cosine ranking order.
* `scaled_threshold_eq_sqrt_sq`, `membership_threshold_ge_iff`, `membership_chebyshev_margin_pos`,
  `membership_chebyshev_margin_neg`: scaled threshold `τ ‖qR‖ = √(τ² ‖qR‖²)` matches cosine
  thresholding identically and stays sign-accurate under Chebyshev error `ε` outside the margin
  `ε / ‖qR‖`.
* `zeroPad_inner`, `zeroPad_norm`, `zeroPad_cosineSim`, `deep1B_zeroPad_exact`: zero-padding
  preserves inner products, norms, and cosine similarity identically.
* `residualPQ_inner_eq_table_sum`, `residualPQ_oneHot_size_le_flat`: residual PQ inner product
  decomposes into a database-size-independent table lookup of size `M * L * K`.
-/

public section

namespace Papers.arxiv_2608_21131

section RankProjectionAndCosine

/-- Cosine similarity `cos ∠ (x, y)` in a real inner product space (`main.tex:228-230`,
`main.tex:692`). -/
noncomputable def cosineSim {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (x y : V) :
    ℝ :=
  Real.cos (InnerProductGeometry.angle x y)

/-- Cosine similarity of nonzero vectors equals `⟪x, y⟫ / (‖x‖ * ‖y‖)`. -/
theorem cosineSim_eq_inner_div {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y : V} (hx : x ≠ 0) (hy : y ≠ 0) :
    cosineSim x y = inner ℝ x y / (‖x‖ * ‖y‖) := by
  have h := InnerProductGeometry.cos_angle_mul_norm_mul_norm x y
  have hden : ‖x‖ * ‖y‖ ≠ 0 := mul_ne_zero (norm_ne_zero_iff.mpr hx) (norm_ne_zero_iff.mpr hy)
  unfold cosineSim
  rw [← h]
  field_simp [hden]

/-- Linear rank-reduction projection `q ↦ Wᵀ q` from `ℝ^d` to `ℝ^R` (`main.tex:214-225`). -/
noncomputable def projectVec {d R : ℕ} (W : Matrix (Fin d) (Fin R) ℝ)
    (q : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin R) :=
  (EuclideanSpace.equiv (Fin R) ℝ).symm (W.transpose.mulVec (EuclideanSpace.equiv (Fin d) ℝ q))

/-- Coordinate evaluation of `projectVec W q`. -/
theorem projectVec_apply {d R : ℕ} (W : Matrix (Fin d) (Fin R) ℝ)
    (q : EuclideanSpace ℝ (Fin d)) (r : Fin R) :
    projectVec W q r = ∑ j : Fin d, W j r * q j := by
  simp [projectVec, Matrix.mulVec, dotProduct]

/-- Projection does not preserve Euclidean norm in general: a unit vector projected linearly can
have strictly non-unit positive norm (`main.tex:227-228`). -/
theorem projection_distorts_norm :
    ∃ (W : Matrix (Fin 2) (Fin 1) ℝ) (q : EuclideanSpace ℝ (Fin 2)),
      ‖q‖ = 1 ∧ 0 < ‖projectVec W q‖ ∧ ‖projectVec W q‖ ≠ 1 := by
  let W : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let q : EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm fun i ↦ if i = 0 then (3 : ℝ) / 5 else 4 / 5
  have hq : ‖q‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin 2, ‖q i‖ ^ 2 = 1 := by
      simp [q, Fin.sum_univ_two]
      norm_num
    rw [hsum, Real.sqrt_one]
  have hproj : ‖projectVec W q‖ = 3 / 5 := by
    rw [EuclideanSpace.norm_eq]
    have h0 : projectVec W q 0 = 3 / 5 := by
      rw [projectVec_apply]
      simp [W, q, Fin.sum_univ_two]
    have hsum : ∑ i : Fin 1, ‖projectVec W q i‖ ^ 2 = (3 / 5 : ℝ) ^ 2 := by
      simp [h0]
    rw [hsum, Real.sqrt_sq (by norm_num)]
  refine ⟨W, q, hq, ?_, ?_⟩
  · rw [hproj]; norm_num
  · rw [hproj]; norm_num

/-- **Raw encrypted score identity** (§3.1, `main.tex:228-230`): when database vectors are
re-normalized in projected space (`‖dR‖ = 1`), the raw inner product equals `‖qR‖ * cos θ`. -/
theorem raw_score_eq_norm_mul_cosine {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (qR dR : V) (hd : ‖dR‖ = 1) :
    inner ℝ qR dR = ‖qR‖ * cosineSim qR dR := by
  have h := InnerProductGeometry.cos_angle_mul_norm_mul_norm qR dR
  rw [hd, mul_one] at h
  unfold cosineSim
  linarith

/-- **Ranked retrieval normalization** (§3.1, `main.tex:235-239`): for any nonzero projected query
`qR` and unit database vector `dR`, dividing the decrypted raw score by `‖qR‖` recovers exact
cosine similarity. -/
theorem ranked_score_div_norm_eq_cosine {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {qR dR : V} (hq : qR ≠ 0) (hd : ‖dR‖ = 1) :
    inner ℝ qR dR / ‖qR‖ = cosineSim qR dR := by
  rw [raw_score_eq_norm_mul_cosine qR dR hd]
  have hpos : ‖qR‖ ≠ 0 := norm_ne_zero_iff.mpr hq
  field_simp [hpos]

/-- Raw encrypted inner-product scores preserve weak cosine-similarity order across unit database
vectors for a fixed nonzero projected query (`main.tex:235-239`). -/
theorem ranked_score_le_iff_cosine_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {qR d₁ d₂ : V} (hq : qR ≠ 0) (hd₁ : ‖d₁‖ = 1) (hd₂ : ‖d₂‖ = 1) :
    inner ℝ qR d₁ ≤ inner ℝ qR d₂ ↔ cosineSim qR d₁ ≤ cosineSim qR d₂ := by
  rw [raw_score_eq_norm_mul_cosine qR d₁ hd₁, raw_score_eq_norm_mul_cosine qR d₂ hd₂]
  have hpos : 0 < ‖qR‖ := norm_pos_iff.mpr hq
  exact mul_le_mul_iff_right₀ hpos

/-- Raw encrypted inner-product scores preserve strict cosine-similarity order across unit database
vectors for a fixed nonzero projected query (`main.tex:235-239`). -/
theorem ranked_score_lt_iff_cosine_lt {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {qR d₁ d₂ : V} (hq : qR ≠ 0) (hd₁ : ‖d₁‖ = 1) (hd₂ : ‖d₂‖ = 1) :
    inner ℝ qR d₁ < inner ℝ qR d₂ ↔ cosineSim qR d₁ < cosineSim qR d₂ := by
  rw [raw_score_eq_norm_mul_cosine qR d₁ hd₁, raw_score_eq_norm_mul_cosine qR d₂ hd₂]
  have hpos : 0 < ‖qR‖ := norm_pos_iff.mpr hq
  exact mul_lt_mul_iff_right₀ hpos

/-- **Scaled threshold square-root identity** (§3.1, `main.tex:243`):
for `τ ≥ 0`, `τ ‖qR‖ = √(τ² ‖qR‖²)`. -/
theorem scaled_threshold_eq_sqrt_sq {V : Type*} [NormedAddCommGroup V]
    {τ : ℝ} (hτ : 0 ≤ τ) (qR : V) :
    τ * ‖qR‖ = Real.sqrt (τ ^ 2 * ‖qR‖ ^ 2) := by
  have hnn : 0 ≤ τ * ‖qR‖ := mul_nonneg hτ (norm_nonneg qR)
  rw [← mul_pow, Real.sqrt_sq hnn]

/-- **Membership search weak threshold equivalence** (§3.1, `main.tex:240-248`):
for nonzero `qR` and unit `dR`, `⟪qR, dR⟫ - τ ‖qR‖ ≥ 0 ↔ cos θ ≥ τ`. -/
theorem membership_threshold_ge_iff {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {qR dR : V} (hq : qR ≠ 0) (hd : ‖dR‖ = 1) (τ : ℝ) :
    0 ≤ inner ℝ qR dR - τ * ‖qR‖ ↔ τ ≤ cosineSim qR dR := by
  rw [raw_score_eq_norm_mul_cosine qR dR hd]
  have hpos : 0 < ‖qR‖ := norm_pos_iff.mpr hq
  constructor
  · intro h
    have hmul : ‖qR‖ * τ ≤ ‖qR‖ * cosineSim qR dR := by linarith
    exact (mul_le_mul_iff_right₀ hpos).mp hmul
  · intro h
    have hmul : ‖qR‖ * τ ≤ ‖qR‖ * cosineSim qR dR := (mul_le_mul_iff_right₀ hpos).mpr h
    linarith

/-- **Membership search strict positive sign equivalence** (§3.1, `main.tex:247`):
`⟪qR, dR⟫ - τ ‖qR‖ > 0 ↔ cos θ > τ`. -/
theorem membership_threshold_gt_iff {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {qR dR : V} (hq : qR ≠ 0) (hd : ‖dR‖ = 1) (τ : ℝ) :
    0 < inner ℝ qR dR - τ * ‖qR‖ ↔ τ < cosineSim qR dR := by
  rw [raw_score_eq_norm_mul_cosine qR dR hd]
  have hpos : 0 < ‖qR‖ := norm_pos_iff.mpr hq
  constructor
  · intro h
    have hmul : ‖qR‖ * τ < ‖qR‖ * cosineSim qR dR := by linarith
    exact (mul_lt_mul_iff_right₀ hpos).mp hmul
  · intro h
    have hmul : ‖qR‖ * τ < ‖qR‖ * cosineSim qR dR := (mul_lt_mul_iff_right₀ hpos).mpr h
    linarith

/-- **Membership search strict negative sign equivalence** (§3.1, `main.tex:247`):
`⟪qR, dR⟫ - τ ‖qR‖ < 0 ↔ cos θ < τ`. -/
theorem membership_threshold_lt_iff {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {qR dR : V} (hq : qR ≠ 0) (hd : ‖dR‖ = 1) (τ : ℝ) :
    inner ℝ qR dR - τ * ‖qR‖ < 0 ↔ cosineSim qR dR < τ := by
  rw [raw_score_eq_norm_mul_cosine qR dR hd]
  have hpos : 0 < ‖qR‖ := norm_pos_iff.mpr hq
  constructor
  · intro h
    have hmul : ‖qR‖ * cosineSim qR dR < ‖qR‖ * τ := by linarith
    exact (mul_lt_mul_iff_right₀ hpos).mp hmul
  · intro h
    have hmul : ‖qR‖ * cosineSim qR dR < ‖qR‖ * τ := (mul_lt_mul_iff_right₀ hpos).mpr h
    linarith

/-- Positive-side sign preservation when approximating `√(τ² ‖qR‖²) = τ ‖qR‖` by a polynomial `p`
(e.g. a low-degree Chebyshev approximant) with pointwise error `< ε` (`main.tex:242-249`). -/
theorem membership_chebyshev_margin_pos {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {qR dR : V} (hq : qR ≠ 0) (hd : ‖dR‖ = 1) {τ ε : ℝ} (hτ : 0 ≤ τ) (p : Polynomial ℝ)
    (herr : |p.eval (τ ^ 2 * ‖qR‖ ^ 2) - Real.sqrt (τ ^ 2 * ‖qR‖ ^ 2)| < ε)
    (hmargin : τ + ε / ‖qR‖ ≤ cosineSim qR dR) :
    0 < inner ℝ qR dR - p.eval (τ ^ 2 * ‖qR‖ ^ 2) := by
  rw [← scaled_threshold_eq_sqrt_sq hτ qR] at herr
  rw [raw_score_eq_norm_mul_cosine qR dR hd]
  have hpos : 0 < ‖qR‖ := norm_pos_iff.mpr hq
  have hupper : p.eval (τ ^ 2 * ‖qR‖ ^ 2) < τ * ‖qR‖ + ε := by linarith [(abs_lt.mp herr).2]
  have hmul : ‖qR‖ * (τ + ε / ‖qR‖) ≤ ‖qR‖ * cosineSim qR dR :=
    (mul_le_mul_iff_right₀ hpos).mpr hmargin
  have hsimp : ‖qR‖ * (τ + ε / ‖qR‖) = τ * ‖qR‖ + ε := by
    field_simp [hpos.ne']
  linarith

/-- Negative-side sign preservation when approximating `√(τ² ‖qR‖²) = τ ‖qR‖` by a polynomial `p`
(e.g. a low-degree Chebyshev approximant) with pointwise error `< ε` (`main.tex:242-249`). -/
theorem membership_chebyshev_margin_neg {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {qR dR : V} (hq : qR ≠ 0) (hd : ‖dR‖ = 1) {τ ε : ℝ} (hτ : 0 ≤ τ) (p : Polynomial ℝ)
    (herr : |p.eval (τ ^ 2 * ‖qR‖ ^ 2) - Real.sqrt (τ ^ 2 * ‖qR‖ ^ 2)| < ε)
    (hmargin : cosineSim qR dR ≤ τ - ε / ‖qR‖) :
    inner ℝ qR dR - p.eval (τ ^ 2 * ‖qR‖ ^ 2) < 0 := by
  rw [← scaled_threshold_eq_sqrt_sq hτ qR] at herr
  rw [raw_score_eq_norm_mul_cosine qR dR hd]
  have hpos : 0 < ‖qR‖ := norm_pos_iff.mpr hq
  have hlower : τ * ‖qR‖ - ε < p.eval (τ ^ 2 * ‖qR‖ ^ 2) := by linarith [(abs_lt.mp herr).1]
  have hmul : ‖qR‖ * cosineSim qR dR ≤ ‖qR‖ * (τ - ε / ‖qR‖) :=
    (mul_le_mul_iff_right₀ hpos).mpr hmargin
  have hsimp : ‖qR‖ * (τ - ε / ‖qR‖) = τ * ‖qR‖ - ε := by
    field_simp [hpos.ne']
  linarith

end RankProjectionAndCosine

section ZeroPadding

/-- Zero-padding embedding from `ℝ^d` to `ℝ^D` for `d ≤ D` (used for Deep1B `96 → 128`,
`main.tex:467-469`, `main.tex:579-581`). -/
noncomputable def zeroPad {d D : ℕ} (_h : d ≤ D) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin D) :=
  (EuclideanSpace.equiv (Fin D) ℝ).symm fun i ↦ if hi : i.val < d then x ⟨i.val, hi⟩ else 0

/-- Evaluating `zeroPad` at an index `i : Fin D`. -/
theorem zeroPad_apply {d D : ℕ} (h : d ≤ D) (x : EuclideanSpace ℝ (Fin d)) (i : Fin D) :
    zeroPad h x i = if hi : i.val < d then x ⟨i.val, hi⟩ else 0 := by
  rfl

/-- Zero-padding preserves Euclidean inner products identically (`main.tex:467-469`,
`main.tex:579-581`). -/
theorem zeroPad_inner {d D : ℕ} (h : d ≤ D) (x y : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (zeroPad h x) (zeroPad h y) = inner ℝ x y := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, zeroPad_apply]
  have hfilt :
      (∑ i : Fin D,
        (if hi : i.val < d then y ⟨i.val, hi⟩ else 0) *
          (if hi : i.val < d then x ⟨i.val, hi⟩ else 0)) =
      ∑ i ∈ (Finset.univ : Finset (Fin D)).filter (fun i ↦ i.val < d),
        if hi : i.val < d then y ⟨i.val, hi⟩ * x ⟨i.val, hi⟩ else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i.val < d
    · simp only [hi, ↓reduceDIte, ↓reduceIte]
    · simp only [hi, ↓reduceDIte, ↓reduceIte, mul_zero]
  rw [hfilt]
  symm
  refine Finset.sum_bij (fun (j : Fin d) _ ↦ ⟨j.val, lt_of_lt_of_le j.isLt h⟩) ?_ ?_ ?_ ?_
  · intro j _
    simp [j.isLt]
  · intro j₁ _ j₂ _ heq
    exact Fin.ext (congrArg (Fin.val : Fin D → ℕ) heq)
  · intro i hi
    rw [Finset.mem_filter] at hi
    exact ⟨⟨i.val, hi.2⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro j _
    simp [j.isLt]

/-- Zero-padding is an exact isometry (`‖zeroPad h x‖ = ‖x‖`). -/
theorem zeroPad_norm {d D : ℕ} (h : d ≤ D) (x : EuclideanSpace ℝ (Fin d)) :
    ‖zeroPad h x‖ = ‖x‖ := by
  have hsq : ‖zeroPad h x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, zeroPad_inner]
  nlinarith [norm_nonneg (zeroPad h x), norm_nonneg x]

/-- Zero-padding preserves unoriented angles identically. -/
theorem zeroPad_angle {d D : ℕ} (h : d ≤ D) (x y : EuclideanSpace ℝ (Fin d)) :
    InnerProductGeometry.angle (zeroPad h x) (zeroPad h y) = InnerProductGeometry.angle x y := by
  simp only [InnerProductGeometry.angle, zeroPad_inner, zeroPad_norm]

/-- Zero-padding preserves cosine similarity identically (`main.tex:467-469`, `main.tex:579-581`).
-/
theorem zeroPad_cosineSim {d D : ℕ} (h : d ≤ D) (x y : EuclideanSpace ℝ (Fin d)) :
    cosineSim (zeroPad h x) (zeroPad h y) = cosineSim x y := by
  simp only [cosineSim, zeroPad_angle]

/-- Deep1B specialization (`96 → 128` zero-padding): inner products, norms, and cosine
similarities are preserved identically (`main.tex:467-469`, `main.tex:579-581`). -/
theorem deep1B_zeroPad_exact (q d : EuclideanSpace ℝ (Fin 96)) :
    inner ℝ (zeroPad (by decide : 96 ≤ 128) q) (zeroPad (by decide : 96 ≤ 128) d) =
        inner ℝ q d ∧
      ‖zeroPad (by decide : 96 ≤ 128) q‖ = ‖q‖ ∧
      cosineSim (zeroPad (by decide : 96 ≤ 128) q) (zeroPad (by decide : 96 ≤ 128) d) =
        cosineSim q d :=
  ⟨zeroPad_inner _ q d, zeroPad_norm _ q, zeroPad_cosineSim _ q d⟩

end ZeroPadding

section ResidualPQ

/-- Additive / residual product quantization reconstruction
`c_i ≈ ⨁_{m=1}^M ∑_{l=1}^L CB^{(m)}_l[k^{(m)}_{i,l}]` (§3.3, `main.tex:351-356`). -/
noncomputable def residualPQReconstruct {M L K dm : ℕ}
    (cb : Fin M → Fin L → Fin K → EuclideanSpace ℝ (Fin dm))
    (code : Fin M → Fin L → Fin K) : EuclideanSpace ℝ (Fin M × Fin dm) :=
  (EuclideanSpace.equiv (Fin M × Fin dm) ℝ).symm
    fun p ↦ ∑ l : Fin L, cb p.1 l (code p.1 l) p.2

/-- Extracting the `m`-th `dm`-dimensional chunk from a concatenated vector in
`EuclideanSpace ℝ (Fin M × Fin dm)`. -/
noncomputable def pqChunk {M dm : ℕ} (q : EuclideanSpace ℝ (Fin M × Fin dm)) (m : Fin M) :
    EuclideanSpace ℝ (Fin dm) :=
  (EuclideanSpace.equiv (Fin dm) ℝ).symm fun j ↦ q (m, j)

/-- Precomputed query–codebook distance (inner-product) table of size `M * L * K`, independent of
the database size `N` (`main.tex:346-348`, `main.tex:362-364`). -/
noncomputable def pqDistTable {M L K dm : ℕ}
    (cb : Fin M → Fin L → Fin K → EuclideanSpace ℝ (Fin dm))
    (q : EuclideanSpace ℝ (Fin M × Fin dm)) (m : Fin M) (l : Fin L) (k : Fin K) : ℝ :=
  inner ℝ (pqChunk q m) (cb m l k)

/-- **Residual PQ distance-table identity** (§3.3, `main.tex:351-365`):
the inner product of `q` with a reconstructed residual PQ centroid equals the sum of `M * L`
lookups into the database-size-independent distance table `pqDistTable cb q`. -/
theorem residualPQ_inner_eq_table_sum {M L K dm : ℕ}
    (cb : Fin M → Fin L → Fin K → EuclideanSpace ℝ (Fin dm))
    (q : EuclideanSpace ℝ (Fin M × Fin dm))
    (code : Fin M → Fin L → Fin K) :
    inner ℝ q (residualPQReconstruct cb code) =
      ∑ m : Fin M, ∑ l : Fin L, pqDistTable cb q m l (code m l) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, residualPQReconstruct, pqDistTable,
    pqChunk]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  calc
    (∑ j : Fin dm, (∑ l : Fin L, cb m l (code m l) j) * q (m, j))
        = ∑ j : Fin dm, ∑ l : Fin L, cb m l (code m l) j * q (m, j) := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_mul _ _ _
    _ = ∑ l : Fin L, ∑ j : Fin dm, cb m l (code m l) j * q (m, j) := Finset.sum_comm

/-- One-hot select footprint comparison (§3.3, `main.tex:356-358`): representing `2 ^ L` flat
codewords via `L` binary (`K = 2`) residual levels uses `2 * L ≤ 2 ^ L` entries for all `L ≥ 1`
(strictly smaller for all `L ≥ 3`). -/
theorem residualPQ_oneHot_size_le_flat {L : ℕ} (hL : 1 ≤ L) :
    2 * L ≤ 2 ^ L := by
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
      have hpow : 2 ≤ 2 ^ n := by
        calc
          2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
      rw [pow_succ]
      omega

/-- Strict one-hot select reduction for `L ≥ 3` binary residual levels (`main.tex:356-358`). -/
theorem residualPQ_oneHot_size_lt_flat {L : ℕ} (hL : 3 ≤ L) :
    2 * L < 2 ^ L := by
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
      have hpow : 8 ≤ 2 ^ n := by
        calc
          8 = 2 ^ 3 := by norm_num
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
      rw [pow_succ]
      omega

/-- Code-space Hamming distance between two PQ codes, delegating directly to Mathlib's
`hammingDist` (`main.tex:367-370`). -/
def pqCodeHammingDist {S A : Type*} [Fintype S] [DecidableEq A] (c₁ c₂ : S → A) : ℕ :=
  hammingDist c₁ c₂

/-- `db-leak@k` metric (§3.3, `main.tex:367-373`): mean fraction of each centroid's true cosine
top-`k` neighbors recovered from plaintext PQ code Hamming neighbors. -/
noncomputable def dbLeakAtK {ι : Type*} [DecidableEq ι] (I : Finset ι) (k : ℕ)
    (codeTopK trueTopK : ι → Finset ι) : ℝ :=
  (∑ i ∈ I, ((codeTopK i ∩ trueTopK i).card : ℝ) / (k : ℝ)) / (I.card : ℝ)

/-- `db-leak@k` lies in `[0, 1]` whenever `k > 0` and each predicted or true neighbor set has
cardinality at most `k`. -/
theorem dbLeakAtK_mem_Icc {ι : Type*} [DecidableEq ι] (I : Finset ι) {k : ℕ} (hk : 0 < k)
    (codeTopK trueTopK : ι → Finset ι)
    (hcard : ∀ i ∈ I, (trueTopK i).card ≤ k) :
    0 ≤ dbLeakAtK I k codeTopK trueTopK ∧ dbLeakAtK I k codeTopK trueTopK ≤ 1 := by
  unfold dbLeakAtK
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  constructor
  · positivity
  · by_cases hI : I.card = 0
    · simp [hI]
    · have hIpos : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hI)
      rw [div_le_one hIpos]
      calc
        (∑ i ∈ I, ((codeTopK i ∩ trueTopK i).card : ℝ) / (k : ℝ))
            ≤ ∑ _i ∈ I, (1 : ℝ) := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              rw [div_le_one hkpos]
              have hle : (codeTopK i ∩ trueTopK i).card ≤ (trueTopK i).card :=
                Finset.card_le_card Finset.inter_subset_right
              exact_mod_cast le_trans hle (hcard i hi)
        _ = (I.card : ℝ) := by simp

end ResidualPQ

end Papers.arxiv_2608_21131

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niko Nikov, Leonardo Tolomeo, "Gaussian
   measures under the Navier-Stokes and heat flows are mutually singular", arXiv:2610.23591,
   https://arxiv.org/abs/2610.23591. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_23591.TorusCalculus
public import Papers.arxiv_2610_23591.WickIsserlis

import PaperLib.Order.Partition.Pairing

/-!
# Mode-Level Gaussian Pairings and Two-Dimensional Cancellation Identities

This module formalizes the mode-level Gaussian pairing calculus and two-dimensional cancellation
identities used in the proof of Lemma `\label{lem:Gaussian expectations}` in Section 3 of Niko
Nikov and Leonardo Tolomeo, *"Gaussian measures under the
Navier-Stokes and heat flows are mutually singular"*, `arXiv:2610.23591`, under standard Lean
axioms:

1. **Projected mode symbol and projected Gaussian modes**: `modeProjMatrix`, `modeProjVec`,
   `projGaussianMode`, divergence-freeness, Hermitian symmetry, second moment
   `𝔼[‖g_n‖^2] = d - 1`, and coordinate covariances.
2. **Quadratic mode interaction pairings**: `quadModePair`, `quadModeCoeff`, vanishing at
   `n₁ = n₂`, orthogonality across distinct unordered pairs, and the exact second-moment pairing
   formula.
3. **Two-dimensional cancellation identities**: `det2`, `dot2`, `perpCVec2`, `twoDScalarMode`,
   pointwise 2D quadratic cancellation, and 2D second-moment
   cancellation.

## Main declarations

* `modeProjMatrix`, `modeProjVec`, `projGaussianMode`, `traceProjPair`, `quadModePair`,
  `quadModeCoeff`, `quadModePair_apply_eq_sum`
* `integrable_mul_four_G`, `integrable_mul_eight_G`, `integral_mul_four_G_wick`
* `integral_norm_sq_projGaussianMode`, `integral_quadModePair_inner_eq_zero_of_ne_pair`,
  `integral_norm_sq_quadModePair`
* `det2`, `dot2`, `perpCVec2`, `twoDScalarMode`, `quadModePair_twoD`,
  `integral_norm_sq_quadModePair_twoD`

## Source correspondence

* `draft_34_submission.tex` (`arXiv:2610.23591`):
  Section 3 (`\label{sec:gaussian}`, Proof of Lemma `\label{lem:Gaussian expectations}`,
  lines 707–812, including `\label{eqn:Zj pairings}`, and
  `\label{eqn:Zj pairings 2d moment}`).

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2610_23591

open Finset MeasureTheory Complex WithLp
open scoped BigOperators Real ComplexConjugate InnerProductSpace

/-! ### 1. Projected Mode Symbol and Projected Gaussian Modes -/

/-- Real symmetric matrix entries of the Leray projection symbol
$(\Pi_n)_{ij} = \delta_{ij} - n_i n_j / |n|^2$ for $n \ne 0$, and $0$ for $n = 0$. -/
def modeProjMatrix {d : ℕ} (n : Fin d → ℤ) (i j : Fin d) : ℝ :=
  if n = 0 then 0 else (if i = j then 1 else 0) - (n i : ℝ) * (n j : ℝ) / (freqSq n : ℝ)

theorem modeProjMatrix_def {d : ℕ} (n : Fin d → ℤ) (i j : Fin d) :
    modeProjMatrix n i j =
      if n = 0 then 0 else (if i = j then 1 else 0) - (n i : ℝ) * (n j : ℝ) / (freqSq n : ℝ) := by
  rfl

@[simp] theorem modeProjMatrix_zero {d : ℕ} (i j : Fin d) :
    modeProjMatrix (0 : Fin d → ℤ) i j = 0 := by simp [modeProjMatrix]

@[simp] theorem modeProjMatrix_neg {d : ℕ} (n : Fin d → ℤ) (i j : Fin d) :
    modeProjMatrix (-n) i j = modeProjMatrix n i j := by
  by_cases hn : n = 0
  · subst hn; simp
  · simp [modeProjMatrix, hn]

/-- Symmetry $(\Pi_n)_{ij} = (\Pi_n)_{ji}$ of the Leray projection matrix. -/
theorem modeProjMatrix_symm {d : ℕ} (n : Fin d → ℤ) (i j : Fin d) :
    modeProjMatrix n i j = modeProjMatrix n j i := by
  by_cases hn : n = 0
  · simp [modeProjMatrix, hn]
  · simp only [modeProjMatrix, hn, ↓reduceIte, eq_comm (a := i), mul_comm (n i : ℝ)]

/-- Leray orthogonal projection $\Pi_n v = v - \frac{v \cdot n}{|n|^2} n$ on $\mathbb{C}^d$
(and $0$ when $n = 0$). -/
def modeProjVec {d : ℕ} (n : Fin d → ℤ) (v : CVec d) : CVec d :=
  if n = 0 then 0 else v - (cvecDot v (freqCVec n) / (freqSq n : ℂ)) • freqCVec n

theorem modeProjVec_def {d : ℕ} (n : Fin d → ℤ) (v : CVec d) :
    modeProjVec n v =
      if n = 0 then 0 else v - (cvecDot v (freqCVec n) / (freqSq n : ℂ)) • freqCVec n := by
  rfl

@[simp] theorem modeProjVec_zero_freq {d : ℕ} (v : CVec d) :
    modeProjVec (0 : Fin d → ℤ) v = 0 := by simp [modeProjVec]

@[simp] theorem modeProjVec_zero {d : ℕ} (n : Fin d → ℤ) :
    modeProjVec n 0 = 0 := by by_cases hn : n = 0 <;> simp [modeProjVec, hn]

@[simp] theorem modeProjVec_neg_freq {d : ℕ} (n : Fin d → ℤ) (v : CVec d) :
    modeProjVec (-n) v = modeProjVec n v := by
  by_cases hn : n = 0
  · subst hn; simp
  · simp only [modeProjVec, neg_eq_zero, hn, ↓reduceIte, freqCVec_neg, cvecDot_neg_right,
      freqSq_neg, neg_div, neg_smul, smul_neg, neg_neg]

/-- Additivity of the mode-wise Leray projection $\Pi_n$ on $\mathbb{C}^d$. -/
theorem modeProjVec_add {d : ℕ} (n : Fin d → ℤ) (u v : CVec d) :
    modeProjVec n (u + v) = modeProjVec n u + modeProjVec n v := by
  by_cases hn : n = 0
  · simp [modeProjVec, hn]
  · simp only [modeProjVec, hn, ↓reduceIte, cvecDot_add_left, add_div, add_smul]; abel

/-- Linearity of the mode-wise Leray projection $\Pi_n$ under subtraction. -/
theorem modeProjVec_sub {d : ℕ} (n : Fin d → ℤ) (u v : CVec d) :
    modeProjVec n (u - v) = modeProjVec n u - modeProjVec n v := by
  by_cases hn : n = 0
  · simp [modeProjVec, hn]
  · simp only [modeProjVec, hn, ↓reduceIte, cvecDot_sub_left, sub_div, sub_smul]; abel

/-- Complex homogeneity of the mode-wise Leray projection $\Pi_n$. -/
theorem modeProjVec_smul {d : ℕ} (n : Fin d → ℤ) (c : ℂ) (v : CVec d) :
    modeProjVec n (c • v) = c • modeProjVec n v := by
  by_cases hn : n = 0
  · simp [modeProjVec, hn]
  · simp only [modeProjVec, hn, ↓reduceIte, cvecDot_smul_left, mul_div_assoc, smul_sub, smul_smul]

/-- Coordinate expansion of $\Pi_n v$ against `modeProjMatrix n`. -/
theorem modeProjVec_apply {d : ℕ} (n : Fin d → ℤ) (v : CVec d) (i : Fin d) :
    modeProjVec n v i = ∑ j : Fin d, (modeProjMatrix n i j : ℂ) * v j := by
  by_cases hn : n = 0
  · simp [modeProjVec, modeProjMatrix, hn]
  · simp only [modeProjVec, modeProjMatrix, hn, ↓reduceIte, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul, freqCVec_apply, cvecDot_def, Complex.ofReal_sub, Complex.ofReal_div,
      Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_natCast, sub_mul,
      Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Ne.symm hji]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    · rw [Finset.sum_div, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring

@[simp] theorem cvecDot_modeProjVec_freq {d : ℕ} (n : Fin d → ℤ) (v : CVec d) :
    cvecDot (modeProjVec n v) (freqCVec n) = 0 := by
  by_cases hn : n = 0
  · simp [hn]
  · have hfs : (freqSq n : ℂ) ≠ 0 := by exact_mod_cast (freqSq_pos_iff.mpr hn).ne'
    simp only [modeProjVec, hn, ↓reduceIte, cvecDot_sub_left, cvecDot_smul_left,
      cvecDot_freqCVec_self]
    rw [div_mul_cancel₀ _ hfs, sub_self]

@[simp] theorem cvecConj_modeProjVec {d : ℕ} (n : Fin d → ℤ) (v : CVec d) :
    cvecConj (modeProjVec n v) = modeProjVec n (cvecConj v) := by
  by_cases hn : n = 0 <;> simp [modeProjVec, hn]

@[simp] theorem modeProjVec_idem {d : ℕ} (n : Fin d → ℤ) (v : CVec d) :
    modeProjVec n (modeProjVec n v) = modeProjVec n v := by
  by_cases hn : n = 0
  · simp [hn]
  · conv_lhs => rw [modeProjVec_def]
    simp [hn]

/-- Vanishing of the Leray projection along the frequency vector $\Pi_n n = 0$. -/
theorem modeProjVec_freqCVec_self {d : ℕ} (n : Fin d → ℤ) :
    modeProjVec n (freqCVec n) = 0 := by
  by_cases hn : n = 0
  · simp [hn]
  · simp [modeProjVec, hn]

/-- Self-adjointness $\langle \Pi_n u, v \rangle = \langle u, \Pi_n v \rangle$ on $\mathbb{C}^d$. -/
theorem inner_modeProjVec_left {d : ℕ} (n : Fin d → ℤ) (u v : CVec d) :
    ⟪modeProjVec n u, v⟫_ℂ = ⟪u, modeProjVec n v⟫_ℂ := by
  rw [inner_eq_cvecDot_conj, inner_eq_cvecDot_conj, cvecConj_modeProjVec]
  simp only [cvecDot_def, modeProjVec_apply]
  calc ∑ i : Fin d, (∑ j : Fin d, (modeProjMatrix n i j : ℂ) * cvecConj u j) * v i
      = ∑ i : Fin d, ∑ j : Fin d, (modeProjMatrix n i j : ℂ) * cvecConj u j * v i :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_mul ..
    _ = ∑ j : Fin d, ∑ i : Fin d, (modeProjMatrix n j i : ℂ) * cvecConj u j * v i := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
          rw [modeProjMatrix_symm n i j]
    _ = ∑ j : Fin d, cvecConj u j * ∑ i : Fin d, (modeProjMatrix n j i : ℂ) * v i :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Orthogonal-projection contraction $\|\Pi_n v\| \le \|v\|$ on $\mathbb{C}^d$. -/
theorem norm_modeProjVec_le {d : ℕ} (n : Fin d → ℤ) (v : CVec d) :
    ‖modeProjVec n v‖ ≤ ‖v‖ := by
  by_cases h0 : ‖modeProjVec n v‖ = 0
  · rw [h0]; exact norm_nonneg v
  · have hpos : 0 < ‖modeProjVec n v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have hsq : ‖modeProjVec n v‖ ^ 2 ≤ ‖modeProjVec n v‖ * ‖v‖ := by
      have h : (‖modeProjVec n v‖ ^ 2 : ℝ) = (⟪modeProjVec n v, v⟫_ℂ).re := by
        have h1 : ⟪modeProjVec n v, modeProjVec n v⟫_ℂ = ⟪modeProjVec n v, v⟫_ℂ := by
          rw [← inner_modeProjVec_left, modeProjVec_idem]
        have h2 := congrArg Complex.re h1
        rw [inner_self_eq_norm_sq_to_K] at h2
        norm_cast at h2
      rw [h]
      exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
    nlinarith

/-- Matrix idempotence $\sum_k (\Pi_n)_{ik} (\Pi_n)_{kj} = (\Pi_n)_{ij}$. -/
theorem modeProjMatrix_mul_self {d : ℕ} (n : Fin d → ℤ) (i j : Fin d) :
    ∑ k : Fin d, modeProjMatrix n i k * modeProjMatrix n k j = modeProjMatrix n i j := by
  have h : (∑ k : Fin d, (modeProjMatrix n i k : ℂ) * (modeProjMatrix n k j : ℂ)) =
      (modeProjMatrix n i j : ℂ) := by
    let e : CVec d := WithLp.toLp 2 (Pi.single j (1 : ℂ))
    have he1 : modeProjVec n (modeProjVec n e) i = modeProjVec n e i :=
      congrArg (fun u : CVec d ↦ u i) (modeProjVec_idem n e)
    have he_val (m : Fin d) : modeProjVec n e m = (modeProjMatrix n m j : ℂ) := by
      rw [modeProjVec_apply, Finset.sum_eq_single j]
      · simp [e]
      · intro k _ hkj; simp [e, hkj]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    rw [modeProjVec_apply] at he1
    simpa [he_val] using he1
  exact_mod_cast h

/-- Trace identity $\sum_i (\Pi_n)_{ii} = d - 1$ for $n \ne 0$. -/
theorem trace_modeProjMatrix {d : ℕ} {n : Fin d → ℤ} (hn : n ≠ 0) :
    ∑ i : Fin d, modeProjMatrix n i i = (d : ℝ) - 1 := by
  have hfs : (freqSq n : ℝ) ≠ 0 := by exact_mod_cast (freqSq_pos_iff.mpr hn).ne'
  simp only [modeProjMatrix, hn, ↓reduceIte, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.sum_div, ← sq,
    ← cast_freqSq_real, div_self hfs]

/-- Trace $\mathrm{tr}(\Pi_n \Pi_m) = d - 2 + \frac{(n \cdot m)^2}{|n|^2 |m|^2}$ for
$n, m \ne 0$ (and $0$ if $n = 0$ or $m = 0$). -/
def traceProjPair {d : ℕ} (n m : Fin d → ℤ) : ℝ :=
  if n = 0 ∨ m = 0 then 0
  else (d : ℝ) - 2 + (∑ i : Fin d, (n i : ℝ) * (m i : ℝ)) ^ 2 /
    ((freqSq n : ℝ) * (freqSq m : ℝ))

theorem traceProjPair_def {d : ℕ} (n m : Fin d → ℤ) :
    traceProjPair n m =
      if n = 0 ∨ m = 0 then 0
      else (d : ℝ) - 2 + (∑ i : Fin d, (n i : ℝ) * (m i : ℝ)) ^ 2 /
        ((freqSq n : ℝ) * (freqSq m : ℝ)) := by rfl

/-- Evaluation of $\sum_{i,j} (\Pi_n)_{ij} (\Pi_m)_{ji}$ as `traceProjPair n m`. -/
theorem sum_modeProjMatrix_mul {d : ℕ} (n m : Fin d → ℤ) :
    ∑ i : Fin d, ∑ j : Fin d, modeProjMatrix n i j * modeProjMatrix m j i =
      traceProjPair n m := by
  by_cases hn : n = 0
  · subst hn; simp [traceProjPair]
  by_cases hm : m = 0
  · subst hm; simp [traceProjPair]
  have hfsn : (freqSq n : ℝ) ≠ 0 := by exact_mod_cast (freqSq_pos_iff.mpr hn).ne'
  have hfsm : (freqSq m : ℝ) ≠ 0 := by exact_mod_cast (freqSq_pos_iff.mpr hm).ne'
  simp only [traceProjPair, hn, hm, or_self, ↓reduceIte, modeProjMatrix]
  have hexpand (i j : Fin d) :
      ((if i = j then (1 : ℝ) else 0) - (n i : ℝ) * (n j : ℝ) / (freqSq n : ℝ)) *
      ((if j = i then (1 : ℝ) else 0) - (m j : ℝ) * (m i : ℝ) / (freqSq m : ℝ)) =
      (if i = j then (1 : ℝ) else 0) -
      (if i = j then (m i : ℝ) ^ 2 / (freqSq m : ℝ) else 0) -
      (if i = j then (n i : ℝ) ^ 2 / (freqSq n : ℝ) else 0) +
      ((n i : ℝ) * (m i : ℝ)) * ((n j : ℝ) * (m j : ℝ)) /
        ((freqSq n : ℝ) * (freqSq m : ℝ)) := by
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]; ring
    · simp only [hij, Ne.symm hij, ↓reduceIte]; ring
  simp_rw [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : ∑ i : Fin d, ∑ j : Fin d, (if i = j then (1 : ℝ) else 0) = (d : ℝ) := by simp
  have h2 : ∑ i : Fin d, ∑ j : Fin d,
      (if i = j then (m i : ℝ) ^ 2 / (freqSq m : ℝ) else 0) = 1 := by
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.sum_div,
      ← cast_freqSq_real, div_self hfsm]
  have h3 : ∑ i : Fin d, ∑ j : Fin d,
      (if i = j then (n i : ℝ) ^ 2 / (freqSq n : ℝ) else 0) = 1 := by
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.sum_div,
      ← cast_freqSq_real, div_self hfsn]
  have h4 : ∑ i : Fin d, ∑ j : Fin d,
      ((n i : ℝ) * (m i : ℝ)) * ((n j : ℝ) * (m j : ℝ)) / ((freqSq n : ℝ) * (freqSq m : ℝ)) =
      (∑ i : Fin d, (n i : ℝ) * (m i : ℝ)) ^ 2 / ((freqSq n : ℝ) * (freqSq m : ℝ)) := by
    simp_rw [← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_mul, sq]
  rw [h1, h2, h3, h4]; ring

/-- Leray-projected Gaussian mode $g_n(\omega) = \Pi_n G_n(\omega)$. -/
def projGaussianMode {d : ℕ} {Ω : Type*} (G : (Fin d → ℤ) → Ω → CVec d)
    (n : Fin d → ℤ) (ω : Ω) : CVec d :=
  modeProjVec n (G n ω)

theorem projGaussianMode_def {d : ℕ} {Ω : Type*} (G : (Fin d → ℤ) → Ω → CVec d)
    (n : Fin d → ℤ) (ω : Ω) :
    projGaussianMode G n ω = modeProjVec n (G n ω) := by rfl

@[simp] theorem projGaussianMode_zero_freq {d : ℕ} {Ω : Type*} (G : (Fin d → ℤ) → Ω → CVec d)
    (ω : Ω) :
    projGaussianMode G 0 ω = 0 := by
  simp [projGaussianMode]

@[simp] theorem cvecDot_projGaussianMode_freq {d : ℕ} {Ω : Type*} (G : (Fin d → ℤ) → Ω → CVec d)
    (n : Fin d → ℤ) (ω : Ω) :
    cvecDot (projGaussianMode G n ω) (freqCVec n) = 0 :=
  cvecDot_modeProjVec_freq n (G n ω)

/-- Symmetrized quadratic Navier–Stokes mode interaction
$V_{n, n_1, n_2}(\omega) = \Pi_n [(g_{n_1} \cdot n) g_{n_2} + (g_{n_2} \cdot n) g_{n_1}]$. -/
def quadModePair {d : ℕ} {Ω : Type*} (G : (Fin d → ℤ) → Ω → CVec d)
    (n n₁ n₂ : Fin d → ℤ) (ω : Ω) : CVec d :=
  modeProjVec n
    (cvecDot (projGaussianMode G n₁ ω) (freqCVec n) • projGaussianMode G n₂ ω +
     cvecDot (projGaussianMode G n₂ ω) (freqCVec n) • projGaussianMode G n₁ ω)

theorem quadModePair_def {d : ℕ} {Ω : Type*} (G : (Fin d → ℤ) → Ω → CVec d)
    (n n₁ n₂ : Fin d → ℤ) (ω : Ω) :
    quadModePair G n n₁ n₂ ω =
      modeProjVec n
        (cvecDot (projGaussianMode G n₁ ω) (freqCVec n) • projGaussianMode G n₂ ω +
         cvecDot (projGaussianMode G n₂ ω) (freqCVec n) • projGaussianMode G n₁ ω) := by rfl

@[simp] theorem quadModePair_zero_mode {d : ℕ} {Ω : Type*} (G : (Fin d → ℤ) → Ω → CVec d)
    (n₁ n₂ : Fin d → ℤ) (ω : Ω) :
    quadModePair G 0 n₁ n₂ ω = 0 := by
  simp [quadModePair]

@[simp] theorem quadModePair_zero_left {d : ℕ} {Ω : Type*} (G : (Fin d → ℤ) → Ω → CVec d)
    (n n₂ : Fin d → ℤ) (ω : Ω) :
    quadModePair G n 0 n₂ ω = 0 := by
  simp [quadModePair]

@[simp] theorem quadModePair_zero_right {d : ℕ} {Ω : Type*} (G : (Fin d → ℤ) → Ω → CVec d)
    (n n₁ : Fin d → ℤ) (ω : Ω) :
    quadModePair G n n₁ 0 ω = 0 := by
  simp [quadModePair]

/-- Symmetry $V_{n, n_1, n_2} = V_{n, n_2, n_1}$ in the interacting frequencies. -/
theorem quadModePair_comm {d : ℕ} {Ω : Type*} (G : (Fin d → ℤ) → Ω → CVec d)
    (n n₁ n₂ : Fin d → ℤ) (ω : Ω) :
    quadModePair G n n₁ n₂ ω = quadModePair G n n₂ n₁ ω := by
  simp only [quadModePair, add_comm]

/-- Vanishing of the diagonal term $n_1 = n_2$ when $n_1 + n_2 = n$: since $n = 2 n_1$,
$g_{n_1} \cdot n = 2 (g_{n_1} \cdot n_1) = 0$. -/
theorem quadModePair_eq_zero_of_eq {d : ℕ} {Ω : Type*} (G : (Fin d → ℤ) → Ω → CVec d)
    {n n₁ : Fin d → ℤ} (hsum : n₁ + n₁ = n) (ω : Ω) :
    quadModePair G n n₁ n₁ ω = 0 := by
  have hdot : cvecDot (projGaussianMode G n₁ ω) (freqCVec n) = 0 := by
    rw [← hsum, freqCVec_add, cvecDot_add_right, cvecDot_projGaussianMode_freq, add_zero]
  simp [quadModePair, hdot]

private lemma mul_sum_mul_sum {ι : Type*} [Fintype ι] (f g : ι → ℂ) :
    (∑ i, f i) * (∑ j, g j) = ∑ i, ∑ j, f i * g j := by
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum ..

private lemma prod_four_sum {ι : Type*} [Fintype ι] (f₁ f₂ f₃ f₄ : ι → ℂ) :
    (∑ j₁, f₁ j₁) * (∑ j₂, f₂ j₂) * (∑ j₃, f₃ j₃) * (∑ j₄, f₄ j₄) =
      ∑ j₁, ∑ j₂, ∑ j₃, ∑ j₄, f₁ j₁ * f₂ j₂ * f₃ j₃ * f₄ j₄ := by
  have h12 : (∑ j₁, f₁ j₁) * (∑ j₂, f₂ j₂) = ∑ j₁, ∑ j₂, f₁ j₁ * f₂ j₂ :=
    mul_sum_mul_sum f₁ f₂
  have h123 : (∑ j₁, ∑ j₂, f₁ j₁ * f₂ j₂) * (∑ j₃, f₃ j₃) =
      ∑ j₁, ∑ j₂, ∑ j₃, f₁ j₁ * f₂ j₂ * f₃ j₃ := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j₂ _ ↦ Finset.mul_sum ..
  rw [h12, h123, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j₃ _ ↦ Finset.mul_sum ..

private def unsymQuadMode {d : ℕ} {Ω : Type*} (G : (Fin d → ℤ) → Ω → CVec d)
    (n a b : Fin d → ℤ) (ω : Ω) : CVec d :=
  modeProjVec n (cvecDot (projGaussianMode G a ω) (freqCVec n) • projGaussianMode G b ω)

private lemma quadModePair_eq_add_unsym {d : ℕ} {Ω : Type*} (G : (Fin d → ℤ) → Ω → CVec d)
    (n a b : Fin d → ℤ) (ω : Ω) :
    quadModePair G n a b ω = unsymQuadMode G n a b ω + unsymQuadMode G n b a ω := by
  simp only [quadModePair, unsymQuadMode, modeProjVec_add]

/-- Deterministic tensor coefficient expanding coordinate $i$ of `quadModePair G n n₁ n₂ ω` in
the unprojected Gaussian coordinate products $G_{n_1}(\omega)_j G_{n_2}(\omega)_k$. -/
def quadModeCoeff {d : ℕ} (n n₁ n₂ : Fin d → ℤ) (i j k : Fin d) : ℂ :=
  ∑ r : Fin d, (modeProjMatrix n i r : ℂ) *
    ((∑ p : Fin d, (modeProjMatrix n₁ p j : ℂ) * (n p : ℂ)) * (modeProjMatrix n₂ r k : ℂ) +
     (∑ p : Fin d, (modeProjMatrix n₂ p k : ℂ) * (n p : ℂ)) * (modeProjMatrix n₁ r j : ℂ))

theorem quadModeCoeff_def {d : ℕ} (n n₁ n₂ : Fin d → ℤ) (i j k : Fin d) :
    quadModeCoeff n n₁ n₂ i j k =
      ∑ r : Fin d, (modeProjMatrix n i r : ℂ) *
        ((∑ p : Fin d, (modeProjMatrix n₁ p j : ℂ) * (n p : ℂ)) * (modeProjMatrix n₂ r k : ℂ) +
         (∑ p : Fin d, (modeProjMatrix n₂ p k : ℂ) * (n p : ℂ)) *
           (modeProjMatrix n₁ r j : ℂ)) := by
  rfl

/-- Bilinear expansion of coordinate $i$ of `quadModePair G n n₁ n₂ ω` in the unprojected
Gaussian coordinates $G_{n_1}(\omega)_j$ and $G_{n_2}(\omega)_k$. -/
theorem quadModePair_apply_eq_sum {d : ℕ} {Ω : Type*}
    (G : (Fin d → ℤ) → Ω → CVec d) (n n₁ n₂ : Fin d → ℤ) (ω : Ω) (i : Fin d) :
    quadModePair G n n₁ n₂ ω i =
      ∑ j : Fin d, ∑ k : Fin d, quadModeCoeff n n₁ n₂ i j k * G n₁ ω j * G n₂ ω k := by
  simp only [quadModePair, modeProjVec_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    cvecDot_def, projGaussianMode, freqCVec_apply, quadModeCoeff]
  have hr (r : Fin d) :
      ((∑ p : Fin d, (∑ j : Fin d, (modeProjMatrix n₁ p j : ℂ) * G n₁ ω j) * (n p : ℂ)) *
        (∑ k : Fin d, (modeProjMatrix n₂ r k : ℂ) * G n₂ ω k) +
       (∑ p : Fin d, (∑ k : Fin d, (modeProjMatrix n₂ p k : ℂ) * G n₂ ω k) * (n p : ℂ)) *
        (∑ j : Fin d, (modeProjMatrix n₁ r j : ℂ) * G n₁ ω j)) =
      ∑ j : Fin d, ∑ k : Fin d,
        ((∑ p : Fin d, (modeProjMatrix n₁ p j : ℂ) * (n p : ℂ)) * (modeProjMatrix n₂ r k : ℂ) +
         (∑ p : Fin d, (modeProjMatrix n₂ p k : ℂ) * (n p : ℂ)) * (modeProjMatrix n₁ r j : ℂ)) *
        (G n₁ ω j * G n₂ ω k) := by
    have h1 : (∑ p : Fin d, (∑ j : Fin d, (modeProjMatrix n₁ p j : ℂ) * G n₁ ω j) * (n p : ℂ)) *
        (∑ k : Fin d, (modeProjMatrix n₂ r k : ℂ) * G n₂ ω k) =
        ∑ j : Fin d, ∑ k : Fin d,
          (∑ p : Fin d, (modeProjMatrix n₁ p j : ℂ) * (n p : ℂ)) *
            (modeProjMatrix n₂ r k : ℂ) * (G n₁ ω j * G n₂ ω k) := by
      have ha : ∑ p : Fin d, (∑ j : Fin d, (modeProjMatrix n₁ p j : ℂ) * G n₁ ω j) * (n p : ℂ) =
          ∑ j : Fin d, (∑ p : Fin d, (modeProjMatrix n₁ p j : ℂ) * (n p : ℂ)) * G n₁ ω j := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun p _ ↦ by ring
      rw [ha, mul_sum_mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    have h2 : (∑ p : Fin d, (∑ k : Fin d, (modeProjMatrix n₂ p k : ℂ) * G n₂ ω k) * (n p : ℂ)) *
        (∑ j : Fin d, (modeProjMatrix n₁ r j : ℂ) * G n₁ ω j) =
        ∑ j : Fin d, ∑ k : Fin d,
          (∑ p : Fin d, (modeProjMatrix n₂ p k : ℂ) * (n p : ℂ)) *
            (modeProjMatrix n₁ r j : ℂ) * (G n₁ ω j * G n₂ ω k) := by
      have hb : ∑ p : Fin d, (∑ k : Fin d, (modeProjMatrix n₂ p k : ℂ) * G n₂ ω k) * (n p : ℂ) =
          ∑ k : Fin d, (∑ p : Fin d, (modeProjMatrix n₂ p k : ℂ) * (n p : ℂ)) * G n₂ ω k := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun p _ ↦ by ring
      rw [hb, mul_sum_mul_sum, Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  simp_rw [hr, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun r _ ↦ by ring

section ProjectedModesAPI

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
  {G : (Fin d → ℤ) → Ω → CVec d}

/-- Pointwise Hermitian symmetry $\overline{g_n(\omega)} = g_{-n}(\omega)$. -/
theorem cvecConj_projGaussianMode (P : Measure Ω) [IsVecHermitianGaussianModes G P]
    (n : Fin d → ℤ) (ω : Ω) :
    cvecConj (projGaussianMode G n ω) = projGaussianMode G (-n) ω := by
  simp only [projGaussianMode, cvecConj_modeProjVec, modeProjVec_neg_freq]
  congr 1; ext i; rw [cvecConj_apply]; exact IsVecHermitianGaussianModes.conj_apply (G := G) P n ω i

variable {P : Measure Ω} [IsVecHermitianGaussianModes G P]

private lemma integrable_mul_G (a b : Fin d → ℤ) (i j : Fin d) :
    Integrable (fun ω ↦ G a ω i * G b ω j) P := by
  simpa [Fin.prod_univ_two] using IsVecHermitianGaussianModes.integrable_prod (G := G) (P := P)
    (Finset.univ : Finset (Fin 2)) ![a, b] ![i, j]

/-- Integrability of any product of four coordinates of vector Hermitian Gaussian modes. -/
theorem integrable_mul_four_G (a b c e : Fin d → ℤ) (i j k l : Fin d) :
    Integrable (fun ω ↦ G a ω i * G b ω j * G c ω k * G e ω l) P := by
  refine (IsVecHermitianGaussianModes.integrable_prod (G := G) (P := P)
    (Finset.univ : Finset (Fin 4)) ![a, b, c, e] ![i, j, k, l]).congr (ae_of_all _ fun ω ↦ ?_)
  simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

/-- Integrability of any product of eight coordinates of vector Hermitian Gaussian modes. -/
theorem integrable_mul_eight_G
    (a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ : Fin d → ℤ) (i₁ i₂ i₃ i₄ i₅ i₆ i₇ i₈ : Fin d) :
    Integrable (fun ω ↦
      (G a₁ ω i₁ * G a₂ ω i₂ * G a₃ ω i₃ * G a₄ ω i₄) *
      (G a₅ ω i₅ * G a₆ ω i₆ * G a₇ ω i₇ * G a₈ ω i₈)) P := by
  refine (IsVecHermitianGaussianModes.integrable_prod (G := G) (P := P)
    (Finset.univ : Finset (Fin 8)) ![a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈]
    ![i₁, i₂, i₃, i₄, i₅, i₆, i₇, i₈]).congr (ae_of_all _ fun ω ↦ ?_)
  simp only [Fin.prod_univ_eight, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Bilinear covariance
$\mathbb{E}[g_a(\omega)_i g_b(\omega)_j] = \delta_{a+b,0} (\Pi_a)_{ij}$. -/
theorem integral_projGaussianMode_mul (a b : Fin d → ℤ) (i j : Fin d) :
    ∫ ω, projGaussianMode G a ω i * projGaussianMode G b ω j ∂P =
      if a + b = 0 then (modeProjMatrix a i j : ℂ) else 0 := by
  have hfun : (fun ω ↦ projGaussianMode G a ω i * projGaussianMode G b ω j) =
      fun ω ↦ ∑ p : Fin d × Fin d,
        ((modeProjMatrix a i p.1 : ℂ) * (modeProjMatrix b j p.2 : ℂ)) *
          (G a ω p.1 * G b ω p.2) := by
    ext ω
    simp only [projGaussianMode, modeProjVec_apply, Fintype.sum_prod_type]
    rw [mul_sum_mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hfun, integral_finsetSum _ fun p _ ↦
    (integrable_mul_G (G := G) (P := P) a b p.1 p.2).const_mul _]
  simp only [Fintype.sum_prod_type, integral_const_mul,
    IsVecHermitianGaussianModes.integral_mul_eq (G := G) (P := P)]
  by_cases hab : a + b = 0
  · have hb : b = -a := eq_neg_of_add_eq_zero_right hab
    simp only [hab, and_true, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
    subst hb
    simp_rw [modeProjMatrix_neg, modeProjMatrix_symm a j, ← Complex.ofReal_mul,
      ← Complex.ofReal_sum, modeProjMatrix_mul_self]
  · simp [hab]

/-- Sesquilinear covariance
$\mathbb{E}[g_a(\omega)_i \overline{g_b(\omega)_j}] = \delta_{a,b} (\Pi_a)_{ij}$. -/
theorem integral_projGaussianMode_mul_conj (a b : Fin d → ℤ) (i j : Fin d) :
    ∫ ω, projGaussianMode G a ω i * starRingEnd ℂ (projGaussianMode G b ω j) ∂P =
      if a = b then (modeProjMatrix a i j : ℂ) else 0 := by
  have hfun : (fun ω ↦ projGaussianMode G a ω i * starRingEnd ℂ (projGaussianMode G b ω j)) =
      fun ω ↦ projGaussianMode G a ω i * projGaussianMode G (-b) ω j := by
    ext ω
    have hc := congrArg (fun u : CVec d ↦ u j) (cvecConj_projGaussianMode (G := G) P b ω)
    rw [cvecConj_apply] at hc; rw [hc]
  rw [hfun, integral_projGaussianMode_mul (G := G) (P := P)]
  simp only [add_neg_eq_zero]

/-- Second moment of a projected Gaussian mode:
$\mathbb{E}|g_n|^2 = \mathrm{tr}(\Pi_n) = d - 1$ for $n \ne 0$. -/
theorem integral_norm_sq_projGaussianMode {n : Fin d → ℤ} (hn : n ≠ 0) :
    ∫ ω, ‖projGaussianMode G n ω‖ ^ 2 ∂P = (d : ℝ) - 1 := by
  have hpt : (fun ω ↦ ((‖projGaussianMode G n ω‖ ^ 2 : ℝ) : ℂ)) =
      fun ω ↦ ∑ i : Fin d, projGaussianMode G n ω i *
        starRingEnd ℂ (projGaussianMode G n ω i) := by
    ext ω
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hint_i (i : Fin d) :
      Integrable (fun ω ↦ projGaussianMode G n ω i *
        starRingEnd ℂ (projGaussianMode G n ω i)) P := by
    have hfun : (fun ω ↦ projGaussianMode G n ω i * starRingEnd ℂ (projGaussianMode G n ω i)) =
        fun ω ↦ ∑ p : Fin d × Fin d,
          ((modeProjMatrix n i p.1 : ℂ) * (modeProjMatrix (-n) i p.2 : ℂ)) *
            (G n ω p.1 * G (-n) ω p.2) := by
      ext ω
      have hc := congrArg (fun u : CVec d ↦ u i) (cvecConj_projGaussianMode (G := G) P n ω)
      rw [cvecConj_apply] at hc
      rw [hc, projGaussianMode, projGaussianMode, modeProjVec_apply, modeProjVec_apply,
        Fintype.sum_prod_type, mul_sum_mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hfun]
    exact integrable_finsetSum _ fun p _ ↦
      (integrable_mul_G (G := G) (P := P) n (-n) p.1 p.2).const_mul _
  have hC : ((∫ ω, ‖projGaussianMode G n ω‖ ^ 2 ∂P : ℝ) : ℂ) = (((d : ℝ) - 1 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal, hpt, integral_finsetSum _ fun i _ ↦ hint_i i]
    simp only [integral_projGaussianMode_mul_conj (G := G) (P := P), ↓reduceIte,
      ← Complex.ofReal_sum, trace_modeProjMatrix hn]
  exact Complex.ofReal_injective hC

/-! ### 2. Quadratic Mode Interaction Pairings -/

/-- Four-point Wick–Isserlis contraction formula for coordinates of vector Hermitian Gaussian
modes. -/
theorem integral_mul_four_G_wick (a₁ a₂ a₃ a₄ : Fin d → ℤ) (i₁ i₂ i₃ i₄ : Fin d) :
    ∫ ω, G a₁ ω i₁ * G a₂ ω i₂ * G a₃ ω i₃ * G a₄ ω i₄ ∂P =
      (if i₁ = i₂ ∧ a₁ + a₂ = 0 then (1 : ℂ) else 0) *
        (if i₃ = i₄ ∧ a₃ + a₄ = 0 then 1 else 0) +
      (if i₁ = i₃ ∧ a₁ + a₃ = 0 then 1 else 0) *
        (if i₂ = i₄ ∧ a₂ + a₄ = 0 then 1 else 0) +
      (if i₁ = i₄ ∧ a₁ + a₄ = 0 then 1 else 0) *
        (if i₂ = i₃ ∧ a₂ + a₃ = 0 then 1 else 0) := by
  let freq : Fin 4 → (Fin d → ℤ) := ![a₁, a₂, a₃, a₄]
  let comp : Fin 4 → Fin d := ![i₁, i₂, i₃, i₄]
  let K : Fin 4 → Fin 4 → ℂ := fun u v ↦
    if comp u = comp v ∧ freq u + freq v = 0 then 1 else 0
  have hKsym : ∀ u v, K u v = K v u := fun u v ↦ by
    simp only [K, eq_comm (a := comp u), add_comm (freq u)]
  have hprod : (fun ω ↦ G a₁ ω i₁ * G a₂ ω i₂ * G a₃ ω i₃ * G a₄ ω i₄) =
      fun ω ↦ ∏ u : Fin 4, G (freq u) ω (comp u) := by
    ext ω
    simp only [Fin.prod_univ_four, freq, comp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
  rw [hprod, IsVecHermitianGaussianModes.integral_prod_eq_sum_isPairing (G := G) (P := P),
    Finpartition.sum_filter_isPairing_eq_sum_erase (Finset.mem_univ (0 : Fin 4))
      (ProbabilityTheory.pairBlockWeight K)]
  have herase0 : ((Finset.univ : Finset (Fin 4)).erase 0) = {1, 2, 3} := by decide
  have hpair_sum {x y : Fin 4} (hxy : x ≠ y) :
      (∑ Q ∈ Finset.univ.filter (fun Q : Finpartition ({x, y} : Finset (Fin 4)) ↦ Q.IsPairing),
        ∏ B ∈ Q.parts, ProbabilityTheory.pairBlockWeight K B) = K x y := by
    rw [Finpartition.sum_filter_isPairing_eq_sum_erase (Finset.mem_insert_self x {y})
      (ProbabilityTheory.pairBlockWeight K)]
    have he1 : ({x, y} : Finset (Fin 4)).erase x = {y} := by
      ext z; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨hzx, h⟩ ↦ h.resolve_left hzx, fun hzy ↦ ⟨hzy ▸ hxy.symm, Or.inr hzy⟩⟩
    have hemp : (Finset.univ.filter fun Q : Finpartition (∅ : Finset (Fin 4)) ↦ Q.IsPairing) =
        {Finpartition.empty (Finset (Fin 4))} := by
      ext Q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      obtain rfl : Q = Finpartition.empty (Finset (Fin 4)) := by
        ext B; simp [Finpartition.parts_eq_empty_iff.mpr rfl]
      simp [Finpartition.isPairing_iff]
    rw [he1, Finset.sum_singleton, Finset.erase_singleton, hemp, Finset.sum_singleton,
      ProbabilityTheory.pairBlockWeight_pair hxy (hKsym x y)]
    simp
  rw [herase0, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    show ({1, 2, 3} : Finset (Fin 4)).erase 1 = {2, 3} by decide,
    show ({1, 2, 3} : Finset (Fin 4)).erase 2 = {1, 3} by decide,
    show ({1, 2, 3} : Finset (Fin 4)).erase 3 = {1, 2} by decide,
    ProbabilityTheory.pairBlockWeight_pair (by decide : (0 : Fin 4) ≠ 1) (hKsym 0 1),
    ProbabilityTheory.pairBlockWeight_pair (by decide : (0 : Fin 4) ≠ 2) (hKsym 0 2),
    ProbabilityTheory.pairBlockWeight_pair (by decide : (0 : Fin 4) ≠ 3) (hKsym 0 3),
    hpair_sum (by decide : (2 : Fin 4) ≠ 3), hpair_sum (by decide : (1 : Fin 4) ≠ 3),
    hpair_sum (by decide : (1 : Fin 4) ≠ 2)]
  simp only [K, freq, comp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [← add_assoc]
  have hite {Q : Prop} [Decidable Q] (h : Decidable Q) :
      @ite ℂ Q _ 1 0 = @ite ℂ Q h 1 0 := ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_ <;>
    exact congrArg₂ (· * ·) (hite _) (hite _)

private lemma integral_mul_four_projGaussianMode (a₁ a₂ a₃ a₄ : Fin d → ℤ) (i₁ i₂ i₃ i₄ : Fin d) :
    ∫ ω, projGaussianMode G a₁ ω i₁ * projGaussianMode G a₂ ω i₂ *
        projGaussianMode G a₃ ω i₃ * projGaussianMode G a₄ ω i₄ ∂P =
      (if a₁ + a₂ = 0 then (modeProjMatrix a₁ i₁ i₂ : ℂ) else 0) *
        (if a₃ + a₄ = 0 then (modeProjMatrix a₃ i₃ i₄ : ℂ) else 0) +
      (if a₁ + a₃ = 0 then (modeProjMatrix a₁ i₁ i₃ : ℂ) else 0) *
        (if a₂ + a₄ = 0 then (modeProjMatrix a₂ i₂ i₄ : ℂ) else 0) +
      (if a₁ + a₄ = 0 then (modeProjMatrix a₁ i₁ i₄ : ℂ) else 0) *
        (if a₂ + a₃ = 0 then (modeProjMatrix a₂ i₂ i₃ : ℂ) else 0) := by
  let coeff (p : Fin d × Fin d × Fin d × Fin d) : ℂ :=
    (modeProjMatrix a₁ i₁ p.1 : ℂ) * (modeProjMatrix a₂ i₂ p.2.1 : ℂ) *
    (modeProjMatrix a₃ i₃ p.2.2.1 : ℂ) * (modeProjMatrix a₄ i₄ p.2.2.2 : ℂ)
  have hfun : (fun ω ↦ projGaussianMode G a₁ ω i₁ * projGaussianMode G a₂ ω i₂ *
        projGaussianMode G a₃ ω i₃ * projGaussianMode G a₄ ω i₄) =
      fun ω ↦ ∑ p : Fin d × Fin d × Fin d × Fin d, coeff p *
        (G a₁ ω p.1 * G a₂ ω p.2.1 * G a₃ ω p.2.2.1 * G a₄ ω p.2.2.2) := by
    ext ω
    simp only [projGaussianMode, modeProjVec_apply, Fintype.sum_prod_type, coeff]
    rw [prod_four_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hfun, integral_finsetSum _ fun p _ ↦
    (integrable_mul_four_G (G := G) (P := P) a₁ a₂ a₃ a₄ p.1 p.2.1 p.2.2.1 p.2.2.2).const_mul _]
  simp only [Fintype.sum_prod_type, integral_const_mul,
    integral_mul_four_G_wick (G := G) (P := P), mul_add, Finset.sum_add_distrib]
  have hpair (x y : Fin d → ℤ) (r s : Fin d) :
      ∑ k : Fin d, ∑ l : Fin d,
        (modeProjMatrix x r k : ℂ) * (modeProjMatrix y s l : ℂ) *
          (if k = l ∧ x + y = 0 then (1 : ℂ) else 0) =
      if x + y = 0 then (modeProjMatrix x r s : ℂ) else 0 := by
    by_cases hxy : x + y = 0
    · have hy : y = -x := eq_neg_of_add_eq_zero_right hxy
      simp only [hxy, and_true, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte]
      subst hy
      simp_rw [modeProjMatrix_neg, modeProjMatrix_symm x s, ← Complex.ofReal_mul,
        ← Complex.ofReal_sum, modeProjMatrix_mul_self]
    · simp [hxy]
  congr 1
  · congr 1
    · rw [← hpair a₁ a₂ i₁ i₂, ← hpair a₃ a₄ i₃ i₄, mul_sum_mul_sum]
      refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
      simp_rw [mul_sum_mul_sum]
      conv_rhs => rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j₂ _ ↦ Finset.sum_congr rfl fun j₃ _ ↦
        Finset.sum_congr rfl fun j₄ _ ↦ by simp only [coeff]; ring
    · rw [← hpair a₁ a₃ i₁ i₃, ← hpair a₂ a₄ i₂ i₄, mul_sum_mul_sum]
      refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
      rw [mul_sum_mul_sum]
      exact Finset.sum_congr rfl fun j₃ _ ↦ Finset.sum_congr rfl fun j₄ _ ↦ by
        simp only [coeff]; ring
  · rw [← hpair a₁ a₄ i₁ i₄, ← hpair a₂ a₃ i₂ i₃, mul_sum_mul_sum]
    refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
    rw [mul_sum_mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j₃ _ ↦ Finset.sum_congr rfl fun j₄ _ ↦ by
      simp only [coeff]; ring

private lemma integrable_mul_four_projGaussianMode (a b c e : Fin d → ℤ) (p q r s : Fin d) :
    Integrable (fun ω ↦ projGaussianMode G a ω p * projGaussianMode G b ω q *
      projGaussianMode G c ω r * projGaussianMode G e ω s) P := by
  have hfun : (fun ω ↦ projGaussianMode G a ω p * projGaussianMode G b ω q *
        projGaussianMode G c ω r * projGaussianMode G e ω s) =
      fun ω ↦ ∑ t : Fin d × Fin d × Fin d × Fin d,
        ((modeProjMatrix a p t.1 : ℂ) * (modeProjMatrix b q t.2.1 : ℂ) *
         (modeProjMatrix c r t.2.2.1 : ℂ) * (modeProjMatrix e s t.2.2.2 : ℂ)) *
        (G a ω t.1 * G b ω t.2.1 * G c ω t.2.2.1 * G e ω t.2.2.2) := by
    ext ω
    simp only [projGaussianMode, modeProjVec_apply, Fintype.sum_prod_type]
    rw [prod_four_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hfun]
  exact integrable_finsetSum _ fun t _ ↦
    (integrable_mul_four_G (G := G) (P := P) a b c e t.1 t.2.1 t.2.2.1 t.2.2.2).const_mul _

include P in
private lemma unsymQuadMode_inner_eq_sum (n a b c e : Fin d → ℤ) (ω : Ω) :
    ⟪unsymQuadMode G n c e ω, unsymQuadMode G n a b ω⟫_ℂ =
      ∑ t : Fin d × Fin d × Fin d × Fin d,
        (((n t.1 : ℂ) * (n t.2.2.1 : ℂ)) * (modeProjMatrix n t.2.1 t.2.2.2 : ℂ)) *
          (projGaussianMode G a ω t.1 * projGaussianMode G b ω t.2.1 *
           projGaussianMode G (-c) ω t.2.2.1 * projGaussianMode G (-e) ω t.2.2.2) := by
  simp only [unsymQuadMode, modeProjVec_smul, inner_smul_left, inner_smul_right,
    inner_modeProjVec_left, modeProjVec_idem, conj_cvecDot, cvecConj_freqCVec]
  simp only [inner_eq_cvecDot_conj, cvecConj_projGaussianMode P, cvecDot_def, freqCVec_apply,
    modeProjVec_apply, Fintype.sum_prod_type]
  calc (∑ p : Fin d, projGaussianMode G a ω p * (n p : ℂ)) *
        ((∑ r : Fin d, projGaussianMode G (-c) ω r * (n r : ℂ)) *
         ∑ s : Fin d, projGaussianMode G (-e) ω s *
           ∑ q : Fin d, (modeProjMatrix n s q : ℂ) * projGaussianMode G b ω q)
      = ∑ p : Fin d, ∑ r : Fin d, ∑ s : Fin d, ∑ q : Fin d,
          (((n p : ℂ) * (n r : ℂ)) * (modeProjMatrix n q s : ℂ)) *
            (projGaussianMode G a ω p * projGaussianMode G b ω q *
             projGaussianMode G (-c) ω r * projGaussianMode G (-e) ω s) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [← mul_assoc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun q _ ↦ by rw [modeProjMatrix_symm n s q]; ring
    _ = ∑ p : Fin d, ∑ q : Fin d, ∑ r : Fin d, ∑ s : Fin d,
          (((n p : ℂ) * (n r : ℂ)) * (modeProjMatrix n q s : ℂ)) *
            (projGaussianMode G a ω p * projGaussianMode G b ω q *
             projGaussianMode G (-c) ω r * projGaussianMode G (-e) ω s) := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        conv_lhs => arg 2; ext r; rw [Finset.sum_comm]
        exact Finset.sum_comm

private lemma integrable_unsymQuadMode_inner (n a b c e : Fin d → ℤ) :
    Integrable (fun ω ↦ ⟪unsymQuadMode G n c e ω, unsymQuadMode G n a b ω⟫_ℂ) P := by
  rw [show (fun ω ↦ ⟪unsymQuadMode G n c e ω, unsymQuadMode G n a b ω⟫_ℂ) = _ from
    funext (unsymQuadMode_inner_eq_sum (G := G) (P := P) n a b c e)]
  exact integrable_finsetSum _ fun t _ ↦
    (integrable_mul_four_projGaussianMode (G := G) (P := P) a b (-c) (-e)
      t.1 t.2.1 t.2.2.1 t.2.2.2).const_mul _

private lemma integral_unsymQuadMode_inner {n a b c e : Fin d → ℤ}
    (hn : n ≠ 0) (hab : a + b = n) :
    ∫ ω, ⟪unsymQuadMode G n c e ω, unsymQuadMode G n a b ω⟫_ℂ ∂P =
      (if a = c ∧ b = e then (‖modeProjVec a (freqCVec n)‖ ^ 2 : ℂ) * (traceProjPair n b : ℂ)
       else 0) +
      (if a = e ∧ b = c then
        ⟪modeProjVec n (modeProjVec a (freqCVec n)),
          modeProjVec n (modeProjVec b (freqCVec n))⟫_ℂ else 0) := by
  rw [show (fun ω ↦ ⟪unsymQuadMode G n c e ω, unsymQuadMode G n a b ω⟫_ℂ) = _ from
    funext (unsymQuadMode_inner_eq_sum (G := G) (P := P) n a b c e),
    integral_finsetSum _ fun t _ ↦
      (integrable_mul_four_projGaussianMode (G := G) (P := P) a b (-c) (-e)
        t.1 t.2.1 t.2.2.1 t.2.2.2).const_mul _]
  have hab_ne : a + b ≠ 0 := hab.symm ▸ hn
  simp only [Fintype.sum_prod_type, integral_const_mul,
    integral_mul_four_projGaussianMode (G := G) (P := P), hab_ne, ↓reduceIte, zero_mul, zero_add,
    add_neg_eq_zero, mul_add, Finset.sum_add_distrib]
  congr 1
  · by_cases h1 : a = c ∧ b = e
    · rcases h1 with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte]
      have hnorm : ∑ p : Fin d, ∑ r : Fin d, (n p : ℂ) * (n r : ℂ) * (modeProjMatrix a p r : ℂ) =
          (‖modeProjVec a (freqCVec n)‖ ^ 2 : ℂ) := by
        have hdot : ⟪modeProjVec a (freqCVec n), modeProjVec a (freqCVec n)⟫_ℂ =
            (‖modeProjVec a (freqCVec n)‖ ^ 2 : ℂ) := by
          rw [inner_self_eq_norm_sq_to_K]; norm_cast
        rw [← hdot, inner_modeProjVec_left, modeProjVec_idem, inner_eq_cvecDot_conj,
          cvecConj_freqCVec, cvecDot_def]
        simp_rw [modeProjVec_apply, freqCVec_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      have htr : ∑ q : Fin d, ∑ s : Fin d,
          (modeProjMatrix n q s : ℂ) * (modeProjMatrix b q s : ℂ) = (traceProjPair n b : ℂ) := by
        rw [← sum_modeProjMatrix_mul n b, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [Complex.ofReal_sum]
        exact Finset.sum_congr rfl fun s _ ↦ by rw [modeProjMatrix_symm b q s, Complex.ofReal_mul]
      rw [← hnorm, ← htr, mul_sum_mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp_rw [mul_sum_mul_sum]
      exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun r _ ↦
        Finset.sum_congr rfl fun s _ ↦ by ring
    · simp only [h1, ↓reduceIte]
      refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ ?_
      by_cases hac : a = c
      · have hbe : b ≠ e := fun h ↦ h1 ⟨hac, h⟩; simp [hac, hbe]
      · simp [hac]
  · by_cases h2 : a = e ∧ b = c
    · rcases h2 with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte]
      rw [inner_modeProjVec_left, modeProjVec_idem, inner_eq_cvecDot_conj, cvecConj_modeProjVec,
        cvecConj_freqCVec, cvecDot_def]
      simp_rw [modeProjVec_apply, freqCVec_apply]
      have hrhs : ∑ s : Fin d, (∑ p : Fin d, (modeProjMatrix a s p : ℂ) * (n p : ℂ)) *
            (∑ q : Fin d, (modeProjMatrix n s q : ℂ) *
              (∑ r : Fin d, (modeProjMatrix b q r : ℂ) * (n r : ℂ))) =
          ∑ p : Fin d, ∑ q : Fin d, ∑ r : Fin d, ∑ s : Fin d,
            (n p : ℂ) * (n r : ℂ) * (modeProjMatrix n q s : ℂ) *
              ((modeProjMatrix a p s : ℂ) * (modeProjMatrix b q r : ℂ)) := by
        have hstep (s : Fin d) :
            (∑ p : Fin d, (modeProjMatrix a s p : ℂ) * (n p : ℂ)) *
              (∑ q : Fin d, (modeProjMatrix n s q : ℂ) *
                (∑ r : Fin d, (modeProjMatrix b q r : ℂ) * (n r : ℂ))) =
            ∑ p : Fin d, ∑ q : Fin d, ∑ r : Fin d,
              (n p : ℂ) * (n r : ℂ) * (modeProjMatrix n q s : ℂ) *
                ((modeProjMatrix a p s : ℂ) * (modeProjMatrix b q r : ℂ)) := by
          rw [mul_sum_mul_sum]
          refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun r _ ↦ by
            rw [modeProjMatrix_symm a s p, modeProjMatrix_symm n s q]; ring
        simp_rw [hstep]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_comm
      exact hrhs.symm
    · simp only [h2, ↓reduceIte]
      refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ ?_
      by_cases hae : a = e
      · have hbc : b ≠ c := fun h ↦ h2 ⟨hae, h⟩; simp [hae, hbc]
      · simp [hae]

/-- Integrability of the inner product of two quadratic mode interactions. -/
theorem integrable_quadModePair_inner (n n₁ n₂ n₃ n₄ : Fin d → ℤ) :
    Integrable (fun ω ↦ ⟪quadModePair G n n₁ n₂ ω, quadModePair G n n₃ n₄ ω⟫_ℂ) P := by
  have hfun : (fun ω ↦ ⟪quadModePair G n n₁ n₂ ω, quadModePair G n n₃ n₄ ω⟫_ℂ) =
      (fun ω ↦ (⟪unsymQuadMode G n n₁ n₂ ω, unsymQuadMode G n n₃ n₄ ω⟫_ℂ +
        ⟪unsymQuadMode G n n₁ n₂ ω, unsymQuadMode G n n₄ n₃ ω⟫_ℂ) +
       (⟪unsymQuadMode G n n₂ n₁ ω, unsymQuadMode G n n₃ n₄ ω⟫_ℂ +
        ⟪unsymQuadMode G n n₂ n₁ ω, unsymQuadMode G n n₄ n₃ ω⟫_ℂ)) := by
    ext ω; rw [quadModePair_eq_add_unsym, quadModePair_eq_add_unsym, inner_add_left,
      inner_add_right, inner_add_right]
  rw [hfun]
  exact ((integrable_unsymQuadMode_inner (G := G) (P := P) n n₃ n₄ n₁ n₂).add
    (integrable_unsymQuadMode_inner (G := G) (P := P) n n₄ n₃ n₁ n₂)).add
    ((integrable_unsymQuadMode_inner (G := G) (P := P) n n₃ n₄ n₂ n₁).add
    (integrable_unsymQuadMode_inner (G := G) (P := P) n n₄ n₃ n₂ n₁))

/-- Orthogonality across distinct unordered frequency pairs: for $n \ne 0$ and $n_1 + n_2 = n$,
if $\{n_1, n_2\} \ne \{n_3, n_4\}$, then
$\mathbb{E}[\langle V_{n, n_1, n_2}, V_{n, n_3, n_4} \rangle] = 0$. -/
theorem integral_quadModePair_inner_eq_zero_of_ne_pair {n n₁ n₂ n₃ n₄ : Fin d → ℤ}
    (hn : n ≠ 0) (h12 : n₁ + n₂ = n)
    (hne : ¬ ((n₁ = n₃ ∧ n₂ = n₄) ∨ (n₁ = n₄ ∧ n₂ = n₃))) :
    ∫ ω, ⟪quadModePair G n n₁ n₂ ω, quadModePair G n n₃ n₄ ω⟫_ℂ ∂P = 0 := by
  have h12' : n₂ + n₁ = n := add_comm n₁ n₂ ▸ h12
  have hconj : (fun ω ↦ ⟪quadModePair G n n₁ n₂ ω, quadModePair G n n₃ n₄ ω⟫_ℂ) =
      fun ω ↦ starRingEnd ℂ ⟪quadModePair G n n₃ n₄ ω, quadModePair G n n₁ n₂ ω⟫_ℂ :=
    funext fun _ ↦ (inner_conj_symm ..).symm
  rw [hconj, integral_conj]
  suffices h0 : ∫ ω, ⟪quadModePair G n n₃ n₄ ω, quadModePair G n n₁ n₂ ω⟫_ℂ ∂P = 0 by
    simp [h0]
  have hi1 := integrable_unsymQuadMode_inner (G := G) (P := P) n n₁ n₂ n₃ n₄
  have hi2 := integrable_unsymQuadMode_inner (G := G) (P := P) n n₂ n₁ n₃ n₄
  have hi3 := integrable_unsymQuadMode_inner (G := G) (P := P) n n₁ n₂ n₄ n₃
  have hi4 := integrable_unsymQuadMode_inner (G := G) (P := P) n n₂ n₁ n₄ n₃
  have hi12 : Integrable (fun ω ↦ ⟪unsymQuadMode G n n₃ n₄ ω, unsymQuadMode G n n₁ n₂ ω⟫_ℂ +
      ⟪unsymQuadMode G n n₃ n₄ ω, unsymQuadMode G n n₂ n₁ ω⟫_ℂ) P := hi1.add hi2
  have hi34 : Integrable (fun ω ↦ ⟪unsymQuadMode G n n₄ n₃ ω, unsymQuadMode G n n₁ n₂ ω⟫_ℂ +
      ⟪unsymQuadMode G n n₄ n₃ ω, unsymQuadMode G n n₂ n₁ ω⟫_ℂ) P := hi3.add hi4
  have hsplit : ∫ ω, ⟪quadModePair G n n₃ n₄ ω, quadModePair G n n₁ n₂ ω⟫_ℂ ∂P =
      ((∫ ω, ⟪unsymQuadMode G n n₃ n₄ ω, unsymQuadMode G n n₁ n₂ ω⟫_ℂ ∂P) +
       (∫ ω, ⟪unsymQuadMode G n n₃ n₄ ω, unsymQuadMode G n n₂ n₁ ω⟫_ℂ ∂P)) +
      ((∫ ω, ⟪unsymQuadMode G n n₄ n₃ ω, unsymQuadMode G n n₁ n₂ ω⟫_ℂ ∂P) +
       (∫ ω, ⟪unsymQuadMode G n n₄ n₃ ω, unsymQuadMode G n n₂ n₁ ω⟫_ℂ ∂P)) := by
    simp_rw [quadModePair_eq_add_unsym, inner_add_left, inner_add_right]
    rw [integral_add hi12 hi34, integral_add hi1 hi2, integral_add hi3 hi4]
  rw [hsplit, integral_unsymQuadMode_inner (G := G) (P := P) hn h12,
    integral_unsymQuadMode_inner (G := G) (P := P) hn h12',
    integral_unsymQuadMode_inner (G := G) (P := P) hn h12,
    integral_unsymQuadMode_inner (G := G) (P := P) hn h12']
  have hne1 : ¬ (n₁ = n₃ ∧ n₂ = n₄) := fun h ↦ hne (Or.inl h)
  have hne2 : ¬ (n₁ = n₄ ∧ n₂ = n₃) := fun h ↦ hne (Or.inr h)
  have hne3 : ¬ (n₂ = n₃ ∧ n₁ = n₄) := fun ⟨a, b⟩ ↦ hne (Or.inr ⟨b, a⟩)
  have hne4 : ¬ (n₂ = n₄ ∧ n₁ = n₃) := fun ⟨a, b⟩ ↦ hne (Or.inl ⟨b, a⟩)
  simp [hne1, hne2, hne3, hne4]

/-- Exact second-moment pairing formula for quadratic mode interactions: for $n \ne 0$,
$n_1 + n_2 = n$, and $n_1 \ne n_2$,
$$
  \mathbb{E} \bigl| \Pi_n [(g_{n_1} \cdot n) g_{n_2} + (g_{n_2} \cdot n) g_{n_1}] \bigr|^2
  = |\Pi_{n_1} n|^2 \mathrm{tr}(\Pi_n \Pi_{n_2})
  + |\Pi_{n_2} n|^2 \mathrm{tr}(\Pi_n \Pi_{n_1})
  + 2 \mathrm{Re}\langle \Pi_n \Pi_{n_1} n, \Pi_n \Pi_{n_2} n \rangle.
$$
-/
theorem integral_norm_sq_quadModePair {n n₁ n₂ : Fin d → ℤ}
    (hn : n ≠ 0) (hsum : n₁ + n₂ = n) (hne : n₁ ≠ n₂) :
    ∫ ω, ‖quadModePair G n n₁ n₂ ω‖ ^ 2 ∂P =
      ‖modeProjVec n₁ (freqCVec n)‖ ^ 2 * traceProjPair n n₂ +
      ‖modeProjVec n₂ (freqCVec n)‖ ^ 2 * traceProjPair n n₁ +
      2 * (⟪modeProjVec n (modeProjVec n₁ (freqCVec n)),
        modeProjVec n (modeProjVec n₂ (freqCVec n))⟫_ℂ).re := by
  have hC : ((∫ ω, ‖quadModePair G n n₁ n₂ ω‖ ^ 2 ∂P : ℝ) : ℂ) =
      ∫ ω, ⟪quadModePair G n n₁ n₂ ω, quadModePair G n n₁ n₂ ω⟫_ℂ ∂P := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only; rw [inner_self_eq_norm_sq_to_K]; norm_cast
  have hsum' : n₂ + n₁ = n := add_comm n₁ n₂ ▸ hsum
  have hi1 := integrable_unsymQuadMode_inner (G := G) (P := P) n n₁ n₂ n₁ n₂
  have hi2 := integrable_unsymQuadMode_inner (G := G) (P := P) n n₂ n₁ n₁ n₂
  have hi3 := integrable_unsymQuadMode_inner (G := G) (P := P) n n₁ n₂ n₂ n₁
  have hi4 := integrable_unsymQuadMode_inner (G := G) (P := P) n n₂ n₁ n₂ n₁
  have hi12 : Integrable (fun ω ↦ ⟪unsymQuadMode G n n₁ n₂ ω, unsymQuadMode G n n₁ n₂ ω⟫_ℂ +
      ⟪unsymQuadMode G n n₁ n₂ ω, unsymQuadMode G n n₂ n₁ ω⟫_ℂ) P := hi1.add hi2
  have hi34 : Integrable (fun ω ↦ ⟪unsymQuadMode G n n₂ n₁ ω, unsymQuadMode G n n₁ n₂ ω⟫_ℂ +
      ⟪unsymQuadMode G n n₂ n₁ ω, unsymQuadMode G n n₂ n₁ ω⟫_ℂ) P := hi3.add hi4
  have hsplit : ∫ ω, ⟪quadModePair G n n₁ n₂ ω, quadModePair G n n₁ n₂ ω⟫_ℂ ∂P =
      ((∫ ω, ⟪unsymQuadMode G n n₁ n₂ ω, unsymQuadMode G n n₁ n₂ ω⟫_ℂ ∂P) +
       (∫ ω, ⟪unsymQuadMode G n n₁ n₂ ω, unsymQuadMode G n n₂ n₁ ω⟫_ℂ ∂P)) +
      ((∫ ω, ⟪unsymQuadMode G n n₂ n₁ ω, unsymQuadMode G n n₁ n₂ ω⟫_ℂ ∂P) +
       (∫ ω, ⟪unsymQuadMode G n n₂ n₁ ω, unsymQuadMode G n n₂ n₁ ω⟫_ℂ ∂P)) := by
    simp_rw [quadModePair_eq_add_unsym, inner_add_left, inner_add_right]
    rw [integral_add hi12 hi34, integral_add hi1 hi2, integral_add hi3 hi4]
  rw [integral_unsymQuadMode_inner (G := G) (P := P) hn hsum,
    integral_unsymQuadMode_inner (G := G) (P := P) hn hsum',
    integral_unsymQuadMode_inner (G := G) (P := P) hn hsum,
    integral_unsymQuadMode_inner (G := G) (P := P) hn hsum'] at hsplit
  simp only [hne, hne.symm, and_self, ↓reduceIte, add_zero, zero_add] at hsplit
  have hre := congrArg Complex.re (hC.trans hsplit)
  have hconj : (⟪modeProjVec n (modeProjVec n₂ (freqCVec n)),
      modeProjVec n (modeProjVec n₁ (freqCVec n))⟫_ℂ).re =
      (⟪modeProjVec n (modeProjVec n₁ (freqCVec n)),
        modeProjVec n (modeProjVec n₂ (freqCVec n))⟫_ℂ).re := by
    rw [← inner_conj_symm, Complex.conj_re]
  rw [Complex.ofReal_re] at hre
  rw [hre]
  simp only [← Complex.ofReal_pow, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, hconj]
  ring

end ProjectedModesAPI

/-! ### 3. Two-Dimensional Cancellation Identities -/

/-- Two-dimensional cross determinant $\det_2(n, m) = n^\perp \cdot m = -n_1 m_0 + n_0 m_1$ for
$n \in \mathbb{Z}^2$ and $m \in \mathbb{R}^2$. -/
def det2 (n : Fin 2 → ℤ) (m : Vec 2) : ℝ := -(n 1 : ℝ) * m 0 + (n 0 : ℝ) * m 1

theorem det2_def (n : Fin 2 → ℤ) (m : Vec 2) :
    det2 n m = -(n 1 : ℝ) * m 0 + (n 0 : ℝ) * m 1 := by rfl

/-- Two-dimensional Euclidean dot product $n \cdot m = n_0 m_0 + n_1 m_1$. -/
def dot2 (n : Fin 2 → ℤ) (m : Vec 2) : ℝ := (n 0 : ℝ) * m 0 + (n 1 : ℝ) * m 1

theorem dot2_def (n : Fin 2 → ℤ) (m : Vec 2) :
    dot2 n m = (n 0 : ℝ) * m 0 + (n 1 : ℝ) * m 1 := by rfl

/-- Two-dimensional orthogonal rotation $n^\perp = (-n_1, n_0) \in \mathbb{C}^2$. -/
def perpCVec2 (n : Fin 2 → ℤ) : CVec 2 := WithLp.toLp 2 ![-(n 1 : ℂ), (n 0 : ℂ)]

theorem perpCVec2_def (n : Fin 2 → ℤ) :
    perpCVec2 n = WithLp.toLp 2 ![-(n 1 : ℂ), (n 0 : ℂ)] := by rfl

@[simp] theorem perpCVec2_zero_coord (n : Fin 2 → ℤ) : perpCVec2 n 0 = -(n 1 : ℂ) := by rfl
@[simp] theorem perpCVec2_one_coord (n : Fin 2 → ℤ) : perpCVec2 n 1 = (n 0 : ℂ) := by rfl

/-- Scalar 2D projected mode $\gamma_n(\omega) = (g_n(\omega) \cdot n^\perp) / |n|$
(and $0$ when $n = 0$). -/
def twoDScalarMode {Ω : Type*} (G : (Fin 2 → ℤ) → Ω → CVec 2) (n : Fin 2 → ℤ) (ω : Ω) : ℂ :=
  if n = 0 then 0
  else cvecDot (projGaussianMode G n ω) (perpCVec2 n) / (Real.sqrt (freqSq n : ℝ) : ℂ)

theorem twoDScalarMode_def {Ω : Type*} (G : (Fin 2 → ℤ) → Ω → CVec 2) (n : Fin 2 → ℤ) (ω : Ω) :
    twoDScalarMode G n ω =
      if n = 0 then 0
      else cvecDot (projGaussianMode G n ω) (perpCVec2 n) / (Real.sqrt (freqSq n : ℝ) : ℂ) := by
  rfl

private lemma projGaussianMode_twoD_eq {Ω : Type*} (G : (Fin 2 → ℤ) → Ω → CVec 2)
    {k : Fin 2 → ℤ} (hk : k ≠ 0) (ω : Ω) :
    projGaussianMode G k ω =
      (twoDScalarMode G k ω / (Real.sqrt (freqSq k : ℝ) : ℂ)) • perpCVec2 k := by
  have hk_pos : (0 : ℝ) < (freqSq k : ℝ) := by exact_mod_cast freqSq_pos_iff.mpr hk
  have hsr : (Real.sqrt (freqSq k : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hk_pos).ne'
  have hsq :
      (Real.sqrt (freqSq k : ℝ) : ℂ) * (Real.sqrt (freqSq k : ℝ) : ℂ) = (freqSq k : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hk_pos.le, Complex.ofReal_natCast]
  have hdot0 :
      projGaussianMode G k ω 0 * (k 0 : ℂ) + projGaussianMode G k ω 1 * (k 1 : ℂ) = 0 := by
    simpa [cvecDot_def, Fin.sum_univ_two, freqCVec_apply] using
      cvecDot_projGaussianMode_freq G k ω
  have hk_sq : (freqSq k : ℂ) = (k 0 : ℂ) ^ 2 + (k 1 : ℂ) ^ 2 := by
    simp [cast_freqSq_complex, Fin.sum_univ_two]
  ext i
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
  · simp only [twoDScalarMode, hk, ↓reduceIte, PiLp.smul_apply, smul_eq_mul, cvecDot_def,
      Fin.sum_univ_two, perpCVec2_zero_coord, perpCVec2_one_coord]
    field_simp [hsr]
    rw [show (Real.sqrt (freqSq k : ℝ) : ℂ) ^ 2 = (freqSq k : ℂ) by rw [sq, hsq], hk_sq]
    linear_combination (k 0 : ℂ) * hdot0
  · simp only [twoDScalarMode, hk, ↓reduceIte, PiLp.smul_apply, smul_eq_mul, cvecDot_def,
      Fin.sum_univ_two, perpCVec2_zero_coord, perpCVec2_one_coord]
    field_simp [hsr]
    rw [show (Real.sqrt (freqSq k : ℝ) : ℂ) ^ 2 = (freqSq k : ℂ) by rw [sq, hsq], hk_sq]
    linear_combination (k 1 : ℂ) * hdot0

/-- Pointwise 2D quadratic cancellation identity: for $d = 2$, $n \ne 0$, $n_1, n_2 \ne 0$, and
$n_1 + n_2 = n$, with $m = \frac{1}{2}(n_2 - n_1) \in \mathbb{R}^2$,
$$
  \Pi_n \bigl[ (g_{n_1} \cdot n) g_{n_2} + (g_{n_2} \cdot n) g_{n_1} \bigr]
  = \frac{2 \gamma_{n_1} \gamma_{n_2}}{|n_1|\,|n_2|}
    \frac{(n^\perp \cdot m)(n \cdot m)}{|n|^2} n^\perp.
$$
-/
theorem quadModePair_twoD {Ω : Type*} (G : (Fin 2 → ℤ) → Ω → CVec 2)
    {n n₁ n₂ : Fin 2 → ℤ} (hn : n ≠ 0) (hn₁ : n₁ ≠ 0) (hn₂ : n₂ ≠ 0) (hsum : n₁ + n₂ = n)
    (ω : Ω) :
    let m : Vec 2 := WithLp.toLp 2 fun i ↦ ((n₂ i : ℝ) - (n₁ i : ℝ)) / 2
    quadModePair G n n₁ n₂ ω =
      ((2 : ℂ) * twoDScalarMode G n₁ ω * twoDScalarMode G n₂ ω /
        ((Real.sqrt (freqSq n₁ : ℝ) : ℂ) * (Real.sqrt (freqSq n₂ : ℝ) : ℂ)) *
        ((det2 n m : ℂ) * (dot2 n m : ℂ) / (freqSq n : ℂ))) • perpCVec2 n := by
  intro m
  have hfs_pos : (0 : ℝ) < (freqSq n : ℝ) := by exact_mod_cast freqSq_pos_iff.mpr hn
  have hfs1_pos : (0 : ℝ) < (freqSq n₁ : ℝ) := by exact_mod_cast freqSq_pos_iff.mpr hn₁
  have hfs2_pos : (0 : ℝ) < (freqSq n₂ : ℝ) := by exact_mod_cast freqSq_pos_iff.mpr hn₂
  have hfs : (freqSq n : ℂ) ≠ 0 := by exact_mod_cast hfs_pos.ne'
  have hsr1 : (Real.sqrt (freqSq n₁ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hfs1_pos).ne'
  have hsr2 : (Real.sqrt (freqSq n₂ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hfs2_pos).ne'
  have hn0 : (n 0 : ℂ) = (n₁ 0 : ℂ) + (n₂ 0 : ℂ) := by
    have := congrFun hsum 0; exact_mod_cast this.symm
  have hn1 : (n 1 : ℂ) = (n₁ 1 : ℂ) + (n₂ 1 : ℂ) := by
    have := congrFun hsum 1; exact_mod_cast this.symm
  have hfs_eq : (freqSq n : ℂ) = (n 0 : ℂ) ^ 2 + (n 1 : ℂ) ^ 2 := by
    simp [cast_freqSq_complex, Fin.sum_univ_two]
  have hdet : (det2 n m : ℂ) =
      (-(n 1 : ℂ) * ((n₂ 0 : ℂ) - (n₁ 0 : ℂ)) + (n 0 : ℂ) * ((n₂ 1 : ℂ) - (n₁ 1 : ℂ))) / 2 := by
    simp [det2, m]; ring
  have hdot : (dot2 n m : ℂ) =
      ((n 0 : ℂ) * ((n₂ 0 : ℂ) - (n₁ 0 : ℂ)) + (n 1 : ℂ) * ((n₂ 1 : ℂ) - (n₁ 1 : ℂ))) / 2 := by
    simp [dot2, m]; ring
  rw [quadModePair_def, projGaussianMode_twoD_eq G hn₁ ω, projGaussianMode_twoD_eq G hn₂ ω]
  ext i
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
  · simp only [modeProjVec_def, hn, ↓reduceIte, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, freqCVec_apply, cvecDot_def, Fin.sum_univ_two, perpCVec2_zero_coord,
      perpCVec2_one_coord, hdet, hdot]
    field_simp [hfs, hsr1, hsr2]; rw [hfs_eq, hn0, hn1]; ring
  · simp only [modeProjVec_def, hn, ↓reduceIte, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, freqCVec_apply, cvecDot_def, Fin.sum_univ_two, perpCVec2_zero_coord,
      perpCVec2_one_coord, hdet, hdot]
    field_simp [hfs, hsr1, hsr2]; rw [hfs_eq, hn0, hn1]; ring

/-- Exact 2D second-moment cancellation formula: for $d = 2$, $n \ne 0$, $n_1, n_2 \ne 0$,
$n_1 + n_2 = n$, and $n_1 \ne n_2$, with $m = \frac{1}{2}(n_2 - n_1) \in \mathbb{R}^2$,
$$
  \mathbb{E} \bigl| \Pi_n [(g_{n_1} \cdot n) g_{n_2} + (g_{n_2} \cdot n) g_{n_1}] \bigr|^2
  = \frac{4 (n^\perp \cdot m)^2 (n \cdot m)^2}{|n|^2 |n_1|^2 |n_2|^2}.
$$
-/
theorem integral_norm_sq_quadModePair_twoD {Ω : Type*} [MeasurableSpace Ω]
    {G : (Fin 2 → ℤ) → Ω → CVec 2} {P : Measure Ω} [IsVecHermitianGaussianModes G P]
    {n n₁ n₂ : Fin 2 → ℤ} (hn : n ≠ 0) (hn₁ : n₁ ≠ 0) (hn₂ : n₂ ≠ 0)
    (hsum : n₁ + n₂ = n) (hne : n₁ ≠ n₂) :
    let m : Vec 2 := WithLp.toLp 2 fun i ↦ ((n₂ i : ℝ) - (n₁ i : ℝ)) / 2
    ∫ ω, ‖quadModePair G n n₁ n₂ ω‖ ^ 2 ∂P =
      4 * (det2 n m) ^ 2 * (dot2 n m) ^ 2 /
        ((freqSq n : ℝ) * (freqSq n₁ : ℝ) * (freqSq n₂ : ℝ)) := by
  intro m
  have hfs_pos : (0 : ℝ) < (freqSq n : ℝ) := by exact_mod_cast freqSq_pos_iff.mpr hn
  have hfs1_pos : (0 : ℝ) < (freqSq n₁ : ℝ) := by exact_mod_cast freqSq_pos_iff.mpr hn₁
  have hfs2_pos : (0 : ℝ) < (freqSq n₂ : ℝ) := by exact_mod_cast freqSq_pos_iff.mpr hn₂
  have hperp_sq (k : Fin 2 → ℤ) : ‖perpCVec2 k‖ ^ 2 = (freqSq k : ℝ) := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Fin.sum_univ_two, cast_freqSq_real, Fin.sum_univ_two]
    simp [perpCVec2_zero_coord, perpCVec2_one_coord]; ring
  have hgamma_sq (k : Fin 2 → ℤ) (hk : k ≠ 0) (ω : Ω) :
      ‖twoDScalarMode G k ω‖ ^ 2 = ‖projGaussianMode G k ω‖ ^ 2 := by
    have hk_pos : (0 : ℝ) < (freqSq k : ℝ) := by exact_mod_cast freqSq_pos_iff.mpr hk
    have h := congrArg (fun v : CVec 2 ↦ ‖v‖ ^ 2) (projGaussianMode_twoD_eq G hk ω)
    rw [norm_smul, mul_pow, norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt hk_pos.le, hperp_sq k, div_mul_cancel₀ _ hk_pos.ne'] at h
    exact h.symm
  have hpt (ω : Ω) : ‖quadModePair G n n₁ n₂ ω‖ ^ 2 =
      (4 * (det2 n m) ^ 2 * (dot2 n m) ^ 2 /
        ((freqSq n : ℝ) * (freqSq n₁ : ℝ) * (freqSq n₂ : ℝ))) *
      (‖projGaussianMode G n₁ ω‖ ^ 2 * ‖projGaussianMode G n₂ ω‖ ^ 2) := by
    have h := congrArg (fun v : CVec 2 ↦ ‖v‖ ^ 2) (quadModePair_twoD G hn hn₁ hn₂ hsum ω)
    dsimp only at h
    rw [h, norm_smul, mul_pow, hperp_sq n]
    simp only [norm_mul, norm_div, Complex.norm_real, Complex.norm_ofNat, Complex.norm_natCast,
      Real.norm_eq_abs, mul_pow, div_pow, sq_abs, Real.sq_sqrt hfs1_pos.le,
      Real.sq_sqrt hfs2_pos.le, hgamma_sq n₁ hn₁ ω, hgamma_sq n₂ hn₂ ω]
    field_simp [hfs_pos.ne', hfs1_pos.ne', hfs2_pos.ne']; ring
  -- ∫ ‖g_{n₁}‖^2 ‖g_{n₂}‖^2 = tr(Π_{n₁}) * tr(Π_{n₂}) = 1 * 1 = 1
  have hprod_one : ∫ ω, ‖projGaussianMode G n₁ ω‖ ^ 2 * ‖projGaussianMode G n₂ ω‖ ^ 2 ∂P = 1 := by
    have hC : ((∫ ω, ‖projGaussianMode G n₁ ω‖ ^ 2 * ‖projGaussianMode G n₂ ω‖ ^ 2 ∂P : ℝ) : ℂ) =
        1 := by
      rw [← integral_complex_ofReal]
      have h4 :
          (fun ω ↦ ((‖projGaussianMode G n₁ ω‖ ^ 2 * ‖projGaussianMode G n₂ ω‖ ^ 2 : ℝ) : ℂ)) =
          fun ω ↦ ∑ p : Fin 2 × Fin 2,
            projGaussianMode G n₁ ω p.1 * projGaussianMode G (-n₁) ω p.1 *
            projGaussianMode G n₂ ω p.2 * projGaussianMode G (-n₂) ω p.2 := by
        ext ω
        have hsq (k : Fin 2 → ℤ) : ((‖projGaussianMode G k ω‖ ^ 2 : ℝ) : ℂ) =
            ∑ i : Fin 2, projGaussianMode G k ω i * projGaussianMode G (-k) ω i := by
          rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
            Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hc := congrArg (fun u : CVec 2 ↦ u i) (cvecConj_projGaussianMode (G := G) P k ω)
          rw [cvecConj_apply] at hc
          rw [← hc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [Complex.ofReal_mul, hsq n₁, hsq n₂, mul_sum_mul_sum, Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [h4, integral_finsetSum _ fun p _ ↦
        integrable_mul_four_projGaussianMode (G := G) (P := P) n₁ (-n₁) n₂ (-n₂) p.1 p.1 p.2 p.2]
      have hadd_ne : n₁ + n₂ ≠ 0 := hsum.symm ▸ hn
      have hsub_ne : n₁ + -n₂ ≠ 0 := mt add_neg_eq_zero.mp hne
      simp only [Fintype.sum_prod_type, integral_mul_four_projGaussianMode (G := G) (P := P),
        add_neg_cancel, hadd_ne, hsub_ne, ↓reduceIte, zero_mul, add_zero]
      rw [← mul_sum_mul_sum, ← Complex.ofReal_sum, ← Complex.ofReal_sum,
        trace_modeProjMatrix hn₁, trace_modeProjMatrix hn₂]
      norm_num
    exact Complex.ofReal_injective hC
  simp_rw [hpt, integral_const_mul, hprod_one, mul_one]

end Papers.arxiv_2610_23591

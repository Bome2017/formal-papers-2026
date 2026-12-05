module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicole Hao, "Quantitative Sobolev
   Approximation Bounds for Neural Operators with Empirical Validation on Burgers Equation",
   arXiv:2605.08170 (v2), https://arxiv.org/abs/2605.08170. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Serial Running-Max McShane–Whitney ReLU Network Architecture

This module constructs the constant-width `O(N)` serial running-max McShane–Whitney ReLU network
`serialMaxNet` used in `CubeApproximation.lean` to prove the `O(δ^{-N})` finite-dimensional
approximation bound (`Section 4`, , `main.tex:297-308`) of
`arXiv:2605.08170v2` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_08170.mcShaneTent`: McShane–Whitney lower tent function.
* `Papers.arxiv_2605_08170.serialMaxNet`: serial running-max ReLU network folding grid points
  `(p, c)` into `max`.
* `Papers.arxiv_2605_08170.inDim_serialMaxNet`, `outDim_serialMaxNet`, `length_serialMaxNet`,
  `dims_serialMaxNet_eq`, `paramCount_serialMaxNet_le`, `realizeAt_serialMaxNet`: dimension,
  parameter-count, and exact realization specifications for `serialMaxNet`.

## Source correspondence

* Section 4 (, `main.tex:297-308`): McShane–Whitney running-max
  ReLU network building blocks.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_08170

open Metric NeuralNetwork

section McShaneRunningMax

private lemma relu_add_relu_neg (t : ℝ) : relu t + relu (-t) = |t| := by
  rw [relu_def, relu_def]
  rcases le_total 0 t with ht | ht
  · rw [max_eq_left ht, max_eq_right (neg_nonpos.mpr ht), add_zero, abs_of_nonneg ht]
  · rw [max_eq_right ht, max_eq_left (neg_nonneg.mpr ht), zero_add, abs_of_nonpos ht]

private lemma relu_relu (t : ℝ) : relu (relu t) = relu t :=
  relu_eq_self_of_nonneg (relu_nonneg t)

/-- Upper bound on the Euclidean norm of a vector in `ℝ^N` by the `ℓ¹` sum of coordinates. -/
lemma norm_euclid_le_sum_abs {N : ℕ} (v : EuclideanSpace ℝ (Fin N)) :
    ‖v‖ ≤ ∑ i : Fin N, |v.ofLp i| := by
  have hsq : ‖v‖ ^ 2 ≤ (∑ i : Fin N, |v.ofLp i|) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin N)),
        ‖v i‖ ^ 2 ≤ |v.ofLp i| ^ 2 := fun i _ ↦ by
      rw [Real.norm_eq_abs]
    calc ∑ i : Fin N, ‖v i‖ ^ 2
        ≤ ∑ i : Fin N, |v.ofLp i| ^ 2 := Finset.sum_le_sum hterm
      _ ≤ (∑ i : Fin N, |v.ofLp i|) ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ abs_nonneg _
  have hsum_nn : 0 ≤ ∑ i : Fin N, |v.ofLp i| :=
    Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  nlinarith [norm_nonneg v]

/-- McShane–Whitney lower tent function `c - L * ∑ i, (relu (x i - p i) + relu (p i - x i))`. -/
def mcShaneTent {N : ℕ} (L : ℝ) (p : Fin N → ℝ) (c : ℝ) (x : Fin N → ℝ) : ℝ :=
  c - L * ∑ i : Fin N, (relu (x i - p i) + relu (p i - x i))

lemma mcShaneTent_def {N : ℕ} (L : ℝ) (p : Fin N → ℝ) (c : ℝ) (x : Fin N → ℝ) :
    mcShaneTent L p c x = c - L * ∑ i : Fin N, (relu (x i - p i) + relu (p i - x i)) := by
  rfl

/-- Closed-form `ℓ¹` expression `c - L * ∑ i, |x i - p i|` for `mcShaneTent`. -/
lemma mcShaneTent_eq_abs {N : ℕ} (L : ℝ) (p : Fin N → ℝ) (c : ℝ) (x : Fin N → ℝ) :
    mcShaneTent L p c x = c - L * ∑ i : Fin N, |x i - p i| := by
  rw [mcShaneTent_def]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← neg_sub (x i) (p i), relu_add_relu_neg]

/-- Lower-envelope property: every `L`-Lipschitz function dominates its McShane–Whitney tent
`mcShaneTent L p (f p)` pointwise. -/
lemma mcShaneTent_le_of_lipschitz {N : ℕ} {L : ℝ} (hL : 0 ≤ L)
    {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ∀ x y, |f x - f y| ≤ L * ‖x - y‖) (p x : Fin N → ℝ) :
    mcShaneTent L p (f (WithLp.toLp 2 p)) x ≤ f (WithLp.toLp 2 x) := by
  rw [mcShaneTent_eq_abs]
  have h1 := hf (WithLp.toLp 2 p) (WithLp.toLp 2 x)
  have h2 : ‖WithLp.toLp 2 p - WithLp.toLp 2 x‖ ≤ ∑ i : Fin N, |x i - p i| := by
    calc ‖WithLp.toLp 2 p - WithLp.toLp 2 x‖
        ≤ ∑ i : Fin N, |(WithLp.toLp 2 p - WithLp.toLp 2 x).ofLp i| := norm_euclid_le_sum_abs _
      _ = ∑ i : Fin N, |x i - p i| := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [abs_sub_comm]
  have h3 : f (WithLp.toLp 2 p) - f (WithLp.toLp 2 x) ≤ L * ∑ i : Fin N, |x i - p i| :=
    (le_abs_self _).trans (h1.trans (mul_le_mul_of_nonneg_left h2 hL))
  linarith

/-- Quantitative pointwise error bound `f x - mcShaneTent L p (f p) x ≤ 2 * L * N * h` when
`‖x - p‖_∞ ≤ h`. -/
lemma sub_mcShaneTent_le_of_close {N : ℕ} {L h : ℝ} (hL : 0 ≤ L)
    {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ∀ x y, |f x - f y| ≤ L * ‖x - y‖) {p x : Fin N → ℝ}
    (hclose : ∀ i : Fin N, |x i - p i| ≤ h) :
    f (WithLp.toLp 2 x) - mcShaneTent L p (f (WithLp.toLp 2 p)) x ≤
      2 * L * (N : ℝ) * h := by
  rw [mcShaneTent_eq_abs]
  have hsum : ∑ i : Fin N, |x i - p i| ≤ (N : ℝ) * h := by
    calc ∑ i : Fin N, |x i - p i|
        ≤ ∑ _ : Fin N, h := Finset.sum_le_sum fun i _ ↦ hclose i
      _ = (N : ℝ) * h := by simp
  have hnorm : ‖WithLp.toLp 2 x - WithLp.toLp 2 p‖ ≤ ∑ i : Fin N, |x i - p i| := by
    calc ‖WithLp.toLp 2 x - WithLp.toLp 2 p‖
        ≤ ∑ i : Fin N, |(WithLp.toLp 2 x - WithLp.toLp 2 p).ofLp i| := norm_euclid_le_sum_abs _
      _ = ∑ i : Fin N, |x i - p i| := rfl
  have h1 : f (WithLp.toLp 2 x) - f (WithLp.toLp 2 p) ≤ L * ((N : ℝ) * h) :=
    (le_abs_self _).trans
      ((hf _ _).trans (mul_le_mul_of_nonneg_left (hnorm.trans hsum) hL))
  have h2 : L * ∑ i : Fin N, |x i - p i| ≤ L * ((N : ℝ) * h) :=
    mul_le_mul_of_nonneg_left hsum hL
  linarith

/-- State invariant in `ℝ^{2N + 3}` representing `(x, m)` via
`(relu (x i), relu (-x i), relu m, relu (-m), relu d)` where `m = relu m - relu (-m) + relu d`. -/
private def IsSerialState {N : ℕ} (x : Fin N → ℝ) (m : ℝ) (s : Fin (2 * N + 3) → ℝ) : Prop :=
  (∀ i : Fin N, s ⟨i.1, by omega⟩ = relu (x i)) ∧
  (∀ i : Fin N, s ⟨N + i.1, by omega⟩ = relu (-x i)) ∧
  (∃ m₀ d : ℝ,
    s ⟨2 * N, by omega⟩ = relu m₀ ∧
    s ⟨2 * N + 1, by omega⟩ = relu (-m₀) ∧
    s ⟨2 * N + 2, by omega⟩ = relu d ∧
    m = m₀ + relu d)

private lemma state_x_coord {N : ℕ} {x : Fin N → ℝ} {m : ℝ} {s : Fin (2 * N + 3) → ℝ}
    (hs : IsSerialState x m s) (i : Fin N) :
    s ⟨i.1, by omega⟩ - s ⟨N + i.1, by omega⟩ = x i := by
  rw [hs.1 i, hs.2.1 i, relu_sub_relu_neg]

private lemma state_m_val {N : ℕ} {x : Fin N → ℝ} {m : ℝ} {s : Fin (2 * N + 3) → ℝ}
    (hs : IsSerialState x m s) :
    s ⟨2 * N, by omega⟩ - s ⟨2 * N + 1, by omega⟩ + s ⟨2 * N + 2, by omega⟩ = m := by
  rcases hs.2.2 with ⟨m₀, d, h1, h2, h3, hm⟩
  rw [h1, h2, h3, relu_sub_relu_neg, hm]

/-- Initial affine layer `ℝ^N → ℝ^{2N + 3}` initializing `(x, c₀)`. -/
private def serialInitLayer (N : ℕ) (c₀ : ℝ) : AffineLayer N (2 * N + 3) where
  weight := Matrix.of fun r j ↦
    if r.1 < N then (if r.1 = j.1 then 1 else 0)
    else if r.1 < 2 * N then (if r.1 - N = j.1 then -1 else 0)
    else 0
  bias := fun r ↦
    if r.1 = 2 * N then c₀
    else if r.1 = 2 * N + 1 then -c₀
    else 0

private lemma serialInitLayer_state {N : ℕ} (c₀ : ℝ) (x : Fin N → ℝ) :
    IsSerialState x c₀ (multidimAct relu ((serialInitLayer N c₀).eval x)) := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, ⟨c₀, 0, ?_, ?_, ?_, by simp⟩⟩
  · simp only [multidimAct_apply, serialInitLayer, AffineLayer.eval_apply, Matrix.mulVec,
      dotProduct, Matrix.of_apply, i.2, ↓reduceIte]
    have hsum : ∑ j : Fin N, (if i.1 = j.1 then (1 : ℝ) else 0) * x j = x i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        have hne : i.1 ≠ j.1 := fun h ↦ hji (Fin.ext h.symm)
        simp [hne]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    have hne1 : i.1 ≠ 2 * N := by omega
    have hne2 : i.1 ≠ 2 * N + 1 := by omega
    rw [hsum, ite_eq_right hne1, ite_eq_right hne2, add_zero]
  · simp only [multidimAct_apply, serialInitLayer, AffineLayer.eval_apply, Matrix.mulVec,
      dotProduct, Matrix.of_apply]
    have hnot : ¬ (N + i.1 < N) := by omega
    have hlt : N + i.1 < 2 * N := by omega
    simp only [hnot, ↓reduceIte, hlt]
    have hsum : ∑ j : Fin N, (if N + i.1 - N = j.1 then (-1 : ℝ) else 0) * x j = -x i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        have hne : N + i.1 - N ≠ j.1 := fun h ↦ hji (Fin.ext (by omega))
        rw [ite_eq_right hne, zero_mul]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    have hne1 : N + i.1 ≠ 2 * N := by omega
    have hne2 : N + i.1 ≠ 2 * N + 1 := by omega
    rw [hsum, ite_eq_right hne1, ite_eq_right hne2, add_zero]
  · simp only [multidimAct_apply, serialInitLayer, AffineLayer.eval_apply, Matrix.mulVec,
      dotProduct, Matrix.of_apply]
    have h1 : ¬ (2 * N < N) := by omega
    simp [h1]
  · simp only [multidimAct_apply, serialInitLayer, AffineLayer.eval_apply, Matrix.mulVec,
      dotProduct, Matrix.of_apply]
    have h1 : ¬ (2 * N + 1 < N) := by omega
    have h2 : ¬ (2 * N + 1 < 2 * N) := by omega
    simp [h1, h2]
  · simp only [multidimAct_apply, serialInitLayer, AffineLayer.eval_apply, Matrix.mulVec,
      dotProduct, Matrix.of_apply]
    have h1 : ¬ (2 * N + 2 < N) := by omega
    have h2 : ¬ (2 * N + 2 < 2 * N) := by omega
    simp [h1, h2]

/-- First half of a running-max grid step: computes `(x - p, p - x, x, -x, m, -m)` in
`ℝ^{4N + 2}`. -/
private def serialStepLayerA {N : ℕ} (p : Fin N → ℝ) : AffineLayer (2 * N + 3) (4 * N + 2) where
  weight := Matrix.of fun r c ↦
    if hr1 : r.1 < N then
      if c.1 = r.1 then 1 else if c.1 = N + r.1 then -1 else 0
    else if hr2 : r.1 < 2 * N then
      if c.1 = r.1 - N then -1 else if c.1 = N + (r.1 - N) then 1 else 0
    else if hr3 : r.1 < 3 * N then
      if c.1 = r.1 - 2 * N then 1 else if c.1 = N + (r.1 - 2 * N) then -1 else 0
    else if hr4 : r.1 < 4 * N then
      if c.1 = r.1 - 3 * N then -1 else if c.1 = N + (r.1 - 3 * N) then 1 else 0
    else if r.1 = 4 * N then
      if c.1 = 2 * N then 1 else if c.1 = 2 * N + 1 then -1 else if c.1 = 2 * N + 2 then 1 else 0
    else
      if c.1 = 2 * N then -1 else if c.1 = 2 * N + 1 then 1 else if c.1 = 2 * N + 2 then -1 else 0
  bias := fun r ↦
    if hr1 : r.1 < N then -p ⟨r.1, hr1⟩
    else if hr2 : r.1 < 2 * N then p ⟨r.1 - N, by omega⟩
    else 0

private lemma mulVec_extract_diff {M : ℕ} (s : Fin M → ℝ) {a b : ℕ} (ha : a < M) (hb : b < M)
    (hab : a ≠ b) :
    (∑ c : Fin M, (if c.1 = a then (1 : ℝ) else if c.1 = b then -1 else 0) * s c) =
      s ⟨a, ha⟩ - s ⟨b, hb⟩ := by
  have hsplit : ∀ c : Fin M,
      (if c.1 = a then (1 : ℝ) else if c.1 = b then -1 else 0) * s c =
        (if c = ⟨a, ha⟩ then s ⟨a, ha⟩ else 0) + (if c = ⟨b, hb⟩ then -s ⟨b, hb⟩ else 0) := by
    intro c
    by_cases hca : c = ⟨a, ha⟩
    · subst hca; simp [hab]
    · by_cases hcb : c = ⟨b, hb⟩
      · subst hcb; simp [Ne.symm hab]
      · have hca' : c.1 ≠ a := fun h ↦ hca (Fin.ext h)
        have hcb' : c.1 ≠ b := fun h ↦ hcb (Fin.ext h)
        simp [hca', hcb', hca, hcb]
  simp_rw [hsplit]
  simp [Finset.sum_add_distrib]
  ring

private lemma mulVec_extract_three {M : ℕ} (s : Fin M → ℝ) {a b d : ℕ}
    (ha : a < M) (hb : b < M) (hd : d < M) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
    (∑ c : Fin M, (if c.1 = a then (1 : ℝ) else if c.1 = b then -1 else
        if c.1 = d then 1 else 0) * s c) =
      s ⟨a, ha⟩ - s ⟨b, hb⟩ + s ⟨d, hd⟩ := by
  have hsplit : ∀ c : Fin M,
      (if c.1 = a then (1 : ℝ) else if c.1 = b then -1 else
        if c.1 = d then 1 else 0) * s c =
        (if c = ⟨a, ha⟩ then s ⟨a, ha⟩ else 0) +
          ((if c = ⟨b, hb⟩ then -s ⟨b, hb⟩ else 0) + (if c = ⟨d, hd⟩ then s ⟨d, hd⟩ else 0)) := by
    intro c
    by_cases hca : c = ⟨a, ha⟩
    · subst hca; simp [hab, had]
    · by_cases hcb : c = ⟨b, hb⟩
      · subst hcb; simp [Ne.symm hab, hbd]
      · by_cases hcd : c = ⟨d, hd⟩
        · subst hcd; simp [Ne.symm had, Ne.symm hbd]
        · have hca' : c.1 ≠ a := fun h ↦ hca (Fin.ext h)
          have hcb' : c.1 ≠ b := fun h ↦ hcb (Fin.ext h)
          have hcd' : c.1 ≠ d := fun h ↦ hcd (Fin.ext h)
          simp [hca', hcb', hcd', hca, hcb, hcd]
  simp_rw [hsplit]
  simp [Finset.sum_add_distrib]
  ring

private lemma serialStepLayerA_eval {N : ℕ} (p : Fin N → ℝ) {x : Fin N → ℝ} {m : ℝ}
    {s : Fin (2 * N + 3) → ℝ} (hs : IsSerialState x m s) :
    let h := multidimAct relu ((serialStepLayerA p).eval s)
    (∀ i : Fin N, h ⟨i.1, by omega⟩ = relu (x i - p i)) ∧
    (∀ i : Fin N, h ⟨N + i.1, by omega⟩ = relu (p i - x i)) ∧
    (∀ i : Fin N, h ⟨2 * N + i.1, by omega⟩ = relu (x i)) ∧
    (∀ i : Fin N, h ⟨3 * N + i.1, by omega⟩ = relu (-x i)) ∧
    h ⟨4 * N, by omega⟩ = relu m ∧
    h ⟨4 * N + 1, by omega⟩ = relu (-m) := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, ?_, ?_⟩
  · simp only [multidimAct_apply, serialStepLayerA, AffineLayer.eval_apply, Matrix.mulVec,
      dotProduct, Matrix.of_apply, i.2, ↓reduceDIte]
    rw [mulVec_extract_diff s (by omega) (by omega) (by omega), state_x_coord hs i, sub_eq_add_neg]
  · simp only [multidimAct_apply, serialStepLayerA, AffineLayer.eval_apply, Matrix.mulVec,
      dotProduct, Matrix.of_apply]
    have h1 : ¬ (N + i.1 < N) := by omega
    have h2 : N + i.1 < 2 * N := by omega
    simp only [h1, ↓reduceDIte, h2, Nat.add_sub_cancel_left, Fin.eta]
    have hrow : ∀ c : Fin (2 * N + 3),
        (if c.1 = i.1 then (-1 : ℝ) else if c.1 = N + i.1 then 1 else 0) * s c =
          -((if c.1 = i.1 then (1 : ℝ) else if c.1 = N + i.1 then -1 else 0) * s c) := by
      intro c; split_ifs <;> ring
    simp_rw [hrow, Finset.sum_neg_distrib]
    rw [mulVec_extract_diff s (by omega) (by omega) (by omega), state_x_coord hs i]
    ring_nf
  · simp only [multidimAct_apply, serialStepLayerA, AffineLayer.eval_apply, Matrix.mulVec,
      dotProduct, Matrix.of_apply]
    have h1 : ¬ (2 * N + i.1 < N) := by omega
    have h2 : ¬ (2 * N + i.1 < 2 * N) := by omega
    have h3 : 2 * N + i.1 < 3 * N := by omega
    simp only [h1, h2, h3, ↓reduceDIte, Nat.add_sub_cancel_left, add_zero]
    rw [mulVec_extract_diff s (by omega) (by omega) (by omega), state_x_coord hs i]
  · simp only [multidimAct_apply, serialStepLayerA, AffineLayer.eval_apply, Matrix.mulVec,
      dotProduct, Matrix.of_apply]
    have h1 : ¬ (3 * N + i.1 < N) := by omega
    have h2 : ¬ (3 * N + i.1 < 2 * N) := by omega
    have h3 : ¬ (3 * N + i.1 < 3 * N) := by omega
    have h4 : 3 * N + i.1 < 4 * N := by omega
    simp only [h1, h2, h3, h4, ↓reduceDIte, Nat.add_sub_cancel_left, add_zero]
    have hrow : ∀ c : Fin (2 * N + 3),
        (if c.1 = i.1 then (-1 : ℝ) else if c.1 = N + i.1 then 1 else 0) * s c =
          -((if c.1 = i.1 then (1 : ℝ) else if c.1 = N + i.1 then -1 else 0) * s c) := by
      intro c; split_ifs <;> ring
    simp_rw [hrow, Finset.sum_neg_distrib]
    rw [mulVec_extract_diff s (by omega) (by omega) (by omega), state_x_coord hs i]
  · simp only [multidimAct_apply, serialStepLayerA, AffineLayer.eval_apply, Matrix.mulVec,
      dotProduct, Matrix.of_apply]
    have h1 : ¬ (4 * N < N) := by omega
    have h2 : ¬ (4 * N < 2 * N) := by omega
    have h3 : ¬ (4 * N < 3 * N) := by omega
    have h4 : ¬ (4 * N < 4 * N) := by omega
    simp only [h1, h2, h3, h4, ↓reduceDIte, ↓reduceIte, add_zero]
    rw [mulVec_extract_three s (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      state_m_val hs]
  · simp only [multidimAct_apply, serialStepLayerA, AffineLayer.eval_apply, Matrix.mulVec,
      dotProduct, Matrix.of_apply]
    have h1 : ¬ (4 * N + 1 < N) := by omega
    have h2 : ¬ (4 * N + 1 < 2 * N) := by omega
    have h3 : ¬ (4 * N + 1 < 3 * N) := by omega
    have h4 : ¬ (4 * N + 1 < 4 * N) := by omega
    have h5 : 4 * N + 1 ≠ 4 * N := by omega
    simp only [h1, h2, h3, h4, h5, ↓reduceDIte, ↓reduceIte, add_zero]
    have hrow : ∀ c : Fin (2 * N + 3),
        (if c.1 = 2 * N then (-1 : ℝ) else if c.1 = 2 * N + 1 then 1 else
          if c.1 = 2 * N + 2 then -1 else 0) * s c =
          -((if c.1 = 2 * N then (1 : ℝ) else if c.1 = 2 * N + 1 then -1 else
            if c.1 = 2 * N + 2 then 1 else 0) * s c) := by
      intro c; split_ifs <;> ring
    simp_rw [hrow, Finset.sum_neg_distrib]
    rw [mulVec_extract_three s (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      state_m_val hs]

/-- Second half of a running-max grid step: updates `m` to `max m (mcShaneTent L p c x)` in
`ℝ^{2N + 3}`. -/
private def serialStepLayerB (N : ℕ) (L c_val : ℝ) : AffineLayer (4 * N + 2) (2 * N + 3) where
  weight := Matrix.of fun r c ↦
    if r.1 < N then
      if c.1 = 2 * N + r.1 then 1 else 0
    else if r.1 < 2 * N then
      if c.1 = 3 * N + (r.1 - N) then 1 else 0
    else if r.1 = 2 * N then
      if c.1 = 4 * N then 1 else 0
    else if r.1 = 2 * N + 1 then
      if c.1 = 4 * N + 1 then 1 else 0
    else
      if c.1 < 2 * N then -L
      else if c.1 = 4 * N then -1
      else if c.1 = 4 * N + 1 then 1
      else 0
  bias := fun r ↦ if r.1 = 2 * N + 2 then c_val else 0

private lemma serialStepLayerB_state {N : ℕ} (L c_val : ℝ) (p x : Fin N → ℝ) (m : ℝ)
    {s : Fin (2 * N + 3) → ℝ} (hs : IsSerialState x m s) :
    IsSerialState x (max m (mcShaneTent L p c_val x))
      (multidimAct relu ((serialStepLayerB N L c_val).eval
        (multidimAct relu ((serialStepLayerA p).eval s)))) := by
  obtain ⟨hu, hv, hxp, hxn, hmp, hmn⟩ := serialStepLayerA_eval p hs
  set h := multidimAct relu ((serialStepLayerA p).eval s)
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, ⟨m, mcShaneTent L p c_val x - m, ?_, ?_, ?_, ?_⟩⟩
  · simp only [multidimAct_apply, serialStepLayerB, AffineLayer.eval_apply, Matrix.mulVec,
      dotProduct, Matrix.of_apply, i.2, ↓reduceIte]
    have hne : i.1 ≠ 2 * N + 2 := by omega
    rw [ite_eq_right hne, add_zero]
    have hsum : ∑ c : Fin (4 * N + 2), (if c.1 = 2 * N + i.1 then (1 : ℝ) else 0) * h c =
        h ⟨2 * N + i.1, by omega⟩ := by
      rw [Finset.sum_eq_single ⟨2 * N + i.1, by omega⟩]
      · simp
      · intro c _ hc; have hc' : c.1 ≠ 2 * N + i.1 := fun h0 ↦ hc (Fin.ext h0); simp [hc']
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    rw [hsum, hxp i, relu_relu]
  · simp only [multidimAct_apply, serialStepLayerB, AffineLayer.eval_apply, Matrix.mulVec,
      dotProduct, Matrix.of_apply]
    have h1 : ¬ (N + i.1 < N) := by omega
    have h2 : N + i.1 < 2 * N := by omega
    have hne : N + i.1 ≠ 2 * N + 2 := by omega
    simp only [h1, h2, hne, ↓reduceIte, Nat.add_sub_cancel_left, add_zero]
    have hsum : ∑ c : Fin (4 * N + 2), (if c.1 = 3 * N + i.1 then (1 : ℝ) else 0) * h c =
        h ⟨3 * N + i.1, by omega⟩ := by
      rw [Finset.sum_eq_single ⟨3 * N + i.1, by omega⟩]
      · simp
      · intro c _ hc; have hc' : c.1 ≠ 3 * N + i.1 := fun h0 ↦ hc (Fin.ext h0); simp [hc']
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    rw [hsum, hxn i, relu_relu]
  · simp only [multidimAct_apply, serialStepLayerB, AffineLayer.eval_apply, Matrix.mulVec,
      dotProduct, Matrix.of_apply]
    have h1 : ¬ (2 * N < N) := by omega
    have h2 : ¬ (2 * N < 2 * N) := by omega
    have h3 : 2 * N ≠ 2 * N + 2 := by omega
    simp only [h1, h2, h3, ↓reduceIte, add_zero]
    have hsum : ∑ c : Fin (4 * N + 2), (if c.1 = 4 * N then (1 : ℝ) else 0) * h c =
        h ⟨4 * N, by omega⟩ := by
      rw [Finset.sum_eq_single ⟨4 * N, by omega⟩]
      · simp
      · intro c _ hc; have hc' : c.1 ≠ 4 * N := fun h0 ↦ hc (Fin.ext h0); simp [hc']
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    rw [hsum, hmp, relu_relu]
  · simp only [multidimAct_apply, serialStepLayerB, AffineLayer.eval_apply, Matrix.mulVec,
      dotProduct, Matrix.of_apply]
    have h1 : ¬ (2 * N + 1 < N) := by omega
    have h2 : ¬ (2 * N + 1 < 2 * N) := by omega
    have h3 : 2 * N + 1 ≠ 2 * N := by omega
    have h4 : 2 * N + 1 ≠ 2 * N + 2 := by omega
    simp only [h1, h2, h3, h4, ↓reduceIte, add_zero]
    have hsum : ∑ c : Fin (4 * N + 2), (if c.1 = 4 * N + 1 then (1 : ℝ) else 0) * h c =
        h ⟨4 * N + 1, by omega⟩ := by
      rw [Finset.sum_eq_single ⟨4 * N + 1, by omega⟩]
      · simp
      · intro c _ hc; have hc' : c.1 ≠ 4 * N + 1 := fun h0 ↦ hc (Fin.ext h0); simp [hc']
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    rw [hsum, hmn, relu_relu]
  · simp only [multidimAct_apply, serialStepLayerB, AffineLayer.eval_apply, Matrix.mulVec,
      dotProduct, Matrix.of_apply]
    have h1 : ¬ (2 * N + 2 < N) := by omega
    have h2 : ¬ (2 * N + 2 < 2 * N) := by omega
    have h3 : 2 * N + 2 ≠ 2 * N := by omega
    have h4 : 2 * N + 2 ≠ 2 * N + 1 := by omega
    simp only [h1, h2, h3, h4, ↓reduceIte]
    have hrow : ∀ c : Fin (4 * N + 2),
        (if c.1 < 2 * N then -L else if c.1 = 4 * N then -1 else
          if c.1 = 4 * N + 1 then 1 else 0) * h c =
        (if c.1 < 2 * N then -L * h c else 0) +
          ((if c = ⟨4 * N, by omega⟩ then -h ⟨4 * N, by omega⟩ else 0) +
            (if c = ⟨4 * N + 1, by omega⟩ then h ⟨4 * N + 1, by omega⟩ else 0)) := by
      intro c
      by_cases hc2 : c.1 < 2 * N
      · have hne1 : c ≠ ⟨4 * N, by omega⟩ := fun h0 ↦ by
          have := congrArg Fin.val h0; simp at this; omega
        have hne2 : c ≠ ⟨4 * N + 1, by omega⟩ := fun h0 ↦ by
          have := congrArg Fin.val h0; simp at this; omega
        simp [hc2, hne1, hne2]
      · by_cases hc4 : c = ⟨4 * N, by omega⟩
        · rw [hc4]
          have hnot2 : ¬ (4 * N < 2 * N) := by omega
          have hne41 : (⟨4 * N, by omega⟩ : Fin (4 * N + 2)) ≠ ⟨4 * N + 1, by omega⟩ := by
            intro h0; have hval : 4 * N = 4 * N + 1 := congrArg Fin.val h0; omega
          simp [hnot2, hne41]
        · by_cases hc41 : c = ⟨4 * N + 1, by omega⟩
          · rw [hc41]
            have hnot2 : ¬ (4 * N + 1 < 2 * N) := by omega
            have hne4' : (⟨4 * N + 1, by omega⟩ : Fin (4 * N + 2)) ≠ ⟨4 * N, by omega⟩ := by
              intro h0; have hval : 4 * N + 1 = 4 * N := congrArg Fin.val h0; omega
            simp [hnot2, hne4']
          · have hc4' : c.1 ≠ 4 * N := fun h0 ↦ hc4 (Fin.ext h0)
            have hc41' : c.1 ≠ 4 * N + 1 := fun h0 ↦ hc41 (Fin.ext h0)
            simp [hc2, hc4, hc41, hc4', hc41']
    simp_rw [hrow]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hsum2N : (∑ c : Fin (4 * N + 2), if c.1 < 2 * N then -L * h c else 0) =
        -L * ∑ i : Fin N, (relu (x i - p i) + relu (p i - x i)) := by
      have hbij : (∑ c : Fin (4 * N + 2), if c.1 < 2 * N then -L * h c else 0) =
          ∑ i : Fin N, (-L * h ⟨i.1, by omega⟩ + -L * h ⟨N + i.1, by omega⟩) := by
        have hpart : ∀ i : Fin N,
            -L * h ⟨i.1, by omega⟩ + -L * h ⟨N + i.1, by omega⟩ =
              ∑ c : Fin (4 * N + 2),
                (if c = ⟨i.1, by omega⟩ ∨ c = ⟨N + i.1, by omega⟩ then -L * h c else 0) := by
          intro i
          have hne : (⟨i.1, by omega⟩ : Fin (4 * N + 2)) ≠ ⟨N + i.1, by omega⟩ := by
            intro h0; have hval : i.1 = N + i.1 := congrArg Fin.val h0; omega
          have hsplit' : ∀ c : Fin (4 * N + 2),
              (if c = ⟨i.1, by omega⟩ ∨ c = ⟨N + i.1, by omega⟩ then -L * h c else 0) =
              (if c = ⟨i.1, by omega⟩ then -L * h ⟨i.1, by omega⟩ else 0) +
                (if c = ⟨N + i.1, by omega⟩ then -L * h ⟨N + i.1, by omega⟩ else 0) := by
            intro c
            by_cases hc1 : c = ⟨i.1, by omega⟩
            · rw [hc1]; simp [hne]
            · by_cases hc2 : c = ⟨N + i.1, by omega⟩
              · rw [hc2]; simp [Ne.symm hne]
              · simp [hc1, hc2]
          simp_rw [hsplit']
          simp [Finset.sum_add_distrib]
        simp_rw [hpart]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        by_cases hc2N : c.1 < 2 * N
        · rw [ite_eq_left hc2N]
          by_cases hcN : c.1 < N
          · rw [Finset.sum_eq_single ⟨c.1, hcN⟩]
            · simp
            · intro i _ hi
              have hi1 : c ≠ ⟨i.1, by omega⟩ := fun h0 ↦ hi (Fin.ext (congrArg Fin.val h0).symm)
              have hi2 : c ≠ ⟨N + i.1, by omega⟩ := fun h0 ↦ by
                have hval : c.1 = N + i.1 := congrArg Fin.val h0; omega
              simp [hi1, hi2]
            · intro hmem; exact (hmem (Finset.mem_univ _)).elim
          · rw [Finset.sum_eq_single ⟨c.1 - N, by omega⟩]
            · have hceq : c = ⟨N + (c.1 - N), by omega⟩ := Fin.ext (by dsimp; omega)
              rw [ite_eq_left (Or.inr hceq)]
            · intro i _ hi
              have hi1 : c ≠ ⟨i.1, by omega⟩ := fun h0 ↦ by
                have hval : c.1 = i.1 := congrArg Fin.val h0; omega
              have hi2 : c ≠ ⟨N + i.1, by omega⟩ := fun h0 ↦ hi (Fin.ext (by
                have hval : c.1 = N + i.1 := congrArg Fin.val h0; dsimp; omega))
              simp [hi1, hi2]
            · intro hmem; exact (hmem (Finset.mem_univ _)).elim
        · rw [ite_eq_right hc2N]
          symm
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          have hi1 : c ≠ ⟨i.1, by omega⟩ := fun h0 ↦ by
            have hval : c.1 = i.1 := congrArg Fin.val h0; omega
          have hi2 : c ≠ ⟨N + i.1, by omega⟩ := fun h0 ↦ by
            have hval : c.1 = N + i.1 := congrArg Fin.val h0; omega
          simp [hi1, hi2]
      rw [hbij]
      simp_rw [hu, hv]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum2N, hmp, hmn]
    congr 1
    have hrel : relu m - relu (-m) = m := relu_sub_relu_neg m
    rw [mcShaneTent_def]
    linarith
  · rw [relu_def]
    rcases le_total (mcShaneTent L p c_val x) m with hle | hle
    · rw [max_eq_right (sub_nonpos.mpr hle), add_zero, max_eq_left hle]
    · rw [max_eq_left (sub_nonneg.mpr hle), add_sub_cancel, max_eq_right hle]

/-- Final output layer `ℝ^{2N + 3} → ℝ^1` extracting `m = m⁺ - m⁻ + d⁺`. -/
private def serialFinalLayer (N : ℕ) : AffineLayer (2 * N + 3) 1 where
  weight := Matrix.of fun _ c ↦
    if c.1 = 2 * N then 1 else if c.1 = 2 * N + 1 then -1 else if c.1 = 2 * N + 2 then 1 else 0
  bias := 0

private lemma serialFinalLayer_eval {N : ℕ} {x : Fin N → ℝ} {m : ℝ}
    {s : Fin (2 * N + 3) → ℝ} (hs : IsSerialState x m s) :
    (serialFinalLayer N).eval s 0 = m := by
  simp only [serialFinalLayer, AffineLayer.eval_apply, Matrix.mulVec, dotProduct,
    Matrix.of_apply, Pi.zero_apply, add_zero]
  rw [mulVec_extract_three s (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
    state_m_val hs]

/-- Tail `ANNChain (2N + 3) 1` folding a list of grid points `(p, c)` into running max. -/
private def serialTailChain (N : ℕ) (L : ℝ) :
    List ((Fin N → ℝ) × ℝ) → ANNChain (2 * N + 3) 1
  | [] => ANNChain.single (serialFinalLayer N)
  | (p, c_val) :: rest =>
      ANNChain.cons (serialStepLayerA p)
        (ANNChain.cons (serialStepLayerB N L c_val) (serialTailChain N L rest))

private lemma length_serialTailChain (N : ℕ) (L : ℝ) :
    ∀ ps : List ((Fin N → ℝ) × ℝ), (serialTailChain N L ps).length = 2 * ps.length + 1
  | [] => rfl
  | _ :: rest => by
      simp [serialTailChain, length_serialTailChain N L rest]
      omega

private lemma dims_serialTailChain_eq {N : ℕ} {L : ℝ} :
    ∀ {ps₁ ps₂ : List ((Fin N → ℝ) × ℝ)}, ps₁.length = ps₂.length →
      (serialTailChain N L ps₁).dims = (serialTailChain N L ps₂).dims
  | [], [], _ => rfl
  | _ :: r₁, _ :: r₂, h => by
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp only [serialTailChain, ANNChain.dims_cons, dims_serialTailChain_eq h]

private lemma paramCount_serialTailChain (N : ℕ) (L : ℝ) :
    ∀ ps : List ((Fin N → ℝ) × ℝ),
      (serialTailChain N L ps).paramCount =
        ps.length * ((4 * N + 2) * (2 * N + 4) + (2 * N + 3) * (4 * N + 3)) + (2 * N + 4)
  | [] => by
      simp [serialTailChain, serialFinalLayer]
  | (p, c_val) :: rest => by
      simp only [serialTailChain, ANNChain.paramCount_cons, List.length_cons,
        paramCount_serialTailChain N L rest]
      ring

private lemma realize_serialTailChain (N : ℕ) (L : ℝ) :
    ∀ (ps : List ((Fin N → ℝ) × ℝ)) {x : Fin N → ℝ} {m : ℝ} {s : Fin (2 * N + 3) → ℝ},
      IsSerialState x m s →
      (serialTailChain N L ps).realize relu s 0 =
        ps.foldl (fun acc pc ↦ max acc (mcShaneTent L pc.1 pc.2 x)) m
  | [], _, _, _, hs => serialFinalLayer_eval hs
  | (p, c_val) :: rest, x, m, s, hs => by
      simp only [serialTailChain, ANNChain.realize_cons, List.foldl_cons]
      exact realize_serialTailChain N L rest (serialStepLayerB_state L c_val p x m hs)

/-- Full serial running-max ReLU network initialized at `c_init` for a nonempty list of grid
points. -/
def serialMaxNet (N : ℕ) (L c_init : ℝ) (p₀ : Fin N → ℝ) (c₀ : ℝ)
    (ps : List ((Fin N → ℝ) × ℝ)) : ANN :=
  ANN.mk N 1 (ANNChain.cons (serialInitLayer N c_init)
    (serialTailChain N L ((p₀, c₀) :: ps)))

/-- Input dimension of `serialMaxNet` equals `N`. -/
lemma inDim_serialMaxNet (N : ℕ) (L c_init : ℝ) (p₀ : Fin N → ℝ) (c₀ : ℝ)
    (ps : List ((Fin N → ℝ) × ℝ)) :
    (serialMaxNet N L c_init p₀ c₀ ps).inDim = N := by rfl

/-- Output dimension of `serialMaxNet` equals `1`. -/
lemma outDim_serialMaxNet (N : ℕ) (L c_init : ℝ) (p₀ : Fin N → ℝ) (c₀ : ℝ)
    (ps : List ((Fin N → ℝ) × ℝ)) :
    (serialMaxNet N L c_init p₀ c₀ ps).outDim = 1 := by rfl

/-- Layer depth of `serialMaxNet` equals `2 * ps.length + 4`. -/
lemma length_serialMaxNet (N : ℕ) (L c_init : ℝ) (p₀ : Fin N → ℝ) (c₀ : ℝ)
    (ps : List ((Fin N → ℝ) × ℝ)) :
    (serialMaxNet N L c_init p₀ c₀ ps).length = 2 * ps.length + 4 := by
  simp [serialMaxNet, length_serialTailChain]
  omega

/-- Two `serialMaxNet` architectures with equal-length grid lists share identical layer dimensions.
-/
lemma dims_serialMaxNet_eq {N : ℕ} {L c₁ c₂ : ℝ} {p₁ p₂ : Fin N → ℝ} {d₁ d₂ : ℝ}
    {ps₁ ps₂ : List ((Fin N → ℝ) × ℝ)} (hlen : ps₁.length = ps₂.length) :
    (serialMaxNet N L c₁ p₁ d₁ ps₁).dims = (serialMaxNet N L c₂ p₂ d₂ ps₂).dims := by
  simp only [serialMaxNet, ANN.dims_mk, ANNChain.dims_cons]
  congr 1
  exact dims_serialTailChain_eq (by simp [hlen])

/-- Parameter-count bound `paramCount ≤ 28 * (N + 1)^2 * (ps.length + 1)` for `serialMaxNet`. -/
lemma paramCount_serialMaxNet_le (N : ℕ) (L c_init : ℝ) (p₀ : Fin N → ℝ) (c₀ : ℝ)
    (ps : List ((Fin N → ℝ) × ℝ)) :
    (serialMaxNet N L c_init p₀ c₀ ps).paramCount ≤ 28 * (N + 1) ^ 2 * (ps.length + 1) := by
  simp only [serialMaxNet, ANN.paramCount_mk, ANNChain.paramCount_cons,
    paramCount_serialTailChain, List.length_cons]
  have hk : 1 ≤ ps.length + 1 := Nat.succ_pos _
  have h1 : (2 * N + 3) * (N + 1) + (2 * N + 4) ≤ 10 * (N + 1) ^ 2 * (ps.length + 1) := by
    nlinarith
  have h2 : (ps.length + 1) * ((4 * N + 2) * (2 * N + 4) + (2 * N + 3) * (4 * N + 3)) ≤
      18 * (N + 1) ^ 2 * (ps.length + 1) := by
    have hstep : (4 * N + 2) * (2 * N + 4) + (2 * N + 3) * (4 * N + 3) ≤ 18 * (N + 1) ^ 2 := by
      zify
      nlinarith [sq_nonneg ((N : ℤ) - 1)]
    calc (ps.length + 1) * ((4 * N + 2) * (2 * N + 4) + (2 * N + 3) * (4 * N + 3))
        ≤ (ps.length + 1) * (18 * (N + 1) ^ 2) := Nat.mul_le_mul_left _ hstep
      _ = 18 * (N + 1) ^ 2 * (ps.length + 1) := by ring
  calc (2 * N + 3) * (N + 1) +
        ((ps.length + 1) * ((4 * N + 2) * (2 * N + 4) + (2 * N + 3) * (4 * N + 3)) +
          (2 * N + 4))
      = ((2 * N + 3) * (N + 1) + (2 * N + 4)) +
          (ps.length + 1) * ((4 * N + 2) * (2 * N + 4) + (2 * N + 3) * (4 * N + 3)) := by ring
    _ ≤ 10 * (N + 1) ^ 2 * (ps.length + 1) + 18 * (N + 1) ^ 2 * (ps.length + 1) :=
        Nat.add_le_add h1 h2
    _ = 28 * (N + 1) ^ 2 * (ps.length + 1) := by ring

/-- Exact realization formula: `serialMaxNet` computes the folded running maximum of McShane–Whitney
tents over `(p₀, c₀) :: ps` starting from `c_init`. -/
lemma realizeAt_serialMaxNet (N : ℕ) (L c_init : ℝ) (p₀ : Fin N → ℝ) (c₀ : ℝ)
    (ps : List ((Fin N → ℝ) × ℝ)) (x : Fin N → ℝ) :
    (serialMaxNet N L c_init p₀ c₀ ps).realizeAt relu
      (inDim_serialMaxNet N L c_init p₀ c₀ ps)
      (outDim_serialMaxNet N L c_init p₀ c₀ ps) x (0 : Fin 1) =
      ((p₀, c₀) :: ps).foldl (fun acc pc ↦ max acc (mcShaneTent L pc.1 pc.2 x)) c_init := by
  rw [ANN.realizeAt_apply]
  change (ANNChain.cons (serialInitLayer N c_init)
    (serialTailChain N L ((p₀, c₀) :: ps))).realize relu x 0 = _
  rw [ANNChain.realize_cons]
  exact realize_serialTailChain N L ((p₀, c₀) :: ps) (serialInitLayer_state c_init x)

/-- Lower-bound property of folded running maxima over a list. -/
lemma le_foldl_max_of_mem {α : Type*} (g : α → ℝ) :
    ∀ (l : List α) (init : ℝ),
      init ≤ l.foldl (fun acc a ↦ max acc (g a)) init ∧
      ∀ a ∈ l, g a ≤ l.foldl (fun acc a ↦ max acc (g a)) init
  | [], init => ⟨le_rfl, fun _ h ↦ by simp at h⟩
  | b :: rest, init => by
      obtain ⟨hinit, hmem⟩ := le_foldl_max_of_mem g rest (max init (g b))
      simp only [List.foldl_cons]
      refine ⟨(le_max_left _ _).trans hinit, fun a ha ↦ ?_⟩
      rcases List.mem_cons.mp ha with rfl | hrest
      · exact (le_max_right _ _).trans hinit
      · exact hmem a hrest

/-- Upper-bound property of folded running maxima over a list. -/
lemma foldl_max_le_of_forall {α : Type*} (g : α → ℝ) (U : ℝ) :
    ∀ (l : List α) (init : ℝ),
      init ≤ U → (∀ a ∈ l, g a ≤ U) →
      l.foldl (fun acc a ↦ max acc (g a)) init ≤ U
  | [], _, hinit, _ => hinit
  | b :: rest, init, hinit, hmem => by
      simp only [List.foldl_cons]
      refine foldl_max_le_of_forall g U rest (max init (g b)) ?_ ?_
      · exact max_le hinit (hmem b (List.mem_cons_self ..))
      · intro a ha; exact hmem a (List.mem_cons_of_mem _ ha)

end McShaneRunningMax

end Papers.arxiv_2605_08170

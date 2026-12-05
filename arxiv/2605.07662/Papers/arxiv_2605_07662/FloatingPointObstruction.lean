module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bardia Zadeh, George A. Constantinides,
   "Direction-Preserving Number Representations", arXiv:2605.07662 (v1),
   https://arxiv.org/abs/2605.07662v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2605_07662.ProductCodeLimit

import Mathlib.Data.Matrix.Mul

/-!
# Direction-Preserving Number Representations: Floating-Point Normalized Obstruction

Formalization of the step-matrix quadratic identity (Lemma `lem:quadratic-identity`), the general
normalized obstruction for sign-symmetric alphabets (Lemma `prop:fixed-sign-symmetric`), and the
floating-point normalized obstruction (Corollary `cor:fp-obstruction`) in Section VII and Appendix D
of `arXiv:2605.07662v1`.

For any strictly decreasing positive sequence `c_0 > c_1 > ... > c_{m-1} > 0`, the matrix
`Q_{ij} = c_{max i j}^2` is symmetric positive definite and satisfies
`c ⬝ᵥ Q⁻¹ *ᵥ c = 1 + ∑_{j=0}^{m-2} (c_j - c_{j+1}) / (c_j + c_{j+1})`. Evaluating the
sign-symmetric alphabet `A = {0} ∪ ±{c_0, ..., c_{m-1}}` against the harmonic witness `u^(n)`
gives `√(H_n) * α_n(A) ≤ 2 √(1 + ∑ (c_j - c_{j+1}) / (c_j + c_{j+1}))`. Because consecutive
positive levels in every canonical `b`-bit floating-point format satisfy `c_j / c_{j+1} ≤ 2`,
each summand is at most `1 / 3`, yielding
`limsup_{n→∞} √(H_n) * cos F^{fp}_{n,b} ≤ 2√((2^(b-1)+1)/3)`.

## Main declarations

* `Papers.arxiv_2605_07662.stepQuadMatrix` (`stepQuadMatrix_def`, `stepQuadMatrix_apply`,
  `stepQuadMatrix_posDef`, `stepQuadMatrix_inv_mulVec_self_dotProduct`,
  `stepQuadMatrix_cauchy_schwarz`): symmetric step matrix `Q_{ij} = c_{max i j}^2`, positive
  definiteness, explicit quadratic form identity, and positive-definite Cauchy–Schwarz bound.
* `Papers.arxiv_2605_07662.signSymAlphabet` (`signSymAlphabet_def`, `mem_signSymAlphabet`) and
  `Papers.arxiv_2605_07662.fixed_sign_symmetric_bound`: normalized orthogonality-deficit upper
  bound for general sign-symmetric alphabets.
* `Papers.arxiv_2605_07662.one_mem_fpPosAlphabet`,
  `Papers.arxiv_2605_07662.zero_le_cos_fpBestCovObj`,
  `Papers.arxiv_2605_07662.sqrt_harmonicNum_mul_cos_fpBestCovObj_le`, and
  `Papers.arxiv_2605_07662.limsup_sqrt_harmonicNum_mul_cos_fpBestCovObj_le`: pointwise and
  asymptotic `b`-bit floating-point normalized obstruction.

## Source correspondence

* `arXiv:2605.07662v1`:
  - Appendix D: `stepQuadMatrix`, `stepQuadMatrix_posDef`,
    `stepQuadMatrix_inv_mulVec_self_dotProduct`.
  - Section VII & Appendix D: `signSymAlphabet`,
    `fixed_sign_symmetric_bound`.
  - Section VII:
    `sqrt_harmonicNum_mul_cos_fpBestCovObj_le`,
    `limsup_sqrt_harmonicNum_mul_cos_fpBestCovObj_le`.

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2605_07662

/-! ### 1. Step-Matrix Quadratic Identity -/

section StepMatrixQuadraticIdentity

/-- The `m × m` step matrix `Q_{ij} = c_{max i j}^2` attached to `c : Fin m → ℝ`. -/
def stepQuadMatrix {m : ℕ} (c : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ (c (max i j)) ^ 2

/-- Definitional unfolding of `stepQuadMatrix`. -/
theorem stepQuadMatrix_def {m : ℕ} (c : Fin m → ℝ) :
    stepQuadMatrix c = Matrix.of fun i j ↦ (c (max i j)) ^ 2 := by
  rfl

/-- Entry evaluation of `stepQuadMatrix`. -/
@[simp, grind =]
theorem stepQuadMatrix_apply {m : ℕ} (c : Fin m → ℝ) (i j : Fin m) :
    stepQuadMatrix c i j = (c (max i j)) ^ 2 := by
  rfl

private lemma sum_Ici_split_succ {m : ℕ} (f : Fin m → ℝ) (l : Fin m) (hl : (l : ℕ) + 1 < m) :
    (∑ k : Fin m, if l ≤ k then f k else 0) =
      f l + ∑ k : Fin m, if ⟨(l : ℕ) + 1, hl⟩ ≤ k then f k else 0 := by
  let l' : Fin m := ⟨(l : ℕ) + 1, hl⟩
  have hpoint : ∀ k : Fin m,
      (if l ≤ k then f k else 0) =
        (if k = l then f l else 0) + (if l' ≤ k then f k else 0) := by
    intro k
    by_cases hkl : k = l
    · rw [hkl]
      have hnot : ¬ l' ≤ l := by rw [Fin.le_def]; dsimp only [l']; omega
      simp [hnot]
    · have hiff : l ≤ k ↔ l' ≤ k := by
        rw [Fin.le_def, Fin.le_def]; dsimp only [l']
        have hne : (k : ℕ) ≠ (l : ℕ) := fun h ↦ hkl (Fin.ext h)
        omega
      by_cases hle : l ≤ k
      · simp [hle, hkl, hiff.1 hle]
      · have hnot : ¬ l' ≤ k := mt hiff.2 hle
        simp [hle, hkl, hnot]
  simp_rw [hpoint]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rfl

private lemma sum_Ici_telescope {m : ℕ} (f : Fin m → ℝ) (l : Fin m) :
    (∑ k : Fin m, if l ≤ k then
      (if hk : (k : ℕ) + 1 < m then f k - f ⟨(k : ℕ) + 1, hk⟩ else f k) else 0) = f l := by
  let g : Fin m → ℝ := fun k ↦
    if hk : (k : ℕ) + 1 < m then f k - f ⟨(k : ℕ) + 1, hk⟩ else f k
  change (∑ k : Fin m, if l ≤ k then g k else 0) = f l
  suffices h : ∀ d : ℕ, ∀ l : Fin m, (l : ℕ) + 1 + d = m →
      (∑ k : Fin m, if l ≤ k then g k else 0) = f l by
    exact h (m - 1 - l.1) l (by omega)
  intro d
  induction d with
  | zero =>
    intro l hl
    have hnot : ¬ (l : ℕ) + 1 < m := by omega
    have hsum : (∑ k : Fin m, if l ≤ k then g k else 0) = g l := by
      trans (if l ≤ l then g l else 0)
      · refine Finset.sum_eq_single l (fun k _ hkl ↦ ?_)
          (fun h ↦ False.elim (h (Finset.mem_univ l)))
        have hnotle : ¬ l ≤ k := fun hle ↦ hkl (le_antisymm (Fin.le_def.2 (by omega)) hle)
        simp [hnotle]
      · simp
    rw [hsum]
    dsimp only [g]
    simp [hnot]
  | succ d ih =>
    intro l hl
    have hl1 : (l : ℕ) + 1 < m := by omega
    let l' : Fin m := ⟨(l : ℕ) + 1, hl1⟩
    have ih' := ih l' (by dsimp only [l']; omega)
    rw [sum_Ici_split_succ g l hl1, ih']
    dsimp only [g]
    simp only [hl1, ↓reduceDIte]
    change f l - f l' + f l' = f l
    ring

private lemma sum_Iic_split_pred {m : ℕ} (f : Fin m → ℝ) (k : Fin m) (hk : 0 < (k : ℕ)) :
    (∑ j : Fin m, if j ≤ k then f j else 0) =
      f k + ∑ j : Fin m, if j ≤ ⟨(k : ℕ) - 1, by omega⟩ then f j else 0 := by
  let k' : Fin m := ⟨(k : ℕ) - 1, by omega⟩
  have hpoint : ∀ j : Fin m,
      (if j ≤ k then f j else 0) =
        (if j = k then f k else 0) + (if j ≤ k' then f j else 0) := by
    intro j
    by_cases hjk : j = k
    · rw [hjk]
      have hnot : ¬ k ≤ k' := by rw [Fin.le_def]; dsimp only [k']; omega
      simp [hnot]
    · have hiff : j ≤ k ↔ j ≤ k' := by
        rw [Fin.le_def, Fin.le_def]; dsimp only [k']
        have hne : (j : ℕ) ≠ (k : ℕ) := fun h ↦ hjk (Fin.ext h)
        omega
      by_cases hle : j ≤ k
      · simp [hle, hjk, hiff.1 hle]
      · have hnot : ¬ j ≤ k' := mt hiff.2 hle
        simp [hle, hjk, hnot]
  simp_rw [hpoint]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rfl

private lemma sum_Iic_telescope {m : ℕ} (f : Fin m → ℝ) (k : Fin m) :
    (∑ j : Fin m, if j ≤ k then
      (if hj : 0 < (j : ℕ) then f j - f ⟨(j : ℕ) - 1, by omega⟩ else f j) else 0) = f k := by
  let g : Fin m → ℝ := fun j ↦
    if hj : 0 < (j : ℕ) then f j - f ⟨(j : ℕ) - 1, by omega⟩ else f j
  change (∑ j : Fin m, if j ≤ k then g j else 0) = f k
  induction hk : (k : ℕ) generalizing k with
  | zero =>
    have hnot : ¬ 0 < (k : ℕ) := by omega
    have hsum : (∑ j : Fin m, if j ≤ k then g j else 0) = g k := by
      trans (if k ≤ k then g k else 0)
      · refine Finset.sum_eq_single k (fun j _ hjk ↦ ?_)
          (fun h ↦ False.elim (h (Finset.mem_univ k)))
        have hnotle : ¬ j ≤ k := fun hle ↦ hjk (Fin.ext (by have := Fin.le_def.1 hle; omega))
        simp [hnotle]
      · simp
    rw [hsum]
    dsimp only [g]
    simp [hnot]
  | succ r ih =>
    have hkpos : 0 < (k : ℕ) := by omega
    let k' : Fin m := ⟨(k : ℕ) - 1, by omega⟩
    have ih' := ih k' (by dsimp only [k']; omega)
    rw [sum_Iic_split_pred g k hkpos, ih']
    dsimp only [g]
    simp only [hkpos, ↓reduceDIte]
    change f k - f k' + f k' = f k
    ring

private lemma sum_Iio_split_pred {m : ℕ} (g : Fin m → ℝ) (k : Fin m) (hk : 0 < (k : ℕ)) :
    (∑ j : Fin m, if j < k then g j else 0) =
      g ⟨(k : ℕ) - 1, by omega⟩ +
        ∑ j : Fin m, if j < ⟨(k : ℕ) - 1, by omega⟩ then g j else 0 := by
  let k' : Fin m := ⟨(k : ℕ) - 1, by omega⟩
  have hk'_val : (k' : ℕ) = (k : ℕ) - 1 := rfl
  have hpoint : ∀ j : Fin m,
      (if j < k then g j else 0) =
        (if j = k' then g k' else 0) + (if j < k' then g j else 0) := by
    intro j
    by_cases hjk' : j = k'
    · rw [hjk']
      have hlt : k' < k := by rw [Fin.lt_def]; omega
      simp [hlt]
    · have hiff : j < k ↔ j < k' := by
        rw [Fin.lt_def, Fin.lt_def]
        have hne : (j : ℕ) ≠ (k' : ℕ) := fun h ↦ hjk' (Fin.ext h)
        omega
      by_cases hlt : j < k
      · simp [hlt, hjk', hiff.1 hlt]
      · have hnot : ¬ j < k' := mt hiff.2 hlt
        simp [hlt, hjk', hnot]
  simp_rw [hpoint]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rfl

private def stepWeight {m : ℕ} (c : Fin m → ℝ) (k : Fin m) : ℝ :=
  if hk : (k : ℕ) + 1 < m then (c k) ^ 2 - (c ⟨(k : ℕ) + 1, hk⟩) ^ 2 else (c k) ^ 2

private lemma stepWeight_pos {m : ℕ} {c : Fin m → ℝ}
    (hc_pos : ∀ i : Fin m, 0 < c i) (hc_anti : StrictAnti c) (k : Fin m) :
    0 < stepWeight c k := by
  dsimp only [stepWeight]
  split_ifs with hk
  · have hlt : c ⟨(k : ℕ) + 1, hk⟩ < c k := hc_anti (Fin.mk_lt_mk.2 (Nat.lt_succ_self k.1))
    have h0 : 0 < c ⟨(k : ℕ) + 1, hk⟩ := hc_pos _
    nlinarith
  · exact pow_pos (hc_pos k) 2

private lemma sq_eq_sum_stepWeight_tail {m : ℕ} (c : Fin m → ℝ) (l : Fin m) :
    (c l) ^ 2 = ∑ k : Fin m, if l ≤ k then stepWeight c k else 0 :=
  (sum_Ici_telescope (fun k ↦ (c k) ^ 2) l).symm

private lemma stepQuadMatrix_mulVec_eq_sum {m : ℕ} (c v : Fin m → ℝ) (i : Fin m) :
    (stepQuadMatrix c *ᵥ v) i =
      ∑ k : Fin m, if i ≤ k then
        stepWeight c k * (∑ j : Fin m, if j ≤ k then v j else 0) else 0 := by
  rw [Matrix.mulVec, dotProduct]
  have h1 : ∀ j : Fin m,
      stepQuadMatrix c i j * v j =
        ∑ k : Fin m, if max i j ≤ k then stepWeight c k * v j else 0 := by
    intro j
    rw [stepQuadMatrix_apply, sq_eq_sum_stepWeight_tail c (max i j), Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hik : i ≤ k
  · simp only [hik, ↓reduceIte, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hjk : j ≤ k
    · simp [max_le hik hjk, hjk]
    · have hm : ¬ max i j ≤ k := fun h ↦ hjk (le_trans (le_max_right i j) h)
      simp [hm, hjk]
  · simp only [hik, ↓reduceIte]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hm : ¬ max i j ≤ k := fun h ↦ hik (le_trans (le_max_left i j) h)
    simp [hm]

private lemma dotProduct_stepQuadMatrix_mulVec {m : ℕ} (c d : Fin m → ℝ) :
    d ⬝ᵥ (stepQuadMatrix c *ᵥ d) =
      ∑ k : Fin m, stepWeight c k * (∑ j : Fin m, if j ≤ k then d j else 0) ^ 2 := by
  let S : Fin m → ℝ := fun k ↦ ∑ j : Fin m, if j ≤ k then d j else 0
  have hpt : ∀ i : Fin m,
      d i * (stepQuadMatrix c *ᵥ d) i =
        ∑ k : Fin m, if i ≤ k then stepWeight c k * S k * d i else 0 := by
    intro i
    rw [stepQuadMatrix_mulVec_eq_sum c d i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change d i * (if i ≤ k then stepWeight c k * S k else 0) =
      if i ≤ k then stepWeight c k * S k * d i else 0
    split_ifs <;> ring
  rw [dotProduct]
  simp_rw [hpt]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hterm : (∑ i : Fin m, if i ≤ k then stepWeight c k * S k * d i else 0) =
      stepWeight c k * S k * S k := by
    calc (∑ i : Fin m, if i ≤ k then stepWeight c k * S k * d i else 0)
        = ∑ i : Fin m, (stepWeight c k * S k) * (if i ≤ k then d i else 0) :=
          Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
      _ = (stepWeight c k * S k) * ∑ i : Fin m, (if i ≤ k then d i else 0) :=
          (Finset.mul_sum _ _ _).symm
      _ = stepWeight c k * S k * S k := rfl
  rw [hterm]
  dsimp only [S]
  ring

private lemma stepQuadMatrix_dotProduct_mulVec_nonneg {m : ℕ} {c : Fin m → ℝ}
    (hc_pos : ∀ i : Fin m, 0 < c i) (hc_anti : StrictAnti c) (d : Fin m → ℝ) :
    0 ≤ d ⬝ᵥ (stepQuadMatrix c *ᵥ d) := by
  rw [dotProduct_stepQuadMatrix_mulVec]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (stepWeight_pos hc_pos hc_anti k).le (sq_nonneg _)

/-- **Positive definiteness of `stepQuadMatrix`**: if `c : Fin m → ℝ` is strictly decreasing and
strictly positive, then `stepQuadMatrix c` is positive definite. -/
theorem stepQuadMatrix_posDef {m : ℕ} {c : Fin m → ℝ}
    (hc_pos : ∀ i : Fin m, 0 < c i) (hc_anti : StrictAnti c) :
    (stepQuadMatrix c).PosDef := by
  have hHerm : (stepQuadMatrix c).IsHermitian := by
    ext i j
    simp [stepQuadMatrix_apply, max_comm]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun d hd ↦ ?_
  simp only [star_trivial]
  rw [dotProduct_stepQuadMatrix_mulVec]
  let T : Fin m → ℝ := fun k ↦ ∑ j : Fin m, if j ≤ k then d j else 0
  have hex_d : ∃ i₀ : Fin m, d i₀ ≠ 0 := by
    by_contra! h
    exact hd (funext h)
  obtain ⟨i₀, hi₀⟩ := hex_d
  have hex_T : ∃ k : Fin m, T k ≠ 0 := by
    by_cases hTi : T i₀ = 0
    · by_cases hi0 : (i₀ : ℕ) = 0
      · exfalso
        have h0 : T i₀ = d i₀ := by
          dsimp only [T]
          refine (Finset.sum_eq_single i₀ (fun j _ hji ↦ ?_)
            (fun h ↦ False.elim (h (Finset.mem_univ i₀)))).trans (by simp)
          have hnot : ¬ j ≤ i₀ := fun hle ↦ hji (Fin.ext (by have := Fin.le_def.1 hle; omega))
          simp [hnot]
        exact hi₀ (h0 ▸ hTi)
      · let i₁ : Fin m := ⟨(i₀ : ℕ) - 1, by omega⟩
        refine ⟨i₁, fun hTi1 ↦ hi₀ ?_⟩
        have hdiff : T i₀ = d i₀ + T i₁ := sum_Iic_split_pred d i₀ (Nat.pos_of_ne_zero hi0)
        linarith
    · exact ⟨i₀, hTi⟩
  obtain ⟨k₀, hk₀⟩ := hex_T
  refine Finset.sum_pos' (fun k _ ↦ ?_) ⟨k₀, Finset.mem_univ k₀, ?_⟩
  · exact mul_nonneg (stepWeight_pos hc_pos hc_anti k).le (sq_nonneg _)
  · exact mul_pos (stepWeight_pos hc_pos hc_anti k₀) (sq_pos_of_ne_zero hk₀)

private noncomputable def stepInvPartialSum {m : ℕ} (c : Fin m → ℝ) (k : Fin m) : ℝ :=
  if hk : (k : ℕ) + 1 < m then (c k + c ⟨(k : ℕ) + 1, hk⟩)⁻¹ else (c k)⁻¹

private noncomputable def stepInvVec {m : ℕ} (c : Fin m → ℝ) (k : Fin m) : ℝ :=
  if hk : 0 < (k : ℕ) then
    stepInvPartialSum c k - stepInvPartialSum c ⟨(k : ℕ) - 1, by omega⟩
  else stepInvPartialSum c k

private lemma sum_stepInvVec_le {m : ℕ} (c : Fin m → ℝ) (k : Fin m) :
    (∑ j : Fin m, if j ≤ k then stepInvVec c j else 0) = stepInvPartialSum c k :=
  sum_Iic_telescope (stepInvPartialSum c) k

private lemma stepWeight_mul_stepInvPartialSum {m : ℕ} {c : Fin m → ℝ}
    (hc_pos : ∀ i : Fin m, 0 < c i) (k : Fin m) :
    stepWeight c k * stepInvPartialSum c k =
      if hk : (k : ℕ) + 1 < m then c k - c ⟨(k : ℕ) + 1, hk⟩ else c k := by
  dsimp only [stepWeight, stepInvPartialSum]
  split_ifs with hk
  · have hsum_pos : c k + c ⟨(k : ℕ) + 1, hk⟩ ≠ 0 :=
      (add_pos (hc_pos k) (hc_pos _)).ne'
    calc ((c k) ^ 2 - (c ⟨(k : ℕ) + 1, hk⟩) ^ 2) * (c k + c ⟨(k : ℕ) + 1, hk⟩)⁻¹
        = ((c k - c ⟨(k : ℕ) + 1, hk⟩) * (c k + c ⟨(k : ℕ) + 1, hk⟩)) *
            (c k + c ⟨(k : ℕ) + 1, hk⟩)⁻¹ := by ring
      _ = c k - c ⟨(k : ℕ) + 1, hk⟩ := mul_inv_cancel_right₀ hsum_pos _
  · have hck_pos : c k ≠ 0 := (hc_pos k).ne'
    rw [sq, mul_inv_cancel_right₀ hck_pos]

private lemma stepQuadMatrix_mulVec_stepInvVec {m : ℕ} {c : Fin m → ℝ}
    (hc_pos : ∀ i : Fin m, 0 < c i) :
    stepQuadMatrix c *ᵥ stepInvVec c = c := by
  ext i
  rw [stepQuadMatrix_mulVec_eq_sum]
  simp_rw [sum_stepInvVec_le, stepWeight_mul_stepInvPartialSum hc_pos]
  exact sum_Ici_telescope c i

private lemma stepQuadMatrix_inv_mulVec_eq_stepInvVec {m : ℕ} {c : Fin m → ℝ}
    (hc_pos : ∀ i : Fin m, 0 < c i) (hc_anti : StrictAnti c) :
    (stepQuadMatrix c)⁻¹ *ᵥ c = stepInvVec c := by
  have hQ : (stepQuadMatrix c).PosDef := stepQuadMatrix_posDef hc_pos hc_anti
  have hdet : IsUnit (stepQuadMatrix c).det := isUnit_iff_ne_zero.2 hQ.det_pos.ne'
  conv_lhs => rhs; rw [← stepQuadMatrix_mulVec_stepInvVec hc_pos]
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

private lemma dotProduct_stepInvVec_partial {m : ℕ} (c : Fin m → ℝ) (k : Fin m) :
    (∑ j : Fin m, if j ≤ k then c j * stepInvVec c j else 0) =
      (∑ j : Fin m, if j < k then
        (if hk : (j : ℕ) + 1 < m then
          (c j - c ⟨(j : ℕ) + 1, hk⟩) * stepInvPartialSum c j else 0) else 0) +
        c k * stepInvPartialSum c k := by
  induction hk : (k : ℕ) generalizing k with
  | zero =>
    have hL : (∑ j : Fin m, if j ≤ k then c j * stepInvVec c j else 0) =
        c k * stepInvVec c k := by
      refine (Finset.sum_eq_single k (fun j _ hjk ↦ ?_)
        (fun h ↦ False.elim (h (Finset.mem_univ k)))).trans (by simp)
      have hnot : ¬ j ≤ k := fun hle ↦ hjk (Fin.ext (by have := Fin.le_def.1 hle; omega))
      simp [hnot]
    have hR : (∑ j : Fin m, if j < k then
        (if hk' : (j : ℕ) + 1 < m then
          (c j - c ⟨(j : ℕ) + 1, hk'⟩) * stepInvPartialSum c j else 0) else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hnot : ¬ j < k := fun hlt ↦ by have := Fin.lt_def.1 hlt; omega
      simp [hnot]
    have hknot : ¬ 0 < (k : ℕ) := by omega
    rw [hL, hR, zero_add]
    dsimp only [stepInvVec]
    simp [hknot]
  | succ r ih =>
    have hkpos : 0 < (k : ℕ) := by omega
    let k' : Fin m := ⟨(k : ℕ) - 1, by omega⟩
    have ih' := ih k' (by dsimp only [k']; omega)
    let hfun : Fin m → ℝ := fun j ↦
      if hk' : (j : ℕ) + 1 < m then
        (c j - c ⟨(j : ℕ) + 1, hk'⟩) * stepInvPartialSum c j else 0
    have hk_eq : c k * stepInvVec c k =
        c k * stepInvPartialSum c k - c k * stepInvPartialSum c k' := by
      dsimp only [stepInvVec]
      simp [hkpos, k']
      ring
    have hk'_val : hfun k' = (c k' - c k) * stepInvPartialSum c k' := by
      dsimp only [hfun]
      have hk'1 : (k' : ℕ) + 1 < m := by dsimp only [k']; omega
      have hk_succ : (⟨(k' : ℕ) + 1, hk'1⟩ : Fin m) = k :=
        Fin.ext (by dsimp only [k']; omega)
      simp [hk'1, hk_succ]
    change (∑ j : Fin m, if j ≤ k then c j * stepInvVec c j else 0) =
      (∑ j : Fin m, if j < k then hfun j else 0) + c k * stepInvPartialSum c k
    rw [sum_Iic_split_pred (fun j ↦ c j * stepInvVec c j) k hkpos, ih', hk_eq,
      sum_Iio_split_pred hfun k hkpos, hk'_val]
    ring

/-- **Quadratic form identity**: for `m ≥ 1` and a strictly decreasing positive tuple
`c : Fin m → ℝ`,
`c ⬝ᵥ ((stepQuadMatrix c)⁻¹ *ᵥ c) = 1 + ∑ j : Fin (m - 1), (c j.castSucc - c j.succ) /
(c j.castSucc + c j.succ)`. -/
theorem stepQuadMatrix_inv_mulVec_self_dotProduct {m : ℕ} (hm : 1 ≤ m) {c : Fin m → ℝ}
    (hc_pos : ∀ i : Fin m, 0 < c i) (hc_anti : StrictAnti c) :
    c ⬝ᵥ ((stepQuadMatrix c)⁻¹ *ᵥ c) =
      1 + ∑ j : Fin (m - 1),
        (c ⟨(j : ℕ), by omega⟩ - c ⟨(j : ℕ) + 1, by omega⟩) /
          (c ⟨(j : ℕ), by omega⟩ + c ⟨(j : ℕ) + 1, by omega⟩) := by
  rw [stepQuadMatrix_inv_mulVec_eq_stepInvVec hc_pos hc_anti, dotProduct]
  let kLast : Fin m := ⟨m - 1, by omega⟩
  have hall : (∑ j : Fin m, c j * stepInvVec c j) =
      ∑ j : Fin m, if j ≤ kLast then c j * stepInvVec c j else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hle : j ≤ kLast := Fin.le_def.2 (by dsimp only [kLast]; omega)
    simp [hle]
  rw [hall, dotProduct_stepInvVec_partial]
  have hlast : c kLast * stepInvPartialSum c kLast = 1 := by
    have hnot : ¬ (kLast : ℕ) + 1 < m := by dsimp only [kLast]; omega
    dsimp only [stepInvPartialSum]
    simp only [hnot, ↓reduceDIte]
    exact mul_inv_cancel₀ (hc_pos kLast).ne'
  have hsum_eq :
      (∑ j : Fin m, if j < kLast then
        (if hk : (j : ℕ) + 1 < m then
          (c j - c ⟨(j : ℕ) + 1, hk⟩) * stepInvPartialSum c j else 0) else 0) =
      ∑ j : Fin (m - 1),
        (c ⟨(j : ℕ), by omega⟩ - c ⟨(j : ℕ) + 1, by omega⟩) /
          (c ⟨(j : ℕ), by omega⟩ + c ⟨(j : ℕ) + 1, by omega⟩) := by
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun (j : Fin (m - 1)) _ ↦ (⟨(j : ℕ), by omega⟩ : Fin m))
      (fun j _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _,
        Fin.lt_def.2 (by dsimp only [kLast]; omega)⟩)
      (fun j₁ _ j₂ _ h ↦ Fin.ext (congrArg (Fin.val : Fin m → ℕ) h))
      (fun j hj ↦ ?_) (fun j _ ↦ ?_)
    · rw [Finset.mem_filter] at hj
      have hj_lt : (j : ℕ) < m - 1 := by
        have := Fin.lt_def.1 hj.2
        dsimp only [kLast] at this
        exact this
      exact ⟨⟨(j : ℕ), hj_lt⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · have hj1 : (j : ℕ) + 1 < m := by omega
      dsimp only [stepInvPartialSum]
      simp [hj1, div_eq_mul_inv]
  rw [hlast, hsum_eq, add_comm]

/-- Positive-definite Cauchy–Schwarz inequality for `stepQuadMatrix c`: for `m ≥ 1` and
strictly decreasing positive `c : Fin m → ℝ`, every `d : Fin m → ℝ` satisfies
`(c ⬝ᵥ d) ^ 2 ≤ (c ⬝ᵥ ((stepQuadMatrix c)⁻¹ *ᵥ c)) * (d ⬝ᵥ (stepQuadMatrix c *ᵥ d))`. -/
theorem stepQuadMatrix_cauchy_schwarz {m : ℕ} (hm : 1 ≤ m) {c : Fin m → ℝ}
    (hc_pos : ∀ i : Fin m, 0 < c i) (hc_anti : StrictAnti c) (d : Fin m → ℝ) :
    (c ⬝ᵥ d) ^ 2 ≤
      (c ⬝ᵥ ((stepQuadMatrix c)⁻¹ *ᵥ c)) * (d ⬝ᵥ (stepQuadMatrix c *ᵥ d)) := by
  let y := (stepQuadMatrix c)⁻¹ *ᵥ c
  let M : ℝ := c ⬝ᵥ y
  have hM_ge : 1 ≤ M := by
    change 1 ≤ c ⬝ᵥ ((stepQuadMatrix c)⁻¹ *ᵥ c)
    rw [stepQuadMatrix_inv_mulVec_self_dotProduct hm hc_pos hc_anti]
    refine le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ ?_)
    have hlt : c ⟨(j : ℕ) + 1, by omega⟩ < c ⟨(j : ℕ), by omega⟩ :=
      hc_anti (Fin.mk_lt_mk.2 (Nat.lt_succ_self j.1))
    have h0 : 0 < c ⟨(j : ℕ) + 1, by omega⟩ := hc_pos _
    exact div_nonneg (sub_nonneg.2 hlt.le) (add_pos (hc_pos _) h0).le
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos hM_ge
  have hQy : stepQuadMatrix c *ᵥ y = c := by
    dsimp only [y]
    rw [stepQuadMatrix_inv_mulVec_eq_stepInvVec hc_pos hc_anti,
      stepQuadMatrix_mulVec_stepInvVec hc_pos]
  have hyQd : y ⬝ᵥ (stepQuadMatrix c *ᵥ d) = c ⬝ᵥ d := by
    have hsym : (stepQuadMatrix c)ᵀ = stepQuadMatrix c := by
      ext i j; simp [stepQuadMatrix_apply, max_comm]
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym, hQy]
  have hquad : ∀ s : ℝ,
      0 ≤ (d - s • y) ⬝ᵥ (stepQuadMatrix c *ᵥ (d - s • y)) :=
    fun s ↦ stepQuadMatrix_dotProduct_mulVec_nonneg hc_pos hc_anti _
  have hexp : ∀ s : ℝ,
      (d - s • y) ⬝ᵥ (stepQuadMatrix c *ᵥ (d - s • y)) =
        d ⬝ᵥ (stepQuadMatrix c *ᵥ d) - 2 * s * (c ⬝ᵥ d) + s ^ 2 * M := by
    intro s
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, sub_dotProduct, sub_dotProduct,
      dotProduct_smul, dotProduct_smul, smul_dotProduct, smul_dotProduct, hQy,
      show d ⬝ᵥ c = c ⬝ᵥ d from dotProduct_comm d c, hyQd,
      show y ⬝ᵥ c = M from dotProduct_comm y c]
    ring
  have hdisc := hquad ((c ⬝ᵥ d) / M)
  rw [hexp ((c ⬝ᵥ d) / M)] at hdisc
  have hmul : 0 ≤ M * (d ⬝ᵥ (stepQuadMatrix c *ᵥ d) -
      2 * ((c ⬝ᵥ d) / M) * (c ⬝ᵥ d) + ((c ⬝ᵥ d) / M) ^ 2 * M) :=
    mul_nonneg hM_pos.le hdisc
  have hid : M * (d ⬝ᵥ (stepQuadMatrix c *ᵥ d) -
      2 * ((c ⬝ᵥ d) / M) * (c ⬝ᵥ d) + ((c ⬝ᵥ d) / M) ^ 2 * M) =
      M * (d ⬝ᵥ (stepQuadMatrix c *ᵥ d)) - (c ⬝ᵥ d) ^ 2 := by
    field_simp [hM_pos.ne']
    ring
  linarith

end StepMatrixQuadraticIdentity

/-! ### 2. Fixed Sign-Symmetric Alphabets -/

section FixedSignSymmetric

/-- The sign-symmetric finite alphabet `{0} ∪ ±{c_0, ..., c_{m-1}}` associated to a tuple
`c : Fin m → ℝ`. -/
noncomputable def signSymAlphabet {m : ℕ} (c : Fin m → ℝ) : Finset ℝ :=
  insert 0 (Finset.univ.image c ∪ (Finset.univ.image c).image Neg.neg)

/-- Definitional unfolding of `signSymAlphabet`. -/
theorem signSymAlphabet_def {m : ℕ} (c : Fin m → ℝ) :
    signSymAlphabet c = insert 0 (Finset.univ.image c ∪ (Finset.univ.image c).image Neg.neg) := by
  rfl

/-- Membership characterization for `signSymAlphabet c`. -/
theorem mem_signSymAlphabet {m : ℕ} (c : Fin m → ℝ) (x : ℝ) :
    x ∈ signSymAlphabet c ↔ x = 0 ∨ (∃ j : Fin m, c j = x) ∨ (∃ j : Fin m, -c j = x) := by
  simp only [signSymAlphabet, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
    Finset.mem_univ, true_and]
  constructor
  · rintro (rfl | ⟨j, rfl⟩ | ⟨y, ⟨j, rfl⟩, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨j, rfl⟩)
    · exact Or.inr (Or.inr ⟨j, rfl⟩)
  · rintro (rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨j, rfl⟩)
    · exact Or.inr (Or.inr ⟨c j, ⟨j, rfl⟩, rfl⟩)

private lemma downward_closed_mem_iff_lt_card {n : ℕ} (S : Finset (Fin n))
    (hdown : ∀ {a b : Fin n}, a ≤ b → b ∈ S → a ∈ S) (i : Fin n) :
    i ∈ S ↔ (i : ℕ) < S.card := by
  have hi_lt : (i : ℕ) < n := i.isLt
  constructor
  · intro hi
    have hsub : Finset.Iic i ⊆ S := fun a ha ↦ hdown (Finset.mem_Iic.1 ha) hi
    have hcard : (Finset.Iic i).card ≤ S.card := Finset.card_le_card hsub
    have hic_card : (Finset.Iic i).card = (i : ℕ) + 1 := by
      have hcard_range : (Finset.Iic i).card = (Finset.range ((i : ℕ) + 1)).card := by
        refine Finset.card_bij (fun a _ ↦ (a : ℕ)) (fun a ha ↦ ?_) (fun a₁ _ a₂ _ h ↦ Fin.ext h)
          (fun r hr ↦ ?_)
        · rw [Finset.mem_Iic, Fin.le_def] at ha
          exact Finset.mem_range.2 (by omega)
        · have hr' : r < (i : ℕ) + 1 := Finset.mem_range.1 hr
          exact ⟨⟨r, by omega⟩, Finset.mem_Iic.2 (Fin.le_def.2 (show r ≤ (i : ℕ) by omega)), rfl⟩
      rw [hcard_range, Finset.card_range]
    omega
  · intro hlt
    by_contra hi
    have hsub : S ⊆ Finset.univ.filter (fun a : Fin n ↦ (a : ℕ) < (i : ℕ)) := by
      intro a ha
      refine Finset.mem_filter.2 ⟨Finset.mem_univ a, ?_⟩
      by_contra hge
      have hle : i ≤ a := Fin.le_def.2 (Nat.le_of_not_lt hge)
      exact hi (hdown hle ha)
    have hcard_filter :
        (Finset.univ.filter (fun a : Fin n ↦ (a : ℕ) < (i : ℕ))).card = (i : ℕ) := by
      have hcard_range :
          (Finset.univ.filter (fun a : Fin n ↦ (a : ℕ) < (i : ℕ))).card =
            (Finset.range (i : ℕ)).card := by
        refine Finset.card_bij (fun a _ ↦ (a : ℕ)) (fun a ha ↦ ?_) (fun a₁ _ a₂ _ h ↦ Fin.ext h)
          (fun r hr ↦ ?_)
        · exact Finset.mem_range.2 (Finset.mem_filter.1 ha).2
        · have hr' : r < (i : ℕ) := Finset.mem_range.1 hr
          exact ⟨⟨r, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hr'⟩, rfl⟩
      rw [hcard_range, Finset.card_range]
    have hcard : S.card ≤ (i : ℕ) := (Finset.card_le_card hsub).trans_eq hcard_filter
    omega

private lemma sum_inv_sqrt_Ico_le (a b : ℕ) (hab : a ≤ b) :
    ∑ i ∈ Finset.Ico a b, 1 / Real.sqrt ((i : ℝ) + 1) ≤ 2 * (Real.sqrt b - Real.sqrt a) := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0
    simp
  | succ b ih =>
    by_cases heq : a = b + 1
    · subst heq
      simp
    · have hab' : a ≤ b := by omega
      rw [Finset.sum_Ico_succ_top hab']
      have hstep : 1 / Real.sqrt ((b : ℝ) + 1) ≤
          2 * (Real.sqrt ((b : ℝ) + 1) - Real.sqrt b) := by
        have hb1 : (0 : ℝ) < (b : ℝ) + 1 := by positivity
        have hs1 : 0 < Real.sqrt ((b : ℝ) + 1) := Real.sqrt_pos.2 hb1
        rw [div_le_iff₀ hs1]
        have hsq : Real.sqrt ((b : ℝ) + 1) * Real.sqrt ((b : ℝ) + 1) = (b : ℝ) + 1 :=
          Real.mul_self_sqrt hb1.le
        have hprod : 2 * (Real.sqrt b * Real.sqrt ((b : ℝ) + 1)) ≤ 2 * (b : ℝ) + 1 := by
          have h1 : Real.sqrt b * Real.sqrt ((b : ℝ) + 1) =
              Real.sqrt ((b : ℝ) * ((b : ℝ) + 1)) :=
            (Real.sqrt_mul (Nat.cast_nonneg b) _).symm
          have h2 : (2 : ℝ) = Real.sqrt 4 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          conv_lhs => rw [h1, h2, ← Real.sqrt_mul (by norm_num)]
          rw [Real.sqrt_le_left (by positivity)]
          nlinarith
        nlinarith
      have ih' := ih hab'
      push_cast
      linarith

/-- **Fixed sign-symmetric alphabet bound**: for `m : ℕ`, a strictly decreasing positive tuple
`c : Fin m → ℝ`, and every `n : ℕ`,
`Real.sqrt (harmonicNum n) * prodCosCovObj n (signSymAlphabet c) ≤ 2 * Real.sqrt (1 + ∑ j : Fin
(m - 1), (c j.castSucc - c j.succ) / (c j.castSucc + c j.succ))`. -/
theorem fixed_sign_symmetric_bound {m : ℕ} {c : Fin m → ℝ}
    (hc_pos : ∀ i : Fin m, 0 < c i) (hc_anti : StrictAnti c) (n : ℕ) :
    Real.sqrt (harmonicNum n) * prodCosCovObj n (signSymAlphabet c) ≤
      2 * Real.sqrt (1 + ∑ j : Fin (m - 1),
        (c ⟨(j : ℕ), by omega⟩ - c ⟨(j : ℕ) + 1, by omega⟩) /
          (c ⟨(j : ℕ), by omega⟩ + c ⟨(j : ℕ) + 1, by omega⟩)) := by
  let S : ℝ := 1 + ∑ j : Fin (m - 1),
    (c ⟨(j : ℕ), by omega⟩ - c ⟨(j : ℕ) + 1, by omega⟩) /
      (c ⟨(j : ℕ), by omega⟩ + c ⟨(j : ℕ) + 1, by omega⟩)
  have hS_ge : 1 ≤ S := by
    refine le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ ?_)
    have hlt : c ⟨(j : ℕ) + 1, by omega⟩ < c ⟨(j : ℕ), by omega⟩ :=
      hc_anti (Fin.mk_lt_mk.2 (Nat.lt_succ_self j.1))
    exact div_nonneg (sub_nonneg.2 hlt.le) (add_pos (hc_pos _) (hc_pos _)).le
  let B : ℝ := 2 * Real.sqrt S
  have hB_pos : 0 < B := mul_pos two_pos (Real.sqrt_pos.2 (lt_of_lt_of_le one_pos hS_ge))
  rcases n with _ | n'
  · simp only [harmonicNum_zero, Real.sqrt_zero, zero_mul]
    exact hB_pos.le
  let n := n' + 1
  have hn : 1 ≤ n := Nat.succ_pos n'
  have hH_pos : 0 < harmonicNum n := harmonicNum_pos hn
  have hsqrtH_pos : 0 < Real.sqrt (harmonicNum n) := Real.sqrt_pos.2 hH_pos
  rcases m with _ | m'
  · have hA_eq : signSymAlphabet c = ({0} : Finset ℝ) := by
      ext x
      rw [mem_signSymAlphabet, Finset.mem_singleton]
      simp [IsEmpty.exists_iff]
    have hcos_neg : prodCosCovObj n (signSymAlphabet c) ≤ 0 := by
      have hemp : prodDirSet n (signSymAlphabet c) = ∅ := by
        ext u
        rw [mem_prodDirSet]
        simp only [Set.mem_empty_iff_false, iff_false, not_exists, not_and]
        intro x hxA hx0 _
        apply hx0
        ext i
        have hxi := hxA i
        rw [hA_eq, Finset.mem_singleton] at hxi
        exact hxi
      have hu0 : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := harmonicWitness n hn
      have hle := prodCosCovObj_le_sphericalMaxInner (signSymAlphabet c) hu0
      have hcs : sSup (insert (-1 : ℝ) ((fun c_1 : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          ⟪(hu0 : EuclideanSpace ℝ (Fin n)), (c_1 : EuclideanSpace ℝ (Fin n))⟫_ℝ) '' ∅)) = -1 := by
        simp
      rw [hemp, InnerProductGeometry.sphericalMaxInner_def, hcs] at hle
      linarith
    exact (mul_nonpos_of_nonneg_of_nonpos hsqrtH_pos.le hcos_neg).trans hB_pos.le
  let m := m' + 1
  have hm : 1 ≤ m := Nat.succ_pos m'
  have hwitness := prodCosCovObj_le_sphericalMaxInner (signSymAlphabet c) (harmonicWitness n hn)
  have hmax_le :
      InnerProductGeometry.sphericalMaxInner (prodDirSet n (signSymAlphabet c))
        (harmonicWitness n hn) ≤ B / Real.sqrt (harmonicNum n) := by
    rw [sphericalMaxInner_prodDirSet_le_iff (signSymAlphabet c) (harmonicWitness n hn)
      (by linarith [div_nonneg hB_pos.le hsqrtH_pos.le])]
    intro x hxA hx0
    let y : Fin n → ℝ := fun i ↦ max (x i) 0
    let yVec : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 y
    have hy_nn : ∀ i : Fin n, 0 ≤ y i := fun i ↦ le_max_right _ _
    have hy_val : ∀ i : Fin n, y i = 0 ∨ ∃ j : Fin m, y i = c j := by
      intro i
      rcases (mem_signSymAlphabet c (x i)).1 (hxA i) with h0 | ⟨j, hj⟩ | ⟨j, hj⟩
      · left; simp [y, h0]
      · right; refine ⟨j, ?_⟩; dsimp only [y]; rw [← hj, max_eq_left (hc_pos j).le]
      · left; dsimp only [y]; rw [← hj, max_eq_right (neg_nonpos.2 (hc_pos j).le)]
    have hy_norm : ‖yVec‖ ≤ ‖x‖ := by
      have hsq : ‖yVec‖ ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        change |y i| ^ 2 ≤ |x i| ^ 2
        rw [abs_of_nonneg (hy_nn i)]
        rcases le_total 0 (x i) with hx | hx
        · dsimp only [y]; rw [max_eq_left hx, abs_of_nonneg hx]
        · dsimp only [y]; rw [max_eq_right hx]; simp [sq_nonneg]
      exact le_of_sq_le_sq hsq (norm_nonneg x)
    have hinner_xy :
        ⟪(harmonicWitness n hn : EuclideanSpace ℝ (Fin n)), x⟫_ℝ ≤
          ⟪(harmonicWitness n hn : EuclideanSpace ℝ (Fin n)), yVec⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, dotProduct]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      change x i * (harmonicWitness n hn : EuclideanSpace ℝ (Fin n)) i ≤
        y i * (harmonicWitness n hn : EuclideanSpace ℝ (Fin n)) i
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (harmonicWitness_pos n hn i).le
    by_cases hy0 : yVec = 0
    · rw [hy0, inner_zero_right] at hinner_xy
      exact (div_nonpos_of_nonpos_of_nonneg hinner_xy (norm_nonneg x)).trans
        (div_nonneg hB_pos.le hsqrtH_pos.le)
    · have hy_norm_pos : 0 < ‖yVec‖ := norm_pos_iff.2 hy0
      have hx_norm_pos : 0 < ‖x‖ := norm_pos_iff.2 hx0
      by_cases hinner_neg : ⟪(harmonicWitness n hn : EuclideanSpace ℝ (Fin n)), x⟫_ℝ ≤ 0
      · exact (div_nonpos_of_nonpos_of_nonneg hinner_neg hx_norm_pos.le).trans
          (div_nonneg hB_pos.le hsqrtH_pos.le)
      have hinner_pos : 0 < ⟪(harmonicWitness n hn : EuclideanSpace ℝ (Fin n)), x⟫_ℝ :=
        lt_of_not_ge hinner_neg
      let z : Fin n → ℝ := sortDescVec y
      let zVec : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 z
      have hz_anti : Antitone z := sortDescVec_antitone y
      have hz_norm_eq : ‖zVec‖ = ‖yVec‖ := norm_sortDescVec y
      have hz_val : ∀ i : Fin n, z i = 0 ∨ ∃ j : Fin m, z i = c j :=
        fun i ↦ hy_val (Tuple.sortDesc y i)
      have hrearr :
          ⟪(harmonicWitness n hn : EuclideanSpace ℝ (Fin n)), yVec⟫_ℝ ≤
            ⟪(harmonicWitness n hn : EuclideanSpace ℝ (Fin n)), zVec⟫_ℝ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
          dotProduct, dotProduct]
        simp only [star_trivial]
        have h1 : ∑ i : Fin n, (yVec : Fin n → ℝ) i *
            (harmonicWitness n hn : EuclideanSpace ℝ (Fin n)) i =
            ∑ i : Fin n, (harmonicWitness n hn : EuclideanSpace ℝ (Fin n)) i * y i :=
          Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
        have h2 : ∑ i : Fin n, (zVec : Fin n → ℝ) i *
            (harmonicWitness n hn : EuclideanSpace ℝ (Fin n)) i =
            ∑ i : Fin n, (harmonicWitness n hn : EuclideanSpace ℝ (Fin n)) i * z i :=
          Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
        rw [h1, h2]
        exact rearrangement_antitone_le (harmonicWitness_antitone n hn) y
      let kSet : Fin m → Finset (Fin n) := fun j ↦ Finset.univ.filter (fun i : Fin n ↦ c j ≤ z i)
      let kCurr : Fin m → ℕ := fun j ↦ (kSet j).card
      let kPrev : Fin m → ℕ := fun j ↦
        if hj : (j : ℕ) = 0 then 0 else kCurr ⟨(j : ℕ) - 1, by omega⟩
      have hkSet_down : ∀ j : Fin m, ∀ {a b : Fin n}, a ≤ b → b ∈ kSet j → a ∈ kSet j := by
        intro j a b hab hb
        rw [Finset.mem_filter] at hb ⊢
        exact ⟨Finset.mem_univ a, hb.2.trans (hz_anti hab)⟩
      have hkCurr_le_n : ∀ j : Fin m, kCurr j ≤ n := fun j ↦
        (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
      have hkCurr_mono : Monotone kCurr := by
        intro j₁ j₂ hj
        refine Finset.card_le_card fun i hi ↦ ?_
        rw [Finset.mem_filter] at hi ⊢
        exact ⟨Finset.mem_univ i, (hc_anti.antitone hj).trans hi.2⟩
      have hkPrev_le_kCurr : ∀ j : Fin m, kPrev j ≤ kCurr j := by
        intro j
        dsimp only [kPrev]
        split_ifs with hj
        · exact Nat.zero_le _
        · exact hkCurr_mono (Fin.le_def.2 (Nat.sub_le (j : ℕ) 1))
      have hz_eq_iff : ∀ i : Fin n, ∀ j : Fin m,
          z i = c j ↔ kPrev j ≤ (i : ℕ) ∧ (i : ℕ) < kCurr j := by
        intro i j
        have hi_lt := downward_closed_mem_iff_lt_card (kSet j) (hkSet_down j) i
        rw [Finset.mem_filter] at hi_lt
        dsimp only [kPrev]
        split_ifs with hj
        · constructor
          · intro hzi
            refine ⟨Nat.zero_le _, hi_lt.1 ⟨Finset.mem_univ i, le_of_eq hzi.symm⟩⟩
          · rintro ⟨_, hlt⟩
            have hle : c j ≤ z i := (hi_lt.2 hlt).2
            rcases hz_val i with hz0 | ⟨j', hj'⟩
            · linarith [hc_pos j]
            · have hcj' : c j ≤ c j' := hj' ▸ hle
              have hj'0 : j' = j := by
                by_contra hne
                have hlt' : j < j' := lt_of_le_of_ne
                  (Fin.le_def.2 (by rw [hj]; exact Nat.zero_le _)) (Ne.symm hne)
                have := hc_anti hlt'
                linarith
              rw [hj', hj'0]
        · let j' : Fin m := ⟨(j : ℕ) - 1, by omega⟩
          have hj'_val : (j' : ℕ) = (j : ℕ) - 1 := rfl
          have hi_lt' := downward_closed_mem_iff_lt_card (kSet j') (hkSet_down j') i
          rw [Finset.mem_filter] at hi_lt'
          have hj'_lt : j' < j := Fin.lt_def.2 (by omega)
          constructor
          · intro hzi
            have hnot : ¬ c j' ≤ z i := by
              have := hc_anti hj'_lt
              linarith
            have hge : kCurr j' ≤ (i : ℕ) := by
              by_contra hlt'
              exact hnot (hi_lt'.2 (lt_of_not_ge hlt')).2
            exact ⟨hge, hi_lt.1 ⟨Finset.mem_univ i, le_of_eq hzi.symm⟩⟩
          · rintro ⟨hge, hlt⟩
            have hle : c j ≤ z i := (hi_lt.2 hlt).2
            have hlt_prev : z i < c j' := by
              by_contra hle'
              have hlt' : (i : ℕ) < kCurr j' :=
                hi_lt'.1 ⟨Finset.mem_univ i, not_lt.1 hle'⟩
              have hge' : kCurr j' ≤ (i : ℕ) := hge
              omega
            rcases hz_val i with hz0 | ⟨j'', hj''⟩
            · linarith [hc_pos j]
            · have hj''_eq : j'' = j := by
                by_contra hne
                rcases lt_or_gt_of_ne hne with h | h
                · have hle_j' : j'' ≤ j' := Fin.le_def.2 (by
                    have := Fin.lt_def.1 h; omega)
                  have := hc_anti.antitone hle_j'
                  linarith
                · have := hc_anti h
                  linarith
              rw [hj'', hj''_eq]
      let d : Fin m → ℝ := fun j ↦ Real.sqrt (kCurr j) - Real.sqrt (kPrev j)
      have hd_nn : ∀ j : Fin m, 0 ≤ d j := fun j ↦
        sub_nonneg.2 (Real.sqrt_le_sqrt (Nat.cast_le.2 (hkPrev_le_kCurr j)))
      have hd_eq : ∀ j : Fin m, d j =
          if hj : 0 < (j : ℕ) then
            Real.sqrt (kCurr j) - Real.sqrt (kCurr ⟨(j : ℕ) - 1, by omega⟩)
          else Real.sqrt (kCurr j) := by
        intro j
        dsimp only [d, kPrev]
        split_ifs with hj1 hj2
        · exfalso; omega
        · simp
        · rfl
        · exfalso; omega
      have hsum_d_le : ∀ k : Fin m,
          (∑ j : Fin m, if j ≤ k then d j else 0) = Real.sqrt (kCurr k) := by
        intro k
        simp_rw [hd_eq]
        exact sum_Iic_telescope (fun j ↦ Real.sqrt (kCurr j)) k
      have hk_diff_eq : ∀ j : Fin m, (kCurr j : ℝ) - (kPrev j : ℝ) =
          if hj : 0 < (j : ℕ) then
            (kCurr j : ℝ) - (kCurr ⟨(j : ℕ) - 1, by omega⟩ : ℝ)
          else (kCurr j : ℝ) := by
        intro j
        dsimp only [kPrev]
        split_ifs with hj1 hj2
        · exfalso; omega
        · simp
        · rfl
        · exfalso; omega
      have hQ_norm_sq : d ⬝ᵥ (stepQuadMatrix c *ᵥ d) = ‖zVec‖ ^ 2 := by
        rw [dotProduct_stepQuadMatrix_mulVec]
        simp_rw [hsum_d_le, Real.sq_sqrt (Nat.cast_nonneg _)]
        have hpart_sum : ∀ i : Fin n,
            z i ^ 2 = ∑ j : Fin m,
              if kPrev j ≤ (i : ℕ) ∧ (i : ℕ) < kCurr j then (c j) ^ 2 else 0 := by
          intro i
          rcases hz_val i with hz0 | ⟨j, hj⟩
          · rw [hz0, zero_pow two_ne_zero]
            symm
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            have hnot : ¬ (kPrev j ≤ (i : ℕ) ∧ (i : ℕ) < kCurr j) := fun h ↦ by
              have heq := (hz_eq_iff i j).2 h
              linarith [hc_pos j]
            simp [hnot]
          · rw [hj]
            symm
            refine (Finset.sum_eq_single j (fun j' _ hj'j ↦ ?_)
              (fun h ↦ False.elim (h (Finset.mem_univ j)))).trans ?_
            · have hnot : ¬ (kPrev j' ≤ (i : ℕ) ∧ (i : ℕ) < kCurr j') := fun h ↦ by
                have heq := (hz_eq_iff i j').2 h
                have hne : c j ≠ c j' := hc_anti.injective.ne hj'j.symm
                exact hne (hj.symm.trans heq)
              simp [hnot]
            · simp [(hz_eq_iff i j).1 hj]
        rw [EuclideanSpace.norm_sq_eq]
        have hnorm_sum : (∑ i : Fin n, ‖zVec i‖ ^ 2) =
            ∑ j : Fin m, (c j) ^ 2 * ((kCurr j : ℝ) - (kPrev j : ℝ)) := by
          have hnorm_pt : ∀ i : Fin n, ‖zVec i‖ ^ 2 = z i ^ 2 := fun i ↦ by
            change |z i| ^ 2 = z i ^ 2
            exact sq_abs _
          simp_rw [hnorm_pt, hpart_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Fin.sum_univ_eq_sum_range (fun r : ℕ ↦
            if kPrev j ≤ r ∧ r < kCurr j then (c j) ^ 2 else 0) n]
          have hIco :
              (∑ r ∈ Finset.range n, if kPrev j ≤ r ∧ r < kCurr j then (c j) ^ 2 else 0) =
                ∑ _r ∈ Finset.Ico (kPrev j) (kCurr j), (c j) ^ 2 := by
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext r
            rw [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
            have := hkCurr_le_n j
            omega
          rw [hIco, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_comm,
            Nat.cast_sub (hkPrev_le_kCurr j)]
        rw [hnorm_sum]
        have hstep_sum :
            ∑ j : Fin m, (c j) ^ 2 * ((kCurr j : ℝ) - (kPrev j : ℝ)) =
              ∑ k : Fin m, stepWeight c k * (kCurr k : ℝ) := by
          have hsq_swap :
              ∑ j : Fin m, (c j) ^ 2 * ((kCurr j : ℝ) - (kPrev j : ℝ)) =
                ∑ j : Fin m, ∑ k : Fin m,
                  if j ≤ k then stepWeight c k * ((kCurr j : ℝ) - (kPrev j : ℝ)) else 0 := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [sq_eq_sum_stepWeight_tail c j, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            split_ifs <;> ring
          rw [hsq_swap, Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have htele :
              (∑ j : Fin m, if j ≤ k then stepWeight c k * ((kCurr j : ℝ) - (kPrev j : ℝ))
                else 0) =
                stepWeight c k * ∑ j : Fin m,
                  if j ≤ k then ((kCurr j : ℝ) - (kPrev j : ℝ)) else 0 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            split_ifs <;> ring
          rw [htele]
          congr 1
          simp_rw [hk_diff_eq]
          exact sum_Iic_telescope (fun j ↦ (kCurr j : ℝ)) k
        exact hstep_sum.symm
      have hinner_z :
          Real.sqrt (harmonicNum n) *
              ⟪(harmonicWitness n hn : EuclideanSpace ℝ (Fin n)), zVec⟫_ℝ ≤
            2 * (c ⬝ᵥ d) := by
        have hdot :
            Real.sqrt (harmonicNum n) *
                ⟪(harmonicWitness n hn : EuclideanSpace ℝ (Fin n)), zVec⟫_ℝ =
              ∑ i : Fin n, z i * (1 / Real.sqrt (((i : ℕ) + 1 : ℝ))) := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [star_trivial]
          change Real.sqrt (harmonicNum n) *
              (z i * (1 / Real.sqrt (((i : ℕ) + 1 : ℝ) * harmonicNum n))) =
            z i * (1 / Real.sqrt (((i : ℕ) + 1 : ℝ)))
          rw [Real.sqrt_mul (by positivity)]
          field_simp [hsqrtH_pos.ne']
        have hpart_z : ∀ i : Fin n,
            z i * (1 / Real.sqrt (((i : ℕ) + 1 : ℝ))) =
              ∑ j : Fin m, if kPrev j ≤ (i : ℕ) ∧ (i : ℕ) < kCurr j then
                c j * (1 / Real.sqrt (((i : ℕ) + 1 : ℝ))) else 0 := by
          intro i
          rcases hz_val i with hz0 | ⟨j, hj⟩
          · rw [hz0, zero_mul]
            symm
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            have hnot : ¬ (kPrev j ≤ (i : ℕ) ∧ (i : ℕ) < kCurr j) := fun h ↦ by
              have heq := (hz_eq_iff i j).2 h
              linarith [hc_pos j]
            simp [hnot]
          · rw [hj]
            symm
            refine (Finset.sum_eq_single j (fun j' _ hj'j ↦ ?_)
              (fun h ↦ False.elim (h (Finset.mem_univ j)))).trans ?_
            · have hnot : ¬ (kPrev j' ≤ (i : ℕ) ∧ (i : ℕ) < kCurr j') := fun h ↦ by
                have heq := (hz_eq_iff i j').2 h
                have hne : c j ≠ c j' := hc_anti.injective.ne hj'j.symm
                exact hne (hj.symm.trans heq)
              simp [hnot]
            · simp [(hz_eq_iff i j).1 hj]
        rw [hdot]
        simp_rw [hpart_z]
        rw [Finset.sum_comm, dotProduct, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hblock :
            (∑ i : Fin n, if kPrev j ≤ (i : ℕ) ∧ (i : ℕ) < kCurr j then
              c j * (1 / Real.sqrt (((i : ℕ) + 1 : ℝ))) else 0) =
            c j * ∑ r ∈ Finset.Ico (kPrev j) (kCurr j),
              1 / Real.sqrt ((r : ℝ) + 1) := by
          rw [Fin.sum_univ_eq_sum_range (fun r : ℕ ↦
            if kPrev j ≤ r ∧ r < kCurr j then c j * (1 / Real.sqrt ((r : ℝ) + 1)) else 0) n,
            ← Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext r
          rw [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
          have := hkCurr_le_n j
          omega
        rw [hblock]
        have hsum_le := sum_inv_sqrt_Ico_le (kPrev j) (kCurr j) (hkPrev_le_kCurr j)
        calc c j * ∑ r ∈ Finset.Ico (kPrev j) (kCurr j), 1 / Real.sqrt ((r : ℝ) + 1)
            ≤ c j * (2 * d j) := mul_le_mul_of_nonneg_left hsum_le (hc_pos j).le
          _ = 2 * (c j * d j) := by ring
      have hcd_nn : 0 ≤ c ⬝ᵥ d :=
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (hc_pos j).le (hd_nn j)
      have hcs := stepQuadMatrix_cauchy_schwarz hm hc_pos hc_anti d
      rw [stepQuadMatrix_inv_mulVec_self_dotProduct hm hc_pos hc_anti, hQ_norm_sq] at hcs
      have hbound_z :
          Real.sqrt (harmonicNum n) *
              ⟪(harmonicWitness n hn : EuclideanSpace ℝ (Fin n)), zVec⟫_ℝ ≤
            B * ‖zVec‖ := by
        have hsq : (2 * (c ⬝ᵥ d)) ^ 2 ≤ (B * ‖zVec‖) ^ 2 := by
          dsimp only [B, S]
          calc (2 * (c ⬝ᵥ d)) ^ 2
              = 4 * (c ⬝ᵥ d) ^ 2 := by ring
            _ ≤ 4 * ((1 + ∑ j : Fin (m - 1),
                  (c ⟨(j : ℕ), by omega⟩ - c ⟨(j : ℕ) + 1, by omega⟩) /
                    (c ⟨(j : ℕ), by omega⟩ + c ⟨(j : ℕ) + 1, by omega⟩)) * ‖zVec‖ ^ 2) :=
                mul_le_mul_of_nonneg_left hcs (by norm_num)
            _ = (2 * Real.sqrt (1 + ∑ j : Fin (m - 1),
                  (c ⟨(j : ℕ), by omega⟩ - c ⟨(j : ℕ) + 1, by omega⟩) /
                    (c ⟨(j : ℕ), by omega⟩ + c ⟨(j : ℕ) + 1, by omega⟩)) * ‖zVec‖) ^ 2 := by
                rw [mul_pow, mul_pow, Real.sq_sqrt (le_trans zero_le_one hS_ge)]
                ring
        have hle_prod := le_of_sq_le_sq hsq (mul_nonneg hB_pos.le (norm_nonneg zVec))
        exact hinner_z.trans hle_prod
      have hz_norm_pos : 0 < ‖zVec‖ := by linarith
      calc ⟪(harmonicWitness n hn : EuclideanSpace ℝ (Fin n)), x⟫_ℝ / ‖x‖
          ≤ ⟪(harmonicWitness n hn : EuclideanSpace ℝ (Fin n)), yVec⟫_ℝ / ‖x‖ :=
            div_le_div_of_nonneg_right hinner_xy hx_norm_pos.le
        _ ≤ ⟪(harmonicWitness n hn : EuclideanSpace ℝ (Fin n)), zVec⟫_ℝ / ‖x‖ :=
            div_le_div_of_nonneg_right hrearr hx_norm_pos.le
        _ ≤ ⟪(harmonicWitness n hn : EuclideanSpace ℝ (Fin n)), zVec⟫_ℝ / ‖zVec‖ := by
            have hnn : 0 ≤ ⟪(harmonicWitness n hn : EuclideanSpace ℝ (Fin n)), zVec⟫_ℝ :=
              hinner_pos.le.trans (hinner_xy.trans hrearr)
            refine div_le_div_of_nonneg_left hnn hz_norm_pos ?_
            linarith [hy_norm, hz_norm_eq]
        _ ≤ B / Real.sqrt (harmonicNum n) := by
            rw [div_le_div_iff₀ hz_norm_pos hsqrtH_pos]
            linarith [hbound_z]
  calc Real.sqrt (harmonicNum n) * prodCosCovObj n (signSymAlphabet c)
      ≤ Real.sqrt (harmonicNum n) *
          InnerProductGeometry.sphericalMaxInner (prodDirSet n (signSymAlphabet c))
            (harmonicWitness n hn) :=
        mul_le_mul_of_nonneg_left hwitness hsqrtH_pos.le
    _ ≤ Real.sqrt (harmonicNum n) * (B / Real.sqrt (harmonicNum n)) :=
        mul_le_mul_of_nonneg_left hmax_le hsqrtH_pos.le
    _ = B := mul_div_cancel₀ B hsqrtH_pos.ne'

end FixedSignSymmetric

/-! ### 3. Floating-Point Normalized Obstruction -/

section FloatingPointObstruction

/-- For every `e ≥ 1` and `t : ℕ`, `1` belongs to `fpPosAlphabet e t`. -/
theorem one_mem_fpPosAlphabet {e : ℕ} (he : 1 ≤ e) (t : ℕ) :
    (1 : ℝ) ∈ fpPosAlphabet e t := by
  rw [mem_fpPosAlphabet]
  by_cases ht : t = 0
  · subst ht
    refine Or.inr ⟨0, by simp, 0, ?_, by simp⟩
    have h2e : 2 ≤ 2 ^ e := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right two_pos he)
    omega
  · refine Or.inl ⟨1, Finset.mem_Icc.2 ⟨le_rfl, ?_⟩, Nat.cast_one⟩
    have h2t : 2 ≤ 2 ^ t := le_trans (by decide : 2 ≤ 2 ^ 1)
      (Nat.pow_le_pow_right two_pos (Nat.pos_of_ne_zero ht))
    omega

/-- For `n ≥ 1` and `b ≥ 2`, `0 ≤ Real.cos (fpBestCovObj n b)`. -/
theorem zero_le_cos_fpBestCovObj {n b : ℕ} (hn : 1 ≤ n) (hb : 2 ≤ b) :
    0 ≤ Real.cos (fpBestCovObj n b) := by
  rw [cos_fpBestCovObj_eq_sup' hn hb]
  have hmem : 1 ∈ Finset.Icc 1 (b - 1) := Finset.mem_Icc.2 ⟨le_rfl, by omega⟩
  refine le_trans ?_ (Finset.le_sup' (fun e ↦ prodCosCovObj n (fpAlphabet e (b - 1 - e))) hmem)
  rw [← cos_prodCovObj_eq_prodCosCovObj hn (fpAlphabet 1 (b - 1 - 1))]
  refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩
  · linarith [prodCovObj_nonneg hn (fpAlphabet 1 (b - 1 - 1)), Real.pi_pos]
  · refine prodCovObj_le_pi_div_two_of_pos_neg hn ⟨1, ?_, zero_lt_one⟩ ⟨-1, ?_, by norm_num⟩
    · exact mem_fpAlphabet_of_mem_fpPosAlphabet (one_mem_fpPosAlphabet le_rfl _)
    · exact neg_mem_fpAlphabet
        (mem_fpAlphabet_of_mem_fpPosAlphabet (one_mem_fpPosAlphabet le_rfl _))

/-- **Pointwise floating-point normalized obstruction**: for every `b ≥ 2` and every `n : ℕ`,
`Real.sqrt (harmonicNum n) * Real.cos (fpBestCovObj n b) ≤ 2 * Real.sqrt (((2 : ℝ) ^ (b - 1) + 1) /
3)`. -/
theorem sqrt_harmonicNum_mul_cos_fpBestCovObj_le {n b : ℕ} (hb : 2 ≤ b) :
    Real.sqrt (harmonicNum n) * Real.cos (fpBestCovObj n b) ≤
      2 * Real.sqrt (((2 : ℝ) ^ (b - 1) + 1) / 3) := by
  have hrhs_nn : 0 ≤ 2 * Real.sqrt (((2 : ℝ) ^ (b - 1) + 1) / 3) := by positivity
  rcases n with _ | n'
  · simp only [harmonicNum_zero, Real.sqrt_zero, zero_mul]
    exact hrhs_nn
  let n := n' + 1
  have hn : 1 ≤ n := Nat.succ_pos n'
  have hsqrtH_pos : 0 < Real.sqrt (harmonicNum n) := Real.sqrt_pos.2 (harmonicNum_pos hn)
  have hcos_le : Real.cos (fpBestCovObj n b) ≤
      (2 * Real.sqrt (((2 : ℝ) ^ (b - 1) + 1) / 3)) / Real.sqrt (harmonicNum n) := by
    refine cos_fpBestCovObj_le_of_forall hn hb fun e t he het ↦ ?_
    have het_sub : e + t = b - 1 := by omega
    let m : ℕ := (fpPosAlphabet e t).card
    have hm_eq : m = 2 ^ (b - 1) - 1 := by
      dsimp only [m]
      rw [fpPosAlphabet_card he t, het_sub]
    have h2pow : 2 ≤ 2 ^ (b - 1) :=
      le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right two_pos (by omega))
    have hm_pos : 1 ≤ m := by omega
    let a : Fin m ↪o ℝ := (fpPosAlphabet e t).orderEmbOfFin rfl
    let c : Fin m → ℝ := fun j ↦ a ⟨m - 1 - (j : ℕ), by omega⟩
    have hc_pos : ∀ j : Fin m, 0 < c j := fun j ↦
      fpPosAlphabet_pos (Finset.orderEmbOfFin_mem (fpPosAlphabet e t) rfl _)
    have hc_anti : StrictAnti c := by
      intro i j hij
      refine a.strictMono (Fin.mk_lt_mk.2 ?_)
      have h1 : (i : ℕ) < (j : ℕ) := hij
      omega
    have hA_eq : signSymAlphabet c = fpAlphabet e t := by
      ext x
      rw [mem_signSymAlphabet, mem_fpAlphabet]
      have hmem_iff : ∀ y : ℝ, (∃ j : Fin m, c j = y) ↔ y ∈ fpPosAlphabet e t := by
        intro y
        constructor
        · rintro ⟨j, rfl⟩
          exact Finset.orderEmbOfFin_mem (fpPosAlphabet e t) rfl _
        · intro hy
          obtain ⟨k, hk⟩ := (Finset.mem_coe.symm.trans
            (Finset.range_orderEmbOfFin (fpPosAlphabet e t) rfl ▸ Set.mem_range)).1 hy
          have hk_lt : (k : ℕ) < m := k.isLt
          refine ⟨⟨m - 1 - (k : ℕ), by omega⟩, ?_⟩
          dsimp only [c]
          have hidx : (⟨m - 1 - (m - 1 - (k : ℕ)), by omega⟩ : Fin m) = k :=
            Fin.ext (show m - 1 - (m - 1 - (k : ℕ)) = (k : ℕ) by omega)
          rw [hidx, hk]
      have hneg_iff : (∃ j : Fin m, -c j = x) ↔ -x ∈ fpPosAlphabet e t := by
        rw [← hmem_iff (-x)]
        constructor <;> rintro ⟨j, hj⟩ <;> exact ⟨j, by linarith⟩
      rw [hmem_iff x, hneg_iff]
    have hterm_le : ∀ j : Fin (m - 1),
        (c ⟨(j : ℕ), by omega⟩ - c ⟨(j : ℕ) + 1, by omega⟩) /
          (c ⟨(j : ℕ), by omega⟩ + c ⟨(j : ℕ) + 1, by omega⟩) ≤ (1 : ℝ) / 3 := by
      intro j
      let r : ℕ := m - 2 - (j : ℕ)
      have hr : r + 1 < (fpPosAlphabet e t).card := by
        change r + 1 < m
        omega
      have hdiv := fpPosAlphabet_div_le_two e t r hr
      have hcj0 : c ⟨(j : ℕ), by omega⟩ =
          (fpPosAlphabet e t).orderEmbOfFin rfl ⟨r + 1, hr⟩ := by
        dsimp only [c, a]
        congr 1
        ext
        dsimp only [r]
        omega
      have hcj1 : c ⟨(j : ℕ) + 1, by omega⟩ =
          (fpPosAlphabet e t).orderEmbOfFin rfl ⟨r, Nat.lt_of_succ_lt hr⟩ := by
        dsimp only [c, a]
        congr 1
        ext
        dsimp only [r]
        omega
      rw [hcj0, hcj1]
      set u0 := (fpPosAlphabet e t).orderEmbOfFin rfl ⟨r + 1, hr⟩
      set u1 := (fpPosAlphabet e t).orderEmbOfFin rfl ⟨r, Nat.lt_of_succ_lt hr⟩
      have hu1 : 0 < u1 := fpPosAlphabet_pos (Finset.orderEmbOfFin_mem (fpPosAlphabet e t) rfl _)
      have hu0 : 0 < u0 := fpPosAlphabet_pos (Finset.orderEmbOfFin_mem (fpPosAlphabet e t) rfl _)
      have hratio : u0 ≤ 2 * u1 := (div_le_iff₀ hu1).1 hdiv
      rw [div_le_div_iff₀ (add_pos hu0 hu1) (by norm_num)]
      linarith
    have hsum_le :
        1 + ∑ j : Fin (m - 1),
          (c ⟨(j : ℕ), by omega⟩ - c ⟨(j : ℕ) + 1, by omega⟩) /
            (c ⟨(j : ℕ), by omega⟩ + c ⟨(j : ℕ) + 1, by omega⟩) ≤
          ((2 : ℝ) ^ (b - 1) + 1) / 3 := by
      have hsum : ∑ j : Fin (m - 1),
          (c ⟨(j : ℕ), by omega⟩ - c ⟨(j : ℕ) + 1, by omega⟩) /
            (c ⟨(j : ℕ), by omega⟩ + c ⟨(j : ℕ) + 1, by omega⟩) ≤
          ((m - 1 : ℕ) : ℝ) * ((1 : ℝ) / 3) := by
        calc ∑ j : Fin (m - 1),
              (c ⟨(j : ℕ), by omega⟩ - c ⟨(j : ℕ) + 1, by omega⟩) /
                (c ⟨(j : ℕ), by omega⟩ + c ⟨(j : ℕ) + 1, by omega⟩)
            ≤ ∑ _j : Fin (m - 1), ((1 : ℝ) / 3) := Finset.sum_le_sum fun j _ ↦ hterm_le j
          _ = ((m - 1 : ℕ) : ℝ) * ((1 : ℝ) / 3) := by simp
      have hm_real : ((m - 1 : ℕ) : ℝ) = (2 : ℝ) ^ (b - 1) - 2 := by
        have hsub : m - 1 = 2 ^ (b - 1) - 2 := by omega
        rw [hsub, Nat.cast_sub h2pow]
        norm_num
      rw [hm_real] at hsum
      linarith
    have hfixed := fixed_sign_symmetric_bound hc_pos hc_anti n
    rw [hA_eq] at hfixed
    have hbound :
        Real.sqrt (harmonicNum n) * prodCosCovObj n (fpAlphabet e t) ≤
          2 * Real.sqrt (((2 : ℝ) ^ (b - 1) + 1) / 3) :=
      hfixed.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsum_le) (by norm_num))
    exact (le_div_iff₀ hsqrtH_pos).2 (by linarith)
  change Real.sqrt (harmonicNum n) * Real.cos (fpBestCovObj n b) ≤
    2 * Real.sqrt (((2 : ℝ) ^ (b - 1) + 1) / 3)
  rw [mul_comm]
  exact (le_div_iff₀ hsqrtH_pos).1 hcos_le

/-- **Floating-point normalized obstruction**: for every bit-width `b ≥ 2`,
`Filter.limsup (fun n ↦ Real.sqrt (harmonicNum n) * Real.cos (fpBestCovObj n b)) Filter.atTop ≤
2 * Real.sqrt (((2 : ℝ) ^ (b - 1) + 1) / 3)`. -/
theorem limsup_sqrt_harmonicNum_mul_cos_fpBestCovObj_le {b : ℕ} (hb : 2 ≤ b) :
    Filter.limsup (fun n ↦ Real.sqrt (harmonicNum n) * Real.cos (fpBestCovObj n b))
        Filter.atTop ≤
      2 * Real.sqrt (((2 : ℝ) ^ (b - 1) + 1) / 3) := by
  refine Filter.limsup_le_of_le ?_ ?_
  · refine ⟨0, fun a ha ↦ ?_⟩
    have hev_nn : ∀ᶠ n : ℕ in Filter.atTop,
        0 ≤ Real.sqrt (harmonicNum n) * Real.cos (fpBestCovObj n b) := by
      refine Filter.eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩
      exact mul_nonneg (Real.sqrt_nonneg _) (zero_le_cos_fpBestCovObj hn hb)
    obtain ⟨n, hn1, hn2⟩ := (hev_nn.and (Filter.eventually_map.1 ha)).exists
    exact hn1.trans hn2
  · exact Filter.eventually_atTop.2 ⟨0, fun n _ ↦ sqrt_harmonicNum_mul_cos_fpBestCovObj_le hb⟩

end FloatingPointObstruction

end Papers.arxiv_2605_07662

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Schmitz, Hannes Gernandt, Maria C.
   Honecker, Karl Worthmann, "Data informativity for feedback rectification of switched linear
   systems", arXiv:2607.19578, https://arxiv.org/abs/2607.19578. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_19578.Defs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Tactic.FinCases

/-!
# Moore's Eigenstructure Assignment and Model-Based Feedback Rectification

Formalization of Section 2.2 of Schmitz, Gernandt, Honecker, and Worthmann,
*Data informativity for feedback rectification of switched linear systems* (`arXiv:2607.19578v2`),
covering Moore's theorem (`thm:moore`), the explicit real feedback construction
(`rem:real_feedback`), model-based feedback rectifiability (`prop:rect`), and counterexamples
clarifying quantifier scope and witness realness in `thm:moore` and `eq:F_explicit_with_inverse`.

All theorems are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2607_19578

open Matrix

/-! ### Private linear-algebra and complex-conjugation helpers -/

section PrivateHelpers

variable {n m : ℕ}

private lemma map_star_mul {a b c : ℕ} (M : Matrix (Fin a) (Fin b) ℂ)
    (N : Matrix (Fin b) (Fin c) ℂ) :
    (M * N).map (starRingEnd ℂ) = M.map (starRingEnd ℂ) * N.map (starRingEnd ℂ) := by
  ext r k; simp [Matrix.mul_apply, map_sum, map_mul]

private lemma map_ofReal_mul {a b c : ℕ} (M : Matrix (Fin a) (Fin b) ℝ)
    (N : Matrix (Fin b) (Fin c) ℝ) :
    (M * N).map Complex.ofReal = M.map Complex.ofReal * N.map Complex.ofReal := by
  ext r k; simp [Matrix.mul_apply]

private lemma map_ofReal_add {a b : ℕ} (M N : Matrix (Fin a) (Fin b) ℝ) :
    (M + N).map Complex.ofReal = M.map Complex.ofReal + N.map Complex.ofReal := by
  ext r k; simp

private lemma map_ofReal_neg {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) :
    (-M).map Complex.ofReal = -(M.map Complex.ofReal) := by
  ext r k; simp

private lemma map_ofReal_one :
    ((1 : Matrix (Fin n) (Fin n) ℝ)).map Complex.ofReal = (1 : Matrix (Fin n) (Fin n) ℂ) := by
  ext r c; by_cases h : r = c <;> simp [Matrix.one_apply, h]

private lemma det_map_ofReal (M : Matrix (Fin n) (Fin n) ℝ) :
    (M.map Complex.ofReal).det = (M.det : ℂ) := by
  have h : M.map Complex.ofReal = Complex.ofRealHom.mapMatrix M := by ext i j; simp
  rw [h]; exact (Complex.ofRealHom.map_det M).symm

private lemma map_ofReal_inv {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsUnit M.det) :
    M⁻¹.map Complex.ofReal = (M.map Complex.ofReal)⁻¹ := by
  have hM_ℂ : IsUnit (M.map Complex.ofReal).det := by
    rw [det_map_ofReal]; exact hM.map Complex.ofRealHom
  have hmul : M⁻¹.map Complex.ofReal * M.map Complex.ofReal = 1 := by
    rw [← map_ofReal_mul, Matrix.nonsing_inv_mul M hM, map_ofReal_one]
  calc
    M⁻¹.map Complex.ofReal = M⁻¹.map Complex.ofReal *
        (M.map Complex.ofReal * (M.map Complex.ofReal)⁻¹) := by
      rw [Matrix.mul_nonsing_inv _ hM_ℂ, Matrix.mul_one]
    _ = (M.map Complex.ofReal)⁻¹ := by
      rw [← Matrix.mul_assoc, hmul, Matrix.one_mul]

private lemma smul_one_mulVec {R : Type*} [CommRing R] (a : R) (x : Fin n → R) :
    (a • (1 : Matrix (Fin n) (Fin n) R)) *ᵥ x = a • x := by
  ext i; simp [Matrix.mulVec, dotProduct, Matrix.one_apply]

private lemma map_star_mulVec_ofReal {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) (x : Fin b → ℂ) :
    star (M.map Complex.ofReal *ᵥ x) = M.map Complex.ofReal *ᵥ star x := by
  ext r; simp [Matrix.mulVec, dotProduct]

private lemma star_pencil_eq_zero (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (lam : ℂ) (v : Fin n → ℂ) (z : Fin m → ℂ)
    (h : (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - A.map Complex.ofReal) *ᵥ v +
      B.map Complex.ofReal *ᵥ z = 0) :
    (star lam • (1 : Matrix (Fin n) (Fin n) ℂ) - A.map Complex.ofReal) *ᵥ star v +
      B.map Complex.ofReal *ᵥ star z = 0 := by
  have h' : star ((lam • (1 : Matrix (Fin n) (Fin n) ℂ) - A.map Complex.ofReal) *ᵥ v +
      B.map Complex.ofReal *ᵥ z) = 0 := by rw [h, star_zero]
  simpa [Matrix.sub_mulVec, smul_one_mulVec, star_add, star_sub, star_smul,
    map_star_mulVec_ofReal] using h'

private lemma fromRows_mulVec_eq {p : Type*} [Fintype p]
    (N : Matrix (Fin n) p ℂ) (M : Matrix (Fin m) p ℂ) (w : p → ℂ) :
    Matrix.fromRows N M *ᵥ w = Sum.elim (N *ᵥ w) (M *ᵥ w) := by
  ext (r | r) <;> simp [Matrix.mulVec, dotProduct]

private lemma complex_eq_ofReal_re_iff {z : ℂ} : (z.re : ℂ) = z ↔ star z = z := by
  constructor
  · intro h; rw [← h]; exact Complex.conj_ofReal z.re
  · intro h
    have him : z.im = 0 := by
      have h' := congr_arg Complex.im h; simp at h'; linarith
    exact Complex.ext rfl (by simp [him])

private lemma ofReal_re_eq_half_add_star (z : ℂ) :
    (z.re : ℂ) = (1 / 2 : ℂ) * (z + star z) := by
  apply Complex.ext
  · simp; ring
  · simp

private lemma star_vec_linearIndependent {ι : Type*} (u : ι → Fin n → ℂ)
    (hu : LinearIndependent ℂ u) : LinearIndependent ℂ (fun i ↦ star (u i)) := by
  rw [linearIndependent_iff'] at hu ⊢
  intro s c hc i hi
  have h0 : ∑ j ∈ s, star (c j) • u j = 0 := by
    have hstar : star (∑ j ∈ s, c j • star (u j)) = 0 := by rw [hc, star_zero]
    simpa [star_sum, star_smul] using hstar
  simpa using congr_arg star (hu s (fun j ↦ star (c j)) h0 i hi)

private lemma mulVec_ofReal_comp {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) (x : Fin b → ℝ) :
    M.map Complex.ofReal *ᵥ (fun j ↦ (x j : ℂ)) = fun i ↦ ((M *ᵥ x) i : ℂ) := by
  ext i; simp [Matrix.mulVec, dotProduct]

private lemma mulVec_ofReal_re {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) (x : Fin b → ℂ) :
    (fun i ↦ ((M.map Complex.ofReal *ᵥ x) i).re) = M *ᵥ (fun j ↦ (x j).re) := by
  ext i; simp [Matrix.mulVec, dotProduct]

private lemma mulVec_ofReal_im {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) (x : Fin b → ℂ) :
    (fun i ↦ ((M.map Complex.ofReal *ᵥ x) i).im) = M *ᵥ (fun j ↦ (x j).im) := by
  ext i; simp [Matrix.mulVec, dotProduct]

private lemma mulVec_ofReal_injective {a b : ℕ} {M : Matrix (Fin a) (Fin b) ℝ}
    (hM : Function.Injective M.mulVec) : Function.Injective (M.map Complex.ofReal).mulVec := by
  intro x y hxy
  have hre : M *ᵥ (fun j ↦ (x j).re) = M *ᵥ (fun j ↦ (y j).re) := by
    rw [← mulVec_ofReal_re, ← mulVec_ofReal_re, hxy]
  have him : M *ᵥ (fun j ↦ (x j).im) = M *ᵥ (fun j ↦ (y j).im) := by
    rw [← mulVec_ofReal_im, ← mulVec_ofReal_im, hxy]
  funext j
  exact Complex.ext (congr_fun (hM hre) j) (congr_fun (hM him) j)

private lemma eq_zero_of_sum_eigenvectors_eq_zero (K : Matrix (Fin n) (Fin n) ℂ)
    (s : Finset ℂ) (u : ℂ → Fin n → ℂ)
    (hu : ∀ μ ∈ s, K *ᵥ u μ = μ • u μ) (hsum : ∑ μ ∈ s, u μ = 0) :
    ∀ μ ∈ s, u μ = 0 := by
  induction s using Finset.induction_on generalizing u with
  | empty => intro μ hμ; simp at hμ
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha] at hsum
    have hKsum : a • u a + ∑ μ ∈ s, μ • u μ = 0 := by
      have h := congr_arg K.mulVec hsum
      rw [Matrix.mulVec_add, Matrix.mulVec_sum, Matrix.mulVec_zero,
        hu a (Finset.mem_insert_self a s)] at h
      rwa [Finset.sum_congr rfl fun μ hμ ↦ hu μ (Finset.mem_insert_of_mem hμ)] at h
    have hscaled : ∑ μ ∈ s, (μ - a) • u μ = 0 := by
      have h2 : a • u a + ∑ μ ∈ s, a • u μ = 0 := by
        rw [← Finset.smul_sum, ← smul_add, hsum, smul_zero]
      have h3 := congr_arg₂ (· - ·) hKsum h2
      simpa [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, sub_smul] using h3
    have hs0 : ∀ μ ∈ s, u μ = 0 := by
      have hsub := ih (fun μ ↦ (μ - a) • u μ)
        (fun μ hμ ↦ by rw [Matrix.mulVec_smul, hu μ (Finset.mem_insert_of_mem hμ), smul_comm])
        hscaled
      intro μ hμ
      exact (smul_eq_zero.mp (hsub μ hμ)).resolve_left (sub_ne_zero.mpr fun h ↦ ha (h ▸ hμ))
    intro μ hμ
    rcases Finset.mem_insert.mp hμ with rfl | hμs
    · simpa [Finset.sum_eq_zero hs0] using hsum
    · exact hs0 μ hμs

private lemma eval_subtype_eq {α β : Type*} {P : ℂ → α → Prop}
    (f : ∀ μ, {x // P μ x} → β) {μ₁ μ₂ : ℂ} (hμ : μ₁ = μ₂) {x₁ x₂ : α} (hx : x₁ = x₂)
    (h₁ : P μ₁ x₁) (h₂ : P μ₂ x₂) : f μ₁ ⟨x₁, h₁⟩ = f μ₂ ⟨x₂, h₂⟩ := by
  subst hμ; subst hx; rfl

private lemma equiv_val_eq {P : ℂ → Fin n → Prop}
    (φ : ∀ μ, {x // P μ x} ≃ {x // P (star μ) x}) {μ₁ μ₂ : ℂ} (hμ : μ₁ = μ₂)
    {x₁ x₂ : Fin n} (hx : x₁ = x₂) (h₁ : P μ₁ x₁) (h₂ : P μ₂ x₂) :
    (φ μ₁ ⟨x₁, h₁⟩).1 = (φ μ₂ ⟨x₂, h₂⟩).1 := by
  subst hμ; subst hx; rfl

private lemma equiv_symm_val_eq {P : ℂ → Fin n → Prop}
    (φ : ∀ μ, {x // P μ x} ≃ {x // P (star μ) x}) {μ₁ μ₂ : ℂ} (hμ : μ₁ = μ₂)
    {x₁ x₂ : Fin n} (hx : x₁ = x₂) (h₁ : P (star μ₁) x₁) (h₂ : P (star μ₂) x₂) :
    ((φ μ₁).symm ⟨x₁, h₁⟩).1 = ((φ μ₂).symm ⟨x₂, h₂⟩).1 := by
  subst hμ; subst hx; rfl

end PrivateHelpers

/-! ### Section 1: Realness of conjugate-paired feedback matrices (`rem:real_feedback`) -/

section RealFeedback

variable {n m : ℕ}

/-- **Conjugate-paired quotient is real (`rem:real_feedback`)**: if `v₁, …, vₙ ∈ ℂⁿ` are linearly
independent and `π` is an involution on `Fin n` such that `v_{π(i)} = conj(v_i)` and
`z_{π(i)} = conj(z_i)`, then `F_ℂ = [z₁ … zₙ] [v₁ … vₙ]⁻¹` has purely real entries. -/
theorem mul_vecCols_inv_im_eq_zero {v : Fin n → Fin n → ℂ} (hv : LinearIndependent ℂ v)
    (z : Fin n → Fin m → ℂ) (π : Fin n → Fin n) (hπ : ∀ i, π (π i) = i)
    (hv_conj : ∀ i, v (π i) = star (v i)) (hz_conj : ∀ i, z (π i) = star (z i)) :
    let F_ℂ := vecCols z * (vecCols v)⁻¹
    (F_ℂ.map Complex.re).map Complex.ofReal = F_ℂ ∧
      ∀ r c, (F_ℂ r c).im = 0 := by
  intro F_ℂ
  have hVdet : IsUnit (vecCols v).det := (isUnit_det_vecCols_iff_linearIndependent v).mpr hv
  have hFV : F_ℂ * vecCols v = vecCols z := by
    simp only [F_ℂ, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hVdet, Matrix.mul_one]
  have hstar_mul : F_ℂ.map (starRingEnd ℂ) * (vecCols v).map (starRingEnd ℂ) =
      (vecCols z).map (starRingEnd ℂ) := by rw [← map_star_mul, hFV]
  have hstar_FV : F_ℂ.map (starRingEnd ℂ) * vecCols v = F_ℂ * vecCols v := by
    ext r i
    have hVcol : ((vecCols v).map (starRingEnd ℂ)).col (π i) = v i := by
      ext k; have := congr_fun (hv_conj (π i)) k; rw [hπ i] at this
      simpa [Matrix.col_apply] using this.symm
    have hZcol : ((vecCols z).map (starRingEnd ℂ)).col (π i) = z i := by
      ext k; have := congr_fun (hz_conj (π i)) k; rw [hπ i] at this
      simpa [Matrix.col_apply] using this.symm
    have hcol : F_ℂ.map (starRingEnd ℂ) *ᵥ v i = F_ℂ *ᵥ v i := by
      have hlhs : F_ℂ.map (starRingEnd ℂ) *ᵥ v i =
          (F_ℂ.map (starRingEnd ℂ) * (vecCols v).map (starRingEnd ℂ)).col (π i) := by
        rw [← hVcol]; ext k; simp [Matrix.col_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct]
      rw [hlhs, hstar_mul, hZcol, ← mul_vecCols_col, hFV, vecCols_col]
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congr_fun hcol r
  have hstar_eq : F_ℂ.map (starRingEnd ℂ) = F_ℂ := by
    calc
      F_ℂ.map (starRingEnd ℂ) = (F_ℂ.map (starRingEnd ℂ) * vecCols v) * (vecCols v)⁻¹ := by
        rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hVdet, Matrix.mul_one]
      _ = F_ℂ := by rw [hstar_FV, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hVdet, Matrix.mul_one]
  have hreal : (F_ℂ.map Complex.re).map Complex.ofReal = F_ℂ := by
    ext r c
    exact complex_eq_ofReal_re_iff.mpr (by simpa using congr_fun (congr_fun hstar_eq r) c)
  refine ⟨hreal, fun r c ↦ ?_⟩
  have hrc : ((F_ℂ r c).re : ℂ) = F_ℂ r c := by simpa using congr_fun (congr_fun hreal r) c
  simpa using (congr_arg Complex.im hrc).symm

/-- Taking the entrywise real part of `F_ℂ = [z₁ … zₙ] [v₁ … vₙ]⁻¹` produces a real matrix `F`
whose complexification maps each `v_i` to `z_i`. -/
theorem realPart_mul_vecCols_inv_spec {v : Fin n → Fin n → ℂ} (hv : LinearIndependent ℂ v)
    (z : Fin n → Fin m → ℂ) (π : Fin n → Fin n) (hπ : ∀ i, π (π i) = i)
    (hv_conj : ∀ i, v (π i) = star (v i)) (hz_conj : ∀ i, z (π i) = star (z i)) :
    let F_ℂ := vecCols z * (vecCols v)⁻¹
    let F := F_ℂ.map Complex.re
    F.map Complex.ofReal = F_ℂ ∧
      F.map Complex.ofReal * vecCols v = vecCols z ∧
      ∀ i, F.map Complex.ofReal *ᵥ v i = z i := by
  intro F_ℂ F
  have hVdet : IsUnit (vecCols v).det := (isUnit_det_vecCols_iff_linearIndependent v).mpr hv
  have hreal : F.map Complex.ofReal = F_ℂ :=
    (mul_vecCols_inv_im_eq_zero hv z π hπ hv_conj hz_conj).1
  have hmul : F.map Complex.ofReal * vecCols v = vecCols z := by
    rw [hreal]; simp only [F_ℂ, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hVdet, Matrix.mul_one]
  refine ⟨hreal, hmul, fun i ↦ ?_⟩
  rw [← mul_vecCols_col, hmul, vecCols_col]

/-- Real-and-imaginary column matrix `[u₁^R, u₁^I, …, u_{n₁}^R, u_{n₁}^I, u_{2n₁+1}^R, …, u_n^R]`
from Remark `rem:real_feedback` for `n = 2 n₁ + n₂`. -/
def realImagCols {d : ℕ} (n₁ n₂ : ℕ) (u : Fin (2 * n₁ + n₂) → Fin d → ℂ) :
    Matrix (Fin d) (Fin (2 * n₁ + n₂)) ℝ :=
  Matrix.of fun r c ↦
    if c.val < 2 * n₁ then
      if c.val % 2 = 0 then (u c r).re else (u ⟨c.val - 1, by omega⟩ r).im
    else (u c r).re

theorem realImagCols_def {d : ℕ} (n₁ n₂ : ℕ) (u : Fin (2 * n₁ + n₂) → Fin d → ℂ) :
    realImagCols n₁ n₂ u =
      Matrix.of fun r c ↦
        if c.val < 2 * n₁ then
          if c.val % 2 = 0 then (u c r).re else (u ⟨c.val - 1, by omega⟩ r).im
        else (u c r).re := by
  rw [realImagCols]

@[simp]
lemma realImagCols_apply {d : ℕ} (n₁ n₂ : ℕ) (u : Fin (2 * n₁ + n₂) → Fin d → ℂ)
    (r : Fin d) (c : Fin (2 * n₁ + n₂)) :
    realImagCols n₁ n₂ u r c =
      if c.val < 2 * n₁ then
        if c.val % 2 = 0 then (u c r).re else (u ⟨c.val - 1, by omega⟩ r).im
      else (u c r).re := by
  rw [realImagCols, Matrix.of_apply]

/-- Block-diagonal transformation matrix `diag([[1, 1], [i, -i]], …, [[1, 1], [i, -i]], I_{n₂})`
from Remark `rem:real_feedback`. -/
def realImagBlockJ (n₁ n₂ : ℕ) :
    Matrix (Fin (2 * n₁ + n₂)) (Fin (2 * n₁ + n₂)) ℂ :=
  Matrix.of fun r c ↦
    if r.val < 2 * n₁ then
      if r.val % 2 = 0 then
        if c.val = r.val ∨ c.val = r.val + 1 then 1 else 0
      else
        if c.val = r.val - 1 then Complex.I else if c.val = r.val then -Complex.I else 0
    else if r.val = c.val then 1 else 0

theorem realImagBlockJ_def (n₁ n₂ : ℕ) :
    realImagBlockJ n₁ n₂ =
      Matrix.of fun r c ↦
        if r.val < 2 * n₁ then
          if r.val % 2 = 0 then
            if c.val = r.val ∨ c.val = r.val + 1 then 1 else 0
          else
            if c.val = r.val - 1 then Complex.I else if c.val = r.val then -Complex.I else 0
        else if r.val = c.val then 1 else 0 := by
  rw [realImagBlockJ]

@[simp]
lemma realImagBlockJ_apply (n₁ n₂ : ℕ) (r c : Fin (2 * n₁ + n₂)) :
    realImagBlockJ n₁ n₂ r c =
      if r.val < 2 * n₁ then
        if r.val % 2 = 0 then
          if c.val = r.val ∨ c.val = r.val + 1 then 1 else 0
        else
          if c.val = r.val - 1 then Complex.I else if c.val = r.val then -Complex.I else 0
      else if r.val = c.val then 1 else 0 := by
  rw [realImagBlockJ, Matrix.of_apply]

/-- Factorization `vecCols u = (realImagCols n₁ n₂ u).map ofReal * realImagBlockJ n₁ n₂` for
sorted conjugate-paired columns (`rem:real_feedback`). -/
theorem vecCols_eq_realImagCols_mul_blockJ {d : ℕ} (n₁ n₂ : ℕ)
    (u : Fin (2 * n₁ + n₂) → Fin d → ℂ)
    (hpairs : ∀ k : Fin n₁,
      u ⟨2 * k.val, by omega⟩ = star (u ⟨2 * k.val + 1, by omega⟩))
    (hreals : ∀ i : Fin (2 * n₁ + n₂), 2 * n₁ ≤ i.val → u i = star (u i)) :
    vecCols u = (realImagCols n₁ n₂ u).map Complex.ofReal * realImagBlockJ n₁ n₂ := by
  ext r c
  rw [vecCols_apply, Matrix.mul_apply]
  by_cases hc : c.val < 2 * n₁
  · by_cases heven : c.val % 2 = 0
    · let c1 : Fin (2 * n₁ + n₂) := ⟨c.val + 1, by omega⟩
      have hne : c ≠ c1 := fun h ↦ by have := congr_arg Fin.val h; simp [c1] at this
      rw [Finset.sum_eq_add c c1 hne (fun t _ h ↦ by
        have hv1 : t.val ≠ c.val := fun hv ↦ h.1 (Fin.ext hv)
        have hv2 : t.val ≠ c.val + 1 := fun hv ↦ h.2 (Fin.ext (by simpa [c1] using hv))
        have hJ : realImagBlockJ n₁ n₂ t c = 0 := by
          rw [realImagBlockJ_apply]; split_ifs <;> first | rfl | omega
        rw [hJ, mul_zero]) (fun h ↦ absurd (Finset.mem_univ c) h)
        (fun h ↦ absurd (Finset.mem_univ c1) h)]
      have hJc : realImagBlockJ n₁ n₂ c c = 1 := by simp [hc, heven]
      have hJc1 : realImagBlockJ n₁ n₂ c1 c = Complex.I := by
        rw [realImagBlockJ_apply]; dsimp only [c1]; split_ifs <;> first | rfl | omega
      have hRc : realImagCols n₁ n₂ u r c = (u c r).re := by simp [hc, heven]
      have hRc1 : realImagCols n₁ n₂ u r c1 = (u c r).im := by
        rw [realImagCols_apply]; dsimp only [c1]; split_ifs <;> first | rfl | omega
      simp only [Matrix.map_apply, hJc, hJc1, hRc, hRc1, mul_one, Complex.re_add_im]
    · let c0 : Fin (2 * n₁ + n₂) := ⟨c.val - 1, by omega⟩
      have hne : c0 ≠ c := fun h ↦ by have := congr_arg Fin.val h; simp [c0] at this; omega
      rw [Finset.sum_eq_add c0 c hne (fun t _ h ↦ by
        have hv1 : t.val ≠ c.val - 1 := fun hv ↦ h.1 (Fin.ext (by simpa [c0] using hv))
        have hv2 : t.val ≠ c.val := fun hv ↦ h.2 (Fin.ext hv)
        have hJ : realImagBlockJ n₁ n₂ t c = 0 := by
          rw [realImagBlockJ_apply]; split_ifs <;> first | rfl | omega
        rw [hJ, mul_zero]) (fun h ↦ absurd (Finset.mem_univ c0) h)
        (fun h ↦ absurd (Finset.mem_univ c) h)]
      have hJc0 : realImagBlockJ n₁ n₂ c0 c = 1 := by
        rw [realImagBlockJ_apply]; dsimp only [c0]; split_ifs <;> first | rfl | omega
      have hJc : realImagBlockJ n₁ n₂ c c = -Complex.I := by
        rw [realImagBlockJ_apply]; split_ifs <;> first | rfl | omega
      have hRc0 : realImagCols n₁ n₂ u r c0 = (u c0 r).re := by
        rw [realImagCols_apply]; dsimp only [c0]; split_ifs <;> first | rfl | omega
      have hRc : realImagCols n₁ n₂ u r c = (u c0 r).im := by simp [hc, heven, c0]
      have hconj : star (u c0 r) = u c r := by
        let k : Fin n₁ := ⟨c.val / 2, by omega⟩
        have hk0 : (⟨2 * k.val, by omega⟩ : Fin (2 * n₁ + n₂)) = c0 :=
          Fin.ext (by simp [k, c0]; omega)
        have hk1 : (⟨2 * k.val + 1, by omega⟩ : Fin (2 * n₁ + n₂)) = c :=
          Fin.ext (by simp [k]; omega)
        have hp := hpairs k; rw [hk0, hk1] at hp
        simpa using congr_fun (congr_arg star hp) r
      simp only [Matrix.map_apply, hJc0, hJc, hRc0, hRc, mul_one, mul_neg]
      rw [← hconj]; exact Complex.ext (by simp) (by simp)
  · rw [Finset.sum_eq_single c (fun t _ htc ↦ by
      have hv : t.val ≠ c.val := fun h ↦ htc (Fin.ext h)
      have hJ : realImagBlockJ n₁ n₂ t c = 0 := by
        rw [realImagBlockJ_apply]; split_ifs <;> first | rfl | omega
      rw [hJ, mul_zero]) (fun h ↦ absurd (Finset.mem_univ c) h)]
    have hJc : realImagBlockJ n₁ n₂ c c = 1 := by simp [hc]
    have hRc : realImagCols n₁ n₂ u r c = (u c r).re := by simp [hc]
    have hst : star (u c r) = u c r := by
      simpa using (congr_fun (hreals c (Nat.le_of_not_lt hc)) r).symm
    simp only [Matrix.map_apply, hJc, hRc, mul_one]
    exact (complex_eq_ofReal_re_iff.mpr hst).symm

/-- **Explicit real-imaginary block factorization (`rem:real_feedback`)**: when the columns of
`V = [v₁ … vₙ]` and `Ŵ = [ŵ₁ … ŵₙ]` are ordered as `n₁` conjugate pairs followed by `n₂` real
vectors (`n = 2 n₁ + n₂`), the real column matrix `V_real = realImagCols n₁ n₂ v` is invertible,
`vecCols v = V_real.map ofReal * J`, `vecCols w_hat = W_real.map ofReal * J`, and
`-(vecCols w_hat * (vecCols v)⁻¹) = (-(W_real * V_real⁻¹)).map ofReal`. -/
theorem real_feedback_block_factorization (n₁ n₂ : ℕ)
    (v : Fin (2 * n₁ + n₂) → Fin (2 * n₁ + n₂) → ℂ)
    (w_hat : Fin (2 * n₁ + n₂) → Fin m → ℂ)
    (hv : LinearIndependent ℂ v)
    (hv_pairs : ∀ k : Fin n₁,
      v ⟨2 * k.val, by omega⟩ = star (v ⟨2 * k.val + 1, by omega⟩))
    (hv_reals : ∀ i : Fin (2 * n₁ + n₂), 2 * n₁ ≤ i.val → v i = star (v i))
    (hw_pairs : ∀ k : Fin n₁,
      w_hat ⟨2 * k.val, by omega⟩ = star (w_hat ⟨2 * k.val + 1, by omega⟩))
    (hw_reals : ∀ i : Fin (2 * n₁ + n₂), 2 * n₁ ≤ i.val → w_hat i = star (w_hat i)) :
    let V_real := realImagCols n₁ n₂ v
    let W_real := realImagCols n₁ n₂ w_hat
    let J := realImagBlockJ n₁ n₂
    IsUnit V_real ∧
      vecCols v = V_real.map Complex.ofReal * J ∧
      vecCols w_hat = W_real.map Complex.ofReal * J ∧
      -(vecCols w_hat * (vecCols v)⁻¹) = (-(W_real * V_real⁻¹)).map Complex.ofReal := by
  intro V_real W_real J
  have hV_fac := vecCols_eq_realImagCols_mul_blockJ n₁ n₂ v hv_pairs hv_reals
  have hW_fac := vecCols_eq_realImagCols_mul_blockJ n₁ n₂ w_hat hw_pairs hw_reals
  have hVdet_ℂ : IsUnit (vecCols v).det := (isUnit_det_vecCols_iff_linearIndependent v).mpr hv
  have hdet_mul : (vecCols v).det = ((V_real.det : ℝ) : ℂ) * J.det := by
    rw [hV_fac, Matrix.det_mul, det_map_ofReal]
  have hVreal_det : IsUnit V_real.det := isUnit_iff_ne_zero.mpr fun h0 ↦
    hVdet_ℂ.ne_zero (by simp [hdet_mul, h0])
  have hVreal_ℂ_det : IsUnit (V_real.map Complex.ofReal).det := by
    rw [det_map_ofReal]; exact hVreal_det.map Complex.ofRealHom
  have hquot : vecCols w_hat * (vecCols v)⁻¹ = (W_real * V_real⁻¹).map Complex.ofReal := by
    have hleft : (W_real * V_real⁻¹).map Complex.ofReal * vecCols v = vecCols w_hat := by
      rw [map_ofReal_mul, map_ofReal_inv hVreal_det, hV_fac, hW_fac, Matrix.mul_assoc,
        ← Matrix.mul_assoc (V_real.map Complex.ofReal)⁻¹,
        Matrix.nonsing_inv_mul _ hVreal_ℂ_det, Matrix.one_mul]
    rw [← hleft, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hVdet_ℂ, Matrix.mul_one]
  exact ⟨(Matrix.isUnit_iff_isUnit_det V_real).mpr hVreal_det, hV_fac, hW_fac,
    by rw [hquot, map_ofReal_neg]⟩

end RealFeedback

/-! ### Section 2: Kernel parameterization and conjugate-paired witnesses -/

section KernelParam

variable {n m : ℕ}

/-- Characterization of membership in `im N(λ)` from the kernel parameterization
`ker [λ I - A, B] = im [N(λ); M(λ)]`. -/
theorem mem_range_of_isKernelParam_iff {p : Type*} [Fintype p]
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} {lam : ℂ}
    {N : Matrix (Fin n) p ℂ} {M : Matrix (Fin m) p ℂ}
    (hNM : IsKernelParam A B lam N M) (v : Fin n → ℂ) :
    v ∈ LinearMap.range N.mulVecLin ↔
      ∃ z : Fin m → ℂ,
        (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - A.map Complex.ofReal) *ᵥ v +
          B.map Complex.ofReal *ᵥ z = 0 := by
  rw [isKernelParam_iff] at hNM
  constructor
  · rintro ⟨w, hw⟩
    rw [Matrix.mulVecLin_apply] at hw
    refine ⟨M *ᵥ w, ?_⟩
    have hmem : Matrix.fromRows N M *ᵥ w ∈ LinearMap.range (Matrix.fromRows N M).mulVecLin :=
      ⟨w, rfl⟩
    rw [← hNM, LinearMap.mem_ker, Matrix.mulVecLin_apply, fromRows_mulVec_eq, hw,
      pencilMatrix_mulVec_sumElim] at hmem
    exact hmem
  · rintro ⟨z, hz⟩
    have hmem : Sum.elim v z ∈ LinearMap.ker (pencilMatrix A B lam).mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, pencilMatrix_mulVec_sumElim]; exact hz
    rw [hNM] at hmem
    rcases hmem with ⟨w, hw⟩
    rw [Matrix.mulVecLin_apply, fromRows_mulVec_eq] at hw
    exact ⟨w, by ext r; simpa [Matrix.mulVecLin_apply] using congr_fun hw (Sum.inl r)⟩

/-- Given a kernel parameterization `IsKernelParam A B lam N M`, every solution `(v, z)` to
`(λ I - A) v + B z = 0` lifts to a parameter vector `w` with `N w = v` and `M w = z`. -/
theorem exists_witness_of_isKernelParam {p : Type*} [Fintype p]
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} {lam : ℂ}
    {N : Matrix (Fin n) p ℂ} {M : Matrix (Fin m) p ℂ}
    (hNM : IsKernelParam A B lam N M) {v : Fin n → ℂ} {z : Fin m → ℂ}
    (h : (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - A.map Complex.ofReal) *ᵥ v +
      B.map Complex.ofReal *ᵥ z = 0) :
    ∃ w : p → ℂ, N *ᵥ w = v ∧ M *ᵥ w = z := by
  rw [isKernelParam_iff] at hNM
  have hmem : Sum.elim v z ∈ LinearMap.ker (pencilMatrix A B lam).mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, pencilMatrix_mulVec_sumElim]; exact h
  rw [hNM] at hmem
  rcases hmem with ⟨w, hw⟩
  rw [Matrix.mulVecLin_apply, fromRows_mulVec_eq] at hw
  exact ⟨w, by ext r; simpa using congr_fun hw (Sum.inl r),
    by ext r; simpa using congr_fun hw (Sum.inr r)⟩

/-- **Existence of conjugate-paired kernel witnesses**: under self-conjugate involution `π` on
`(λ_i, v_i)` and `v_i ∈ im N(λ_i)`, there exist witnesses `w_i` with `N(λ_i) w_i = v_i` such that
the associated input vectors `z_i = M(λ_i) w_i` satisfy `z_{π(i)} = conj(z_i)`. -/
theorem exists_conjugate_kernelParam_witness {p : Fin n → Type*} [∀ i, Fintype (p i)]
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {lam : Fin n → ℂ} {v : Fin n → Fin n → ℂ} {π : Fin n → Fin n}
    {N : ∀ i, Matrix (Fin n) (p i) ℂ} {M : ∀ i, Matrix (Fin m) (p i) ℂ}
    (hinv : IsSelfConjugateInvolution π lam v)
    (hNM : ∀ i, IsKernelParam A B (lam i) (N i) (M i))
    (hrange : ∀ i, v i ∈ LinearMap.range (N i).mulVecLin) :
    ∃ w : ∀ i, p i → ℂ,
      (∀ i, N i *ᵥ w i = v i) ∧
      (∀ i, M (π i) *ᵥ w (π i) = star (M i *ᵥ w i)) := by
  classical
  rcases (isSelfConjugateInvolution_iff π lam v).mp hinv with ⟨hπ, hlam_conj, hv_conj⟩
  choose z₀ hz₀ using fun i ↦ (mem_range_of_isKernelParam_iff (hNM i) (v i)).mp (hrange i)
  let z : Fin n → Fin m → ℂ := fun i ↦
    if π i = i then fun r ↦ ((z₀ i r).re : ℂ)
    else if i < π i then z₀ i else star (z₀ (π i))
  have hz_conj : ∀ i, z (π i) = star (z i) := by
    intro i
    by_cases hfix : π i = i
    · simp only [z, hfix, ↓reduceIte]; ext r; exact (Complex.conj_ofReal _).symm
    · have hne : i ≠ π i := Ne.symm hfix
      by_cases hlt : i < π i
      · have hnotlt : ¬ π i < i := not_lt_of_gt hlt
        simp only [z, hfix, hlt, hπ i, hne, hnotlt, ↓reduceIte]
      · have hlt' : π i < i := lt_of_le_of_ne (le_of_not_gt hlt) hfix
        simp only [z, hfix, hlt, hπ i, hne, hlt', ↓reduceIte, star_star]
  have hz_eq : ∀ i,
      (lam i • (1 : Matrix (Fin n) (Fin n) ℂ) - A.map Complex.ofReal) *ᵥ v i +
        B.map Complex.ofReal *ᵥ z i = 0 := by
    intro i
    by_cases hfix : π i = i
    · simp only [z, hfix, ↓reduceIte]
      have hconj := star_pencil_eq_zero A B (lam i) (v i) (z₀ i) (hz₀ i)
      rw [show star (lam i) = lam i by rw [← hlam_conj i, hfix],
        show star (v i) = v i by rw [← hv_conj i, hfix]] at hconj
      have hz_avg : (fun r ↦ ((z₀ i r).re : ℂ)) = (1 / 2 : ℂ) • (z₀ i + star (z₀ i)) := by
        ext r; simp [ofReal_re_eq_half_add_star]
      rw [hz_avg, Matrix.mulVec_smul, Matrix.mulVec_add]
      have hadd := congr_arg (fun x ↦ (1 / 2 : ℂ) • x) (congr_arg₂ (· + ·) (hz₀ i) hconj)
      ext r; have hr := congr_fun hadd r
      simp only [Pi.smul_apply, Pi.add_apply, Pi.zero_apply, smul_eq_mul, add_zero,
        mul_zero] at hr ⊢
      linear_combination hr
    · by_cases hlt : i < π i
      · simp only [z, hfix, hlt, ↓reduceIte]; exact hz₀ i
      · simp only [z, hfix, hlt, ↓reduceIte]
        have hconj := star_pencil_eq_zero A B (lam (π i)) (v (π i)) (z₀ (π i)) (hz₀ (π i))
        rwa [show star (lam (π i)) = lam i by rw [hlam_conj i, star_star],
          show star (v (π i)) = v i by rw [hv_conj i, star_star]] at hconj
  choose w hwN hwM using fun i ↦ exists_witness_of_isKernelParam (hNM i) (hz_eq i)
  exact ⟨w, hwN, fun i ↦ by rw [hwM (π i), hwM i, hz_conj i]⟩

/-- **Automatic witness conjugacy for full-column-rank `B`**: when `B` is injective, any kernel
witnesses `w_i` with `N(λ_i) w_i = v_i` automatically satisfy
`M(λ_{π(i)}) w_{π(i)} = conj(M(λ_i) w_i)`. -/
theorem kernelParam_witness_conjugate_of_injective {p : Fin n → Type*} [∀ i, Fintype (p i)]
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hB : Function.Injective B.mulVec)
    {lam : Fin n → ℂ} {v : Fin n → Fin n → ℂ} {π : Fin n → Fin n}
    {N : ∀ i, Matrix (Fin n) (p i) ℂ} {M : ∀ i, Matrix (Fin m) (p i) ℂ}
    (hinv : IsSelfConjugateInvolution π lam v)
    (hNM : ∀ i, IsKernelParam A B (lam i) (N i) (M i))
    {w : ∀ i, p i → ℂ} (hw : ∀ i, N i *ᵥ w i = v i) :
    ∀ i, M (π i) *ᵥ w (π i) = star (M i *ᵥ w i) := by
  rcases (isSelfConjugateInvolution_iff π lam v).mp hinv with ⟨_, hlam_conj, hv_conj⟩
  have hpen : ∀ i, (lam i • (1 : Matrix (Fin n) (Fin n) ℂ) - A.map Complex.ofReal) *ᵥ v i +
      B.map Complex.ofReal *ᵥ (M i *ᵥ w i) = 0 := by
    intro i
    have hmem : Matrix.fromRows (N i) (M i) *ᵥ w i ∈
        LinearMap.range (Matrix.fromRows (N i) (M i)).mulVecLin := ⟨w i, rfl⟩
    rw [← (isKernelParam_iff A B (lam i) (N i) (M i)).mp (hNM i), LinearMap.mem_ker,
      Matrix.mulVecLin_apply, fromRows_mulVec_eq, hw i, pencilMatrix_mulVec_sumElim] at hmem
    exact hmem
  intro i
  have h1 := hpen (π i)
  have h2 := star_pencil_eq_zero A B (lam i) (v i) (M i *ᵥ w i) (hpen i)
  rw [← hlam_conj i, ← hv_conj i] at h2
  have hBeq : B.map Complex.ofReal *ᵥ (M (π i) *ᵥ w (π i)) =
      B.map Complex.ofReal *ᵥ star (M i *ᵥ w i) := by
    have hsub := congr_arg₂ (· - ·) h1 h2
    simp only [sub_self, add_sub_add_left_eq_sub] at hsub
    exact sub_eq_zero.mp hsub
  exact mulVec_ofReal_injective hB hBeq

end KernelParam

/-! ### Section 3: Moore's theorem (`thm:moore`, Equations (8)–(9)) -/

section MooreTheorem

variable {n m : ℕ}

/-- **Explicit feedback formula (Equations (8)–(9))**: given linearly independent `v_i`,
self-conjugate involution `π`, kernel parameterizations `(N_i, M_i)`, and conjugate-paired
witnesses `w_i` (`N_i w_i = v_i` and `M_{π(i)} w_{π(i)} = conj(M_i w_i)`), the matrix
`F_ℂ = -[M_1 w_1 … M_n w_n] [v_1 … v_n]⁻¹` is real and its real part `F` satisfies
`F V = -[M_1 w_1 … M_n w_n]` and `(A + B F) v_i = λ_i v_i`, `v_i ≠ 0`. -/
theorem moore_explicit_feedback {p : Fin n → Type*} [∀ i, Fintype (p i)]
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {lam : Fin n → ℂ} {v : Fin n → Fin n → ℂ} {π : Fin n → Fin n}
    {N : ∀ i, Matrix (Fin n) (p i) ℂ} {M : ∀ i, Matrix (Fin m) (p i) ℂ}
    (hv : LinearIndependent ℂ v)
    (hinv : IsSelfConjugateInvolution π lam v)
    (hNM : ∀ i, IsKernelParam A B (lam i) (N i) (M i))
    {w : ∀ i, p i → ℂ} (hwN : ∀ i, N i *ᵥ w i = v i)
    (hwM_conj : ∀ i, M (π i) *ᵥ w (π i) = star (M i *ᵥ w i)) :
    let F_ℂ := -(vecCols (fun i ↦ M i *ᵥ w i)) * (vecCols v)⁻¹
    let F := F_ℂ.map Complex.re
    F.map Complex.ofReal = F_ℂ ∧
      F.map Complex.ofReal * vecCols v = -(vecCols (fun i ↦ M i *ᵥ w i)) ∧
      ∀ i, ((A + B * F).map Complex.ofReal) *ᵥ v i = lam i • v i ∧ v i ≠ 0 := by
  intro F_ℂ F
  rcases (isSelfConjugateInvolution_iff π lam v).mp hinv with ⟨hπ, _, hv_conj⟩
  let z : Fin n → Fin m → ℂ := fun i ↦ -(M i *ᵥ w i)
  have hz_cols : vecCols z = -(vecCols (fun i ↦ M i *ᵥ w i)) := by ext r c; simp [z]
  have hz_conj : ∀ i, z (π i) = star (z i) := fun i ↦ by simp only [z, hwM_conj i, star_neg]
  have hF_ℂ : F_ℂ = vecCols z * (vecCols v)⁻¹ := by simp only [F_ℂ, hz_cols]
  have hspec := realPart_mul_vecCols_inv_spec hv z π hπ hv_conj hz_conj
  have hreal : F.map Complex.ofReal = F_ℂ := by simpa [F, hF_ℂ] using hspec.1
  have hmul : F.map Complex.ofReal * vecCols v = -(vecCols (fun i ↦ M i *ᵥ w i)) := by
    simpa [F, hF_ℂ, hz_cols] using hspec.2.1
  have hFv : ∀ i, F.map Complex.ofReal *ᵥ v i = -(M i *ᵥ w i) := by
    simpa [F, hF_ℂ, z] using hspec.2.2
  refine ⟨hreal, hmul, fun i ↦ ⟨?_, hv.ne_zero i⟩⟩
  have hpen : (lam i • (1 : Matrix (Fin n) (Fin n) ℂ) - A.map Complex.ofReal) *ᵥ v i +
      B.map Complex.ofReal *ᵥ (M i *ᵥ w i) = 0 := by
    have hmem : Matrix.fromRows (N i) (M i) *ᵥ w i ∈
        LinearMap.range (Matrix.fromRows (N i) (M i)).mulVecLin := ⟨w i, rfl⟩
    rw [← (isKernelParam_iff A B (lam i) (N i) (M i)).mp (hNM i), LinearMap.mem_ker,
      Matrix.mulVecLin_apply, fromRows_mulVec_eq, hwN i, pencilMatrix_mulVec_sumElim] at hmem
    exact hmem
  rw [map_ofReal_add, map_ofReal_mul, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hFv i,
    Matrix.mulVec_neg]
  simp only [Matrix.sub_mulVec, smul_one_mulVec] at hpen
  ext r; have hr := congr_fun hpen r
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Pi.zero_apply,
    smul_eq_mul] at hr ⊢
  linear_combination -hr

/-- **Moore's theorem, sufficiency (`thm:moore`)**: conditions (i), (ii), and (iii) imply the
existence of a real state feedback `F ∈ ℝ^{m × n}` assigning every eigenpair `(λ_i, v_i)`. -/
theorem moore_sufficient {p : Fin n → Type*} [∀ i, Fintype (p i)]
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {lam : Fin n → ℂ} {v : Fin n → Fin n → ℂ} {π : Fin n → Fin n}
    {N : ∀ i, Matrix (Fin n) (p i) ℂ} {M : ∀ i, Matrix (Fin m) (p i) ℂ}
    (hv : LinearIndependent ℂ v)
    (hinv : IsSelfConjugateInvolution π lam v)
    (hNM : ∀ i, IsKernelParam A B (lam i) (N i) (M i))
    (hrange : ∀ i, v i ∈ LinearMap.range (N i).mulVecLin) :
    ∃ F : Matrix (Fin m) (Fin n) ℝ,
      ∀ i, ((A + B * F).map Complex.ofReal) *ᵥ v i = lam i • v i ∧ v i ≠ 0 := by
  obtain ⟨w, hwN, hwM_conj⟩ := exists_conjugate_kernelParam_witness hinv hNM hrange
  exact ⟨(-(vecCols (fun i ↦ M i *ᵥ w i)) * (vecCols v)⁻¹).map Complex.re,
    (moore_explicit_feedback hv hinv hNM hwN hwM_conj).2.2⟩

/-- **Moore's theorem, necessity of condition (iii) (`thm:moore`)**: if a real feedback `F`
satisfies `(A + B F) v_i = λ_i v_i`, then `v_i ∈ im N(λ_i)` for every `i`. -/
theorem moore_necessary_mem_range {p : Fin n → Type*} [∀ i, Fintype (p i)]
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {lam : Fin n → ℂ} {v : Fin n → Fin n → ℂ}
    {N : ∀ i, Matrix (Fin n) (p i) ℂ} {M : ∀ i, Matrix (Fin m) (p i) ℂ}
    (hNM : ∀ i, IsKernelParam A B (lam i) (N i) (M i)) :
    (∃ F : Matrix (Fin m) (Fin n) ℝ,
      ∀ i, ((A + B * F).map Complex.ofReal) *ᵥ v i = lam i • v i) →
      ∀ i, v i ∈ LinearMap.range (N i).mulVecLin := by
  rintro ⟨F, hF⟩ i
  rw [mem_range_of_isKernelParam_iff (hNM i)]
  refine ⟨-(F.map Complex.ofReal *ᵥ v i), ?_⟩
  have hFi := hF i
  rw [map_ofReal_add, map_ofReal_mul, Matrix.add_mulVec, ← Matrix.mulVec_mulVec] at hFi
  simp only [Matrix.sub_mulVec, smul_one_mulVec, Matrix.mulVec_neg]
  ext r; have hr := congr_fun hFi r
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Pi.zero_apply,
    smul_eq_mul] at hr ⊢
  linear_combination -hr

/-- **Moore's theorem, fixed-`v` equivalence (`thm:moore`)**: assuming conditions (i) and (ii),
there exists a real feedback `F` with `(A + B F) v_i = λ_i v_i` if and only if
`v_i ∈ im N(λ_i)` for all `i`. -/
theorem moore_iff_of_linearIndependent_selfConjugate {p : Fin n → Type*} [∀ i, Fintype (p i)]
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {lam : Fin n → ℂ} {v : Fin n → Fin n → ℂ} {π : Fin n → Fin n}
    {N : ∀ i, Matrix (Fin n) (p i) ℂ} {M : ∀ i, Matrix (Fin m) (p i) ℂ}
    (hv : LinearIndependent ℂ v)
    (hinv : IsSelfConjugateInvolution π lam v)
    (hNM : ∀ i, IsKernelParam A B (lam i) (N i) (M i)) :
    (∃ F : Matrix (Fin m) (Fin n) ℝ,
      ∀ i, ((A + B * F).map Complex.ofReal) *ᵥ v i = lam i • v i) ↔
      ∀ i, v i ∈ LinearMap.range (N i).mulVecLin :=
  ⟨moore_necessary_mem_range hNM, fun hr ↦
    let ⟨F, hF⟩ := moore_sufficient hv hinv hNM hr; ⟨F, fun i ↦ (hF i).1⟩⟩

/-- Given a real matrix `K` diagonalized over `ℂ` by an eigenbasis `v` with eigenvalues `lam`,
construct a conjugate-paired eigenbasis `v'` and involution `π` for the same `lam`. -/
private theorem exists_selfConjugate_eigenbasis_of_real (K : Matrix (Fin n) (Fin n) ℝ)
    (lam : Fin n → ℂ) (v : Fin n → Fin n → ℂ)
    (hv : LinearIndependent ℂ v)
    (hKv : ∀ i, K.map Complex.ofReal *ᵥ v i = lam i • v i) :
    ∃ (v' : Fin n → Fin n → ℂ) (π : Fin n → Fin n),
      LinearIndependent ℂ v' ∧
      IsSelfConjugateInvolution π lam v' ∧
      ∀ i, K.map Complex.ofReal *ᵥ v' i = lam i • v' i := by
  classical
  let E : ℂ → Submodule ℂ (Fin n → ℂ) := fun μ ↦
    LinearMap.ker (K.map Complex.ofReal - μ • (1 : Matrix (Fin n) (Fin n) ℂ)).mulVecLin
  have hmem_E : ∀ (μ : ℂ) (x : Fin n → ℂ), x ∈ E μ ↔ K.map Complex.ofReal *ᵥ x = μ • x :=
    fun μ x ↦ by simp only [E, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec,
      smul_one_mulVec, sub_eq_zero]
  let S : ℂ → Finset (Fin n) := fun μ ↦ Finset.univ.filter (fun i ↦ lam i = μ)
  have hVdet : IsUnit (vecCols v).det := (isUnit_det_vecCols_iff_linearIndependent v).mpr hv
  have hfinrank_E : ∀ μ : ℂ, Module.finrank ℂ (E μ) = (S μ).card := by
    intro μ
    let u : {i : Fin n // i ∈ S μ} → E μ := fun i ↦
      ⟨v i.1, (hmem_E μ _).mpr (by rw [hKv i.1, (Finset.mem_filter.mp i.2).2])⟩
    have hu_lin : LinearIndependent ℂ u :=
      LinearIndependent.of_comp (E μ).subtype (hv.comp _ Subtype.val_injective)
    have hu_span : Submodule.span ℂ (Set.range u) = ⊤ := by
      rw [eq_top_iff]; intro x _
      let c : Fin n → ℂ := (vecCols v)⁻¹ *ᵥ (x : Fin n → ℂ)
      have hx_eq : (x : Fin n → ℂ) = ∑ i : Fin n, c i • v i := by
        have h1 : vecCols v *ᵥ c = (x : Fin n → ℂ) := by
          simp only [c, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hVdet, Matrix.one_mulVec]
        rw [← h1]; ext r
        simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
      have hc_zero : ∀ i : Fin n, lam i ≠ μ → c i = 0 := by
        have hsum_eq : ∑ i : Fin n, (c i * (lam i - μ)) • v i = 0 := by
          have h1 : K.map Complex.ofReal *ᵥ (x : Fin n → ℂ) =
              ∑ i : Fin n, (c i * lam i) • v i := by
            rw [hx_eq, Matrix.mulVec_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.mulVec_smul, hKv i, smul_smul]
          have h2 : μ • (x : Fin n → ℂ) = ∑ i : Fin n, (c i * μ) • v i := by
            rw [hx_eq, Finset.smul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, mul_comm]
          have h3 := congr_arg₂ (· - ·) h1 h2
          rw [(hmem_E μ x).mp x.2, sub_self] at h3
          simpa [← Finset.sum_sub_distrib, ← sub_smul, mul_sub] using h3.symm
        intro i hne
        exact (mul_eq_zero.mp (Fintype.linearIndependent_iff.mp hv _ hsum_eq i)).resolve_right
          (sub_ne_zero.mpr hne)
      have hx_sum : x = ∑ i : {i : Fin n // i ∈ S μ}, c i.1 • u i := by
        apply Subtype.ext
        rw [Submodule.coe_sum]
        simp only [Submodule.coe_smul_of_tower, u, Finset.sum_coe_sort (S μ) (fun i ↦ c i • v i),
          hx_eq]
        symm
        exact Finset.sum_subset (Finset.subset_univ (S μ)) fun i _ hi ↦ by
          rw [hc_zero i (by simpa [S] using hi), zero_smul]
      rw [hx_sum]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    rw [Module.finrank_eq_card_basis (Module.Basis.mk hu_lin (le_of_eq hu_span.symm)),
      Fintype.card_coe]
  let E_ℝ : ℝ → Submodule ℝ (Fin n → ℝ) := fun r ↦
    LinearMap.ker (K - r • (1 : Matrix (Fin n) (Fin n) ℝ)).mulVecLin
  have hmem_ER : ∀ (r : ℝ) (x : Fin n → ℝ), x ∈ E_ℝ r ↔ K *ᵥ x = r • x :=
    fun r x ↦ by simp only [E_ℝ, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec,
      smul_one_mulVec, sub_eq_zero]
  have hreal_basis : ∀ μ : ℂ, μ.im = 0 →
      ∃ b : {i : Fin n // i ∈ S μ} → Fin n → ℝ,
        LinearIndependent ℂ (fun j ↦ (fun r ↦ (b j r : ℂ))) ∧
        ∀ j, K.map Complex.ofReal *ᵥ (fun r ↦ (b j r : ℂ)) = μ • (fun r ↦ (b j r : ℂ)) := by
    intro μ hμ
    have hμ_eq : (μ.re : ℂ) = μ := Complex.ext rfl (by simp [hμ])
    let bR := Module.finBasis ℝ (E_ℝ μ.re)
    let lift : Fin (Module.finrank ℝ (E_ℝ μ.re)) → E μ := fun k ↦
      ⟨fun r ↦ ((bR k : Fin n → ℝ) r : ℂ), by
        rw [hmem_E, mulVec_ofReal_comp, (hmem_ER μ.re (bR k)).mp (bR k).2]
        ext r; simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]; rw [hμ_eq]⟩
    have hlift_lin : LinearIndependent ℂ lift := by
      rw [Fintype.linearIndependent_iff]; intro c hc k
      have hcoe : ∑ j, c j • (lift j : Fin n → ℂ) = 0 := by simpa using congr_arg Subtype.val hc
      have hre : ∑ j, (c j).re • bR j = 0 := Subtype.ext <| by
        ext r; simpa [lift, Finset.sum_apply] using congr_arg Complex.re (congr_fun hcoe r)
      have him : ∑ j, (c j).im • bR j = 0 := Subtype.ext <| by
        ext r; simpa [lift, Finset.sum_apply] using congr_arg Complex.im (congr_fun hcoe r)
      exact Complex.ext (Fintype.linearIndependent_iff.mp bR.linearIndependent _ hre k)
        (Fintype.linearIndependent_iff.mp bR.linearIndependent _ him k)
    have hlift_span : Submodule.span ℂ (Set.range lift) = ⊤ := by
      rw [eq_top_iff]; intro x _
      let xre : Fin n → ℝ := fun r ↦ ((x : Fin n → ℂ) r).re
      let xim : Fin n → ℝ := fun r ↦ ((x : Fin n → ℂ) r).im
      have hx_eig := (hmem_E μ x).mp x.2
      have hxre_mem : xre ∈ E_ℝ μ.re := by
        rw [hmem_ER, ← mulVec_ofReal_re, hx_eig]; ext r; simp [xre, hμ]
      have hxim_mem : xim ∈ E_ℝ μ.re := by
        rw [hmem_ER, ← mulVec_ofReal_im, hx_eig]; ext r; simp [xim, hμ]
      have hx_eq : x = ∑ k, ((bR.repr ⟨xre, hxre_mem⟩ k : ℂ) +
          (bR.repr ⟨xim, hxim_mem⟩ k : ℂ) * Complex.I) • lift k := by
        apply Subtype.ext; ext r
        have hr1 : xre r = ∑ k, bR.repr ⟨xre, hxre_mem⟩ k * (bR k : Fin n → ℝ) r := by
          have h := congr_arg Subtype.val (bR.sum_repr ⟨xre, hxre_mem⟩)
          rw [Submodule.coe_sum] at h
          simpa [Finset.sum_apply] using (congr_fun h r).symm
        have hr2 : xim r = ∑ k, bR.repr ⟨xim, hxim_mem⟩ k * (bR k : Fin n → ℝ) r := by
          have h := congr_arg Subtype.val (bR.sum_repr ⟨xim, hxim_mem⟩)
          rw [Submodule.coe_sum] at h
          simpa [Finset.sum_apply] using (congr_fun h r).symm
        rw [(Complex.re_add_im ((x : Fin n → ℂ) r)).symm]
        change (xre r : ℂ) + (xim r : ℂ) * Complex.I = _
        rw [hr1, hr2]
        simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, lift, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hx_eq]
      exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    let bC := Module.Basis.mk hlift_lin (le_of_eq hlift_span.symm)
    let e : {i : Fin n // i ∈ S μ} ≃ Fin (Module.finrank ℝ (E_ℝ μ.re)) :=
      Fintype.equivFinOfCardEq (by
        rw [Fintype.card_coe, ← hfinrank_E μ, Module.finrank_eq_card_basis bC, Fintype.card_fin])
    exact ⟨fun j ↦ (bR (e j) : Fin n → ℝ),
      (hlift_lin.map' (E μ).subtype (Submodule.ker_subtype _)).comp e e.injective,
      fun j ↦ (hmem_E μ _).mp (lift (e j)).2⟩
  have hcard_conj : ∀ μ : ℂ, (S μ).card = (S (star μ)).card := by
    have hle : ∀ μ : ℂ, (S μ).card ≤ (S (star μ)).card := fun μ ↦ by
      let b := Module.finBasis ℂ (E μ)
      let g : Fin (Module.finrank ℂ (E μ)) → E (star μ) := fun k ↦
        ⟨star (b k : Fin n → ℂ), by
          rw [hmem_E, ← map_star_mulVec_ofReal, (hmem_E μ _).mp (b k).2, star_smul]⟩
      have hg_lin : LinearIndependent ℂ g :=
        LinearIndependent.of_comp (E (star μ)).subtype
          (star_vec_linearIndependent _ (b.linearIndependent.map' (E μ).subtype
            (Submodule.ker_subtype _)))
      have hcard_le := hg_lin.fintype_card_le_finrank
      rwa [Fintype.card_fin, hfinrank_E μ, hfinrank_E (star μ)] at hcard_le
    exact fun μ ↦ le_antisymm (hle μ) (by simpa [star_star] using hle (star μ))
  let φ : ∀ μ : ℂ, {i : Fin n // i ∈ S μ} ≃ {i : Fin n // i ∈ S (star μ)} :=
    fun μ ↦ Classical.choice ⟨Fintype.equivOfCardEq (by simp [hcard_conj μ])⟩
  let bReal : ∀ μ : ℂ, μ.im = 0 → {i : Fin n // i ∈ S μ} → Fin n → ℝ :=
    fun μ hμ ↦ Classical.choose (hreal_basis μ hμ)
  have hbReal_spec := fun (μ : ℂ) (hμ : μ.im = 0) ↦ Classical.choose_spec (hreal_basis μ hμ)
  let eC : ∀ μ : ℂ, {i : Fin n // i ∈ S μ} ≃ Fin (Module.finrank ℂ (E μ)) :=
    fun μ ↦ Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hfinrank_E μ])
  let bC : ∀ μ : ℂ, {i : Fin n // i ∈ S μ} → Fin n → ℂ :=
    fun μ j ↦ (Module.finBasis ℂ (E μ) (eC μ j) : Fin n → ℂ)
  have hbC_lin : ∀ μ : ℂ, LinearIndependent ℂ (bC μ) := fun μ ↦
    ((Module.finBasis ℂ (E μ)).linearIndependent.map' (E μ).subtype
      (Submodule.ker_subtype _)).comp (eC μ) (eC μ).injective
  have hbC_eig : ∀ (μ : ℂ) (j : {i : Fin n // i ∈ S μ}),
      K.map Complex.ofReal *ᵥ bC μ j = μ • bC μ j :=
    fun μ j ↦ (hmem_E μ _).mp (Module.finBasis ℂ (E μ) (eC μ j)).2
  have hmem_S : ∀ i : Fin n, i ∈ S (lam i) := fun i ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  let π : Fin n → Fin n := fun i ↦
    if (lam i).im = 0 then i
    else if 0 < (lam i).im then (φ (lam i) ⟨i, hmem_S i⟩).1
    else ((φ (star (lam i))).symm ⟨i, by simpa [star_star] using hmem_S i⟩).1
  have hlam_π : ∀ i, lam (π i) = star (lam i) := by
    intro i; by_cases h0 : (lam i).im = 0
    · simp only [π, h0, ↓reduceIte]
      exact (complex_eq_ofReal_re_iff.mp (Complex.ext rfl (by simp [h0]))).symm
    · by_cases hpos : 0 < (lam i).im
      · simp only [π, h0, hpos, ↓reduceIte]
        exact (Finset.mem_filter.mp (φ (lam i) ⟨i, hmem_S i⟩).2).2
      · simp only [π, h0, hpos, ↓reduceIte]
        exact (Finset.mem_filter.mp ((φ (star (lam i))).symm
          ⟨i, by simpa [star_star] using hmem_S i⟩).2).2
  have hπ_inv : ∀ i, π (π i) = i := by
    intro i; by_cases h0 : (lam i).im = 0
    · simp [π, h0]
    · have him : (lam (π i)).im = -(lam i).im := by rw [hlam_π i]; simp
      have h0' : (lam (π i)).im ≠ 0 := by rw [him]; exact neg_ne_zero.mpr h0
      by_cases hpos : 0 < (lam i).im
      · have hneg' : ¬ 0 < (lam (π i)).im := by linarith
        have hst : star (lam (π i)) = lam i := by rw [hlam_π i, star_star]
        have hπi : π i = (φ (lam i) ⟨i, hmem_S i⟩).1 := by simp [π, h0, hpos]
        simp only [π, h0', hneg', ↓reduceIte]
        rw [equiv_symm_val_eq (P := fun μ x ↦ x ∈ S μ) φ hst hπi _ (φ (lam i) ⟨i, hmem_S i⟩).2]
        simp
      · have hneg : (lam i).im < 0 := lt_of_le_of_ne (le_of_not_gt hpos) h0
        have hpos' : 0 < (lam (π i)).im := by linarith
        have hπi : π i = ((φ (star (lam i))).symm
            ⟨i, by simpa [star_star] using hmem_S i⟩).1 := by simp [π, h0, hpos]
        simp only [π, h0', hpos', ↓reduceIte]
        rw [equiv_val_eq (P := fun μ x ↦ x ∈ S μ) φ (hlam_π i) hπi _
          ((φ (star (lam i))).symm ⟨i, by simpa [star_star] using hmem_S i⟩).2]
        simp
  let v' : Fin n → Fin n → ℂ := fun i ↦
    if h0 : (lam i).im = 0 then fun r ↦ (bReal (lam i) h0 ⟨i, hmem_S i⟩ r : ℂ)
    else if 0 < (lam i).im then bC (lam i) ⟨i, hmem_S i⟩
    else star (bC (star (lam i)) ⟨π i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlam_π i⟩⟩)
  have hv'_conj : ∀ i, v' (π i) = star (v' i) := by
    intro i; by_cases h0 : (lam i).im = 0
    · have hπi : π i = i := by simp [π, h0]
      simp only [hπi, v', h0, ↓reduceDIte]; ext r; exact (Complex.conj_ofReal _).symm
    · have him : (lam (π i)).im = -(lam i).im := by rw [hlam_π i]; simp
      have h0' : (lam (π i)).im ≠ 0 := by rw [him]; exact neg_ne_zero.mpr h0
      by_cases hpos : 0 < (lam i).im
      · have hneg' : ¬ 0 < (lam (π i)).im := by linarith
        simp only [v', h0, hpos, h0', hneg', ↓reduceDIte, ↓reduceIte]
        congr 1
        exact eval_subtype_eq bC (by rw [hlam_π i, star_star]) (hπ_inv i) _ _
      · have hneg : (lam i).im < 0 := lt_of_le_of_ne (le_of_not_gt hpos) h0
        have hpos' : 0 < (lam (π i)).im := by linarith
        simp only [v', h0, hpos, h0', hpos', ↓reduceDIte, ↓reduceIte, star_star]
        exact eval_subtype_eq bC (hlam_π i) rfl _ _
  have hv'_eig : ∀ i, K.map Complex.ofReal *ᵥ v' i = lam i • v' i := by
    intro i; by_cases h0 : (lam i).im = 0
    · simp only [v', h0, ↓reduceDIte]; exact (hbReal_spec (lam i) h0).2 ⟨i, hmem_S i⟩
    · by_cases hpos : 0 < (lam i).im
      · simp only [v', h0, hpos, ↓reduceDIte, ↓reduceIte]; exact hbC_eig (lam i) ⟨i, hmem_S i⟩
      · simp only [v', h0, hpos, ↓reduceDIte, ↓reduceIte]
        rw [← map_star_mulVec_ofReal, hbC_eig (star (lam i)), star_smul, star_star]
  have hv'_lin_fiber : ∀ μ : ℂ, LinearIndependent ℂ (fun j : {i : Fin n // i ∈ S μ} ↦ v' j.1) := by
    intro μ; by_cases h0 : μ.im = 0
    · have hfun : (fun j : {i : Fin n // i ∈ S μ} ↦ v' j.1) =
          (fun j ↦ fun r ↦ (bReal μ h0 j r : ℂ)) := by
        funext j; have hj : lam j.1 = μ := (Finset.mem_filter.mp j.2).2
        have h0' : (lam j.1).im = 0 := by rw [hj, h0]
        simp only [v', h0', ↓reduceDIte]
        exact eval_subtype_eq (fun ν x ↦ if h : ν.im = 0 then fun r ↦ (bReal ν h x r : ℂ) else 0)
          hj rfl _ _ |> fun h ↦ by simpa [h0, h0'] using h
      rw [hfun]; exact (hbReal_spec μ h0).1
    · by_cases hpos : 0 < μ.im
      · have hfun : (fun j : {i : Fin n // i ∈ S μ} ↦ v' j.1) = bC μ := by
          funext j; have hj : lam j.1 = μ := (Finset.mem_filter.mp j.2).2
          have h0' : (lam j.1).im ≠ 0 := by rw [hj]; exact h0
          have hpos' : 0 < (lam j.1).im := by rw [hj]; exact hpos
          simp only [v', h0', hpos', ↓reduceDIte, ↓reduceIte]
          exact eval_subtype_eq bC hj rfl _ _
        rw [hfun]; exact hbC_lin μ
      · let ψ : {i : Fin n // i ∈ S μ} → {i : Fin n // i ∈ S (star μ)} := fun j ↦
          ⟨π j.1, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by rw [hlam_π j.1, (Finset.mem_filter.mp j.2).2]⟩⟩
        have hψ_inj : Function.Injective ψ := fun j₁ j₂ h ↦ Subtype.ext <| by
          have h1 : π j₁.1 = π j₂.1 := congr_arg Subtype.val h
          simpa [hπ_inv] using congr_arg π h1
        have hfun : (fun j : {i : Fin n // i ∈ S μ} ↦ v' j.1) =
            fun j ↦ star (bC (star μ) (ψ j)) := by
          funext j; have hj : lam j.1 = μ := (Finset.mem_filter.mp j.2).2
          have h0' : (lam j.1).im ≠ 0 := by rw [hj]; exact h0
          have hpos' : ¬ 0 < (lam j.1).im := by rw [hj]; exact hpos
          simp only [v', h0', hpos', ↓reduceDIte, ↓reduceIte]
          congr 1; exact eval_subtype_eq bC (congr_arg star hj) rfl _ _
        rw [hfun]
        exact star_vec_linearIndependent _ ((hbC_lin (star μ)).comp ψ hψ_inj)
  have hv'_lin : LinearIndependent ℂ v' := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hsum : ∑ μ ∈ Finset.univ.image lam, (∑ i ∈ S μ, c i • v' i) = 0 := by
      simpa [S, hc] using Finset.sum_fiberwise_of_maps_to
        (s := (Finset.univ : Finset (Fin n))) (t := Finset.univ.image lam)
        (g := lam) (f := fun i ↦ c i • v' i)
        (fun i _ ↦ Finset.mem_image_of_mem lam (Finset.mem_univ i))
    have hμ0 := eq_zero_of_sum_eigenvectors_eq_zero (K.map Complex.ofReal)
      (Finset.univ.image lam) (fun μ ↦ ∑ i ∈ S μ, c i • v' i)
      (fun μ _ ↦ by
        rw [Matrix.mulVec_sum, Finset.smul_sum]
        exact Finset.sum_congr rfl fun i hi ↦ by
          rw [Matrix.mulVec_smul, hv'_eig i, (Finset.mem_filter.mp hi).2, smul_comm])
      hsum
    intro i
    have hfib0 : ∑ j : {k : Fin n // k ∈ S (lam i)}, c j.1 • v' j.1 = 0 := by
      rw [Finset.sum_coe_sort (S (lam i)) (fun k ↦ c k • v' k)]
      exact hμ0 (lam i) (Finset.mem_image_of_mem lam (Finset.mem_univ i))
    exact Fintype.linearIndependent_iff.mp (hv'_lin_fiber (lam i))
      (fun j ↦ c j.1) hfib0 ⟨i, hmem_S i⟩
  exact ⟨v', π, hv'_lin, (isSelfConjugateInvolution_iff π lam v').mpr ⟨hπ_inv, hlam_π, hv'_conj⟩,
    hv'_eig⟩

/-- **Moore's theorem, existential eigenbasis equivalence (`thm:moore`)**: there exist a real
feedback `F` and a complex eigenbasis `v` of `A + B F` with eigenvalues `lam` if and only if there
exist a complex basis `v` and an involution `π` satisfying conditions (i), (ii), and (iii). -/
theorem moore_exists_eigenbasis_iff {p : Fin n → Type*} [∀ i, Fintype (p i)]
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {lam : Fin n → ℂ}
    {N : ∀ i, Matrix (Fin n) (p i) ℂ} {M : ∀ i, Matrix (Fin m) (p i) ℂ}
    (hNM : ∀ i, IsKernelParam A B (lam i) (N i) (M i)) :
    (∃ (F : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → Fin n → ℂ),
      LinearIndependent ℂ v ∧
      ∀ i, ((A + B * F).map Complex.ofReal) *ᵥ v i = lam i • v i) ↔
    (∃ (v : Fin n → Fin n → ℂ) (π : Fin n → Fin n),
      LinearIndependent ℂ v ∧
      IsSelfConjugateInvolution π lam v ∧
      ∀ i, v i ∈ LinearMap.range (N i).mulVecLin) := by
  constructor
  · rintro ⟨F, v, hv, hFv⟩
    obtain ⟨v', π, hv'_lin, hinv, hv'_eig⟩ :=
      exists_selfConjugate_eigenbasis_of_real (A + B * F) lam v hv hFv
    exact ⟨v', π, hv'_lin, hinv, moore_necessary_mem_range hNM ⟨F, hv'_eig⟩⟩
  · rintro ⟨v, π, hv, hinv, hrange⟩
    obtain ⟨F, hF⟩ := moore_sufficient hv hinv hNM hrange
    exact ⟨F, v, hv, fun i ↦ (hF i).1⟩

end MooreTheorem

/-! ### Section 4: Model-based feedback rectification (`prop:rect`) -/

section FeedbackRectification

variable {Q : Type*} {n m : ℕ}

/-- **Proposition `prop:rect` (Sufficient condition for feedback rectifiability)**: if
`lam : Fin n → Q → ℂ` satisfies tuple conjugacy `IsTupleConjugateInvolution π lam v` with
linearly independent `v₁, …, vₙ ∈ ℂⁿ` and `v_i ∈ ⋂_q im N_q(λ_{q,i})` for all `i`, then
`{(A_q, B_q)}_{q ∈ Q}` is feedback rectifiable with `{Λ_q}`. -/
theorem isFeedbackRectifiable_of_common_kerParam
    {A : Q → Matrix (Fin n) (Fin n) ℝ} {B : Q → Matrix (Fin n) (Fin m) ℝ}
    {lam : Fin n → Q → ℂ} {π : Fin n → Fin n} {v : Fin n → Fin n → ℂ}
    (hv : LinearIndependent ℂ v)
    (hinv : IsTupleConjugateInvolution π lam v)
    {p : Q → Fin n → Type*} [∀ q i, Fintype (p q i)]
    {N : ∀ q i, Matrix (Fin n) (p q i) ℂ} {M : ∀ q i, Matrix (Fin m) (p q i) ℂ}
    (hNM : ∀ q i, IsKernelParam (A q) (B q) (lam i q) (N q i) (M q i))
    (hrange : ∀ i q, v i ∈ LinearMap.range (N q i).mulVecLin) :
    IsFeedbackRectifiable A B lam := by
  classical
  rcases (isTupleConjugateInvolution_iff π lam v).mp hinv with ⟨hπ, hlam_conj, hv_conj⟩
  have hmode : ∀ q : Q, ∃ Fq : Matrix (Fin m) (Fin n) ℝ,
      ∀ i, ((A q + B q * Fq).map Complex.ofReal) *ᵥ v i = lam i q • v i := fun q ↦ by
    have hinv_q : IsSelfConjugateInvolution π (fun i ↦ lam i q) v :=
      (isSelfConjugateInvolution_iff π _ v).mpr ⟨hπ, fun i ↦ hlam_conj i q, hv_conj⟩
    obtain ⟨Fq, hFq⟩ := moore_sufficient hv hinv_q (hNM q) (fun i ↦ hrange i q)
    exact ⟨Fq, fun i ↦ (hFq i).1⟩
  choose F hF using hmode
  rw [isFeedbackRectifiable_def]
  exact ⟨F, v, hv, fun i q ↦ hF q i⟩

/-- Existential variant of `prop:rect` over a target set `D ⊂ ℂ^Q`. -/
theorem isFeedbackRectifiableOver_of_common_kerParam
    {A : Q → Matrix (Fin n) (Fin n) ℝ} {B : Q → Matrix (Fin n) (Fin m) ℝ}
    {D : Set (Q → ℂ)} {lam : Fin n → Q → ℂ} (hlam : ∀ i, lam i ∈ D)
    {π : Fin n → Fin n} {v : Fin n → Fin n → ℂ}
    (hv : LinearIndependent ℂ v)
    (hinv : IsTupleConjugateInvolution π lam v)
    {p : Q → Fin n → Type*} [∀ q i, Fintype (p q i)]
    {N : ∀ q i, Matrix (Fin n) (p q i) ℂ} {M : ∀ q i, Matrix (Fin m) (p q i) ℂ}
    (hNM : ∀ q i, IsKernelParam (A q) (B q) (lam i q) (N q i) (M q i))
    (hrange : ∀ i q, v i ∈ LinearMap.range (N q i).mulVecLin) :
    IsFeedbackRectifiableOver A B D := by
  rw [isFeedbackRectifiableOver_def]
  exact ⟨lam, hlam, isFeedbackRectifiable_of_common_kerParam hv hinv hNM hrange⟩

end FeedbackRectification

/-! ### Section 5: Source discrepancy counterexamples for `thm:moore` -/

section ErrataCounterexamples

/-- **Erratum counterexample (linear independence not forced for fixed `v`)**: for `n = 2, m = 1`,
`A = 0, B = 0, lam = 0` (self-conjugate under `id`), `v₀ = v₁ = [1, 0]ᵀ`, and `F = 0`, all
eigenpair equations `(A + B F) v_i = λ_i v_i` with `v_i ≠ 0` and condition (ii)
`IsSelfConjugateInvolution id lam v` hold, yet `{v₀, v₁}` is linearly dependent. -/
theorem counterexample_moore_fixed_v_necessity_linearIndependent :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ)
      (lam : Fin 2 → ℂ) (v : Fin 2 → Fin 2 → ℂ) (F : Matrix (Fin 1) (Fin 2) ℝ),
      IsSelfConjugateInvolution id lam v ∧
      (∀ i, ((A + B * F).map Complex.ofReal) *ᵥ v i = lam i • v i ∧ v i ≠ 0) ∧
      ¬ LinearIndependent ℂ v := by
  refine ⟨0, 0, 0, fun _ ↦ ![1, 0], 0, ?_, fun _ ↦ ⟨?_, ?_⟩, ?_⟩
  · rw [isSelfConjugateInvolution_iff]
    exact ⟨fun _ ↦ rfl, fun _ ↦ by simp, fun _ ↦ by ext r; fin_cases r <;> simp⟩
  · ext r; fin_cases r <;> simp
  · intro h; have h0 := congr_fun h 0; simp at h0
  · intro hlin
    have h0 : ∑ i : Fin 2, (![(1 : ℂ), -1] i) • (fun _ : Fin 2 ↦ ![(1 : ℂ), 0]) i = 0 := by
      ext r; fin_cases r <;> simp [Fin.sum_univ_two]
    have h1 := Fintype.linearIndependent_iff.mp hlin ![1, -1] h0 0
    simp at h1

/-- **Erratum counterexample (self-conjugate involution not forced for fixed `v`)**: for
`n = 1, m = 1`, `A = 0, B = 0, lam = 0` (self-conjugate), `v₀ = [i]`, and `F = 0`, `{v₀}` is
linearly independent and satisfies `(A + B F) v₀ = λ₀ v₀`, `v₀ ≠ 0`, yet no involution `π`
satisfies `IsSelfConjugateInvolution π lam v`. -/
theorem counterexample_moore_fixed_v_necessity_involution :
    ∃ (A : Matrix (Fin 1) (Fin 1) ℝ) (B : Matrix (Fin 1) (Fin 1) ℝ)
      (lam : Fin 1 → ℂ) (v : Fin 1 → Fin 1 → ℂ) (F : Matrix (Fin 1) (Fin 1) ℝ),
      (∃ π : Fin 1 → Fin 1, (∀ i, π (π i) = i) ∧ ∀ i, lam (π i) = star (lam i)) ∧
      LinearIndependent ℂ v ∧
      (∀ i, ((A + B * F).map Complex.ofReal) *ᵥ v i = lam i • v i ∧ v i ≠ 0) ∧
      ¬ ∃ π : Fin 1 → Fin 1, IsSelfConjugateInvolution π lam v := by
  refine ⟨0, 0, 0, fun _ ↦ ![Complex.I], 0, ⟨id, fun _ ↦ rfl, fun _ ↦ by simp⟩, ?_,
    fun _ ↦ ⟨?_, ?_⟩, ?_⟩
  · rw [Fintype.linearIndependent_iff]; intro c hc i; fin_cases i
    have h0 := congr_fun hc 0; simpa using h0
  · ext r; fin_cases r; simp
  · intro h; have h0 := congr_fun h 0; simp at h0
  · rintro ⟨π, hinv⟩
    rcases (isSelfConjugateInvolution_iff π 0 (fun _ ↦ ![Complex.I])).mp hinv with ⟨_, _, hv⟩
    have him := congr_arg Complex.im (congr_fun (hv 0) 0)
    simp at him
    linarith

/-- **Erratum counterexample (arbitrary kernel witnesses can yield non-real `F_ℂ`)**: when `B` is
not injective (`n = 1, m = 2`, `A = 0`, `B = [1, 0]`, `lam = 0`, `v₀ = [1]`), choosing
`N = [1, 0]`, `M = [[0, 0], [0, 1]]`, and `w₀ = [1, i]ᵀ` satisfies `IsKernelParam`,
`LinearIndependent ℂ v`, `IsSelfConjugateInvolution id lam v`, and `N w₀ = v₀`, yet the explicit
formula `F_ℂ = -[M w₀] [v₀]⁻¹` has nonzero imaginary part `(F_ℂ 1 0).im = -1 ≠ 0`. -/
theorem counterexample_moore_explicit_formula_nonreal :
    ∃ (A : Matrix (Fin 1) (Fin 1) ℝ) (B : Matrix (Fin 1) (Fin 2) ℝ)
      (lam : Fin 1 → ℂ) (v : Fin 1 → Fin 1 → ℂ)
      (N : Matrix (Fin 1) (Fin 2) ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ)
      (w : Fin 1 → Fin 2 → ℂ),
      (∀ i, IsKernelParam A B (lam i) N M) ∧
      LinearIndependent ℂ v ∧
      IsSelfConjugateInvolution id lam v ∧
      (∀ i, N *ᵥ w i = v i) ∧
      ((-(vecCols (fun i ↦ M *ᵥ w i)) * (vecCols v)⁻¹) 1 0).im ≠ 0 := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := 0
  let B : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
  let lam : Fin 1 → ℂ := 0
  let v : Fin 1 → Fin 1 → ℂ := fun _ ↦ ![1]
  let N : Matrix (Fin 1) (Fin 2) ℂ := !![1, 0]
  let M : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, 1]
  let w : Fin 1 → Fin 2 → ℂ := fun _ ↦ ![1, Complex.I]
  refine ⟨A, B, lam, v, N, M, w, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; rw [isKernelParam_iff]; ext x
    simp only [LinearMap.mem_ker, LinearMap.mem_range, Matrix.mulVecLin_apply]
    constructor
    · intro hx
      refine ⟨![x (Sum.inl 0), x (Sum.inr 1)], ?_⟩
      have hx0 : x (Sum.inr 0) = 0 := by
        simpa [A, B, lam, pencilMatrix_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
          Fin.sum_univ_two] using congr_fun hx 0
      ext (r | r) <;> fin_cases r <;>
        simp [N, M, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hx0]
    · rintro ⟨u, rfl⟩; ext r; fin_cases r
      simp [A, B, lam, N, M, pencilMatrix_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Fin.sum_univ_two]
  · rw [Fintype.linearIndependent_iff]; intro c hc i; fin_cases i
    simpa [v] using congr_fun hc 0
  · rw [isSelfConjugateInvolution_iff]
    exact ⟨fun _ ↦ rfl, fun _ ↦ by simp [lam], fun _ ↦ by ext r; fin_cases r; simp [v]⟩
  · intro i; ext r; fin_cases r; simp [N, w, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · have hV : vecCols v = (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      ext r c; fin_cases r; fin_cases c; simp [v]
    have hinv1 : (1 : Matrix (Fin 1) (Fin 1) ℂ)⁻¹ = 1 := by
      rw [← Matrix.one_mul (1 : Matrix (Fin 1) (Fin 1) ℂ)⁻¹, Matrix.mul_nonsing_inv _ (by simp)]
    rw [hV, hinv1, Matrix.mul_one]
    simp [M, w]

end ErrataCounterexamples

end Papers.arxiv_2607_19578

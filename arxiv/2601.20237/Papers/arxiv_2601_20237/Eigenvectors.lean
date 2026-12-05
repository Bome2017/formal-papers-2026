module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabor Lippner, Yujia Shi, "Fast state
   transfer via loop weights", arXiv:2601.20237 (v1), https://arxiv.org/abs/2601.20237. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_20237.Hamiltonian

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Symmetric and Alternating Eigenvectors and Characteristic Equations

Formalizes the characteristic equations $S(\theta) = Q$ and $A(\theta) = Q$, the closed-form
symmetric and alternating eigenvectors of $H = A_{\mathrm{path}} + Q \cdot D_{2, n-1}$ for
eigenvalues $\lambda = 2\cos\theta \in (-2, 2) \setminus \{0\}$, the complex unit-circle
coefficient symmetry claim, and the zero-eigenvalue counterexamples from Lippner and Shi,
*Fast state transfer via loop weights* (`arXiv:2601.20237v1`).

## Main declarations

- `symCharFn`: symmetric characteristic function
  $S(\theta) = \frac{-1}{2\cos\theta} + \cos\theta - \tan(\tfrac{k}{2}\theta)\sin\theta$.
- `altCharFn`: alternating characteristic function
  $A(\theta) = \frac{-1}{2\cos\theta} + \cos\theta + \cot(\tfrac{k}{2}\theta)\sin\theta$.
- `symEigVec`, `altEigVec`: unnormalized symmetric and alternating eigenvectors on `Fin (k + 3)`.
- `sym_coeff_form`, `alt_coeff_form`: Claim 2.1 and its alternating analogue.
- `symEigVec_isEigenvector`, `sym_eigenvector_char_eq`: Lemma 2.2 (`lem:sym_case`).
- `altEigVec_isEigenvector`, `alt_eigenvector_char_eq`: Lemma 2.5 (`lem:alt_case`).
- `sym_case_zero_eigenvalue_counterexample`, `alt_case_zero_eigenvalue_counterexample`:
  explicit $\lambda = 0$ counterexamples showing `lam ≠ 0` is necessary.

## Source correspondence

- Section 2.1 (Claim 2.1, `lem:sym_case`): `symCharFn`, `symEigVec`, `sym_coeff_form`,
  `symEigVec_isEigenvector`, `sym_eigenvector_char_eq`,
  `sym_case_zero_eigenvalue_counterexample`.
- Section 2.2 (`lem:alt_case`): `altCharFn`, `altEigVec`, `alt_coeff_form`,
  `altEigVec_isEigenvector`, `alt_eigenvector_char_eq`,
  `alt_case_zero_eigenvalue_counterexample`.
-/

public section

namespace Papers.arxiv_2601_20237

open Matrix SimpleGraph

/-- Symmetric characteristic function
$S(\theta) = \frac{-1}{2\cos\theta} + \cos\theta - \tan(\frac{k}{2}\theta)\sin\theta$. -/
noncomputable def symCharFn (k : ℕ) (θ : ℝ) : ℝ :=
  -1 / (2 * Real.cos θ) + Real.cos θ - Real.tan ((k : ℝ) / 2 * θ) * Real.sin θ

/-- Alternating characteristic function
$A(\theta) = \frac{-1}{2\cos\theta} + \cos\theta + \cot(\frac{k}{2}\theta)\sin\theta$. -/
noncomputable def altCharFn (k : ℕ) (θ : ℝ) : ℝ :=
  -1 / (2 * Real.cos θ) + Real.cos θ +
    (Real.cos ((k : ℝ) / 2 * θ) / Real.sin ((k : ℝ) / 2 * θ)) * Real.sin θ

/-- Unnormalized symmetric eigenvector candidate on `Fin (k + 3)` associated to angle `θ`:
$\bigl(\frac{\cos(k\theta/2)}{2\cos\theta}, \cos(\frac{k}{2}\theta),
\cos(\frac{k-2}{2}\theta), \dots, \cos(\frac{-k}{2}\theta),
\frac{\cos(k\theta/2)}{2\cos\theta}\bigr)$. -/
noncomputable def symEigVec (k : ℕ) (θ : ℝ) (r : Fin (k + 3)) : ℝ :=
  if r.val = 0 ∨ r.val = k + 2 then
    Real.cos ((k : ℝ) / 2 * θ) / (2 * Real.cos θ)
  else
    Real.cos (((k : ℝ) - 2 * ((r.val - 1 : ℕ) : ℝ)) / 2 * θ)

/-- Unnormalized alternating eigenvector candidate on `Fin (k + 3)` associated to angle `θ`:
$\bigl(\frac{\sin(k\theta/2)}{2\cos\theta}, \sin(\frac{k}{2}\theta),
\sin(\frac{k-2}{2}\theta), \dots, \sin(\frac{-k}{2}\theta),
\frac{-\sin(k\theta/2)}{2\cos\theta}\bigr)$. -/
noncomputable def altEigVec (k : ℕ) (θ : ℝ) (r : Fin (k + 3)) : ℝ :=
  if r.val = 0 then
    Real.sin ((k : ℝ) / 2 * θ) / (2 * Real.cos θ)
  else if r.val = k + 2 then
    -Real.sin ((k : ℝ) / 2 * θ) / (2 * Real.cos θ)
  else
    Real.sin (((k : ℝ) - 2 * ((r.val - 1 : ℕ) : ℝ)) / 2 * θ)

theorem symCharFn_def (k : ℕ) (θ : ℝ) :
    symCharFn k θ =
      -1 / (2 * Real.cos θ) + Real.cos θ - Real.tan ((k : ℝ) / 2 * θ) * Real.sin θ := by
  rfl

theorem altCharFn_def (k : ℕ) (θ : ℝ) :
    altCharFn k θ =
      -1 / (2 * Real.cos θ) + Real.cos θ +
        (Real.cos ((k : ℝ) / 2 * θ) / Real.sin ((k : ℝ) / 2 * θ)) * Real.sin θ := by
  rfl

theorem symEigVec_apply_zero (k : ℕ) (θ : ℝ) :
    symEigVec k θ ⟨0, Nat.zero_lt_succ _⟩ =
      Real.cos ((k : ℝ) / 2 * θ) / (2 * Real.cos θ) := by
  simp [symEigVec]

theorem symEigVec_apply_last (k : ℕ) (θ : ℝ) :
    symEigVec k θ ⟨k + 2, by omega⟩ =
      Real.cos ((k : ℝ) / 2 * θ) / (2 * Real.cos θ) := by
  simp [symEigVec]

theorem symEigVec_apply_inner {k : ℕ} (θ : ℝ) {j : ℕ} (hj : j ≤ k) :
    symEigVec k θ ⟨j + 1, by omega⟩ =
      Real.cos (((k : ℝ) - 2 * (j : ℝ)) / 2 * θ) := by
  unfold symEigVec
  rw [ite_eq_right_iff.mpr fun h ↦ by dsimp at h; omega]
  congr 3

theorem altEigVec_apply_zero (k : ℕ) (θ : ℝ) :
    altEigVec k θ ⟨0, Nat.zero_lt_succ _⟩ =
      Real.sin ((k : ℝ) / 2 * θ) / (2 * Real.cos θ) := by
  simp [altEigVec]

theorem altEigVec_apply_last (k : ℕ) (θ : ℝ) :
    altEigVec k θ ⟨k + 2, by omega⟩ =
      -Real.sin ((k : ℝ) / 2 * θ) / (2 * Real.cos θ) := by
  simp [altEigVec]

theorem altEigVec_apply_inner {k : ℕ} (θ : ℝ) {j : ℕ} (hj : j ≤ k) :
    altEigVec k θ ⟨j + 1, by omega⟩ =
      Real.sin (((k : ℝ) - 2 * (j : ℝ)) / 2 * θ) := by
  unfold altEigVec
  rw [ite_eq_right_iff.mpr fun h ↦ by dsimp at h; omega,
    ite_eq_right_iff.mpr fun h ↦ by dsimp at h; omega]
  congr 3

theorem symEigVec_isSymmetric (k : ℕ) (θ : ℝ) : IsSymmetricVec (symEigVec k θ) := by
  rw [isSymmetricVec_iff]
  intro r
  unfold symEigVec
  have hrev : r.rev.val = k + 2 - r.val := by simp [Fin.rev]
  by_cases h0 : r.val = 0
  · simp [h0]
  · by_cases hk2 : r.val = k + 2
    · simp [hk2]
    · have hr1 : ¬(r.rev.val = 0 ∨ r.rev.val = k + 2) := by omega
      have hr2 : ¬(r.val = 0 ∨ r.val = k + 2) := by omega
      simp only [hr1, hr2, ↓reduceIte]
      have hcast : ((r.rev.val - 1 : ℕ) : ℝ) = (k : ℝ) - ((r.val - 1 : ℕ) : ℝ) := by
        have hnat : r.rev.val - 1 + (r.val - 1) = k := by omega
        have hsum : ((r.rev.val - 1 : ℕ) : ℝ) + ((r.val - 1 : ℕ) : ℝ) = (k : ℝ) := by
          exact_mod_cast hnat
        linarith
      rw [hcast, ← Real.cos_neg]
      congr 1
      ring

theorem altEigVec_isAlternating (k : ℕ) (θ : ℝ) : IsAlternatingVec (altEigVec k θ) := by
  rw [isAlternatingVec_iff]
  intro r
  unfold altEigVec
  have hrev : r.rev.val = k + 2 - r.val := by simp [Fin.rev]
  by_cases h0 : r.val = 0
  · simp [h0, neg_div]
  · by_cases hk2 : r.val = k + 2
    · simp [hk2, neg_div]
    · have hr1 : r.rev.val ≠ 0 := by omega
      have hr2 : r.rev.val ≠ k + 2 := by omega
      simp only [h0, hk2, hr1, hr2, ↓reduceIte]
      have hcast : ((r.rev.val - 1 : ℕ) : ℝ) = (k : ℝ) - ((r.val - 1 : ℕ) : ℝ) := by
        have hnat : r.rev.val - 1 + (r.val - 1) = k := by omega
        have hsum : ((r.rev.val - 1 : ℕ) : ℝ) + ((r.val - 1 : ℕ) : ℝ) = (k : ℝ) := by
          exact_mod_cast hnat
        linarith
      rw [hcast, ← Real.sin_neg]
      congr 1
      ring

theorem symEigVec_ne_zero {k : ℕ} {θ : ℝ} (hc : Real.cos ((k : ℝ) / 2 * θ) ≠ 0) :
    symEigVec k θ ≠ 0 := by
  intro h
  have h1 := congrFun h ⟨1, by omega⟩
  rw [symEigVec_apply_inner θ (Nat.zero_le k)] at h1
  have harg : (((k : ℝ) - 2 * (0 : ℕ)) / 2 * θ) = (k : ℝ) / 2 * θ := by ring
  rw [harg] at h1
  exact hc h1

theorem altEigVec_ne_zero {k : ℕ} {θ : ℝ} (hs : Real.sin ((k : ℝ) / 2 * θ) ≠ 0) :
    altEigVec k θ ≠ 0 := by
  intro h
  have h1 := congrFun h ⟨1, by omega⟩
  rw [altEigVec_apply_inner θ (Nat.zero_le k)] at h1
  have harg : (((k : ℝ) - 2 * (0 : ℕ)) / 2 * θ) = (k : ℝ) / 2 * θ := by ring
  rw [harg] at h1
  exact hs h1

/-- **Lemma 2.2 (`lem:sym_case`, converse)**: If $\cos\theta \ne 0$, $\cos(k\theta/2) \ne 0$,
and $S(\theta) = Q$, then `symEigVec k θ` is a symmetric eigenvector of
`chainHamiltonian (k + 3) Q` with eigenvalue $\lambda = 2\cos\theta$. -/
theorem symEigVec_isEigenvector {k : ℕ} (hk : 1 ≤ k) {Q θ : ℝ}
    (hcos : Real.cos θ ≠ 0) (hc : Real.cos ((k : ℝ) / 2 * θ) ≠ 0)
    (hQ : symCharFn k θ = Q) :
    chainHamiltonian (k + 3) Q *ᵥ symEigVec k θ = (2 * Real.cos θ) • symEigVec k θ := by
  obtain ⟨hc0, hc1, hcmid, hck1, hck2⟩ :=
    chainHamiltonian_mulVec_coord hk Q (symEigVec k θ)
  have hsym := (isSymmetricVec_iff _).mp (symEigVec_isSymmetric k θ)
  set α : ℝ := (k : ℝ) / 2 * θ
  have hv0 : symEigVec k θ ⟨0, by omega⟩ = Real.cos α / (2 * Real.cos θ) :=
    symEigVec_apply_zero k θ
  have hv1 : symEigVec k θ ⟨1, by omega⟩ = Real.cos α := by
    simpa [α] using symEigVec_apply_inner θ (Nat.zero_le k)
  have hv2 : symEigVec k θ ⟨2, by omega⟩ = Real.cos (α - θ) := by
    have h := symEigVec_apply_inner θ hk
    rwa [show (((k : ℝ) - 2 * (1 : ℕ)) / 2 * θ) = α - θ by dsimp [α]; push_cast; ring] at h
  have hrow1 : symEigVec k θ ⟨0, by omega⟩ + Q * symEigVec k θ ⟨1, by omega⟩ +
      symEigVec k θ ⟨2, by omega⟩ = (2 * Real.cos θ) * symEigVec k θ ⟨1, by omega⟩ := by
    rw [hv0, hv1, hv2, ← hQ, symCharFn_def, Real.tan_eq_sin_div_cos, Real.cos_sub]
    change Real.cos α / (2 * Real.cos θ) +
        (-1 / (2 * Real.cos θ) + Real.cos θ - Real.sin α / Real.cos α * Real.sin θ) *
          Real.cos α +
        (Real.cos α * Real.cos θ + Real.sin α * Real.sin θ) =
      2 * Real.cos θ * Real.cos α
    field_simp [hcos, hc]
    ring
  ext r
  simp only [Pi.smul_apply, smul_eq_mul]
  by_cases hr0 : r.val = 0
  · have hr_eq : r = ⟨0, by omega⟩ := Fin.ext hr0
    rw [hr_eq, hc0, hv0, hv1]
    field_simp [hcos]
  · by_cases hr1 : r.val = 1
    · have hr_eq : r = ⟨1, by omega⟩ := Fin.ext hr1
      rw [hr_eq, hc1, hrow1]
    · by_cases hrk2 : r.val = k + 2
      · have hr_eq : r = ⟨k + 2, by omega⟩ := Fin.ext hrk2
        rw [hr_eq, hck2]
        have hrev1 : (⟨k + 1, by omega⟩ : Fin (k + 3)).rev = ⟨1, by omega⟩ := by
          ext; simp [Fin.rev]
        have hrev2 : (⟨k + 2, by omega⟩ : Fin (k + 3)).rev = ⟨0, by omega⟩ := by
          ext; simp [Fin.rev]
        rw [hsym ⟨k + 1, by omega⟩, hsym ⟨k + 2, by omega⟩, hrev1, hrev2, hv0, hv1]
        field_simp [hcos]
      · by_cases hrk1 : r.val = k + 1
        · have hr_eq : r = ⟨k + 1, by omega⟩ := Fin.ext hrk1
          rw [hr_eq, hck1]
          have hrev_k : (⟨k, by omega⟩ : Fin (k + 3)).rev = ⟨2, by omega⟩ := by
            ext; simp [Fin.rev]
          have hrev_k1 : (⟨k + 1, by omega⟩ : Fin (k + 3)).rev = ⟨1, by omega⟩ := by
            ext; simp [Fin.rev]
          have hrev_k2 : (⟨k + 2, by omega⟩ : Fin (k + 3)).rev = ⟨0, by omega⟩ := by
            ext; simp [Fin.rev]
          rw [hsym ⟨k, by omega⟩, hsym ⟨k + 1, by omega⟩, hsym ⟨k + 2, by omega⟩,
            hrev_k, hrev_k1, hrev_k2]
          linarith [hrow1]
        · set j : ℕ := r.val - 1
          have hj1 : 1 ≤ j := by omega
          have hjk : j < k := by omega
          have hr_eq : r = ⟨j + 1, by omega⟩ := Fin.ext (by dsimp [j]; omega)
          rw [hr_eq, hcmid j hj1 hjk]
          have hvj0 : symEigVec k θ ⟨j, by omega⟩ =
              Real.cos (((k : ℝ) - 2 * ((j - 1 : ℕ) : ℝ)) / 2 * θ) := by
            have h := symEigVec_apply_inner θ (show j - 1 ≤ k by omega)
            rwa [show (⟨(j - 1) + 1, by omega⟩ : Fin (k + 3)) = ⟨j, by omega⟩ from
              Fin.ext (by dsimp; omega)] at h
          have hvj1 := symEigVec_apply_inner θ (show j ≤ k by omega)
          have hvj2 := symEigVec_apply_inner θ (show j + 1 ≤ k by omega)
          rw [hvj0, hvj1, hvj2]
          have hj_cast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
            have hsub : (j - 1) + 1 = j := by omega
            have hsum : ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by exact_mod_cast hsub
            linarith
          have ha0 : ((k : ℝ) - 2 * ((j - 1 : ℕ) : ℝ)) / 2 * θ =
              ((k : ℝ) - 2 * (j : ℝ)) / 2 * θ + θ := by
            rw [hj_cast]; ring
          have ha2 : ((k : ℝ) - 2 * ((j + 1 : ℕ) : ℝ)) / 2 * θ =
              ((k : ℝ) - 2 * (j : ℝ)) / 2 * θ - θ := by
            push_cast; ring
          rw [ha0, ha2, Real.cos_add, Real.cos_sub]
          ring

/-- **Lemma 2.5 (`lem:alt_case`, converse)**: If $\cos\theta \ne 0$, $\sin(k\theta/2) \ne 0$,
and $A(\theta) = Q$, then `altEigVec k θ` is an alternating eigenvector of
`chainHamiltonian (k + 3) Q` with eigenvalue $\lambda = 2\cos\theta$. -/
theorem altEigVec_isEigenvector {k : ℕ} (hk : 1 ≤ k) {Q θ : ℝ}
    (hcos : Real.cos θ ≠ 0) (hs : Real.sin ((k : ℝ) / 2 * θ) ≠ 0)
    (hQ : altCharFn k θ = Q) :
    chainHamiltonian (k + 3) Q *ᵥ altEigVec k θ = (2 * Real.cos θ) • altEigVec k θ := by
  obtain ⟨hc0, hc1, hcmid, hck1, hck2⟩ :=
    chainHamiltonian_mulVec_coord hk Q (altEigVec k θ)
  have halt := (isAlternatingVec_iff _).mp (altEigVec_isAlternating k θ)
  set α : ℝ := (k : ℝ) / 2 * θ
  have hv0 : altEigVec k θ ⟨0, by omega⟩ = Real.sin α / (2 * Real.cos θ) :=
    altEigVec_apply_zero k θ
  have hv1 : altEigVec k θ ⟨1, by omega⟩ = Real.sin α := by
    simpa [α] using altEigVec_apply_inner θ (Nat.zero_le k)
  have hv2 : altEigVec k θ ⟨2, by omega⟩ = Real.sin (α - θ) := by
    have h := altEigVec_apply_inner θ hk
    rwa [show (((k : ℝ) - 2 * (1 : ℕ)) / 2 * θ) = α - θ by dsimp [α]; push_cast; ring] at h
  have hrow1 : altEigVec k θ ⟨0, by omega⟩ + Q * altEigVec k θ ⟨1, by omega⟩ +
      altEigVec k θ ⟨2, by omega⟩ = (2 * Real.cos θ) * altEigVec k θ ⟨1, by omega⟩ := by
    rw [hv0, hv1, hv2, ← hQ, altCharFn_def, Real.sin_sub]
    change Real.sin α / (2 * Real.cos θ) +
        (-1 / (2 * Real.cos θ) + Real.cos θ + Real.cos α / Real.sin α * Real.sin θ) *
          Real.sin α +
        (Real.sin α * Real.cos θ - Real.cos α * Real.sin θ) =
      2 * Real.cos θ * Real.sin α
    field_simp [hcos, hs]
    ring
  ext r
  simp only [Pi.smul_apply, smul_eq_mul]
  by_cases hr0 : r.val = 0
  · have hr_eq : r = ⟨0, by omega⟩ := Fin.ext hr0
    rw [hr_eq, hc0, hv0, hv1]
    field_simp [hcos]
  · by_cases hr1 : r.val = 1
    · have hr_eq : r = ⟨1, by omega⟩ := Fin.ext hr1
      rw [hr_eq, hc1, hrow1]
    · by_cases hrk2 : r.val = k + 2
      · have hr_eq : r = ⟨k + 2, by omega⟩ := Fin.ext hrk2
        rw [hr_eq, hck2]
        have hrev1 : (⟨k + 1, by omega⟩ : Fin (k + 3)).rev = ⟨1, by omega⟩ := by
          ext; simp [Fin.rev]
        have hrev2 : (⟨k + 2, by omega⟩ : Fin (k + 3)).rev = ⟨0, by omega⟩ := by
          ext; simp [Fin.rev]
        rw [halt ⟨k + 1, by omega⟩, halt ⟨k + 2, by omega⟩, hrev1, hrev2, hv0, hv1]
        field_simp [hcos]
      · by_cases hrk1 : r.val = k + 1
        · have hr_eq : r = ⟨k + 1, by omega⟩ := Fin.ext hrk1
          rw [hr_eq, hck1]
          have hrev_k : (⟨k, by omega⟩ : Fin (k + 3)).rev = ⟨2, by omega⟩ := by
            ext; simp [Fin.rev]
          have hrev_k1 : (⟨k + 1, by omega⟩ : Fin (k + 3)).rev = ⟨1, by omega⟩ := by
            ext; simp [Fin.rev]
          have hrev_k2 : (⟨k + 2, by omega⟩ : Fin (k + 3)).rev = ⟨0, by omega⟩ := by
            ext; simp [Fin.rev]
          rw [halt ⟨k, by omega⟩, halt ⟨k + 1, by omega⟩, halt ⟨k + 2, by omega⟩,
            hrev_k, hrev_k1, hrev_k2]
          linarith [hrow1]
        · set j : ℕ := r.val - 1
          have hj1 : 1 ≤ j := by omega
          have hjk : j < k := by omega
          have hr_eq : r = ⟨j + 1, by omega⟩ := Fin.ext (by dsimp [j]; omega)
          rw [hr_eq, hcmid j hj1 hjk]
          have hvj0 : altEigVec k θ ⟨j, by omega⟩ =
              Real.sin (((k : ℝ) - 2 * ((j - 1 : ℕ) : ℝ)) / 2 * θ) := by
            have h := altEigVec_apply_inner θ (show j - 1 ≤ k by omega)
            rwa [show (⟨(j - 1) + 1, by omega⟩ : Fin (k + 3)) = ⟨j, by omega⟩ from
              Fin.ext (by dsimp; omega)] at h
          have hvj1 := altEigVec_apply_inner θ (show j ≤ k by omega)
          have hvj2 := altEigVec_apply_inner θ (show j + 1 ≤ k by omega)
          rw [hvj0, hvj1, hvj2]
          have hj_cast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
            have hsub : (j - 1) + 1 = j := by omega
            have hsum : ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by exact_mod_cast hsub
            linarith
          have ha0 : ((k : ℝ) - 2 * ((j - 1 : ℕ) : ℝ)) / 2 * θ =
              ((k : ℝ) - 2 * (j : ℝ)) / 2 * θ + θ := by
            rw [hj_cast]; ring
          have ha2 : ((k : ℝ) - 2 * ((j + 1 : ℕ) : ℝ)) / 2 * θ =
              ((k : ℝ) - 2 * (j : ℝ)) / 2 * θ - θ := by
            push_cast; ring
          rw [ha0, ha2, Real.sin_add, Real.sin_sub]
          ring

private lemma eigenvector_zero_ne_zero {k : ℕ} (hk : 1 ≤ k) {Q lam : ℝ}
    {φ : Fin (k + 3) → ℝ} (hφ : φ ≠ 0)
    (heig : chainHamiltonian (k + 3) Q *ᵥ φ = lam • φ) :
    φ ⟨0, by omega⟩ ≠ 0 := by
  intro h0
  obtain ⟨hc0, hc1, hcmid, hck1, _⟩ := chainHamiltonian_mulVec_coord hk Q φ
  have hcoord : ∀ r : Fin (k + 3), (chainHamiltonian (k + 3) Q *ᵥ φ) r = lam * φ r :=
    fun r ↦ by simpa [Pi.smul_apply, smul_eq_mul] using congrFun heig r
  have h1 : φ ⟨1, by omega⟩ = 0 := by
    have h := hcoord ⟨0, by omega⟩
    rw [hc0, h0, mul_zero] at h
    exact h
  have h2 : φ ⟨2, by omega⟩ = 0 := by
    have h := hcoord ⟨1, by omega⟩
    rw [hc1, h0, h1] at h
    linarith
  have hle : ∀ m : ℕ, (hm : m ≤ k + 1) → φ ⟨m, by omega⟩ = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hmpos
      · exact h0
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hmpos) with rfl | hm2
        · exact h1
        · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm2) with rfl | hm3
          · exact h2
          · set j : ℕ := m - 2
            have hj1 : 1 ≤ j := by omega
            have hjk : j < k := by omega
            have hm_eq : (⟨m, by omega⟩ : Fin (k + 3)) = ⟨j + 2, by omega⟩ :=
              Fin.ext (by dsimp [j]; omega)
            have hstep := hcoord ⟨j + 1, by omega⟩
            rw [hcmid j hj1 hjk] at hstep
            have hprev0 : φ ⟨j, by omega⟩ = 0 := ih j (by omega) (by omega)
            have hprev1 : φ ⟨j + 1, by omega⟩ = 0 := ih (j + 1) (by omega) (by omega)
            rw [hprev0, hprev1] at hstep
            rw [hm_eq]
            linarith
  have hk2 : φ ⟨k + 2, by omega⟩ = 0 := by
    have h := hcoord ⟨k + 1, by omega⟩
    rw [hck1, hle k (by omega), hle (k + 1) le_rfl] at h
    linarith
  apply hφ
  ext r
  rcases eq_or_lt_of_le (show r.val ≤ k + 2 by omega) with hr | hlt
  · exact (Fin.ext hr : r = ⟨k + 2, by omega⟩) ▸ hk2
  · exact (Fin.ext rfl : r = ⟨r.val, by omega⟩) ▸ hle r.val (by omega)

private lemma recurrence_solution_complex {k : ℕ} (hk : 1 ≤ k) {Q lam θ : ℝ}
    {ψ : Fin (k + 3) → ℝ} (heig : chainHamiltonian (k + 3) Q *ᵥ ψ = lam • ψ)
    (hlam_eq : lam = 2 * Real.cos θ) (hsin : Real.sin θ ≠ 0) :
    let ρ : ℂ := Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)
    ∃ C : ℂ, ∀ j : ℕ, (hj : j ≤ k) →
      (ψ ⟨j + 1, by omega⟩ : ℂ) = C * ρ ^ j + star C * (star ρ) ^ j := by
  intro ρ
  obtain ⟨_, _, hcmid, _, _⟩ := chainHamiltonian_mulVec_coord hk Q ψ
  have hcoord : ∀ r : Fin (k + 3), (chainHamiltonian (k + 3) Q *ᵥ ψ) r = lam * ψ r :=
    fun r ↦ by simpa [Pi.smul_apply, smul_eq_mul] using congrFun heig r
  have hρ_conj : star ρ = Complex.exp ((θ : ℂ) * Complex.I) := by
    dsimp [ρ]
    change (starRingEnd ℂ) (Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)) = _
    rw [← Complex.exp_conj]
    simp [Complex.conj_ofReal]
  have hρ_sum : ρ + star ρ = (lam : ℂ) := by
    rw [hρ_conj]
    dsimp [ρ]
    rw [Complex.exp_mul_I, Complex.exp_mul_I, hlam_eq]
    simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    push_cast
    ring
  have hρ_mul : ρ * star ρ = 1 := by
    rw [hρ_conj]
    dsimp [ρ]
    rw [← Complex.exp_add]
    simp
  have hρ_diff_ne : ρ - star ρ ≠ 0 := by
    rw [hρ_conj]
    dsimp [ρ]
    rw [Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
    intro h0
    have him := congrArg Complex.im h0
    simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.neg_im, Complex.neg_re,
      Complex.zero_im] at him
    apply hsin
    linarith
  let a0 : ℝ := ψ ⟨1, by omega⟩
  let a1 : ℝ := ψ ⟨2, by omega⟩
  let C : ℂ := ((a1 : ℂ) - (a0 : ℂ) * star ρ) / (ρ - star ρ)
  have hC_star : star C = ((a0 : ℂ) * ρ - (a1 : ℂ)) / (ρ - star ρ) := by
    have hsr : ∀ x : ℝ, star (x : ℂ) = (x : ℂ) := fun x ↦ by simp
    have hconj_den : star (ρ - star ρ) = -(ρ - star ρ) := by simp [star_sub]
    rw [show C = ((a1 : ℂ) - (a0 : ℂ) * star ρ) / (ρ - star ρ) from rfl, star_div₀, hconj_den]
    simp only [star_sub, star_mul, hsr, star_star]
    rw [div_neg, ← neg_div]
    ring
  refine ⟨C, ?_⟩
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hjpos
    · change (a0 : ℂ) = C * ρ ^ 0 + star C * (star ρ) ^ 0
      rw [pow_zero, pow_zero, mul_one, mul_one, hC_star]
      dsimp [C]
      rw [← add_div, eq_div_iff (show ρ - (starRingEnd ℂ) ρ ≠ 0 from hρ_diff_ne)]
      ring
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hjpos) with rfl | hj2
      · change (a1 : ℂ) = C * ρ ^ 1 + star C * (star ρ) ^ 1
        rw [pow_one, pow_one, hC_star]
        dsimp [C]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
          eq_div_iff (show ρ - (starRingEnd ℂ) ρ ≠ 0 from hρ_diff_ne)]
        ring
      · set m : ℕ := j - 2
        have hm1 : 1 ≤ m + 1 := by omega
        have hmk : m + 1 < k := by omega
        have hj_eq : j = m + 2 := by omega
        have hrec := hcoord ⟨m + 2, by omega⟩
        rw [show (⟨m + 2, by omega⟩ : Fin (k + 3)) = ⟨(m + 1) + 1, by omega⟩ from rfl,
          hcmid (m + 1) hm1 hmk] at hrec
        have hrecℂ : (ψ ⟨j + 1, by omega⟩ : ℂ) =
            (lam : ℂ) * (ψ ⟨m + 2, by omega⟩ : ℂ) - (ψ ⟨m + 1, by omega⟩ : ℂ) := by
          have hreal : ψ ⟨j + 1, by omega⟩ =
              lam * ψ ⟨m + 2, by omega⟩ - ψ ⟨m + 1, by omega⟩ := by
            have hj3 : (⟨(m + 1) + 2, by omega⟩ : Fin (k + 3)) = ⟨j + 1, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hj3] at hrec
            linarith
          exact_mod_cast hreal
        have ihm0 := ih m (by omega) (by omega)
        have ihm1 := ih (m + 1) (by omega) (by omega)
        rw [hrecℂ, ihm1, ihm0, ← hρ_sum, hj_eq]
        have hρ_sq : (ρ + star ρ) * ρ ^ (m + 1) - ρ ^ m = ρ ^ (m + 2) := by
          calc
            (ρ + star ρ) * ρ ^ (m + 1) - ρ ^ m =
                ρ ^ (m + 2) + (ρ * star ρ - 1) * ρ ^ m := by ring
            _ = ρ ^ (m + 2) := by rw [hρ_mul]; ring
        have hρs_sq : (ρ + star ρ) * (star ρ) ^ (m + 1) - (star ρ) ^ m = (star ρ) ^ (m + 2) := by
          calc
            (ρ + star ρ) * (star ρ) ^ (m + 1) - (star ρ) ^ m =
                (star ρ) ^ (m + 2) + (ρ * star ρ - 1) * (star ρ) ^ m := by ring
            _ = (star ρ) ^ (m + 2) := by rw [hρ_mul]; ring
        calc
          (ρ + star ρ) * (C * ρ ^ (m + 1) + star C * (star ρ) ^ (m + 1)) -
              (C * ρ ^ m + star C * (star ρ) ^ m) =
              C * ((ρ + star ρ) * ρ ^ (m + 1) - ρ ^ m) +
                star C * ((ρ + star ρ) * (star ρ) ^ (m + 1) - (star ρ) ^ m) := by ring
          _ = C * ρ ^ (m + 2) + star C * (star ρ) ^ (m + 2) := by rw [hρ_sq, hρs_sq]

private lemma unit_mul_star {μ : ℂ} (hμ : ‖μ‖ = 1) : μ * star μ = 1 := by
  have hns : Complex.normSq μ = 1 := by
    rw [Complex.normSq_eq_norm_sq, hμ, one_pow]
  rw [Complex.star_def, Complex.mul_conj, hns, Complex.ofReal_one]

private lemma star_unit_pow_shift {μ : ℂ} (hμs : μ * star μ = 1) {j k : ℕ} (hjk : j ≤ k) :
    star (μ ^ (2 * j) * (star μ) ^ k) = μ ^ (2 * (k - j)) * (star μ) ^ k := by
  have hμk : (μ * star μ) ^ (2 * (k - j)) = 1 := by rw [hμs, one_pow]
  have hpow : 2 * j + 2 * (k - j) = 2 * k := by omega
  have hadd : (star μ) ^ (2 * j) * (star μ) ^ (2 * (k - j)) = (star μ) ^ (2 * k) := by
    rw [← pow_add, hpow]
  have hk1 : (μ * star μ) ^ k = 1 := by rw [hμs, one_pow]
  calc
    star (μ ^ (2 * j) * (star μ) ^ k) = (star μ) ^ (2 * j) * μ ^ k := by simp [star_pow]
    _ = (star μ) ^ (2 * j) * μ ^ k * (μ * star μ) ^ (2 * (k - j)) := by rw [hμk, mul_one]
    _ = μ ^ k * μ ^ (2 * (k - j)) * ((star μ) ^ (2 * j) * (star μ) ^ (2 * (k - j))) := by
        rw [mul_pow]; ring
    _ = μ ^ k * μ ^ (2 * (k - j)) * (star μ) ^ (2 * k) := by rw [hadd]
    _ = μ ^ (2 * (k - j)) * (star μ) ^ k * (μ * star μ) ^ k := by
        rw [mul_pow, show 2 * k = k + k by omega, pow_add]; ring
    _ = μ ^ (2 * (k - j)) * (star μ) ^ k := by rw [hk1, mul_one]

private lemma exists_witness_pow_sub_ne {k : ℕ} (hk : 1 ≤ k) {ρ : ℂ} (hρ2 : ρ ^ 2 ≠ 1) :
    ∃ j : ℕ, j ≤ k ∧ ρ ^ j ≠ ρ ^ (k - j) := by
  by_cases h0 : ρ ^ 0 ≠ ρ ^ k
  · exact ⟨0, Nat.zero_le k, h0⟩
  · push Not at h0
    have hρk : ρ ^ k = 1 := by simpa using h0.symm
    rcases eq_or_lt_of_le hk with rfl | _
    · exfalso
      apply hρ2
      rw [pow_one] at hρk
      rw [hρk, one_pow]
    · refine ⟨1, hk, fun h1 ↦ hρ2 ?_⟩
      have hmul : ρ * ρ ^ (k - 1) = ρ ^ k := by
        rw [← pow_succ', Nat.sub_add_cancel hk]
      rw [pow_one] at h1
      rw [← h1, ← sq, hρk] at hmul
      exact hmul

private lemma exists_witness_pow_add_ne {k : ℕ} (hk : 1 ≤ k) {ρ : ℂ} (hρ2 : ρ ^ 2 ≠ 1) :
    ∃ j : ℕ, j ≤ k ∧ ρ ^ j + ρ ^ (k - j) ≠ 0 := by
  by_cases h0 : ρ ^ 0 + ρ ^ k ≠ 0
  · exact ⟨0, Nat.zero_le k, h0⟩
  · push Not at h0
    have hρk : ρ ^ k = -1 := by
      rw [pow_zero] at h0
      exact eq_neg_of_add_eq_zero_right h0
    rcases eq_or_lt_of_le hk with rfl | _
    · exfalso
      apply hρ2
      rw [pow_one] at hρk
      rw [hρk]
      norm_num
    · refine ⟨1, hk, fun h1 ↦ hρ2 ?_⟩
      have hmul : ρ * ρ ^ (k - 1) = ρ ^ k := by
        rw [← pow_succ', Nat.sub_add_cancel hk]
      rw [pow_one] at h1
      have h1' : ρ ^ (k - 1) = -ρ := eq_neg_of_add_eq_zero_right h1
      rw [h1', hρk] at hmul
      have hneg : -(ρ ^ 2) = -1 := by
        calc
          -(ρ ^ 2) = ρ * -ρ := by ring
          _ = -1 := hmul
      exact neg_inj.mp hneg

/-- **Claim 2.1**: Let `μ` be a unit complex number with `μ ^ 2 = ρ` and `ρ ^ 2 ≠ 1`.
If `C : ℂ` satisfies the reflection-symmetry condition
`C * ρ ^ j + star C * (star ρ) ^ j = C * ρ ^ (k - j) + star C * (star ρ) ^ (k - j)` for all
`j ≤ k` (with `1 ≤ k`), then `C = (r : ℂ) * (star μ) ^ k` for some `r : ℝ`. -/
theorem sym_coeff_form {k : ℕ} (hk : 1 ≤ k) {μ ρ C : ℂ} (hμ : ‖μ‖ = 1) (hsq : μ ^ 2 = ρ)
    (hρ2 : ρ ^ 2 ≠ 1)
    (hsym : ∀ j : ℕ, j ≤ k →
      C * ρ ^ j + star C * (star ρ) ^ j =
        C * ρ ^ (k - j) + star C * (star ρ) ^ (k - j)) :
    ∃ r : ℝ, C = (r : ℂ) * (star μ) ^ k := by
  have hμs : μ * star μ = 1 := unit_mul_star hμ
  obtain ⟨j, hjk, hj_ne⟩ := exists_witness_pow_sub_ne hk hρ2
  let z : ℂ := C * μ ^ k
  let w : ℂ := μ ^ (2 * j) * (star μ) ^ k
  have hstar_w : star w = μ ^ (2 * (k - j)) * (star μ) ^ k := star_unit_pow_shift hμs hjk
  have hw_diff : w - star w ≠ 0 := by
    intro h0
    apply hj_ne
    have hEq : w = star w := sub_eq_zero.mp h0
    have hmul := congrArg (· * μ ^ k) hEq
    rw [hstar_w] at hmul
    dsimp [w] at hmul
    have hmk : (star μ) ^ k * μ ^ k = 1 := by rw [← mul_pow, mul_comm, hμs, one_pow]
    have h2 : μ ^ (2 * j) = μ ^ (2 * (k - j)) := by
      calc
        μ ^ (2 * j) = μ ^ (2 * j) * ((star μ) ^ k * μ ^ k) := by rw [hmk, mul_one]
        _ = μ ^ (2 * j) * (star μ) ^ k * μ ^ k := by ring
        _ = μ ^ (2 * (k - j)) * (star μ) ^ k * μ ^ k := hmul
        _ = μ ^ (2 * (k - j)) * ((star μ) ^ k * μ ^ k) := by ring
        _ = μ ^ (2 * (k - j)) := by rw [hmk, mul_one]
    simpa [← hsq, pow_mul] using h2
  have him_w : w.im ≠ 0 := by
    intro him0
    apply hw_diff
    apply Complex.ext
    · simp
    · simp [him0]
  have hmk : μ ^ k * (star μ) ^ k = 1 := by rw [← mul_pow, hμs, one_pow]
  have hdiff : C * (ρ ^ j - ρ ^ (k - j)) = z * (w - star w) := by
    calc
      C * (ρ ^ j - ρ ^ (k - j)) =
          C * (μ ^ k * (star μ) ^ k) * (μ ^ (2 * j) - μ ^ (2 * (k - j))) := by
        rw [hmk, mul_one, ← hsq, pow_mul, pow_mul]
      _ = z * (w - star w) := by
        rw [hstar_w]
        dsimp [z, w]
        ring
  have hre0 : (C * (ρ ^ j - ρ ^ (k - j))).re = 0 := by
    have hs := hsym j hjk
    have hconj1 : C * ρ ^ j + star C * (star ρ) ^ j = C * ρ ^ j + star (C * ρ ^ j) := by
      simp [star_mul, star_pow, mul_comm]
    have hconj2 : C * ρ ^ (k - j) + star C * (star ρ) ^ (k - j) =
        C * ρ ^ (k - j) + star (C * ρ ^ (k - j)) := by
      simp [star_mul, star_pow, mul_comm]
    rw [hconj1, hconj2] at hs
    have hre := congrArg Complex.re hs
    have hre_star : ∀ z : ℂ, (star z).re = z.re := fun z ↦ by simp
    simp only [Complex.add_re, hre_star] at hre
    rw [mul_sub, Complex.sub_re]
    linarith
  have hz_im : z.im = 0 := by
    rw [hdiff] at hre0
    have hzw : (z * (w - star w)).re = -2 * z.im * w.im := by
      simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.star_def,
        Complex.conj_re, Complex.conj_im]
      ring
    rw [hzw] at hre0
    have hmul0 : z.im * w.im = 0 := by linarith
    exact (mul_eq_zero.mp hmul0).resolve_right him_w
  refine ⟨z.re, ?_⟩
  have hz_real : (z.re : ℂ) = z := Complex.ext rfl (by simp [hz_im])
  calc
    C = C * (μ ^ k * (star μ) ^ k) := by rw [hmk, mul_one]
    _ = z * (star μ) ^ k := by dsimp [z]; ring
    _ = (z.re : ℂ) * (star μ) ^ k := by rw [hz_real]

/-- **Alternating coefficient form**: Let `μ` be a unit complex number with `μ ^ 2 = ρ` and
`ρ ^ 2 ≠ 1`. If `C : ℂ` satisfies the antisymmetry condition
`C * ρ ^ j + star C * (star ρ) ^ j = -(C * ρ ^ (k - j) + star C * (star ρ) ^ (k - j))`
for all `j ≤ k` (with `1 ≤ k`), then `C = Complex.I * (r : ℂ) * (star μ) ^ k` for some `r : ℝ`. -/
theorem alt_coeff_form {k : ℕ} (hk : 1 ≤ k) {μ ρ C : ℂ} (hμ : ‖μ‖ = 1) (hsq : μ ^ 2 = ρ)
    (hρ2 : ρ ^ 2 ≠ 1)
    (halt : ∀ j : ℕ, j ≤ k →
      C * ρ ^ j + star C * (star ρ) ^ j =
        -(C * ρ ^ (k - j) + star C * (star ρ) ^ (k - j))) :
    ∃ r : ℝ, C = Complex.I * (r : ℂ) * (star μ) ^ k := by
  have hμs : μ * star μ = 1 := unit_mul_star hμ
  obtain ⟨j, hjk, hj_ne⟩ := exists_witness_pow_add_ne hk hρ2
  let z : ℂ := C * μ ^ k
  let w : ℂ := μ ^ (2 * j) * (star μ) ^ k
  have hstar_w : star w = μ ^ (2 * (k - j)) * (star μ) ^ k := star_unit_pow_shift hμs hjk
  have hw_sum_ne : w + star w ≠ 0 := by
    intro h0
    apply hj_ne
    have hEq : w = -star w := add_eq_zero_iff_eq_neg.mp h0
    have hmul := congrArg (· * μ ^ k) hEq
    rw [hstar_w] at hmul
    dsimp [w] at hmul
    have hmk : (star μ) ^ k * μ ^ k = 1 := by rw [← mul_pow, mul_comm, hμs, one_pow]
    have h2 : μ ^ (2 * j) = -μ ^ (2 * (k - j)) := by
      calc
        μ ^ (2 * j) = μ ^ (2 * j) * ((star μ) ^ k * μ ^ k) := by rw [hmk, mul_one]
        _ = μ ^ (2 * j) * (star μ) ^ k * μ ^ k := by ring
        _ = -(μ ^ (2 * (k - j)) * (star μ) ^ k) * μ ^ k := hmul
        _ = -μ ^ (2 * (k - j)) * ((star μ) ^ k * μ ^ k) := by ring
        _ = -μ ^ (2 * (k - j)) := by rw [hmk, mul_one]
    have h3 : ρ ^ j = -ρ ^ (k - j) := by simpa [← hsq, pow_mul] using h2
    rw [h3, neg_add_cancel]
  have hre_w : w.re ≠ 0 := by
    intro hre0
    apply hw_sum_ne
    apply Complex.ext
    · simp [hre0]
    · simp
  have hmk : μ ^ k * (star μ) ^ k = 1 := by rw [← mul_pow, hμs, one_pow]
  have hsum : C * (ρ ^ j + ρ ^ (k - j)) = z * (w + star w) := by
    calc
      C * (ρ ^ j + ρ ^ (k - j)) =
          C * (μ ^ k * (star μ) ^ k) * (μ ^ (2 * j) + μ ^ (2 * (k - j))) := by
        rw [hmk, mul_one, ← hsq, pow_mul, pow_mul]
      _ = z * (w + star w) := by
        rw [hstar_w]
        dsimp [z, w]
        ring
  have hre0 : (C * (ρ ^ j + ρ ^ (k - j))).re = 0 := by
    have ha := halt j hjk
    have hconj1 : C * ρ ^ j + star C * (star ρ) ^ j = C * ρ ^ j + star (C * ρ ^ j) := by
      simp [star_mul, star_pow, mul_comm]
    have hconj2 : C * ρ ^ (k - j) + star C * (star ρ) ^ (k - j) =
        C * ρ ^ (k - j) + star (C * ρ ^ (k - j)) := by
      simp [star_mul, star_pow, mul_comm]
    rw [hconj1, hconj2] at ha
    have hre := congrArg Complex.re ha
    have hre_star : ∀ z : ℂ, (star z).re = z.re := fun z ↦ by simp
    simp only [Complex.add_re, Complex.neg_re, hre_star] at hre
    rw [mul_add, Complex.add_re]
    linarith
  have hz_re : z.re = 0 := by
    rw [hsum] at hre0
    have hzw : (z * (w + star w)).re = 2 * z.re * w.re := by
      simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.star_def,
        Complex.conj_re, Complex.conj_im]
      ring
    rw [hzw] at hre0
    have hmul0 : z.re * w.re = 0 := by linarith
    exact (mul_eq_zero.mp hmul0).resolve_right hre_w
  refine ⟨z.im, ?_⟩
  have hz_imag : Complex.I * (z.im : ℂ) = z := by
    apply Complex.ext
    · simp [hz_re]
    · simp
  calc
    C = C * (μ ^ k * (star μ) ^ k) := by rw [hmk, mul_one]
    _ = z * (star μ) ^ k := by dsimp [z]; ring
    _ = Complex.I * (z.im : ℂ) * (star μ) ^ k := by rw [hz_imag]

private lemma star_exp_half_mul_exp_neg {θ : ℝ} (k j : ℕ) :
    let μ : ℂ := Complex.exp (((-(θ / 2) : ℝ) : ℂ) * Complex.I)
    let ρ : ℂ := μ ^ 2
    (star μ) ^ k * ρ ^ j =
      Complex.exp (((((k : ℝ) - 2 * (j : ℝ)) / 2 * θ : ℝ) : ℂ) * Complex.I) := by
  intro μ ρ
  have hstar_μ : star μ = Complex.exp ((((θ / 2 : ℝ) : ℂ)) * Complex.I) := by
    dsimp [μ]
    change (starRingEnd ℂ) (Complex.exp (((-(θ / 2) : ℝ) : ℂ) * Complex.I)) = _
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    congr 1
    push_cast
    ring
  have hρ_eq : ρ = Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := by
    dsimp [ρ, μ]
    rw [sq, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hstar_μ, hρ_eq, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma eigvec_angle_setup {k : ℕ} (hk : 1 ≤ k) {Q lam : ℝ}
    (hlam : lam ∈ Set.Ioo (-2 : ℝ) 2) (hlam_ne : lam ≠ 0) {φ : Fin (k + 3) → ℝ}
    (hφ_ne : φ ≠ 0) (heig : chainHamiltonian (k + 3) Q *ᵥ φ = lam • φ) :
    let ψ : Fin (k + 3) → ℝ := (φ ⟨0, by omega⟩)⁻¹ • φ
    let θ : ℝ := Real.arccos (lam / 2)
    let μ : ℂ := Complex.exp (((-(θ / 2) : ℝ) : ℂ) * Complex.I)
    let ρ : ℂ := μ ^ 2
    φ ⟨0, by omega⟩ ≠ 0 ∧ ψ ⟨0, by omega⟩ = 1 ∧ ψ ⟨1, by omega⟩ = lam ∧
      θ ∈ Set.Ioo 0 Real.pi ∧ lam = 2 * Real.cos θ ∧ Real.cos θ ≠ 0 ∧
      ‖μ‖ = 1 ∧ ρ ^ 2 ≠ 1 ∧
      ∃ C : ℂ, ∀ j : ℕ, (hj : j ≤ k) →
        (ψ ⟨j + 1, by omega⟩ : ℂ) = C * ρ ^ j + star C * (star ρ) ^ j := by
  intro ψ θ μ ρ
  have hφ0 : φ ⟨0, by omega⟩ ≠ 0 := eigenvector_zero_ne_zero hk hφ_ne heig
  have hψ0 : ψ ⟨0, by omega⟩ = 1 := by
    simp only [ψ, Pi.smul_apply, smul_eq_mul]
    exact inv_mul_cancel₀ hφ0
  have hψ_eig : chainHamiltonian (k + 3) Q *ᵥ ψ = lam • ψ := by
    dsimp [ψ]
    rw [Matrix.mulVec_smul, heig, smul_comm]
  have hcos_val : Real.cos θ = lam / 2 :=
    Real.cos_arccos (by linarith [hlam.1]) (by linarith [hlam.2])
  have hlam_eq : lam = 2 * Real.cos θ := by linarith
  have hcos_ne : Real.cos θ ≠ 0 := fun hc0 ↦ hlam_ne (by linarith)
  have hθ_pos : 0 < θ := Real.arccos_pos.mpr (by linarith [hlam.2])
  have hθ_lt : θ < Real.pi := Real.arccos_lt_pi.mpr (by linarith [hlam.1])
  have hsin_ne : Real.sin θ ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt)
  have hρ_eq : ρ = Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := by
    dsimp [ρ, μ]
    rw [sq, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hμ_norm : ‖μ‖ = 1 := by simpa [μ] using Complex.norm_exp_ofReal_mul_I (-(θ / 2))
  have hρ_sq_ne : ρ ^ 2 ≠ 1 := by
    intro h1
    have hsin_im : ∀ z : ℂ, z = Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) →
        z.im = -Real.sin θ := by
      intro z hz
      rw [hz, Complex.exp_mul_I]
      simp [Complex.ofReal_neg, Complex.cos_ofReal_im, Complex.sin_ofReal_re,
        Complex.sin_ofReal_im]
    rcases sq_eq_one_iff.mp h1 with h | h
    · have him := congrArg Complex.im h
      rw [hsin_im ρ hρ_eq, Complex.one_im] at him
      exact hsin_ne (by linarith)
    · have him := congrArg Complex.im h
      rw [hsin_im ρ hρ_eq, Complex.neg_im, Complex.one_im] at him
      exact hsin_ne (by linarith)
  obtain ⟨hc0, _, _, _, _⟩ := chainHamiltonian_mulVec_coord hk Q ψ
  have ha0 : ψ ⟨1, by omega⟩ = lam := by
    have h := congrFun hψ_eig ⟨0, by omega⟩
    simp only [Pi.smul_apply, smul_eq_mul] at h
    rw [hc0, hψ0, mul_one] at h
    exact h
  obtain ⟨C, hC⟩ := recurrence_solution_complex hk hψ_eig hlam_eq hsin_ne
  refine ⟨hφ0, hψ0, ha0, ⟨hθ_pos, hθ_lt⟩, hlam_eq, hcos_ne, hμ_norm, hρ_sq_ne, C, ?_⟩
  simpa [hρ_eq] using hC

/-- **Lemma 2.2 (`lem:sym_case`, forward direction)**: Every nonzero symmetric eigenvector `φ` of
`chainHamiltonian (k + 3) Q` (`1 ≤ k`) with eigenvalue `lam ∈ (-2, 2) \ {0}` has `lam = 2 * cos θ`
for some `θ ∈ (0, π)` solving `symCharFn k θ = Q`, and `φ` is a nonzero scalar multiple of
`symEigVec k θ`. (The hypothesis `lam ≠ 0` is necessary; see
`sym_case_zero_eigenvalue_counterexample`.) -/
theorem sym_eigenvector_char_eq {k : ℕ} (hk : 1 ≤ k) {Q lam : ℝ}
    (hlam : lam ∈ Set.Ioo (-2 : ℝ) 2) (hlam_ne : lam ≠ 0) {φ : Fin (k + 3) → ℝ}
    (hφ_ne : φ ≠ 0) (hsym : IsSymmetricVec φ)
    (heig : chainHamiltonian (k + 3) Q *ᵥ φ = lam • φ) :
    ∃ θ : ℝ, θ ∈ Set.Ioo 0 Real.pi ∧ lam = 2 * Real.cos θ ∧ Real.cos θ ≠ 0 ∧
      Real.cos ((k : ℝ) / 2 * θ) ≠ 0 ∧ symCharFn k θ = Q ∧
      ∃ c : ℝ, c ≠ 0 ∧ φ = c • symEigVec k θ := by
  let ψ : Fin (k + 3) → ℝ := (φ ⟨0, by omega⟩)⁻¹ • φ
  let θ : ℝ := Real.arccos (lam / 2)
  let μ : ℂ := Complex.exp (((-(θ / 2) : ℝ) : ℂ) * Complex.I)
  let ρ : ℂ := μ ^ 2
  obtain ⟨hφ0, hψ0, ha0, hθ_mem, hlam_eq, hcos_ne, hμ_norm, hρ_sq_ne, C, hC⟩ :=
    eigvec_angle_setup hk hlam hlam_ne hφ_ne heig
  change ψ ⟨0, by omega⟩ = 1 at hψ0
  change ψ ⟨1, by omega⟩ = lam at ha0
  change Real.cos θ ≠ 0 at hcos_ne
  change ∀ j : ℕ, (hj : j ≤ k) →
    (ψ ⟨j + 1, by omega⟩ : ℂ) = C * ρ ^ j + star C * (star ρ) ^ j at hC
  have hψ_sym : IsSymmetricVec ψ := by
    rw [isSymmetricVec_iff]
    intro r
    simp only [ψ, Pi.smul_apply, smul_eq_mul]
    rw [(isSymmetricVec_iff _).mp hsym r]
  have hC_sym : ∀ j : ℕ, j ≤ k →
      C * ρ ^ j + star C * (star ρ) ^ j = C * ρ ^ (k - j) + star C * (star ρ) ^ (k - j) := by
    intro j hj
    rw [← hC j hj, ← hC (k - j) (Nat.sub_le k j)]
    have hrev : (⟨j + 1, by omega⟩ : Fin (k + 3)).rev = ⟨k - j + 1, by omega⟩ := by
      ext; simp [Fin.rev]; omega
    congr 1
    rw [(isSymmetricVec_iff _).mp hψ_sym ⟨j + 1, by omega⟩, hrev]
  obtain ⟨r, rfl⟩ := sym_coeff_form hk hμ_norm rfl hρ_sq_ne hC_sym
  have hψ_cos : ∀ j : ℕ, (hj : j ≤ k) →
      ψ ⟨j + 1, by omega⟩ = 2 * r * Real.cos (((k : ℝ) - 2 * (j : ℝ)) / 2 * θ) := by
    intro j hj
    have hval := hC j hj
    set γ : ℝ := ((k : ℝ) - 2 * (j : ℝ)) / 2 * θ
    have hpow : (star μ) ^ k * ρ ^ j = Complex.exp ((γ : ℂ) * Complex.I) :=
      star_exp_half_mul_exp_neg k j
    have hpow_conj : μ ^ k * (star ρ) ^ j = Complex.exp (((-γ : ℝ) : ℂ) * Complex.I) := by
      have hs := congrArg star hpow
      rw [star_mul, star_pow (star μ) k, star_star, star_pow ρ j, mul_comm] at hs
      have hexp : star (Complex.exp ((γ : ℂ) * Complex.I)) =
          Complex.exp (((-γ : ℝ) : ℂ) * Complex.I) := by
        change (starRingEnd ℂ) (Complex.exp ((γ : ℂ) * Complex.I)) = _
        rw [← Complex.exp_conj]
        simp [Complex.conj_ofReal]
      rwa [hexp] at hs
    have hcomb : ((r : ℂ) * (star μ) ^ k) * ρ ^ j +
        star ((r : ℂ) * (star μ) ^ k) * (star ρ) ^ j =
        ((2 * r * Real.cos γ : ℝ) : ℂ) := by
      have hstar_r : star ((r : ℂ) * (star μ) ^ k) = (r : ℂ) * μ ^ k := by
        have hsr : star (r : ℂ) = (r : ℂ) := by simp
        rw [star_mul, star_pow (star μ) k, star_star, hsr, mul_comm]
      rw [hstar_r]
      calc
        (r : ℂ) * (star μ) ^ k * ρ ^ j + (r : ℂ) * μ ^ k * (star ρ) ^ j =
            (r : ℂ) * ((star μ) ^ k * ρ ^ j + μ ^ k * (star ρ) ^ j) := by ring
        _ = (r : ℂ) * (Complex.exp ((γ : ℂ) * Complex.I) +
              Complex.exp (((-γ : ℝ) : ℂ) * Complex.I)) := by rw [hpow, hpow_conj]
        _ = ((2 * r * Real.cos γ : ℝ) : ℂ) := by
              rw [Complex.exp_mul_I, Complex.exp_mul_I]
              push_cast
              simp only [Complex.cos_neg, Complex.sin_neg]
              ring
    rw [hcomb] at hval
    exact Complex.ofReal_inj.mp hval
  set α : ℝ := (k : ℝ) / 2 * θ
  have hlam_r : lam = 2 * r * Real.cos α := by
    have h := hψ_cos 0 (Nat.zero_le k)
    rw [ha0] at h
    simpa [α] using h
  have hck_ne : Real.cos α ≠ 0 := fun hc0 ↦ hlam_ne (by rw [hlam_r, hc0, mul_zero])
  have hr_eq : 2 * r = lam / Real.cos α := by
    rw [hlam_r]
    field_simp [hck_ne]
  have hψ_eig : chainHamiltonian (k + 3) Q *ᵥ ψ = lam • ψ := by
    dsimp [ψ]
    rw [Matrix.mulVec_smul, heig, smul_comm]
  obtain ⟨_, hc1, _, _, _⟩ := chainHamiltonian_mulVec_coord hk Q ψ
  have hQ_eq : symCharFn k θ = Q := by
    have h1 := congrFun hψ_eig ⟨1, by omega⟩
    simp only [Pi.smul_apply, smul_eq_mul] at h1
    rw [hc1, hψ0, ha0] at h1
    have ha1 := hψ_cos 1 hk
    rw [hr_eq] at ha1
    have ha1_eq : ψ ⟨2, by omega⟩ = lam * (Real.cos (α - θ) / Real.cos α) := by
      rw [ha1, show (((k : ℝ) - 2 * (1 : ℕ)) / 2 * θ) = α - θ by dsimp [α]; push_cast; ring]
      ring
    rw [ha1_eq, hlam_eq] at h1
    rw [symCharFn_def, Real.tan_eq_sin_div_cos]
    rw [Real.cos_sub] at h1
    change 1 + Q * (2 * Real.cos θ) +
        2 * Real.cos θ * ((Real.cos α * Real.cos θ + Real.sin α * Real.sin θ) / Real.cos α) =
      2 * Real.cos θ * (2 * Real.cos θ) at h1
    change -1 / (2 * Real.cos θ) + Real.cos θ - Real.sin α / Real.cos α * Real.sin θ = Q
    field_simp [hcos_ne, hck_ne] at h1 ⊢
    linarith
  let c : ℝ := φ ⟨0, by omega⟩ * lam / Real.cos α
  have hc_ne : c ≠ 0 := div_ne_zero (mul_ne_zero hφ0 hlam_ne) hck_ne
  refine ⟨θ, hθ_mem, hlam_eq, hcos_ne, hck_ne, hQ_eq, c, hc_ne, ?_⟩
  have hψ_vec : ψ = (lam / Real.cos α) • symEigVec k θ := by
    ext idx
    simp only [Pi.smul_apply, smul_eq_mul]
    by_cases hi0 : idx.val = 0
    · have hidx : idx = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hidx, hψ0, symEigVec_apply_zero, hlam_eq]
      change 1 = 2 * Real.cos θ / Real.cos α * (Real.cos α / (2 * Real.cos θ))
      field_simp [hcos_ne, hck_ne]
    · by_cases hik2 : idx.val = k + 2
      · have hidx : idx = ⟨k + 2, by omega⟩ := Fin.ext hik2
        have hrev : (⟨k + 2, by omega⟩ : Fin (k + 3)).rev = ⟨0, by omega⟩ := by
          ext; simp [Fin.rev]
        rw [hidx, (isSymmetricVec_iff _).mp hψ_sym ⟨k + 2, by omega⟩, hrev, hψ0,
          symEigVec_apply_last, hlam_eq]
        change 1 = 2 * Real.cos θ / Real.cos α * (Real.cos α / (2 * Real.cos θ))
        field_simp [hcos_ne, hck_ne]
      · set j : ℕ := idx.val - 1
        have hj : j ≤ k := by omega
        have hidx : idx = ⟨j + 1, by omega⟩ := Fin.ext (by dsimp [j]; omega)
        rw [hidx, hψ_cos j hj, hr_eq, symEigVec_apply_inner θ hj]
  ext idx
  have hψ_idx := congrFun hψ_vec idx
  simp only [Pi.smul_apply, smul_eq_mul] at hψ_idx
  have hφ_idx : φ idx = φ ⟨0, by omega⟩ * ψ idx := by
    simp only [ψ, Pi.smul_apply, smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hφ0, one_mul]
  rw [hφ_idx, hψ_idx]
  simp only [Pi.smul_apply, smul_eq_mul, c]
  ring

/-- **Lemma 2.5 (`lem:alt_case`, forward direction)**: Every nonzero alternating eigenvector `φ` of
`chainHamiltonian (k + 3) Q` (`1 ≤ k`) with eigenvalue `lam ∈ (-2, 2) \ {0}` has `lam = 2 * cos θ`
for some `θ ∈ (0, π)` solving `altCharFn k θ = Q`, and `φ` is a nonzero scalar multiple of
`altEigVec k θ`. (The hypothesis `lam ≠ 0` is necessary; see
`alt_case_zero_eigenvalue_counterexample`.) -/
theorem alt_eigenvector_char_eq {k : ℕ} (hk : 1 ≤ k) {Q lam : ℝ}
    (hlam : lam ∈ Set.Ioo (-2 : ℝ) 2) (hlam_ne : lam ≠ 0) {φ : Fin (k + 3) → ℝ}
    (hφ_ne : φ ≠ 0) (halt : IsAlternatingVec φ)
    (heig : chainHamiltonian (k + 3) Q *ᵥ φ = lam • φ) :
    ∃ θ : ℝ, θ ∈ Set.Ioo 0 Real.pi ∧ lam = 2 * Real.cos θ ∧ Real.cos θ ≠ 0 ∧
      Real.sin ((k : ℝ) / 2 * θ) ≠ 0 ∧ altCharFn k θ = Q ∧
      ∃ c : ℝ, c ≠ 0 ∧ φ = c • altEigVec k θ := by
  let ψ : Fin (k + 3) → ℝ := (φ ⟨0, by omega⟩)⁻¹ • φ
  let θ : ℝ := Real.arccos (lam / 2)
  let μ : ℂ := Complex.exp (((-(θ / 2) : ℝ) : ℂ) * Complex.I)
  let ρ : ℂ := μ ^ 2
  obtain ⟨hφ0, hψ0, ha0, hθ_mem, hlam_eq, hcos_ne, hμ_norm, hρ_sq_ne, C, hC⟩ :=
    eigvec_angle_setup hk hlam hlam_ne hφ_ne heig
  change ψ ⟨0, by omega⟩ = 1 at hψ0
  change ψ ⟨1, by omega⟩ = lam at ha0
  change Real.cos θ ≠ 0 at hcos_ne
  change ∀ j : ℕ, (hj : j ≤ k) →
    (ψ ⟨j + 1, by omega⟩ : ℂ) = C * ρ ^ j + star C * (star ρ) ^ j at hC
  have hψ_alt : IsAlternatingVec ψ := by
    rw [isAlternatingVec_iff]
    intro r
    simp only [ψ, Pi.smul_apply, smul_eq_mul]
    rw [(isAlternatingVec_iff _).mp halt r]
    ring
  have hC_alt : ∀ j : ℕ, j ≤ k →
      C * ρ ^ j + star C * (star ρ) ^ j = -(C * ρ ^ (k - j) + star C * (star ρ) ^ (k - j)) := by
    intro j hj
    rw [← hC j hj, ← hC (k - j) (Nat.sub_le k j)]
    have hrev : (⟨j + 1, by omega⟩ : Fin (k + 3)).rev = ⟨k - j + 1, by omega⟩ := by
      ext; simp [Fin.rev]; omega
    rw [← Complex.ofReal_neg]
    congr 1
    rw [(isAlternatingVec_iff _).mp hψ_alt ⟨j + 1, by omega⟩, hrev]
  obtain ⟨r, rfl⟩ := alt_coeff_form hk hμ_norm rfl hρ_sq_ne hC_alt
  have hψ_sin : ∀ j : ℕ, (hj : j ≤ k) →
      ψ ⟨j + 1, by omega⟩ = -2 * r * Real.sin (((k : ℝ) - 2 * (j : ℝ)) / 2 * θ) := by
    intro j hj
    have hval := hC j hj
    set γ : ℝ := ((k : ℝ) - 2 * (j : ℝ)) / 2 * θ
    have hpow : (star μ) ^ k * ρ ^ j = Complex.exp ((γ : ℂ) * Complex.I) :=
      star_exp_half_mul_exp_neg k j
    have hpow_conj : μ ^ k * (star ρ) ^ j = Complex.exp (((-γ : ℝ) : ℂ) * Complex.I) := by
      have hs := congrArg star hpow
      rw [star_mul, star_pow (star μ) k, star_star, star_pow ρ j, mul_comm] at hs
      have hexp : star (Complex.exp ((γ : ℂ) * Complex.I)) =
          Complex.exp (((-γ : ℝ) : ℂ) * Complex.I) := by
        change (starRingEnd ℂ) (Complex.exp ((γ : ℂ) * Complex.I)) = _
        rw [← Complex.exp_conj]
        simp [Complex.conj_ofReal]
      rwa [hexp] at hs
    have hcomb : (Complex.I * (r : ℂ) * (star μ) ^ k) * ρ ^ j +
        star (Complex.I * (r : ℂ) * (star μ) ^ k) * (star ρ) ^ j =
        ((-2 * r * Real.sin γ : ℝ) : ℂ) := by
      have hstar_I : star (Complex.I * (r : ℂ) * (star μ) ^ k) =
          -Complex.I * (r : ℂ) * μ ^ k := by
        have hsr : star (r : ℂ) = (r : ℂ) := by simp
        have hsi : star Complex.I = -Complex.I := by simp
        rw [star_mul, star_mul, star_pow (star μ) k, star_star, hsr, hsi]
        ring
      rw [hstar_I]
      calc
        Complex.I * (r : ℂ) * (star μ) ^ k * ρ ^ j +
            (-Complex.I * (r : ℂ) * μ ^ k) * (star ρ) ^ j =
            Complex.I * (r : ℂ) * ((star μ) ^ k * ρ ^ j - μ ^ k * (star ρ) ^ j) := by ring
        _ = Complex.I * (r : ℂ) * (Complex.exp ((γ : ℂ) * Complex.I) -
              Complex.exp (((-γ : ℝ) : ℂ) * Complex.I)) := by rw [hpow, hpow_conj]
        _ = ((-2 * r * Real.sin γ : ℝ) : ℂ) := by
              rw [Complex.exp_mul_I, Complex.exp_mul_I]
              push_cast
              simp only [Complex.cos_neg, Complex.sin_neg]
              trans 2 * (r : ℂ) * Complex.sin (γ : ℂ) * (Complex.I * Complex.I)
              · ring
              · rw [Complex.I_mul_I]; ring
    rw [hcomb] at hval
    exact Complex.ofReal_inj.mp hval
  set α : ℝ := (k : ℝ) / 2 * θ
  have hlam_r : lam = -2 * r * Real.sin α := by
    have h := hψ_sin 0 (Nat.zero_le k)
    rw [ha0] at h
    simpa [α] using h
  have hsk_ne : Real.sin α ≠ 0 := fun hs0 ↦ hlam_ne (by rw [hlam_r, hs0, mul_zero])
  have hr_eq : -2 * r = lam / Real.sin α := by
    rw [hlam_r]
    field_simp [hsk_ne]
  have hψ_eig : chainHamiltonian (k + 3) Q *ᵥ ψ = lam • ψ := by
    dsimp [ψ]
    rw [Matrix.mulVec_smul, heig, smul_comm]
  obtain ⟨_, hc1, _, _, _⟩ := chainHamiltonian_mulVec_coord hk Q ψ
  have hQ_eq : altCharFn k θ = Q := by
    have h1 := congrFun hψ_eig ⟨1, by omega⟩
    simp only [Pi.smul_apply, smul_eq_mul] at h1
    rw [hc1, hψ0, ha0] at h1
    have ha1 := hψ_sin 1 hk
    rw [hr_eq] at ha1
    have ha1_eq : ψ ⟨2, by omega⟩ = lam * (Real.sin (α - θ) / Real.sin α) := by
      rw [ha1, show (((k : ℝ) - 2 * (1 : ℕ)) / 2 * θ) = α - θ by dsimp [α]; push_cast; ring]
      ring
    rw [ha1_eq, hlam_eq] at h1
    rw [altCharFn_def]
    rw [Real.sin_sub] at h1
    change 1 + Q * (2 * Real.cos θ) +
        2 * Real.cos θ * ((Real.sin α * Real.cos θ - Real.cos α * Real.sin θ) / Real.sin α) =
      2 * Real.cos θ * (2 * Real.cos θ) at h1
    change -1 / (2 * Real.cos θ) + Real.cos θ + Real.cos α / Real.sin α * Real.sin θ = Q
    field_simp [hcos_ne, hsk_ne] at h1 ⊢
    linarith
  let c : ℝ := φ ⟨0, by omega⟩ * lam / Real.sin α
  have hc_ne : c ≠ 0 := div_ne_zero (mul_ne_zero hφ0 hlam_ne) hsk_ne
  refine ⟨θ, hθ_mem, hlam_eq, hcos_ne, hsk_ne, hQ_eq, c, hc_ne, ?_⟩
  have hψ_vec : ψ = (lam / Real.sin α) • altEigVec k θ := by
    ext idx
    simp only [Pi.smul_apply, smul_eq_mul]
    by_cases hi0 : idx.val = 0
    · have hidx : idx = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hidx, hψ0, altEigVec_apply_zero, hlam_eq]
      change 1 = 2 * Real.cos θ / Real.sin α * (Real.sin α / (2 * Real.cos θ))
      field_simp [hcos_ne, hsk_ne]
    · by_cases hik2 : idx.val = k + 2
      · have hidx : idx = ⟨k + 2, by omega⟩ := Fin.ext hik2
        have hrev : (⟨k + 2, by omega⟩ : Fin (k + 3)).rev = ⟨0, by omega⟩ := by
          ext; simp [Fin.rev]
        rw [hidx, (isAlternatingVec_iff _).mp hψ_alt ⟨k + 2, by omega⟩, hrev, hψ0,
          altEigVec_apply_last, hlam_eq]
        change -1 = 2 * Real.cos θ / Real.sin α * (-Real.sin α / (2 * Real.cos θ))
        field_simp [hcos_ne, hsk_ne]
      · set j : ℕ := idx.val - 1
        have hj : j ≤ k := by omega
        have hidx : idx = ⟨j + 1, by omega⟩ := Fin.ext (by dsimp [j]; omega)
        rw [hidx, hψ_sin j hj, hr_eq, altEigVec_apply_inner θ hj]
  ext idx
  have hψ_idx := congrFun hψ_vec idx
  simp only [Pi.smul_apply, smul_eq_mul] at hψ_idx
  have hφ_idx : φ idx = φ ⟨0, by omega⟩ * ψ idx := by
    simp only [ψ, Pi.smul_apply, smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hφ0, one_mul]
  rw [hφ_idx, hψ_idx]
  simp only [Pi.smul_apply, smul_eq_mul, c]
  ring

/-- **Zero-eigenvalue counterexample to unguarded Lemma 2.2 (`lem:sym_case`)**:
For any `Q > 2` (so in particular arbitrarily large `Q`), at `k = 2` (`n = 5`) the vector
`(1, 0, -1, 0, 1)` is a nonzero symmetric eigenvector of `chainHamiltonian 5 Q` with eigenvalue
`0 ∈ (-2, 2)`, yet no `θ` satisfies `2 * cos θ = 0` and `symCharFn 2 θ = Q` (since
`2 * cos θ = 0` forces `cos θ = 0`, rendering `1 / (2 * cos θ)` singular). -/
theorem sym_case_zero_eigenvalue_counterexample {Q : ℝ} (hQ : 2 < Q) :
    let φ : Fin 5 → ℝ := ![1, 0, -1, 0, 1]
    (0 : ℝ) ∈ Set.Ioo (-2 : ℝ) 2 ∧ φ ≠ 0 ∧ IsSymmetricVec φ ∧
      chainHamiltonian 5 Q *ᵥ φ = (0 : ℝ) • φ ∧
      ¬∃ θ : ℝ, 2 * Real.cos θ = 0 ∧ symCharFn 2 θ = Q := by
  intro φ
  refine ⟨⟨by norm_num, by norm_num⟩, ?_, ?_, ?_, ?_⟩
  · intro h
    have h0 := congrFun h ⟨0, by omega⟩
    norm_num [φ] at h0
  · rw [isSymmetricVec_iff]
    intro j
    fin_cases j <;> simp [φ, Fin.rev]
  · obtain ⟨hc0, hc1, hcmid, hck1, hck2⟩ := chainHamiltonian_mulVec_coord (k := 2) (by omega) Q φ
    ext r
    fin_cases r
    · simpa [φ] using hc0
    · simpa [φ] using hc1
    · simpa [φ] using hcmid 1 le_rfl (by omega)
    · simpa [φ] using hck1
    · simpa [φ] using hck2
  · rintro ⟨θ, hcos0, hS⟩
    have hcos : Real.cos θ = 0 := by linarith
    rw [symCharFn_def, hcos] at hS
    have htan : Real.tan ((2 : ℕ) / 2 * θ) = 0 := by
      simp [Real.tan_eq_sin_div_cos, hcos]
    rw [htan] at hS
    simp only [mul_zero, div_zero, add_zero, zero_mul, sub_zero] at hS
    linarith

/-- **Zero-eigenvalue counterexample to unguarded Lemma 2.5 (`lem:alt_case`)**:
For any `Q > 2` (so in particular arbitrarily large `Q`), at `k = 4` (`n = 7`) the vector
`(1, 0, -1, 0, 1, 0, -1)` is a nonzero alternating eigenvector of `chainHamiltonian 7 Q` with
eigenvalue `0 ∈ (-2, 2)`, yet no `θ` satisfies `2 * cos θ = 0` and `altCharFn 4 θ = Q` (since
`2 * cos θ = 0` forces `cos θ = 0` and `sin (2θ) = 0`, rendering `1 / (2 * cos θ)` and
`cot (2θ)` singular). -/
theorem alt_case_zero_eigenvalue_counterexample {Q : ℝ} (hQ : 2 < Q) :
    let φ : Fin 7 → ℝ := ![1, 0, -1, 0, 1, 0, -1]
    (0 : ℝ) ∈ Set.Ioo (-2 : ℝ) 2 ∧ φ ≠ 0 ∧ IsAlternatingVec φ ∧
      chainHamiltonian 7 Q *ᵥ φ = (0 : ℝ) • φ ∧
      ¬∃ θ : ℝ, 2 * Real.cos θ = 0 ∧ altCharFn 4 θ = Q := by
  intro φ
  refine ⟨⟨by norm_num, by norm_num⟩, ?_, ?_, ?_, ?_⟩
  · intro h
    have h0 := congrFun h ⟨0, by omega⟩
    norm_num [φ] at h0
  · rw [isAlternatingVec_iff]
    intro j
    fin_cases j <;> simp [φ, Fin.rev]
  · obtain ⟨hc0, hc1, hcmid, hck1, hck2⟩ := chainHamiltonian_mulVec_coord (k := 4) (by omega) Q φ
    ext r
    fin_cases r
    · simpa [φ] using hc0
    · simpa [φ] using hc1
    · simpa [φ] using hcmid 1 le_rfl (by omega)
    · simpa [φ] using hcmid 2 (by omega) (by omega)
    · simpa [φ] using hcmid 3 (by omega) (by omega)
    · simpa [φ] using hck1
    · simpa [φ] using hck2
  · rintro ⟨θ, hcos0, hA⟩
    have hcos : Real.cos θ = 0 := by linarith
    have hsin2 : Real.sin (((4 : ℕ) : ℝ) / 2 * θ) = 0 := by
      rw [show (((4 : ℕ) : ℝ) / 2 * θ) = 2 * θ by norm_num, Real.sin_two_mul, hcos]
      ring
    rw [altCharFn_def, hcos, hsin2] at hA
    simp only [mul_zero, div_zero, add_zero, zero_mul] at hA
    linarith

end Papers.arxiv_2601_20237

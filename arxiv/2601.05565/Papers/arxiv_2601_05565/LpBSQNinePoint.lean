module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pengyu Sun, Cheng Zhang, Frank Nijhoff, "On
   consistency around a $3 \times 3\times 3$ cube and Q3 analogue of the lattice Boussinesq
   equation", arXiv:2601.05565 (v1), https://arxiv.org/abs/2601.05565. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_05565.Defs
public import Papers.arxiv_2601_05565.LpBSQ

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Scalar Spectral Equations and Nine-Point Lattice Potential Boussinesq Equation

Formalizes Remark 3.3 (`\eqref{eq:tttvp}`, equivalence of the `3 × 3` Lax vector system with the
third-order discrete Gel'fand–Dikii scalar spectral problems) and Lemma 3.4 (,
derivation of the nine-point lpBSQ equation `\eqref{eq:dBSQ}` from the three-component system) of
Sun–Zhang–Nijhoff (`arXiv:2601.05565v1`).

## Main declarations

* `bsqScalarSpectralN`, `bsqScalarSpectralM`, `bsqLaxVec_iff_scalarSpectral`,
  `bsqLaxVec_implies_scalarSpectral`: third-order discrete scalar spectral equations (`Remark 3.3`).
* `lpBSQ9Pt`, `LpBSQ9Pt2D`, `LpBSQ9Pt3D`, `lpBSQ9Pt_swap`, `lpBSQ9Pt2D_eq_iff`: nine-point lpBSQ
  expression `Q_{αβ}(w)` and predicates on 2D and 3D lattices.
* `lpBSQ3Comp2D_dx_shift_identity`, `lpBSQ9Pt_at_of_lpBSQ3Comp2D`, `lpBSQ9Pt2D_of_lpBSQ3Comp2D`,
  `lpBSQ9Pt3D_of_lpBSQ3Comp3D`: derivation of nine-point lpBSQ from `LpBSQ3Comp` (`Lemma 3.4`).

## Source correspondence

* `main.tex` (`arXiv:2601.05565v1`):
  - Eq. `\eqref{eq:dBSQ}` (`(1.3)`, Section 1): `lpBSQ9Pt`, `LpBSQ9Pt2D`, `lpBSQ9Pt2D_eq_iff`
  - Remark 3.3, Eq. `\eqref{eq:tttvp}` (`(3.14a–c)`, Section 3.1): `bsqLaxVec_iff_scalarSpectral`,
    `bsqLaxVec_implies_scalarSpectral`
  - Lemma 3.4,  (`(3.15)`, Section 3.1): `lpBSQ3Comp2D_dx_shift_identity`,
    `lpBSQ9Pt2D_of_lpBSQ3Comp2D`, `lpBSQ9Pt3D_of_lpBSQ3Comp3D`

## Formalization Notes

None (all required denominators follow from `∀ p, shift2M w p ≠ shift2N w p`).
-/

public section

namespace Papers.arxiv_2601_05565

private lemma fin3_forall' {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ i : Fin 3, P i := by
  intro i; fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-! ### Third-order discrete scalar spectral problems (Remark 3.3) -/

section ScalarSpectral

variable {K : Type*} [Field K]

/-- Third-order discrete spectral equation in the `n` (`~`) lattice direction. -/
def bsqScalarSpectralN (w x y : ℤ × ℤ × ℤ → K) (α p : K) (φ₁ : ℤ × ℤ × ℤ → K) : Prop :=
  ∀ q : ℤ × ℤ × ℤ,
    shiftN (shiftN (shiftN φ₁)) q +
      (shiftN (shiftN (shiftN w)) q - w q) * shiftN (shiftN φ₁) q +
      (shiftN (shiftN x) q + y q - w q * shiftN (shiftN w) q) * shiftN φ₁ q +
      α ^ 3 * φ₁ q = p ^ 3 * φ₁ q

/-- Third-order discrete spectral equation in the `m` (`^`) lattice direction. -/
def bsqScalarSpectralM (w x y : ℤ × ℤ × ℤ → K) (β p : K) (φ₁ : ℤ × ℤ × ℤ → K) : Prop :=
  ∀ q : ℤ × ℤ × ℤ,
    shiftM (shiftM (shiftM φ₁)) q +
      (shiftM (shiftM (shiftM w)) q - w q) * shiftM (shiftM φ₁) q +
      (shiftM (shiftM x) q + y q - w q * shiftM (shiftM w) q) * shiftM φ₁ q +
      β ^ 3 * φ₁ q = p ^ 3 * φ₁ q

theorem bsqScalarSpectralN_def (w x y : ℤ × ℤ × ℤ → K) (α p : K) (φ₁ : ℤ × ℤ × ℤ → K) :
    bsqScalarSpectralN w x y α p φ₁ =
      (∀ q : ℤ × ℤ × ℤ,
        shiftN (shiftN (shiftN φ₁)) q +
          (shiftN (shiftN (shiftN w)) q - w q) * shiftN (shiftN φ₁) q +
          (shiftN (shiftN x) q + y q - w q * shiftN (shiftN w) q) * shiftN φ₁ q +
          α ^ 3 * φ₁ q = p ^ 3 * φ₁ q) := by rfl

theorem bsqScalarSpectralM_def (w x y : ℤ × ℤ × ℤ → K) (β p : K) (φ₁ : ℤ × ℤ × ℤ → K) :
    bsqScalarSpectralM w x y β p φ₁ =
      (∀ q : ℤ × ℤ × ℤ,
        shiftM (shiftM (shiftM φ₁)) q +
          (shiftM (shiftM (shiftM w)) q - w q) * shiftM (shiftM φ₁) q +
          (shiftM (shiftM x) q + y q - w q * shiftM (shiftM w) q) * shiftM φ₁ q +
          β ^ 3 * φ₁ q = p ^ 3 * φ₁ q) := by rfl

@[simp]
theorem bsqScalarSpectralN_iff (w x y : ℤ × ℤ × ℤ → K) (α p : K) (φ₁ : ℤ × ℤ × ℤ → K) :
    bsqScalarSpectralN w x y α p φ₁ ↔
      ∀ q : ℤ × ℤ × ℤ,
        shiftN (shiftN (shiftN φ₁)) q +
          (shiftN (shiftN (shiftN w)) q - w q) * shiftN (shiftN φ₁) q +
          (shiftN (shiftN x) q + y q - w q * shiftN (shiftN w) q) * shiftN φ₁ q +
          α ^ 3 * φ₁ q = p ^ 3 * φ₁ q := by rfl

@[simp]
theorem bsqScalarSpectralM_iff (w x y : ℤ × ℤ × ℤ → K) (β p : K) (φ₁ : ℤ × ℤ × ℤ → K) :
    bsqScalarSpectralM w x y β p φ₁ ↔
      ∀ q : ℤ × ℤ × ℤ,
        shiftM (shiftM (shiftM φ₁)) q +
          (shiftM (shiftM (shiftM w)) q - w q) * shiftM (shiftM φ₁) q +
          (shiftM (shiftM x) q + y q - w q * shiftM (shiftM w) q) * shiftM φ₁ q +
          β ^ 3 * φ₁ q = p ^ 3 * φ₁ q := by rfl

/-- Equivalence between a `3`-vector solution `(φ₁, φ₂, φ₃)ᵀ` of the `3 × 3` Lax system and the
third-order discrete scalar spectral equations together with the auxiliary component relations. -/
theorem bsqLaxVec_iff_scalarSpectral {w x y : ℤ × ℤ × ℤ → K} {α β p : K}
    (Φ : ℤ × ℤ × ℤ → Fin 3 → K) :
    ((∀ q, shiftN Φ q = (bsqLaxU w x y α p q).mulVec (Φ q)) ∧
     (∀ q, shiftM Φ q = (bsqLaxV w x y β p q).mulVec (Φ q))) ↔
      (let φ₁ := fun q ↦ Φ q 0
       let φ₂ := fun q ↦ Φ q 1
       let φ₃ := fun q ↦ Φ q 2
       bsqScalarSpectralN w x y α p φ₁ ∧
       bsqScalarSpectralM w x y β p φ₁ ∧
       (∀ q, φ₂ q = shiftN φ₁ q + shiftN w q * φ₁ q ∧
         φ₂ q = shiftM φ₁ q + shiftM w q * φ₁ q) ∧
       (∀ q, φ₃ q = shiftN φ₂ q + shiftN x q * φ₁ q ∧
         φ₃ q = shiftM φ₂ q + shiftM x q * φ₁ q)) := by
  dsimp only
  constructor
  · rintro ⟨hU, hV⟩
    have hU0 : ∀ n m l : ℤ,
        Φ (n + 1, m, l) 0 = -w (n + 1, m, l) * Φ (n, m, l) 0 + Φ (n, m, l) 1 := fun n m l ↦ by
      simpa [shiftN_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using
        congrFun (hU (n, m, l)) 0
    have hU1 : ∀ n m l : ℤ,
        Φ (n + 1, m, l) 1 = -x (n + 1, m, l) * Φ (n, m, l) 0 + Φ (n, m, l) 2 := fun n m l ↦ by
      simpa [shiftN_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using
        congrFun (hU (n, m, l)) 1
    have hU2 : ∀ n m l : ℤ,
        Φ (n + 1, m, l) 2 =
          (p ^ 3 - α ^ 3 + y (n, m, l) * w (n + 1, m, l) -
            w (n, m, l) * x (n + 1, m, l)) * Φ (n, m, l) 0 +
            -(y (n, m, l) * Φ (n, m, l) 1) + w (n, m, l) * Φ (n, m, l) 2 := fun n m l ↦ by
      simpa [shiftN_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using
        congrFun (hU (n, m, l)) 2
    have hV0 : ∀ n m l : ℤ,
        Φ (n, m + 1, l) 0 = -w (n, m + 1, l) * Φ (n, m, l) 0 + Φ (n, m, l) 1 := fun n m l ↦ by
      simpa [shiftM_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using
        congrFun (hV (n, m, l)) 0
    have hV1 : ∀ n m l : ℤ,
        Φ (n, m + 1, l) 1 = -x (n, m + 1, l) * Φ (n, m, l) 0 + Φ (n, m, l) 2 := fun n m l ↦ by
      simpa [shiftM_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using
        congrFun (hV (n, m, l)) 1
    have hV2 : ∀ n m l : ℤ,
        Φ (n, m + 1, l) 2 =
          (p ^ 3 - β ^ 3 + y (n, m, l) * w (n, m + 1, l) -
            w (n, m, l) * x (n, m + 1, l)) * Φ (n, m, l) 0 +
            -(y (n, m, l) * Φ (n, m, l) 1) + w (n, m, l) * Φ (n, m, l) 2 := fun n m l ↦ by
      simpa [shiftM_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using
        congrFun (hV (n, m, l)) 2
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [bsqScalarSpectralN_iff]; intro ⟨n, m, l⟩
      have hu00 := hU0 n m l; have hu01 := hU0 (n + 1) m l; have hu02 := hU0 (n + 2) m l
      have hu10 := hU1 n m l; have hu11 := hU1 (n + 1) m l; have hu20 := hU2 n m l
      have e12 : n + (1 + 1) = n + 2 := by ring
      have e21 : n + (2 + 1) = n + 3 := by ring
      simp only [shiftN_apply, add_assoc, e12, e21] at hu00 hu01 hu02 hu10 hu11 hu20 ⊢
      linear_combination hu20 + hu11 + hu02 - w (n, m, l) * hu10 -
        w (n, m, l) * hu01 + y (n, m, l) * hu00
    · rw [bsqScalarSpectralM_iff]; intro ⟨n, m, l⟩
      have hv00 := hV0 n m l; have hv01 := hV0 n (m + 1) l; have hv02 := hV0 n (m + 2) l
      have hv10 := hV1 n m l; have hv11 := hV1 n (m + 1) l; have hv20 := hV2 n m l
      have e12 : m + (1 + 1) = m + 2 := by ring
      have e21 : m + (2 + 1) = m + 3 := by ring
      simp only [shiftM_apply, add_assoc, e12, e21] at hv00 hv01 hv02 hv10 hv11 hv20 ⊢
      linear_combination hv20 + hv11 + hv02 - w (n, m, l) * hv10 -
        w (n, m, l) * hv01 + y (n, m, l) * hv00
    · intro ⟨n, m, l⟩; simp only [shiftN_apply, shiftM_apply]
      exact ⟨by linear_combination -(hU0 n m l), by linear_combination -(hV0 n m l)⟩
    · intro ⟨n, m, l⟩; simp only [shiftN_apply, shiftM_apply]
      exact ⟨by linear_combination -(hU1 n m l), by linear_combination -(hV1 n m l)⟩
  · rintro ⟨hSN, hSM, hφ₂, hφ₃⟩
    rw [bsqScalarSpectralN_iff] at hSN; rw [bsqScalarSpectralM_iff] at hSM
    constructor <;> intro ⟨n, m, l⟩ <;> refine funext (fin3_forall' ?_ ?_ ?_)
    · have h0 := (hφ₂ (n, m, l)).1
      simp only [shiftN_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, bsqLaxU_apply,
        bsqLaxMat_00, bsqLaxMat_01, bsqLaxMat_02] at h0 ⊢
      linear_combination -h0
    · have h1 := (hφ₃ (n, m, l)).1
      simp only [shiftN_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, bsqLaxU_apply,
        bsqLaxMat_10, bsqLaxMat_11, bsqLaxMat_12] at h1 ⊢
      linear_combination -h1
    · have hs := hSN (n, m, l)
      have h20 := (hφ₂ (n, m, l)).1; have h21 := (hφ₂ (n + 1, m, l)).1
      have h22 := (hφ₂ (n + 2, m, l)).1
      have h30 := (hφ₃ (n, m, l)).1; have h31 := (hφ₃ (n + 1, m, l)).1
      have e12 : n + (1 + 1) = n + 2 := by ring
      have e21 : n + (2 + 1) = n + 3 := by ring
      simp only [shiftN_apply, add_assoc, e12, e21] at hs h20 h21 h22 h30 h31
      simp only [shiftN_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, bsqLaxU_apply,
        bsqLaxMat_20, bsqLaxMat_21, bsqLaxMat_22]
      linear_combination hs + h31 + h22 - w (n, m, l) * h30 -
        w (n, m, l) * h21 + y (n, m, l) * h20
    · have h0 := (hφ₂ (n, m, l)).2
      simp only [shiftM_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, bsqLaxV_apply,
        bsqLaxMat_00, bsqLaxMat_01, bsqLaxMat_02] at h0 ⊢
      linear_combination -h0
    · have h1 := (hφ₃ (n, m, l)).2
      simp only [shiftM_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, bsqLaxV_apply,
        bsqLaxMat_10, bsqLaxMat_11, bsqLaxMat_12] at h1 ⊢
      linear_combination -h1
    · have hs := hSM (n, m, l)
      have h20 := (hφ₂ (n, m, l)).2; have h21 := (hφ₂ (n, m + 1, l)).2
      have h22 := (hφ₂ (n, m + 2, l)).2
      have h30 := (hφ₃ (n, m, l)).2; have h31 := (hφ₃ (n, m + 1, l)).2
      have e12 : m + (1 + 1) = m + 2 := by ring
      have e21 : m + (2 + 1) = m + 3 := by ring
      simp only [shiftM_apply, add_assoc, e12, e21] at hs h20 h21 h22 h30 h31
      simp only [shiftM_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, bsqLaxV_apply,
        bsqLaxMat_20, bsqLaxMat_21, bsqLaxMat_22]
      linear_combination hs + h31 + h22 - w (n, m, l) * h30 -
        w (n, m, l) * h21 + y (n, m, l) * h20

/-- Forward implication from a `3 × 3` Lax vector solution to the third-order scalar spectral
equations and auxiliary component equations. -/
theorem bsqLaxVec_implies_scalarSpectral {w x y : ℤ × ℤ × ℤ → K} {α β p : K}
    {Φ : ℤ × ℤ × ℤ → Fin 3 → K}
    (hU : ∀ q, shiftN Φ q = (bsqLaxU w x y α p q).mulVec (Φ q))
    (hV : ∀ q, shiftM Φ q = (bsqLaxV w x y β p q).mulVec (Φ q)) :
    let φ₁ := fun q ↦ Φ q 0
    let φ₂ := fun q ↦ Φ q 1
    let φ₃ := fun q ↦ Φ q 2
    bsqScalarSpectralN w x y α p φ₁ ∧
    bsqScalarSpectralM w x y β p φ₁ ∧
    (∀ q, φ₂ q = shiftN φ₁ q + shiftN w q * φ₁ q ∧
      φ₂ q = shiftM φ₁ q + shiftM w q * φ₁ q) ∧
    (∀ q, φ₃ q = shiftN φ₂ q + shiftN x q * φ₁ q ∧
      φ₃ q = shiftM φ₂ q + shiftM x q * φ₁ q) :=
  (bsqLaxVec_iff_scalarSpectral Φ).mp ⟨hU, hV⟩

end ScalarSpectral

/-! ### Nine-point lpBSQ equation (Lemma 3.4) -/

section NinePoint

variable {K : Type*} [Field K]

/-- Nine-point lattice potential Boussinesq expression `Q_{αβ}(w)` with respect to shift
operators `s₁` and `s₂` at lattice point `q`. -/
def lpBSQ9Pt {ι : Type*} (s₁ s₂ : (ι → K) → (ι → K)) (w : ι → K) (α β : K) (q : ι) : K :=
  s₂ (s₂ (s₁ (s₁ w))) q * (s₂ (s₂ (s₁ w)) q - s₂ (s₁ (s₁ w)) q) +
    w q * (s₂ w q - s₁ w q) +
    (s₁ w q * s₂ (s₁ (s₁ w)) q - s₂ w q * s₂ (s₂ (s₁ w)) q) +
    (α ^ 3 - β ^ 3) / (s₂ (s₂ w) q - s₂ (s₁ w) q) -
    (α ^ 3 - β ^ 3) / (s₂ (s₁ w) q - s₁ (s₁ w) q)

theorem lpBSQ9Pt_def {ι : Type*} (s₁ s₂ : (ι → K) → (ι → K)) (w : ι → K) (α β : K) (q : ι) :
    lpBSQ9Pt s₁ s₂ w α β q =
      s₂ (s₂ (s₁ (s₁ w))) q * (s₂ (s₂ (s₁ w)) q - s₂ (s₁ (s₁ w)) q) +
        w q * (s₂ w q - s₁ w q) +
        (s₁ w q * s₂ (s₁ (s₁ w)) q - s₂ w q * s₂ (s₂ (s₁ w)) q) +
        (α ^ 3 - β ^ 3) / (s₂ (s₂ w) q - s₂ (s₁ w) q) -
        (α ^ 3 - β ^ 3) / (s₂ (s₁ w) q - s₁ (s₁ w) q) := by rfl

theorem lpBSQ9Pt_swap {ι : Type*} {s₁ s₂ : (ι → K) → (ι → K)}
    (hcomm : ∀ f : ι → K, s₁ (s₂ f) = s₂ (s₁ f)) (w : ι → K) (α β : K) (q : ι) :
    lpBSQ9Pt s₂ s₁ w β α q = -lpBSQ9Pt s₁ s₂ w α β q := by
  rw [lpBSQ9Pt_def, lpBSQ9Pt_def]
  have h11 : s₁ (s₁ (s₂ (s₂ w))) q = s₂ (s₂ (s₁ (s₁ w))) q := by
    calc s₁ (s₁ (s₂ (s₂ w))) q = s₁ (s₂ (s₁ (s₂ w))) q := by rw [hcomm (s₂ w)]
      _ = s₂ (s₁ (s₁ (s₂ w))) q := by rw [hcomm]
      _ = s₂ (s₁ (s₂ (s₁ w))) q := by rw [hcomm w]
      _ = s₂ (s₂ (s₁ (s₁ w))) q := by rw [hcomm (s₁ w)]
  have h21 : s₁ (s₁ (s₂ w)) q = s₂ (s₁ (s₁ w)) q := by rw [hcomm w, hcomm (s₁ w)]
  have h12 : s₁ (s₂ (s₂ w)) q = s₂ (s₂ (s₁ w)) q := by rw [hcomm (s₂ w), hcomm w]
  have hswap : ∀ a b c d : K, (a - b) / (c - d) = (b - a) / (d - c) := fun a b c d ↦ by
    rw [← neg_sub b a, ← neg_sub d c, neg_div_neg_eq]
  rw [h11, h21, h12, hcomm w,
    hswap (β ^ 3) (α ^ 3) (s₁ (s₁ w) q) (s₂ (s₁ w) q),
    hswap (β ^ 3) (α ^ 3) (s₂ (s₁ w) q) (s₂ (s₂ w) q)]
  ring

/-- Nine-point lpBSQ equation on a 2D integer lattice `ℤ × ℤ`. -/
def LpBSQ9Pt2D (w : ℤ × ℤ → K) (α β : K) : Prop :=
  ∀ p : ℤ × ℤ, lpBSQ9Pt shift2N shift2M w α β p = 0

theorem lpBSQ9Pt2D_def (w : ℤ × ℤ → K) (α β : K) :
    LpBSQ9Pt2D w α β = (∀ p : ℤ × ℤ, lpBSQ9Pt shift2N shift2M w α β p = 0) := by rfl

@[simp]
theorem lpBSQ9Pt2D_iff (w : ℤ × ℤ → K) (α β : K) :
    LpBSQ9Pt2D w α β ↔ ∀ p : ℤ × ℤ, lpBSQ9Pt shift2N shift2M w α β p = 0 := by rfl

/-- Equivalence between `Q_{αβ}(w) = 0` and the display equation form of `\eqref{eq:dBSQ}`. -/
theorem lpBSQ9Pt2D_eq_iff (w : ℤ × ℤ → K) (α β : K) :
    LpBSQ9Pt2D w α β ↔
      ∀ p : ℤ × ℤ,
        shift2M (shift2M (shift2N (shift2N w))) p *
            (shift2M (shift2M (shift2N w)) p - shift2M (shift2N (shift2N w)) p) +
          w p * (shift2M w p - shift2N w p) +
          (shift2N w p * shift2M (shift2N (shift2N w)) p -
            shift2M w p * shift2M (shift2M (shift2N w)) p) =
          (α ^ 3 - β ^ 3) / (shift2M (shift2N w) p - shift2N (shift2N w) p) -
            (α ^ 3 - β ^ 3) / (shift2M (shift2M w) p - shift2M (shift2N w) p) := by
  rw [lpBSQ9Pt2D_iff]
  constructor <;> intro h p <;> have hp := h p <;> rw [lpBSQ9Pt_def] at * <;>
    linear_combination hp

/-- Nine-point lpBSQ equations across the three coordinate planes `(n, m)`, `(m, ℓ)`, `(ℓ, n)`
on a 3D integer lattice `ℤ × ℤ × ℤ`. -/
def LpBSQ9Pt3D (w : ℤ × ℤ × ℤ → K) (α β γ : K) : Prop :=
  (∀ q : ℤ × ℤ × ℤ, lpBSQ9Pt shiftN shiftM w α β q = 0) ∧
  (∀ q : ℤ × ℤ × ℤ, lpBSQ9Pt shiftM shiftL w β γ q = 0) ∧
  (∀ q : ℤ × ℤ × ℤ, lpBSQ9Pt shiftL shiftN w γ α q = 0)

theorem lpBSQ9Pt3D_def (w : ℤ × ℤ × ℤ → K) (α β γ : K) :
    LpBSQ9Pt3D w α β γ =
      ((∀ q : ℤ × ℤ × ℤ, lpBSQ9Pt shiftN shiftM w α β q = 0) ∧
       (∀ q : ℤ × ℤ × ℤ, lpBSQ9Pt shiftM shiftL w β γ q = 0) ∧
       (∀ q : ℤ × ℤ × ℤ, lpBSQ9Pt shiftL shiftN w γ α q = 0)) := by rfl

@[simp]
theorem lpBSQ9Pt3D_iff (w : ℤ × ℤ × ℤ → K) (α β γ : K) :
    LpBSQ9Pt3D w α β γ ↔
      (∀ q : ℤ × ℤ × ℤ, lpBSQ9Pt shiftN shiftM w α β q = 0) ∧
      (∀ q : ℤ × ℤ × ℤ, lpBSQ9Pt shiftM shiftL w β γ q = 0) ∧
      (∀ q : ℤ × ℤ × ℤ, lpBSQ9Pt shiftL shiftN w γ α q = 0) := by rfl

private lemma lpBSQ_dx_shift_pullback {ι : Type*} (σ₁ σ₂ : ι → ι)
    (hcomm : ∀ q, σ₁ (σ₂ q) = σ₂ (σ₁ q))
    {w x y : ι → K} {α β : K}
    (hsol : LpBSQ3CompOn (fun f q ↦ f (σ₁ q)) (fun f q ↦ f (σ₂ q)) w x y α β)
    (q : ι) (h00 : w (σ₂ q) ≠ w (σ₁ q))
    (h10 : w (σ₂ (σ₁ q)) ≠ w (σ₁ (σ₁ q)))
    (h01 : w (σ₂ (σ₂ q)) ≠ w (σ₁ (σ₂ q))) :
    x (σ₂ (σ₂ (σ₁ q))) - x (σ₁ (σ₂ (σ₁ q))) =
      ((α ^ 3 - β ^ 3) * (w (σ₂ (σ₂ q)) - 2 * w (σ₂ (σ₁ q)) + w (σ₁ (σ₁ q))) +
        (w (σ₂ (σ₂ q)) - w (σ₂ (σ₁ q))) * (w (σ₂ (σ₁ q)) - w (σ₁ (σ₁ q))) *
          (w (σ₂ q) * w (σ₂ (σ₂ (σ₁ q))) - w (σ₁ q) * w (σ₂ (σ₁ (σ₁ q))) -
            w q * w (σ₂ q) + w q * w (σ₁ q))) /
        ((w (σ₂ (σ₂ q)) - w (σ₂ (σ₁ q))) * (w (σ₂ (σ₁ q)) - w (σ₁ (σ₁ q)))) := by
  rw [lpBSQ3CompOn_iff] at hsol
  have hne00 : w (σ₂ q) - w (σ₁ q) ≠ 0 := sub_ne_zero.mpr h00
  have hne10 : w (σ₂ (σ₁ q)) - w (σ₁ (σ₁ q)) ≠ 0 := sub_ne_zero.mpr h10
  have hne01' : w (σ₂ (σ₂ q)) - w (σ₂ (σ₁ q)) ≠ 0 := by
    simpa [hcomm q] using sub_ne_zero.mpr h01
  have hy_diff : y (σ₂ q) - y (σ₁ q) = w q * (w (σ₂ q) - w (σ₁ q)) := by
    have h2 := (hsol q).2.1; rw [eq_div_iff hne00] at h2; exact h2.symm
  have hx10 := (hsol (σ₁ q)).2.2; have hx01 := (hsol (σ₂ q)).2.2
  dsimp only at hx10 hx01
  rw [hcomm (σ₁ q)]
  rw [hcomm q] at hx01
  have hsub :
      x (σ₂ (σ₂ (σ₁ q))) - x (σ₂ (σ₁ (σ₁ q))) =
        (w (σ₂ q) * w (σ₂ (σ₂ (σ₁ q))) - w (σ₁ q) * w (σ₂ (σ₁ (σ₁ q))) -
          (y (σ₂ q) - y (σ₁ q))) +
          ((β ^ 3 - α ^ 3) / (w (σ₂ (σ₂ q)) - w (σ₂ (σ₁ q))) -
            (β ^ 3 - α ^ 3) / (w (σ₂ (σ₁ q)) - w (σ₁ (σ₁ q)))) := by
    linear_combination hx01 - hx10
  rw [hsub, hy_diff]; field_simp; ring

private lemma lpBSQ9Pt_pullback_of_lpBSQ3Comp {ι : Type*} (σ₁ σ₂ : ι → ι)
    (hcomm : ∀ q, σ₁ (σ₂ q) = σ₂ (σ₁ q))
    {w x y : ι → K} {α β : K}
    (hsol : LpBSQ3CompOn (fun f q ↦ f (σ₁ q)) (fun f q ↦ f (σ₂ q)) w x y α β)
    (q : ι) (h00 : w (σ₂ q) ≠ w (σ₁ q))
    (h10 : w (σ₂ (σ₁ q)) ≠ w (σ₁ (σ₁ q)))
    (h01 : w (σ₂ (σ₂ q)) ≠ w (σ₁ (σ₂ q)))
    (h11 : w (σ₂ (σ₂ (σ₁ q))) ≠ w (σ₁ (σ₂ (σ₁ q)))) :
    lpBSQ9Pt (fun f r ↦ f (σ₁ r)) (fun f r ↦ f (σ₂ r)) w α β q = 0 := by
  have hne10 : w (σ₂ (σ₁ q)) - w (σ₁ (σ₁ q)) ≠ 0 := sub_ne_zero.mpr h10
  have hne01 : w (σ₂ (σ₂ q)) - w (σ₂ (σ₁ q)) ≠ 0 := by
    simpa [hcomm q] using sub_ne_zero.mpr h01
  have hne11 : w (σ₂ (σ₂ (σ₁ q))) - w (σ₂ (σ₁ (σ₁ q))) ≠ 0 := by
    simpa [hcomm] using sub_ne_zero.mpr h11
  have hdx := lpBSQ_dx_shift_pullback σ₁ σ₂ hcomm hsol q h00 h10 h01
  rw [lpBSQ3CompOn_iff] at hsol
  have hw22 := (hsol (σ₂ (σ₁ q))).1; dsimp only at hw22
  rw [lpBSQ9Pt_def]; dsimp only
  simp only [hcomm] at hdx hw22 ⊢
  rw [hw22, hdx]; field_simp; ring

/-- Intermediate difference identity for `shift2M (shift2N (shift2M x - shift2N x))` derived
from the 2D three-component lpBSQ system. -/
theorem lpBSQ3Comp2D_dx_shift_identity {w x y : ℤ × ℤ → K} {α β : K}
    (hsol : LpBSQ3Comp2D w x y α β) (p : ℤ × ℤ)
    (h00 : shift2M w p ≠ shift2N w p)
    (h10 : shift2M (shift2N w) p ≠ shift2N (shift2N w) p)
    (h01 : shift2M (shift2M w) p ≠ shift2N (shift2M w) p) :
    shift2M (shift2N (fun r ↦ shift2M x r - shift2N x r)) p =
      ((α ^ 3 - β ^ 3) *
          (shift2M (shift2M w) p - 2 * shift2M (shift2N w) p + shift2N (shift2N w) p) +
        (shift2M (shift2M w) p - shift2M (shift2N w) p) *
          (shift2M (shift2N w) p - shift2N (shift2N w) p) *
          (shift2M w p * shift2M (shift2M (shift2N w)) p -
            shift2N w p * shift2M (shift2N (shift2N w)) p -
            w p * shift2M w p + w p * shift2N w p)) /
        ((shift2M (shift2M w) p - shift2M (shift2N w) p) *
          (shift2M (shift2N w) p - shift2N (shift2N w) p)) := by
  have hsol' :
      LpBSQ3CompOn (fun f (q : ℤ × ℤ) ↦ f (q.1 + 1, q.2))
        (fun f (q : ℤ × ℤ) ↦ f (q.1, q.2 + 1)) w x y α β := by
    rw [lpBSQ3CompOn_iff]; rw [lpBSQ3Comp2D_iff] at hsol
    intro ⟨n, m⟩; simpa [shift2N_apply, shift2M_apply] using hsol (n, m)
  rcases p with ⟨n, m⟩
  have h := lpBSQ_dx_shift_pullback (fun q : ℤ × ℤ ↦ (q.1 + 1, q.2))
    (fun q : ℤ × ℤ ↦ (q.1, q.2 + 1)) (fun _ ↦ rfl) hsol' (n, m)
    (by simpa [shift2N_apply, shift2M_apply] using h00)
    (by simpa [shift2N_apply, shift2M_apply] using h10)
    (by simpa [shift2N_apply, shift2M_apply] using h01)
  simpa [shift2N_apply, shift2M_apply] using h

/-- Pointwise derivation of the nine-point lpBSQ equation from the 2D three-component system
under the four local denominator nonvanishing hypotheses. -/
theorem lpBSQ9Pt_at_of_lpBSQ3Comp2D {w x y : ℤ × ℤ → K} {α β : K}
    (hsol : LpBSQ3Comp2D w x y α β) (p : ℤ × ℤ)
    (h00 : shift2M w p ≠ shift2N w p)
    (h10 : shift2M (shift2N w) p ≠ shift2N (shift2N w) p)
    (h01 : shift2M (shift2M w) p ≠ shift2N (shift2M w) p)
    (h11 : shift2M (shift2M (shift2N w)) p ≠ shift2N (shift2M (shift2N w)) p) :
    lpBSQ9Pt shift2N shift2M w α β p = 0 := by
  have hsol' :
      LpBSQ3CompOn (fun f (q : ℤ × ℤ) ↦ f (q.1 + 1, q.2))
        (fun f (q : ℤ × ℤ) ↦ f (q.1, q.2 + 1)) w x y α β := by
    rw [lpBSQ3CompOn_iff]; rw [lpBSQ3Comp2D_iff] at hsol
    intro ⟨n, m⟩; simpa [shift2N_apply, shift2M_apply] using hsol (n, m)
  rcases p with ⟨n, m⟩
  have h := lpBSQ9Pt_pullback_of_lpBSQ3Comp (fun q : ℤ × ℤ ↦ (q.1 + 1, q.2))
    (fun q : ℤ × ℤ ↦ (q.1, q.2 + 1)) (fun _ ↦ rfl) hsol' (n, m)
    (by simpa [shift2N_apply, shift2M_apply] using h00)
    (by simpa [shift2N_apply, shift2M_apply] using h10)
    (by simpa [shift2N_apply, shift2M_apply] using h01)
    (by simpa [shift2N_apply, shift2M_apply] using h11)
  simpa [lpBSQ9Pt_def, shift2N_apply, shift2M_apply] using h

/-- Any 2D three-component lpBSQ solution with everywhere nonvanishing denominator `wh ≠ wt`
satisfies the nine-point lpBSQ equation `LpBSQ9Pt2D`. -/
theorem lpBSQ9Pt2D_of_lpBSQ3Comp2D {w x y : ℤ × ℤ → K} {α β : K}
    (hsol : LpBSQ3Comp2D w x y α β) (hden : ∀ p : ℤ × ℤ, shift2M w p ≠ shift2N w p) :
    LpBSQ9Pt2D w α β := by
  rw [lpBSQ9Pt2D_iff]; intro ⟨n, m⟩
  exact lpBSQ9Pt_at_of_lpBSQ3Comp2D hsol (n, m) (hden (n, m))
    (by simpa [shift2N_apply, shift2M_apply] using hden (n + 1, m))
    (by simpa [shift2N_apply, shift2M_apply] using hden (n, m + 1))
    (by simpa [shift2N_apply, shift2M_apply] using hden (n + 1, m + 1))

/-- Any 3D three-component lpBSQ solution with nonvanishing edge denominators satisfies the
nine-point lpBSQ equations on all three coordinate planes. -/
theorem lpBSQ9Pt3D_of_lpBSQ3Comp3D {w x y : ℤ × ℤ × ℤ → K} {α β γ : K}
    (hsol : LpBSQ3Comp3D w x y α β γ)
    (hnm : ∀ q : ℤ × ℤ × ℤ, shiftM w q ≠ shiftN w q)
    (hnl : ∀ q : ℤ × ℤ × ℤ, shiftL w q ≠ shiftN w q)
    (hml : ∀ q : ℤ × ℤ × ℤ, shiftL w q ≠ shiftM w q) :
    LpBSQ9Pt3D w α β γ := by
  rw [lpBSQ3Comp3D_iff] at hsol; rw [lpBSQ9Pt3D_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro ⟨n, m, l⟩
    have hsol' :
        LpBSQ3CompOn (fun f (q : ℤ × ℤ × ℤ) ↦ f (q.1 + 1, q.2.1, q.2.2))
          (fun f (q : ℤ × ℤ × ℤ) ↦ f (q.1, q.2.1 + 1, q.2.2)) w x y α β := by
      rw [lpBSQ3CompOn_iff]; intro ⟨a, b, c⟩
      simpa [shiftN_apply, shiftM_apply] using
        (lpBSQ3CompOn_iff _ _ _ _ _ _ _).mp hsol.1 (a, b, c)
    have h := lpBSQ9Pt_pullback_of_lpBSQ3Comp
      (fun q : ℤ × ℤ × ℤ ↦ (q.1 + 1, q.2.1, q.2.2))
      (fun q : ℤ × ℤ × ℤ ↦ (q.1, q.2.1 + 1, q.2.2)) (fun _ ↦ rfl) hsol' (n, m, l)
      (by simpa [shiftN_apply, shiftM_apply] using hnm (n, m, l))
      (by simpa [shiftN_apply, shiftM_apply] using hnm (n + 1, m, l))
      (by simpa [shiftN_apply, shiftM_apply] using hnm (n, m + 1, l))
      (by simpa [shiftN_apply, shiftM_apply] using hnm (n + 1, m + 1, l))
    simpa [lpBSQ9Pt_def, shiftN_apply, shiftM_apply] using h
  · intro ⟨n, m, l⟩
    have hsol' :
        LpBSQ3CompOn (fun f (q : ℤ × ℤ × ℤ) ↦ f (q.1, q.2.1 + 1, q.2.2))
          (fun f (q : ℤ × ℤ × ℤ) ↦ f (q.1, q.2.1, q.2.2 + 1)) w x y β γ := by
      rw [lpBSQ3CompOn_iff]; intro ⟨a, b, c⟩
      simpa [shiftM_apply, shiftL_apply] using
        (lpBSQ3CompOn_iff _ _ _ _ _ _ _).mp hsol.2.2 (a, b, c)
    have h := lpBSQ9Pt_pullback_of_lpBSQ3Comp
      (fun q : ℤ × ℤ × ℤ ↦ (q.1, q.2.1 + 1, q.2.2))
      (fun q : ℤ × ℤ × ℤ ↦ (q.1, q.2.1, q.2.2 + 1)) (fun _ ↦ rfl) hsol' (n, m, l)
      (by simpa [shiftM_apply, shiftL_apply] using hml (n, m, l))
      (by simpa [shiftM_apply, shiftL_apply] using hml (n, m + 1, l))
      (by simpa [shiftM_apply, shiftL_apply] using hml (n, m, l + 1))
      (by simpa [shiftM_apply, shiftL_apply] using hml (n, m + 1, l + 1))
    simpa [lpBSQ9Pt_def, shiftM_apply, shiftL_apply] using h
  · intro ⟨n, m, l⟩
    have hswap := (lpBSQ3CompOn_swap (shiftN_shiftL (α := K))).mp hsol.2.1
    have hsol' :
        LpBSQ3CompOn (fun f (q : ℤ × ℤ × ℤ) ↦ f (q.1, q.2.1, q.2.2 + 1))
          (fun f (q : ℤ × ℤ × ℤ) ↦ f (q.1 + 1, q.2.1, q.2.2)) w x y γ α := by
      rw [lpBSQ3CompOn_iff]; intro ⟨a, b, c⟩
      simpa [shiftL_apply, shiftN_apply] using
        (lpBSQ3CompOn_iff _ _ _ _ _ _ _).mp hswap (a, b, c)
    have h := lpBSQ9Pt_pullback_of_lpBSQ3Comp
      (fun q : ℤ × ℤ × ℤ ↦ (q.1, q.2.1, q.2.2 + 1))
      (fun q : ℤ × ℤ × ℤ ↦ (q.1 + 1, q.2.1, q.2.2)) (fun _ ↦ rfl) hsol' (n, m, l)
      (by simpa [shiftL_apply, shiftN_apply] using (hnl (n, m, l)).symm)
      (by simpa [shiftL_apply, shiftN_apply] using (hnl (n, m, l + 1)).symm)
      (by simpa [shiftL_apply, shiftN_apply] using (hnl (n + 1, m, l)).symm)
      (by simpa [shiftL_apply, shiftN_apply] using (hnl (n + 1, m, l + 1)).symm)
    simpa [lpBSQ9Pt_def, shiftL_apply, shiftN_apply] using h

end NinePoint

end Papers.arxiv_2601_05565

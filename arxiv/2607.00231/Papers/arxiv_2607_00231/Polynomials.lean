module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roozbeh Gharakhloo, Nicholas S. Witte, "The
   $2j-k$ and $j-2k$ Bi-orthogonal Polynomials on the Unit Circle: Further Properties and
   Riemann-Hilbert Characterizations", arXiv:2607.00231, https://arxiv.org/abs/2607.00231.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Reverse
public import Papers.arxiv_2607_00231.SlantedMoments

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Unnormalized and Normalized Slanted Bi-Orthogonal Polynomials

Determinantal polynomial families `polyP`, `polyQ`, `polyR`, `polyS`, their unnormalized forms
over commutative rings, bi-orthogonal norms `normH` and `normG`, subleading coefficients,
reciprocal polynomials `recipPoly`, and odd-part quotients `oddPartQuot`, following Gharakhloo and
Witte (`arXiv:2607.00231v1`).

## Main declarations

* `unnormMatP`, `unnormPolyP`, `unnormMatQ`, `unnormPolyQ`, `unnormMatR`, `unnormPolyR`,
  `unnormMatS`, `unnormPolyS`: bordered determinantal polynomials over a commutative ring.
* `polyP`, `polyQ`, `polyR`, `polyS`, `normH`, `normG`: normalized polynomials and norms over a
  field.
* `subLeadP`, `subLeadQ`, `subLeadR`, `subLeadS`: subleading polynomial coefficients.
* `recipPoly`, `oddPartQuot`: degree-`n` reciprocal polynomial $f^*(z) = z^n f(z^{-1})$ and
  even polynomial representing $(f(z) - f(-z)) / (2z)$.

## Source correspondence

* Section 1 Eqs. (12)–(18): `polyP`, `polyQ`, `polyR`, `polyS`, `normH`, `normG`.
* Section 1 Eq. (26) and Section 7: `oddPartQuot`, `recipPoly`.
-/

public section

namespace Papers.arxiv_2607_00231

/-! ### Unnormalized and Normalized Polynomials -/

section Polynomials

section CommRingPolys

variable {R : Type*} [CommRing R]

/-- The $(n+1)\times(n+1)$ bordered matrix defining the unnormalized $2j-k$ polynomial
$D_n^{(r)} P_n(z; r)$. -/
noncomputable def unnormMatP (w : ℤ → R) (r : ℤ) (n : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) (Polynomial R) :=
  Matrix.of fun j k : Fin (n + 1) ↦
    if (j : ℕ) < n then Polynomial.C (w (2 * (j : ℤ) - (k : ℤ) + r))
    else Polynomial.X ^ (k : ℕ)

/-- Definitional formula for `unnormMatP`. -/
theorem unnormMatP_def (w : ℤ → R) (r : ℤ) (n : ℕ) :
    unnormMatP w r n = Matrix.of fun j k : Fin (n + 1) ↦
      if (j : ℕ) < n then Polynomial.C (w (2 * (j : ℤ) - (k : ℤ) + r))
      else Polynomial.X ^ (k : ℕ) := by
  unfold unnormMatP; rfl

/-- Entrywise evaluation of `unnormMatP`. -/
@[simp, grind =] theorem unnormMatP_apply (w : ℤ → R) (r : ℤ) {n : ℕ} (j k : Fin (n + 1)) :
    unnormMatP w r n j k =
      if (j : ℕ) < n then Polynomial.C (w (2 * (j : ℤ) - (k : ℤ) + r))
      else Polynomial.X ^ (k : ℕ) := by
  unfold unnormMatP; rfl

/-- The unnormalized $2j-k$ polynomial $D_n^{(r)} P_n(z; r) = \det \mathrm{unnormMatP}(w, r, n)$.
-/
noncomputable def unnormPolyP (w : ℤ → R) (r : ℤ) (n : ℕ) : Polynomial R :=
  (unnormMatP w r n).det

/-- Definitional formula for `unnormPolyP`. -/
theorem unnormPolyP_def (w : ℤ → R) (r : ℤ) (n : ℕ) :
    unnormPolyP w r n = (unnormMatP w r n).det := by
  unfold unnormPolyP; rfl

/-- Evaluation of `unnormPolyP` at `z : R` as a scalar matrix determinant. -/
theorem unnormPolyP_eval (w : ℤ → R) (r : ℤ) (n : ℕ) (z : R) :
    (unnormPolyP w r n).eval z = (Matrix.of fun j k : Fin (n + 1) ↦
      if (j : ℕ) < n then w (2 * (j : ℤ) - (k : ℤ) + r) else z ^ (k : ℕ)).det := by
  rw [unnormPolyP_def, ← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1; ext j k
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, unnormMatP_apply, Matrix.of_apply,
    Polynomial.coe_evalRingHom]
  split_ifs <;> simp

/-- Base case `unnormPolyP w r 0 = 1`. -/
@[simp, grind =] theorem unnormPolyP_zero (w : ℤ → R) (r : ℤ) :
    unnormPolyP w r 0 = 1 := by
  simp [unnormPolyP_def, Matrix.det_unique]

/-- The $(n+1)\times(n+1)$ bordered matrix defining the unnormalized $2j-k$ polynomial
$D_n^{(r)} Q_n(z; r)$. -/
noncomputable def unnormMatQ (w : ℤ → R) (r : ℤ) (n : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) (Polynomial R) :=
  Matrix.of fun j k : Fin (n + 1) ↦
    if (k : ℕ) < n then Polynomial.C (w (2 * (j : ℤ) - (k : ℤ) + r))
    else Polynomial.X ^ (j : ℕ)

/-- Definitional formula for `unnormMatQ`. -/
theorem unnormMatQ_def (w : ℤ → R) (r : ℤ) (n : ℕ) :
    unnormMatQ w r n = Matrix.of fun j k : Fin (n + 1) ↦
      if (k : ℕ) < n then Polynomial.C (w (2 * (j : ℤ) - (k : ℤ) + r))
      else Polynomial.X ^ (j : ℕ) := by
  unfold unnormMatQ; rfl

/-- Entrywise evaluation of `unnormMatQ`. -/
@[simp, grind =] theorem unnormMatQ_apply (w : ℤ → R) (r : ℤ) {n : ℕ} (j k : Fin (n + 1)) :
    unnormMatQ w r n j k =
      if (k : ℕ) < n then Polynomial.C (w (2 * (j : ℤ) - (k : ℤ) + r))
      else Polynomial.X ^ (j : ℕ) := by
  unfold unnormMatQ; rfl

/-- The unnormalized $2j-k$ polynomial $D_n^{(r)} Q_n(z; r) = \det \mathrm{unnormMatQ}(w, r, n)$.
-/
noncomputable def unnormPolyQ (w : ℤ → R) (r : ℤ) (n : ℕ) : Polynomial R :=
  (unnormMatQ w r n).det

/-- Definitional formula for `unnormPolyQ`. -/
theorem unnormPolyQ_def (w : ℤ → R) (r : ℤ) (n : ℕ) :
    unnormPolyQ w r n = (unnormMatQ w r n).det := by
  unfold unnormPolyQ; rfl

/-- Evaluation of `unnormPolyQ` at `z : R` as a scalar matrix determinant. -/
theorem unnormPolyQ_eval (w : ℤ → R) (r : ℤ) (n : ℕ) (z : R) :
    (unnormPolyQ w r n).eval z = (Matrix.of fun j k : Fin (n + 1) ↦
      if (k : ℕ) < n then w (2 * (j : ℤ) - (k : ℤ) + r) else z ^ (j : ℕ)).det := by
  rw [unnormPolyQ_def, ← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1; ext j k
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, unnormMatQ_apply, Matrix.of_apply,
    Polynomial.coe_evalRingHom]
  split_ifs <;> simp

/-- Base case `unnormPolyQ w r 0 = 1`. -/
@[simp, grind =] theorem unnormPolyQ_zero (w : ℤ → R) (r : ℤ) :
    unnormPolyQ w r 0 = 1 := by
  simp [unnormPolyQ_def, Matrix.det_unique]

/-- The $(n+1)\times(n+1)$ bordered matrix defining the unnormalized $j-2k$ polynomial
$E_n^{(s)} R_n(z; s)$. -/
noncomputable def unnormMatR (w : ℤ → R) (s : ℤ) (n : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) (Polynomial R) :=
  Matrix.of fun j k : Fin (n + 1) ↦
    if (j : ℕ) < n then Polynomial.C (w ((j : ℤ) - 2 * (k : ℤ) + s))
    else Polynomial.X ^ (k : ℕ)

/-- Definitional formula for `unnormMatR`. -/
theorem unnormMatR_def (w : ℤ → R) (s : ℤ) (n : ℕ) :
    unnormMatR w s n = Matrix.of fun j k : Fin (n + 1) ↦
      if (j : ℕ) < n then Polynomial.C (w ((j : ℤ) - 2 * (k : ℤ) + s))
      else Polynomial.X ^ (k : ℕ) := by
  unfold unnormMatR; rfl

/-- Entrywise evaluation of `unnormMatR`. -/
@[simp, grind =] theorem unnormMatR_apply (w : ℤ → R) (s : ℤ) {n : ℕ} (j k : Fin (n + 1)) :
    unnormMatR w s n j k =
      if (j : ℕ) < n then Polynomial.C (w ((j : ℤ) - 2 * (k : ℤ) + s))
      else Polynomial.X ^ (k : ℕ) := by
  unfold unnormMatR; rfl

/-- Transpose duality between `unnormMatR` and `unnormMatQ`. -/
theorem unnormMatR_eq_transpose_unnormMatQ (w : ℤ → R) (s : ℤ) (n : ℕ) :
    unnormMatR w s n = (unnormMatQ (fun k ↦ w (-k)) (-s) n).transpose := by
  ext j k
  simp only [unnormMatR_apply, Matrix.transpose_apply, unnormMatQ_apply]
  split_ifs
  · have hidx : (j : ℤ) - 2 * (k : ℤ) + s = -(2 * (k : ℤ) - (j : ℤ) + -s) := by ring
    rw [hidx]
  · rfl

/-- The unnormalized $j-2k$ polynomial $E_n^{(s)} R_n(z; s) = \det \mathrm{unnormMatR}(w, s, n)$.
-/
noncomputable def unnormPolyR (w : ℤ → R) (s : ℤ) (n : ℕ) : Polynomial R :=
  (unnormMatR w s n).det

/-- Definitional formula for `unnormPolyR`. -/
theorem unnormPolyR_def (w : ℤ → R) (s : ℤ) (n : ℕ) :
    unnormPolyR w s n = (unnormMatR w s n).det := by
  unfold unnormPolyR; rfl

/-- Evaluation of `unnormPolyR` at `z : R` as a scalar matrix determinant. -/
theorem unnormPolyR_eval (w : ℤ → R) (s : ℤ) (n : ℕ) (z : R) :
    (unnormPolyR w s n).eval z = (Matrix.of fun j k : Fin (n + 1) ↦
      if (j : ℕ) < n then w ((j : ℤ) - 2 * (k : ℤ) + s) else z ^ (k : ℕ)).det := by
  rw [unnormPolyR_def, ← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1; ext j k
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, unnormMatR_apply, Matrix.of_apply,
    Polynomial.coe_evalRingHom]
  split_ifs <;> simp

/-- Base case `unnormPolyR w s 0 = 1`. -/
@[simp, grind =] theorem unnormPolyR_zero (w : ℤ → R) (s : ℤ) :
    unnormPolyR w s 0 = 1 := by
  simp [unnormPolyR_def, Matrix.det_unique]

/-- Polynomial duality `unnormPolyR w s n = unnormPolyQ (fun k ↦ w (-k)) (-s) n`. -/
theorem unnormPolyR_eq_unnormPolyQ_neg (w : ℤ → R) (s : ℤ) (n : ℕ) :
    unnormPolyR w s n = unnormPolyQ (fun k ↦ w (-k)) (-s) n := by
  rw [unnormPolyR_def, unnormMatR_eq_transpose_unnormMatQ, Matrix.det_transpose, ← unnormPolyQ_def]

/-- The $(n+1)\times(n+1)$ bordered matrix defining the unnormalized $j-2k$ polynomial
$E_n^{(s)} S_n(z; s)$. -/
noncomputable def unnormMatS (w : ℤ → R) (s : ℤ) (n : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) (Polynomial R) :=
  Matrix.of fun j k : Fin (n + 1) ↦
    if (k : ℕ) < n then Polynomial.C (w ((j : ℤ) - 2 * (k : ℤ) + s))
    else Polynomial.X ^ (j : ℕ)

/-- Definitional formula for `unnormMatS`. -/
theorem unnormMatS_def (w : ℤ → R) (s : ℤ) (n : ℕ) :
    unnormMatS w s n = Matrix.of fun j k : Fin (n + 1) ↦
      if (k : ℕ) < n then Polynomial.C (w ((j : ℤ) - 2 * (k : ℤ) + s))
      else Polynomial.X ^ (j : ℕ) := by
  unfold unnormMatS; rfl

/-- Entrywise evaluation of `unnormMatS`. -/
@[simp, grind =] theorem unnormMatS_apply (w : ℤ → R) (s : ℤ) {n : ℕ} (j k : Fin (n + 1)) :
    unnormMatS w s n j k =
      if (k : ℕ) < n then Polynomial.C (w ((j : ℤ) - 2 * (k : ℤ) + s))
      else Polynomial.X ^ (j : ℕ) := by
  unfold unnormMatS; rfl

/-- Transpose duality between `unnormMatS` and `unnormMatP`. -/
theorem unnormMatS_eq_transpose_unnormMatP (w : ℤ → R) (s : ℤ) (n : ℕ) :
    unnormMatS w s n = (unnormMatP (fun k ↦ w (-k)) (-s) n).transpose := by
  ext j k
  simp only [unnormMatS_apply, Matrix.transpose_apply, unnormMatP_apply]
  split_ifs
  · have hidx : (j : ℤ) - 2 * (k : ℤ) + s = -(2 * (k : ℤ) - (j : ℤ) + -s) := by ring
    rw [hidx]
  · rfl

/-- The unnormalized $j-2k$ polynomial $E_n^{(s)} S_n(z; s) = \det \mathrm{unnormMatS}(w, s, n)$.
-/
noncomputable def unnormPolyS (w : ℤ → R) (s : ℤ) (n : ℕ) : Polynomial R :=
  (unnormMatS w s n).det

/-- Definitional formula for `unnormPolyS`. -/
theorem unnormPolyS_def (w : ℤ → R) (s : ℤ) (n : ℕ) :
    unnormPolyS w s n = (unnormMatS w s n).det := by
  unfold unnormPolyS; rfl

/-- Evaluation of `unnormPolyS` at `z : R` as a scalar matrix determinant. -/
theorem unnormPolyS_eval (w : ℤ → R) (s : ℤ) (n : ℕ) (z : R) :
    (unnormPolyS w s n).eval z = (Matrix.of fun j k : Fin (n + 1) ↦
      if (k : ℕ) < n then w ((j : ℤ) - 2 * (k : ℤ) + s) else z ^ (j : ℕ)).det := by
  rw [unnormPolyS_def, ← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1; ext j k
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, unnormMatS_apply, Matrix.of_apply,
    Polynomial.coe_evalRingHom]
  split_ifs <;> simp

/-- Base case `unnormPolyS w s 0 = 1`. -/
@[simp, grind =] theorem unnormPolyS_zero (w : ℤ → R) (s : ℤ) :
    unnormPolyS w s 0 = 1 := by
  simp [unnormPolyS_def, Matrix.det_unique]

/-- Polynomial duality `unnormPolyS w s n = unnormPolyP (fun k ↦ w (-k)) (-s) n`. -/
theorem unnormPolyS_eq_unnormPolyP_neg (w : ℤ → R) (s : ℤ) (n : ℕ) :
    unnormPolyS w s n = unnormPolyP (fun k ↦ w (-k)) (-s) n := by
  rw [unnormPolyS_def, unnormMatS_eq_transpose_unnormMatP, Matrix.det_transpose, ← unnormPolyP_def]

end CommRingPolys

section FieldPolys

variable {K : Type*} [Field K]

/-- The normalized $2j-k$ polynomial $P_n(z; r) = (D_n^{(r)})^{-1} \cdot
\mathrm{unnormPolyP}(w, r, n)$. -/
noncomputable def polyP (w : ℤ → K) (r : ℤ) (n : ℕ) : Polynomial K :=
  (detD w r n)⁻¹ • unnormPolyP w r n

/-- Definitional formula for `polyP`. -/
theorem polyP_def (w : ℤ → K) (r : ℤ) (n : ℕ) :
    polyP w r n = (detD w r n)⁻¹ • unnormPolyP w r n := by
  unfold polyP; rfl

/-- Evaluation of `polyP` at `z : K`. -/
theorem polyP_eval (w : ℤ → K) (r : ℤ) (n : ℕ) (z : K) :
    (polyP w r n).eval z = (detD w r n)⁻¹ * (unnormPolyP w r n).eval z := by
  rw [polyP_def, Polynomial.smul_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C]

/-- Base case `polyP w r 0 = 1`. -/
@[simp, grind =] theorem polyP_zero (w : ℤ → K) (r : ℤ) :
    polyP w r 0 = 1 := by
  simp [polyP_def]

/-- The normalized $2j-k$ polynomial $Q_n(z; r) = (D_n^{(r)})^{-1} \cdot
\mathrm{unnormPolyQ}(w, r, n)$. -/
noncomputable def polyQ (w : ℤ → K) (r : ℤ) (n : ℕ) : Polynomial K :=
  (detD w r n)⁻¹ • unnormPolyQ w r n

/-- Definitional formula for `polyQ`. -/
theorem polyQ_def (w : ℤ → K) (r : ℤ) (n : ℕ) :
    polyQ w r n = (detD w r n)⁻¹ • unnormPolyQ w r n := by
  unfold polyQ; rfl

/-- Evaluation of `polyQ` at `z : K`. -/
theorem polyQ_eval (w : ℤ → K) (r : ℤ) (n : ℕ) (z : K) :
    (polyQ w r n).eval z = (detD w r n)⁻¹ * (unnormPolyQ w r n).eval z := by
  rw [polyQ_def, Polynomial.smul_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C]

/-- Base case `polyQ w r 0 = 1`. -/
@[simp, grind =] theorem polyQ_zero (w : ℤ → K) (r : ℤ) :
    polyQ w r 0 = 1 := by
  simp [polyQ_def]

/-- The normalized $j-2k$ polynomial $R_n(z; s) = (E_n^{(s)})^{-1} \cdot
\mathrm{unnormPolyR}(w, s, n)$. -/
noncomputable def polyR (w : ℤ → K) (s : ℤ) (n : ℕ) : Polynomial K :=
  (detE w s n)⁻¹ • unnormPolyR w s n

/-- Definitional formula for `polyR`. -/
theorem polyR_def (w : ℤ → K) (s : ℤ) (n : ℕ) :
    polyR w s n = (detE w s n)⁻¹ • unnormPolyR w s n := by
  unfold polyR; rfl

/-- Evaluation of `polyR` at `z : K`. -/
theorem polyR_eval (w : ℤ → K) (s : ℤ) (n : ℕ) (z : K) :
    (polyR w s n).eval z = (detE w s n)⁻¹ * (unnormPolyR w s n).eval z := by
  rw [polyR_def, Polynomial.smul_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C]

/-- Base case `polyR w s 0 = 1`. -/
@[simp, grind =] theorem polyR_zero (w : ℤ → K) (s : ℤ) :
    polyR w s 0 = 1 := by
  simp [polyR_def]

/-- Polynomial duality `polyR w s n = polyQ (fun k ↦ w (-k)) (-s) n`. -/
theorem polyR_eq_polyQ_neg (w : ℤ → K) (s : ℤ) (n : ℕ) :
    polyR w s n = polyQ (fun k ↦ w (-k)) (-s) n := by
  rw [polyR_def, polyQ_def, detE_eq_detD_neg, unnormPolyR_eq_unnormPolyQ_neg]

/-- The normalized $j-2k$ polynomial $S_n(z; s) = (E_n^{(s)})^{-1} \cdot
\mathrm{unnormPolyS}(w, s, n)$. -/
noncomputable def polyS (w : ℤ → K) (s : ℤ) (n : ℕ) : Polynomial K :=
  (detE w s n)⁻¹ • unnormPolyS w s n

/-- Definitional formula for `polyS`. -/
theorem polyS_def (w : ℤ → K) (s : ℤ) (n : ℕ) :
    polyS w s n = (detE w s n)⁻¹ • unnormPolyS w s n := by
  unfold polyS; rfl

/-- Evaluation of `polyS` at `z : K`. -/
theorem polyS_eval (w : ℤ → K) (s : ℤ) (n : ℕ) (z : K) :
    (polyS w s n).eval z = (detE w s n)⁻¹ * (unnormPolyS w s n).eval z := by
  rw [polyS_def, Polynomial.smul_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C]

/-- Base case `polyS w s 0 = 1`. -/
@[simp, grind =] theorem polyS_zero (w : ℤ → K) (s : ℤ) :
    polyS w s 0 = 1 := by
  simp [polyS_def]

/-- Polynomial duality `polyS w s n = polyP (fun k ↦ w (-k)) (-s) n`. -/
theorem polyS_eq_polyP_neg (w : ℤ → K) (s : ℤ) (n : ℕ) :
    polyS w s n = polyP (fun k ↦ w (-k)) (-s) n := by
  rw [polyS_def, polyP_def, detE_eq_detD_neg, unnormPolyS_eq_unnormPolyP_neg]

/-- The $2j-k$ bi-orthogonal norm $h_n^{(r)} = D_{n+1}^{(r)} / D_n^{(r)}$. -/
def normH (w : ℤ → K) (r : ℤ) (n : ℕ) : K :=
  detD w r (n + 1) / detD w r n

/-- Definitional formula for `normH`. -/
theorem normH_def (w : ℤ → K) (r : ℤ) (n : ℕ) :
    normH w r n = detD w r (n + 1) / detD w r n := by
  unfold normH; rfl

/-- Base case `normH w r 0 = w r`. -/
@[simp, grind =] theorem normH_zero (w : ℤ → K) (r : ℤ) :
    normH w r 0 = w r := by
  simp [normH_def]

/-- The $j-2k$ bi-orthogonal norm $g_n^{(s)} = E_{n+1}^{(s)} / E_n^{(s)}$. -/
def normG (w : ℤ → K) (s : ℤ) (n : ℕ) : K :=
  detE w s (n + 1) / detE w s n

/-- Definitional formula for `normG`. -/
theorem normG_def (w : ℤ → K) (s : ℤ) (n : ℕ) :
    normG w s n = detE w s (n + 1) / detE w s n := by
  unfold normG; rfl

/-- Base case `normG w s 0 = w s`. -/
@[simp, grind =] theorem normG_zero (w : ℤ → K) (s : ℤ) :
    normG w s 0 = w s := by
  simp [normG_def]

/-- Norm duality `normG w s n = normH (fun k ↦ w (-k)) (-s) n`. -/
theorem normG_eq_normH_neg (w : ℤ → K) (s : ℤ) (n : ℕ) :
    normG w s n = normH (fun k ↦ w (-k)) (-s) n := by
  rw [normG_def, normH_def, detE_eq_detD_neg, detE_eq_detD_neg]

/-- The $j$-th subleading coefficient $p_{n,j}^{(r)}$ of $P_n(z; r)$, equal to the coefficient of
$z^{n-j}$ when $j \le n$ and $0$ otherwise. -/
noncomputable def subLeadP (w : ℤ → K) (r : ℤ) (n j : ℕ) : K :=
  if j ≤ n then (polyP w r n).coeff (n - j) else 0

/-- Definitional formula for `subLeadP`. -/
theorem subLeadP_def (w : ℤ → K) (r : ℤ) (n j : ℕ) :
    subLeadP w r n j = if j ≤ n then (polyP w r n).coeff (n - j) else 0 := by
  unfold subLeadP; rfl

@[simp, grind =] theorem subLeadP_of_le (w : ℤ → K) (r : ℤ) {n j : ℕ} (h : j ≤ n) :
    subLeadP w r n j = (polyP w r n).coeff (n - j) := by
  rw [subLeadP_def, ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn h))]

@[simp, grind =] theorem subLeadP_of_gt (w : ℤ → K) (r : ℤ) {n j : ℕ} (h : n < j) :
    subLeadP w r n j = 0 := by
  rw [subLeadP_def, ite_eq_right_iff.mpr (fun hn ↦ False.elim (Nat.not_le.mpr h hn))]

/-- Base case `subLeadP w r 0 j = if j = 0 then 1 else 0`. -/
theorem subLeadP_zero (w : ℤ → K) (r : ℤ) (j : ℕ) :
    subLeadP w r 0 j = if j = 0 then 1 else 0 := by
  rcases eq_or_ne j 0 with rfl | hj
  · simp
  · simp [hj, Nat.pos_of_ne_zero hj]

/-- The $j$-th subleading coefficient $q_{n,j}^{(r)}$ of $Q_n(z; r)$, equal to the coefficient of
$z^{n-j}$ when $j \le n$ and $0$ otherwise. -/
noncomputable def subLeadQ (w : ℤ → K) (r : ℤ) (n j : ℕ) : K :=
  if j ≤ n then (polyQ w r n).coeff (n - j) else 0

/-- Definitional formula for `subLeadQ`. -/
theorem subLeadQ_def (w : ℤ → K) (r : ℤ) (n j : ℕ) :
    subLeadQ w r n j = if j ≤ n then (polyQ w r n).coeff (n - j) else 0 := by
  unfold subLeadQ; rfl

@[simp, grind =] theorem subLeadQ_of_le (w : ℤ → K) (r : ℤ) {n j : ℕ} (h : j ≤ n) :
    subLeadQ w r n j = (polyQ w r n).coeff (n - j) := by
  rw [subLeadQ_def, ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn h))]

@[simp, grind =] theorem subLeadQ_of_gt (w : ℤ → K) (r : ℤ) {n j : ℕ} (h : n < j) :
    subLeadQ w r n j = 0 := by
  rw [subLeadQ_def, ite_eq_right_iff.mpr (fun hn ↦ False.elim (Nat.not_le.mpr h hn))]

/-- Base case `subLeadQ w r 0 j = if j = 0 then 1 else 0`. -/
theorem subLeadQ_zero (w : ℤ → K) (r : ℤ) (j : ℕ) :
    subLeadQ w r 0 j = if j = 0 then 1 else 0 := by
  rcases eq_or_ne j 0 with rfl | hj
  · simp
  · simp [hj, Nat.pos_of_ne_zero hj]

/-- The $j$-th subleading coefficient $r_{n,j}^{(s)}$ of $R_n(z; s)$, equal to the coefficient of
$z^{n-j}$ when $j \le n$ and $0$ otherwise. -/
noncomputable def subLeadR (w : ℤ → K) (s : ℤ) (n j : ℕ) : K :=
  if j ≤ n then (polyR w s n).coeff (n - j) else 0

/-- Definitional formula for `subLeadR`. -/
theorem subLeadR_def (w : ℤ → K) (s : ℤ) (n j : ℕ) :
    subLeadR w s n j = if j ≤ n then (polyR w s n).coeff (n - j) else 0 := by
  unfold subLeadR; rfl

@[simp, grind =] theorem subLeadR_of_le (w : ℤ → K) (s : ℤ) {n j : ℕ} (h : j ≤ n) :
    subLeadR w s n j = (polyR w s n).coeff (n - j) := by
  rw [subLeadR_def, ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn h))]

@[simp, grind =] theorem subLeadR_of_gt (w : ℤ → K) (s : ℤ) {n j : ℕ} (h : n < j) :
    subLeadR w s n j = 0 := by
  rw [subLeadR_def, ite_eq_right_iff.mpr (fun hn ↦ False.elim (Nat.not_le.mpr h hn))]

/-- Base case `subLeadR w s 0 j = if j = 0 then 1 else 0`. -/
theorem subLeadR_zero (w : ℤ → K) (s : ℤ) (j : ℕ) :
    subLeadR w s 0 j = if j = 0 then 1 else 0 := by
  rcases eq_or_ne j 0 with rfl | hj
  · simp
  · simp [hj, Nat.pos_of_ne_zero hj]

/-- The $j$-th subleading coefficient $s_{n,j}^{(s)}$ of $S_n(z; s)$, equal to the coefficient of
$z^{n-j}$ when $j \le n$ and $0$ otherwise. -/
noncomputable def subLeadS (w : ℤ → K) (s : ℤ) (n j : ℕ) : K :=
  if j ≤ n then (polyS w s n).coeff (n - j) else 0

/-- Definitional formula for `subLeadS`. -/
theorem subLeadS_def (w : ℤ → K) (s : ℤ) (n j : ℕ) :
    subLeadS w s n j = if j ≤ n then (polyS w s n).coeff (n - j) else 0 := by
  unfold subLeadS; rfl

@[simp, grind =] theorem subLeadS_of_le (w : ℤ → K) (s : ℤ) {n j : ℕ} (h : j ≤ n) :
    subLeadS w s n j = (polyS w s n).coeff (n - j) := by
  rw [subLeadS_def, ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn h))]

@[simp, grind =] theorem subLeadS_of_gt (w : ℤ → K) (s : ℤ) {n j : ℕ} (h : n < j) :
    subLeadS w s n j = 0 := by
  rw [subLeadS_def, ite_eq_right_iff.mpr (fun hn ↦ False.elim (Nat.not_le.mpr h hn))]

/-- Base case `subLeadS w s 0 j = if j = 0 then 1 else 0`. -/
theorem subLeadS_zero (w : ℤ → K) (s : ℤ) (j : ℕ) :
    subLeadS w s 0 j = if j = 0 then 1 else 0 := by
  rcases eq_or_ne j 0 with rfl | hj
  · simp
  · simp [hj, Nat.pos_of_ne_zero hj]

end FieldPolys

section RecipAndOdd

/-- The degree-`n` reciprocal polynomial $f_n^*(z) = z^n f_n(z^{-1})$, formalized via
`Polynomial.reflect n f`. -/
noncomputable def recipPoly {K : Type*} [Field K] (n : ℕ) (f : Polynomial K) : Polynomial K :=
  Polynomial.reflect n f

/-- Definitional formula for `recipPoly`. -/
theorem recipPoly_def {K : Type*} [Field K] (n : ℕ) (f : Polynomial K) :
    recipPoly n f = Polynomial.reflect n f := by
  unfold recipPoly; rfl

@[simp, grind =] theorem coeff_recipPoly {K : Type*} [Field K] (n : ℕ) (f : Polynomial K)
    (k : ℕ) :
    (recipPoly n f).coeff k = f.coeff (Polynomial.revAt n k) := by
  rw [recipPoly_def, Polynomial.coeff_reflect]

/-- Evaluation of `recipPoly n f` at nonzero `z` as `z ^ n * f.eval z⁻¹`. -/
theorem eval_recipPoly_eq_pow_mul_eval_inv {K : Type*} [Field K] {n : ℕ} {f : Polynomial K}
    (hf : f.natDegree ≤ n) {z : K} (hz : z ≠ 0) :
    (recipPoly n f).eval z = z ^ n * f.eval z⁻¹ := by
  have : Invertible z⁻¹ := invertibleOfNonzero (inv_ne_zero hz)
  have h := Polynomial.eval₂_reflect_mul_pow (RingHom.id K) z⁻¹ n f hf
  simp only [invOf_eq_inv, inv_inv, Polynomial.eval₂_eq_eval_map, Polynomial.map_id] at h
  rw [recipPoly_def]
  have hmul : (Polynomial.reflect n f).eval z =
      ((Polynomial.reflect n f).eval z * z⁻¹ ^ n) * z ^ n := by
    rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hz, one_pow, mul_one]
  rw [hmul, h, mul_comm]

/-- Constant term of `recipPoly n f` equals `f.coeff n`. -/
@[simp, grind =] theorem recipPoly_eval_zero {K : Type*} [Field K] (n : ℕ) (f : Polynomial K) :
    (recipPoly n f).eval 0 = f.coeff n := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_recipPoly, Polynomial.revAt_zero]

/-- If `f` is monic of degree `n`, then `(recipPoly n f).eval 0 = 1`. -/
theorem recipPoly_eval_zero_of_monic_of_natDegree {K : Type*} [Field K] {n : ℕ} {f : Polynomial K}
    (hm : f.Monic) (hd : f.natDegree = n) :
    (recipPoly n f).eval 0 = 1 := by
  rw [recipPoly_eval_zero, ← hd, ← Polynomial.leadingCoeff, hm.leadingCoeff]

/-- Degree bound `(recipPoly n f).natDegree ≤ n` when `f.natDegree ≤ n`. -/
theorem natDegree_recipPoly_le {K : Type*} [Field K] {n : ℕ} {f : Polynomial K}
    (hf : f.natDegree ≤ n) :
    (recipPoly n f).natDegree ≤ n := by
  simpa [recipPoly_def, max_eq_left hf] using Polynomial.natDegree_reflect_le (N := n) (p := f)

/-- The odd-part quotient polynomial $\sum_{k} f_{2k+1} z^{2k}$ representing
$(f(z) - f(-z)) / (2z)$ without division by $z$. -/
noncomputable def oddPartQuot {R : Type*} [CommRing R] (f : Polynomial R) : Polynomial R :=
  ∑ k ∈ Finset.range ((f.natDegree + 1) / 2),
    Polynomial.C (f.coeff (2 * k + 1)) * Polynomial.X ^ (2 * k)

/-- Definitional formula for `oddPartQuot`. -/
theorem oddPartQuot_def {R : Type*} [CommRing R] (f : Polynomial R) :
    oddPartQuot f = ∑ k ∈ Finset.range ((f.natDegree + 1) / 2),
      Polynomial.C (f.coeff (2 * k + 1)) * Polynomial.X ^ (2 * k) := by
  unfold oddPartQuot; rfl

@[simp, grind =] theorem coeff_oddPartQuot {R : Type*} [CommRing R] (f : Polynomial R) (m : ℕ) :
    (oddPartQuot f).coeff m = if Even m then f.coeff (m + 1) else 0 := by
  rw [oddPartQuot_def, ← Polynomial.lcoeff_apply, map_sum]
  simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
  by_cases hm : Even m
  · rw [ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn hm))]
    rcases hm with ⟨j, rfl⟩
    rw [show j + j = 2 * j by ring]
    by_cases hj : j < (f.natDegree + 1) / 2
    · rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj
        exact ite_eq_right_iff.mpr (fun h ↦ False.elim (hkj (by omega)))
      · intro hj'; exact absurd (Finset.mem_range.mpr hj) hj'
    · have hlt : f.natDegree < 2 * j + 1 := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, Finset.sum_eq_zero]
      intro k hk
      rw [Finset.mem_range] at hk
      exact ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega))
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hm h)), Finset.sum_eq_zero]
    intro k _
    exact ite_eq_right_iff.mpr (fun h ↦ False.elim (hm ⟨k, by omega⟩))

private lemma coeff_comp_neg_X {R : Type*} [CommRing R] (f : Polynomial R) (m : ℕ) :
    (f.comp (-Polynomial.X)).coeff m = (-1 : R) ^ m * f.coeff m := by
  induction f using Polynomial.induction_on' generalizing m with
  | add p q ihp ihq =>
    simp only [Polynomial.add_comp, Polynomial.coeff_add, ihp, ihq, mul_add]
  | monomial n a =>
    have hnegX : (-Polynomial.X : Polynomial R) ^ n =
        Polynomial.C ((-1 : R) ^ n) * Polynomial.X ^ n := by
      rw [neg_pow]
      congr 1
      simp [map_pow]
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp, hnegX, ← mul_assoc, ← map_mul,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
    split_ifs with h
    · subst h; ring
    · simp

/-- Polynomial identity `2 * X * oddPartQuot f = f - f.comp (-X)`. -/
theorem two_mul_X_mul_oddPartQuot {R : Type*} [CommRing R] (f : Polynomial R) :
    2 * Polynomial.X * oddPartQuot f = f - f.comp (-Polynomial.X) := by
  ext m
  cases m with
  | zero =>
    simp [coeff_comp_neg_X]
  | succ k =>
    have hC2 : (2 : Polynomial R) = Polynomial.C (2 : R) := (map_ofNat Polynomial.C 2).symm
    rw [mul_assoc, hC2, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, Polynomial.coeff_sub,
      coeff_comp_neg_X, coeff_oddPartQuot]
    by_cases hk : Even k
    · have hodd : (-1 : R) ^ (k + 1) = -1 := by
        rcases hk with ⟨j, rfl⟩
        rw [show j + j + 1 = 2 * j + 1 by ring, pow_add, pow_mul]; norm_num
      simp [hk, hodd]; ring
    · have heven : (-1 : R) ^ (k + 1) = 1 := by
        rcases Nat.not_even_iff_odd.mp hk with ⟨j, rfl⟩
        rw [show 2 * j + 1 + 1 = 2 * (j + 1) by ring, pow_mul]; norm_num
      simp [hk, heven]

/-- Polynomial identity `2 * oddPartQuot (X * f) = f + f.comp (-X)`. -/
theorem two_mul_oddPartQuot_X_mul {R : Type*} [CommRing R] (f : Polynomial R) :
    2 * oddPartQuot (Polynomial.X * f) = f + f.comp (-Polynomial.X) := by
  ext m
  have hC2 : (2 : Polynomial R) = Polynomial.C (2 : R) := (map_ofNat Polynomial.C 2).symm
  rw [hC2, Polynomial.coeff_C_mul, coeff_oddPartQuot, Polynomial.coeff_X_mul,
    Polynomial.coeff_add, coeff_comp_neg_X]
  by_cases hm : Even m
  · have heven : (-1 : R) ^ m = 1 := by
      rcases hm with ⟨j, rfl⟩; rw [show j + j = 2 * j by ring, pow_mul]; norm_num
    simp [hm, heven]; ring
  · have hodd : (-1 : R) ^ m = -1 := by
      rcases Nat.not_even_iff_odd.mp hm with ⟨j, rfl⟩
      rw [pow_add, pow_mul]; norm_num
    simp [hm, hodd]

/-- Shifting by `X ^ 2` inside `oddPartQuot`. -/
theorem oddPartQuot_X_sq_mul {R : Type*} [CommRing R] (f : Polynomial R) :
    oddPartQuot (Polynomial.X ^ 2 * f) = Polynomial.X ^ 2 * oddPartQuot f := by
  ext m
  rcases m with _ | _ | m
  · simp [Polynomial.coeff_X_pow_mul']
  · simp [Polynomial.coeff_X_pow_mul']
  · have hm1 : 2 ≤ m + 1 + 1 := by omega
    have hm2 : 2 ≤ m + 1 + 1 + 1 := by omega
    rw [coeff_oddPartQuot, Polynomial.coeff_X_pow_mul',
      ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn hm2)), Polynomial.coeff_X_pow_mul',
      ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn hm1)), coeff_oddPartQuot,
      show m + 1 + 1 - 2 = m by omega, show m + 1 + 1 + 1 - 2 = m + 1 by omega]
    by_cases hm : Even m
    · have hev : Even (m + 1 + 1) := by rcases hm with ⟨j, rfl⟩; exact ⟨j + 1, by omega⟩
      simp [hm, hev]
    · have hnev : ¬ Even (m + 1 + 1) := fun ⟨j, hj⟩ ↦ hm ⟨j - 1, by omega⟩
      simp [hm, hnev]

/-- Polynomial identity `2 * oddPartQuot (X ^ 2 * f) = X * (f - f.comp (-X))`. -/
theorem two_mul_oddPartQuot_X_sq_mul {R : Type*} [CommRing R] (f : Polynomial R) :
    2 * oddPartQuot (Polynomial.X ^ 2 * f) = Polynomial.X * (f - f.comp (-Polynomial.X)) := by
  rw [oddPartQuot_X_sq_mul, show 2 * (Polynomial.X ^ 2 * oddPartQuot f) =
    Polynomial.X * (2 * Polynomial.X * oddPartQuot f) by ring, two_mul_X_mul_oddPartQuot]

@[simp, grind =] theorem oddPartQuot_eval_zero {R : Type*} [CommRing R] (f : Polynomial R) :
    (oddPartQuot f).eval 0 = f.coeff 1 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_oddPartQuot]
  simp

/-- Degree bound `(oddPartQuot f).natDegree ≤ f.natDegree - 1`. -/
theorem natDegree_oddPartQuot_le {R : Type*} [CommRing R] (f : Polynomial R) :
    (oddPartQuot f).natDegree ≤ f.natDegree - 1 := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_
  rw [coeff_oddPartQuot]
  split_ifs
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  · rfl

/-- Division form `(oddPartQuot f).eval z = (f.eval z - f.eval (-z)) / (2 * z)` for `z ≠ 0`. -/
theorem oddPartQuot_eval_eq_sub_div {K : Type*} [Field K] [CharZero K] (f : Polynomial K)
    {z : K} (hz : z ≠ 0) :
    (oddPartQuot f).eval z = (f.eval z - f.eval (-z)) / (2 * z) := by
  have h := congr_arg (Polynomial.eval z) (two_mul_X_mul_oddPartQuot f)
  simp only [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_sub,
    Polynomial.eval_comp, Polynomial.eval_neg] at h
  exact eq_div_of_mul_eq (mul_ne_zero two_ne_zero hz) (by linear_combination h)

/-- Division form `(oddPartQuot (X * f)).eval z = (f.eval z + f.eval (-z)) / 2`. -/
theorem oddPartQuot_X_mul_eval_eq_add_div {K : Type*} [Field K] [CharZero K]
    (f : Polynomial K) (z : K) :
    (oddPartQuot (Polynomial.X * f)).eval z = (f.eval z + f.eval (-z)) / 2 := by
  have h := congr_arg (Polynomial.eval z) (two_mul_oddPartQuot_X_mul f)
  simp only [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_add,
    Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X] at h
  exact eq_div_of_mul_eq two_ne_zero (by linear_combination h)

/-- Division form `(oddPartQuot (X ^ 2 * f)).eval z = z * (f.eval z - f.eval (-z)) / 2`. -/
theorem oddPartQuot_X_sq_mul_eval_eq_mul_sub_div {K : Type*} [Field K] [CharZero K]
    (f : Polynomial K) (z : K) :
    (oddPartQuot (Polynomial.X ^ 2 * f)).eval z = z * (f.eval z - f.eval (-z)) / 2 := by
  have h := congr_arg (Polynomial.eval z) (two_mul_oddPartQuot_X_sq_mul f)
  simp only [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_sub,
    Polynomial.eval_comp, Polynomial.eval_neg] at h
  exact eq_div_of_mul_eq two_ne_zero (by linear_combination h)

end RecipAndOdd

end Polynomials

end Papers.arxiv_2607_00231

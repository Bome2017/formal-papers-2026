module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayon Roy, Anupam Singh, "Surjectivity of
   Engel Maps over trace zero matrices in $\mathrm{M}_2(\mathcal{O})$", arXiv:2607.21171,
   https://arxiv.org/abs/2607.21171. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_21171.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# Unconditional Surjectivity of Engel Maps on $\mathfrak{sl}_2(k)$

This module proves the unconditional surjectivity of every $(m+1)$-th Engel map
$\bar e_{m+1} \colon \mathfrak{sl}_2(k) \times \mathfrak{sl}_2(k) \to \mathfrak{sl}_2(k)$
for every field $k$ of characteristic $\neq 2$ and every $m \in \mathbb{N}$ under standard Lean
axioms, thereby removing the "large enough field" requirement of Bandman–Gordeev–Kunyavskii–
Plotkin (Corollary 4.4) for $\mathfrak{sl}_2(k)$ and specializing at $m = 0$ to Thompson's
commutator theorem on $\mathfrak{sl}_2(k)$.

## Proof summary

For any $g, h_2 \in \mathfrak{sl}_2(R)$ over a commutative ring $R$, direct $2 \times 2$
computation shows $g h_2 + h_2 g = \mathrm{tr}(g h_2) I$. When $\mathrm{tr}(g h_2) = 0$ and
$h_2^2 = I$, the matrices $g$ and $h_2$ anticommute ($h_2 g = -g h_2$) and satisfy
$\bar e_1(g, h_2) = 2 g h_2$, $\bar e_1(g h_2, h_2) = 2 g$, and $\bar e_2(g, h_2) = 4 g$.
By induction on $r \in \mathbb{N}$,
$$
  \bar e_{2r}(g, h_2) = 4^r g, \qquad
  \bar e_{2r+1}(g h_2, h_2) = 2 \cdot 4^r g.
$$
Over any field $k$, an explicit orthogonal involution $h_2 \in \mathfrak{sl}_2(k)$ with
$h_2^2 = I$ and $\mathrm{tr}(g h_2) = 0$ always exists (via `TauCeti.slFinTwoEquivFun`), and
rescaling $g$ or $g h_2$ by $(4^r)^{-1}$ or $(2 \cdot 4^r)^{-1}$ when $\mathrm{char}(k) \neq 2$
gives surjectivity of $\bar e_{m+1}$.

## Main declarations

- `Papers.arxiv_2607_21171.engelMap_add`: composition identity
  $e_{a+b}(X, Y) = e_a(e_b(X, Y), Y)$.
- `Papers.arxiv_2607_21171.sl_mul_add_mul_eq_trace_smul_one`:
  $g h_2 + h_2 g = \mathrm{tr}(g h_2) I$ for $g, h_2 \in \mathfrak{sl}_2(R)$.
- `Papers.arxiv_2607_21171.engelMap_two_mul_of_trace_mul_eq_zero_of_sq_one`,
  `Papers.arxiv_2607_21171.engelMap_two_mul_add_one_of_trace_mul_eq_zero_of_sq_one`:
  even and odd Engel power formulas for an orthogonal involution.
- `Papers.arxiv_2607_21171.exists_sl_orthogonal_sq_one`: existence of
  $h_2 \in \mathfrak{sl}_2(k)$ with $h_2^2 = I$ and $\mathrm{tr}(g h_2) = 0$ for every
  $g \in \mathfrak{sl}_2(k)$.
- `Papers.arxiv_2607_21171.surjective_slEngelMap_field`: unconditional surjectivity of
  $\bar e_{m+1} \colon \mathfrak{sl}_2(k) \times \mathfrak{sl}_2(k) \to \mathfrak{sl}_2(k)$.
- `Papers.arxiv_2607_21171.range_engelMap_field_eq_sl`:
  $\mathrm{Im}(\bar e_{m+1}) = \mathfrak{sl}_2(k)$ in $\mathrm{M}_2(k)$.
- `Papers.arxiv_2607_21171.surjective_sl_lieBracket_field`: surjectivity of the Lie bracket
  $[\cdot, \cdot]$ on $\mathfrak{sl}_2(k)$.

## Source correspondence

- Section 1 (`intro.tex`, `arXiv:2607.21171`, line 6):
  Thompson's commutator theorem on $\mathfrak{sl}_2(k)$ for $\mathrm{char}(k) \neq 2$.
- Section 4 (`surj.tex`, `arXiv:2607.21171`,
  Corollary , lines 101–103): removes the "large enough field" hypothesis of
  Bandman–Gordeev–Kunyavskii–Plotkin Corollary 4.4 for $\mathfrak{sl}_2(k)$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_21171

open Matrix LieAlgebra.SpecialLinear

/-! ### Anticommutation and Engel iterates on $\mathfrak{sl}_2$ -/

section TraceOrthoAlgebra

/-- Composition identity for Engel maps: $e_{a+b}(X, Y) = e_a(e_b(X, Y), Y)$. -/
theorem engelMap_add {R : Type*} [CommRing R] {n : Type*} [Fintype n]
    (a b : ℕ) (X Y : Matrix n n R) :
    engelMap (a + b) X Y = engelMap a (engelMap b X Y) Y := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_add, engelMap_succ, engelMap_succ, ih]

/-- For any $g, h_2 \in \mathfrak{sl}_2(R)$, the anticommutator $g h_2 + h_2 g$ equals
$\mathrm{tr}(g h_2) I$. -/
theorem sl_mul_add_mul_eq_trace_smul_one {R : Type*} [CommRing R] (g h₂ : sl (Fin 2) R) :
    g.1 * h₂.1 + h₂.1 * g.1 =
      Matrix.trace (g.1 * h₂.1) • (1 : Matrix (Fin 2) (Fin 2) R) := by
  have hg := TauCeti.val_one_one_eq_neg_val_zero_zero g
  have hh := TauCeti.val_one_one_eq_neg_val_zero_zero h₂
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.trace, Matrix.diag, Fin.sum_univ_two, hg, hh] <;>
    ring

private theorem sl_mul_eq_neg_mul_of_trace_mul_eq_zero {R : Type*} [CommRing R]
    {g h₂ : sl (Fin 2) R} (htr : Matrix.trace (g.1 * h₂.1) = 0) :
    h₂.1 * g.1 = -(g.1 * h₂.1) := by
  have hzero : g.1 * h₂.1 + h₂.1 * g.1 = 0 := by
    rw [sl_mul_add_mul_eq_trace_smul_one, htr, zero_smul]
  exact eq_neg_of_add_eq_zero_right hzero

private theorem two_smul_matrix_eq {R : Type*} [CommRing R] {n : Type*}
    (A : Matrix n n R) : A + A = (2 : R) • A :=
  (two_smul R A).symm

/-- If $g, h_2 \in \mathfrak{sl}_2(R)$ satisfy $\mathrm{tr}(g h_2) = 0$, then
$e_1(g, h_2) = 2 g h_2$. -/
theorem engelMap_one_of_trace_mul_eq_zero {R : Type*} [CommRing R]
    {g h₂ : sl (Fin 2) R} (htr : Matrix.trace (g.1 * h₂.1) = 0) :
    engelMap 1 g.1 h₂.1 = (2 : R) • (g.1 * h₂.1) := by
  rw [engelMap_one, sl_mul_eq_neg_mul_of_trace_mul_eq_zero htr, sub_neg_eq_add,
    two_smul_matrix_eq]

/-- If $g, h_2 \in \mathfrak{sl}_2(R)$ satisfy $\mathrm{tr}(g h_2) = 0$ and $h_2^2 = I$, then
$e_1(g h_2, h_2) = 2 g$. -/
theorem engelMap_one_mul_of_trace_mul_eq_zero_of_sq_one {R : Type*} [CommRing R]
    {g h₂ : sl (Fin 2) R} (htr : Matrix.trace (g.1 * h₂.1) = 0) (hsq : h₂.1 * h₂.1 = 1) :
    engelMap 1 (g.1 * h₂.1) h₂.1 = (2 : R) • g.1 := by
  have h1 : (g.1 * h₂.1) * h₂.1 = g.1 := by
    rw [Matrix.mul_assoc, hsq, Matrix.mul_one]
  have h2 : h₂.1 * (g.1 * h₂.1) = -g.1 := by
    rw [← Matrix.mul_assoc, sl_mul_eq_neg_mul_of_trace_mul_eq_zero htr, Matrix.neg_mul, h1]
  rw [engelMap_one, h1, h2, sub_neg_eq_add, two_smul_matrix_eq]

/-- If $g, h_2 \in \mathfrak{sl}_2(R)$ satisfy $\mathrm{tr}(g h_2) = 0$ and $h_2^2 = I$, then
$e_2(g, h_2) = 4 g$. -/
theorem engelMap_two_of_trace_mul_eq_zero_of_sq_one {R : Type*} [CommRing R]
    {g h₂ : sl (Fin 2) R} (htr : Matrix.trace (g.1 * h₂.1) = 0) (hsq : h₂.1 * h₂.1 = 1) :
    engelMap 2 g.1 h₂.1 = (4 : R) • g.1 := by
  rw [engelMap_add 1 1 g.1 h₂.1, engelMap_one_of_trace_mul_eq_zero htr, engelMap_smul_left,
    engelMap_one_mul_of_trace_mul_eq_zero_of_sq_one htr hsq, smul_smul]
  norm_num

/-- For $g, h_2 \in \mathfrak{sl}_2(R)$ with $\mathrm{tr}(g h_2) = 0$ and $h_2^2 = I$, the
even Engel iterates satisfy $e_{2r}(g, h_2) = 4^r g$. -/
theorem engelMap_two_mul_of_trace_mul_eq_zero_of_sq_one {R : Type*} [CommRing R]
    {g h₂ : sl (Fin 2) R} (htr : Matrix.trace (g.1 * h₂.1) = 0) (hsq : h₂.1 * h₂.1 = 1)
    (r : ℕ) :
    engelMap (2 * r) g.1 h₂.1 = (4 : R) ^ r • g.1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.mul_succ, engelMap_add, engelMap_two_of_trace_mul_eq_zero_of_sq_one htr hsq,
      engelMap_smul_left, ih, smul_smul, mul_comm (4 : R) ((4 : R) ^ r), ← pow_succ]

/-- For $g, h_2 \in \mathfrak{sl}_2(R)$ with $\mathrm{tr}(g h_2) = 0$ and $h_2^2 = I$, the
odd Engel iterates on $g h_2$ satisfy $e_{2r+1}(g h_2, h_2) = 2 \cdot 4^r g$. -/
theorem engelMap_two_mul_add_one_of_trace_mul_eq_zero_of_sq_one {R : Type*} [CommRing R]
    {g h₂ : sl (Fin 2) R} (htr : Matrix.trace (g.1 * h₂.1) = 0) (hsq : h₂.1 * h₂.1 = 1)
    (r : ℕ) :
    engelMap (2 * r + 1) (g.1 * h₂.1) h₂.1 = ((2 : R) * (4 : R) ^ r) • g.1 := by
  rw [engelMap_add, engelMap_one_mul_of_trace_mul_eq_zero_of_sq_one htr hsq,
    engelMap_smul_left, engelMap_two_mul_of_trace_mul_eq_zero_of_sq_one htr hsq, smul_smul]

end TraceOrthoAlgebra

/-! ### Orthogonal involutions in $\mathfrak{sl}_2(k)$ -/

section OrthogonalInvolution

private theorem slFinTwoEquivFun_symm_mul_self {R : Type*} [CommRing R] (x y z : R) :
    ((TauCeti.slFinTwoEquivFun R).symm ![y, z, x]).1 *
      ((TauCeti.slFinTwoEquivFun R).symm ![y, z, x]).1 =
      (x * x + y * z) • (1 : Matrix (Fin 2) (Fin 2) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [TauCeti.slFinTwoEquivFun_symm_apply, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring

private theorem trace_mul_slFinTwoEquivFun_symm {R : Type*} [CommRing R]
    (g : sl (Fin 2) R) (x y z : R) :
    Matrix.trace (g.1 * ((TauCeti.slFinTwoEquivFun R).symm ![y, z, x]).1) =
      2 * g.1 0 0 * x + g.1 0 1 * z + g.1 1 0 * y := by
  have hg := TauCeti.val_one_one_eq_neg_val_zero_zero g
  simp [TauCeti.slFinTwoEquivFun_symm_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Fin.sum_univ_two, hg]
  ring

/-- Over any field $k$, every $g \in \mathfrak{sl}_2(k)$ admits an orthogonal involution
$h_2 \in \mathfrak{sl}_2(k)$ satisfying $h_2^2 = I$ and $\mathrm{tr}(g h_2) = 0$. -/
theorem exists_sl_orthogonal_sq_one {k : Type*} [Field k] (g : sl (Fin 2) k) :
    ∃ h₂ : sl (Fin 2) k, h₂.1 * h₂.1 = 1 ∧ Matrix.trace (g.1 * h₂.1) = 0 := by
  by_cases hb : g.1 0 1 ≠ 0
  · refine ⟨(TauCeti.slFinTwoEquivFun k).symm ![0, -(2 * g.1 0 0) / g.1 0 1, 1], ?_, ?_⟩
    · rw [slFinTwoEquivFun_symm_mul_self]
      simp
    · rw [trace_mul_slFinTwoEquivFun_symm]
      field_simp [hb]
      ring
  · by_cases hc : g.1 1 0 ≠ 0
    · refine ⟨(TauCeti.slFinTwoEquivFun k).symm ![-(2 * g.1 0 0) / g.1 1 0, 0, 1], ?_, ?_⟩
      · rw [slFinTwoEquivFun_symm_mul_self]
        simp
      · rw [trace_mul_slFinTwoEquivFun_symm]
        field_simp [hc]
        ring
    · have hb0 : g.1 0 1 = 0 := not_not.mp hb
      have hc0 : g.1 1 0 = 0 := not_not.mp hc
      refine ⟨(TauCeti.slFinTwoEquivFun k).symm ![1, 1, 0], ?_, ?_⟩
      · rw [slFinTwoEquivFun_symm_mul_self]
        simp
      · rw [trace_mul_slFinTwoEquivFun_symm, hb0, hc0]
        simp

/-- Any involution $h_2 \in \mathfrak{sl}_2(k)$ ($h_2^2 = I$) over a field of characteristic
$\neq 2$ has determinant $-1$ and is regular semisimple. -/
theorem isRegularSemisimpleField_of_sl_sq_one {k : Type*} [Field k] [NeZero (2 : k)]
    {h₂ : sl (Fin 2) k} (hsq : h₂.1 * h₂.1 = 1) :
    IsRegularSemisimpleField h₂.1 := by
  rw [isRegularSemisimpleField_sl_iff_det_ne_zero]
  have hdet : (-h₂.1.det) • (1 : Matrix (Fin 2) (Fin 2) k) = 1 := by
    rw [← sl_sq_eq_neg_det_smul_one, hsq]
  have h00 := congr_fun (congr_fun hdet 0) 0
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
  intro hd
  rw [hd, neg_zero] at h00
  exact zero_ne_one h00

end OrthogonalInvolution

/-! ### Unconditional surjectivity on $\mathfrak{sl}_2(k)$ -/

section FieldSurjectivity

/-- Unpacked surjectivity of $\bar e_{m+1}$ on $\mathfrak{sl}_2(k)$ with a regular semisimple
second component, for every field $k$ of characteristic $\neq 2$ and every $m \in \mathbb{N}$. -/
theorem exists_slEngelMap_eq_regular_semisimple {k : Type*} [Field k] [NeZero (2 : k)]
    (m : ℕ) (g : sl (Fin 2) k) :
    ∃ h₁ h₂ : sl (Fin 2) k, slEngelMap m h₁ h₂ = g ∧ IsRegularSemisimpleField h₂.1 := by
  obtain ⟨h₂, hsq, htr⟩ := exists_sl_orthogonal_sq_one g
  have h2 : (2 : k) ≠ 0 := NeZero.ne 2
  have h4 : (4 : k) ≠ 0 := by
    rw [show (4 : k) = 2 * 2 by norm_num]
    exact mul_ne_zero h2 h2
  have hreg : IsRegularSemisimpleField h₂.1 := isRegularSemisimpleField_of_sl_sq_one hsq
  obtain ⟨r, hr | hr⟩ := Nat.even_or_odd' (m + 1)
  · refine ⟨((4 : k) ^ r)⁻¹ • g, h₂, ?_, hreg⟩
    apply Subtype.ext
    rw [val_slEngelMap, hr]
    change engelMap (2 * r) (((4 : k) ^ r)⁻¹ • g.1) h₂.1 = g.1
    rw [engelMap_smul_left, engelMap_two_mul_of_trace_mul_eq_zero_of_sq_one htr hsq r,
      smul_smul, inv_mul_cancel₀ (pow_ne_zero r h4), one_smul]
  · let gh : sl (Fin 2) k := ⟨g.1 * h₂.1, htr⟩
    refine ⟨((2 : k) * (4 : k) ^ r)⁻¹ • gh, h₂, ?_, hreg⟩
    apply Subtype.ext
    rw [val_slEngelMap, hr]
    change engelMap (2 * r + 1) (((2 : k) * (4 : k) ^ r)⁻¹ • (g.1 * h₂.1)) h₂.1 = g.1
    rw [engelMap_smul_left, engelMap_two_mul_add_one_of_trace_mul_eq_zero_of_sq_one htr hsq r,
      smul_smul, inv_mul_cancel₀ (mul_ne_zero h2 (pow_ne_zero r h4)), one_smul]

/-- Over any field $k$ of characteristic $\neq 2$ and for every $m \in \mathbb{N}$, the
$(m+1)$-th Engel map $\bar e_{m+1} \colon \mathfrak{sl}_2(k) \times \mathfrak{sl}_2(k) \to
\mathfrak{sl}_2(k)$ is surjective. -/
theorem surjective_slEngelMap_field {k : Type*} [Field k] [NeZero (2 : k)] (m : ℕ) :
    Function.Surjective (fun p : sl (Fin 2) k × sl (Fin 2) k => slEngelMap m p.1 p.2) := by
  intro g
  obtain ⟨h₁, h₂, hh, _⟩ := exists_slEngelMap_eq_regular_semisimple m g
  exact ⟨(h₁, h₂), hh⟩

/-- Over any field $k$ of characteristic $\neq 2$ and for every $m \in \mathbb{N}$, the image of
$\bar e_{m+1} \colon \mathrm{M}_2(k) \times \mathrm{M}_2(k) \to \mathrm{M}_2(k)$ is
$\mathfrak{sl}_2(k)$. -/
theorem range_engelMap_field_eq_sl {k : Type*} [Field k] [NeZero (2 : k)] (m : ℕ) :
    Set.range (fun p : Matrix (Fin 2) (Fin 2) k × Matrix (Fin 2) (Fin 2) k =>
      engelMap (m + 1) p.1 p.2) =
      (sl (Fin 2) k : Set (Matrix (Fin 2) (Fin 2) k)) := by
  ext A
  constructor
  · rintro ⟨⟨X, Y⟩, rfl⟩
    exact engelMap_succ_mem_sl m X Y
  · intro hA
    obtain ⟨⟨h₁, h₂⟩, hh⟩ := surjective_slEngelMap_field m ⟨A, hA⟩
    refine ⟨(h₁.1, h₂.1), ?_⟩
    simpa [val_slEngelMap] using congr_arg Subtype.val hh

/-- Thompson's commutator theorem on $\mathfrak{sl}_2(k)$: over any field $k$ of characteristic
$\neq 2$, the Lie bracket $[\cdot, \cdot] \colon \mathfrak{sl}_2(k) \times \mathfrak{sl}_2(k)
\to \mathfrak{sl}_2(k)$ is surjective. -/
theorem surjective_sl_lieBracket_field {k : Type*} [Field k] [NeZero (2 : k)] :
    Function.Surjective (fun p : sl (Fin 2) k × sl (Fin 2) k => ⁅p.1, p.2⁆) := by
  intro g
  obtain ⟨⟨h₁, h₂⟩, hh⟩ := surjective_slEngelMap_field 0 g
  refine ⟨(h₁, h₂), ?_⟩
  apply Subtype.ext
  simpa [val_slEngelMap, engelMap_one, Ring.lie_def] using congr_arg Subtype.val hh

end FieldSurjectivity

end Papers.arxiv_2607_21171

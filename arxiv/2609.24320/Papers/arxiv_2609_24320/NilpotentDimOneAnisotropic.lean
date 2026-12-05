module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonid A. Kurdachenko, Oleksandr O. Pypka,
   Mykola M. Semko, "Automorphism Groups of Three-Dimensional Leibniz Algebras: A Complete
   Description", arXiv:2609.24320, https://arxiv.org/abs/2609.24320. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_24320.NilpotentDimOne
public import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Automorphism Groups of Anisotropic Nilpotent 3D Leibniz Algebras (`L₅(β)` and `L₆(δ)`)

This module formalizes the exact matrix descriptions `Ξ(Aut(L)) ≤ GL 3 F` and abstract semidirect
product decompositions for the two anisotropic nilpotent three-dimensional non-Lie left Leibniz
algebras `L₅(β)` (`X² + β` irreducible) and `L₆(δ)` (`X² + X + δ` irreducible) over an
arbitrary field `F`.

## Main declarations

- `quadPoly`, `adjoinQuadCoeff0`, `adjoinQuadCoeff1`: quadratic `AdjoinRoot` normal-form API.
- `matL5`, `xi_L5_mem_iff`, `xi_L5_mem_iff_of_no_root`, `autL5GalAct`, `autL5Act`,
  `autL5_mulEquiv`, `autL5_mulEquiv_of_no_root`: matrix description and semidirect decomposition
  `Aut(L₅(β)) ≃* (F⁺ × F⁺) ⋊ (Kˣ ⋊ {ε : F // ε² = 1})` when `X² + β` has no root in `F`.
- `matL6`, `xi_L6_mem_iff`, `xi_L6_mem_iff_of_no_root`, `irreducible_X_sq_sub_X_add_C`,
  `autL6Act`, `autL6_mulEquiv`, `autL6_mulEquiv_of_no_root`: matrix description and semidirect
  decomposition `Aut(L₆(δ)) ≃* (F⁺ × F⁺) ⋊ Eˣ` when `X² + X + δ` has no root in `F`, where
  `E = AdjoinRoot (X² - X + δ)`.

## Source correspondence

- `automorphism_groups_3d_leibniz.tex`, :
  `xi_L6_mem_iff`, `xi_L6_mem_iff_of_no_root`, `irreducible_X_sq_sub_X_add_C`, `autL6_mulEquiv`,
  `autL6_mulEquiv_of_no_root`.
- `automorphism_groups_3d_leibniz.tex`, :
  `xi_L5_mem_iff`, `xi_L5_mem_iff_of_no_root`, `autL5_mulEquiv`, `autL5_mulEquiv_of_no_root`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_24320

universe u

/-! ### Shared quadratic `AdjoinRoot` helpers for `L₅(β)` and `L₆(δ)` -/

section QuadExt
open Polynomial AdjoinRoot
variable {F : Type u} [Field F]

/-- Monic quadratic polynomial `X² - s X - t` over `F`. -/
noncomputable def quadPoly (s t : F) : Polynomial F := X ^ 2 - C s * X - C t

theorem quadPoly_tail_degree_lt (s t : F) :
    (C s * X + C t).degree < (X ^ 2 : Polynomial F).degree := by
  have h1 : (C s).degree + 1 ≤ 0 + (1 : WithBot ℕ) :=
    add_le_add_left degree_C_le (1 : WithBot ℕ)
  calc (C s * X + C t).degree ≤ max (C s * X).degree (C t).degree := degree_add_le _ _
    _ ≤ max ((C s).degree + X.degree) 0 := max_le_max (degree_mul_le _ _) degree_C_le
    _ ≤ max (0 + (1 : WithBot ℕ)) 0 := by rw [degree_X]; exact max_le_max h1 le_rfl
    _ < (2 : WithBot ℕ) := by decide
    _ = (X ^ 2 : Polynomial F).degree := by simp

theorem quadPoly_degree (s t : F) : (quadPoly s t).degree = 2 := by
  have heq : quadPoly s t = X ^ 2 - (C s * X + C t) := by simp [quadPoly]; ring
  rw [heq, degree_sub_eq_left_of_degree_lt (quadPoly_tail_degree_lt s t)]; simp

theorem quadPoly_monic (s t : F) : (quadPoly s t).Monic := by
  have heq : quadPoly s t = X ^ 2 - (C s * X + C t) := by simp [quadPoly]; ring
  rw [heq]; exact (monic_X_pow 2).sub_of_left (quadPoly_tail_degree_lt s t)

theorem quadPoly_homog_eq_zero {q : Polynomial F} {s t : F} (hq_eq : q = quadPoly s t)
    (hirr : Irreducible q) {x y : F} (h : x ^ 2 - s * x * y - t * y ^ 2 = 0) : x = 0 ∧ y = 0 := by
  by_cases hy : y = 0
  · refine ⟨?_, hy⟩; rw [hy] at h; exact sq_eq_zero_iff.mp (by linear_combination h : x ^ 2 = 0)
  · exfalso
    have hroot : q.IsRoot (x / y) := by
      rw [hq_eq]; simp only [IsRoot, quadPoly, eval_sub, eval_pow, eval_X, eval_mul, eval_C]
      have hdiv : (x / y) ^ 2 - s * (x / y) - t = (x ^ 2 - s * x * y - t * y ^ 2) / y ^ 2 := by
        field_simp
      rw [hdiv, h, zero_div]
    rcases dvd_iff_isRoot.mpr hroot with ⟨r, hr⟩
    rcases hirr.isUnit_or_isUnit hr with hu | hu
    · have hd := natDegree_eq_zero_of_isUnit hu; rw [natDegree_X_sub_C] at hd; omega
    · have hdeg := congrArg natDegree hr
      have hqdeg : q.natDegree = 2 := by
        rw [hq_eq, natDegree_eq_of_degree_eq_some (quadPoly_degree s t)]
      rw [natDegree_mul (X_sub_C_ne_zero _) hu.ne_zero, natDegree_X_sub_C,
        natDegree_eq_zero_of_isUnit hu, hqdeg] at hdeg; omega

theorem irreducible_quadPoly_iff_no_root (s t : F) :
    Irreducible (quadPoly s t) ↔ ∀ x : F, x ^ 2 - s * x - t ≠ 0 := by
  constructor
  · intro hirr x hx
    exact one_ne_zero
      (quadPoly_homog_eq_zero rfl hirr (x := x) (y := 1) (by linear_combination hx)).2
  · intro hno
    have hmon := quadPoly_monic s t
    have hdeg : (quadPoly s t).natDegree = 2 :=
      natDegree_eq_of_degree_eq_some (quadPoly_degree s t)
    refine ⟨fun hu ↦ by have h0 := natDegree_eq_zero_of_isUnit hu; omega, fun A B hAB ↦ ?_⟩
    have hA0 : A ≠ 0 := left_ne_zero_of_mul (hAB ▸ hmon.ne_zero)
    have hB0 : B ≠ 0 := right_ne_zero_of_mul (hAB ▸ hmon.ne_zero)
    have hsum : A.natDegree + B.natDegree = 2 := by rw [← natDegree_mul hA0 hB0, ← hAB, hdeg]
    by_cases hA : A.natDegree = 0
    · left; rw [eq_C_of_natDegree_eq_zero hA] at hA0 ⊢
      exact isUnit_C.mpr (Ne.isUnit (by simpa using hA0))
    · by_cases hB : B.natDegree = 0
      · right; rw [eq_C_of_natDegree_eq_zero hB] at hB0 ⊢
        exact isUnit_C.mpr (Ne.isUnit (by simpa using hB0))
      · exfalso
        have hAeq : A = C (A.coeff 1) * X + C (A.coeff 0) :=
          eq_X_add_C_of_natDegree_le_one (by omega)
        have ha1 : A.coeff 1 ≠ 0 := fun h0 ↦ hA (by rw [hAeq, h0]; simp)
        let x₀ : F := -(A.coeff 0) / A.coeff 1
        have hAx₀ : eval x₀ A = 0 := by rw [hAeq]; simp [x₀]; field_simp; ring
        have hqx₀ : eval x₀ (quadPoly s t) = 0 := by rw [hAB, eval_mul, hAx₀, zero_mul]
        exact hno x₀ (by simpa [quadPoly] using hqx₀)

/-- Constant-term coordinate in `F` of `x : AdjoinRoot p` with respect to `(1, root p)`. -/
noncomputable def adjoinQuadCoeff0 {p : Polynomial F} {s t : F} (hp : p = quadPoly s t)
    (x : AdjoinRoot p) : F := (modByMonicHom (hp ▸ quadPoly_monic s t) x).coeff 0

/-- Root-coefficient coordinate in `F` of `x : AdjoinRoot p` with respect to `(1, root p)`. -/
noncomputable def adjoinQuadCoeff1 {p : Polynomial F} {s t : F} (hp : p = quadPoly s t)
    (x : AdjoinRoot p) : F := (modByMonicHom (hp ▸ quadPoly_monic s t) x).coeff 1

theorem adjoinQuad_decomp {p : Polynomial F} {s t : F} (hp : p = quadPoly s t) (x : AdjoinRoot p) :
    x = of p (adjoinQuadCoeff0 hp x) + of p (adjoinQuadCoeff1 hp x) * root p := by
  obtain ⟨q, rfl⟩ := mk_surjective x
  have hmon : p.Monic := hp ▸ quadPoly_monic s t
  have hdeg2 : p.degree = 2 := hp ▸ quadPoly_degree s t
  have hdeg : (q %ₘ p).degree < (2 : WithBot ℕ) := hdeg2 ▸ degree_modByMonic_lt q hmon
  have hpoly : modByMonicHom hmon (mk p q) =
      C (adjoinQuadCoeff0 hp (mk p q)) + C (adjoinQuadCoeff1 hp (mk p q)) * X := by
    ext n; cases n with
    | zero => simp [adjoinQuadCoeff0]
    | succ n => cases n with
      | zero => simp [adjoinQuadCoeff1]
      | succ n =>
        simp only [modByMonicHom_mk, coeff_add, coeff_C, Nat.succ_ne_zero, ↓reduceIte, zero_add]
        have hlt : (q %ₘ p).degree < ((n + 2 : ℕ) : WithBot ℕ) :=
          lt_of_lt_of_le hdeg (WithBot.coe_le_coe.mpr (Nat.le_add_left 2 n))
        rw [coeff_eq_zero_of_degree_lt hlt, coeff_mul_X, coeff_C_succ]
  have hmk := mk_leftInverse hmon (mk p q); rw [hpoly] at hmk
  simpa only [of, RingHom.comp_apply, map_add, map_mul, mk_X] using hmk.symm

private theorem adjoinQuad_modByMonic_of_add_mul {p : Polynomial F} {s t : F}
    (hp : p = quadPoly s t) (a b : F) :
    modByMonicHom (hp ▸ quadPoly_monic s t) (of p a + of p b * root p) = C a + C b * X := by
  have hdeg2 : p.degree = 2 := hp ▸ quadPoly_degree s t
  change (C a + C b * X) %ₘ p = C a + C b * X
  refine (modByMonic_eq_self_iff (hp ▸ quadPoly_monic s t)).mpr (hdeg2.symm ▸ ?_)
  calc (C a + C b * X).degree ≤ max (C a).degree (C b * X).degree := degree_add_le _ _
    _ ≤ max 0 ((C b).degree + X.degree) := max_le_max degree_C_le (degree_mul_le _ _)
    _ ≤ max 0 (0 + (1 : WithBot ℕ)) := by
        rw [degree_X]; exact max_le_max le_rfl (add_le_add_left degree_C_le (1 : WithBot ℕ))
    _ < (2 : WithBot ℕ) := by decide

theorem adjoinQuadCoeff0_of_add_mul {p : Polynomial F} {s t : F} (hp : p = quadPoly s t) (a b : F) :
    adjoinQuadCoeff0 hp (of p a + of p b * root p) = a := by
  unfold adjoinQuadCoeff0; rw [adjoinQuad_modByMonic_of_add_mul hp]; simp

theorem adjoinQuadCoeff1_of_add_mul {p : Polynomial F} {s t : F} (hp : p = quadPoly s t) (a b : F) :
    adjoinQuadCoeff1 hp (of p a + of p b * root p) = b := by
  unfold adjoinQuadCoeff1; rw [adjoinQuad_modByMonic_of_add_mul hp]; simp

theorem adjoinQuadCoeff0_one {p : Polynomial F} {s t : F} (hp : p = quadPoly s t) :
    adjoinQuadCoeff0 hp 1 = 1 := by simpa using adjoinQuadCoeff0_of_add_mul hp 1 0

theorem adjoinQuadCoeff1_one {p : Polynomial F} {s t : F} (hp : p = quadPoly s t) :
    adjoinQuadCoeff1 hp 1 = 0 := by simpa using adjoinQuadCoeff1_of_add_mul hp 1 0

theorem adjoinQuad_root_sq {p : Polynomial F} {s t : F} (hp : p = quadPoly s t) :
    (root p) ^ 2 = of p s * root p + of p t := by
  have h : eval₂ (of p) (root p) (quadPoly s t) = 0 := by rw [← hp]; exact eval₂_root p
  simp only [quadPoly, eval₂_sub, eval₂_pow, eval₂_mul, eval₂_X, eval₂_C] at h
  exact sub_eq_zero.mp (by rw [← sub_sub]; exact h)

theorem adjoinQuad_mul_coeffs {p : Polynomial F} {s t : F} (hp : p = quadPoly s t)
    (x y : AdjoinRoot p) :
    adjoinQuadCoeff0 hp (x * y) =
      adjoinQuadCoeff0 hp x * adjoinQuadCoeff0 hp y +
        t * adjoinQuadCoeff1 hp x * adjoinQuadCoeff1 hp y ∧
    adjoinQuadCoeff1 hp (x * y) =
      adjoinQuadCoeff0 hp x * adjoinQuadCoeff1 hp y +
        adjoinQuadCoeff1 hp x * adjoinQuadCoeff0 hp y +
        s * adjoinQuadCoeff1 hp x * adjoinQuadCoeff1 hp y := by
  let a0 := adjoinQuadCoeff0 hp x; let a1 := adjoinQuadCoeff1 hp x
  let b0 := adjoinQuadCoeff0 hp y; let b1 := adjoinQuadCoeff1 hp y
  have hxy : x * y =
      of p (a0 * b0 + t * a1 * b1) + of p (a0 * b1 + a1 * b0 + s * a1 * b1) * root p := by
    conv_lhs => rw [adjoinQuad_decomp hp x, adjoinQuad_decomp hp y]
    simp only [map_add, map_mul]
    calc (of p a0 + of p a1 * root p) * (of p b0 + of p b1 * root p)
        = of p a0 * of p b0 + of p a1 * of p b1 * (root p) ^ 2 +
          (of p a0 * of p b1 + of p a1 * of p b0) * root p := by ring
      _ = _ := by rw [adjoinQuad_root_sq hp]; ring
  rw [hxy]; exact ⟨adjoinQuadCoeff0_of_add_mul hp _ _, adjoinQuadCoeff1_of_add_mul hp _ _⟩

theorem adjoinQuad_unit_ne_zero {p : Polynomial F} {s t : F} (hp : p = quadPoly s t)
    (u : (AdjoinRoot p)ˣ) : u.1 ≠ 0 := by
  intro h0; have h1 := congrArg (adjoinQuadCoeff0 hp) u.mul_inv
  rw [h0, zero_mul, adjoinQuadCoeff0_one] at h1
  have hz : adjoinQuadCoeff0 hp 0 = 0 := by simp [adjoinQuadCoeff0]
  rw [hz] at h1; exact one_ne_zero h1.symm

theorem adjoinQuad_of_add_mul_ne_zero {p : Polynomial F} {s t : F} (hp : p = quadPoly s t)
    {a b : F} (hab : a ≠ 0 ∨ b ≠ 0) : of p a + of p b * root p ≠ 0 := by
  intro h0
  have ha0 := congrArg (adjoinQuadCoeff0 hp) h0; have hb0 := congrArg (adjoinQuadCoeff1 hp) h0
  rw [adjoinQuadCoeff0_of_add_mul] at ha0; rw [adjoinQuadCoeff1_of_add_mul] at hb0
  have hz0 : adjoinQuadCoeff0 hp 0 = 0 := by simp [adjoinQuadCoeff0]
  have hz1 : adjoinQuadCoeff1 hp 0 = 0 := by simp [adjoinQuadCoeff1]
  rw [hz0] at ha0; rw [hz1] at hb0; rcases hab with ha | hb <;> [exact ha ha0; exact hb hb0]

theorem adjoinQuad_unit_norm_ne_zero {p : Polynomial F} {s t : F} (hp : p = quadPoly s t)
    (u : (AdjoinRoot p)ˣ) :
    adjoinQuadCoeff0 hp u.1 ^ 2 + s * adjoinQuadCoeff0 hp u.1 * adjoinQuadCoeff1 hp u.1 -
      t * adjoinQuadCoeff1 hp u.1 ^ 2 ≠ 0 := by
  intro h0; set a0 := adjoinQuadCoeff0 hp u.1; set a1 := adjoinQuadCoeff1 hp u.1
  have hprod : u.1 * (of p (a0 + s * a1) - of p a1 * root p) =
      of p (a0 ^ 2 + s * a0 * a1 - t * a1 ^ 2) := by
    conv_lhs => rw [adjoinQuad_decomp hp u.1]; simp only [map_add, map_sub, map_mul]
    calc (of p a0 + of p a1 * root p) * (of p a0 + of p s * of p a1 - of p a1 * root p)
        = of p a0 ^ 2 + of p s * of p a0 * of p a1 - of p a1 ^ 2 * (root p) ^ 2 +
          of p s * of p a1 ^ 2 * root p := by ring
      _ = _ := by rw [adjoinQuad_root_sq hp]; simp only [map_add, map_sub, map_mul, map_pow]; ring
  rw [h0, map_zero] at hprod
  have hconj0 : of p (a0 + s * a1) + of p (-a1) * root p = 0 := by
    have h1 := congrArg (u⁻¹.1 * ·) hprod
    simp only [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul, mul_zero] at h1
    rw [map_neg, neg_mul, ← sub_eq_add_neg]; exact h1
  have hz0 : adjoinQuadCoeff0 hp 0 = 0 := by simp [adjoinQuadCoeff0]
  have hz1 : adjoinQuadCoeff1 hp 0 = 0 := by simp [adjoinQuadCoeff1]
  have ha1 : a1 = 0 := neg_eq_zero.mp (by
    have h := congrArg (adjoinQuadCoeff1 hp) hconj0; rwa [adjoinQuadCoeff1_of_add_mul, hz1] at h)
  have ha0 : a0 = 0 := by
    have h := congrArg (adjoinQuadCoeff0 hp) hconj0
    rwa [adjoinQuadCoeff0_of_add_mul, ha1, mul_zero, add_zero, hz0] at h
  apply adjoinQuad_unit_ne_zero hp u; rw [adjoinQuad_decomp hp u.1]; simp [a0, a1, ha0, ha1]
end QuadExt

/-! ### `L₅(β)`: `[a₁, a₁] = a₃`, `[a₂, a₂] = β a₃` (`X² + β` irreducible over `F`) -/

section CaseL5
variable {F : Type u} [Field F]

private theorem mat3_mul_apply (A B : Matrix (Fin 3) (Fin 3) F) (i j : Fin 3) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j := by
  simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- Parametric matrix in `Ξ(Aut(L₅(β)))`. -/
def matL5 (β a b ε c d : F) : Matrix (Fin 3) (Fin 3) F :=
  ![![a, -ε * β * b, 0], ![b, ε * a, 0], ![c, d, a ^ 2 + β * b ^ 2]]

private theorem hcL5 (β : F) : IsNilpDimOneStructConst (cL5 β) :=
  isNilpDimOne_mk fun i j k _ ↦ by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [cL5_apply]

theorem polyL5_eq_quadPoly (β : F) :
    (Polynomial.X ^ 2 + Polynomial.C β : Polynomial F) = quadPoly 0 (-β) := by simp [quadPoly]

private theorem quadFormL5_ne_zero {β : F}
    (hβ : Irreducible (Polynomial.X ^ 2 + Polynomial.C β)) {a b : F}
    (hab : a ≠ 0 ∨ b ≠ 0) : a ^ 2 + β * b ^ 2 ≠ 0 := by
  intro h0
  rcases quadPoly_homog_eq_zero (polyL5_eq_quadPoly β) hβ
    (by linear_combination h0 : a ^ 2 - 0 * a * b - (-β) * b ^ 2 = 0) with ⟨ha, hb⟩
  rcases hab with ha' | hb' <;> [exact ha' ha; exact hb' hb]

private theorem matL5_aut {β : F}
    (hβ : Irreducible (Polynomial.X ^ 2 + Polynomial.C β)) {a b ε : F}
    (hab : a ≠ 0 ∨ b ≠ 0) (hε : ε ^ 2 = 1) (c d : F) : IsAutMat (cL5 β) (matL5 β a b ε c d) := by
  have hε0 : ε ≠ 0 := fun h0 ↦ by rw [h0] at hε; norm_num at hε
  refine ⟨?_, mat3_bracket_col (hcL5 β) _ (by simp [matL5]) (by simp [matL5])
    (by simp [matL5, cL5_apply]; ring)
    (by simp [matL5, cL5_apply]; ring)
    (by simp [matL5, cL5_apply]; ring)
    (by simp [matL5, cL5_apply]; linear_combination (β ^ 2 * b ^ 2 + β * a ^ 2) * hε)⟩
  rw [Matrix.det_fin_three]
  convert mul_ne_zero hε0 (pow_ne_zero 2 (quadFormL5_ne_zero hβ hab)) using 1; simp [matL5]; ring

/-- Exact matrix description of `Ξ(Aut(L₅(β)))` when `X² + β` is irreducible over `F`. -/
theorem xi_L5_mem_iff {β : F} (hβ : Irreducible (Polynomial.X ^ 2 + Polynomial.C β))
    (M : Matrix (Fin 3) (Fin 3) F) :
    (∃ f : LeibnizEquiv F (L5 F β) (L5 F β),
      (Leibniz3.xi (cL5 β) (hjacL5 β) f : Matrix (Fin 3) (Fin 3) F) = M) ↔
      ∃ (a b ε c d : F), (a ≠ 0 ∨ b ≠ 0) ∧ ε ^ 2 = 1 ∧ M = matL5 β a b ε c d := by
  have hβ_ne : β ≠ 0 := fun h0 ↦ by
    have h := quadFormL5_ne_zero hβ (Or.inr (one_ne_zero : (1 : F) ≠ 0) : (0 : F) ≠ 0 ∨ (1 : F) ≠ 0)
    rw [h0] at h; exact h (by ring)
  rw [Leibniz3.xi_mem_iff]; constructor
  · rintro ⟨hdet, hlie⟩
    have h22 := bracket_col_entry hlie 2 2 2; have h00_2 := bracket_col_entry hlie 0 0 2
    have h11_2 := bracket_col_entry hlie 1 1 2; have h01_2 := bracket_col_entry hlie 0 1 2
    simp only [Fin.sum_univ_three, Fin.isValue, cL5_apply, Fin.reduceEq, and_self, and_false,
      false_and, ↓reduceIte, mul_zero, add_zero, zero_add, mul_one] at h22 h00_2 h11_2 h01_2
    rcases quadPoly_homog_eq_zero (polyL5_eq_quadPoly β) hβ
      (by linear_combination h22 : M 0 2 ^ 2 - 0 * M 0 2 * M 1 2 - (-β) * M 1 2 ^ 2 = 0)
      with ⟨hm02, hm12⟩
    have hm22_ne : M 2 2 ≠ 0 := right_ne_zero_of_mul (det_mul_entry22_ne_zero hdet hm02 hm12)
    have hm22_eq : M 2 2 = M 0 0 ^ 2 + β * M 1 0 ^ 2 := by linear_combination -h00_2
    have hab : M 0 0 ≠ 0 ∨ M 1 0 ≠ 0 := by
      by_contra h; push Not at h; apply hm22_ne; rw [hm22_eq, h.1, h.2]; ring
    set Δ := M 0 0 ^ 2 + β * M 1 0 ^ 2; have hΔ_def : Δ = M 0 0 ^ 2 + β * M 1 0 ^ 2 := rfl
    have hΔ : Δ ≠ 0 := hm22_eq ▸ hm22_ne; set ε := (M 0 0 * M 1 1 - M 0 1 * M 1 0) / Δ
    have hcross : M 0 0 * M 0 1 + β * M 1 0 * M 1 1 = 0 := by linear_combination h01_2
    have hsq2 : M 0 1 ^ 2 + β * M 1 1 ^ 2 = β * Δ := by linear_combination h11_2 + β * hm22_eq
    have hm01 : M 0 1 = -ε * β * M 1 0 := by
      have h : M 0 1 * Δ = -β * M 1 0 * (M 0 0 * M 1 1 - M 0 1 * M 1 0) := by
        have hd : M 0 1 * Δ + β * M 1 0 * (M 0 0 * M 1 1 - M 0 1 * M 1 0) =
            M 0 0 * (M 0 0 * M 0 1 + β * M 1 0 * M 1 1) := by ring
        linear_combination hd + M 0 0 * hcross
      simp only [ε]; field_simp; linear_combination h
    have hm11 : M 1 1 = ε * M 0 0 := by
      have h : M 1 1 * Δ = M 0 0 * (M 0 0 * M 1 1 - M 0 1 * M 1 0) := by
        have hd : M 1 1 * Δ - M 0 0 * (M 0 0 * M 1 1 - M 0 1 * M 1 0) =
            M 1 0 * (M 0 0 * M 0 1 + β * M 1 0 * M 1 1) := by ring
        linear_combination hd + M 1 0 * hcross
      simp only [ε]; field_simp; linear_combination h
    have hε2 : ε ^ 2 = 1 := sub_eq_zero.mp ((mul_eq_zero.mp (by
      have hd : (ε ^ 2 - 1) * (β * Δ) =
          ((-ε * β * M 1 0) ^ 2 + β * (ε * M 0 0) ^ 2) - β * Δ := by ring
      rw [hd, ← hm01, ← hm11]; linear_combination hsq2)).resolve_right (mul_ne_zero hβ_ne hΔ))
    refine ⟨M 0 0, M 1 0, ε, M 2 0, M 2 1, hab, hε2, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [matL5, hm01, hm02, hm11, hm12, hm22_eq.trans hΔ_def]
  · rintro ⟨a, b, ε, c, d, hab, hε, rfl⟩; exact matL5_aut hβ hab hε c d

variable (F) in
/-- Multiplicative group `{ε : F // ε ^ 2 = 1}` of square roots of unity in `F`. -/
abbrev SignRoot := {ε : F // ε ^ 2 = 1}

instance instGroupSignRoot : Group (SignRoot F) where
  mul x y := ⟨x.1 * y.1, by rw [mul_pow, x.2, y.2, one_mul]⟩
  mul_assoc x y z := Subtype.ext (mul_assoc x.1 y.1 z.1)
  one := ⟨1, one_pow 2⟩
  one_mul x := Subtype.ext (one_mul x.1); mul_one x := Subtype.ext (mul_one x.1)
  inv x := x; inv_mul_cancel x := Subtype.ext (show x.1 * x.1 = 1 by rw [← sq]; exact x.2)

@[simp] theorem signRoot_val_one : ((1 : SignRoot F) : F) = 1 := rfl
@[simp] theorem signRoot_val_mul (x y : SignRoot F) : ((x * y : SignRoot F) : F) = x.1 * y.1 := rfl

private theorem galQuadZero_eval₂_eq_zero {p : Polynomial F} {β : F} (hp : p = quadPoly 0 (-β))
    (ε : SignRoot F) :
    Polynomial.eval₂ (AdjoinRoot.of p) (AdjoinRoot.of p ε.1 * AdjoinRoot.root p) p = 0 := by
  have h : Polynomial.eval₂ (AdjoinRoot.of p) (AdjoinRoot.root p) (quadPoly 0 (-β)) = 0 := by
    rw [← hp]; exact AdjoinRoot.eval₂_root p
  conv_lhs => arg 3; rw [hp]
  simp only [quadPoly, Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    Polynomial.eval₂_C, map_zero, zero_mul, sub_zero] at h ⊢
  rw [mul_pow, ← map_pow, ε.2, map_one, one_mul]; exact h

/-- Galois involution `a + b θ ↦ a + ε b θ` on `AdjoinRoot p` for `p = quadPoly 0 (-β)` and
`ε² = 1`. -/
noncomputable def galQuadZeroEquiv {p : Polynomial F} {β : F} (hp : p = quadPoly 0 (-β))
    (ε : SignRoot F) : AdjoinRoot p ≃+* AdjoinRoot p :=
  let σHom : AdjoinRoot p →+* AdjoinRoot p :=
    AdjoinRoot.lift (AdjoinRoot.of p) (AdjoinRoot.of p ε.1 * AdjoinRoot.root p)
      (galQuadZero_eval₂_eq_zero hp ε)
  have hinv : σHom.comp σHom = RingHom.id (AdjoinRoot p) :=
    AdjoinRoot.ringHom_ext (RingHom.ext fun r ↦ by simp [σHom]) (by
      simp only [RingHom.comp_apply, RingHom.id_apply, σHom, AdjoinRoot.lift_root, map_mul,
        AdjoinRoot.lift_of]; rw [← mul_assoc, ← map_mul, ← sq, ε.2, map_one, one_mul])
  RingEquiv.ofRingHom σHom σHom hinv hinv

@[simp] theorem galQuadZeroEquiv_of {p : Polynomial F} {β : F} (hp : p = quadPoly 0 (-β))
    (ε : SignRoot F) (r : F) :
    galQuadZeroEquiv hp ε (AdjoinRoot.of p r) = AdjoinRoot.of p r := by simp [galQuadZeroEquiv]

@[simp] theorem galQuadZeroEquiv_root {p : Polynomial F} {β : F} (hp : p = quadPoly 0 (-β))
    (ε : SignRoot F) :
    galQuadZeroEquiv hp ε (AdjoinRoot.root p) = AdjoinRoot.of p ε.1 * AdjoinRoot.root p := by
  simp [galQuadZeroEquiv]

/-- Galois conjugation action of `{ε : F // ε ^ 2 = 1}` on `(AdjoinRoot (X² + β))ˣ`. -/
noncomputable def autL5GalAct (β : F) :
    SignRoot F →* MulAut (AdjoinRoot (Polynomial.X ^ 2 + Polynomial.C β))ˣ where
  toFun ε := Units.mapEquiv (galQuadZeroEquiv (polyL5_eq_quadPoly β) ε).toMulEquiv
  map_one' := MulEquiv.ext fun u ↦ Units.ext (by
    simp only [MulAut.one_apply, Units.coe_mapEquiv]
    conv_lhs => rw [adjoinQuad_decomp (polyL5_eq_quadPoly β) u.1]
    conv_rhs => rw [adjoinQuad_decomp (polyL5_eq_quadPoly β) u.1]
    simp)
  map_mul' ε₁ ε₂ := MulEquiv.ext fun u ↦ Units.ext (by
    simp only [MulAut.mul_apply, Units.coe_mapEquiv]
    conv_lhs => rw [adjoinQuad_decomp (polyL5_eq_quadPoly β) u.1]
    conv_rhs => rw [adjoinQuad_decomp (polyL5_eq_quadPoly β) u.1]
    simp; ring)

private theorem adjoinL5_gal_mul_coeffs (β : F)
    (g₁ g₂ : (AdjoinRoot (Polynomial.X ^ 2 + Polynomial.C β))ˣ ⋊[autL5GalAct β] SignRoot F) :
    adjoinQuadCoeff0 (polyL5_eq_quadPoly β) (g₁ * g₂).left.1 =
      adjoinQuadCoeff0 (polyL5_eq_quadPoly β) g₁.left.1 *
          adjoinQuadCoeff0 (polyL5_eq_quadPoly β) g₂.left.1 -
        β * g₁.right.1 * adjoinQuadCoeff1 (polyL5_eq_quadPoly β) g₁.left.1 *
          adjoinQuadCoeff1 (polyL5_eq_quadPoly β) g₂.left.1 ∧
    adjoinQuadCoeff1 (polyL5_eq_quadPoly β) (g₁ * g₂).left.1 =
      g₁.right.1 * adjoinQuadCoeff0 (polyL5_eq_quadPoly β) g₁.left.1 *
          adjoinQuadCoeff1 (polyL5_eq_quadPoly β) g₂.left.1 +
        adjoinQuadCoeff1 (polyL5_eq_quadPoly β) g₁.left.1 *
          adjoinQuadCoeff0 (polyL5_eq_quadPoly β) g₂.left.1 := by
  set hp := polyL5_eq_quadPoly β
  have heq : (autL5GalAct β g₁.right g₂.left).1 =
      AdjoinRoot.of _ (adjoinQuadCoeff0 hp g₂.left.1) +
      AdjoinRoot.of _ (g₁.right.1 * adjoinQuadCoeff1 hp g₂.left.1) * AdjoinRoot.root _ := by
    simp only [autL5GalAct, MonoidHom.coe_mk, OneHom.coe_mk, Units.coe_mapEquiv]
    conv_lhs => rw [adjoinQuad_decomp hp g₂.left.1]
    simp [map_add, map_mul]; ring
  have hm := adjoinQuad_mul_coeffs hp g₁.left.1 (autL5GalAct β g₁.right g₂.left).1
  have hmul_left : (g₁ * g₂).left.1 = g₁.left.1 * (autL5GalAct β g₁.right g₂.left).1 := rfl
  rw [hmul_left, hm.1, hm.2, heq, adjoinQuadCoeff0_of_add_mul, adjoinQuadCoeff1_of_add_mul]
  exact ⟨by ring, by ring⟩

/-- Conjugation action of `(AdjoinRoot (X² + β))ˣ ⋊[autL5GalAct β] SignRoot F` on
`Multiplicative F × Multiplicative F` inside `Aut(L₅(β))`. -/
noncomputable def autL5Act (β : F) :
    ((AdjoinRoot (Polynomial.X ^ 2 + Polynomial.C β))ˣ ⋊[autL5GalAct β] SignRoot F) →*
      MulAut (Multiplicative F × Multiplicative F) where
  toFun g :=
    let hp := polyL5_eq_quadPoly β; let c0 := adjoinQuadCoeff0 hp g.left.1
    let c1 := adjoinQuadCoeff1 hp g.left.1
    addProdMulAut c0 (-g.right.1 * c1) (β * c1) (g.right.1 * c0) (by
      have hε : g.right.1 ≠ 0 := fun h0 ↦ by have h2 := g.right.2; rw [h0] at h2; norm_num at h2
      have hq : c0 ^ 2 + β * c1 ^ 2 ≠ 0 := by
        have h := adjoinQuad_unit_norm_ne_zero hp g.left; convert h using 1; ring
      have hd : c0 * (g.right.1 * c0) - -g.right.1 * c1 * (β * c1) =
          g.right.1 * (c0 ^ 2 + β * c1 ^ 2) := by ring
      rw [hd]; exact mul_ne_zero hε hq)
  map_one' := MulEquiv.ext fun x ↦ by ext <;> simp [adjoinQuadCoeff0_one, adjoinQuadCoeff1_one]
  map_mul' g₁ g₂ := MulEquiv.ext fun x ↦ by
    have hm := adjoinL5_gal_mul_coeffs β g₁ g₂; have hε₁ := g₁.right.2
    ext <;> simp only [MulAut.mul_apply, addProdMulAut_apply_fst, addProdMulAut_apply_snd,
      SemidirectProduct.mul_right, signRoot_val_mul, toAdd_ofAdd, hm.1, hm.2] <;>
      (ring_nf; rw [hε₁]; ring)

/-- Abstract semidirect product decomposition
`Aut(L₅(β)) ≃* (F⁺ × F⁺) ⋊ ((AdjoinRoot (X² + β))ˣ ⋊ SignRoot F)` (`Table 2`). -/
noncomputable def autL5_mulEquiv {β : F}
    (hβ : Irreducible (Polynomial.X ^ 2 + Polynomial.C β)) :
    ((Multiplicative F × Multiplicative F) ⋊[autL5Act β]
      ((AdjoinRoot (Polynomial.X ^ 2 + Polynomial.C β))ˣ ⋊[autL5GalAct β] SignRoot F)) ≃*
      LeibnizEquiv F (L5 F β) (L5 F β) := by
  let : Fact (Irreducible (Polynomial.X ^ 2 + Polynomial.C β)) := ⟨hβ⟩
  set hp := polyL5_eq_quadPoly β; let c0 := adjoinQuadCoeff0 hp; let c1 := adjoinQuadCoeff1 hp
  let φD : ((AdjoinRoot (Polynomial.X ^ 2 + Polynomial.C β))ˣ ⋊[autL5GalAct β] SignRoot F) →
      Matrix (Fin 3) (Fin 3) F := fun g ↦ matL5 β (c0 g.left.1) (c1 g.left.1) g.right.1 0 0
  have hφ_mul : ∀ g₁ g₂, φD (g₁ * g₂) = φD g₁ * φD g₂ := by
    intro g₁ g₂; have hm := adjoinL5_gal_mul_coeffs β g₁ g₂; have hε₁ := g₁.right.2
    dsimp only [φD, c0, c1]; rw [hm.1, hm.2]; ext i j; rw [mat3_mul_apply]; fin_cases i <;>
      fin_cases j <;> simp [matL5, SemidirectProduct.mul_right] <;> ring_nf <;> simp [hε₁]
  refine autSemidirectOfComplement (cL5 β) (hjacL5 β) (hcL5 β) φD hφ_mul
    (fun g₁ g₂ h ↦ by
      have ha : adjoinQuadCoeff0 hp g₁.left.1 = adjoinQuadCoeff0 hp g₂.left.1 := by
        simpa [φD, c0, matL5] using congrFun₂ h 0 0
      have hb : adjoinQuadCoeff1 hp g₁.left.1 = adjoinQuadCoeff1 hp g₂.left.1 := by
        simpa [φD, c1, matL5] using congrFun₂ h 1 0
      have hl : g₁.left = g₂.left := Units.ext (by
        rw [adjoinQuad_decomp hp g₁.left.1, adjoinQuad_decomp hp g₂.left.1, ha, hb])
      have hab₂ : adjoinQuadCoeff0 hp g₂.left.1 ≠ 0 ∨ adjoinQuadCoeff1 hp g₂.left.1 ≠ 0 := by
        by_contra h0; push Not at h0
        apply adjoinQuad_unit_ne_zero hp g₂.left
        rw [adjoinQuad_decomp hp g₂.left.1, h0.1, h0.2]; simp
      have hq : adjoinQuadCoeff0 hp g₂.left.1 ^ 2 + β * adjoinQuadCoeff1 hp g₂.left.1 ^ 2 ≠ 0 :=
        quadFormL5_ne_zero hβ hab₂
      have hdet_eq : ∀ g, (φD g).det =
          g.right.1 * (adjoinQuadCoeff0 hp g.left.1 ^ 2 +
            β * adjoinQuadCoeff1 hp g.left.1 ^ 2) ^ 2 := fun g ↦ by
        dsimp only [φD, c0, c1]; rw [Matrix.det_fin_three]; simp [matL5]; ring
      have hdet1 : (φD g₁).det = (φD g₂).det := congrArg Matrix.det h
      rw [hdet_eq, hdet_eq, ha, hb] at hdet1
      have hdiff :
          (g₁.right.1 - g₂.right.1) *
            (adjoinQuadCoeff0 hp g₂.left.1 ^ 2 +
              β * adjoinQuadCoeff1 hp g₂.left.1 ^ 2) ^ 2 = 0 := by
        linear_combination hdet1
      exact SemidirectProduct.ext hl (Subtype.ext (sub_eq_zero.mp
        ((mul_eq_zero.mp hdiff).resolve_right (pow_ne_zero 2 hq)))))
    (fun g ↦ by
      have hab : c0 g.left.1 ≠ 0 ∨ c1 g.left.1 ≠ 0 := by
        by_contra h; push Not at h; apply adjoinQuad_unit_ne_zero hp g.left
        dsimp only [c0, c1] at h
        rw [adjoinQuad_decomp hp g.left.1, h.1, h.2]; simp
      exact matL5_aut hβ hab g.right.2 0 0)
    (fun {r u g} hM ↦ by
      have ha : adjoinQuadCoeff0 hp g.left.1 = 1 := by
        simpa [unitriangularMat_def, φD, c0, matL5] using (congrFun₂ hM 0 0).symm
      have hb : adjoinQuadCoeff1 hp g.left.1 = 0 := by
        simpa [unitriangularMat_def, φD, c1, matL5] using (congrFun₂ hM 1 0).symm
      have hε1 : g.right.1 * adjoinQuadCoeff0 hp g.left.1 = 1 := by
        simpa [unitriangularMat_def, φD, c0, matL5] using (congrFun₂ hM 1 1).symm
      rw [ha, mul_one] at hε1
      exact SemidirectProduct.ext (Units.ext (by
        rw [adjoinQuad_decomp hp g.left.1, ha, hb]; simp)) (Subtype.ext hε1))
    (fun M hM ↦ by
      rcases (xi_L5_mem_iff hβ M).mp ((Leibniz3.xi_mem_iff (cL5 β) (hjacL5 β) M).mpr hM) with
        ⟨a, b, ε, c, d, hab, hε, rfl⟩
      have hε0 : ε ≠ 0 := fun h0 ↦ by rw [h0] at hε; norm_num at hε
      have hdet2 : a * (ε * a) - (-ε * β * b) * b = ε * (a ^ 2 + β * b ^ 2) := by ring
      have hd0 : ε * (a ^ 2 + β * b ^ 2) ≠ 0 := mul_ne_zero hε0 (quadFormL5_ne_zero hβ hab)
      rcases solve2x2_right (c₀ := c) (c₁ := d) hdet2 hd0 with ⟨h20, h21⟩
      let r0 := (c * (ε * a) - d * b) / (ε * (a ^ 2 + β * b ^ 2))
      let u0 := (a * d - -ε * β * b * c) / (ε * (a ^ 2 + β * b ^ 2))
      let g0 : (AdjoinRoot (Polynomial.X ^ 2 + Polynomial.C β))ˣ ⋊[autL5GalAct β] SignRoot F :=
        ⟨Units.mk0 _ (adjoinQuad_of_add_mul_ne_zero hp hab), ⟨ε, hε⟩⟩
      have hg0 : c0 g0.left.1 = a := adjoinQuadCoeff0_of_add_mul hp a b
      have hg1 : c1 g0.left.1 = b := adjoinQuadCoeff1_of_add_mul hp a b
      have hg_eps : g0.right.1 = ε := rfl
      refine ⟨r0, u0, g0, ?_⟩
      ext i j; rw [mat3_mul_apply]; fin_cases i <;> fin_cases j <;>
        simp [φD, unitriangularMat_def, matL5, hg0, hg1, hg_eps]
      · linear_combination h20
      · linear_combination h21)
    (autL5Act β)
    (fun g r u ↦ by
      have hε2 : g.right.1 ^ 2 = 1 := g.right.2
      ext i j; rw [mat3_mul_apply, mat3_mul_apply]; fin_cases i <;> fin_cases j <;>
        simp [φD, c0, c1, matL5, unitriangularMat_def, autL5Act]
      · ring
      · linear_combination
          -(adjoinQuadCoeff0 hp g.left.1 ^ 2 * u + β * adjoinQuadCoeff1 hp g.left.1 ^ 2 * u) * hε2)

/-- Equivalence between irreducibility of `X² + β` and absence of roots in `F`. -/
theorem irreducible_X_sq_add_C_iff_no_root {β : F} :
    Irreducible (Polynomial.X ^ 2 + Polynomial.C β) ↔ ∀ x : F, x ^ 2 + β ≠ 0 := by
  rw [polyL5_eq_quadPoly β, irreducible_quadPoly_iff_no_root]
  exact forall_congr' fun x ↦ by simp [sub_neg_eq_add]

/-- Exact matrix description of `Ξ(Aut(L₅(β)))` when `X² + β` has no root in `F`. -/
theorem xi_L5_mem_iff_of_no_root {β : F} (hβ : ∀ x : F, x ^ 2 + β ≠ 0)
    (M : Matrix (Fin 3) (Fin 3) F) :
    (∃ f : LeibnizEquiv F (L5 F β) (L5 F β),
      (Leibniz3.xi (cL5 β) (hjacL5 β) f : Matrix (Fin 3) (Fin 3) F) = M) ↔
      ∃ (a b ε c d : F), (a ≠ 0 ∨ b ≠ 0) ∧ ε ^ 2 = 1 ∧ M = matL5 β a b ε c d :=
  xi_L5_mem_iff (irreducible_X_sq_add_C_iff_no_root.mpr hβ) M

/-- Semidirect product decomposition `Aut(L₅(β)) ≃* (F⁺ × F⁺) ⋊ (Kˣ ⋊ SignRoot F)` when `X² + β`
has no root in `F`. -/
noncomputable def autL5_mulEquiv_of_no_root {β : F} (hβ : ∀ x : F, x ^ 2 + β ≠ 0) :
    ((Multiplicative F × Multiplicative F) ⋊[autL5Act β]
      ((AdjoinRoot (Polynomial.X ^ 2 + Polynomial.C β))ˣ ⋊[autL5GalAct β] SignRoot F)) ≃*
      LeibnizEquiv F (L5 F β) (L5 F β) :=
  autL5_mulEquiv (irreducible_X_sq_add_C_iff_no_root.mpr hβ)
end CaseL5

/-! ### `L₆(δ)`: `[a₁, a₁] = [a₁, a₂] = a₃`, `[a₂, a₂] = δ a₃` (`X² + X + δ` irreducible) -/

section CaseL6
variable {F : Type u} [Field F]

private theorem mat3_mul_apply6 (A B : Matrix (Fin 3) (Fin 3) F) (i j : Fin 3) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j := by
  simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- Parametric matrix in `Ξ(Aut(L₆(δ)))`. -/
def matL6 (δ α₁ α₂ α₃ β₃ : F) : Matrix (Fin 3) (Fin 3) F :=
  ![![α₁, -δ * α₂, 0], ![α₂, α₁ + α₂, 0], ![α₃, β₃, α₁ ^ 2 + α₁ * α₂ + δ * α₂ ^ 2]]

private theorem hcL6 (δ : F) : IsNilpDimOneStructConst (cL6 δ) :=
  isNilpDimOne_mk fun i j k _ ↦ by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [cL6_apply]

theorem polyL6_plus_eq_quadPoly (δ : F) :
    (Polynomial.X ^ 2 + Polynomial.X + Polynomial.C δ : Polynomial F) = quadPoly (-1) (-δ) := by
  simp [quadPoly]

theorem polyL6_sub_eq_quadPoly (δ : F) :
    (Polynomial.X ^ 2 - Polynomial.X + Polynomial.C δ : Polynomial F) = quadPoly 1 (-δ) := by
  simp [quadPoly]

private theorem quadFormL6_ne_zero {δ : F}
    (hδ : Irreducible (Polynomial.X ^ 2 + Polynomial.X + Polynomial.C δ)) {a b : F}
    (hab : a ≠ 0 ∨ b ≠ 0) : a ^ 2 + a * b + δ * b ^ 2 ≠ 0 := by
  intro h0
  rcases quadPoly_homog_eq_zero (polyL6_plus_eq_quadPoly δ) hδ
    (by linear_combination h0 : a ^ 2 - (-1) * a * b - (-δ) * b ^ 2 = 0) with ⟨ha, hb⟩
  rcases hab with ha' | hb' <;> [exact ha' ha; exact hb' hb]

private theorem matL6_aut {δ : F}
    (hδ : Irreducible (Polynomial.X ^ 2 + Polynomial.X + Polynomial.C δ)) {α₁ α₂ : F}
    (hab : α₁ ≠ 0 ∨ α₂ ≠ 0) (α₃ β₃ : F) : IsAutMat (cL6 δ) (matL6 δ α₁ α₂ α₃ β₃) :=
  ⟨by rw [Matrix.det_fin_three]; convert pow_ne_zero 2 (quadFormL6_ne_zero hδ hab) using 1
      simp [matL6]; ring,
   mat3_bracket_col (hcL6 δ) _ (by simp [matL6]) (by simp [matL6])
     (by simp [matL6, cL6_apply]; ring) (by simp [matL6, cL6_apply]; ring)
     (by simp [matL6, cL6_apply]; ring) (by simp [matL6, cL6_apply]; ring)⟩

/-- Exact matrix description of `Ξ(Aut(L₆(δ)))` when `X² + X + δ` is irreducible over `F`. -/
theorem xi_L6_mem_iff {δ : F}
    (hδ : Irreducible (Polynomial.X ^ 2 + Polynomial.X + Polynomial.C δ))
    (M : Matrix (Fin 3) (Fin 3) F) :
    (∃ f : LeibnizEquiv F (L6 F δ) (L6 F δ),
      (Leibniz3.xi (cL6 δ) (hjacL6 δ) f : Matrix (Fin 3) (Fin 3) F) = M) ↔
      ∃ (α₁ α₂ α₃ β₃ : F), (α₁ ≠ 0 ∨ α₂ ≠ 0) ∧ M = matL6 δ α₁ α₂ α₃ β₃ := by
  rw [Leibniz3.xi_mem_iff]; constructor
  · rintro ⟨hdet, hlie⟩
    have h22 := bracket_col_entry hlie 2 2 2; have h00_2 := bracket_col_entry hlie 0 0 2
    have h10_2 := bracket_col_entry hlie 1 0 2; have h01_2 := bracket_col_entry hlie 0 1 2
    simp only [Fin.sum_univ_three, Fin.isValue, cL6_apply, Fin.reduceEq, and_self, and_false,
      false_and, or_true, or_false, ↓reduceIte, mul_zero, add_zero, zero_add, mul_one]
      at h22 h00_2 h10_2 h01_2
    rcases quadPoly_homog_eq_zero (polyL6_plus_eq_quadPoly δ) hδ
      (by linear_combination h22 : M 0 2 ^ 2 - (-1) * M 0 2 * M 1 2 - (-δ) * M 1 2 ^ 2 = 0)
      with ⟨hm02, hm12⟩
    have hm22_ne : M 2 2 ≠ 0 := right_ne_zero_of_mul (det_mul_entry22_ne_zero hdet hm02 hm12)
    have hm22 : M 2 2 = M 0 0 ^ 2 + M 0 0 * M 1 0 + δ * M 1 0 ^ 2 := by linear_combination -h00_2
    have hab : M 0 0 ≠ 0 ∨ M 1 0 ≠ 0 := by
      by_contra h; push Not at h; apply hm22_ne; rw [hm22, h.1, h.2]; ring
    have hm01 : M 0 1 = -δ * M 1 0 := by
      rw [neg_mul]; exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp (by
        have hd : M 2 2 * (M 0 1 + δ * M 1 0) =
            (M 0 0 + δ * M 1 0) * (M 0 1 * M 0 0 + M 0 1 * M 1 0 + M 1 1 * M 1 0 * δ) -
            δ * M 1 0 * (M 0 0 * M 0 1 + M 0 0 * M 1 1 + M 1 0 * M 1 1 * δ - M 2 2) +
            (M 2 2 - (M 0 0 ^ 2 + M 0 0 * M 1 0 + δ * M 1 0 ^ 2)) * M 0 1 := by ring
        linear_combination hd + (M 0 0 + δ * M 1 0) * h10_2 - δ * M 1 0 * h01_2 +
          M 0 1 * hm22 : M 2 2 * (M 0 1 + δ * M 1 0) = 0)).resolve_left hm22_ne)
    have hm11 : M 1 1 = M 0 0 + M 1 0 := sub_eq_zero.mp ((mul_eq_zero.mp (by
      have hd : M 2 2 * (M 1 1 - (M 0 0 + M 1 0)) =
          -M 0 0 * (M 0 1 * M 0 0 + M 0 1 * M 1 0 + M 1 1 * M 1 0 * δ) +
          (M 0 0 + M 1 0) * (M 0 0 * M 0 1 + M 0 0 * M 1 1 + M 1 0 * M 1 1 * δ - M 2 2) +
          (M 2 2 - (M 0 0 ^ 2 + M 0 0 * M 1 0 + δ * M 1 0 ^ 2)) * M 1 1 := by ring
      linear_combination hd - M 0 0 * h10_2 + (M 0 0 + M 1 0) * h01_2 + M 1 1 * hm22 :
        M 2 2 * (M 1 1 - (M 0 0 + M 1 0)) = 0)).resolve_left hm22_ne)
    refine ⟨M 0 0, M 1 0, M 2 0, M 2 1, hab, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [matL6, hm01, hm02, hm11, hm12, hm22]
  · rintro ⟨α₁, α₂, α₃, β₃, hab, rfl⟩; exact matL6_aut hδ hab α₃ β₃

/-- Irreducibility of `X² - X + δ` follows from irreducibility of `X² + X + δ` under `X ↦ -X`. -/
theorem irreducible_X_sq_sub_X_add_C {δ : F}
    (hδ : Irreducible (Polynomial.X ^ 2 + Polynomial.X + Polynomial.C δ)) :
    Irreducible (Polynomial.X ^ 2 - Polynomial.X + Polynomial.C δ) := by
  let negX : Polynomial F →+* Polynomial F := Polynomial.eval₂RingHom Polynomial.C (-Polynomial.X)
  have hinv : negX.comp negX = RingHom.id (Polynomial F) :=
    Polynomial.ringHom_ext' (RingHom.ext fun c ↦ by simp [negX]) (by simp [negX])
  let e : Polynomial F ≃+* Polynomial F := RingEquiv.ofRingHom negX negX hinv hinv
  have heq : e (Polynomial.X ^ 2 + Polynomial.X + Polynomial.C δ) =
      Polynomial.X ^ 2 - Polynomial.X + Polynomial.C δ := by
    simp only [e, negX, RingEquiv.ofRingHom_apply, map_add, map_pow, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_X, Polynomial.eval₂_C]; ring
  rw [← heq]; exact (MulEquiv.irreducible_iff e.toMulEquiv).mpr hδ

/-- Conjugation action of `(AdjoinRoot (X² - X + δ))ˣ` on
`Multiplicative F × Multiplicative F` inside `Aut(L₆(δ))`. -/
noncomputable def autL6Act (δ : F) :
    (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.X + Polynomial.C δ))ˣ →*
      MulAut (Multiplicative F × Multiplicative F) where
  toFun u :=
    let hp := polyL6_sub_eq_quadPoly δ; let c0 := adjoinQuadCoeff0 hp u.1
    let c1 := adjoinQuadCoeff1 hp u.1
    addProdMulAut (c0 + c1) (-c1) (δ * c1) c0 (by
      have hq := adjoinQuad_unit_norm_ne_zero hp u; convert hq using 1; ring)
  map_one' := MulEquiv.ext fun x ↦ by ext <;> simp [adjoinQuadCoeff0_one, adjoinQuadCoeff1_one]
  map_mul' u₁ u₂ := MulEquiv.ext fun x ↦ by
    have hm := adjoinQuad_mul_coeffs (polyL6_sub_eq_quadPoly δ) u₁.1 u₂.1
    ext <;> simp only [MulAut.mul_apply, addProdMulAut_apply_fst, addProdMulAut_apply_snd,
      Units.val_mul, toAdd_ofAdd, hm.1, hm.2] <;> ring

/-- Abstract semidirect product decomposition `Aut(L₆(δ)) ≃* (F⁺ × F⁺) ⋊ Eˣ` where
`E = AdjoinRoot (X² - X + δ)` (`Theorem 3.3`). -/
noncomputable def autL6_mulEquiv {δ : F}
    (hδ : Irreducible (Polynomial.X ^ 2 + Polynomial.X + Polynomial.C δ)) :
    ((Multiplicative F × Multiplicative F) ⋊[autL6Act δ]
      (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.X + Polynomial.C δ))ˣ) ≃*
      LeibnizEquiv F (L6 F δ) (L6 F δ) := by
  let : Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.X + Polynomial.C δ)) :=
    ⟨irreducible_X_sq_sub_X_add_C hδ⟩
  let hp := polyL6_sub_eq_quadPoly δ; let c0 := adjoinQuadCoeff0 hp; let c1 := adjoinQuadCoeff1 hp
  let φD : (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.X + Polynomial.C δ))ˣ →
      Matrix (Fin 3) (Fin 3) F := fun u ↦ matL6 δ (c0 u.1) (c1 u.1) 0 0
  have hφ_mul : ∀ u₁ u₂, φD (u₁ * u₂) = φD u₁ * φD u₂ := by
    intro u₁ u₂; have hm := adjoinQuad_mul_coeffs hp u₁.1 u₂.1
    ext i j; rw [mat3_mul_apply6]; fin_cases i <;> fin_cases j <;>
      simp [φD, c0, c1, matL6, Units.val_mul, hm.1, hm.2] <;> ring
  refine autSemidirectOfComplement (cL6 δ) (hjacL6 δ) (hcL6 δ) φD hφ_mul
    (fun u₁ u₂ h ↦ Units.ext (by
      have ha : adjoinQuadCoeff0 hp u₁.1 = adjoinQuadCoeff0 hp u₂.1 := by
        simpa [φD, c0, matL6] using congrFun₂ h 0 0
      have hb : adjoinQuadCoeff1 hp u₁.1 = adjoinQuadCoeff1 hp u₂.1 := by
        simpa [φD, c1, matL6] using congrFun₂ h 1 0
      rw [adjoinQuad_decomp hp u₁.1, adjoinQuad_decomp hp u₂.1, ha, hb]))
    (fun u ↦ by
      have hpq : c0 u.1 ≠ 0 ∨ c1 u.1 ≠ 0 := by
        by_contra h; push Not at h; apply adjoinQuad_unit_ne_zero hp u
        dsimp only [c0, c1] at h
        rw [adjoinQuad_decomp hp u.1, h.1, h.2]; simp
      exact matL6_aut hδ hpq 0 0)
    (fun {r u g} hM ↦ Units.ext (by
      have ha : adjoinQuadCoeff0 hp g.1 = 1 := by
        simpa [unitriangularMat_def, φD, c0, matL6] using (congrFun₂ hM 0 0).symm
      have hb : adjoinQuadCoeff1 hp g.1 = 0 := by
        simpa [unitriangularMat_def, φD, c1, matL6] using (congrFun₂ hM 1 0).symm
      rw [adjoinQuad_decomp hp g.1, ha, hb]; simp))
    (fun M hM ↦ by
      rcases (xi_L6_mem_iff hδ M).mp ((Leibniz3.xi_mem_iff (cL6 δ) (hjacL6 δ) M).mpr hM) with
        ⟨α₁, α₂, α₃, β₃, hab, rfl⟩
      have hdet2 : α₁ * (α₁ + α₂) - (-δ * α₂) * α₂ = α₁ ^ 2 + α₁ * α₂ + δ * α₂ ^ 2 := by ring
      rcases solve2x2_right (c₀ := α₃) (c₁ := β₃) hdet2 (quadFormL6_ne_zero hδ hab) with ⟨h20, h21⟩
      let r0 := (α₃ * (α₁ + α₂) - β₃ * α₂) / (α₁ ^ 2 + α₁ * α₂ + δ * α₂ ^ 2)
      let u0 := (α₁ * β₃ - -δ * α₂ * α₃) / (α₁ ^ 2 + α₁ * α₂ + δ * α₂ ^ 2)
      let g0 : (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.X + Polynomial.C δ))ˣ :=
        Units.mk0 _ (adjoinQuad_of_add_mul_ne_zero hp hab)
      have hg0 : c0 g0.1 = α₁ := adjoinQuadCoeff0_of_add_mul hp α₁ α₂
      have hg1 : c1 g0.1 = α₂ := adjoinQuadCoeff1_of_add_mul hp α₁ α₂
      refine ⟨r0, u0, g0, ?_⟩
      ext i j; rw [mat3_mul_apply6]; fin_cases i <;> fin_cases j <;>
        simp [φD, unitriangularMat_def, matL6, hg0, hg1]
      · linear_combination h20
      · linear_combination h21)
    (autL6Act δ)
    (fun u r u₀ ↦ by
      ext i j; rw [mat3_mul_apply6, mat3_mul_apply6]; fin_cases i <;> fin_cases j <;>
        simp [φD, matL6, unitriangularMat_def, autL6Act] <;> ring)

/-- Equivalence between irreducibility of `X² + X + δ` and absence of roots in `F`. -/
theorem irreducible_X_sq_add_X_add_C_iff_no_root {δ : F} :
    Irreducible (Polynomial.X ^ 2 + Polynomial.X + Polynomial.C δ) ↔
      ∀ x : F, x ^ 2 + x + δ ≠ 0 := by
  rw [polyL6_plus_eq_quadPoly δ, irreducible_quadPoly_iff_no_root]
  exact forall_congr' fun x ↦ by
    have heq : x ^ 2 - (-1 : F) * x - -δ = x ^ 2 + x + δ := by ring
    rw [heq]

/-- Exact matrix description of `Ξ(Aut(L₆(δ)))` when `X² + X + δ` has no root in `F`. -/
theorem xi_L6_mem_iff_of_no_root {δ : F} (hδ : ∀ x : F, x ^ 2 + x + δ ≠ 0)
    (M : Matrix (Fin 3) (Fin 3) F) :
    (∃ f : LeibnizEquiv F (L6 F δ) (L6 F δ),
      (Leibniz3.xi (cL6 δ) (hjacL6 δ) f : Matrix (Fin 3) (Fin 3) F) = M) ↔
      ∃ (α₁ α₂ α₃ β₃ : F), (α₁ ≠ 0 ∨ α₂ ≠ 0) ∧ M = matL6 δ α₁ α₂ α₃ β₃ :=
  xi_L6_mem_iff (irreducible_X_sq_add_X_add_C_iff_no_root.mpr hδ) M

/-- Semidirect product decomposition `Aut(L₆(δ)) ≃* (F⁺ × F⁺) ⋊ Eˣ` when `X² + X + δ` has no root
in `F`, where `E = AdjoinRoot (X² - X + δ)`. -/
noncomputable def autL6_mulEquiv_of_no_root {δ : F} (hδ : ∀ x : F, x ^ 2 + x + δ ≠ 0) :
    ((Multiplicative F × Multiplicative F) ⋊[autL6Act δ]
      (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.X + Polynomial.C δ))ˣ) ≃*
      LeibnizEquiv F (L6 F δ) (L6 F δ) :=
  autL6_mulEquiv (irreducible_X_sq_add_X_add_C_iff_no_root.mpr hδ)
end CaseL6

end Papers.arxiv_2609_24320

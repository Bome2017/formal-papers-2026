module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wyatt Benno, Alberto Centelles, Antoine
   Douchet, Khalil Gibran, "Jolt Atlas: Verifiable Inference via Lookup Arguments in Zero
   Knowledge", arXiv:2602.17452, https://arxiv.org/abs/2602.17452. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.PedersenCommitment
public import Mathlib.Data.Matrix.Mul

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Relaxed R1CS, Nova-Style Folding, and Vector Pedersen Commitments

This module formalizes the relaxed R1CS relation, Nova-style cross-term folding, vector Pedersen
homomorphism, and algebraic 3-special soundness from Section 3.1 (`sec:zk`) of
`arXiv:2602.17452` (*Jolt Atlas: Verifiable Inference via Lookup Arguments in Zero Knowledge*).

## Main definitions

* `Papers.arxiv_2602_17452.R1CSSystem`: an `m × n` R1CS constraint system `(A, B, C)`.
* `Papers.arxiv_2602_17452.IsStandardR1CS`: standard R1CS `(A *ᵥ Z) * (B *ᵥ Z) = C *ᵥ Z`.
* `Papers.arxiv_2602_17452.IsRelaxedR1CS`: relaxed R1CS
  `(A *ᵥ Z) * (B *ᵥ Z) = u • (C *ᵥ Z) + E` (Eq. (1), `main.tex:324`).
* `Papers.arxiv_2602_17452.crossTerm`: Nova cross-term vector `T` (Eq. (2), `main.tex:348-352`).
* `Papers.arxiv_2602_17452.forcedError`: error vector forcing satisfaction of a random witness
  (`main.tex:399`).
* `Papers.arxiv_2602_17452.VectorPedersenKey`: vector Pedersen commitment key and commitment
  map `Com(v, r) = ∑ i, v i • G_i + r • H`, bridged to
  `Cslib.Crypto.PrimeOrderGroupFamily.pedersenCommit`.

## Main results

* `isStandardR1CS_iff_isRelaxedR1CS`: standard R1CS is the `u = 1, E = 0` special case.
* `relaxedR1CS_expansion_corrected` and `relaxedR1CS_expansion_literal_counterexample`: exact
  expansion of `(A *ᵥ Z') * (B *ᵥ Z')` with cross-term `T`, together with a counterexample to the
  omitted `r • (u₁ • (C *ᵥ Z₂) + u₂ • (C *ᵥ Z₁))` term in literal Eq. (3) (`main.tex:357-361`).
* `isRelaxedR1CS_fold`: Nova-style folding preserves relaxed R1CS satisfaction (`main.tex:343-387`).
* `isRelaxedR1CS_forcedError`: the forced error vector satisfies relaxed R1CS (`main.tex:399`).
* `relaxedR1CS_three_special_soundness`: 3 pairwise distinct folding challenges extract
  satisfaction of both input instances and the exact cross-term `T`.
* `vectorPedersen_commit_linear_comb` and `vectorPedersen_commit_fold_quad`: Pedersen additive
  and quadratic folding homomorphisms (Eq. (8), `main.tex:384`).
* `nonvacuity_relaxedR1CS_fold`: non-degenerate intended-domain inhabitation witness.
-/

public section

namespace Papers.arxiv_2602_17452

open Matrix

/-! ### R1CS and Relaxed R1CS -/

/-- An `m`-constraint, `n`-variable Rank-1 Constraint System `(A, B, C)` over a ring `R`
(`main.tex:322-327`). -/
@[ext]
structure R1CSSystem (R : Type*) (m n : ℕ) where
  /-- Left linear combination matrix `A`. -/
  A : Matrix (Fin m) (Fin n) R
  /-- Right linear combination matrix `B`. -/
  B : Matrix (Fin m) (Fin n) R
  /-- Output linear combination matrix `C`. -/
  C : Matrix (Fin m) (Fin n) R

/-- Standard (non-relaxed) R1CS satisfaction `(A Z) ∘ (B Z) = C Z` (`main.tex:322`). -/
def IsStandardR1CS {R : Type*} [CommSemiring R] {m n : ℕ}
    (sys : R1CSSystem R m n) (Z : Fin n → R) : Prop :=
  (sys.A *ᵥ Z) * (sys.B *ᵥ Z) = sys.C *ᵥ Z

/-- Relaxed R1CS satisfaction `(A Z) ∘ (B Z) = u · (C Z) + E` (Eq. (1), `main.tex:324-325`). -/
def IsRelaxedR1CS {R : Type*} [CommSemiring R] {m n : ℕ}
    (sys : R1CSSystem R m n) (Z : Fin n → R) (u : R) (E : Fin m → R) : Prop :=
  (sys.A *ᵥ Z) * (sys.B *ᵥ Z) = u • (sys.C *ᵥ Z) + E

/-- Row-wise characterization of standard R1CS satisfaction. -/
theorem isStandardR1CS_iff {R : Type*} [CommSemiring R] {m n : ℕ}
    (sys : R1CSSystem R m n) (Z : Fin n → R) :
    IsStandardR1CS sys Z ↔ ∀ i : Fin m, (sys.A *ᵥ Z) i * (sys.B *ᵥ Z) i = (sys.C *ᵥ Z) i := by
  simp [IsStandardR1CS, funext_iff]

/-- Row-wise characterization of relaxed R1CS satisfaction. -/
theorem isRelaxedR1CS_iff {R : Type*} [CommSemiring R] {m n : ℕ}
    (sys : R1CSSystem R m n) (Z : Fin n → R) (u : R) (E : Fin m → R) :
    IsRelaxedR1CS sys Z u E ↔
      ∀ i : Fin m, (sys.A *ᵥ Z) i * (sys.B *ᵥ Z) i = u * (sys.C *ᵥ Z) i + E i := by
  simp [IsRelaxedR1CS, funext_iff]

/-- Standard R1CS is the special case of relaxed R1CS with `u = 1` and `E = 0`
(`main.tex:327`). -/
theorem isStandardR1CS_iff_isRelaxedR1CS {R : Type*} [CommSemiring R] {m n : ℕ}
    (sys : R1CSSystem R m n) (Z : Fin n → R) :
    IsStandardR1CS sys Z ↔ IsRelaxedR1CS sys Z 1 0 := by
  simp [IsStandardR1CS, IsRelaxedR1CS]

/-- The Nova cross-term vector `T` for folding `(Z₁, u₁)` with `(Z₂, u₂)`
(Eq. (2), `main.tex:348-352`). -/
def crossTerm {R : Type*} [CommRing R] {m n : ℕ}
    (sys : R1CSSystem R m n) (Z₁ Z₂ : Fin n → R) (u₁ u₂ : R) : Fin m → R :=
  fun i ↦
    (sys.A *ᵥ Z₁) i * (sys.B *ᵥ Z₂) i + (sys.A *ᵥ Z₂) i * (sys.B *ᵥ Z₁) i
      - u₁ * (sys.C *ᵥ Z₂) i - u₂ * (sys.C *ᵥ Z₁) i

/-- Coordinate formula for `crossTerm`. -/
theorem crossTerm_apply {R : Type*} [CommRing R] {m n : ℕ}
    (sys : R1CSSystem R m n) (Z₁ Z₂ : Fin n → R) (u₁ u₂ : R) (i : Fin m) :
    crossTerm sys Z₁ Z₂ u₁ u₂ i =
      (sys.A *ᵥ Z₁) i * (sys.B *ᵥ Z₂) i + (sys.A *ᵥ Z₂) i * (sys.B *ᵥ Z₁) i
        - u₁ * (sys.C *ᵥ Z₂) i - u₂ * (sys.C *ᵥ Z₁) i := by
  rfl

/-- The forced error vector `E = (A Z) ∘ (B Z) - u · (C Z)` making any `(Z, u)` satisfy relaxed
R1CS (`main.tex:399`). -/
def forcedError {R : Type*} [CommRing R] {m n : ℕ}
    (sys : R1CSSystem R m n) (Z : Fin n → R) (u : R) : Fin m → R :=
  (sys.A *ᵥ Z) * (sys.B *ᵥ Z) - u • (sys.C *ᵥ Z)

/-- Coordinate formula for `forcedError`. -/
theorem forcedError_apply {R : Type*} [CommRing R] {m n : ℕ}
    (sys : R1CSSystem R m n) (Z : Fin n → R) (u : R) (i : Fin m) :
    forcedError sys Z u i = (sys.A *ᵥ Z) i * (sys.B *ᵥ Z) i - u * (sys.C *ᵥ Z) i := by
  rfl

/-- Any pair `(Z, u)` paired with `forcedError sys Z u` satisfies relaxed R1CS (`main.tex:399`). -/
theorem isRelaxedR1CS_forcedError {R : Type*} [CommRing R] {m n : ℕ}
    (sys : R1CSSystem R m n) (Z : Fin n → R) (u : R) :
    IsRelaxedR1CS sys Z u (forcedError sys Z u) := by
  rw [isRelaxedR1CS_iff]
  intro i
  simp only [forcedError_apply]
  ring

/-- A pair `(Z, u, E)` satisfies relaxed R1CS iff `E = forcedError sys Z u`. -/
theorem isRelaxedR1CS_iff_eq_forcedError {R : Type*} [CommRing R] {m n : ℕ}
    (sys : R1CSSystem R m n) (Z : Fin n → R) (u : R) (E : Fin m → R) :
    IsRelaxedR1CS sys Z u E ↔ E = forcedError sys Z u := by
  rw [isRelaxedR1CS_iff, funext_iff]
  constructor
  · intro h i
    have hi := h i
    rw [forcedError_apply]
    linear_combination -hi
  · intro h i
    rw [h i, forcedError_apply]
    ring

/-! ### Cross-Term Expansion and Folding Completeness -/

/-- Exact expansion of `(A (Z₁ + r • Z₂)) ∘ (B (Z₁ + r • Z₂))` in terms of the Nova cross-term
`T = crossTerm sys Z₁ Z₂ u₁ u₂`.

This repairs the intermediate expansion in Eq. (3) (`main.tex:357-361`), which omits the linear
term `r • (u₁ • (C *ᵥ Z₂) + u₂ • (C *ᵥ Z₁))`. -/
theorem relaxedR1CS_expansion_corrected {R : Type*} [CommRing R] {m n : ℕ}
    (sys : R1CSSystem R m n) (Z₁ Z₂ : Fin n → R) (u₁ u₂ r : R) :
    (sys.A *ᵥ (Z₁ + r • Z₂)) * (sys.B *ᵥ (Z₁ + r • Z₂)) =
      (sys.A *ᵥ Z₁) * (sys.B *ᵥ Z₁)
        + r • (crossTerm sys Z₁ Z₂ u₁ u₂ + u₁ • (sys.C *ᵥ Z₂) + u₂ • (sys.C *ᵥ Z₁))
        + r ^ 2 • ((sys.A *ᵥ Z₂) * (sys.B *ᵥ Z₂)) := by
  funext i
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.mul_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, crossTerm_apply]
  ring

/-- Counterexample to the literal expansion displayed in Eq. (3) (`main.tex:357-361`) of
`arXiv:2602.17452`: on two satisfying standard R1CS instances `(A = B = C = [1], Z₁ = Z₂ = [1],
u₁ = u₂ = 1, E₁ = E₂ = [0])` over `ℚ` with challenge `r = 1`, the literal right-hand side equals
`2` whereas `(A Z') ∘ (B Z')` equals `4`. -/
theorem relaxedR1CS_expansion_literal_counterexample :
    ∃ (sys : R1CSSystem ℚ 1 1) (Z₁ Z₂ : Fin 1 → ℚ) (u₁ u₂ : ℚ) (E₁ E₂ : Fin 1 → ℚ) (r : ℚ),
      IsRelaxedR1CS sys Z₁ u₁ E₁ ∧
      IsRelaxedR1CS sys Z₂ u₂ E₂ ∧
      (sys.A *ᵥ (Z₁ + r • Z₂)) * (sys.B *ᵥ (Z₁ + r • Z₂)) ≠
        (sys.A *ᵥ Z₁) * (sys.B *ᵥ Z₁)
          + r • crossTerm sys Z₁ Z₂ u₁ u₂
          + r ^ 2 • ((sys.A *ᵥ Z₂) * (sys.B *ᵥ Z₂)) := by
  let I₁ : Matrix (Fin 1) (Fin 1) ℚ := Matrix.of fun _ _ ↦ 1
  refine ⟨⟨I₁, I₁, I₁⟩, fun _ ↦ 1, fun _ ↦ 1, 1, 1, fun _ ↦ 0, fun _ ↦ 0, 1, ?_, ?_, ?_⟩
  · rw [isRelaxedR1CS_iff]
    intro i
    fin_cases i
    simp [I₁, Matrix.mulVec, dotProduct]
  · rw [isRelaxedR1CS_iff]
    intro i
    fin_cases i
    simp [I₁, Matrix.mulVec, dotProduct]
  · intro h
    have h0 := congrFun h 0
    simp [I₁, Matrix.mulVec, dotProduct, crossTerm] at h0

/-- **Nova-style folding completeness** (`main.tex:343-387`): folding two satisfying relaxed R1CS
pairs `(Z₁, u₁, E₁)` and `(Z₂, u₂, E₂)` with challenge `r` and cross-term `T` yields a satisfying
relaxed R1CS pair `(Z₁ + r • Z₂, u₁ + r * u₂, E₁ + r • T + r ^ 2 • E₂)`. -/
theorem isRelaxedR1CS_fold {R : Type*} [CommRing R] {m n : ℕ}
    (sys : R1CSSystem R m n) {Z₁ Z₂ : Fin n → R} {u₁ u₂ : R} {E₁ E₂ : Fin m → R}
    (h₁ : IsRelaxedR1CS sys Z₁ u₁ E₁) (h₂ : IsRelaxedR1CS sys Z₂ u₂ E₂) (r : R) :
    IsRelaxedR1CS sys (Z₁ + r • Z₂) (u₁ + r * u₂)
      (E₁ + r • crossTerm sys Z₁ Z₂ u₁ u₂ + r ^ 2 • E₂) := by
  rw [isRelaxedR1CS_iff] at h₁ h₂ ⊢
  intro i
  have h1i := h₁ i
  have h2i := h₂ i
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    crossTerm_apply]
  linear_combination h1i + r ^ 2 * h2i

/-! ### 3-Special Soundness and Module Interpolation -/

/-- Quadratic error polynomial of a folded triple `(Z₁ + r • Z₂, u₁ + r * u₂, E₁ + r • T + r² • E₂)`
at row `i`. -/
private theorem relaxedR1CS_fold_residual {R : Type*} [CommRing R] {m n : ℕ}
    (sys : R1CSSystem R m n) (Z₁ Z₂ : Fin n → R) (u₁ u₂ : R) (E₁ T E₂ : Fin m → R) (r : R)
    (i : Fin m) :
    (sys.A *ᵥ (Z₁ + r • Z₂)) i * (sys.B *ᵥ (Z₁ + r • Z₂)) i
        - ((u₁ + r * u₂) * (sys.C *ᵥ (Z₁ + r • Z₂)) i + (E₁ i + r * T i + r ^ 2 * E₂ i)) =
      ((sys.A *ᵥ Z₁) i * (sys.B *ᵥ Z₁) i - u₁ * (sys.C *ᵥ Z₁) i - E₁ i)
        + r * (crossTerm sys Z₁ Z₂ u₁ u₂ i - T i)
        + r ^ 2 * ((sys.A *ᵥ Z₂) i * (sys.B *ᵥ Z₂) i - u₂ * (sys.C *ᵥ Z₂) i - E₂ i) := by
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    crossTerm_apply]
  ring

/-- A quadratic expression `a₀ + r * a₁ + r ^ 2 * a₂` over an integral domain vanishing at three
pairwise distinct points has all three coefficients equal to zero. -/
theorem quadratic_eq_zero_of_three_roots {R : Type*} [CommRing R] [IsDomain R]
    {a₀ a₁ a₂ r₁ r₂ r₃ : R} (h₁₂ : r₁ ≠ r₂) (h₁₃ : r₁ ≠ r₃) (h₂₃ : r₂ ≠ r₃)
    (e₁ : a₀ + r₁ * a₁ + r₁ ^ 2 * a₂ = 0)
    (e₂ : a₀ + r₂ * a₁ + r₂ ^ 2 * a₂ = 0)
    (e₃ : a₀ + r₃ * a₁ + r₃ ^ 2 * a₂ = 0) :
    a₀ = 0 ∧ a₁ = 0 ∧ a₂ = 0 := by
  have h12' : (r₂ - r₁) * (a₁ + (r₂ + r₁) * a₂) = 0 := by linear_combination e₂ - e₁
  have h13' : (r₃ - r₁) * (a₁ + (r₃ + r₁) * a₂) = 0 := by linear_combination e₃ - e₁
  have hq12 : a₁ + (r₂ + r₁) * a₂ = 0 :=
    (mul_eq_zero.mp h12').resolve_left (sub_ne_zero.mpr h₁₂.symm)
  have hq13 : a₁ + (r₃ + r₁) * a₂ = 0 :=
    (mul_eq_zero.mp h13').resolve_left (sub_ne_zero.mpr h₁₃.symm)
  have h23' : (r₃ - r₂) * a₂ = 0 := by linear_combination hq13 - hq12
  have ha₂ : a₂ = 0 := (mul_eq_zero.mp h23').resolve_left (sub_ne_zero.mpr h₂₃.symm)
  have ha₁ : a₁ = 0 := by linear_combination hq12 - (r₂ + r₁) * ha₂
  have ha₀ : a₀ = 0 := by linear_combination e₁ - r₁ * ha₁ - r₁ ^ 2 * ha₂
  exact ⟨ha₀, ha₁, ha₂⟩

/-- **3-Special soundness of Nova-style relaxed R1CS folding**: if three pairwise distinct
challenges `r₁, r₂, r₃` over an integral domain satisfy the folded relaxed R1CS equation for fixed
`(Z₁, Z₂, u₁, u₂, E₁, T, E₂)`, then both input instances satisfy relaxed R1CS and `T` is their
exact cross-term. -/
theorem relaxedR1CS_three_special_soundness {R : Type*} [CommRing R] [IsDomain R] {m n : ℕ}
    (sys : R1CSSystem R m n) {Z₁ Z₂ : Fin n → R} {u₁ u₂ : R} {E₁ T E₂ : Fin m → R}
    {r₁ r₂ r₃ : R} (h₁₂ : r₁ ≠ r₂) (h₁₃ : r₁ ≠ r₃) (h₂₃ : r₂ ≠ r₃)
    (hs₁ : IsRelaxedR1CS sys (Z₁ + r₁ • Z₂) (u₁ + r₁ * u₂) (E₁ + r₁ • T + r₁ ^ 2 • E₂))
    (hs₂ : IsRelaxedR1CS sys (Z₁ + r₂ • Z₂) (u₁ + r₂ * u₂) (E₁ + r₂ • T + r₂ ^ 2 • E₂))
    (hs₃ : IsRelaxedR1CS sys (Z₁ + r₃ • Z₂) (u₁ + r₃ * u₂) (E₁ + r₃ • T + r₃ ^ 2 • E₂)) :
    IsRelaxedR1CS sys Z₁ u₁ E₁ ∧
      IsRelaxedR1CS sys Z₂ u₂ E₂ ∧
      T = crossTerm sys Z₁ Z₂ u₁ u₂ := by
  rw [isRelaxedR1CS_iff] at hs₁ hs₂ hs₃
  have hrow : ∀ i : Fin m,
      ((sys.A *ᵥ Z₁) i * (sys.B *ᵥ Z₁) i = u₁ * (sys.C *ᵥ Z₁) i + E₁ i) ∧
      ((sys.A *ᵥ Z₂) i * (sys.B *ᵥ Z₂) i = u₂ * (sys.C *ᵥ Z₂) i + E₂ i) ∧
      T i = crossTerm sys Z₁ Z₂ u₁ u₂ i := by
    intro i
    have hq := quadratic_eq_zero_of_three_roots h₁₂ h₁₃ h₂₃
      (a₀ := (sys.A *ᵥ Z₁) i * (sys.B *ᵥ Z₁) i - u₁ * (sys.C *ᵥ Z₁) i - E₁ i)
      (a₁ := crossTerm sys Z₁ Z₂ u₁ u₂ i - T i)
      (a₂ := (sys.A *ᵥ Z₂) i * (sys.B *ᵥ Z₂) i - u₂ * (sys.C *ᵥ Z₂) i - E₂ i)
      (by
        rw [← relaxedR1CS_fold_residual]
        have hi := hs₁ i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
        linear_combination hi)
      (by
        rw [← relaxedR1CS_fold_residual]
        have hi := hs₂ i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
        linear_combination hi)
      (by
        rw [← relaxedR1CS_fold_residual]
        have hi := hs₃ i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
        linear_combination hi)
    refine ⟨?_, ?_, ?_⟩
    · linear_combination hq.1
    · linear_combination hq.2.2
    · linear_combination -hq.2.1
  refine ⟨(isRelaxedR1CS_iff _ _ _ _).mpr fun i ↦ (hrow i).1,
    (isRelaxedR1CS_iff _ _ _ _).mpr fun i ↦ (hrow i).2.1,
    funext fun i ↦ (hrow i).2.2⟩

/-- Linear interpolation in any module `M` over a field `F`: given two distinct scalars `r₁ ≠ r₂`
and values `v₁, v₂`, extract `(c₀, c₁)` with `c₀ + r_k • c₁ = v_k`. -/
theorem linear_interp_module {F M : Type*} [Field F] [AddCommGroup M] [Module F M]
    {r₁ r₂ : F} (h₁₂ : r₁ ≠ r₂) (v₁ v₂ : M) :
    ∃ c₀ c₁ : M, c₀ + r₁ • c₁ = v₁ ∧ c₀ + r₂ • c₁ = v₂ := by
  let c₁ : M := (r₂ - r₁)⁻¹ • (v₂ - v₁)
  let c₀ : M := v₁ - r₁ • c₁
  refine ⟨c₀, c₁, by simp only [c₀]; abel, ?_⟩
  have hr : r₂ - r₁ ≠ 0 := sub_ne_zero.mpr h₁₂.symm
  calc c₀ + r₂ • c₁
      = v₁ + (r₂ - r₁) • c₁ := by simp only [c₀, sub_smul]; abel
    _ = v₁ + ((r₂ - r₁) * (r₂ - r₁)⁻¹) • (v₂ - v₁) := by simp only [c₁, smul_smul]
    _ = v₁ + (v₂ - v₁) := by rw [mul_inv_cancel₀ hr, one_smul]
    _ = v₂ := by abel

/-- Uniqueness of linear interpolation in a module over a field. -/
theorem linear_interp_unique {F M : Type*} [Field F] [AddCommGroup M] [Module F M]
    {r₁ r₂ : F} (h₁₂ : r₁ ≠ r₂) {c₀ c₁ d₀ d₁ : M}
    (h₁ : c₀ + r₁ • c₁ = d₀ + r₁ • d₁) (h₂ : c₀ + r₂ • c₁ = d₀ + r₂ • d₁) :
    c₀ = d₀ ∧ c₁ = d₁ := by
  have hsub : (r₂ - r₁) • (c₁ - d₁) = 0 := by
    calc (r₂ - r₁) • (c₁ - d₁)
        = (c₀ + r₂ • c₁) - (d₀ + r₂ • d₁) - ((c₀ + r₁ • c₁) - (d₀ + r₁ • d₁)) := by
          simp only [sub_smul, smul_sub]; abel
      _ = 0 := by rw [h₁, h₂]; abel
  have hr : r₂ - r₁ ≠ 0 := sub_ne_zero.mpr h₁₂.symm
  have hc₁ : c₁ = d₁ := sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left hr)
  subst hc₁
  exact ⟨by exact add_right_cancel h₁, rfl⟩

/-- Quadratic Newton interpolation in any module `M` over a field `F`: given three pairwise
distinct scalars `r₁, r₂, r₃` and values `v₁, v₂, v₃`, extract `(c₀, c₁, c₂)` with
`c₀ + r_k • c₁ + r_k ^ 2 • c₂ = v_k`. -/
theorem quadratic_interp_module {F M : Type*} [Field F] [AddCommGroup M] [Module F M]
    {r₁ r₂ r₃ : F} (h₁₂ : r₁ ≠ r₂) (h₁₃ : r₁ ≠ r₃) (h₂₃ : r₂ ≠ r₃) (v₁ v₂ v₃ : M) :
    ∃ c₀ c₁ c₂ : M,
      c₀ + r₁ • c₁ + r₁ ^ 2 • c₂ = v₁ ∧
      c₀ + r₂ • c₁ + r₂ ^ 2 • c₂ = v₂ ∧
      c₀ + r₃ • c₁ + r₃ ^ 2 • c₂ = v₃ := by
  have h21 : r₂ - r₁ ≠ 0 := sub_ne_zero.mpr h₁₂.symm
  have h32 : r₃ - r₂ ≠ 0 := sub_ne_zero.mpr h₂₃.symm
  have h31 : r₃ - r₁ ≠ 0 := sub_ne_zero.mpr h₁₃.symm
  let d₁₂ : M := (r₂ - r₁)⁻¹ • (v₂ - v₁)
  let d₂₃ : M := (r₃ - r₂)⁻¹ • (v₃ - v₂)
  let c₂ : M := (r₃ - r₁)⁻¹ • (d₂₃ - d₁₂)
  let c₁ : M := d₁₂ - (r₁ + r₂) • c₂
  let c₀ : M := v₁ - r₁ • c₁ - r₁ ^ 2 • c₂
  have hstep12 : (r₂ - r₁) • d₁₂ = v₂ - v₁ := by
    simp only [d₁₂, smul_smul, mul_inv_cancel₀ h21, one_smul]
  have hstep23 : (r₃ - r₂) • d₂₃ = v₃ - v₂ := by
    simp only [d₂₃, smul_smul, mul_inv_cancel₀ h32, one_smul]
  have hstep31 : (r₃ - r₁) • c₂ = d₂₃ - d₁₂ := by
    simp only [c₂, smul_smul, mul_inv_cancel₀ h31, one_smul]
  have hv₂ : c₀ + r₂ • c₁ + r₂ ^ 2 • c₂ = v₂ := by
    have hsq : (r₂ ^ 2 - r₁ ^ 2) • c₂ = ((r₂ - r₁) * (r₁ + r₂)) • c₂ := by congr 1; ring
    calc c₀ + r₂ • c₁ + r₂ ^ 2 • c₂
        = v₁ + (r₂ - r₁) • c₁ + (r₂ ^ 2 - r₁ ^ 2) • c₂ := by
          simp only [c₀, sub_smul]; abel
      _ = v₁ + (r₂ - r₁) • (d₁₂ - (r₁ + r₂) • c₂) + (r₂ - r₁) • ((r₁ + r₂) • c₂) := by
          rw [hsq, mul_smul]
      _ = v₁ + (r₂ - r₁) • d₁₂ := by simp only [smul_sub]; abel
      _ = v₂ := by rw [hstep12]; abel
  have hv₃ : c₀ + r₃ • c₁ + r₃ ^ 2 • c₂ = v₃ := by
    have hsq : (r₃ ^ 2 - r₂ ^ 2) • c₂ = ((r₃ - r₂) * (r₂ + r₃)) • c₂ := by congr 1; ring
    have hdiff : ((r₃ - r₂) • c₁ + (r₃ - r₂) • ((r₂ + r₃) • c₂)) =
        (r₃ - r₂) • (d₁₂ + (r₃ - r₁) • c₂) := by
      rw [← smul_add]
      congr 1
      have hlin : (r₃ - r₁) • c₂ = (r₂ + r₃) • c₂ - (r₁ + r₂) • c₂ := by
        rw [← sub_smul]; congr 1; ring
      rw [hlin]
      simp only [c₁]
      abel
    calc c₀ + r₃ • c₁ + r₃ ^ 2 • c₂
        = (c₀ + r₂ • c₁ + r₂ ^ 2 • c₂) + (r₃ - r₂) • c₁ + (r₃ ^ 2 - r₂ ^ 2) • c₂ := by
          simp only [sub_smul]; abel
      _ = v₂ + ((r₃ - r₂) • c₁ + (r₃ - r₂) • ((r₂ + r₃) • c₂)) := by
          rw [hv₂, hsq, mul_smul]; abel
      _ = v₂ + (r₃ - r₂) • (d₁₂ + (r₃ - r₁) • c₂) := by rw [hdiff]
      _ = v₂ + (r₃ - r₂) • d₂₃ := by rw [hstep31, add_sub_cancel]
      _ = v₃ := by rw [hstep23]; abel
  exact ⟨c₀, c₁, c₂, by simp only [c₀]; abel, hv₂, hv₃⟩

/-- Uniqueness of quadratic interpolation in a module over a field. -/
theorem quadratic_interp_unique {F M : Type*} [Field F] [AddCommGroup M] [Module F M]
    {r₁ r₂ r₃ : F} (h₁₂ : r₁ ≠ r₂) (h₁₃ : r₁ ≠ r₃) (h₂₃ : r₂ ≠ r₃)
    {c₀ c₁ c₂ d₀ d₁ d₂ : M}
    (h₁ : c₀ + r₁ • c₁ + r₁ ^ 2 • c₂ = d₀ + r₁ • d₁ + r₁ ^ 2 • d₂)
    (h₂ : c₀ + r₂ • c₁ + r₂ ^ 2 • c₂ = d₀ + r₂ • d₁ + r₂ ^ 2 • d₂)
    (h₃ : c₀ + r₃ • c₁ + r₃ ^ 2 • c₂ = d₀ + r₃ • d₁ + r₃ ^ 2 • d₂) :
    c₀ = d₀ ∧ c₁ = d₁ ∧ c₂ = d₂ := by
  let e₀ : M := c₀ - d₀
  let e₁ : M := c₁ - d₁
  let e₂ : M := c₂ - d₂
  have he₁ : e₀ + r₁ • e₁ + r₁ ^ 2 • e₂ = 0 := by
    simp only [e₀, e₁, e₂, smul_sub]
    calc c₀ - d₀ + (r₁ • c₁ - r₁ • d₁) + (r₁ ^ 2 • c₂ - r₁ ^ 2 • d₂)
        = (c₀ + r₁ • c₁ + r₁ ^ 2 • c₂) - (d₀ + r₁ • d₁ + r₁ ^ 2 • d₂) := by abel
      _ = 0 := sub_eq_zero.mpr h₁
  have he₂ : e₀ + r₂ • e₁ + r₂ ^ 2 • e₂ = 0 := by
    simp only [e₀, e₁, e₂, smul_sub]
    calc c₀ - d₀ + (r₂ • c₁ - r₂ • d₁) + (r₂ ^ 2 • c₂ - r₂ ^ 2 • d₂)
        = (c₀ + r₂ • c₁ + r₂ ^ 2 • c₂) - (d₀ + r₂ • d₁ + r₂ ^ 2 • d₂) := by abel
      _ = 0 := sub_eq_zero.mpr h₂
  have he₃ : e₀ + r₃ • e₁ + r₃ ^ 2 • e₂ = 0 := by
    simp only [e₀, e₁, e₂, smul_sub]
    calc c₀ - d₀ + (r₃ • c₁ - r₃ • d₁) + (r₃ ^ 2 • c₂ - r₃ ^ 2 • d₂)
        = (c₀ + r₃ • c₁ + r₃ ^ 2 • c₂) - (d₀ + r₃ • d₁ + r₃ ^ 2 • d₂) := by abel
      _ = 0 := sub_eq_zero.mpr h₃
  have hq12 : e₁ + (r₂ + r₁) • e₂ = 0 := by
    have hmul : (r₂ - r₁) • (e₁ + (r₂ + r₁) • e₂) = 0 := by
      have hsq : ((r₂ - r₁) * (r₂ + r₁)) • e₂ = (r₂ ^ 2 - r₁ ^ 2) • e₂ := by congr 1; ring
      calc (r₂ - r₁) • (e₁ + (r₂ + r₁) • e₂)
          = (r₂ - r₁) • e₁ + ((r₂ - r₁) * (r₂ + r₁)) • e₂ := by rw [smul_add, smul_smul]
        _ = (r₂ - r₁) • e₁ + (r₂ ^ 2 - r₁ ^ 2) • e₂ := by rw [hsq]
        _ = (e₀ + r₂ • e₁ + r₂ ^ 2 • e₂) - (e₀ + r₁ • e₁ + r₁ ^ 2 • e₂) := by
          simp only [sub_smul]; abel
        _ = 0 := by rw [he₁, he₂, sub_self]
    exact (smul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr h₁₂.symm)
  have hq13 : e₁ + (r₃ + r₁) • e₂ = 0 := by
    have hmul : (r₃ - r₁) • (e₁ + (r₃ + r₁) • e₂) = 0 := by
      have hsq : ((r₃ - r₁) * (r₃ + r₁)) • e₂ = (r₃ ^ 2 - r₁ ^ 2) • e₂ := by congr 1; ring
      calc (r₃ - r₁) • (e₁ + (r₃ + r₁) • e₂)
          = (r₃ - r₁) • e₁ + ((r₃ - r₁) * (r₃ + r₁)) • e₂ := by rw [smul_add, smul_smul]
        _ = (r₃ - r₁) • e₁ + (r₃ ^ 2 - r₁ ^ 2) • e₂ := by rw [hsq]
        _ = (e₀ + r₃ • e₁ + r₃ ^ 2 • e₂) - (e₀ + r₁ • e₁ + r₁ ^ 2 • e₂) := by
          simp only [sub_smul]; abel
        _ = 0 := by rw [he₁, he₃, sub_self]
    exact (smul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr h₁₃.symm)
  have hfe₂ : e₂ = 0 := by
    have hmul : (r₃ - r₂) • e₂ = 0 := by
      have hlin : (r₃ - r₂) • e₂ = (r₃ + r₁) • e₂ - (r₂ + r₁) • e₂ := by
        rw [← sub_smul]; congr 1; ring
      calc (r₃ - r₂) • e₂
          = (e₁ + (r₃ + r₁) • e₂) - (e₁ + (r₂ + r₁) • e₂) := by rw [hlin]; abel
        _ = 0 := by rw [hq13, hq12, sub_self]
    exact (smul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr h₂₃.symm)
  have hfe₁ : e₁ = 0 := by simpa [hfe₂] using hq12
  have hfe₀ : e₀ = 0 := by simpa [hfe₁, hfe₂] using he₁
  exact ⟨sub_eq_zero.mp hfe₀, sub_eq_zero.mp hfe₁, sub_eq_zero.mp hfe₂⟩

/-! ### Vector Pedersen Commitments -/

/-- A vector Pedersen commitment key for length-`n` vectors over scalar ring `R` in an additive
`R`-module `G` (`main.tex:332-336, 382-387`). -/
@[ext]
structure VectorPedersenKey (R G : Type*) (n : ℕ) where
  /-- Message generators `G₀, …, G_{n-1}`. -/
  gens : Fin n → G
  /-- Blinding generator `H`. -/
  blind : G

/-- Vector Pedersen commitment `Com(v, r) = ∑ i, v i • G_i + r • H` (`main.tex:332-336`). -/
def VectorPedersenKey.commit {R G : Type*} [Semiring R] [AddCommMonoid G] [Module R G] {n : ℕ}
    (key : VectorPedersenKey R G n) (v : Fin n → R) (r : R) : G :=
  (∑ i : Fin n, v i • key.gens i) + r • key.blind

/-- Committing to the zero vector with zero blinding yields the group identity (`main.tex:415`). -/
@[simp]
theorem VectorPedersenKey.commit_zero {R G : Type*} [Semiring R] [AddCommMonoid G] [Module R G]
    {n : ℕ} (key : VectorPedersenKey R G n) :
    key.commit 0 0 = 0 := by
  simp [VectorPedersenKey.commit]

/-- **Additive homomorphism** of vector Pedersen commitments (`main.tex:382-387`). -/
theorem VectorPedersenKey.commit_add {R G : Type*} [Semiring R] [AddCommMonoid G] [Module R G]
    {n : ℕ} (key : VectorPedersenKey R G n) (v₁ v₂ : Fin n → R) (r₁ r₂ : R) :
    key.commit (v₁ + v₂) (r₁ + r₂) = key.commit v₁ r₁ + key.commit v₂ r₂ := by
  simp only [VectorPedersenKey.commit, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  abel

/-- **Scalar-multiplication homomorphism** of vector Pedersen commitments (`main.tex:382-387`). -/
theorem VectorPedersenKey.commit_smul {R G : Type*} [CommSemiring R] [AddCommMonoid G]
    [Module R G] {n : ℕ} (key : VectorPedersenKey R G n) (c : R) (v : Fin n → R) (r : R) :
    key.commit (c • v) (c * r) = c • key.commit v r := by
  simp only [VectorPedersenKey.commit, Pi.smul_apply, smul_eq_mul, smul_add, Finset.smul_sum,
    mul_smul]

/-- **Linear folding homomorphism** (Eq. (8), `main.tex:384-386`):
`Com(W₁ + r • W₂, rW₁ + r * rW₂) = Com(W₁, rW₁) + r • Com(W₂, rW₂)`. -/
theorem VectorPedersenKey.commit_linear_comb {R G : Type*} [CommSemiring R] [AddCommMonoid G]
    [Module R G] {n : ℕ} (key : VectorPedersenKey R G n)
    (v₁ v₂ : Fin n → R) (r₁ r₂ c : R) :
    key.commit (v₁ + c • v₂) (r₁ + c * r₂) = key.commit v₁ r₁ + c • key.commit v₂ r₂ := by
  rw [key.commit_add, key.commit_smul]

/-- **Quadratic folding homomorphism** for error commitments (`main.tex:366, 376-377`):
`Com(E₁ + r • T + r² • E₂, rE₁ + r * rT + r² * rE₂) = Com(E₁, rE₁) + r • Com(T, rT) +
r² • Com(E₂, rE₂)`. -/
theorem VectorPedersenKey.commit_fold_quad {R G : Type*} [CommSemiring R] [AddCommMonoid G]
    [Module R G] {n : ℕ} (key : VectorPedersenKey R G n)
    (e₁ t e₂ : Fin n → R) (r₁ rT r₂ c : R) :
    key.commit (e₁ + c • t + c ^ 2 • e₂) (r₁ + c * rT + c ^ 2 * r₂) =
      key.commit e₁ r₁ + c • key.commit t rT + c ^ 2 • key.commit e₂ r₂ := by
  rw [key.commit_add, key.commit_add, key.commit_smul, key.commit_smul]

/-- Subtracting the message generator sum from a vector Pedersen commitment isolates `r • blind`.
-/
theorem VectorPedersenKey.commit_sub_gens {R G : Type*} [Ring R] [AddCommGroup G] [Module R G]
    {n : ℕ} (key : VectorPedersenKey R G n) (v : Fin n → R) (r : R) :
    key.commit v r - ∑ i : Fin n, v i • key.gens i = r • key.blind := by
  simp only [VectorPedersenKey.commit, add_sub_cancel_left]

/-- Adding the message generator sum and blinding term recovers `key.commit`. -/
theorem VectorPedersenKey.sum_gens_add_smul_blind {R G : Type*} [Semiring R] [AddCommMonoid G]
    [Module R G] {n : ℕ} (key : VectorPedersenKey R G n) (v : Fin n → R) (r : R) :
    (∑ i : Fin n, v i • key.gens i) + r • key.blind = key.commit v r := by
  rfl

/-- A vector Pedersen binding collision: two distinct `(vector, blinding)` openings yielding the
same commitment. -/
def VectorPedersenKey.IsCollision {R G : Type*} [Semiring R] [AddCommMonoid G] [Module R G]
    {n : ℕ} (key : VectorPedersenKey R G n)
    (v₁ : Fin n → R) (r₁ : R) (v₂ : Fin n → R) (r₂ : R) : Prop :=
  (v₁, r₁) ≠ (v₂, r₂) ∧ key.commit v₁ r₁ = key.commit v₂ r₂

/-- Characterization of a vector Pedersen binding collision. -/
theorem VectorPedersenKey.isCollision_iff {R G : Type*} [Semiring R] [AddCommMonoid G]
    [Module R G] {n : ℕ} (key : VectorPedersenKey R G n)
    (v₁ : Fin n → R) (r₁ : R) (v₂ : Fin n → R) (r₂ : R) :
    key.IsCollision v₁ r₁ v₂ r₂ ↔ (v₁, r₁) ≠ (v₂, r₂) ∧ key.commit v₁ r₁ = key.commit v₂ r₂ := by
  rfl

/-- Bridge to `Cslib.Crypto.PrimeOrderGroupFamily.pedersenCommit`: a length-1 vector Pedersen key
built from `(F.generator d, h)` coincides with the upstream scalar Pedersen commitment. -/
theorem VectorPedersenKey.commit_eq_cslib_pedersenCommit
    (F : Cslib.Crypto.PrimeOrderGroupFamily) (d : F.Desc) (h : F.Carrier d)
    (m r : ZMod (F.order d)) :
    (VectorPedersenKey.mk (fun _ : Fin 1 ↦ F.generator d) h).commit (fun _ ↦ m) r =
      F.pedersenCommit d h m r := by
  simp [VectorPedersenKey.commit, Cslib.Crypto.PrimeOrderGroupFamily.pedersenCommit]

/-! ### Non-Vacuity Witness -/

/-- Non-degenerate intended-domain witness over `ZMod 5`: two distinct `2 × 3` relaxed R1CS
instances (`u₁ = 1, E₁ = 0` standard and `u₂ = 2` randomized) whose folded pair satisfies relaxed
R1CS and whose vector Pedersen commitments satisfy the folding homomorphism. -/
theorem nonvacuity_relaxedR1CS_fold :
    ∃ (sys : R1CSSystem (ZMod 5) 2 3) (Z₁ Z₂ : Fin 3 → ZMod 5) (u₁ u₂ : ZMod 5)
      (E₁ E₂ : Fin 2 → ZMod 5) (r : ZMod 5),
      Z₁ ≠ Z₂ ∧ r ≠ 0 ∧ u₁ = 1 ∧ E₁ = 0 ∧ u₂ ≠ 0 ∧
      IsStandardR1CS sys Z₁ ∧
      IsRelaxedR1CS sys Z₂ u₂ E₂ ∧
      IsRelaxedR1CS sys (Z₁ + r • Z₂) (u₁ + r * u₂)
        (E₁ + r • crossTerm sys Z₁ Z₂ u₁ u₂ + r ^ 2 • E₂) := by
  let A : Matrix (Fin 2) (Fin 3) (ZMod 5) := Matrix.of fun i j ↦
    if i.val = 0 ∧ j.val = 1 then 1 else if i.val = 1 ∧ j.val = 2 then 1 else 0
  let B : Matrix (Fin 2) (Fin 3) (ZMod 5) := Matrix.of fun i j ↦
    if i.val = 0 ∧ j.val = 1 then 1 else if i.val = 1 ∧ j.val = 1 then 1 else 0
  let C : Matrix (Fin 2) (Fin 3) (ZMod 5) := Matrix.of fun i j ↦
    if i.val = 0 ∧ j.val = 2 then 1 else if i.val = 1 ∧ j.val = 0 then 3 else 0
  let sys : R1CSSystem (ZMod 5) 2 3 := ⟨A, B, C⟩
  let Z₁ : Fin 3 → ZMod 5 := ![1, 2, 4]
  let Z₂ : Fin 3 → ZMod 5 := ![2, 3, 1]
  have h1 : IsStandardR1CS sys Z₁ := by
    rw [isStandardR1CS_iff]
    intro i
    fin_cases i <;> decide
  have h1r : IsRelaxedR1CS sys Z₁ 1 0 := (isStandardR1CS_iff_isRelaxedR1CS sys Z₁).mp h1
  have h2r : IsRelaxedR1CS sys Z₂ 2 (forcedError sys Z₂ 2) :=
    isRelaxedR1CS_forcedError sys Z₂ 2
  refine ⟨sys, Z₁, Z₂, 1, 2, 0, forcedError sys Z₂ 2, 3, ?_, by decide, rfl, rfl, by decide,
    h1, h2r, isRelaxedR1CS_fold sys h1r h2r 3⟩
  intro h
  have h0 : Z₁ 0 = Z₂ 0 := congrFun h 0
  simp only [Z₁, Z₂, Matrix.cons_val_zero] at h0
  exact absurd h0 (by decide)

end Papers.arxiv_2602_17452

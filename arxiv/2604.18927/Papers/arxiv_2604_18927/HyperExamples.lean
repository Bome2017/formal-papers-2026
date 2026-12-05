module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sofiane Bouarroudj, Jiefeng Liu, Liwen
   Zhang, "Hyper relative differential operators on Lie algebras", arXiv:2604.18927,
   https://arxiv.org/abs/2604.18927v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2604_18927.HyperDiffOp
public import Papers.arxiv_2604_18927.PreLieHyperDiffOp

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Hyper Symplectic, Hyper Hessian, and Hyper Differential Operator Examples

Formalization of the compiled hyper-structure examples in Sofiane Bouarroudj, Jiefeng Liu, and
Liwen Zhang, *Hyper relative differential operators on Lie algebras*, `arXiv:2604.18927v1`,
together with genuine-carrier counterexamples for documented source discrepancies and non-abelian
intended-domain witnesses proved under standard Lean axioms:

1. **Four-dimensional solvable Lie algebra (`SolvableLie4`) — Compiled Example 2.7 &
   Proposition 2.10(iv) Counterexample**:
   - Over every commutative ring $R$, the symplectic triple $(\omega_1, \omega_2, \omega_3)$ on
     `SolvableLie4 R` forms a $(1, 1, -1)$-hyper symplectic structure
     (`isHyperSymplecticWith_solvableLie4`), yielding `IsHyperSymplectic` over every field and a
     genuine non-abelian `IsParaHyperKahlerLieStructure` on `SolvableLie4 ℝ`
     (`solvableLie4_paraHyperKahler_witness`).
   - Rescaling $\omega_3$ by $i$ on `SolvableLie4 ℂ` produces a $(-1, -1, -1)$-hyper symplectic
     structure (`isHyperSymplectic_solvableLie4Complex`) and a genuine non-abelian
     `IsHyperKahlerLieStructure` on `SolvableLie4 ℂ` (`solvableLie4Complex_hyperKahler_witness`).
   - On `SolvableLie4 ℝ`, $S_1 \circ S_2 = -S_3 \neq \varepsilon_1 \varepsilon_2 S_3 = +S_3$
     refutes the $\varepsilon_i \varepsilon_{i+1}$ scalar prefactor in literal Proposition 2.10(iv)
     (`solvableLie4_not_literal_dualNijOp_comp_add_one`).
2. **Four-dimensional complex rotation pre-Lie algebra (`ComplexRotPreLie4`) — Compiled
   Example 5.9 & Section 4.1 Witness**:
   - Non-abelian complex pre-Lie algebra with Hessian triple $(\mathscr{B}_1, \mathscr{B}_2,
     \mathscr{B}_3)$ forming a $(-1, -1, 1)$-hyper Hessian structure
     (`isHyperHessian_complexRotPreLie4`) and witnessing the
     $\varepsilon_1 \varepsilon_2 \varepsilon_3 = 1$ compatible-structure theory of Section 4.1
     (`complexRotPreLie4_prod_one_witness`).
3. **Four-dimensional nilpotent symplectic Lie algebra (`NilpotentSympLie4`) — Compiled
   Example 5.11**:
   - Non-abelian $2$-step nilpotent symplectic Lie algebra with complex structure $I$ forming an
     anti-Hermitian structure (`isAntiHermitianLieStructure_nilpotentSympLie4`).
4. **Six-dimensional free $2$-step nilpotent quadratic Lie algebra (`FreeNilpotentLie6`)**:
   - Non-abelian quadratic Lie algebra $\mathfrak{f}_{3,2}$ equipped with its symmetric
     $\mathrm{ad}$-invariant nondegenerate form $B$ and three invertible $B$-skew-symmetric Lie
     derivations $(d_1, d_2, d_3)$ forming a $(1, 1, 1)$-hyper differential operator
     (`freeNilpotentLie6_hyperDiffOp_properties`, `freeNilpotentLie6_real_witness`).
5. **Six-dimensional Chu nilpotent pre-Lie algebra (`ChuNilpotentPreLie6`) — Counterexample to
   Literal Definition 5.14 & Theorem 5.15**:
   - Non-abelian $2$-step nilpotent real pre-Lie algebra with invariant nondegenerate alternating
     form $\omega$ and three pairwise linearly independent invertible $\omega$-symmetric pre-Lie
     derivations $(d_1, d_2, d_3)$ satisfying `IsPreLieHyperDiffOp` and inducing a $(1, 1, 1)$-hyper
     Hessian structure while refuting `IsLiteralPreLieHyperDiffOp`
     (`chuNilpotentPreLie6_counterexample`).

## Source correspondence

Formalizes:
- Compiled Example 2.7 (lines 430–444) and the counterexample to literal Proposition 2.10(iv)
  (`pro:pro2.8`, lines 558–559)
- Compiled Example 5.9 (lines 1058–1071) and non-vacuity of Section 4.1
- Compiled Example 5.11 (lines 1083–1093)
- Non-abelian quadratic Lie algebra witness for Section 5.1 (lines 999–1048)
- Counterexample to literal Definition 5.14 and Theorem 5.15 (`thm:sym`, lines 1130–1133,
  1150–1173)
of `Hyper-differential-operators0120-2.tex` (`arXiv:2604.18927v1`).

## Formalization Notes

1. In Proposition 2.10(iv) (`pro:pro2.8`, lines 558–559), the scalar prefactors for
   $S_i \circ S_j$ are written as $\varepsilon_i \varepsilon_{i+1}$ ($j = i + 1$) and
   $\varepsilon_{i+1}$ ($j = i - 1$) — using $\varepsilon_{i+1}$ in place of $\varepsilon_{i-1}$
   in both branches, which differs by $-1$ when $\varepsilon_1 \varepsilon_2 \varepsilon_3 = -1$;
   `solvableLie4_not_literal_dualNijOp_comp_add_one` refutes the literal $j = i + 1$ identity on
   compiled Example 2.7 (`SolvableLie4 ℝ`).
2. In Definition 5.14 (lines 1130–1133), an $\varepsilon$-hyper differential operator on a pre-Lie
   algebra is stated with respect to the regular representation $(\mathfrak{g}; L)$ rather than the
   adjoint representation $(\mathfrak{g}^c; \mathrm{ad})$; `chuNilpotentPreLie6_counterexample`
   shows that the converse of Theorem 5.15 (`thm:sym`, lines 1150–1173) fails for the regular
   representation on `ChuNilpotentPreLie6` while holding for the adjoint representation.
-/

public noncomputable section

namespace Papers.arxiv_2604_18927

/-! ### Internal Coordinate and Musical-Equivalence Helpers -/

section Helpers

private lemma zmod3_eq (i : ZMod 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  have h : ∀ a : ZMod 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
  exact h i

private def vec4 {α : Type*} (a₀ a₁ a₂ a₃ : α) : Fin 4 → α := ![a₀, a₁, a₂, a₃]

@[simp] private lemma vec4_0 {α : Type*} (a₀ a₁ a₂ a₃ : α) : vec4 a₀ a₁ a₂ a₃ 0 = a₀ := rfl
@[simp] private lemma vec4_1 {α : Type*} (a₀ a₁ a₂ a₃ : α) : vec4 a₀ a₁ a₂ a₃ 1 = a₁ := rfl
@[simp] private lemma vec4_2 {α : Type*} (a₀ a₁ a₂ a₃ : α) : vec4 a₀ a₁ a₂ a₃ 2 = a₂ := rfl
@[simp] private lemma vec4_3 {α : Type*} (a₀ a₁ a₂ a₃ : α) : vec4 a₀ a₁ a₂ a₃ 3 = a₃ := rfl

private lemma fin4_ext {α : Type*} {u v : Fin 4 → α}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) (h3 : u 3 = v 3) : u = v := by
  ext k; fin_cases k <;> assumption

private lemma sum_fin4 {R : Type*} [AddCommMonoid R] (f : Fin 4 → R) :
    (∑ i : Fin 4, f i) = f 0 + f 1 + f 2 + f 3 := Fin.sum_univ_four f

private def vec6 {α : Type*} (a₀ a₁ a₂ a₃ a₄ a₅ : α) : Fin 6 → α := ![a₀, a₁, a₂, a₃, a₄, a₅]

@[simp] private lemma vec6_0 {α : Type*} (a₀ a₁ a₂ a₃ a₄ a₅ : α) :
    vec6 a₀ a₁ a₂ a₃ a₄ a₅ 0 = a₀ := rfl
@[simp] private lemma vec6_1 {α : Type*} (a₀ a₁ a₂ a₃ a₄ a₅ : α) :
    vec6 a₀ a₁ a₂ a₃ a₄ a₅ 1 = a₁ := rfl
@[simp] private lemma vec6_2 {α : Type*} (a₀ a₁ a₂ a₃ a₄ a₅ : α) :
    vec6 a₀ a₁ a₂ a₃ a₄ a₅ 2 = a₂ := rfl
@[simp] private lemma vec6_3 {α : Type*} (a₀ a₁ a₂ a₃ a₄ a₅ : α) :
    vec6 a₀ a₁ a₂ a₃ a₄ a₅ 3 = a₃ := rfl
@[simp] private lemma vec6_4 {α : Type*} (a₀ a₁ a₂ a₃ a₄ a₅ : α) :
    vec6 a₀ a₁ a₂ a₃ a₄ a₅ 4 = a₄ := rfl
@[simp] private lemma vec6_5 {α : Type*} (a₀ a₁ a₂ a₃ a₄ a₅ : α) :
    vec6 a₀ a₁ a₂ a₃ a₄ a₅ 5 = a₅ := rfl

private lemma fin6_ext {α : Type*} {u v : Fin 6 → α}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2)
    (h3 : u 3 = v 3) (h4 : u 4 = v 4) (h5 : u 5 = v 5) : u = v := by
  ext k; fin_cases k <;> assumption

private lemma sum_fin6 {R : Type*} [AddCommMonoid R] (f : Fin 6 → R) :
    (∑ i : Fin 6, f i) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := Fin.sum_univ_six f

private def dualEquivVec {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A] {n : ℕ}
    (eA : A ≃ₗ[R] (Fin n → R)) : (Fin n → R) ≃ₗ[R] Module.Dual R A where
  toFun u :=
    { toFun := fun y ↦ ∑ j : Fin n, u j * eA y j
      map_add' := fun _ _ ↦ by simp only [map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring }
  invFun ξ j := ξ (eA.symm (Pi.single j 1))
  left_inv u := by
    ext j
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply, Pi.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  right_inv ξ := by
    ext y
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    have hy : y = ∑ j : Fin n, eA y j • eA.symm (Pi.single j 1) := eA.injective <| by
      rw [map_sum]; ext k
      simp only [map_smul, LinearEquiv.apply_symm_apply, Finset.sum_apply, Pi.smul_apply,
        Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
    conv_rhs => rw [hy, map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
  map_add' _ _ := by
    ext y
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, add_mul, Finset.sum_add_distrib,
      LinearMap.add_apply]
  map_smul' _ _ := by
    ext y
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      LinearMap.smul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

private def bilinOfEnd {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A] {n : ℕ}
    (eA : A ≃ₗ[R] (Fin n → R)) (M : Module.End R (Fin n → R)) : LinearMap.BilinForm R A :=
  LinearMap.mk₂ R (fun x y ↦ ∑ j : Fin n, M (eA x) j * eA y j)
    (fun _ _ _ ↦ by simp only [map_add, Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by
      simp only [map_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    (fun _ _ _ ↦ by simp only [map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by
      simp only [map_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring)

@[simp] private lemma bilinOfEnd_apply {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    {n : ℕ} (eA : A ≃ₗ[R] (Fin n → R)) (M : Module.End R (Fin n → R)) (x y : A) :
    bilinOfEnd eA M x y = ∑ j : Fin n, M (eA x) j * eA y j := by simp [bilinOfEnd]

private def sympEquivOfAuto {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A] {n : ℕ}
    (eA : A ≃ₗ[R] (Fin n → R)) (φ : (Fin n → R) ≃ₗ[R] (Fin n → R)) :
    A ≃ₗ[R] Module.Dual R A := eA.trans (φ.trans (dualEquivVec eA))

@[simp] private lemma sympEquivOfAuto_apply {R A : Type*} [CommRing R] [AddCommGroup A]
    [Module R A] {n : ℕ} (eA : A ≃ₗ[R] (Fin n → R)) (φ : (Fin n → R) ≃ₗ[R] (Fin n → R))
    (x y : A) : sympEquivOfAuto eA φ x y = ∑ j : Fin n, φ (eA x) j * eA y j := by
  simp [sympEquivOfAuto, dualEquivVec]

private lemma sympEquivOfAuto_toLinearMap {R A : Type*} [CommRing R] [LieRing A] [LieAlgebra R A]
    {n : ℕ} (eA : A ≃ₗ[R] (Fin n → R)) (φ : (Fin n → R) ≃ₗ[R] (Fin n → R)) :
    (sympEquivOfAuto eA φ).toLinearMap = sympFlat (bilinOfEnd eA φ.toLinearMap) := by
  ext x y; simp

private def hessEquivOfAuto {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A] {n : ℕ}
    (eA : A ≃ₗ[R] (Fin n → R)) (φ : (Fin n → R) ≃ₗ[R] (Fin n → R)) :
    A ≃ₗ[R] CoregularDual R A := (sympEquivOfAuto eA φ).trans (CoregularDual.equivDual R A).symm

@[simp] private lemma hessEquivOfAuto_toDual_apply {R A : Type*} [CommRing R] [AddCommGroup A]
    [Module R A] {n : ℕ} (eA : A ≃ₗ[R] (Fin n → R)) (φ : (Fin n → R) ≃ₗ[R] (Fin n → R))
    (x y : A) : (hessEquivOfAuto eA φ x).toDual y = ∑ j : Fin n, φ (eA x) j * eA y j := by
  simp [hessEquivOfAuto]

private lemma hessEquivOfAuto_toLinearMap {R A : Type*} [CommRing R] [LeftPreLieRing A]
    [LeftPreLieAlgebra R A] {n : ℕ} (eA : A ≃ₗ[R] (Fin n → R))
    (φ : (Fin n → R) ≃ₗ[R] (Fin n → R)) :
    (hessEquivOfAuto eA φ).toLinearMap = hessFlat (bilinOfEnd eA φ.toLinearMap) := by
  ext x y; simp

private lemma separatingLeft_bilinOfAuto {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    {n : ℕ} (eA : A ≃ₗ[R] (Fin n → R)) (φ : (Fin n → R) ≃ₗ[R] (Fin n → R)) :
    (bilinOfEnd eA φ.toLinearMap).SeparatingLeft := fun x hx ↦
  (sympEquivOfAuto eA φ).injective <| by rw [map_zero]; ext y; simpa using hx y

private lemma nondegenerate_bilinOfAuto_of_isSymm {R A : Type*} [CommRing R] [AddCommGroup A]
    [Module R A] {n : ℕ} (eA : A ≃ₗ[R] (Fin n → R)) (φ : (Fin n → R) ≃ₗ[R] (Fin n → R))
    (hsymm : (bilinOfEnd eA φ.toLinearMap).IsSymm) :
    (bilinOfEnd eA φ.toLinearMap).Nondegenerate :=
  let hsep := separatingLeft_bilinOfAuto eA φ
  ⟨hsep, fun y hy ↦ hsep y fun x ↦ (hsymm.eq y x).trans (hy x)⟩

private lemma nondegenerate_bilinOfAuto_of_isAlt {R A : Type*} [CommRing R] [AddCommGroup A]
    [Module R A] {n : ℕ} (eA : A ≃ₗ[R] (Fin n → R)) (φ : (Fin n → R) ≃ₗ[R] (Fin n → R))
    (halt : (bilinOfEnd eA φ.toLinearMap).IsAlt) :
    (bilinOfEnd eA φ.toLinearMap).Nondegenerate :=
  let hsep := separatingLeft_bilinOfAuto eA φ
  ⟨hsep, fun y hy ↦ hsep y fun x ↦ (halt.neg_eq x y).symm.trans (neg_eq_zero.mpr (hy x))⟩

private lemma nijOp_auto_sq {R A V : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    [AddCommGroup V] [Module R V] {n : ℕ} (eA : A ≃ₗ[R] (Fin n → R)) (d : ZMod 3 → A ≃ₗ[R] V)
    (φ : ZMod 3 → (Fin n → R) ≃ₗ[R] (Fin n → R))
    (hnij : ∀ k x, nijOp d k x = eA.symm ((φ (k - 1)).symm (φ (k + 1) (eA x))))
    (ε : ZMod 3 → R)
    (sq0 : ∀ u, (φ 2).symm (φ 1 ((φ 2).symm (φ 1 u))) = ε 0 • u)
    (sq1 : ∀ u, (φ 0).symm (φ 2 ((φ 0).symm (φ 2 u))) = ε 1 • u)
    (sq2 : ∀ u, (φ 1).symm (φ 0 ((φ 1).symm (φ 0 u))) = ε 2 • u) (i : ZMod 3) :
    nijOp d i ∘ₗ nijOp d i = ε i • LinearMap.id := by
  rcases zmod3_eq i with rfl | rfl | rfl <;> refine LinearMap.ext fun x ↦ ?_ <;>
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, hnij,
      LinearEquiv.apply_symm_apply]
  · rw [show (0 : ZMod 3) - 1 = 2 by decide, show (0 : ZMod 3) + 1 = 1 by decide, sq0, map_smul,
      LinearEquiv.symm_apply_apply]
  · rw [show (1 : ZMod 3) - 1 = 0 by decide, show (1 : ZMod 3) + 1 = 2 by decide, sq1, map_smul,
      LinearEquiv.symm_apply_apply]
  · rw [show (2 : ZMod 3) - 1 = 1 by decide, show (2 : ZMod 3) + 1 = 0 by decide, sq2, map_smul,
      LinearEquiv.symm_apply_apply]

end Helpers

/-! ### 1. Example 2.7 (`SolvableLie4`) & Proposition 2.10(iv) Counterexample -/

section SolvableLie4

/-- Lie bracket of the $4$-dimensional solvable Lie algebra defined by $[e_1, e_2] = e_2$,
$[e_1, e_3] = -e_3$, $[e_1, e_4] = e_4$. -/
def solvableLie4Bracket (R : Type*) [CommRing R] :
    (Fin 4 → R) →ₗ[R] (Fin 4 → R) →ₗ[R] (Fin 4 → R) :=
  LinearMap.mk₂ R
    (fun u v ↦ vec4 0 (u 0 * v 1 - u 1 * v 0) (u 2 * v 0 - u 0 * v 2) (u 0 * v 3 - u 3 * v 0))
    (fun _ _ _ ↦ by refine fin4_ext ?_ ?_ ?_ ?_ <;> simp <;> ring)
    (fun _ _ _ ↦ by refine fin4_ext ?_ ?_ ?_ ?_ <;> simp <;> ring)
    (fun _ _ _ ↦ by refine fin4_ext ?_ ?_ ?_ ?_ <;> simp <;> ring)
    (fun _ _ _ ↦ by refine fin4_ext ?_ ?_ ?_ ?_ <;> simp <;> ring)

@[simp] private lemma solvableLie4Bracket_0 {R : Type*} [CommRing R] (u v : Fin 4 → R) :
    solvableLie4Bracket R u v 0 = 0 := by simp [solvableLie4Bracket]
@[simp] private lemma solvableLie4Bracket_1 {R : Type*} [CommRing R] (u v : Fin 4 → R) :
    solvableLie4Bracket R u v 1 = u 0 * v 1 - u 1 * v 0 := by simp [solvableLie4Bracket]
@[simp] private lemma solvableLie4Bracket_2 {R : Type*} [CommRing R] (u v : Fin 4 → R) :
    solvableLie4Bracket R u v 2 = u 2 * v 0 - u 0 * v 2 := by simp [solvableLie4Bracket]
@[simp] private lemma solvableLie4Bracket_3 {R : Type*} [CommRing R] (u v : Fin 4 → R) :
    solvableLie4Bracket R u v 3 = u 0 * v 3 - u 3 * v 0 := by simp [solvableLie4Bracket]

/-- Alternating property $[x, x] = 0$ of `solvableLie4Bracket`. -/
theorem solvableLie4Bracket_self (R : Type*) [CommRing R] (u : Fin 4 → R) :
    solvableLie4Bracket R u u = 0 := by refine fin4_ext ?_ ?_ ?_ ?_ <;> simp <;> ring

/-- Jacobi identity for `solvableLie4Bracket`. -/
theorem solvableLie4Bracket_jacobi (R : Type*) [CommRing R] (u v w : Fin 4 → R) :
    solvableLie4Bracket R u (solvableLie4Bracket R v w) +
      solvableLie4Bracket R v (solvableLie4Bracket R w u) +
      solvableLie4Bracket R w (solvableLie4Bracket R u v) = 0 := by
  refine fin4_ext ?_ ?_ ?_ ?_ <;> simp <;> ring

/-- The $4$-dimensional solvable Lie algebra over $R$ with $[e_1, e_2] = e_2$,
$[e_1, e_3] = -e_3$, $[e_1, e_4] = e_4$. -/
abbrev SolvableLie4 (R : Type*) [CommRing R] := LinearMap.BilinLie (solvableLie4Bracket R)

/-- `LieRing` instance on `SolvableLie4 R`. -/
instance instLieRingSolvableLie4 (R : Type*) [CommRing R] : LieRing (SolvableLie4 R) :=
  LinearMap.BilinLie.lieRing (solvableLie4Bracket_self R) (solvableLie4Bracket_jacobi R)

/-- `LieAlgebra` instance on `SolvableLie4 R`. -/
instance instLieAlgebraSolvableLie4 (R : Type*) [CommRing R] : LieAlgebra R (SolvableLie4 R) :=
  LinearMap.BilinLie.lieAlgebra (solvableLie4Bracket_self R) (solvableLie4Bracket_jacobi R)

/-- `FiniteDimensional` instance on `SolvableLie4 K`. -/
instance instFiniteDimensionalSolvableLie4 (K : Type*) [Field K] :
    FiniteDimensional K (SolvableLie4 K) :=
  Module.Finite.equiv (LinearMap.toBilinLie (solvableLie4Bracket K))

/-- `SolvableLie4 K` has dimension $4$ over $K$. -/
theorem finrank_solvableLie4 (K : Type*) [Field K] : Module.finrank K (SolvableLie4 K) = 4 := by
  rw [← (LinearMap.toBilinLie (solvableLie4Bracket K)).finrank_eq, Module.finrank_fin_fun]

/-- `SolvableLie4 R` is non-abelian over every nontrivial ring. -/
theorem not_isLieAbelian_solvableLie4 (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ IsLieAbelian (SolvableLie4 R) := by
  intro hab
  let e0 : SolvableLie4 R := ⟨vec4 1 0 0 0⟩
  let e1 : SolvableLie4 R := ⟨vec4 0 1 0 0⟩
  have h := LieModule.IsTrivial.trivial (L := SolvableLie4 R) (M := SolvableLie4 R) e0 e1
  have h1 : solvableLie4Bracket R (vec4 1 0 0 0) (vec4 0 1 0 0) 1 = 0 :=
    congrArg (fun x : SolvableLie4 R ↦ x.val 1) h
  simp at h1

private def solvableLie4Auto1 (R : Type*) [CommRing R] : (Fin 4 → R) ≃ₗ[R] (Fin 4 → R) where
  toFun u := vec4 (-u 1 - u 2) (u 0) (u 0 - u 3) (u 2)
  invFun w := vec4 (w 1) (-w 0 - w 3) (w 3) (w 1 - w 2)
  left_inv _ := by refine fin4_ext ?_ ?_ ?_ ?_ <;> simp
  right_inv _ := by refine fin4_ext ?_ ?_ ?_ ?_ <;> simp
  map_add' _ _ := by refine fin4_ext ?_ ?_ ?_ ?_ <;> simp <;> ring
  map_smul' _ _ := by refine fin4_ext ?_ ?_ ?_ ?_ <;> simp <;> ring

private def solvableLie4Auto2 (R : Type*) [CommRing R] : (Fin 4 → R) ≃ₗ[R] (Fin 4 → R) where
  toFun u := vec4 (-u 3) (-u 2) (u 1) (u 0)
  invFun w := vec4 (w 3) (w 2) (-w 1) (-w 0)
  left_inv _ := by refine fin4_ext ?_ ?_ ?_ ?_ <;> simp
  right_inv _ := by refine fin4_ext ?_ ?_ ?_ ?_ <;> simp
  map_add' _ _ := by refine fin4_ext ?_ ?_ ?_ ?_ <;> simp <;> ring
  map_smul' _ _ := by refine fin4_ext ?_ ?_ ?_ ?_ <;> simp

private def solvableLie4Auto3 (R : Type*) [CommRing R] : (Fin 4 → R) ≃ₗ[R] (Fin 4 → R) where
  toFun u := vec4 (u 1 - u 2) (-u 0) (u 0 - u 3) (u 2)
  invFun w := vec4 (-w 1) (w 0 + w 3) (w 3) (-w 1 - w 2)
  left_inv _ := by refine fin4_ext ?_ ?_ ?_ ?_ <;> simp
  right_inv _ := by refine fin4_ext ?_ ?_ ?_ ?_ <;> simp
  map_add' _ _ := by refine fin4_ext ?_ ?_ ?_ ?_ <;> simp <;> ring
  map_smul' _ _ := by refine fin4_ext ?_ ?_ ?_ ?_ <;> simp <;> ring

private def solvableLie4Auto (R : Type*) [CommRing R] : ZMod 3 → (Fin 4 → R) ≃ₗ[R] (Fin 4 → R)
  | 0 => solvableLie4Auto3 R
  | 1 => solvableLie4Auto1 R
  | 2 => solvableLie4Auto2 R

@[simp] private lemma solvableLie4Auto_zero {R : Type*} [CommRing R] (u : Fin 4 → R) :
    solvableLie4Auto R 0 u = vec4 (u 1 - u 2) (-u 0) (u 0 - u 3) (u 2) := rfl
@[simp] private lemma solvableLie4Auto_one {R : Type*} [CommRing R] (u : Fin 4 → R) :
    solvableLie4Auto R 1 u = vec4 (-u 1 - u 2) (u 0) (u 0 - u 3) (u 2) := rfl
@[simp] private lemma solvableLie4Auto_two {R : Type*} [CommRing R] (u : Fin 4 → R) :
    solvableLie4Auto R 2 u = vec4 (-u 3) (-u 2) (u 1) (u 0) := rfl
@[simp] private lemma solvableLie4Auto_zero_symm {R : Type*} [CommRing R] (w : Fin 4 → R) :
    (solvableLie4Auto R 0).symm w = vec4 (-w 1) (w 0 + w 3) (w 3) (-w 1 - w 2) := rfl
@[simp] private lemma solvableLie4Auto_one_symm {R : Type*} [CommRing R] (w : Fin 4 → R) :
    (solvableLie4Auto R 1).symm w = vec4 (w 1) (-w 0 - w 3) (w 3) (w 1 - w 2) := rfl
@[simp] private lemma solvableLie4Auto_two_symm {R : Type*} [CommRing R] (w : Fin 4 → R) :
    (solvableLie4Auto R 2).symm w = vec4 (w 3) (w 2) (-w 1) (-w 0) := rfl

/-- The triple of symplectic $2$-forms $(\omega_1, \omega_2, \omega_3)$ on `SolvableLie4 R`
indexed by $\mathbb{Z}_3$ (with $0 = 3$ carrying $\omega_3$). -/
def solvableLie4SympForm (R : Type*) [CommRing R] (i : ZMod 3) :
    LinearMap.BilinForm R (SolvableLie4 R) :=
  bilinOfEnd (LinearMap.ofBilinLie (solvableLie4Bracket R)) (solvableLie4Auto R i).toLinearMap

/-- Explicit formula for $\omega_1 = e_1^* \wedge e_2^* + e_1^* \wedge e_3^* + e_3^* \wedge e_4^*$
on `SolvableLie4 R`. -/
theorem solvableLie4SympForm_one_apply {R : Type*} [CommRing R] (x y : SolvableLie4 R) :
    solvableLie4SympForm R 1 x y =
      (x.val 0 * y.val 1 - x.val 1 * y.val 0) + (x.val 0 * y.val 2 - x.val 2 * y.val 0) +
        (x.val 2 * y.val 3 - x.val 3 * y.val 2) := by simp [solvableLie4SympForm, sum_fin4]; ring

/-- Explicit formula for $\omega_2 = e_1^* \wedge e_4^* + e_2^* \wedge e_3^*$ on
`SolvableLie4 R`. -/
theorem solvableLie4SympForm_two_apply {R : Type*} [CommRing R] (x y : SolvableLie4 R) :
    solvableLie4SympForm R 2 x y =
      (x.val 0 * y.val 3 - x.val 3 * y.val 0) + (x.val 1 * y.val 2 - x.val 2 * y.val 1) := by
  simp [solvableLie4SympForm, sum_fin4]; ring

/-- Explicit formula for
$\omega_3 = -e_1^* \wedge e_2^* + e_1^* \wedge e_3^* + e_3^* \wedge e_4^*$ on `SolvableLie4 R`. -/
theorem solvableLie4SympForm_three_apply {R : Type*} [CommRing R] (x y : SolvableLie4 R) :
    solvableLie4SympForm R 3 x y =
      -(x.val 0 * y.val 1 - x.val 1 * y.val 0) + (x.val 0 * y.val 2 - x.val 2 * y.val 0) +
        (x.val 2 * y.val 3 - x.val 3 * y.val 2) := by
  change solvableLie4SympForm R 0 x y = _
  simp [solvableLie4SympForm, sum_fin4]; ring

/-- Coadjoint musical equivalences $\omega_i^\natural : \mathrm{SolvableLie4}\,R \simeq_R
(\mathrm{SolvableLie4}\,R)^*$. -/
def solvableLie4SympEquiv (R : Type*) [CommRing R] (i : ZMod 3) :
    SolvableLie4 R ≃ₗ[R] Module.Dual R (SolvableLie4 R) :=
  sympEquivOfAuto (LinearMap.ofBilinLie (solvableLie4Bracket R)) (solvableLie4Auto R i)

/-- Pointwise compatibility of `solvableLie4SympEquiv` with `solvableLie4SympForm`. -/
@[simp, grind =]
theorem solvableLie4SympEquiv_apply {R : Type*} [CommRing R] (i : ZMod 3) (x y : SolvableLie4 R) :
    solvableLie4SympEquiv R i x y = solvableLie4SympForm R i x y := by
  simp [solvableLie4SympEquiv, solvableLie4SympForm]

/-- Each $\omega_i$ is a symplectic structure on `SolvableLie4 R`. -/
theorem isSymplecticStructure_solvableLie4SympForm (R : Type*) [CommRing R] (i : ZMod 3) :
    IsSymplecticStructure (solvableLie4SympForm R i) := by
  have halt : (solvableLie4SympForm R i).IsAlt := fun x ↦ by
    rcases zmod3_eq i with rfl | rfl | rfl <;> (simp [solvableLie4SympForm, sum_fin4]; ring)
  refine ⟨halt, nondegenerate_bilinOfAuto_of_isAlt _ _ halt,
    LinearMap.BilinForm.isLieTwoCocycle_iff.mpr fun x y z ↦ ?_⟩
  rcases zmod3_eq i with rfl | rfl | rfl <;> (simp [solvableLie4SympForm, sum_fin4]; ring)

/-- The triple $(\omega_1^\natural, \omega_2^\natural, \omega_3^\natural)$ on `SolvableLie4 R` is
a $(1, 1, -1)$-hyper relative differential operator over every commutative ring $R$. -/
theorem isHyperRDO_solvableLie4SympEquiv (R : Type*) [CommRing R] :
    IsHyperRDO (stdParaEps R) (solvableLie4SympEquiv R) := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · rcases zmod3_eq i with rfl | rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl stdParaEps_one
    · exact Or.inl stdParaEps_two
  · rw [solvableLie4SympEquiv, sympEquivOfAuto_toLinearMap]
    exact (isSymplecticStructure_solvableLie4SympForm R i).isRelativeDiffOp_sympFlat
  · exact nijOp_auto_sq (LinearMap.ofBilinLie (solvableLie4Bracket R)) (solvableLie4SympEquiv R)
      (solvableLie4Auto R) (fun _ _ ↦ by simp [nijOp_apply, solvableLie4SympEquiv, sympEquivOfAuto])
      (stdParaEps R)
      (fun _ ↦ by refine fin4_ext ?_ ?_ ?_ ?_ <;> simp)
      (fun _ ↦ by rw [stdParaEps_one, one_smul]; refine fin4_ext ?_ ?_ ?_ ?_ <;> simp)
      (fun _ ↦ by rw [stdParaEps_two, one_smul]; refine fin4_ext ?_ ?_ ?_ ?_ <;> simp) i

/-- Whenever $(1 : R) \neq -1$, `solvableLie4SympEquiv R` is a para-hyper relative differential
operator with standard signs $(1, 1, -1)$. -/
theorem isParaHyperRDO_solvableLie4SympEquiv {R : Type*} [CommRing R] (h1 : (1 : R) ≠ -1) :
    IsParaHyperRDO (stdParaEps R) (solvableLie4SympEquiv R) :=
  ⟨isHyperRDO_solvableLie4SympEquiv R,
    by rw [stdParaEps_one, stdParaEps_two, stdParaEps_three]; ring,
    fun hall ↦ h1 (by simpa [stdParaEps_one] using hall 1)⟩

/-- Over every commutative ring $R$, `solvableLie4SympForm R` and `solvableLie4SympEquiv R` form a
$(1, 1, -1)$-hyper symplectic structure on `SolvableLie4 R`. -/
theorem isHyperSymplecticWith_solvableLie4 (R : Type*) [CommRing R] :
    IsHyperSymplecticWith (stdParaEps R) (solvableLie4SympForm R) (solvableLie4SympEquiv R) :=
  isHyperSymplecticWith_iff.mpr
    ⟨isSymplecticStructure_solvableLie4SympForm R, solvableLie4SympEquiv_apply,
      isHyperRDO_solvableLie4SympEquiv R⟩

/-- Over every field $K$, `solvableLie4SympForm K` is a $(1, 1, -1)$-hyper symplectic structure on
`SolvableLie4 K`. -/
theorem isHyperSymplectic_solvableLie4 (K : Type*) [Field K] :
    IsHyperSymplectic (stdParaEps K) (solvableLie4SympForm K) :=
  (isHyperSymplectic_iff_with (solvableLie4SympEquiv K) solvableLie4SympEquiv_apply).mpr
    (isHyperSymplecticWith_solvableLie4 K)

/-- Non-abelian real witness for $(1, 1, -1)$-hyper symplectic and para-hyper-Kähler structures on
`SolvableLie4 ℝ`. -/
theorem solvableLie4_paraHyperKahler_witness :
    ¬ IsLieAbelian (SolvableLie4 ℝ) ∧
      IsHyperSymplectic (stdParaEps ℝ) (solvableLie4SympForm ℝ) ∧
      IsParaHyperKahlerLieStructure
        (sympMetric (stdParaEps ℝ) (solvableLie4SympEquiv ℝ))
        (-nijOp (solvableLie4SympEquiv ℝ) 1)
        (nijOp (solvableLie4SympEquiv ℝ) 2)
        (-nijOp (solvableLie4SympEquiv ℝ) 3) :=
  ⟨not_isLieAbelian_solvableLie4 ℝ, isHyperSymplectic_solvableLie4 ℝ,
    (isHyperSymplecticWith_solvableLie4 ℝ).isParaHyperKahlerLieStructure.1.1⟩

private def solvableLie4ComplexAuto3 : (Fin 4 → ℂ) ≃ₗ[ℂ] (Fin 4 → ℂ) where
  toFun u := vec4 (Complex.I * (u 1 - u 2)) (-Complex.I * u 0)
    (Complex.I * (u 0 - u 3)) (Complex.I * u 2)
  invFun w := vec4 (Complex.I * w 1) (-Complex.I * (w 0 + w 3))
    (-Complex.I * w 3) (Complex.I * (w 1 + w 2))
  left_inv _ := by refine fin4_ext ?_ ?_ ?_ ?_ <;> (simp; ring_nf; simp [Complex.I_sq])
  right_inv _ := by refine fin4_ext ?_ ?_ ?_ ?_ <;> (simp; ring_nf; simp [Complex.I_sq])
  map_add' _ _ := by refine fin4_ext ?_ ?_ ?_ ?_ <;> simp <;> ring
  map_smul' _ _ := by refine fin4_ext ?_ ?_ ?_ ?_ <;> simp <;> ring

private def solvableLie4ComplexAuto : ZMod 3 → (Fin 4 → ℂ) ≃ₗ[ℂ] (Fin 4 → ℂ)
  | 0 => solvableLie4ComplexAuto3
  | 1 => solvableLie4Auto1 ℂ
  | 2 => solvableLie4Auto2 ℂ

@[simp] private lemma solvableLie4ComplexAuto_zero (u : Fin 4 → ℂ) :
    solvableLie4ComplexAuto 0 u = vec4 (Complex.I * (u 1 - u 2)) (-Complex.I * u 0)
      (Complex.I * (u 0 - u 3)) (Complex.I * u 2) := rfl
@[simp] private lemma solvableLie4ComplexAuto_one (u : Fin 4 → ℂ) :
    solvableLie4ComplexAuto 1 u = vec4 (-u 1 - u 2) (u 0) (u 0 - u 3) (u 2) := rfl
@[simp] private lemma solvableLie4ComplexAuto_two (u : Fin 4 → ℂ) :
    solvableLie4ComplexAuto 2 u = vec4 (-u 3) (-u 2) (u 1) (u 0) := rfl
@[simp] private lemma solvableLie4ComplexAuto_zero_symm (w : Fin 4 → ℂ) :
    (solvableLie4ComplexAuto 0).symm w = vec4 (Complex.I * w 1) (-Complex.I * (w 0 + w 3))
      (-Complex.I * w 3) (Complex.I * (w 1 + w 2)) := rfl
@[simp] private lemma solvableLie4ComplexAuto_one_symm (w : Fin 4 → ℂ) :
    (solvableLie4ComplexAuto 1).symm w = vec4 (w 1) (-w 0 - w 3) (w 3) (w 1 - w 2) := rfl
@[simp] private lemma solvableLie4ComplexAuto_two_symm (w : Fin 4 → ℂ) :
    (solvableLie4ComplexAuto 2).symm w = vec4 (w 3) (w 2) (-w 1) (-w 0) := rfl

/-- Rescaled symplectic triple $(\omega_1, \omega_2, i \omega_3)$ on `SolvableLie4 ℂ`. -/
def solvableLie4ComplexSympForm (j : ZMod 3) : LinearMap.BilinForm ℂ (SolvableLie4 ℂ) :=
  bilinOfEnd (LinearMap.ofBilinLie (solvableLie4Bracket ℂ))
    (solvableLie4ComplexAuto j).toLinearMap

/-- Coadjoint musical equivalences of `solvableLie4ComplexSympForm` on `SolvableLie4 ℂ`. -/
def solvableLie4ComplexSympEquiv (j : ZMod 3) :
    SolvableLie4 ℂ ≃ₗ[ℂ] Module.Dual ℂ (SolvableLie4 ℂ) :=
  sympEquivOfAuto (LinearMap.ofBilinLie (solvableLie4Bracket ℂ)) (solvableLie4ComplexAuto j)

/-- Pointwise compatibility of `solvableLie4ComplexSympEquiv` with `solvableLie4ComplexSympForm`.
-/
@[simp, grind =]
theorem solvableLie4ComplexSympEquiv_apply (j : ZMod 3) (x y : SolvableLie4 ℂ) :
    solvableLie4ComplexSympEquiv j x y = solvableLie4ComplexSympForm j x y := by
  simp [solvableLie4ComplexSympEquiv, solvableLie4ComplexSympForm]

/-- Rescaling $\omega_3$ by $i$ on `SolvableLie4 ℂ` produces a $(-1, -1, -1)$-hyper symplectic
structure. -/
theorem isHyperSymplecticWith_solvableLie4Complex :
    IsHyperSymplecticWith (fun _ : ZMod 3 ↦ (-1 : ℂ))
      solvableLie4ComplexSympForm solvableLie4ComplexSympEquiv := by
  have halt : ∀ j : ZMod 3, (solvableLie4ComplexSympForm j).IsAlt := fun j x ↦ by
    rcases zmod3_eq j with rfl | rfl | rfl <;>
      (simp [solvableLie4ComplexSympForm, sum_fin4]; ring)
  have hsymp : ∀ j : ZMod 3, IsSymplecticStructure (solvableLie4ComplexSympForm j) := fun j ↦
    ⟨halt j, nondegenerate_bilinOfAuto_of_isAlt _ _ (halt j),
      LinearMap.BilinForm.isLieTwoCocycle_iff.mpr fun x y z ↦ by
        rcases zmod3_eq j with rfl | rfl | rfl <;>
          (simp [solvableLie4ComplexSympForm, sum_fin4]; ring)⟩
  refine isHyperSymplecticWith_iff.mpr ⟨hsymp, solvableLie4ComplexSympEquiv_apply,
    ⟨fun _ ↦ Or.inr rfl, fun j ↦ ?_, fun j ↦ ?_⟩⟩
  · rw [solvableLie4ComplexSympEquiv, sympEquivOfAuto_toLinearMap]
    exact (hsymp j).isRelativeDiffOp_sympFlat
  · exact nijOp_auto_sq (LinearMap.ofBilinLie (solvableLie4Bracket ℂ))
      solvableLie4ComplexSympEquiv solvableLie4ComplexAuto
      (fun _ _ ↦ by simp [nijOp_apply, solvableLie4ComplexSympEquiv, sympEquivOfAuto])
      (fun _ ↦ (-1 : ℂ))
      (fun _ ↦ by refine fin4_ext ?_ ?_ ?_ ?_ <;> simp)
      (fun _ ↦ by refine fin4_ext ?_ ?_ ?_ ?_ <;> (simp; ring_nf; simp [Complex.I_sq]))
      (fun _ ↦ by refine fin4_ext ?_ ?_ ?_ ?_ <;> (simp; ring_nf; simp [Complex.I_sq])) j

/-- `solvableLie4ComplexSympForm` is a $(-1, -1, -1)$-hyper symplectic structure on
`SolvableLie4 ℂ`. -/
theorem isHyperSymplectic_solvableLie4Complex :
    IsHyperSymplectic (fun _ : ZMod 3 ↦ (-1 : ℂ)) solvableLie4ComplexSympForm :=
  (isHyperSymplectic_iff_with solvableLie4ComplexSympEquiv
    solvableLie4ComplexSympEquiv_apply).mpr isHyperSymplecticWith_solvableLie4Complex

/-- Non-abelian complex witness for $(-1, -1, -1)$-hyper symplectic and hyper-Kähler structures on
`SolvableLie4 ℂ`. -/
theorem solvableLie4Complex_hyperKahler_witness :
    ¬ IsLieAbelian (SolvableLie4 ℂ) ∧
      IsHyperSymplectic (fun _ : ZMod 3 ↦ (-1 : ℂ)) solvableLie4ComplexSympForm ∧
      IsHyperKahlerLieStructure
        (sympMetric (fun _ : ZMod 3 ↦ (-1 : ℂ)) solvableLie4ComplexSympEquiv)
        (nijOp solvableLie4ComplexSympEquiv 1)
        (nijOp solvableLie4ComplexSympEquiv 2)
        (nijOp solvableLie4ComplexSympEquiv 3) :=
  ⟨not_isLieAbelian_solvableLie4 ℂ, isHyperSymplectic_solvableLie4Complex,
    isHyperSymplecticWith_solvableLie4Complex.isHyperKahlerLieStructure.1⟩

/-- On `SolvableLie4 ℝ` at $i = 1, j = 2 = i + 1$, the dual Nijenhuis operators satisfy
$S_1 \circ S_2 = -S_3 \neq \varepsilon_1 \varepsilon_2 S_3 = +S_3$. -/
theorem solvableLie4_not_literal_dualNijOp_comp_add_one :
    dualNijOp (solvableLie4SympEquiv ℝ) 1 ∘ₗ dualNijOp (solvableLie4SympEquiv ℝ) 2 ≠
      (stdParaEps ℝ 1 * stdParaEps ℝ 2) • dualNijOp (solvableLie4SympEquiv ℝ) 3 := by
  intro hbad
  have hhrdo := isHyperRDO_solvableLie4SympEquiv ℝ
  have htrue := (hhrdo.dualNijOp_comp_dualNijOp_add_one 1).1.trans
    (hhrdo.dualNijOp_comp_dualNijOp_add_one 1).2
  rw [show (1 : ZMod 3) + 1 = 2 by decide, show (1 : ZMod 3) - 1 = 3 by decide] at htrue
  have hsq := congrArg (· ∘ₗ dualNijOp (solvableLie4SympEquiv ℝ) 3) (htrue.symm.trans hbad)
  rw [LinearMap.smul_comp, LinearMap.smul_comp, hhrdo.dualNijOp_comp_self 3, smul_smul, smul_smul,
    stdParaEps_one, stdParaEps_two, stdParaEps_three] at hsq
  let ξ : Module.Dual ℝ (SolvableLie4 ℝ) := solvableLie4SympEquiv ℝ 1 ⟨vec4 0 1 0 0⟩
  have hξ := congrArg (fun f : Module.Dual ℝ (SolvableLie4 ℝ) ↦ f ⟨vec4 1 0 0 0⟩)
    (LinearMap.congr_fun hsq ξ)
  simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul] at hξ
  have hξ0 : ξ ⟨vec4 1 0 0 0⟩ = -1 := by
    simp [ξ, solvableLie4SympEquiv_apply, solvableLie4SympForm_one_apply]
  rw [hξ0] at hξ
  linarith

end SolvableLie4

/-! ### 2. Example 5.9 (`ComplexRotPreLie4`) & Section 4.1 Witness -/

section ComplexRotPreLie4

/-- Bilinear multiplication of the $4$-dimensional complex pre-Lie algebra defined by
$e_3 \cdot e_1 = e_2$ and $e_3 \cdot e_2 = -e_1$. -/
def complexRotPreLie4Mul : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) :=
  LinearMap.mk₂ ℂ (fun u v ↦ vec4 (-u 2 * v 1) (u 2 * v 0) 0 0)
    (fun _ _ _ ↦ by refine fin4_ext ?_ ?_ ?_ ?_ <;> simp <;> ring)
    (fun _ _ _ ↦ by refine fin4_ext ?_ ?_ ?_ ?_ <;> simp <;> ring)
    (fun _ _ _ ↦ by refine fin4_ext ?_ ?_ ?_ ?_ <;> simp <;> ring)
    (fun _ _ _ ↦ by refine fin4_ext ?_ ?_ ?_ ?_ <;> simp <;> ring)

@[simp] private lemma complexRotPreLie4Mul_0 (u v : Fin 4 → ℂ) :
    complexRotPreLie4Mul u v 0 = -u 2 * v 1 := by simp [complexRotPreLie4Mul]
@[simp] private lemma complexRotPreLie4Mul_1 (u v : Fin 4 → ℂ) :
    complexRotPreLie4Mul u v 1 = u 2 * v 0 := by simp [complexRotPreLie4Mul]
@[simp] private lemma complexRotPreLie4Mul_2 (u v : Fin 4 → ℂ) :
    complexRotPreLie4Mul u v 2 = 0 := by simp [complexRotPreLie4Mul]
@[simp] private lemma complexRotPreLie4Mul_3 (u v : Fin 4 → ℂ) :
    complexRotPreLie4Mul u v 3 = 0 := by simp [complexRotPreLie4Mul]

/-- `complexRotPreLie4Mul` is left-symmetric. -/
theorem isLeftSymmetric_complexRotPreLie4Mul :
    LinearMap.IsLeftSymmetric complexRotPreLie4Mul := fun _ _ _ ↦ by
  refine fin4_ext ?_ ?_ ?_ ?_ <;> simp [LinearMap.mulAssociator_apply] <;> ring

/-- The $4$-dimensional complex left pre-Lie algebra with $e_3 \cdot e_1 = e_2$,
$e_3 \cdot e_2 = -e_1$. -/
abbrev ComplexRotPreLie4 := LinearMap.BilinAlg complexRotPreLie4Mul

/-- `LeftPreLieRing` instance on `ComplexRotPreLie4`. -/
instance instLeftPreLieRingComplexRotPreLie4 : LeftPreLieRing ComplexRotPreLie4 :=
  LinearMap.BilinAlg.leftPreLieRing isLeftSymmetric_complexRotPreLie4Mul

/-- `LeftPreLieAlgebra` instance on `ComplexRotPreLie4`. -/
instance instLeftPreLieAlgebraComplexRotPreLie4 : LeftPreLieAlgebra ℂ ComplexRotPreLie4 :=
  LinearMap.BilinAlg.leftPreLieAlgebra isLeftSymmetric_complexRotPreLie4Mul

/-- `FiniteDimensional` instance on `ComplexRotPreLie4`. -/
instance instFiniteDimensionalComplexRotPreLie4 : FiniteDimensional ℂ ComplexRotPreLie4 :=
  Module.Finite.equiv (LinearMap.toBilinAlg complexRotPreLie4Mul)

/-- `ComplexRotPreLie4` has dimension $4$ over $\mathbb{C}$. -/
theorem finrank_complexRotPreLie4 : Module.finrank ℂ ComplexRotPreLie4 = 4 := by
  rw [← (LinearMap.toBilinAlg complexRotPreLie4Mul).finrank_eq, Module.finrank_fin_fun]

/-- `ComplexRotPreLie4` has non-abelian sub-adjacent Lie algebra. -/
theorem not_isLieAbelian_complexRotPreLie4 : ¬ IsLieAbelian ComplexRotPreLie4 := by
  intro hab
  let e2 : ComplexRotPreLie4 := ⟨vec4 0 0 1 0⟩
  let e0 : ComplexRotPreLie4 := ⟨vec4 1 0 0 0⟩
  have h := LieModule.IsTrivial.trivial (L := ComplexRotPreLie4) (M := ComplexRotPreLie4) e2 e0
  have hbr : ⁅e2, e0⁆ = e2 * e0 - e0 * e2 := rfl
  rw [hbr] at h
  have h1 := congrArg (fun x : ComplexRotPreLie4 ↦ x.val 1) h
  simp [e2, e0] at h1

private def complexRotPreLie4Auto1 : (Fin 4 → ℂ) ≃ₗ[ℂ] (Fin 4 → ℂ) where
  toFun u := vec4 (u 0) (u 1) (2 * u 2 + u 3) (u 2)
  invFun w := vec4 (w 0) (w 1) (w 3) (w 2 - 2 * w 3)
  left_inv _ := by refine fin4_ext ?_ ?_ ?_ ?_ <;> simp
  right_inv _ := by refine fin4_ext ?_ ?_ ?_ ?_ <;> simp
  map_add' _ _ := by refine fin4_ext ?_ ?_ ?_ ?_ <;> simp; ring
  map_smul' _ _ := by refine fin4_ext ?_ ?_ ?_ ?_ <;> simp; ring

private def complexRotPreLie4Auto2 : (Fin 4 → ℂ) ≃ₗ[ℂ] (Fin 4 → ℂ) where
  toFun u := vec4 (-u 0) (-u 1) (2 * u 2 + u 3) (u 2 + u 3)
  invFun w := vec4 (-w 0) (-w 1) (w 2 - w 3) (2 * w 3 - w 2)
  left_inv _ := by refine fin4_ext ?_ ?_ ?_ ?_ <;> simp <;> ring
  right_inv _ := by refine fin4_ext ?_ ?_ ?_ ?_ <;> simp <;> ring
  map_add' _ _ := by refine fin4_ext ?_ ?_ ?_ ?_ <;> simp <;> ring
  map_smul' _ _ := by refine fin4_ext ?_ ?_ ?_ ?_ <;> simp <;> ring

private def complexRotPreLie4Auto3 : (Fin 4 → ℂ) ≃ₗ[ℂ] (Fin 4 → ℂ) where
  toFun u := vec4 (Complex.I * u 0) (Complex.I * u 1)
    (Complex.I * (2 * u 2 + u 3)) (Complex.I * (u 2 + u 3))
  invFun w := vec4 (-Complex.I * w 0) (-Complex.I * w 1)
    (-Complex.I * (w 2 - w 3)) (-Complex.I * (2 * w 3 - w 2))
  left_inv _ := by refine fin4_ext ?_ ?_ ?_ ?_ <;> (simp; ring_nf; simp [Complex.I_sq])
  right_inv _ := by refine fin4_ext ?_ ?_ ?_ ?_ <;> (simp; ring_nf; simp [Complex.I_sq])
  map_add' _ _ := by refine fin4_ext ?_ ?_ ?_ ?_ <;> simp <;> ring
  map_smul' _ _ := by refine fin4_ext ?_ ?_ ?_ ?_ <;> simp <;> ring

private def complexRotPreLie4Auto : ZMod 3 → (Fin 4 → ℂ) ≃ₗ[ℂ] (Fin 4 → ℂ)
  | 0 => complexRotPreLie4Auto3
  | 1 => complexRotPreLie4Auto1
  | 2 => complexRotPreLie4Auto2

@[simp] private lemma complexRotPreLie4Auto_zero (u : Fin 4 → ℂ) :
    complexRotPreLie4Auto 0 u = vec4 (Complex.I * u 0) (Complex.I * u 1)
      (Complex.I * (2 * u 2 + u 3)) (Complex.I * (u 2 + u 3)) := rfl
@[simp] private lemma complexRotPreLie4Auto_one (u : Fin 4 → ℂ) :
    complexRotPreLie4Auto 1 u = vec4 (u 0) (u 1) (2 * u 2 + u 3) (u 2) := rfl
@[simp] private lemma complexRotPreLie4Auto_two (u : Fin 4 → ℂ) :
    complexRotPreLie4Auto 2 u = vec4 (-u 0) (-u 1) (2 * u 2 + u 3) (u 2 + u 3) := rfl
@[simp] private lemma complexRotPreLie4Auto_zero_symm (w : Fin 4 → ℂ) :
    (complexRotPreLie4Auto 0).symm w = vec4 (-Complex.I * w 0) (-Complex.I * w 1)
      (-Complex.I * (w 2 - w 3)) (-Complex.I * (2 * w 3 - w 2)) := rfl
@[simp] private lemma complexRotPreLie4Auto_one_symm (w : Fin 4 → ℂ) :
    (complexRotPreLie4Auto 1).symm w = vec4 (w 0) (w 1) (w 3) (w 2 - 2 * w 3) := rfl
@[simp] private lemma complexRotPreLie4Auto_two_symm (w : Fin 4 → ℂ) :
    (complexRotPreLie4Auto 2).symm w = vec4 (-w 0) (-w 1) (w 2 - w 3) (2 * w 3 - w 2) := rfl

/-- Sign tuple $\varepsilon = (-1, -1, 1)$ on $\mathbb{Z}_3$ (where $3 = 0$ carries $+1$). -/
def complexRotPreLie4Eps : ZMod 3 → ℂ := fun i ↦ if i = 0 then 1 else -1

/-- Unapplied definitional unfolding of `complexRotPreLie4Eps`. -/
theorem complexRotPreLie4Eps_def :
    complexRotPreLie4Eps = fun i : ZMod 3 ↦ if i = 0 then (1 : ℂ) else -1 := by rfl

/-- Pointwise evaluation of `complexRotPreLie4Eps`. -/
@[simp, grind =]
theorem complexRotPreLie4Eps_apply (i : ZMod 3) :
    complexRotPreLie4Eps i = if i = 0 then 1 else -1 := by rfl

/-- The triple of symmetric bilinear forms $(\mathscr{B}_1, \mathscr{B}_2, \mathscr{B}_3)$ on
`ComplexRotPreLie4`. -/
def complexRotPreLie4HessForm (i : ZMod 3) : LinearMap.BilinForm ℂ ComplexRotPreLie4 :=
  bilinOfEnd (LinearMap.ofBilinAlg complexRotPreLie4Mul) (complexRotPreLie4Auto i).toLinearMap

/-- Coregular musical equivalences $\mathscr{B}_i^\natural :
\mathrm{ComplexRotPreLie4} \simeq_{\mathbb{C}}
\mathrm{CoregularDual}\,\mathbb{C}\,\mathrm{ComplexRotPreLie4}$. -/
def complexRotPreLie4HessEquiv (i : ZMod 3) :
    ComplexRotPreLie4 ≃ₗ[ℂ] CoregularDual ℂ ComplexRotPreLie4 :=
  hessEquivOfAuto (LinearMap.ofBilinAlg complexRotPreLie4Mul) (complexRotPreLie4Auto i)

/-- Pointwise compatibility of `complexRotPreLie4HessEquiv` with `complexRotPreLie4HessForm`. -/
@[simp, grind =]
theorem complexRotPreLie4HessEquiv_toDual_apply (i : ZMod 3) (x y : ComplexRotPreLie4) :
    (complexRotPreLie4HessEquiv i x).toDual y = complexRotPreLie4HessForm i x y := by
  simp [complexRotPreLie4HessEquiv, complexRotPreLie4HessForm]

/-- Each $\mathscr{B}_i$ is a Hessian structure on `ComplexRotPreLie4`. -/
theorem isHessianStructure_complexRotPreLie4HessForm (i : ZMod 3) :
    IsHessianStructure (complexRotPreLie4HessForm i) := by
  have hsymm : (complexRotPreLie4HessForm i).IsSymm := ⟨fun x y ↦ by
    rcases zmod3_eq i with rfl | rfl | rfl <;> (simp [complexRotPreLie4HessForm, sum_fin4]; ring)⟩
  refine ⟨hsymm, nondegenerate_bilinOfAuto_of_isSymm _ _ hsymm, fun x y z ↦ ?_⟩
  rcases zmod3_eq i with rfl | rfl | rfl <;> (simp [complexRotPreLie4HessForm, sum_fin4]; ring)

/-- The triple $(\mathscr{B}_1^\natural, \mathscr{B}_2^\natural, \mathscr{B}_3^\natural)$ on
`ComplexRotPreLie4` is a $(-1, -1, 1)$-hyper relative differential operator. -/
theorem isHyperRDO_complexRotPreLie4HessEquiv :
    IsHyperRDO complexRotPreLie4Eps complexRotPreLie4HessEquiv := by
  have he0 : complexRotPreLie4Eps 0 = 1 := by
    rw [complexRotPreLie4Eps_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  have he1 : complexRotPreLie4Eps 1 = -1 := by
    rw [complexRotPreLie4Eps_apply, ite_eq_right_iff.mpr (by decide)]
  have he2 : complexRotPreLie4Eps 2 = -1 := by
    rw [complexRotPreLie4Eps_apply, ite_eq_right_iff.mpr (by decide)]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · rcases zmod3_eq i with rfl | rfl | rfl
    · exact Or.inl he0
    · exact Or.inr he1
    · exact Or.inr he2
  · have hhess := isHessianStructure_complexRotPreLie4HessForm i
    rw [complexRotPreLie4HessEquiv, hessEquivOfAuto_toLinearMap]
    exact (isHessianStructure_iff_isRelativeDiffOp hhess.1 hhess.2.1).mp hhess
  · exact nijOp_auto_sq (LinearMap.ofBilinAlg complexRotPreLie4Mul)
      complexRotPreLie4HessEquiv complexRotPreLie4Auto
      (fun _ _ ↦ by
        simp [nijOp_apply, complexRotPreLie4HessEquiv, hessEquivOfAuto, sympEquivOfAuto])
      complexRotPreLie4Eps
      (fun _ ↦ by rw [he0, one_smul]; refine fin4_ext ?_ ?_ ?_ ?_ <;> simp; ring)
      (fun _ ↦ by rw [he1]; refine fin4_ext ?_ ?_ ?_ ?_ <;> (simp; ring_nf; simp [Complex.I_sq]))
      (fun _ ↦ by rw [he2]; refine fin4_ext ?_ ?_ ?_ ?_ <;> (simp; ring_nf; simp [Complex.I_sq])) i

/-- `complexRotPreLie4HessForm` and `complexRotPreLie4HessEquiv` form a $(-1, -1, 1)$-hyper
Hessian structure on `ComplexRotPreLie4`. -/
theorem isHyperHessianWith_complexRotPreLie4 :
    IsHyperHessianWith complexRotPreLie4Eps
      complexRotPreLie4HessForm complexRotPreLie4HessEquiv :=
  isHyperHessianWith_iff.mpr
    ⟨isHessianStructure_complexRotPreLie4HessForm, complexRotPreLie4HessEquiv_toDual_apply,
      isHyperRDO_complexRotPreLie4HessEquiv⟩

/-- `complexRotPreLie4HessForm` is a $(-1, -1, 1)$-hyper Hessian structure on
`ComplexRotPreLie4`. -/
theorem isHyperHessian_complexRotPreLie4 :
    IsHyperHessian complexRotPreLie4Eps complexRotPreLie4HessForm :=
  isHyperHessian_iff_exists_isHyperHessianWith.mpr
    ⟨complexRotPreLie4HessEquiv, isHyperHessianWith_complexRotPreLie4⟩

/-- Non-abelian witness for $\varepsilon$-hyper relative differential operators with sign product
$\varepsilon_1 \varepsilon_2 \varepsilon_3 = 1$: `ComplexRotPreLie4` is non-abelian and
`complexRotPreLie4HessEquiv` induces DN-structures, KN-structures, and compatible
$\mathcal{O}$-operators via `hFlat` and `hFlatInv`. -/
theorem complexRotPreLie4_prod_one_witness :
    ¬ IsLieAbelian ComplexRotPreLie4 ∧
      complexRotPreLie4Eps 1 * complexRotPreLie4Eps 2 * complexRotPreLie4Eps 3 = 1 ∧
      IsHyperHessian complexRotPreLie4Eps complexRotPreLie4HessForm ∧
      IsRelativeDiffOp (hFlat complexRotPreLie4Eps complexRotPreLie4HessEquiv) ∧
      (∀ i : ZMod 3,
        IsDNStructure (complexRotPreLie4HessEquiv i).toLinearMap
          (nijOp complexRotPreLie4HessEquiv i)) ∧
      (∀ i : ZMod 3,
        IsKNStructure (hFlatInv complexRotPreLie4Eps complexRotPreLie4HessEquiv)
          (dualNijOp complexRotPreLie4HessEquiv i)
          (nijOp complexRotPreLie4HessEquiv i)) ∧
      (∀ i : ZMod 3,
        AreCompatibleOOperators (complexRotPreLie4HessEquiv i).symm.toLinearMap
          (hFlatInv complexRotPreLie4Eps complexRotPreLie4HessEquiv)) := by
  have hprod : complexRotPreLie4Eps 1 * complexRotPreLie4Eps 2 * complexRotPreLie4Eps 3 = 1 := by
    have h1 : complexRotPreLie4Eps 1 = -1 := by
      rw [complexRotPreLie4Eps_apply, ite_eq_right_iff.mpr (by decide)]
    have h2 : complexRotPreLie4Eps 2 = -1 := by
      rw [complexRotPreLie4Eps_apply, ite_eq_right_iff.mpr (by decide)]
    have h3 : complexRotPreLie4Eps 3 = 1 := by
      rw [complexRotPreLie4Eps_apply, show (3 : ZMod 3) = 0 by decide,
        ite_eq_left_iff.mpr (fun hc ↦ absurd rfl hc)]
    rw [h1, h2, h3]; ring
  have hreg : IsSMulRegular (CoregularDual ℂ ComplexRotPreLie4) (2 : ℕ) := fun ξ η h ↦ by
    have h' : (2 : ℂ) • ξ = (2 : ℂ) • η := by
      simpa only [← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_ofNat] using h
    exact smul_right_injective (CoregularDual ℂ ComplexRotPreLie4) (two_ne_zero : (2 : ℂ) ≠ 0) h'
  have h := isHyperRDO_complexRotPreLie4HessEquiv
  exact ⟨not_isLieAbelian_complexRotPreLie4, hprod, isHyperHessian_complexRotPreLie4,
    h.isRelativeDiffOp_hFlat_of_prod_eq_one hprod hreg,
    h.isDNStructure_self_of_prod_eq_one hprod hreg,
    h.isKNStructure_hFlatInv_of_prod_eq_one hprod hreg,
    h.areCompatible_inv_hFlatInv_of_prod_eq_one hprod hreg⟩

end ComplexRotPreLie4

/-! ### 3. Example 5.11 (`NilpotentSympLie4`) -/

section NilpotentSympLie4

/-- Lie bracket of the $4$-dimensional $2$-step nilpotent Lie algebra with $[e_1, e_2] = e_3$. -/
def nilpotentSympLie4Bracket (R : Type*) [CommRing R] :
    (Fin 4 → R) →ₗ[R] (Fin 4 → R) →ₗ[R] (Fin 4 → R) :=
  LinearMap.mk₂ R (fun u v ↦ vec4 0 0 (u 0 * v 1 - u 1 * v 0) 0)
    (fun _ _ _ ↦ by refine fin4_ext ?_ ?_ ?_ ?_ <;> simp; ring)
    (fun _ _ _ ↦ by refine fin4_ext ?_ ?_ ?_ ?_ <;> simp; ring)
    (fun _ _ _ ↦ by refine fin4_ext ?_ ?_ ?_ ?_ <;> simp; ring)
    (fun _ _ _ ↦ by refine fin4_ext ?_ ?_ ?_ ?_ <;> simp; ring)

@[simp] private lemma nilpotentSympLie4Bracket_0 {R : Type*} [CommRing R] (u v : Fin 4 → R) :
    nilpotentSympLie4Bracket R u v 0 = 0 := by simp [nilpotentSympLie4Bracket]
@[simp] private lemma nilpotentSympLie4Bracket_1 {R : Type*} [CommRing R] (u v : Fin 4 → R) :
    nilpotentSympLie4Bracket R u v 1 = 0 := by simp [nilpotentSympLie4Bracket]
@[simp] private lemma nilpotentSympLie4Bracket_2 {R : Type*} [CommRing R] (u v : Fin 4 → R) :
    nilpotentSympLie4Bracket R u v 2 = u 0 * v 1 - u 1 * v 0 := by simp [nilpotentSympLie4Bracket]
@[simp] private lemma nilpotentSympLie4Bracket_3 {R : Type*} [CommRing R] (u v : Fin 4 → R) :
    nilpotentSympLie4Bracket R u v 3 = 0 := by simp [nilpotentSympLie4Bracket]

/-- Alternating property $[x, x] = 0$ of `nilpotentSympLie4Bracket`. -/
theorem nilpotentSympLie4Bracket_self (R : Type*) [CommRing R] (u : Fin 4 → R) :
    nilpotentSympLie4Bracket R u u = 0 := by refine fin4_ext ?_ ?_ ?_ ?_ <;> simp; ring

/-- Jacobi identity for `nilpotentSympLie4Bracket`. -/
theorem nilpotentSympLie4Bracket_jacobi (R : Type*) [CommRing R] (u v w : Fin 4 → R) :
    nilpotentSympLie4Bracket R u (nilpotentSympLie4Bracket R v w) +
      nilpotentSympLie4Bracket R v (nilpotentSympLie4Bracket R w u) +
      nilpotentSympLie4Bracket R w (nilpotentSympLie4Bracket R u v) = 0 := by
  refine fin4_ext ?_ ?_ ?_ ?_ <;> simp

/-- The $4$-dimensional $2$-step nilpotent Lie algebra over $R$ with $[e_1, e_2] = e_3$. -/
abbrev NilpotentSympLie4 (R : Type*) [CommRing R] := LinearMap.BilinLie (nilpotentSympLie4Bracket R)

/-- `LieRing` instance on `NilpotentSympLie4 R`. -/
instance instLieRingNilpotentSympLie4 (R : Type*) [CommRing R] : LieRing (NilpotentSympLie4 R) :=
  LinearMap.BilinLie.lieRing (nilpotentSympLie4Bracket_self R) (nilpotentSympLie4Bracket_jacobi R)

/-- `LieAlgebra` instance on `NilpotentSympLie4 R`. -/
instance instLieAlgebraNilpotentSympLie4 (R : Type*) [CommRing R] :
    LieAlgebra R (NilpotentSympLie4 R) :=
  LinearMap.BilinLie.lieAlgebra
    (nilpotentSympLie4Bracket_self R) (nilpotentSympLie4Bracket_jacobi R)

/-- `FiniteDimensional` instance on `NilpotentSympLie4 K`. -/
instance instFiniteDimensionalNilpotentSympLie4 (K : Type*) [Field K] :
    FiniteDimensional K (NilpotentSympLie4 K) :=
  Module.Finite.equiv (LinearMap.toBilinLie (nilpotentSympLie4Bracket K))

/-- `NilpotentSympLie4 K` has dimension $4$ over $K$. -/
theorem finrank_nilpotentSympLie4 (K : Type*) [Field K] :
    Module.finrank K (NilpotentSympLie4 K) = 4 := by
  rw [← (LinearMap.toBilinLie (nilpotentSympLie4Bracket K)).finrank_eq, Module.finrank_fin_fun]

/-- `NilpotentSympLie4 R` is non-abelian over every nontrivial ring. -/
theorem not_isLieAbelian_nilpotentSympLie4 (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ IsLieAbelian (NilpotentSympLie4 R) := by
  intro hab
  let e0 : NilpotentSympLie4 R := ⟨vec4 1 0 0 0⟩
  let e1 : NilpotentSympLie4 R := ⟨vec4 0 1 0 0⟩
  have h := LieModule.IsTrivial.trivial (L := NilpotentSympLie4 R) (M := NilpotentSympLie4 R) e0 e1
  have h2 : nilpotentSympLie4Bracket R (vec4 1 0 0 0) (vec4 0 1 0 0) 2 = 0 :=
    congrArg (fun x : NilpotentSympLie4 R ↦ x.val 2) h
  simp at h2

private def nilpotentSympLie4Auto (R : Type*) [CommRing R] : (Fin 4 → R) ≃ₗ[R] (Fin 4 → R) where
  toFun u := vec4 (u 3) (-u 2) (u 1) (-u 0)
  invFun w := vec4 (-w 3) (w 2) (-w 1) (w 0)
  left_inv _ := by refine fin4_ext ?_ ?_ ?_ ?_ <;> simp
  right_inv _ := by refine fin4_ext ?_ ?_ ?_ ?_ <;> simp
  map_add' _ _ := by refine fin4_ext ?_ ?_ ?_ ?_ <;> simp <;> ring
  map_smul' _ _ := by refine fin4_ext ?_ ?_ ?_ ?_ <;> simp

/-- Symplectic $2$-form $\omega = e_2^* \wedge e_3^* - e_1^* \wedge e_4^*$ on
`NilpotentSympLie4 R`. -/
def nilpotentSympLie4SympForm (R : Type*) [CommRing R] :
    LinearMap.BilinForm R (NilpotentSympLie4 R) :=
  bilinOfEnd (LinearMap.ofBilinLie (nilpotentSympLie4Bracket R))
    (nilpotentSympLie4Auto R).toLinearMap

/-- Explicit coordinate formula for `nilpotentSympLie4SympForm`. -/
theorem nilpotentSympLie4SympForm_apply_eq {R : Type*} [CommRing R] (x y : NilpotentSympLie4 R) :
    nilpotentSympLie4SympForm R x y =
      (x.val 1 * y.val 2 - x.val 2 * y.val 1) - (x.val 0 * y.val 3 - x.val 3 * y.val 0) := by
  simp only [nilpotentSympLie4SympForm, bilinOfEnd_apply, LinearMap.ofBilinLie_apply,
    nilpotentSympLie4Auto, LinearMap.coe_mk, AddHom.coe_mk, sum_fin4, vec4_0, vec4_1, vec4_2,
    vec4_3]
  ring

/-- Complex structure $I$ on `NilpotentSympLie4 R` defined by $I(e_1) = -e_2$, $I(e_2) = e_1$,
$I(e_3) = -e_4$, $I(e_4) = e_3$. -/
def nilpotentSympLie4ComplexOp (R : Type*) [CommRing R] : Module.End R (NilpotentSympLie4 R) where
  toFun x := ⟨vec4 (x.val 1) (-x.val 0) (x.val 3) (-x.val 2)⟩
  map_add' _ _ := by ext k; fin_cases k <;> simp <;> ring
  map_smul' _ _ := by ext k; fin_cases k <;> simp

@[simp] private lemma nilpotentSympLie4ComplexOp_val {R : Type*} [CommRing R]
    (x : NilpotentSympLie4 R) :
    (nilpotentSympLie4ComplexOp R x).val = vec4 (x.val 1) (-x.val 0) (x.val 3) (-x.val 2) := rfl

/-- On `NilpotentSympLie4 R`, `nilpotentSympLie4SympForm R` is a symplectic structure and
`(nilpotentSympLie4SympForm R, nilpotentSympLie4ComplexOp R)` is an anti-Hermitian structure. -/
theorem nilpotentSympLie4_antiHermitian_properties (R : Type*) [CommRing R] :
    IsSymplecticStructure (nilpotentSympLie4SympForm R) ∧
      IsAntiHermitianLieStructure (nilpotentSympLie4SympForm R) (nilpotentSympLie4ComplexOp R) := by
  have halt : (nilpotentSympLie4SympForm R).IsAlt := fun x ↦ by
    rw [nilpotentSympLie4SympForm_apply_eq]; ring
  have hnd := nondegenerate_bilinOfAuto_of_isAlt _ _ halt
  have hsymp : IsSymplecticStructure (nilpotentSympLie4SympForm R) :=
    ⟨halt, hnd, LinearMap.BilinForm.isLieTwoCocycle_iff.mpr fun x y z ↦ by
      simp only [nilpotentSympLie4SympForm_apply_eq, LinearMap.BilinLie.lie_val,
        nilpotentSympLie4Bracket_0, nilpotentSympLie4Bracket_1, nilpotentSympLie4Bracket_2,
        nilpotentSympLie4Bracket_3]; ring⟩
  have hsq : nilpotentSympLie4ComplexOp R ∘ₗ nilpotentSympLie4ComplexOp R = -LinearMap.id := by
    refine LinearMap.ext fun x ↦ ?_
    ext k; fin_cases k <;> simp
  have hnij : IsNijenhuisOp (nilpotentSympLie4ComplexOp R) := by
    rw [isNijenhuisOp_iff]
    intro x y
    ext1; refine fin4_ext ?_ ?_ ?_ ?_ <;> simp; ring
  refine ⟨hsymp, isAntiHermitianLieStructure_iff.mpr ⟨halt, hnd, ⟨hsq, hnij⟩, fun x y ↦ ?_⟩⟩
  simp only [nilpotentSympLie4SympForm_apply_eq, nilpotentSympLie4ComplexOp_val, vec4_0, vec4_1,
    vec4_2, vec4_3]
  ring

/-- `(nilpotentSympLie4SympForm R, nilpotentSympLie4ComplexOp R)` is an anti-Hermitian structure on
`NilpotentSympLie4 R`. -/
theorem isAntiHermitianLieStructure_nilpotentSympLie4 (R : Type*) [CommRing R] :
    IsAntiHermitianLieStructure (nilpotentSympLie4SympForm R) (nilpotentSympLie4ComplexOp R) :=
  (nilpotentSympLie4_antiHermitian_properties R).2

end NilpotentSympLie4

/-! ### 4. Six-Dimensional Non-Abelian Quadratic Lie Algebra Witness (`FreeNilpotentLie6`) -/

section FreeNilpotentLie6

/-- Lie bracket of the $6$-dimensional free $2$-step nilpotent Lie algebra $\mathfrak{f}_{3,2}$ on
$3$ generators defined by $[e_0, e_1] = e_5$, $[e_1, e_2] = e_3$, $[e_2, e_0] = e_4$. -/
def freeNilpotentLie6Bracket (R : Type*) [CommRing R] :
    (Fin 6 → R) →ₗ[R] (Fin 6 → R) →ₗ[R] (Fin 6 → R) :=
  LinearMap.mk₂ R
    (fun u v ↦ vec6 0 0 0
      (u 1 * v 2 - u 2 * v 1) (u 2 * v 0 - u 0 * v 2) (u 0 * v 1 - u 1 * v 0))
    (fun _ _ _ ↦ by refine fin6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp <;> ring)
    (fun _ _ _ ↦ by refine fin6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp <;> ring)
    (fun _ _ _ ↦ by refine fin6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp <;> ring)
    (fun _ _ _ ↦ by refine fin6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp <;> ring)

@[simp] private lemma freeNilpotentLie6Bracket_0 {R : Type*} [CommRing R] (u v : Fin 6 → R) :
    freeNilpotentLie6Bracket R u v 0 = 0 := by simp [freeNilpotentLie6Bracket]
@[simp] private lemma freeNilpotentLie6Bracket_1 {R : Type*} [CommRing R] (u v : Fin 6 → R) :
    freeNilpotentLie6Bracket R u v 1 = 0 := by simp [freeNilpotentLie6Bracket]
@[simp] private lemma freeNilpotentLie6Bracket_2 {R : Type*} [CommRing R] (u v : Fin 6 → R) :
    freeNilpotentLie6Bracket R u v 2 = 0 := by simp [freeNilpotentLie6Bracket]
@[simp] private lemma freeNilpotentLie6Bracket_3 {R : Type*} [CommRing R] (u v : Fin 6 → R) :
    freeNilpotentLie6Bracket R u v 3 = u 1 * v 2 - u 2 * v 1 := by simp [freeNilpotentLie6Bracket]
@[simp] private lemma freeNilpotentLie6Bracket_4 {R : Type*} [CommRing R] (u v : Fin 6 → R) :
    freeNilpotentLie6Bracket R u v 4 = u 2 * v 0 - u 0 * v 2 := by simp [freeNilpotentLie6Bracket]
@[simp] private lemma freeNilpotentLie6Bracket_5 {R : Type*} [CommRing R] (u v : Fin 6 → R) :
    freeNilpotentLie6Bracket R u v 5 = u 0 * v 1 - u 1 * v 0 := by simp [freeNilpotentLie6Bracket]

/-- Alternating property $[x, x] = 0$ of `freeNilpotentLie6Bracket`. -/
theorem freeNilpotentLie6Bracket_self (R : Type*) [CommRing R] (u : Fin 6 → R) :
    freeNilpotentLie6Bracket R u u = 0 := by refine fin6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp <;> ring

/-- Jacobi identity for `freeNilpotentLie6Bracket`. -/
theorem freeNilpotentLie6Bracket_jacobi (R : Type*) [CommRing R] (u v w : Fin 6 → R) :
    freeNilpotentLie6Bracket R u (freeNilpotentLie6Bracket R v w) +
      freeNilpotentLie6Bracket R v (freeNilpotentLie6Bracket R w u) +
      freeNilpotentLie6Bracket R w (freeNilpotentLie6Bracket R u v) = 0 := by
  refine fin6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp

/-- The $6$-dimensional free $2$-step nilpotent Lie algebra $\mathfrak{f}_{3,2}$ over $R$. -/
abbrev FreeNilpotentLie6 (R : Type*) [CommRing R] := LinearMap.BilinLie (freeNilpotentLie6Bracket R)

/-- `LieRing` instance on `FreeNilpotentLie6 R`. -/
instance instLieRingFreeNilpotentLie6 (R : Type*) [CommRing R] : LieRing (FreeNilpotentLie6 R) :=
  LinearMap.BilinLie.lieRing (freeNilpotentLie6Bracket_self R) (freeNilpotentLie6Bracket_jacobi R)

/-- `LieAlgebra` instance on `FreeNilpotentLie6 R`. -/
instance instLieAlgebraFreeNilpotentLie6 (R : Type*) [CommRing R] :
    LieAlgebra R (FreeNilpotentLie6 R) :=
  LinearMap.BilinLie.lieAlgebra
    (freeNilpotentLie6Bracket_self R) (freeNilpotentLie6Bracket_jacobi R)

/-- `FiniteDimensional` instance on `FreeNilpotentLie6 K`. -/
instance instFiniteDimensionalFreeNilpotentLie6 (K : Type*) [Field K] :
    FiniteDimensional K (FreeNilpotentLie6 K) :=
  Module.Finite.equiv (LinearMap.toBilinLie (freeNilpotentLie6Bracket K))

/-- `FreeNilpotentLie6 K` has dimension $6$ over $K$. -/
theorem finrank_freeNilpotentLie6 (K : Type*) [Field K] :
    Module.finrank K (FreeNilpotentLie6 K) = 6 := by
  rw [← (LinearMap.toBilinLie (freeNilpotentLie6Bracket K)).finrank_eq, Module.finrank_fin_fun]

/-- `FreeNilpotentLie6 R` is non-abelian over every nontrivial ring. -/
theorem not_isLieAbelian_freeNilpotentLie6 (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ IsLieAbelian (FreeNilpotentLie6 R) := by
  intro hab
  let e0 : FreeNilpotentLie6 R := ⟨vec6 1 0 0 0 0 0⟩
  let e1 : FreeNilpotentLie6 R := ⟨vec6 0 1 0 0 0 0⟩
  have h := LieModule.IsTrivial.trivial (L := FreeNilpotentLie6 R) (M := FreeNilpotentLie6 R) e0 e1
  have h5 : freeNilpotentLie6Bracket R (vec6 1 0 0 0 0 0) (vec6 0 1 0 0 0 0) 5 = 0 :=
    congrArg (fun x : FreeNilpotentLie6 R ↦ x.val 5) h
  simp at h5

private def freeNilpotentLie6QuadAuto (R : Type*) [CommRing R] :
    (Fin 6 → R) ≃ₗ[R] (Fin 6 → R) where
  toFun u := vec6 (u 3) (u 4) (u 5) (u 0) (u 1) (u 2)
  invFun w := vec6 (w 3) (w 4) (w 5) (w 0) (w 1) (w 2)
  left_inv _ := by refine fin6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp
  right_inv _ := by refine fin6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp
  map_add' _ _ := by refine fin6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp
  map_smul' _ _ := by refine fin6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp

/-- Split symmetric $\mathrm{ad}$-invariant bilinear form
$B(x, y) = x_0 y_3 + x_1 y_4 + x_2 y_5 + x_3 y_0 + x_4 y_1 + x_5 y_2$ on `FreeNilpotentLie6 R`. -/
def freeNilpotentLie6QuadForm (R : Type*) [CommRing R] :
    LinearMap.BilinForm R (FreeNilpotentLie6 R) :=
  bilinOfEnd (LinearMap.ofBilinLie (freeNilpotentLie6Bracket R))
    (freeNilpotentLie6QuadAuto R).toLinearMap

/-- Explicit coordinate formula for `freeNilpotentLie6QuadForm`. -/
theorem freeNilpotentLie6QuadForm_apply_eq {R : Type*} [CommRing R]
    (x y : FreeNilpotentLie6 R) :
    freeNilpotentLie6QuadForm R x y =
      x.val 0 * y.val 3 + x.val 1 * y.val 4 + x.val 2 * y.val 5 +
        x.val 3 * y.val 0 + x.val 4 * y.val 1 + x.val 5 * y.val 2 := by
  simp only [freeNilpotentLie6QuadForm, bilinOfEnd_apply, LinearMap.ofBilinLie_apply,
    freeNilpotentLie6QuadAuto, LinearMap.coe_mk, AddHom.coe_mk, sum_fin6, vec6_0, vec6_1, vec6_2,
    vec6_3, vec6_4, vec6_5]
  ring

/-- `freeNilpotentLie6QuadForm R` is symmetric, nondegenerate, and $\mathrm{ad}$-invariant on
`FreeNilpotentLie6 R`. -/
theorem freeNilpotentLie6QuadForm_properties (R : Type*) [CommRing R] :
    (freeNilpotentLie6QuadForm R).IsSymm ∧
      (freeNilpotentLie6QuadForm R).Nondegenerate ∧
      (freeNilpotentLie6QuadForm R).lieInvariant (FreeNilpotentLie6 R) := by
  have hsymm : (freeNilpotentLie6QuadForm R).IsSymm := ⟨fun x y ↦ by
    simp only [freeNilpotentLie6QuadForm_apply_eq]; ring⟩
  refine ⟨hsymm, nondegenerate_bilinOfAuto_of_isSymm _ _ hsymm, fun x y z ↦ ?_⟩
  simp only [freeNilpotentLie6QuadForm_apply_eq, LinearMap.BilinLie.lie_val,
    freeNilpotentLie6Bracket_0, freeNilpotentLie6Bracket_1, freeNilpotentLie6Bracket_2,
    freeNilpotentLie6Bracket_3, freeNilpotentLie6Bracket_4, freeNilpotentLie6Bracket_5]
  ring

private def freeNilpotentLie6DerVec1 (R : Type*) [CommRing R] :
    (Fin 6 → R) ≃ₗ[R] (Fin 6 → R) where
  toFun u := vec6 (u 1) (u 2) (u 0) (-u 5) (-u 3) (-u 4)
  invFun w := vec6 (w 2) (w 0) (w 1) (-w 4) (-w 5) (-w 3)
  left_inv _ := by refine fin6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp
  right_inv _ := by refine fin6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp
  map_add' _ _ := by refine fin6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp <;> ring
  map_smul' _ _ := by refine fin6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp

private def freeNilpotentLie6DerVec2 (R : Type*) [CommRing R] :
    (Fin 6 → R) ≃ₗ[R] (Fin 6 → R) where
  toFun u := vec6 (u 1) (-u 2) (-u 0) (u 5) (-u 3) (u 4)
  invFun w := vec6 (-w 2) (w 0) (-w 1) (-w 4) (w 5) (w 3)
  left_inv _ := by refine fin6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp
  right_inv _ := by refine fin6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp
  map_add' _ _ := by refine fin6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp <;> ring
  map_smul' _ _ := by refine fin6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp

private def freeNilpotentLie6DerVec3 (R : Type*) [CommRing R] :
    (Fin 6 → R) ≃ₗ[R] (Fin 6 → R) where
  toFun u := vec6 (-u 1) (u 2) (-u 0) (u 5) (u 3) (-u 4)
  invFun w := vec6 (-w 2) (-w 0) (w 1) (w 4) (-w 5) (w 3)
  left_inv _ := by refine fin6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp
  right_inv _ := by refine fin6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp
  map_add' _ _ := by refine fin6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp <;> ring
  map_smul' _ _ := by refine fin6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp

private def freeNilpotentLie6DerVec (R : Type*) [CommRing R] :
    ZMod 3 → (Fin 6 → R) ≃ₗ[R] (Fin 6 → R)
  | 0 => freeNilpotentLie6DerVec3 R
  | 1 => freeNilpotentLie6DerVec1 R
  | 2 => freeNilpotentLie6DerVec2 R

@[simp] private lemma freeNilpotentLie6DerVec_zero {R : Type*} [CommRing R] (u : Fin 6 → R) :
    freeNilpotentLie6DerVec R 0 u = vec6 (-u 1) (u 2) (-u 0) (u 5) (u 3) (-u 4) := rfl
@[simp] private lemma freeNilpotentLie6DerVec_one {R : Type*} [CommRing R] (u : Fin 6 → R) :
    freeNilpotentLie6DerVec R 1 u = vec6 (u 1) (u 2) (u 0) (-u 5) (-u 3) (-u 4) := rfl
@[simp] private lemma freeNilpotentLie6DerVec_two {R : Type*} [CommRing R] (u : Fin 6 → R) :
    freeNilpotentLie6DerVec R 2 u = vec6 (u 1) (-u 2) (-u 0) (u 5) (-u 3) (u 4) := rfl
@[simp] private lemma freeNilpotentLie6DerVec_zero_symm {R : Type*} [CommRing R] (w : Fin 6 → R) :
    (freeNilpotentLie6DerVec R 0).symm w = vec6 (-w 2) (-w 0) (w 1) (w 4) (-w 5) (w 3) := rfl
@[simp] private lemma freeNilpotentLie6DerVec_one_symm {R : Type*} [CommRing R] (w : Fin 6 → R) :
    (freeNilpotentLie6DerVec R 1).symm w = vec6 (w 2) (w 0) (w 1) (-w 4) (-w 5) (-w 3) := rfl
@[simp] private lemma freeNilpotentLie6DerVec_two_symm {R : Type*} [CommRing R] (w : Fin 6 → R) :
    (freeNilpotentLie6DerVec R 2).symm w = vec6 (-w 2) (w 0) (-w 1) (-w 4) (w 5) (w 3) := rfl

/-- Triple of invertible $B$-skew-symmetric Lie derivations $(d_1, d_2, d_3)$ of
`FreeNilpotentLie6 R`. -/
def freeNilpotentLie6Der (R : Type*) [CommRing R] (i : ZMod 3) :
    FreeNilpotentLie6 R ≃ₗ[R] FreeNilpotentLie6 R :=
  (LinearMap.ofBilinLie (freeNilpotentLie6Bracket R)).trans
    ((freeNilpotentLie6DerVec R i).trans (LinearMap.toBilinLie (freeNilpotentLie6Bracket R)))

@[simp] private lemma freeNilpotentLie6Der_val {R : Type*} [CommRing R] (i : ZMod 3)
    (x : FreeNilpotentLie6 R) :
    (freeNilpotentLie6Der R i x).val = freeNilpotentLie6DerVec R i x.val := rfl

/-- Over every commutative ring $R$, the automorphisms `freeNilpotentLie6Der R i` are
$B$-skew-symmetric Lie derivations of `FreeNilpotentLie6 R` forming a $(1, 1, 1)$-hyper
differential operator. -/
theorem freeNilpotentLie6_hyperDiffOp_properties (R : Type*) [CommRing R] :
    (∀ i : ZMod 3,
      IsSkewSymmEnd (freeNilpotentLie6QuadForm R) (freeNilpotentLie6Der R i).toLinearMap) ∧
    (∀ i : ZMod 3, ∀ x y : FreeNilpotentLie6 R,
      freeNilpotentLie6Der R i ⁅x, y⁆ =
        ⁅freeNilpotentLie6Der R i x, y⁆ + ⁅x, freeNilpotentLie6Der R i y⁆) ∧
    IsHyperDiffOp (fun _ : ZMod 3 ↦ (1 : R)) (freeNilpotentLie6Der R) := by
  have hskew : ∀ i : ZMod 3,
      IsSkewSymmEnd (freeNilpotentLie6QuadForm R) (freeNilpotentLie6Der R i).toLinearMap := by
    intro i; rw [isSkewSymmEnd_iff]; intro x y
    rcases zmod3_eq i with rfl | rfl | rfl <;> (simp [freeNilpotentLie6QuadForm_apply_eq]; ring)
  have hleib : ∀ i : ZMod 3, ∀ x y : FreeNilpotentLie6 R,
      freeNilpotentLie6Der R i ⁅x, y⁆ =
        ⁅freeNilpotentLie6Der R i x, y⁆ + ⁅x, freeNilpotentLie6Der R i y⁆ := fun i x y ↦ by
    rcases zmod3_eq i with rfl | rfl | rfl <;>
      (ext1; refine fin6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp <;> ring)
  refine ⟨hskew, hleib, isHyperDiffOp_iff_leibniz.mpr ⟨fun _ ↦ Or.inl rfl, hleib, fun i ↦ ?_⟩⟩
  exact nijOp_auto_sq (LinearMap.ofBilinLie (freeNilpotentLie6Bracket R))
    (freeNilpotentLie6Der R) (freeNilpotentLie6DerVec R)
    (fun _ _ ↦ by simp [nijOp_apply, freeNilpotentLie6Der]) (fun _ ↦ (1 : R))
    (fun _ ↦ by refine fin6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp)
    (fun _ ↦ by refine fin6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp)
    (fun _ ↦ by refine fin6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp) i

/-- Six-dimensional real non-abelian quadratic Lie algebra witness: `FreeNilpotentLie6 ℝ` is
non-abelian, `freeNilpotentLie6QuadForm ℝ` is symmetric, nondegenerate, and $\mathrm{ad}$-invariant,
and `freeNilpotentLie6Der ℝ` consists of invertible $B$-skew-symmetric Lie derivations forming a
$(1, 1, 1)$-hyper differential operator and inducing a $(1, 1, 1)$-hyper symplectic structure. -/
theorem freeNilpotentLie6_real_witness :
    ¬ IsLieAbelian (FreeNilpotentLie6 ℝ) ∧
      (freeNilpotentLie6QuadForm ℝ).IsSymm ∧
      (freeNilpotentLie6QuadForm ℝ).Nondegenerate ∧
      (freeNilpotentLie6QuadForm ℝ).lieInvariant (FreeNilpotentLie6 ℝ) ∧
      (∀ i : ZMod 3,
        IsSkewSymmEnd (freeNilpotentLie6QuadForm ℝ) (freeNilpotentLie6Der ℝ i).toLinearMap) ∧
      IsHyperDiffOp (fun _ : ZMod 3 ↦ (1 : ℝ)) (freeNilpotentLie6Der ℝ) ∧
      IsHyperSymplectic (fun _ : ZMod 3 ↦ (1 : ℝ))
        (fun i ↦ quadOmega (freeNilpotentLie6QuadForm ℝ)
          (freeNilpotentLie6Der ℝ i).toLinearMap) := by
  obtain ⟨hs, hnd, hinv⟩ := freeNilpotentLie6QuadForm_properties ℝ
  obtain ⟨hsk, _, hdiff⟩ := freeNilpotentLie6_hyperDiffOp_properties ℝ
  have hsymp := (isHyperDiffOp_iff_isHyperSymplectic two_ne_zero hnd hinv hsk).mp hdiff
  exact ⟨not_isLieAbelian_freeNilpotentLie6 ℝ, hs, hnd, hinv, hsk, hdiff, hsymp⟩

end FreeNilpotentLie6

/-! ### 5. Counterexample to Literal Definition 5.14 / Theorem 5.15 (`ChuNilpotentPreLie6`) -/

section ChuNilpotentPreLie6

/-- Bilinear multiplication of the $6$-dimensional $2$-step nilpotent left pre-Lie algebra over
$\mathbb{R}$ induced by a Lorentzian Chu construction on $3$ generators. -/
def chuNilpotentPreLie6Mul : (Fin 6 → ℝ) →ₗ[ℝ] (Fin 6 → ℝ) →ₗ[ℝ] (Fin 6 → ℝ) :=
  LinearMap.mk₂ ℝ
    (fun u v ↦ vec6 0 0 0
      ((1 / 2 : ℝ) * u 0 * v 1 - (1 / 2 : ℝ) * u 1 * v 0)
      (-2 * u 1 * v 2 - u 2 * v 1)
      (-2 * u 0 * v 2 - u 2 * v 0))
    (fun _ _ _ ↦ by refine fin6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp <;> ring)
    (fun _ _ _ ↦ by refine fin6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp <;> ring)
    (fun _ _ _ ↦ by refine fin6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp <;> ring)
    (fun _ _ _ ↦ by refine fin6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp <;> ring)

@[simp] private lemma chuNilpotentPreLie6Mul_0 (u v : Fin 6 → ℝ) :
    chuNilpotentPreLie6Mul u v 0 = 0 := by simp [chuNilpotentPreLie6Mul]
@[simp] private lemma chuNilpotentPreLie6Mul_1 (u v : Fin 6 → ℝ) :
    chuNilpotentPreLie6Mul u v 1 = 0 := by simp [chuNilpotentPreLie6Mul]
@[simp] private lemma chuNilpotentPreLie6Mul_2 (u v : Fin 6 → ℝ) :
    chuNilpotentPreLie6Mul u v 2 = 0 := by simp [chuNilpotentPreLie6Mul]
@[simp] private lemma chuNilpotentPreLie6Mul_3 (u v : Fin 6 → ℝ) :
    chuNilpotentPreLie6Mul u v 3 = (1 / 2 : ℝ) * u 0 * v 1 - (1 / 2 : ℝ) * u 1 * v 0 := by
  simp [chuNilpotentPreLie6Mul]
@[simp] private lemma chuNilpotentPreLie6Mul_4 (u v : Fin 6 → ℝ) :
    chuNilpotentPreLie6Mul u v 4 = -2 * u 1 * v 2 - u 2 * v 1 := by simp [chuNilpotentPreLie6Mul]
@[simp] private lemma chuNilpotentPreLie6Mul_5 (u v : Fin 6 → ℝ) :
    chuNilpotentPreLie6Mul u v 5 = -2 * u 0 * v 2 - u 2 * v 0 := by simp [chuNilpotentPreLie6Mul]

/-- `chuNilpotentPreLie6Mul` is associative ($2$-step nilpotent), hence left-symmetric. -/
theorem isLeftSymmetric_chuNilpotentPreLie6Mul :
    LinearMap.IsLeftSymmetric chuNilpotentPreLie6Mul := fun _ _ _ ↦ by
  refine fin6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [LinearMap.mulAssociator_apply]

/-- The $6$-dimensional $2$-step nilpotent real left pre-Lie algebra `ChuNilpotentPreLie6`. -/
abbrev ChuNilpotentPreLie6 := LinearMap.BilinAlg chuNilpotentPreLie6Mul

/-- `LeftPreLieRing` instance on `ChuNilpotentPreLie6`. -/
instance instLeftPreLieRingChuNilpotentPreLie6 : LeftPreLieRing ChuNilpotentPreLie6 :=
  LinearMap.BilinAlg.leftPreLieRing isLeftSymmetric_chuNilpotentPreLie6Mul

/-- `LeftPreLieAlgebra` instance on `ChuNilpotentPreLie6`. -/
instance instLeftPreLieAlgebraChuNilpotentPreLie6 : LeftPreLieAlgebra ℝ ChuNilpotentPreLie6 :=
  LinearMap.BilinAlg.leftPreLieAlgebra isLeftSymmetric_chuNilpotentPreLie6Mul

/-- `FiniteDimensional` instance on `ChuNilpotentPreLie6`. -/
instance instFiniteDimensionalChuNilpotentPreLie6 : FiniteDimensional ℝ ChuNilpotentPreLie6 :=
  Module.Finite.equiv (LinearMap.toBilinAlg chuNilpotentPreLie6Mul)

/-- `ChuNilpotentPreLie6` has dimension $6$ over $\mathbb{R}$. -/
theorem finrank_chuNilpotentPreLie6 : Module.finrank ℝ ChuNilpotentPreLie6 = 6 := by
  rw [← (LinearMap.toBilinAlg chuNilpotentPreLie6Mul).finrank_eq, Module.finrank_fin_fun]

/-- `ChuNilpotentPreLie6` has non-abelian sub-adjacent Lie algebra. -/
theorem not_isLieAbelian_chuNilpotentPreLie6 : ¬ IsLieAbelian ChuNilpotentPreLie6 := by
  intro hab
  let e0 : ChuNilpotentPreLie6 := ⟨vec6 1 0 0 0 0 0⟩
  let e1 : ChuNilpotentPreLie6 := ⟨vec6 0 1 0 0 0 0⟩
  have h := LieModule.IsTrivial.trivial
    (L := ChuNilpotentPreLie6) (M := ChuNilpotentPreLie6) e0 e1
  have hbr : ⁅e0, e1⁆ = e0 * e1 - e1 * e0 := rfl
  rw [hbr] at h
  have h3 := congrArg (fun x : ChuNilpotentPreLie6 ↦ x.val 3) h
  simp only [LinearMap.BilinAlg.sub_val, LinearMap.BilinAlg.mul_val, Pi.sub_apply,
    LinearMap.BilinAlg.zero_val, Pi.zero_apply, e0, e1, chuNilpotentPreLie6Mul_3, vec6_0,
    vec6_1] at h3
  norm_num at h3

private def chuNilpotentPreLie6OmegaAuto : (Fin 6 → ℝ) ≃ₗ[ℝ] (Fin 6 → ℝ) where
  toFun u := vec6 (-u 4) (u 5) (-2 * u 3) (2 * u 2) (u 0) (-u 1)
  invFun w := vec6 (w 4) (-w 5) (w 3 / 2) (-w 2 / 2) (-w 0) (w 1)
  left_inv _ := by refine fin6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp
  right_inv _ := by refine fin6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp <;> ring
  map_add' _ _ := by refine fin6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp <;> ring
  map_smul' _ _ := by refine fin6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp <;> ring

@[simp] private lemma chuNilpotentPreLie6OmegaAuto_apply (u : Fin 6 → ℝ) :
    chuNilpotentPreLie6OmegaAuto u = vec6 (-u 4) (u 5) (-2 * u 3) (2 * u 2) (u 0) (-u 1) := rfl
@[simp] private lemma chuNilpotentPreLie6OmegaAuto_symm (w : Fin 6 → ℝ) :
    chuNilpotentPreLie6OmegaAuto.symm w = vec6 (w 4) (-w 5) (w 3 / 2) (-w 2 / 2) (-w 0) (w 1) :=
  rfl

/-- Invariant nondegenerate alternating bilinear form
$\omega = e_1^* \wedge e_5^* - e_2^* \wedge e_6^* + 2 e_3^* \wedge e_4^*$ on
`ChuNilpotentPreLie6`. -/
def chuNilpotentPreLie6Omega : LinearMap.BilinForm ℝ ChuNilpotentPreLie6 :=
  bilinOfEnd (LinearMap.ofBilinAlg chuNilpotentPreLie6Mul) chuNilpotentPreLie6OmegaAuto.toLinearMap

/-- Explicit coordinate formula for `chuNilpotentPreLie6Omega`. -/
theorem chuNilpotentPreLie6Omega_apply_eq (x y : ChuNilpotentPreLie6) :
    chuNilpotentPreLie6Omega x y =
      (x.val 0 * y.val 4 - x.val 4 * y.val 0) -
        (x.val 1 * y.val 5 - x.val 5 * y.val 1) +
        2 * (x.val 2 * y.val 3 - x.val 3 * y.val 2) := by
  simp only [chuNilpotentPreLie6Omega, bilinOfEnd_apply, LinearMap.ofBilinAlg_apply,
    chuNilpotentPreLie6OmegaAuto, LinearMap.coe_mk, AddHom.coe_mk, sum_fin6, vec6_0, vec6_1,
    vec6_2, vec6_3, vec6_4, vec6_5]
  ring

/-- `chuNilpotentPreLie6Omega` is an invariant nondegenerate alternating bilinear form on
`ChuNilpotentPreLie6`. -/
theorem chuNilpotentPreLie6Omega_properties :
    IsInvariantSkewPreLieForm chuNilpotentPreLie6Omega := by
  have halt : chuNilpotentPreLie6Omega.IsAlt := fun x ↦ by
    rw [chuNilpotentPreLie6Omega_apply_eq]; ring
  refine isInvariantSkewPreLieForm_iff.mpr
    ⟨halt, nondegenerate_bilinOfAuto_of_isAlt _ _ halt, fun x y z ↦ ?_⟩
  have hbr : ⁅x, z⁆ = x * z - z * x := rfl
  rw [hbr]
  simp only [chuNilpotentPreLie6Omega_apply_eq, LinearMap.BilinAlg.sub_val,
    LinearMap.BilinAlg.mul_val, Pi.sub_apply, chuNilpotentPreLie6Mul_0, chuNilpotentPreLie6Mul_1,
    chuNilpotentPreLie6Mul_2, chuNilpotentPreLie6Mul_3, chuNilpotentPreLie6Mul_4,
    chuNilpotentPreLie6Mul_5]
  ring

private def chuNilpotentPreLie6DerVec1 : (Fin 6 → ℝ) ≃ₗ[ℝ] (Fin 6 → ℝ) where
  toFun u := vec6 (3 * u 0) (-2 * u 1) (-u 2) (u 3) (-3 * u 4) (2 * u 5)
  invFun w := vec6 (w 0 / 3) (-w 1 / 2) (-w 2) (w 3) (-w 4 / 3) (w 5 / 2)
  left_inv _ := by refine fin6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp
  right_inv _ := by refine fin6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp <;> ring
  map_add' _ _ := by refine fin6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp <;> ring
  map_smul' _ _ := by refine fin6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp <;> ring

private def chuNilpotentPreLie6DerVec2 : (Fin 6 → ℝ) ≃ₗ[ℝ] (Fin 6 → ℝ) where
  toFun u := vec6 ((3 * u 0 + 12 * u 1) / 5) ((-12 * u 0 + 2 * u 1) / 5) (-u 2) (u 3)
    ((-3 * u 4 - 12 * u 5) / 5) ((12 * u 4 - 2 * u 5) / 5)
  invFun w := vec6 (w 0 / 15 - 2 * w 1 / 5) (2 * w 0 / 5 + w 1 / 10) (-w 2) (w 3)
    (-w 4 / 15 + 2 * w 5 / 5) (-2 * w 4 / 5 - w 5 / 10)
  left_inv _ := by refine fin6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp <;> ring
  right_inv _ := by refine fin6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp <;> ring
  map_add' _ _ := by refine fin6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp <;> ring
  map_smul' _ _ := by refine fin6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp <;> ring

private def chuNilpotentPreLie6DerVec3 : (Fin 6 → ℝ) ≃ₗ[ℝ] (Fin 6 → ℝ) where
  toFun u := vec6 (-3 * u 0) (2 * u 1) (u 2) (-u 3) (3 * u 4) (-2 * u 5)
  invFun w := vec6 (-w 0 / 3) (w 1 / 2) (w 2) (-w 3) (w 4 / 3) (-w 5 / 2)
  left_inv _ := by refine fin6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp
  right_inv _ := by refine fin6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp <;> ring
  map_add' _ _ := by refine fin6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp <;> ring
  map_smul' _ _ := by refine fin6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp <;> ring

private def chuNilpotentPreLie6DerVec : ZMod 3 → (Fin 6 → ℝ) ≃ₗ[ℝ] (Fin 6 → ℝ)
  | 0 => chuNilpotentPreLie6DerVec3
  | 1 => chuNilpotentPreLie6DerVec1
  | 2 => chuNilpotentPreLie6DerVec2

@[simp] private lemma chuNilpotentPreLie6DerVec_zero (u : Fin 6 → ℝ) :
    chuNilpotentPreLie6DerVec 0 u = vec6 (-3 * u 0) (2 * u 1) (u 2) (-u 3) (3 * u 4) (-2 * u 5) :=
  rfl
@[simp] private lemma chuNilpotentPreLie6DerVec_one (u : Fin 6 → ℝ) :
    chuNilpotentPreLie6DerVec 1 u = vec6 (3 * u 0) (-2 * u 1) (-u 2) (u 3) (-3 * u 4) (2 * u 5) :=
  rfl
@[simp] private lemma chuNilpotentPreLie6DerVec_two (u : Fin 6 → ℝ) :
    chuNilpotentPreLie6DerVec 2 u = vec6 ((3 * u 0 + 12 * u 1) / 5) ((-12 * u 0 + 2 * u 1) / 5)
      (-u 2) (u 3) ((-3 * u 4 - 12 * u 5) / 5) ((12 * u 4 - 2 * u 5) / 5) := rfl
@[simp] private lemma chuNilpotentPreLie6DerVec_zero_symm (w : Fin 6 → ℝ) :
    (chuNilpotentPreLie6DerVec 0).symm w =
      vec6 (-w 0 / 3) (w 1 / 2) (w 2) (-w 3) (w 4 / 3) (-w 5 / 2) := rfl
@[simp] private lemma chuNilpotentPreLie6DerVec_one_symm (w : Fin 6 → ℝ) :
    (chuNilpotentPreLie6DerVec 1).symm w =
      vec6 (w 0 / 3) (-w 1 / 2) (-w 2) (w 3) (-w 4 / 3) (w 5 / 2) := rfl
@[simp] private lemma chuNilpotentPreLie6DerVec_two_symm (w : Fin 6 → ℝ) :
    (chuNilpotentPreLie6DerVec 2).symm w = vec6 (w 0 / 15 - 2 * w 1 / 5) (2 * w 0 / 5 + w 1 / 10)
      (-w 2) (w 3) (-w 4 / 15 + 2 * w 5 / 5) (-2 * w 4 / 5 - w 5 / 10) := rfl

/-- Triple of pairwise linearly independent invertible $\omega$-symmetric derivations $(d_1, d_2,
d_3)$ of `ChuNilpotentPreLie6`. -/
def chuNilpotentPreLie6Der (i : ZMod 3) : ChuNilpotentPreLie6 ≃ₗ[ℝ] ChuNilpotentPreLie6 :=
  (LinearMap.ofBilinAlg chuNilpotentPreLie6Mul).trans
    ((chuNilpotentPreLie6DerVec i).trans (LinearMap.toBilinAlg chuNilpotentPreLie6Mul))

@[simp] private lemma chuNilpotentPreLie6Der_val (i : ZMod 3) (x : ChuNilpotentPreLie6) :
    (chuNilpotentPreLie6Der i x).val = chuNilpotentPreLie6DerVec i x.val := rfl

/-- Bilinear forms $\mathscr{B}_i(x, y) = \omega(d_i x, y)$ on `ChuNilpotentPreLie6`. -/
def chuNilpotentPreLie6HessForm (i : ZMod 3) : LinearMap.BilinForm ℝ ChuNilpotentPreLie6 :=
  bilinOfEnd (LinearMap.ofBilinAlg chuNilpotentPreLie6Mul)
    ((chuNilpotentPreLie6DerVec i).trans chuNilpotentPreLie6OmegaAuto).toLinearMap

/-- Pointwise identity $\mathscr{B}_i(x, y) = \omega(d_i x, y)$ for `chuNilpotentPreLie6HessForm`.
-/
@[simp, grind =]
theorem chuNilpotentPreLie6HessForm_apply_eq (i : ZMod 3) (x y : ChuNilpotentPreLie6) :
    chuNilpotentPreLie6HessForm i x y =
      chuNilpotentPreLie6Omega (chuNilpotentPreLie6Der i x) y := by
  simp [chuNilpotentPreLie6HessForm, chuNilpotentPreLie6Omega]

/-- Coregular musical equivalences $\mathscr{B}_i^\natural :
\mathrm{ChuNilpotentPreLie6} \simeq_{\mathbb{R}}
\mathrm{CoregularDual}\,\mathbb{R}\,\mathrm{ChuNilpotentPreLie6}$. -/
def chuNilpotentPreLie6HessEquiv (i : ZMod 3) :
    ChuNilpotentPreLie6 ≃ₗ[ℝ] CoregularDual ℝ ChuNilpotentPreLie6 :=
  hessEquivOfAuto (LinearMap.ofBilinAlg chuNilpotentPreLie6Mul)
    ((chuNilpotentPreLie6DerVec i).trans chuNilpotentPreLie6OmegaAuto)

/-- Pointwise compatibility of `chuNilpotentPreLie6HessEquiv` with `chuNilpotentPreLie6HessForm`.
-/
@[simp, grind =]
theorem chuNilpotentPreLie6HessEquiv_toDual_apply (i : ZMod 3) (x y : ChuNilpotentPreLie6) :
    (chuNilpotentPreLie6HessEquiv i x).toDual y = chuNilpotentPreLie6HessForm i x y := by
  simp [chuNilpotentPreLie6HessEquiv, chuNilpotentPreLie6HessForm]

/-- Each $d_i$ in `chuNilpotentPreLie6Der` is an invertible $\omega$-symmetric derivation of the
non-abelian pre-Lie algebra `ChuNilpotentPreLie6`, `chuNilpotentPreLie6HessForm` is a
$(1, 1, 1)$-hyper Hessian structure, and `chuNilpotentPreLie6Der` satisfies `IsPreLieHyperDiffOp`
while refuting `IsLiteralPreLieHyperDiffOp` because $d_1$ is not a relative differential operator
into `RegularModule ChuNilpotentPreLie6`. -/
theorem chuNilpotentPreLie6_counterexample :
    ¬ IsLieAbelian ChuNilpotentPreLie6 ∧
    (∀ i : ZMod 3,
      IsSymmEnd chuNilpotentPreLie6Omega (chuNilpotentPreLie6Der i).toLinearMap) ∧
    IsHyperHessian (fun _ : ZMod 3 ↦ (1 : ℝ)) chuNilpotentPreLie6HessForm ∧
    IsPreLieHyperDiffOp (fun _ : ZMod 3 ↦ (1 : ℝ)) chuNilpotentPreLie6Der ∧
    ¬ IsLiteralPreLieHyperDiffOp (fun _ : ZMod 3 ↦ (1 : ℝ)) chuNilpotentPreLie6Der ∧
    ¬ IsRelativeDiffOp
        ((RegularModule.equiv ℝ ChuNilpotentPreLie6).symm.toLinearMap ∘ₗ
          (chuNilpotentPreLie6Der 1).toLinearMap) := by
  have hsymm_omega : ∀ i : ZMod 3, ∀ x y : ChuNilpotentPreLie6,
      chuNilpotentPreLie6Omega (chuNilpotentPreLie6Der i x) y =
        chuNilpotentPreLie6Omega (chuNilpotentPreLie6Der i y) x := fun i x y ↦ by
    rcases zmod3_eq i with rfl | rfl | rfl <;> (simp [chuNilpotentPreLie6Omega_apply_eq]; ring)
  have hder : ∀ i : ZMod 3, IsPreLieDerivation (chuNilpotentPreLie6Der i).toLinearMap := by
    intro i; rw [isPreLieDerivation_iff]; intro x y
    rcases zmod3_eq i with rfl | rfl | rfl <;>
      (ext1; refine fin6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp <;> ring)
  have hhess : ∀ i : ZMod 3, IsHessianStructure (chuNilpotentPreLie6HessForm i) := fun i ↦ by
    have hs : (chuNilpotentPreLie6HessForm i).IsSymm := ⟨fun x y ↦ (hsymm_omega i y x).symm⟩
    refine ⟨hs, nondegenerate_bilinOfAuto_of_isSymm _ _ hs, fun x y z ↦ ?_⟩
    rcases zmod3_eq i with rfl | rfl | rfl <;> (simp [chuNilpotentPreLie6Omega_apply_eq]; ring)
  have hhrdo_hess : IsHyperRDO (fun _ : ZMod 3 ↦ (1 : ℝ)) chuNilpotentPreLie6HessEquiv := by
    refine ⟨fun _ ↦ Or.inl rfl, fun i ↦ ?_, fun i ↦ ?_⟩
    · rw [chuNilpotentPreLie6HessEquiv, hessEquivOfAuto_toLinearMap]
      exact (isHessianStructure_iff_isRelativeDiffOp (hhess i).1 (hhess i).2.1).mp (hhess i)
    · exact nijOp_auto_sq (LinearMap.ofBilinAlg chuNilpotentPreLie6Mul)
        chuNilpotentPreLie6HessEquiv
        (fun k ↦ (chuNilpotentPreLie6DerVec k).trans chuNilpotentPreLie6OmegaAuto)
        (fun _ _ ↦ by
          simp [nijOp_apply, chuNilpotentPreLie6HessEquiv, hessEquivOfAuto, sympEquivOfAuto])
        (fun _ ↦ (1 : ℝ))
        (fun _ ↦ by refine fin6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp <;> ring)
        (fun _ ↦ by refine fin6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp <;> ring)
        (fun _ ↦ by refine fin6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp <;> ring) i
  have hhrdo_adj : IsHyperRDO (fun _ : ZMod 3 ↦ (1 : ℝ)) chuNilpotentPreLie6Der := by
    refine ⟨fun _ ↦ Or.inl rfl, fun i ↦ (hder i).isRelativeDiffOp_adjoint, fun i ↦ ?_⟩
    exact nijOp_auto_sq (LinearMap.ofBilinAlg chuNilpotentPreLie6Mul)
      chuNilpotentPreLie6Der chuNilpotentPreLie6DerVec
      (fun _ _ ↦ by simp [nijOp_apply, chuNilpotentPreLie6Der]) (fun _ ↦ (1 : ℝ))
      (fun _ ↦ by refine fin6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp <;> ring)
      (fun _ ↦ by refine fin6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp <;> ring)
      (fun _ ↦ by refine fin6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp <;> ring) i
  have hnot_reg : ¬ IsRelativeDiffOp
      ((RegularModule.equiv ℝ ChuNilpotentPreLie6).symm.toLinearMap ∘ₗ
        (chuNilpotentPreLie6Der 1).toLinearMap) := by
    intro hrdo
    have h01 := isRelativeDiffOp_iff.mp hrdo ⟨vec6 1 0 0 0 0 0⟩ ⟨vec6 0 1 0 0 0 0⟩
    have h3 := congrArg (fun u : RegularModule ChuNilpotentPreLie6 ↦ u.toPreLie.val 3) h01
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, RegularModule.equiv_symm_apply,
      RegularModule.toPreLie_sub, RegularModule.lie_toPreLie] at h3
    have hbr : (⁅(⟨vec6 1 0 0 0 0 0⟩ : ChuNilpotentPreLie6), ⟨vec6 0 1 0 0 0 0⟩⁆ :
        ChuNilpotentPreLie6) =
        (⟨vec6 1 0 0 0 0 0⟩ : ChuNilpotentPreLie6) * ⟨vec6 0 1 0 0 0 0⟩ -
          ⟨vec6 0 1 0 0 0 0⟩ * ⟨vec6 1 0 0 0 0 0⟩ := rfl
    rw [hbr] at h3
    simp at h3
    linarith
  have hnot_lit : ¬ IsLiteralPreLieHyperDiffOp (fun _ : ZMod 3 ↦ (1 : ℝ)) chuNilpotentPreLie6Der :=
    fun hlit ↦ hnot_reg ((isLiteralPreLieHyperDiffOp_iff.mp hlit).2.isRelativeDiffOp 1)
  exact ⟨not_isLieAbelian_chuNilpotentPreLie6,
    fun i ↦ isSymmEnd_iff.mpr (hsymm_omega i),
    isHyperHessian_iff_exists_isHyperHessianWith.mpr
      ⟨chuNilpotentPreLie6HessEquiv,
        isHyperHessianWith_iff.mpr ⟨hhess, chuNilpotentPreLie6HessEquiv_toDual_apply, hhrdo_hess⟩⟩,
    isPreLieHyperDiffOp_iff.mpr ⟨hder, hhrdo_adj⟩, hnot_lit, hnot_reg⟩

end ChuNilpotentPreLie6

end Papers.arxiv_2604_18927

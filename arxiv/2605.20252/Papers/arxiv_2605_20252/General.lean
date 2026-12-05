module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Orgest Zaka, "Vector Invariance and
   Structural Closure of Julia-Type Iterations in Clifford Algebra", arXiv:2605.20252 (v1),
   https://arxiv.org/abs/2605.20252v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_20252.Defs
import Papers.arxiv_2605_20252.LowDim

/-!
# General Algebraic Mechanism, Structural Closure in `ℝⁿ`, and Main Invariance Theorem

This module formalizes Section 3 (*Algebraic Mechanism and Main Invariance Result*) of Orgest Zaka's
*Vector Invariance and Structural Closure of Julia-Type Iterations in Clifford Algebra*
(`arXiv:2605.20252v1`), together with intended-domain non-vacuity and hypothesis-sharpness
witnesses.

## Main declarations

- `Papers.arxiv_2605_20252.lemma1_grade_reduction`: Lemma 1 (Grade Reduction Mechanism), proving
  `(bivector Q x n) * ι Q n = ι Q (x - ⟪x, n⟫ • n) ∈ LinearMap.range (ι Q)` for unit `n`.
- `Papers.arxiv_2605_20252.proposition3_sq_coord_realN`,
  `Papers.arxiv_2605_20252.proposition3_structural_closure`: Proposition 3 (Structural Closure
  in `ℝⁿ`), establishing the `p = 2` orthonormal coordinate formula and closure for all `p ≥ 1`.
- `Papers.arxiv_2605_20252.lemma2_grade_structure`: Lemma 2 (Grade Structure of the Clifford
  Julia Operator), decomposing `ι Q x * ι Q n` into scalar and bivector components and reducing
  `(bivector Q x n) * ι Q n` into `LinearMap.range (ι Q)`.
- `Papers.arxiv_2605_20252.theorem1_vector_invariance`: Theorem 1 (`\label{my-Thm}`, Vector
  Invariance of the Clifford Julia Iteration) for arbitrary real inner product spaces `V` and
  exponents `p ≥ 2`.
- `Papers.arxiv_2605_20252.corollary1_wellDefined_dynamics`: Corollary 1 (Well-Defined Clifford
  Julia Dynamics), proving global well-definedness of `cliffordJulia n c p : V → V` and orbit
  confinement in `LinearMap.range (ι Q)` for all `k : ℕ`.
- `Papers.arxiv_2605_20252.intended_domain_witness_real3`,
  `Papers.arxiv_2605_20252.sharpness_nonunit_grade_reduction`: non-degenerate 3D Clifford Julia
  witness with non-vanishing intermediate bivector and counterexample showing sharpness of
  `‖n‖ = 1`.

## Source correspondence

- `Zaka_Paper_15_May_2026..tex` (Section 3, lines 671–1492):
  - Lines 687–739 (`Lemma [Grade Reduction Mechanism]`): `lemma1_grade_reduction`.
  - Lines 741–967 (`Proposition [Structural Closure in \mathbb{R}^n]`):
    `proposition3_sq_coord_realN`, `proposition3_structural_closure`.
  - Lines 972–1128 (`Lemma [Grade Structure of the Clifford Julia Operator]`):
    `lemma2_grade_structure`.
  - Lines 1137–1443 (`Theorem [Vector Invariance of the Clifford Julia Iteration]`):
    `theorem1_vector_invariance`.
  - Lines 1466–1490 (`Corollary [Well-Defined Clifford Julia Dynamics]`):
    `corollary1_wellDefined_dynamics`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2605_20252

section Section3

/-- **Lemma 1 (Grade Reduction Mechanism)**: in a real inner product space `V` with canonical
Euclidean quadratic form `Q = QuadraticForm.ofRealInner V`, for any `x, n ∈ V` with `n` a unit
vector (`‖n‖ = 1`, equivalently `ι Q n * ι Q n = 1` via `CliffordAlgebra.norm_eq_one_iff_ι_sq_one`),
right multiplication of `bivector Q x n` by `ι Q n` reduces to the orthogonal rejection
`ι Q (x - ⟪x, n⟫ • n)` in the grade-1 vector subspace `LinearMap.range (ι Q)`. -/
theorem lemma1_grade_reduction {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (x n : V) (hn : ‖n‖ = 1) :
    CliffordAlgebra.bivector (QuadraticForm.ofRealInner V) x n *
        CliffordAlgebra.ι (QuadraticForm.ofRealInner V) n =
      CliffordAlgebra.ι (QuadraticForm.ofRealInner V) (x - ⟪x, n⟫ • n) ∧
    CliffordAlgebra.bivector (QuadraticForm.ofRealInner V) x n *
        CliffordAlgebra.ι (QuadraticForm.ofRealInner V) n ∈
      LinearMap.range (CliffordAlgebra.ι (QuadraticForm.ofRealInner V)) := by
  have h := CliffordAlgebra.bivector_mul_ι_ofRealInner (x := x) hn
  exact ⟨h, ⟨x - ⟪x, n⟫ • n, h.symm⟩⟩

/-- Explicit `p = 2` orthonormal coordinate expansion in `ℝⁿ` (`n ≥ 1`) along `e₀ = b 0`:
`(ι Q x * ι Q (b 0)) ^ 2 * ι Q (b 0) =
  (⟪x, b 0⟫ ^ 2 - ∑ k ≠ 0, ⟪x, b k⟫ ^ 2) • ι Q (b 0) +
    2 • ∑ k ≠ 0, (⟪x, b 0⟫ * ⟪x, b k⟫) • ι Q (b k)`. -/
theorem proposition3_sq_coord_realN {n : ℕ} [NeZero n]
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    (CliffordAlgebra.ι (QuadraticForm.ofRealInner (EuclideanSpace ℝ (Fin n))) x *
        CliffordAlgebra.ι (QuadraticForm.ofRealInner (EuclideanSpace ℝ (Fin n))) (b 0)) ^ 2 *
      CliffordAlgebra.ι (QuadraticForm.ofRealInner (EuclideanSpace ℝ (Fin n))) (b 0) =
      (⟪x, b 0⟫ ^ 2 - ∑ k ∈ Finset.univ.erase (0 : Fin n), ⟪x, b k⟫ ^ 2) •
        CliffordAlgebra.ι (QuadraticForm.ofRealInner (EuclideanSpace ℝ (Fin n))) (b 0) +
      (2 : ℝ) •
        ∑ k ∈ Finset.univ.erase (0 : Fin n),
          (⟪x, b 0⟫ * ⟪x, b k⟫) •
            CliffordAlgebra.ι (QuadraticForm.ofRealInner (EuclideanSpace ℝ (Fin n))) (b k) :=
  CliffordAlgebra.sandwich_orthonormalBasis_eq b 0 x

/-- **Proposition 3 (Structural Closure in `ℝⁿ`)**: let `ℝⁿ` (`n ≥ 1`) be equipped with an
orthonormal basis `b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))` and let
`e₀ = b 0`. For every `x ∈ ℝⁿ` and every integer `p ≥ 1`, `(ι Q x * ι Q e₀) ^ p * ι Q e₀` is
a real linear combination of `ι Q e₀` and `(bivector Q x e₀) * ι Q e₀` and therefore belongs
to the grade-1 vector subspace `LinearMap.range (ι Q)`. -/
theorem proposition3_structural_closure {n : ℕ} [NeZero n]
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) (p : ℕ) (hp : 1 ≤ p) :
    (CliffordAlgebra.ι (QuadraticForm.ofRealInner (EuclideanSpace ℝ (Fin n))) x *
        CliffordAlgebra.ι (QuadraticForm.ofRealInner (EuclideanSpace ℝ (Fin n))) (b 0)) ^ p *
      CliffordAlgebra.ι (QuadraticForm.ofRealInner (EuclideanSpace ℝ (Fin n))) (b 0) ∈
      LinearMap.range
        (CliffordAlgebra.ι (QuadraticForm.ofRealInner (EuclideanSpace ℝ (Fin n)))) ∧
    ∃ a c : ℝ,
      (CliffordAlgebra.ι (QuadraticForm.ofRealInner (EuclideanSpace ℝ (Fin n))) x *
          CliffordAlgebra.ι (QuadraticForm.ofRealInner (EuclideanSpace ℝ (Fin n))) (b 0)) ^ p *
        CliffordAlgebra.ι (QuadraticForm.ofRealInner (EuclideanSpace ℝ (Fin n))) (b 0) =
        a • CliffordAlgebra.ι (QuadraticForm.ofRealInner (EuclideanSpace ℝ (Fin n))) (b 0) +
          c • (CliffordAlgebra.bivector
            (QuadraticForm.ofRealInner (EuclideanSpace ℝ (Fin n))) x (b 0) *
            CliffordAlgebra.ι (QuadraticForm.ofRealInner (EuclideanSpace ℝ (Fin n))) (b 0)) := by
  set Q := QuadraticForm.ofRealInner (EuclideanSpace ℝ (Fin n))
  have hb0 : ‖b 0‖ = 1 := b.orthonormal.1 0
  have hred := lemma1_grade_reduction x (b 0) hb0
  induction p, hp using Nat.le_induction with
  | base =>
    have h1 :
        (CliffordAlgebra.ι Q x * CliffordAlgebra.ι Q (b 0)) ^ 1 * CliffordAlgebra.ι Q (b 0) =
          CliffordAlgebra.ι Q x := by
      rw [pow_one, mul_assoc, CliffordAlgebra.ι_sq_one_of_norm_eq_one hb0, mul_one]
    refine ⟨?_, ⟪x, b 0⟫, 1, ?_⟩
    · rw [h1]
      exact LinearMap.mem_range_self _ x
    · rw [h1, hred.1, one_smul, ← map_smul, ← map_add, add_sub_cancel]
  | succ k hk ih =>
    obtain ⟨_, a, c, hkc⟩ := ih
    set s : ℝ := ⟪x, b 0⟫
    set d : ℝ := s ^ 2 - ‖x‖ ^ 2
    have hprod :
        CliffordAlgebra.ι Q x * CliffordAlgebra.ι Q (b 0) =
          algebraMap ℝ (CliffordAlgebra Q) s + CliffordAlgebra.bivector Q x (b 0) :=
      CliffordAlgebra.ι_mul_ι_ofRealInner x (b 0)
    have hbiv_sq :
        CliffordAlgebra.bivector Q x (b 0) * CliffordAlgebra.bivector Q x (b 0) =
          algebraMap ℝ (CliffordAlgebra Q) d := by
      rw [CliffordAlgebra.bivector_mul_self_ofRealInner, hb0, one_pow, mul_one]
    have hsucc :
        (CliffordAlgebra.ι Q x * CliffordAlgebra.ι Q (b 0)) ^ (k + 1) *
            CliffordAlgebra.ι Q (b 0) =
          (a * s + c * d) • CliffordAlgebra.ι Q (b 0) +
            (a + c * s) • (CliffordAlgebra.bivector Q x (b 0) * CliffordAlgebra.ι Q (b 0)) := by
      calc
        (CliffordAlgebra.ι Q x * CliffordAlgebra.ι Q (b 0)) ^ (k + 1) *
            CliffordAlgebra.ι Q (b 0)
          = (CliffordAlgebra.ι Q x * CliffordAlgebra.ι Q (b 0)) *
              ((CliffordAlgebra.ι Q x * CliffordAlgebra.ι Q (b 0)) ^ k *
                CliffordAlgebra.ι Q (b 0)) := by
              rw [pow_succ', mul_assoc]
        _ = (algebraMap ℝ (CliffordAlgebra Q) s + CliffordAlgebra.bivector Q x (b 0)) *
              (a • CliffordAlgebra.ι Q (b 0) +
                c • (CliffordAlgebra.bivector Q x (b 0) * CliffordAlgebra.ι Q (b 0))) := by
              rw [hkc, hprod]
        _ = (a * s + c * d) • CliffordAlgebra.ι Q (b 0) +
              (a + c * s) •
                (CliffordAlgebra.bivector Q x (b 0) * CliffordAlgebra.ι Q (b 0)) := by
              rw [add_mul, mul_add, mul_add, mul_smul_comm, mul_smul_comm,
                mul_smul_comm, mul_smul_comm,
                ← mul_assoc (CliffordAlgebra.bivector Q x (b 0))
                  (CliffordAlgebra.bivector Q x (b 0)),
                hbiv_sq, ← Algebra.smul_def, ← Algebra.smul_def, ← Algebra.smul_def,
                smul_smul, smul_smul, smul_smul]
              module
    refine ⟨?_, a * s + c * d, a + c * s, hsucc⟩
    rw [hsucc]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (LinearMap.mem_range_self _ (b 0)))
      (Submodule.smul_mem _ _ hred.2)

/-- **Lemma 2 (Grade Structure of the Clifford Julia Operator)**: in a real inner product space
`V` with canonical Euclidean quadratic form `Q = QuadraticForm.ofRealInner V`, for any `x, n ∈ V`
with `n` a unit vector (`‖n‖ = 1`, equivalently `ι Q n * ι Q n = 1` via
`CliffordAlgebra.norm_eq_one_iff_ι_sq_one`), the geometric product `ι Q x * ι Q n` splits into
scalar (`⟪x, n⟫`) and bivector (`bivector Q x n`) parts lying in the direct sum of the grade-0
and grade-2 subspaces, and `(bivector Q x n) * ι Q n` maps back into `LinearMap.range (ι Q)`. -/
theorem lemma2_grade_structure {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (x n : V) (hn : ‖n‖ = 1) :
    CliffordAlgebra.ι (QuadraticForm.ofRealInner V) x *
        CliffordAlgebra.ι (QuadraticForm.ofRealInner V) n =
      algebraMap ℝ (CliffordAlgebra (QuadraticForm.ofRealInner V)) ⟪x, n⟫ +
        CliffordAlgebra.bivector (QuadraticForm.ofRealInner V) x n ∧
    CliffordAlgebra.ι (QuadraticForm.ofRealInner V) x *
        CliffordAlgebra.ι (QuadraticForm.ofRealInner V) n ∈
      LinearMap.range
          (Algebra.linearMap ℝ (CliffordAlgebra (QuadraticForm.ofRealInner V))) ⊔
        LinearMap.range (CliffordAlgebra.bivectorExterior (QuadraticForm.ofRealInner V)) ∧
    CliffordAlgebra.bivector (QuadraticForm.ofRealInner V) x n *
        CliffordAlgebra.ι (QuadraticForm.ofRealInner V) n ∈
      LinearMap.range (CliffordAlgebra.ι (QuadraticForm.ofRealInner V)) :=
  ⟨CliffordAlgebra.ι_mul_ι_ofRealInner x n, CliffordAlgebra.ι_mul_ι_mem_sup_bivector x n,
    (lemma1_grade_reduction x n hn).2⟩

/-- **Theorem 1 (Vector Invariance of the Clifford Julia Iteration)**: in a real inner product
space `V` with canonical Euclidean quadratic form `Q = QuadraticForm.ofRealInner V`, for all
`x, n, c ∈ V` with `n` a unit vector (`‖n‖ = 1`, equivalently `ι Q n * ι Q n = 1` via
`CliffordAlgebra.norm_eq_one_iff_ι_sq_one`) and every integer exponent `p ≥ 2`, the generalized
Clifford Julia operator `cliffordJuliaCl n c p x` remains inside the grade-1 vector subspace
`LinearMap.range (ι Q)`, agrees with `ι Q (cliffordJulia n c p x)` (making
`cliffordJulia n c p : V → V` well-defined), and its power term `(ι Q x * ι Q n) ^ p * ι Q n` is
a real linear combination of `ι Q n` and `(bivector Q x n) * ι Q n`. -/
theorem theorem1_vector_invariance {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (x n c : V) (hn : ‖n‖ = 1) (p : ℕ) (hp : 2 ≤ p) :
    cliffordJuliaCl n c p x ∈
      LinearMap.range (CliffordAlgebra.ι (QuadraticForm.ofRealInner V)) ∧
    CliffordAlgebra.ι (QuadraticForm.ofRealInner V) (cliffordJulia n c p x) =
      cliffordJuliaCl n c p x ∧
    ∃ a b : ℝ,
      (CliffordAlgebra.ι (QuadraticForm.ofRealInner V) x *
          CliffordAlgebra.ι (QuadraticForm.ofRealInner V) n) ^ p *
        CliffordAlgebra.ι (QuadraticForm.ofRealInner V) n =
        a • CliffordAlgebra.ι (QuadraticForm.ofRealInner V) n +
          b • (CliffordAlgebra.bivector (QuadraticForm.ofRealInner V) x n *
            CliffordAlgebra.ι (QuadraticForm.ofRealInner V) n) := by
  have hab := pow_ι_mul_ι_mul_ι_eq_of_two_le x n hn p hp
  have hpow := pow_ι_mul_ι_mul_ι_mem_range_ι_of_two_le x n hn p hp
  have hf :
      cliffordJuliaCl n c p x ∈
        LinearMap.range (CliffordAlgebra.ι (QuadraticForm.ofRealInner V)) := by
    rw [cliffordJuliaCl_apply]
    exact Submodule.add_mem _ hpow (LinearMap.mem_range_self _ c)
  exact ⟨hf, ι_cliffordJulia n c p x, hab⟩

/-- **Corollary 1 (Well-Defined Clifford Julia Dynamics)**: in a real inner product space `V`
with canonical Euclidean quadratic form `Q = QuadraticForm.ofRealInner V`, for any initial
vector `x₀ ∈ V`, shift `c ∈ V`, unit vector `n ∈ V` (`‖n‖ = 1`), and integer exponent `p ≥ 2`,
the map `cliffordJulia n c p : V → V` is well-defined on all of `V` and every iterate
`cliffordJuliaClOrbit n c p x₀ k` (`k : ℕ`) remains in the grade-1 vector subspace
`LinearMap.range (ι Q)` and equals `ι Q (cliffordJuliaOrbit n c p x₀ k)`. -/
theorem corollary1_wellDefined_dynamics {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (x₀ n c : V) (hn : ‖n‖ = 1) (p : ℕ) (hp : 2 ≤ p) :
    (∀ x : V,
      cliffordJuliaCl n c p x ∈
        LinearMap.range (CliffordAlgebra.ι (QuadraticForm.ofRealInner V)) ∧
      CliffordAlgebra.ι (QuadraticForm.ofRealInner V) (cliffordJulia n c p x) =
        cliffordJuliaCl n c p x) ∧
    (∀ k : ℕ,
      cliffordJuliaClOrbit n c p x₀ k ∈
        LinearMap.range (CliffordAlgebra.ι (QuadraticForm.ofRealInner V)) ∧
      CliffordAlgebra.ι (QuadraticForm.ofRealInner V) (cliffordJuliaOrbit n c p x₀ k) =
        cliffordJuliaClOrbit n c p x₀ k) := by
  refine ⟨fun x ↦ ?_, fun k ↦ ?_⟩
  · obtain ⟨hf, hι, _⟩ := theorem1_vector_invariance x n c hn p hp
    exact ⟨hf, hι⟩
  · induction k with
    | zero =>
      rw [cliffordJuliaOrbit_zero, cliffordJuliaClOrbit_zero]
      exact ⟨LinearMap.mem_range_self _ x₀, rfl⟩
    | succ m ih =>
      obtain ⟨_, hm⟩ := ih
      rw [cliffordJuliaOrbit_succ, cliffordJuliaClOrbit_succ, ← hm, ← cliffordJuliaCl_apply]
      obtain ⟨hf, hι, _⟩ :=
        theorem1_vector_invariance (cliffordJuliaOrbit n c p x₀ m) n c hn p hp
      exact ⟨hf, hι⟩

end Section3

section Witnesses

/-- Non-degenerate 3D intended-domain witness: for `n = e₀`, `x = e₀ + 2 e₁ - e₂`, `c = e₂`,
and `p = 2` in `ℝ³`, the hypotheses `‖n‖ = 1` and `2 ≤ p` hold, the intermediate bivector
`bivector Q x n` is nonzero, the entire orbit remains in `ℝ³`, and the first iterate evaluates
to `-4 e₀ + 4 e₁ - e₂`. -/
theorem intended_domain_witness_real3 :
    let e := EuclideanSpace.basisFun (Fin 3) ℝ
    let n := e 0
    let x := e 0 + (2 : ℝ) • e 1 - e 2
    let c := e 2
    ‖n‖ = 1 ∧
      CliffordAlgebra.bivector (QuadraticForm.ofRealInner (EuclideanSpace ℝ (Fin 3))) x n ≠ 0 ∧
      (∀ k : ℕ,
        cliffordJuliaClOrbit n c 2 x k ∈
          LinearMap.range
            (CliffordAlgebra.ι (QuadraticForm.ofRealInner (EuclideanSpace ℝ (Fin 3))))) ∧
      cliffordJulia n c 2 x =
        (-4 : ℝ) • e 0 + (4 : ℝ) • e 1 + (-1 : ℝ) • e 2 := by
  intro e n x c
  have hn : ‖n‖ = 1 := e.orthonormal.1 0
  have hbiv :
      CliffordAlgebra.bivector (QuadraticForm.ofRealInner (EuclideanSpace ℝ (Fin 3))) x n ≠ 0 := by
    intro h0
    have hmul := congrArg
      (· * CliffordAlgebra.ι (QuadraticForm.ofRealInner (EuclideanSpace ℝ (Fin 3))) n) h0
    rw [zero_mul, CliffordAlgebra.bivector_mul_ι_ofRealInner hn] at hmul
    have hvec : x - ⟪x, n⟫ • n = 0 :=
      (CliffordAlgebra.ι_eq_zero_iff (QuadraticForm.ofRealInner (EuclideanSpace ℝ (Fin 3))) _).mp
        hmul
    have hinner := congrArg (fun v ↦ ⟪v, e 1⟫) hvec
    simp only [x, n, inner_zero_left, inner_sub_left, inner_add_left, inner_smul_left] at hinner
    norm_num at hinner
  obtain ⟨_, horb⟩ := corollary1_wellDefined_dynamics x n c hn 2 (le_refl 2)
  refine ⟨hn, hbiv, fun k ↦ (horb k).1, ?_⟩
  have hsq := cliffordJulia_sq_real3 x c
  have hx0 : x 0 = 1 := by
    simp [x, e]
  have hx1 : x 1 = 2 := by
    simp [x, e]
  have hx2 : x 2 = -1 := by
    simp [x, e]
  rw [hx0, hx1, hx2] at hsq
  rw [hsq]
  simp only [c]
  module

/-- Hypothesis-sharpness witness for `‖n‖ = 1`: in `ℝ²`, for the non-unit vector `n = 2 e₀`
(`‖n‖ = 2 ≠ 1`) and `x = e₁`, the unit-vector grade-reduction identity
`(bivector Q x n) * ι Q n = ι Q (x - ⟪x, n⟫ • n)` fails. -/
theorem sharpness_nonunit_grade_reduction :
    let e := EuclideanSpace.basisFun (Fin 2) ℝ
    let n := (2 : ℝ) • e 0
    let x := e 1
    ‖n‖ ≠ 1 ∧
      CliffordAlgebra.bivector (QuadraticForm.ofRealInner (EuclideanSpace ℝ (Fin 2))) x n *
          CliffordAlgebra.ι (QuadraticForm.ofRealInner (EuclideanSpace ℝ (Fin 2))) n ≠
        CliffordAlgebra.ι (QuadraticForm.ofRealInner (EuclideanSpace ℝ (Fin 2)))
          (x - ⟪x, n⟫ • n) := by
  intro e n x
  have hnorm : ‖n‖ = 2 := by
    rw [norm_smul, Real.norm_ofNat, e.orthonormal.1 0, mul_one]
  refine ⟨by rw [hnorm]; norm_num, fun heq ↦ ?_⟩
  rw [CliffordAlgebra.bivector_mul_ι, QuadraticForm.ofRealInner_eq_norm_sq, hnorm,
    QuadraticForm.polar_ofRealInner, ← mul_assoc, invOf_mul_self, one_mul,
    CliffordAlgebra.ι_inj] at heq
  have hinner := congrArg (fun v ↦ ⟪v, e 1⟫) heq
  simp only [x, n, inner_sub_left, inner_smul_left] at hinner
  norm_num at hinner

end Witnesses

end Papers.arxiv_2605_20252

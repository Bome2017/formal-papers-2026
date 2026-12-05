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

public import PaperLib.LinearAlgebra.CliffordAlgebra.InnerProduct

/-!
# Definitions and Orbit API for Clifford Julia Iterations

This module defines the generalized Clifford Julia operator and its discrete dynamical orbits on
a real inner product space `V` inside `CliffordAlgebra (QuadraticForm.ofRealInner V)`.

## Main declarations

- `Papers.arxiv_2605_20252.cliffordJuliaCl`: the Clifford-algebra expression
  `(ι Q x * ι Q n) ^ p * ι Q n + ι Q c`.
- `Papers.arxiv_2605_20252.cliffordJulia`: the vector-valued generalized Clifford Julia map
  `V → V` extracted via `CliffordAlgebra.ιInv`.
- `Papers.arxiv_2605_20252.ι_cliffordJulia`: faithful embedding identity showing
  `ι Q (cliffordJulia n c p x) = cliffordJuliaCl n c p x`.
- `Papers.arxiv_2605_20252.cliffordJuliaOrbit`,
  `Papers.arxiv_2605_20252.cliffordJuliaClOrbit`,
  `Papers.arxiv_2605_20252.ι_cliffordJuliaOrbit`: discrete orbits in `V` and in
  `CliffordAlgebra (QuadraticForm.ofRealInner V)` together with their grade-1 identification.

## Source correspondence

- Orgest Zaka, *Vector Invariance and Structural Closure of Julia-Type Iterations in Clifford
  Algebra* (`arXiv:2605.20252v1`), Sections 1–3.

## Formalization Notes

None.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2605_20252

section Definitions

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The Clifford-algebra expression `(ι Q x * ι Q n) ^ p * ι Q n + ι Q c` defining the
generalized Clifford Julia operator on a real inner product space `V`. -/
noncomputable def cliffordJuliaCl (n c : V) (p : ℕ) (x : V) :
    CliffordAlgebra (QuadraticForm.ofRealInner V) :=
  (CliffordAlgebra.ι (QuadraticForm.ofRealInner V) x *
      CliffordAlgebra.ι (QuadraticForm.ofRealInner V) n) ^ p *
    CliffordAlgebra.ι (QuadraticForm.ofRealInner V) n +
    CliffordAlgebra.ι (QuadraticForm.ofRealInner V) c

/-- Defining formula for `cliffordJuliaCl`. -/
theorem cliffordJuliaCl_def (n c : V) (p : ℕ) (x : V) :
    cliffordJuliaCl n c p x =
      (CliffordAlgebra.ι (QuadraticForm.ofRealInner V) x *
          CliffordAlgebra.ι (QuadraticForm.ofRealInner V) n) ^ p *
        CliffordAlgebra.ι (QuadraticForm.ofRealInner V) n +
        CliffordAlgebra.ι (QuadraticForm.ofRealInner V) c :=
  rfl

/-- Evaluation formula for `cliffordJuliaCl`. -/
@[simp]
theorem cliffordJuliaCl_apply (n c : V) (p : ℕ) (x : V) :
    cliffordJuliaCl n c p x =
      (CliffordAlgebra.ι (QuadraticForm.ofRealInner V) x *
          CliffordAlgebra.ι (QuadraticForm.ofRealInner V) n) ^ p *
        CliffordAlgebra.ι (QuadraticForm.ofRealInner V) n +
        CliffordAlgebra.ι (QuadraticForm.ofRealInner V) c :=
  rfl

/-- Every value `cliffordJuliaCl n c p x` belongs to the grade-1 vector subspace
`LinearMap.range (CliffordAlgebra.ι (QuadraticForm.ofRealInner V))`. -/
theorem cliffordJuliaCl_mem_range_ι (n c : V) (p : ℕ) (x : V) :
    cliffordJuliaCl n c p x ∈
      LinearMap.range (CliffordAlgebra.ι (QuadraticForm.ofRealInner V)) := by
  rw [cliffordJuliaCl_apply]
  exact Submodule.add_mem _
    (CliffordAlgebra.pow_ι_mul_ι_mul_ι_mem_range_ι_ofRealInner x n p)
    (LinearMap.mem_range_self _ c)

/-- When `‖n‖ = 1` and `2 ≤ p`, `(ι Q x * ι Q n) ^ p * ι Q n` lies in the real span of `ι Q n`
and `(bivector Q x n) * ι Q n`, proved by induction from `p = 2`. -/
theorem pow_ι_mul_ι_mul_ι_eq_of_two_le (x n : V) (hn : ‖n‖ = 1) (p : ℕ) (hp : 2 ≤ p) :
    ∃ a b : ℝ,
      (CliffordAlgebra.ι (QuadraticForm.ofRealInner V) x *
          CliffordAlgebra.ι (QuadraticForm.ofRealInner V) n) ^ p *
        CliffordAlgebra.ι (QuadraticForm.ofRealInner V) n =
        a • CliffordAlgebra.ι (QuadraticForm.ofRealInner V) n +
          b • (CliffordAlgebra.bivector (QuadraticForm.ofRealInner V) x n *
            CliffordAlgebra.ι (QuadraticForm.ofRealInner V) n) := by
  set Q := QuadraticForm.ofRealInner V
  set s : ℝ := ⟪x, n⟫
  set d : ℝ := s ^ 2 - ‖x‖ ^ 2
  have hprod :
      CliffordAlgebra.ι Q x * CliffordAlgebra.ι Q n =
        algebraMap ℝ (CliffordAlgebra Q) s + CliffordAlgebra.bivector Q x n :=
    CliffordAlgebra.ι_mul_ι_ofRealInner x n
  have hbiv_sq :
      CliffordAlgebra.bivector Q x n * CliffordAlgebra.bivector Q x n =
        algebraMap ℝ (CliffordAlgebra Q) d := by
    rw [CliffordAlgebra.bivector_mul_self_ofRealInner, hn, one_pow, mul_one]
  induction p, hp using Nat.le_induction with
  | base =>
    refine ⟨2 * s ^ 2 - ‖x‖ ^ 2, 2 * s, ?_⟩
    rw [sq, hprod, add_mul, mul_add, mul_add, add_mul, add_mul, add_mul]
    rw [← map_mul, ← Algebra.commutes s (CliffordAlgebra.bivector Q x n), hbiv_sq]
    rw [mul_assoc (algebraMap ℝ (CliffordAlgebra Q) s) (CliffordAlgebra.bivector Q x n)
      (CliffordAlgebra.ι Q n)]
    rw [← Algebra.smul_def, ← Algebra.smul_def, ← Algebra.smul_def]
    module
  | succ k hk ih =>
    obtain ⟨a, b, hab⟩ := ih
    refine ⟨a * s + b * d, a + b * s, ?_⟩
    calc
      (CliffordAlgebra.ι Q x * CliffordAlgebra.ι Q n) ^ (k + 1) * CliffordAlgebra.ι Q n
        = (CliffordAlgebra.ι Q x * CliffordAlgebra.ι Q n) *
            ((CliffordAlgebra.ι Q x * CliffordAlgebra.ι Q n) ^ k * CliffordAlgebra.ι Q n) := by
            rw [pow_succ', mul_assoc]
      _ = (algebraMap ℝ (CliffordAlgebra Q) s + CliffordAlgebra.bivector Q x n) *
            (a • CliffordAlgebra.ι Q n +
              b • (CliffordAlgebra.bivector Q x n * CliffordAlgebra.ι Q n)) := by
            rw [hab, hprod]
      _ = (a * s + b * d) • CliffordAlgebra.ι Q n +
            (a + b * s) • (CliffordAlgebra.bivector Q x n * CliffordAlgebra.ι Q n) := by
            rw [add_mul, mul_add, mul_add, mul_smul_comm, mul_smul_comm,
              mul_smul_comm, mul_smul_comm,
              ← mul_assoc (CliffordAlgebra.bivector Q x n) (CliffordAlgebra.bivector Q x n),
              hbiv_sq, ← Algebra.smul_def, ← Algebra.smul_def, ← Algebra.smul_def,
              smul_smul, smul_smul, smul_smul]
            module

/-- When `‖n‖ = 1` and `2 ≤ p`, `(ι Q x * ι Q n) ^ p * ι Q n` belongs to
`LinearMap.range (CliffordAlgebra.ι (QuadraticForm.ofRealInner V))`. -/
theorem pow_ι_mul_ι_mul_ι_mem_range_ι_of_two_le (x n : V) (hn : ‖n‖ = 1) (p : ℕ)
    (hp : 2 ≤ p) :
    (CliffordAlgebra.ι (QuadraticForm.ofRealInner V) x *
        CliffordAlgebra.ι (QuadraticForm.ofRealInner V) n) ^ p *
      CliffordAlgebra.ι (QuadraticForm.ofRealInner V) n ∈
      LinearMap.range (CliffordAlgebra.ι (QuadraticForm.ofRealInner V)) := by
  obtain ⟨a, b, hab⟩ := pow_ι_mul_ι_mul_ι_eq_of_two_le x n hn p hp
  rw [hab, CliffordAlgebra.bivector_mul_ι_ofRealInner hn]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (LinearMap.mem_range_self _ n))
    (Submodule.smul_mem _ _ (LinearMap.mem_range_self _ (x - ⟪x, n⟫ • n)))

/-- The vector-valued generalized Clifford Julia operator `V → V`, extracting the unique vector
representative of `cliffordJuliaCl n c p x` via `CliffordAlgebra.ιInv`. -/
noncomputable def cliffordJulia (n c : V) (p : ℕ) (x : V) : V :=
  CliffordAlgebra.ιInv (QuadraticForm.ofRealInner V) (cliffordJuliaCl n c p x)

/-- Defining formula for `cliffordJulia`. -/
theorem cliffordJulia_def (n c : V) (p : ℕ) (x : V) :
    cliffordJulia n c p x =
      CliffordAlgebra.ιInv (QuadraticForm.ofRealInner V) (cliffordJuliaCl n c p x) :=
  rfl

/-- Evaluation formula for `cliffordJulia`. -/
theorem cliffordJulia_apply (n c : V) (p : ℕ) (x : V) :
    cliffordJulia n c p x =
      CliffordAlgebra.ιInv (QuadraticForm.ofRealInner V) (cliffordJuliaCl n c p x) :=
  rfl

/-- Embedding `cliffordJulia n c p x` into `CliffordAlgebra (QuadraticForm.ofRealInner V)` recovers
`cliffordJuliaCl n c p x` identically. -/
@[simp]
theorem ι_cliffordJulia (n c : V) (p : ℕ) (x : V) :
    CliffordAlgebra.ι (QuadraticForm.ofRealInner V) (cliffordJulia n c p x) =
      cliffordJuliaCl n c p x := by
  rw [cliffordJulia_apply]
  exact CliffordAlgebra.ι_ιInv_of_mem (QuadraticForm.ofRealInner V)
    (cliffordJuliaCl_mem_range_ι n c p x)

/-- Uniqueness of the vector representative of `cliffordJuliaCl n c p x`. -/
theorem eq_cliffordJulia_of_ι_eq {n c x y : V} {p : ℕ}
    (h : CliffordAlgebra.ι (QuadraticForm.ofRealInner V) y = cliffordJuliaCl n c p x) :
    y = cliffordJulia n c p x := by
  apply CliffordAlgebra.ι_injective (QuadraticForm.ofRealInner V)
  rw [h, ι_cliffordJulia]

/-- Discrete vector orbit `x_{k+1} = cliffordJulia n c p x_k` in `V`. -/
noncomputable def cliffordJuliaOrbit (n c : V) (p : ℕ) (x₀ : V) : ℕ → V
  | 0 => x₀
  | k + 1 => cliffordJulia n c p (cliffordJuliaOrbit n c p x₀ k)

/-- Initial state of `cliffordJuliaOrbit`. -/
@[simp]
theorem cliffordJuliaOrbit_zero (n c : V) (p : ℕ) (x₀ : V) :
    cliffordJuliaOrbit n c p x₀ 0 = x₀ :=
  rfl

/-- Recursive step of `cliffordJuliaOrbit`. -/
@[simp]
theorem cliffordJuliaOrbit_succ (n c : V) (p : ℕ) (x₀ : V) (k : ℕ) :
    cliffordJuliaOrbit n c p x₀ (k + 1) =
      cliffordJulia n c p (cliffordJuliaOrbit n c p x₀ k) :=
  rfl

/-- Ambient Clifford-algebra orbit `X_{k+1} = (X_k * ι n) ^ p * ι n + ι c` initialized at
`X_0 = ι x_0`. -/
noncomputable def cliffordJuliaClOrbit (n c : V) (p : ℕ) (x₀ : V) :
    ℕ → CliffordAlgebra (QuadraticForm.ofRealInner V)
  | 0 => CliffordAlgebra.ι (QuadraticForm.ofRealInner V) x₀
  | k + 1 =>
      (cliffordJuliaClOrbit n c p x₀ k *
          CliffordAlgebra.ι (QuadraticForm.ofRealInner V) n) ^ p *
        CliffordAlgebra.ι (QuadraticForm.ofRealInner V) n +
        CliffordAlgebra.ι (QuadraticForm.ofRealInner V) c

/-- Initial state of `cliffordJuliaClOrbit`. -/
@[simp]
theorem cliffordJuliaClOrbit_zero (n c : V) (p : ℕ) (x₀ : V) :
    cliffordJuliaClOrbit n c p x₀ 0 =
      CliffordAlgebra.ι (QuadraticForm.ofRealInner V) x₀ :=
  rfl

/-- Recursive step of `cliffordJuliaClOrbit`. -/
@[simp]
theorem cliffordJuliaClOrbit_succ (n c : V) (p : ℕ) (x₀ : V) (k : ℕ) :
    cliffordJuliaClOrbit n c p x₀ (k + 1) =
      (cliffordJuliaClOrbit n c p x₀ k *
          CliffordAlgebra.ι (QuadraticForm.ofRealInner V) n) ^ p *
        CliffordAlgebra.ι (QuadraticForm.ofRealInner V) n +
        CliffordAlgebra.ι (QuadraticForm.ofRealInner V) c :=
  rfl

/-- At every step `k : ℕ`, the Clifford-algebra orbit `cliffordJuliaClOrbit n c p x₀ k` agrees
with the grade-1 embedding `ι Q (cliffordJuliaOrbit n c p x₀ k)`. -/
@[simp]
theorem ι_cliffordJuliaOrbit (n c : V) (p : ℕ) (x₀ : V) (k : ℕ) :
    CliffordAlgebra.ι (QuadraticForm.ofRealInner V) (cliffordJuliaOrbit n c p x₀ k) =
      cliffordJuliaClOrbit n c p x₀ k := by
  induction k with
  | zero =>
    rfl
  | succ k ih =>
    rw [cliffordJuliaOrbit_succ, ι_cliffordJulia, cliffordJuliaCl_apply,
      cliffordJuliaClOrbit_succ, ih]

end Definitions

end Papers.arxiv_2605_20252

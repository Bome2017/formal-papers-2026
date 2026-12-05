module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wentao Liu, "Some Eigenvalue Inequalities
   for the Schrödinger Operator on Integer Lattices", arXiv:2601.10523 (v1, 2026-01-15),
   https://arxiv.org/abs/2601.10523. Original paper copyright (c) 2026 Wentao Liu, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_10523.GraphCalculus
public import PaperLib.Combinatorics.WeightedGraph.Laplacian
public import Mathlib.Analysis.InnerProductSpace.Spectrum

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Weighted Lattice Hilbert Space and Dirichlet Schrödinger Spectrum on $\mathbb{Z}^n$

This module constructs the finite-dimensional weighted Hilbert space $\ell^2(\Omega, \rho)$ on a
finite lattice subset $\Omega \subset \mathbb{Z}^n$ (`Fin n → ℤ`) via `SimpleGraph.WeightedL2`
(`PaperLib.Combinatorics.WeightedGraph.Laplacian`), the self-adjoint weighted Dirichlet
Schrödinger operator $\widetilde{H} = \rho^{-1}(-\Delta + V)$ with zero exterior boundary
condition on `DiscreteBox.latticeVertexBoundary Ω`, its ascending spectrum
$0 < \lambda_0 \le \cdots \le \lambda_{|\Omega|-1}$, the Rayleigh quotient variational bound, and
the Dirichlet energy estimate $\sum_{x} \Gamma(u_i)(x) d_x \le \lambda_i$ for normalized
eigenfunctions.

## Main declarations

- `Papers.arxiv_2601_10523.latticeZeroExt`,
  `Papers.arxiv_2601_10523.latticeZeroExt_eq_zero_of_mem_latticeVertexBoundary`: zero extension
  of a function `Ω → ℝ` to `(Fin n → ℤ) → ℝ` vanishing on `DiscreteBox.latticeVertexBoundary Ω`.
- `Papers.arxiv_2601_10523.WeightedLatticeL2`: the real inner product space $\ell^2(\Omega, \rho)$
  with inner product $\langle f, g \rangle = \sum_{x \in \Omega} f(x) g(x) \rho(x) d_x$, defined as
  an abbreviation for `SimpleGraph.WeightedL2` with vertex weight $\sqrt{2n\rho(x)}$.
- `Papers.arxiv_2601_10523.weightedSchrodingerLin`: the self-adjoint linear operator
  $\widetilde{H} f(x) = \rho(x)^{-1}(-\Delta(\mathrm{ext}\, f)(x) + V(x) f(x))$ on
  `WeightedLatticeL2`.
- `Papers.arxiv_2601_10523.isSymmetric_weightedSchrodingerLin`,
  `Papers.arxiv_2601_10523.inner_weightedSchrodingerLin_self_pos`: symmetry and strict positive
  definiteness of $\widetilde{H}$ for $V \ge 0$ and $\rho > 0$.
- `Papers.arxiv_2601_10523.schrodingerEigenvalue`,
  `Papers.arxiv_2601_10523.schrodingerEigenfunction`,
  `Papers.arxiv_2601_10523.monotone_schrodingerEigenvalue`,
  `Papers.arxiv_2601_10523.schrodingerEigenvalue_pos`: ascending eigenvalues
  $0 < \lambda_0 \le \cdots \le \lambda_{|\Omega|-1}$ and orthonormal eigenfunctions.
- `Papers.arxiv_2601_10523.rayleigh_quotient_le`,
  `Papers.arxiv_2601_10523.sum_carreDuChamp_eigenfunction_le`: Rayleigh quotient lower bound and
  $\sum_{x \in B} \Gamma(u_i)(x) d_x \le \lambda_i$.

## Source correspondence

- `On_Schodinger_Equation.tex`:
  - Section 1 (`WeightedLatticeL2`, `weightedSchrodingerLin`, `schrodingerEigenvalue`,
    `latticeZeroExt_eq_zero_of_mem_latticeVertexBoundary`)
  - Section 3 (lines 356–360), eq. (3.1), and eq. (3.4) (`schrodingerEigenfunction_eq`,
    `sum_carreDuChamp_eigenfunction_le`, `rayleigh_quotient_le`)

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2601_10523

/-! ### Zero Extension Outside Finite Lattice Domains -/

section ZeroExtension

/-- Zero extension of a function `u : Ω → ℝ` on a finite subset `Ω : Finset (Fin n → ℤ)` to
the full integer lattice `(Fin n → ℤ) → ℝ`. -/
def latticeZeroExt {n : ℕ} (Ω : Finset (Fin n → ℤ)) (u : Ω → ℝ) (x : Fin n → ℤ) : ℝ :=
  if hx : x ∈ Ω then u ⟨x, hx⟩ else 0

/-- Definitional unfolding of `latticeZeroExt`. -/
lemma latticeZeroExt_def {n : ℕ} (Ω : Finset (Fin n → ℤ)) (u : Ω → ℝ) (x : Fin n → ℤ) :
    latticeZeroExt Ω u x = if hx : x ∈ Ω then u ⟨x, hx⟩ else 0 := rfl

@[simp]
lemma latticeZeroExt_mem {n : ℕ} {Ω : Finset (Fin n → ℤ)} (u : Ω → ℝ)
    {x : Fin n → ℤ} (hx : x ∈ Ω) :
    latticeZeroExt Ω u x = u ⟨x, hx⟩ := by
  simp only [latticeZeroExt_def, hx, ↓reduceDIte]

@[simp]
lemma latticeZeroExt_notMem {n : ℕ} {Ω : Finset (Fin n → ℤ)} (u : Ω → ℝ)
    {x : Fin n → ℤ} (hx : x ∉ Ω) :
    latticeZeroExt Ω u x = 0 :=
  dite_eq_right_iff.mpr fun h ↦ absurd h hx

/-- `latticeZeroExt Ω u` vanishes identically on the exterior vertex boundary
$\partial \Omega = \mathrm{DiscreteBox.latticeVertexBoundary}\;\Omega$. -/
lemma latticeZeroExt_eq_zero_of_mem_latticeVertexBoundary {n : ℕ}
    {Ω : Finset (Fin n → ℤ)} (u : Ω → ℝ) {y : Fin n → ℤ}
    (hy : y ∈ DiscreteBox.latticeVertexBoundary Ω) :
    latticeZeroExt Ω u y = 0 :=
  latticeZeroExt_notMem u (DiscreteBox.mem_latticeVertexBoundary.mp hy).1

/-- Evaluating `latticeZeroExt Ω u` at a subtype element `x : Ω` recovers `u x`. -/
lemma latticeZeroExt_coe {n : ℕ} {Ω : Finset (Fin n → ℤ)} (u : Ω → ℝ) (x : Ω) :
    latticeZeroExt Ω u x.1 = u x := by
  simp only [latticeZeroExt_def, x.2, ↓reduceDIte]

lemma latticeZeroExt_add {n : ℕ} (Ω : Finset (Fin n → ℤ)) (u v : Ω → ℝ) (x : Fin n → ℤ) :
    latticeZeroExt Ω (fun y ↦ u y + v y) x =
      latticeZeroExt Ω u x + latticeZeroExt Ω v x := by
  by_cases hx : x ∈ Ω <;> simp [hx]

lemma latticeZeroExt_sub {n : ℕ} (Ω : Finset (Fin n → ℤ)) (u v : Ω → ℝ) (x : Fin n → ℤ) :
    latticeZeroExt Ω (fun y ↦ u y - v y) x =
      latticeZeroExt Ω u x - latticeZeroExt Ω v x := by
  by_cases hx : x ∈ Ω <;> simp [hx]

lemma latticeZeroExt_smul {n : ℕ} (Ω : Finset (Fin n → ℤ)) (c : ℝ) (u : Ω → ℝ)
    (x : Fin n → ℤ) :
    latticeZeroExt Ω (fun y ↦ c * u y) x = c * latticeZeroExt Ω u x := by
  by_cases hx : x ∈ Ω <;> simp [hx]

lemma latticeZeroExt_sum {n : ℕ} {ι : Type*} (s : Finset ι) (Ω : Finset (Fin n → ℤ))
    (u : ι → Ω → ℝ) (x : Fin n → ℤ) :
    latticeZeroExt Ω (fun y ↦ ∑ i ∈ s, u i y) x =
      ∑ i ∈ s, latticeZeroExt Ω (u i) x := by
  by_cases hx : x ∈ Ω <;> simp [hx]

/-- Summing a function supported on `Ω` over `closedNeighborFinset G Ω` reduces to `Ω`. -/
lemma sum_closedNeighborFinset_eq_sum_omega {n : ℕ} (Ω : Finset (Fin n → ℤ))
    {F : (Fin n → ℤ) → ℝ} (hF : ∀ x ∉ Ω, F x = 0) :
    ∑ x ∈ closedNeighborFinset (SimpleGraph.intLatticeGraph n) Ω, F x = ∑ x ∈ Ω, F x := by
  refine (Finset.sum_subset (subset_closedNeighborFinset (SimpleGraph.intLatticeGraph n) Ω)
    fun x _ hxΩ ↦ hF x hxΩ).symm

end ZeroExtension

/-! ### Weighted Hilbert Space $\ell^2(\Omega, \rho)$ -/

section WeightedHilbertSpace

/-- Square-root vertex weight $\sqrt{2 n \rho(x)}$ used to instantiate `SimpleGraph.WeightedL2`
on $\Omega$. -/
noncomputable def vertexWeightSqrt (n : ℕ) (ρ : (Fin n → ℤ) → ℝ) (x : Fin n → ℤ) : ℝ :=
  Real.sqrt (ρ x * (2 * (n : ℝ)))

/-- Definitional unfolding of `vertexWeightSqrt`. -/
lemma vertexWeightSqrt_def (n : ℕ) (ρ : (Fin n → ℤ) → ℝ) (x : Fin n → ℤ) :
    vertexWeightSqrt n ρ x = Real.sqrt (ρ x * (2 * (n : ℝ))) := rfl

lemma vertexWeightSqrt_pos {n : ℕ} {Ω : Finset (Fin n → ℤ)}
    {ρ : (Fin n → ℤ) → ℝ} (hn : 0 < n) (hρ : ∀ x ∈ Ω, 0 < ρ x) (x : Ω) :
    0 < vertexWeightSqrt n ρ x.1 := by
  rw [vertexWeightSqrt_def]
  exact Real.sqrt_pos.mpr (mul_pos (hρ x.1 x.2) (by positivity))

lemma vertexWeightSqrt_sq {n : ℕ} {Ω : Finset (Fin n → ℤ)}
    {ρ : (Fin n → ℤ) → ℝ} (hρ : ∀ x ∈ Ω, 0 < ρ x) (x : Ω) :
    vertexWeightSqrt n ρ x.1 ^ 2 = ρ x.1 * (2 * (n : ℝ)) := by
  rw [vertexWeightSqrt_def]
  exact Real.sq_sqrt (mul_nonneg (hρ x.1 x.2).le (by positivity))

/-- The finite-dimensional real Hilbert space $\ell^2(\Omega, \rho)$ of functions `Ω → ℝ`
equipped with the weighted inner product
$\langle f, g \rangle = \sum_{x \in \Omega} f(x) g(x) \rho(x) (2n)$, realized via the canonical
`SimpleGraph.WeightedL2` carrier with vertex weight $\sqrt{2n\rho(x)}$. -/
abbrev WeightedLatticeL2 {n : ℕ} (Ω : Finset (Fin n → ℤ))
    (ρ : (Fin n → ℤ) → ℝ) (hn : 0 < n) (hρ : ∀ x ∈ Ω, 0 < ρ x) :=
  SimpleGraph.WeightedL2 (fun x : Ω ↦ vertexWeightSqrt n ρ x.1) (vertexWeightSqrt_pos hn hρ)

/-- Two elements of `WeightedLatticeL2` are equal if they agree pointwise on `Ω`. -/
theorem weightedLatticeL2_ext {n : ℕ} {Ω : Finset (Fin n → ℤ)}
    {ρ : (Fin n → ℤ) → ℝ} {hn : 0 < n} {hρ : ∀ x ∈ Ω, 0 < ρ x}
    {f g : WeightedLatticeL2 Ω ρ hn hρ} (h : ∀ x : Ω, f x = g x) : f = g :=
  SimpleGraph.weightedL2_ext h

lemma weightedLatticeL2_apply_zero {n : ℕ} {Ω : Finset (Fin n → ℤ)}
    {ρ : (Fin n → ℤ) → ℝ} {hn : 0 < n} {hρ : ∀ x ∈ Ω, 0 < ρ x} (x : Ω) :
    (0 : WeightedLatticeL2 Ω ρ hn hρ) x = 0 :=
  SimpleGraph.weightedL2_apply_zero x

lemma weightedLatticeL2_apply_add {n : ℕ} {Ω : Finset (Fin n → ℤ)}
    {ρ : (Fin n → ℤ) → ℝ} {hn : 0 < n} {hρ : ∀ x ∈ Ω, 0 < ρ x}
    (f g : WeightedLatticeL2 Ω ρ hn hρ) (x : Ω) :
    (f + g) x = f x + g x :=
  SimpleGraph.weightedL2_apply_add f g x

lemma weightedLatticeL2_apply_neg {n : ℕ} {Ω : Finset (Fin n → ℤ)}
    {ρ : (Fin n → ℤ) → ℝ} {hn : 0 < n} {hρ : ∀ x ∈ Ω, 0 < ρ x}
    (f : WeightedLatticeL2 Ω ρ hn hρ) (x : Ω) :
    (-f) x = -f x :=
  SimpleGraph.weightedL2_apply_neg f x

lemma weightedLatticeL2_apply_sub {n : ℕ} {Ω : Finset (Fin n → ℤ)}
    {ρ : (Fin n → ℤ) → ℝ} {hn : 0 < n} {hρ : ∀ x ∈ Ω, 0 < ρ x}
    (f g : WeightedLatticeL2 Ω ρ hn hρ) (x : Ω) :
    (f - g) x = f x - g x :=
  SimpleGraph.weightedL2_apply_sub f g x

lemma weightedLatticeL2_apply_smul {n : ℕ} {Ω : Finset (Fin n → ℤ)}
    {ρ : (Fin n → ℤ) → ℝ} {hn : 0 < n} {hρ : ∀ x ∈ Ω, 0 < ρ x}
    (c : ℝ) (f : WeightedLatticeL2 Ω ρ hn hρ) (x : Ω) :
    (c • f) x = c * f x :=
  SimpleGraph.weightedL2_apply_smul c f x

/-- Construct an element of `WeightedLatticeL2 Ω ρ hn hρ` from a function `f : Ω → ℝ`. -/
noncomputable def weightedLatticeL2OfFun {n : ℕ} (Ω : Finset (Fin n → ℤ))
    (ρ : (Fin n → ℤ) → ℝ) (hn : 0 < n) (hρ : ∀ x ∈ Ω, 0 < ρ x) (f : Ω → ℝ) :
    WeightedLatticeL2 Ω ρ hn hρ :=
  SimpleGraph.weightedL2OfFun (fun x : Ω ↦ vertexWeightSqrt n ρ x.1)
    (vertexWeightSqrt_pos hn hρ) f (hasSum_fintype _).summable

/-- Definitional unfolding of `weightedLatticeL2OfFun`. -/
lemma weightedLatticeL2OfFun_def {n : ℕ} (Ω : Finset (Fin n → ℤ))
    (ρ : (Fin n → ℤ) → ℝ) (hn : 0 < n) (hρ : ∀ x ∈ Ω, 0 < ρ x) (f : Ω → ℝ) :
    weightedLatticeL2OfFun Ω ρ hn hρ f =
      SimpleGraph.weightedL2OfFun (fun x : Ω ↦ vertexWeightSqrt n ρ x.1)
        (vertexWeightSqrt_pos hn hρ) f (hasSum_fintype _).summable := rfl

@[simp]
lemma weightedLatticeL2OfFun_apply {n : ℕ} (Ω : Finset (Fin n → ℤ))
    (ρ : (Fin n → ℤ) → ℝ) (hn : 0 < n) (hρ : ∀ x ∈ Ω, 0 < ρ x)
    (f : Ω → ℝ) (x : Ω) :
    weightedLatticeL2OfFun Ω ρ hn hρ f x = f x :=
  SimpleGraph.weightedL2OfFun_apply _ _ f _ x

/-- Linear isomorphism identifying `WeightedLatticeL2 Ω ρ hn hρ` with `Ω → ℝ`. -/
noncomputable def weightedLatticeL2Equiv {n : ℕ} (Ω : Finset (Fin n → ℤ))
    (ρ : (Fin n → ℤ) → ℝ) (hn : 0 < n) (hρ : ∀ x ∈ Ω, 0 < ρ x) :
    WeightedLatticeL2 Ω ρ hn hρ ≃ₗ[ℝ] (Ω → ℝ) where
  toFun f x := f x
  invFun := weightedLatticeL2OfFun Ω ρ hn hρ
  left_inv f := weightedLatticeL2_ext fun x ↦ weightedLatticeL2OfFun_apply Ω ρ hn hρ (fun y ↦ f y) x
  right_inv g := funext fun x ↦ weightedLatticeL2OfFun_apply Ω ρ hn hρ g x
  map_add' f₁ f₂ := funext fun x ↦ weightedLatticeL2_apply_add f₁ f₂ x
  map_smul' c f := funext fun x ↦ weightedLatticeL2_apply_smul c f x

/-- Definitional unfolding of `weightedLatticeL2Equiv`. -/
lemma weightedLatticeL2Equiv_def {n : ℕ} (Ω : Finset (Fin n → ℤ))
    (ρ : (Fin n → ℤ) → ℝ) (hn : 0 < n) (hρ : ∀ x ∈ Ω, 0 < ρ x)
    (f : WeightedLatticeL2 Ω ρ hn hρ) :
    weightedLatticeL2Equiv Ω ρ hn hρ f = fun x ↦ f x := rfl

noncomputable scoped instance instFiniteDimensionalWeightedLatticeL2 {n : ℕ}
    {Ω : Finset (Fin n → ℤ)} {ρ : (Fin n → ℤ) → ℝ} {hn : 0 < n}
    {hρ : ∀ x ∈ Ω, 0 < ρ x} :
    FiniteDimensional ℝ (WeightedLatticeL2 Ω ρ hn hρ) :=
  (weightedLatticeL2Equiv Ω ρ hn hρ).symm.finiteDimensional

/-- The dimension of `WeightedLatticeL2 Ω ρ hn hρ` equals `Ω.card`. -/
theorem finrank_weightedLatticeL2 {n : ℕ} (Ω : Finset (Fin n → ℤ))
    (ρ : (Fin n → ℤ) → ℝ) (hn : 0 < n) (hρ : ∀ x ∈ Ω, 0 < ρ x) :
    Module.finrank ℝ (WeightedLatticeL2 Ω ρ hn hρ) = Ω.card := by
  rw [(weightedLatticeL2Equiv Ω ρ hn hρ).finrank_eq, Module.finrank_pi, Fintype.card_coe]

@[simp]
lemma latticeZeroExt_weightedL2_add {n : ℕ} (Ω : Finset (Fin n → ℤ))
    (ρ : (Fin n → ℤ) → ℝ) (hn : 0 < n) (hρ : ∀ x ∈ Ω, 0 < ρ x)
    (f g : WeightedLatticeL2 Ω ρ hn hρ) (z : Fin n → ℤ) :
    latticeZeroExt Ω (f + g) z = latticeZeroExt Ω f z + latticeZeroExt Ω g z := by
  by_cases hz : z ∈ Ω <;> simp [hz]

@[simp]
lemma latticeZeroExt_weightedL2_smul {n : ℕ} (Ω : Finset (Fin n → ℤ))
    (ρ : (Fin n → ℤ) → ℝ) (hn : 0 < n) (hρ : ∀ x ∈ Ω, 0 < ρ x)
    (c : ℝ) (f : WeightedLatticeL2 Ω ρ hn hρ) (z : Fin n → ℤ) :
    latticeZeroExt Ω (c • f) z = c * latticeZeroExt Ω f z := by
  by_cases hz : z ∈ Ω <;> simp [hz]

/-- Explicit sum formula for the inner product in `WeightedLatticeL2`. -/
theorem weightedLatticeL2_inner_eq_sum {n : ℕ} {Ω : Finset (Fin n → ℤ)}
    {ρ : (Fin n → ℤ) → ℝ} {hn : 0 < n} {hρ : ∀ x ∈ Ω, 0 < ρ x}
    (f g : WeightedLatticeL2 Ω ρ hn hρ) :
    ⟪f, g⟫_ℝ = ∑ x : Ω, f x * g x * ρ x.1 * (2 * (n : ℝ)) := by
  rw [SimpleGraph.weightedL2_inner_eq_tsum, tsum_fintype]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [vertexWeightSqrt_sq hρ x]
  ring

/-- Sum formula for the inner product in `WeightedLatticeL2` indexed over `x ∈ Ω` via
`latticeZeroExt`. -/
theorem weightedLatticeL2_inner_eq_sum_omega {n : ℕ} {Ω : Finset (Fin n → ℤ)}
    {ρ : (Fin n → ℤ) → ℝ} {hn : 0 < n} {hρ : ∀ x ∈ Ω, 0 < ρ x}
    (f g : WeightedLatticeL2 Ω ρ hn hρ) :
    ⟪f, g⟫_ℝ =
      ∑ x ∈ Ω, latticeZeroExt Ω f x * latticeZeroExt Ω g x * ρ x * (2 * (n : ℝ)) := by
  rw [weightedLatticeL2_inner_eq_sum, ← Finset.sum_coe_sort Ω]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp

/-- Sum formula for the squared norm in `WeightedLatticeL2` indexed over `x ∈ Ω`. -/
theorem weightedLatticeL2_norm_sq_eq_sum_omega {n : ℕ} {Ω : Finset (Fin n → ℤ)}
    {ρ : (Fin n → ℤ) → ℝ} {hn : 0 < n} {hρ : ∀ x ∈ Ω, 0 < ρ x}
    (f : WeightedLatticeL2 Ω ρ hn hρ) :
    ‖f‖ ^ 2 = ∑ x ∈ Ω, latticeZeroExt Ω f x ^ 2 * ρ x * (2 * (n : ℝ)) := by
  rw [← real_inner_self_eq_norm_sq, weightedLatticeL2_inner_eq_sum_omega]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  ring

end WeightedHilbertSpace

/-! ### Self-Adjoint Dirichlet Schrödinger Operator and Spectrum -/

section SchrodingerOperator

/-- The weighted Dirichlet Schrödinger operator
$\widetilde{H} f(x) = \frac{1}{\rho(x)} (-\Delta(\mathrm{ext}\, f)(x) + V(x) f(x))$
on `WeightedLatticeL2 Ω ρ hn hρ`. -/
noncomputable def weightedSchrodingerLin {n : ℕ} (Ω : Finset (Fin n → ℤ))
    (V ρ : (Fin n → ℤ) → ℝ) (hn : 0 < n) (hρ : ∀ x ∈ Ω, 0 < ρ x) :
    WeightedLatticeL2 Ω ρ hn hρ →ₗ[ℝ] WeightedLatticeL2 Ω ρ hn hρ where
  toFun f := weightedLatticeL2OfFun Ω ρ hn hρ fun x : Ω ↦
    (-graphLaplacian (SimpleGraph.intLatticeGraph n) (latticeZeroExt Ω f) x.1 +
      V x.1 * f x) / ρ x.1
  map_add' f g := by
    ext x
    simp only [weightedLatticeL2OfFun_apply, weightedLatticeL2_apply_add]
    have hcoe : (⇑(f + g) : Ω → ℝ) = fun y ↦ f y + g y :=
      funext (weightedLatticeL2_apply_add f g)
    have hext :
        latticeZeroExt Ω (fun y ↦ f y + g y) =
          fun z ↦ latticeZeroExt Ω f z + latticeZeroExt Ω g z :=
      funext (latticeZeroExt_add Ω f g)
    rw [hcoe, hext, graphLaplacian_add]
    ring
  map_smul' c f := by
    ext x
    simp only [RingHom.id_apply, weightedLatticeL2OfFun_apply, weightedLatticeL2_apply_smul]
    have hcoe : (⇑(c • f) : Ω → ℝ) = fun y ↦ c * f y :=
      funext (weightedLatticeL2_apply_smul c f)
    have hext :
        latticeZeroExt Ω (fun y ↦ c * f y) = fun z ↦ c * latticeZeroExt Ω f z :=
      funext (latticeZeroExt_smul Ω c f)
    rw [hcoe, hext, graphLaplacian_smul]
    ring

/-- Definitional unfolding of `weightedSchrodingerLin`. -/
lemma weightedSchrodingerLin_def {n : ℕ} (Ω : Finset (Fin n → ℤ))
    (V ρ : (Fin n → ℤ) → ℝ) (hn : 0 < n) (hρ : ∀ x ∈ Ω, 0 < ρ x)
    (f : WeightedLatticeL2 Ω ρ hn hρ) :
    weightedSchrodingerLin Ω V ρ hn hρ f =
      weightedLatticeL2OfFun Ω ρ hn hρ fun x : Ω ↦
        (-graphLaplacian (SimpleGraph.intLatticeGraph n) (latticeZeroExt Ω f) x.1 +
          V x.1 * f x) / ρ x.1 := rfl

@[simp]
lemma weightedSchrodingerLin_apply {n : ℕ} (Ω : Finset (Fin n → ℤ))
    (V ρ : (Fin n → ℤ) → ℝ) (hn : 0 < n) (hρ : ∀ x ∈ Ω, 0 < ρ x)
    (f : WeightedLatticeL2 Ω ρ hn hρ) (x : Ω) :
    weightedSchrodingerLin Ω V ρ hn hρ f x =
      (-graphLaplacian (SimpleGraph.intLatticeGraph n) (latticeZeroExt Ω f) x.1 +
        V x.1 * f x) / ρ x.1 := by
  rw [weightedSchrodingerLin_def, weightedLatticeL2OfFun_apply]

/-- Quadratic/bilinear energy formula for `weightedSchrodingerLin`:
$\langle \widetilde{H} f, g \rangle =
  \sum_{x \in B} \Gamma(\mathrm{ext}\, f, \mathrm{ext}\, g)(x) d_x
  + \sum_{x \in \Omega} V(x) f(x) g(x) d_x$. -/
theorem inner_weightedSchrodingerLin_eq {n : ℕ} (Ω : Finset (Fin n → ℤ))
    (V ρ : (Fin n → ℤ) → ℝ) (hn : 0 < n) (hρ : ∀ x ∈ Ω, 0 < ρ x)
    (f g : WeightedLatticeL2 Ω ρ hn hρ) :
    ⟪weightedSchrodingerLin Ω V ρ hn hρ f, g⟫_ℝ =
      (∑ x ∈ closedNeighborFinset (SimpleGraph.intLatticeGraph n) Ω,
          carreDuChampBilin (SimpleGraph.intLatticeGraph n)
            (latticeZeroExt Ω f) (latticeZeroExt Ω g) x *
            ((SimpleGraph.intLatticeGraph n).degree x : ℝ)) +
        ∑ x ∈ Ω, V x * latticeZeroExt Ω f x * latticeZeroExt Ω g x * (2 * (n : ℝ)) := by
  set G := SimpleGraph.intLatticeGraph n
  rw [weightedLatticeL2_inner_eq_sum]
  have hterm :
      (∑ x : Ω,
          weightedSchrodingerLin Ω V ρ hn hρ f x * g x * ρ x.1 * (2 * (n : ℝ))) =
        (∑ x ∈ Ω,
            (-graphLaplacian G (latticeZeroExt Ω f) x) *
              latticeZeroExt Ω g x * (G.degree x : ℝ)) +
          ∑ x ∈ Ω, V x * latticeZeroExt Ω f x * latticeZeroExt Ω g x * (2 * (n : ℝ)) := by
    rw [← Finset.sum_coe_sort Ω (fun x ↦
        (-graphLaplacian G (latticeZeroExt Ω f) x) *
          latticeZeroExt Ω g x * (G.degree x : ℝ)),
      ← Finset.sum_coe_sort Ω (fun x ↦
        V x * latticeZeroExt Ω f x * latticeZeroExt Ω g x * (2 * (n : ℝ))),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [weightedSchrodingerLin_apply, latticeZeroExt_coe, latticeZeroExt_coe,
      SimpleGraph.intLatticeGraph_degree]
    have hne : ρ x.1 ≠ 0 := (hρ x.1 x.2).ne'
    push_cast
    field_simp [hne]
    ring
  rw [hterm]
  congr 1
  have hsupp_f : ∀ x ∉ Ω, latticeZeroExt Ω f x = 0 := fun x hx ↦ latticeZeroExt_notMem f hx
  have hsupp_g : ∀ x ∉ Ω,
      (-graphLaplacian G (latticeZeroExt Ω f) x) * latticeZeroExt Ω g x *
        (G.degree x : ℝ) = 0 := by
    intro x hx
    rw [latticeZeroExt_notMem g hx, mul_zero, zero_mul]
  rw [← sum_closedNeighborFinset_eq_sum_omega Ω hsupp_g]
  exact sum_neg_graphLaplacian_mul_eq_carreDuChampBilin G hsupp_f (latticeZeroExt Ω g)

/-- Symmetry (self-adjointness) of `weightedSchrodingerLin` on `WeightedLatticeL2`. -/
theorem isSymmetric_weightedSchrodingerLin {n : ℕ} (Ω : Finset (Fin n → ℤ))
    (V ρ : (Fin n → ℤ) → ℝ) (hn : 0 < n) (hρ : ∀ x ∈ Ω, 0 < ρ x) :
    (weightedSchrodingerLin Ω V ρ hn hρ).IsSymmetric := by
  intro f g
  rw [inner_weightedSchrodingerLin_eq, real_inner_comm, inner_weightedSchrodingerLin_eq]
  congr 1
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [carreDuChampBilin_symm]
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    ring

/-- Strict positivity of `⟪f, weightedSchrodingerLin Ω V ρ hn hρ f⟫_ℝ` for nonzero `f` when
`V ≥ 0` on `Ω`. -/
theorem inner_weightedSchrodingerLin_self_pos {n : ℕ} {Ω : Finset (Fin n → ℤ)}
    {V ρ : (Fin n → ℤ) → ℝ} (hn : 0 < n) (hV : ∀ x ∈ Ω, 0 ≤ V x)
    (hρ : ∀ x ∈ Ω, 0 < ρ x) {f : WeightedLatticeL2 Ω ρ hn hρ} (hf : f ≠ 0) :
    0 < ⟪f, weightedSchrodingerLin Ω V ρ hn hρ f⟫_ℝ := by
  set G := SimpleGraph.intLatticeGraph n
  set B := closedNeighborFinset G Ω
  set u := latticeZeroExt Ω f
  have heq :
      ⟪f, weightedSchrodingerLin Ω V ρ hn hρ f⟫_ℝ =
        (∑ x ∈ B, carreDuChamp G u x * (G.degree x : ℝ)) +
          ∑ x ∈ Ω, V x * u x ^ 2 * (2 * (n : ℝ)) := by
    have h1 :
        (∑ x ∈ B, carreDuChampBilin G u u x * (G.degree x : ℝ)) =
          ∑ x ∈ B, carreDuChamp G u x * (G.degree x : ℝ) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [carreDuChamp_eq_bilin]
    have h2 :
        (∑ x ∈ Ω, V x * u x * u x * (2 * (n : ℝ))) =
          ∑ x ∈ Ω, V x * u x ^ 2 * (2 * (n : ℝ)) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      ring
    rw [real_inner_comm]
    exact (inner_weightedSchrodingerLin_eq Ω V ρ hn hρ f f).trans (by rw [h1, h2])
  have hV_nonneg : 0 ≤ ∑ x ∈ Ω, V x * u x ^ 2 * (2 * (n : ℝ)) :=
    Finset.sum_nonneg fun x hx ↦ mul_nonneg (mul_nonneg (hV x hx) (sq_nonneg _)) (by positivity)
  have hGamma_nonneg : 0 ≤ ∑ x ∈ B, carreDuChamp G u x * (G.degree x : ℝ) :=
    Finset.sum_nonneg fun x _ ↦ mul_nonneg (carreDuChamp_nonneg G u x) (Nat.cast_nonneg _)
  by_contra hle
  push Not at hle
  have hGamma_zero : ∑ x ∈ B, carreDuChamp G u x * (G.degree x : ℝ) = 0 := by linarith
  have hterm_zero : ∀ x ∈ B, carreDuChamp G u x * (G.degree x : ℝ) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
      mul_nonneg (carreDuChamp_nonneg G u x) (Nat.cast_nonneg _)).mp hGamma_zero
  have hadj : ∀ x y : Fin n → ℤ, G.Adj x y → u x = u y := by
    intro x y hxy
    by_cases hxB : x ∈ B
    · have hcx := hterm_zero x hxB
      rw [carreDuChamp_mul_degree] at hcx
      have hsum0 : ∑ z ∈ G.neighborFinset x, (u z - u x) ^ 2 = 0 := by linarith
      have hy_nb : y ∈ G.neighborFinset x := (G.mem_neighborFinset x y).mpr hxy
      have hsq0 : (u y - u x) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 y hy_nb
      exact (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)).symm
    · have hxΩ : x ∉ Ω := fun h ↦ hxB (subset_closedNeighborFinset G Ω h)
      have hyΩ : y ∉ Ω := fun h ↦
        hxB ((mem_closedNeighborFinset G).mpr (Or.inr ⟨y, h, hxy.symm⟩))
      change latticeZeroExt Ω f x = latticeZeroExt Ω f y
      rw [latticeZeroExt_notMem f hxΩ, latticeZeroExt_notMem f hyΩ]
  have hconst : ∀ x y : Fin n → ℤ, u x = u y := by
    intro x y
    obtain ⟨w⟩ := (SimpleGraph.connected_intLatticeGraph n) x y
    induction w with
    | nil => rfl
    | @cons a b c hab _ ih => exact (hadj a b hab).trans ih
  have hΩ_ne : Ω.Nonempty := by
    by_contra hEmpty
    rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
    apply hf
    ext x
    have hx : x.1 ∈ (∅ : Finset (Fin n → ℤ)) := hEmpty ▸ x.2
    exact False.elim (Finset.notMem_empty x.1 hx)
  obtain ⟨x₀, hx₀⟩ := DiscreteBox.latticeInnerBoundary_nonempty_of_nonempty hn hΩ_ne
  obtain ⟨_, y₀, hy₀b, _⟩ := DiscreteBox.mem_latticeInnerBoundary.mp hx₀
  have hy₀Ω : y₀ ∉ Ω := (DiscreteBox.mem_latticeVertexBoundary.mp hy₀b).1
  apply hf
  ext x
  rw [weightedLatticeL2_apply_zero, ← latticeZeroExt_coe f x]
  change u x.1 = 0
  rw [hconst x.1 y₀]
  exact latticeZeroExt_notMem f hy₀Ω

/-- The $i$-th ascending eigenvalue $\lambda_i$ (`0`-indexed, $0 \le i < |\Omega|$) of the
Dirichlet Schrödinger operator $\widetilde{H}$ on $\Omega$. -/
noncomputable def schrodingerEigenvalue {n : ℕ} (Ω : Finset (Fin n → ℤ))
    (V ρ : (Fin n → ℤ) → ℝ) (hn : 0 < n) (hρ : ∀ x ∈ Ω, 0 < ρ x) (i : Fin Ω.card) : ℝ :=
  (isSymmetric_weightedSchrodingerLin Ω V ρ hn hρ).eigenvalues
    (finrank_weightedLatticeL2 Ω ρ hn hρ) i.rev

/-- Definitional unfolding of `schrodingerEigenvalue`. -/
lemma schrodingerEigenvalue_def {n : ℕ} (Ω : Finset (Fin n → ℤ))
    (V ρ : (Fin n → ℤ) → ℝ) (hn : 0 < n) (hρ : ∀ x ∈ Ω, 0 < ρ x) (i : Fin Ω.card) :
    schrodingerEigenvalue Ω V ρ hn hρ i =
      (isSymmetric_weightedSchrodingerLin Ω V ρ hn hρ).eigenvalues
        (finrank_weightedLatticeL2 Ω ρ hn hρ) i.rev := rfl

/-- The normalized eigenfunction $u_i \in \ell^2(\Omega, \rho)$ (`0`-indexed, $0 \le i < |\Omega|$)
associated with `schrodingerEigenvalue Ω V ρ hn hρ i`. -/
noncomputable def schrodingerEigenfunction {n : ℕ} (Ω : Finset (Fin n → ℤ))
    (V ρ : (Fin n → ℤ) → ℝ) (hn : 0 < n) (hρ : ∀ x ∈ Ω, 0 < ρ x) (i : Fin Ω.card) :
    WeightedLatticeL2 Ω ρ hn hρ :=
  (isSymmetric_weightedSchrodingerLin Ω V ρ hn hρ).eigenvectorBasis
    (finrank_weightedLatticeL2 Ω ρ hn hρ) i.rev

/-- Definitional unfolding of `schrodingerEigenfunction`. -/
lemma schrodingerEigenfunction_def {n : ℕ} (Ω : Finset (Fin n → ℤ))
    (V ρ : (Fin n → ℤ) → ℝ) (hn : 0 < n) (hρ : ∀ x ∈ Ω, 0 < ρ x) (i : Fin Ω.card) :
    schrodingerEigenfunction Ω V ρ hn hρ i =
      (isSymmetric_weightedSchrodingerLin Ω V ρ hn hρ).eigenvectorBasis
        (finrank_weightedLatticeL2 Ω ρ hn hρ) i.rev := rfl

/-- Ascending ordering of the Schrödinger eigenvalues:
$\lambda_0 \le \lambda_1 \le \cdots \le \lambda_{|\Omega|-1}$. -/
theorem monotone_schrodingerEigenvalue {n : ℕ} (Ω : Finset (Fin n → ℤ))
    (V ρ : (Fin n → ℤ) → ℝ) (hn : 0 < n) (hρ : ∀ x ∈ Ω, 0 < ρ x) :
    Monotone (schrodingerEigenvalue Ω V ρ hn hρ) := by
  intro i j hij
  rw [schrodingerEigenvalue_def, schrodingerEigenvalue_def]
  exact (isSymmetric_weightedSchrodingerLin Ω V ρ hn hρ).eigenvalues_antitone
    (finrank_weightedLatticeL2 Ω ρ hn hρ) (Fin.rev_le_rev.mpr hij)

/-- Strict positivity of every Dirichlet Schrödinger eigenvalue $\lambda_i > 0$ when $V \ge 0$
and $\rho > 0$. -/
theorem schrodingerEigenvalue_pos {n : ℕ} {Ω : Finset (Fin n → ℤ)}
    {V ρ : (Fin n → ℤ) → ℝ} (hn : 0 < n) (hV : ∀ x ∈ Ω, 0 ≤ V x)
    (hρ : ∀ x ∈ Ω, 0 < ρ x) (i : Fin Ω.card) :
    0 < schrodingerEigenvalue Ω V ρ hn hρ i := by
  rw [schrodingerEigenvalue_def]
  exact eigenvalue_pos_of_pos
    ((isSymmetric_weightedSchrodingerLin Ω V ρ hn hρ).hasEigenvalue_eigenvalues
      (finrank_weightedLatticeL2 Ω ρ hn hρ) i.rev)
    fun f hf ↦ by
      simpa using inner_weightedSchrodingerLin_self_pos hn hV hρ hf

/-- Orthonormality of the eigenfunctions `{u_i}` in `WeightedLatticeL2 Ω ρ hn hρ`. -/
theorem orthonormal_schrodingerEigenfunction {n : ℕ} (Ω : Finset (Fin n → ℤ))
    (V ρ : (Fin n → ℤ) → ℝ) (hn : 0 < n) (hρ : ∀ x ∈ Ω, 0 < ρ x) :
    Orthonormal ℝ (schrodingerEigenfunction Ω V ρ hn hρ) := by
  have hcomp :
      schrodingerEigenfunction Ω V ρ hn hρ =
        ((isSymmetric_weightedSchrodingerLin Ω V ρ hn hρ).eigenvectorBasis
          (finrank_weightedLatticeL2 Ω ρ hn hρ)) ∘ Fin.rev :=
    funext (schrodingerEigenfunction_def Ω V ρ hn hρ)
  rw [hcomp]
  exact ((isSymmetric_weightedSchrodingerLin Ω V ρ hn hρ).eigenvectorBasis
    (finrank_weightedLatticeL2 Ω ρ hn hρ)).orthonormal.comp Fin.rev Fin.rev_injective

/-- Unit norm of each eigenfunction `u_i` in `WeightedLatticeL2`. -/
lemma norm_schrodingerEigenfunction {n : ℕ} (Ω : Finset (Fin n → ℤ))
    (V ρ : (Fin n → ℤ) → ℝ) (hn : 0 < n) (hρ : ∀ x ∈ Ω, 0 < ρ x) (i : Fin Ω.card) :
    ‖schrodingerEigenfunction Ω V ρ hn hρ i‖ = 1 :=
  (orthonormal_schrodingerEigenfunction Ω V ρ hn hρ).1 i

/-- Eigenvalue equation $\widetilde{H} u_i = \lambda_i u_i$ in `WeightedLatticeL2`. -/
theorem apply_schrodingerEigenfunction {n : ℕ} (Ω : Finset (Fin n → ℤ))
    (V ρ : (Fin n → ℤ) → ℝ) (hn : 0 < n) (hρ : ∀ x ∈ Ω, 0 < ρ x) (i : Fin Ω.card) :
    weightedSchrodingerLin Ω V ρ hn hρ (schrodingerEigenfunction Ω V ρ hn hρ i) =
      schrodingerEigenvalue Ω V ρ hn hρ i • schrodingerEigenfunction Ω V ρ hn hρ i := by
  rw [schrodingerEigenfunction_def, schrodingerEigenvalue_def]
  exact (isSymmetric_weightedSchrodingerLin Ω V ρ hn hρ).apply_eigenvectorBasis
    (finrank_weightedLatticeL2 Ω ρ hn hρ) i.rev

/-- Pointwise Schrödinger eigenvalue equation on $\Omega$:
$-\Delta(\mathrm{ext}\, u_i)(x) + V(x) u_i(x) = \lambda_i \rho(x) u_i(x)$ for every
$x \in \Omega$. -/
theorem schrodingerEigenfunction_eq {n : ℕ} (Ω : Finset (Fin n → ℤ))
    (V ρ : (Fin n → ℤ) → ℝ) (hn : 0 < n) (hρ : ∀ x ∈ Ω, 0 < ρ x)
    (i : Fin Ω.card) {x : Fin n → ℤ} (hx : x ∈ Ω) :
    -graphLaplacian (SimpleGraph.intLatticeGraph n)
        (latticeZeroExt Ω (schrodingerEigenfunction Ω V ρ hn hρ i)) x +
      V x * latticeZeroExt Ω (schrodingerEigenfunction Ω V ρ hn hρ i) x =
      schrodingerEigenvalue Ω V ρ hn hρ i * ρ x *
        latticeZeroExt Ω (schrodingerEigenfunction Ω V ρ hn hρ i) x := by
  have happ := DFunLike.congr_fun (apply_schrodingerEigenfunction Ω V ρ hn hρ i) ⟨x, hx⟩
  rw [weightedSchrodingerLin_apply, weightedLatticeL2_apply_smul] at happ
  rw [latticeZeroExt_mem _ hx]
  have hne : ρ x ≠ 0 := (hρ x hx).ne'
  calc -graphLaplacian (SimpleGraph.intLatticeGraph n)
          (latticeZeroExt Ω (schrodingerEigenfunction Ω V ρ hn hρ i)) x +
        V x * schrodingerEigenfunction Ω V ρ hn hρ i ⟨x, hx⟩
      = ((-graphLaplacian (SimpleGraph.intLatticeGraph n)
            (latticeZeroExt Ω (schrodingerEigenfunction Ω V ρ hn hρ i)) x +
          V x * schrodingerEigenfunction Ω V ρ hn hρ i ⟨x, hx⟩) / ρ x) * ρ x :=
          (div_mul_cancel₀ _ hne).symm
    _ = (schrodingerEigenvalue Ω V ρ hn hρ i *
          schrodingerEigenfunction Ω V ρ hn hρ i ⟨x, hx⟩) * ρ x := by rw [happ]
    _ = schrodingerEigenvalue Ω V ρ hn hρ i * ρ x *
          schrodingerEigenfunction Ω V ρ hn hρ i ⟨x, hx⟩ := by ring

/-- Dirichlet carré du champ bound for eigenfunctions:
$\sum_{x \in B} \Gamma(\mathrm{ext}\, u_i)(x) d_x \le \lambda_i$
when $V \ge 0$ on $\Omega$. -/
theorem sum_carreDuChamp_eigenfunction_le {n : ℕ} {Ω : Finset (Fin n → ℤ)}
    {V ρ : (Fin n → ℤ) → ℝ} (hn : 0 < n) (hV : ∀ x ∈ Ω, 0 ≤ V x)
    (hρ : ∀ x ∈ Ω, 0 < ρ x) (i : Fin Ω.card) :
    ∑ x ∈ closedNeighborFinset (SimpleGraph.intLatticeGraph n) Ω,
        carreDuChamp (SimpleGraph.intLatticeGraph n)
          (latticeZeroExt Ω (schrodingerEigenfunction Ω V ρ hn hρ i)) x *
          ((SimpleGraph.intLatticeGraph n).degree x : ℝ) ≤
      schrodingerEigenvalue Ω V ρ hn hρ i := by
  set u := schrodingerEigenfunction Ω V ρ hn hρ i
  set lam := schrodingerEigenvalue Ω V ρ hn hρ i
  have hinner : ⟪weightedSchrodingerLin Ω V ρ hn hρ u, u⟫_ℝ = lam := by
    rw [apply_schrodingerEigenfunction, inner_smul_left, conj_trivial,
      real_inner_self_eq_norm_sq, norm_schrodingerEigenfunction, one_pow, mul_one]
  rw [inner_weightedSchrodingerLin_eq] at hinner
  have hV_nonneg :
      0 ≤ ∑ x ∈ Ω, V x * latticeZeroExt Ω u x * latticeZeroExt Ω u x * (2 * (n : ℝ)) := by
    refine Finset.sum_nonneg fun x hx ↦ ?_
    have hsq : 0 ≤ latticeZeroExt Ω u x * latticeZeroExt Ω u x := mul_self_nonneg _
    have h1 : 0 ≤ V x * (latticeZeroExt Ω u x * latticeZeroExt Ω u x) :=
      mul_nonneg (hV x hx) hsq
    have h2 : 0 ≤ V x * latticeZeroExt Ω u x * latticeZeroExt Ω u x := by linarith
    exact mul_nonneg h2 (by positivity)
  have hgamma :
      (∑ x ∈ closedNeighborFinset (SimpleGraph.intLatticeGraph n) Ω,
          carreDuChamp (SimpleGraph.intLatticeGraph n) (latticeZeroExt Ω u) x *
            ((SimpleGraph.intLatticeGraph n).degree x : ℝ)) =
        ∑ x ∈ closedNeighborFinset (SimpleGraph.intLatticeGraph n) Ω,
          carreDuChampBilin (SimpleGraph.intLatticeGraph n)
            (latticeZeroExt Ω u) (latticeZeroExt Ω u) x *
            ((SimpleGraph.intLatticeGraph n).degree x : ℝ) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [carreDuChamp_eq_bilin]
  linarith

/-- Rayleigh quotient lower bound: for any `k < Ω.card` and any `φ : WeightedLatticeL2 Ω ρ hn hρ`
orthogonal to the first `k` eigenfunctions `{u_j}_{j < k}`,
$\lambda_k \|\varphi\|^2 \le \langle \varphi, \widetilde{H} \varphi \rangle$. -/
theorem rayleigh_quotient_le {n : ℕ} (Ω : Finset (Fin n → ℤ))
    (V ρ : (Fin n → ℤ) → ℝ) (hn : 0 < n) (hρ : ∀ x ∈ Ω, 0 < ρ x)
    {k : ℕ} (hk : k < Ω.card) (φ : WeightedLatticeL2 Ω ρ hn hρ)
    (horth : ∀ j : Fin k, ⟪φ, schrodingerEigenfunction Ω V ρ hn hρ ⟨j.1, by omega⟩⟫_ℝ = 0) :
    schrodingerEigenvalue Ω V ρ hn hρ ⟨k, hk⟩ * ‖φ‖ ^ 2 ≤
      ⟪φ, weightedSchrodingerLin Ω V ρ hn hρ φ⟫_ℝ := by
  let T := weightedSchrodingerLin Ω V ρ hn hρ
  let hT := isSymmetric_weightedSchrodingerLin Ω V ρ hn hρ
  let hdim := finrank_weightedLatticeL2 Ω ρ hn hρ
  let b := hT.eigenvectorBasis hdim
  have hnorm : ‖φ‖ ^ 2 = ∑ m : Fin Ω.card, (b.repr φ m) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← b.repr.inner_map_map, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [RCLike.inner_apply, conj_trivial, sq]
  have hquad :
      ⟪φ, T φ⟫_ℝ = ∑ m : Fin Ω.card, hT.eigenvalues hdim m * (b.repr φ m) ^ 2 := by
    rw [← b.repr.inner_map_map, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    dsimp only [b]
    rw [RCLike.inner_apply, conj_trivial, hT.eigenvectorBasis_apply_self_apply]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    ring
  rw [hnorm, hquad, Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  by_cases hm : m.rev.1 < k
  · have hrepr : b.repr φ m = 0 := by
      rw [b.repr_apply_apply, real_inner_comm]
      have hrev : m = m.rev.rev := (Fin.rev_rev m).symm
      rw [hrev]
      exact horth ⟨m.rev.1, hm⟩
    simp [hrepr]
  · have hle_idx : (⟨k, hk⟩ : Fin Ω.card) ≤ m.rev := by
      rw [Fin.le_def]
      exact Nat.le_of_not_lt hm
    have hle_eig : schrodingerEigenvalue Ω V ρ hn hρ ⟨k, hk⟩ ≤ hT.eigenvalues hdim m := by
      have hmono := monotone_schrodingerEigenvalue Ω V ρ hn hρ hle_idx
      simp_rw [schrodingerEigenvalue_def] at hmono
      rwa [Fin.rev_rev] at hmono
    exact mul_le_mul_of_nonneg_right hle_eig (sq_nonneg _)

end SchrodingerOperator

end Papers.arxiv_2601_10523

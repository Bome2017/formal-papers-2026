module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiqing Pan, Jiwei Jia, Lian Zhang,
   "Second-Order Area/Volume-Preserving PFEMs for Surface Diffusion via Simpson--Boole Geometric
   Identities", arXiv:2606.29195, https://arxiv.org/abs/2606.29195. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Lagrange

/-!
# Finite Difference Coefficients on Equidistant Nodes

This module formalizes the general finite-difference differentiation weights induced by Lagrange
polynomial interpolation on equidistant nodes and specializes them to the quadratic three-level
temporal derivative formulas used in the second-order area- and volume-preserving PFEMs.

## Main declarations

- `Papers.arxiv_2606_29195.equidistantNode`: equidistant nodes `x_j = j / k` for `j = 0, …, k`.
- `Papers.arxiv_2606_29195.equidistantLagrangeBasis`: Lagrange basis polynomial `l_j(x)` on the
  equidistant nodes `x_0, …, x_k`.
- `Papers.arxiv_2606_29195.harmonicSum`: partial harmonic sum `H_p = ∑_{i=1}^p i⁻¹`.
- `Papers.arxiv_2606_29195.fdCoeff`: explicit finite-difference differentiation coefficient
  `b_{n,j} = l_j'(x_n)`.
- `Papers.arxiv_2606_29195.poly_derivative_eq_sum_fdCoeff`: exact differentiation identity
  `f'(x_n) = ∑_{j=0}^k b_{n,j} f(x_j)` for every polynomial `f` of degree at most `k`.
- `Papers.arxiv_2606_29195.fdCoeff_unique`: uniqueness of the differentiation weights on
  polynomials of degree at most `k`.
- `Papers.arxiv_2606_29195.poly_time_derivative_eq_sum_fdCoeff`: rescaled temporal finite
  difference formula `g'(t_n) = (k τ)⁻¹ ∑_{j=0}^k b_{n,j} g(t_j)` on `t_j = t_0 + j τ`.
- `Papers.arxiv_2606_29195.quadTimeDerivLeft`, `quadTimeDerivMid`, `quadTimeDerivRight`:
  quadratic (`k = 2`) three-level velocity approximations at `t_{m-1}`, `t_m`, and `t_{m+1}`.

## Source correspondence

- `manuscript.tex` (`arXiv:2606.29195`), Section 2.2
  (`eq:D-mminus`, `eq:D-m`, `eq:D-mplus`) and Appendix A (`app:fd-coeff`).

## Formalization Notes

None.
-/

open Polynomial

namespace Papers.arxiv_2606_29195

@[expose] public section

/-- Equidistant node `x_j = j / k` on `[0, 1]` for `j ∈ {0, …, k}`. -/
def equidistantNode (F : Type*) [Field F] (k : ℕ) (j : Fin (k + 1)) : F :=
  (j : F) / (k : F)

theorem equidistantNode_def (F : Type*) [Field F] (k : ℕ) :
    equidistantNode F k = fun j : Fin (k + 1) ↦ (j : F) / (k : F) :=
  rfl

@[simp]
theorem equidistantNode_apply (F : Type*) [Field F] (k : ℕ) (j : Fin (k + 1)) :
    equidistantNode F k j = (j : F) / (k : F) :=
  rfl

/-- Lagrange basis polynomial `l_j(x)` associated with the equidistant nodes
`x_i = i / k` (`i = 0, …, k`). -/
noncomputable def equidistantLagrangeBasis (F : Type*) [Field F] (k : ℕ) (j : Fin (k + 1)) :
    F[X] :=
  Lagrange.basis Finset.univ (equidistantNode F k) j

theorem equidistantLagrangeBasis_def (F : Type*) [Field F] (k : ℕ) (j : Fin (k + 1)) :
    equidistantLagrangeBasis F k j = Lagrange.basis Finset.univ (equidistantNode F k) j :=
  rfl

/-- Partial harmonic sum `H_p = ∑_{i=1}^p i⁻¹` with `H_0 = 0`. -/
def harmonicSum (F : Type*) [Field F] (p : ℕ) : F :=
  ∑ i ∈ Finset.range p, ((i + 1 : ℕ) : F)⁻¹

theorem harmonicSum_def (F : Type*) [Field F] (p : ℕ) :
    harmonicSum F p = ∑ i ∈ Finset.range p, ((i + 1 : ℕ) : F)⁻¹ :=
  rfl

@[simp]
theorem harmonicSum_zero (F : Type*) [Field F] : harmonicSum F 0 = 0 := by
  simp [harmonicSum_def]

theorem harmonicSum_succ (F : Type*) [Field F] (p : ℕ) :
    harmonicSum F (p + 1) = harmonicSum F p + ((p + 1 : ℕ) : F)⁻¹ := by
  simp [harmonicSum_def, Finset.sum_range_succ]

/-- Explicit finite-difference coefficient `b_{n,j}` obtained by differentiating the `j`-th
Lagrange basis polynomial at the `n`-th equidistant node `x_n = n / k`. -/
def fdCoeff (F : Type*) [Field F] (k : ℕ) (n j : Fin (k + 1)) : F :=
  if j = n then
    (k : F) * (harmonicSum F n - harmonicSum F (k - n))
  else
    (k : F) * (((-1 : F) ^ ((n : ℤ) - (j : ℤ))) / ((n : F) - (j : F))) *
      ((Nat.choose k j : F) / (Nat.choose k n : F))

theorem fdCoeff_def (F : Type*) [Field F] (k : ℕ) (n j : Fin (k + 1)) :
    fdCoeff F k n j =
      if j = n then
        (k : F) * (harmonicSum F n - harmonicSum F (k - n))
      else
        (k : F) * (((-1 : F) ^ ((n : ℤ) - (j : ℤ))) / ((n : F) - (j : F))) *
          ((Nat.choose k j : F) / (Nat.choose k n : F)) :=
  rfl

private theorem injOn_equidistantNode (F : Type*) [Field F] [CharZero F] {k : ℕ} (hk : 1 ≤ k) :
    Set.InjOn (equidistantNode F k) (Finset.univ : Finset (Fin (k + 1))) := by
  intro i _ j _ hij
  have hk0 : (k : F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [equidistantNode_apply, div_eq_div_iff hk0 hk0, mul_eq_mul_right_iff, hk0,
    or_false] at hij
  exact Fin.ext (Nat.cast_injective hij)

private theorem injOn_natCast_fin (F : Type*) [Field F] [CharZero F] (k : ℕ) :
    Set.InjOn (fun i : Fin (k + 1) ↦ (i : F)) (Finset.univ : Finset (Fin (k + 1))) := by
  intro i _ j _ hij
  exact Fin.ext (Nat.cast_injective hij)

private noncomputable def intLagrangeBasis (F : Type*) [Field F] (k : ℕ) (j : Fin (k + 1)) :
    F[X] :=
  Lagrange.basis Finset.univ (fun i : Fin (k + 1) ↦ (i : F)) j

private theorem equidistantLagrangeBasis_eq_comp (F : Type*) [Field F] [CharZero F]
    {k : ℕ} (hk : 1 ≤ k) (j : Fin (k + 1)) :
    equidistantLagrangeBasis F k j =
      (intLagrangeBasis F k j).comp (Polynomial.C (k : F) * Polynomial.X) := by
  have hk0 : (k : F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdeg1 : (equidistantLagrangeBasis F k j).degree <
      (Finset.univ : Finset (Fin (k + 1))).card := by
    rw [equidistantLagrangeBasis_def, Lagrange.degree_basis (injOn_equidistantNode F hk)
      (Finset.mem_univ j)]
    simp only [Finset.card_univ, Fintype.card_fin, add_tsub_cancel_right]
    exact_mod_cast Nat.lt_succ_self k
  have hcx : (Polynomial.C (k : F) * Polynomial.X).degree = 1 := by
    rw [Polynomial.degree_mul, Polynomial.degree_C hk0, Polynomial.degree_X]
    rfl
  have hcx_pos : 0 < (Polynomial.C (k : F) * Polynomial.X).degree := by
    rw [hcx]; exact zero_lt_one
  have hdeg2 : ((intLagrangeBasis F k j).comp (Polynomial.C (k : F) * Polynomial.X)).degree <
      (Finset.univ : Finset (Fin (k + 1))).card := by
    rw [Polynomial.degree_comp hcx_pos, intLagrangeBasis,
      Lagrange.degree_basis (injOn_natCast_fin F k) (Finset.mem_univ j), hcx]
    simp only [Finset.card_univ, Fintype.card_fin, add_tsub_cancel_right, mul_one]
    exact_mod_cast Nat.lt_succ_self k
  refine Polynomial.eq_of_degrees_lt_of_eval_index_eq (s := Finset.univ)
    (injOn_equidistantNode F hk) hdeg1 hdeg2 ?_
  intro i _
  rw [equidistantLagrangeBasis_def, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, equidistantNode_apply, mul_div_cancel₀ _ hk0, intLagrangeBasis]
  change (Lagrange.basis Finset.univ (equidistantNode F k) j).eval (equidistantNode F k i) =
    (Lagrange.basis Finset.univ (fun m : Fin (k + 1) ↦ (m : F)) j).eval (i : F)
  by_cases hji : j = i
  · subst hji
    rw [Lagrange.eval_basis_self (injOn_equidistantNode F hk) (Finset.mem_univ j),
      Lagrange.eval_basis_self (injOn_natCast_fin F k) (Finset.mem_univ j)]
  · rw [Lagrange.eval_basis_of_ne (v := equidistantNode F k) hji (Finset.mem_univ i),
      Lagrange.eval_basis_of_ne (v := fun m : Fin (k + 1) ↦ (m : F)) hji (Finset.mem_univ i)]

private theorem derivative_equidistantLagrangeBasis_eval (F : Type*) [Field F] [CharZero F]
    {k : ℕ} (hk : 1 ≤ k) (n j : Fin (k + 1)) :
    (Polynomial.derivative (equidistantLagrangeBasis F k j)).eval (equidistantNode F k n) =
      (k : F) * (Polynomial.derivative (intLagrangeBasis F k j)).eval (n : F) := by
  have hk0 : (k : F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [equidistantLagrangeBasis_eq_comp F hk j, Polynomial.derivative_comp, Polynomial.eval_mul,
    Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    equidistantNode_apply, mul_div_cancel₀ _ hk0]
  have hder : Polynomial.derivative (Polynomial.C (k : F) * Polynomial.X) =
      Polynomial.C (k : F) := by
    simp
  rw [hder, Polynomial.eval_C, mul_comm]

private theorem sum_inv_sub_eq_harmonic (F : Type*) [Field F]
    (k : ℕ) (n : Fin (k + 1)) :
    ∑ m ∈ (Finset.univ : Finset (Fin (k + 1))).erase n, ((n : F) - (m : F))⁻¹ =
      harmonicSum F n - harmonicSum F (k - n) := by
  have hsplit : (Finset.univ : Finset (Fin (k + 1))).erase n =
      (Finset.univ.filter fun m : Fin (k + 1) ↦ m.1 < n.1) ∪
      (Finset.univ.filter fun m : Fin (k + 1) ↦ n.1 < m.1) := by
    ext m
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_filter,
      true_and]
    omega
  have hdisj : Disjoint (Finset.univ.filter fun m : Fin (k + 1) ↦ m.1 < n.1)
      (Finset.univ.filter fun m : Fin (k + 1) ↦ n.1 < m.1) := by
    rw [Finset.disjoint_filter]
    intro m _ h1 h2
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have hleft : ∑ m ∈ Finset.univ.filter (fun m : Fin (k + 1) ↦ m.1 < n.1), ((n : F) - (m : F))⁻¹ =
      harmonicSum F n := by
    rw [harmonicSum_def]
    refine Finset.sum_bij (fun m _ ↦ n.1 - (m.1 + 1)) ?_ ?_ ?_ ?_
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
      simp only [Finset.mem_range]; omega
    · intro m₁ hm₁ m₂ hm₂ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm₁ hm₂
      exact Fin.ext (by omega)
    · intro i hi
      simp only [Finset.mem_range] at hi
      refine ⟨⟨n.1 - (i + 1), by omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · dsimp; omega
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
      congr 1
      have hnat : n.1 - (m.1 + 1) + 1 + m.1 = n.1 := by omega
      have hcast : ((n.1 - (m.1 + 1) + 1 : ℕ) : F) + (m : F) = (n : F) := by
        simpa [Nat.cast_add] using congrArg (Nat.cast : ℕ → F) hnat
      exact sub_eq_iff_eq_add.mpr hcast.symm
  have hright : ∑ m ∈ Finset.univ.filter (fun m : Fin (k + 1) ↦ n.1 < m.1), ((n : F) - (m : F))⁻¹ =
      -harmonicSum F (k - n) := by
    rw [harmonicSum_def, ← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun m _ ↦ m.1 - (n.1 + 1)) ?_ ?_ ?_ ?_
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
      simp only [Finset.mem_range]; omega
    · intro m₁ hm₁ m₂ hm₂ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm₁ hm₂
      exact Fin.ext (by omega)
    · intro i hi
      simp only [Finset.mem_range] at hi
      refine ⟨⟨n.1 + 1 + i, by omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · dsimp; omega
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
      have hnat : m.1 - (n.1 + 1) + 1 + n.1 = m.1 := by omega
      have hcast : ((m.1 - (n.1 + 1) + 1 : ℕ) : F) + (n : F) = (m : F) := by
        simpa [Nat.cast_add] using congrArg (Nat.cast : ℕ → F) hnat
      have hsub : (n : F) - (m : F) = -((m.1 - (n.1 + 1) + 1 : ℕ) : F) := by
        rw [← hcast]; ring
      rw [hsub, inv_neg]
  calc (∑ m ∈ Finset.univ.filter (fun m : Fin (k + 1) ↦ m.1 < n.1), ((n : F) - (m : F))⁻¹) +
        (∑ m ∈ Finset.univ.filter (fun m : Fin (k + 1) ↦ n.1 < m.1), ((n : F) - (m : F))⁻¹)
      = harmonicSum F n + (-harmonicSum F (k - n)) := congrArg₂ (· + ·) hleft hright
    _ = harmonicSum F n - harmonicSum F (k - n) := (sub_eq_add_neg _ _).symm

private theorem eval_nodal_erase_natCast (F : Type*) [Field F] (k : ℕ) (p : Fin (k + 1)) :
    (Lagrange.nodal ((Finset.univ : Finset (Fin (k + 1))).erase p)
      (fun i : Fin (k + 1) ↦ (i : F))).eval (p : F) =
      (-1 : F) ^ (k - p.1) * (Nat.factorial p.1 : F) * (Nat.factorial (k - p.1) : F) := by
  rw [Lagrange.eval_nodal]
  have hsplit : (Finset.univ : Finset (Fin (k + 1))).erase p =
      (Finset.univ.filter fun m : Fin (k + 1) ↦ m.1 < p.1) ∪
      (Finset.univ.filter fun m : Fin (k + 1) ↦ p.1 < m.1) := by
    ext m
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_filter,
      true_and]
    omega
  have hdisj : Disjoint (Finset.univ.filter fun m : Fin (k + 1) ↦ m.1 < p.1)
      (Finset.univ.filter fun m : Fin (k + 1) ↦ p.1 < m.1) := by
    rw [Finset.disjoint_filter]
    intro m _ h1 h2
    omega
  rw [hsplit, Finset.prod_union hdisj]
  have hleft : ∏ m ∈ Finset.univ.filter (fun m : Fin (k + 1) ↦ m.1 < p.1), ((p : F) - (m : F)) =
      (Nat.factorial p.1 : F) := by
    have hfac : (Nat.factorial p.1 : F) = ∏ i ∈ Finset.range p.1, ((i + 1 : ℕ) : F) := by
      induction p.1 with
      | zero => simp
      | succ d ih =>
        rw [Nat.factorial_succ, Nat.cast_mul, ih, Finset.prod_range_succ, mul_comm]
    rw [hfac]
    refine Finset.prod_bij (fun m _ ↦ p.1 - (m.1 + 1)) ?_ ?_ ?_ ?_
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
      simp only [Finset.mem_range]; omega
    · intro m₁ hm₁ m₂ hm₂ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm₁ hm₂
      exact Fin.ext (by omega)
    · intro i hi
      simp only [Finset.mem_range] at hi
      refine ⟨⟨p.1 - (i + 1), by omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · dsimp; omega
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
      have hnat : p.1 - (m.1 + 1) + 1 + m.1 = p.1 := by omega
      have hcast : ((p.1 - (m.1 + 1) + 1 : ℕ) : F) + (m : F) = (p : F) := by
        simpa [Nat.cast_add] using congrArg (Nat.cast : ℕ → F) hnat
      exact sub_eq_iff_eq_add.mpr hcast.symm
  have hright : ∏ m ∈ Finset.univ.filter (fun m : Fin (k + 1) ↦ p.1 < m.1), ((p : F) - (m : F)) =
      (-1 : F) ^ (k - p.1) * (Nat.factorial (k - p.1) : F) := by
    have hfac : (Nat.factorial (k - p.1) : F) =
        ∏ i ∈ Finset.range (k - p.1), ((i + 1 : ℕ) : F) := by
      generalize k - p.1 = r
      induction r with
      | zero => simp
      | succ d ih =>
        rw [Nat.factorial_succ, Nat.cast_mul, ih, Finset.prod_range_succ, mul_comm]
    have hneg1 : (-1 : F) ^ (k - p.1) = ∏ _i ∈ Finset.range (k - p.1), (-1 : F) := by simp
    rw [hfac, hneg1, ← Finset.prod_mul_distrib]
    refine Finset.prod_bij (fun m _ ↦ m.1 - (p.1 + 1)) ?_ ?_ ?_ ?_
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
      simp only [Finset.mem_range]; omega
    · intro m₁ hm₁ m₂ hm₂ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm₁ hm₂
      exact Fin.ext (by omega)
    · intro i hi
      simp only [Finset.mem_range] at hi
      refine ⟨⟨p.1 + 1 + i, by omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · dsimp; omega
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
      have hnat : m.1 - (p.1 + 1) + 1 + p.1 = m.1 := by omega
      have hcast : ((m.1 - (p.1 + 1) + 1 : ℕ) : F) + (p : F) = (m : F) := by
        simpa [Nat.cast_add] using congrArg (Nat.cast : ℕ → F) hnat
      rw [← hcast]; ring
  calc (∏ m ∈ Finset.univ.filter (fun m : Fin (k + 1) ↦ m.1 < p.1), ((p : F) - (m : F))) *
        (∏ m ∈ Finset.univ.filter (fun m : Fin (k + 1) ↦ p.1 < m.1), ((p : F) - (m : F)))
      = (Nat.factorial p.1 : F) * ((-1 : F) ^ (k - p.1) * (Nat.factorial (k - p.1) : F)) :=
          congrArg₂ (· * ·) hleft hright
    _ = (-1 : F) ^ (k - p.1) * (Nat.factorial p.1 : F) * (Nat.factorial (k - p.1) : F) := by
          ring

private theorem derivative_intLagrangeBasis_eval (F : Type*) [Field F] [CharZero F]
    (k : ℕ) (n j : Fin (k + 1)) :
    (Polynomial.derivative (intLagrangeBasis F k j)).eval (n : F) =
      if j = n then
        harmonicSum F n - harmonicSum F (k - n)
      else
        (((-1 : F) ^ ((n : ℤ) - (j : ℤ))) / ((n : F) - (j : F))) *
          ((Nat.choose k j : F) / (Nat.choose k n : F)) := by
  let v : Fin (k + 1) → F := fun i ↦ (i : F)
  have hbasis : intLagrangeBasis F k j =
      Polynomial.C (Lagrange.nodalWeight Finset.univ v j) *
        Lagrange.nodal (Finset.univ.erase j) v := by
    rw [intLagrangeBasis, Lagrange.basis_eq_prod_sub_inv_mul_nodal_div (Finset.mem_univ j),
      Lagrange.nodal_erase_eq_nodal_div (Finset.mem_univ j)]
  rw [hbasis, Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
    Lagrange.nodalWeight_eq_eval_nodal_erase_inv]
  have hnw_ne : (Lagrange.nodal (Finset.univ.erase j) v).eval (v j) ≠ 0 := by
    rw [Lagrange.eval_nodal]
    refine Finset.prod_ne_zero_iff.mpr fun m hm ↦ ?_
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hm
    intro h0
    have h0' : (m : F) = (j : F) := (sub_eq_zero.mp h0).symm
    exact hm (Fin.ext (Nat.cast_injective h0'))
  split_ifs with hjn
  · subst hjn
    rw [Lagrange.derivative_nodal]
    simp only [← Polynomial.coe_evalRingHom, map_sum]
    have hterm : ∀ m ∈ (Finset.univ : Finset (Fin (k + 1))).erase j,
        (Polynomial.evalRingHom (v j))
            (Lagrange.nodal ((Finset.univ.erase j).erase m) v) =
          (Lagrange.nodal (Finset.univ.erase j) v).eval (v j) * ((j : F) - (m : F))⁻¹ := by
      intro m hm
      have hfac := Lagrange.nodal_eq_mul_nodal_erase (v := v) hm
      have heval := congrArg (Polynomial.eval (v j)) hfac
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C] at heval
      have hjm : (v j) - (v m) ≠ 0 := by
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hm
        intro h0
        have h0' : (m : F) = (j : F) := (sub_eq_zero.mp h0).symm
        exact hm (Fin.ext (Nat.cast_injective h0'))
      simp only [Polynomial.coe_evalRingHom]
      rw [heval, mul_right_comm, mul_inv_cancel₀ hjm, one_mul]
    change (Polynomial.eval (v j) (Lagrange.nodal (Finset.univ.erase j) v))⁻¹ *
        ∑ m ∈ (Finset.univ : Finset (Fin (k + 1))).erase j,
          (Polynomial.evalRingHom (v j))
            (Lagrange.nodal ((Finset.univ.erase j).erase m) v) = _
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ hnw_ne,
      one_mul, sum_inv_sub_eq_harmonic]
  · have hn_mem : n ∈ (Finset.univ : Finset (Fin (k + 1))).erase j :=
      Finset.mem_erase.mpr ⟨Ne.symm hjn, Finset.mem_univ n⟩
    have hfac := Lagrange.nodal_eq_mul_nodal_erase (v := v) hn_mem
    rw [hfac, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, one_mul]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C]
    have hvnn : (n : F) - v n = 0 := sub_self _
    rw [hvnn, zero_mul, add_zero]
    have hfac_n := Lagrange.nodal_eq_mul_nodal_erase (v := v)
      (Finset.mem_erase.mpr ⟨hjn, Finset.mem_univ j⟩)
    have heval_n := congrArg (Polynomial.eval (v n)) hfac_n
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C] at heval_n
    rw [Finset.erase_right_comm] at heval_n
    have hnj : (n : F) - (j : F) ≠ 0 := by
      intro h0
      have h0' : (j : F) = (n : F) := (sub_eq_zero.mp h0).symm
      exact hjn (Fin.ext (Nat.cast_injective h0'))
    have herase2 : (Lagrange.nodal ((Finset.univ.erase j).erase n) v).eval (v n) =
        (Lagrange.nodal (Finset.univ.erase n) v).eval (v n) / ((n : F) - (j : F)) := by
      rw [heval_n, show v n - v j = (n : F) - (j : F) by rfl]
      field_simp [hnj]
    have hj_id : (v j - v n) * (Lagrange.nodal ((Finset.univ.erase j).erase n) v).eval (v j) =
        (Lagrange.nodal (Finset.univ.erase j) v).eval (v j) := by
      have heval_j := congrArg (Polynomial.eval (v j)) hfac
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C] at heval_j
      exact heval_j.symm
    rw [hj_id, herase2]
    change ((Lagrange.nodal (Finset.univ.erase j) v).eval (j : F))⁻¹ *
        ((Lagrange.nodal (Finset.univ.erase n) v).eval (n : F) / ((n : F) - (j : F))) = _
    rw [eval_nodal_erase_natCast F k n, eval_nodal_erase_natCast F k j]
    have hfac_n_ne : (Nat.factorial n.1 : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfac_kn_ne : (Nat.factorial (k - n.1) : F) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfac_j_ne : (Nat.factorial j.1 : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfac_kj_ne : (Nat.factorial (k - j.1) : F) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hch_n : ((Nat.choose k n.1 : F) * (Nat.factorial n.1 : F)) *
        (Nat.factorial (k - n.1) : F) = (Nat.factorial k : F) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ n.2)
    have hch_j : ((Nat.choose k j.1 : F) * (Nat.factorial j.1 : F)) *
        (Nat.factorial (k - j.1) : F) = (Nat.factorial k : F) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ j.2)
    have hch_n_ne : (Nat.choose k n.1 : F) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_of_lt_succ n.2)).ne'
    have hsign : (-1 : F) ^ (k - n.1) / (-1 : F) ^ (k - j.1) =
        (-1 : F) ^ ((n : ℤ) - (j : ℤ)) := by
      have h1 : (-1 : F) ^ (k - n.1) = (-1 : F) ^ ((k - n.1 : ℕ) : ℤ) := (zpow_natCast _ _).symm
      have h2 : (-1 : F) ^ (k - j.1) = (-1 : F) ^ ((k - j.1 : ℕ) : ℤ) := (zpow_natCast _ _).symm
      rw [h1, h2, ← zpow_sub₀ (by norm_num : (-1 : F) ≠ 0)]
      have hexp : ((k - n.1 : ℕ) : ℤ) - ((k - j.1 : ℕ) : ℤ) = -((n : ℤ) - (j : ℤ)) := by
        have hnle : n.1 ≤ k := Nat.le_of_lt_succ n.2
        have hjle : j.1 ≤ k := Nat.le_of_lt_succ j.2
        omega
      rw [hexp, zpow_neg, ← inv_zpow, inv_neg, inv_one]
    have hbinom : ((Nat.factorial n.1 : F) * (Nat.factorial (k - n.1) : F)) /
        ((Nat.factorial j.1 : F) * (Nat.factorial (k - j.1) : F)) =
        (Nat.choose k j.1 : F) / (Nat.choose k n.1 : F) := by
      rw [div_eq_div_iff (mul_ne_zero hfac_j_ne hfac_kj_ne) hch_n_ne]
      calc (Nat.factorial n.1 : F) * (Nat.factorial (k - n.1) : F) * (Nat.choose k n.1 : F)
          = ((Nat.choose k n.1 : F) * (Nat.factorial n.1 : F)) *
              (Nat.factorial (k - n.1) : F) := by ring
        _ = (Nat.factorial k : F) := hch_n
        _ = ((Nat.choose k j.1 : F) * (Nat.factorial j.1 : F)) *
              (Nat.factorial (k - j.1) : F) := hch_j.symm
        _ = (Nat.choose k j.1 : F) *
              ((Nat.factorial j.1 : F) * (Nat.factorial (k - j.1) : F)) := by ring
    calc (((-1 : F) ^ (k - j.1) * (Nat.factorial j.1 : F) * (Nat.factorial (k - j.1) : F)))⁻¹ *
          (((-1 : F) ^ (k - n.1) * (Nat.factorial n.1 : F) * (Nat.factorial (k - n.1) : F)) /
            ((n : F) - (j : F)))
        = (((-1 : F) ^ (k - n.1) / (-1 : F) ^ (k - j.1)) / ((n : F) - (j : F))) *
            (((Nat.factorial n.1 : F) * (Nat.factorial (k - n.1) : F)) /
              ((Nat.factorial j.1 : F) * (Nat.factorial (k - j.1) : F))) := by
          field_simp [hfac_j_ne, hfac_kj_ne, hnj]
      _ = (((-1 : F) ^ ((n : ℤ) - (j : ℤ))) / ((n : F) - (j : F))) *
            ((Nat.choose k j.1 : F) / (Nat.choose k n.1 : F)) := by
          rw [hsign, hbinom]

/-- Explicit derivative formula `l_j'(x_n) = b_{n,j}` for the Lagrange basis on equidistant nodes
`x_i = i / k` (`1 ≤ k`). -/
theorem lagrangeBasis_derivative_eval_eq (F : Type*) [Field F] [CharZero F]
    {k : ℕ} (hk : 1 ≤ k) (n j : Fin (k + 1)) :
    (Polynomial.derivative (equidistantLagrangeBasis F k j)).eval (equidistantNode F k n) =
      fdCoeff F k n j := by
  rw [derivative_equidistantLagrangeBasis_eval F hk n j, derivative_intLagrangeBasis_eval F k n j,
    fdCoeff_def]
  split_ifs <;> ring

/-- Exact finite-difference differentiation formula `f'(x_n) = ∑_{j=0}^k b_{n,j} f(x_j)` for every
polynomial `f` of degree at most `k` on equidistant nodes `x_j = j / k`. -/
theorem poly_derivative_eq_sum_fdCoeff (F : Type*) [Field F] [CharZero F]
    {k : ℕ} (hk : 1 ≤ k) (n : Fin (k + 1)) {f : F[X]} (hf : f.degree ≤ k) :
    (Polynomial.derivative f).eval (equidistantNode F k n) =
      ∑ j : Fin (k + 1), fdCoeff F k n j * f.eval (equidistantNode F k j) := by
  have hdeg : f.degree < (Finset.univ : Finset (Fin (k + 1))).card := by
    simp only [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt hf (Nat.cast_lt.mpr (Nat.lt_succ_self k))
  have hinterp : f = ∑ j : Fin (k + 1),
      Polynomial.C (f.eval (equidistantNode F k j)) * equidistantLagrangeBasis F k j := by
    conv_lhs => rw [Lagrange.eq_interpolate (injOn_equidistantNode F hk) hdeg]
    rw [Lagrange.interpolate_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [equidistantLagrangeBasis_def]
  conv_lhs => rw [hinterp]
  simp only [← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Polynomial.coe_evalRingHom, Polynomial.derivative_mul, Polynomial.derivative_C,
    zero_mul, add_zero, Polynomial.eval_mul, Polynomial.eval_C,
    lagrangeBasis_derivative_eval_eq F hk n j, mul_comm]

/-- Uniqueness of the finite-difference weights `b_{n,j}`: any weights `c_j` reproducing
`f'(x_n) = ∑_{j=0}^k c_j f(x_j)` for all polynomials `f` of degree at most `k` must equal
`b_{n,j}`. -/
theorem fdCoeff_unique (F : Type*) [Field F] [CharZero F]
    {k : ℕ} (hk : 1 ≤ k) (n : Fin (k + 1)) (c : Fin (k + 1) → F)
    (hc : ∀ f : F[X], f.degree ≤ k →
      (Polynomial.derivative f).eval (equidistantNode F k n) =
        ∑ j : Fin (k + 1), c j * f.eval (equidistantNode F k j)) :
    c = fdCoeff F k n := by
  ext m
  have hdeg : (equidistantLagrangeBasis F k m).degree ≤ k := by
    rw [equidistantLagrangeBasis_def,
      Lagrange.degree_basis (injOn_equidistantNode F hk) (Finset.mem_univ m)]
    simp
  have h1 := hc (equidistantLagrangeBasis F k m) hdeg
  rw [lagrangeBasis_derivative_eval_eq F hk n m] at h1
  have h2 : ∑ j : Fin (k + 1),
      c j * (equidistantLagrangeBasis F k m).eval (equidistantNode F k j) = c m := by
    rw [Finset.sum_eq_single m]
    · rw [equidistantLagrangeBasis_def,
        Lagrange.eval_basis_self (injOn_equidistantNode F hk) (Finset.mem_univ m), mul_one]
    · intro j _ hjm
      rw [equidistantLagrangeBasis_def,
        Lagrange.eval_basis_of_ne (Ne.symm hjm) (Finset.mem_univ j), mul_zero]
    · intro hm
      exact absurd (Finset.mem_univ m) hm
  exact h2.symm.trans h1.symm

/-- Rescaled temporal finite-difference formula `g'(t_n) = (k τ)⁻¹ ∑_{j=0}^k b_{n,j} g(t_j)` on
uniform time nodes `t_j = t_0 + j τ` (`τ ≠ 0`) for any polynomial `g` of degree at most `k`. -/
theorem poly_time_derivative_eq_sum_fdCoeff (F : Type*) [Field F] [CharZero F]
    {k : ℕ} (hk : 1 ≤ k) (n : Fin (k + 1)) (t₀ τ : F) (hτ : τ ≠ 0)
    {g : F[X]} (hg : g.degree ≤ k) :
    (Polynomial.derivative g).eval (t₀ + (n : F) * τ) =
      ((k : F) * τ)⁻¹ * ∑ j : Fin (k + 1), fdCoeff F k n j * g.eval (t₀ + (j : F) * τ) := by
  have hk0 : (k : F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hktau : (k : F) * τ ≠ 0 := mul_ne_zero hk0 hτ
  let scale : F[X] := Polynomial.C t₀ + Polynomial.C ((k : F) * τ) * Polynomial.X
  let f : F[X] := g.comp scale
  have hlin : (Polynomial.C ((k : F) * τ) * Polynomial.X).degree = 1 := by
    rw [Polynomial.degree_mul, Polynomial.degree_C hktau, Polynomial.degree_X]
    rfl
  have hdeg_scale : scale.degree = 1 := by
    dsimp only [scale]
    rw [add_comm, Polynomial.degree_add_C (by rw [hlin]; exact zero_lt_one), hlin]
  have hpos_scale : 0 < scale.degree := by
    rw [hdeg_scale]; exact zero_lt_one
  have hf_deg : f.degree ≤ k := by
    dsimp only [f]
    rw [Polynomial.degree_comp hpos_scale, hdeg_scale, mul_one]
    exact hg
  have hderiv : Polynomial.derivative f =
      Polynomial.C ((k : F) * τ) * ((Polynomial.derivative g).comp scale) := by
    rw [Polynomial.derivative_comp]
    have hscale : Polynomial.derivative scale = Polynomial.C ((k : F) * τ) := by
      simp [scale]
    rw [hscale, mul_comm]
  have heval_node : ∀ j : Fin (k + 1),
      scale.eval (equidistantNode F k j) = t₀ + (j : F) * τ := by
    intro j
    simp only [scale, equidistantNode_apply, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_mul, Polynomial.eval_X]
    field_simp [hk0]
  have hmain := poly_derivative_eq_sum_fdCoeff F hk n hf_deg
  rw [hderiv, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, heval_node n] at hmain
  have hsum : ∑ j : Fin (k + 1), fdCoeff F k n j * f.eval (equidistantNode F k j) =
      ∑ j : Fin (k + 1), fdCoeff F k n j * g.eval (t₀ + (j : F) * τ) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.eval_comp, heval_node j]
  rw [hsum] at hmain
  rw [← hmain]
  field_simp [hktau]

/-- Explicit `k = 2` finite-difference weights at the left endpoint `n = 0`: `(-3, 4, -1)`. -/
theorem fdCoeff_two_zero (F : Type*) [Field F] [CharZero F] :
    fdCoeff F 2 0 0 = -3 ∧ fdCoeff F 2 0 1 = 4 ∧ fdCoeff F 2 0 2 = -1 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [fdCoeff_def, harmonicSum_succ]
    norm_num
  · simp only [fdCoeff_def, Fin.reduceEq, ↓reduceIte, Fin.val_zero, CharP.cast_eq_zero,
      Fin.val_one, Nat.cast_one, zero_sub, Nat.choose_one_right, Nat.choose_zero_right]
    norm_num
  · simp only [fdCoeff_def, Fin.reduceEq, ↓reduceIte, Fin.val_zero, CharP.cast_eq_zero,
      Fin.val_two, Nat.cast_ofNat, zero_sub, Nat.choose_self, Nat.choose_zero_right]
    norm_num

/-- Explicit `k = 2` finite-difference weights at the midpoint `n = 1`: `(-1, 0, 1)`. -/
theorem fdCoeff_two_one (F : Type*) [Field F] [CharZero F] :
    fdCoeff F 2 1 0 = -1 ∧ fdCoeff F 2 1 1 = 0 ∧ fdCoeff F 2 1 2 = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [fdCoeff_def, Fin.reduceEq, ↓reduceIte, Fin.val_one, Nat.cast_one, Fin.val_zero,
      CharP.cast_eq_zero, sub_zero, Nat.choose_zero_right, Nat.choose_one_right]
    norm_num
  · simp [fdCoeff_def, harmonicSum_succ]
  · simp only [fdCoeff_def, Fin.reduceEq, ↓reduceIte, Fin.val_one, Nat.cast_one, Fin.val_two,
      Nat.cast_ofNat, Nat.choose_self, Nat.choose_one_right]
    norm_num

/-- Explicit `k = 2` finite-difference weights at the right endpoint `n = 2`: `(1, -4, 3)`. -/
theorem fdCoeff_two_two (F : Type*) [Field F] [CharZero F] :
    fdCoeff F 2 2 0 = 1 ∧ fdCoeff F 2 2 1 = -4 ∧ fdCoeff F 2 2 2 = 3 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [fdCoeff_def, Fin.reduceEq, ↓reduceIte, Fin.val_two, Nat.cast_ofNat, Fin.val_zero,
      CharP.cast_eq_zero, sub_zero, Nat.choose_zero_right, Nat.choose_self]
    norm_num
  · simp only [fdCoeff_def, Fin.reduceEq, ↓reduceIte, Fin.val_two, Nat.cast_ofNat, Fin.val_one,
      Nat.cast_one, Nat.choose_one_right, Nat.choose_self]
    norm_num
  · simp [fdCoeff_def, harmonicSum_succ]
    norm_num

/-- Second-order backward endpoint temporal derivative approximation at `t_{m-1}`:
`∂_t X^{m-1} := (-X^{m+1} + 4 X^m - 3 X^{m-1}) / (2 τ)`. -/
noncomputable def quadTimeDerivLeft {E : Type*} [AddCommGroup E] [Module ℝ E]
    (τ : ℝ) (Xm1 Xm Xp1 : E) : E :=
  (2 * τ)⁻¹ • (-Xp1 + (4 : ℝ) • Xm - (3 : ℝ) • Xm1)

theorem quadTimeDerivLeft_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (τ : ℝ) (Xm1 Xm Xp1 : E) :
    quadTimeDerivLeft τ Xm1 Xm Xp1 = (2 * τ)⁻¹ • (-Xp1 + (4 : ℝ) • Xm - (3 : ℝ) • Xm1) :=
  rfl

/-- Centered Crank–Nicolson temporal derivative approximation at `t_m`:
`∂_t X^m := (X^{m+1} - X^{m-1}) / (2 τ)`. -/
noncomputable def quadTimeDerivMid {E : Type*} [AddCommGroup E] [Module ℝ E]
    (τ : ℝ) (Xm1 _Xm Xp1 : E) : E :=
  (2 * τ)⁻¹ • (Xp1 - Xm1)

theorem quadTimeDerivMid_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (τ : ℝ) (Xm1 Xm Xp1 : E) :
    quadTimeDerivMid τ Xm1 Xm Xp1 = (2 * τ)⁻¹ • (Xp1 - Xm1) :=
  rfl

/-- Second-order BDF2 temporal derivative approximation at `t_{m+1}`:
`∂_t X^{m+1} := (3 X^{m+1} - 4 X^m + X^{m-1}) / (2 τ)`. -/
noncomputable def quadTimeDerivRight {E : Type*} [AddCommGroup E] [Module ℝ E]
    (τ : ℝ) (Xm1 Xm Xp1 : E) : E :=
  (2 * τ)⁻¹ • ((3 : ℝ) • Xp1 - (4 : ℝ) • Xm + Xm1)

theorem quadTimeDerivRight_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (τ : ℝ) (Xm1 Xm Xp1 : E) :
    quadTimeDerivRight τ Xm1 Xm Xp1 = (2 * τ)⁻¹ • ((3 : ℝ) • Xp1 - (4 : ℝ) • Xm + Xm1) :=
  rfl

/-- The quadratic three-level temporal derivative formulas `quadTimeDerivLeft`,
`quadTimeDerivMid`, and `quadTimeDerivRight` arise directly from `fdCoeff ℝ 2`. -/
theorem quadTimeDeriv_eq_sum_fdCoeff (τ : ℝ) (x0 x1 x2 : ℝ) :
    quadTimeDerivLeft τ x0 x1 x2 =
      (2 * τ)⁻¹ * ∑ j : Fin 3, fdCoeff ℝ 2 0 j * ![x0, x1, x2] j ∧
    quadTimeDerivMid τ x0 x1 x2 =
      (2 * τ)⁻¹ * ∑ j : Fin 3, fdCoeff ℝ 2 1 j * ![x0, x1, x2] j ∧
    quadTimeDerivRight τ x0 x1 x2 =
      (2 * τ)⁻¹ * ∑ j : Fin 3, fdCoeff ℝ 2 2 j * ![x0, x1, x2] j := by
  obtain ⟨h00, h01, h02⟩ := fdCoeff_two_zero ℝ
  obtain ⟨h10, h11, h12⟩ := fdCoeff_two_one ℝ
  obtain ⟨h20, h21, h22⟩ := fdCoeff_two_two ℝ
  have hv0 : ![x0, x1, x2] 0 = x0 := rfl
  have hv1 : ![x0, x1, x2] 1 = x1 := rfl
  have hv2 : ![x0, x1, x2] 2 = x2 := rfl
  refine ⟨?_, ?_, ?_⟩
  · simp only [quadTimeDerivLeft_def, Fin.sum_univ_three, h00, h01, h02, hv0, hv1, hv2,
      smul_eq_mul]
    ring
  · simp only [quadTimeDerivMid_def, Fin.sum_univ_three, h10, h11, h12, hv0, hv1, hv2,
      smul_eq_mul]
    ring
  · simp only [quadTimeDerivRight_def, Fin.sum_univ_three, h20, h21, h22, hv0, hv1, hv2,
      smul_eq_mul]
    ring

end

end Papers.arxiv_2606_29195

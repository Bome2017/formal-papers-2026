module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahesh Ramani, "Spectral Theory of the
   Toroidal 3D Queen Graph", arXiv:2604.03842, https://arxiv.org/abs/2604.03842. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.BridgeSpectrum
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2604_03842.Graph

import Mathlib.Analysis.Fourier.ZMod
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Fourier Diagonalization and Eigenvalues of the Toroidal 3D Queen Graph

This module formalizes the Fourier diagonalization and adjacency spectrum of the toroidal
three-dimensional queen graph $G_n$ on $(\mathbb{Z}/n\mathbb{Z})^3$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2604_03842.queenOmega`: the primitive $n$-th root of unity
  $\omega = \exp(2\pi i / n)$.
* `Papers.arxiv_2604_03842.queenChar`: the additive Fourier character
  $\chi_a(x) = \omega^{a \cdot x}$ on $(\mathbb{Z}/n\mathbb{Z})^3$.
* `Papers.arxiv_2604_03842.queenEig`: the frequency eigenvalue function
  $\lambda(a) = n \mu(a) - 13$.
* `Papers.arxiv_2604_03842.adjMatrix_mulVec_queenChar`: proof that $\chi_a$ is an eigenvector of
  the adjacency matrix of $G_n$ with eigenvalue $\lambda(a)$ for every odd $n \ge 1$.
* `Papers.arxiv_2604_03842.queenChar_orthog`,
  `Papers.arxiv_2604_03842.linearIndependent_queenChar`,
  `Papers.arxiv_2604_03842.queenCharBasis`: character orthogonality, linear independence, and
  explicit Fourier eigenbasis of $(\mathbb{Z}/n\mathbb{Z})^3 \to \mathbb{C}$.
* `Papers.arxiv_2604_03842.charpoly_adjMatrix_queenGraph_complex`,
  `Papers.arxiv_2604_03842.charpoly_adjMatrix_queenGraph_real`,
  `Papers.arxiv_2604_03842.spectrumMultiset_queenGraph`,
  `Papers.arxiv_2604_03842.eigenvalueMultiplicity_queenGraph`: exact characteristic polynomial,
  real spectrum multiset, and eigenvalue multiplicities.
* `Papers.arxiv_2604_03842.mem_spectrumMultiset_queenGraph_iff`,
  `Papers.arxiv_2604_03842.mem_spectrumMultiset_queenGraph_arithmetic`,
  `Papers.arxiv_2604_03842.card_toFinset_spectrumMultiset_queenGraph_le`,
  `Papers.arxiv_2604_03842.zero_eigenvalue_mem_spectrumMultiset`,
  `Papers.arxiv_2604_03842.exists_queenMu_eq_zero`,
  `Papers.arxiv_2604_03842.neg_thirteen_mem_spectrumMultiset_queenGraph`,
  `Papers.arxiv_2604_03842.neg_thirteen_le_of_mem_spectrumMultiset_queenGraph`,
  `Papers.arxiv_2604_03842.min_eigenvalue_queenGraph`: arithmetic progression bound, at most 14
  distinct eigenvalues, zero-frequency eigenvalue $13(n-1)$, and minimum eigenvalue $-13$ for
  $n > 13$.

## Source correspondence

* Section 3: `queenOmega`, `queenChar`, `queenEig`.
* Theorem 3.1: `adjMatrix_mulVec_queenChar`, `charpoly_adjMatrix_queenGraph_complex`,
  `charpoly_adjMatrix_queenGraph_real`, `spectrumMultiset_queenGraph`,
  `eigenvalueMultiplicity_queenGraph`.
* Corollary 3.2: `mem_spectrumMultiset_queenGraph_iff`,
  `mem_spectrumMultiset_queenGraph_arithmetic`,
  `card_toFinset_spectrumMultiset_queenGraph_le`, `queenEig_zero_eq_degree`,
  `zero_eigenvalue_mem_spectrumMultiset`.
* Corollary 3.3: `exists_queenMu_eq_zero`, `neg_thirteen_mem_spectrumMultiset_queenGraph`,
  `neg_thirteen_le_of_mem_spectrumMultiset_queenGraph`, `min_eigenvalue_queenGraph`.
-/

@[expose] public section

open scoped Matrix Polynomial
open Module

namespace Papers.arxiv_2604_03842

/-! ### Primitive Root of Unity and Fourier Characters -/

/-- The standard primitive `n`-th root of unity `exp (2 * π * I / n)` in `ℂ`. -/
noncomputable def queenOmega (n : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / n)

/-- Definitional unfolding of `queenOmega`. -/
theorem queenOmega_def (n : ℕ) :
    queenOmega n = Complex.exp (2 * Real.pi * Complex.I / n) :=
  rfl

/-- Raising `queenOmega n` to `z.val` recovers `ZMod.stdAddChar z`. -/
theorem queenOmega_pow_val (n : ℕ) [NeZero n] (z : ZMod n) :
    queenOmega n ^ z.val = ZMod.stdAddChar z := by
  rw [queenOmega_def, ← Complex.exp_nat_mul]
  conv_rhs => rw [← ZMod.natCast_zmod_val z, ← Int.cast_natCast z.val, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

/-- The Fourier character on `(ZMod n) ^ 3` indexed by frequency `a : Fin 3 → ZMod n`. -/
noncomputable def queenChar (n : ℕ) [NeZero n] (a x : Fin 3 → ZMod n) : ℂ :=
  ZMod.stdAddChar (a ⬝ᵥ x)

/-- Definitional unfolding of `queenChar`. -/
theorem queenChar_def (n : ℕ) [NeZero n] (a x : Fin 3 → ZMod n) :
    queenChar n a x = ZMod.stdAddChar (a ⬝ᵥ x) :=
  rfl

/-- Power-of-root-of-unity formula for `queenChar`. -/
theorem queenChar_apply_eq_pow (n : ℕ) [NeZero n] (a x : Fin 3 → ZMod n) :
    queenChar n a x = queenOmega n ^ (a ⬝ᵥ x).val := by
  rw [queenChar_def, queenOmega_pow_val]

/-- Exponential formula for `queenChar`. -/
theorem queenChar_apply_eq_exp (n : ℕ) [NeZero n] (a x : Fin 3 → ZMod n) :
    queenChar n a x =
      Complex.exp (2 * Real.pi * Complex.I * ((a ⬝ᵥ x).val : ℂ) / n) := by
  rw [queenChar_apply_eq_pow, queenOmega_def, ← Complex.exp_nat_mul]
  congr 1
  ring

/-- The character at frequency `0` is identically `1`. -/
@[simp]
theorem queenChar_zero_left (n : ℕ) [NeZero n] (x : Fin 3 → ZMod n) :
    queenChar n 0 x = 1 := by
  simp [queenChar_def]

/-- Every Fourier character takes the value `1` at the origin `0`. -/
@[simp]
theorem queenChar_zero_right (n : ℕ) [NeZero n] (a : Fin 3 → ZMod n) :
    queenChar n a 0 = 1 := by
  simp [queenChar_def]

/-- Multiplicativity of `queenChar n a` with respect to addition in the second argument. -/
theorem queenChar_add_right (n : ℕ) [NeZero n] (a x y : Fin 3 → ZMod n) :
    queenChar n a (x + y) = queenChar n a x * queenChar n a y := by
  rw [queenChar_def, dotProduct_add, AddChar.map_add_eq_mul, queenChar_def, queenChar_def]

/-- Negating the argument conjugates `queenChar n a`. -/
theorem queenChar_neg_right (n : ℕ) [NeZero n] (a x : Fin 3 → ZMod n) :
    queenChar n a (-x) = star (queenChar n a x) := by
  rw [queenChar_def, queenChar_def, dotProduct_neg]
  have hpos : 0 < ringChar (ZMod n) := by
    rw [ZMod.ringChar_zmod_n]
    exact NeZero.pos n
  change ZMod.stdAddChar (-(a ⬝ᵥ x)) = (starRingEnd ℂ) (ZMod.stdAddChar (a ⬝ᵥ x))
  rw [AddChar.starComp_apply hpos, AddChar.inv_apply]

/-- Every value of `queenChar` is nonzero. -/
theorem queenChar_ne_zero (n : ℕ) [NeZero n] (a x : Fin 3 → ZMod n) :
    queenChar n a x ≠ 0 := by
  rw [queenChar_apply_eq_exp]
  exact Complex.exp_ne_zero _

/-! ### Frequency Eigenvalue Function -/

/-- The adjacency eigenvalue `n * μ(a) - 13` associated with frequency `a : Fin 3 → ZMod n`. -/
def queenEig (n : ℕ) (a : Fin 3 → ZMod n) : ℤ :=
  (n : ℤ) * (queenMu n a : ℤ) - 13

/-- Definitional unfolding of `queenEig`. -/
theorem queenEig_def (n : ℕ) (a : Fin 3 → ZMod n) :
    queenEig n a = (n : ℤ) * (queenMu n a : ℤ) - 13 :=
  rfl

/-- At the zero frequency, `queenEig n 0 = 13 * (n - 1)`. -/
@[simp]
theorem queenEig_zero (n : ℕ) :
    queenEig n 0 = 13 * ((n : ℤ) - 1) := by
  rw [queenEig_def, queenMu_zero]
  ring

/-- `queenEig` is invariant under the signed coordinate permutation action. -/
theorem queenEig_signedPermAct (n : ℕ) (g : SignedPerm3) (a : Fin 3 → ZMod n) :
    queenEig n (signedPermAct (ZMod n) g a) = queenEig n a := by
  rw [queenEig_def, queenEig_def, queenMu_signedPermAct]

/-- Every frequency eigenvalue is at least `-13`. -/
theorem queenEig_ge_neg_thirteen (n : ℕ) (a : Fin 3 → ZMod n) :
    -13 ≤ queenEig n a := by
  rw [queenEig_def]
  have h : 0 ≤ (n : ℤ) * (queenMu n a : ℤ) := by positivity
  omega

/-- Every frequency eigenvalue is at most `13 * (n - 1)`. -/
theorem queenEig_le (n : ℕ) (a : Fin 3 → ZMod n) :
    queenEig n a ≤ 13 * ((n : ℤ) - 1) := by
  rw [queenEig_def]
  have h : (queenMu n a : ℤ) ≤ 13 := by exact_mod_cast queenMu_le_thirteen n a
  nlinarith

/-! ### Fourier Diagonalization of the Adjacency Matrix -/

private lemma sum_Icc_stdAddChar (n : ℕ) [NeZero n] (z : ZMod n) :
    (∑ t ∈ Finset.Icc 1 (n - 1), ZMod.stdAddChar ((t : ZMod n) * z)) =
      if z = 0 then (n : ℂ) - 1 else -1 := by
  have hpos : 0 < n := NeZero.pos n
  have hbij :
      (∑ t ∈ Finset.Icc 1 (n - 1), ZMod.stdAddChar ((t : ZMod n) * z)) =
        ∑ y ∈ Finset.univ.erase (0 : ZMod n), ZMod.stdAddChar (y * z) := by
    refine Finset.sum_bij (fun t _ ↦ (t : ZMod n)) ?_ ?_ ?_ ?_
    · intro t ht
      rw [Finset.mem_Icc] at ht
      rw [Finset.mem_erase, and_iff_left (Finset.mem_univ _)]
      intro h0
      have hval := congrArg ZMod.val h0
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hval
      omega
    · intro t₁ ht₁ t₂ ht₂ h12
      rw [Finset.mem_Icc] at ht₁ ht₂
      have hval := congrArg ZMod.val h12
      rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
    · intro y hy
      rw [Finset.mem_erase, and_iff_left (Finset.mem_univ _)] at hy
      have hy0 : y.val ≠ 0 := fun hv ↦ hy ((ZMod.val_eq_zero y).mp hv)
      refine ⟨y.val, Finset.mem_Icc.mpr ⟨by omega, ?_⟩, ZMod.natCast_zmod_val y⟩
      have hlt : y.val < n := ZMod.val_lt y
      omega
    · intro _ _
      rfl
  have huniv :
      (∑ y : ZMod n, ZMod.stdAddChar (y * z)) =
        1 + ∑ y ∈ Finset.univ.erase (0 : ZMod n), ZMod.stdAddChar (y * z) := by
    rw [← Finset.add_sum_erase Finset.univ (fun y : ZMod n ↦ ZMod.stdAddChar (y * z))
      (Finset.mem_univ 0), zero_mul, AddChar.map_zero_eq_one]
  have hfull :
      (∑ y : ZMod n, ZMod.stdAddChar (y * z)) = if z = 0 then (n : ℂ) else 0 := by
    simpa [ZMod.card] using AddChar.sum_mulShift z (ZMod.isPrimitive_stdAddChar n)
  have hsub :
      (∑ y ∈ Finset.univ.erase (0 : ZMod n), ZMod.stdAddChar (y * z)) =
        (if z = 0 then (n : ℂ) else 0) - 1 := by
    linear_combination hfull - huniv
  rw [hbij, hsub]
  split_ifs <;> ring

/-- For every odd `n ≥ 1` and frequency `a : Fin 3 → ZMod n`, the Fourier character `queenChar n a`
is an eigenvector of `(queenGraph n).adjMatrix ℂ` with eigenvalue `(queenEig n a : ℂ)`. -/
theorem adjMatrix_mulVec_queenChar (n : ℕ) [NeZero n] (hodd : Odd n) (a : Fin 3 → ZMod n) :
    (queenGraph n).adjMatrix ℂ *ᵥ queenChar n a = (queenEig n a : ℂ) • queenChar n a := by
  ext x
  rw [SimpleGraph.adjMatrix_mulVec_apply, neighborFinset_queenGraph n x,
    Finset.sum_image (fun _ _ _ _ h ↦ add_right_injective x h), queenStepFinset_def]
  have hinj :
      Set.InjOn (fun p : (Fin 3 → ℤ) × ℕ ↦ (p.2 : ZMod n) • castVec n p.1)
        ↑(queenDirections ×ˢ Finset.Icc 1 (n - 1)) := by
    simpa [Finset.coe_product] using queenMove_injOn n hodd
  rw [Finset.sum_image hinj, Finset.sum_product]
  have hinner : ∀ u : Fin 3 → ℤ,
      (∑ t ∈ Finset.Icc 1 (n - 1),
        queenChar n a (x + (t : ZMod n) • castVec n u)) =
        queenChar n a x *
          if a ⬝ᵥ castVec n u = 0 then (n : ℂ) - 1 else -1 := by
    intro u
    have hterm : ∀ t : ℕ,
        queenChar n a (x + (t : ZMod n) • castVec n u) =
          queenChar n a x * ZMod.stdAddChar ((t : ZMod n) * (a ⬝ᵥ castVec n u)) := by
      intro t
      rw [queenChar_add_right, queenChar_def, queenChar_def, dotProduct_smul, smul_eq_mul]
    simp_rw [hterm, ← Finset.mul_sum, sum_Icc_stdAddChar]
  simp_rw [hinner, ← Finset.mul_sum, Finset.sum_ite]
  have hcompl :
      (queenDirections.filter fun u ↦ ¬a ⬝ᵥ castVec n u = 0).card + queenMu n a = 13 := by
    rw [queenMu_def, add_comm,
      Finset.card_filter_add_card_filter_not (fun u ↦ a ⬝ᵥ castVec n u = 0),
      queenDirections_card]
  have hcomplC :
      ((queenDirections.filter fun u ↦ ¬a ⬝ᵥ castVec n u = 0).card : ℂ) =
        13 - (queenMu n a : ℂ) := by
    have hZ :
        ((queenDirections.filter fun u ↦ ¬a ⬝ᵥ castVec n u = 0).card : ℂ) +
          (queenMu n a : ℂ) = 13 := by
      exact_mod_cast hcompl
    linear_combination hZ
  simp only [Finset.sum_const, nsmul_eq_mul, ← queenMu_def, hcomplC]
  rw [Pi.smul_apply, smul_eq_mul, queenEig_def]
  push_cast
  ring

/-! ### Character Orthogonality, Eigenbasis, and Characteristic Polynomial -/

private def fin3ZModEquiv (n : ℕ) : (Fin 3 → ZMod n) ≃ ZMod n × ZMod n × ZMod n where
  toFun x := (x 0, x 1, x 2)
  invFun p := ![p.1, p.2.1, p.2.2]
  left_inv x := by
    ext i
    fin_cases i <;> rfl
  right_inv p := by
    rcases p with ⟨x₀, x₁, x₂⟩
    rfl

private lemma sum_stdAddChar_dotProduct (n : ℕ) [NeZero n] (c : Fin 3 → ZMod n) :
    (∑ x : Fin 3 → ZMod n, ZMod.stdAddChar (c ⬝ᵥ x)) =
      if c = 0 then (n : ℂ) ^ 3 else 0 := by
  have hsum :
      (∑ x : Fin 3 → ZMod n, ZMod.stdAddChar (c ⬝ᵥ x)) =
        (∑ x₀ : ZMod n, ZMod.stdAddChar (x₀ * c 0)) *
        (∑ x₁ : ZMod n, ZMod.stdAddChar (x₁ * c 1)) *
        (∑ x₂ : ZMod n, ZMod.stdAddChar (x₂ * c 2)) := by
    refine Fintype.sum_equiv (fin3ZModEquiv n) _
      (fun p ↦ ZMod.stdAddChar (p.1 * c 0) * ZMod.stdAddChar (p.2.1 * c 1) *
        ZMod.stdAddChar (p.2.2 * c 2)) ?_ |>.trans ?_
    · intro x
      simp only [fin3ZModEquiv, Equiv.coe_fn_mk, dotProduct, Fin.sum_univ_three,
        AddChar.map_add_eq_mul]
      rw [mul_comm (c 0), mul_comm (c 1), mul_comm (c 2)]
    · simp only [Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul, mul_assoc]
  rw [hsum, AddChar.sum_mulShift (c 0) (ZMod.isPrimitive_stdAddChar n),
    AddChar.sum_mulShift (c 1) (ZMod.isPrimitive_stdAddChar n),
    AddChar.sum_mulShift (c 2) (ZMod.isPrimitive_stdAddChar n), ZMod.card]
  by_cases hc : c = 0
  · subst hc
    simp
    ring
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hc
    fin_cases i <;> dsimp at hi <;> simp [hc, hi]

/-- Discrete orthogonality of the Fourier characters `queenChar n` on `(ZMod n) ^ 3`. -/
theorem queenChar_orthog (n : ℕ) [NeZero n] (a b : Fin 3 → ZMod n) :
    (∑ x : Fin 3 → ZMod n, star (queenChar n a x) * queenChar n b x) =
      if a = b then (n : ℂ) ^ 3 else 0 := by
  have hterm : ∀ x : Fin 3 → ZMod n,
      star (queenChar n a x) * queenChar n b x = ZMod.stdAddChar ((b - a) ⬝ᵥ x) := by
    intro x
    rw [← queenChar_neg_right, queenChar_def, queenChar_def, ← AddChar.map_add_eq_mul,
      dotProduct_neg, sub_dotProduct, neg_add_eq_sub]
  simp_rw [hterm, sum_stdAddChar_dotProduct, sub_eq_zero, eq_comm (a := b)]

/-- The Fourier characters `queenChar n` form a `ℂ`-linearly independent family. -/
theorem linearIndependent_queenChar (n : ℕ) [NeZero n] :
    LinearIndependent ℂ (queenChar n) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg b
  have hsum : (∑ x : Fin 3 → ZMod n,
      star (queenChar n b x) * (∑ a : Fin 3 → ZMod n, g a • queenChar n a) x) = 0 := by
    rw [hg]
    simp
  have hcalc : (∑ x : Fin 3 → ZMod n,
      star (queenChar n b x) * (∑ a : Fin 3 → ZMod n, g a • queenChar n a) x) =
      g b * (n : ℂ) ^ 3 := by
    simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ a : Fin 3 → ZMod n,
        (∑ x : Fin 3 → ZMod n, star (queenChar n b x) * (g a * queenChar n a x)) =
          if b = a then g b * (n : ℂ) ^ 3 else 0 := by
      intro a
      have hmul : ∀ x : Fin 3 → ZMod n,
          star (queenChar n b x) * (g a * queenChar n a x) =
            g a * (star (queenChar n b x) * queenChar n a x) := fun x ↦ by ring
      simp_rw [hmul, ← Finset.mul_sum, queenChar_orthog]
      split_ifs with h
      · subst h; rfl
      · simp
    rw [Finset.sum_congr rfl fun a _ ↦ hinner a]
    simp
  have hn0 : (n : ℂ) ^ 3 ≠ 0 := pow_ne_zero 3 (Nat.cast_ne_zero.mpr (NeZero.ne n))
  exact (mul_eq_zero.mp (hcalc.symm.trans hsum)).resolve_right hn0

/-- The Fourier eigenbasis of `(Fin 3 → ZMod n) → ℂ` formed by the characters `queenChar n`. -/
noncomputable def queenCharBasis (n : ℕ) [NeZero n] :
    Basis (Fin 3 → ZMod n) ℂ ((Fin 3 → ZMod n) → ℂ) :=
  basisOfLinearIndependentOfCardEqFinrank (linearIndependent_queenChar n)
    (Module.finrank_fintype_fun_eq_card ℂ).symm

/-- The `a`-th basis vector of `queenCharBasis n` is `queenChar n a`. -/
@[simp, grind =]
theorem queenCharBasis_apply (n : ℕ) [NeZero n] (a : Fin 3 → ZMod n) :
    queenCharBasis n a = queenChar n a :=
  congrFun (coe_basisOfLinearIndependentOfCardEqFinrank (linearIndependent_queenChar n)
    (Module.finrank_fintype_fun_eq_card ℂ).symm) a

/-- Complex characteristic polynomial of `(queenGraph n).adjMatrix ℂ` for odd `n ≥ 1`. -/
theorem charpoly_adjMatrix_queenGraph_complex (n : ℕ) [NeZero n] (hodd : Odd n) :
    ((queenGraph n).adjMatrix ℂ).charpoly =
      ∏ a : Fin 3 → ZMod n, (Polynomial.X - Polynomial.C (queenEig n a : ℂ)) := by
  let b := queenCharBasis n
  let f : ((Fin 3 → ZMod n) → ℂ) →ₗ[ℂ] ((Fin 3 → ZMod n) → ℂ) :=
    ((queenGraph n).adjMatrix ℂ).toLin'
  have hmat : LinearMap.toMatrix b b f = Matrix.diagonal (fun a ↦ (queenEig n a : ℂ)) := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    change b.repr ((queenGraph n).adjMatrix ℂ *ᵥ b j) i =
      Matrix.diagonal (fun a ↦ (queenEig n a : ℂ)) i j
    rw [queenCharBasis_apply, adjMatrix_mulVec_queenChar n hodd j, ← queenCharBasis_apply n j,
      map_smul, Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
      Finsupp.single_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij, Ne.symm hij]
  rw [← Matrix.charpoly_toLin' ((queenGraph n).adjMatrix ℂ),
    ← LinearMap.charpoly_toMatrix f b, hmat, Matrix.charpoly_diagonal]

/-- Real characteristic polynomial of `(queenGraph n).adjMatrix ℝ` for odd `n ≥ 1`. -/
theorem charpoly_adjMatrix_queenGraph_real (n : ℕ) [NeZero n] (hodd : Odd n) :
    ((queenGraph n).adjMatrix ℝ).charpoly =
      ∏ a : Fin 3 → ZMod n, (Polynomial.X - Polynomial.C (queenEig n a : ℝ)) := by
  apply Polynomial.map_injective Complex.ofRealHom Complex.ofRealHom.injective
  have hadj :
      ((queenGraph n).adjMatrix ℝ).map Complex.ofRealHom = (queenGraph n).adjMatrix ℂ := by
    ext i j
    simp only [Matrix.map_apply, SimpleGraph.adjMatrix_apply]
    split_ifs <;> simp
  rw [← Matrix.charpoly_map, hadj, charpoly_adjMatrix_queenGraph_complex n hodd,
    Polynomial.map_prod]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  simp

/-- Real adjacency spectrum multiset of `queenGraph n` for odd `n ≥ 1`. -/
theorem spectrumMultiset_queenGraph (n : ℕ) [NeZero n] (hodd : Odd n) :
    (queenGraph n).spectrumMultiset =
      Multiset.map (fun a : Fin 3 → ZMod n ↦ (queenEig n a : ℝ)) Finset.univ.val := by
  rw [SimpleGraph.spectrumMultiset_def, charpoly_adjMatrix_queenGraph_real n hodd]
  have hprod :
      (∏ a : Fin 3 → ZMod n, (Polynomial.X - Polynomial.C (queenEig n a : ℝ))) =
        ((Finset.univ.val.map fun a : Fin 3 → ZMod n ↦ (queenEig n a : ℝ)).map
          fun r : ℝ ↦ Polynomial.X - Polynomial.C r).prod := by
    rw [Multiset.map_map]
    rfl
  rw [hprod, Polynomial.roots_multiset_prod_X_sub_C]

/-- Algebraic multiplicity of `θ : ℝ` as an adjacency eigenvalue of `queenGraph n` for odd
`n ≥ 1`. -/
theorem eigenvalueMultiplicity_queenGraph (n : ℕ) [NeZero n] (hodd : Odd n) (θ : ℝ) :
    (queenGraph n).eigenvalueMultiplicity θ =
      (Finset.univ.filter fun a : Fin 3 → ZMod n ↦ (queenEig n a : ℝ) = θ).card := by
  rw [SimpleGraph.eigenvalueMultiplicity_def, spectrumMultiset_queenGraph n hodd,
    Multiset.count_map]
  simpa [Finset.card_def, Finset.filter_val] using
    congrArg Multiset.card (Multiset.filter_congr
      (p := fun a : Fin 3 → ZMod n ↦ θ = (queenEig n a : ℝ))
      (q := fun a : Fin 3 → ZMod n ↦ (queenEig n a : ℝ) = θ) fun _ _ ↦ eq_comm)

/-! ### Spectral Corollaries -/

/-- A real number `θ` lies in `(queenGraph n).spectrumMultiset` if and only if `θ = queenEig n a`
for some frequency `a : Fin 3 → ZMod n`. -/
theorem mem_spectrumMultiset_queenGraph_iff (n : ℕ) [NeZero n] (hodd : Odd n) (θ : ℝ) :
    θ ∈ (queenGraph n).spectrumMultiset ↔ ∃ a : Fin 3 → ZMod n, (queenEig n a : ℝ) = θ := by
  rw [spectrumMultiset_queenGraph n hodd, Multiset.mem_map]
  simp only [Finset.mem_val, Finset.mem_univ, true_and]

/-- Every eigenvalue of `queenGraph n` has the form `k * n - 13` for some natural number
`k < 14`. -/
theorem mem_spectrumMultiset_queenGraph_arithmetic (n : ℕ) [NeZero n] (hodd : Odd n)
    {θ : ℝ} (hθ : θ ∈ (queenGraph n).spectrumMultiset) :
    ∃ k : ℕ, k < 14 ∧ θ = (k : ℝ) * (n : ℝ) - 13 := by
  obtain ⟨a, rfl⟩ := (mem_spectrumMultiset_queenGraph_iff n hodd θ).mp hθ
  refine ⟨queenMu n a, Nat.lt_succ_of_le (queenMu_le_thirteen n a), ?_⟩
  rw [queenEig_def]
  push_cast
  ring

/-- For odd `n ≥ 1`, `queenGraph n` has at most `14` distinct eigenvalues. -/
theorem card_toFinset_spectrumMultiset_queenGraph_le (n : ℕ) [NeZero n] (hodd : Odd n) :
    (queenGraph n).spectrumMultiset.toFinset.card ≤ 14 := by
  have hsub :
      (queenGraph n).spectrumMultiset.toFinset ⊆
        (Finset.range 14).image (fun k : ℕ ↦ (k : ℝ) * (n : ℝ) - 13) := by
    intro θ hθ
    rw [Multiset.mem_toFinset] at hθ
    obtain ⟨k, hk, rfl⟩ := mem_spectrumMultiset_queenGraph_arithmetic n hodd hθ
    exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩
  calc
    (queenGraph n).spectrumMultiset.toFinset.card
        ≤ ((Finset.range 14).image (fun k : ℕ ↦ (k : ℝ) * (n : ℝ) - 13)).card :=
      Finset.card_le_card hsub
    _ ≤ (Finset.range 14).card := Finset.card_image_le
    _ = 14 := Finset.card_range 14

/-- For odd `n ≥ 1`, the zero-frequency eigenvalue `queenEig n 0` equals the vertex degree
`13 * (n - 1)` of `queenGraph n`. -/
theorem queenEig_zero_eq_degree (n : ℕ) [NeZero n] (hodd : Odd n) (x : Fin 3 → ZMod n) :
    (queenEig n 0 : ℝ) = ((queenGraph n).degree x : ℝ) := by
  have hpos : 0 < n := NeZero.pos n
  rw [queenEig_zero, isRegularOfDegree_queenGraph n hodd x]
  push_cast [Nat.cast_sub hpos]
  ring

/-- For odd `n ≥ 1`, the regularity degree `13 * (n - 1)` belongs to
`(queenGraph n).spectrumMultiset`. -/
theorem zero_eigenvalue_mem_spectrumMultiset (n : ℕ) [NeZero n] (hodd : Odd n) :
    (13 * ((n : ℝ) - 1)) ∈ (queenGraph n).spectrumMultiset := by
  refine (mem_spectrumMultiset_queenGraph_iff n hodd _).mpr ⟨0, ?_⟩
  rw [queenEig_zero]
  push_cast
  ring

/-- When `13 < n`, there exists a frequency `a : Fin 3 → ZMod n` orthogonal to none of the 13
queen directions. -/
theorem exists_queenMu_eq_zero (n : ℕ) (hn : 13 < n) :
    ∃ a : Fin 3 → ZMod n, queenMu n a = 0 := by
  rcases n with _ | m
  · omega
  · let H := queenDirections.biUnion (hyperplaneFinset (m + 1))
    have hcard_le : H.card ≤ 13 * (m + 1) ^ 2 := by
      calc
        H.card ≤ ∑ u ∈ queenDirections, (hyperplaneFinset (m + 1) u).card :=
          Finset.card_biUnion_le
        _ = ∑ _u ∈ queenDirections, (m + 1) ^ 2 :=
          Finset.sum_congr rfl fun u hu ↦ card_hyperplaneFinset (m + 1) hu
        _ = 13 * (m + 1) ^ 2 := by rw [Finset.sum_const, queenDirections_card, smul_eq_mul]
    have hlt : H.card < (Finset.univ : Finset (Fin 3 → ZMod (m + 1))).card := by
      have hmul : 13 * (m + 1) ^ 2 < (m + 1) ^ 3 := by
        calc
          13 * (m + 1) ^ 2 < (m + 1) * (m + 1) ^ 2 :=
            Nat.mul_lt_mul_of_pos_right hn (by positivity)
          _ = (m + 1) ^ 3 := by ring
      have huniv : (Finset.univ : Finset (Fin 3 → ZMod (m + 1))).card = (m + 1) ^ 3 := by
        simp [ZMod.card]
      omega
    have hnot_sub : ¬(Finset.univ : Finset (Fin 3 → ZMod (m + 1))) ⊆ H := fun hsub ↦
      Nat.not_lt.mpr (Finset.card_le_card hsub) hlt
    obtain ⟨a, _, ha⟩ := Finset.not_subset.mp hnot_sub
    refine ⟨a, ?_⟩
    rw [queenMu_def, Finset.filter_eq_empty_iff.mpr ?_, Finset.card_empty]
    intro u hu hdot
    exact ha (Finset.mem_biUnion.mpr ⟨u, hu, (mem_hyperplaneFinset (m + 1) u a).mpr hdot⟩)

/-- When `13 < n` and `n` is odd, `-13` belongs to `(queenGraph n).spectrumMultiset`. -/
theorem neg_thirteen_mem_spectrumMultiset_queenGraph (n : ℕ) [NeZero n] (hn : 13 < n)
    (hodd : Odd n) :
    (-13 : ℝ) ∈ (queenGraph n).spectrumMultiset := by
  obtain ⟨a, ha⟩ := exists_queenMu_eq_zero n hn
  refine (mem_spectrumMultiset_queenGraph_iff n hodd (-13)).mpr ⟨a, ?_⟩
  rw [queenEig_def, ha]
  norm_num

/-- Every eigenvalue in `(queenGraph n).spectrumMultiset` is at least `-13`. -/
theorem neg_thirteen_le_of_mem_spectrumMultiset_queenGraph (n : ℕ) [NeZero n] (hodd : Odd n)
    {θ : ℝ} (hθ : θ ∈ (queenGraph n).spectrumMultiset) :
    (-13 : ℝ) ≤ θ := by
  obtain ⟨a, rfl⟩ := (mem_spectrumMultiset_queenGraph_iff n hodd θ).mp hθ
  have h : (-13 : ℤ) ≤ queenEig n a := queenEig_ge_neg_thirteen n a
  exact_mod_cast h

/-- When `13 < n` and `n` is odd, the minimum eigenvalue of `queenGraph n` is `-13`. -/
theorem min_eigenvalue_queenGraph (n : ℕ) [NeZero n] (hn : 13 < n) (hodd : Odd n) :
    (-13 : ℝ) ∈ (queenGraph n).spectrumMultiset ∧
      ∀ θ ∈ (queenGraph n).spectrumMultiset, (-13 : ℝ) ≤ θ :=
  ⟨neg_thirteen_mem_spectrumMultiset_queenGraph n hn hodd,
    fun _ hθ ↦ neg_thirteen_le_of_mem_spectrumMultiset_queenGraph n hodd hθ⟩

end Papers.arxiv_2604_03842

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Áron Juhász, Mihály Weiner,
   "Schatten norms and determinants of linear combinations of matrix tensor powers via virtual
   representations", arXiv:2609.04341, https://arxiv.org/abs/2609.04341. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SchattenNorm
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.InformationTheory.QuantumEntropy.QuantumChannels
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.LinearAlgebra.Matrix.Block
public import Papers.arxiv_2609_04341.Defs
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Power

import PaperLib.Analysis.Matrix.OrderedSchur
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Order.PiLex
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Elementary tensor-power identities, two-term determinants, and Helstrom error

This module formalizes the elementary tensor-power algebraic and spectral identities from the
introduction of `arXiv:2609.04341`:

1. Single-term tensor-power identities (`eq:one-term-trivial`): multiplicativity of Schatten
   `p`-quasinorms `‖A^{⊗ n}‖_p = ‖A‖_p^n` and the determinant power law
   `det(A^{⊗ n}) = det(A)^{n d^{n-1}}`.
2. Two-term determinant reduction (`eq:two-term-determinant`): for invertible `A₁`, grouping
   eigenvalues of `B = A₁⁻¹ A₂` by occupation vectors `α : Fin d → ℕ` with `∑ j, α j = n`
   expresses `det(t₁ A₁^{⊗ n} + t₂ A₂^{⊗ n})` as a product of `binom(n + d - 1, d - 1)`
   polynomial factors raised to multinomial exponents.
3. Binary and composite quantum hypothesis testing (`eq:helstrom` and `eq:composite-helstrom`):
   Helstrom's exact formula for the minimum Bayesian discrimination error over POVM effects,
   together with its tensor-power binary (`s = 2`) and composite (`s = 3`) specializations.

## Main declarations

* `conjTranspose_kroneckerPower`, `kroneckerPower_mem_unitaryGroup`, `trace_kroneckerPower`,
  `posSemidef_kroneckerPower`, `isDensityMatrix_kroneckerPower`: matrix Kronecker-power closure
  properties.
* `schattenNorm_kroneckerPower`, `schattenNorm_rpow_kroneckerPower`, `det_kroneckerPower`:
  single-term Schatten `p`-quasinorm and determinant identities.
* `occVectors`, `card_occVectors`, `occVectors_multinomial_spec`,
  `det_two_term_linCombTensorPower_of_isUpperTriangular`, `det_two_term_linCombTensorPower`,
  `exists_unitary_det_two_term_linCombTensorPower`: two-term tensor-power determinant
  factorizations.
* `two_mul_posPartTrace_eq`, `bayesianDiscriminationError`, `helstrom_bayesianError_lower_bound`,
  `exists_isEffect_helstrom_bayesianError_eq`, `bayesianDiscriminationError_eq_helstrom`,
  `bayesianDiscriminationError_helstrom`, `bayesianDiscriminationError_compositeHelstrom`:
  Helstrom's theorem and its binary and three-term composite tensor-power specializations.

## Source correspondence

Corresponds to `arXiv:2609.04341v1`, Section 1:
* Eq. (1.2): `schattenNorm_kroneckerPower`,
  `schattenNorm_rpow_kroneckerPower`, `det_kroneckerPower`.
* Eq. (1.3): `occVectors`, `card_occVectors`,
  `occVectors_multinomial_spec`, `det_two_term_linCombTensorPower`.
* Eq. (1.4): `bayesianDiscriminationError_eq_helstrom`,
  `bayesianDiscriminationError_helstrom`.
* Eq. (1.6): `bayesianDiscriminationError_compositeHelstrom`.
-/

public section

open scoped ComplexOrder InnerProductSpace Kronecker Matrix Matrix.Norms.Frobenius MatrixOrder
open scoped Nat

namespace Papers.arxiv_2609_04341

section KroneckerPowerBasics

/-- Kronecker power commutes with conjugate transposition. -/
theorem conjTranspose_kroneckerPower {R : Type*} {m κ : Type*} [CommMonoid R] [StarMul R]
    [Fintype κ] (A : Matrix m m R) :
    (A.kroneckerPower κ)ᴴ = Aᴴ.kroneckerPower κ := by
  ext u v
  simp [Matrix.conjTranspose_apply, star_prod]

/-- Kronecker power preserves membership in the unitary group. -/
theorem kroneckerPower_mem_unitaryGroup {m κ : Type*} [Fintype m] [DecidableEq m]
    [Fintype κ] [DecidableEq κ] {U : Matrix m m ℂ} (hU : U ∈ Matrix.unitaryGroup m ℂ) :
    U.kroneckerPower κ ∈ Matrix.unitaryGroup (κ → m) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, conjTranspose_kroneckerPower,
    ← Matrix.kroneckerPower_mul]
  have hUU : U * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  rw [hUU, Matrix.kroneckerPower_one]

/-- The trace of a Kronecker power is the power of the trace:
`Tr(A^{⊗ κ}) = Tr(A)^{|κ|}`. -/
theorem trace_kroneckerPower {R m κ : Type*} [CommSemiring R] [Fintype m]
    [Fintype κ] [DecidableEq κ] (A : Matrix m m R) :
    (A.kroneckerPower κ).trace = A.trace ^ Fintype.card κ := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.kroneckerPower_apply]
  rw [← Fintype.prod_sum (fun (_ : κ) (j : m) ↦ A j j), Finset.prod_const, Finset.card_univ]

/-- Kronecker power of a Hermitian matrix over `ℂ` is Hermitian. -/
theorem isHermitian_kroneckerPower {m κ : Type*} [Fintype κ] {A : Matrix m m ℂ}
    (hA : A.IsHermitian) : (A.kroneckerPower κ).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_kroneckerPower, hA.eq]

/-- Kronecker power of a positive semidefinite complex matrix is positive semidefinite. -/
theorem posSemidef_kroneckerPower {m κ : Type*} [Finite m]
    [Fintype κ] {A : Matrix m m ℂ} (hA : A.PosSemidef) :
    (A.kroneckerPower κ).PosSemidef := by
  classical
  have := Fintype.ofFinite m
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  have hB' : A = Bᴴ * B := by
    simpa [Matrix.star_eq_conjTranspose] using hB
  rw [hB', Matrix.kroneckerPower_mul, ← conjTranspose_kroneckerPower]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- Kronecker power of a quantum density matrix is a quantum density matrix. -/
theorem isDensityMatrix_kroneckerPower {m κ : Type*} [Fintype m]
    [Fintype κ] [DecidableEq κ] {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) :
    (ρ.kroneckerPower κ).IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff]
  refine ⟨posSemidef_kroneckerPower hρ.posSemidef, ?_⟩
  rw [trace_kroneckerPower, hρ.trace, one_pow]

end KroneckerPowerBasics

section OneTermTrivial

private lemma prod_rpow_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (p : ℝ) :
    (∏ i ∈ s, f i) ^ p = ∏ i ∈ s, f i ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Real.mul_rpow (hf a (by simp))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Schatten `p`-quasinorm of a complex diagonal matrix. -/
private lemma schattenNorm_diagonal {m : Type*} [Fintype m] [DecidableEq m]
    (p : ℝ) (d : m → ℂ) :
    Matrix.schattenNorm p (Matrix.diagonal d) = (∑ i : m, ‖d i‖ ^ p) ^ (1 / p) := by
  let e₀ : Fin (Fintype.card m) ≃ m := (Fintype.equivFin m).symm
  let τ : Equiv.Perm (Fin (Fintype.card m)) := Tuple.sortDesc fun k ↦ ‖d (e₀ k)‖
  let π : Fin (Fintype.card m) ≃ m := τ.trans e₀
  have hanti : Antitone fun k : Fin (Fintype.card m) ↦ ‖d (π k)‖ :=
    Tuple.antitone_sortDesc fun k ↦ ‖d (e₀ k)‖
  let e := EuclideanSpace.basisFun m ℂ
  have hsing (k : Fin (Fintype.card m)) :
      (Matrix.diagonal d).toEuclideanLin.singularValues k = ‖d (π k)‖ := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    exact Matrix.singularValues_toLin_diagonal e d π hanti k
  rw [Matrix.schattenNorm_def]
  congr 1
  calc
    ∑ k : Fin (Fintype.card m), ((Matrix.diagonal d).toEuclideanLin.singularValues k) ^ p
      = ∑ k : Fin (Fintype.card m), ‖d (π k)‖ ^ p :=
        Finset.sum_congr rfl fun k _ ↦ by rw [hsing k]
    _ = ∑ i : m, ‖d i‖ ^ p := Fintype.sum_equiv π _ _ fun _ ↦ rfl

/-- Schatten `p`-quasinorm of a Kronecker power (`eq:one-term-trivial`):
`‖A^{⊗ n}‖_p = ‖A‖_p^n` for all real `p` (and in particular for `0 < p`). -/
theorem schattenNorm_kroneckerPower {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) (p : ℝ) :
    Matrix.schattenNorm p (A.kroneckerPower (Fin n)) = Matrix.schattenNorm p A ^ n := by
  obtain ⟨U, V, hSVD⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary A
  let σ : Fin d → ℝ := fun j ↦ A.toEuclideanLin.singularValues j
  let D : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal fun j ↦ (σ j : ℂ)
  have hσ_nn (j : Fin d) : 0 ≤ σ j := A.toEuclideanLin.singularValues_nonneg j
  have hA_norm : Matrix.schattenNorm p A = (∑ j : Fin d, σ j ^ p) ^ (1 / p) := by
    conv_lhs => rw [hSVD]
    rw [Matrix.schattenNorm_mul_unitary, Matrix.schattenNorm_unitary_mul,
      schattenNorm_diagonal]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change ‖(σ j : ℂ)‖ ^ p = σ j ^ p
    rw [Complex.norm_of_nonneg (hσ_nn j)]
  let Un : Matrix.unitaryGroup (Fin n → Fin d) ℂ :=
    ⟨(U : Matrix (Fin d) (Fin d) ℂ).kroneckerPower (Fin n),
      kroneckerPower_mem_unitaryGroup U.2⟩
  let Vn : Matrix.unitaryGroup (Fin n → Fin d) ℂ :=
    ⟨(V : Matrix (Fin d) (Fin d) ℂ).kroneckerPower (Fin n),
      kroneckerPower_mem_unitaryGroup V.2⟩
  have hSVD_n : A.kroneckerPower (Fin n) = Un * D.kroneckerPower (Fin n) * Vn := by
    conv_lhs => rw [hSVD]
    rw [Matrix.kroneckerPower_mul, Matrix.kroneckerPower_mul]
    rfl
  rw [hSVD_n, Matrix.schattenNorm_mul_unitary, Matrix.schattenNorm_unitary_mul,
    Matrix.kroneckerPower_diagonal, schattenNorm_diagonal]
  have hsum_nn : 0 ≤ ∑ j : Fin d, σ j ^ p :=
    Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (hσ_nn j) p
  have hterm :
      ∑ u : Fin n → Fin d, ‖∏ k : Fin n, (σ (u k) : ℂ)‖ ^ p =
        (∑ j : Fin d, σ j ^ p) ^ n := by
    calc
      ∑ u : Fin n → Fin d, ‖∏ k : Fin n, (σ (u k) : ℂ)‖ ^ p
        = ∑ u : Fin n → Fin d, (∏ k : Fin n, σ (u k)) ^ p := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [norm_prod]
          congr 1
          refine Finset.prod_congr rfl fun k _ ↦ ?_
          exact Complex.norm_of_nonneg (hσ_nn (u k))
      _ = ∑ u : Fin n → Fin d, ∏ k : Fin n, σ (u k) ^ p := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          exact prod_rpow_nonneg Finset.univ (fun k _ ↦ hσ_nn (u k)) p
      _ = ∏ _k : Fin n, ∑ j : Fin d, σ j ^ p := (Fintype.prod_sum fun _ j ↦ σ j ^ p).symm
      _ = (∑ j : Fin d, σ j ^ p) ^ n := by simp
  set S : ℝ := ∑ j : Fin d, σ j ^ p
  rw [hterm, hA_norm, ← Real.rpow_natCast S n, ← Real.rpow_natCast (S ^ (1 / p)) n,
    ← Real.rpow_mul hsum_nn, ← Real.rpow_mul hsum_nn, mul_comm]

/-- `p`-th power form of `schattenNorm_kroneckerPower` for all real `p` (in particular `0 < p`):
`‖A^{⊗ n}‖_p^p = (‖A‖_p^p)^n`. -/
theorem schattenNorm_rpow_kroneckerPower {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (n : ℕ)
    (p : ℝ) :
    Matrix.schattenNorm p (A.kroneckerPower (Fin n)) ^ p =
      (Matrix.schattenNorm p A ^ p) ^ n := by
  rw [schattenNorm_kroneckerPower A n p,
    ← Real.rpow_natCast (Matrix.schattenNorm p A) n,
    ← Real.rpow_mul (Matrix.schattenNorm_nonneg p A),
    mul_comm (n : ℝ) p,
    Real.rpow_mul (Matrix.schattenNorm_nonneg p A),
    Real.rpow_natCast]

/-- Determinant of a Kronecker power (`eq:one-term-trivial`):
`det(A^{⊗ n}) = det(A)^{n d^{n-1}}` for every commutative ring `R` and all `d, n : ℕ`. -/
theorem det_kroneckerPower {R : Type*} [CommRing R] {d : ℕ}
    (A : Matrix (Fin d) (Fin d) R) (n : ℕ) :
    (A.kroneckerPower (Fin n)).det = A.det ^ (n * d ^ (n - 1)) := by
  induction n with
  | zero =>
    have h1 : A.kroneckerPower (Fin 0) = 1 := by
      ext u v
      have huv : u = v := Subsingleton.elim u v
      subst huv
      simp
    rw [h1, Matrix.det_one, zero_mul, pow_zero]
  | succ n ih =>
    let e : Fin d × (Fin n → Fin d) ≃ (Fin (n + 1) → Fin d) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun u ↦ (u 0, Fin.tail u)
        left_inv := fun ⟨a, b⟩ ↦ Prod.ext (by simp) (by ext; simp)
        right_inv := Fin.cons_self_tail }
    have hsub :
        (A.kroneckerPower (Fin (n + 1))).submatrix e e =
          A ⊗ₖ A.kroneckerPower (Fin n) := by
      ext ⟨i, u⟩ ⟨j, v⟩
      simp [e, Matrix.kroneckerPower_apply, Fin.prod_univ_succ]
    rw [← Matrix.det_submatrix_equiv_self e (A.kroneckerPower (Fin (n + 1))), hsub,
      Matrix.det_kronecker, ih, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      ← pow_mul, ← pow_add]
    congr 1
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_one_sub_one, pow_succ]
      ring

end OneTermTrivial

section TwoTermDeterminant

/-- Occupation vectors `α : Fin d → ℕ` with `∑ j, α j = n`, represented as the finite set
`Finset.finAntidiagonal d n`. -/
def occVectors (d n : ℕ) : Finset (Fin d → ℕ) :=
  Finset.finAntidiagonal d n

/-- Definitional expansion of `occVectors`. -/
theorem occVectors_def (d n : ℕ) :
    occVectors d n = Finset.finAntidiagonal d n :=
  (rfl)

/-- Membership characterization for `occVectors`. -/
theorem mem_occVectors {d n : ℕ} {α : Fin d → ℕ} :
    α ∈ occVectors d n ↔ ∑ j : Fin d, α j = n :=
  Finset.mem_finAntidiagonal

/-- Multinomial factorial identity on `occVectors`:
`Nat.multinomial Finset.univ α.1 * ∏ j, (α.1 j)! = n !`. -/
theorem occVectors_multinomial_spec {d n : ℕ} (α : occVectors d n) :
    Nat.multinomial Finset.univ α.1 * ∏ j : Fin d, (α.1 j)! = n ! := by
  rw [mul_comm, Nat.multinomial_spec, mem_occVectors.mp α.2]

/-- For `1 ≤ d`, there are `Nat.choose (n + d - 1) (d - 1)` occupation vectors in
`occVectors d n`. -/
theorem card_occVectors {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    (occVectors d n).card = Nat.choose (n + d - 1) (d - 1) := by
  let e : occVectors d n ≃ Sym (Fin d) n :=
    { toFun := fun α ↦
        ⟨Finset.univ.val.bind fun j ↦ Multiset.replicate (α.1 j) j, by
          rw [Multiset.card_bind]
          change ∑ j : Fin d, (Multiset.replicate (α.1 j) j).card = n
          simp [mem_occVectors.mp α.2]⟩
      invFun := fun s ↦
        ⟨fun j ↦ s.1.count j, by
          rw [mem_occVectors]
          have hsum : ∀ m : Multiset (Fin d), ∑ j : Fin d, m.count j = m.card := by
            intro m
            induction m using Multiset.induction_on with
            | empty => simp
            | cons a t ih =>
              simp [Multiset.count_cons, Finset.sum_add_distrib, ih]
          rw [hsum, s.2]⟩
      left_inv := fun α ↦ Subtype.ext <| funext fun i ↦ by
        dsimp only
        rw [Multiset.count_bind]
        change ∑ j : Fin d, Multiset.count i (Multiset.replicate (α.1 j) j) = α.1 i
        simp [Multiset.count_replicate]
      right_inv := fun s ↦ Subtype.ext <| Multiset.ext.mpr fun i ↦ by
        dsimp only
        rw [Multiset.count_bind]
        change
          ∑ j : Fin d, Multiset.count i (Multiset.replicate (s.1.count j) j) =
            s.1.count i
        simp [Multiset.count_replicate] }
  rw [← Fintype.card_coe (occVectors d n), Fintype.card_congr e, Sym.card_sym_eq_choose,
    Fintype.card_fin]
  have h1 : d + n - 1 = n + d - 1 := by omega
  have hn : n ≤ n + d - 1 := by omega
  rw [h1, ← Nat.choose_symm hn]
  congr 1
  omega

/-- Occupation vector of a multi-index `u : Fin n → Fin d`, counting occurrences of each `j`. -/
private def occVec {d n : ℕ} (u : Fin n → Fin d) : Fin d → ℕ :=
  fun j ↦ (Finset.univ.filter fun k : Fin n ↦ u k = j).card

private lemma occVec_sum {d n : ℕ} (u : Fin n → Fin d) :
    ∑ j : Fin d, occVec u j = n := by
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin n)))
    (t := (Finset.univ : Finset (Fin d))) (f := u) (fun _ _ ↦ Finset.mem_univ _)
  simpa [occVec] using h.symm

private lemma mem_occVectors_occVec {d n : ℕ} (u : Fin n → Fin d) :
    occVec u ∈ occVectors d n :=
  mem_occVectors.mpr (occVec_sum u)

private lemma prod_comp_eq_prod_pow_occVec {R : Type*} [CommMonoid R] {d n : ℕ}
    (β : Fin d → R) (u : Fin n → Fin d) :
    ∏ k : Fin n, β (u k) = ∏ j : Fin d, β j ^ occVec u j := by
  rw [← Finset.prod_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin n)))
    (t := (Finset.univ : Finset (Fin d))) (g := u) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  calc
    ∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ u k = j), β (u k)
      = ∏ _k ∈ Finset.univ.filter (fun k : Fin n ↦ u k = j), β j :=
        Finset.prod_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2]
    _ = β j ^ occVec u j := Finset.prod_const _

private lemma card_filter_occVec_eq_multinomial {d n : ℕ} {α : Fin d → ℕ}
    (hα : ∑ j : Fin d, α j = n) :
    (Finset.univ.filter fun u : Fin n → Fin d ↦ occVec u = α).card =
      Nat.multinomial Finset.univ α := by
  let e : (Fin d → ℕ) ≃ (Fin d →₀ ℕ) := Finsupp.equivFunOnFinite.symm
  have hmon (k : Fin d → ℕ) :
      ∏ j : Fin d, (MvPolynomial.X j : MvPolynomial (Fin d) ℕ) ^ k j =
        MvPolynomial.monomial (e k) (1 : ℕ) := by
    have hX (j : Fin d) :
        (MvPolynomial.X j : MvPolynomial (Fin d) ℕ) ^ k j =
          MvPolynomial.monomial (Finsupp.single j (k j)) (1 : ℕ) := by
      rw [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow, Finsupp.smul_single,
        smul_eq_mul, mul_one]
    have he_sum : ∑ j : Fin d, Finsupp.single j (k j) = e k := by
      ext j
      simp [e, Finsupp.single_apply]
    simp_rw [hX]
    rw [← MvPolynomial.monomial_sum_one, he_sum]
  have h1 :
      (∑ j : Fin d, (MvPolynomial.X j : MvPolynomial (Fin d) ℕ)) ^ n =
        ∑ k ∈ Finset.piAntidiag Finset.univ n,
          MvPolynomial.C (Nat.multinomial Finset.univ k) *
            MvPolynomial.monomial (e k) (1 : ℕ) := by
    rw [Finset.sum_pow_eq_sum_piAntidiag]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hmon k, ← MvPolynomial.C_eq_natCast, Nat.cast_id]
  have h2 :
      (∑ j : Fin d, (MvPolynomial.X j : MvPolynomial (Fin d) ℕ)) ^ n =
        ∑ u : Fin n → Fin d, MvPolynomial.monomial (e (occVec u)) (1 : ℕ) := by
    calc
      (∑ j : Fin d, (MvPolynomial.X j : MvPolynomial (Fin d) ℕ)) ^ n
        = ∏ _k : Fin n, ∑ j : Fin d, MvPolynomial.X j := by simp
      _ = ∑ u : Fin n → Fin d, ∏ k : Fin n, MvPolynomial.X (u k) :=
          Fintype.prod_sum fun _ j ↦ MvPolynomial.X j
      _ = ∑ u : Fin n → Fin d, MvPolynomial.monomial (e (occVec u)) (1 : ℕ) := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [prod_comp_eq_prod_pow_occVec MvPolynomial.X u, hmon (occVec u)]
  have hcoeff := congrArg (fun p : MvPolynomial (Fin d) ℕ ↦ p.coeff (e α)) (h2.symm.trans h1)
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial,
    e.injective.eq_iff, mul_ite, mul_one, mul_zero] at hcoeff
  have hlhs :
      (∑ u : Fin n → Fin d, if occVec u = α then (1 : ℕ) else 0) =
        (Finset.univ.filter fun u : Fin n → Fin d ↦ occVec u = α).card := by
    rw [Finset.card_filter]
  have hrhs :
      (∑ k ∈ Finset.piAntidiag Finset.univ n,
          if k = α then Nat.multinomial Finset.univ k else 0) =
        Nat.multinomial Finset.univ α := by
    rw [Finset.sum_ite_eq']
    simp [Finset.mem_piAntidiag, hα]
  rw [hlhs, hrhs] at hcoeff
  exact hcoeff

private lemma prod_lin_eval_eq_prod_occVectors {d n : ℕ} (t₁ t₂ : ℂ) (β : Fin d → ℂ) :
    (∏ u : Fin n → Fin d, (t₁ + t₂ * ∏ k : Fin n, β (u k))) =
      ∏ α : occVectors d n,
        (t₁ + t₂ * ∏ j : Fin d, β j ^ α.1 j) ^ Nat.multinomial Finset.univ α.1 := by
  rw [← Finset.prod_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin n → Fin d)))
    (t := occVectors d n) (g := occVec) (fun u _ ↦ mem_occVectors_occVec u)]
  rw [← Finset.prod_coe_sort (occVectors d n)]
  refine Finset.prod_congr rfl fun α _ ↦ ?_
  have hcongr :
      (∏ u ∈ Finset.univ.filter (fun u : Fin n → Fin d ↦ occVec u = α.1),
          (t₁ + t₂ * ∏ k : Fin n, β (u k))) =
        ∏ _u ∈ Finset.univ.filter (fun u : Fin n → Fin d ↦ occVec u = α.1),
          (t₁ + t₂ * ∏ j : Fin d, β j ^ α.1 j) := by
    refine Finset.prod_congr rfl fun u hu ↦ ?_
    rw [prod_comp_eq_prod_pow_occVec β u, (Finset.mem_filter.mp hu).2]
  rw [hcongr, Finset.prod_const,
    card_filter_occVec_eq_multinomial (mem_occVectors.mp α.2)]

/-- `linCombTensorPower` for two matrices. -/
theorem linCombTensorPower_two {d : ℕ} (A₁ A₂ : Matrix (Fin d) (Fin d) ℂ) (t₁ t₂ : ℂ)
    (n : ℕ) :
    linCombTensorPower ![A₁, A₂] ![t₁, t₂] n =
      t₁ • A₁.kroneckerPower (Fin n) + t₂ • A₂.kroneckerPower (Fin n) := by
  simp [linCombTensorPower_def, Fin.sum_univ_two]

/-- `linCombTensorPower` for three matrices. -/
theorem linCombTensorPower_three {d : ℕ} (A₁ A₂ A₃ : Matrix (Fin d) (Fin d) ℂ)
    (t₁ t₂ t₃ : ℂ) (n : ℕ) :
    linCombTensorPower ![A₁, A₂, A₃] ![t₁, t₂, t₃] n =
      t₁ • A₁.kroneckerPower (Fin n) + t₂ • A₂.kroneckerPower (Fin n) +
        t₃ • A₃.kroneckerPower (Fin n) := by
  simp [linCombTensorPower_def, Fin.sum_univ_three, add_assoc]

private lemma det_two_term_rel_of_isUpperTriangular {d : ℕ}
    {B U : Matrix (Fin d) (Fin d) ℂ} (t₁ t₂ : ℂ) (n : ℕ)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hT : (star U * B * U).IsUpperTriangular) :
    (t₁ • (1 : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) +
        t₂ • B.kroneckerPower (Fin n)).det =
      ∏ α : occVectors d n,
        (t₁ + t₂ * ∏ j : Fin d, ((star U * B * U) j j) ^ α.1 j) ^
          Nat.multinomial Finset.univ α.1 := by
  let T : Matrix (Fin d) (Fin d) ℂ := star U * B * U
  let Un : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ := U.kroneckerPower (Fin n)
  have hUn : Un ∈ Matrix.unitaryGroup (Fin n → Fin d) ℂ := kroneckerPower_mem_unitaryGroup hU
  have hstar_Un : star Un = (star U).kroneckerPower (Fin n) := by
    rw [Matrix.star_eq_conjTranspose, conjTranspose_kroneckerPower,
      ← Matrix.star_eq_conjTranspose]
  have hconj :
      star Un * (t₁ • (1 : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) +
          t₂ • B.kroneckerPower (Fin n)) * Un =
        t₁ • 1 + t₂ • T.kroneckerPower (Fin n) := by
    have hUn_mul : star Un * Un = 1 := Matrix.mem_unitaryGroup_iff'.mp hUn
    have hT_kron : star Un * B.kroneckerPower (Fin n) * Un = T.kroneckerPower (Fin n) := by
      dsimp only [T]
      rw [hstar_Un, ← Matrix.kroneckerPower_mul, ← Matrix.kroneckerPower_mul]
    calc
      star Un * (t₁ • 1 + t₂ • B.kroneckerPower (Fin n)) * Un
        = t₁ • (star Un * 1 * Un) + t₂ • (star Un * B.kroneckerPower (Fin n) * Un) := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      _ = t₁ • 1 + t₂ • T.kroneckerPower (Fin n) := by
          rw [Matrix.mul_one, hUn_mul, hT_kron]
  have hdet_conj :
      (t₁ • (1 : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) +
          t₂ • B.kroneckerPower (Fin n)).det =
        (t₁ • 1 + t₂ • T.kroneckerPower (Fin n)).det := by
    rw [← hconj, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
      Unitary.star_mul_self_of_mem hUn, Matrix.det_one, one_mul]
  let M₁ : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
    t₁ • 1 + t₂ • T.kroneckerPower (Fin n)
  have hM₁_tri : M₁.BlockTriangular (toLex : (Fin n → Fin d) → Lex (Fin n → Fin d)) := by
    intro u v hvu
    have hne : u ≠ v := fun h ↦ hvu.ne (congrArg toLex h.symm)
    obtain ⟨k, _, hvk⟩ := hvu
    have hTk : T (u k) (v k) = 0 := hT hvk
    have hprod : (T.kroneckerPower (Fin n)) u v = 0 := by
      rw [Matrix.kroneckerPower_apply]
      exact Finset.prod_eq_zero (Finset.mem_univ k) hTk
    simp only [M₁, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply_ne hne, mul_zero, zero_add]
    rw [hprod, mul_zero]
  have hdet_M₁ : M₁.det = ∏ u : Fin n → Fin d, M₁ u u :=
    hM₁_tri.det_eq_prod_diag toLex.injective
  have hprod_eq :
      (∏ u : Fin n → Fin d, M₁ u u) =
        ∏ u : Fin n → Fin d, (t₁ + t₂ * ∏ k : Fin n, T (u k) (u k)) := by
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    simp [M₁, Matrix.kroneckerPower_apply]
  rw [hdet_conj]
  change M₁.det = _
  rw [hdet_M₁, hprod_eq, prod_lin_eval_eq_prod_occVectors t₁ t₂ (fun j ↦ T j j)]

/-- Two-term determinant reduction (`eq:two-term-determinant`) in upper-triangular Schur form:
given `IsUnit A₁` and `U ∈ unitaryGroup (Fin d) ℂ` putting `star U * (A₁⁻¹ * A₂) * U` into
upper-triangular form, `det(t₁ A₁^{⊗ n} + t₂ A₂^{⊗ n})` factors into multinomial powers over
occupation vectors. -/
theorem det_two_term_linCombTensorPower_of_isUpperTriangular {d : ℕ}
    {A₁ A₂ U : Matrix (Fin d) (Fin d) ℂ} (hA₁ : IsUnit A₁) (t₁ t₂ : ℂ) (n : ℕ)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hT : (star U * (A₁⁻¹ * A₂) * U).IsUpperTriangular) :
    (linCombTensorPower ![A₁, A₂] ![t₁, t₂] n).det =
      A₁.det ^ (n * d ^ (n - 1)) *
        ∏ α : occVectors d n,
          (t₁ + t₂ * ∏ j : Fin d, ((star U * (A₁⁻¹ * A₂) * U) j j) ^ α.1 j) ^
            Nat.multinomial Finset.univ α.1 := by
  let B : Matrix (Fin d) (Fin d) ℂ := A₁⁻¹ * A₂
  have hA₁_inv : A₁ * A₁⁻¹ = 1 :=
    Matrix.mul_nonsing_inv A₁ (Matrix.isUnit_iff_isUnit_det A₁ |>.mp hA₁)
  have hA₂ : A₂ = A₁ * B := by
    dsimp only [B]
    rw [← Matrix.mul_assoc, hA₁_inv, Matrix.one_mul]
  have hfac :
      linCombTensorPower ![A₁, A₂] ![t₁, t₂] n =
        A₁.kroneckerPower (Fin n) *
          (t₁ • (1 : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) +
            t₂ • B.kroneckerPower (Fin n)) := by
    rw [linCombTensorPower_two, hA₂, Matrix.kroneckerPower_mul, Matrix.mul_add,
      Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one]
  rw [hfac, Matrix.det_mul, det_kroneckerPower,
    det_two_term_rel_of_isUpperTriangular t₁ t₂ n hU hT]

/-- Two-term determinant reduction (`eq:two-term-determinant`): for invertible `A₁`,
`B = A₁⁻¹ * A₂`, and eigenvalues `β : Fin d → ℂ` of `B` counted with algebraic multiplicity,
`det(t₁ A₁^{⊗ n} + t₂ A₂^{⊗ n}) =`
`det(A₁)^{n d^{n-1}} ∏_{|α|=n} (t₁ + t₂ ∏_j β_j^{α_j})^{n!/α!}`. -/
theorem det_two_term_linCombTensorPower {d : ℕ}
    {A₁ A₂ : Matrix (Fin d) (Fin d) ℂ} (hA₁ : IsUnit A₁) (t₁ t₂ : ℂ) (n : ℕ)
    (β : Fin d → ℂ) (hβ : (A₁⁻¹ * A₂).charpoly.roots = Finset.univ.val.map β) :
    (linCombTensorPower ![A₁, A₂] ![t₁, t₂] n).det =
      A₁.det ^ (n * d ^ (n - 1)) *
        ∏ α : occVectors d n,
          (t₁ + t₂ * ∏ j : Fin d, β j ^ α.1 j) ^ Nat.multinomial Finset.univ α.1 := by
  let B : Matrix (Fin d) (Fin d) ℂ := A₁⁻¹ * A₂
  let L : List ℂ := List.ofFn β
  have hL : (L : Multiset ℂ) = B.charpoly.roots := by
    rw [hβ]
    simp only [L, List.ofFn_eq_map, Multiset.map_coe, Fin.univ_def]
  obtain ⟨U, hU, hT, hdiag⟩ :=
    Matrix.exists_mem_unitaryGroup_isUpperTriangular_diag_eq_complex B hL
  rw [det_two_term_linCombTensorPower_of_isUpperTriangular hA₁ t₁ t₂ n hU hT]
  congr 1
  refine Finset.prod_congr rfl fun α _ ↦ ?_
  have hprod_β :
      (∏ j : Fin d, ((star U * B * U) j j) ^ α.1 j) = ∏ j : Fin d, β j ^ α.1 j := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [hdiag j]
    simp [L]
  rw [hprod_β]

/-- Convenience form of `det_two_term_linCombTensorPower` via Schur triangularization of
`A₁⁻¹ * A₂`: there exists a unitary matrix `U` putting `star U * (A₁⁻¹ * A₂) * U` into
upper-triangular form whose diagonal gives the occupation-number factorization. -/
theorem exists_unitary_det_two_term_linCombTensorPower {d : ℕ}
    {A₁ A₂ : Matrix (Fin d) (Fin d) ℂ} (hA₁ : IsUnit A₁) (t₁ t₂ : ℂ) (n : ℕ) :
    ∃ U ∈ Matrix.unitaryGroup (Fin d) ℂ,
      (star U * (A₁⁻¹ * A₂) * U).IsUpperTriangular ∧
      (linCombTensorPower ![A₁, A₂] ![t₁, t₂] n).det =
        A₁.det ^ (n * d ^ (n - 1)) *
          ∏ α : occVectors d n,
            (t₁ + t₂ * ∏ j : Fin d, ((star U * (A₁⁻¹ * A₂) * U) j j) ^ α.1 j) ^
              Nat.multinomial Finset.univ α.1 := by
  obtain ⟨U, hU, hT⟩ := Matrix.exists_mem_unitaryGroup_isUpperTriangular (A₁⁻¹ * A₂)
  exact ⟨U, hU, hT, det_two_term_linCombTensorPower_of_isUpperTriangular hA₁ t₁ t₂ n hU hT⟩

end TwoTermDeterminant

section HelstromDiscrimination

/-- For every Hermitian matrix `H`, `2 * posPartTrace H = re(Tr H) + ‖H‖₁`. -/
theorem two_mul_posPartTrace_eq {m : Type*} [Fintype m] [DecidableEq m]
    {H : Matrix m m ℂ} (hH : H.IsHermitian) :
    2 * Matrix.posPartTrace H = RCLike.re H.trace + Matrix.schattenNorm 1 H := by
  have hnorm : Matrix.schattenNorm 1 H = ∑ i : m, |hH.eigenvalues i| := by
    let U : Matrix.unitaryGroup m ℂ := hH.eigenvectorUnitary
    have hspec : H = (U : Matrix m m ℂ) *
        Matrix.diagonal (Complex.ofReal ∘ hH.eigenvalues) *
        ((star U : Matrix.unitaryGroup m ℂ) : Matrix m m ℂ) := by
      simpa [U] using hH.spectral_theorem
    conv_lhs => rw [hspec]
    rw [Matrix.schattenNorm_mul_unitary, Matrix.schattenNorm_unitary_mul,
      schattenNorm_diagonal]
    simp [Function.comp_apply, Complex.norm_real]
  have htr : RCLike.re H.trace = ∑ i : m, hH.eigenvalues i := by
    rw [hH.trace_eq_sum_eigenvalues, map_sum]; simp
  rw [hH.posPartTrace_eq_sum_eigenvalues, htr, hnorm, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases le_total (hH.eigenvalues i) 0 with hi | hi
  · rw [max_eq_right hi, abs_of_nonpos hi]; ring
  · rw [max_eq_left hi, abs_of_nonneg hi]; ring

/-- Minimum Bayesian discrimination error between two hypothesis operators `A, B : Matrix m m ℂ`
over all two-outcome POVM effects `0 ≤ M ≤ 1`. -/
noncomputable def bayesianDiscriminationError {m : Type*} [Fintype m] [DecidableEq m]
    (A B : Matrix m m ℂ) : ℝ :=
  sInf { RCLike.re (((1 - M) * A).trace + (M * B).trace) |
    (M : Matrix m m ℂ) (_ : M.IsEffect) }

/-- Definitional expansion of `bayesianDiscriminationError`. -/
theorem bayesianDiscriminationError_def {m : Type*} [Fintype m] [DecidableEq m]
    (A B : Matrix m m ℂ) :
    bayesianDiscriminationError A B =
      sInf { RCLike.re (((1 - M) * A).trace + (M * B).trace) |
        (M : Matrix m m ℂ) (_ : M.IsEffect) } :=
  (rfl)

private lemma helstrom_error_rewrite {m : Type*} [Fintype m] [DecidableEq m]
    (A B M : Matrix m m ℂ) :
    RCLike.re (((1 - M) * A).trace + (M * B).trace) =
      RCLike.re A.trace - RCLike.re (M * (A - B)).trace := by
  have hmat : (1 - M) * A + M * B = A - M * (A - B) := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub]; abel
  rw [← Matrix.trace_add, hmat, Matrix.trace_sub, map_sub]

private lemma helstrom_rhs_rewrite {m : Type*} [Fintype m] [DecidableEq m]
    {A B : Matrix m m ℂ} (hH : (A - B).IsHermitian) :
    RCLike.re A.trace - Matrix.posPartTrace (A - B) =
      1 / 2 * (RCLike.re (A + B).trace - Matrix.schattenNorm 1 (A - B)) := by
  have h2 := two_mul_posPartTrace_eq hH
  rw [Matrix.trace_sub, map_sub] at h2
  rw [Matrix.trace_add, map_add]; linarith

/-- Lower bound in Helstrom's theorem: every POVM effect `M` has Bayesian error at least
`(re Tr(A + B) - ‖A - B‖₁) / 2`. -/
theorem helstrom_bayesianError_lower_bound {m : Type*} [Fintype m] [DecidableEq m]
    {A B : Matrix m m ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {M : Matrix m m ℂ} (hM : M.IsEffect) :
    1 / 2 * (RCLike.re (A + B).trace - Matrix.schattenNorm 1 (A - B)) ≤
      RCLike.re (((1 - M) * A).trace + (M * B).trace) := by
  have hH : (A - B).IsHermitian := hA.sub hB
  rw [← helstrom_rhs_rewrite hH, helstrom_error_rewrite]
  have hle := Matrix.re_trace_mul_le_posPartTrace hH hM
  linarith

/-- Achievability in Helstrom's theorem: there exists a POVM effect `M` attaining the
Helstrom lower bound `(re Tr(A + B) - ‖A - B‖₁) / 2`. -/
theorem exists_isEffect_helstrom_bayesianError_eq {m : Type*} [Fintype m] [DecidableEq m]
    {A B : Matrix m m ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ∃ M : Matrix m m ℂ, M.IsEffect ∧
      RCLike.re (((1 - M) * A).trace + (M * B).trace) =
        1 / 2 * (RCLike.re (A + B).trace - Matrix.schattenNorm 1 (A - B)) := by
  have hH : (A - B).IsHermitian := hA.sub hB
  obtain ⟨M, hM, hMeq⟩ := Matrix.exists_isEffect_re_trace_mul_eq_posPartTrace hH
  refine ⟨M, hM, ?_⟩
  rw [helstrom_error_rewrite, hMeq, helstrom_rhs_rewrite hH]

/-- Helstrom's theorem for arbitrary Hermitian hypothesis operators `A, B`:
`bayesianDiscriminationError A B = (re Tr(A + B) - ‖A - B‖₁) / 2`. -/
theorem bayesianDiscriminationError_eq_helstrom {m : Type*} [Fintype m] [DecidableEq m]
    {A B : Matrix m m ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    bayesianDiscriminationError A B =
      1 / 2 * (RCLike.re (A + B).trace - Matrix.schattenNorm 1 (A - B)) := by
  rw [bayesianDiscriminationError_def]
  obtain ⟨M₀, hM₀, hM₀eq⟩ := exists_isEffect_helstrom_bayesianError_eq hA hB
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨1 / 2 * (RCLike.re (A + B).trace - Matrix.schattenNorm 1 (A - B)), ?_⟩
      ⟨M₀, hM₀, hM₀eq⟩
    rintro _ ⟨M, hM, rfl⟩
    exact helstrom_bayesianError_lower_bound hA hB hM
  · refine le_csInf ⟨_, M₀, hM₀, rfl⟩ ?_
    rintro _ ⟨M, hM, rfl⟩
    exact helstrom_bayesianError_lower_bound hA hB hM

/-- For positive semidefinite hypothesis operators `A, B`,
`0 ≤ bayesianDiscriminationError A B`. -/
theorem bayesianDiscriminationError_nonneg {m : Type*} [Fintype m] [DecidableEq m]
    {A B : Matrix m m ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ bayesianDiscriminationError A B := by
  rw [bayesianDiscriminationError_def]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨M, hM, rfl⟩
  have h1 : 0 ≤ RCLike.re ((1 - M) * A).trace := by
    have h : 0 ≤ RCLike.re ⟪1 - M, A⟫_ℂ :=
      hM.one_sub.posSemidef.re_frobenius_inner_nonneg hA
    rwa [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, hM.one_sub.isHermitian.eq] at h
  have h2 : 0 ≤ RCLike.re (M * B).trace := by
    have h : 0 ≤ RCLike.re ⟪M, B⟫_ℂ := hM.posSemidef.re_frobenius_inner_nonneg hB
    rwa [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, hM.isHermitian.eq] at h
  rw [map_add]
  exact add_nonneg h1 h2

private lemma posSemidef_coe_smul {m : Type*} {r : ℝ} (hr : 0 ≤ r)
    {A : Matrix m m ℂ} (hA : A.PosSemidef) : ((r : ℂ) • A).PosSemidef := by
  have heq : ((r : ℂ) • A) = r • A := by
    ext i j
    simp [Complex.real_smul]
  rw [heq]
  exact hA.smul hr

/-- Binary tensor-power Helstrom formula (`eq:helstrom`):
for density matrices `ρ, σ` and prior probabilities `π₀ + π₁ = 1`, the minimum `n`-copy
Bayesian error is `(1 - ‖π₀ ρ^{⊗ n} - π₁ σ^{⊗ n}‖₁) / 2`. -/
theorem bayesianDiscriminationError_helstrom {d : ℕ}
    {ρ σ : Matrix (Fin d) (Fin d) ℂ} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix)
    {π₀ π₁ : ℝ} (hπ₀ : 0 ≤ π₀) (hπ₁ : 0 ≤ π₁) (hsum : π₀ + π₁ = 1) (n : ℕ) :
    0 ≤ bayesianDiscriminationError
        ((π₀ : ℂ) • ρ.kroneckerPower (Fin n))
        ((π₁ : ℂ) • σ.kroneckerPower (Fin n)) ∧
      bayesianDiscriminationError
          ((π₀ : ℂ) • ρ.kroneckerPower (Fin n))
          ((π₁ : ℂ) • σ.kroneckerPower (Fin n)) =
        1 / 2 * (1 - Matrix.schattenNorm 1
          (linCombTensorPower ![ρ, σ] ![(π₀ : ℂ), -(π₁ : ℂ)] n)) := by
  have hρn := isDensityMatrix_kroneckerPower (κ := Fin n) hρ
  have hσn := isDensityMatrix_kroneckerPower (κ := Fin n) hσ
  have hA_psd := posSemidef_coe_smul hπ₀ hρn.posSemidef
  have hB_psd := posSemidef_coe_smul hπ₁ hσn.posSemidef
  have htr :
      RCLike.re (((π₀ : ℂ) • ρ.kroneckerPower (Fin n) +
          (π₁ : ℂ) • σ.kroneckerPower (Fin n)).trace) = 1 := by
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hρn.trace, hσn.trace,
      smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← Complex.ofReal_add, hsum,
      Complex.ofReal_one, RCLike.one_re]
  have hlin :
      linCombTensorPower ![ρ, σ] ![(π₀ : ℂ), -(π₁ : ℂ)] n =
        (π₀ : ℂ) • ρ.kroneckerPower (Fin n) - (π₁ : ℂ) • σ.kroneckerPower (Fin n) := by
    rw [linCombTensorPower_two, neg_smul, ← sub_eq_add_neg]
  refine ⟨bayesianDiscriminationError_nonneg hA_psd hB_psd, ?_⟩
  rw [bayesianDiscriminationError_eq_helstrom hA_psd.isHermitian hB_psd.isHermitian, htr, hlin]

/-- Composite three-term tensor-power Helstrom formula (`eq:composite-helstrom`):
for a binary composite null hypothesis `π₀a ρ₀a^{⊗ n} + π₀b ρ₀b^{⊗ n}` against an
alternative `π₁ σ^{⊗ n}` with `π₀a + π₀b + π₁ = 1`, the minimum `n`-copy Bayesian error is
`(1 - ‖π₀a ρ₀a^{⊗ n} + π₀b ρ₀b^{⊗ n} - π₁ σ^{⊗ n}‖₁) / 2`. -/
theorem bayesianDiscriminationError_compositeHelstrom {d : ℕ}
    {ρ₀a ρ₀b σ : Matrix (Fin d) (Fin d) ℂ}
    (hρ₀a : ρ₀a.IsDensityMatrix) (hρ₀b : ρ₀b.IsDensityMatrix) (hσ : σ.IsDensityMatrix)
    {π₀a π₀b π₁ : ℝ} (hπ₀a : 0 ≤ π₀a) (hπ₀b : 0 ≤ π₀b) (hπ₁ : 0 ≤ π₁)
    (hsum : π₀a + π₀b + π₁ = 1) (n : ℕ) :
    0 ≤ bayesianDiscriminationError
        ((π₀a : ℂ) • ρ₀a.kroneckerPower (Fin n) +
          (π₀b : ℂ) • ρ₀b.kroneckerPower (Fin n))
        ((π₁ : ℂ) • σ.kroneckerPower (Fin n)) ∧
      bayesianDiscriminationError
          ((π₀a : ℂ) • ρ₀a.kroneckerPower (Fin n) +
            (π₀b : ℂ) • ρ₀b.kroneckerPower (Fin n))
          ((π₁ : ℂ) • σ.kroneckerPower (Fin n)) =
        1 / 2 * (1 - Matrix.schattenNorm 1
          (linCombTensorPower ![ρ₀a, ρ₀b, σ] ![(π₀a : ℂ), (π₀b : ℂ), -(π₁ : ℂ)] n)) := by
  have hρan := isDensityMatrix_kroneckerPower (κ := Fin n) hρ₀a
  have hρbn := isDensityMatrix_kroneckerPower (κ := Fin n) hρ₀b
  have hσn := isDensityMatrix_kroneckerPower (κ := Fin n) hσ
  have hA_psd :=
    (posSemidef_coe_smul hπ₀a hρan.posSemidef).add (posSemidef_coe_smul hπ₀b hρbn.posSemidef)
  have hB_psd := posSemidef_coe_smul hπ₁ hσn.posSemidef
  have htr :
      RCLike.re (((π₀a : ℂ) • ρ₀a.kroneckerPower (Fin n) +
          (π₀b : ℂ) • ρ₀b.kroneckerPower (Fin n) +
          (π₁ : ℂ) • σ.kroneckerPower (Fin n)).trace) = 1 := by
    rw [Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_smul, hρan.trace, hρbn.trace, hσn.trace,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one, mul_one, mul_one,
      ← Complex.ofReal_add, ← Complex.ofReal_add, hsum, Complex.ofReal_one, RCLike.one_re]
  have hlin :
      linCombTensorPower ![ρ₀a, ρ₀b, σ] ![(π₀a : ℂ), (π₀b : ℂ), -(π₁ : ℂ)] n =
        (π₀a : ℂ) • ρ₀a.kroneckerPower (Fin n) +
          (π₀b : ℂ) • ρ₀b.kroneckerPower (Fin n) -
          (π₁ : ℂ) • σ.kroneckerPower (Fin n) := by
    rw [linCombTensorPower_three, neg_smul, ← sub_eq_add_neg]
  refine ⟨bayesianDiscriminationError_nonneg hA_psd hB_psd, ?_⟩
  rw [bayesianDiscriminationError_eq_helstrom hA_psd.isHermitian hB_psd.isHermitian, htr, hlin]

end HelstromDiscrimination

end Papers.arxiv_2609_04341

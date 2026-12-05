module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elana F Todd-Miller, Eva-Maria Graefe,
   "Action on the Sphere: An Interfering Mean-Field Propagator for the Bose-Hubbard Dimer",
   arXiv:2606.30276 (v2), https://arxiv.org/abs/2606.30276v2, DOI:
   https://doi.org/10.1088/1751-8121/aea277. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SymmetricFock.Basic
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Sl2
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Jordan-Schwinger Representation and Bose-Hubbard Dimer Hamiltonians

Formalizes Section 2 and Appendix A of *Action on the Sphere: An
Interfering Mean-Field Propagator for the Bose-Hubbard Dimer* (`arXiv:2606.30276v2`,
`RESUMBIT.tex`, Section 2 lines 62–97, Kerr Eq. at line 260, and Appendix A lines 560–588):

* The $(N+1)$-dimensional spin space `SpinSpace N` ($j = N/2$) and the $N$-boson symmetric Fock
  sector `TwoModeFock N`.
* Orthonormal Fock basis `fockBasisVec N k` ($|N - k, k\rangle$) and the explicit unitary
  isomorphism `fockSpinEquiv N : TwoModeFock N ≃ₗᵢ[ℂ] SpinSpace N`.
* Condensed states `condensedState N ψ₁ ψ₂` (line 72) and their
  Fock/$\hat{J}_z$-basis expansion (Appendix A `\label{app_2}`–`\label{app_3}`, lines 571–578).
* Two-mode bosonic operators (`modeNumOp₁`, `modeNumOp₂`, `hopOp₁₂`, `hopOp₂₁`), spin matrices
  and operators (`Jx`, `Jy`, `Jz`, `Jplus`, `Jminus`), Hermiticity, $\mathfrak{su}(2)$ /
  $\mathfrak{sl}_2$ commutation relations (`IsSl2Triple`), ladder actions, and exact
  Jordan-Schwinger conjugation.
* The Fock-space and spin Bose-Hubbard dimer Hamiltonians `boseHubbardFockHam` (line 64),
  `boseHubbardHam` (line 93), and Kerr Hamiltonian
  `kerrHam` (line 260), together with the sharp coupling identification $\kappa = j c = N c / 2$
  and an explicit counterexample to $\kappa = N c$.

All results hold under standard Lean axioms.
-/

public section

noncomputable section

open ComplexConjugate
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2606_30276

/-! ### 1. Spaces and Spin Conventions -/

/-- Spin-$j$ Hilbert space of dimension $2j + 1 = N + 1$, where $j = N/2$. -/
abbrev SpinSpace (N : ℕ) : Type := EuclideanSpace ℂ (Fin (N + 1))

/-- $N$-particle symmetric Fock sector over two bosonic modes. -/
abbrev TwoModeFock (N : ℕ) : Type := SymmetricFock.SymSector (EuclideanSpace ℂ (Fin 2)) N

/-- Single-particle basis vector for mode $1$. -/
def modeOne : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℂ 0

/-- Single-particle basis vector for mode $2$. -/
def modeTwo : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℂ 1

theorem modeOne_def : modeOne = EuclideanSpace.basisFun (Fin 2) ℂ 0 := by unfold modeOne; rfl

theorem modeTwo_def : modeTwo = EuclideanSpace.basisFun (Fin 2) ℂ 1 := by unfold modeTwo; rfl

theorem inner_modeOne_self : ⟪modeOne, modeOne⟫_ℂ = 1 := by
  rw [modeOne_def, orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal]; simp

theorem inner_modeTwo_self : ⟪modeTwo, modeTwo⟫_ℂ = 1 := by
  rw [modeTwo_def, orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal]; simp

theorem inner_modeOne_modeTwo : ⟪modeOne, modeTwo⟫_ℂ = 0 := by
  rw [modeOne_def, modeTwo_def,
    orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal]
  simp

theorem inner_modeTwo_modeOne : ⟪modeTwo, modeOne⟫_ℂ = 0 := by
  rw [modeOne_def, modeTwo_def,
    orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal]
  simp

@[simp] theorem norm_modeOne : ‖modeOne‖ = 1 := by
  rw [modeOne_def, (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal.norm_eq_one]

@[simp] theorem norm_modeTwo : ‖modeTwo‖ = 1 := by
  rw [modeTwo_def, (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal.norm_eq_one]

@[simp] theorem inner_modeOne_left (f : EuclideanSpace ℂ (Fin 2)) : ⟪modeOne, f⟫_ℂ = f 0 := by
  rw [modeOne_def, EuclideanSpace.basisFun_inner]

@[simp] theorem inner_modeTwo_left (f : EuclideanSpace ℂ (Fin 2)) : ⟪modeTwo, f⟫_ℂ = f 1 := by
  rw [modeTwo_def, EuclideanSpace.basisFun_inner]

theorem eq_smul_modeOne_add_smul_modeTwo (f : EuclideanSpace ℂ (Fin 2)) :
    f = f 0 • modeOne + f 1 • modeTwo := by
  have h := (EuclideanSpace.basisFun (Fin 2) ℂ).sum_repr f
  rw [Fin.sum_univ_two] at h
  simpa only [EuclideanSpace.basisFun_repr, modeOne_def, modeTwo_def] using h.symm

/-- Spin quantum number $j = N / 2$ for $N$ bosons. -/
def spinVal (N : ℕ) : ℝ := (N : ℝ) / 2

theorem spinVal_def (N : ℕ) : spinVal N = (N : ℝ) / 2 := by unfold spinVal; rfl

@[simp] theorem spinVal_apply (N : ℕ) : spinVal N = (N : ℝ) / 2 := spinVal_def N

/-- Magnetic quantum number $m = j - k = N/2 - k$ for $k \in \{0, \dots, N\}$. -/
def spinM (N : ℕ) (k : Fin (N + 1)) : ℝ := (N : ℝ) / 2 - (k : ℝ)

theorem spinM_def (N : ℕ) (k : Fin (N + 1)) : spinM N k = (N : ℝ) / 2 - (k : ℝ) := by
  unfold spinM; rfl

@[simp] theorem spinM_apply (N : ℕ) (k : Fin (N + 1)) : spinM N k = (N : ℝ) / 2 - (k : ℝ) :=
  spinM_def N k

theorem spinVal_add_spinM (N : ℕ) (k : Fin (N + 1)) :
    spinVal N + spinM N k = ((N - k.val : ℕ) : ℝ) := by
  have hk : k.val ≤ N := Nat.le_of_lt_succ k.isLt
  rw [spinVal_apply, spinM_apply, Nat.cast_sub hk]
  ring

theorem spinVal_sub_spinM (N : ℕ) (k : Fin (N + 1)) :
    spinVal N - spinM N k = (k.val : ℝ) := by
  rw [spinVal_apply, spinM_apply]
  ring

/-- Standard orthonormal $\hat{J}_z$-eigenbasis $|j, m\rangle$ of `SpinSpace N`. -/
def spinBasis (N : ℕ) : OrthonormalBasis (Fin (N + 1)) ℂ (SpinSpace N) :=
  EuclideanSpace.basisFun (Fin (N + 1)) ℂ

theorem spinBasis_def (N : ℕ) :
    spinBasis N = EuclideanSpace.basisFun (Fin (N + 1)) ℂ := by unfold spinBasis; rfl

theorem spinBasis_apply (N : ℕ) (k : Fin (N + 1)) :
    spinBasis N k = EuclideanSpace.basisFun (Fin (N + 1)) ℂ k := by
  rw [spinBasis_def]

@[simp] theorem spinBasis_repr (N : ℕ) (v : SpinSpace N) (k : Fin (N + 1)) :
    (spinBasis N).repr v k = v k := by
  rw [spinBasis_def, EuclideanSpace.basisFun_repr]

@[simp] theorem inner_spinBasis_left (N : ℕ) (k : Fin (N + 1)) (v : SpinSpace N) :
    ⟪spinBasis N k, v⟫_ℂ = v k := by
  rw [spinBasis_apply, EuclideanSpace.basisFun_inner]

/-! ### 2. Two-Mode Fock Basis, Unitary Identification, and Condensed States -/

private def castSector {m n : ℕ} (h : m = n) (ψ : TwoModeFock m) : TwoModeFock n := h ▸ ψ
private theorem castSector_rfl {m : ℕ} (ψ : TwoModeFock m) : castSector rfl ψ = ψ := rfl
private theorem castSector_trans {m n k : ℕ} (h₁ : m = n) (h₂ : n = k) (ψ : TwoModeFock m) :
    castSector h₂ (castSector h₁ ψ) = castSector (h₁.trans h₂) ψ := by subst h₁; subst h₂; rfl
private theorem inner_castSector_left {m n : ℕ} (h : m = n) (ψ : TwoModeFock m)
    (φ : TwoModeFock n) : ⟪castSector h ψ, φ⟫_ℂ = ⟪ψ, castSector h.symm φ⟫_ℂ := by
  subst h; rfl
private theorem castSector_symPow {m n : ℕ} (h : m = n) (f : EuclideanSpace ℂ (Fin 2)) :
    castSector h (SymmetricFock.symPow m f) = SymmetricFock.symPow n f := by subst h; rfl
private theorem castSector_createSector {m n : ℕ} (h : m = n) (h1 : m + 1 = n + 1)
    (f : EuclideanSpace ℂ (Fin 2)) (ψ : TwoModeFock m) :
    castSector h1 (SymmetricFock.createSector m f ψ) =
      SymmetricFock.createSector n f (castSector h ψ) := by subst h; rfl
private theorem inner_castSector_both {m₁ m₂ n : ℕ} (h₁ : m₁ = n) (h₂ : m₂ = n)
    (ψ : TwoModeFock m₁) (φ : TwoModeFock m₂) :
    ⟪castSector h₁ ψ, castSector h₂ φ⟫_ℂ = ⟪castSector (h₁.trans h₂.symm) ψ, φ⟫_ℂ := by
  subst h₁; subst h₂; rfl
private theorem castSector_proof_irrel {m n : ℕ} (h₁ h₂ : m = n) (ψ : TwoModeFock m) :
    castSector h₁ ψ = castSector h₂ ψ := rfl

private def iterCreateZero (f : EuclideanSpace ℂ (Fin 2)) :
    ∀ n : ℕ, TwoModeFock n
  | 0 => SymmetricFock.symPow 0 0
  | n + 1 => SymmetricFock.createSector n f (iterCreateZero f n)

private def iterCreate (f : EuclideanSpace ℂ (Fin 2)) :
    ∀ (n : ℕ) {m : ℕ}, TwoModeFock m → TwoModeFock (m + n)
  | 0, _, ψ => ψ
  | n + 1, m, ψ => SymmetricFock.createSector (m + n) f (iterCreate f n ψ)

private theorem iterCreateZero_eq (n : ℕ) (f : EuclideanSpace ℂ (Fin 2)) :
    iterCreateZero f n =
      ((Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ) • SymmetricFock.symPow n f := by
  induction n with
  | zero => simp [iterCreateZero, SymmetricFock.symPow_zero_eq_const f 0]
  | succ m ih =>
    rw [iterCreateZero, ih, map_smul, SymmetricFock.createSector_symPow_self, smul_smul,
      Nat.factorial_succ]
    congr 1
    push_cast
    rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity)]
    congr 2
    ring

private theorem annihilSector_modeOne_iterCreateZero (k : ℕ) :
    SymmetricFock.annihilSector k modeOne (iterCreateZero modeTwo (k + 1)) = 0 := by
  rw [iterCreateZero_eq, map_smul, SymmetricFock.annihilSector_symPow, inner_modeOne_modeTwo,
    mul_zero, zero_smul, smul_zero]

private theorem annihilSector_modeOne_iterCreate (k a : ℕ) :
    SymmetricFock.annihilSector (k + a) modeOne
        (iterCreate modeOne (a + 1) (iterCreateZero modeTwo k)) =
      ((a + 1 : ℕ) : ℂ) • iterCreate modeOne a (iterCreateZero modeTwo k) := by
  induction a with
  | zero =>
    cases k with
    | zero => simp [iterCreate, iterCreateZero, SymmetricFock.annihilSector_createSector_zero]
    | succ k' =>
      have hccr := SymmetricFock.annihilSector_createSector_succ k' modeOne modeOne
        (iterCreateZero modeTwo (k' + 1))
      rw [annihilSector_modeOne_iterCreateZero, map_zero, sub_zero, inner_modeOne_self,
        one_smul] at hccr
      simpa [iterCreate] using hccr
  | succ a' ih =>
    have hccr := SymmetricFock.annihilSector_createSector_succ (k + a') modeOne modeOne
      (iterCreate modeOne (a' + 1) (iterCreateZero modeTwo k))
    rw [ih, map_smul, inner_modeOne_self, one_smul, sub_eq_iff_eq_add] at hccr
    change SymmetricFock.annihilSector (k + a' + 1) modeOne
        (SymmetricFock.createSector (k + a' + 1) modeOne
          (iterCreate modeOne (a' + 1) (iterCreateZero modeTwo k))) = _
    have heq : SymmetricFock.createSector (k + a') modeOne
        (iterCreate modeOne a' (iterCreateZero modeTwo k)) =
        iterCreate modeOne (a' + 1) (iterCreateZero modeTwo k) := rfl
    rw [hccr, heq]
    push_cast
    module

private theorem inner_iterCreate_eq :
    ∀ (a b k l : ℕ) (h : k + a = l + b),
      ⟪castSector h (iterCreate modeOne a (iterCreateZero modeTwo k)),
        iterCreate modeOne b (iterCreateZero modeTwo l)⟫_ℂ =
        if a = b then ((a.factorial * k.factorial : ℕ) : ℂ) else 0
  | 0, 0, k, l, h => by
    obtain rfl : k = l := by omega
    simp only [Nat.add_zero, iterCreate, Nat.factorial_zero, one_mul, ↓reduceIte, castSector_rfl]
    rw [iterCreateZero_eq, inner_smul_left, inner_smul_right, SymmetricFock.inner_symPow,
      inner_modeTwo_self, one_pow, mul_one, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by positivity)]
    norm_cast
  | 0, b' + 1, k, l, h => by
    obtain rfl : k = l + b' + 1 := by omega
    rw [castSector_proof_irrel h (rfl : l + b' + 1 + 0 = (l + b') + 1), castSector_rfl]
    change ⟪iterCreateZero modeTwo (l + b' + 1),
      SymmetricFock.createSector (l + b') modeOne
        (iterCreate modeOne b' (iterCreateZero modeTwo l))⟫_ℂ = 0
    rw [SymmetricFock.inner_createSector_right, annihilSector_modeOne_iterCreateZero,
      inner_zero_left]
  | a' + 1, 0, k, l, h => by
    obtain rfl : l = k + a' + 1 := by omega
    rw [castSector_proof_irrel h (rfl : k + (a' + 1) = (k + a') + 1), castSector_rfl]
    change ⟪SymmetricFock.createSector (k + a') modeOne
        (iterCreate modeOne a' (iterCreateZero modeTwo k)),
      iterCreateZero modeTwo (k + a' + 1)⟫_ℂ = 0
    rw [SymmetricFock.inner_createSector_left, annihilSector_modeOne_iterCreateZero,
      inner_zero_right]
  | a' + 1, b' + 1, k, l, h => by
    have h' : k + a' = l + b' := by omega
    have ih := inner_iterCreate_eq a' b' k l h'
    change ⟪castSector h (SymmetricFock.createSector (k + a') modeOne
        (iterCreate modeOne a' (iterCreateZero modeTwo k))),
      SymmetricFock.createSector (l + b') modeOne
        (iterCreate modeOne b' (iterCreateZero modeTwo l))⟫_ℂ =
      if a' + 1 = b' + 1 then (((a' + 1).factorial * k.factorial : ℕ) : ℂ) else 0
    rw [castSector_createSector h' h, SymmetricFock.inner_createSector_left]
    change ⟪castSector h' (iterCreate modeOne a' (iterCreateZero modeTwo k)),
      SymmetricFock.annihilSector (l + b') modeOne
        (iterCreate modeOne (b' + 1) (iterCreateZero modeTwo l))⟫_ℂ = _
    rw [annihilSector_modeOne_iterCreate, inner_smul_right, ih]
    by_cases hab : a' = b'
    · subst hab; simp only [↓reduceIte, Nat.factorial_succ]; push_cast; ring
    · simp [hab]

private theorem inner_iterCreate_symPow (m a : ℕ) (ψ : TwoModeFock m)
    (f e : EuclideanSpace ℂ (Fin 2)) :
    ⟪iterCreate e a ψ, SymmetricFock.symPow (m + a) f⟫_ℂ =
      (∏ i ∈ Finset.range a, ((Real.sqrt ((m + i + 1 : ℕ) : ℝ) : ℝ) : ℂ)) *
        ⟪e, f⟫_ℂ ^ a * ⟪ψ, SymmetricFock.symPow m f⟫_ℂ := by
  induction a with
  | zero => simp [iterCreate]
  | succ a' ih =>
    have hpow : SymmetricFock.symPow (m + (a' + 1)) f =
        SymmetricFock.symPow ((m + a') + 1) f := rfl
    rw [iterCreate, SymmetricFock.inner_createSector_left, hpow,
      SymmetricFock.annihilSector_symPow, inner_smul_right, ih, Finset.prod_range_succ, pow_succ']
    push_cast; ring

private theorem prod_add_mul_factorial (k d : ℕ) :
    (∏ i ∈ Finset.range d, (k + i + 1)) * k.factorial = (k + d).factorial := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.prod_range_succ, Nat.mul_right_comm, ih, ← Nat.add_assoc,
      Nat.mul_comm _ (k + d + 1), Nat.factorial_succ]

/-- Normalized Fock number state $|N - k, k\rangle$ in `TwoModeFock N`. -/
def fockBasisVec (N : ℕ) (k : Fin (N + 1)) : TwoModeFock N :=
  let a := N - k.val
  have hk : k.val + a = N := Nat.add_sub_of_le (Nat.le_of_lt_succ k.isLt)
  (((Real.sqrt ((a.factorial * k.val.factorial : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) •
    castSector hk (iterCreate modeOne a (iterCreateZero modeTwo k.val))

private theorem fockBasisVec_eq_castSector (N : ℕ) (k : Fin (N + 1)) :
    fockBasisVec N k =
      (((Real.sqrt (((N - k.val).factorial * k.val.factorial : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) •
        castSector (Nat.add_sub_of_le (Nat.le_of_lt_succ k.isLt))
          (iterCreate modeOne (N - k.val) (iterCreateZero modeTwo k.val)) := by
  unfold fockBasisVec; rfl

theorem inner_fockBasisVec_symPow (N : ℕ) (k : Fin (N + 1))
    (f : EuclideanSpace ℂ (Fin 2)) :
    ⟪fockBasisVec N k, SymmetricFock.symPow N f⟫_ℂ =
      ((Real.sqrt (N.choose k.val : ℝ) : ℝ) : ℂ) * f 0 ^ (N - k.val) * f 1 ^ k.val := by
  have hk_le : k.val ≤ N := Nat.le_of_lt_succ k.isLt
  have hk : k.val + (N - k.val) = N := Nat.add_sub_of_le hk_le
  rw [fockBasisVec_eq_castSector, inner_smul_left, Complex.conj_ofReal, inner_castSector_left,
    castSector_symPow hk.symm, inner_iterCreate_symPow, iterCreateZero_eq, inner_smul_left,
    Complex.conj_ofReal, SymmetricFock.inner_symPow, inner_modeOne_left, inner_modeTwo_left]
  have hreal :
      (Real.sqrt (((N - k.val).factorial * k.val.factorial : ℕ) : ℝ))⁻¹ *
          ((∏ i ∈ Finset.range (N - k.val), Real.sqrt ((k.val + i + 1 : ℕ) : ℝ)) *
            Real.sqrt (k.val.factorial : ℝ)) = Real.sqrt (N.choose k.val : ℝ) := by
    have hnat := prod_add_mul_factorial k.val (N - k.val)
    rw [hk] at hnat
    have hprod :
        (∏ i ∈ Finset.range (N - k.val), Real.sqrt ((k.val + i + 1 : ℕ) : ℝ)) *
          Real.sqrt (k.val.factorial : ℝ) = Real.sqrt (N.factorial : ℝ) := by
      rw [← Real.sqrt_prod _ (fun _ _ ↦ by positivity), ← Real.sqrt_mul (by positivity)]
      congr 1; exact_mod_cast hnat
    have hpos : (0 : ℝ) < ((N - k.val).factorial * k.val.factorial : ℕ) := by positivity
    rw [hprod, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
    congr 1
    rw [inv_mul_eq_div, div_eq_iff hpos.ne']
    have hc : N.choose k.val * ((N - k.val).factorial * k.val.factorial) = N.factorial := by
      rw [mul_comm (N - k.val).factorial, ← mul_assoc]
      exact Nat.choose_mul_factorial_mul_factorial hk_le
    exact_mod_cast hc.symm
  have hsc :
      (((Real.sqrt (((N - k.val).factorial * k.val.factorial : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) *
          ((∏ i ∈ Finset.range (N - k.val),
              ((Real.sqrt ((k.val + i + 1 : ℕ) : ℝ) : ℝ) : ℂ)) *
            ((Real.sqrt (k.val.factorial : ℝ) : ℝ) : ℂ)) =
        ((Real.sqrt (N.choose k.val : ℝ) : ℝ) : ℂ) := by
    have hc := congrArg ((↑) : ℝ → ℂ) hreal
    simpa only [Complex.ofReal_mul, Complex.ofReal_prod] using hc
  linear_combination (f 0 ^ (N - k.val) * f 1 ^ k.val) * hsc

theorem inner_fockBasisVec (N : ℕ) (k l : Fin (N + 1)) :
    ⟪fockBasisVec N k, fockBasisVec N l⟫_ℂ = if k = l then 1 else 0 := by
  have hk := Nat.add_sub_of_le (Nat.le_of_lt_succ k.isLt)
  have hl := Nat.add_sub_of_le (Nat.le_of_lt_succ l.isLt)
  have hlk : k.val + (N - k.val) = l.val + (N - l.val) := hk.trans hl.symm
  have hsub_iff : N - k.val = N - l.val ↔ k = l :=
    ⟨fun h0 ↦ Fin.ext (by omega), fun h0 ↦ by subst h0; rfl⟩
  rw [fockBasisVec_eq_castSector, fockBasisVec_eq_castSector, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, inner_castSector_both hk hl, castSector_proof_irrel _ hlk,
    inner_iterCreate_eq _ _ _ _ hlk]
  simp only [hsub_iff]
  split_ifs with hkl
  · subst hkl
    have hpos : (0 : ℝ) < ((N - k.val).factorial * k.val.factorial : ℕ) := by positivity
    have hreal :
        (Real.sqrt (((N - k.val).factorial * k.val.factorial : ℕ) : ℝ))⁻¹ *
          ((Real.sqrt (((N - k.val).factorial * k.val.factorial : ℕ) : ℝ))⁻¹ *
            (((N - k.val).factorial * k.val.factorial : ℕ) : ℝ)) = 1 := by
      rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
    exact_mod_cast hreal
  · simp

theorem orthonormal_fockBasisVec (N : ℕ) : Orthonormal ℂ (fockBasisVec N) := by
  rw [orthonormal_iff_ite]; exact inner_fockBasisVec N

private theorem inner_twoMode (f g : EuclideanSpace ℂ (Fin 2)) :
    ⟪f, g⟫_ℂ = star (f 0) * g 0 + star (f 1) * g 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, starRingEnd_apply]; ring

theorem symPow_eq_sum_fockBasisVec (N : ℕ) (f : EuclideanSpace ℂ (Fin 2)) :
    SymmetricFock.symPow N f =
      ∑ k : Fin (N + 1), ⟪fockBasisVec N k, SymmetricFock.symPow N f⟫_ℂ • fockBasisVec N k := by
  refine SymmetricFock.eq_of_inner_symPow_right fun g ↦ ?_
  rw [SymmetricFock.inner_symPow, inner_twoMode, add_comm (star (f 0) * g 0), add_pow,
    sum_inner, ← Fin.sum_univ_eq_sum_range (fun m : ℕ ↦
      (star (f 1) * g 1) ^ m * (star (f 0) * g 0) ^ (N - m) * (N.choose m : ℂ)) (N + 1)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [inner_smul_left, inner_fockBasisVec_symPow, inner_fockBasisVec_symPow]
  simp only [map_mul, map_pow, Complex.conj_ofReal]
  simp only [starRingEnd_apply]
  have hc : ((Real.sqrt (N.choose k.val : ℝ) : ℝ) : ℂ) *
      ((Real.sqrt (N.choose k.val : ℝ) : ℝ) : ℂ) = (N.choose k.val : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (by positivity)
  rw [mul_pow, mul_pow]
  linear_combination (star (f 0) ^ (N - k.val) * star (f 1) ^ k.val *
    (g 0 ^ (N - k.val) * g 1 ^ k.val)) * hc.symm

theorem span_range_fockBasisVec (N : ℕ) :
    Submodule.span ℂ (Set.range (fockBasisVec N)) = ⊤ := by
  let S := Submodule.span ℂ (Set.range (fockBasisVec N))
  have : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have hclosed : IsClosed (S : Set (TwoModeFock N)) := S.isClosed_of_finiteDimensional
  have hmem : ∀ f : EuclideanSpace ℂ (Fin 2), SymmetricFock.symPow N f ∈ S := fun f ↦ by
    rw [symPow_eq_sum_fockBasisVec]
    exact Submodule.sum_mem _ fun k _ ↦ S.smul_mem _ (Submodule.subset_span ⟨k, rfl⟩)
  have hle : (Submodule.span ℂ
      (Set.range (SymmetricFock.symPow (H := EuclideanSpace ℂ (Fin 2)) N))).topologicalClosure ≤
      S :=
    Submodule.topologicalClosure_minimal _
      (Submodule.span_le.mpr (Set.range_subset_iff.mpr hmem)) hclosed
  rw [SymmetricFock.topologicalClosure_span_range_symPow] at hle
  exact top_unique hle

/-- Orthonormal Fock basis $\{|N - k, k\rangle\}_{k=0}^N$ of `TwoModeFock N`. -/
def fockBasis (N : ℕ) : OrthonormalBasis (Fin (N + 1)) ℂ (TwoModeFock N) :=
  OrthonormalBasis.mk (orthonormal_fockBasisVec N) (le_of_eq (span_range_fockBasisVec N).symm)

theorem fockBasis_def (N : ℕ) :
    fockBasis N =
      OrthonormalBasis.mk (orthonormal_fockBasisVec N)
        (le_of_eq (span_range_fockBasisVec N).symm) := by
  unfold fockBasis; rfl

@[simp] theorem fockBasis_apply (N : ℕ) (k : Fin (N + 1)) :
    fockBasis N k = fockBasisVec N k := by
  rw [fockBasis_def, OrthonormalBasis.coe_mk]

/-- Canonical unitary equivalence `TwoModeFock N ≃ₗᵢ[ℂ] SpinSpace N` sending
`fockBasisVec N k` to `spinBasis N k`. -/
def fockSpinEquiv (N : ℕ) : TwoModeFock N ≃ₗᵢ[ℂ] SpinSpace N :=
  (fockBasis N).repr

theorem fockSpinEquiv_def (N : ℕ) : fockSpinEquiv N = (fockBasis N).repr := by
  unfold fockSpinEquiv; rfl

@[simp] theorem fockSpinEquiv_apply_apply (N : ℕ) (ψ : TwoModeFock N) (k : Fin (N + 1)) :
    fockSpinEquiv N ψ k = ⟪fockBasisVec N k, ψ⟫_ℂ := by
  rw [fockSpinEquiv_def, OrthonormalBasis.repr_apply_apply, fockBasis_apply]

@[simp] theorem fockSpinEquiv_fockBasisVec (N : ℕ) (k : Fin (N + 1)) :
    fockSpinEquiv N (fockBasisVec N k) = spinBasis N k := by
  rw [fockSpinEquiv_def, ← fockBasis_apply N k, OrthonormalBasis.repr_self, spinBasis_apply,
    EuclideanSpace.basisFun_apply]

@[simp] theorem fockSpinEquiv_symm_spinBasis (N : ℕ) (k : Fin (N + 1)) :
    (fockSpinEquiv N).symm (spinBasis N k) = fockBasisVec N k := by
  rw [← fockSpinEquiv_fockBasisVec N k, LinearIsometryEquiv.symm_apply_apply]

/-- Condensed two-mode bosonic state $|\psi_1, \psi_2\rangle$ (`RESUMBIT.tex`, line 72). -/
def condensedState (N : ℕ) (ψ₁ ψ₂ : ℂ) : TwoModeFock N :=
  SymmetricFock.symPow N (ψ₁ • modeOne + ψ₂ • modeTwo)

theorem condensedState_def (N : ℕ) (ψ₁ ψ₂ : ℂ) :
    condensedState N ψ₁ ψ₂ = SymmetricFock.symPow N (ψ₁ • modeOne + ψ₂ • modeTwo) := by
  unfold condensedState; rfl

theorem condensedState_eq_iter_create (N : ℕ) (ψ₁ ψ₂ : ℂ) :
    condensedState N ψ₁ ψ₂ =
      (((Real.sqrt (N.factorial : ℝ))⁻¹ : ℝ) : ℂ) •
        Nat.rec (SymmetricFock.symPow 0 (0 : EuclideanSpace ℂ (Fin 2)))
          (fun m ψ ↦ SymmetricFock.createSector m (ψ₁ • modeOne + ψ₂ • modeTwo) ψ) N := by
  rw [condensedState_def, ← SymmetricFock.createSector_iter_symPow_zero, smul_smul]
  have hne : Real.sqrt (N.factorial : ℝ) ≠ 0 :=
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr N.factorial_pos)).ne'
  rw [← Complex.ofReal_mul, inv_mul_cancel₀ hne, Complex.ofReal_one, one_smul]

theorem fockSpinEquiv_condensedState (N : ℕ) (ψ₁ ψ₂ : ℂ) (k : Fin (N + 1)) :
    fockSpinEquiv N (condensedState N ψ₁ ψ₂) k =
      ((Real.sqrt (N.choose k.val : ℝ) : ℝ) : ℂ) * ψ₁ ^ (N - k.val) * ψ₂ ^ k.val := by
  rw [fockSpinEquiv_apply_apply, condensedState_def, inner_fockBasisVec_symPow]
  have h0 : (ψ₁ • modeOne + ψ₂ • modeTwo) 0 = ψ₁ := by
    rw [← inner_modeOne_left, inner_add_right, inner_smul_right, inner_smul_right,
      inner_modeOne_self, inner_modeOne_modeTwo, mul_one, mul_zero, add_zero]
  have h1 : (ψ₁ • modeOne + ψ₂ • modeTwo) 1 = ψ₂ := by
    rw [← inner_modeTwo_left, inner_add_right, inner_smul_right, inner_smul_right,
      inner_modeTwo_modeOne, inner_modeTwo_self, mul_zero, mul_one, zero_add]
  rw [h0, h1]

/-- Fock/$\hat{J}_z$-basis expansion of a condensed two-mode state (`RESUMBIT.tex`,
Appendix A, `\label{app_2}` and `\label{app_3}`, lines 571–578). -/
theorem condensedState_eq_sum_fockBasisVec (N : ℕ) (ψ₁ ψ₂ : ℂ) :
    condensedState N ψ₁ ψ₂ =
      ∑ k : Fin (N + 1),
        (((Real.sqrt (N.choose k.val : ℝ) : ℝ) : ℂ) * ψ₁ ^ (N - k.val) * ψ₂ ^ k.val) •
          fockBasisVec N k := by
  rw [condensedState_def, symPow_eq_sum_fockBasisVec]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← condensedState_def, ← fockSpinEquiv_apply_apply, fockSpinEquiv_condensedState]

/-! ### 3. Bosonic and Spin Operators, Commutation Relations, and Conjugation -/

/-- Mode-1 number operator $\hat{n}_1 = \hat{a}_1^\dagger \hat{a}_1$ on `TwoModeFock N`. -/
def modeNumOp₁ : ∀ N : ℕ, TwoModeFock N →L[ℂ] TwoModeFock N
  | 0 => 0
  | n + 1 => SymmetricFock.createSector n modeOne ∘L SymmetricFock.annihilSector n modeOne

/-- Mode-2 number operator $\hat{n}_2 = \hat{a}_2^\dagger \hat{a}_2$ on `TwoModeFock N`. -/
def modeNumOp₂ : ∀ N : ℕ, TwoModeFock N →L[ℂ] TwoModeFock N
  | 0 => 0
  | n + 1 => SymmetricFock.createSector n modeTwo ∘L SymmetricFock.annihilSector n modeTwo

/-- Hopping operator $\hat{a}_1^\dagger \hat{a}_2$ on `TwoModeFock N`. -/
def hopOp₁₂ : ∀ N : ℕ, TwoModeFock N →L[ℂ] TwoModeFock N
  | 0 => 0
  | n + 1 => SymmetricFock.createSector n modeOne ∘L SymmetricFock.annihilSector n modeTwo

/-- Hopping operator $\hat{a}_2^\dagger \hat{a}_1 = \hat{a}_1 \hat{a}_2^\dagger$ on
`TwoModeFock N`. -/
def hopOp₂₁ : ∀ N : ℕ, TwoModeFock N →L[ℂ] TwoModeFock N
  | 0 => 0
  | n + 1 => SymmetricFock.createSector n modeTwo ∘L SymmetricFock.annihilSector n modeOne

@[simp] theorem modeNumOp₁_zero : modeNumOp₁ 0 = 0 := by unfold modeNumOp₁; rfl
@[simp] theorem modeNumOp₂_zero : modeNumOp₂ 0 = 0 := by unfold modeNumOp₂; rfl
@[simp] theorem hopOp₁₂_zero : hopOp₁₂ 0 = 0 := by unfold hopOp₁₂; rfl
@[simp] theorem hopOp₂₁_zero : hopOp₂₁ 0 = 0 := by unfold hopOp₂₁; rfl

theorem modeNumOp₁_succ (n : ℕ) :
    modeNumOp₁ (n + 1) =
      SymmetricFock.createSector n modeOne ∘L SymmetricFock.annihilSector n modeOne := by
  unfold modeNumOp₁; rfl
theorem modeNumOp₂_succ (n : ℕ) :
    modeNumOp₂ (n + 1) =
      SymmetricFock.createSector n modeTwo ∘L SymmetricFock.annihilSector n modeTwo := by
  unfold modeNumOp₂; rfl
theorem hopOp₁₂_succ (n : ℕ) :
    hopOp₁₂ (n + 1) =
      SymmetricFock.createSector n modeOne ∘L SymmetricFock.annihilSector n modeTwo := by
  unfold hopOp₁₂; rfl
theorem hopOp₂₁_succ (n : ℕ) :
    hopOp₂₁ (n + 1) =
      SymmetricFock.createSector n modeTwo ∘L SymmetricFock.annihilSector n modeOne := by
  unfold hopOp₂₁; rfl
@[simp] theorem modeNumOp₁_adjoint (N : ℕ) : (modeNumOp₁ N).adjoint = modeNumOp₁ N := by
  cases N with
  | zero => simp
  | succ n =>
    rw [modeNumOp₁_succ, ContinuousLinearMap.adjoint_comp, SymmetricFock.createSector_adjoint,
      SymmetricFock.annihilSector_adjoint]
@[simp] theorem modeNumOp₂_adjoint (N : ℕ) : (modeNumOp₂ N).adjoint = modeNumOp₂ N := by
  cases N with
  | zero => simp
  | succ n =>
    rw [modeNumOp₂_succ, ContinuousLinearMap.adjoint_comp, SymmetricFock.createSector_adjoint,
      SymmetricFock.annihilSector_adjoint]
@[simp] theorem hopOp₁₂_adjoint (N : ℕ) : (hopOp₁₂ N).adjoint = hopOp₂₁ N := by
  cases N with
  | zero => simp
  | succ n =>
    rw [hopOp₁₂_succ, hopOp₂₁_succ, ContinuousLinearMap.adjoint_comp,
      SymmetricFock.createSector_adjoint, SymmetricFock.annihilSector_adjoint]
@[simp] theorem hopOp₂₁_adjoint (N : ℕ) : (hopOp₂₁ N).adjoint = hopOp₁₂ N := by
  cases N with
  | zero => simp
  | succ n =>
    rw [hopOp₂₁_succ, hopOp₁₂_succ, ContinuousLinearMap.adjoint_comp,
      SymmetricFock.createSector_adjoint, SymmetricFock.annihilSector_adjoint]

private theorem inner_create_annihil_symPow (n : ℕ) (e₁ e₂ f g : EuclideanSpace ℂ (Fin 2)) :
    ⟪SymmetricFock.createSector n e₁
        (SymmetricFock.annihilSector n e₂ (SymmetricFock.symPow (n + 1) f)),
      SymmetricFock.symPow (n + 1) g⟫_ℂ =
      ((n + 1 : ℕ) : ℂ) * ⟪f, e₂⟫_ℂ * ⟪e₁, g⟫_ℂ * ⟪f, g⟫_ℂ ^ n := by
  rw [SymmetricFock.inner_createSector_left, SymmetricFock.annihilSector_symPow,
    SymmetricFock.annihilSector_symPow, inner_smul_left, inner_smul_right,
    SymmetricFock.inner_symPow]
  simp only [map_mul, Complex.conj_ofReal]
  rw [inner_conj_symm]
  have hsq : ((Real.sqrt (n + 1 : ℝ) : ℝ) : ℂ) * ((Real.sqrt (n + 1 : ℝ) : ℝ) : ℂ) =
      ((n + 1 : ℕ) : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (by positivity)
  linear_combination (⟪f, e₂⟫_ℂ * ⟪e₁, g⟫_ℂ * ⟪f, g⟫_ℂ ^ n) * hsq

/-- Total particle-number conservation $\hat{n}_1 + \hat{n}_2 = N \hat{I}$ on `TwoModeFock N`. -/
theorem modeNumOp₁_add_modeNumOp₂ (N : ℕ) :
    modeNumOp₁ N + modeNumOp₂ N = (N : ℂ) • ContinuousLinearMap.id ℂ (TwoModeFock N) := by
  cases N with
  | zero => simp
  | succ n =>
    refine SymmetricFock.ext_symSector_clm fun f ↦
      SymmetricFock.eq_of_inner_symPow_right fun g ↦ ?_
    simp only [add_apply, modeNumOp₁_succ, modeNumOp₂_succ, ContinuousLinearMap.comp_apply,
      smul_apply, ContinuousLinearMap.id_apply, inner_add_left, inner_create_annihil_symPow,
      inner_smul_left, SymmetricFock.inner_symPow]
    have hparseval : ⟪f, modeOne⟫_ℂ * ⟪modeOne, g⟫_ℂ + ⟪f, modeTwo⟫_ℂ * ⟪modeTwo, g⟫_ℂ =
        ⟪f, g⟫_ℂ := by
      rw [← inner_conj_symm f modeOne, ← inner_conj_symm f modeTwo, inner_modeOne_left,
        inner_modeTwo_left, inner_modeOne_left, inner_modeTwo_left, inner_twoMode f g]
      simp
    calc
      ((n + 1 : ℕ) : ℂ) * ⟪f, modeOne⟫_ℂ * ⟪modeOne, g⟫_ℂ * ⟪f, g⟫_ℂ ^ n +
          ((n + 1 : ℕ) : ℂ) * ⟪f, modeTwo⟫_ℂ * ⟪modeTwo, g⟫_ℂ * ⟪f, g⟫_ℂ ^ n
        = ((n + 1 : ℕ) : ℂ) *
            (⟪f, modeOne⟫_ℂ * ⟪modeOne, g⟫_ℂ + ⟪f, modeTwo⟫_ℂ * ⟪modeTwo, g⟫_ℂ) *
            ⟪f, g⟫_ℂ ^ n := by ring
      _ = starRingEnd ℂ ((n + 1 : ℕ) : ℂ) * ⟪f, g⟫_ℂ ^ (n + 1) := by
        rw [hparseval, pow_succ', map_natCast]; ring

private theorem annihilSector_castSector {m n : ℕ} (hm : m + 1 = n + 1)
    (e : EuclideanSpace ℂ (Fin 2)) (ψ : TwoModeFock (m + 1)) :
    SymmetricFock.annihilSector n e (castSector hm ψ) =
      castSector (Nat.succ.inj hm) (SymmetricFock.annihilSector m e ψ) := by
  cases Nat.succ.inj hm; rfl

private theorem castSector_smul {m n : ℕ} (h : m = n) (c : ℂ) (ψ : TwoModeFock m) :
    castSector h (c • ψ) = c • castSector h ψ := by
  subst h; rfl

private theorem castSector_iterCreateZero {m n : ℕ} (h : m = n) :
    castSector h (iterCreateZero modeTwo m) = iterCreateZero modeTwo n := by
  subst h; rfl

private theorem iterCreate_congr_right {a b m p : ℕ} (hab : a = b)
    (h1 : m + a = p) (h2 : m + b = p) (ψ : TwoModeFock m) :
    castSector h1 (iterCreate modeOne a ψ) = castSector h2 (iterCreate modeOne b ψ) := by
  subst hab; rfl

private theorem castSector_iterCreate_congr {a b m n p : ℕ}
    (hab : a = b) (hmn : m = n) (h1 : m + a = p) (h2 : n + b = p)
    (ψ : TwoModeFock m) (φ : TwoModeFock n) (hψ : castSector hmn ψ = φ) :
    castSector h1 (iterCreate modeOne a ψ) = castSector h2 (iterCreate modeOne b φ) := by
  subst hab hmn hψ; rfl

private theorem inv_sqrt_fac_mul_succ (a b : ℕ) :
    (Real.sqrt (((a + 1).factorial * b : ℕ) : ℝ))⁻¹ * ((a + 1 : ℕ) : ℝ) =
      Real.sqrt ((a + 1 : ℕ) : ℝ) * (Real.sqrt ((a.factorial * b : ℕ) : ℝ))⁻¹ := by
  have hpos : (0 : ℝ) < (a : ℝ) + 1 := by positivity
  have hne : Real.sqrt ((a : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  rw [Nat.factorial_succ, mul_assoc]; push_cast
  rw [Real.sqrt_mul hpos.le, mul_inv]
  have hsq : Real.sqrt ((a : ℝ) + 1) * Real.sqrt ((a : ℝ) + 1) = (a : ℝ) + 1 :=
    Real.mul_self_sqrt hpos.le
  nth_rw 2 [← hsq]
  linear_combination
    (Real.sqrt ((a : ℝ) + 1) * (Real.sqrt ((a.factorial : ℝ) * (b : ℝ)))⁻¹) *
      inv_mul_cancel₀ hne

private theorem annihilSector_modeTwo_iterCreateZero (k : ℕ) :
    SymmetricFock.annihilSector k modeTwo (iterCreateZero modeTwo (k + 1)) =
      ((k + 1 : ℕ) : ℂ) • iterCreateZero modeTwo k := by
  rw [iterCreateZero_eq (k + 1), iterCreateZero_eq k, map_smul,
    SymmetricFock.annihilSector_symPow, inner_modeTwo_self, mul_one, smul_smul, smul_smul,
    Nat.factorial_succ]
  congr 1
  have hpos : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
  have hr : Real.sqrt (((k + 1) * k.factorial : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ) =
      ((k + 1 : ℕ) : ℝ) * Real.sqrt (k.factorial : ℝ) := by
    push_cast; rw [Real.sqrt_mul hpos, mul_right_comm, Real.mul_self_sqrt hpos]
  exact_mod_cast hr

private theorem annihilSector_modeTwo_iterCreate :
    ∀ (a k : ℕ) (h : (k + 1) + a = (k + a) + 1),
      SymmetricFock.annihilSector (k + a) modeTwo
          (castSector h (iterCreate modeOne a (iterCreateZero modeTwo (k + 1)))) =
        ((k + 1 : ℕ) : ℂ) • iterCreate modeOne a (iterCreateZero modeTwo k)
  | 0, k, h => by
    simpa [iterCreate, castSector_rfl] using annihilSector_modeTwo_iterCreateZero k
  | a' + 1, k, h => by
    have h' : (k + 1) + a' = (k + a') + 1 := by omega
    have ih := annihilSector_modeTwo_iterCreate a' k h'
    have hccr := SymmetricFock.annihilSector_createSector_succ (k + a') modeTwo modeOne
      (castSector h' (iterCreate modeOne a' (iterCreateZero modeTwo (k + 1))))
    rw [inner_modeTwo_modeOne, zero_smul, sub_eq_zero, ih, map_smul] at hccr
    have hc : castSector h (iterCreate modeOne (a' + 1) (iterCreateZero modeTwo (k + 1))) =
        SymmetricFock.createSector ((k + a') + 1) modeOne
          (castSector h' (iterCreate modeOne a' (iterCreateZero modeTwo (k + 1)))) :=
      castSector_createSector h' h modeOne _
    change SymmetricFock.annihilSector ((k + a') + 1) modeTwo
        (castSector h (iterCreate modeOne (a' + 1) (iterCreateZero modeTwo (k + 1)))) = _
    rw [hc, hccr]; rfl

private theorem annihilSector_modeTwo_iterCreate_zero :
    ∀ (a : ℕ) (h : 0 + (a + 1) = a + 1),
      SymmetricFock.annihilSector a modeTwo
          (castSector h (iterCreate modeOne (a + 1) (iterCreateZero modeTwo 0))) = 0
  | 0, h => by
    have hc : castSector h (iterCreate modeOne 1 (iterCreateZero modeTwo 0)) =
        SymmetricFock.createSector 0 modeOne (SymmetricFock.symPow 0 0) := rfl
    rw [hc, SymmetricFock.annihilSector_createSector_zero, inner_modeTwo_modeOne, zero_smul]
  | a' + 1, h => by
    have h' : 0 + (a' + 1) = a' + 1 := by omega
    have hccr := SymmetricFock.annihilSector_createSector_succ a' modeTwo modeOne
      (castSector h' (iterCreate modeOne (a' + 1) (iterCreateZero modeTwo 0)))
    rw [inner_modeTwo_modeOne, zero_smul, sub_eq_zero,
      annihilSector_modeTwo_iterCreate_zero a' h', map_zero] at hccr
    have hc : castSector h (iterCreate modeOne (a' + 2) (iterCreateZero modeTwo 0)) =
        SymmetricFock.createSector (a' + 1) modeOne
          (castSector h' (iterCreate modeOne (a' + 1) (iterCreateZero modeTwo 0))) :=
      castSector_createSector h' h modeOne _
    rw [hc, hccr]

theorem annihilSector_modeOne_fockBasisVec (n : ℕ) (k : Fin (n + 2)) :
    SymmetricFock.annihilSector n modeOne (fockBasisVec (n + 1) k) =
      if h : k.val < n + 1 then
        ((Real.sqrt ((n + 1 - k.val : ℕ) : ℝ) : ℝ) : ℂ) • fockBasisVec n ⟨k.val, h⟩
      else 0 := by
  rw [fockBasisVec_eq_castSector]
  by_cases hk : k.val < n + 1
  · simp only [hk, ↓reduceDIte, map_smul, fockBasisVec_eq_castSector]
    have ha : n + 1 - k.val = (n - k.val) + 1 := by omega
    have h2 : (k.val + (n - k.val)) + 1 = n + 1 := by omega
    rw [iterCreate_congr_right ha _ h2, annihilSector_castSector h2,
      annihilSector_modeOne_iterCreate, castSector_smul,
      castSector_proof_irrel _ (Nat.add_sub_of_le (Nat.le_of_lt_succ hk)), smul_smul, smul_smul]
    congr 1
    have hsc := inv_sqrt_fac_mul_succ (n - k.val) k.val.factorial
    rw [← ha] at hsc ⊢
    exact_mod_cast hsc
  · simp only [hk, ↓reduceDIte, map_smul]
    have hkval : k.val = n + 1 := by omega
    have hc := castSector_iterCreate_congr (by omega : n + 1 - k.val = 0) hkval
      (Nat.add_sub_of_le (Nat.le_of_lt_succ k.isLt)) (rfl : n + 1 + 0 = n + 1)
      (iterCreateZero modeTwo k.val) (iterCreateZero modeTwo (n + 1))
      (castSector_iterCreateZero hkval)
    rw [hc, castSector_rfl]
    change _ • SymmetricFock.annihilSector n modeOne (iterCreateZero modeTwo (n + 1)) = 0
    rw [annihilSector_modeOne_iterCreateZero, smul_zero]

theorem annihilSector_modeTwo_fockBasisVec (n : ℕ) (k : Fin (n + 2)) :
    SymmetricFock.annihilSector n modeTwo (fockBasisVec (n + 1) k) =
      if h : 0 < k.val then
        ((Real.sqrt (k.val : ℝ) : ℝ) : ℂ) • fockBasisVec n ⟨k.val - 1, by omega⟩
      else 0 := by
  rw [fockBasisVec_eq_castSector]
  by_cases hk : 0 < k.val
  · simp only [hk, ↓reduceDIte, map_smul, fockBasisVec_eq_castSector]
    have hkp : k.val = (k.val - 1) + 1 := by omega
    have hka : (k.val - 1 + 1) + (n + 1 - k.val) = (k.val - 1 + (n + 1 - k.val)) + 1 := by omega
    have hka' : (k.val - 1 + (n + 1 - k.val)) + 1 = n + 1 := by omega
    have hc : castSector (Nat.add_sub_of_le (Nat.le_of_lt_succ k.isLt))
          (iterCreate modeOne (n + 1 - k.val) (iterCreateZero modeTwo k.val)) =
        castSector hka' (castSector hka
          (iterCreate modeOne (n + 1 - k.val) (iterCreateZero modeTwo (k.val - 1 + 1)))) := by
      rw [castSector_trans]
      exact castSector_iterCreate_congr rfl hkp _ _ _ _ (castSector_iterCreateZero hkp)
    have hc2 : castSector (show k.val - 1 + (n + 1 - k.val) = n by omega)
          (iterCreate modeOne (n + 1 - k.val) (iterCreateZero modeTwo (k.val - 1))) =
        castSector (Nat.add_sub_of_le (Nat.le_of_lt_succ (by omega : k.val - 1 < n + 1)))
          (iterCreate modeOne (n - (k.val - 1)) (iterCreateZero modeTwo (k.val - 1))) :=
      iterCreate_congr_right (by omega) _ _ _
    rw [hc, annihilSector_castSector hka', annihilSector_modeTwo_iterCreate, castSector_smul,
      hc2, smul_smul, smul_smul]
    congr 1
    have hsc := inv_sqrt_fac_mul_succ (k.val - 1) (n + 1 - k.val).factorial
    rw [show k.val - 1 + 1 = k.val by omega,
      mul_comm k.val.factorial _, mul_comm (k.val - 1).factorial _,
      show n + 1 - k.val = n - (k.val - 1) by omega] at hsc
    rw [show k.val - 1 + 1 = k.val by omega, show n + 1 - k.val = n - (k.val - 1) by omega]
    exact_mod_cast hsc
  · simp only [hk, ↓reduceDIte, map_smul]
    have hk0 : k.val = 0 := by omega
    have hc := castSector_iterCreate_congr (by omega : n + 1 - k.val = n + 1) hk0
      (Nat.add_sub_of_le (Nat.le_of_lt_succ k.isLt)) (Nat.zero_add (n + 1))
      (iterCreateZero modeTwo k.val) (iterCreateZero modeTwo 0) (castSector_iterCreateZero hk0)
    rw [hc, annihilSector_modeTwo_iterCreate_zero, smul_zero]

/-- Explicit matrix of $\hat{J}_z$ in `spinBasis N`. -/
def JzMat (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  Matrix.diagonal fun k ↦ (spinM N k : ℂ)

/-- Explicit matrix of the raising operator $\hat{J}_+$ in `spinBasis N`. -/
def JplusMat (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  Matrix.of fun k l ↦
    if k.val + 1 = l.val then ((Real.sqrt ((l.val * (N + 1 - l.val) : ℕ) : ℝ) : ℝ) : ℂ) else 0

/-- Explicit matrix of the lowering operator $\hat{J}_- = \hat{J}_+^\dagger$ in `spinBasis N`. -/
def JminusMat (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  (JplusMat N)ᴴ

/-- Explicit matrix of $\hat{J}_x = \frac{1}{2}(\hat{J}_+ + \hat{J}_-)$ in `spinBasis N`. -/
def JxMat (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  (1 / 2 : ℂ) • (JplusMat N + JminusMat N)

/-- Explicit matrix of $\hat{J}_y = \frac{1}{2\mathrm{i}}(\hat{J}_+ - \hat{J}_-)$ in
`spinBasis N`. -/
def JyMat (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  (1 / (2 * Complex.I)) • (JplusMat N - JminusMat N)

theorem JzMat_def (N : ℕ) : JzMat N = Matrix.diagonal fun k ↦ (spinM N k : ℂ) := by
  unfold JzMat; rfl

theorem JplusMat_def (N : ℕ) :
    JplusMat N = Matrix.of fun k l ↦
      if k.val + 1 = l.val then
        ((Real.sqrt ((l.val * (N + 1 - l.val) : ℕ) : ℝ) : ℝ) : ℂ)
      else 0 := by
  unfold JplusMat; rfl

theorem JminusMat_def (N : ℕ) : JminusMat N = (JplusMat N)ᴴ := by unfold JminusMat; rfl
theorem JxMat_def (N : ℕ) : JxMat N = (1 / 2 : ℂ) • (JplusMat N + JminusMat N) := by
  unfold JxMat; rfl
theorem JyMat_def (N : ℕ) :
    JyMat N = (1 / (2 * Complex.I)) • (JplusMat N - JminusMat N) := by
  unfold JyMat; rfl

@[simp] theorem JzMat_apply (N : ℕ) (k l : Fin (N + 1)) :
    JzMat N k l = if k = l then (spinM N k : ℂ) else 0 := by
  rw [JzMat_def, Matrix.diagonal_apply]

@[simp] theorem JplusMat_apply (N : ℕ) (k l : Fin (N + 1)) :
    JplusMat N k l =
      if k.val + 1 = l.val then
        ((Real.sqrt ((l.val * (N + 1 - l.val) : ℕ) : ℝ) : ℝ) : ℂ)
      else 0 := by
  rw [JplusMat_def]; rfl

@[simp] theorem JminusMat_apply (N : ℕ) (k l : Fin (N + 1)) :
    JminusMat N k l =
      if l.val + 1 = k.val then
        ((Real.sqrt ((k.val * (N + 1 - k.val) : ℕ) : ℝ) : ℝ) : ℂ)
      else 0 := by
  rw [JminusMat_def, Matrix.conjTranspose_apply, JplusMat_apply]
  split_ifs <;> simp

@[simp] theorem JplusMat_conjTranspose (N : ℕ) : (JplusMat N)ᴴ = JminusMat N :=
  (JminusMat_def N).symm

@[simp] theorem JminusMat_conjTranspose (N : ℕ) : (JminusMat N)ᴴ = JplusMat N := by
  rw [JminusMat_def, Matrix.conjTranspose_conjTranspose]

@[simp] theorem JzMat_conjTranspose (N : ℕ) : (JzMat N)ᴴ = JzMat N := by
  ext k l
  simp only [Matrix.conjTranspose_apply, JzMat_apply]
  split_ifs <;> simp_all [eq_comm]

@[simp] theorem JxMat_conjTranspose (N : ℕ) : (JxMat N)ᴴ = JxMat N := by
  rw [JxMat_def, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
    JplusMat_conjTranspose, JminusMat_conjTranspose, add_comm (JminusMat N)]
  simp

@[simp] theorem JyMat_conjTranspose (N : ℕ) : (JyMat N)ᴴ = JyMat N := by
  rw [JyMat_def, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    JplusMat_conjTranspose, JminusMat_conjTranspose]
  have hstar : star (1 / (2 * Complex.I)) = -(1 / (2 * Complex.I)) := by simp
  rw [hstar, neg_smul, ← smul_neg, neg_sub]

private theorem JplusMat_mul_JminusMat_apply (N : ℕ) (i j : Fin (N + 1)) :
    (JplusMat N * JminusMat N) i j =
      if i = j then (((i.val + 1) * (N - i.val) : ℕ) : ℂ) else 0 := by
  rw [Matrix.mul_apply]
  by_cases hi : i.val < N
  · let m₀ : Fin (N + 1) := ⟨i.val + 1, by omega⟩
    rw [Finset.sum_eq_single m₀ _ (fun hm ↦ absurd (Finset.mem_univ m₀) hm)]
    · by_cases hij : i = j
      · subst hij
        simp only [m₀, JplusMat_apply, JminusMat_apply, ↓reduceIte,
          show N + 1 - (i.val + 1) = N - i.val by omega]
        exact_mod_cast Real.mul_self_sqrt (by positivity)
      · have hne : j.val + 1 ≠ m₀.val := fun h0 ↦ hij (Fin.ext (by dsimp [m₀] at h0; omega))
        simp [hij, JminusMat_apply, hne]
    · intro m _ hm
      simp [JplusMat_apply, show i.val + 1 ≠ m.val from fun h0 ↦ hm (Fin.ext h0.symm)]
  · have hsum0 : (∑ m : Fin (N + 1), JplusMat N i m * JminusMat N m j) = 0 :=
      Finset.sum_eq_zero fun m _ ↦ by simp [JplusMat_apply, show i.val + 1 ≠ m.val by omega]
    rw [hsum0]; split_ifs; · simp [show i.val = N by omega]
    · rfl

private theorem JminusMat_mul_JplusMat_apply (N : ℕ) (i j : Fin (N + 1)) :
    (JminusMat N * JplusMat N) i j =
      if i = j then ((i.val * (N + 1 - i.val) : ℕ) : ℂ) else 0 := by
  rw [Matrix.mul_apply]
  by_cases hi : 0 < i.val
  · let m₀ : Fin (N + 1) := ⟨i.val - 1, by omega⟩
    rw [Finset.sum_eq_single m₀ _ (fun hm ↦ absurd (Finset.mem_univ m₀) hm)]
    · by_cases hij : i = j
      · subst hij
        simp only [m₀, JminusMat_apply, JplusMat_apply, show i.val - 1 + 1 = i.val by omega,
          ↓reduceIte]
        exact_mod_cast Real.mul_self_sqrt (by positivity)
      · have hne : m₀.val + 1 ≠ j.val := fun h0 ↦ hij (Fin.ext (by dsimp [m₀] at h0; omega))
        simp [hij, JplusMat_apply, hne]
    · intro m _ hm
      simp [JminusMat_apply,
        show m.val + 1 ≠ i.val from fun h0 ↦ hm (Fin.ext (by dsimp [m₀]; omega))]
  · have hsum0 : (∑ m : Fin (N + 1), JminusMat N i m * JplusMat N m j) = 0 :=
      Finset.sum_eq_zero fun m _ ↦ by simp [JminusMat_apply, show m.val + 1 ≠ i.val by omega]
    rw [hsum0]; split_ifs; · simp [show i.val = 0 by omega]
    · rfl

theorem JplusMat_comm_JminusMat (N : ℕ) :
    JplusMat N * JminusMat N - JminusMat N * JplusMat N = (2 : ℂ) • JzMat N := by
  ext i j
  rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, JplusMat_mul_JminusMat_apply,
    JminusMat_mul_JplusMat_apply, JzMat_apply]
  split_ifs
  · have hi : i.val ≤ N := Nat.le_of_lt_succ i.isLt
    have hi' : i.val ≤ N + 1 := Nat.le_of_lt i.isLt
    rw [spinM_apply, Complex.ofReal_sub, Complex.ofReal_div]
    push_cast; rw [Nat.cast_sub hi, Nat.cast_sub hi']; push_cast; ring
  · simp

theorem JzMat_comm_JplusMat (N : ℕ) :
    JzMat N * JplusMat N - JplusMat N * JzMat N = JplusMat N := by
  ext i j
  rw [Matrix.sub_apply, JzMat_def, Matrix.diagonal_mul, Matrix.mul_diagonal, JplusMat_apply]
  split_ifs with h
  · rw [spinM_apply, spinM_apply, show (j.val : ℝ) = (i.val : ℝ) + 1 by exact_mod_cast h.symm]
    push_cast; ring
  · simp

theorem JzMat_comm_JminusMat (N : ℕ) :
    JzMat N * JminusMat N - JminusMat N * JzMat N = -JminusMat N := by
  ext i j
  rw [Matrix.sub_apply, Matrix.neg_apply, JzMat_def, Matrix.diagonal_mul, Matrix.mul_diagonal,
    JminusMat_apply]
  split_ifs with h
  · rw [spinM_apply, spinM_apply, show (i.val : ℝ) = (j.val : ℝ) + 1 by exact_mod_cast h.symm]
    push_cast; ring
  · simp

section Sl2Matrices

attribute [local instance 100] LieRing.ofAssociativeRing

theorem isSl2Triple_spinMatrices {N : ℕ} (hN : 1 ≤ N) :
    IsSl2Triple ((2 : ℂ) • JzMat N) (JplusMat N) (JminusMat N) where
  h_ne_zero := by
    intro h0
    have h00 := congrArg (fun M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ ↦ M 0 0) h0
    simp only [Matrix.smul_apply, smul_eq_mul, JzMat_apply, ↓reduceIte, spinM_apply, Fin.val_zero,
      Nat.cast_zero, sub_zero, Complex.ofReal_div, Complex.ofReal_natCast, Matrix.zero_apply]
      at h00
    norm_num at h00
    omega
  lie_e_f := JplusMat_comm_JminusMat N
  lie_h_e_nsmul := by
    change ((2 : ℂ) • JzMat N) * JplusMat N - JplusMat N * ((2 : ℂ) • JzMat N) =
      2 • JplusMat N
    rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, JzMat_comm_JplusMat, two_smul, two_smul]
  lie_h_f_nsmul := by
    change ((2 : ℂ) • JzMat N) * JminusMat N - JminusMat N * ((2 : ℂ) • JzMat N) =
      -(2 • JminusMat N)
    rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, JzMat_comm_JminusMat, smul_neg,
      two_smul, two_smul]

end Sl2Matrices

/-- Spin-$z$ operator $\hat{J}_z$ on `SpinSpace N`. -/
def Jz (N : ℕ) : SpinSpace N →L[ℂ] SpinSpace N := Matrix.toEuclideanCLM (𝕜 := ℂ) (JzMat N)

/-- Spin raising operator $\hat{J}_+$ on `SpinSpace N`. -/
def Jplus (N : ℕ) : SpinSpace N →L[ℂ] SpinSpace N :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (JplusMat N)

/-- Spin lowering operator $\hat{J}_-$ on `SpinSpace N`. -/
def Jminus (N : ℕ) : SpinSpace N →L[ℂ] SpinSpace N :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (JminusMat N)

/-- Spin-$x$ operator $\hat{J}_x$ on `SpinSpace N`. -/
def Jx (N : ℕ) : SpinSpace N →L[ℂ] SpinSpace N := Matrix.toEuclideanCLM (𝕜 := ℂ) (JxMat N)

/-- Spin-$y$ operator $\hat{J}_y$ on `SpinSpace N`. -/
def Jy (N : ℕ) : SpinSpace N →L[ℂ] SpinSpace N := Matrix.toEuclideanCLM (𝕜 := ℂ) (JyMat N)

theorem Jz_def (N : ℕ) : Jz N = Matrix.toEuclideanCLM (𝕜 := ℂ) (JzMat N) := by unfold Jz; rfl
theorem Jplus_def (N : ℕ) : Jplus N = Matrix.toEuclideanCLM (𝕜 := ℂ) (JplusMat N) := by
  unfold Jplus; rfl
theorem Jminus_def (N : ℕ) : Jminus N = Matrix.toEuclideanCLM (𝕜 := ℂ) (JminusMat N) := by
  unfold Jminus; rfl
theorem Jx_def (N : ℕ) : Jx N = Matrix.toEuclideanCLM (𝕜 := ℂ) (JxMat N) := by unfold Jx; rfl
theorem Jy_def (N : ℕ) : Jy N = Matrix.toEuclideanCLM (𝕜 := ℂ) (JyMat N) := by unfold Jy; rfl

theorem Jx_eq (N : ℕ) : Jx N = (1 / 2 : ℂ) • (Jplus N + Jminus N) := by
  rw [Jx_def, JxMat_def, map_smul, map_add, Jplus_def, Jminus_def]

theorem Jy_eq (N : ℕ) : Jy N = (1 / (2 * Complex.I)) • (Jplus N - Jminus N) := by
  rw [Jy_def, JyMat_def, map_smul, map_sub, Jplus_def, Jminus_def]

theorem Jplus_eq (N : ℕ) : Jplus N = Jx N + Complex.I • Jy N := by
  rw [Jx_eq, Jy_eq]; ext v i
  simp only [add_apply, sub_apply, smul_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul]
  field_simp [Complex.I_ne_zero]; ring

theorem Jminus_eq (N : ℕ) : Jminus N = Jx N - Complex.I • Jy N := by
  rw [Jx_eq, Jy_eq]; ext v i
  simp only [add_apply, sub_apply, smul_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul]
  field_simp [Complex.I_ne_zero]; ring

@[simp] theorem Jz_adjoint (N : ℕ) : (Jz N).adjoint = Jz N := by
  rw [← ContinuousLinearMap.star_eq_adjoint, Jz_def, ← map_star]
  exact congrArg (Matrix.toEuclideanCLM (𝕜 := ℂ)) (JzMat_conjTranspose N)

@[simp] theorem Jx_adjoint (N : ℕ) : (Jx N).adjoint = Jx N := by
  rw [← ContinuousLinearMap.star_eq_adjoint, Jx_def, ← map_star]
  exact congrArg (Matrix.toEuclideanCLM (𝕜 := ℂ)) (JxMat_conjTranspose N)

@[simp] theorem Jy_adjoint (N : ℕ) : (Jy N).adjoint = Jy N := by
  rw [← ContinuousLinearMap.star_eq_adjoint, Jy_def, ← map_star]
  exact congrArg (Matrix.toEuclideanCLM (𝕜 := ℂ)) (JyMat_conjTranspose N)

@[simp] theorem Jplus_adjoint (N : ℕ) : (Jplus N).adjoint = Jminus N := by
  rw [← ContinuousLinearMap.star_eq_adjoint, Jplus_def, ← map_star, Jminus_def]
  exact congrArg (Matrix.toEuclideanCLM (𝕜 := ℂ)) (JplusMat_conjTranspose N)

@[simp] theorem Jminus_adjoint (N : ℕ) : (Jminus N).adjoint = Jplus N := by
  rw [← ContinuousLinearMap.star_eq_adjoint, Jminus_def, ← map_star, Jplus_def]
  exact congrArg (Matrix.toEuclideanCLM (𝕜 := ℂ)) (JminusMat_conjTranspose N)

theorem Jplus_comm_Jminus (N : ℕ) :
    Jplus N ∘L Jminus N - Jminus N ∘L Jplus N = (2 : ℂ) • Jz N := by
  change Jplus N * Jminus N - Jminus N * Jplus N = (2 : ℂ) • Jz N
  rw [Jplus_def, Jminus_def, Jz_def, ← map_mul, ← map_mul, ← map_sub, ← map_smul,
    JplusMat_comm_JminusMat]

theorem Jz_comm_Jplus (N : ℕ) : Jz N ∘L Jplus N - Jplus N ∘L Jz N = Jplus N := by
  change Jz N * Jplus N - Jplus N * Jz N = Jplus N
  rw [Jz_def, Jplus_def, ← map_mul, ← map_mul, ← map_sub, JzMat_comm_JplusMat]

theorem Jz_comm_Jminus (N : ℕ) : Jz N ∘L Jminus N - Jminus N ∘L Jz N = -Jminus N := by
  change Jz N * Jminus N - Jminus N * Jz N = -Jminus N
  rw [Jz_def, Jminus_def, ← map_mul, ← map_mul, ← map_sub, ← map_neg, JzMat_comm_JminusMat]

theorem Jx_comm_Jy (N : ℕ) : Jx N ∘L Jy N - Jy N ∘L Jx N = Complex.I • Jz N := by
  have h1 : Jplus N * Jminus N - Jminus N * Jplus N = (2 : ℂ) • Jz N := Jplus_comm_Jminus N
  change Jx N * Jy N - Jy N * Jx N = Complex.I • Jz N
  rw [Jx_eq, Jy_eq, smul_mul_smul_comm, smul_mul_smul_comm,
    mul_comm (1 / (2 * Complex.I)) (1 / 2 : ℂ), ← smul_sub]
  have hsub : (Jplus N + Jminus N) * (Jplus N - Jminus N) -
      (Jplus N - Jminus N) * (Jplus N + Jminus N) =
      -((2 : ℂ) • (Jplus N * Jminus N - Jminus N * Jplus N)) := by
    rw [two_smul]; noncomm_ring
  rw [hsub, h1, smul_neg, ← neg_smul, smul_smul, smul_smul]
  congr 1; field_simp [Complex.I_ne_zero]; ring_nf; simp [Complex.I_sq]

theorem Jy_comm_Jz (N : ℕ) : Jy N ∘L Jz N - Jz N ∘L Jy N = Complex.I • Jx N := by
  have h1 : Jz N * Jplus N - Jplus N * Jz N = Jplus N := Jz_comm_Jplus N
  have h2 : Jz N * Jminus N - Jminus N * Jz N = -Jminus N := Jz_comm_Jminus N
  change Jy N * Jz N - Jz N * Jy N = Complex.I • Jx N
  rw [Jy_eq, Jx_eq, smul_mul_assoc, mul_smul_comm, ← smul_sub]
  have halg : (Jplus N - Jminus N) * Jz N - Jz N * (Jplus N - Jminus N) =
      -(Jz N * Jplus N - Jplus N * Jz N) + (Jz N * Jminus N - Jminus N * Jz N) := by
    noncomm_ring
  rw [halg, h1, h2, ← neg_add, smul_neg, ← neg_smul, smul_smul]
  congr 1; field_simp [Complex.I_ne_zero]; simp [Complex.I_sq]

theorem Jz_comm_Jx (N : ℕ) : Jz N ∘L Jx N - Jx N ∘L Jz N = Complex.I • Jy N := by
  have h1 : Jz N * Jplus N - Jplus N * Jz N = Jplus N := Jz_comm_Jplus N
  have h2 : Jz N * Jminus N - Jminus N * Jz N = -Jminus N := Jz_comm_Jminus N
  change Jz N * Jx N - Jx N * Jz N = Complex.I • Jy N
  rw [Jx_eq, Jy_eq, mul_smul_comm, smul_mul_assoc, ← smul_sub]
  have halg : Jz N * (Jplus N + Jminus N) - (Jplus N + Jminus N) * Jz N =
      (Jz N * Jplus N - Jplus N * Jz N) + (Jz N * Jminus N - Jminus N * Jz N) := by
    noncomm_ring
  rw [halg, h1, h2, ← sub_eq_add_neg, smul_smul]
  congr 1; field_simp [Complex.I_ne_zero]

private theorem toEuclideanCLM_spinBasis_apply (N : ℕ)
    (M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (k l : Fin (N + 1)) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) M (spinBasis N l) k = M k l := by
  rw [spinBasis_apply, EuclideanSpace.basisFun_apply]
  change (Matrix.toEuclideanCLM (𝕜 := ℂ) M (WithLp.toLp 2 (Pi.single l 1))) k = M k l
  rw [Matrix.toEuclideanCLM_toLp]
  simp [Matrix.mulVec_single]

@[simp] theorem Jz_spinBasis (N : ℕ) (k : Fin (N + 1)) :
    Jz N (spinBasis N k) = (spinM N k : ℂ) • spinBasis N k := by
  ext i
  rw [Jz_def, toEuclideanCLM_spinBasis_apply, JzMat_apply]
  simp only [PiLp.smul_apply, smul_eq_mul, spinBasis_apply, EuclideanSpace.basisFun_apply,
    PiLp.single_apply]
  by_cases hik : k = i
  · subst hik; simp
  · simp [Ne.symm hik]

theorem Jplus_spinBasis (N : ℕ) (k : Fin (N + 1)) :
    Jplus N (spinBasis N k) =
      if h : 0 < k.val then
        ((Real.sqrt ((k.val * (N + 1 - k.val) : ℕ) : ℝ) : ℝ) : ℂ) •
          spinBasis N ⟨k.val - 1, by omega⟩
      else 0 := by
  ext i
  rw [Jplus_def, toEuclideanCLM_spinBasis_apply, JplusMat_apply]
  by_cases hk : 0 < k.val
  · simp only [hk, ↓reduceDIte, PiLp.smul_apply, smul_eq_mul, spinBasis_apply,
      EuclideanSpace.basisFun_apply, PiLp.single_apply]
    by_cases h1 : i.val + 1 = k.val <;> by_cases h2 : i = ⟨k.val - 1, by omega⟩
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h1 hn),
        ite_eq_left_iff.mpr (fun hn ↦ absurd h2 hn), mul_one]
    · exfalso; apply h2; exact Fin.ext (by dsimp; omega)
    · exfalso; apply h1; have hval := congrArg Fin.val h2; dsimp at hval; omega
    · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h1),
        ite_eq_right_iff.mpr (fun hp ↦ absurd hp h2), mul_zero]
  · simp only [hk, ↓reduceDIte, PiLp.zero_apply, ite_eq_right_iff]
    intro h0; exfalso; omega

@[simp] theorem Jplus_spinBasis_zero (N : ℕ) : Jplus N (spinBasis N 0) = 0 := by
  rw [Jplus_spinBasis]; simp

theorem Jminus_spinBasis (N : ℕ) (k : Fin (N + 1)) :
    Jminus N (spinBasis N k) =
      if h : k.val < N then
        ((Real.sqrt (((k.val + 1) * (N - k.val) : ℕ) : ℝ) : ℝ) : ℂ) •
          spinBasis N ⟨k.val + 1, by omega⟩
      else 0 := by
  ext i
  rw [Jminus_def, toEuclideanCLM_spinBasis_apply, JminusMat_apply]
  by_cases hk : k.val < N
  · simp only [hk, ↓reduceDIte, PiLp.smul_apply, smul_eq_mul, spinBasis_apply,
      EuclideanSpace.basisFun_apply, PiLp.single_apply]
    by_cases h1 : k.val + 1 = i.val <;> by_cases h2 : i = ⟨k.val + 1, by omega⟩
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h1 hn),
        ite_eq_left_iff.mpr (fun hn ↦ absurd h2 hn), mul_one, ← h1,
        show N + 1 - (k.val + 1) = N - k.val by omega]
    · exfalso; apply h2; exact Fin.ext (by dsimp; omega)
    · exfalso; apply h1; have hval := congrArg Fin.val h2; dsimp at hval; omega
    · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h1),
        ite_eq_right_iff.mpr (fun hp ↦ absurd hp h2), mul_zero]
  · simp only [hk, ↓reduceDIte, PiLp.zero_apply, ite_eq_right_iff]
    intro h0; exfalso; omega

@[simp] theorem Jminus_spinBasis_last (N : ℕ) :
    Jminus N (spinBasis N ⟨N, Nat.lt_succ_self N⟩) = 0 := by
  rw [Jminus_spinBasis]; simp

private def conjFock (N : ℕ) (T : TwoModeFock N →L[ℂ] TwoModeFock N) :
    SpinSpace N →L[ℂ] SpinSpace N :=
  (fockSpinEquiv N).toLinearIsometry.toContinuousLinearMap ∘L T ∘L
    (fockSpinEquiv N).symm.toLinearIsometry.toContinuousLinearMap

private theorem conjFock_add (N : ℕ) (S T : TwoModeFock N →L[ℂ] TwoModeFock N) :
    conjFock N (S + T) = conjFock N S + conjFock N T := by ext v; simp [conjFock]
private theorem conjFock_sub (N : ℕ) (S T : TwoModeFock N →L[ℂ] TwoModeFock N) :
    conjFock N (S - T) = conjFock N S - conjFock N T := by ext v; simp [conjFock]
private theorem conjFock_smul (N : ℕ) (c : ℂ) (T : TwoModeFock N →L[ℂ] TwoModeFock N) :
    conjFock N (c • T) = c • conjFock N T := by ext v; simp [conjFock]
private theorem conjFock_comp (N : ℕ) (S T : TwoModeFock N →L[ℂ] TwoModeFock N) :
    conjFock N (S ∘L T) = conjFock N S ∘L conjFock N T := by ext v; simp [conjFock]
private theorem conjFock_id (N : ℕ) :
    conjFock N (ContinuousLinearMap.id ℂ (TwoModeFock N)) =
      ContinuousLinearMap.id ℂ (SpinSpace N) := by ext v; simp [conjFock]

private theorem conjFock_eq_toEuclideanCLM (N : ℕ)
    (T : TwoModeFock N →L[ℂ] TwoModeFock N) (M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (h : ∀ k l : Fin (N + 1), ⟪fockBasisVec N k, T (fockBasisVec N l)⟫_ℂ = M k l) :
    conjFock N T = Matrix.toEuclideanCLM (𝕜 := ℂ) M := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have hv : v = ∑ l : Fin (N + 1), v l • spinBasis N l := by
    simpa only [spinBasis_repr] using ((spinBasis N).sum_repr v).symm
  rw [hv, map_sum, map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_smul, map_smul]; congr 1; ext k
  change (fockSpinEquiv N (T ((fockSpinEquiv N).symm (spinBasis N l)))) k =
    Matrix.toEuclideanCLM (𝕜 := ℂ) M (spinBasis N l) k
  rw [fockSpinEquiv_symm_spinBasis, fockSpinEquiv_apply_apply, h k l,
    toEuclideanCLM_spinBasis_apply]

private theorem inner_hopOp₁₂_fockBasisVec (N : ℕ) (k l : Fin (N + 1)) :
    ⟪fockBasisVec N k, hopOp₁₂ N (fockBasisVec N l)⟫_ℂ = JplusMat N k l := by
  cases N with
  | zero =>
    obtain rfl : k = 0 := Fin.ext (by omega)
    obtain rfl : l = 0 := Fin.ext (by omega)
    simp [JplusMat_apply]
  | succ n =>
    rw [hopOp₁₂_succ, ContinuousLinearMap.comp_apply, SymmetricFock.inner_createSector_right,
      annihilSector_modeOne_fockBasisVec, annihilSector_modeTwo_fockBasisVec, JplusMat_apply]
    by_cases hk : k.val < n + 1 <;> by_cases hl : 0 < l.val
    · simp only [hk, hl, ↓reduceDIte, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
        inner_fockBasisVec]
      by_cases hfin : (⟨k.val, hk⟩ : Fin (n + 1)) = ⟨l.val - 1, by omega⟩ <;>
        by_cases hkl : k.val + 1 = l.val
      · simp only [hfin, hkl, ↓reduceIte, mul_one]
        rw [show n + 1 - k.val = (n + 1) + 1 - l.val by omega,
          ← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity)]
        congr 2; push_cast; ring
      · exfalso; apply hkl; have hfinv := congrArg Fin.val hfin; dsimp at hfinv; omega
      · exfalso; apply hfin; exact Fin.ext (by dsimp; omega)
      · simp [hfin, hkl]
    · simp only [hk, hl, ↓reduceDIte, inner_zero_right]; split_ifs <;> first | omega | rfl
    · simp only [hk, hl, ↓reduceDIte, inner_zero_left]; split_ifs <;> first | omega | rfl
    · simp only [hk, hl, ↓reduceDIte, inner_zero_left]; split_ifs <;> first | omega | rfl

private theorem inner_hopOp₂₁_fockBasisVec (N : ℕ) (k l : Fin (N + 1)) :
    ⟪fockBasisVec N k, hopOp₂₁ N (fockBasisVec N l)⟫_ℂ = JminusMat N k l := by
  have hadj : ⟪fockBasisVec N k, hopOp₂₁ N (fockBasisVec N l)⟫_ℂ =
      star (⟪fockBasisVec N l, hopOp₁₂ N (fockBasisVec N k)⟫_ℂ) := by
    rw [← hopOp₁₂_adjoint N, ContinuousLinearMap.adjoint_inner_right, ← starRingEnd_apply,
      inner_conj_symm]
  rw [hadj, inner_hopOp₁₂_fockBasisVec, ← JplusMat_conjTranspose, Matrix.conjTranspose_apply]

private theorem inner_modeNumOp₁_fockBasisVec (N : ℕ) (k l : Fin (N + 1)) :
    ⟪fockBasisVec N k, modeNumOp₁ N (fockBasisVec N l)⟫_ℂ =
      if k = l then ((N - k.val : ℕ) : ℂ) else 0 := by
  cases N with
  | zero =>
    obtain rfl : k = 0 := Fin.ext (by omega)
    obtain rfl : l = 0 := Fin.ext (by omega)
    simp
  | succ n =>
    rw [modeNumOp₁_succ, ContinuousLinearMap.comp_apply, SymmetricFock.inner_createSector_right,
      annihilSector_modeOne_fockBasisVec, annihilSector_modeOne_fockBasisVec]
    by_cases hk : k.val < n + 1 <;> by_cases hl : l.val < n + 1
    · simp only [hk, hl, ↓reduceDIte, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
        inner_fockBasisVec]
      by_cases hfin : (⟨k.val, hk⟩ : Fin (n + 1)) = ⟨l.val, hl⟩ <;> by_cases hkl : k = l
      · subst hkl; simp only [↓reduceIte, mul_one]
        rw [← Complex.ofReal_mul]; exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg _)
      · exfalso; apply hkl
        exact Fin.ext (by have hv := congrArg Fin.val hfin; dsimp at hv; exact hv)
      · subst hkl; exact absurd rfl hfin
      · simp [hfin, hkl]
    · simp only [hk, hl, ↓reduceDIte, inner_zero_right]
      split_ifs with h; · subst h; exact absurd hk hl
      · rfl
    · simp only [hk, hl, ↓reduceDIte, inner_zero_left]
      split_ifs with h; · subst h; exact absurd hl hk
      · rfl
    · simp only [hk, hl, ↓reduceDIte, inner_zero_left]
      split_ifs with h; · subst h; simp [show n + 1 - k.val = 0 by omega]
      · rfl

private theorem inner_modeNumOp₂_fockBasisVec (N : ℕ) (k l : Fin (N + 1)) :
    ⟪fockBasisVec N k, modeNumOp₂ N (fockBasisVec N l)⟫_ℂ =
      if k = l then (k.val : ℂ) else 0 := by
  cases N with
  | zero =>
    obtain rfl : k = 0 := Fin.ext (by omega)
    obtain rfl : l = 0 := Fin.ext (by omega)
    simp
  | succ n =>
    rw [modeNumOp₂_succ, ContinuousLinearMap.comp_apply, SymmetricFock.inner_createSector_right,
      annihilSector_modeTwo_fockBasisVec, annihilSector_modeTwo_fockBasisVec]
    by_cases hk : 0 < k.val <;> by_cases hl : 0 < l.val
    · simp only [hk, hl, ↓reduceDIte, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
        inner_fockBasisVec]
      by_cases hfin : (⟨k.val - 1, by omega⟩ : Fin (n + 1)) = ⟨l.val - 1, by omega⟩ <;>
        by_cases hkl : k = l
      · subst hkl; simp only [↓reduceIte, mul_one]
        rw [← Complex.ofReal_mul]; exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg _)
      · exfalso; apply hkl
        exact Fin.ext (by have hv := congrArg Fin.val hfin; dsimp at hv; omega)
      · subst hkl; exact absurd rfl hfin
      · simp [hfin, hkl]
    · simp only [hk, hl, ↓reduceDIte, inner_zero_right]
      split_ifs with h; · subst h; exact absurd hk hl
      · rfl
    · simp only [hk, hl, ↓reduceDIte, inner_zero_left]
      split_ifs with h; · subst h; exact absurd hl hk
      · rfl
    · simp only [hk, hl, ↓reduceDIte, inner_zero_left]
      split_ifs with h; · subst h; simp [show k.val = 0 by omega]
      · rfl

theorem fockSpinEquiv_conj_hopOp₁₂ (N : ℕ) :
    (fockSpinEquiv N).toLinearIsometry.toContinuousLinearMap ∘L hopOp₁₂ N ∘L
      (fockSpinEquiv N).symm.toLinearIsometry.toContinuousLinearMap = Jplus N := by
  rw [Jplus_def]
  exact conjFock_eq_toEuclideanCLM N (hopOp₁₂ N) (JplusMat N) (inner_hopOp₁₂_fockBasisVec N)

theorem fockSpinEquiv_conj_hopOp₂₁ (N : ℕ) :
    (fockSpinEquiv N).toLinearIsometry.toContinuousLinearMap ∘L hopOp₂₁ N ∘L
      (fockSpinEquiv N).symm.toLinearIsometry.toContinuousLinearMap = Jminus N := by
  rw [Jminus_def]
  exact conjFock_eq_toEuclideanCLM N (hopOp₂₁ N) (JminusMat N) (inner_hopOp₂₁_fockBasisVec N)

/-- Exact Jordan-Schwinger conjugation of $\frac{1}{2}(\hat{a}_1^\dagger \hat{a}_2 +
\hat{a}_1 \hat{a}_2^\dagger)$ to $\hat{J}_x$. -/
theorem fockSpinEquiv_conj_Jx (N : ℕ) :
    (fockSpinEquiv N).toLinearIsometry.toContinuousLinearMap ∘L
      ((1 / 2 : ℂ) • (hopOp₁₂ N + hopOp₂₁ N)) ∘L
      (fockSpinEquiv N).symm.toLinearIsometry.toContinuousLinearMap = Jx N := by
  change conjFock N ((1 / 2 : ℂ) • (hopOp₁₂ N + hopOp₂₁ N)) = Jx N
  rw [conjFock_smul, conjFock_add, Jx_eq,
    show conjFock N (hopOp₁₂ N) = Jplus N from fockSpinEquiv_conj_hopOp₁₂ N,
    show conjFock N (hopOp₂₁ N) = Jminus N from fockSpinEquiv_conj_hopOp₂₁ N]

/-- Exact Jordan-Schwinger conjugation of $\frac{1}{2\mathrm{i}}(\hat{a}_1^\dagger \hat{a}_2 -
\hat{a}_1 \hat{a}_2^\dagger)$ to $\hat{J}_y$. -/
theorem fockSpinEquiv_conj_Jy (N : ℕ) :
    (fockSpinEquiv N).toLinearIsometry.toContinuousLinearMap ∘L
      ((1 / (2 * Complex.I)) • (hopOp₁₂ N - hopOp₂₁ N)) ∘L
      (fockSpinEquiv N).symm.toLinearIsometry.toContinuousLinearMap = Jy N := by
  change conjFock N ((1 / (2 * Complex.I)) • (hopOp₁₂ N - hopOp₂₁ N)) = Jy N
  rw [conjFock_smul, conjFock_sub, Jy_eq,
    show conjFock N (hopOp₁₂ N) = Jplus N from fockSpinEquiv_conj_hopOp₁₂ N,
    show conjFock N (hopOp₂₁ N) = Jminus N from fockSpinEquiv_conj_hopOp₂₁ N]

/-- Exact Jordan-Schwinger conjugation of $\frac{1}{2}(\hat{n}_1 - \hat{n}_2)$ to $\hat{J}_z$. -/
theorem fockSpinEquiv_conj_Jz (N : ℕ) :
    (fockSpinEquiv N).toLinearIsometry.toContinuousLinearMap ∘L
      ((1 / 2 : ℂ) • (modeNumOp₁ N - modeNumOp₂ N)) ∘L
      (fockSpinEquiv N).symm.toLinearIsometry.toContinuousLinearMap = Jz N := by
  rw [Jz_def]
  refine conjFock_eq_toEuclideanCLM N _ (JzMat N) fun k l ↦ ?_
  simp only [smul_apply, sub_apply, inner_smul_right, inner_sub_right,
    inner_modeNumOp₁_fockBasisVec, inner_modeNumOp₂_fockBasisVec, JzMat_apply]
  split_ifs
  · have hk : k.val ≤ N := Nat.le_of_lt_succ k.isLt
    rw [spinM_apply, Complex.ofReal_sub, Complex.ofReal_div]; push_cast [Nat.cast_sub hk]; ring
  · simp

/-! ### 4. Bose-Hubbard & Kerr Hamiltonians, Coupling Identification Repair and Counterexample -/

/-- Two-mode Bose-Hubbard dimer Hamiltonian $\hat{H}_{BH}$ on `TwoModeFock N` (`RESUMBIT.tex`,
line 64). -/
def boseHubbardFockHam (N : ℕ) (ε ν c : ℝ) : TwoModeFock N →L[ℂ] TwoModeFock N :=
  (ε : ℂ) • (modeNumOp₁ N - modeNumOp₂ N) +
    (ν : ℂ) • (hopOp₁₂ N + hopOp₂₁ N) +
    (c : ℂ) •
      (modeNumOp₁ N ∘L (modeNumOp₁ N - ContinuousLinearMap.id ℂ (TwoModeFock N)) +
        modeNumOp₂ N ∘L (modeNumOp₂ N - ContinuousLinearMap.id ℂ (TwoModeFock N)))

/-- Spin Bose-Hubbard dimer Hamiltonian $\hat{H}_{BH}$ on `SpinSpace N` (`RESUMBIT.tex`, line
93). -/
def boseHubbardHam (N : ℕ) (ε ν κ : ℝ) : SpinSpace N →L[ℂ] SpinSpace N :=
  (2 * (ε : ℂ)) • Jz N + (2 * (ν : ℂ)) • Jx N +
    ((2 * κ / spinVal N : ℝ) : ℂ) • (Jz N * Jz N)

/-- Pure-interaction Kerr Hamiltonian $\hat{H}_{\mathrm{Kerr}} = \frac{2\kappa}{j}\hat{J}_z^2$
on `SpinSpace N` (`RESUMBIT.tex`, line 260). -/
def kerrHam (N : ℕ) (κ : ℝ) : SpinSpace N →L[ℂ] SpinSpace N :=
  ((2 * κ / spinVal N : ℝ) : ℂ) • (Jz N * Jz N)

theorem boseHubbardFockHam_def (N : ℕ) (ε ν c : ℝ) :
    boseHubbardFockHam N ε ν c =
      (ε : ℂ) • (modeNumOp₁ N - modeNumOp₂ N) +
        (ν : ℂ) • (hopOp₁₂ N + hopOp₂₁ N) +
        (c : ℂ) •
          (modeNumOp₁ N ∘L (modeNumOp₁ N - ContinuousLinearMap.id ℂ (TwoModeFock N)) +
            modeNumOp₂ N ∘L (modeNumOp₂ N - ContinuousLinearMap.id ℂ (TwoModeFock N))) := by
  unfold boseHubbardFockHam; rfl

theorem boseHubbardHam_def (N : ℕ) (ε ν κ : ℝ) :
    boseHubbardHam N ε ν κ =
      (2 * (ε : ℂ)) • Jz N + (2 * (ν : ℂ)) • Jx N +
        ((2 * κ / spinVal N : ℝ) : ℂ) • (Jz N * Jz N) := by
  unfold boseHubbardHam; rfl

theorem kerrHam_def (N : ℕ) (κ : ℝ) :
    kerrHam N κ = ((2 * κ / spinVal N : ℝ) : ℂ) • (Jz N * Jz N) := by
  unfold kerrHam; rfl

@[simp] theorem boseHubbardHam_zero_zero (N : ℕ) (κ : ℝ) :
    boseHubbardHam N 0 0 κ = kerrHam N κ := by
  rw [boseHubbardHam_def, kerrHam_def]; simp

@[simp] theorem boseHubbardHam_adjoint (N : ℕ) (ε ν κ : ℝ) :
    (boseHubbardHam N ε ν κ).adjoint = boseHubbardHam N ε ν κ := by
  have hJz2 : (Jz N * Jz N).adjoint = Jz N * Jz N := by
    rw [← ContinuousLinearMap.star_eq_adjoint, star_mul, ContinuousLinearMap.star_eq_adjoint,
      Jz_adjoint]
  rw [boseHubbardHam_def, ← ContinuousLinearMap.star_eq_adjoint, star_add, star_add,
    star_smul, star_smul, star_smul]
  simp only [ContinuousLinearMap.star_eq_adjoint, Jz_adjoint, Jx_adjoint, hJz2,
    Complex.star_def, map_mul, map_ofNat, Complex.conj_ofReal]

@[simp] theorem kerrHam_adjoint (N : ℕ) (κ : ℝ) :
    (kerrHam N κ).adjoint = kerrHam N κ := by
  rw [← boseHubbardHam_zero_zero, boseHubbardHam_adjoint]

theorem exp_kerrHam_spinBasis (N : ℕ) (κ t : ℝ) (k : Fin (N + 1)) :
    NormedSpace.exp ((-(Complex.I * t)) • kerrHam N κ) (spinBasis N k) =
      Complex.exp (-Complex.I * (2 * κ * t * (spinM N k) ^ 2 / spinVal N)) • spinBasis N k := by
  let A : SpinSpace N →L[ℂ] SpinSpace N := (-(Complex.I * t)) • kerrHam N κ
  let c : ℂ := -Complex.I * (2 * κ * t * (spinM N k) ^ 2 / spinVal N)
  have hA1 : A (spinBasis N k) = c • spinBasis N k := by
    simp only [A, c, kerrHam_def, smul_apply, mul_apply_eq_comp, Jz_spinBasis, map_smul,
      smul_smul]
    congr 1; push_cast; ring
  have hpow : ∀ m : ℕ, (A ^ m) (spinBasis N k) = (c ^ m) • spinBasis N k := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, mul_apply_eq_comp, hA1, map_smul, ih, smul_smul, ← pow_succ']
  have hsumA : Summable fun m : ℕ ↦ (m.factorial : ℂ)⁻¹ • A ^ m := by
    simpa [NormedSpace.expSeries_apply_eq] using NormedSpace.expSeries_summable (𝕂 := ℂ) A
  have hsumC : Summable fun m : ℕ ↦ (m.factorial : ℂ)⁻¹ * c ^ m := by
    refine .of_norm ?_
    simpa [norm_mul, norm_inv, norm_pow, div_eq_mul_inv, mul_comm] using
      Real.summable_pow_div_factorial ‖c‖
  change NormedSpace.exp A (spinBasis N k) = Complex.exp c • spinBasis N k
  rw [NormedSpace.exp_eq_tsum ℂ]; dsimp only
  have heval : (∑' m : ℕ, (m.factorial : ℂ)⁻¹ • A ^ m) (spinBasis N k) =
      ∑' m : ℕ, ((m.factorial : ℂ)⁻¹ • A ^ m) (spinBasis N k) :=
    (ContinuousLinearMap.apply ℂ (SpinSpace N) (spinBasis N k)).map_tsum hsumA
  rw [heval]
  simp only [smul_apply, hpow, smul_smul]
  rw [Summable.tsum_smul_const hsumC, Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum ℂ]
  simp [smul_eq_mul]

/-- Sharp coupling repair of `RESUMBIT.tex` lines 64, 93, and line 96: conjugating
`boseHubbardFockHam N ε ν c` by
`fockSpinEquiv N` yields `boseHubbardHam N ε ν (spinVal N * c)` (so $\kappa = j c = N c / 2$,
not $N c$) plus the constant energy shift $\frac{c N (N - 2)}{2} \hat{I}$. -/
theorem boseHubbardFockHam_conj_eq (N : ℕ) (ε ν c : ℝ) :
    (fockSpinEquiv N).toLinearIsometry.toContinuousLinearMap ∘L boseHubbardFockHam N ε ν c ∘L
      (fockSpinEquiv N).symm.toLinearIsometry.toContinuousLinearMap =
      boseHubbardHam N ε ν (spinVal N * c) +
        (((c * (N : ℝ) * ((N : ℝ) - 2) / 2 : ℝ) : ℂ) •
          ContinuousLinearMap.id ℂ (SpinSpace N)) := by
  have hsum : conjFock N (modeNumOp₁ N) + conjFock N (modeNumOp₂ N) =
      (N : ℂ) • ContinuousLinearMap.id ℂ (SpinSpace N) := by
    rw [← conjFock_add, modeNumOp₁_add_modeNumOp₂, conjFock_smul, conjFock_id]
  have hdiff : conjFock N (modeNumOp₁ N - modeNumOp₂ N) = (2 : ℂ) • Jz N := by
    have h1 := fockSpinEquiv_conj_Jz N
    change conjFock N ((1 / 2 : ℂ) • (modeNumOp₁ N - modeNumOp₂ N)) = Jz N at h1
    rw [conjFock_smul] at h1
    calc conjFock N (modeNumOp₁ N - modeNumOp₂ N)
        = (2 : ℂ) • ((1 / 2 : ℂ) • conjFock N (modeNumOp₁ N - modeNumOp₂ N)) := by
          rw [smul_smul]; norm_num
      _ = (2 : ℂ) • Jz N := by rw [h1]
  have hn1 : conjFock N (modeNumOp₁ N) =
      ((N : ℂ) / 2) • ContinuousLinearMap.id ℂ (SpinSpace N) + Jz N := by
    have h := congrArg ((1 / 2 : ℂ) • ·) (congrArg₂ (· + ·) hsum hdiff)
    rw [conjFock_sub] at h
    ext v i; have hv := congrArg (fun x : SpinSpace N ↦ x i) (DFunLike.congr_fun h v)
    simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.id_apply, PiLp.add_apply,
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hv ⊢
    linear_combination hv
  have hn2 : conjFock N (modeNumOp₂ N) =
      ((N : ℂ) / 2) • ContinuousLinearMap.id ℂ (SpinSpace N) - Jz N := by
    have h := congrArg ((1 / 2 : ℂ) • ·) (congrArg₂ (· - ·) hsum hdiff)
    rw [conjFock_sub] at h
    ext v i; have hv := congrArg (fun x : SpinSpace N ↦ x i) (DFunLike.congr_fun h v)
    simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.id_apply, PiLp.add_apply,
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hv ⊢
    linear_combination hv
  have hhop : conjFock N (hopOp₁₂ N + hopOp₂₁ N) = (2 : ℂ) • Jx N := by
    have h1 := fockSpinEquiv_conj_Jx N
    change conjFock N ((1 / 2 : ℂ) • (hopOp₁₂ N + hopOp₂₁ N)) = Jx N at h1
    rw [conjFock_smul] at h1
    calc conjFock N (hopOp₁₂ N + hopOp₂₁ N)
        = (2 : ℂ) • ((1 / 2 : ℂ) • conjFock N (hopOp₁₂ N + hopOp₂₁ N)) := by
          rw [smul_smul]; norm_num
      _ = (2 : ℂ) • Jx N := by rw [h1]
  have hkap : ((2 * (spinVal N * c) / spinVal N : ℝ) : ℂ) • (Jz N * Jz N) =
      (2 * (c : ℂ)) • (Jz N * Jz N) := by
    cases N with
    | zero =>
      have hJz0 : Jz 0 = 0 := by
        ext v i
        obtain rfl : i = 0 := Fin.ext (by omega)
        have hv : v = v 0 • spinBasis 0 0 := by
          simpa [spinBasis_repr] using ((spinBasis 0).sum_repr v).symm
        conv_lhs => rw [hv]
        simp
      simp [hJz0]
    | succ n =>
      have hne : spinVal (n + 1) ≠ 0 := by rw [spinVal_apply]; positivity
      rw [show 2 * (spinVal (n + 1) * c) / spinVal (n + 1) = 2 * c by field_simp [hne]]
      push_cast; rfl
  change conjFock N (boseHubbardFockHam N ε ν c) = _
  rw [boseHubbardFockHam_def, conjFock_add, conjFock_add, conjFock_smul, conjFock_smul,
    conjFock_smul, hdiff, hhop, conjFock_add, conjFock_comp, conjFock_comp, conjFock_sub,
    conjFock_sub, conjFock_id, hn1, hn2, boseHubbardHam_def, hkap]
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, mul_apply_eq_comp, map_add, map_sub, map_smul, smul_add,
    smul_sub, smul_smul]
  push_cast; module

/-- Explicit counterexample showing that the identification $\kappa = N c$ connecting
`RESUMBIT.tex` line 64, line 93, and line 96 fails
for $N = 2, \varepsilon = 0, \nu = 0, c = 1, \kappa = 2$, even up to any overall scalar energy
shift $\lambda \hat{I}$. -/
theorem boseHubbardFockHam_kappa_eq_N_mul_c_counterexample :
    ¬ ∃ lam : ℂ,
      (fockSpinEquiv 2).toLinearIsometry.toContinuousLinearMap ∘L boseHubbardFockHam 2 0 0 1 ∘L
          (fockSpinEquiv 2).symm.toLinearIsometry.toContinuousLinearMap =
        boseHubbardHam 2 0 0 (2 * 1) + lam • ContinuousLinearMap.id ℂ (SpinSpace 2) := by
  rintro ⟨lam, h⟩
  rw [boseHubbardFockHam_conj_eq] at h
  have h0 := congrArg (fun T : SpinSpace 2 →L[ℂ] SpinSpace 2 ↦ T (spinBasis 2 0) 0) h
  have h1 := congrArg (fun T : SpinSpace 2 →L[ℂ] SpinSpace 2 ↦ T (spinBasis 2 1) 1) h
  have hJz0 : (Jz 2 * Jz 2) (spinBasis 2 0) 0 = 1 := by
    rw [mul_apply_eq_comp, Jz_spinBasis, map_smul, Jz_spinBasis, smul_smul]
    simp [spinM_apply, spinBasis_apply]
  have hJz1 : (Jz 2 * Jz 2) (spinBasis 2 1) 1 = 0 := by
    rw [mul_apply_eq_comp, Jz_spinBasis]
    simp [spinM_apply]
  simp only [boseHubbardHam_def, add_apply, smul_apply, ContinuousLinearMap.id_apply,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_zero, mul_zero, zero_smul,
    zero_add, spinVal_apply, Nat.cast_ofNat, add_zero] at h0 h1
  rw [hJz0] at h0
  rw [hJz1] at h1
  have hbas0 : (spinBasis 2 0) 0 = 1 := by
    simp [spinBasis_apply, EuclideanSpace.basisFun_apply]
  have hbas1 : (spinBasis 2 1) 1 = 1 := by
    simp [spinBasis_apply, EuclideanSpace.basisFun_apply]
  rw [hbas0] at h0
  rw [hbas1] at h1
  norm_num at h0 h1
  have hcontra : (2 : ℂ) = 4 := by linear_combination h0 - h1
  norm_num at hcontra

end Papers.arxiv_2606_30276

end

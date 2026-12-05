module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew A. Herman, Stephen Doro,
   "Statistics of a multi-factor function from its Fourier transform", arXiv:2605.02248,
   https://arxiv.org/abs/2605.02248. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_02248.FourierTransform
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
public import Mathlib.Data.Finset.SymmDiff

/-!
# The Boolean Cube $\mathbb{Z}_2^n$: Sylvester–Hadamard DFT and Bit/Set Representations

Formalizes Section 4.1 (and the $\mathbb{Z}_2^n$ self-inversion remark from Section 2.6.2) of
Matthew A. Herman and Stephen Doro, *Statistics of a multi-factor function from its Fourier
transform* (`arXiv:2605.02248`), under standard Lean axioms:

1. **Boolean hypercube and self-inversion**: `BooleanCube n`, cardinality $2^n$, $-k = k$,
   $i - j = i + j$, $k + k = 0$, `negOrder f = f`, and real-valuedness of `forwardDFT f`.
2. **Sylvester–Hadamard DFT bridge**: `sylvesterHadamardInt` and `sylvesterHadamard`, equality
   with `dftMatrix (fun _ : Fin n ↦ 2)`, Kronecker product $H_{n+1} = H_1 \otimes H_n$,
   `Matrix.IsHadamard` proofs, and explicit `forwardDFT`/`inverseDFT` formulas.
3. **Representations, degree, and ordering**: `lociEquiv` mapping $\oplus$ to `∆`,
   `interactionDeg` and parity conservation under annihilation, `lsbBinaryEquiv` bridged to
   `mixedRadixEquiv` via `Fin.rev`, `booleanCubeLinearOrder` (scoped), and $n = 3, 4$ examples.

## Main declarations

* `Papers.arxiv_2605_02248.BooleanCube`: the binary $n$-cube group $\mathbb{Z}_2^n$.
* `Papers.arxiv_2605_02248.sylvesterHadamard`, `Papers.arxiv_2605_02248.sylvesterHadamardInt`:
  the $2^n \times 2^n$ real and integer Sylvester–Hadamard matrices in natural order.
* `Papers.arxiv_2605_02248.lociEquiv`, `Papers.arxiv_2605_02248.interactionDeg`:
  active-factor set representation and interaction degree.
* `Papers.arxiv_2605_02248.lsbBinaryEquiv`, `Papers.arxiv_2605_02248.booleanCubeLinearOrder`:
  little-endian binary encoding and canonical decimal ordering on `BooleanCube n`.

## Source correspondence (`Statistics_multi-factor_fnc_from_Fourier_transform_arXiv.tex`)

* `\label{Sec:SubtractionTables}` (L389), `\label{Sec:SpecialCase_Z2n}` (L574–580): `BooleanCube`,
  `card_booleanCube`, `neg_eq_self`, `sub_eq_add`, `two_nsmul_eq_zero`, `negOrder_eq_self`,
  `forwardDFT_negOrder_eq`, `star_forwardDFT_eq_self_of_star_eq`.
* Section 4.1 (L582–584): `sylvesterHadamardInt`, `sylvesterHadamard`,
  `dftMatrix_booleanCube_eq_sylvesterHadamard`, `sylvesterHadamard_succ_eq_kronecker`,
  `isHadamard_sylvesterHadamard`, `forwardDFT_booleanCube_apply`, `inverseDFT_booleanCube_apply`.
* Section 4.1 (L585–595): `lociEquiv`, `lociEquiv_add`, `lociEquiv_sum`, `interactionDeg`,
  `fin_sum_eq_zero_iff_even_card_loci`, `lsbBinaryEquiv`, `booleanCubeLinearOrder`,
  `example_n3_six`, `example_n4_annihilation`.

## Formalization Notes

None in this section (Section 4.1 reverses bit endianness relative to Section 2.2;
`lsbBinaryEquiv` and `mixedRadixEquiv` record both conventions and relate them via `Fin.rev`).
-/

public section

open scoped BigOperators Kronecker Matrix symmDiff

namespace Papers.arxiv_2605_02248

/-! ### Section 4.1: Boolean Hypercube Domain and Self-Inversion -/

/-- The $n$-dimensional Boolean cube $\mathbb{Z}_2^n$, realized as a uniform radix-$2$
`MultiFactorGroup`. -/
abbrev BooleanCube (n : ℕ) : Type := MultiFactorGroup (fun _ : Fin n ↦ 2)

/-- Cardinality $|\mathbb{Z}_2^n| = 2^n$ of the $n$-dimensional Boolean cube. -/
theorem card_booleanCube (n : ℕ) : Fintype.card (BooleanCube n) = 2 ^ n := by
  rw [card_multiFactorGroup, Finset.prod_const, Finset.card_fin]

section SelfInversion

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> first | exact Or.inl rfl | exact Or.inr rfl

private lemma zmod2_val_eq_ite (x : ZMod 2) : ZMod.val x = if x = 1 then 1 else 0 := by
  fin_cases x <;> decide

private lemma zmod2_sum {M : Type*} [AddCommMonoid M] (f : ZMod 2 → M) :
    ∑ k : ZMod 2, f k = f 0 + f 1 := by
  have hu : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  change Finset.univ.sum f = f 0 + f 1; rw [hu, Finset.sum_pair (by decide)]

/-- Every element of $\mathbb{Z}_2^n$ is its own additive inverse: $\ominus k = k$. -/
theorem neg_eq_self {n : ℕ} (k : BooleanCube n) : -k = k := ZModModule.neg_eq_self k

/-- In $\mathbb{Z}_2^n$, subtraction coincides with addition: $i \ominus j = i \oplus j$. -/
theorem sub_eq_add {n : ℕ} (i j : BooleanCube n) : i - j = i + j := ZModModule.sub_eq_add i j

/-- Every element of $\mathbb{Z}_2^n$ has order dividing $2$: $k \oplus k = 0$. -/
theorem two_nsmul_eq_zero {n : ℕ} (k : BooleanCube n) : k + k = 0 := ZModModule.add_self k

/-- Symmetry of the $\mathbb{Z}_2^n$ subtraction table: $i \ominus j = j \ominus i$. -/
theorem booleanCube_sub_comm {n : ℕ} (i j : BooleanCube n) : i - j = j - i := by
  rw [sub_eq_add, sub_eq_add, add_comm]

/-- Index-negation acts as the identity on every vector on $\mathbb{Z}_2^n$:
$\boldsymbol{f}_\ominus = \boldsymbol{f}$. -/
@[simp]
theorem negOrder_eq_self {n : ℕ} (f : BooleanCube n → ℂ) : negOrder f = f := by
  ext j; rw [negOrder_apply, neg_eq_self]

/-- On $\mathbb{Z}_2^n$, the Fourier transform is self-reversed:
$\hat{\boldsymbol{f}}_\ominus = \hat{\boldsymbol{f}}$. -/
theorem forwardDFT_negOrder_eq {n : ℕ} (f : BooleanCube n → ℂ) :
    negOrder (forwardDFT f) = forwardDFT f := negOrder_eq_self (forwardDFT f)

/-- Every circulant shift on $\mathbb{Z}_2^n$ is an involution. -/
theorem circulantShift_involutive {n : ℕ} (j : BooleanCube n) (f : BooleanCube n → ℂ) :
    circulantShift j (circulantShift j f) = f := by
  ext i
  rw [circulantShift_apply, circulantShift_apply, sub_eq_add, sub_eq_add, add_assoc,
    two_nsmul_eq_zero, add_zero]

/-- On $\mathbb{Z}_2^n$, the DFT of any real-valued function ($\overline{\boldsymbol{f}} =
\boldsymbol{f}$) is real-valued: $\overline{\hat{\boldsymbol{f}}} = \hat{\boldsymbol{f}}$. -/
theorem star_forwardDFT_eq_self_of_star_eq {n : ℕ} {f : BooleanCube n → ℂ}
    (hf : star f = f) : star (forwardDFT f) = forwardDFT f := by
  rw [← negOrder_forwardDFT_of_star_eq hf, forwardDFT_negOrder_eq]

/-- Pointwise imaginary part of `forwardDFT f` vanishes on $\mathbb{Z}_2^n$ whenever
$\overline{\boldsymbol{f}} = \boldsymbol{f}$. -/
theorem forwardDFT_im_eq_zero_of_star_eq {n : ℕ} {f : BooleanCube n → ℂ}
    (hf : star f = f) (j : BooleanCube n) : (forwardDFT f j).im = 0 := by
  have h := congr_fun (star_forwardDFT_eq_self_of_star_eq hf) j
  rwa [Pi.star_apply, RCLike.star_def, Complex.conj_eq_iff_im] at h

end SelfInversion

/-! ### Sylvester–Hadamard Matrix and `Matrix.IsHadamard` Bridge -/

section SylvesterHadamard

/-- Single-bit $2 \times 2$ Sylvester–Hadamard matrix
$H_1 = \begin{pmatrix} 1 & 1 \\ 1 & -1 \end{pmatrix}$ over $\mathbb{Z}$. -/
def hadamard2Int : Matrix (ZMod 2) (ZMod 2) ℤ :=
  Matrix.of fun a b ↦ if a = 1 ∧ b = 1 then -1 else 1

@[simp, grind =] theorem hadamard2Int_apply (a b : ZMod 2) :
    hadamard2Int a b = if a = 1 ∧ b = 1 then -1 else 1 := by rfl

/-- Single-bit $2 \times 2$ Sylvester–Hadamard matrix
$H_1 = \begin{pmatrix} 1 & 1 \\ 1 & -1 \end{pmatrix}$ over $\mathbb{R}$. -/
def hadamard2 : Matrix (ZMod 2) (ZMod 2) ℝ :=
  Matrix.of fun a b ↦ if a = 1 ∧ b = 1 then -1 else 1

@[simp, grind =] theorem hadamard2_apply (a b : ZMod 2) :
    hadamard2 a b = if a = 1 ∧ b = 1 then -1 else 1 := by rfl

/-- Integer $2^n \times 2^n$ Sylvester–Hadamard matrix on `BooleanCube n`. -/
def sylvesterHadamardInt (n : ℕ) : Matrix (BooleanCube n) (BooleanCube n) ℤ :=
  Matrix.of fun i j ↦ ∏ ℓ : Fin n, if i ℓ = 1 ∧ j ℓ = 1 then (-1 : ℤ) else 1

@[simp, grind =] theorem sylvesterHadamardInt_apply {n : ℕ} (i j : BooleanCube n) :
    sylvesterHadamardInt n i j =
      ∏ ℓ : Fin n, if i ℓ = 1 ∧ j ℓ = 1 then (-1 : ℤ) else 1 := by rfl

/-- Real $2^n \times 2^n$ Sylvester–Hadamard matrix on `BooleanCube n`. -/
def sylvesterHadamard (n : ℕ) : Matrix (BooleanCube n) (BooleanCube n) ℝ :=
  Matrix.of fun i j ↦ ∏ ℓ : Fin n, if i ℓ = 1 ∧ j ℓ = 1 then (-1 : ℝ) else 1

@[simp, grind =] theorem sylvesterHadamard_apply {n : ℕ} (i j : BooleanCube n) :
    sylvesterHadamard n i j =
      ∏ ℓ : Fin n, if i ℓ = 1 ∧ j ℓ = 1 then (-1 : ℝ) else 1 := by rfl

theorem sylvesterHadamard_eq_intCast {n : ℕ} (i j : BooleanCube n) :
    sylvesterHadamard n i j = (sylvesterHadamardInt n i j : ℝ) := by
  simp only [sylvesterHadamard_apply, sylvesterHadamardInt_apply, Int.cast_prod]
  refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
  split_ifs <;> norm_num

private lemma zmod2_stdAddChar_neg_mul (a b : ZMod 2) :
    ZMod.stdAddChar (-(a * b)) = if a = 1 ∧ b = 1 then (-1 : ℂ) else 1 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl
  · simp
  · rcases zmod2_eq_zero_or_one b with rfl | rfl
    · simp
    · simp only [mul_one, ZMod.neg_eq_self_mod_two, and_self, ↓reduceIte]
      rw [← Int.cast_one (R := ZMod 2), ZMod.stdAddChar_coe]
      have harg : (2 : ℂ) * Real.pi * Complex.I * ((1 : ℤ) : ℂ) / ((2 : ℕ) : ℂ) =
          Real.pi * Complex.I := by push_cast; ring
      rw [harg, Complex.exp_pi_mul_I]

/-- On $\mathbb{Z}_2$, `zmodDFTMatrix 2` equals `hadamard2` coerced to $\mathbb{C}$. -/
theorem zmodDFTMatrix_two_eq_hadamard2 (a b : ZMod 2) :
    zmodDFTMatrix 2 a b = (hadamard2 a b : ℂ) := by
  rw [zmodDFTMatrix_apply, zmod2_stdAddChar_neg_mul, hadamard2_apply]; split_ifs <;> norm_num

/-- On $\mathbb{Z}_2^n$, `dftMatrix (fun _ : Fin n ↦ 2)` is the Sylvester–Hadamard matrix
`sylvesterHadamard n` coerced to $\mathbb{C}$. -/
theorem dftMatrix_booleanCube_eq_sylvesterHadamard {n : ℕ} (i j : BooleanCube n) :
    dftMatrix (fun _ : Fin n ↦ 2) i j = (sylvesterHadamard n i j : ℂ) := by
  rw [dftMatrix_apply, sylvesterHadamard_apply, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
  rw [zmod2_stdAddChar_neg_mul]; split_ifs <;> norm_num

theorem sylvesterHadamardInt_transpose (n : ℕ) :
    (sylvesterHadamardInt n)ᵀ = sylvesterHadamardInt n := by ext i j; simp [and_comm]

theorem sylvesterHadamard_transpose (n : ℕ) :
    (sylvesterHadamard n)ᵀ = sylvesterHadamard n := by ext i j; simp [and_comm]

theorem sylvesterHadamard_zero_left {n : ℕ} (j : BooleanCube n) :
    sylvesterHadamard n 0 j = 1 := by simp

theorem sylvesterHadamard_zero_right {n : ℕ} (i : BooleanCube n) :
    sylvesterHadamard n i 0 = 1 := by simp

/-- Base case $H_1$: reindexing `sylvesterHadamard 1` by `Equiv.funUnique (Fin 1) (ZMod 2)` gives
`hadamard2`. -/
theorem sylvesterHadamard_one_eq_reindex_hadamard2 :
    sylvesterHadamard 1 =
      Matrix.reindex (Equiv.funUnique (Fin 1) (ZMod 2)).symm
        (Equiv.funUnique (Fin 1) (ZMod 2)).symm hadamard2 := by
  ext i j; simp [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.funUnique]

/-- Inductive Kronecker construction of `sylvesterHadamardInt`:
$H_{n+1} = H_1 \otimes H_n$ under `Fin.consEquiv`. -/
theorem sylvesterHadamardInt_succ_eq_kronecker (n : ℕ) :
    sylvesterHadamardInt (n + 1) =
      Matrix.reindex (Fin.consEquiv fun _ ↦ ZMod 2) (Fin.consEquiv fun _ ↦ ZMod 2)
        (hadamard2Int ⊗ₖ sylvesterHadamardInt n) := by
  ext i j
  simp only [sylvesterHadamardInt_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Fin.consEquiv_symm_apply]
  rw [Fin.prod_univ_succ]; rfl

/-- Inductive Kronecker construction of `sylvesterHadamard`:
$H_{n+1} = H_1 \otimes H_n$ under `Fin.consEquiv`. -/
theorem sylvesterHadamard_succ_eq_kronecker (n : ℕ) :
    sylvesterHadamard (n + 1) =
      Matrix.reindex (Fin.consEquiv fun _ ↦ ZMod 2) (Fin.consEquiv fun _ ↦ ZMod 2)
        (hadamard2 ⊗ₖ sylvesterHadamard n) := by
  ext i j
  simp only [sylvesterHadamard_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Fin.consEquiv_symm_apply]
  rw [Fin.prod_univ_succ]; rfl

/-- `hadamard2Int` is a `Matrix.IsHadamard` matrix over $\mathbb{Z}$. -/
theorem isHadamard_hadamard2Int : hadamard2Int.IsHadamard := by
  refine ⟨fun i j ↦ ?_, ?_, ?_⟩
  · rcases zmod2_eq_zero_or_one i with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one j with rfl | rfl <;> simp [Unitary.mem_iff]
  all_goals
    ext i j
    rcases zmod2_eq_zero_or_one i with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one j with rfl | rfl <;> decide

/-- `hadamard2` is a `Matrix.IsHadamard` matrix over $\mathbb{R}$. -/
theorem isHadamard_hadamard2 : hadamard2.IsHadamard := by
  refine ⟨fun i j ↦ ?_, ?_, ?_⟩
  · rcases zmod2_eq_zero_or_one i with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one j with rfl | rfl <;> simp [Unitary.mem_iff]
  all_goals
    ext i j
    rcases zmod2_eq_zero_or_one i with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one j with rfl | rfl <;> simp [Matrix.mul_apply, zmod2_sum]
    norm_num

/-- Every integer Sylvester–Hadamard matrix `sylvesterHadamardInt n` satisfies
`Matrix.IsHadamard`. -/
theorem isHadamard_sylvesterHadamardInt (n : ℕ) : (sylvesterHadamardInt n).IsHadamard := by
  induction n with
  | zero =>
    refine ⟨fun i j ↦ by simp, ?_, ?_⟩ <;>
      · ext i j; simp [Matrix.mul_apply, Subsingleton.elim i j]
  | succ n ih =>
    rw [sylvesterHadamardInt_succ_eq_kronecker]
    exact (isHadamard_hadamard2Int.kronecker ih).reindex _ _

/-- Every real Sylvester–Hadamard matrix `sylvesterHadamard n` satisfies `Matrix.IsHadamard`. -/
theorem isHadamard_sylvesterHadamard (n : ℕ) : (sylvesterHadamard n).IsHadamard := by
  induction n with
  | zero =>
    refine ⟨fun i j ↦ by simp, ?_, ?_⟩ <;>
      · ext i j; simp [Matrix.mul_apply, Subsingleton.elim i j]
  | succ n ih =>
    rw [sylvesterHadamard_succ_eq_kronecker]
    exact (isHadamard_hadamard2.kronecker ih).reindex _ _

/-- The DFT matrix `dftMatrix (fun _ : Fin n ↦ 2)` on $\mathbb{Z}_2^n$ satisfies
`Matrix.IsHadamard` over $\mathbb{C}$. -/
theorem isHadamard_dftMatrix_booleanCube (n : ℕ) :
    (dftMatrix (fun _ : Fin n ↦ 2)).IsHadamard where
  apply_mem i j := by
    rw [dftMatrix_booleanCube_eq_sylvesterHadamard]
    have hu := (isHadamard_sylvesterHadamard n).apply_mem i j
    rw [Unitary.mem_iff, star_trivial] at hu
    rcases mul_self_eq_one_iff.mp hu.1 with h | h <;> · rw [h]; simp [Unitary.mem_iff]
  mul_conjTranspose := dftMatrix_mul_conjTranspose_self
  conjTranspose_mul := dftMatrix_conjTranspose_mul_self

/-- Symmetry and Hadamard orthogonality give $H_n^2 = 2^n I$ for `sylvesterHadamard n`. -/
theorem sylvesterHadamard_mul_self (n : ℕ) :
    sylvesterHadamard n * sylvesterHadamard n =
      (2 ^ n : ℝ) • (1 : Matrix (BooleanCube n) (BooleanCube n) ℝ) := by
  have hconj : (sylvesterHadamard n)ᴴ = sylvesterHadamard n := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, sylvesterHadamard_transpose]
  have hmul := (isHadamard_sylvesterHadamard n).mul_conjTranspose
  rwa [hconj, card_booleanCube, Nat.cast_pow, Nat.cast_ofNat] at hmul

/-- Exponential entry formula $H_n(i, j) = (-1)^{\sum_{\ell=0}^{n-1} i_\ell j_\ell}$. -/
theorem sylvesterHadamard_eq_neg_one_pow_sum {n : ℕ} (i j : BooleanCube n) :
    sylvesterHadamard n i j = (-1 : ℝ) ^ (∑ ℓ : Fin n, ZMod.val (i ℓ) * ZMod.val (j ℓ)) := by
  rw [sylvesterHadamard_apply, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
  rcases zmod2_eq_zero_or_one (i ℓ) with hi | hi <;>
    rcases zmod2_eq_zero_or_one (j ℓ) with hj | hj <;> simp [hi, hj, ZMod.val_one]

/-- Explicit Sylvester–Hadamard evaluation of `forwardDFT` on `BooleanCube n`:
$\hat{f}_j = 2^{-n} \sum_{i \in \mathbb{Z}_2^n} H_n(j, i) f_i$. -/
theorem forwardDFT_booleanCube_apply {n : ℕ} (f : BooleanCube n → ℂ) (j : BooleanCube n) :
    forwardDFT f j =
      (2 ^ n : ℂ)⁻¹ * ∑ i : BooleanCube n, (sylvesterHadamard n j i : ℂ) * f i := by
  rw [forwardDFT_apply, card_booleanCube, Nat.cast_pow, Nat.cast_ofNat]
  simp_rw [dftMatrix_booleanCube_eq_sylvesterHadamard]

/-- Explicit Sylvester–Hadamard evaluation of `inverseDFT` on `BooleanCube n`:
$f_i = \sum_{j \in \mathbb{Z}_2^n} H_n(j, i) \hat{f}_j$. -/
theorem inverseDFT_booleanCube_apply {n : ℕ} (fHat : BooleanCube n → ℂ) (i : BooleanCube n) :
    inverseDFT fHat i = ∑ j : BooleanCube n, (sylvesterHadamard n j i : ℂ) * fHat j := by
  rw [inverseDFT_apply]
  simp_rw [dftMatrix_booleanCube_eq_sylvesterHadamard, RCLike.star_def, Complex.conj_ofReal]

/-- For a real-valued function $\boldsymbol{r} : \mathbb{Z}_2^n \to \mathbb{R}$, `forwardDFT` is
the real Sylvester–Hadamard transform coerced to $\mathbb{C}$. -/
theorem forwardDFT_booleanCube_ofReal {n : ℕ} (r : BooleanCube n → ℝ) (j : BooleanCube n) :
    forwardDFT (fun i ↦ (r i : ℂ)) j =
      (((2 ^ n : ℝ)⁻¹ * ∑ i : BooleanCube n, sylvesterHadamard n j i * r i : ℝ) : ℂ) := by
  rw [forwardDFT_booleanCube_apply]; push_cast; rfl

end SylvesterHadamard

/-! ### Decimal, Binary, and Set Representations, Degree, and Linear Order -/

section RepresentationsAndDegree

/-- Canonical bijection `BooleanCube n ≃ Finset (Fin n)` sending a binary vector
$j = [j_0, \dots, j_{n-1}]$ to its set of active factor loci $\{\ell : j_\ell = 1\}$. -/
def lociEquiv (n : ℕ) : BooleanCube n ≃ Finset (Fin n) where
  toFun j := Finset.univ.filter fun ℓ ↦ j ℓ = 1
  invFun S ℓ := if ℓ ∈ S then 1 else 0
  left_inv j := by ext ℓ; rcases zmod2_eq_zero_or_one (j ℓ) with h | h <;> simp [h]
  right_inv S := by ext ℓ; by_cases h : ℓ ∈ S <;> simp [h]

@[simp, grind =] theorem mem_lociEquiv {n : ℕ} (j : BooleanCube n) (ℓ : Fin n) :
    ℓ ∈ lociEquiv n j ↔ j ℓ = 1 := by simp [lociEquiv]

@[simp, grind =] theorem lociEquiv_symm_apply {n : ℕ} (S : Finset (Fin n)) (ℓ : Fin n) :
    (lociEquiv n).symm S ℓ = if ℓ ∈ S then 1 else 0 := by rfl

@[simp] theorem lociEquiv_zero (n : ℕ) : lociEquiv n 0 = ∅ := by ext ℓ; simp

theorem lociEquiv_single {n : ℕ} (ℓ : Fin n) :
    lociEquiv n (Pi.single ℓ (1 : ZMod 2)) = {ℓ} := by
  ext k; rw [mem_lociEquiv, Finset.mem_singleton]; by_cases hk : k = ℓ <;> simp [hk]

/-- Group addition (bitwise XOR) on `BooleanCube n` corresponds under `lociEquiv` to
symmetric difference: $\mathrm{loci}(i \oplus j) = \mathrm{loci}(i) \triangle \mathrm{loci}(j)$.
-/
theorem lociEquiv_add {n : ℕ} (i j : BooleanCube n) :
    lociEquiv n (i + j) = lociEquiv n i ∆ lociEquiv n j := by
  ext ℓ
  rw [mem_lociEquiv, Finset.mem_symmDiff, mem_lociEquiv, mem_lociEquiv,
    multiFactorGroup_add_apply]
  rcases zmod2_eq_zero_or_one (i ℓ) with hi | hi <;>
    rcases zmod2_eq_zero_or_one (j ℓ) with hj | hj <;> simp [hi, hj]

/-- Subtraction on `BooleanCube n` corresponds under `lociEquiv` to symmetric difference. -/
theorem lociEquiv_sub {n : ℕ} (i j : BooleanCube n) :
    lociEquiv n (i - j) = lociEquiv n i ∆ lociEquiv n j := by rw [sub_eq_add, lociEquiv_add]

/-- Finite sums on `BooleanCube n` correspond under `lociEquiv` to iterated symmetric difference
over the index set. -/
theorem lociEquiv_sum {n : ℕ} {ι : Type*} (s : Finset ι) (j : ι → BooleanCube n) :
    lociEquiv n (∑ q ∈ s, j q) =
      s.fold (β := Finset (Fin n)) (· ∆ ·) ∅ (fun q ↦ lociEquiv n (j q)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, lociEquiv_add, Finset.fold_insert ha, ih]

/-- Factor $\ell$ belongs to the sum $\bigoplus_{q \in s} j_q$ iff it participates in an odd
number of summands $j_q$. -/
theorem mem_lociEquiv_sum_iff {n : ℕ} {ι : Type*} (s : Finset ι) (j : ι → BooleanCube n)
    (ℓ : Fin n) :
    ℓ ∈ lociEquiv n (∑ q ∈ s, j q) ↔ Odd (s.filter fun q ↦ ℓ ∈ lociEquiv n (j q)).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, lociEquiv_add, Finset.mem_symmDiff, Finset.filter_insert]
    by_cases hpa : ℓ ∈ lociEquiv n (j a)
    · have hanot : a ∉ s.filter (fun q ↦ ℓ ∈ lociEquiv n (j q)) :=
        fun h ↦ ha (Finset.mem_filter.mp h).1
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpa h), Finset.card_insert_of_notMem hanot,
        Nat.odd_add_one]
      simp [hpa, ih]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpa)]; simp [hpa, ih]

/-- Index annihilation $\bigoplus_{q \in s} j_q = 0$ in $\mathbb{Z}_2^n$ holds iff every factor
$\ell$ appears an even number of times across the sets $\{\mathrm{loci}(j_q) : q \in s\}$. -/
theorem sum_eq_zero_iff_even_card_loci {n : ℕ} {ι : Type*} (s : Finset ι)
    (j : ι → BooleanCube n) :
    ∑ q ∈ s, j q = 0 ↔ ∀ ℓ : Fin n, Even (s.filter fun q ↦ ℓ ∈ lociEquiv n (j q)).card := by
  rw [← (lociEquiv n).injective.eq_iff, lociEquiv_zero, Finset.eq_empty_iff_forall_notMem]
  refine forall_congr' fun ℓ ↦ ?_
  rw [mem_lociEquiv_sum_iff, Nat.not_odd_iff_even]

/-- Indexed `Fin m` specialization: $\sum_{q=1}^m j_q = 0$ in $\mathbb{Z}_2^n$ iff each factor
$\ell$ belongs to an even number of the sets $\mathrm{loci}(j_q)$. -/
theorem fin_sum_eq_zero_iff_even_card_loci {n m : ℕ} (j : Fin m → BooleanCube n) :
    ∑ q : Fin m, j q = 0 ↔
      ∀ ℓ : Fin n, Even (Finset.univ.filter fun q : Fin m ↦ ℓ ∈ lociEquiv n (j q)).card :=
  sum_eq_zero_iff_even_card_loci Finset.univ j

/-- Indexed `Fin m` annihilation in symmetric-difference form: $\sum_{q=1}^m j_q = 0$ iff the
symmetric difference of the $m$ locus sets is empty. -/
theorem fin_sum_eq_zero_iff_fold_symmDiff {n m : ℕ} (j : Fin m → BooleanCube n) :
    ∑ q : Fin m, j q = 0 ↔
      Finset.univ.fold (β := Finset (Fin n)) (· ∆ ·) ∅
        (fun q : Fin m ↦ lociEquiv n (j q)) = ∅ := by
  rw [← (lociEquiv n).injective.eq_iff, lociEquiv_zero, lociEquiv_sum]

/-- Set-intersection formula for the Sylvester–Hadamard matrix:
$H_n(i, j) = (-1)^{|\mathrm{loci}(i) \cap \mathrm{loci}(j)|}$. -/
theorem sylvesterHadamard_eq_neg_one_pow_card_inter {n : ℕ} (i j : BooleanCube n) :
    sylvesterHadamard n i j = (-1 : ℝ) ^ (lociEquiv n i ∩ lociEquiv n j).card := by
  rw [sylvesterHadamard_eq_neg_one_pow_sum]
  congr 1
  have hfilter : lociEquiv n i ∩ lociEquiv n j =
      Finset.univ.filter (fun ℓ : Fin n ↦ i ℓ = 1 ∧ j ℓ = 1) := by ext ℓ; simp [Finset.mem_inter]
  rw [hfilter, Finset.card_filter]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rcases zmod2_eq_zero_or_one (i ℓ) with hi | hi <;>
    rcases zmod2_eq_zero_or_one (j ℓ) with hj | hj <;> simp [hi, hj, ZMod.val_one]

/-- Interaction degree $\deg(j) = |\mathrm{loci}(j)|$, the number of active factors in $j$. -/
def interactionDeg {n : ℕ} (j : BooleanCube n) : ℕ := (lociEquiv n j).card

theorem interactionDeg_def {n : ℕ} (j : BooleanCube n) :
    interactionDeg j = (lociEquiv n j).card := by rfl

/-- Bit-sum characterization $\deg(j) = \sum_{\ell=0}^{n-1} j_\ell$. -/
theorem interactionDeg_eq_sum_val {n : ℕ} (j : BooleanCube n) :
    interactionDeg j = ∑ ℓ : Fin n, ZMod.val (j ℓ) := by
  rw [interactionDeg_def]
  change (Finset.univ.filter fun ℓ ↦ j ℓ = 1).card = _
  rw [Finset.card_filter]
  exact Finset.sum_congr rfl fun ℓ _ ↦ (zmod2_val_eq_ite (j ℓ)).symm

theorem interactionDeg_le {n : ℕ} (j : BooleanCube n) : interactionDeg j ≤ n := by
  simpa [interactionDeg_def] using (lociEquiv n j).card_le_univ

@[simp] theorem interactionDeg_zero (n : ℕ) : interactionDeg (0 : BooleanCube n) = 0 := by
  simp [interactionDeg_def]

@[simp] theorem interactionDeg_eq_zero_iff {n : ℕ} (j : BooleanCube n) :
    interactionDeg j = 0 ↔ j = 0 := by
  rw [interactionDeg_def, Finset.card_eq_zero, ← lociEquiv_zero n, (lociEquiv n).injective.eq_iff]

@[simp] theorem interactionDeg_single {n : ℕ} (ℓ : Fin n) :
    interactionDeg (Pi.single ℓ (1 : ZMod 2)) = 1 := by
  rw [interactionDeg_def, lociEquiv_single, Finset.card_singleton]

/-- Diagonal entries of $H_n$ record the parity of interaction degree:
$H_n(j, j) = (-1)^{\deg(j)}$. -/
theorem sylvesterHadamard_diag {n : ℕ} (j : BooleanCube n) :
    sylvesterHadamard n j j = (-1 : ℝ) ^ interactionDeg j := by
  rw [sylvesterHadamard_eq_neg_one_pow_card_inter, Finset.inter_self, interactionDeg_def]

/-- Exact cardinality relation between symmetric difference and degree:
$\deg(i \oplus j) + 2 |\mathrm{loci}(i) \cap \mathrm{loci}(j)| = \deg(i) + \deg(j)$. -/
theorem interactionDeg_add_add_two_mul_inter {n : ℕ} (i j : BooleanCube n) :
    interactionDeg (i + j) + 2 * (lociEquiv n i ∩ lociEquiv n j).card =
      interactionDeg i + interactionDeg j := by
  rw [interactionDeg_def, interactionDeg_def, interactionDeg_def, lociEquiv_add]
  have hsd : (lociEquiv n i ∆ lociEquiv n j).card =
      (lociEquiv n i \ lociEquiv n j).card + (lociEquiv n j \ lociEquiv n i).card := by
    rw [Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
  have ha := Finset.card_sdiff_add_card_inter (lociEquiv n i) (lociEquiv n j)
  have hb := Finset.card_sdiff_add_card_inter (lociEquiv n j) (lociEquiv n i)
  rw [Finset.inter_comm] at hb
  omega

/-- Degree parity is additive modulo $2$. -/
theorem interactionDeg_add_mod_two {n : ℕ} (i j : BooleanCube n) :
    interactionDeg (i + j) % 2 = (interactionDeg i + interactionDeg j) % 2 := by
  have h := interactionDeg_add_add_two_mul_inter i j; omega

/-- Degree cast to $\mathbb{Z}_2$ is additive. -/
theorem interactionDeg_add_zmod2 {n : ℕ} (i j : BooleanCube n) :
    (interactionDeg (i + j) : ZMod 2) = (interactionDeg i : ZMod 2) + interactionDeg j := by
  rw [← Nat.cast_add, ZMod.natCast_eq_natCast_iff']; exact interactionDeg_add_mod_two i j

/-- Parity equivalence for the degree of a sum in $\mathbb{Z}_2^n$. -/
theorem even_interactionDeg_add_iff {n : ℕ} (i j : BooleanCube n) :
    Even (interactionDeg (i + j)) ↔ (Even (interactionDeg i) ↔ Even (interactionDeg j)) := by
  rw [Nat.even_iff, Nat.even_iff, Nat.even_iff, interactionDeg_add_mod_two]; omega

/-- Sum of interaction degrees modulo $2$ equals the degree of the $\mathbb{Z}_2^n$-sum
modulo $2$. -/
theorem interactionDeg_sum_zmod2 {n : ℕ} {ι : Type*} (s : Finset ι) (j : ι → BooleanCube n) :
    (interactionDeg (∑ q ∈ s, j q) : ZMod 2) = ∑ q ∈ s, (interactionDeg (j q) : ZMod 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, interactionDeg_add_zmod2, ih]

/-- Parity conservation under index annihilation: if $\sum_{q \in s} j_q = 0$ in
$\mathbb{Z}_2^n$, then $\sum_{q \in s} \deg(j_q)$ is even. -/
theorem even_sum_interactionDeg_of_sum_eq_zero {n : ℕ} {ι : Type*} (s : Finset ι)
    (j : ι → BooleanCube n) (h : ∑ q ∈ s, j q = 0) :
    Even (∑ q ∈ s, interactionDeg (j q)) := by
  have hz : ((∑ q ∈ s, interactionDeg (j q) : ℕ) : ZMod 2) = 0 := by
    rw [Nat.cast_sum, ← interactionDeg_sum_zmod2, h, interactionDeg_zero, Nat.cast_zero]
  exact even_iff_two_dvd.mpr ((ZMod.natCast_eq_zero_iff _ 2).mp hz)

/-- Indexed `Fin m` parity conservation: if $\sum_{q=1}^m j_q = 0$ in $\mathbb{Z}_2^n$, then
$\sum_{q=1}^m \deg(j_q)$ is even (an odd number of odd-degree interactions cannot annihilate). -/
theorem fin_even_sum_interactionDeg_of_sum_eq_zero {n m : ℕ} (j : Fin m → BooleanCube n)
    (h : ∑ q : Fin m, j q = 0) : Even (∑ q : Fin m, interactionDeg (j q)) :=
  even_sum_interactionDeg_of_sum_eq_zero Finset.univ j h

private def revBitsEquiv (n : ℕ) : BooleanCube n ≃ BooleanCube n where
  toFun j ℓ := j ℓ.rev
  invFun j ℓ := j ℓ.rev
  left_inv j := by ext ℓ; dsimp only; rw [Fin.rev_rev]
  right_inv j := by ext ℓ; dsimp only; rw [Fin.rev_rev]

/-- Little-endian binary equivalence `BooleanCube n ≃ Fin (2 ^ n)` sending
$j = [j_0, \dots, j_{n-1}]$ to $\sum_{\ell=0}^{n-1} j_\ell 2^\ell$, bridged to
`mixedRadixEquiv` via bit reversal `Fin.rev`. -/
def lsbBinaryEquiv (n : ℕ) : BooleanCube n ≃ Fin (2 ^ n) :=
  (revBitsEquiv n).trans ((mixedRadixEquiv (fun _ : Fin n ↦ 2)).trans (finCongr (by simp)))

/-- Explicit little-endian decimal value formula $\sum_{\ell=0}^{n-1} j_\ell 2^\ell$ for
`lsbBinaryEquiv`. -/
theorem lsbBinaryEquiv_val {n : ℕ} (j : BooleanCube n) :
    ((lsbBinaryEquiv n j : Fin (2 ^ n)) : ℕ) = ∑ ℓ : Fin n, ZMod.val (j ℓ) * 2 ^ (ℓ : ℕ) := by
  change ((mixedRadixEquiv (fun _ : Fin n ↦ 2) (fun ℓ ↦ j ℓ.rev) :
      Fin (∏ _ : Fin n, 2)) : ℕ) = _
  rw [mixedRadixEquiv_const_val]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun ℓ ↦ ?_
  simp only [Fin.revPerm_apply]; congr 2; rw [Fin.val_rev]; omega

/-- Direct bridge between `lsbBinaryEquiv` and `mixedRadixEquiv` via bit reversal `Fin.rev`. -/
theorem lsbBinaryEquiv_eq_mixedRadixEquiv_rev {n : ℕ} (j : BooleanCube n) :
    lsbBinaryEquiv n j =
      finCongr (by simp) (mixedRadixEquiv (fun _ : Fin n ↦ 2) (fun ℓ ↦ j ℓ.rev)) := by rfl

/-- Big-endian decimal value formula $\sum_{\ell=0}^{n-1} j_\ell 2^{n - 1 - \ell}$ for
`mixedRadixEquiv (fun _ : Fin n ↦ 2)` on `BooleanCube n`. -/
theorem mixedRadixEquiv_booleanCube_val {n : ℕ} (j : BooleanCube n) :
    ((mixedRadixEquiv (fun _ : Fin n ↦ 2) j : Fin (∏ _ : Fin n, 2)) : ℕ) =
      ∑ ℓ : Fin n, ZMod.val (j ℓ) * 2 ^ (n - 1 - (ℓ : ℕ)) := mixedRadixEquiv_const_val 2 j

@[simp] theorem lsbBinaryEquiv_zero (n : ℕ) : lsbBinaryEquiv n 0 = 0 := by
  ext; simp [lsbBinaryEquiv_val]

theorem lsbBinaryEquiv_single {n : ℕ} (ℓ : Fin n) :
    ((lsbBinaryEquiv n (Pi.single ℓ (1 : ZMod 2)) : Fin (2 ^ n)) : ℕ) = 2 ^ (ℓ : ℕ) := by
  rw [lsbBinaryEquiv_val, Finset.sum_eq_single ℓ]
  · simp [ZMod.val_one]
  · intro k _ hk; simp [Pi.single_eq_of_ne hk]
  · intro hmem; exact absurd (Finset.mem_univ ℓ) hmem

/-- Canonical linear order on `BooleanCube n` lifted from `mixedRadixEquiv (fun _ : Fin n ↦ 2)`
without registering an orphan global `LinearOrder` instance on `Fin n → ZMod 2`. -/
@[instance_reducible]
def booleanCubeLinearOrder (n : ℕ) : LinearOrder (BooleanCube n) :=
  LinearOrder.lift' (mixedRadixEquiv (fun _ : Fin n ↦ 2)) (mixedRadixEquiv _).injective

namespace BooleanCubeOrder

/-- Scoped instance activating `booleanCubeLinearOrder` inside `open scoped BooleanCubeOrder`. -/
scoped instance instBooleanCubeLinearOrder (n : ℕ) : LinearOrder (BooleanCube n) :=
  booleanCubeLinearOrder n

end BooleanCubeOrder

theorem booleanCubeLinearOrder_le_iff {n : ℕ} (i j : BooleanCube n) :
    (booleanCubeLinearOrder n).le i j ↔
      mixedRadixEquiv (fun _ : Fin n ↦ 2) i ≤ mixedRadixEquiv (fun _ : Fin n ↦ 2) j := Iff.rfl

theorem booleanCubeLinearOrder_lt_iff {n : ℕ} (i j : BooleanCube n) :
    (booleanCubeLinearOrder n).lt i j ↔
      mixedRadixEquiv (fun _ : Fin n ↦ 2) i < mixedRadixEquiv (fun _ : Fin n ↦ 2) j := Iff.rfl

theorem booleanCubeLinearOrder_zero_le {n : ℕ} (j : BooleanCube n) :
    (booleanCubeLinearOrder n).le 0 j := by
  rw [booleanCubeLinearOrder_le_iff, Fin.le_def, mixedRadixEquiv_const_val]; simp

end RepresentationsAndDegree

/-! ### Concrete Examples from Section 4.1 -/

section Examples

/-- Section 4.1 example for $n = 3$: index $6$ corresponds to bit-vector `[0, 1, 1]`,
0-indexed locus set `{1, 2}` (1-indexed `{2, 3}`), and interaction degree $2$. -/
theorem example_n3_six :
    (lsbBinaryEquiv 3).symm 6 = ![0, 1, 1] ∧
      lociEquiv 3 ((lsbBinaryEquiv 3).symm 6) = {1, 2} ∧
      interactionDeg ((lsbBinaryEquiv 3).symm 6) = 2 := by
  have hv : (lsbBinaryEquiv 3).symm 6 = ![0, 1, 1] := by
    rw [Equiv.symm_apply_eq]; exact Fin.ext (by rw [lsbBinaryEquiv_val]; decide)
  refine ⟨hv, ?_, ?_⟩
  · rw [hv]; ext ℓ; fin_cases ℓ <;> simp
  · rw [hv, interactionDeg_eq_sum_val, Fin.sum_univ_three]; decide

/-- Section 4.1 annihilation example for $n = 4$: indices $6$, $11$, $13$ correspond to
`[0, 1, 1, 0]`, `[1, 1, 0, 1]`, `[1, 0, 1, 1]` and 0-indexed locus sets `{1, 2}`, `{0, 1, 3}`,
`{0, 2, 3}` (1-indexed `{2, 3}`, `{1, 2, 4}`, `{1, 3, 4}`), sum to $0$, and have empty
symmetric difference. -/
theorem example_n4_annihilation :
    let j₁ := (lsbBinaryEquiv 4).symm 6
    let j₂ := (lsbBinaryEquiv 4).symm 11
    let j₃ := (lsbBinaryEquiv 4).symm 13
    j₁ = ![0, 1, 1, 0] ∧ j₂ = ![1, 1, 0, 1] ∧ j₃ = ![1, 0, 1, 1] ∧
      lociEquiv 4 j₁ = {1, 2} ∧ lociEquiv 4 j₂ = {0, 1, 3} ∧ lociEquiv 4 j₃ = {0, 2, 3} ∧
      j₁ + j₂ + j₃ = 0 ∧
      lociEquiv 4 j₁ ∆ lociEquiv 4 j₂ ∆ lociEquiv 4 j₃ = ∅ := by
  have hv1 : (lsbBinaryEquiv 4).symm 6 = ![0, 1, 1, 0] := by
    rw [Equiv.symm_apply_eq]; exact Fin.ext (by rw [lsbBinaryEquiv_val]; decide)
  have hv2 : (lsbBinaryEquiv 4).symm 11 = ![1, 1, 0, 1] := by
    rw [Equiv.symm_apply_eq]; exact Fin.ext (by rw [lsbBinaryEquiv_val]; decide)
  have hv3 : (lsbBinaryEquiv 4).symm 13 = ![1, 0, 1, 1] := by
    rw [Equiv.symm_apply_eq]; exact Fin.ext (by rw [lsbBinaryEquiv_val]; decide)
  have hsum : (![0, 1, 1, 0] : BooleanCube 4) + ![1, 1, 0, 1] + ![1, 0, 1, 1] = 0 := by
    ext ℓ; fin_cases ℓ <;> decide
  refine ⟨hv1, hv2, hv3, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hv1]; ext ℓ; fin_cases ℓ <;> simp
  · rw [hv2]; ext ℓ; fin_cases ℓ <;> simp
  · rw [hv3]; ext ℓ; fin_cases ℓ <;> simp
  · rw [hv1, hv2, hv3]; exact hsum
  · rw [hv1, hv2, hv3, ← lociEquiv_add, ← lociEquiv_add, hsum, lociEquiv_zero]

end Examples

end Papers.arxiv_2605_02248

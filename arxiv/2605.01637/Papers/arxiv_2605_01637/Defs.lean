module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gorgi Pavlov, "The Banach-Butterfly
   Invariant: Influence-Adaptive Walsh Geometry for Ternary Polynomial Threshold Functions",
   arXiv:2605.01637 (v1), https://arxiv.org/abs/2605.01637. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.BooleanFunction.SpectralCalculus
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Matrix.Mul

/-!
# Core Definitions: Walsh–Hadamard Butterfly Geometry, Ternary PTFs, and the BBT Invariant

Formalizes the foundational definitions and structural identities from Sections 2–4 of Gorgi Pavlov,
*The Banach-Butterfly Invariant: Influence-Adaptive Walsh Geometry for Ternary Polynomial Threshold
Functions* (`arXiv:2605.01637v1`), proved under standard Lean axioms on canonical
`BooleanFunction` hypercube carriers:

- Coordinate and total influence identities and $[0, 1]$ / $[0, n]$ range bounds on Boolean-valued
  functions $f : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to \mathbb{R}$.
- The $2 \times 2$ butterfly matrix $H_1 = \begin{psmallmatrix} 1 & 1 \\ 1 & -1 \end{psmallmatrix}$,
  the $2^n \times 2^n$ Walsh–Hadamard matrix $H_n = H_1^{\otimes n}$, orthogonality
  $H_n^2 = 2^n I$, Fourier transform relation $\widehat{f} = 2^{-n} H_n f$, sparse butterfly layer
  operators $B_\ell$ and $B_\ell^{-1} = \frac{1}{2} B_\ell$, and the exact $n$-layer butterfly
  factorization $B_{n-1} \cdots B_0 = H_n$.
- Ternary polynomial threshold functions (`IsTernaryWeight`, `IsTernaryPTF`, `HasTernaryPTF`),
  support (`maskSupport`), integer evaluation (`walshEval`), sign margin (`ptfMargin`), the integer
  margin equivalence $f_i (H_n w)_i > 0 \iff f_i (H_n w)_i \ge 1$, and the odd-support parity
  identity $(H_n w)_x \equiv |\mathrm{supp}(w)| \pmod 2$.
- Adaptive Banach exponents $p_\ell(f) = 1 + \mathrm{Inf}_\ell(f) \in [1, 2]$, the concave profile
  $\varphi(t) = t / (1 + t)$ and sum $\Phi(\mathbf{x}) = \sum_\ell x_\ell / (1 + x_\ell)$, and the
  Banach–Butterfly contraction invariant
  $\mu(f) = \prod_{\ell=1}^n 2^{-\mathrm{Inf}_\ell(f)/(1 + \mathrm{Inf}_\ell(f))}$ together with
  its logarithmic form
  $\log_2 \mu(f) = -\sum_{\ell=1}^n \mathrm{Inf}_\ell(f)/(1 + \mathrm{Inf}_\ell(f))$.

## Main declarations

- `Papers.arxiv_2605_01637.coordInf_eq_prob_and_fourier`,
  `Papers.arxiv_2605_01637.totalInf_eq_sum_and_fourier`,
  `Papers.arxiv_2605_01637.coordInf_mem_Icc`, `Papers.arxiv_2605_01637.totalInf_mem_Icc`.
- `Papers.arxiv_2605_01637.butterflyMatrix`, `Papers.arxiv_2605_01637.walshHadamardMatrix`,
  `Papers.arxiv_2605_01637.walshHadamardSquare`, `Papers.arxiv_2605_01637.butterflyLayer`,
  `Papers.arxiv_2605_01637.butterflyLayerInv`, `Papers.arxiv_2605_01637.butterflyCascade`,
  `Papers.arxiv_2605_01637.butterflyCascade_full_eq_walshHadamardSquare`.
- `Papers.arxiv_2605_01637.IsTernaryWeight`, `Papers.arxiv_2605_01637.walshEval`,
  `Papers.arxiv_2605_01637.realSign`, `Papers.arxiv_2605_01637.IsTernaryPTF`,
  `Papers.arxiv_2605_01637.HasTernaryPTF`, `Papers.arxiv_2605_01637.maskSupport`,
  `Papers.arxiv_2605_01637.ptfMargin`, `Papers.arxiv_2605_01637.isTernaryPTF_iff_one_le_margin`,
  `Papers.arxiv_2605_01637.walshEval_mod_two_eq_card_maskSupport_mod_two`.
- `Papers.arxiv_2605_01637.influenceVec`, `Papers.arxiv_2605_01637.bbtExp`,
  `Papers.arxiv_2605_01637.bbtScalarPhi`, `Papers.arxiv_2605_01637.bbtPhi`,
  `Papers.arxiv_2605_01637.bbtInvariant`, `Papers.arxiv_2605_01637.log2_bbtInvariant`.

## Source correspondence

- `bbt_paper.tex` (`arXiv:2605.01637v1`):
  - Section 2.1 (`\label{sec:prelim}`, Definition 2.1, L141–150): `coordInf_eq_prob_and_fourier`,
    `totalInf_eq_sum_and_fourier`, `coordInf_mem_Icc`, `totalInf_mem_Icc`.
  - Section 2.2 (L151–156) & Section 4 (`\label{def:cancellation}`, L348–349): `butterflyMatrix`,
    `walshHadamardMatrix`, `walshHadamardSquare`, `walshHadamardSquare_eq_prod_butterflyMatrix`,
    `walshHadamardSquare_mul_self`, `walshHadamard_fourierCoeff`, `butterflyLayer`,
    `butterflyLayerInv`, `butterflyCascade`, `butterflyCascade_full_eq_walshHadamardSquare`.
  - Section 2.3 (`\label{def:ptf}`, L159–169) & Section 6.1 (L536): `IsTernaryWeight`, `walshEval`,
    `realSign`, `IsTernaryPTF`, `HasTernaryPTF`, `maskSupport`, `ptfMargin`,
    `isTernaryPTF_iff_pos_margin`, `isTernaryPTF_iff_one_le_margin`,
    `walshEval_mod_two_eq_card_maskSupport_mod_two`.
  - Section 3.1 (Definition 3.1, L177–182) & Section 3.3 (`\label{def:margin}`, L248–255):
    `influenceVec`, `bbtExp`, `bbtExp_mem_Icc`, `bbtScalarPhi`, `bbtPhi`, `bbtInvariant`,
    `bbtInvariant_eq_rpow_neg_bbtPhi`, `log2_bbtInvariant`.

## Formalization Notes

None in this module.
-/

public section
noncomputable section

namespace Papers.arxiv_2605_01637

open scoped BigOperators
open BooleanFunction
open CommunicationComplexity (boolSign boolSign_false boolSign_true boolSign_not boolSign_mul_self
  boolSign_sq boolSign_eq_one_or_neg_one)

/-! ### Section 2.1: Coordinate Influence and Total Influence Identities -/

/-- For a Boolean-valued function $f : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to \mathbb{R}$ taking
values in $\{-1, +1\}$, coordinate influence equals both the bit-flip disagreement probability and
the sum of squared Walsh–Fourier coefficients containing coordinate $\ell$. -/
theorem coordInf_eq_prob_and_fourier {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsBoolValued f)
    (ℓ : Fin n) :
    coordInf ℓ f =
        ((Finset.univ.filter (fun x : Fin n → Bool ↦ f x ≠ f (flipCoord ℓ x))).card : ℝ) /
          (2 : ℝ) ^ n ∧
      coordInf ℓ f =
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ ℓ ∈ S), fourierCoeff f S ^ 2 := by
  refine ⟨?_, coordInf_eq_sum_fourierCoeff_sq ℓ f⟩
  simpa [Fintype.card_fin] using hf.coordInf_eq_prob_ne_flipCoord ℓ

/-- Total influence equals both the coordinate sum $\sum_\ell \mathrm{Inf}_\ell(f)$ and the
degree-weighted Walsh–Fourier energy $\sum_S |S|\,\widehat{f}(S)^2$. -/
theorem totalInf_eq_sum_and_fourier {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    totalInf f = (∑ ℓ : Fin n, coordInf ℓ f) ∧
      totalInf f = ∑ S : Finset (Fin n), (S.card : ℝ) * fourierCoeff f S ^ 2 :=
  ⟨totalInf_def f, totalInf_eq_sum_card_mul_fourierCoeff_sq f⟩

/-- Every coordinate influence of a Boolean-valued function lies in $[0, 1]$. -/
theorem coordInf_mem_Icc {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsBoolValued f) (ℓ : Fin n) :
    coordInf ℓ f ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨coordInf_nonneg ℓ f, hf.coordInf_le_one ℓ⟩

/-- Total influence of an $n$-variable Boolean-valued function lies in $[0, n]$. -/
theorem totalInf_mem_Icc {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsBoolValued f) :
    totalInf f ∈ Set.Icc (0 : ℝ) (n : ℝ) := by
  refine ⟨totalInf_nonneg f, ?_⟩
  rw [totalInf_def]
  calc
    ∑ ℓ : Fin n, coordInf ℓ f ≤ ∑ _ℓ : Fin n, (1 : ℝ) :=
      Finset.sum_le_sum fun ℓ _ ↦ hf.coordInf_le_one ℓ
    _ = (n : ℝ) := by simp

/-! ### Section 2.2: Walsh–Hadamard Matrix and Sparse Butterfly Factorization -/

/-- Encoding of `Bool` into `Fin 2` sending `false` ($+1$) to `0` and `true` ($-1$) to `1`. -/
def boolToFin2 (b : Bool) : Fin 2 := if b then 1 else 0

lemma boolToFin2_def : boolToFin2 = fun b ↦ if b then (1 : Fin 2) else 0 := by rfl

@[simp, grind =] lemma boolToFin2_false : boolToFin2 false = 0 := by rfl
@[simp, grind =] lemma boolToFin2_true : boolToFin2 true = 1 := by rfl

/-- The $2 \times 2$ Hadamard butterfly matrix
$H_1 = \begin{psmallmatrix} 1 & 1 \\ 1 & -1 \end{psmallmatrix}$. -/
def butterflyMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then -1 else 1

lemma butterflyMatrix_def :
    butterflyMatrix = Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 1 then (-1 : ℝ) else 1 := by rfl

@[simp, grind =] lemma butterflyMatrix_apply (i j : Fin 2) :
    butterflyMatrix i j = if i = 1 ∧ j = 1 then -1 else 1 := by rfl

lemma butterflyMatrix_zero_zero : butterflyMatrix 0 0 = 1 := by rfl
lemma butterflyMatrix_zero_one : butterflyMatrix 0 1 = 1 := by rfl
lemma butterflyMatrix_one_zero : butterflyMatrix 1 0 = 1 := by rfl
lemma butterflyMatrix_one_one : butterflyMatrix 1 1 = -1 := by rfl

/-- Symmetry $H_1^\top = H_1$ of the $2 \times 2$ butterfly matrix. -/
@[simp] theorem butterflyMatrix_transpose : butterflyMatrix.transpose = butterflyMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Involution scaling $H_1^2 = 2 I_2$ of the $2 \times 2$ butterfly matrix. -/
@[simp] theorem butterflyMatrix_mul_self :
    butterflyMatrix * butterflyMatrix = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

/-- Entrywise character evaluation of `butterflyMatrix` on Boolean indices. -/
lemma butterflyMatrix_boolToFin2 (a b : Bool) :
    butterflyMatrix (boolToFin2 a) (boolToFin2 b) = if b then boolSign a else 1 := by
  cases a <;> cases b <;> simp

/-- The $2^n \times 2^n$ Walsh–Hadamard matrix indexed by hypercube inputs
$x : \mathrm{Fin}\,n \to \mathrm{Bool}$ and subsets $S : \mathrm{Finset}\,(\mathrm{Fin}\,n)$,
with entries $(H_n)_{x, S} = \chi_S(x)$. -/
def walshHadamardMatrix (n : ℕ) : Matrix (Fin n → Bool) (Finset (Fin n)) ℝ :=
  Matrix.of fun x S ↦ walshChar S x

lemma walshHadamardMatrix_def (n : ℕ) :
    walshHadamardMatrix n = Matrix.of fun x S ↦ walshChar S x := by rfl

@[simp, grind =] lemma walshHadamardMatrix_apply (n : ℕ) (x : Fin n → Bool)
    (S : Finset (Fin n)) : walshHadamardMatrix n x S = walshChar S x := by rfl

/-- Square $2^n \times 2^n$ Walsh–Hadamard matrix on $(\mathrm{Fin}\,n \to \mathrm{Bool}) \times
(\mathrm{Fin}\,n \to \mathrm{Bool})$ identifying character subsets via `boolSupport`. -/
def walshHadamardSquare (n : ℕ) : Matrix (Fin n → Bool) (Fin n → Bool) ℝ :=
  Matrix.of fun x y ↦ walshChar (boolSupport y) x

lemma walshHadamardSquare_def (n : ℕ) :
    walshHadamardSquare n = Matrix.of fun x y ↦ walshChar (boolSupport y) x := by rfl

@[simp, grind =] lemma walshHadamardSquare_apply (n : ℕ) (x y : Fin n → Bool) :
    walshHadamardSquare n x y = walshChar (boolSupport y) x := by rfl

/-- Tensor-power decomposition $H_n = H_1^{\otimes n}$: each entry $(H_n)_{x, y}$ is the product of
the $2 \times 2$ butterfly entries $(H_1)_{x_\ell, y_\ell}$ across all $n$ coordinates. -/
theorem walshHadamardSquare_eq_prod_butterflyMatrix (n : ℕ) (x y : Fin n → Bool) :
    walshHadamardSquare n x y =
      ∏ ℓ : Fin n, butterflyMatrix (boolToFin2 (x ℓ)) (boolToFin2 (y ℓ)) := by
  simp_rw [walshHadamardSquare_apply, walshChar_def, butterflyMatrix_boolToFin2, boolSupport_def,
    Finset.prod_filter]

/-- Symmetry $H_n^\top = H_n$ of the square Walsh–Hadamard matrix. -/
@[simp] theorem walshHadamardSquare_transpose (n : ℕ) :
    (walshHadamardSquare n).transpose = walshHadamardSquare n := by
  ext x y
  simp only [Matrix.transpose_apply, walshHadamardSquare_eq_prod_butterflyMatrix]
  exact Finset.prod_congr rfl fun ℓ _ ↦ by cases x ℓ <;> cases y ℓ <;> rfl

/-- Orthogonality $H_n^2 = 2^n I_{2^n}$ of the Walsh–Hadamard matrix. -/
theorem walshHadamardSquare_mul_self (n : ℕ) :
    walshHadamardSquare n * walshHadamardSquare n =
      ((2 : ℝ) ^ n) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℝ) := by
  ext x y
  rw [Matrix.mul_apply]
  have hsymm : ∀ z : Fin n → Bool, walshHadamardSquare n x z = walshChar (boolSupport x) z :=
    fun z ↦ by
      have ht := Matrix.ext_iff.mpr (walshHadamardSquare_transpose n) z x
      simpa [Matrix.transpose_apply] using ht
  have hlhs : (∑ z : Fin n → Bool, walshHadamardSquare n x z * walshHadamardSquare n z y) =
      if boolSupport x = boolSupport y then (2 : ℝ) ^ n else 0 := by
    simp_rw [hsymm, walshHadamardSquare_apply]
    simpa [Fintype.card_fin] using sum_walshChar_mul_walshChar (boolSupport x) (boolSupport y)
  rw [hlhs, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · have hne : boolSupport x ≠ boolSupport y := fun h ↦ hxy (boolSupport_inj.mp h)
    simp [hxy, hne]

/-- Matrix–vector identity $\widehat{f} = \frac{1}{2^n} H_n^\top f$ expressing the Walsh–Fourier
transform via `walshHadamardMatrix`. -/
theorem walshHadamard_fourierCoeff (n : ℕ) (f : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) :
    ((1 / (2 : ℝ) ^ n) • (walshHadamardMatrix n).transpose.mulVec f) S = fourierCoeff f S := by
  rw [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, fourierCoeff_def, cubeInner_def,
    cubeExpect_def, Fintype.card_fin, one_div_mul_eq_div]
  congr 1
  rw [show (@Finset.univ (Fin n → Bool) _) =
      (@Finset.univ (Fin n → Bool) instFintypeBoolCube) by ext x; simp]
  exact Finset.sum_congr rfl fun x _ ↦ by simp [mul_comm]

/-- Sparse butterfly operator $B_\ell$ at layer $\ell \in \mathrm{Fin}\,n$, applying
$H_1 = \begin{psmallmatrix} 1 & 1 \\ 1 & -1 \end{psmallmatrix}$ to every pair of hypercube indices
differing in coordinate $\ell$. -/
def butterflyLayer (n : ℕ) (ℓ : Fin n) (v : (Fin n → Bool) → ℝ) (x : Fin n → Bool) : ℝ :=
  v (Function.update x ℓ false) + boolSign (x ℓ) * v (Function.update x ℓ true)

lemma butterflyLayer_def (n : ℕ) (ℓ : Fin n) (v : (Fin n → Bool) → ℝ) :
    butterflyLayer n ℓ v =
      fun x ↦ v (Function.update x ℓ false) + boolSign (x ℓ) * v (Function.update x ℓ true) := by
  rfl

@[simp, grind =] lemma butterflyLayer_apply (n : ℕ) (ℓ : Fin n) (v : (Fin n → Bool) → ℝ)
    (x : Fin n → Bool) :
    butterflyLayer n ℓ v x =
      v (Function.update x ℓ false) + boolSign (x ℓ) * v (Function.update x ℓ true) := by rfl

/-- Inverse butterfly layer operator $B_\ell^{-1} = \frac{1}{2} B_\ell$. -/
def butterflyLayerInv (n : ℕ) (ℓ : Fin n) (v : (Fin n → Bool) → ℝ) (x : Fin n → Bool) : ℝ :=
  (1 / 2 : ℝ) * butterflyLayer n ℓ v x

lemma butterflyLayerInv_def (n : ℕ) (ℓ : Fin n) (v : (Fin n → Bool) → ℝ) :
    butterflyLayerInv n ℓ v = fun x ↦ (1 / 2 : ℝ) * butterflyLayer n ℓ v x := by rfl

@[simp, grind =] lemma butterflyLayerInv_apply (n : ℕ) (ℓ : Fin n) (v : (Fin n → Bool) → ℝ)
    (x : Fin n → Bool) :
    butterflyLayerInv n ℓ v x = (1 / 2 : ℝ) * butterflyLayer n ℓ v x := by rfl

/-- Applying $B_\ell$ twice scales every vector by $2$: $B_\ell(B_\ell v) = 2 v$. -/
theorem butterflyLayer_butterflyLayer (n : ℕ) (ℓ : Fin n) (v : (Fin n → Bool) → ℝ)
    (x : Fin n → Bool) :
    butterflyLayer n ℓ (butterflyLayer n ℓ v) x = 2 * v x := by
  simp only [butterflyLayer_apply, Function.update_idem, Function.update_self, boolSign_false,
    boolSign_true]
  cases h : x ℓ
  · have h0 : Function.update x ℓ false = x := by rw [← h, Function.update_eq_self]
    rw [h0, boolSign_false]; ring
  · have h1 : Function.update x ℓ true = x := by rw [← h, Function.update_eq_self]
    rw [h1, boolSign_true]; ring

/-- Left-inverse identity $B_\ell^{-1}(B_\ell v) = v$. -/
@[simp] theorem butterflyLayerInv_butterflyLayer (n : ℕ) (ℓ : Fin n) (v : (Fin n → Bool) → ℝ) :
    butterflyLayerInv n ℓ (butterflyLayer n ℓ v) = v := by
  ext x
  rw [butterflyLayerInv_apply, butterflyLayer_butterflyLayer]
  ring

/-- Right-inverse identity $B_\ell(B_\ell^{-1} v) = v$. -/
@[simp] theorem butterflyLayer_butterflyLayerInv (n : ℕ) (ℓ : Fin n) (v : (Fin n → Bool) → ℝ) :
    butterflyLayer n ℓ (butterflyLayerInv n ℓ v) = v := by
  ext x
  have h := butterflyLayer_butterflyLayer n ℓ v x
  simp only [butterflyLayer_apply, butterflyLayerInv_apply] at h ⊢
  linarith

/-- Iterated butterfly cascade $v^{(k)} = B_{k-1} \cdots B_0 w$ for $0 \le k \le n$. -/
def butterflyCascade (n : ℕ) : ℕ → ((Fin n → Bool) → ℝ) → ((Fin n → Bool) → ℝ)
  | 0, w => w
  | k + 1, w =>
      if hk : k < n then butterflyLayer n ⟨k, hk⟩ (butterflyCascade n k w)
      else butterflyCascade n k w

lemma butterflyCascade_def (n k : ℕ) (w : (Fin n → Bool) → ℝ) :
    butterflyCascade n k w =
      Nat.recOn k w (fun m prev ↦ if hm : m < n then butterflyLayer n ⟨m, hm⟩ prev else prev) := by
  induction k with
  | zero => rfl
  | succ m ih => simp [butterflyCascade, ih]

@[simp, grind =] lemma butterflyCascade_zero (n : ℕ) (w : (Fin n → Bool) → ℝ) :
    butterflyCascade n 0 w = w := by rfl

lemma butterflyCascade_succ_of_lt {n k : ℕ} (hk : k < n) (w : (Fin n → Bool) → ℝ) :
    butterflyCascade n (k + 1) w = butterflyLayer n ⟨k, hk⟩ (butterflyCascade n k w) := by
  simp [butterflyCascade, hk]

private lemma butterflyCascade_eq_partial_sum {n : ℕ} :
    ∀ {k : ℕ}, k ≤ n → ∀ (w : (Fin n → Bool) → ℝ) (x : Fin n → Bool),
      butterflyCascade n k w x =
        ∑ y ∈ Finset.univ.filter (fun y : Fin n → Bool ↦ ∀ j : Fin n, k ≤ j.val → y j = x j),
          (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k),
            butterflyMatrix (boolToFin2 (x j)) (boolToFin2 (y j))) * w y
  | 0, _, w, x => by
    have hset : Finset.univ.filter (fun y : Fin n → Bool ↦ ∀ j : Fin n, 0 ≤ j.val → y j = x j) =
        {x} := by
      ext y; simp [funext_iff]
    have hji : Finset.univ.filter (fun j : Fin n ↦ j.val < 0) = ∅ := by ext j; simp
    rw [butterflyCascade_zero, hset, hji, Finset.sum_singleton, Finset.prod_empty, one_mul]
  | k + 1, hk1, w, x => by
    have hk : k < n := Nat.lt_of_succ_le hk1
    let ℓ : Fin n := ⟨k, hk⟩
    have hℓval : ℓ.val = k := rfl
    rw [butterflyCascade_succ_of_lt hk, butterflyLayer_apply,
      butterflyCascade_eq_partial_sum hk.le w (Function.update x ℓ false),
      butterflyCascade_eq_partial_sum hk.le w (Function.update x ℓ true)]
    let S0 := Finset.univ.filter (fun y : Fin n → Bool ↦
      y ℓ = false ∧ ∀ j : Fin n, k + 1 ≤ j.val → y j = x j)
    let S1 := Finset.univ.filter (fun y : Fin n → Bool ↦
      y ℓ = true ∧ ∀ j : Fin n, k + 1 ≤ j.val → y j = x j)
    have hEq0 : Finset.univ.filter (fun y : Fin n → Bool ↦
        ∀ j : Fin n, k ≤ j.val → y j = Function.update x ℓ false j) = S0 := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, S0]
      refine ⟨fun h ↦ ⟨by simpa [ℓ] using h ℓ le_rfl, fun j hj ↦ ?_⟩, fun ⟨hℓ, hj⟩ j hjk ↦ ?_⟩
      · have hne : j ≠ ℓ := fun heq ↦ by subst heq; omega
        simpa [Function.update_of_ne hne] using h j (by omega)
      · by_cases hjeq : j = ℓ
        · subst hjeq; simpa using hℓ
        · rw [Function.update_of_ne hjeq]
          exact hj j (by have := Fin.val_ne_of_ne hjeq; omega)
    have hEq1 : Finset.univ.filter (fun y : Fin n → Bool ↦
        ∀ j : Fin n, k ≤ j.val → y j = Function.update x ℓ true j) = S1 := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, S1]
      refine ⟨fun h ↦ ⟨by simpa [ℓ] using h ℓ le_rfl, fun j hj ↦ ?_⟩, fun ⟨hℓ, hj⟩ j hjk ↦ ?_⟩
      · have hne : j ≠ ℓ := fun heq ↦ by subst heq; omega
        simpa [Function.update_of_ne hne] using h j (by omega)
      · by_cases hjeq : j = ℓ
        · subst hjeq; simpa using hℓ
        · rw [Function.update_of_ne hjeq]
          exact hj j (by have := Fin.val_ne_of_ne hjeq; omega)
    have hprod_upd : ∀ (b : Bool) (y : Fin n → Bool),
        (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k),
          butterflyMatrix (boolToFin2 (Function.update x ℓ b j)) (boolToFin2 (y j))) =
        (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k),
          butterflyMatrix (boolToFin2 (x j)) (boolToFin2 (y j))) := fun b y ↦
      Finset.prod_congr rfl fun j hj ↦ by
        have hlt : j.val < k := (Finset.mem_filter.mp hj).2
        have hne : j ≠ ℓ := fun heq ↦ by subst heq; exact Nat.lt_irrefl _ hlt
        rw [Function.update_of_ne hne]
    have hins : Finset.univ.filter (fun j : Fin n ↦ j.val < k + 1) =
        insert ℓ (Finset.univ.filter (fun j : Fin n ↦ j.val < k)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, ℓ]; omega
    have hnotmem : ℓ ∉ Finset.univ.filter (fun j : Fin n ↦ j.val < k) := by simp [ℓ]
    rw [hEq0, hEq1, Finset.mul_sum]
    have hterm0 : ∀ y ∈ S0,
        (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k),
          butterflyMatrix (boolToFin2 (Function.update x ℓ false j)) (boolToFin2 (y j))) * w y =
        (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k + 1),
          butterflyMatrix (boolToFin2 (x j)) (boolToFin2 (y j))) * w y := fun y hy ↦ by
      have hy0 : y ℓ = false := (Finset.mem_filter.mp hy).2.1
      rw [hprod_upd, hins, Finset.prod_insert hnotmem, hy0, butterflyMatrix_boolToFin2]
      simp
    have hterm1 : ∀ y ∈ S1,
        boolSign (x ℓ) * ((∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k),
          butterflyMatrix (boolToFin2 (Function.update x ℓ true j)) (boolToFin2 (y j))) * w y) =
        (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k + 1),
          butterflyMatrix (boolToFin2 (x j)) (boolToFin2 (y j))) * w y := fun y hy ↦ by
      have hy1 : y ℓ = true := (Finset.mem_filter.mp hy).2.1
      rw [hprod_upd, hins, Finset.prod_insert hnotmem, hy1, butterflyMatrix_boolToFin2]
      simp [mul_assoc]
    rw [Finset.sum_congr rfl hterm0, Finset.sum_congr rfl hterm1, ← Finset.sum_union
      (Finset.disjoint_filter.mpr fun y _ h0 h1 ↦ Bool.false_ne_true (h0.1.symm.trans h1.1))]
    congr 1
    ext y
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases y ℓ <;> simp

/-- **Fast Walsh–Hadamard Butterfly Factorization**: $n$ sparse butterfly layers factor the full
$2^n \times 2^n$ Walsh–Hadamard transform, $v^{(n)} = B_{n-1} \cdots B_0 w = H_n w$. -/
theorem butterflyCascade_full_eq_walshHadamardSquare (n : ℕ) (w : (Fin n → Bool) → ℝ) :
    butterflyCascade n n w = (walshHadamardSquare n).mulVec w := by
  ext x
  rw [butterflyCascade_eq_partial_sum le_rfl w x, Matrix.mulVec, dotProduct]
  have huniv_y : Finset.univ.filter (fun y : Fin n → Bool ↦ ∀ j : Fin n, n ≤ j.val → y j = x j) =
      Finset.univ := by
    ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact fun j hj ↦ absurd j.isLt (not_lt.mpr hj)
  have huniv_j : Finset.univ.filter (fun j : Fin n ↦ j.val < n) = Finset.univ := by
    ext j; simp
  rw [huniv_y, huniv_j]
  exact Finset.sum_congr rfl fun y _ ↦ by rw [walshHadamardSquare_eq_prod_butterflyMatrix]

/-- Subset-indexed butterfly cascade identity $v^{(n)} = H_n w$ for $w : \mathrm{Finset}\,
(\mathrm{Fin}\,n) \to \mathbb{R}$ transported along `boolSupportOrderIso`. -/
theorem butterflyCascade_boolSupport_eq_walshHadamardMatrix (n : ℕ)
    (w : Finset (Fin n) → ℝ) :
    butterflyCascade n n (fun y ↦ w (boolSupport y)) = (walshHadamardMatrix n).mulVec w := by
  rw [butterflyCascade_full_eq_walshHadamardSquare]
  ext x
  simp only [Matrix.mulVec, dotProduct, walshHadamardSquare_apply, walshHadamardMatrix_apply]
  exact Equiv.sum_comp (boolSupportOrderIso (Fin n)).toEquiv (fun S ↦ walshChar S x * w S)

/-! ### Section 2.3: Ternary Polynomial Threshold Functions, Support, and Sign Margin -/

/-- Predicate asserting that an integer weight vector takes ternary values in $\{-1, 0, +1\}$. -/
def IsTernaryWeight {α : Type*} (w : α → ℤ) : Prop :=
  ∀ a : α, w a = -1 ∨ w a = 0 ∨ w a = 1

lemma isTernaryWeight_def {α : Type*} (w : α → ℤ) :
    IsTernaryWeight w = ∀ a : α, w a = -1 ∨ w a = 0 ∨ w a = 1 := by rfl

@[simp, grind =] lemma isTernaryWeight_iff {α : Type*} {w : α → ℤ} :
    IsTernaryWeight w ↔ ∀ a : α, w a = -1 ∨ w a = 0 ∨ w a = 1 := by rfl

/-- Integer Walsh character $\chi_S^{\mathbb{Z}}(x) \in \{-1, +1\}$. -/
def walshCharInt {ι : Type*} (S : Finset ι) (x : ι → Bool) : ℤ :=
  ∏ i ∈ S, if x i then -1 else 1

lemma walshCharInt_def {ι : Type*} (S : Finset ι) (x : ι → Bool) :
    walshCharInt S x = ∏ i ∈ S, if x i then -1 else 1 := by rfl

lemma walshCharInt_apply {ι : Type*} (S : Finset ι) (x : ι → Bool) :
    walshCharInt S x = ∏ i ∈ S, if x i then -1 else 1 := by rfl

@[simp] lemma cast_walshCharInt {ι : Type*} (S : Finset ι) (x : ι → Bool) :
    ((walshCharInt S x : ℤ) : ℝ) = walshChar S x := by
  rw [walshCharInt_def, walshChar_def, Int.cast_prod]
  exact Finset.prod_congr rfl fun i _ ↦ by cases x i <;> simp

/-- Exact integer evaluation $(H_n w)_x = \sum_{S \subseteq [n]} w_S \chi_S(x) \in \mathbb{Z}$. -/
def walshEval {n : ℕ} (w : Finset (Fin n) → ℤ) (x : Fin n → Bool) : ℤ :=
  ∑ S : Finset (Fin n), w S * walshCharInt S x

lemma walshEval_def {n : ℕ} (w : Finset (Fin n) → ℤ) (x : Fin n → Bool) :
    walshEval w x = ∑ S : Finset (Fin n), w S * walshCharInt S x := by rfl

@[simp, grind =] lemma cast_walshEval {n : ℕ} (w : Finset (Fin n) → ℤ) (x : Fin n → Bool) :
    ((walshEval w x : ℤ) : ℝ) = (walshHadamardMatrix n).mulVec (fun S ↦ (w S : ℝ)) x := by
  simp only [walshEval_def, Int.cast_sum, Int.cast_mul, cast_walshCharInt, Matrix.mulVec,
    dotProduct, walshHadamardMatrix_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Real sign function $\mathrm{sign} : \mathbb{R} \to \mathbb{R}$ taking $+1$ on $(0, \infty)$,
$-1$ on $(-\infty, 0)$, and $0$ at $0$. -/
def realSign (t : ℝ) : ℝ := if 0 < t then 1 else if t < 0 then -1 else 0

lemma realSign_def : realSign = fun t : ℝ ↦ if 0 < t then 1 else if t < 0 then -1 else 0 := by rfl

@[simp, grind =] lemma realSign_apply (t : ℝ) :
    realSign t = if 0 < t then 1 else if t < 0 then -1 else 0 := by rfl

lemma realSign_zero : realSign 0 = 0 := by simp
lemma realSign_of_pos {t : ℝ} (ht : 0 < t) : realSign t = 1 := by simp [ht]
lemma realSign_of_neg {t : ℝ} (ht : t < 0) : realSign t = -1 := by
  simp [not_lt.mpr ht.le, ht]

/-- Predicate asserting that $w \in \{-1, 0, +1\}^{2^n}$ is a ternary polynomial threshold
representation of $f$, i.e. $\mathrm{sign}(H_n w) = f$ pointwise on the Boolean hypercube. -/
def IsTernaryPTF {n : ℕ} (f : (Fin n → Bool) → ℝ) (w : Finset (Fin n) → ℤ) : Prop :=
  IsTernaryWeight w ∧
    ∀ x : Fin n → Bool, realSign ((walshHadamardMatrix n).mulVec (fun S ↦ (w S : ℝ)) x) = f x

lemma isTernaryPTF_def {n : ℕ} (f : (Fin n → Bool) → ℝ) (w : Finset (Fin n) → ℤ) :
    IsTernaryPTF f w =
      (IsTernaryWeight w ∧
        ∀ x : Fin n → Bool,
          realSign ((walshHadamardMatrix n).mulVec (fun S ↦ (w S : ℝ)) x) = f x) := by rfl

@[simp, grind =] lemma isTernaryPTF_iff {n : ℕ} {f : (Fin n → Bool) → ℝ}
    {w : Finset (Fin n) → ℤ} :
    IsTernaryPTF f w ↔
      IsTernaryWeight w ∧
        ∀ x : Fin n → Bool,
          realSign ((walshHadamardMatrix n).mulVec (fun S ↦ (w S : ℝ)) x) = f x := by rfl

/-- Existential predicate asserting that $f$ admits a ternary Walsh–threshold representation. -/
def HasTernaryPTF {n : ℕ} (f : (Fin n → Bool) → ℝ) : Prop :=
  ∃ w : Finset (Fin n) → ℤ, IsTernaryPTF f w

lemma hasTernaryPTF_def {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    HasTernaryPTF f = ∃ w : Finset (Fin n) → ℤ, IsTernaryPTF f w := by rfl

@[simp, grind =] lemma hasTernaryPTF_iff {n : ℕ} {f : (Fin n → Bool) → ℝ} :
    HasTernaryPTF f ↔ ∃ w : Finset (Fin n) → ℤ, IsTernaryPTF f w := by rfl

/-- Support $\mathrm{supp}(w) = \{S \subseteq [n] : w_S \neq 0\}$ of a Walsh weight mask. -/
def maskSupport {n : ℕ} (w : Finset (Fin n) → ℤ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter (fun S ↦ w S ≠ 0)

lemma maskSupport_def {n : ℕ} (w : Finset (Fin n) → ℤ) :
    maskSupport w = Finset.univ.filter (fun S ↦ w S ≠ 0) := by rfl

@[simp, grind =] lemma mem_maskSupport_iff {n : ℕ} {w : Finset (Fin n) → ℤ}
    {S : Finset (Fin n)} : S ∈ maskSupport w ↔ w S ≠ 0 := by
  simp [maskSupport_def]

/-- Sign margin $\mu_{\mathrm{PTF}}(f, w) = \min_{x \in \{-1, +1\}^n} f(x)\,(H_n w)_x$ of an
integer Walsh mask $w$ on the nonempty hypercube $\mathrm{Fin}\,n \to \mathrm{Bool}$. -/
def ptfMargin {n : ℕ} (f : (Fin n → Bool) → ℝ) (w : Finset (Fin n) → ℤ) : ℝ :=
  (@Finset.univ (Fin n → Bool) instFintypeBoolCube).inf'
    (@Finset.univ_nonempty (Fin n → Bool) instFintypeBoolCube ⟨fun _ ↦ false⟩)
    (fun x ↦ f x * (walshHadamardMatrix n).mulVec (fun S ↦ (w S : ℝ)) x)

lemma ptfMargin_def {n : ℕ} (f : (Fin n → Bool) → ℝ) (w : Finset (Fin n) → ℤ) :
    ptfMargin f w =
      (@Finset.univ (Fin n → Bool) instFintypeBoolCube).inf'
        (@Finset.univ_nonempty (Fin n → Bool) instFintypeBoolCube ⟨fun _ ↦ false⟩)
        (fun x ↦ f x * (walshHadamardMatrix n).mulVec (fun S ↦ (w S : ℝ)) x) := by rfl

lemma ptfMargin_le {n : ℕ} (f : (Fin n → Bool) → ℝ) (w : Finset (Fin n) → ℤ)
    (x : Fin n → Bool) :
    ptfMargin f w ≤ f x * (walshHadamardMatrix n).mulVec (fun S ↦ (w S : ℝ)) x :=
  Finset.inf'_le _ (@Finset.mem_univ (Fin n → Bool) instFintypeBoolCube x)

lemma le_ptfMargin_iff {n : ℕ} (f : (Fin n → Bool) → ℝ) (w : Finset (Fin n) → ℤ) (c : ℝ) :
    c ≤ ptfMargin f w ↔
      ∀ x : Fin n → Bool, c ≤ f x * (walshHadamardMatrix n).mulVec (fun S ↦ (w S : ℝ)) x := by
  rw [ptfMargin_def, Finset.le_inf'_iff]
  exact ⟨fun h x ↦ h x (@Finset.mem_univ (Fin n → Bool) instFintypeBoolCube x), fun h x _ ↦ h x⟩

/-- For Boolean-valued $f$, $\mathrm{sign}(H_n w) = f$ holds iff $f(x)\,(H_n w)_x > 0$ for all
$x$. -/
theorem isTernaryPTF_iff_pos_margin {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsBoolValued f)
    (w : Finset (Fin n) → ℤ) :
    IsTernaryPTF f w ↔
      IsTernaryWeight w ∧
        ∀ x : Fin n → Bool, 0 < f x * (walshHadamardMatrix n).mulVec (fun S ↦ (w S : ℝ)) x := by
  rw [isTernaryPTF_iff]
  refine and_congr_right' (forall_congr' fun x ↦ ?_)
  set y := (walshHadamardMatrix n).mulVec (fun S ↦ (w S : ℝ)) x
  rcases hf x with hfx | hfx <;> rw [hfx]
  · simp only [one_mul, realSign_apply]
    split_ifs <;> constructor <;> intro h <;> linarith
  · simp only [neg_one_mul, realSign_apply]
    split_ifs <;> constructor <;> intro h <;> linarith

/-- **Integrality of Ternary PTF Margins**: because $(H_n w)_x \in \mathbb{Z}$ for integer masks,
strict positivity $f(x)\,(H_n w)_x > 0$ for Boolean-valued $f$ is equivalent to unit margin
$\mu_{\mathrm{PTF}}(f, w) \ge 1$. -/
theorem isTernaryPTF_iff_one_le_margin {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsBoolValued f)
    (w : Finset (Fin n) → ℤ) :
    IsTernaryPTF f w ↔ IsTernaryWeight w ∧ 1 ≤ ptfMargin f w := by
  rw [isTernaryPTF_iff_pos_margin hf, le_ptfMargin_iff]
  refine and_congr_right' (forall_congr' fun x ↦ ?_)
  rw [← cast_walshEval]
  rcases hf x with hfx | hfx <;> rw [hfx]
  · simp only [one_mul]
    refine ⟨fun h ↦ ?_, fun h ↦ by linarith⟩
    have hz : (0 : ℤ) < walshEval w x := by exact_mod_cast h
    have hz1 : (1 : ℤ) ≤ walshEval w x := by omega
    exact_mod_cast hz1
  · simp only [neg_one_mul]
    refine ⟨fun h ↦ ?_, fun h ↦ by linarith⟩
    have hz : (0 : ℤ) < -walshEval w x := by
      have hr : (0 : ℝ) < ((-walshEval w x : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast hr
    have hz1 : (1 : ℤ) ≤ -walshEval w x := by omega
    have hr1 : (1 : ℝ) ≤ ((-walshEval w x : ℤ) : ℝ) := by exact_mod_cast hz1
    push_cast at hr1
    exact hr1

private lemma sum_emod_two_eq {α : Type*} (s : Finset α) (g h : α → ℤ)
    (H : ∀ a ∈ s, g a % 2 = h a % 2) : (∑ a ∈ s, g a) % 2 = (∑ a ∈ s, h a) % 2 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat, Int.add_emod,
      H a (Finset.mem_insert_self a t), ih (fun b hb ↦ H b (Finset.mem_insert_of_mem hb)),
      ← Int.add_emod]

/-- **Odd-Support Parity Property**: for any ternary weight vector $w \in \{-1, 0, +1\}^{2^n}$ and
input $x$, $(H_n w)_x \equiv |\mathrm{supp}(w)| \pmod 2$; in particular, odd support automatically
excludes zero outputs $(H_n w)_x = 0$. -/
theorem walshEval_mod_two_eq_card_maskSupport_mod_two {n : ℕ} {w : Finset (Fin n) → ℤ}
    (hw : IsTernaryWeight w) (x : Fin n → Bool) :
    walshEval w x % 2 = ((maskSupport w).card : ℤ) % 2 := by
  have hchar : ∀ S : Finset (Fin n), walshCharInt S x = 1 ∨ walshCharInt S x = -1 := fun S ↦ by
    rcases walshChar_eq_one_or_neg_one S x with h | h <;> rw [← cast_walshCharInt] at h
    · exact Or.inl (by exact_mod_cast h)
    · exact Or.inr (by exact_mod_cast h)
  have hterm : ∀ S ∈ (Finset.univ : Finset (Finset (Fin n))),
      (w S * walshCharInt S x) % 2 = (if w S ≠ 0 then (1 : ℤ) else 0) % 2 := fun S _ ↦ by
    rcases hw S with hm1 | h0 | hp1 <;> rcases hchar S with hc1 | hcm1
    · rw [hm1, hc1]; norm_num
    · rw [hm1, hcm1]; norm_num
    · rw [h0, hc1]; norm_num
    · rw [h0, hcm1]; norm_num
    · rw [hp1, hc1]; norm_num
    · rw [hp1, hcm1]; norm_num
  rw [walshEval_def, sum_emod_two_eq Finset.univ _ _ hterm, maskSupport_def, Finset.sum_ite,
    Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- When a ternary mask $w$ has odd support cardinality, $(H_n w)_x \neq 0$ for every hypercube
input $x$. -/
theorem walshEval_ne_zero_of_odd_card_maskSupport {n : ℕ} {w : Finset (Fin n) → ℤ}
    (hw : IsTernaryWeight w) (hodd : Odd (maskSupport w).card) (x : Fin n → Bool) :
    walshEval w x ≠ 0 := by
  intro hz
  have hmod := walshEval_mod_two_eq_card_maskSupport_mod_two hw x
  obtain ⟨k, hk⟩ := hodd
  rw [hz, hk] at hmod
  omega

/-! ### Sections 3.1 & 3.3: Adaptive Banach Exponents and the BBT Contraction Invariant -/

/-- Coordinate influence vector $\mathbf{x}(f) = (\mathrm{Inf}_0(f), \dots, \mathrm{Inf}_{n-1}(f))
\in \mathbb{R}^n$. -/
def influenceVec {n : ℕ} (f : (Fin n → Bool) → ℝ) : Fin n → ℝ :=
  fun ℓ ↦ coordInf ℓ f

lemma influenceVec_def {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    influenceVec f = fun ℓ ↦ coordInf ℓ f := by rfl

@[simp, grind =] lemma influenceVec_apply {n : ℕ} (f : (Fin n → Bool) → ℝ) (ℓ : Fin n) :
    influenceVec f ℓ = coordInf ℓ f := by rfl

lemma sum_influenceVec {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    (∑ ℓ : Fin n, influenceVec f ℓ) = totalInf f :=
  (totalInf_def f).symm

/-- Influence-adaptive Banach exponent $p_\ell(f) = 1 + \mathrm{Inf}_\ell(f)$ at butterfly layer
$\ell$. -/
def bbtExp {n : ℕ} (ℓ : Fin n) (f : (Fin n → Bool) → ℝ) : ℝ :=
  1 + coordInf ℓ f

lemma bbtExp_def {n : ℕ} (ℓ : Fin n) (f : (Fin n → Bool) → ℝ) :
    bbtExp ℓ f = 1 + coordInf ℓ f := by rfl

@[simp, grind =] lemma bbtExp_apply {n : ℕ} (ℓ : Fin n) (f : (Fin n → Bool) → ℝ) :
    bbtExp ℓ f = 1 + coordInf ℓ f := by rfl

/-- For Boolean-valued $f$, every adaptive Banach exponent $p_\ell(f)$ lies in $[1, 2]$. -/
theorem bbtExp_mem_Icc {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsBoolValued f) (ℓ : Fin n) :
    bbtExp ℓ f ∈ Set.Icc (1 : ℝ) 2 := by
  obtain ⟨h0, h1⟩ := coordInf_mem_Icc hf ℓ
  exact ⟨by simp [bbtExp_apply]; linarith, by simp [bbtExp_apply]; linarith⟩

/-- Scalar layer-contraction exponent profile $\varphi(t) = \frac{t}{1 + t}$. -/
def bbtScalarPhi (t : ℝ) : ℝ := t / (1 + t)

lemma bbtScalarPhi_def : bbtScalarPhi = fun t : ℝ ↦ t / (1 + t) := by rfl

@[simp, grind =] lemma bbtScalarPhi_apply (t : ℝ) : bbtScalarPhi t = t / (1 + t) := by rfl

/-- Separable influence-sum functional
$\Phi(\mathbf{x}) = \sum_{\ell=1}^n \frac{x_\ell}{1 + x_\ell}$ governing $-\log_2 \mu(f)$. -/
def bbtPhi {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∑ ℓ : Fin n, bbtScalarPhi (x ℓ)

lemma bbtPhi_def {n : ℕ} (x : Fin n → ℝ) :
    bbtPhi x = ∑ ℓ : Fin n, bbtScalarPhi (x ℓ) := by rfl

@[simp, grind =] lemma bbtPhi_apply {n : ℕ} (x : Fin n → ℝ) :
    bbtPhi x = ∑ ℓ : Fin n, x ℓ / (1 + x ℓ) := by rfl

/-- **Banach–Butterfly Contraction Invariant**
$\mu(f) = \prod_{\ell=1}^n 2^{-\mathrm{Inf}_\ell(f) / (1 + \mathrm{Inf}_\ell(f))}$. -/
def bbtInvariant {n : ℕ} (f : (Fin n → Bool) → ℝ) : ℝ :=
  ∏ ℓ : Fin n, (2 : ℝ) ^ (- (coordInf ℓ f / (1 + coordInf ℓ f)))

lemma bbtInvariant_def {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    bbtInvariant f = ∏ ℓ : Fin n, (2 : ℝ) ^ (- (coordInf ℓ f / (1 + coordInf ℓ f))) := by rfl

/-- Strict positivity $\mu(f) > 0$ of the Banach–Butterfly contraction invariant. -/
theorem bbtInvariant_pos {n : ℕ} (f : (Fin n → Bool) → ℝ) : 0 < bbtInvariant f := by
  rw [bbtInvariant_def]
  exact Finset.prod_pos fun _ _ ↦ Real.rpow_pos_of_pos two_pos _

/-- Exponential representation $\mu(f) = 2^{-\Phi(\mathbf{x}(f))}$. -/
theorem bbtInvariant_eq_rpow_neg_bbtPhi {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    bbtInvariant f = (2 : ℝ) ^ (- bbtPhi (influenceVec f)) := by
  rw [bbtInvariant_def, bbtPhi_apply, ← Finset.sum_neg_distrib,
    ← Real.rpow_sum_of_pos two_pos]
  simp

/-- Base-$2$ logarithmic formula
$\log_2 \mu(f) = -\sum_{\ell=1}^n \frac{\mathrm{Inf}_\ell(f)}{1 + \mathrm{Inf}_\ell(f)}$. -/
theorem log2_bbtInvariant {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    Real.logb 2 (bbtInvariant f) = - ∑ ℓ : Fin n, coordInf ℓ f / (1 + coordInf ℓ f) := by
  rw [bbtInvariant_eq_rpow_neg_bbtPhi, Real.logb_rpow two_pos one_lt_two.ne', bbtPhi_apply]
  simp

/-- Base-$2$ logarithm of $\mu(f)$ expressed via `bbtPhi` and `influenceVec`. -/
theorem log2_bbtInvariant_eq_neg_bbtPhi {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    Real.logb 2 (bbtInvariant f) = - bbtPhi (influenceVec f) := by
  rw [log2_bbtInvariant, bbtPhi_apply]; simp

end Papers.arxiv_2605_01637
end


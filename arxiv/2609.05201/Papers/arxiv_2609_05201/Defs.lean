module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Escudero Gutiérrez, Miquel
   Saucedo, Carlos Palazuelos, "Optimal inequalities for completely bounded polynomials and the
   limitations of quantum query algorithms", arXiv:2609.05201 (v1),
   https://arxiv.org/abs/2609.05201. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BooleanFunction.Influence
public import PaperLib.Analysis.BooleanFunction.Junta
public import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevOddBounds
public import PaperLib.Computability.QueryComplexity.DecisionTree
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Completely Bounded Norms, Block-Multilinear Polynomials, and Query Algorithm Models

Foundational definitions and structural API for Fourier spectral norms on the Boolean hypercube,
phase-oracle vectors and odd-multiplicity query supports, completely bounded norms of multilinear
forms and block-multilinear polynomials, and quantum and classical query models, formalizing the
preliminaries and query frameworks of `arXiv:2609.05201v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_05201.fourierL1Norm`, `Papers.arxiv_2609_05201.fourierL1Norm_mul_le`,
  `Papers.arxiv_2609_05201.fourierLevelL1`, `Papers.arxiv_2609_05201.fourierDeg`:
  Walsh–Fourier $\ell_1$ spectral norm, Banach-algebra submultiplicativity, homogeneous level
  $\ell_1$ mass, and exact Fourier degree.
- `Papers.arxiv_2609_05201.oracleVec`, `Papers.arxiv_2609_05201.tensorDiagPow`,
  `Papers.arxiv_2609_05201.oddQuerySet`, `Papers.arxiv_2609_05201.prod_oracleVec_eq_walshChar`,
  `Papers.arxiv_2609_05201.diagTensorId`: extended phase-oracle vector $(x, 1^n)$, tensor-power
  diagonals, odd-multiplicity query support $S_{\mathbf{i}}$, character product identity, and
  diagonal operator $\mathrm{Diag}(w) \otimes \mathrm{Id}$.
- `Papers.arxiv_2609_05201.multilinearCoeff`, `Papers.arxiv_2609_05201.clmFinProd`,
  `Papers.arxiv_2609_05201.multilinearOpEval`, `Papers.arxiv_2609_05201.multilinearCBNorm`,
  `Papers.arxiv_2609_05201.norm_multilinearOpEval_le_multilinearCBNorm`: multilinear tensor
  coefficients, ordered operator products, operator evaluations on finite-dimensional real Hilbert
  spaces, and completely bounded norm $\|T\|_{\mathrm{cb}}$.
- `Papers.arxiv_2609_05201.blockSupport`, `Papers.arxiv_2609_05201.IsBlockMultilinear`,
  `Papers.arxiv_2609_05201.blockCoeff`, `Papers.arxiv_2609_05201.blockOpEval`,
  `Papers.arxiv_2609_05201.blockCBNorm`,
  `Papers.arxiv_2609_05201.norm_blockOpEval_le_blockCBNorm`: block-multilinear polynomials on
  $(\mathrm{Fin}\,t \times \mathrm{Fin}\,n \to \mathrm{Bool}) \to \mathbb{R}$, variance and
  coordinate-influence formulas, and completely bounded norm $\|p\|_{\mathrm{cb}}$.
- `Papers.arxiv_2609_05201.StandardQQA`, `Papers.arxiv_2609_05201.BlockDisjointQQA`,
  `Papers.arxiv_2609_05201.BoundedAdaptivityQQA`, `Papers.arxiv_2609_05201.NonAdaptiveQQA`,
  `Papers.arxiv_2609_05201.approxFraction`,
  `Papers.arxiv_2609_05201.NonAdaptiveDetQueryAlg`,
  `Papers.arxiv_2609_05201.NonAdaptiveRandQueryAlg`: standard, block-disjoint,
  bounded-adaptivity, and non-adaptive quantum query algorithms together with deterministic and
  randomized non-adaptive classical query algorithms.

## Source correspondence

- `paper.tex` (`arXiv:2609.05201v1`):
  - Completely bounded norm definitions (Section 1, Section 1.2.1, Section 2):
    `Papers.arxiv_2609_05201.multilinearCBNorm`, `Papers.arxiv_2609_05201.blockCBNorm`.
  - Block-multilinear variance and influence formulas (Section 2):
    `Papers.arxiv_2609_05201.IsBlockMultilinear.cubeVar_eq_sum_blockCoeff_sq`,
    `Papers.arxiv_2609_05201.IsBlockMultilinear.coordInf_eq_sum_blockCoeff_sq`.
  - Standard quantum query algorithm model (Figure 2, Section 2.1.1):
    `Papers.arxiv_2609_05201.StandardQQA`.
  - Block-disjoint quantum query algorithm model (Figure 1, Section 2.1.2):
    `Papers.arxiv_2609_05201.BlockDisjointQQA`.
  - Bounded-adaptivity quantum query algorithm model (Figure 3, Section 2.1.3):
    `Papers.arxiv_2609_05201.BoundedAdaptivityQQA`.
  - Non-adaptive quantum query algorithm model (Figure 4, Section 2.1.4):
    `Papers.arxiv_2609_05201.NonAdaptiveQQA`.
-/

public section
noncomputable section

namespace Papers.arxiv_2609_05201

open scoped BigOperators

/-! ### Section 1: Boolean Fourier $\ell_1$ Norms and Exact Degree -/

section BooleanFourierNorms

variable {ι : Type*} [Fintype ι]

/-- Spectral $\ell_1$ norm $\|\widehat{p}\|_{\ell_1} := \sum_{S \subseteq \iota} |\widehat{p}(S)|$
of a real-valued function on the Boolean hypercube. -/
def fourierL1Norm (p : (ι → Bool) → ℝ) : ℝ :=
  ∑ S : Finset ι, |BooleanFunction.fourierCoeff p S|
lemma fourierL1Norm_def (p : (ι → Bool) → ℝ) :
    fourierL1Norm p = ∑ S : Finset ι, |BooleanFunction.fourierCoeff p S| := by rfl
lemma fourierL1Norm_nonneg (p : (ι → Bool) → ℝ) : 0 ≤ fourierL1Norm p :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
@[simp, grind =] lemma fourierL1Norm_zero : fourierL1Norm (0 : (ι → Bool) → ℝ) = 0 := by
  simp [fourierL1Norm_def]
@[simp] lemma fourierL1Norm_neg (p : (ι → Bool) → ℝ) :
    fourierL1Norm (fun x ↦ -p x) = fourierL1Norm p := by
  simp [fourierL1Norm_def, BooleanFunction.fourierCoeff_neg]

lemma fourierL1Norm_smul (c : ℝ) (p : (ι → Bool) → ℝ) :
    fourierL1Norm (fun x ↦ c * p x) = |c| * fourierL1Norm p := by
  rw [fourierL1Norm_def, fourierL1Norm_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun S _ ↦ by rw [BooleanFunction.fourierCoeff_smul, abs_mul]

lemma fourierL1Norm_add_le (p q : (ι → Bool) → ℝ) :
    fourierL1Norm (fun x ↦ p x + q x) ≤ fourierL1Norm p + fourierL1Norm q := by
  rw [fourierL1Norm_def, fourierL1Norm_def, fourierL1Norm_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun S _ ↦ by rw [BooleanFunction.fourierCoeff_add]; exact abs_add_le _ _

lemma fourierL1Norm_sum_le {α : Type*} (s : Finset α) (f : α → (ι → Bool) → ℝ) :
    fourierL1Norm (fun x ↦ ∑ a ∈ s, f a x) ≤ ∑ a ∈ s, fourierL1Norm (f a) := by
  classical
  induction s using Finset.induction with
  | empty => change fourierL1Norm (0 : (ι → Bool) → ℝ) ≤ 0; simp
  | insert a s ha ih =>
    have heq : (fun x : ι → Bool ↦ ∑ b ∈ insert a s, f b x) =
        fun x ↦ f a x + ∑ b ∈ s, f b x := funext fun _ ↦ Finset.sum_insert ha
    rw [heq, Finset.sum_insert ha]
    linarith [fourierL1Norm_add_le (f a) (fun x ↦ ∑ b ∈ s, f b x), ih]

@[simp] lemma fourierL1Norm_const (c : ℝ) : fourierL1Norm (fun _ : ι → Bool ↦ c) = |c| := by
  rw [fourierL1Norm_def, Finset.sum_eq_single (∅ : Finset ι)]
  · rw [BooleanFunction.fourierCoeff_const]; simp
  · intro S _ hne; simp [BooleanFunction.fourierCoeff_const, Finset.nonempty_iff_ne_empty.mpr hne]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

@[simp, grind =] lemma fourierL1Norm_walshChar (U : Finset ι) :
    fourierL1Norm (BooleanFunction.walshChar U) = 1 := by
  classical
  rw [fourierL1Norm_def, Finset.sum_eq_single U]
  · simp [BooleanFunction.fourierCoeff_walshChar]
  · intro T _ hTU; simp [BooleanFunction.fourierCoeff_walshChar, Ne.symm hTU]
  · intro hmem; exact absurd (Finset.mem_univ U) hmem

/-- Pointwise uniform bound $|p(x)| \le \|\widehat{p}\|_{\ell_1}$ on the Boolean hypercube. -/
theorem abs_eval_le_fourierL1Norm (p : (ι → Bool) → ℝ) (x : ι → Bool) :
    |p x| ≤ fourierL1Norm p := by
  rw [BooleanFunction.fourier_inversion p x, fourierL1Norm_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun S _ ↦ ?_)
  rw [abs_mul, BooleanFunction.abs_walshChar, mul_one]

/-- Banach-algebra submultiplicativity $\|\widehat{p \cdot q}\|_{\ell_1} \le
\|\widehat{p}\|_{\ell_1}\,\|\widehat{q}\|_{\ell_1}$ of the Fourier $\ell_1$ norm. -/
theorem fourierL1Norm_mul_le (p q : (ι → Bool) → ℝ) :
    fourierL1Norm (fun x ↦ p x * q x) ≤ fourierL1Norm p * fourierL1Norm q := by
  classical
  have hprod : (fun x : ι → Bool ↦ p x * q x) = fun x ↦ ∑ S : Finset ι, ∑ T : Finset ι,
      (BooleanFunction.fourierCoeff p S * BooleanFunction.fourierCoeff q T) *
        BooleanFunction.walshChar (symmDiff S T) x := by
    funext x
    rw [BooleanFunction.fourier_inversion p x, BooleanFunction.fourier_inversion q x,
      Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun S _ ↦ Finset.sum_congr rfl fun T _ ↦ ?_
    rw [BooleanFunction.walshChar_symmDiff]; ring
  rw [hprod]
  refine (fourierL1Norm_sum_le Finset.univ _).trans
    ((Finset.sum_le_sum fun S _ ↦ fourierL1Norm_sum_le Finset.univ _).trans_eq ?_)
  rw [fourierL1Norm_def, fourierL1Norm_def, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ Finset.sum_congr rfl fun T _ ↦ ?_
  rw [fourierL1Norm_smul, fourierL1Norm_walshChar, mul_one, abs_mul]

lemma fourierL1Norm_sq_le (p : (ι → Bool) → ℝ) :
    fourierL1Norm (fun x ↦ p x ^ 2) ≤ fourierL1Norm p ^ 2 := by
  simpa only [sq] using fourierL1Norm_mul_le p p

/-- Homogeneous degree-$d$ Fourier $\ell_1$ norm
$\|\widehat{p}_d\|_{\ell_1} := \sum_{|S| = d} |\widehat{p}(S)|$. -/
def fourierLevelL1 (d : ℕ) (p : (ι → Bool) → ℝ) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset ι).powersetCard d, |BooleanFunction.fourierCoeff p S|
lemma fourierLevelL1_def (d : ℕ) (p : (ι → Bool) → ℝ) :
    fourierLevelL1 d p =
      ∑ S ∈ (Finset.univ : Finset ι).powersetCard d, |BooleanFunction.fourierCoeff p S| := by rfl
lemma fourierLevelL1_eq_sum_filter (d : ℕ) (p : (ι → Bool) → ℝ) :
    fourierLevelL1 d p = ∑ S ∈ (Finset.univ : Finset (Finset ι)).filter (fun S ↦ S.card = d),
      |BooleanFunction.fourierCoeff p S| := by
  rw [fourierLevelL1_def]
  exact Finset.sum_congr (by ext S; simp [Finset.mem_powersetCard]) fun _ _ ↦ rfl
lemma fourierLevelL1_nonneg (d : ℕ) (p : (ι → Bool) → ℝ) : 0 ≤ fourierLevelL1 d p :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
@[simp, grind =] lemma fourierLevelL1_zero (d : ℕ) :
    fourierLevelL1 d (0 : (ι → Bool) → ℝ) = 0 := by simp [fourierLevelL1_def]
lemma fourierLevelL1_le_fourierL1Norm (d : ℕ) (p : (ι → Bool) → ℝ) :
    fourierLevelL1 d p ≤ fourierL1Norm p := by
  rw [fourierLevelL1_def, fourierL1Norm_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ abs_nonneg _
lemma fourierLevelL1_eq_zero_of_gt_card {d : ℕ} (hd : Fintype.card ι < d)
    (p : (ι → Bool) → ℝ) : fourierLevelL1 d p = 0 := by
  rw [fourierLevelL1_def, Finset.powersetCard_eq_empty.mpr (by simpa using hd), Finset.sum_empty]

/-- Exact Walsh–Fourier degree $\max\{|S| : \widehat{p}(S) \ne 0\}$ of a Boolean function. -/
def fourierDeg (p : (ι → Bool) → ℝ) : ℕ :=
  ((Finset.univ : Finset (Finset ι)).filter
    (fun S ↦ BooleanFunction.fourierCoeff p S ≠ 0)).sup Finset.card
lemma fourierDeg_def (p : (ι → Bool) → ℝ) :
    fourierDeg p = ((Finset.univ : Finset (Finset ι)).filter
      (fun S ↦ BooleanFunction.fourierCoeff p S ≠ 0)).sup Finset.card := by rfl
@[simp, grind =] lemma fourierDeg_le_iff {p : (ι → Bool) → ℝ} {d : ℕ} :
    fourierDeg p ≤ d ↔ BooleanFunction.HasFourierDegreeLE d p := by
  rw [fourierDeg_def, Finset.sup_le_iff, BooleanFunction.hasFourierDegreeLE_iff]
  refine ⟨fun h S hcard ↦ by_contra fun hne ↦
    not_le.mpr hcard (h S (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hne⟩)),
    fun h S hS ↦ by_contra fun hlt ↦ (Finset.mem_filter.mp hS).2 (h S (not_le.mp hlt))⟩
lemma hasFourierDegreeLE_fourierDeg (p : (ι → Bool) → ℝ) :
    BooleanFunction.HasFourierDegreeLE (fourierDeg p) p := fourierDeg_le_iff.mp le_rfl
lemma fourierDeg_le_card (p : (ι → Bool) → ℝ) : fourierDeg p ≤ Fintype.card ι := by
  rw [fourierDeg_def]; exact Finset.sup_le fun S _ ↦ S.card_le_univ
@[simp, grind =] lemma fourierDeg_zero : fourierDeg (0 : (ι → Bool) → ℝ) = 0 := by
  simp [fourierDeg_def]

end BooleanFourierNorms

/-! ### Section 2: Oracle Vectors, Tensor Powers, Odd-Multiplicity Supports, and Diagonal Lifts -/

section OracleAndTensor

/-- Extended phase-oracle vector $(x, 1^n) \in \{-1, 1\}^{2n}$, equal to $\sigma(x_j)$ for $j < n$
and $1$ for $n \le j < 2n$. -/
def oracleVec {n : ℕ} (x : Fin n → Bool) (j : Fin (2 * n)) : ℝ :=
  if h : j.val < n then CommunicationComplexity.boolSign (x ⟨j.val, h⟩) else 1
lemma oracleVec_def {n : ℕ} (x : Fin n → Bool) : oracleVec x = fun j : Fin (2 * n) ↦
    if h : j.val < n then CommunicationComplexity.boolSign (x ⟨j.val, h⟩) else 1 := by rfl
lemma oracleVec_apply {n : ℕ} (x : Fin n → Bool) (j : Fin (2 * n)) : oracleVec x j =
    if h : j.val < n then CommunicationComplexity.boolSign (x ⟨j.val, h⟩) else 1 := by rfl
@[simp, grind =] lemma oracleVec_apply_lt {n : ℕ} (x : Fin n → Bool) {j : Fin (2 * n)}
    (hj : j.val < n) : oracleVec x j = CommunicationComplexity.boolSign (x ⟨j.val, hj⟩) := by
  simp [oracleVec_apply, hj]
@[simp, grind =] lemma oracleVec_apply_ge {n : ℕ} (x : Fin n → Bool) {j : Fin (2 * n)}
    (hj : n ≤ j.val) : oracleVec x j = 1 := by simp [oracleVec_apply, not_lt.mpr hj]
@[simp, grind =] lemma abs_oracleVec {n : ℕ} (x : Fin n → Bool) (j : Fin (2 * n)) :
    |oracleVec x j| = 1 := by
  rw [oracleVec_apply]; split_ifs <;> [exact CommunicationComplexity.abs_boolSign _; exact abs_one]
@[simp, grind =] lemma oracleVec_mul_self {n : ℕ} (x : Fin n → Bool) (j : Fin (2 * n)) :
    oracleVec x j * oracleVec x j = 1 := by
  rw [oracleVec_apply]; split_ifs <;> [exact CommunicationComplexity.boolSign_mul_self _; ring]
@[simp, grind =] lemma oracleVec_sq {n : ℕ} (x : Fin n → Bool) (j : Fin (2 * n)) :
    oracleVec x j ^ 2 = 1 := by rw [sq, oracleVec_mul_self]

/-- Tensor-power diagonal vector $v^{\otimes k}(I) := \prod_{r=0}^{k-1} v(I_r)$. -/
def tensorDiagPow {α : Type*} (v : α → ℝ) (k : ℕ) (I : Fin k → α) : ℝ := ∏ r : Fin k, v (I r)
lemma tensorDiagPow_def {α : Type*} (v : α → ℝ) (k : ℕ) :
    tensorDiagPow v k = fun I : Fin k → α ↦ ∏ r : Fin k, v (I r) := by rfl
@[simp, grind =] lemma tensorDiagPow_apply {α : Type*} (v : α → ℝ) (k : ℕ) (I : Fin k → α) :
    tensorDiagPow v k I = ∏ r : Fin k, v (I r) := by rfl
lemma abs_tensorDiagPow_oracleVec {n : ℕ} (x : Fin n → Bool) (k : ℕ)
    (I : Fin k → Fin (2 * n)) : |tensorDiagPow (oracleVec x) k I| = 1 := by
  rw [tensorDiagPow_apply, Finset.abs_prod]; simp
lemma tensorDiagPow_oracleVec_sq {n : ℕ} (x : Fin n → Bool) (k : ℕ)
    (I : Fin k → Fin (2 * n)) : tensorDiagPow (oracleVec x) k I ^ 2 = 1 := by
  rw [tensorDiagPow_apply, ← Finset.prod_pow]; simp

/-- Odd-multiplicity active query set $S_{\mathbf{i}} := \{j \in \mathrm{Fin}\,n :
|\{a \in \alpha : \mathbf{i}(a) = j\}| \text{ is odd}\}$ of $\mathbf{i} : \alpha \to
\mathrm{Fin}(2n)$. -/
def oddQuerySet {n : ℕ} {α : Type*} [Fintype α] (idx : α → Fin (2 * n)) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n ↦
    Odd (Finset.univ.filter fun a : α ↦ (idx a).val = j.val).card
lemma oddQuerySet_def {n : ℕ} {α : Type*} [Fintype α] (idx : α → Fin (2 * n)) :
    oddQuerySet idx = Finset.univ.filter fun j : Fin n ↦
      Odd (Finset.univ.filter fun a : α ↦ (idx a).val = j.val).card := by rfl
@[simp, grind =] lemma mem_oddQuerySet_iff {n : ℕ} {α : Type*} [Fintype α]
    {idx : α → Fin (2 * n)} {j : Fin n} :
    j ∈ oddQuerySet idx ↔ Odd (Finset.univ.filter fun a : α ↦ (idx a).val = j.val).card := by
  simp [oddQuerySet_def]

private def embedFinTwoMul (n : ℕ) : Fin n ↪ Fin (2 * n) :=
  ⟨fun j ↦ ⟨j.val, by omega⟩, fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩

private lemma map_oddQuerySet_eq_filter_oddMultFinset {n : ℕ} {α : Type*} [Fintype α]
    (idx : α → Fin (2 * n)) :
    (oddQuerySet idx).map (embedFinTwoMul n) =
      (Finset.oddMultFinset idx).filter (fun k : Fin (2 * n) ↦ k.val < n) := by
  ext k
  simp only [Finset.mem_map, mem_oddQuerySet_iff, Finset.mem_filter, Finset.mem_oddMultFinset]
  constructor
  · rintro ⟨j, hodd, rfl⟩; refine ⟨?_, j.isLt⟩; convert hodd using 2; ext a; simp [Fin.ext_iff]; rfl
  · rintro ⟨hodd, hlt⟩; refine ⟨⟨k.val, hlt⟩, ?_, Fin.ext rfl⟩; convert hodd using 2; ext a
    simp [Fin.ext_iff]

/-- The odd-multiplicity query support of $\mathbf{i} : \alpha \to \mathrm{Fin}(2n)$ has
cardinality at most $|\alpha|$. -/
theorem card_oddQuerySet_le {n : ℕ} {α : Type*} [Fintype α] (idx : α → Fin (2 * n)) :
    (oddQuerySet idx).card ≤ Fintype.card α := by
  calc (oddQuerySet idx).card
      = ((oddQuerySet idx).map (embedFinTwoMul n)).card := (Finset.card_map _).symm
    _ = ((Finset.oddMultFinset idx).filter (fun k : Fin (2 * n) ↦ k.val < n)).card := by
        rw [map_oddQuerySet_eq_filter_oddMultFinset]
    _ ≤ (Finset.oddMultFinset idx).card := Finset.card_filter_le _ _
    _ ≤ Fintype.card α := Finset.card_oddMultFinset_le idx

/-- Equality $|S_{\mathbf{i}}| = |\alpha|$ holds if and only if every coordinate of $\mathbf{i}$
queries an active variable in $\{0, \dots, n - 1\}$ and $\mathbf{i}$ is injective. -/
theorem card_oddQuerySet_eq_iff {n : ℕ} {α : Type*} [Fintype α] (idx : α → Fin (2 * n)) :
    (oddQuerySet idx).card = Fintype.card α ↔
      (∀ a : α, (idx a).val < n) ∧ Function.Injective idx := by
  classical
  constructor
  · intro hcard
    have hmap : ((Finset.oddMultFinset idx).filter (fun k : Fin (2 * n) ↦ k.val < n)).card =
        Fintype.card α := by
      rw [← map_oddQuerySet_eq_filter_oddMultFinset, Finset.card_map, hcard]
    have hle1 := Finset.card_filter_le (Finset.oddMultFinset idx)
      (fun k : Fin (2 * n) ↦ k.val < n)
    have hle2 := Finset.card_le_card (Finset.oddMultFinset_subset_image idx)
    have hle3 : (Finset.univ.image idx).card ≤ Fintype.card α := by
      simpa using (Finset.card_image_le (f := idx) (s := Finset.univ))
    have himg_eq : (Finset.univ.image idx).card = (Finset.univ : Finset α).card := by
      rw [Finset.card_univ]; omega
    have hinj_on : Set.InjOn idx (Finset.univ : Finset α) := Finset.card_image_iff.mp himg_eq
    have hinj : Function.Injective idx := fun a₁ a₂ h ↦
      hinj_on (Finset.mem_univ a₁) (Finset.mem_univ a₂) h
    have hfilt_card : ((Finset.oddMultFinset idx).filter
        (fun k : Fin (2 * n) ↦ k.val < n)).card = (Finset.oddMultFinset idx).card := by omega
    refine ⟨fun a ↦ Finset.filter_card_eq hfilt_card (idx a) ?_, hinj⟩
    rw [Finset.mem_oddMultFinset]
    have hsing : Finset.univ.filter (fun a' : α ↦ idx a' = idx a) = {a} := by
      ext a'; simp [hinj.eq_iff]
    rw [hsing, Finset.card_singleton]; exact odd_one
  · rintro ⟨hlt, hinj⟩
    apply le_antisymm (card_oddQuerySet_le idx)
    let f : α ↪ Fin n :=
      ⟨fun a ↦ ⟨(idx a).val, hlt a⟩, fun _ _ h ↦ hinj (Fin.ext (by simpa using congrArg Fin.val h))⟩
    have hsub : (Finset.univ : Finset α).map f ⊆ oddQuerySet idx := by
      intro j hj; rcases Finset.mem_map.mp hj with ⟨a, _, rfl⟩
      rw [mem_oddQuerySet_iff]
      have hsing : Finset.univ.filter (fun a' : α ↦ (idx a').val = (f a).val) = {a} := by
        ext a'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, f]
        exact ⟨fun h ↦ hinj (Fin.ext h), fun h ↦ h ▸ rfl⟩
      rw [hsing, Finset.card_singleton]; exact odd_one
    simpa using Finset.card_le_card hsub

/-- Multiplying extended phase-oracle entries along $\mathbf{i} : \alpha \to \mathrm{Fin}(2n)$
yields the Walsh character $\chi_{S_{\mathbf{i}}}(x)$ of its odd-multiplicity active query set. -/
theorem prod_oracleVec_eq_walshChar {n : ℕ} {α : Type*} [Fintype α] (x : Fin n → Bool)
    (idx : α → Fin (2 * n)) :
    (∏ a : α, oracleVec x (idx a)) = BooleanFunction.walshChar (oddQuerySet idx) x := by
  rw [Finset.prod_comp_eq_prod_oddMultFinset idx (oracleVec x) (oracleVec_mul_self x),
    ← Finset.prod_filter_mul_prod_filter_not (Finset.oddMultFinset idx)
      (fun k : Fin (2 * n) ↦ k.val < n)]
  have hge_one : (∏ k ∈ (Finset.oddMultFinset idx).filter (fun k : Fin (2 * n) ↦ ¬ k.val < n),
      oracleVec x k) = 1 :=
    Finset.prod_eq_one fun k hk ↦ oracleVec_apply_ge x (not_lt.mp (Finset.mem_filter.mp hk).2)
  rw [hge_one, mul_one, ← map_oddQuerySet_eq_filter_oddMultFinset, Finset.prod_map,
    BooleanFunction.walshChar_def]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [oracleVec_apply_lt x (show (embedFinTwoMul n j).val < n from j.isLt)]; rfl

/-- Diagonal continuous linear operator $\mathrm{Diag}(w) \otimes \mathrm{Id}$ on
$\mathrm{EuclideanSpace}\,\mathbb{R}\,(\iota \times \kappa)$, scaling coordinate $(i, b)$ by
$w(i)$. -/
def diagTensorId {ι κ : Type*} [Fintype ι] [Fintype κ] (w : ι → ℝ) :
    EuclideanSpace ℝ (ι × κ) →L[ℝ] EuclideanSpace ℝ (ι × κ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ WithLp.toLp 2 (fun p : ι × κ ↦ w p.1 * u p)
      map_add' := fun u v ↦ by ext p; simp [mul_add]
      map_smul' := fun c u ↦ by ext p; simp [mul_left_comm] }
lemma diagTensorId_def {ι κ : Type*} [Fintype ι] [Fintype κ] (w : ι → ℝ) :
    diagTensorId (κ := κ) w = LinearMap.toContinuousLinearMap
      { toFun := fun u ↦ WithLp.toLp 2 (fun p : ι × κ ↦ w p.1 * u p)
        map_add' := fun u v ↦ by ext p; simp [mul_add]
        map_smul' := fun c u ↦ by ext p; simp [mul_left_comm] } := by rfl
@[simp, grind =] lemma diagTensorId_apply {ι κ : Type*} [Fintype ι] [Fintype κ] (w : ι → ℝ)
    (u : EuclideanSpace ℝ (ι × κ)) (p : ι × κ) : diagTensorId w u p = w p.1 * u p := by rfl

/-- If $|w(i)| \le C$ for every $i \in \iota$ ($C \ge 0$), then
$\|\mathrm{Diag}(w) \otimes \mathrm{Id}\| \le C$. -/
theorem norm_diagTensorId_le {ι κ : Type*} [Fintype ι] [Fintype κ] {w : ι → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hw : ∀ i, |w i| ≤ C) : ‖diagTensorId (κ := κ) w‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun u ↦ ?_
  have hsq : ‖diagTensorId w u‖ ^ 2 ≤ (C * ‖u‖) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    rw [diagTensorId_apply, mul_pow]
    exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr (by simpa [abs_of_nonneg hC] using hw p.1))
      (sq_nonneg _)
  nlinarith [norm_nonneg (diagTensorId w u), mul_nonneg hC (norm_nonneg u), hsq]

lemma norm_diagTensorId_oracleVec_le_one {n : ℕ} {κ : Type*} [Fintype κ] (x : Fin n → Bool) :
    ‖diagTensorId (κ := κ) (oracleVec x)‖ ≤ 1 :=
  norm_diagTensorId_le zero_le_one fun j ↦ by simp

lemma norm_diagTensorId_tensorDiagPow_oracleVec_le_one {n k : ℕ} {κ : Type*} [Fintype κ]
    (x : Fin n → Bool) : ‖diagTensorId (κ := κ) (tensorDiagPow (oracleVec x) k)‖ ≤ 1 :=
  norm_diagTensorId_le zero_le_one fun I ↦ by rw [abs_tensorDiagPow_oracleVec]

/-- Every real diagonal operator $\mathrm{Diag}(w) \otimes \mathrm{Id}$ is self-adjoint. -/
theorem isSelfAdjoint_diagTensorId {ι κ : Type*} [Fintype ι] [Fintype κ] (w : ι → ℝ) :
    IsSelfAdjoint (diagTensorId (κ := κ) w) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]; intro u v
  rw [PiLp.inner_apply, PiLp.inner_apply]; refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial]
  change v p * diagTensorId w u p = diagTensorId w v p * u p
  rw [diagTensorId_apply, diagTensorId_apply]; ring

@[simp, grind =] lemma adjoint_diagTensorId {ι κ : Type*} [Fintype ι] [Fintype κ] (w : ι → ℝ) :
    ContinuousLinearMap.adjoint (diagTensorId (κ := κ) w) = diagTensorId w :=
  isSelfAdjoint_diagTensorId w

end OracleAndTensor

/-! ### Section 3: Multilinear Forms, Block-Multilinear Polynomials, and CB Norms -/

section MultilinearAndBlockCB

/-- Ordered product $F_0 \circ F_1 \circ \dots \circ F_{k-1}$ of continuous linear endomorphisms. -/
def clmFinProd {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] :
    ∀ {k : ℕ}, (Fin k → (H →L[ℝ] H)) → (H →L[ℝ] H)
  | 0, _ => ContinuousLinearMap.id ℝ H
  | _ + 1, F => (F 0).comp (clmFinProd (Fin.tail F))
@[simp, grind =] lemma clmFinProd_zero {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (F : Fin 0 → (H →L[ℝ] H)) : clmFinProd F = ContinuousLinearMap.id ℝ H := by rfl
@[simp, grind =] lemma clmFinProd_succ {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k : ℕ} (F : Fin (k + 1) → (H →L[ℝ] H)) :
    clmFinProd F = (F 0).comp (clmFinProd (Fin.tail F)) := by rfl
lemma clmFinProd_one {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (F : Fin 1 → (H →L[ℝ] H)) : clmFinProd F = F 0 := by ext x; simp

lemma clmFinProd_snoc {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] :
    ∀ {k : ℕ} (F : Fin k → (H →L[ℝ] H)) (A : H →L[ℝ] H),
      clmFinProd (Fin.snoc F A) = (clmFinProd F).comp A
  | 0, _, A => by ext x; simp [Fin.snoc]
  | k + 1, F, A => by
    rw [clmFinProd_succ (Fin.snoc F A), clmFinProd_succ F]
    have ht : Fin.tail (Fin.snoc F A : Fin (k + 2) → (H →L[ℝ] H)) =
        (Fin.snoc (Fin.tail F) A : Fin (k + 1) → (H →L[ℝ] H)) := by
      funext i; refine Fin.lastCases (by simp [Fin.tail]) (fun j ↦ ?_) i
      change (Fin.snoc F A : Fin (k + 2) → (H →L[ℝ] H)) j.succ.castSucc =
        (Fin.snoc (Fin.tail F) A : Fin (k + 1) → (H →L[ℝ] H)) j.castSucc
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.tail]
    rw [ht, clmFinProd_snoc, ← ContinuousLinearMap.comp_assoc]
    congr 2

/-- Submultiplicativity of the operator norm under `clmFinProd`. -/
theorem norm_clmFinProd_le {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] :
    ∀ {k : ℕ} (F : Fin k → (H →L[ℝ] H)), ‖clmFinProd F‖ ≤ ∏ r : Fin k, ‖F r‖
  | 0, _ => by simpa using ContinuousLinearMap.norm_id_le
  | _ + 1, F => by
    rw [clmFinProd_succ, Fin.prod_univ_succ]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left (norm_clmFinProd_le (Fin.tail F)) (norm_nonneg _))

lemma norm_clmFinProd_le_one {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] :
    ∀ {k : ℕ} {F : Fin k → (H →L[ℝ] H)}, (∀ r, ‖F r‖ ≤ 1) → ‖clmFinProd F‖ ≤ 1
  | 0, _, _ => ContinuousLinearMap.norm_id_le
  | _ + 1, F, hF => by
    rw [clmFinProd_succ]
    have ht : ‖clmFinProd (Fin.tail F)‖ ≤ 1 := norm_clmFinProd_le_one fun r ↦ hF r.succ
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (by nlinarith [hF 0, ht, norm_nonneg (F 0), norm_nonneg (clmFinProd (Fin.tail F))])

/-- Adjoint of an ordered operator product reverses the factor order via `Fin.rev`. -/
theorem adjoint_clmFinProd {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] :
    ∀ {k : ℕ} (F : Fin k → (H →L[ℝ] H)),
      ContinuousLinearMap.adjoint (clmFinProd F) =
        clmFinProd (fun r : Fin k ↦ ContinuousLinearMap.adjoint (F (Fin.rev r)))
  | 0, _ => ContinuousLinearMap.adjoint_id
  | k + 1, F => by
    rw [clmFinProd_succ, ContinuousLinearMap.adjoint_comp, adjoint_clmFinProd (Fin.tail F)]
    have hsnoc : (fun r : Fin (k + 1) ↦ ContinuousLinearMap.adjoint (F (Fin.rev r))) =
        Fin.snoc (fun r : Fin k ↦ ContinuousLinearMap.adjoint ((Fin.tail F) (Fin.rev r)))
          (ContinuousLinearMap.adjoint (F 0)) := by
      funext r
      refine Fin.lastCases (by simp) (fun i ↦ ?_) r
      simp [Fin.tail, Fin.rev_castSucc]
    rw [hsnoc, clmFinProd_snoc]

private def conjCLM {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] (e : H ≃ₗᵢ[ℝ] H')
    (A : H →L[ℝ] H) : H' →L[ℝ] H' :=
  e.toLinearIsometry.toContinuousLinearMap.comp
    (A.comp e.symm.toLinearIsometry.toContinuousLinearMap)

private lemma conjCLM_apply {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] (e : H ≃ₗᵢ[ℝ] H')
    (A : H →L[ℝ] H) (w : H') : conjCLM e A w = e (A (e.symm w)) := rfl

private lemma norm_conjCLM_le {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] (e : H ≃ₗᵢ[ℝ] H') (A : H →L[ℝ] H) :
    ‖conjCLM e A‖ ≤ ‖A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun w ↦ ?_
  rw [conjCLM_apply, e.norm_map]
  exact (A.le_opNorm (e.symm w)).trans_eq (by rw [e.symm.norm_map])

private lemma norm_conjCLM {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] (e : H ≃ₗᵢ[ℝ] H') (A : H →L[ℝ] H) :
    ‖conjCLM e A‖ = ‖A‖ := by
  refine le_antisymm (norm_conjCLM_le e A) ?_
  have hinv : conjCLM e.symm (conjCLM e A) = A := by ext x; simp [conjCLM_apply]
  simpa [hinv] using norm_conjCLM_le e.symm (conjCLM e A)

private lemma conjCLM_clmFinProd {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] (e : H ≃ₗᵢ[ℝ] H') :
    ∀ {k : ℕ} (F : Fin k → (H →L[ℝ] H)),
      conjCLM e (clmFinProd F) = clmFinProd (fun r ↦ conjCLM e (F r))
  | 0, _ => by ext w; simp [conjCLM_apply]
  | _ + 1, F => by
    rw [clmFinProd_succ, clmFinProd_succ]
    ext w
    have ih := DFunLike.congr_fun (conjCLM_clmFinProd e (Fin.tail F)) w
    change e (F 0 (clmFinProd (Fin.tail F) (e.symm w))) =
      e (F 0 (e.symm (clmFinProd (fun r ↦ conjCLM e (Fin.tail F r)) w)))
    rw [← ih, conjCLM_apply, e.symm_apply_apply]

/-- Tensor coefficient $T_{\mathbf{i}} := T(e_{i_0}, \dots, e_{i_{k-1}})$ of a $k$-linear form. -/
def multilinearCoeff {k : ℕ} {ι : Fin k → Type*}
    (T : MultilinearMap (RingHom.id ℝ) (fun r : Fin k ↦ ι r → ℝ) ℝ)
    (i : ∀ r : Fin k, ι r) : ℝ := by
  classical exact T (fun r ↦ Pi.single (i r) 1)

lemma multilinearCoeff_def {k : ℕ} {ι : Fin k → Type*}
    (T : MultilinearMap (RingHom.id ℝ) (fun r : Fin k ↦ ι r → ℝ) ℝ)
    (i : ∀ r : Fin k, ι r) :
    multilinearCoeff T i = (by classical exact T (fun r ↦ Pi.single (i r) 1)) := by rfl

lemma multilinearCoeff_eq {k : ℕ} {ι : Fin k → Type*} [∀ r, DecidableEq (ι r)]
    (T : MultilinearMap (RingHom.id ℝ) (fun r : Fin k ↦ ι r → ℝ) ℝ)
    (i : ∀ r : Fin k, ι r) :
    multilinearCoeff T i = T (fun r ↦ Pi.single (i r) 1) := by
  rw [multilinearCoeff_def]; congr 1; funext r j; simp [Pi.single_apply]

/-- Standard coordinate expansion $T(x) = \sum_{\mathbf{i}} T_{\mathbf{i}} \prod_r x_r(i_r)$ of a
multilinear form on finite coordinate spaces. -/
theorem multilinear_apply_eq_sum {k : ℕ} {ι : Fin k → Type*} [∀ r, Fintype (ι r)]
    (T : MultilinearMap (RingHom.id ℝ) (fun r : Fin k ↦ ι r → ℝ) ℝ)
    (x : ∀ r : Fin k, ι r → ℝ) :
    T x = ∑ i : (∀ r : Fin k, ι r), multilinearCoeff T i * ∏ r : Fin k, x r (i r) := by
  classical
  have hx : x = fun r : Fin k ↦ ∑ j : ι r, x r j • Pi.single j (1 : ℝ) := by
    funext r j; simp [Pi.single_apply]
  conv_lhs => rw [hx]
  rw [T.map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [T.map_smul_univ (fun r ↦ x r (i r)) (fun r ↦ Pi.single (i r) (1 : ℝ)), smul_eq_mul,
    mul_comm, ← multilinearCoeff_eq]
  simp only [RingHom.id_apply]

/-- Operator evaluation $\sum_{\mathbf{i}} T_{\mathbf{i}}\, X_0(i_0) \cdots X_{k-1}(i_{k-1})$ of a
$k$-linear form $T$ on bounded linear operators on $H$. -/
def multilinearOpEval {k : ℕ} {ι : Fin k → Type*} [∀ r, Fintype (ι r)]
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (T : MultilinearMap (RingHom.id ℝ) (fun r : Fin k ↦ ι r → ℝ) ℝ)
    (X : ∀ r : Fin k, ι r → (H →L[ℝ] H)) : H →L[ℝ] H :=
  ∑ i : (∀ r : Fin k, ι r), multilinearCoeff T i • clmFinProd (fun r ↦ X r (i r))
lemma multilinearOpEval_def {k : ℕ} {ι : Fin k → Type*} [∀ r, Fintype (ι r)]
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (T : MultilinearMap (RingHom.id ℝ) (fun r : Fin k ↦ ι r → ℝ) ℝ)
    (X : ∀ r : Fin k, ι r → (H →L[ℝ] H)) :
    multilinearOpEval T X =
      ∑ i : (∀ r : Fin k, ι r), multilinearCoeff T i • clmFinProd (fun r ↦ X r (i r)) := by rfl
@[simp, grind =] lemma multilinearOpEval_apply {k : ℕ} {ι : Fin k → Type*} [∀ r, Fintype (ι r)]
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (T : MultilinearMap (RingHom.id ℝ) (fun r : Fin k ↦ ι r → ℝ) ℝ)
    (X : ∀ r : Fin k, ι r → (H →L[ℝ] H)) (v : H) :
    multilinearOpEval T X v =
      ∑ i : (∀ r : Fin k, ι r), multilinearCoeff T i • clmFinProd (fun r ↦ X r (i r)) v := by
  rw [multilinearOpEval_def, sum_apply]; rfl
lemma norm_multilinearOpEval_le_sum_abs {k : ℕ} {ι : Fin k → Type*} [∀ r, Fintype (ι r)]
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (T : MultilinearMap (RingHom.id ℝ) (fun r : Fin k ↦ ι r → ℝ) ℝ)
    {X : ∀ r : Fin k, ι r → (H →L[ℝ] H)} (hX : ∀ r j, ‖X r j‖ ≤ 1) :
    ‖multilinearOpEval T X‖ ≤ ∑ i : (∀ r : Fin k, ι r), |multilinearCoeff T i| := by
  rw [multilinearOpEval_def]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (norm_clmFinProd_le_one fun r ↦ hX r (i r))

/-- Completely bounded norm $\|T\|_{\mathrm{cb}}$ of a $k$-linear form $T$, taking the supremum of
$\|\sum_{\mathbf{i}} T_{\mathbf{i}}\, X_0(i_0) \cdots X_{k-1}(i_{k-1})\|_{\mathrm{op}}$ over all
$m \in \mathbb{N}$ and contractions $X_r(j)$ on $\ell_2(\mathbb{R}^m)$. -/
def multilinearCBNorm {k : ℕ} {ι : Fin k → Type*} [∀ r, Fintype (ι r)]
    (T : MultilinearMap (RingHom.id ℝ) (fun r : Fin k ↦ ι r → ℝ) ℝ) : ℝ :=
  sSup {v : ℝ | ∃ (m : ℕ)
    (X : ∀ r : Fin k, ι r → (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))),
    (∀ r j, ‖X r j‖ ≤ 1) ∧ v = ‖multilinearOpEval T X‖}
lemma multilinearCBNorm_def {k : ℕ} {ι : Fin k → Type*} [∀ r, Fintype (ι r)]
    (T : MultilinearMap (RingHom.id ℝ) (fun r : Fin k ↦ ι r → ℝ) ℝ) :
    multilinearCBNorm T = sSup {v : ℝ | ∃ (m : ℕ)
      (X : ∀ r : Fin k, ι r → (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))),
      (∀ r j, ‖X r j‖ ≤ 1) ∧ v = ‖multilinearOpEval T X‖} := by rfl
private lemma zero_mem_multilinearCBSet {k : ℕ} {ι : Fin k → Type*} [∀ r, Fintype (ι r)]
    (T : MultilinearMap (RingHom.id ℝ) (fun r : Fin k ↦ ι r → ℝ) ℝ) :
    (0 : ℝ) ∈ {v : ℝ | ∃ (m : ℕ)
      (X : ∀ r : Fin k, ι r → (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))),
      (∀ r j, ‖X r j‖ ≤ 1) ∧ v = ‖multilinearOpEval T X‖} := by
  refine ⟨0, fun _ _ ↦ 0, fun _ _ ↦ by simp, ?_⟩
  have hzero : multilinearOpEval T
      (fun (_ : Fin k) (_ : ι _) ↦ (0 : EuclideanSpace ℝ (Fin 0) →L[ℝ] EuclideanSpace ℝ (Fin 0))) =
      0 := by ext x j; exact Fin.elim0 j
  simp [hzero]
private lemma bddAbove_multilinearCBSet {k : ℕ} {ι : Fin k → Type*} [∀ r, Fintype (ι r)]
    (T : MultilinearMap (RingHom.id ℝ) (fun r : Fin k ↦ ι r → ℝ) ℝ) :
    BddAbove {v : ℝ | ∃ (m : ℕ)
      (X : ∀ r : Fin k, ι r → (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))),
      (∀ r j, ‖X r j‖ ≤ 1) ∧ v = ‖multilinearOpEval T X‖} := by
  refine ⟨∑ i : (∀ r : Fin k, ι r), |multilinearCoeff T i|, ?_⟩
  rintro _ ⟨_, _, hX, rfl⟩; exact norm_multilinearOpEval_le_sum_abs T hX
lemma multilinearCBNorm_nonneg {k : ℕ} {ι : Fin k → Type*} [∀ r, Fintype (ι r)]
    (T : MultilinearMap (RingHom.id ℝ) (fun r : Fin k ↦ ι r → ℝ) ℝ) :
    0 ≤ multilinearCBNorm T :=
  le_csSup (bddAbove_multilinearCBSet T) (zero_mem_multilinearCBSet T)

/-- Triangle-inequality bound $\|T\|_{\mathrm{cb}} \le \sum_{\mathbf{i}} |T_{\mathbf{i}}|$. -/
theorem multilinearCBNorm_le_sum_abs {k : ℕ} {ι : Fin k → Type*} [∀ r, Fintype (ι r)]
    (T : MultilinearMap (RingHom.id ℝ) (fun r : Fin k ↦ ι r → ℝ) ℝ) :
    multilinearCBNorm T ≤ ∑ i : (∀ r : Fin k, ι r), |multilinearCoeff T i| := by
  refine csSup_le ⟨0, zero_mem_multilinearCBSet T⟩ ?_
  rintro _ ⟨_, _, hX, rfl⟩; exact norm_multilinearOpEval_le_sum_abs T hX

/-- Universal characterization of upper bounds on `multilinearCBNorm`. -/
theorem multilinearCBNorm_le_iff {k : ℕ} {ι : Fin k → Type*} [∀ r, Fintype (ι r)]
    {T : MultilinearMap (RingHom.id ℝ) (fun r : Fin k ↦ ι r → ℝ) ℝ} {C : ℝ} :
    multilinearCBNorm T ≤ C ↔
      ∀ (m : ℕ)
        (X : ∀ r : Fin k, ι r → (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))),
        (∀ r j, ‖X r j‖ ≤ 1) → ‖multilinearOpEval T X‖ ≤ C := by
  refine ⟨fun h m X hX ↦ (le_csSup (bddAbove_multilinearCBSet T) ⟨m, X, hX, rfl⟩).trans h, ?_⟩
  intro h; refine csSup_le ⟨0, zero_mem_multilinearCBSet T⟩ ?_
  rintro _ ⟨m, X, hX, rfl⟩; exact h m X hX

/-- On any finite-dimensional real inner product space $H$, evaluating $T$ on contractions yields
an operator of norm at most $\|T\|_{\mathrm{cb}}$. -/
theorem norm_multilinearOpEval_le_multilinearCBNorm {k : ℕ} {ι : Fin k → Type*}
    [∀ r, Fintype (ι r)] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H]
    (T : MultilinearMap (RingHom.id ℝ) (fun r : Fin k ↦ ι r → ℝ) ℝ)
    {X : ∀ r : Fin k, ι r → (H →L[ℝ] H)} (hX : ∀ r j, ‖X r j‖ ≤ 1) :
    ‖multilinearOpEval T X‖ ≤ multilinearCBNorm T := by
  let e := (stdOrthonormalBasis ℝ H).repr
  let Y : ∀ r : Fin k, ι r → (EuclideanSpace ℝ (Fin (Module.finrank ℝ H)) →L[ℝ]
      EuclideanSpace ℝ (Fin (Module.finrank ℝ H))) := fun r j ↦ conjCLM e (X r j)
  have hY : ∀ r j, ‖Y r j‖ ≤ 1 := fun r j ↦ by rw [norm_conjCLM]; exact hX r j
  have hconj : conjCLM e (multilinearOpEval T X) = multilinearOpEval T Y := by
    ext w; simp only [conjCLM_apply, multilinearOpEval_apply, map_sum, map_smul,
      ← conjCLM_apply e (clmFinProd _), conjCLM_clmFinProd]; rfl
  rw [← norm_conjCLM e (multilinearOpEval T X), hconj]
  exact le_csSup (bddAbove_multilinearCBSet T) ⟨Module.finrank ℝ H, Y, hY, rfl⟩

/-- Matrix-element bound $|\langle u, T(X)\,v \rangle| \le \|T\|_{\mathrm{cb}}$ for unit vectors
$u, v$ and contractions $X_r(j)$ on any finite-dimensional real inner product space. -/
theorem abs_inner_multilinearOpEval_le_multilinearCBNorm {k : ℕ} {ι : Fin k → Type*}
    [∀ r, Fintype (ι r)] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H]
    (T : MultilinearMap (RingHom.id ℝ) (fun r : Fin k ↦ ι r → ℝ) ℝ)
    {X : ∀ r : Fin k, ι r → (H →L[ℝ] H)} (hX : ∀ r j, ‖X r j‖ ≤ 1)
    {u v : H} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    |inner ℝ u (multilinearOpEval T X v)| ≤ multilinearCBNorm T := by
  calc |inner ℝ u (multilinearOpEval T X v)|
      ≤ ‖u‖ * ‖multilinearOpEval T X v‖ := abs_real_inner_le_norm u _
    _ ≤ ‖u‖ * (‖multilinearOpEval T X‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left ((multilinearOpEval T X).le_opNorm v) (norm_nonneg u)
    _ ≤ 1 * (multilinearCBNorm T * 1) :=
        mul_le_mul hu
          (mul_le_mul (norm_multilinearOpEval_le_multilinearCBNorm T hX) hv (norm_nonneg v)
            (multilinearCBNorm_nonneg T))
          (mul_nonneg (norm_nonneg _) (norm_nonneg v)) zero_le_one
    _ = multilinearCBNorm T := by ring

/-- Active coordinate subset $\{(r, j) : i_r = j + 1\} \subseteq \mathrm{Fin}\,t \times
\mathrm{Fin}\,n$ encoded by a block multi-index $\mathbf{i} \in [n]_0^t$. -/
def blockSupport {t n : ℕ} (idx : Fin t → Fin (n + 1)) : Finset (Fin t × Fin n) :=
  Finset.univ.biUnion fun r : Fin t ↦ Fin.cases ∅ (fun j ↦ {(r, j)}) (idx r)
lemma blockSupport_def {t n : ℕ} (idx : Fin t → Fin (n + 1)) :
    blockSupport idx =
      Finset.univ.biUnion fun r : Fin t ↦ Fin.cases ∅ (fun j ↦ {(r, j)}) (idx r) := by rfl
@[simp, grind =] lemma mem_blockSupport_iff {t n : ℕ} {idx : Fin t → Fin (n + 1)}
    {q : Fin t × Fin n} : q ∈ blockSupport idx ↔ idx q.1 = q.2.succ := by
  rcases q with ⟨r, j⟩; rw [blockSupport_def, Finset.mem_biUnion]
  constructor
  · rintro ⟨r', _, hmem⟩
    cases h : idx r' using Fin.cases with
    | zero => simp [h] at hmem
    | succ j' =>
      simp only [h, Fin.cases_succ, Finset.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩; exact h
  · intro h; exact ⟨r, Finset.mem_univ r, by simp [h]⟩
@[simp, grind =] lemma blockSupport_zero {t n : ℕ} :
    blockSupport (0 : Fin t → Fin (n + 1)) = ∅ := by ext q; simp [(Fin.succ_ne_zero q.2).symm]
@[simp, grind =] lemma blockSupport_eq_empty_iff {t n : ℕ} {idx : Fin t → Fin (n + 1)} :
    blockSupport idx = ∅ ↔ idx = 0 := by
  refine ⟨fun h ↦ funext fun r ↦ ?_, fun h ↦ h ▸ blockSupport_zero⟩
  cases hr : idx r using Fin.cases with
  | zero => rfl
  | succ j =>
    have hmem : (r, j) ∈ blockSupport idx := mem_blockSupport_iff.mpr hr
    rw [h] at hmem; exact absurd hmem (Finset.notMem_empty _)

lemma card_filter_blockSupport_le_one {t n : ℕ} (idx : Fin t → Fin (n + 1)) (r : Fin t) :
    ((blockSupport idx).filter (fun q ↦ q.1 = r)).card ≤ 1 := by
  rw [Finset.card_le_one_iff]; rintro ⟨r₁, j₁⟩ ⟨r₂, j₂⟩ h₁ h₂
  simp only [Finset.mem_filter, mem_blockSupport_iff] at h₁ h₂
  rcases h₁ with ⟨hj₁, rfl⟩; rcases h₂ with ⟨hj₂, rfl⟩
  exact Prod.ext rfl (Fin.succ_injective _ (hj₁.symm.trans hj₂))

lemma blockSupport_injective {t n : ℕ} :
    Function.Injective (blockSupport (t := t) (n := n)) := by
  intro idx₁ idx₂ h; funext r
  cases h₁ : idx₁ r using Fin.cases with
  | zero =>
    cases h₂ : idx₂ r using Fin.cases with
    | zero => rfl
    | succ j₂ =>
      have hm : (r, j₂) ∈ blockSupport idx₁ := by rw [h, mem_blockSupport_iff]; exact h₂
      rw [mem_blockSupport_iff, h₁] at hm; exact absurd hm.symm (Fin.succ_ne_zero j₂)
  | succ j₁ =>
    have hm : (r, j₁) ∈ blockSupport idx₂ := by rw [← h, mem_blockSupport_iff]; exact h₁
    exact (mem_blockSupport_iff.mp hm).symm

lemma card_blockSupport_le {t n : ℕ} (idx : Fin t → Fin (n + 1)) :
    (blockSupport idx).card ≤ t := by
  have hpart : blockSupport idx =
      Finset.univ.biUnion (fun r : Fin t ↦ (blockSupport idx).filter (fun q ↦ q.1 = r)) := by
    ext q; simp
  calc (blockSupport idx).card
      ≤ ∑ r : Fin t, ((blockSupport idx).filter (fun q ↦ q.1 = r)).card := by
        conv_lhs => rw [hpart]
        exact Finset.card_biUnion_le
    _ ≤ ∑ _ : Fin t, 1 := Finset.sum_le_sum fun r _ ↦ card_filter_blockSupport_le_one idx r
    _ = t := by simp

private lemma map_blockSupport_eq_filter {t n : ℕ} :
    (Finset.univ : Finset (Fin t → Fin (n + 1))).map ⟨blockSupport, blockSupport_injective⟩ =
      (Finset.univ : Finset (Finset (Fin t × Fin n))).filter
        (fun S ↦ ∀ r : Fin t, (S.filter (fun q ↦ q.1 = r)).card ≤ 1) := by
  ext S; simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter]
  refine ⟨fun ⟨idx, hidx⟩ ↦ hidx ▸ card_filter_blockSupport_le_one idx, fun hS ↦ ?_⟩
  refine ⟨fun r ↦ if h : ∃ j : Fin n, (r, j) ∈ S then (Classical.choose h).succ else 0, ?_⟩
  ext ⟨r, j⟩; change (r, j) ∈ blockSupport _ ↔ (r, j) ∈ S; rw [mem_blockSupport_iff]
  split_ifs with h
  · rw [Fin.succ_inj]
    refine ⟨fun hj_eq ↦ by simpa [hj_eq] using Classical.choose_spec h, fun hj ↦ ?_⟩
    exact (Prod.mk.inj (Finset.card_le_one_iff.mp (hS r)
      (Finset.mem_filter.mpr ⟨Classical.choose_spec h, rfl⟩)
      (Finset.mem_filter.mpr ⟨hj, rfl⟩))).2
  · simp only [Fin.succ_ne_zero, eq_comm, false_iff]; exact fun hj ↦ h ⟨j, hj⟩

/-- Convention $x_r(0) = 1$, $x_r(j + 1) = \sigma(x(r, j))$ evaluating a block variable index. -/
def blockVarEval {t n : ℕ} (x : Fin t × Fin n → Bool) (r : Fin t) (i : Fin (n + 1)) : ℝ :=
  Fin.cases 1 (fun j ↦ CommunicationComplexity.boolSign (x (r, j))) i
lemma blockVarEval_def {t n : ℕ} (x : Fin t × Fin n → Bool) (r : Fin t) (i : Fin (n + 1)) :
    blockVarEval x r i =
      Fin.cases 1 (fun j ↦ CommunicationComplexity.boolSign (x (r, j))) i := by rfl
@[simp, grind =] lemma blockVarEval_zero {t n : ℕ} (x : Fin t × Fin n → Bool) (r : Fin t) :
    blockVarEval x r 0 = 1 := by rfl
@[simp, grind =] lemma blockVarEval_succ {t n : ℕ} (x : Fin t × Fin n → Bool) (r : Fin t)
    (j : Fin n) :
    blockVarEval x r j.succ = CommunicationComplexity.boolSign (x (r, j)) := by rfl

lemma walshChar_blockSupport {t n : ℕ} (idx : Fin t → Fin (n + 1))
    (x : Fin t × Fin n → Bool) :
    BooleanFunction.walshChar (blockSupport idx) x =
      ∏ r : Fin t, blockVarEval x r (idx r) := by
  rw [BooleanFunction.walshChar_def, blockSupport_def, Finset.prod_biUnion]
  · refine Finset.prod_congr rfl fun r _ ↦ ?_
    cases idx r using Fin.cases <;> simp [blockVarEval_def]
  · intro r₁ _ r₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro q h₁ h₂
    cases hr₁ : idx r₁ using Fin.cases with
    | zero => simp [hr₁] at h₁
    | succ j₁ =>
      cases hr₂ : idx r₂ using Fin.cases with
      | zero => simp [hr₂] at h₂
      | succ j₂ =>
        simp only [hr₁, Fin.cases_succ, Finset.mem_singleton] at h₁
        simp only [hr₂, Fin.cases_succ, Finset.mem_singleton] at h₂
        exact hne (Prod.mk.inj (h₁.symm.trans h₂)).1

/-- A polynomial $p : (\mathrm{Fin}\,t \times \mathrm{Fin}\,n \to \mathrm{Bool}) \to \mathbb{R}$ is
block-multilinear if every Fourier coefficient containing two or more variables from one block
vanishes. -/
def IsBlockMultilinear {t n : ℕ} (p : (Fin t × Fin n → Bool) → ℝ) : Prop :=
  ∀ S : Finset (Fin t × Fin n),
    (∃ r : Fin t, 1 < (S.filter (fun q ↦ q.1 = r)).card) → BooleanFunction.fourierCoeff p S = 0
lemma isBlockMultilinear_def {t n : ℕ} (p : (Fin t × Fin n → Bool) → ℝ) :
    IsBlockMultilinear p = ∀ S : Finset (Fin t × Fin n),
      (∃ r : Fin t, 1 < (S.filter (fun q ↦ q.1 = r)).card) →
        BooleanFunction.fourierCoeff p S = 0 := by rfl
@[simp, grind =] lemma isBlockMultilinear_iff {t n : ℕ} {p : (Fin t × Fin n → Bool) → ℝ} :
    IsBlockMultilinear p ↔ ∀ S : Finset (Fin t × Fin n),
      (∃ r : Fin t, 1 < (S.filter (fun q ↦ q.1 = r)).card) →
        BooleanFunction.fourierCoeff p S = 0 := by rfl

/-- Block-multilinear coefficient $p_{\mathbf{i}} :=
\widehat{p}(\mathrm{blockSupport}(\mathbf{i}))$ indexed by $\mathbf{i} \in [n]_0^t$. -/
def blockCoeff {t n : ℕ} (p : (Fin t × Fin n → Bool) → ℝ) (idx : Fin t → Fin (n + 1)) : ℝ :=
  BooleanFunction.fourierCoeff p (blockSupport idx)
lemma blockCoeff_def {t n : ℕ} (p : (Fin t × Fin n → Bool) → ℝ) :
    blockCoeff p = fun idx : Fin t → Fin (n + 1) ↦
      BooleanFunction.fourierCoeff p (blockSupport idx) := by rfl
@[simp, grind =] lemma blockCoeff_apply {t n : ℕ} (p : (Fin t × Fin n → Bool) → ℝ)
    (idx : Fin t → Fin (n + 1)) :
    blockCoeff p idx = BooleanFunction.fourierCoeff p (blockSupport idx) := by rfl

/-- Block-multilinear expansion $p(x) = \sum_{\mathbf{i} \in [n]_0^t} p_{\mathbf{i}}
\prod_{r=0}^{t-1} x_r(i_r)$. -/
theorem IsBlockMultilinear.eval_eq_sum {t n : ℕ} {p : (Fin t × Fin n → Bool) → ℝ}
    (hp : IsBlockMultilinear p) (x : Fin t × Fin n → Bool) :
    p x = ∑ idx : Fin t → Fin (n + 1),
      blockCoeff p idx * ∏ r : Fin t, blockVarEval x r (idx r) := by
  rw [BooleanFunction.fourier_inversion p x]
  have hsub : (∑ S : Finset (Fin t × Fin n),
      BooleanFunction.fourierCoeff p S * BooleanFunction.walshChar S x) =
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin t × Fin n))).filter
        (fun S ↦ ∀ r : Fin t, (S.filter (fun q ↦ q.1 = r)).card ≤ 1),
        BooleanFunction.fourierCoeff p S * BooleanFunction.walshChar S x := by
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun S _ hnot ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_le] at hnot
    rw [hp S hnot, zero_mul]
  rw [hsub, ← map_blockSupport_eq_filter, Finset.sum_map]
  exact Finset.sum_congr rfl fun idx _ ↦ by simp [walshChar_blockSupport]

/-- Any function expressible as $\sum_{\mathbf{i} \in [n]_0^t} c_{\mathbf{i}} \prod_r x_r(i_r)$ is
block-multilinear with `blockCoeff` equal to $c$. -/
theorem isBlockMultilinear_and_blockCoeff_of_eq_sum {t n : ℕ}
    {p : (Fin t × Fin n → Bool) → ℝ} {c : (Fin t → Fin (n + 1)) → ℝ}
    (hp : ∀ x, p x = ∑ idx : Fin t → Fin (n + 1), c idx * ∏ r : Fin t, blockVarEval x r (idx r)) :
    IsBlockMultilinear p ∧ ∀ idx, blockCoeff p idx = c idx := by
  have hp' : p = fun x ↦ ∑ idx : Fin t → Fin (n + 1),
      c idx * BooleanFunction.walshChar (blockSupport idx) x :=
    funext fun x ↦ (hp x).trans (Finset.sum_congr rfl fun idx _ ↦ by rw [walshChar_blockSupport])
  constructor
  · intro S ⟨r, hr⟩; rw [hp', BooleanFunction.fourierCoeff_sum]
    refine Finset.sum_eq_zero fun idx _ ↦ ?_
    rw [BooleanFunction.fourierCoeff_smul, BooleanFunction.fourierCoeff_walshChar]
    have hne : blockSupport idx ≠ S := fun heq ↦
      not_le.mpr hr (heq ▸ card_filter_blockSupport_le_one idx r)
    simp [hne]
  · intro idx₀
    rw [blockCoeff_apply, hp', BooleanFunction.fourierCoeff_sum, Finset.sum_eq_single idx₀]
    · simp [BooleanFunction.fourierCoeff_smul, BooleanFunction.fourierCoeff_walshChar]
    · intro idx _ hne
      simp [BooleanFunction.fourierCoeff_smul, BooleanFunction.fourierCoeff_walshChar,
        blockSupport_injective.ne hne]
    · intro hmem; exact absurd (Finset.mem_univ idx₀) hmem

/-- Every block-multilinear polynomial across $t$ blocks has Fourier degree at most $t$. -/
theorem IsBlockMultilinear.hasFourierDegreeLE {t n : ℕ} {p : (Fin t × Fin n → Bool) → ℝ}
    (hp : IsBlockMultilinear p) : BooleanFunction.HasFourierDegreeLE t p := by
  rw [BooleanFunction.hasFourierDegreeLE_iff]; intro S hcard; refine hp S ?_; by_contra! hall
  have hpart : S = Finset.univ.biUnion (fun r : Fin t ↦ S.filter (fun q ↦ q.1 = r)) := by
    ext q; simp
  have hle : S.card ≤ t := by
    calc S.card
        ≤ ∑ r : Fin t, (S.filter (fun q ↦ q.1 = r)).card := by
          conv_lhs => rw [hpart]
          exact Finset.card_biUnion_le
      _ ≤ ∑ _ : Fin t, 1 := Finset.sum_le_sum fun r _ ↦ hall r
      _ = t := by simp
  omega

/-- Variance formula $\mathrm{Var}[p] = \sum_{\mathbf{i} \ne 0} p_{\mathbf{i}}^2$ for
block-multilinear polynomials. -/
theorem IsBlockMultilinear.cubeVar_eq_sum_blockCoeff_sq {t n : ℕ}
    {p : (Fin t × Fin n → Bool) → ℝ} (hp : IsBlockMultilinear p) :
    BooleanFunction.cubeVar p =
      ∑ idx ∈ Finset.univ.filter (fun idx : Fin t → Fin (n + 1) ↦ idx ≠ 0),
        blockCoeff p idx ^ 2 := by
  rw [BooleanFunction.cubeVar_eq_sum_fourierCoeff_sq p]
  have hsub : (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin t × Fin n) ↦ S.Nonempty),
      BooleanFunction.fourierCoeff p S ^ 2) =
      ∑ S ∈ ((Finset.univ : Finset (Finset (Fin t × Fin n))).filter
        (fun S ↦ ∀ r : Fin t, (S.filter (fun q ↦ q.1 = r)).card ≤ 1)).filter
        (fun S ↦ S.Nonempty), BooleanFunction.fourierCoeff p S ^ 2 := by
    symm; refine Finset.sum_subset (fun S hS ↦ ?_) (fun S hS hnot ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢; exact hS.2
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS hnot
      have hbad : ∃ r : Fin t, 1 < (S.filter (fun q ↦ q.1 = r)).card := by
        by_contra! hall; exact hnot ⟨hall, hS⟩
      simp [hp S hbad]
  rw [hsub, ← map_blockSupport_eq_filter, Finset.filter_map, Finset.sum_map]
  exact Finset.sum_congr (by ext idx; simp [Finset.nonempty_iff_ne_empty]) fun _ _ ↦ by simp

/-- Coordinate influence formula $\mathrm{Inf}_{(s, j)}[p] = \sum_{\mathbf{i} : i_s = j + 1}
p_{\mathbf{i}}^2$ for block-multilinear polynomials. -/
theorem IsBlockMultilinear.coordInf_eq_sum_blockCoeff_sq {t n : ℕ}
    {p : (Fin t × Fin n → Bool) → ℝ} (hp : IsBlockMultilinear p) (s : Fin t) (j : Fin n) :
    BooleanFunction.coordInf (s, j) p =
      ∑ idx ∈ Finset.univ.filter (fun idx : Fin t → Fin (n + 1) ↦ idx s = j.succ),
        blockCoeff p idx ^ 2 := by
  rw [BooleanFunction.coordInf_eq_sum_fourierCoeff_sq (s, j) p]
  have hsub : (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin t × Fin n) ↦ (s, j) ∈ S),
      BooleanFunction.fourierCoeff p S ^ 2) =
      ∑ S ∈ ((Finset.univ : Finset (Finset (Fin t × Fin n))).filter
        (fun S ↦ ∀ r : Fin t, (S.filter (fun q ↦ q.1 = r)).card ≤ 1)).filter
        (fun S ↦ (s, j) ∈ S), BooleanFunction.fourierCoeff p S ^ 2 := by
    symm; refine Finset.sum_subset (fun S hS ↦ ?_) (fun S hS hnot ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢; exact hS.2
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS hnot
      have hbad : ∃ r : Fin t, 1 < (S.filter (fun q ↦ q.1 = r)).card := by
        by_contra! hall; exact hnot ⟨hall, hS⟩
      simp [hp S hbad]
  rw [hsub, ← map_blockSupport_eq_filter, Finset.filter_map, Finset.sum_map]
  exact Finset.sum_congr (by ext idx; simp) fun _ _ ↦ by simp

/-- Operator evaluation $\sum_{\mathbf{i} \in [n]_0^t} p_{\mathbf{i}}\, X_0(i_0) \cdots
X_{t-1}(i_{t-1})$ of a block-multilinear polynomial on bounded linear operators. -/
def blockOpEval {t n : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (p : (Fin t × Fin n → Bool) → ℝ) (X : Fin t → Fin (n + 1) → (H →L[ℝ] H)) : H →L[ℝ] H :=
  ∑ idx : Fin t → Fin (n + 1), blockCoeff p idx • clmFinProd (fun r ↦ X r (idx r))
lemma blockOpEval_def {t n : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (p : (Fin t × Fin n → Bool) → ℝ) (X : Fin t → Fin (n + 1) → (H →L[ℝ] H)) :
    blockOpEval p X =
      ∑ idx : Fin t → Fin (n + 1), blockCoeff p idx • clmFinProd (fun r ↦ X r (idx r)) := by rfl
@[simp, grind =] lemma blockOpEval_apply {t n : ℕ} {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (p : (Fin t × Fin n → Bool) → ℝ)
    (X : Fin t → Fin (n + 1) → (H →L[ℝ] H)) (v : H) :
    blockOpEval p X v =
      ∑ idx : Fin t → Fin (n + 1), blockCoeff p idx • clmFinProd (fun r ↦ X r (idx r)) v := by
  rw [blockOpEval_def, sum_apply]; rfl
lemma norm_blockOpEval_le_sum_abs {t n : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (p : (Fin t × Fin n → Bool) → ℝ) {X : Fin t → Fin (n + 1) → (H →L[ℝ] H)}
    (hX : ∀ r i, ‖X r i‖ ≤ 1) :
    ‖blockOpEval p X‖ ≤ ∑ idx : Fin t → Fin (n + 1), |blockCoeff p idx| := by
  rw [blockOpEval_def]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun idx _ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (norm_clmFinProd_le_one fun r ↦ hX r (idx r))

/-- Completely bounded norm $\|p\|_{\mathrm{cb}}$ of a block-multilinear polynomial $p$, taking the
supremum of $\|\sum_{\mathbf{i} \in [n]_0^t} p_{\mathbf{i}}\, X_0(i_0) \cdots X_{t-1}(i_{t-1})\|$
over all $m \in \mathbb{N}$ and contractions $X_r(i)$ on $\ell_2(\mathbb{R}^m)$ with
$X_r(0) = \mathrm{Id}$. -/
def blockCBNorm {t n : ℕ} (p : (Fin t × Fin n → Bool) → ℝ) : ℝ :=
  sSup {v : ℝ | ∃ (m : ℕ)
    (X : Fin t → Fin (n + 1) → (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))),
    (∀ r i, ‖X r i‖ ≤ 1) ∧ (∀ r, X r 0 = ContinuousLinearMap.id ℝ _) ∧ v = ‖blockOpEval p X‖}
lemma blockCBNorm_def {t n : ℕ} (p : (Fin t × Fin n → Bool) → ℝ) :
    blockCBNorm p = sSup {v : ℝ | ∃ (m : ℕ)
      (X : Fin t → Fin (n + 1) → (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))),
      (∀ r i, ‖X r i‖ ≤ 1) ∧ (∀ r, X r 0 = ContinuousLinearMap.id ℝ _) ∧
      v = ‖blockOpEval p X‖} := by rfl
private lemma zero_mem_blockCBSet {t n : ℕ} (p : (Fin t × Fin n → Bool) → ℝ) :
    (0 : ℝ) ∈ {v : ℝ | ∃ (m : ℕ)
      (X : Fin t → Fin (n + 1) → (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))),
      (∀ r i, ‖X r i‖ ≤ 1) ∧ (∀ r, X r 0 = ContinuousLinearMap.id ℝ _) ∧
      v = ‖blockOpEval p X‖} := by
  refine ⟨0, fun _ _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 0)),
    fun _ _ ↦ ContinuousLinearMap.norm_id_le, fun _ ↦ rfl, ?_⟩
  have hzero : blockOpEval p
      (fun (_ : Fin t) (_ : Fin (n + 1)) ↦
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 0))) = 0 := by ext x j; exact Fin.elim0 j
  simp [hzero]
private lemma bddAbove_blockCBSet {t n : ℕ} (p : (Fin t × Fin n → Bool) → ℝ) :
    BddAbove {v : ℝ | ∃ (m : ℕ)
      (X : Fin t → Fin (n + 1) → (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))),
      (∀ r i, ‖X r i‖ ≤ 1) ∧ (∀ r, X r 0 = ContinuousLinearMap.id ℝ _) ∧
      v = ‖blockOpEval p X‖} := by
  refine ⟨∑ idx : Fin t → Fin (n + 1), |blockCoeff p idx|, ?_⟩
  rintro _ ⟨_, _, hX, _, rfl⟩; exact norm_blockOpEval_le_sum_abs p hX
lemma blockCBNorm_nonneg {t n : ℕ} (p : (Fin t × Fin n → Bool) → ℝ) : 0 ≤ blockCBNorm p :=
  le_csSup (bddAbove_blockCBSet p) (zero_mem_blockCBSet p)

/-- Triangle-inequality bound $\|p\|_{\mathrm{cb}} \le \sum_{\mathbf{i} \in [n]_0^t}
|p_{\mathbf{i}}|$. -/
theorem blockCBNorm_le_sum_abs {t n : ℕ} (p : (Fin t × Fin n → Bool) → ℝ) :
    blockCBNorm p ≤ ∑ idx : Fin t → Fin (n + 1), |blockCoeff p idx| := by
  refine csSup_le ⟨0, zero_mem_blockCBSet p⟩ ?_
  rintro _ ⟨_, _, hX, _, rfl⟩; exact norm_blockOpEval_le_sum_abs p hX

/-- Universal characterization of upper bounds on `blockCBNorm`. -/
theorem blockCBNorm_le_iff {t n : ℕ} {p : (Fin t × Fin n → Bool) → ℝ} {C : ℝ} :
    blockCBNorm p ≤ C ↔
      ∀ (m : ℕ)
        (X : Fin t → Fin (n + 1) → (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))),
        (∀ r i, ‖X r i‖ ≤ 1) → (∀ r, X r 0 = ContinuousLinearMap.id ℝ _) →
        ‖blockOpEval p X‖ ≤ C := by
  refine ⟨fun h m X hX hid ↦ (le_csSup (bddAbove_blockCBSet p) ⟨m, X, hX, hid, rfl⟩).trans h, ?_⟩
  intro h; refine csSup_le ⟨0, zero_mem_blockCBSet p⟩ ?_
  rintro _ ⟨m, X, hX, hid, rfl⟩; exact h m X hX hid

/-- On any finite-dimensional real inner product space $H$, evaluating $p$ on contractions $X_r(i)$
with $X_r(0) = \mathrm{Id}_H$ yields an operator of norm at most $\|p\|_{\mathrm{cb}}$. -/
theorem norm_blockOpEval_le_blockCBNorm {t n : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] (p : (Fin t × Fin n → Bool) → ℝ)
    {X : Fin t → Fin (n + 1) → (H →L[ℝ] H)} (hX : ∀ r i, ‖X r i‖ ≤ 1)
    (hid : ∀ r, X r 0 = ContinuousLinearMap.id ℝ H) :
    ‖blockOpEval p X‖ ≤ blockCBNorm p := by
  let e := (stdOrthonormalBasis ℝ H).repr
  let Y : Fin t → Fin (n + 1) → (EuclideanSpace ℝ (Fin (Module.finrank ℝ H)) →L[ℝ]
      EuclideanSpace ℝ (Fin (Module.finrank ℝ H))) := fun r i ↦ conjCLM e (X r i)
  have hY : ∀ r i, ‖Y r i‖ ≤ 1 := fun r i ↦ by rw [norm_conjCLM]; exact hX r i
  have hYid : ∀ r, Y r 0 = ContinuousLinearMap.id ℝ _ := fun r ↦ by
    ext w; simp [Y, hid r, conjCLM_apply]
  have hconj : conjCLM e (blockOpEval p X) = blockOpEval p Y := by
    ext w
    simp only [conjCLM_apply, blockOpEval_apply, map_sum, map_smul,
      ← conjCLM_apply e (clmFinProd _), conjCLM_clmFinProd]; rfl
  rw [← norm_conjCLM e (blockOpEval p X), hconj]
  exact le_csSup (bddAbove_blockCBSet p) ⟨Module.finrank ℝ H, Y, hY, hYid, rfl⟩

/-- Matrix-element bound $|\langle u, p(X)\,v \rangle| \le \|p\|_{\mathrm{cb}}$ for unit vectors
$u, v$ and contractions $X_r(i)$ with $X_r(0) = \mathrm{Id}_H$ on any finite-dimensional real
inner product space. -/
theorem abs_inner_blockOpEval_le_blockCBNorm {t n : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] (p : (Fin t × Fin n → Bool) → ℝ)
    {X : Fin t → Fin (n + 1) → (H →L[ℝ] H)} (hX : ∀ r i, ‖X r i‖ ≤ 1)
    (hid : ∀ r, X r 0 = ContinuousLinearMap.id ℝ H) {u v : H} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    |inner ℝ u (blockOpEval p X v)| ≤ blockCBNorm p := by
  calc |inner ℝ u (blockOpEval p X v)|
      ≤ ‖u‖ * ‖blockOpEval p X v‖ := abs_real_inner_le_norm u _
    _ ≤ ‖u‖ * (‖blockOpEval p X‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left ((blockOpEval p X).le_opNorm v) (norm_nonneg u)
    _ ≤ 1 * (blockCBNorm p * 1) :=
        mul_le_mul hu
          (mul_le_mul (norm_blockOpEval_le_blockCBNorm p hX hid) hv (norm_nonneg v)
            (blockCBNorm_nonneg p))
          (mul_nonneg (norm_nonneg _) (norm_nonneg v)) zero_le_one
    _ = blockCBNorm p := by ring

end MultilinearAndBlockCB

/-! ### Section 4: Quantum and Classical Query Algorithm Models -/

section QueryModels

/-- Standard $t$-query real quantum query algorithm on $n$-bit inputs, alternating the phase oracle
$O_x \otimes \mathrm{Id}_d$ with contractive operators $U_s$ followed by projective measurement. -/
structure StandardQQA (n t : ℕ) where
  /-- Workspace register dimension $d$. -/
  d : ℕ
  /-- Initial state vector $u \in \mathbb{R}^{2n} \otimes \mathbb{R}^d$. -/
  initState : EuclideanSpace ℝ (Fin (2 * n) × Fin d)
  /-- Sub-unit norm bound on the initial state. -/
  norm_initState : ‖initState‖ ≤ 1
  /-- Inter-query contractive operators $U_0, \dots, U_{t-1}$. -/
  unitaries : Fin t →
    (EuclideanSpace ℝ (Fin (2 * n) × Fin d) →L[ℝ] EuclideanSpace ℝ (Fin (2 * n) × Fin d))
  /-- Operator-norm bound $\|U_s\|_{\mathrm{op}} \le 1$ for every step $s$. -/
  norm_unitaries : ∀ s, ‖unitaries s‖ ≤ 1
  /-- Accepting orthogonal measurement projector $\Pi_1$. -/
  measProj : EuclideanSpace ℝ (Fin (2 * n) × Fin d) →L[ℝ] EuclideanSpace ℝ (Fin (2 * n) × Fin d)
  /-- Self-adjointness of $\Pi_1$. -/
  isSelfAdjoint_measProj : IsSelfAdjoint measProj
  /-- Idempotence $\Pi_1^2 = \Pi_1$. -/
  isIdempotent_measProj : measProj.comp measProj = measProj
  /-- Operator-norm bound $\|\Pi_1\|_{\mathrm{op}} \le 1$. -/
  norm_measProj : ‖measProj‖ ≤ 1

/-- State prepared by a `StandardQQA` after $t$ oracle calls. -/
def StandardQQA.finalState {n t : ℕ} (A : StandardQQA n t) (x : Fin n → Bool) :
    EuclideanSpace ℝ (Fin (2 * n) × Fin A.d) :=
  clmFinProd (fun s : Fin t ↦ (A.unitaries (Fin.rev s)).comp (diagTensorId (oracleVec x)))
    A.initState
lemma StandardQQA.finalState_def {n t : ℕ} (A : StandardQQA n t) : A.finalState = fun x ↦
    clmFinProd (fun s : Fin t ↦ (A.unitaries (Fin.rev s)).comp (diagTensorId (oracleVec x)))
      A.initState := by rfl
@[simp, grind =] lemma StandardQQA.finalState_apply {n t : ℕ} (A : StandardQQA n t)
    (x : Fin n → Bool) : A.finalState x =
      clmFinProd (fun s : Fin t ↦ (A.unitaries (Fin.rev s)).comp (diagTensorId (oracleVec x)))
        A.initState := by rfl

lemma StandardQQA.norm_finalState_le_one {n t : ℕ} (A : StandardQQA n t) (x : Fin n → Bool) :
    ‖A.finalState x‖ ≤ 1 := by
  rw [finalState_apply]
  have hprod : ‖clmFinProd (fun s : Fin t ↦
      (A.unitaries (Fin.rev s)).comp (diagTensorId (oracleVec x)))‖ ≤ 1 :=
    norm_clmFinProd_le_one fun s ↦ (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (by nlinarith [A.norm_unitaries (Fin.rev s),
        norm_diagTensorId_oracleVec_le_one (κ := Fin A.d) x, norm_nonneg (A.unitaries (Fin.rev s)),
        norm_nonneg (diagTensorId (κ := Fin A.d) (oracleVec x))])
  exact (ContinuousLinearMap.le_opNorm _ A.initState).trans
    (by nlinarith [hprod, A.norm_initState, norm_nonneg A.initState])

/-- Acceptance probability $p(x) := \|\Pi_1\,\psi_f(x)\|_{\ell_2}^2$ of a `StandardQQA`. -/
def StandardQQA.acceptProb {n t : ℕ} (A : StandardQQA n t) (x : Fin n → Bool) : ℝ :=
  ‖A.measProj (A.finalState x)‖ ^ 2
lemma StandardQQA.acceptProb_def {n t : ℕ} (A : StandardQQA n t) :
    A.acceptProb = fun x ↦ ‖A.measProj (A.finalState x)‖ ^ 2 := by rfl
@[simp, grind =] lemma StandardQQA.acceptProb_apply {n t : ℕ} (A : StandardQQA n t)
    (x : Fin n → Bool) : A.acceptProb x = ‖A.measProj (A.finalState x)‖ ^ 2 := by rfl
lemma StandardQQA.acceptProb_nonneg {n t : ℕ} (A : StandardQQA n t) (x : Fin n → Bool) :
    0 ≤ A.acceptProb x := sq_nonneg _
lemma StandardQQA.acceptProb_le_one {n t : ℕ} (A : StandardQQA n t) (x : Fin n → Bool) :
    A.acceptProb x ≤ 1 := by
  rw [acceptProb_apply]
  have hle : ‖A.measProj (A.finalState x)‖ ≤ 1 := (A.measProj.le_opNorm (A.finalState x)).trans
    (by nlinarith [A.norm_measProj, A.norm_finalState_le_one x, norm_nonneg (A.finalState x)])
  nlinarith [norm_nonneg (A.measProj (A.finalState x)), hle]

/-- Quantum query algorithm making $t$ queries to $t$ disjoint input blocks
$x_0, \dots, x_{t-1} \in \mathrm{Bool}^n$, preparing an amplitude against measurement vector $v$. -/
structure BlockDisjointQQA (n t : ℕ) where
  /-- Workspace register dimension $d$. -/
  d : ℕ
  /-- Left state vector $u \in \mathbb{R}^{2n} \otimes \mathbb{R}^d$. -/
  u : EuclideanSpace ℝ (Fin (2 * n) × Fin d)
  /-- Right state/measurement vector $v \in \mathbb{R}^{2n} \otimes \mathbb{R}^d$. -/
  v : EuclideanSpace ℝ (Fin (2 * n) × Fin d)
  /-- Sub-unit norm bound on $u$. -/
  norm_u : ‖u‖ ≤ 1
  /-- Sub-unit norm bound on $v$. -/
  norm_v : ‖v‖ ≤ 1
  /-- Contractive operators $A_0, \dots, A_{t-1}$ interleaved with block oracles. -/
  ops : Fin t →
    (EuclideanSpace ℝ (Fin (2 * n) × Fin d) →L[ℝ] EuclideanSpace ℝ (Fin (2 * n) × Fin d))
  /-- Operator-norm bound $\|A_s\|_{\mathrm{op}} \le 1$ for every block $s$. -/
  norm_ops : ∀ s, ‖ops s‖ ≤ 1

/-- Output amplitude $a(x_0, \dots, x_{t-1}) := \langle u, (O_{x_0} \otimes \mathrm{Id}_d) A_0
\cdots (O_{x_{t-1}} \otimes \mathrm{Id}_d) A_{t-1}\,v \rangle$ of a `BlockDisjointQQA`. -/
def BlockDisjointQQA.amplitude {n t : ℕ} (A : BlockDisjointQQA n t)
    (x : Fin t × Fin n → Bool) : ℝ :=
  inner ℝ A.u (clmFinProd (fun s : Fin t ↦
    (diagTensorId (oracleVec (fun j ↦ x (s, j)))).comp (A.ops s)) A.v)
lemma BlockDisjointQQA.amplitude_def {n t : ℕ} (A : BlockDisjointQQA n t) : A.amplitude = fun x ↦
    inner ℝ A.u (clmFinProd (fun s : Fin t ↦
      (diagTensorId (oracleVec (fun j ↦ x (s, j)))).comp (A.ops s)) A.v) := by rfl
@[simp, grind =] lemma BlockDisjointQQA.amplitude_apply {n t : ℕ} (A : BlockDisjointQQA n t)
    (x : Fin t × Fin n → Bool) : A.amplitude x = inner ℝ A.u (clmFinProd (fun s : Fin t ↦
      (diagTensorId (oracleVec (fun j ↦ x (s, j)))).comp (A.ops s)) A.v) := by rfl

lemma BlockDisjointQQA.abs_amplitude_le_one {n t : ℕ} (A : BlockDisjointQQA n t)
    (x : Fin t × Fin n → Bool) : |A.amplitude x| ≤ 1 := by
  rw [amplitude_apply]
  set P := clmFinProd (fun s : Fin t ↦
    (diagTensorId (oracleVec (fun j ↦ x (s, j)))).comp (A.ops s))
  have hprod : ‖P‖ ≤ 1 :=
    norm_clmFinProd_le_one fun s ↦ (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (by nlinarith [norm_diagTensorId_oracleVec_le_one (κ := Fin A.d) (fun j ↦ x (s, j)),
        A.norm_ops s, norm_nonneg (A.ops s),
        norm_nonneg (diagTensorId (κ := Fin A.d) (oracleVec (fun j ↦ x (s, j))))])
  have hPv : ‖P A.v‖ ≤ 1 :=
    (P.le_opNorm A.v).trans (by nlinarith [hprod, A.norm_v, norm_nonneg A.v])
  exact (abs_real_inner_le_norm A.u (P A.v)).trans
    (by nlinarith [A.norm_u, hPv, norm_nonneg (P A.v)])

/-- Quantum query algorithm with $r$ parallel query rounds (at most $r - 1$ rounds of adaptivity)
making $t_s$ parallel queries in round $s \in \mathrm{Fin}\,r$. -/
structure BoundedAdaptivityQQA (n r : ℕ) (tRound : Fin r → ℕ) where
  /-- Total Hilbert space dimension $d$. -/
  d : ℕ
  /-- Ancilla register dimension $d_s$ in round $s$. -/
  dRound : Fin r → ℕ
  /-- Basis decomposition identifying $\mathrm{Fin}\,d$ with the round-$s$ query and workspace
  registers $(\mathrm{Fin}\,t_s \to \mathrm{Fin}(2n)) \times \mathrm{Fin}\,d_s$. -/
  stateEquiv : ∀ s : Fin r, Fin d ≃ ((Fin (tRound s) → Fin (2 * n)) × Fin (dRound s))
  /-- Initial state vector $u \in \mathbb{R}^d$. -/
  initState : EuclideanSpace ℝ (Fin d)
  /-- Sub-unit norm bound on the initial state. -/
  norm_initState : ‖initState‖ ≤ 1
  /-- Round contractions $U_0, \dots, U_{r-1}$ on $\mathbb{R}^d$. -/
  unitaries : Fin r → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
  /-- Operator-norm bound $\|U_s\|_{\mathrm{op}} \le 1$ for every round $s$. -/
  norm_unitaries : ∀ s, ‖unitaries s‖ ≤ 1
  /-- Accepting orthogonal measurement projector $\Pi_1$ on $\mathbb{R}^d$. -/
  measProj : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)
  /-- Self-adjointness of $\Pi_1$. -/
  isSelfAdjoint_measProj : IsSelfAdjoint measProj
  /-- Idempotence $\Pi_1^2 = \Pi_1$. -/
  isIdempotent_measProj : measProj.comp measProj = measProj
  /-- Operator-norm bound $\|\Pi_1\|_{\mathrm{op}} \le 1$. -/
  norm_measProj : ‖measProj‖ ≤ 1

/-- Parallel phase-oracle operator $O_x^{\otimes t_s} \otimes \mathrm{Id}_{d_s}$ in round $s$,
transported along `A.stateEquiv s` onto $\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,d)$. -/
def BoundedAdaptivityQQA.roundOracleOp {n r : ℕ} {tRound : Fin r → ℕ}
    (A : BoundedAdaptivityQQA n r tRound) (s : Fin r) (x : Fin n → Bool) :
    EuclideanSpace ℝ (Fin A.d) →L[ℝ] EuclideanSpace ℝ (Fin A.d) :=
  let e := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (A.stateEquiv s)
  e.symm.toLinearIsometry.toContinuousLinearMap.comp
    ((diagTensorId (tensorDiagPow (oracleVec x) (tRound s))).comp
      e.toLinearIsometry.toContinuousLinearMap)
lemma BoundedAdaptivityQQA.roundOracleOp_def {n r : ℕ} {tRound : Fin r → ℕ}
    (A : BoundedAdaptivityQQA n r tRound) (s : Fin r) (x : Fin n → Bool) : A.roundOracleOp s x =
      let e := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (A.stateEquiv s)
      e.symm.toLinearIsometry.toContinuousLinearMap.comp
        ((diagTensorId (tensorDiagPow (oracleVec x) (tRound s))).comp
          e.toLinearIsometry.toContinuousLinearMap) := by rfl
@[simp, grind =] lemma BoundedAdaptivityQQA.roundOracleOp_apply {n r : ℕ} {tRound : Fin r → ℕ}
    (A : BoundedAdaptivityQQA n r tRound) (s : Fin r) (x : Fin n → Bool)
    (ψ : EuclideanSpace ℝ (Fin A.d)) (a : Fin A.d) :
    A.roundOracleOp s x ψ a =
      tensorDiagPow (oracleVec x) (tRound s) (A.stateEquiv s a).1 * ψ a := by
  simp [roundOracleOp_def, LinearIsometryEquiv.piLpCongrLeft_symm,
    LinearIsometryEquiv.piLpCongrLeft_apply]

lemma BoundedAdaptivityQQA.norm_roundOracleOp_le_one {n r : ℕ} {tRound : Fin r → ℕ}
    (A : BoundedAdaptivityQQA n r tRound) (s : Fin r) (x : Fin n → Bool) :
    ‖A.roundOracleOp s x‖ ≤ 1 := by
  have heq : A.roundOracleOp s x =
      conjCLM (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (A.stateEquiv s)).symm
        (diagTensorId (tensorDiagPow (oracleVec x) (tRound s))) := rfl
  rw [heq, norm_conjCLM]; exact norm_diagTensorId_tensorDiagPow_oracleVec_le_one x

lemma BoundedAdaptivityQQA.isSelfAdjoint_roundOracleOp {n r : ℕ} {tRound : Fin r → ℕ}
    (A : BoundedAdaptivityQQA n r tRound) (s : Fin r) (x : Fin n → Bool) :
    IsSelfAdjoint (A.roundOracleOp s x) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]; intro u v
  rw [PiLp.inner_apply, PiLp.inner_apply]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial]
  change v a * A.roundOracleOp s x u a = A.roundOracleOp s x v a * u a
  rw [roundOracleOp_apply, roundOracleOp_apply]; ring

/-- Final state prepared by a `BoundedAdaptivityQQA` after $r$ parallel query rounds. -/
def BoundedAdaptivityQQA.finalState {n r : ℕ} {tRound : Fin r → ℕ}
    (A : BoundedAdaptivityQQA n r tRound) (x : Fin n → Bool) : EuclideanSpace ℝ (Fin A.d) :=
  clmFinProd (fun s : Fin r ↦ (A.unitaries (Fin.rev s)).comp (A.roundOracleOp (Fin.rev s) x))
    A.initState
lemma BoundedAdaptivityQQA.finalState_def {n r : ℕ} {tRound : Fin r → ℕ}
    (A : BoundedAdaptivityQQA n r tRound) : A.finalState = fun x ↦
      clmFinProd (fun s : Fin r ↦ (A.unitaries (Fin.rev s)).comp (A.roundOracleOp (Fin.rev s) x))
        A.initState := by rfl
@[simp, grind =] lemma BoundedAdaptivityQQA.finalState_apply {n r : ℕ} {tRound : Fin r → ℕ}
    (A : BoundedAdaptivityQQA n r tRound) (x : Fin n → Bool) : A.finalState x =
      clmFinProd (fun s : Fin r ↦ (A.unitaries (Fin.rev s)).comp (A.roundOracleOp (Fin.rev s) x))
        A.initState := by rfl

lemma BoundedAdaptivityQQA.norm_finalState_le_one {n r : ℕ} {tRound : Fin r → ℕ}
    (A : BoundedAdaptivityQQA n r tRound) (x : Fin n → Bool) : ‖A.finalState x‖ ≤ 1 := by
  rw [finalState_apply]
  have hprod : ‖clmFinProd (fun s : Fin r ↦
      (A.unitaries (Fin.rev s)).comp (A.roundOracleOp (Fin.rev s) x))‖ ≤ 1 :=
    norm_clmFinProd_le_one fun s ↦ (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (by nlinarith [A.norm_unitaries (Fin.rev s), A.norm_roundOracleOp_le_one (Fin.rev s) x,
        norm_nonneg (A.unitaries (Fin.rev s)), norm_nonneg (A.roundOracleOp (Fin.rev s) x)])
  exact (ContinuousLinearMap.le_opNorm _ A.initState).trans
    (by nlinarith [hprod, A.norm_initState, norm_nonneg A.initState])

/-- Acceptance probability $p(x) := \|\Pi_1\,\psi_f(x)\|_{\ell_2}^2$ of a
`BoundedAdaptivityQQA`. -/
def BoundedAdaptivityQQA.acceptProb {n r : ℕ} {tRound : Fin r → ℕ}
    (A : BoundedAdaptivityQQA n r tRound) (x : Fin n → Bool) : ℝ :=
  ‖A.measProj (A.finalState x)‖ ^ 2
lemma BoundedAdaptivityQQA.acceptProb_def {n r : ℕ} {tRound : Fin r → ℕ}
    (A : BoundedAdaptivityQQA n r tRound) :
    A.acceptProb = fun x ↦ ‖A.measProj (A.finalState x)‖ ^ 2 := by rfl
@[simp, grind =] lemma BoundedAdaptivityQQA.acceptProb_apply {n r : ℕ} {tRound : Fin r → ℕ}
    (A : BoundedAdaptivityQQA n r tRound) (x : Fin n → Bool) :
    A.acceptProb x = ‖A.measProj (A.finalState x)‖ ^ 2 := by rfl
lemma BoundedAdaptivityQQA.acceptProb_nonneg {n r : ℕ} {tRound : Fin r → ℕ}
    (A : BoundedAdaptivityQQA n r tRound) (x : Fin n → Bool) : 0 ≤ A.acceptProb x := sq_nonneg _
lemma BoundedAdaptivityQQA.acceptProb_le_one {n r : ℕ} {tRound : Fin r → ℕ}
    (A : BoundedAdaptivityQQA n r tRound) (x : Fin n → Bool) : A.acceptProb x ≤ 1 := by
  rw [acceptProb_apply]
  have hle : ‖A.measProj (A.finalState x)‖ ≤ 1 := (A.measProj.le_opNorm (A.finalState x)).trans
    (by nlinarith [A.norm_measProj, A.norm_finalState_le_one x, norm_nonneg (A.finalState x)])
  nlinarith [norm_nonneg (A.measProj (A.finalState x)), hle]

/-- Non-adaptive quantum query algorithm making $t$ queries in parallel via a single parallel
oracle layer $O_x^{\otimes t} \otimes \mathrm{Id}_d$ followed by a contraction $U_1$. -/
structure NonAdaptiveQQA (n t : ℕ) where
  /-- Workspace register dimension $d$. -/
  d : ℕ
  /-- Initial state vector $u \in \mathbb{R}^{(2n)^t} \otimes \mathbb{R}^d$. -/
  initState : EuclideanSpace ℝ ((Fin t → Fin (2 * n)) × Fin d)
  /-- Sub-unit norm bound on $u$. -/
  norm_initState : ‖initState‖ ≤ 1
  /-- Post-oracle contractive operator $U_1$. -/
  unitaryOp :
    EuclideanSpace ℝ ((Fin t → Fin (2 * n)) × Fin d) →L[ℝ]
      EuclideanSpace ℝ ((Fin t → Fin (2 * n)) × Fin d)
  /-- Operator-norm bound $\|U_1\|_{\mathrm{op}} \le 1$. -/
  norm_unitaryOp : ‖unitaryOp‖ ≤ 1

/-- State $U_1 (O_x^{\otimes t} \otimes \mathrm{Id}_d)\,u$ prepared by a `NonAdaptiveQQA`. -/
def NonAdaptiveQQA.finalState {n t : ℕ} (A : NonAdaptiveQQA n t) (x : Fin n → Bool) :
    EuclideanSpace ℝ ((Fin t → Fin (2 * n)) × Fin A.d) :=
  A.unitaryOp (diagTensorId (tensorDiagPow (oracleVec x) t) A.initState)
lemma NonAdaptiveQQA.finalState_def {n t : ℕ} (A : NonAdaptiveQQA n t) : A.finalState = fun x ↦
    A.unitaryOp (diagTensorId (tensorDiagPow (oracleVec x) t) A.initState) := by rfl
@[simp, grind =] lemma NonAdaptiveQQA.finalState_apply {n t : ℕ} (A : NonAdaptiveQQA n t)
    (x : Fin n → Bool) : A.finalState x =
      A.unitaryOp (diagTensorId (tensorDiagPow (oracleVec x) t) A.initState) := by rfl

lemma NonAdaptiveQQA.norm_finalState_le_one {n t : ℕ} (A : NonAdaptiveQQA n t)
    (x : Fin n → Bool) : ‖A.finalState x‖ ≤ 1 := by
  rw [finalState_apply]
  set w : EuclideanSpace ℝ ((Fin t → Fin (2 * n)) × Fin A.d) :=
    diagTensorId (tensorDiagPow (oracleVec x) t) A.initState
  have h1 : ‖w‖ ≤ 1 := (ContinuousLinearMap.le_opNorm _ A.initState).trans
    (by nlinarith [norm_diagTensorId_tensorDiagPow_oracleVec_le_one (κ := Fin A.d) (k := t) x,
      A.norm_initState, norm_nonneg A.initState])
  exact (A.unitaryOp.le_opNorm w).trans (by nlinarith [A.norm_unitaryOp, h1, norm_nonneg w])

/-- Output amplitude $a_v(x) := \langle v, \psi_f(x) \rangle$ of a `NonAdaptiveQQA` along $v$. -/
def NonAdaptiveQQA.amplitude {n t : ℕ} (A : NonAdaptiveQQA n t)
    (v : EuclideanSpace ℝ ((Fin t → Fin (2 * n)) × Fin A.d)) (x : Fin n → Bool) : ℝ :=
  inner ℝ v (A.finalState x)
lemma NonAdaptiveQQA.amplitude_def {n t : ℕ} (A : NonAdaptiveQQA n t)
    (v : EuclideanSpace ℝ ((Fin t → Fin (2 * n)) × Fin A.d)) :
    A.amplitude v = fun x ↦ inner ℝ v (A.finalState x) := by rfl
@[simp, grind =] lemma NonAdaptiveQQA.amplitude_apply {n t : ℕ} (A : NonAdaptiveQQA n t)
    (v : EuclideanSpace ℝ ((Fin t → Fin (2 * n)) × Fin A.d)) (x : Fin n → Bool) :
    A.amplitude v x = inner ℝ v (A.finalState x) := by rfl

/-- Acceptance probability $\sum_{\omega \in \Omega_{\mathrm{acc}}} \langle e_\omega, \psi_f(x)
\rangle^2$ when measuring all registers in the computational basis and accepting on
`acceptOutcomes`. -/
def NonAdaptiveQQA.acceptProb {n t : ℕ} (A : NonAdaptiveQQA n t)
    (acceptOutcomes : Finset ((Fin t → Fin (2 * n)) × Fin A.d)) (x : Fin n → Bool) : ℝ :=
  ∑ ω ∈ acceptOutcomes, (A.amplitude (EuclideanSpace.single ω 1) x) ^ 2
lemma NonAdaptiveQQA.acceptProb_def {n t : ℕ} (A : NonAdaptiveQQA n t)
    (acceptOutcomes : Finset ((Fin t → Fin (2 * n)) × Fin A.d)) : A.acceptProb acceptOutcomes =
      fun x ↦ ∑ ω ∈ acceptOutcomes, (A.amplitude (EuclideanSpace.single ω 1) x) ^ 2 := by rfl
@[simp, grind =] lemma NonAdaptiveQQA.acceptProb_apply {n t : ℕ} (A : NonAdaptiveQQA n t)
    (acceptOutcomes : Finset ((Fin t → Fin (2 * n)) × Fin A.d)) (x : Fin n → Bool) :
    A.acceptProb acceptOutcomes x =
      ∑ ω ∈ acceptOutcomes, (A.amplitude (EuclideanSpace.single ω 1) x) ^ 2 := by rfl
lemma NonAdaptiveQQA.acceptProb_nonneg {n t : ℕ} (A : NonAdaptiveQQA n t)
    (acceptOutcomes : Finset ((Fin t → Fin (2 * n)) × Fin A.d)) (x : Fin n → Bool) :
    0 ≤ A.acceptProb acceptOutcomes x := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

lemma NonAdaptiveQQA.acceptProb_le_one {n t : ℕ} (A : NonAdaptiveQQA n t)
    (acceptOutcomes : Finset ((Fin t → Fin (2 * n)) × Fin A.d)) (x : Fin n → Bool) :
    A.acceptProb acceptOutcomes x ≤ 1 := by
  rw [acceptProb_apply]
  have hterm : ∀ ω : (Fin t → Fin (2 * n)) × Fin A.d,
      (A.amplitude (EuclideanSpace.single ω 1) x) ^ 2 = (A.finalState x ω) ^ 2 := fun ω ↦ by
    rw [amplitude_apply, EuclideanSpace.inner_single_left]; simp
  calc ∑ ω ∈ acceptOutcomes, (A.amplitude (EuclideanSpace.single ω 1) x) ^ 2
      = ∑ ω ∈ acceptOutcomes, (A.finalState x ω) ^ 2 := Finset.sum_congr rfl fun ω _ ↦ hterm ω
    _ ≤ ∑ ω : (Fin t → Fin (2 * n)) × Fin A.d, (A.finalState x ω) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
    _ = ‖A.finalState x‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq _).symm
    _ ≤ 1 := by nlinarith [A.norm_finalState_le_one x, norm_nonneg (A.finalState x)]

/-- Uniform fraction $\Pr_{x \sim \{-1, 1\}^\iota}[|f(x) - p(x)| \le \varepsilon]$ of inputs on
which $f$ approximates $p$ within additive error $\varepsilon$. -/
def approxFraction {ι : Type*} [Fintype ι] (f p : (ι → Bool) → ℝ) (ε : ℝ) : ℝ :=
  BooleanFunction.cubeExpect fun x ↦ by classical exact if |f x - p x| ≤ ε then 1 else 0
lemma approxFraction_def {ι : Type*} [Fintype ι] (f p : (ι → Bool) → ℝ) (ε : ℝ) :
    approxFraction f p ε =
      BooleanFunction.cubeExpect (fun x ↦ by classical exact if |f x - p x| ≤ ε then 1 else 0) :=
  by rfl
lemma approxFraction_nonneg {ι : Type*} [Fintype ι] (f p : (ι → Bool) → ℝ) (ε : ℝ) :
    0 ≤ approxFraction f p ε := by
  rw [approxFraction_def]; exact BooleanFunction.cubeExpect_nonneg fun _ ↦ by split_ifs <;> norm_num
lemma approxFraction_le_one {ι : Type*} [Fintype ι] (f p : (ι → Bool) → ℝ) (ε : ℝ) :
    approxFraction f p ε ≤ 1 := by
  rw [approxFraction_def, ← BooleanFunction.cubeExpect_const (ι := ι) 1]
  exact BooleanFunction.cubeExpect_mono fun _ ↦ by split_ifs <;> norm_num

/-- Markov bound translating an $L^2$ error guarantee $\mathbb{E}_x[(q(x) - p(x))^2] \le
\varepsilon^2 \delta$ into `1 - δ ≤ approxFraction q p ε`. -/
theorem one_sub_le_approxFraction_of_cubeExpect_sq_le {ι : Type*} [Fintype ι]
    {q p : (ι → Bool) → ℝ} {ε δ : ℝ} (hε : 0 < ε)
    (hl2 : BooleanFunction.cubeExpect (fun x ↦ (q x - p x) ^ 2) ≤ ε ^ 2 * δ) :
    1 - δ ≤ approxFraction q p ε := by
  classical
  have hpt : ∀ x : ι → Bool,
      ε ^ 2 * (1 - if |q x - p x| ≤ ε then (1 : ℝ) else 0) ≤ (q x - p x) ^ 2 := fun x ↦ by
    split_ifs with hle
    · simp [sq_nonneg]
    · have hsq : ε ^ 2 ≤ |q x - p x| ^ 2 :=
        sq_le_sq.mpr (by simpa [abs_of_pos hε] using (not_le.mp hle).le)
      rw [sq_abs] at hsq; linarith
  have hexp := (BooleanFunction.cubeExpect_mono hpt).trans hl2
  rw [BooleanFunction.cubeExpect_smul, BooleanFunction.cubeExpect_sub,
    BooleanFunction.cubeExpect_const] at hexp
  have happrox : approxFraction q p ε =
      BooleanFunction.cubeExpect (fun x ↦ if |q x - p x| ≤ ε then (1 : ℝ) else 0) := by
    rw [approxFraction_def]
  rw [← happrox] at hexp
  exact (mul_le_mul_iff_right₀ (sq_pos_of_pos hε)).mp (by linarith)

/-- Classical deterministic non-adaptive query algorithm inspecting `queriedCoords` in parallel
and applying `predict` to the observed bit-assignment. -/
structure NonAdaptiveDetQueryAlg (ι : Type*) (O : Type*) where
  /-- Fixed subset of input coordinates queried non-adaptively. -/
  queriedCoords : Finset ι
  /-- Output predictor as a function of the queried coordinate values. -/
  predict : (queriedCoords → Bool) → O

/-- Evaluation of a `NonAdaptiveDetQueryAlg` on input $x : \iota \to \mathrm{Bool}$. -/
def NonAdaptiveDetQueryAlg.eval {ι O : Type*} (A : NonAdaptiveDetQueryAlg ι O) (x : ι → Bool) :
    O := A.predict fun j ↦ x j.1
lemma NonAdaptiveDetQueryAlg.eval_def {ι O : Type*} (A : NonAdaptiveDetQueryAlg ι O) :
    A.eval = fun x : ι → Bool ↦ A.predict (fun j ↦ x j.1) := by rfl
@[grind =] lemma NonAdaptiveDetQueryAlg.eval_apply {ι O : Type*}
    (A : NonAdaptiveDetQueryAlg ι O) (x : ι → Bool) : A.eval x = A.predict (fun j ↦ x j.1) :=
  by rfl
@[simp, grind =] lemma NonAdaptiveDetQueryAlg.eval_mk {ι O : Type*} (J : Finset ι)
    (pred : (J → Bool) → O) (x : ι → Bool) :
    (NonAdaptiveDetQueryAlg.mk J pred).eval x = pred (fun j ↦ x j.1) := by rfl

/-- Number of input coordinates queried by a `NonAdaptiveDetQueryAlg`. -/
def NonAdaptiveDetQueryAlg.numQueries {ι O : Type*} (A : NonAdaptiveDetQueryAlg ι O) : ℕ :=
  A.queriedCoords.card
lemma NonAdaptiveDetQueryAlg.numQueries_def {ι O : Type*} (A : NonAdaptiveDetQueryAlg ι O) :
    A.numQueries = A.queriedCoords.card := by rfl
@[simp, grind =] lemma NonAdaptiveDetQueryAlg.numQueries_eq_card {ι O : Type*}
    (A : NonAdaptiveDetQueryAlg ι O) : A.numQueries = A.queriedCoords.card := by rfl

/-- Every real-valued `NonAdaptiveDetQueryAlg` computes a junta depending only on
`queriedCoords`. -/
theorem NonAdaptiveDetQueryAlg.dependsOnlyOn_eval {ι : Type*} (A : NonAdaptiveDetQueryAlg ι ℝ) :
    BooleanFunction.DependsOnlyOn A.queriedCoords A.eval := by
  rw [BooleanFunction.dependsOnlyOn_iff]
  intro x y hxy; rw [eval_apply, eval_apply]; congr 1; funext j; exact hxy j.1 j.2

/-- Canonical `NonAdaptiveDetQueryAlg` querying $J$ and evaluating $q$ by filling unqueried
coordinates with `false`. -/
def NonAdaptiveDetQueryAlg.ofJunta {ι O : Type*} (J : Finset ι) (q : (ι → Bool) → O) :
    NonAdaptiveDetQueryAlg ι O where
  queriedCoords := J
  predict y := q fun i ↦ by classical exact if hi : i ∈ J then y ⟨i, hi⟩ else false
lemma NonAdaptiveDetQueryAlg.ofJunta_def {ι O : Type*} (J : Finset ι) (q : (ι → Bool) → O) :
    ofJunta J q = ⟨J, fun y ↦ q fun i ↦ by
      classical exact if hi : i ∈ J then y ⟨i, hi⟩ else false⟩ := by rfl
@[simp, grind =] lemma NonAdaptiveDetQueryAlg.queriedCoords_ofJunta {ι O : Type*} (J : Finset ι)
    (q : (ι → Bool) → O) : (ofJunta J q).queriedCoords = J := by rfl
@[grind =] lemma NonAdaptiveDetQueryAlg.numQueries_ofJunta {ι O : Type*} (J : Finset ι)
    (q : (ι → Bool) → O) : (ofJunta J q).numQueries = J.card := by rfl

/-- When $q$ depends only on $J$, `ofJunta J q` evaluates identically to $q$ on every input. -/
@[grind =] theorem NonAdaptiveDetQueryAlg.eval_ofJunta {ι : Type*} {J : Finset ι}
    {q : (ι → Bool) → ℝ} (hq : BooleanFunction.DependsOnlyOn J q) (x : ι → Bool) :
    (ofJunta J q).eval x = q x := by
  rw [ofJunta_def, eval_mk]
  exact BooleanFunction.dependsOnlyOn_iff.mp hq fun i hi ↦ by simp [hi]

@[simp, grind =] lemma NonAdaptiveDetQueryAlg.eval_ofJunta_juntaProj {ι : Type*} [Fintype ι]
    (J : Finset ι) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    (ofJunta J (BooleanFunction.juntaProj J f)).eval x = BooleanFunction.juntaProj J f x :=
  eval_ofJunta (BooleanFunction.dependsOnlyOn_juntaProj J f) x

/-- Classical randomized non-adaptive query algorithm, represented as a finite probability
distribution over deterministic non-adaptive query algorithms. -/
structure NonAdaptiveRandQueryAlg (ι : Type*) (O : Type*) where
  /-- Number of random seeds in the finite support. -/
  numSeeds : ℕ
  /-- Nonemptiness of the seed space. -/
  numSeeds_pos : 0 < numSeeds
  /-- Probability weights assigned to each random seed. -/
  weights : Fin numSeeds → ℝ
  /-- Nonnegativity of all seed weights. -/
  weights_nonneg : ∀ s, 0 ≤ weights s
  /-- Normalization $\sum_s w_s = 1$ of the seed weights. -/
  sum_weights : ∑ s, weights s = 1
  /-- Deterministic non-adaptive algorithm executed under each seed. -/
  alg : Fin numSeeds → NonAdaptiveDetQueryAlg ι O

lemma NonAdaptiveRandQueryAlg.isProbVec_weights {ι O : Type*}
    (R : NonAdaptiveRandQueryAlg ι O) : QueryComplexity.IsProbVec R.weights :=
  QueryComplexity.isProbVec_iff.mpr ⟨R.weights_nonneg, R.sum_weights⟩

/-- Worst-case query bound requiring every deterministic branch of `R` to make at most $q$
non-adaptive queries. -/
def NonAdaptiveRandQueryAlg.HasQueryBound {ι O : Type*} (R : NonAdaptiveRandQueryAlg ι O)
    (q : ℕ) : Prop := ∀ s : Fin R.numSeeds, (R.alg s).numQueries ≤ q
lemma NonAdaptiveRandQueryAlg.hasQueryBound_def {ι O : Type*} (R : NonAdaptiveRandQueryAlg ι O)
    (q : ℕ) : R.HasQueryBound q = ∀ s : Fin R.numSeeds, (R.alg s).numQueries ≤ q := by rfl
@[simp, grind =] lemma NonAdaptiveRandQueryAlg.hasQueryBound_iff {ι O : Type*}
    {R : NonAdaptiveRandQueryAlg ι O} {q : ℕ} :
    R.HasQueryBound q ↔ ∀ s : Fin R.numSeeds, (R.alg s).numQueries ≤ q := by rfl

/-- Seed-weighted probability $\Pr_s[|A_s(x) - p(x)| \le \varepsilon]$ that a
`NonAdaptiveRandQueryAlg` approximates $p(x)$ within additive error $\varepsilon$ at input $x$. -/
def NonAdaptiveRandQueryAlg.approxProb {ι : Type*} (R : NonAdaptiveRandQueryAlg ι ℝ)
    (p : (ι → Bool) → ℝ) (ε : ℝ) (x : ι → Bool) : ℝ :=
  ∑ s : Fin R.numSeeds, by
    classical exact if |(R.alg s).eval x - p x| ≤ ε then R.weights s else 0
lemma NonAdaptiveRandQueryAlg.approxProb_def {ι : Type*} (R : NonAdaptiveRandQueryAlg ι ℝ)
    (p : (ι → Bool) → ℝ) (ε : ℝ) : R.approxProb p ε = fun x : ι → Bool ↦
      ∑ s : Fin R.numSeeds, by
        classical exact if |(R.alg s).eval x - p x| ≤ ε then R.weights s else 0 := by rfl
@[simp, grind =] lemma NonAdaptiveRandQueryAlg.approxProb_apply {ι : Type*}
    (R : NonAdaptiveRandQueryAlg ι ℝ) (p : (ι → Bool) → ℝ) (ε : ℝ) (x : ι → Bool) :
    R.approxProb p ε x = ∑ s : Fin R.numSeeds,
      (by classical exact if |(R.alg s).eval x - p x| ≤ ε then R.weights s else 0) := by rfl
lemma NonAdaptiveRandQueryAlg.approxProb_nonneg {ι : Type*} (R : NonAdaptiveRandQueryAlg ι ℝ)
    (p : (ι → Bool) → ℝ) (ε : ℝ) (x : ι → Bool) : 0 ≤ R.approxProb p ε x := by
  rw [approxProb_apply]
  exact Finset.sum_nonneg fun s _ ↦ by split_ifs <;> [exact R.weights_nonneg s; exact le_rfl]
lemma NonAdaptiveRandQueryAlg.approxProb_le_one {ι : Type*} (R : NonAdaptiveRandQueryAlg ι ℝ)
    (p : (ι → Bool) → ℝ) (ε : ℝ) (x : ι → Bool) : R.approxProb p ε x ≤ 1 := by
  rw [approxProb_apply, ← R.sum_weights]
  exact Finset.sum_le_sum fun s _ ↦ by split_ifs <;> [exact le_rfl; exact R.weights_nonneg s]
lemma NonAdaptiveRandQueryAlg.one_sub_approxProb_eq {ι : Type*} (R : NonAdaptiveRandQueryAlg ι ℝ)
    (p : (ι → Bool) → ℝ) (ε : ℝ) (x : ι → Bool) :
    1 - R.approxProb p ε x = ∑ s : Fin R.numSeeds,
      (by classical exact if ε < |(R.alg s).eval x - p x| then R.weights s else 0) := by
  rw [approxProb_apply, ← R.sum_weights, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  split_ifs with h₁ h₂ <;> linarith

end QueryModels

end Papers.arxiv_2609_05201

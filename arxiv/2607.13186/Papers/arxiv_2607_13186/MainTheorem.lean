module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Pak, Daniel Soskin, "Quantum
   determinants in polynomial time", arXiv:2607.13186 (v1), https://arxiv.org/abs/2607.13186v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_13186.CartierFoata
public import Papers.arxiv_2607_13186.DynamicProgramming
public import Papers.arxiv_2607_13186.MooreValiant

/-!
# Determinantal Equality, Main ABP Complexity Theorem, and Non-Vacuity Witnesses

This module combines the Cayley–Moore equality (`CayleyMoore`), the Moore–Valiant equality
(`MooreValiant`), and the cubic-size Mahajan–Vinay dynamic programming ABP (`DynamicProgramming`)
to establish the Determinantal Equality and Main Theorem
of `arXiv:2607.13186v1`, together with non-commuting intended-domain witnesses, free-algebra
separation results, and counterexamples to source-text
discrepancies under standard Lean axioms.

## Main declarations

- `determinantal_equality_of_isQRQMatrix`, `determinantal_equality_qrqGenMatrix`,
  `cdetQ_eq_vdetQ_of_isQRQMatrix`, `determinantal_equality_of_isSingleQRQMatrix`,
  `determinantal_equality_of_isRQMatrix`, `determinantal_equality_rqGenMatrix`,
  `permanental_equality_of_isARQMatrix`, `permanental_equality_arqGenMatrix`: Theorem 4.1,
  establishing $\mathrm{Cdet}_{\mathbf{q}} = \mathrm{Mdet}_{\mathbf{q}} =
  \mathrm{Vdet}_{\mathbf{q}}$, $\mathrm{Cdet} = \mathrm{Mdet} = \mathrm{Vdet}$, and
  $\mathrm{Cper} = \mathrm{Mper} = \mathrm{Vper}$.
- `valiantABP_computesInAlgebra_cdetQ`, `valiantABP_computesInAlgebra_cdetQ_qrq`,
  `valiantABP_constParam_computesInAlgebra_cdetSingle`,
  `valiantABP_oneParam_computesInAlgebra_cdet`, `valiantABP_oneParam_computesInAlgebra_cdet_rq`,
  `valiantABP_negOneParam_computesInAlgebra_cper`,
  `valiantABP_negOneParam_computesInAlgebra_cper_arq`, `main_theorem`, `main_theorem_rq`,
  `main_theorem_arq`: Main Theorem 1.1, yielding explicit $O(n^3)$-size
  algebraic branching programs computing $\mathrm{Cdet}_{\mathbf{q}}$, $\mathrm{Cdet}$, and
  $\mathrm{Cper}$ on $\mathbf{q}$-RQ, RQ, and ARQ matrices.
- `exists_noncomm_rqMatrix_fin2`, `exists_noncomm_qrqMatrix_fin2`,
  `exists_noncomm_arqMatrix_fin2`: non-commuting $2 \times 2$ matrix witnesses confirming
  intended-domain non-vacuity.
- `cdet_eq_mdet_fin2`, `mdet_eq_vdet_fin2`, `cdet_freeGenMatrix_ne_mdet_fin3`,
  `mdet_freeGenMatrix_ne_vdet_fin3`, `mdetQ_cfGenMatrix_ne_vdetQ_fin3`: free-algebra identity at
  $n = 2$, strict separation at $n = 3$, and the counterexample to the literal
  $\mathcal{A}_3^{\mathrm{cf}}$ symbol in `\label{t:clow-cf-qij}`.

## Source correspondence

Formalizes `arXiv:2607.13186v1` (`main.tex`):
- Subsection `ss:intro-results` (`main.tex:1086-1122`): Main Theorem `t:main` (`main_theorem`,
  `main_theorem_rq`, `main_theorem_arq`) and Remark `rem:matrices` (`exists_noncomm_rqMatrix_fin2`).
- Subsection `ss:outline-det` (`main.tex:1733-1769`): Theorem `t:det-eq` (`eq:thm-bq-det`,
  `eq:thm-det`, `eq:thm-per`: `determinantal_equality_of_isQRQMatrix`,
  `determinantal_equality_of_isRQMatrix`, `permanental_equality_of_isARQMatrix`) and free-algebra
  separation (`cdet_freeGenMatrix_ne_mdet_fin3`, `mdet_freeGenMatrix_ne_vdet_fin3`).

## Formalization Notes

- In `arXiv:2607.13186v1` (`\label{ss:outline-det}`, `main.tex:1759-1763`), the prose remarks that
  $\mathrm{Cdet}(A) = \mathrm{Mdet}(A)$ and $\mathrm{Mdet}(A) = \mathrm{Vdet}(A)$ fail in
  $\mathcal{F}_n$ for $n \ge 2$. In fact both equalities hold identically for all $2 \times 2$
  matrices over any ring (`cdet_eq_mdet_fin2`, `mdet_eq_vdet_fin2`) because $\mathcal{C}_2 =
  \mathcal{S}_2$ has only the two cycle decompositions $(1)(2)$ and $(1\ 2)$; separation begins at
  $n = 3$ (`cdet_freeGenMatrix_ne_mdet_fin3`, `mdet_freeGenMatrix_ne_vdet_fin3`).
- In `arXiv:2607.13186v1` (`\label{t:clow-cf-qij}`, `main.tex:2217`), the printed symbol
  $\mathcal{A}_n^{\mathrm{cf}}$ conflicts with the accompanying phrase "$\mathbf{q}$-CF matrix";
  `mdetQ_cfGenMatrix_ne_vdetQ_fin3` confirms that $\mathrm{Mdet}_{\mathbf{q}} \ne
  \mathrm{Vdet}_{\mathbf{q}}$ in $\mathcal{A}_3^{\mathrm{cf}}$ at $q = 2$.
-/

public section

universe u v

namespace Papers.arxiv_2607_13186

open Computability

/-! ### Determinantal Equality (Theorem 4.1 `\label{t:det-eq}`) -/

section DeterminantalEquality

variable {𝕜 A : Type*} [Field 𝕜] [Ring A] [Algebra 𝕜 A]

/-- Multiparameter Determinantal Equality: for any $\mathbf{q}$-RQ matrix `M` over a `𝕜`-algebra
`A` with everywhere-nonzero `q`,
$\mathrm{Cdet}_{\mathbf{q}}(M) = \mathrm{Mdet}_{\mathbf{q}}(M) = \mathrm{Vdet}_{\mathbf{q}}(M)$. -/
theorem determinantal_equality_of_isQRQMatrix {n : ℕ} {q : StrictPair n → 𝕜}
    {M : Matrix (Fin n) (Fin n) A} (hM : IsQRQMatrix q M) (hq : NonzeroParam q) :
    cdetQ q M = mdetQ q M ∧ mdetQ q M = vdetQ q M :=
  ⟨cdetQ_eq_mdetQ_of_isQRQMatrix hM hq, mdetQ_eq_vdetQ_of_isQRQMatrix hM hq⟩

/-- Direct Cayley–Valiant equality $\mathrm{Cdet}_{\mathbf{q}}(M) = \mathrm{Vdet}_{\mathbf{q}}(M)$
for any $\mathbf{q}$-RQ matrix `M` with everywhere-nonzero `q`. -/
theorem cdetQ_eq_vdetQ_of_isQRQMatrix {n : ℕ} {q : StrictPair n → 𝕜}
    {M : Matrix (Fin n) (Fin n) A} (hM : IsQRQMatrix q M) (hq : NonzeroParam q) :
    cdetQ q M = vdetQ q M :=
  (cdetQ_eq_mdetQ_of_isQRQMatrix hM hq).trans (mdetQ_eq_vdetQ_of_isQRQMatrix hM hq)

/-- Single-parameter Determinantal Equality: for `q ≠ 0` and any $q$-RQ matrix `M`,
$\mathrm{Cdet}_q(M) = \mathrm{Mdet}_q(M) = \mathrm{Vdet}_q(M)$. -/
theorem determinantal_equality_of_isSingleQRQMatrix {n : ℕ} {q : 𝕜}
    {M : Matrix (Fin n) (Fin n) A} (hM : IsSingleQRQMatrix q M) (hq : q ≠ 0) :
    cdetSingle q M = mdetSingle q M ∧ mdetSingle q M = vdetSingle q M :=
  ⟨cdetSingle_eq_mdetSingle_of_isSingleQRQMatrix hM hq,
    mdetSingle_eq_vdetSingle_of_isSingleQRQMatrix hM hq⟩

/-- Direct single-parameter Cayley–Valiant equality $\mathrm{Cdet}_q(M) = \mathrm{Vdet}_q(M)$ for
`q ≠ 0` and any $q$-RQ matrix `M`. -/
theorem cdetSingle_eq_vdetSingle_of_isSingleQRQMatrix {n : ℕ} {q : 𝕜}
    {M : Matrix (Fin n) (Fin n) A} (hM : IsSingleQRQMatrix q M) (hq : q ≠ 0) :
    cdetSingle q M = vdetSingle q M :=
  (cdetSingle_eq_mdetSingle_of_isSingleQRQMatrix hM hq).trans
    (mdetSingle_eq_vdetSingle_of_isSingleQRQMatrix hM hq)

end DeterminantalEquality

/-- Universal multiparameter Determinantal Equality in `QRQAlgebra 𝕜 n q`. -/
theorem determinantal_equality_qrqGenMatrix (𝕜 : Type*) [Field 𝕜] {n : ℕ}
    {q : StrictPair n → 𝕜} (hq : NonzeroParam q) :
    cdetQ q (qrqGenMatrix 𝕜 n q) = mdetQ q (qrqGenMatrix 𝕜 n q) ∧
      mdetQ q (qrqGenMatrix 𝕜 n q) = vdetQ q (qrqGenMatrix 𝕜 n q) :=
  determinantal_equality_of_isQRQMatrix (isQRQMatrix_qrqGenMatrix 𝕜 n q) hq

/-- Universal Cayley–Valiant equality in `QRQAlgebra 𝕜 n q`. -/
theorem cdetQ_eq_vdetQ_qrqGenMatrix (𝕜 : Type*) [Field 𝕜] {n : ℕ} {q : StrictPair n → 𝕜}
    (hq : NonzeroParam q) :
    cdetQ q (qrqGenMatrix 𝕜 n q) = vdetQ q (qrqGenMatrix 𝕜 n q) :=
  cdetQ_eq_vdetQ_of_isQRQMatrix (isQRQMatrix_qrqGenMatrix 𝕜 n q) hq

section RingDeterminantalEquality

variable {A : Type*} [Ring A]

/-- Determinantal Equality for right-quantum (RQ) matrices over an arbitrary ring `A`:
$\mathrm{Cdet}(M) = \mathrm{Mdet}(M) = \mathrm{Vdet}(M)$. -/
theorem determinantal_equality_of_isRQMatrix {n : ℕ} {M : Matrix (Fin n) (Fin n) A}
    (hM : IsRQMatrix M) :
    cdet M = mdet M ∧ mdet M = vdet M :=
  ⟨cdet_eq_mdet_of_isRQMatrix hM, mdet_eq_vdet_of_isRQMatrix hM⟩

/-- Direct Cayley–Valiant equality $\mathrm{Cdet}(M) = \mathrm{Vdet}(M)$ for any RQ matrix `M`
over an arbitrary ring `A`. -/
theorem cdet_eq_vdet_of_isRQMatrix {n : ℕ} {M : Matrix (Fin n) (Fin n) A} (hM : IsRQMatrix M) :
    cdet M = vdet M :=
  (cdet_eq_mdet_of_isRQMatrix hM).trans (mdet_eq_vdet_of_isRQMatrix hM)

/-- Permanental Equality for antisymmetric right-quantum (ARQ) matrices over an arbitrary ring `A`:
$\mathrm{Cper}(M) = \mathrm{Mper}(M) = \mathrm{Vper}(M)$. -/
theorem permanental_equality_of_isARQMatrix {n : ℕ} {M : Matrix (Fin n) (Fin n) A}
    (hM : IsARQMatrix M) :
    cper M = mper M ∧ mper M = vper M :=
  ⟨cper_eq_mper_of_isARQMatrix hM, mper_eq_vper_of_isARQMatrix hM⟩

/-- Direct Cayley–Valiant permanental equality $\mathrm{Cper}(M) = \mathrm{Vper}(M)$ for any ARQ
matrix `M` over an arbitrary ring `A`. -/
theorem cper_eq_vper_of_isARQMatrix {n : ℕ} {M : Matrix (Fin n) (Fin n) A} (hM : IsARQMatrix M) :
    cper M = vper M :=
  (cper_eq_mper_of_isARQMatrix hM).trans (mper_eq_vper_of_isARQMatrix hM)

end RingDeterminantalEquality

/-- Universal Determinantal Equality in `RQAlgebra 𝕜 n` over any commutative ring `𝕜`. -/
theorem determinantal_equality_rqGenMatrix (𝕜 : Type*) [CommRing 𝕜] (n : ℕ) :
    cdet (rqGenMatrix 𝕜 n) = mdet (rqGenMatrix 𝕜 n) ∧
      mdet (rqGenMatrix 𝕜 n) = vdet (rqGenMatrix 𝕜 n) :=
  determinantal_equality_of_isRQMatrix (isRQMatrix_rqGenMatrix 𝕜 n)

/-- Universal Cayley–Valiant equality in `RQAlgebra 𝕜 n`. -/
theorem cdet_eq_vdet_rqGenMatrix (𝕜 : Type*) [CommRing 𝕜] (n : ℕ) :
    cdet (rqGenMatrix 𝕜 n) = vdet (rqGenMatrix 𝕜 n) :=
  cdet_eq_vdet_of_isRQMatrix (isRQMatrix_rqGenMatrix 𝕜 n)

/-- Universal Permanental Equality in `ARQAlgebra 𝕜 n` over any commutative ring `𝕜`. -/
theorem permanental_equality_arqGenMatrix (𝕜 : Type*) [CommRing 𝕜] (n : ℕ) :
    cper (arqGenMatrix 𝕜 n) = mper (arqGenMatrix 𝕜 n) ∧
      mper (arqGenMatrix 𝕜 n) = vper (arqGenMatrix 𝕜 n) :=
  permanental_equality_of_isARQMatrix (isARQMatrix_arqGenMatrix 𝕜 n)

/-- Universal Cayley–Valiant permanental equality in `ARQAlgebra 𝕜 n`. -/
theorem cper_eq_vper_arqGenMatrix (𝕜 : Type*) [CommRing 𝕜] (n : ℕ) :
    cper (arqGenMatrix 𝕜 n) = vper (arqGenMatrix 𝕜 n) :=
  cper_eq_vper_of_isARQMatrix (isARQMatrix_arqGenMatrix 𝕜 n)

/-! ### Main Theorem (Theorem 1.1 `\label{t:main}`) -/

section MainTheoremAlgebra

variable {𝕜 A : Type*} [Field 𝕜] [Ring A] [Algebra 𝕜 A]

/-- The cubic-size dynamic programming ABP `valiantABP 𝕜 n q` computes `cdetQ q M` for every
$\mathbf{q}$-RQ matrix `M` over any `𝕜`-algebra `A` when `q` is everywhere nonzero. -/
theorem valiantABP_computesInAlgebra_cdetQ {n : ℕ} {q : StrictPair n → 𝕜}
    {M : Matrix (Fin n) (Fin n) A} (hM : IsQRQMatrix q M) (hq : NonzeroParam q) :
    (valiantABP 𝕜 n q).ComputesInAlgebra (fun p ↦ M p.1 p.2) (cdetQ q M) := by
  rw [cdetQ_eq_vdetQ_of_isQRQMatrix hM hq]
  exact valiantABP_computesInAlgebra hq M

/-- For `q ≠ 0` and any single-parameter $q$-RQ matrix `M`, `valiantABP 𝕜 n (constParam n q)`
computes `cdetSingle q M`. -/
theorem valiantABP_constParam_computesInAlgebra_cdetSingle {n : ℕ} {q : 𝕜}
    {M : Matrix (Fin n) (Fin n) A} (hM : IsSingleQRQMatrix q M) (hq : q ≠ 0) :
    (valiantABP 𝕜 n (constParam n q)).ComputesInAlgebra (fun p ↦ M p.1 p.2) (cdetSingle q M) := by
  rw [← cdetQ_constParam]
  exact valiantABP_computesInAlgebra_cdetQ ((isQRQMatrix_constParam_iff q M).mpr hM)
    (nonzeroParam_constParam n hq)

/-- At `q = oneParam n`, `valiantABP` computes the Cayley determinant `cdet M` of every RQ matrix
`M` over any `𝕜`-algebra `A`. -/
theorem valiantABP_oneParam_computesInAlgebra_cdet {n : ℕ} {M : Matrix (Fin n) (Fin n) A}
    (hM : IsRQMatrix M) :
    (valiantABP 𝕜 n (oneParam n)).ComputesInAlgebra (fun p ↦ M p.1 p.2) (cdet M) := by
  rw [cdet_eq_vdet_of_isRQMatrix hM]
  exact valiantABP_oneParam_computesInAlgebra M

/-- At `q = negOneParam n`, `valiantABP` computes the Cayley permanent `cper M` of every ARQ matrix
`M` over any `𝕜`-algebra `A`. -/
theorem valiantABP_negOneParam_computesInAlgebra_cper {n : ℕ} {M : Matrix (Fin n) (Fin n) A}
    (hM : IsARQMatrix M) :
    (valiantABP 𝕜 n (negOneParam n)).ComputesInAlgebra (fun p ↦ M p.1 p.2) (cper M) := by
  rw [cper_eq_vper_of_isARQMatrix hM]
  exact valiantABP_negOneParam_computesInAlgebra M

end MainTheoremAlgebra

section MainTheoremUniversal

/-- In the universal algebra `QRQAlgebra 𝕜 n q`, `valiantABP 𝕜 n q` computes
`cdetQ q (qrqGenMatrix 𝕜 n q)`. -/
theorem valiantABP_computesInAlgebra_cdetQ_qrq (𝕜 : Type*) [Field 𝕜] {n : ℕ}
    {q : StrictPair n → 𝕜} (hq : NonzeroParam q) :
    (valiantABP 𝕜 n q).ComputesInAlgebra
      (fun p ↦ qrqGenMatrix 𝕜 n q p.1 p.2) (cdetQ q (qrqGenMatrix 𝕜 n q)) :=
  valiantABP_computesInAlgebra_cdetQ (isQRQMatrix_qrqGenMatrix 𝕜 n q) hq

/-- In the universal algebra `RQAlgebra 𝕜 n`, `valiantABP 𝕜 n (oneParam n)` computes
`cdet (rqGenMatrix 𝕜 n)`. -/
theorem valiantABP_oneParam_computesInAlgebra_cdet_rq (𝕜 : Type*) [Field 𝕜] (n : ℕ) :
    (valiantABP 𝕜 n (oneParam n)).ComputesInAlgebra
      (fun p ↦ rqGenMatrix 𝕜 n p.1 p.2) (cdet (rqGenMatrix 𝕜 n)) :=
  valiantABP_oneParam_computesInAlgebra_cdet (isRQMatrix_rqGenMatrix 𝕜 n)

/-- In the universal algebra `ARQAlgebra 𝕜 n`, `valiantABP 𝕜 n (negOneParam n)` computes
`cper (arqGenMatrix 𝕜 n)`. -/
theorem valiantABP_negOneParam_computesInAlgebra_cper_arq (𝕜 : Type*) [Field 𝕜] (n : ℕ) :
    (valiantABP 𝕜 n (negOneParam n)).ComputesInAlgebra
      (fun p ↦ arqGenMatrix 𝕜 n p.1 p.2) (cper (arqGenMatrix 𝕜 n)) :=
  valiantABP_negOneParam_computesInAlgebra_cper (isARQMatrix_arqGenMatrix 𝕜 n)

/-- Main theorem (multiparameter $\mathbf{q}$-RQ case): for every field `𝕜`, size `n`, and
everywhere-nonzero parameter array `q`, there exists a homogeneous degree-`n` algebraic branching
program `P` of cubic size (`≤ n ^ 3 + 1`, `≤ 2 * n ^ 3` for `1 ≤ n`, and `≤ n ^ 3` for `2 ≤ n`)
computing `cdetQ q M` for every $\mathbf{q}$-RQ matrix `M` over every `𝕜`-algebra `A`. -/
theorem main_theorem {𝕜 : Type u} [Field 𝕜] {n : ℕ} {q : StrictPair n → 𝕜}
    (hq : NonzeroParam q) :
    ∃ P : AlgebraicBranchingProgram.{u, 0, 0} 𝕜 (Fin n × Fin n) n,
      P.size ≤ n ^ 3 + 1 ∧ (1 ≤ n → P.size ≤ 2 * n ^ 3) ∧ (2 ≤ n → P.size ≤ n ^ 3) ∧
      ∀ {A : Type v} [Ring A] [Algebra 𝕜 A] (M : Matrix (Fin n) (Fin n) A),
        IsQRQMatrix q M → P.ComputesInAlgebra (fun p ↦ M p.1 p.2) (cdetQ q M) :=
  ⟨valiantABP 𝕜 n q, size_valiantABP_le_succ 𝕜 n q, fun hn ↦ size_valiantABP_le 𝕜 hn q,
    fun hn ↦ size_valiantABP_le_cube 𝕜 hn q,
    fun _ hM ↦ valiantABP_computesInAlgebra_cdetQ hM hq⟩

/-- Main theorem specialization for right-quantum (RQ) matrices: there exists a cubic-size
homogeneous degree-`n` algebraic branching program computing `cdet M` for every RQ matrix `M` over
every `𝕜`-algebra `A`. -/
theorem main_theorem_rq (𝕜 : Type u) [Field 𝕜] (n : ℕ) :
    ∃ P : AlgebraicBranchingProgram.{u, 0, 0} 𝕜 (Fin n × Fin n) n,
      P.size ≤ n ^ 3 + 1 ∧ (1 ≤ n → P.size ≤ 2 * n ^ 3) ∧ (2 ≤ n → P.size ≤ n ^ 3) ∧
      ∀ {A : Type v} [Ring A] [Algebra 𝕜 A] (M : Matrix (Fin n) (Fin n) A),
        IsRQMatrix M → P.ComputesInAlgebra (fun p ↦ M p.1 p.2) (cdet M) :=
  ⟨valiantABP 𝕜 n (oneParam n), size_valiantABP_le_succ 𝕜 n (oneParam n),
    fun hn ↦ size_valiantABP_le 𝕜 hn (oneParam n),
    fun hn ↦ size_valiantABP_le_cube 𝕜 hn (oneParam n),
    fun _ hM ↦ valiantABP_oneParam_computesInAlgebra_cdet hM⟩

/-- Main theorem specialization for antisymmetric right-quantum (ARQ) matrices: there exists a
cubic-size homogeneous degree-`n` algebraic branching program computing `cper M` for every ARQ
matrix `M` over every `𝕜`-algebra `A`. -/
theorem main_theorem_arq (𝕜 : Type u) [Field 𝕜] (n : ℕ) :
    ∃ P : AlgebraicBranchingProgram.{u, 0, 0} 𝕜 (Fin n × Fin n) n,
      P.size ≤ n ^ 3 + 1 ∧ (1 ≤ n → P.size ≤ 2 * n ^ 3) ∧ (2 ≤ n → P.size ≤ n ^ 3) ∧
      ∀ {A : Type v} [Ring A] [Algebra 𝕜 A] (M : Matrix (Fin n) (Fin n) A),
        IsARQMatrix M → P.ComputesInAlgebra (fun p ↦ M p.1 p.2) (cper M) :=
  ⟨valiantABP 𝕜 n (negOneParam n), size_valiantABP_le_succ 𝕜 n (negOneParam n),
    fun hn ↦ size_valiantABP_le 𝕜 hn (negOneParam n),
    fun hn ↦ size_valiantABP_le_cube 𝕜 hn (negOneParam n),
    fun _ hM ↦ valiantABP_negOneParam_computesInAlgebra_cper hM⟩

end MainTheoremUniversal

/-! ### Non-vacuity witnesses and free-algebra / CF separation results -/

section WitnessesAndSeparations

private def matE00 : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.of fun u v ↦ if u = 0 ∧ v = 0 then 1 else 0
private def matE11 : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.of fun u v ↦ if u = 1 ∧ v = 1 then 1 else 0
private def matE01 : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.of fun u v ↦ if u = 0 ∧ v = 1 then 1 else 0
private def matPauliX : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.of fun u v ↦ if u ≠ v then 1 else 0
private def matDiag2 : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.of fun u v ↦ if u = 0 ∧ v = 0 then 2 else if u = 1 ∧ v = 1 then 1 else 0
private def matDiagNeg1 : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.of fun u v ↦ if u = 0 ∧ v = 0 then -1 else if u = 1 ∧ v = 1 then 1 else 0

private theorem cdet_fin2_eq {A : Type*} [Ring A] (M : Matrix (Fin 2) (Fin 2) A) :
    cdet M = M 0 0 * M 1 1 - M 0 1 * M 1 0 := by
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
    ext σ; fin_cases σ <;> decide
  rw [cdet_def, huniv, Finset.sum_pair (by decide : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1),
    (by decide : List.finRange 2 = [0, 1]), Equiv.Perm.sign_one,
    Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
  simp [sub_eq_add_neg]

private theorem cper_fin2_eq {A : Type*} [Semiring A] (M : Matrix (Fin 2) (Fin 2) A) :
    cper M = M 0 0 * M 1 1 + M 0 1 * M 1 0 := by
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
    ext σ; fin_cases σ <;> decide
  rw [cper_def, huniv, Finset.sum_pair (by decide : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1),
    (by decide : List.finRange 2 = [0, 1])]
  simp

private theorem cdetQ_const2_fin2_eq {A : Type*} [Ring A] [Algebra ℚ A]
    (M : Matrix (Fin 2) (Fin 2) A) :
    cdetQ (constParam 2 (2 : ℚ)) M = M 0 0 * M 1 1 - ((2 : ℚ)⁻¹ • (M 0 1 * M 1 0)) := by
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
    ext σ; fin_cases σ <;> decide
  have h1 : bqInvProd (constParam 2 (2 : ℚ)) (List.ofFn (1 : Equiv.Perm (Fin 2))) = 1 := by
    rw [show List.ofFn (1 : Equiv.Perm (Fin 2)) = [(0 : Fin 2), 1] by decide,
      bqInvProd_cons, bqInvProd_cons, bqInvProd_nil]
    simp
  have h2 : bqInvProd (constParam 2 (2 : ℚ)) (List.ofFn (Equiv.swap (0 : Fin 2) 1)) = 2 := by
    rw [show List.ofFn (Equiv.swap (0 : Fin 2) 1) = [(1 : Fin 2), 0] by decide,
      bqInvProd_cons, bqInvProd_cons, bqInvProd_nil]
    simp
  rw [cdetQ_def, huniv, Finset.sum_pair (by decide : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1),
    (by decide : List.finRange 2 = [0, 1]), Equiv.Perm.sign_one,
    Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1), h1, h2]
  simp [sub_eq_add_neg]

/-- Non-vacuity witness: there exists a $2 \times 2$ matrix `M` with non-commuting $2 \times 2$
rational matrix entries that is right-quantum, not Cartier–Foata, has nonzero Cayley determinant,
and is computed by `valiantABP ℚ 2 (oneParam 2)`. -/
theorem exists_noncomm_rqMatrix_fin2 :
    ∃ M : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) ℚ),
      IsRQMatrix M ∧ ¬ IsCFMatrix M ∧ M 0 0 * M 1 1 ≠ M 1 1 * M 0 0 ∧ cdet M ≠ 0 ∧
      (valiantABP ℚ 2 (oneParam 2)).ComputesInAlgebra (fun p ↦ M p.1 p.2) (cdet M) := by
  let M : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) ℚ) := Matrix.of fun c r ↦
    if c = 0 then (if r = 0 then matE00 else matE11)
    else (if r = 0 then -matPauliX else matPauliX)
  have hRQ : IsRQMatrix M := by
    rw [isRQMatrix_def]
    refine ⟨fun k i j hij ↦ ?_, fun k ℓ i j hij hkℓ ↦ ?_⟩
    · fin_cases k <;> fin_cases i <;> fin_cases j <;> dsimp at *
      all_goals try exact absurd hij (by decide)
      all_goals ext u v; fin_cases u <;> fin_cases v <;>
        simp [M, matE00, matE11, matPauliX, Matrix.mul_apply]
    · fin_cases k <;> fin_cases ℓ <;> fin_cases i <;> fin_cases j <;> dsimp at *
      all_goals try exact absurd hij (by decide)
      all_goals try exact absurd hkℓ (by decide)
      ext u v; fin_cases u <;> fin_cases v <;>
        simp [M, matE00, matE11, matPauliX, Matrix.mul_apply]
  have hnc : M 0 0 * M 1 1 ≠ M 1 1 * M 0 0 := by
    intro h
    have h01 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℚ ↦ X 0 1) h
    simp [M, matE00, matPauliX, Matrix.mul_apply] at h01
  have hnotCF : ¬ IsCFMatrix M := by
    intro hCF
    rw [isCFMatrix_def] at hCF
    exact hnc (hCF 0 1 0 1 (by decide)).symm
  have hdet : cdet M ≠ 0 := by
    intro h0
    rw [cdet_fin2_eq] at h0
    have h01 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℚ ↦ X 0 1) h0
    simp [M, matE00, matE11, matPauliX, Matrix.mul_apply] at h01
  exact ⟨M, hRQ, hnotCF, hnc, hdet, valiantABP_oneParam_computesInAlgebra_cdet hRQ⟩

/-- Non-vacuity witness for multiparameter $\mathbf{q}$-RQ matrices: at `q = constParam 2 2`, there
exists a $2 \times 2$ matrix `M` with non-commuting $2 \times 2$ rational matrix entries satisfying
`IsQRQMatrix`, nonzero `cdetQ`, and `valiantABP` evaluation. -/
theorem exists_noncomm_qrqMatrix_fin2 :
    ∃ M : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) ℚ),
      IsQRQMatrix (constParam 2 (2 : ℚ)) M ∧ M 0 0 * M 0 1 ≠ M 0 1 * M 0 0 ∧
      cdetQ (constParam 2 (2 : ℚ)) M ≠ 0 ∧
      (valiantABP ℚ 2 (constParam 2 (2 : ℚ))).ComputesInAlgebra
        (fun p ↦ M p.1 p.2) (cdetQ (constParam 2 (2 : ℚ)) M) := by
  let M : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) ℚ) := Matrix.of fun c r ↦
    if c = 0 then (if r = 0 then matE01 else matDiag2)
    else (if r = 0 then 0 else (1 : Matrix (Fin 2) (Fin 2) ℚ))
  have hQRQ : IsQRQMatrix (constParam 2 (2 : ℚ)) M := by
    rw [isQRQMatrix_def]
    refine ⟨fun k i j hij ↦ ?_, fun k ℓ i j hij hkℓ ↦ ?_⟩
    · fin_cases k <;> fin_cases i <;> fin_cases j <;> dsimp at *
      all_goals try exact absurd hij (by decide)
      all_goals ext u v; fin_cases u <;> fin_cases v <;>
        simp [M, matE01, matDiag2, Matrix.mul_apply]
    · fin_cases k <;> fin_cases ℓ <;> fin_cases i <;> fin_cases j <;> dsimp at *
      all_goals try exact absurd hij (by decide)
      all_goals try exact absurd hkℓ (by decide)
      ext u v; fin_cases u <;> fin_cases v <;> simp [M, matE01, matDiag2]
  have hnc : M 0 0 * M 0 1 ≠ M 0 1 * M 0 0 := by
    intro h
    have h01 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℚ ↦ X 0 1) h
    simp [M, matE01, matDiag2, Matrix.mul_apply] at h01
  have hdet : cdetQ (constParam 2 (2 : ℚ)) M ≠ 0 := by
    intro h0
    rw [cdetQ_const2_fin2_eq] at h0
    have h01 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℚ ↦ X 0 1) h0
    simp [M, matE01, matDiag2] at h01
  exact ⟨M, hQRQ, hnc, hdet,
    valiantABP_computesInAlgebra_cdetQ hQRQ (nonzeroParam_constParam 2 (by norm_num))⟩

/-- Non-vacuity witness for antisymmetric right-quantum (ARQ) matrices: there exists a $2 \times 2$
matrix `M` with non-commuting $2 \times 2$ rational matrix entries satisfying `IsARQMatrix`,
nonzero `cper`, and `valiantABP` evaluation at `negOneParam 2`. -/
theorem exists_noncomm_arqMatrix_fin2 :
    ∃ M : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) ℚ),
      IsARQMatrix M ∧ M 0 0 * M 0 1 ≠ M 0 1 * M 0 0 ∧ cper M ≠ 0 ∧
      (valiantABP ℚ 2 (negOneParam 2)).ComputesInAlgebra (fun p ↦ M p.1 p.2) (cper M) := by
  let M : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) ℚ) := Matrix.of fun c r ↦
    if c = 0 then (if r = 0 then matE01 else matDiagNeg1)
    else (if r = 0 then 0 else (1 : Matrix (Fin 2) (Fin 2) ℚ))
  have hARQ : IsARQMatrix M := by
    rw [isARQMatrix_def]
    refine ⟨fun k i j hij ↦ ?_, fun k ℓ i j hij hkℓ ↦ ?_⟩
    · fin_cases k <;> fin_cases i <;> fin_cases j <;> dsimp at *
      all_goals try exact absurd hij (by decide)
      all_goals ext u v; fin_cases u <;> fin_cases v <;>
        simp [M, matE01, matDiagNeg1, Matrix.mul_apply]
    · fin_cases k <;> fin_cases ℓ <;> fin_cases i <;> fin_cases j <;> dsimp at *
      all_goals try exact absurd hij (by decide)
      all_goals try exact absurd hkℓ (by decide)
      ext u v; fin_cases u <;> fin_cases v <;> simp [M, matE01, matDiagNeg1]
  have hnc : M 0 0 * M 0 1 ≠ M 0 1 * M 0 0 := by
    intro h
    have h01 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℚ ↦ X 0 1) h
    simp [M, matE01, matDiagNeg1, Matrix.mul_apply] at h01
    norm_num at h01
  have hper : cper M ≠ 0 := by
    intro h0
    rw [cper_fin2_eq] at h0
    have h01 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℚ ↦ X 0 1) h0
    simp [M, matE01, matDiagNeg1] at h01
  exact ⟨M, hARQ, hnc, hper, valiantABP_negOneParam_computesInAlgebra_cper hARQ⟩

private def fin2Clow0 : Clow 2 := ⟨[0], by decide, fun _ hx ↦ by simp at hx⟩
private def fin2Clow1 : Clow 2 := ⟨[1], by decide, fun _ hx ↦ by simp at hx⟩
private def fin2Clow01 : Clow 2 :=
  ⟨[0, 1], by decide, fun x hx ↦ by
    simp only [List.tail_cons, List.mem_singleton] at hx; subst hx; decide⟩

private def fin2SeqId : ClowSeqN 2 :=
  ⟨⟨[fin2Clow0, fin2Clow1], by simp [Clow.head_def, fin2Clow0, fin2Clow1]⟩,
    by simp [ClowSeq.totalLen_def, Clow.len_def, fin2Clow0, fin2Clow1]⟩

private def fin2SeqSwap : ClowSeqN 2 :=
  ⟨⟨[fin2Clow01], by simp [fin2Clow01]⟩, by simp [ClowSeq.totalLen_def, Clow.len_def, fin2Clow01]⟩

private theorem clowSeqN_fin2_cases (C : ClowSeqN 2) : C = fin2SeqId ∨ C = fin2SeqSwap := by
  rcases hcs : C.1.clows with _ | ⟨c₁, cs⟩
  · have htot := C.2; rw [ClowSeq.totalLen_def, hcs] at htot; simp at htot
  · rcases cs with _ | ⟨c₂, cs'⟩
    · right
      apply Subtype.ext; apply ClowSeq.ext; rw [hcs]
      have htot := C.2; rw [ClowSeq.totalLen_def, hcs] at htot
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        Clow.len_def] at htot
      rcases hv : c₁.verts with _ | ⟨x, _ | ⟨y, _ | ⟨_, _⟩⟩⟩
      · simp [hv] at htot
      · simp [hv] at htot
      · have hlt : x < y := by
          have := c₁.head_lt_tail y (by simp [hv]); simpa [hv] using this
        have hx : x = 0 := Fin.ext (by have := Fin.lt_def.mp hlt; omega)
        have hy : y = 1 := Fin.ext (by have := Fin.lt_def.mp hlt; omega)
        exact congrArg (· :: []) (Clow.ext (by simp [hv, hx, hy, fin2Clow01]))
      · simp [hv] at htot
    · rcases cs' with _ | ⟨c₃, _⟩
      · left
        apply Subtype.ext; apply ClowSeq.ext; rw [hcs]
        have htot := C.2; rw [ClowSeq.totalLen_def, hcs] at htot
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          Clow.len_def] at htot
        have hc1 : c₁.verts.length = 1 := by
          have := c₁.len_pos; have := c₂.len_pos; rw [Clow.len_def] at *; omega
        have hc2 : c₂.verts.length = 1 := by
          have := c₁.len_pos; have := c₂.len_pos; rw [Clow.len_def] at *; omega
        have hhead := C.1.heads_strictMono
        rw [hcs] at hhead
        simp only [List.map_cons, List.map_nil, List.pairwise_cons, List.mem_singleton,
          forall_eq] at hhead
        have hhd1 : c₁.head = 0 := Fin.ext (by have := Fin.lt_def.mp hhead.1; omega)
        have hhd2 : c₂.head = 1 := Fin.ext (by have := Fin.lt_def.mp hhead.1; omega)
        have hv1 : c₁ = fin2Clow0 := Clow.ext (by
          rcases hv : c₁.verts with _ | ⟨x, _ | ⟨_, _⟩⟩
          · exact (c₁.verts_ne_nil hv).elim
          · have hx : c₁.head = x := by rw [Clow.head_def]; simp [hv]
            simp [fin2Clow0, hx.symm.trans hhd1]
          · simp [hv] at hc1)
        have hv2 : c₂ = fin2Clow1 := Clow.ext (by
          rcases hv : c₂.verts with _ | ⟨x, _ | ⟨_, _⟩⟩
          · exact (c₂.verts_ne_nil hv).elim
          · have hx : c₂.head = x := by rw [Clow.head_def]; simp [hv]
            simp [fin2Clow1, hx.symm.trans hhd2]
          · simp [hv] at hc2)
        simp [fin2SeqId, hv1, hv2]
      · have htot := C.2; rw [ClowSeq.totalLen_def, hcs] at htot
        simp only [List.map_cons, List.sum_cons] at htot
        have := c₁.len_pos; have := c₂.len_pos; have := c₃.len_pos; omega

/-- For `n = 2`, there are no defected clow sequences, so every matrix `M` over any ring `A`
satisfies `mdet M = vdet M` unconditionally. -/
theorem mdet_eq_vdet_fin2 {A : Type*} [Ring A] (M : Matrix (Fin 2) (Fin 2) A) :
    mdet M = vdet M := by
  rw [vdet_eq_mdet_add_defected, defectedSignedSum_def]
  suffices hzero : (∑ C : DefectedClowSeq 2, (C.1.1.sign : ℤ) • clowSeqWeight M C.1.1) = 0 by
    rw [hzero, add_zero]
  refine Finset.sum_eq_zero fun C _ ↦ False.elim (C.2 ?_)
  rcases clowSeqN_fin2_cases C.1 with h | h <;>
    simp [h, fin2SeqId, fin2SeqSwap, fin2Clow0, fin2Clow1, fin2Clow01, ClowSeq.lambdaWord_def,
      Clow.lambdaWord_def]

/-- For `n = 2`, every matrix `M` over any ring `A` satisfies `cdet M = mdet M` unconditionally
(without any commutation relations). -/
theorem cdet_eq_mdet_fin2 {A : Type*} [Ring A] (M : Matrix (Fin 2) (Fin 2) A) :
    cdet M = mdet M := by
  rw [mdet_eq_vdet_fin2, cdet_fin2_eq, vdet_def]
  have hne : fin2SeqId ≠ fin2SeqSwap := by
    intro h
    have := congrArg (fun C : ClowSeqN 2 ↦ C.1.numClows) h
    simp [fin2SeqId, fin2SeqSwap, ClowSeq.numClows_def] at this
  have hsum : (∑ C : ClowSeqN 2, (C.1.sign : ℤ) • clowSeqWeight M C.1) =
      ((fin2SeqId.1.sign : ℤ) • clowSeqWeight M fin2SeqId.1) +
        ((fin2SeqSwap.1.sign : ℤ) • clowSeqWeight M fin2SeqSwap.1) := by
    rw [← Finset.sum_pair (f := fun C : ClowSeqN 2 ↦ (C.1.sign : ℤ) • clowSeqWeight M C.1) hne]
    refine Finset.sum_congr (Finset.ext fun C ↦ ?_) fun _ _ ↦ rfl
    simp [clowSeqN_fin2_cases C]
  rw [hsum]
  simp [fin2SeqId, fin2SeqSwap, fin2Clow0, fin2Clow1, fin2Clow01, ClowSeq.sign_def,
    ClowSeq.totalLen_def, ClowSeq.numClows_def, Clow.len_def, clowSeqWeight_def, ClowSeq.arcs_def,
    Clow.arcs_def, Clow.lambdaWord_def, Clow.muWord_def, Clow.head_def, matrixWordProd_def,
    sub_eq_add_neg]

/-- Free-algebra separation at `n = 3`: `cdet (freeGenMatrix ℚ 3) ≠ mdet (freeGenMatrix ℚ 3)`. -/
theorem cdet_freeGenMatrix_ne_mdet_fin3 :
    cdet (freeGenMatrix ℚ 3) ≠ mdet (freeGenMatrix ℚ 3) := by
  let N : Matrix (Fin 3) (Fin 3) (Matrix (Fin 2) (Fin 2) ℚ) := Matrix.of fun c r ↦
    if c = 0 ∧ r = 2 then (1 : Matrix (Fin 2) (Fin 2) ℚ)
    else if c = 1 ∧ r = 0 then matE00
    else if c = 2 ∧ r = 1 then matE01
    else 0
  let φ : FreeMatrixAlg ℚ 3 →ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ :=
    FreeAlgebra.lift ℚ fun p : Fin 3 × Fin 3 ↦ N p.1 p.2
  have hmap : (freeGenMatrix ℚ 3).map φ = N := by
    ext c r; simp [φ, freeGenMatrix_apply]
  intro heq
  have hφ : cdet N = mdet N := by
    have := congrArg φ heq
    rwa [map_cdet, map_mdet, hmap] at this
  let σ₀ : Equiv.Perm (Fin 3) := Equiv.swap 0 2 * Equiv.swap 1 2
  have hσ0 : σ₀ 0 = 2 := by decide
  have hσ1 : σ₀ 1 = 0 := by decide
  have hσ2 : σ₀ 2 = 1 := by decide
  have hzero_of_ne : ∀ σ : Equiv.Perm (Fin 3), σ ≠ σ₀ → ∃ c : Fin 3, N c (σ c) = 0 := by
    intro σ hne
    by_contra h
    push Not at h
    apply hne
    ext x
    have h0 : σ 0 = 2 := by
      have h0' := h 0; by_contra hne0; exact h0' (by simp [N, hne0])
    have h1 : σ 1 = 0 := by
      have h1' := h 1; by_contra hne1; exact h1' (by simp [N, hne1])
    have h2 : σ 2 = 1 := by
      have h2' := h 2; by_contra hne2; exact h2' (by simp [N, hne2])
    fin_cases x <;> simp [hσ0, hσ1, hσ2, h0, h1, h2]
  have hcdet : cdet N = matE01 := by
    rw [cdet_def, Finset.sum_eq_single σ₀]
    · have hfin : List.finRange 3 = [0, 1, 2] := by decide
      have hsign : Equiv.Perm.sign σ₀ = 1 := by decide
      rw [hfin, hsign]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        Units.val_one, one_zsmul, hσ0, hσ1, hσ2]
      ext u v; fin_cases u <;> fin_cases v <;> simp [N, matE00, matE01, Matrix.mul_apply]
    · intro σ _ hne
      obtain ⟨c, hc⟩ := hzero_of_ne σ hne
      rw [List.prod_eq_zero (List.mem_map.mpr ⟨c, List.mem_finRange c, hc⟩), smul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hmdet : mdet N = 0 := by
    rw [mdet_def]
    refine Finset.sum_eq_zero fun D _ ↦ ?_
    suffices hw : clowSeqWeight N D.1.1 = 0 by rw [hw, smul_zero]
    by_cases hall : ∀ p ∈ D.1.1.arcs, N p.1 p.2 ≠ 0
    · have harc_eq : ∀ p ∈ D.1.1.arcs, p = (0, 2) ∨ p = (1, 0) ∨ p = (2, 1) := fun p hp ↦ by
        have hne := hall p hp
        rcases p with ⟨c, r⟩
        fin_cases c <;> fin_cases r <;> simp [N] at hne ⊢
      have hclows_eq : D.1.1.arcs = [(0, 2), (2, 1), (1, 0)] := by
        rcases hcs : D.1.1.clows with _ | ⟨c₁, cs⟩
        · have htot := D.1.2; rw [ClowSeq.totalLen_def, hcs] at htot; simp at htot
        · have hno_len1 : ∀ c ∈ D.1.1.clows, c.verts.length ≠ 1 := fun c hc h1 ↦ by
            rcases hv : c.verts with _ | ⟨a, _ | ⟨_, _⟩⟩
            · exact c.verts_ne_nil hv
            · have hmem : (a, a) ∈ D.1.1.arcs := by
                rw [ClowSeq.arcs_def]
                refine List.mem_flatten.mpr ⟨c.arcs, List.mem_map_of_mem hc, ?_⟩
                simp [Clow.arcs_def, Clow.lambdaWord_def, Clow.muWord_def, Clow.head_def, hv]
              rcases harc_eq (a, a) hmem with h | h | h <;> fin_cases a <;> simp at h
            · simp [hv] at h1
          have hcs_nil : cs = [] := by
            rcases cs with _ | ⟨c₂, cs'⟩
            · rfl
            · exfalso
              have htot := D.1.2; rw [ClowSeq.totalLen_def, hcs] at htot
              simp only [List.map_cons, List.sum_cons, Clow.len_def] at htot
              have h1 : 2 ≤ c₁.verts.length := by
                have := c₁.len_pos; rw [Clow.len_def] at this
                have := hno_len1 c₁ (by rw [hcs]; simp); omega
              have h2 : 2 ≤ c₂.verts.length := by
                have := c₂.len_pos; rw [Clow.len_def] at this
                have := hno_len1 c₂ (by rw [hcs]; simp); omega
              omega
          subst hcs_nil
          have htot := D.1.2; rw [ClowSeq.totalLen_def, hcs] at htot
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
            Clow.len_def] at htot
          rcases hv : c₁.verts with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨_, _⟩⟩⟩⟩
          · simp [hv] at htot
          · simp [hv] at htot
          · simp [hv] at htot
          · have hxy : x < y := by have := c₁.head_lt_tail y (by simp [hv]); simpa [hv] using this
            have hxz : x < z := by have := c₁.head_lt_tail z (by simp [hv]); simpa [hv] using this
            have hnd := D.2
            rw [ClowSeq.lambdaWord_def, hcs] at hnd
            have hnd' : (x ≠ y ∧ x ≠ z) ∧ y ≠ z := by
              simpa [Clow.lambdaWord_def, hv] using hnd
            have hyz : y ≠ z := hnd'.2
            have hx0 : x = 0 := Fin.ext (by
              have := Fin.lt_def.mp hxy; have := Fin.lt_def.mp hxz; omega)
            subst hx0
            have hmem0 : ((0 : Fin 3), y) ∈ D.1.1.arcs := by
              rw [ClowSeq.arcs_def, hcs]
              simp [Clow.arcs_def, Clow.lambdaWord_def, Clow.muWord_def, Clow.head_def, hv]
            have hy2 : y = 2 := by
              rcases harc_eq _ hmem0 with h | h | h
              · exact (Prod.mk.inj h).2
              · exact absurd (Prod.mk.inj h).1 (by decide)
              · exact absurd (Prod.mk.inj h).1 (by decide)
            subst hy2
            have hz1 : z = 1 := Fin.ext (by
              have := Fin.lt_def.mp hxz; have := Fin.val_ne_of_ne hyz; omega)
            subst hz1
            rw [ClowSeq.arcs_def, hcs]
            simp [Clow.arcs_def, Clow.lambdaWord_def, Clow.muWord_def, Clow.head_def, hv]
          · simp [hv] at htot
      rw [clowSeqWeight_def, hclows_eq, matrixWordProd_def]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      ext u v; fin_cases u <;> fin_cases v <;> simp [N, matE00, matE01, Matrix.mul_apply]
    · push Not at hall
      obtain ⟨p, hp, hp0⟩ := hall
      rw [clowSeqWeight_def, matrixWordProd_def]
      exact List.prod_eq_zero (List.mem_map.mpr ⟨p, hp, hp0⟩)
  rw [hcdet, hmdet] at hφ
  have h01 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℚ ↦ X 0 1) hφ
  simp [matE01] at h01

private def clow011 : Clow 3 :=
  ⟨[0, 1, 1], by decide, fun x hx ↦ by
    simp only [List.tail_cons, List.mem_cons, List.not_mem_nil, or_false, or_self] at hx
    subst hx; decide⟩

private def clow01 : Clow 3 :=
  ⟨[0, 1], by decide, fun x hx ↦ by
    simp only [List.tail_cons, List.mem_singleton] at hx; subst hx; decide⟩

private def clow1 : Clow 3 := ⟨[1], by decide, fun _ hx ↦ by simp at hx⟩

private def defected011 : DefectedClowSeq 3 :=
  ⟨⟨⟨[clow011], by simp [clow011]⟩, by simp [ClowSeq.totalLen_def, Clow.len_def, clow011]⟩, by
    simp [ClowSeq.lambdaWord_def, Clow.lambdaWord_def, clow011]⟩

private def defected01_1 : DefectedClowSeq 3 :=
  ⟨⟨⟨[clow01, clow1], by simp [Clow.head_def, clow01, clow1]⟩,
    by simp [ClowSeq.totalLen_def, Clow.len_def, clow01, clow1]⟩, by
    simp [ClowSeq.lambdaWord_def, Clow.lambdaWord_def, clow01, clow1]⟩

private theorem defectedClowSeq_fin3_eq_of_supp01 {C : DefectedClowSeq 3}
    (hno2 : ∀ p ∈ C.1.1.arcs, p.1 ≠ 2 ∧ p.2 ≠ 2) :
    C = defected011 ∨ C = defected01_1 := by
  have hmem_no2 : ∀ x ∈ C.1.1.lambdaWord, x ≠ 2 := fun x hx ↦ by
    rw [← ClowSeq.map_fst_arcs] at hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact (hno2 p hp).1
  rcases hcs : C.1.1.clows with _ | ⟨c₁, cs⟩
  · have htot := C.1.2; rw [ClowSeq.totalLen_def, hcs] at htot; simp at htot
  · rcases cs with _ | ⟨c₂, cs'⟩
    · left
      apply Subtype.ext; apply Subtype.ext; apply ClowSeq.ext; rw [hcs]
      have htot := C.1.2; rw [ClowSeq.totalLen_def, hcs] at htot
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        Clow.len_def] at htot
      rcases hv : c₁.verts with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨_, _⟩⟩⟩⟩
      · simp [hv] at htot
      · simp [hv] at htot
      · simp [hv] at htot
      · have hxy : x < y := by have := c₁.head_lt_tail y (by simp [hv]); simpa [hv] using this
        have hxz : x < z := by have := c₁.head_lt_tail z (by simp [hv]); simpa [hv] using this
        have hy2 : y ≠ 2 := hmem_no2 y (by
          rw [ClowSeq.lambdaWord_def, hcs]; simp [Clow.lambdaWord_def, hv])
        have hz2 : z ≠ 2 := hmem_no2 z (by
          rw [ClowSeq.lambdaWord_def, hcs]; simp [Clow.lambdaWord_def, hv])
        have hx0 : x = 0 := Fin.ext (by
          have := Fin.lt_def.mp hxy; have := Fin.val_ne_of_ne hy2; omega)
        have hy1 : y = 1 := Fin.ext (by
          have := Fin.lt_def.mp hxy; have := Fin.val_ne_of_ne hy2; omega)
        have hz1 : z = 1 := Fin.ext (by
          have := Fin.lt_def.mp hxz; have := Fin.val_ne_of_ne hz2; omega)
        exact congrArg (· :: []) (Clow.ext (by simp [hv, hx0, hy1, hz1, clow011]))
      · simp [hv] at htot
    · rcases cs' with _ | ⟨c₃, _⟩
      · right
        apply Subtype.ext; apply Subtype.ext; apply ClowSeq.ext; rw [hcs]
        have hhead := C.1.1.heads_strictMono
        rw [hcs] at hhead
        simp only [List.map_cons, List.map_nil, List.pairwise_cons, List.mem_singleton,
          forall_eq] at hhead
        have hc2_no2 : c₂.head ≠ 2 := hmem_no2 c₂.head (by
          rw [ClowSeq.lambdaWord_def, hcs]
          exact List.mem_flatten.mpr ⟨c₂.verts, by simp [Clow.lambdaWord_def],
            c₂.verts_eq_head_cons_tail ▸ List.mem_cons_self⟩)
        have hhd1 : c₁.head = 0 := Fin.ext (by
          have := Fin.lt_def.mp hhead.1; have := Fin.val_ne_of_ne hc2_no2; omega)
        have hhd2 : c₂.head = 1 := Fin.ext (by
          have := Fin.lt_def.mp hhead.1; have := Fin.val_ne_of_ne hc2_no2; omega)
        have hc2_eq : c₂ = clow1 := Clow.ext (by
          rcases hv2 : c₂.verts with _ | ⟨a, _ | ⟨b, _⟩⟩
          · exact (c₂.verts_ne_nil hv2).elim
          · have ha : c₂.head = a := by rw [Clow.head_def]; simp [hv2]
            simp [clow1, ha.symm.trans hhd2]
          · have hlt : c₂.head < b := c₂.head_lt_tail b (by simp [hv2])
            have hb2 : b ≠ 2 := hmem_no2 b (by
              rw [ClowSeq.lambdaWord_def, hcs]; simp [Clow.lambdaWord_def, hv2])
            have := Fin.lt_def.mp (hhd2 ▸ hlt); have := Fin.val_ne_of_ne hb2; omega)
        have htot := C.1.2; rw [ClowSeq.totalLen_def, hcs] at htot
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          Clow.len_def, hc2_eq, clow1, List.length_cons, List.length_nil] at htot
        have hc1_eq : c₁ = clow01 := Clow.ext (by
          rcases hv1 : c₁.verts with _ | ⟨x, _ | ⟨y, _ | ⟨_, _⟩⟩⟩
          · simp [hv1] at htot
          · simp [hv1] at htot
          · have hx : x = 0 := by
              have : c₁.head = x := by rw [Clow.head_def]; simp [hv1]
              exact this.symm.trans hhd1
            have hxy : (0 : Fin 3) < y := by
              have := c₁.head_lt_tail y (by simp [hv1]); simpa [Clow.head_def, hv1, hx] using this
            have hy2 : y ≠ 2 := hmem_no2 y (by
              rw [ClowSeq.lambdaWord_def, hcs]; simp [Clow.lambdaWord_def, hv1])
            have hy1 : y = 1 := Fin.ext (by
              have := Fin.lt_def.mp hxy; have := Fin.val_ne_of_ne hy2; omega)
            simp [clow01, hx, hy1]
          · simp [hv1] at htot)
        simp [defected01_1, hc1_eq, hc2_eq]
      · exfalso
        have hhead := C.1.1.heads_strictMono
        rw [hcs] at hhead
        simp only [List.map_cons, List.pairwise_cons] at hhead
        have h12 : c₁.head < c₂.head := hhead.1 c₂.head (by simp)
        have h23 : c₂.head < c₃.head := hhead.2.1 c₃.head (by simp)
        have hc3_no2 : c₃.head ≠ 2 := hmem_no2 c₃.head (by
          rw [ClowSeq.lambdaWord_def, hcs]
          exact List.mem_flatten.mpr ⟨c₃.verts, by simp [Clow.lambdaWord_def],
            c₃.verts_eq_head_cons_tail ▸ List.mem_cons_self⟩)
        have := Fin.lt_def.mp h12; have := Fin.lt_def.mp h23; have := Fin.val_ne_of_ne hc3_no2
        omega

private theorem defected011_ne_defected01_1 : defected011 ≠ defected01_1 := by
  intro h
  have := congrArg (fun C : DefectedClowSeq 3 ↦ C.1.1.numClows) h
  simp [defected011, defected01_1, ClowSeq.numClows_def] at this

private theorem sum_defectedClowSeq_fin3_supp01 {M : Type*} [AddCommMonoid M]
    (f : DefectedClowSeq 3 → M)
    (hzero : ∀ C : DefectedClowSeq 3, (∃ p ∈ C.1.1.arcs, p.1 = 2 ∨ p.2 = 2) → f C = 0) :
    (∑ C : DefectedClowSeq 3, f C) = f defected011 + f defected01_1 := by
  rw [← Finset.sum_pair defected011_ne_defected01_1]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun C _ hC ↦ hzero C ?_
  by_contra hno
  push Not at hno
  rcases defectedClowSeq_fin3_eq_of_supp01 hno with rfl | rfl <;> simp at hC

/-- Free-algebra separation at `n = 3`: `mdet (freeGenMatrix ℚ 3) ≠ vdet (freeGenMatrix ℚ 3)`. -/
theorem mdet_freeGenMatrix_ne_vdet_fin3 :
    mdet (freeGenMatrix ℚ 3) ≠ vdet (freeGenMatrix ℚ 3) := by
  let N : Matrix (Fin 3) (Fin 3) (Matrix (Fin 2) (Fin 2) ℚ) := Matrix.of fun c r ↦
    if c = 0 ∧ r = 1 then (1 : Matrix (Fin 2) (Fin 2) ℚ)
    else if c = 1 ∧ r = 0 then matE00
    else if c = 1 ∧ r = 1 then matE01
    else 0
  let φ : FreeMatrixAlg ℚ 3 →ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ :=
    FreeAlgebra.lift ℚ fun p : Fin 3 × Fin 3 ↦ N p.1 p.2
  have hmap : (freeGenMatrix ℚ 3).map φ = N := by
    ext c r; simp [φ, freeGenMatrix_apply]
  intro heq
  have hdef0 : defectedSignedSum N = 0 := by
    have hφ := congrArg φ heq
    rw [map_mdet, map_vdet, hmap, vdet_eq_mdet_add_defected] at hφ
    simpa using (eq_sub_of_add_eq' hφ.symm)
  have hsum : defectedSignedSum N =
      ((defected011.1.1.sign : ℤ) • clowSeqWeight N defected011.1.1) +
        ((defected01_1.1.1.sign : ℤ) • clowSeqWeight N defected01_1.1.1) := by
    rw [defectedSignedSum_def]
    refine sum_defectedClowSeq_fin3_supp01 _ fun C ⟨p, hp, hp2⟩ ↦ ?_
    have hp0 : N p.1 p.2 = 0 := by rcases hp2 with h | h <;> simp [N, h]
    rw [clowSeqWeight_def, matrixWordProd_def,
      List.prod_eq_zero (List.mem_map.mpr ⟨p, hp, hp0⟩), smul_zero]
  rw [hsum] at hdef0
  have h01 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℚ ↦ X 0 1) hdef0
  simp [defected011, defected01_1, clow011, clow01, clow1, ClowSeq.sign_def, ClowSeq.totalLen_def,
    ClowSeq.numClows_def, Clow.len_def, clowSeqWeight_def, ClowSeq.arcs_def, Clow.arcs_def,
    Clow.lambdaWord_def, Clow.muWord_def, Clow.head_def, matrixWordProd_def, N, matE00, matE01,
    Matrix.mul_apply] at h01

/-- Counterexample to the literal $\mathcal{A}_3^{\mathrm{cf}}$ symbol in `\label{t:clow-cf-qij}`
(`main.tex:2217`): for `q = constParam 3 (2 : ℚ)`, the universal Cartier–Foata matrix
`cfGenMatrix ℚ 3` in `CFAlgebra ℚ 3` satisfies
`mdetQ (constParam 3 2) (cfGenMatrix ℚ 3) ≠ vdetQ (constParam 3 2) (cfGenMatrix ℚ 3)`. -/
theorem mdetQ_cfGenMatrix_ne_vdetQ_fin3 :
    mdetQ (constParam 3 (2 : ℚ)) (cfGenMatrix ℚ 3) ≠
      vdetQ (constParam 3 (2 : ℚ)) (cfGenMatrix ℚ 3) := by
  let N : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of fun c r ↦
    if (c = 0 ∧ r = 1) ∨ (c = 1 ∧ r = 0) ∨ (c = 1 ∧ r = 1) then 1 else 0
  have hCF : IsQCFMatrix (oneParam 3 : StrictPair 3 → ℚ) N := by
    rw [isQCFMatrix_oneParam_iff, isCFMatrix_def]
    intro _ _ _ _ _; exact mul_comm _ _
  let φ : CFAlgebra ℚ 3 →ₐ[ℚ] ℚ := liftQCF N hCF
  have hmap : (cfGenMatrix ℚ 3).map φ = N := map_liftQCF_qcfGenMatrix N hCF
  intro heq
  have hdef0 : defectedSignedBqSum (constParam 3 (2 : ℚ)) N = 0 := by
    have hφ := congrArg φ heq
    rw [map_mdetQ, map_vdetQ, hmap, vdetQ_eq_mdetQ_add_defected] at hφ
    simpa using (eq_sub_of_add_eq' hφ.symm)
  have hsum : defectedSignedBqSum (constParam 3 (2 : ℚ)) N =
      ((defected011.1.1.sign : ℤ) • clowSeqBqWeight (constParam 3 (2 : ℚ)) N defected011.1.1) +
        ((defected01_1.1.1.sign : ℤ) •
          clowSeqBqWeight (constParam 3 (2 : ℚ)) N defected01_1.1.1) := by
    rw [defectedSignedBqSum_def]
    refine sum_defectedClowSeq_fin3_supp01 _ fun C ⟨p, hp, hp2⟩ ↦ ?_
    have hp0 : N p.1 p.2 = 0 := by rcases hp2 with h | h <;> simp [N, h]
    rw [clowSeqBqWeight_eq_smul_clowSeqWeight, clowSeqWeight_def, matrixWordProd_def,
      List.prod_eq_zero (List.mem_map.mpr ⟨p, hp, hp0⟩), smul_zero, smul_zero]
  have hval : ((defected011.1.1.sign : ℤ) •
      clowSeqBqWeight (constParam 3 (2 : ℚ)) N defected011.1.1) +
      ((defected01_1.1.1.sign : ℤ) •
        clowSeqBqWeight (constParam 3 (2 : ℚ)) N defected01_1.1.1) = (-1 : ℚ) / 4 := by
    rw [clowSeqBqWeight_constParam, clowSeqBqWeight_constParam]
    have h1 : (defected011.1.1.sign : ℤ) •
        (((2 : ℚ) ^ ((defected011.1.1.numClows : ℤ) - (defected011.1.1.totalLen : ℤ))) •
          clowSeqWeight N defected011.1.1) = (1 : ℚ) / 4 := by
      have hlen : defected011.1.1.totalLen = 3 := defected011.1.2
      have hnum : defected011.1.1.numClows = 1 := rfl
      have hwt : clowSeqWeight N defected011.1.1 = 1 := by
        simp [defected011, clow011, clowSeqWeight_def, ClowSeq.arcs_def, Clow.arcs_def,
          Clow.lambdaWord_def, Clow.muWord_def, Clow.head_def, matrixWordProd_def, N]
      rw [ClowSeq.sign_def, hlen, hnum, hwt]; norm_num
    have h2 : (defected01_1.1.1.sign : ℤ) •
        (((2 : ℚ) ^ ((defected01_1.1.1.numClows : ℤ) - (defected01_1.1.1.totalLen : ℤ))) •
          clowSeqWeight N defected01_1.1.1) = (-1 : ℚ) / 2 := by
      have hlen : defected01_1.1.1.totalLen = 3 := defected01_1.1.2
      have hnum : defected01_1.1.1.numClows = 2 := rfl
      have hwt : clowSeqWeight N defected01_1.1.1 = 1 := by
        simp [defected01_1, clow01, clow1, clowSeqWeight_def, ClowSeq.arcs_def, Clow.arcs_def,
          Clow.lambdaWord_def, Clow.muWord_def, Clow.head_def, matrixWordProd_def, N]
      rw [ClowSeq.sign_def, hlen, hnum, hwt]; norm_num
    rw [h1, h2]; norm_num
  rw [hsum, hval] at hdef0
  norm_num at hdef0

end WitnessesAndSeparations

end Papers.arxiv_2607_13186

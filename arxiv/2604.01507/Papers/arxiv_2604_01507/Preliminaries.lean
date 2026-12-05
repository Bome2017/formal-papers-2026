module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Roldan, "The Quantum Walk
   Characteristic Polynomial Distinguishes All Strongly Regular Graphs of Prime Order",
   arXiv:2604.01507 (v1), https://arxiv.org/abs/2604.01507. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.GroverWalk
public import PaperLib.Combinatorics.SpectralGraph.StronglyRegular
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2604_01507.TurnerTheorem

import Mathlib.Analysis.Fourier.ZMod

/-!
# DFT Diagonalization, Fourier Inversion, and Coined Quantum Walks

Formalizes Sections 2.2–2.3 of `arXiv:2604.01507v1` under standard Lean axioms, building on
circulant graph basics and Turner's theorems from `Papers.arxiv_2604_01507.TurnerTheorem`:

1. **Unitary discrete Fourier transform and adjacency eigenvalues**: `dftMatrix`, unitarity
   identities `dftMatrix_mul_conjTranspose` and `conjTranspose_mul_dftMatrix`, eigenvalues
   `circulantAdjEig`, reality `star_circulantAdjEig` and `exists_real_circulantAdjEig`, unitary
   diagonalization `dftMatrix_mul_adjMatrix_mul_conjTranspose`, the three-eigenvalue theorem for
   strongly regular circulants (`circulantAdjEig_sq_add_smul`,
   `circulantAdjEig_eq_srgEigPos_or_srgEigNeg`,
   `exists_circulantAdjEig_eq_srgEigPos_and_srgEigNeg`),
   Fourier inversion `fourier_inversion_indicator`, and injectivity
   `finset_eq_of_circulantAdjEig_eq`.
2. **Coined quantum walk operator and Grover matrix bridge**: `dartShiftMatrix`, `dartCoinMatrix`,
   `coinedQuantumWalk`, `coinedQuantumWalk_unitary`, `quantumWalkCharPoly`,
   `quantumWalkCharPoly_eq_groverMatrix_charpoly`, isomorphism invariance
   `Iso.quantumWalkCharPoly_eq`,
   the circulant walk operators `circulantShiftMatrix`, `groverCoinMatrix`, `blockCoinMatrix`, and
   `circulantQuantumWalk`, unitarity `circulantQuantumWalk_unitary`, and characteristic polynomial
   equality `charpoly_circulantQuantumWalk_eq`.

## Main declarations

- `Papers.arxiv_2604_01507.dftMatrix`,
  `Papers.arxiv_2604_01507.dftMatrix_mul_conjTranspose`,
  `Papers.arxiv_2604_01507.conjTranspose_mul_dftMatrix`.
- `Papers.arxiv_2604_01507.circulantAdjEig`,
  `Papers.arxiv_2604_01507.circulantAdjEig_zero`,
  `Papers.arxiv_2604_01507.star_circulantAdjEig`,
  `Papers.arxiv_2604_01507.exists_real_circulantAdjEig`,
  `Papers.arxiv_2604_01507.dftMatrix_mul_adjMatrix_mul_conjTranspose`,
  `Papers.arxiv_2604_01507.circulantAdjEig_sq_add_smul`,
  `Papers.arxiv_2604_01507.circulantAdjEig_eq_srgEigPos_or_srgEigNeg`,
  `Papers.arxiv_2604_01507.exists_circulantAdjEig_eq_srgEigPos_and_srgEigNeg`,
  `Papers.arxiv_2604_01507.fourier_inversion_indicator`,
  `Papers.arxiv_2604_01507.finset_eq_of_circulantAdjEig_eq`.
- `Papers.arxiv_2604_01507.dartShiftMatrix`, `Papers.arxiv_2604_01507.dartCoinMatrix`,
  `Papers.arxiv_2604_01507.coinedQuantumWalk`,
  `Papers.arxiv_2604_01507.coinedQuantumWalk_unitary`,
  `Papers.arxiv_2604_01507.quantumWalkCharPoly`,
  `Papers.arxiv_2604_01507.quantumWalkCharPoly_eq_groverMatrix_charpoly`,
  `Papers.arxiv_2604_01507.Iso.quantumWalkCharPoly_eq`.
- `Papers.arxiv_2604_01507.circulantShiftMatrix`,
  `Papers.arxiv_2604_01507.groverCoinMatrix`, `Papers.arxiv_2604_01507.blockCoinMatrix`,
  `Papers.arxiv_2604_01507.circulantQuantumWalk`,
  `Papers.arxiv_2604_01507.circulantQuantumWalk_unitary`,
  `Papers.arxiv_2604_01507.charpoly_circulantQuantumWalk_eq`.

## Source correspondence

Corresponds to Sections 2.2–2.3 (`\label{sec:prelim}`, Definition `\label{def:UG}`) of
`arXiv:2604.01507v1`:
- Discrete Fourier transform, three-value SRG spectrum, and inversion:
  `dftMatrix`, `dftMatrix_mul_conjTranspose`, `conjTranspose_mul_dftMatrix`, `circulantAdjEig`,
  `circulantAdjEig_zero`, `star_circulantAdjEig`, `exists_real_circulantAdjEig`,
  `dftMatrix_mul_adjMatrix_mul_conjTranspose`, `circulantAdjEig_sq_add_smul`,
  `circulantAdjEig_eq_srgEigPos_or_srgEigNeg`, `exists_circulantAdjEig_eq_srgEigPos_and_srgEigNeg`,
  `fourier_inversion_indicator`, `finset_eq_of_circulantAdjEig_eq`.
- Coined quantum walk operator: `dartShiftMatrix`, `dartCoinMatrix`,
  `coinedQuantumWalk`, `coinedQuantumWalk_unitary`, `quantumWalkCharPoly`,
  `quantumWalkCharPoly_eq_groverMatrix_charpoly`, `Iso.quantumWalkCharPoly_eq`,
  `circulantShiftMatrix`, `groverCoinMatrix`, `blockCoinMatrix`, `circulantQuantumWalk`,
  `circulantQuantumWalk_unitary`, `charpoly_circulantQuantumWalk_eq`.

## Formalization Notes

None (Turner's theorems and the Section 2.1 non-circulant SRG erratum are in
`Papers/arxiv_2604_01507/TurnerTheorem.lean` and `Papers/arxiv_2604_01507/Counterexample.lean`).
-/

@[expose] public section

open Finset Matrix Polynomial
open scoped Matrix

namespace Papers.arxiv_2604_01507

/-! ### 1. Unitary Discrete Fourier Transform and Adjacency Eigenvalues -/

section DiscreteFourierTransform

/-- The unitary discrete Fourier transform matrix `F` over `ZMod p` (`p ≠ 0`), with entries
`F j u = (√p)⁻¹ * exp (2π i j u / p)`. -/
noncomputable def dftMatrix (p : ℕ) [NeZero p] : Matrix (ZMod p) (ZMod p) ℂ :=
  Matrix.of fun j u ↦ ((Real.sqrt p : ℝ) : ℂ)⁻¹ * ZMod.stdAddChar (j * u)

/-- Definitional unfolding of `dftMatrix`. -/
theorem dftMatrix_def (p : ℕ) [NeZero p] :
    dftMatrix p = Matrix.of fun j u ↦ ((Real.sqrt p : ℝ) : ℂ)⁻¹ * ZMod.stdAddChar (j * u) :=
  rfl

/-- Entrywise evaluation of `dftMatrix`. -/
@[simp, grind =]
theorem dftMatrix_apply (p : ℕ) [NeZero p] (j u : ZMod p) :
    dftMatrix p j u = ((Real.sqrt p : ℝ) : ℂ)⁻¹ * ZMod.stdAddChar (j * u) :=
  rfl

private lemma star_stdAddChar (p : ℕ) [NeZero p] (x : ZMod p) :
    star (ZMod.stdAddChar x : ℂ) = ZMod.stdAddChar (-x) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, RCLike.star_def, ← Circle.coe_inv_eq_conj]
  have hinv : (ZMod.toCircle x)⁻¹ = ZMod.toCircle (-x) :=
    inv_eq_of_mul_eq_one_right (by
      rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one])
  rw [hinv]

private lemma star_inv_sqrt (p : ℕ) :
    star (((Real.sqrt p : ℝ) : ℂ)⁻¹) = ((Real.sqrt p : ℝ) : ℂ)⁻¹ := by
  rw [← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal]

private lemma sum_stdAddChar_mul (p : ℕ) [NeZero p] (t : ZMod p) :
    (∑ i : ZMod p, (ZMod.stdAddChar (t * i) : ℂ)) = if t = 0 then (p : ℂ) else 0 := by
  split_ifs with ht
  · simp only [ht, zero_mul, AddChar.map_zero_eq_one, Finset.sum_const, Finset.card_univ,
      ZMod.card, nsmul_eq_mul, mul_one]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p ht)

/-- Right unitarity of the discrete Fourier transform: `dftMatrix p * (dftMatrix p)ᴴ = 1`. -/
theorem dftMatrix_mul_conjTranspose (p : ℕ) [NeZero p] :
    dftMatrix p * (dftMatrix p)ᴴ = 1 := by
  ext j k
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hsqrt : ((Real.sqrt p : ℝ) : ℂ)⁻¹ * ((Real.sqrt p : ℝ) : ℂ)⁻¹ = (p : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg p),
      Complex.ofReal_natCast]
  have hterm : ∀ u : ZMod p,
      dftMatrix p j u * (dftMatrix p)ᴴ u k = (p : ℂ)⁻¹ * ZMod.stdAddChar ((j - k) * u) := by
    intro u
    rw [Matrix.conjTranspose_apply, dftMatrix_apply, dftMatrix_apply, star_mul',
      star_inv_sqrt, star_stdAddChar]
    calc (((Real.sqrt p : ℝ) : ℂ)⁻¹ * ZMod.stdAddChar (j * u)) *
          (((Real.sqrt p : ℝ) : ℂ)⁻¹ * ZMod.stdAddChar (-(k * u)))
        = (((Real.sqrt p : ℝ) : ℂ)⁻¹ * ((Real.sqrt p : ℝ) : ℂ)⁻¹) *
            (ZMod.stdAddChar (j * u) * ZMod.stdAddChar (-(k * u))) := by ring
      _ = (p : ℂ)⁻¹ * ZMod.stdAddChar ((j - k) * u) := by
            rw [hsqrt, ← AddChar.map_add_eq_mul, sub_mul, sub_eq_add_neg]
  simp_rw [hterm, ← Finset.mul_sum, sum_stdAddChar_mul, sub_eq_zero]
  by_cases hjk : j = k
  · simp [hjk, NeZero.ne (p : ℂ)]
  · simp [hjk]

/-- Left unitarity of the discrete Fourier transform: `(dftMatrix p)ᴴ * dftMatrix p = 1`. -/
theorem conjTranspose_mul_dftMatrix (p : ℕ) [NeZero p] :
    (dftMatrix p)ᴴ * dftMatrix p = 1 := by
  ext u v
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hsqrt : ((Real.sqrt p : ℝ) : ℂ)⁻¹ * ((Real.sqrt p : ℝ) : ℂ)⁻¹ = (p : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg p),
      Complex.ofReal_natCast]
  have hterm : ∀ j : ZMod p,
      (dftMatrix p)ᴴ u j * dftMatrix p j v = (p : ℂ)⁻¹ * ZMod.stdAddChar ((v - u) * j) := by
    intro j
    rw [Matrix.conjTranspose_apply, dftMatrix_apply, dftMatrix_apply, star_mul',
      star_inv_sqrt, star_stdAddChar]
    calc (((Real.sqrt p : ℝ) : ℂ)⁻¹ * ZMod.stdAddChar (-(j * u))) *
          (((Real.sqrt p : ℝ) : ℂ)⁻¹ * ZMod.stdAddChar (j * v))
        = (((Real.sqrt p : ℝ) : ℂ)⁻¹ * ((Real.sqrt p : ℝ) : ℂ)⁻¹) *
            (ZMod.stdAddChar (-(j * u)) * ZMod.stdAddChar (j * v)) := by ring
      _ = (p : ℂ)⁻¹ * ZMod.stdAddChar ((v - u) * j) := by
            rw [hsqrt, ← AddChar.map_add_eq_mul, sub_mul, neg_add_eq_sub, mul_comm j v,
              mul_comm j u]
  simp_rw [hterm, ← Finset.mul_sum, sum_stdAddChar_mul, sub_eq_zero]
  by_cases huv : u = v
  · simp [huv, NeZero.ne (p : ℂ)]
  · simp [huv, Ne.symm huv]

/-- The `j`-th adjacency eigenvalue `∑ s ∈ S, exp (2π i j s / p)` of the circulant graph with
connection set `S` over `ZMod p`. -/
noncomputable def circulantAdjEig (p : ℕ) [NeZero p] (S : Finset (ZMod p)) (j : ZMod p) : ℂ :=
  ∑ s ∈ S, ZMod.stdAddChar (j * s)

/-- Definitional unfolding of `circulantAdjEig`. -/
theorem circulantAdjEig_def (p : ℕ) [NeZero p] (S : Finset (ZMod p)) (j : ZMod p) :
    circulantAdjEig p S j = ∑ s ∈ S, ZMod.stdAddChar (j * s) :=
  rfl

/-- Evaluation of `circulantAdjEig`. -/
@[simp, grind =]
theorem circulantAdjEig_apply (p : ℕ) [NeZero p] (S : Finset (ZMod p)) (j : ZMod p) :
    circulantAdjEig p S j = ∑ s ∈ S, ZMod.stdAddChar (j * s) :=
  rfl

/-- At `j = 0`, the circulant adjacency eigenvalue equals `S.card`. -/
theorem circulantAdjEig_zero (p : ℕ) [NeZero p] (S : Finset (ZMod p)) :
    circulantAdjEig p S 0 = S.card := by
  simp [circulantAdjEig]

/-- When `S` is closed under negation, `circulantAdjEig p S j` is invariant under complex
conjugation. -/
theorem star_circulantAdjEig {p : ℕ} [NeZero p] {S : Finset (ZMod p)}
    (hSymm : ∀ s ∈ S, -s ∈ S) (j : ZMod p) :
    star (circulantAdjEig p S j) = circulantAdjEig p S j := by
  rw [circulantAdjEig_def, star_sum]
  refine Finset.sum_bij (fun s _ ↦ -s) (fun s hs ↦ hSymm s hs)
    (fun s₁ _ s₂ _ h ↦ neg_inj.mp h) (fun s hs ↦ ⟨-s, hSymm s hs, neg_neg s⟩) (fun s _ ↦ ?_)
  rw [star_stdAddChar, mul_neg]

/-- When `S` is closed under negation, every eigenvalue `circulantAdjEig p S j` is real. -/
theorem exists_real_circulantAdjEig {p : ℕ} [NeZero p] {S : Finset (ZMod p)}
    (hSymm : ∀ s ∈ S, -s ∈ S) (j : ZMod p) :
    ∃ r : ℝ, circulantAdjEig p S j = r := by
  refine ⟨(circulantAdjEig p S j).re, ?_⟩
  exact (Complex.conj_eq_iff_re.mp (star_circulantAdjEig hSymm j)).symm

/-- The discrete Fourier transform diagonalizes the adjacency matrix of the circulant graph with
symmetric loopless connection set `S`:
`dftMatrix p * adjMatrix ℂ * (dftMatrix p)ᴴ = Matrix.diagonal (circulantAdjEig p S)`. -/
theorem dftMatrix_mul_adjMatrix_mul_conjTranspose {p : ℕ} [NeZero p] {S : Finset (ZMod p)}
    (hS : IsSymmLoopless p S)
    [DecidableRel (SimpleGraph.circulantGraph (S : Set (ZMod p))).Adj] :
    dftMatrix p * (SimpleGraph.circulantGraph (S : Set (ZMod p))).adjMatrix ℂ *
      (dftMatrix p)ᴴ = Matrix.diagonal (circulantAdjEig p S) := by
  have hmul : (SimpleGraph.circulantGraph (S : Set (ZMod p))).adjMatrix ℂ * (dftMatrix p)ᴴ =
      (dftMatrix p)ᴴ * Matrix.diagonal (circulantAdjEig p S) := by
    ext u j
    rw [Matrix.mul_apply, Matrix.mul_diagonal]
    have hsum_equiv :
        (∑ v : ZMod p, (SimpleGraph.circulantGraph (S : Set (ZMod p))).adjMatrix ℂ u v *
          (dftMatrix p)ᴴ v j) =
        ∑ s : ZMod p, (if s ∈ S then (1 : ℂ) else 0) *
          (((Real.sqrt p : ℝ) : ℂ)⁻¹ * ZMod.stdAddChar (-(j * (u + s)))) := by
      refine (Fintype.sum_equiv (Equiv.addLeft u) _ _ fun s ↦ ?_).symm
      simp only [Equiv.coe_addLeft, SimpleGraph.adjMatrix_apply, circulantGraph_adj_iff hS,
        add_sub_cancel_left, Matrix.conjTranspose_apply, dftMatrix_apply, star_mul',
        star_inv_sqrt, star_stdAddChar]
    rw [hsum_equiv]
    have hfilter :
        (∑ s : ZMod p, (if s ∈ S then (1 : ℂ) else 0) *
          (((Real.sqrt p : ℝ) : ℂ)⁻¹ * ZMod.stdAddChar (-(j * (u + s))))) =
        ∑ s ∈ S, (((Real.sqrt p : ℝ) : ℂ)⁻¹ * ZMod.stdAddChar (-(j * u))) *
          ZMod.stdAddChar (-(j * s)) := by
      simp_rw [ite_mul, one_mul, zero_mul]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr (by ext s; simp) fun s _ ↦ ?_
      rw [mul_add, neg_add, AddChar.map_add_eq_mul, mul_assoc]
    rw [hfilter, ← Finset.mul_sum, Matrix.conjTranspose_apply, dftMatrix_apply, star_mul',
      star_inv_sqrt, star_stdAddChar]
    congr 1
    rw [circulantAdjEig_def]
    refine Finset.sum_bij (fun s _ ↦ -s) (fun s hs ↦ hS.2 s hs)
      (fun s₁ _ s₂ _ h ↦ neg_inj.mp h) (fun s hs ↦ ⟨-s, hS.2 s hs, neg_neg s⟩)
      (fun s _ ↦ by rw [mul_neg])
  rw [Matrix.mul_assoc, hmul, ← Matrix.mul_assoc, dftMatrix_mul_conjTranspose, Matrix.one_mul]

/-- For a strongly regular circulant graph `Cay(ZMod p, S)` with parameters `(p, k, ℓ, μ)`, every
non-principal Fourier eigenvalue `circulantAdjEig p S j` (`j ≠ 0`) satisfies
`θ ^ 2 + (μ - ℓ) * θ + (μ - k) = 0`. -/
theorem circulantAdjEig_sq_add_smul {p : ℕ} [NeZero p] {S : Finset (ZMod p)}
    (hS : IsSymmLoopless p S) {k ℓ μ : ℕ}
    [DecidableRel (SimpleGraph.circulantGraph (S : Set (ZMod p))).Adj]
    (hSRG : (SimpleGraph.circulantGraph (S : Set (ZMod p))).IsSRGWith p k ℓ μ)
    {j : ZMod p} (hj : j ≠ 0) :
    circulantAdjEig p S j ^ 2 + ((μ : ℂ) - (ℓ : ℂ)) * circulantAdjEig p S j +
      ((μ : ℂ) - (k : ℂ)) = 0 := by
  have hmat := hSRG.adjMatrix_sq_add_smul_adjMatrix ℂ
  have hFAF : dftMatrix p *
      (SimpleGraph.circulantGraph (S : Set (ZMod p))).adjMatrix ℂ * (dftMatrix p)ᴴ =
      Matrix.diagonal (circulantAdjEig p S) :=
    dftMatrix_mul_adjMatrix_mul_conjTranspose hS
  have hFA2F : dftMatrix p *
      ((SimpleGraph.circulantGraph (S : Set (ZMod p))).adjMatrix ℂ ^ 2) * (dftMatrix p)ᴴ =
      Matrix.diagonal (circulantAdjEig p S) * Matrix.diagonal (circulantAdjEig p S) := by
    calc dftMatrix p *
          ((SimpleGraph.circulantGraph (S : Set (ZMod p))).adjMatrix ℂ ^ 2) * (dftMatrix p)ᴴ
        = dftMatrix p *
            ((SimpleGraph.circulantGraph (S : Set (ZMod p))).adjMatrix ℂ *
              (1 * (SimpleGraph.circulantGraph (S : Set (ZMod p))).adjMatrix ℂ)) *
            (dftMatrix p)ᴴ := by rw [sq, Matrix.one_mul]
      _ = dftMatrix p *
            ((SimpleGraph.circulantGraph (S : Set (ZMod p))).adjMatrix ℂ *
              (((dftMatrix p)ᴴ * dftMatrix p) *
                (SimpleGraph.circulantGraph (S : Set (ZMod p))).adjMatrix ℂ)) *
            (dftMatrix p)ᴴ := by rw [conjTranspose_mul_dftMatrix]
      _ = (dftMatrix p * (SimpleGraph.circulantGraph (S : Set (ZMod p))).adjMatrix ℂ *
              (dftMatrix p)ᴴ) *
            (dftMatrix p * (SimpleGraph.circulantGraph (S : Set (ZMod p))).adjMatrix ℂ *
              (dftMatrix p)ᴴ) := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (circulantAdjEig p S) * Matrix.diagonal (circulantAdjEig p S) := by
            rw [hFAF]
  have hconj := congrArg (fun M : Matrix (ZMod p) (ZMod p) ℂ ↦ dftMatrix p * M * (dftMatrix p)ᴴ)
    hmat
  rw [Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    Matrix.mul_smul, Matrix.smul_mul, hFA2F, hFAF, dftMatrix_mul_conjTranspose] at hconj
  have hentry := congrArg (fun M : Matrix (ZMod p) (ZMod p) ℂ ↦ M j j) hconj
  have hJjj :
      (dftMatrix p * Matrix.of (fun (_ _ : ZMod p) ↦ (1 : ℂ)) * (dftMatrix p)ᴴ) j j =
        0 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    rw [Matrix.mul_apply]
    have hprim : (∑ u : ZMod p, (ZMod.stdAddChar (j * u) : ℂ)) = 0 :=
      AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p hj)
    have hsum_u :
        (∑ u : ZMod p, dftMatrix p j u * Matrix.of (fun (_ _ : ZMod p) ↦ (1 : ℂ)) u v) = 0 := by
      simp only [dftMatrix_apply, Matrix.of_apply, mul_one, ← Finset.mul_sum, hprim, mul_zero]
    rw [hsum_u, zero_mul]
  rw [Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    Matrix.smul_apply, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq,
    Matrix.diagonal_apply_eq, Matrix.one_apply_eq, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    mul_one, ← sq, hJjj, mul_zero] at hentry
  exact hentry

/-- For a strongly regular circulant graph `Cay(ZMod p, S)` with `0 < μ` and `k + 1 < p`, every
non-principal Fourier eigenvalue `circulantAdjEig p S j` (`j ≠ 0`) equals either
`SimpleGraph.srgEigPos k ℓ μ` or `SimpleGraph.srgEigNeg k ℓ μ`. -/
theorem circulantAdjEig_eq_srgEigPos_or_srgEigNeg {p : ℕ} [NeZero p] {S : Finset (ZMod p)}
    (hS : IsSymmLoopless p S) {k ℓ μ : ℕ}
    [DecidableRel (SimpleGraph.circulantGraph (S : Set (ZMod p))).Adj]
    (hSRG : (SimpleGraph.circulantGraph (S : Set (ZMod p))).IsSRGWith p k ℓ μ)
    (hμ : 0 < μ) (hkn : k + 1 < p) {j : ZMod p} (hj : j ≠ 0) :
    circulantAdjEig p S j = (SimpleGraph.srgEigPos k ℓ μ : ℂ) ∨
      circulantAdjEig p S j = (SimpleGraph.srgEigNeg k ℓ μ : ℂ) := by
  have hΔ : 0 ≤ SimpleGraph.srgDiscriminant k ℓ μ := (hSRG.srgDiscriminant_pos hμ hkn).le
  have hsum : (SimpleGraph.srgEigPos k ℓ μ : ℂ) + (SimpleGraph.srgEigNeg k ℓ μ : ℂ) =
      (ℓ : ℂ) - (μ : ℂ) := by
    exact_mod_cast SimpleGraph.srgEigPos_add_srgEigNeg k ℓ μ
  have hmul : (SimpleGraph.srgEigPos k ℓ μ : ℂ) * (SimpleGraph.srgEigNeg k ℓ μ : ℂ) =
      (μ : ℂ) - (k : ℂ) := by
    exact_mod_cast SimpleGraph.srgEigPos_mul_srgEigNeg hΔ
  have hquad := circulantAdjEig_sq_add_smul hS hSRG hj
  have hfac :
      (circulantAdjEig p S j - (SimpleGraph.srgEigPos k ℓ μ : ℂ)) *
        (circulantAdjEig p S j - (SimpleGraph.srgEigNeg k ℓ μ : ℂ)) = 0 := by
    linear_combination hquad - circulantAdjEig p S j * hsum + hmul
  rcases mul_eq_zero.mp hfac with h1 | h2
  · exact Or.inl (sub_eq_zero.mp h1)
  · exact Or.inr (sub_eq_zero.mp h2)

/-- For a strongly regular circulant graph `Cay(ZMod p, S)` with `0 < μ` and `k + 1 < p`, both
restricted eigenvalues `SimpleGraph.srgEigPos k ℓ μ` and `SimpleGraph.srgEigNeg k ℓ μ` occur as
non-principal Fourier eigenvalues `circulantAdjEig p S j` (`j ≠ 0`). -/
theorem exists_circulantAdjEig_eq_srgEigPos_and_srgEigNeg {p : ℕ} [NeZero p]
    {S : Finset (ZMod p)} (hS : IsSymmLoopless p S) {k ℓ μ : ℕ}
    [DecidableRel (SimpleGraph.circulantGraph (S : Set (ZMod p))).Adj]
    (hSRG : (SimpleGraph.circulantGraph (S : Set (ZMod p))).IsSRGWith p k ℓ μ)
    (hμ : 0 < μ) (hkn : k + 1 < p) :
    (∃ j₁ : ZMod p, j₁ ≠ 0 ∧ circulantAdjEig p S j₁ = (SimpleGraph.srgEigPos k ℓ μ : ℂ)) ∧
      (∃ j₂ : ZMod p, j₂ ≠ 0 ∧ circulantAdjEig p S j₂ = (SimpleGraph.srgEigNeg k ℓ μ : ℂ)) := by
  let G := SimpleGraph.circulantGraph (S : Set (ZMod p))
  have hthree := hSRG.hasThreeEigenvalues hμ hkn
  have hcard : S.card = k := by
    have h1 := isRegularOfDegree_circulantGraph hS 0
    have h2 := hSRG.regular 0
    exact h1.symm.trans (by convert h2)
  have hchar : ((G.adjMatrix ℝ).charpoly).map (algebraMap ℝ ℂ) =
      ∏ j : ZMod p, (Polynomial.X - Polynomial.C (circulantAdjEig p S j)) := by
    have hmap : (G.adjMatrix ℝ).map (algebraMap ℝ ℂ) = G.adjMatrix ℂ := by
      ext u v
      by_cases huv : G.Adj u v <;> simp [Matrix.map_apply, SimpleGraph.adjMatrix_apply, huv]
    rw [← Matrix.charpoly_map, hmap]
    calc (G.adjMatrix ℂ).charpoly
        = ((dftMatrix p)ᴴ * dftMatrix p * G.adjMatrix ℂ).charpoly := by
            rw [conjTranspose_mul_dftMatrix, Matrix.one_mul]
      _ = ((dftMatrix p)ᴴ * (dftMatrix p * G.adjMatrix ℂ)).charpoly := by
            rw [Matrix.mul_assoc]
      _ = (dftMatrix p * G.adjMatrix ℂ * (dftMatrix p)ᴴ).charpoly :=
            Matrix.charpoly_mul_comm _ _
      _ = (Matrix.diagonal (circulantAdjEig p S)).charpoly := by
            dsimp only [G]
            rw [dftMatrix_mul_adjMatrix_mul_conjTranspose hS]
      _ = ∏ j : ZMod p, (Polynomial.X - Polynomial.C (circulantAdjEig p S j)) :=
            Matrix.charpoly_diagonal _
  have hmem_eig : ∀ {θ : ℝ}, θ ∈ G.spectrumMultiset → θ < (k : ℝ) →
      ∃ j : ZMod p, j ≠ 0 ∧ circulantAdjEig p S j = (θ : ℂ) := by
    intro θ hθ hlt
    rw [SimpleGraph.spectrumMultiset_def] at hθ
    have hroot : (G.adjMatrix ℝ).charpoly.IsRoot θ :=
      Polynomial.isRoot_of_mem_roots hθ
    have hroot_c : (((G.adjMatrix ℝ).charpoly).map (algebraMap ℝ ℂ)).IsRoot (θ : ℂ) := by
      rw [Polynomial.IsRoot.def, Polynomial.eval_map, ← Complex.coe_algebraMap,
        Polynomial.eval₂_hom, hroot.eq_zero, map_zero]
    rw [hchar, Polynomial.IsRoot.def, Polynomial.eval_prod] at hroot_c
    obtain ⟨j, _, hj_eq⟩ := Finset.prod_eq_zero_iff.mp hroot_c
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hj_eq
    have hj_ne : j ≠ 0 := by
      rintro rfl
      rw [circulantAdjEig_zero, hcard] at hj_eq
      have hkc : θ = (k : ℝ) := Complex.ofReal_injective (by simpa using hj_eq)
      linarith
    exact ⟨j, hj_ne, hj_eq.symm⟩
  exact ⟨hmem_eig hthree.mem_θ₁ hthree.lt_right,
    hmem_eig hthree.mem_θ₂ (hthree.lt_left.trans hthree.lt_right)⟩

/-- **Fourier Inversion Formula**:
`(p : ℂ)⁻¹ * ∑ j : ZMod p, circulantAdjEig p S j * ZMod.stdAddChar (-(j * u))` equals `1` if
`u ∈ S` and `0` otherwise. -/
theorem fourier_inversion_indicator (p : ℕ) [NeZero p] (S : Finset (ZMod p)) (u : ZMod p) :
    (p : ℂ)⁻¹ * ∑ j : ZMod p, circulantAdjEig p S j * ZMod.stdAddChar (-(j * u)) =
      if u ∈ S then 1 else 0 := by
  simp_rw [circulantAdjEig_def, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ s : ZMod p,
      (∑ j : ZMod p, (ZMod.stdAddChar (j * s) : ℂ) * ZMod.stdAddChar (-(j * u))) =
        if s = u then (p : ℂ) else 0 := fun s ↦ by
    have hterm : ∀ j : ZMod p,
        (ZMod.stdAddChar (j * s) : ℂ) * ZMod.stdAddChar (-(j * u)) =
          ZMod.stdAddChar ((s - u) * j) := fun j ↦ by
      rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    simp_rw [hterm, sum_stdAddChar_mul, sub_eq_zero]
  simp_rw [hinner, Finset.sum_ite_eq']
  by_cases hu : u ∈ S
  · simp [hu, NeZero.ne (p : ℂ)]
  · simp [hu]

/-- A finite subset `S` of `ZMod p` (`p ≠ 0`) is uniquely determined by its Fourier transform
`circulantAdjEig p S`. -/
theorem finset_eq_of_circulantAdjEig_eq {p : ℕ} [NeZero p] {S₁ S₂ : Finset (ZMod p)}
    (h : circulantAdjEig p S₁ = circulantAdjEig p S₂) : S₁ = S₂ := by
  ext u
  have hinv : (p : ℂ)⁻¹ * ∑ j : ZMod p, circulantAdjEig p S₁ j * ZMod.stdAddChar (-(j * u)) =
      (p : ℂ)⁻¹ * ∑ j : ZMod p, circulantAdjEig p S₂ j * ZMod.stdAddChar (-(j * u)) := by
    rw [h]
  rw [fourier_inversion_indicator, fourier_inversion_indicator] at hinv
  by_cases h1 : u ∈ S₁ <;> by_cases h2 : u ∈ S₂ <;> simp [h1, h2] at hinv ⊢

end DiscreteFourierTransform

/-! ### 2. Coined Quantum Walk Operator and Bridge to `SimpleGraph.groverMatrix` -/

section CoinedQuantumWalk

/-- The dart-reversal shift matrix `S_sh` on `G.Dart`, sending `b ↦ b.symm`. -/
def dartShiftMatrix {V : Type*} [DecidableEq V] (G : SimpleGraph V) :
    Matrix G.Dart G.Dart ℂ :=
  Matrix.of fun a b ↦ if a = b.symm then 1 else 0

/-- Definitional unfolding of `dartShiftMatrix`. -/
theorem dartShiftMatrix_def {V : Type*} [DecidableEq V] (G : SimpleGraph V) :
    dartShiftMatrix G = Matrix.of fun a b ↦ if a = b.symm then 1 else 0 :=
  rfl

/-- Entrywise evaluation of `dartShiftMatrix`. -/
@[simp, grind =]
theorem dartShiftMatrix_apply {V : Type*} [DecidableEq V] (G : SimpleGraph V) (a b : G.Dart) :
    dartShiftMatrix G a b = if a = b.symm then 1 else 0 :=
  rfl

/-- The local Grover coin matrix `C` on `G.Dart`, acting on darts sharing the same tail vertex
`a.fst = b.fst` by `2 / deg(a.fst) - δ_{a,b}`. -/
noncomputable def dartCoinMatrix {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Matrix G.Dart G.Dart ℂ :=
  Matrix.of fun a b ↦
    if a.fst = b.fst then 2 / (G.degree a.fst : ℂ) - (if a = b then 1 else 0) else 0

/-- Definitional unfolding of `dartCoinMatrix`. -/
theorem dartCoinMatrix_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    dartCoinMatrix G = Matrix.of fun a b ↦
      if a.fst = b.fst then 2 / (G.degree a.fst : ℂ) - (if a = b then 1 else 0) else 0 :=
  rfl

/-- Entrywise evaluation of `dartCoinMatrix`. -/
@[simp, grind =]
theorem dartCoinMatrix_apply {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (a b : G.Dart) :
    dartCoinMatrix G a b =
      if a.fst = b.fst then 2 / (G.degree a.fst : ℂ) - (if a = b then 1 else 0) else 0 :=
  rfl

/-- The coined quantum walk evolution operator `U_G = S_sh * C` on `G.Dart`. -/
noncomputable def coinedQuantumWalk {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Matrix G.Dart G.Dart ℂ :=
  dartShiftMatrix G * dartCoinMatrix G

/-- Definitional unfolding of `coinedQuantumWalk`. -/
theorem coinedQuantumWalk_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    coinedQuantumWalk G = dartShiftMatrix G * dartCoinMatrix G :=
  rfl

private lemma dartShiftMatrix_conjTranspose {V : Type*} [DecidableEq V] (G : SimpleGraph V) :
    (dartShiftMatrix G)ᴴ = dartShiftMatrix G := by
  ext a b
  rw [Matrix.conjTranspose_apply, dartShiftMatrix_apply, dartShiftMatrix_apply]
  have hiff : b = a.symm ↔ a = b.symm := ⟨fun h ↦ by simp [h], fun h ↦ by simp [h]⟩
  by_cases h : a = b.symm
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h, star_one]
  · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h, star_zero]

private lemma dartShiftMatrix_mul_self {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    dartShiftMatrix G * dartShiftMatrix G = 1 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply,
    Finset.sum_eq_single b.symm
      (fun c _ hc ↦ by
        rw [dartShiftMatrix_apply, dartShiftMatrix_apply, ite_eq_right hc, mul_zero])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
  rw [dartShiftMatrix_apply, dartShiftMatrix_apply, ite_eq_left rfl, mul_one]
  have hiff : a = b.symm.symm ↔ a = b := by simp
  by_cases h : a = b
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]

private lemma dartCoinMatrix_conjTranspose {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (dartCoinMatrix G)ᴴ = dartCoinMatrix G := by
  ext a b
  rw [Matrix.conjTranspose_apply, dartCoinMatrix_apply, dartCoinMatrix_apply]
  by_cases h : a.fst = b.fst
  · rw [ite_eq_left h.symm, ite_eq_left h, h, star_sub, star_div₀]
    by_cases hab : a = b
    · subst hab; simp
    · have hba : b ≠ a := Ne.symm hab
      rw [ite_eq_right hba, ite_eq_right hab]
      simp
  · have h' : b.fst ≠ a.fst := Ne.symm h
    rw [ite_eq_right h', ite_eq_right h, star_zero]

private lemma card_darts_fst_eq_degree {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    (Finset.univ.filter fun c : G.Dart ↦ c.fst = v).card = G.degree v := by
  rw [← G.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun c _ ↦ c.snd) (fun c hc ↦ ?_) (fun c₁ hc₁ c₂ hc₂ h ↦ ?_)
    (fun w hw ↦ ?_)
  · rw [Finset.mem_filter] at hc
    rw [SimpleGraph.mem_neighborFinset, ← hc.2]
    exact c.adj
  · rw [Finset.mem_filter] at hc₁ hc₂
    exact SimpleGraph.Dart.ext _ _ (Prod.ext (hc₁.2.trans hc₂.2.symm) h)
  · rw [SimpleGraph.mem_neighborFinset] at hw
    exact ⟨⟨(v, w), hw⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩

private lemma dartCoinMatrix_mul_self {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v : V, 0 < G.degree v) :
    dartCoinMatrix G * dartCoinMatrix G = 1 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hfst : a.fst = b.fst
  · let D : Finset G.Dart := Finset.univ.filter fun c : G.Dart ↦ c.fst = a.fst
    have hD_card : D.card = G.degree a.fst := card_darts_fst_eq_degree G a.fst
    have haD : a ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    have hbD : b ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfst.symm⟩
    have hd_ne : (G.degree a.fst : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hdeg a.fst).ne'
    have hsumD : (∑ c : G.Dart, dartCoinMatrix G a c * dartCoinMatrix G c b) =
        ∑ c ∈ D,
          (4 / (G.degree a.fst : ℂ) ^ 2 - (if a = c then 2 / (G.degree a.fst : ℂ) else 0) -
            (if c = b then 2 / (G.degree a.fst : ℂ) else 0) +
            (if a = c ∧ c = b then 1 else 0)) := by
      rw [← Finset.sum_filter_of_ne (p := fun c ↦ c.fst = a.fst)]
      · refine Finset.sum_congr rfl fun c hc ↦ ?_
        have hca : c.fst = a.fst := (Finset.mem_filter.mp hc).2
        have hcb : c.fst = b.fst := hca.trans hfst
        rw [dartCoinMatrix_apply, dartCoinMatrix_apply, ite_eq_left hca.symm, ite_eq_left hcb,
          hca]
        by_cases h1 : a = c <;> by_cases h2 : c = b
        · simp_rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left (And.intro h1 h2)]; ring
        · have h12 : ¬ (a = c ∧ c = b) := fun h ↦ h2 h.2
          simp_rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right h12]; ring
        · have h12 : ¬ (a = c ∧ c = b) := fun h ↦ h1 h.1
          simp_rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h12]; ring
        · have h12 : ¬ (a = c ∧ c = b) := fun h ↦ h1 h.1
          simp_rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h12]; ring
      · intro c _ hmul
        by_contra hne
        apply hmul
        rw [dartCoinMatrix_apply, ite_eq_right (Ne.symm hne), zero_mul]
    rw [hsumD, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, hD_card, nsmul_eq_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
      ite_eq_left haD, ite_eq_left hbD]
    have hlast : (∑ c ∈ D, if a = c ∧ c = b then (1 : ℂ) else 0) = if a = b then 1 else 0 := by
      by_cases hab : a = b
      · subst hab
        rw [ite_eq_left rfl, Finset.sum_eq_single a
          (fun c _ hc ↦ ite_eq_right fun ⟨h, _⟩ ↦ hc h.symm) (fun h ↦ absurd haD h),
          ite_eq_left ⟨rfl, rfl⟩]
      · rw [ite_eq_right hab]
        exact Finset.sum_eq_zero fun c _ ↦ ite_eq_right fun ⟨h1, h2⟩ ↦ hab (h1.trans h2)
    rw [hlast]
    have hzero : (G.degree a.fst : ℂ) * (4 / (G.degree a.fst : ℂ) ^ 2) -
        2 / (G.degree a.fst : ℂ) - 2 / (G.degree a.fst : ℂ) = 0 := by
      field_simp [hd_ne]
      ring
    rw [hzero, zero_add]
  · have hne : a ≠ b := fun h ↦ hfst (congrArg (fun d : G.Dart ↦ d.fst) h)
    rw [ite_eq_right hne]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    rw [dartCoinMatrix_apply, dartCoinMatrix_apply]
    by_cases h1 : a.fst = c.fst
    · have h2 : c.fst ≠ b.fst := fun h ↦ hfst (h1.trans h)
      rw [ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, zero_mul]

/-- The coined quantum walk operator `coinedQuantumWalk G` is unitary whenever `G` has no
isolated vertices (`∀ v : V, 0 < G.degree v`). -/
theorem coinedQuantumWalk_unitary {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hdeg : ∀ v : V, 0 < G.degree v) :
    coinedQuantumWalk G * (coinedQuantumWalk G)ᴴ = 1 ∧
      (coinedQuantumWalk G)ᴴ * coinedQuantumWalk G = 1 := by
  have hconj : (coinedQuantumWalk G)ᴴ = dartCoinMatrix G * dartShiftMatrix G := by
    rw [coinedQuantumWalk_def, Matrix.conjTranspose_mul, dartCoinMatrix_conjTranspose,
      dartShiftMatrix_conjTranspose]
  refine ⟨?_, ?_⟩
  · calc coinedQuantumWalk G * (coinedQuantumWalk G)ᴴ
        = (dartShiftMatrix G * dartCoinMatrix G) * (dartCoinMatrix G * dartShiftMatrix G) := by
            rw [hconj, coinedQuantumWalk_def]
      _ = dartShiftMatrix G * (dartCoinMatrix G * dartCoinMatrix G) * dartShiftMatrix G := by
            simp only [Matrix.mul_assoc]
      _ = dartShiftMatrix G * 1 * dartShiftMatrix G := by rw [dartCoinMatrix_mul_self G hdeg]
      _ = dartShiftMatrix G * dartShiftMatrix G := by rw [Matrix.mul_one]
      _ = 1 := dartShiftMatrix_mul_self G
  · calc (coinedQuantumWalk G)ᴴ * coinedQuantumWalk G
        = (dartCoinMatrix G * dartShiftMatrix G) * (dartShiftMatrix G * dartCoinMatrix G) := by
            rw [hconj, coinedQuantumWalk_def]
      _ = dartCoinMatrix G * (dartShiftMatrix G * dartShiftMatrix G) * dartCoinMatrix G := by
            simp only [Matrix.mul_assoc]
      _ = dartCoinMatrix G * 1 * dartCoinMatrix G := by rw [dartShiftMatrix_mul_self]
      _ = dartCoinMatrix G * dartCoinMatrix G := by rw [Matrix.mul_one]
      _ = 1 := dartCoinMatrix_mul_self G hdeg

/-- The quantum walk characteristic polynomial `χ_q(G, λ) = det(λ I - U_G)` of a finite simple
graph `G`. -/
noncomputable def quantumWalkCharPoly {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Polynomial ℂ :=
  (coinedQuantumWalk G).charpoly

/-- Definitional unfolding of `quantumWalkCharPoly`. -/
theorem quantumWalkCharPoly_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    quantumWalkCharPoly G = (coinedQuantumWalk G).charpoly :=
  rfl

private lemma dartCoinMatrix_mul_dartShiftMatrix_eq_groverMatrix {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    dartCoinMatrix G * dartShiftMatrix G = G.groverMatrix := by
  ext a b
  rw [Matrix.mul_apply, G.groverMatrix_apply_eq_ite]
  have hsum : (∑ c : G.Dart, dartCoinMatrix G a c * dartShiftMatrix G c b) =
      dartCoinMatrix G a b.symm := by
    rw [Finset.sum_eq_single b.symm
      (fun c _ hc ↦ by rw [dartShiftMatrix_apply, ite_eq_right hc, mul_zero])
      (fun h ↦ absurd (Finset.mem_univ _) h), dartShiftMatrix_apply, ite_eq_left rfl, mul_one]
  rw [hsum, dartCoinMatrix_apply]
  by_cases h1 : a = b.symm
  · subst h1
    rw [SimpleGraph.Dart.fst_symm, ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl]
  · simp_rw [ite_eq_right h1]
    rw [SimpleGraph.Dart.fst_symm]
    by_cases h2 : b.snd = a.fst
    · rw [ite_eq_left h2, ite_eq_left h2.symm, h2, sub_zero]
    · rw [ite_eq_right h2, ite_eq_right (fun h ↦ h2 h.symm)]

/-- The quantum walk characteristic polynomial `quantumWalkCharPoly G` coincides with the
characteristic polynomial of `SimpleGraph.groverMatrix`. -/
theorem quantumWalkCharPoly_eq_groverMatrix_charpoly {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    quantumWalkCharPoly G = G.groverMatrix.charpoly := by
  rw [quantumWalkCharPoly_def, coinedQuantumWalk_def, Matrix.charpoly_mul_comm,
    dartCoinMatrix_mul_dartShiftMatrix_eq_groverMatrix]

/-- Isomorphic finite simple graphs have identical quantum walk characteristic polynomials. -/
theorem Iso.quantumWalkCharPoly_eq {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V]
    [DecidableEq W] {G : SimpleGraph V} {G' : SimpleGraph W} [DecidableRel G.Adj]
    [DecidableRel G'.Adj] (e : G ≃g G') :
    quantumWalkCharPoly G = quantumWalkCharPoly G' := by
  rw [quantumWalkCharPoly_eq_groverMatrix_charpoly, quantumWalkCharPoly_eq_groverMatrix_charpoly,
    e.groverMatrix_reindex, Matrix.charpoly_reindex]

/-- The shift operator `S_sh` on `ZMod p × S`, sending `|u, s⟩ ↦ |u + s, -s⟩`. -/
def circulantShiftMatrix (p : ℕ) (S : Finset (ZMod p)) :
    Matrix (ZMod p × S) (ZMod p × S) ℂ :=
  Matrix.of fun p₁ p₂ ↦ if p₁.1 = p₂.1 + p₂.2.1 ∧ p₁.2.1 = -p₂.2.1 then 1 else 0

/-- Definitional unfolding of `circulantShiftMatrix`. -/
theorem circulantShiftMatrix_def (p : ℕ) (S : Finset (ZMod p)) :
    circulantShiftMatrix p S =
      Matrix.of fun p₁ p₂ ↦ if p₁.1 = p₂.1 + p₂.2.1 ∧ p₁.2.1 = -p₂.2.1 then 1 else 0 :=
  rfl

/-- Entrywise evaluation of `circulantShiftMatrix`. -/
@[simp, grind =]
theorem circulantShiftMatrix_apply (p : ℕ) (S : Finset (ZMod p)) (p₁ p₂ : ZMod p × S) :
    circulantShiftMatrix p S p₁ p₂ =
      if p₁.1 = p₂.1 + p₂.2.1 ∧ p₁.2.1 = -p₂.2.1 then 1 else 0 :=
  rfl

/-- The local Grover coin matrix `C_loc = (2 / |S|) J - I` on the connection set `S`. -/
noncomputable def groverCoinMatrix (p : ℕ) (S : Finset (ZMod p)) : Matrix S S ℂ :=
  Matrix.of fun s' s ↦ 2 / (S.card : ℂ) - if s' = s then 1 else 0

/-- Definitional unfolding of `groverCoinMatrix`. -/
theorem groverCoinMatrix_def (p : ℕ) (S : Finset (ZMod p)) :
    groverCoinMatrix p S = Matrix.of fun s' s ↦ 2 / (S.card : ℂ) - if s' = s then 1 else 0 :=
  rfl

/-- Entrywise evaluation of `groverCoinMatrix`. -/
@[simp, grind =]
theorem groverCoinMatrix_apply (p : ℕ) (S : Finset (ZMod p)) (s' s : S) :
    groverCoinMatrix p S s' s = 2 / (S.card : ℂ) - if s' = s then 1 else 0 :=
  rfl

/-- The block-diagonal coin operator `I_p ⊗ C_loc` on `ZMod p × S`. -/
noncomputable def blockCoinMatrix (p : ℕ) (S : Finset (ZMod p)) :
    Matrix (ZMod p × S) (ZMod p × S) ℂ :=
  Matrix.of fun p₁ p₂ ↦ if p₁.1 = p₂.1 then groverCoinMatrix p S p₁.2 p₂.2 else 0

/-- Definitional unfolding of `blockCoinMatrix`. -/
theorem blockCoinMatrix_def (p : ℕ) (S : Finset (ZMod p)) :
    blockCoinMatrix p S =
      Matrix.of fun p₁ p₂ ↦ if p₁.1 = p₂.1 then groverCoinMatrix p S p₁.2 p₂.2 else 0 :=
  rfl

/-- Entrywise evaluation of `blockCoinMatrix`. -/
@[simp, grind =]
theorem blockCoinMatrix_apply (p : ℕ) (S : Finset (ZMod p)) (p₁ p₂ : ZMod p × S) :
    blockCoinMatrix p S p₁ p₂ =
      if p₁.1 = p₂.1 then groverCoinMatrix p S p₁.2 p₂.2 else 0 :=
  rfl

/-- The coined quantum walk operator `U_G = S_sh * (I_p ⊗ C_loc)` on `ZMod p × S`. -/
noncomputable def circulantQuantumWalk (p : ℕ) [NeZero p] (S : Finset (ZMod p)) :
    Matrix (ZMod p × S) (ZMod p × S) ℂ :=
  circulantShiftMatrix p S * blockCoinMatrix p S

/-- Definitional unfolding of `circulantQuantumWalk`. -/
theorem circulantQuantumWalk_def (p : ℕ) [NeZero p] (S : Finset (ZMod p)) :
    circulantQuantumWalk p S = circulantShiftMatrix p S * blockCoinMatrix p S :=
  rfl

private lemma circulantShiftMatrix_conjTranspose (p : ℕ) (S : Finset (ZMod p)) :
    (circulantShiftMatrix p S)ᴴ = circulantShiftMatrix p S := by
  ext p₁ p₂
  rw [Matrix.conjTranspose_apply, circulantShiftMatrix_apply, circulantShiftMatrix_apply]
  have hiff : (p₂.1 = p₁.1 + p₁.2.1 ∧ p₂.2.1 = -p₁.2.1) ↔
      (p₁.1 = p₂.1 + p₂.2.1 ∧ p₁.2.1 = -p₂.2.1) := by
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · rw [h1, h2, add_neg_cancel_right]
      · rw [h2, neg_neg]
    · rintro ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · rw [h1, h2, add_neg_cancel_right]
      · rw [h2, neg_neg]
  by_cases h : p₁.1 = p₂.1 + p₂.2.1 ∧ p₁.2.1 = -p₂.2.1
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
    simp
  · have h' : ¬ (p₂.1 = p₁.1 + p₁.2.1 ∧ p₂.2.1 = -p₁.2.1) := fun hp ↦ h (hiff.mp hp)
    rw [ite_eq_right h', ite_eq_right h]
    simp

private lemma circulantShiftMatrix_mul_conjTranspose (p : ℕ) [NeZero p] (S : Finset (ZMod p))
    (hSymm : ∀ s ∈ S, -s ∈ S) :
    circulantShiftMatrix p S * (circulantShiftMatrix p S)ᴴ = 1 := by
  rw [circulantShiftMatrix_conjTranspose]
  ext p₁ p₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  let q : ZMod p × S := (p₂.1 + p₂.2.1, ⟨-p₂.2.1, hSymm p₂.2.1 p₂.2.2⟩)
  have hsum : (∑ c : ZMod p × S, circulantShiftMatrix p S p₁ c * circulantShiftMatrix p S c p₂) =
      circulantShiftMatrix p S p₁ q * circulantShiftMatrix p S q p₂ :=
    Finset.sum_eq_single q
      (fun c _ hc ↦ by
        have hne : ¬ (c.1 = p₂.1 + p₂.2.1 ∧ c.2.1 = -p₂.2.1) := by
          rintro ⟨h1, h2⟩
          exact hc (Prod.ext h1 (Subtype.ext h2))
        simp [circulantShiftMatrix_apply, hne])
      (fun h ↦ absurd (Finset.mem_univ _) h)
  rw [hsum]
  have hq2 : circulantShiftMatrix p S q p₂ = 1 := by
    simp [circulantShiftMatrix_apply, q]
  rw [hq2, mul_one, circulantShiftMatrix_apply]
  have hiff : (p₁.1 = q.1 + q.2.1 ∧ p₁.2.1 = -q.2.1) ↔ p₁ = p₂ := by
    simp only [q, add_neg_cancel_right, neg_neg]
    exact ⟨fun ⟨h1, h2⟩ ↦ Prod.ext h1 (Subtype.ext h2),
      fun h ↦ ⟨congrArg Prod.fst h, congrArg (fun x : ZMod p × S ↦ x.2.1) h⟩⟩
  by_cases h : p₁ = p₂
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun hp ↦ h (hiff.mp hp)), ite_eq_right h]

private lemma groverCoinMatrix_mul_conjTranspose (p : ℕ) (S : Finset (ZMod p))
    (hSne : S.Nonempty) :
    groverCoinMatrix p S * (groverCoinMatrix p S)ᴴ = 1 := by
  ext s₁ s₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hcard_ne : (S.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hSne.card_pos.ne'
  have hterm : ∀ s : S, groverCoinMatrix p S s₁ s * (groverCoinMatrix p S)ᴴ s s₂ =
      4 / (S.card : ℂ) ^ 2 - (if s₁ = s then 2 / (S.card : ℂ) else 0) -
        (if s = s₂ then 2 / (S.card : ℂ) else 0) +
        (if s₁ = s ∧ s = s₂ then 1 else 0) := by
    intro s
    rw [Matrix.conjTranspose_apply, groverCoinMatrix_apply, groverCoinMatrix_apply]
    have hstar : star (2 / (S.card : ℂ) - if s₂ = s then 1 else 0) =
        2 / (S.card : ℂ) - if s = s₂ then 1 else 0 := by
      by_cases h2 : s = s₂
      · rw [ite_eq_left h2.symm, ite_eq_left h2, star_sub, star_div₀]
        simp
      · have h2' : s₂ ≠ s := fun h ↦ h2 h.symm
        rw [ite_eq_right h2', ite_eq_right h2, star_sub, star_div₀]
        simp
    rw [hstar]
    by_cases h1 : s₁ = s <;> by_cases h2 : s = s₂
    · simp_rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left (And.intro h1 h2)]
      ring
    · have h12 : ¬ (s₁ = s ∧ s = s₂) := fun h ↦ h2 h.2
      simp_rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right h12]
      ring
    · have h12 : ¬ (s₁ = s ∧ s = s₂) := fun h ↦ h1 h.1
      simp_rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h12]
      ring
    · have h12 : ¬ (s₁ = s ∧ s = s₂) := fun h ↦ h1 h.1
      simp_rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h12]
      ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  have hlast : (∑ x : S, if s₁ = x ∧ x = s₂ then (1 : ℂ) else 0) =
      if s₁ = s₂ then 1 else 0 := by
    by_cases h12 : s₁ = s₂
    · subst h12
      rw [ite_eq_left rfl, Finset.sum_eq_single s₁
        (fun x _ hx ↦ ite_eq_right fun ⟨h, _⟩ ↦ hx h.symm)
        (fun h ↦ absurd (Finset.mem_univ _) h), ite_eq_left (And.intro rfl rfl)]
    · rw [ite_eq_right h12]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      exact ite_eq_right fun ⟨a, b⟩ ↦ h12 (a.trans b)
  rw [hlast]
  have hzero : (S.card : ℂ) * (4 / (S.card : ℂ) ^ 2) - 2 / (S.card : ℂ) - 2 / (S.card : ℂ) = 0 := by
    field_simp
    ring
  rw [hzero, zero_add]

private lemma blockCoinMatrix_mul_conjTranspose (p : ℕ) [NeZero p] (S : Finset (ZMod p))
    (hSne : S.Nonempty) :
    blockCoinMatrix p S * (blockCoinMatrix p S)ᴴ = 1 := by
  ext p₁ p₂
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
  have hterm : ∀ (u : ZMod p) (s : S),
      blockCoinMatrix p S p₁ (u, s) * (blockCoinMatrix p S)ᴴ (u, s) p₂ =
        if p₁.1 = u ∧ p₂.1 = u then
          groverCoinMatrix p S p₁.2 s * (groverCoinMatrix p S)ᴴ s p₂.2
        else 0 := by
    intro u s
    rw [Matrix.conjTranspose_apply, blockCoinMatrix_apply, blockCoinMatrix_apply]
    by_cases h1 : p₁.1 = u <;> by_cases h2 : p₂.1 = u <;> simp [h1, h2]
  simp_rw [hterm]
  by_cases h12 : p₁.1 = p₂.1
  · have hsum_u : (∑ u : ZMod p, ∑ s : S,
        if p₁.1 = u ∧ p₂.1 = u then
          groverCoinMatrix p S p₁.2 s * (groverCoinMatrix p S)ᴴ s p₂.2
        else 0) =
        ∑ s : S, groverCoinMatrix p S p₁.2 s * (groverCoinMatrix p S)ᴴ s p₂.2 := by
      rw [Finset.sum_eq_single p₁.1 (fun u _ hu ↦ by
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        have hne : ¬ (p₁.1 = u ∧ p₂.1 = u) := fun ⟨a, _⟩ ↦ hu a.symm
        rw [ite_eq_right hne]) (fun h ↦ absurd (Finset.mem_univ _) h)]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [ite_eq_left ⟨rfl, h12.symm⟩]
    rw [hsum_u, ← Matrix.mul_apply, groverCoinMatrix_mul_conjTranspose p S hSne, Matrix.one_apply]
    have hp_iff : p₁ = p₂ ↔ p₁.2 = p₂.2 :=
      ⟨fun h ↦ congrArg Prod.snd h, fun h ↦ Prod.ext h12 h⟩
    by_cases hs : p₁.2 = p₂.2
    · rw [ite_eq_left hs, ite_eq_left (hp_iff.mpr hs)]
    · rw [ite_eq_right hs, ite_eq_right (fun h ↦ hs (hp_iff.mp h))]
  · have hp' : p₁ ≠ p₂ := fun h ↦ h12 (congrArg Prod.fst h)
    rw [ite_eq_right hp']
    refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_
    have hne : ¬ (p₁.1 = u ∧ p₂.1 = u) := fun ⟨a, b⟩ ↦ h12 (a.trans b.symm)
    rw [ite_eq_right hne]

/-- The coined quantum walk operator `circulantQuantumWalk p S` on a circulant graph with nonempty
symmetric loopless connection set `S` is unitary. -/
theorem circulantQuantumWalk_unitary (p : ℕ) [NeZero p] (S : Finset (ZMod p))
    (hS : IsSymmLoopless p S) (hSne : S.Nonempty) :
    circulantQuantumWalk p S * (circulantQuantumWalk p S)ᴴ = 1 := by
  rw [circulantQuantumWalk_def, Matrix.conjTranspose_mul]
  calc circulantShiftMatrix p S * blockCoinMatrix p S *
        ((blockCoinMatrix p S)ᴴ * (circulantShiftMatrix p S)ᴴ)
      = circulantShiftMatrix p S * (blockCoinMatrix p S * (blockCoinMatrix p S)ᴴ) *
          (circulantShiftMatrix p S)ᴴ := by simp only [Matrix.mul_assoc]
    _ = circulantShiftMatrix p S * 1 * (circulantShiftMatrix p S)ᴴ := by
          rw [blockCoinMatrix_mul_conjTranspose p S hSne]
    _ = circulantShiftMatrix p S * (circulantShiftMatrix p S)ᴴ := by rw [Matrix.mul_one]
    _ = 1 := circulantShiftMatrix_mul_conjTranspose p S hS.2

private def dartEquivCirculant {p : ℕ} {S : Finset (ZMod p)} (hS : IsSymmLoopless p S) :
    ZMod p × S ≃ (SimpleGraph.circulantGraph (S : Set (ZMod p))).Dart where
  toFun x := ⟨(x.1, x.1 + x.2.1), (circulantGraph_adj_iff hS x.1 (x.1 + x.2.1)).mpr
    (by rw [add_sub_cancel_left]; exact x.2.2)⟩
  invFun d := ⟨d.fst, ⟨d.snd - d.fst, (circulantGraph_adj_iff hS d.fst d.snd).mp d.adj⟩⟩
  left_inv x := Prod.ext rfl (Subtype.ext (add_sub_cancel_left x.1 x.2.1))
  right_inv d := SimpleGraph.Dart.ext _ _ (Prod.ext rfl (add_sub_cancel d.fst d.snd))

/-- The characteristic polynomial of `circulantQuantumWalk p S` equals `quantumWalkCharPoly` of
`SimpleGraph.circulantGraph (S : Set (ZMod p))`. -/
theorem charpoly_circulantQuantumWalk_eq {p : ℕ} [NeZero p] {S : Finset (ZMod p)}
    (hS : IsSymmLoopless p S) :
    (circulantQuantumWalk p S).charpoly =
      quantumWalkCharPoly (SimpleGraph.circulantGraph (S : Set (ZMod p))) := by
  let G := SimpleGraph.circulantGraph (S : Set (ZMod p))
  let e := dartEquivCirculant hS
  have hshift : dartShiftMatrix G = (circulantShiftMatrix p S).reindex e e := by
    ext a b
    obtain ⟨p₁, rfl⟩ := e.surjective a
    obtain ⟨p₂, rfl⟩ := e.surjective b
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, e.symm_apply_apply, e.symm_apply_apply,
      dartShiftMatrix_apply, circulantShiftMatrix_apply]
    have hiff : e p₁ = (e p₂).symm ↔ (p₁.1 = p₂.1 + p₂.2.1 ∧ p₁.2.1 = -p₂.2.1) := by
      rw [SimpleGraph.Dart.ext_iff, Prod.ext_iff]
      change (p₁.1 = p₂.1 + p₂.2.1 ∧ p₁.1 + p₁.2.1 = p₂.1) ↔
        (p₁.1 = p₂.1 + p₂.2.1 ∧ p₁.2.1 = -p₂.2.1)
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        rw [h1] at h2
        exact eq_neg_of_add_eq_zero_right
          (add_left_cancel (a := p₂.1) (by simpa [add_assoc] using h2))
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        rw [h1, h2, add_neg_cancel_right]
    by_cases h : e p₁ = (e p₂).symm
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
    · rw [ite_eq_right h, ite_eq_right (fun hp ↦ h (hiff.mpr hp))]
  have hcoin : dartCoinMatrix G = (blockCoinMatrix p S).reindex e e := by
    ext a b
    obtain ⟨p₁, rfl⟩ := e.surjective a
    obtain ⟨p₂, rfl⟩ := e.surjective b
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, e.symm_apply_apply, e.symm_apply_apply,
      dartCoinMatrix_apply, blockCoinMatrix_apply, groverCoinMatrix_apply]
    have hfst : (e p₁).fst = p₁.1 := rfl
    have hfst₂ : (e p₂).fst = p₂.1 := rfl
    have hdeg : G.degree p₁.1 = S.card := isRegularOfDegree_circulantGraph hS p₁.1
    rw [hfst, hfst₂, hdeg]
    by_cases h12 : p₁.1 = p₂.1
    · rw [ite_eq_left h12, ite_eq_left h12]
      have heq : e p₁ = e p₂ ↔ p₁.2 = p₂.2 := by
        rw [e.apply_eq_iff_eq, Prod.ext_iff]
        simp [h12]
      by_cases hs : p₁.2 = p₂.2
      · rw [ite_eq_left hs, ite_eq_left (heq.mpr hs)]
      · rw [ite_eq_right hs, ite_eq_right (fun h ↦ hs (heq.mp h))]
    · rw [ite_eq_right h12, ite_eq_right h12]
  have hwalk : coinedQuantumWalk G = (circulantQuantumWalk p S).reindex e e := by
    rw [coinedQuantumWalk_def, hshift, hcoin, circulantQuantumWalk_def]
    exact (map_mul (Matrix.reindexAlgEquiv ℂ ℂ e) (circulantShiftMatrix p S)
      (blockCoinMatrix p S)).symm
  rw [quantumWalkCharPoly_def, hwalk, Matrix.charpoly_reindex]

end CoinedQuantumWalk

end Papers.arxiv_2604_01507

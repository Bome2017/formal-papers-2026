module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timo Ziegler, "Orkan: Cache-friendly
   simulation of quantum operations on hermitian operators", arXiv:2604.15765,
   https://arxiv.org/abs/2604.15765. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2604_15765.BitInsert
public import TauCeti.Analysis.Matrix.Frobenius
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Kraus Maps, `k`-Local Block Updates, Transfer Matrices, and Algorithm 1

This module formalizes Section 2 (`sec:Background`, `main.tex:185-295`) of Timo Ziegler,
*"Orkan: Cache-friendly simulation of quantum operations on hermitian operators"*
(`arXiv:2604.15765`):

- Equation (1) (`eq:KrausRep`, `main.tex:191-194`): Kraus representation `Φ(H) = ∑ K_α H K_α†`,
  linearity, Hermiticity preservation (`main.tex:337`), CP-TNI/CPTP properties, density-matrix
  preservation (via `Cslib.Quantum.IsDensityMatrix`), and Schrödinger–Heisenberg duality with
  respect to the Frobenius / trace inner product (`TauCeti.Analysis.Matrix.Frobenius`).
- Equation (2) (`eq:BlockUpdate`, `main.tex:231-233`): invariant-subspace decomposition and
  independent `2^k × 2^k` block updates for `k`-local operations (`K_α = I ⊗ L_α`), together
  with a bridge to `Cslib.Quantum.place` for unitary gates.
- Equation (3) (`eq:KrausMap`, `main.tex:287-290`): column-major vectorization `vecCol`,
  transfer matrix `S = ∑ L̄_α ⊗ L_α` (`transferMatrixCol`), two-pass unitary factorization
  `(Ū ⊗ I)(I ⊗ U) vec(H)` (`main.tex:307`), and exact correctness of Algorithm 1
  (`alg:k-localKraus`, `main.tex:241-284`).
- Row-major vectorization `vecRow` and row-major transfer matrix `transferMatrixRow = ∑ L_α ⊗ L̄_α`
  used in Algorithms 2 and 3 and Subroutines 2–4 (`main.tex:429-442, 733-830`), together with a
  concrete counterexample demonstrating the column-major vs. row-major convention discrepancy.
-/

public section

namespace Papers.arxiv_2604_15765

open scoped Matrix ComplexOrder Kronecker Matrix.Norms.Frobenius InnerProductSpace

/-! ### Kraus maps and Schrödinger–Heisenberg duality (Eq. 1) -/

/-- Kraus representation of a quantum operation (`eq:KrausRep`, `main.tex:191-194`):
`Φ(H) = ∑ α, K α * H * (K α)ᴴ`. -/
def krausMap {ι α : Type*} [Fintype ι] [Fintype α]
    (K : α → Matrix ι ι ℂ) (H : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∑ i, K i * H * (K i)ᴴ

/-- Adjoint (Heisenberg-picture) Kraus map (`main.tex:170, 195`):
`Φ*(O) = ∑ α, (K α)ᴴ * O * K α`. -/
def krausDual {ι α : Type*} [Fintype ι] [Fintype α]
    (K : α → Matrix ι ι ℂ) (O : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∑ i, (K i)ᴴ * O * K i

/-- Sum formula for `krausMap`. -/
theorem krausMap_eq_sum {ι α : Type*} [Fintype ι] [Fintype α]
    (K : α → Matrix ι ι ℂ) (H : Matrix ι ι ℂ) :
    krausMap K H = ∑ i, K i * H * (K i)ᴴ := by
  rfl

/-- Single-Kraus-operator specialization: `krausMap` on `Fin 1` is conjugation `K * H * Kᴴ`. -/
theorem krausMap_fin_one {ι : Type*} [Fintype ι] (K H : Matrix ι ι ℂ) :
    krausMap (fun _ : Fin 1 ↦ K) H = K * H * Kᴴ := by
  simp [krausMap]

/-- `krausMap` sends `0` to `0`. -/
@[simp]
theorem krausMap_zero {ι α : Type*} [Fintype ι] [Fintype α] (K : α → Matrix ι ι ℂ) :
    krausMap K 0 = 0 := by
  simp [krausMap]

/-- `krausMap` is additive. -/
theorem krausMap_add {ι α : Type*} [Fintype ι] [Fintype α]
    (K : α → Matrix ι ι ℂ) (A B : Matrix ι ι ℂ) :
    krausMap K (A + B) = krausMap K A + krausMap K B := by
  simp [krausMap, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]

/-- `krausMap` is `ℂ`-homogeneous. -/
theorem krausMap_smul {ι α : Type*} [Fintype ι] [Fintype α]
    (K : α → Matrix ι ι ℂ) (c : ℂ) (A : Matrix ι ι ℂ) :
    krausMap K (c • A) = c • krausMap K A := by
  simp [krausMap, Finset.smul_sum]

/-- Every Kraus map commutes with conjugate transposition: `(Φ(H))ᴴ = Φ(Hᴴ)`. -/
theorem conjTranspose_krausMap {ι α : Type*} [Fintype ι] [Fintype α]
    (K : α → Matrix ι ι ℂ) (H : Matrix ι ι ℂ) :
    (krausMap K H)ᴴ = krausMap K Hᴴ := by
  simp [krausMap, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Hermiticity preservation of Kraus maps (`main.tex:337`): if `H` is Hermitian, then `Φ(H)` is
Hermitian. -/
theorem krausMap_isHermitian {ι α : Type*} [Fintype ι] [Fintype α]
    (K : α → Matrix ι ι ℂ) {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    (krausMap K H).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_krausMap, hH.eq]

/-- Hermiticity preservation of the Heisenberg-picture dual `Φ*`. -/
theorem krausDual_isHermitian {ι α : Type*} [Fintype ι] [Fintype α]
    (K : α → Matrix ι ι ℂ) {O : Matrix ι ι ℂ} (hO : O.IsHermitian) :
    (krausDual K O).IsHermitian := by
  rw [Matrix.IsHermitian, krausDual, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hO.eq, Matrix.mul_assoc]

/-- Positive-semidefiniteness preservation of Kraus maps. -/
theorem krausMap_posSemidef {ι α : Type*} [Fintype ι] [Fintype α]
    (K : α → Matrix ι ι ℂ) {H : Matrix ι ι ℂ} (hH : H.PosSemidef) :
    (krausMap K H).PosSemidef := by
  unfold krausMap
  classical
  refine Finset.sum_induction (fun i ↦ K i * H * (K i)ᴴ) (fun M ↦ M.PosSemidef)
    (fun _ _ hA hB ↦ hA.add hB) Matrix.PosSemidef.zero fun i _ ↦ ?_
  exact hH.mul_mul_conjTranspose_same (K i)

/-- Trace formula for Kraus maps: `tr(Φ(H)) = tr((∑ K_α† K_α) H)`. -/
theorem trace_krausMap {ι α : Type*} [Fintype ι] [Fintype α]
    (K : α → Matrix ι ι ℂ) (H : Matrix ι ι ℂ) :
    (krausMap K H).trace = ((∑ i, (K i)ᴴ * K i) * H).trace := by
  rw [krausMap, Matrix.trace_sum, Finset.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]

/-- Trace preservation: if `∑ K_α† K_α = I`, then `tr(Φ(H)) = tr(H)`. -/
theorem trace_krausMap_eq_of_tp {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι]
    (K : α → Matrix ι ι ℂ) (hTP : ∑ i, (K i)ᴴ * K i = 1) (H : Matrix ι ι ℂ) :
    (krausMap K H).trace = H.trace := by
  rw [trace_krausMap, hTP, Matrix.one_mul]

/-- Trace non-increasing (CP-TNI) property (`main.tex:189`): if `H` is positive semidefinite and
`I - ∑ K_α† K_α` is positive semidefinite, then `Re(tr(Φ(H))) ≤ Re(tr(H))`. -/
theorem trace_krausMap_re_le_of_tni {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι]
    (K : α → Matrix ι ι ℂ) {H : Matrix ι ι ℂ} (hH : H.PosSemidef)
    (hTNI : (1 - ∑ i, (K i)ᴴ * K i).PosSemidef) :
    (krausMap K H).trace.re ≤ H.trace.re := by
  set A := 1 - ∑ i, (K i)ᴴ * K i
  have hdiff : (A * H).trace = H.trace - (krausMap K H).trace := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, trace_krausMap]
  let U : Matrix ι ι ℂ := (hTNI.1.eigenvectorUnitary : Matrix ι ι ℂ)
  let ev : ι → ℝ := hTNI.1.eigenvalues
  have hspec : A = U * Matrix.diagonal (RCLike.ofReal ∘ ev) * Uᴴ := by
    simpa [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hTNI.1.spectral_theorem
  have htr : (A * H).trace = ∑ i, (ev i : ℂ) * (Uᴴ * H * U) i i := by
    calc (A * H).trace
        = (U * Matrix.diagonal (RCLike.ofReal ∘ ev) * Uᴴ * H).trace := by rw [hspec]
      _ = (U * (Matrix.diagonal (RCLike.ofReal ∘ ev) * (Uᴴ * H))).trace := by
          simp [Matrix.mul_assoc]
      _ = (Matrix.diagonal (RCLike.ofReal ∘ ev) * (Uᴴ * H) * U).trace :=
          Matrix.trace_mul_comm _ _
      _ = (Matrix.diagonal (RCLike.ofReal ∘ ev) * (Uᴴ * H * U)).trace := by
          simp [Matrix.mul_assoc]
      _ = ∑ i, (ev i : ℂ) * (Uᴴ * H * U) i i := by
          simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply]
  have hre_nonneg : 0 ≤ (A * H).trace.re := by
    rw [htr, Complex.re_sum]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have hmul_re : ((ev i : ℂ) * (Uᴴ * H * U) i i).re =
        ev i * ((Uᴴ * H * U) i i).re := by
      simp [Complex.mul_re]
    rw [hmul_re]
    have hpsd : (Uᴴ * H * U).PosSemidef := by
      simpa [Matrix.conjTranspose_conjTranspose] using hH.mul_mul_conjTranspose_same Uᴴ
    have hdiag : 0 ≤ ((Uᴴ * H * U) i i).re := by
      have hdot := hpsd.re_dotProduct_nonneg (Pi.single i (1 : ℂ))
      simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using hdot
    exact mul_nonneg (hTNI.eigenvalues_nonneg i) hdiag
  rw [hdiff, Complex.sub_re] at hre_nonneg
  linarith

/-- A trace-preserving Kraus map preserves `Cslib.Quantum.IsDensityMatrix`. -/
theorem isDensityMatrix_krausMap {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι]
    (K : α → Matrix ι ι ℂ) (hTP : ∑ i, (K i)ᴴ * K i = 1)
    {ρ : Matrix ι ι ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    Cslib.Quantum.IsDensityMatrix (krausMap K ρ) where
  posSemidef := krausMap_posSemidef K hρ.posSemidef
  trace_eq_one := by rw [trace_krausMap_eq_of_tp K hTP ρ, hρ.trace_eq_one]

/-- Schrödinger–Heisenberg duality in trace form (`main.tex:170`):
`tr(Φ(ρ) O) = tr(ρ Φ*(O))`. -/
theorem trace_krausMap_mul {ι α : Type*} [Fintype ι] [Fintype α]
    (K : α → Matrix ι ι ℂ) (ρ O : Matrix ι ι ℂ) :
    (krausMap K ρ * O).trace = (ρ * krausDual K O).trace := by
  rw [krausMap, krausDual, Finset.sum_mul, Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc (K i * ρ * (K i)ᴴ * O).trace
      = (K i * (ρ * ((K i)ᴴ * O))).trace := by simp [Matrix.mul_assoc]
    _ = (ρ * ((K i)ᴴ * O) * K i).trace := Matrix.trace_mul_comm _ _
    _ = (ρ * ((K i)ᴴ * O * K i)).trace := by simp [Matrix.mul_assoc]

/-- Schrödinger–Heisenberg duality with respect to the Frobenius / Hilbert–Schmidt inner product
`⟪A, B⟫_ℂ = tr(A† B)` (`main.tex:195`, via `TauCeti.Analysis.Matrix.Frobenius`). -/
theorem frobenius_inner_krausMap {ι α : Type*} [Fintype ι] [Fintype α]
    (K : α → Matrix ι ι ℂ) (O ρ : Matrix ι ι ℂ) :
    ⟪O, krausMap K ρ⟫_ℂ = ⟪krausDual K O, ρ⟫_ℂ := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
  rw [Matrix.trace_mul_comm Oᴴ (krausMap K ρ), trace_krausMap_mul]
  have hdual : (krausDual K O)ᴴ = krausDual K Oᴴ := by
    rw [krausDual, krausDual, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  rw [hdual, Matrix.trace_mul_comm]

/-! ### `k`-local operator embedding and invariant-subspace block update (Eq. 2) -/

/-- Embeds a `2^k × 2^k` local operator `L` acting on active qubits `A` into the full `n`-qubit
matrix space as `I_{2^{n-k}} ⊗ L` conjugated by `insertBitsEquiv n A hA` (`main.tex:228`). -/
def embedLocalOp (n : ℕ) (A : List ℕ) (hA : ValidActiveQubits n A)
    (L : Matrix (Fin (2 ^ A.length)) (Fin (2 ^ A.length)) ℂ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  Matrix.reindex (insertBitsEquiv n A hA) (insertBitsEquiv n A hA)
    ((1 : Matrix (Fin (2 ^ (n - A.length))) (Fin (2 ^ (n - A.length))) ℂ) ⊗ₖ L)

/-- Entrywise formula for `embedLocalOp` on `insertBitsEquiv`-decomposed indices. -/
theorem embedLocalOp_apply {n : ℕ} {A : List ℕ} (hA : ValidActiveQubits n A)
    (L : Matrix (Fin (2 ^ A.length)) (Fin (2 ^ A.length)) ℂ)
    (s s' : Fin (2 ^ (n - A.length))) (a a' : Fin (2 ^ A.length)) :
    embedLocalOp n A hA L (insertBitsEquiv n A hA (s, a)) (insertBitsEquiv n A hA (s', a')) =
      if s = s' then L a a' else 0 := by
  simp [embedLocalOp, Matrix.kroneckerMap_apply, Matrix.one_apply]

/-- `embedLocalOp` commutes with conjugate transposition. -/
theorem embedLocalOp_conjTranspose {n : ℕ} {A : List ℕ} (hA : ValidActiveQubits n A)
    (L : Matrix (Fin (2 ^ A.length)) (Fin (2 ^ A.length)) ℂ) :
    (embedLocalOp n A hA L)ᴴ = embedLocalOp n A hA Lᴴ := by
  ext i j
  obtain ⟨⟨s, a⟩, rfl⟩ := (insertBitsEquiv n A hA).surjective i
  obtain ⟨⟨s', a'⟩, rfl⟩ := (insertBitsEquiv n A hA).surjective j
  simp only [Matrix.conjTranspose_apply, embedLocalOp_apply]
  by_cases h : s' = s
  · subst h; simp
  · have h' : s ≠ s' := Ne.symm h
    simp [h, h']

/-- `embedLocalOp` preserves matrix multiplication. -/
theorem embedLocalOp_mul {n : ℕ} {A : List ℕ} (hA : ValidActiveQubits n A)
    (L₁ L₂ : Matrix (Fin (2 ^ A.length)) (Fin (2 ^ A.length)) ℂ) :
    embedLocalOp n A hA L₁ * embedLocalOp n A hA L₂ = embedLocalOp n A hA (L₁ * L₂) := by
  simp only [embedLocalOp, Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]

/-- `embedLocalOp` preserves the identity matrix. -/
theorem embedLocalOp_one {n : ℕ} {A : List ℕ} (hA : ValidActiveQubits n A) :
    embedLocalOp n A hA 1 = 1 := by
  ext i j
  obtain ⟨⟨s, a⟩, rfl⟩ := (insertBitsEquiv n A hA).surjective i
  obtain ⟨⟨s', a'⟩, rfl⟩ := (insertBitsEquiv n A hA).surjective j
  simp only [embedLocalOp_apply, Matrix.one_apply, Equiv.apply_eq_iff_eq, Prod.mk.injEq]
  by_cases hs : s = s'
  · subst hs; simp
  · simp [hs]

/-- Bridge to `Cslib.Quantum.place`: for any `k`-qubit unitary gate `U`, placing `U` on wires
`activeWiresEmb A hA` in `Cslib.Quantum` agrees with `embedLocalOp n A hA` after translating
between `Fin (2 ^ n)` and `Fin n → Bool` via `finPowTwoEquiv`. -/
theorem embedLocalOp_eq_place {n : ℕ} (A : List ℕ) (hA : ValidActiveQubits n A)
    (U : Matrix.unitaryGroup (Fin A.length → Bool) ℂ) :
    embedLocalOp n A hA
        (Matrix.reindex (finPowTwoEquiv A.length).symm (finPowTwoEquiv A.length).symm
          (U : Matrix (Fin A.length → Bool) (Fin A.length → Bool) ℂ)) =
      Matrix.reindex (finPowTwoEquiv n).symm (finPowTwoEquiv n).symm
        ((Cslib.Quantum.place (activeWiresEmb A hA) U :
          Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) := by
  ext i j
  obtain ⟨⟨s, a⟩, rfl⟩ := (insertBitsEquiv n A hA).surjective i
  obtain ⟨⟨s', a'⟩, rfl⟩ := (insertBitsEquiv n A hA).surjective j
  simp only [embedLocalOp_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_symm, Cslib.Quantum.place_apply]
  have hfst1 : (finPowTwoEquiv n (insertBitsEquiv n A hA (s, a))) ∘ activeWiresEmb A hA =
      finPowTwoEquiv A.length a := by
    simpa [Cslib.Quantum.splitEquiv_apply_fst] using splitEquiv_fst_insertBitsEquiv A hA s a
  have hfst2 : (finPowTwoEquiv n (insertBitsEquiv n A hA (s', a'))) ∘ activeWiresEmb A hA =
      finPowTwoEquiv A.length a' := by
    simpa [Cslib.Quantum.splitEquiv_apply_fst] using splitEquiv_fst_insertBitsEquiv A hA s' a'
  have hsnd : (∀ q, (¬ ∃ l, activeWiresEmb A hA l = q) →
      finPowTwoEquiv n (insertBitsEquiv n A hA (s, a)) q =
        finPowTwoEquiv n (insertBitsEquiv n A hA (s', a')) q) ↔ s = s' := by
    rw [← splitEquiv_snd_eq_iff_subspace_eq A hA s s' a a']
    simp [Cslib.Quantum.splitEquiv_apply_snd, funext_iff, Subtype.forall]
  rw [hfst1, hfst2]
  simp only [hsnd]

/-- The `2^k × 2^k` invariant-subspace submatrix `h_{s, s'}` (`main.tex:230-232`) extracted from
`H` at subspace indices `(s, s')`. -/
def submatrixBlock (n : ℕ) (A : List ℕ) (hA : ValidActiveQubits n A)
    (H : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (s s' : Fin (2 ^ (n - A.length))) :
    Matrix (Fin (2 ^ A.length)) (Fin (2 ^ A.length)) ℂ :=
  Matrix.of fun a a' ↦ H (insertBitsEquiv n A hA (s, a)) (insertBitsEquiv n A hA (s', a'))

@[simp]
lemma submatrixBlock_apply {n : ℕ} {A : List ℕ} (hA : ValidActiveQubits n A)
    (H : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (s s' : Fin (2 ^ (n - A.length))) (a a' : Fin (2 ^ A.length)) :
    submatrixBlock n A hA H s s' a a' =
      H (insertBitsEquiv n A hA (s, a)) (insertBitsEquiv n A hA (s', a')) := by
  rfl

/-- Equation (2) (`eq:BlockUpdate`, `main.tex:231-233`): a `k`-local Kraus channel updates each
`2^k × 2^k` invariant-subspace block `h_{s, s'}` independently via `∑_α L_α h_{s, s'} L_α†`. -/
theorem submatrixBlock_krausMap {n : ℕ} {A : List ℕ} (hA : ValidActiveQubits n A)
    {α : Type*} [Fintype α]
    (L : α → Matrix (Fin (2 ^ A.length)) (Fin (2 ^ A.length)) ℂ)
    (H : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (s s' : Fin (2 ^ (n - A.length))) :
    submatrixBlock n A hA (krausMap (fun i ↦ embedLocalOp n A hA (L i)) H) s s' =
      krausMap L (submatrixBlock n A hA H s s') := by
  ext a a'
  simp only [submatrixBlock_apply, krausMap, Matrix.sum_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [embedLocalOp_conjTranspose]
  rw [← (insertBitsEquiv n A hA).sum_comp]
  rw [Fintype.sum_prod_type]
  simp only [embedLocalOp_apply]
  have houter : ∀ x : Fin (2 ^ (n - A.length)),
      ∑ b : Fin (2 ^ A.length),
        (∑ y : Fin (2 ^ n),
          embedLocalOp n A hA (L i) (insertBitsEquiv n A hA (s, a)) y *
            H y (insertBitsEquiv n A hA (x, b))) *
        (if x = s' then (L i)ᴴ b a' else 0) =
      if x = s' then
        ∑ b : Fin (2 ^ A.length),
          (∑ c : Fin (2 ^ A.length), L i a c * H (insertBitsEquiv n A hA (s, c))
            (insertBitsEquiv n A hA (s', b))) * (L i)ᴴ b a'
      else 0 := by
    intro x
    by_cases hx : x = s'
    · subst hx
      simp only [↓reduceIte]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      congr 1
      rw [← (insertBitsEquiv n A hA).sum_comp, Fintype.sum_prod_type]
      simp only [embedLocalOp_apply]
      have hinner : ∀ u : Fin (2 ^ (n - A.length)),
          (∑ c : Fin (2 ^ A.length),
            (if s = u then L i a c else 0) *
              H (insertBitsEquiv n A hA (u, c)) (insertBitsEquiv n A hA (x, b))) =
          if u = s then
            ∑ c : Fin (2 ^ A.length),
              L i a c * H (insertBitsEquiv n A hA (s, c)) (insertBitsEquiv n A hA (x, b))
          else 0 := by
        intro u
        by_cases hu : u = s
        · subst hu; simp
        · have hu' : s ≠ u := Ne.symm hu
          simp [hu, hu']
      simp only [hinner, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · simp [hx]
  simp only [houter, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Single-qubit specialization of `submatrixBlock_krausMap` on `Fin (2 ^ (n - 1)) × Fin 2`. -/
theorem singleQubit_krausMap_apply {n a : ℕ} (ha : a < n) {α : Type*} [Fintype α]
    (L : α → Matrix (Fin 2) (Fin 2) ℂ)
    (H : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (s s' : Fin (2 ^ (n - 1))) (b b' : Fin 2) :
    krausMap (fun i ↦ embedLocalOp n [a] (validActiveQubits_singleton ha) (L i)) H
        (singleQubitEquiv n a ha (s, b)) (singleQubitEquiv n a ha (s', b')) =
      krausMap L
        (Matrix.of fun c c' : Fin 2 ↦
          H (singleQubitEquiv n a ha (s, c)) (singleQubitEquiv n a ha (s', c'))) b b' := by
  let L' : α → Matrix (Fin (2 ^ [a].length)) (Fin (2 ^ [a].length)) ℂ := L
  have hblk := submatrixBlock_krausMap (validActiveQubits_singleton ha) L' H s s'
  have hentry :
      krausMap (fun i ↦ embedLocalOp n [a] (validActiveQubits_singleton ha) (L' i)) H
          (insertBitsEquiv n [a] (validActiveQubits_singleton ha) (s, b))
          (insertBitsEquiv n [a] (validActiveQubits_singleton ha) (s', b')) =
        krausMap L' (submatrixBlock n [a] (validActiveQubits_singleton ha) H s s') b b' :=
    congrFun (congrFun hblk b) b'
  have hmat : submatrixBlock n [a] (validActiveQubits_singleton ha) H s s' =
      Matrix.of fun c c' : Fin (2 ^ [a].length) ↦
        H (singleQubitEquiv n a ha (s, c)) (singleQubitEquiv n a ha (s', c')) := by
    ext c c'
    exact congrArg₂ H (singleQubitEquiv_eq ha s c).symm (singleQubitEquiv_eq ha s' c').symm
  rw [singleQubitEquiv_eq, singleQubitEquiv_eq]
  exact hentry.trans (congrArg (fun M ↦ krausMap L' M b b') hmat)

/-! ### Vectorization, transfer matrices (Eq. 3), and Algorithm 1 (`alg:k-localKraus`) -/

/-- Column-major flat indexing `(a, a') ↦ a + a' * d` matching Algorithm 1
(`v_{a + a' · 2^k}`, `main.tex:264, 277`). -/
def colFlatEquiv (d : ℕ) : Fin d × Fin d ≃ Fin (d * d) :=
  (Equiv.prodComm (Fin d) (Fin d)).trans finProdFinEquiv

@[simp]
lemma colFlatEquiv_apply_val {d : ℕ} (a a' : Fin d) :
    (colFlatEquiv d (a, a')).val = a'.val * d + a.val := by
  simp only [colFlatEquiv, Equiv.trans_apply, Equiv.prodComm_apply, Prod.swap_prod_mk,
    finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]
  ring

/-- Column-major vectorization `vec(B)` stacking columns (`main.tex:290`):
`vecCol B (a + a' * d) = B a a'`. -/
def vecCol {d : ℕ} (B : Matrix (Fin d) (Fin d) ℂ) : Fin (d * d) → ℂ :=
  fun idx ↦
    let p := (colFlatEquiv d).symm idx
    B p.1 p.2

@[simp]
lemma vecCol_apply {d : ℕ} (B : Matrix (Fin d) (Fin d) ℂ) (a a' : Fin d) :
    vecCol B (colFlatEquiv d (a, a')) = B a a' := by
  simp [vecCol]

/-- Column-major transfer matrix (Liouville representation, `main.tex:290`):
`S = ∑_α L̄_α ⊗ L_α` indexed by column-major flat coordinates. -/
def transferMatrixCol {d : ℕ} {α : Type*} [Fintype α]
    (L : α → Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin (d * d)) (Fin (d * d)) ℂ :=
  ∑ i, Matrix.reindex finProdFinEquiv finProdFinEquiv ((L i).map star ⊗ₖ L i)

/-- Sum formula for `transferMatrixCol`. -/
theorem transferMatrixCol_eq_sum {d : ℕ} {α : Type*} [Fintype α]
    (L : α → Matrix (Fin d) (Fin d) ℂ) :
    transferMatrixCol L =
      ∑ i, Matrix.reindex finProdFinEquiv finProdFinEquiv ((L i).map star ⊗ₖ L i) := by
  rfl

/-- Equation (3) (`eq:KrausMap`, `main.tex:287-290`): column-major transfer-matrix multiplication
implements the local Kraus block update `S · vec(B) = vec(∑_α L_α B L_α†)`. -/
theorem transferMatrixCol_mulVec_vecCol {d : ℕ} {α : Type*} [Fintype α]
    (L : α → Matrix (Fin d) (Fin d) ℂ) (B : Matrix (Fin d) (Fin d) ℂ) :
    transferMatrixCol L *ᵥ vecCol B = vecCol (krausMap L B) := by
  ext idx
  obtain ⟨⟨a, a'⟩, rfl⟩ := (colFlatEquiv d).surjective idx
  rw [vecCol_apply, transferMatrixCol, Matrix.sum_mulVec, Finset.sum_apply,
    krausMap, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mulVec, dotProduct, ← (colFlatEquiv d).sum_comp, Fintype.sum_prod_type]
  simp only [colFlatEquiv, Equiv.trans_apply, Equiv.prodComm_apply, Prod.swap_prod_mk,
    Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Matrix.kroneckerMap_apply, Matrix.map_apply]
  have hvec : ∀ μ ν : Fin d, vecCol B (finProdFinEquiv (ν, μ)) = B μ ν := fun μ ν ↦
    vecCol_apply B μ ν
  simp only [hvec, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
  ring

/-- Two-pass state-vector factorization (`main.tex:307, 753`):
`(Ū ⊗ I)(I ⊗ U) vec(B) = vec(U B U†)`. -/
theorem twoPass_vecCol_eq {d : ℕ} (U B : Matrix (Fin d) (Fin d) ℂ) :
    (Matrix.reindex finProdFinEquiv finProdFinEquiv
        (U.map star ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ))) *ᵥ
      ((Matrix.reindex finProdFinEquiv finProdFinEquiv
          ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ U)) *ᵥ vecCol B) =
      vecCol (U * B * Uᴴ) := by
  rw [Matrix.mulVec_mulVec]
  have hmul :
      Matrix.reindex finProdFinEquiv finProdFinEquiv
          (U.map star ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *
        Matrix.reindex finProdFinEquiv finProdFinEquiv
          ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ U) =
      transferMatrixCol (fun _ : Fin 1 ↦ U) := by
    rw [transferMatrixCol, Fin.sum_univ_one]
    simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, Matrix.one_mul]
  rw [hmul, transferMatrixCol_mulVec_vecCol]
  simp [krausMap]

/-- Algorithm 1 (`alg:k-localKraus`, `main.tex:241-284`): gather each `2^k × 2^k` invariant block
using `insertBits` into column-major buffer `v`, compute `w = S v`, and scatter back. -/
def kLocalKrausAlg (n : ℕ) (A : List ℕ) (hA : ValidActiveQubits n A)
    (S : Matrix (Fin (2 ^ A.length * 2 ^ A.length)) (Fin (2 ^ A.length * 2 ^ A.length)) ℂ)
    (H : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  Matrix.of fun i j ↦
    let sa := (insertBitsEquiv n A hA).symm i
    let sa' := (insertBitsEquiv n A hA).symm j
    let v := vecCol (submatrixBlock n A hA H sa.1 sa'.1)
    let w := S *ᵥ v
    w (colFlatEquiv (2 ^ A.length) (sa.2, sa'.2))

/-- Correctness of Algorithm 1 (`alg:k-localKraus`, `main.tex:241-284`): for any `k`-local
Kraus channel `L` with column-major transfer matrix `S = ∑ L̄_α ⊗ L_α`, Algorithm 1 computes
`Φ(H) = ∑_α (I ⊗ L_α) H (I ⊗ L_α)†` exactly. -/
theorem kLocalKrausAlg_eq_krausMap {n : ℕ} (A : List ℕ) (hA : ValidActiveQubits n A)
    {α : Type*} [Fintype α]
    (L : α → Matrix (Fin (2 ^ A.length)) (Fin (2 ^ A.length)) ℂ)
    (H : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    kLocalKrausAlg n A hA (transferMatrixCol L) H =
      krausMap (fun i ↦ embedLocalOp n A hA (L i)) H := by
  ext i j
  obtain ⟨⟨s, a⟩, rfl⟩ := (insertBitsEquiv n A hA).surjective i
  obtain ⟨⟨s', a'⟩, rfl⟩ := (insertBitsEquiv n A hA).surjective j
  simp only [kLocalKrausAlg, Matrix.of_apply, Equiv.symm_apply_apply]
  rw [transferMatrixCol_mulVec_vecCol, vecCol_apply, ← submatrixBlock_krausMap hA L H s s',
    submatrixBlock_apply]

/-! ### Row-major vectorization & transfer matrix (Algorithms 2–3, Subroutines 2–4) -/

/-- Row-major vectorization `vecRow(B)` stacking rows (`(B 0 0, B 0 1, B 1 0, B 1 1)` for `d = 2`),
matching the gather/scatter order in Algorithm 2 (`main.tex:429-442`) and Subroutines 2–4
(`main.tex:733-830`). -/
def vecRow {d : ℕ} (B : Matrix (Fin d) (Fin d) ℂ) : Fin (d * d) → ℂ :=
  fun idx ↦
    let p := finProdFinEquiv.symm idx
    B p.1 p.2

@[simp]
lemma vecRow_apply {d : ℕ} (B : Matrix (Fin d) (Fin d) ℂ) (a a' : Fin d) :
    vecRow B (finProdFinEquiv (a, a')) = B a a' := by
  simp [vecRow]

/-- Row-major transfer matrix `S_row = ∑_α L_α ⊗ L̄_α` corresponding to row-major vectorization
`vecRow`. -/
def transferMatrixRow {d : ℕ} {α : Type*} [Fintype α]
    (L : α → Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin (d * d)) (Fin (d * d)) ℂ :=
  ∑ i, Matrix.reindex finProdFinEquiv finProdFinEquiv (L i ⊗ₖ (L i).map star)

/-- Sum formula for `transferMatrixRow`. -/
theorem transferMatrixRow_eq_sum {d : ℕ} {α : Type*} [Fintype α]
    (L : α → Matrix (Fin d) (Fin d) ℂ) :
    transferMatrixRow L =
      ∑ i, Matrix.reindex finProdFinEquiv finProdFinEquiv (L i ⊗ₖ (L i).map star) := by
  rfl

/-- Exact identity for row-major transfer-matrix multiplication:
`transferMatrixRow L *ᵥ vecRow B = vecRow (krausMap L B)`. -/
theorem transferMatrixRow_mulVec_vecRow {d : ℕ} {α : Type*} [Fintype α]
    (L : α → Matrix (Fin d) (Fin d) ℂ) (B : Matrix (Fin d) (Fin d) ℂ) :
    transferMatrixRow L *ᵥ vecRow B = vecRow (krausMap L B) := by
  ext idx
  obtain ⟨⟨a, a'⟩, rfl⟩ := finProdFinEquiv.surjective idx
  rw [vecRow_apply, transferMatrixRow, Matrix.sum_mulVec, Finset.sum_apply,
    krausMap, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mulVec, dotProduct, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Matrix.kroneckerMap_apply, Matrix.map_apply, vecRow_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
  ring

/-- Helper lemma for 2×2 row-major vectors: explicit entrywise formula for
`transferMatrixRow L *ᵥ ![v₀, v₁, v₂, v₃]`. -/
theorem transferMatrixRow_two_apply {α : Type*} [Fintype α]
    (L : α → Matrix (Fin 2) (Fin 2) ℂ) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    (transferMatrixRow L *ᵥ ![B 0 0, B 0 1, B 1 0, B 1 1]) =
      ![krausMap L B 0 0, krausMap L B 0 1, krausMap L B 1 0, krausMap L B 1 1] := by
  have hv : ![B 0 0, B 0 1, B 1 0, B 1 1] = vecRow B := by
    ext idx
    fin_cases idx <;> rfl
  rw [hv, transferMatrixRow_mulVec_vecRow]
  ext idx
  fin_cases idx <;> rfl

/-- Formalization Note counterexample (`main.tex:290, 429-442, 733-830`):
combining the column-major transfer matrix `S = ∑ L̄_α ⊗ L_α` from Section 2.1 (`main.tex:290`)
with the row-major gather/scatter ordering `(h₀₀, h₀₁, h₁₀, h₁₁)` used in Algorithm 2 and
Subroutines 2–4 fails for non-real unitary channels. On the phase gate `S_gate = diag(1, i)`
acting on the Hermitian matrix `X = !![0, 1; 1, 0]`, entry `1` (the `(0, 1)`-entry) yields `i`
instead of `-i`. -/
theorem transferMatrixCol_vecRow_counterexample :
    let L : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ Matrix.diagonal ![1, Complex.I]
    let H : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i ≠ j then 1 else 0
    H.IsHermitian ∧ L 0 ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
      transferMatrixCol L *ᵥ vecRow H ≠ vecRow (krausMap L H) := by
  intro L H
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [H]
  · rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [L, Matrix.mul_apply, Fin.sum_univ_two]
  · intro heq
    have h1 := congrFun heq (finProdFinEquiv ((0 : Fin 2), (1 : Fin 2)))
    have hlhs : (transferMatrixCol L *ᵥ vecRow H) (finProdFinEquiv ((0 : Fin 2), (1 : Fin 2))) =
        Complex.I := by
      rw [transferMatrixCol, Fin.sum_univ_one, Matrix.mulVec, dotProduct,
        ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
      simp [L, H, vecRow, Matrix.reindex_apply, Matrix.kroneckerMap_apply, Fin.sum_univ_two]
    have hrhs : vecRow (krausMap L H) (finProdFinEquiv ((0 : Fin 2), (1 : Fin 2))) =
        -Complex.I := by
      rw [vecRow_apply]
      simp [krausMap, L, H, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hlhs, hrhs] at h1
    have him := congrArg Complex.im h1
    norm_num at him

end Papers.arxiv_2604_15765

end

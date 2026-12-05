module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Matteo Nerini, Xuekang Liu, Bruno Clerckx, "Toward a Lean Formalization of Analog Computing with
Microwaves", arXiv:2610.04774 (v1), https://arxiv.org/abs/2610.04774. Original paper copyright (c)
2026 Matteo Nerini, Xuekang Liu, Bruno Clerckx, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2610_04774.Defs

import Mathlib.Data.Matrix.PEquiv

/-!
# Scattering Matrix Properties and Structural Closure of Implementable Networks

This module establishes the physical properties of the $2N$-port block scattering model and the
elementary closure properties of `Implementable` networks from Sections II-A and III of
Matteo Nerini, Xuekang Liu, and Bruno Clerckx,
*Toward a Lean Formalization of Analog Computing with Microwaves* (`arXiv:2610.04774v1`).

## Main declarations

* `Papers.«arxiv-2610.04774».implementable_one`, `Papers.«arxiv-2610.04774».Implementable.mul`,
  `Papers.«arxiv-2610.04774».Implementable.reindex_finCongr`,
  `Papers.«arxiv-2610.04774».Implementable.reindex_equiv`,
  `Papers.«arxiv-2610.04774».Implementable.reindex_equiv_left_right`:
  closure of `Implementable` under identity, multiplication, and port reindexing.
* `Papers.«arxiv-2610.04774».canonicalPhase_mem_Ico`,
  `Papers.«arxiv-2610.04774».exp_canonicalPhase_mul_I`,
  `Papers.«arxiv-2610.04774».phaseShifter_canonicalPhase`:
  reduction of real phase angles modulo $2\pi$ into $[0, 2\pi)$.
* `Papers.«arxiv-2610.04774».eq_matchedReciprocalScattering_iff`,
  `Papers.«arxiv-2610.04774».isLossless_matchedReciprocalScattering_iff`:
  characterization of matched reciprocal $2n$-port networks and their unitarity via
  $\bar{\mathbf{S}}$.
* `Papers.«arxiv-2610.04774».hybridCoupler_isSymm`,
  `Papers.«arxiv-2610.04774».isLossless_interconnection`,
  `Papers.«arxiv-2610.04774».isLossless_phaseShifter`,
  `Papers.«arxiv-2610.04774».isLossless_permutationNetwork`,
  `Papers.«arxiv-2610.04774».isLossless_hybridCoupler`,
  `Papers.«arxiv-2610.04774».isLossless_interconnectionScattering`,
  `Papers.«arxiv-2610.04774».isLossless_phaseShifterScattering`,
  `Papers.«arxiv-2610.04774».isLossless_permutationNetworkScattering`,
  `Papers.«arxiv-2610.04774».isLossless_hybridCouplerScattering`:
  unitarity and reciprocity of the four elementary microwave components.
* `Papers.«arxiv-2610.04774».Implementable.isLossless`,
  `Papers.«arxiv-2610.04774».not_implementable_zero`,
  `Papers.«arxiv-2610.04774».not_implementable_two_smul_one`:
  losslessness of every implementable network and non-implementability sanity checks.

## Source correspondence

* Section II-A (`main.tex`, lines 136–184): matched, reciprocal, and lossless properties of the
  four elementary $2N$-port scattering matrices and reduction to $\bar{\mathbf{S}} =
  \mathbf{S}_{21}$.
* Section III (`main.tex`, lines 269–270): $2\pi$-periodicity of phase shifts (`[0, 2\pi)` vs `ℝ`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_04774

/-! ### Closure Properties of `Implementable` -/

/-- The $n \times n$ identity transmission matrix is implementable for any port count $n$,
as the identity permutation network. -/
theorem implementable_one (n : ℕ) : Implementable (1 : Network n) :=
  permutationNetwork_refl n ▸ Implementable.pn (Equiv.refl (Fin n))

/-- The matrix product `A * B` of two implementable $n$-port networks is implementable,
corresponding to connecting `B` followed by `A` in series. -/
theorem Implementable.mul {n : ℕ} {A B : Network n}
    (hA : Implementable A) (hB : Implementable B) : Implementable (A * B) := by
  simpa [series_def] using Implementable.series hB hA

/-- Reindexing an implementable network along `finCongr h` for an equality of port counts
`h : n = m` preserves implementability. -/
theorem Implementable.reindex_finCongr {n m : ℕ} (h : n = m) {A : Network n}
    (hA : Implementable A) : Implementable (Matrix.reindex (finCongr h) (finCongr h) A) := by
  subst h
  simpa using hA

/-- Reindexing an implementable network along arbitrary input and output port equivalences
`e₁ e₂ : Fin n ≃ Fin m` (with `h : n = m`) preserves implementability, since reindexing rows and
columns multiplies on the left and right by permutation networks. -/
theorem Implementable.reindex_equiv_left_right {n m : ℕ}
    (e₁ e₂ : Fin n ≃ Fin m) (h : n = m) {A : Network n}
    (hA : Implementable A) : Implementable (Matrix.reindex e₁ e₂ A) := by
  subst h
  have hEq : Matrix.reindex e₁ e₂ A =
      permutationNetwork e₁⁻¹ * A * permutationNetwork e₂ := by
    rw [permutationNetwork_def, permutationNetwork_def, PEquiv.toMatrix_toPEquiv_mul,
      PEquiv.mul_toMatrix_toPEquiv]
    rfl
  rw [hEq]
  exact ((Implementable.pn e₁⁻¹).mul hA).mul (Implementable.pn e₂)

/-- Reindexing an implementable network along any port equivalence `e : Fin n ≃ Fin m` (with
`h : n = m`) preserves implementability, since reindexing conjugates by permutation networks. -/
theorem Implementable.reindex_equiv {n m : ℕ} (e : Fin n ≃ Fin m) (h : n = m) {A : Network n}
    (hA : Implementable A) : Implementable (Matrix.reindex e e A) :=
  hA.reindex_equiv_left_right e e h

/-! ### Phase Reduction Modulo $2\pi$ -/

/-- Every reduced phase `canonicalPhase θ` lies in $[0, 2\pi)$. -/
lemma canonicalPhase_mem_Ico (θ : ℝ) :
    canonicalPhase θ ∈ Set.Ico 0 (2 * Real.pi) := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hle : (⌊θ / (2 * Real.pi)⌋ : ℝ) ≤ θ / (2 * Real.pi) :=
    Int.floor_le (θ / (2 * Real.pi))
  have hlt : θ / (2 * Real.pi) < (⌊θ / (2 * Real.pi)⌋ : ℝ) + 1 :=
    Int.lt_floor_add_one (θ / (2 * Real.pi))
  have hmul1 : 2 * Real.pi * (⌊θ / (2 * Real.pi)⌋ : ℝ) ≤ θ := by
    have := (le_div_iff₀' h2pi).mp hle
    linarith
  have hmul2 : θ < 2 * Real.pi * ((⌊θ / (2 * Real.pi)⌋ : ℝ) + 1) :=
    (div_lt_iff₀' h2pi).mp hlt
  refine ⟨?_, ?_⟩ <;> rw [canonicalPhase_def] <;> linarith

/-- Shifting a real angle by an integer multiple of $2\pi$ leaves $e^{j\theta}$ unchanged. -/
lemma exp_add_int_mul_two_pi_mul_I (x : ℝ) (k : ℤ) :
    Complex.exp (((x + k * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((x : ℂ) * Complex.I) := by
  have hSplit :
      ((x + k * (2 * Real.pi) : ℝ) : ℂ) * Complex.I =
        (x : ℂ) * Complex.I + (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [hSplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

@[simp]
lemma exp_canonicalPhase_mul_I (θ : ℝ) :
    Complex.exp ((canonicalPhase θ : ℂ) * Complex.I) =
      Complex.exp ((θ : ℂ) * Complex.I) := by
  have hEq : canonicalPhase θ = θ + (-⌊θ / (2 * Real.pi)⌋ : ℤ) * (2 * Real.pi) := by
    rw [canonicalPhase_def]
    push_cast
    ring
  rw [hEq, exp_add_int_mul_two_pi_mul_I]

/-- Every real-parameter phase shifter coincides with its canonical $[0, 2\pi)$-parameter phase
shifter (Section III, lines 269–270). -/
@[simp]
lemma phaseShifter_canonicalPhase (φ : ℝ) :
    phaseShifter (canonicalPhase φ) = phaseShifter φ := by
  ext i j
  simp

/-- Restricting phase-shifter angles to $[0, 2\pi)$ realizes the exact same set of $1 \times 1$
phase-shifter transmission matrices as arbitrary real angles. -/
theorem exists_canonical_phaseShifter (φ : ℝ) :
    ∃ φ' ∈ Set.Ico 0 (2 * Real.pi), phaseShifter φ' = phaseShifter φ :=
  ⟨canonicalPhase φ, canonicalPhase_mem_Ico φ, phaseShifter_canonicalPhase φ⟩

/-! ### Section II: Matched, Reciprocal, and Lossless Scattering Properties -/

/-- The $2 \times 2$ transmission scattering matrix of a hybrid coupler is symmetric. -/
theorem hybridCoupler_isSymm : hybridCoupler.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Every block scattering matrix constructed by `matchedReciprocalScattering` is matched
($\mathbf{S}_{11} = \mathbf{0}$ and $\mathbf{S}_{22} = \mathbf{0}$). -/
theorem isMatched_matchedReciprocalScattering {n : ℕ} (Sbar : Network n) :
    IsMatched (matchedReciprocalScattering Sbar) := by
  simp [isMatched_iff]

/-- Every block scattering matrix constructed by `matchedReciprocalScattering` is reciprocal
($\mathbf{S}^T = \mathbf{S}$). -/
theorem isReciprocal_matchedReciprocalScattering {n : ℕ} (Sbar : Network n) :
    IsReciprocal (matchedReciprocalScattering Sbar) := by
  simp [isReciprocal_iff, matchedReciprocalScattering_def, Matrix.fromBlocks_transpose]

/-- A $2n \times 2n$ scattering matrix $\mathbf{S}$ is both matched and reciprocal if and only if
it is completely determined by its $\mathbf{S}_{21}$ transmission block via
`matchedReciprocalScattering S.toBlocks₂₁`. -/
theorem eq_matchedReciprocalScattering_iff {n : ℕ}
    (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) :
    (IsMatched S ∧ IsReciprocal S) ↔ S = matchedReciprocalScattering S.toBlocks₂₁ := by
  constructor
  · rintro ⟨hM, hR⟩
    rw [isMatched_iff] at hM
    rw [isReciprocal_iff] at hR
    rcases hM with ⟨h11, h22⟩
    have h12 : S.toBlocks₁₂ = S.toBlocks₂₁.transpose := by
      have hT : S.transpose.toBlocks₁₂ = S.toBlocks₁₂ := by
        rw [hR]
      conv_lhs at hT => rw [← Matrix.fromBlocks_toBlocks S, Matrix.fromBlocks_transpose]
      simpa using hT.symm
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks S]
    rw [h11, h12, h22, matchedReciprocalScattering_def]
  · intro hS
    rw [hS]
    exact ⟨isMatched_matchedReciprocalScattering _, isReciprocal_matchedReciprocalScattering _⟩

/-- The full $2n \times 2n$ scattering matrix of a matched reciprocal network is lossless (unitary)
if and only if its $n \times n$ transmission scattering matrix $\bar{\mathbf{S}}$ is lossless
(unitary). -/
theorem isLossless_matchedReciprocalScattering_iff {n : ℕ} (Sbar : Network n) :
    IsLossless (matchedReciprocalScattering Sbar) ↔ IsLossless Sbar := by
  rw [isLossless_iff_conjTranspose_mul, isLossless_iff_conjTranspose_mul]
  have hConj :
      (matchedReciprocalScattering Sbar).conjTranspose =
        Matrix.fromBlocks 0 Sbar.conjTranspose Sbar.conjTranspose.transpose 0 := by
    simp [matchedReciprocalScattering_def, Matrix.fromBlocks_conjTranspose]
    rfl
  have hOne : (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) = Matrix.fromBlocks 1 0 0 1 :=
    Matrix.fromBlocks_one.symm
  have hTrans1 :
      Sbar.conjTranspose.transpose * Sbar.transpose = (Sbar * Sbar.conjTranspose).transpose := by
    rw [← Matrix.transpose_mul]
  have hTrans2 :
      Sbar.transpose * Sbar.conjTranspose.transpose = (Sbar.conjTranspose * Sbar).transpose := by
    rw [← Matrix.transpose_mul]
  constructor
  · rintro ⟨h1, h2⟩
    rw [hConj, matchedReciprocalScattering_def, Matrix.fromBlocks_multiply, hOne] at h1 h2
    have h1_11 : Sbar.conjTranspose * Sbar = 1 := by
      simpa using (Matrix.fromBlocks_inj.mp h1).1
    have h2_22 : Sbar * Sbar.conjTranspose = 1 := by
      simpa using (Matrix.fromBlocks_inj.mp h2).2.2.2
    exact ⟨h1_11, h2_22⟩
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [hConj, matchedReciprocalScattering_def, Matrix.fromBlocks_multiply]
      simp [hTrans1, h1, h2, Matrix.fromBlocks_one]
    · rw [hConj, matchedReciprocalScattering_def, Matrix.fromBlocks_multiply]
      simp [hTrans2, h1, h2, Matrix.fromBlocks_one]

/-- An ideal $1$-port interconnection is lossless (unitary). -/
theorem isLossless_interconnection : IsLossless interconnection := by
  rw [isLossless_iff, interconnection_def]
  exact one_mem (Matrix.unitaryGroup (Fin 1) ℂ)

/-- A $1$-port phase shifter with any phase $\varphi \in \mathbb{R}$ is lossless (unitary). -/
theorem isLossless_phaseShifter (φ : ℝ) : IsLossless (phaseShifter φ) := by
  rw [isLossless_iff_conjTranspose_mul]
  have h1 : Complex.exp (-(φ * Complex.I)) * Complex.exp (φ * Complex.I) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have h2 : Complex.exp (φ * Complex.I) * Complex.exp (-(φ * Complex.I)) = 1 := by
    rw [mul_comm, h1]
  constructor
  · ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply, ← Complex.exp_conj, h1]
  · ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply, ← Complex.exp_conj, h2]

/-- An $n$-port permutation network for any port permutation $\sigma \in S_n$ is lossless
(unitary). -/
theorem isLossless_permutationNetwork {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsLossless (permutationNetwork σ) := by
  rw [isLossless_iff_conjTranspose_mul, permutationNetwork_conjTranspose]
  simp [← permutationNetwork_mul]

/-- A $2$-port hybrid coupler is lossless (unitary). -/
theorem isLossless_hybridCoupler : IsLossless hybridCoupler := by
  rw [isLossless_iff_conjTranspose_mul]
  have hSqrt : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    norm_cast
    exact Real.sq_sqrt (by positivity)
  have hConj :
      hybridCoupler.conjTranspose =
        (1 / Real.sqrt 2 : ℂ) • Matrix.of ![![-Complex.I, (1 : ℂ)], ![(1 : ℂ), -Complex.I]] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
  constructor
  · ext i j
    rw [hConj, hybridCoupler_def]
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
        Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.one_apply, smul_eq_mul, ↓reduceIte]
    · ring_nf; rw [inv_pow, hSqrt, Complex.I_sq]; norm_num
    · ring_nf; simp
    · ring_nf; simp
    · ring_nf; rw [inv_pow, hSqrt, Complex.I_sq]; norm_num
  · ext i j
    rw [hConj, hybridCoupler_def]
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
        Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.one_apply, smul_eq_mul, ↓reduceIte]
    · ring_nf; rw [inv_pow, hSqrt, Complex.I_sq]; norm_num
    · ring_nf; simp
    · ring_nf; simp
    · ring_nf; rw [inv_pow, hSqrt, Complex.I_sq]; norm_num

/-- The full $2 \times 2$ scattering matrix of an interconnection is lossless (unitary). -/
theorem isLossless_interconnectionScattering : IsLossless interconnectionScattering := by
  rw [interconnectionScattering_def, isLossless_matchedReciprocalScattering_iff]
  exact isLossless_interconnection

/-- The full $2 \times 2$ scattering matrix of a phase shifter is lossless (unitary). -/
theorem isLossless_phaseShifterScattering (φ : ℝ) : IsLossless (phaseShifterScattering φ) := by
  rw [phaseShifterScattering_def, isLossless_matchedReciprocalScattering_iff]
  exact isLossless_phaseShifter φ

/-- The full $2n \times 2n$ scattering matrix of a permutation network is lossless (unitary). -/
theorem isLossless_permutationNetworkScattering {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsLossless (permutationNetworkScattering σ) := by
  rw [permutationNetworkScattering_def, isLossless_matchedReciprocalScattering_iff]
  exact isLossless_permutationNetwork σ

/-- The full $4 \times 4$ scattering matrix of a hybrid coupler is lossless (unitary). -/
theorem isLossless_hybridCouplerScattering : IsLossless hybridCouplerScattering := by
  rw [hybridCouplerScattering_def, isLossless_matchedReciprocalScattering_iff]
  exact isLossless_hybridCoupler

/-- Series composition preserves losslessness (unitarity) of transmission scattering matrices. -/
theorem IsLossless.series {n : ℕ} {A B : Network n}
    (hA : IsLossless A) (hB : IsLossless B) :
    IsLossless (Papers.arxiv_2610_04774.series A B) := by
  rw [isLossless_iff, series_def]
  exact mul_mem ((isLossless_iff B).mp hB) ((isLossless_iff A).mp hA)

/-- Parallel composition preserves losslessness (unitarity) of transmission scattering matrices. -/
theorem IsLossless.parallel {n m : ℕ} {A : Network n} {B : Network m}
    (hA : IsLossless A) (hB : IsLossless B) :
    IsLossless (Papers.arxiv_2610_04774.parallel A B) := by
  rw [isLossless_iff_conjTranspose_mul] at hA hB ⊢
  rcases hA with ⟨hA1, hA2⟩
  rcases hB with ⟨hB1, hB2⟩
  have hConj :
      (Papers.arxiv_2610_04774.parallel A B).conjTranspose =
        Papers.arxiv_2610_04774.parallel A.conjTranspose B.conjTranspose := by
    simp [parallel_def, Matrix.fromBlocks_conjTranspose]
  refine ⟨?_, ?_⟩
  · rw [hConj, parallel_mul_parallel, hA1, hB1, parallel_one_one]
  · rw [hConj, parallel_mul_parallel, hA2, hB2, parallel_one_one]

/-- Every microwave network implementable with hybrid couplers and phase shifters is lossless
(unitary). -/
theorem Implementable.isLossless {n : ℕ} {A : Network n} (hA : Implementable A) :
    IsLossless A := by
  induction hA with
  | ic => exact isLossless_interconnection
  | ps φ => exact isLossless_phaseShifter φ
  | pn σ => exact isLossless_permutationNetwork σ
  | hc => exact isLossless_hybridCoupler
  | series _ _ ihA ihB => exact ihA.series ihB
  | parallel _ _ ihA ihB => exact ihA.parallel ihB

/-! ### Non-Vacuity and Negative Sanity Checks -/

/-- The zero $1 \times 1$ matrix is not implementable, showing `Implementable` is non-trivial. -/
theorem not_implementable_zero : ¬ Implementable (0 : Network 1) := by
  intro h
  have hL := (isLossless_iff_conjTranspose_mul _).mp h.isLossless
  have h01 : ((0 : Network 1) * (0 : Network 1).conjTranspose) 0 0 = (1 : Network 1) 0 0 :=
    congrFun (congrFun hL.2 0) 0
  simp at h01

/-- The invertible symmetric $2 \times 2$ matrix $2 \mathbf{I}_2$ is not implementable, since it
is not lossless (unitary). -/
theorem not_implementable_two_smul_one : ¬ Implementable ((2 : ℂ) • (1 : Network 2)) := by
  intro h
  have hL := (isLossless_iff_conjTranspose_mul _).mp h.isLossless
  have hEq :
      (((2 : ℂ) • (1 : Network 2)) * ((2 : ℂ) • (1 : Network 2)).conjTranspose) 0 0 =
        (1 : Network 2) 0 0 :=
    congrFun (congrFun hL.2 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at hEq
  norm_num at hEq

end Papers.arxiv_2610_04774

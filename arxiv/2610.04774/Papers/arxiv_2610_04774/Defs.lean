module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Matteo Nerini, Xuekang Liu, Bruno Clerckx, "Toward a Lean Formalization of Analog Computing with
Microwaves", arXiv:2610.04774 (v1), https://arxiv.org/abs/2610.04774. Original paper copyright (c)
2026 Matteo Nerini, Xuekang Liu, Bruno Clerckx, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Data.Matrix.PEquiv

/-!
# Microwave Networks Implemented with Hybrid Couplers and Phase Shifters: Core Definitions

This module defines the $2N$-port block scattering matrix model, the $N \times N$ transmission
scattering matrix model, the four elementary microwave components (interconnections, phase
shifters, permutation networks, and hybrid couplers), series and parallel connections, the
inductive class of implementable networks, and the layered cascade architecture from Sections II,
III, and IV of Matteo Nerini, Xuekang Liu, and Bruno Clerckx,
*Toward a Lean Formalization of Analog Computing with Microwaves* (`arXiv:2610.04774v1`).

## Main declarations

* `Papers.«arxiv-2610.04774».Network`: $n \times n$ complex transmission scattering matrices.
* `Papers.«arxiv-2610.04774».interconnection`, `Papers.«arxiv-2610.04774».phaseShifter`,
  `Papers.«arxiv-2610.04774».permutationNetwork`, `Papers.«arxiv-2610.04774».hybridCoupler`:
  transmission scattering matrices of the four elementary microwave components.
* `Papers.«arxiv-2610.04774».series`, `Papers.«arxiv-2610.04774».parallel`:
  series and parallel composition of transmission scattering matrices.
* `Papers.«arxiv-2610.04774».Implementable`: inductive predicate of networks implementable with
  hybrid couplers and phase shifters.
* `Papers.«arxiv-2610.04774».milacOutput`, `Papers.«arxiv-2610.04774».IsMatched`,
  `Papers.«arxiv-2610.04774».IsReciprocal`, `Papers.«arxiv-2610.04774».IsLossless`,
  `Papers.«arxiv-2610.04774».matchedReciprocalScattering`: $2n$-port block scattering model,
  using Mathlib's canonical `Matrix.IsSymm` and `Matrix.unitaryGroup` predicates.
* `Papers.«arxiv-2610.04774».phaseDiagonal`, `Papers.«arxiv-2610.04774».block`,
  `Papers.«arxiv-2610.04774».blockDiagonal`, `Papers.«arxiv-2610.04774».blockDiagonalAdjacent`,
  `Papers.«arxiv-2610.04774».Layer`, `Papers.«arxiv-2610.04774».layered`,
  `Papers.«arxiv-2610.04774».layeredAdjacent`, `Papers.«arxiv-2610.04774».Layer.InCanonicalRange`:
  building blocks and layered cascade architectures for Theorem 1 (`\label{the:1}`).

## Source correspondence

* Section II (`main.tex`, `\label{eq:S}` and $\mathbf{v} = \mathbf{S}_{21}\mathbf{u}/2$):
  `milacOutput`, `IsMatched`, `IsReciprocal`, `IsLossless`, `matchedReciprocalScattering`.
* Section II-A (Definitions 1–4) and Section III: `Network`, `interconnection`,
  `interconnectionScattering`, `phaseShifter`, `phaseShifterScattering`, `permutationNetwork`,
  `permutationNetworkScattering`, `hybridCoupler`, `hybridCouplerScattering`.
* Section II-A (`\label{def:series}`, `\label{def:parallel}`, `\label{def:impl}`) and Section III:
  `series`, `parallel`, `Implementable`.
* Section II-B (`\label{eq:theor}`–`\label{eq:Dellc}`) and Section IV (`\label{eq:phaseDiag}`,
  `\label{eq:block}`): `phaseDiagonal`, `block`, `blockDiagonal`, `blockDiagonalAdjacent`, `Layer`,
  `layered`, `layeredAdjacent`, `Layer.InCanonicalRange`, `canonicalPhase`, `Layer.toCanonical`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_04774

/-! ### Section III: Transmission Scattering Matrix Model and Elementary Components -/

/-- A microwave network with `n` input ports and `n` output ports, represented by its
$n \times n$ complex transmission scattering matrix
$\bar{\mathbf{S}} \in \mathbb{C}^{n \times n}$. -/
abbrev Network (n : ℕ) :=
  Matrix (Fin n) (Fin n) ℂ

/-- An ideal $2$-port interconnection (1 input port, 1 output port), represented by its
$1 \times 1$ transmission scattering matrix $1$. -/
def interconnection : Network 1 :=
  1

lemma interconnection_def : interconnection = (1 : Network 1) := by
  rfl

@[simp, grind =]
lemma interconnection_apply (i j : Fin 1) : interconnection i j = 1 := by
  fin_cases i
  fin_cases j
  rfl

/-- A $2$-port phase shifter with phase shift $\varphi \in \mathbb{R}$, represented by its
$1 \times 1$ transmission scattering matrix with entry $e^{j\varphi}$. -/
noncomputable def phaseShifter (φ : ℝ) : Network 1 :=
  fun _ _ ↦ Complex.exp (φ * Complex.I)

lemma phaseShifter_def (φ : ℝ) :
    phaseShifter φ = fun _ _ ↦ Complex.exp (φ * Complex.I) := by
  rfl

@[simp, grind =]
lemma phaseShifter_apply (φ : ℝ) (i j : Fin 1) :
    phaseShifter φ i j = Complex.exp (φ * Complex.I) := by
  rfl

/-- A phase shifter with zero phase shift coincides with an ideal interconnection. -/
@[simp]
lemma phaseShifter_zero : phaseShifter 0 = interconnection := by
  ext i j
  simp

/-- The phase-shifter transmission scattering matrix is $2\pi$-periodic in the phase $\varphi$. -/
lemma phaseShifter_add_two_pi (φ : ℝ) :
    phaseShifter (φ + 2 * Real.pi) = phaseShifter φ := by
  ext i j
  simp [add_mul, Complex.exp_add]

/-- Cascading two phase shifters multiplies their $1 \times 1$ transmission matrices and adds
their phase shifts. -/
lemma phaseShifter_mul (φ ψ : ℝ) :
    phaseShifter φ * phaseShifter ψ = phaseShifter (φ + ψ) := by
  ext i j
  simp [Matrix.mul_apply, ← Complex.exp_add, add_mul]

/-- A $2n$-port permutation network reordering the $n$ signals according to a port permutation
$\sigma \in S_n$, represented by the $n \times n$ permutation matrix $\mathbf{P}_\sigma$ with
entries $(\mathbf{P}_\sigma)_{i, j} = \delta_{\sigma(i), j}$. -/
def permutationNetwork {n : ℕ} (σ : Equiv.Perm (Fin n)) : Network n :=
  σ.permMatrix ℂ

lemma permutationNetwork_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permutationNetwork σ = σ.permMatrix ℂ := by
  rfl

@[simp, grind =]
lemma permutationNetwork_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    permutationNetwork σ i j = if σ i = j then 1 else 0 := by
  simp [permutationNetwork, PEquiv.toMatrix_apply, eq_comm]

@[simp, grind =]
lemma permutationNetwork_refl (n : ℕ) :
    permutationNetwork (Equiv.refl (Fin n)) = 1 := by
  simp [permutationNetwork]

@[simp, grind =]
lemma permutationNetwork_one (n : ℕ) :
    permutationNetwork (1 : Equiv.Perm (Fin n)) = 1 := by
  simp [permutationNetwork]

/-- The permutation matrix representation is contravariant with respect to permutation
composition: $\mathbf{P}_{\sigma \tau} = \mathbf{P}_\tau \mathbf{P}_\sigma$. -/
lemma permutationNetwork_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    permutationNetwork (σ * τ) = permutationNetwork τ * permutationNetwork σ := by
  simp [permutationNetwork]

/-- The transpose of a permutation network is the permutation network of the inverse
permutation. -/
lemma permutationNetwork_transpose {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permutationNetwork σ).transpose = permutationNetwork σ⁻¹ := by
  simp [permutationNetwork]

/-- The conjugate transpose of a permutation network is the permutation network of the inverse
permutation. -/
lemma permutationNetwork_conjTranspose {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permutationNetwork σ).conjTranspose = permutationNetwork σ⁻¹ := by
  simp [permutationNetwork]

/-- A $4$-port hybrid coupler (2 input ports, 2 output ports), represented by its $2 \times 2$
transmission scattering matrix
$\frac{1}{\sqrt{2}} \begin{bmatrix} j & 1 \\ 1 & j \end{bmatrix}$. -/
noncomputable def hybridCoupler : Network 2 :=
  (1 / Real.sqrt 2 : ℂ) • Matrix.of ![![Complex.I, (1 : ℂ)], ![(1 : ℂ), Complex.I]]

lemma hybridCoupler_def :
    hybridCoupler =
      (1 / Real.sqrt 2 : ℂ) • Matrix.of ![![Complex.I, (1 : ℂ)], ![(1 : ℂ), Complex.I]] := by
  rfl

@[simp, grind =]
lemma hybridCoupler_zero_zero :
    hybridCoupler 0 0 = (1 / Real.sqrt 2 : ℂ) * Complex.I := by
  simp [hybridCoupler]

@[simp, grind =]
lemma hybridCoupler_zero_one :
    hybridCoupler 0 1 = (1 / Real.sqrt 2 : ℂ) := by
  simp [hybridCoupler]

@[simp, grind =]
lemma hybridCoupler_one_zero :
    hybridCoupler 1 0 = (1 / Real.sqrt 2 : ℂ) := by
  simp [hybridCoupler]

@[simp, grind =]
lemma hybridCoupler_one_one :
    hybridCoupler 1 1 = (1 / Real.sqrt 2 : ℂ) * Complex.I := by
  simp [hybridCoupler]

/-! ### Series and Parallel Connections -/

/-- The series connection of two $n$-port networks `A` and `B`, where the output ports of `A`
are connected to the input ports of `B`, yielding the transmission scattering matrix `B * A`. -/
def series {n : ℕ} (A B : Network n) : Network n :=
  B * A

lemma series_def {n : ℕ} (A B : Network n) : series A B = B * A := by
  rfl

/-- Series connection of microwave networks is associative. -/
lemma series_assoc {n : ℕ} (A B C : Network n) :
    series (series A B) C = series A (series B C) := by
  simp [series, Matrix.mul_assoc]

@[simp, grind =]
lemma series_one_left {n : ℕ} (A : Network n) : series 1 A = A := by
  simp [series]

@[simp, grind =]
lemma series_one_right {n : ℕ} (A : Network n) : series A 1 = A := by
  simp [series]

/-- The parallel connection of an $n$-port network `A` and an $m$-port network `B`, represented
by the $(n + m) \times (n + m)$ block-diagonal transmission scattering matrix
$\mathrm{diag}(A, B)$. -/
def parallel {n m : ℕ} (A : Network n) (B : Network m) : Network (n + m) :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 0 B)

lemma parallel_def {n m : ℕ} (A : Network n) (B : Network m) :
    parallel A B = Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 0 B) := by
  rfl

@[simp, grind =]
lemma parallel_castAdd_castAdd {n m : ℕ} (A : Network n) (B : Network m) (i j : Fin n) :
    parallel A B (Fin.castAdd m i) (Fin.castAdd m j) = A i j := by
  simp [parallel]

@[simp, grind =]
lemma parallel_castAdd_natAdd {n m : ℕ} (A : Network n) (B : Network m) (i : Fin n) (j : Fin m) :
    parallel A B (Fin.castAdd m i) (Fin.natAdd n j) = 0 := by
  simp [parallel]

@[simp, grind =]
lemma parallel_natAdd_castAdd {n m : ℕ} (A : Network n) (B : Network m) (i : Fin m) (j : Fin n) :
    parallel A B (Fin.natAdd n i) (Fin.castAdd m j) = 0 := by
  simp [parallel]

@[simp, grind =]
lemma parallel_natAdd_natAdd {n m : ℕ} (A : Network n) (B : Network m) (i j : Fin m) :
    parallel A B (Fin.natAdd n i) (Fin.natAdd n j) = B i j := by
  simp [parallel]

/-- Multiplying two block-diagonal parallel networks multiplies their respective diagonal blocks. -/
lemma parallel_mul_parallel {n m : ℕ} (A₁ A₂ : Network n) (B₁ B₂ : Network m) :
    parallel A₁ B₁ * parallel A₂ B₂ = parallel (A₁ * A₂) (B₁ * B₂) := by
  simp [parallel, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]

/-- Series composition distributes over parallel composition of networks of matching port counts. -/
lemma series_parallel {n m : ℕ} (A₁ A₂ : Network n) (B₁ B₂ : Network m) :
    series (parallel A₁ B₁) (parallel A₂ B₂) = parallel (series A₁ A₂) (series B₁ B₂) := by
  simp [series, parallel_mul_parallel]

@[simp, grind =]
lemma parallel_one_one (n m : ℕ) :
    parallel (1 : Network n) (1 : Network m) = 1 := by
  simp [parallel, Matrix.fromBlocks_one]

/-- A parallel connection `parallel A B` decomposes as the series cascade of
`parallel 1 B` followed by `parallel A 1`. -/
lemma parallel_eq_series_parallel_one {n m : ℕ} (A : Network n) (B : Network m) :
    parallel A B = series (parallel (1 : Network n) B) (parallel A (1 : Network m)) := by
  simp [series_parallel]

/-- The parallel connection of two permutation networks is the permutation network of the
sum-congruence permutation on `Fin (n + m)`. -/
lemma parallel_permMatrix {n m : ℕ} (σ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m)) :
    parallel (permutationNetwork σ) (permutationNetwork τ) =
      permutationNetwork (finSumFinEquiv.symm.permCongr.symm (Equiv.Perm.sumCongr σ τ)) := by
  have hne (a : Fin n) (b : Fin m) : Fin.castAdd m a ≠ Fin.natAdd n b := by
    intro h
    have hval := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
    omega
  ext i j
  obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective j
  rcases x with i | i <;> rcases y with j | j
  · simp [parallel, permutationNetwork_apply]
  · simp [parallel, permutationNetwork_apply, hne]
  · simp [parallel, permutationNetwork_apply, (hne _ _).symm]
  · simp [parallel, permutationNetwork_apply]

/-! ### Implementable Networks -/

/-- Inductive predicate characterizing $n$-port transmission scattering matrices implementable
using interconnections, phase shifters, permutation networks, and hybrid couplers connected in
series and in parallel. -/
inductive Implementable : {n : ℕ} → Network n → Prop where
  /-- An ideal $1$-port interconnection is implementable. -/
  | ic : Implementable interconnection
  /-- A $1$-port phase shifter with any phase $\varphi \in \mathbb{R}$ is implementable. -/
  | ps (φ : ℝ) : Implementable (phaseShifter φ)
  /-- An $n$-port permutation network for any port permutation $\sigma \in S_n$ is
  implementable. -/
  | pn {n : ℕ} (σ : Equiv.Perm (Fin n)) : Implementable (permutationNetwork σ)
  /-- A $2$-port hybrid coupler is implementable. -/
  | hc : Implementable hybridCoupler
  /-- The series connection of two implementable $n$-port networks is implementable. -/
  | series {n : ℕ} {A B : Network n} :
      Implementable A → Implementable B → Implementable (series A B)
  /-- The parallel connection of an implementable $n$-port network and an implementable $m$-port
  network is implementable. -/
  | parallel {n m : ℕ} {A : Network n} {B : Network m} :
      Implementable A → Implementable B → Implementable (parallel A B)

/-! ### Section II: $2N \times 2N$ Block Scattering Matrix Model and Physical Properties -/

/-- The output voltage vector $\mathbf{v} = \frac{1}{2} \mathbf{S}_{21} \mathbf{u}$ of a $2n$-port
microwave linear analog computer (MiLAC) with transmission block $\mathbf{S}_{21}$ driven by input
voltage vector $\mathbf{u} \in \mathbb{C}^n$. -/
noncomputable def milacOutput {n : ℕ} (S₂₁ : Network n) (u : Fin n → ℂ) : Fin n → ℂ :=
  (1 / 2 : ℂ) • S₂₁.mulVec u

lemma milacOutput_def {n : ℕ} (S₂₁ : Network n) (u : Fin n → ℂ) :
    milacOutput S₂₁ u = (1 / 2 : ℂ) • S₂₁.mulVec u := by
  rfl

@[simp, grind =]
lemma milacOutput_apply {n : ℕ} (S₂₁ : Network n) (u : Fin n → ℂ) (i : Fin n) :
    milacOutput S₂₁ u i = (1 / 2 : ℂ) * S₂₁.mulVec u i := by
  rfl

/-- A $2n$-port scattering matrix $\mathbf{S}$ partitioned into four $n \times n$ blocks is
*matched* if there is no reflection at the input or output ports, i.e.,
$\mathbf{S}_{11} = \mathbf{0}$ and $\mathbf{S}_{22} = \mathbf{0}$. -/
def IsMatched {n : ℕ} (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) : Prop :=
  S.toBlocks₁₁ = 0 ∧ S.toBlocks₂₂ = 0

lemma isMatched_def {n : ℕ} (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) :
    IsMatched S = (S.toBlocks₁₁ = 0 ∧ S.toBlocks₂₂ = 0) := by
  rfl

@[simp, grind =]
lemma isMatched_iff {n : ℕ} (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) :
    IsMatched S ↔ S.toBlocks₁₁ = 0 ∧ S.toBlocks₂₂ = 0 := by
  exact Iff.rfl

/-- A multiport microwave network with scattering matrix $\mathbf{S}$ is *reciprocal* if its
scattering matrix is symmetric ($\mathbf{S}^T = \mathbf{S}$). -/
def IsReciprocal {m : Type*} (S : Matrix m m ℂ) : Prop :=
  S.IsSymm

lemma isReciprocal_def {m : Type*} (S : Matrix m m ℂ) :
    IsReciprocal S = S.IsSymm := by
  rfl

@[simp, grind =]
lemma isReciprocal_iff {m : Type*} (S : Matrix m m ℂ) :
    IsReciprocal S ↔ S.transpose = S := by
  exact Iff.rfl

/-- A multiport microwave network with scattering matrix $\mathbf{S}$ is *lossless* if its
scattering matrix belongs to Mathlib's canonical unitary group `Matrix.unitaryGroup m ℂ`
($\mathbf{S}^H \mathbf{S} = \mathbf{I}$ and $\mathbf{S} \mathbf{S}^H = \mathbf{I}$). -/
def IsLossless {m : Type*} [Fintype m] [DecidableEq m] (S : Matrix m m ℂ) : Prop :=
  S ∈ Matrix.unitaryGroup m ℂ

lemma isLossless_def {m : Type*} [Fintype m] [DecidableEq m] (S : Matrix m m ℂ) :
    IsLossless S = (S ∈ Matrix.unitaryGroup m ℂ) := by
  rfl

@[simp, grind =]
lemma isLossless_iff {m : Type*} [Fintype m] [DecidableEq m] (S : Matrix m m ℂ) :
    IsLossless S ↔ S ∈ Matrix.unitaryGroup m ℂ := by
  exact Iff.rfl

/-- Equivalent two-sided matrix-product characterization of losslessness (unitarity):
$\mathbf{S}^H \mathbf{S} = \mathbf{I}$ and $\mathbf{S} \mathbf{S}^H = \mathbf{I}$. -/
lemma isLossless_iff_conjTranspose_mul {m : Type*} [Fintype m] [DecidableEq m] (S : Matrix m m ℂ) :
    IsLossless S ↔ S.conjTranspose * S = 1 ∧ S * S.conjTranspose = 1 := by
  simp only [IsLossless, Matrix.mem_unitaryGroup_iff]
  exact ⟨fun h ↦ ⟨Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_unitaryGroup_iff.mpr h), h⟩,
    fun h ↦ h.2⟩

/-- The full $2n \times 2n$ block scattering matrix
$\mathbf{S} = \begin{bmatrix} \mathbf{0} & \bar{\mathbf{S}}^T \\
\bar{\mathbf{S}} & \mathbf{0} \end{bmatrix}$
of a matched and reciprocal $2n$-port microwave network with $n \times n$ transmission scattering
matrix $\bar{\mathbf{S}}$. -/
def matchedReciprocalScattering {n : ℕ} (Sbar : Network n) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  Matrix.fromBlocks 0 Sbar.transpose Sbar 0

lemma matchedReciprocalScattering_def {n : ℕ} (Sbar : Network n) :
    matchedReciprocalScattering Sbar = Matrix.fromBlocks 0 Sbar.transpose Sbar 0 := by
  rfl

@[simp, grind =]
lemma toBlocks₁₁_matchedReciprocalScattering {n : ℕ} (Sbar : Network n) :
    (matchedReciprocalScattering Sbar).toBlocks₁₁ = 0 := by
  rfl

@[simp, grind =]
lemma toBlocks₁₂_matchedReciprocalScattering {n : ℕ} (Sbar : Network n) :
    (matchedReciprocalScattering Sbar).toBlocks₁₂ = Sbar.transpose := by
  rfl

@[simp, grind =]
lemma toBlocks₂₁_matchedReciprocalScattering {n : ℕ} (Sbar : Network n) :
    (matchedReciprocalScattering Sbar).toBlocks₂₁ = Sbar := by
  rfl

@[simp, grind =]
lemma toBlocks₂₂_matchedReciprocalScattering {n : ℕ} (Sbar : Network n) :
    (matchedReciprocalScattering Sbar).toBlocks₂₂ = 0 := by
  rfl

/-- The full $2 \times 2$ scattering matrix $\begin{bmatrix} 0 & 1 \\ 1 & 0 \end{bmatrix}$
of a $2$-port ideal interconnection (Section II-A, Definition 1). -/
def interconnectionScattering : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ :=
  matchedReciprocalScattering interconnection

lemma interconnectionScattering_def :
    interconnectionScattering = matchedReciprocalScattering interconnection := by
  rfl

/-- The full $2 \times 2$ scattering matrix
$\begin{bmatrix} 0 & e^{j\varphi} \\ e^{j\varphi} & 0 \end{bmatrix}$
of a $2$-port phase shifter with phase shift $\varphi$ (Section II-A, Definition 2). -/
noncomputable def phaseShifterScattering (φ : ℝ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ :=
  matchedReciprocalScattering (phaseShifter φ)

lemma phaseShifterScattering_def (φ : ℝ) :
    phaseShifterScattering φ = matchedReciprocalScattering (phaseShifter φ) := by
  rfl

/-- The full $2n \times 2n$ scattering matrix
$\begin{bmatrix} \mathbf{0} & \mathbf{P}_\sigma^T \\ \mathbf{P}_\sigma & \mathbf{0} \end{bmatrix}$
of a $2n$-port permutation network (Section II-A, Definition 3). -/
def permutationNetworkScattering {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  matchedReciprocalScattering (permutationNetwork σ)

lemma permutationNetworkScattering_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permutationNetworkScattering σ = matchedReciprocalScattering (permutationNetwork σ) := by
  rfl

/-- The full $4 \times 4$ scattering matrix of a $4$-port hybrid coupler
(Section II-A, Definition 4). -/
noncomputable def hybridCouplerScattering : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  matchedReciprocalScattering hybridCoupler

lemma hybridCouplerScattering_def :
    hybridCouplerScattering = matchedReciprocalScattering hybridCoupler := by
  rfl

/-! ### Section IV: Layered Architecture Definitions -/

/-- The $n \times n$ diagonal matrix of phases $\mathrm{diag}(e^{j\phi_1}, \ldots, e^{j\phi_n})$,
representing $n$ phase shifters in parallel (`\label{eq:phaseDiag}`). -/
noncomputable def phaseDiagonal {n : ℕ} (φ : Fin n → ℝ) : Network n :=
  Matrix.diagonal (fun i ↦ Complex.exp (φ i * Complex.I))

lemma phaseDiagonal_def {n : ℕ} (φ : Fin n → ℝ) :
    phaseDiagonal φ = Matrix.diagonal (fun i ↦ Complex.exp (φ i * Complex.I)) := by
  rfl

@[simp, grind =]
lemma phaseDiagonal_apply_same {n : ℕ} (φ : Fin n → ℝ) (i : Fin n) :
    phaseDiagonal φ i i = Complex.exp (φ i * Complex.I) := by
  simp [phaseDiagonal]

lemma phaseDiagonal_apply_ne {n : ℕ} (φ : Fin n → ℝ) {i j : Fin n} (h : i ≠ j) :
    phaseDiagonal φ i j = 0 := by
  simp [phaseDiagonal, h]

@[simp]
lemma phaseDiagonal_zero (n : ℕ) :
    phaseDiagonal (0 : Fin n → ℝ) = 1 := by
  ext i j
  by_cases h : i = j
  · subst h; simp [phaseDiagonal]
  · simp [phaseDiagonal, h]

/-- The $2 \times 2$ transmission block
$\frac{1}{\sqrt{2}} \begin{bmatrix} e^{j\theta_{11}} & e^{j\theta_{12}} \\
e^{j\theta_{21}} & e^{j(\pi - \theta_{11} + \theta_{12} + \theta_{21})} \end{bmatrix}$
parameterized by $\theta_{11}, \theta_{12}, \theta_{21} \in \mathbb{R}$
(`\label{eq:Dellc}`, `\label{eq:block}`). -/
noncomputable def block (θ₁₁ θ₁₂ θ₂₁ : ℝ) : Network 2 :=
  (1 / Real.sqrt 2 : ℂ) • Matrix.of
    ![![Complex.exp (θ₁₁ * Complex.I), Complex.exp (θ₁₂ * Complex.I)],
      ![Complex.exp (θ₂₁ * Complex.I),
        Complex.exp ((Real.pi - θ₁₁ + θ₁₂ + θ₂₁) * Complex.I)]]

lemma block_def (θ₁₁ θ₁₂ θ₂₁ : ℝ) :
    block θ₁₁ θ₁₂ θ₂₁ =
      (1 / Real.sqrt 2 : ℂ) • Matrix.of
        ![![Complex.exp (θ₁₁ * Complex.I), Complex.exp (θ₁₂ * Complex.I)],
          ![Complex.exp (θ₂₁ * Complex.I),
            Complex.exp ((Real.pi - θ₁₁ + θ₁₂ + θ₂₁) * Complex.I)]] := by
  rfl

@[simp, grind =]
lemma block_zero_zero (θ₁₁ θ₁₂ θ₂₁ : ℝ) :
    block θ₁₁ θ₁₂ θ₂₁ 0 0 = (1 / Real.sqrt 2 : ℂ) * Complex.exp (θ₁₁ * Complex.I) := by
  simp [block]

@[simp, grind =]
lemma block_zero_one (θ₁₁ θ₁₂ θ₂₁ : ℝ) :
    block θ₁₁ θ₁₂ θ₂₁ 0 1 = (1 / Real.sqrt 2 : ℂ) * Complex.exp (θ₁₂ * Complex.I) := by
  simp [block]

@[simp, grind =]
lemma block_one_zero (θ₁₁ θ₁₂ θ₂₁ : ℝ) :
    block θ₁₁ θ₁₂ θ₂₁ 1 0 = (1 / Real.sqrt 2 : ℂ) * Complex.exp (θ₂₁ * Complex.I) := by
  simp [block]

@[simp, grind =]
lemma block_one_one (θ₁₁ θ₁₂ θ₂₁ : ℝ) :
    block θ₁₁ θ₁₂ θ₂₁ 1 1 =
      (1 / Real.sqrt 2 : ℂ) * Complex.exp ((Real.pi - θ₁₁ + θ₁₂ + θ₂₁) * Complex.I) := by
  simp [block]

/-- The $(2C + S) \times (2C + S)$ block-diagonal transmission matrix combining $C$ blocks of size
$2 \times 2$ on strided port pairs $(c, C + c)$ in parallel with $S$ phase shifts, matching the
Section IV `blockDiagonal` definition. -/
noncomputable def blockDiagonal {C S : ℕ}
    (θ₁₁ θ₁₂ θ₂₁ : Fin C → ℝ) (φ : Fin S → ℝ) : Network (2 * C + S) :=
  parallel
    (Matrix.reindex finProdFinEquiv finProdFinEquiv
      (Matrix.blockDiagonal fun c ↦ block (θ₁₁ c) (θ₁₂ c) (θ₂₁ c)))
    (phaseDiagonal φ)

lemma blockDiagonal_def {C S : ℕ} (θ₁₁ θ₁₂ θ₂₁ : Fin C → ℝ) (φ : Fin S → ℝ) :
    blockDiagonal θ₁₁ θ₁₂ θ₂₁ φ =
      parallel
        (Matrix.reindex finProdFinEquiv finProdFinEquiv
          (Matrix.blockDiagonal fun c ↦ block (θ₁₁ c) (θ₁₂ c) (θ₂₁ c)))
        (phaseDiagonal φ) := by
  rfl

/-- Port equivalence placing the two ports `(i, c) : Fin 2 × Fin C` of the `c`-th $2 \times 2$
block on adjacent indices `2 * c + i` in `Fin (2 * C)`, matching equation `\label{eq:Dell}`. -/
def adjacentBlockEquiv (C : ℕ) : Fin 2 × Fin C ≃ Fin (2 * C) :=
  ((Equiv.prodComm (Fin 2) (Fin C)).trans finProdFinEquiv).trans (finCongr (Nat.mul_comm C 2))

lemma adjacentBlockEquiv_def (C : ℕ) :
    adjacentBlockEquiv C =
      ((Equiv.prodComm (Fin 2) (Fin C)).trans finProdFinEquiv).trans
        (finCongr (Nat.mul_comm C 2)) := by
  rfl

@[simp]
lemma val_adjacentBlockEquiv (C : ℕ) (i : Fin 2) (c : Fin C) :
    (adjacentBlockEquiv C (i, c) : ℕ) = 2 * (c : ℕ) + (i : ℕ) := by
  simp [adjacentBlockEquiv, finProdFinEquiv]
  omega

/-- The $(2C + S) \times (2C + S)$ block-diagonal transmission matrix $\mathbf{D}_\ell$ with
adjacent $2 \times 2$ blocks on port pairs $(2c, 2c + 1)$ followed by $S$ phase shifts,
matching equation `\label{eq:Dell}` verbatim. -/
noncomputable def blockDiagonalAdjacent {C S : ℕ}
    (θ₁₁ θ₁₂ θ₂₁ : Fin C → ℝ) (φ : Fin S → ℝ) : Network (2 * C + S) :=
  parallel
    (Matrix.reindex (adjacentBlockEquiv C) (adjacentBlockEquiv C)
      (Matrix.blockDiagonal fun c ↦ block (θ₁₁ c) (θ₁₂ c) (θ₂₁ c)))
    (phaseDiagonal φ)

lemma blockDiagonalAdjacent_def {C S : ℕ} (θ₁₁ θ₁₂ θ₂₁ : Fin C → ℝ) (φ : Fin S → ℝ) :
    blockDiagonalAdjacent θ₁₁ θ₁₂ θ₂₁ φ =
      parallel
        (Matrix.reindex (adjacentBlockEquiv C) (adjacentBlockEquiv C)
          (Matrix.blockDiagonal fun c ↦ block (θ₁₁ c) (θ₁₂ c) (θ₂₁ c)))
        (phaseDiagonal φ) := by
  rfl

/-- A single layer $\mathbf{P}_\ell \mathbf{D}_\ell$ of an $n$-port layered microwave network,
recording the number of $2 \times 2$ blocks $C$, the number of phase shifters $S$, the block and
phase parameters, the port-count identity $2C + S = n$, and the port permutation $\sigma$. -/
structure Layer (n : ℕ) where
  /-- Number of $2 \times 2$ blocks in the layer. -/
  C : ℕ
  /-- Number of $1 \times 1$ phase shifts in the layer. -/
  S : ℕ
  /-- First phase parameter $\theta_{\ell,c,11}$ of each $2 \times 2$ block. -/
  θ₁₁ : Fin C → ℝ
  /-- Second phase parameter $\theta_{\ell,c,12}$ of each $2 \times 2$ block. -/
  θ₁₂ : Fin C → ℝ
  /-- Third phase parameter $\theta_{\ell,c,21}$ of each $2 \times 2$ block. -/
  θ₂₁ : Fin C → ℝ
  /-- Phase shift $\phi_{\ell,s}$ of each $1 \times 1$ phase shifter. -/
  φ : Fin S → ℝ
  /-- Port-count constraint $2C_\ell + S_\ell = n$. -/
  size : 2 * C + S = n
  /-- Port permutation $\sigma_\ell \in S_n$ defining $\mathbf{P}_\ell$. -/
  σ : Equiv.Perm (Fin n)

/-- The transmission scattering matrix
$\bar{\mathbf{S}} = \mathbf{P}_L \mathbf{D}_L \cdots \mathbf{P}_1 \mathbf{D}_1 \mathbf{P}_0$
of a layered microwave network determined by an initial permutation $\sigma_0$ and a list of layers
ordered from $L$ down to $1$ (`\label{eq:theor}`, Section IV `layered`). -/
noncomputable def layered {n : ℕ} (σ₀ : Equiv.Perm (Fin n)) :
    List (Layer n) → Network n
  | [] => permutationNetwork σ₀
  | layer :: layers =>
      permutationNetwork layer.σ *
      Matrix.reindex (finCongr layer.size) (finCongr layer.size)
        (blockDiagonal layer.θ₁₁ layer.θ₁₂ layer.θ₂₁ layer.φ) *
      layered σ₀ layers

@[simp, grind =]
lemma layered_nil {n : ℕ} (σ₀ : Equiv.Perm (Fin n)) :
    layered σ₀ [] = permutationNetwork σ₀ := by
  rfl

@[simp, grind =]
lemma layered_cons {n : ℕ} (σ₀ : Equiv.Perm (Fin n)) (layer : Layer n) (layers : List (Layer n)) :
    layered σ₀ (layer :: layers) =
      permutationNetwork layer.σ *
      Matrix.reindex (finCongr layer.size) (finCongr layer.size)
        (blockDiagonal layer.θ₁₁ layer.θ₁₂ layer.θ₂₁ layer.φ) *
      layered σ₀ layers := by
  rfl

/-- The layered cascade product
$\bar{\mathbf{S}} = \mathbf{P}_L \mathbf{D}_L \cdots \mathbf{P}_1 \mathbf{D}_1 \mathbf{P}_0$
using the adjacent-port block-diagonal ordering `blockDiagonalAdjacent` of equation
`\label{eq:Dell}`. -/
noncomputable def layeredAdjacent {n : ℕ} (σ₀ : Equiv.Perm (Fin n)) :
    List (Layer n) → Network n
  | [] => permutationNetwork σ₀
  | layer :: layers =>
      permutationNetwork layer.σ *
      Matrix.reindex (finCongr layer.size) (finCongr layer.size)
        (blockDiagonalAdjacent layer.θ₁₁ layer.θ₁₂ layer.θ₂₁ layer.φ) *
      layeredAdjacent σ₀ layers

@[simp, grind =]
lemma layeredAdjacent_nil {n : ℕ} (σ₀ : Equiv.Perm (Fin n)) :
    layeredAdjacent σ₀ [] = permutationNetwork σ₀ := by
  rfl

@[simp, grind =]
lemma layeredAdjacent_cons {n : ℕ} (σ₀ : Equiv.Perm (Fin n)) (layer : Layer n)
    (layers : List (Layer n)) :
    layeredAdjacent σ₀ (layer :: layers) =
      permutationNetwork layer.σ *
      Matrix.reindex (finCongr layer.size) (finCongr layer.size)
        (blockDiagonalAdjacent layer.θ₁₁ layer.θ₁₂ layer.θ₂₁ layer.φ) *
      layeredAdjacent σ₀ layers := by
  rfl

/-- A layer `l : Layer n` has all block and phase parameters in the canonical range $[0, 2\pi)$
as stated in Theorem 1 (`\label{the:1}`, Section II-B). -/
def Layer.InCanonicalRange {n : ℕ} (l : Layer n) : Prop :=
  (∀ c, l.θ₁₁ c ∈ Set.Ico 0 (2 * Real.pi)) ∧
  (∀ c, l.θ₁₂ c ∈ Set.Ico 0 (2 * Real.pi)) ∧
  (∀ c, l.θ₂₁ c ∈ Set.Ico 0 (2 * Real.pi)) ∧
  (∀ s, l.φ s ∈ Set.Ico 0 (2 * Real.pi))

lemma Layer.inCanonicalRange_def {n : ℕ} (l : Layer n) :
    l.InCanonicalRange =
      ((∀ c, l.θ₁₁ c ∈ Set.Ico 0 (2 * Real.pi)) ∧
       (∀ c, l.θ₁₂ c ∈ Set.Ico 0 (2 * Real.pi)) ∧
       (∀ c, l.θ₂₁ c ∈ Set.Ico 0 (2 * Real.pi)) ∧
       (∀ s, l.φ s ∈ Set.Ico 0 (2 * Real.pi))) := by
  rfl

@[simp, grind =]
lemma Layer.inCanonicalRange_iff {n : ℕ} (l : Layer n) :
    l.InCanonicalRange ↔
      (∀ c, l.θ₁₁ c ∈ Set.Ico 0 (2 * Real.pi)) ∧
      (∀ c, l.θ₁₂ c ∈ Set.Ico 0 (2 * Real.pi)) ∧
      (∀ c, l.θ₂₁ c ∈ Set.Ico 0 (2 * Real.pi)) ∧
      (∀ s, l.φ s ∈ Set.Ico 0 (2 * Real.pi)) := by
  exact Iff.rfl

/-- Reduction of a real phase angle $\theta \in \mathbb{R}$ modulo $2\pi$ into $[0, 2\pi)$. -/
noncomputable def canonicalPhase (θ : ℝ) : ℝ :=
  θ - 2 * Real.pi * ⌊θ / (2 * Real.pi)⌋

lemma canonicalPhase_def (θ : ℝ) :
    canonicalPhase θ = θ - 2 * Real.pi * ⌊θ / (2 * Real.pi)⌋ := by
  rfl

/-- Replace all phase angles of a layer `l : Layer n` by their canonical representatives in
$[0, 2\pi)$. -/
noncomputable def Layer.toCanonical {n : ℕ} (l : Layer n) : Layer n where
  C := l.C
  S := l.S
  θ₁₁ := fun c ↦ canonicalPhase (l.θ₁₁ c)
  θ₁₂ := fun c ↦ canonicalPhase (l.θ₁₂ c)
  θ₂₁ := fun c ↦ canonicalPhase (l.θ₂₁ c)
  φ := fun s ↦ canonicalPhase (l.φ s)
  size := l.size
  σ := l.σ

lemma Layer.toCanonical_def {n : ℕ} (l : Layer n) :
    l.toCanonical =
      { C := l.C
        S := l.S
        θ₁₁ := fun c ↦ canonicalPhase (l.θ₁₁ c)
        θ₁₂ := fun c ↦ canonicalPhase (l.θ₁₂ c)
        θ₂₁ := fun c ↦ canonicalPhase (l.θ₂₁ c)
        φ := fun s ↦ canonicalPhase (l.φ s)
        size := l.size
        σ := l.σ } := by
  rfl

end Papers.arxiv_2610_04774

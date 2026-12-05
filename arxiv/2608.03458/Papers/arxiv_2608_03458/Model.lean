module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balázs Hetényi, "Fibonacci number systems
   and the localization criterion in the many-body Aubry-André model", arXiv:2608.03458 (v1),
   https://arxiv.org/abs/2608.03458v1, DOI: https://doi.org/10.1088/1751-8121/ae91a5. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.DiophantineApproximation.BasePhi.RealExpansions
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Int.Fib.Basic

/-!
# Generalized Fibonacci Sequences, Aubry–André Hamiltonian, and Resta Polarization Variance

This module formalizes the physical model and observables of Section 2 (Model and three
numerical example calculations) of Balázs Hetényi, *Fibonacci number systems and the localization
criterion in the many-body Aubry-André model* (`arXiv:2608.03458v1`), using standard Lean axioms:

1. **Generalized Fibonacci sequences (`genFib`)**: Two-step linear recurrences
   $G_{n+2} = G_{n+1} + G_n$ initialized by arbitrary seeds $(G_0, G_1) = (a, b) \in \mathbb{Z}^2$,
   closed-form decomposition $G_{n+1} = b F_{n+1} + a F_n$, and convergence of successive ratios
   $G_{n+1}/G_n \to \varphi$ whenever $b \varphi + a \ne 0$.
2. **Periodic Aubry–André Hamiltonian (`aamMatrix`)**: Single-particle tight-binding Hamiltonian
   on a periodic ring of $L$ sites with nearest-neighbor hopping $-t$ and quasiperiodic on-site
   potential $W \cos(2\pi \alpha j)$, proof of Hermiticity (`aamMatrix_isHermitian`), and
   extraction of real eigenvalues (`aamEigenvalues`) and unitary eigenstates (`aamEigenstates`).
3. **Many-body Slater determinant (`slaterDet`)**: Antisymmetrized $N$-particle determinant wave
   function built from single-particle states, Pauli exchange antisymmetry
   (`slaterDet_swap_particles`), and Pauli exclusion (`slaterDet_eq_zero_of_eq`).
4. **Resta twist, overlap matrix, and polarization variance (`restaTwist`, `restaOverlapMatrix`,
   `restaZ1`, `polarizationVariance`)**: Periodic position operator, unimodular phase invariance
   under lattice site indexing shifts ($j \in \{1,\dots,L\}$ vs. $\{0,\dots,L-1\}$), empty-band
   vanishing, full-band insulating zero variance (`polarizationVariance_fullBand`), and an
   explicit finite-size witness at $L = 5$, $N = 3$ ($\rho = F_4/F_5 = 3/5$).
-/

public section

namespace Papers.arxiv_2608_03458

open scoped Matrix ComplexConjugate
open Filter Topology PaperLib

/-! ### 1. Generalized Fibonacci Sequences -/

/-- Generalized Fibonacci sequence initialized by `(G_0, G_1) = (a, b)` and satisfying the
two-step recurrence `G_{n+2} = G_{n+1} + G_n`. -/
@[expose] def genFib (a b : ℤ) : ℕ → ℤ
  | 0 => a
  | 1 => b
  | n + 2 => genFib a b (n + 1) + genFib a b n

@[simp]
theorem genFib_zero (a b : ℤ) : genFib a b 0 = a := rfl

@[simp]
theorem genFib_one (a b : ℤ) : genFib a b 1 = b := rfl

@[simp]
theorem genFib_add_two (a b : ℤ) (n : ℕ) :
    genFib a b (n + 2) = genFib a b (n + 1) + genFib a b n := rfl

/-- Closed-form expansion of `genFib a b (n + 1)` in terms of standard integer Fibonacci numbers
`Int.fib`. -/
theorem genFib_eq_fib (a b : ℤ) (n : ℕ) :
    genFib a b (n + 1) = b * Int.fib (n + 1) + a * Int.fib n := by
  induction n using Nat.twoStepInduction with
  | zero =>
    simp [Int.fib_one, Int.fib_zero]
  | one =>
    simp [Int.fib_two, Int.fib_one]
  | more k ih0 ih1 =>
    rw [genFib_add_two, ih1, ih0]
    have h1 : Int.fib ((k : ℤ) + 2) = Int.fib (k : ℤ) + Int.fib ((k : ℤ) + 1) :=
      Int.fib_add_two (k : ℤ)
    have h2 : Int.fib ((k : ℤ) + 3) = Int.fib ((k : ℤ) + 1) + Int.fib ((k : ℤ) + 2) := by
      simpa [add_assoc] using Int.fib_add_two ((k : ℤ) + 1)
    push_cast
    ring_nf at h1 h2 ⊢
    rw [h2, h1]
    ring

/-- Closed-form expansion of `genFib a b n` valid for all `n : ℕ`, including `n = 0` via
`Int.fib (-1) = 1`. -/
theorem genFib_eq_fib_sub (a b : ℤ) (n : ℕ) :
    genFib a b n = b * Int.fib n + a * Int.fib ((n : ℤ) - 1) := by
  cases n with
  | zero =>
    have hm1 : Int.fib (-1) = 1 := by decide
    simp [hm1]
  | succ k =>
    simpa [Nat.cast_add, Nat.cast_one] using genFib_eq_fib a b k

/-- For seeds `(1, 1)`, `genFib 1 1 n` recovers the shifted standard Fibonacci number
`Nat.fib (n + 1)`. -/
theorem genFib_one_one_eq_fib (n : ℕ) : genFib 1 1 n = (Nat.fib (n + 1) : ℤ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 =>
    rw [genFib_add_two, ih1, ih0]
    have hf : Nat.fib (k + 2 + 1) = Nat.fib (k + 1) + Nat.fib (k + 1 + 1) := by
      have h := Nat.fib_add_two (n := k + 1)
      have hc : k + 1 + 2 = k + 2 + 1 := by omega
      rwa [hc] at h
    rw [hf]
    push_cast
    ring

/-- Successive ratios `genFib a b (n + 1) / genFib a b n` of any generalized Fibonacci sequence
converge to the golden ratio `Real.goldenRatio` whenever `b * φ + a ≠ 0`. -/
theorem tendsto_genFib_div_succ_atTop {a b : ℤ}
    (hlim : (b : ℝ) * Real.goldenRatio + (a : ℝ) ≠ 0) :
    Tendsto (fun n : ℕ ↦ (genFib a b (n + 1) : ℝ) / (genFib a b n : ℝ))
      atTop (𝓝 Real.goldenRatio) := by
  have hphi_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hphi_ne : Real.goldenRatio ≠ 0 := hphi_pos.ne'
  have hnum : Tendsto (fun m : ℕ ↦
      (b : ℝ) * ((Int.fib ((2 : ℤ) + m) : ℝ) / (Int.fib ((1 : ℤ) + m) : ℝ)) + (a : ℝ))
      atTop (𝓝 ((b : ℝ) * Real.goldenRatio + (a : ℝ))) := by
    have h1 := Real.tendsto_intFib_add_div_intFib_add_atTop 2 1
    have hpow : Real.goldenRatio ^ ((2 : ℤ) - (1 : ℤ)) = Real.goldenRatio := by norm_num
    rw [hpow] at h1
    exact (tendsto_const_nhds.mul h1).add tendsto_const_nhds
  have hden : Tendsto (fun m : ℕ ↦
      (b : ℝ) + (a : ℝ) * ((Int.fib ((0 : ℤ) + m) : ℝ) / (Int.fib ((1 : ℤ) + m) : ℝ)))
      atTop (𝓝 ((b : ℝ) + (a : ℝ) * Real.goldenRatio⁻¹)) := by
    have h0 := Real.tendsto_intFib_add_div_intFib_add_atTop 0 1
    have hpow : Real.goldenRatio ^ ((0 : ℤ) - (1 : ℤ)) = Real.goldenRatio⁻¹ := zpow_neg_one _
    rw [hpow] at h0
    exact tendsto_const_nhds.add (tendsto_const_nhds.mul h0)
  have hden_ne : (b : ℝ) + (a : ℝ) * Real.goldenRatio⁻¹ ≠ 0 := by
    intro hzero
    apply hlim
    calc (b : ℝ) * Real.goldenRatio + (a : ℝ)
        = ((b : ℝ) + (a : ℝ) * Real.goldenRatio⁻¹) * Real.goldenRatio := by
          field_simp [hphi_ne]
      _ = 0 := by rw [hzero, zero_mul]
  have hquot : Tendsto (fun m : ℕ ↦
      ((b : ℝ) * ((Int.fib ((2 : ℤ) + m) : ℝ) / (Int.fib ((1 : ℤ) + m) : ℝ)) + (a : ℝ)) /
      ((b : ℝ) + (a : ℝ) * ((Int.fib ((0 : ℤ) + m) : ℝ) / (Int.fib ((1 : ℤ) + m) : ℝ))))
      atTop (𝓝 Real.goldenRatio) := by
    have hdiv := hnum.div hden hden_ne
    have hval : ((b : ℝ) * Real.goldenRatio + (a : ℝ)) /
        ((b : ℝ) + (a : ℝ) * Real.goldenRatio⁻¹) = Real.goldenRatio := by
      rw [div_eq_iff hden_ne]
      field_simp [hphi_ne]
    rw [hval] at hdiv
    exact hdiv
  rw [← tendsto_add_atTop_iff_nat 1]
  refine hquot.congr fun m ↦ ?_
  have hfib_pos : (0 : ℝ) < (Int.fib ((1 : ℤ) + m) : ℝ) := by
    have hnat : Int.fib ((1 : ℤ) + m) = (Nat.fib (m + 1) : ℤ) := by
      have hcast : ((1 : ℤ) + m) = ((m + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [hcast, Int.fib_natCast]
    rw [hnat]
    exact Nat.cast_pos.mpr (Nat.fib_pos.mpr (Nat.succ_pos m))
  have hfib_ne : (Int.fib ((1 : ℤ) + m) : ℝ) ≠ 0 := hfib_pos.ne'
  have htop_eq : (genFib a b (m + 1 + 1) : ℝ) =
      (b : ℝ) * (Int.fib ((2 : ℤ) + m) : ℝ) + (a : ℝ) * (Int.fib ((1 : ℤ) + m) : ℝ) := by
    rw [genFib_eq_fib a b (m + 1)]
    have h2 : ((m + 1 : ℕ) : ℤ) + 1 = (2 : ℤ) + m := by push_cast; ring
    have h1 : ((m + 1 : ℕ) : ℤ) = (1 : ℤ) + m := by push_cast; ring
    rw [h2, h1]
    push_cast
    ring
  have hbot_eq : (genFib a b (m + 1) : ℝ) =
      (b : ℝ) * (Int.fib ((1 : ℤ) + m) : ℝ) + (a : ℝ) * (Int.fib ((0 : ℤ) + m) : ℝ) := by
    rw [genFib_eq_fib a b m]
    have h1 : (m : ℤ) + 1 = (1 : ℤ) + m := by ring
    rw [h1]
    push_cast
    simp
  rw [htop_eq, hbot_eq]
  field_simp [hfib_ne]

/-- Any generalized Fibonacci sequence with positive integer seeds `a > 0, b > 0` has
successive ratio converging to `Real.goldenRatio`. -/
theorem tendsto_genFib_div_succ_atTop_of_pos {a b : ℤ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun n : ℕ ↦ (genFib a b (n + 1) : ℝ) / (genFib a b n : ℝ))
      atTop (𝓝 Real.goldenRatio) := by
  apply tendsto_genFib_div_succ_atTop
  have ha' : (0 : ℝ) < a := Int.cast_pos.mpr ha
  have hb' : (0 : ℝ) < b := Int.cast_pos.mpr hb
  have hpos : 0 < (b : ℝ) * Real.goldenRatio + (a : ℝ) :=
    add_pos (mul_pos hb' Real.goldenRatio_pos) ha'
  exact hpos.ne'

/-- Standard Fibonacci seeds `(1, 1)` yield successive ratios converging to `Real.goldenRatio`. -/
theorem tendsto_genFib_one_one :
    Tendsto (fun n : ℕ ↦ (genFib 1 1 (n + 1) : ℝ) / (genFib 1 1 n : ℝ))
      atTop (𝓝 Real.goldenRatio) :=
  tendsto_genFib_div_succ_atTop_of_pos zero_lt_one zero_lt_one

/-- Lucas-type seeds `(1, 3)` yield successive ratios converging to `Real.goldenRatio`. -/
theorem tendsto_genFib_one_three :
    Tendsto (fun n : ℕ ↦ (genFib 1 3 (n + 1) : ℝ) / (genFib 1 3 n : ℝ))
      atTop (𝓝 Real.goldenRatio) :=
  tendsto_genFib_div_succ_atTop_of_pos zero_lt_one (by decide)

/-- Generalized seeds `(2, 5)` yield successive ratios converging to `Real.goldenRatio`. -/
theorem tendsto_genFib_two_five :
    Tendsto (fun n : ℕ ↦ (genFib 2 5 (n + 1) : ℝ) / (genFib 2 5 n : ℝ))
      atTop (𝓝 Real.goldenRatio) :=
  tendsto_genFib_div_succ_atTop_of_pos (by decide) (by decide)

/-! ### 2. Periodic Aubry–André Single-Particle Hamiltonian -/

/-- Single-particle Aubry–André tight-binding Hamiltonian matrix on `L` sites with periodic
boundary conditions, nearest-neighbor hopping `-t`, quasiperiodic on-site potential
`W * cos(2 * π * α * (j + 1))` (matching `j = 1, ..., L`), and modulation parameter `α`. -/
@[expose] noncomputable def aamMatrix (L : ℕ) (t W α : ℝ) : Matrix (Fin L) (Fin L) ℂ :=
  Matrix.of fun j k : Fin L ↦
    (if j = k then ((W * Real.cos (2 * Real.pi * α * ((j : ℕ) + 1 : ℝ)) : ℝ) : ℂ) else 0) +
    (if (k : ℕ) = ((j : ℕ) + 1) % L then ((-t : ℝ) : ℂ) else 0) +
    (if (j : ℕ) = ((k : ℕ) + 1) % L then ((-t : ℝ) : ℂ) else 0)

theorem aamMatrix_def (L : ℕ) (t W α : ℝ) :
    aamMatrix L t W α = Matrix.of fun j k : Fin L ↦
      (if j = k then ((W * Real.cos (2 * Real.pi * α * ((j : ℕ) + 1 : ℝ)) : ℝ) : ℂ) else 0) +
      (if (k : ℕ) = ((j : ℕ) + 1) % L then ((-t : ℝ) : ℂ) else 0) +
      (if (j : ℕ) = ((k : ℕ) + 1) % L then ((-t : ℝ) : ℂ) else 0) := rfl

@[simp]
theorem aamMatrix_apply (L : ℕ) (t W α : ℝ) (j k : Fin L) :
    aamMatrix L t W α j k =
      (if j = k then ((W * Real.cos (2 * Real.pi * α * ((j : ℕ) + 1 : ℝ)) : ℝ) : ℂ) else 0) +
      (if (k : ℕ) = ((j : ℕ) + 1) % L then ((-t : ℝ) : ℂ) else 0) +
      (if (j : ℕ) = ((k : ℕ) + 1) % L then ((-t : ℝ) : ℂ) else 0) := rfl

/-- For `L ≥ 2`, the diagonal entry `(j, j)` of `aamMatrix L t W α` is purely the on-site
potential `W * cos(2 * π * α * (j + 1))`. -/
theorem aamMatrix_diag_of_two_le {L : ℕ} (hL : 2 ≤ L) (t W α : ℝ) (j : Fin L) :
    aamMatrix L t W α j j =
      ((W * Real.cos (2 * Real.pi * α * ((j : ℕ) + 1 : ℝ)) : ℝ) : ℂ) := by
  have hmod : ((j : ℕ) + 1) % L ≠ (j : ℕ) := by
    intro heq
    have hlt : (j : ℕ) < L := j.isLt
    by_cases hwrap : (j : ℕ) + 1 < L
    · rw [Nat.mod_eq_of_lt hwrap] at heq
      omega
    · have hjL : (j : ℕ) + 1 = L := by omega
      rw [hjL, Nat.mod_self] at heq
      omega
  simp [aamMatrix_apply, Ne.symm hmod]

/-- The periodic Aubry–André Hamiltonian matrix is Hermitian for all system sizes `L` and
real parameters `t, W, α`. -/
theorem aamMatrix_isHermitian (L : ℕ) (t W α : ℝ) :
    (aamMatrix L t W α).IsHermitian := by
  ext j k
  simp only [Matrix.conjTranspose_apply, aamMatrix_apply]
  have hstar_ite (P : Prop) [Decidable P] (r : ℝ) :
      star (if P then (r : ℂ) else 0) = if P then (r : ℂ) else 0 := by
    by_cases hP : P
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hP h)]
      exact Complex.conj_ofReal r
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hP), star_zero]
  have hdiag :
      star (if k = j then ((W * Real.cos (2 * Real.pi * α * ((k : ℕ) + 1 : ℝ)) : ℝ) : ℂ)
        else 0) =
      if j = k then ((W * Real.cos (2 * Real.pi * α * ((j : ℕ) + 1 : ℝ)) : ℝ) : ℂ)
        else 0 := by
    by_cases hjk : j = k
    · subst hjk
      exact hstar_ite (j = j) _
    · have hkj : k ≠ j := Ne.symm hjk
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hkj),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hjk), star_zero]
  have hhop1 := hstar_ite ((j : ℕ) = ((k : ℕ) + 1) % L) (-t)
  have hhop2 := hstar_ite ((k : ℕ) = ((j : ℕ) + 1) % L) (-t)
  rw [star_add, star_add, hdiag, hhop1, hhop2]
  ring

/-- Real single-particle energy eigenvalues of `aamMatrix L t W α` via the spectral theorem for
Hermitian matrices. -/
noncomputable def aamEigenvalues (L : ℕ) (t W α : ℝ) : Fin L → ℝ :=
  (aamMatrix_isHermitian L t W α).eigenvalues

/-- Unitary matrix whose columns form an orthonormal eigenbasis of `aamMatrix L t W α`. -/
noncomputable def aamEigenstates (L : ℕ) (t W α : ℝ) : Matrix (Fin L) (Fin L) ℂ :=
  ((aamMatrix_isHermitian L t W α).eigenvectorUnitary : Matrix (Fin L) (Fin L) ℂ)

theorem aamEigenstates_mem_unitaryGroup (L : ℕ) (t W α : ℝ) :
    aamEigenstates L t W α ∈ Matrix.unitaryGroup (Fin L) ℂ :=
  ((aamMatrix_isHermitian L t W α).eigenvectorUnitary).property

theorem aamEigenstates_conjTranspose_mul_self (L : ℕ) (t W α : ℝ) :
    (aamEigenstates L t W α)ᴴ * aamEigenstates L t W α = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp (aamEigenstates_mem_unitaryGroup L t W α)

theorem aamEigenstates_mul_conjTranspose_self (L : ℕ) (t W α : ℝ) :
    aamEigenstates L t W α * (aamEigenstates L t W α)ᴴ = 1 :=
  Matrix.mem_unitaryGroup_iff.mp (aamEigenstates_mem_unitaryGroup L t W α)

/-- Eigenvalue equation: each column `j` of `aamEigenstates L t W α` is an eigenvector of
`aamMatrix L t W α` with real eigenvalue `aamEigenvalues L t W α j`. -/
theorem aamMatrix_mulVec_eigenstate (L : ℕ) (t W α : ℝ) (j : Fin L) :
    aamMatrix L t W α *ᵥ (fun i : Fin L ↦ aamEigenstates L t W α i j) =
      (aamEigenvalues L t W α j : ℂ) • (fun i : Fin L ↦ aamEigenstates L t W α i j) := by
  have hcol : (fun i : Fin L ↦ aamEigenstates L t W α i j) =
      ⇑((aamMatrix_isHermitian L t W α).eigenvectorBasis j) := by
    ext i
    exact (aamMatrix_isHermitian L t W α).eigenvectorUnitary_apply i j
  rw [hcol]
  simpa [aamEigenvalues] using (aamMatrix_isHermitian L t W α).mulVec_eigenvectorBasis j

/-- Spectral decomposition: `aamEigenstates L t W α` diagonalizes `aamMatrix L t W α` with
diagonal entries `aamEigenvalues L t W α`. -/
theorem aamEigenstates_diagonalize (L : ℕ) (t W α : ℝ) :
    (aamEigenstates L t W α)ᴴ * aamMatrix L t W α * aamEigenstates L t W α =
      Matrix.diagonal (RCLike.ofReal ∘ aamEigenvalues L t W α) := by
  have hspec := (aamMatrix_isHermitian L t W α).conjStarAlgAut_star_eigenvectorUnitary
  simpa [Unitary.conjStarAlgAut_apply, aamEigenstates, aamEigenvalues,
    Matrix.star_eq_conjTranspose] using hspec

/-- Occupied single-particle states obtained by selecting the `N ≤ L` eigenstates indexed by
`Fin.castLE hNL`. -/
noncomputable def aamOccupiedStates {L N : ℕ} (t W α : ℝ) (hNL : N ≤ L) :
    Fin N → Fin L → ℂ :=
  fun a j ↦ aamEigenstates L t W α j (Fin.castLE hNL a)

/-- The `N ≤ L` occupied eigenstates `aamOccupiedStates t W α hNL` are orthonormal on the
`L`-site lattice. -/
theorem aamOccupiedStates_orthonormal {L N : ℕ} (t W α : ℝ) (hNL : N ≤ L) (a b : Fin N) :
    (∑ j : Fin L, star (aamOccupiedStates t W α hNL a j) * aamOccupiedStates t W α hNL b j) =
      if a = b then 1 else 0 := by
  have horth := congr_fun (congr_fun (aamEigenstates_conjTranspose_mul_self L t W α)
    (Fin.castLE hNL a)) (Fin.castLE hNL b)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
    Fin.castLE_inj] at horth
  exact horth

/-! ### 3. Many-Body Slater Determinant -/

/-- `N × N` orbital evaluation matrix `[Φ_λ(j_μ)]` underlying the `N`-particle Slater
determinant wave function. -/
@[expose] def slaterMatrix {L N : ℕ} (Φ : Fin N → Fin L → ℂ) (j : Fin N → Fin L) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun lam mu : Fin N ↦ Φ lam (j mu)

/-- Many-body Slater determinant wave function `Ψ(j_1, ..., j_N) = Det [Φ_λ(j_μ)]` for `N`
spinless fermions on an `L`-site lattice. -/
@[expose] def slaterDet {L N : ℕ} (Φ : Fin N → Fin L → ℂ) (j : Fin N → Fin L) : ℂ :=
  Matrix.det (slaterMatrix Φ j)

theorem slaterDet_def {L N : ℕ} (Φ : Fin N → Fin L → ℂ) (j : Fin N → Fin L) :
    slaterDet Φ j = Matrix.det (Matrix.of fun lam mu : Fin N ↦ Φ lam (j mu)) := rfl

/-- Permuting particle coordinates multiplies `slaterDet` by the sign of the permutation. -/
theorem slaterDet_permute_particles {L N : ℕ} (Φ : Fin N → Fin L → ℂ) (j : Fin N → Fin L)
    (σ : Equiv.Perm (Fin N)) :
    slaterDet Φ (j ∘ σ) = (Equiv.Perm.sign σ : ℂ) * slaterDet Φ j := by
  have hmat : slaterMatrix Φ (j ∘ σ) = (slaterMatrix Φ j).submatrix id σ := by
    ext lam mu
    rfl
  rw [slaterDet, hmat, Matrix.det_permute', slaterDet]

/-- Swapping two distinct particles `μ ≠ ν` negates `slaterDet` (fermionic exchange
antisymmetry). -/
theorem slaterDet_swap_particles {L N : ℕ} (Φ : Fin N → Fin L → ℂ) (j : Fin N → Fin L)
    {μ ν : Fin N} (hμν : μ ≠ ν) :
    slaterDet Φ (j ∘ Equiv.swap μ ν) = -slaterDet Φ j := by
  rw [slaterDet_permute_particles, Equiv.Perm.sign_swap hμν]
  simp

/-- Pauli exclusion principle: if two distinct particles occupy the same lattice site
(`j μ = j ν` for `μ ≠ ν`), the Slater determinant vanishes identically. -/
theorem slaterDet_eq_zero_of_eq {L N : ℕ} (Φ : Fin N → Fin L → ℂ) (j : Fin N → Fin L)
    {μ ν : Fin N} (hμν : μ ≠ ν) (hj : j μ = j ν) :
    slaterDet Φ j = 0 := by
  apply Matrix.det_zero_of_column_eq hμν
  intro lam
  simp [slaterMatrix, hj]

/-- For `N = 0` particles, the empty Slater determinant equals `1`. -/
theorem slaterDet_zero_particles {L : ℕ} (Φ : Fin 0 → Fin L → ℂ) (j : Fin 0 → Fin L) :
    slaterDet Φ j = 1 :=
  Matrix.det_isEmpty

/-! ### 4. Resta Twist, Overlap Matrix, and Polarization Variance -/

/-- Resta periodic position phase factor `exp(i * (2 * π / L) * (j + 1))` at lattice site
`j : Fin L` (corresponding to `j + 1 ∈ {1, ..., L}`). -/
@[expose] noncomputable def restaTwist (L : ℕ) (j : Fin L) : ℂ :=
  Complex.exp (Complex.I * (2 * Real.pi / (L : ℝ)) * ((j : ℕ) + 1 : ℝ))

theorem restaTwist_def (L : ℕ) :
    restaTwist L = fun j : Fin L ↦
      Complex.exp (Complex.I * (2 * Real.pi / (L : ℝ)) * ((j : ℕ) + 1 : ℝ)) := rfl

@[simp]
theorem restaTwist_apply (L : ℕ) (j : Fin L) :
    restaTwist L j =
      Complex.exp (Complex.I * (2 * Real.pi / (L : ℝ)) * ((j : ℕ) + 1 : ℝ)) := rfl

/-- Every Resta twist factor lies on the unit circle (`‖restaTwist L j‖ = 1`). -/
theorem norm_restaTwist (L : ℕ) (j : Fin L) : ‖restaTwist L j‖ = 1 := by
  rw [restaTwist_apply]
  have hexp : Complex.I * (2 * Real.pi / (L : ℝ)) * ((j : ℕ) + 1 : ℝ) =
      Complex.I * (((2 * Real.pi / (L : ℝ)) * ((j : ℕ) + 1 : ℝ) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hexp, Complex.norm_exp_I_mul_ofReal]

/-- Resta single-particle overlap matrix
`U^{(1)}_{λ, λ'} = ∑_{j=1}^L φ^*_λ(j) exp(i 2π j / L) φ_{λ'}(j)`. -/
@[expose] noncomputable def restaOverlapMatrix {L N : ℕ} (Φ : Fin N → Fin L → ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun a b : Fin N ↦ ∑ j : Fin L, star (Φ a j) * restaTwist L j * Φ b j

theorem restaOverlapMatrix_def {L N : ℕ} (Φ : Fin N → Fin L → ℂ) :
    restaOverlapMatrix Φ =
      Matrix.of fun a b : Fin N ↦ ∑ j : Fin L, star (Φ a j) * restaTwist L j * Φ b j := rfl

@[simp]
theorem restaOverlapMatrix_apply {L N : ℕ} (Φ : Fin N → Fin L → ℂ) (a b : Fin N) :
    restaOverlapMatrix Φ a b = ∑ j : Fin L, star (Φ a j) * restaTwist L j * Φ b j := rfl

/-- Resta polarization expectation amplitude `Z_1 = Det [U^{(1)}]`. -/
@[expose] noncomputable def restaZ1 {L N : ℕ} (Φ : Fin N → Fin L → ℂ) : ℂ :=
  Matrix.det (restaOverlapMatrix Φ)

theorem restaZ1_def {L N : ℕ} (Φ : Fin N → Fin L → ℂ) :
    restaZ1 Φ = Matrix.det (restaOverlapMatrix Φ) := rfl

/-- Centered and normalized second moment (variance) of the Resta polarization,
`M_2 = (L^2 / (2 * π^2 * N)) * (1 - |Z_1|)`. -/
@[expose] noncomputable def polarizationVariance {L N : ℕ} (Φ : Fin N → Fin L → ℂ) : ℝ :=
  ((L : ℝ) ^ 2 / (2 * Real.pi ^ 2 * (N : ℝ))) * (1 - ‖restaZ1 Φ‖)

theorem polarizationVariance_def {L N : ℕ} (Φ : Fin N → Fin L → ℂ) :
    polarizationVariance Φ =
      ((L : ℝ) ^ 2 / (2 * Real.pi ^ 2 * (N : ℝ))) * (1 - ‖restaZ1 Φ‖) := rfl

/-- Zero-indexed Resta twist `exp(i * (2 * π / L) * j)` for `j ∈ {0, ..., L - 1}`. -/
@[expose] noncomputable def restaTwistZeroIndexed (L : ℕ) (j : Fin L) : ℂ :=
  Complex.exp (Complex.I * (2 * Real.pi / (L : ℝ)) * (j : ℕ))

/-- Zero-indexed Resta overlap matrix. -/
@[expose] noncomputable def restaOverlapMatrixZeroIndexed {L N : ℕ} (Φ : Fin N → Fin L → ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun a b : Fin N ↦
    ∑ j : Fin L, star (Φ a j) * restaTwistZeroIndexed L j * Φ b j

/-- Zero-indexed Resta polarization amplitude `Z_1^{(0)}`. -/
@[expose] noncomputable def restaZ1ZeroIndexed {L N : ℕ} (Φ : Fin N → Fin L → ℂ) : ℂ :=
  Matrix.det (restaOverlapMatrixZeroIndexed Φ)

/-- Zero-indexed polarization variance `M_2^{(0)}`. -/
@[expose] noncomputable def polarizationVarianceZeroIndexed {L N : ℕ} (Φ : Fin N → Fin L → ℂ) : ℝ :=
  ((L : ℝ) ^ 2 / (2 * Real.pi ^ 2 * (N : ℝ))) * (1 - ‖restaZ1ZeroIndexed Φ‖)

/-- Shifting site labels `j ↦ j + 1` multiplies `restaTwist` by the global phase
`exp(i * 2 * π / L)`. -/
theorem restaTwist_eq_phase_mul_zeroIndexed (L : ℕ) (j : Fin L) :
    restaTwist L j =
      Complex.exp (Complex.I * (2 * Real.pi / (L : ℝ))) * restaTwistZeroIndexed L j := by
  rw [restaTwist_apply, restaTwistZeroIndexed, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Shifting site labels `j ↦ j + 1` scales `restaOverlapMatrix` by the unimodular scalar
`exp(i * 2 * π / L)`. -/
theorem restaOverlapMatrix_eq_phase_smul_zeroIndexed {L N : ℕ} (Φ : Fin N → Fin L → ℂ) :
    restaOverlapMatrix Φ =
      Complex.exp (Complex.I * (2 * Real.pi / (L : ℝ))) •
        restaOverlapMatrixZeroIndexed Φ := by
  ext a b
  simp only [restaOverlapMatrix_apply, restaOverlapMatrixZeroIndexed, Matrix.smul_apply,
    Matrix.of_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [restaTwist_eq_phase_mul_zeroIndexed]
  ring

/-- Shifting site labels `j ↦ j + 1` multiplies `restaZ1` by `exp(i * 2 * π / L)^N`. -/
theorem restaZ1_eq_phase_pow_mul_zeroIndexed {L N : ℕ} (Φ : Fin N → Fin L → ℂ) :
    restaZ1 Φ =
      Complex.exp (Complex.I * (2 * Real.pi / (L : ℝ))) ^ N * restaZ1ZeroIndexed Φ := by
  rw [restaZ1_def, restaOverlapMatrix_eq_phase_smul_zeroIndexed, Matrix.det_smul,
    Fintype.card_fin]
  rfl

/-- `‖restaZ1 Φ‖` is invariant under shifting site labels between `{1, ..., L}` and
`{0, ..., L - 1}`. -/
theorem norm_restaZ1_eq_zeroIndexed {L N : ℕ} (Φ : Fin N → Fin L → ℂ) :
    ‖restaZ1 Φ‖ = ‖restaZ1ZeroIndexed Φ‖ := by
  rw [restaZ1_eq_phase_pow_mul_zeroIndexed, norm_mul, norm_pow]
  have hphase : Complex.I * (2 * Real.pi / (L : ℝ)) =
      Complex.I * ((2 * Real.pi / (L : ℝ) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hphase, Complex.norm_exp_I_mul_ofReal, one_pow, one_mul]

/-- The polarization variance `M_2` is invariant under shifting site labels between
`{1, ..., L}` and `{0, ..., L - 1}`. -/
theorem polarizationVariance_eq_zeroIndexed {L N : ℕ} (Φ : Fin N → Fin L → ℂ) :
    polarizationVariance Φ = polarizationVarianceZeroIndexed Φ := by
  rw [polarizationVariance_def, polarizationVarianceZeroIndexed, norm_restaZ1_eq_zeroIndexed]

/-- For `N = 0` particles, `restaZ1` equals `1`. -/
theorem restaZ1_empty (L : ℕ) (Φ : Fin 0 → Fin L → ℂ) : restaZ1 Φ = 1 :=
  Matrix.det_isEmpty

/-- For `N = 0` particles, `polarizationVariance` equals `0`. -/
theorem polarizationVariance_empty (L : ℕ) (Φ : Fin 0 → Fin L → ℂ) :
    polarizationVariance Φ = 0 := by
  simp [polarizationVariance_def, restaZ1_empty]

/-- For a completely filled band (`N = L`) using the full eigenbasis `aamEigenstates L t W α`,
the Resta overlap matrix equals `Uᴴ * diagonal(restaTwist L) * U`. -/
theorem restaOverlapMatrix_fullBand (L : ℕ) (t W α : ℝ) :
    restaOverlapMatrix (fun a j : Fin L ↦ aamEigenstates L t W α j a) =
      (aamEigenstates L t W α)ᴴ * Matrix.diagonal (restaTwist L) * aamEigenstates L t W α := by
  ext a b
  simp only [restaOverlapMatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.diagonal_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single j]
  · simp [mul_assoc]
  · intro k _ hkj
    simp [hkj]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- For a completely filled band (`N = L`), `‖restaZ1‖ = 1`. -/
theorem norm_restaZ1_fullBand (L : ℕ) (t W α : ℝ) :
    ‖restaZ1 (fun a j : Fin L ↦ aamEigenstates L t W α j a)‖ = 1 := by
  rw [restaZ1_def, restaOverlapMatrix_fullBand, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_conjTranspose, Matrix.det_diagonal]
  have hunit : (aamEigenstates L t W α)ᴴ * aamEigenstates L t W α = 1 :=
    aamEigenstates_conjTranspose_mul_self L t W α
  have hdet_u : ‖(aamEigenstates L t W α).det‖ = 1 := by
    have hmul : star (aamEigenstates L t W α).det * (aamEigenstates L t W α).det = 1 := by
      rw [← Matrix.det_conjTranspose, ← Matrix.det_mul, hunit, Matrix.det_one]
    have hsq : ‖(aamEigenstates L t W α).det‖ ^ 2 = 1 := by
      have hnorm := congr_arg norm hmul
      rw [norm_mul, norm_star, norm_one] at hnorm
      linarith [sq ‖(aamEigenstates L t W α).det‖]
    nlinarith [norm_nonneg (aamEigenstates L t W α).det]
  rw [norm_mul, norm_mul, norm_star, norm_prod, hdet_u]
  have hprod : ∏ b : Fin L, ‖restaTwist L b‖ = 1 :=
    Finset.prod_eq_one fun i _ ↦ norm_restaTwist L i
  rw [hprod, one_mul, one_mul]

/-- A completely filled band (`N = L`) is insulating with zero polarization variance
`polarizationVariance = 0`. -/
theorem polarizationVariance_fullBand (L : ℕ) (t W α : ℝ) :
    polarizationVariance (fun a j : Fin L ↦ aamEigenstates L t W α j a) = 0 := by
  simp [polarizationVariance_def, norm_restaZ1_fullBand]

/-- Concrete finite-size witness at `L = 5, N = 3` (`ρ = 3/5 = F_4/F_5`) with hopping `t = 1`,
potential `W = 2`, and rational approximant `α = F_6 / F_5 = 8 / 5`: the occupied eigenstates
are orthonormal, satisfy Pauli exclusion, and yield the Resta polarization variance
`M_2 = (25 / (6 * π^2)) * (1 - ‖Z_1‖)`. -/
theorem witness_fib5_filling3 :
    let α : ℝ := (Nat.fib 6 : ℝ) / Nat.fib 5
    let Φ : Fin 3 → Fin 5 → ℂ := aamOccupiedStates (L := 5) (N := 3) 1 2 α (by decide)
    (∀ a b : Fin 3, (∑ j : Fin 5, star (Φ a j) * Φ b j) = if a = b then 1 else 0) ∧
    (∀ j : Fin 3 → Fin 5, j 0 = j 1 → slaterDet Φ j = 0) ∧
    polarizationVariance Φ = ((5 : ℝ) ^ 2 / (2 * Real.pi ^ 2 * 3)) * (1 - ‖restaZ1 Φ‖) := by
  intro α Φ
  refine ⟨?_, ?_, ?_⟩
  · exact aamOccupiedStates_orthonormal 1 2 α (by decide)
  · intro j hj
    exact slaterDet_eq_zero_of_eq Φ j (by decide) hj
  · rfl

end Papers.arxiv_2608_03458

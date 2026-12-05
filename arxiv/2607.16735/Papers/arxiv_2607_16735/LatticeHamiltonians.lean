module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathieu Gaudreault, "Approximate
   thermodynamics of the two-dimensional Ising model in an external magnetic field",
   arXiv:2607.16735 (v1), https://arxiv.org/abs/2607.16735v1, DOI:
   https://doi.org/10.1088/1751-8121/adcd32. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.StatisticalMechanics.IsingModel

/-!
# Periodic Lattice Navigation, Coupling Matrices, and Normalized Ising Observables

Exact periodic lattice navigation on `Fin n`, symmetric nearest-neighbor coupling matrices for the
1D spin chain (`chainCouplingMatrix`) and 2D square torus (`torusCouplingMatrix`), explicit 1D and
row-decomposed 2D Ising Hamiltonians and partition functions, and normalized per-spin observables
`meanSpin` and `energyPerSpin` for Mathieu Gaudreault, *Approximate thermodynamics of the
two-dimensional Ising model in an external magnetic field* (`arXiv:2607.16735v1`,
`manuscript_v6.0.tex`).

## Main declarations

- **Cyclic lattice navigation**: `cyclicSucc`, `cyclicPred`, `cyclicEquiv`,
  `bijective_cyclicSucc`, `bijective_cyclicPred`, `cyclicSucc_eq_iff`,
  `cyclicNeighbors_pairwise_ne`.
- **Periodic coupling matrices**: `chainCouplingMatrix`, `isSymm_chainCouplingMatrix`,
  `isFerromagnetic_chainCouplingMatrix`, `chainCouplingMatrix_apply_of_three_le`,
  `torusCouplingMatrix`, `isSymm_torusCouplingMatrix`, `isFerromagnetic_torusCouplingMatrix`.
- **Periodic 1D and 2D Hamiltonians & partitions**: `ising1DEnergy`,
  `ising1DEnergy_eq_isingHamiltonian`, `isingPartition_chainCouplingMatrix`, `ising2DRowEnergy`,
  `ising2DColEnergy`, `ising2DEnergy`, `ising2DEnergy_eq_isingHamiltonian`,
  `isingPartition_torusCouplingMatrix`.
- **Normalized per-spin observables**: `meanSpin`, `meanSpin_const_true`, `meanSpin_const_false`,
  `meanSpin_fin`, `meanSpin_prod`, `energyPerSpin`, `energyPerSpin_zero`,
  `energyPerSpin_chainCouplingMatrix`, `energyPerSpin_torusCouplingMatrix`.

## Source correspondence

In `manuscript_v6.0.tex`:
- Section II (`lines 74–78`): `chainCouplingMatrix`,
  `torusCouplingMatrix`, `ising1DEnergy_eq_isingHamiltonian`, `ising2DEnergy_eq_isingHamiltonian`.
- Section III.A (`lines 109–122`):
  `ising2DRowEnergy`, `ising2DColEnergy`, `ising2DEnergy`, `ising2DEnergy_eq_isingHamiltonian`,
  `isingPartition_torusCouplingMatrix`.
- Section IV (`lines 376–386`): `meanSpin`, `meanSpin_prod`, `energyPerSpin`,
  `energyPerSpin_torusCouplingMatrix`.
- Supplementary Material (`lines 728–737`, and `lines 865–874`): `ising1DEnergy`,
  `ising1DEnergy_eq_isingHamiltonian`, `isingPartition_chainCouplingMatrix`, `meanSpin_fin`,
  `energyPerSpin_chainCouplingMatrix`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_16735

open ProbabilityTheory Finset Matrix MeasureTheory
open scoped ENNReal NNReal

/-! ### Cyclic lattice navigation and periodic coupling matrices -/

section CyclicLattice

/-- Cyclic successor $i \mapsto (i + 1) \bmod n$ on `Fin n` for $n \ge 1$. -/
def cyclicSucc (n : ℕ) [NeZero n] (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩

/-- Definitional unfolding of `cyclicSucc`. -/
theorem cyclicSucc_def (n : ℕ) [NeZero n] (i : Fin n) :
    cyclicSucc n i = ⟨(i.val + 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩ := rfl

@[simp, grind =]
theorem val_cyclicSucc (n : ℕ) [NeZero n] (i : Fin n) :
    (cyclicSucc n i).val = (i.val + 1) % n := rfl

/-- Cyclic predecessor $i \mapsto (i + n - 1) \bmod n$ on `Fin n` for $n \ge 1$. -/
def cyclicPred (n : ℕ) [NeZero n] (i : Fin n) : Fin n :=
  ⟨(i.val + n - 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩

/-- Definitional unfolding of `cyclicPred`. -/
theorem cyclicPred_def (n : ℕ) [NeZero n] (i : Fin n) :
    cyclicPred n i = ⟨(i.val + n - 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩ := rfl

@[simp, grind =]
theorem val_cyclicPred (n : ℕ) [NeZero n] (i : Fin n) :
    (cyclicPred n i).val = (i.val + n - 1) % n := rfl

/-- `cyclicSucc` is a right inverse to `cyclicPred` on `Fin n`. -/
@[simp, grind =]
theorem cyclicSucc_cyclicPred (n : ℕ) [NeZero n] (i : Fin n) :
    cyclicSucc n (cyclicPred n i) = i := by
  ext
  simp only [val_cyclicSucc, val_cyclicPred, Nat.mod_add_mod]
  have hn : 0 < n := NeZero.pos n
  have h1 : i.val + n - 1 + 1 = i.val + n := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

/-- `cyclicPred` is a left inverse to `cyclicSucc` on `Fin n`. -/
@[simp, grind =]
theorem cyclicPred_cyclicSucc (n : ℕ) [NeZero n] (i : Fin n) :
    cyclicPred n (cyclicSucc n i) = i := by
  ext
  simp only [val_cyclicPred, val_cyclicSucc]
  rcases Nat.lt_or_eq_of_le (show i.val + 1 ≤ n from i.isLt) with hlt | heq
  · rw [Nat.mod_eq_of_lt hlt]
    have h1 : i.val + 1 + n - 1 = i.val + n := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  · rw [heq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]
    omega

/-- Cyclic shift permutation `Fin n ≃ Fin n` pairing `cyclicSucc n` with `cyclicPred n`. -/
def cyclicEquiv (n : ℕ) [NeZero n] : Fin n ≃ Fin n :=
  ⟨cyclicSucc n, cyclicPred n, cyclicPred_cyclicSucc n, cyclicSucc_cyclicPred n⟩

/-- Definitional unfolding of `cyclicEquiv`. -/
theorem cyclicEquiv_def (n : ℕ) [NeZero n] :
    cyclicEquiv n =
      ⟨cyclicSucc n, cyclicPred n, cyclicPred_cyclicSucc n, cyclicSucc_cyclicPred n⟩ := rfl

@[simp, grind =]
theorem cyclicEquiv_apply (n : ℕ) [NeZero n] (i : Fin n) :
    cyclicEquiv n i = cyclicSucc n i := rfl

@[simp, grind =]
theorem cyclicEquiv_symm_apply (n : ℕ) [NeZero n] (i : Fin n) :
    (cyclicEquiv n).symm i = cyclicPred n i := rfl

/-- `cyclicSucc n` is a bijection on `Fin n`. -/
theorem bijective_cyclicSucc (n : ℕ) [NeZero n] : Function.Bijective (cyclicSucc n) :=
  (cyclicEquiv n).bijective

/-- `cyclicPred n` is a bijection on `Fin n`. -/
theorem bijective_cyclicPred (n : ℕ) [NeZero n] : Function.Bijective (cyclicPred n) :=
  (cyclicEquiv n).symm.bijective

/-- Inversion characterization of `cyclicSucc n i = j` via `cyclicPred n`. -/
theorem cyclicSucc_eq_iff (n : ℕ) [NeZero n] (i j : Fin n) :
    cyclicSucc n i = j ↔ i = cyclicPred n j :=
  (cyclicEquiv n).eq_symm_apply.symm

/-- For $n \ge 2$, no site on `Fin n` equals its cyclic successor. -/
theorem cyclicSucc_ne_self {n : ℕ} [NeZero n] (hn : 2 ≤ n) (i : Fin n) :
    cyclicSucc n i ≠ i := by
  intro h
  have hval : (i.val + 1) % n = i.val := congrArg Fin.val h
  rcases Nat.lt_or_eq_of_le (show i.val + 1 ≤ n from i.isLt) with hlt | heq
  · rw [Nat.mod_eq_of_lt hlt] at hval; omega
  · rw [heq, Nat.mod_self] at hval; omega

/-- For $n \ge 2$, no site on `Fin n` equals its cyclic predecessor. -/
theorem cyclicPred_ne_self {n : ℕ} [NeZero n] (hn : 2 ≤ n) (i : Fin n) :
    cyclicPred n i ≠ i := by
  intro h
  have h' : i = cyclicSucc n i := by
    simpa only [cyclicSucc_cyclicPred] using congrArg (cyclicSucc n) h
  exact cyclicSucc_ne_self hn i h'.symm

/-- For $n \ge 3$, the cyclic successor and cyclic predecessor of every site in `Fin n` are
distinct. -/
theorem cyclicSucc_ne_cyclicPred {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) :
    cyclicSucc n i ≠ cyclicPred n i := by
  intro h
  have hi : i.val < n := i.isLt
  have hval : (i.val + 1) % n = (i.val + n - 1) % n := congrArg Fin.val h
  rcases eq_or_ne i.val 0 with hi0 | hi0
  · rw [hi0, zero_add, zero_add, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at hval
    omega
  · have hrhs : (i.val + n - 1) % n = i.val - 1 := by
      have hpred : i.val + n - 1 = (i.val - 1) + n := by omega
      rw [hpred, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hrhs] at hval
    rcases Nat.lt_or_eq_of_le (show i.val + 1 ≤ n from hi) with hlt | heq
    · rw [Nat.mod_eq_of_lt hlt] at hval; omega
    · rw [heq, Nat.mod_self] at hval; omega

/-- For $n \ge 3$, every site $i \in \mathrm{Fin}\,n$ and its two periodic neighbors
`cyclicSucc n i` and `cyclicPred n i` are pairwise distinct. -/
theorem cyclicNeighbors_pairwise_ne {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) :
    i ≠ cyclicSucc n i ∧ i ≠ cyclicPred n i ∧ cyclicSucc n i ≠ cyclicPred n i :=
  ⟨(cyclicSucc_ne_self (by omega) i).symm, (cyclicPred_ne_self (by omega) i).symm,
    cyclicSucc_ne_cyclicPred hn i⟩

/-- Periodic one-dimensional nearest-neighbor coupling matrix on `Fin n` with bond strength
$J \in \mathbb{R}$, summing forward and backward cyclic neighbor incidences. -/
def chainCouplingMatrix (n : ℕ) [NeZero n] (J : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ (if cyclicSucc n i = j then J else 0) + (if cyclicSucc n j = i then J else 0)

/-- Definitional unfolding of `chainCouplingMatrix`. -/
theorem chainCouplingMatrix_def (n : ℕ) [NeZero n] (J : ℝ) :
    chainCouplingMatrix n J = Matrix.of fun i j ↦
      (if cyclicSucc n i = j then J else 0) + (if cyclicSucc n j = i then J else 0) := rfl

@[simp, grind =]
theorem chainCouplingMatrix_apply (n : ℕ) [NeZero n] (J : ℝ) (i j : Fin n) :
    chainCouplingMatrix n J i j =
      (if cyclicSucc n i = j then J else 0) + (if cyclicSucc n j = i then J else 0) := rfl

@[simp, grind =]
theorem chainCouplingMatrix_zero (n : ℕ) [NeZero n] : chainCouplingMatrix n 0 = 0 := by
  ext i j; simp

/-- The periodic 1D chain coupling matrix is symmetric for every $n \ge 1$ and $J \in \mathbb{R}$.
-/
theorem isSymm_chainCouplingMatrix (n : ℕ) [NeZero n] (J : ℝ) :
    (chainCouplingMatrix n J).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ by simp only [chainCouplingMatrix_apply]; ring

/-- Whenever $J \ge 0$, the periodic 1D chain coupling matrix is ferromagnetic. -/
theorem isFerromagnetic_chainCouplingMatrix (n : ℕ) [NeZero n] {J : ℝ} (hJ : 0 ≤ J) :
    IsFerromagnetic (chainCouplingMatrix n J) := by
  rw [isFerromagnetic_iff]
  intro i j _
  rw [chainCouplingMatrix_apply]
  refine add_nonneg ?_ ?_ <;> split_ifs <;> linarith

/-- For $n \ge 3$, `chainCouplingMatrix n J` has simple weight $J$ on distinct forward and backward
neighbors and $0$ elsewhere. -/
theorem chainCouplingMatrix_apply_of_three_le {n : ℕ} [NeZero n] (hn : 3 ≤ n) (J : ℝ)
    (i j : Fin n) :
    chainCouplingMatrix n J i j =
      if j = cyclicSucc n i ∨ j = cyclicPred n i then J else 0 := by
  rw [chainCouplingMatrix_apply]
  simp_rw [cyclicSucc_eq_iff n j i]
  have hne : cyclicSucc n i ≠ cyclicPred n i := cyclicSucc_ne_cyclicPred hn i
  by_cases h1 : cyclicSucc n i = j
  · subst h1; simp [hne]
  · by_cases h2 : j = cyclicPred n i
    · subst h2; simp [h1]
    · simp [h1, Ne.symm h1, h2]

/-- Periodic two-dimensional square-torus nearest-neighbor coupling matrix on
`Fin n × Fin n` with isotropic bond strength $J \in \mathbb{R}$. -/
def torusCouplingMatrix (n : ℕ) [NeZero n] (J : ℝ) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  Matrix.of fun a b ↦
    (if (cyclicSucc n a.1, a.2) = b then J else 0) +
      (if (cyclicSucc n b.1, b.2) = a then J else 0) +
      (if (a.1, cyclicSucc n a.2) = b then J else 0) +
      (if (b.1, cyclicSucc n b.2) = a then J else 0)

/-- Definitional unfolding of `torusCouplingMatrix`. -/
theorem torusCouplingMatrix_def (n : ℕ) [NeZero n] (J : ℝ) :
    torusCouplingMatrix n J = Matrix.of fun a b ↦
      (if (cyclicSucc n a.1, a.2) = b then J else 0) +
        (if (cyclicSucc n b.1, b.2) = a then J else 0) +
        (if (a.1, cyclicSucc n a.2) = b then J else 0) +
        (if (b.1, cyclicSucc n b.2) = a then J else 0) := rfl

@[simp, grind =]
theorem torusCouplingMatrix_apply (n : ℕ) [NeZero n] (J : ℝ) (a b : Fin n × Fin n) :
    torusCouplingMatrix n J a b =
      (if (cyclicSucc n a.1, a.2) = b then J else 0) +
        (if (cyclicSucc n b.1, b.2) = a then J else 0) +
        (if (a.1, cyclicSucc n a.2) = b then J else 0) +
        (if (b.1, cyclicSucc n b.2) = a then J else 0) := rfl

@[simp, grind =]
theorem torusCouplingMatrix_zero (n : ℕ) [NeZero n] : torusCouplingMatrix n 0 = 0 := by
  ext a b; simp

/-- The periodic 2D torus coupling matrix is symmetric for every $n \ge 1$ and $J \in \mathbb{R}$.
-/
theorem isSymm_torusCouplingMatrix (n : ℕ) [NeZero n] (J : ℝ) :
    (torusCouplingMatrix n J).IsSymm :=
  Matrix.IsSymm.ext fun a b ↦ by simp only [torusCouplingMatrix_apply]; ring

/-- Whenever $J \ge 0$, the periodic 2D torus coupling matrix is ferromagnetic. -/
theorem isFerromagnetic_torusCouplingMatrix (n : ℕ) [NeZero n] {J : ℝ} (hJ : 0 ≤ J) :
    IsFerromagnetic (torusCouplingMatrix n J) := by
  rw [isFerromagnetic_iff]
  intro a b _
  rw [torusCouplingMatrix_apply]
  refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_ <;> split_ifs <;> linarith

end CyclicLattice

/-! ### Periodic 1D chain and 2D torus Hamiltonians -/

section PeriodicLatticeHamiltonians

private lemma sum_ite_eq_mul_spin {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → α) (J : ℝ) (s : α → ℝ) :
    (∑ a : α, ∑ b : α, (if f a = b then J else 0) * s a * s b) =
      J * ∑ a : α, s a * s (f a) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp_rw [ite_mul, zero_mul]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_assoc]

private lemma sum_ite_rev_mul_spin {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → α) (J : ℝ) (s : α → ℝ) :
    (∑ a : α, ∑ b : α, (if f b = a then J else 0) * s a * s b) =
      J * ∑ a : α, s a * s (f a) := by
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp_rw [ite_mul, zero_mul]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  ring

/-- Explicit periodic 1D Ising chain interaction energy
$E(\sigma) = -J \sum_{i=0}^{n-1} S_i S_{i+1} - \frac{H}{2} \sum_{i=0}^{n-1} (S_i + S_{i+1})$ with
periodic boundary condition $S_n = S_0$. -/
noncomputable def ising1DEnergy (J H : ℝ) {n : ℕ} [NeZero n] (σ : Fin n → Bool) : ℝ :=
  -J * ∑ i : Fin n, isingSpin (σ i) * isingSpin (σ (cyclicSucc n i)) -
    (H / 2) * ∑ i : Fin n, (isingSpin (σ i) + isingSpin (σ (cyclicSucc n i)))

/-- Definitional unfolding of `ising1DEnergy`. -/
theorem ising1DEnergy_def (J H : ℝ) {n : ℕ} [NeZero n] (σ : Fin n → Bool) :
    ising1DEnergy J H σ =
      -J * ∑ i : Fin n, isingSpin (σ i) * isingSpin (σ (cyclicSucc n i)) -
        (H / 2) * ∑ i : Fin n, (isingSpin (σ i) + isingSpin (σ (cyclicSucc n i))) := rfl

/-- Exact equivalence between the periodic 1D energy `ising1DEnergy` and the canonical
`isingHamiltonian` for `chainCouplingMatrix n J` and uniform field $H$, valid for all $n \ge 1$. -/
theorem ising1DEnergy_eq_isingHamiltonian (J H : ℝ) {n : ℕ} [NeZero n] (σ : Fin n → Bool) :
    ising1DEnergy J H σ = isingHamiltonian (chainCouplingMatrix n J) (fun _ ↦ H) σ := by
  rw [ising1DEnergy_def, isingHamiltonian_def]
  have hquad :
      (∑ i : Fin n, ∑ j : Fin n,
          chainCouplingMatrix n J i j * isingSpin (σ i) * isingSpin (σ j)) =
        2 * (J * ∑ i : Fin n, isingSpin (σ i) * isingSpin (σ (cyclicSucc n i))) := by
    simp_rw [chainCouplingMatrix_apply, add_mul, Finset.sum_add_distrib]
    rw [sum_ite_eq_mul_spin (cyclicSucc n) J (fun i ↦ isingSpin (σ i)),
      sum_ite_rev_mul_spin (cyclicSucc n) J (fun i ↦ isingSpin (σ i))]
    ring
  have hshift : (∑ i : Fin n, isingSpin (σ (cyclicSucc n i))) = ∑ i : Fin n, isingSpin (σ i) :=
    Equiv.sum_comp (cyclicEquiv n) (fun i ↦ isingSpin (σ i))
  rw [hquad, Finset.sum_add_distrib, hshift, ← Finset.mul_sum]
  ring

/-- The canonical partition function `isingPartition` on `chainCouplingMatrix n J` equals the sum of
$\exp(-\beta E(\sigma))$ over all 1D spin configurations $\sigma : \mathrm{Fin}\,n \to
\mathrm{Bool}$. -/
theorem isingPartition_chainCouplingMatrix (β J H : ℝ) (n : ℕ) [NeZero n] :
    isingPartition β (chainCouplingMatrix n J) (fun _ ↦ H) =
      ∑ σ : Fin n → Bool, Real.exp (-β * ising1DEnergy J H σ) := by
  rw [isingPartition_def]
  have huniv :
      @Finset.univ (Fin n → Bool) (Fintype.ofFinite (Fin n → Bool)) = Finset.univ :=
    Subsingleton.elim (Fintype.ofFinite (Fin n → Bool)) inferInstance ▸ rfl
  rw [huniv]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [isingBoltzmannWeight_def, ising1DEnergy_eq_isingHamiltonian]

/-- Row-to-row interaction energy
$E(\sigma, \tau) = -J \sum_{i=0}^{n-1} S_i \tilde{S}_i - \frac{H}{4}\sum_{i=0}^{n-1}(S_i +
\tilde{S}_i)$ between adjacent rows $\sigma, \tau : \mathrm{Fin}\,n \to \mathrm{Bool}$ of an
$n \times n$ square lattice. -/
noncomputable def ising2DRowEnergy (J H : ℝ) {n : ℕ} (σ τ : Fin n → Bool) : ℝ :=
  -J * ∑ i : Fin n, isingSpin (σ i) * isingSpin (τ i) -
    (H / 4) * ∑ i : Fin n, (isingSpin (σ i) + isingSpin (τ i))

/-- Definitional unfolding of `ising2DRowEnergy`. -/
theorem ising2DRowEnergy_def (J H : ℝ) {n : ℕ} (σ τ : Fin n → Bool) :
    ising2DRowEnergy J H σ τ =
      -J * ∑ i : Fin n, isingSpin (σ i) * isingSpin (τ i) -
        (H / 4) * ∑ i : Fin n, (isingSpin (σ i) + isingSpin (τ i)) := rfl

/-- Intra-row periodic interaction energy
$E(\sigma) = -J \sum_{i=0}^{n-1} S_i S_{i+1} - \frac{H}{4}\sum_{i=0}^{n-1}(S_i + S_{i+1})$ within a
single row $\sigma : \mathrm{Fin}\,n \to \mathrm{Bool}$. -/
noncomputable def ising2DColEnergy (J H : ℝ) {n : ℕ} [NeZero n] (σ : Fin n → Bool) : ℝ :=
  -J * ∑ i : Fin n, isingSpin (σ i) * isingSpin (σ (cyclicSucc n i)) -
    (H / 4) * ∑ i : Fin n, (isingSpin (σ i) + isingSpin (σ (cyclicSucc n i)))

/-- Definitional unfolding of `ising2DColEnergy`. -/
theorem ising2DColEnergy_def (J H : ℝ) {n : ℕ} [NeZero n] (σ : Fin n → Bool) :
    ising2DColEnergy J H σ =
      -J * ∑ i : Fin n, isingSpin (σ i) * isingSpin (σ (cyclicSucc n i)) -
        (H / 4) * ∑ i : Fin n, (isingSpin (σ i) + isingSpin (σ (cyclicSucc n i))) := rfl

/-- Total periodic 2D square-torus energy
$E(\sigma) = \sum_{k=0}^{n-1} (E(\sigma^k, \sigma^{k+1}) + E(\sigma^k))$ summed over cyclic rows. -/
noncomputable def ising2DEnergy (J H : ℝ) {n : ℕ} [NeZero n] (σ : Fin n → Fin n → Bool) : ℝ :=
  ∑ k : Fin n, (ising2DRowEnergy J H (σ k) (σ (cyclicSucc n k)) + ising2DColEnergy J H (σ k))

/-- Definitional unfolding of `ising2DEnergy`. -/
theorem ising2DEnergy_def (J H : ℝ) {n : ℕ} [NeZero n] (σ : Fin n → Fin n → Bool) :
    ising2DEnergy J H σ =
      ∑ k : Fin n,
        (ising2DRowEnergy J H (σ k) (σ (cyclicSucc n k)) + ising2DColEnergy J H (σ k)) := rfl

/-- Exact equivalence between the row-decomposed 2D periodic energy `ising2DEnergy` and the
canonical `isingHamiltonian` on `torusCouplingMatrix n J` at `Function.uncurry σ`, valid for all
$n \ge 1$. -/
theorem ising2DEnergy_eq_isingHamiltonian (J H : ℝ) {n : ℕ} [NeZero n]
    (σ : Fin n → Fin n → Bool) :
    ising2DEnergy J H σ =
      isingHamiltonian (torusCouplingMatrix n J) (fun _ ↦ H) (Function.uncurry σ) := by
  set ω : Fin n × Fin n → Bool := Function.uncurry σ
  rw [ising2DEnergy_def, isingHamiltonian_def]
  have hquad :
      (∑ a : Fin n × Fin n, ∑ b : Fin n × Fin n,
          torusCouplingMatrix n J a b * isingSpin (ω a) * isingSpin (ω b)) =
        2 * (J * ∑ k : Fin n, ∑ i : Fin n, isingSpin (σ k i) * isingSpin (σ (cyclicSucc n k) i) +
          J * ∑ k : Fin n, ∑ i : Fin n, isingSpin (σ k i) * isingSpin (σ k (cyclicSucc n i))) := by
    simp_rw [torusCouplingMatrix_apply, add_mul, Finset.sum_add_distrib]
    rw [sum_ite_eq_mul_spin (fun a : Fin n × Fin n ↦ (cyclicSucc n a.1, a.2)) J
        (fun a ↦ isingSpin (ω a)),
      sum_ite_rev_mul_spin (fun a : Fin n × Fin n ↦ (cyclicSucc n a.1, a.2)) J
        (fun a ↦ isingSpin (ω a)),
      sum_ite_eq_mul_spin (fun a : Fin n × Fin n ↦ (a.1, cyclicSucc n a.2)) J
        (fun a ↦ isingSpin (ω a)),
      sum_ite_rev_mul_spin (fun a : Fin n × Fin n ↦ (a.1, cyclicSucc n a.2)) J
        (fun a ↦ isingSpin (ω a))]
    simp only [Fintype.sum_prod_type, ω, Function.uncurry_apply_pair]
    ring
  have hlin :
      (∑ a : Fin n × Fin n, H * isingSpin (ω a)) =
        H * ∑ k : Fin n, ∑ i : Fin n, isingSpin (σ k i) := by
    rw [← Finset.mul_sum, Fintype.sum_prod_type]; rfl
  have hrow_shift :
      (∑ k : Fin n, ∑ i : Fin n, isingSpin (σ (cyclicSucc n k) i)) =
        ∑ k : Fin n, ∑ i : Fin n, isingSpin (σ k i) :=
    Equiv.sum_comp (cyclicEquiv n) (fun k ↦ ∑ i : Fin n, isingSpin (σ k i))
  have hcol_shift : ∀ k : Fin n,
      (∑ i : Fin n, isingSpin (σ k (cyclicSucc n i))) = ∑ i : Fin n, isingSpin (σ k i) :=
    fun k ↦ Equiv.sum_comp (cyclicEquiv n) (fun i ↦ isingSpin (σ k i))
  rw [hquad, hlin]
  simp_rw [ising2DRowEnergy_def, ising2DColEnergy_def, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, hcol_shift]
  rw [hrow_shift]
  ring

/-- Row-transfer factorization of the 2D torus partition function:
$Z = \sum_{\sigma} \prod_{k=0}^{n-1} \exp(-\beta (E(\sigma^k, \sigma^{k+1}) + E(\sigma^k)))$. -/
theorem isingPartition_torusCouplingMatrix (β J H : ℝ) (n : ℕ) [NeZero n] :
    isingPartition β (torusCouplingMatrix n J) (fun _ ↦ H) =
      ∑ σ : Fin n → Fin n → Bool, ∏ k : Fin n,
        Real.exp (-β * (ising2DRowEnergy J H (σ k) (σ (cyclicSucc n k)) +
          ising2DColEnergy J H (σ k))) := by
  rw [isingPartition_def]
  have huniv :
      @Finset.univ (Fin n × Fin n → Bool) (Fintype.ofFinite (Fin n × Fin n → Bool)) =
        Finset.univ :=
    Subsingleton.elim (Fintype.ofFinite (Fin n × Fin n → Bool)) inferInstance ▸ rfl
  rw [huniv, ← Equiv.sum_comp (Equiv.curry (Fin n) (Fin n) Bool).symm]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Equiv.curry_symm_apply, isingBoltzmannWeight_def, ← ising2DEnergy_eq_isingHamiltonian,
    ising2DEnergy_def, Finset.mul_sum, Real.exp_sum]

end PeriodicLatticeHamiltonians

/-! ### Normalized per-spin observables -/

section NormalizedObservables

/-- Normalized configuration magnetization per spin
$\mathcal{S}(\omega) = \frac{1}{|V|} \sum_{x \in V} s(\omega_x)$ on a finite vertex type $V$. -/
noncomputable def meanSpin {V : Type*} [Fintype V] (ω : V → Bool) : ℝ :=
  (∑ x : V, isingSpin (ω x)) / Fintype.card V

/-- Definitional unfolding of `meanSpin`. -/
theorem meanSpin_def {V : Type*} [Fintype V] (ω : V → Bool) :
    meanSpin ω = (∑ x : V, isingSpin (ω x)) / Fintype.card V := rfl

@[simp, grind =]
theorem meanSpin_const_true {V : Type*} [Fintype V] [Nonempty V] :
    meanSpin (fun _ : V ↦ true) = 1 := by
  have hN : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [meanSpin_def, hN]

@[simp, grind =]
theorem meanSpin_const_false {V : Type*} [Fintype V] [Nonempty V] :
    meanSpin (fun _ : V ↦ false) = -1 := by
  have hN : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [meanSpin_def]
  simp only [isingSpin_false, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hN]

/-- Explicit 1D chain expression $\mathcal{S}(\omega) = \frac{1}{n} \sum_{i=0}^{n-1} S_i$ on
`Fin n`. -/
theorem meanSpin_fin {n : ℕ} (ω : Fin n → Bool) :
    meanSpin ω = (1 / (n : ℝ)) * ∑ i : Fin n, isingSpin (ω i) := by
  rw [meanSpin_def, Fintype.card_fin]
  ring

/-- Explicit 2D square-lattice expression
$\mathcal{S}(\omega) = \frac{1}{n^2} \sum_{i, j = 0}^{n-1} S_{i, j}$ on `Fin n × Fin n`. -/
theorem meanSpin_prod {n : ℕ} (ω : Fin n × Fin n → Bool) :
    meanSpin ω = (1 / (n : ℝ) ^ 2) * ∑ i : Fin n, ∑ j : Fin n, isingSpin (ω (i, j)) := by
  rw [meanSpin_def, Fintype.card_prod, Fintype.card_fin, Fintype.sum_prod_type]
  push_cast
  ring

/-- Normalized configuration energy per spin
$\mathcal{E}_{J, H}(\omega) = \frac{1}{|V|} H_{J, H}(\omega)$ on a finite vertex type $V$. -/
noncomputable def energyPerSpin {V : Type*} [Fintype V] (J : Matrix V V ℝ) (H : ℝ)
    (ω : V → Bool) : ℝ :=
  isingHamiltonian J (fun _ ↦ H) ω / Fintype.card V

/-- Definitional unfolding of `energyPerSpin`. -/
theorem energyPerSpin_def {V : Type*} [Fintype V] (J : Matrix V V ℝ) (H : ℝ)
    (ω : V → Bool) :
    energyPerSpin J H ω = isingHamiltonian J (fun _ ↦ H) ω / Fintype.card V := rfl

@[simp, grind =]
theorem energyPerSpin_zero {V : Type*} [Fintype V] (H : ℝ) (ω : V → Bool) :
    energyPerSpin (0 : Matrix V V ℝ) H ω = -H * meanSpin ω := by
  rw [energyPerSpin_def, meanSpin_def, isingHamiltonian_def]
  simp only [Matrix.zero_apply, zero_mul, Finset.sum_const_zero, mul_zero, zero_sub,
    ← Finset.mul_sum]
  ring

/-- On the 1D periodic chain `Fin n`, `energyPerSpin` matches the double-counted two-neighbor sum
$\mathcal{E}(\omega) = -\frac{J}{2n}\sum_{i=0}^{n-1}(S_i S_{i-1} + S_i S_{i+1}) -
\frac{H}{n}\sum_{i=0}^{n-1} S_i$. -/
theorem energyPerSpin_chainCouplingMatrix {n : ℕ} [NeZero n] (J H : ℝ) (ω : Fin n → Bool) :
    energyPerSpin (chainCouplingMatrix n J) H ω =
      -(J / (2 * (n : ℝ))) *
          (∑ i : Fin n,
            (isingSpin (ω i) * isingSpin (ω (cyclicPred n i)) +
              isingSpin (ω i) * isingSpin (ω (cyclicSucc n i)))) -
        (H / (n : ℝ)) * ∑ i : Fin n, isingSpin (ω i) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [energyPerSpin_def, Fintype.card_fin, isingHamiltonian_def]
  have hquad :
      (∑ i : Fin n, ∑ j : Fin n,
          chainCouplingMatrix n J i j * isingSpin (ω i) * isingSpin (ω j)) =
        J * ∑ i : Fin n,
          (isingSpin (ω i) * isingSpin (ω (cyclicPred n i)) +
            isingSpin (ω i) * isingSpin (ω (cyclicSucc n i))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [chainCouplingMatrix_apply, cyclicSucc_eq_iff _ _ i, add_mul, Finset.sum_add_distrib,
      ite_mul, zero_mul]
    simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  rw [hquad, ← Finset.mul_sum]
  field_simp [hn]

/-- On the 2D periodic torus `Fin n × Fin n`, `energyPerSpin` matches the double-counted
four-neighbor sum
$\mathcal{E}(\omega) = -\frac{J}{2n^2}\sum_{i, j=0}^{n-1}(S_{i, j}S_{i-1, j} + S_{i, j}S_{i+1, j}
+ S_{i, j}S_{i, j-1} + S_{i, j}S_{i, j+1}) - \frac{H}{n^2}\sum_{i, j=0}^{n-1} S_{i, j}$. -/
theorem energyPerSpin_torusCouplingMatrix {n : ℕ} [NeZero n] (J H : ℝ)
    (ω : Fin n × Fin n → Bool) :
    energyPerSpin (torusCouplingMatrix n J) H ω =
      -(J / (2 * (n : ℝ) ^ 2)) *
          (∑ i : Fin n, ∑ j : Fin n,
            (isingSpin (ω (i, j)) * isingSpin (ω (cyclicPred n i, j)) +
              isingSpin (ω (i, j)) * isingSpin (ω (cyclicSucc n i, j)) +
              isingSpin (ω (i, j)) * isingSpin (ω (i, cyclicPred n j)) +
              isingSpin (ω (i, j)) * isingSpin (ω (i, cyclicSucc n j)))) -
        (H / (n : ℝ) ^ 2) * ∑ i : Fin n, ∑ j : Fin n, isingSpin (ω (i, j)) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [energyPerSpin_def, Fintype.card_prod, Fintype.card_fin, isingHamiltonian_def]
  have h1 : ∀ a b : Fin n × Fin n,
      (cyclicSucc n b.1, b.2) = a ↔ b = (cyclicPred n a.1, a.2) := fun a b ↦ by
    rw [Prod.ext_iff, Prod.ext_iff, cyclicSucc_eq_iff]
  have h2 : ∀ a b : Fin n × Fin n,
      (b.1, cyclicSucc n b.2) = a ↔ b = (a.1, cyclicPred n a.2) := fun a b ↦ by
    rw [Prod.ext_iff, Prod.ext_iff, cyclicSucc_eq_iff]
  have hquad :
      (∑ a : Fin n × Fin n, ∑ b : Fin n × Fin n,
          torusCouplingMatrix n J a b * isingSpin (ω a) * isingSpin (ω b)) =
        J * ∑ i : Fin n, ∑ j : Fin n,
          (isingSpin (ω (i, j)) * isingSpin (ω (cyclicPred n i, j)) +
            isingSpin (ω (i, j)) * isingSpin (ω (cyclicSucc n i, j)) +
            isingSpin (ω (i, j)) * isingSpin (ω (i, cyclicPred n j)) +
            isingSpin (ω (i, j)) * isingSpin (ω (i, cyclicSucc n j))) := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [torusCouplingMatrix_apply, h1 (i, j), h2 (i, j), add_mul, Finset.sum_add_distrib,
      ite_mul, zero_mul]
    simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  rw [hquad, ← Finset.mul_sum, Fintype.sum_prod_type]
  push_cast
  field_simp [hn]

end NormalizedObservables

end Papers.arxiv_2607_16735

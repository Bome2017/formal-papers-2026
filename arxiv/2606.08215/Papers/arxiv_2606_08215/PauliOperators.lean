module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miroslav Korbelář, Jiří Tolar, "Structure
   of Clifford groups of composite finite quantum systems", arXiv:2606.08215 (v1),
   https://arxiv.org/abs/2606.08215. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Single-Qudit Generalized Pauli Matrices and Weyl Relations

This module formalizes the single-qudit generalized Pauli matrices $P_n, Q_n \in \mathrm{U}(n)$,
the primitive $n$-th root of unity $\omega_n = e^{2\pi i / n}$, scalar unitaries
$\mathrm{U}(1) \cdot I$, the Weyl commutation relations $Q_n^j P_n^i = \omega_n^{ij} P_n^i Q_n^j$,
Hilbert–Schmidt trace orthogonality, and Schur's lemma for $\{P_n, Q_n\}$.

All results in this module are proved unconditionally under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2606.08215».omega`: primitive $n$-th root of unity $\omega_n = e^{2\pi i / n}$.
* `Papers.«arxiv-2606.08215».pauliPMat`, `Papers.«arxiv-2606.08215».pauliQMat`: matrix forms of
  $P_n$ and $Q_n$.
* `Papers.«arxiv-2606.08215».pauliP`, `Papers.«arxiv-2606.08215».pauliQ`: unitary generalized
  Pauli operators $P_n, Q_n \in \mathrm{U}(n)$.
* `Papers.«arxiv-2606.08215».scalarUnit`, `Papers.«arxiv-2606.08215».omegaUnit`: central scalar
  unitaries $z I_\iota$ and $\omega_n I_n$.
* `Papers.«arxiv-2606.08215».pauliQ_zpow_mul_pauliP_zpow`,
  `Papers.«arxiv-2606.08215».pauli_weyl_mul`: general Weyl commutation and product laws.
* `Papers.«arxiv-2606.08215».trace_pauli_ortho`: trace orthogonality of $\{P_n^i Q_n^j\}$.
* `Papers.«arxiv-2606.08215».eq_smul_one_of_comm_pauli`: single-qudit Schur's lemma.

## Source correspondence

* `arXiv:2606.08215v1`, Section 2 (lines 222–240): definitions of $\omega_n$, $P_n$, $Q_n$, the
  Weyl commutation $Q_n P_n = \omega_n P_n Q_n$, and trace orthogonality / Schur irreducibility.
-/

public section

namespace Papers.arxiv_2606_08215

open scoped Matrix

/-! ### Roots of unity and basic character sums -/

/-- The primitive $n$-th root of unity $\omega_n = \exp(2 \pi i / n) \in \mathbb{C}$. -/
noncomputable def omega (n : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / n)

/-- Explicit exponential formula for $\omega_n$. -/
theorem omega_def (n : ℕ) : omega n = Complex.exp (2 * Real.pi * Complex.I / n) := by rfl

/-- Every root of unity $\omega_n$ is nonzero. -/
@[simp]
theorem omega_ne_zero (n : ℕ) : omega n ≠ 0 :=
  Complex.exp_ne_zero _

/-- The $n$-th power of $\omega_n$ equals $1$ for $n \neq 0$. -/
@[simp]
theorem omega_pow_nat (n : ℕ) [NeZero n] : (omega n) ^ n = 1 := by
  rw [omega_def, ← Complex.exp_nat_mul,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne n))]
  exact Complex.exp_two_pi_mul_I

/-- Raising $\omega_n$ to $n / d$ yields $\omega_d$ whenever $d \mid n$ and $n \neq 0$. -/
theorem omega_div_pow {n d : ℕ} (hd : d ∣ n) (hn : n ≠ 0) :
    (omega n) ^ (n / d) = omega d := by
  rcases hd with ⟨c, rfl⟩
  have hd0 : d ≠ 0 := left_ne_zero_of_mul hn
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
  have hcC : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (right_ne_zero_of_mul hn)
  rw [Nat.mul_div_right c (Nat.pos_of_ne_zero hd0), omega_def, omega_def, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp [hdC, hcC]

/-- Half-period power identity $\omega_{2k}^k = -1$ for $k \neq 0$. -/
theorem omega_two_mul_pow (k : ℕ) [NeZero k] : (omega (2 * k)) ^ k = -1 := by
  have hdiv := omega_div_pow (dvd_mul_right 2 k) (mul_ne_zero two_ne_zero (NeZero.ne k))
  rw [Nat.mul_div_right k Nat.zero_lt_two] at hdiv
  rw [hdiv, omega_def]
  have harg : (2 * Real.pi * Complex.I / (2 : ℂ)) = Real.pi * Complex.I := by ring
  simp [harg]

/-- The root of unity $\omega_n$ lies in the unit circle $\mathrm{U}(1) \subseteq \mathbb{C}$. -/
theorem omega_mem_unitary (n : ℕ) : omega n ∈ unitary ℂ := by
  rw [Unitary.mem_iff_star_mul_self, omega_def]
  have harg : 2 * Real.pi * Complex.I / (n : ℂ) = ((2 * Real.pi / n : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, RCLike.star_def, ← Complex.exp_conj]
  have hconj : (starRingEnd ℂ) (((2 * Real.pi / n : ℝ) : ℂ) * Complex.I) =
      -(((2 * Real.pi / n : ℝ) : ℂ) * Complex.I) := by
    rw [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
  rw [hconj, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]

/-- Integer powers of $\omega_n$ lie in the unit circle $\mathrm{U}(1) \subseteq \mathbb{C}$. -/
theorem omega_zpow_mem_unitary (n : ℕ) (m : ℤ) : (omega n) ^ m ∈ unitary ℂ := by
  simpa only [Unitary.coe_zpow] using ((⟨omega n, omega_mem_unitary n⟩ : unitary ℂ) ^ m).2

/-- Complex conjugation inverts $\omega_n$: $\overline{\omega_n} = \omega_n^{-1}$. -/
theorem star_omega (n : ℕ) : star (omega n) = (omega n)⁻¹ := by
  simpa only [Unitary.coe_star, Unitary.coe_inv] using
    congrArg Subtype.val (Unitary.star_eq_inv ⟨omega n, omega_mem_unitary n⟩)

/-- An integer power $\omega_n^m$ equals $1$ if and only if $n \mid m$. -/
theorem omega_zpow_eq_one_iff (n : ℕ) [NeZero n] (m : ℤ) :
    (omega n) ^ m = 1 ↔ (n : ℤ) ∣ m := by
  rw [omega_def, ← Complex.exp_int_mul, Complex.exp_eq_one_iff]
  have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r, Int.cast_injective (α := ℂ) ?_⟩
    push_cast
    apply mul_right_cancel₀ h2pi
    calc
      (m : ℂ) * (2 * Real.pi * Complex.I)
          = ((m : ℂ) * (2 * Real.pi * Complex.I / n)) * n := by field_simp [hn]
      _ = (r : ℂ) * (2 * Real.pi * Complex.I) * n := by rw [hr]
      _ = (n : ℂ) * r * (2 * Real.pi * Complex.I) := by ring
  · rintro ⟨r, rfl⟩
    exact ⟨r, by push_cast; field_simp [hn]⟩

/-- Character orthogonality sum $\sum_{r=0}^{n-1} (\omega_n^m)^r$ over $\mathrm{Fin}\,n$. -/
theorem sum_omega_zpow_fin (n : ℕ) [NeZero n] (m : ℤ) :
    (∑ r : Fin n, ((omega n) ^ m) ^ r.val) = if (n : ℤ) ∣ m then (n : ℂ) else 0 := by
  split_ifs with hdvd
  · simp [(omega_zpow_eq_one_iff n m).mpr hdvd]
  · set z : ℂ := (omega n) ^ m
    have hz1 : z ≠ 1 := fun h ↦ hdvd ((omega_zpow_eq_one_iff n m).mp h)
    have hzn : z ^ n = 1 := by
      dsimp [z]
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, omega_pow_nat, one_zpow]
    have hgeom : (∑ i ∈ Finset.range n, z ^ i) * (z - 1) = 0 := by
      rw [geom_sum_mul, hzn, sub_self]
    have hsum_range : (∑ i ∈ Finset.range n, z ^ i) = 0 :=
      (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hz1)
    simpa [Fin.sum_univ_eq_sum_range] using hsum_range

/-- Distinct indices in $\mathrm{Fin}\,n$ yield distinct powers of $\omega_n$. -/
theorem omega_pow_ne_of_ne {n : ℕ} [NeZero n] {i j : Fin n} (hij : i ≠ j) :
    (omega n) ^ i.val ≠ (omega n) ^ j.val := by
  intro heq
  have hsub : (omega n) ^ ((i.val : ℤ) - (j.val : ℤ)) = 1 := by
    rw [zpow_sub₀ (omega_ne_zero n), zpow_natCast, zpow_natCast,
      div_eq_one_iff_eq (pow_ne_zero _ (omega_ne_zero n))]
    exact heq
  rcases (omega_zpow_eq_one_iff n _).mp hsub with ⟨r, hr⟩
  have hlt1 : (i.val : ℤ) - (j.val : ℤ) < n := by omega
  have hlt2 : -(n : ℤ) < (i.val : ℤ) - (j.val : ℤ) := by omega
  have hnpos : (0 : ℤ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hr0 : r = 0 := by nlinarith
  subst hr0
  exact hij (Fin.ext (by omega))

/-! ### Generalized Pauli matrices $P_n$ and $Q_n$ -/

/-- The cyclic shift matrix $P_n \in \mathrm{M}_n(\mathbb{C})$ sending $|j\rangle \mapsto
|j + 1\rangle$. -/
def pauliPMat (n : ℕ) [NeZero n] : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ if i = j + 1 then 1 else 0

/-- The diagonal phase matrix $Q_n \in \mathrm{M}_n(\mathbb{C})$ with $(j,j)$-entry
$\omega_n^j$. -/
noncomputable def pauliQMat (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ if i = j then (omega n) ^ i.val else 0

/-- Matrix constructor formula for $P_n$. -/
theorem pauliPMat_def (n : ℕ) [NeZero n] :
    pauliPMat n = Matrix.of fun i j ↦ if i = j + 1 then 1 else 0 := by rfl

/-- Matrix constructor formula for $Q_n$. -/
theorem pauliQMat_def (n : ℕ) :
    pauliQMat n = Matrix.of fun i j ↦ if i = j then (omega n) ^ i.val else 0 := by rfl

/-- Entrywise formula for the cyclic shift matrix $P_n$. -/
@[simp]
theorem pauliPMat_apply (n : ℕ) [NeZero n] (i j : Fin n) :
    pauliPMat n i j = if i = j + 1 then 1 else 0 := by rfl

/-- Entrywise formula for the diagonal phase matrix $Q_n$. -/
@[simp]
theorem pauliQMat_apply (n : ℕ) (i j : Fin n) :
    pauliQMat n i j = if i = j then (omega n) ^ i.val else 0 := by rfl

/-- The cyclic shift matrix $P_n$ belongs to $\mathrm{U}(n)$. -/
theorem pauliPMat_mem_unitaryGroup (n : ℕ) [NeZero n] :
    pauliPMat n ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (i + 1)]
  · by_cases hij : i = j
    · subst hij; simp
    · have hne : i + 1 ≠ j + 1 := fun h ↦ hij (add_right_cancel h)
      simp [hij, hne]
  · intro l _ hl
    simp [hl]
  · intro hmem
    exact (hmem (Finset.mem_univ _)).elim

/-- The diagonal phase matrix $Q_n$ belongs to $\mathrm{U}(n)$. -/
theorem pauliQMat_mem_unitaryGroup (n : ℕ) :
    pauliQMat n ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single i]
  · by_cases hij : i = j
    · subst hij
      rw [Matrix.conjTranspose_apply, pauliQMat_apply, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
        RCLike.star_def, map_pow, ← RCLike.star_def, star_omega, inv_pow,
        inv_mul_cancel₀ (pow_ne_zero _ (omega_ne_zero n)),
        ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
    · simp [hij]
  · intro l _ hl
    simp [hl]
  · intro hmem
    exact (hmem (Finset.mem_univ _)).elim

/-- The unitary momentum shift operator $P_n \in \mathrm{U}(n)$. -/
def pauliP (n : ℕ) [NeZero n] : Matrix.unitaryGroup (Fin n) ℂ :=
  ⟨pauliPMat n, pauliPMat_mem_unitaryGroup n⟩

/-- The unitary position phase operator $Q_n \in \mathrm{U}(n)$. -/
noncomputable def pauliQ (n : ℕ) : Matrix.unitaryGroup (Fin n) ℂ :=
  ⟨pauliQMat n, pauliQMat_mem_unitaryGroup n⟩

/-- Underlying matrix of the unitary operator $P_n$. -/
@[simp]
theorem pauliP_val (n : ℕ) [NeZero n] : (pauliP n).1 = pauliPMat n := by rfl

/-- Underlying matrix of the unitary operator $Q_n$. -/
@[simp]
theorem pauliQ_val (n : ℕ) : (pauliQ n).1 = pauliQMat n := by rfl

private lemma fin_ofNat_succ (n : ℕ) [NeZero n] (m : ℕ) :
    Fin.ofNat n (m + 1) = Fin.ofNat n m + 1 :=
  Fin.ext (by simp [Fin.ofNat, Fin.add_def, Nat.add_mod])

private lemma pauliPMat_pow_apply (n : ℕ) [NeZero n] (m : ℕ) (i j : Fin n) :
    (pauliPMat n ^ m) i j = if i = j + Fin.ofNat n m then 1 else 0 := by
  induction m generalizing i j with
  | zero =>
    simp [Matrix.one_apply]
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply, Finset.sum_eq_single (j + 1)]
    · rw [ih, pauliPMat_apply, fin_ofNat_succ]
      have hassoc : j + 1 + Fin.ofNat n m = j + (Fin.ofNat n m + 1) := by abel
      rw [hassoc]
      simp
    · intro l _ hl
      rw [pauliPMat_apply, ite_eq_right_iff.mpr fun h ↦ (hl h).elim, mul_zero]
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim

private lemma pauliQMat_pow_apply (n : ℕ) (m : ℕ) (i j : Fin n) :
    (pauliQMat n ^ m) i j = if i = j then (omega n) ^ (m * i.val) else 0 := by
  induction m generalizing i j with
  | zero =>
    simp [Matrix.one_apply]
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [ih, pauliQMat_apply]
      by_cases hij : i = j
      · subst hij
        simp [Nat.succ_mul, pow_add]
      · simp [hij]
    · intro l _ hl
      rw [ih, ite_eq_right_iff.mpr fun h ↦ (hl h.symm).elim, zero_mul]
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim

/-- The cyclic shift matrix satisfies $P_n^n = I_n$. -/
theorem pauliPMat_pow_card (n : ℕ) [NeZero n] : pauliPMat n ^ n = 1 := by
  ext i j
  have hn0 : Fin.ofNat n n = 0 := Fin.ext (Nat.mod_self n)
  rw [pauliPMat_pow_apply, hn0, add_zero, Matrix.one_apply]

/-- The diagonal phase matrix satisfies $Q_n^n = I_n$. -/
theorem pauliQMat_pow_card (n : ℕ) [NeZero n] : pauliQMat n ^ n = 1 := by
  ext i j
  rw [pauliQMat_pow_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    simp [pow_mul, omega_pow_nat]
  · simp [hij]

/-- The unitary momentum operator has order dividing $n$: $P_n^n = 1$. -/
@[simp]
theorem pauliP_pow_card (n : ℕ) [NeZero n] : pauliP n ^ n = 1 :=
  Subtype.ext (pauliPMat_pow_card n)

/-- The unitary position operator has order dividing $n$: $Q_n^n = 1$. -/
@[simp]
theorem pauliQ_pow_card (n : ℕ) [NeZero n] : pauliQ n ^ n = 1 :=
  Subtype.ext (pauliQMat_pow_card n)

/-- Fundamental Weyl commutation $Q_n P_n = \omega_n P_n Q_n$ on $\mathrm{M}_n(\mathbb{C})$. -/
theorem pauliQMat_mul_pauliPMat (n : ℕ) [NeZero n] :
    pauliQMat n * pauliPMat n = omega n • (pauliPMat n * pauliQMat n) := by
  ext i j
  have hlhs : (pauliQMat n * pauliPMat n) i j =
      if i = j + 1 then (omega n) ^ i.val else 0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · simp
    · intro l _ hl
      rw [pauliQMat_apply, ite_eq_right_iff.mpr fun h ↦ (hl h.symm).elim, zero_mul]
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  have hrhs : (omega n • (pauliPMat n * pauliQMat n)) i j =
      if i = j + 1 then omega n * (omega n) ^ j.val else 0 := by
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Finset.sum_eq_single j]
    · simp [mul_ite]
    · intro l _ hl
      rw [pauliQMat_apply, ite_eq_right_iff.mpr fun h ↦ (hl h).elim, mul_zero]
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  rw [hlhs, hrhs]
  by_cases hij : i = j + 1
  · subst hij
    have hval : (j + 1 : Fin n).val = (j.val + 1) % n := by
      simp [Fin.add_def, Nat.add_mod_mod]
    have hmod : (omega n) ^ ((j.val + 1) % n) = (omega n) ^ (j.val + 1) := by
      conv_rhs => rw [← Nat.div_add_mod (j.val + 1) n, pow_add, pow_mul, omega_pow_nat]
      simp
    simp [hval, hmod, pow_succ']
  · simp [hij]

/-! ### Central scalar unitaries and Weyl relations -/

/-- Scalar unitary matrix $z \cdot I_\iota \in \mathrm{U}(\iota)$ for $z \in \mathrm{U}(1)$. -/
def scalarUnit (ι : Type*) [Fintype ι] [DecidableEq ι] (z : unitary ℂ) :
    Matrix.unitaryGroup ι ℂ :=
  ⟨z.1 • (1 : Matrix ι ι ℂ), by
    rw [Matrix.mem_unitaryGroup_iff', star_smul, star_one, smul_mul_assoc, one_mul,
      smul_smul, Unitary.coe_star_mul_self, one_smul]⟩

/-- Underlying matrix of `scalarUnit ι z`. -/
@[simp]
theorem scalarUnit_val (ι : Type*) [Fintype ι] [DecidableEq ι] (z : unitary ℂ) :
    (scalarUnit ι z).1 = z.1 • (1 : Matrix ι ι ℂ) := by rfl

/-- The scalar unitary associated to $1 \in \mathrm{U}(1)$ is the identity unitary. -/
@[simp]
theorem scalarUnit_one (ι : Type*) [Fintype ι] [DecidableEq ι] :
    scalarUnit ι 1 = 1 :=
  Subtype.ext (by simp)

/-- Scalar unitaries multiply homomorphically. -/
@[simp]
theorem scalarUnit_mul (ι : Type*) [Fintype ι] [DecidableEq ι] (z₁ z₂ : unitary ℂ) :
    scalarUnit ι z₁ * scalarUnit ι z₂ = scalarUnit ι (z₁ * z₂) :=
  Subtype.ext (by
    rw [Submonoid.coe_mul, scalarUnit_val, scalarUnit_val, scalarUnit_val,
      smul_mul_assoc, one_mul, smul_smul, Submonoid.coe_mul])

/-- Inversion commutes with `scalarUnit`. -/
@[simp]
theorem scalarUnit_inv (ι : Type*) [Fintype ι] [DecidableEq ι] (z : unitary ℂ) :
    (scalarUnit ι z)⁻¹ = scalarUnit ι z⁻¹ := by
  apply mul_left_cancel (a := scalarUnit ι z)
  rw [mul_inv_cancel, scalarUnit_mul, mul_inv_cancel, scalarUnit_one]

/-- Every scalar unitary is central in $\mathrm{U}(\iota)$. -/
theorem scalarUnit_comm (ι : Type*) [Fintype ι] [DecidableEq ι] (z : unitary ℂ)
    (U : Matrix.unitaryGroup ι ℂ) :
    scalarUnit ι z * U = U * scalarUnit ι z :=
  Subtype.ext (by
    rw [Submonoid.coe_mul, Submonoid.coe_mul, scalarUnit_val, smul_mul_assoc,
      one_mul, mul_smul_comm, mul_one])

/-- Integer powers commute with `scalarUnit`. -/
@[simp]
theorem scalarUnit_zpow (ι : Type*) [Fintype ι] [DecidableEq ι] (z : unitary ℂ) (m : ℤ) :
    (scalarUnit ι z) ^ m = scalarUnit ι (z ^ m) := by
  have hpow : ∀ k : ℕ, (scalarUnit ι z) ^ k = scalarUnit ι (z ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => simp [pow_succ, ih]
  cases m with
  | ofNat k => simpa using hpow k
  | negSucc k => simp [zpow_negSucc, hpow (k + 1)]

/-- Scalar unitary embedding is injective on any nonempty index type. -/
theorem scalarUnit_injective (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    Function.Injective (scalarUnit ι) := by
  intro z₁ z₂ h
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  apply Subtype.ext
  simpa using congr_fun (congr_fun (congrArg Subtype.val h) i₀) i₀

/-- The unitary scalar operator $\omega_n I_n \in \mathrm{U}(n)$. -/
noncomputable def omegaUnit (n : ℕ) : Matrix.unitaryGroup (Fin n) ℂ :=
  scalarUnit (Fin n) ⟨omega n, omega_mem_unitary n⟩

/-- Explicit `scalarUnit` representation of `omegaUnit n`. -/
theorem omegaUnit_def (n : ℕ) :
    omegaUnit n = scalarUnit (Fin n) ⟨omega n, omega_mem_unitary n⟩ := by rfl

/-- Underlying matrix of `omegaUnit n`. -/
@[simp]
theorem omegaUnit_val (n : ℕ) :
    (omegaUnit n).1 = omega n • (1 : Matrix (Fin n) (Fin n) ℂ) := by rfl

/-- Powers of `omegaUnit n` commute with every unitary in $\mathrm{U}(n)$. -/
theorem omegaUnit_zpow_comm (n : ℕ) (m : ℤ) (U : Matrix.unitaryGroup (Fin n) ℂ) :
    omegaUnit n ^ m * U = U * omegaUnit n ^ m := by
  rw [omegaUnit_def, scalarUnit_zpow, scalarUnit_comm]

/-- Fundamental Weyl commutation $Q_n P_n = (\omega_n I_n) P_n Q_n$ in $\mathrm{U}(n)$. -/
theorem pauliQ_mul_pauliP (n : ℕ) [NeZero n] :
    pauliQ n * pauliP n = omegaUnit n * (pauliP n * pauliQ n) :=
  Subtype.ext (by simpa [smul_mul_assoc] using pauliQMat_mul_pauliPMat n)

private lemma pow_comm_of_central {G : Type*} [Group G] {A B d : G}
    (hd : ∀ g : G, d * g = g * d) (hAB : A * B = d * (B * A)) (m : ℕ) :
    A ^ m * B = d ^ m * (B * A ^ m) := by
  have hd_pow : ∀ (k : ℕ) (g : G), d ^ k * g = g * d ^ k := by
    intro k g
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, mul_assoc, hd, ← mul_assoc, ih, mul_assoc]
  induction m with
  | zero => simp
  | succ m ih =>
    calc
      A ^ (m + 1) * B = A * (A ^ m * B) := by rw [pow_succ', mul_assoc]
      _ = (A * d ^ m) * (B * A ^ m) := by rw [ih, ← mul_assoc]
      _ = d ^ m * ((A * B) * A ^ m) := by rw [← hd_pow m A]; simp only [mul_assoc]
      _ = d ^ m * ((d * (B * A)) * A ^ m) := by rw [hAB]
      _ = d ^ (m + 1) * (B * A ^ (m + 1)) := by
        rw [pow_succ d, pow_succ' A m]
        simp only [mul_assoc]

private lemma inv_left_comm_of_central {G : Type*} [Group G] {A B d : G}
    (hd : ∀ g : G, d * g = g * d) (hAB : A * B = d * (B * A)) :
    A⁻¹ * B = d⁻¹ * (B * A⁻¹) := by
  have hd_inv : ∀ g : G, d⁻¹ * g = g * d⁻¹ := fun g ↦ by
    apply mul_left_cancel (a := d)
    rw [← mul_assoc, mul_inv_cancel, one_mul, ← mul_assoc, hd g, mul_assoc, mul_inv_cancel, mul_one]
  apply mul_left_cancel (a := A)
  calc
    A * (A⁻¹ * B) = B := by simp
    _ = (d⁻¹ * d) * (B * (A * A⁻¹)) := by simp
    _ = d⁻¹ * ((A * B) * A⁻¹) := by rw [hAB]; simp only [mul_assoc]
    _ = (A * d⁻¹) * (B * A⁻¹) := by rw [← hd_inv A]; simp only [mul_assoc]
    _ = A * (d⁻¹ * (B * A⁻¹)) := by simp only [mul_assoc]

private lemma zpow_left_comm_of_central {G : Type*} [Group G] {A B d : G}
    (hd : ∀ g : G, d * g = g * d) (hAB : A * B = d * (B * A)) (j : ℤ) :
    A ^ j * B = d ^ j * (B * A ^ j) := by
  cases j with
  | ofNat b => simpa using pow_comm_of_central hd hAB b
  | negSucc b =>
    have hd_inv : ∀ g : G, d⁻¹ * g = g * d⁻¹ := fun g ↦ by
      apply mul_left_cancel (a := d)
      rw [← mul_assoc, mul_inv_cancel, one_mul, ← mul_assoc, hd g, mul_assoc,
        mul_inv_cancel, mul_one]
    have hinv := inv_left_comm_of_central hd hAB
    have hpow := pow_comm_of_central hd_inv hinv (b + 1)
    simpa only [zpow_negSucc, inv_pow] using hpow

/-- General Weyl commutation $Q_n^j P_n^i = (\omega_n^{ij} I_n) P_n^i Q_n^j$ for
$i, j \in \mathbb{Z}$. -/
theorem pauliQ_zpow_mul_pauliP_zpow (n : ℕ) [NeZero n] (i j : ℤ) :
    pauliQ n ^ j * pauliP n ^ i = omegaUnit n ^ (i * j) * (pauliP n ^ i * pauliQ n ^ j) := by
  have hc : ∀ g, omegaUnit n * g = g * omegaUnit n := fun g ↦ by
    simpa using omegaUnit_zpow_comm n 1 g
  have hQ : pauliQ n ^ j * pauliP n = omegaUnit n ^ j * (pauliP n * pauliQ n ^ j) :=
    zpow_left_comm_of_central hc (pauliQ_mul_pauliP n) j
  have hPQ : pauliP n * pauliQ n ^ j = (omegaUnit n ^ (-j)) * (pauliQ n ^ j * pauliP n) := by
    rw [hQ, ← mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, one_mul]
  have hP := zpow_left_comm_of_central (omegaUnit_zpow_comm n (-j)) hPQ i
  calc
    pauliQ n ^ j * pauliP n ^ i
        = (omegaUnit n ^ (i * j) * (omegaUnit n ^ (-j)) ^ i) * (pauliQ n ^ j * pauliP n ^ i) := by
      rw [← zpow_mul, neg_mul, mul_comm j i, ← zpow_add, add_neg_cancel, zpow_zero, one_mul]
    _ = omegaUnit n ^ (i * j) * ((omegaUnit n ^ (-j)) ^ i * (pauliQ n ^ j * pauliP n ^ i)) := by
      rw [mul_assoc]
    _ = omegaUnit n ^ (i * j) * (pauliP n ^ i * pauliQ n ^ j) := by
      rw [← hP]

/-- Inverse Weyl commutation $Q_n^{-1} P_n^{-1} = (\omega_n I_n) P_n^{-1} Q_n^{-1}$. -/
theorem pauliQ_inv_mul_pauliP_inv (n : ℕ) [NeZero n] :
    (pauliQ n)⁻¹ * (pauliP n)⁻¹ = omegaUnit n * ((pauliP n)⁻¹ * (pauliQ n)⁻¹) := by
  simpa using pauliQ_zpow_mul_pauliP_zpow n (-1) (-1)

/-- Inverse Weyl commutation $P_n^{-1} Q_n^{-1} = (\omega_n I_n)^{-1} Q_n^{-1} P_n^{-1}$. -/
theorem pauliP_inv_mul_pauliQ_inv (n : ℕ) [NeZero n] :
    (pauliP n)⁻¹ * (pauliQ n)⁻¹ = (omegaUnit n)⁻¹ * ((pauliQ n)⁻¹ * (pauliP n)⁻¹) := by
  rw [pauliQ_inv_mul_pauliP_inv, ← mul_assoc, inv_mul_cancel, one_mul]

/-- Product law for single-qudit Weyl operators
$(P_n^{i_1} Q_n^{j_1})(P_n^{i_2} Q_n^{j_2}) = (\omega_n^{i_2 j_1} I_n) P_n^{i_1 + i_2}
Q_n^{j_1 + j_2}$. -/
theorem pauli_weyl_mul (n : ℕ) [NeZero n] (i₁ j₁ i₂ j₂ : ℤ) :
    (pauliP n ^ i₁ * pauliQ n ^ j₁) * (pauliP n ^ i₂ * pauliQ n ^ j₂) =
      omegaUnit n ^ (i₂ * j₁) * (pauliP n ^ (i₁ + i₂) * pauliQ n ^ (j₁ + j₂)) := by
  calc
    (pauliP n ^ i₁ * pauliQ n ^ j₁) * (pauliP n ^ i₂ * pauliQ n ^ j₂)
        = pauliP n ^ i₁ * (pauliQ n ^ j₁ * pauliP n ^ i₂) * pauliQ n ^ j₂ := by
      simp only [mul_assoc]
    _ = (pauliP n ^ i₁ * omegaUnit n ^ (i₂ * j₁)) * (pauliP n ^ i₂ * pauliQ n ^ j₁) *
          pauliQ n ^ j₂ := by
      rw [pauliQ_zpow_mul_pauliP_zpow]
      simp only [mul_assoc]
    _ = omegaUnit n ^ (i₂ * j₁) * (pauliP n ^ (i₁ + i₂) * pauliQ n ^ (j₁ + j₂)) := by
      rw [← omegaUnit_zpow_comm n (i₂ * j₁) (pauliP n ^ i₁)]
      simp only [zpow_add, mul_assoc]

/-- Reduction of integer powers of $P_n$ to natural modular representatives. -/
theorem pauliP_zpow_natMod (n : ℕ) [NeZero n] (i : ℤ) :
    pauliP n ^ i = pauliP n ^ i.natMod n := by
  have hdiv : i = (n : ℤ) * (i / n) + (i.natMod n : ℤ) := by
    rw [Int.natMod, Int.toNat_of_nonneg (Int.emod_nonneg i (Nat.cast_ne_zero.mpr (NeZero.ne n)))]
    exact (Int.mul_ediv_add_emod i n).symm
  conv_lhs => rw [hdiv]
  rw [zpow_add, zpow_mul, zpow_natCast, pauliP_pow_card, one_zpow, one_mul, zpow_natCast]

/-- Reduction of integer powers of $Q_n$ to natural modular representatives. -/
theorem pauliQ_zpow_natMod (n : ℕ) [NeZero n] (j : ℤ) :
    pauliQ n ^ j = pauliQ n ^ j.natMod n := by
  have hdiv : j = (n : ℤ) * (j / n) + (j.natMod n : ℤ) := by
    rw [Int.natMod, Int.toNat_of_nonneg (Int.emod_nonneg j (Nat.cast_ne_zero.mpr (NeZero.ne n)))]
    exact (Int.mul_ediv_add_emod j n).symm
  conv_lhs => rw [hdiv]
  rw [zpow_add, zpow_mul, zpow_natCast, pauliQ_pow_card, one_zpow, one_mul, zpow_natCast]

/-- Congruence invariance of $P_n^i$ modulo $n$. -/
theorem pauliP_zpow_congr (n : ℕ) [NeZero n] {i₁ i₂ : ℤ} (h : (i₁ : ZMod n) = i₂) :
    pauliP n ^ i₁ = pauliP n ^ i₂ := by
  rcases (ZMod.intCast_eq_intCast_iff_dvd_sub i₂ i₁ n).mp h.symm with ⟨r, hr⟩
  have hi : i₁ = (n : ℤ) * r + i₂ := sub_eq_iff_eq_add.mp hr
  rw [hi, zpow_add, zpow_mul, zpow_natCast, pauliP_pow_card, one_zpow, one_mul]

/-- Congruence invariance of $Q_n^j$ modulo $n$. -/
theorem pauliQ_zpow_congr (n : ℕ) [NeZero n] {j₁ j₂ : ℤ} (h : (j₁ : ZMod n) = j₂) :
    pauliQ n ^ j₁ = pauliQ n ^ j₂ := by
  rcases (ZMod.intCast_eq_intCast_iff_dvd_sub j₂ j₁ n).mp h.symm with ⟨r, hr⟩
  have hj : j₁ = (n : ℤ) * r + j₂ := sub_eq_iff_eq_add.mp hr
  rw [hj, zpow_add, zpow_mul, zpow_natCast, pauliQ_pow_card, one_zpow, one_mul]

/-! ### Trace orthogonality and single-qudit Schur's lemma -/

private lemma trace_pauliPMat_pow_mul_pauliQMat_pow (n : ℕ) [NeZero n] (a b : ℕ) :
    Matrix.trace (pauliPMat n ^ a * pauliQMat n ^ b) =
      if Fin.ofNat n a = 0 then ∑ r : Fin n, (omega n) ^ (b * r.val) else 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pauliPMat_pow_apply,
    pauliQMat_pow_apply]
  have hterm : ∀ r : Fin n,
      (∑ l : Fin n, (if r = l + Fin.ofNat n a then (1 : ℂ) else 0) *
        (if l = r then (omega n) ^ (b * l.val) else 0)) =
      if Fin.ofNat n a = 0 then (omega n) ^ (b * r.val) else 0 := by
    intro r
    rw [Finset.sum_eq_single r]
    · by_cases ha : Fin.ofNat n a = 0
      · simp
      · have hne : r ≠ r + Fin.ofNat n a := fun h ↦ ha (by
          have h0 : r + 0 = r + Fin.ofNat n a := by simpa using h.symm
          exact (add_left_cancel h0).symm)
        rw [ite_eq_right hne, zero_mul, ite_eq_right ha]
    · intro l _ hl
      simp [hl]
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  simp_rw [hterm]
  split_ifs
  · rfl
  · simp

/-- Hilbert–Schmidt trace orthogonality of the single-qudit Weyl basis
$\{P_n^i Q_n^j\}_{i,j \in \mathbb{Z}_n}$. -/
theorem trace_pauli_ortho (n : ℕ) [NeZero n] (i₁ j₁ i₂ j₂ : ℤ) :
    Matrix.trace (((pauliP n ^ i₁ * pauliQ n ^ j₁).1)ᴴ *
      (pauliP n ^ i₂ * pauliQ n ^ j₂).1) =
      if (i₁ : ZMod n) = i₂ ∧ (j₁ : ZMod n) = j₂ then (n : ℂ) else 0 := by
  have h1 : ((pauliP n ^ i₁ * pauliQ n ^ j₁).1)ᴴ =
      ((pauliP n ^ i₁ * pauliQ n ^ j₁)⁻¹).1 := by
    rw [← Matrix.star_eq_conjTranspose, ← Unitary.coe_star, Unitary.star_eq_inv]
  rw [h1, ← Submonoid.coe_mul, mul_inv_rev, ← zpow_neg, ← zpow_neg]
  have hprod : (pauliQ n ^ (-j₁) * pauliP n ^ (-i₁)) * (pauliP n ^ i₂ * pauliQ n ^ j₂) =
      omegaUnit n ^ ((i₂ - i₁) * (-j₁)) * (pauliP n ^ (i₂ - i₁) * pauliQ n ^ (j₂ - j₁)) := by
    calc
      (pauliQ n ^ (-j₁) * pauliP n ^ (-i₁)) * (pauliP n ^ i₂ * pauliQ n ^ j₂)
          = (pauliQ n ^ (-j₁) * (pauliP n ^ (-i₁) * pauliP n ^ i₂)) * pauliQ n ^ j₂ := by
        simp only [mul_assoc]
      _ = (pauliQ n ^ (-j₁) * pauliP n ^ (i₂ - i₁)) * pauliQ n ^ j₂ := by
        rw [← zpow_add, neg_add_eq_sub]
      _ = (omegaUnit n ^ ((i₂ - i₁) * (-j₁)) * (pauliP n ^ (i₂ - i₁) * pauliQ n ^ (-j₁))) *
            pauliQ n ^ j₂ := by
        rw [pauliQ_zpow_mul_pauliP_zpow]
      _ = omegaUnit n ^ ((i₂ - i₁) * (-j₁)) * (pauliP n ^ (i₂ - i₁) * pauliQ n ^ (j₂ - j₁)) := by
        simp only [mul_assoc, ← zpow_add, neg_add_eq_sub]
  rw [hprod, pauliP_zpow_natMod, pauliQ_zpow_natMod]
  simp only [Submonoid.coe_mul, omegaUnit_def, scalarUnit_zpow, scalarUnit_val, Unitary.coe_zpow,
    smul_mul_assoc, one_mul, Matrix.trace_smul, smul_eq_mul, SubmonoidClass.coe_pow, pauliP_val,
    pauliQ_val]
  rw [trace_pauliPMat_pow_mul_pauliQMat_pow]
  have ha_iff : Fin.ofNat n ((i₂ - i₁).natMod n) = 0 ↔ (i₁ : ZMod n) = i₂ := by
    simp only [Fin.ext_iff, Fin.ofNat, Fin.val_zero, ← Nat.dvd_iff_mod_eq_zero, Int.natMod]
    have hnonneg : (0 : ℤ) ≤ (i₂ - i₁) % (n : ℤ) :=
      Int.emod_nonneg _ (Nat.cast_ne_zero.mpr (NeZero.ne n))
    rw [← Int.natCast_dvd_natCast, Int.toNat_of_nonneg hnonneg, Int.dvd_iff_emod_eq_zero,
      Int.emod_emod, ← Int.dvd_iff_emod_eq_zero, ZMod.intCast_eq_intCast_iff_dvd_sub]
  have hb_iff : (n : ℤ) ∣ (((j₂ - j₁).natMod n : ℕ) : ℤ) ↔ (j₁ : ZMod n) = j₂ := by
    rw [Int.natMod]
    have hnonneg : (0 : ℤ) ≤ (j₂ - j₁) % (n : ℤ) :=
      Int.emod_nonneg _ (Nat.cast_ne_zero.mpr (NeZero.ne n))
    rw [Int.toNat_of_nonneg hnonneg, Int.dvd_iff_emod_eq_zero, Int.emod_emod,
      ← Int.dvd_iff_emod_eq_zero, ZMod.intCast_eq_intCast_iff_dvd_sub]
  by_cases hi : (i₁ : ZMod n) = i₂
  · have ha : Fin.ofNat n ((i₂ - i₁).natMod n) = 0 := ha_iff.mpr hi
    have hdvd_i : (n : ℤ) ∣ (i₂ - i₁) :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub i₁ i₂ n).mp hi
    have homega1 : (omega n) ^ ((i₂ - i₁) * (-j₁)) = 1 :=
      (omega_zpow_eq_one_iff n _).mpr (dvd_mul_of_dvd_left hdvd_i _)
    simp only [ha, ↓reduceIte, homega1, one_mul, hi, true_and]
    have hsum := sum_omega_zpow_fin n (((j₂ - j₁).natMod n : ℕ) : ℤ)
    have hsum' : (∑ r : Fin n, (omega n) ^ ((j₂ - j₁).natMod n * r.val)) =
        ∑ r : Fin n, ((omega n) ^ (((j₂ - j₁).natMod n : ℕ) : ℤ)) ^ r.val :=
      Finset.sum_congr rfl fun r _ ↦ by rw [zpow_natCast, ← pow_mul]
    simp only [hsum', hsum, hb_iff]
  · have ha : Fin.ofNat n ((i₂ - i₁).natMod n) ≠ 0 := fun h ↦ hi (ha_iff.mp h)
    simp only [ha, ↓reduceIte, mul_zero, hi, false_and]

/-- Schur's lemma for a single qudit: any matrix commuting with $P_n$ and $Q_n$ is scalar. -/
theorem eq_smul_one_of_comm_pauli (n : ℕ) [NeZero n] (M : Matrix (Fin n) (Fin n) ℂ)
    (hP : M * pauliPMat n = pauliPMat n * M) (hQ : M * pauliQMat n = pauliQMat n * M) :
    ∃ c : ℂ, M = c • 1 := by
  have hdiag : ∀ i j : Fin n, i ≠ j → M i j = 0 := by
    intro i j hij
    have hQij := congr_fun (congr_fun hQ i) j
    have hlhs : (M * pauliQMat n) i j = M i j * (omega n) ^ j.val := by
      rw [Matrix.mul_apply, Finset.sum_eq_single j]
      · simp
      · intro l _ hl
        rw [pauliQMat_apply, ite_eq_right_iff.mpr fun h ↦ (hl h).elim, mul_zero]
      · intro hmem
        exact (hmem (Finset.mem_univ _)).elim
    have hrhs : (pauliQMat n * M) i j = (omega n) ^ i.val * M i j := by
      rw [Matrix.mul_apply, Finset.sum_eq_single i]
      · simp
      · intro l _ hl
        rw [pauliQMat_apply, ite_eq_right_iff.mpr fun h ↦ (hl h.symm).elim, zero_mul]
      · intro hmem
        exact (hmem (Finset.mem_univ _)).elim
    rw [hlhs, hrhs] at hQij
    have hdiff : (omega n) ^ i.val - (omega n) ^ j.val ≠ 0 :=
      sub_ne_zero.mpr (omega_pow_ne_of_ne hij)
    have hmul0 : ((omega n) ^ i.val - (omega n) ^ j.val) * M i j = 0 := by
      linear_combination -hQij
    exact (mul_eq_zero.mp hmul0).resolve_left hdiff
  have hstep : ∀ j : Fin n, M (j + 1) (j + 1) = M j j := by
    intro j
    have hPij := congr_fun (congr_fun hP (j + 1)) j
    have hlhs : (M * pauliPMat n) (j + 1) j = M (j + 1) (j + 1) := by
      rw [Matrix.mul_apply, Finset.sum_eq_single (j + 1)]
      · simp
      · intro l _ hl
        rw [pauliPMat_apply, ite_eq_right_iff.mpr fun h ↦ (hl h).elim, mul_zero]
      · intro hmem
        exact (hmem (Finset.mem_univ _)).elim
    have hrhs : (pauliPMat n * M) (j + 1) j = M j j := by
      rw [Matrix.mul_apply, Finset.sum_eq_single j]
      · simp
      · intro l _ hl
        have hne : j + 1 ≠ l + 1 := fun h ↦ hl (add_right_cancel h).symm
        rw [pauliPMat_apply, ite_eq_right_iff.mpr fun h ↦ (hne h).elim, zero_mul]
      · intro hmem
        exact (hmem (Finset.mem_univ _)).elim
    rw [hlhs, hrhs] at hPij
    exact hPij
  have hconst_aux : ∀ (m : ℕ) (hm : m < n), M ⟨m, hm⟩ ⟨m, hm⟩ = M 0 0 := by
    intro m
    induction m with
    | zero =>
      intro hm
      simp
    | succ m ih =>
      intro hm
      have hm' : m < n := Nat.lt_of_succ_lt hm
      have hsucc : (⟨m + 1, hm⟩ : Fin n) = ⟨m, hm'⟩ + 1 :=
        Fin.ext (by simp [Fin.add_def, Nat.mod_eq_of_lt hm])
      rw [hsucc, hstep, ih hm']
  have hconst : ∀ i : Fin n, M i i = M 0 0 := fun i ↦ hconst_aux i.val i.isLt
  refine ⟨M 0 0, ?_⟩
  ext i j
  rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    simp [hconst]
  · simp [hij, hdiag i j hij]

end Papers.arxiv_2606_08215

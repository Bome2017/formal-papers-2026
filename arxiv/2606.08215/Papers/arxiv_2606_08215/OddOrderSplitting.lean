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

public import Papers.arxiv_2606_08215.CliffordQuotient
import Mathlib.Data.Fintype.Sum
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Odd-Order Weil Splitting of Composite Clifford Extensions

This module constructs the canonical right splitting homomorphism for the composite Clifford
extensions `cliffordExtension d` and `projCliffordExtension d` whenever all subsystem dimensions
$d_i$ (equivalently $\prod_i d_i$) are odd, following the Dutta–Prasad / Weil parity-determinant
construction cited in Section 6 of `arXiv:2606.08215v1`.

All results in this module are proved unconditionally under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2606.08215».symWeyl`: symmetric Weyl operators $\widetilde{W}(a, b)$.
* `Papers.«arxiv-2606.08215».parityMat`, `Papers.«arxiv-2606.08215».parityOp`: parity involution
  $P : |y\rangle \mapsto |-y\rangle$ and its Weyl expansion.
* `Papers.«arxiv-2606.08215».parityDetRatio`: Weil determinant-ratio character $\Phi$ on the
  parity centralizer.
* `Papers.«arxiv-2606.08215».oddOrderCliffordSplitting`,
  `Papers.«arxiv-2606.08215».oddOrderProjCliffordSplitting`: canonical right splittings of
  `cliffordExtension d` and `projCliffordExtension d` for odd subsystem dimensions.
* `Papers.«arxiv-2606.08215».oddOrderClifford_nonempty_splitting`,
  `Papers.«arxiv-2606.08215».oddOrderProjClifford_nonempty_splitting`: existence of splittings
  under `Odd (∏ i, d i)`.

## Source correspondence

* `arXiv:2606.08215v1`, Section 6 (lines 1085–1090): right splitting of the natural exact
  sequences for composite abelian groups of odd order.
-/

public section

namespace Papers.arxiv_2606_08215

open scoped Matrix

/-! ### Odd-order arithmetic and symmetric Weyl operators -/

private lemma odd_of_dvd_odd {a b : ℕ} (hab : a ∣ b) (hb : Odd b) : Odd a := by
  rw [← Nat.not_even_iff_odd] at hb ⊢
  rintro ha
  rcases hab with ⟨c, rfl⟩
  exact hb (ha.mul_right c)

/-- If $\prod_i d_i$ is odd, then every subsystem dimension $d_i$ is odd. -/
theorem odd_forall_of_odd_prod {k : ℕ} {d : Fin k → ℕ} (hN : Odd (∏ i, d i)) :
    ∀ i, Odd (d i) :=
  fun i ↦ odd_of_dvd_odd (Finset.dvd_prod_of_mem d (Finset.mem_univ i)) hN

private lemma odd_lcm_of_odd {k : ℕ} (d : Fin k → ℕ) (hd : ∀ i, Odd (d i)) :
    Odd (Finset.univ.lcm d) := by
  have hs : ∀ s : Finset (Fin k), Odd (s.lcm d) := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | insert i s _ ih =>
      rw [Finset.lcm_insert]
      change Odd (Nat.lcm (d i) (s.lcm d))
      exact odd_of_dvd_odd (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)) ((hd i).mul ih)
  exact hs Finset.univ

/-- Integer representative $\frac{\mathrm{lcm}_i d_i + 1}{2}$ inverting $2$ modulo every odd
subsystem dimension $d_i$. -/
def halfL {k : ℕ} (d : Fin k → ℕ) : ℤ :=
  (((Finset.univ.lcm d : ℕ) + 1) / 2 : ℕ)

private lemma two_mul_halfL {k : ℕ} (d : Fin k → ℕ) (hd : ∀ i, Odd (d i)) :
    2 * halfL d = ((Finset.univ.lcm d : ℕ) : ℤ) + 1 := by
  have hodd : (Finset.univ.lcm d : ℕ) % 2 = 1 := Nat.odd_iff.mp (odd_lcm_of_odd d hd)
  have hnat : 2 * (((Finset.univ.lcm d : ℕ) + 1) / 2) = (Finset.univ.lcm d : ℕ) + 1 := by omega
  have h : ((2 * (((Finset.univ.lcm d : ℕ) + 1) / 2) : ℕ) : ℤ) =
      (((Finset.univ.lcm d : ℕ) + 1 : ℕ) : ℤ) := by exact_mod_cast hnat
  dsimp only [halfL]
  push_cast at h
  exact h

private lemma two_mul_halfL_zmod {k : ℕ} (d : Fin k → ℕ) (hd : ∀ i, Odd (d i)) (i : Fin k) :
    (2 : ZMod (d i)) * (halfL d : ZMod (d i)) = 1 := by
  have hL : (((Finset.univ.lcm d : ℕ) : ℤ) : ZMod (d i)) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      (Int.natCast_dvd_natCast.mpr (Finset.dvd_lcm (Finset.mem_univ i)))
  have h2 := congrArg (Int.cast (R := ZMod (d i))) (two_mul_halfL d hd)
  rw [Int.cast_mul, Int.cast_ofNat, Int.cast_add, Int.cast_one, hL, zero_add] at h2
  exact h2

/-- Phase factor $\prod_i \omega_{d_i}^{\mathrm{halfL}(d) a_i b_i} \in \mathrm{U}(1)$ defining the
symmetric Weyl operator. -/
noncomputable def symWeylPhase {k : ℕ} (d : Fin k → ℕ) (a b : Fin k → ℤ) : unitary ℂ :=
  ⟨∏ i, (omega (d i)) ^ (halfL d * a i * b i),
    Submonoid.prod_mem _ fun i _ ↦ omega_zpow_mem_unitary (d i) _⟩

/-- Symmetric Weyl operator $\widetilde{W}(a, b) =
\bigl(\prod_i \omega_{d_i}^{2^{-1} a_i b_i}\bigr) W(a, b)$. -/
noncomputable def symWeyl {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)] (a b : Fin k → ℤ) :
    Matrix.unitaryGroup (MultiIdx d) ℂ :=
  scalarUnit (MultiIdx d) (symWeylPhase d a b) * weylOp d a b

/-- Unfolding formula for `symWeyl`. -/
theorem symWeyl_def {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)] (a b : Fin k → ℤ) :
    symWeyl d a b = scalarUnit (MultiIdx d) (symWeylPhase d a b) * weylOp d a b := by rfl

/-- At zero displacement, $\widetilde{W}(0, 0) = 1$. -/
@[simp]
theorem symWeyl_zero {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)] :
    symWeyl d 0 0 = 1 := by
  rw [symWeyl_def, weylOp_zero, mul_one, ← scalarUnit_one]
  congr 1
  exact Subtype.ext (by simp [symWeylPhase])

/-- Congruence invariance of $\widetilde{W}(a, b)$ modulo the subsystem dimensions $d_i$. -/
theorem symWeyl_congr {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)] {a₁ b₁ a₂ b₂ : Fin k → ℤ}
    (ha : ∀ i, (a₁ i : ZMod (d i)) = a₂ i) (hb : ∀ i, (b₁ i : ZMod (d i)) = b₂ i) :
    symWeyl d a₁ b₁ = symWeyl d a₂ b₂ := by
  rw [symWeyl_def, symWeyl_def, weylOp_congr d ha hb]
  congr 2
  apply Subtype.ext
  change (∏ i, (omega (d i)) ^ (halfL d * a₁ i * b₁ i)) =
    ∏ i, (omega (d i)) ^ (halfL d * a₂ i * b₂ i)
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hdvd_a : (d i : ℤ) ∣ (a₁ i - a₂ i) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]; exact ha i
  have hdvd_b : (d i : ℤ) ∣ (b₁ i - b₂ i) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]; exact hb i
  have hdvd : (d i : ℤ) ∣ (halfL d * a₁ i * b₁ i - halfL d * a₂ i * b₂ i) := by
    have hsplit : halfL d * a₁ i * b₁ i - halfL d * a₂ i * b₂ i =
        halfL d * ((a₁ i - a₂ i) * b₁ i + a₂ i * (b₁ i - b₂ i)) := by ring
    rw [hsplit]
    exact dvd_mul_of_dvd_right
      (dvd_add (dvd_mul_of_dvd_left hdvd_a _) (dvd_mul_of_dvd_right hdvd_b _)) _
  have h1 := (omega_zpow_eq_one_iff (d i) _).mpr hdvd
  rwa [zpow_sub₀ (omega_ne_zero (d i)),
    div_eq_one_iff_eq (zpow_ne_zero _ (omega_ne_zero (d i)))] at h1

private lemma scalarUnit_mul_pair {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z₁ z₂ : unitary ℂ) (A B : Matrix.unitaryGroup ι ℂ) :
    (scalarUnit ι z₁ * A) * (scalarUnit ι z₂ * B) = scalarUnit ι (z₁ * z₂) * (A * B) := by
  rw [mul_assoc (scalarUnit ι z₁), ← mul_assoc A, ← scalarUnit_comm ι z₂ A,
    mul_assoc (scalarUnit ι z₂), ← mul_assoc (scalarUnit ι z₁), scalarUnit_mul]

/-- Product law for symmetric Weyl operators. -/
theorem symWeyl_mul {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)] (hd : ∀ i, Odd (d i))
    (a₁ b₁ a₂ b₂ : Fin k → ℤ) :
    symWeyl d a₁ b₁ * symWeyl d a₂ b₂ =
      scalarUnit (MultiIdx d)
        ⟨∏ i, (omega (d i)) ^ (halfL d * (a₂ i * b₁ i - a₁ i * b₂ i)),
          Submonoid.prod_mem _ fun i _ ↦ omega_zpow_mem_unitary (d i) _⟩ *
      symWeyl d (a₁ + a₂) (b₁ + b₂) := by
  rw [symWeyl_def, symWeyl_def, symWeyl_def, scalarUnit_mul_pair, weylOp_mul,
    ← mul_assoc, scalarUnit_mul, ← mul_assoc, scalarUnit_mul]
  congr 2
  apply Subtype.ext
  simp only [symWeylPhase, Submonoid.coe_mul, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← zpow_add₀ (omega_ne_zero (d i)), ← zpow_add₀ (omega_ne_zero (d i)),
    ← zpow_add₀ (omega_ne_zero (d i))]
  have hdiff : ((halfL d * a₁ i * b₁ i + halfL d * a₂ i * b₂ i) + a₂ i * b₁ i) -
      (halfL d * (a₂ i * b₁ i - a₁ i * b₂ i) + halfL d * (a₁ + a₂) i * (b₁ + b₂) i) =
      -((Finset.univ.lcm d : ℕ) : ℤ) * (a₂ i * b₁ i) := by
    simp only [Pi.add_apply]
    linear_combination -(a₂ i * b₁ i) * (two_mul_halfL d hd)
  have hdvd : (d i : ℤ) ∣
      (((halfL d * a₁ i * b₁ i + halfL d * a₂ i * b₂ i) + a₂ i * b₁ i) -
        (halfL d * (a₂ i * b₁ i - a₁ i * b₂ i) + halfL d * (a₁ + a₂) i * (b₁ + b₂) i)) := by
    rw [hdiff]
    exact dvd_mul_of_dvd_left
      (dvd_neg.mpr (Int.natCast_dvd_natCast.mpr (Finset.dvd_lcm (Finset.mem_univ i)))) _
  have h1 := (omega_zpow_eq_one_iff (d i) _).mpr hdvd
  rwa [zpow_sub₀ (omega_ne_zero (d i)),
    div_eq_one_iff_eq (zpow_ne_zero _ (omega_ne_zero (d i)))] at h1

/-- Natural power law $\widetilde{W}(a, b)^m = \widetilde{W}(ma, mb)$ for odd dimensions. -/
theorem symWeyl_pow {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)] (hd : ∀ i, Odd (d i))
    (a b : Fin k → ℤ) (m : ℕ) :
    symWeyl d a b ^ m = symWeyl d (fun i ↦ (m : ℤ) * a i) (fun i ↦ (m : ℤ) * b i) := by
  induction m with
  | zero =>
    have hz1 : (fun i ↦ ((0 : ℕ) : ℤ) * a i) = 0 := by ext i; simp
    have hz2 : (fun i ↦ ((0 : ℕ) : ℤ) * b i) = 0 := by ext i; simp
    rw [pow_zero, hz1, hz2, symWeyl_zero]
  | succ m ih =>
    rw [pow_succ, ih, symWeyl_mul d hd]
    have hph : (⟨∏ i, (omega (d i)) ^ (halfL d * (a i * ((m : ℤ) * b i) -
        ((m : ℤ) * a i) * b i)),
        Submonoid.prod_mem _ fun i _ ↦ omega_zpow_mem_unitary (d i) _⟩ : unitary ℂ) = 1 :=
      Subtype.ext (by
        dsimp only; rw [OneMemClass.coe_one]
        refine Finset.prod_eq_one fun i _ ↦ ?_
        have hz : a i * ((m : ℤ) * b i) - ((m : ℤ) * a i) * b i = 0 := by ring
        rw [hz, mul_zero, zpow_zero])
    have ha : (fun i ↦ (m : ℤ) * a i) + a = fun i ↦ ((m + 1 : ℕ) : ℤ) * a i := by
      ext i; simp only [Pi.add_apply]; push_cast; ring
    have hb : (fun i ↦ (m : ℤ) * b i) + b = fun i ↦ ((m + 1 : ℕ) : ℤ) * b i := by
      ext i; simp only [Pi.add_apply]; push_cast; ring
    rw [hph, scalarUnit_one, one_mul, ha, hb]

/-- Inverse law $\widetilde{W}(a, b)^{-1} = \widetilde{W}(-a, -b)$ for odd dimensions. -/
theorem symWeyl_inv {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)] (hd : ∀ i, Odd (d i))
    (a b : Fin k → ℤ) :
    (symWeyl d a b)⁻¹ = symWeyl d (-a) (-b) := by
  apply mul_left_cancel (a := symWeyl d a b)
  rw [mul_inv_cancel, symWeyl_mul d hd]
  have hph : (⟨∏ i, (omega (d i)) ^ (halfL d * ((-a) i * b i - a i * (-b) i)),
      Submonoid.prod_mem _ fun i _ ↦ omega_zpow_mem_unitary (d i) _⟩ : unitary ℂ) = 1 :=
    Subtype.ext (by
      dsimp only; rw [OneMemClass.coe_one]
      refine Finset.prod_eq_one fun i _ ↦ ?_
      have hz : (-a) i * b i - a i * (-b) i = 0 := by simp [mul_comm]
      rw [hz, mul_zero, zpow_zero])
  rw [hph, scalarUnit_one, one_mul, add_neg_cancel, add_neg_cancel, symWeyl_zero]

/-- Commutation relation for symmetric Weyl operators. -/
theorem symWeyl_comm {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)]
    (a₁ b₁ a₂ b₂ : Fin k → ℤ) :
    symWeyl d a₁ b₁ * symWeyl d a₂ b₂ =
      scalarUnit (MultiIdx d)
        ⟨∏ i, (omega (d i)) ^ (a₂ i * b₁ i - a₁ i * b₂ i),
          Submonoid.prod_mem _ fun i _ ↦ omega_zpow_mem_unitary (d i) _⟩ *
      (symWeyl d a₂ b₂ * symWeyl d a₁ b₁) := by
  simp only [symWeyl_def, scalarUnit_mul_pair]
  rw [weylOp_comm, ← mul_assoc, scalarUnit_mul,
    mul_comm (symWeylPhase d a₁ b₁) (symWeylPhase d a₂ b₂),
    mul_comm (symWeylPhase d a₂ b₂ * symWeylPhase d a₁ b₁) _,
    ← scalarUnit_mul, mul_assoc]

/-! ### Parity operator and its Weyl expansion -/

/-- Matrix of the configuration-space parity involution $P : |y\rangle \mapsto |-y\rangle$. -/
def parityMat {k : ℕ} (d : Fin k → ℕ) :
    Matrix (MultiIdx d) (MultiIdx d) ℂ :=
  Matrix.of fun x y ↦ if x = -y then 1 else 0

/-- Constructor formula for `parityMat`. -/
theorem parityMat_def {k : ℕ} (d : Fin k → ℕ) :
    parityMat d = Matrix.of fun x y ↦ if x = -y then 1 else 0 := by rfl

/-- Entrywise formula for `parityMat`. -/
@[simp]
theorem parityMat_apply {k : ℕ} (d : Fin k → ℕ) (x y : MultiIdx d) :
    parityMat d x y = if x = -y then 1 else 0 := by rfl

/-- The parity matrix is Hermitian: `parityMat dᴴ = parityMat d`. -/
theorem parityMat_conjTranspose {k : ℕ} (d : Fin k → ℕ) :
    (parityMat d)ᴴ = parityMat d := by
  ext x y
  simp only [Matrix.conjTranspose_apply, parityMat_apply]
  have hiff : y = -x ↔ x = -y := ⟨fun h ↦ by rw [h, neg_neg], fun h ↦ by rw [h, neg_neg]⟩
  by_cases h : x = -y <;> simp [h, hiff]

/-- The parity matrix squares to the identity: `parityMat d * parityMat d = 1`. -/
theorem parityMat_mul_self {k : ℕ} (d : Fin k → ℕ) :
    parityMat d * parityMat d = 1 := by
  ext x y
  rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (-x)]
  · by_cases hxy : x = y
    · subst hxy; simp
    · have hne : -x ≠ -y := fun h ↦ hxy (neg_inj.mp h)
      simp [hxy, hne]
  · intro z _ hz
    have hne : x ≠ -z := fun h ↦ hz (by rw [h, neg_neg])
    simp [hne]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- The parity matrix belongs to $\mathrm{U}(\prod_i d_i)$. -/
theorem parityMat_mem_unitaryGroup {k : ℕ} (d : Fin k → ℕ) :
    parityMat d ∈ Matrix.unitaryGroup (MultiIdx d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, parityMat_conjTranspose]
  exact parityMat_mul_self d

/-- The unitary parity involution $P \in \mathrm{U}(\prod_i d_i)$. -/
def parityOp {k : ℕ} (d : Fin k → ℕ) :
    Matrix.unitaryGroup (MultiIdx d) ℂ :=
  ⟨parityMat d, parityMat_mem_unitaryGroup d⟩

/-- Underlying matrix of `parityOp d`. -/
@[simp]
theorem parityOp_val {k : ℕ} (d : Fin k → ℕ) :
    (parityOp d).1 = parityMat d := by rfl

/-- The parity operator satisfies $P^2 = 1$. -/
@[simp]
theorem parityOp_sq {k : ℕ} (d : Fin k → ℕ) :
    parityOp d ^ 2 = 1 :=
  Subtype.ext (by rw [sq, Submonoid.coe_mul, parityOp_val, parityMat_mul_self, Submonoid.coe_one])

/-- The parity operator is self-inverse: $P^{-1} = P$. -/
@[simp]
theorem parityOp_inv {k : ℕ} (d : Fin k → ℕ) :
    (parityOp d)⁻¹ = parityOp d := by
  apply mul_left_cancel (a := parityOp d)
  rw [mul_inv_cancel, ← sq, parityOp_sq]

private lemma pauliPMat_pow_apply' (n : ℕ) [NeZero n] (m : ℕ) (i j : Fin n) :
    (pauliPMat n ^ m) i j = if i = j + Fin.ofNat n m then 1 else 0 := by
  induction m generalizing i j with
  | zero => simp [Matrix.one_apply]
  | succ m ih =>
    have hsucc : Fin.ofNat n (m + 1) = Fin.ofNat n m + 1 :=
      Fin.ext (by simp [Fin.ofNat, Fin.add_def, Nat.add_mod])
    rw [pow_succ, Matrix.mul_apply, Finset.sum_eq_single (j + 1)]
    · rw [ih, pauliPMat_apply, hsucc,
        show j + 1 + Fin.ofNat n m = j + (Fin.ofNat n m + 1) by abel]
      simp
    · intro l _ hl; rw [pauliPMat_apply, ite_eq_right_iff.mpr fun h ↦ (hl h).elim, mul_zero]
    · intro hm; exact (hm (Finset.mem_univ _)).elim

private lemma pauliQMat_pow_apply' (n : ℕ) (m : ℕ) (i j : Fin n) :
    (pauliQMat n ^ m) i j = if i = j then (omega n) ^ (m * i.val) else 0 := by
  induction m generalizing i j with
  | zero => simp [Matrix.one_apply]
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [ih, pauliQMat_apply]
      by_cases hij : i = j
      · subst hij; simp [Nat.succ_mul, pow_add]
      · simp [hij]
    · intro l _ hl; rw [ih, ite_eq_right_iff.mpr fun h ↦ (hl h.symm).elim, zero_mul]
    · intro hm; exact (hm (Finset.mem_univ _)).elim

private lemma pauli_fin_mul_apply (n : ℕ) [NeZero n] (u v x y : Fin n) :
    (pauliP n ^ (u.val : ℤ) * pauliQ n ^ (v.val : ℤ)).1 x y =
      if u = x - y then (omega n) ^ (v.val * y.val) else 0 := by
  rw [Submonoid.coe_mul, zpow_natCast, zpow_natCast, SubmonoidClass.coe_pow,
    SubmonoidClass.coe_pow, pauliP_val, pauliQ_val, Matrix.mul_apply, Finset.sum_eq_single y]
  · rw [pauliPMat_pow_apply', pauliQMat_pow_apply']
    have hu : Fin.ofNat n u.val = u := Fin.ext (Nat.mod_eq_of_lt u.isLt)
    have hiff : x = y + u ↔ u = x - y :=
      ⟨fun h ↦ by rw [h, add_comm, add_sub_cancel_right], fun h ↦ by rw [h, add_sub_cancel]⟩
    by_cases h : u = x - y <;> simp [h, hiff]
  · intro l _ hl; rw [pauliQMat_pow_apply', ite_eq_right_iff.mpr fun h ↦ (hl h).elim, mul_zero]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

private lemma zmod_add_val_eq_zero_iff (n : ℕ) [NeZero n] (x y : Fin n) :
    ((x.val : ZMod n) + (y.val : ZMod n) = 0) ↔ x = -y := by
  have hcast : ((x.val : ZMod n) + (y.val : ZMod n)) = (((x.val + y.val : ℕ) : ZMod n)) := by
    push_cast; rfl
  rw [hcast, ZMod.natCast_eq_zero_iff]
  constructor
  · intro hdvd
    exact eq_neg_of_add_eq_zero_left
      (Fin.ext (by rw [Fin.val_add]; exact Nat.mod_eq_zero_of_dvd hdvd))
  · rintro rfl
    have hadd : (-y + y).val = 0 := by simp
    rw [Fin.val_add] at hadd
    exact Nat.dvd_of_mod_eq_zero hadd

/-- Weyl expansion of the parity operator for odd subsystem dimensions:
$N P = \sum_{(a, b)} \widetilde{W}(a, b)$ with $N = \prod_i d_i$. -/
theorem parityOp_weyl_expansion {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)]
    (hd : ∀ i, Odd (d i)) :
    (Fintype.card (MultiIdx d) : ℂ) • (parityOp d).1 =
      ∑ p : MultiIdx d × MultiIdx d,
        (symWeyl d (fun i ↦ ((p.1 i).val : ℤ)) (fun i ↦ ((p.2 i).val : ℤ))).1 := by
  ext x y
  rw [Matrix.smul_apply, smul_eq_mul, parityOp_val, parityMat_apply, Matrix.sum_apply,
    Fintype.sum_prod_type]
  let F : (i : Fin k) → Fin (d i) → Fin (d i) → ℂ := fun i u_i v_i ↦
    if u_i = x i - y i then
      (omega (d i)) ^ (halfL d * (u_i.val : ℤ) * (v_i.val : ℤ) +
        (v_i.val : ℤ) * ((y i).val : ℤ))
    else 0
  have hterm : ∀ (u v : MultiIdx d),
      (symWeyl d (fun i ↦ ((u i).val : ℤ)) (fun i ↦ ((v i).val : ℤ))).1 x y =
        ∏ i : Fin k, F i (u i) (v i) := by
    intro u v
    rw [symWeyl_def, Submonoid.coe_mul, scalarUnit_val, smul_mul_assoc, one_mul,
      Matrix.smul_apply, smul_eq_mul, weylOp_def, kronUnit_val, kronProd_apply]
    dsimp only [symWeylPhase]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [pauli_fin_mul_apply]
    by_cases hu : u i = x i - y i
    · simp only [F, hu, ↓reduceIte]
      rw [← zpow_natCast (omega (d i)) ((v i).val * (y i).val), Nat.cast_mul,
        ← zpow_add₀ (omega_ne_zero (d i))]
    · simp [F, hu]
  simp_rw [hterm]
  have hsum_v : ∀ u : MultiIdx d,
      (∑ v : MultiIdx d, ∏ i : Fin k, F i (u i) (v i)) =
        ∏ i : Fin k, ∑ v_i : Fin (d i), F i (u i) v_i :=
    fun u ↦ (Fintype.prod_sum fun i v_i ↦ F i (u i) v_i).symm
  simp_rw [hsum_v]
  rw [← Fintype.prod_sum fun i u_i ↦ ∑ v_i : Fin (d i), F i u_i v_i]
  have hfactor : ∀ i : Fin k,
      (∑ u_i : Fin (d i), ∑ v_i : Fin (d i), F i u_i v_i) =
        if x i = -(y i) then (d i : ℂ) else 0 := by
    intro i
    rw [Finset.sum_eq_single (x i - y i)]
    · have hsum_eq : (∑ v_i : Fin (d i), F i (x i - y i) v_i) =
          ∑ v_i : Fin (d i),
            ((omega (d i)) ^ (halfL d * ((x i - y i).val : ℤ) + ((y i).val : ℤ))) ^
              v_i.val :=
        Finset.sum_congr rfl fun v_i _ ↦ by
          simp only [F, ↓reduceIte]; rw [← zpow_natCast, ← zpow_mul]; congr 1; ring
      rw [hsum_eq, sum_omega_zpow_fin]
      have hdvd_iff :
          (d i : ℤ) ∣ (halfL d * ((x i - y i).val : ℤ) + ((y i).val : ℤ)) ↔
            x i = -(y i) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        have h2half := two_mul_halfL_zmod d hd i
        have hz2 :
            (((halfL d * ((x i - y i).val : ℤ) + ((y i).val : ℤ) : ℤ) : ZMod (d i)) = 0) ↔
              (2 : ZMod (d i)) *
                ((halfL d * ((x i - y i).val : ℤ) + ((y i).val : ℤ) : ℤ) : ZMod (d i)) = 0 := by
          refine ⟨fun h ↦ by simp [h], fun h ↦ ?_⟩
          have h1 := congrArg ((halfL d : ZMod (d i)) * ·) h
          rwa [mul_zero, ← mul_assoc, mul_comm (halfL d : ZMod (d i)) 2, h2half, one_mul] at h1
        have hsub :
            ((x i - y i).val : ZMod (d i)) =
              ((x i).val : ZMod (d i)) - ((y i).val : ZMod (d i)) := by
          have hadd := congrArg Fin.val (sub_add_cancel (x i) (y i)).symm
          rw [Fin.val_add] at hadd
          have hcast : ((x i).val : ZMod (d i)) =
              ((x i - y i).val : ZMod (d i)) + ((y i).val : ZMod (d i)) := by
            rw [hadd, ZMod.natCast_mod]; push_cast; rfl
          exact eq_sub_of_add_eq hcast.symm
        have hmul2 :
            (2 : ZMod (d i)) *
                ((halfL d * ((x i - y i).val : ℤ) + ((y i).val : ℤ) : ℤ) : ZMod (d i)) =
              ((x i).val : ZMod (d i)) + ((y i).val : ZMod (d i)) := by
          push_cast
          calc
            (2 : ZMod (d i)) *
                ((halfL d : ZMod (d i)) * ((x i - y i).val : ZMod (d i)) +
                  ((y i).val : ZMod (d i)))
                = ((2 : ZMod (d i)) * (halfL d : ZMod (d i))) *
                    ((x i - y i).val : ZMod (d i)) + 2 * ((y i).val : ZMod (d i)) := by ring
            _ = ((x i - y i).val : ZMod (d i)) + 2 * ((y i).val : ZMod (d i)) := by
              rw [h2half, one_mul]
            _ = ((x i).val : ZMod (d i)) + ((y i).val : ZMod (d i)) := by rw [hsub]; ring
        rw [hz2, hmul2]
        exact zmod_add_val_eq_zero_iff (d i) (x i) (y i)
      exact if_congr hdvd_iff rfl rfl
    · intro u_i _ hu; simp [F, hu]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  simp_rw [hfactor]
  have hcard : (Fintype.card (MultiIdx d) : ℂ) = ∏ i : Fin k, (d i : ℂ) := by
    rw [Fintype.card_pi]; simp
  rw [hcard]
  by_cases hxy : x = -y
  · simp [hxy]
  · simp only [hxy, ↓reduceIte, mul_zero]
    rcases Function.ne_iff.mp hxy with ⟨i, hi⟩
    exact (Finset.prod_eq_zero (Finset.mem_univ i)
      (ite_eq_right_iff.mpr fun h ↦ (hi h).elim)).symm

/-! ### Intertwining symmetric Weyl operators and commuting with `parityOp` -/

private lemma conj_scalarUnit_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix.unitaryGroup ι ℂ) (z : unitary ℂ) (X : Matrix.unitaryGroup ι ℂ) :
    V * (scalarUnit ι z * X) * V⁻¹ = scalarUnit ι z * (V * X * V⁻¹) := by
  rw [← mul_assoc V, ← scalarUnit_comm ι z V, mul_assoc (scalarUnit ι z),
    mul_assoc (scalarUnit ι z)]

private lemma symPhase_sq_pow_halfL {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)]
    (hd : ∀ i, Odd (d i)) (e : Fin k → ℤ) :
    ((⟨∏ i, (omega (d i)) ^ (halfL d * e i),
      Submonoid.prod_mem _ fun i _ ↦ omega_zpow_mem_unitary (d i) _⟩ : unitary ℂ) ^ (2 : ℤ)) ^
      halfL d =
    ⟨∏ i, (omega (d i)) ^ (halfL d * e i),
      Submonoid.prod_mem _ fun i _ ↦ omega_zpow_mem_unitary (d i) _⟩ := by
  have hlcm :
      (⟨∏ i, (omega (d i)) ^ (halfL d * e i),
        Submonoid.prod_mem _ fun i _ ↦ omega_zpow_mem_unitary (d i) _⟩ : unitary ℂ) ^
        ((Finset.univ.lcm d : ℕ) : ℤ) = 1 := by
    apply Subtype.ext
    rw [Unitary.coe_zpow, OneMemClass.coe_one]
    dsimp only
    rw [← Finset.prod_zpow]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rw [← zpow_mul, omega_zpow_eq_one_iff]
    exact dvd_mul_of_dvd_right
      (Int.natCast_dvd_natCast.mpr (Finset.dvd_lcm (Finset.mem_univ i))) _
  rw [← zpow_mul, two_mul_halfL d hd, zpow_add, zpow_one, hlcm, one_mul]

private lemma triv_bihom_of_gens {k : ℕ} (g : (Fin k → ℤ) → (Fin k → ℤ) → unitary ℂ)
    (hmul : ∀ a₁ b₁ a₂ b₂, g (a₁ + a₂) (b₁ + b₂) = g a₁ b₁ * g a₂ b₂)
    (hP : ∀ j, g (Pi.single j 1) 0 = 1) (hQ : ∀ j, g 0 (Pi.single j 1) = 1) :
    ∀ a b, g a b = 1 := by
  let e : Fin k → Fin k → ℤ := fun j ↦ Pi.single j 1
  have h0 : g 0 0 = 1 := by
    have h := hmul 0 0 0 0; rw [add_zero] at h
    exact mul_left_cancel (a := g 0 0) (h.symm.trans (mul_one _).symm)
  have hneg : ∀ a b, g (-a) (-b) = (g a b)⁻¹ := fun a b ↦
    mul_left_cancel (a := g a b)
      (by rw [← hmul, add_neg_cancel, add_neg_cancel, h0, mul_inv_cancel])
  have hzsmul : ∀ (m : ℤ) a b, g (fun i ↦ m * a i) (fun i ↦ m * b i) = g a b ^ m := by
    intro m a b
    have hnat : ∀ n : ℕ, g (fun i ↦ (n : ℤ) * a i) (fun i ↦ (n : ℤ) * b i) = g a b ^ n := by
      intro n
      induction n with
      | zero =>
        rw [show (fun i ↦ ((0 : ℕ) : ℤ) * a i) = 0 by ext i; simp,
          show (fun i ↦ ((0 : ℕ) : ℤ) * b i) = 0 by ext i; simp, pow_zero, h0]
      | succ n ih =>
        have ha : (fun i ↦ ((n + 1 : ℕ) : ℤ) * a i) = (fun i ↦ (n : ℤ) * a i) + a := by
          ext i; simp only [Pi.add_apply]; push_cast; ring
        have hb : (fun i ↦ ((n + 1 : ℕ) : ℤ) * b i) = (fun i ↦ (n : ℤ) * b i) + b := by
          ext i; simp only [Pi.add_apply]; push_cast; ring
        rw [ha, hb, hmul, ih, pow_succ]
    rcases Int.natAbs_eq m with hm | hm
    · rw [hm, zpow_natCast]; exact hnat m.natAbs
    · have ha : (fun i ↦ m * a i) = -(fun i ↦ (m.natAbs : ℤ) * a i) := by
        ext i; simp only [Pi.neg_apply]; conv_lhs => rw [hm, neg_mul]
      have hb : (fun i ↦ m * b i) = -(fun i ↦ (m.natAbs : ℤ) * b i) := by
        ext i; simp only [Pi.neg_apply]; conv_lhs => rw [hm, neg_mul]
      rw [ha, hb, hneg, hnat]; conv_rhs => rw [hm, zpow_neg, zpow_natCast]
  intro a b
  have hsum : ∀ s : Finset (Fin k),
      g (fun i ↦ ∑ j ∈ s, a j * e j i) (fun i ↦ ∑ j ∈ s, b j * e j i) = 1 := by
    intro s
    induction s using Finset.induction with
    | empty => simp only [Finset.sum_empty]; exact h0
    | insert j s hj ih =>
      have ha : (fun i ↦ ∑ r ∈ insert j s, a r * e r i) =
          (fun i ↦ a j * e j i) + (fun i ↦ ∑ r ∈ s, a r * e r i) := by
        ext i; simp [Finset.sum_insert hj]
      have hb : (fun i ↦ ∑ r ∈ insert j s, b r * e r i) =
          (fun i ↦ b j * e j i) + (fun i ↦ ∑ r ∈ s, b r * e r i) := by
        ext i; simp [Finset.sum_insert hj]
      have hz0a : (fun i ↦ a j * (0 : Fin k → ℤ) i) = 0 := by ext i; simp
      have hz0b : (fun i ↦ b j * (0 : Fin k → ℤ) i) = 0 := by ext i; simp
      have hPj : g (fun i ↦ a j * e j i) 0 = 1 := by
        have h := hzsmul (a j) (e j) 0; rwa [hz0a, hP j, one_zpow] at h
      have hQj : g 0 (fun i ↦ b j * e j i) = 1 := by
        have h := hzsmul (b j) 0 (e j); rwa [hz0b, hQ j, one_zpow] at h
      have hPQ := hmul (fun i ↦ a j * e j i) 0 0 (fun i ↦ b j * e j i)
      simp only [add_zero, zero_add, hPj, hQj, mul_one] at hPQ
      rw [ha, hb, hmul, hPQ, ih, one_mul]
  have ha_univ : (fun i ↦ ∑ j : Fin k, a j * e j i) = a := by
    ext i; simp [e, Pi.single_apply, Finset.sum_ite_eq]
  have hb_univ : (fun i ↦ ∑ j : Fin k, b j * e j i) = b := by
    ext i; simp [e, Pi.single_apply, Finset.sum_ite_eq]
  have hu := hsum Finset.univ
  rwa [ha_univ, hb_univ] at hu

private noncomputable def adCliffordToProj {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)] :
    cliffordGroup d →* projCliffordGroup d where
  toFun U := ⟨adUnit U.1, (mem_projCliffordGroup_iff d _).mpr ⟨U.1, U.2, rfl⟩⟩
  map_one' := Subtype.ext (map_one adUnit)
  map_mul' _ _ := Subtype.ext (map_mul adUnit _ _)

private noncomputable def adCliffordToSp {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)] :
    cliffordGroup d →* Sp d :=
  (projCliffordToSp d).comp (adCliffordToProj d)

private lemma adCliffordToSp_surjective {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)] :
    Function.Surjective (adCliffordToSp d) := by
  intro h
  obtain ⟨φ, hφ⟩ := projCliffordToSp_surjective d h
  rcases (mem_projCliffordGroup_iff d φ.1).mp φ.2 with ⟨U, hU, hU_eq⟩
  have hφ' : adCliffordToProj d ⟨U, hU⟩ = φ := Subtype.ext hU_eq
  exact ⟨⟨U, hU⟩, by rw [adCliffordToSp, MonoidHom.comp_apply, hφ', hφ]⟩

private lemma adCliffordToSp_ker_eq {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)] :
    (adCliffordToSp d).ker = (cliffordToSp d).ker := by
  ext U
  rw [MonoidHom.mem_ker, adCliffordToSp, MonoidHom.comp_apply, ← MonoidHom.mem_ker,
    mem_ker_projCliffordToSp_iff]
  change adUnit U.1 ∈ projHeisenbergGroup d ↔ U ∈ (cliffordToSp d).ker
  rw [adUnit_mem_projHeisenbergGroup_iff, mem_ker_cliffordToSp_iff]

private noncomputable def spKernelTwistEquiv {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)] :
    Sp d ≃* Sp d :=
  (QuotientGroup.quotientKerEquivOfSurjective (adCliffordToSp d)
    (adCliffordToSp_surjective d)).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq (adCliffordToSp_ker_eq d)).trans
      (QuotientGroup.quotientKerEquivOfSurjective (cliffordToSp d) (cliffordToSp_surjective d)))

private lemma spKernelTwistEquiv_adCliffordToSp {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)]
    (U : cliffordGroup d) :
    spKernelTwistEquiv d (adCliffordToSp d U) = cliffordToSp d U := by
  dsimp only [spKernelTwistEquiv]
  rw [MulEquiv.trans_apply, MulEquiv.trans_apply]
  have h1 :
      (QuotientGroup.quotientKerEquivOfSurjective (adCliffordToSp d)
          (adCliffordToSp_surjective d)).symm (adCliffordToSp d U) =
        QuotientGroup.mk U := by
    rw [MulEquiv.symm_apply_eq]
    exact (QuotientGroup.kerLift_mk (adCliffordToSp d) U).symm
  rw [h1]
  exact QuotientGroup.kerLift_mk (cliffordToSp d) U

/-- For every symplectic class `h : Sp d` (with odd dimensions), there exists
`U ∈ cliffordGroup d` whose adjoint action induces `h` and intertwines the symmetric Weyl
operators without extra scalar phases:
`U * symWeyl d a b * U⁻¹ = symWeyl d (H.actFst a b) (H.actSnd a b)`. -/
theorem exists_clifford_intertwiner_symWeyl {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)]
    (hd : ∀ i, Odd (d i)) (h : Sp d) :
    ∃ U : cliffordGroup d, IsSympAction d (adUnit U.1) h ∧
      ∀ H : SMat d, SQuot.mk d H = h.val → ∀ a b : Fin k → ℤ,
        U.1 * symWeyl d a b * (U.1)⁻¹ = symWeyl d (H.actFst a b) (H.actSnd a b) := by
  rcases Sp.exists_rep h with ⟨H, _, hH_eq⟩
  have hH_rep : SQuot.mk d H = h.val := by rw [hH_eq, Sp.mkOfSMat_val]
  obtain ⟨φ, hφ⟩ := projCliffordToSp_surjective d h
  rcases (mem_projCliffordGroup_iff d φ.1).mp φ.2 with ⟨V_u, hV_u, hV_eq⟩
  let V : cliffordGroup d := ⟨V_u, hV_u⟩
  have hV_symp : IsSympAction d (adUnit V.1) h := by
    rw [hV_eq]; exact (projCliffordToSp_eq_iff d φ h).mp hφ
  have hV_act := (isSympAction_def _ _ _).mp hV_symp
  have hex_chi : ∀ a b : Fin k → ℤ, ∃ χ : unitary ℂ,
      V.1 * symWeyl d a b * (V.1)⁻¹ =
        scalarUnit (MultiIdx d) χ * symWeyl d (H.actFst a b) (H.actSnd a b) := by
    intro a b
    obtain ⟨z, hz⟩ := hV_act H hH_rep a b
    have hV_weyl : V.1 * weylOp d a b * (V.1)⁻¹ =
        scalarUnit (MultiIdx d) z * weylOp d (H.actFst a b) (H.actSnd a b) :=
      Subtype.ext (by simpa [adUnit_apply, Submonoid.coe_mul] using hz)
    refine ⟨symWeylPhase d a b * z * (symWeylPhase d (H.actFst a b) (H.actSnd a b))⁻¹, ?_⟩
    rw [symWeyl_def, conj_scalarUnit_mul, hV_weyl,
      symWeyl_def (d := d) (H.actFst a b) (H.actSnd a b),
      ← mul_assoc (scalarUnit _ (symWeylPhase d a b)), scalarUnit_mul,
      ← mul_assoc (scalarUnit _ _), scalarUnit_mul, inv_mul_cancel_right]
  choose χ hχ using hex_chi
  have hχ_mul : ∀ a₁ b₁ a₂ b₂ : Fin k → ℤ, χ (a₁ + a₂) (b₁ + b₂) = χ a₁ b₁ * χ a₂ b₂ := by
    intro a₁ b₁ a₂ b₂
    let μ : (Fin k → ℤ) → (Fin k → ℤ) → (Fin k → ℤ) → (Fin k → ℤ) → unitary ℂ :=
      fun x₁ y₁ x₂ y₂ ↦
        ⟨∏ i, (omega (d i)) ^ (halfL d * (x₂ i * y₁ i - x₁ i * y₂ i)),
          Submonoid.prod_mem _ fun i _ ↦ omega_zpow_mem_unitary (d i) _⟩
    have hrel : ∀ x₁ y₁ x₂ y₂ : Fin k → ℤ,
        μ x₁ y₁ x₂ y₂ * χ (x₁ + x₂) (y₁ + y₂) =
          χ x₁ y₁ * χ x₂ y₂ *
            μ (H.actFst x₁ y₁) (H.actSnd x₁ y₁) (H.actFst x₂ y₂) (H.actSnd x₂ y₂) := by
      intro x₁ y₁ x₂ y₂
      have hLHS :
          (V.1 * symWeyl d x₁ y₁ * (V.1)⁻¹) * (V.1 * symWeyl d x₂ y₂ * (V.1)⁻¹) =
            scalarUnit (MultiIdx d) (μ x₁ y₁ x₂ y₂ * χ (x₁ + x₂) (y₁ + y₂)) *
              symWeyl d (H.actFst (x₁ + x₂) (y₁ + y₂)) (H.actSnd (x₁ + x₂) (y₁ + y₂)) := by
        calc
          (V.1 * symWeyl d x₁ y₁ * (V.1)⁻¹) * (V.1 * symWeyl d x₂ y₂ * (V.1)⁻¹)
              = V.1 * (symWeyl d x₁ y₁ * symWeyl d x₂ y₂) * (V.1)⁻¹ := by
            simp only [mul_assoc, inv_mul_cancel_left]
          _ = scalarUnit (MultiIdx d) (μ x₁ y₁ x₂ y₂) *
                (V.1 * symWeyl d (x₁ + x₂) (y₁ + y₂) * (V.1)⁻¹) := by
            rw [symWeyl_mul d hd, conj_scalarUnit_mul]
          _ = scalarUnit (MultiIdx d) (μ x₁ y₁ x₂ y₂ * χ (x₁ + x₂) (y₁ + y₂)) *
                symWeyl d (H.actFst (x₁ + x₂) (y₁ + y₂)) (H.actSnd (x₁ + x₂) (y₁ + y₂)) := by
            rw [hχ, ← mul_assoc, scalarUnit_mul]
      have hRHS :
          (V.1 * symWeyl d x₁ y₁ * (V.1)⁻¹) * (V.1 * symWeyl d x₂ y₂ * (V.1)⁻¹) =
            scalarUnit (MultiIdx d)
                (χ x₁ y₁ * χ x₂ y₂ *
                  μ (H.actFst x₁ y₁) (H.actSnd x₁ y₁) (H.actFst x₂ y₂) (H.actSnd x₂ y₂)) *
              symWeyl d (H.actFst (x₁ + x₂) (y₁ + y₂)) (H.actSnd (x₁ + x₂) (y₁ + y₂)) := by
        rw [hχ x₁ y₁, hχ x₂ y₂, scalarUnit_mul_pair, symWeyl_mul d hd, ← mul_assoc,
          scalarUnit_mul, SMat.actFst_add, SMat.actSnd_add]
      exact @scalarUnit_injective (MultiIdx d) _ _ ⟨0⟩ _ _
        (mul_right_cancel (hLHS.symm.trans hRHS))
    let μ₁ := μ a₁ b₁ a₂ b₂
    let μ₂ := μ (H.actFst a₁ b₁) (H.actSnd a₁ b₁) (H.actFst a₂ b₂) (H.actSnd a₂ b₂)
    have hμ_inv : ∀ x₁ y₁ x₂ y₂, μ x₂ y₂ x₁ y₁ = (μ x₁ y₁ x₂ y₂)⁻¹ := fun x₁ y₁ x₂ y₂ ↦ by
      apply mul_left_cancel (a := μ x₁ y₁ x₂ y₂)
      rw [mul_inv_cancel]
      apply Subtype.ext
      simp only [μ, Submonoid.coe_mul, OneMemClass.coe_one, ← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun i _ ↦ ?_
      rw [← zpow_add₀ (omega_ne_zero (d i))]
      have hz : halfL d * (x₂ i * y₁ i - x₁ i * y₂ i) +
          halfL d * (x₁ i * y₂ i - x₂ i * y₁ i) = 0 := by ring
      rw [hz, zpow_zero]
    have h1 := hrel a₁ b₁ a₂ b₂
    have h2 := hrel a₂ b₂ a₁ b₁
    rw [add_comm a₂ a₁, add_comm b₂ b₁, hμ_inv a₁ b₁ a₂ b₂, hμ_inv (H.actFst a₁ b₁) _ _ _,
      mul_comm (χ a₂ b₂) (χ a₁ b₁)] at h2
    have hdiv := congrArg₂ (· * ·⁻¹) h1 h2
    have hne : ∀ x : unitary ℂ, x.1 ≠ 0 :=
      fun x ↦ right_ne_zero_of_mul_eq_one (Unitary.coe_star_mul_self x)
    have hLHS_sq : (μ₁ * χ (a₁ + a₂) (b₁ + b₂)) * (μ₁⁻¹ * χ (a₁ + a₂) (b₁ + b₂))⁻¹ =
        μ₁ ^ (2 : ℤ) := by
      apply Subtype.ext
      simp only [Submonoid.coe_mul, Unitary.coe_inv, zpow_two]
      field_simp [hne]
    have hRHS_sq : (χ a₁ b₁ * χ a₂ b₂ * μ₂) * (χ a₁ b₁ * χ a₂ b₂ * μ₂⁻¹)⁻¹ =
        μ₂ ^ (2 : ℤ) := by
      apply Subtype.ext
      simp only [Submonoid.coe_mul, Unitary.coe_inv, zpow_two]
      field_simp [hne]
    rw [hLHS_sq, hRHS_sq] at hdiv
    have hμ_eq : μ₁ = μ₂ := by
      have hhalf := congrArg (· ^ halfL d) hdiv
      rwa [symPhase_sq_pow_halfL d hd, symPhase_sq_pow_halfL d hd] at hhalf
    have hcomm : χ (a₁ + a₂) (b₁ + b₂) * μ₁ = (χ a₁ b₁ * χ a₂ b₂) * μ₂ := by
      rw [show χ (a₁ + a₂) (b₁ + b₂) * μ₁ = μ₁ * χ (a₁ + a₂) (b₁ + b₂) from
        Subtype.ext (mul_comm _ _)]
      exact h1
    rw [hμ_eq] at hcomm
    exact mul_right_cancel hcomm
  let e : Fin k → Fin k → ℤ := fun j ↦ Pi.single j 1
  have hχ_pow : ∀ j : Fin k, (χ (e j) 0).1 ^ (d j) = 1 ∧ (χ 0 (e j)).1 ^ (d j) = 1 := by
    intro j
    have hpow_gen : ∀ a b : Fin k → ℤ,
        (∀ i, (d i : ℤ) ∣ (d j : ℤ) * a i) → (∀ i, (d i : ℤ) ∣ (d j : ℤ) * b i) →
        (χ a b).1 ^ (d j) = 1 := by
      intro a b ha hb
      have hw1 : symWeyl d a b ^ (d j) = 1 := by
        rw [symWeyl_pow d hd, ← symWeyl_zero d]
        exact symWeyl_congr d
          (fun i ↦ by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (ha i))
          (fun i ↦ by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hb i))
      have hw2 : symWeyl d (H.actFst a b) (H.actSnd a b) ^ (d j) = 1 := by
        rw [symWeyl_pow d hd, ← symWeyl_zero d]
        refine symWeyl_congr d (fun i ↦ ?_) (fun i ↦ ?_)
        · have hcon := SMat.actFst_congruent (SMat.congruent_refl H) (i := i)
            (a₁ := fun r ↦ (d j : ℤ) * a r) (b₁ := fun r ↦ (d j : ℤ) * b r)
            (a₂ := 0) (b₂ := 0) fun r ↦
              ⟨by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (ha r),
               by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hb r)⟩
          have hlin : H.actFst (fun r ↦ (d j : ℤ) * a r) (fun r ↦ (d j : ℤ) * b r) i =
              (d j : ℤ) * H.actFst a b i := by
            simp only [SMat.actFst_apply, Finset.mul_sum]
            exact Finset.sum_congr rfl fun r _ ↦ by ring
          rw [SMat.actFst_zero] at hcon
          rw [← hlin]; simpa using hcon
        · have hcon := SMat.actSnd_congruent (SMat.congruent_refl H) (i := i)
            (a₁ := fun r ↦ (d j : ℤ) * a r) (b₁ := fun r ↦ (d j : ℤ) * b r)
            (a₂ := 0) (b₂ := 0) fun r ↦
              ⟨by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (ha r),
               by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hb r)⟩
          have hlin : H.actSnd (fun r ↦ (d j : ℤ) * a r) (fun r ↦ (d j : ℤ) * b r) i =
              (d j : ℤ) * H.actSnd a b i := by
            simp only [SMat.actSnd_apply, Finset.mul_sum]
            exact Finset.sum_congr rfl fun r _ ↦ by ring
          rw [SMat.actSnd_zero] at hcon
          rw [← hlin]; simpa using hcon
      have hconj := congrArg (· ^ (d j)) (hχ a b)
      rw [conj_pow, hw1, mul_one, mul_inv_cancel, scalarUnit_mul_pow, hw2, mul_one,
        ← scalarUnit_one] at hconj
      exact congrArg Subtype.val (@scalarUnit_injective (MultiIdx d) _ _ ⟨0⟩ _ _ hconj.symm)
    constructor
    · refine hpow_gen (e j) 0 (fun i ↦ ?_) (fun _ ↦ by simp)
      by_cases hij : i = j <;> simp [e, hij]
    · refine hpow_gen 0 (e j) (fun _ ↦ by simp) (fun i ↦ ?_)
      by_cases hij : i = j <;> simp [e, hij]
  choose u₀ hu₀ using fun j ↦ exists_zpow_omega_of_pow_eq_one (hχ_pow j).2
  choose r₀ hr₀ using fun j ↦ exists_zpow_omega_of_pow_eq_one (hχ_pow j).1
  let v₀ : Fin k → ℤ := fun j ↦ -r₀ j
  let W₀ := symWeyl d u₀ v₀
  have hW₀_mem : W₀ ∈ heisenbergGroup d := by
    dsimp only [W₀]
    rw [symWeyl_def]
    exact (heisenbergGroup d).mul_mem (scalarUnit_mem_heisenbergGroup d _)
      (weylOp_mem_heisenbergGroup d u₀ v₀)
  let U : cliffordGroup d :=
    ⟨V.1 * W₀, (cliffordGroup d).mul_mem V.2 (heisenbergGroup_le_cliffordGroup d hW₀_mem)⟩
  have hU_sp : IsSympAction d (adUnit U.1) h := by
    have hW₀_ker : (⟨W₀, heisenbergGroup_le_cliffordGroup d hW₀_mem⟩ : cliffordGroup d) ∈
        (adCliffordToSp d).ker := by
      rw [adCliffordToSp_ker_eq, mem_ker_cliffordToSp_iff]; exact hW₀_mem
    have hU_eq : U = V * ⟨W₀, heisenbergGroup_le_cliffordGroup d hW₀_mem⟩ := rfl
    have hact_sp : adCliffordToSp d U = h := by
      rw [hU_eq, map_mul, MonoidHom.mem_ker.mp hW₀_ker, mul_one, adCliffordToSp,
        MonoidHom.comp_apply]
      exact (projCliffordToSp_eq_iff d (adCliffordToProj d V) h).mpr hV_symp
    exact (projCliffordToSp_eq_iff d (adCliffordToProj d U) h).mp hact_sp
  let ζ : (Fin k → ℤ) → (Fin k → ℤ) → unitary ℂ := fun a b ↦
    ⟨∏ i, (omega (d i)) ^ (a i * v₀ i - u₀ i * b i),
      Submonoid.prod_mem _ fun i _ ↦ omega_zpow_mem_unitary (d i) _⟩
  have hU_conj : ∀ a b : Fin k → ℤ,
      U.1 * symWeyl d a b * (U.1)⁻¹ =
        scalarUnit (MultiIdx d) (ζ a b * χ a b) * symWeyl d (H.actFst a b) (H.actSnd a b) := by
    intro a b
    have hW : W₀ * symWeyl d a b * W₀⁻¹ = scalarUnit (MultiIdx d) (ζ a b) * symWeyl d a b := by
      rw [symWeyl_comm d u₀ v₀ a b, mul_assoc (scalarUnit _ _), mul_assoc (symWeyl d a b),
        mul_inv_cancel, mul_one]
    calc
      U.1 * symWeyl d a b * (U.1)⁻¹ = V.1 * (W₀ * symWeyl d a b * W₀⁻¹) * (V.1)⁻¹ := by
        simp only [U, mul_inv_rev, mul_assoc]
      _ = scalarUnit (MultiIdx d) (ζ a b) * (V.1 * symWeyl d a b * (V.1)⁻¹) := by
        rw [hW, conj_scalarUnit_mul]
      _ = scalarUnit (MultiIdx d) (ζ a b * χ a b) * symWeyl d (H.actFst a b) (H.actSnd a b) := by
        rw [hχ, ← mul_assoc, scalarUnit_mul]
  have hg_all : ∀ a b : Fin k → ℤ, ζ a b * χ a b = 1 := by
    refine triv_bihom_of_gens (fun a b ↦ ζ a b * χ a b) ?_ ?_ ?_
    · intro a₁ b₁ a₂ b₂
      have hζ : ζ (a₁ + a₂) (b₁ + b₂) = ζ a₁ b₁ * ζ a₂ b₂ := Subtype.ext (by
        simp only [ζ, Submonoid.coe_mul, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [← zpow_add₀ (omega_ne_zero (d i))]; congr 1; simp only [Pi.add_apply]; ring)
      rw [hζ, hχ_mul]; exact Subtype.ext (by simp only [Submonoid.coe_mul]; ring)
    · intro j; apply Subtype.ext
      dsimp only [ζ]; rw [Submonoid.coe_mul, OneMemClass.coe_one, hr₀ j]
      dsimp only
      rw [Finset.prod_eq_single j]
      · simp [v₀, zpow_neg, inv_mul_cancel₀ (zpow_ne_zero _ (omega_ne_zero (d j)))]
      · intro i _ hij; simp [hij]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro j; apply Subtype.ext
      dsimp only [ζ]; rw [Submonoid.coe_mul, OneMemClass.coe_one, hu₀ j]
      dsimp only
      rw [Finset.prod_eq_single j]
      · simp [zpow_neg, inv_mul_cancel₀ (zpow_ne_zero _ (omega_ne_zero (d j)))]
      · intro i _ hij; simp [hij]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
  refine ⟨U, hU_sp, fun H' hH' a b ↦ ?_⟩
  have hcongr : H'.Congruent H := (SQuot.mk_eq_iff H' H).mp (hH'.trans hH_rep.symm)
  have hsym_eq : symWeyl d (H'.actFst a b) (H'.actSnd a b) =
      symWeyl d (H.actFst a b) (H.actSnd a b) :=
    symWeyl_congr d
      (fun i ↦ SMat.actFst_congruent hcongr (fun _ ↦ ⟨rfl, rfl⟩) i)
      (fun i ↦ SMat.actSnd_congruent hcongr (fun _ ↦ ⟨rfl, rfl⟩) i)
  rw [hU_conj a b, hg_all a b, scalarUnit_one, one_mul, hsym_eq]

private noncomputable def phaseSpaceMap {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)]
    (H : SMat d) : MultiIdx d × MultiIdx d → MultiIdx d × MultiIdx d :=
  fun p ↦
    (fun i ↦ ⟨(H.actFst (fun j ↦ ((p.1 j).val : ℤ))
      (fun j ↦ ((p.2 j).val : ℤ)) i).natMod (d i), Int.natMod_lt (NeZero.ne (d i))⟩,
     fun i ↦ ⟨(H.actSnd (fun j ↦ ((p.1 j).val : ℤ))
      (fun j ↦ ((p.2 j).val : ℤ)) i).natMod (d i), Int.natMod_lt (NeZero.ne (d i))⟩)

private lemma natMod_zmod_eq (n : ℕ) [NeZero n] (m : ℤ) :
    (((m.natMod n : ℕ) : ℤ) : ZMod n) = (m : ZMod n) := by
  have hnn : 0 ≤ m % (n : ℤ) := Int.emod_nonneg _ (Nat.cast_ne_zero.mpr (NeZero.ne n))
  rw [Int.natMod, Int.toNat_of_nonneg hnn]
  exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ n).mpr
    ⟨m / (n : ℤ), by linarith [Int.mul_ediv_add_emod m (n : ℤ)]⟩

private lemma phaseSpaceMap_comp_congruent_one {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)]
    {A B : SMat d} (hAB : (A * B).Congruent 1) (p : MultiIdx d × MultiIdx d) :
    phaseSpaceMap d A (phaseSpaceMap d B p) = p := by
  let idxA : MultiIdx d × MultiIdx d → Fin k → ℤ := fun q j ↦ ((q.1 j).val : ℤ)
  let idxB : MultiIdx d × MultiIdx d → Fin k → ℤ := fun q j ↦ ((q.2 j).val : ℤ)
  have hAB1 : ∀ i,
      (A.actFst (idxA (phaseSpaceMap d B p)) (idxB (phaseSpaceMap d B p)) i : ZMod (d i)) =
        idxA p i := fun i ↦ by
    have hcon := SMat.actFst_congruent (SMat.congruent_refl A) (i := i)
      (a₁ := idxA (phaseSpaceMap d B p)) (b₁ := idxB (phaseSpaceMap d B p))
      (a₂ := B.actFst (idxA p) (idxB p)) (b₂ := B.actSnd (idxA p) (idxB p))
      (fun j ↦ ⟨natMod_zmod_eq (d j) _, natMod_zmod_eq (d j) _⟩)
    rw [hcon, ← SMat.actFst_mul]
    simpa [SMat.actFst_one] using SMat.actFst_congruent hAB (fun _ ↦ ⟨rfl, rfl⟩) i
  have hAB2 : ∀ i,
      (A.actSnd (idxA (phaseSpaceMap d B p)) (idxB (phaseSpaceMap d B p)) i : ZMod (d i)) =
        idxB p i := fun i ↦ by
    have hcon := SMat.actSnd_congruent (SMat.congruent_refl A) (i := i)
      (a₁ := idxA (phaseSpaceMap d B p)) (b₁ := idxB (phaseSpaceMap d B p))
      (a₂ := B.actFst (idxA p) (idxB p)) (b₂ := B.actSnd (idxA p) (idxB p))
      (fun j ↦ ⟨natMod_zmod_eq (d j) _, natMod_zmod_eq (d j) _⟩)
    rw [hcon, ← SMat.actSnd_mul]
    simpa [SMat.actSnd_one] using SMat.actSnd_congruent hAB (fun _ ↦ ⟨rfl, rfl⟩) i
  apply Prod.ext <;> funext i <;> apply Fin.ext
  · have hmod := natMod_zmod_eq (d i)
      (A.actFst (idxA (phaseSpaceMap d B p)) (idxB (phaseSpaceMap d B p)) i)
    rw [hAB1 i] at hmod
    have hv := congrArg ZMod.val hmod
    dsimp only [idxA] at hv
    rw [Int.cast_natCast, Int.cast_natCast, ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt (Int.natMod_lt (NeZero.ne (d i))), Nat.mod_eq_of_lt (p.1 i).isLt] at hv
    exact hv
  · have hmod := natMod_zmod_eq (d i)
      (A.actSnd (idxA (phaseSpaceMap d B p)) (idxB (phaseSpaceMap d B p)) i)
    rw [hAB2 i] at hmod
    have hv := congrArg ZMod.val hmod
    dsimp only [idxB] at hv
    rw [Int.cast_natCast, Int.cast_natCast, ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt (Int.natMod_lt (NeZero.ne (d i))), Nat.mod_eq_of_lt (p.2 i).isLt] at hv
    exact hv

/-- Any unitary matrix intertwining `symWeyl` by a symplectic element $h \in \mathrm{Sp}_d$
commutes with the parity operator `parityOp d`. -/
theorem comm_parityOp_of_intertwines_symWeyl {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)]
    (hd : ∀ i, Odd (d i)) {h : Sp d} {U : Matrix.unitaryGroup (MultiIdx d) ℂ}
    (hU : ∀ H : SMat d, SQuot.mk d H = h.val → ∀ a b : Fin k → ℤ,
      U * symWeyl d a b * U⁻¹ = symWeyl d (H.actFst a b) (H.actSnd a b)) :
    U * parityOp d = parityOp d * U := by
  rcases Sp.exists_rep h with ⟨H, hH_symp, hH_eq⟩
  rcases Sp.exists_rep h⁻¹ with ⟨H', hH'_symp, hH'_eq⟩
  have hHH' : (H * H').Congruent 1 :=
    (Sp.mkOfSMat_eq_iff (H * H') 1 (SMat.mul_symp hH_symp hH'_symp) (SMat.one_symp d)).mp
      (by rw [← Sp.mkOfSMat_mul H H' hH_symp hH'_symp, ← hH_eq, ← hH'_eq, mul_inv_cancel,
        Sp.mkOfSMat_one (SMat.one_symp d)])
  have hH'H : (H' * H).Congruent 1 :=
    (Sp.mkOfSMat_eq_iff (H' * H) 1 (SMat.mul_symp hH'_symp hH_symp) (SMat.one_symp d)).mp
      (by rw [← Sp.mkOfSMat_mul H' H hH'_symp hH_symp, ← hH_eq, ← hH'_eq, inv_mul_cancel,
        Sp.mkOfSMat_one (SMat.one_symp d)])
  let e : MultiIdx d × MultiIdx d ≃ MultiIdx d × MultiIdx d :=
    { toFun := phaseSpaceMap d H
      invFun := phaseSpaceMap d H'
      left_inv := phaseSpaceMap_comp_congruent_one d hH'H
      right_inv := phaseSpaceMap_comp_congruent_one d hHH' }
  let idxA : MultiIdx d × MultiIdx d → Fin k → ℤ := fun p i ↦ ((p.1 i).val : ℤ)
  let idxB : MultiIdx d × MultiIdx d → Fin k → ℤ := fun p i ↦ ((p.2 i).val : ℤ)
  have hH_rep : SQuot.mk d H = h.val := by rw [hH_eq, Sp.mkOfSMat_val]
  have hconj_mat : U.1 * (parityOp d).1 * (U⁻¹).1 = (parityOp d).1 := by
    have hN_ne : (Fintype.card (MultiIdx d) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    apply smul_right_injective (Matrix (MultiIdx d) (MultiIdx d) ℂ) hN_ne
    calc
      (Fintype.card (MultiIdx d) : ℂ) • (U.1 * (parityOp d).1 * (U⁻¹).1)
          = U.1 * ((Fintype.card (MultiIdx d) : ℂ) • (parityOp d).1) * (U⁻¹).1 := by
        rw [mul_smul_comm, smul_mul_assoc]
      _ = U.1 * (∑ p : MultiIdx d × MultiIdx d, (symWeyl d (idxA p) (idxB p)).1) *
            (U⁻¹).1 := by rw [parityOp_weyl_expansion d hd]
      _ = ∑ p : MultiIdx d × MultiIdx d, (U * symWeyl d (idxA p) (idxB p) * U⁻¹).1 := by
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun p _ ↦ by simp only [Submonoid.coe_mul]
      _ = ∑ p : MultiIdx d × MultiIdx d,
            (symWeyl d (H.actFst (idxA p) (idxB p)) (H.actSnd (idxA p) (idxB p))).1 :=
        Finset.sum_congr rfl fun p _ ↦ by rw [hU H hH_rep (idxA p) (idxB p)]
      _ = ∑ p : MultiIdx d × MultiIdx d, (symWeyl d (idxA (e p)) (idxB (e p))).1 :=
        Finset.sum_congr rfl fun p _ ↦ congrArg Subtype.val
          (symWeyl_congr d (fun i ↦ (natMod_zmod_eq (d i) _).symm)
            (fun i ↦ (natMod_zmod_eq (d i) _).symm))
      _ = ∑ p : MultiIdx d × MultiIdx d, (symWeyl d (idxA p) (idxB p)).1 :=
        Fintype.sum_equiv e _ _ fun _ ↦ rfl
      _ = (Fintype.card (MultiIdx d) : ℂ) • (parityOp d).1 :=
        (parityOp_weyl_expansion d hd).symm
  have hconj_unit : U * parityOp d * U⁻¹ = parityOp d := Subtype.ext hconj_mat
  calc
    U * parityOp d = (U * parityOp d * U⁻¹) * U := by
      rw [mul_assoc (U * parityOp d), inv_mul_cancel, mul_one]
    _ = parityOp d * U := by rw [hconj_unit]

/-! ### Eigenbasis of `parityOp d` and the Weil parity-determinant ratio -/

private lemma neg_eq_self_iff_eq_zero {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)]
    (hd : ∀ i, Odd (d i)) (x : MultiIdx d) : -x = x ↔ x = 0 := by
  constructor
  · intro hx
    ext i
    have hxi : -(x i) = x i := congr_fun hx i
    have hadd : x i + x i = 0 := by
      conv_lhs => arg 1; rw [← hxi]
      exact neg_add_cancel (x i)
    have hval : (x i + x i).val = 0 := by rw [hadd]; rfl
    rw [Fin.val_add] at hval
    have hdvd : d i ∣ 2 * (x i).val := by rw [two_mul]; exact Nat.dvd_of_mod_eq_zero hval
    have hdvd1 : d i ∣ (x i).val := (Nat.coprime_two_right.mpr (hd i)).dvd_of_dvd_mul_left hdvd
    exact (Nat.eq_zero_of_dvd_of_lt hdvd1 (x i).isLt).trans (Fin.val_zero _).symm
  · rintro rfl; exact neg_zero

private noncomputable def ordIdx {k : ℕ} (d : Fin k → ℕ) (x : MultiIdx d) : ℕ :=
  (Fintype.equivFin (MultiIdx d) x).val

private lemma ordIdx_injective {k : ℕ} (d : Fin k → ℕ) :
    Function.Injective (ordIdx d) :=
  fun _ _ h ↦ (Fintype.equivFin (MultiIdx d)).injective (Fin.ext h)

private abbrev HalfIdx {k : ℕ} (d : Fin k → ℕ) :=
  { x : MultiIdx d // ordIdx d x < ordIdx d (-x) }

private abbrev PlusIdx {k : ℕ} (d : Fin k → ℕ) := Unit ⊕ HalfIdx d
private abbrev MinusIdx {k : ℕ} (d : Fin k → ℕ) := HalfIdx d

private lemma halfIdx_ne_zero {k : ℕ} {d : Fin k → ℕ} [∀ i, NeZero (d i)] (x : HalfIdx d) :
    x.1 ≠ 0 := fun h0 ↦ lt_irrefl (ordIdx d 0) (by simpa [h0] using x.2)

private lemma halfIdx_neg_ne_zero {k : ℕ} {d : Fin k → ℕ} [∀ i, NeZero (d i)] (x : HalfIdx d) :
    -x.1 ≠ 0 := fun h ↦ halfIdx_ne_zero x (neg_eq_zero.mp h)

private lemma halfIdx_ne_neg {k : ℕ} {d : Fin k → ℕ} (x y : HalfIdx d) :
    x.1 ≠ -y.1 := fun h ↦
  lt_asymm (by have h1 := x.2; rwa [h, neg_neg] at h1 : ordIdx d (-y.1) < ordIdx d y.1) y.2

private lemma halfIdx_neg_ne {k : ℕ} {d : Fin k → ℕ} (x y : HalfIdx d) :
    -x.1 ≠ y.1 := fun h ↦ halfIdx_ne_neg y x h.symm

private noncomputable def parityBasisEquiv {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)]
    (hd : ∀ i, Odd (d i)) : PlusIdx d ⊕ MinusIdx d ≃ MultiIdx d where
  toFun
    | Sum.inl (Sum.inl ()) => 0
    | Sum.inl (Sum.inr x) => x.1
    | Sum.inr x => -x.1
  invFun z :=
    if hlt : ordIdx d z < ordIdx d (-z) then Sum.inl (Sum.inr ⟨z, hlt⟩)
    else if hgt : ordIdx d (-z) < ordIdx d z then Sum.inr ⟨-z, by simpa using hgt⟩
    else Sum.inl (Sum.inl ())
  left_inv j := by
    rcases j with ⟨_ | x⟩ | x
    · simp [neg_zero]
    · simp [x.2]
    · dsimp only
      split_ifs with h1 h2
      · exfalso; rw [neg_neg] at h1; exact lt_asymm x.2 h1
      · exact congrArg Sum.inr (Subtype.ext (neg_neg x.1))
      · exfalso; rw [neg_neg] at h2; exact h2 x.2
  right_inv z := by
    by_cases hlt : ordIdx d z < ordIdx d (-z)
    · simp [hlt]
    · by_cases hgt : ordIdx d (-z) < ordIdx d z
      · simp [hlt, hgt]
      · simp only [hlt, ↓reduceDIte, hgt]
        exact ((neg_eq_self_iff_eq_zero d hd z).mp
          (ordIdx_injective d (Nat.le_antisymm (not_lt.mp hlt) (not_lt.mp hgt)))).symm

private noncomputable def invSqrt2 : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)

private lemma two_mul_invSqrt2_sq : 2 * (invSqrt2 * invSqrt2) = 1 := by
  dsimp only [invSqrt2]
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  norm_num

private noncomputable def eigenBasisMat {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)] :
    Matrix (MultiIdx d) (PlusIdx d ⊕ MinusIdx d) ℂ :=
  Matrix.of fun i j ↦ match j with
    | Sum.inl (Sum.inl ()) => if i = 0 then 1 else 0
    | Sum.inl (Sum.inr x) =>
        (if i = x.1 then invSqrt2 else 0) + (if i = -x.1 then invSqrt2 else 0)
    | Sum.inr x =>
        (if i = x.1 then invSqrt2 else 0) - (if i = -x.1 then invSqrt2 else 0)

private lemma sum_ite_eq_mul_ite_eq {α : Type*} [Fintype α] [DecidableEq α] (a b : α)
    (r s : ℂ) :
    (∑ i : α, (if i = a then r else 0) * (if i = b then s else 0)) =
      if a = b then r * s else 0 := by
  rw [Finset.sum_eq_single a]
  · by_cases h : a = b <;> simp [h]
  · intro i _ hi; simp [hi]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

private lemma eigenBasisMat_conjTranspose_mul_self {k : ℕ} (d : Fin k → ℕ)
    [∀ i, NeZero (d i)] :
    (eigenBasisMat d)ᴴ * eigenBasisMat d = 1 := by
  ext j₁ j₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hstar_inv : star invSqrt2 = invSqrt2 := by
    dsimp only [invSqrt2]; rw [RCLike.star_def, Complex.conj_ofReal]
  have hstar : ∀ i j, star (eigenBasisMat d i j) = eigenBasisMat d i j := by
    intro i j
    rcases j with ⟨_ | x⟩ | x
    · simp only [eigenBasisMat, Matrix.of_apply]; split_ifs <;> simp
    · simp only [eigenBasisMat, Matrix.of_apply, star_add]
      congr 1 <;> (split_ifs <;> simp [hstar_inv])
    · simp only [eigenBasisMat, Matrix.of_apply, star_sub]
      congr 1 <;> (split_ifs <;> simp [hstar_inv])
  simp_rw [Matrix.conjTranspose_apply, hstar]
  have hsq : invSqrt2 * invSqrt2 + invSqrt2 * invSqrt2 = 1 := by
    linear_combination two_mul_invSqrt2_sq
  rcases j₁ with ⟨_ | x⟩ | x <;> rcases j₂ with ⟨_ | y⟩ | y
  · simp [eigenBasisMat]
  · simp only [eigenBasisMat, Matrix.of_apply, mul_add, Finset.sum_add_distrib,
      sum_ite_eq_mul_ite_eq, (halfIdx_ne_zero y).symm, (halfIdx_neg_ne_zero y).symm, ↓reduceIte,
      add_zero, Sum.inl.injEq, reduceCtorEq]
  · simp only [eigenBasisMat, Matrix.of_apply, mul_sub, Finset.sum_sub_distrib,
      sum_ite_eq_mul_ite_eq, (halfIdx_ne_zero y).symm, (halfIdx_neg_ne_zero y).symm, ↓reduceIte,
      sub_zero, reduceCtorEq]
  · simp only [eigenBasisMat, Matrix.of_apply, add_mul, Finset.sum_add_distrib,
      sum_ite_eq_mul_ite_eq, halfIdx_ne_zero x, halfIdx_neg_ne_zero x, ↓reduceIte, add_zero,
      Sum.inl.injEq, reduceCtorEq]
  · simp only [eigenBasisMat, Matrix.of_apply, add_mul, mul_add, Finset.sum_add_distrib,
      sum_ite_eq_mul_ite_eq, halfIdx_ne_neg, halfIdx_neg_ne, ↓reduceIte, add_zero, zero_add,
      neg_inj, Sum.inl.injEq, Sum.inr.injEq, Subtype.ext_iff]
    by_cases hxy : x.1 = y.1 <;> simp [hxy, hsq]
  · simp only [eigenBasisMat, Matrix.of_apply, add_mul, mul_sub, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, sum_ite_eq_mul_ite_eq, halfIdx_ne_neg, halfIdx_neg_ne, ↓reduceIte,
      zero_add, neg_inj, reduceCtorEq]
    by_cases hxy : x.1 = y.1 <;> simp [hxy]
  · simp only [eigenBasisMat, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib,
      sum_ite_eq_mul_ite_eq, halfIdx_ne_zero x, halfIdx_neg_ne_zero x, ↓reduceIte, sub_zero,
      reduceCtorEq]
  · simp only [eigenBasisMat, Matrix.of_apply, sub_mul, mul_add, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, sum_ite_eq_mul_ite_eq, halfIdx_ne_neg, halfIdx_neg_ne, ↓reduceIte,
      zero_sub, neg_inj, reduceCtorEq]
    by_cases hxy : x.1 = y.1 <;> simp [hxy]
  · simp only [eigenBasisMat, Matrix.of_apply, sub_mul, mul_sub, Finset.sum_sub_distrib,
      sum_ite_eq_mul_ite_eq, halfIdx_ne_neg, halfIdx_neg_ne, ↓reduceIte, sub_zero, zero_sub,
      sub_neg_eq_add, neg_inj, Sum.inr.injEq, Subtype.ext_iff]
    by_cases hxy : x.1 = y.1 <;> simp [hxy, hsq]

private lemma eigenBasisMat_mul_conjTranspose {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)]
    (hd : ∀ i, Odd (d i)) :
    eigenBasisMat d * (eigenBasisMat d)ᴴ = 1 := by
  let e := parityBasisEquiv d hd
  let B' : Matrix (MultiIdx d) (MultiIdx d) ℂ := (eigenBasisMat d).submatrix id e.symm
  have hB'_unit : B' ∈ Matrix.unitaryGroup (MultiIdx d) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    ext x y
    simpa [B', Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      e.symm.injective.eq_iff] using
      congr_fun (congr_fun (eigenBasisMat_conjTranspose_mul_self d) (e.symm x)) (e.symm y)
  have hB'_mul := Matrix.mem_unitaryGroup_iff.mp hB'_unit
  rw [Matrix.star_eq_conjTranspose] at hB'_mul
  ext x y
  have hxy := congr_fun (congr_fun hB'_mul x) y
  simp only [B', Matrix.mul_apply, Matrix.submatrix_apply, Matrix.conjTranspose_apply, id_eq]
    at hxy
  rw [← hxy, Matrix.mul_apply]
  exact (Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl).symm

private noncomputable def parityEig {k : ℕ} (d : Fin k → ℕ) :
    PlusIdx d ⊕ MinusIdx d → ℂ := fun j ↦ if j.isLeft then 1 else -1

private lemma eigenBasis_conj_parityOp {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)] :
    (eigenBasisMat d)ᴴ * (parityOp d).1 * eigenBasisMat d = Matrix.diagonal (parityEig d) := by
  have hmul :
      (parityOp d).1 * eigenBasisMat d = eigenBasisMat d * Matrix.diagonal (parityEig d) := by
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_diagonal, Finset.sum_eq_single (-i)]
    · simp only [parityOp_val, parityMat_apply, neg_neg, ↓reduceIte, one_mul, parityEig]
      rcases j with ⟨_ | x⟩ | x
      · simp [eigenBasisMat]
      · simp only [eigenBasisMat, Matrix.of_apply, Sum.isLeft_inl, ↓reduceIte, mul_one,
          neg_eq_iff_eq_neg, neg_neg, add_comm]
      · simp only [eigenBasisMat, Matrix.of_apply, Sum.isLeft_inr, Bool.false_eq_true, ↓reduceIte,
          mul_neg, mul_one, neg_eq_iff_eq_neg, neg_neg]
        ring
    · intro l _ hl; simp [show i ≠ -l from fun h ↦ hl (by rw [h, neg_neg])]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  rw [Matrix.mul_assoc, hmul, ← Matrix.mul_assoc, eigenBasisMat_conjTranspose_mul_self, one_mul]

private noncomputable def parityBlockPlus {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)]
    (U : Matrix.unitaryGroup (MultiIdx d) ℂ) : Matrix (PlusIdx d) (PlusIdx d) ℂ :=
  ((eigenBasisMat d)ᴴ * U.1 * eigenBasisMat d).toBlocks₁₁

private noncomputable def parityBlockMinus {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)]
    (U : Matrix.unitaryGroup (MultiIdx d) ℂ) : Matrix (MinusIdx d) (MinusIdx d) ℂ :=
  ((eigenBasisMat d)ᴴ * U.1 * eigenBasisMat d).toBlocks₂₂

private lemma eigenBasis_conj_fromBlocks {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)]
    (hd : ∀ i, Odd (d i)) {U : Matrix.unitaryGroup (MultiIdx d) ℂ}
    (hU : U * parityOp d = parityOp d * U) :
    (eigenBasisMat d)ᴴ * U.1 * eigenBasisMat d =
      Matrix.fromBlocks (parityBlockPlus d U) 0 0 (parityBlockMinus d U) := by
  let M : Matrix (PlusIdx d ⊕ MinusIdx d) (PlusIdx d ⊕ MinusIdx d) ℂ :=
    (eigenBasisMat d)ᴴ * U.1 * eigenBasisMat d
  have hcomm_M : M * Matrix.diagonal (parityEig d) = Matrix.diagonal (parityEig d) * M := by
    calc
      M * Matrix.diagonal (parityEig d)
          = (eigenBasisMat d)ᴴ * U.1 * (eigenBasisMat d * (eigenBasisMat d)ᴴ) * (parityOp d).1 *
              eigenBasisMat d := by
        rw [← eigenBasis_conj_parityOp]; simp only [M, Matrix.mul_assoc]
      _ = (eigenBasisMat d)ᴴ * (parityOp d).1 * (eigenBasisMat d * (eigenBasisMat d)ᴴ) * U.1 *
            eigenBasisMat d := by
        rw [eigenBasisMat_mul_conjTranspose d hd, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc U.1, ← Submonoid.coe_mul, hU, Submonoid.coe_mul]
        simp only [Matrix.mul_assoc, Matrix.one_mul]
      _ = Matrix.diagonal (parityEig d) * M := by
        rw [← eigenBasis_conj_parityOp]; simp only [M, Matrix.mul_assoc]
  have h12 : M.toBlocks₁₂ = 0 := by
    ext p m
    have h := congr_fun (congr_fun hcomm_M (Sum.inl p)) (Sum.inr m)
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, parityEig, Sum.isLeft_inl, ↓reduceIte,
      Sum.isLeft_inr, Bool.false_eq_true, mul_neg, mul_one, one_mul] at h
    exact (mul_eq_zero.mp (by linear_combination -h : (2 : ℂ) * M (Sum.inl p) (Sum.inr m) = 0)
      ).resolve_left two_ne_zero
  have h21 : M.toBlocks₂₁ = 0 := by
    ext m p
    have h := congr_fun (congr_fun hcomm_M (Sum.inr m)) (Sum.inl p)
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, parityEig, Sum.isLeft_inr,
      Bool.false_eq_true, ↓reduceIte, Sum.isLeft_inl, mul_one, neg_mul, one_mul] at h
    exact (mul_eq_zero.mp (by linear_combination h : (2 : ℂ) * M (Sum.inr m) (Sum.inl p) = 0)
      ).resolve_left two_ne_zero
  calc
    M = Matrix.fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂ :=
      (Matrix.fromBlocks_toBlocks M).symm
    _ = Matrix.fromBlocks (parityBlockPlus d U) 0 0 (parityBlockMinus d U) := by
      rw [h12, h21]; rfl

private lemma parityBlock_mem_unitaryGroup {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)]
    (hd : ∀ i, Odd (d i)) {U : Matrix.unitaryGroup (MultiIdx d) ℂ}
    (hU : U * parityOp d = parityOp d * U) :
    parityBlockPlus d U ∈ Matrix.unitaryGroup (PlusIdx d) ℂ ∧
      parityBlockMinus d U ∈ Matrix.unitaryGroup (MinusIdx d) ℂ := by
  let M : Matrix (PlusIdx d ⊕ MinusIdx d) (PlusIdx d ⊕ MinusIdx d) ℂ :=
    (eigenBasisMat d)ᴴ * U.1 * eigenBasisMat d
  have hM_star : Mᴴ * M = 1 := by
    have hU_star : U.1ᴴ * U.1 = 1 := by
      rw [← Matrix.star_eq_conjTranspose, Matrix.UnitaryGroup.star_mul_self]
    calc
      Mᴴ * M = (eigenBasisMat d)ᴴ * U.1ᴴ * (eigenBasisMat d * (eigenBasisMat d)ᴴ) * U.1 *
          eigenBasisMat d := by
        simp only [M, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.mul_assoc]
      _ = (eigenBasisMat d)ᴴ * (U.1ᴴ * U.1) * eigenBasisMat d := by
        rw [eigenBasisMat_mul_conjTranspose d hd, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hU_star, Matrix.mul_one, eigenBasisMat_conjTranspose_mul_self]
  have hM_blk := eigenBasis_conj_fromBlocks d hd hU
  rw [show M = Matrix.fromBlocks (parityBlockPlus d U) 0 0 (parityBlockMinus d U) from hM_blk,
    Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply] at hM_star
  simp only [Matrix.conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    at hM_star
  have h1 : (1 : Matrix (PlusIdx d ⊕ MinusIdx d) (PlusIdx d ⊕ MinusIdx d) ℂ) =
      Matrix.fromBlocks 1 0 0 1 := by ext (i | i) (j | j) <;> simp [Matrix.one_apply]
  rw [h1, Matrix.fromBlocks_inj] at hM_star
  exact ⟨Matrix.mem_unitaryGroup_iff'.mpr hM_star.1,
    Matrix.mem_unitaryGroup_iff'.mpr hM_star.2.2.2⟩

/-- Weil parity-determinant ratio $\Phi(U) = \det(U_+) \det(U_-)^{-1} \in \mathrm{U}(1)$ on the
unitary centralizer of the parity operator `parityOp d`. -/
noncomputable def parityDetRatio {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)]
    (hd : ∀ i, Odd (d i)) (U : Matrix.unitaryGroup (MultiIdx d) ℂ)
    (hU : U * parityOp d = parityOp d * U) : unitary ℂ :=
  ⟨(parityBlockPlus d U).det,
      Matrix.det_of_mem_unitary (parityBlock_mem_unitaryGroup d hd hU).1⟩ *
    (⟨(parityBlockMinus d U).det,
      Matrix.det_of_mem_unitary (parityBlock_mem_unitaryGroup d hd hU).2⟩)⁻¹

/-- Multiplicativity of `parityDetRatio` on the parity centralizer. -/
theorem parityDetRatio_mul {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)] (hd : ∀ i, Odd (d i))
    {U₁ U₂ : Matrix.unitaryGroup (MultiIdx d) ℂ}
    (hU₁ : U₁ * parityOp d = parityOp d * U₁) (hU₂ : U₂ * parityOp d = parityOp d * U₂) :
    parityDetRatio d hd (U₁ * U₂)
        (by rw [mul_assoc, hU₂, ← mul_assoc, hU₁, mul_assoc]) =
      parityDetRatio d hd U₁ hU₁ * parityDetRatio d hd U₂ hU₂ := by
  have hU₁₂ : U₁ * U₂ * parityOp d = parityOp d * (U₁ * U₂) := by
    rw [mul_assoc, hU₂, ← mul_assoc, hU₁, mul_assoc]
  have hM12 : (eigenBasisMat d)ᴴ * (U₁ * U₂).1 * eigenBasisMat d =
      ((eigenBasisMat d)ᴴ * U₁.1 * eigenBasisMat d) *
        ((eigenBasisMat d)ᴴ * U₂.1 * eigenBasisMat d) := by
    calc
      (eigenBasisMat d)ᴴ * (U₁ * U₂).1 * eigenBasisMat d
          = (eigenBasisMat d)ᴴ * U₁.1 * (eigenBasisMat d * (eigenBasisMat d)ᴴ) * U₂.1 *
              eigenBasisMat d := by
        rw [eigenBasisMat_mul_conjTranspose d hd, Matrix.mul_one]
        simp only [Submonoid.coe_mul, Matrix.mul_assoc]
      _ = ((eigenBasisMat d)ᴴ * U₁.1 * eigenBasisMat d) *
            ((eigenBasisMat d)ᴴ * U₂.1 * eigenBasisMat d) := by simp only [Matrix.mul_assoc]
  rw [eigenBasis_conj_fromBlocks d hd hU₁₂, eigenBasis_conj_fromBlocks d hd hU₁,
    eigenBasis_conj_fromBlocks d hd hU₂, Matrix.fromBlocks_multiply] at hM12
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.fromBlocks_inj] at hM12
  apply Subtype.ext
  simp only [parityDetRatio, Submonoid.coe_mul, Unitary.coe_inv, hM12.1, hM12.2.2.2,
    Matrix.det_mul]
  ring

/-- `parityDetRatio` is trivial on the identity matrix. -/
@[simp]
theorem parityDetRatio_one {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)] (hd : ∀ i, Odd (d i)) :
    parityDetRatio d hd 1 (by simp) = 1 := by
  have h1 : (eigenBasisMat d)ᴴ * (1 : Matrix.unitaryGroup (MultiIdx d) ℂ).1 * eigenBasisMat d =
      Matrix.fromBlocks 1 0 0 1 := by
    rw [Submonoid.coe_one, Matrix.mul_one, eigenBasisMat_conjTranspose_mul_self]
    ext (i | i) (j | j) <;> simp [Matrix.one_apply]
  rw [eigenBasis_conj_fromBlocks d hd (by simp), Matrix.fromBlocks_inj] at h1
  apply Subtype.ext
  simp [parityDetRatio, h1.1, h1.2.2.2]

/-- Scalar homogeneity $\Phi(z U) = z \, \Phi(U)$ on the parity centralizer (since
$\dim \mathcal{H}_+ = \dim \mathcal{H}_- + 1$). -/
theorem parityDetRatio_scalarUnit_mul {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)]
    (hd : ∀ i, Odd (d i)) (z : unitary ℂ) {U : Matrix.unitaryGroup (MultiIdx d) ℂ}
    (hU : U * parityOp d = parityOp d * U) :
    parityDetRatio d hd (scalarUnit (MultiIdx d) z * U)
        (by rw [mul_assoc, hU, ← mul_assoc, scalarUnit_comm, mul_assoc]) =
      z * parityDetRatio d hd U hU := by
  have hz_comm :
      scalarUnit (MultiIdx d) z * parityOp d = parityOp d * scalarUnit (MultiIdx d) z :=
    scalarUnit_comm (MultiIdx d) z (parityOp d)
  rw [parityDetRatio_mul d hd hz_comm hU]
  congr 1
  have hz_blk : (eigenBasisMat d)ᴴ * (scalarUnit (MultiIdx d) z).1 * eigenBasisMat d =
      Matrix.fromBlocks (z.1 • (1 : Matrix (PlusIdx d) (PlusIdx d) ℂ)) 0 0
        (z.1 • (1 : Matrix (MinusIdx d) (MinusIdx d) ℂ)) := by
    rw [scalarUnit_val, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      eigenBasisMat_conjTranspose_mul_self]
    ext (i | i) (j | j) <;> simp [Matrix.one_apply]
  rw [eigenBasis_conj_fromBlocks d hd hz_comm, Matrix.fromBlocks_inj] at hz_blk
  have hcard : Fintype.card (PlusIdx d) = Fintype.card (MinusIdx d) + 1 := by
    rw [Fintype.card_sum, Fintype.card_unit, add_comm]
  apply Subtype.ext
  rw [parityDetRatio, Submonoid.coe_mul, Unitary.coe_inv]
  dsimp only
  simp only [hz_blk.1, hz_blk.2.2.2, Matrix.det_smul, Matrix.det_one, mul_one]
  rw [hcard, pow_succ]
  have hmul : (z.1 ^ Fintype.card (MinusIdx d)) * (z.1 ^ Fintype.card (MinusIdx d))⁻¹ = 1 :=
    mul_inv_cancel₀ (pow_ne_zero _ (right_ne_zero_of_mul_eq_one (Unitary.coe_star_mul_self z)))
  calc
    z.1 ^ Fintype.card (MinusIdx d) * z.1 * (z.1 ^ Fintype.card (MinusIdx d))⁻¹
        = z.1 * (z.1 ^ Fintype.card (MinusIdx d) * (z.1 ^ Fintype.card (MinusIdx d))⁻¹) := by
      ring
    _ = z.1 := by rw [hmul, mul_one]

/-! ### Canonical odd-order splittings of `cliffordExtension` and `projCliffordExtension` -/

private noncomputable def weilRep {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)]
    (hd : ∀ i, Odd (d i)) (h : Sp d) : cliffordGroup d :=
  let U := (exists_clifford_intertwiner_symWeyl d hd h).choose
  let hU_par := comm_parityOp_of_intertwines_symWeyl d hd
    (exists_clifford_intertwiner_symWeyl d hd h).choose_spec.2
  let z : unitary ℂ := (parityDetRatio d hd U.1 hU_par)⁻¹
  ⟨scalarUnit (MultiIdx d) z * U.1,
    (cliffordGroup d).mul_mem
      (heisenbergGroup_le_cliffordGroup d (scalarUnit_mem_heisenbergGroup d z)) U.2⟩

private lemma weilRep_intertwines {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)]
    (hd : ∀ i, Odd (d i)) (h : Sp d) :
    ∀ H : SMat d, SQuot.mk d H = h.val → ∀ a b : Fin k → ℤ,
      (weilRep d hd h).1 * symWeyl d a b * ((weilRep d hd h).1)⁻¹ =
        symWeyl d (H.actFst a b) (H.actSnd a b) := by
  intro H hH a b
  let U := (exists_clifford_intertwiner_symWeyl d hd h).choose
  let hU_inter := (exists_clifford_intertwiner_symWeyl d hd h).choose_spec.2
  let hU_par := comm_parityOp_of_intertwines_symWeyl d hd hU_inter
  let z : unitary ℂ := (parityDetRatio d hd U.1 hU_par)⁻¹
  change (scalarUnit (MultiIdx d) z * U.1) * symWeyl d a b *
      (scalarUnit (MultiIdx d) z * U.1)⁻¹ =
    symWeyl d (H.actFst a b) (H.actSnd a b)
  rw [mul_inv_rev, scalarUnit_inv]
  calc
    scalarUnit (MultiIdx d) z * U.1 * symWeyl d a b * (U.1⁻¹ * scalarUnit (MultiIdx d) z⁻¹)
        = scalarUnit (MultiIdx d) z * (U.1 * symWeyl d a b * U.1⁻¹) *
            scalarUnit (MultiIdx d) z⁻¹ := by simp only [mul_assoc]
    _ = scalarUnit (MultiIdx d) z * symWeyl d (H.actFst a b) (H.actSnd a b) *
          scalarUnit (MultiIdx d) z⁻¹ := by rw [hU_inter H hH a b]
    _ = symWeyl d (H.actFst a b) (H.actSnd a b) := by
      rw [mul_assoc, ← scalarUnit_comm _ z⁻¹, ← mul_assoc, scalarUnit_mul, mul_inv_cancel,
        scalarUnit_one, one_mul]

private lemma weilRep_comm_parity {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)]
    (hd : ∀ i, Odd (d i)) (h : Sp d) :
    (weilRep d hd h).1 * parityOp d = parityOp d * (weilRep d hd h).1 :=
  comm_parityOp_of_intertwines_symWeyl d hd (weilRep_intertwines d hd h)

private lemma weilRep_detRatio {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)]
    (hd : ∀ i, Odd (d i)) (h : Sp d) :
    parityDetRatio d hd (weilRep d hd h).1 (weilRep_comm_parity d hd h) = 1 := by
  let U := (exists_clifford_intertwiner_symWeyl d hd h).choose
  let hU_par := comm_parityOp_of_intertwines_symWeyl d hd
    (exists_clifford_intertwiner_symWeyl d hd h).choose_spec.2
  have hval : (weilRep d hd h).1 =
      scalarUnit (MultiIdx d) (parityDetRatio d hd U.1 hU_par)⁻¹ * U.1 := rfl
  have hcongr : ∀ {A B : Matrix.unitaryGroup (MultiIdx d) ℂ}
      (hA : A * parityOp d = parityOp d * A) (hB : B * parityOp d = parityOp d * B),
      A = B → parityDetRatio d hd A hA = parityDetRatio d hd B hB := by rintro A B hA hB rfl; rfl
  rw [hcongr (weilRep_comm_parity d hd h)
    (by rw [mul_assoc, hU_par, ← mul_assoc, scalarUnit_comm, mul_assoc]) hval,
    parityDetRatio_scalarUnit_mul d hd _ hU_par, inv_mul_cancel]

private lemma weilRep_adSp {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)]
    (hd : ∀ i, Odd (d i)) (h : Sp d) : adCliffordToSp d (weilRep d hd h) = h := by
  let U := (exists_clifford_intertwiner_symWeyl d hd h).choose
  let hU_par := comm_parityOp_of_intertwines_symWeyl d hd
    (exists_clifford_intertwiner_symWeyl d hd h).choose_spec.2
  let z : unitary ℂ := (parityDetRatio d hd U.1 hU_par)⁻¹
  let S : cliffordGroup d := ⟨scalarUnit (MultiIdx d) z,
    heisenbergGroup_le_cliffordGroup d (scalarUnit_mem_heisenbergGroup d z)⟩
  have hS_ker : S ∈ (adCliffordToSp d).ker := by
    rw [adCliffordToSp_ker_eq, mem_ker_cliffordToSp_iff]
    exact scalarUnit_mem_heisenbergGroup d z
  have hU_sp : adCliffordToSp d U = h :=
    (projCliffordToSp_eq_iff d (adCliffordToProj d U) h).mpr
      (exists_clifford_intertwiner_symWeyl d hd h).choose_spec.1
  rw [show weilRep d hd h = S * U from rfl, map_mul, MonoidHom.mem_ker.mp hS_ker, one_mul, hU_sp]

private lemma eq_of_intertwines_and_detRatio_one {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)]
    (hd : ∀ i, Odd (d i)) {H : SMat d}
    {W₁ W₂ : Matrix.unitaryGroup (MultiIdx d) ℂ}
    (hW₁ : ∀ a b : Fin k → ℤ,
      W₁ * symWeyl d a b * W₁⁻¹ = symWeyl d (H.actFst a b) (H.actSnd a b))
    (hW₂ : ∀ a b : Fin k → ℤ,
      W₂ * symWeyl d a b * W₂⁻¹ = symWeyl d (H.actFst a b) (H.actSnd a b))
    (hp₁ : W₁ * parityOp d = parityOp d * W₁) (hp₂ : W₂ * parityOp d = parityOp d * W₂)
    (hd₁ : parityDetRatio d hd W₁ hp₁ = 1) (hd₂ : parityDetRatio d hd W₂ hp₂ = 1) :
    W₁ = W₂ := by
  have hcomm_weyl : ∀ a b : Fin k → ℤ,
      (W₂⁻¹ * W₁).1 * (weylOp d a b).1 = (weylOp d a b).1 * (W₂⁻¹ * W₁).1 := by
    intro a b
    have hcomm_sym : (W₂⁻¹ * W₁) * symWeyl d a b = symWeyl d a b * (W₂⁻¹ * W₁) := by
      calc
        (W₂⁻¹ * W₁) * symWeyl d a b
            = W₂⁻¹ * (W₁ * symWeyl d a b * W₁⁻¹) * W₁ := by simp only [mul_assoc, inv_mul_cancel,
              mul_one]
        _ = W₂⁻¹ * (W₂ * symWeyl d a b * W₂⁻¹) * W₁ := by rw [(hW₁ a b).trans (hW₂ a b).symm]
        _ = symWeyl d a b * (W₂⁻¹ * W₁) := by simp only [mul_assoc, inv_mul_cancel_left]
    have hs := congrArg Subtype.val hcomm_sym
    simp only [symWeyl_def, Submonoid.coe_mul, scalarUnit_val, smul_mul_assoc, one_mul,
      mul_smul_comm] at hs
    exact smul_right_injective (Matrix (MultiIdx d) (MultiIdx d) ℂ)
      (right_ne_zero_of_mul_eq_one (Unitary.coe_star_mul_self _)) hs
  obtain ⟨c, hc⟩ := eq_smul_one_of_comm_weylOp d (W₂⁻¹ * W₁).1 hcomm_weyl
  have hc_mem : c ∈ unitary ℂ := by
    rw [Unitary.mem_iff_star_mul_self]
    have hu := Unitary.coe_star_mul_self (W₂⁻¹ * W₁)
    rw [hc, star_smul, star_one, smul_mul_assoc, one_mul, smul_smul] at hu
    simpa using congr_fun (congr_fun hu 0) 0
  let z : unitary ℂ := ⟨c, hc_mem⟩
  have hW_eq : W₁ = scalarUnit (MultiIdx d) z * W₂ := by
    have hV : W₂⁻¹ * W₁ = scalarUnit (MultiIdx d) z :=
      Subtype.ext (hc.trans (scalarUnit_val (MultiIdx d) z).symm)
    rw [← mul_inv_cancel_left W₂ W₁, hV, scalarUnit_comm]
  have hdet := parityDetRatio_scalarUnit_mul d hd z hp₂
  have hpz : (scalarUnit (MultiIdx d) z * W₂) * parityOp d =
      parityOp d * (scalarUnit (MultiIdx d) z * W₂) := by
    rw [mul_assoc, hp₂, ← mul_assoc, scalarUnit_comm, mul_assoc]
  have hd_eq : parityDetRatio d hd (scalarUnit (MultiIdx d) z * W₂) hpz =
      parityDetRatio d hd W₁ hp₁ := by congr 1; exact hW_eq.symm
  rw [hd₁] at hd_eq
  rw [hd_eq, hd₂, mul_one] at hdet
  rw [hW_eq, ← hdet, scalarUnit_one, one_mul]

private noncomputable def weilHom {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)]
    (hd : ∀ i, Odd (d i)) : Sp d →* cliffordGroup d where
  toFun := weilRep d hd
  map_one' := by
    apply Subtype.ext
    refine eq_of_intertwines_and_detRatio_one d hd (H := 1)
      (weilRep_intertwines d hd 1 1 (by rw [Sp.one_val, SQuot.mk_one])) (fun _ _ ↦ by simp)
      (weilRep_comm_parity d hd 1) (by simp) (weilRep_detRatio d hd 1) (parityDetRatio_one d hd)
  map_mul' h₁ h₂ := by
    rcases Sp.exists_rep h₁ with ⟨H₁, _, hH₁_eq⟩
    rcases Sp.exists_rep h₂ with ⟨H₂, _, hH₂_eq⟩
    have hH₁_rep : SQuot.mk d H₁ = h₁.val := by rw [hH₁_eq, Sp.mkOfSMat_val]
    have hH₂_rep : SQuot.mk d H₂ = h₂.val := by rw [hH₂_eq, Sp.mkOfSMat_val]
    have hH₁₂_rep : SQuot.mk d (H₁ * H₂) = (h₁ * h₂).val := by
      rw [Sp.mul_val, ← hH₁_rep, ← hH₂_rep, SQuot.mk_mul]
    have hp₁₂ : (weilRep d hd h₁ * weilRep d hd h₂).1 * parityOp d =
        parityOp d * (weilRep d hd h₁ * weilRep d hd h₂).1 := by
      rw [Submonoid.coe_mul, mul_assoc, weilRep_comm_parity d hd h₂, ← mul_assoc,
        weilRep_comm_parity d hd h₁, mul_assoc]
    have hdet₁₂ : parityDetRatio d hd (weilRep d hd h₁ * weilRep d hd h₂).1 hp₁₂ = 1 := by
      change parityDetRatio d hd ((weilRep d hd h₁).1 * (weilRep d hd h₂).1) _ = 1
      rw [parityDetRatio_mul d hd (weilRep_comm_parity d hd h₁) (weilRep_comm_parity d hd h₂),
        weilRep_detRatio d hd h₁, weilRep_detRatio d hd h₂, mul_one]
    apply Subtype.ext
    refine eq_of_intertwines_and_detRatio_one d hd (H := H₁ * H₂)
      (weilRep_intertwines d hd (h₁ * h₂) (H₁ * H₂) hH₁₂_rep) (fun a b ↦ ?_)
      (weilRep_comm_parity d hd (h₁ * h₂)) hp₁₂ (weilRep_detRatio d hd (h₁ * h₂)) hdet₁₂
    change ((weilRep d hd h₁).1 * (weilRep d hd h₂).1) * symWeyl d a b *
        ((weilRep d hd h₁).1 * (weilRep d hd h₂).1)⁻¹ =
      symWeyl d ((H₁ * H₂).actFst a b) ((H₁ * H₂).actSnd a b)
    rw [mul_inv_rev]
    calc
      ((weilRep d hd h₁).1 * (weilRep d hd h₂).1) * symWeyl d a b *
          ((weilRep d hd h₂).1⁻¹ * (weilRep d hd h₁).1⁻¹)
          = (weilRep d hd h₁).1 *
              ((weilRep d hd h₂).1 * symWeyl d a b * (weilRep d hd h₂).1⁻¹) *
              (weilRep d hd h₁).1⁻¹ := by simp only [mul_assoc]
      _ = (weilRep d hd h₁).1 * symWeyl d (H₂.actFst a b) (H₂.actSnd a b) *
            (weilRep d hd h₁).1⁻¹ := by rw [weilRep_intertwines d hd h₂ H₂ hH₂_rep a b]
      _ = symWeyl d ((H₁ * H₂).actFst a b) ((H₁ * H₂).actSnd a b) := by
            rw [weilRep_intertwines d hd h₁ H₁ hH₁_rep, SMat.actFst_mul, SMat.actSnd_mul]

/-- Canonical Dutta–Prasad / Weil right splitting of
$1 \to \mathcal{H}_d \to \mathcal{C}_d \to \mathrm{Sp}_d \to 1$ when all subsystem dimensions
$d_i$ are odd. -/
noncomputable def oddOrderCliffordSplitting {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)]
    (hd : ∀ i, Odd (d i)) : (cliffordExtension d).Splitting where
  __ := (weilHom d hd).comp (spKernelTwistEquiv d).symm.toMonoidHom
  rightInverse_rightHom h := by
    dsimp
    rw [cliffordExtension_rightHom, ← spKernelTwistEquiv_adCliffordToSp]
    change spKernelTwistEquiv d
      (adCliffordToSp d (weilRep d hd ((spKernelTwistEquiv d).symm h))) = h
    rw [weilRep_adSp, MulEquiv.apply_symm_apply]

/-- Canonical right splitting of
$1 \to \overline{\mathcal{H}}_d \to \overline{\mathcal{C}}_d \to \mathrm{Sp}_d \to 1$
when all subsystem dimensions $d_i$ are odd. -/
noncomputable def oddOrderProjCliffordSplitting {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)]
    (hd : ∀ i, Odd (d i)) : (projCliffordExtension d).Splitting where
  __ := (adCliffordToProj d).comp (weilHom d hd)
  rightInverse_rightHom h := by
    dsimp
    rw [projCliffordExtension_rightHom]
    exact weilRep_adSp d hd h

/-- Existence of a splitting of `cliffordExtension d` whenever the total Hilbert-space dimension
$\prod_i d_i$ is odd. -/
theorem oddOrderClifford_nonempty_splitting {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)]
    (hN : Odd (∏ i, d i)) : Nonempty (cliffordExtension d).Splitting :=
  ⟨oddOrderCliffordSplitting d (odd_forall_of_odd_prod hN)⟩

/-- Existence of a splitting of `projCliffordExtension d` whenever the total Hilbert-space
dimension $\prod_i d_i$ is odd. -/
theorem oddOrderProjClifford_nonempty_splitting {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)]
    (hN : Odd (∏ i, d i)) : Nonempty (projCliffordExtension d).Splitting :=
  ⟨oddOrderProjCliffordSplitting d (odd_forall_of_odd_prod hN)⟩

end Papers.arxiv_2606_08215

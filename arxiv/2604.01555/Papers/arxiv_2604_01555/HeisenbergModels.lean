module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie Wang, David Jansen, Irénée Frerot,
   Marc-Olivier Renou, Victor Magron, Antonio Acín, "Scalable Ground-State Certification of
   Quantum Spin Systems via Structured Noncommutative Polynomial Optimization", arXiv:2604.01555
   (v2), https://arxiv.org/abs/2604.01555v2, DOI: https://doi.org/10.21468/SciPostPhys.21.3.074.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2604_01555.PauliAlgebra
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases

/-!
# Heisenberg Models and Sparse Monomial Bases

Formalizes the four Heisenberg Hamiltonians (eqs. (4.1)–(4.4)) and the 1D/2D sparse monomial bases
(Section 4.1, including the TikZ 3-body shape bijection of Figure `threebody`) from
Wang–Jansen–Frerot–Renou–Magron–Acín (`arXiv:2604.01555v2`) under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2604_01555


open Complex Matrix
open scoped ComplexOrder MatrixOrder

/-! ### 1. Four Heisenberg Models (eqs. (4.1)–(4.4)) -/

section Models

private lemma isSelfAdjoint_real (r : ℝ) : IsSelfAdjoint (r : ℂ) := by simp [IsSelfAdjoint]

private lemma isSelfAdjoint_pair_sum {N : ℕ} (i j : Fin N) :
    IsSelfAdjoint (∑ a : PauliAxis, sigma i a * sigma j a) :=
  isSelfAdjoint_sum Finset.univ fun a _ ↦ by
    by_cases hij : i = j
    · subst hij; simp [IsSelfAdjoint]
    · rw [IsSelfAdjoint, star_mul, star_sigma, star_sigma, sigma_mul_comm_of_ne (Ne.symm hij)]

@[simp] theorem pauliDeg_sigma {N : ℕ} (i : Fin N) (a : PauliAxis) :
    pauliDeg (sigma i a) = 1 := by
  rw [← pauliMonomial_single, pauliDeg_pauliMonomial, ← singlePauliString_def,
    pauliStringDeg_singlePauliString]

private lemma pauliDeg_sum_univ_le {N : ℕ} {κ : Type*} [Fintype κ] {d : ℕ}
    (f : κ → PauliAlgebra N) (hf : ∀ k, pauliDeg (f k) ≤ d) : pauliDeg (∑ k : κ, f k) ≤ d :=
  (pauliDeg_sum_le Finset.univ f).trans (Finset.sup_le fun k _ ↦ hf k)

private lemma pauliDeg_pair_sum_le {N : ℕ} (i j : Fin N) :
    pauliDeg (∑ a : PauliAxis, sigma i a * sigma j a) ≤ 2 :=
  pauliDeg_sum_univ_le _ fun a ↦ (pauliDeg_mul_le (sigma i a) (sigma j a)).trans (by simp)

/-- The 1D Heisenberg chain Hamiltonian with periodic boundary conditions (eq. (4.1)). -/
noncomputable def heisenberg1D (L : ℕ) [NeZero L] : PauliAlgebra L :=
  (1 / 4 : ℂ) • ∑ i : Fin L, ∑ a : PauliAxis, sigma i a * sigma (i + 1) a
theorem heisenberg1D_def (L : ℕ) [NeZero L] : heisenberg1D L =
    (1 / 4 : ℂ) • ∑ i : Fin L, ∑ a : PauliAxis, sigma i a * sigma (i + 1) a := (rfl)
theorem isSelfAdjoint_heisenberg1D (L : ℕ) [NeZero L] : IsSelfAdjoint (heisenberg1D L) :=
  IsSelfAdjoint.smul (by simp [IsSelfAdjoint])
    (isSelfAdjoint_sum Finset.univ fun i _ ↦ isSelfAdjoint_pair_sum i (i + 1))
theorem pauliDeg_heisenberg1D_le (L : ℕ) [NeZero L] : pauliDeg (heisenberg1D L) ≤ 2 :=
  (pauliDeg_smul_le _ _).trans (pauliDeg_sum_univ_le _ fun i ↦ pauliDeg_pair_sum_le i (i + 1))

/-- The 1D $J_1$-$J_2$ Heisenberg chain Hamiltonian (`J₁ = 1`, eq. (4.2)). -/
noncomputable def heisenbergJ1J2_1D (L : ℕ) [NeZero L] (J₂ : ℝ) : PauliAlgebra L :=
  (1 / 4 : ℂ) • ∑ i : Fin L, ∑ a : PauliAxis,
    (sigma i a * sigma (i + 1) a + (J₂ : ℂ) • (sigma i a * sigma (i + 2) a))
theorem heisenbergJ1J2_1D_def (L : ℕ) [NeZero L] (J₂ : ℝ) : heisenbergJ1J2_1D L J₂ =
    (1 / 4 : ℂ) • ∑ i : Fin L, ∑ a : PauliAxis,
      (sigma i a * sigma (i + 1) a + (J₂ : ℂ) • (sigma i a * sigma (i + 2) a)) := (rfl)
theorem isSelfAdjoint_heisenbergJ1J2_1D (L : ℕ) [NeZero L] (J₂ : ℝ) :
    IsSelfAdjoint (heisenbergJ1J2_1D L J₂) := by
  rw [heisenbergJ1J2_1D_def]
  refine IsSelfAdjoint.smul (by simp [IsSelfAdjoint]) (isSelfAdjoint_sum Finset.univ fun i _ ↦ ?_)
  rw [Finset.sum_add_distrib, ← Finset.smul_sum]
  exact (isSelfAdjoint_pair_sum i (i + 1)).add
    (IsSelfAdjoint.smul (isSelfAdjoint_real J₂) (isSelfAdjoint_pair_sum i (i + 2)))
theorem pauliDeg_heisenbergJ1J2_1D_le (L : ℕ) [NeZero L] (J₂ : ℝ) :
    pauliDeg (heisenbergJ1J2_1D L J₂) ≤ 2 := by
  rw [heisenbergJ1J2_1D_def]
  refine (pauliDeg_smul_le _ _).trans (pauliDeg_sum_univ_le _ fun i ↦ ?_)
  rw [Finset.sum_add_distrib, ← Finset.smul_sum]
  exact (pauliDeg_add_le _ _).trans (max_le (pauliDeg_pair_sum_le i (i + 1))
    ((pauliDeg_smul_le _ _).trans (pauliDeg_pair_sum_le i (i + 2))))

/-- Canonical flattening equivalence `Fin L × Fin L ≃ Fin (L * L)` for 2D lattices. -/
def site2DEquiv (L : ℕ) : Fin L × Fin L ≃ Fin (L * L) := finProdFinEquiv
theorem site2DEquiv_apply (L : ℕ) (p : Fin L × Fin L) :
    site2DEquiv L p = finProdFinEquiv p := (rfl)
/-- Pauli generator `σ_{(i,j)}ᵃ` on the 2D `L × L` square lattice. -/
noncomputable def sigma2D {L : ℕ} (i j : Fin L) (a : PauliAxis) : PauliAlgebra (L * L) :=
  sigma (site2DEquiv L (i, j)) a
theorem sigma2D_def {L : ℕ} (i j : Fin L) (a : PauliAxis) :
    sigma2D i j a = sigma (site2DEquiv L (i, j)) a := (rfl)
@[simp] theorem star_sigma2D {L : ℕ} (i j : Fin L) (a : PauliAxis) :
    star (sigma2D i j a) = sigma2D i j a := by rw [sigma2D_def, star_sigma]
@[simp] theorem sigma2D_sq {L : ℕ} (i j : Fin L) (a : PauliAxis) :
    sigma2D i j a * sigma2D i j a = 1 := by rw [sigma2D_def, sigma_sq]

/-- The 2D square-lattice Heisenberg Hamiltonian with periodic boundary conditions (eq. (4.3)). -/
noncomputable def heisenberg2D (L : ℕ) [NeZero L] : PauliAlgebra (L * L) :=
  (1 / 4 : ℂ) • ∑ i : Fin L, ∑ j : Fin L, ∑ a : PauliAxis,
    sigma2D i j a * (sigma2D (i + 1) j a + sigma2D i (j + 1) a)
theorem heisenberg2D_def (L : ℕ) [NeZero L] : heisenberg2D L =
    (1 / 4 : ℂ) • ∑ i : Fin L, ∑ j : Fin L, ∑ a : PauliAxis,
      sigma2D i j a * (sigma2D (i + 1) j a + sigma2D i (j + 1) a) := (rfl)
theorem isSelfAdjoint_heisenberg2D (L : ℕ) [NeZero L] : IsSelfAdjoint (heisenberg2D L) := by
  rw [heisenberg2D_def]
  refine IsSelfAdjoint.smul (by simp [IsSelfAdjoint])
    (isSelfAdjoint_sum Finset.univ fun i _ ↦ isSelfAdjoint_sum Finset.univ fun j _ ↦ ?_)
  simp only [mul_add, sigma2D_def, Finset.sum_add_distrib]
  exact (isSelfAdjoint_pair_sum _ _).add (isSelfAdjoint_pair_sum _ _)
theorem pauliDeg_heisenberg2D_le (L : ℕ) [NeZero L] : pauliDeg (heisenberg2D L) ≤ 2 := by
  rw [heisenberg2D_def]
  refine (pauliDeg_smul_le _ _).trans
    (pauliDeg_sum_univ_le _ fun i ↦ pauliDeg_sum_univ_le _ fun j ↦ ?_)
  simp only [mul_add, sigma2D_def, Finset.sum_add_distrib]
  exact (pauliDeg_add_le _ _).trans (max_le (pauliDeg_pair_sum_le _ _) (pauliDeg_pair_sum_le _ _))

/-- The 2D square-lattice $J_1$-$J_2$ Heisenberg Hamiltonian (`J₁ = 1`, eq. (4.4)). -/
noncomputable def heisenbergJ1J2_2D (L : ℕ) [NeZero L] (J₂ : ℝ) : PauliAlgebra (L * L) :=
  (1 / 4 : ℂ) • ∑ i : Fin L, ∑ j : Fin L, ∑ a : PauliAxis, sigma2D i j a *
    (sigma2D (i + 1) j a + sigma2D i (j + 1) a +
      (J₂ : ℂ) • (sigma2D (i + 1) (j + 1) a + sigma2D (i + 1) (j - 1) a))
theorem heisenbergJ1J2_2D_def (L : ℕ) [NeZero L] (J₂ : ℝ) : heisenbergJ1J2_2D L J₂ =
    (1 / 4 : ℂ) • ∑ i : Fin L, ∑ j : Fin L, ∑ a : PauliAxis, sigma2D i j a *
      (sigma2D (i + 1) j a + sigma2D i (j + 1) a +
        (J₂ : ℂ) • (sigma2D (i + 1) (j + 1) a + sigma2D (i + 1) (j - 1) a)) := (rfl)
theorem isSelfAdjoint_heisenbergJ1J2_2D (L : ℕ) [NeZero L] (J₂ : ℝ) :
    IsSelfAdjoint (heisenbergJ1J2_2D L J₂) := by
  rw [heisenbergJ1J2_2D_def]
  refine IsSelfAdjoint.smul (by simp [IsSelfAdjoint])
    (isSelfAdjoint_sum Finset.univ fun i _ ↦ isSelfAdjoint_sum Finset.univ fun j _ ↦ ?_)
  simp only [mul_add, mul_smul_comm, sigma2D_def, Finset.sum_add_distrib, ← Finset.smul_sum]
  exact ((isSelfAdjoint_pair_sum _ _).add (isSelfAdjoint_pair_sum _ _)).add
    (IsSelfAdjoint.smul (isSelfAdjoint_real J₂)
      ((isSelfAdjoint_pair_sum _ _).add (isSelfAdjoint_pair_sum _ _)))
theorem pauliDeg_heisenbergJ1J2_2D_le (L : ℕ) [NeZero L] (J₂ : ℝ) :
    pauliDeg (heisenbergJ1J2_2D L J₂) ≤ 2 := by
  rw [heisenbergJ1J2_2D_def]
  refine (pauliDeg_smul_le _ _).trans
    (pauliDeg_sum_univ_le _ fun i ↦ pauliDeg_sum_univ_le _ fun j ↦ ?_)
  simp only [mul_add, mul_smul_comm, sigma2D_def, Finset.sum_add_distrib, ← Finset.smul_sum]
  exact (pauliDeg_add_le _ _).trans (max_le
    ((pauliDeg_add_le _ _).trans (max_le (pauliDeg_pair_sum_le _ _) (pauliDeg_pair_sum_le _ _)))
    ((pauliDeg_smul_le _ _).trans ((pauliDeg_add_le _ _).trans
      (max_le (pauliDeg_pair_sum_le _ _) (pauliDeg_pair_sum_le _ _)))))

theorem map_heisenberg1D_of_sum {L : ℕ} [NeZero L] {F : Type*}
    [FunLike F (PauliAlgebra L) (PauliAlgebra L)]
    [LinearMapClass F ℂ (PauliAlgebra L) (PauliAlgebra L)]
    (φ : F) (h : ∀ i j : Fin L,
      φ (∑ a : PauliAxis, sigma i a * sigma j a) = ∑ a : PauliAxis, sigma i a * sigma j a) :
    φ (heisenberg1D L) = heisenberg1D L := by
  rw [heisenberg1D_def, map_smul, map_sum]
  exact congrArg ((1 / 4 : ℂ) • ·) (Finset.sum_congr rfl fun i _ ↦ h i (i + 1))

theorem map_heisenbergJ1J2_1D_of_sum {L : ℕ} [NeZero L] (J₂ : ℝ) {F : Type*}
    [FunLike F (PauliAlgebra L) (PauliAlgebra L)]
    [LinearMapClass F ℂ (PauliAlgebra L) (PauliAlgebra L)]
    (φ : F) (h : ∀ i j : Fin L,
      φ (∑ a : PauliAxis, sigma i a * sigma j a) = ∑ a : PauliAxis, sigma i a * sigma j a) :
    φ (heisenbergJ1J2_1D L J₂) = heisenbergJ1J2_1D L J₂ := by
  rw [heisenbergJ1J2_1D_def, map_smul, map_sum]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_add_distrib, ← Finset.smul_sum, map_add, map_smul, h, h]

theorem map_heisenberg2D_of_sum {L : ℕ} [NeZero L] {F : Type*}
    [FunLike F (PauliAlgebra (L * L)) (PauliAlgebra (L * L))]
    [LinearMapClass F ℂ (PauliAlgebra (L * L)) (PauliAlgebra (L * L))] (φ : F)
    (h : ∀ i j : Fin (L * L),
      φ (∑ a : PauliAxis, sigma i a * sigma j a) = ∑ a : PauliAxis, sigma i a * sigma j a) :
    φ (heisenberg2D L) = heisenberg2D L := by
  rw [heisenberg2D_def, map_smul, map_sum]; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [mul_add, sigma2D_def, Finset.sum_add_distrib, map_add, h]

theorem map_heisenbergJ1J2_2D_of_sum {L : ℕ} [NeZero L] (J₂ : ℝ) {F : Type*}
    [FunLike F (PauliAlgebra (L * L)) (PauliAlgebra (L * L))]
    [LinearMapClass F ℂ (PauliAlgebra (L * L)) (PauliAlgebra (L * L))] (φ : F)
    (h : ∀ i j : Fin (L * L),
      φ (∑ a : PauliAxis, sigma i a * sigma j a) = ∑ a : PauliAxis, sigma i a * sigma j a) :
    φ (heisenbergJ1J2_2D L J₂) = heisenbergJ1J2_2D L J₂ := by
  rw [heisenbergJ1J2_2D_def, map_smul, map_sum]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [mul_add, mul_smul_comm, sigma2D_def, Finset.sum_add_distrib]
  rw [← Finset.smul_sum, Finset.sum_add_distrib, map_add, map_add, map_smul, map_add, h, h, h, h]

end Models

/-! ### 2. Sparsity, Contiguous Bases, and Three-Body Shapes (§4.1, Fig. `threebody`) -/

section Sparsity

/-- Periodic cyclic shift of `i : Fin L` by an integer offset `s : ℤ`. -/
def shiftFin {L : ℕ} [NeZero L] (i : Fin L) (s : ℤ) : Fin L := i + s • (1 : Fin L)
theorem shiftFin_def {L : ℕ} [NeZero L] (i : Fin L) (s : ℤ) :
    shiftFin i s = i + s • (1 : Fin L) := (rfl)
@[simp] theorem shiftFin_zero {L : ℕ} [NeZero L] (i : Fin L) : shiftFin i 0 = i := by
  simp [shiftFin_def]
@[simp] theorem shiftFin_one {L : ℕ} [NeZero L] (i : Fin L) : shiftFin i 1 = i + 1 := by
  simp [shiftFin_def]
theorem shiftFin_nat_one {L : ℕ} [NeZero L] (i : Fin L) :
    shiftFin i ((1 : ℕ) : ℤ) = i + 1 := by simp [shiftFin_def]
@[simp] theorem shiftFin_neg_one {L : ℕ} [NeZero L] (i : Fin L) : shiftFin i (-1) = i - 1 := by
  simp [shiftFin_def, sub_eq_add_neg]
theorem shiftFin_add {L : ℕ} [NeZero L] (i : Fin L) (s t : ℤ) :
    shiftFin (shiftFin i s) t = shiftFin i (s + t) := by simp [shiftFin_def, add_zsmul, add_assoc]
theorem shiftFin_sub_cancel {L : ℕ} [NeZero L] (i : Fin L) (s : ℤ) :
    shiftFin (shiftFin i s) (-s) = i := by simp [shiftFin_add]
theorem neg_shiftFin {L : ℕ} [NeZero L] (i : Fin L) (s : ℤ) :
    -(shiftFin i s) = shiftFin (-i) (-s) := by
  rw [shiftFin_def, shiftFin_def, neg_add, neg_zsmul, add_comm]

private lemma nsmul_one_fin_val {L : ℕ} [NeZero L] {n : ℕ} (hn : n < L) :
    (n • (1 : Fin L)).val = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : (1 : Fin L).val = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < L)]
    rw [succ_nsmul, Fin.val_add, ih (by omega), h1, Nat.mod_eq_of_lt hn]

theorem zsmul_one_fin_sub_val {L : ℕ} [NeZero L] (i : Fin L) {n : ℕ} (hn : n < L) :
    (shiftFin i n - i).val = n := by
  rw [shiftFin_def, add_sub_cancel_left]; exact nsmul_one_fin_val hn

theorem zsmul_one_fin_eq {L : ℕ} [NeZero L] (k : Fin L) :
    (k.1 : ℤ) • (1 : Fin L) = k := by ext; exact nsmul_one_fin_val k.2

/-- Contiguous `j`-site Pauli string `σ_i^{a_0} ⋯ σ_{i+j-1}^{a_{j-1}}` on `Fin L`. -/
def contigPauliString {L : ℕ} (i : Fin L) (j : ℕ) (a : Fin j → PauliAxis) :
    PauliString L := fun s ↦ if h : (s - i).val < j then some (a ⟨(s - i).val, h⟩) else none
theorem contigPauliString_def {L : ℕ} (i : Fin L) (j : ℕ) (a : Fin j → PauliAxis) :
    contigPauliString i j a =
      fun s ↦ if h : (s - i).val < j then some (a ⟨(s - i).val, h⟩) else none := (rfl)
@[simp] theorem contigPauliString_zero {L : ℕ} (i : Fin L) (a : Fin 0 → PauliAxis) :
    contigPauliString i 0 a = fun _ ↦ none := by ext s; simp [contigPauliString_def]
@[simp] theorem contigPauliString_one {L : ℕ} (i : Fin L) (a : Fin 1 → PauliAxis) :
    contigPauliString i 1 a = singlePauliString i (a 0) := by
  ext s; have : NeZero L := ⟨Nat.ne_of_gt s.pos⟩
  rw [contigPauliString_def, singlePauliString_def]
  by_cases hs : s = i; · subst hs; simp
  · have hpos : 0 < (s - i).val :=
      Nat.pos_of_ne_zero fun h0 ↦ hs (sub_eq_zero.mp (Fin.ext (by simpa using h0)))
    simp [hs, Nat.not_lt_of_ge hpos]

private lemma list_prod_perm {N : ℕ} {L₁ L₂ : List (Fin N)} (hperm : L₁.Perm L₂)
    (f : Fin N → PauliAlgebra N) (hcomm : ∀ i j, i ≠ j → Commute (f i) (f j)) :
    (L₁.map f).prod = (L₂.map f).prod := by
  induction hperm with
  | nil => rfl | cons _ _ ih => simp only [List.map_cons, List.prod_cons, ih]
  | swap x y _ =>
    simp only [List.map_cons, List.prod_cons]
    by_cases hxy : x = y; · subst hxy; rfl
    · rw [← mul_assoc, ← mul_assoc, (hcomm y x (Ne.symm hxy)).eq]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem contigPauliString_apply_shift {L : ℕ} [NeZero L] (i : Fin L) {j : ℕ} (hj : j ≤ L)
    (a : Fin j → PauliAxis) (k : Fin j) :
    contigPauliString i j a (shiftFin i k.1) = some (a k) := by
  rw [contigPauliString_def]; simp [zsmul_one_fin_sub_val i (lt_of_lt_of_le k.2 hj), k.2]

theorem pauliMonomial_contigPauliString {L : ℕ} [NeZero L] (i : Fin L) {j : ℕ} (hj : j ≤ L)
    (a : Fin j → PauliAxis) :
    ((List.finRange j).map fun k ↦ sigma (shiftFin i k.1) (a k)).prod =
      pauliMonomial (contigPauliString i j a) := by
  let sites : List (Fin L) := (List.finRange j).map fun k ↦ shiftFin i k.1
  have hinj : Function.Injective fun k : Fin j ↦ shiftFin i k.1 := fun k₁ k₂ h ↦ Fin.ext
    ((zsmul_one_fin_sub_val i (lt_of_lt_of_le k₁.2 hj)).symm.trans
      ((congrArg (fun s ↦ (s - i).val) h).trans
        (zsmul_one_fin_sub_val i (lt_of_lt_of_le k₂.2 hj))))
  let p := contigPauliString i j a
  have hlhs : ((List.finRange j).map fun k ↦ sigma (shiftFin i k.1) (a k)).prod =
      (sites.map fun s ↦ sigmaOption s (p s)).prod := by
    simp only [sites, List.map_map]; exact congrArg List.prod (List.map_congr_left fun k _ ↦ by
      simp [p, contigPauliString_apply_shift i hj a k])
  rw [hlhs, pauliMonomial_def]
  let rest : List (Fin L) := (List.finRange L).filter fun s ↦ s ∉ sites
  have hperm : (List.finRange L).Perm (sites ++ rest) :=
    (List.perm_ext_iff_of_nodup (List.nodup_finRange L) (List.nodup_append.mpr
      ⟨(List.nodup_finRange j).map hinj, (List.nodup_finRange L).filter _, fun _ h₁ _ h₂ hst ↦
        (of_decide_eq_true (List.mem_filter.mp h₂).2) (hst ▸ h₁)⟩)).mpr fun s ↦ by
      simp only [List.mem_finRange, List.mem_append, true_iff]
      by_cases hs : s ∈ sites
      · exact Or.inl hs
      · exact Or.inr (List.mem_filter.mpr ⟨List.mem_finRange s, decide_eq_true hs⟩)
  rw [list_prod_perm hperm (fun s ↦ sigmaOption s (p s))
    (fun _ _ hs ↦ sigmaOption_mul_comm_of_ne hs _ _), List.map_append, List.prod_append]
  have hrest : (rest.map fun s ↦ sigmaOption s (p s)).prod = 1 := List.prod_eq_one fun x hx ↦ by
    rcases List.mem_map.mp hx with ⟨s, hs, rfl⟩
    rw [List.mem_filter] at hs; simp only [decide_eq_true_eq] at hs
    have hnot : ¬ (s - i).val < j := fun hlt ↦ hs.2 (List.mem_map.mpr ⟨⟨(s - i).val, hlt⟩,
      List.mem_finRange _, by
        rw [shiftFin_def]; exact (congrArg (i + ·) (zsmul_one_fin_eq _)).trans
          (add_sub_cancel _ _)⟩)
    simp [p, contigPauliString_def, hnot]
  rw [hrest, mul_one]

/-- Normal-form Pauli string of the two-site product `σ_iᵃ σ_jᵇ`. -/
def twoSitePauliString {N : ℕ} (i j : Fin N) (a b : PauliAxis) : PauliString N :=
  normalString [(i, a), (j, b)]
theorem twoSitePauliString_def {N : ℕ} (i j : Fin N) (a b : PauliAxis) :
    twoSitePauliString i j a b = normalString [(i, a), (j, b)] := (rfl)

theorem sigma_mul_sigma_of_ne {N : ℕ} {i j : Fin N} (hij : i ≠ j) (a b : PauliAxis) :
    sigma i a * sigma j b =
      pauliMonomial (fun s ↦ if s = i then some a else if s = j then some b else none) := by
  apply (pauliRep_bijective N).1
  rw [map_mul, pauliRep_sigma, pauliRep_sigma, siteEmbed_eq_tensorDiagMatrix,
    siteEmbed_eq_tensorDiagMatrix, tensorDiagMatrix_mul, pauliRep_pauliMonomial]
  congr 1; funext s; by_cases hi : s = i; · subst hi; simp [hij]
  · by_cases hj : s = j
    · subst hj; simp [Ne.symm hij]
    · simp [hi, hj]

theorem twoSitePauliString_apply_of_ne {N : ℕ} {i j : Fin N} (hij : i ≠ j) (a b : PauliAxis) :
    twoSitePauliString i j a b =
      fun s ↦ if s = i then some a else if s = j then some b else none := by
  have h1 := pauliQuotMk_monomial (N := N) [(i, a), (j, b)]
  rw [StarAlgebra.SelfAdjointFreeAlgebra.monomial_cons,
    StarAlgebra.SelfAdjointFreeAlgebra.monomial_singleton, map_mul, ← freeSigma_def,
    ← freeSigma_def, pauliQuotMk_freeSigma, pauliQuotMk_freeSigma, normalMonomial_def,
    ← twoSitePauliString_def, sigma_mul_sigma_of_ne hij, ← one_smul ℂ (pauliMonomial _)] at h1
  exact ((pauliMonomial_smul_eq_iff (normalCoeff_ne_zero _)).mp h1.symm).2

theorem pauliMonomial_twoSitePauliString_of_ne {N : ℕ} {i j : Fin N} (hij : i ≠ j)
    (a b : PauliAxis) : pauliMonomial (twoSitePauliString i j a b) = sigma i a * sigma j b := by
  rw [twoSitePauliString_apply_of_ne hij, sigma_mul_sigma_of_ne hij]

/-- The sparse 1D monomial basis `B_d` (eq. (4.5) plus long-range `j ∈ 2..r` when `d ≥ 2`). -/
noncomputable def sparseBasis1D (L d r : ℕ) [NeZero L] : Finset (PauliString L) :=
  ((Finset.range (d + 1)).biUnion fun j ↦ Finset.univ.biUnion fun i : Fin L ↦
    Finset.univ.image fun a : Fin j → PauliAxis ↦ contigPauliString i j a) ∪
  (if 2 ≤ d then (Finset.Icc 2 r).biUnion fun j ↦ Finset.univ.biUnion fun i : Fin L ↦
    Finset.univ.biUnion fun a : PauliAxis ↦
      Finset.univ.image fun b : PauliAxis ↦ twoSitePauliString i (shiftFin i j) a b else ∅)
theorem sparseBasis1D_def (L d r : ℕ) [NeZero L] : sparseBasis1D L d r =
    ((Finset.range (d + 1)).biUnion fun j ↦ Finset.univ.biUnion fun i : Fin L ↦
      Finset.univ.image fun a : Fin j → PauliAxis ↦ contigPauliString i j a) ∪
    (if 2 ≤ d then (Finset.Icc 2 r).biUnion fun j ↦ Finset.univ.biUnion fun i : Fin L ↦
      Finset.univ.biUnion fun a : PauliAxis ↦
        Finset.univ.image fun b : PauliAxis ↦ twoSitePauliString i (shiftFin i j) a b else ∅) :=
  (rfl)

theorem one_mem_sparseBasis1D (L d r : ℕ) [NeZero L] :
    (fun _ : Fin L ↦ (none : Option PauliAxis)) ∈ sparseBasis1D L d r := by
  rw [sparseBasis1D_def]; refine Finset.mem_union_left _ ?_
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_univ, Finset.mem_image, true_and]
  exact ⟨0, Nat.zero_lt_succ d, 0, Fin.elim0, contigPauliString_zero 0 Fin.elim0⟩

theorem singlePauliString_mem_sparseBasis1D {L d r : ℕ} [NeZero L] (hd : 1 ≤ d)
    (i : Fin L) (a : PauliAxis) : singlePauliString i a ∈ sparseBasis1D L d r := by
  rw [sparseBasis1D_def]; refine Finset.mem_union_left _ ?_
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_univ, Finset.mem_image, true_and]
  exact ⟨1, Nat.lt_succ_of_le hd, i, fun _ ↦ a, contigPauliString_one i _⟩

/-- The six 3-site offset tuples `T` appearing in `B_3` for the 2D lattice (§4.1). -/
def threeBodyShapes : Finset (ℤ × ℤ × ℤ × ℤ) :=
  {(1, 0, 2, 0), (0, 1, 0, 2), (0, -1, 1, -1), (0, 1, 1, 1), (1, 0, 1, -1), (1, 0, 1, 1)}
theorem threeBodyShapes_def : threeBodyShapes = {(1, 0, 2, 0), (0, 1, 0, 2),
    (0, -1, 1, -1), (0, 1, 1, 1), (1, 0, 1, -1), (1, 0, 1, 1)} := (rfl)
@[simp] theorem card_threeBodyShapes : threeBodyShapes.card = 6 := by decide

/-- The 3-site subset `{(0, 0), (s₁, t₁), (s₂, t₂)} ⊂ ℤ × ℤ` associated with a tuple in `T`. -/
def shapeOffsets (t : ℤ × ℤ × ℤ × ℤ) : Finset (ℤ × ℤ) :=
  {(0, 0), (t.1, t.2.1), (t.2.2.1, t.2.2.2)}
theorem shapeOffsets_def (t : ℤ × ℤ × ℤ × ℤ) :
    shapeOffsets t = {(0, 0), (t.1, t.2.1), (t.2.2.1, t.2.2.2)} := (rfl)

/-- The six TikZ 3-site connected shapes drawn in Figure `threebody` (`ex_article.tex:293-322`). -/
def tikzThreeBodyShapes : Fin 6 → Finset (ℤ × ℤ)
  | 0 => {(0, 0), (1, 0), (2, 0)} | 1 => {(3, -1), (3, 0), (3, 1)}
  | 2 => {(10, 0), (11, 0), (11, 1)} | 3 => {(8, 0), (9, 0), (9, -1)}
  | 4 => {(6, -1), (6, 0), (7, 0)} | 5 => {(4, 1), (4, 0), (5, 0)}
theorem tikzThreeBodyShapes_def (k : Fin 6) : tikzThreeBodyShapes k = match k with
    | 0 => {(0, 0), (1, 0), (2, 0)} | 1 => {(3, -1), (3, 0), (3, 1)}
    | 2 => {(10, 0), (11, 0), (11, 1)} | 3 => {(8, 0), (9, 0), (9, -1)}
    | 4 => {(6, -1), (6, 0), (7, 0)} | 5 => {(4, 1), (4, 0), (5, 0)} := (rfl)

/-- Grid adjacency in `ℤ × ℤ`: Manhattan distance `1`. -/
def gridAdj (u v : ℤ × ℤ) : Prop := (u.1 - v.1).natAbs + (u.2 - v.2).natAbs = 1
theorem gridAdj_def (u v : ℤ × ℤ) :
    gridAdj u v = ((u.1 - v.1).natAbs + (u.2 - v.2).natAbs = 1) := (rfl)
instance instDecidableGridAdj (u v : ℤ × ℤ) : Decidable (gridAdj u v) :=
  inferInstanceAs (Decidable ((u.1 - v.1).natAbs + (u.2 - v.2).natAbs = 1))

/-- A finite subset `S ⊂ ℤ × ℤ` is a connected 3-site grid path. -/
def IsGridThreePath (S : Finset (ℤ × ℤ)) : Prop :=
  S.card = 3 ∧ ∃ p₀ ∈ S, ∃ p₁ ∈ S, ∃ p₂ ∈ S, p₀ ≠ p₂ ∧ gridAdj p₀ p₁ ∧ gridAdj p₁ p₂
theorem isGridThreePath_def (S : Finset (ℤ × ℤ)) : IsGridThreePath S =
    (S.card = 3 ∧ ∃ p₀ ∈ S, ∃ p₁ ∈ S, ∃ p₂ ∈ S, p₀ ≠ p₂ ∧ gridAdj p₀ p₁ ∧ gridAdj p₁ p₂) := (rfl)

/-- Translation equivalence between two finite subsets of `ℤ × ℤ`. -/
def IsGridTranslate (A B : Finset (ℤ × ℤ)) : Prop := ∃ v : ℤ × ℤ, A.image (fun p ↦ p + v) = B
theorem isGridTranslate_def (A B : Finset (ℤ × ℤ)) :
    IsGridTranslate A B = (∃ v : ℤ × ℤ, A.image (fun p ↦ p + v) = B) := (rfl)

/-- Helper index function from `ℤ × ℤ × ℤ × ℤ` to `Fin 6` for `threeBodyShapeToTikz`. -/
def threeBodyShapeIndex (t : ℤ × ℤ × ℤ × ℤ) : Fin 6 :=
  if t = (1, 0, 2, 0) then 0 else if t = (0, 1, 0, 2) then 1
  else if t = (1, 0, 1, 1) then 2 else if t = (1, 0, 1, -1) then 3
  else if t = (0, 1, 1, 1) then 4 else 5

/-- Explicit correspondence mapping each tuple in `threeBodyShapes` to its TikZ figure index. -/
def threeBodyShapeToTikz : threeBodyShapes ≃ Fin 6 where
  toFun t := threeBodyShapeIndex t.1
  invFun k := match k with
    | 0 => ⟨(1, 0, 2, 0), by decide⟩ | 1 => ⟨(0, 1, 0, 2), by decide⟩
    | 2 => ⟨(1, 0, 1, 1), by decide⟩ | 3 => ⟨(1, 0, 1, -1), by decide⟩
    | 4 => ⟨(0, 1, 1, 1), by decide⟩ | 5 => ⟨(0, -1, 1, -1), by decide⟩
  left_inv := by
    rintro ⟨t, ht⟩; apply Subtype.ext
    simp only [threeBodyShapes_def, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  right_inv k := by fin_cases k <;> decide

theorem shapeOffsets_translate_tikz (t : threeBodyShapes) :
    IsGridTranslate (shapeOffsets t.1) (tikzThreeBodyShapes (threeBodyShapeToTikz t)) := by
  have hdec : ∀ t ∈ threeBodyShapes,
      ∃ v ∈ ({(0, 0), (3, -1), (4, 1), (6, -1), (8, 0), (10, 0)} : Finset (ℤ × ℤ)),
        (shapeOffsets t).image (fun p ↦ p + v) =
          tikzThreeBodyShapes (threeBodyShapeIndex t) := by decide
  obtain ⟨v, _, hv⟩ := hdec t.1 t.2; exact ⟨v, hv⟩

theorem tikzThreeBodyShapes_isGridThreePath (k : Fin 6) :
    IsGridThreePath (tikzThreeBodyShapes k) := by rw [isGridThreePath_def]; fin_cases k <;> decide

theorem isGridTranslate_tikzThreeBodyShapes_iff {a b : Fin 6} :
    IsGridTranslate (tikzThreeBodyShapes a) (tikzThreeBodyShapes b) ↔ a = b := by
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨p, hp⟩ : (tikzThreeBodyShapes a).Nonempty := by
      fin_cases a <;> simp [tikzThreeBodyShapes]
    have hdec : ∀ x y : Fin 6, (∃ p ∈ tikzThreeBodyShapes x, ∃ q ∈ tikzThreeBodyShapes y,
        (tikzThreeBodyShapes x).image (fun u ↦ u + (q - p)) = tikzThreeBodyShapes y) → x = y := by
      intro x y h; revert h; fin_cases x <;> fin_cases y <;> decide
    exact hdec a b ⟨p, hp, p + v, hv ▸ Finset.mem_image_of_mem _ hp, by
      simpa [add_sub_cancel_left] using hv⟩
  · rintro rfl; exact ⟨0, by simp⟩

private lemma gridAdj_add_left (p₀ p₁ : ℤ × ℤ) (h : gridAdj p₀ p₁) :
    p₀ - p₁ ∈ ({(1, 0), (-1, 0), (0, 1), (0, -1)} : Finset (ℤ × ℤ)) := by
  rw [gridAdj_def] at h
  have h1 : (p₀.1 - p₁.1 = 0 ∧ (p₀.2 - p₁.2 = 1 ∨ p₀.2 - p₁.2 = -1)) ∨
      ((p₀.1 - p₁.1 = 1 ∨ p₀.1 - p₁.1 = -1) ∧ p₀.2 - p₁.2 = 0) := by omega
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub]
  rcases h1 with ⟨hx, hy | hy⟩ | ⟨hx | hx, hy⟩ <;> simp [hx, hy]

theorem exists_unique_threeBodyShape_of_isGridThreePath {S : Finset (ℤ × ℤ)}
    (hS : IsGridThreePath S) :
    ∃! t : threeBodyShapes, IsGridTranslate (shapeOffsets t.1) S := by
  rcases hS with ⟨hcard, p₀, hp₀, p₁, hp₁, p₂, hp₂, h02, hadj01, hadj12⟩
  have h01 : p₀ ≠ p₁ := fun h ↦ by subst h; simp [gridAdj_def] at hadj01
  have h12 : p₁ ≠ p₂ := fun h ↦ by subst h; simp [gridAdj_def] at hadj12
  have hS_eq : S = {p₀, p₁, p₂} := (Finset.eq_of_subset_of_card_le
    (by simp [Finset.insert_subset_iff, hp₀, hp₁, hp₂])
    (by rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
      Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton, hcard])).symm
  have hdec : ∀ d₀ ∈ ({(1, 0), (-1, 0), (0, 1), (0, -1)} : Finset (ℤ × ℤ)),
      ∀ d₂ ∈ ({(1, 0), (-1, 0), (0, 1), (0, -1)} : Finset (ℤ × ℤ)), d₀ ≠ d₂ →
      ∃ t ∈ threeBodyShapes,
        ∃ v ∈ ({(0, 0), (-1, 0), (0, -1), (1, 0), (0, 1)} : Finset (ℤ × ℤ)),
          (shapeOffsets t).image (fun p ↦ p + v) = ({d₀, (0, 0), d₂} : Finset (ℤ × ℤ)) := by decide
  obtain ⟨t₀, ht₀, v, _, hv⟩ := hdec _ (gridAdj_add_left p₀ p₁ hadj01)
    _ (gridAdj_add_left p₂ p₁ (by rw [gridAdj_def] at hadj12 ⊢; omega))
    (fun h ↦ h02 (sub_left_inj.mp h))
  have htr₀ : IsGridTranslate (shapeOffsets t₀) S := ⟨v + p₁, by
    have h1 : (({p₀ - p₁, (0, 0), p₂ - p₁} : Finset (ℤ × ℤ)).image (· + p₁)) = S := by
      rw [hS_eq]; ext q; simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨by rintro ⟨a, rfl | rfl | rfl, rfl⟩ <;> simp, by
        rintro (rfl | rfl | rfl); exacts [⟨q - p₁, Or.inl rfl, sub_add_cancel _ _⟩,
          ⟨(0, 0), Or.inr (Or.inl rfl), zero_add _⟩,
          ⟨q - p₁, Or.inr (Or.inr rfl), sub_add_cancel _ _⟩]⟩
    rw [← h1, ← hv, Finset.image_image]
    exact Finset.image_congr fun p _ ↦ (add_assoc p v p₁).symm⟩
  refine ⟨⟨t₀, ht₀⟩, htr₀, fun t₁ ht₁ ↦ ?_⟩
  rcases shapeOffsets_translate_tikz ⟨t₀, ht₀⟩ with ⟨v₀, hv₀⟩
  rcases shapeOffsets_translate_tikz t₁ with ⟨v₁, hv₁⟩
  rcases htr₀ with ⟨w₀, hw₀⟩; rcases ht₁ with ⟨w₁, hw₁⟩
  refine threeBodyShapeToTikz.injective
    (isGridTranslate_tikzThreeBodyShapes_iff.mp ⟨v₀ - v₁ + (w₁ - w₀), ?_⟩)
  have hinv : shapeOffsets t₁.1 = ((shapeOffsets t₀).image (· + w₀)).image (· - w₁) := by
    rw [hw₀, ← hw₁, Finset.image_image]; ext p; simp
  rw [← hv₁, ← hv₀, hinv]; simp only [Finset.image_image]
  exact Finset.image_congr fun p _ ↦ by ext <;> dsimp <;> ring

private noncomputable def s2D0 (L : ℕ) : Finset (PauliString (L * L)) := {fun _ ↦ none}
private noncomputable def s2D1 (L : ℕ) : Finset (PauliString (L * L)) :=
  s2D0 L ∪ Finset.univ.biUnion fun i : Fin L ↦ Finset.univ.biUnion fun j : Fin L ↦
    Finset.univ.image fun a : PauliAxis ↦ singlePauliString (site2DEquiv L (i, j)) a
private noncomputable def s2D2 (L : ℕ) [NeZero L] : Finset (PauliString (L * L)) :=
  s2D1 L ∪ Finset.univ.biUnion fun i : Fin L ↦ Finset.univ.biUnion fun j : Fin L ↦
    (Finset.Icc (-4 : ℤ) 4).biUnion fun s ↦ (Finset.Icc (-4 : ℤ) 4).biUnion fun t ↦
      Finset.univ.biUnion fun a : PauliAxis ↦ Finset.univ.image fun b : PauliAxis ↦
        twoSitePauliString (site2DEquiv L (i, j)) (site2DEquiv L (shiftFin i s, shiftFin j t)) a b
private noncomputable def s2D3 (L : ℕ) [NeZero L] : Finset (PauliString (L * L)) :=
  s2D2 L ∪ Finset.univ.biUnion fun i : Fin L ↦ Finset.univ.biUnion fun j : Fin L ↦
    threeBodyShapes.biUnion fun sh ↦ Finset.univ.biUnion fun a : PauliAxis ↦
      Finset.univ.biUnion fun b : PauliAxis ↦ Finset.univ.image fun c : PauliAxis ↦
        normalString [(site2DEquiv L (i, j), a),
          (site2DEquiv L (shiftFin i sh.1, shiftFin j sh.2.1), b),
          (site2DEquiv L (shiftFin i sh.2.2.1, shiftFin j sh.2.2.2), c)]
private noncomputable def s2D4 (L : ℕ) [NeZero L] : Finset (PauliString (L * L)) :=
  s2D3 L ∪ Finset.univ.biUnion fun i : Fin L ↦ Finset.univ.biUnion fun j : Fin L ↦
    Finset.univ.biUnion fun a : PauliAxis ↦ Finset.univ.biUnion fun b : PauliAxis ↦
      Finset.univ.biUnion fun c : PauliAxis ↦ Finset.univ.image fun e : PauliAxis ↦
        normalString [(site2DEquiv L (i, j), a), (site2DEquiv L (i + 1, j), b),
          (site2DEquiv L (i, j + 1), c), (site2DEquiv L (i + 1, j + 1), e)]

/-- The sparse 2D monomial basis `B_d` for `d = 1, 2, 3, 4` (`§4.1`, `ex_article.tex:285-291`). -/
noncomputable def sparseBasis2D (L d : ℕ) [NeZero L] : Finset (PauliString (L * L)) :=
  match d with | 0 => s2D0 L | 1 => s2D1 L | 2 => s2D2 L | 3 => s2D3 L | _ + 4 => s2D4 L

private lemma s2D0_sub_s2D1 (L : ℕ) : s2D0 L ⊆ s2D1 L := Finset.subset_union_left
private lemma s2D1_sub_s2D2 (L : ℕ) [NeZero L] : s2D1 L ⊆ s2D2 L := Finset.subset_union_left
private lemma s2D2_sub_s2D3 (L : ℕ) [NeZero L] : s2D2 L ⊆ s2D3 L := Finset.subset_union_left
private lemma s2D3_sub_s2D4 (L : ℕ) [NeZero L] : s2D3 L ⊆ s2D4 L := Finset.subset_union_left

theorem sparseBasis2D_mono {L d₁ d₂ : ℕ} [NeZero L] (h : d₁ ≤ d₂) :
    sparseBasis2D L d₁ ⊆ sparseBasis2D L d₂ := by
  have hstep (d : ℕ) : sparseBasis2D L d ⊆ sparseBasis2D L (d + 1) := by
    rcases d with _ | _ | _ | _ | d
    · exact s2D0_sub_s2D1 L
    · exact s2D1_sub_s2D2 L
    · exact s2D2_sub_s2D3 L
    · exact s2D3_sub_s2D4 L
    · exact Finset.Subset.rfl
  induction h with | refl => exact Finset.Subset.rfl | step _ ih => exact ih.trans (hstep _)

theorem one_mem_sparseBasis2D (L d : ℕ) [NeZero L] :
    (fun _ : Fin (L * L) ↦ (none : Option PauliAxis)) ∈ sparseBasis2D L d :=
  sparseBasis2D_mono (Nat.zero_le d) (Finset.mem_singleton_self _)

theorem singlePauliString_mem_sparseBasis2D {L d : ℕ} [NeZero L] (hd : 1 ≤ d)
    (i j : Fin L) (a : PauliAxis) :
    singlePauliString (site2DEquiv L (i, j)) a ∈ sparseBasis2D L d :=
  sparseBasis2D_mono hd (by
    change singlePauliString _ a ∈ s2D1 L
    simp only [s2D1, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image,
      true_and]; exact Or.inr ⟨i, j, a, rfl⟩)

/-- Linear span of Gram products `star (pauliMonomial v) * pauliMonomial w` for `v, w ∈ B`. -/
noncomputable def pauliGramSpan {N : ℕ} (B : Finset (PauliString N)) :
    Submodule ℂ (PauliAlgebra N) :=
  Submodule.span ℂ { x | ∃ v ∈ B, ∃ w ∈ B, x = star (pauliMonomial v) * pauliMonomial w }
theorem pauliGramSpan_def {N : ℕ} (B : Finset (PauliString N)) : pauliGramSpan B =
    Submodule.span ℂ { x | ∃ v ∈ B, ∃ w ∈ B, x = star (pauliMonomial v) * pauliMonomial w } :=
  (rfl)

theorem sigma_mul_mem_pauliGramSpan {N : ℕ} {B : Finset (PauliString N)} {i j : Fin N}
    {a b : PauliAxis} (hi : singlePauliString i a ∈ B) (hj : singlePauliString j b ∈ B) :
    sigma i a * sigma j b ∈ pauliGramSpan B := by
  rw [pauliGramSpan_def]
  exact Submodule.subset_span ⟨_, hi, _, hj, by simp [singlePauliString_def, pauliMonomial_single]⟩

private lemma pair_sum_mem_pauliGramSpan {N : ℕ} {B : Finset (PauliString N)} {i j : Fin N}
    (h : ∀ a : PauliAxis, singlePauliString i a ∈ B ∧ singlePauliString j a ∈ B) :
    (∑ a : PauliAxis, sigma i a * sigma j a) ∈ pauliGramSpan B :=
  Submodule.sum_mem _ fun a _ ↦ sigma_mul_mem_pauliGramSpan (h a).1 (h a).2

theorem heisenberg1D_mem_pauliGramSpan {L d r : ℕ} [NeZero L] (hd : 1 ≤ d) :
    heisenberg1D L ∈ pauliGramSpan (sparseBasis1D L d r) := by
  rw [heisenberg1D_def]; exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ ↦
    pair_sum_mem_pauliGramSpan fun a ↦
      ⟨singlePauliString_mem_sparseBasis1D hd i a, singlePauliString_mem_sparseBasis1D hd _ a⟩)

theorem heisenbergJ1J2_1D_mem_pauliGramSpan {L d r : ℕ} [NeZero L] (hd : 1 ≤ d) (J₂ : ℝ) :
    heisenbergJ1J2_1D L J₂ ∈ pauliGramSpan (sparseBasis1D L d r) := by
  rw [heisenbergJ1J2_1D_def]; refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ ↦ ?_)
  rw [Finset.sum_add_distrib, ← Finset.smul_sum]
  exact Submodule.add_mem _ (pair_sum_mem_pauliGramSpan fun a ↦
      ⟨singlePauliString_mem_sparseBasis1D hd i a, singlePauliString_mem_sparseBasis1D hd _ a⟩)
    (Submodule.smul_mem _ _ (pair_sum_mem_pauliGramSpan fun a ↦
      ⟨singlePauliString_mem_sparseBasis1D hd i a, singlePauliString_mem_sparseBasis1D hd _ a⟩))

theorem heisenberg2D_mem_pauliGramSpan {L d : ℕ} [NeZero L] (hd : 1 ≤ d) :
    heisenberg2D L ∈ pauliGramSpan (sparseBasis2D L d) := by
  rw [heisenberg2D_def]; refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ ↦
    Submodule.sum_mem _ fun j _ ↦ ?_)
  simp only [mul_add, sigma2D_def, Finset.sum_add_distrib]
  exact Submodule.add_mem _ (pair_sum_mem_pauliGramSpan fun a ↦
      ⟨singlePauliString_mem_sparseBasis2D hd i j a, singlePauliString_mem_sparseBasis2D hd _ _ a⟩)
    (pair_sum_mem_pauliGramSpan fun a ↦
      ⟨singlePauliString_mem_sparseBasis2D hd i j a, singlePauliString_mem_sparseBasis2D hd _ _ a⟩)

theorem heisenbergJ1J2_2D_mem_pauliGramSpan {L d : ℕ} [NeZero L] (hd : 1 ≤ d) (J₂ : ℝ) :
    heisenbergJ1J2_2D L J₂ ∈ pauliGramSpan (sparseBasis2D L d) := by
  rw [heisenbergJ1J2_2D_def]; refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ ↦
    Submodule.sum_mem _ fun j _ ↦ ?_)
  simp only [mul_add, mul_smul_comm, sigma2D_def, Finset.sum_add_distrib, ← Finset.smul_sum]
  exact Submodule.add_mem _ (Submodule.add_mem _
    (pair_sum_mem_pauliGramSpan fun a ↦
      ⟨singlePauliString_mem_sparseBasis2D hd i j a, singlePauliString_mem_sparseBasis2D hd _ _ a⟩)
    (pair_sum_mem_pauliGramSpan fun a ↦
      ⟨singlePauliString_mem_sparseBasis2D hd i j a, singlePauliString_mem_sparseBasis2D hd _ _ a⟩))
    (Submodule.smul_mem _ _ (Submodule.add_mem _
      (pair_sum_mem_pauliGramSpan fun a ↦ ⟨singlePauliString_mem_sparseBasis2D hd i j a,
        singlePauliString_mem_sparseBasis2D hd _ _ a⟩)
      (pair_sum_mem_pauliGramSpan fun a ↦ ⟨singlePauliString_mem_sparseBasis2D hd i j a,
        singlePauliString_mem_sparseBasis2D hd _ _ a⟩)))

theorem sparseBasis2D_zero (L : ℕ) [NeZero L] :
    sparseBasis2D L 0 = {fun _ ↦ none} := by rw [sparseBasis2D, s2D0]

theorem sparseBasis2D_one (L : ℕ) [NeZero L] :
    sparseBasis2D L 1 = sparseBasis2D L 0 ∪
      Finset.univ.biUnion fun i : Fin L ↦ Finset.univ.biUnion fun j : Fin L ↦
        Finset.univ.image fun a : PauliAxis ↦ singlePauliString (site2DEquiv L (i, j)) a := by
  rw [sparseBasis2D, sparseBasis2D, s2D1]

theorem sparseBasis2D_two (L : ℕ) [NeZero L] :
    sparseBasis2D L 2 = sparseBasis2D L 1 ∪
      Finset.univ.biUnion fun i : Fin L ↦ Finset.univ.biUnion fun j : Fin L ↦
        (Finset.Icc (-4 : ℤ) 4).biUnion fun s ↦ (Finset.Icc (-4 : ℤ) 4).biUnion fun t ↦
          Finset.univ.biUnion fun a : PauliAxis ↦ Finset.univ.image fun b : PauliAxis ↦
            twoSitePauliString (site2DEquiv L (i, j))
              (site2DEquiv L (shiftFin i s, shiftFin j t)) a b := by
  rw [sparseBasis2D, sparseBasis2D, s2D2]

theorem sparseBasis2D_three (L : ℕ) [NeZero L] :
    sparseBasis2D L 3 = sparseBasis2D L 2 ∪
      Finset.univ.biUnion fun i : Fin L ↦ Finset.univ.biUnion fun j : Fin L ↦
        threeBodyShapes.biUnion fun sh ↦ Finset.univ.biUnion fun a : PauliAxis ↦
          Finset.univ.biUnion fun b : PauliAxis ↦ Finset.univ.image fun c : PauliAxis ↦
            normalString [(site2DEquiv L (i, j), a),
              (site2DEquiv L (shiftFin i sh.1, shiftFin j sh.2.1), b),
              (site2DEquiv L (shiftFin i sh.2.2.1, shiftFin j sh.2.2.2), c)] := by
  rw [sparseBasis2D, sparseBasis2D, s2D3]

theorem sparseBasis2D_add_four (L d : ℕ) [NeZero L] :
    sparseBasis2D L (d + 4) = sparseBasis2D L 3 ∪
      Finset.univ.biUnion fun i : Fin L ↦ Finset.univ.biUnion fun j : Fin L ↦
        Finset.univ.biUnion fun a : PauliAxis ↦ Finset.univ.biUnion fun b : PauliAxis ↦
          Finset.univ.biUnion fun c : PauliAxis ↦ Finset.univ.image fun e : PauliAxis ↦
            normalString [(site2DEquiv L (i, j), a), (site2DEquiv L (i + 1, j), b),
              (site2DEquiv L (i, j + 1), c), (site2DEquiv L (i + 1, j + 1), e)] := by
  rw [sparseBasis2D, sparseBasis2D, s2D4]

end Sparsity

end Papers.arxiv_2604_01555

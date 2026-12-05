module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxwell West, M. Cerezo, Martin Larocca,
   "Ambient unitaries don't enable shallow group designs", arXiv:2608.13528,
   https://arxiv.org/abs/2608.13528. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13528.CliffordGroup
import CslibFrontier.Foundations.BooleanAnalysis.HadamardRectangles
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# The Clifford Group 4-Design Lower Bound (Section 3.3, Corollary 3 of `arXiv:2608.13528`)

This module formalizes **Eq. (21)** (`eq:cliffordq`), **Eq. (25)**, **Eq. (26)**, and
**Corollary 3** (`eq:cliffbound`) of Maxwell West, M. Cerezo, and Martin Larocca, *"Ambient
unitaries don't enable shallow group designs"* (`arXiv:2608.13528`).

## Main definitions

* `Papers.arxiv_2608_13528.cliffordProj`: the 4th-order Clifford commutant projector
  `Q = (1 / 4^n) ∑_{P ∈ P_n} P^{⊗4}` (**Eq. (21)**, `eq:cliffordq`).
* `Papers.arxiv_2608_13528.firstReplicaOp`: the 4-copy operator `V ⊗ I^{⊗3}`.
* `Papers.arxiv_2608_13528.cliffordLightconeProj`: the lightcone POVM element
  `Π_L = I_{H_L^{⊗4}} ⊗ Q_{\overline{L}}` (`main.tex:1014`).

## Main results

* `Papers.arxiv_2608_13528.isOrthogonalProjector_cliffordProj`,
  `Papers.arxiv_2608_13528.trace_cliffordProj`,
  `Papers.arxiv_2608_13528.isEnsembleInvariant_cliffordProj`: projector, trace, and
  Clifford-invariance properties of `Q`.
* `Papers.arxiv_2608_13528.cliffordProj_mul_firstReplicaOp_pauliString_mul_cliffordProj_eq_zero`:
  **Eq. (25)** (`main.tex:1038–1046`), `Q (P ⊗ I^{⊗3}) Q = 0` for nonidentity Pauli strings `P`.
* `Papers.arxiv_2608_13528.clifford_acceptance_prob`: **Eq. (26)** (`main.tex:1051`),
  evaluating `Tr(Π_L Φ_{μ_{Cl_n}}^(4)(Ad_A(ρ_Q))) = (4^{L+1} - 1) / (4^n - 1)`.
* `Papers.arxiv_2608_13528.clifford_shallow_design_lower_bound` and
  `Papers.arxiv_2608_13528.clifford_shallow_design_three_fourths`: **Corollary 3**
  (`eq:cliffbound`, `main.tex:1003–1010`).
* `Papers.arxiv_2608_13528.clifford_shallow_design_witness`: unconditional non-vacuity witness
  at `n = 2`, `L = 0`.
-/

public section

namespace Papers.arxiv_2608_13528

open Matrix MeasureTheory Cslib.Quantum Cslib.BitString Finset
open scoped Kronecker BigOperators MatrixOrder

/-! ### The 4th-order Clifford commutant projector `Q` (Eq. (21)) and spatial factorization -/

/-- **Eq. (21) (`eq:cliffordq`)**: the 4th-order Clifford commutant projector
`Q = (1 / 4^n) ∑_{P ∈ P_n} P^{⊗4}` on `(ℂ^2)^{⊗ n}` repeated 4 times. Note that Hermitian
Pauli phases `{±1, ±i}` disappear identically in the 4th tensor power. -/
noncomputable def cliffordProj (n : ℕ) :
    Matrix (Fin 4 → Fin n → Bool) (Fin 4 → Fin n → Bool) ℂ :=
  ((4 ^ n : ℂ)⁻¹) • ∑ a : Fin n → Bool, ∑ b : Fin n → Bool, kroneckerPow (pauliString a b) 4

theorem cliffordProj_mul_kroneckerPow_pauliString {n : ℕ} (sX sZ : Fin n → Bool) :
    cliffordProj n * kroneckerPow (pauliString sX sZ) 4 = cliffordProj n := by
  rw [cliffordProj, Matrix.smul_mul, Finset.sum_mul]
  congr 1
  simp_rw [Finset.sum_mul, ← kroneckerPow_mul, pauliString_mul_pauliString, kroneckerPow_smul,
    signVal_pow_four, one_smul]
  refine Fintype.sum_equiv (Equiv.addRight sX) _ _ fun a ↦ ?_
  exact Fintype.sum_equiv (Equiv.addRight sZ) _ _ fun b ↦ rfl

theorem kroneckerPow_pauliString_mul_cliffordProj {n : ℕ} (sX sZ : Fin n → Bool) :
    kroneckerPow (pauliString sX sZ) 4 * cliffordProj n = cliffordProj n := by
  rw [cliffordProj, Matrix.mul_smul, Finset.mul_sum]
  congr 1
  simp_rw [Finset.mul_sum, ← kroneckerPow_mul, pauliString_mul_pauliString, kroneckerPow_smul,
    signVal_pow_four, one_smul]
  refine Fintype.sum_equiv (Equiv.addLeft sX) _ _ fun a ↦ ?_
  exact Fintype.sum_equiv (Equiv.addLeft sZ) _ _ fun b ↦ rfl

theorem isOrthogonalProjector_cliffordProj (n : ℕ) :
    IsOrthogonalProjector (cliffordProj n) := by
  rw [isOrthogonalProjector_iff]
  refine ⟨?_, ?_⟩
  · rw [IsHermitian, cliffordProj, conjTranspose_smul, conjTranspose_sum]
    have h4 : star ((4 ^ n : ℂ)⁻¹) = (4 ^ n : ℂ)⁻¹ := by
      simp
    rw [h4]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [conjTranspose_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [conjTranspose_kroneckerPow, pauliString_conjTranspose, kroneckerPow_smul,
      signVal_pow_four, one_smul]
  · conv_lhs => arg 2; rw [cliffordProj]
    rw [Matrix.mul_smul, Finset.mul_sum]
    simp_rw [Finset.mul_sum, cliffordProj_mul_kroneckerPow_pauliString]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
      Finset.prod_const, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    have hcard : ((2 ^ n : ℕ) : ℂ) * ((2 ^ n : ℕ) : ℂ) = (4 ^ n : ℂ) := by
      push_cast; rw [← mul_pow]; norm_num
    have h4ne : (4 ^ n : ℂ) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [hcard, inv_mul_cancel₀ h4ne, one_smul]

theorem trace_cliffordProj (n : ℕ) : (cliffordProj n).trace = (4 ^ n : ℂ) := by
  rw [cliffordProj, trace_smul, smul_eq_mul, trace_sum]
  simp_rw [trace_sum]
  have htr : ∀ a b : Fin n → Bool,
      (kroneckerPow (pauliString a b) 4).trace = if a = 0 ∧ b = 0 then (2 ^ n : ℂ) ^ 4 else 0 := by
    intro a b
    have hkp : (kroneckerPow (pauliString a b) 4).trace = (pauliString a b).trace ^ 4 := by
      simp only [trace, Matrix.diag, kroneckerPow_apply]
      rw [← Fintype.prod_sum (fun (_ : Fin 4) (x : Fin n → Bool) ↦ pauliString a b x x)]
      simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hkp, trace_pauliString]
    split_ifs <;> simp [Fintype.card_fin]
  simp_rw [htr]
  rw [Finset.sum_eq_single (0 : Fin n → Bool)
    (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by simp [ha])
    (fun h ↦ (h (Finset.mem_univ _)).elim)]
  rw [Finset.sum_eq_single (0 : Fin n → Bool)
    (fun b _ hb ↦ by simp [hb])
    (fun h ↦ (h (Finset.mem_univ _)).elim)]
  simp only [and_self, ↓reduceIte]
  have hpow : ((2 : ℂ) ^ n) ^ 4 = (4 ^ n : ℂ) * (4 ^ n : ℂ) := by
    calc
      ((2 : ℂ) ^ n) ^ 4 = ((2 : ℂ) ^ 4) ^ n := by rw [← pow_mul, mul_comm, pow_mul]
      _ = ((4 : ℂ) * 4) ^ n := by norm_num
      _ = (4 ^ n : ℂ) * (4 ^ n : ℂ) := mul_pow _ _ _
  have h4ne : (4 ^ n : ℂ) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [hpow, ← mul_assoc, inv_mul_cancel₀ h4ne, one_mul]

/-- Every Clifford unitary `C ∈ Cl_n` leaves `Q` invariant under `Ad_{C^{⊗4}}`. -/
theorem adMatrix_kroneckerPow_cliffordProj {n : ℕ} (C : cliffordGroup n) :
    adMatrix (kroneckerPow (C : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) 4) (cliffordProj n) =
      cliffordProj n := by
  let Cm : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := C
  have hCC : Cmᴴ * Cm = 1 := (mem_unitaryGroup_iff').mp C.1.prop
  have hCmem := mem_cliffordGroup_iff.mp C.prop
  let F : (Fin n → Bool) × (Fin n → Bool) → (Fin n → Bool) × (Fin n → Bool) := fun p ↦
    ((hCmem p.1 p.2).choose, (hCmem p.1 p.2).choose_spec.choose)
  have hF_spec : ∀ p, ∃ k : Fin 4, adMatrix Cm (pauliString p.1 p.2) =
      (Complex.I ^ k.1) • pauliString (F p).1 (F p).2 := fun p ↦
    (hCmem p.1 p.2).choose_spec.choose_spec
  have hF_inj : Function.Injective F := by
    intro p q hpq
    obtain ⟨kp, hkp⟩ := hF_spec p
    obtain ⟨kq, hkq⟩ := hF_spec q
    have htr : ((adMatrix Cm (pauliString p.1 p.2))ᴴ * adMatrix Cm (pauliString q.1 q.2)).trace =
        ((pauliString p.1 p.2)ᴴ * pauliString q.1 q.2).trace := by
      simp only [adMatrix_apply, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Cmᴴ Cm, hCC, Matrix.one_mul]
      calc
        (Cm * ((pauliString p.1 p.2)ᴴ * (pauliString q.1 q.2 * Cmᴴ))).trace
          = ((pauliString p.1 p.2)ᴴ * (pauliString q.1 q.2 * Cmᴴ) * Cm).trace := trace_mul_comm _ _
        _ = ((pauliString p.1 p.2)ᴴ * (pauliString q.1 q.2 * (Cmᴴ * Cm))).trace := by
            simp only [Matrix.mul_assoc]
        _ = ((pauliString p.1 p.2)ᴴ * pauliString q.1 q.2).trace := by rw [hCC, Matrix.mul_one]
    rw [hkp, hkq, hpq, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, trace_smul,
      trace_smul, smul_eq_mul, smul_eq_mul, trace_pauliString_conjTranspose_mul,
      trace_pauliString_conjTranspose_mul] at htr
    simp only [and_self, ↓reduceIte] at htr
    by_contra hne
    have hnot : ¬ (p.1 = q.1 ∧ p.2 = q.2) := fun ⟨h1, h2⟩ ↦ hne (Prod.ext h1 h2)
    simp only [hnot, ↓reduceIte] at htr
    have hI1 : star ((Complex.I : ℂ) ^ kp.1) ≠ 0 := by
      intro hz; have := star_I_pow_mul_self kp.1; rw [hz, zero_mul] at this; exact zero_ne_one this
    have hI2 : (Complex.I : ℂ) ^ kq.1 ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
    have h2 : ((2 : ℂ) ^ n) ≠ 0 := pow_ne_zero _ two_ne_zero
    exact mul_ne_zero (mul_ne_zero hI1 hI2) h2 (by linear_combination htr)
  let eF : (Fin n → Bool) × (Fin n → Bool) ≃ (Fin n → Bool) × (Fin n → Bool) :=
    Equiv.ofBijective F (Finite.injective_iff_bijective.mp hF_inj)
  rw [cliffordProj, map_smul, map_sum]
  congr 1
  simp_rw [map_sum, ← kroneckerPow_adMatrix]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv eF _ _ fun p ↦ ?_
  obtain ⟨k, hk⟩ := hF_spec p
  change kroneckerPow (adMatrix Cm (pauliString p.1 p.2)) 4 =
    kroneckerPow (pauliString (F p).1 (F p).2) 4
  have hI4 : ((Complex.I : ℂ) ^ k.1) ^ 4 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, Complex.I_pow_four, one_pow]
  rw [hk, kroneckerPow_smul, hI4, one_smul]

theorem isEnsembleInvariant_cliffordProj (n : ℕ) :
    IsEnsembleInvariant (haarMeasureOn (cliffordGroup n)) 4 (cliffordProj n) :=
  isEnsembleInvariant_haarMeasureOn_of_forall (cliffordGroup n) 4 adMatrix_kroneckerPow_cliffordProj

/-- Replica-regrouping equivalence `(Fin 4 → Fin n → Bool) ≃ (Fin 4 → Fin m → Bool) ×
(Fin 4 → Fin (n - m) → Bool)` induced by `splitQubitsEquiv m n hm`. -/
def splitQubitsEquiv4 {m n : ℕ} (hm : m ≤ n) :
    (Fin 4 → Fin n → Bool) ≃ (Fin 4 → Fin m → Bool) × (Fin 4 → Fin (n - m) → Bool) where
  toFun f := (fun r ↦ (splitQubitsEquiv m n hm (f r)).1, fun r ↦ (splitQubitsEquiv m n hm (f r)).2)
  invFun p r := (splitQubitsEquiv m n hm).symm (p.1 r, p.2 r)
  left_inv f := by ext r; simp
  right_inv p := by ext r <;> simp

private theorem kroneckerPow_submatrix_split4 {m n : ℕ} (hm : m ≤ n)
    (A : Matrix (Fin m → Bool) (Fin m → Bool) ℂ)
    (B : Matrix (Fin (n - m) → Bool) (Fin (n - m) → Bool) ℂ) :
    (kroneckerPow ((A ⊗ₖ B).submatrix (splitQubitsEquiv m n hm)
        (splitQubitsEquiv m n hm)) 4).submatrix
        (splitQubitsEquiv4 hm).symm (splitQubitsEquiv4 hm).symm =
      kroneckerPow A 4 ⊗ₖ kroneckerPow B 4 := by
  ext ⟨xL, xR⟩ ⟨yL, yR⟩
  simp only [submatrix_apply, kroneckerPow_apply, kroneckerMap_apply, splitQubitsEquiv4,
    Equiv.coe_fn_symm_mk, Equiv.apply_symm_apply, Finset.prod_mul_distrib]

private theorem splitQubitsEquiv_fst {m n : ℕ} (hm : m ≤ n) (x : Fin n → Bool) (i : Fin m) :
    (splitQubitsEquiv m n hm x).1 i = x ⟨i.1, lt_of_lt_of_le i.2 hm⟩ := by
  have h := congr_fun ((splitQubitsEquiv m n hm).symm_apply_apply x) ⟨i.1, lt_of_lt_of_le i.2 hm⟩
  rw [splitQubitsEquiv_symm_apply_lt hm _ i.2] at h
  exact h

private theorem splitQubitsEquiv_snd {m n : ℕ} (hm : m ≤ n) (x : Fin n → Bool)
    (j : Fin (n - m)) :
    (splitQubitsEquiv m n hm x).2 j = x ⟨m + j.1, by omega⟩ := by
  have h := congr_fun ((splitQubitsEquiv m n hm).symm_apply_apply x) ⟨m + j.1, by omega⟩
  have hge : m ≤ (⟨m + j.1, by omega⟩ : Fin n).1 := Nat.le_add_right m j.1
  rw [splitQubitsEquiv_symm_apply_ge hm _ hge] at h
  convert h using 2
  ext
  simp

private theorem pauliString_eq_submatrix_split {m n : ℕ} (hm : m ≤ n) (a b : Fin n → Bool) :
    pauliString a b =
      (pauliString (splitQubitsEquiv m n hm a).1 (splitQubitsEquiv m n hm b).1 ⊗ₖ
        pauliString (splitQubitsEquiv m n hm a).2 (splitQubitsEquiv m n hm b).2).submatrix
          (splitQubitsEquiv m n hm) (splitQubitsEquiv m n hm) := by
  let e := splitQubitsEquiv m n hm
  have ha1 : (e a).1 = fun i ↦ a ⟨i.1, by omega⟩ := funext (splitQubitsEquiv_fst hm a)
  have hb1 : (e b).1 = fun i ↦ b ⟨i.1, by omega⟩ := funext (splitQubitsEquiv_fst hm b)
  have ha2 : (e a).2 = fun i ↦ a ⟨m + i.1, by omega⟩ := funext (splitQubitsEquiv_snd hm a)
  have hb2 : (e b).2 = fun i ↦ b ⟨m + i.1, by omega⟩ := funext (splitQubitsEquiv_snd hm b)
  rw [ha1, hb1, ha2, hb2]
  ext x y
  have h := congr_fun (congr_fun (pauliString_submatrix_split hm a b) (e x)) (e y)
  simpa only [e, submatrix_apply, Equiv.symm_apply_apply] using h

theorem cliffordProj_submatrix_split {m n : ℕ} (hm : m ≤ n) :
    (cliffordProj n).submatrix (splitQubitsEquiv4 hm).symm (splitQubitsEquiv4 hm).symm =
      cliffordProj m ⊗ₖ cliffordProj (n - m) := by
  let e := splitQubitsEquiv m n hm
  have h4 : ((4 ^ n : ℂ)⁻¹) = ((4 ^ m : ℂ)⁻¹) * ((4 ^ (n - m) : ℂ)⁻¹) := by
    rw [← mul_inv, ← pow_add, Nat.add_sub_of_le hm]
  rw [cliffordProj, cliffordProj, cliffordProj, smul_kronecker, kronecker_smul, smul_smul, ← h4]
  have hsub_smul : (((4 ^ n : ℂ)⁻¹) • ∑ a : Fin n → Bool, ∑ b : Fin n → Bool,
        kroneckerPow (pauliString a b) 4).submatrix (splitQubitsEquiv4 hm).symm
        (splitQubitsEquiv4 hm).symm =
      ((4 ^ n : ℂ)⁻¹) • ∑ a : Fin n → Bool, ∑ b : Fin n → Bool,
        (kroneckerPow (pauliString a b) 4).submatrix (splitQubitsEquiv4 hm).symm
          (splitQubitsEquiv4 hm).symm := by
    ext p q; simp [Matrix.sum_apply]
  rw [hsub_smul]
  congr 1
  have hterm : ∀ a b : Fin n → Bool,
      (kroneckerPow (pauliString a b) 4).submatrix (splitQubitsEquiv4 hm).symm
          (splitQubitsEquiv4 hm).symm =
        kroneckerPow (pauliString (e a).1 (e b).1) 4 ⊗ₖ
          kroneckerPow (pauliString (e a).2 (e b).2) 4 := by
    intro a b
    rw [pauliString_eq_submatrix_split hm a b, kroneckerPow_submatrix_split4 hm]
  simp_rw [hterm]
  have heq_sum := Fintype.sum_equiv e.symm
    (fun p : (Fin m → Bool) × (Fin (n - m) → Bool) ↦
      ∑ q : (Fin m → Bool) × (Fin (n - m) → Bool),
        kroneckerPow (pauliString p.1 q.1) 4 ⊗ₖ kroneckerPow (pauliString p.2 q.2) 4)
    (fun a : Fin n → Bool ↦
      ∑ b : Fin n → Bool,
        kroneckerPow (pauliString (e a).1 (e b).1) 4 ⊗ₖ
          kroneckerPow (pauliString (e a).2 (e b).2) 4)
    (fun p ↦ Fintype.sum_equiv e.symm
      (fun q : (Fin m → Bool) × (Fin (n - m) → Bool) ↦
        kroneckerPow (pauliString p.1 q.1) 4 ⊗ₖ kroneckerPow (pauliString p.2 q.2) 4)
      (fun b : Fin n → Bool ↦
        kroneckerPow (pauliString (e (e.symm p)).1 (e b).1) 4 ⊗ₖ
          kroneckerPow (pauliString (e (e.symm p)).2 (e b).2) 4)
      (fun q ↦ by simp only [Equiv.apply_symm_apply]))
  rw [← heq_sum]
  simp only [Fintype.sum_prod_type]
  ext ⟨xL, xR⟩ ⟨yL, yR⟩
  have hL : (∑ aL : Fin m → Bool, ∑ aR : Fin (n - m) → Bool, ∑ bL : Fin m → Bool,
      ∑ bR : Fin (n - m) → Bool,
        kroneckerPow (pauliString aL bL) 4 ⊗ₖ kroneckerPow (pauliString aR bR) 4)
      (xL, xR) (yL, yR) =
      ∑ aL : Fin m → Bool, ∑ aR : Fin (n - m) → Bool, ∑ bL : Fin m → Bool,
        ∑ bR : Fin (n - m) → Bool,
          kroneckerPow (pauliString aL bL) 4 xL yL *
            kroneckerPow (pauliString aR bR) 4 xR yR := by
    simp only [Matrix.sum_apply, kroneckerMap_apply]
  have hR : ((∑ aL : Fin m → Bool, ∑ bL : Fin m → Bool, kroneckerPow (pauliString aL bL) 4) ⊗ₖ
      (∑ aR : Fin (n - m) → Bool, ∑ bR : Fin (n - m) → Bool,
        kroneckerPow (pauliString aR bR) 4)) (xL, xR) (yL, yR) =
      ∑ aL : Fin m → Bool, ∑ bL : Fin m → Bool, ∑ aR : Fin (n - m) → Bool,
        ∑ bR : Fin (n - m) → Bool,
          kroneckerPow (pauliString aL bL) 4 xL yL *
            kroneckerPow (pauliString aR bR) 4 xR yR := by
    simp only [kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]
    simp only [Finset.mul_sum]
  rw [hL, hR]
  exact Finset.sum_congr rfl fun aL _ ↦ Finset.sum_comm

/-- The 4-copy operator `V ⊗ I^{⊗3}` acting on the first of 4 tensor replicas (`main.tex:1013`). -/
def firstReplicaOp {ι : Type*} [DecidableEq ι] (V : Matrix ι ι ℂ) :
    Matrix (Fin 4 → ι) (Fin 4 → ι) ℂ :=
  Matrix.of fun x y ↦
    V (x 0) (y 0) * ∏ r ∈ Finset.univ.erase (0 : Fin 4), if x r = y r then 1 else 0

private theorem firstReplicaOp_apply {ι : Type*} [DecidableEq ι] (V : Matrix ι ι ℂ)
    (x y : Fin 4 → ι) :
    firstReplicaOp V x y =
      V (x 0) (y 0) * ∏ r ∈ Finset.univ.erase (0 : Fin 4), if x r = y r then 1 else 0 := rfl

private theorem firstReplicaOp_one {ι : Type*} [DecidableEq ι] :
    firstReplicaOp (1 : Matrix ι ι ℂ) = 1 := by
  ext x y
  rw [firstReplicaOp_apply, Matrix.one_apply, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · simp only [h, ↓reduceIte]
    have hex : ∃ r : Fin 4, x r ≠ y r := by
      by_contra hall; push Not at hall; exact h (funext hall)
    obtain ⟨r, hr⟩ := hex
    by_cases hr0 : r = 0
    · subst hr0; simp [hr]
    · have h0 : ∏ s ∈ Finset.univ.erase (0 : Fin 4), (if x s = y s then (1 : ℂ) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hr0, Finset.mem_univ r⟩) (by simp [hr])
      rw [h0, mul_zero]

private theorem firstReplicaOp_conjTranspose {ι : Type*} [DecidableEq ι] (V : Matrix ι ι ℂ) :
    (firstReplicaOp V)ᴴ = firstReplicaOp Vᴴ := by
  ext x y
  rw [conjTranspose_apply, firstReplicaOp_apply, firstReplicaOp_apply, conjTranspose_apply,
    star_mul', star_prod]
  congr 1
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  by_cases h : x r = y r <;> simp [h, Ne.symm]

private theorem firstReplicaOp_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V W : Matrix ι ι ℂ) :
    firstReplicaOp V * firstReplicaOp W = firstReplicaOp (V * W) := by
  ext x y
  rw [Matrix.mul_apply, firstReplicaOp_apply, Matrix.mul_apply]
  by_cases hrest : ∀ r : Fin 4, r ≠ 0 → x r = y r
  · have hprod1 : ∏ r ∈ Finset.univ.erase (0 : Fin 4), (if x r = y r then (1 : ℂ) else 0) = 1 :=
      Finset.prod_eq_one fun r hr ↦ by simp [hrest r (Finset.ne_of_mem_erase hr)]
    rw [hprod1, mul_one]
    have hsum_sub : ∑ z : Fin 4 → ι, firstReplicaOp V x z * firstReplicaOp W z y =
        ∑ a : ι, V (x 0) a * W a (y 0) := by
      let emb : ι → (Fin 4 → ι) := fun a r ↦ if r = 0 then a else x r
      have hemb_inj : Function.Injective emb := fun a b h ↦ by
        have := congr_fun h 0; simpa [emb] using this
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.image emb Finset.univ))]
      · rw [Finset.sum_image (fun a _ b _ h ↦ hemb_inj h)]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [firstReplicaOp_apply, firstReplicaOp_apply]
        have hp1 : ∏ r ∈ Finset.univ.erase (0 : Fin 4),
            (if x r = emb a r then (1 : ℂ) else 0) = 1 :=
          Finset.prod_eq_one fun r hr ↦ by simp [emb, Finset.ne_of_mem_erase hr]
        have hp2 : ∏ r ∈ Finset.univ.erase (0 : Fin 4),
            (if emb a r = y r then (1 : ℂ) else 0) = 1 :=
          Finset.prod_eq_one fun r hr ↦ by
            simp [emb, Finset.ne_of_mem_erase hr, hrest r (Finset.ne_of_mem_erase hr)]
        rw [hp1, hp2]
        simp [emb]
      · intro z _ hz
        have hne : ∃ r : Fin 4, r ≠ 0 ∧ x r ≠ z r := by
          by_contra hall; push Not at hall
          apply hz
          rw [Finset.mem_image]
          refine ⟨z 0, Finset.mem_univ _, ?_⟩
          ext r; by_cases hr : r = 0
          · subst hr; simp [emb]
          · simp [emb, hr, (hall r hr).symm]
        obtain ⟨r, hr0, hxr⟩ := hne
        rw [firstReplicaOp_apply]
        have hp0 : ∏ s ∈ Finset.univ.erase (0 : Fin 4),
            (if x s = z s then (1 : ℂ) else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hr0, Finset.mem_univ r⟩) (by simp [hxr])
        rw [hp0, mul_zero, zero_mul]
    exact hsum_sub
  · push Not at hrest
    obtain ⟨r, hr0, hxr⟩ := hrest
    have hp0 : ∏ s ∈ Finset.univ.erase (0 : Fin 4), (if x s = y s then (1 : ℂ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hr0, Finset.mem_univ r⟩) (by simp [hxr])
    rw [hp0, mul_zero]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    by_cases hxz : x r = z r
    · have hzy : z r ≠ y r := hxz ▸ hxr
      rw [firstReplicaOp_apply W]
      have h0 : ∏ s ∈ Finset.univ.erase (0 : Fin 4), (if z s = y s then (1 : ℂ) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hr0, Finset.mem_univ r⟩) (by simp [hzy])
      rw [h0, mul_zero, mul_zero]
    · rw [firstReplicaOp_apply V]
      have h0 : ∏ s ∈ Finset.univ.erase (0 : Fin 4), (if x s = z s then (1 : ℂ) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hr0, Finset.mem_univ r⟩) (by simp [hxz])
      rw [h0, mul_zero, zero_mul]

private theorem firstReplicaOp_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix ι ι ℂ} (hV : V ∈ unitaryGroup ι ℂ) :
    firstReplicaOp V ∈ unitaryGroup (Fin 4 → ι) ℂ := by
  have hVV : Vᴴ * V = 1 := (mem_unitaryGroup_iff').mp hV
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, firstReplicaOp_conjTranspose,
    firstReplicaOp_mul, hVV, firstReplicaOp_one]

private theorem adMatrix_kroneckerPow_firstReplicaOp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ) (V : Matrix ι ι ℂ) :
    adMatrix (kroneckerPow U 4) (firstReplicaOp V) = firstReplicaOp (adMatrix U V) := by
  have hUU' : U * Uᴴ = 1 := (mem_unitaryGroup_iff).mp hU
  have hUU : ∀ i j : ι, ∑ k : ι, U i k * star (U j k) = if i = j then 1 else 0 := fun i j ↦ by
    have h := congr_fun (congr_fun hUU' i) j
    simpa only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] using h
  ext x y
  rw [adMatrix_apply, Matrix.mul_apply, firstReplicaOp_apply]
  have hmid : ∀ z : Fin 4 → ι, (kroneckerPow U 4 * firstReplicaOp V) x z =
      (U * V) (x 0) (z 0) * ∏ r ∈ Finset.univ.erase (0 : Fin 4), U (x r) (z r) := by
    intro z
    rw [Matrix.mul_apply]
    let emb : ι → (Fin 4 → ι) := fun a r ↦ if r = 0 then a else z r
    have hemb_inj : Function.Injective emb := fun a b h ↦ by
      have := congr_fun h 0; simpa [emb] using this
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.image emb Finset.univ))]
    · rw [Finset.sum_image (fun a _ b _ h ↦ hemb_inj h), Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [kroneckerPow_apply, firstReplicaOp_apply,
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ (0 : Fin 4))]
      have hp1 : ∏ r ∈ Finset.univ.erase (0 : Fin 4),
          (if emb a r = z r then (1 : ℂ) else 0) = 1 :=
        Finset.prod_eq_one fun r hr ↦ by simp [emb, Finset.ne_of_mem_erase hr]
      have hp2 : ∏ r ∈ Finset.univ.erase (0 : Fin 4), U (x r) (emb a r) =
          ∏ r ∈ Finset.univ.erase (0 : Fin 4), U (x r) (z r) :=
        Finset.prod_congr rfl fun r hr ↦ by simp [emb, Finset.ne_of_mem_erase hr]
      simp only [emb, ↓reduceIte, hp1, hp2, mul_one]
      ring
    · intro w _ hw
      have hne : ∃ r : Fin 4, r ≠ 0 ∧ w r ≠ z r := by
        by_contra hall; push Not at hall
        apply hw; rw [Finset.mem_image]
        refine ⟨w 0, Finset.mem_univ _, ?_⟩
        ext r; by_cases hr : r = 0
        · subst hr; simp [emb]
        · simp [emb, hr, hall r hr]
      obtain ⟨r, hr0, hwr⟩ := hne
      rw [firstReplicaOp_apply]
      have h0 : ∏ s ∈ Finset.univ.erase (0 : Fin 4), (if w s = z s then (1 : ℂ) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hr0, Finset.mem_univ r⟩) (by simp [hwr])
      rw [h0, mul_zero, mul_zero]
  simp_rw [hmid, conjTranspose_kroneckerPow, kroneckerPow_apply, conjTranspose_apply]
  have hsplit : ∀ z : Fin 4 → ι,
      ((U * V) (x 0) (z 0) * ∏ r ∈ Finset.univ.erase (0 : Fin 4), U (x r) (z r)) *
        ∏ r : Fin 4, star (U (y r) (z r)) =
      ∏ r : Fin 4, if r = 0 then (U * V) (x 0) (z r) * star (U (y 0) (z r))
        else U (x r) (z r) * star (U (y r) (z r)) := fun z ↦ by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (0 : Fin 4)),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ (0 : Fin 4))]
    simp only [↓reduceIte]
    have hrest : ∏ r ∈ Finset.univ.erase (0 : Fin 4),
        (if r = 0 then (U * V) (x 0) (z r) * star (U (y 0) (z r))
          else U (x r) (z r) * star (U (y r) (z r))) =
        (∏ r ∈ Finset.univ.erase (0 : Fin 4), U (x r) (z r)) *
          ∏ r ∈ Finset.univ.erase (0 : Fin 4), star (U (y r) (z r)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun r hr ↦ by simp [Finset.ne_of_mem_erase hr]
    rw [hrest]; ring
  simp_rw [hsplit]
  rw [← Fintype.prod_sum (fun (r : Fin 4) (a : ι) ↦
      if r = 0 then (U * V) (x 0) a * star (U (y 0) a) else U (x r) a * star (U (y r) a)),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ (0 : Fin 4))]
  simp only [↓reduceIte]
  congr 1
  · rw [adMatrix_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ ↦ by rw [conjTranspose_apply]
  · refine Finset.prod_congr rfl fun r hr ↦ ?_
    simp only [Finset.ne_of_mem_erase hr, ↓reduceIte, hUU]

private theorem firstReplicaOp_submatrix_split {m n : ℕ} (hm : m ≤ n)
    (A : Matrix (Fin m → Bool) (Fin m → Bool) ℂ)
    (B : Matrix (Fin (n - m) → Bool) (Fin (n - m) → Bool) ℂ) :
    (firstReplicaOp ((A ⊗ₖ B).submatrix (splitQubitsEquiv m n hm)
        (splitQubitsEquiv m n hm))).submatrix
        (splitQubitsEquiv4 hm).symm (splitQubitsEquiv4 hm).symm =
      firstReplicaOp A ⊗ₖ firstReplicaOp B := by
  ext ⟨xL, xR⟩ ⟨yL, yR⟩
  simp only [submatrix_apply, firstReplicaOp_apply, kroneckerMap_apply, splitQubitsEquiv4,
    Equiv.coe_fn_symm_mk, Equiv.apply_symm_apply]
  have hprod : ∏ r ∈ Finset.univ.erase (0 : Fin 4),
      (if (splitQubitsEquiv m n hm).symm (xL r, xR r) =
        (splitQubitsEquiv m n hm).symm (yL r, yR r) then (1 : ℂ) else 0) =
      (∏ r ∈ Finset.univ.erase (0 : Fin 4), if xL r = yL r then (1 : ℂ) else 0) *
        ∏ r ∈ Finset.univ.erase (0 : Fin 4), if xR r = yR r then (1 : ℂ) else 0 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    simp only [(splitQubitsEquiv m n hm).symm.injective.eq_iff, Prod.mk.injEq]
    by_cases h1 : xL r = yL r <;> by_cases h2 : xR r = yR r <;> simp [h1, h2]
  rw [hprod]; ring

/-- **Lightcone POVM element `Π_L = I_{H_L^{⊗4}} ⊗ Q_{\overline{L}}`** (`main.tex:1014`). -/
noncomputable def cliffordLightconeProj {m n : ℕ} (hm : m ≤ n) :
    Matrix (Fin 4 → Fin n → Bool) (Fin 4 → Fin n → Bool) ℂ :=
  ((1 : Matrix (Fin 4 → Fin m → Bool) (Fin 4 → Fin m → Bool) ℂ) ⊗ₖ
    cliffordProj (n - m)).submatrix (splitQubitsEquiv4 hm) (splitQubitsEquiv4 hm)

theorem isOrthogonalProjector_cliffordLightconeProj {m n : ℕ} (hm : m ≤ n) :
    IsOrthogonalProjector (cliffordLightconeProj hm) :=
  ((isOrthogonalProjector_iff.mpr ⟨isHermitian_one, Matrix.one_mul _⟩).kronecker
    (isOrthogonalProjector_cliffordProj (n - m))).submatrix (splitQubitsEquiv4 hm)

/-! ### Anticommuting Pauli absorption (Eq. (25)) and acceptance probability (Eq. (26)) -/

private theorem firstReplicaOp_mul_kroneckerPow_comm {n : ℕ} (a b sX sZ : Fin n → Bool) :
    kroneckerPow (pauliString sX sZ) 4 * firstReplicaOp (pauliString a b) =
      (signVal ((a ⬝ᵥ sZ) ^^ (sX ⬝ᵥ b)) : ℂ) •
        (firstReplicaOp (pauliString a b) * kroneckerPow (pauliString sX sZ) 4) := by
  have hcomm : pauliString sX sZ * pauliString a b =
      (signVal ((a ⬝ᵥ sZ) ^^ (sX ⬝ᵥ b)) : ℂ) • (pauliString a b * pauliString sX sZ) := by
    rw [pauliString_mul_pauliString, pauliString_mul_pauliString, smul_smul, add_comm sX a,
      add_comm sZ b]
    congr 1
    cases a ⬝ᵥ sZ <;> cases sX ⬝ᵥ b <;> simp [signVal_false, signVal_true]
  have hS_unit : pauliString sX sZ ∈ unitaryGroup (Fin n → Bool) ℂ :=
    pauliString_mem_unitaryGroup sX sZ
  have hS_ad : adMatrix (pauliString sX sZ) (pauliString a b) =
      (signVal ((a ⬝ᵥ sZ) ^^ (sX ⬝ᵥ b)) : ℂ) • pauliString a b := by
    rw [adMatrix_apply, hcomm, Matrix.smul_mul, Matrix.mul_assoc, ← star_eq_conjTranspose,
      (mem_unitaryGroup_iff).mp hS_unit, Matrix.mul_one]
  have h1 := adMatrix_kroneckerPow_firstReplicaOp hS_unit (pauliString a b)
  rw [hS_ad] at h1
  have hsmul : firstReplicaOp ((signVal ((a ⬝ᵥ sZ) ^^ (sX ⬝ᵥ b)) : ℂ) • pauliString a b) =
      (signVal ((a ⬝ᵥ sZ) ^^ (sX ⬝ᵥ b)) : ℂ) • firstReplicaOp (pauliString a b) := by
    ext x y; simp [firstReplicaOp_apply]; ring
  rw [hsmul, adMatrix_apply] at h1
  have h2 := congrArg (· * kroneckerPow (pauliString sX sZ) 4) h1
  have hS_inv' : (kroneckerPow (pauliString sX sZ) 4)ᴴ * kroneckerPow (pauliString sX sZ) 4 = 1 :=
    (mem_unitaryGroup_iff').mp (kroneckerPow_mem_unitaryGroup hS_unit 4)
  simpa only [Matrix.mul_assoc, hS_inv', Matrix.mul_one, Matrix.smul_mul] using h2

/-- **Eq. (25) (`main.tex:1038–1046`)**: for any nonidentity Pauli string `P ≠ I`,
`Q (P ⊗ I^{⊗3}) Q = 0`. -/
theorem cliffordProj_mul_firstReplicaOp_pauliString_mul_cliffordProj_eq_zero {n : ℕ}
    {a b : Fin n → Bool} (hne : a ≠ 0 ∨ b ≠ 0) :
    cliffordProj n * firstReplicaOp (pauliString a b) * cliffordProj n = 0 := by
  have hex : ∃ sX sZ : Fin n → Bool, ((a ⬝ᵥ sZ) ^^ (sX ⬝ᵥ b)) = true := by
    rcases hne with ha | hb
    · have hexk : ∃ k : Fin n, a k = true := by
        by_contra h; push Not at h
        apply ha; ext k; have hk := h k; cases h1 : a k <;> simp [h1] at hk ⊢; rfl
      obtain ⟨k, hk⟩ := hexk
      refine ⟨0, Pi.single k true, ?_⟩
      have hd1 : a ⬝ᵥ Pi.single k true = true := by
        simp only [dotProduct]
        rw [Finset.sum_eq_single k (fun m _ hm ↦ by simp [Pi.single_eq_of_ne hm])
          (fun h ↦ (h (Finset.mem_univ _)).elim)]
        simp [hk]; rfl
      have hd2 : (0 : Fin n → Bool) ⬝ᵥ b = false := by
        simp only [dotProduct]
        exact Finset.sum_eq_zero fun m _ ↦ by rfl
      rw [hd1, hd2]; rfl
    · have hexk : ∃ k : Fin n, b k = true := by
        by_contra h; push Not at h
        apply hb; ext k; have hk := h k; cases h1 : b k <;> simp [h1] at hk ⊢; rfl
      obtain ⟨k, hk⟩ := hexk
      refine ⟨Pi.single k true, 0, ?_⟩
      have hd1 : a ⬝ᵥ (0 : Fin n → Bool) = false := by
        simp only [dotProduct]
        exact Finset.sum_eq_zero fun m _ ↦ by cases a m <;> rfl
      have hd2 : Pi.single k true ⬝ᵥ b = true := by
        simp only [dotProduct]
        rw [Finset.sum_eq_single k (fun m _ hm ↦ by simp [Pi.single_eq_of_ne hm])
          (fun h ↦ (h (Finset.mem_univ _)).elim)]
        simp [hk]; rfl
      rw [hd1, hd2]; rfl
  obtain ⟨sX, sZ, hanti⟩ := hex
  have hneg : cliffordProj n * firstReplicaOp (pauliString a b) * cliffordProj n =
      -(cliffordProj n * firstReplicaOp (pauliString a b) * cliffordProj n) := by
    calc
      cliffordProj n * firstReplicaOp (pauliString a b) * cliffordProj n
        = (cliffordProj n * kroneckerPow (pauliString sX sZ) 4) *
            firstReplicaOp (pauliString a b) * cliffordProj n := by
            rw [cliffordProj_mul_kroneckerPow_pauliString]
      _ = cliffordProj n *
            (kroneckerPow (pauliString sX sZ) 4 * firstReplicaOp (pauliString a b)) *
            cliffordProj n := by simp only [Matrix.mul_assoc]
      _ = cliffordProj n *
            (-(firstReplicaOp (pauliString a b) * kroneckerPow (pauliString sX sZ) 4)) *
            cliffordProj n := by
            rw [firstReplicaOp_mul_kroneckerPow_comm, hanti, signVal_true, Complex.ofReal_neg,
              Complex.ofReal_one, neg_one_smul]
      _ = -(cliffordProj n * firstReplicaOp (pauliString a b) *
            (kroneckerPow (pauliString sX sZ) 4 * cliffordProj n)) := by
            simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = -(cliffordProj n * firstReplicaOp (pauliString a b) * cliffordProj n) := by
            rw [kroneckerPow_pauliString_mul_cliffordProj]
  ext i j
  have hij := congr_fun (congr_fun hneg i) j
  rw [Matrix.neg_apply] at hij
  rw [Matrix.zero_apply]
  linear_combination (1 / 2 : ℂ) * hij

private theorem trace_cliffordLightconeProj_adMatrix_pauliString {m n : ℕ} (hm : m ≤ n)
    (a b : Fin n → Bool) :
    ((4 ^ n : ℝ)⁻¹) * (cliffordLightconeProj hm *
        adMatrix (firstReplicaOp (pauliString a b)) (cliffordProj n)).trace.re =
      if (splitQubitsEquiv m n hm a).2 = 0 ∧ (splitQubitsEquiv m n hm b).2 = 0 then 1 else 0 := by
  let e := splitQubitsEquiv m n hm
  let e4 := splitQubitsEquiv4 hm
  have hps : pauliString a b =
      (pauliString (e a).1 (e b).1 ⊗ₖ pauliString (e a).2 (e b).2).submatrix e e :=
    pauliString_eq_submatrix_split hm a b
  have hA_split : (firstReplicaOp (pauliString a b)).submatrix e4.symm e4.symm =
      firstReplicaOp (pauliString (e a).1 (e b).1) ⊗ₖ
        firstReplicaOp (pauliString (e a).2 (e b).2) := by
    rw [hps, firstReplicaOp_submatrix_split hm]
  have htr_eq : (cliffordLightconeProj hm *
        adMatrix (firstReplicaOp (pauliString a b)) (cliffordProj n)).trace =
      (adMatrix (firstReplicaOp (pauliString (e a).1 (e b).1)) (cliffordProj m)).trace *
      (cliffordProj (n - m) *
        adMatrix (firstReplicaOp (pauliString (e a).2 (e b).2)) (cliffordProj (n - m))).trace := by
    have hsub : (cliffordLightconeProj hm *
          adMatrix (firstReplicaOp (pauliString a b)) (cliffordProj n)).submatrix e4.symm e4.symm =
        adMatrix (firstReplicaOp (pauliString (e a).1 (e b).1)) (cliffordProj m) ⊗ₖ
          (cliffordProj (n - m) *
            adMatrix (firstReplicaOp (pauliString (e a).2 (e b).2)) (cliffordProj (n - m))) := by
      rw [← submatrix_mul_equiv _ _ e4.symm e4.symm e4.symm, submatrix_adMatrix e4.symm, hA_split,
        cliffordProj_submatrix_split hm]
      have hPi : (cliffordLightconeProj hm).submatrix e4.symm e4.symm =
          (1 : Matrix (Fin 4 → Fin m → Bool) (Fin 4 → Fin m → Bool) ℂ) ⊗ₖ cliffordProj (n - m) := by
        ext p q; simp [cliffordLightconeProj, e4]
      rw [hPi, adMatrix_apply, conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul,
        ← mul_kronecker_mul, Matrix.one_mul, adMatrix_apply, adMatrix_apply]
    have htr_reind : (cliffordLightconeProj hm *
          adMatrix (firstReplicaOp (pauliString a b)) (cliffordProj n)).trace =
        ((cliffordLightconeProj hm *
          adMatrix (firstReplicaOp (pauliString a b)) (cliffordProj n)).submatrix
            e4.symm e4.symm).trace :=
      (Fintype.sum_equiv e4.symm _ _ fun _ ↦ rfl).symm
    rw [htr_reind, hsub, trace_kronecker]
  rw [htr_eq]
  have htrL : (adMatrix (firstReplicaOp (pauliString (e a).1 (e b).1)) (cliffordProj m)).trace =
      (4 ^ m : ℂ) := by
    rw [trace_adMatrix (firstReplicaOp_mem_unitaryGroup (pauliString_mem_unitaryGroup _ _)),
      trace_cliffordProj]
  rw [htrL]
  change _ = if (e a).2 = 0 ∧ (e b).2 = 0 then 1 else 0
  by_cases hR : (e a).2 = 0 ∧ (e b).2 = 0
  · obtain ⟨haR, hbR⟩ := hR
    simp only [haR, hbR, and_self, ↓reduceIte]
    have hP1 : pauliString (0 : Fin (n - m) → Bool) (0 : Fin (n - m) → Bool) = 1 := by
      simp [pauliString, pauliXPow_zero, pauliZPow_zero]
    rw [hP1, firstReplicaOp_one, adMatrix_one,
      (isOrthogonalProjector_iff.mp (isOrthogonalProjector_cliffordProj (n - m))).2,
      trace_cliffordProj, ← pow_add, Nat.add_sub_of_le hm]
    have h4re : ((4 : ℂ) ^ n).re = (4 : ℝ) ^ n := by
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [h4re, inv_mul_cancel₀ (pow_ne_zero _ (by norm_num))]
  · simp only [hR, ↓reduceIte]
    have hne : (e a).2 ≠ 0 ∨ (e b).2 ≠ 0 := not_and_or.mp hR
    have hzero : (cliffordProj (n - m) *
        adMatrix (firstReplicaOp (pauliString (e a).2 (e b).2))
          (cliffordProj (n - m))).trace = 0 := by
      rw [adMatrix_apply, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        cliffordProj_mul_firstReplicaOp_pauliString_mul_cliffordProj_eq_zero hne, Matrix.zero_mul,
        trace_zero]
    rw [hzero, mul_zero, Complex.zero_re, mul_zero]

private theorem adMatrix_smul_I_pow {ι : Type*} [Fintype ι] (k : ℕ) (A X : Matrix ι ι ℂ) :
    adMatrix ((Complex.I ^ k) • A) X = adMatrix A X := by
  rw [adMatrix_apply, adMatrix_apply, conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, mul_comm (Complex.I ^ k), star_I_pow_mul_self, one_smul]

/-- **Eq. (26) (`main.tex:1051`)**: for `1 ≤ m ≤ n`, the acceptance probability of the lightcone
POVM element `Π_L` on the Clifford-twirled state `Φ_{μ_{Cl_n}}^(4)(Ad_{Z_1 ⊗ I^{⊗3}}(ρ_Q))` equals
`(4^m - 1) / (4^n - 1)`. -/
theorem clifford_acceptance_prob {m n : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ n) :
    let Z1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
      pauliString 0 (Pi.single ⟨0, by omega⟩ true)
    (cliffordLightconeProj hm *
      momentChannel (haarMeasureOn (cliffordGroup n)) 4
        (adMatrix (firstReplicaOp Z1) (rhoQ (cliffordProj n)))).trace.re =
      ((4 : ℝ) ^ m - 1) / ((4 : ℝ) ^ n - 1) := by
  intro Z1
  let e := splitQubitsEquiv m n hm
  let g : cliffordGroup n → (Fin n → Bool) → (Fin n → Bool) → ℝ := fun C a b ↦
    ((4 ^ n : ℝ)⁻¹) * (cliffordLightconeProj hm *
      adMatrix (firstReplicaOp (adMatrix (C : Matrix _ _ ℂ) (pauliString a b)))
        (cliffordProj n)).trace.re
  let p : (Fin n → Bool) → (Fin n → Bool) → ℝ := fun a b ↦
    ∫ C : cliffordGroup n, g C a b ∂(TauCeti.haarProb (cliffordGroup n))
  -- Continuity and integrability of g
  have hint_g : ∀ a b : Fin n → Bool,
      Integrable (fun C : cliffordGroup n ↦ g C a b) (TauCeti.haarProb (cliffordGroup n)) := by
    intro a b
    have hval : Continuous fun C : cliffordGroup n ↦
        (C : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :=
      continuous_subtype_val.comp continuous_subtype_val
    have hAd_cont : ∀ i j, Continuous fun C : cliffordGroup n ↦
        adMatrix (C : Matrix _ _ ℂ) (pauliString a b) i j := by
      intro i j
      simp only [adMatrix_apply, Matrix.mul_apply, conjTranspose_apply]
      refine continuous_finsetSum _ fun x _ ↦ ?_
      refine (continuous_finsetSum _ fun y _ ↦ ?_).mul ?_
      · exact (((continuous_apply y).comp
          ((continuous_apply i : Continuous fun M : Matrix _ _ ℂ ↦ M i).comp hval))).mul
          continuous_const
      · exact continuous_star.comp ((continuous_apply x).comp
          ((continuous_apply j : Continuous fun M : Matrix _ _ ℂ ↦ M j).comp hval))
    have hF_cont : ∀ x y : Fin 4 → Fin n → Bool, Continuous fun C : cliffordGroup n ↦
        firstReplicaOp (adMatrix (C : Matrix _ _ ℂ) (pauliString a b)) x y := fun x y ↦ by
      simp only [firstReplicaOp_apply]
      exact (hAd_cont (x 0) (y 0)).mul continuous_const
    have hAd4_cont : ∀ y x : Fin 4 → Fin n → Bool, Continuous fun C : cliffordGroup n ↦
        adMatrix (firstReplicaOp (adMatrix (C : Matrix _ _ ℂ) (pauliString a b)))
          (cliffordProj n) y x := fun y x ↦ by
      have hbody : ∀ C : cliffordGroup n,
          adMatrix (firstReplicaOp (adMatrix (C : Matrix _ _ ℂ) (pauliString a b)))
            (cliffordProj n) y x =
          ∑ z, (∑ w, firstReplicaOp (adMatrix (C : Matrix _ _ ℂ) (pauliString a b)) y w *
            cliffordProj n w z) *
            star (firstReplicaOp (adMatrix (C : Matrix _ _ ℂ) (pauliString a b)) x z) := fun C ↦ by
        simp only [adMatrix_apply, Matrix.mul_apply, conjTranspose_apply]
      simp_rw [hbody]
      refine continuous_finsetSum _ fun z _ ↦ ?_
      exact (continuous_finsetSum _ fun w _ ↦ (hF_cont y w).mul continuous_const).mul
        (continuous_star.comp (hF_cont x z))
    have hcont : Continuous fun C : cliffordGroup n ↦ g C a b := by
      refine continuous_const.mul ?_
      simp only [trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
      refine continuous_finsetSum _ fun x _ ↦ continuous_finsetSum _ fun y _ ↦
        Complex.continuous_re.comp (continuous_const.mul (hAd4_cont y x))
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  -- Step 1: Identify the LHS with p 0 (Pi.single 0 true)
  have hLHS_eq : (cliffordLightconeProj hm *
        momentChannel (haarMeasureOn (cliffordGroup n)) 4
          (adMatrix (firstReplicaOp Z1) (rhoQ (cliffordProj n)))).trace.re =
      p 0 (Pi.single ⟨0, by omega⟩ true) := by
    have htrQ : (cliffordProj n).trace = (4 ^ n : ℂ) := trace_cliffordProj n
    have hrhoQ : rhoQ (cliffordProj n) = ((4 ^ n : ℂ)⁻¹) • cliffordProj n := by
      rw [rhoQ_eq_smul, htrQ]
    let X := adMatrix (firstReplicaOp Z1) (rhoQ (cliffordProj n))
    have htr_int : (cliffordLightconeProj hm *
          momentChannel (haarMeasureOn (cliffordGroup n)) 4 X).trace =
        ∫ C : cliffordGroup n,
          (cliffordLightconeProj hm *
            adMatrix (kroneckerPow (C : Matrix _ _ ℂ) 4) X).trace
          ∂(TauCeti.haarProb (cliffordGroup n)) := by
      have hmom_entry : ∀ i j, momentChannel (haarMeasureOn (cliffordGroup n)) 4 X i j =
          ∫ C : cliffordGroup n, adMatrix (kroneckerPow (C : Matrix _ _ ℂ) 4) X i j
            ∂(TauCeti.haarProb (cliffordGroup n)) := fun i j ↦ by
        rw [momentChannel_apply, haarMeasureOn_eq_map,
          integral_map continuous_subtype_val.aemeasurable
            (continuous_adMatrix_kroneckerPow_entry 4 X i j).aestronglyMeasurable]
      have hint_entry : ∀ i j, Integrable (fun C : cliffordGroup n ↦
          cliffordLightconeProj hm i j *
            adMatrix (kroneckerPow (C : Matrix _ _ ℂ) 4) X j i)
          (TauCeti.haarProb (cliffordGroup n)) := fun i j ↦ by
        have hc : Continuous fun C : cliffordGroup n ↦
            cliffordLightconeProj hm i j *
              adMatrix (kroneckerPow (C : Matrix _ _ ℂ) 4) X j i :=
          continuous_const.mul
            ((continuous_adMatrix_kroneckerPow_entry 4 X j i).comp continuous_subtype_val)
        exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      simp only [trace, Matrix.diag, Matrix.mul_apply, hmom_entry]
      calc
        ∑ i, ∑ j, cliffordLightconeProj hm i j *
            ∫ C : cliffordGroup n, adMatrix (kroneckerPow (C : Matrix _ _ ℂ) 4) X j i
              ∂(TauCeti.haarProb (cliffordGroup n))
          = ∑ i, ∑ j, ∫ C : cliffordGroup n,
              cliffordLightconeProj hm i j *
                adMatrix (kroneckerPow (C : Matrix _ _ ℂ) 4) X j i
              ∂(TauCeti.haarProb (cliffordGroup n)) := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
              (integral_const_mul _ _).symm
        _ = ∑ i, ∫ C : cliffordGroup n, ∑ j,
              cliffordLightconeProj hm i j *
                adMatrix (kroneckerPow (C : Matrix _ _ ℂ) 4) X j i
              ∂(TauCeti.haarProb (cliffordGroup n)) :=
            Finset.sum_congr rfl fun i _ ↦ (integral_finsetSum _ fun j _ ↦ hint_entry i j).symm
        _ = ∫ C : cliffordGroup n, ∑ i, ∑ j,
              cliffordLightconeProj hm i j *
                adMatrix (kroneckerPow (C : Matrix _ _ ℂ) 4) X j i
              ∂(TauCeti.haarProb (cliffordGroup n)) :=
            (integral_finsetSum _ fun i _ ↦
              integrable_finsetSum _ fun j _ ↦ hint_entry i j).symm
    rw [htr_int]
    have hre_int : (∫ C : cliffordGroup n,
          (cliffordLightconeProj hm * adMatrix (kroneckerPow (C : Matrix _ _ ℂ) 4) X).trace
          ∂(TauCeti.haarProb (cliffordGroup n))).re =
        ∫ C : cliffordGroup n,
          (cliffordLightconeProj hm * adMatrix (kroneckerPow (C : Matrix _ _ ℂ) 4) X).trace.re
          ∂(TauCeti.haarProb (cliffordGroup n)) := by
      have hint : Integrable (fun C : cliffordGroup n ↦
          (cliffordLightconeProj hm * adMatrix (kroneckerPow (C : Matrix _ _ ℂ) 4) X).trace)
          (TauCeti.haarProb (cliffordGroup n)) := by
        have hc : Continuous fun C : cliffordGroup n ↦
            (cliffordLightconeProj hm * adMatrix (kroneckerPow (C : Matrix _ _ ℂ) 4) X).trace := by
          simp only [trace, Matrix.diag, Matrix.mul_apply]
          refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
            continuous_const.mul
              ((continuous_adMatrix_kroneckerPow_entry 4 X j i).comp continuous_subtype_val)
        exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      exact (Complex.reCLM.integral_comp_comm hint).symm
    rw [hre_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun C ↦ ?_)
    dsimp only [g, X]
    have hC_inv : adMatrix (kroneckerPow (C : Matrix _ _ ℂ) 4)
        (adMatrix (firstReplicaOp Z1) (cliffordProj n)) =
        adMatrix (firstReplicaOp (adMatrix (C : Matrix _ _ ℂ) Z1)) (cliffordProj n) := by
      let W := kroneckerPow (C : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) 4
      have hCk := kroneckerPow_mem_unitaryGroup C.1.prop 4
      have hCk_inv : Wᴴ * W = 1 := by
        rw [← star_eq_conjTranspose]
        exact (mem_unitaryGroup_iff').mp hCk
      have hconj : adMatrix W (adMatrix (firstReplicaOp Z1) (cliffordProj n)) =
          adMatrix (adMatrix W (firstReplicaOp Z1)) (adMatrix W (cliffordProj n)) := by
        simp only [adMatrix_apply, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Wᴴ W, hCk_inv, Matrix.one_mul,
          ← Matrix.mul_assoc Wᴴ W, hCk_inv, Matrix.one_mul]
      change adMatrix W (adMatrix (firstReplicaOp Z1) (cliffordProj n)) = _
      rw [hconj, adMatrix_kroneckerPow_firstReplicaOp C.1.prop, adMatrix_kroneckerPow_cliffordProj]
    rw [hrhoQ, map_smul, map_smul, Matrix.mul_smul, trace_smul, smul_eq_mul, hC_inv]
    have h4c : ((4 ^ n : ℂ)⁻¹) = (((4 ^ n : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [h4c, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  -- Step 2: By transitivity + Haar right-invariance, p is constant on all (a, b) ≠ (0, 0)
  have hp_const : ∀ a b : Fin n → Bool, (a ≠ 0 ∨ b ≠ 0) →
      p a b = p 0 (Pi.single ⟨0, by omega⟩ true) := by
    intro a b hne
    obtain ⟨U, k, hU⟩ := cliffordGroup_transitive_pauli (by omega) hne
    dsimp only [p]
    rw [← MeasureTheory.integral_mul_right_eq_self (μ := TauCeti.haarProb (cliffordGroup n)) _ U]
    refine integral_congr_ae (Filter.Eventually.of_forall fun C ↦ ?_)
    dsimp only [g]
    have hmul_coe : (((C * U : cliffordGroup n) : unitaryGroup (Fin n → Bool) ℂ) :
        Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
        (C : Matrix _ _ ℂ) * (U : Matrix _ _ ℂ) := rfl
    have hsmul : firstReplicaOp ((Complex.I ^ k.1) • adMatrix (C : Matrix _ _ ℂ) Z1) =
        (Complex.I ^ k.1) • firstReplicaOp (adMatrix (C : Matrix _ _ ℂ) Z1) := by
      ext x y; simp [firstReplicaOp_apply]; ring
    rw [hmul_coe, adMatrix_mul, hU, map_smul, hsmul, adMatrix_smul_I_pow]
  -- Step 3: For every C ∈ Cl_n, ∑_{(a, b) ≠ (0, 0)} g C a b = 4^m - 1
  let nonId : Finset ((Fin n → Bool) × (Fin n → Bool)) := Finset.univ.erase (0, 0)
  have hsum_C : ∀ C : cliffordGroup n, ∑ ab ∈ nonId, g C ab.1 ab.2 = (4 : ℝ) ^ m - 1 := by
    intro C
    let Cm : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := C
    have hCC : Cmᴴ * Cm = 1 := (mem_unitaryGroup_iff').mp C.1.prop
    have hCmem := mem_cliffordGroup_iff.mp C.prop
    let F : (Fin n → Bool) × (Fin n → Bool) → (Fin n → Bool) × (Fin n → Bool) := fun q ↦
      ((hCmem q.1 q.2).choose, (hCmem q.1 q.2).choose_spec.choose)
    have hF_spec : ∀ q, ∃ k : Fin 4, adMatrix Cm (pauliString q.1 q.2) =
        (Complex.I ^ k.1) • pauliString (F q).1 (F q).2 := fun q ↦
      (hCmem q.1 q.2).choose_spec.choose_spec
    have hF_inj : Function.Injective F := by
      intro x y hxy
      obtain ⟨kx, hkx⟩ := hF_spec x
      obtain ⟨ky, hky⟩ := hF_spec y
      have htr : ((adMatrix Cm (pauliString x.1 x.2))ᴴ * adMatrix Cm (pauliString y.1 y.2)).trace =
          ((pauliString x.1 x.2)ᴴ * pauliString y.1 y.2).trace := by
        simp only [adMatrix_apply, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Cmᴴ Cm, hCC, Matrix.one_mul]
        calc
          (Cm * ((pauliString x.1 x.2)ᴴ * (pauliString y.1 y.2 * Cmᴴ))).trace
            = ((pauliString x.1 x.2)ᴴ * (pauliString y.1 y.2 * Cmᴴ) * Cm).trace :=
              trace_mul_comm _ _
          _ = ((pauliString x.1 x.2)ᴴ * (pauliString y.1 y.2 * (Cmᴴ * Cm))).trace := by
              simp only [Matrix.mul_assoc]
          _ = ((pauliString x.1 x.2)ᴴ * pauliString y.1 y.2).trace := by rw [hCC, Matrix.mul_one]
      rw [hkx, hky, hxy, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, trace_smul,
        trace_smul, smul_eq_mul, smul_eq_mul, trace_pauliString_conjTranspose_mul,
        trace_pauliString_conjTranspose_mul] at htr
      simp only [and_self, ↓reduceIte] at htr
      by_contra hne
      have hnot : ¬ (x.1 = y.1 ∧ x.2 = y.2) := fun ⟨h1, h2⟩ ↦ hne (Prod.ext h1 h2)
      simp only [hnot, ↓reduceIte] at htr
      have hI1 : star ((Complex.I : ℂ) ^ kx.1) ≠ 0 := by
        intro hz; have := star_I_pow_mul_self kx.1; rw [hz, zero_mul] at this
        exact zero_ne_one this
      have hI2 : (Complex.I : ℂ) ^ ky.1 ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
      have h2 : ((2 : ℂ) ^ n) ≠ 0 := pow_ne_zero _ two_ne_zero
      exact mul_ne_zero (mul_ne_zero hI1 hI2) h2 (by linear_combination htr)
    have hF_zero : F (0, 0) = (0, 0) := by
      obtain ⟨k, hk⟩ := hF_spec (0, 0)
      have h1 : pauliString (0 : Fin n → Bool) (0 : Fin n → Bool) = 1 := by
        simp [pauliString, pauliXPow_zero, pauliZPow_zero]
      have hC1 : adMatrix Cm 1 = 1 := by
        rw [adMatrix_apply, Matrix.mul_one, ← star_eq_conjTranspose,
          (mem_unitaryGroup_iff).mp C.1.prop]
      rw [h1, hC1] at hk
      have htr := congrArg Matrix.trace hk
      rw [trace_one, trace_smul, smul_eq_mul, trace_pauliString] at htr
      by_contra hne
      have hnot : ¬ ((F (0, 0)).1 = 0 ∧ (F (0, 0)).2 = 0) := fun ⟨h1, h2⟩ ↦ hne (Prod.ext h1 h2)
      simp only [hnot, ↓reduceIte, mul_zero] at htr
      have hcard : (Fintype.card (Fin n → Bool) : ℂ) = (2 ^ n : ℂ) := by
        simp [Fintype.card_pi, Fintype.card_bool]
      rw [hcard] at htr
      exact pow_ne_zero n (two_ne_zero : (2 : ℂ) ≠ 0) htr
    have hg_F : ∀ q : (Fin n → Bool) × (Fin n → Bool),
        g C q.1 q.2 = if (e (F q).1).2 = 0 ∧ (e (F q).2).2 = 0 then 1 else 0 := by
      intro q
      obtain ⟨k, hk⟩ := hF_spec q
      dsimp only [g]
      have hsmul : firstReplicaOp ((Complex.I ^ k.1) • pauliString (F q).1 (F q).2) =
          (Complex.I ^ k.1) • firstReplicaOp (pauliString (F q).1 (F q).2) := by
        ext x y; simp [firstReplicaOp_apply]; ring
      change ((4 ^ n : ℝ)⁻¹) * (cliffordLightconeProj hm *
          adMatrix (firstReplicaOp (adMatrix Cm (pauliString q.1 q.2)))
            (cliffordProj n)).trace.re = _
      rw [hk, hsmul, adMatrix_smul_I_pow]
      exact trace_cliffordLightconeProj_adMatrix_pauliString hm (F q).1 (F q).2
    have hbij : ∑ ab ∈ nonId, g C ab.1 ab.2 =
        ∑ ab ∈ nonId, (if (e ab.1).2 = 0 ∧ (e ab.2).2 = 0 then (1 : ℝ) else 0) := by
      simp_rw [hg_F]
      refine Finset.sum_bij (fun ab _ ↦ F ab) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro ab hab
        rw [Finset.mem_erase] at hab ⊢
        exact ⟨fun h ↦ hab.1 (hF_inj (h.trans hF_zero.symm)), Finset.mem_univ _⟩
      · intro a₁ _ a₂ _ h; exact hF_inj h
      · intro b hb
        have hF_surj : Function.Surjective F := Finite.injective_iff_surjective.mp hF_inj
        obtain ⟨a, rfl⟩ := hF_surj b
        rw [Finset.mem_erase] at hb
        refine ⟨a, Finset.mem_erase.mpr ⟨fun h ↦ hb.1 (h ▸ hF_zero), Finset.mem_univ _⟩, rfl⟩
    rw [hbij]
    -- Count elements of nonId with (e a).2 = 0 ∧ (e b).2 = 0
    let good : Finset ((Fin n → Bool) × (Fin n → Bool)) :=
      nonId.filter fun ab ↦ (e ab.1).2 = 0 ∧ (e ab.2).2 = 0
    rw [Finset.sum_boole]
    have hgood_eq : good = (Finset.univ.filter fun ab : (Fin n → Bool) × (Fin n → Bool) ↦
        (e ab.1).2 = 0 ∧ (e ab.2).2 = 0).erase (0, 0) := by
      ext ab; simp [good, nonId, and_comm]
    have hzero_mem : ((0 : Fin n → Bool), (0 : Fin n → Bool)) ∈
        Finset.univ.filter fun ab : (Fin n → Bool) × (Fin n → Bool) ↦
          (e ab.1).2 = 0 ∧ (e ab.2).2 = 0 := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have he0 : (e 0).2 = 0 := funext fun k ↦ by rw [splitQubitsEquiv_snd]; rfl
      exact ⟨he0, he0⟩
    have hfilt_card : (Finset.univ.filter fun ab : (Fin n → Bool) × (Fin n → Bool) ↦
        (e ab.1).2 = 0 ∧ (e ab.2).2 = 0).card = 4 ^ m := by
      let emb : (Fin m → Bool) × (Fin m → Bool) → (Fin n → Bool) × (Fin n → Bool) :=
        fun q ↦ (e.symm (q.1, 0), e.symm (q.2, 0))
      have hemb_inj : Function.Injective emb := fun x y h ↦ by
        simp only [emb, Prod.mk.injEq, e.symm.injective.eq_iff] at h
        exact Prod.ext h.1.1 h.2.1
      have himg : Finset.image emb Finset.univ =
          Finset.univ.filter fun ab : (Fin n → Bool) × (Fin n → Bool) ↦
            (e ab.1).2 = 0 ∧ (e ab.2).2 = 0 := by
        ext ⟨a, b⟩
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, emb]
        constructor
        · rintro ⟨⟨aL, bL⟩, h⟩
          simp only [Prod.mk.injEq] at h
          rw [← h.1, ← h.2]; simp
        · rintro ⟨haR, hbR⟩
          refine ⟨((e a).1, (e b).1), ?_⟩
          simp only [Prod.mk.injEq]
          exact ⟨by rw [← haR, Prod.mk.eta, Equiv.symm_apply_apply],
            by rw [← hbR, Prod.mk.eta, Equiv.symm_apply_apply]⟩
      rw [← himg, Finset.card_image_of_injective _ hemb_inj, Finset.card_univ, Fintype.card_prod,
        Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← mul_pow]; norm_num
    change (good.card : ℝ) = (4 : ℝ) ^ m - 1
    rw [hgood_eq, Finset.card_erase_of_mem hzero_mem, hfilt_card,
      Nat.cast_sub (Nat.one_le_pow m 4 (by norm_num))]
    push_cast; rfl
  -- Step 4: Integrate hsum_C and solve for p 0 (Pi.single 0 true)
  have hsum_int : ∑ ab ∈ nonId, p ab.1 ab.2 = (4 : ℝ) ^ m - 1 := by
    have h1 : ∑ ab ∈ nonId, p ab.1 ab.2 =
        ∫ C : cliffordGroup n, ∑ ab ∈ nonId, g C ab.1 ab.2
          ∂(TauCeti.haarProb (cliffordGroup n)) :=
      (integral_finsetSum _ fun ab _ ↦ hint_g ab.1 ab.2).symm
    rw [h1]
    simp_rw [hsum_C]
    simp
  have hsum_const : ∑ ab ∈ nonId, p ab.1 ab.2 =
      ((4 : ℝ) ^ n - 1) * p 0 (Pi.single ⟨0, by omega⟩ true) := by
    have hterm : ∀ ab ∈ nonId, p ab.1 ab.2 = p 0 (Pi.single ⟨0, by omega⟩ true) := fun ab hab ↦ by
      have hne : ab.1 ≠ 0 ∨ ab.2 ≠ 0 := by
        have h0 : ab ≠ (0, 0) := (Finset.mem_erase.mp hab).1
        by_contra hall; push Not at hall
        exact h0 (Prod.ext hall.1 hall.2)
      exact hp_const ab.1 ab.2 hne
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hcard : nonId.card = 4 ^ n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_prod,
        Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← mul_pow]
      norm_num
    rw [hcard, Nat.cast_sub (Nat.one_le_pow n 4 (by norm_num))]
    push_cast; rfl
  rw [hLHS_eq]
  have h4n_gt : (1 : ℝ) < (4 : ℝ) ^ n := by
    calc (1 : ℝ) < (4 : ℝ) ^ (1 : ℕ) := by norm_num
      _ ≤ (4 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
  have hden_ne : (4 : ℝ) ^ n - 1 ≠ 0 := by linarith
  rw [hsum_const] at hsum_int
  exact (eq_div_iff hden_ne).mpr (by linarith)

/-- **Corollary 3 (`eq:cliffbound`, `main.tex:1003–1007`)**: Let `μE` be any probability ensemble of
`n`-qubit unitaries supported on depth-`L` nearest-neighbour 1D circuits. For `L + 1 ≤ n`
(equivalently `0 ≤ L ≤ n - 1`),
`‖Φ_{μE}^(4) - Φ_{μ_{Cl_n}}^(4)‖_◇ ≥ 1 - (4^{L+1} - 1) / (4^n - 1)`. -/
theorem clifford_shallow_design_lower_bound {n L : ℕ} (hL : L + 1 ≤ n)
    (μE : Measure (unitaryGroup (Fin n → Bool) ℂ)) [IsProbabilityMeasure μE]
    (hdepth : ∀ U ∈ μE.support, IsDepthLCircuit n L U) :
    1 - ((4 : ℝ) ^ (L + 1) - 1) / ((4 : ℝ) ^ n - 1) ≤
      diamondNorm (momentChannel μE 4 - momentChannel (haarMeasureOn (cliffordGroup n)) 4) := by
  let m := L + 1
  have hm1 : 1 ≤ m := by omega
  have hm : m ≤ n := hL
  let e := splitQubitsEquiv m n hm
  let e4 := splitQubitsEquiv4 hm
  let j₀ : Fin n := ⟨0, by omega⟩
  let Z1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := pauliString 0 (Pi.single j₀ true)
  have hZ1_unit : Z1 ∈ unitaryGroup (Fin n → Bool) ℂ := pauliString_mem_unitaryGroup _ _
  have hZ1_supp : SupportedOn {j₀} Z1 := by
    have hzero : (0 : Fin n → Bool) = Pi.single j₀ false := by
      ext k; by_cases hk : k = j₀
      · subst hk; simp; rfl
      · simp [hk]
    have h1 : Z1 = pauliString (Pi.single j₀ false) (Pi.single j₀ true) := by rw [← hzero]
    rw [h1]
    exact supportedOn_pauliString_single j₀ false true
  have hQ_proj := isOrthogonalProjector_cliffordProj n
  have hQ_tr_ne : (cliffordProj n).trace ≠ 0 := by
    rw [trace_cliffordProj]; exact pow_ne_zero _ (by norm_num)
  have hQ_ne : cliffordProj n ≠ 0 := fun h ↦ hQ_tr_ne (by rw [h, trace_zero])
  have hQ_inv := isEnsembleInvariant_cliffordProj n
  have hA_unit : firstReplicaOp Z1 ∈ unitaryGroup (Fin 4 → Fin n → Bool) ℂ :=
    firstReplicaOp_mem_unitaryGroup hZ1_unit
  have hPi_proj := isOrthogonalProjector_cliffordLightconeProj hm
  have hPi_le : ∀ U ∈ μE.support,
      adMatrix (adMatrix (kroneckerPow (U : Matrix _ _ ℂ) 4) (firstReplicaOp Z1))
        (cliffordProj n) ≤ cliffordLightconeProj hm := by
    intro U hU
    have hcone : j₀.1 + L < m := by dsimp [j₀, m]; omega
    obtain ⟨U_L, hUL_eq⟩ :=
      exists_kronecker_one_adMatrix_depthLCircuit hm hcone (hdepth U hU) hZ1_supp
    have hAdU_eq : adMatrix (U : Matrix _ _ ℂ) Z1 =
        (U_L ⊗ₖ (1 : Matrix (Fin (n - m) → Bool) (Fin (n - m) → Bool) ℂ)).submatrix e e := by
      ext x y
      have h := congr_fun (congr_fun hUL_eq (e x)) (e y)
      simpa only [e, submatrix_apply, Equiv.symm_apply_apply] using h
    have hAd4_eq : adMatrix (kroneckerPow (U : Matrix _ _ ℂ) 4) (firstReplicaOp Z1) =
        firstReplicaOp (adMatrix (U : Matrix _ _ ℂ) Z1) :=
      adMatrix_kroneckerPow_firstReplicaOp U.prop Z1
    have hprod_eq : cliffordLightconeProj hm *
          adMatrix (firstReplicaOp (adMatrix (U : Matrix _ _ ℂ) Z1)) (cliffordProj n) =
        adMatrix (firstReplicaOp (adMatrix (U : Matrix _ _ ℂ) Z1)) (cliffordProj n) := by
      have hsub : (cliffordLightconeProj hm *
            adMatrix (firstReplicaOp (adMatrix (U : Matrix _ _ ℂ) Z1))
              (cliffordProj n)).submatrix e4.symm e4.symm =
          (adMatrix (firstReplicaOp (adMatrix (U : Matrix _ _ ℂ) Z1))
              (cliffordProj n)).submatrix e4.symm e4.symm := by
        rw [← submatrix_mul_equiv _ _ e4.symm e4.symm e4.symm, submatrix_adMatrix e4.symm,
          cliffordProj_submatrix_split hm, hAdU_eq, firstReplicaOp_submatrix_split hm,
          firstReplicaOp_one]
        have hPi : (cliffordLightconeProj hm).submatrix e4.symm e4.symm =
            (1 : Matrix (Fin 4 → Fin m → Bool) (Fin 4 → Fin m → Bool) ℂ) ⊗ₖ
              cliffordProj (n - m) := by
          ext p q; simp [cliffordLightconeProj, e4]
        rw [hPi, adMatrix_apply, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
          ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, ← mul_kronecker_mul,
          Matrix.one_mul,
          (isOrthogonalProjector_iff.mp (isOrthogonalProjector_cliffordProj (n - m))).2]
      ext x y
      have h := congr_fun (congr_fun hsub (e4 x)) (e4 y)
      simpa only [submatrix_apply, Equiv.symm_apply_apply] using h
    rw [hAd4_eq]
    have hproj_conj : IsOrthogonalProjector
        (adMatrix (firstReplicaOp (adMatrix (U : Matrix _ _ ℂ) Z1)) (cliffordProj n)) :=
      hQ_proj.adMatrix
        (firstReplicaOp_mem_unitaryGroup (adMatrix_mem_unitaryGroup U.prop hZ1_unit))
    exact hproj_conj.le_of_mul_eq hPi_proj hprod_eq
  have h1 := diamondNorm_momentChannel_sub_ge (haarMeasureOn (cliffordGroup n)) μE 4
    hQ_proj hQ_ne hQ_inv hPi_proj hA_unit hPi_le
  rw [clifford_acceptance_prob hm1 hm, diamondNorm_sub_comm] at h1
  exact h1

/-- **Corollary 3 (`main.tex:1008–1009`)**: every depth-`L` ensemble with `L ≤ n - 2` has diamond
distance at least `3 / 4` from the `n`-qubit Clifford 4th moment channel. -/
theorem clifford_shallow_design_three_fourths {n L : ℕ} (hL : L + 2 ≤ n)
    (μE : Measure (unitaryGroup (Fin n → Bool) ℂ)) [IsProbabilityMeasure μE]
    (hdepth : ∀ U ∈ μE.support, IsDepthLCircuit n L U) :
    (3 / 4 : ℝ) ≤
      diamondNorm (momentChannel μE 4 - momentChannel (haarMeasureOn (cliffordGroup n)) 4) := by
  have hbound := clifford_shallow_design_lower_bound (by omega) μE hdepth
  have hpow : (4 : ℝ) * (4 : ℝ) ^ (L + 1) ≤ (4 : ℝ) ^ n := by
    calc (4 : ℝ) * (4 : ℝ) ^ (L + 1) = (4 : ℝ) ^ (L + 2) := (pow_succ' (4 : ℝ) (L + 1)).symm
      _ ≤ (4 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hL
  have h4n_gt : (1 : ℝ) < (4 : ℝ) ^ n := by
    calc (1 : ℝ) < (4 : ℝ) ^ (2 : ℕ) := by norm_num
      _ ≤ (4 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
  have hden_pos : (0 : ℝ) < (4 : ℝ) ^ n - 1 := by linarith
  have hineq : (3 / 4 : ℝ) ≤ 1 - ((4 : ℝ) ^ (L + 1) - 1) / ((4 : ℝ) ^ n - 1) := by
    rw [le_sub_iff_add_le]
    have hdiv : ((4 : ℝ) ^ (L + 1) - 1) / ((4 : ℝ) ^ n - 1) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ hden_pos (by norm_num)]
      linarith
    linarith
  exact hineq.trans hbound

/-- Non-vacuity witness for Corollary 3 (`n = 2`, `L = 0`): the identity Dirac ensemble achieves
diamond distance at least `4 / 5` (hence `≥ 3 / 4`) from the 2-qubit Clifford 4-design. -/
theorem clifford_shallow_design_witness :
    (4 / 5 : ℝ) ≤
      diamondNorm (momentChannel (Measure.dirac (1 : unitaryGroup (Fin 2 → Bool) ℂ)) 4 -
        momentChannel (haarMeasureOn (cliffordGroup 2)) 4) := by
  have hsupp : ∀ U ∈ (Measure.dirac (1 : unitaryGroup (Fin 2 → Bool) ℂ)).support,
      IsDepthLCircuit 2 0 U := by
    intro U hU
    have h1 : U = 1 := by
      by_contra hne
      have hopen : IsOpen ({(1 : unitaryGroup (Fin 2 → Bool) ℂ)}ᶜ) := isOpen_compl_singleton
      have hnhds : ({(1 : unitaryGroup (Fin 2 → Bool) ℂ)}ᶜ) ∈ nhds U := hopen.mem_nhds hne
      have hzero : Measure.dirac (1 : unitaryGroup (Fin 2 → Bool) ℂ) ({1}ᶜ) = 0 := by
        rw [Measure.dirac_apply' _ hopen.measurableSet]
        simp
      exact (Measure.notMem_support_iff_exists.mpr ⟨_, hnhds, hzero⟩) hU
    rw [h1]
    exact isDepthLCircuit_one 2 0
  have h := clifford_shallow_design_lower_bound (n := 2) (L := 0) (by decide)
    (Measure.dirac 1) hsupp
  norm_num at h
  exact h

end Papers.arxiv_2608_13528

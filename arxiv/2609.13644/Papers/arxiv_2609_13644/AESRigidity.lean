module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Zhang, Na Zhang, "Basis Rigidity of
   the AES S-box and Generic Rigidity of Inversion under Affine Transformations",
   arXiv:2609.13644 (v1), https://arxiv.org/abs/2609.13644. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_13644.CoefficientRigidity
public import Mathlib.RingTheory.AdjoinRoot

import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Basis Rigidity of the AES S-box

This module formalizes Section 2.4 (`\label{subsec:aes-basis-rigidity}`) of `arXiv:2609.13644v1`
under standard Lean axioms:

1. **AES finite field and byte encoding**: `\mathbb{F}_{2^8} = \mathbb{F}_2[t]/(t^8 + t^4 + t^3 +
   t + 1)` (`AESField`), irreducibility of the AES polynomial `aesPoly`, the ordered polynomial
   basis `E = (1, t, \ldots, t^7)` (`aesPowerBasis`), and the hexadecimal byte-to-field embedding
   `aesByte : \mathrm{UInt8} \to \mathrm{AESField}`.
2. **AES S-box and linearized polynomial representation**: the invertible `\mathbb{F}_2`-linear
   layer `A_{\mathrm{AES}}` (`aesLinearMap`), the AES S-box `S_{\mathrm{AES}}(x) =
   A_{\mathrm{AES}}(J_8(x)) + \mathrm{0x63}` (`aesSBox`), and verification of the linearized
   polynomial coefficients `(\lambda_0, \ldots, \lambda_7) = (\mathrm{05}, \mathrm{09},
   \mathrm{F9}, \mathrm{25}, \mathrm{F4}, \mathrm{01}, \mathrm{B5}, \mathrm{8F})`.
3. **AES rigidity theorems**: computation of the multiplicative order
   `\mathrm{ord}(\Gamma_{01}) = \mathrm{ord}(\lambda_1^2 / \lambda_0^3) =
   \mathrm{ord}(\mathrm{E7}) = 255`, triviality of `\mathrm{Stab}(A_{\mathrm{AES}} \circ J_8)`
   and basis rigidity of `A_{\mathrm{AES}} \circ J_8` (`\label{thm:aes-linear-rigidity}`,
   Theorem 9), triviality of `\mathrm{Stab}(S_{\mathrm{AES}})` (`\label{cor:aes-rigidity}`,
   Corollary 10), and uniqueness of coordinate realizations `S_{\mathrm{AES},B} =
   S_{\mathrm{AES},B'} \iff B = B'` (Corollary 11).

## Main declarations

* `Papers.arxiv_2609_13644.aesPoly`, `Papers.arxiv_2609_13644.irreducible_aesPoly`: the AES
  modulus polynomial `t^8 + t^4 + t^3 + t + 1 \in \mathbb{F}_2[t]` and its irreducibility proof.
* `Papers.arxiv_2609_13644.AESField`, `Papers.arxiv_2609_13644.aesPowerBasis`,
  `Papers.arxiv_2609_13644.aesByte`: the field `\mathbb{F}_{2^8}`, its ordered polynomial
  basis, and its byte representation.
* `Papers.arxiv_2609_13644.aesLinearMap`, `Papers.arxiv_2609_13644.aesSBox`: the AES linear
  layer `A_{\mathrm{AES}}` and the AES S-box `S_{\mathrm{AES}}`.
* `Papers.arxiv_2609_13644.aesLinearCoeffs`,
  `Papers.arxiv_2609_13644.linearizedCoeffs_aesLinearMap`: the linearized polynomial
  coefficients of `A_{\mathrm{AES}}`.
* `Papers.arxiv_2609_13644.aesCoeffRatio01_eq`,
  `Papers.arxiv_2609_13644.orderOf_aesCoeffRatio01`: verification that `\Gamma_{01} =
  \mathrm{E7}` has multiplicative order `255`.
* `Papers.arxiv_2609_13644.linearStabilizer_aesLinearMap_comp_fieldInv`,
  `Papers.arxiv_2609_13644.isBasisRigid_aesLinearMap_comp_fieldInv`: basis rigidity of
  `A_{\mathrm{AES}} \circ J_8` (`\label{thm:aes-linear-rigidity}`, Theorem 9).
* `Papers.arxiv_2609_13644.linearStabilizer_aesSBox`: triviality of the linear stabilizer of
  `S_{\mathrm{AES}}` (`\label{cor:aes-rigidity}`, Corollary 10).
* `Papers.arxiv_2609_13644.isBasisRigid_aesSBox`,
  `Papers.arxiv_2609_13644.coordRealization_aesSBox_eq_iff`: basis rigidity of the AES S-box
  (Corollary 11).

## Source correspondence

* `main.tex` (`arXiv:2609.13644v1`, Section 2.4):
  * Field & S-box definitions: `aesPoly`, `irreducible_aesPoly`, `AESField`, `aesPowerBasis`,
    `aesByte`, `aesLinearMap`, `aesSBox`, `aesLinearCoeffs`, `linearizedCoeffs_aesLinearMap`
  * `\label{thm:aes-linear-rigidity}` (Theorem 9): `aesCoeffRatio01_eq`,
    `orderOf_aesCoeffRatio01`, `linearStabilizer_aesLinearMap_comp_fieldInv`,
    `isBasisRigid_aesLinearMap_comp_fieldInv`
  * `\label{cor:aes-rigidity}` (Corollary 10): `linearStabilizer_aesSBox`
  * Basis rigidity of `S_{\mathrm{AES}}` (Corollary 11): `isBasisRigid_aesSBox`,
    `coordRealization_aesSBox_eq_iff`
-/

public section

namespace Papers.arxiv_2609_13644

open Module Polynomial

/-! ### 1. The AES Field `\mathbb{F}_{2^8} = \mathbb{F}_2[t]/(t^8 + t^4 + t^3 + t + 1)` -/

section AESFieldDefinition

/-- The AES defining polynomial `t^8 + t^4 + t^3 + t + 1 \in \mathbb{F}_2[t]` (FIPS 197). -/
noncomputable def aesPoly : Polynomial (ZMod 2) :=
  Polynomial.X ^ 8 + Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X + 1

theorem aesPoly_def :
    aesPoly = Polynomial.X ^ 8 + Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X + 1 := by
  unfold aesPoly
  rfl

private lemma poly_sum_coeff {ι R : Type*} [Semiring R] (s : Finset ι)
    (f : ι → Polynomial R) (m : ℕ) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

private abbrev PolyVec (d : ℕ) := Fin d → ZMod 2

private noncomputable def evalPolyVec {d : ℕ} (v : PolyVec d) : Polynomial (ZMod 2) :=
  ∑ k : Fin d, Polynomial.C (v k) * Polynomial.X ^ k.val

private lemma coeff_evalPolyVec {d : ℕ} (v : PolyVec d) (m : ℕ) :
    (evalPolyVec v).coeff m = if h : m < d then v ⟨m, h⟩ else 0 := by
  rw [evalPolyVec, poly_sum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hm : m < d
  · simp only [hm, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨m, hm⟩]
    · simp
    · intro j _ hj
      have hmj : m ≠ j.val := fun h ↦ hj (Fin.ext h.symm)
      simp [hmj]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  · simp only [hm, ↓reduceDIte]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hmj : m ≠ j.val := fun h ↦ hm (h ▸ j.isLt)
    simp [hmj]

private def aesPolyVec : PolyVec 9 :=
  ![1, 1, 0, 1, 1, 0, 0, 0, 1]

private lemma aesPoly_eq_evalPolyVec : aesPoly = evalPolyVec aesPolyVec := by
  ext m
  rw [aesPoly_def, coeff_evalPolyVec]
  simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
  rcases Nat.lt_or_ge m 9 with hm | hm
  · simp only [hm, ↓reduceDIte]
    obtain ⟨idx, hidx⟩ : ∃ idx : Fin 9, idx.val = m := ⟨⟨m, hm⟩, rfl⟩
    subst hidx
    fin_cases idx <;> simp [aesPolyVec]
  · simp only [not_lt.mpr hm, ↓reduceDIte]
    have h0 : m ≠ 0 := by omega
    have h1 : 1 ≠ m := by omega
    have h3 : m ≠ 3 := by omega
    have h4 : m ≠ 4 := by omega
    have h8 : m ≠ 8 := by omega
    simp [h0, h1, h3, h4, h8]

private def polyStepVec {d : ℕ} (c : PolyVec d) (k : Fin 9) (hk : d ≤ k.val)
    (v : PolyVec 9) : PolyVec 9 :=
  let lead := v k
  fun j ↦
    v j +
      (if j = k then lead else 0) +
      (if h : k.val - d ≤ j.val ∧ j.val < k.val then
        lead * c ⟨j.val - (k.val - d), by omega⟩
       else 0)

private lemma polyStepVec_above {d : ℕ} (c : PolyVec d) (k : Fin 9) (hk : d ≤ k.val)
    (v : PolyVec 9) (hv : ∀ j : Fin 9, k.val < j.val → v j = 0)
    (j : Fin 9) (hj : k.val ≤ j.val) :
    polyStepVec c k hk v j = 0 := by
  rw [polyStepVec]
  dsimp only
  rcases eq_or_lt_of_le hj with hjk | hjk
  · have hjeq : j = k := Fin.ext hjk.symm
    subst hjeq
    have hnot : ¬ (j.val - d ≤ j.val ∧ j.val < j.val) := by omega
    simp only [↓reduceIte, hnot, ↓reduceDIte, add_zero]
    generalize v j = x
    fin_cases x <;> decide
  · have hjne : j ≠ k := fun h ↦ Nat.ne_of_gt hjk (congrArg Fin.val h)
    have hnot : ¬ (k.val - d ≤ j.val ∧ j.val < k.val) := by omega
    simp only [hv j hjk, hjne, ↓reduceIte, hnot, ↓reduceDIte]
    decide

private lemma evalPolyVec_polyStepVec_dvd {d : ℕ} (c : PolyVec d) (k : Fin 9) (hk : d ≤ k.val)
    (v : PolyVec 9) :
    (Polynomial.X ^ d + evalPolyVec c) ∣
      (evalPolyVec (polyStepVec c k hk v) - evalPolyVec v) := by
  refine ⟨Polynomial.C (v k) * Polynomial.X ^ (k.val - d), ?_⟩
  ext m
  rw [Polynomial.coeff_sub, coeff_evalPolyVec, coeff_evalPolyVec]
  have hmul_coeff :
      ((Polynomial.X ^ d + evalPolyVec c) *
        (Polynomial.C (v k) * Polynomial.X ^ (k.val - d))).coeff m =
      (if m = k.val then v k else 0) +
        (if h : k.val - d ≤ m ∧ m < k.val then v k * c ⟨m - (k.val - d), by omega⟩ else 0) := by
    rw [add_mul, Polynomial.coeff_add, mul_left_comm (Polynomial.X ^ d), ← pow_add,
      Nat.add_sub_of_le hk, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero]
    congr 1
    rw [mul_comm (evalPolyVec c), mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
    by_cases hle : k.val - d ≤ m
    · simp only [hle, ↓reduceIte, coeff_evalPolyVec]
      by_cases hlt : m < k.val
      · have hsub : m - (k.val - d) < d := by omega
        simp [hlt, hsub]
      · have hsub : ¬ (m - (k.val - d) < d) := by omega
        simp [hlt, hsub]
    · have hnot : ¬ (k.val - d ≤ m ∧ m < k.val) := fun h ↦ hle h.1
      simp [hle]
  rw [hmul_coeff]
  by_cases hm : m < 9
  · simp only [hm, ↓reduceDIte, polyStepVec]
    have heq_iff : (⟨m, hm⟩ : Fin 9) = k ↔ m = k.val := Fin.ext_iff
    by_cases hmk : m = k.val
    · simp [hmk]
    · have hne' : (⟨m, hm⟩ : Fin 9) ≠ k := fun h ↦ hmk (heq_iff.mp h)
      simp only [hne', hmk, ↓reduceIte]
      ring
  · simp only [hm, ↓reduceDIte, sub_self]
    have hmk : m ≠ k.val := by omega
    have hnot : ¬ (k.val - d ≤ m ∧ m < k.val) := by omega
    simp only [hmk, hnot, ↓reduceIte, ↓reduceDIte, add_zero]

private def polyRemAux {d : ℕ} (c : PolyVec d) : ℕ → PolyVec 9 → PolyVec 9
  | 0, v => v
  | k + 1, v =>
    let v' :=
      if h : d ≤ k + 1 ∧ k + 1 < 9 then
        polyStepVec c ⟨k + 1, h.2⟩ h.1 v
      else v
    polyRemAux c k v'

private def polyRemVec {d : ℕ} (c : PolyVec d) : PolyVec 9 :=
  polyRemAux c 8 aesPolyVec

private lemma polyRemAux_above {d : ℕ} (hd : 1 ≤ d) (c : PolyVec d) :
    ∀ (k : ℕ) (_hk : k < 9) (v : PolyVec 9),
      (∀ j : Fin 9, max d (k + 1) ≤ j.val → v j = 0) →
      ∀ j : Fin 9, d ≤ j.val → polyRemAux c k v j = 0
  | 0, _, v, hv, j, hj => by
    rw [polyRemAux]
    exact hv j (by omega)
  | k + 1, hk, v, hv, j, hj => by
    rw [polyRemAux]
    split_ifs with hdk
    · refine polyRemAux_above hd c k (by omega) _ (fun i hi ↦ ?_) j hj
      exact polyStepVec_above c ⟨k + 1, hdk.2⟩ hdk.1 v
        (fun l hl ↦ hv l (by simp only at hl; omega)) i
        (le_trans (le_max_right d (k + 1)) hi)
    · refine polyRemAux_above hd c k (by omega) v (fun i hi ↦ ?_) j hj
      have hlt : k + 1 < d := by omega
      have hmax : max d (k + 1 + 1) ≤ i.val := by
        have h1 : max d (k + 1) = d := max_eq_left (Nat.le_of_lt hlt)
        rw [h1] at hi
        exact max_le hi (Nat.le_trans (Nat.succ_le_of_lt hlt) hi)
      exact hv i hmax

private lemma evalPolyVec_polyRemAux_dvd {d : ℕ} (c : PolyVec d) :
    ∀ (k : ℕ) (v : PolyVec 9),
      (Polynomial.X ^ d + evalPolyVec c) ∣ (evalPolyVec (polyRemAux c k v) - evalPolyVec v)
  | 0, v => by
    rw [polyRemAux, sub_self]
    exact dvd_zero _
  | k + 1, v => by
    rw [polyRemAux]
    split_ifs with hdk
    · have ih := evalPolyVec_polyRemAux_dvd c k (polyStepVec c ⟨k + 1, hdk.2⟩ hdk.1 v)
      have hstep := evalPolyVec_polyStepVec_dvd c ⟨k + 1, hdk.2⟩ hdk.1 v
      have hsum :
          evalPolyVec (polyRemAux c k (polyStepVec c ⟨k + 1, hdk.2⟩ hdk.1 v)) - evalPolyVec v =
            (evalPolyVec (polyRemAux c k (polyStepVec c ⟨k + 1, hdk.2⟩ hdk.1 v)) -
              evalPolyVec (polyStepVec c ⟨k + 1, hdk.2⟩ hdk.1 v)) +
            (evalPolyVec (polyStepVec c ⟨k + 1, hdk.2⟩ hdk.1 v) - evalPolyVec v) := by
        ring
      rw [hsum]
      exact dvd_add ih hstep
    · exact evalPolyVec_polyRemAux_dvd c k v

private lemma polyRemVec_ne_zero_one : ∀ c : PolyVec 1, polyRemVec c ≠ 0 := by
  decide

private lemma polyRemVec_ne_zero_two : ∀ c : PolyVec 2, polyRemVec c ≠ 0 := by
  decide

private lemma polyRemVec_ne_zero_three : ∀ c : PolyVec 3, polyRemVec c ≠ 0 := by
  decide

private lemma polyRemVec_ne_zero_four : ∀ c : PolyVec 4, polyRemVec c ≠ 0 := by
  decide

private lemma eq_evalPolyVec_of_ne_zero {g : Polynomial (ZMod 2)} (hg0 : g ≠ 0) :
    g = Polynomial.X ^ g.natDegree + evalPolyVec (fun k : Fin g.natDegree ↦ g.coeff k.val) := by
  ext m
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, coeff_evalPolyVec]
  rcases lt_trichotomy m g.natDegree with hmd | rfl | hmd
  · have hne : m ≠ g.natDegree := ne_of_lt hmd
    simp [hne, hmd]
  · have hlead : g.coeff g.natDegree = 1 := by
      have hne : g.coeff g.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg0
      generalize g.coeff g.natDegree = x at hne ⊢
      fin_cases x
      · exact False.elim (hne rfl)
      · rfl
    simp [hlead]
  · have hne : m ≠ g.natDegree := ne_of_gt hmd
    have hnot : ¬ (m < g.natDegree) := not_lt.mpr (le_of_lt hmd)
    simp [hne, hnot, Polynomial.coeff_eq_zero_of_natDegree_lt hmd]

/-- `aesPoly` is nonzero. -/
theorem aesPoly_ne_zero : aesPoly ≠ 0 := by
  intro h
  have hc : aesPoly.coeff 0 = (0 : Polynomial (ZMod 2)).coeff 0 := congrArg (fun p ↦ p.coeff 0) h
  rw [aesPoly_eq_evalPolyVec, coeff_evalPolyVec, Polynomial.coeff_zero] at hc
  revert hc
  decide

/-- `aesPoly` has degree `8`. -/
theorem natDegree_aesPoly : aesPoly.natDegree = 8 := by
  rw [aesPoly_eq_evalPolyVec]
  refine le_antisymm ?_ ?_
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm
    have hnot : ¬ (m < 9) := by omega
    simp [coeff_evalPolyVec, hnot]
  · refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [coeff_evalPolyVec]
    decide

/-- `aesPoly` is monic. -/
theorem monic_aesPoly : aesPoly.Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, natDegree_aesPoly, aesPoly_eq_evalPolyVec,
    coeff_evalPolyVec]
  decide

private lemma not_dvd_aesPoly_of_natDegree_le_four {g : Polynomial (ZMod 2)}
    (hg0 : g ≠ 0) (h1 : 1 ≤ g.natDegree) (h4 : g.natDegree ≤ 4) :
    ¬ (g ∣ aesPoly) := by
  intro hdvd
  set d := g.natDegree
  let c : PolyVec d := fun k ↦ g.coeff k.val
  have hg_eq : g = Polynomial.X ^ d + evalPolyVec c := eq_evalPolyVec_of_ne_zero hg0
  have hdvd_rem : g ∣ evalPolyVec (polyRemVec c) - evalPolyVec aesPolyVec := by
    rw [hg_eq]
    exact evalPolyVec_polyRemAux_dvd c 8 aesPolyVec
  rw [← aesPoly_eq_evalPolyVec] at hdvd_rem
  have hdvd_r : g ∣ evalPolyVec (polyRemVec c) := (dvd_sub_left hdvd).mp hdvd_rem
  have hrem_ne : polyRemVec c ≠ 0 := by
    have hcases : ∀ (m : ℕ) (hm1 : 1 ≤ m) (hm4 : m ≤ 4) (v : PolyVec m), polyRemVec v ≠ 0 := by
      intro m hm1 hm4 v
      interval_cases m
      · exact polyRemVec_ne_zero_one v
      · exact polyRemVec_ne_zero_two v
      · exact polyRemVec_ne_zero_three v
      · exact polyRemVec_ne_zero_four v
    exact hcases d h1 h4 c
  have hrem_above : ∀ j : Fin 9, d ≤ j.val → polyRemVec c j = 0 :=
    polyRemAux_above h1 c 8 (by decide) aesPolyVec (fun j hj ↦ by omega)
  have hpoly_ne : evalPolyVec (polyRemVec c) ≠ 0 := by
    intro h0
    apply hrem_ne
    ext j
    have hc := congrArg (fun p ↦ p.coeff j.val) h0
    simp only [coeff_evalPolyVec, j.isLt, ↓reduceDIte, Polynomial.coeff_zero] at hc
    exact hc
  have hdeg_lt : (evalPolyVec (polyRemVec c)).natDegree < d := by
    rcases Nat.eq_zero_or_pos (evalPolyVec (polyRemVec c)).natDegree with h0 | hpos
    · rw [h0]
      exact h1
    · have hcoeff_ne :
          (evalPolyVec (polyRemVec c)).coeff (evalPolyVec (polyRemVec c)).natDegree ≠ 0 :=
        Polynomial.leadingCoeff_ne_zero.mpr hpoly_ne
      rw [coeff_evalPolyVec] at hcoeff_ne
      by_contra hge
      by_cases h9 : (evalPolyVec (polyRemVec c)).natDegree < 9
      · simp only [h9, ↓reduceDIte] at hcoeff_ne
        exact hcoeff_ne (hrem_above _ (not_lt.mp hge))
      · simp only [h9, ↓reduceDIte] at hcoeff_ne
        exact hcoeff_ne rfl
  have hdeg_le : d ≤ (evalPolyVec (polyRemVec c)).natDegree :=
    Polynomial.natDegree_le_of_dvd hdvd_r hpoly_ne
  omega

/-- Irreducibility of the AES polynomial `t^8 + t^4 + t^3 + t + 1` over `\mathbb{F}_2`. -/
theorem irreducible_aesPoly : Irreducible aesPoly := by
  rw [irreducible_iff]
  refine ⟨?_, ?_⟩
  · intro hu
    have hdeg : aesPoly.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [natDegree_aesPoly] at hdeg
    exact absurd hdeg (by decide)
  · intro p q hpq
    have hp0 : p ≠ 0 := by
      rintro rfl
      rw [zero_mul] at hpq
      exact aesPoly_ne_zero hpq
    have hq0 : q ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hpq
      exact aesPoly_ne_zero hpq
    have hdeg_sum : p.natDegree + q.natDegree = 8 := by
      rw [← Polynomial.natDegree_mul hp0 hq0, ← hpq, natDegree_aesPoly]
    by_cases hpdeg : p.natDegree = 0
    · left
      have hlc : p.coeff 0 = 1 := by
        have hne : p.coeff 0 ≠ 0 := by
          rw [← hpdeg]
          exact Polynomial.leadingCoeff_ne_zero.mpr hp0
        generalize p.coeff 0 = x at hne ⊢
        fin_cases x
        · exact False.elim (hne rfl)
        · rfl
      have hp1 : p = 1 := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hpdeg, hlc, map_one]
      rw [hp1]
      exact isUnit_one
    · by_cases hqdeg : q.natDegree = 0
      · right
        have hlc : q.coeff 0 = 1 := by
          have hne : q.coeff 0 ≠ 0 := by
            rw [← hqdeg]
            exact Polynomial.leadingCoeff_ne_zero.mpr hq0
          generalize q.coeff 0 = x at hne ⊢
          fin_cases x
          · exact False.elim (hne rfl)
          · rfl
        have hq1 : q = 1 := by
          rw [Polynomial.eq_C_of_natDegree_eq_zero hqdeg, hlc, map_one]
        rw [hq1]
        exact isUnit_one
      · exfalso
        have hp_le_or_hq_le : p.natDegree ≤ 4 ∨ q.natDegree ≤ 4 := by omega
        rcases hp_le_or_hq_le with hp4 | hq4
        · exact not_dvd_aesPoly_of_natDegree_le_four hp0 (Nat.pos_of_ne_zero hpdeg) hp4
            ⟨q, hpq⟩
        · exact not_dvd_aesPoly_of_natDegree_le_four hq0 (Nat.pos_of_ne_zero hqdeg) hq4
            ⟨p, hpq.trans (mul_comm p q)⟩

/-- Irreducibility instance for `aesPoly` equipping `AdjoinRoot aesPoly` with a `Field`
structure. -/
instance instFactIrreducibleAesPoly : Fact (Irreducible aesPoly) :=
  ⟨irreducible_aesPoly⟩

/-- The finite field `\mathbb{F}_{2^8} = \mathbb{F}_2[t]/(t^8 + t^4 + t^3 + t + 1)` used in the
AES S-box specification (`arXiv:2609.13644v1`, Section 2.4). -/
abbrev AESField : Type :=
  AdjoinRoot aesPoly

/-- `AESField` has characteristic `2`. -/
instance instCharPAESField : CharP AESField 2 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 2) AESField).injective 2

/-- Ordered `\mathbb{F}_2`-polynomial basis `E = (1, t, t^2, \ldots, t^7)` of `AESField`, where
`t = \mathrm{AdjoinRoot.root}\ \mathrm{aesPoly}`. -/
noncomputable def aesPowerBasis : Module.Basis (Fin 8) (ZMod 2) AESField :=
  (AdjoinRoot.powerBasis aesPoly_ne_zero).basis.reindex
    (finCongr ((AdjoinRoot.powerBasis_dim aesPoly_ne_zero).trans natDegree_aesPoly))

@[simp]
theorem aesPowerBasis_apply (i : Fin 8) :
    aesPowerBasis i = (AdjoinRoot.root aesPoly) ^ i.val := by
  simp [aesPowerBasis, AdjoinRoot.powerBasis_gen]

/-- `AESField` is a finite field of cardinality `2^8 = 256`. -/
instance instFiniteAESField : Finite AESField :=
  Finite.of_equiv (Fin 8 → ZMod 2) aesPowerBasis.equivFun.symm.toEquiv

/-- `AESField` has dimension `8` over `\mathbb{F}_2`. -/
theorem finrank_aesField : Module.finrank (ZMod 2) AESField = 8 := by
  rw [Module.finrank_eq_card_basis aesPowerBasis, Fintype.card_fin]

end AESFieldDefinition

/-! ### 2. Byte Encoding, Finite-Field Vector Arithmetic, AES Linear Layer, and AES S-box -/

section AESOperations

@[ext]
private structure ByteVec where
  b0 : ZMod 2
  b1 : ZMod 2
  b2 : ZMod 2
  b3 : ZMod 2
  b4 : ZMod 2
  b5 : ZMod 2
  b6 : ZMod 2
  b7 : ZMod 2
  deriving DecidableEq

private noncomputable def evalVec (v : ByteVec) : AESField :=
  v.b0 • aesPowerBasis 0 + v.b1 • aesPowerBasis 1 + v.b2 • aesPowerBasis 2 +
    v.b3 • aesPowerBasis 3 + v.b4 • aesPowerBasis 4 + v.b5 • aesPowerBasis 5 +
    v.b6 • aesPowerBasis 6 + v.b7 • aesPowerBasis 7

private def vecZero : ByteVec :=
  ⟨0, 0, 0, 0, 0, 0, 0, 0⟩

private def vecOne : ByteVec :=
  ⟨1, 0, 0, 0, 0, 0, 0, 0⟩

private def vecAdd (v w : ByteVec) : ByteVec :=
  ⟨v.b0 + w.b0, v.b1 + w.b1, v.b2 + w.b2, v.b3 + w.b3,
   v.b4 + w.b4, v.b5 + w.b5, v.b6 + w.b6, v.b7 + w.b7⟩

private def vecXtime (v : ByteVec) : ByteVec :=
  ⟨v.b7, v.b0 + v.b7, v.b1, v.b2 + v.b7, v.b3 + v.b7, v.b4, v.b5, v.b6⟩

private lemma evalVec_vecZero : evalVec vecZero = 0 := by
  simp [evalVec, vecZero]

private lemma evalVec_vecOne : evalVec vecOne = 1 := by
  simp [evalVec, vecOne]

private lemma evalVec_vecAdd (v w : ByteVec) :
    evalVec (vecAdd v w) = evalVec v + evalVec w := by
  simp only [evalVec, vecAdd, add_smul]
  abel

private lemma root_pow_eight :
    (AdjoinRoot.root aesPoly) ^ 8 =
      (AdjoinRoot.root aesPoly) ^ 4 + (AdjoinRoot.root aesPoly) ^ 3 +
        AdjoinRoot.root aesPoly + 1 := by
  have haeval :
      Polynomial.aeval (AdjoinRoot.root aesPoly)
        (Polynomial.X ^ 8 + Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X + 1 :
          Polynomial (ZMod 2)) = 0 := by
    rw [← aesPoly_def]
    exact (AdjoinRoot.aeval_eq aesPoly).trans AdjoinRoot.mk_self
  simp only [map_add, map_pow, Polynomial.aeval_X, map_one] at haeval
  have hsum := CharTwo.add_eq_zero.mp (by simpa [add_assoc] using haeval)
  simpa [add_assoc] using hsum

private lemma evalVec_vecXtime (v : ByteVec) :
    evalVec (vecXtime v) = AdjoinRoot.root aesPoly * evalVec v := by
  simp only [evalVec, vecXtime, aesPowerBasis_apply]
  change
    v.b7 • (AdjoinRoot.root aesPoly) ^ 0 +
      (v.b0 + v.b7) • (AdjoinRoot.root aesPoly) ^ 1 +
      v.b1 • (AdjoinRoot.root aesPoly) ^ 2 +
      (v.b2 + v.b7) • (AdjoinRoot.root aesPoly) ^ 3 +
      (v.b3 + v.b7) • (AdjoinRoot.root aesPoly) ^ 4 +
      v.b4 • (AdjoinRoot.root aesPoly) ^ 5 +
      v.b5 • (AdjoinRoot.root aesPoly) ^ 6 +
      v.b6 • (AdjoinRoot.root aesPoly) ^ 7 =
    AdjoinRoot.root aesPoly *
      (v.b0 • (AdjoinRoot.root aesPoly) ^ 0 +
        v.b1 • (AdjoinRoot.root aesPoly) ^ 1 +
        v.b2 • (AdjoinRoot.root aesPoly) ^ 2 +
        v.b3 • (AdjoinRoot.root aesPoly) ^ 3 +
        v.b4 • (AdjoinRoot.root aesPoly) ^ 4 +
        v.b5 • (AdjoinRoot.root aesPoly) ^ 5 +
        v.b6 • (AdjoinRoot.root aesPoly) ^ 6 +
        v.b7 • (AdjoinRoot.root aesPoly) ^ 7)
  simp only [pow_zero, pow_one, mul_one, mul_add, Algebra.mul_smul_comm]
  have hp2 : AdjoinRoot.root aesPoly * AdjoinRoot.root aesPoly =
      AdjoinRoot.root aesPoly ^ 2 := by ring
  have hp3 : AdjoinRoot.root aesPoly * AdjoinRoot.root aesPoly ^ 2 =
      AdjoinRoot.root aesPoly ^ 3 := by ring
  have hp4 : AdjoinRoot.root aesPoly * AdjoinRoot.root aesPoly ^ 3 =
      AdjoinRoot.root aesPoly ^ 4 := by ring
  have hp5 : AdjoinRoot.root aesPoly * AdjoinRoot.root aesPoly ^ 4 =
      AdjoinRoot.root aesPoly ^ 5 := by ring
  have hp6 : AdjoinRoot.root aesPoly * AdjoinRoot.root aesPoly ^ 5 =
      AdjoinRoot.root aesPoly ^ 6 := by ring
  have hp7 : AdjoinRoot.root aesPoly * AdjoinRoot.root aesPoly ^ 6 =
      AdjoinRoot.root aesPoly ^ 7 := by ring
  have hp8 : AdjoinRoot.root aesPoly * AdjoinRoot.root aesPoly ^ 7 =
      AdjoinRoot.root aesPoly ^ 4 + AdjoinRoot.root aesPoly ^ 3 +
        AdjoinRoot.root aesPoly + 1 := by
    calc
      AdjoinRoot.root aesPoly * AdjoinRoot.root aesPoly ^ 7 =
          AdjoinRoot.root aesPoly ^ 8 := by ring
      _ = AdjoinRoot.root aesPoly ^ 4 + AdjoinRoot.root aesPoly ^ 3 +
            AdjoinRoot.root aesPoly + 1 := root_pow_eight
  rw [hp2, hp3, hp4, hp5, hp6, hp7, hp8]
  simp only [add_smul, smul_add]
  abel

private def vecMulStep (acc cur : ByteVec) (c : ZMod 2) : ByteVec :=
  if c = 1 then vecAdd acc cur else acc

private def vecMul (v w : ByteVec) : ByteVec :=
  let s0 := vecMulStep vecZero v w.b0
  let v1 := vecXtime v
  let s1 := vecMulStep s0 v1 w.b1
  let v2 := vecXtime v1
  let s2 := vecMulStep s1 v2 w.b2
  let v3 := vecXtime v2
  let s3 := vecMulStep s2 v3 w.b3
  let v4 := vecXtime v3
  let s4 := vecMulStep s3 v4 w.b4
  let v5 := vecXtime v4
  let s5 := vecMulStep s4 v5 w.b5
  let v6 := vecXtime v5
  let s6 := vecMulStep s5 v6 w.b6
  let v7 := vecXtime v6
  vecMulStep s6 v7 w.b7

private lemma evalVec_vecMulStep (acc cur : ByteVec) (c : ZMod 2) :
    evalVec (vecMulStep acc cur c) = evalVec acc + c • evalVec cur := by
  rw [vecMulStep]
  split_ifs with hc
  · subst hc
    simp [evalVec_vecAdd]
  · have hc0 : c = 0 := by
      fin_cases c
      · rfl
      · exact False.elim (hc rfl)
    subst hc0
    simp

private lemma evalVec_vecMul (v w : ByteVec) :
    evalVec (vecMul v w) = evalVec v * evalVec w := by
  dsimp only [vecMul]
  simp only [evalVec_vecMulStep, evalVec_vecZero, zero_add, evalVec_vecXtime]
  conv_rhs =>
    arg 2
    rw [evalVec]
  rw [mul_add, mul_add, mul_add, mul_add, mul_add, mul_add, mul_add]
  simp only [aesPowerBasis_apply]
  change
    w.b0 • evalVec v +
      w.b1 • (AdjoinRoot.root aesPoly * evalVec v) +
      w.b2 • (AdjoinRoot.root aesPoly * (AdjoinRoot.root aesPoly * evalVec v)) +
      w.b3 • (AdjoinRoot.root aesPoly *
        (AdjoinRoot.root aesPoly * (AdjoinRoot.root aesPoly * evalVec v))) +
      w.b4 • (AdjoinRoot.root aesPoly * (AdjoinRoot.root aesPoly *
        (AdjoinRoot.root aesPoly * (AdjoinRoot.root aesPoly * evalVec v)))) +
      w.b5 • (AdjoinRoot.root aesPoly * (AdjoinRoot.root aesPoly * (AdjoinRoot.root aesPoly *
        (AdjoinRoot.root aesPoly * (AdjoinRoot.root aesPoly * evalVec v))))) +
      w.b6 • (AdjoinRoot.root aesPoly * (AdjoinRoot.root aesPoly * (AdjoinRoot.root aesPoly *
        (AdjoinRoot.root aesPoly * (AdjoinRoot.root aesPoly *
          (AdjoinRoot.root aesPoly * evalVec v)))))) +
      w.b7 • (AdjoinRoot.root aesPoly * (AdjoinRoot.root aesPoly * (AdjoinRoot.root aesPoly *
        (AdjoinRoot.root aesPoly * (AdjoinRoot.root aesPoly * (AdjoinRoot.root aesPoly *
          (AdjoinRoot.root aesPoly * evalVec v))))))) =
    evalVec v * (w.b0 • (AdjoinRoot.root aesPoly) ^ 0) +
      evalVec v * (w.b1 • (AdjoinRoot.root aesPoly) ^ 1) +
      evalVec v * (w.b2 • (AdjoinRoot.root aesPoly) ^ 2) +
      evalVec v * (w.b3 • (AdjoinRoot.root aesPoly) ^ 3) +
      evalVec v * (w.b4 • (AdjoinRoot.root aesPoly) ^ 4) +
      evalVec v * (w.b5 • (AdjoinRoot.root aesPoly) ^ 5) +
      evalVec v * (w.b6 • (AdjoinRoot.root aesPoly) ^ 6) +
      evalVec v * (w.b7 • (AdjoinRoot.root aesPoly) ^ 7)
  simp only [pow_zero, pow_one, mul_one, Algebra.mul_smul_comm]
  have h2 : AdjoinRoot.root aesPoly * (AdjoinRoot.root aesPoly * evalVec v) =
      evalVec v * AdjoinRoot.root aesPoly ^ 2 := by ring
  have h3 : AdjoinRoot.root aesPoly *
      (AdjoinRoot.root aesPoly * (AdjoinRoot.root aesPoly * evalVec v)) =
      evalVec v * AdjoinRoot.root aesPoly ^ 3 := by ring
  have h4 : AdjoinRoot.root aesPoly * (AdjoinRoot.root aesPoly *
      (AdjoinRoot.root aesPoly * (AdjoinRoot.root aesPoly * evalVec v))) =
      evalVec v * AdjoinRoot.root aesPoly ^ 4 := by ring
  have h5 : AdjoinRoot.root aesPoly * (AdjoinRoot.root aesPoly * (AdjoinRoot.root aesPoly *
      (AdjoinRoot.root aesPoly * (AdjoinRoot.root aesPoly * evalVec v)))) =
      evalVec v * AdjoinRoot.root aesPoly ^ 5 := by ring
  have h6 : AdjoinRoot.root aesPoly * (AdjoinRoot.root aesPoly * (AdjoinRoot.root aesPoly *
      (AdjoinRoot.root aesPoly * (AdjoinRoot.root aesPoly *
        (AdjoinRoot.root aesPoly * evalVec v))))) =
      evalVec v * AdjoinRoot.root aesPoly ^ 6 := by ring
  have h7 : AdjoinRoot.root aesPoly * (AdjoinRoot.root aesPoly * (AdjoinRoot.root aesPoly *
      (AdjoinRoot.root aesPoly * (AdjoinRoot.root aesPoly * (AdjoinRoot.root aesPoly *
        (AdjoinRoot.root aesPoly * evalVec v)))))) =
      evalVec v * AdjoinRoot.root aesPoly ^ 7 := by ring
  rw [h7, h6, h5, h4, h3, h2, mul_comm (AdjoinRoot.root aesPoly) (evalVec v)]

private def vecPowAux : ℕ → ByteVec → ℕ → ByteVec
  | 0, _, _ => vecOne
  | fuel + 1, v, n =>
    if n == 0 then vecOne
    else
      let half := vecPowAux fuel v (n / 2)
      let sq := vecMul half half
      if n % 2 == 0 then sq else vecMul v sq

private def vecPow (v : ByteVec) (n : ℕ) : ByteVec :=
  vecPowAux 9 v n

private lemma evalVec_vecPowAux :
    ∀ (fuel : ℕ) (v : ByteVec) (n : ℕ), n < 2 ^ fuel →
      evalVec (vecPowAux fuel v n) = (evalVec v) ^ n
  | 0, v, n, hn => by
    have hn0 : n = 0 := by omega
    subst hn0
    rw [vecPowAux, evalVec_vecOne, pow_zero]
  | fuel + 1, v, n, hn => by
    rw [vecPowAux]
    by_cases hn0 : n = 0
    · subst hn0
      simp [evalVec_vecOne]
    · have hbeq0 : (n == 0) = false := beq_eq_false_iff_ne.mpr hn0
      have hhalf_lt : n / 2 < 2 ^ fuel := by
        have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ', Nat.mul_comm]
        omega
      by_cases hev : n % 2 = 0
      · have hbeq2 : (n % 2 == 0) = true := beq_iff_eq.mpr hev
        simp only [hbeq0, Bool.false_eq_true, ↓reduceIte, hbeq2, evalVec_vecMul,
          evalVec_vecPowAux fuel v (n / 2) hhalf_lt, ← pow_add]
        congr 1
        omega
      · have hbeq2 : (n % 2 == 0) = false := beq_eq_false_iff_ne.mpr hev
        simp only [hbeq0, hbeq2, Bool.false_eq_true, ↓reduceIte, evalVec_vecMul,
          evalVec_vecPowAux fuel v (n / 2) hhalf_lt, ← pow_succ', ← pow_add]
        congr 1
        omega

private lemma evalVec_vecPow (v : ByteVec) (n : ℕ) (hn : n < 512) :
    evalVec (vecPow v n) = (evalVec v) ^ n :=
  evalVec_vecPowAux 9 v n hn

private lemma evalVec_injective : Function.Injective evalVec := by
  intro v w hvw
  have h0 := congrArg (fun x ↦ aesPowerBasis.repr x 0) hvw
  have h1 := congrArg (fun x ↦ aesPowerBasis.repr x 1) hvw
  have h2 := congrArg (fun x ↦ aesPowerBasis.repr x 2) hvw
  have h3 := congrArg (fun x ↦ aesPowerBasis.repr x 3) hvw
  have h4 := congrArg (fun x ↦ aesPowerBasis.repr x 4) hvw
  have h5 := congrArg (fun x ↦ aesPowerBasis.repr x 5) hvw
  have h6 := congrArg (fun x ↦ aesPowerBasis.repr x 6) hvw
  have h7 := congrArg (fun x ↦ aesPowerBasis.repr x 7) hvw
  simp only [evalVec, map_add, map_smul, Basis.repr_self, Finsupp.coe_add, Pi.add_apply,
    Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_apply] at h0 h1 h2 h3 h4 h5 h6 h7
  norm_num at h0 h1 h2 h3 h4 h5 h6 h7
  ext <;> assumption

/-- Identification of an `8`-bit byte `\sum_{i=0}^7 b_i 2^i` with the field element
`\sum_{i=0}^7 b_i t^i \in \mathrm{AESField}`. -/
noncomputable def aesByte (b : UInt8) : AESField :=
  ∑ i : Fin 8, (if b.toNat.testBit i.val then (1 : ZMod 2) else 0) • aesPowerBasis i

theorem aesByte_def (b : UInt8) :
    aesByte b =
      ∑ i : Fin 8, (if b.toNat.testBit i.val then (1 : ZMod 2) else 0) • aesPowerBasis i := by
  unfold aesByte
  rfl

private lemma aesByte_eq_evalVec_of_eq (b : UInt8) (v : ByteVec)
    (h0 : (if b.toNat.testBit 0 then (1 : ZMod 2) else 0) = v.b0)
    (h1 : (if b.toNat.testBit 1 then (1 : ZMod 2) else 0) = v.b1)
    (h2 : (if b.toNat.testBit 2 then (1 : ZMod 2) else 0) = v.b2)
    (h3 : (if b.toNat.testBit 3 then (1 : ZMod 2) else 0) = v.b3)
    (h4 : (if b.toNat.testBit 4 then (1 : ZMod 2) else 0) = v.b4)
    (h5 : (if b.toNat.testBit 5 then (1 : ZMod 2) else 0) = v.b5)
    (h6 : (if b.toNat.testBit 6 then (1 : ZMod 2) else 0) = v.b6)
    (h7 : (if b.toNat.testBit 7 then (1 : ZMod 2) else 0) = v.b7) :
    aesByte b = evalVec v := by
  rw [aesByte_def, evalVec, Fin.sum_univ_eight]
  change
    (if b.toNat.testBit 0 then (1 : ZMod 2) else 0) • aesPowerBasis 0 +
      (if b.toNat.testBit 1 then (1 : ZMod 2) else 0) • aesPowerBasis 1 +
      (if b.toNat.testBit 2 then (1 : ZMod 2) else 0) • aesPowerBasis 2 +
      (if b.toNat.testBit 3 then (1 : ZMod 2) else 0) • aesPowerBasis 3 +
      (if b.toNat.testBit 4 then (1 : ZMod 2) else 0) • aesPowerBasis 4 +
      (if b.toNat.testBit 5 then (1 : ZMod 2) else 0) • aesPowerBasis 5 +
      (if b.toNat.testBit 6 then (1 : ZMod 2) else 0) • aesPowerBasis 6 +
      (if b.toNat.testBit 7 then (1 : ZMod 2) else 0) • aesPowerBasis 7 =
    v.b0 • aesPowerBasis 0 + v.b1 • aesPowerBasis 1 + v.b2 • aesPowerBasis 2 +
      v.b3 • aesPowerBasis 3 + v.b4 • aesPowerBasis 4 + v.b5 • aesPowerBasis 5 +
      v.b6 • aesPowerBasis 6 + v.b7 • aesPowerBasis 7
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

private def vec05 : ByteVec := ⟨1, 0, 1, 0, 0, 0, 0, 0⟩
private def vec09 : ByteVec := ⟨1, 0, 0, 1, 0, 0, 0, 0⟩
private def vecF9 : ByteVec := ⟨1, 0, 0, 1, 1, 1, 1, 1⟩
private def vec25 : ByteVec := ⟨1, 0, 1, 0, 0, 1, 0, 0⟩
private def vecF4 : ByteVec := ⟨0, 0, 1, 0, 1, 1, 1, 1⟩
private def vecB5 : ByteVec := ⟨1, 0, 1, 0, 1, 1, 0, 1⟩
private def vec8F : ByteVec := ⟨1, 1, 1, 1, 0, 0, 0, 1⟩
private def vecE7 : ByteVec := ⟨1, 1, 1, 0, 0, 1, 1, 1⟩
private def vec35 : ByteVec := ⟨1, 0, 1, 0, 1, 1, 0, 0⟩
private def vec50 : ByteVec := ⟨0, 0, 0, 0, 1, 0, 1, 0⟩
private def vecBC : ByteVec := ⟨0, 0, 1, 1, 1, 1, 0, 1⟩

private lemma aesByte_00_eq : aesByte 0x00 = evalVec vecZero :=
  aesByte_eq_evalVec_of_eq 0x00 vecZero rfl rfl rfl rfl rfl rfl rfl rfl

private lemma aesByte_01_eq : aesByte 0x01 = evalVec vecOne :=
  aesByte_eq_evalVec_of_eq 0x01 vecOne rfl rfl rfl rfl rfl rfl rfl rfl

private lemma aesByte_05_eq : aesByte 0x05 = evalVec vec05 :=
  aesByte_eq_evalVec_of_eq 0x05 vec05 rfl rfl rfl rfl rfl rfl rfl rfl

private lemma aesByte_09_eq : aesByte 0x09 = evalVec vec09 :=
  aesByte_eq_evalVec_of_eq 0x09 vec09 rfl rfl rfl rfl rfl rfl rfl rfl

private lemma aesByte_F9_eq : aesByte 0xF9 = evalVec vecF9 :=
  aesByte_eq_evalVec_of_eq 0xF9 vecF9 rfl rfl rfl rfl rfl rfl rfl rfl

private lemma aesByte_25_eq : aesByte 0x25 = evalVec vec25 :=
  aesByte_eq_evalVec_of_eq 0x25 vec25 rfl rfl rfl rfl rfl rfl rfl rfl

private lemma aesByte_F4_eq : aesByte 0xF4 = evalVec vecF4 :=
  aesByte_eq_evalVec_of_eq 0xF4 vecF4 rfl rfl rfl rfl rfl rfl rfl rfl

private lemma aesByte_B5_eq : aesByte 0xB5 = evalVec vecB5 :=
  aesByte_eq_evalVec_of_eq 0xB5 vecB5 rfl rfl rfl rfl rfl rfl rfl rfl

private lemma aesByte_8F_eq : aesByte 0x8F = evalVec vec8F :=
  aesByte_eq_evalVec_of_eq 0x8F vec8F rfl rfl rfl rfl rfl rfl rfl rfl

private lemma aesByte_E7_eq : aesByte 0xE7 = evalVec vecE7 :=
  aesByte_eq_evalVec_of_eq 0xE7 vecE7 rfl rfl rfl rfl rfl rfl rfl rfl

private lemma aesByte_35_eq : aesByte 0x35 = evalVec vec35 :=
  aesByte_eq_evalVec_of_eq 0x35 vec35 rfl rfl rfl rfl rfl rfl rfl rfl

private lemma aesByte_50_eq : aesByte 0x50 = evalVec vec50 :=
  aesByte_eq_evalVec_of_eq 0x50 vec50 rfl rfl rfl rfl rfl rfl rfl rfl

private lemma aesByte_BC_eq : aesByte 0xBC = evalVec vecBC :=
  aesByte_eq_evalVec_of_eq 0xBC vecBC rfl rfl rfl rfl rfl rfl rfl rfl

@[simp]
theorem aesByte_zero : aesByte 0x00 = 0 :=
  aesByte_00_eq.trans evalVec_vecZero

@[simp]
theorem aesByte_one : aesByte 0x01 = 1 :=
  aesByte_01_eq.trans evalVec_vecOne

private def aesCycleShift (j : Fin 8) (k : ℕ) : Fin 8 :=
  ⟨(j.val + k) % 8, Nat.mod_lt _ (by decide)⟩

private noncomputable def aesLinearEndo : AESField →ₗ[ZMod 2] AESField :=
  aesPowerBasis.constr (ZMod 2) fun j ↦
    aesPowerBasis j + aesPowerBasis (aesCycleShift j 1) + aesPowerBasis (aesCycleShift j 2) +
      aesPowerBasis (aesCycleShift j 3) + aesPowerBasis (aesCycleShift j 4)

private noncomputable def aesInvLinearEndo : AESField →ₗ[ZMod 2] AESField :=
  aesPowerBasis.constr (ZMod 2) fun j ↦
    aesPowerBasis (aesCycleShift j 1) + aesPowerBasis (aesCycleShift j 3) +
      aesPowerBasis (aesCycleShift j 6)

private lemma aesLinearEndo_comp_inv :
    aesLinearEndo.comp aesInvLinearEndo = LinearMap.id := by
  apply aesPowerBasis.ext
  intro j
  simp only [LinearMap.comp_apply, LinearMap.id_apply, aesInvLinearEndo, aesLinearEndo,
    Basis.constr_basis, map_add]
  fin_cases j <;> simp [aesCycleShift] <;> abel_nf <;> simp [CharTwo.two_eq_zero]

private lemma aesInvLinearEndo_comp :
    aesInvLinearEndo.comp aesLinearEndo = LinearMap.id := by
  apply aesPowerBasis.ext
  intro j
  simp only [LinearMap.comp_apply, LinearMap.id_apply, aesInvLinearEndo, aesLinearEndo,
    Basis.constr_basis, map_add]
  fin_cases j <;> simp [aesCycleShift] <;> abel_nf <;> simp [CharTwo.two_eq_zero]

/-- The invertible `\mathbb{F}_2`-linear layer `A_{\mathrm{AES}}` of the AES S-box affine
transformation, mapping `\sum_{i=0}^7 b_i t^i` to
`\sum_{i=0}^7 (b_i + b_{i+4} + b_{i+5} + b_{i+6} + b_{i+7}) t^i` with indices modulo `8`
(`arXiv:2609.13644v1`, Section 2.4). -/
noncomputable def aesLinearMap : AESField ≃ₗ[ZMod 2] AESField where
  toLinearMap := aesLinearEndo
  invFun := aesInvLinearEndo
  left_inv x := congrFun (congrArg DFunLike.coe aesInvLinearEndo_comp) x
  right_inv x := congrFun (congrArg DFunLike.coe aesLinearEndo_comp_inv) x

theorem aesLinearMap_apply_powerBasis (j : Fin 8) :
    aesLinearMap (aesPowerBasis j) =
      aesPowerBasis j + aesPowerBasis ⟨(j.val + 1) % 8, Nat.mod_lt _ (by decide)⟩ +
        aesPowerBasis ⟨(j.val + 2) % 8, Nat.mod_lt _ (by decide)⟩ +
        aesPowerBasis ⟨(j.val + 3) % 8, Nat.mod_lt _ (by decide)⟩ +
        aesPowerBasis ⟨(j.val + 4) % 8, Nat.mod_lt _ (by decide)⟩ := by
  change aesLinearEndo (aesPowerBasis j) = _
  rw [aesLinearEndo, Basis.constr_basis]
  rfl

/-- Coordinate expansion of `aesLinearMap` in the polynomial basis `E = (1, t, \ldots, t^7)`
matching the paper's defining formula. -/
theorem aesLinearMap_apply (x : AESField) :
    aesLinearMap x =
      ∑ i : Fin 8,
        (aesPowerBasis.repr x i +
          aesPowerBasis.repr x ⟨(i.val + 4) % 8, Nat.mod_lt _ (by decide)⟩ +
          aesPowerBasis.repr x ⟨(i.val + 5) % 8, Nat.mod_lt _ (by decide)⟩ +
          aesPowerBasis.repr x ⟨(i.val + 6) % 8, Nat.mod_lt _ (by decide)⟩ +
          aesPowerBasis.repr x ⟨(i.val + 7) % 8, Nat.mod_lt _ (by decide)⟩) •
          aesPowerBasis i := by
  have hx : x = ∑ j : Fin 8, aesPowerBasis.repr x j • aesPowerBasis j :=
    (aesPowerBasis.sum_repr x).symm
  conv_lhs => rw [hx, map_sum]
  simp only [map_smul, aesLinearMap_apply_powerBasis, smul_add, Finset.sum_add_distrib]
  have hshift : ∀ k : ℕ,
      (∑ j : Fin 8, aesPowerBasis.repr x j •
        aesPowerBasis ⟨(j.val + k) % 8, Nat.mod_lt _ (by decide)⟩) =
      ∑ i : Fin 8, aesPowerBasis.repr x
        ⟨(i.val + (8 - k % 8)) % 8, Nat.mod_lt _ (by decide)⟩ • aesPowerBasis i := by
    intro k
    let e : Fin 8 ≃ Fin 8 :=
      { toFun := fun j ↦ ⟨(j.val + k) % 8, Nat.mod_lt _ (by decide)⟩
        invFun := fun i ↦ ⟨(i.val + (8 - k % 8)) % 8, Nat.mod_lt _ (by decide)⟩
        left_inv := fun j ↦ by fin_cases j <;> ext <;> dsimp <;> omega
        right_inv := fun i ↦ by fin_cases i <;> ext <;> dsimp <;> omega }
    rw [← Equiv.sum_comp e (fun i ↦
      aesPowerBasis.repr x ⟨(i.val + (8 - k % 8)) % 8, Nat.mod_lt _ (by decide)⟩ •
        aesPowerBasis i)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hinv : e.symm (e j) = j := e.symm_apply_apply j
    change aesPowerBasis.repr x j • aesPowerBasis (e j) =
      aesPowerBasis.repr x (e.symm (e j)) • aesPowerBasis (e j)
    rw [hinv]
  rw [hshift 1, hshift 2, hshift 3, hshift 4]
  simp only [← Finset.sum_add_distrib, ← add_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  fin_cases i <;> dsimp <;> ring

/-- The AES S-box `S_{\mathrm{AES}}(x) = A_{\mathrm{AES}}(J_8(x)) + \mathrm{0x63}` on
`AESField` (`arXiv:2609.13644v1`, Section 2.4). -/
noncomputable def aesSBox : AESField → AESField :=
  transformedInv aesLinearMap (aesByte 0x63)

theorem aesSBox_def :
    aesSBox = transformedInv aesLinearMap (aesByte 0x63) := by
  unfold aesSBox
  rfl

@[simp]
theorem aesSBox_apply (x : AESField) :
    aesSBox x = aesLinearMap (fieldInv x) + aesByte 0x63 := by
  rw [aesSBox_def, transformedInv_apply]

/-- The linearized polynomial coefficients
`(\lambda_0, \ldots, \lambda_7) = (\mathrm{05}, \mathrm{09}, \mathrm{F9}, \mathrm{25},
\mathrm{F4}, \mathrm{01}, \mathrm{B5}, \mathrm{8F})` of `A_{\mathrm{AES}}`. -/
noncomputable def aesLinearCoeffs : Fin 8 → AESField :=
  ![aesByte 0x05, aesByte 0x09, aesByte 0xF9, aesByte 0x25,
    aesByte 0xF4, aesByte 0x01, aesByte 0xB5, aesByte 0x8F]

private def aesLinearCoeffsVec : Fin 8 → ByteVec :=
  ![vec05, vec09, vecF9, vec25, vecF4, vecOne, vecB5, vec8F]

private lemma aesLinearCoeffs_eq_evalVec (i : Fin 8) :
    aesLinearCoeffs i = evalVec (aesLinearCoeffsVec i) := by
  fin_cases i
  · exact aesByte_05_eq
  · exact aesByte_09_eq
  · exact aesByte_F9_eq
  · exact aesByte_25_eq
  · exact aesByte_F4_eq
  · exact aesByte_01_eq
  · exact aesByte_B5_eq
  · exact aesByte_8F_eq

private def vecBasisList : Fin 8 → ByteVec :=
  ![⟨1, 0, 0, 0, 0, 0, 0, 0⟩,
    ⟨0, 1, 0, 0, 0, 0, 0, 0⟩,
    ⟨0, 0, 1, 0, 0, 0, 0, 0⟩,
    ⟨0, 0, 0, 1, 0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0, 1, 0, 0, 0⟩,
    ⟨0, 0, 0, 0, 0, 1, 0, 0⟩,
    ⟨0, 0, 0, 0, 0, 0, 1, 0⟩,
    ⟨0, 0, 0, 0, 0, 0, 0, 1⟩]

private lemma evalVec_vecBasisList (j : Fin 8) :
    evalVec (vecBasisList j) = aesPowerBasis j := by
  fin_cases j <;> simp [vecBasisList, evalVec]

private def aesLinearBasisVec (j : Fin 8) : ByteVec :=
  vecAdd
    (vecAdd (vecBasisList j) (vecBasisList ⟨(j.val + 1) % 8, Nat.mod_lt _ (by decide)⟩))
    (vecAdd
      (vecAdd (vecBasisList ⟨(j.val + 2) % 8, Nat.mod_lt _ (by decide)⟩)
        (vecBasisList ⟨(j.val + 3) % 8, Nat.mod_lt _ (by decide)⟩))
      (vecBasisList ⟨(j.val + 4) % 8, Nat.mod_lt _ (by decide)⟩))

private lemma aesLinearMap_powerBasis_eq_evalVec (j : Fin 8) :
    aesLinearMap (aesPowerBasis j) = evalVec (aesLinearBasisVec j) := by
  rw [aesLinearMap_apply_powerBasis]
  simp only [aesLinearBasisVec, evalVec_vecAdd, evalVec_vecBasisList]
  abel

private def evalLinearizedVec (j : Fin 8) : ByteVec :=
  vecAdd
    (vecAdd
      (vecAdd (vecMul (aesLinearCoeffsVec 0) (vecPow (vecBasisList j) (2 ^ 0)))
        (vecMul (aesLinearCoeffsVec 1) (vecPow (vecBasisList j) (2 ^ 1))))
      (vecAdd (vecMul (aesLinearCoeffsVec 2) (vecPow (vecBasisList j) (2 ^ 2)))
        (vecMul (aesLinearCoeffsVec 3) (vecPow (vecBasisList j) (2 ^ 3)))))
    (vecAdd
      (vecAdd (vecMul (aesLinearCoeffsVec 4) (vecPow (vecBasisList j) (2 ^ 4)))
        (vecMul (aesLinearCoeffsVec 5) (vecPow (vecBasisList j) (2 ^ 5))))
      (vecAdd (vecMul (aesLinearCoeffsVec 6) (vecPow (vecBasisList j) (2 ^ 6)))
        (vecMul (aesLinearCoeffsVec 7) (vecPow (vecBasisList j) (2 ^ 7)))))

private lemma evalLinearized_aesLinearCoeffs_powerBasis_eq_evalVec (j : Fin 8) :
    evalLinearized AESField (aesLinearCoeffs ∘ finCongr finrank_aesField) (aesPowerBasis j) =
      evalVec (evalLinearizedVec j) := by
  rw [evalLinearized_apply]
  let e : Fin 8 ≃ Fin (Module.finrank (ZMod 2) AESField) := finCongr finrank_aesField.symm
  rw [← Equiv.sum_comp e, Fin.sum_univ_eight]
  have hterm : ∀ i : Fin 8,
      (aesLinearCoeffs ∘ finCongr finrank_aesField) (e i) * (aesPowerBasis j) ^ (2 ^ (e i).val) =
        evalVec (vecMul (aesLinearCoeffsVec i) (vecPow (vecBasisList j) (2 ^ i.val))) := by
    intro i
    have he : finCongr finrank_aesField (e i) = i :=
      (finCongr finrank_aesField).apply_symm_apply i
    have hval : (e i).val = i.val := rfl
    have hlt : 2 ^ i.val < 512 :=
      lt_trans (Nat.pow_lt_pow_right (by decide : 1 < 2) i.isLt) (by decide)
    rw [Function.comp_apply, he, hval, aesLinearCoeffs_eq_evalVec,
      ← evalVec_vecBasisList j, ← evalVec_vecPow _ _ hlt, ← evalVec_vecMul]
  simp only [hterm, evalLinearizedVec, evalVec_vecAdd]
  abel

private lemma aesLinearBasisVec_eq_evalLinearizedVec :
    ∀ j : Fin 8, aesLinearBasisVec j = evalLinearizedVec j := by
  decide

/-- Verification of the linearized polynomial representation
`A_{\mathrm{AES}}(x) = \sum_{i=0}^7 \lambda_i x^{2^i}` on the basis `E = (1, t, \ldots, t^7)`. -/
theorem linearizedCoeffs_aesLinearMap_comp :
    linearizedCoeffs (aesLinearMap : AESField →ₗ[ZMod 2] AESField) ∘
      finCongr finrank_aesField.symm = aesLinearCoeffs := by
  have hiff : linearizedCoeffs (aesLinearMap : AESField →ₗ[ZMod 2] AESField) =
      aesLinearCoeffs ∘ finCongr finrank_aesField := by
    rw [eq_linearizedCoeffs_iff]
    apply aesPowerBasis.ext
    intro j
    rw [LinearEquiv.coe_coe, aesLinearMap_powerBasis_eq_evalVec,
      evalLinearized_aesLinearCoeffs_powerBasis_eq_evalVec,
      aesLinearBasisVec_eq_evalLinearizedVec j]
  ext i
  simp [hiff]

/-- Componentwise identification of the linearized polynomial coefficients of `A_{\mathrm{AES}}`. -/
theorem linearizedCoeffs_aesLinearMap (i : Fin 8) :
    linearizedCoeffs (aesLinearMap : AESField →ₗ[ZMod 2] AESField)
      (finCongr finrank_aesField.symm i) = aesLinearCoeffs i :=
  congrFun linearizedCoeffs_aesLinearMap_comp i

end AESOperations

/-! ### 3. Order of `\Gamma_{01} = \mathrm{E7}` and Basis Rigidity of the AES S-box -/

section AESRigidityTheorems

private lemma aesByte_05_ne_zero : aesByte 0x05 ≠ 0 := by
  rw [aesByte_05_eq, ← evalVec_vecZero]
  exact evalVec_injective.ne (by decide)

private lemma aesByte_09_ne_zero : aesByte 0x09 ≠ 0 := by
  rw [aesByte_09_eq, ← evalVec_vecZero]
  exact evalVec_injective.ne (by decide)

/-- The zeroth linearized coefficient `\lambda_0 = \mathrm{05}` of `A_{\mathrm{AES}}` is
nonzero. -/
theorem aesLinearCoeffs_zero_ne_zero :
    linearizedCoeffs (aesLinearMap : AESField →ₗ[ZMod 2] AESField)
      ⟨0, Module.finrank_pos⟩ ≠ 0 := by
  have h0 : (⟨0, Module.finrank_pos⟩ : Fin (Module.finrank (ZMod 2) AESField)) =
      finCongr finrank_aesField.symm ⟨0, by decide⟩ := rfl
  rw [h0, linearizedCoeffs_aesLinearMap]
  exact aesByte_05_ne_zero

/-- The first linearized coefficient `\lambda_1 = \mathrm{09}` of `A_{\mathrm{AES}}` is
nonzero. -/
theorem aesLinearCoeffs_one_ne_zero :
    linearizedCoeffs (aesLinearMap : AESField →ₗ[ZMod 2] AESField)
      ⟨1, by rw [finrank_aesField]; decide⟩ ≠ 0 := by
  have h1 : (⟨1, by rw [finrank_aesField]; decide⟩ : Fin (Module.finrank (ZMod 2) AESField)) =
      finCongr finrank_aesField.symm ⟨1, by decide⟩ := rfl
  rw [h1, linearizedCoeffs_aesLinearMap]
  exact aesByte_09_ne_zero

/-- Computation of `\Gamma_{01} = \lambda_1^2 / \lambda_0^3 = \mathrm{E7}` in `AESField`. -/
theorem aesCoeffRatio01_eq
    (h0 : (⟨0, Module.finrank_pos⟩ : Fin (Module.finrank (ZMod 2) AESField)) ∈
      linearizedSupport (aesLinearMap : AESField →ₗ[ZMod 2] AESField))
    (h1 : (⟨1, by rw [finrank_aesField]; decide⟩ : Fin (Module.finrank (ZMod 2) AESField)) ∈
      linearizedSupport (aesLinearMap : AESField →ₗ[ZMod 2] AESField)) :
    (coeffRatioUnit h0 h1 : AESField) = aesByte 0xE7 := by
  rw [val_coeffRatioUnit]
  have hl0 : linearizedCoeffs (aesLinearMap : AESField →ₗ[ZMod 2] AESField)
      ⟨0, Module.finrank_pos⟩ = aesByte 0x05 := by
    have hidx : (⟨0, Module.finrank_pos⟩ : Fin (Module.finrank (ZMod 2) AESField)) =
        finCongr finrank_aesField.symm ⟨0, by decide⟩ := rfl
    rw [hidx, linearizedCoeffs_aesLinearMap]
    rfl
  have hl1 : linearizedCoeffs (aesLinearMap : AESField →ₗ[ZMod 2] AESField)
      ⟨1, by rw [finrank_aesField]; decide⟩ = aesByte 0x09 := by
    have hidx : (⟨1, by rw [finrank_aesField]; decide⟩ :
        Fin (Module.finrank (ZMod 2) AESField)) =
        finCongr finrank_aesField.symm ⟨1, by decide⟩ := rfl
    rw [hidx, linearizedCoeffs_aesLinearMap]
    rfl
  rw [hl0, hl1]
  have hpow0 : (aesByte 0x05) ^ (2 ^ 1 + 1) ≠ 0 := pow_ne_zero _ aesByte_05_ne_zero
  rw [mul_inv_eq_iff_eq_mul₀ hpow0, aesByte_09_eq, aesByte_E7_eq, aesByte_05_eq,
    ← evalVec_vecPow _ _ (by decide), ← evalVec_vecPow _ _ (by decide), ← evalVec_vecMul]
  congr 1

/-- `\mathrm{E7}^{15} = \mathrm{35}` in `AESField`. -/
theorem aesByte_E7_pow_15 : (aesByte 0xE7) ^ 15 = aesByte 0x35 := by
  rw [aesByte_E7_eq, aesByte_35_eq, ← evalVec_vecPow _ _ (by decide)]
  congr 1

/-- `\mathrm{E7}^{51} = \mathrm{50}` in `AESField`. -/
theorem aesByte_E7_pow_51 : (aesByte 0xE7) ^ 51 = aesByte 0x50 := by
  rw [aesByte_E7_eq, aesByte_50_eq, ← evalVec_vecPow _ _ (by decide)]
  congr 1

/-- `\mathrm{E7}^{85} = \mathrm{BC}` in `AESField`. -/
theorem aesByte_E7_pow_85 : (aesByte 0xE7) ^ 85 = aesByte 0xBC := by
  rw [aesByte_E7_eq, aesByte_BC_eq, ← evalVec_vecPow _ _ (by decide)]
  congr 1

private lemma aesByte_35_ne_one : aesByte 0x35 ≠ 1 := by
  rw [aesByte_35_eq, ← evalVec_vecOne]
  exact evalVec_injective.ne (by decide)

private lemma aesByte_50_ne_one : aesByte 0x50 ≠ 1 := by
  rw [aesByte_50_eq, ← evalVec_vecOne]
  exact evalVec_injective.ne (by decide)

private lemma aesByte_BC_ne_one : aesByte 0xBC ≠ 1 := by
  rw [aesByte_BC_eq, ← evalVec_vecOne]
  exact evalVec_injective.ne (by decide)

private lemma dvd_proper_of_dvd_255 (d : ℕ) (hd_le : d ≤ 255) (hd : 255 % d = 0) (hne : d ≠ 255) :
    15 % d = 0 ∨ 51 % d = 0 ∨ 85 % d = 0 := by
  interval_cases d <;> simp_all

/-- The multiplicative order of `\Gamma_{01} = \mathrm{E7}` in `\mathrm{AESField}^\times` is
`255` (`arXiv:2609.13644v1`, proof of `\label{thm:aes-linear-rigidity}`). -/
theorem orderOf_aesCoeffRatio01
    (h0 : (⟨0, Module.finrank_pos⟩ : Fin (Module.finrank (ZMod 2) AESField)) ∈
      linearizedSupport (aesLinearMap : AESField →ₗ[ZMod 2] AESField))
    (h1 : (⟨1, by rw [finrank_aesField]; decide⟩ : Fin (Module.finrank (ZMod 2) AESField)) ∈
      linearizedSupport (aesLinearMap : AESField →ₗ[ZMod 2] AESField)) :
    orderOf (coeffRatioUnit h0 h1) = 255 := by
  let _ := Fintype.ofFinite AESField
  let u := coeffRatioUnit h0 h1
  have hu_val : (u : AESField) = aesByte 0xE7 := aesCoeffRatio01_eq h0 h1
  have hcard : Fintype.card AESFieldˣ = 255 := by
    rw [Fintype.card_units, Module.card_eq_pow_finrank (K := ZMod 2) (V := AESField),
      ZMod.card, finrank_aesField]
    decide
  have hdvd : orderOf u ∣ 255 := by
    rw [← hcard]
    exact orderOf_dvd_card
  have hle : orderOf u ≤ 255 := Nat.le_of_dvd (by decide) hdvd
  by_contra hne
  have hmod := dvd_proper_of_dvd_255 (orderOf u) hle (Nat.dvd_iff_mod_eq_zero.mp hdvd) hne
  rcases hmod with h15 | h51 | h85
  · have hp : (u ^ 15 : AESFieldˣ) = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_iff_mod_eq_zero.mpr h15)
    have hpF : (aesByte 0xE7) ^ 15 = 1 := by
      rw [← hu_val, ← Units.val_pow_eq_pow_val, hp, Units.val_one]
    exact aesByte_35_ne_one (aesByte_E7_pow_15.symm.trans hpF)
  · have hp : (u ^ 51 : AESFieldˣ) = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_iff_mod_eq_zero.mpr h51)
    have hpF : (aesByte 0xE7) ^ 51 = 1 := by
      rw [← hu_val, ← Units.val_pow_eq_pow_val, hp, Units.val_one]
    exact aesByte_50_ne_one (aesByte_E7_pow_51.symm.trans hpF)
  · have hp : (u ^ 85 : AESFieldˣ) = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_iff_mod_eq_zero.mpr h85)
    have hpF : (aesByte 0xE7) ^ 85 = 1 := by
      rw [← hu_val, ← Units.val_pow_eq_pow_val, hp, Units.val_one]
    exact aesByte_BC_ne_one (aesByte_E7_pow_85.symm.trans hpF)

/-- Triviality of the linear stabilizer of `A_{\mathrm{AES}} \circ J_8`
(`arXiv:2609.13644v1`, `\label{thm:aes-linear-rigidity}`, Theorem 9). -/
theorem linearStabilizer_aesLinearMap_comp_fieldInv :
    linearStabilizer (transformedInv aesLinearMap 0) = ⊥ := by
  refine linearStabilizer_comp_fieldInv_eq_bot_of_coeff_zero
    (by rw [finrank_aesField]; decide) aesLinearMap aesLinearCoeffs_zero_ne_zero ?_
  intro r hr1 hr8
  rw [finrank_aesField] at hr8
  let i₀ : Fin (Module.finrank (ZMod 2) AESField) := ⟨0, Module.finrank_pos⟩
  let i₁ : Fin (Module.finrank (ZMod 2) AESField) := ⟨1, by rw [finrank_aesField]; decide⟩
  have h0 : i₀ ∈ linearizedSupport (aesLinearMap : AESField →ₗ[ZMod 2] AESField) :=
    mem_linearizedSupport.mpr aesLinearCoeffs_zero_ne_zero
  have h1 : i₁ ∈ linearizedSupport (aesLinearMap : AESField →ₗ[ZMod 2] AESField) :=
    mem_linearizedSupport.mpr aesLinearCoeffs_one_ne_zero
  refine ⟨i₀, i₁, h0, h1, ?_⟩
  rw [orderOf_aesCoeffRatio01 h0 h1]
  have hpos : 0 < 2 ^ r - 1 := by
    have h2 : 2 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hr1
    omega
  have hlt : 2 ^ r - 1 < 255 := by
    have h7 : r ≤ 7 := Nat.lt_succ_iff.mp hr8
    have h2 : 2 ^ r ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) h7
    omega
  exact Nat.not_dvd_of_pos_of_lt hpos hlt

/-- Basis rigidity of `A_{\mathrm{AES}} \circ J_8`
(`arXiv:2609.13644v1`, `\label{thm:aes-linear-rigidity}`, Theorem 9). -/
theorem isBasisRigid_aesLinearMap_comp_fieldInv :
    IsBasisRigid 8 (transformedInv aesLinearMap 0) :=
  (isBasisRigid_iff_linearStabilizer_eq_bot (transformedInv aesLinearMap 0)
    ⟨aesPowerBasis⟩).mpr linearStabilizer_aesLinearMap_comp_fieldInv

/-- Triviality of the linear stabilizer of the AES S-box `S_{\mathrm{AES}}`
(`arXiv:2609.13644v1`, `\label{cor:aes-rigidity}`, Corollary 10). -/
theorem linearStabilizer_aesSBox :
    linearStabilizer aesSBox = ⊥ := by
  rw [eq_bot_iff]
  intro T hT
  have hred := (mem_linearStabilizer_transformedInv_iff aesLinearMap (aesByte 0x63) T).mp hT
  have hT0 : T ∈ linearStabilizer (transformedInv aesLinearMap 0) :=
    (mem_linearStabilizer_transformedInv_iff aesLinearMap 0 T).mpr ⟨map_zero T, hred.2⟩
  rwa [linearStabilizer_aesLinearMap_comp_fieldInv] at hT0

/-- Basis rigidity of the AES S-box `S_{\mathrm{AES}}` (`arXiv:2609.13644v1`, Corollary 11). -/
theorem isBasisRigid_aesSBox :
    IsBasisRigid 8 aesSBox :=
  (isBasisRigid_iff_linearStabilizer_eq_bot aesSBox ⟨aesPowerBasis⟩).mpr
    linearStabilizer_aesSBox

/-- Uniqueness of coordinate realizations of the AES S-box across ordered `\mathbb{F}_2`-bases
of `\mathbb{F}_{2^8}` (`arXiv:2609.13644v1`, Corollary 11):
`S_{\mathrm{AES},B} = S_{\mathrm{AES},B'} \iff B = B'`. -/
theorem coordRealization_aesSBox_eq_iff
    (B B' : Module.Basis (Fin 8) (ZMod 2) AESField) :
    coordRealization B aesSBox = coordRealization B' aesSBox ↔ B = B' :=
  ⟨fun h ↦ (isBasisRigid_def 8 aesSBox).mp isBasisRigid_aesSBox B B' h, fun h ↦ h ▸ rfl⟩

end AESRigidityTheorems

end Papers.arxiv_2609_13644

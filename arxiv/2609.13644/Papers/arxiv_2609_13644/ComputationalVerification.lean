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

public import Papers.arxiv_2609_13644.AESRigidity

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Computational Verification of Defining Polynomials, AES Stabilizers, and Group Orders

This module formalizes the exact algebraic identities and verification tables from Section 4
(`\label{sec:computational-verification}`) of `arXiv:2609.13644v1` under standard Lean axioms:

1. **Irreducible defining polynomials `m_n(x) \in \mathbb{F}_2[x]` for `3 \le n \le 7`**:
   * `m_3(x) = x^3 + x + 1` (`irredPoly3`)
   * `m_4(x) = x^4 + x + 1` (`irredPoly4`)
   * `m_5(x) = x^5 + x^2 + 1` (`irredPoly5`)
   * `m_6(x) = x^6 + x + 1` (`irredPoly6`)
   * `m_7(x) = x^7 + x + 1` (`irredPoly7`)
   together with `aesPoly` (`m_8(x) = x^8 + x^4 + x^3 + x + 1` from `AESRigidity.lean`), proved
   irreducible over `\mathbb{F}_2` via monic polynomial remainder non-vanishing for degrees
   `1 \le d \le \lfloor n / 2 \rfloor`.
2. **Exact stabilizer orders in Table 1 (`\label{tab:aes-exact-verification}`)**:
   * `|\mathrm{Stab}(S_{\mathrm{AES}})| = 1` (`natCard_linearStabilizer_aesSBox`)
   * `|\mathrm{Stab}(A_{\mathrm{AES}} \circ J_8)| = 1`
     (`natCard_linearStabilizer_aesLinearMap_comp_fieldInv`)
   * `|\mathrm{Stab}(J_8)| = 8` (`natCard_linearStabilizer_fieldInv_aesField`)
3. **Exact general linear group orders in Table 2 (`\label{tab:exact-probabilities}`)**:
   * `|\mathrm{GL}_3(\mathbb{F}_2)| = 168` (`natCard_gl_three_zmod2`)
   * `|\mathrm{GL}_4(\mathbb{F}_2)| = 20{,}160` (`natCard_gl_four_zmod2`)
   * `|\mathrm{GL}_5(\mathbb{F}_2)| = 9{,}999{,}360` (`natCard_gl_five_zmod2`)

## Main declarations

* `Papers.arxiv_2609_13644.irredPoly3`, `Papers.arxiv_2609_13644.irredPoly4`,
  `Papers.arxiv_2609_13644.irredPoly5`, `Papers.arxiv_2609_13644.irredPoly6`,
  `Papers.arxiv_2609_13644.irredPoly7`: defining polynomials `m_n(x) \in \mathbb{F}_2[x]` for
  `n \in \{3, 4, 5, 6, 7\}`.
* `Papers.arxiv_2609_13644.irreducible_irredPoly3`,
  `Papers.arxiv_2609_13644.irreducible_irredPoly4`,
  `Papers.arxiv_2609_13644.irreducible_irredPoly5`,
  `Papers.arxiv_2609_13644.irreducible_irredPoly6`,
  `Papers.arxiv_2609_13644.irreducible_irredPoly7`: irreducibility over `\mathbb{F}_2`.
* `Papers.arxiv_2609_13644.natCard_linearStabilizer_aesSBox`,
  `Papers.arxiv_2609_13644.natCard_linearStabilizer_aesLinearMap_comp_fieldInv`,
  `Papers.arxiv_2609_13644.natCard_linearStabilizer_fieldInv_aesField`: exact stabilizer orders
  in Table 1 (`\label{tab:aes-exact-verification}`).
* `Papers.arxiv_2609_13644.natCard_gl_three_zmod2`,
  `Papers.arxiv_2609_13644.natCard_gl_four_zmod2`,
  `Papers.arxiv_2609_13644.natCard_gl_five_zmod2`: exact orders `|\mathrm{GL}_n(\mathbb{F}_2)|`
  for `n \in \{3, 4, 5\}` in Table 2 (`\label{tab:exact-probabilities}`).

## Source correspondence

* `main.tex` (`arXiv:2609.13644v1`, Section 4):
  * Defining polynomials `m_n(x)` (lines 1781–1790): `irredPoly3`..`irredPoly7`,
    `irreducible_irredPoly3`..`irreducible_irredPoly7`
  * Table 1 (`\label{tab:aes-exact-verification}`, lines 1852–1865):
    `natCard_linearStabilizer_aesSBox`,
    `natCard_linearStabilizer_aesLinearMap_comp_fieldInv`,
    `natCard_linearStabilizer_fieldInv_aesField`
  * Table 2 (`\label{tab:exact-probabilities}`, lines 1916–1918):
    `natCard_gl_three_zmod2`, `natCard_gl_four_zmod2`, `natCard_gl_five_zmod2`
-/

public section

namespace Papers.arxiv_2609_13644

open Module Polynomial

/-! ### 1. Defining Irreducible Polynomials `m_n(x) \in \mathbb{F}_2[x]` (`3 \le n \le 7`) -/

section DefiningPolynomials

/-- The defining polynomial `m_3(x) = x^3 + x + 1 \in \mathbb{F}_2[x]`. -/
noncomputable def irredPoly3 : Polynomial (ZMod 2) :=
  Polynomial.X ^ 3 + Polynomial.X + 1

theorem irredPoly3_def :
    irredPoly3 = Polynomial.X ^ 3 + Polynomial.X + 1 := by
  unfold irredPoly3
  rfl

/-- The defining polynomial `m_4(x) = x^4 + x + 1 \in \mathbb{F}_2[x]`. -/
noncomputable def irredPoly4 : Polynomial (ZMod 2) :=
  Polynomial.X ^ 4 + Polynomial.X + 1

theorem irredPoly4_def :
    irredPoly4 = Polynomial.X ^ 4 + Polynomial.X + 1 := by
  unfold irredPoly4
  rfl

/-- The defining polynomial `m_5(x) = x^5 + x^2 + 1 \in \mathbb{F}_2[x]`. -/
noncomputable def irredPoly5 : Polynomial (ZMod 2) :=
  Polynomial.X ^ 5 + Polynomial.X ^ 2 + 1

theorem irredPoly5_def :
    irredPoly5 = Polynomial.X ^ 5 + Polynomial.X ^ 2 + 1 := by
  unfold irredPoly5
  rfl

/-- The defining polynomial `m_6(x) = x^6 + x + 1 \in \mathbb{F}_2[x]`. -/
noncomputable def irredPoly6 : Polynomial (ZMod 2) :=
  Polynomial.X ^ 6 + Polynomial.X + 1

theorem irredPoly6_def :
    irredPoly6 = Polynomial.X ^ 6 + Polynomial.X + 1 := by
  unfold irredPoly6
  rfl

/-- The defining polynomial `m_7(x) = x^7 + x + 1 \in \mathbb{F}_2[x]`. -/
noncomputable def irredPoly7 : Polynomial (ZMod 2) :=
  Polynomial.X ^ 7 + Polynomial.X + 1

theorem irredPoly7_def :
    irredPoly7 = Polynomial.X ^ 7 + Polynomial.X + 1 := by
  unfold irredPoly7
  rfl

private lemma poly_sum_coeff {ι R : Type*} [Semiring R] (s : Finset ι)
    (f : ι → Polynomial R) (m : ℕ) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

private abbrev PolyVec (len : ℕ) := Fin len → ZMod 2

private noncomputable def evalPolyVec {len : ℕ} (v : PolyVec len) : Polynomial (ZMod 2) :=
  ∑ k : Fin len, Polynomial.C (v k) * Polynomial.X ^ k.val

private lemma coeff_evalPolyVec {len : ℕ} (v : PolyVec len) (m : ℕ) :
    (evalPolyVec v).coeff m = if h : m < len then v ⟨m, h⟩ else 0 := by
  rw [evalPolyVec, poly_sum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hm : m < len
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

private def polyStepVec {n d : ℕ} (c : PolyVec d) (k : Fin (n + 1)) (hk : d ≤ k.val)
    (v : PolyVec (n + 1)) : PolyVec (n + 1) :=
  let lead := v k
  fun j ↦
    v j +
      (if j = k then lead else 0) +
      (if h : k.val - d ≤ j.val ∧ j.val < k.val then
        lead * c ⟨j.val - (k.val - d), by omega⟩
       else 0)

private lemma polyStepVec_above {n d : ℕ} (c : PolyVec d) (k : Fin (n + 1)) (hk : d ≤ k.val)
    (v : PolyVec (n + 1)) (hv : ∀ j : Fin (n + 1), k.val < j.val → v j = 0)
    (j : Fin (n + 1)) (hj : k.val ≤ j.val) :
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

private lemma evalPolyVec_polyStepVec_dvd {n d : ℕ} (c : PolyVec d) (k : Fin (n + 1))
    (hk : d ≤ k.val) (v : PolyVec (n + 1)) :
    (Polynomial.X ^ d + evalPolyVec c) ∣
      (evalPolyVec (polyStepVec c k hk v) - evalPolyVec v) := by
  refine ⟨Polynomial.C (v k) * Polynomial.X ^ (k.val - d), ?_⟩
  ext m
  rw [Polynomial.coeff_sub, coeff_evalPolyVec, coeff_evalPolyVec]
  have hmul_coeff :
      ((Polynomial.X ^ d + evalPolyVec c) *
        (Polynomial.C (v k) * Polynomial.X ^ (k.val - d))).coeff m =
      (if m = k.val then v k else 0) +
        (if h : k.val - d ≤ m ∧ m < k.val then
          v k * c ⟨m - (k.val - d), by omega⟩
         else 0) := by
    rw [add_mul, Polynomial.coeff_add, mul_left_comm (Polynomial.X ^ d), ← pow_add,
      Nat.add_sub_of_le hk, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero]
    congr 1
    rw [mul_comm (evalPolyVec c), mul_assoc, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow_mul']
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
  by_cases hm : m < n + 1
  · simp only [hm, ↓reduceDIte, polyStepVec]
    have heq_iff : (⟨m, hm⟩ : Fin (n + 1)) = k ↔ m = k.val := Fin.ext_iff
    by_cases hmk : m = k.val
    · simp [hmk]
    · have hne' : (⟨m, hm⟩ : Fin (n + 1)) ≠ k := fun h ↦ hmk (heq_iff.mp h)
      simp only [hne', hmk, ↓reduceIte]
      ring
  · simp only [hm, ↓reduceDIte, sub_self]
    have hmk : m ≠ k.val := by omega
    have hnot : ¬ (k.val - d ≤ m ∧ m < k.val) := by omega
    simp only [hmk, hnot, ↓reduceIte, ↓reduceDIte, add_zero]

private def polyRemAux {n d : ℕ} (c : PolyVec d) : ℕ → PolyVec (n + 1) → PolyVec (n + 1)
  | 0, v => v
  | k + 1, v =>
    let v' :=
      if h : d ≤ k + 1 ∧ k + 1 < n + 1 then
        polyStepVec c ⟨k + 1, h.2⟩ h.1 v
      else v
    polyRemAux c k v'

private def polyRemVec {n d : ℕ} (pvec : PolyVec (n + 1)) (c : PolyVec d) : PolyVec (n + 1) :=
  polyRemAux c n pvec

private lemma polyRemAux_above {n d : ℕ} (hd : 1 ≤ d) (c : PolyVec d) :
    ∀ (k : ℕ) (_hk : k < n + 1) (v : PolyVec (n + 1)),
      (∀ j : Fin (n + 1), max d (k + 1) ≤ j.val → v j = 0) →
      ∀ j : Fin (n + 1), d ≤ j.val → polyRemAux c k v j = 0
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

private lemma evalPolyVec_polyRemAux_dvd {n d : ℕ} (c : PolyVec d) :
    ∀ (k : ℕ) (v : PolyVec (n + 1)),
      (Polynomial.X ^ d + evalPolyVec c) ∣
        (evalPolyVec (polyRemAux c k v) - evalPolyVec v)
  | 0, v => by
    rw [polyRemAux, sub_self]
    exact dvd_zero _
  | k + 1, v => by
    rw [polyRemAux]
    split_ifs with hdk
    · have ih := evalPolyVec_polyRemAux_dvd c k (polyStepVec c ⟨k + 1, hdk.2⟩ hdk.1 v)
      have hstep := evalPolyVec_polyStepVec_dvd c ⟨k + 1, hdk.2⟩ hdk.1 v
      have hsum :
          evalPolyVec (polyRemAux c k (polyStepVec c ⟨k + 1, hdk.2⟩ hdk.1 v)) -
            evalPolyVec v =
            (evalPolyVec (polyRemAux c k (polyStepVec c ⟨k + 1, hdk.2⟩ hdk.1 v)) -
              evalPolyVec (polyStepVec c ⟨k + 1, hdk.2⟩ hdk.1 v)) +
            (evalPolyVec (polyStepVec c ⟨k + 1, hdk.2⟩ hdk.1 v) - evalPolyVec v) := by
        ring
      rw [hsum]
      exact dvd_add ih hstep
    · exact evalPolyVec_polyRemAux_dvd c k v

private lemma eq_evalPolyVec_of_ne_zero {g : Polynomial (ZMod 2)} (hg0 : g ≠ 0) :
    g = Polynomial.X ^ g.natDegree +
      evalPolyVec (fun k : Fin g.natDegree ↦ g.coeff k.val) := by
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

private lemma irreducible_of_polyRemVec_ne_zero {n : ℕ} (hn : 2 ≤ n)
    (p : Polynomial (ZMod 2)) (pvec : PolyVec (n + 1))
    (hp_eq : p = evalPolyVec pvec) (hp_top : pvec ⟨n, Nat.lt_succ_self n⟩ = 1)
    (hrem : ∀ (d : ℕ) (_ : 1 ≤ d) (_ : d ≤ n / 2) (c : PolyVec d),
      polyRemVec pvec c ≠ 0) :
    Irreducible p := by
  have hp0 : p ≠ 0 := by
    intro h0
    have hc := congrArg (fun f ↦ f.coeff n) h0
    rw [hp_eq, coeff_evalPolyVec, Polynomial.coeff_zero] at hc
    simp only [Nat.lt_succ_self n, ↓reduceDIte, hp_top] at hc
    exact one_ne_zero hc
  have hpdeg : p.natDegree = n := by
    rw [hp_eq]
    refine le_antisymm ?_ ?_
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro m hm
      have hnot : ¬ (m < n + 1) := by omega
      simp [coeff_evalPolyVec, hnot]
    · refine Polynomial.le_natDegree_of_ne_zero ?_
      simp [coeff_evalPolyVec, hp_top]
  have hnot_dvd : ∀ {g : Polynomial (ZMod 2)},
      g ≠ 0 → 1 ≤ g.natDegree → g.natDegree ≤ n / 2 → ¬ (g ∣ p) := by
    intro g hg0 hd1 hdhalf hdvd
    set d := g.natDegree
    let c : PolyVec d := fun k ↦ g.coeff k.val
    have hg_eq : g = Polynomial.X ^ d + evalPolyVec c := eq_evalPolyVec_of_ne_zero hg0
    have hdvd_rem : g ∣ evalPolyVec (polyRemVec pvec c) - evalPolyVec pvec := by
      rw [hg_eq]
      exact evalPolyVec_polyRemAux_dvd c n pvec
    rw [← hp_eq] at hdvd_rem
    have hdvd_r : g ∣ evalPolyVec (polyRemVec pvec c) := (dvd_sub_left hdvd).mp hdvd_rem
    have hrem_ne : polyRemVec pvec c ≠ 0 := hrem d hd1 hdhalf c
    have hrem_above : ∀ j : Fin (n + 1), d ≤ j.val → polyRemVec pvec c j = 0 :=
      polyRemAux_above hd1 c n (Nat.lt_succ_self n) pvec (fun j hj ↦ by omega)
    have hpoly_ne : evalPolyVec (polyRemVec pvec c) ≠ 0 := by
      intro h0
      apply hrem_ne
      ext j
      have hc := congrArg (fun f ↦ f.coeff j.val) h0
      simp only [coeff_evalPolyVec, j.isLt, ↓reduceDIte, Polynomial.coeff_zero] at hc
      exact hc
    have hdeg_lt : (evalPolyVec (polyRemVec pvec c)).natDegree < d := by
      rcases Nat.eq_zero_or_pos (evalPolyVec (polyRemVec pvec c)).natDegree with h0 | hpos
      · rw [h0]
        exact hd1
      · have hcoeff_ne :
            (evalPolyVec (polyRemVec pvec c)).coeff
              (evalPolyVec (polyRemVec pvec c)).natDegree ≠ 0 :=
          Polynomial.leadingCoeff_ne_zero.mpr hpoly_ne
        rw [coeff_evalPolyVec] at hcoeff_ne
        by_contra hge
        by_cases hlt : (evalPolyVec (polyRemVec pvec c)).natDegree < n + 1
        · simp only [hlt, ↓reduceDIte] at hcoeff_ne
          exact hcoeff_ne (hrem_above _ (not_lt.mp hge))
        · simp only [hlt, ↓reduceDIte] at hcoeff_ne
          exact hcoeff_ne rfl
    have hdeg_le : d ≤ (evalPolyVec (polyRemVec pvec c)).natDegree :=
      Polynomial.natDegree_le_of_dvd hdvd_r hpoly_ne
    omega
  rw [irreducible_iff]
  refine ⟨?_, ?_⟩
  · intro hu
    have hdeg : p.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · intro q r hqr
    have hq0 : q ≠ 0 := by
      rintro rfl
      rw [zero_mul] at hqr
      exact hp0 hqr
    have hr0 : r ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hqr
      exact hp0 hqr
    have hdeg_sum : q.natDegree + r.natDegree = n := by
      rw [← Polynomial.natDegree_mul hq0 hr0, ← hqr, hpdeg]
    by_cases hqdeg : q.natDegree = 0
    · left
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
    · by_cases hrdeg : r.natDegree = 0
      · right
        have hlc : r.coeff 0 = 1 := by
          have hne : r.coeff 0 ≠ 0 := by
            rw [← hrdeg]
            exact Polynomial.leadingCoeff_ne_zero.mpr hr0
          generalize r.coeff 0 = x at hne ⊢
          fin_cases x
          · exact False.elim (hne rfl)
          · rfl
        have hr1 : r = 1 := by
          rw [Polynomial.eq_C_of_natDegree_eq_zero hrdeg, hlc, map_one]
        rw [hr1]
        exact isUnit_one
      · exfalso
        have hhalf : q.natDegree ≤ n / 2 ∨ r.natDegree ≤ n / 2 := by omega
        rcases hhalf with hqhalf | hrhalf
        · exact hnot_dvd hq0 (Nat.pos_of_ne_zero hqdeg) hqhalf ⟨r, hqr⟩
        · exact hnot_dvd hr0 (Nat.pos_of_ne_zero hrdeg) hrhalf ⟨q, hqr.trans (mul_comm q r)⟩

private def irredPoly3Vec : PolyVec 4 := ![1, 1, 0, 1]
private def irredPoly4Vec : PolyVec 5 := ![1, 1, 0, 0, 1]
private def irredPoly5Vec : PolyVec 6 := ![1, 0, 1, 0, 0, 1]
private def irredPoly6Vec : PolyVec 7 := ![1, 1, 0, 0, 0, 0, 1]
private def irredPoly7Vec : PolyVec 8 := ![1, 1, 0, 0, 0, 0, 0, 1]

private lemma irredPoly3_eq_evalPolyVec : irredPoly3 = evalPolyVec irredPoly3Vec := by
  simp only [irredPoly3_def, evalPolyVec, Fin.sum_univ_four]
  simp [irredPoly3Vec]
  ring

private lemma irredPoly4_eq_evalPolyVec : irredPoly4 = evalPolyVec irredPoly4Vec := by
  simp only [irredPoly4_def, evalPolyVec, Fin.sum_univ_five]
  simp [irredPoly4Vec]
  ring

private lemma irredPoly5_eq_evalPolyVec : irredPoly5 = evalPolyVec irredPoly5Vec := by
  simp only [irredPoly5_def, evalPolyVec, Fin.sum_univ_six]
  simp [irredPoly5Vec]
  ring

private lemma irredPoly6_eq_evalPolyVec : irredPoly6 = evalPolyVec irredPoly6Vec := by
  simp only [irredPoly6_def, evalPolyVec, Fin.sum_univ_seven]
  simp [irredPoly6Vec]
  ring

private lemma irredPoly7_eq_evalPolyVec : irredPoly7 = evalPolyVec irredPoly7Vec := by
  simp only [irredPoly7_def, evalPolyVec, Fin.sum_univ_eight]
  simp [irredPoly7Vec]
  ring

private lemma rem3_1 : ∀ c : PolyVec 1, polyRemVec irredPoly3Vec c ≠ 0 := by decide
private lemma rem4_1 : ∀ c : PolyVec 1, polyRemVec irredPoly4Vec c ≠ 0 := by decide
private lemma rem4_2 : ∀ c : PolyVec 2, polyRemVec irredPoly4Vec c ≠ 0 := by decide
private lemma rem5_1 : ∀ c : PolyVec 1, polyRemVec irredPoly5Vec c ≠ 0 := by decide
private lemma rem5_2 : ∀ c : PolyVec 2, polyRemVec irredPoly5Vec c ≠ 0 := by decide
private lemma rem6_1 : ∀ c : PolyVec 1, polyRemVec irredPoly6Vec c ≠ 0 := by decide
private lemma rem6_2 : ∀ c : PolyVec 2, polyRemVec irredPoly6Vec c ≠ 0 := by decide
private lemma rem6_3 : ∀ c : PolyVec 3, polyRemVec irredPoly6Vec c ≠ 0 := by decide
private lemma rem7_1 : ∀ c : PolyVec 1, polyRemVec irredPoly7Vec c ≠ 0 := by decide
private lemma rem7_2 : ∀ c : PolyVec 2, polyRemVec irredPoly7Vec c ≠ 0 := by decide
private lemma rem7_3 : ∀ c : PolyVec 3, polyRemVec irredPoly7Vec c ≠ 0 := by decide

/-- Irreducibility of `m_3(x) = x^3 + x + 1` over `\mathbb{F}_2`. -/
theorem irreducible_irredPoly3 : Irreducible irredPoly3 := by
  refine irreducible_of_polyRemVec_ne_zero (by decide) irredPoly3 irredPoly3Vec
    irredPoly3_eq_evalPolyVec rfl fun d hd1 hd2 c ↦ ?_
  interval_cases d
  exact rem3_1 c

/-- Irreducibility of `m_4(x) = x^4 + x + 1` over `\mathbb{F}_2`. -/
theorem irreducible_irredPoly4 : Irreducible irredPoly4 := by
  refine irreducible_of_polyRemVec_ne_zero (by decide) irredPoly4 irredPoly4Vec
    irredPoly4_eq_evalPolyVec rfl fun d hd1 hd2 c ↦ ?_
  interval_cases d
  · exact rem4_1 c
  · exact rem4_2 c

/-- Irreducibility of `m_5(x) = x^5 + x^2 + 1` over `\mathbb{F}_2`. -/
theorem irreducible_irredPoly5 : Irreducible irredPoly5 := by
  refine irreducible_of_polyRemVec_ne_zero (by decide) irredPoly5 irredPoly5Vec
    irredPoly5_eq_evalPolyVec rfl fun d hd1 hd2 c ↦ ?_
  interval_cases d
  · exact rem5_1 c
  · exact rem5_2 c

/-- Irreducibility of `m_6(x) = x^6 + x + 1` over `\mathbb{F}_2`. -/
theorem irreducible_irredPoly6 : Irreducible irredPoly6 := by
  refine irreducible_of_polyRemVec_ne_zero (by decide) irredPoly6 irredPoly6Vec
    irredPoly6_eq_evalPolyVec rfl fun d hd1 hd2 c ↦ ?_
  interval_cases d
  · exact rem6_1 c
  · exact rem6_2 c
  · exact rem6_3 c

/-- Irreducibility of `m_7(x) = x^7 + x + 1` over `\mathbb{F}_2`. -/
theorem irreducible_irredPoly7 : Irreducible irredPoly7 := by
  refine irreducible_of_polyRemVec_ne_zero (by decide) irredPoly7 irredPoly7Vec
    irredPoly7_eq_evalPolyVec rfl fun d hd1 hd2 c ↦ ?_
  interval_cases d
  · exact rem7_1 c
  · exact rem7_2 c
  · exact rem7_3 c

end DefiningPolynomials

/-! ### 2. Exact Stabilizer Orders in Table 1 (`\label{tab:aes-exact-verification}`) -/

section Table1StabilizerOrders

/-- Exact stabilizer order `|\mathrm{Stab}(S_{\mathrm{AES}})| = 1`
(`arXiv:2609.13644v1`, Table 1, `\label{tab:aes-exact-verification}`). -/
theorem natCard_linearStabilizer_aesSBox :
    Nat.card (linearStabilizer aesSBox) = 1 := by
  rw [linearStabilizer_aesSBox]
  exact Nat.card_unique

/-- Exact stabilizer order `|\mathrm{Stab}(A_{\mathrm{AES}} \circ J_8)| = 1`
(`arXiv:2609.13644v1`, Table 1, `\label{tab:aes-exact-verification}`). -/
theorem natCard_linearStabilizer_aesLinearMap_comp_fieldInv :
    Nat.card (linearStabilizer (transformedInv aesLinearMap 0)) = 1 := by
  rw [linearStabilizer_aesLinearMap_comp_fieldInv]
  exact Nat.card_unique

private lemma frobeniusAlgHom_pow_aesField_apply (r : ℕ) (x : AESField) :
    ((FiniteField.frobeniusAlgHom (ZMod 2) AESField ^ r) x) =
      (frobEquiv AESField ^ r) x := by
  induction r generalizing x with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', AlgHom.mul_apply, FiniteField.coe_frobeniusAlgHom, ZMod.card, ih,
      pow_succ', mul_apply_eq_comp, frobEquiv_apply]

private lemma frobEquiv_pow_aesField_injective :
    Function.Injective (fun r : Fin 8 ↦ frobEquiv AESField ^ r.val) := by
  intro i j hij
  dsimp only at hij
  have halg :
      FiniteField.frobeniusAlgHom (ZMod 2) AESField ^ i.val =
        FiniteField.frobeniusAlgHom (ZMod 2) AESField ^ j.val :=
    AlgHom.ext fun x ↦ by
      rw [frobeniusAlgHom_pow_aesField_apply, frobeniusAlgHom_pow_aesField_apply, hij]
  let idx : Fin 8 ≃ Fin (Module.finrank (ZMod 2) AESField) :=
    finCongr finrank_aesField.symm
  have hbij := (FiniteField.bijective_frobeniusAlgHom_pow (ZMod 2) AESField).1
  exact idx.injective (hbij halg)

/-- Explicit bijection `Fin 8 ≃ \mathrm{Stab}(J_8)` sending `r \mapsto \sigma^r`. -/
noncomputable def finEightEquivLinearStabilizerFieldInv :
    Fin 8 ≃ linearStabilizer (fieldInv (F := AESField)) where
  toFun r :=
    ⟨frobEquiv AESField ^ r.val,
      (mem_linearStabilizer_fieldInv_iff (by rw [finrank_aesField]; decide) _).mpr
        ⟨r.val, by rw [finrank_aesField]; exact r.isLt, rfl⟩⟩
  invFun T :=
    let h :=
      (mem_linearStabilizer_fieldInv_iff (by rw [finrank_aesField]; decide) T.1).mp T.2
    ⟨Classical.choose h, finrank_aesField ▸ (Classical.choose_spec h).1⟩
  left_inv r := by
    dsimp only
    let h :=
      (mem_linearStabilizer_fieldInv_iff (by rw [finrank_aesField]; decide)
        (frobEquiv AESField ^ r.val)).mp
        ((mem_linearStabilizer_fieldInv_iff (by rw [finrank_aesField]; decide) _).mpr
          ⟨r.val, by rw [finrank_aesField]; exact r.isLt, rfl⟩)
    exact frobEquiv_pow_aesField_injective (Classical.choose_spec h).2.symm
  right_inv T := by
    ext x
    dsimp only
    let h :=
      (mem_linearStabilizer_fieldInv_iff (by rw [finrank_aesField]; decide) T.1).mp T.2
    exact congrFun (congrArg DFunLike.coe (Classical.choose_spec h).2.symm) x

/-- Exact stabilizer order `|\mathrm{Stab}(J_8)| = 8`
(`arXiv:2609.13644v1`, Table 1, `\label{tab:aes-exact-verification}`). -/
theorem natCard_linearStabilizer_fieldInv_aesField :
    Nat.card (linearStabilizer (fieldInv (F := AESField))) = 8 := by
  rw [← Nat.card_congr finEightEquivLinearStabilizerFieldInv, Nat.card_fin]

end Table1StabilizerOrders

/-! ### 3. Exact General Linear Group Orders in Table 2 (`\label{tab:exact-probabilities}`) -/

section Table2GroupOrders

/-- Exact general linear group order `|\mathrm{GL}_3(\mathbb{F}_2)| = 168`
(`arXiv:2609.13644v1`, Table 2, `\label{tab:exact-probabilities}`). -/
theorem natCard_gl_three_zmod2 :
    Nat.card (Matrix.GeneralLinearGroup (Fin 3) (ZMod 2)) = 168 := by
  rw [Matrix.card_GL_field, ZMod.card, Fin.prod_univ_three]
  norm_num

/-- Exact general linear group order `|\mathrm{GL}_4(\mathbb{F}_2)| = 20{,}160`
(`arXiv:2609.13644v1`, Table 2, `\label{tab:exact-probabilities}`). -/
theorem natCard_gl_four_zmod2 :
    Nat.card (Matrix.GeneralLinearGroup (Fin 4) (ZMod 2)) = 20160 := by
  rw [Matrix.card_GL_field, ZMod.card, Fin.prod_univ_four]
  norm_num

/-- Exact general linear group order `|\mathrm{GL}_5(\mathbb{F}_2)| = 9{,}999{,}360`
(`arXiv:2609.13644v1`, Table 2, `\label{tab:exact-probabilities}`). -/
theorem natCard_gl_five_zmod2 :
    Nat.card (Matrix.GeneralLinearGroup (Fin 5) (ZMod 2)) = 9999360 := by
  rw [Matrix.card_GL_field, ZMod.card, Fin.prod_univ_five]
  norm_num

end Table2GroupOrders

end Papers.arxiv_2609_13644

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shruthi C. Bhat, B. R. Srivatsa Kumar, "On
   new identities connecting Ramanujan-Göllnitz-Gordon continued fraction and Ramanujan's
   continued fraction of order four", arXiv:2603.29284, https://arxiv.org/abs/2603.29284.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.QCalculus.QGauss
public import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic

import PaperLib.Analysis.QCalculus.Summation
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.Normed.Field.Instances
import TauCeti.Analysis.Complex.UpperHalfPlane.Exp
import TauCeti.Analysis.SpecialFunctions.QPochhammer
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Ramanujan Theta Functions, Lebesgue's Identity, Dedekind Eta Bridges, and RGGCF Preliminaries

Foundational theta-series, $q$-series, and modular-function preliminaries for `arXiv:2603.29284v2`
(`arXiv:2603.29284`), formalized under standard Lean axioms on `TauCeti.qPochhammer`,
`TauCeti.qPochhammerInf`, `QCalculus`, and `ModularForm.eta`.

## Main declarations

* `ramanujanF`, `ramanujanPhi`, `ramanujanPsi`, `ramanujanF_eq_qPochhammerInf`,
  `ramanujanPhi_eq_tsum`, `ramanujanPsi_eq_tsum_nat`, `ramanujanF_mul_ramanujanPsi`,
  `ramanujanF_add_neg`, `ramanujanF_sub_neg`, `ramanujanF_neg_neg`.
* `hasSum_lebesgue_complex`, `tsum_lebesgue_complex`, `qParam`, `eta_eq_qPochhammerInf`,
  `qPochhammerInf_neg_sq_eq_eta`.
* `ramanujanH_sq`, `ramanujanH`, `ramanujanH_sq_eq`, `ramanujanI`, `ramanujanI_eq_qPochhammerInf`,
  `ramanujanH_inv_add_self`, `ramanujanH_inv_sub_self`.

## Source correspondence

* `Identities_on_RGGCF_and_RCF_4_ArXiv_2.tex`
  (`arXiv:2603.29284v2`):
  `\eqref{id1}`, `\eqref{de}`, `\eqref{f1}`--`\eqref{f4}`, Lebesgue's identity, `\eqref{H}`,
  `\eqref{I}`, `\eqref{H+H}`, and `\eqref{H-H}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_29284

open Complex
open scoped Real

/-! ### Private arithmetic and analytic helpers -/

section Helpers

private lemma two_dvd_mul_add_one (j : ℤ) : 2 ∣ j * (j + 1) := by
  rw [mul_comm]; simpa using (Int.even_mul_pred_self (j + 1)).two_dvd
private def triPosNat (j : ℤ) : ℕ := (j * (j + 1) / 2).toNat
private def triNegNat (j : ℤ) : ℕ := (j * (j - 1) / 2).toNat
private lemma coe_triPosNat (j : ℤ) : (triPosNat j : ℤ) = j * (j + 1) / 2 := Int.toNat_of_nonneg
  (Int.ediv_nonneg (by rcases le_or_gt 0 j with _ | _ <;> nlinarith) (by norm_num))
private lemma coe_triNegNat (j : ℤ) : (triNegNat j : ℤ) = j * (j - 1) / 2 :=
  Int.toNat_of_nonneg (Int.ediv_nonneg (by rcases le_or_gt 1 j with _ | _ <;>
    [nlinarith; exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)]) (by norm_num))
private lemma triPos_add_triNeg (j : ℤ) : j * (j + 1) / 2 + j * (j - 1) / 2 = j ^ 2 := by
  linarith [Int.mul_ediv_cancel' (two_dvd_mul_add_one j),
    Int.mul_ediv_cancel' (Int.even_mul_pred_self j).two_dvd]
private lemma triPos_eq_triNeg_add (j : ℤ) : j * (j + 1) / 2 = j * (j - 1) / 2 + j := by
  linarith [Int.mul_ediv_cancel' (two_dvd_mul_add_one j),
    Int.mul_ediv_cancel' (Int.even_mul_pred_self j).two_dvd]
private lemma triPos_pos_of_ne (j : ℤ) (h0 : j ≠ 0) (h1 : j ≠ -1) : 0 < j * (j + 1) / 2 := by
  have hle : 2 ≤ j * (j + 1) := by
    rcases le_or_gt 1 j with _ | _
    · nlinarith
    · have : j ≤ -2 := by omega
      nlinarith
  omega
private lemma tri_two_mul (k : ℤ) : triPosNat (2 * k) = 3 * triPosNat k + triNegNat k ∧
    triNegNat (2 * k) = triPosNat k + 3 * triNegNat k := by
  constructor <;> zify [coe_triPosNat, coe_triNegNat] <;> linarith
    [Int.mul_ediv_cancel' (two_dvd_mul_add_one k),
     Int.mul_ediv_cancel' (two_dvd_mul_add_one (2 * k)),
     Int.mul_ediv_cancel' (Int.even_mul_pred_self k).two_dvd,
     Int.mul_ediv_cancel' (Int.even_mul_pred_self (2 * k)).two_dvd]
private lemma tri_one_sub_two_mul (k : ℤ) :
    (1 - 2 * k) * (1 - 2 * k + 1) / 2 = 1 + 5 * (k * (k - 1) / 2) - k * (k + 1) / 2 ∧
      triNegNat (1 - 2 * k) = triPosNat k + 3 * triNegNat k := by
  refine ⟨?_, ?_⟩ <;> [skip; zify [coe_triPosNat, coe_triNegNat]] <;> linarith
    [Int.mul_ediv_cancel' (two_dvd_mul_add_one k),
     Int.mul_ediv_cancel' (Int.even_mul_pred_self k).two_dvd,
     Int.mul_ediv_cancel' (two_dvd_mul_add_one (1 - 2 * k)),
     Int.mul_ediv_cancel' (Int.even_mul_pred_self (1 - 2 * k)).two_dvd]
private lemma neg_zpow_mul_neg_zpow (γ δ : ℂ) (j : ℤ) :
    (-γ) ^ (j * (j + 1) / 2) * (-δ) ^ (j * (j - 1) / 2) =
      (-1 : ℂ) ^ j * (γ ^ (j * (j + 1) / 2) * δ ^ (j * (j - 1) / 2)) := by
  rw [neg_eq_neg_one_mul γ, neg_eq_neg_one_mul δ, mul_zpow, mul_zpow]
  have hpar : (-1 : ℂ) ^ (j * (j + 1) / 2) * (-1 : ℂ) ^ (j * (j - 1) / 2) = (-1 : ℂ) ^ j := by
    rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), triPos_add_triNeg]
    obtain ⟨m, hm⟩ := (Int.even_mul_pred_self j).two_dvd
    rw [show j ^ 2 = j + 2 * m by linear_combination hm, zpow_add₀ (by norm_num),
      zpow_mul, show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, mul_one]
  linear_combination (γ ^ (j * (j + 1) / 2) * δ ^ (j * (j - 1) / 2)) * hpar
private lemma norm_sq_lt_one {q : ℂ} (hq : ‖q‖ < 1) : ‖q ^ 2‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
private lemma norm_pow_lt_one_of_pos {q : ℂ} (hq : ‖q‖ < 1) {n : ℕ} (hn : n ≠ 0) : ‖q ^ n‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hn
private lemma two_mul_choose_two (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd
private lemma two_mul_tri_nat (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))
private lemma neg_one_pow_mul_self (m : ℕ) : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by
  rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
private lemma qPochhammerInf_self_eq_tprod {q : ℂ} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf q q = ∏' n : ℕ, (1 - q ^ (n + 1)) := by
  rw [TauCeti.qPochhammerInf_def, show (∏' n : ℕ, (1 - q ^ (n + 1) * q)) =
      ∏' n : ℕ, (1 - q ^ (n + 1 + 1)) from tprod_congr fun n ↦ by rw [← pow_succ],
    tprod_eq_zero_mul' (f := fun n : ℕ ↦ 1 - q ^ (n + 1))
      ((TauCeti.multipliable_one_sub_pow_mul hq q).congr fun n ↦ by rw [pow_succ q (n + 1)])]; simp
private lemma qPochhammerInf_neg_sq_eq_tprod {q : ℂ} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf (-(q ^ 2)) (q ^ 2) = ∏' n : ℕ, (1 + (q ^ 2) ^ (n + 1)) := by
  rw [TauCeti.qPochhammerInf_def, show (∏' n : ℕ, (1 - (q ^ 2) ^ (n + 1) * -(q ^ 2))) =
      ∏' n : ℕ, (1 + (q ^ 2) ^ (n + 1 + 1)) from tprod_congr fun n ↦ by rw [pow_succ]; ring,
    tprod_eq_zero_mul' (f := fun n : ℕ ↦ 1 + (q ^ 2) ^ (n + 1))
      ((TauCeti.multipliable_one_sub_pow_mul (norm_sq_lt_one hq) (-(q ^ 2))).congr
        fun n ↦ by rw [pow_succ]; ring)]; simp

end Helpers

/-! ### Ramanujan's general theta function $f(\gamma, \delta)$ -/

section RamanujanF

/-- Ramanujan's general theta function
$f(\gamma, \delta) = \sum_{j \in \mathbb{Z}} \gamma^{j(j+1)/2} \delta^{j(j-1)/2}$. -/
noncomputable def ramanujanF (γ δ : ℂ) : ℂ :=
  ∑' j : ℤ, γ ^ (j * (j + 1) / 2) * δ ^ (j * (j - 1) / 2)
/-- Defining bilateral `tsum` formula for `ramanujanF`. -/
theorem ramanujanF_def (γ δ : ℂ) :
    ramanujanF γ δ = ∑' j : ℤ, γ ^ (j * (j + 1) / 2) * δ ^ (j * (j - 1) / 2) := by rfl
/-- Symmetry $f(\gamma, \delta) = f(\delta, \gamma)$ via reindexing $j \mapsto -j$. -/
theorem ramanujanF_symm (γ δ : ℂ) : ramanujanF γ δ = ramanujanF δ γ := by
  rw [ramanujanF_def, ramanujanF_def, ← (Equiv.neg ℤ).tsum_eq]; refine tsum_congr fun j ↦ ?_
  rw [Equiv.neg_apply, show (-j) * (-j + 1) / 2 = j * (j - 1) / 2 by congr 1; ring,
    show (-j) * (-j - 1) / 2 = j * (j + 1) / 2 by congr 1; ring, mul_comm]
/-- Left zero evaluation $f(0, \delta) = 1 + \delta$. -/
@[simp] theorem ramanujanF_zero_left (δ : ℂ) : ramanujanF 0 δ = 1 + δ := by
  rw [ramanujanF_def, tsum_eq_sum (s := ({0, -1} : Finset ℤ))]
  · simp [show (0 : ℤ) ≠ -1 by decide]
  · intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    rw [zero_zpow _ (triPos_pos_of_ne j hj.1 hj.2).ne', zero_mul]
/-- Right zero evaluation $f(\gamma, 0) = 1 + \gamma$. -/
@[simp] theorem ramanujanF_zero_right (γ : ℂ) : ramanujanF γ 0 = 1 + γ := by
  rw [ramanujanF_symm, ramanujanF_zero_left]

/-- Absolute summability of `ramanujanF γ δ` when $\lVert \gamma \delta \rVert < 1$. -/
theorem summable_norm_ramanujanF {γ δ : ℂ} (h : ‖γ * δ‖ < 1) :
    Summable fun j : ℤ ↦ ‖γ ^ (j * (j + 1) / 2) * δ ^ (j * (j - 1) / 2)‖ := by
  by_cases hγ : γ = 0
  · subst hγ; refine summable_of_ne_finset_zero (s := ({0, -1} : Finset ℤ)) fun j hj ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    rw [zero_zpow _ (triPos_pos_of_ne j hj.1 hj.2).ne', zero_mul, norm_zero]
  · refine (QCalculus.summable_norm_jacobi_triple_product h hγ).congr fun j ↦ ?_
    rw [norm_mul, norm_mul, show ‖(-1 : ℂ) ^ j‖ = 1 by rw [norm_zpow, norm_neg, norm_one, one_zpow],
      one_mul, ← norm_mul, mul_zpow, show γ ^ (j * (j - 1) / 2) * δ ^ (j * (j - 1) / 2) * γ ^ j =
        (γ ^ (j * (j - 1) / 2) * γ ^ j) * δ ^ (j * (j - 1) / 2) by ring,
      ← zpow_add₀ hγ, ← triPos_eq_triNeg_add]

/-- Summability of the defining series of `ramanujanF γ δ` for $\lVert \gamma \delta \rVert < 1$. -/
theorem summable_ramanujanF {γ δ : ℂ} (h : ‖γ * δ‖ < 1) :
    Summable fun j : ℤ ↦ γ ^ (j * (j + 1) / 2) * δ ^ (j * (j - 1) / 2) :=
  (summable_norm_ramanujanF h).of_norm

/-- Jacobi triple product factorization of `ramanujanF` for $\lVert \gamma \delta \rVert < 1$. -/
theorem ramanujanF_eq_qPochhammerInf {γ δ : ℂ} (h : ‖γ * δ‖ < 1) : ramanujanF γ δ =
    TauCeti.qPochhammerInf (-γ) (γ * δ) * TauCeti.qPochhammerInf (-δ) (γ * δ) *
      TauCeti.qPochhammerInf (γ * δ) (γ * δ) := by
  by_cases hγ : γ = 0
  · subst hγ; simp
  · have hjtp := QCalculus.tsum_jacobi_triple_product_pos h hγ
    rw [show -(γ * δ) / γ = -δ by field_simp [hγ]] at hjtp
    rw [show ramanujanF γ δ = ∑' j : ℤ, (γ * δ) ^ (j * (j - 1) / 2) * γ ^ j by
        rw [ramanujanF_def]; refine tsum_congr fun j ↦ ?_
        rw [mul_zpow, triPos_eq_triNeg_add j, zpow_add₀ hγ]; ring, hjtp]; ring

/-- Nonvanishing of `ramanujanF γ δ` for $\lVert \gamma \delta \rVert < 1$ when its outer
factors are nonzero. -/
theorem ramanujanF_ne_zero {γ δ : ℂ} (h : ‖γ * δ‖ < 1)
    (hγ : TauCeti.qPochhammerInf (-γ) (γ * δ) ≠ 0)
    (hδ : TauCeti.qPochhammerInf (-δ) (γ * δ) ≠ 0) : ramanujanF γ δ ≠ 0 := by
  rw [ramanujanF_eq_qPochhammerInf h]
  exact mul_ne_zero (mul_ne_zero hγ hδ) (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one h h)

/-- Nonvanishing of `ramanujanF γ δ` when $\lVert \gamma \rVert < 1$ and
$\lVert \delta \rVert < 1$. -/
theorem ramanujanF_ne_zero_of_norm_lt_one {γ δ : ℂ} (hγ : ‖γ‖ < 1) (hδ : ‖δ‖ < 1) :
    ramanujanF γ δ ≠ 0 := by
  have h : ‖γ * δ‖ < 1 := by
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg δ) hγ.le).trans_lt hδ
  exact ramanujanF_ne_zero h (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one h (by rwa [norm_neg]))
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one h (by rwa [norm_neg]))

end RamanujanF

/-! ### Ramanujan's theta functions $\varphi(q)$ and $\psi(q)$ -/

section PhiPsi

/-- Ramanujan's theta function $\varphi(q) = f(q, q)$. -/
noncomputable def ramanujanPhi (q : ℂ) : ℂ := ramanujanF q q
/-- Defining relation $\varphi(q) = f(q, q)$. -/
theorem ramanujanPhi_def (q : ℂ) : ramanujanPhi q = ramanujanF q q := by rfl
/-- Evaluation $\varphi(0) = 1$. -/
@[simp] theorem ramanujanPhi_zero : ramanujanPhi 0 = 1 := by simp [ramanujanPhi_def]
/-- Ramanujan's theta function $\psi(q) = f(q, q^3)$. -/
noncomputable def ramanujanPsi (q : ℂ) : ℂ := ramanujanF q (q ^ 3)
/-- Defining relation $\psi(q) = f(q, q^3)$. -/
theorem ramanujanPsi_def (q : ℂ) : ramanujanPsi q = ramanujanF q (q ^ 3) := by rfl
/-- Evaluation $\psi(0) = 1$. -/
@[simp] theorem ramanujanPsi_zero : ramanujanPsi 0 = 1 := by simp [ramanujanPsi_def]

/-- Infinite $q$-Pochhammer quotient $\varphi(q) = (-q; -q)_\infty / (q; -q)_\infty$. -/
theorem ramanujanPhi_eq_qPochhammerInf {q : ℂ} (hq : ‖q‖ < 1) :
    ramanujanPhi q = TauCeti.qPochhammerInf (-q) (-q) / TauCeti.qPochhammerInf q (-q) := by
  have hqneg : ‖-q‖ < 1 := by rwa [norm_neg]
  have heven := QCalculus.qPochhammerInf_eq_mul_even_odd (-q) hqneg
  have hrec := QCalculus.qPochhammerInf_neg_mul_odd_eq_one hqneg
  rw [show (-q) ^ 2 = q * q by ring, show -q * -q = q * q by ring] at heven
  rw [neg_neg, show (-q) ^ 2 = q * q by ring] at hrec
  rw [ramanujanPhi_def, ramanujanF_eq_qPochhammerInf (by simpa [sq] using norm_sq_lt_one hq),
    eq_div_iff (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hqneg hq),
    show TauCeti.qPochhammerInf (-q) (q * q) * TauCeti.qPochhammerInf (-q) (q * q) *
        TauCeti.qPochhammerInf (q * q) (q * q) * TauCeti.qPochhammerInf q (-q) =
      (TauCeti.qPochhammerInf (-q) (q * q) * TauCeti.qPochhammerInf (q * q) (q * q)) *
        (TauCeti.qPochhammerInf q (-q) * TauCeti.qPochhammerInf (-q) (q * q)) by ring,
    ← heven, hrec, mul_one]

/-- Bilateral power-series expansion $\varphi(q) = \sum_{j \in \mathbb{Z}} q^{j^2}$. -/
theorem ramanujanPhi_eq_tsum (q : ℂ) : ramanujanPhi q = ∑' j : ℤ, q ^ (j ^ 2) := by
  rw [ramanujanPhi_def, ramanujanF_def]; refine tsum_congr fun j ↦ ?_
  rw [← coe_triPosNat j, ← coe_triNegNat j, zpow_natCast, zpow_natCast, ← pow_add,
    ← zpow_natCast]; congr 1; push_cast [coe_triPosNat, coe_triNegNat]; exact triPos_add_triNeg j

/-- Nonvanishing of $\varphi(q)$ on the open unit disc $\lVert q \rVert < 1$. -/
theorem ramanujanPhi_ne_zero {q : ℂ} (hq : ‖q‖ < 1) : ramanujanPhi q ≠ 0 :=
  ramanujanPhi_eq_qPochhammerInf hq ▸ div_ne_zero
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (by rwa [norm_neg]) (by rwa [norm_neg]))
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (by rwa [norm_neg]) hq)

/-- Infinite $q$-Pochhammer quotient $\psi(q) = (q^2; q^2)_\infty / (q; q^2)_\infty$. -/
theorem ramanujanPsi_eq_qPochhammerInf {q : ℂ} (hq : ‖q‖ < 1) : ramanujanPsi q =
    TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) / TauCeti.qPochhammerInf q (q ^ 2) := by
  have hq2 := norm_sq_lt_one hq
  have hneg := QCalculus.qPochhammerInf_eq_mul_even_odd (-q) hq2
  have hev := QCalculus.qPochhammerInf_eq_mul_even_odd (q ^ 2) hq2
  have hsq := QCalculus.qPochhammerInf_sq_eq_mul_neg q hq2
  rw [show (q ^ 2) ^ 2 = q ^ 4 by ring, show -q * q ^ 2 = -(q ^ 3) by ring] at hneg
  rw [show (q ^ 2) ^ 2 = q ^ 4 by ring, show q ^ 2 * q ^ 2 = q ^ 4 by ring] at hev
  rw [show (q ^ 2) ^ 2 = q ^ 4 by ring] at hsq
  rw [ramanujanPsi_def, ramanujanF_eq_qPochhammerInf (by
      rw [show q * q ^ 3 = q ^ 4 by ring]; exact norm_pow_lt_one_of_pos hq (by norm_num)),
    show q * q ^ 3 = q ^ 4 by ring, eq_comm,
    div_eq_iff (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq), hev, hsq, ← hneg]; ring

private def natEquivInt : ℕ ≃ ℤ where
  toFun n := if n % 2 = 0 then -((n / 2 : ℕ) : ℤ) else ((n / 2 + 1 : ℕ) : ℤ)
  invFun j := if 0 < j then 2 * j.toNat - 1 else 2 * j.natAbs
  left_inv n := by dsimp only; split_ifs <;> omega
  right_inv j := by dsimp only; split_ifs <;> omega
private lemma natEquivInt_tri (n : ℕ) :
    triPosNat (natEquivInt n) + 3 * triNegNat (natEquivInt n) = n * (n + 1) / 2 := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [show natEquivInt (2 * k) = -(k : ℤ) by simp [natEquivInt]]
    zify [coe_triPosNat, coe_triNegNat]
    have ht : (2 : ℤ) * ((2 * k) * (2 * k + 1) / 2 : ℕ) =
        ((2 * k : ℕ) : ℤ) * (((2 * k : ℕ) : ℤ) + 1) := by exact_mod_cast two_mul_tri_nat (2 * k)
    push_cast at ht
    linarith [Int.mul_ediv_cancel' (two_dvd_mul_add_one (-(k : ℤ))),
      Int.mul_ediv_cancel' (Int.even_mul_pred_self (-(k : ℤ))).two_dvd]
  · rw [show natEquivInt (2 * k + 1) = ((k + 1 : ℕ) : ℤ) by
      change (if (2 * k + 1) % 2 = 0 then _ else _) = _
      rw [ite_eq_right_iff.mpr fun h ↦ by omega, show (2 * k + 1) / 2 = k by omega]]
    zify [coe_triPosNat, coe_triNegNat]
    have ht : (2 : ℤ) * ((2 * k + 1) * (2 * k + 1 + 1) / 2 : ℕ) =
        ((2 * k + 1 : ℕ) : ℤ) * (((2 * k + 1 : ℕ) : ℤ) + 1) := by
      exact_mod_cast two_mul_tri_nat (2 * k + 1)
    have h1 := Int.mul_ediv_cancel' (two_dvd_mul_add_one ((k + 1 : ℕ) : ℤ))
    have h2 := Int.mul_ediv_cancel' (Int.even_mul_pred_self ((k + 1 : ℕ) : ℤ)).two_dvd
    push_cast at h1 h2 ht ⊢; linarith

/-- One-sided triangular-number series expansion $\psi(q) = \sum_{j = 0}^\infty q^{j(j+1)/2}$. -/
theorem ramanujanPsi_eq_tsum_nat (q : ℂ) : ramanujanPsi q = ∑' j : ℕ, q ^ (j * (j + 1) / 2) := by
  rw [ramanujanPsi_def, ramanujanF_def, ← natEquivInt.tsum_eq]; refine tsum_congr fun n ↦ ?_
  rw [← coe_triPosNat (natEquivInt n), ← coe_triNegNat (natEquivInt n), zpow_natCast, zpow_natCast,
    ← pow_mul, ← pow_add, natEquivInt_tri]

/-- Nonvanishing of $\psi(q)$ on the open unit disc $\lVert q \rVert < 1$. -/
theorem ramanujanPsi_ne_zero {q : ℂ} (hq : ‖q‖ < 1) : ramanujanPsi q ≠ 0 :=
  ramanujanPsi_eq_qPochhammerInf hq ▸ div_ne_zero
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (norm_sq_lt_one hq) (norm_sq_lt_one hq))
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (norm_sq_lt_one hq) hq)

end PhiPsi

/-! ### Bivariate theta identities -/

section ThetaIdentities

/-- Multiplication identity $f(\gamma, \gamma\delta^2) f(\delta, \gamma^2\delta) =
f(\gamma, \delta) \psi(\gamma\delta)$ for $\lVert \gamma \delta \rVert < 1$. -/
theorem ramanujanF_mul_ramanujanPsi {γ δ : ℂ} (h : ‖γ * δ‖ < 1) :
    ramanujanF γ (γ * δ ^ 2) * ramanujanF δ (γ ^ 2 * δ) =
      ramanujanF γ δ * ramanujanPsi (γ * δ) := by
  have hsq : γ * (γ * δ ^ 2) = (γ * δ) ^ 2 ∧ δ * (γ ^ 2 * δ) = (γ * δ) ^ 2 := ⟨by ring, by ring⟩
  have he1 := QCalculus.qPochhammerInf_eq_mul_even_odd (-γ) h
  have he2 := QCalculus.qPochhammerInf_eq_mul_even_odd (-δ) h
  have heq := QCalculus.qPochhammerInf_eq_mul_even_odd (γ * δ) h
  rw [show -γ * (γ * δ) = -(γ ^ 2 * δ) by ring] at he1
  rw [show -δ * (γ * δ) = -(γ * δ ^ 2) by ring] at he2
  rw [show γ * δ * (γ * δ) = (γ * δ) ^ 2 by ring] at heq
  rw [ramanujanF_eq_qPochhammerInf (by rw [hsq.1]; exact norm_sq_lt_one h),
    ramanujanF_eq_qPochhammerInf (by rw [hsq.2]; exact norm_sq_lt_one h),
    ramanujanF_eq_qPochhammerInf h, ramanujanPsi_eq_qPochhammerInf h, hsq.1, hsq.2, he1, he2, heq,
    mul_div_assoc', eq_div_iff (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (norm_sq_lt_one h) h)]
  ring

/-- Even-index dissection $f(\gamma, \delta) + f(-\gamma, -\delta) =
2 f(\gamma^3 \delta, \gamma \delta^3)$ for $\lVert \gamma \delta \rVert < 1$. -/
theorem ramanujanF_add_neg {γ δ : ℂ} (h : ‖γ * δ‖ < 1) :
    ramanujanF γ δ + ramanujanF (-γ) (-δ) = 2 * ramanujanF (γ ^ 3 * δ) (γ * δ ^ 3) := by
  rw [ramanujanF_def, ramanujanF_def, ← (summable_ramanujanF h).tsum_add
    (summable_ramanujanF (by simpa only [neg_mul_neg] using h : ‖(-γ) * (-δ)‖ < 1))]
  have hsupp : Function.support (fun j : ℤ ↦ γ ^ (j * (j + 1) / 2) * δ ^ (j * (j - 1) / 2) +
      (-γ) ^ (j * (j + 1) / 2) * (-δ) ^ (j * (j - 1) / 2)) ⊆
      Set.range (fun k : ℤ ↦ 2 * k) := fun j hj ↦ by
    by_contra hnot; apply hj; dsimp only; rw [neg_zpow_mul_neg_zpow]
    have hodd : j % 2 = 1 := by by_contra hne; exact hnot ⟨j / 2, by dsimp only; omega⟩
    rw [show j = 2 * (j / 2) + 1 by omega, zpow_add₀ (by norm_num), zpow_mul,
      show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, one_mul, zpow_one]; ring
  rw [← (mul_right_injective₀ (by norm_num : (2 : ℤ) ≠ 0)).tsum_eq hsupp, ramanujanF_def,
    ← tsum_mul_left]; refine tsum_congr fun k ↦ ?_
  rw [neg_zpow_mul_neg_zpow, show (-1 : ℂ) ^ (2 * k) = 1 by rw [zpow_mul,
      show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow], one_mul, ← coe_triPosNat (2 * k),
    ← coe_triNegNat (2 * k), ← coe_triPosNat k, ← coe_triNegNat k, zpow_natCast, zpow_natCast,
    zpow_natCast, zpow_natCast, (tri_two_mul k).1, (tri_two_mul k).2]
  simp only [pow_add, mul_pow, pow_mul]; ring

/-- Odd-index dissection $f(\gamma, \delta) - f(-\gamma, -\delta) =
2 \gamma f(\delta / \gamma, \gamma^5 \delta^3)$ for $\lVert \gamma \delta \rVert < 1$,
$\gamma \ne 0$. -/
theorem ramanujanF_sub_neg {γ δ : ℂ} (h : ‖γ * δ‖ < 1) (hγ : γ ≠ 0) :
    ramanujanF γ δ - ramanujanF (-γ) (-δ) = 2 * γ * ramanujanF (δ / γ) (γ ^ 5 * δ ^ 3) := by
  rw [ramanujanF_def, ramanujanF_def, ← (summable_ramanujanF h).tsum_sub
    (summable_ramanujanF (by simpa only [neg_mul_neg] using h : ‖(-γ) * (-δ)‖ < 1))]
  let e : ℤ → ℤ := fun k ↦ 1 - 2 * k
  have hsupp : Function.support (fun j : ℤ ↦ γ ^ (j * (j + 1) / 2) * δ ^ (j * (j - 1) / 2) -
      (-γ) ^ (j * (j + 1) / 2) * (-δ) ^ (j * (j - 1) / 2)) ⊆ Set.range e := fun j hj ↦ by
    by_contra hnot; apply hj; dsimp only; rw [neg_zpow_mul_neg_zpow]
    have heven : j % 2 = 0 := by by_contra hne; exact hnot ⟨(1 - j) / 2, by dsimp only [e]; omega⟩
    rw [show j = 2 * (j / 2) by omega, zpow_mul,
      show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow]; ring
  have he : Function.Injective e := fun a b hab ↦ by dsimp only [e] at hab; omega
  rw [← he.tsum_eq hsupp, ramanujanF_def, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_; dsimp only [e]
  rw [neg_zpow_mul_neg_zpow, show (-1 : ℂ) ^ (1 - 2 * k) = -1 by rw [zpow_sub₀ (by norm_num),
      zpow_one, zpow_mul, show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, div_one],
    ← coe_triPosNat k, ← coe_triNegNat k, ← coe_triNegNat (1 - 2 * k), zpow_natCast, zpow_natCast,
    zpow_natCast, (tri_one_sub_two_mul k).2, div_pow, mul_pow, ← pow_mul, ← pow_mul, pow_add δ,
    show γ ^ ((1 - 2 * k) * (1 - 2 * k + 1) / 2) =
        γ * (γ ^ triPosNat k)⁻¹ * γ ^ (5 * triNegNat k) by
      rw [(tri_one_sub_two_mul k).1, ← coe_triPosNat k, ← coe_triNegNat k, zpow_sub₀ hγ,
        zpow_add₀ hγ, zpow_one, show (5 * (triNegNat k : ℤ)) = ((5 * triNegNat k : ℕ) : ℤ) by
          push_cast; ring, zpow_natCast, zpow_natCast]; ring]; ring

/-- Reflected theta identity $f(-\gamma, -\delta) =
f(\gamma^3 \delta, \gamma \delta^3) - \gamma f(\delta / \gamma, \gamma^5 \delta^3)$. -/
theorem ramanujanF_neg_neg {γ δ : ℂ} (h : ‖γ * δ‖ < 1) (hγ : γ ≠ 0) :
    ramanujanF (-γ) (-δ) =
      ramanujanF (γ ^ 3 * δ) (γ * δ ^ 3) - γ * ramanujanF (δ / γ) (γ ^ 5 * δ ^ 3) := by
  linear_combination (ramanujanF_add_neg h - ramanujanF_sub_neg h hγ) / 2

end ThetaIdentities

/-! ### Analytic Lebesgue identity -/

section Lebesgue

private lemma inv_qPochhammer_self_le {q : ℂ} (hq : ‖q‖ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ‖(TauCeti.qPochhammer q q n)⁻¹‖ ≤ C := by
  have hqinf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  refine ⟨2 * Real.exp (‖q‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖, by positivity, fun n ↦ ?_⟩
  rw [show (TauCeti.qPochhammer q q n)⁻¹ = TauCeti.qPochhammerInf (q * q ^ n) q /
      TauCeti.qPochhammerInf q q by
    rw [eq_div_iff hqinf, TauCeti.qPochhammerInf_eq_qPochhammer_mul hq q n]
    field_simp [QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq n], norm_div]
  have hqn_le : ‖q * q ^ n‖ ≤ 1 := by
    rw [norm_mul, norm_pow]; exact (mul_le_of_le_one_left (pow_nonneg (norm_nonneg q) n)
      hq.le).trans (pow_le_one₀ (norm_nonneg q) hq.le)
  refine div_le_div_of_nonneg_right ((TauCeti.norm_qPochhammerInf_le hq (q * q ^ n)).trans
    (mul_le_mul ((norm_sub_le (1 : ℂ) (q * q ^ n)).trans (by rw [norm_one]; linarith))
      (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
        (mul_le_of_le_one_right (norm_nonneg q) hqn_le) (by linarith)))
      (Real.exp_nonneg _) (by positivity))) (norm_nonneg _)
private lemma choose_two_add_tri (k m : ℕ) :
    k.choose 2 + (k + m) * (k + m + 1) / 2 = k ^ 2 + k * m + m * (m + 1) / 2 := by
  have h1 := two_mul_choose_two k; have h2 := two_mul_tri_nat (k + m); have h3 := two_mul_tri_nat m
  cases k with | zero => simp at h2 h3 ⊢ | succ k => simp at h1; nlinarith
private lemma lebesgue_triangular_sum {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {F : ℕ → ℕ → E} (hF : Summable fun p : ℕ × ℕ ↦ ‖F (p.1 + p.2) p.1‖) :
    (∑' j : ℕ, ∑ k ∈ Finset.range (j + 1), F j k) = ∑' k : ℕ, ∑' m : ℕ, F (k + m) k := by
  let g : ℕ × ℕ → E := fun p ↦ if p.2 ≤ p.1 then F p.1 p.2 else 0
  have hinj : Function.Injective (fun p : ℕ × ℕ ↦ (p.1 + p.2, p.1)) := fun ⟨_, _⟩ ⟨_, _⟩ hp ↦ by
    simp only [Prod.mk.injEq] at hp; exact Prod.ext hp.2 (by omega)
  have hsupp : ∀ p : ℕ × ℕ, p ∉ Set.range (fun q : ℕ × ℕ ↦ (q.1 + q.2, q.1)) → g p = 0 := by
    rintro ⟨j, k⟩ hne; by_cases hkj : k ≤ j
    · exact (hne ⟨(k, j - k), Prod.ext (Nat.add_sub_of_le hkj) rfl⟩).elim
    · exact ite_eq_right_iff.mpr fun h ↦ (hkj h).elim
  have hdiag : ∀ p : ℕ × ℕ, g (p.1 + p.2, p.1) = F (p.1 + p.2) p.1 := fun p ↦
    ite_eq_left_iff.mpr fun h ↦ (h (Nat.le_add_right p.1 p.2)).elim
  have hgs : Summable g := (hinj.summable_iff hsupp).mp (hF.of_norm.congr fun p ↦ (hdiag p).symm)
  have hrow : ∀ j : ℕ, (∑' k : ℕ, g (j, k)) = ∑ k ∈ Finset.range (j + 1), F j k := fun j ↦ by
    rw [tsum_eq_sum (s := Finset.range (j + 1))]
    · exact Finset.sum_congr rfl fun k hk ↦
        ite_eq_left_iff.mpr fun h ↦ (h (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).elim
    · exact fun k hk ↦ ite_eq_right_iff.mpr fun h ↦
        (hk (Finset.mem_range.mpr (Nat.lt_succ_of_le h))).elim
  rw [tsum_congr fun j ↦ (hrow j).symm, ← hgs.tsum_prod,
    ← hinj.tsum_eq (fun p hp ↦ by_contra fun h ↦ hp (hsupp p h)), tsum_congr hdiag,
    hF.of_norm.tsum_prod]

/-- Absolute summability of the Lebesgue $q$-series for $\lVert q \rVert < 1$, $z \in \mathbb{C}$.
-/
theorem summable_norm_lebesgue_complex {q : ℂ} (hq : ‖q‖ < 1) (z : ℂ) : Summable fun j : ℕ ↦
    ‖TauCeti.qPochhammer (-z) q j / TauCeti.qPochhammer q q j * q ^ (j * (j + 1) / 2)‖ := by
  obtain ⟨C, _, hC⟩ := inv_qPochhammer_self_le hq
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
    ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left (Real.exp (‖z‖ / (1 - ‖q‖)) * C))
  have h1 : ‖TauCeti.qPochhammer (-z) q j‖ ≤ Real.exp (‖z‖ / (1 - ‖q‖)) := by
    simpa only [norm_neg] using QCalculus.norm_qPochhammer_le_exp (-z) hq j
  have h2 := hC j
  have h3 : ‖q ^ (j * (j + 1) / 2)‖ ≤ ‖q‖ ^ j := by
    rw [norm_pow]; refine pow_le_pow_of_le_one (norm_nonneg q) hq.le ?_
    have ht := two_mul_tri_nat j; cases j with | zero => simp | succ m => nlinarith
  rw [div_eq_mul_inv, norm_mul, norm_mul]; gcongr

/-- Analytic Lebesgue identity (`HasSum` form) for $\lVert q \rVert < 1$ and $z \in \mathbb{C}$. -/
theorem hasSum_lebesgue_complex {q : ℂ} (hq : ‖q‖ < 1) (z : ℂ) : HasSum
    (fun j : ℕ ↦ TauCeti.qPochhammer (-z) q j / TauCeti.qPochhammer q q j * q ^ (j * (j + 1) / 2))
    (TauCeti.qPochhammerInf (-z * q) (q ^ 2) / TauCeti.qPochhammerInf q (q ^ 2)) := by
  let F : ℕ → ℕ → ℂ := fun j k ↦ q ^ (k.choose 2 + j * (j + 1) / 2) * z ^ k /
    (TauCeti.qPochhammer q q k * TauCeti.qPochhammer q q (j - k))
  have hterm : ∀ j : ℕ, TauCeti.qPochhammer (-z) q j / TauCeti.qPochhammer q q j *
      q ^ (j * (j + 1) / 2) = ∑ k ∈ Finset.range (j + 1), F j k := fun j ↦ by
    rw [QCalculus.qPochhammer_eq_sum_qBinom (-z) q j, Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one hq
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), neg_eq_neg_one_mul z, mul_pow]
    dsimp only [F]; rw [pow_add q]
    field_simp [QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq j,
      QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq k,
      QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq (j - k)]
    linear_combination (q ^ k.choose 2 * q ^ (j * (j + 1) / 2) * z ^ k) * neg_one_pow_mul_self k
  have hF_sum : Summable fun p : ℕ × ℕ ↦ ‖F (p.1 + p.2) p.1‖ := by
    obtain ⟨C, _, hC⟩ := inv_qPochhammer_self_le hq
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_)
      (((QCalculus.summable_norm_euler_qPochhammerInf hq z).mul_left
        (Real.exp (‖q‖ / (1 - ‖q‖)) * C ^ 2)).mul_of_nonneg
        (summable_geometric_of_lt_one (norm_nonneg q) hq) (fun _ ↦ by positivity)
        (fun _ ↦ by positivity))
    dsimp only [F]; rw [Nat.add_sub_cancel_left, choose_two_add_tri, div_eq_mul_inv, mul_inv]
    simp only [norm_mul, norm_pow]
    have hqkm : ‖q‖ ^ (p.1 ^ 2 + p.1 * p.2 + p.2 * (p.2 + 1) / 2) ≤
        ‖q‖ ^ p.1.choose 2 * ‖q‖ ^ p.2 := by
      rw [← pow_add]; refine pow_le_pow_of_le_one (norm_nonneg q) hq.le ?_
      have hch : p.1.choose 2 ≤ p.1 ^ 2 := by
        rw [Nat.choose_two_right, sq]
        exact (Nat.div_le_self _ 2).trans (Nat.mul_le_mul_left p.1 (Nat.sub_le p.1 1))
      have hm : p.2 ≤ p.2 * (p.2 + 1) / 2 := by
        cases p.2 with | zero => simp | succ m => have ht := two_mul_tri_nat (m + 1); nlinarith
      omega
    have hterm_k : ‖q‖ ^ p.1.choose 2 * ‖z‖ ^ p.1 ≤ Real.exp (‖q‖ / (1 - ‖q‖)) *
        ‖(-1 : ℂ) ^ p.1 * q ^ p.1.choose 2 * z ^ p.1 / TauCeti.qPochhammer q q p.1‖ := by
      rw [norm_div, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
        norm_pow, mul_div_assoc', le_div_iff₀ (norm_pos_iff.mpr
          (QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq p.1))]
      simpa only [mul_comm (Real.exp _)] using
        mul_le_mul_of_nonneg_left (QCalculus.norm_qPochhammer_le_exp q hq p.1) (by positivity)
    have hc1 := hC p.1; have hc2 := hC p.2
    calc ‖q‖ ^ (p.1 ^ 2 + p.1 * p.2 + p.2 * (p.2 + 1) / 2) * ‖z‖ ^ p.1 *
          (‖(TauCeti.qPochhammer q q p.1)⁻¹‖ * ‖(TauCeti.qPochhammer q q p.2)⁻¹‖)
        ≤ (‖q‖ ^ p.1.choose 2 * ‖q‖ ^ p.2) * ‖z‖ ^ p.1 * (C * C) := by gcongr
      _ = (‖q‖ ^ p.1.choose 2 * ‖z‖ ^ p.1) * C ^ 2 * ‖q‖ ^ p.2 := by ring
      _ ≤ (Real.exp (‖q‖ / (1 - ‖q‖)) * ‖(-1 : ℂ) ^ p.1 * q ^ p.1.choose 2 * z ^ p.1 /
            TauCeti.qPochhammer q q p.1‖) * C ^ 2 * ‖q‖ ^ p.2 := by gcongr
      _ = _ := by ring
  have hinner : ∀ k : ℕ, (∑' m : ℕ, F (k + m) k) = TauCeti.qPochhammerInf (-q) q *
      ((-1 : ℂ) ^ k * (q ^ 2) ^ k.choose 2 * (-z * q) ^ k /
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) k) := fun k ↦ by
    have hfactor : ∀ m : ℕ, F (k + m) k = (z ^ k * q ^ (k ^ 2) / TauCeti.qPochhammer q q k) *
        ((-1 : ℂ) ^ m * q ^ m.choose 2 * (-(q ^ (k + 1))) ^ m / TauCeti.qPochhammer q q m) :=
      fun m ↦ by
      dsimp only [F]
      have hm_exp : m.choose 2 + (k + 1) * m = k * m + m * (m + 1) / 2 := by
        have h1 := two_mul_choose_two m; have h2 := two_mul_tri_nat m
        cases m with | zero => simp | succ m => simp at h1; nlinarith
      rw [Nat.add_sub_cancel_left, choose_two_add_tri, neg_eq_neg_one_mul (q ^ (k + 1)), mul_pow,
        ← pow_mul q (k + 1) m, add_assoc (k ^ 2) (k * m) _, ← hm_exp, pow_add q, pow_add q]
      field_simp [QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq k,
        QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq m]
      linear_combination -(q ^ (k ^ 2) * q ^ m.choose 2 * q ^ ((k + 1) * m) * z ^ k) *
        neg_one_pow_mul_self m
    rw [tsum_congr hfactor, tsum_mul_left, QCalculus.tsum_euler_qPochhammerInf hq (-(q ^ (k + 1)))]
    have hshift := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (-q) k
    rw [show -q * q ^ k = -(q ^ (k + 1)) by rw [pow_succ']; ring] at hshift
    have hnk : TauCeti.qPochhammer (-q) q k ≠ 0 := left_ne_zero_of_mul
      (hshift ▸ TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by rwa [norm_neg]))
    have hk_exp : 2 * k.choose 2 + k = k ^ 2 := by have h1 := two_mul_choose_two k; cases k with
      | zero => simp | succ k => simp at h1; linarith
    rw [show TauCeti.qPochhammerInf (-(q ^ (k + 1))) q = TauCeti.qPochhammerInf (-q) q /
          TauCeti.qPochhammer (-q) q k by rw [eq_div_iff hnk, mul_comm]; exact hshift.symm,
      QCalculus.qPochhammer_sq_sq q q k, show (-1 : ℂ) ^ k * (q ^ 2) ^ k.choose 2 * (-z * q) ^ k =
          z ^ k * q ^ (k ^ 2) by
        rw [show (-z * q : ℂ) = (-1 : ℂ) * (z * q) by ring, mul_pow, mul_pow, ← pow_mul q 2,
          ← hk_exp, pow_add q]
        linear_combination (z ^ k * q ^ (2 * k.choose 2) * q ^ k) * neg_one_pow_mul_self k]; ring
  have htsum : (∑' j : ℕ, TauCeti.qPochhammer (-z) q j / TauCeti.qPochhammer q q j *
        q ^ (j * (j + 1) / 2)) =
      TauCeti.qPochhammerInf (-z * q) (q ^ 2) / TauCeti.qPochhammerInf q (q ^ 2) := by
    rw [tsum_congr hterm, lebesgue_triangular_sum hF_sum, tsum_congr hinner, tsum_mul_left,
      QCalculus.tsum_euler_qPochhammerInf (norm_sq_lt_one hq) (-z * q),
      QCalculus.qPochhammerInf_neg_eq_inv_odd hq]; ring
  exact htsum ▸ (summable_norm_lebesgue_complex hq z).of_norm.hasSum

/-- Analytic Lebesgue identity (`tsum` form) for $\lVert q \rVert < 1$ and $z \in \mathbb{C}$. -/
theorem tsum_lebesgue_complex {q : ℂ} (hq : ‖q‖ < 1) (z : ℂ) : (∑' j : ℕ,
    TauCeti.qPochhammer (-z) q j / TauCeti.qPochhammer q q j * q ^ (j * (j + 1) / 2)) =
    TauCeti.qPochhammerInf (-z * q) (q ^ 2) / TauCeti.qPochhammerInf q (q ^ 2) :=
  (hasSum_lebesgue_complex hq z).tsum_eq
end Lebesgue

/-! ### Dedekind $\eta$ bridges -/

section DedekindEta

/-- The modular nome $q(\tau) = e^{2 \pi i \tau}$. -/
noncomputable def qParam (τ : ℂ) : ℂ := cexp (2 * π * I * τ)
/-- Defining formula for `qParam`. -/
theorem qParam_def (τ : ℂ) : qParam τ = cexp (2 * π * I * τ) := by rfl
/-- Evaluation `qParam 0 = 1`. -/
@[simp] theorem qParam_zero : qParam 0 = 1 := by simp [qParam_def]
/-- Nonvanishing of `qParam τ` for all $\tau \in \mathbb{C}$. -/
theorem qParam_ne_zero (τ : ℂ) : qParam τ ≠ 0 := Complex.exp_ne_zero _
/-- On the upper half-plane $\mathrm{Im}(\tau) > 0$, $\lVert q(\tau) \rVert < 1$. -/
theorem qParam_pos_im {τ : ℂ} (hτ : 0 < τ.im) : ‖qParam τ‖ < 1 :=
  UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨τ, hτ⟩
/-- Nonvanishing of Dedekind's $\eta(\tau)$ on the upper half-plane $\mathrm{Im}(\tau) > 0$. -/
theorem eta_ne_zero_of_im_pos {τ : ℂ} (hτ : 0 < τ.im) : _root_.ModularForm.eta τ ≠ 0 :=
  _root_.ModularForm.eta_ne_zero hτ

/-- Infinite $q$-Pochhammer product $\eta(\tau) = e^{2 \pi i \tau / 24} (q; q)_\infty$. -/
theorem eta_eq_qPochhammerInf {τ : ℂ} (hτ : 0 < τ.im) : _root_.ModularForm.eta τ =
    cexp (2 * π * I * τ / 24) * TauCeti.qPochhammerInf (cexp (2 * π * I * τ))
      (cexp (2 * π * I * τ)) := by
  rw [TauCeti.ModularForm.eta_eq_exp_mul_tprod,
    qPochhammerInf_self_eq_tprod (UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨τ, hτ⟩)]

/-- Expressing $(-q^2; q^2)_\infty$ as $e^{-2 \pi i \tau / 12} \eta(4\tau) / \eta(2\tau)$. -/
theorem qPochhammerInf_neg_sq_eq_eta {τ : ℂ} (hτ : 0 < τ.im) :
    TauCeti.qPochhammerInf (-(cexp (2 * π * I * τ)) ^ 2) ((cexp (2 * π * I * τ)) ^ 2) =
      cexp (-(2 * π * I * τ / 12)) *
        (_root_.ModularForm.eta (4 * τ) / _root_.ModularForm.eta (2 * τ)) := by
  have h2τ : 0 < (2 * τ).im := by simpa using mul_pos two_pos hτ
  have hmul := TauCeti.ModularForm.eta_two_mul h2τ
  rw [show 2 * (2 * τ) = 4 * τ by ring, show cexp (2 * π * I * (2 * τ)) = cexp (2 * π * I * τ) ^ 2
      by rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring,
    show cexp (π * I * (2 * τ) / 12) = cexp (2 * π * I * τ / 12) by congr 1; ring,
    ← qPochhammerInf_neg_sq_eq_tprod (UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨τ, hτ⟩)] at hmul
  have hexp : cexp (-(2 * π * I * τ / 12)) * cexp (2 * π * I * τ / 12) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  rw [eq_comm, mul_div_assoc', div_eq_iff (eta_ne_zero_of_im_pos h2τ), hmul]
  linear_combination (TauCeti.qPochhammerInf (-(cexp (2 * π * I * τ)) ^ 2)
    ((cexp (2 * π * I * τ)) ^ 2) * _root_.ModularForm.eta (2 * τ)) * hexp
end DedekindEta

/-! ### RGGCF $H(q)$, companion $I(q)$, and $(H \pm H)$ identities -/

section RGGCF

/-- Square-root-free Ramanujan--Göllnitz--Gordon continued fraction
$H_{\mathrm{sq}}(s) = s f(-s^2, -s^{14}) / f(-s^6, -s^{10})$. -/
noncomputable def ramanujanH_sq (s : ℂ) : ℂ :=
  s * ramanujanF (-(s ^ 2)) (-(s ^ 14)) / ramanujanF (-(s ^ 6)) (-(s ^ 10))
/-- Defining formula for `ramanujanH_sq`. -/
theorem ramanujanH_sq_def (s : ℂ) : ramanujanH_sq s =
    s * ramanujanF (-(s ^ 2)) (-(s ^ 14)) / ramanujanF (-(s ^ 6)) (-(s ^ 10)) := by rfl
/-- Evaluation `ramanujanH_sq 0 = 0`. -/
@[simp] theorem ramanujanH_sq_zero : ramanujanH_sq 0 = 0 := by simp [ramanujanH_sq_def]
/-- Ramanujan--Göllnitz--Gordon continued fraction
$H(q) = q^{1/2} f(-q, -q^7) / f(-q^3, -q^5)$. -/
noncomputable def ramanujanH (q : ℂ) : ℂ :=
    q ^ (1 / 2 : ℂ) * ramanujanF (-q) (-(q ^ 7)) / ramanujanF (-(q ^ 3)) (-(q ^ 5))
/-- Defining formula for `ramanujanH`. -/
theorem ramanujanH_def (q : ℂ) : ramanujanH q =
    q ^ (1 / 2 : ℂ) * ramanujanF (-q) (-(q ^ 7)) / ramanujanF (-(q ^ 3)) (-(q ^ 5)) := by rfl
/-- Evaluation `ramanujanH 0 = 0`. -/
@[simp] theorem ramanujanH_zero : ramanujanH 0 = 0 := by simp [ramanujanH_def]

private lemma cpow_half_sq (q : ℂ) : (q ^ (1 / 2 : ℂ)) ^ (2 : ℕ) = q := by
  rw [← Complex.cpow_nat_mul]; norm_num
private lemma ramanujanF_neg_pow_ne_zero {s : ℂ} (hs : ‖s‖ < 1) {a b : ℕ} (ha : a ≠ 0)
    (hb : b ≠ 0) : ramanujanF (-(s ^ a)) (-(s ^ b)) ≠ 0 :=
  ramanujanF_ne_zero_of_norm_lt_one (by rw [norm_neg]; exact norm_pow_lt_one_of_pos hs ha)
    (by rw [norm_neg]; exact norm_pow_lt_one_of_pos hs hb)
private lemma norm_cpow_half_pos {q : ℂ} (hq0 : 0 < ‖q‖) : 0 < ‖q ^ (1 / 2 : ℂ)‖ :=
  norm_pos_iff.mpr fun h ↦ by
    have hsq := cpow_half_sq q; rw [h, zero_pow two_ne_zero] at hsq
    exact (norm_pos_iff.mp hq0) hsq.symm
private lemma norm_cpow_half_lt_one {q : ℂ} (hq1 : ‖q‖ < 1) : ‖q ^ (1 / 2 : ℂ)‖ < 1 := by
  by_contra hge; rw [not_lt] at hge
  have hsq : 1 ≤ ‖(q ^ (1 / 2 : ℂ)) ^ 2‖ := by rw [norm_pow]; exact one_le_pow₀ hge
  rw [cpow_half_sq] at hsq; linarith

/-- Unconditional identification $H(q) = H_{\mathrm{sq}}(q^{1/2})$. -/
theorem ramanujanH_eq_ramanujanH_sq_cpow (q : ℂ) :
    ramanujanH q = ramanujanH_sq (q ^ (1 / 2 : ℂ)) := by
  rw [ramanujanH_def, ramanujanH_sq_def, show (q ^ (1 / 2 : ℂ)) ^ 14 = ((q ^ (1 / 2 : ℂ)) ^ 2) ^ 7
      by ring, show (q ^ (1 / 2 : ℂ)) ^ 6 = ((q ^ (1 / 2 : ℂ)) ^ 2) ^ 3 by ring,
    show (q ^ (1 / 2 : ℂ)) ^ 10 = ((q ^ (1 / 2 : ℂ)) ^ 2) ^ 5 by ring, cpow_half_sq q]

/-- Bridge $H(s^2) = H_{\mathrm{sq}}(s)$ whenever $(s^2)^{1/2} = s$. -/
theorem ramanujanH_of_sq_cpow {s : ℂ} (hs : (s ^ 2) ^ (1 / 2 : ℂ) = s) :
    ramanujanH (s ^ 2) = ramanujanH_sq s := by rw [ramanujanH_eq_ramanujanH_sq_cpow, hs]

/-- Bridge $H(s^2) = H_{\mathrm{sq}}(s)$ on the right half-plane $\mathrm{Re}(s) > 0$. -/
theorem ramanujanH_sq_eq {s : ℂ} (hs : 0 < s.re) : ramanujanH (s ^ 2) = ramanujanH_sq s := by
  refine ramanujanH_of_sq_cpow ?_
  rcases mul_eq_zero.mp (show ((s ^ 2) ^ (1 / 2 : ℂ) - s) * ((s ^ 2) ^ (1 / 2 : ℂ) + s) = 0 by
    linear_combination cpow_half_sq (s ^ 2)) with hsub | hadd
  · exact sub_eq_zero.mp hsub
  · exfalso; have hre : 0 ≤ ((s ^ 2) ^ (1 / 2 : ℂ)).re := by
      rw [show (1 / 2 : ℂ) = (2 : ℂ)⁻¹ by norm_num, Complex.cpow_inv_two_re]; positivity
    linarith [congrArg Complex.re (add_eq_zero_iff_eq_neg.mp hadd), Complex.neg_re s]

/-- Nonvanishing of `ramanujanH_sq s` for $0 < \lVert s \rVert < 1$. -/
theorem ramanujanH_sq_ne_zero {s : ℂ} (hs0 : 0 < ‖s‖) (hs1 : ‖s‖ < 1) : ramanujanH_sq s ≠ 0 := by
  rw [ramanujanH_sq_def]; exact div_ne_zero (mul_ne_zero (norm_pos_iff.mp hs0)
    (ramanujanF_neg_pow_ne_zero hs1 (by norm_num) (by norm_num)))
    (ramanujanF_neg_pow_ne_zero hs1 (by norm_num) (by norm_num))

/-- Nonvanishing of `ramanujanH q` for $0 < \lVert q \rVert < 1$. -/
theorem ramanujanH_ne_zero {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) : ramanujanH q ≠ 0 :=
  ramanujanH_eq_ramanujanH_sq_cpow q ▸
    ramanujanH_sq_ne_zero (norm_cpow_half_pos hq0) (norm_cpow_half_lt_one hq1)

/-- Companion quotient $I(q) = f(-q, -q^3) / f(-q^2, -q^2)$. -/
noncomputable def ramanujanI (q : ℂ) : ℂ :=
  ramanujanF (-q) (-(q ^ 3)) / ramanujanF (-(q ^ 2)) (-(q ^ 2))
/-- Defining formula for `ramanujanI`. -/
theorem ramanujanI_def (q : ℂ) :
    ramanujanI q = ramanujanF (-q) (-(q ^ 3)) / ramanujanF (-(q ^ 2)) (-(q ^ 2)) := by rfl
/-- Evaluation `ramanujanI 0 = 1`. -/
@[simp] theorem ramanujanI_zero : ramanujanI 0 = 1 := by simp [ramanujanI_def]

/-- Infinite $q$-Pochhammer quotient $I(q) = (-q^2; q^2)_\infty / (-q; q^2)_\infty$. -/
theorem ramanujanI_eq_qPochhammerInf {q : ℂ} (hq : ‖q‖ < 1) : ramanujanI q =
    TauCeti.qPochhammerInf (-(q ^ 2)) (q ^ 2) / TauCeti.qPochhammerInf (-q) (q ^ 2) := by
  have hq2 := norm_sq_lt_one hq; have hq4' := norm_pow_lt_one_of_pos hq (n := 4) (by norm_num)
  have hev := QCalculus.qPochhammerInf_eq_mul_even_odd q hq2
  have hsq := QCalculus.qPochhammerInf_sq_eq_mul_neg q hq2
  have hrec := QCalculus.qPochhammerInf_neg_mul_odd_eq_one hq2
  rw [show (q ^ 2) ^ 2 = q ^ 4 by ring, show q * q ^ 2 = q ^ 3 by ring] at hev
  rw [show (q ^ 2) ^ 2 = q ^ 4 by ring] at hsq; rw [show (q ^ 2) ^ 2 = q ^ 4 by ring, hsq] at hrec
  rw [ramanujanI_def,
    ramanujanF_eq_qPochhammerInf (by rwa [neg_mul_neg, show q * q ^ 3 = q ^ 4 by ring]),
    ramanujanF_eq_qPochhammerInf (by rwa [neg_mul_neg, show q ^ 2 * q ^ 2 = q ^ 4 by ring]),
    show -q * -(q ^ 3) = q ^ 4 by ring, show -(q ^ 2) * -(q ^ 2) = q ^ 4 by ring]
  simp only [neg_neg]; rw [← hev, hsq]
  field_simp [TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq,
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 (by rwa [norm_neg] : ‖-q‖ < 1),
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq4' hq4']
  linear_combination -hrec

/-- Nonvanishing of $I(q)$ on the open unit disc $\lVert q \rVert < 1$. -/
theorem ramanujanI_ne_zero {q : ℂ} (hq : ‖q‖ < 1) : ramanujanI q ≠ 0 :=
  ramanujanI_eq_qPochhammerInf hq ▸ div_ne_zero
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (norm_sq_lt_one hq)
      (by rw [norm_neg]; exact norm_sq_lt_one hq))
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (norm_sq_lt_one hq) (by rwa [norm_neg]))

private lemma ramanujanPsi_mul_neg_I {s : ℂ} (hs : ‖s‖ < 1) : ramanujanPsi (I * s) *
    ramanujanPsi (-I * s) = ramanujanPhi (s ^ 2) * ramanujanF (-(s ^ 2)) (-(s ^ 6)) := by
  have hq := norm_sq_lt_one hs; have hqneg : ‖-(s ^ 2)‖ < 1 := by rwa [norm_neg]
  have hq4_lt := norm_pow_lt_one_of_pos hs (n := 4) (by norm_num)
  have his_sq : (I * s) ^ 2 = -(s ^ 2) := by rw [mul_pow, I_sq]; ring
  rw [ramanujanPsi_eq_qPochhammerInf (by simpa [norm_mul, norm_I] using hs),
    ramanujanPsi_eq_qPochhammerInf (by simpa [norm_mul, norm_neg, norm_I] using hs), his_sq,
    show (-I * s) ^ 2 = -(s ^ 2) by rw [mul_pow, neg_sq, I_sq]; ring,
    ramanujanPhi_eq_qPochhammerInf hq,
    ramanujanF_eq_qPochhammerInf (by rw [neg_mul_neg, show s ^ 2 * s ^ 6 = s ^ 8 by ring]
                                     exact norm_pow_lt_one_of_pos hs (n := 8) (by norm_num)),
    show -(s ^ 2) * -(s ^ 6) = s ^ 8 by ring]; simp only [neg_neg]
  have hsq := QCalculus.qPochhammerInf_sq_eq_mul_neg (I * s) hqneg
  rw [his_sq, show (-(s ^ 2)) ^ 2 = s ^ 4 by ring, show -(I * s) = -I * s by ring] at hsq
  have hev1 := QCalculus.qPochhammerInf_eq_mul_even_odd (-(s ^ 2)) hqneg
  have hev2 := QCalculus.qPochhammerInf_eq_mul_even_odd (s ^ 2) hq4_lt
  have hev3 := QCalculus.qPochhammerInf_eq_mul_even_odd (s ^ 2) hqneg
  have hev4 := QCalculus.qPochhammerInf_eq_mul_even_odd (s ^ 4) hq4_lt
  have hrec := QCalculus.qPochhammerInf_neg_mul_odd_eq_one hq4_lt
  rw [show (-(s ^ 2)) ^ 2 = s ^ 4 by ring, show -(s ^ 2) * -(s ^ 2) = s ^ 4 by ring] at hev1
  rw [show s ^ 2 * s ^ 4 = s ^ 6 by ring] at hev2
  rw [show (-(s ^ 2)) ^ 2 = s ^ 4 by ring, show s ^ 2 * -(s ^ 2) = -(s ^ 4) by ring] at hev3
  rw [show s ^ 4 * s ^ 4 = s ^ 8 by ring] at hev4
  rw [show (s ^ 4) ^ 2 = s ^ 8 by ring] at hev2 hev4 hrec
  rw [div_mul_div_comm, ← hsq, hev1, ← hev2]
  field_simp [TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq4_lt hqneg,
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hqneg hq]
  rw [hev3, sq, hev4]
  linear_combination (TauCeti.qPochhammerInf (s ^ 4) (s ^ 8) *
    TauCeti.qPochhammerInf (s ^ 8) (s ^ 8) ^ 2 * TauCeti.qPochhammerInf (s ^ 2) (s ^ 4)) *
    sub_eq_zero.mpr hrec

/-- Reciprocal sum identity for $H_{\mathrm{sq}}$: for $0 < \lVert s \rVert < 1$,
$H_{\mathrm{sq}}(s)^{-1} + H_{\mathrm{sq}}(s) = \varphi(s^2) / (s \psi(s^8))$. -/
theorem ramanujanH_inv_add_self_sq {s : ℂ} (hs0 : 0 < ‖s‖) (hs1 : ‖s‖ < 1) :
    (ramanujanH_sq s)⁻¹ + ramanujanH_sq s = ramanujanPhi (s ^ 2) / (s * ramanujanPsi (s ^ 8)) := by
  have hs_ne : s ≠ 0 := norm_pos_iff.mp hs0; have hx_ne := mul_ne_zero I_ne_zero hs_ne
  have h1 : ‖(I * s) * (I * s) ^ 3‖ < 1 := by
    rw [norm_mul, norm_pow, norm_mul, norm_I, one_mul, ← pow_succ', ← norm_pow]
    exact norm_pow_lt_one_of_pos hs1 (n := 4) (by norm_num)
  have hadd := ramanujanF_add_neg h1; have hsub := ramanujanF_sub_neg h1 hx_ne
  have hpsi1 : ramanujanF (I * s) ((I * s) ^ 3) = ramanujanPsi (I * s) := rfl
  have hpsi2 : ramanujanF (-(I * s)) (-((I * s) ^ 3)) = ramanujanPsi (-I * s) := by
    rw [ramanujanPsi_def, show (-I * s) ^ 3 = -((I * s) ^ 3) by ring,
      show -I * s = -(I * s) by ring]
  have hI2 : (I * s) ^ 2 = -(s ^ 2) := by rw [mul_pow, I_sq]; ring
  rw [hpsi1, hpsi2, show (I * s) ^ 3 * (I * s) ^ 3 = ((I * s) ^ 2) ^ 3 by ring, hI2,
    show (-(s ^ 2)) ^ 3 = -(s ^ 6) by ring, show (I * s) * ((I * s) ^ 3) ^ 3 = ((I * s) ^ 2) ^ 5
      by ring, hI2, show (-(s ^ 2)) ^ 5 = -(s ^ 10) by ring] at hadd
  rw [hpsi1, hpsi2, show (I * s) ^ 3 / (I * s) = (I * s) ^ 2 by field_simp [hx_ne], hI2,
    show (I * s) ^ 5 * ((I * s) ^ 3) ^ 3 = ((I * s) ^ 2) ^ 7 by ring, hI2,
    show (-(s ^ 2)) ^ 7 = -(s ^ 14) by ring] at hsub
  have hsq_id : ramanujanF (-(s ^ 6)) (-(s ^ 10)) ^ 2 + s ^ 2 * ramanujanF (-(s ^ 2))
      (-(s ^ 14)) ^ 2 = ramanujanPhi (s ^ 2) * ramanujanF (-(s ^ 2)) (-(s ^ 6)) := by
    have h4 : (2 * ramanujanF (-(s ^ 6)) (-(s ^ 10))) ^ 2 -
        (2 * (I * s) * ramanujanF (-(s ^ 2)) (-(s ^ 14))) ^ 2 =
        4 * (ramanujanPsi (I * s) * ramanujanPsi (-I * s)) := by rw [← hadd, ← hsub]; ring
    rw [ramanujanPsi_mul_neg_I hs1] at h4; simp only [mul_pow, I_sq] at h4
    exact mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) (by linear_combination h4)
  have hf1 := ramanujanF_mul_ramanujanPsi (γ := -(s ^ 2)) (δ := -(s ^ 6)) (by
    rw [neg_mul_neg, show s ^ 2 * s ^ 6 = s ^ 8 by ring]
    exact norm_pow_lt_one_of_pos hs1 (n := 8) (by norm_num))
  rw [show -(s ^ 2) * (-(s ^ 6)) ^ 2 = -(s ^ 14) by ring, show (-(s ^ 2)) ^ 2 * -(s ^ 6) =
    -(s ^ 10) by ring, neg_mul_neg, show s ^ 2 * s ^ 6 = s ^ 8 by ring] at hf1
  rw [ramanujanH_sq_def, inv_div]
  field_simp [hs_ne, ramanujanF_neg_pow_ne_zero hs1 (a := 2) (b := 14) (by norm_num) (by norm_num),
    ramanujanF_neg_pow_ne_zero hs1 (a := 6) (b := 10) (by norm_num) (by norm_num),
    ramanujanPsi_ne_zero (norm_pow_lt_one_of_pos hs1 (n := 8) (by norm_num))]
  linear_combination congrArg (· * ramanujanPsi (s ^ 8)) hsq_id -
    congrArg (ramanujanPhi (s ^ 2) * ·) hf1

/-- Reciprocal sum identity for $H$: for $0 < \lVert q \rVert < 1$,
$H(q)^{-1} + H(q) = \varphi(q) / (q^{1/2} \psi(q^4))$. -/
theorem ramanujanH_inv_add_self {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    (ramanujanH q)⁻¹ + ramanujanH q =
      ramanujanPhi q / (q ^ (1 / 2 : ℂ) * ramanujanPsi (q ^ 4)) := by
  have h := ramanujanH_inv_add_self_sq (norm_cpow_half_pos hq0) (norm_cpow_half_lt_one hq1)
  rwa [← ramanujanH_eq_ramanujanH_sq_cpow, show (q ^ (1 / 2 : ℂ)) ^ 8 = ((q ^ (1 / 2 : ℂ)) ^ 2) ^ 4
      by ring, cpow_half_sq q] at h

private lemma ramanujanPhi_mul_neg {x : ℂ} (hx : ‖x‖ < 1) :
    ramanujanPhi x * ramanujanPhi (-x) = ramanujanPhi (-(x ^ 2)) ^ 2 := by
  have hxn : ‖-x‖ < 1 := by rwa [norm_neg]
  have hx2 : ‖-(x ^ 2)‖ < 1 := by rw [norm_neg]; exact norm_sq_lt_one hx
  rw [ramanujanPhi_eq_qPochhammerInf hx, ramanujanPhi_eq_qPochhammerInf hxn,
    ramanujanPhi_eq_qPochhammerInf hx2]; simp only [neg_neg]
  rw [div_mul_div_comm, div_pow, div_eq_div_iff
    (mul_ne_zero (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hxn hx)
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hx hxn))
    (pow_ne_zero 2 (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (norm_sq_lt_one hx) hx2))]
  have h1 := QCalculus.qPochhammerInf_eq_mul_even_odd (-x) hxn
  have h2 := QCalculus.qPochhammerInf_eq_mul_even_odd x hx
  have h3 := QCalculus.qPochhammerInf_eq_mul_even_odd x hxn
  have h4 := QCalculus.qPochhammerInf_eq_mul_even_odd (-x) hx
  rw [show (-x) ^ 2 = x ^ 2 by ring, show -x * -x = x ^ 2 by ring] at h1
  rw [show x * x = x ^ 2 by ring] at h2
  rw [show (-x) ^ 2 = x ^ 2 by ring, show x * -x = -(x ^ 2) by ring] at h3
  rw [show -x * x = -(x ^ 2) by ring] at h4; rw [h1, h2, h3, h4]; ring
private lemma ramanujanF_one_left {y : ℂ} (hy : ‖y‖ < 1) : ramanujanF 1 y = 2 * ramanujanPsi y := by
  rw [ramanujanF_eq_qPochhammerInf (by simpa using hy), one_mul, ramanujanPsi_eq_qPochhammerInf hy]
  have hsh := TauCeti.qPochhammerInf_eq_mul_shift hy (-1 : ℂ)
  rw [show (1 - (-1 : ℂ)) = 2 by norm_num, neg_one_mul] at hsh
  rw [hsh, mul_div_assoc',
    eq_div_iff (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (norm_sq_lt_one hy) hy),
    show 2 * TauCeti.qPochhammerInf (-y) y * TauCeti.qPochhammerInf (-y) y *
        TauCeti.qPochhammerInf y y * TauCeti.qPochhammerInf y (y ^ 2) =
      2 * (TauCeti.qPochhammerInf y y * TauCeti.qPochhammerInf (-y) y) *
        (TauCeti.qPochhammerInf (-y) y * TauCeti.qPochhammerInf y (y ^ 2)) by ring,
    ← QCalculus.qPochhammerInf_sq_eq_mul_neg y hy,
    QCalculus.qPochhammerInf_neg_mul_odd_eq_one hy, mul_one]
private lemma ramanujanPhi_sq_sub_four_mul_psi_sq {q : ℂ} (hq : ‖q‖ < 1) :
    ramanujanPhi q ^ 2 - 4 * q * ramanujanPsi (q ^ 4) ^ 2 = ramanujanPhi (q ^ 2) ^ 2 := by
  by_cases hq0 : q = 0
  · subst hq0; simp
  · have hs := cpow_half_sq q; let x : ℂ := I * q ^ (1 / 2 : ℂ)
    have hx : ‖x‖ < 1 := by simpa [x, norm_mul, norm_I] using norm_cpow_half_lt_one hq
    have hx_ne : x ≠ 0 :=
      mul_ne_zero I_ne_zero fun h ↦ hq0 (by rw [← hs, h, zero_pow two_ne_zero])
    have hx2 : x ^ 2 = -q := by dsimp only [x]; rw [mul_pow, I_sq, hs]; ring
    have hp := ramanujanF_add_neg (by simpa [sq] using norm_sq_lt_one hx : ‖x * x‖ < 1)
    have hm := ramanujanF_sub_neg (by simpa [sq] using norm_sq_lt_one hx : ‖x * x‖ < 1) hx_ne
    have hprod := ramanujanPhi_mul_neg hx
    rw [show x ^ 3 * x = (x ^ 2) ^ 2 by ring, show x * x ^ 3 = (x ^ 2) ^ 2 by ring, hx2,
      show (-q) ^ 2 = q ^ 2 by ring] at hp
    rw [div_self hx_ne, show x ^ 5 * x ^ 3 = (x ^ 2) ^ 4 by ring, hx2,
      show (-q) ^ 4 = q ^ 4 by ring,
      ramanujanF_one_left (norm_pow_lt_one_of_pos hq (n := 4) (by norm_num))] at hm
    rw [hx2, neg_neg, ramanujanPhi_def, ramanujanPhi_def] at hprod
    have h4 : (ramanujanF x x + ramanujanF (-x) (-x)) ^ 2 -
        (ramanujanF x x - ramanujanF (-x) (-x)) ^ 2 =
        4 * (ramanujanF x x * ramanujanF (-x) (-x)) := by ring
    rw [hp, hm, hprod, ← ramanujanPhi_def (q ^ 2), show (2 * x * (2 * ramanujanPsi (q ^ 4))) ^ 2 =
        16 * x ^ 2 * ramanujanPsi (q ^ 4) ^ 2 by ring, hx2] at h4
    exact mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) (by linear_combination -h4)
private lemma isPreconnected_ball_diff_zero : IsPreconnected (Metric.ball (0 : ℂ) 1 \ {0}) := by
  let f : ℂ → ℂ := fun τ ↦ cexp (2 * π * I * τ)
  have him : f '' UpperHalfPlane.upperHalfPlaneSet = Metric.ball (0 : ℂ) 1 \ {0} := by
    ext s; simp only [Set.mem_image, UpperHalfPlane.upperHalfPlaneSet, Set.mem_ofPred_eq,
      Set.mem_sdiff, Metric.mem_ball, dist_zero_right, Set.mem_singleton_iff]
    refine ⟨fun ⟨τ, hτ, h⟩ ↦ h ▸ ⟨UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨τ, hτ⟩,
        Complex.exp_ne_zero _⟩, fun ⟨hs1, hs0⟩ ↦ ⟨Complex.log s / (2 * π * I), ?_, ?_⟩⟩
    · rw [show (Complex.log s / (2 * π * I)).im = -Real.log ‖s‖ / (2 * π) by
          rw [div_eq_mul_inv, mul_inv, inv_I, show Complex.log s * ((2 * ↑π)⁻¹ * -I) =
            -((2 * π : ℝ)⁻¹ : ℂ) * I * Complex.log s by push_cast; ring]
          simp [Complex.log_re]; ring]
      exact div_pos (neg_pos.mpr (Real.log_neg (norm_pos_iff.mpr hs0) hs1)) (by positivity)
    · dsimp only [f]
      rw [mul_div_cancel₀ _ (by simp [Real.pi_ne_zero, I_ne_zero]), Complex.exp_log hs0]
  have hconv : Convex ℝ UpperHalfPlane.upperHalfPlaneSet := fun z hz w hw a b ha hb hab ↦ by
    simp only [UpperHalfPlane.upperHalfPlaneSet, Set.mem_ofPred_eq, Complex.add_im,
      Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero] at hz hw ⊢
    rcases eq_or_lt_of_le ha with rfl | _ <;> nlinarith
  rw [← him]; exact hconv.isPreconnected.image f (by fun_prop)
private lemma differentiableOn_qPochhammerInf_comp {U : Set ℂ} (hU : IsOpen U) {a r : ℂ → ℂ}
    (ha : DifferentiableOn ℂ a U) (hr : DifferentiableOn ℂ r U) (hr_lt : ∀ s ∈ U, ‖r s‖ < 1) :
    DifferentiableOn ℂ (fun s ↦ TauCeti.qPochhammerInf (a s) (r s)) U :=
  ((differentiableOn_const 1).sub ha).mul
    (TauCeti.differentiableOn_tprod_one_sub_pow_mul hU hr hr_lt ha)
private lemma differentiableOn_ramanujanF_smul_pow {c d : ℂ} (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1)
    {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : DifferentiableOn ℂ
    (fun s : ℂ ↦ ramanujanF (c * s ^ a) (d * s ^ b)) (Metric.ball (0 : ℂ) 1 \ {0}) := by
  let U : Set ℂ := Metric.ball (0 : ℂ) 1 \ {0}
  have hU : IsOpen U := Metric.isOpen_ball.sdiff isClosed_singleton
  have hlt : ∀ s ∈ U, ‖(c * s ^ a) * (d * s ^ b)‖ < 1 := fun s hs ↦ by
    have hs1 : ‖s‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hs.1
    calc ‖(c * s ^ a) * (d * s ^ b)‖ = ‖c‖ * ‖d‖ * ‖s ^ (a + b)‖ := by
          rw [show (c * s ^ a) * (d * s ^ b) = c * d * s ^ (a + b) by rw [pow_add]; ring,
            norm_mul, norm_mul]
      _ ≤ 1 * ‖s ^ (a + b)‖ := mul_le_mul ((mul_le_of_le_one_left (norm_nonneg d) hc).trans hd)
          le_rfl (norm_nonneg _) zero_le_one
      _ < 1 := by rw [one_mul]; exact norm_pow_lt_one_of_pos hs1 (n := a + b) (by omega)
  have fa : DifferentiableOn ℂ (fun s : ℂ ↦ c * s ^ a) U :=
    (differentiableOn_const c).mul (differentiableOn_id.pow a)
  have fb : DifferentiableOn ℂ (fun s : ℂ ↦ d * s ^ b) U :=
    (differentiableOn_const d).mul (differentiableOn_id.pow b)
  refine (((differentiableOn_qPochhammerInf_comp hU fa.neg (fa.mul fb) hlt).mul
    (differentiableOn_qPochhammerInf_comp hU fb.neg (fa.mul fb) hlt)).mul
    (differentiableOn_qPochhammerInf_comp hU (fa.mul fb) (fa.mul fb) hlt)).congr fun s hs ↦ ?_
  simp only [Pi.mul_apply, Pi.neg_apply]; exact ramanujanF_eq_qPochhammerInf (hlt s hs)
private lemma tendsto_qPochhammerInf_one {a r : ℂ → ℂ}
    (ha : Filter.Tendsto a (nhdsWithin 0 {0}ᶜ) (nhds 0))
    (hr : Filter.Tendsto r (nhdsWithin 0 {0}ᶜ) (nhds 0)) : Filter.Tendsto
    (fun t ↦ TauCeti.qPochhammerInf (a t) (r t)) (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
  simp_rw [TauCeti.qPochhammerInf_def]
  simpa using (tendsto_const_nhds.sub ha).mul
    (TauCeti.tendsto_tprod_one_sub_pow_mul hr (by simpa using hr.mul ha))
private lemma tendsto_pow_nhdsWithin_zero {m : ℕ} (hm : 1 ≤ m) :
    Filter.Tendsto (fun t : ℂ ↦ t ^ m) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
  simpa [zero_pow (by omega : m ≠ 0)] using
    ((continuous_pow m).tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
private lemma tendsto_ramanujanF_smul_pow (c d : ℂ) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Filter.Tendsto (fun t : ℂ ↦ ramanujanF (c * t ^ a) (d * t ^ b))
      (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
  have ha0 : Filter.Tendsto (fun t : ℂ ↦ c * t ^ a) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_pow_nhdsWithin_zero ha)
  have hb0 : Filter.Tendsto (fun t : ℂ ↦ d * t ^ b) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_pow_nhdsWithin_zero hb)
  have hab : Filter.Tendsto (fun t : ℂ ↦ (c * t ^ a) * (d * t ^ b))
      (nhdsWithin 0 {0}ᶜ) (nhds 0) := by simpa using ha0.mul hb0
  have hev : ∀ᶠ t in nhdsWithin (0 : ℂ) {0}ᶜ, ‖(c * t ^ a) * (d * t ^ b)‖ < 1 :=
    hab.norm.eventually (gt_mem_nhds (by norm_num))
  have hprod := ((tendsto_qPochhammerInf_one (by simpa using ha0.neg :
      Filter.Tendsto (fun t : ℂ ↦ -(c * t ^ a)) _ _) hab).mul
    (tendsto_qPochhammerInf_one (by simpa using hb0.neg :
      Filter.Tendsto (fun t : ℂ ↦ -(d * t ^ b)) _ _) hab)).mul
    (tendsto_qPochhammerInf_one hab hab)
  rw [mul_one, mul_one] at hprod; refine Filter.Tendsto.congr' ?_ hprod
  filter_upwards [hev] with t ht; exact (ramanujanF_eq_qPochhammerInf ht).symm

/-- Reciprocal difference identity for $H_{\mathrm{sq}}$: for $0 < \lVert s \rVert < 1$,
$H_{\mathrm{sq}}(s)^{-1} - H_{\mathrm{sq}}(s) = \varphi(s^4) / (s \psi(s^8))$. -/
theorem ramanujanH_inv_sub_self_sq {s : ℂ} (hs0 : 0 < ‖s‖) (hs1 : ‖s‖ < 1) :
    (ramanujanH_sq s)⁻¹ - ramanujanH_sq s = ramanujanPhi (s ^ 4) / (s * ramanujanPsi (s ^ 8)) := by
  let U : Set ℂ := Metric.ball (0 : ℂ) 1 \ {0}
  let A : ℂ → ℂ := fun t ↦ (ramanujanH_sq t)⁻¹ - ramanujanH_sq t
  let B : ℂ → ℂ := fun t ↦ ramanujanPhi (t ^ 4) / (t * ramanujanPsi (t ^ 8))
  have hU_open : IsOpen U := Metric.isOpen_ball.sdiff isClosed_singleton
  have ht1 : ∀ t ∈ U, ‖t‖ < 1 := fun _ ht ↦ by simpa [Metric.mem_ball, dist_zero_right] using ht.1
  have hneg_diff {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
      DifferentiableOn ℂ (fun t : ℂ ↦ ramanujanF (-(t ^ a)) (-(t ^ b))) U :=
    (differentiableOn_ramanujanF_smul_pow (c := -1) (d := -1) (by simp) (by simp) ha hb).congr
      fun _ _ ↦ by simp only [neg_one_mul]
  have hH : DifferentiableOn ℂ ramanujanH_sq U :=
    (differentiableOn_id.mul (hneg_diff (by norm_num) (by norm_num))).div
      (hneg_diff (by norm_num) (by norm_num))
      fun t ht ↦ ramanujanF_neg_pow_ne_zero (ht1 t ht) (by norm_num) (by norm_num)
  have hA_diff : DifferentiableOn ℂ A U :=
    (hH.inv fun t ht ↦ ramanujanH_sq_ne_zero (norm_pos_iff.mpr ht.2) (ht1 t ht)).sub hH
  have hB_diff : DifferentiableOn ℂ B U :=
    ((differentiableOn_ramanujanF_smul_pow (c := 1) (d := 1) (by simp) (by simp) (a := 4) (b := 4)
        (by norm_num) (by norm_num)).congr fun _ _ ↦ by simp only [one_mul, ramanujanPhi_def]).div
      (differentiableOn_id.mul ((differentiableOn_ramanujanF_smul_pow (c := 1) (d := 1) (by simp)
          (by simp) (a := 8) (b := 24) (by norm_num) (by norm_num)).congr fun t _ ↦ by
        simp only [one_mul, ramanujanPsi_def, show (t ^ 8) ^ 3 = t ^ 24 by ring]))
      fun t ht ↦ mul_ne_zero ht.2
        (ramanujanPsi_ne_zero (norm_pow_lt_one_of_pos (ht1 t ht) (n := 8) (by norm_num)))
  have hsq : ∀ t ∈ U, (A t - B t) * (A t + B t) = 0 := fun t ht ↦ by
    have hphi := ramanujanPhi_sq_sub_four_mul_psi_sq (norm_sq_lt_one (ht1 t ht))
    rw [show (t ^ 2) ^ 2 = t ^ 4 by ring, show (t ^ 2) ^ 4 = t ^ 8 by ring] at hphi
    have ht0 : t ≠ 0 := ht.2
    have hA2 : A t ^ 2 = B t ^ 2 := by
      dsimp only [A, B]
      rw [show ((ramanujanH_sq t)⁻¹ - ramanujanH_sq t) ^ 2 = ((ramanujanH_sq t)⁻¹ +
            ramanujanH_sq t) ^ 2 - 4 by
          field_simp [ramanujanH_sq_ne_zero (norm_pos_iff.mpr ht.2) (ht1 t ht)]; ring,
        ramanujanH_inv_add_self_sq (norm_pos_iff.mpr ht.2) (ht1 t ht), div_pow,
        show ramanujanPhi (t ^ 2) ^ 2 / (t * ramanujanPsi (t ^ 8)) ^ 2 - 4 =
          (ramanujanPhi (t ^ 2) ^ 2 - 4 * t ^ 2 * ramanujanPsi (t ^ 8) ^ 2) /
            (t * ramanujanPsi (t ^ 8)) ^ 2 by
          field_simp [ht0, ramanujanPsi_ne_zero (norm_pow_lt_one_of_pos (ht1 t ht) (n := 8)
            (by norm_num))], hphi, div_pow]
    linear_combination hA2
  rcases AnalyticOnNhd.eq_zero_or_eq_zero_of_mul_eq_zero
      ((hA_diff.analyticOnNhd hU_open).sub (hB_diff.analyticOnNhd hU_open))
      ((hA_diff.analyticOnNhd hU_open).add (hB_diff.analyticOnNhd hU_open))
      hsq isPreconnected_ball_diff_zero with hzero | hneg
  · exact sub_eq_zero.mp (hzero s ⟨by simpa [Metric.mem_ball, dist_zero_right] using hs1,
      norm_pos_iff.mp hs0⟩)
  · exfalso
    have hU_mem : U ∈ nhdsWithin (0 : ℂ) {0}ᶜ := mem_nhdsWithin.mpr
      ⟨Metric.ball 0 1, Metric.isOpen_ball, Metric.mem_ball_self zero_lt_one, fun _ h ↦ h⟩
    have hnum :=
      tendsto_ramanujanF_smul_pow (-1) (-1) (a := 6) (b := 10) (by norm_num) (by norm_num)
    have hden :=
      tendsto_ramanujanF_smul_pow (-1) (-1) (a := 2) (b := 14) (by norm_num) (by norm_num)
    have hlim_tA : Filter.Tendsto (fun t : ℂ ↦ t * A t) (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
      have hdiv := (hnum.div hden one_ne_zero).sub
        (((tendsto_pow_nhdsWithin_zero (m := 2) (by norm_num)).mul hden).div hnum one_ne_zero)
      rw [mul_one, zero_div, div_one, sub_zero] at hdiv
      refine hdiv.congr' ?_; filter_upwards [hU_mem] with t ht; have ht0 : t ≠ 0 := ht.2
      dsimp only [A]; rw [ramanujanH_sq_def, inv_div]; simp only [Pi.div_apply, neg_one_mul]
      field_simp [ht0, ramanujanF_neg_pow_ne_zero (ht1 t ht) (a := 2) (b := 14)
          (by norm_num) (by norm_num),
        ramanujanF_neg_pow_ne_zero (ht1 t ht) (a := 6) (b := 10) (by norm_num) (by norm_num)]
    have hlim_tB : Filter.Tendsto (fun t : ℂ ↦ t * B t) (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
      have hdiv := (tendsto_ramanujanF_smul_pow 1 1 (a := 4) (b := 4) (by norm_num)
        (by norm_num)).div (tendsto_ramanujanF_smul_pow 1 1 (a := 8) (b := 24) (by norm_num)
        (by norm_num)) one_ne_zero
      rw [div_one] at hdiv; refine hdiv.congr' ?_; filter_upwards [hU_mem] with t ht
      have ht0 : t ≠ 0 := ht.2; dsimp only [B]; simp only [Pi.div_apply, one_mul,
        ramanujanPhi_def, ramanujanPsi_def, show (t ^ 8) ^ 3 = t ^ 24 by ring]
      field_simp [ht0, ramanujanF_ne_zero_of_norm_lt_one (norm_pow_lt_one_of_pos
        (ht1 t ht) (n := 8) (by norm_num)) (norm_pow_lt_one_of_pos (ht1 t ht) (n := 24)
        (by norm_num))]
    have hlim2 : Filter.Tendsto (fun t : ℂ ↦ t * (A t + B t)) (nhdsWithin 0 {0}ᶜ) (nhds 2) := by
      simpa [mul_add, one_add_one_eq_two] using hlim_tA.add hlim_tB
    exact absurd (tendsto_nhds_unique hlim2 ((tendsto_const_nhds (x := (0 : ℂ))).congr' (by
      filter_upwards [hU_mem] with t ht; rw [show A t + B t = 0 from hneg t ht, mul_zero])))
      (by norm_num)

/-- Reciprocal difference identity for $H$: for $0 < \lVert q \rVert < 1$,
$H(q)^{-1} - H(q) = \varphi(q^2) / (q^{1/2} \psi(q^4))$. -/
theorem ramanujanH_inv_sub_self {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    (ramanujanH q)⁻¹ - ramanujanH q =
      ramanujanPhi (q ^ 2) / (q ^ (1 / 2 : ℂ) * ramanujanPsi (q ^ 4)) := by
  have h := ramanujanH_inv_sub_self_sq (norm_cpow_half_pos hq0) (norm_cpow_half_lt_one hq1)
  rwa [← ramanujanH_eq_ramanujanH_sq_cpow, show (q ^ (1 / 2 : ℂ)) ^ 4 = ((q ^ (1 / 2 : ℂ)) ^ 2) ^ 2
      by ring, show (q ^ (1 / 2 : ℂ)) ^ 8 = ((q ^ (1 / 2 : ℂ)) ^ 2) ^ 4 by ring,
    cpow_half_sq q] at h
end RGGCF
end Papers.arxiv_2603_29284

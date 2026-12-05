module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dawid E. Kędzierski., Piotr Krasoń,
   "Duality for t- modules: The Difficult Cases", arXiv:2606.14399,
   https://arxiv.org/abs/2606.14399. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_14399.DualStructure
public import Papers.arxiv_2606_14399.MonicAndIzo

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Explicit Dual Biderivation Formula, Dual Degree, and Example 7.1

Formalizes Theorem 7.2 (`thm:postac_duala`, `DDC.tex:1155-1255`), Proposition 5.1
(`prop:deg_dual_module`, `DDC.tex:716-729, 1035-1125`), and Example 7.1 (`exaple736`,
`DDC.tex:1129-1151`) of `arXiv:2606.14399`.

## Main declarations

* `deltaKL`, `explicitDualDeg`, `explicitM`, `xiCoeff`, `explicitDualLastCol`,
  `explicitDualMatrix`: explicit $\Delta_{k,l}(\xi)$, $D$, $M_k$, $\xi_{k,l}$, and dual block.
* `dualBideriv_eq_explicitDual`: Theorem 7.2 (`thm:postac_duala`).
* `deg_dualDrinfeld`, `deg_dualTriangular`: Proposition 5.1 (`prop:deg_dual_module`).
* `example_7_1`: Example 7.1 (`exaple736`, $(r_1, r_2, h) = (7, 3, 6)$).
-/

public section
noncomputable section
namespace Papers.arxiv_2606_14399
open Matrix DrinfeldModular TauCeti.OreExtension
universe u v w

/-! ### 1. Skew-Polynomial Helpers and Explicit Block `deltaKL` -/

section DeltaKL

variable {F : Type u} {K : Type v} [Field F] [Fintype F] [Field K] [Algebra F K]

private lemma coeff_X_pow_mul_aux {L : Type w} [Field L] [Algebra F L] (k : ℕ)
    (p : FrobeniusSkewPoly F L) (n : ℕ) :
    (X ^ k * p).coeff n = if k ≤ n then frobPow F L k (p.coeff (n - k)) else 0 := by
  induction k generalizing n with | zero => simp | succ k ih =>
    rw [pow_succ', mul_assoc]; cases n with | zero => simp | succ m =>
      rw [coeff_X_mul_succ, TauCeti.SigmaDerivation.coe_zero, Pi.zero_apply, add_zero, ih m]
      simp [frobPow_add, frobPow_one, Nat.succ_sub_succ_eq_sub,
        FiniteField.frobeniusAlgHom_apply, Nat.card_eq_fintype_card]
private lemma coeff_C_mul_X_pow_aux {L : Type w} [Field L] [Algebra F L] (a : L) (k n : ℕ) :
    (C a * (X : FrobeniusSkewPoly F L) ^ k).coeff n = if n = k then a else 0 := by
  rw [C_mul_X_pow_eq_monomial, coeff_monomial]; simp only [eq_comm]
private lemma natDegree_C_mul_X_pow_le_aux {L : Type w} [Field L] [Algebra F L] (a : L) (k : ℕ) :
    (C a * (X : FrobeniusSkewPoly F L) ^ k).natDegree ≤ k := by
  rw [C_mul_X_pow_eq_monomial]; exact natDegree_monomial_le k a
private lemma natDegree_finsetSum_le {ι : Type*} (s : Finset ι) (g : ι → FrobeniusSkewPoly F K) :
    (∑ x ∈ s, g x).natDegree ≤ s.sup fun x ↦ (g x).natDegree := by
  classical
  induction s using Finset.induction_on with | empty => simp | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact (natDegree_add_le _ _).trans (max_le_max_left _ ih)
private lemma evalLinearHom_C_mul_X_pow_aux {L : Type w} [CommRing L] [Algebra F L]
    [Algebra K L] [IsScalarTower F K L] (a : K) (k : ℕ) (x : L) :
    evalLinearHom F K L (C a * X ^ k) x = frobPow F L k x * (Algebra.algHom F K L) a := by
  have hX (n : ℕ) : evalLinearHom F K L (X ^ n) x = frobPow F L n x := by
    induction n with | zero => simp | succ m ih =>
      rw [pow_succ', map_mul, mul_apply_eq_comp, evalLinearHom_X, ih, frobPow_apply,
        frobPow_apply, ← pow_mul, pow_succ]
  rw [map_mul, mul_apply_eq_comp, evalLinearHom_C, hX]; exact mul_comm _ _

/-- Explicit matrix block $\Delta_{k,l}(\xi) \in \mathrm{Mat}_{(r_2 - 1) \times 1}(K\{\tau\})$
appearing in the explicit dual biderivation formula (`DDC.tex:1155-1166`). -/
def deltaKL {θ : K} (ψ₂ : DrinfeldModule F K θ) (k l : ℕ) (ξ : K) :
    Matrix (Fin (ψ₂.rank - 1)) (Fin 1) (FrobeniusSkewPoly F K) := Matrix.of fun i _ ↦
  if i.1 + 1 < l then 0 else if i.1 + 1 = l then C (ξ * (θ - frobPow F K l θ)) * X ^ k
  else if i.1 = l then
    C (frobPow F K 1 ξ) * X ^ (k + 1) - C (ξ * frobPow F K l (ψ₂.atT.coeff 1)) * X ^ k
  else -C (ξ * frobPow F K l (ψ₂.atT.coeff (i.1 + 1 - l))) * X ^ k
@[simp, grind =] theorem deltaKL_apply {θ : K} (ψ₂ : DrinfeldModule F K θ) (k l : ℕ) (ξ : K)
    (i : Fin (ψ₂.rank - 1)) (j : Fin 1) : deltaKL ψ₂ k l ξ i j =
      if i.1 + 1 < l then 0 else if i.1 + 1 = l then C (ξ * (θ - frobPow F K l θ)) * X ^ k
      else if i.1 = l then
        C (frobPow F K 1 ξ) * X ^ (k + 1) - C (ξ * frobPow F K l (ψ₂.atT.coeff 1)) * X ^ k
      else -C (ξ * frobPow F K l (ψ₂.atT.coeff (i.1 + 1 - l))) * X ^ k := by rfl
@[simp] theorem deltaKL_zero {θ : K} (ψ₂ : DrinfeldModule F K θ) (k l : ℕ) :
    deltaKL ψ₂ k l 0 = 0 := by ext i j; rw [deltaKL_apply]; split_ifs <;> simp
theorem deltaKL_add {θ : K} (ψ₂ : DrinfeldModule F K θ) (k l : ℕ) (ξ₁ ξ₂ : K) :
    deltaKL ψ₂ k l (ξ₁ + ξ₂) = deltaKL ψ₂ k l ξ₁ + deltaKL ψ₂ k l ξ₂ := by
  ext i j; simp only [Matrix.add_apply, deltaKL_apply]
  split_ifs <;> simp [add_mul, map_add, neg_mul] <;> abel_nf
theorem deltaKL_smul {θ : K} (ψ₂ : DrinfeldModule F K θ) (k l : ℕ) (c : F) (ξ : K) :
    deltaKL ψ₂ k l (c • ξ) = c • deltaKL ψ₂ k l ξ := by
  ext i j; simp only [Matrix.smul_apply, deltaKL_apply]
  split_ifs <;> simp only [smul_mul_assoc, map_smul, smul_zero, ← smul_sub, neg_mul, smul_neg]
theorem deltaKL_eq_zero_of_rank_le {θ : K} (ψ₂ : DrinfeldModule F K θ) (k l : ℕ) (ξ : K)
    (hl : ψ₂.rank ≤ l) : deltaKL ψ₂ k l ξ = 0 := by
  ext i j; simp [show i.1 + 1 < l by have := i.isLt; omega]
theorem diffConst_deltaKL {θ : K} (ψ₂ : DrinfeldModule F K θ) {k : ℕ} (hk : 1 ≤ k) (l : ℕ)
    (ξ : K) (i : Fin (ψ₂.rank - 1)) (j : Fin 1) :
    diffConstAlgHom F K (deltaKL ψ₂ k l ξ i j) = 0 := by
  rw [deltaKL_apply]; split_ifs <;> simp [show k ≠ 0 by omega]
theorem natDegree_deltaKL_le {θ : K} (ψ₂ : DrinfeldModule F K θ) (k l : ℕ) (ξ : K)
    (i : Fin (ψ₂.rank - 1)) (j : Fin 1) : (deltaKL ψ₂ k l ξ i j).natDegree ≤ k + 1 := by
  rw [deltaKL_apply]; split_ifs
  exacts [by simp, (natDegree_C_mul_X_pow_le_aux _ k).trans (Nat.le_succ k),
    (natDegree_sub_le _ _).trans (max_le (natDegree_C_mul_X_pow_le_aux _ (k + 1))
      ((natDegree_C_mul_X_pow_le_aux _ k).trans (Nat.le_succ k))),
    by rw [← map_neg]; exact (natDegree_C_mul_X_pow_le_aux _ k).trans (Nat.le_succ k)]
end DeltaKL

/-! ### 2. Indices `explicitDualDeg`, `explicitM`, and Recursive Coefficients `xiCoeff` -/

section IndicesAndXi

/-- The $\tau$-degree $D = \max\{2, \lfloor (h - 1)/(r_2 - 1) \rfloor + 1\}$ of the dual
triangular $t$-module (`DDC.tex:720-727, 1181`). -/
def explicitDualDeg (r₂ h : ℕ) : ℕ := max 2 ((h - 1) / (r₂ - 1) + 1)
theorem explicitDualDeg_def (r₂ h : ℕ) :
    explicitDualDeg r₂ h = max 2 ((h - 1) / (r₂ - 1) + 1) := by rfl
theorem explicitDualDeg_ge_two (r₂ h : ℕ) : 2 ≤ explicitDualDeg r₂ h := le_max_left _ _
theorem explicitDualDeg_eq_two_of_lt {r₂ h : ℕ} (hr₂ : 2 ≤ r₂) (hh : h < r₂) :
    explicitDualDeg r₂ h = 2 := by
  simp [explicitDualDeg_def, Nat.div_eq_of_lt (by omega : h - 1 < r₂ - 1)]
theorem explicitDualDeg_eq_of_le {r₂ h : ℕ} (hr₂ : 2 ≤ r₂) (hh : r₂ ≤ h) :
    explicitDualDeg r₂ h = (h - 1) / (r₂ - 1) + 1 := (explicitDualDeg_def r₂ h).trans
  (max_eq_right (Nat.succ_le_succ (Nat.div_pos (by omega) (by omega))))
theorem explicitDualDeg_mono {r₂ m h : ℕ} (hmh : m ≤ h) :
    explicitDualDeg r₂ m ≤ explicitDualDeg r₂ h :=
  max_le_max_left 2 (Nat.add_le_add_right (Nat.div_le_div_right (by omega)) 1)

/-- The starting exponent $M_k = h - (k - 1)(r_2 - 1) - r_2$ for the $k$-th reduction sweep
(`DDC.tex:1183`). -/
def explicitM (r₂ h k : ℕ) : ℕ := h - (k - 1) * (r₂ - 1) - r₂
theorem explicitM_def (r₂ h k : ℕ) : explicitM r₂ h k = h - (k - 1) * (r₂ - 1) - r₂ := by rfl
private lemma explicitM_bound_le {r₂ h k : ℕ} (hr₂ : 2 ≤ r₂) (hh : r₂ ≤ h) (hk1 : 1 ≤ k)
    (hk2 : k ≤ explicitDualDeg r₂ h - 1) : (k - 1) * (r₂ - 1) + r₂ ≤ h := by
  rw [explicitDualDeg_eq_of_le hr₂ hh] at hk2
  have h1 := (Nat.mul_le_mul_right (r₂ - 1) (by omega : k ≤ (h - 1) / (r₂ - 1))).trans
    (Nat.div_mul_le_self _ _); rw [← Nat.sub_add_cancel hk1, Nat.add_one_mul] at h1; omega
private lemma explicitM_add_pred_eq {r₂ h k : ℕ} (hr₂ : 2 ≤ r₂) (hh : r₂ ≤ h) (hk1 : 2 ≤ k)
    (hk2 : k ≤ explicitDualDeg r₂ h - 1) :
    explicitM r₂ h k + (r₂ - 1) = explicitM r₂ h (k - 1) := by
  have := explicitM_bound_le hr₂ hh (by omega) hk2
  have : (k - 1) * (r₂ - 1) = (k - 2) * (r₂ - 1) + (r₂ - 1) := by
    rw [show k - 1 = k - 2 + 1 by omega, Nat.add_one_mul]
  simp only [explicitM_def, show k - 1 - 1 = k - 2 by omega]; omega
private lemma explicitM_ge_pred {r₂ h k : ℕ} (hr₂ : 2 ≤ r₂) (hh : r₂ ≤ h) (hk1 : 1 ≤ k)
    (hk2 : k ≤ explicitDualDeg r₂ h - 2) : r₂ - 1 ≤ explicitM r₂ h k := by
  have hb := explicitM_bound_le hr₂ hh (k := k + 1) (by omega) (by omega)
  simp only [explicitM_def, show k + 1 - 1 = k by omega] at hb ⊢
  rw [← Nat.sub_add_cancel hk1, Nat.add_one_mul] at hb; omega
private lemma explicitM_last_eq_mod {r₂ h : ℕ} (hr₂ : 2 ≤ r₂) (hh : r₂ ≤ h) :
    explicitM r₂ h (explicitDualDeg r₂ h - 1) = (h - 1) % (r₂ - 1) := by
  rw [explicitDualDeg_eq_of_le hr₂ hh]; set q := (h - 1) / (r₂ - 1)
  have := Nat.mul_comm q (r₂ - 1) ▸ Nat.div_add_mod (h - 1) (r₂ - 1)
  have : q * (r₂ - 1) = (q - 1) * (r₂ - 1) + (r₂ - 1) := by
    rw [← Nat.add_one_mul, Nat.sub_add_cancel (Nat.div_pos (by omega) (by omega))]
  simp only [explicitM_def, Nat.add_sub_cancel]; omega

variable {F : Type u} {K : Type v} [Field F] [Fintype F] [Field K] [Algebra F K]

private def xiCoeffAux {θ : K} (ψ₂ : DrinfeldModule F K θ) (b d : K) (h k l : ℕ) : K :=
  let M := explicitM ψ₂.rank h k
  if _hk0 : k = 0 ∨ M < l ∨ ψ₂.rank ≤ 1 ∨ h < ψ₂.rank then 0
  else if _hEq : l = M then (if k = 1 then -d else frobPow F K 1 (xiCoeffAux ψ₂ b d h
    (k - 1) (explicitM ψ₂.rank h (k - 1)))) / frobPow F K l b
  else if _hMid : M < l + ψ₂.rank then ((if k = 1 then 0 else frobPow F K 1
    (xiCoeffAux ψ₂ b d h (k - 1) (l + ψ₂.rank - 1))) - ∑ j ∈ (Finset.Icc 1 (M - l)).attach,
      xiCoeffAux ψ₂ b d h k (l + j.1) * frobPow F K (l + j.1) (ψ₂.atT.coeff (ψ₂.rank - j.1))) /
      frobPow F K l b
  else ((if k = 1 then 0 else frobPow F K 1 (xiCoeffAux ψ₂ b d h (k - 1) (l + ψ₂.rank - 1))) -
      xiCoeffAux ψ₂ b d h k (l + ψ₂.rank) * (frobPow F K (l + ψ₂.rank) θ - θ) -
      ∑ j ∈ (Finset.Icc 1 (ψ₂.rank - 1)).attach, xiCoeffAux ψ₂ b d h k (l + ψ₂.rank - j.1) *
        frobPow F K (l + ψ₂.rank - j.1) (ψ₂.atT.coeff j.1)) / frobPow F K l b
termination_by (k, explicitM ψ₂.rank h k - l)
decreasing_by
  all_goals first
    | exact Prod.Lex.left _ _ (by omega)
    | (have := Finset.mem_Icc.mp j.2; exact Prod.Lex.right _ (by omega))
    | exact Prod.Lex.right _ (by omega)
private lemma xiCoeffAux_eq_top {θ : K} (ψ₂ : DrinfeldModule F K θ) (b d : K) {h k : ℕ}
    (hr : 2 ≤ ψ₂.rank) (hh : ψ₂.rank ≤ h) (hk : 1 ≤ k) :
    xiCoeffAux ψ₂ b d h k (explicitM ψ₂.rank h k) = (if k = 1 then -d else frobPow F K 1
      (xiCoeffAux ψ₂ b d h (k - 1) (explicitM ψ₂.rank h (k - 1)))) /
      frobPow F K (explicitM ψ₂.rank h k) b := by
  rw [xiCoeffAux]; split_ifs <;> first | omega | rfl
private lemma xiCoeffAux_eq_mid {θ : K} (ψ₂ : DrinfeldModule F K θ) (b d : K) {h k l : ℕ}
    (hr : 2 ≤ ψ₂.rank) (hh : ψ₂.rank ≤ h) (hk : 1 ≤ k) (hl1 : l < explicitM ψ₂.rank h k)
    (hl2 : explicitM ψ₂.rank h k < l + ψ₂.rank) : xiCoeffAux ψ₂ b d h k l =
      ((if k = 1 then 0 else frobPow F K 1 (xiCoeffAux ψ₂ b d h (k - 1) (l + ψ₂.rank - 1))) -
        ∑ j ∈ Finset.Icc 1 (explicitM ψ₂.rank h k - l), xiCoeffAux ψ₂ b d h k (l + j) *
          frobPow F K (l + j) (ψ₂.atT.coeff (ψ₂.rank - j))) / frobPow F K l b := by
  rw [xiCoeffAux]; split_ifs <;> try omega
  all_goals rw [Finset.sum_attach (Finset.Icc 1 (explicitM ψ₂.rank h k - l)) fun j ↦
    xiCoeffAux ψ₂ b d h k (l + j) * frobPow F K (l + j) (ψ₂.atT.coeff (ψ₂.rank - j))]
private lemma xiCoeffAux_eq_low {θ : K} (ψ₂ : DrinfeldModule F K θ) (b d : K) {h k l : ℕ}
    (hr : 2 ≤ ψ₂.rank) (hh : ψ₂.rank ≤ h) (hk : 1 ≤ k)
    (hl : l + ψ₂.rank ≤ explicitM ψ₂.rank h k) : xiCoeffAux ψ₂ b d h k l =
      ((if k = 1 then 0 else frobPow F K 1 (xiCoeffAux ψ₂ b d h (k - 1) (l + ψ₂.rank - 1))) -
        xiCoeffAux ψ₂ b d h k (l + ψ₂.rank) * (frobPow F K (l + ψ₂.rank) θ - θ) -
        ∑ j ∈ Finset.Icc 1 (ψ₂.rank - 1), xiCoeffAux ψ₂ b d h k (l + ψ₂.rank - j) *
          frobPow F K (l + ψ₂.rank - j) (ψ₂.atT.coeff j)) / frobPow F K l b := by
  rw [xiCoeffAux]; split_ifs <;> try omega
  all_goals rw [Finset.sum_attach (Finset.Icc 1 (ψ₂.rank - 1)) fun j ↦
    xiCoeffAux ψ₂ b d h k (l + ψ₂.rank - j) * frobPow F K (l + ψ₂.rank - j) (ψ₂.atT.coeff j)]
private lemma xiCoeffAux_top_ne_zero {θ : K} (ψ₂ : DrinfeldModule F K θ) {b d : K}
    (hb : b ≠ 0) (hd : d ≠ 0) {h : ℕ} (hr : 2 ≤ ψ₂.rank) (hh : ψ₂.rank ≤ h) : ∀ k, 1 ≤ k →
    k ≤ explicitDualDeg ψ₂.rank h - 1 → xiCoeffAux ψ₂ b d h k (explicitM ψ₂.rank h k) ≠ 0 := by
  intro k hk1 hk2; induction k with | zero => omega | succ k ih =>
    rw [xiCoeffAux_eq_top ψ₂ b d hr hh (by omega)]
    refine div_ne_zero ?_ ((frobPow_apply F K _ b).symm ▸ pow_ne_zero _ hb)
    rcases eq_or_ne k 0 with rfl | _ <;> [simp [hd];
      (simp only [show k + 1 ≠ 1 by omega, ↓reduceIte, Nat.add_sub_cancel, frobPow_apply];
       exact pow_ne_zero _ (ih (by omega) (by omega)))]

/-- Recursive coefficients $\xi_{k,l}$ appearing in the explicit dual formula
(`DDC.tex:1198-1222`, with sharp `D = 2` truncation when $D = 2$). -/
def xiCoeff {θ : K} (ψ₂ : DrinfeldModule F K θ) (d : K) (h k l : ℕ) : K :=
  xiCoeffAux ψ₂ 1 d h k l
@[simp] theorem xiCoeff_zero_k {θ : K} (ψ₂ : DrinfeldModule F K θ) (d : K) (h l : ℕ) :
    xiCoeff ψ₂ d h 0 l = 0 := by rw [xiCoeff, xiCoeffAux]; simp
@[simp] theorem xiCoeff_of_gt {θ : K} (ψ₂ : DrinfeldModule F K θ) (d : K) {h k l : ℕ}
    (hl : explicitM ψ₂.rank h k < l) : xiCoeff ψ₂ d h k l = 0 := by
  rw [xiCoeff, xiCoeffAux]; simp [hl]
theorem xiCoeff_of_rank_le {θ : K} (ψ₂ : DrinfeldModule F K θ) (d : K) (h k l : ℕ)
    (hr : ψ₂.rank ≤ 1) : xiCoeff ψ₂ d h k l = 0 := by rw [xiCoeff, xiCoeffAux]; simp [hr]
theorem xiCoeff_of_lt_rank {θ : K} (ψ₂ : DrinfeldModule F K θ) (d : K) {h : ℕ} (k l : ℕ)
    (hh : h < ψ₂.rank) : xiCoeff ψ₂ d h k l = 0 := by rw [xiCoeff, xiCoeffAux]; simp [hh]
theorem xiCoeff_eq_top {θ : K} (ψ₂ : DrinfeldModule F K θ) (d : K) {h k : ℕ}
    (hr : 2 ≤ ψ₂.rank) (hh : ψ₂.rank ≤ h) (hk : 1 ≤ k) :
    xiCoeff ψ₂ d h k (explicitM ψ₂.rank h k) = if k = 1 then -d else frobPow F K 1
      (xiCoeff ψ₂ d h (k - 1) (explicitM ψ₂.rank h (k - 1))) := by
  simp [xiCoeff, xiCoeffAux_eq_top ψ₂ 1 d hr hh hk]
theorem xiCoeff_eq_top_one {θ : K} (ψ₂ : DrinfeldModule F K θ) (d : K) {h : ℕ}
    (hr : 2 ≤ ψ₂.rank) (hh : ψ₂.rank ≤ h) :
    xiCoeff ψ₂ d h 1 (explicitM ψ₂.rank h 1) = -d := by simp [xiCoeff_eq_top ψ₂ d hr hh le_rfl]
theorem xiCoeff_eq_top_succ {θ : K} (ψ₂ : DrinfeldModule F K θ) (d : K) {h k : ℕ}
    (hr : 2 ≤ ψ₂.rank) (hh : ψ₂.rank ≤ h) (hk : 2 ≤ k) :
    xiCoeff ψ₂ d h k (explicitM ψ₂.rank h k) =
      frobPow F K 1 (xiCoeff ψ₂ d h (k - 1) (explicitM ψ₂.rank h (k - 1))) := by
  rw [xiCoeff_eq_top ψ₂ d hr hh (by omega), ite_eq_right_iff.mpr fun h1 ↦ absurd h1 (by omega)]
theorem xiCoeff_eq_mid {θ : K} (ψ₂ : DrinfeldModule F K θ) (d : K) {h k l : ℕ}
    (hr : 2 ≤ ψ₂.rank) (hh : ψ₂.rank ≤ h) (hk : 1 ≤ k) (hl1 : l < explicitM ψ₂.rank h k)
    (hl2 : explicitM ψ₂.rank h k < l + ψ₂.rank) : xiCoeff ψ₂ d h k l =
      (if k = 1 then 0 else frobPow F K 1 (xiCoeff ψ₂ d h (k - 1) (l + ψ₂.rank - 1))) -
        ∑ j ∈ Finset.Icc 1 (explicitM ψ₂.rank h k - l), xiCoeff ψ₂ d h k (l + j) *
          frobPow F K (l + j) (ψ₂.atT.coeff (ψ₂.rank - j)) := by
  simp [xiCoeff, xiCoeffAux_eq_mid ψ₂ 1 d hr hh hk hl1 hl2]
theorem xiCoeff_eq_low {θ : K} (ψ₂ : DrinfeldModule F K θ) (d : K) {h k l : ℕ}
    (hr : 2 ≤ ψ₂.rank) (hh : ψ₂.rank ≤ h) (hk : 1 ≤ k)
    (hl : l + ψ₂.rank ≤ explicitM ψ₂.rank h k) : xiCoeff ψ₂ d h k l =
      (if k = 1 then 0 else frobPow F K 1 (xiCoeff ψ₂ d h (k - 1) (l + ψ₂.rank - 1))) -
        xiCoeff ψ₂ d h k (l + ψ₂.rank) * (frobPow F K (l + ψ₂.rank) θ - θ) -
        ∑ j ∈ Finset.Icc 1 (ψ₂.rank - 1), xiCoeff ψ₂ d h k (l + ψ₂.rank - j) *
          frobPow F K (l + ψ₂.rank - j) (ψ₂.atT.coeff j) := by
  simp [xiCoeff, xiCoeffAux_eq_low ψ₂ 1 d hr hh hk hl]
@[simp] theorem xiCoeff_zero_d {θ : K} (ψ₂ : DrinfeldModule F K θ) (h k l : ℕ) :
    xiCoeff ψ₂ 0 h k l = 0 := by
  suffices ∀ N k l, k * (h + 1) + (explicitM ψ₂.rank h k - l) = N → xiCoeff ψ₂ 0 h k l = 0
    from this _ k l rfl
  intro N; induction N using Nat.strong_induction_on with | ind N ih =>
  intro k l hN; by_cases h0 : k = 0 ∨ explicitM ψ₂.rank h k < l ∨ ψ₂.rank ≤ 1 ∨ h < ψ₂.rank
  · rcases h0 with rfl | hl | hr | hh <;> [exact xiCoeff_zero_k ..; exact xiCoeff_of_gt _ _ hl;
      exact xiCoeff_of_rank_le _ _ _ _ _ hr; exact xiCoeff_of_lt_rank _ _ _ _ hh]
  have ⟨hk1, hlM, hr2, hh2⟩ : 1 ≤ k ∧ l ≤ explicitM ψ₂.rank h k ∧ 2 ≤ ψ₂.rank ∧ ψ₂.rank ≤ h := by
    omega
  have hp (l') : xiCoeff ψ₂ 0 h (k - 1) l' = 0 := ih _ (by
    have : explicitM ψ₂.rank h (k - 1) ≤ h := (Nat.sub_le _ _).trans (Nat.sub_le _ _)
    rw [← Nat.sub_add_cancel hk1, Nat.add_one_mul] at hN; omega) (k - 1) l' rfl
  rcases eq_or_lt_of_le hlM with rfl | hlt
  · rw [xiCoeff_eq_top _ _ hr2 hh2 hk1]; split_ifs <;> simp [hp]
  · by_cases hmid : explicitM ψ₂.rank h k < l + ψ₂.rank
    · rw [xiCoeff_eq_mid _ _ hr2 hh2 hk1 hlt hmid, Finset.sum_eq_zero fun j hj ↦
        by have := Finset.mem_Icc.mp hj; simp [ih _ (by omega) k (l + j) rfl]]
      split_ifs <;> simp [hp]
    · rw [xiCoeff_eq_low _ _ hr2 hh2 hk1 (not_lt.mp hmid), ih _ (by omega) k (l + ψ₂.rank) rfl,
        Finset.sum_eq_zero fun j hj ↦
          by have := Finset.mem_Icc.mp hj; simp [ih _ (by omega) k (l + ψ₂.rank - j) rfl]]
      split_ifs <;> simp [hp]

/-- Explicit last column of $\delta^\vee$ in Theorem 7.2 (`DDC.tex:1191-1195`). -/
def explicitDualLastCol {θ : K} (ψ₂ : DrinfeldModule F K θ) (d : K) (h : ℕ) :
    Matrix (Fin (ψ₂.rank - 1)) (Fin 1) (FrobeniusSkewPoly F K) :=
  (∑ k ∈ Finset.Icc 1 (explicitDualDeg ψ₂.rank h - 2),
    ∑ l ∈ Finset.range ψ₂.rank, deltaKL ψ₂ k l (xiCoeff ψ₂ d h k l)) +
  ∑ l ∈ Finset.range (explicitM ψ₂.rank h (explicitDualDeg ψ₂.rank h - 1) + 1),
    deltaKL ψ₂ (explicitDualDeg ψ₂.rank h - 1) l
      (xiCoeff ψ₂ d h (explicitDualDeg ψ₂.rank h - 1) l)
theorem explicitDualLastCol_def {θ : K} (ψ₂ : DrinfeldModule F K θ) (d : K) (h : ℕ) :
    explicitDualLastCol ψ₂ d h = (∑ k ∈ Finset.Icc 1 (explicitDualDeg ψ₂.rank h - 2),
        ∑ l ∈ Finset.range ψ₂.rank, deltaKL ψ₂ k l (xiCoeff ψ₂ d h k l)) +
      ∑ l ∈ Finset.range (explicitM ψ₂.rank h (explicitDualDeg ψ₂.rank h - 1) + 1),
        deltaKL ψ₂ (explicitDualDeg ψ₂.rank h - 1) l
          (xiCoeff ψ₂ d h (explicitDualDeg ψ₂.rank h - 1) l) := by rfl

/-- Explicit dual biderivation matrix $[0, \dots, 0, \mathrm{explicitDualLastCol}]$
(`DDC.tex:1189-1195`). -/
def explicitDualMatrix {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ) (d : K) (h : ℕ) :
    Matrix (Fin (ψ₂.rank - 1)) (Fin (ψ₁.rank - 1)) (FrobeniusSkewPoly F K) :=
  Matrix.of fun i j ↦ if j.1 + 1 < ψ₁.rank - 1 then 0 else explicitDualLastCol ψ₂ d h i 0
@[simp, grind =] theorem explicitDualMatrix_apply {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (d : K) (h : ℕ) (i : Fin (ψ₂.rank - 1)) (j : Fin (ψ₁.rank - 1)) :
    explicitDualMatrix ψ₁ ψ₂ d h i j =
      if j.1 + 1 < ψ₁.rank - 1 then 0 else explicitDualLastCol ψ₂ d h i 0 := by rfl
theorem explicitDualMatrix_eq_zero_of_ne_last {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (d : K) (h : ℕ) (i : Fin (ψ₂.rank - 1)) (j : Fin (ψ₁.rank - 1))
    (hj : j.1 + 1 < ψ₁.rank - 1) : explicitDualMatrix ψ₁ ψ₂ d h i j = 0 := by simp [hj]
end IndicesAndXi

/-! ### 3. Theorem 7.2 (`thm:postac_duala`) -/

section ExplicitDualThm

variable {F : Type u} {K : Type v} [Field F] [Fintype F] [Field K] [Algebra F K]

private def explicitDualLastColGen {θ : K} (ψ₂ : DrinfeldModule F K θ) (b d : K) (h : ℕ) :
    Matrix (Fin (ψ₂.rank - 1)) (Fin 1) (FrobeniusSkewPoly F K) :=
  ∑ k ∈ Finset.Icc 1 (explicitDualDeg ψ₂.rank h - 1),
    ∑ l ∈ Finset.range (explicitM ψ₂.rank h k + 1), deltaKL ψ₂ k l (xiCoeffAux ψ₂ b d h k l)
private lemma explicitDualLastColGen_one_eq {θ : K} (ψ₂ : DrinfeldModule F K θ) (d : K)
    {h : ℕ} (hr₂ : 2 ≤ ψ₂.rank) (hh : ψ₂.rank ≤ h) :
    explicitDualLastColGen ψ₂ 1 d h = explicitDualLastCol ψ₂ d h := by
  set D := explicitDualDeg ψ₂.rank h; have := explicitDualDeg_ge_two ψ₂.rank h
  rw [explicitDualLastColGen, explicitDualLastCol, show D - 1 = (D - 2) + 1 by omega,
    Finset.sum_Icc_succ_top (by omega : 1 ≤ (D - 2) + 1), show (D - 2) + 1 = D - 1 by omega]
  congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_; have hk' := Finset.mem_Icc.mp hk
  have := explicitM_ge_pred hr₂ hh hk'.1 hk'.2
  exact (Finset.sum_subset (Finset.range_mono (by omega)) fun l _ hln ↦
    deltaKL_eq_zero_of_rank_le ψ₂ k l _ (not_lt.mp (Finset.mem_range.not.mp hln))).symm
private lemma inner_monomial_coeff {θ : K} (ψ₂ : DrinfeldModule F K θ) (hr₂ : 2 ≤ ψ₂.rank)
    {L : Type w} [Field L] [Algebra F L] [Algebra K L] [IsScalarTower F K L]
    (hpos₂ : 0 < (baseChangeAlgHom F K (Algebra.algHom F K L) ψ₂.atT).natDegree)
    (c : L) (k l : ℕ) (ξ : K) (n : ℕ) :
    let f := Algebra.algHom F K L; let ψ₂L := ψ₂.baseChange f hpos₂
    let v : FrobeniusSkewPoly F L := C (frobPow F L k c * f ξ) * X ^ l
    (-(v * ψ₂L.atT - (C (f θ) + X) * v)).coeff n =
      (if n = l then frobPow F L k c * f (ξ * (θ - frobPow F K l θ)) else 0) +
      (if n = l + 1 then frobPow F L (k + 1) c * f (frobPow F K 1 ξ) else 0) -
      (if l < n ∧ n - l < ψ₂.rank then
         frobPow F L k c * f (ξ * frobPow F K l (ψ₂.atT.coeff (n - l))) else 0) -
      (if n = l + ψ₂.rank then frobPow F L k c * f (ξ * frobPow F K l ψ₂.leadCoeff) else 0) := by
  intro f ψ₂L v; have h1 : (v * ψ₂L.atT).coeff n =
      if l ≤ n then frobPow F L k c * f (ξ * frobPow F K l (ψ₂.atT.coeff (n - l))) else 0 := by
    dsimp [v]; rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul_aux, DrinfeldModule.baseChange_atT,
      coeff_baseChangeAlgHom]; split_ifs <;> simp [map_mul, mul_assoc, frobPow_apply]
  have h2 : (C (f θ) * v).coeff n = if n = l then frobPow F L k c * f (ξ * θ) else 0 := by
    dsimp [v]; rw [← mul_assoc, ← C_mul, coeff_C_mul_X_pow_aux]
    split_ifs <;> simp [map_mul, mul_comm (f θ), mul_assoc]
  have h3 : (X * v).coeff n =
      if n = l + 1 then frobPow F L (k + 1) c * f (frobPow F K 1 ξ) else 0 := by
    dsimp [v]; rw [← mul_assoc, tau_mul_C, mul_assoc, ← pow_succ', coeff_C_mul_X_pow_aux]
    split_ifs <;> simp [map_mul, frobPow_add]
  rw [coeff_neg, coeff_sub, add_mul, coeff_add, h1, h2, h3]
  have hth : ψ₂.atT.coeff 0 = θ := by rw [← diffConstAlgHom_eq_coeff_zero, ψ₂.diffConst_eq]
  have hlc : ψ₂.atT.coeff ψ₂.rank = ψ₂.leadCoeff := by
    rw [ψ₂.leadCoeff_def, leadingCoeff_def, ψ₂.rank_def]
  rcases lt_trichotomy n l with hnl | rfl | hln
  · simp [show ¬(l ≤ n) by omega, hnl.ne, show n ≠ l + 1 by omega, show ¬(l < n) by omega,
      show n ≠ l + ψ₂.rank by omega]
  · simp [hth, show ψ₂.rank ≠ 0 by omega, map_sub, mul_sub]
  · rcases lt_trichotomy (n - l) ψ₂.rank with hsub | heq | hgt
    · simp [hln.le, hln.ne', hln, hsub, show n ≠ l + ψ₂.rank by omega]
    · obtain rfl : n = l + ψ₂.rank := by omega
      simp [hlc, show ψ₂.rank ≠ 0 by omega, show ψ₂.rank ≠ 1 by omega]
    · simp [hln.le, hln.ne', hln, show ¬(n - l < ψ₂.rank) by omega, show n ≠ l + 1 by omega,
        show n ≠ l + ψ₂.rank by omega, coeff_eq_zero_of_natDegree_lt (ψ₂.rank_def ▸ hgt)]
private lemma sum_Icc_filter_cancel {θ : K} (ψ₂ : DrinfeldModule F K θ) {b : K} (hb : b ≠ 0)
    (d : K) {h : ℕ} (hr₂ : 2 ≤ ψ₂.rank) (hh : ψ₂.rank ≤ h) {k n : ℕ} (hk1 : 1 ≤ k)
    (hk2 : k ≤ explicitDualDeg ψ₂.rank h - 1) (hn : ψ₂.rank ≤ n) :
    (if k = 1 then (if n = h then -d else 0) else if n - 1 ≤ explicitM ψ₂.rank h (k - 1) then
       frobPow F K 1 (xiCoeffAux ψ₂ b d h (k - 1) (n - 1)) else 0) +
    (if n ≤ explicitM ψ₂.rank h k then xiCoeffAux ψ₂ b d h k n * (θ - frobPow F K n θ) else 0) -
    (∑ l ∈ Finset.range (explicitM ψ₂.rank h k + 1), if l < n ∧ n - l < ψ₂.rank then
       xiCoeffAux ψ₂ b d h k l * frobPow F K l (ψ₂.atT.coeff (n - l)) else 0) -
    (if n - ψ₂.rank ≤ explicitM ψ₂.rank h k then
       xiCoeffAux ψ₂ b d h k (n - ψ₂.rank) * frobPow F K (n - ψ₂.rank) b else 0) = 0 := by
  set l' := n - ψ₂.rank; have hnl : n = l' + ψ₂.rank := (Nat.sub_add_cancel hn).symm
  have hpred : (if k = 1 then (if n = h then -d else 0) else if n - 1 ≤ explicitM ψ₂.rank h
        (k - 1) then frobPow F K 1 (xiCoeffAux ψ₂ b d h (k - 1) (n - 1)) else 0) =
      if explicitM ψ₂.rank h k < l' then 0 else if l' = explicitM ψ₂.rank h k then (if k = 1 then
        -d else frobPow F K 1 (xiCoeffAux ψ₂ b d h (k - 1) (explicitM ψ₂.rank h (k - 1))))
      else if k = 1 then 0 else frobPow F K 1 (xiCoeffAux ψ₂ b d h (k - 1)
        (l' + ψ₂.rank - 1)) := by
    rcases eq_or_ne k 1 with rfl | hk
    · have : explicitM ψ₂.rank h 1 + ψ₂.rank = h := by simp [explicitM_def, Nat.sub_add_cancel hh]
      split_ifs <;> first | omega | rfl
    · have := explicitM_add_pred_eq hr₂ hh (by omega : 2 ≤ k) hk2; rw [hnl]
      split_ifs <;> first | omega | rfl |
        rw [show l' + ψ₂.rank - 1 = explicitM ψ₂.rank h (k - 1) by omega]
  rw [hpred]; set M := explicitM ψ₂.rank h k
  set S3 := ∑ l ∈ Finset.range (M + 1), if l < n ∧ n - l < ψ₂.rank then
    xiCoeffAux ψ₂ b d h k l * frobPow F K l (ψ₂.atT.coeff (n - l)) else 0
  have h3z (hM : M ≤ l') : S3 = 0 := Finset.sum_eq_zero fun l hl ↦ by
    rw [Finset.mem_range] at hl; simp [show ¬(n - l < ψ₂.rank) by omega]
  by_cases hgt : M < l'
  · rw [h3z hgt.le]; simp [hgt, show ¬(n ≤ M) by omega, show ¬(l' ≤ M) by omega]
  · rw [not_lt] at hgt
    have hfb : frobPow F K l' b ≠ 0 := (frobPow_apply F K l' b).symm ▸ pow_ne_zero _ hb
    rcases eq_or_lt_of_le hgt with htop | hlt
    · rw [h3z htop.ge]; simp only [htop, lt_irrefl, ↓reduceIte, show ¬(n ≤ M) by omega,
        add_zero, sub_zero, le_rfl]; dsimp only [M]; rw [xiCoeffAux_eq_top ψ₂ b d hr₂ hh hk1,
        div_mul_cancel₀ _ ((show l' = explicitM ψ₂.rank h k from htop) ▸ hfb), sub_self]
    · have hS3 {K' : ℕ} (idx : ℕ → ℕ)
          (hinj : ∀ a ∈ Finset.Icc 1 K', ∀ b ∈ Finset.Icc 1 K', idx a = idx b → a = b)
          (hiff : ∀ l, (l < M + 1 ∧ l < n ∧ n - l < ψ₂.rank) ↔
            ∃ j, (1 ≤ j ∧ j ≤ K') ∧ idx j = l) : S3 = ∑ j ∈ Finset.Icc 1 K',
            xiCoeffAux ψ₂ b d h k (idx j) * frobPow F K (idx j) (ψ₂.atT.coeff (n - idx j)) := by
        rw [show S3 = ∑ l ∈ (Finset.range (M + 1)).filter (fun l ↦ l < n ∧ n - l < ψ₂.rank),
            xiCoeffAux ψ₂ b d h k l * frobPow F K l (ψ₂.atT.coeff (n - l)) from
            (Finset.sum_filter _ _).symm, show (Finset.range (M + 1)).filter _ =
            (Finset.Icc 1 K').image idx from by ext l; simpa using hiff l, Finset.sum_image hinj]
      by_cases hmid : M < l' + ψ₂.rank
      · rw [hS3 (K' := M - l') (fun j ↦ l' + j) (fun _ _ _ _ h ↦ by omega)
            (fun l ↦ ⟨fun ⟨_, h⟩ ↦ ⟨l - l', by omega, by omega⟩, fun ⟨j, _, hj⟩ ↦ by omega⟩),
          Finset.sum_congr rfl fun j _ ↦ by rw [show n - (l' + j) = ψ₂.rank - j by omega]]
        simp only [show ¬(M < l') by omega, hlt.ne, ↓reduceIte, show ¬(n ≤ M) by omega,
          add_zero, hlt.le]; dsimp only [M]
        rw [xiCoeffAux_eq_mid ψ₂ b d hr₂ hh hk1 hlt hmid, div_mul_cancel₀ _ hfb, sub_self]
      · rw [not_lt] at hmid
        rw [hS3 (K' := ψ₂.rank - 1) (fun j ↦ l' + ψ₂.rank - j)
            (fun _ ha _ hb h ↦ by simp only [Finset.mem_Icc] at ha hb; omega)
            (fun l ↦ ⟨fun ⟨_, h⟩ ↦ ⟨n - l, by omega, by omega⟩, fun ⟨j, _, hj⟩ ↦ by omega⟩)]
        simp only [show ¬(M < l') by omega, hlt.ne, ↓reduceIte, show n ≤ M by omega, hlt.le]
        rw [Finset.sum_congr rfl fun j hj ↦ by have := Finset.mem_Icc.mp hj; rw [show n -
            (l' + ψ₂.rank - j) = j by omega], xiCoeffAux_eq_low ψ₂ b d hr₂ hh hk1 hmid,
          div_mul_cancel₀ _ hfb, hnl]; ring
private lemma sum_high_coeff_eq_zero {θ : K} (ψ₂ : DrinfeldModule F K θ) {b : K} (hb : b ≠ 0)
    (d : K) {h : ℕ} (hr₂ : 2 ≤ ψ₂.rank) (hh : ψ₂.rank ≤ h) {L : Type w} [Field L]
    [Algebra F L] [Algebra K L] [IsScalarTower F K L] (c : L) {n : ℕ} (hn : ψ₂.rank ≤ n) :
    let f := Algebra.algHom F K L; let D := explicitDualDeg ψ₂.rank h;
    let M := explicitM ψ₂.rank h; let ξ := xiCoeffAux ψ₂ b d h;
    -(if n = h then frobPow F L 1 c * f d else 0) +
      ∑ k ∈ Finset.Icc 1 (D - 1), ∑ l ∈ Finset.range (M k + 1),
        ((if n = l then frobPow F L k c * f (ξ k l * (θ - frobPow F K l θ)) else 0) +
         (if n = l + 1 then frobPow F L (k + 1) c * f (frobPow F K 1 (ξ k l)) else 0) -
         (if l < n ∧ n - l < ψ₂.rank then
            frobPow F L k c * f (ξ k l * frobPow F K l (ψ₂.atT.coeff (n - l))) else 0) -
         (if n = l + ψ₂.rank then frobPow F L k c * f (ξ k l * frobPow F K l b) else 0)) = 0 := by
  intro f D M ξ; have hD2 : 2 ≤ D := explicitDualDeg_ge_two ψ₂.rank h
  have hpull (k : ℕ) (p : Prop) [Decidable p] (a : K) : (if p then frobPow F L k c * f a else 0) =
      frobPow F L k c * f (if p then a else 0) := by split_ifs <;> simp
  conv_lhs => arg 2; tactic =>
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hpull, ← Finset.mul_sum, ← map_sum,
      eq_comm (a := n), show ∀ l, (l + 1 = n) ↔ (l = n - 1) from fun _ ↦ by omega,
      show ∀ l, (l + ψ₂.rank = n) ↔ (l = n - ψ₂.rank) from fun _ ↦ by omega,
      Finset.sum_ite_eq', Finset.mem_range, Nat.lt_succ_iff]
  have hB' : -(if n = h then frobPow F L 1 c * f d else 0) +
      ∑ k ∈ Finset.Icc 1 (D - 1), frobPow F L (k + 1) c *
        f (if n - 1 ≤ M k then frobPow F K 1 (ξ k (n - 1)) else 0) =
      ∑ k ∈ Finset.Icc 1 (D - 1), frobPow F L k c * f (if k = 1 then (if n = h then -d else 0)
        else if n - 1 ≤ M (k - 1) then frobPow F K 1 (ξ (k - 1) (n - 1)) else 0) := by
    have hlast : ¬(n - 1 ≤ M (D - 1)) := by
      have hm1 : M (D - 1) = (h - 1) % (ψ₂.rank - 1) := explicitM_last_eq_mod hr₂ hh
      have := Nat.mod_lt (h - 1) (by omega : 0 < ψ₂.rank - 1); omega
    rw [show D - 1 = (D - 2) + 1 by omega, Finset.sum_Icc_succ_top (by omega : 1 ≤ (D - 2) + 1),
      show (D - 2) + 1 = D - 1 by omega, ite_eq_right_iff.mpr fun hc ↦ absurd hc hlast, map_zero,
      mul_zero, add_zero, ← Finset.insert_Icc_succ_left_eq_Icc (by omega : 1 ≤ D - 1),
      Order.succ_eq_add_one, Finset.sum_insert (by simp)]
    simp only [↓reduceIte]; congr 1; · split_ifs <;> simp [map_neg]
    exact Finset.sum_bij (fun k _ ↦ k + 1)
      (fun _ hk ↦ Finset.mem_Icc.mpr <| by have := Finset.mem_Icc.mp hk; omega)
      (fun _ _ _ _ h ↦ by omega) (fun k hk ↦ ⟨k - 1, Finset.mem_Icc.mpr <| by
        have := Finset.mem_Icc.mp hk; omega, by have := Finset.mem_Icc.mp hk; omega⟩)
      fun k hk ↦ by
        have := Finset.mem_Icc.mp hk
        simp only [show k + 1 ≠ 1 by omega, ↓reduceIte, add_tsub_cancel_right]
  rw [show ∀ H A B C E : L, -H + ((A + B - C) - E) = (-H + B) + A - C - E from fun _ _ _ _ _ ↦
    by ring, hB', ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun k hk ↦ ?_; have hk' := Finset.mem_Icc.mp hk
  rw [← mul_add, ← mul_sub, ← mul_sub, ← map_add, ← map_sub, ← map_sub,
    sum_Icc_filter_cancel ψ₂ hb d hr₂ hh hk'.1 hk'.2 hn, map_zero, mul_zero]
private lemma coeff_finSum_C_mul_X_pow_succ {L : Type w} [Field L] [Algebra F L]
    (m : ℕ) (g : Fin m → L) (i : Fin m) :
    (∑ r : Fin m, C (g r) * (X : FrobeniusSkewPoly F L) ^ (r.1 + 1)).coeff (i.1 + 1) = g i := by
  rw [finsetSum_coeff, Finset.sum_eq_single i (fun r _ hr ↦ by
    rw [coeff_C_mul_X_pow_aux, ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (by omega)) hr])
    (fun h ↦ absurd (Finset.mem_univ _) h), coeff_C_mul_X_pow_aux]; simp
private lemma dualBideriv_C_mul_X_pow_eq_of_rem {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (hr₁ : 2 ≤ ψ₁.rank) (hr₂ : 2 ≤ ψ₂.rank) (m : ℕ) (hm : 1 ≤ m) (d : K)
    (rhs : Fin (ψ₂.rank - 1) → FrobeniusSkewPoly F K)
    (hrem : ∀ (L : Type v) [Field L] [Algebra F L] [Algebra K L] [IsScalarTower F K L]
      (hpos₂ : 0 < (baseChangeAlgHom F K (Algebra.algHom F K L) ψ₂.atT).natDegree) (c : L),
      let f := Algebra.algHom F K L
      remModDrinfeld (ψ₂.baseChange f hpos₂) (by rw [DrinfeldModule.rank_def,
        DrinfeldModule.baseChange_atT, natDegree_baseChangeAlgHom, ← ψ₂.rank_def]; exact hr₂)
        (-(C (frobPow F L 1 c * f (d / ψ₁.leadCoeff)) * X ^ m)) =
        ∑ i : Fin (ψ₂.rank - 1), C (evalLinearHom F K L (rhs i) c) * X ^ (i.1 + 1))
    (i : Fin (ψ₂.rank - 1)) :
    dualBideriv ψ₁ ψ₂ (C d * X ^ m) i ⟨ψ₁.rank - 2, by omega⟩ = rhs i := by
  let L := AlgebraicClosure K; have : Infinite L := infinite_of_isAlgClosed L
  rw [← sub_eq_zero]; refine eq_zero_of_evalLinearHom_eq_zero (F := F) (K := K) L fun c ↦ ?_
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero]; let f := Algebra.algHom F K L
  have hpos₂ : 0 < (baseChangeAlgHom F K f ψ₂.atT).natDegree :=
    natDegree_baseChangeAlgHom (F := F) f ψ₂.atT ▸ ψ₂.pos_rank
  have hspec :=
    dualBideriv_eval_spec ψ₁ ψ₂ (C d * X ^ m) hr₁ hr₂ (by simp [show m ≠ 0 by omega]) L c
  dsimp only at hspec
  rw [map_mul, map_pow, baseChangeAlgHom_C, baseChangeAlgHom_X, ← mul_assoc, ← C_mul,
    ← frobPow_one, div_mul_eq_mul_div, mul_div_assoc, ← map_div₀, hrem L hpos₂ c] at hspec
  simpa only [coeff_finSum_C_mul_X_pow_succ (ψ₂.rank - 1) _ i] using
    congrArg (fun p : FrobeniusSkewPoly F L ↦ p.coeff (i.1 + 1)) hspec
private lemma dualBideriv_C_mul_X_pow_gen {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (hr₁ : 2 ≤ ψ₁.rank) (hr₂ : 2 ≤ ψ₂.rank) {h : ℕ} (hh : ψ₂.rank ≤ h) (d : K)
    (i : Fin (ψ₂.rank - 1)) : dualBideriv ψ₁ ψ₂ (C d * X ^ h) i ⟨ψ₁.rank - 2, by omega⟩ =
      explicitDualLastColGen ψ₂ ψ₂.leadCoeff (d / ψ₁.leadCoeff) h i 0 := by
  refine dualBideriv_C_mul_X_pow_eq_of_rem ψ₁ ψ₂ hr₁ hr₂ h (by omega) d
    (fun r ↦ explicitDualLastColGen ψ₂ ψ₂.leadCoeff (d / ψ₁.leadCoeff) h r 0)
    (fun L _ _ _ _ hpos₂ c ↦ ?_) i
  intro f; let ψ₂L := ψ₂.baseChange f hpos₂
  have hr₂L : ψ₂L.rank = ψ₂.rank := by rw [DrinfeldModule.rank_def,
    DrinfeldModule.baseChange_atT, natDegree_baseChangeAlgHom, ← ψ₂.rank_def]
  set D := explicitDualDeg ψ₂.rank h; set b := ψ₂.leadCoeff; set d' := d / ψ₁.leadCoeff
  let ξ := xiCoeffAux ψ₂ b d' h; let M := explicitM ψ₂.rank h
  let u : FrobeniusSkewPoly F L := ∑ k ∈ Finset.Icc 1 (D - 1),
    ∑ l ∈ Finset.range (M k + 1), C (frobPow F L k c * f (ξ k l)) * X ^ l
  let r : FrobeniusSkewPoly F L := ∑ m : Fin (ψ₂.rank - 1),
    C (evalLinearHom F K L (explicitDualLastColGen ψ₂ b d' h m 0) c) * X ^ (m.1 + 1)
  have hr_coeff (n : ℕ) (hn : n = 0 ∨ ψ₂.rank ≤ n) : r.coeff n = 0 := by
    rw [finsetSum_coeff]; exact Finset.sum_eq_zero fun m _ ↦ by
      rw [coeff_C_mul_X_pow_aux]; simp [show n ≠ m.1 + 1 by have := m.isLt; omega]
  have hle : r.natDegree ≤ ψ₂.rank - 1 :=
    natDegree_le_iff.mpr fun n hn ↦ hr_coeff n (Or.inr (by omega))
  have hr_deg : r.natDegree < ψ₂L.rank := hr₂L ▸ hle.trans_lt (by omega)
  have hdiff : -(C (frobPow F L 1 c * f d') * X ^ h) - (u * ψ₂L.atT - (C (f θ) + X) * u) = r := by
    refine TauCeti.OreExtension.ext fun n ↦ ?_
    have hu_exp : -(u * ψ₂L.atT - (C (f θ) + X) * u) = ∑ k ∈ Finset.Icc 1 (D - 1),
        ∑ l ∈ Finset.range (M k + 1), -((C (frobPow F L k c * f (ξ k l)) * X ^ l) * ψ₂L.atT -
          (C (f θ) + X) * (C (frobPow F L k c * f (ξ k l)) * X ^ l)) := by
      simp only [u, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_neg_distrib]
    rw [sub_eq_add_neg, ← add_comm (-(u * ψ₂L.atT - (C (f θ) + X) * u)), add_comm, coeff_add,
      coeff_neg, coeff_C_mul_X_pow_aux, hu_exp, finsetSum_coeff]
    simp_rw [finsetSum_coeff]; dsimp only [ψ₂L, f]; simp_rw [inner_monomial_coeff ψ₂ hr₂ hpos₂ c]
    rcases eq_or_ne n 0 with rfl | hn0
    · rw [hr_coeff 0 (Or.inl rfl), ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (by omega),
        neg_zero, zero_add]
      refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
      by_cases h0l : l = 0 <;> [
        (subst h0l; simp [show (0 : ℕ) ≠ ψ₂.rank by omega, frobPow_zero F K]);
        simp [Ne.symm h0l, show ¬(l < 0) by omega, show (0 : ℕ) ≠ l + ψ₂.rank by omega]]
    · by_cases hnlt : n < ψ₂.rank
      · let m₀ : Fin (ψ₂.rank - 1) := ⟨n - 1, by omega⟩
        have hm₀ : m₀.1 + 1 = n := by dsimp [m₀]; omega
        rw [← hm₀, coeff_finSum_C_mul_X_pow_succ (ψ₂.rank - 1) _ m₀, hm₀, explicitDualLastColGen,
          ite_eq_right_iff.mpr fun hnh ↦ absurd hnh (by omega), neg_zero, zero_add]
        simp_rw [Matrix.sum_apply, map_sum, LinearMap.sum_apply]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
        have hnlr : n ≠ l + ψ₂.rank := by omega
        have hev (a : K) (k' : ℕ) : evalLinearHom F K L (C a * X ^ k') c =
            frobPow F L k' c * f a := evalLinearHom_C_mul_X_pow_aux a k' c
        rw [deltaKL_apply, hm₀]; dsimp only [ξ]; rcases lt_trichotomy n l with h1 | rfl | h1
        · simp [h1, h1.ne, show n ≠ l + 1 by omega, show ¬(l < n) by omega, hnlr]
        · simp only [lt_self_iff_false, ↓reduceIte, show n ≠ n + 1 by omega, false_and,
            show n ≠ n + ψ₂.rank by omega, add_zero, sub_zero, hev]; rfl
        · by_cases h3 : n = l + 1
          · subst h3; simp only [show ¬(l + 1 < l) by omega, show l + 1 ≠ l by omega, ↓reduceIte,
              show m₀.1 = l from Nat.add_sub_cancel l 1, show 1 < ψ₂.rank by omega, hnlr,
              map_sub, LinearMap.sub_apply, hev, show l + 1 - l = 1 by omega, h1, true_and,
              zero_add, sub_zero, frobPow_add, frobPow_one]; rfl
          · simp only [show ¬(n < l) by omega, h1.ne', ↓reduceIte, show m₀.1 ≠ l by
              dsimp [m₀]; omega, h3, h1, show n - l < ψ₂.rank by omega, hnlr, true_and,
              map_neg, LinearMap.neg_apply, neg_mul, hev, zero_add, sub_zero, zero_sub]; rfl
      · rw [not_lt] at hnlt; rw [hr_coeff n (Or.inr hnlt)]
        exact sum_high_coeff_eq_zero ψ₂ (DrinfeldModule.leadCoeff_ne_zero F K ψ₂) d' hr₂ hh c hnlt
  exact (eq_quotModDrinfeld_and_remModDrinfeld ψ₂L (hr₂L ▸ hr₂) u r hr_deg
    (by rw [← hdiff]; abel)).2.symm

/-- Theorem 7.2 (`thm:postac_duala`, `DDC.tex:1171-1255`): explicit closed-form formula for the
dual biderivation $\delta^\vee$ of a monic two-dimensional triangular $t$-module with
$\delta = d\tau^h$ and $r_1 > h \ge r_2 > 1$. -/
theorem dualBideriv_eq_explicitDual {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (hψ₁ : ψ₁.IsMonic) (hψ₂ : ψ₂.IsMonic) (hr₂ : 1 < ψ₂.rank) {h : ℕ} (hh₂ : ψ₂.rank ≤ h)
    (hh₁ : h < ψ₁.rank) (d : K) :
    dualBideriv ψ₁ ψ₂ (C d * X ^ h) = explicitDualMatrix ψ₁ ψ₂ d h := by
  refine Matrix.ext fun i j ↦ ?_; by_cases hj : j.1 + 1 < ψ₁.rank - 1
  · rw [dualBideriv_eq_zero_of_ne_last ψ₁ ψ₂ _ i j hj,
      explicitDualMatrix_eq_zero_of_ne_last ψ₁ ψ₂ d h i j hj]
  · rw [show j = ⟨ψ₁.rank - 2, by omega⟩ from Fin.ext (by dsimp; have := j.isLt; omega),
      explicitDualMatrix_apply, ite_eq_right_iff.mpr fun h1 ↦ by dsimp at h1; omega]
    have hgen := dualBideriv_C_mul_X_pow_gen ψ₁ ψ₂ (by omega) hr₂ hh₂ d i
    rwa [ψ₁.leadCoeff_def, (DrinfeldModule.isMonic_iff ψ₁).mp hψ₁, ψ₂.leadCoeff_def,
      (DrinfeldModule.isMonic_iff ψ₂).mp hψ₂, div_one,
      explicitDualLastColGen_one_eq ψ₂ d (by omega) hh₂] at hgen
end ExplicitDualThm

/-! ### 4. Proposition 5.1 (`prop:deg_dual_module`) and Example 7.1 (`exaple736`) -/

section DegreeAndExample

variable {F : Type u} {K : Type v} [Field F] [Fintype F] [Field K] [Algebra F K]

/-- For every Drinfeld module $\psi$ of rank $\ge 2$, $\deg_\tau \psi^\vee = 2$. -/
theorem deg_dualDrinfeld {θ : K} (ψ : DrinfeldModule F K θ) (hr : 2 ≤ ψ.rank) :
    (dualDrinfeld ψ).deg = 2 := by
  refine le_antisymm ?_ ((le_natDegree_of_ne_zero ?_).trans
    (TModule.entry_natDegree_le_deg (dualDrinfeld ψ) ⟨0, by omega⟩ ⟨ψ.rank - 2, by omega⟩))
  · rw [TModule.deg_def]; refine Finset.sup_le fun ij _ ↦ ?_
    rw [dualDrinfeld_atT, dualDrinfeldMatrix_apply]; by_cases hm : ij.2.1 + 1 < ψ.rank - 1
    · simp only [hm, ↓reduceIte]
      exact (natDegree_add_le _ _).trans (max_le (by split_ifs <;> simp) (by split_ifs <;> simp))
    · simp only [hm, ↓reduceIte]; refine (natDegree_add_le _ _).trans (max_le ((natDegree_sub_le
        _ _).trans (max_le (by split_ifs <;> simp) ((natDegree_mul_le _ _).trans (by simp)))) ?_)
      split_ifs <;> [exact (natDegree_mul_le _ _).trans (by simp); simp]
  · rw [dualDrinfeld_atT, dualDrinfeldMatrix_apply, ite_eq_right_iff.mpr (by dsimp; omega)]
    have h1 : (if (0 : ℕ) = ψ.rank - 2 then (C θ : FrobeniusSkewPoly F K) else 0).coeff 2 = 0 :=
      by split_ifs <;> simp
    have h2 : (C (ψ.atT.coeff 1 / ψ.leadCoeff) * (X : FrobeniusSkewPoly F K)).coeff 2 = 0 := by
      rw [← pow_one (X : FrobeniusSkewPoly F K), coeff_C_mul_X_pow_aux]; simp
    simp only [coeff_add, coeff_sub, C_mul_X_pow_eq_monomial, coeff_monomial, ↓reduceIte, h1, h2,
      sub_zero, zero_add, frobPow_apply]
    exact inv_ne_zero (pow_ne_zero _ (DrinfeldModule.leadCoeff_ne_zero F K ψ))
private lemma dualBideriv_C_mul_X_pow_lt {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (hr₁ : 2 ≤ ψ₁.rank) (hr₂ : 2 ≤ ψ₂.rank) {m : ℕ} (hm0 : 1 ≤ m) (hm : m < ψ₂.rank) (d : K)
    (i : Fin (ψ₂.rank - 1)) : dualBideriv ψ₁ ψ₂ (C d * X ^ m) i ⟨ψ₁.rank - 2, by omega⟩ =
      if i.1 + 1 = m then C (-(d / ψ₁.leadCoeff)) * X else 0 := by
  refine dualBideriv_C_mul_X_pow_eq_of_rem ψ₁ ψ₂ hr₁ hr₂ m hm0 d
    (fun r ↦ if r.1 + 1 = m then C (-(d / ψ₁.leadCoeff)) * X else 0)
    (fun L _ _ _ _ hpos₂ c ↦ ?_) i
  intro f; have hle : (-(C (frobPow F L 1 c * f (d / ψ₁.leadCoeff)) *
      (X : FrobeniusSkewPoly F L) ^ m)).natDegree ≤ m := by
    rw [← neg_mul, ← map_neg]; exact natDegree_C_mul_X_pow_le_aux _ m
  rw [remModDrinfeld_eq_self _ _ (by rw [DrinfeldModule.rank_def, DrinfeldModule.baseChange_atT,
      natDegree_baseChangeAlgHom, ← ψ₂.rank_def]; exact hle.trans_lt hm),
    Finset.sum_eq_single ⟨m - 1, by omega⟩ (fun r _ hr ↦ by
      rw [ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (by dsimp at h ⊢; omega)) hr]; simp)
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  have hm1 : (⟨m - 1, by omega⟩ : Fin (ψ₂.rank - 1)).1 + 1 = m := by dsimp; omega
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm1 h), hm1, map_mul (evalLinearHom F K L),
    mul_apply_eq_comp, evalLinearHom_C, evalLinearHom_X, ← frobPow_one, map_neg, neg_mul,
    map_neg, neg_mul, mul_comm (frobPow F L 1 c)]; rfl
private lemma skew_poly_sum_Icc {p : FrobeniusSkewPoly F K} (hp0 : diffConstAlgHom F K p = 0) :
    ∑ m ∈ Finset.Icc 1 p.natDegree, C (p.coeff m) * X ^ m = p := by
  refine TauCeti.OreExtension.ext fun n ↦ ?_
  rw [finsetSum_coeff]; simp_rw [coeff_C_mul_X_pow_aux, eq_comm (a := n)]
  simp only [Finset.sum_ite_eq', Finset.mem_Icc]; split_ifs with hn; · rfl
  · rcases eq_or_ne n 0 with rfl | hn0; · rw [← diffConstAlgHom_eq_coeff_zero, hp0]
    · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
private lemma natDegree_dualBideriv_C_mul_X_pow_le {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (hr₁ : 2 ≤ ψ₁.rank) (hr₂ : 2 ≤ ψ₂.rank) {m : ℕ} (hm : 1 ≤ m) (d : K)
    (i : Fin (ψ₂.rank - 1)) : (dualBideriv ψ₁ ψ₂ (C d * X ^ m) i
      ⟨ψ₁.rank - 2, by omega⟩).natDegree ≤ explicitDualDeg ψ₂.rank m := by
  by_cases hlt : m < ψ₂.rank
  · rw [dualBideriv_C_mul_X_pow_lt ψ₁ ψ₂ hr₁ hr₂ hm hlt d i]
    refine le_trans ?_ (explicitDualDeg_ge_two ψ₂.rank m)
    split_ifs <;> [exact (natDegree_mul_le _ _).trans (by simp); simp]
  · rw [not_lt] at hlt; rw [dualBideriv_C_mul_X_pow_gen ψ₁ ψ₂ hr₁ hr₂ hlt d i,
      explicitDualLastColGen, Matrix.sum_apply]
    refine (natDegree_finsetSum_le _ _).trans (Finset.sup_le fun k hk ↦ ?_)
    have := Finset.mem_Icc.mp hk; rw [Matrix.sum_apply]; exact (natDegree_finsetSum_le _ _).trans
      (Finset.sup_le fun l _ ↦ (natDegree_deltaKL_le ψ₂ k l _ i 0).trans (by omega))

/-- Proposition 5.1 (`prop:deg_dual_module`, `DDC.tex:716-729, 1035-1125`): for every
two-dimensional triangular $t$-module $\Upsilon(\psi_1, \psi_2, \delta)$ without nilpotence and
$\mathrm{rk}\,\psi_1 > \mathrm{rk}\,\psi_2 > 1$, the $\tau$-degree of $\Upsilon^\vee$ is
$\max\{2, \lfloor (\deg_\tau \delta - 1)/(\mathrm{rk}\,\psi_2 - 1) \rfloor + 1\}$. -/
theorem deg_dualTriangular {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ) (δ : FrobeniusSkewPoly F K)
    (hδ : diffConstAlgHom F K δ = 0) (hr₂ : 1 < ψ₂.rank) (hr : ψ₂.rank < ψ₁.rank) :
    (dualTriangular ψ₁ ψ₂ δ).deg = explicitDualDeg ψ₂.rank δ.natDegree := by
  have hr₂' : 2 ≤ ψ₂.rank := hr₂; have hr₁' : 2 ≤ ψ₁.rank := by omega
  have hsum := skew_poly_sum_Icc hδ; have hbid_le i j :
      (dualBideriv ψ₁ ψ₂ δ i j).natDegree ≤ explicitDualDeg ψ₂.rank δ.natDegree := by
    by_cases hj : j.1 + 1 < ψ₁.rank - 1
    · rw [dualBideriv_eq_zero_of_ne_last ψ₁ ψ₂ δ i j hj, natDegree_zero]; exact Nat.zero_le _
    · rw [show j = ⟨ψ₁.rank - 2, by omega⟩ from Fin.ext (by dsimp; have := j.isLt; omega)]
      conv_lhs => rw [← hsum, dualBideriv_sum, Matrix.sum_apply]
      exact (natDegree_finsetSum_le _ _).trans (Finset.sup_le fun m hm ↦
        (natDegree_dualBideriv_C_mul_X_pow_le ψ₁ ψ₂ hr₁' hr₂' (Finset.mem_Icc.mp hm).1 _ i).trans
          (explicitDualDeg_mono (Finset.mem_Icc.mp hm).2))
  have hdiag {ψ : DrinfeldModule F K θ} (hrψ : 2 ≤ ψ.rank) i j :
      ((dualDrinfeld ψ).atT i j).natDegree ≤ explicitDualDeg ψ₂.rank δ.natDegree :=
    (TModule.entry_natDegree_le_deg (dualDrinfeld ψ) i j).trans
      (by rw [deg_dualDrinfeld ψ hrψ]; exact explicitDualDeg_ge_two _ _)
  refine le_antisymm ?_ ?_
  · rw [TModule.deg_def]; refine Finset.sup_le fun ij _ ↦ ?_; rw [dualTriangular_atT]
    refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) ij.1 <;>
      refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) ij.2
    · exact (finBlockMatrix_castAdd_castAdd _ _ _ _ i₁ j₁).symm ▸ hdiag hr₂' i₁ j₁
    · exact (finBlockMatrix_castAdd_natAdd _ _ _ _ i₁ j₂).symm ▸ hbid_le i₁ j₂
    · rw [finBlockMatrix_natAdd_castAdd, Matrix.zero_apply, natDegree_zero]; exact Nat.zero_le _
    · exact (finBlockMatrix_natAdd_natAdd _ _ _ _ i₂ j₂).symm ▸ hdiag hr₁' i₂ j₂
  · by_cases hlt : δ.natDegree < ψ₂.rank
    · rw [explicitDualDeg_eq_two_of_lt hr₂' hlt, ← deg_dualDrinfeld ψ₂ hr₂', TModule.deg_def]
      exact Finset.sup_le fun ij _ ↦ by
        simpa [dualTriangular_atT] using TModule.entry_natDegree_le_deg
          (dualTriangular ψ₁ ψ₂ δ) (Fin.castAdd _ ij.1) (Fin.castAdd _ ij.2)
    · rw [not_lt] at hlt; set h := δ.natDegree; set D := explicitDualDeg ψ₂.rank h
      have hD2 : 2 ≤ D := explicitDualDeg_ge_two ψ₂.rank h
      have hδ0 : δ ≠ 0 := fun h0 ↦ by have : δ.natDegree = 0 := h0 ▸ natDegree_zero; omega
      let i₀ : Fin (ψ₂.rank - 1) := ⟨(h - 1) % (ψ₂.rank - 1), Nat.mod_lt _ (by omega)⟩
      let j₀ : Fin (ψ₁.rank - 1) := ⟨ψ₁.rank - 2, by omega⟩
      have hdelta_ne (ξ' : K) {l : ℕ} (hl : l ≠ i₀.1) :
          (deltaKL ψ₂ (D - 1) l ξ' i₀ 0).coeff D = 0 := by
        rw [deltaKL_apply]; split_ifs with _ _ h3; exacts [by simp,
          by rw [coeff_C_mul_X_pow_aux]; simp [show D ≠ D - 1 by omega], absurd h3 hl.symm,
          by rw [neg_mul, coeff_neg, coeff_C_mul_X_pow_aux]; simp [show D ≠ D - 1 by omega]]
      have hdelta_lt {k : ℕ} (hk : k < D - 1) (l : ℕ) (ξ' : K) :
          (deltaKL ψ₂ k l ξ' i₀ 0).coeff D = 0 :=
        coeff_eq_zero_of_natDegree_lt ((natDegree_deltaKL_le ψ₂ k l ξ' i₀ 0).trans_lt (by omega))
      have htop_le : D ≤ (dualBideriv ψ₁ ψ₂ δ i₀ j₀).natDegree := by
        refine le_natDegree_of_ne_zero ?_
        conv_lhs => rw [← hsum, dualBideriv_sum, Matrix.sum_apply, finsetSum_coeff]
        have hother : ∀ m ∈ Finset.Icc 1 h, m ≠ h →
            (dualBideriv ψ₁ ψ₂ (C (δ.coeff m) * X ^ m) i₀ j₀).coeff D = 0 := by
          intro m hm hmh; have hm' := Finset.mem_Icc.mp hm; by_cases hm_lt : m < ψ₂.rank
          · rw [dualBideriv_C_mul_X_pow_lt ψ₁ ψ₂ hr₁' hr₂' hm'.1 hm_lt (δ.coeff m) i₀]
            split_ifs <;> [rw [← pow_one (X : FrobeniusSkewPoly F K), coeff_C_mul_X_pow_aux,
              ite_eq_right_iff.mpr fun h1 ↦ by omega]; simp]
          · rw [not_lt] at hm_lt; rw [dualBideriv_C_mul_X_pow_gen ψ₁ ψ₂ hr₁' hr₂' hm_lt
              (δ.coeff m) i₀, explicitDualLastColGen, Matrix.sum_apply, finsetSum_coeff]
            refine Finset.sum_eq_zero fun k hk ↦ ?_
            rw [Matrix.sum_apply, finsetSum_coeff]; have hk' := Finset.mem_Icc.mp hk
            have hDm := explicitDualDeg_mono (r₂ := ψ₂.rank) hm'.2
            rcases lt_or_eq_of_le (show k ≤ D - 1 by omega) with hklt | rfl
            · exact Finset.sum_eq_zero fun l _ ↦ hdelta_lt hklt l _
            · refine Finset.sum_eq_zero fun l hl ↦ hdelta_ne _ ?_
              have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
              have hMm := explicitM_last_eq_mod hr₂' hm_lt
              have := explicitDualDeg_eq_of_le hr₂' hm_lt
              have := explicitDualDeg_eq_of_le hr₂' hlt
              have hdm := Nat.div_add_mod (m - 1) (ψ₂.rank - 1)
              have := Nat.div_add_mod (h - 1) (ψ₂.rank - 1)
              rw [show explicitDualDeg ψ₂.rank m - 1 = D - 1 by omega] at hMm
              rw [show (m - 1) / (ψ₂.rank - 1) = (h - 1) / (ψ₂.rank - 1) by omega] at hdm
              dsimp [i₀]; omega
        rw [Finset.sum_eq_single h hother (fun hn ↦ absurd (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
            hn), dualBideriv_C_mul_X_pow_gen ψ₁ ψ₂ hr₁' hr₂' hlt (δ.coeff h) i₀,
          explicitDualLastColGen]
        simp_rw [Matrix.sum_apply, finsetSum_coeff]
        rw [Finset.sum_eq_single (D - 1) (fun k hk hne ↦ Finset.sum_eq_zero fun l _ ↦
            hdelta_lt (lt_of_le_of_ne (Finset.mem_Icc.mp hk).2 hne) l _)
            (fun hn ↦ absurd (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) hn),
          Finset.sum_eq_single i₀.1 (fun l _ hli ↦ hdelta_ne _ hli) (fun hn ↦ absurd le_rfl (by
            rwa [Finset.mem_range, Nat.lt_succ_iff, explicitM_last_eq_mod hr₂' hlt] at hn))]
        simp only [deltaKL_apply, show ¬(i₀.1 + 1 < i₀.1) by omega, show ¬(i₀.1 + 1 = i₀.1)
          by omega, ↓reduceIte, coeff_sub, coeff_C_mul_X_pow_aux, show D - 1 + 1 = D by omega,
          show D ≠ D - 1 by omega, sub_zero]
        rw [← show explicitM ψ₂.rank h (D - 1) = i₀.1 from explicitM_last_eq_mod hr₂' hlt,
          frobPow_apply]
        exact pow_ne_zero _ (xiCoeffAux_top_ne_zero ψ₂ (DrinfeldModule.leadCoeff_ne_zero F K ψ₂)
          (div_ne_zero (leadingCoeff_def (R := K) δ ▸ leadingCoeff_eq_zero.not.mpr hδ0)
            (DrinfeldModule.leadCoeff_ne_zero F K ψ₁)) hr₂' hlt (D - 1) (by omega) le_rfl)
      exact htop_le.trans <| by
        simpa [dualTriangular_atT] using TModule.entry_natDegree_le_deg
          (dualTriangular ψ₁ ψ₂ δ) (Fin.castAdd _ i₀) (Fin.natAdd _ j₀)

/-- Example 7.1 (`exaple736`, `DDC.tex:1129-1151`): explicit recurrences and dual biderivation
matrix entries for $(r_1, r_2, h) = (7, 3, 6)$ and $\delta = d\tau^6$. -/
theorem example_7_1 {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (hψ₁ : ψ₁.IsMonic) (hψ₂ : ψ₂.IsMonic) (hr₁ : ψ₁.rank = 7) (hr₂ : ψ₂.rank = 3) (d : K) :
    let b₁ := ψ₂.atT.coeff 1; let b₂ := ψ₂.atT.coeff 2; let ξ := xiCoeff ψ₂ d 6
    explicitDualDeg ψ₂.rank 6 = 3 ∧
    (d ≠ 0 → (dualTriangular ψ₁ ψ₂ (C d * X ^ 6)).deg = 3) ∧
    ξ 1 3 = -d ∧ ξ 1 2 = -(ξ 1 3 * frobPow F K 3 b₂) ∧
    ξ 1 1 = -(ξ 1 3 * frobPow F K 3 b₁) - ξ 1 2 * frobPow F K 2 b₂ ∧
    ξ 1 0 = ξ 1 3 * (θ - frobPow F K 3 θ) - ξ 1 2 * frobPow F K 2 b₁ -
      ξ 1 1 * frobPow F K 1 b₂ ∧
    ξ 2 1 = frobPow F K 1 (ξ 1 3) ∧ ξ 2 0 = frobPow F K 1 (ξ 1 2) - ξ 2 1 * frobPow F K 1 b₂ ∧
    (∀ i j, j.1 + 1 < 6 → dualBideriv ψ₁ ψ₂ (C d * X ^ 6) i j = 0) ∧
    dualBideriv ψ₁ ψ₂ (C d * X ^ 6) ⟨0, by omega⟩ ⟨5, by omega⟩ =
      C (ξ 1 1 * (θ - frobPow F K 1 θ) - ξ 1 0 * b₁) * X +
        C (frobPow F K 1 (ξ 1 0) - ξ 2 0 * b₁ + ξ 2 1 * (θ - frobPow F K 1 θ)) * X ^ 2 +
        C (frobPow F K 1 (ξ 2 0)) * X ^ 3 ∧
    dualBideriv ψ₁ ψ₂ (C d * X ^ 6) ⟨1, by omega⟩ ⟨5, by omega⟩ =
      C (ξ 1 2 * (θ - frobPow F K 2 θ) - ξ 1 0 * b₂ - ξ 1 1 * frobPow F K 1 b₁) * X +
        C (frobPow F K 1 (ξ 1 1) - ξ 2 0 * b₂ - ξ 2 1 * frobPow F K 1 b₁) * X ^ 2 +
        C (frobPow F K 1 (ξ 2 1)) * X ^ 3 := by
  intro b₁ b₂ ξ
  have hD : explicitDualDeg ψ₂.rank 6 = 3 := by rw [hr₂, explicitDualDeg_def]; decide
  have hM1 : explicitM ψ₂.rank 6 1 = 3 := by rw [hr₂, explicitM_def]
  have hM2 : explicitM ψ₂.rank 6 2 = 1 := by rw [hr₂, explicitM_def]
  have hr2' : 2 ≤ ψ₂.rank := by omega
  have hh6 : ψ₂.rank ≤ 6 := by omega
  have hcol (i : Fin (ψ₂.rank - 1)) : dualBideriv ψ₁ ψ₂ (C d * X ^ 6) i ⟨5, by omega⟩ =
      explicitDualLastCol ψ₂ d 6 i 0 := by
    rw [dualBideriv_eq_explicitDual ψ₁ ψ₂ hψ₁ hψ₂ (h := 6) (by omega) hh6 (by omega) d,
      explicitDualMatrix_apply, ite_eq_right_iff.mpr fun hlt ↦ by dsimp at hlt; omega]
  refine ⟨hD, fun hd ↦ by rw [deg_dualTriangular ψ₁ ψ₂ _ (by simp) (by omega) (by omega),
      C_mul_X_pow_eq_monomial, natDegree_monomial 6 hd, hD],
    by simpa [ξ, hM1] using xiCoeff_eq_top_one ψ₂ d hr2' hh6, ?_, ?_, ?_,
    by simpa [ξ, hM2, hM1] using xiCoeff_eq_top_succ ψ₂ d hr2' hh6 le_rfl, ?_,
    fun i j hj ↦ dualBideriv_eq_zero_of_ne_last ψ₁ ψ₂ _ i j (by omega), ?_, ?_⟩
  · dsimp only [ξ, b₂]; rw [xiCoeff_eq_mid ψ₂ d hr2' hh6 le_rfl (by rw [hM1]; decide)
      (by rw [hM1, hr₂]; decide), hM1, hr₂]; simp
  · dsimp only [ξ, b₁, b₂]; rw [xiCoeff_eq_mid ψ₂ d hr2' hh6 le_rfl (by rw [hM1]; decide)
      (by rw [hM1, hr₂]; decide), hM1, hr₂, show Finset.Icc 1 (3 - 1) = {1, 2} from rfl,
      Finset.sum_pair (by decide)]; simp only [Nat.reduceSub, ↓reduceIte, zero_sub]; ring
  · dsimp only [ξ, b₁, b₂]; rw [xiCoeff_eq_low ψ₂ d hr2' hh6 le_rfl (by omega), hr₂,
      show Finset.Icc 1 (3 - 1) = {1, 2} from rfl, Finset.sum_pair (by decide)]
    simp only [↓reduceIte, zero_sub]; ring
  · dsimp only [ξ, b₂]; rw [xiCoeff_eq_mid ψ₂ d hr2' hh6 (by omega) (by rw [hM2]; decide)
      (by rw [hM2, hr₂]; decide), hM2, hr₂]; simp
  all_goals
    first | rw [hcol ⟨0, by omega⟩] | rw [hcol ⟨1, by omega⟩]
    rw [explicitDualLastCol_def, hD, hM2, congrArg Finset.range hr₂]
    simp only [Nat.reduceSub, Finset.Icc_self, Finset.sum_singleton, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, Matrix.add_apply, deltaKL_apply]
    norm_num; simp only [sub_mul, add_mul, ξ, b₁, b₂, C_mul_X_pow_eq_monomial]; abel
end DegreeAndExample
end Papers.arxiv_2606_14399
end

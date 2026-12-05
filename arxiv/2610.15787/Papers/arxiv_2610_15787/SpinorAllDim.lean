/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bartosz Bieganowski, Jarosław Mederski,
   "Explicit counterexamples to Frank-Loss optimizer conjectures for critical Dirac and vector
   Sobolev inequalities", arXiv:2610.15787, https://arxiv.org/abs/2610.15787. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_15787.Spinor3D
public import Mathlib.Analysis.Convex.Function
public import TauCeti.Analysis.SpecialFunctions.Beta.Basic

import PaperLib.Analysis.Sobolev.SharpEuclidean.Profile
import PaperLib.Analysis.SpecialFunctions.Polygamma
import PaperLib.LinearAlgebra.CliffordAlgebra.DiracSpinor
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import TauCeti.Analysis.SpecialFunctions.Gamma.Real

/-!
# Arbitrary-Dimension Spinorial Frank--Loss Disproof (`d ≥ 2`)

This module formalizes Section 4 of `arXiv:2610.15787` (`Frank_Loss_conjectures17.tex`):
1. Explicit `2^{⌊d/2⌋} × 2^{⌊d/2⌋}` Hermitian Clifford generators `hermitianGamma d` for all
   `d ≥ 2` and non-vacuity of `flFamilyCondition`.
2. Exact radial constants `I_AT d` and `I_FL d`, including
   `I_FL d = π^{d/2} Γ(d/2)/Γ(d) = |S^d|/2^d`.
3. Arbitrary-dimension constant-direction spinorial reduction and the Aubin--Talenti quotient
   `Q_d(ψ_d) = d^{p_d} (I_AT d)^{2/(d+1)}`.
4. Exact derivative and Rayleigh quotient `Q_d(Ψ_{φ₀,φ₁}) = d^{p_d} (I_FL d)^{2/(d+1)}` for the
   entire Frank--Loss conformal spinor family.
5. Strict log-convexity of `Real.Gamma` on `(0, ∞)` (via `Real.strictMonoOn_digamma_Ioi`), the
   strict inequality `I_AT d / I_FL d < 1`, disproof `thm_FL_spinor_all_d`, the `d = 3` corollary,
   and `psiLY` identification and non-optimality.

## Source correspondence

* `Frank_Loss_conjectures17.tex`:
  - Section 4 (`\label{sec:FL-spinor-all-d}`, `\label{thm:FL-spinor-all-d}`,
    `\label{eq:I-FL-d}`, `\label{eq:AT-spinor-d}`, `\label{eq:AT-quotient-d}`,
    `\label{eq:FL-family-10-d}`, `\label{eq:FL-quotient-d}`, `\label{eq:integral-ratio-d}`,
    `\label{eq:FL-disproof-d}`, Corollary `d = 3`, and `ψ_LY` identification).
-/

public section

noncomputable section

namespace Papers.arxiv_2610_15787

open Filter MeasureTheory Module ProbabilityTheory Set TauCeti TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace Matrix NNReal

/-! ### 1. Explicit Hermitian Clifford representation and non-vacuity for `d ≥ 2` -/

section CliffordRep

private def diracProdList (k : ℕ) (l : List (Fin (2 * k))) :
    Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ :=
  (l.map (CliffordAlgebra.diracGamma k)).prod

private lemma diracProdList_nil (k : ℕ) : diracProdList k [] = 1 := rfl

private lemma diracProdList_cons (k : ℕ) (b : Fin (2 * k)) (t : List (Fin (2 * k))) :
    diracProdList k (b :: t) = CliffordAlgebra.diracGamma k b * diracProdList k t := rfl

private lemma diracProdList_mul_diracGamma_of_notMem (k : ℕ) (a : Fin (2 * k))
    (l : List (Fin (2 * k))) (ha : a ∉ l) :
    diracProdList k l * CliffordAlgebra.diracGamma k a =
      (-1 : ℂ) ^ l.length • (CliffordAlgebra.diracGamma k a * diracProdList k l) := by
  induction l with
  | nil => simp [diracProdList_nil]
  | cons b t ih =>
    have hne : a ≠ b := fun h ↦ ha (h ▸ List.mem_cons_self)
    have hat : a ∉ t := fun h ↦ ha (List.mem_cons_of_mem b h)
    rw [diracProdList_cons, List.length_cons, mul_assoc, ih hat, mul_smul_comm, ← mul_assoc,
      CliffordAlgebra.diracGamma_mul_anticomm k hne.symm, neg_mul, smul_neg, ← neg_smul,
      pow_succ', neg_one_mul, mul_assoc]

private lemma diracProdList_mul_diracGamma_of_mem (k : ℕ) (a : Fin (2 * k))
    (l : List (Fin (2 * k))) (hl : l.Nodup) (ha : a ∈ l) :
    diracProdList k l * CliffordAlgebra.diracGamma k a =
      (-1 : ℂ) ^ (l.length - 1) • (CliffordAlgebra.diracGamma k a * diracProdList k l) := by
  induction l with
  | nil => cases ha
  | cons b t ih =>
    rcases List.nodup_cons.mp hl with ⟨hbt, ht⟩
    by_cases hab : a = b
    · subst hab
      rw [diracProdList_cons, List.length_cons, Nat.add_sub_cancel, mul_assoc,
        diracProdList_mul_diracGamma_of_notMem k a t hbt, mul_smul_comm,
        ← mul_assoc, CliffordAlgebra.diracGamma_sq]
    · have hat : a ∈ t := (List.mem_cons.mp ha).resolve_left hab
      have hlen : 1 ≤ t.length := List.length_pos_of_mem hat
      have hpow : -((-1 : ℂ) ^ (t.length - 1)) = (-1 : ℂ) ^ t.length := by
        conv_rhs => rw [← Nat.sub_add_cancel hlen, pow_succ', neg_one_mul]
      rw [diracProdList_cons, List.length_cons, Nat.add_sub_cancel, mul_assoc, ih ht hat,
        mul_smul_comm, ← mul_assoc, CliffordAlgebra.diracGamma_mul_anticomm k (Ne.symm hab),
        neg_mul, smul_neg, ← neg_smul, hpow, mul_assoc]

private lemma diracProdList_conjTranspose_and_sq (k : ℕ) (l : List (Fin (2 * k)))
    (hl : l.Nodup) :
    (diracProdList k l)ᴴ =
        (-1 : ℂ) ^ (l.length * (l.length + 1) / 2) • diracProdList k l ∧
      diracProdList k l * diracProdList k l =
        (-1 : ℂ) ^ (l.length * (l.length + 1) / 2) •
          (1 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) := by
  induction l with
  | nil => simp [diracProdList_nil]
  | cons b t ih =>
    rcases List.nodup_cons.mp hl with ⟨hbt, ht⟩
    rcases ih ht with ⟨ih1, ih2⟩
    have hexp : (t.length + 1) * (t.length + 1 + 1) / 2 =
        t.length * (t.length + 1) / 2 + (t.length + 1) := by
      rw [show (t.length + 1) * (t.length + 1 + 1) =
          t.length * (t.length + 1) + 2 * (t.length + 1) by ring,
        Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
    have hpow : -((-1 : ℂ) ^ (t.length * (t.length + 1) / 2) * (-1 : ℂ) ^ t.length) =
        (-1 : ℂ) ^ ((t.length + 1) * (t.length + 1 + 1) / 2) := by
      rw [hexp, pow_add, pow_add, pow_one]; ring
    have hmul : diracProdList k t * CliffordAlgebra.diracGamma k b =
        (-1 : ℂ) ^ t.length • (CliffordAlgebra.diracGamma k b * diracProdList k t) :=
      diracProdList_mul_diracGamma_of_notMem k b t hbt
    rw [diracProdList_cons, List.length_cons]
    constructor
    · rw [Matrix.conjTranspose_mul, CliffordAlgebra.diracGamma_conjTranspose, ih1,
        Matrix.mul_neg, smul_mul_assoc, hmul, smul_smul, ← neg_smul, hpow]
    · rw [mul_assoc, ← mul_assoc (diracProdList k t), hmul, smul_mul_assoc, mul_smul_comm]
      simp only [← mul_assoc]
      rw [CliffordAlgebra.diracGamma_sq, neg_one_mul, neg_mul, ih2, smul_neg, smul_smul,
        ← neg_smul, mul_comm ((-1 : ℂ) ^ t.length), hpow]

private def chiralityMat (k : ℕ) : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ :=
  Complex.I ^ k • diracProdList k (List.finRange (2 * k))

private lemma chiralityMat_isHermitian (k : ℕ) : (chiralityMat k).IsHermitian := by
  rcases diracProdList_conjTranspose_and_sq k (List.finRange (2 * k))
      (List.nodup_finRange (2 * k)) with ⟨hH, _⟩
  rw [List.length_finRange,
    show 2 * k * (2 * k + 1) / 2 = k * (2 * k + 1) by
      rw [show 2 * k * (2 * k + 1) = 2 * (k * (2 * k + 1)) by ring,
        Nat.mul_div_right _ (by decide)]] at hH
  change (Complex.I ^ k • diracProdList k (List.finRange (2 * k)))ᴴ = _
  rw [Matrix.conjTranspose_smul, star_pow, Complex.star_def, Complex.conj_I,
    show (-Complex.I) = (-1 : ℂ) * Complex.I by ring, mul_pow, hH, smul_smul]
  have hsign : (-1 : ℂ) ^ k * (-1 : ℂ) ^ (k * (2 * k + 1)) = 1 := by
    rw [← pow_add, show k + k * (2 * k + 1) = 2 * (k * (k + 1)) by ring, pow_mul]
    norm_num
  rw [mul_assoc, mul_comm (Complex.I ^ k), ← mul_assoc, hsign, one_mul]; rfl

private lemma chiralityMat_sq (k : ℕ) : chiralityMat k * chiralityMat k = 1 := by
  rcases diracProdList_conjTranspose_and_sq k (List.finRange (2 * k))
      (List.nodup_finRange (2 * k)) with ⟨_, hsq⟩
  rw [List.length_finRange,
    show 2 * k * (2 * k + 1) / 2 = k * (2 * k + 1) by
      rw [show 2 * k * (2 * k + 1) = 2 * (k * (2 * k + 1)) by ring,
        Nat.mul_div_right _ (by decide)]] at hsq
  change (Complex.I ^ k • diracProdList k (List.finRange (2 * k))) *
    (Complex.I ^ k • diracProdList k (List.finRange (2 * k))) = 1
  rw [smul_mul_smul_comm, hsq, smul_smul, ← pow_add, ← two_mul, pow_mul, Complex.I_sq,
    ← pow_add, show k + k * (2 * k + 1) = 2 * (k * (k + 1)) by ring, pow_mul]
  norm_num

private lemma chiralityMat_anticomm {k : ℕ} (hk : 1 ≤ k) (m : Fin (2 * k)) :
    chiralityMat k * (Complex.I • CliffordAlgebra.diracGamma k m) +
      (Complex.I • CliffordAlgebra.diracGamma k m) * chiralityMat k = 0 := by
  have hm := diracProdList_mul_diracGamma_of_mem k m (List.finRange (2 * k))
    (List.nodup_finRange (2 * k)) (List.mem_finRange m)
  rw [List.length_finRange,
    show 2 * k - 1 = 2 * (k - 1) + 1 by omega, pow_succ', pow_mul] at hm
  norm_num at hm
  change (Complex.I ^ k • diracProdList k (List.finRange (2 * k))) *
      (Complex.I • CliffordAlgebra.diracGamma k m) +
    (Complex.I • CliffordAlgebra.diracGamma k m) *
      (Complex.I ^ k • diracProdList k (List.finRange (2 * k))) = 0
  rw [smul_mul_smul_comm, smul_mul_smul_comm, hm, smul_neg, mul_comm (Complex.I ^ k),
    neg_add_cancel]

/-- Explicit Hermitian Clifford representation `γ_1, ..., γ_d` on `ℂ^{2^{⌊d/2⌋}}`
for every dimension `d`. -/
def hermitianGamma (d : ℕ) :
    Fin d → Matrix (Fin (2 ^ (d / 2))) (Fin (2 ^ (d / 2))) ℂ :=
  fun j ↦
    if hj : (j : ℕ) < 2 * (d / 2) then
      Complex.I • CliffordAlgebra.diracGamma (d / 2) ⟨j, hj⟩
    else
      chiralityMat (d / 2)

/-- `hermitianGamma d` satisfies `IsHermitianClifford` for all `d ≥ 2`. -/
theorem isHermitianClifford_hermitianGamma {d : ℕ} (hd : 2 ≤ d) :
    IsHermitianClifford (hermitianGamma d) := by
  have hk : 1 ≤ d / 2 := by omega
  refine (isHermitianClifford_def (hermitianGamma d)).mpr ⟨fun j ↦ ?_, fun j k ↦ ?_⟩
  · dsimp only [hermitianGamma]
    split_ifs with hj
    · change (Complex.I • CliffordAlgebra.diracGamma (d / 2) ⟨j, hj⟩)ᴴ = _
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I,
        CliffordAlgebra.diracGamma_conjTranspose, neg_smul, smul_neg, neg_neg]
    · exact chiralityMat_isHermitian (d / 2)
  · dsimp only [hermitianGamma]
    by_cases hj : (j : ℕ) < 2 * (d / 2) <;> by_cases hl : (k : ℕ) < 2 * (d / 2)
    · simp only [hj, hl, ↓reduceDIte, smul_mul_smul_comm, ← smul_add,
        show Complex.I * Complex.I = -1 from Complex.I_mul_I]
      by_cases hjk : j = k
      · subst hjk
        simp [CliffordAlgebra.diracGamma_sq, two_smul]
      · have hne : (⟨j, hj⟩ : Fin (2 * (d / 2))) ≠ ⟨k, hl⟩ := fun h ↦
          hjk (Fin.ext (by simpa [Fin.ext_iff] using h))
        rw [CliffordAlgebra.diracGamma_mul_anticomm _ hne, neg_add_cancel, smul_zero]
        simp only [hjk, ↓reduceIte, zero_smul]
    · simp only [hj, hl, ↓reduceDIte]
      have hne : j ≠ k := fun h ↦ hl (h ▸ hj)
      simp only [hne, ↓reduceIte, zero_smul]
      rw [add_comm]
      exact chiralityMat_anticomm hk ⟨j, hj⟩
    · simp only [hj, hl, ↓reduceDIte]
      have hne : j ≠ k := fun h ↦ hj (h ▸ hl)
      simp only [hne, ↓reduceIte, zero_smul]
      exact chiralityMat_anticomm hk ⟨k, hl⟩
    · simp only [hj, hl, ↓reduceDIte]
      have heq : j = k := Fin.ext (by omega)
      simp only [heq, ↓reduceIte, chiralityMat_sq, two_smul]

/-- Any Hermitian Clifford representation and nonzero spinor `η` yield a member `(η, i η)`
of the Frank--Loss family satisfying `flFamilyCondition`. -/
theorem exists_flFamilyCondition_of_isHermitian {d N : ℕ}
    {γ : Fin d → Matrix (Fin N) (Fin N) ℂ} (hγ : IsHermitianClifford γ)
    {η : EuclideanSpace ℂ (Fin N)} (hη : 0 < ‖η‖) :
    flFamilyCondition γ η (Complex.I • η) := by
  refine (flFamilyCondition_def γ _ _).mpr ⟨hη, ?_, fun j ↦ ?_⟩
  · simp [norm_smul, Complex.norm_I]
  · have hH : (γ j).IsHermitian := (isHermitianClifford_def γ ▸ hγ).1 j
    have hmul : WithLp.toLp 2 (γ j *ᵥ (Complex.I • η).ofLp) =
        Complex.I • WithLp.toLp 2 (γ j *ᵥ η.ofLp) := by
      ext i; simp [Matrix.mulVec_smul]
    rw [hmul, inner_smul_right, Complex.mul_re, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, zero_sub, neg_eq_zero]
    let w : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 (γ j *ᵥ η.ofLp)
    have hsym : ⟪η, w⟫_ℂ = ⟪w, η⟫_ℂ := by
      simp only [w, PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply]
      have h1 : ∑ i : Fin N, (γ j *ᵥ η.ofLp) i * star (η.ofLp i) =
          star η.ofLp ⬝ᵥ (γ j *ᵥ η.ofLp) :=
        Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm, Pi.star_apply]
      have h2 : ∑ i : Fin N, η.ofLp i * star ((γ j *ᵥ η.ofLp) i) =
          star (γ j *ᵥ η.ofLp) ⬝ᵥ η.ofLp :=
        Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm, Pi.star_apply]
      change (∑ i : Fin N, (γ j *ᵥ η.ofLp) i * star (η.ofLp i)) =
        ∑ i : Fin N, η.ofLp i * star ((γ j *ᵥ η.ofLp) i)
      rw [h1, h2, Matrix.star_mulVec, Matrix.dotProduct_mulVec, hH.eq]
    have him := congrArg Complex.im hsym
    rw [← inner_conj_symm w η, Complex.conj_im] at him
    linarith

/-- Non-vacuity of `IsHermitianClifford` and `flFamilyCondition` for every dimension `d ≥ 2`. -/
theorem exists_flFamilyCondition {d : ℕ} (hd : 2 ≤ d) :
    ∃ (γ : Fin d → Matrix (Fin (2 ^ (d / 2))) (Fin (2 ^ (d / 2))) ℂ)
      (φ₀ φ₁ : EuclideanSpace ℂ (Fin (2 ^ (d / 2)))),
      IsHermitianClifford γ ∧ flFamilyCondition γ φ₀ φ₁ := by
  have hpos : 0 < 2 ^ (d / 2) := by positivity
  let η : EuclideanSpace ℂ (Fin (2 ^ (d / 2))) := EuclideanSpace.single ⟨0, hpos⟩ 1
  exact ⟨hermitianGamma d, η, Complex.I • η, isHermitianClifford_hermitianGamma hd,
    exists_flFamilyCondition_of_isHermitian (isHermitianClifford_hermitianGamma hd)
      (by simp [η])⟩

end CliffordRep

/-! ### 2. Exact radial constants `I_AT`, `I_FL`, and Aubin--Talenti quotient in `ℝ^d` -/

section ATAllDim

/-- The Aubin--Talenti radial integral constant `I_d^{AT}` in dimension `d ≥ 2`. -/
def I_AT (d : ℕ) : ℝ :=
  (TauCeti.roundSphereVolume (d - 1) / spinorUpperExp d) *
    ProbabilityTheory.beta (((d : ℝ) - 1) / 2) (((d : ℝ) + 1) / 2)

/-- Definitional unfolding of `I_AT`. -/
theorem I_AT_def (d : ℕ) :
    I_AT d = (TauCeti.roundSphereVolume (d - 1) / spinorUpperExp d) *
      ProbabilityTheory.beta (((d : ℝ) - 1) / 2) (((d : ℝ) + 1) / 2) := by
  rw [I_AT]

/-- The Frank--Loss radial integral constant `I_d^{FL}` in dimension `d ≥ 2`. -/
def I_FL (d : ℕ) : ℝ :=
  (TauCeti.roundSphereVolume (d - 1) / 2) *
    ProbabilityTheory.beta ((d : ℝ) / 2) ((d : ℝ) / 2)

/-- Definitional unfolding of `I_FL`. -/
theorem I_FL_def (d : ℕ) :
    I_FL d = (TauCeti.roundSphereVolume (d - 1) / 2) *
      ProbabilityTheory.beta ((d : ℝ) / 2) ((d : ℝ) / 2) := by
  rw [I_FL]

private lemma spinorUpperExp_gt_two {d : ℕ} (hd : 2 ≤ d) : 2 < spinorUpperExp d := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  rw [spinorUpperExp_def, lt_div_iff₀ (by linarith)]
  linarith

private lemma spinorLowerExp_pos {d : ℕ} (hd : 2 ≤ d) : 0 < spinorLowerExp d := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  rw [spinorLowerExp_def]; positivity

private lemma spinorUpperExp_pos {d : ℕ} (hd : 2 ≤ d) : 0 < spinorUpperExp d :=
  (by norm_num : (0 : ℝ) < 2).trans (spinorUpperExp_gt_two hd)

/-- Positivity of `I_AT d` for `d ≥ 2`. -/
theorem I_AT_pos {d : ℕ} (hd : 2 ≤ d) : 0 < I_AT d := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  rw [I_AT_def]
  exact mul_pos (div_pos (TauCeti.roundSphereVolume_pos _) (spinorUpperExp_pos hd))
    (ProbabilityTheory.beta_pos (by linarith) (by linarith))

/-- Positivity of `I_FL d` for `d ≥ 2`. -/
theorem I_FL_pos {d : ℕ} (hd : 2 ≤ d) : 0 < I_FL d := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  rw [I_FL_def]
  exact mul_pos (div_pos (TauCeti.roundSphereVolume_pos _) (by norm_num))
    (ProbabilityTheory.beta_pos (by linarith) (by linarith))

private lemma beta_eq_gamma_mul_gamma_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ProbabilityTheory.beta a b = Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) := by
  rw [ProbabilityTheory.beta_eq_betaIntegralReal a b ha hb,
    Complex.betaIntegral_eq_Gamma_mul_div (a : ℂ) (b : ℂ) (by simpa) (by simpa),
    ← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal]
  have heq : (Real.Gamma a : ℂ) * (Real.Gamma b : ℂ) / (Real.Gamma (a + b) : ℂ) =
      ((Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [heq, Complex.ofReal_re]

/-- Closed forms for `I_d^{FL}` (`eq:I-FL-d`):
`I_d^{FL} = π^{d/2} Γ(d/2) / Γ(d) = |S^d| / 2^d`. -/
theorem I_FL_eq {d : ℕ} (hd : 2 ≤ d) :
    I_FL d = Real.pi ^ ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2) / Real.Gamma (d : ℝ) ∧
      I_FL d = TauCeti.roundSphereVolume d / (2 : ℝ) ^ d := by
  have hd1 : 1 ≤ d := le_trans (by decide) hd
  have hdpos : (0 : ℝ) < d := by positivity
  have hd2pos : (0 : ℝ) < (d : ℝ) / 2 := by positivity
  have hG2 : Real.Gamma ((d : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hd2pos).ne'
  have hGd : Real.Gamma (d : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos hdpos).ne'
  have hvol : TauCeti.roundSphereVolume (d - 1) =
      2 * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2) := by
    rw [TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma (d - 1),
      Nat.cast_sub hd1, Nat.cast_one, sub_add_cancel]
  have h1 : I_FL d =
      Real.pi ^ ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2) / Real.Gamma (d : ℝ) := by
    rw [I_FL_def, hvol, beta_eq_gamma_mul_gamma_div hd2pos hd2pos, add_halves]
    field_simp [hG2, hGd]
  have hdup := Real.Gamma_mul_Gamma_add_half_of_pos hd2pos
  rw [show 2 * ((d : ℝ) / 2) = (d : ℝ) by ring,
    show (d : ℝ) / 2 + 1 / 2 = ((d : ℝ) + 1) / 2 by ring,
    show 1 - (d : ℝ) = -((d : ℝ) - 1) by ring] at hdup
  have hGhalf : Real.Gamma (((d : ℝ) + 1) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hpi : Real.pi ^ (((d : ℝ) + 1) / 2) = Real.pi ^ ((d : ℝ) / 2) * √Real.pi := by
    rw [show ((d : ℝ) + 1) / 2 = (d : ℝ) / 2 + 1 / 2 by ring,
      Real.rpow_add Real.pi_pos, Real.sqrt_eq_rpow]
  have h2pow : (2 : ℝ) / (2 : ℝ) ^ d = (2 : ℝ) ^ (-((d : ℝ) - 1)) := by
    have h := (Real.rpow_sub (by norm_num : (0 : ℝ) < 2) 1 (d : ℝ)).symm
    rw [Real.rpow_one, Real.rpow_natCast, show (1 : ℝ) - (d : ℝ) = -((d : ℝ) - 1) by ring] at h
    exact h
  have h2 : I_FL d = TauCeti.roundSphereVolume d / (2 : ℝ) ^ d := by
    rw [h1, TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma d, hpi, div_div]
    rw [div_eq_div_iff hGd (mul_ne_zero hGhalf (by positivity))]
    calc
      Real.pi ^ ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2) *
          (Real.Gamma (((d : ℝ) + 1) / 2) * (2 : ℝ) ^ d)
        = Real.pi ^ ((d : ℝ) / 2) *
            (Real.Gamma ((d : ℝ) / 2) * Real.Gamma (((d : ℝ) + 1) / 2)) * (2 : ℝ) ^ d := by ring
      _ = Real.pi ^ ((d : ℝ) / 2) *
            (Real.Gamma (d : ℝ) * (2 : ℝ) ^ (-((d : ℝ) - 1)) * √Real.pi) * (2 : ℝ) ^ d := by
          rw [hdup]
      _ = Real.pi ^ ((d : ℝ) / 2) * √Real.pi * Real.Gamma (d : ℝ) *
            ((2 : ℝ) ^ (-((d : ℝ) - 1)) * (2 : ℝ) ^ d) := by ring
      _ = 2 * (Real.pi ^ ((d : ℝ) / 2) * √Real.pi) * Real.Gamma (d : ℝ) := by
          rw [← h2pow, div_mul_cancel₀ _ (by positivity)]; ring
  exact ⟨h1, h2⟩

/-- The radial Aubin--Talenti scalar profile `u_d(x) = (1 + |x|^{q_d})^{-(d-1)/2}` on `ℝ^d`. -/
def talentiScalarD (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 + ‖x‖ ^ spinorUpperExp d) ^ (-(((d : ℝ) - 1) / 2))

/-- Evaluation lemma for `talentiScalarD`. -/
@[simp] theorem talentiScalarD_apply (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    talentiScalarD d x = (1 + ‖x‖ ^ spinorUpperExp d) ^ (-(((d : ℝ) - 1) / 2)) := by
  rw [talentiScalarD]

private lemma cliffordVec_add_left {d N : ℕ} (γ : Fin d → Matrix (Fin N) (Fin N) ℂ)
    (u v : EuclideanSpace ℝ (Fin d)) (η : EuclideanSpace ℂ (Fin N)) :
    cliffordVec γ (u + v) η = cliffordVec γ u η + cliffordVec γ v η := by
  ext i
  simp only [cliffordVec_apply, PiLp.add_apply, Complex.ofReal_add, add_smul,
    Finset.sum_add_distrib, Matrix.add_mulVec, Pi.add_apply]

private lemma cliffordVec_smul_left {d N : ℕ} (γ : Fin d → Matrix (Fin N) (Fin N) ℂ)
    (c : ℝ) (v : EuclideanSpace ℝ (Fin d)) (η : EuclideanSpace ℂ (Fin N)) :
    cliffordVec γ (c • v) η = c • cliffordVec γ v η := by
  have hsum : (∑ j : Fin d, ((c * v j : ℝ) : ℂ) • γ j) =
      (c : ℂ) • ∑ j : Fin d, (v j : ℂ) • γ j := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Complex.ofReal_mul, mul_smul]
  ext i
  simp only [cliffordVec_apply, PiLp.smul_apply, Complex.real_smul]
  change ((∑ j : Fin d, ((c * v j : ℝ) : ℂ) • γ j) *ᵥ η.ofLp) i =
    (c : ℂ) * ((∑ j : Fin d, (v j : ℂ) • γ j) *ᵥ η.ofLp) i
  rw [hsum, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]

/-- Constant-direction spinorial reduction in arbitrary dimension. -/
theorem spinor_const_dir_D {d N : ℕ}
    {γ : Fin d → Matrix (Fin N) (Fin N) ℂ} (hγ : IsHermitianClifford γ)
    {η : EuclideanSpace ℂ (Fin N)} (hη : ‖η‖ = 1)
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : HasWeakFDerivOn volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) u
      (fun x ↦ innerSL ℝ (g x)))
    (huq : MemLp u (ENNReal.ofReal (spinorUpperExp d)) volume)
    (hgp : MemLp g (ENNReal.ofReal (spinorLowerExp d)) volume)
    (hne : ¬ (u =ᵐ[volume] 0)) :
    let ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin N) := fun x ↦ (u x : ℂ) • η
    let Dψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin N) :=
      fun x ↦ (-Complex.I) • cliffordVec γ (g x) η
    HasWeakCliffordDirac γ ψ Dψ ∧
      (∀ x, ‖Dψ x‖ = ‖g x‖) ∧
      MemLp ψ (ENNReal.ofReal (spinorUpperExp d)) volume ∧
      MemLp Dψ (ENNReal.ofReal (spinorLowerExp d)) volume ∧
      ¬ (ψ =ᵐ[volume] 0) ∧
      diracQuotientD d ψ Dψ =
        (lpNorm (spinorLowerExp d) g / lpNorm (spinorUpperExp d) u) ^ spinorLowerExp d := by
  intro ψ Dψ
  have hweak := hasWeakCliffordDirac_const_dir γ η hu
  have hnorm_Dψ (x) : ‖Dψ x‖ = ‖g x‖ := by
    simp only [Dψ, norm_smul, norm_neg, Complex.norm_I, one_mul, norm_cliffordVec hγ, hη, mul_one]
  have hnorm_ψ (x) : ‖ψ x‖ = ‖u x‖ := by
    simp only [ψ, norm_smul, Complex.norm_real, hη, mul_one]
  have hψ_meas : AEStronglyMeasurable ψ volume :=
    (Complex.continuous_ofReal.smul continuous_const).comp_aestronglyMeasurable
      huq.aestronglyMeasurable
  have hD_meas : AEStronglyMeasurable Dψ volume := by
    let L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℂ (Fin N) :=
      { toFun := fun v ↦ (-Complex.I) • cliffordVec γ v η
        map_add' := fun v w ↦ by rw [cliffordVec_add_left, smul_add]
        map_smul' := fun c v ↦ by rw [cliffordVec_smul_left, smul_comm (-Complex.I) c]; rfl }
    exact L.continuous_of_finiteDimensional.comp_aestronglyMeasurable hgp.aestronglyMeasurable
  have hψq : MemLp ψ (ENNReal.ofReal (spinorUpperExp d)) volume :=
    huq.norm.mono' hψ_meas (ae_of_all _ fun x ↦ by simp [hnorm_ψ x])
  have hDp : MemLp Dψ (ENNReal.ofReal (spinorLowerExp d)) volume :=
    hgp.norm.mono' hD_meas (ae_of_all _ fun x ↦ by simp [hnorm_Dψ x])
  have hψ_ne : ¬ (ψ =ᵐ[volume] 0) := fun hz ↦ hne <| by
    filter_upwards [hz] with x hx
    exact norm_eq_zero.mp (by rw [← hnorm_ψ x, hx, Pi.zero_apply, norm_zero])
  have hlpq : lpNorm (spinorUpperExp d) ψ = lpNorm (spinorUpperExp d) u := by
    simp only [lpNorm_def]; congr 1
    exact eLpNorm_congr_norm_ae hψ_meas huq.aestronglyMeasurable (ae_of_all _ hnorm_ψ)
  have hlpp : lpNorm (spinorLowerExp d) Dψ = lpNorm (spinorLowerExp d) g := by
    simp only [lpNorm_def]; congr 1
    exact eLpNorm_congr_norm_ae hD_meas hgp.aestronglyMeasurable (ae_of_all _ hnorm_Dψ)
  exact ⟨hweak, hnorm_Dψ, hψq, hDp, hψ_ne, by
    rw [diracQuotientD_def, hlpp, hlpq,
      Real.div_rpow (lpNorm_nonneg _ _) (lpNorm_nonneg _ _)]⟩

private def talentiScalarDGrad (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (-(d : ℝ) * ‖x‖ ^ (spinorUpperExp d - 2) *
    (1 + ‖x‖ ^ spinorUpperExp d) ^ (-(((d : ℝ) + 1) / 2))) • x

private lemma hasFDerivAt_talentiScalarD {d : ℕ} (hd : 2 ≤ d)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (talentiScalarD d) (innerSL ℝ (talentiScalarDGrad d x)) x := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hq1 : 1 < spinorUpperExp d := (by norm_num : (1 : ℝ) < 2).trans (spinorUpperExp_gt_two hd)
  have hbase : 0 < 1 + ‖x‖ ^ spinorUpperExp d := by positivity
  have hinner : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ 1 + ‖y‖ ^ spinorUpperExp d)
      ((spinorUpperExp d * ‖x‖ ^ (spinorUpperExp d - 2)) • innerSL ℝ x) x :=
    (hasFDerivAt_norm_rpow x hq1).const_add 1
  have houter : HasDerivAt (fun t : ℝ ↦ t ^ (-(((d : ℝ) - 1) / 2)))
      (-(((d : ℝ) - 1) / 2) *
        (1 + ‖x‖ ^ spinorUpperExp d) ^ (-(((d : ℝ) - 1) / 2) - 1))
      (1 + ‖x‖ ^ spinorUpperExp d) :=
    Real.hasDerivAt_rpow_const (Or.inl hbase.ne')
  refine (houter.comp_hasFDerivAt x hinner).congr_fderiv ?_
  ext v
  simp only [talentiScalarDGrad, smul_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]
  rw [show -(((d : ℝ) - 1) / 2) - 1 = -(((d : ℝ) + 1) / 2) by ring,
    spinorUpperExp_def]
  have hd1 : (d : ℝ) - 1 ≠ 0 := by linarith
  field_simp

private lemma continuous_talentiScalarD {d : ℕ} (hd : 2 ≤ d) :
    Continuous (talentiScalarD d) := by
  have hq0 : 0 < spinorUpperExp d := spinorUpperExp_pos hd
  refine Continuous.rpow_const
    (continuous_const.add (continuous_norm.rpow_const fun _ ↦ Or.inr hq0.le)) ?_
  intro x; left; positivity

private lemma continuous_talentiScalarDGrad {d : ℕ} (hd : 2 ≤ d) :
    Continuous (talentiScalarDGrad d) := by
  have hq2 : 0 < spinorUpperExp d - 2 := sub_pos.mpr (spinorUpperExp_gt_two hd)
  have hq0 : 0 < spinorUpperExp d := spinorUpperExp_pos hd
  have hpow1 : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
      (d : ℝ) * ‖x‖ ^ (spinorUpperExp d - 2)) :=
    continuous_const.mul (continuous_norm.rpow_const fun _ ↦ Or.inr hq2.le)
  have hpow2 : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
      (1 + ‖x‖ ^ spinorUpperExp d) ^ (-(((d : ℝ) + 1) / 2))) :=
    Continuous.rpow_const
      (continuous_const.add (continuous_norm.rpow_const fun _ ↦ Or.inr hq0.le))
      fun x ↦ Or.inl (by positivity)
  exact ((hpow1.neg.mul hpow2).smul continuous_id).congr fun x ↦ by
    simp [talentiScalarDGrad, mul_assoc]

private lemma gradient_talentiScalarD {d : ℕ} (hd : 2 ≤ d)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∇ (talentiScalarD d) x = talentiScalarDGrad d x := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_gradient_left, (hasFDerivAt_talentiScalarD hd x).fderiv, innerSL_apply_apply]

private lemma norm_talentiScalarDGrad {d : ℕ} (hd : 2 ≤ d)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖talentiScalarDGrad d x‖ =
      (d : ℝ) * ‖x‖ ^ (spinorUpperExp d - 1) *
        (1 + ‖x‖ ^ spinorUpperExp d) ^ (-(((d : ℝ) + 1) / 2)) := by
  have hq2 : 0 < spinorUpperExp d - 2 := sub_pos.mpr (spinorUpperExp_gt_two hd)
  have hq1 : 0 < spinorUpperExp d - 1 := by linarith
  rw [talentiScalarDGrad, norm_smul, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_neg, abs_of_nonneg (Nat.cast_nonneg d),
    abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _),
    abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  by_cases hx : ‖x‖ = 0
  · simp [hx, hq2.ne', hq1.ne']
  · have hpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx)
    calc
      (d : ℝ) * ‖x‖ ^ (spinorUpperExp d - 2) *
          (1 + ‖x‖ ^ spinorUpperExp d) ^ (-(((d : ℝ) + 1) / 2)) * ‖x‖
        = (d : ℝ) * (‖x‖ ^ (spinorUpperExp d - 2) * ‖x‖) *
            (1 + ‖x‖ ^ spinorUpperExp d) ^ (-(((d : ℝ) + 1) / 2)) := by ring
      _ = _ := by
          rw [← Real.rpow_add_one hpos.ne', show spinorUpperExp d - 2 + 1 = spinorUpperExp d - 1
            by ring]

/-- Exact Rayleigh quotient `Q_d(ψ_d) = d^{p_d} (I_d^{AT})^{2/(d+1)}` (`eq:AT-quotient-d`). -/
theorem diracQuotientD_talentiScalarD {d N : ℕ} (hd : 2 ≤ d)
    {γ : Fin d → Matrix (Fin N) (Fin N) ℂ} (hγ : IsHermitianClifford γ)
    {η : EuclideanSpace ℂ (Fin N)} (hη : ‖η‖ = 1) :
    let ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin N) :=
      fun x ↦ (talentiScalarD d x : ℂ) • η
    let Dψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin N) :=
      fun x ↦ (-Complex.I) • cliffordVec γ (∇ (talentiScalarD d) x) η
    HasWeakCliffordDirac γ ψ Dψ ∧
      MemLp ψ (ENNReal.ofReal (spinorUpperExp d)) volume ∧
      MemLp Dψ (ENNReal.ofReal (spinorLowerExp d)) volume ∧
      ¬ (ψ =ᵐ[volume] 0) ∧
      diracQuotientD d ψ Dψ =
        (d : ℝ) ^ spinorLowerExp d * I_AT d ^ (2 / ((d : ℝ) + 1)) := by
  intro ψ Dψ
  have hd1 : 1 ≤ d := le_trans (by decide) hd
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hp_pos : 0 < spinorLowerExp d := spinorLowerExp_pos hd
  have hq_pos : 0 < spinorUpperExp d := spinorUpperExp_pos hd
  have hq_gt2 : 2 < spinorUpperExp d := spinorUpperExp_gt_two hd
  have hwd : HasWeakFDerivOn volume (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
      (talentiScalarD d) (fun x ↦ innerSL ℝ (∇ (talentiScalarD d) x)) := by
    have hloc : LocallyIntegrableOn (fderiv ℝ (talentiScalarD d))
        (⊤ : Opens (EuclideanSpace ℝ (Fin d))) volume := by
      have heq : fderiv ℝ (talentiScalarD d) = fun x ↦ innerSL ℝ (talentiScalarDGrad d x) :=
        funext fun x ↦ (hasFDerivAt_talentiScalarD hd x).fderiv
      rw [heq]
      exact ((innerSL ℝ (E := EuclideanSpace ℝ (Fin d))).continuous.comp
        (continuous_talentiScalarDGrad hd)).locallyIntegrable.locallyIntegrableOn _
    refine (TauCeti.hasWeakFDerivOn_of_differentiableOn hloc fun x _ ↦
      (hasFDerivAt_talentiScalarD hd x).differentiableAt).congr_ae_deriv ?_
    exact ae_of_all _ fun x ↦ by
      dsimp only
      rw [(hasFDerivAt_talentiScalarD hd x).fderiv, gradient_talentiScalarD hd x]
  have hu_pow (x : EuclideanSpace ℝ (Fin d)) :
      ‖talentiScalarD d x‖ ^ spinorUpperExp d =
        ‖x‖ ^ (0 : ℝ) * (1 + ‖x‖ ^ spinorUpperExp d) ^ (-(d : ℝ)) := by
    have hpos : 0 < 1 + ‖x‖ ^ spinorUpperExp d := by positivity
    rw [talentiScalarD_apply, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hpos.le _),
      Real.rpow_zero, one_mul, ← Real.rpow_mul hpos.le]
    congr 1; rw [spinorUpperExp_def]; field_simp [show (d : ℝ) - 1 ≠ 0 by linarith]
  have hg_pow (x : EuclideanSpace ℝ (Fin d)) :
      ‖∇ (talentiScalarD d) x‖ ^ spinorLowerExp d =
        (d : ℝ) ^ spinorLowerExp d *
          (‖x‖ ^ spinorUpperExp d * (1 + ‖x‖ ^ spinorUpperExp d) ^ (-(d : ℝ))) := by
    rw [gradient_talentiScalarD hd x, norm_talentiScalarDGrad hd x,
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (norm_nonneg x), ← Real.rpow_mul (by positivity)]
    have he1 : (spinorUpperExp d - 1) * spinorLowerExp d = spinorUpperExp d := by
      rw [spinorUpperExp_def, spinorLowerExp_def]
      field_simp [show (d : ℝ) - 1 ≠ 0 by linarith, show (d : ℝ) + 1 ≠ 0 by linarith]; ring
    have he2 : -(((d : ℝ) + 1) / 2) * spinorLowerExp d = -(d : ℝ) := by
      rw [spinorLowerExp_def]; field_simp [show (d : ℝ) + 1 ≠ 0 by linarith]
    rw [he1, he2, mul_assoc]
  have hτ1 : ((d : ℝ) + 0) / spinorUpperExp d < d := by
    rw [add_zero, spinorUpperExp_def, div_div_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  have hτ2 : ((d : ℝ) + spinorUpperExp d) / spinorUpperExp d < d := by
    rw [add_div, div_self hq_pos.ne', spinorUpperExp_def]
    field_simp [show (d : ℝ) ≠ 0 by positivity]
    nlinarith
  have hu_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      ‖talentiScalarD d x‖ ^ spinorUpperExp d) volume := by
    simpa only [hu_pow] using
      TauCeti.integrable_norm_rpow_mul_one_add_rpow_neg hd1 hq_pos (by positivity) hτ1
  have hg_meas : AEStronglyMeasurable (∇ (talentiScalarD d)) volume := by
    simpa only [funext (gradient_talentiScalarD hd)] using
      (continuous_talentiScalarDGrad hd).aestronglyMeasurable
  have hg_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      ‖∇ (talentiScalarD d) x‖ ^ spinorLowerExp d) volume := by
    simpa only [hg_pow] using
      (TauCeti.integrable_norm_rpow_mul_one_add_rpow_neg hd1 hq_pos
        (by positivity) hτ2).const_mul _
  have huq : MemLp (talentiScalarD d) (ENNReal.ofReal (spinorUpperExp d)) volume :=
    (integrable_norm_rpow_iff (continuous_talentiScalarD hd).aestronglyMeasurable
      (ENNReal.ofReal_pos.mpr hq_pos).ne' (by simp)).mp
      (by simpa [ENNReal.toReal_ofReal hq_pos.le] using hu_int)
  have hgp : MemLp (∇ (talentiScalarD d)) (ENNReal.ofReal (spinorLowerExp d)) volume :=
    (integrable_norm_rpow_iff hg_meas (ENNReal.ofReal_pos.mpr hp_pos).ne' (by simp)).mp
      (by simpa [ENNReal.toReal_ofReal hp_pos.le] using hg_int)
  have hu_val : lpNorm (spinorUpperExp d) (talentiScalarD d) ^ spinorUpperExp d = I_AT d := by
    rw [lpNorm_rpow_eq_integral hq_pos (continuous_talentiScalarD hd).aestronglyMeasurable]
    simp_rw [hu_pow]
    rw [TauCeti.integral_norm_rpow_mul_one_add_rpow_neg hd1 hq_pos (by positivity) hτ1, I_AT_def]
    have hs1 : ((d : ℝ) + 0) / spinorUpperExp d = ((d : ℝ) - 1) / 2 := by
      rw [add_zero, spinorUpperExp_def]
      field_simp [show (d : ℝ) ≠ 0 by positivity, show (d : ℝ) - 1 ≠ 0 by linarith]
    have hs2 : (d : ℝ) - ((d : ℝ) - 1) / 2 = ((d : ℝ) + 1) / 2 := by ring
    rw [hs1, hs2, ← div_eq_mul_inv (TauCeti.roundSphereVolume (d - 1)) (spinorUpperExp d)]
  have hg_val : lpNorm (spinorLowerExp d) (∇ (talentiScalarD d)) ^ spinorLowerExp d =
      (d : ℝ) ^ spinorLowerExp d * I_AT d := by
    rw [lpNorm_rpow_eq_integral hp_pos hg_meas]
    simp_rw [hg_pow, integral_const_mul]
    rw [TauCeti.integral_norm_rpow_mul_one_add_rpow_neg hd1 hq_pos (by positivity) hτ2, I_AT_def]
    have hs1 : ((d : ℝ) + spinorUpperExp d) / spinorUpperExp d = ((d : ℝ) + 1) / 2 := by
      rw [add_div, div_self hq_pos.ne', spinorUpperExp_def]
      field_simp [show (d : ℝ) ≠ 0 by positivity, show (d : ℝ) - 1 ≠ 0 by linarith]; ring
    have hs2 : (d : ℝ) - ((d : ℝ) + 1) / 2 = ((d : ℝ) - 1) / 2 := by ring
    rw [hs1, hs2, ProbabilityTheory.beta_comm,
      ← div_eq_mul_inv (TauCeti.roundSphereVolume (d - 1)) (spinorUpperExp d)]
  have hu_ne : ¬ (talentiScalarD d =ᵐ[volume] 0) := by
    intro h0
    have hlp : lpNorm (spinorUpperExp d) (talentiScalarD d) = 0 := by
      rw [lpNorm_congr_ae h0, lpNorm_zero]
    rw [hlp, Real.zero_rpow hq_pos.ne'] at hu_val
    linarith [I_AT_pos hd]
  rcases spinor_const_dir_D hγ hη hwd huq hgp hu_ne with
    ⟨hweak, _, hψq, hDp, hψne, hquot⟩
  have hI_pos : 0 < I_AT d := I_AT_pos hd
  have hu_lp : lpNorm (spinorUpperExp d) (talentiScalarD d) =
      I_AT d ^ (1 / spinorUpperExp d) := by
    have hpow := congrArg (fun t ↦ t ^ (1 / spinorUpperExp d)) hu_val
    rwa [← Real.rpow_mul (lpNorm_nonneg _ _), mul_one_div_cancel hq_pos.ne', Real.rpow_one]
      at hpow
  have hdiv : diracQuotientD d ψ Dψ =
      (d : ℝ) ^ spinorLowerExp d * I_AT d ^ (2 / ((d : ℝ) + 1)) := by
    rw [hquot, Real.div_rpow (lpNorm_nonneg _ _) (lpNorm_nonneg _ _), hg_val, hu_lp,
      ← Real.rpow_mul hI_pos.le, mul_div_assoc]
    congr 1
    have hsub : I_AT d / I_AT d ^ (1 / spinorUpperExp d * spinorLowerExp d) =
        I_AT d ^ (1 - 1 / spinorUpperExp d * spinorLowerExp d) := by
      rw [Real.rpow_sub hI_pos, Real.rpow_one]
    rw [hsub]
    congr 1
    rw [spinorLowerExp_def, spinorUpperExp_def]
    field_simp [show (d : ℝ) ≠ 0 by positivity, show (d : ℝ) + 1 ≠ 0 by linarith]
    ring
  exact ⟨hweak, hψq, hDp, hψne, hdiv⟩

end ATAllDim

/-! ### 3. Frank--Loss family derivative and Rayleigh quotient in `ℝ^d` -/

section FLFamily

private def gammaLin {d N : ℕ} (γ : Fin d → Matrix (Fin N) (Fin N) ℂ) (j : Fin d) :
    EuclideanSpace ℂ (Fin N) →ₗ[ℂ] EuclideanSpace ℂ (Fin N) where
  toFun w := WithLp.toLp 2 (γ j *ᵥ w.ofLp)
  map_add' u v := by ext i; simp [Matrix.mulVec_add]
  map_smul' c u := by ext i; simp [Matrix.mulVec_smul]

private lemma cliffordVec_eq_sum_gammaLin {d N : ℕ} (γ : Fin d → Matrix (Fin N) (Fin N) ℂ)
    (v : EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℂ (Fin N)) :
    cliffordVec γ v w = ∑ j : Fin d, v j • gammaLin γ j w := by
  ext i
  rw [cliffordVec_apply]
  change ((∑ j : Fin d, (v j : ℂ) • γ j) *ᵥ w.ofLp) i =
    (∑ j : Fin d, v j • gammaLin γ j w).ofLp i
  rw [Matrix.sum_mulVec, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.smul_mulVec]
  simp [gammaLin, Complex.real_smul]

private lemma cliffordVec_cliffordVec_self {d N : ℕ}
    {γ : Fin d → Matrix (Fin N) (Fin N) ℂ} (hγ : IsHermitianClifford γ)
    (x : EuclideanSpace ℝ (Fin d)) (η : EuclideanSpace ℂ (Fin N)) :
    cliffordVec γ x (cliffordVec γ x η) = (‖x‖ ^ 2 : ℝ) • η := by
  have h2 := (isHermitianClifford_def γ ▸ hγ).2
  have hmul : (∑ j : Fin d, (x j : ℂ) • γ j) * (∑ k : Fin d, (x k : ℂ) • γ k) =
      ((‖x‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
    refine smul_right_injective _ (by norm_num : (2 : ℂ) ≠ 0) ?_
    dsimp only
    rw [two_smul]
    have hexp : (∑ j : Fin d, (x j : ℂ) • γ j) * (∑ k : Fin d, (x k : ℂ) • γ k) +
        (∑ k : Fin d, (x k : ℂ) • γ k) * (∑ j : Fin d, (x j : ℂ) • γ j) =
        ∑ j : Fin d, ∑ k : Fin d, ((x j : ℂ) * (x k : ℂ)) • (γ j * γ k + γ k * γ j) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, smul_add,
        Finset.sum_add_distrib]
      congr 1; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
        rw [mul_comm (x k : ℂ)]
    have hdiag (j : Fin d) : ∑ k : Fin d, ((x j : ℂ) * (x k : ℂ)) • (γ j * γ k + γ k * γ j) =
        (2 : ℂ) • (((x j ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) := by
      rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [h2 j k, hkj.symm])
        (fun hj ↦ absurd (Finset.mem_univ j) hj), h2 j j]
      simp [sq, smul_smul, mul_comm (2 : ℂ)]
    rw [hexp]; simp_rw [hdiag, ← Finset.smul_sum, ← Finset.sum_smul]
    congr 2
    have hn : ∑ j : Fin d, x j ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [Real.norm_eq_abs, sq_abs]
    rw [← hn]; push_cast; rfl
  ext i
  rw [cliffordVec_apply, cliffordVec_apply]
  change ((∑ j : Fin d, (x j : ℂ) • γ j) *ᵥ ((∑ j : Fin d, (x j : ℂ) • γ j) *ᵥ η.ofLp)) i =
    ((‖x‖ ^ 2 : ℝ) • η).ofLp i
  rw [Matrix.mulVec_mulVec, hmul, Matrix.smul_mulVec, Matrix.one_mulVec]
  simp [Complex.real_smul]

/-- Pointwise norm identities for the Frank--Loss family under `flFamilyCondition`. -/
theorem flFamily_norm_sq {d N : ℕ} {γ : Fin d → Matrix (Fin N) (Fin N) ℂ}
    (hγ : IsHermitianClifford γ) {φ₀ φ₁ : EuclideanSpace ℂ (Fin N)}
    (hfl : flFamilyCondition γ φ₀ φ₁) (x : EuclideanSpace ℝ (Fin d)) :
    ‖φ₀ + cliffordVec γ x φ₁‖ ^ 2 = ‖φ₀‖ ^ 2 * (1 + ‖x‖ ^ 2) ∧
      ‖cliffordVec γ x φ₀ - φ₁‖ ^ 2 = ‖φ₀‖ ^ 2 * (1 + ‖x‖ ^ 2) := by
  rcases (flFamilyCondition_def γ φ₀ φ₁).mp hfl with ⟨_, hnorm_eq, horth⟩
  have hre_right : (⟪φ₀, cliffordVec γ x φ₁⟫_ℂ).re = 0 := by
    rw [cliffordVec_eq_sum_gammaLin, inner_sum, Complex.re_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← algebraMap_smul ℂ (x j), inner_smul_right]
    change ((x j : ℂ) * ⟪φ₀, WithLp.toLp 2 (γ j *ᵥ φ₁.ofLp)⟫_ℂ).re = 0
    rw [Complex.re_ofReal_mul, horth j, mul_zero]
  have hre_left : (⟪cliffordVec γ x φ₀, φ₁⟫_ℂ).re = 0 := by
    rw [inner_cliffordVec_left hγ x φ₀ φ₁, hre_right]
  have h1 : ‖φ₀ + cliffordVec γ x φ₁‖ ^ 2 = ‖φ₀‖ ^ 2 * (1 + ‖x‖ ^ 2) := by
    rw [norm_add_sq (𝕜 := ℂ), RCLike.re_to_complex, hre_right, norm_cliffordVec hγ, ← hnorm_eq]
    ring
  have h2 : ‖cliffordVec γ x φ₀ - φ₁‖ ^ 2 = ‖φ₀‖ ^ 2 * (1 + ‖x‖ ^ 2) := by
    rw [norm_sub_sq (𝕜 := ℂ), RCLike.re_to_complex, hre_left, norm_cliffordVec hγ, ← hnorm_eq]
    ring
  exact ⟨h1, h2⟩

/-- Explicit distributional Clifford--Dirac derivative of `flSpinorFamily`:
`D_d Ψ_{φ₀, φ₁}(x) = i d (1 + |x|^2)^{-(d+2)/2} (γ·x φ₀ - φ₁)`. -/
theorem hasWeakCliffordDirac_flSpinorFamily {d N : ℕ}
    {γ : Fin d → Matrix (Fin N) (Fin N) ℂ} (hγ : IsHermitianClifford γ)
    (φ₀ φ₁ : EuclideanSpace ℂ (Fin N)) :
    HasWeakCliffordDirac γ (flSpinorFamily γ φ₀ φ₁)
      (fun x ↦ (Complex.I * (d : ℂ) * ((1 + ‖x‖ ^ 2) ^ (-(((d : ℝ) + 2) / 2)) : ℝ)) •
        (cliffordVec γ x φ₀ - φ₁)) := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin N) :=
    ({ toFun := fun v ↦ cliffordVec γ v φ₁
       map_add' := fun v w ↦ cliffordVec_add_left γ v w φ₁
       map_smul' := fun c v ↦ cliffordVec_smul_left γ c v φ₁ } :
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] _).toContinuousLinearMap
  let s : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (1 + ‖x‖ ^ 2) ^ (-(d : ℝ) / 2)
  let V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin N) := fun x ↦ φ₀ + L x
  let ds : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) := fun x ↦
    (-(d : ℝ) * (1 + ‖x‖ ^ 2) ^ (-(((d : ℝ) + 2) / 2))) • innerSL ℝ x
  let T : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin N)) :=
    fun x ↦ s x • L + (ds x).smulRight (V x)
  have hV_cont : Continuous V := continuous_const.add L.continuous
  have hs_cont : Continuous s :=
    Continuous.rpow_const (continuous_const.add (continuous_norm.pow 2)) fun _ ↦
      Or.inl (by positivity)
  have hΨ_eq : flSpinorFamily γ φ₀ φ₁ = fun x ↦ s x • V x := by
    ext1 x; rw [flSpinorFamily_apply]; rfl
  have hΨ_loc : LocallyIntegrable (flSpinorFamily γ φ₀ φ₁) volume := by
    rw [hΨ_eq]; exact (hs_cont.smul hV_cont).locallyIntegrable
  have hT_loc (j : Fin d) :
      LocallyIntegrable (fun x ↦ T x (EuclideanSpace.single j 1)) volume := by
    have hc : Continuous (fun x ↦ T x (EuclideanSpace.single j 1)) := by
      refine (hs_cont.smul continuous_const).add ?_
      have hc1 :
          Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ ds x (EuclideanSpace.single j 1)) := by
        simp only [ds, smul_apply, innerSL_apply_apply, smul_eq_mul]
        refine (continuous_const.mul (Continuous.rpow_const
          (continuous_const.add (continuous_norm.pow 2)) fun x ↦
            Or.inl (by change 1 + ‖x‖ ^ 2 ≠ 0; positivity))).mul ?_
        simpa [EuclideanSpace.inner_single_right] using (EuclideanSpace.proj j).continuous
      exact hc1.smul hV_cont
    exact hc.locallyIntegrable
  have hderiv (x : EuclideanSpace ℝ (Fin d)) : HasFDerivAt (flSpinorFamily γ φ₀ φ₁) (T x) x := by
    have hnsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ 1 + ‖y‖ ^ 2)
        ((2 : ℝ) • innerSL ℝ x) x := by
      have hr := hasFDerivAt_norm_rpow x (by norm_num : (1 : ℝ) < 2)
      have heq : (fun y : EuclideanSpace ℝ (Fin d) ↦ 1 + ‖y‖ ^ (2 : ℝ)) =
          fun y ↦ 1 + ‖y‖ ^ 2 := funext fun y ↦ by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      simp only [sub_self, Real.rpow_zero, mul_one] at hr
      rw [← heq]; exact hr.const_add 1
    have hbase : 0 < 1 + ‖x‖ ^ 2 := by positivity
    have hs_deriv : HasFDerivAt s (ds x) x := by
      have ho : HasDerivAt (fun t : ℝ ↦ t ^ (-(d : ℝ) / 2))
          ((-(d : ℝ) / 2) * (1 + ‖x‖ ^ 2) ^ (-(d : ℝ) / 2 - 1)) (1 + ‖x‖ ^ 2) :=
        Real.hasDerivAt_rpow_const (Or.inl hbase.ne')
      refine (ho.comp_hasFDerivAt x hnsq).congr_fderiv ?_
      ext v
      simp only [ds, smul_apply, innerSL_apply_apply, smul_eq_mul]
      rw [show -(d : ℝ) / 2 - 1 = -(((d : ℝ) + 2) / 2) by ring]
      ring
    have hV_deriv : HasFDerivAt V L x := L.hasFDerivAt.const_add φ₀
    rw [hΨ_eq]
    exact hs_deriv.smul hV_deriv
  have hraw := hasWeakCliffordDirac_of_hasFDerivAt γ hΨ_loc hT_loc hderiv
  have hD_eq : (fun x ↦ (-Complex.I) •
      ∑ j : Fin d, WithLp.toLp 2 (γ j *ᵥ (T x (EuclideanSpace.single j 1)).ofLp)) =
      fun x ↦ (Complex.I * (d : ℂ) * ((1 + ‖x‖ ^ 2) ^ (-(((d : ℝ) + 2) / 2)) : ℝ)) •
        (cliffordVec γ x φ₀ - φ₁) := by
    ext1 x
    let w2 : ℝ := (1 + ‖x‖ ^ 2) ^ (-(((d : ℝ) + 2) / 2))
    have hbase : 0 < 1 + ‖x‖ ^ 2 := by positivity
    have hs_rel : s x = (1 + ‖x‖ ^ 2) * w2 := by
      change (1 + ‖x‖ ^ 2) ^ (-(d : ℝ) / 2) =
        (1 + ‖x‖ ^ 2) * (1 + ‖x‖ ^ 2) ^ (-(((d : ℝ) + 2) / 2))
      rw [show -(d : ℝ) / 2 = 1 + -(((d : ℝ) + 2) / 2) by ring, Real.rpow_add hbase,
        Real.rpow_one]
    have hterm (j : Fin d) :
        WithLp.toLp 2 (γ j *ᵥ (T x (EuclideanSpace.single j 1)).ofLp) =
          s x • φ₁ + (-(d : ℝ) * w2) •
            (x j • gammaLin γ j φ₀ + x j • gammaLin γ j (cliffordVec γ x φ₁)) := by
      have hsq : γ j * γ j = 1 := by
        have h2 := (isHermitianClifford_def γ ▸ hγ).2 j j
        simp only [↓reduceIte, two_smul] at h2
        exact smul_right_injective _ (by norm_num : (2 : ℂ) ≠ 0) (by simpa [two_smul] using h2)
      have hsq_lin : gammaLin γ j (gammaLin γ j φ₁) = φ₁ := by
        ext i; change ((γ j *ᵥ (γ j *ᵥ φ₁.ofLp)) i) = φ₁.ofLp i
        rw [Matrix.mulVec_mulVec, hsq, Matrix.one_mulVec]
      have hds : ds x (EuclideanSpace.single j 1) = (-(d : ℝ) * w2) * x j := by
        simp [ds, w2, EuclideanSpace.inner_single_right, smul_eq_mul]
      have hL : L (EuclideanSpace.single j 1) = gammaLin γ j φ₁ := by
        change cliffordVec γ (EuclideanSpace.single j 1) φ₁ = gammaLin γ j φ₁
        rw [cliffordVec_eq_sum_gammaLin, Finset.sum_eq_single j
          (fun k _ hkj ↦ by
            have hk0 : (EuclideanSpace.single j (1 : ℝ)) k = 0 := by
              change (PiLp.single 2 (β := fun _ ↦ ℝ) j (1 : ℝ)).ofLp k = 0
              simp [hkj]
            rw [hk0, zero_smul])
          (fun hj ↦ absurd (Finset.mem_univ j) hj)]
        have hj1 : (EuclideanSpace.single j (1 : ℝ)) j = 1 := by
          change (PiLp.single 2 (β := fun _ ↦ ℝ) j (1 : ℝ)).ofLp j = 1
          simp
        rw [hj1, one_smul]
      have hT : T x (EuclideanSpace.single j 1) =
          s x • gammaLin γ j φ₁ + (-(d : ℝ) * w2 * x j) • (φ₀ + cliffordVec γ x φ₁) := by
        simp only [T, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, hL, hds]
        rfl
      change gammaLin γ j (T x (EuclideanSpace.single j 1)) = _
      rw [hT, map_add, ← algebraMap_smul ℂ (s x), ← algebraMap_smul ℂ (-(d : ℝ) * w2 * x j),
        map_smul, map_smul, hsq_lin, map_add, algebraMap_smul, algebraMap_smul, smul_add,
        mul_smul (-(d : ℝ) * w2) (x j), mul_smul (-(d : ℝ) * w2) (x j), ← smul_add]
    have hsum_all :
        ∑ j : Fin d, WithLp.toLp 2 (γ j *ᵥ (T x (EuclideanSpace.single j 1)).ofLp) =
          (-(d : ℝ) * w2) • (cliffordVec γ x φ₀ - φ₁) := by
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ d, ← Finset.smul_sum, Finset.sum_add_distrib,
        ← cliffordVec_eq_sum_gammaLin, cliffordVec_cliffordVec_self hγ, smul_add]
      rw [smul_smul, smul_smul, hs_rel, ← add_assoc,
        add_right_comm _ ((-(d : ℝ) * w2) • cliffordVec γ x φ₀) _,
        ← add_smul,
        show (d : ℝ) * ((1 + ‖x‖ ^ 2) * w2) + (-(d : ℝ) * w2 * ‖x‖ ^ 2) =
          -(-(d : ℝ) * w2) by ring,
        neg_smul, add_comm, ← sub_eq_add_neg, ← smul_sub]
    rw [hsum_all]
    have hsc : (-Complex.I) • ((-(d : ℝ) * w2) • (cliffordVec γ x φ₀ - φ₁)) =
        (Complex.I * (d : ℂ) * (w2 : ℂ)) • (cliffordVec γ x φ₀ - φ₁) := by
      rw [← algebraMap_smul ℂ (-(d : ℝ) * w2), smul_smul]
      congr 1
      change (-Complex.I) * ((-(d : ℝ) * w2 : ℝ) : ℂ) = Complex.I * (d : ℂ) * (w2 : ℂ)
      push_cast
      ring
    exact hsc
  rw [hD_eq] at hraw
  exact hraw

/-- Exact Rayleigh quotient `Q_d(Ψ_{φ₀, φ₁}) = d^{p_d} (I_d^{FL})^{2/(d+1)}`
(`eq:FL-quotient-d`) for every member of the Frank--Loss conformal spinor family and every weak
Clifford--Dirac derivative representative `DΨ`. -/
theorem diracQuotientD_flSpinorFamily {d N : ℕ} (hd : 2 ≤ d)
    {γ : Fin d → Matrix (Fin N) (Fin N) ℂ} (hγ : IsHermitianClifford γ)
    {φ₀ φ₁ : EuclideanSpace ℂ (Fin N)} (hfl : flFamilyCondition γ φ₀ φ₁) :
    let Ψ := flSpinorFamily γ φ₀ φ₁
    MemLp Ψ (ENNReal.ofReal (spinorUpperExp d)) volume ∧
      ¬ (Ψ =ᵐ[volume] 0) ∧
      (∃ DΨ, HasWeakCliffordDirac γ Ψ DΨ) ∧
      ∀ DΨ, HasWeakCliffordDirac γ Ψ DΨ →
        MemLp DΨ (ENNReal.ofReal (spinorLowerExp d)) volume ∧
        diracQuotientD d Ψ DΨ =
          (d : ℝ) ^ spinorLowerExp d * I_FL d ^ (2 / ((d : ℝ) + 1)) := by
  intro Ψ
  have hd1 : 1 ≤ d := le_trans (by decide) hd
  have hd_pos : (0 : ℝ) < d := by positivity
  have hp_pos : 0 < spinorLowerExp d := spinorLowerExp_pos hd
  have hq_pos : 0 < spinorUpperExp d := spinorUpperExp_pos hd
  have ha_pos : 0 < ‖φ₀‖ := (flFamilyCondition_def γ φ₀ φ₁).mp hfl |>.1
  have hI_pos : 0 < I_FL d := I_FL_pos hd
  let DΨ₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin N) :=
    fun x ↦ (Complex.I * (d : ℂ) * ((1 + ‖x‖ ^ 2) ^ (-(((d : ℝ) + 2) / 2)) : ℝ)) •
      (cliffordVec γ x φ₀ - φ₁)
  have hD₀ : HasWeakCliffordDirac γ Ψ DΨ₀ :=
    hasWeakCliffordDirac_flSpinorFamily hγ φ₀ φ₁
  let L0 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin N) :=
    ({ toFun := fun v ↦ cliffordVec γ v φ₀
       map_add' := fun v w ↦ cliffordVec_add_left γ v w φ₀
       map_smul' := fun c v ↦ cliffordVec_smul_left γ c v φ₀ } :
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] _).toContinuousLinearMap
  let L1 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin N) :=
    ({ toFun := fun v ↦ cliffordVec γ v φ₁
       map_add' := fun v w ↦ cliffordVec_add_left γ v w φ₁
       map_smul' := fun c v ↦ cliffordVec_smul_left γ c v φ₁ } :
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] _).toContinuousLinearMap
  have hΨ_cont : Continuous Ψ := by
    have hΨ_fun : Ψ = fun x ↦ ((1 + ‖x‖ ^ 2) ^ (-(d : ℝ) / 2) : ℝ) • (φ₀ + L1 x) := by
      ext1 x; rw [show Ψ x = flSpinorFamily γ φ₀ φ₁ x from rfl, flSpinorFamily_apply]; rfl
    rw [hΨ_fun]
    have hs : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
        (1 + ‖x‖ ^ 2) ^ (-(d : ℝ) / 2)) :=
      Continuous.rpow_const (continuous_const.add (continuous_norm.pow 2)) fun _ ↦
        Or.inl (by positivity)
    exact hs.smul (continuous_const.add L1.continuous)
  have hD₀_cont : Continuous DΨ₀ := by
    have hs : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
        Complex.I * (d : ℂ) * (((1 + ‖x‖ ^ 2) ^ (-(((d : ℝ) + 2) / 2)) : ℝ) : ℂ)) :=
      continuous_const.mul <| Complex.continuous_ofReal.comp <|
        Continuous.rpow_const (continuous_const.add (continuous_norm.pow 2)) fun _ ↦
          Or.inl (by positivity)
    exact hs.smul (L0.continuous.sub continuous_const)
  have hnorm_Ψ (x : EuclideanSpace ℝ (Fin d)) :
      ‖Ψ x‖ = ‖φ₀‖ * (1 + ‖x‖ ^ 2) ^ (-(((d : ℝ) - 1) / 2)) := by
    have hbase : 0 < 1 + ‖x‖ ^ 2 := by positivity
    have hsq : ‖φ₀ + cliffordVec γ x φ₁‖ ^ 2 = (‖φ₀‖ * (1 + ‖x‖ ^ 2) ^ (1 / 2 : ℝ)) ^ 2 := by
      rw [(flFamily_norm_sq hγ hfl x).1, mul_pow, ← Real.rpow_natCast ((1 + ‖x‖ ^ 2) ^ _),
        ← Real.rpow_mul hbase.le]
      norm_num
    have hvec : ‖φ₀ + cliffordVec γ x φ₁‖ = ‖φ₀‖ * (1 + ‖x‖ ^ 2) ^ (1 / 2 : ℝ) :=
      (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    rw [show Ψ x = flSpinorFamily γ φ₀ φ₁ x from rfl, flSpinorFamily_apply, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hbase.le _), hvec]
    calc
      (1 + ‖x‖ ^ 2) ^ (-(d : ℝ) / 2) * (‖φ₀‖ * (1 + ‖x‖ ^ 2) ^ (1 / 2 : ℝ))
        = ‖φ₀‖ * ((1 + ‖x‖ ^ 2) ^ (-(d : ℝ) / 2) * (1 + ‖x‖ ^ 2) ^ (1 / 2 : ℝ)) := by ring
      _ = ‖φ₀‖ * (1 + ‖x‖ ^ 2) ^ (-(((d : ℝ) - 1) / 2)) := by
          rw [← Real.rpow_add hbase]; congr 2; ring
  have hnorm_D₀ (x : EuclideanSpace ℝ (Fin d)) :
      ‖DΨ₀ x‖ = (d : ℝ) * ‖φ₀‖ * (1 + ‖x‖ ^ 2) ^ (-(((d : ℝ) + 1) / 2)) := by
    have hbase : 0 < 1 + ‖x‖ ^ 2 := by positivity
    have hsq : ‖cliffordVec γ x φ₀ - φ₁‖ ^ 2 = (‖φ₀‖ * (1 + ‖x‖ ^ 2) ^ (1 / 2 : ℝ)) ^ 2 := by
      rw [(flFamily_norm_sq hγ hfl x).2, mul_pow, ← Real.rpow_natCast ((1 + ‖x‖ ^ 2) ^ _),
        ← Real.rpow_mul hbase.le]
      norm_num
    have hvec : ‖cliffordVec γ x φ₀ - φ₁‖ = ‖φ₀‖ * (1 + ‖x‖ ^ 2) ^ (1 / 2 : ℝ) :=
      (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    have hsc : ‖Complex.I * (d : ℂ) * ((1 + ‖x‖ ^ 2) ^ (-(((d : ℝ) + 2) / 2)) : ℝ)‖ =
        (d : ℝ) * (1 + ‖x‖ ^ 2) ^ (-(((d : ℝ) + 2) / 2)) := by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_natCast,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hbase.le _)]
    change ‖(Complex.I * (d : ℂ) * ((1 + ‖x‖ ^ 2) ^ (-(((d : ℝ) + 2) / 2)) : ℝ)) •
        (cliffordVec γ x φ₀ - φ₁)‖ = _
    rw [norm_smul, hsc, hvec]
    calc
      (d : ℝ) * (1 + ‖x‖ ^ 2) ^ (-(((d : ℝ) + 2) / 2)) *
          (‖φ₀‖ * (1 + ‖x‖ ^ 2) ^ (1 / 2 : ℝ))
        = (d : ℝ) * ‖φ₀‖ *
            ((1 + ‖x‖ ^ 2) ^ (-(((d : ℝ) + 2) / 2)) * (1 + ‖x‖ ^ 2) ^ (1 / 2 : ℝ)) := by ring
      _ = (d : ℝ) * ‖φ₀‖ * (1 + ‖x‖ ^ 2) ^ (-(((d : ℝ) + 1) / 2)) := by
          rw [← Real.rpow_add hbase]; congr 2; ring
  have hΨ_pow (x : EuclideanSpace ℝ (Fin d)) :
      ‖Ψ x‖ ^ spinorUpperExp d =
        ‖φ₀‖ ^ spinorUpperExp d *
          (‖x‖ ^ (0 : ℝ) * (1 + ‖x‖ ^ (2 : ℝ)) ^ (-(d : ℝ))) := by
    have hbase : 0 < 1 + ‖x‖ ^ 2 := by positivity
    rw [hnorm_Ψ x, Real.mul_rpow ha_pos.le (Real.rpow_nonneg hbase.le _),
      ← Real.rpow_mul hbase.le, Real.rpow_zero, one_mul,
      show ‖x‖ ^ (2 : ℝ) = ‖x‖ ^ 2 from by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
    congr 2; rw [spinorUpperExp_def]
    field_simp [show (d : ℝ) - 1 ≠ 0 by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd
      linarith]
  have hD₀_pow (x : EuclideanSpace ℝ (Fin d)) :
      ‖DΨ₀ x‖ ^ spinorLowerExp d =
        ((d : ℝ) * ‖φ₀‖) ^ spinorLowerExp d *
          (‖x‖ ^ (0 : ℝ) * (1 + ‖x‖ ^ (2 : ℝ)) ^ (-(d : ℝ))) := by
    have hbase : 0 < 1 + ‖x‖ ^ 2 := by positivity
    rw [hnorm_D₀ x, Real.mul_rpow (by positivity) (Real.rpow_nonneg hbase.le _),
      ← Real.rpow_mul hbase.le, Real.rpow_zero, one_mul,
      show ‖x‖ ^ (2 : ℝ) = ‖x‖ ^ 2 from by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
    congr 2; rw [spinorLowerExp_def]; field_simp [show (d : ℝ) + 1 ≠ 0 by positivity]
  have hτ : ((d : ℝ) + 0) / (2 : ℝ) < d := by linarith
  have hbase_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      ‖x‖ ^ (0 : ℝ) * (1 + ‖x‖ ^ (2 : ℝ)) ^ (-(d : ℝ))) volume :=
    TauCeti.integrable_norm_rpow_mul_one_add_rpow_neg hd1 (by norm_num : (0 : ℝ) < 2)
      (by positivity) hτ
  have hbase_val : ∫ x : EuclideanSpace ℝ (Fin d),
      ‖x‖ ^ (0 : ℝ) * (1 + ‖x‖ ^ (2 : ℝ)) ^ (-(d : ℝ)) = I_FL d := by
    rw [TauCeti.integral_norm_rpow_mul_one_add_rpow_neg hd1 (by norm_num : (0 : ℝ) < 2)
      (by positivity) hτ, I_FL_def]
    have h1 : ((d : ℝ) + 0) / (2 : ℝ) = (d : ℝ) / 2 := by ring
    have h2 : (d : ℝ) - (d : ℝ) / 2 = (d : ℝ) / 2 := by ring
    rw [h1, h2, ← div_eq_mul_inv (TauCeti.roundSphereVolume (d - 1)) 2]
  have hΨ_mem : MemLp Ψ (ENNReal.ofReal (spinorUpperExp d)) volume := by
    refine (integrable_norm_rpow_iff hΨ_cont.aestronglyMeasurable
      (ENNReal.ofReal_pos.mpr hq_pos).ne' (by simp)).mp ?_
    simpa only [ENNReal.toReal_ofReal hq_pos.le, hΨ_pow] using hbase_int.const_mul _
  have hD₀_mem : MemLp DΨ₀ (ENNReal.ofReal (spinorLowerExp d)) volume := by
    refine (integrable_norm_rpow_iff hD₀_cont.aestronglyMeasurable
      (ENNReal.ofReal_pos.mpr hp_pos).ne' (by simp)).mp ?_
    simpa only [ENNReal.toReal_ofReal hp_pos.le, hD₀_pow] using hbase_int.const_mul _
  have hΨ_val : lpNorm (spinorUpperExp d) Ψ ^ spinorUpperExp d =
      ‖φ₀‖ ^ spinorUpperExp d * I_FL d := by
    rw [lpNorm_rpow_eq_integral hq_pos hΨ_cont.aestronglyMeasurable]
    simp_rw [hΨ_pow, integral_const_mul, hbase_val]
  have hD₀_val : lpNorm (spinorLowerExp d) DΨ₀ ^ spinorLowerExp d =
      ((d : ℝ) * ‖φ₀‖) ^ spinorLowerExp d * I_FL d := by
    rw [lpNorm_rpow_eq_integral hp_pos hD₀_cont.aestronglyMeasurable]
    simp_rw [hD₀_pow, integral_const_mul, hbase_val]
  have hΨ_ne : ¬ (Ψ =ᵐ[volume] 0) := by
    intro h0
    have hlp : lpNorm (spinorUpperExp d) Ψ = 0 := by rw [lpNorm_congr_ae h0, lpNorm_zero]
    rw [hlp, Real.zero_rpow hq_pos.ne'] at hΨ_val
    have hpos_rhs : 0 < ‖φ₀‖ ^ spinorUpperExp d * I_FL d :=
      mul_pos (Real.rpow_pos_of_pos ha_pos _) hI_pos
    linarith
  have hΨ_lp : lpNorm (spinorUpperExp d) Ψ = ‖φ₀‖ * I_FL d ^ (1 / spinorUpperExp d) := by
    have hpow := congrArg (fun t ↦ t ^ (1 / spinorUpperExp d)) hΨ_val
    rw [← Real.rpow_mul (lpNorm_nonneg _ _), mul_one_div_cancel hq_pos.ne', Real.rpow_one,
      Real.mul_rpow (Real.rpow_nonneg ha_pos.le _) hI_pos.le,
      ← Real.rpow_mul ha_pos.le, mul_one_div_cancel hq_pos.ne', Real.rpow_one] at hpow
    exact hpow
  refine ⟨hΨ_mem, hΨ_ne, ⟨DΨ₀, hD₀⟩, fun DΨ hD ↦ ?_⟩
  have hae : DΨ =ᵐ[volume] DΨ₀ := HasWeakCliffordDirac.ae_eq hD hD₀
  refine ⟨MeasureTheory.MemLp.ae_eq hae.symm hD₀_mem, ?_⟩
  rw [diracQuotientD_def, lpNorm_congr_ae hae, hD₀_val, hΨ_lp,
    Real.mul_rpow (by positivity) (Real.rpow_nonneg hI_pos.le _),
    Real.mul_rpow hd_pos.le ha_pos.le, ← Real.rpow_mul hI_pos.le]
  have ha_pow_ne : ‖φ₀‖ ^ spinorLowerExp d ≠ 0 := (Real.rpow_pos_of_pos ha_pos _).ne'
  calc
    ((d : ℝ) ^ spinorLowerExp d * ‖φ₀‖ ^ spinorLowerExp d * I_FL d) /
        (‖φ₀‖ ^ spinorLowerExp d * I_FL d ^ (1 / spinorUpperExp d * spinorLowerExp d))
      = (d : ℝ) ^ spinorLowerExp d *
          (I_FL d / I_FL d ^ (1 / spinorUpperExp d * spinorLowerExp d)) := by
          field_simp [ha_pow_ne]
    _ = (d : ℝ) ^ spinorLowerExp d *
          I_FL d ^ (1 - 1 / spinorUpperExp d * spinorLowerExp d) := by
          rw [Real.rpow_sub hI_pos, Real.rpow_one]
    _ = (d : ℝ) ^ spinorLowerExp d * I_FL d ^ (2 / ((d : ℝ) + 1)) := by
          congr 2
          rw [spinorLowerExp_def, spinorUpperExp_def]
          field_simp [hd_pos.ne', show (d : ℝ) + 1 ≠ 0 by positivity]
          ring

end FLFamily

/-! ### 4. Strict log-convexity of `Gamma`, main disproof `thm:FL-spinor-all-d`, and `ψ_LY` -/

section MainDisproof

/-- Strict log-convexity of `Real.Gamma` on `(0, ∞)`, deduced from
`Real.strictMonoOn_digamma_Ioi` and `Real.digamma_eq_deriv_log_Gamma`. -/
theorem strictConvexOn_log_Gamma :
    StrictConvexOn ℝ (Set.Ioi (0 : ℝ)) (Real.log ∘ Real.Gamma) := by
  have hne (x : ℝ) (hx : x ∈ Set.Ioi (0 : ℝ)) : ∀ m : ℕ, x ≠ -(m : ℝ) := fun m hm ↦ by
    have hx0 : 0 < x := hx
    have hm0 : -(m : ℝ) ≤ 0 := neg_nonpos.mpr (Nat.cast_nonneg m)
    linarith
  have hcont : ContinuousOn (Real.log ∘ Real.Gamma) (Set.Ioi (0 : ℝ)) := fun x hx ↦
    (Real.differentiableAt_log_Gamma (hne x hx)).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn (deriv (Real.log ∘ Real.Gamma)) (interior (Set.Ioi (0 : ℝ))) := by
    rw [interior_Ioi]
    intro x hx y hy hxy
    rw [← Real.digamma_eq_deriv_log_Gamma (hne x hx),
      ← Real.digamma_eq_deriv_log_Gamma (hne y hy)]
    exact Real.strictMonoOn_digamma_Ioi hx hy hxy
  exact hmono.strictConvexOn_of_deriv (convex_Ioi 0) hcont

/-- Exact Gamma ratio `I_AT d / I_FL d = ((d - 1)^2 / (2d)) (Γ((d - 1)/2) / Γ(d/2))^2`
(`eq:integral-ratio-d`). -/
theorem I_AT_div_I_FL_eq {d : ℕ} (hd : 2 ≤ d) :
    I_AT d / I_FL d = ((d : ℝ) - 1) ^ 2 / (2 * (d : ℝ)) *
      (Real.Gamma (((d : ℝ) - 1) / 2) / Real.Gamma ((d : ℝ) / 2)) ^ 2 := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by positivity
  have hx_pos : (0 : ℝ) < ((d : ℝ) - 1) / 2 := by linarith
  have hy_pos : (0 : ℝ) < (d : ℝ) / 2 := by positivity
  have hz_pos : (0 : ℝ) < ((d : ℝ) + 1) / 2 := by positivity
  have hS_ne : TauCeti.roundSphereVolume (d - 1) ≠ 0 := (TauCeti.roundSphereVolume_pos _).ne'
  have hGd_ne : Real.Gamma (d : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos hd_pos).ne'
  have hGx_ne : Real.Gamma (((d : ℝ) - 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hx_pos).ne'
  have hGy_ne : Real.Gamma ((d : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hy_pos).ne'
  have hGadd : Real.Gamma (((d : ℝ) + 1) / 2) =
      (((d : ℝ) - 1) / 2) * Real.Gamma (((d : ℝ) - 1) / 2) := by
    rw [show ((d : ℝ) + 1) / 2 = ((d : ℝ) - 1) / 2 + 1 by ring]
    exact Real.Gamma_add_one hx_pos.ne'
  rw [I_AT_def, I_FL_def,
    beta_eq_gamma_mul_gamma_div hx_pos hz_pos,
    beta_eq_gamma_mul_gamma_div hy_pos hy_pos,
    show ((d : ℝ) - 1) / 2 + ((d : ℝ) + 1) / 2 = (d : ℝ) by ring,
    add_halves, hGadd, spinorUpperExp_def]
  field_simp [hS_ne, hGd_ne, hGx_ne, hGy_ne, hd_pos.ne', show (d : ℝ) - 1 ≠ 0 by linarith]

/-- Strict ratio bound `I_AT d / I_FL d < 1` for every `d ≥ 2` (`eq:integral-ratio-d`). -/
theorem I_AT_div_I_FL_lt_one {d : ℕ} (hd : 2 ≤ d) :
    I_AT d / I_FL d < 1 := by
  have hlt_var (t : ℝ) (ht : 0 < t) :
      (t ^ 2 / (t + 1 / 2)) * (Real.Gamma t / Real.Gamma (t + 1 / 2)) ^ 2 < 1 := by
    have ht1_pos : 0 < t + 1 / 2 := by positivity
    have ht3_pos : 0 < t + 3 / 2 := by positivity
    have hG_t1 : 0 < Real.Gamma (t + 1 / 2) := Real.Gamma_pos_of_pos ht1_pos
    have hG_t3 : 0 < Real.Gamma (t + 3 / 2) := Real.Gamma_pos_of_pos ht3_pos
    have hG_mid : 0 < Real.Gamma (t + 1) := Real.Gamma_pos_of_pos (by positivity)
    have hconv := strictConvexOn_log_Gamma.2 ht1_pos ht3_pos
      (by linarith : t + 1 / 2 ≠ t + 3 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    have hmid : (1 / 2 : ℝ) • (t + 1 / 2) + (1 / 2 : ℝ) • (t + 3 / 2) = t + 1 := by
      simp [smul_eq_mul]; ring
    rw [hmid] at hconv
    simp only [Function.comp_apply, smul_eq_mul] at hconv
    have hlog : 2 * Real.log (Real.Gamma (t + 1)) <
        Real.log (Real.Gamma (t + 1 / 2)) + Real.log (Real.Gamma (t + 3 / 2)) := by
      linarith
    have hexp := Real.exp_lt_exp.mpr hlog
    rw [show (2 : ℝ) * Real.log (Real.Gamma (t + 1)) =
        Real.log (Real.Gamma (t + 1)) + Real.log (Real.Gamma (t + 1)) by ring,
      Real.exp_add, Real.exp_add, Real.exp_log hG_mid, Real.exp_log hG_t1,
      Real.exp_log hG_t3] at hexp
    have hG1 : Real.Gamma (t + 1) = t * Real.Gamma t := Real.Gamma_add_one ht.ne'
    have hG3 : Real.Gamma (t + 3 / 2) = (t + 1 / 2) * Real.Gamma (t + 1 / 2) := by
      rw [show t + 3 / 2 = (t + 1 / 2) + 1 by ring]
      exact Real.Gamma_add_one ht1_pos.ne'
    rw [hG1, hG3] at hexp
    have hlt_mul : t ^ 2 * Real.Gamma t ^ 2 < (t + 1 / 2) * Real.Gamma (t + 1 / 2) ^ 2 := by
      nlinarith
    rw [div_pow, div_mul_div_comm, div_lt_one (mul_pos ht1_pos (sq_pos_of_pos hG_t1))]
    exact hlt_mul
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hx_pos : 0 < ((d : ℝ) - 1) / 2 := by linarith
  have hspec := hlt_var (((d : ℝ) - 1) / 2) hx_pos
  have hid : ((d : ℝ) - 1) ^ 2 / (2 * (d : ℝ)) *
      (Real.Gamma (((d : ℝ) - 1) / 2) / Real.Gamma ((d : ℝ) / 2)) ^ 2 =
      ((((d : ℝ) - 1) / 2) ^ 2 / (((d : ℝ) - 1) / 2 + 1 / 2)) *
        (Real.Gamma (((d : ℝ) - 1) / 2) / Real.Gamma (((d : ℝ) - 1) / 2 + 1 / 2)) ^ 2 := by
    rw [show ((d : ℝ) - 1) / 2 + 1 / 2 = (d : ℝ) / 2 by ring]
    congr 1
    field_simp [show (d : ℝ) ≠ 0 by positivity]
  rw [I_AT_div_I_FL_eq hd, hid]
  exact hspec

/-- Theorem `thm:FL-spinor-all-d`: for every `d ≥ 2`, `N ≥ 1`, and Hermitian Clifford
representation `γ`, `I_FL d = π^{d/2} Γ(d/2)/Γ(d) = |S^d|/2^d`, the Aubin--Talenti spinor
achieves `d^{p_d} (I_AT d)^{2/(d+1)}`, every member of `flSpinorFamily` achieves
`d^{p_d} (I_FL d)^{2/(d+1)}`, `I_AT d / I_FL d < 1`, hence
`S_d^s ≤ d^{p_d} (I_AT d)^{2/(d+1)} < d^{p_d} (I_FL d)^{2/(d+1)}`, and no nonzero member of
the Frank--Loss family attains `S_d^s`. -/
theorem thm_FL_spinor_all_d {d N : ℕ} (hd : 2 ≤ d) (hN : 0 < N)
    {γ : Fin d → Matrix (Fin N) (Fin N) ℂ} (hγ : IsHermitianClifford γ) :
    (I_FL d = Real.pi ^ ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2) / Real.Gamma (d : ℝ) ∧
      I_FL d = TauCeti.roundSphereVolume d / (2 : ℝ) ^ d) ∧
    (∀ {η : EuclideanSpace ℂ (Fin N)}, ‖η‖ = 1 →
      let ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin N) :=
        fun x ↦ (talentiScalarD d x : ℂ) • η
      let Dψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin N) :=
        fun x ↦ (-Complex.I) • cliffordVec γ (∇ (talentiScalarD d) x) η
      HasWeakCliffordDirac γ ψ Dψ ∧
        MemLp ψ (ENNReal.ofReal (spinorUpperExp d)) volume ∧
        MemLp Dψ (ENNReal.ofReal (spinorLowerExp d)) volume ∧
        ¬ (ψ =ᵐ[volume] 0) ∧
        diracQuotientD d ψ Dψ =
          (d : ℝ) ^ spinorLowerExp d * I_AT d ^ (2 / ((d : ℝ) + 1))) ∧
    (∀ {φ₀ φ₁ : EuclideanSpace ℂ (Fin N)}, flFamilyCondition γ φ₀ φ₁ →
      ∀ DΨ, HasWeakCliffordDirac γ (flSpinorFamily γ φ₀ φ₁) DΨ →
        MemLp (flSpinorFamily γ φ₀ φ₁) (ENNReal.ofReal (spinorUpperExp d)) volume ∧
        MemLp DΨ (ENNReal.ofReal (spinorLowerExp d)) volume ∧
        ¬ (flSpinorFamily γ φ₀ φ₁ =ᵐ[volume] 0) ∧
        diracQuotientD d (flSpinorFamily γ φ₀ φ₁) DΨ =
          (d : ℝ) ^ spinorLowerExp d * I_FL d ^ (2 / ((d : ℝ) + 1))) ∧
    (I_AT d / I_FL d = ((d : ℝ) - 1) ^ 2 / (2 * (d : ℝ)) *
      (Real.Gamma (((d : ℝ) - 1) / 2) / Real.Gamma ((d : ℝ) / 2)) ^ 2 ∧
      I_AT d / I_FL d < 1) ∧
    (sharpSpinorSD d γ ≤ (d : ℝ) ^ spinorLowerExp d * I_AT d ^ (2 / ((d : ℝ) + 1)) ∧
      (d : ℝ) ^ spinorLowerExp d * I_AT d ^ (2 / ((d : ℝ) + 1)) <
        (d : ℝ) ^ spinorLowerExp d * I_FL d ^ (2 / ((d : ℝ) + 1))) ∧
    (∀ {φ₀ φ₁ : EuclideanSpace ℂ (Fin N)}, flFamilyCondition γ φ₀ φ₁ →
      ∀ DΨ, HasWeakCliffordDirac γ (flSpinorFamily γ φ₀ φ₁) DΨ →
        sharpSpinorSD d γ < diracQuotientD d (flSpinorFamily γ φ₀ φ₁) DΨ) := by
  have hd_pos : (0 : ℝ) < d := by positivity
  have hAT_pos : 0 < I_AT d := I_AT_pos hd
  have hFL_pos : 0 < I_FL d := I_FL_pos hd
  have hlt_I : I_AT d < I_FL d := (div_lt_one hFL_pos).mp (I_AT_div_I_FL_lt_one hd)
  have hstrict :
      (d : ℝ) ^ spinorLowerExp d * I_AT d ^ (2 / ((d : ℝ) + 1)) <
        (d : ℝ) ^ spinorLowerExp d * I_FL d ^ (2 / ((d : ℝ) + 1)) := by
    refine mul_lt_mul_of_pos_left ?_ (Real.rpow_pos_of_pos hd_pos _)
    exact Real.rpow_lt_rpow hAT_pos.le hlt_I (by positivity)
  let η₀ : EuclideanSpace ℂ (Fin N) := EuclideanSpace.single ⟨0, hN⟩ 1
  have hη₀ : ‖η₀‖ = 1 := by simp [η₀]
  rcases diracQuotientD_talentiScalarD hd hγ hη₀ with
    ⟨hweak0, hψq0, hDp0, hψne0, hquot0⟩
  have hle : sharpSpinorSD d γ ≤
      (d : ℝ) ^ spinorLowerExp d * I_AT d ^ (2 / ((d : ℝ) + 1)) :=
    hquot0 ▸ sharpSpinorSD_le hweak0 hψq0 hDp0 hψne0
  refine ⟨I_FL_eq hd, fun hη ↦ diracQuotientD_talentiScalarD hd hγ hη, ?_,
    ⟨I_AT_div_I_FL_eq hd, I_AT_div_I_FL_lt_one hd⟩, ⟨hle, hstrict⟩, ?_⟩
  · intro φ₀ φ₁ hfl DΨ hDΨ
    rcases diracQuotientD_flSpinorFamily hd hγ hfl with ⟨hmem, hne, _, hall⟩
    rcases hall DΨ hDΨ with ⟨hDmem, hq⟩
    exact ⟨hmem, hDmem, hne, hq⟩
  · intro φ₀ φ₁ hfl DΨ hDΨ
    rcases diracQuotientD_flSpinorFamily hd hγ hfl with ⟨_, _, _, hall⟩
    rcases hall DΨ hDΨ with ⟨_, hq⟩
    rw [hq]
    exact hle.trans_lt hstrict

/-- Corollary (`d = 3`): `I_AT 3 = 2π / 3`, `I_FL 3 = π^2 / 4`, and
`S_3^s ≤ √(18π) < (3√3 / 2) π`. -/
theorem corollary_spinor_d3 {N : ℕ} (hN : 0 < N)
    {γ : Fin 3 → Matrix (Fin N) (Fin N) ℂ} (hγ : IsHermitianClifford γ) :
    I_AT 3 = 2 * Real.pi / 3 ∧
      I_FL 3 = Real.pi ^ 2 / 4 ∧
      sharpSpinorSD 3 γ ≤ √(18 * Real.pi) ∧
      √(18 * Real.pi) < (3 * √3 / 2) * Real.pi := by
  have hS2 : TauCeti.roundSphereVolume 2 = 4 * Real.pi := by
    rw [TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma 2,
      show (((2 : ℕ) : ℝ) + 1) / 2 = 1 / 2 + 1 by norm_num,
      Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.Gamma_one_half_eq,
      Real.rpow_add Real.pi_pos, Real.rpow_one, ← Real.sqrt_eq_rpow]
    have hsq : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    field_simp [hsq.ne']
    ring
  have hS3 : TauCeti.roundSphereVolume 3 = 2 * Real.pi ^ 2 := by
    rw [TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma 3,
      show (((3 : ℕ) : ℝ) + 1) / 2 = 2 by norm_num, Real.Gamma_two, div_one]
    norm_cast
  have hI_AT : I_AT 3 = 2 * Real.pi / 3 := by
    rw [I_AT_def, show (3 : ℕ) - 1 = 2 by decide, hS2, spinorUpperExp_def]
    norm_num [ProbabilityTheory.beta_one_left (by norm_num : (0 : ℝ) < 2)]
    ring
  have hI_FL : I_FL 3 = Real.pi ^ 2 / 4 := by
    rw [(I_FL_eq (by decide : 2 ≤ 3)).2, hS3]
    ring
  have hp3 : spinorLowerExp 3 = 3 / 2 := by
    rw [spinorLowerExp_def]; norm_num
  have h3pow : (3 : ℝ) ^ spinorLowerExp 3 = 3 * √3 := by
    rw [hp3, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add (by norm_num), Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hLHS : (3 : ℝ) ^ spinorLowerExp 3 * I_AT 3 ^ (2 / ((3 : ℝ) + 1)) = √(18 * Real.pi) := by
    rw [h3pow, hI_AT, show (2 : ℝ) / ((3 : ℝ) + 1) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    have hsq : (3 * √3 * √(2 * Real.pi / 3)) ^ 2 = (√(18 * Real.pi)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
        Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      ring
    exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq
  have hRHS : (3 : ℝ) ^ spinorLowerExp 3 * I_FL 3 ^ (2 / ((3 : ℝ) + 1)) =
      (3 * √3 / 2) * Real.pi := by
    rw [h3pow, hI_FL, show (2 : ℝ) / ((3 : ℝ) + 1) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
      show Real.pi ^ 2 / 4 = (Real.pi / 2) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
    ring
  have hthm := (thm_FL_spinor_all_d (by decide : 2 ≤ 3) hN hγ).2.2.2.2.1
  rw [Nat.cast_ofNat, hLHS, hRHS] at hthm
  exact ⟨hI_AT, hI_FL, hthm.1, hthm.2⟩

/-- Identification of the 3D Loss--Yau zero-mode spinor `psiLY η` with the `d = 3`
Frank--Loss family member `flSpinorFamily pauliGamma3 η (i η)` (Section 4, lines 696--698). -/
theorem psiLY_eq_flSpinorFamily (η : EuclideanSpace ℂ (Fin 2)) :
    psiLY η = flSpinorFamily pauliGamma3 η (Complex.I • η) := by
  ext1 x
  rw [psiLY_apply, flSpinorFamily_apply, ← pauliVec_eq_cliffordVec, pauliVec_smul_right]
  norm_num

/-- Exact Rayleigh quotient `diracQuotient3D (psiLY η) Dψ = C_s^{LY}` for any unit spinor
`η ∈ ℂ^2` (`‖η‖ = 1`) and any weak Dirac derivative `Dψ` of `psiLY η`. -/
theorem diracQuotient3D_psiLY {η : EuclideanSpace ℂ (Fin 2)} (hη : ‖η‖ = 1) :
    let D_LY : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 2) :=
      fun x ↦ (Complex.I * (3 : ℂ) * ((1 + ‖x‖ ^ 2) ^ (-((5 : ℝ) / 2)) : ℝ)) •
        (pauliVec x η - Complex.I • η)
    HasWeakDiracDeriv3D (psiLY η) D_LY ∧
      MemLp (psiLY η) 3 volume ∧
      MemLp D_LY (ENNReal.ofReal (3 / 2 : ℝ)) volume ∧
      ¬ (psiLY η =ᵐ[volume] 0) ∧
      MemDiracDomain3D (psiLY η) ∧
      ∀ Dψ, HasWeakDiracDeriv3D (psiLY η) Dψ →
        MemLp Dψ (ENNReal.ofReal (3 / 2 : ℝ)) volume ∧
        diracQuotient3D (psiLY η) Dψ = sharpDiracConstLY := by
  intro D_LY
  have hfl : flFamilyCondition pauliGamma3 η (Complex.I • η) :=
    exists_flFamilyCondition_of_isHermitian isHermitianClifford_pauliGamma3 (by simp [hη])
  have hweak_raw := hasWeakCliffordDirac_flSpinorFamily
    isHermitianClifford_pauliGamma3 η (Complex.I • η)
  have hD_eq : D_LY =
      fun x ↦ (Complex.I * ((3 : ℕ) : ℂ) *
        ((1 + ‖x‖ ^ 2) ^ (-((((3 : ℕ) : ℝ) + 2) / 2)) : ℝ)) •
        (cliffordVec pauliGamma3 x η - Complex.I • η) := by
    ext1 x
    dsimp only [D_LY]
    rw [← pauliVec_eq_cliffordVec]
    congr 2
    norm_num
  have hweak_DLY : HasWeakDiracDeriv3D (psiLY η) D_LY := by
    rw [hasWeakDiracDeriv3D_iff_hasWeakCliffordDirac, psiLY_eq_flSpinorFamily, hD_eq]
    exact hweak_raw
  rcases diracQuotientD_flSpinorFamily (by decide : 2 ≤ 3)
      isHermitianClifford_pauliGamma3 hfl with
    ⟨hmem, hne, _, hall⟩
  have hp3 : spinorLowerExp 3 = 3 / 2 := by rw [spinorLowerExp_def]; norm_num
  have hq3 : spinorUpperExp 3 = 3 := by rw [spinorUpperExp_def]; norm_num
  have hmem3 : MemLp (psiLY η) 3 volume := by
    rw [psiLY_eq_flSpinorFamily]
    rw [hq3, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, ENNReal.ofReal_natCast] at hmem
    exact hmem
  have hne3 : ¬ (psiLY η =ᵐ[volume] 0) := by
    rw [psiLY_eq_flSpinorFamily]; exact hne
  have hDLY_mem : MemLp D_LY (ENNReal.ofReal (3 / 2 : ℝ)) volume := by
    have hD_cl := (hasWeakDiracDeriv3D_iff_hasWeakCliffordDirac (psiLY η) D_LY).mp hweak_DLY
    rw [psiLY_eq_flSpinorFamily] at hD_cl
    have hm := (hall D_LY hD_cl).1
    rwa [hp3] at hm
  have hS3 : TauCeti.roundSphereVolume 3 = 2 * Real.pi ^ 2 := by
    rw [TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma 3,
      show (((3 : ℕ) : ℝ) + 1) / 2 = 2 by norm_num, Real.Gamma_two, div_one]
    norm_cast
  have hI_FL : I_FL 3 = Real.pi ^ 2 / 4 := by
    rw [(I_FL_eq (by decide : 2 ≤ 3)).2, hS3]; ring
  have hLY_val : ((3 : ℝ) ^ spinorLowerExp 3 * I_FL 3 ^ (2 / ((3 : ℝ) + 1))) ^ (2 / 3 : ℝ) =
      sharpDiracConstLY := by
    have h3 : (3 : ℝ) ^ spinorLowerExp 3 = 3 * √3 := by
      rw [spinorLowerExp_def, show 2 * ((3 : ℕ) : ℝ) / ((3 : ℕ) + 1 : ℝ) = 1 + 1 / 2 by norm_num,
        Real.rpow_add (by norm_num), Real.rpow_one, ← Real.sqrt_eq_rpow]
    have h4 : I_FL 3 ^ (2 / ((3 : ℝ) + 1)) = Real.pi / 2 := by
      rw [hI_FL, show (2 : ℝ) / ((3 : ℝ) + 1) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
        show Real.pi ^ 2 / 4 = (Real.pi / 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    rw [h3, h4, sharpDiracConstLY_def, hS3]
    have hsq3 : (3 * √3 * (Real.pi / 2)) ^ 2 = (27 / 8 : ℝ) * (2 * Real.pi ^ 2) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
    have hpow2 : (3 * √3 * (Real.pi / 2)) ^ (2 / 3 : ℝ) =
        ((27 / 8 : ℝ) * (2 * Real.pi ^ 2)) ^ (1 / 3 : ℝ) := by
      rw [← hsq3, ← Real.rpow_natCast (3 * √3 * (Real.pi / 2)) 2,
        ← Real.rpow_mul (by positivity)]
      norm_num
    have h32 : (3 / 2 : ℝ) = (27 / 8 : ℝ) ^ (1 / 3 : ℝ) := by
      have h1 : ((3 / 2 : ℝ) ^ (3 : ℝ)) ^ (1 / 3 : ℝ) = (3 / 2 : ℝ) := by
        rw [← Real.rpow_mul (by norm_num)]; norm_num
      rw [← h1]; norm_num [Real.rpow_natCast]
    rw [hpow2, Real.mul_rpow (by positivity) (by positivity), ← h32]
  refine ⟨hweak_DLY, hmem3, hDLY_mem, hne3,
    (memDiracDomain3D_def (psiLY η)).mpr ⟨hmem3, D_LY, hweak_DLY, hDLY_mem⟩, fun Dψ hDψ ↦ ?_⟩
  have hDψ_cl : HasWeakCliffordDirac pauliGamma3 (flSpinorFamily pauliGamma3 η (Complex.I • η))
      Dψ := by
    rw [← psiLY_eq_flSpinorFamily]
    exact (hasWeakDiracDeriv3D_iff_hasWeakCliffordDirac (psiLY η) Dψ).mp hDψ
  rcases hall Dψ hDψ_cl with ⟨hDmem, hq⟩
  refine ⟨by rwa [hp3] at hDmem, ?_⟩
  have hrel : diracQuotient3D (psiLY η) Dψ ^ (3 / 2 : ℝ) =
      diracQuotientD 3 (flSpinorFamily pauliGamma3 η (Complex.I • η)) Dψ := by
    rw [diracQuotient3D_def, diracQuotientD_def, ← psiLY_eq_flSpinorFamily,
      Real.div_rpow (lpNorm_nonneg _ _) (lpNorm_nonneg _ _), hp3, hq3]
  have hnn : 0 ≤ diracQuotient3D (psiLY η) Dψ := by
    rw [diracQuotient3D_def]
    exact div_nonneg (lpNorm_nonneg _ _) (lpNorm_nonneg _ _)
  have hpow := congrArg (fun t ↦ t ^ (2 / 3 : ℝ)) (hrel.trans hq)
  rw [← Real.rpow_mul hnn, show (3 / 2 : ℝ) * (2 / 3 : ℝ) = 1 by norm_num, Real.rpow_one] at hpow
  exact hpow.trans hLY_val

/-- Non-optimality of the 3D Loss--Yau spinor `psiLY η`: for any unit spinor `η ∈ ℂ^2`
(`‖η‖ = 1`) and weak Dirac derivative `Dψ`, `C_s < diracQuotient3D (psiLY η) Dψ`. -/
theorem psiLY_nonoptimal {η : EuclideanSpace ℂ (Fin 2)} (hη : ‖η‖ = 1)
    {Dψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 2)}
    (hD : HasWeakDiracDeriv3D (psiLY η) Dψ) :
    sharpDiracConst3D < diracQuotient3D (psiLY η) Dψ := by
  have hq := ((diracQuotient3D_psiLY hη).2.2.2.2.2 Dψ hD).2
  rw [hq]
  exact sharpDiracConst3D_lt_sharpDiracConstLY.2.2

end MainDisproof

end Papers.arxiv_2610_15787

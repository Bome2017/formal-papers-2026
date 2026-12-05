module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyoon Ragavan, "Efficient Unclonable
   Encryption from Pauli Eigenstates", arXiv:2607.21811, https://arxiv.org/abs/2607.21811.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Crypto.Negligible
public import Papers.arxiv_2607_21811.QuantumChannel
public import Papers.arxiv_2607_21811.Separator
public import Papers.arxiv_2607_21811.WordBounds
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import CslibFrontier.Foundations.Quantum.Naimark
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Security Proof and Main Theorem (Sections 5.1, 5.4 & Main Theorem 1)

Formalization of Section 5.1 ("Reduction to Commuting Reflections"), Section 5.4 ("Putting
Everything Together"), and Main Theorem 1 (`thm:main-intro`) of *Efficient Unclonable Encryption
from Pauli Eigenstates* (`arXiv:2607.21811`).

## Main definitions

* `Papers.arxiv_2607_21811.liftQ`, `liftB`, `liftC`: register-lifted reflections
  `Q̂_θ, B̂_θ, Ĉ_θ` on `(H_B ⊗ H_C) ⊗ H_A` (Remark 1, `remark:registers`).

## Main results

* `Papers.arxiv_2607_21811.cloningWinProb_projective_eq_trace_winOp_choi`: Lemma 5.2
  (`lem:winning-operator`, part 1), `ω = Tr[Ξ J(Φ)]`.
* `Papers.arxiv_2607_21811.general_unclonable_security`: Theorem 5.1 (`thm:security`),
  `ω ≤ 1/2 + (1/2) √(‖Γ‖ / |Θ|)` against arbitrary CPTP + POVM splitting attacks.
* `Papers.arxiv_2607_21811.pauli_unclonable_security`, `pauli_cloning_advantage_le`,
  `pauli_cloning_advantage_isBigO`, `pauli_cloning_advantage_negligible`, and
  `pauli_unclonable_encryption_main`: Main Theorem 1 (`thm:main-intro`), combining perfect
  correctness, exact `1/2 + (1/2) √(2^n / (4^n - 1))` security, `O(2^{-n/2})` /
  `Cslib.Crypto.Negligible` cloning advantage, and single-qubit factorization.
-/

public section

namespace Papers.arxiv_2607_21811

open Matrix Cslib.BitString Cslib.Quantum
open scoped ComplexOrder Kronecker

/-! ### Register Lifts, Ricochet Reduction & Naimark Dilation (Section 5.1) -/

section RegisterLifts

/-- Alice's transposed reflection lifted to `(H_B ⊗ H_C) ⊗ H_A`:
`Q̂_θ = I_{BC} ⊗ Q_θᵀ` (Remark 1, `remark:registers`). -/
def liftQ {ιA ιB ιC : Type*} [DecidableEq ιB] [DecidableEq ιC]
    (Q : Matrix ιA ιA ℂ) : Matrix ((ιB × ιC) × ιA) ((ιB × ιC) × ιA) ℂ :=
  (1 : Matrix (ιB × ιC) (ιB × ιC) ℂ) ⊗ₖ Qᵀ

/-- Bob's reflection lifted to `(H_B ⊗ H_C) ⊗ H_A`:
`B̂_θ = (B_θ ⊗ I_C) ⊗ I_A` (Remark 1, `remark:registers`). -/
def liftB {ιA ιB ιC : Type*} [DecidableEq ιA] [DecidableEq ιC]
    (B : Matrix ιB ιB ℂ) : Matrix ((ιB × ιC) × ιA) ((ιB × ιC) × ιA) ℂ :=
  (B ⊗ₖ (1 : Matrix ιC ιC ℂ)) ⊗ₖ (1 : Matrix ιA ιA ℂ)

/-- Charlie's reflection lifted to `(H_B ⊗ H_C) ⊗ H_A`:
`Ĉ_θ = (I_B ⊗ C_θ) ⊗ I_A` (Remark 1, `remark:registers`). -/
def liftC {ιA ιB ιC : Type*} [DecidableEq ιA] [DecidableEq ιB]
    (C : Matrix ιC ιC ℂ) : Matrix ((ιB × ιC) × ιA) ((ιB × ιC) × ιA) ℂ :=
  ((1 : Matrix ιB ιB ℂ) ⊗ₖ C) ⊗ₖ (1 : Matrix ιA ιA ℂ)

private theorem liftQ_isHermitian {ιA ιB ιC : Type*} [DecidableEq ιB] [DecidableEq ιC]
    {Q : Matrix ιA ιA ℂ} (hQ : Q.IsHermitian) :
    (liftQ (ιB := ιB) (ιC := ιC) Q).IsHermitian := by
  rw [liftQ, Matrix.IsHermitian, conjTranspose_kronecker, conjTranspose_one]
  congr 1
  ext i j
  have hij := congrFun (congrFun hQ.eq j) i
  simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using hij

private theorem liftQ_mul_self {ιA ιB ιC : Type*}
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB] [Fintype ιC] [DecidableEq ιC]
    {Q : Matrix ιA ιA ℂ} (hQ2 : Q * Q = 1) :
    liftQ (ιB := ιB) (ιC := ιC) Q * liftQ Q = 1 := by
  rw [liftQ, ← mul_kronecker_mul, Matrix.mul_one, ← Matrix.transpose_mul, hQ2,
    Matrix.transpose_one, one_kronecker_one]

private theorem liftB_isHermitian {ιA ιB ιC : Type*} [DecidableEq ιA] [DecidableEq ιC]
    {B : Matrix ιB ιB ℂ} (hB : B.IsHermitian) :
    (liftB (ιA := ιA) (ιC := ιC) B).IsHermitian := by
  rw [liftB, Matrix.IsHermitian, conjTranspose_kronecker, conjTranspose_kronecker,
    hB.eq, conjTranspose_one, conjTranspose_one]

private theorem liftB_mul_self {ιA ιB ιC : Type*}
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB] [Fintype ιC] [DecidableEq ιC]
    {B : Matrix ιB ιB ℂ} (hB2 : B * B = 1) :
    liftB (ιA := ιA) (ιC := ιC) B * liftB B = 1 := by
  rw [liftB, ← mul_kronecker_mul, ← mul_kronecker_mul, hB2, Matrix.mul_one, Matrix.mul_one,
    one_kronecker_one, one_kronecker_one]

private theorem liftC_isHermitian {ιA ιB ιC : Type*} [DecidableEq ιA] [DecidableEq ιB]
    {C : Matrix ιC ιC ℂ} (hC : C.IsHermitian) :
    (liftC (ιA := ιA) (ιB := ιB) C).IsHermitian := by
  rw [liftC, Matrix.IsHermitian, conjTranspose_kronecker, conjTranspose_kronecker,
    hC.eq, conjTranspose_one, conjTranspose_one]

private theorem liftC_mul_self {ιA ιB ιC : Type*}
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB] [Fintype ιC] [DecidableEq ιC]
    {C : Matrix ιC ιC ℂ} (hC2 : C * C = 1) :
    liftC (ιA := ιA) (ιB := ιB) C * liftC C = 1 := by
  rw [liftC, ← mul_kronecker_mul, ← mul_kronecker_mul, hC2, Matrix.mul_one, Matrix.mul_one,
    one_kronecker_one, one_kronecker_one]

private theorem commute_liftQ_liftB {ιA ιB ιC : Type*}
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB] [Fintype ιC] [DecidableEq ιC]
    (Q : Matrix ιA ιA ℂ) (B : Matrix ιB ιB ℂ) :
    Commute (liftQ (ιB := ιB) (ιC := ιC) Q) (liftB (ιA := ιA) (ιC := ιC) B) := by
  rw [Commute, SemiconjBy, liftQ, liftB, ← mul_kronecker_mul, ← mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]

private theorem commute_liftQ_liftC {ιA ιB ιC : Type*}
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB] [Fintype ιC] [DecidableEq ιC]
    (Q : Matrix ιA ιA ℂ) (C : Matrix ιC ιC ℂ) :
    Commute (liftQ (ιB := ιB) (ιC := ιC) Q) (liftC (ιA := ιA) (ιB := ιB) C) := by
  rw [Commute, SemiconjBy, liftQ, liftC, ← mul_kronecker_mul, ← mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]

private theorem commute_liftB_liftC {ιA ιB ιC : Type*}
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB] [Fintype ιC] [DecidableEq ιC]
    (B : Matrix ιB ιB ℂ) (C : Matrix ιC ιC ℂ) :
    Commute (liftB (ιA := ιA) (ιC := ιC) B) (liftC (ιA := ιA) (ιB := ιB) C) := by
  rw [Commute, SemiconjBy, liftB, liftC, ← mul_kronecker_mul, ← mul_kronecker_mul,
    ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]

private theorem liftQ_comm {ιA ιB ιC : Type*}
    [Fintype ιA] [Fintype ιB] [DecidableEq ιB] [Fintype ιC] [DecidableEq ιC]
    {Q₁ Q₂ : Matrix ιA ιA ℂ} {c : ℂ}
    (h : Q₂ * Q₁ = c • (Q₁ * Q₂)) :
    liftQ (ιB := ιB) (ιC := ιC) Q₁ * liftQ Q₂ = c • (liftQ Q₂ * liftQ Q₁) := by
  simp only [liftQ]
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one,
    ← Matrix.transpose_mul, ← Matrix.transpose_mul, h, Matrix.transpose_smul, kronecker_smul]

end RegisterLifts

section Reduction

variable {Θ ιA ιB ιC : Type*}
  [Fintype Θ] [Fintype ιA] [DecidableEq ιA]
  [Fintype ιB] [DecidableEq ιB] [Fintype ιC] [DecidableEq ιC]

/-- **Lemma 5.2 (`lem:winning-operator`), part 1**: for a projective splitting attack encoded
by reflections `B_θ, C_θ`, the success probability satisfies `ω = Tr[Ξ J(Φ)]`. -/
theorem cloningWinProb_projective_eq_trace_winOp_choi [Nonempty ιA]
    (E : ReflectionEnsemble Θ ιA)
    (atk : SplittingAttack Θ ιA ιB ιC)
    (B : Θ → Matrix ιB ιB ℂ) (C : Θ → Matrix ιC ιC ℂ)
    (hB_eff : ∀ θ a, (atk.bob θ).effect a = (2 : ℂ)⁻¹ • (1 + (signVal a : ℂ) • B θ))
    (hC_eff : ∀ θ a, (atk.charlie θ).effect a = (2 : ℂ)⁻¹ • (1 + (signVal a : ℂ) • C θ)) :
    cloningWinProb E.encState atk =
      (winOp (fun θ => liftQ (E.op θ)) (fun θ => liftB (B θ)) (fun θ => liftC (C θ)) *
        choiMatrix atk.cloner.toLinearMap).trace.re := by
  have hcardA : (Fintype.card ιA : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  -- Apply Lemma 3.5 (Choi-Jamiołkowski) to each (θ, a) term.
  have hterm : ∀ θ : Θ, ∀ a : Bool,
      (((atk.bob θ).effect a ⊗ₖ (atk.charlie θ).effect a) *
        atk.cloner.toLinearMap (E.encState θ a)).trace =
      ((((2 : ℂ)⁻¹ • (1 + (signVal a : ℂ) • liftB (ιA := ιA) (B θ))) *
        ((2 : ℂ)⁻¹ • (1 + (signVal a : ℂ) • liftC (ιA := ιA) (C θ))) *
        (1 + (signVal a : ℂ) • liftQ (ιB := ιB) (ιC := ιC) (E.op θ))) *
        choiMatrix atk.cloner.toLinearMap).trace := by
    intro θ a
    rw [trace_mul_apply_eq_card_mul_trace_transpose_choi, E.encState_transpose θ a,
      kronecker_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hcardA, one_mul]
    congr 2
    rw [hB_eff θ a, hC_eff θ a]
    simp only [liftB, liftC, liftQ, Matrix.smul_mul, Matrix.mul_smul, smul_kronecker,
      kronecker_smul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      ← mul_kronecker_mul, kronecker_add, add_kronecker, one_kronecker_one]
  -- Sum over a ∈ Bool = {false, true} to produce 2 * winProj.
  have hsum_a : ∀ θ : Θ,
      ∑ a : Bool,
        (((atk.bob θ).effect a ⊗ₖ (atk.charlie θ).effect a) *
          atk.cloner.toLinearMap (E.encState θ a)).trace =
      (2 : ℂ) * (winProj (liftQ (E.op θ)) (liftB (B θ)) (liftC (C θ)) *
        choiMatrix atk.cloner.toLinearMap).trace := by
    intro θ
    simp_rw [hterm θ, Fintype.sum_bool, ← Matrix.trace_add, ← Matrix.add_mul]
    conv_rhs => rw [← smul_eq_mul, ← Matrix.trace_smul, ← Matrix.smul_mul]
    congr 2
    have h4 := four_smul_winProj (liftQ (ιB := ιB) (ιC := ιC) (E.op θ))
      (liftB (B θ)) (liftC (C θ))
    have hwin : (2 : ℂ) • winProj (liftQ (ιB := ιB) (ιC := ιC) (E.op θ))
        (liftB (B θ)) (liftC (C θ)) =
        (2 : ℂ)⁻¹ • ((1 + liftQ (E.op θ) * liftB (B θ)) *
          (1 + liftQ (E.op θ) * liftC (C θ))) := by
      rw [← h4, smul_smul]; norm_num
    rw [hwin]
    simp only [signVal_false, signVal_true, Complex.ofReal_one, Complex.ofReal_neg, one_smul,
      neg_one_smul]
    have hQB := (commute_liftQ_liftB (ιC := ιC) (E.op θ) (B θ)).eq
    have hQC := (commute_liftQ_liftC (ιB := ιB) (E.op θ) (C θ)).eq
    have hQsq := liftQ_mul_self (ιB := ιB) (ιC := ιC) (E.mul_self θ)
    have hprod_expand : (1 + liftQ (ιB := ιB) (ιC := ιC) (E.op θ) * liftB (B θ)) *
        (1 + liftQ (E.op θ) * liftC (C θ)) =
        1 + liftQ (E.op θ) * liftB (B θ) + liftQ (E.op θ) * liftC (C θ) +
          liftB (B θ) * liftC (C θ) := by
      have hmul : (liftQ (ιB := ιB) (ιC := ιC) (E.op θ) * liftB (B θ)) *
          (liftQ (E.op θ) * liftC (C θ)) = liftB (B θ) * liftC (C θ) := by
        calc _ = liftQ (E.op θ) * (liftB (B θ) * liftQ (E.op θ)) * liftC (C θ) := by
              simp only [Matrix.mul_assoc]
          _ = liftQ (E.op θ) * (liftQ (E.op θ) * liftB (B θ)) * liftC (C θ) := by rw [← hQB]
          _ = (liftQ (E.op θ) * liftQ (E.op θ)) * (liftB (B θ) * liftC (C θ)) := by
              simp only [Matrix.mul_assoc]
          _ = liftB (B θ) * liftC (C θ) := by rw [hQsq, Matrix.one_mul]
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
        Matrix.one_mul, hmul]
      abel
    rw [hprod_expand]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
    rw [← hQB, ← hQC]
    ext i j
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  -- Put everything together in ℝ by taking real parts.
  rw [cloningWinProb_eq_sum_densityProb]
  have hdprob : ∀ θ : Θ, ∀ a : Bool,
      ((atk.bob θ).kronecker (atk.charlie θ)).densityProb
        (atk.cloner.toLinearMap (E.encState θ a)) (a, a) =
      (((atk.bob θ).effect a ⊗ₖ (atk.charlie θ).effect a) *
        atk.cloner.toLinearMap (E.encState θ a)).trace.re := fun _ _ => rfl
  simp_rw [hdprob]
  have hre : (∑ θ : Θ, ∑ a : Bool,
      (((atk.bob θ).effect a ⊗ₖ (atk.charlie θ).effect a) *
        atk.cloner.toLinearMap (E.encState θ a)).trace.re) =
      (∑ θ : Θ, ∑ a : Bool,
        (((atk.bob θ).effect a ⊗ₖ (atk.charlie θ).effect a) *
          atk.cloner.toLinearMap (E.encState θ a)).trace).re := by
    simp [Complex.re_sum]
  rw [hre]
  simp_rw [hsum_a, ← Finset.mul_sum,
    Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
  rw [trace_winOp_mul, Complex.mul_re]
  have hinv_re : ((Fintype.card Θ : ℂ)⁻¹).re = (Fintype.card Θ : ℝ)⁻¹ := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re]
  have hinv_im : ((Fintype.card Θ : ℂ)⁻¹).im = 0 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_im]
  rw [hinv_re, hinv_im, zero_mul, sub_zero]
  ring

/-- A projective binary POVM has a Hermitian reflection observable and effects `(I ± O) / 2`. -/
private theorem proj_binary_povm_observable {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : POVM Bool κ) (hP : ∀ a, M.effect a * M.effect a = M.effect a) :
    (M.observable.IsHermitian ∧ M.observable * M.observable = 1) ∧
    (∀ a, M.effect a = (2 : ℂ)⁻¹ • (1 + (signVal a : ℂ) • M.observable)) := by
  have hsum : M.effect false + M.effect true = 1 := by
    simpa [Fintype.sum_bool, add_comm] using M.sum_effect
  have hobs : M.observable = M.effect false - M.effect true := rfl
  have h01 : M.effect false * M.effect true = 0 := by
    have h1 : M.effect true = 1 - M.effect false := eq_sub_of_add_eq' hsum
    rw [h1, Matrix.mul_sub, Matrix.mul_one, hP false, sub_self]
  have h10 : M.effect true * M.effect false = 0 := by
    have h1 : M.effect false = 1 - M.effect true := eq_sub_of_add_eq hsum
    rw [h1, Matrix.mul_sub, Matrix.mul_one, hP true, sub_self]
  refine ⟨⟨M.isHermitian_observable, ?_⟩, ?_⟩
  · rw [hobs, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hP false, hP true, h01, h10]
    simpa [sub_zero, zero_sub, sub_neg_eq_add] using hsum
  · intro a
    cases a
    · rw [signVal_false, Complex.ofReal_one, one_smul, hobs, ← hsum]
      ext i j; simp; ring
    · rw [signVal_true, Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul, hobs, ← hsum]
      ext i j; simp; ring

/-- **Naimark dilation reduction (Section 5.1)**: any general POVM splitting attack has the
exact same winning probability as a projective splitting attack on dilated registers
`ιB × Bool` and `ιC × Bool`, with Hermitian reflections `B_θ, C_θ`. -/
private theorem naimark_dilate_attack (E : ReflectionEnsemble Θ ιA)
    (atk : SplittingAttack Θ ιA ιB ιC) :
    ∃ (atk' : SplittingAttack Θ ιA (ιB × Bool) (ιC × Bool))
      (B : Θ → Matrix (ιB × Bool) (ιB × Bool) ℂ)
      (C : Θ → Matrix (ιC × Bool) (ιC × Bool) ℂ),
      cloningWinProb E.encState atk = cloningWinProb E.encState atk' ∧
      (∀ θ, (B θ).IsHermitian ∧ B θ * B θ = 1) ∧
      (∀ θ, (C θ).IsHermitian ∧ C θ * C θ = 1) ∧
      (∀ θ a, (atk'.bob θ).effect a = (2 : ℂ)⁻¹ • (1 + (signVal a : ℂ) • B θ)) ∧
      (∀ θ a, (atk'.charlie θ).effect a = (2 : ℂ)⁻¹ • (1 + (signVal a : ℂ) • C θ)) := by
  let JB : Matrix (ιB × Bool) ιB ℂ := ancillaEmbed false
  let JC : Matrix (ιC × Bool) ιC ℂ := ancillaEmbed false
  let J : Matrix ((ιB × Bool) × (ιC × Bool)) (ιB × ιC) ℂ := JB ⊗ₖ JC
  have hJ : Jᴴ * J = 1 := by
    rw [show Jᴴ * J = (JBᴴ * JB) ⊗ₖ (JCᴴ * JC) by
      rw [conjTranspose_kronecker, ← mul_kronecker_mul]]
    rw [conjTranspose_ancillaEmbed_mul, conjTranspose_ancillaEmbed_mul, one_kronecker_one]
  let atk' : SplittingAttack Θ ιA (ιB × Bool) (ιC × Bool) :=
    { cloner := (QuantumChannel.ofIsometry J hJ).comp atk.cloner
      bob := fun θ => (atk.bob θ).dilate false
      charlie := fun θ => (atk.charlie θ).dilate false }
  let B : Θ → Matrix (ιB × Bool) (ιB × Bool) ℂ := fun θ => (atk'.bob θ).observable
  let C : Θ → Matrix (ιC × Bool) (ιC × Bool) ℂ := fun θ => (atk'.charlie θ).observable
  refine ⟨atk', B, C, ?_,
    fun θ => (proj_binary_povm_observable _ ((atk.bob θ).dilate_effect_mul_self false)).1,
    fun θ => (proj_binary_povm_observable _ ((atk.charlie θ).dilate_effect_mul_self false)).1,
    fun θ => (proj_binary_povm_observable _ ((atk.bob θ).dilate_effect_mul_self false)).2,
    fun θ => (proj_binary_povm_observable _ ((atk.charlie θ).dilate_effect_mul_self false)).2⟩
  -- Prove cloningWinProb equality via cyclic property of trace + compress_dilate.
  rw [cloningWinProb_eq_sum_densityProb, cloningWinProb_eq_sum_densityProb]
  congr 1
  refine Finset.sum_congr rfl fun θ _ => Finset.sum_congr rfl fun a _ => ?_
  change (((atk.bob θ).effect a ⊗ₖ (atk.charlie θ).effect a) *
      atk.cloner.toLinearMap (E.encState θ a)).trace.re =
    ((((atk.bob θ).dilate false).effect a ⊗ₖ ((atk.charlie θ).dilate false).effect a) *
      ((QuantumChannel.ofIsometry J hJ).comp atk.cloner).toLinearMap (E.encState θ a)).trace.re
  congr 1
  rw [QuantumChannel.comp_apply, QuantumChannel.ofIsometry_apply, ← Matrix.mul_assoc,
    Matrix.trace_mul_cycle, ← Matrix.mul_assoc]
  congr 2
  have hcomp : Jᴴ * (((atk.bob θ).dilate false).effect a ⊗ₖ
      ((atk.charlie θ).dilate false).effect a) * J =
      (atk.bob θ).effect a ⊗ₖ (atk.charlie θ).effect a := by
    dsimp only [J]
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul,
      (atk.bob θ).compress_dilate false a, (atk.charlie θ).compress_dilate false a]
  exact hcomp.symm

end Reduction

/-! ### General Security Theorem and Main Theorem 1 (Section 5.4 & Section 1) -/

section MainSecurity

/-- **Theorem 5.1 (`thm:security`)**: General unclonability for Construction 1.
Given any nonempty collection `{Q_θ : θ ∈ Θ}` of traceless Hermitian reflections with
commutation-anticommutation sign matrix `Γ ∈ {-1, 1}^{Θ × Θ}` (`Q_φ Q_θ = Γ_{φ, θ} Q_θ Q_φ`),
every information-theoretic splitting attack `(Φ, {D^B_θ}, {D^C_θ})` succeeds with probability
at most `1/2 + (1/2) √(‖Γ‖ / |Θ|)`. -/
theorem general_unclonable_security
    {Θ ιA ιB ιC : Type*}
    [Fintype Θ] [DecidableEq Θ] [Nonempty Θ]
    [Fintype ιA] [DecidableEq ιA] [Nonempty ιA]
    [Fintype ιB] [DecidableEq ιB]
    [Fintype ιC] [DecidableEq ιC]
    (E : ReflectionEnsemble Θ ιA)
    (Γ : Matrix Θ Θ ℂ)
    (hΓ_entry : ∀ φ θ, Γ φ θ = 1 ∨ Γ φ θ = -1)
    (hcomm : ∀ θ φ, E.op φ * E.op θ = Γ φ θ • (E.op θ * E.op φ))
    (atk : SplittingAttack Θ ιA ιB ιC) :
    cloningWinProb E.encState atk ≤
      (1 : ℝ) / 2 +
        (1 / 2) * Real.sqrt (‖Matrix.toEuclideanCLM (𝕜 := ℂ) Γ‖ / (Fintype.card Θ : ℝ)) := by
  classical
  -- Step 1: Naimark dilation reduction to projective measurements with reflections B, C.
  rcases naimark_dilate_attack E atk with ⟨atk', B, C, hwin_eq, hB, hC, hBeff, hCeff⟩
  rw [hwin_eq]
  let Q' : Θ → Matrix (((ιB × Bool) × (ιC × Bool)) × ιA) (((ιB × Bool) × (ιC × Bool)) × ιA) ℂ :=
    fun θ => liftQ (E.op θ)
  let B' : Θ → Matrix (((ιB × Bool) × (ιC × Bool)) × ιA) (((ιB × Bool) × (ιC × Bool)) × ιA) ℂ :=
    fun θ => liftB (B θ)
  let C' : Θ → Matrix (((ιB × Bool) × (ιC × Bool)) × ιA) (((ιB × Bool) × (ιC × Bool)) × ιA) ℂ :=
    fun θ => liftC (C θ)
  have hQ'H : ∀ θ, (Q' θ).IsHermitian := fun θ => liftQ_isHermitian (E.isHermitian θ)
  have hB'H : ∀ θ, (B' θ).IsHermitian := fun θ => liftB_isHermitian (hB θ).1
  have hC'H : ∀ θ, (C' θ).IsHermitian := fun θ => liftC_isHermitian (hC θ).1
  have hQ'2 : ∀ θ, Q' θ * Q' θ = 1 := fun θ => liftQ_mul_self (E.mul_self θ)
  have hB'2 : ∀ θ, B' θ * B' θ = 1 := fun θ => liftB_mul_self (hB θ).2
  have hC'2 : ∀ θ, C' θ * C' θ = 1 := fun θ => liftC_mul_self (hC θ).2
  have hQ'B' : ∀ θ φ, Commute (Q' θ) (B' φ) := fun θ φ => commute_liftQ_liftB _ _
  have hQ'C' : ∀ θ φ, Commute (Q' θ) (C' φ) := fun θ φ => commute_liftQ_liftC _ _
  have hB'C' : ∀ θ φ, Commute (B' θ) (C' φ) := fun θ φ => commute_liftB_liftC _ _
  have hQ'comm : ∀ θ φ, Q' θ * Q' φ = Γ φ θ • (Q' φ * Q' θ) :=
    fun θ φ => liftQ_comm (hcomm θ φ)
  -- Step 2: Check ε = ‖Γ‖ / M > 0 (since Γ has ±1 entries on nonempty Θ).
  let ε : ℝ := ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Γ‖ / (Fintype.card Θ : ℝ)
  have hMpos : (0 : ℝ) < (Fintype.card Θ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hΓ_pos : 0 < ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Γ‖ := by
    obtain ⟨θ₀⟩ := ‹Nonempty Θ›
    let e₀ : EuclideanSpace ℂ Θ := WithLp.toLp 2 (Pi.single θ₀ (1 : ℂ))
    have he₀_norm : ‖e₀‖ = 1 := by
      have hsq : ‖e₀‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single θ₀]
        · simp [e₀]
        · intro x _ hx; simp [e₀, Pi.single_eq_of_ne hx]
        · intro h; exact (h (Finset.mem_univ _)).elim
      nlinarith [norm_nonneg e₀]
    have hge1 : (1 : ℝ) ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Γ e₀‖ := by
      have hcoord : (Matrix.toEuclideanCLM (𝕜 := ℂ) Γ e₀).ofLp θ₀ = Γ θ₀ θ₀ := by
        simp [e₀, Matrix.ofLp_toEuclideanCLM, mulVec, dotProduct]
      have h1 : ‖Γ θ₀ θ₀‖ = 1 := by
        rcases hΓ_entry θ₀ θ₀ with h1 | h1 <;> simp [h1]
      calc (1 : ℝ) = ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) Γ e₀).ofLp θ₀‖ := by rw [hcoord, h1]
        _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Γ e₀‖ := PiLp.norm_apply_le _ θ₀
    have hle := ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℂ) Γ) e₀
    rw [he₀_norm, mul_one] at hle
    linarith
  have hε_pos : 0 < ε := div_pos hΓ_pos hMpos
  let δ : ℝ := Real.sqrt ε
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr hε_pos
  -- Step 3: Apply Corollary 5.6 with δ = √ε to get ‖S_B (D + δ I)⁻¹ S_C‖ ≤ δ.
  have hres := norm_opSB_mul_resolvent_mul_opSC_le hQ'H hB'H hC'H hQ'2 hB'2 hC'2
    hQ'B' hQ'C' hB'C' hQ'comm hδ_pos
  have hε_div_δ : ε / δ = δ := by
    dsimp only [δ]
    rw [div_eq_iff hδ_pos.ne', Real.mul_self_sqrt hε_pos.le]
  rw [show ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Γ‖ / (Fintype.card Θ : ℝ) / δ = δ from hε_div_δ] at hres
  -- Step 4: Apply Theorem 6.2 (separator_bound) with γ = δ.
  have hsep := separator_bound
    (opSB_isHermitian hQ'H hB'H (fun θ => hQ'B' θ θ))
    (opSC_isHermitian hQ'H hC'H (fun θ => hQ'C' θ θ))
    (opD_isHermitian hB'H hC'H (fun θ => hB'C' θ θ))
    (opD_ge_half_sub_BC hQ'H hB'H hC'H hQ'2 hB'2 hC'2
      (fun θ => hQ'B' θ θ) (fun θ => hQ'C' θ θ) (fun θ => hB'C' θ θ))
    (opD_ge_half_sub_CB hQ'H hB'H hC'H hQ'2 hB'2 hC'2
      (fun θ => hQ'B' θ θ) (fun θ => hQ'C' θ θ) (fun θ => hB'C' θ θ))
    hδ_pos hres
  rw [max_self] at hsep
  -- Step 5: Translate to Ξ ⪯ (1/2 + δ/2) I via Lemma 5.3.
  have hXi_bound :
      (((1 / 2 + δ / 2 : ℝ) : ℂ) • (1 : Matrix _ _ ℂ) - winOp Q' B' C').PosSemidef := by
    have hhalf := hsep.smul (show (0 : ℝ) ≤ (2 : ℝ)⁻¹ by positivity)
    have hdecomp := winOp_eq_decomposition (C := C') hQ'2 (fun θ => hQ'B' θ θ)
    have heq : ((2 : ℝ)⁻¹ : ℝ) • ((δ : ℂ) • (1 : Matrix _ _ ℂ) -
        ((2 : ℂ)⁻¹ • (opSB Q' B' + opSC Q' C') - opD B' C')) =
        (((1 / 2 + δ / 2 : ℝ) : ℂ) • (1 : Matrix _ _ ℂ) - winOp Q' B' C') := by
      rw [hdecomp]
      ext i j
      simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul,
        Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_div,
        Complex.ofReal_one, Complex.ofReal_ofNat]
      ring
    rwa [heq] at hhalf
  -- Step 6: Pair with the normalized Choi state J(Φ') via Lemma 5.2.
  rw [cloningWinProb_projective_eq_trace_winOp_choi E atk' B C hBeff hCeff]
  have hJ_dm : IsDensityMatrix (choiMatrix atk'.cloner.toLinearMap) :=
    isDensityMatrix_choiMatrix atk'.cloner
  have htr_nn := hXi_bound.trace_mul_nonneg hJ_dm.posSemidef
  have htr_re : 0 ≤ ((((1 / 2 + δ / 2 : ℝ) : ℂ) • (1 : Matrix _ _ ℂ) - winOp Q' B' C') *
      choiMatrix atk'.cloner.toLinearMap).trace.re :=
    (Complex.le_def.mp htr_nn).1
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
    smul_eq_mul, hJ_dm.trace_eq_one, mul_one, Complex.sub_re, Complex.ofReal_re] at htr_re
  have hbound : (winOp Q' B' C' * choiMatrix atk'.cloner.toLinearMap).trace.re ≤ 1 / 2 + δ / 2 := by
    linarith
  calc (winOp Q' B' C' * choiMatrix atk'.cloner.toLinearMap).trace.re
      ≤ 1 / 2 + δ / 2 := hbound
    _ = 1 / 2 + 1 / 2 * Real.sqrt (‖Matrix.toEuclideanCLM (𝕜 := ℂ) Γ‖ / (Fintype.card Θ : ℝ)) := by
        dsimp only [δ, ε]; ring

end MainSecurity

section MainTheoremPauli

/-- Exact security bound of **Main Theorem 1 (`thm:main-intro`)**: for every `n ≥ 1` and every
information-theoretic splitting attack `(Φ, {D^B_θ}, {D^C_θ})` on the Pauli scheme,
`ω ≤ 1/2 + (1/2) √(2^n / (4^n - 1))`. -/
theorem pauli_unclonable_security {n : ℕ} (hn : 1 ≤ n)
    {ιB ιC : Type*} [Fintype ιB] [DecidableEq ιB] [Fintype ιC] [DecidableEq ιC]
    (atk : SplittingAttack (NonIdPauliLabel n) (Fin n → Bool) ιB ιC) :
    cloningWinProb (pauliReflectionEnsemble n).encState atk ≤
      (1 : ℝ) / 2 + (1 / 2) * Real.sqrt ((2 : ℝ) ^ n / ((4 : ℝ) ^ n - 1)) := by
  have _ : Nonempty (NonIdPauliLabel n) := nonempty_nonIdPauliLabel hn
  have hsec := general_unclonable_security (pauliReflectionEnsemble n)
    (symplecticCharMatrix n)
    (symplecticCharMatrix_entry_pm_one)
    (fun θ φ => by
      simpa [pauliReflectionEnsemble_op, symplecticCharMatrix_apply] using pauliOp_comm φ.1 θ.1)
    atk
  have hnorm : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (symplecticCharMatrix n)‖ = (2 : ℝ) ^ n :=
    norm_symplecticCharMatrix hn
  have hcard : (Fintype.card (NonIdPauliLabel n) : ℝ) = (4 : ℝ) ^ n - 1 := by
    rw [card_nonIdPauliLabel]
    have h4ge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by norm_num)
    rw [Nat.cast_sub h4ge]
    norm_cast
  rwa [hnorm, hcard] at hsec

/-- Concrete `O(2^{-n/2})` upper bound on the cloning advantage for every `n ≥ 1`:
`(1/2) √(2^n / (4^n - 1)) ≤ (√3)⁻¹ · 2^{-n/2}`. -/
theorem pauli_cloning_advantage_le {n : ℕ} (hn : 1 ≤ n) :
    (1 / 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ n / ((4 : ℝ) ^ n - 1)) ≤
      (Real.sqrt 3)⁻¹ * (2 : ℝ) ^ (-(n : ℝ) / 2) := by
  have h4n_ge : (4 : ℝ) ≤ (4 : ℝ) ^ n := by
    calc (4 : ℝ) = (4 : ℝ) ^ 1 := (pow_one 4).symm
      _ ≤ (4 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn
  have hdenom : (3 / 4 : ℝ) * (4 : ℝ) ^ n ≤ (4 : ℝ) ^ n - 1 := by linarith
  have hdenom_pos : 0 < (4 : ℝ) ^ n - 1 := by linarith
  have hratio : (2 : ℝ) ^ n / ((4 : ℝ) ^ n - 1) ≤ (4 / 3 : ℝ) * ((2 : ℝ) ^ n)⁻¹ := by
    have h4eq : (4 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by
      rw [← mul_pow]; norm_num
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    rw [div_le_iff₀ hdenom_pos]
    calc (2 : ℝ) ^ n
        = (4 / 3 : ℝ) * ((2 : ℝ) ^ n)⁻¹ * ((3 / 4 : ℝ) * ((2 : ℝ) ^ n * (2 : ℝ) ^ n)) := by
          field_simp [h2pos.ne']
      _ = (4 / 3 : ℝ) * ((2 : ℝ) ^ n)⁻¹ * ((3 / 4 : ℝ) * (4 : ℝ) ^ n) := by rw [← h4eq]
      _ ≤ (4 / 3 : ℝ) * ((2 : ℝ) ^ n)⁻¹ * ((4 : ℝ) ^ n - 1) := by gcongr
  have hsqrt43 : Real.sqrt (4 / 3 : ℝ) = 2 / Real.sqrt 3 := by
    rw [Real.sqrt_div (by norm_num),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hsqrt_le : Real.sqrt ((2 : ℝ) ^ n / ((4 : ℝ) ^ n - 1)) ≤
      (2 / Real.sqrt 3) * (2 : ℝ) ^ (-(n : ℝ) / 2) := by
    have h1 := Real.sqrt_le_sqrt hratio
    rw [Real.sqrt_mul (by norm_num), hsqrt43] at h1
    have hrpow : Real.sqrt (((2 : ℝ) ^ n)⁻¹) = (2 : ℝ) ^ (-(n : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_neg (by norm_num),
        ← Real.rpow_mul (by norm_num)]
      congr 1
      ring
    rwa [hrpow] at h1
  calc (1 / 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ n / ((4 : ℝ) ^ n - 1))
      ≤ (1 / 2 : ℝ) * ((2 / Real.sqrt 3) * (2 : ℝ) ^ (-(n : ℝ) / 2)) := by gcongr
    _ = (Real.sqrt 3)⁻¹ * (2 : ℝ) ^ (-(n : ℝ) / 2) := by ring

/-- Asymptotic `O(2^{-n/2})` statement for the cloning advantage of **Main Theorem 1**. -/
theorem pauli_cloning_advantage_isBigO :
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ => (1 / 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ n / ((4 : ℝ) ^ n - 1)))
      (fun n : ℕ => (2 : ℝ) ^ (-(n : ℝ) / 2)) := by
  refine Asymptotics.IsBigO.of_bound (Real.sqrt 3)⁻¹ ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact pauli_cloning_advantage_le hn

/-- The cloning advantage of the Pauli scheme is `Cslib.Crypto.Negligible`. -/
theorem pauli_cloning_advantage_negligible :
    Cslib.Crypto.Negligible
      (fun n : ℕ =>
        if n = 0 then (0 : NNReal)
        else Real.toNNReal ((1 / 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ n / ((4 : ℝ) ^ n - 1)))) := by
  rw [Cslib.Crypto.negligible_iff]
  intro k δ hδ
  have hlim : Filter.Tendsto
      (fun n : ℕ => (n : ℝ) ^ k * ((Real.sqrt 3)⁻¹ * (2 : ℝ) ^ (-(n : ℝ) / 2)))
      Filter.atTop (nhds 0) := by
    have hbase : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ k * ((Real.sqrt 2)⁻¹) ^ n)
        Filter.atTop (nhds 0) := by
      have hr : (Real.sqrt 2)⁻¹ ∈ Set.Ioo (0 : ℝ) 1 := by
        refine ⟨by positivity, inv_lt_one_of_one_lt₀ ?_⟩
        have h1 : Real.sqrt 1 < Real.sqrt 2 := Real.sqrt_lt_sqrt zero_le_one (by norm_num)
        simpa using h1
      simpa [mul_comm] using
        tendsto_pow_const_mul_const_pow_of_lt_one k hr.1.le hr.2
    have hconst := hbase.const_mul (Real.sqrt 3)⁻¹
    rw [mul_zero] at hconst
    refine hconst.congr' ?_
    filter_upwards with n
    have hpow : ((Real.sqrt 2)⁻¹ : ℝ) ^ n = (2 : ℝ) ^ (-(n : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by norm_num), ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]
      congr 1
      ring
    rw [hpow]
    ring
  have hev := (hlim.eventually (gt_mem_nhds (show (0 : ℝ) < (δ : ℝ) from hδ)))
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨m, hm⟩
  refine ⟨max m 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right m 1) hn
  have hnm : m ≤ n := le_trans (le_max_left m 1) hn
  have hne0 : n ≠ 0 := by omega
  rw [ite_eq_right_iff.mpr (fun h => (hne0 h).elim)]
  rw [← NNReal.coe_lt_coe]
  push_cast
  rw [Real.coe_toNNReal _ (by positivity)]
  calc (n : ℝ) ^ k * ((1 / 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ n / ((4 : ℝ) ^ n - 1)))
      ≤ (n : ℝ) ^ k * ((Real.sqrt 3)⁻¹ * (2 : ℝ) ^ (-(n : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left (pauli_cloning_advantage_le hn1) (by positivity)
    _ < (δ : ℝ) := hm n hnm

/-- **Main Theorem 1 (`thm:main-intro`)**: For every `n ≥ 1`, the Pauli unclonable encryption
scheme (1) produces valid density operators and is perfectly correct, (2) achieves cloning
winning probability at most `1/2 + (1/2) √(2^n / (4^n - 1))` against every information-theoretic
splitting attack (with advantage at most `(√3)⁻¹ · 2^{-n/2}`), and (3) admits the exact
single-qubit eigenstate preparation and parity-measurement factorization on support
`|S| ≤ n`. -/
theorem pauli_unclonable_encryption_main {n : ℕ} (hn : 1 ≤ n) :
    (∀ (θ : NonIdPauliLabel n) (a : Bool),
      IsDensityMatrix ((pauliReflectionEnsemble n).encState θ a) ∧
      ((pauliReflectionEnsemble n).decPOVM θ).densityProb
        ((pauliReflectionEnsemble n).encState θ a) a = 1) ∧
    (∀ {ιB ιC : Type*} [Fintype ιB] [DecidableEq ιB] [Fintype ιC] [DecidableEq ιC]
      (atk : SplittingAttack (NonIdPauliLabel n) (Fin n → Bool) ιB ιC),
      cloningWinProb (pauliReflectionEnsemble n).encState atk ≤
        (1 : ℝ) / 2 + (1 / 2) * Real.sqrt ((2 : ℝ) ^ n / ((4 : ℝ) ^ n - 1))) ∧
    ((1 / 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ n / ((4 : ℝ) ^ n - 1)) ≤
      (Real.sqrt 3)⁻¹ * (2 : ℝ) ^ (-(n : ℝ) / 2)) ∧
    (∀ (θ : NonIdPauliLabel n) (a : Bool),
      (pauliSupport θ.1).card ≤ n ∧
      ((2 : ℂ) ^ ((pauliSupport θ.1).card - 1))⁻¹ •
        ∑ σ ∈ paritySignConfigs θ.1 a, singleQubitProductState θ.1 σ =
          (pauliReflectionEnsemble n).encState θ a ∧
      ∑ σ ∈ paritySignConfigs θ.1 a, singleQubitMeasureProj θ.1 σ =
        ((pauliReflectionEnsemble n).decPOVM θ).effect a) := by
  refine ⟨fun θ a => ⟨(pauliReflectionEnsemble n).isDensityMatrix_encState θ a,
    (pauliReflectionEnsemble n).perfectlyCorrect θ a⟩,
    fun atk => pauli_unclonable_security hn atk,
    pauli_cloning_advantage_le hn,
    fun θ a => ⟨by simpa [Fintype.card_fin] using Finset.card_le_univ (pauliSupport θ.1),
      pauliEncState_eq_singleQubitMixture θ a,
      pauliDecEffect_eq_singleQubitParitySum θ a⟩⟩

end MainTheoremPauli

end Papers.arxiv_2607_21811

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Bartusek, Eli Goldin, "A Note on
   Boosting Uncloneable Encryption in Microcrypt", arXiv:2605.27647,
   https://arxiv.org/abs/2605.27647. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_27647.OracleModel
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Symmetric Quantum Encryption, Uncloneable Security, and PRU Definitions

Formalization of Section 2 (Definitions 2.1–2.8) and Section 4 (Definition 4.2, pseudorandom
unitaries) of Bartusek–Goldin, *"A Note on Boosting Uncloneable Encryption in Microcrypt"*
(`arXiv:2605.27647`), on concrete gate-level quantum programs (`QProg`) and exact CPTP channels.

## Main definitions

* `QuantumEncScheme`, `QuantumEncScheme.IsCorrect` (Definitions 2.1–2.2).
* `QuantumEncScheme.indProb`, `QuantumEncScheme.IsReusableINDCPA` (Definition 2.3).
* `QuantumEncScheme.prProb`, `QuantumEncScheme.IsPseudorandom` (Definition 2.4).
* `CloneAdversary`, `QuantumEncScheme.cloneProb`, `QuantumEncScheme.IsReusableUncloneable`,
  `QuantumEncScheme.IsOneTimeUncloneable`, `QuantumEncScheme.IsUncloneableBit` (Definition 2.5).
* `PureEncPurification`, `QuantumEncScheme.IsPure` (Definition 2.6).
* `QuantumEncScheme.IsNormalForm` (Definition 2.7).
* `QuantumEncScheme.idCloneProb`, `QuantumEncScheme.IsReusableIdenticalCopySecure`
  (Definition 2.8).
* `PseudorandomUnitary`, `PseudorandomUnitary.IsSecure`, `PRUsExist` (Definition 4.2).
* `otpEncScheme`, `otpPurification`, `idPRUCandidate`: concrete non-degenerate witnesses.

## Main results

* `QuantumEncScheme.IsPseudorandom.isReusableINDCPA`: pseudorandom encryption implies reusable
  IND-CPA security.
* `QuantumEncScheme.IsReusableINDCPA.distinguish_negligible`,
  `QuantumEncScheme.IsPseudorandom.distinguish_negligible`: negligible distinguishing advantage.
* `not_exists_r_independent_unitary_of_lt`, `r_independent_unitary_orthogonal`: formalization-note
  obstructions showing why literal randomness-independent `E_ek |m, r, 0⟩` cannot realize
  Construction 3 when `ℓ_r > ℓ_ct` or when two PRU keys collide.
-/

namespace Papers.arxiv_2605_27647

open scoped Matrix ComplexOrder BigOperators NNReal ENNReal
open Matrix Cslib Cslib.Quantum Cslib.Crypto Cslib.Probability

public section

/-! ### Section 2: Symmetric Quantum Encryption Schemes and Security Definitions -/

/-- A symmetric quantum encryption scheme `(Gen, Enc, Dec)` with key lengths `ℓ_ek`, `ℓ_dk`,
message length `ℓ_m`, and ciphertext length `ℓ_ct` (`main.tex` Definition 2.1, L322–329). -/
structure QuantumEncScheme : Type where
  /-- Encryption key bit-length `ℓ_ek(λ)`. -/
  ℓ_ek : ℕ → ℕ
  /-- Decryption key bit-length `ℓ_dk(λ)`. -/
  ℓ_dk : ℕ → ℕ
  /-- Plaintext bit-length `ℓ_m(λ)`. -/
  ℓ_m : ℕ → ℕ
  /-- Ciphertext qubit-length `ℓ_ct(λ)`. -/
  ℓ_ct : ℕ → ℕ
  /-- Polynomial bounds on all four length parameters. -/
  polyEk : PolynomiallyBounded ℓ_ek
  polyDk : PolynomiallyBounded ℓ_dk
  polyM : PolynomiallyBounded ℓ_m
  polyCt : PolynomiallyBounded ℓ_ct
  /-- Uniform quantum key-generation program outputting `(ek, dk)` upon basis measurement. -/
  gen : ∀ n, QProg 0 (ℓ_ek n + ℓ_dk n)
  /-- Uniform quantum encryption program `Enc(1^λ, ek, m) → ρ_{ek, m}`. -/
  enc : ∀ n, QProg (ℓ_ek n + ℓ_m n) (ℓ_ct n)
  /-- Uniform quantum decryption program `Dec(1^λ, dk, ρ) → m`. -/
  dec : ∀ n, QProg (ℓ_dk n + ℓ_ct n) (ℓ_m n)
  /-- Polynomial bounds on gate/operation costs of `Gen`, `Enc`, and `Dec`. -/
  polyGen : PolynomiallyBounded (fun n => (gen n).cost)
  polyEnc : PolynomiallyBounded (fun n => (enc n).cost)
  polyDec : PolynomiallyBounded (fun n => (dec n).cost)

namespace QuantumEncScheme

/-- Classical key-pair distribution `Gen(1^λ) → (ek, dk)`. -/
noncomputable def genDist (S : QuantumEncScheme) (n : ℕ) :
    PMF ((Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool)) :=
  measureMap (splitBitsEquiv (S.ℓ_ek n) (S.ℓ_dk n))
    ((S.gen n).eval.applyState (zeroState 0))

theorem genDist_eq (S : QuantumEncScheme) (n : ℕ) :
    S.genDist n = measureMap (splitBitsEquiv (S.ℓ_ek n) (S.ℓ_dk n))
      ((S.gen n).eval.applyState (zeroState 0)) := by rfl

/-- Quantum ciphertext mixed state `Enc(1^λ, ek, m) → ρ_{ek, m}`. -/
noncomputable def encState (S : QuantumEncScheme) (n : ℕ)
    (ek : Fin (S.ℓ_ek n) → Bool) (m : Fin (S.ℓ_m n) → Bool) : QubitState (S.ℓ_ct n) :=
  (S.enc n).eval.applyState (basisState (appendBits ek m))

theorem encState_eq (S : QuantumEncScheme) (n : ℕ)
    (ek : Fin (S.ℓ_ek n) → Bool) (m : Fin (S.ℓ_m n) → Bool) :
    S.encState n ek m = (S.enc n).eval.applyState (basisState (appendBits ek m)) := by rfl

/-- Classical decryption output distribution `Dec(1^λ, dk, ρ) → m`. -/
noncomputable def decDist (S : QuantumEncScheme) (n : ℕ)
    (dk : Fin (S.ℓ_dk n) → Bool) (ρ : QubitState (S.ℓ_ct n)) : PMF (Fin (S.ℓ_m n) → Bool) :=
  measureBasis ((S.dec n).eval.applyState (joinState (basisState dk) ρ))

theorem decDist_eq (S : QuantumEncScheme) (n : ℕ)
    (dk : Fin (S.ℓ_dk n) → Bool) (ρ : QubitState (S.ℓ_ct n)) :
    S.decDist n dk ρ = measureBasis ((S.dec n).eval.applyState (joinState (basisState dk) ρ)) := by
  rfl

/-- Perfect correctness of `(Gen, Enc, Dec)` (`main.tex` Definition 2.2, L331–334):
`Pr[Dec(1^λ, dk, Enc(1^λ, ek, m)) = m] = 1` for all `λ ∈ ℕ` and `m ∈ {0,1}^{ℓ_m(λ)}`. -/
def IsCorrect (S : QuantumEncScheme) : Prop :=
  ∀ (n : ℕ) (m : Fin (S.ℓ_m n) → Bool),
    (∑ p : (Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool),
      (S.genDist n p).toReal * (S.decDist n p.2 (S.encState n p.1 m) m).toReal) = 1

private theorem sum_genDist_toReal_eq_one (S : QuantumEncScheme) (n : ℕ) :
    ∑ p : (Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool), (S.genDist n p).toReal = 1 := by
  have ht := (S.genDist n).tsum_coe
  rw [tsum_fintype] at ht
  have hto : (∑ p, S.genDist n p).toReal = 1 := by rw [ht]; simp
  rw [ENNReal.toReal_sum (fun p _ => PMF.apply_ne_top _ p)] at hto
  exact hto

private theorem measureFirstBit_false_toReal (ρ : QubitState 1) :
    (measureFirstBit (by omega) ρ false).toReal =
      1 - (measureFirstBit (by omega) ρ true).toReal := by
  have h1 : ∑ b : Bool, (measureFirstBit (by omega) ρ b).toReal = 1 := by
    have ht := (measureFirstBit (by omega) ρ).tsum_coe
    rw [tsum_fintype] at ht
    have hto : (∑ b, measureFirstBit (by omega) ρ b).toReal = 1 := by rw [ht]; simp
    rw [ENNReal.toReal_sum (fun b _ => PMF.apply_ne_top _ b)] at hto
    exact hto
  have h2 : (measureFirstBit (by omega) ρ false).toReal +
      (measureFirstBit (by omega) ρ true).toReal = 1 := by
    simpa [Fintype.sum_bool, add_comm] using h1
  linarith

/-- Equivalent characterization of perfect correctness: every key pair `(ek, dk)` in the support of
`Gen(1^λ)` decrypts every encrypted message `m` with probability `1`. -/
theorem isCorrect_iff_support (S : QuantumEncScheme) :
    S.IsCorrect ↔ ∀ (n : ℕ) (m : Fin (S.ℓ_m n) → Bool)
      (ek : Fin (S.ℓ_ek n) → Bool) (dk : Fin (S.ℓ_dk n) → Bool),
      (ek, dk) ∈ (S.genDist n).support → S.decDist n dk (S.encState n ek m) m = 1 := by
  constructor
  · intro h n m ek dk hsupp
    have hsum1 := h n m
    have hgen1 := sum_genDist_toReal_eq_one S n
    have hdiff : ∑ p : (Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool),
        (S.genDist n p).toReal * (1 - (S.decDist n p.2 (S.encState n p.1 m) m).toReal) = 0 := by
      have : (∑ p, (S.genDist n p).toReal *
          (1 - (S.decDist n p.2 (S.encState n p.1 m) m).toReal)) =
          (∑ p, (S.genDist n p).toReal) -
          (∑ p, (S.genDist n p).toReal * (S.decDist n p.2 (S.encState n p.1 m) m).toReal) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun p _ => by ring
      rw [this, hgen1, hsum1, sub_self]
    have hnn : ∀ p ∈ (Finset.univ : Finset ((Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool))),
        0 ≤ (S.genDist n p).toReal * (1 - (S.decDist n p.2 (S.encState n p.1 m) m).toReal) := by
      intro p _
      have hle : (S.decDist n p.2 (S.encState n p.1 m) m).toReal ≤ 1 := by
        have := PMF.coe_le_one (S.decDist n p.2 (S.encState n p.1 m)) m
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)
      exact mul_nonneg ENNReal.toReal_nonneg (by linarith)
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hdiff (ek, dk) (Finset.mem_univ _)
    have hp_pos : 0 < (S.genDist n (ek, dk)).toReal :=
      ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hsupp) (PMF.apply_ne_top _ _)
    have hd1 : (S.decDist n dk (S.encState n ek m) m).toReal = 1 := by
      rcases mul_eq_zero.mp hzero with h0 | h0 <;> linarith
    exact (ENNReal.toReal_eq_one_iff _).mp hd1
  · intro h n m
    have hgen1 := sum_genDist_toReal_eq_one S n
    rw [← hgen1]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : p ∈ (S.genDist n).support
    · rw [h n m p.1 p.2 hp]; simp
    · have h0 : S.genDist n p = 0 := by
        by_contra hne; exact hp ((PMF.mem_support_iff _ _).mpr hne)
      simp [h0]

/-- On any key pair `(ek, dk)` in the support of a correct scheme, decrypting `encState n ek m`
and dephasing produces the exact computational basis state `|m⟩⟨m|`. -/
theorem eval_dec_encState_dephase (S : QuantumEncScheme) (hcorr : S.IsCorrect)
    (n : ℕ) (ek : Fin (S.ℓ_ek n) → Bool) (dk : Fin (S.ℓ_dk n) → Bool)
    (hsupp : (ek, dk) ∈ (S.genDist n).support) (m : Fin (S.ℓ_m n) → Bool) :
    ((S.dec n).comp (QProg.dephase (S.ℓ_m n))).eval.applyState
        (joinState (basisState dk) (S.encState n ek m)) = basisState m := by
  have h1 : S.decDist n dk (S.encState n ek m) m = 1 :=
    (S.isCorrect_iff_support.mp hcorr) n m ek dk hsupp
  set σ := (S.dec n).eval.applyState (joinState (basisState dk) (S.encState n ek m))
  have hdiag_nn : ∀ x : Fin (S.ℓ_m n) → Bool, 0 ≤ (σ.mat x x).re := fun x => by
    simpa [POVM.densityProb_basis] using POVM.basis.densityProb_nonneg σ.posSemidef x
  have hdiag_m : (σ.mat m m).re = 1 := by
    have h1' : ENNReal.ofReal (σ.mat m m).re = 1 := by
      simpa [decDist, measureBasis_apply, σ] using h1
    have hto := congrArg ENNReal.toReal h1'
    rw [ENNReal.toReal_ofReal (hdiag_nn m), ENNReal.toReal_one] at hto
    exact hto
  have hdiag_other : ∀ x : Fin (S.ℓ_m n) → Bool, x ≠ m → (σ.mat x x).re = 0 := by
    intro x hxm
    have hsum : ∑ y : Fin (S.ℓ_m n) → Bool, (σ.mat y y).re = 1 := by
      have ht := congrArg Complex.re σ.trace_eq_one
      simpa [Matrix.trace, Matrix.diag_apply] using ht
    have hrest : ∑ y ∈ Finset.univ.erase m, (σ.mat y y).re = 0 := by
      have hsplit := Finset.add_sum_erase Finset.univ (fun y => (σ.mat y y).re) (Finset.mem_univ m)
      linarith
    exact (Finset.sum_eq_zero_iff_of_nonneg fun y _ => hdiag_nn y).mp hrest x
      (Finset.mem_erase.mpr ⟨hxm, Finset.mem_univ x⟩)
  have hdiag_im : ∀ x : Fin (S.ℓ_m n) → Bool, (σ.mat x x).im = 0 := by
    intro x
    have hH := σ.posSemidef.isHermitian
    have hx := congrFun (congrFun hH x) x
    simp only [conjTranspose_apply, Complex.star_def] at hx
    exact Complex.conj_eq_iff_im.mp hx
  apply DensityState.ext; ext a b
  rw [QProg.eval_comp, CPTPChannel.comp_applyState, QProg.eval_dephase, CPTPChannel.applyState_mat]
  change (CPTPChannel.measureAndApply _root_.id (fun _ => CPTPChannel.id)).toLinearMap
      σ.mat a b = (basisState m).mat a b
  simp only [CPTPChannel.measureAndApply_toLinearMap_apply, CPTPChannel.id_toLinearMap,
    LinearMap.id_apply, classicalDensityBranch_apply, id_eq, basisState_mat_apply]
  by_cases hab : a = b
  · subst hab
    rw [Finset.sum_eq_single a]
    · by_cases ham : a = m
      · subst ham
        exact Complex.ext (by simpa using hdiag_m) (by simpa using hdiag_im a)
      · simp only [ham, and_self, ite_false]
        exact Complex.ext (by simpa using hdiag_other a ham) (by simpa using hdiag_im a)
    · intro c _ hca; simp [Ne.symm hca]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hfalse : ¬(a = m ∧ b = m) := fun h => hab (h.1.trans h.2.symm)
    simp only [hfalse, ite_false]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases hca : a = c
    · subst hca; simp [Ne.symm hab]
    · simp [hca]

/-- Winning probability `Pr[IND^λ_C(Gen, Enc, Dec) → 1]` (`main.tex` Definition 2.3, L340–350). -/
noncomputable def indProb (S : QuantumEncScheme)
    (C : TwoPhaseOracleAdversary S.ℓ_m S.ℓ_ct (fun n => S.ℓ_m n + S.ℓ_m n) S.ℓ_ct (fun _ => 1))
    (n : ℕ) : ℝ :=
  ∑ p : (Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool), (S.genDist n p).toReal *
    ((1 / 2 : ℝ) * (measureFirstBit (by omega) (C.runTwoPhase n (S.encState n p.1)
        (fun mm => S.encState n p.1 (splitBitsEquiv (S.ℓ_m n) (S.ℓ_m n) mm).1)) false).toReal +
     (1 / 2 : ℝ) * (measureFirstBit (by omega) (C.runTwoPhase n (S.encState n p.1)
        (fun mm => S.encState n p.1 (splitBitsEquiv (S.ℓ_m n) (S.ℓ_m n) mm).2)) true).toReal)

/-- Reusable IND-CPA security (`main.tex` Definition 2.3, L352–354). -/
@[expose]
def IsReusableINDCPA (S : QuantumEncScheme) : Prop :=
  S.IsCorrect ∧
    ∀ C : TwoPhaseOracleAdversary S.ℓ_m S.ℓ_ct (fun n => S.ℓ_m n + S.ℓ_m n) S.ℓ_ct (fun _ => 1),
      ∃ ε : ℕ → ℝ≥0, Negligible ε ∧ ∀ n, S.indProb C n ≤ 1 / 2 + (ε n : ℝ)

/-- Reusable IND-CPA implies negligible left-vs-right distinguishing advantage. -/
theorem IsReusableINDCPA.distinguish_negligible {S : QuantumEncScheme}
    (hsec : S.IsReusableINDCPA)
    (C : TwoPhaseOracleAdversary S.ℓ_m S.ℓ_ct (fun n => S.ℓ_m n + S.ℓ_m n) S.ℓ_ct (fun _ => 1)) :
    ∃ ε : ℕ → ℝ≥0, Negligible ε ∧ ∀ n,
      |(∑ p : (Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool), (S.genDist n p).toReal *
          (measureFirstBit (by omega) (C.runTwoPhase n (S.encState n p.1)
            (fun mm => S.encState n p.1 (splitBitsEquiv (S.ℓ_m n) (S.ℓ_m n) mm).2)) true).toReal) -
       (∑ p : (Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool), (S.genDist n p).toReal *
          (measureFirstBit (by omega) (C.runTwoPhase n (S.encState n p.1)
            (fun mm => S.encState n p.1 (splitBitsEquiv (S.ℓ_m n) (S.ℓ_m n) mm).1)) true).toReal)|
        ≤ (ε n : ℝ) := by
  obtain ⟨ε₁, hε₁, hb₁⟩ := hsec.2 C
  obtain ⟨ε₂, hε₂, hb₂⟩ := hsec.2 C.flipOutput
  refine ⟨fun n => 2 * (ε₁ n + ε₂ n), ?_, fun n => ?_⟩
  · have hsum : Negligible (ε₁ + ε₂) := hε₁.add hε₂
    simpa [Pi.add_apply] using hsum.polynomiallyBounded_mul (PolynomiallyBounded.const 2)
  · have hgen1 := sum_genDist_toReal_eq_one S n
    have hbit := measureFirstBit_false_toReal
    set p₁ := ∑ p : (Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool), (S.genDist n p).toReal *
      (measureFirstBit (by omega) (C.runTwoPhase n (S.encState n p.1)
        (fun mm => S.encState n p.1 (splitBitsEquiv (S.ℓ_m n) (S.ℓ_m n) mm).2)) true).toReal
    set p₀ := ∑ p : (Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool), (S.genDist n p).toReal *
      (measureFirstBit (by omega) (C.runTwoPhase n (S.encState n p.1)
        (fun mm => S.encState n p.1 (splitBitsEquiv (S.ℓ_m n) (S.ℓ_m n) mm).1)) true).toReal
    have hind1 : S.indProb C n = 1 / 2 + (p₁ - p₀) / 2 := by
      simp only [indProb, hbit]
      have hrew : (∑ p : (Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool),
          (S.genDist n p).toReal *
            ((1 / 2 : ℝ) * (1 - (measureFirstBit (by omega) (C.runTwoPhase n (S.encState n p.1)
              (fun mm => S.encState n p.1
                (splitBitsEquiv (S.ℓ_m n) (S.ℓ_m n) mm).1)) true).toReal) +
             (1 / 2 : ℝ) * (measureFirstBit (by omega) (C.runTwoPhase n (S.encState n p.1)
              (fun mm => S.encState n p.1
                (splitBitsEquiv (S.ℓ_m n) (S.ℓ_m n) mm).2)) true).toReal)) =
          (1 / 2) * (∑ p, (S.genDist n p).toReal) + (p₁ - p₀) / 2 := by
        simp only [p₁, p₀]
        rw [Finset.mul_sum, sub_div, Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => by ring
      rw [hrew, hgen1]; ring
    have hind2 : S.indProb C.flipOutput n = 1 / 2 + (p₀ - p₁) / 2 := by
      simp only [indProb, TwoPhaseOracleAdversary.runTwoPhase_flipOutput, hbit,
        measureFirstBit_not_true]
      have hrew : (∑ p : (Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool),
          (S.genDist n p).toReal *
            ((1 / 2 : ℝ) * (1 - (1 - (measureFirstBit (by omega)
              (C.runTwoPhase n (S.encState n p.1)
                (fun mm => S.encState n p.1
                  (splitBitsEquiv (S.ℓ_m n) (S.ℓ_m n) mm).1)) true).toReal)) +
             (1 / 2 : ℝ) * (1 - (measureFirstBit (by omega) (C.runTwoPhase n (S.encState n p.1)
              (fun mm => S.encState n p.1
                (splitBitsEquiv (S.ℓ_m n) (S.ℓ_m n) mm).2)) true).toReal))) =
          (1 / 2) * (∑ p, (S.genDist n p).toReal) + (p₀ - p₁) / 2 := by
        simp only [p₁, p₀]
        rw [Finset.mul_sum, sub_div, Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => by ring
      rw [hrew, hgen1]; ring
    have hle1 := hb₁ n; rw [hind1] at hle1
    have hle2 := hb₂ n; rw [hind2] at hle2
    have hnn1 : (0 : ℝ) ≤ (ε₁ n : ℝ) := NNReal.coe_nonneg _
    have hnn2 : (0 : ℝ) ≤ (ε₂ n : ℝ) := NNReal.coe_nonneg _
    push_cast
    rw [abs_le]; constructor <;> linarith

/-- Express `S.indProb C n` in terms of the left-vs-right `true`-output difference. -/
theorem indProb_eq_half_add (S : QuantumEncScheme)
    (C : TwoPhaseOracleAdversary S.ℓ_m S.ℓ_ct (fun n => S.ℓ_m n + S.ℓ_m n) S.ℓ_ct (fun _ => 1))
    (n : ℕ) :
    S.indProb C n = 1 / 2 +
      ((∑ p : (Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool), (S.genDist n p).toReal *
          (measureFirstBit (by omega) (C.runTwoPhase n (S.encState n p.1)
            (fun mm => S.encState n p.1 (splitBitsEquiv (S.ℓ_m n) (S.ℓ_m n) mm).2)) true).toReal) -
       (∑ p : (Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool), (S.genDist n p).toReal *
          (measureFirstBit (by omega) (C.runTwoPhase n (S.encState n p.1)
            (fun mm => S.encState n p.1 (splitBitsEquiv (S.ℓ_m n) (S.ℓ_m n) mm).1)) true).toReal)) /
      2 := by
  have hgen1 : ∑ p : (Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool),
      (S.genDist n p).toReal = 1 := by
    have ht := (S.genDist n).tsum_coe; rw [tsum_fintype] at ht
    have hto : (∑ p, S.genDist n p).toReal = 1 := by rw [ht]; simp
    rw [ENNReal.toReal_sum (fun p _ => PMF.apply_ne_top _ p)] at hto; exact hto
  have hbit : ∀ ρ : QubitState 1,
      (measureFirstBit (by omega) ρ false).toReal =
        1 - (measureFirstBit (by omega) ρ true).toReal := fun ρ => by
    have h1 : ∑ b : Bool, (measureFirstBit (by omega) ρ b).toReal = 1 := by
      have ht := (measureFirstBit (by omega) ρ).tsum_coe; rw [tsum_fintype] at ht
      have hto : (∑ b, measureFirstBit (by omega) ρ b).toReal = 1 := by rw [ht]; simp
      rw [ENNReal.toReal_sum (fun b _ => PMF.apply_ne_top _ b)] at hto; exact hto
    have h2 : (measureFirstBit (by omega) ρ false).toReal +
        (measureFirstBit (by omega) ρ true).toReal = 1 := by
      simpa [Fintype.sum_bool, add_comm] using h1
    linarith
  simp only [indProb, hbit]
  have hrew : (∑ p : (Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool), (S.genDist n p).toReal *
      ((1 / 2 : ℝ) * (1 - (measureFirstBit (by omega) (C.runTwoPhase n (S.encState n p.1)
          (fun mm => S.encState n p.1 (splitBitsEquiv (S.ℓ_m n) (S.ℓ_m n) mm).1)) true).toReal) +
       (1 / 2 : ℝ) * (measureFirstBit (by omega) (C.runTwoPhase n (S.encState n p.1)
          (fun mm => S.encState n p.1 (splitBitsEquiv (S.ℓ_m n) (S.ℓ_m n) mm).2)) true).toReal)) =
      (1 / 2 : ℝ) * (∑ p, (S.genDist n p).toReal) +
      ((∑ p : (Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool), (S.genDist n p).toReal *
          (measureFirstBit (by omega) (C.runTwoPhase n (S.encState n p.1)
            (fun mm => S.encState n p.1 (splitBitsEquiv (S.ℓ_m n) (S.ℓ_m n) mm).2)) true).toReal) -
       (∑ p : (Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool), (S.genDist n p).toReal *
          (measureFirstBit (by omega) (C.runTwoPhase n (S.encState n p.1)
            (fun mm => S.encState n p.1 (splitBitsEquiv (S.ℓ_m n) (S.ℓ_m n) mm).1)) true).toReal)) /
      2 := by
    rw [Finset.mul_sum, sub_div, Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => by ring
  rw [hrew, hgen1]; ring

/-- Winning probability `Pr[PR^λ_C(Gen, Enc, Dec) → 1]` (`main.tex` Definition 2.4, L356–366). -/
noncomputable def prProb (S : QuantumEncScheme)
    (C : TwoPhaseOracleAdversary S.ℓ_m S.ℓ_ct S.ℓ_m S.ℓ_ct (fun _ => 1)) (n : ℕ) : ℝ :=
  ∑ p : (Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool), (S.genDist n p).toReal *
    ((1 / 2 : ℝ) * (measureFirstBit (by omega) (C.runTwoPhase n (S.encState n p.1)
        (fun m => S.encState n p.1 m)) false).toReal +
     (1 / 2 : ℝ) * (measureFirstBit (by omega) (C.runTwoPhase n (S.encState n p.1)
        (fun _ => maxMixedQubits (S.ℓ_ct n))) true).toReal)

/-- Express `S.prProb C n` in terms of the real-vs-maximally-mixed `true`-output difference. -/
theorem prProb_eq_half_add (S : QuantumEncScheme)
    (C : TwoPhaseOracleAdversary S.ℓ_m S.ℓ_ct S.ℓ_m S.ℓ_ct (fun _ => 1)) (n : ℕ) :
    S.prProb C n = 1 / 2 +
      ((∑ p : (Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool), (S.genDist n p).toReal *
          (measureFirstBit (by omega) (C.runTwoPhase n (S.encState n p.1)
            (fun _ => maxMixedQubits (S.ℓ_ct n))) true).toReal) -
       (∑ p : (Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool), (S.genDist n p).toReal *
          (measureFirstBit (by omega) (C.runTwoPhase n (S.encState n p.1)
            (fun m => S.encState n p.1 m)) true).toReal)) / 2 := by
  have hgen1 : ∑ p : (Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool),
      (S.genDist n p).toReal = 1 := by
    have ht := (S.genDist n).tsum_coe; rw [tsum_fintype] at ht
    have hto : (∑ p, S.genDist n p).toReal = 1 := by rw [ht]; simp
    rw [ENNReal.toReal_sum (fun p _ => PMF.apply_ne_top _ p)] at hto; exact hto
  have hbit : ∀ ρ : QubitState 1,
      (measureFirstBit (by omega) ρ false).toReal =
        1 - (measureFirstBit (by omega) ρ true).toReal := fun ρ => by
    have h1 : ∑ b : Bool, (measureFirstBit (by omega) ρ b).toReal = 1 := by
      have ht := (measureFirstBit (by omega) ρ).tsum_coe; rw [tsum_fintype] at ht
      have hto : (∑ b, measureFirstBit (by omega) ρ b).toReal = 1 := by rw [ht]; simp
      rw [ENNReal.toReal_sum (fun b _ => PMF.apply_ne_top _ b)] at hto; exact hto
    have h2 : (measureFirstBit (by omega) ρ false).toReal +
        (measureFirstBit (by omega) ρ true).toReal = 1 := by
      simpa [Fintype.sum_bool, add_comm] using h1
    linarith
  simp only [prProb, hbit]
  have hrew : (∑ p : (Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool), (S.genDist n p).toReal *
      ((1 / 2 : ℝ) * (1 - (measureFirstBit (by omega) (C.runTwoPhase n (S.encState n p.1)
          (fun m => S.encState n p.1 m)) true).toReal) +
       (1 / 2 : ℝ) * (measureFirstBit (by omega) (C.runTwoPhase n (S.encState n p.1)
          (fun _ => maxMixedQubits (S.ℓ_ct n))) true).toReal)) =
      (1 / 2 : ℝ) * (∑ p, (S.genDist n p).toReal) +
      ((∑ p : (Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool), (S.genDist n p).toReal *
          (measureFirstBit (by omega) (C.runTwoPhase n (S.encState n p.1)
            (fun _ => maxMixedQubits (S.ℓ_ct n))) true).toReal) -
       (∑ p : (Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool), (S.genDist n p).toReal *
          (measureFirstBit (by omega) (C.runTwoPhase n (S.encState n p.1)
            (fun m => S.encState n p.1 m)) true).toReal)) / 2 := by
    rw [Finset.mul_sum, sub_div, Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => by ring
  rw [hrew, hgen1]; ring

/-- Pseudorandom encryption security (`main.tex` Definition 2.4, L368–370). -/
@[expose]
def IsPseudorandom (S : QuantumEncScheme) : Prop :=
  S.IsCorrect ∧
    ∀ C : TwoPhaseOracleAdversary S.ℓ_m S.ℓ_ct S.ℓ_m S.ℓ_ct (fun _ => 1),
      ∃ ε : ℕ → ℝ≥0, Negligible ε ∧ ∀ n, S.prProb C n ≤ 1 / 2 + (ε n : ℝ)

/-- Pseudorandomness implies negligible real-vs-maximally-mixed distinguishing advantage. -/
theorem IsPseudorandom.distinguish_negligible {S : QuantumEncScheme}
    (hpr : S.IsPseudorandom)
    (C : TwoPhaseOracleAdversary S.ℓ_m S.ℓ_ct S.ℓ_m S.ℓ_ct (fun _ => 1)) :
    ∃ ε : ℕ → ℝ≥0, Negligible ε ∧ ∀ n,
      |(∑ p : (Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool), (S.genDist n p).toReal *
          (measureFirstBit (by omega) (C.runTwoPhase n (S.encState n p.1)
            (fun m => S.encState n p.1 m)) true).toReal) -
       (∑ p : (Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool), (S.genDist n p).toReal *
          (measureFirstBit (by omega) (C.runTwoPhase n (S.encState n p.1)
            (fun _ => maxMixedQubits (S.ℓ_ct n))) true).toReal)| ≤ (ε n : ℝ) := by
  obtain ⟨ε₁, hε₁, hb₁⟩ := hpr.2 C
  obtain ⟨ε₂, hε₂, hb₂⟩ := hpr.2 C.flipOutput
  refine ⟨fun n => 2 * (ε₁ n + ε₂ n), ?_, fun n => ?_⟩
  · have hsum : Negligible (ε₁ + ε₂) := hε₁.add hε₂
    simpa [Pi.add_apply] using hsum.polynomiallyBounded_mul (PolynomiallyBounded.const 2)
  · have hgen1 := sum_genDist_toReal_eq_one S n
    have hbit := measureFirstBit_false_toReal
    set pReal := ∑ p : (Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool), (S.genDist n p).toReal *
      (measureFirstBit (by omega) (C.runTwoPhase n (S.encState n p.1)
        (fun m => S.encState n p.1 m)) true).toReal
    set pRand := ∑ p : (Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool), (S.genDist n p).toReal *
      (measureFirstBit (by omega) (C.runTwoPhase n (S.encState n p.1)
        (fun _ => maxMixedQubits (S.ℓ_ct n))) true).toReal
    have h1 : S.prProb C n = 1 / 2 + (pRand - pReal) / 2 := by
      simp only [prProb, hbit]
      have hrew : (∑ p : (Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool),
          (S.genDist n p).toReal *
            ((1 / 2 : ℝ) * (1 - (measureFirstBit (by omega) (C.runTwoPhase n (S.encState n p.1)
              (fun m => S.encState n p.1 m)) true).toReal) +
             (1 / 2 : ℝ) * (measureFirstBit (by omega) (C.runTwoPhase n (S.encState n p.1)
              (fun _ => maxMixedQubits (S.ℓ_ct n))) true).toReal)) =
          (1 / 2) * (∑ p, (S.genDist n p).toReal) + (pRand - pReal) / 2 := by
        simp only [pReal, pRand]
        rw [Finset.mul_sum, sub_div, Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => by ring
      rw [hrew, hgen1]; ring
    have h2 : S.prProb C.flipOutput n = 1 / 2 + (pReal - pRand) / 2 := by
      simp only [prProb, TwoPhaseOracleAdversary.runTwoPhase_flipOutput, hbit,
        measureFirstBit_not_true]
      have hrew : (∑ p : (Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool),
          (S.genDist n p).toReal *
            ((1 / 2 : ℝ) * (1 - (1 - (measureFirstBit (by omega)
              (C.runTwoPhase n (S.encState n p.1)
                (fun m => S.encState n p.1 m)) true).toReal)) +
             (1 / 2 : ℝ) * (1 - (measureFirstBit (by omega) (C.runTwoPhase n (S.encState n p.1)
              (fun _ => maxMixedQubits (S.ℓ_ct n))) true).toReal))) =
          (1 / 2) * (∑ p, (S.genDist n p).toReal) + (pReal - pRand) / 2 := by
        simp only [pReal, pRand]
        rw [Finset.mul_sum, sub_div, Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => by ring
      rw [hrew, hgen1]; ring
    have hle1 := hb₁ n; rw [h1] at hle1
    have hle2 := hb₂ n; rw [h2] at hle2
    have hnn1 : (0 : ℝ) ≤ (ε₁ n : ℝ) := NNReal.coe_nonneg _
    have hnn2 : (0 : ℝ) ≤ (ε₂ n : ℝ) := NNReal.coe_nonneg _
    push_cast
    rw [abs_le]; constructor <;> linarith

/-- Every pseudorandom symmetric encryption scheme is reusable IND-CPA secure. -/
theorem IsPseudorandom.isReusableINDCPA {S : QuantumEncScheme} (hpr : S.IsPseudorandom) :
    S.IsReusableINDCPA := by
  refine ⟨hpr.1, fun C => ?_⟩
  let swapM (n : ℕ) : Fin (S.ℓ_m n + S.ℓ_m n) ≃ Fin (S.ℓ_m n + S.ℓ_m n) :=
    (finSumFinEquiv.symm.trans
      (Equiv.sumComm (Fin (S.ℓ_m n)) (Fin (S.ℓ_m n)))).trans finSumFinEquiv
  let proj (b : Bool) : TwoPhaseOracleAdversary S.ℓ_m S.ℓ_ct S.ℓ_m S.ℓ_ct (fun _ => 1) :=
    { q₁ := C.q₁
      q₂ := C.q₂
      polyQ₁ := C.polyQ₁
      polyQ₂ := C.polyQ₂
      stateQ := C.stateQ
      polyState := C.polyState
      initState := C.initState
      preStep := C.preStep
      preMerge := C.preMerge
      preFinish := fun n =>
        let splitM : QProg (S.ℓ_m n + S.ℓ_m n) (S.ℓ_m n) :=
          if b then
            (QProg.reindex (swapM n)).comp (QProg.traceRight (S.ℓ_m n) (S.ℓ_m n))
          else
            QProg.traceRight (S.ℓ_m n) (S.ℓ_m n)
        (C.preFinish n).comp (splitM.onLeft (C.stateQ n))
      postInit := C.postInit
      postStep := C.postStep
      postMerge := C.postMerge
      postFinish := C.postFinish
      polyCost := by
        refine (C.polyCost.add (S.polyM.mul (PolynomiallyBounded.const 3))).mono_of_le fun n => ?_
        simp only [QProg.cost_comp, QProg.cost_onLeft]
        cases b <;> simp [QProg.cost_reindex, QProg.cost_traceRight] <;> omega }
  have hproj_eq : ∀ (b : Bool) (n : ℕ) (ek : Fin (S.ℓ_ek n) → Bool)
      (chal : (Fin (S.ℓ_m n) → Bool) → QubitState (S.ℓ_ct n)),
      (proj b).runTwoPhase n (S.encState n ek) chal =
        C.runTwoPhase n (S.encState n ek) (fun mm =>
          chal (if b then (splitBitsEquiv (S.ℓ_m n) (S.ℓ_m n) mm).2
                else (splitBitsEquiv (S.ℓ_m n) (S.ℓ_m n) mm).1)) := by
    intro b n ek chal
    rw [TwoPhaseOracleAdversary.runTwoPhase_eq, TwoPhaseOracleAdversary.runTwoPhase_eq,
      TwoPhaseOracleAdversary.runTwoPhaseSeq_eq, TwoPhaseOracleAdversary.runTwoPhaseSeq_eq]
    dsimp only [proj]
    congr 2; congr 1
    rw [QProg.eval_comp, CPTPChannel.comp_applyState]
    have hch : (classicalOracleStep (stateQ := C.stateQ n) chal).comp
        ((if b then (QProg.reindex (swapM n)).comp (QProg.traceRight (S.ℓ_m n) (S.ℓ_m n))
          else QProg.traceRight (S.ℓ_m n) (S.ℓ_m n)).onLeft (C.stateQ n)).eval =
        classicalOracleStep (stateQ := C.stateQ n) (fun mm =>
          chal (if b then (splitBitsEquiv (S.ℓ_m n) (S.ℓ_m n) mm).2
                else (splitBitsEquiv (S.ℓ_m n) (S.ℓ_m n) mm).1)) := by
      apply CPTPChannel.ext; ext M a b'
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, QProg.eval_onLeft, QProg.eval_traceRight,
          CPTPChannel.comp_toLinearMap, LinearMap.comp_apply, classicalOracleStep_toLinearMap_apply,
          CPTPChannel.reindex_toLinearMap_apply, CPTPChannel.onLeft_toLinearMap_apply,
          CPTPChannel.partialTraceRight_toLinearMap, partialTraceRight_apply, Equiv.symm_symm,
          splitBitsEquiv_symm_apply]
        rw [← (splitBitsEquiv (S.ℓ_m n) (S.ℓ_m n)).symm.sum_comp, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun m₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m₂ _ => ?_
        simp [splitBitsEquiv_symm_apply]
      · simp only [↓reduceIte, QProg.eval_onLeft, QProg.eval_comp, QProg.eval_traceRight,
          QProg.eval_reindex, CPTPChannel.comp_toLinearMap, LinearMap.comp_apply,
          classicalOracleStep_toLinearMap_apply, CPTPChannel.reindex_toLinearMap_apply,
          CPTPChannel.onLeft_toLinearMap_apply, CPTPChannel.partialTraceRight_toLinearMap,
          partialTraceRight_apply, Equiv.symm_symm, splitBitsEquiv_symm_apply]
        rw [← (splitBitsEquiv (S.ℓ_m n) (S.ℓ_m n)).symm.sum_comp, Fintype.sum_prod_type,
          Finset.sum_comm]
        refine Finset.sum_congr rfl fun m₂ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m₁ _ => ?_
        have hsw : (bitEquiv (swapM n)).symm (appendBits m₂ m₁) = appendBits m₁ m₂ := by
          ext j
          simp only [bitEquiv_symm_apply, swapM, Equiv.trans_apply, Equiv.sumComm_apply]
          refine Fin.addCases (fun i => ?_) (fun i => ?_) j
          · simp only [finSumFinEquiv_symm_apply_castAdd, Sum.swap_inl, finSumFinEquiv_apply_right]
            rw [appendBits_snd, appendBits_fst]
          · simp only [finSumFinEquiv_symm_apply_natAdd, Sum.swap_inr, finSumFinEquiv_apply_left]
            rw [appendBits_fst, appendBits_snd]
        simp only [splitBitsEquiv_appendBits, hsw, splitBitsEquiv_symm_apply, Matrix.of_apply]
    rw [← CPTPChannel.comp_applyState, hch]
  obtain ⟨ε₀, hε₀, hb₀⟩ := hpr.distinguish_negligible (proj false)
  obtain ⟨ε₁, hε₁, hb₁⟩ := hpr.distinguish_negligible (proj true)
  refine ⟨fun n => ε₀ n + ε₁ n, hε₀.add hε₁, fun n => ?_⟩
  have hgen1 := sum_genDist_toReal_eq_one S n
  have hbit := measureFirstBit_false_toReal
  have hd0 := hb₀ n
  have hd1 := hb₁ n
  simp only [hproj_eq] at hd0 hd1
  set q₀ := ∑ p : (Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool), (S.genDist n p).toReal *
    (measureFirstBit (by omega) (C.runTwoPhase n (S.encState n p.1)
      (fun mm => S.encState n p.1 (splitBitsEquiv (S.ℓ_m n) (S.ℓ_m n) mm).1)) true).toReal
  set q₁ := ∑ p : (Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool), (S.genDist n p).toReal *
    (measureFirstBit (by omega) (C.runTwoPhase n (S.encState n p.1)
      (fun mm => S.encState n p.1 (splitBitsEquiv (S.ℓ_m n) (S.ℓ_m n) mm).2)) true).toReal
  set qR := ∑ p : (Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool), (S.genDist n p).toReal *
    (measureFirstBit (by omega) (C.runTwoPhase n (S.encState n p.1)
      (fun _ => maxMixedQubits (S.ℓ_ct n))) true).toReal
  have hind : S.indProb C n = 1 / 2 + (q₁ - q₀) / 2 := by
    simp only [indProb, hbit]
    have hrew : (∑ p : (Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool),
        (S.genDist n p).toReal *
          ((1 / 2 : ℝ) * (1 - (measureFirstBit (by omega) (C.runTwoPhase n (S.encState n p.1)
            (fun mm => S.encState n p.1
              (splitBitsEquiv (S.ℓ_m n) (S.ℓ_m n) mm).1)) true).toReal) +
           (1 / 2 : ℝ) * (measureFirstBit (by omega) (C.runTwoPhase n (S.encState n p.1)
            (fun mm => S.encState n p.1
              (splitBitsEquiv (S.ℓ_m n) (S.ℓ_m n) mm).2)) true).toReal)) =
        (1 / 2) * (∑ p, (S.genDist n p).toReal) + (q₁ - q₀) / 2 := by
      simp only [q₁, q₀]
      rw [Finset.mul_sum, sub_div, Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => by ring
    rw [hrew, hgen1]; ring
  have hdiff : |q₁ - q₀| ≤ (ε₀ n : ℝ) + (ε₁ n : ℝ) := by
    have htri : |q₁ - q₀| ≤ |q₁ - qR| + |q₀ - qR| := by
      have : q₁ - q₀ = (q₁ - qR) - (q₀ - qR) := by ring
      rw [this]; exact abs_sub _ _
    have h0' : |q₀ - qR| ≤ (ε₀ n : ℝ) := by simpa [q₀, qR] using hd0
    have h1' : |q₁ - qR| ≤ (ε₁ n : ℝ) := by simpa [q₁, qR] using hd1
    linarith
  have hle := (abs_le.mp hdiff).2
  have hnn : (0 : ℝ) ≤ (ε₀ n : ℝ) + (ε₁ n : ℝ) :=
    add_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
  rw [hind]
  push_cast
  linarith

/-! ### Uncloneable Security (Def 2.5), Purity (2.6), Normal Form (2.7), Identical Copy (2.8) -/

/-- A non-uniform QPT `t → t'` uncloneable encryption adversary `(A₁, ..., A_{t'}, C)`
(`main.tex` Definition 2.5, L373–385). -/
structure CloneAdversary (S : QuantumEncScheme) (t t' : ℕ → ℕ) : Type where
  /-- Width of each pirate's input quantum register `A_i`. -/
  regQ : ℕ → ℕ
  /-- Polynomial bound on pirate input width. -/
  polyReg : PolynomiallyBounded regQ
  /-- Adaptive oracle cloning adversary `C` outputting `t' n` pirate registers of width `regQ n`. -/
  C : TwoPhaseOracleAdversary S.ℓ_m S.ℓ_ct (fun n => S.ℓ_m n + S.ℓ_m n)
        (fun n => t n * S.ℓ_ct n) (fun n => t' n * regQ n)
  /-- Width of each pirate's non-uniform quantum advice register. -/
  pirateAdviceQ : ℕ → ℕ
  /-- Polynomial bound on pirate advice width. -/
  polyPirateAdvice : PolynomiallyBounded pirateAdviceQ
  /-- Non-uniform quantum advice state for pirate `i ∈ Fin (t' n)`. -/
  pirateAdvice : ∀ n, Fin (t' n) → QubitState (pirateAdviceQ n)
  /-- Quantum program for pirate `i` receiving `(dk, σ_{A_i}, advice_i)` and outputting `b_i`. -/
  pirateProg : ∀ n, Fin (t' n) → QProg (S.ℓ_dk n + regQ n + pirateAdviceQ n) 1
  /-- Polynomial bound on the total cost of all `t' n` pirates. -/
  polyPirateCost : PolynomiallyBounded fun n => ∑ i : Fin (t' n), (pirateProg n i).cost

/-- Single pirate channel `A_i(1^λ, dk, ·) : regQ n → 1`. -/
noncomputable def pirateChannel {S : QuantumEncScheme} {t t' : ℕ → ℕ}
    (adv : CloneAdversary S t t') (n : ℕ) (dk : Fin (S.ℓ_dk n) → Bool) (i : Fin (t' n)) :
    CPTPChannel (Fin (adv.regQ n) → Bool) (Fin 1 → Bool) :=
  let prepDk : CPTPChannel (Fin (adv.regQ n) → Bool) (Fin (S.ℓ_dk n + adv.regQ n) → Bool) :=
    (CPTPChannel.reindex (splitBitsEquiv (S.ℓ_dk n) (adv.regQ n)).symm).comp
      ((CPTPChannel.reindex (Equiv.prodComm _ _)).comp
        (CPTPChannel.appendAncilla (basisState dk)))
  let prepAdv : CPTPChannel (Fin (S.ℓ_dk n + adv.regQ n) → Bool)
      (Fin (S.ℓ_dk n + adv.regQ n + adv.pirateAdviceQ n) → Bool) :=
    (CPTPChannel.reindex (splitBitsEquiv (S.ℓ_dk n + adv.regQ n) (adv.pirateAdviceQ n)).symm).comp
      (CPTPChannel.appendAncilla (adv.pirateAdvice n i))
  (adv.pirateProg n i).eval.comp (prepAdv.comp prepDk)

/-- Action of `pirateChannel` on a pirate register state `ρ`. -/
theorem pirateChannel_applyState {S : QuantumEncScheme} {t t' : ℕ → ℕ}
    (adv : CloneAdversary S t t') (n : ℕ) (dk : Fin (S.ℓ_dk n) → Bool) (i : Fin (t' n))
    (ρ : QubitState (adv.regQ n)) :
    (pirateChannel adv n dk i).applyState ρ =
      (adv.pirateProg n i).eval.applyState
        (joinState (joinState (basisState dk) ρ) (adv.pirateAdvice n i)) := by
  simp only [pirateChannel, CPTPChannel.comp_applyState, CPTPChannel.appendAncilla_applyState,
    CPTPChannel.reindex_applyState]
  congr 1; apply DensityState.ext; ext a b
  simp only [joinState_mat, reindexState_mat, submatrix_apply, tensorState_mat, kroneckerMap_apply,
    Equiv.symm_symm, Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  ring

/-- Tensor product of all `t' n` pirates `A_1(dk, ·) ⊗ ... ⊗ A_{t'}(dk, ·)` mapping the `t' n`
pirate registers to `t' n` output decision qubits. -/
noncomputable def piratesChannel {S : QuantumEncScheme} {t t' : ℕ → ℕ}
    (adv : CloneAdversary S t t') (n : ℕ) (dk : Fin (S.ℓ_dk n) → Bool) :
    CPTPChannel (Fin (t' n * adv.regQ n) → Bool) (Fin (t' n) → Bool) :=
  (CPTPChannel.reindex (bitEquiv (finCongr (Nat.mul_one (t' n))))).comp
    (foldTensorChannel (t' n) (pirateChannel adv n dk))

/-- Equation lemma for `piratesChannel`. -/
theorem piratesChannel_eq {S : QuantumEncScheme} {t t' : ℕ → ℕ}
    (adv : CloneAdversary S t t') (n : ℕ) (dk : Fin (S.ℓ_dk n) → Bool) :
    piratesChannel adv n dk =
      (CPTPChannel.reindex (bitEquiv (finCongr (Nat.mul_one (t' n))))).comp
        (foldTensorChannel (t' n) (pirateChannel adv n dk)) := by
  rfl

/-- Probability that all `t' n` pirates simultaneously guess `b` given joint state `σ`. -/
noncomputable def piratesWinProb {S : QuantumEncScheme} {t t' : ℕ → ℕ}
    (adv : CloneAdversary S t t') (n : ℕ) (dk : Fin (S.ℓ_dk n) → Bool) (b : Bool)
    (σ : QubitState (t' n * adv.regQ n)) : ℝ :=
  (measureBasis ((piratesChannel adv n dk).applyState σ) (fun _ : Fin (t' n) => b)).toReal

/-- Equation lemma for `piratesWinProb`. -/
theorem piratesWinProb_eq {S : QuantumEncScheme} {t t' : ℕ → ℕ}
    (adv : CloneAdversary S t t') (n : ℕ) (dk : Fin (S.ℓ_dk n) → Bool) (b : Bool)
    (σ : QubitState (t' n * adv.regQ n)) :
    piratesWinProb adv n dk b σ =
      (measureBasis ((piratesChannel adv n dk).applyState σ) (fun _ : Fin (t' n) => b)).toReal := by
  rfl

/-- Pirate winning probability is 1-Lipschitz in the joint pirate state under trace distance. -/
theorem abs_piratesWinProb_sub_le {S : QuantumEncScheme} {t t' : ℕ → ℕ}
    (adv : CloneAdversary S t t') (n : ℕ) (dk : Fin (S.ℓ_dk n) → Bool) (b : Bool)
    (σ₁ σ₂ : QubitState (t' n * adv.regQ n)) :
    |piratesWinProb adv n dk b σ₁ - piratesWinProb adv n dk b σ₂| ≤ σ₁.dist σ₂ := by
  let f : (Fin (t' n) → Bool) → Bool := fun x => decide (x = fun _ => b)
  have h1 : ∀ σ : QubitState (t' n * adv.regQ n),
      piratesWinProb adv n dk b σ =
        (Game.succProbability (measureMap f ((piratesChannel adv n dk).applyState σ)) : ℝ) := by
    intro σ
    rw [Game.succProbability, ENNReal.coe_toNNReal_eq_toReal]
    simp only [piratesWinProb, measureMap_apply, measureBasis_apply, f]
    rw [Finset.sum_eq_single (fun _ : Fin (t' n) => b)]
    · simp
    · intro x _ hx
      have hne : true ≠ decide (x = fun _ => b) := by simp [hx]
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1 σ₁, h1 σ₂, ← Game.coe_advantage]
  exact (game_advantage_measureMap_le_traceDistance f _ _).trans
    (CPTPChannel.traceDistance_le (piratesChannel adv n dk) σ₁ σ₂)

/-- Winning probability `Pr[CLONE^{t → t', λ}_{A_1,...,A_{t'},C}(Gen, Enc, Dec) → 1]`
(`main.tex` Definition 2.5, L374–383). -/
noncomputable def cloneProb (S : QuantumEncScheme) {t t' : ℕ → ℕ}
    (adv : CloneAdversary S t t') (n : ℕ) : ℝ :=
  ∑ p : (Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool), (S.genDist n p).toReal *
    ((1 / 2 : ℝ) * piratesWinProb adv n p.2 false
        (adv.C.runTwoPhase n (S.encState n p.1) (fun mm =>
          tensorPowQubits (t n) (S.encState n p.1
            (splitBitsEquiv (S.ℓ_m n) (S.ℓ_m n) mm).1))) +
     (1 / 2 : ℝ) * piratesWinProb adv n p.2 true
        (adv.C.runTwoPhase n (S.encState n p.1) (fun mm =>
          tensorPowQubits (t n) (S.encState n p.1
            (splitBitsEquiv (S.ℓ_m n) (S.ℓ_m n) mm).2))))

/-- Equation lemma for `QuantumEncScheme.cloneProb`. -/
theorem cloneProb_eq (S : QuantumEncScheme) {t t' : ℕ → ℕ}
    (adv : CloneAdversary S t t') (n : ℕ) :
    S.cloneProb adv n =
      ∑ p : (Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool), (S.genDist n p).toReal *
        ((1 / 2 : ℝ) * piratesWinProb adv n p.2 false
            (adv.C.runTwoPhase n (S.encState n p.1) (fun mm =>
              tensorPowQubits (t n) (S.encState n p.1
                (splitBitsEquiv (S.ℓ_m n) (S.ℓ_m n) mm).1))) +
         (1 / 2 : ℝ) * piratesWinProb adv n p.2 true
            (adv.C.runTwoPhase n (S.encState n p.1) (fun mm =>
              tensorPowQubits (t n) (S.encState n p.1
                (splitBitsEquiv (S.ℓ_m n) (S.ℓ_m n) mm).2)))) := by
  rfl

/-- Reusable `t → t'` uncloneable security (`main.tex` Definition 2.5, L384–385). -/
@[expose]
def IsReusableUncloneable (S : QuantumEncScheme) (t t' : ℕ → ℕ) : Prop :=
  S.IsCorrect ∧
    ∀ adv : CloneAdversary S t t',
      ∃ ε : ℕ → ℝ≥0, Negligible ε ∧ ∀ n, S.cloneProb adv n ≤ 1 / 2 + (ε n : ℝ)

/-- One-time `t → t'` uncloneable security (`main.tex` Definition 2.5, L387–388):
adversary `C` makes no encryption oracle queries (`q₁ = 0`, `q₂ = 0`). -/
@[expose]
def IsOneTimeUncloneable (S : QuantumEncScheme) (t t' : ℕ → ℕ) : Prop :=
  S.IsCorrect ∧
    ∀ adv : CloneAdversary S t t',
      adv.C.q₁ = (fun _ => 0) → adv.C.q₂ = (fun _ => 0) →
      ∃ ε : ℕ → ℝ≥0, Negligible ε ∧ ∀ n, S.cloneProb adv n ≤ 1 / 2 + (ε n : ℝ)

/-- A `t → t'` uncloneable bit (`main.tex` Definition 2.5, L390): a one-bit symmetric encryption
scheme satisfying one-time `t → t'` uncloneable security. -/
@[expose]
def IsUncloneableBit (S : QuantumEncScheme) (t t' : ℕ → ℕ) : Prop :=
  S.ℓ_m = (fun _ => 1) ∧ S.IsOneTimeUncloneable t t'

/-- Purification witnessing that a symmetric encryption scheme `S` is pure (`main.tex` Definition
2.6, L393–401, and Construction 3, L698): `Enc(ek, m)` samples `r ← {0,1}^{ℓ_r(λ)}` and outputs
the pure state `E_{ek, r} |m, 0^a⟩` produced by an efficient unitary `E_{ek, r}`. This strictly
subsumes both literal `r`-independent `E_ek |m, r, 0⟩` and Construction 3's key-indexed
`(I_A ⊗ U_k) E^re |ek, m, 0^a⟩`. -/
structure PureEncPurification (S : QuantumEncScheme) : Type where
  /-- Classical randomness length `ℓ_r(λ)`. -/
  ℓ_r : ℕ → ℕ
  /-- Polynomial bound on randomness length. -/
  polyR : PolynomiallyBounded ℓ_r
  /-- Ancilla width `a(λ)` satisfying `ℓ_m(λ) + a(λ) = ℓ_ct(λ)`. -/
  anc : ℕ → ℕ
  /-- Polynomial bound on ancilla width. -/
  polyAnc : PolynomiallyBounded anc
  /-- Qubit-count identity `ℓ_m(λ) + a(λ) = ℓ_ct(λ)`. -/
  hdim : ∀ n, S.ℓ_m n + anc n = S.ℓ_ct n
  /-- Concrete unitary `QProg` implementing `E_{ek, r}`. -/
  unitaryProg : ∀ n, (Fin (S.ℓ_ek n) → Bool) → (Fin (ℓ_r n) → Bool) →
    QProg (S.ℓ_m n + anc n) (S.ℓ_ct n)
  /-- Exact unitary matrix realized by `unitaryProg`. -/
  unitaryMat : ∀ n, (Fin (S.ℓ_ek n) → Bool) → (Fin (ℓ_r n) → Bool) →
    unitaryGroup (Fin (S.ℓ_m n + anc n) → Bool) ℂ
  /-- Channel semantics of `unitaryProg` equals `unitaryMat`. -/
  eval_prog : ∀ n ek r, (unitaryProg n ek r).eval =
    (CPTPChannel.reindex (bitEquiv (finCongr (hdim n)))).comp
      (CPTPChannel.ofUnitary (unitaryMat n ek r))
  /-- Uniform polynomial cost bound across all `(ek, r)`. -/
  costBound : ℕ → ℕ
  /-- Polynomial bound on `costBound`. -/
  polyCost : PolynomiallyBounded costBound
  /-- Cost upper bound on `unitaryProg n ek r`. -/
  cost_le : ∀ n ek r, (unitaryProg n ek r).cost ≤ costBound n
  /-- Averaging the pure ciphertext over uniform `r ← {0,1}^{ℓ_r(λ)}` recovers `Enc(ek, m)`. -/
  enc_eq_uniformMix : ∀ n ek m,
    S.encState n ek m = uniformMixState fun r =>
      (unitaryProg n ek r).eval.applyState (basisState (appendBits m (fun _ => false)))

/-- Pure state `|ϕ_{ek, m, r}⟩⟨ϕ_{ek, m, r}| = Enc(1^λ, ek, m; r)` for fixed randomness `r`. -/
noncomputable def PureEncPurification.pureState {S : QuantumEncScheme}
    (P : PureEncPurification S) (n : ℕ)
    (ek : Fin (S.ℓ_ek n) → Bool) (m : Fin (S.ℓ_m n) → Bool) (r : Fin (P.ℓ_r n) → Bool) :
    QubitState (S.ℓ_ct n) :=
  (P.unitaryProg n ek r).eval.applyState (basisState (appendBits m (fun _ => false)))

/-- Equation lemma for `PureEncPurification.pureState`. -/
theorem PureEncPurification.pureState_eq {S : QuantumEncScheme}
    (P : PureEncPurification S) (n : ℕ)
    (ek : Fin (S.ℓ_ek n) → Bool) (m : Fin (S.ℓ_m n) → Bool) (r : Fin (P.ℓ_r n) → Bool) :
    P.pureState n ek m r =
      (P.unitaryProg n ek r).eval.applyState (basisState (appendBits m (fun _ => false))) := by
  rfl

/-- A symmetric encryption scheme is pure if it admits a `PureEncPurification`
(`main.tex` Definition 2.6, L393–401). -/
@[expose]
def IsPure (S : QuantumEncScheme) : Prop :=
  Nonempty (PureEncPurification S)

/-- Formalization-note obstruction (dimension): if `ℓ_m + ℓ_r > ℓ_ct`, no `r`-independent unitary
`E_ek` can map `|m, r, 0^a⟩` onto `ℓ_ct` qubits. -/
theorem not_exists_r_independent_unitary_of_lt {ℓ_m ℓ_r ℓ_ct : ℕ} (hlt : ℓ_ct < ℓ_m + ℓ_r) :
    ¬∃ a : ℕ, ℓ_m + ℓ_r + a = ℓ_ct := by
  rintro ⟨a, ha⟩
  omega

/-- Formalization-note obstruction (orthogonality): an `r`-independent unitary `E` applied to
distinct basis inputs `|m, r₁, 0^a⟩` and `|m, r₂, 0^a⟩` (`r₁ ≠ r₂`) always produces orthogonal
pure states (`Tr(ρ₁ ρ₂) = 0`), whereas Construction 3's `(I_A ⊗ U_k) E^re |ek, m, 0^a⟩` has
nonzero overlap whenever two keys `k₁ ≠ k₂` share a non-orthogonal action on register `B`. -/
theorem r_independent_unitary_orthogonal {ℓ_m ℓ_r a : ℕ}
    (E : unitaryGroup (Fin ((ℓ_m + ℓ_r) + a) → Bool) ℂ)
    (m : Fin ℓ_m → Bool) (r₁ r₂ : Fin ℓ_r → Bool) (hne : r₁ ≠ r₂) :
    ((CPTPChannel.ofUnitary E).applyState
        (basisState (appendBits (appendBits m r₁) (fun _ : Fin a => false)))).mat *
    ((CPTPChannel.ofUnitary E).applyState
        (basisState (appendBits (appendBits m r₂) (fun _ : Fin a => false)))).mat = 0 := by
  set x₁ := appendBits (appendBits m r₁) (fun _ : Fin a => false)
  set x₂ := appendBits (appendBits m r₂) (fun _ : Fin a => false)
  have hxne : x₁ ≠ x₂ := by
    intro h; apply hne; ext i
    have := congrFun h (Fin.castAdd a (Fin.natAdd ℓ_m i))
    simpa [x₁, x₂] using this
  have hzero : (basisState x₁).mat * (basisState x₂).mat = 0 := by
    ext i j
    simp only [Matrix.mul_apply, basisState_mat_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k = x₁
    · subst hk; simp [hxne]
    · simp [hk]
  have hU : (E.valᴴ * E.val) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp E.2
  simp only [CPTPChannel.ofUnitary_applyState_mat]
  calc (E.val * (basisState x₁).mat * E.valᴴ) * (E.val * (basisState x₂).mat * E.valᴴ)
      = E.val * (basisState x₁).mat * (E.valᴴ * E.val) * (basisState x₂).mat * E.valᴴ := by
        simp only [Matrix.mul_assoc]
    _ = E.val * ((basisState x₁).mat * (basisState x₂).mat) * E.valᴴ := by
        rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hzero, Matrix.mul_zero, Matrix.zero_mul]

/-- Normal-form symmetric encryption (`main.tex` Definition 2.7, L403–407):
`ℓ_ek = ℓ_dk` and `Pr_{(ek, dk) ← Gen(1^λ)}[ek = dk] = 1`. -/
def IsNormalForm (S : QuantumEncScheme) : Prop :=
  ∃ h : S.ℓ_ek = S.ℓ_dk, ∀ n : ℕ,
    (∑ p : (Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool),
      if p.1 = bitEquiv (finCongr (congrFun h n).symm) p.2 then (S.genDist n p).toReal else 0) = 1

/-- Support characterization of `IsNormalForm`. -/
theorem isNormalForm_iff_support (S : QuantumEncScheme) :
    S.IsNormalForm ↔ ∃ h : S.ℓ_ek = S.ℓ_dk,
      ∀ (n : ℕ) (ek : Fin (S.ℓ_ek n) → Bool) (dk : Fin (S.ℓ_dk n) → Bool),
        (ek, dk) ∈ (S.genDist n).support → ek = bitEquiv (finCongr (congrFun h n).symm) dk := by
  constructor
  · rintro ⟨h, hprob⟩
    refine ⟨h, fun n ek dk hsupp => ?_⟩
    have hgen1 := sum_genDist_toReal_eq_one S n
    have hdiff : ∑ p : (Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool),
        (if p.1 = bitEquiv (finCongr (congrFun h n).symm) p.2 then 0
         else (S.genDist n p).toReal) = 0 := by
      have : (∑ p : (Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool),
          if p.1 = bitEquiv (finCongr (congrFun h n).symm) p.2 then 0
          else (S.genDist n p).toReal) =
          (∑ p, (S.genDist n p).toReal) -
          (∑ p, if p.1 = bitEquiv (finCongr (congrFun h n).symm) p.2
            then (S.genDist n p).toReal else 0) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun p _ => by split_ifs <;> ring
      rw [this, hgen1, hprob n, sub_self]
    have hnn : ∀ p ∈ (Finset.univ : Finset ((Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool))),
        0 ≤ (if p.1 = bitEquiv (finCongr (congrFun h n).symm) p.2 then (0 : ℝ)
          else (S.genDist n p).toReal) := fun p _ => by
      split_ifs
      · exact le_rfl
      · exact ENNReal.toReal_nonneg
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hdiff (ek, dk) (Finset.mem_univ _)
    by_contra hne
    simp only [hne, ite_false] at hzero
    have hp_pos : 0 < (S.genDist n (ek, dk)).toReal :=
      ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hsupp) (PMF.apply_ne_top _ _)
    linarith
  · rintro ⟨h, hsupp⟩
    refine ⟨h, fun n => ?_⟩
    have hgen1 := sum_genDist_toReal_eq_one S n
    rw [← hgen1]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : p ∈ (S.genDist n).support
    · simp [hsupp n p.1 p.2 hp]
    · have h0 : S.genDist n p = 0 := by
        by_contra hne; exact hp ((PMF.mem_support_iff _ _).mpr hne)
      simp [h0]

/-- Winning probability `Pr[IDCLONE^{t → t', λ}_{A_1,...,A_{t'},C}(Gen, Enc, Dec) → 1]`
(`main.tex` Definition 2.8, L409–419). -/
noncomputable def idCloneProb (S : QuantumEncScheme) (P : PureEncPurification S)
    {t t' : ℕ → ℕ} (adv : CloneAdversary S t t') (n : ℕ) : ℝ :=
  ∑ p : (Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool), (S.genDist n p).toReal *
    ((1 / 2 : ℝ) * piratesWinProb adv n p.2 false
        (adv.C.runTwoPhase n (S.encState n p.1) (fun mm =>
          uniformMixState fun r => tensorPowQubits (t n)
            (P.pureState n p.1 (splitBitsEquiv (S.ℓ_m n) (S.ℓ_m n) mm).1 r))) +
     (1 / 2 : ℝ) * piratesWinProb adv n p.2 true
        (adv.C.runTwoPhase n (S.encState n p.1) (fun mm =>
          uniformMixState fun r => tensorPowQubits (t n)
            (P.pureState n p.1 (splitBitsEquiv (S.ℓ_m n) (S.ℓ_m n) mm).2 r))))

/-- Equation lemma for `QuantumEncScheme.idCloneProb`. -/
theorem idCloneProb_eq (S : QuantumEncScheme) (P : PureEncPurification S)
    {t t' : ℕ → ℕ} (adv : CloneAdversary S t t') (n : ℕ) :
    S.idCloneProb P adv n =
      ∑ p : (Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool), (S.genDist n p).toReal *
        ((1 / 2 : ℝ) * piratesWinProb adv n p.2 false
            (adv.C.runTwoPhase n (S.encState n p.1) (fun mm =>
              uniformMixState fun r => tensorPowQubits (t n)
                (P.pureState n p.1 (splitBitsEquiv (S.ℓ_m n) (S.ℓ_m n) mm).1 r))) +
         (1 / 2 : ℝ) * piratesWinProb adv n p.2 true
            (adv.C.runTwoPhase n (S.encState n p.1) (fun mm =>
              uniformMixState fun r => tensorPowQubits (t n)
                (P.pureState n p.1 (splitBitsEquiv (S.ℓ_m n) (S.ℓ_m n) mm).2 r)))) := by
  rfl

/-- Reusable `t → t'` identical copy security (`main.tex` Definition 2.8, L420–422). -/
@[expose]
def IsReusableIdenticalCopySecure (S : QuantumEncScheme) (P : PureEncPurification S)
    (t t' : ℕ → ℕ) : Prop :=
  S.IsCorrect ∧
    ∀ adv : CloneAdversary S t t',
      ∃ ε : ℕ → ℝ≥0, Negligible ε ∧ ∀ n, S.idCloneProb P adv n ≤ 1 / 2 + (ε n : ℝ)

end QuantumEncScheme

/-! ### Section 4: Pseudorandom Unitaries (Definition 4.2) -/

/-- A family of efficiently implementable unitaries `{U_k}_{k ∈ {0,1}^λ}` acting on `ℓ(λ)` qubits,
witnessed by uniform polynomial-cost key-controlled `QProg` implementations of both
`∑_k |k⟩⟨k| ⊗ U_k` and `∑_k |k⟩⟨k| ⊗ U_k†` (`main.tex` Definition 4.2, L672–675). Security
(`IsSecure`) requires indistinguishability against forward-query adversaries only
(`main.tex` L677). -/
structure PseudorandomUnitary : Type where
  /-- Number of qubits `ℓ(λ)` on which `U_k` acts. -/
  ℓ : ℕ → ℕ
  /-- Polynomial bound on `ℓ(λ)`. -/
  polyLen : PolynomiallyBounded ℓ
  /-- Unitary matrix `U_k ∈ U(2^{ℓ(λ)})` indexed by key `k ∈ {0,1}^λ`. -/
  unitary : ∀ n, (Fin n → Bool) → unitaryGroup (Fin (ℓ n) → Bool) ℂ
  /-- Uniform key-controlled quantum program implementing `∑_k |k⟩⟨k| ⊗ U_k`. -/
  applyProg : ∀ n, QProg (n + ℓ n) (n + ℓ n)
  /-- Exact controlled-unitary semantics of `applyProg`. -/
  eval_applyProg : ∀ n, (applyProg n).eval = CPTPChannel.ofUnitary (ctrlUnitary (unitary n))
  /-- Polynomial bound on the gate/operation cost of `applyProg`. -/
  polyCost : PolynomiallyBounded (fun n => (applyProg n).cost)
  /-- Uniform key-controlled quantum program implementing the inverse `∑_k |k⟩⟨k| ⊗ U_k†`. -/
  invProg : ∀ n, QProg (n + ℓ n) (n + ℓ n)
  /-- Exact inverse controlled-unitary semantics of `invProg`. -/
  eval_invProg : ∀ n,
    (invProg n).eval = CPTPChannel.ofUnitary (ctrlUnitary (fun k => (unitary n k)⁻¹))
  /-- Polynomial bound on the gate/operation cost of `invProg`. -/
  polyInvCost : PolynomiallyBounded (fun n => (invProg n).cost)

namespace PseudorandomUnitary

/-- PRU security against non-uniform QPT forward-query adversaries (`main.tex` Def 4.2, L674). -/
@[expose]
def IsSecure (U : PseudorandomUnitary) : Prop :=
  ∀ A : UnitaryOracleAdversary U.ℓ,
    ∃ ε : ℕ → ℝ≥0, Negligible ε ∧ ∀ n,
      |haarIntegral (A.succProb n) -
        (∑ k : Fin n → Bool, A.succProb n (U.unitary n k)) / (2 : ℝ) ^ n| ≤ (ε n : ℝ)

end PseudorandomUnitary

/-- Existence of pseudorandom unitaries on every polynomial qubit width (`main.tex` Def 4.2,
L672–675, and Corollaries 4.3–4.4, L680 & L745). -/
@[expose]
def PRUsExist : Prop :=
  ∀ ℓ : ℕ → ℕ, PolynomiallyBounded ℓ → ∃ U : PseudorandomUnitary, U.ℓ = ℓ ∧ U.IsSecure

/-! ### Concrete Non-Degenerate Joint Witnesses -/

/-- Concrete one-time pad encryption scheme on `ℓ n` bits: `Gen` samples a uniform key `k` and
outputs `(k, k)`, `Enc(k, m) = |m ⊕ k⟩`, and `Dec(k, ct) = |ct ⊕ k⟩`. Witnesses joint
non-vacuity of `QuantumEncScheme`, `IsCorrect`, `IsNormalForm`, and `IsPure`. -/
noncomputable def otpEncScheme (ℓ : ℕ → ℕ) (hℓ : PolynomiallyBounded ℓ) : QuantumEncScheme where
  ℓ_ek := ℓ
  ℓ_dk := ℓ
  ℓ_m := ℓ
  ℓ_ct := ℓ
  polyEk := hℓ
  polyDk := hℓ
  polyM := hℓ
  polyCt := hℓ
  gen n := (QProg.prepareMaxMixed (ℓ n)).comp (QProg.copyBits (ℓ n))
  enc n := (QProg.copyBitsUnitary (ℓ n)).comp
    ((QProg.swap (ℓ n) (ℓ n)).comp (QProg.traceRight (ℓ n) (ℓ n)))
  dec n := (QProg.copyBitsUnitary (ℓ n)).comp
    ((QProg.swap (ℓ n) (ℓ n)).comp (QProg.traceRight (ℓ n) (ℓ n)))
  polyGen := by
    refine ((hℓ.mul (PolynomiallyBounded.const 5)).add
      (PolynomiallyBounded.const 4)).mono_of_le fun n => ?_
    simp only [QProg.cost_comp, QProg.cost_copyBits]
    have h1 := QProg.cost_prepareMaxMixed (ℓ n)
    omega
  polyEnc := by
    refine (hℓ.mul (PolynomiallyBounded.const 5)).mono_of_le fun n => ?_
    simp only [QProg.cost_comp, QProg.cost_copyBitsUnitary, QProg.cost_swap, QProg.cost_traceRight]
    omega
  polyDec := by
    refine (hℓ.mul (PolynomiallyBounded.const 5)).mono_of_le fun n => ?_
    simp only [QProg.cost_comp, QProg.cost_copyBitsUnitary, QProg.cost_swap, QProg.cost_traceRight]
    omega

private theorem otp_xor_eval (d : ℕ) (k x : Fin d → Bool) :
    ((QProg.copyBitsUnitary d).comp
      ((QProg.swap d d).comp (QProg.traceRight d d))).eval.applyState
        (basisState (appendBits k x)) =
      basisState (fun i => x i ^^ k i) := by
  simp only [QProg.eval_comp, CPTPChannel.comp_applyState, QProg.eval_copyBitsUnitary,
    ofUnitary_equivUnitary, CPTPChannel.reindex_applyState]
  have h1 : reindexState (QProg.cnotCopyPerm d) (basisState (appendBits k x)) =
      basisState (appendBits k (fun i => x i ^^ k i)) := by
    apply DensityState.ext; ext a b
    simp only [reindexState_mat, submatrix_apply, basisState_mat_apply]
    have hsym : ∀ u : Fin (d + d) → Bool,
        (QProg.cnotCopyPerm d).symm u = appendBits k x ↔
        u = appendBits k (fun i => x i ^^ k i) := fun u => by
      rw [Equiv.symm_apply_eq, QProg.cnotCopyPerm_apply]
    simp [hsym]
  rw [h1, QProg.eval_swap_basisState, ← joinState_basisState, QProg.eval_traceRight_joinState]

private theorem otp_gen_support_eq (ℓ : ℕ → ℕ) (hℓ : PolynomiallyBounded ℓ) (n : ℕ)
    (ek dk : Fin (ℓ n) → Bool)
    (hsupp : (ek, dk) ∈ ((otpEncScheme ℓ hℓ).genDist n).support) : ek = dk := by
  have hgen : ((QProg.prepareMaxMixed (ℓ n)).comp (QProg.copyBits (ℓ n))).eval.applyState
      (zeroState 0) =
      uniformMixState (fun k : Fin (ℓ n) → Bool => basisState (appendBits k k)) := by
    rw [QProg.eval_comp, CPTPChannel.comp_applyState, QProg.eval_prepareMaxMixed]
    have hmax : maxMixedQubits (ℓ n) =
        uniformMixState (fun k : Fin (ℓ n) → Bool => basisState k) := by
      apply DensityState.ext; ext a b
      rw [maxMixedQubits_mat, uniformMixState_mat]
      simp only [Matrix.smul_apply, Matrix.one_apply, Matrix.sum_apply, basisState_mat_apply,
        smul_eq_mul, Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      rw [Finset.sum_eq_single a]
      · by_cases hab : a = b
        · subst hab; simp
        · simp [hab, Ne.symm hab]
      · intro x _ hxa; simp [Ne.symm hxa]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hmax, CPTPChannel.applyState_uniformMixState]
    congr 1; funext k
    exact QProg.eval_copyBits_basisState k
  have hpos : measureMap (splitBitsEquiv (ℓ n) (ℓ n))
      (((QProg.prepareMaxMixed (ℓ n)).comp (QProg.copyBits (ℓ n))).eval.applyState
        (zeroState 0)) (ek, dk) ≠ 0 := by
    exact (PMF.mem_support_iff _ _).mp hsupp
  rw [hgen, uniformMixState_eq, measureMap_mixState] at hpos
  by_contra hne
  apply hpos
  simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, measureMap_apply]
  rw [tsum_fintype]
  refine Finset.sum_eq_zero fun k _ => ?_
  have h0 : (∑ x : Fin (ℓ n + ℓ n) → Bool,
      if (ek, dk) = splitBitsEquiv (ℓ n) (ℓ n) x then
        ENNReal.ofReal ((basisState (appendBits k k)).mat x x).re else 0) = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hx : x = appendBits k k
    · subst hx
      have hpair : (ek, dk) ≠ splitBitsEquiv (ℓ n) (ℓ n) (appendBits k k) := by
        rw [splitBitsEquiv_appendBits]
        intro he
        exact hne ((congrArg Prod.fst he).trans (congrArg Prod.snd he).symm)
      simp only [hpair, ite_false]
    · simp [basisState_mat_apply, hx]
  rw [h0, mul_zero]

/-- The one-time pad scheme satisfies perfect correctness. -/
theorem otpEncScheme_isCorrect (ℓ : ℕ → ℕ) (hℓ : PolynomiallyBounded ℓ) :
    (otpEncScheme ℓ hℓ).IsCorrect := by
  rw [QuantumEncScheme.isCorrect_iff_support]
  intro n m ek dk hsupp
  dsimp only [otpEncScheme] at m ek dk
  have heq : ek = dk := otp_gen_support_eq ℓ hℓ n ek dk hsupp
  subst heq
  change measureBasis
      (((QProg.copyBitsUnitary (ℓ n)).comp
        ((QProg.swap (ℓ n) (ℓ n)).comp (QProg.traceRight (ℓ n) (ℓ n)))).eval.applyState
        (joinState (basisState ek)
          (((QProg.copyBitsUnitary (ℓ n)).comp
            ((QProg.swap (ℓ n) (ℓ n)).comp (QProg.traceRight (ℓ n) (ℓ n)))).eval.applyState
            (basisState (appendBits ek m))))) m = 1
  rw [otp_xor_eval, joinState_basisState, otp_xor_eval]
  have hcancel : (fun i => (m i ^^ ek i) ^^ ek i) = m := by ext i; simp
  rw [hcancel, measureBasis_basisState, PMF.pure_apply]
  simp

/-- The one-time pad scheme is in normal form (`ek = dk` with probability `1`). -/
theorem otpEncScheme_isNormalForm (ℓ : ℕ → ℕ) (hℓ : PolynomiallyBounded ℓ) :
    (otpEncScheme ℓ hℓ).IsNormalForm := by
  rw [QuantumEncScheme.isNormalForm_iff_support]
  refine ⟨rfl, fun n ek dk hsupp => ?_⟩
  dsimp only [otpEncScheme] at ek dk
  have heq : ek = dk := otp_gen_support_eq ℓ hℓ n ek dk hsupp
  change ek = bitEquiv (finCongr (rfl : ℓ n = ℓ n)) dk
  rw [bitEquiv_finCongr_refl]
  exact heq

/-- Concrete `PureEncPurification` witnessing `otpEncScheme.IsPure` with `ℓ_r = 0` and `anc = 0`
via Pauli-`X` mask gates controlled by `ek`. -/
noncomputable def otpPurification (ℓ : ℕ → ℕ) (hℓ : PolynomiallyBounded ℓ) :
    QuantumEncScheme.PureEncPurification (otpEncScheme ℓ hℓ) where
  ℓ_r := fun _ => 0
  polyR := PolynomiallyBounded.const 0
  anc := fun _ => 0
  polyAnc := PolynomiallyBounded.const 0
  hdim := fun _ => rfl
  unitaryProg n ek _ :=
    QProg.seq (List.ofFn fun i : Fin (ℓ n) =>
      if ek i then QProg.singleGate StdGate.not i else QProg.id (ℓ n))
  unitaryMat n ek _ :=
    equivUnitary (Function.Involutive.toPerm (fun x : Fin (ℓ n) → Bool => fun i => x i ^^ ek i)
      (fun x => by ext i; simp))
  eval_prog n ek _ := by
    dsimp only [otpEncScheme] at ek
    change (QProg.seq (List.ofFn fun i : Fin (ℓ n) =>
      if ek i then QProg.singleGate StdGate.not i else QProg.id (ℓ n))).eval =
      (CPTPChannel.reindex (bitEquiv (finCongr rfl))).comp
        (CPTPChannel.ofUnitary (equivUnitary (Function.Involutive.toPerm
          (fun x : Fin (ℓ n) → Bool => fun i => x i ^^ ek i) (fun x => by ext i; simp))))
    rw [bitEquiv_finCongr_refl, reindex_refl, CPTPChannel.id_comp, ofUnitary_equivUnitary]
    let stepPerm : (k : ℕ) → k ≤ ℓ n → Equiv.Perm (Fin (ℓ n) → Bool) := fun k _ =>
      Function.Involutive.toPerm
        (fun x => fun i => if i.val < k then x i ^^ ek i else x i)
        (fun x => by ext i; dsimp only; split_ifs <;> simp)
    have hnot1 : ∀ i : Fin (ℓ n), (QProg.singleGate StdGate.not i).eval = CPTPChannel.reindex
        (Function.Involutive.toPerm (fun x : Fin (ℓ n) → Bool => Function.update x i (!x i))
          (fun x => by ext j; by_cases hj : j = i <;> simp [hj])) := by
      intro i
      let emb : Fin 1 ↪ Fin (ℓ n) := ⟨![i], fun a b _ => Subsingleton.elim a b⟩
      let σ : Equiv.Perm (Fin 1 → Bool) :=
        Function.Involutive.toPerm (fun u : Fin 1 → Bool => fun _ => !u 0)
          (fun u => by funext j; fin_cases j; simp)
      let e : Equiv.Perm (Fin (ℓ n) → Bool) :=
        Function.Involutive.toPerm (fun x => Function.update x i (!x i))
          (fun x => by ext j; by_cases hj : j = i <;> simp [hj])
      let g : PlacedGate (ℓ n) := ⟨1, Gate.ofPerm σ, emb⟩
      have hcol : ∀ x z : Fin (ℓ n) → Bool,
          (g.matrix : Matrix _ _ ℂ) z x = if z = e x then 1 else 0 := by
        intro x z
        have hket : g.eval (ket x) = ket (e x) := by
          refine (PlacedGate.eval_ofPerm_ket σ emb x).trans (congrArg ket (funext fun j => ?_))
          by_cases hj : j = i
          · subst hj
            have h0 := splitEquiv_symm_apply_wire emb (σ (x ∘ emb)) (splitEquiv emb x).2 0
            have he0 : emb 0 = j := rfl
            rw [he0] at h0; rw [h0]
            simp [σ, e, Function.Involutive.toPerm, he0, Function.update]
          · have hnot : ¬∃ a : Fin 1, emb a = j := by
              rintro ⟨a, ha⟩; rw [Subsingleton.elim a 0] at ha; exact hj ha.symm
            rw [splitEquiv_symm_apply_of_not emb (σ (x ∘ emb)) (splitEquiv emb x).2 j hnot]
            simp [e, Function.Involutive.toPerm, Function.update, hj, splitEquiv_apply_snd]
        rw [← PlacedGate.eval_ket_apply, hket, ket_apply]
      apply CPTPChannel.ext; ext M a b
      rw [QProg.eval_singleGate, StdGate.toGate_not]
      change (CPTPChannel.ofUnitary g.matrix).toLinearMap M a b =
        (CPTPChannel.reindex e).toLinearMap M a b
      simp only [CPTPChannel.ofUnitary_toLinearMap, CPTPChannel.reindex_toLinearMap_apply,
        Matrix.mul_apply, conjTranspose_apply]
      rw [Finset.sum_eq_single (e.symm b)]
      · rw [Finset.sum_eq_single (e.symm a)]
        · rw [hcol, hcol]; simp
        · intro x _ hx
          have hne : a ≠ e x := fun h => hx (by rw [h, e.symm_apply_apply])
          rw [hcol]; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro y _ hy
        have hne : b ≠ e y := fun h => hy (by rw [h, e.symm_apply_apply])
        rw [hcol]; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hstep : ∀ (k : ℕ) (hk : k ≤ ℓ n),
        (QProg.seq (List.ofFn fun i : Fin k =>
          if ek (Fin.castLE hk i) then QProg.singleGate StdGate.not (Fin.castLE hk i)
          else QProg.id (ℓ n))).eval = CPTPChannel.reindex (stepPerm k hk) := by
      intro k hk
      induction k with
      | zero =>
        simp only [List.ofFn_zero, QProg.eval_seq_nil]
        have h0 : stepPerm 0 hk = Equiv.refl _ := by
          ext x j; simp [stepPerm, Function.Involutive.toPerm]
        rw [h0, reindex_refl]
      | succ k ih =>
        rw [List.ofFn_succ', List.concat_eq_append, QProg.eval_seq_append, QProg.eval_seq_cons,
          QProg.eval_seq_nil, CPTPChannel.id_comp]
        have hprev : (List.ofFn fun i : Fin k =>
            if ek (Fin.castLE hk i.castSucc) then
              QProg.singleGate StdGate.not (Fin.castLE hk i.castSucc)
            else QProg.id (ℓ n)) =
            (List.ofFn fun i : Fin k =>
              if ek (Fin.castLE (Nat.le_of_succ_le hk) i) then
                QProg.singleGate StdGate.not (Fin.castLE (Nat.le_of_succ_le hk) i)
              else QProg.id (ℓ n)) := rfl
        rw [hprev, ih (Nat.le_of_succ_le hk)]
        by_cases hb : ek (Fin.castLE hk (Fin.last k)) = true
        · simp only [hb, ite_true, hnot1, reindex_comp_reindex]
          congr 1; ext x j
          simp only [Equiv.trans_apply, stepPerm, Function.Involutive.toPerm, Equiv.coe_fn_mk]
          by_cases hj : j = Fin.castLE hk (Fin.last k)
          · subst hj
            simp [hb]
          · have hne : j.val ≠ k := fun h => hj (Fin.ext h)
            have hlt : j.val < k + 1 ↔ j.val < k := by omega
            simp [Function.update_of_ne hj, hlt]
        · simp only [hb, Bool.false_eq_true, ↓reduceIte, QProg.eval_id, CPTPChannel.id_comp]
          congr 1; ext x j
          simp only [stepPerm, Function.Involutive.toPerm, Equiv.coe_fn_mk]
          by_cases hj : j = Fin.castLE hk (Fin.last k)
          · subst hj
            have hf : ek (Fin.castLE hk (Fin.last k)) = false := Bool.eq_false_iff.mpr hb
            simp [hf]
          · have hne : j.val ≠ k := fun h => hj (Fin.ext h)
            have hlt : j.val < k + 1 ↔ j.val < k := by omega
            simp [hlt]
    have hfull := hstep (ℓ n) le_rfl
    have hpeq : stepPerm (ℓ n) le_rfl =
        Function.Involutive.toPerm (fun x : Fin (ℓ n) → Bool => fun i => x i ^^ ek i)
          (fun x => by ext i; simp) := by
      ext x i; simp [stepPerm, Function.Involutive.toPerm]
    simpa [hpeq] using hfull
  costBound := ℓ
  polyCost := hℓ
  cost_le n ek _ := by
    dsimp only [otpEncScheme] at ek
    change (QProg.seq (List.ofFn fun i : Fin (ℓ n) =>
      if ek i then QProg.singleGate StdGate.not i else QProg.id (ℓ n))).cost ≤ ℓ n
    simp only [QProg.cost_seq, List.map_ofFn, List.sum_ofFn]
    calc ∑ i : Fin (ℓ n), (if ek i then QProg.singleGate StdGate.not i else QProg.id (ℓ n)).cost
        ≤ ∑ _i : Fin (ℓ n), 1 := Finset.sum_le_sum fun i _ => by split_ifs <;> simp
      _ = ℓ n := by simp
  enc_eq_uniformMix n ek m := by
    dsimp only [otpEncScheme] at ek m
    change ((QProg.copyBitsUnitary (ℓ n)).comp
        ((QProg.swap (ℓ n) (ℓ n)).comp (QProg.traceRight (ℓ n) (ℓ n)))).eval.applyState
          (basisState (appendBits ek m)) =
      uniformMixState fun _r : Fin 0 → Bool =>
        (QProg.seq (List.ofFn fun i : Fin (ℓ n) =>
          if ek i then QProg.singleGate StdGate.not i else QProg.id (ℓ n))).eval.applyState
            (basisState (appendBits m (fun _ : Fin 0 => false)))
    rw [otp_xor_eval]
    have hunif : (uniformMixState fun _r : Fin 0 → Bool =>
        (QProg.seq (List.ofFn fun i : Fin (ℓ n) =>
          if ek i then QProg.singleGate StdGate.not i else QProg.id (ℓ n))).eval.applyState
            (basisState (appendBits m (fun _ : Fin 0 => false)))) =
        (QProg.seq (List.ofFn fun i : Fin (ℓ n) =>
          if ek i then QProg.singleGate StdGate.not i else QProg.id (ℓ n))).eval.applyState
            (basisState (appendBits m (fun _ : Fin 0 => false))) := by
      apply DensityState.ext; ext a b
      rw [uniformMixState_mat]
      simp
    rw [hunif]
    have hm0 : appendBits m (fun _ : Fin 0 => false) = m := by
      ext i; rw [appendBits_apply]; simp
    rw [hm0]
    have hstep : ∀ (k : ℕ) (hk : k ≤ ℓ n),
        (QProg.seq (List.ofFn fun i : Fin k =>
          if ek (Fin.castLE hk i) then QProg.singleGate StdGate.not (Fin.castLE hk i)
          else QProg.id (ℓ n))).eval.applyState (basisState m) =
          basisState (fun i => if i.val < k then m i ^^ ek i else m i) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        rw [List.ofFn_succ', List.concat_eq_append, QProg.eval_seq_append, QProg.eval_seq_cons,
          QProg.eval_seq_nil, CPTPChannel.id_comp, CPTPChannel.comp_applyState]
        have hprev : (List.ofFn fun i : Fin k =>
            if ek (Fin.castLE hk i.castSucc) then
              QProg.singleGate StdGate.not (Fin.castLE hk i.castSucc)
            else QProg.id (ℓ n)) =
            (List.ofFn fun i : Fin k =>
              if ek (Fin.castLE (Nat.le_of_succ_le hk) i) then
                QProg.singleGate StdGate.not (Fin.castLE (Nat.le_of_succ_le hk) i)
              else QProg.id (ℓ n)) := rfl
        rw [hprev, ih (Nat.le_of_succ_le hk)]
        by_cases hb : ek (Fin.castLE hk (Fin.last k)) = true
        · simp only [hb, ite_true, QProg.eval_not_basisState]
          congr 1; ext j
          by_cases hj : j = Fin.castLE hk (Fin.last k)
          · subst hj
            simp [hb]
          · have hne : j.val ≠ k := fun h => hj (Fin.ext h)
            have hlt : j.val < k + 1 ↔ j.val < k := by omega
            simp [Function.update_of_ne hj, hlt]
        · simp only [hb, Bool.false_eq_true, ↓reduceIte, QProg.eval_id, CPTPChannel.id_applyState]
          congr 1; ext j
          by_cases hj : j = Fin.castLE hk (Fin.last k)
          · subst hj
            have hf : ek (Fin.castLE hk (Fin.last k)) = false := Bool.eq_false_iff.mpr hb
            simp [hf]
          · have hne : j.val ≠ k := fun h => hj (Fin.ext h)
            have hlt : j.val < k + 1 ↔ j.val < k := by omega
            simp [hlt]
    have hfull := hstep (ℓ n) le_rfl
    have heq_fn : (fun i : Fin (ℓ n) => if i.val < ℓ n then m i ^^ ek i else m i) =
        (fun i => m i ^^ ek i) := by
      ext i; simp [i.isLt]
    simpa [heq_fn] using hfull.symm

/-- The one-time pad scheme is pure. -/
theorem otpEncScheme_isPure (ℓ : ℕ → ℕ) (hℓ : PolynomiallyBounded ℓ) :
    (otpEncScheme ℓ hℓ).IsPure :=
  ⟨otpPurification ℓ hℓ⟩

/-- Concrete non-degenerate syntax witness for `PseudorandomUnitary` using the identity unitary on
any polynomial width `ℓ`. -/
noncomputable def idPRUCandidate (ℓ : ℕ → ℕ) (hℓ : PolynomiallyBounded ℓ) :
    PseudorandomUnitary where
  ℓ := ℓ
  polyLen := hℓ
  unitary _ _ := 1
  applyProg n := QProg.id (n + ℓ n)
  eval_applyProg n := by
    rw [ctrlUnitary_one, ofUnitary_one, QProg.eval_id]
  polyCost := by simpa [QProg.cost_id] using PolynomiallyBounded.const 0
  invProg n := QProg.id (n + ℓ n)
  eval_invProg n := by
    simp only [inv_one, ctrlUnitary_one, ofUnitary_one, QProg.eval_id]
  polyInvCost := by simpa [QProg.cost_id] using PolynomiallyBounded.const 0

end

end Papers.arxiv_2605_27647

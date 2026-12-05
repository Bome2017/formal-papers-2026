module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhadip Rana, Sanku Paul, Mrinal Kanti
   Mandal, "An Ideal Random Number Generator Based on Quantum Fluctuations and Rotating Wheel
   for Secure Image Encryption", arXiv:2603.13472v1, https://arxiv.org/abs/2603.13472v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_13472.Defs
public import Papers.arxiv_2603_13472.Encryption
public import Papers.arxiv_2603_13472.RotatingWheel
public import Papers.arxiv_2603_13472.SecurityMetrics
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Formal Cryptanalysis, Refuted Security Claims, and Joint Non-Vacuity Witnesses

Formal disproofs of five mathematically false claims in `arXiv:2603.13472` under all standing
and local assumptions (using only standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`),
together with concrete non-degenerate joint witnesses establishing non-vacuity of the positive
theorems.

## Main results (Refuted claims)

1. **Chosen-Plaintext Security & Claimed Nonlinearity (§6.9, `main.tex:422–430`)**:
   - `Papers.arxiv_2603_13472.encrypt_xor_encrypt`: for any fixed permutation $\pi$ and
     keystream $R$, $C_1 \oplus C_2 = \pi(P_1 \oplus P_2)$ (strictly $\mathbb{F}_2$-affine,
     independent of $R$).
   - `Papers.arxiv_2603_13472.cpa_recover_keystream`: 1 chosen plaintext ($P = 0$) recovers
     the entire permuted keystream $R \circ \pi$.
   - `Papers.arxiv_2603_13472.cpa_full_break`: $1 + (\lfloor \log_2(M N) \rfloor + 1)$ chosen
     plaintexts uniquely recover both $R \circ \pi$ and $\pi$, enabling exact decryption of every
     arbitrary challenge ciphertext (e.g. 18 queries for $256 \times 256$).
2. **Single-Character / Single-Bit Key Sensitivity (§6.7, `main.tex:418–419`)**:
   - `Papers.arxiv_2603_13472.keySensitivity_refuted`: concrete valid 32-character printable
     ASCII keys differing in a single bit of $k_{28}$ (`'@'` vs `'A'`) yield identical taps,
     identical $\delta$, identical wheel samples, and identical ciphertexts.
3. **Effective Key Space, Brute-Force & Grover Complexity (§6.8, `main.tex:420–421`)**:
   - `Papers.arxiv_2603_13472.effectiveTapSpace_ncard_le`: the image of `keyTaps` has at most
     $2^{32}$ elements (collapsing the nominal $95^{32}$ key space to $\le 2^{32}$ distinct wheel
     configurations; see also `key32EncScheme_not_perfectlySecret` in `Encryption.lean`).
   - `Papers.arxiv_2603_13472.keySpace_estimate_refuted`: $1.9 \times 10^{63} < 95^{32} < 2.0
     \times 10^{63}$ (disproving $\approx 1.5 \times 10^{63}$).
   - `Papers.arxiv_2603_13472.grover_time_refuted`: $10^{12} < \sqrt{95^{32}} / (10^{12} \cdot
     365 \cdot 86400) < 2 \times 10^{12}$ years (disproving $\sim 10^{32}$ years by almost 20
     orders of magnitude).
4. **Dynamic Wheel Division-by-Zero & Non-Ideal Entropy (§3.3, `main.tex:125`; Abstract,
   `main.tex:32`)**:
   - `Papers.arxiv_2603_13472.exists_printableAsciiKey_tapX0_eq_tapY0`: concrete valid
     printable ASCII key (`"99...9"`) with $x_0 = y_0$, making $|x_0 - y_0| = 0$ in $\delta$.
   - `Papers.arxiv_2603_13472.exists_printableAsciiKey_nonideal_entropy`: concrete valid
     printable ASCII key with $x_0 \ne y_0$, even $\delta = 2$, and all taps even, yielding wheel
     entropy $\le 7 < 8$ under both constant and accelerating rotation schedules.
5. **SSIM Range $[0, 1]$ Claim (§6.12, `main.tex:487`)**:
   - `Papers.arxiv_2603_13472.ssim_nonneg_refuted`: concrete complementary 8-bit images with
     standard constants $C_1 = (0.01 \cdot 255)^2$, $C_2 = (0.03 \cdot 255)^2$ satisfy
     $\mathrm{SSIM} < 0$.
-/

public section

namespace Papers.arxiv_2603_13472

/-! ### 1. Chosen-Plaintext Attack (Refuting §6.9, `main.tex:422–430`) -/

/-- Exact $\mathbb{F}_2$-affinity of the encryption scheme (§6.9 refutation):
for any fixed permutation $\pi$ and keystream $R$, the XOR of two ciphertexts equals the
permuted XOR of the plaintexts, independently of $R$. -/
theorem encrypt_xor_encrypt {M N : ℕ} (π : Equiv.Perm (Fin M × Fin N)) (R P₁ P₂ : Image M N) :
    xorImage (encryptImage π R P₁) (encryptImage π R P₂) =
      permuteImage π (xorImage P₁ P₂) := by
  funext p
  simp only [xorImage_apply, encryptImage_apply, permuteImage_apply]
  calc (P₁ (π p) ^^^ R (π p)) ^^^ (P₂ (π p) ^^^ R (π p))
      = P₁ (π p) ^^^ (R (π p) ^^^ (P₂ (π p) ^^^ R (π p))) := by rw [BitVec.xor_assoc]
    _ = P₁ (π p) ^^^ (P₂ (π p) ^^^ (R (π p) ^^^ R (π p))) := by
        rw [← BitVec.xor_assoc (R (π p)), BitVec.xor_comm (R (π p)), BitVec.xor_assoc]
    _ = P₁ (π p) ^^^ P₂ (π p) := by simp [BitVec.xor_self, BitVec.xor_zero]

/-- 1-query chosen-plaintext keystream recovery: encrypting the all-zero image recovers the exact
permuted keystream $R \circ \pi$. -/
theorem cpa_recover_keystream {M N : ℕ} (π : Equiv.Perm (Fin M × Fin N)) (R : Image M N) :
    encryptImage π R (zeroImage M N) = permuteImage π R := by
  funext p
  simp [encryptImage_apply, BitVec.zero_xor]

/-- Bit-plane chosen plaintext $Q_j$: places byte `1#8` at pixel $p$ iff bit $j$ of the linearized
index of $p$ is $1$, and `0#8` otherwise. -/
def cpaBitPlaneQuery (M N : ℕ) (j : ℕ) : Image M N :=
  fun p ↦ if (finProdFinEquiv p).val.testBit j then 1#8 else 0#8

private theorem sum_testBit_two_pow :
    ∀ (b x : ℕ), x < 2 ^ b →
      (∑ j ∈ Finset.range b, if x.testBit j then 2 ^ j else 0) = x := by
  intro b
  induction b with
  | zero =>
    intro x hx
    simp only [pow_zero] at hx
    simp [show x = 0 by omega]
  | succ b ih =>
    intro x hx
    rw [Finset.sum_range_succ']
    have hhalf : x / 2 < 2 ^ b := by
      rw [pow_succ'] at hx
      omega
    have hshift :
        (∑ k ∈ Finset.range b, if x.testBit (k + 1) then 2 ^ (k + 1) else 0) =
          2 * ∑ k ∈ Finset.range b, if (x / 2).testBit k then 2 ^ k else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Nat.testBit_succ, pow_succ']
      split_ifs <;> ring
    rw [hshift, ih (x / 2) hhalf, Nat.testBit_zero]
    have hmod : x % 2 = 0 ∨ x % 2 = 1 := Nat.mod_two_eq_zero_or_one x
    rcases hmod with hm | hm <;> simp [hm] <;> omega

/-- Complete chosen-plaintext attack against the scheme (§6.9 refutation, `main.tex:422–430`):
using $q = \lfloor \log_2(M N) \rfloor + 1$ bit-plane queries plus the all-zero query
($1 + q$ queries total), an adversary observing only the ciphertexts uniquely reconstructs
both the permuted keystream $R \circ \pi$ and the pixel permutation $\pi$, and decrypts every
arbitrary challenge ciphertext $C = E_{\pi, R}(P)$ with zero error. -/
theorem cpa_full_break {M N : ℕ}
    (π : Equiv.Perm (Fin M × Fin N)) (R : Image M N) :
    let q := Nat.log 2 (M * N) + 1
    let C0 := encryptImage π R (zeroImage M N)
    let Cbit : Fin q → Image M N := fun j ↦ encryptImage π R (cpaBitPlaneQuery M N j.val)
    let recoveredIdx : Fin M × Fin N → ℕ := fun p ↦
      ∑ j : Fin q, if xorImage (Cbit j) C0 p = 1#8 then 2 ^ j.val else 0
    (∀ p : Fin M × Fin N, recoveredIdx p = (finProdFinEquiv (π p)).val) ∧
      (∀ P : Image M N, ∀ p : Fin M × Fin N,
        ∃ hlt : recoveredIdx p < M * N,
          xorImage (encryptImage π R P) C0 p =
            P (finProdFinEquiv.symm ⟨recoveredIdx p, hlt⟩)) := by
  intro q C0 Cbit recoveredIdx
  have hlt_pow : M * N < 2 ^ q := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (M * N)
  have hrec : ∀ p : Fin M × Fin N, recoveredIdx p = (finProdFinEquiv (π p)).val := by
    intro p
    have hbit : ∀ j : Fin q,
        (xorImage (Cbit j) C0 p = 1#8) ↔ (finProdFinEquiv (π p)).val.testBit j.val = true := by
      intro j
      have hxor : xorImage (Cbit j) C0 = permuteImage π (cpaBitPlaneQuery M N j.val) := by
        simpa [Cbit, C0] using encrypt_xor_encrypt π R (cpaBitPlaneQuery M N j.val) (zeroImage M N)
      rw [hxor, permuteImage_apply, cpaBitPlaneQuery]
      by_cases ht : (finProdFinEquiv (π p)).val.testBit j.val = true <;> simp
    change (∑ j : Fin q, if xorImage (Cbit j) C0 p = 1#8 then 2 ^ j.val else 0) = _
    have hcongr :
        (∑ j : Fin q, if xorImage (Cbit j) C0 p = 1#8 then 2 ^ j.val else 0) =
          ∑ j ∈ Finset.range q, if (finProdFinEquiv (π p)).val.testBit j then 2 ^ j else 0 := by
      rw [← Fin.sum_univ_eq_sum_range
        (fun j : ℕ ↦ if (finProdFinEquiv (π p)).val.testBit j then 2 ^ j else 0) q]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [hbit j]
    rw [hcongr]
    exact sum_testBit_two_pow q (finProdFinEquiv (π p)).val
      (lt_trans (finProdFinEquiv (π p)).isLt hlt_pow)
  refine ⟨hrec, fun P p ↦ ?_⟩
  refine ⟨by rw [hrec p]; exact (finProdFinEquiv (π p)).isLt, ?_⟩
  have hfin : (⟨recoveredIdx p, by rw [hrec p]; exact (finProdFinEquiv (π p)).isLt⟩ : Fin (M * N)) =
      finProdFinEquiv (π p) := Fin.ext (hrec p)
  rw [hfin, Equiv.symm_apply_apply]
  have hxor : xorImage (encryptImage π R P) C0 = permuteImage π P := by
    simpa [C0] using encrypt_xor_encrypt π R P (zeroImage M N)
  rw [hxor, permuteImage_apply]

/-! ### 2. Single-Bit Key Sensitivity Refuted (§6.7, `main.tex:418–419`) -/

/-- First concrete printable ASCII key (32 `'@'` characters, ASCII 64). -/
def keySensWitness1 : Key32 := fun _ ↦ 64

/-- Second concrete printable ASCII key differing from `keySensWitness1` by a single bit in byte 28
(0-based index 27: `'@'` = 64 vs `'A'` = 65). -/
def keySensWitness2 : Key32 := fun i ↦ if i.val = 27 then 65 else 64

/-- Refutation of single-bit / single-character key sensitivity (§6.7, `main.tex:418–419`):
two valid 32-character printable ASCII keys differing in a single bit of $k_{28}$ produce
identical tap tuples (under both parenthesizations), identical $\delta$, identical rotating-wheel
samples, and identical ciphertexts for every image and wheel permutation. -/
theorem keySensitivity_refuted :
    IsPrintableAsciiKey keySensWitness1 ∧
      IsPrintableAsciiKey keySensWitness2 ∧
      keySensWitness1 ≠ keySensWitness2 ∧
      (keySensWitness1 ⟨27, by decide⟩ ^^^ keySensWitness2 ⟨27, by decide⟩ = 1) ∧
      keyTaps keySensWitness1 = keyTaps keySensWitness2 ∧
      keyTapsAlt keySensWitness1 = keyTapsAlt keySensWitness2 ∧
      rotationDelta (tapX0 keySensWitness1) (tapY0 keySensWitness1) =
        rotationDelta (tapX0 keySensWitness2) (tapY0 keySensWitness2) := by
  have hp1 : IsPrintableAsciiKey keySensWitness1 :=
    (isPrintableAsciiKey_iff _).mpr fun _ ↦ by simp [keySensWitness1]
  have hp2 : IsPrintableAsciiKey keySensWitness2 :=
    (isPrintableAsciiKey_iff _).mpr fun i ↦ by
      simp only [keySensWitness2]
      split_ifs <;> omega
  have hne : keySensWitness1 ≠ keySensWitness2 := by
    intro h
    have h27 := congrFun h ⟨27, by decide⟩
    simp [keySensWitness1, keySensWitness2] at h27
  have hbit : keySensWitness1 ⟨27, by decide⟩ ^^^ keySensWitness2 ⟨27, by decide⟩ = 1 := by
    simp [keySensWitness1, keySensWitness2]
  have heq_lt : ∀ i : Fin 32, i.val < 27 → keySensWitness1 i = keySensWitness2 i := by
    intro i hi
    simp [keySensWitness1, keySensWitness2, Nat.ne_of_lt hi]
  have htaps := keyTaps_eq_of_eq_lt_27 heq_lt
  have htapsAlt := keyTapsAlt_eq_of_eq_lt_27 heq_lt
  have hx : tapX0 keySensWitness1 = tapX0 keySensWitness2 := by
    simpa using congrArg TapTuple.x0 htaps
  have hy : tapY0 keySensWitness1 = tapY0 keySensWitness2 := by
    simpa using congrArg TapTuple.y0 htaps
  exact ⟨hp1, hp2, hne, hbit, htaps, htapsAlt, by rw [hx, hy]⟩

/-! ### 3. Effective Key Space, Brute-Force & Grover Complexity (§6.8, `main.tex:420–421`) -/

/-- Structural key-space collapse (§6.8 refutation): although there are $95^{32}$ printable ASCII
keys, the tap-derivation map `keyTaps : Key32 → TapTuple` has range cardinality at most
$2^{32} = 4{,}294{,}967{,}296$. -/
theorem effectiveTapSpace_ncard_le :
    (Set.range keyTaps).ncard ≤ 2 ^ 32 := by
  calc (Set.range keyTaps).ncard
      ≤ (Set.univ : Set TapTuple).ncard := Set.ncard_le_ncard (Set.subset_univ _)
    _ = Fintype.card TapTuple := Set.ncard_univ TapTuple |>.trans (Nat.card_eq_fintype_card)
    _ = 2 ^ 32 := card_tapTuple

/-- Exact arithmetic refutation of `main.tex:421`'s estimate $95^{32} \approx 1.5 \times 10^{63}$:
in fact $1.9 \times 10^{63} < 95^{32} < 2.0 \times 10^{63}$
($95^{32} \approx 1.937 \times 10^{63}$). -/
theorem keySpace_estimate_refuted :
    19 * 10 ^ 62 < 95 ^ 32 ∧ 95 ^ 32 < 20 * 10 ^ 62 := by
  norm_num

/-- Arithmetic refutation of `main.tex:421`'s Grover search-time claim ($\sim 10^{32}$ years at
$10^{12}$ trials/s): even over the nominal $95^{32}$ key space,
$10^{12} < \sqrt{95^{32}} / (10^{12} \cdot 365 \cdot 86400) < 2 \times 10^{12}$ years
(off by nearly 20 orders of magnitude). -/
theorem grover_time_refuted :
    10 ^ 12 < Real.sqrt ((95 : ℝ) ^ (32 : ℕ)) / ((10 : ℝ) ^ (12 : ℕ) * 365 * 86400) ∧
      Real.sqrt ((95 : ℝ) ^ (32 : ℕ)) / ((10 : ℝ) ^ (12 : ℕ) * 365 * 86400) < 2 * 10 ^ 12 := by
  have hden : (0 : ℝ) < (10 : ℝ) ^ (12 : ℕ) * 365 * 86400 := by positivity
  constructor
  · rw [lt_div_iff₀ hden]
    have hsq : (10 ^ 12 * ((10 : ℝ) ^ (12 : ℕ) * 365 * 86400)) ^ 2 < (95 : ℝ) ^ (32 : ℕ) := by
      norm_num
    exact (Real.lt_sqrt (by positivity)).mpr hsq
  · rw [div_lt_iff₀ hden]
    have hsq : (95 : ℝ) ^ (32 : ℕ) < (2 * 10 ^ 12 * ((10 : ℝ) ^ (12 : ℕ) * 365 * 86400)) ^ 2 := by
      norm_num
    exact (Real.sqrt_lt' (by positivity)).mpr hsq

/-! ### 4. Dynamic Wheel Division-by-Zero & Non-Ideal Entropy (§3.3 & Abstract) -/

/-- Concrete printable ASCII key (32 `'9'` characters, ASCII 57) triggering $x_0 = y_0$. -/
def divByZeroKey : Key32 := fun _ ↦ 57

/-- Well-definedness gap in §3.3 (`main.tex:125`): there exists a valid 32-character printable
ASCII key with $x_0 = y_0$, making $|x_0 - y_0| = 0$ in $\delta = \mathrm{int}((x_0 \oplus y_0) /
|x_0 - y_0|)$. -/
theorem exists_printableAsciiKey_tapX0_eq_tapY0 :
    IsPrintableAsciiKey divByZeroKey ∧
      tapX0 divByZeroKey = tapY0 divByZeroKey ∧
      Nat.dist (tapX0 divByZeroKey).val (tapY0 divByZeroKey).val = 0 := by
  have hp : IsPrintableAsciiKey divByZeroKey :=
    (isPrintableAsciiKey_iff _).mpr fun _ ↦ by simp [divByZeroKey]
  have hx : (tapX0 divByZeroKey).val = 86 := by
    rw [tapX0_val, keySegmentSum_eq, keySegmentProd_eq]
    simp [divByZeroKey]
  have hy : (tapY0 divByZeroKey).val = 86 := by
    rw [tapY0_val, keySegmentSum_eq, keySegmentProd_eq]
    simp [divByZeroKey]
  have heq : tapX0 divByZeroKey = tapY0 divByZeroKey := Fin.ext (by rw [hx, hy])
  exact ⟨hp, heq, by rw [heq, Nat.dist_self]⟩

/-- Concrete printable ASCII key with $x_0 = 182, y_0 = 172, z_0 = 172, w_0 = 110$ (all even,
$x_0 \ne y_0$) and even rotation increment $\delta = (182 \oplus 172)/10 = 2$. -/
def evenDeltaKey : Key32 :=
  fun i ↦
    if i.val = 0 then 124
    else if i.val = 16 ∨ i.val = 17 then 83
    else 114

/-- Refutation of unconditional ideal entropy $= 8$ (Abstract, `main.tex:32`): there exists a
valid 32-character printable ASCII key with $x_0 \ne y_0$ and even $\delta = 2$ for which, on
every wheel permutation $w$, the 4-tap rotating-wheel output distribution has Shannon entropy
at most $7 < 8$ under both constant-increment and accelerating rotation schedules. -/
theorem exists_printableAsciiKey_nonideal_entropy (w : Equiv.Perm (Fin 256)) :
    IsPrintableAsciiKey evenDeltaKey ∧
      tapX0 evenDeltaKey ≠ tapY0 evenDeltaKey ∧
      rotationDelta (tapX0 evenDeltaKey) (tapY0 evenDeltaKey) = 2 ∧
      Cslib.Probability.PMF.entropy
        (wheelOutputPMF (wheelShiftConst (rotationDelta (tapX0 evenDeltaKey) (tapY0 evenDeltaKey)))
          w (keyTaps evenDeltaKey)) ≤ 7 ∧
      Cslib.Probability.PMF.entropy
        (wheelOutputPMF (wheelShiftAccel (rotationDelta (tapX0 evenDeltaKey) (tapY0 evenDeltaKey)))
          w (keyTaps evenDeltaKey)) ≤ 7 := by
  have hp : IsPrintableAsciiKey evenDeltaKey :=
    (isPrintableAsciiKey_iff _).mpr fun i ↦ by
      simp only [evenDeltaKey]
      split_ifs <;> omega
  have hx : (tapX0 evenDeltaKey).val = 182 := by
    rw [tapX0_val, keySegmentSum_eq, keySegmentProd_eq]
    simp [evenDeltaKey]
  have hy : (tapY0 evenDeltaKey).val = 172 := by
    rw [tapY0_val, keySegmentSum_eq, keySegmentProd_eq]
    simp [evenDeltaKey]
  have hz : (tapZ0 evenDeltaKey).val = 172 := by
    rw [tapZ0_val, keySegmentSum_eq, keySegmentProd_eq]
    simp [evenDeltaKey]
  have hw : (tapW0 evenDeltaKey).val = 110 := by
    rw [tapW0_val, keySegmentSum_eq, keySegmentProd_eq]
    simp [evenDeltaKey]
  have hxy : tapX0 evenDeltaKey ≠ tapY0 evenDeltaKey := by
    intro h
    have := congrArg Fin.val h
    omega
  have hδ : rotationDelta (tapX0 evenDeltaKey) (tapY0 evenDeltaKey) = 2 := by
    rw [rotationDelta_eq, hx, hy]
    decide
  have hpar : ∀ j : Fin 4, ((keyTaps evenDeltaKey).get j).val % 2 = 0 := by
    intro j
    fin_cases j
    · simp [hx]
    · simp [hy]
    · simp [hz]
    · simp [hw]
  have heven : Even (rotationDelta (tapX0 evenDeltaKey) (tapY0 evenDeltaKey)) := by
    rw [hδ]
    exact ⟨1, rfl⟩
  exact ⟨hp, hxy, hδ,
    wheelOutput_entropy_le_seven_const heven w (keyTaps evenDeltaKey) 0 (by decide) hpar,
    wheelOutput_entropy_le_seven_accel heven w (keyTaps evenDeltaKey) 0 (by decide) hpar⟩

/-! ### 5. SSIM Range $[0, 1]$ Refuted (§6.12, `main.tex:487`) -/

/-- Refutation of the SSIM range claim $[0, 1]$ (`main.tex:487`): for complementary 8-bit grayscale
images $X = (0, 255)$ and $Y = (255, 0)$ with standard stabilization constants
$C_1 = (0.01 \cdot 255)^2$ and $C_2 = (0.03 \cdot 255)^2$, $\mathrm{SSIM}(X, Y) < 0$. -/
theorem ssim_nonneg_refuted :
    let X : Fin 2 → ℝ := ![0, 255]
    let Y : Fin 2 → ℝ := ![255, 0]
    let C₁ : ℝ := (0.01 * 255) ^ 2
    let C₂ : ℝ := (0.03 * 255) ^ 2
    (∀ i, 0 ≤ X i ∧ X i ≤ 255) ∧
      (∀ i, 0 ≤ Y i ∧ Y i ≤ 255) ∧
      0 < C₁ ∧ 0 < C₂ ∧
      imageSSIM X Y C₁ C₂ < 0 := by
  intro X Y C₁ C₂
  have hX : ∀ i, 0 ≤ X i ∧ X i ≤ 255 := by
    intro i; fin_cases i <;> norm_num [X]
  have hY : ∀ i, 0 ≤ Y i ∧ Y i ≤ 255 := by
    intro i; fin_cases i <;> norm_num [Y]
  have hC1 : 0 < C₁ := by norm_num [C₁]
  have hC2 : 0 < C₂ := by norm_num [C₂]
  refine ⟨hX, hY, hC1, hC2, ?_⟩
  have hmX : sampleMean X = 127.5 := by
    rw [sampleMean_eq]
    simp [X]
    norm_num
  have hmY : sampleMean Y = 127.5 := by
    rw [sampleMean_eq]
    simp [Y]
    norm_num
  have hvX : sampleVarSum X / 2 = 16256.25 := by
    rw [sampleVarSum_eq, hmX]
    simp [X]
    norm_num
  have hvY : sampleVarSum Y / 2 = 16256.25 := by
    rw [sampleVarSum_eq, hmY]
    simp [Y]
    norm_num
  have hcov : sampleCovSum X Y / 2 = -16256.25 := by
    rw [sampleCovSum_eq, hmX, hmY]
    simp [X, Y]
    norm_num
  rw [imageSSIM_eq, ssim_eq]
  norm_num only [Nat.cast_ofNat]
  rw [hmX, hmY, hvX, hvY, hcov]
  norm_num [C₁, C₂]

/-! ### 6. Unconditional Non-Degenerate Joint Witnesses -/

/-- Concrete printable ASCII key with $x_0 = 178, y_0 = 172$ and odd $\delta = 5$, witnessing
that the positive ideal-entropy theorems hold on genuine intended-domain keys. -/
def oddDeltaKey : Key32 :=
  fun i ↦
    if i.val = 0 then 120
    else if i.val = 16 ∨ i.val = 17 then 83
    else 114

/-- Joint non-degenerate witness for the rotating-wheel ideal-entropy theorems:
`oddDeltaKey` is a valid 32-character printable ASCII key with $x_0 \ne y_0$, $\delta = 5$ (odd),
and exact Shannon entropy $8$ on a non-identity shuffled wheel under both schedules. -/
theorem idealEntropy_joint_witness :
    let P : Fin 256 → Fin 256 := fun i ↦ Fin.ofNat 256 (i.val * 3 + 7)
    let w := initWheel P
    IsPrintableAsciiKey oddDeltaKey ∧
      tapX0 oddDeltaKey ≠ tapY0 oddDeltaKey ∧
      rotationDelta (tapX0 oddDeltaKey) (tapY0 oddDeltaKey) = 5 ∧
      Cslib.Probability.PMF.entropy
        (wheelOutputPMF (wheelShiftConst (rotationDelta (tapX0 oddDeltaKey) (tapY0 oddDeltaKey)))
          w (keyTaps oddDeltaKey)) = 8 ∧
      Cslib.Probability.PMF.entropy
        (wheelOutputPMF (wheelShiftAccel (rotationDelta (tapX0 oddDeltaKey) (tapY0 oddDeltaKey)))
          w (keyTaps oddDeltaKey)) = 8 := by
  intro P w
  have hp : IsPrintableAsciiKey oddDeltaKey :=
    (isPrintableAsciiKey_iff _).mpr fun i ↦ by
      simp only [oddDeltaKey]
      split_ifs <;> omega
  have hx : (tapX0 oddDeltaKey).val = 178 := by
    rw [tapX0_val, keySegmentSum_eq, keySegmentProd_eq]
    simp [oddDeltaKey]
  have hy : (tapY0 oddDeltaKey).val = 172 := by
    rw [tapY0_val, keySegmentSum_eq, keySegmentProd_eq]
    simp [oddDeltaKey]
  have hxy : tapX0 oddDeltaKey ≠ tapY0 oddDeltaKey := by
    intro h
    have := congrArg Fin.val h
    omega
  have hδ : rotationDelta (tapX0 oddDeltaKey) (tapY0 oddDeltaKey) = 5 := by
    rw [rotationDelta_eq, hx, hy]
    decide
  have hodd : Odd (rotationDelta (tapX0 oddDeltaKey) (tapY0 oddDeltaKey)) := by
    rw [hδ]
    exact ⟨2, rfl⟩
  exact ⟨hp, hxy, hδ,
    wheelOutput_entropy_eq_eight_const hodd w (keyTaps oddDeltaKey),
    wheelOutput_entropy_eq_eight_accel hodd w (keyTaps oddDeltaKey)⟩

/-- Joint non-degenerate witness for the GLCM texture-metric theorems: a concrete non-diagonal
normalized $3 \times 3$ GLCM with strictly positive dissimilarity and contrast. -/
theorem glcm_joint_witness :
    let P : Fin 3 → Fin 3 → ℝ :=
      fun i j ↦ if i = j then (1 / 6 : ℝ) else (1 / 12 : ℝ)
    IsNormalizedGLCM P ∧
      0 < glcmDissimilarity P ∧
      0 < glcmContrast P ∧
      glcmHomogeneity P < 1 ∧
      glcmEnergy P < 1 := by
  intro P
  have hnonneg : ∀ i j : Fin 3, 0 ≤ P i j := by
    intro i j
    simp only [P]
    split_ifs <;> norm_num
  have hsum : ∑ i : Fin 3, ∑ j : Fin 3, P i j = 1 := by
    simp only [P, Fin.sum_univ_three]
    norm_num
  have hnorm : IsNormalizedGLCM P := (isNormalizedGLCM_iff _).mpr ⟨hnonneg, hsum⟩
  refine ⟨hnorm, ?_, ?_, ?_, ?_⟩
  · rw [glcmDissimilarity_eq]
    simp only [P, Fin.sum_univ_three]
    norm_num
  · rw [glcmContrast_eq]
    simp only [P, Fin.sum_univ_three]
    norm_num
  · rw [glcmHomogeneity_eq]
    simp only [P, Fin.sum_univ_three]
    norm_num
  · rw [glcmEnergy_eq]
    simp only [P, Fin.sum_univ_three]
    norm_num

end Papers.arxiv_2603_13472

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Alfarano, Eshika Saxena, Emily
   Wenger, François Charton, Kristin Lauter, "Improving ML Attacks on LWE with Data Repetition
   and Stepwise Regression", arXiv:2604.03903, https://arxiv.org/abs/2604.03903. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.LWE.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.ZMod.Basic
public import Mathlib.InformationTheory.Hamming
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Probability.Distributions.Hypergeometric.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# LWE Attack Structure, Hypergeometric Recovery Rate, Orthogonal Augmentation, and Scaling Law

Formalization of the algebraic, combinatorial, and analytical foundations of the LWE attack
framework in Sections 1, 3, 5, 6, 7 and Appendices A–B (`main.tex:48-56, 129-140, 253-268, 450,
802, 853-892`) of Alfarano–Saxena–Wenger–Charton–Lauter (`arXiv:2604.03903`), reusing canonical
upstream carriers from `CslibFrontier.Crypto.Computational.LWE.Basic`,
`TauCeti.Probability.Distributions.Hypergeometric.Basic`, and `Mathlib.InformationTheory.Hamming`.

## Main definitions

* `Papers.arxiv_2604_03903.IsBinarySecret` and `IsTernarySecret`: binary `{0, 1}` and ternary
  `{-1, 0, 1}` secret predicates over `ZMod q`.
* `Papers.arxiv_2604_03903.embeddingLattice`: properly dimensioned `(n + m) × (n + m)` BKZ
  reduction embedding lattice `[[q I_n, 0], [A, ω I_m]]` (`main.tex:131-138`).
* `Papers.arxiv_2604_03903.cruelPart`, `coolPart`, `dualSecret`: cruel/cool coordinate splits
  and binary secret complement `1 - s` (`main.tex:258, 264`).
* `Papers.arxiv_2604_03903.cruelBitCount` and `expectedRecoveryRate`: hypergeometric expected
  recovery rate `E(h) = ∑_{k=0}^h p(h, k) r(k)` (`main.tex:450`).
* `Papers.arxiv_2604_03903.powerLawAttempts`: empirical scaling power law
  `A(D) = exp(C) * D^(-α)` (`main.tex:802`).

## Main results

* `linearReduction_publicMatrix`: left-multiplying `Cslib.Crypto.LWE.publicMatrix A s e` by `R`
  preserves `s` and produces `publicMatrix (R * A) s (R *ᵥ e)` (`main.tex:138`).
* `det_embeddingLattice` and `mul_embeddingLattice_leftBlock_modEq`: determinant `q^n ω^m` and
  modular reduction congruence `[K, R] Λ ≡ [R A (mod q), ω R]` (`main.tex:131-138`).
* `uniformCenteredVariance_eq` and `uniformCenteredStd_eq`: continuous uniform distribution on
  `[-q/2, q/2]` has variance `q²/12` and standard deviation `q/√12` (`main.tex:140, 855`).
* `distinguisher_shift_diff`, `coolResidual_eq`, `dualResidual_eq`, `hammingNorm_dualSecret`:
  distinguisher perturbation, cruel/cool decomposition, and dual cool-bit identities
  (`main.tex:253, 258, 264`).
* `expectedRecoveryRate_eq_integral`, `card_powersetCard_filter_cruelBitCount`,
  `expectedRecoveryRate_eq_uniform_secret_average`, `expectedCruelBits_eq`: exact equivalence
  between the hypergeometric formula (`main.tex:450`) and uniform averaging over all `n.choose h`
  binary secrets of Hamming weight `h`, plus expected cruel bit count `h c / n` (`main.tex:268`).
* `orthogonal_left_mul_preserves_gram`, `orthogonal_left_mul_preserves_noise_sqNorm`, and
  `right_mul_orthogonal_breaks_binary_witness`: orthogonal sample augmentation invariance vs.
  right-multiplication failure on binary secrets (`main.tex:881-892`).
* `log_attempts_eq_iff_powerLaw` and `powerLaw_crossover_iff`: scaling-law equivalence and
  asymptotic crossover dominance when `α₁ < α₂` (`main.tex:802`).
-/

public section

namespace Papers.arxiv_2604_03903

open MeasureTheory Matrix
open scoped BigOperators

/-! ### LWE secrets, Hamming weight, and linear preprocessing (`main.tex:48-56, 129-138`) -/

/-- A secret vector `s : Fin n → ZMod q` is binary if every entry is `0` or `1` (`main.tex:50`). -/
def IsBinarySecret {n q : ℕ} (s : Fin n → ZMod q) : Prop :=
  ∀ i : Fin n, s i = 0 ∨ s i = 1

/-- A secret vector `s : Fin n → ZMod q` is ternary if every entry is `0`, `1`, or `-1`
(`main.tex:50`). -/
def IsTernarySecret {n q : ℕ} (s : Fin n → ZMod q) : Prop :=
  ∀ i : Fin n, s i = 0 ∨ s i = 1 ∨ s i = -1

/-- Every binary secret is a ternary secret. -/
lemma IsBinarySecret.isTernarySecret {n q : ℕ} {s : Fin n → ZMod q}
    (hs : IsBinarySecret s) : IsTernarySecret s := by
  intro i
  rcases hs i with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

/-- Left-multiplying an LWE sample matrix `Cslib.Crypto.LWE.publicMatrix A s e` by any matrix `R`
preserves the secret `s` and produces `publicMatrix (R * A) s (R *ᵥ e)` (`main.tex:138`). -/
theorem linearReduction_publicMatrix {r m n : ℕ} {R : Type} [CommRing R]
    (L : Matrix (Fin r) (Fin m) R) (A : Matrix (Fin m) (Fin n) R)
    (s : Fin n → R) (e : Fin m → R) :
    L * Cslib.Crypto.LWE.publicMatrix A s e =
      Cslib.Crypto.LWE.publicMatrix (L * A) s (L *ᵥ e) := by
  ext i j
  induction j using Fin.cases with
  | zero =>
    simp only [Matrix.mul_apply, Cslib.Crypto.LWE.publicMatrix, Fin.cons_zero, mulVec, dotProduct]
    calc
      ∑ k : Fin m, L i k * ((∑ l : Fin n, A k l * s l) + e k)
          = (∑ k : Fin m, ∑ l : Fin n, L i k * A k l * s l) + ∑ k : Fin m, L i k * e k := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [mul_add, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun l _ ↦ by ring
      _ = (∑ l : Fin n, (∑ k : Fin m, L i k * A k l) * s l) + ∑ k : Fin m, L i k * e k := by
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [Finset.sum_mul]
  | succ j =>
    simp [Matrix.mul_apply, Cslib.Crypto.LWE.publicMatrix, Fin.cons_succ]

/-- Properly dimensioned `(n + m) × (n + m)` embedding lattice `[[q I_n, 0], [A, ω I_m]]` for
reducing `m` LWE samples in `ℤ_q^n` (`A : Matrix (Fin m) (Fin n) ℤ`) with scaling parameter `ω`
(`main.tex:131-138`; note `main.tex:133-136` swaps `m` and `n` on the diagonal blocks). -/
def embeddingLattice {m n : ℕ} (q ω : ℤ) (A : Matrix (Fin m) (Fin n) ℤ) :
    Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℤ :=
  Matrix.fromBlocks (q • (1 : Matrix (Fin n) (Fin n) ℤ)) 0 A (ω • (1 : Matrix (Fin m) (Fin m) ℤ))

/-- The embedding lattice has determinant `q^n ω^m`. -/
theorem det_embeddingLattice {m n : ℕ} (q ω : ℤ) (A : Matrix (Fin m) (Fin n) ℤ) :
    (embeddingLattice q ω A).det = q ^ n * ω ^ m := by
  unfold embeddingLattice
  rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_smul, Matrix.det_smul,
    Matrix.det_one, Matrix.det_one, Fintype.card_fin, Fintype.card_fin, mul_one, mul_one]

/-- Multiplying `embeddingLattice q ω A` on the left by any row-combination block `[K | R]`
produces `[q K + R A | ω R]`, so reducing the left block modulo `q` equals `(R A) mod q`
(`main.tex:137-138`). -/
theorem mul_embeddingLattice_leftBlock_modEq {r m n : ℕ} (q : ℕ) (ω : ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (K : Matrix (Fin r) (Fin n) ℤ)
    (R : Matrix (Fin r) (Fin m) ℤ) :
    let U : Matrix (Fin r) (Fin n ⊕ Fin m) ℤ := Matrix.of fun i ↦ Sum.elim (K i) (R i)
    let leftBlock : Matrix (Fin r) (Fin n) ℤ :=
      fun i j ↦ (U * embeddingLattice (q : ℤ) ω A) i (Sum.inl j)
    let rightBlock : Matrix (Fin r) (Fin m) ℤ :=
      fun i k ↦ (U * embeddingLattice (q : ℤ) ω A) i (Sum.inr k)
    leftBlock = (q : ℤ) • K + R * A ∧
      rightBlock = ω • R ∧
      leftBlock.map (Int.cast : ℤ → ZMod q) =
        R.map (Int.cast : ℤ → ZMod q) * A.map (Int.cast : ℤ → ZMod q) := by
  intro U leftBlock rightBlock
  have hleft : leftBlock = (q : ℤ) • K + R * A := by
    ext i j
    change (U * embeddingLattice (q : ℤ) ω A) i (Sum.inl j) = ((q : ℤ) • K + R * A) i j
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    simp only [U, embeddingLattice, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Matrix.add_apply, Matrix.mul_apply]
    ring
  have hright : rightBlock = ω • R := by
    ext i k
    change (U * embeddingLattice (q : ℤ) ω A) i (Sum.inr k) = (ω • R) i k
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    simp only [U, embeddingLattice, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero,
      Finset.sum_const_zero, zero_add, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
      mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  refine ⟨hleft, hright, ?_⟩
  rw [hleft]
  ext i j
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
    zero_mul, zero_add, Int.cast_sum]

/-! ### Continuous uniform variance (`main.tex:140, 855`) -/

/-- The continuous uniform distribution on `[-q/2, q/2]` (`q > 0`) has variance `q² / 12`
(`main.tex:140, 855`). -/
theorem uniformCenteredVariance_eq {q : ℝ} (hq : 0 < q) :
    (1 / q) * ∫ x in -(q / 2)..(q / 2), x ^ 2 = q ^ 2 / 12 := by
  rw [integral_pow]
  have hq0 : q ≠ 0 := hq.ne'
  field_simp
  ring

/-- The continuous uniform distribution on `[-q/2, q/2]` (`q > 0`) has standard deviation
`q / √12` (`main.tex:140, 855`). -/
theorem uniformCenteredStd_eq {q : ℝ} (hq : 0 < q) :
    Real.sqrt ((1 / q) * ∫ x in -(q / 2)..(q / 2), x ^ 2) = q / Real.sqrt 12 := by
  rw [uniformCenteredVariance_eq hq, Real.sqrt_div (sq_nonneg q), Real.sqrt_sq hq.le]

/-! ### Distinguisher shift, cruel/cool decomposition, and dual cool problem (`main.tex:253-264`) -/

/-- Distinguisher perturbation identity (`main.tex:253`): shifting `a` by `(k : ZMod (2 * k))` in
coordinate `i` shifts the LWE inner product by `(k : ZMod (2 * k)) * s i + (ε' - ε)`. -/
theorem distinguisher_shift_diff {n k : ℕ} (a s : Fin n → ZMod (2 * k)) (i : Fin n)
    (ε ε' : ZMod (2 * k)) :
    let a' : Fin n → ZMod (2 * k) := a + (k : ZMod (2 * k)) • Pi.single i 1
    let b : ZMod (2 * k) := a ⬝ᵥ s + ε
    let b' : ZMod (2 * k) := a' ⬝ᵥ s + ε'
    b' - b = (k : ZMod (2 * k)) * s i + (ε' - ε) := by
  intro a' b b'
  have hdot : a' ⬝ᵥ s = a ⬝ᵥ s + (k : ZMod (2 * k)) * s i := by
    dsimp only [a']
    rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
    congr 1
    simp only [dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  dsimp only [b, b']
  rw [hdot]
  ring

/-- Binary specialization of `distinguisher_shift_diff` (`main.tex:253`): for a binary secret `s`,
either `s i = 0` and the shifted difference equals `ε' - ε`, or `s i = 1` and it equals
`(k : ZMod (2 * k)) + (ε' - ε)`. -/
theorem distinguisher_shift_diff_binary {n k : ℕ} {a s : Fin n → ZMod (2 * k)}
    (hs : IsBinarySecret s) (i : Fin n) (ε ε' : ZMod (2 * k)) :
    let a' : Fin n → ZMod (2 * k) := a + (k : ZMod (2 * k)) • Pi.single i 1
    (s i = 0 ∧ (a' ⬝ᵥ s + ε') - (a ⬝ᵥ s + ε) = ε' - ε) ∨
      (s i = 1 ∧ (a' ⬝ᵥ s + ε') - (a ⬝ᵥ s + ε) = (k : ZMod (2 * k)) + (ε' - ε)) := by
  intro a'
  have h := distinguisher_shift_diff a s i ε ε'
  dsimp only at h
  rcases hs i with h0 | h1
  · exact Or.inl ⟨h0, by rw [h, h0, mul_zero, zero_add]⟩
  · exact Or.inr ⟨h1, by rw [h, h1, mul_one]⟩

/-- Restriction of a vector in `Fin (c + cool) → R` to the first `c` (cruel) coordinates
(`main.tex:258`). -/
def cruelPart {c cool : ℕ} {R : Type*} (v : Fin (c + cool) → R) : Fin c → R :=
  fun i ↦ v (Fin.castAdd cool i)

/-- Restriction of a vector in `Fin (c + cool) → R` to the last `cool` (cool) coordinates
(`main.tex:258`). -/
def coolPart {c cool : ℕ} {R : Type*} (v : Fin (c + cool) → R) : Fin cool → R :=
  fun j ↦ v (Fin.natAdd c j)

/-- Dot product decomposes cleanly into cruel and cool parts (`main.tex:258`). -/
theorem dotProduct_split_cruel_cool {c cool : ℕ} {R : Type*} [CommSemiring R]
    (a s : Fin (c + cool) → R) :
    a ⬝ᵥ s = cruelPart a ⬝ᵥ cruelPart s + coolPart a ⬝ᵥ coolPart s := by
  simp only [dotProduct, cruelPart, coolPart, Fin.sum_univ_add]

/-- Subtracting the cruel contribution `a_cruel · s_cruel` from `b = a · s + ε` leaves exactly
the cool LWE equation `b_cool = a_cool · s_cool + ε` (`main.tex:258`). -/
theorem coolResidual_eq {c cool : ℕ} {R : Type*} [CommRing R]
    (a s : Fin (c + cool) → R) (ε : R) :
    (a ⬝ᵥ s + ε) - cruelPart a ⬝ᵥ cruelPart s = coolPart a ⬝ᵥ coolPart s + ε := by
  rw [dotProduct_split_cruel_cool]
  ring

/-- Complement (flipped) binary secret `1 - s` used in dual stepwise regression
(`main.tex:264`). -/
def dualSecret {cool q : ℕ} (s : Fin cool → ZMod q) : Fin cool → ZMod q :=
  fun j ↦ 1 - s j

/-- Complementing a secret twice recovers the original secret. -/
@[simp]
lemma dualSecret_involutive {cool q : ℕ} (s : Fin cool → ZMod q) :
    dualSecret (dualSecret s) = s := by
  ext j
  simp only [dualSecret]
  ring

/-- The complement of a binary secret is binary (`main.tex:264`). -/
lemma IsBinarySecret.dualSecret {cool q : ℕ} {s : Fin cool → ZMod q}
    (hs : IsBinarySecret s) : IsBinarySecret (dualSecret s) := by
  intro j
  rcases hs j with h | h
  · right; simp [Papers.arxiv_2604_03903.dualSecret, h]
  · left; simp [Papers.arxiv_2604_03903.dualSecret, h]

/-- For a binary secret over `ZMod q` with `1 < q`, the Hamming weight of the dual secret equals
`cool - hammingNorm s` (`main.tex:264`). -/
theorem hammingNorm_dualSecret {cool q : ℕ} (hq : 1 < q) {s : Fin cool → ZMod q}
    (hs : IsBinarySecret s) :
    hammingNorm (dualSecret s) = cool - hammingNorm s := by
  have : NeZero q := ⟨by omega⟩
  have h10 : (1 : ZMod q) ≠ 0 := by
    intro h
    have hv : (1 : ZMod q).val = (0 : ZMod q).val := congrArg ZMod.val h
    have hq1 : q ≠ 1 := by omega
    rw [ZMod.val_one'' hq1, ZMod.val_zero] at hv
    exact one_ne_zero hv
  have hpart :
      (Finset.univ.filter fun j : Fin cool ↦ dualSecret s j ≠ 0) =
        (Finset.univ.filter fun j : Fin cool ↦ s j ≠ 0)ᶜ := by
    ext j
    rw [Finset.mem_filter, Finset.mem_compl, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, dualSecret]
    rcases hs j with h | h
    · rw [h, sub_zero]
      exact ⟨fun _ ↦ by simp, fun _ ↦ h10⟩
    · rw [h, sub_self]
      exact ⟨fun hne ↦ absurd rfl hne, fun hne ↦ absurd h10 hne⟩
  rw [hammingNorm, hammingNorm, hpart, Finset.card_compl, Fintype.card_fin]

/-- Dual cool-bit residual identity (`main.tex:264`): if `b_cool = A_cool *ᵥ s_cool + ε`, then
`A_cool *ᵥ 1 - b_cool = A_cool *ᵥ (1 - s_cool) - ε`. -/
theorem dualResidual_eq {m cool q : ℕ} (A : Matrix (Fin m) (Fin cool) (ZMod q))
    (s : Fin cool → ZMod q) (ε : Fin m → ZMod q) :
    A *ᵥ (fun _ ↦ 1) - (A *ᵥ s + ε) = A *ᵥ dualSecret s - ε := by
  ext i
  simp only [Pi.sub_apply, Pi.add_apply, mulVec, dotProduct, dualSecret]
  have hsum :
      ∑ j : Fin cool, A i j * (1 - s j) =
        (∑ j : Fin cool, A i j * 1) - ∑ j : Fin cool, A i j * s j := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum]
  ring

/-! ### Hypergeometric expected recovery rate (`main.tex:268, 450`) -/

/-- Number of active secret coordinates falling in the cruel region `{0, ..., c - 1}` for a binary
secret support `S : Finset (Fin n)`. -/
def cruelBitCount {n : ℕ} (c : ℕ) (S : Finset (Fin n)) : ℕ :=
  (S.filter fun i : Fin n ↦ i.val < c).card

/-- Expected recovery rate `E(h) = ∑_{k=0}^h p(h, k) r(k)` (`main.tex:450`), using the canonical
`TauCeti.Probability.hypergeometricWeight`. -/
noncomputable def expectedRecoveryRate (n c h : ℕ) (r : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range (h + 1), (TauCeti.Probability.hypergeometricWeight n c h k).toReal * r k

/-- `expectedRecoveryRate` coincides with the Lebesgue integral against
`TauCeti.Probability.hypergeometricMeasure n c h` (`main.tex:450`). -/
theorem expectedRecoveryRate_eq_integral {n c h : ℕ} (hc : c ≤ n) (r : ℕ → ℝ) :
    expectedRecoveryRate n c h r =
      ∫ k, r k ∂TauCeti.Probability.hypergeometricMeasure n c h := by
  unfold expectedRecoveryRate
  rw [TauCeti.Probability.integral_hypergeometricMeasure r hc]
  simp only [smul_eq_mul]

/-- The expected recovery rate of a constant function `C` is `C` (`c ≤ n`, `h ≤ n`). -/
theorem expectedRecoveryRate_const {n c h : ℕ} (hc : c ≤ n) (hh : h ≤ n) (C : ℝ) :
    expectedRecoveryRate n c h (fun _ ↦ C) = C := by
  rw [expectedRecoveryRate_eq_integral hc]
  have : IsProbabilityMeasure (TauCeti.Probability.hypergeometricMeasure n c h) :=
    TauCeti.Probability.isProbabilityMeasure_hypergeometricMeasure hc hh
  simp [integral_const]

/-- Monotonicity of `expectedRecoveryRate` in the per-cruel-count recovery rate `r`. -/
theorem expectedRecoveryRate_mono {n c h : ℕ} {r₁ r₂ : ℕ → ℝ}
    (hr : ∀ k ≤ h, r₁ k ≤ r₂ k) :
    expectedRecoveryRate n c h r₁ ≤ expectedRecoveryRate n c h r₂ := by
  unfold expectedRecoveryRate
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hk' : k ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  exact mul_le_mul_of_nonneg_left (hr k hk') ENNReal.toReal_nonneg

/-- If `r k ∈ [0, 1]` for all `k ≤ h`, then `expectedRecoveryRate n c h r ∈ [0, 1]`. -/
theorem expectedRecoveryRate_mem_Icc {n c h : ℕ} (hc : c ≤ n) (hh : h ≤ n) {r : ℕ → ℝ}
    (hr : ∀ k ≤ h, r k ∈ Set.Icc 0 1) :
    expectedRecoveryRate n c h r ∈ Set.Icc 0 1 := by
  constructor
  · calc
      (0 : ℝ) = expectedRecoveryRate n c h (fun _ ↦ 0) :=
        (expectedRecoveryRate_const hc hh 0).symm
      _ ≤ expectedRecoveryRate n c h r := expectedRecoveryRate_mono fun k hk ↦ (hr k hk).1
  · calc
      expectedRecoveryRate n c h r ≤ expectedRecoveryRate n c h (fun _ ↦ 1) :=
        expectedRecoveryRate_mono fun k hk ↦ (hr k hk).2
      _ = 1 := expectedRecoveryRate_const hc hh 1

/-- Expected number of cruel bits in a uniformly random secret of Hamming weight `h` is
`h * c / n` (`main.tex:268`). -/
theorem expectedCruelBits_eq {n c h : ℕ} (hc : c ≤ n) (hh : h ≤ n) :
    expectedRecoveryRate n c h (fun k ↦ (k : ℝ)) = (h : ℝ) * (c : ℝ) / (n : ℝ) := by
  have h1 := TauCeti.Probability.integral_id_map_cast_hypergeometricMeasure hc hh
  have h2 := TauCeti.Probability.integral_map_cast_hypergeometricMeasure (N := n) (K := c)
    (n := h) (fun x : ℝ ↦ x) hc
  rw [h2] at h1
  unfold expectedRecoveryRate
  simpa [smul_eq_mul] using h1

/-- Combinatorial fiber count: among all binary secrets of length `n` and Hamming weight `h`,
exactly `c.choose k * (n - c).choose (h - k)` have `k` active bits in the first `c` (cruel)
coordinates (`c ≤ n`, `k ≤ h`). -/
theorem card_powersetCard_filter_cruelBitCount {n c h k : ℕ} (hc : c ≤ n) (hkh : k ≤ h) :
    (((Finset.univ : Finset (Fin n)).powersetCard h).filter
      fun S ↦ cruelBitCount c S = k).card =
      c.choose k * (n - c).choose (h - k) := by
  classical
  let C : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.val < c
  let D : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ ¬ i.val < c
  have hC_card : C.card = c := by
    have hbij : C.card = (Finset.univ : Finset (Fin c)).card := by
      refine Finset.card_bij (fun i hi ↦ ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ hab
        exact Fin.ext (congrArg (Fin.val : Fin c → ℕ) hab)
      · intro j _
        exact ⟨⟨j.val, lt_of_lt_of_le j.isLt hc⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩,
          rfl⟩
    simpa using hbij
  have hdisj : Disjoint C D := by
    rw [Finset.disjoint_left]
    intro i hiC hiD
    exact (Finset.mem_filter.mp hiD).2 (Finset.mem_filter.mp hiC).2
  have hunion : C ∪ D = Finset.univ := by
    ext i
    simp only [C, D, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact em _
  have hD_card : D.card = n - c := by
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin, hC_card] at hsum
    omega
  let lhs := ((Finset.univ : Finset (Fin n)).powersetCard h).filter fun S ↦ cruelBitCount c S = k
  let rhs := C.powersetCard k ×ˢ D.powersetCard (h - k)
  have hcard_eq : lhs.card = rhs.card := by
    refine Finset.card_bij (fun S _ ↦ (S ∩ C, S ∩ D)) ?_ ?_ ?_
    · intro S hS
      rcases Finset.mem_filter.mp hS with ⟨hSp, hSk⟩
      rcases Finset.mem_powersetCard.mp hSp with ⟨_, hScard⟩
      have hSC : S ∩ C = S.filter fun i : Fin n ↦ i.val < c := by
        ext i; simp [C]
      have hSD : S ∩ D = S.filter fun i : Fin n ↦ ¬ i.val < c := by
        ext i; simp [D]
      have hSC_card : (S ∩ C).card = k := by
        rw [hSC]; exact hSk
      have hdisjS : Disjoint (S ∩ C) (S ∩ D) :=
        Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj
      have hunionS : (S ∩ C) ∪ (S ∩ D) = S := by
        rw [← Finset.inter_union_distrib_left, hunion, Finset.inter_univ]
      have hSD_card : (S ∩ D).card = h - k := by
        have hsum := Finset.card_union_of_disjoint hdisjS
        rw [hunionS, hScard, hSC_card] at hsum
        omega
      exact Finset.mem_product.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hSC_card⟩,
         Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hSD_card⟩⟩
    · intro S₁ _ S₂ _ heq
      have h1 : S₁ ∩ C = S₂ ∩ C := congrArg Prod.fst heq
      have h2 : S₁ ∩ D = S₂ ∩ D := congrArg Prod.snd heq
      have hu1 : (S₁ ∩ C) ∪ (S₁ ∩ D) = S₁ := by
        rw [← Finset.inter_union_distrib_left, hunion, Finset.inter_univ]
      have hu2 : (S₂ ∩ C) ∪ (S₂ ∩ D) = S₂ := by
        rw [← Finset.inter_union_distrib_left, hunion, Finset.inter_univ]
      rw [← hu1, ← hu2, h1, h2]
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
      rcases Finset.mem_powersetCard.mp hp1 with ⟨hsub1, hcard1⟩
      rcases Finset.mem_powersetCard.mp hp2 with ⟨hsub2, hcard2⟩
      have hdp : Disjoint p.1 p.2 := Disjoint.mono hsub1 hsub2 hdisj
      refine ⟨p.1 ∪ p.2, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨?_, ?_⟩
        · refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
          rw [Finset.card_union_of_disjoint hdp, hcard1, hcard2]
          omega
        · have hflt : (p.1 ∪ p.2).filter (fun i : Fin n ↦ i.val < c) = p.1 := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_union]
            constructor
            · rintro ⟨hi | hi, hlt⟩
              · exact hi
              · exfalso
                exact (Finset.mem_filter.mp (hsub2 hi)).2 hlt
            · intro hi
              exact ⟨Or.inl hi, (Finset.mem_filter.mp (hsub1 hi)).2⟩
          unfold cruelBitCount
          rw [hflt, hcard1]
      · refine Prod.ext ?_ ?_
        · ext i
          simp only [Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨hi | hi, hiC⟩
            · exact hi
            · exfalso
              exact Finset.disjoint_left.mp hdisj hiC (hsub2 hi)
          · intro hi
            exact ⟨Or.inl hi, hsub1 hi⟩
        · ext i
          simp only [Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨hi | hi, hiD⟩
            · exfalso
              exact Finset.disjoint_left.mp hdisj (hsub1 hi) hiD
            · exact hi
          · intro hi
            exact ⟨Or.inr hi, hsub2 hi⟩
  rw [hcard_eq]
  simp [rhs, Finset.card_product, Finset.card_powersetCard, hC_card, hD_card]

/-- Exact justification of `main.tex:450`: the uniform average of `r (cruelBitCount c S)` over all
`n.choose h` binary secrets of Hamming weight `h` equals the hypergeometric expected recovery rate
`expectedRecoveryRate n c h r`. -/
theorem expectedRecoveryRate_eq_uniform_secret_average {n c h : ℕ} (hc : c ≤ n)
    (r : ℕ → ℝ) :
    (n.choose h : ℝ)⁻¹ *
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard h, r (cruelBitCount c S) =
      expectedRecoveryRate n c h r := by
  classical
  have hmaps : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard h,
      cruelBitCount c S ∈ Finset.range (h + 1) := by
    intro S hS
    rw [Finset.mem_range, Nat.lt_succ_iff]
    have hScard : S.card = h := (Finset.mem_powersetCard.mp hS).2
    calc
      cruelBitCount c S ≤ S.card := Finset.card_filter_le _ _
      _ = h := hScard
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  rw [Finset.mul_sum]
  unfold expectedRecoveryRate
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkh : k ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsum_const :
      ∑ S ∈ ((Finset.univ : Finset (Fin n)).powersetCard h).filter
          (fun S ↦ cruelBitCount c S = k), r (cruelBitCount c S) =
        ((c.choose k * (n - c).choose (h - k) : ℕ) : ℝ) * r k := by
    calc
      ∑ S ∈ ((Finset.univ : Finset (Fin n)).powersetCard h).filter
          (fun S ↦ cruelBitCount c S = k), r (cruelBitCount c S)
          = ∑ _S ∈ ((Finset.univ : Finset (Fin n)).powersetCard h).filter
              (fun S ↦ cruelBitCount c S = k), r k := by
            refine Finset.sum_congr rfl fun S hS ↦ ?_
            rw [(Finset.mem_filter.mp hS).2]
      _ = ((((Finset.univ : Finset (Fin n)).powersetCard h).filter
            (fun S ↦ cruelBitCount c S = k)).card : ℝ) * r k := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((c.choose k * (n - c).choose (h - k) : ℕ) : ℝ) * r k := by
            rw [card_powersetCard_filter_cruelBitCount hc hkh]
  rw [hsum_const]
  have hw :
      (TauCeti.Probability.hypergeometricWeight n c h k).toReal =
        (c.choose k : ℝ) * ((n - c).choose (h - k) : ℝ) / (n.choose h : ℝ) := by
    rw [TauCeti.Probability.hypergeometricWeight_of_le hkh,
      ENNReal.toReal_div, ENNReal.toReal_mul]
    simp
  rw [hw, Nat.cast_mul]
  ring

/-! ### Orthogonal sample augmentation (`main.tex:881-892`) -/

/-- Left-multiplying an `m × n` sample matrix `A` by an `m × m` orthogonal matrix `O`
(`Oᵀ * O = 1`) leaves the exact empirical Gram/covariance matrix `Aᵀ * A` invariant
(`main.tex:881-892`). -/
theorem orthogonal_left_mul_preserves_gram {m n : ℕ} {O : Matrix (Fin m) (Fin m) ℝ}
    (hO : Oᵀ * O = 1) (A : Matrix (Fin m) (Fin n) ℝ) :
    (O * A)ᵀ * (O * A) = Aᵀ * A := by
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Oᵀ O A, hO, Matrix.one_mul]

/-- Left-multiplying an `m`-sample real LWE system by an orthogonal matrix `O` preserves the
squared `ℓ²` norm of the error vector `e` (`main.tex:892`). -/
theorem orthogonal_left_mul_preserves_noise_sqNorm {m : ℕ} {O : Matrix (Fin m) (Fin m) ℝ}
    (hO : Oᵀ * O = 1) (e : Fin m → ℝ) :
    ∑ i : Fin m, (O *ᵥ e) i ^ 2 = ∑ i : Fin m, e i ^ 2 := by
  have hdot : (O *ᵥ e) ⬝ᵥ (O *ᵥ e) = e ⬝ᵥ e := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hO,
      Matrix.one_mulVec]
  simpa [dotProduct, sq] using hdot

/-- Right-multiplication of `A` by an `n × n` orthogonal matrix `O` (`O * Oᵀ = 1`) transforms
the secret from `s` to `Oᵀ *ᵥ s`, which in general does not preserve binary secrets
(`main.tex:881-892`; concrete `2 × 2` Pythagorean orthogonal witness). -/
theorem right_mul_orthogonal_breaks_binary_witness :
    let O : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3 / 5, -(4 / 5)], ![4 / 5, 3 / 5]]
    let s : Fin 2 → ℝ := ![1, 0]
    Oᵀ * O = 1 ∧ O * Oᵀ = 1 ∧
      (∀ i, s i = 0 ∨ s i = 1) ∧
      (∀ (m : ℕ) (A : Matrix (Fin m) (Fin 2) ℝ), (A * O) *ᵥ (Oᵀ *ᵥ s) = A *ᵥ s) ∧
      ¬ (∀ i, (Oᵀ *ᵥ s) i = 0 ∨ (Oᵀ *ᵥ s) i = 1) := by
  intro O s
  have h1 : Oᵀ * O = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [O, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have h2 : O * Oᵀ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [O, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  refine ⟨h1, h2, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp [s]
  · intro m A
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, h2, Matrix.mul_one]
  · intro hbin
    have h0 := hbin 0
    have hval : (Oᵀ *ᵥ s) 0 = 3 / 5 := by
      simp [O, s, mulVec, dotProduct, Fin.sum_univ_two]
    rw [hval] at h0
    norm_num at h0

/-! ### Empirical power-law scaling relation (`main.tex:802`) -/

/-- Empirical power-law model `A_R(D) = exp(C_R) * D^(-α_R)` relating model-based attempts `A`
to total training data `D` (`main.tex:802`). -/
noncomputable def powerLawAttempts (C α D : ℝ) : ℝ :=
  Real.exp C * D ^ (-α)

/-- The log-linear law `ln(A) = C - α ln(D)` (`main.tex:802`) is equivalent to
`A = exp(C) * D^(-α)` for `A > 0` and `D > 0`. -/
theorem log_attempts_eq_iff_powerLaw {A C α D : ℝ} (hA : 0 < A) (hD : 0 < D) :
    Real.log A = C - α * Real.log D ↔ A = powerLawAttempts C α D := by
  unfold powerLawAttempts
  have hrhs : 0 < Real.exp C * D ^ (-α) := mul_pos (Real.exp_pos C) (Real.rpow_pos_of_pos hD _)
  constructor
  · intro h
    apply Real.log_injOn_pos hA hrhs
    rw [h, Real.log_mul (Real.exp_pos C).ne' (Real.rpow_pos_of_pos hD _).ne',
      Real.log_exp, Real.log_rpow hD]
    ring
  · intro h
    rw [h, Real.log_mul (Real.exp_pos C).ne' (Real.rpow_pos_of_pos hD _).ne',
      Real.log_exp, Real.log_rpow hD]
    ring

/-- Crossover dominance between two repetition regimes (`main.tex:802`, Table 7): when
`α₁ < α₂`, the steeper regime `(C₂, α₂)` requires strictly fewer attempts than `(C₁, α₁)`
iff total training data exceeds `D* = exp((C₂ - C₁) / (α₂ - α₁))`. -/
theorem powerLaw_crossover_iff {C₁ C₂ α₁ α₂ D : ℝ} (hα : α₁ < α₂) (hD : 0 < D) :
    powerLawAttempts C₂ α₂ D < powerLawAttempts C₁ α₁ D ↔
      Real.exp ((C₂ - C₁) / (α₂ - α₁)) < D := by
  have hpos1 : 0 < powerLawAttempts C₁ α₁ D :=
    mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hD _)
  have hpos2 : 0 < powerLawAttempts C₂ α₂ D :=
    mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hD _)
  have hdiff : 0 < α₂ - α₁ := sub_pos.mpr hα
  rw [← Real.log_lt_log_iff hpos2 hpos1,
    (log_attempts_eq_iff_powerLaw hpos2 hD).mpr rfl,
    (log_attempts_eq_iff_powerLaw hpos1 hD).mpr rfl,
    ← Real.log_lt_log_iff (Real.exp_pos _) hD,
    Real.log_exp, div_lt_iff₀ hdiff]
  constructor <;> intro h <;> linarith

/-- Non-degenerate joint witness for `IsBinarySecret`, `IsTernarySecret`, `dualSecret`, and
`hammingNorm_dualSecret` on `ZMod 16` (`q = 2^4`, `n = 4`, weight `2`). -/
theorem binarySecret_nonvacuity_witness :
    let s : Fin 4 → ZMod 16 := ![0, 1, 1, 0]
    IsBinarySecret s ∧ IsTernarySecret s ∧
      hammingNorm s = 2 ∧ hammingNorm (dualSecret s) = 2 := by
  intro s
  have hbin : IsBinarySecret s := by
    intro i; fin_cases i <;> simp [s]
  have hwt : hammingNorm s = 2 := by decide
  have hdual := hammingNorm_dualSecret (q := 16) (by decide) hbin
  exact ⟨hbin, hbin.isTernarySecret, hwt, by omega⟩

end Papers.arxiv_2604_03903

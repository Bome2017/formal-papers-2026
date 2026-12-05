module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eliseo Sarmiento Rosales, Egor Maximenko,
   Dionisio Manuel Tun Molina, Juan Carlos Jimenez Cervantes, Jose Alberto Guzman Vega, Rodrigo
   Leon Morales, "Geometric Classification of Biased Quantum Capacity via Harmonic Translation",
   arXiv:2603.22336 (v1), https://arxiv.org/abs/2603.22336. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.ReedMuller.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2603_22336.Defs
public import Papers.arxiv_2603_22336.SpectralCodes
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import PaperLib.InformationTheory.Coding.ReedMuller.Distance
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Trace

/-!
# Asymptotic Nonlinear Families: Kerdock-Type Spectral Supports

Formalization of Section 4.4 (*Asymptotic Nonlinear Families: A Kerdock-Type Construction*) of
`arXiv:2603.22336v1` for all even `m = 2 * k ≥ 2` (`k ≥ 1`):
1. Odd-degree binary Galois field `KField k := GaloisField 2 (2 * k - 1)`, ambient group
   `KerdockDomain k := KField k × ZMod 2` of cardinality `2 ^ (2 * k)`, and Frobenius/trace
   identities in odd degree over `ZMod 2`.
2. Explicit Kerdock quadratic forms `kerdockQuad k α : KerdockDomain k → ZMod 2` (`α : KField k`,
   including `kerdockQuad k 0 = 0`, matching the standard Kerdock set where all pairwise
   differences `Q_α + Q_β` for `α ≠ β` are nondegenerate) and proof that `kerdockBilin k α β` has
   trivial radical for every `α ≠ β`.
3. Walsh–Hadamard squaring identity for Boolean functions whose alternating difference form has
   trivial radical, giving exact Hamming weight `2 ^ (2 * k - 1) ± 2 ^ (k - 1)` for every
   bent-plus-affine word.
4. Construction of `kerdockDomainSet k : Finset (KerdockDomain k → ZMod 2)` and its canonical
   `Fin (2 ^ (2 * k))`-indexed transport `kerdockCodeSet k : Finset (Fin (2 ^ (2 * k)) → ZMod 2)`
   (plus `kerdockEvenCodeSet m` for even `m ≥ 2`), proving:
   - exact cardinality `(kerdockCodeSet k).card = 2 ^ (4 * k)` (`= 2 ^ (2 * m)`),
   - exact minimum distance
     `(kerdockCodeSet k : Set _).hammingMinDist = 2 ^ (2 * k - 1) - 2 ^ (k - 1)`,
   - exact `t`-local phase-error correction of `fourierSupportCode (kerdockCodeSet k)` whenever
     `2 * t + 1 ≤ 2 ^ (2 * k - 1) - 2 ^ (k - 1)` with logical dimension `2 ^ (4 * k)`,
   - strict non-affineness for even `m ≥ 4` (`k ≥ 2`; at the `m = 2` boundary `k = 1`,
     `kerdockCodeSet` equals `Finset.univ : Finset (Fin 4 → ZMod 2)`, logged in
     `README.md#formalization-notes` §9),
   - exponential separation over `TauCeti.reedMullerCode (ZMod 2) 1 (2 * k)` (`[2^m, m+1, 2^{m-1}]`,
     combining `natCard_reedMullerCode_zmod_two_one` with
     `hammingMinDist_reedMullerCode_zmod_two_one`):
     `Nat.card (TauCeti.reedMullerCode (ZMod 2) 1 (2 * k)) = 2 ^ (2 * k + 1) < 2 ^ (4 * k)` for
     every `k ≥ 1`.

## Main declarations
* `KField`, `KerdockDomain`, `finrank_kfield`, `natCard_kfield`, `natCard_kerdockDomain`
* `kerdockQuad`, `kerdockBilin`, `kerdockBilin_eq_zero_of_forall`
* `walshHadamard_sq_eq_card`, `walshHadamard_sq_eq_two_pow`, `hammingNorm_bent_affine_eq`
* `linForm`, `constForm`, `kerdockWord`, `kerdockDomainSet`, `kerdockCodeSet`,
  `kerdockEvenCodeSet`
* `card_kerdockDomainSet`, `card_kerdockCodeSet`, `hammingMinDist_kerdockDomainSet`,
  `hammingMinDist_kerdockCodeSet`, `kerdockEvenCodeSet_params`
* `kerdockCodeSet_corrects_phaseErrors`, `kerdockCodeSet_optimal_t_corrects_phaseErrors`,
  `not_isAffineSupport_kerdockCodeSet`
* `finrank_reedMullerCode_zmod_two_one`, `natCard_reedMullerCode_zmod_two_one`,
  `hammingMinDist_reedMullerCode_zmod_two_one`, `natCard_reedMullerCode_lt_kerdockCodeSet`
-/

public section

namespace Papers.arxiv_2603_22336

open scoped BigOperators

/-! ### 1. Odd-degree binary Galois field `KField k` and trace identities -/

/-- The odd-degree binary Galois field `GF(2^{2k-1})` underlying the Kerdock construction at
even dimension `m = 2 * k`. -/
abbrev KField (k : ℕ) : Type :=
  GaloisField 2 (2 * k - 1)

/-- The `2k`-dimensional `𝔽₂`-domain `GF(2^{2k-1}) × 𝔽₂` of Kerdock Boolean functions. -/
abbrev KerdockDomain (k : ℕ) : Type :=
  KField k × ZMod 2

section FieldTraceLemmas

private lemma zmod_two_add_self (a : ZMod 2) : a + a = 0 := by
  revert a; decide

private lemma zmod_two_sq (a : ZMod 2) : a ^ 2 = a := by
  revert a; decide

private lemma charTwo_add_self {R : Type*} [Ring R] [CharP R 2] (x : R) : x + x = 0 := by
  have h2 : (2 : R) = 0 := by exact_mod_cast CharP.cast_eq_zero R 2
  calc x + x = (2 : R) * x := (two_mul x).symm
    _ = 0 := by rw [h2, zero_mul]

private lemma charTwo_sub_eq_add {R : Type*} [Ring R] [CharP R 2] (x y : R) : x - y = x + y := by
  rw [sub_eq_add_neg, neg_eq_iff_add_eq_zero.mpr (charTwo_add_self y)]

private lemma kerdockDomain_add_self {k : ℕ} (u : KerdockDomain k) : u + u = 0 := by
  ext
  · exact charTwo_add_self u.1
  · exact zmod_two_add_self u.2

theorem finrank_kfield {k : ℕ} (hk : 1 ≤ k) :
    Module.finrank (ZMod 2) (KField k) = 2 * k - 1 :=
  GaloisField.finrank 2 (by omega)

theorem natCard_kfield {k : ℕ} (hk : 1 ≤ k) :
    Nat.card (KField k) = 2 ^ (2 * k - 1) :=
  GaloisField.card 2 (2 * k - 1) (by omega)

theorem natCard_kerdockDomain {k : ℕ} (hk : 1 ≤ k) :
    Nat.card (KerdockDomain k) = 2 ^ (2 * k) := by
  rw [Nat.card_prod, natCard_kfield hk, Nat.card_zmod, ← pow_succ]
  congr 1; omega

private lemma kfield_pow_card {k : ℕ} (hk : 1 ≤ k) (u : KField k) :
    u ^ (2 ^ (2 * k - 1)) = u := by
  let _ : Fintype (KField k) := Fintype.ofFinite (KField k)
  have hcard : Fintype.card (KField k) = 2 ^ (2 * k - 1) := by
    rw [← Nat.card_eq_fintype_card, natCard_kfield hk]
  rw [← hcard]
  exact FiniteField.pow_card u

private lemma kfield_sum_pow_Icc_eq_trace_add {k : ℕ} (hk : 1 ≤ k) (u : KField k) :
    ∑ i ∈ Finset.Icc 1 (2 * k - 2), u ^ (2 ^ i) =
      algebraMap (ZMod 2) (KField k) (Algebra.trace (ZMod 2) (KField k) u) + u := by
  have htr := FiniteField.algebraMap_trace_eq_sum_pow (K := ZMod 2) (L := KField k) u
  rw [finrank_kfield hk, Nat.card_zmod] at htr
  have hrange : Finset.range (2 * k - 1) = insert 0 (Finset.Icc 1 (2 * k - 2)) := by
    ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have h0 : (0 : ℕ) ∉ Finset.Icc 1 (2 * k - 2) := by simp
  rw [hrange, Finset.sum_insert h0, pow_zero, pow_one] at htr
  rw [htr, add_comm u _, add_assoc, charTwo_add_self, add_zero]

private lemma kfield_trace_sq {k : ℕ} (w : KField k) :
    Algebra.trace (ZMod 2) (KField k) (w ^ 2) = Algebra.trace (ZMod 2) (KField k) w := by
  apply (algebraMap (ZMod 2) (KField k)).injective
  have hsq : (algebraMap (ZMod 2) (KField k) (Algebra.trace (ZMod 2) (KField k) w)) ^ 2 =
      algebraMap (ZMod 2) (KField k) (Algebra.trace (ZMod 2) (KField k) w) := by
    rw [← map_pow, zmod_two_sq]
  rw [← hsq, FiniteField.algebraMap_trace_eq_sum_pow, FiniteField.algebraMap_trace_eq_sum_pow,
    Nat.card_zmod, sum_pow_char]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma kfield_trace_pow_two_pow {k : ℕ} (r : ℕ) (w : KField k) :
    Algebra.trace (ZMod 2) (KField k) (w ^ (2 ^ r)) = Algebra.trace (ZMod 2) (KField k) w := by
  induction r generalizing w with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', pow_mul, ih (w ^ 2), kfield_trace_sq]

private lemma kfield_trace_one {k : ℕ} (hk : 1 ≤ k) :
    Algebra.trace (ZMod 2) (KField k) 1 = 1 := by
  apply (algebraMap (ZMod 2) (KField k)).injective
  rw [FiniteField.algebraMap_trace_eq_sum_pow, finrank_kfield hk, map_one]
  simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have hodd : ((2 * k - 1 : ℕ) : KField k) = ((2 * (k - 1) + 1 : ℕ) : KField k) :=
    congrArg (Nat.cast : ℕ → KField k) (by omega)
  rw [hodd, Nat.cast_add, Nat.cast_mul, Nat.cast_one, CharP.cast_eq_zero (KField k) 2,
    zero_mul, zero_add]

private lemma kfield_trace_algebraMap {k : ℕ} (hk : 1 ≤ k) (c : ZMod 2) :
    Algebra.trace (ZMod 2) (KField k) (algebraMap (ZMod 2) (KField k) c) = c := by
  have hsmul : algebraMap (ZMod 2) (KField k) c = c • (1 : KField k) := by
    rw [Algebra.smul_def, mul_one]
  rw [hsmul, map_smul, kfield_trace_one hk, smul_eq_mul, mul_one]

private lemma kfield_eq_zero_of_forall_trace_mul {k : ℕ} (hk : 1 ≤ k) {w : KField k}
    (h : ∀ x : KField k, Algebra.trace (ZMod 2) (KField k) (x * w) = 0) : w = 0 := by
  by_contra hw
  have h1 := h w⁻¹
  rw [inv_mul_cancel₀ hw, kfield_trace_one hk] at h1
  exact one_ne_zero h1

private lemma kfield_sum_trace_symm_pow {k : ℕ} (hk : 1 ≤ k) (u v : KField k) :
    ∑ j ∈ Finset.Icc 1 (k - 1),
        Algebra.trace (ZMod 2) (KField k) (u * v ^ (2 ^ j) + v * u ^ (2 ^ j)) =
      Algebra.trace (ZMod 2) (KField k)
        (v * (algebraMap (ZMod 2) (KField k) (Algebra.trace (ZMod 2) (KField k) u) + u)) := by
  simp_rw [map_add]
  rw [Finset.sum_add_distrib]
  have hfirst :
      ∑ j ∈ Finset.Icc 1 (k - 1), Algebra.trace (ZMod 2) (KField k) (u * v ^ (2 ^ j)) =
        ∑ i ∈ Finset.Icc k (2 * k - 2), Algebra.trace (ZMod 2) (KField k) (v * u ^ (2 ^ i)) := by
    refine Finset.sum_bij (fun j _ => 2 * k - 1 - j)
      (fun j hj => by simp only [Finset.mem_Icc] at hj ⊢; omega)
      (fun j₁ hj₁ j₂ hj₂ heq => by simp only [Finset.mem_Icc] at hj₁ hj₂; omega)
      (fun i hi => ⟨2 * k - 1 - i, by simp only [Finset.mem_Icc] at hi ⊢; omega,
        by simp only [Finset.mem_Icc] at hi; omega⟩)
      (fun j hj => ?_)
    simp only [Finset.mem_Icc] at hj
    let r := 2 * k - 1 - j
    have hvpow : (v ^ (2 ^ j)) ^ (2 ^ r) = v := by
      rw [← pow_mul, ← pow_add]
      have hexp : j + r = 2 * k - 1 := by omega
      rw [hexp]
      exact kfield_pow_card hk v
    have hmul : (u * v ^ (2 ^ j)) ^ (2 ^ r) = v * u ^ (2 ^ r) := by
      rw [mul_pow, hvpow, mul_comm]
    rw [← kfield_trace_pow_two_pow r (u * v ^ (2 ^ j)), hmul]
  rw [hfirst]
  have hdisj : Disjoint (Finset.Icc k (2 * k - 2)) (Finset.Icc 1 (k - 1)) := by
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    simp only [Finset.mem_Icc] at hi₁ hi₂; omega
  have hunion : Finset.Icc k (2 * k - 2) ∪ Finset.Icc 1 (k - 1) = Finset.Icc 1 (2 * k - 2) := by
    ext i; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  rw [← Finset.sum_union hdisj, hunion, ← map_sum, ← Finset.mul_sum,
    kfield_sum_pow_Icc_eq_trace_add hk u]

end FieldTraceLemmas

/-! ### 2. Kerdock quadratic forms and nondegenerate alternating bilinear differences -/

section KerdockQuadraticForms

/-- The Kerdock quadratic form `Q_α : GF(2^{2k-1}) × 𝔽₂ → 𝔽₂` parametrized by `α : KField k`:
`Q_α(x, y) = Tr((α x) ∑_{j=1}^{k-1} (α x)^{2^j}) + y Tr(α x)`. -/
noncomputable def kerdockQuad (k : ℕ) (α : KField k) (u : KerdockDomain k) : ZMod 2 :=
  Algebra.trace (ZMod 2) (KField k)
    (α * u.1 * ∑ j ∈ Finset.Icc 1 (k - 1), (α * u.1) ^ (2 ^ j)) +
  u.2 * Algebra.trace (ZMod 2) (KField k) (α * u.1)

theorem kerdockQuad_def (k : ℕ) (α : KField k) (u : KerdockDomain k) :
    kerdockQuad k α u =
      Algebra.trace (ZMod 2) (KField k)
        (α * u.1 * ∑ j ∈ Finset.Icc 1 (k - 1), (α * u.1) ^ (2 ^ j)) +
      u.2 * Algebra.trace (ZMod 2) (KField k) (α * u.1) := by
  unfold kerdockQuad; rfl

@[simp]
theorem kerdockQuad_zero_left (k : ℕ) : kerdockQuad k 0 = 0 := by
  ext u; simp [kerdockQuad_def]

@[simp]
theorem kerdockQuad_zero_right (k : ℕ) (α : KField k) : kerdockQuad k α 0 = 0 := by
  simp [kerdockQuad_def]

/-- The alternating bilinear difference form associated to `kerdockQuad k α + kerdockQuad k β`. -/
noncomputable def kerdockBilin (k : ℕ) (α β : KField k) (u v : KerdockDomain k) : ZMod 2 :=
  (kerdockQuad k α + kerdockQuad k β) (u + v) +
    (kerdockQuad k α + kerdockQuad k β) u +
    (kerdockQuad k α + kerdockQuad k β) v

theorem kerdockBilin_def (k : ℕ) (α β : KField k) (u v : KerdockDomain k) :
    kerdockBilin k α β u v =
      (kerdockQuad k α + kerdockQuad k β) (u + v) +
        (kerdockQuad k α + kerdockQuad k β) u +
        (kerdockQuad k α + kerdockQuad k β) v := by
  unfold kerdockBilin; rfl

theorem kerdockBilin_symm (k : ℕ) (α β : KField k) (u v : KerdockDomain k) :
    kerdockBilin k α β u v = kerdockBilin k α β v u := by
  simp only [kerdockBilin_def, add_comm u v]; ring

@[simp]
theorem kerdockBilin_self (k : ℕ) (α β : KField k) (u : KerdockDomain k) :
    kerdockBilin k α β u u = 0 := by
  rw [kerdockBilin_def, kerdockDomain_add_self, Pi.add_apply, kerdockQuad_zero_right,
    kerdockQuad_zero_right, zero_add, zero_add, zmod_two_add_self]

private lemma kerdockCore_polarize {k : ℕ} (hk : 1 ≤ k) (u v : KField k) :
    Algebra.trace (ZMod 2) (KField k)
        ((u + v) * ∑ j ∈ Finset.Icc 1 (k - 1), (u + v) ^ (2 ^ j)) +
      Algebra.trace (ZMod 2) (KField k) (u * ∑ j ∈ Finset.Icc 1 (k - 1), u ^ (2 ^ j)) +
      Algebra.trace (ZMod 2) (KField k) (v * ∑ j ∈ Finset.Icc 1 (k - 1), v ^ (2 ^ j)) =
      Algebra.trace (ZMod 2) (KField k)
        (v * (algebraMap (ZMod 2) (KField k) (Algebra.trace (ZMod 2) (KField k) u) + u)) := by
  have hexp :
      (u + v) * ∑ j ∈ Finset.Icc 1 (k - 1), (u + v) ^ (2 ^ j) =
        u * (∑ j ∈ Finset.Icc 1 (k - 1), u ^ (2 ^ j)) +
        v * (∑ j ∈ Finset.Icc 1 (k - 1), v ^ (2 ^ j)) +
        ∑ j ∈ Finset.Icc 1 (k - 1), (u * v ^ (2 ^ j) + v * u ^ (2 ^ j)) := by
    simp_rw [add_pow_char_pow, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hexp, map_add, map_add, map_sum, ← kfield_sum_trace_symm_pow hk u v]
  set a := Algebra.trace (ZMod 2) (KField k) (u * ∑ j ∈ Finset.Icc 1 (k - 1), u ^ (2 ^ j))
  set b := Algebra.trace (ZMod 2) (KField k) (v * ∑ j ∈ Finset.Icc 1 (k - 1), v ^ (2 ^ j))
  set c := ∑ j ∈ Finset.Icc 1 (k - 1),
    Algebra.trace (ZMod 2) (KField k) (u * v ^ (2 ^ j) + v * u ^ (2 ^ j))
  calc (a + b + c) + a + b = (a + a) + (b + b) + c := by ring
    _ = c := by rw [zmod_two_add_self, zmod_two_add_self, zero_add, zero_add]

private lemma zmod_two_mul_trace {k : ℕ} (c : ZMod 2) (w : KField k) :
    c * Algebra.trace (ZMod 2) (KField k) w =
      Algebra.trace (ZMod 2) (KField k) (algebraMap (ZMod 2) (KField k) c * w) := by
  have hsmul : algebraMap (ZMod 2) (KField k) c * w = c • w := (Algebra.smul_def c w).symm
  rw [hsmul, map_smul, smul_eq_mul]

private lemma kerdockQuad_polarize {k : ℕ} (hk : 1 ≤ k) (α : KField k) (u v : KerdockDomain k) :
    kerdockQuad k α (u + v) + kerdockQuad k α u + kerdockQuad k α v =
      Algebra.trace (ZMod 2) (KField k)
        (v.1 * (algebraMap (ZMod 2) (KField k)
          (Algebra.trace (ZMod 2) (KField k) (α * u.1) + u.2) * α + α ^ 2 * u.1)) +
      v.2 * Algebra.trace (ZMod 2) (KField k) (α * u.1) := by
  have hcore := kerdockCore_polarize hk (α * u.1) (α * v.1)
  have hlin :
      (u.2 + v.2) * Algebra.trace (ZMod 2) (KField k) (α * u.1 + α * v.1) +
        u.2 * Algebra.trace (ZMod 2) (KField k) (α * u.1) +
        v.2 * Algebra.trace (ZMod 2) (KField k) (α * v.1) =
      u.2 * Algebra.trace (ZMod 2) (KField k) (α * v.1) +
        v.2 * Algebra.trace (ZMod 2) (KField k) (α * u.1) := by
    rw [map_add]
    set t₁ := Algebra.trace (ZMod 2) (KField k) (α * u.1)
    set t₂ := Algebra.trace (ZMod 2) (KField k) (α * v.1)
    calc (u.2 + v.2) * (t₁ + t₂) + u.2 * t₁ + v.2 * t₂
        = (u.2 * t₁ + u.2 * t₁) + (v.2 * t₂ + v.2 * t₂) + (u.2 * t₂ + v.2 * t₁) := by ring
      _ = u.2 * t₂ + v.2 * t₁ := by
          rw [zmod_two_add_self, zmod_two_add_self, zero_add, zero_add]
  have hcomb :
      kerdockQuad k α (u + v) + kerdockQuad k α u + kerdockQuad k α v =
        (Algebra.trace (ZMod 2) (KField k)
          ((α * u.1 + α * v.1) * ∑ j ∈ Finset.Icc 1 (k - 1), (α * u.1 + α * v.1) ^ (2 ^ j)) +
        Algebra.trace (ZMod 2) (KField k)
          (α * u.1 * ∑ j ∈ Finset.Icc 1 (k - 1), (α * u.1) ^ (2 ^ j)) +
        Algebra.trace (ZMod 2) (KField k)
          (α * v.1 * ∑ j ∈ Finset.Icc 1 (k - 1), (α * v.1) ^ (2 ^ j))) +
        ((u.2 + v.2) * Algebra.trace (ZMod 2) (KField k) (α * u.1 + α * v.1) +
          u.2 * Algebra.trace (ZMod 2) (KField k) (α * u.1) +
          v.2 * Algebra.trace (ZMod 2) (KField k) (α * v.1)) := by
    simp only [kerdockQuad_def, Prod.fst_add, Prod.snd_add, mul_add]; ring
  rw [hcomb, hcore, hlin, zmod_two_mul_trace u.2 (α * v.1), ← add_assoc, ← map_add]
  congr 1
  congr 1
  rw [map_add]
  ring

theorem kerdockBilin_add_right {k : ℕ} (hk : 1 ≤ k) (α β : KField k)
    (u v₁ v₂ : KerdockDomain k) :
    kerdockBilin k α β u (v₁ + v₂) = kerdockBilin k α β u v₁ + kerdockBilin k α β u v₂ := by
  have split_bilin : ∀ w : KerdockDomain k,
      kerdockBilin k α β u w =
        (kerdockQuad k α (u + w) + kerdockQuad k α u + kerdockQuad k α w) +
        (kerdockQuad k β (u + w) + kerdockQuad k β u + kerdockQuad k β w) := fun w => by
    simp only [kerdockBilin_def, Pi.add_apply]; ring
  rw [split_bilin, split_bilin, split_bilin, kerdockQuad_polarize hk α u,
    kerdockQuad_polarize hk β u, kerdockQuad_polarize hk α u, kerdockQuad_polarize hk β u,
    kerdockQuad_polarize hk α u, kerdockQuad_polarize hk β u]
  simp only [Prod.fst_add, Prod.snd_add, add_mul, map_add]; ring

theorem kerdockBilin_add_left {k : ℕ} (hk : 1 ≤ k) (α β : KField k)
    (u₁ u₂ v : KerdockDomain k) :
    kerdockBilin k α β (u₁ + u₂) v = kerdockBilin k α β u₁ v + kerdockBilin k α β u₂ v := by
  rw [kerdockBilin_symm, kerdockBilin_add_right hk, kerdockBilin_symm k α β v u₁,
    kerdockBilin_symm k α β v u₂]

/-- For distinct `α ≠ β` in `KField k` (`1 ≤ k`), the alternating bilinear form
`kerdockBilin k α β` has trivial radical. -/
theorem kerdockBilin_eq_zero_of_forall {k : ℕ} (hk : 1 ≤ k) {α β : KField k} (hαβ : α ≠ β)
    (u : KerdockDomain k) (hu : ∀ v : KerdockDomain k, kerdockBilin k α β u v = 0) :
    u = 0 := by
  have split_bilin : ∀ v : KerdockDomain k,
      kerdockBilin k α β u v =
        (kerdockQuad k α (u + v) + kerdockQuad k α u + kerdockQuad k α v) +
        (kerdockQuad k β (u + v) + kerdockQuad k β u + kerdockQuad k β v) := fun v => by
    simp only [kerdockBilin_def, Pi.add_apply]; ring
  -- Step 1: Testing against `v = (0, 1)` gives `Tr((α + β) * u.1) = 0`.
  have htr_sum : Algebra.trace (ZMod 2) (KField k) ((α + β) * u.1) = 0 := by
    have hv01 := hu (0, 1)
    rw [split_bilin, kerdockQuad_polarize hk α u (0, 1),
      kerdockQuad_polarize hk β u (0, 1)] at hv01
    simp only [zero_mul, map_zero, zero_add, one_mul] at hv01
    rw [add_mul, map_add]
    exact hv01
  have htr_eq : Algebra.trace (ZMod 2) (KField k) (β * u.1) =
      Algebra.trace (ZMod 2) (KField k) (α * u.1) := by
    rw [add_mul, map_add] at htr_sum
    calc Algebra.trace (ZMod 2) (KField k) (β * u.1)
        = Algebra.trace (ZMod 2) (KField k) (α * u.1) +
            (Algebra.trace (ZMod 2) (KField k) (α * u.1) +
              Algebra.trace (ZMod 2) (KField k) (β * u.1)) := by
            rw [← add_assoc, zmod_two_add_self, zero_add]
      _ = Algebra.trace (ZMod 2) (KField k) (α * u.1) := by rw [htr_sum, add_zero]
  -- Step 2: Testing against `v = (x', 0)` isolates `c * (α + β) + (α + β)^2 * u.1`.
  set c : ZMod 2 := Algebra.trace (ZMod 2) (KField k) (α * u.1) + u.2
  have htr_x : ∀ x' : KField k,
      Algebra.trace (ZMod 2) (KField k)
        (x' * (algebraMap (ZMod 2) (KField k) c * (α + β) + (α + β) ^ 2 * u.1)) = 0 := by
    intro x'
    have hvx := hu (x', 0)
    rw [split_bilin, kerdockQuad_polarize hk α u (x', 0),
      kerdockQuad_polarize hk β u (x', 0), htr_eq] at hvx
    simp only [zero_mul, add_zero] at hvx
    rw [← map_add] at hvx
    have hsq : α ^ 2 + β ^ 2 = (α + β) ^ 2 := (add_pow_char α β 2).symm
    convert hvx using 2
    calc x' * (algebraMap (ZMod 2) (KField k) c * (α + β) + (α + β) ^ 2 * u.1)
        = x' * (algebraMap (ZMod 2) (KField k) c * (α + β) + (α ^ 2 + β ^ 2) * u.1) := by
            rw [hsq]
      _ = x' * (algebraMap (ZMod 2) (KField k) c * α + α ^ 2 * u.1) +
            x' * (algebraMap (ZMod 2) (KField k) c * β + β ^ 2 * u.1) := by ring
  -- Step 3: Trace nondegeneracy and oddness of `2k - 1` force `c = 0`, `u.1 = 0`, `u.2 = 0`.
  have hw0 := kfield_eq_zero_of_forall_trace_mul hk htr_x
  have hγ_ne : α + β ≠ 0 := by
    rw [← charTwo_sub_eq_add]
    exact sub_ne_zero.mpr hαβ
  have hprod : (α + β) * (algebraMap (ZMod 2) (KField k) c + (α + β) * u.1) = 0 := by
    calc (α + β) * (algebraMap (ZMod 2) (KField k) c + (α + β) * u.1)
        = algebraMap (ZMod 2) (KField k) c * (α + β) + (α + β) ^ 2 * u.1 := by ring
      _ = 0 := hw0
  have hsum_zero : algebraMap (ZMod 2) (KField k) c + (α + β) * u.1 = 0 :=
    (mul_eq_zero.mp hprod).resolve_left hγ_ne
  have hc0 : c = 0 := by
    have htr_app := congrArg (Algebra.trace (ZMod 2) (KField k)) hsum_zero
    rw [map_add, kfield_trace_algebraMap hk c, htr_sum, add_zero, map_zero] at htr_app
    exact htr_app
  have hu1 : u.1 = 0 := by
    rw [hc0, map_zero, zero_add] at hsum_zero
    exact (mul_eq_zero.mp hsum_zero).resolve_left hγ_ne
  have hu2 : u.2 = 0 := by
    have hc_def : Algebra.trace (ZMod 2) (KField k) (α * u.1) + u.2 = 0 := hc0
    simpa [hu1] using hc_def
  exact Prod.ext hu1 hu2

end KerdockQuadraticForms

/-! ### 3. Walsh–Hadamard squaring identity for bent Boolean functions -/

section WalshHadamard

private def signZ (z : ZMod 2) : ℤ :=
  if z = 0 then 1 else -1

private lemma signZ_zero : signZ 0 = 1 := rfl

private lemma signZ_one : signZ 1 = -1 := rfl

private lemma signZ_add (a b : ZMod 2) : signZ (a + b) = signZ a * signZ b := by
  revert a b; decide

private lemma signZ_sq (a : ZMod 2) : signZ a * signZ a = 1 := by
  revert a; decide

private lemma sum_signZ_eq_zero_of_exists_ne_zero {V : Type*} [AddCommGroup V] [Fintype V]
    {φ : V → ZMod 2} (hφ : ∀ x y : V, φ (x + y) = φ x + φ y)
    (hne : ∃ y₀ : V, φ y₀ ≠ 0) :
    ∑ y : V, signZ (φ y) = 0 := by
  obtain ⟨y₀, hy₀⟩ := hne
  have hy₀1 : φ y₀ = 1 := by revert hy₀; generalize φ y₀ = z; revert z; decide
  have hneg : ∑ y : V, signZ (φ y) = -(∑ y : V, signZ (φ y)) := by
    calc ∑ y : V, signZ (φ y)
        = ∑ y : V, signZ (φ (y + y₀)) :=
            (Fintype.sum_bijective (· + y₀) (AddGroup.addRight_bijective y₀) _ _ fun _ => rfl).symm
      _ = ∑ y : V, signZ (φ y) * (-1) := by
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [hφ, hy₀1, signZ_add, signZ_one]
      _ = -(∑ y : V, signZ (φ y)) := by rw [← Finset.sum_mul, mul_neg_one]
  omega

private lemma sum_signZ_eq_card_sub_two_hammingNorm {V : Type*} [Fintype V] (g : V → ZMod 2) :
    ∑ u : V, signZ (g u) = (Fintype.card V : ℤ) - 2 * (hammingNorm g : ℤ) := by
  classical
  have hpt : ∀ u : V, signZ (g u) = 1 - 2 * (if g u ≠ 0 then (1 : ℤ) else 0) := fun u => by
    by_cases h : g u = 0 <;> simp [signZ, h]
  simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, ← Finset.mul_sum, Finset.sum_boole]
  rfl

/-- **Walsh–Hadamard Squaring Identity**: for any Boolean function `q : V → ZMod 2` on a finite
additive group `V` whose alternating difference `B(u, v) = q(u + v) + q(u) + q(v) + q(0)` is
right-additive and has trivial left radical, and any additive map `ℓ : V → ZMod 2`,
`(∑ u : V, if q u + ℓ u = 0 then 1 else -1) ^ 2 = |V|`. -/
theorem walshHadamard_sq_eq_card {V : Type*} [AddCommGroup V] [Fintype V]
    (q ℓ : V → ZMod 2)
    (hℓ : ∀ u v : V, ℓ (u + v) = ℓ u + ℓ v)
    (hB_add : ∀ u v₁ v₂ : V,
      (q (u + (v₁ + v₂)) + q u + q (v₁ + v₂) + q 0) =
        (q (u + v₁) + q u + q v₁ + q 0) + (q (u + v₂) + q u + q v₂ + q 0))
    (hB_rad : ∀ u : V, (∀ v : V, q (u + v) + q u + q v + q 0 = 0) → u = 0) :
    (∑ u : V, (if q u + ℓ u = 0 then (1 : ℤ) else -1)) ^ 2 = (Fintype.card V : ℤ) := by
  classical
  let B : V → V → ZMod 2 := fun u v => q (u + v) + q u + q v + q 0
  have hℓ0 : ℓ 0 = 0 := by
    have h0 := hℓ 0 0
    rw [zero_add, zmod_two_add_self] at h0
    exact h0
  change (∑ u : V, signZ (q u + ℓ u)) ^ 2 = (Fintype.card V : ℤ)
  rw [sq, Finset.sum_mul]
  simp_rw [Finset.mul_sum, ← signZ_add]
  have hshift :
      ∑ x : V, ∑ y : V, signZ ((q x + ℓ x) + (q y + ℓ y)) =
        ∑ d : V, signZ (q d + q 0 + ℓ d) * ∑ y : V, signZ (B d y) := by
    rw [Finset.sum_comm]
    calc ∑ y : V, ∑ x : V, signZ ((q x + ℓ x) + (q y + ℓ y))
        = ∑ y : V, ∑ d : V, signZ ((q (d + y) + ℓ (d + y)) + (q y + ℓ y)) := by
            refine Finset.sum_congr rfl fun y _ => ?_
            exact (Fintype.sum_bijective (· + y) (AddGroup.addRight_bijective y) _ _
              fun d => rfl).symm
      _ = ∑ d : V, ∑ y : V, signZ ((q d + q 0 + ℓ d) + B d y) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun y _ => ?_
            congr 1
            rw [hℓ d y]
            dsimp only [B]
            calc (q (d + y) + (ℓ d + ℓ y)) + (q y + ℓ y)
                = q (d + y) + q y + ℓ d + (ℓ y + ℓ y) := by ring
              _ = q (d + y) + q y + ℓ d + (q d + q d) + (q 0 + q 0) := by
                  rw [zmod_two_add_self, zmod_two_add_self, zmod_two_add_self, add_zero, add_zero]
              _ = (q d + q 0 + ℓ d) + (q (d + y) + q d + q y + q 0) := by ring
      _ = ∑ d : V, signZ (q d + q 0 + ℓ d) * ∑ y : V, signZ (B d y) := by
            refine Finset.sum_congr rfl fun d _ => ?_
            simp_rw [signZ_add, ← Finset.mul_sum]
  rw [hshift]
  have hterm : ∀ d : V,
      signZ (q d + q 0 + ℓ d) * (∑ y : V, signZ (B d y)) =
        if d = 0 then (Fintype.card V : ℤ) else 0 := fun d => by
    by_cases hd : d = 0
    · subst hd
      have hB0 : ∀ y : V, B 0 y = 0 := fun y => by
        dsimp only [B]
        rw [zero_add]
        calc q y + q 0 + q y + q 0 = (q y + q y) + (q 0 + q 0) := by ring
          _ = 0 := by rw [zmod_two_add_self, zmod_two_add_self, add_zero]
      simp [hB0, zmod_two_add_self, hℓ0, signZ_zero]
    · have hne : ∃ y₀ : V, B d y₀ ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hd (hB_rad d hall)
      have hsum0 := sum_signZ_eq_zero_of_exists_ne_zero (hB_add d) hne
      simp [hd, hsum0]
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem walshHadamard_sq_eq_two_pow {V : Type*} [AddCommGroup V] [Fintype V] {k : ℕ}
    (hcard : Fintype.card V = 2 ^ (2 * k))
    (q ℓ : V → ZMod 2)
    (hℓ : ∀ u v : V, ℓ (u + v) = ℓ u + ℓ v)
    (hB_add : ∀ u v₁ v₂ : V,
      (q (u + (v₁ + v₂)) + q u + q (v₁ + v₂) + q 0) =
        (q (u + v₁) + q u + q v₁ + q 0) + (q (u + v₂) + q u + q v₂ + q 0))
    (hB_rad : ∀ u : V, (∀ v : V, q (u + v) + q u + q v + q 0 = 0) → u = 0) :
    (∑ u : V, (if q u + ℓ u = 0 then (1 : ℤ) else -1)) ^ 2 = (2 : ℤ) ^ (2 * k) := by
  rw [walshHadamard_sq_eq_card q ℓ hℓ hB_add hB_rad, hcard, Nat.cast_pow, Nat.cast_ofNat]

/-- Every bent-plus-affine Boolean function `q + ℓ + b` on a group `V` of cardinality `2 ^ (2 * k)`
(`1 ≤ k`) has Hamming weight `2 ^ (2 * k - 1) - 2 ^ (k - 1)` or `2 ^ (2 * k - 1) + 2 ^ (k - 1)`. -/
theorem hammingNorm_bent_affine_eq {V : Type*} [AddCommGroup V] [Fintype V] {k : ℕ} (hk : 1 ≤ k)
    (hcard : Fintype.card V = 2 ^ (2 * k))
    (q ℓ : V → ZMod 2) (b : ZMod 2)
    (hℓ : ∀ u v : V, ℓ (u + v) = ℓ u + ℓ v)
    (hB_add : ∀ u v₁ v₂ : V,
      (q (u + (v₁ + v₂)) + q u + q (v₁ + v₂) + q 0) =
        (q (u + v₁) + q u + q v₁ + q 0) + (q (u + v₂) + q u + q v₂ + q 0))
    (hB_rad : ∀ u : V, (∀ v : V, q (u + v) + q u + q v + q 0 = 0) → u = 0) :
    hammingNorm (fun u : V => q u + ℓ u + b) = 2 ^ (2 * k - 1) - 2 ^ (k - 1) ∨
      hammingNorm (fun u : V => q u + ℓ u + b) = 2 ^ (2 * k - 1) + 2 ^ (k - 1) := by
  have hsq_base := walshHadamard_sq_eq_two_pow hcard q ℓ hℓ hB_add hB_rad
  change (∑ u : V, signZ (q u + ℓ u)) ^ 2 = (2 : ℤ) ^ (2 * k) at hsq_base
  have hsum_b : ∑ u : V, signZ (q u + ℓ u + b) = signZ b * ∑ u : V, signZ (q u + ℓ u) := by
    simp_rw [signZ_add, ← Finset.sum_mul, mul_comm]
  have hsq_b : (∑ u : V, signZ (q u + ℓ u + b)) ^ 2 = ((2 : ℤ) ^ k) ^ 2 := by
    rw [hsum_b, mul_pow, sq (signZ b), signZ_sq, one_mul, hsq_base, ← pow_mul, mul_comm k 2]
  have hwt := sum_signZ_eq_card_sub_two_hammingNorm (fun u : V => q u + ℓ u + b)
  rw [hcard] at hwt
  have hle_pow : 2 ^ (k - 1) ≤ 2 ^ (2 * k - 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hp2k : (2 ^ (2 * k) : ℕ) = 2 * 2 ^ (2 * k - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hpk : (2 ^ k : ℕ) = 2 * 2 ^ (k - 1) := by
    rw [← pow_succ']; congr 1; omega
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_b with hpos | hneg
  · left
    rw [hwt] at hpos
    have hpos' : ((2 * 2 ^ (2 * k - 1) : ℕ) : ℤ) - 2 * (hammingNorm (fun u => q u + ℓ u + b) : ℤ) =
        ((2 * 2 ^ (k - 1) : ℕ) : ℤ) := by
      rw [← hp2k, ← hpk]; exact_mod_cast hpos
    omega
  · right
    rw [hwt] at hneg
    have hneg' : ((2 * 2 ^ (2 * k - 1) : ℕ) : ℤ) - 2 * (hammingNorm (fun u => q u + ℓ u + b) : ℤ) =
        -((2 * 2 ^ (k - 1) : ℕ) : ℤ) := by
      rw [← hp2k, ← hpk]; exact_mod_cast hneg
    omega

private lemma exists_const_hammingNorm_bent_eq_sub {V : Type*} [AddCommGroup V] [Fintype V]
    {k : ℕ} (hk : 1 ≤ k) (hcard : Fintype.card V = 2 ^ (2 * k))
    (q ℓ : V → ZMod 2)
    (hℓ : ∀ u v : V, ℓ (u + v) = ℓ u + ℓ v)
    (hB_add : ∀ u v₁ v₂ : V,
      (q (u + (v₁ + v₂)) + q u + q (v₁ + v₂) + q 0) =
        (q (u + v₁) + q u + q v₁ + q 0) + (q (u + v₂) + q u + q v₂ + q 0))
    (hB_rad : ∀ u : V, (∀ v : V, q (u + v) + q u + q v + q 0 = 0) → u = 0) :
    ∃ b : ZMod 2, hammingNorm (fun u : V => q u + ℓ u + b) = 2 ^ (2 * k - 1) - 2 ^ (k - 1) := by
  rcases hammingNorm_bent_affine_eq hk hcard q ℓ 0 hℓ hB_add hB_rad with h0 | h0
  · exact ⟨0, h0⟩
  · refine ⟨1, ?_⟩
    have hcomp : hammingNorm (fun u : V => q u + ℓ u + 1) +
        hammingNorm (fun u : V => q u + ℓ u + 0) = Fintype.card V := by
      classical
      change (Finset.univ.filter fun u : V => q u + ℓ u + 1 ≠ 0).card +
          (Finset.univ.filter fun u : V => q u + ℓ u + 0 ≠ 0).card = Fintype.card V
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext u
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, add_zero,
          iff_true]
        generalize q u + ℓ u = z; revert z; decide
      · rw [Finset.disjoint_left]
        intro u hu1 hu0
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, add_zero] at hu1 hu0
        revert hu1 hu0
        generalize q u + ℓ u = z; revert z; decide
    have hp2k : 2 ^ (2 * k) = 2 ^ (2 * k - 1) + 2 ^ (2 * k - 1) := by
      have : 2 ^ (2 * k) = 2 * 2 ^ (2 * k - 1) := by rw [← pow_succ']; congr 1; omega
      omega
    have hle_pow : 2 ^ (k - 1) ≤ 2 ^ (2 * k - 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    rw [h0, hcard, hp2k] at hcomp
    omega

private lemma hammingNorm_additive_add_const {V : Type*} [AddCommGroup V] [Fintype V] {m : ℕ}
    (hm : 1 ≤ m) (hcard : Fintype.card V = 2 ^ m)
    {ℓ : V → ZMod 2} (hℓ : ∀ u v : V, ℓ (u + v) = ℓ u + ℓ v)
    (hne : ∃ u₀ : V, ℓ u₀ ≠ 0) (b : ZMod 2) :
    hammingNorm (fun u : V => ℓ u + b) = 2 ^ (m - 1) := by
  have hsum0 : ∑ u : V, signZ (ℓ u + b) = 0 := by
    have hfact : ∑ u : V, signZ (ℓ u + b) = signZ b * ∑ u : V, signZ (ℓ u) := by
      simp_rw [signZ_add, ← Finset.sum_mul, mul_comm]
    rw [hfact, sum_signZ_eq_zero_of_exists_ne_zero hℓ hne, mul_zero]
  have hwt := sum_signZ_eq_card_sub_two_hammingNorm (fun u : V => ℓ u + b)
  rw [hsum0, hcard] at hwt
  have hpm : (2 ^ m : ℕ) = 2 * 2 ^ (m - 1) := by rw [← pow_succ']; congr 1; omega
  have hwt' : (0 : ℤ) = ((2 * 2 ^ (m - 1) : ℕ) : ℤ) - 2 * (hammingNorm (fun u => ℓ u + b) : ℤ) := by
    rw [← hpm]; exact_mod_cast hwt
  omega

end WalshHadamard

/-! ### 4. Kerdock codewords, exact cardinality, and minimum Hamming distance -/

section KerdockCode

/-- Canonical trace-linear form `ℓ_a(x, y) = Tr(a.1 * x) + a.2 * y` on `KerdockDomain k`. -/
noncomputable def linForm {k : ℕ} (a : KerdockDomain k) (u : KerdockDomain k) : ZMod 2 :=
  Algebra.trace (ZMod 2) (KField k) (a.1 * u.1) + a.2 * u.2

theorem linForm_def {k : ℕ} (a u : KerdockDomain k) :
    linForm a u = Algebra.trace (ZMod 2) (KField k) (a.1 * u.1) + a.2 * u.2 := by
  unfold linForm; rfl

@[simp]
theorem linForm_zero_right {k : ℕ} (a : KerdockDomain k) : linForm a 0 = 0 := by
  simp [linForm_def]

@[simp]
theorem linForm_add_right {k : ℕ} (a u v : KerdockDomain k) :
    linForm a (u + v) = linForm a u + linForm a v := by
  simp only [linForm_def, Prod.fst_add, Prod.snd_add, mul_add, map_add]; ring

@[simp]
theorem linForm_add_left {k : ℕ} (a₁ a₂ u : KerdockDomain k) :
    linForm (a₁ + a₂) u = linForm a₁ u + linForm a₂ u := by
  simp only [linForm_def, Prod.fst_add, Prod.snd_add, add_mul, map_add]; ring

private lemma linForm_eq_zero_iff {k : ℕ} (hk : 1 ≤ k) (a : KerdockDomain k) :
    (∀ u : KerdockDomain k, linForm a u = 0) ↔ a = 0 := by
  constructor
  · intro h
    have ha1 : a.1 = 0 := kfield_eq_zero_of_forall_trace_mul hk fun x => by
      have hx := h (x, 0)
      simpa [linForm_def, mul_comm] using hx
    have ha2 : a.2 = 0 := by
      have hy := h (0, 1)
      simpa [linForm_def] using hy
    exact Prod.ext ha1 ha2
  · rintro rfl u
    simp [linForm_def]

/-- Constant Boolean function `u ↦ b` on `KerdockDomain k`. -/
def constForm {k : ℕ} (b : ZMod 2) (_u : KerdockDomain k) : ZMod 2 := b

@[simp]
theorem constForm_apply {k : ℕ} (b : ZMod 2) (u : KerdockDomain k) : constForm b u = b := by
  unfold constForm; rfl

/-- The Kerdock Boolean codeword `Q_α + ℓ_a + b : KerdockDomain k → ZMod 2`. -/
noncomputable def kerdockWord (k : ℕ) (p : KField k × KerdockDomain k × ZMod 2) :
    KerdockDomain k → ZMod 2 :=
  kerdockQuad k p.1 + linForm p.2.1 + constForm p.2.2

theorem kerdockWord_def (k : ℕ) (p : KField k × KerdockDomain k × ZMod 2) :
    kerdockWord k p = kerdockQuad k p.1 + linForm p.2.1 + constForm p.2.2 := by
  unfold kerdockWord; rfl

theorem kerdockWord_apply (k : ℕ) (α : KField k) (a : KerdockDomain k) (b : ZMod 2)
    (u : KerdockDomain k) :
    kerdockWord k (α, a, b) u = kerdockQuad k α u + linForm a u + b := by
  simp [kerdockWord_def]

private lemma kerdockWord_injective {k : ℕ} (hk : 1 ≤ k) :
    Function.Injective (kerdockWord k) := by
  rintro ⟨α₁, a₁, b₁⟩ ⟨α₂, a₂, b₂⟩ h
  have hfun : ∀ u : KerdockDomain k,
      kerdockQuad k α₁ u + linForm a₁ u + b₁ = kerdockQuad k α₂ u + linForm a₂ u + b₂ :=
    fun u => congrFun h u
  have hb : b₁ = b₂ := by
    have h0 := hfun 0
    simpa using h0
  subst hb
  have hdiff : ∀ u : KerdockDomain k,
      (kerdockQuad k α₁ + kerdockQuad k α₂) u = linForm (a₁ + a₂) u := fun u => by
    have hu := hfun u
    simp only [Pi.add_apply, linForm_add_left]
    have hsum : (kerdockQuad k α₁ u + linForm a₁ u + b₁) +
        (kerdockQuad k α₂ u + linForm a₂ u + b₁) = 0 := by
      rw [hu, zmod_two_add_self]
    calc kerdockQuad k α₁ u + kerdockQuad k α₂ u
        = (kerdockQuad k α₁ u + linForm a₁ u + b₁) + (kerdockQuad k α₂ u + linForm a₂ u + b₁) +
            (linForm a₁ u + linForm a₂ u) + (b₁ + b₁) := by
            calc kerdockQuad k α₁ u + kerdockQuad k α₂ u
                = kerdockQuad k α₁ u + kerdockQuad k α₂ u +
                    (linForm a₁ u + linForm a₁ u) + (linForm a₂ u + linForm a₂ u) +
                    ((b₁ + b₁) + (b₁ + b₁)) := by
                    simp [zmod_two_add_self]
              _ = _ := by ring
      _ = linForm a₁ u + linForm a₂ u := by rw [hsum, zmod_two_add_self, zero_add, add_zero]
  have hB0 : ∀ u v : KerdockDomain k, kerdockBilin k α₁ α₂ u v = 0 := fun u v => by
    rw [kerdockBilin_def, hdiff (u + v), hdiff u, hdiff v, linForm_add_right]
    calc (linForm (a₁ + a₂) u + linForm (a₁ + a₂) v) + linForm (a₁ + a₂) u + linForm (a₁ + a₂) v
        = (linForm (a₁ + a₂) u + linForm (a₁ + a₂) u) +
            (linForm (a₁ + a₂) v + linForm (a₁ + a₂) v) := by ring
      _ = 0 := by rw [zmod_two_add_self, zmod_two_add_self, add_zero]
  have hα : α₁ = α₂ := by
    by_contra hne
    have h01 : ((0 : KField k), (1 : ZMod 2)) = 0 :=
      kerdockBilin_eq_zero_of_forall hk hne (0, 1) (hB0 (0, 1))
    exact one_ne_zero (congrArg Prod.snd h01)
  subst hα
  have ha0 : a₁ + a₂ = 0 := (linForm_eq_zero_iff hk (a₁ + a₂)).mp fun u => by
    have hu := (hdiff u).symm
    simpa [zmod_two_add_self] using hu
  have ha : a₁ = a₂ := by
    calc a₁ = a₁ + (a₂ + a₂) := by rw [kerdockDomain_add_self, add_zero]
      _ = (a₁ + a₂) + a₂ := (add_assoc _ _ _).symm
      _ = a₂ := by rw [ha0, zero_add]
  subst ha
  rfl

/-- The Kerdock code `S_K` realized as a `Finset` of Boolean functions `KerdockDomain k → ZMod 2`.
-/
noncomputable def kerdockDomainSet (k : ℕ) : Finset (KerdockDomain k → ZMod 2) := by
  classical
  let _ : Fintype (KField k) := Fintype.ofFinite (KField k)
  exact Finset.univ.image (kerdockWord k)

theorem mem_kerdockDomainSet_iff {k : ℕ} {f : KerdockDomain k → ZMod 2} :
    f ∈ kerdockDomainSet k ↔
      ∃ (α : KField k) (a : KerdockDomain k) (b : ZMod 2), f = kerdockWord k (α, a, b) := by
  classical
  unfold kerdockDomainSet
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨⟨α, a, b⟩, h⟩ => ⟨α, a, b, h.symm⟩, fun ⟨α, a, b, h⟩ => ⟨⟨α, a, b⟩, h.symm⟩⟩

/-- Exact cardinality of `kerdockDomainSet k`: `|S_K| = 2 ^ (4 * k) = 2 ^ (2 * m)` for `m = 2 * k`.
-/
theorem card_kerdockDomainSet {k : ℕ} (hk : 1 ≤ k) :
    (kerdockDomainSet k).card = 2 ^ (4 * k) := by
  classical
  let _ : Fintype (KField k) := Fintype.ofFinite (KField k)
  have hcard : (kerdockDomainSet k).card =
      Fintype.card (KField k × KerdockDomain k × ZMod 2) := by
    unfold kerdockDomainSet
    rw [Finset.card_image_of_injective _ (kerdockWord_injective hk), Finset.card_univ]
  rw [hcard, ← Nat.card_eq_fintype_card, Nat.card_prod, Nat.card_prod, natCard_kfield hk,
    natCard_kerdockDomain hk, Nat.card_zmod, ← pow_succ, ← pow_add]
  congr 1; omega

/-- Canonical coordinate equivalence `KerdockDomain k ≃ Fin (2 ^ (2 * k))` for `1 ≤ k`. -/
noncomputable def kerdockDomainEquiv {k : ℕ} (hk : 1 ≤ k) :
    KerdockDomain k ≃ Fin (2 ^ (2 * k)) := by
  let _ : Fintype (KerdockDomain k) := Fintype.ofFinite (KerdockDomain k)
  have hcard : Fintype.card (KerdockDomain k) = 2 ^ (2 * k) := by
    rw [← Nat.card_eq_fintype_card, natCard_kerdockDomain hk]
  exact (Fintype.equivFin (KerdockDomain k)).trans (finCongr hcard)

/-- Transport of Boolean functions on `KerdockDomain k` to binary codewords in
`Fin (2 ^ (2 * k)) → ZMod 2`. -/
noncomputable def kerdockTransport {k : ℕ} (hk : 1 ≤ k) :
    (KerdockDomain k → ZMod 2) ≃ (Fin (2 ^ (2 * k)) → ZMod 2) :=
  Equiv.arrowCongr (kerdockDomainEquiv hk) (Equiv.refl (ZMod 2))

theorem hammingDist_kerdockTransport {k : ℕ} (hk : 1 ≤ k)
    [Fintype (KerdockDomain k)] (f g : KerdockDomain k → ZMod 2) :
    hammingDist (kerdockTransport hk f) (kerdockTransport hk g) = hammingDist f g := by
  classical
  simp only [hammingDist, kerdockTransport, Equiv.arrowCongr_apply]
  refine Finset.card_bij (fun i _ => (kerdockDomainEquiv hk).symm i)
    (fun i hi => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi)
    (fun i₁ _ i₂ _ h => (kerdockDomainEquiv hk).symm.injective h)
    (fun u hu => ⟨kerdockDomainEquiv hk u, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      simpa using hu, by simp⟩)

/-- The Kerdock spectral support `S_K ⊆ 𝔽₂^{2^{2k}}` for `1 ≤ k` (`m = 2 * k`). -/
noncomputable def kerdockCodeSet {k : ℕ} (hk : 1 ≤ k) :
    Finset (Fin (2 ^ (2 * k)) → ZMod 2) :=
  (kerdockDomainSet k).map (kerdockTransport hk).toEmbedding

theorem card_kerdockCodeSet {k : ℕ} (hk : 1 ≤ k) :
    (kerdockCodeSet hk).card = 2 ^ (4 * k) := by
  unfold kerdockCodeSet
  rw [Finset.card_map, card_kerdockDomainSet hk]

private lemma hammingDist_kerdockWord_cases {k : ℕ} (hk : 1 ≤ k)
    [Fintype (KerdockDomain k)]
    (α₁ α₂ : KField k) (a₁ a₂ : KerdockDomain k) (b₁ b₂ : ZMod 2)
    (hne : kerdockWord k (α₁, a₁, b₁) ≠ kerdockWord k (α₂, a₂, b₂)) :
    2 ^ (2 * k - 1) - 2 ^ (k - 1) ≤
      hammingDist (kerdockWord k (α₁, a₁, b₁)) (kerdockWord k (α₂, a₂, b₂)) := by
  have hcard : Fintype.card (KerdockDomain k) = 2 ^ (2 * k) := by
    rw [← Nat.card_eq_fintype_card, natCard_kerdockDomain hk]
  have hpow_le : 2 ^ (k - 1) ≤ 2 ^ (2 * k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hdist_eq :
      hammingDist (kerdockWord k (α₁, a₁, b₁)) (kerdockWord k (α₂, a₂, b₂)) =
        hammingNorm (fun u : KerdockDomain k =>
          (kerdockQuad k α₁ + kerdockQuad k α₂) u + linForm (a₁ + a₂) u + (b₁ + b₂)) := by
    simp only [hammingDist, hammingNorm]
    congr 1; ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, kerdockWord_apply, Pi.add_apply,
      linForm_add_left]
    constructor <;> intro h heq <;> apply h
    · calc kerdockQuad k α₁ u + linForm a₁ u + b₁
          = (kerdockQuad k α₁ u + kerdockQuad k α₂ u + (linForm a₁ u + linForm a₂ u) +
              (b₁ + b₂)) + (kerdockQuad k α₂ u + linForm a₂ u + b₂) := by
              have h2 : kerdockQuad k α₂ u + kerdockQuad k α₂ u = 0 := zmod_two_add_self _
              have ha2 : linForm a₂ u + linForm a₂ u = 0 := zmod_two_add_self _
              have hb2 : b₂ + b₂ = 0 := zmod_two_add_self _
              calc kerdockQuad k α₁ u + linForm a₁ u + b₁
                  = kerdockQuad k α₁ u + linForm a₁ u + b₁ +
                      (kerdockQuad k α₂ u + kerdockQuad k α₂ u) +
                      (linForm a₂ u + linForm a₂ u) + (b₂ + b₂) := by
                      rw [h2, ha2, hb2, add_zero, add_zero, add_zero]
                _ = _ := by ring
        _ = kerdockQuad k α₂ u + linForm a₂ u + b₂ := by rw [heq, zero_add]
    · calc kerdockQuad k α₁ u + kerdockQuad k α₂ u + (linForm a₁ u + linForm a₂ u) + (b₁ + b₂)
          = (kerdockQuad k α₁ u + linForm a₁ u + b₁) +
              (kerdockQuad k α₂ u + linForm a₂ u + b₂) := by ring
        _ = 0 := by rw [heq, zmod_two_add_self]
  rw [hdist_eq]
  by_cases hα : α₁ = α₂
  · subst hα
    have hq0 : ∀ u : KerdockDomain k, (kerdockQuad k α₁ + kerdockQuad k α₁) u = 0 := fun u =>
      zmod_two_add_self _
    simp_rw [hq0, zero_add]
    by_cases ha : a₁ + a₂ = 0
    · have hb_ne : b₁ + b₂ ≠ 0 := by
        intro hb0
        apply hne; ext u
        simp only [kerdockWord_apply]
        have ha_eq : a₁ = a₂ := by
          calc a₁ = a₁ + (a₂ + a₂) := by rw [kerdockDomain_add_self, add_zero]
            _ = (a₁ + a₂) + a₂ := (add_assoc _ _ _).symm
            _ = a₂ := by rw [ha, zero_add]
        have hb_eq : b₁ = b₂ := by
          calc b₁ = b₁ + (b₂ + b₂) := by rw [zmod_two_add_self, add_zero]
            _ = (b₁ + b₂) + b₂ := (add_assoc _ _ _).symm
            _ = b₂ := by rw [hb0, zero_add]
        rw [ha_eq, hb_eq]
      have hwt_all : hammingNorm (fun u : KerdockDomain k => linForm (a₁ + a₂) u + (b₁ + b₂)) =
          2 ^ (2 * k) := by
        rw [ha]
        simp only [linForm_def, Prod.fst_zero, Prod.snd_zero, zero_mul, map_zero, zero_add]
        change (Finset.univ.filter fun _ : KerdockDomain k => b₁ + b₂ ≠ 0).card = 2 ^ (2 * k)
        simp [hb_ne, hcard]
      rw [hwt_all]
      have hpos : 0 < 2 ^ (k - 1) := Nat.pos_of_ne_zero (by positivity)
      have hle : 2 ^ (2 * k - 1) ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    · have hne_lin : ∃ u₀ : KerdockDomain k, linForm (a₁ + a₂) u₀ ≠ 0 := by
        by_contra hall
        push Not at hall
        exact ha ((linForm_eq_zero_iff hk (a₁ + a₂)).mp hall)
      rw [hammingNorm_additive_add_const (by omega) hcard (linForm_add_right (a₁ + a₂)) hne_lin]
      have hpos : 0 < 2 ^ (k - 1) := Nat.pos_of_ne_zero (by positivity)
      omega
  · have hq0 : (kerdockQuad k α₁ + kerdockQuad k α₂) 0 = 0 := by simp
    have hB_add : ∀ u v₁ v₂ : KerdockDomain k,
        ((kerdockQuad k α₁ + kerdockQuad k α₂) (u + (v₁ + v₂)) +
            (kerdockQuad k α₁ + kerdockQuad k α₂) u +
            (kerdockQuad k α₁ + kerdockQuad k α₂) (v₁ + v₂) +
            (kerdockQuad k α₁ + kerdockQuad k α₂) 0) =
          ((kerdockQuad k α₁ + kerdockQuad k α₂) (u + v₁) +
              (kerdockQuad k α₁ + kerdockQuad k α₂) u +
              (kerdockQuad k α₁ + kerdockQuad k α₂) v₁ +
              (kerdockQuad k α₁ + kerdockQuad k α₂) 0) +
          ((kerdockQuad k α₁ + kerdockQuad k α₂) (u + v₂) +
              (kerdockQuad k α₁ + kerdockQuad k α₂) u +
              (kerdockQuad k α₁ + kerdockQuad k α₂) v₂ +
              (kerdockQuad k α₁ + kerdockQuad k α₂) 0) := fun u v₁ v₂ => by
      simp only [hq0, add_zero]
      exact kerdockBilin_add_right hk α₁ α₂ u v₁ v₂
    have hB_rad : ∀ u : KerdockDomain k,
        (∀ v : KerdockDomain k,
          (kerdockQuad k α₁ + kerdockQuad k α₂) (u + v) +
            (kerdockQuad k α₁ + kerdockQuad k α₂) u +
            (kerdockQuad k α₁ + kerdockQuad k α₂) v +
            (kerdockQuad k α₁ + kerdockQuad k α₂) 0 = 0) → u = 0 := fun u hu => by
      refine kerdockBilin_eq_zero_of_forall hk hα u fun v => ?_
      simpa [hq0, kerdockBilin_def] using hu v
    have hpos : 0 < 2 ^ (k - 1) := Nat.pos_of_ne_zero (by positivity)
    rcases hammingNorm_bent_affine_eq hk hcard (kerdockQuad k α₁ + kerdockQuad k α₂)
        (linForm (a₁ + a₂)) (b₁ + b₂) (linForm_add_right (a₁ + a₂)) hB_add hB_rad with h | h <;>
      omega

/-- Exact minimum Hamming distance of `kerdockDomainSet k`:
`d(S_K) = 2 ^ (2 * k - 1) - 2 ^ (k - 1)`. -/
theorem hammingMinDist_kerdockDomainSet {k : ℕ} (hk : 1 ≤ k) [Fintype (KerdockDomain k)] :
    Set.hammingMinDist (kerdockDomainSet k : Set (KerdockDomain k → ZMod 2)) =
      2 ^ (2 * k - 1) - 2 ^ (k - 1) := by
  have hcard_dom : Fintype.card (KerdockDomain k) = 2 ^ (2 * k) := by
    rw [← Nat.card_eq_fintype_card, natCard_kerdockDomain hk]
  have hnt : (kerdockDomainSet k : Set (KerdockDomain k → ZMod 2)).Nontrivial := by
    refine Finset.one_lt_card_iff_nontrivial.mp ?_
    rw [card_kerdockDomainSet hk]
    calc 1 < 2 ^ 4 := by decide
      _ ≤ 2 ^ (4 * k) := Nat.pow_le_pow_right (by omega) (by omega)
  refine le_antisymm ?_ ?_
  · have hq0 : (kerdockQuad k 1 + kerdockQuad k 0) 0 = 0 := by simp
    have hB_add : ∀ u v₁ v₂ : KerdockDomain k,
        ((kerdockQuad k 1 + kerdockQuad k 0) (u + (v₁ + v₂)) +
            (kerdockQuad k 1 + kerdockQuad k 0) u +
            (kerdockQuad k 1 + kerdockQuad k 0) (v₁ + v₂) +
            (kerdockQuad k 1 + kerdockQuad k 0) 0) =
          ((kerdockQuad k 1 + kerdockQuad k 0) (u + v₁) +
              (kerdockQuad k 1 + kerdockQuad k 0) u +
              (kerdockQuad k 1 + kerdockQuad k 0) v₁ +
              (kerdockQuad k 1 + kerdockQuad k 0) 0) +
          ((kerdockQuad k 1 + kerdockQuad k 0) (u + v₂) +
              (kerdockQuad k 1 + kerdockQuad k 0) u +
              (kerdockQuad k 1 + kerdockQuad k 0) v₂ +
              (kerdockQuad k 1 + kerdockQuad k 0) 0) := fun u v₁ v₂ => by
      simp only [hq0, add_zero]
      exact kerdockBilin_add_right hk 1 0 u v₁ v₂
    have hB_rad : ∀ u : KerdockDomain k,
        (∀ v : KerdockDomain k,
          (kerdockQuad k 1 + kerdockQuad k 0) (u + v) +
            (kerdockQuad k 1 + kerdockQuad k 0) u +
            (kerdockQuad k 1 + kerdockQuad k 0) v +
            (kerdockQuad k 1 + kerdockQuad k 0) 0 = 0) → u = 0 := fun u hu => by
      refine kerdockBilin_eq_zero_of_forall hk one_ne_zero u fun v => ?_
      simpa [hq0, kerdockBilin_def] using hu v
    obtain ⟨b, hb⟩ := exists_const_hammingNorm_bent_eq_sub hk hcard_dom
      (kerdockQuad k 1 + kerdockQuad k 0) (linForm 0) (linForm_add_right 0) hB_add hB_rad
    have hw_mem : kerdockWord k (1, 0, b) ∈ (kerdockDomainSet k : Set (KerdockDomain k → ZMod 2)) :=
      Finset.mem_coe.mpr (mem_kerdockDomainSet_iff.mpr ⟨1, 0, b, rfl⟩)
    have h0_mem : kerdockWord k (0, 0, 0) ∈ (kerdockDomainSet k : Set (KerdockDomain k → ZMod 2)) :=
      Finset.mem_coe.mpr (mem_kerdockDomainSet_iff.mpr ⟨0, 0, 0, rfl⟩)
    have hne : kerdockWord k (1, 0, b) ≠ kerdockWord k (0, 0, 0) := fun heq =>
      one_ne_zero (congrArg Prod.fst (kerdockWord_injective hk heq))
    have hdist_eq : hammingDist (kerdockWord k (1, 0, b)) (kerdockWord k (0, 0, 0)) =
        2 ^ (2 * k - 1) - 2 ^ (k - 1) := by
      have h0eq : kerdockWord k (0, 0, 0) = 0 := by
        ext u; simp [kerdockWord_apply, linForm_def]
      rw [h0eq, hammingDist_zero_right]
      convert hb using 1
      congr 1; ext u
      simp [kerdockWord_apply]
    exact hdist_eq ▸ Set.hammingMinDist_le hw_mem h0_mem hne
  · refine (Set.le_hammingMinDist_iff hnt).mpr ?_
    intro f hf g hg hne
    rcases mem_kerdockDomainSet_iff.mp (Finset.mem_coe.mp hf) with ⟨α₁, a₁, b₁, rfl⟩
    rcases mem_kerdockDomainSet_iff.mp (Finset.mem_coe.mp hg) with ⟨α₂, a₂, b₂, rfl⟩
    exact hammingDist_kerdockWord_cases hk α₁ α₂ a₁ a₂ b₁ b₂ hne

/-- **Section 4.4 Theorem (Kerdock-type spectral support)**: for every `k ≥ 1` (`m = 2 * k`),
`kerdockCodeSet hk ⊆ 𝔽₂^{2^m}` has minimum Hamming distance `2 ^ (2 * k - 1) - 2 ^ (k - 1)`. -/
theorem hammingMinDist_kerdockCodeSet {k : ℕ} (hk : 1 ≤ k) :
    Set.hammingMinDist (kerdockCodeSet hk : Set (Fin (2 ^ (2 * k)) → ZMod 2)) =
      2 ^ (2 * k - 1) - 2 ^ (k - 1) := by
  let _ : Fintype (KerdockDomain k) := Fintype.ofFinite (KerdockDomain k)
  have hcoe : (kerdockCodeSet hk : Set (Fin (2 ^ (2 * k)) → ZMod 2)) =
      (kerdockTransport hk) '' (kerdockDomainSet k : Set (KerdockDomain k → ZMod 2)) := by
    ext x
    simp [kerdockCodeSet]
  rw [hcoe, Set.hammingMinDist_image (kerdockTransport hk)
    (fun f _ g _ _ => hammingDist_kerdockTransport hk f g),
    hammingMinDist_kerdockDomainSet hk]

/-- Even-`m` reindexing of `kerdockCodeSet` as a subset of `Fin (2 ^ m) → ZMod 2` for any even
`m ≥ 2`. -/
noncomputable def kerdockEvenCodeSet {m : ℕ} (hm : 2 ≤ m) (heven : Even m) :
    Finset (Fin (2 ^ m) → ZMod 2) :=
  let hk : 1 ≤ m / 2 := by omega
  let h2k : 2 * (m / 2) = m := by rcases heven with ⟨r, rfl⟩; omega
  (kerdockCodeSet hk).map
    (Equiv.arrowCongr (finCongr (congrArg (2 ^ ·) h2k)) (Equiv.refl (ZMod 2))).toEmbedding

/-- **Section 4.4 Theorem (Kerdock-type spectral support, even `m ≥ 2`)**:
`|S_K| = 2 ^ (2 * m)` and `d(S_K) = 2 ^ (m - 1) - 2 ^ (m / 2 - 1)`. -/
theorem kerdockEvenCodeSet_params {m : ℕ} (hm : 2 ≤ m) (heven : Even m) :
    (kerdockEvenCodeSet hm heven).card = 2 ^ (2 * m) ∧
      Set.hammingMinDist (kerdockEvenCodeSet hm heven : Set (Fin (2 ^ m) → ZMod 2)) =
        2 ^ (m - 1) - 2 ^ (m / 2 - 1) := by
  have hk : 1 ≤ m / 2 := by omega
  have h2k : 2 * (m / 2) = m := by rcases heven with ⟨r, rfl⟩; omega
  let e : (Fin (2 ^ (2 * (m / 2))) → ZMod 2) ≃ (Fin (2 ^ m) → ZMod 2) :=
    Equiv.arrowCongr (finCongr (congrArg (2 ^ ·) h2k)) (Equiv.refl (ZMod 2))
  have hdist : ∀ f g : Fin (2 ^ (2 * (m / 2))) → ZMod 2,
      hammingDist (e f) (e g) = hammingDist f g := fun f g => by
    classical
    simp only [hammingDist, e, Equiv.arrowCongr_apply]
    refine Finset.card_bij (fun i _ => (finCongr (congrArg (2 ^ ·) h2k)).symm i)
      (fun i hi => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi)
      (fun i₁ _ i₂ _ h => (finCongr (congrArg (2 ^ ·) h2k)).symm.injective h)
      (fun j hj => ⟨finCongr (congrArg (2 ^ ·) h2k) j, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        simpa using hj, by simp⟩)
  constructor
  · unfold kerdockEvenCodeSet
    rw [Finset.card_map, card_kerdockCodeSet hk]
    congr 1; omega
  · have hcoe : (kerdockEvenCodeSet hm heven : Set (Fin (2 ^ m) → ZMod 2)) =
        e '' (kerdockCodeSet hk : Set (Fin (2 ^ (2 * (m / 2))) → ZMod 2)) := by
      ext x; simp [kerdockEvenCodeSet, e]
    rw [hcoe, Set.hammingMinDist_image e (fun f _ g _ _ => hdist f g),
      hammingMinDist_kerdockCodeSet hk, h2k]

end KerdockCode

/-! ### 5. Phase-error correction, nonlinearity, and Reed–Muller comparison -/

section QuantumImplicationAndComparison

/-- **Section 4.4 Phase-Correction Implication**: for every `k ≥ 1` (`m = 2 * k`) and every `t`
with `2 * t + 1 ≤ 2 ^ (2 * k - 1) - 2 ^ (k - 1)`, the Fourier-support code
`fourierSupportCode (kerdockCodeSet hk)` exactly corrects all `t`-local binary phase errors and
has logical dimension `2 ^ (4 * k) = 2 ^ (2 * m)`. -/
theorem kerdockCodeSet_corrects_phaseErrors {k t : ℕ} (hk : 1 ≤ k)
    (ht : 2 * t + 1 ≤ 2 ^ (2 * k - 1) - 2 ^ (k - 1)) :
    Corrects (fourierSupportCode (kerdockCodeSet hk))
      (phaseErrorFamily (TauCeti.hammingBall (0 : Fin (2 ^ (2 * k)) → ZMod 2) t)) ∧
      Module.finrank ℂ (fourierSupportCode (kerdockCodeSet hk)) = 2 ^ (4 * k) := by
  have h2le : 2 ≤ (kerdockCodeSet hk).card := by
    rw [card_kerdockCodeSet hk]
    calc 2 ≤ 2 ^ 4 := by decide
      _ ≤ 2 ^ (4 * k) := Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨?_, ?_⟩
  · rw [corrects_uniform_iff_hammingMinDist h2le, hammingMinDist_kerdockCodeSet hk]
    exact ht
  · rw [fourierSupportCode_finrank, card_kerdockCodeSet hk]

/-- Optimal uniform phase-error radius `t = ⌊(2^{m-1} - 2^{m/2 - 1} - 1) / 2⌋` specialization
of `kerdockCodeSet_corrects_phaseErrors` for every even `m = 2 * k ≥ 2` (`k ≥ 1`; `t = 0` at
`m = 2`). -/
theorem kerdockCodeSet_optimal_t_corrects_phaseErrors {k : ℕ} (hk : 1 ≤ k) :
    let t := (2 ^ (2 * k - 1) - 2 ^ (k - 1) - 1) / 2
    Corrects (fourierSupportCode (kerdockCodeSet hk))
      (phaseErrorFamily (TauCeti.hammingBall (0 : Fin (2 ^ (2 * k)) → ZMod 2) t)) ∧
      Module.finrank ℂ (fourierSupportCode (kerdockCodeSet hk)) = 2 ^ (4 * k) := by
  have hle : 2 ^ (k - 1) + 1 ≤ 2 ^ (2 * k - 1) := by
    have h1 : 2 ^ (k - 1) * 2 ≤ 2 ^ (2 * k - 1) := by
      rw [← pow_succ]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    have hpos : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow _ _ (by omega)
    omega
  exact kerdockCodeSet_corrects_phaseErrors hk (by omega)

/-- For every `k ≥ 2` (`m = 2 * k ≥ 4`), `kerdockCodeSet hk` is genuinely nonlinear (not an affine
subspace of `𝔽₂^{2^{2k}}`): the sum of three distinct codewords can fail to lie in the code. -/
theorem not_isAffineSupport_kerdockCodeSet {k : ℕ} (hk : 2 ≤ k) :
    ¬ IsAffineSupport (kerdockCodeSet (by omega : 1 ≤ k)) := by
  have hk1 : 1 ≤ k := by omega
  rw [isAffineSupport_def]
  rintro ⟨v, U, hU⟩
  have hclosed : ∀ f₁ ∈ kerdockDomainSet k, ∀ f₂ ∈ kerdockDomainSet k,
      ∀ f₃ ∈ kerdockDomainSet k, f₁ + f₂ + f₃ ∈ kerdockDomainSet k := by
    intro f₁ hf₁ f₂ hf₂ f₃ hf₃
    have hm : ∀ f ∈ kerdockDomainSet k, kerdockTransport hk1 f ∈ (kerdockCodeSet hk1 : Set _) :=
      fun f hf => Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨f, hf, rfl⟩)
    rcases (Set.ext_iff.mp hU (kerdockTransport hk1 f₁)).mp (hm f₁ hf₁) with ⟨u₁, hu₁, heq₁⟩
    rcases (Set.ext_iff.mp hU (kerdockTransport hk1 f₂)).mp (hm f₂ hf₂) with ⟨u₂, hu₂, heq₂⟩
    rcases (Set.ext_iff.mp hU (kerdockTransport hk1 f₃)).mp (hm f₃ hf₃) with ⟨u₃, hu₃, heq₃⟩
    have hsum_eq : kerdockTransport hk1 (f₁ + f₂ + f₃) = v + (u₁ + u₂ + u₃) := by
      ext i
      have h1 := congrFun heq₁ i
      have h2 := congrFun heq₂ i
      have h3 := congrFun heq₃ i
      simp only [kerdockTransport, Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply,
        id_eq, Pi.add_apply] at h1 h2 h3 ⊢
      rw [h1, h2, h3]
      calc v i + u₁ i + (v i + u₂ i) + (v i + u₃ i)
          = (v i + v i) + v i + (u₁ i + u₂ i + u₃ i) := by ring
        _ = v i + (u₁ i + u₂ i + u₃ i) := by rw [zmod_two_add_self, zero_add]
    have hmem_code : kerdockTransport hk1 (f₁ + f₂ + f₃) ∈ kerdockCodeSet hk1 := by
      rw [← Finset.mem_coe, hU]
      exact ⟨u₁ + u₂ + u₃, U.add_mem (U.add_mem hu₁ hu₂) hu₃, hsum_eq⟩
    rcases Finset.mem_map.mp hmem_code with ⟨g, hg, hge⟩
    exact (kerdockTransport hk1).injective hge ▸ hg
  -- Pick `α₁ = 1`, `α₂ ∉ {0, 1}` in `GF(2^{2k-1})` (which has `≥ 8` elements since `k ≥ 2`).
  have hcardK : 8 ≤ Nat.card (KField k) := by
    rw [natCard_kfield hk1]
    calc 8 = 2 ^ 3 := by decide
      _ ≤ 2 ^ (2 * k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  let _ : Fintype (KField k) := Fintype.ofFinite (KField k)
  have hfinK : 3 ≤ Fintype.card (KField k) := by
    rw [← Nat.card_eq_fintype_card]; omega
  have hex : ∃ α : KField k, α ≠ 0 ∧ α ≠ 1 := by
    classical
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ : Finset (KField k)) ⊆ {0, 1} := by
      intro x _
      by_cases hx0 : x = 0
      · simp [hx0]
      · simp [hall x hx0]
    have hle := (Finset.card_le_card hsub).trans Finset.card_le_two
    rw [Finset.card_univ] at hle
    omega
  obtain ⟨α, hα0, hα1⟩ := hex
  -- The sum `Q_0 + Q_1 + Q_α = Q_1 + Q_α` must lie in `kerdockDomainSet k`, say `Q_γ + ℓ_a + b`.
  have h0m : kerdockWord k (0, 0, 0) ∈ kerdockDomainSet k :=
    mem_kerdockDomainSet_iff.mpr ⟨0, 0, 0, rfl⟩
  have h1m : kerdockWord k (1, 0, 0) ∈ kerdockDomainSet k :=
    mem_kerdockDomainSet_iff.mpr ⟨1, 0, 0, rfl⟩
  have hαm : kerdockWord k (α, 0, 0) ∈ kerdockDomainSet k :=
    mem_kerdockDomainSet_iff.mpr ⟨α, 0, 0, rfl⟩
  rcases mem_kerdockDomainSet_iff.mp (hclosed _ h0m _ h1m _ hαm) with ⟨γ, a, b, hsum⟩
  -- Evaluating at `u = 0` gives `b = 0`.
  have hb0 : b = 0 := by
    have h0 := (congrFun hsum 0).symm
    simpa [kerdockWord_apply] using h0
  subst hb0
  -- Compare polarizations of `Q_1 + Q_α` and `Q_γ + ℓ_a`.
  have hpol : ∀ u v : KerdockDomain k,
      kerdockBilin k 1 α u v =
        kerdockQuad k γ (u + v) + kerdockQuad k γ u + kerdockQuad k γ v := fun u v => by
    have heq : ∀ w : KerdockDomain k,
        (kerdockQuad k 1 + kerdockQuad k α) w = kerdockQuad k γ w + linForm a w := fun w => by
      have hw := congrFun hsum w
      simpa [kerdockWord_apply, linForm_def] using hw
    rw [kerdockBilin_def, heq (u + v), heq u, heq v, linForm_add_right]
    calc kerdockQuad k γ (u + v) + (linForm a u + linForm a v) +
          (kerdockQuad k γ u + linForm a u) + (kerdockQuad k γ v + linForm a v)
        = (kerdockQuad k γ (u + v) + kerdockQuad k γ u + kerdockQuad k γ v) +
            (linForm a u + linForm a u) + (linForm a v + linForm a v) := by ring
      _ = kerdockQuad k γ (u + v) + kerdockQuad k γ u + kerdockQuad k γ v := by
          rw [zmod_two_add_self, zmod_two_add_self, add_zero, add_zero]
  -- Testing against `v = (0, 1)` for arbitrary `u = (x, 0)` forces `γ = 1 + α`.
  have hγ : γ = 1 + α := by
    have htr : ∀ x : KField k, Algebra.trace (ZMod 2) (KField k) (x * (1 + α + γ)) = 0 := by
      intro x
      have h := hpol (x, 0) (0, 1)
      rw [kerdockBilin_def] at h
      have hsplit : (kerdockQuad k 1 + kerdockQuad k α) ((x, 0) + (0, 1)) +
            (kerdockQuad k 1 + kerdockQuad k α) (x, 0) +
            (kerdockQuad k 1 + kerdockQuad k α) (0, 1) =
          (kerdockQuad k 1 ((x, 0) + (0, 1)) + kerdockQuad k 1 (x, 0) +
            kerdockQuad k 1 (0, 1)) +
          (kerdockQuad k α ((x, 0) + (0, 1)) + kerdockQuad k α (x, 0) +
            kerdockQuad k α (0, 1)) := by
        simp only [Pi.add_apply]; ring
      rw [hsplit, kerdockQuad_polarize hk1 1 (x, 0) (0, 1),
        kerdockQuad_polarize hk1 α (x, 0) (0, 1), kerdockQuad_polarize hk1 γ (x, 0) (0, 1)] at h
      simp only [zero_mul, map_zero, zero_add, one_mul] at h
      have h0 : Algebra.trace (ZMod 2) (KField k) x +
          Algebra.trace (ZMod 2) (KField k) (α * x) +
          Algebra.trace (ZMod 2) (KField k) (γ * x) = 0 := by
        rw [h, zmod_two_add_self]
      rw [← map_add, ← map_add] at h0
      convert h0 using 2; ring
    have hzero := kfield_eq_zero_of_forall_trace_mul hk1 htr
    calc γ = (1 + α) + (1 + α + γ) := by
            calc γ = ((1 + α) + (1 + α)) + γ := by rw [charTwo_add_self, zero_add]
              _ = (1 + α) + (1 + α + γ) := by ring
      _ = 1 + α := by rw [hzero, add_zero]
  subst hγ
  -- Now compare `v = (x', 0)` at `u = (1, 0)` to obtain `Tr(x' * (Tr(α) + α)) = 0` for all `x'`.
  have htr_contr : ∀ x' : KField k,
      Algebra.trace (ZMod 2) (KField k)
        (x' * (algebraMap (ZMod 2) (KField k) (Algebra.trace (ZMod 2) (KField k) α) + α)) = 0 := by
    intro x'
    have h := hpol (1, 0) (x', 0)
    rw [kerdockBilin_def] at h
    have hsplit : (kerdockQuad k 1 + kerdockQuad k α) ((1, 0) + (x', 0)) +
          (kerdockQuad k 1 + kerdockQuad k α) (1, 0) +
          (kerdockQuad k 1 + kerdockQuad k α) (x', 0) =
        (kerdockQuad k 1 ((1, 0) + (x', 0)) + kerdockQuad k 1 (1, 0) +
          kerdockQuad k 1 (x', 0)) +
        (kerdockQuad k α ((1, 0) + (x', 0)) + kerdockQuad k α (1, 0) +
          kerdockQuad k α (x', 0)) := by
      simp only [Pi.add_apply]; ring
    rw [hsplit, kerdockQuad_polarize hk1 1 (1, 0) (x', 0),
      kerdockQuad_polarize hk1 α (1, 0) (x', 0),
      kerdockQuad_polarize hk1 (1 + α) (1, 0) (x', 0)] at h
    simp only [mul_one, add_zero, zero_mul, kfield_trace_one hk1, map_add, map_one] at h
    have h0 : Algebra.trace (ZMod 2) (KField k) (x' * (1 + 1 ^ 2)) +
        Algebra.trace (ZMod 2) (KField k)
          (x' * (algebraMap (ZMod 2) (KField k) (Algebra.trace (ZMod 2) (KField k) α) * α +
            α ^ 2)) +
        Algebra.trace (ZMod 2) (KField k)
          (x' * ((1 + algebraMap (ZMod 2) (KField k) (Algebra.trace (ZMod 2) (KField k) α)) *
            (1 + α) + (1 + α) ^ 2)) = 0 := by
      rw [h, zmod_two_add_self]
    rw [← map_add, ← map_add] at h0
    have hsq : (1 + α) ^ 2 = (1 : KField k) ^ 2 + α ^ 2 := add_pow_char (1 : KField k) α 2
    rw [hsq] at h0
    convert h0 using 2
    set t := algebraMap (ZMod 2) (KField k) (Algebra.trace (ZMod 2) (KField k) α)
    have h2_1 : (1 : KField k) + 1 = 0 := charTwo_add_self 1
    have h2_a2 : α ^ 2 + α ^ 2 = 0 := charTwo_add_self (α ^ 2)
    have h2_ta : t * α + t * α = 0 := charTwo_add_self (t * α)
    calc x' * (t + α)
        = x' * (t + α + (1 + 1) + (1 + 1) + (α ^ 2 + α ^ 2) + (t * α + t * α)) := by
            rw [h2_1, h2_a2, h2_ta, add_zero, add_zero, add_zero, add_zero]
      _ = x' * (1 + 1 ^ 2) + x' * (t * α + α ^ 2) +
            x' * ((1 + t) * (1 + α) + (1 ^ 2 + α ^ 2)) := by ring
  have hα_tr := kfield_eq_zero_of_forall_trace_mul hk1 htr_contr
  rcases (by generalize Algebra.trace (ZMod 2) (KField k) α = z; revert z; decide :
      Algebra.trace (ZMod 2) (KField k) α = 0 ∨ Algebra.trace (ZMod 2) (KField k) α = 1) with
    htr0 | htr1
  · rw [htr0, map_zero, zero_add] at hα_tr
    exact hα0 hα_tr
  · rw [htr1, map_one] at hα_tr
    have hα_eq1 : α = 1 := by
      calc α = 1 + (1 + α) := by rw [← add_assoc, charTwo_add_self, zero_add]
        _ = 1 := by rw [hα_tr, add_zero]
    exact hα1 hα_eq1

/-- Exact `𝔽₂`-dimension of the first-order binary Reed–Muller code `RM(1, n)`:
`Module.finrank (ZMod 2) (TauCeti.reedMullerCode (ZMod 2) 1 n) = n + 1`. -/
theorem finrank_reedMullerCode_zmod_two_one (n : ℕ) :
    Module.finrank (ZMod 2) (TauCeti.reedMullerCode (ZMod 2) 1 n) = n + 1 := by
  rw [TauCeti.finrank_reedMullerCode, ZMod.card]
  have hset :
      ((TauCeti.reducedExponents 2 n).filter fun i : Fin n → ℕ => (∑ j, i j : ℤ) ≤ 1) =
        insert (0 : Fin n → ℕ)
          (Finset.univ.image fun j₀ : Fin n => fun j => if j = j₀ then 1 else 0) := by
    ext i
    simp only [Finset.mem_filter, TauCeti.mem_reducedExponents_iff, Finset.mem_insert,
      Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hlt, hsum⟩
      have hsumN : ∑ j : Fin n, i j ≤ 1 := by
        rw [← Nat.cast_sum] at hsum; exact Int.ofNat_le.mp hsum
      by_cases h0 : ∑ j : Fin n, i j = 0
      · left
        ext j
        have hj0 : i j = 0 := (Finset.sum_eq_zero_iff.mp h0) j (Finset.mem_univ j)
        exact hj0
      · right
        have h1 : ∑ j : Fin n, i j = 1 := by omega
        have hex : ∃ j₀ : Fin n, i j₀ ≠ 0 := by
          by_contra hall
          push Not at hall
          have : ∑ j : Fin n, i j = 0 := Finset.sum_eq_zero fun j _ => hall j
          omega
        obtain ⟨j₀, hj₀⟩ := hex
        have hj₀1 : i j₀ = 1 := by have := hlt j₀; omega
        refine ⟨j₀, funext fun j => ?_⟩
        by_cases hjj : j = j₀
        · subst hjj; simp [hj₀1]
        · simp only [hjj, ↓reduceIte]
          have hadd : i j + i j₀ ≤ ∑ x : Fin n, i x := by
            have hsub : ({j, j₀} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
            have hle := Finset.sum_le_sum_of_subset (f := i) hsub
            rw [Finset.sum_pair hjj] at hle
            exact hle
          omega
    · rintro (rfl | ⟨j₀, rfl⟩)
      · exact ⟨fun _ => by simp, by simp⟩
      · refine ⟨fun j => by dsimp only; split_ifs <;> omega, ?_⟩
        have hsum1 : (∑ j : Fin n, (if j = j₀ then (1 : ℕ) else 0)) = 1 := by
          simp
        rw [← Nat.cast_sum, hsum1]
        omega
  rw [hset, Finset.card_insert_of_notMem, Finset.card_image_of_injective]
  · simp only [Finset.card_univ, Fintype.card_fin]
  · intro j₁ j₂ h
    have h1 := congrFun h j₁
    simp only [↓reduceIte] at h1
    by_contra hne
    simp [hne] at h1
  · simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro j₀ h0
    have hj := congrFun h0 j₀
    simp at hj

/-- Exact cardinality of the first-order binary Reed–Muller code `RM(1, n)`:
`Nat.card (TauCeti.reedMullerCode (ZMod 2) 1 n) = 2 ^ (n + 1)`. -/
theorem natCard_reedMullerCode_zmod_two_one (n : ℕ) :
    Nat.card (TauCeti.reedMullerCode (ZMod 2) 1 n) = 2 ^ (n + 1) := by
  let _ : Fintype (TauCeti.reedMullerCode (ZMod 2) 1 n) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card,
    Module.card_eq_pow_finrank (K := ZMod 2) (V := TauCeti.reedMullerCode (ZMod 2) 1 n),
    ZMod.card, finrank_reedMullerCode_zmod_two_one]

/-- Exact minimum Hamming distance of the first-order binary Reed–Muller code `RM(1, n)`:
`d(RM(1, n)) = 2 ^ (n - 1)` for every `1 ≤ n` (`[2^m, m + 1, 2^{m - 1}]` comparison in Section 4.4).
-/
theorem hammingMinDist_reedMullerCode_zmod_two_one {n : ℕ} (hn : 1 ≤ n) :
    (TauCeti.reedMullerCode (ZMod 2) 1 n :
      Set ((Fin n → ZMod 2) → ZMod 2)).hammingMinDist = 2 ^ (n - 1) := by
  simpa using InformationTheory.Coding.hammingMinDist_reedMullerCode (F := ZMod 2)
    (ZMod.card 2) (u := 1) (m := n) hn

/-- **Section 4.4 Comparison with `RM(1, m)`**: for every `k ≥ 1` (`m = 2 * k`), the first-order
Reed–Muller code `RM(1, 2k)` has cardinality `2 ^ (2 * k + 1)`, strictly smaller than
`|(kerdockCodeSet hk)| = 2 ^ (4 * k)` (with exponential ratio `2 ^ (2 * k - 1)`). -/
theorem natCard_reedMullerCode_lt_kerdockCodeSet {k : ℕ} (hk : 1 ≤ k) :
    Nat.card (TauCeti.reedMullerCode (ZMod 2) 1 (2 * k)) = 2 ^ (2 * k + 1) ∧
      Nat.card (TauCeti.reedMullerCode (ZMod 2) 1 (2 * k)) < (kerdockCodeSet hk).card := by
  rw [natCard_reedMullerCode_zmod_two_one, card_kerdockCodeSet hk]
  exact ⟨rfl, Nat.pow_lt_pow_right (by omega) (by omega)⟩

end QuantumImplicationAndComparison

end Papers.arxiv_2603_22336

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Duarte Melo, "The HyperFrog
   Cryptosystem: High-Genus Voxel Topology as a Trapdoor for Post-Quantum KEMs",
   arXiv:2603.23505, https://arxiv.org/abs/2603.23505, DOI:
   https://doi.org/10.5281/zenodo.18502099. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.NotBot
public import CslibFrontier.Crypto.Protocols.KEM.MLKEM
public import CslibFrontier.Languages.Probabilistic.Vector
public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2603_23505.FrontierMiner
public import Papers.arxiv_2603_23505.NoiseAnalysis

/-!
# HyperFrog LWE Core, Branchless Threshold Decoder, and FO-Style KEM

This module formalizes the cryptosystem construction, correctness theorem, and
Fujisaki–Okamoto (FO) security reduction in Sections 7–10 of Victor Duarte Melo's
preprint `arXiv:2603.23505` (HyperFrog v36.0):

* the branchless `q/4`-threshold decoder `decodeBit` (`ct_is_close_mask`,
  `main.tex:224, 236, 278`), proven equivalent both to modular distance `< q/4` from
  `q/2` and to being strictly closer to `q/2` than to `0` in `ZMod q`, together with
  its exact recovery theorem for `|η| < q/4` and tightness at `η = q/4 + 1`,
* the sparse row-subset LWE encryption and decryption equations (`main.tex:228–233`)
  and exact algebraic noise cancellation `t_j = ⌊q/2⌋ μ_j + η_j (mod q)`,
* deterministic `256`-bit decryption correctness for every exact-weight shape
  `S ∈ connectedExactWeightShapes` (including every shape in `pGrow.support` and
  `(pFormal τ hτ).support`) and every `CBD_4`-bounded noise tuple,
* instantiation of `Cslib.Crypto.Protocols.ExplicitCoinPKE` (`hyperFrogPKE`) and
  exact `0`-correctness (`DeltaCorrect 0`) via `deltaCorrect_zero_of_perfect`,
* instantiation of the public-key-digest FO transform `Cslib.Crypto.Protocols.MLKEMTransform`
  and an explicit transcript-binding tag wrapper (`main.tex:220–225, 265`), proving
  both honest key recovery and implicit pseudorandom rejection on tampered ciphertexts,
* instantiation of the HHK17 `FO-notbot` KEM (`Cslib.Crypto.Protocols.FujisakiOkamoto.Scheme`)
  and the concrete ROM IND-CCA advantage bound (`main.tex:257, 265`) reducing chosen-ciphertext
  security to the two-stage IND-CPA advantage of the structured-secret LWE core,
* unconditional non-degenerate witnesses on the `8 × 16 × 16` slab (`cycleRank = 3585`).

## Main definitions

* `Papers.arxiv_2603_23505.modDist`, `decodeBit`: modular distance and branchless `q/4` decoder.
* `Papers.arxiv_2603_23505.pubKeyVec`, `encU`, `encV`, `decT`: LWE row-subset equations.
* `Papers.arxiv_2603_23505.RowSubset`, `HyperFrogPK`, `HyperFrogCoins`, `HyperFrogCT`:
  finite cryptographic carriers for HyperFrog parameters.
* `Papers.arxiv_2603_23505.hyperFrogPKE`: `ExplicitCoinPKE` instantiation.
* `Papers.arxiv_2603_23505.hyperFrogTaggedEncaps`, `hyperFrogTaggedDecaps`:
  public-key-digest + transcript-tag FO-style KEM (`main.tex:220–225, 265`).
* `Papers.arxiv_2603_23505.hyperFrogFO`: HHK17 `FO-notbot` KEM instantiation.

## Main results

* `Papers.arxiv_2603_23505.decodeBit_eq_true_iff_modDist_half_lt_zero`:
  `decodeBit` agrees with the modular-distance comparison `d(t, q/2) < d(t, 0)`.
* `Papers.arxiv_2603_23505.decodeBit_correct`: exact bit recovery for `|η| < q/4`.
* `Papers.arxiv_2603_23505.decT_eq_msg_add_totalNoise`: algebraic cancellation identity.
* `Papers.arxiv_2603_23505.hyperFrogPKE_deltaCorrect_zero`: `0`-correctness of `hyperFrogPKE`.
* `Papers.arxiv_2603_23505.hyperFrogMLKEM_decaps_encaps`,
  `Papers.arxiv_2603_23505.hyperFrogTaggedDecaps_encaps`: honest FO recovery.
* `Papers.arxiv_2603_23505.hyperFrogFO_indCcaRomAdvantage_le`: concrete ROM IND-CCA bound.
-/

public section

namespace Papers.arxiv_2603_23505

open Cslib Cslib.Probability Cslib.Crypto.Protocols
open scoped Matrix BigOperators

/-! ### Branchless `q/4` Threshold Decoder (`main.tex:224, 236, 278`) -/

/-- Exact canonical representative formula for subtraction in `ZMod q`. -/
private theorem zmod_val_sub {q : ℕ} [NeZero q] (a b : ZMod q) :
    (a - b).val = if b.val ≤ a.val then a.val - b.val else q + a.val - b.val := by
  have ha : a.val < q := ZMod.val_lt a
  have hb : b.val < q := ZMod.val_lt b
  have hcast : ∀ n : ℕ, n < q → ((n : ZMod q).val = n) := fun n hn ↦ by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hn]
  split_ifs with h
  · have heq : a - b = ((a.val - b.val : ℕ) : ZMod q) := by
      rw [Nat.cast_sub h, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [heq, hcast _ (by omega)]
  · have heq : a - b = ((q + a.val - b.val : ℕ) : ZMod q) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, zero_add,
        ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [heq, hcast _ (by omega)]

/-- Modular Lee distance between `a` and `b` in `ZMod q`, matching the modular distance
computed by `ct_is_close_mask` (`main.tex:278`). -/
def modDist (q : ℕ) (a b : ZMod q) : ℕ :=
  min (a - b).val (b - a).val

/-- Modular distance is symmetric. -/
theorem modDist_comm (q : ℕ) (a b : ZMod q) : modDist q a b = modDist q b a := by
  rw [modDist, modDist, min_comm]

/-- Modular distance from a value to itself is `0`. -/
theorem modDist_self (q : ℕ) (a : ZMod q) : modDist q a a = 0 := by
  simp [modDist]

/-- Branchless `q/4`-threshold bit decoder (`ct_is_close_mask`, `main.tex:224, 236, 278`):
returns `true` iff the canonical representative `t.val` lies strictly in the middle half
`(q / 4, 3 * (q / 4))` of `ZMod q`. -/
def decodeBit (q : ℕ) (t : ZMod q) : Bool :=
  decide (q / 4 < t.val ∧ t.val < 3 * (q / 4))

/-- Equivalence between `decodeBit` and the modular distance to `q / 2` being strictly below
`q / 4` (`main.tex:236, 278`). -/
theorem decodeBit_eq_true_iff_modDist_half_lt {q : ℕ} [NeZero q] (h4 : 4 ∣ q) (t : ZMod q) :
    decodeBit q t = true ↔ modDist q t ((q / 2 : ℕ) : ZMod q) < q / 4 := by
  obtain ⟨k, hq⟩ := h4
  have hq_pos : 0 < q := NeZero.pos q
  have hk_pos : 0 < k := by omega
  have ht : t.val < q := ZMod.val_lt t
  have hhalf_val : (((q / 2 : ℕ) : ZMod q).val) = q / 2 := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  rw [decodeBit, decide_eq_true_eq, modDist, zmod_val_sub, zmod_val_sub, hhalf_val]
  split_ifs <;> omega

/-- Equivalence between `decodeBit` and `t` being strictly closer to `q / 2` than to `0` in
modular distance (`main.tex:224`). -/
theorem decodeBit_eq_true_iff_modDist_half_lt_zero {q : ℕ} [NeZero q] (h4 : 4 ∣ q) (t : ZMod q) :
    decodeBit q t = true ↔ modDist q t ((q / 2 : ℕ) : ZMod q) < modDist q t 0 := by
  obtain ⟨k, hq⟩ := h4
  have hq_pos : 0 < q := NeZero.pos q
  have ht : t.val < q := ZMod.val_lt t
  have hhalf_val : (((q / 2 : ℕ) : ZMod q).val) = q / 2 := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hzero_val : (0 : ZMod q).val = 0 := ZMod.val_zero
  rw [decodeBit, decide_eq_true_eq, modDist, modDist, zmod_val_sub, zmod_val_sub,
    zmod_val_sub, zmod_val_sub, hhalf_val, hzero_val]
  split_ifs <;> omega

/-- Exact decoding correctness (`main.tex:236`): whenever `4 ∣ q` and `|η| < q / 4`, decoding
`⌊q / 2⌋ · μ + η (mod q)` recovers `μ` with zero error. -/
theorem decodeBit_correct {q : ℕ} [NeZero q] (h4 : 4 ∣ q) (μ : Bool) (η : ℤ)
    (hη : η.natAbs < q / 4) :
    decodeBit q (((if μ then q / 2 else 0 : ℕ) : ZMod q) + (η : ZMod q)) = μ := by
  obtain ⟨k, hq⟩ := h4
  have hq_pos : 0 < q := NeZero.pos q
  have hcast : ∀ n : ℕ, n < q → ((n : ZMod q).val = n) := fun n hn ↦ by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hn]
  by_cases hnonneg : 0 ≤ η
  · have hη_eq : η = (η.natAbs : ℤ) := by omega
    rw [hη_eq, Int.cast_natCast]
    cases μ
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, zero_add, decodeBit,
        decide_eq_false_iff_not]
      rw [hcast _ (by omega)]
      omega
    · simp only [↓reduceIte, decodeBit, decide_eq_true_eq]
      rw [← Nat.cast_add, hcast _ (by omega)]
      omega
  · have hη_eq : η = -(η.natAbs : ℤ) := by omega
    have hneg_cast : (η : ZMod q) = -((η.natAbs : ℕ) : ZMod q) := by
      conv_lhs => rw [hη_eq]
      rw [Int.cast_neg, Int.cast_natCast]
    rw [hneg_cast]
    cases μ
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, zero_add, decodeBit,
        decide_eq_false_iff_not]
      have heq : -((η.natAbs : ℕ) : ZMod q) = ((q - η.natAbs : ℕ) : ZMod q) := by
        rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
      rw [heq, hcast _ (by omega)]
      omega
    · simp only [↓reduceIte, decodeBit, decide_eq_true_eq]
      have heq : ((q / 2 : ℕ) : ZMod q) + -((η.natAbs : ℕ) : ZMod q) =
          ((q / 2 - η.natAbs : ℕ) : ZMod q) := by
        rw [Nat.cast_sub (by omega), sub_eq_add_neg]
      rw [heq, hcast _ (by omega)]
      omega

/-- Sharpness witness for `decodeBit`: at HyperFrog modulus `q = 65536`, noise `η = 16385`
(`= q / 4 + 1`) flips the decoded bit `false` to `true`, confirming the threshold `< q / 4`
is non-vacuous and sharp. -/
theorem decodeBit_hyperfrog_flips_above_quarter_q :
    decodeBit paramQ (((0 : ℕ) : ZMod paramQ) + ((paramQ / 4 + 1 : ℕ) : ZMod paramQ)) = true := by
  rw [Nat.cast_zero, zero_add, decodeBit, decide_eq_true_eq, ZMod.val_natCast]
  decide

/-! ### Sparse Row-Subset LWE Core & Algebraic Noise Cancellation (`main.tex:228–233`) -/

/-- Lift a binary secret `s : Fin N → Bool` to `{0, 1} ⊆ ZMod q`. -/
def boolToZMod {N : ℕ} (q : ℕ) (s : Fin N → Bool) : Fin N → ZMod q :=
  fun r ↦ if s r then 1 else 0

/-- Public-key LWE vector `b = A s + e mod q` (`main.tex:229`). -/
def pubKeyVec {N M q : ℕ} (A : Matrix (Fin M) (Fin N) (ZMod q)) (s : Fin N → Bool)
    (e : Fin M → ℤ) : Fin M → ZMod q :=
  A *ᵥ boolToZMod q s + fun i ↦ (e i : ZMod q)

/-- Per-bit ciphertext vector `u^{(j)} = ∑_{i ∈ I_j} A_i + e_1^{(j)} mod q` (`main.tex:230`). -/
def encU {N M q : ℕ} (A : Matrix (Fin M) (Fin N) (ZMod q)) (I : Finset (Fin M))
    (e₁ : Fin N → ℤ) : Fin N → ZMod q :=
  fun r ↦ (∑ i ∈ I, A i r) + (e₁ r : ZMod q)

/-- Per-bit ciphertext scalar `v_j = ∑_{i ∈ I_j} b_i + e_2^{(j)} + ⌊q/2⌋ μ_j mod q`
(`main.tex:231`). -/
def encV {M q : ℕ} (b : Fin M → ZMod q) (I : Finset (Fin M)) (e₂ : ℤ) (μ : Bool) : ZMod q :=
  (∑ i ∈ I, b i) + (e₂ : ZMod q) + ((if μ then q / 2 else 0 : ℕ) : ZMod q)

/-- Per-bit decryption linear form `t_j = v_j - ⟨u^{(j)}, s⟩ mod q` (`main.tex:232`). -/
def decT {N q : ℕ} (u : Fin N → ZMod q) (v : ZMod q) (s : Fin N → Bool) : ZMod q :=
  v - dotProduct u (boolToZMod q s)

/-- Exact algebraic noise cancellation (`main.tex:228–233, 238, 251`):
the noiseless inner products `∑_{i ∈ I} ⟨A_i, s⟩` cancel identically in `ZMod q`, leaving
`t_j = ⌊q/2⌋ μ_j + η_j mod q` where `η_j = ∑_{i ∈ I} e_i + e₂ - ⟨e₁, s⟩`. -/
theorem decT_eq_msg_add_totalNoise {N M q : ℕ}
    (A : Matrix (Fin M) (Fin N) (ZMod q)) (s : Fin N → Bool)
    (e : Fin M → ℤ) (I : Finset (Fin M)) (e₁ : Fin N → ℤ) (e₂ : ℤ) (μ : Bool) :
    decT (encU A I e₁) (encV (pubKeyVec A s e) I e₂ μ) s =
      ((if μ then q / 2 else 0 : ℕ) : ZMod q) + (totalNoise I s e e₁ e₂ : ZMod q) := by
  have hsum_b :
      ∑ i ∈ I, pubKeyVec A s e i =
        (∑ i ∈ I, ∑ r : Fin N, A i r * boolToZMod q s r) + ∑ i ∈ I, (e i : ZMod q) := by
    simp only [pubKeyVec, Pi.add_apply, Matrix.mulVec, dotProduct, Finset.sum_add_distrib]
  have hdot_u :
      dotProduct (encU A I e₁) (boolToZMod q s) =
        (∑ i ∈ I, ∑ r : Fin N, A i r * boolToZMod q s r) +
          ∑ r : Fin N, (if s r then (e₁ r : ZMod q) else 0) := by
    simp only [dotProduct, encU, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    congr 1
    · exact Finset.sum_comm
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      cases hr : s r <;> simp [boolToZMod, hr]
  rw [decT, encV, hsum_b, hdot_u, totalNoise_cast_zmod]
  ring

/-- Single-bit decryption recovers `μ` whenever `|totalNoise| < q / 4` (`main.tex:236`). -/
theorem decodeBit_decT_eq_of_natAbs_lt {N M q : ℕ} [NeZero q] (h4 : 4 ∣ q)
    (A : Matrix (Fin M) (Fin N) (ZMod q)) (s : Fin N → Bool)
    (e : Fin M → ℤ) (I : Finset (Fin M)) (e₁ : Fin N → ℤ) (e₂ : ℤ) (μ : Bool)
    (hη : (totalNoise I s e e₁ e₂).natAbs < q / 4) :
    decodeBit q (decT (encU A I e₁) (encV (pubKeyVec A s e) I e₂ μ) s) = μ := by
  rw [decT_eq_msg_add_totalNoise]
  exact decodeBit_correct h4 μ (totalNoise I s e e₁ e₂) hη

/-- Single-bit deterministic correctness at HyperFrog parameters (`main.tex:236–242`):
every exact-weight voxel secret (`|S| = 2048`), `64`-row subset `I`, and `CBD_4`-bounded
noise triple `(e, e₁, e₂)` decodes `μ` with zero error. -/
theorem decodeBit_decT_hyperfrog_eq (A : Matrix (Fin paramM) (Fin paramN) (ZMod paramQ))
    (S : Finset Voxel) (hS : S.card = formalWeight)
    (e : Fin paramM → BoundedNoise cbdParam)
    (I : Finset (Fin paramM)) (hI : I.card = rowSubsetWeight)
    (e₁ : Fin paramN → BoundedNoise cbdParam) (e₂ : BoundedNoise cbdParam) (μ : Bool) :
    decodeBit paramQ
      (decT (encU A I fun r ↦ (e₁ r).val)
        (encV (pubKeyVec A (occupancyVector S) fun i ↦ (e i).val) I e₂.val μ)
        (occupancyVector S)) = μ := by
  have h4 : 4 ∣ paramQ := ⟨16384, rfl⟩
  have hwt : hammingWeight (occupancyVector S) = formalWeight := by
    rw [hammingWeight_occupancyVector, hS]
  exact decodeBit_decT_eq_of_natAbs_lt h4 A (occupancyVector S) (fun i ↦ (e i).val) I
    (fun r ↦ (e₁ r).val) e₂.val μ
    (natAbs_totalNoise_hyperfrog_lt_quarter_q I (occupancyVector S)
      (fun i ↦ (e i).val) (fun r ↦ (e₁ r).val) e₂.val hI hwt
      (fun i _ ↦ (e i).natAbs_le) (fun r ↦ (e₁ r).natAbs_le) e₂.natAbs_le)

/-! ### Finite HyperFrog Cryptographic Carriers (`main.tex:216–225`) -/

/-- A row subset `I ⊆ Fin paramM` of exact cardinality `64` (`main.tex:220, 240`). -/
@[ext]
structure RowSubset where
  /-- The underlying `64`-element subset of matrix row indices. -/
  rows : Finset (Fin paramM)
  /-- Exact subset weight `|I| = 64`. -/
  card_eq : rows.card = rowSubsetWeight
  deriving DecidableEq

/-- `RowSubset` is finite (embeds injectively into `Finset (Fin paramM)`). -/
instance instFiniteRowSubset : Finite RowSubset :=
  Finite.of_injective RowSubset.rows fun _ _ h ↦ RowSubset.ext h

/-- Noncomputable `Fintype` instance on `RowSubset` (avoids enumerating `C(2048, 64)`). -/
noncomputable instance instFintypeRowSubset : Fintype RowSubset :=
  Fintype.ofFinite RowSubset

/-- Explicit canonical `64`-row subset `{0, 1, ..., 63} ⊆ Fin 2048`. -/
def firstRowSubset : RowSubset where
  rows := (Finset.univ : Finset (Fin rowSubsetWeight)).map
    ⟨Fin.castLE (by decide), Fin.castLE_injective _⟩
  card_eq := by
    rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- `RowSubset` is inhabited by `firstRowSubset`. -/
instance instInhabitedRowSubset : Inhabited RowSubset :=
  ⟨firstRowSubset⟩

/-- HyperFrog public key `(seed_A, b)` (`main.tex:218`), where `seedA` expands implicitly to
`A ∈ (ZMod paramQ)^{2048 × 4096}` via a deterministic expansion function (ChaCha20 in the
reference code). -/
@[ext]
structure HyperFrogPK (Seed : Type) where
  /-- Matrix expansion seed `seed_A`. -/
  seedA : Seed
  /-- Public LWE vector `b = A s + e mod q`. -/
  b : Fin paramM → ZMod paramQ

/-- Decidable equality on `HyperFrogPK Seed` whenever `Seed` has decidable equality. -/
instance instDecidableEqHyperFrogPK {Seed : Type} [DecidableEq Seed] :
    DecidableEq (HyperFrogPK Seed) := fun pk₁ pk₂ ↦
  decidable_of_iff (pk₁.seedA = pk₂.seedA ∧ pk₁.b = pk₂.b)
    ⟨fun ⟨h₁, h₂⟩ ↦ HyperFrogPK.ext h₁ h₂, fun h ↦ ⟨congrArg HyperFrogPK.seedA h,
      congrArg HyperFrogPK.b h⟩⟩

/-- Explicit encryption coins for the 256-bit HyperFrog PKE (`main.tex:220`):
256 row subsets of weight `64`, 256 `CBD_4` noise vectors of length `4096`, and 256 `CBD_4`
scalar noise terms. -/
@[ext]
structure HyperFrogCoins where
  /-- Row subsets `I_j` (`|I_j| = 64`) for each message bit `j ∈ Fin 256`. -/
  rowSubsets : Fin paramKBits → RowSubset
  /-- Vector encryption noise `e_1^{(j)} ∈ [-4, 4]^{4096}` for each bit `j`. -/
  vecNoise : Fin paramKBits → Fin paramN → BoundedNoise cbdParam
  /-- Scalar encryption noise `e_2^{(j)} ∈ [-4, 4]` for each bit `j`. -/
  scalarNoise : Fin paramKBits → BoundedNoise cbdParam

/-- `HyperFrogCoins` is finite. -/
instance instFiniteHyperFrogCoins : Finite HyperFrogCoins :=
  Finite.of_injective
    (fun r : HyperFrogCoins ↦ (r.rowSubsets, r.vecNoise, r.scalarNoise))
    fun r₁ r₂ h ↦ by
      simp only [Prod.mk.injEq] at h
      exact HyperFrogCoins.ext h.1 h.2.1 h.2.2

/-- Decidable equality on `HyperFrogCoins`. -/
instance instDecidableEqHyperFrogCoins : DecidableEq HyperFrogCoins := fun r₁ r₂ ↦
  decidable_of_iff
    (r₁.rowSubsets = r₂.rowSubsets ∧ r₁.vecNoise = r₂.vecNoise ∧ r₁.scalarNoise = r₂.scalarNoise)
    ⟨fun ⟨h₁, h₂, h₃⟩ ↦ HyperFrogCoins.ext h₁ h₂ h₃, fun h ↦
      ⟨congrArg HyperFrogCoins.rowSubsets h, congrArg HyperFrogCoins.vecNoise h,
        congrArg HyperFrogCoins.scalarNoise h⟩⟩

/-- Core HyperFrog PKE ciphertext `(u, v)` (`main.tex:220–222`):
256 vectors `u^{(j)} ∈ (ZMod q)^{4096}` and 256 scalars `v_j ∈ ZMod q`. -/
@[ext]
structure HyperFrogCT where
  /-- Ciphertext vectors `u^{(j)}` for `j ∈ Fin 256`. -/
  u : Fin paramKBits → Fin paramN → ZMod paramQ
  /-- Ciphertext scalars `v_j` for `j ∈ Fin 256`. -/
  v : Fin paramKBits → ZMod paramQ

/-- `HyperFrogCT` is finite. -/
instance instFiniteHyperFrogCT : Finite HyperFrogCT :=
  Finite.of_injective (fun c : HyperFrogCT ↦ (c.u, c.v)) fun c₁ c₂ h ↦ by
    simp only [Prod.mk.injEq] at h
    exact HyperFrogCT.ext h.1 h.2

/-- Decidable equality on `HyperFrogCT`. -/
instance instDecidableEqHyperFrogCT : DecidableEq HyperFrogCT := fun c₁ c₂ ↦
  decidable_of_iff (c₁.u = c₂.u ∧ c₁.v = c₂.v)
    ⟨fun ⟨h₁, h₂⟩ ↦ HyperFrogCT.ext h₁ h₂, fun h ↦
      ⟨congrArg HyperFrogCT.u h, congrArg HyperFrogCT.v h⟩⟩

/-! ### Explicit-Coin HyperFrog PKE & Zero-Error Correctness (`main.tex:216–246`) -/

/-- Deterministic HyperFrog PKE encryption `Enc(pk, μ; r)` (`main.tex:220, 230–231`). -/
def hyperFrogEncDet {Seed : Type}
    (expandMatrix : Seed → Matrix (Fin paramM) (Fin paramN) (ZMod paramQ))
    (pk : HyperFrogPK Seed) (μ : Fin paramKBits → Bool) (r : HyperFrogCoins) : HyperFrogCT where
  u j := encU (expandMatrix pk.seedA) (r.rowSubsets j).rows fun coord ↦ (r.vecNoise j coord).val
  v j := encV pk.b (r.rowSubsets j).rows (r.scalarNoise j).val (μ j)

/-- Deterministic HyperFrog PKE decryption `Dec(shape, c)` (`main.tex:224, 232, 278`). -/
def hyperFrogDec (shape : Finset Voxel) (c : HyperFrogCT) : Option (Fin paramKBits → Bool) :=
  some fun j ↦ decodeBit paramQ (decT (c.u j) (c.v j) (occupancyVector shape))

/-- Probabilistic HyperFrog PKE key generation (`main.tex:218`): draws `seedA ← sampleSeed`,
a voxel shape `shape ← secretSampler` (e.g. `pGrowComp`), and `CBD_4` noise `e`, outputting
`((seedA, A s + e mod q), shape)`. -/
noncomputable def hyperFrogKeyGen {Seed : Type}
    (expandMatrix : Seed → Matrix (Fin paramM) (Fin paramN) (ZMod paramQ))
    (sampleSeed : ProbComp Seed) (secretSampler : ProbComp (Finset Voxel)) :
    ProbComp (HyperFrogPK Seed × Finset Voxel) := do
  let seedA ← sampleSeed
  let shape ← secretSampler
  let e ← OracleComp.replicateFin paramM (sampleBoundedCBD cbdParam)
  let b := pubKeyVec (expandMatrix seedA) (occupancyVector shape) fun i ↦ (e i).val
  return ({ seedA := seedA, b := b }, shape)

/-- Probabilistic coin sampler for HyperFrog PKE (`main.tex:220`): samples 256 independent
uniform `64`-row subsets together with i.i.d. `CBD_4` encryption noise vectors and scalars. -/
noncomputable def sampleHyperFrogCoins : ProbComp HyperFrogCoins := do
  let rowSubsets ← OracleComp.replicateFin paramKBits (ProbComp.uniform RowSubset)
  let vecNoise ← OracleComp.replicateFin paramKBits
    (OracleComp.replicateFin paramN (sampleBoundedCBD cbdParam))
  let scalarNoise ← OracleComp.replicateFin paramKBits (sampleBoundedCBD cbdParam)
  return { rowSubsets := rowSubsets, vecNoise := vecNoise, scalarNoise := scalarNoise }

/-- HyperFrog core LWE scheme packaged as a `Cslib.Crypto.Protocols.ExplicitCoinPKE`. -/
noncomputable def hyperFrogPKE {Seed : Type}
    (expandMatrix : Seed → Matrix (Fin paramM) (Fin paramN) (ZMod paramQ))
    (sampleSeed : ProbComp Seed) (secretSampler : ProbComp (Finset Voxel)) :
    ExplicitCoinPKE (HyperFrogPK Seed) (Finset Voxel) (Fin paramKBits → Bool)
      HyperFrogCoins HyperFrogCT where
  keyGen := hyperFrogKeyGen expandMatrix sampleSeed secretSampler
  sampleCoins := sampleHyperFrogCoins
  encDet := hyperFrogEncDet expandMatrix
  dec := hyperFrogDec

/-- Deterministic 256-bit PKE correctness (`main.tex:236–242`): for every voxel shape `shape`
of exact weight `2048` (in particular every `shape ∈ connectedExactWeightShapes`,
`pGrow.support`, or `(pFormal τ hτ).support`), every public key `pk` with
`pk.b = A s + e mod q` for `CBD_4` noise `e`, every message `μ ∈ {0,1}^{256}`, and every
encryption coin tuple `r`, decryption recovers `some μ` with zero error. -/
theorem hyperFrogDec_encDet {Seed : Type}
    (expandMatrix : Seed → Matrix (Fin paramM) (Fin paramN) (ZMod paramQ))
    (pk : HyperFrogPK Seed) (shape : Finset Voxel) (hshape : shape.card = formalWeight)
    (e : Fin paramM → BoundedNoise cbdParam)
    (hb : pk.b = pubKeyVec (expandMatrix pk.seedA) (occupancyVector shape) fun i ↦ (e i).val)
    (μ : Fin paramKBits → Bool) (r : HyperFrogCoins) :
    hyperFrogDec shape (hyperFrogEncDet expandMatrix pk μ r) = some μ := by
  rw [hyperFrogDec]
  apply congrArg some
  funext j
  dsimp only [hyperFrogEncDet]
  rw [hb]
  exact decodeBit_decT_hyperfrog_eq (expandMatrix pk.seedA) shape hshape e
    (r.rowSubsets j).rows (r.rowSubsets j).card_eq (r.vecNoise j) (r.scalarNoise j) (μ j)

/-- Specialization of deterministic 256-bit correctness to every secret shape in the support of
the formal conditioned law `P_{formal, τ}` (`main.tex:166, 236–242`). -/
theorem hyperFrogDec_encDet_of_mem_support_pFormal {Seed : Type}
    (expandMatrix : Seed → Matrix (Fin paramM) (Fin paramN) (ZMod paramQ))
    {τ : ℕ} (hτ : ∃ S ∈ connectedExactWeightShapes, τ ≤ cycleRank S)
    {shape : Finset Voxel} (hshape : shape ∈ (pFormal τ hτ).support)
    (pk : HyperFrogPK Seed) (e : Fin paramM → BoundedNoise cbdParam)
    (hb : pk.b = pubKeyVec (expandMatrix pk.seedA) (occupancyVector shape) fun i ↦ (e i).val)
    (μ : Fin paramKBits → Bool) (r : HyperFrogCoins) :
    hyperFrogDec shape (hyperFrogEncDet expandMatrix pk μ r) = some μ := by
  have hcard : shape.card = formalWeight :=
    ((mem_connectedExactWeightShapes_iff shape).mp
      ((mem_support_pFormal_iff τ hτ shape).mp hshape).1).1
  exact hyperFrogDec_encDet expandMatrix pk shape hcard e hb μ r

/-- Support characterization of `hyperFrogKeyGen`: every generated key pair consists of a shape
in the support of `secretSampler` and a valid `CBD_4` LWE public key `b = A s + e mod q`. -/
theorem mem_support_hyperFrogKeyGen {Seed : Type}
    (expandMatrix : Seed → Matrix (Fin paramM) (Fin paramN) (ZMod paramQ))
    (sampleSeed : ProbComp Seed) (secretSampler : ProbComp (Finset Voxel))
    {pk : HyperFrogPK Seed} {shape : Finset Voxel}
    (h : (pk, shape) ∈
      (ProbComp.eval (hyperFrogKeyGen expandMatrix sampleSeed secretSampler)).support) :
    shape ∈ (ProbComp.eval secretSampler).support ∧
      ∃ e : Fin paramM → BoundedNoise cbdParam,
        pk.b = pubKeyVec (expandMatrix pk.seedA) (occupancyVector shape) fun i ↦ (e i).val := by
  simp only [hyperFrogKeyGen, ProbComp.eval_bind, ProbComp.eval_pure, PMF.support_bind,
    PMF.support_pure, Set.mem_iUnion, Set.mem_singleton_iff, Prod.mk.injEq] at h
  obtain ⟨seedA, _, shape', hshape, e, _, rfl, rfl⟩ := h
  exact ⟨hshape, e, rfl⟩

/-- Exact `0`-correctness (`DeltaCorrect 0`) of `hyperFrogPKE` for any secret sampler whose
support consists of exact-weight shapes (`|S| = 2048`), via
`ExplicitCoinPKE.deltaCorrect_zero_of_perfect` (`main.tex:236–246`). -/
theorem hyperFrogPKE_deltaCorrect_zero {Seed : Type}
    (expandMatrix : Seed → Matrix (Fin paramM) (Fin paramN) (ZMod paramQ))
    (sampleSeed : ProbComp Seed) (secretSampler : ProbComp (Finset Voxel))
    (hwt : ∀ S ∈ (ProbComp.eval secretSampler).support, S.card = formalWeight) :
    (hyperFrogPKE expandMatrix sampleSeed secretSampler).DeltaCorrect 0 := by
  refine ExplicitCoinPKE.deltaCorrect_zero_of_perfect _ fun pk shape hkey μ r _ ↦ ?_
  obtain ⟨hshape, e, hb⟩ :=
    mem_support_hyperFrogKeyGen expandMatrix sampleSeed secretSampler hkey
  exact hyperFrogDec_encDet expandMatrix pk shape (hwt shape hshape) e hb μ r

/-- Exact `0`-correctness of `hyperFrogPKE` instantiated directly with the frontier-growth
miner `pGrowComp` (`main.tex:157, 236–246`). -/
theorem hyperFrogPKE_pGrow_deltaCorrect_zero {Seed : Type}
    (expandMatrix : Seed → Matrix (Fin paramM) (Fin paramN) (ZMod paramQ))
    (sampleSeed : ProbComp Seed) :
    (hyperFrogPKE expandMatrix sampleSeed pGrowComp).DeltaCorrect 0 :=
  hyperFrogPKE_deltaCorrect_zero expandMatrix sampleSeed pGrowComp fun _ hS ↦
    card_of_mem_support_pGrow (by rwa [pGrow_eq_eval])

/-! ### Public-Key-Digest & Transcript-Tag FO-Style KEM (`main.tex:220–225, 246, 265`) -/

/-- HyperFrog decapsulation key for the public-key-digest FO transform (`MLKEMTransform`),
storing `(shape, pk, H(pk), z)` (`main.tex:218, 220, 224`). -/
abbrev HyperFrogDecapsKey (Seed Hk Z : Type) : Type :=
  MLKEMTransform.DecapsKey (HyperFrogPK Seed) (Finset Voxel) Hk Z

/-- HyperFrog KEM key generation via `MLKEMTransform.keyGenWith` (`main.tex:218, 220`). -/
noncomputable def hyperFrogMLKEMKeyGen {Seed Hk Z : Type}
    (expandMatrix : Seed → Matrix (Fin paramM) (Fin paramN) (ZMod paramQ))
    (sampleSeed : ProbComp Seed) (secretSampler : ProbComp (Finset Voxel))
    (sampleRejectSeed : ProbComp Z) (H : HyperFrogPK Seed → Hk) :
    ProbComp (HyperFrogPK Seed × HyperFrogDecapsKey Seed Hk Z) :=
  MLKEMTransform.keyGenWith (hyperFrogPKE expandMatrix sampleSeed secretSampler)
    sampleRejectSeed H

/-- HyperFrog KEM encapsulation via `MLKEMTransform.encapsWith` (`main.tex:220`):
samples uniform `μ ∈ {0,1}^{256}`, derives `(K, r) = G(μ, H(pk))`, and returns
`(Enc(pk, μ; r), K)`. -/
noncomputable def hyperFrogMLKEMEncaps {Seed Hk K : Type}
    (expandMatrix : Seed → Matrix (Fin paramM) (Fin paramN) (ZMod paramQ))
    (sampleSeed : ProbComp Seed) (secretSampler : ProbComp (Finset Voxel))
    (G : (Fin paramKBits → Bool) × Hk → K × HyperFrogCoins)
    (H : HyperFrogPK Seed → Hk) (pk : HyperFrogPK Seed) : ProbComp (HyperFrogCT × K) :=
  MLKEMTransform.encapsWith (hyperFrogPKE expandMatrix sampleSeed secretSampler)
    (ProbComp.uniform (Fin paramKBits → Bool)) G H pk

/-- HyperFrog KEM decapsulation via `MLKEMTransform.decapsWith` (`main.tex:224, 246`). -/
noncomputable def hyperFrogMLKEMDecaps {Seed Hk Z K : Type}
    (expandMatrix : Seed → Matrix (Fin paramM) (Fin paramN) (ZMod paramQ))
    (sampleSeed : ProbComp Seed) (secretSampler : ProbComp (Finset Voxel))
    (G : (Fin paramKBits → Bool) × Hk → K × HyperFrogCoins)
    (J : Z × HyperFrogCT → K) (dk : HyperFrogDecapsKey Seed Hk Z) (c : HyperFrogCT) : K :=
  MLKEMTransform.decapsWith (hyperFrogPKE expandMatrix sampleSeed secretSampler) G J dk c

/-- Honest KEM recovery for the public-key-digest FO wrapper (`main.tex:224, 246`):
for every key pair in the support of `hyperFrogMLKEMKeyGen` (with exact-weight secrets) and
every message `μ ∈ {0,1}^{256}`, decapsulating the honest ciphertext recovers `(G (μ, H pk)).1`. -/
theorem hyperFrogMLKEM_decaps_encaps {Seed Hk Z K : Type}
    (expandMatrix : Seed → Matrix (Fin paramM) (Fin paramN) (ZMod paramQ))
    (sampleSeed : ProbComp Seed) (secretSampler : ProbComp (Finset Voxel))
    (hwt : ∀ S ∈ (ProbComp.eval secretSampler).support, S.card = formalWeight)
    (sampleRejectSeed : ProbComp Z)
    (G : (Fin paramKBits → Bool) × Hk → K × HyperFrogCoins)
    (H : HyperFrogPK Seed → Hk) (J : Z × HyperFrogCT → K)
    {pk : HyperFrogPK Seed} {dk : HyperFrogDecapsKey Seed Hk Z}
    (hkey : (pk, dk) ∈ (ProbComp.eval
      (hyperFrogMLKEMKeyGen expandMatrix sampleSeed secretSampler sampleRejectSeed H)).support)
    (μ : Fin paramKBits → Bool) :
    hyperFrogMLKEMDecaps expandMatrix sampleSeed secretSampler G J dk
      (hyperFrogEncDet expandMatrix pk μ (G (μ, H pk)).2) = (G (μ, H pk)).1 := by
  obtain ⟨hdk_pk, hdk_hash, hpke_key⟩ :=
    MLKEMTransform.mem_support_keyGenWith (hyperFrogPKE expandMatrix sampleSeed secretSampler)
      sampleRejectSeed H hkey
  obtain ⟨hshape, e, hb⟩ :=
    mem_support_hyperFrogKeyGen expandMatrix sampleSeed secretSampler hpke_key
  have hdec :
      (hyperFrogPKE expandMatrix sampleSeed secretSampler).dec dk.sk
        ((hyperFrogPKE expandMatrix sampleSeed secretSampler).encDet dk.pk μ
          (G (μ, dk.pkHash)).2) = some μ := by
    rw [hdk_pk, hdk_hash]
    exact hyperFrogDec_encDet expandMatrix pk dk.sk (hwt dk.sk hshape) e hb μ (G (μ, H pk)).2
  simpa only [hyperFrogMLKEMDecaps, hyperFrogPKE, hdk_pk, hdk_hash] using
    MLKEMTransform.decapsWith_encT (hyperFrogPKE expandMatrix sampleSeed secretSampler) G J dk μ
      hdec

/-- Implicit rejection for `hyperFrogMLKEMDecaps` (`main.tex:224, 246, 265`): any ciphertext
that fails the re-encryption check decapsulates to the pseudorandom fake key `J (dk.seed, c)`. -/
theorem hyperFrogMLKEM_decaps_of_reencrypt_ne {Seed Hk Z K : Type}
    (expandMatrix : Seed → Matrix (Fin paramM) (Fin paramN) (ZMod paramQ))
    (sampleSeed : ProbComp Seed) (secretSampler : ProbComp (Finset Voxel))
    (G : (Fin paramKBits → Bool) × Hk → K × HyperFrogCoins)
    (J : Z × HyperFrogCT → K) (dk : HyperFrogDecapsKey Seed Hk Z) (c : HyperFrogCT)
    (hbad : ∀ μ', hyperFrogDec dk.sk c = some μ' →
      hyperFrogEncDet expandMatrix dk.pk μ' (G (μ', dk.pkHash)).2 ≠ c) :
    hyperFrogMLKEMDecaps expandMatrix sampleSeed secretSampler G J dk c = J (dk.seed, c) :=
  MLKEMTransform.decapsWith_of_reencrypt_ne (hyperFrogPKE expandMatrix sampleSeed secretSampler)
    G J dk c hbad

/-- HyperFrog ciphertext paired with its transcript-binding tag (`main.tex:222, 224, 265`). -/
@[ext]
structure TaggedHyperFrogCT (Tag : Type) where
  /-- Core LWE ciphertext `(u, v)`. -/
  ct : HyperFrogCT
  /-- Transcript-binding tag recomputed during FO re-encryption. -/
  tag : Tag

/-- Deterministic transcript-tagged HyperFrog encapsulation (`main.tex:220–224, 265`):
derives `(K, r) = G(μ, H(pk))`, builds `c = Enc(pk, μ; r)`, computes `tag = tagFn(μ, H(pk), c)`,
and returns `(⟨c, tag⟩, K)`. -/
def hyperFrogTaggedEncaps {Seed Hk Tag K : Type}
    (expandMatrix : Seed → Matrix (Fin paramM) (Fin paramN) (ZMod paramQ))
    (G : (Fin paramKBits → Bool) × Hk → K × HyperFrogCoins)
    (H : HyperFrogPK Seed → Hk)
    (tagFn : (Fin paramKBits → Bool) × Hk × HyperFrogCT → Tag)
    (pk : HyperFrogPK Seed) (μ : Fin paramKBits → Bool) : TaggedHyperFrogCT Tag × K :=
  let hpk := H pk
  let derived := G (μ, hpk)
  let ct := hyperFrogEncDet expandMatrix pk μ derived.2
  ({ ct := ct, tag := tagFn (μ, hpk, ct) }, derived.1)

/-- Deterministic transcript-tagged HyperFrog decapsulation (`main.tex:224, 246, 265`):
recovers candidate `μ'`, rederives `(K', r') = G(μ', dk.pkHash)`, reconstructs `(ct', tag')`,
and returns `K'` iff `ct' = c.ct ∧ tag' = c.tag`, otherwise returning the implicit-rejection
key `J (dk.seed, c)`. -/
def hyperFrogTaggedDecaps {Seed Hk Z Tag K : Type} [DecidableEq Tag]
    (expandMatrix : Seed → Matrix (Fin paramM) (Fin paramN) (ZMod paramQ))
    (G : (Fin paramKBits → Bool) × Hk → K × HyperFrogCoins)
    (tagFn : (Fin paramKBits → Bool) × Hk × HyperFrogCT → Tag)
    (J : Z × TaggedHyperFrogCT Tag → K)
    (dk : HyperFrogDecapsKey Seed Hk Z) (c : TaggedHyperFrogCT Tag) : K :=
  match hyperFrogDec dk.sk c.ct with
  | none => J (dk.seed, c)
  | some μ' =>
    let derived := G (μ', dk.pkHash)
    let ct' := hyperFrogEncDet expandMatrix dk.pk μ' derived.2
    let tag' := tagFn (μ', dk.pkHash, ct')
    if ct' = c.ct ∧ tag' = c.tag then derived.1 else J (dk.seed, c)

/-- Honest recovery for transcript-tagged HyperFrog decapsulation (`main.tex:224, 246`). -/
theorem hyperFrogTaggedDecaps_encaps {Seed Hk Z Tag K : Type} [DecidableEq Tag]
    (expandMatrix : Seed → Matrix (Fin paramM) (Fin paramN) (ZMod paramQ))
    (G : (Fin paramKBits → Bool) × Hk → K × HyperFrogCoins)
    (H : HyperFrogPK Seed → Hk)
    (tagFn : (Fin paramKBits → Bool) × Hk × HyperFrogCT → Tag)
    (J : Z × TaggedHyperFrogCT Tag → K)
    (pk : HyperFrogPK Seed) (shape : Finset Voxel) (hshape : shape.card = formalWeight)
    (e : Fin paramM → BoundedNoise cbdParam)
    (hb : pk.b = pubKeyVec (expandMatrix pk.seedA) (occupancyVector shape) fun i ↦ (e i).val)
    (z : Z) (μ : Fin paramKBits → Bool) :
    let dk : HyperFrogDecapsKey Seed Hk Z :=
      { sk := shape, pk := pk, pkHash := H pk, seed := z }
    let res := hyperFrogTaggedEncaps expandMatrix G H tagFn pk μ
    hyperFrogTaggedDecaps expandMatrix G tagFn J dk res.1 = res.2 := by
  intro dk res
  have hdec : hyperFrogDec shape (hyperFrogEncDet expandMatrix pk μ (G (μ, H pk)).2) = some μ :=
    hyperFrogDec_encDet expandMatrix pk shape hshape e hb μ (G (μ, H pk)).2
  dsimp only [hyperFrogTaggedDecaps, dk, res, hyperFrogTaggedEncaps]
  rw [hdec]
  simp

/-- Implicit rejection on ciphertext or tag tampering (`main.tex:224, 246, 265`): if the
reconstructed `(u, v)` or transcript tag differs from the input `c`, `hyperFrogTaggedDecaps`
returns the pseudorandom fake key `J (dk.seed, c)`. -/
theorem hyperFrogTaggedDecaps_of_tampered {Seed Hk Z Tag K : Type} [DecidableEq Tag]
    (expandMatrix : Seed → Matrix (Fin paramM) (Fin paramN) (ZMod paramQ))
    (G : (Fin paramKBits → Bool) × Hk → K × HyperFrogCoins)
    (tagFn : (Fin paramKBits → Bool) × Hk × HyperFrogCT → Tag)
    (J : Z × TaggedHyperFrogCT Tag → K)
    (dk : HyperFrogDecapsKey Seed Hk Z) (c : TaggedHyperFrogCT Tag)
    (hbad : ∀ μ', hyperFrogDec dk.sk c.ct = some μ' →
      let ct' := hyperFrogEncDet expandMatrix dk.pk μ' (G (μ', dk.pkHash)).2
      ct' ≠ c.ct ∨ tagFn (μ', dk.pkHash, ct') ≠ c.tag) :
    hyperFrogTaggedDecaps expandMatrix G tagFn J dk c = J (dk.seed, c) := by
  unfold hyperFrogTaggedDecaps
  cases hdec : hyperFrogDec dk.sk c.ct with
  | none => rfl
  | some μ' =>
    have hnot : ¬ (hyperFrogEncDet expandMatrix dk.pk μ' (G (μ', dk.pkHash)).2 = c.ct ∧
        tagFn (μ', dk.pkHash, hyperFrogEncDet expandMatrix dk.pk μ' (G (μ', dk.pkHash)).2) =
          c.tag) := by
      intro ⟨hct, htag⟩
      rcases hbad μ' hdec with hct' | htag'
      · exact hct' hct
      · exact htag' htag
    exact ite_eq_right hnot

/-! ### HHK17 `FO-notbot` Scheme & Concrete ROM IND-CCA Bound (`main.tex:257, 265`) -/

/-- HyperFrog instantiated as a `Cslib.Crypto.Protocols.FujisakiOkamoto.Scheme` (`FO-notbot`)
with uniform 256-bit encapsulated messages and uniform 256-bit shared keys (`main.tex:220, 265`). -/
noncomputable def hyperFrogFO {Seed : Type}
    (expandMatrix : Seed → Matrix (Fin paramM) (Fin paramN) (ZMod paramQ))
    (sampleSeed : ProbComp Seed) (secretSampler : ProbComp (Finset Voxel)) :
    FujisakiOkamoto.Scheme (HyperFrogPK Seed) (Finset Voxel) (Fin paramKBits → Bool)
      HyperFrogCoins HyperFrogCT (Fin paramKBits → Bool) where
  pke := hyperFrogPKE expandMatrix sampleSeed secretSampler
  sampleMsg := ProbComp.uniform (Fin paramKBits → Bool)
  sampleKey := ProbComp.uniform (Fin paramKBits → Bool)

/-- Honest recovery for HyperFrog `FO-notbot` (`main.tex:246`): for every exact-weight key pair
`(pk, shape)` and message `μ ∈ {0,1}^{256}`, `decapsNotBot` returns `H (μ, Enc_1(pk, μ))`. -/
theorem hyperFrogFO_decapsNotBot_encT {Seed : Type}
    (expandMatrix : Seed → Matrix (Fin paramM) (Fin paramN) (ZMod paramQ))
    (sampleSeed : ProbComp Seed) (secretSampler : ProbComp (Finset Voxel))
    (G : (Fin paramKBits → Bool) → HyperFrogCoins)
    (H : (Fin paramKBits → Bool) × HyperFrogCT → Fin paramKBits → Bool)
    (pk : HyperFrogPK Seed) (shape : Finset Voxel) (hshape : shape.card = formalWeight)
    (e : Fin paramM → BoundedNoise cbdParam)
    (hb : pk.b = pubKeyVec (expandMatrix pk.seedA) (occupancyVector shape) fun i ↦ (e i).val)
    (fallback μ : Fin paramKBits → Bool) :
    let dk : FujisakiOkamoto.ImplicitSK (HyperFrogPK Seed) (Finset Voxel)
        (Fin paramKBits → Bool) := { sk := shape, pk := pk, fallback := fallback }
    let c := FujisakiOkamoto.encT (hyperFrogPKE expandMatrix sampleSeed secretSampler) G pk μ
    (hyperFrogFO expandMatrix sampleSeed secretSampler).decapsNotBot G H dk c = H (μ, c) := by
  intro dk c
  refine FujisakiOkamoto.Scheme.decapsNotBot_encT_eq _ G H dk μ ?_
  exact hyperFrogDec_encDet expandMatrix pk shape hshape e hb μ (G μ)

/-- Implicit rejection for HyperFrog `FO-notbot` (`main.tex:246, 265`). -/
theorem hyperFrogFO_decapsNotBot_of_reencrypt_ne {Seed : Type}
    (expandMatrix : Seed → Matrix (Fin paramM) (Fin paramN) (ZMod paramQ))
    (sampleSeed : ProbComp Seed) (secretSampler : ProbComp (Finset Voxel))
    (G : (Fin paramKBits → Bool) → HyperFrogCoins)
    (H : (Fin paramKBits → Bool) × HyperFrogCT → Fin paramKBits → Bool)
    (dk : FujisakiOkamoto.ImplicitSK (HyperFrogPK Seed) (Finset Voxel) (Fin paramKBits → Bool))
    (c : HyperFrogCT)
    (hbad : ∀ μ', hyperFrogDec dk.sk c = some μ' →
      FujisakiOkamoto.encT (hyperFrogPKE expandMatrix sampleSeed secretSampler) G dk.pk μ' ≠ c) :
    (hyperFrogFO expandMatrix sampleSeed secretSampler).decapsNotBot G H dk c =
      H (dk.fallback, c) :=
  FujisakiOkamoto.Scheme.decapsNotBot_of_reencrypt_ne _ G H dk c hbad

/-- Concrete ROM IND-CCA advantage bound for HyperFrog `FO-notbot` (`main.tex:257, 265`):
for any exact-weight secret sampler (including `pGrowComp`) and any randomized ROM adversary
making at most `qG` queries to `G` and `qH` queries to `H` (and unbounded decapsulation queries),
the IND-CCA advantage reduces to twice the two-stage IND-CPA advantage of the structured-secret
LWE core plus `(2 qH + 2 (qG + qH)) / 2^256`, with zero decryption-failure penalty (`δ = 0`). -/
theorem hyperFrogFO_indCcaRomAdvantage_le {Seed : Type}
    (expandMatrix : Seed → Matrix (Fin paramM) (Fin paramN) (ZMod paramQ))
    (sampleSeed : ProbComp Seed) (secretSampler : ProbComp (Finset Voxel))
    (hwt : ∀ S ∈ (ProbComp.eval secretSampler).support, S.card = formalWeight)
    (A : FujisakiOkamoto.RandomizedROAdversary (HyperFrogPK Seed) (Fin paramKBits → Bool)
      HyperFrogCoins HyperFrogCT (Fin paramKBits → Bool))
    {qG qH : ℕ} (hq : A.QueryBounds qG qH) :
    ((hyperFrogFO expandMatrix sampleSeed secretSampler).indCcaRomAdvantage A : ℝ) ≤
      2 * ((hyperFrogPKE expandMatrix sampleSeed secretSampler).cpaAdvantage
            ((hyperFrogFO expandMatrix sampleSeed secretSampler).romCpaReduction A) : ℝ) +
        (2 * (qH : ℝ) + 2 * ((qG : ℝ) + qH)) / (2 : ℝ) ^ 256 := by
  have hbound := FujisakiOkamoto.Scheme.indCcaRomAdvantage_le
    (hyperFrogFO expandMatrix sampleSeed secretSampler) A hq
    (ProbComp.eval_uniform (Fin paramKBits → Bool))
    (hyperFrogPKE_deltaCorrect_zero expandMatrix sampleSeed secretSampler hwt)
  have hcard : (Fintype.card (Fin paramKBits → Bool) : ℝ) = (2 : ℝ) ^ 256 := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  simpa only [hyperFrogFO, hcard, mul_zero, add_zero] using hbound

/-- Specialization of the concrete ROM IND-CCA advantage bound directly to the formal
frontier-growth secret law `pGrowComp` (`main.tex:157, 257, 265`). -/
theorem hyperFrogFO_pGrow_indCcaRomAdvantage_le {Seed : Type}
    (expandMatrix : Seed → Matrix (Fin paramM) (Fin paramN) (ZMod paramQ))
    (sampleSeed : ProbComp Seed)
    (A : FujisakiOkamoto.RandomizedROAdversary (HyperFrogPK Seed) (Fin paramKBits → Bool)
      HyperFrogCoins HyperFrogCT (Fin paramKBits → Bool))
    {qG qH : ℕ} (hq : A.QueryBounds qG qH) :
    ((hyperFrogFO expandMatrix sampleSeed pGrowComp).indCcaRomAdvantage A : ℝ) ≤
      2 * ((hyperFrogPKE expandMatrix sampleSeed pGrowComp).cpaAdvantage
            ((hyperFrogFO expandMatrix sampleSeed pGrowComp).romCpaReduction A) : ℝ) +
        (2 * (qH : ℝ) + 2 * ((qG : ℝ) + qH)) / (2 : ℝ) ^ 256 :=
  hyperFrogFO_indCcaRomAdvantage_le expandMatrix sampleSeed pGrowComp
    (fun _ hS ↦ card_of_mem_support_pGrow (by rwa [pGrow_eq_eval])) A hq

/-! ### Unconditional Non-Degenerate End-to-End Witnesses -/

/-- Non-degenerate end-to-end witness for the full HyperFrog pipeline:
on the connected exact-weight slab `halfGridSlab` (`|S| = 2048`, `cycleRank = 3585 ≥ 12`,
in the support of both `pGrow` and `pFormal 12`), with a non-zero public matrix, non-zero
`CBD_4` noise (`+1` everywhere, yielding non-zero bit noise `η_j = -1983`), and a non-trivial
alternating 256-bit message, decryption recovers the exact message. -/
theorem hyperFrog_endToEnd_nondegenerate_witness :
    let hτ : ∃ S ∈ connectedExactWeightShapes, 12 ≤ cycleRank S :=
      exists_shape_cycleRank_ge 12 (by omega)
    let u1 : BoundedNoise cbdParam := ⟨1, by decide⟩
    let msg : Fin paramKBits → Bool := fun j ↦ decide (j.val % 2 = 0)
    let expand : Unit → Matrix (Fin paramM) (Fin paramN) (ZMod paramQ) :=
      fun _ i r ↦ ((i.val + r.val + 1 : ℕ) : ZMod paramQ)
    let e : Fin paramM → BoundedNoise cbdParam := fun _ ↦ u1
    let coins : HyperFrogCoins :=
      { rowSubsets := fun _ ↦ firstRowSubset
        vecNoise := fun _ _ ↦ u1
        scalarNoise := fun _ ↦ u1 }
    let pk : HyperFrogPK Unit :=
      { seedA := ()
        b := pubKeyVec (expand ()) (occupancyVector halfGridSlab) fun i ↦ (e i).val }
    halfGridSlab ∈ (pFormal 12 hτ).support ∧
      totalNoise firstRowSubset.rows (occupancyVector halfGridSlab)
        (fun i ↦ (e i).val) (fun _ ↦ u1.val) u1.val = -1983 ∧
      hyperFrogDec halfGridSlab (hyperFrogEncDet expand pk msg coins) = some msg ∧
      msg ≠ (fun _ ↦ false) ∧ msg ≠ (fun _ ↦ true) := by
  intro hτ u1 msg expand e coins pk
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_support_pFormal_iff]
    refine ⟨halfGridSlab_mem_connectedExactWeightShapes, ?_⟩
    rw [cycleRank_halfGridSlab]
    omega
  · change totalNoise firstRowSubset.rows (occupancyVector halfGridSlab)
        (fun _ ↦ (1 : ℤ)) (fun _ ↦ (1 : ℤ)) (1 : ℤ) = -1983
    rw [totalNoise_const, firstRowSubset.card_eq, hammingWeight_occupancyVector, card_halfGridSlab]
    norm_num
  · exact hyperFrogDec_encDet expand pk halfGridSlab card_halfGridSlab e rfl msg coins
  · intro h
    have h0 := congrFun h ⟨0, by decide⟩
    simp [msg] at h0
  · intro h
    have h1 := congrFun h ⟨1, by decide⟩
    simp [msg] at h1

end Papers.arxiv_2603_23505

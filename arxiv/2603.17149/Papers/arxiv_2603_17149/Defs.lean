module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandra Jaudou, Hélène Gasnier, Elias
   Boudjella, Marc Canève, Victoria Bloquert, Vasily Shenshin, Tilio Pilet, Sacha Gaucher, Soo
   Hyeon Kim, Philippe Gaborit, Gouenou Coatrieux, Matthieu Labousse, Anthony Genot, Yannick
   Rondelez, "Synchronized DNA sources for unconditionally secure cryptography",
   arXiv:2603.17149, https://arxiv.org/abs/2603.17149. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.Data.BitString.BitVec
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.InformationTheory.Hamming

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.NormNum

/-!
# DNA Alphabet, Key Space, and Block-5 Purine Parity Digitization (5PPD)

Core mathematical carriers for `arXiv:2603.17149` ("Synchronized DNA sources for unconditionally
secure cryptography"):

- The quaternary DNA alphabet `Base` (`A`, `C`, `G`, `T`), Watson-Crick base pairing
  `Base.complement`, reverse complement `revComp`, purine classification `Base.isPurine`, and the
  canonical 2-bit quaternary encoding `Base.toTwoBits` (`main.tex:97, 105-106, 118`).
- Combinatorial cardinalities of the random DNA key space (`14` domains of length `5`, giving
  `4^70 = 2^140` per strand and `2^280 > 2^140` for index-payload pairs) and the `6`-block
  (`30`-base) indexing space of size `4^30` (`main.tex:110, 152, 210`).
- Block-`k` Purine Parity Digitization `purineParity` and `fivePPD` (`k = 5`), including exact
  recursive XOR structure, Watson-Crick reverse-complement parity flip (`main.tex:200`), exact
  50/50 balance across `4^k` blocks (`2^(2k - 1)` each), and column-wise binary mask assembly
  bridged to `Cslib.BitString` and `BitVec` (`main.tex:115, 119, 212`).

## Main definitions

- `Papers.arxiv_2603_17149.Base`: the quaternary DNA alphabet `{A, C, G, T}`.
- `Papers.arxiv_2603_17149.Base.complement`, `Papers.arxiv_2603_17149.revComp`:
  Watson-Crick base pairing and strand reverse complement.
- `Papers.arxiv_2603_17149.Base.isPurine`, `Papers.arxiv_2603_17149.Base.toTwoBits`:
  purine indicator (`A`, `G`) and canonical 2-bit quaternary encoding.
- `Papers.arxiv_2603_17149.purineParity`, `Papers.arxiv_2603_17149.fivePPD`:
  modulo-2 purine count digitization on `k`-base (resp. `5`-base) blocks.
- `Papers.arxiv_2603_17149.assembleMaskBits`, `Papers.arxiv_2603_17149.assembleMaskBitVec`:
  column-wise binary mask concatenation across ordered payload sequences.

## Main results

- `Papers.arxiv_2603_17149.card_payloadSpace_eq_two_pow_140`,
  `Papers.arxiv_2603_17149.card_fullKeySpace_gt_two_pow_140`,
  `Papers.arxiv_2603_17149.card_indexCapacity_sixBlocks`.
- `Papers.arxiv_2603_17149.purineParity_revComp`, `Papers.arxiv_2603_17149.fivePPD_revComp`.
- `Papers.arxiv_2603_17149.card_purineParity_eq`, `Papers.arxiv_2603_17149.card_fivePPD_eq`.
- `Papers.arxiv_2603_17149.hammingDist_assembleMaskBits_le`.
-/

public section

namespace Papers.arxiv_2603_17149

/-! ### Quaternary DNA Alphabet and Watson-Crick Complement -/

/-- Canonical quaternary DNA nucleobase alphabet (`main.tex:97`). -/
inductive Base : Type
  | A : Base
  | C : Base
  | G : Base
  | T : Base
  deriving DecidableEq, Repr

namespace Base

/-- Explicit equivalence between `Base` and `Fin 4`. -/
def equivFin4 : Base ≃ Fin 4 where
  toFun
    | .A => 0
    | .C => 1
    | .G => 2
    | .T => 3
  invFun
    | ⟨0, _⟩ => .A
    | ⟨1, _⟩ => .C
    | ⟨2, _⟩ => .G
    | ⟨3, _⟩ => .T
  left_inv b := by cases b <;> rfl
  right_inv i := by
    rcases i with ⟨n, hn⟩
    match n with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
    | n + 4 => omega

instance instFintype : Fintype Base := Fintype.ofEquiv (Fin 4) equivFin4.symm

instance instNonempty : Nonempty Base := ⟨.A⟩

/-- The DNA alphabet has cardinality `4`. -/
@[simp] theorem card_eq_four : Fintype.card Base = 4 := by
  rw [Fintype.card_congr equivFin4, Fintype.card_fin]

/-- Explicit 4-term expansion of a sum over the DNA alphabet `Base`. -/
theorem sum_univ {α : Type*} [AddCommMonoid α] (f : Base → α) :
    ∑ b : Base, f b = f .A + f .C + f .G + f .T := by
  rw [← Equiv.sum_comp equivFin4.symm, Fin.sum_univ_four]
  simp [equivFin4, add_assoc]

/-- Watson-Crick base pairing complement (`A ↔ T`, `C ↔ G`; `main.tex:106`). -/
def complement : Base → Base
  | .A => .T
  | .C => .G
  | .G => .C
  | .T => .A

/-- Watson-Crick base pairing is an involution. -/
@[simp] theorem complement_complement (b : Base) : b.complement.complement = b := by
  cases b <;> rfl

/-- Watson-Crick base pairing as a self-inverse equivalence of `Base`. -/
def complementEquiv : Base ≃ Base where
  toFun := complement
  invFun := complement
  left_inv := complement_complement
  right_inv := complement_complement

/-- Purine indicator: `true` for purines (`A`, `G`) and `false` for pyrimidines (`C`, `T`)
(`main.tex:119`). -/
def isPurine : Base → Bool
  | .A => true
  | .C => false
  | .G => true
  | .T => false

/-- `A` is a purine. -/
@[simp] theorem isPurine_A : isPurine .A = true := by rfl

/-- `C` is a pyrimidine. -/
@[simp] theorem isPurine_C : isPurine .C = false := by rfl

/-- `G` is a purine. -/
@[simp] theorem isPurine_G : isPurine .G = true := by rfl

/-- `T` is a pyrimidine. -/
@[simp] theorem isPurine_T : isPurine .T = false := by rfl

/-- Watson-Crick complementation swaps purines and pyrimidines. -/
@[simp] theorem isPurine_complement (b : Base) : b.complement.isPurine = !b.isPurine := by
  cases b <;> rfl

/-- Exactly `2` of the `4` canonical nucleobases have a given purine classification. -/
theorem card_filter_isPurine (v : Bool) :
    (Finset.univ.filter fun b : Base ↦ b.isPurine = v).card = 2 := by
  cases v <;> decide

/-- Canonical quaternary 2-bit encoding (`A = 00`, `G = 01`, `C = 10`, `T = 11`; `main.tex:118`). -/
def toTwoBits : Base ≃ Bool × Bool where
  toFun
    | .A => (false, false)
    | .G => (false, true)
    | .C => (true, false)
    | .T => (true, true)
  invFun
    | (false, false) => .A
    | (false, true) => .G
    | (true, false) => .C
    | (true, true) => .T
  left_inv b := by cases b <;> rfl
  right_inv p := by rcases p with ⟨a, b⟩; cases a <;> cases b <;> rfl

/-- In the canonical quaternary code, the first bit encodes pyrimidine (`!isPurine`). -/
theorem toTwoBits_fst (b : Base) : (toTwoBits b).1 = !b.isPurine := by
  cases b <;> rfl

end Base

/-! ### DNA Blocks, Domains, Reverse Complement, and Key-Space Cardinalities -/

/-- A fixed-length block of `k` DNA nucleotides. -/
abbrev DnaBlock (k : ℕ) : Type := Fin k → Base

/-- A DNA sequence organized into `numBlocks` variable domains of `blockLen` bases each
(`main.tex:110, 152`). -/
abbrev DnaDomain (numBlocks blockLen : ℕ) : Type := Fin numBlocks → DnaBlock blockLen

/-- Reverse complement of a DNA block of length `k` (`main.tex:106, 200`). -/
def revComp {k : ℕ} (s : DnaBlock k) : DnaBlock k :=
  fun i ↦ (s i.rev).complement

/-- Coordinate evaluation of `revComp`. -/
theorem revComp_apply {k : ℕ} (s : DnaBlock k) (i : Fin k) :
    revComp s i = (s i.rev).complement := by rfl

/-- Taking the reverse complement twice recovers the original strand. -/
@[simp] theorem revComp_revComp {k : ℕ} (s : DnaBlock k) : revComp (revComp s) = s := by
  ext i
  simp only [revComp_apply, Fin.rev_rev, Base.complement_complement]

/-- Number of possible DNA blocks of length `k` is `4 ^ k`. -/
theorem card_dnaBlock (k : ℕ) : Fintype.card (DnaBlock k) = 4 ^ k := by
  rw [Fintype.card_fun, Base.card_eq_four, Fintype.card_fin]

/-- Number of possible DNA domains with `numBlocks` blocks of `blockLen` bases is
`4 ^ (numBlocks * blockLen)`. -/
theorem card_dnaDomain (numBlocks blockLen : ℕ) :
    Fintype.card (DnaDomain numBlocks blockLen) = 4 ^ (numBlocks * blockLen) := by
  rw [Fintype.card_fun, card_dnaBlock, Fintype.card_fin, ← pow_mul, mul_comm]

/-- A single strand with `14` variable domains of length `5` (`70` random nucleotides) spans
exactly `4 ^ 70 = 2 ^ 140` sequences (`main.tex:110, 152`). -/
theorem card_payloadSpace_eq_two_pow_140 :
    Fintype.card (DnaDomain 14 5) = 2 ^ 140 := by
  rw [card_dnaDomain]
  norm_num

/-- Order-of-magnitude check `10 ^ 42 < 2 ^ 140 < 2 * 10 ^ 42` (`main.tex:110`:
`$2^{140} \approx 10^{42}$`). -/
theorem two_pow_140_bounds : 10 ^ 42 < 2 ^ 140 ∧ 2 ^ 140 < 2 * 10 ^ 42 := by
  norm_num

/-- A full index-payload duplex (`14` index domains + `14` payload domains of length `5`) spans
`2 ^ 280 > 2 ^ 140` distinct DNA keys (`main.tex:110, 152`). -/
theorem card_fullKeySpace_gt_two_pow_140 :
    2 ^ 140 < Fintype.card (DnaDomain 14 5 × DnaDomain 14 5) := by
  rw [Fintype.card_prod, card_payloadSpace_eq_two_pow_140]
  norm_num

/-- A `6`-block (`30`-base) index domain has capacity `4 ^ 30` (`main.tex:210`:
`$4^{30} \sim 10^{18}$`). -/
theorem card_indexCapacity_sixBlocks :
    Fintype.card (DnaDomain 6 5) = 4 ^ 30 ∧ 10 ^ 18 < 4 ^ 30 ∧ 4 ^ 30 < 2 * 10 ^ 18 := by
  refine ⟨?_, by norm_num, by norm_num⟩
  rw [card_dnaDomain]

/-! ### Block-`k` Purine Parity Digitization (`kPPD`) and `5PPD` -/

/-- Block-`k` Purine Parity Digitization (`kPPD`): counts the number of purines (`A`, `G`) in a
`k`-nucleotide block modulo `2` (`main.tex:119`). -/
def purineParity (k : ℕ) (b : DnaBlock k) : Bool :=
  (Finset.univ.filter fun i : Fin k ↦ (b i).isPurine = true).card % 2 == 1

/-- Block-5 Purine Parity Digitization (`5PPD`), the binarization map used in the experimental
protocol (`main.tex:115, 119, 212`). -/
abbrev fivePPD : DnaBlock 5 → Bool := purineParity 5

/-- On an empty block, `purineParity 0` returns `false`. -/
@[simp] theorem purineParity_zero (b : DnaBlock 0) : purineParity 0 b = false := by
  simp [purineParity]

/-- Recursive XOR decomposition of `purineParity`: peeling off coordinate `0` XORs its purine bit
with the parity of the tail block. -/
theorem purineParity_succ (k : ℕ) (b : DnaBlock (k + 1)) :
    purineParity (k + 1) b = xor (b 0).isPurine (purineParity k (Fin.tail b)) := by
  unfold purineParity
  have hcard :
      (Finset.univ.filter fun i : Fin (k + 1) ↦ (b i).isPurine = true).card =
        (if (b 0).isPurine = true then 1 else 0) +
          (Finset.univ.filter fun j : Fin k ↦ (Fin.tail b j).isPurine = true).card := by
    rw [Finset.card_filter, Fin.sum_univ_succ, Finset.card_filter]
    rfl
  rw [hcard]
  cases h0 : (b 0).isPurine <;>
    generalize (Finset.univ.filter fun j : Fin k ↦ (Fin.tail b j).isPurine = true).card = m <;>
    (rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;> simp [hm, Nat.add_mod])

/-- Updating a single base to one with opposite purine class flips `purineParity`. -/
theorem purineParity_update_complement {k : ℕ} (b : DnaBlock k) (i : Fin k) :
    purineParity k (Function.update b i (b i).complement) = !(purineParity k b) := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    rw [purineParity_succ, purineParity_succ]
    refine Fin.cases ?_ ?_ i
    · have htail : Fin.tail (Function.update b 0 (b 0).complement) = Fin.tail b := by
        ext j
        simp [Fin.tail]
      rw [Function.update_self, Base.isPurine_complement, htail]
      cases (b 0).isPurine <;> cases purineParity k (Fin.tail b) <;> rfl
    · intro j
      have h0 : Function.update b j.succ (b j.succ).complement 0 = b 0 := by
        simp [Function.update_of_ne (Fin.succ_ne_zero j).symm]
      have htail :
          Fin.tail (Function.update b j.succ (b j.succ).complement) =
            Function.update (Fin.tail b) j ((Fin.tail b j).complement) := by
        ext m
        by_cases hmj : m = j
        · subst hmj
          simp [Fin.tail]
        · simp [Fin.tail, Function.update_of_ne hmj,
            Function.update_of_ne (Fin.succ_injective _ |>.ne hmj)]
      rw [h0, htail, ih (Fin.tail b) j]
      cases (b 0).isPurine <;> cases purineParity k (Fin.tail b) <;> rfl

/-- Taking the Watson-Crick reverse complement of a `k`-base block flips `purineParity` when `k`
is odd and preserves it when `k` is even. -/
theorem purineParity_revComp (k : ℕ) (b : DnaBlock k) :
    purineParity k (revComp b) = if k % 2 = 1 then !(purineParity k b) else purineParity k b := by
  unfold purineParity
  have hcompl :
      (Finset.univ.filter fun i : Fin k ↦ (revComp b i).isPurine = true).card =
        k - (Finset.univ.filter fun i : Fin k ↦ (b i).isPurine = true).card := by
    have hbij :
        (Finset.univ.filter fun i : Fin k ↦ (revComp b i).isPurine = true).card =
          (Finset.univ.filter fun i : Fin k ↦ (b i).isPurine = false).card := by
      refine Finset.card_bij (fun i _ ↦ i.rev) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, revComp_apply,
          Base.isPurine_complement, Bool.not_eq_true'] at hi ⊢
        exact hi
      · intro i₁ _ i₂ _ h
        exact Fin.rev_injective h
      · intro j hj
        refine ⟨j.rev, ?_, Fin.rev_rev j⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, revComp_apply, Fin.rev_rev,
          Base.isPurine_complement, Bool.not_eq_true'] at hj ⊢
        exact hj
    rw [hbij]
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin k))) (p := fun i ↦ (b i).isPurine = true)
    have hneg :
        (Finset.univ.filter fun i : Fin k ↦ ¬((b i).isPurine = true)) =
          (Finset.univ.filter fun i : Fin k ↦ (b i).isPurine = false) := by
      ext i
      simp
    rw [hneg, Finset.card_univ, Fintype.card_fin] at hpart
    omega
  have hle : (Finset.univ.filter fun i : Fin k ↦ (b i).isPurine = true).card ≤ k := by
    calc (Finset.univ.filter fun i : Fin k ↦ (b i).isPurine = true).card
        ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_filter_le _ _
      _ = k := by simp
  rw [hcompl]
  generalize (Finset.univ.filter fun i : Fin k ↦ (b i).isPurine = true).card = m at hle ⊢
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;>
    rcases Nat.mod_two_eq_zero_or_one m with hm | hm
  · have hsub : (k - m) % 2 = 0 := by omega
    simp [hk, hm, hsub]
  · have hsub : (k - m) % 2 = 1 := by omega
    simp [hk, hm, hsub]
  · have hsub : (k - m) % 2 = 1 := by omega
    simp [hk, hm, hsub]
  · have hsub : (k - m) % 2 = 0 := by omega
    simp [hk, hm, hsub]

/-- For `5PPD`, the reverse complement of any 5-base block has the exact negated parity bit
(explaining why `main.tex:200` converts `(-)` reads to `(+)` orientation prior to digitization). -/
theorem fivePPD_revComp (b : DnaBlock 5) : fivePPD (revComp b) = !(fivePPD b) := by
  simpa [fivePPD] using purineParity_revComp 5 b

/-- Exact 50/50 balance of `purineParity`: for every `k ≥ 1`, both output bits occur on exactly
`2 ^ (2 * k - 1)` of the `4 ^ k` DNA blocks. -/
theorem card_purineParity_eq (k : ℕ) (hk : 1 ≤ k) (v : Bool) :
    (Finset.univ.filter fun b : DnaBlock k ↦ purineParity k b = v).card = 2 ^ (2 * k - 1) := by
  have hswap :
      (Finset.univ.filter fun b : DnaBlock k ↦ purineParity k b = v).card =
        (Finset.univ.filter fun b : DnaBlock k ↦ purineParity k b = !v).card := by
    let i0 : Fin k := ⟨0, hk⟩
    refine Finset.card_bij (fun b _ ↦ Function.update b i0 (b i0).complement) ?_ ?_ ?_
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      rw [purineParity_update_complement, hb]
    · intro b₁ _ b₂ _ h
      ext j
      by_cases hj : j = i0
      · subst hj
        have h0 := congrFun h i0
        simp only [Function.update_self] at h0
        have := congrArg Base.complement h0
        simpa only [Base.complement_complement] using this
      · have hj' := congrFun h j
        simpa only [Function.update_of_ne hj] using hj'
    · intro b hb
      refine ⟨Function.update b i0 (b i0).complement, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        rw [purineParity_update_complement, hb, Bool.not_not]
      · ext j
        by_cases hj : j = i0
        · subst hj
          simp
        · simp [Function.update_of_ne hj]
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (DnaBlock k))) (p := fun b ↦ purineParity k b = v)
  have hneg :
      (Finset.univ.filter fun b : DnaBlock k ↦ ¬(purineParity k b = v)) =
        (Finset.univ.filter fun b : DnaBlock k ↦ purineParity k b = !v) := by
    ext b
    cases purineParity k b <;> cases v <;> simp
  rw [hneg, ← hswap, Finset.card_univ, card_dnaBlock] at hpart
  have hpow : 4 ^ k = 2 * 2 ^ (2 * k - 1) := by
    have h4 : (4 : ℕ) ^ k = 2 ^ (2 * k) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    rw [h4, ← pow_succ']
    congr 1
    omega
  omega

/-- For `5PPD`, exactly `512` of the `1024` 5-base blocks map to `true` and `512` map to `false`. -/
theorem card_fivePPD_eq (v : Bool) :
    (Finset.univ.filter fun b : DnaBlock 5 ↦ fivePPD b = v).card = 512 := by
  simpa [fivePPD] using card_purineParity_eq 5 (by norm_num) v

/-! ### Column-Wise Binary Mask Assembly -/

/-- Column-wise concatenation of block-`k` purine parity bits across `M` ordered payloads of `B`
blocks each (`main.tex:119, 212`): index `finProdFinEquiv (b, m)` holds the parity bit of block `b`
in payload `m`. -/
def assembleMaskBits {B M k : ℕ} (payloads : Fin M → DnaDomain B k) : Cslib.BitString (B * M) :=
  fun idx ↦
    let bm := finProdFinEquiv.symm idx
    purineParity k (payloads bm.2 bm.1)

/-- Column-wise assembled binary mask as a `BitVec (B * M)` via `Cslib.BitString.equivBitVec`,
ready for One-Time Pad XOR encryption (`main.tex:119, 212`). -/
def assembleMaskBitVec {B M k : ℕ} (payloads : Fin M → DnaDomain B k) : BitVec (B * M) :=
  Cslib.BitString.equivBitVec (assembleMaskBits payloads)

/-- Direct coordinate evaluation of column-wise mask assembly. -/
@[simp] theorem assembleMaskBits_finProdFinEquiv {B M k : ℕ}
    (payloads : Fin M → DnaDomain B k) (b : Fin B) (m : Fin M) :
    assembleMaskBits payloads (finProdFinEquiv (b, m)) = purineParity k (payloads m b) := by
  simp [assembleMaskBits]

/-- Direct coordinate evaluation of the `BitVec` column-wise mask. -/
@[simp] theorem assembleMaskBitVec_getElem {B M k : ℕ}
    (payloads : Fin M → DnaDomain B k) (i : ℕ) (hi : i < B * M) :
    (assembleMaskBitVec payloads)[i]'hi = assembleMaskBits payloads ⟨i, hi⟩ := by
  exact Cslib.BitString.getElem_equivBitVec (assembleMaskBits payloads) i hi

/-- `assembleMaskBitVec` factors through `Cslib.BitString.equivBitVec ∘ assembleMaskBits`. -/
theorem assembleMaskBitVec_eq_equivBitVec {B M k : ℕ}
    (payloads : Fin M → DnaDomain B k) :
    assembleMaskBitVec payloads = Cslib.BitString.equivBitVec (assembleMaskBits payloads) := by
  rfl

/-- Identical ordered payload sequences yield identical binary masks. -/
theorem assembleMaskBitVec_eq_of_payloads_eq {B M k : ℕ}
    {pA pB : Fin M → DnaDomain B k} (h : pA = pB) :
    assembleMaskBitVec pA = assembleMaskBitVec pB :=
  congrArg assembleMaskBitVec h

/-- The Hamming distance between two assembled binary masks is bounded above by the number of
payload blocks `(m, b)` where the two parties' consensus sequences disagree. -/
theorem hammingDist_assembleMaskBits_le {B M k : ℕ}
    (pA pB : Fin M → DnaDomain B k) :
    hammingDist (assembleMaskBits pA) (assembleMaskBits pB) ≤
      (Finset.univ.filter fun bm : Fin B × Fin M ↦ pA bm.2 bm.1 ≠ pB bm.2 bm.1).card := by
  rw [hammingDist]
  have hcard :
      (Finset.univ.filter fun idx : Fin (B * M) ↦
          assembleMaskBits pA idx ≠ assembleMaskBits pB idx).card =
        (Finset.univ.filter fun bm : Fin B × Fin M ↦
          purineParity k (pA bm.2 bm.1) ≠ purineParity k (pB bm.2 bm.1)).card := by
    refine Finset.card_bij (fun idx _ ↦ finProdFinEquiv.symm idx) ?_ ?_ ?_
    · intro idx hidx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx ⊢
      exact hidx
    · intro idx₁ _ idx₂ _ h
      exact finProdFinEquiv.symm.injective h
    · intro bm hbm
      rcases bm with ⟨b, m⟩
      refine ⟨finProdFinEquiv (b, m), ?_, finProdFinEquiv.symm_apply_apply (b, m)⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hbm ⊢
      simpa only [assembleMaskBits_finProdFinEquiv] using hbm
  rw [hcard]
  refine Finset.card_le_card fun bm hbm ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hbm ⊢
  intro heq
  exact hbm (congrArg (purineParity k) heq)

end Papers.arxiv_2603_17149

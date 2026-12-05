module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gonzalo Sharif Curi Martínez, Rodrigo
   Ramele, "Renting the Cracking Machine with a Cost-and-Time Analysis of Exhaustive DES-56 Key
   Search in the Cloud", arXiv:2607.23443, https://arxiv.org/abs/2607.23443. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_23443.DES
import Mathlib.Tactic.FinCases

/-!
# Correctness of DES Implementation Optimizations (Section 3.3)

This module formalizes and proves bit-for-bit extensional equivalence of the three algebraic DES
implementation optimizations described in Section 3.3 (`main.tex:255-286`) of Curi Martínez and
Ramele (`arXiv:2607.23443`):

1. **SP-tables** (`main.tex:261-265`): linearity of `P` over XOR and pairwise bit-disjointness of
   the 8 S-box outputs reduce the S-box + `P` stage to 8 lookups into a 2048-byte `SP[8][64]` table
   combined by 7 bitwise ORs (equivalently 7 XORs).
2. **Byte-indexed LUTs for `IP`, `IP⁻¹`, `PC-1`, `PC-2`** (`main.tex:267-270`): general bytewise
   decomposition theorem for any bit-selection table `Fin m → Fin (8 * B)`, instantiated to all
   four DES bit tables (totaling `62 * 1024 = 63488` bytes = 62 KiB).
3. **Direct bit-shift expansion `E` fused with subkey XOR and SP-tables** (`main.tex:272-274`):
   8 constant shift/rotation expressions compute each 6-bit expansion slice without materializing
   the 48-bit `E(R)` word.

## Main results

* `Papers.arxiv_2607_23443.spRoundOr_eq_desRoundFn`,
  `Papers.arxiv_2607_23443.spRoundXor_eq_desRoundFn`,
  `Papers.arxiv_2607_23443.spTable_byteSize`: exact equivalence of SP-table round evaluation
  (with OR or XOR) to the standard FIPS-46 round function and L1 footprint (`2048` bytes).
* `Papers.arxiv_2607_23443.evalByteLutOr_eq_bitSelect`,
  `Papers.arxiv_2607_23443.evalByteLutXor_eq_bitSelect`,
  `Papers.arxiv_2607_23443.byteLut_total_bytes`: general byte-indexed LUT decomposition
  theorem, concrete corollaries for `IP`, `IP⁻¹`, `PC-1`, and `PC-2`, and L2 footprint (`62 KiB`).
* `Papers.arxiv_2607_23443.directExpandSlice_eq_extract6_expandE`,
  `Papers.arxiv_2607_23443.fusedRoundFn_eq_desRoundFn`: exact equivalence of fused direct
  bit-shift expansion + subkey XOR + SP-table lookup.
* `Papers.arxiv_2607_23443.desEncryptFast_eq_desEncrypt`,
  `Papers.arxiv_2607_23443.desDecryptFast_eq_desDecrypt`: end-to-end equivalence of the fully
  optimized DES engine to standard bit-by-bit FIPS-46 DES for all keys and blocks.
-/

public section

namespace Papers.arxiv_2607_23443

/-! ### Disjoint-support XOR/OR equivalence (`main.tex:261-265`) -/

/-- For bitwise-disjoint words (`a &&& b = 0`), bitwise XOR equals bitwise OR. -/
theorem xor_eq_or_of_and_eq_zero {n : ℕ} {a b : BitVec n} (h : a &&& b = 0#n) :
    a ^^^ b = a ||| b := by
  apply BitVec.eq_of_getMsbD_eq
  intro i hi
  have hbit := congrArg (fun v : BitVec n => v.getMsbD i) h
  simp only [BitVec.getMsbD_and, BitVec.getMsbD_zero] at hbit
  simp only [BitVec.getMsbD_xor, BitVec.getMsbD_or]
  cases ha : a.getMsbD i <;> cases hb : b.getMsbD i <;> simp_all

/-- Distinct S-box output nibbles occupy pairwise disjoint bit positions in the 32-bit word
(`main.tex:261-262`). -/
theorem placeNibble_disjoint {s t : Fin 8} (hst : s ≠ t) (u v : BitVec 4) :
    placeNibble s u &&& placeNibble t v = 0#32 := by
  apply BitVec.eq_of_getMsbD_eq
  intro i hi
  simp only [BitVec.getMsbD_and, BitVec.getMsbD_zero, getMsbD_placeNibble _ _ hi]
  by_cases hs : i / 4 = s.val
  · simp [hs, Fin.val_ne_of_ne hst]
  · simp [hs]

/-! ### Optimization 1: Precomputed SP-tables (`main.tex:261-265`) -/

/-- Precomputed `SP[s][i]` entry: permutation `P` applied to S-box `s`'s output placed in its
4-bit nibble position (`main.tex:263-265`). -/
@[expose] def spTable (s : Fin 8) (i : BitVec 6) : BitVec 32 :=
  permP (placeNibble s (sboxLookup s i))

/-- Total byte footprint of the `8 × 64` table of 4-byte (`32`-bit) `SP` entries. -/
@[expose] def spTableBytes : ℕ := 8 * 64 * 4

/-- Total byte size of the `8 × 64 × 4` byte `SP` table fitting in L1 cache (`main.tex:264`). -/
theorem spTable_byteSize : spTableBytes = 2048 := by decide

/-- Outputs of distinct `SP` tables occupy pairwise disjoint bit positions in the 32-bit word. -/
theorem spTable_disjoint {s t : Fin 8} (hst : s ≠ t) (i j : BitVec 6) :
    spTable s i &&& spTable t j = 0#32 := by
  rw [spTable, spTable, ← permP_and, placeNibble_disjoint hst, permP_zero]

/-- Feistel round computed via 8 `SP`-table lookups and 7 bitwise ORs (`main.tex:265`). -/
@[expose] def spRoundOr (subkey : BitVec 48) (r : BitVec 32) : BitVec 32 :=
  let x := expandE r ^^^ subkey
  spTable 0 (extract6 0 x) ||| spTable 1 (extract6 1 x) |||
  spTable 2 (extract6 2 x) ||| spTable 3 (extract6 3 x) |||
  spTable 4 (extract6 4 x) ||| spTable 5 (extract6 5 x) |||
  spTable 6 (extract6 6 x) ||| spTable 7 (extract6 7 x)

/-- Feistel round computed via 8 `SP`-table lookups and 7 bitwise XORs (`main.tex:262`). -/
@[expose] def spRoundXor (subkey : BitVec 48) (r : BitVec 32) : BitVec 32 :=
  let x := expandE r ^^^ subkey
  spTable 0 (extract6 0 x) ^^^ spTable 1 (extract6 1 x) ^^^
  spTable 2 (extract6 2 x) ^^^ spTable 3 (extract6 3 x) ^^^
  spTable 4 (extract6 4 x) ^^^ spTable 5 (extract6 5 x) ^^^
  spTable 6 (extract6 6 x) ^^^ spTable 7 (extract6 7 x)

/-- Exact equivalence of the OR-based `SP`-table round to the standard FIPS-46 Feistel round
(`main.tex:261-265`). -/
theorem spRoundOr_eq_desRoundFn (subkey : BitVec 48) (r : BitVec 32) :
    spRoundOr subkey r = desRoundFn subkey r := by
  rw [desRoundFn_eq_or_permP_nibble]
  simp only [spRoundOr, spTable]

private theorem xor_eq_or_chain {n : ℕ} (f : Fin 8 → BitVec n)
    (hdisj : ∀ s t : Fin 8, s ≠ t → f s &&& f t = 0#n) :
    (((((((f 0 ^^^ f 1) ^^^ f 2) ^^^ f 3) ^^^ f 4) ^^^ f 5) ^^^ f 6) ^^^ f 7) =
    (((((((f 0 ||| f 1) ||| f 2) ||| f 3) ||| f 4) ||| f 5) ||| f 6) ||| f 7) := by
  apply BitVec.eq_of_getMsbD_eq
  intro i hi
  have hpair : ∀ s t : Fin 8, s ≠ t → (f s).getMsbD i = true → (f t).getMsbD i = false := by
    intro s t hst hs
    have h0 := congrArg (fun v : BitVec n => v.getMsbD i) (hdisj s t hst)
    simp only [BitVec.getMsbD_and, BitVec.getMsbD_zero, hs, Bool.true_and] at h0
    exact h0
  simp only [BitVec.getMsbD_xor, BitVec.getMsbD_or]
  by_cases h0 : (f 0).getMsbD i = true
  · simp [h0, hpair 0 1 (by decide) h0, hpair 0 2 (by decide) h0, hpair 0 3 (by decide) h0,
      hpair 0 4 (by decide) h0, hpair 0 5 (by decide) h0, hpair 0 6 (by decide) h0,
      hpair 0 7 (by decide) h0]
  · by_cases h1 : (f 1).getMsbD i = true
    · simp [h0, h1, hpair 1 2 (by decide) h1, hpair 1 3 (by decide) h1,
        hpair 1 4 (by decide) h1, hpair 1 5 (by decide) h1, hpair 1 6 (by decide) h1,
        hpair 1 7 (by decide) h1]
    · by_cases h2 : (f 2).getMsbD i = true
      · simp [h0, h1, h2, hpair 2 3 (by decide) h2, hpair 2 4 (by decide) h2,
          hpair 2 5 (by decide) h2, hpair 2 6 (by decide) h2, hpair 2 7 (by decide) h2]
      · by_cases h3 : (f 3).getMsbD i = true
        · simp [h0, h1, h2, h3, hpair 3 4 (by decide) h3, hpair 3 5 (by decide) h3,
            hpair 3 6 (by decide) h3, hpair 3 7 (by decide) h3]
        · by_cases h4 : (f 4).getMsbD i = true
          · simp [h0, h1, h2, h3, h4, hpair 4 5 (by decide) h4, hpair 4 6 (by decide) h4,
              hpair 4 7 (by decide) h4]
          · by_cases h5 : (f 5).getMsbD i = true
            · simp [h0, h1, h2, h3, h4, h5, hpair 5 6 (by decide) h5, hpair 5 7 (by decide) h5]
            · by_cases h6 : (f 6).getMsbD i = true
              · simp [h0, h1, h2, h3, h4, h5, h6, hpair 6 7 (by decide) h6]
              · simp [h0, h1, h2, h3, h4, h5, h6]

/-- Exact equivalence of the XOR-based `SP`-table round (`P(sbox_out) = ⊕_{s=0}^7 P(X_s)`) to
the standard FIPS-46 Feistel round (`main.tex:262`). -/
theorem spRoundXor_eq_desRoundFn (subkey : BitVec 48) (r : BitVec 32) :
    spRoundXor subkey r = desRoundFn subkey r := by
  rw [← spRoundOr_eq_desRoundFn]
  exact xor_eq_or_chain
    (fun s => spTable s (extract6 s (expandE r ^^^ subkey)))
    (fun s t hst => spTable_disjoint hst _ _)

/-! ### Optimization 2: Byte-indexed LUTs for `IP`, `IP⁻¹`, `PC-1`, `PC-2` (`main.tex:267-270`) -/

/-- Extract the `k`-th big-endian byte `(x >>> (8 * (B - 1 - k))) & 0xFF` of an `8 * B`-bit word
(`main.tex:268`). -/
@[expose] def extractByte {B : ℕ} (k : Fin B) (x : BitVec (8 * B)) : BitVec 8 :=
  (x >>> (8 * (B - 1 - k.val))).setWidth 8

theorem getMsbD_extractByte {B : ℕ} (k : Fin B) (x : BitVec (8 * B)) {j : ℕ} (hj : j < 8) :
    (extractByte k x).getMsbD j = x.getMsbD (8 * k.val + j) := by
  rw [extractByte, BitVec.getMsbD_eq_getLsbD, BitVec.getMsbD_eq_getLsbD]
  have hlt1 : 7 - j < 8 := by omega
  have hlt2 : 8 * k.val + j < 8 * B := by omega
  simp only [hj, hlt2, decide_true, Bool.true_and, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight, hlt1]
  congr 1
  omega

/-- Precomputed byte-indexed lookup table entry `lut[k][byte]` for an arbitrary bit-selection map
`π : Fin m → Fin (8 * B)`. Output bit `i` is populated iff `π i` falls in byte `k`. -/
@[expose] def byteLutEntry {m B : ℕ} (π : Fin m → Fin (8 * B)) (k : Fin B) (byte : BitVec 8) :
    BitVec m :=
  ofMsbFn fun i =>
    if (π i).val / 8 = k.val then byte.getMsbD ((π i).val % 8) else false

/-- Distinct byte slices contribute to pairwise disjoint output bit positions. -/
theorem byteLutEntry_disjoint {m B : ℕ} (π : Fin m → Fin (8 * B)) {k₁ k₂ : Fin B}
    (hk : k₁ ≠ k₂) (b₁ b₂ : BitVec 8) :
    byteLutEntry π k₁ b₁ &&& byteLutEntry π k₂ b₂ = 0#m := by
  apply BitVec.eq_of_getMsbD_eq
  intro i hi
  simp only [BitVec.getMsbD_and, BitVec.getMsbD_zero, byteLutEntry, getMsbD_ofMsbFn, hi,
    ↓reduceDIte]
  by_cases h1 : (π ⟨i, hi⟩).val / 8 = k₁.val
  · simp [h1, Fin.val_ne_of_ne hk]
  · simp [h1]

/-- Evaluate `bitSelect π x` via byte-indexed LUT lookups combined with bitwise OR
(`main.tex:268`: `⋁_{k=0}^{B-1} lut[k][byte_k(x)]`). -/
@[expose] def evalByteLutOr {m : ℕ} (B : ℕ) (π : Fin m → Fin (8 * B)) (x : BitVec (8 * B)) :
    BitVec m :=
  (List.finRange B).foldl (fun acc k => acc ||| byteLutEntry π k (extractByte k x)) 0#m

/-- Evaluate `bitSelect π x` via byte-indexed LUT lookups combined with bitwise XOR. -/
@[expose] def evalByteLutXor {m : ℕ} (B : ℕ) (π : Fin m → Fin (8 * B)) (x : BitVec (8 * B)) :
    BitVec m :=
  (List.finRange B).foldl (fun acc k => acc ^^^ byteLutEntry π k (extractByte k x)) 0#m

private theorem getMsbD_foldl_or {m : ℕ} {β : Type*} (l : List β) (g : β → BitVec m)
    (init : BitVec m) (i : ℕ) :
    (l.foldl (fun acc b => acc ||| g b) init).getMsbD i =
      (init.getMsbD i || l.any (fun b => (g b).getMsbD i)) := by
  induction l generalizing init with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons, List.any_cons, ih, BitVec.getMsbD_or, Bool.or_assoc]

private theorem getMsbD_foldl_xor_unique {m : ℕ} {β : Type*} (l : List β) (g : β → BitVec m)
    (init : BitVec m) (i : ℕ)
    (huniq : ∀ b ∈ l, (g b).getMsbD i = true → ∀ c ∈ l, c ≠ b → (g c).getMsbD i = false)
    (hnodup : l.Nodup) :
    (l.foldl (fun acc b => acc ^^^ g b) init).getMsbD i =
      (init.getMsbD i ^^ l.any (fun b => (g b).getMsbD i)) := by
  induction l generalizing init with
  | nil => simp
  | cons a rest ih =>
    rw [List.nodup_cons] at hnodup
    obtain ⟨ha_not, hrest_nodup⟩ := hnodup
    have hrest_uniq : ∀ b ∈ rest, (g b).getMsbD i = true →
        ∀ c ∈ rest, c ≠ b → (g c).getMsbD i = false :=
      fun b hb hgb c hc hcb => huniq b (List.mem_cons_of_mem a hb) hgb c
        (List.mem_cons_of_mem a hc) hcb
    simp only [List.foldl_cons, List.any_cons]
    rw [ih _ hrest_uniq hrest_nodup, BitVec.getMsbD_xor]
    cases hga : (g a).getMsbD i
    · simp
    · have hall_false : rest.any (fun b => (g b).getMsbD i) = false := by
        rw [List.any_eq_false]
        intro b hb
        have hne : b ≠ a := fun h => ha_not (h ▸ hb)
        rw [huniq a (List.mem_cons_self ..) hga b (List.mem_cons_of_mem a hb) hne]
        decide
      simp [hall_false]

/-- General Byte-Indexed LUT Decomposition Theorem (OR form, `main.tex:267-268`): any bit
selection `π : Fin m → Fin (8 * B)` decomposes identically as the bitwise OR of `B` byte-indexed
table lookups. -/
theorem evalByteLutOr_eq_bitSelect {m B : ℕ} (π : Fin m → Fin (8 * B)) (x : BitVec (8 * B)) :
    evalByteLutOr B π x = bitSelect π x := by
  apply BitVec.eq_of_getMsbD_eq
  intro i hi
  rw [evalByteLutOr, getMsbD_foldl_or, BitVec.getMsbD_zero, Bool.false_or,
    getMsbD_bitSelect_of_lt _ _ hi]
  set p := π ⟨i, hi⟩ with hp_def
  have hbyte_lt : p.val / 8 < B := by omega
  let k₀ : Fin B := ⟨p.val / 8, hbyte_lt⟩
  have hmod_lt : p.val % 8 < 8 := Nat.mod_lt p.val (by omega)
  have hrec : 8 * k₀.val + p.val % 8 = p.val := by
    change 8 * (p.val / 8) + p.val % 8 = p.val
    omega
  cases hx : x.getMsbD p.val
  · rw [List.any_eq_false]
    intro k _
    simp only [byteLutEntry, getMsbD_ofMsbFn, hi, ↓reduceDIte]
    split_ifs with hk
    · have hk_eq : k = k₀ := Fin.ext hk.symm
      rw [hk_eq, getMsbD_extractByte k₀ x hmod_lt, hrec, hx]
      decide
    · decide
  · rw [List.any_eq_true]
    refine ⟨k₀, List.mem_finRange k₀, ?_⟩
    simp only [byteLutEntry, getMsbD_ofMsbFn, hi, ↓reduceDIte, ← hp_def, k₀, ↓reduceIte]
    rw [getMsbD_extractByte ⟨p.val / 8, hbyte_lt⟩ x hmod_lt]
    have hrec' : 8 * (p.val / 8) + p.val % 8 = p.val := by omega
    rw [hrec']
    exact hx

/-- General Byte-Indexed LUT Decomposition Theorem (XOR form, `main.tex:267-268`): because each
output bit depends on a unique input byte, the XOR and OR byte-LUT evaluations agree identically
with `bitSelect π x`. -/
theorem evalByteLutXor_eq_bitSelect {m B : ℕ} (π : Fin m → Fin (8 * B)) (x : BitVec (8 * B)) :
    evalByteLutXor B π x = bitSelect π x := by
  rw [← evalByteLutOr_eq_bitSelect]
  apply BitVec.eq_of_getMsbD_eq
  intro i hi
  rw [evalByteLutOr, evalByteLutXor, getMsbD_foldl_or, BitVec.getMsbD_zero, Bool.false_or]
  rw [getMsbD_foldl_xor_unique _ _ _ i _ (List.nodup_finRange B), BitVec.getMsbD_zero,
    Bool.false_xor]
  intro k₁ _ hk₁ k₂ _ hne
  have h0 := congrArg (fun v : BitVec m => v.getMsbD i)
    (byteLutEntry_disjoint π hne.symm (extractByte k₁ x) (extractByte k₂ x))
  simp only [BitVec.getMsbD_and, BitVec.getMsbD_zero, hk₁, Bool.true_and] at h0
  exact h0

/-- Byte-LUT equivalence for DES Initial Permutation `IP` (`main.tex:268`). -/
theorem ipByteLut_eq_ip (x : BitVec 64) : evalByteLutOr 8 ipTable x = ip x := by
  rw [evalByteLutOr_eq_bitSelect (B := 8) ipTable x]
  apply BitVec.eq_of_getMsbD_eq
  intro i hi
  rw [getMsbD_bitSelect_of_lt _ _ hi, getMsbD_ip _ hi]

/-- Byte-LUT equivalence for DES Final Permutation `IP⁻¹` (`main.tex:267-269`). -/
theorem ipInvByteLut_eq_ipInv (x : BitVec 64) : evalByteLutOr 8 ipInvTable x = ipInv x := by
  rw [evalByteLutOr_eq_bitSelect (B := 8) ipInvTable x]
  apply BitVec.eq_of_getMsbD_eq
  intro i hi
  rw [getMsbD_bitSelect_of_lt _ _ hi, getMsbD_ipInv _ hi]

/-- Byte-LUT equivalence for DES Permuted Choice 1 `PC-1` (`main.tex:267-269`). -/
theorem pc1ByteLut_eq_pc1 (k : BitVec 64) : evalByteLutOr 8 pc1Table k = pc1 k := by
  rw [evalByteLutOr_eq_bitSelect (B := 8) pc1Table k]
  apply BitVec.eq_of_getMsbD_eq
  intro i hi
  rw [getMsbD_bitSelect_of_lt _ _ hi, getMsbD_pc1 _ hi]

/-- Byte-LUT equivalence for DES Permuted Choice 2 `PC-2` (`main.tex:267-270`, 7 input bytes). -/
theorem pc2ByteLut_eq_pc2 (cd : BitVec 56) : evalByteLutOr 7 pc2Table cd = pc2 cd := by
  rw [evalByteLutOr_eq_bitSelect (B := 7) pc2Table cd]
  apply BitVec.eq_of_getMsbD_eq
  intro i hi
  rw [getMsbD_bitSelect_of_lt _ _ hi, getMsbD_pc2 _ hi]

/-- Total byte footprint of the four byte-indexed LUTs (`IP`, `IP⁻¹`, `PC-1`: `8 × 256 × 8` bytes
each; `PC-2`: `7 × 256 × 8` bytes). -/
@[expose] def byteLutTotalBytes : ℕ := 3 * (8 * 256 * 8) + 7 * 256 * 8

/-- Exact total memory footprint of the four byte-indexed LUTs: `63488` bytes = `62 KiB`, fitting
in L2 cache (`main.tex:268-270`). -/
theorem byteLut_total_bytes : byteLutTotalBytes = 62 * 1024 := by decide

/-! ### Optimization 3: Direct bit-shift expansion `E` fused with SP-tables (`main.tex:272-274`) -/

/-- Direct constant bit-shift/rotation formula computing the `s`-th 6-bit slice of the DES
expansion `E(R)` without materializing a 48-bit expanded word (`main.tex:272-274`). -/
@[expose] def directExpandSlice (s : Fin 8) (r : BitVec 32) : BitVec 6 :=
  match s.val with
  | 0 => (r.rotateRight 27).setWidth 6
  | 1 => (r >>> 23).setWidth 6
  | 2 => (r >>> 19).setWidth 6
  | 3 => (r >>> 15).setWidth 6
  | 4 => (r >>> 11).setWidth 6
  | 5 => (r >>> 7).setWidth 6
  | 6 => (r >>> 3).setWidth 6
  | _ => (r.rotateLeft 1).setWidth 6

private theorem getMsbD_directExpandSlice_bit (s : Fin 8) (r : BitVec 32) (j : Fin 6) :
    (directExpandSlice s r).getMsbD j.val =
      r.getMsbD (expTable ⟨6 * s.val + j.val, by omega⟩).val := by
  fin_cases s <;> fin_cases j <;>
    simp only [directExpandSlice, BitVec.getMsbD_eq_getLsbD, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_rotateRight, BitVec.getLsbD_rotateLeft, BitVec.getLsbD_ushiftRight] <;>
    rfl

/-- Exact equivalence of the 8 direct constant bit-shift expressions to the 48-bit FIPS-46
expansion table `E(R)` (`main.tex:272-274`). -/
theorem directExpandSlice_eq_extract6_expandE (s : Fin 8) (r : BitVec 32) :
    directExpandSlice s r = extract6 s (expandE r) := by
  apply BitVec.eq_of_getMsbD_eq
  intro j hj
  rw [getMsbD_extract6 s (expandE r) hj, getMsbD_expandE r (by omega)]
  exact getMsbD_directExpandSlice_bit s r ⟨j, hj⟩

/-- Fully fused DES Feistel round (`main.tex:272-274`): direct bit-shift expansion fused with
6-bit subkey XOR and 8 `SP`-table lookups combined by 7 bitwise ORs, never materializing `E(R)`. -/
@[expose] def fusedRoundFn (subkey : BitVec 48) (r : BitVec 32) : BitVec 32 :=
  spTable 0 (directExpandSlice 0 r ^^^ extract6 0 subkey) |||
  spTable 1 (directExpandSlice 1 r ^^^ extract6 1 subkey) |||
  spTable 2 (directExpandSlice 2 r ^^^ extract6 2 subkey) |||
  spTable 3 (directExpandSlice 3 r ^^^ extract6 3 subkey) |||
  spTable 4 (directExpandSlice 4 r ^^^ extract6 4 subkey) |||
  spTable 5 (directExpandSlice 5 r ^^^ extract6 5 subkey) |||
  spTable 6 (directExpandSlice 6 r ^^^ extract6 6 subkey) |||
  spTable 7 (directExpandSlice 7 r ^^^ extract6 7 subkey)

private theorem extract6_xor (s : Fin 8) (a b : BitVec 48) :
    extract6 s (a ^^^ b) = extract6 s a ^^^ extract6 s b := by
  apply BitVec.eq_of_getMsbD_eq
  intro j hj
  simp only [BitVec.getMsbD_xor, getMsbD_extract6 _ _ hj]

/-- Exact equivalence of the fused Feistel round (`directExpandSlice` + subkey XOR + `SP`-tables)
to the standard FIPS-46 Feistel round `f(R, K_i)` (`main.tex:272-274`). -/
theorem fusedRoundFn_eq_desRoundFn (subkey : BitVec 48) (r : BitVec 32) :
    fusedRoundFn subkey r = desRoundFn subkey r := by
  rw [← spRoundOr_eq_desRoundFn]
  simp only [fusedRoundFn, spRoundOr, extract6_xor, directExpandSlice_eq_extract6_expandE]

/-! ### End-to-end equivalence of the fully optimized DES implementation (`main.tex:282-286`) -/

/-- Recursive step of the byte-LUT optimized DES key schedule using `PC-2` byte LUTs. -/
@[expose] def keyScheduleFastGo (shifts : List ℕ) (c d : BitVec 28) : List (BitVec 48) :=
  match shifts with
  | [] => []
  | s :: rest =>
    let c' := c.rotateLeft s
    let d' := d.rotateLeft s
    evalByteLutOr 7 pc2Table (c' ++ d') :: keyScheduleFastGo rest c' d'

/-- Optimized 16-round key schedule using byte-indexed LUTs for `PC-1` and `PC-2`. -/
@[expose] def keyScheduleFast (k : BitVec 64) : List (BitVec 48) :=
  let k56 := evalByteLutOr 8 pc1Table k
  keyScheduleFastGo keyShifts ((k56 >>> 28).setWidth 28) (k56.setWidth 28)

private theorem keyScheduleFastGo_eq (shifts : List ℕ) (c d : BitVec 28) :
    keyScheduleFastGo shifts c d = keyScheduleGo shifts c d := by
  induction shifts generalizing c d with
  | nil => simp [keyScheduleFastGo]
  | cons s rest ih =>
    simp only [keyScheduleFastGo, keyScheduleGo_cons, pc2ByteLut_eq_pc2, ih]

theorem keyScheduleFast_eq_keySchedule (k : BitVec 64) :
    keyScheduleFast k = keySchedule k := by
  rw [keySchedule_eq_go]
  simp only [keyScheduleFast, pc1ByteLut_eq_pc1, keyScheduleFastGo_eq]

/-- Optimized DES core using byte-indexed `IP`/`IP⁻¹` LUTs and the fused `SP`/shift round. -/
@[expose] def desEncryptCoreFast (subkeys : List (BitVec 48)) (x : BitVec 64) : BitVec 64 :=
  let lr := subkeys.foldl (fun q sk => (q.2, q.1 ^^^ fusedRoundFn sk q.2))
    (split64 (evalByteLutOr 8 ipTable x))
  evalByteLutOr 8 ipInvTable (join64 lr.swap)

/-- Fully optimized DES encryption combining SP-tables, byte-indexed LUTs, and direct bit-shift
expansion (`main.tex:255-286`). -/
@[expose] def desEncryptFast (k m : BitVec 64) : BitVec 64 :=
  desEncryptCoreFast (keyScheduleFast k) m

/-- Fully optimized DES decryption combining SP-tables, byte-indexed LUTs, and direct bit-shift
expansion. -/
@[expose] def desDecryptFast (k c : BitVec 64) : BitVec 64 :=
  desEncryptCoreFast (keyScheduleFast k).reverse c

private theorem foldl_fusedRoundFn_eq (subkeys : List (BitVec 48)) (p : BitVec 32 × BitVec 32) :
    subkeys.foldl (fun q sk => (q.2, q.1 ^^^ fusedRoundFn sk q.2)) p =
      desFeistelFold subkeys p := by
  induction subkeys generalizing p with
  | nil => simp
  | cons sk rest ih =>
    rw [List.foldl_cons, desFeistelFold_cons, ih, fusedRoundFn_eq_desRoundFn]

private theorem desEncryptCoreFast_eq (subkeys : List (BitVec 48)) (x : BitVec 64) :
    desEncryptCoreFast subkeys x = desEncryptCore subkeys x := by
  rw [desEncryptCore_eq_ipInv]
  simp only [desEncryptCoreFast, ipByteLut_eq_ip, ipInvByteLut_eq_ipInv, foldl_fusedRoundFn_eq]

/-- End-to-end equivalence: the fully optimized DES encryption agrees bit-for-bit with standard
FIPS-46 DES for every 64-bit key `k` and 64-bit plaintext `m` (`main.tex:282-286`). -/
theorem desEncryptFast_eq_desEncrypt (k m : BitVec 64) :
    desEncryptFast k m = desEncrypt k m := by
  rw [desEncrypt_eq_core]
  simp only [desEncryptFast, keyScheduleFast_eq_keySchedule, desEncryptCoreFast_eq]

/-- End-to-end equivalence: the fully optimized DES decryption agrees bit-for-bit with standard
FIPS-46 DES decryption for every 64-bit key `k` and 64-bit ciphertext `c`. -/
theorem desDecryptFast_eq_desDecrypt (k c : BitVec 64) :
    desDecryptFast k c = desDecrypt k c := by
  rw [desDecrypt_eq_core]
  simp only [desDecryptFast, keyScheduleFast_eq_keySchedule, desEncryptCoreFast_eq]

end Papers.arxiv_2607_23443

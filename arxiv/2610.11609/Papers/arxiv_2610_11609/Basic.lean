module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuki Ota, Takayuki Osa, Tatsuya Harada,
   "Three Improved Lower Bounds for Binary Error-Correcting Codes", arXiv:2610.11609 (v1),
   https://arxiv.org/abs/2610.11609. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.JohnsonElias
public import PaperLib.InformationTheory.Coding.SpherePacking

import Mathlib.Data.Fin.VecNotation

/-!
# Binary $(n, M, d)$ Codes, Nearest-Neighbor Error Correction, and Packing Bounds

This module formalizes the preliminaries and structural properties of binary error-correcting
codes from Sections 2 and 3 of Kazuki Ota, Takayuki Osa, and Tatsuya Harada,
*Three Improved Lower Bounds for Binary Error-Correcting Codes* (`arXiv:2610.11609v1`):

1. **Binary $(n, M, d)$ codes and nearest-neighbor decoding**: `IsBinaryCode`, its connection to
   the extremal code size $A_2(n, d) = \mathrm{TauCeti.maxHammingCodeCard}\ 2\ n\ d$, and unique
   nearest-neighbor error correction of up to $\lfloor(d - 1) / 2\rfloor$ bit errors.
2. **Illustrative $(5, 4, 3)$ binary code**: the four-word code
   $S = \{00000, 00111, 11001, 11110\}$, its pairwise Hamming distances $\{3, 3, 4, 4, 3, 3\}$,
   single-bit error correction, and two-bit error misdecoding.
3. **Binary code packing, parity extension/puncturing, and block concatenation**:
   characterization of $A_2(n, d)$, the odd-distance parity-extension/puncturing identity
   $A_2(n, d) = A_2(n + 1, d + 1)$ for odd $d$, and the multi-block compounding inequality
   $A_2(n, d)^k \le A_2(n k, d)$.

## Main declarations

* `Papers.arxiv_2610_11609.IsBinaryCode`, `Papers.arxiv_2610_11609.isBinaryCode_def`,
  `Papers.arxiv_2610_11609.isBinaryCode_iff`,
  `Papers.arxiv_2610_11609.IsBinaryCode.card_le_maxHammingCodeCard`.
* `Papers.arxiv_2610_11609.hammingDist_lt_of_isBinaryCode`,
  `Papers.arxiv_2610_11609.nearest_neighbor_corrects_floor_half`.
* `Papers.arxiv_2610_11609.exampleCode5_4_3`,
  `Papers.arxiv_2610_11609.isBinaryCode_exampleCode5_4_3`,
  `Papers.arxiv_2610_11609.exampleCode5_4_3_pairwise_dists`,
  `Papers.arxiv_2610_11609.exampleCode5_4_3_corrects_single_bit_error`,
  `Papers.arxiv_2610_11609.exampleCode5_4_3_misdecodes_two_bit_error`.
* `Papers.arxiv_2610_11609.maxHammingCodeCard_two_eq_sup`,
  `Papers.arxiv_2610_11609.maxHammingCodeCard_two_odd_eq_succ`,
  `Papers.arxiv_2610_11609.pow_maxHammingCodeCard_two_le_mul`.

## Source correspondence

* `code_arxiv.tex` (`arXiv:2610.11609v1`):
  * Section 2 (lines 104–111): `IsBinaryCode`, `hammingDist_lt_of_isBinaryCode`,
    `nearest_neighbor_corrects_floor_half`.
  * Figure 1 (`\label{fig:error-correction-example}`, lines 120–131): `exampleCode5_4_3`,
    `isBinaryCode_exampleCode5_4_3`, `exampleCode5_4_3_pairwise_dists`,
    `exampleCode5_4_3_corrects_single_bit_error`, `exampleCode5_4_3_misdecodes_two_bit_error`.
  * Definition 2.1 (`\label{def:binary-code-packing}`, lines 133–143):
    `maxHammingCodeCard_two_eq_sup`, `IsBinaryCode.card_le_maxHammingCodeCard`.
  * Section 3 (lines 186–195): `maxHammingCodeCard_two_odd_eq_succ`,
    `pow_maxHammingCodeCard_two_le_mul`.
-/

public section

namespace Papers.arxiv_2610_11609

open Finset

/-! ### 1. Binary $(n, M, d)$ codes and nearest-neighbor error correction -/

/-- A binary $(n, M, d)$ code is a finite set `S` of `M` binary words of length `n` whose
distinct codewords have pairwise Hamming distance at least `d`. -/
@[expose] def IsBinaryCode (n M d : ℕ) (S : Finset (Fin n → Fin 2)) : Prop :=
  S.card = M ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → d ≤ hammingDist x y

/-- Definitional expansion of `IsBinaryCode`. -/
theorem isBinaryCode_def (n M d : ℕ) (S : Finset (Fin n → Fin 2)) :
    IsBinaryCode n M d S =
      (S.card = M ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → d ≤ hammingDist x y) := rfl

/-- Membership-level characterization of `IsBinaryCode`. -/
@[simp]
theorem isBinaryCode_iff {n M d : ℕ} {S : Finset (Fin n → Fin 2)} :
    IsBinaryCode n M d S ↔ S.card = M ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → d ≤ hammingDist x y :=
  Iff.rfl

/-- Cardinality of a binary $(n, M, d)$ code. -/
theorem IsBinaryCode.card_eq {n M d : ℕ} {S : Finset (Fin n → Fin 2)}
    (hS : IsBinaryCode n M d S) : S.card = M := hS.1

/-- Minimum pairwise Hamming distance bound of a binary $(n, M, d)$ code. -/
theorem IsBinaryCode.dist_ge {n M d : ℕ} {S : Finset (Fin n → Fin 2)}
    (hS : IsBinaryCode n M d S) {x y : Fin n → Fin 2} (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) :
    d ≤ hammingDist x y := hS.2 x hx y hy hne

/-- Any binary $(n, M, d)$ code satisfies $M \le A_2(n, d)$. -/
theorem IsBinaryCode.card_le_maxHammingCodeCard {n M d : ℕ} {S : Finset (Fin n → Fin 2)}
    (hS : IsBinaryCode n M d S) : M ≤ TauCeti.maxHammingCodeCard 2 n d := by
  rw [← hS.card_eq]
  exact TauCeti.card_le_maxHammingCodeCard hS.2 (Fintype.card_fin n) (Fintype.card_fin 2)

/-- Nearest-neighbor separation: in a binary code of minimum distance at least `d` with
`2 * t + 1 ≤ d`, any received word `y` within Hamming distance `t` of a codeword `c₁` is
strictly closer to `c₁` than to any other codeword `c₂`. -/
theorem hammingDist_lt_of_isBinaryCode {n M d t : ℕ} {S : Finset (Fin n → Fin 2)}
    (hS : IsBinaryCode n M d S) (ht : 2 * t + 1 ≤ d) {c₁ c₂ y : Fin n → Fin 2}
    (hc₁ : c₁ ∈ S) (hc₂ : c₂ ∈ S) (hne : c₁ ≠ c₂) (hy : hammingDist y c₁ ≤ t) :
    hammingDist y c₁ < hammingDist y c₂ := by
  have htri : hammingDist c₁ c₂ ≤ hammingDist y c₁ + hammingDist y c₂ := by
    simpa only [hammingDist_comm c₁ y] using hammingDist_triangle c₁ y c₂
  have hd : d ≤ hammingDist c₁ c₂ := hS.dist_ge hc₁ hc₂ hne
  linarith

/-- Nearest-neighbor decoding corrects any error pattern of weight at most
`⌊(d - 1) / 2⌋`. -/
theorem nearest_neighbor_corrects_floor_half {n M d : ℕ} {S : Finset (Fin n → Fin 2)}
    (hS : IsBinaryCode n M d S) {c₁ c₂ y : Fin n → Fin 2}
    (hc₁ : c₁ ∈ S) (hc₂ : c₂ ∈ S) (hne : c₁ ≠ c₂)
    (hy : hammingDist y c₁ ≤ (d - 1) / 2) :
    hammingDist y c₁ < hammingDist y c₂ := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hyc : y = c₁ := hammingDist_eq_zero.mp (by omega)
    subst hyc
    simpa using hammingDist_pos.mpr hne
  · have ht : 2 * ((d - 1) / 2) + 1 ≤ d := by omega
    exact hammingDist_lt_of_isBinaryCode hS ht hc₁ hc₂ hne hy

/-! ### 2. Illustrative $(5, 4, 3)$ code (Figure 1) -/

/-- The codeword `00000` in `{0, 1}^5`. -/
@[expose] def exampleWord00000 : Fin 5 → Fin 2 := ![0, 0, 0, 0, 0]

/-- The codeword `00111` in `{0, 1}^5`. -/
@[expose] def exampleWord00111 : Fin 5 → Fin 2 := ![0, 0, 1, 1, 1]

/-- The codeword `11001` in `{0, 1}^5`. -/
@[expose] def exampleWord11001 : Fin 5 → Fin 2 := ![1, 1, 0, 0, 1]

/-- The codeword `11110` in `{0, 1}^5`. -/
@[expose] def exampleWord11110 : Fin 5 → Fin 2 := ![1, 1, 1, 1, 0]

/-- The $(5, 4, 3)$ binary code $S = \{00000, 00111, 11001, 11110\}$ of Figure 1. -/
@[expose] def exampleCode5_4_3 : Finset (Fin 5 → Fin 2) :=
  {exampleWord00000, exampleWord00111, exampleWord11001, exampleWord11110}

/-- Exact pairwise Hamming distances among the four codewords of `exampleCode5_4_3`. -/
theorem exampleCode5_4_3_pairwise_dists :
    hammingDist exampleWord00000 exampleWord00111 = 3 ∧
      hammingDist exampleWord00000 exampleWord11001 = 3 ∧
      hammingDist exampleWord00000 exampleWord11110 = 4 ∧
      hammingDist exampleWord00111 exampleWord11001 = 4 ∧
      hammingDist exampleWord00111 exampleWord11110 = 3 ∧
      hammingDist exampleWord11001 exampleWord11110 = 3 := by
  decide

/-- The set `exampleCode5_4_3` is a binary $(5, 4, 3)$ code. -/
theorem isBinaryCode_exampleCode5_4_3 : IsBinaryCode 5 4 3 exampleCode5_4_3 := by
  rw [isBinaryCode_iff]
  decide

/-- Single-bit error correction on `exampleCode5_4_3`: receiving `00001` after transmitting
`00000` yields distance `1` to `00000` and strictly larger distance to every other codeword. -/
theorem exampleCode5_4_3_corrects_single_bit_error :
    let y : Fin 5 → Fin 2 := ![0, 0, 0, 0, 1]
    hammingDist y exampleWord00000 = 1 ∧
      ∀ c ∈ exampleCode5_4_3, c ≠ exampleWord00000 →
        hammingDist y exampleWord00000 < hammingDist y c := by
  decide

/-- Two-bit error misdecoding on `exampleCode5_4_3`: receiving `00011` after transmitting
`00000` has distance `2` to `00000` but distance `1` to `00111`. -/
theorem exampleCode5_4_3_misdecodes_two_bit_error :
    let y : Fin 5 → Fin 2 := ![0, 0, 0, 1, 1]
    hammingDist y exampleWord00000 = 2 ∧
      hammingDist y exampleWord00111 = 1 ∧
      hammingDist y exampleWord00111 < hammingDist y exampleWord00000 := by
  decide

/-! ### 3. Binary code packing, parity extension/puncturing, and block concatenation -/

/-- Supremum characterization of the binary code packing number $A_2(n, d)$. -/
theorem maxHammingCodeCard_two_eq_sup (n d : ℕ)
    [DecidablePred fun S : Finset (Fin n → Fin 2) ↦
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → d ≤ hammingDist x y] :
    TauCeti.maxHammingCodeCard 2 n d =
      (Finset.univ.filter fun S : Finset (Fin n → Fin 2) ↦
        ∀ x ∈ S, ∀ y ∈ S, x ≠ y → d ≤ hammingDist x y).sup Finset.card :=
  TauCeti.maxHammingCodeCard_eq_sup 2 n d

/-- Appends an overall parity check bit `∑ i, x i : Fin 2` to a binary word `x`. -/
private def parityExtend {n : ℕ} (x : Fin n → Fin 2) : Fin (n + 1) → Fin 2 :=
  Fin.snoc (α := fun _ ↦ Fin 2) x (∑ i, x i)

private lemma hammingDist_snoc {n : ℕ} (x y : Fin n → Fin 2) (a b : Fin 2) :
    hammingDist (Fin.snoc (α := fun _ ↦ Fin 2) x a) (Fin.snoc (α := fun _ ↦ Fin 2) y b) =
      hammingDist x y + if a = b then 0 else 1 := by
  simp only [hammingDist, Finset.card_filter, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
    Fin.snoc_last]
  by_cases hab : a = b <;> simp [hab]

private lemma even_hammingDist_parityExtend {n : ℕ} (x y : Fin n → Fin 2) :
    Even (hammingDist (parityExtend x) (parityExtend y)) := by
  induction n with
  | zero =>
    have hxy : x = y := Subsingleton.elim x y
    subst hxy
    simp
  | succ n ih =>
    let x' : Fin n → Fin 2 := Fin.init x
    let y' : Fin n → Fin 2 := Fin.init y
    have hx : x = Fin.snoc (α := fun _ ↦ Fin 2) x' (x (Fin.last n)) :=
      (Fin.snoc_init_self x).symm
    have hy : y = Fin.snoc (α := fun _ ↦ Fin 2) y' (y (Fin.last n)) :=
      (Fin.snoc_init_self y).symm
    have hbase := ih x' y'
    have hdiff :
        hammingDist (parityExtend x) (parityExtend y) +
          (if ∑ i, x' i = ∑ i, y' i then 0 else 1) =
        hammingDist (parityExtend x') (parityExtend y') +
          (if x (Fin.last n) = y (Fin.last n) then 0 else 1) +
          (if ∑ i, x i = ∑ i, y i then 0 else 1) := by
      rw [hx, hy]
      simp only [parityExtend, hammingDist_snoc, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
        Fin.snoc_last]
      omega
    have hpar :
        (if ∑ i, x' i = ∑ i, y' i then 0 else 1) +
          (if x (Fin.last n) = y (Fin.last n) then 0 else 1) +
          (if ∑ i, x i = ∑ i, y i then 0 else 1) ∈ ({0, 2} : Set ℕ) := by
      have hsumx : ∑ i, x i = (∑ i, x' i) + x (Fin.last n) := by
        rw [hx]
        simp [Fin.sum_univ_castSucc]
      have hsumy : ∑ i, y i = (∑ i, y' i) + y (Fin.last n) := by
        rw [hy]
        simp [Fin.sum_univ_castSucc]
      rw [hsumx, hsumy]
      generalize ∑ i, x' i = sx at *
      generalize ∑ i, y' i = sy at *
      generalize x (Fin.last n) = lx at *
      generalize y (Fin.last n) = ly at *
      fin_cases sx <;> fin_cases sy <;> fin_cases lx <;> fin_cases ly <;> decide
    rcases hbase with ⟨k, hk⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hpar
    rcases hpar with h0 | h2
    · refine ⟨k, ?_⟩
      omega
    · by_cases hs : ∑ i, x' i = ∑ i, y' i
      · simp only [hs, ↓reduceIte, zero_add] at h2 hdiff
        refine ⟨k + 1, ?_⟩
        omega
      · simp only [hs, ↓reduceIte] at h2 hdiff
        refine ⟨k, ?_⟩
        omega

private lemma parityExtend_injective (n : ℕ) : Function.Injective (@parityExtend n) := by
  intro x y hxy
  funext i
  have hi := congrFun hxy i.castSucc
  simpa [parityExtend] using hi

private lemma le_hammingDist_init_add_one {n : ℕ} (x y : Fin (n + 1) → Fin 2) :
    hammingDist x y ≤ hammingDist (Fin.init x) (Fin.init y) + 1 := by
  have hx : x = Fin.snoc (α := fun _ ↦ Fin 2) (Fin.init x) (x (Fin.last n)) :=
    (Fin.snoc_init_self x).symm
  have hy : y = Fin.snoc (α := fun _ ↦ Fin 2) (Fin.init y) (y (Fin.last n)) :=
    (Fin.snoc_init_self y).symm
  conv_lhs => rw [hx, hy, hammingDist_snoc]
  split_ifs <;> omega

/-- Parity extension and puncturing identity: for every odd distance `d` and block length `n`,
$A_2(n, d) = A_2(n + 1, d + 1)$. -/
theorem maxHammingCodeCard_two_odd_eq_succ {n d : ℕ} (hd : Odd d) :
    TauCeti.maxHammingCodeCard 2 n d = TauCeti.maxHammingCodeCard 2 (n + 1) (d + 1) := by
  apply le_antisymm
  · obtain ⟨C, hC, hcard⟩ := TauCeti.exists_hammingCode_card_eq_maxHammingCodeCard 2 n d
    rw [← hcard, ← Finset.card_image_of_injective C (parityExtend_injective n)]
    refine TauCeti.card_le_maxHammingCodeCard (fun u hu v hv huv ↦ ?_)
      (Fintype.card_fin (n + 1)) (Fintype.card_fin 2)
    rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨y, hy, rfl⟩
    have hxy : x ≠ y := fun h ↦ huv (congrArg parityExtend h)
    have hdxy : d ≤ hammingDist x y := hC x hx y hy hxy
    have hdist_ge : d ≤ hammingDist (parityExtend x) (parityExtend y) := by
      simp only [parityExtend, hammingDist_snoc]
      omega
    have heven := even_hammingDist_parityExtend x y
    rcases hd with ⟨m, rfl⟩
    rcases heven with ⟨r, hr⟩
    omega
  · obtain ⟨C, hC, hcard⟩ :=
      TauCeti.exists_hammingCode_card_eq_maxHammingCodeCard 2 (n + 1) (d + 1)
    have hd1 : 1 ≤ d := by
      rcases hd with ⟨m, rfl⟩
      omega
    have hinj : Set.InjOn (Fin.init : (Fin (n + 1) → Fin 2) → (Fin n → Fin 2)) C := by
      intro x hx y hy hinit
      by_contra hxy
      have hdxy : d + 1 ≤ hammingDist x y := hC x hx y hy hxy
      have hbound := le_hammingDist_init_add_one x y
      rw [hinit, hammingDist_self] at hbound
      omega
    rw [← hcard, ← Finset.card_image_of_injOn hinj]
    refine TauCeti.card_le_maxHammingCodeCard (fun u hu v hv huv ↦ ?_)
      (Fintype.card_fin n) (Fintype.card_fin 2)
    rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨y, hy, rfl⟩
    have hxy : x ≠ y := fun h ↦ huv (congrArg Fin.init h)
    have hdxy : d + 1 ≤ hammingDist x y := hC x hx y hy hxy
    have hbound := le_hammingDist_init_add_one x y
    omega

private def concatWord {m n : ℕ} (x : Fin m → Fin 2) (y : Fin n → Fin 2) :
    Fin (m + n) → Fin 2 :=
  Fin.append x y

private lemma concatWord_injective (m n : ℕ) :
    Function.Injective (fun p : (Fin m → Fin 2) × (Fin n → Fin 2) ↦ concatWord p.1 p.2) := by
  rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
  ext1
  · funext i
    have hi := congrFun h (Fin.castAdd n i)
    simpa [concatWord] using hi
  · funext i
    have hi := congrFun h (Fin.natAdd m i)
    simpa [concatWord] using hi

private lemma hammingDist_concatWord {m n : ℕ} (x₁ x₂ : Fin m → Fin 2) (y₁ y₂ : Fin n → Fin 2) :
    hammingDist (concatWord x₁ y₁) (concatWord x₂ y₂) = hammingDist x₁ x₂ + hammingDist y₁ y₂ := by
  rw [hammingDist, hammingDist, hammingDist, Finset.card_filter, Finset.card_filter,
    Finset.card_filter, Fin.sum_univ_add]
  simp [concatWord]

/-- Multi-block concatenation lower bound: concatenating `k` independent codewords from an
optimal binary `(n, A_2(n, d), d)` code yields $A_2(n, d)^k \le A_2(n k, d)$. -/
theorem pow_maxHammingCodeCard_two_le_mul (n d k : ℕ) :
    TauCeti.maxHammingCodeCard 2 n d ^ k ≤ TauCeti.maxHammingCodeCard 2 (n * k) d := by
  induction k with
  | zero =>
    simpa using Nat.succ_le_of_lt (TauCeti.maxHammingCodeCard_pos (q := 2) (by omega) 0 d)
  | succ k ih =>
    obtain ⟨C₁, hC₁, hcard₁⟩ :=
      TauCeti.exists_hammingCode_card_eq_maxHammingCodeCard 2 (n * k) d
    obtain ⟨C₂, hC₂, hcard₂⟩ := TauCeti.exists_hammingCode_card_eq_maxHammingCodeCard 2 n d
    let P : Finset ((Fin (n * k) → Fin 2) × (Fin n → Fin 2)) := C₁ ×ˢ C₂
    have hPcard : P.card =
        TauCeti.maxHammingCodeCard 2 (n * k) d * TauCeti.maxHammingCodeCard 2 n d := by
      simp [P, Finset.card_product, hcard₁, hcard₂]
    let C : Finset (Fin (n * k + n) → Fin 2) :=
      P.image (fun p ↦ concatWord p.1 p.2)
    have hCcard : C.card = P.card :=
      Finset.card_image_of_injective P (concatWord_injective (n * k) n)
    have hCdist : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → d ≤ hammingDist u v := by
      intro u hu v hv huv
      rcases Finset.mem_image.mp hu with ⟨⟨x₁, y₁⟩, hp₁, rfl⟩
      rcases Finset.mem_image.mp hv with ⟨⟨x₂, y₂⟩, hp₂, rfl⟩
      simp only [P, Finset.mem_product] at hp₁ hp₂
      rw [hammingDist_concatWord]
      by_cases hx : x₁ = x₂
      · subst hx
        have hy : y₁ ≠ y₂ := fun h ↦ huv (by simp [h])
        exact Nat.le_add_left_of_le (hC₂ y₁ hp₁.2 y₂ hp₂.2 hy)
      · exact Nat.le_add_right_of_le (hC₁ x₁ hp₁.1 x₂ hp₂.1 hx)
    have hle : C.card ≤ TauCeti.maxHammingCodeCard 2 (n * (k + 1)) d := by
      have hlen : Fintype.card (Fin (n * k + n)) = n * (k + 1) := by
        simp [Nat.mul_add]
      exact TauCeti.card_le_maxHammingCodeCard hCdist hlen (Fintype.card_fin 2)
    calc TauCeti.maxHammingCodeCard 2 n d ^ (k + 1)
        = TauCeti.maxHammingCodeCard 2 n d ^ k * TauCeti.maxHammingCodeCard 2 n d := by
            rw [pow_succ]
      _ ≤ TauCeti.maxHammingCodeCard 2 (n * k) d * TauCeti.maxHammingCodeCard 2 n d :=
            Nat.mul_le_mul_right _ ih
      _ = C.card := by rw [hCcard, hPcard]
      _ ≤ TauCeti.maxHammingCodeCard 2 (n * (k + 1)) d := hle

end Papers.arxiv_2610_11609

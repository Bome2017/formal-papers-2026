module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Florath, "Formal Foundations and
   Proof-Carrying Certificates for q-ary Covering Codes in Lean 4", arXiv:2606.09600 (v1),
   https://arxiv.org/abs/2606.09600v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_09600.CoveringNumber

/-!
# Ternary Trie Certificates and Packed van Laarhoven Data

Base-`3` word packing, kernel-checked `TernaryTrie` cover certificates (`CoverMove`, `CosetMove`),
and verified data for `K_3(6, 1) ≤ 73`, `K_3(7, 1) ≤ 186`, and `K_3(8, 1) ≤ 486`
(`arXiv:2606.09600v1`, Section 8).

## Main declarations
* `Papers.arxiv_2606_09600.encodeTernary`, `decodeTernary`, `decodeTernary_encodeTernary`,
  `TernaryTrie`, `CoverMove`, `CosetMove`, `addMod3`, `vanLaarhoven6Code`,
  `vanLaarhoven7RepsTrie`, `vanLaarhoven8S`.

## Source correspondence
* `CoveringCodesFormalization-Initial.tex`, Section 8.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2606_09600

universe u

section Base3Packing

/-- Little-endian base-`3` encoding of a ternary word `w : QaryWord 3 n`. -/
def encodeTernary {n : ℕ} (w : QaryWord 3 n) : ℕ := ∑ i : Fin n, (w i).1 * 3 ^ i.1

/-- Definitional expansion of `encodeTernary`. -/
theorem encodeTernary_def {n : ℕ} (w : QaryWord 3 n) :
    encodeTernary w = ∑ i : Fin n, (w i).1 * 3 ^ i.1 := by rfl

/-- Little-endian base-`3` decoding of `m` into `QaryWord 3 n`. -/
def decodeTernary (n m : ℕ) : QaryWord 3 n :=
  fun i ↦ ⟨(m / 3 ^ i.1) % 3, Nat.mod_lt _ (by decide)⟩

/-- Definitional expansion of `decodeTernary`. -/
theorem decodeTernary_def (n m : ℕ) :
    decodeTernary n m = fun i ↦ ⟨(m / 3 ^ i.1) % 3, Nat.mod_lt _ (by decide)⟩ := by rfl

/-- Coordinate evaluation of `decodeTernary`. -/
@[simp, grind =] theorem decodeTernary_apply (n m : ℕ) (i : Fin n) :
    decodeTernary n m i = ⟨(m / 3 ^ i.1) % 3, Nat.mod_lt _ (by decide)⟩ := by rfl

/-- Inductive step for `encodeTernary` peeling coordinate `0`. -/
theorem encodeTernary_succ {n : ℕ} (w : QaryWord 3 (n + 1)) :
    encodeTernary w = (w 0).1 + 3 * encodeTernary (Fin.tail w) := by
  simp only [encodeTernary, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Fin.val_succ,
    pow_succ, Fin.tail, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Every ternary word of length `n` encodes strictly below `3 ^ n`. -/
theorem encodeTernary_lt : ∀ {n : ℕ} (w : QaryWord 3 n), encodeTernary w < 3 ^ n
  | 0, _ => by simp [encodeTernary_def]
  | _ + 1, w => by rw [encodeTernary_succ, pow_succ']; have := (w 0).isLt
                   have := encodeTernary_lt (Fin.tail w); omega

/-- Decoding the base-`3` encoding of `w` recovers `w`. -/
theorem decodeTernary_encodeTernary :
    ∀ {n : ℕ} (w : QaryWord 3 n), decodeTernary n (encodeTernary w) = w
  | 0, _ => Subsingleton.elim _ _
  | _ + 1, w => by
    ext i; refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp [encodeTernary_succ, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (w 0).isLt]
    · simp only [decodeTernary_apply, Fin.val_succ, pow_succ', encodeTernary_succ,
        ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by decide : 0 < 3),
        Nat.div_eq_of_lt (w 0).isLt, zero_add]
      simpa [decodeTernary_apply, Fin.tail] using
        congrArg Fin.val (congrFun (decodeTernary_encodeTernary (Fin.tail w)) j)

/-- Encoding the base-`3` decoding of `m < 3 ^ n` recovers `m`. -/
theorem encodeTernary_decodeTernary :
    ∀ {n m : ℕ}, m < 3 ^ n → encodeTernary (decodeTernary n m) = m
  | 0, m, hm => by rw [pow_zero, Nat.lt_one_iff] at hm; simp [hm, encodeTernary_def]
  | n + 1, m, hm => by
    have htail : Fin.tail (decodeTernary (n + 1) m) = decodeTernary n (m / 3) := by
      ext i; simp [Fin.tail, pow_succ', Nat.div_div_eq_div_mul]
    rw [encodeTernary_succ, htail, encodeTernary_decodeTernary (by rw [pow_succ'] at hm; omega)]
    simp only [decodeTernary_apply, Fin.val_zero, pow_zero, Nat.div_one]; omega

/-- `encodeTernary` is injective on `QaryWord 3 n`. -/
theorem encodeTernary_injective (n : ℕ) : Function.Injective (encodeTernary (n := n)) :=
  fun _ _ h ↦ by simpa [decodeTernary_encodeTernary] using congrArg (decodeTernary n) h

end Base3Packing

section TernaryTries

private lemma fin3_cases (a : Fin 3) : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> simp

/-- Depth-indexed ternary trie storing values of type `α` at depth `0`. -/
inductive TernaryTrie (α : Type u) : ℕ → Type u where
  /-- Empty subtree. -/ | empty {n : ℕ} : TernaryTrie α n
  /-- Leaf at depth `0`. -/ | leaf (a : α) : TernaryTrie α 0
  /-- Branching node on coordinate `0`. -/
  | node {n : ℕ} (c₀ c₁ c₂ : TernaryTrie α n) : TernaryTrie α (n + 1)

private def d {α : Type u} {n : ℕ} (a b c : TernaryTrie α n) : TernaryTrie α (n + 1) :=
  .node a b c
private def p {α : Type u} (x₀ x₁ x₂ y₀ y₁ y₂ z₀ z₁ z₂ : α) : TernaryTrie α 2 :=
  .node (.node (.leaf x₀) (.leaf x₁) (.leaf x₂)) (.node (.leaf y₀) (.leaf y₁) (.leaf y₂))
    (.node (.leaf z₀) (.leaf z₁) (.leaf z₂))

/-- Boolean membership test for `w : QaryWord 3 n` in a `TernaryTrie Bool n`. -/
def TernaryTrie.memBool : {n : ℕ} → TernaryTrie Bool n → QaryWord 3 n → Bool
  | _, .empty, _ => false | 0, .leaf b, _ => b
  | _ + 1, .node c₀ c₁ c₂, w => match (w 0).1 with
      | 0 => c₀.memBool (Fin.tail w) | 1 => c₁.memBool (Fin.tail w) | _ => c₂.memBool (Fin.tail w)

/-- Convert a boolean ternary trie to the `Finset` of words it accepts. -/
def TernaryTrie.toFinset {n : ℕ} (t : TernaryTrie Bool n) : Finset (QaryWord 3 n) :=
  Finset.univ.filter fun w ↦ t.memBool w = true

/-- Definitional expansion of `TernaryTrie.toFinset`. -/
theorem TernaryTrie.toFinset_def {n : ℕ} (t : TernaryTrie Bool n) :
    t.toFinset = Finset.univ.filter fun w ↦ t.memBool w = true := by rfl

/-- Membership characterization for `TernaryTrie.toFinset`. -/
@[simp, grind =] theorem TernaryTrie.mem_toFinset_iff {n : ℕ} (t : TernaryTrie Bool n)
    (w : QaryWord 3 n) : w ∈ t.toFinset ↔ t.memBool w = true := by rw [toFinset_def]; simp

/-- Count the number of `true` leaves in a `TernaryTrie Bool n`. -/
def TernaryTrie.countLeaves : {n : ℕ} → TernaryTrie Bool n → ℕ
  | _, .empty => 0 | 0, .leaf b => if b then 1 else 0
  | _ + 1, .node c₀ c₁ c₂ => c₀.countLeaves + c₁.countLeaves + c₂.countLeaves

/-- The cardinality of `t.toFinset` is bounded above by `t.countLeaves`. -/
theorem TernaryTrie.card_toFinset_le :
    ∀ {n : ℕ} (t : TernaryTrie Bool n), t.toFinset.card ≤ t.countLeaves
  | _, .empty => by simp [toFinset, memBool, countLeaves]
  | 0, .leaf b => by cases b <;> simp [toFinset, memBool, countLeaves]
  | _ + 1, .node c₀ c₁ c₂ => by
    have hsub : (TernaryTrie.node c₀ c₁ c₂).toFinset ⊆ c₀.toFinset.image (Fin.cons 0) ∪
        (c₁.toFinset.image (Fin.cons 1) ∪ c₂.toFinset.image (Fin.cons 2)) := by
      intro w hw; rw [mem_toFinset_iff] at hw
      rcases fin3_cases (w 0) with h | h | h <;> simp only [memBool, h] at hw <;>
        simp only [Finset.mem_union, Finset.mem_image, mem_toFinset_iff]
      · exact Or.inl ⟨Fin.tail w, hw, by rw [← h, Fin.cons_self_tail]⟩
      · exact Or.inr (Or.inl ⟨Fin.tail w, hw, by rw [← h, Fin.cons_self_tail]⟩)
      · exact Or.inr (Or.inr ⟨Fin.tail w, hw, by rw [← h, Fin.cons_self_tail]⟩)
    have := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add
      Finset.card_image_le ((Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le
        Finset.card_image_le))))
    have := card_toFinset_le c₀; have := card_toFinset_le c₁; have := card_toFinset_le c₂
    change _ ≤ c₀.countLeaves + c₁.countLeaves + c₂.countLeaves; omega

/-- Look up the value stored in a trie for a word `w : QaryWord 3 n`. -/
def TernaryTrie.lookup {α : Type u} [Inhabited α] : {n : ℕ} → TernaryTrie α n → QaryWord 3 n → α
  | _, .empty, _ => default | 0, .leaf a, _ => a
  | _ + 1, .node c₀ c₁ c₂, w => match (w 0).1 with
      | 0 => c₀.lookup (Fin.tail w) | 1 => c₁.lookup (Fin.tail w) | _ => c₂.lookup (Fin.tail w)

/-- Build a pruned `TernaryTrie Bool n` from a list of little-endian packed naturals. -/
def TernaryTrie.ofPacked : (n : ℕ) → List ℕ → TernaryTrie Bool n
  | 0, xs => if xs.isEmpty then .empty else .leaf true
  | n + 1, xs => if xs.isEmpty then .empty else .node
      (ofPacked n ((xs.filter (· % 3 == 0)).map (· / 3)))
      (ofPacked n ((xs.filter (· % 3 == 1)).map (· / 3)))
      (ofPacked n ((xs.filter (· % 3 == 2)).map (· / 3)))

/-- Every member of `xs` decodes to a word accepted by `TernaryTrie.ofPacked n xs`. -/
theorem TernaryTrie.memBool_ofPacked_decode : ∀ {n : ℕ} {xs : List ℕ} {m : ℕ},
    m ∈ xs → (ofPacked n xs).memBool (decodeTernary n m) = true
  | 0, _, _, hm => by
    simp [ofPacked, List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem hm), memBool]
  | n + 1, xs, m, hm => by
    have htail : Fin.tail (decodeTernary (n + 1) m) = decodeTernary n (m / 3) := by
      ext i; simp [Fin.tail, pow_succ', Nat.div_div_eq_div_mul]
    simp only [ofPacked, List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem hm),
      Bool.false_eq_true, ↓reduceIte, memBool, decodeTernary_apply, Fin.val_zero,
      pow_zero, Nat.div_one, htail]
    rcases (by omega : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2) with h | h | h <;> rw [h] <;>
      exact memBool_ofPacked_decode
        (List.mem_map.mpr ⟨m, List.mem_filter.mpr ⟨hm, by simp [h]⟩, rfl⟩)

/-- Any word accepted by `TernaryTrie.ofPacked n xs` encodes into `xs` when `xs` is `< 3 ^ n`. -/
theorem TernaryTrie.encode_mem_of_memBool_ofPacked :
    ∀ {n : ℕ} {xs : List ℕ}, (∀ m ∈ xs, m < 3 ^ n) →
      ∀ {w : QaryWord 3 n}, (ofPacked n xs).memBool w = true → encodeTernary w ∈ xs
  | n, [], _, _, hw => by cases n <;> simp [ofPacked, memBool] at hw
  | 0, m :: _, hxs, _, _ => by
    have : m = 0 := by have := hxs m (by simp); omega
    simp [this, encodeTernary_def]
  | n + 1, a :: as, hxs, w, hw => by
    have hb (d : ℕ) (hd : (w 0).1 = d)
        (hs : (ofPacked n (((a :: as).filter (· % 3 == d)).map (· / 3))).memBool
          (Fin.tail w) = true) : encodeTernary w ∈ a :: as := by
      obtain ⟨m, hm, heq⟩ := List.mem_map.mp (encode_mem_of_memBool_ofPacked (fun k hk ↦ by
        obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hk
        have := hxs m (List.mem_filter.mp hm).1; rw [pow_succ'] at this; omega) hs)
      obtain ⟨hmxs, hmod⟩ := List.mem_filter.mp hm
      have : m = encodeTernary w := by
        rw [encodeTernary_succ, hd, ← heq]; simp only [beq_iff_eq] at hmod; omega
      exact this ▸ hmxs
    simp only [ofPacked, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, memBool] at hw
    rcases fin3_cases (w 0) with h | h | h <;>
      exact hb _ (congrArg Fin.val h) (by simpa [congrArg Fin.val h] using hw)

/-- Equality between `(TernaryTrie.ofPacked n xs).toFinset` and the decoded list finset. -/
theorem TernaryTrie.toFinset_ofPacked_eq {n : ℕ} {xs : List ℕ}
    (hxs : xs.all (· < 3 ^ n) = true) :
    (TernaryTrie.ofPacked n xs).toFinset = (xs.map (decodeTernary n)).toFinset := by
  ext w; rw [mem_toFinset_iff, List.mem_toFinset, List.mem_map]
  exact ⟨fun hw ↦ ⟨encodeTernary w, encode_mem_of_memBool_ofPacked
    (fun m hm ↦ by simpa using List.all_eq_true.mp hxs m hm) hw, decodeTernary_encodeTernary w⟩,
    fun ⟨_, hm, h⟩ ↦ h ▸ memBool_ofPacked_decode hm⟩

private def memList : {n : ℕ} → TernaryTrie Bool n → List (Fin 3) → Bool
  | _, .empty, _ => false | 0, .leaf b, _ => b
  | _ + 1, .node c₀ c₁ c₂, x :: xs =>
      match x.1 with | 0 => memList c₀ xs | 1 => memList c₁ xs | _ => memList c₂ xs
  | _ + 1, .node _ _ _, [] => false
private theorem memList_ofFn :
    ∀ {n : ℕ} (t : TernaryTrie Bool n) (w : QaryWord 3 n), memList t (List.ofFn w) = t.memBool w
  | _, .empty, _ => rfl | 0, .leaf _, _ => rfl
  | _ + 1, .node c₀ c₁ c₂, w => by
    rw [List.ofFn_succ]; simp only [memList, TernaryTrie.memBool]
    rcases fin3_cases (w 0) with h | h | h <;>
      simp [h, memList_ofFn, show (fun i ↦ w i.succ) = Fin.tail w from rfl]
private def checkTrieMovesAux {M : Type u} {N : ℕ} (f : M → List (Fin 3) → List (Fin 3))
    (c : TernaryTrie Bool N) : {n : ℕ} → TernaryTrie M n → List (Fin 3) → Bool
  | _, .empty, _ => false | 0, .leaf m, rev => memList c (f m rev.reverse)
  | _ + 1, .node t₀ t₁ t₂, rev => checkTrieMovesAux f c t₀ (0 :: rev) &&
      checkTrieMovesAux f c t₁ (1 :: rev) && checkTrieMovesAux f c t₂ (2 :: rev)
private theorem checkTrieMovesAux_spec {M : Type u} [Inhabited M] {N : ℕ}
    (f : M → List (Fin 3) → List (Fin 3)) (g : M → QaryWord 3 N → QaryWord 3 N)
    (hf : ∀ m (w : QaryWord 3 N), f m (List.ofFn w) = List.ofFn (g m w))
    (c : TernaryTrie Bool N) : ∀ {n : ℕ} (t : TernaryTrie M n) (rev : List (Fin 3))
    (w : QaryWord 3 N) (suff : QaryWord 3 n), List.ofFn w = rev.reverse ++ List.ofFn suff →
    checkTrieMovesAux f c t rev = true → c.memBool (g (t.lookup suff) w) = true
  | _, .empty, _, _, _, _, h => by simp [checkTrieMovesAux] at h
  | 0, .leaf m, _, w, _, hl, h => by
    simp only [List.ofFn_zero, List.append_nil] at hl
    simp only [checkTrieMovesAux, ← hl, hf m w, memList_ofFn] at h
    simpa [TernaryTrie.lookup] using h
  | _ + 1, .node t₀ t₁ t₂, rev, w, suff, hl, h => by
    simp only [checkTrieMovesAux, Bool.and_eq_true] at h
    rcases h with ⟨⟨h₀, h₁⟩, h₂⟩; rw [List.ofFn_succ] at hl
    have hs (d : Fin 3) (hd : suff 0 = d) :
        List.ofFn w = (d :: rev).reverse ++ List.ofFn (Fin.tail suff) := by
      rw [List.reverse_cons, List.append_assoc, List.singleton_append, ← hd]; exact hl
    rcases fin3_cases (suff 0) with hd | hd | hd
    · simpa [TernaryTrie.lookup, hd] using checkTrieMovesAux_spec f g hf c t₀ _ _ _ (hs 0 hd) h₀
    · simpa [TernaryTrie.lookup, hd] using checkTrieMovesAux_spec f g hf c t₁ _ _ _ (hs 1 hd) h₁
    · simpa [TernaryTrie.lookup, hd] using checkTrieMovesAux_spec f g hf c t₂ _ _ _ (hs 2 hd) h₂

end TernaryTries

section MoveCertificates

/-- Hamming distance between two words that agree off a single coordinate `idx` is at most `1`. -/
theorem dist_le_one_of_eq_ne {q m : ℕ} {x w : QaryWord q m} (idx : Fin m)
    (h : ∀ i, i ≠ idx → x i = w i) : dist x w ≤ 1 := by
  rw [dist_eq_card_filter]
  refine (Finset.card_le_card (t := {idx}) fun i hi ↦ ?_).trans (by simp)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hi ⊢
  by_contra hne; exact hi (h i hne)

/-- Addition modulo `3` on `Fin 3`. -/
def addMod3 (a b : Fin 3) : Fin 3 := a + b

/-- Definitional expansion of `addMod3`. -/
theorem addMod3_def (a b : Fin 3) : addMod3 a b = a + b := by rfl

/-- Simplification of `addMod3` to `Fin 3` addition. -/
@[simp, grind =] theorem addMod3_eq (a b : Fin 3) : addMod3 a b = a + b := by rfl

/-- Single-step radius-`1` covering move on a ternary word of length `n`. -/
inductive CoverMove (n : ℕ) : Type where
  /-- Keep the word unchanged. -/ | stay : CoverMove n
  /-- Set coordinate `j` to `v`. -/ | setCoord (j : Fin n) (v : Fin 3) : CoverMove n
  deriving DecidableEq

/-- Default `Inhabited` instance for `CoverMove n`. -/
instance instInhabitedCoverMove (n : ℕ) : Inhabited (CoverMove n) := ⟨.stay⟩

/-- Apply a `CoverMove n` to a ternary word `w : QaryWord 3 n`. -/
def applyMove {n : ℕ} : CoverMove n → QaryWord 3 n → QaryWord 3 n
  | .stay, w => w | .setCoord j v, w => Function.update w j v

/-- Definitional expansion of `applyMove`. -/
theorem applyMove_def {n : ℕ} (m : CoverMove n) (w : QaryWord 3 n) : applyMove m w =
    match m with | .stay => w | .setCoord j v => Function.update w j v := by cases m <;> rfl

/-- Applying any `CoverMove n` moves a word by Hamming distance at most `1`. -/
theorem dist_applyMove_le {n : ℕ} (m : CoverMove n) (w : QaryWord 3 n) :
    dist w (applyMove m w) ≤ 1 := by
  cases m with
  | stay => simp [applyMove]
  | setCoord j v => exact dist_le_one_of_eq_ne j fun i h ↦ by simp [applyMove, h]

private theorem list_set_ofFn {n : ℕ} (w : QaryWord 3 n) (j : Fin n) (v : Fin 3) :
    (List.ofFn w).set j.1 v = List.ofFn (Function.update w j v) := by
  refine List.ext_getElem (by simp) fun i _ hi₂ ↦ ?_
  simp only [List.getElem_set, List.getElem_ofFn, Function.update_apply]
  split_ifs <;> simp_all [Fin.ext_iff]
private def applyMoveList {n : ℕ} : CoverMove n → List (Fin 3) → List (Fin 3)
  | .stay, xs => xs | .setCoord j v, xs => xs.set j.1 v
private theorem applyMoveList_ofFn {n : ℕ} (m : CoverMove n) (w : QaryWord 3 n) :
    applyMoveList m (List.ofFn w) = List.ofFn (applyMove m w) := by
  cases m with | stay => rfl | setCoord j v => exact list_set_ofFn w j v

/-- Structurally check every word against a `TernaryTrie (CoverMove n) n` certificate. -/
def TernaryTrie.checkAll {n : ℕ} (t : TernaryTrie (CoverMove n) n)
    (code : TernaryTrie Bool n) : Bool := checkTrieMovesAux applyMoveList code t []

/-- Soundness of `TernaryTrie.checkAll`: every word's move lands inside `code`. -/
theorem TernaryTrie.memBool_applyMove_of_checkAll {n : ℕ} {t : TernaryTrie (CoverMove n) n}
    {code : TernaryTrie Bool n} (h : t.checkAll code = true) (w : QaryWord 3 n) :
    code.memBool (applyMove (t.lookup w) w) = true :=
  checkTrieMovesAux_spec applyMoveList applyMove applyMoveList_ofFn code t [] w w rfl h

/-- A passing `TernaryTrie.checkAll` certificate proves `CoversFinset code.toFinset 1`. -/
theorem TernaryTrie.coversFinset_of_checkAll {n : ℕ} {t : TernaryTrie (CoverMove n) n}
    {code : TernaryTrie Bool n} (h : t.checkAll code = true) : CoversFinset code.toFinset 1 :=
  (coversFinset_def _ _).mpr fun w ↦ ⟨applyMove (t.lookup w) w,
    (mem_toFinset_iff code _).mpr (memBool_applyMove_of_checkAll h w), dist_applyMove_le _ w⟩

/-- Move certificate for `1`-coset covering over `QaryWord 3 n`. -/
inductive CosetMove (n : ℕ) : Type where
  /-- Keep word unchanged. -/ | stay : CosetMove n
  /-- Change coordinate `j` to `v`. -/ | setCoord (j : Fin n) (v : Fin 3) : CosetMove n
  /-- Shift all coordinates by `+1` mod `3`. -/ | coset1 : CosetMove n
  /-- Shift all coordinates by `+2` mod `3`. -/ | coset2 : CosetMove n
  deriving DecidableEq

/-- Default `Inhabited` instance for `CosetMove n`. -/
instance instInhabitedCosetMove (n : ℕ) : Inhabited (CosetMove n) := ⟨.stay⟩

private def applyCosetMove {n : ℕ} : CosetMove n → QaryWord 3 n → QaryWord 3 n
  | .stay, w => w | .setCoord j v, w => Function.update w j v
  | .coset1, w => fun i ↦ w i + 1 | .coset2, w => fun i ↦ w i + 2
private def applyCosetMoveList {n : ℕ} : CosetMove n → List (Fin 3) → List (Fin 3)
  | .stay, xs => xs | .setCoord j v, xs => xs.set j.1 v
  | .coset1, xs => xs.map (· + 1) | .coset2, xs => xs.map (· + 2)
private theorem applyCosetMoveList_ofFn {n : ℕ} (m : CosetMove n) (w : QaryWord 3 n) :
    applyCosetMoveList m (List.ofFn w) = List.ofFn (applyCosetMove m w) := by
  cases m with
  | stay => rfl | setCoord j v => exact list_set_ofFn w j v
  | coset1 | coset2 => simp [applyCosetMoveList, applyCosetMove, List.map_ofFn, Function.comp_def]

/-- Structurally verify a `CosetMove` trie against a coset-representative trie `R`. -/
def TernaryTrie.checkCosetAll {n : ℕ} (t : TernaryTrie (CosetMove n) n)
    (R : TernaryTrie Bool n) : Bool := checkTrieMovesAux applyCosetMoveList R t []

/-- Derive the coset-covering hypothesis from `checkCosetAll`. -/
theorem TernaryTrie.coset_hypothesis_of_checkCosetAll {n : ℕ}
    {t : TernaryTrie (CosetMove n) n} {R : TernaryTrie Bool n}
    (h : t.checkCosetAll R = true) (y : QaryWord 3 n) :
    (∃ r ∈ R.toFinset, dist y r ≤ 1) ∨
      (∃ r ∈ R.toFinset, (∀ i, y i = addMod3 (r i) 1) ∨ (∀ i, y i = addMod3 (r i) 2)) := by
  have hm := (mem_toFinset_iff R _).mpr (checkTrieMovesAux_spec applyCosetMoveList applyCosetMove
    applyCosetMoveList_ofFn R t [] y y rfl h)
  cases h' : t.lookup y <;> simp only [h', applyCosetMove] at hm
  · exact Or.inl ⟨y, hm, by simp⟩
  · exact Or.inl ⟨_, hm, by simpa [applyMove] using dist_applyMove_le (.setCoord _ _) y⟩
  · exact Or.inr ⟨_, hm, Or.inr fun i ↦ by simp [add_assoc, show (1 + 2 : Fin 3) = 0 from rfl]⟩
  · exact Or.inr ⟨_, hm, Or.inl fun i ↦ by simp [add_assoc, show (2 + 1 : Fin 3) = 0 from rfl]⟩

end MoveCertificates

section ExplicitData

/-- Packed base-`3` representation of the 73-word code for `K_3(6, 1) ≤ 73`. -/
def vanLaarhoven6Packed : List ℕ := [0, 16, 17, 23, 31, 45, 68, 80, 95, 107, 114, 118, 135, 137,
  152, 157, 165, 181, 191, 204, 210, 212, 223, 225, 244, 245, 266, 281, 295, 300, 303, 312, 318,
  333, 339, 342, 345, 356, 376, 379, 395, 413, 418, 432, 445, 457, 472, 479, 498, 509, 510, 521,
  525, 541, 550, 559, 568, 571, 574, 606, 614, 633, 638, 644, 645, 659, 672, 675, 691, 692, 697,
  707, 726]

/-- Pruned ternary trie for the 73-word code for `K_3(6, 1) ≤ 73`. -/
def vanLaarhoven6Trie : TernaryTrie Bool 6 := TernaryTrie.ofPacked 6 vanLaarhoven6Packed

/-- Explicit 73-word ternary covering code for `K_3(6, 1) ≤ 73`. -/
def vanLaarhoven6Code : Finset (QaryWord 3 6) := vanLaarhoven6Trie.toFinset

/-- Definitional expansion of `vanLaarhoven6Code`. -/
theorem vanLaarhoven6Code_def : vanLaarhoven6Code = vanLaarhoven6Trie.toFinset := by rfl

/-- `vanLaarhoven6Code` coincides with decoding `vanLaarhoven6Packed`. -/
theorem vanLaarhoven6Code_eq_packed :
    vanLaarhoven6Code = (vanLaarhoven6Packed.map (decodeTernary 6)).toFinset :=
  TernaryTrie.toFinset_ofPacked_eq (by decide)

private def vanLaarhoven6Moves : TernaryTrie (CoverMove 6) 6 :=
  let s : CoverMove 6 := .stay; let m := CoverMove.setCoord (n := 6)
  let a := m 0 0; let b := m 0 1; let c := m 0 2; let e := m 1 0; let f := m 1 1; let g := m 1 2
  let h := m 2 0; let i := m 2 1; let j := m 2 2; let k := m 3 0; let l := m 3 1; let n := m 3 2
  let o := m 4 0; let q := m 4 1; let r := m 4 2; let w := m 5 0; let x := m 5 1; let y := m 5 2
  let k0 := d (d (p s b w n i b f l l) (p j r r g r r c s s) (p k f b s b w i l l))
    (d (p h q f x s x n q c) (p j c f b k f g h h) (p r g b h k f s w w))
    (d (p h q g x s x b q g) (p s w w o k c f h h) (p l f b h k g i c g))
  let k1 := d (d (p e n i r j b s w w) (p b n i g c i j e e) (p x s x e o i k o c))
    (d (p y y s c e l h b o) (p y y s y y s g b o) (p c g k y y s e b q))
    (d (p c c c x s x h q g) (p e n i r k i s w b) (p x s x b k c l o g))
  let k2 := d (d (p e n j l i b f c j) (p q n c s w w i e e) (p x s x e o j b o j))
    (d (p b n f x s x l q j) (p r n f h k f s w b) (p x s x c c c e o j))
    (d (p y y s c e n y y s) (p e b k h b n f b k) (p c f k y y s y y s))
  let k3 := d (d (p a s n y n s j o q) (p f k n i n k c a a) (p y k s a s k g q o))
    (d (p g h n l a h j f c) (p q c n s w w q f g) (p y y s l h o a f o))
    (d (p r h n r a h s w w) (p a g n i g c k g f) (p y y s f h o k c o))
  let k4 := d (d (p l e q y y s a i q) (p s w w o c k o i j) (p l a e j e k g i c))
    (d (p g r a c r h x s x) (p h r a e r a x s g) (p c r e j r a x s x))
    (d (p c c c n a h e i l) (p h g r n g r a g s) (p q a e s w c q i l))
  let k5 := d (d (p i e q y y s n c q) (p f j c a j k n j i) (p r a e r e k s w w))
    (d (p s w w o a h o f l) (p k j r e j r a f s) (p k a e c c c h f l))
    (d (p i l a c l h e l a) (p x s x x s x x s f) (p c l e f l a h l a))
  let k6 := d (d (p a s x n o b l g i) (p r i g n f j s a a) (p q k b s b w l j f))
    (d (p g h r f a r y y s) (p x s x b o j h o g) (p f l b g g g a j k))
    (d (p f f f g a l b n i) (p a i q y y s f n q) (p g r b h r f x s x))
  let k7 := d (d (p j e j i l b a g n) (p b q g x s x e q n) (p i a r e l j y y s))
    (d (p g j a s w w q b e) (p n e a k h a j b g) (p s w w g g a o b h))
    (d (p s s s g a n l o o) (p k k k r h e s w b) (p g a k b y s l e h))
  let k8 := d (d (p i e l j r b x s x) (p y y s a f o e k i) (p j a l e i i b k f))
    (d (p s w w f a n o h e) (p k e h n n n a y s) (p f a q s s s q q l))
    (d (p f f a s w w q h a) (p n b h k b e f b i) (p s w w i i a o e a))
  d (d k0 k1 k2) (d k3 k4 k5) (d k6 k7 k8)

/-- Cardinality bound for `vanLaarhoven6Code`. -/
theorem vanLaarhoven6Code_card_le : vanLaarhoven6Code.card ≤ 73 :=
  vanLaarhoven6Trie.card_toFinset_le.trans (by decide)

/-- Radius-`1` covering proof for `vanLaarhoven6Code`. -/
theorem vanLaarhoven6Code_covers : CoversFinset vanLaarhoven6Code 1 :=
  TernaryTrie.coversFinset_of_checkAll (t := vanLaarhoven6Moves) (by rfl)

/-- Packed base-`3` list of the 62 coset representatives for `K_3(7, 1) ≤ 186`. -/
def vanLaarhoven7RepsPacked : List ℕ := [1, 20, 32, 39, 42, 66, 79, 89, 90, 103, 127, 130, 137,
  141, 152, 171, 187, 192, 194, 203, 235, 241, 249, 262, 282, 296, 301, 308, 333, 347, 352, 358,
  367, 399, 401, 409, 422, 452, 456, 459, 467, 472, 499, 500, 502, 513, 531, 548, 558, 570, 591,
  601, 605, 616, 631, 644, 650, 669, 685, 701, 706, 717]

/-- Pruned ternary trie of the 62 coset representatives for `K_3(7, 1) ≤ 186`. -/
def vanLaarhoven7RepsTrie : TernaryTrie Bool 6 := TernaryTrie.ofPacked 6 vanLaarhoven7RepsPacked

private def vanLaarhoven7Moves : TernaryTrie (CosetMove 6) 6 :=
  let s : CosetMove 6 := .stay; let u : CosetMove 6 := .coset1
  let v : CosetMove 6 := .coset2; let m := CosetMove.setCoord (n := 6)
  let a := m 0 0; let b := m 0 1; let c := m 0 2; let e := m 1 0; let f := m 1 1; let g := m 1 2
  let h := m 2 0; let i := m 2 1; let j := m 2 2; let k := m 3 0; let l := m 3 1; let n := m 3 2
  let o := m 4 0; let q := m 4 1; let r := m 4 2; let w := m 5 0; let x := m 5 1; let y := m 5 2
  let k0 := d (d (p b g l i i f i n c) (p y y s u b o f n o) (p v r j c r v x s x))
    (d (p q q u s s w s q w) (p f f h k k c k v b) (p f c j k k b k h g))
    (d (p c b l i i g i v f) (p y y s b u o u c o) (p y y s u f o b h o))
  let k1 := d (d (p u g q y y s l b j) (p c i e r v k s w w) (p i b v g j k l e b))
    (d (p l l b e e h e v j) (p s s w o o u c o u) (p s l w o j u o b g))
    (d (p u u r b c g y y s) (p i i e b n b h g k) (p i q e x s c v q k))
  let k2 := d (d (p x s x c o f v o v) (p i k e n b b f j v) (p q k c s w w q c i))
    (d (p l h b e e j e c n) (p s f w o b u o j n) (p f v r c v r y y s))
    (d (p u h q y y s b l f) (p i c e v r k x s c) (p b v e h f k b l i))
  let k3 := d (d (p s j w o l u o f c) (p k q a j s g v q i) (p k f v c l i j a f))
    (d (p h j f a a n a v l) (p u u r j g c y y s) (p u c q y y s j f l))
    (d (p c s x f o u g o u) (p q k a s h f n c i) (p g k a l v i s w w))
  let k4 := d (d (p e n i j r a x s n) (p c n u j e g a k n) (p x s r u o r y i s))
    (d (p y y s j u o u h o) (p a a k j g j c n e) (p a h k v r e x s h))
    (d (p q e i s c l g h a) (p q v q s w s q u q) (p g h u k a c e i h))
  let k5 := d (d (p e a i c l l j f v) (p v q q x s s u q q) (p j f c a l l j c f))
    (d (p y y s u l o j c o) (p a q k x s h v q e) (p j v k c l e j f a))
    (d (p n e i f v a s w w) (p n c u e h f k a c) (p s w w o u v s w w))
  let k6 := d (d (p b v r g v r y y s) (p f v a n b i f j k) (p q i g s w w q a k))
    (d (p j n f a a l a g h) (p u n q y y s f j b) (p x s x g o b v o v))
    (d (p s b w o f u o l h) (p k g a b r i x s g) (p k i a h f f b l v))
  let k7 := d (d (p l v i g j a l b e) (p s w w o u v s w w) (p l b g e j j l g b))
    (d (p y y s u j o l g o) (p a a k r v e s w w) (p a e k g j j l b v))
    (d (p e q i b s n v q a) (p h g u b k b h e g) (p v q q x s s u q q))
  let k8 := d (d (p q a n s w w q i e) (p f j n k b b f n j) (p y r s a r o x s o))
    (d (p v r b h r v x s x) (p a j v n b e f k j) (p q e h s w w q h a))
    (d (p e l v h f a b i l) (p x s r u o r y a s) (p b l h i f f b h l))
  d (d k0 k1 k2) (d k3 k4 k5) (d k6 k7 k8)

/-- Cardinality bound for `vanLaarhoven7RepsTrie.toFinset`. -/
theorem vanLaarhoven7RepsTrie_card_le : vanLaarhoven7RepsTrie.toFinset.card ≤ 62 :=
  vanLaarhoven7RepsTrie.card_toFinset_le.trans (by decide)

/-- Coset-covering verification for `vanLaarhoven7RepsTrie.toFinset`. -/
theorem vanLaarhoven7RepsTrie_coset_covers (y : QaryWord 3 6) :
    (∃ r ∈ vanLaarhoven7RepsTrie.toFinset, dist y r ≤ 1) ∨
      (∃ r ∈ vanLaarhoven7RepsTrie.toFinset,
        (∀ i, y i = addMod3 (r i) 1) ∨ (∀ i, y i = addMod3 (r i) 2)) :=
  TernaryTrie.coset_hypothesis_of_checkCosetAll (t := vanLaarhoven7Moves) (by rfl) y

/-- Packed base-`3` representation of the 6-element syndrome set `S` for `K_3(8, 1) ≤ 486`. -/
def vanLaarhoven8SPacked : List ℕ := [0, 2, 31, 34, 64, 73]

/-- Pruned ternary trie for the 6-element syndrome set `S` of `K_3(8, 1) ≤ 486`. -/
def vanLaarhoven8STrie : TernaryTrie Bool 4 := TernaryTrie.ofPacked 4 vanLaarhoven8SPacked

/-- Syndrome set `S ⊆ (Fin 3)^4` of cardinality `≤ 6` for `K_3(8, 1) ≤ 486`. -/
def vanLaarhoven8S : Finset (Fin 4 → Fin 3) := vanLaarhoven8STrie.toFinset

/-- Definitional expansion of `vanLaarhoven8S`. -/
theorem vanLaarhoven8S_def : vanLaarhoven8S = vanLaarhoven8STrie.toFinset := by rfl

/-- Cardinality bound `vanLaarhoven8S.card ≤ 6`. -/
theorem vanLaarhoven8S_card_le : vanLaarhoven8S.card ≤ 6 :=
  vanLaarhoven8STrie.card_toFinset_le.trans (by decide)

private def bColList : Fin 4 → List (Fin 3)
  | 0 => [1, 1, 1, 0] | 1 => [1, 2, 1, 0] | 2 => [1, 1, 2, 0] | 3 => [1, 2, 2, 0]
private lemma zipWith_ofFn {α β γ : Type*} (f : α → β → γ) {n : ℕ} (u : Fin n → α)
    (v : Fin n → β) :
    List.zipWith f (List.ofFn u) (List.ofFn v) = List.ofFn fun i ↦ f (u i) (v i) :=
  List.ext_getElem (by simp) fun i _ _ ↦ by simp
private def syndromeOK (xs : List (Fin 3)) : Bool :=
  memList vanLaarhoven8STrie xs ||
  (List.finRange 4).any (fun j ↦ (List.finRange 3).any fun a ↦ memList vanLaarhoven8STrie
    (List.zipWith (· + ·) xs (List.ofFn fun i : Fin 4 ↦ if i = j then a else 0))) ||
  (List.finRange 4).any (fun j ↦ (List.finRange 3).any fun a ↦
    memList vanLaarhoven8STrie (List.zipWith (fun x b ↦ x + a * b) xs (bColList j)))
private theorem syndromeOK_all : ∀ a b c d : Fin 3, syndromeOK [a, b, c, d] = true := by decide

/-- Kernel verification that every syndrome `z : Fin 4 → Fin 3` is covered by `vanLaarhoven8S`. -/
theorem vanLaarhoven8S_syndrome_covers_of_cols (col : Fin 4 → Fin 4 → Fin 3)
    (hcol : (List.finRange 4).map (fun j ↦ List.ofFn fun i ↦ col i j) =
      [[1, 1, 1, 0], [1, 2, 1, 0], [1, 1, 2, 0], [1, 2, 2, 0]]) (z : Fin 4 → Fin 3) :
    z ∈ vanLaarhoven8S ∨
      (∃ j : Fin 4, ∃ a : Fin 3,
        (fun i ↦ addMod3 (z i) (if i = j then a else 0)) ∈ vanLaarhoven8S) ∨
      (∃ j : Fin 4, ∃ a : Fin 3, (fun i ↦ addMod3 (z i) (a * col i j)) ∈ vanLaarhoven8S) := by
  have hxs : List.ofFn z = [z 0, z 1, z 2, z 3] := rfl
  have hok := syndromeOK_all (z 0) (z 1) (z 2) (z 3)
  simp only [syndromeOK, Bool.or_eq_true, List.any_eq_true, List.mem_finRange, true_and] at hok
  rcases hok with (h0 | ⟨j, a, h1⟩) | ⟨j, a, h2⟩
  · exact Or.inl ((TernaryTrie.mem_toFinset_iff _ _).mpr (by rwa [← memList_ofFn, hxs]))
  · exact Or.inr (Or.inl ⟨j, a, (TernaryTrie.mem_toFinset_iff _ _).mpr
      (by rw [← memList_ofFn]; rwa [← hxs, zipWith_ofFn] at h1)⟩)
  · have hcj : bColList j = List.ofFn fun i ↦ col i j := by
      simp only [List.finRange, Fin.isValue] at hcol; fin_cases j <;> simp_all [bColList]
    exact Or.inr (Or.inr ⟨j, a, (TernaryTrie.mem_toFinset_iff _ _).mpr
      (by rw [← memList_ofFn]; rwa [← hxs, hcj, zipWith_ofFn] at h2)⟩)

end ExplicitData

end Papers.arxiv_2606_09600

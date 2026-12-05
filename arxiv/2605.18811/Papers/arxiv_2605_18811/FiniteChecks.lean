module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal Ochem, "Half-flips are 5-avoidable",
   arXiv:2605.18811, https://arxiv.org/abs/2605.18811. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_18811.Defs

/-!
# Finite Synchronization, Base-Case Avoidance, and Prefix/Suffix Tables (`arXiv:2605.18811`)

Finite combinatorial tables for Sections 2 and 3 of Pascal Ochem, *Half-flips are 5-avoidable*
(`arXiv:2605.18811`, `main.tex`):

- **Section 2 (`main.tex:82–86, 103–105, 122–124`)**: `cWord_sync_ochemBlock`,
  `unique_mod95_of_len44_ochemWord`, `unique_mod95_of_cWord_infix`, `ochemBlock_injective`,
  `ochemBlock_ofFn_injective`, `ochemBlock_prefix68_eq_iff`, `ochemBlock_suffix20_eq_iff`,
  `not_hasHalfFlipOfPeriod_ochemWord_le_43`, and `not_hasHalfFlipOfPeriod_ochemWord_95`.
- **Section 3 (`main.tex:160–178`)**: `ochemFactors5`, `mem_ochemFactors5_of_factor`,
  `f3Block_sync_two_zero`, `two_zero_infix_of_len8_f3Word`, `unique_mod7_of_len8_f3Word`,
  `unique_mod7_of_len9_f2Word` (repairing the length-`6` note in `main.tex:165–166`),
  `f3Block_injective`, `f3Block_prefix4_injective`, `f3Block_suffix4_eq_iff`,
  `f2Block_injective`, `f2Block_prefix4_injective`, `f2Block_suffix4_injective`,
  `not_hasHalfFlipOfPeriod_f3Word_two_to_13`, and `not_hasHalfFlipOfPeriod_f2Word_four_to_13`.
-/

public section

namespace Papers.arxiv_2605_18811

open TauCeti

/-! ### Base-8 Word Packing and Hashed Binary Trie Infrastructure -/

private def packOct : List ℕ → ℕ
  | [] => 0
  | d :: ds => d + 8 * packOct ds

private lemma packOct_append (xs ys : List ℕ) :
    packOct (xs ++ ys) = packOct xs + 8 ^ xs.length * packOct ys := by
  induction xs with
  | nil => simp [packOct]
  | cons d ds ih =>
    simp only [List.cons_append, packOct, ih, List.length_cons, Nat.pow_succ']
    rw [Nat.left_distrib, ← Nat.mul_assoc, ← Nat.add_assoc]

private lemma packOct_injective {xs ys : List ℕ} (hlen : xs.length = ys.length)
    (hx : ∀ x ∈ xs, x < 8) (hy : ∀ y ∈ ys, y < 8) (heq : packOct xs = packOct ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.mem_cons, forall_eq_or_imp] at hx hy
      simp only [packOct] at heq
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      rw [show x = y by omega, ih hlen hx.2 hy.2 (by omega)]

private lemma packOct_drop (xs : List ℕ) (i : ℕ) (hx : ∀ x ∈ xs, x < 8) :
    packOct xs / 8 ^ i = packOct (xs.drop i) := by
  induction i generalizing xs with
  | zero => simp
  | succ i ih =>
    cases xs with
    | nil => simp [packOct]
    | cons d ds =>
      simp only [List.mem_cons, forall_eq_or_imp] at hx
      simp only [packOct, List.drop_succ_cons, Nat.pow_succ', ← Nat.div_div_eq_div_mul]
      rw [show (d + 8 * packOct ds) / 8 = packOct ds by omega, ih ds hx.2]

private lemma packOct_take (xs : List ℕ) (L : ℕ) (hx : ∀ x ∈ xs, x < 8) :
    packOct xs % 8 ^ L = packOct (xs.take L) := by
  induction L generalizing xs with
  | zero => simp [packOct, Nat.mod_one]
  | succ L ih =>
    cases xs with
    | nil => simp [packOct]
    | cons d ds =>
      simp only [List.mem_cons, forall_eq_or_imp] at hx
      simp only [packOct, List.take_succ_cons, Nat.pow_succ', ← ih ds hx.2]
      let M := 8 ^ L
      have hr : packOct ds % M < M := Nat.mod_lt _ (Nat.pow_pos (by omega))
      have hdm := Nat.div_add_mod (packOct ds) M
      have hassoc : (8 * M) * (packOct ds / M) = 8 * (M * (packOct ds / M)) :=
        Nat.mul_assoc 8 M _
      have hdecomp : d + 8 * packOct ds =
          (d + 8 * (packOct ds % M)) + (8 * M) * (packOct ds / M) := by omega
      rw [hdecomp, Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt (by omega)

private def packFin {b : ℕ} (w : List (Fin b)) : ℕ := packOct (w.map Fin.val)
private lemma map_val_lt_eight {b : ℕ} (hb : b ≤ 8) (w : List (Fin b)) :
    ∀ x ∈ w.map Fin.val, x < 8 := by
  intro x hx; rcases List.mem_map.mp hx with ⟨a, _, rfl⟩; exact lt_of_lt_of_le a.isLt hb

private lemma packFin_injective {b : ℕ} (hb : b ≤ 8) {u v : List (Fin b)}
    (hlen : u.length = v.length) (heq : packFin u = packFin v) : u = v :=
  List.map_injective_iff.mpr Fin.val_injective
    (packOct_injective (by simp [hlen]) (map_val_lt_eight hb u) (map_val_lt_eight hb v) heq)

private lemma packFin_eq_iff {b : ℕ} (hb : b ≤ 8) {u v : List (Fin b)}
    (hlen : u.length = v.length) : u = v ↔ packFin u = packFin v :=
  ⟨congrArg packFin, packFin_injective hb hlen⟩

private lemma packFin_drop_take {b : ℕ} (hb : b ≤ 8) (w : List (Fin b)) (i L : ℕ) :
    (packFin w / 8 ^ i) % 8 ^ L = packFin ((w.drop i).take L) := by
  have hd := packOct_drop (w.map Fin.val) i (map_val_lt_eight hb w)
  rw [← List.map_drop] at hd
  rw [packFin, hd, packOct_take _ L (map_val_lt_eight hb (w.drop i)), ← List.map_take]; rfl

private def swapOct (p uv : ℕ) : ℕ := uv / 8 ^ p + 8 ^ p * (uv % 8 ^ p)
private lemma swapOct_packFin {b : ℕ} (hb : b ≤ 8) {p : ℕ} {u v : List (Fin b)}
    (hu : u.length = p) (hv : v.length = p) :
    swapOct p (packFin (u ++ v)) = packFin (v ++ u) := by
  have hdrop : packFin (u ++ v) / 8 ^ p = packFin v := by
    have h := packOct_drop ((u ++ v).map Fin.val) p (map_val_lt_eight hb (u ++ v))
    rwa [← List.map_drop, List.drop_left' hu] at h
  have htake : packFin (u ++ v) % 8 ^ p = packFin u := by
    have h := packOct_take ((u ++ v).map Fin.val) p (map_val_lt_eight hb (u ++ v))
    rwa [← List.map_take, List.take_left' hu] at h
  rw [swapOct, hdrop, htake]
  simp only [packFin, List.map_append, packOct_append, List.length_map, hv]

private inductive NTrie (α : Type) where
  | empty | leaf (xs : List α) | node (l r : NTrie α)

private def trieIns {α : Type} (a : α) : ℕ → ℕ → NTrie α → NTrie α
  | 0, _, .leaf xs => .leaf (a :: xs)
  | 0, _, _ => .leaf [a]
  | d + 1, h, .node l r =>
    if h % 2 = 0 then .node (trieIns a d (h / 2) l) r else .node l (trieIns a d (h / 2) r)
  | d + 1, h, _ =>
    if h % 2 = 0 then .node (trieIns a d (h / 2) .empty) .empty
    else .node .empty (trieIns a d (h / 2) .empty)

private def trieGet {α : Type} : ℕ → ℕ → NTrie α → List α
  | 0, _, .leaf xs => xs
  | d + 1, h, .node l r => if h % 2 = 0 then trieGet d (h / 2) l else trieGet d (h / 2) r
  | _, _, _ => []

private lemma mem_trieGet_ins_self {α : Type} (a : α) (d h : ℕ) (t : NTrie α) :
    a ∈ trieGet d h (trieIns a d h t) := by
  induction d generalizing h t with
  | zero => cases t <;> simp [trieIns, trieGet]
  | succ d ih => cases t <;> · simp only [trieIns]; split_ifs with hp <;> simp [trieGet, hp, ih]

private lemma mem_trieGet_ins_of_mem {α : Type} {x a : α} {d hx ha : ℕ} {t : NTrie α}
    (hm : x ∈ trieGet d hx t) : x ∈ trieGet d hx (trieIns a d ha t) := by
  induction d generalizing hx ha t with
  | zero =>
    cases t with
    | empty | node _ _ => cases hm
    | leaf xs => exact List.mem_cons_of_mem a hm
  | succ d ih =>
    cases t with
    | empty | leaf _ => cases hm
    | node l r =>
      simp only [trieIns, trieGet] at hm ⊢
      by_cases hp : ha % 2 = 0 <;> by_cases hq : hx % 2 = 0 <;>
        simp only [hp, hq, ↓reduceIte, trieGet] at hm ⊢ <;> first | exact ih hm | exact hm

private def trieOfList {α : Type} (key : α → ℕ) : List α → NTrie α
  | [] => .empty
  | a :: as => trieIns a 9 (key a % 509) (trieOfList key as)

private lemma mem_trieOfList {α : Type} (key : α → ℕ) {a : α} {as : List α} (ha : a ∈ as) :
    a ∈ trieGet 9 (key a % 509) (trieOfList key as) := by
  induction as with
  | nil => cases ha
  | cons b bs ih =>
    rcases List.mem_cons.mp ha with rfl | hm
    · exact mem_trieGet_ins_self a 9 (key a % 509) _
    · exact mem_trieGet_ins_of_mem (ih hm)

private def nsetMem (x : ℕ) (t : NTrie ℕ) : Bool := (trieGet 9 (x % 509) t).any (Nat.beq x)
private lemma nsetMem_trieOfList {x : ℕ} {xs : List ℕ} (hx : x ∈ xs) :
    nsetMem x (trieOfList id xs) = true := by
  simp only [nsetMem, List.any_eq_true, Nat.beq_eq]; exact ⟨x, mem_trieOfList id hx, rfl⟩

private def pairsConsistent (ps : List (ℕ × ℕ)) : Bool :=
  let t := trieOfList Prod.fst ps
  ps.all fun p ↦ (trieGet 9 (p.1 % 509) t).all fun q ↦
    if Nat.beq q.1 p.1 then Nat.beq q.2 p.2 else true

private lemma eq_of_pairsConsistent {ps : List (ℕ × ℕ)} (hc : pairsConsistent ps = true)
    {x r₁ r₂ : ℕ} (h1 : (x, r₁) ∈ ps) (h2 : (x, r₂) ∈ ps) : r₁ = r₂ := by
  have hb := List.all_eq_true.mp (List.all_eq_true.mp hc (x, r₁) h1) (x, r₂)
    (mem_trieOfList Prod.fst h2)
  simp only [Nat.beq_refl, ↓reduceIte, Nat.beq_eq] at hb; exact hb.symm

/-! ### Uniform Block Expansion, Synchronization, and Half-Flip Exclusion Engines -/

private def expandBlocks {α β : Type*} (blk : α → List β) : List α → List β
  | [] => []
  | a :: as => blk a ++ expandBlocks blk as

private lemma expandUniform_eq_expandBlocks {q : ℕ} {α β : Type*}
    (f : α → Fin q → β) (blk : α → List β) (hblk : ∀ a, List.ofFn (f a) = blk a)
    (u : List α) : List.expandUniform f u = expandBlocks blk u := by
  induction u with
  | nil => simp [expandBlocks]
  | cons a as ih => simp [expandBlocks, hblk, ih]

private lemma ofFn_ochemBlock (a : Fin 5) :
    List.ofFn (ochemMorphism.block a) = ochemBlockList a := by
  rw [List.ofFn_eq_map, ← UniformMorphism.wordBlock_def, wordBlock_ochemMorphism]

private lemma infSlice_ochemWord_eq_applyUniform (n L : ℕ) :
    List.infSlice ochemWord n L =
      List.infSlice (InfiniteWord.applyUniform (by omega : 0 < 95) ochemMorphism.block ochemWord)
        n L := by conv_lhs => rw [ochemWord_eq_applyUniform]

private lemma infSlice_applyUniform_eq_drop_take_of_le {q : ℕ} (hq : 0 < q) {α β : Type*}
    (f : α → Fin q → β) (w : ℕ → α) (m n L : ℕ) (hL : q - 1 + L ≤ q * m) :
    List.infSlice (InfiniteWord.applyUniform hq f w) n L =
      ((List.expandUniform f (List.infSlice w (n / q) m)).drop (n % q)).take L := by
  have hrem : n % q < q := Nat.mod_lt n hq
  rw [← InfiniteWord.infSlice_applyUniform_mul hq, List.infSlice_drop, List.infSlice_take,
    Nat.min_eq_left (by omega), Nat.div_add_mod]

private lemma packFin_infSlice_applyUniform_eq {b q m n L : ℕ} (hb : b ≤ 8) (hq : 0 < q)
    (hL : q - 1 + L ≤ q * m) (f : Fin 5 → Fin q → Fin b) (blk : Fin 5 → List (Fin b))
    (hblk : ∀ a, List.ofFn (f a) = blk a) :
    packFin (List.infSlice (InfiniteWord.applyUniform hq f ochemWord) n L) =
      (packFin (expandBlocks blk (List.infSlice ochemWord (n / q) m)) / 8 ^ (n % q)) % 8 ^ L := by
  rw [infSlice_applyUniform_eq_drop_take_of_le hq f ochemWord m n L hL,
    expandUniform_eq_expandBlocks f blk hblk, ← packFin_drop_take hb]

private def slicePairs (packedWs : List ℕ) (q L : ℕ) : List (ℕ × ℕ) :=
  let mask := 8 ^ L
  packedWs.flatMap (fun pw ↦ (List.range q).map (fun r ↦ ((pw / 8 ^ r) % mask, r)))

private lemma unique_mod_applyUniform {b q m L : ℕ} (hb : b ≤ 8) (hq : 0 < q)
    (hL : q - 1 + L ≤ q * m) (f : Fin 5 → Fin q → Fin b) (blk : Fin 5 → List (Fin b))
    (hblk : ∀ a, List.ofFn (f a) = blk a) (ws : List (List (Fin 5)))
    (hws : ∀ k, List.infSlice ochemWord k m ∈ ws)
    (hchk : pairsConsistent (slicePairs (ws.map (fun w ↦ packFin (expandBlocks blk w))) q L) =
      true)
    {t : List (Fin b)} (ht : L ≤ t.length) {i j : ℕ}
    (hi : List.infSlice (InfiniteWord.applyUniform hq f ochemWord) i t.length = t)
    (hj : List.infSlice (InfiniteWord.applyUniform hq f ochemWord) j t.length = t) :
    i % q = j % q := by
  have htake : ∀ n, List.infSlice (InfiniteWord.applyUniform hq f ochemWord) n t.length = t →
      List.infSlice (InfiniteWord.applyUniform hq f ochemWord) n L = t.take L := fun n hn ↦ by
    have h := congrArg (List.take L) hn; rwa [List.infSlice_take, Nat.min_eq_left ht] at h
  have hij := (htake i hi).trans (htake j hj).symm
  have hmem : ∀ n,
      (packFin (List.infSlice (InfiniteWord.applyUniform hq f ochemWord) n L), n % q) ∈
        slicePairs (ws.map (fun w ↦ packFin (expandBlocks blk w))) q L := fun n ↦ by
    rw [packFin_infSlice_applyUniform_eq hb hq hL f blk hblk]
    exact List.mem_flatMap.mpr ⟨packFin (expandBlocks blk (List.infSlice ochemWord (n / q) m)),
      List.mem_map_of_mem (hws (n / q)),
      List.mem_map.mpr ⟨n % q, List.mem_range.mpr (Nat.mod_lt n hq), rfl⟩⟩
  have hmi := hmem i; rw [hij] at hmi; exact eq_of_pairsConsistent hchk hmi (hmem j)

private def sliceCodes (packedWs : List ℕ) (q L : ℕ) : List ℕ :=
  let mask := 8 ^ L
  packedWs.flatMap (fun pw ↦ (List.range q).map (fun r ↦ (pw / 8 ^ r) % mask))

private def noHalfFlipCodes (p : ℕ) (codes : List ℕ) : Bool :=
  let s := trieOfList id codes; codes.all fun x ↦ !(nsetMem (swapOct p x) s)
private def noHalfFlipPeriod (packedWs : List ℕ) (q p : ℕ) : Bool :=
  noHalfFlipCodes p (sliceCodes packedWs q (2 * p))

private lemma not_hasHalfFlipOfPeriod_applyUniform {b q m p : ℕ} (hb : b ≤ 8) (hq : 0 < q)
    (hL : q - 1 + 2 * p ≤ q * m) (f : Fin 5 → Fin q → Fin b) (blk : Fin 5 → List (Fin b))
    (hblk : ∀ a, List.ofFn (f a) = blk a) (ws : List (List (Fin 5)))
    (hws : ∀ k, List.infSlice ochemWord k m ∈ ws)
    (hchk : noHalfFlipPeriod (ws.map (fun w ↦ packFin (expandBlocks blk w))) q p = true) :
    ¬ InfiniteWord.HasHalfFlipOfPeriod p (InfiniteWord.applyUniform hq f ochemWord) := by
  intro hhf
  rcases InfiniteWord.hasHalfFlipOfPeriod_iff.mp hhf with ⟨_, u, v, hu, hv, ⟨i, hi⟩, ⟨j, hj⟩⟩
  rw [List.length_append, hu, hv, ← Nat.two_mul] at hi
  rw [List.length_append, hv, hu, ← Nat.two_mul] at hj
  let codes := sliceCodes (ws.map (fun w ↦ packFin (expandBlocks blk w))) q (2 * p)
  have hcode_mem : ∀ n,
      packFin (List.infSlice (InfiniteWord.applyUniform hq f ochemWord) n (2 * p)) ∈ codes :=
    fun n ↦ by
      rw [packFin_infSlice_applyUniform_eq hb hq hL f blk hblk]
      exact List.mem_flatMap.mpr ⟨packFin (expandBlocks blk (List.infSlice ochemWord (n / q) m)),
        List.mem_map_of_mem (hws (n / q)),
        List.mem_map.mpr ⟨n % q, List.mem_range.mpr (Nat.mod_lt n hq), rfl⟩⟩
  have hfalse := List.all_eq_true.mp hchk (packFin (u ++ v)) (hi ▸ hcode_mem i)
  rw [swapOct_packFin hb hu hv, nsetMem_trieOfList (hj ▸ hcode_mem j)] at hfalse
  exact Bool.noConfusion hfalse

/-! ### 1. Section 2 Synchronization, Block Discrimination, and Base Cases -/

private def checkCWordSync : Bool :=
  let pc := packFin cWord; let mask := 8 ^ 48
  (List.finRange 5).all fun a ↦ (List.finRange 5).all fun b ↦
    let pw := packFin (ochemBlockList a ++ ochemBlockList b)
    (List.range 143).all fun i ↦ Nat.beq ((pw / 8 ^ i) % mask) pc == (Nat.beq i 0 || Nat.beq i 95)
private lemma checkCWordSync_eq_true : checkCWordSync = true := by decide +kernel

/-- The common length-`48` prefix `cWord` occurs as a contiguous factor inside any two-block
concatenation `m(a) ++ m(b)` exclusively at starting indices `0` and `95`. -/
theorem cWord_sync_ochemBlock (a b : Fin 5) (i : ℕ) (hi : i + 48 ≤ 190) :
    ((ochemMorphism.wordBlock a ++ ochemMorphism.wordBlock b).drop i).take 48 = cWord ↔
      i = 0 ∨ i = 95 := by
  rw [wordBlock_ochemMorphism, wordBlock_ochemMorphism]
  have hlen : (((ochemBlockList a ++ ochemBlockList b).drop i).take 48).length = cWord.length := by
    simp [List.length_take, List.length_drop, length_ochemBlockList]; omega
  rw [packFin_eq_iff (by omega : 5 ≤ 8) hlen, ← packFin_drop_take (by omega : 5 ≤ 8)]
  have h2 := List.all_eq_true.mp
    (List.all_eq_true.mp checkCWordSync_eq_true a (List.mem_finRange a)) b (List.mem_finRange b)
  have h4 := beq_iff_eq.mp (List.all_eq_true.mp h2 i (List.mem_range.mpr (by omega)))
  have hiff : (Nat.beq ((packFin (ochemBlockList a ++ ochemBlockList b) / 8 ^ i) % 8 ^ 48)
      (packFin cWord) = true) ↔ (Nat.beq i 0 || Nat.beq i 95) = true := by rw [h4]
  simpa only [Bool.or_eq_true, Nat.beq_eq] using hiff

private lemma check_unique_mod95_len44 :
    pairsConsistent
      (slicePairs (ochemFactors2.map (fun w ↦ packFin (expandBlocks ochemBlockList w))) 95 44) =
        true := by decide +kernel

/-- Every factor of `ochemWord` of length at least `44` occurs at a unique starting residue
modulo `95`. -/
theorem unique_mod95_of_len44_ochemWord {t : List (Fin 5)} (ht : 44 ≤ t.length) {i j : ℕ}
    (hi : List.infSlice ochemWord i t.length = t)
    (hj : List.infSlice ochemWord j t.length = t) : i % 95 = j % 95 := by
  rw [infSlice_ochemWord_eq_applyUniform] at hi hj
  exact unique_mod_applyUniform (by omega : 5 ≤ 8) (by omega : 0 < 95) (by omega)
    ochemMorphism.block ochemBlockList ofFn_ochemBlock ochemFactors2
    infSlice_two_mem_ochemFactors2 check_unique_mod95_len44 ht hi hj

/-- Every factor `t` of `ochemWord` containing `cWord` as an infix occurs at a unique starting
residue modulo `95`. -/
theorem unique_mod95_of_cWord_infix {t : List (Fin 5)} (hc : cWord <:+: t) {i j : ℕ}
    (hi : List.infSlice ochemWord i t.length = t)
    (hj : List.infSlice ochemWord j t.length = t) : i % 95 = j % 95 :=
  unique_mod95_of_len44_ochemWord (by have := length_cWord ▸ hc.length_le; omega) hi hj

/-- Distinct letters in `Fin 5` have distinct `95`-letter images under `ochemMorphism`. -/
theorem ochemBlock_injective : Function.Injective ochemMorphism.wordBlock := by
  intro a b hab
  rw [wordBlock_ochemMorphism, wordBlock_ochemMorphism,
    packFin_eq_iff (by omega : 5 ≤ 8) (by simp)] at hab
  revert a b hab; decide +kernel

/-- Equivalent `List.ofFn` formulation of letter-block injectivity for `ochemMorphism`. -/
theorem ochemBlock_ofFn_injective :
    Function.Injective (fun a : Fin 5 ↦ List.ofFn (ochemMorphism.block a)) := by
  intro a b hab; apply ochemBlock_injective
  rwa [wordBlock_ochemMorphism, wordBlock_ochemMorphism, ← ofFn_ochemBlock, ← ofFn_ochemBlock]

/-- Two `ochemMorphism` letter blocks share the same length-`68` prefix if and only if they are
equal or form the pair `{0, 3}`. -/
theorem ochemBlock_prefix68_eq_iff (a b : Fin 5) :
    (ochemMorphism.wordBlock a).take 68 = (ochemMorphism.wordBlock b).take 68 ↔
      a = b ∨ (a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0) := by
  rw [wordBlock_ochemMorphism, wordBlock_ochemMorphism,
    packFin_eq_iff (by omega : 5 ≤ 8) (by simp)]; revert a b; decide +kernel

/-- Two `ochemMorphism` letter blocks share the same length-`20` suffix (dropping `75` letters) if
and only if they are equal or form the pair `{1, 4}`. -/
theorem ochemBlock_suffix20_eq_iff (a b : Fin 5) :
    (ochemMorphism.wordBlock a).drop 75 = (ochemMorphism.wordBlock b).drop 75 ↔
      a = b ∨ (a = 1 ∧ b = 4) ∨ (a = 4 ∧ b = 1) := by
  rw [wordBlock_ochemMorphism, wordBlock_ochemMorphism,
    packFin_eq_iff (by omega : 5 ≤ 8) (by simp)]; revert a b; decide +kernel

private def ochemCheckRange (lo n : ℕ) : Bool :=
  let packed := ochemFactors2.map (fun w ↦ packFin (expandBlocks ochemBlockList w))
  ((List.range n).map (· + lo)).all (noHalfFlipPeriod packed 95)
private lemma check_ochem_1_8 : ochemCheckRange 1 8 = true := by decide +kernel
private lemma check_ochem_9_16 : ochemCheckRange 9 8 = true := by decide +kernel
private lemma check_ochem_17_24 : ochemCheckRange 17 8 = true := by decide +kernel
private lemma check_ochem_25_32 : ochemCheckRange 25 8 = true := by decide +kernel
private lemma check_ochem_33_40 : ochemCheckRange 33 8 = true := by decide +kernel
private lemma check_ochem_41_43 : ochemCheckRange 41 3 = true := by decide +kernel

/-- The pure morphic word `ochemWord` contains no half-flip of period `p` for `1 ≤ p ≤ 43`. -/
theorem not_hasHalfFlipOfPeriod_ochemWord_le_43 {p : ℕ} (hp1 : 1 ≤ p) (hp43 : p ≤ 43) :
    ¬ InfiniteWord.HasHalfFlipOfPeriod p ochemWord := by
  have hm : ∀ lo n, lo ≤ p → p < lo + n → p ∈ (List.range n).map (· + lo) := fun lo n _ _ ↦
    List.mem_map.mpr ⟨p - lo, List.mem_range.mpr (by omega), by omega⟩
  have hchk : noHalfFlipPeriod
      (ochemFactors2.map (fun w ↦ packFin (expandBlocks ochemBlockList w))) 95 p = true :=
    if h8 : p ≤ 8 then List.all_eq_true.mp check_ochem_1_8 p (hm 1 8 hp1 (by omega))
    else if h16 : p ≤ 16 then List.all_eq_true.mp check_ochem_9_16 p (hm 9 8 (by omega) (by omega))
    else if h24 : p ≤ 24 then
      List.all_eq_true.mp check_ochem_17_24 p (hm 17 8 (by omega) (by omega))
    else if h32 : p ≤ 32 then
      List.all_eq_true.mp check_ochem_25_32 p (hm 25 8 (by omega) (by omega))
    else if h40 : p ≤ 40 then
      List.all_eq_true.mp check_ochem_33_40 p (hm 33 8 (by omega) (by omega))
    else List.all_eq_true.mp check_ochem_41_43 p (hm 41 3 (by omega) (by omega))
  intro h; rw [ochemWord_eq_applyUniform] at h
  exact not_hasHalfFlipOfPeriod_applyUniform (by omega : 5 ≤ 8) (by omega : 0 < 95)
    (by omega : 95 - 1 + 2 * p ≤ 95 * 2) ochemMorphism.block ochemBlockList ofFn_ochemBlock
    ochemFactors2 infSlice_two_mem_ochemFactors2 hchk h

private def sliceCodesAt (packedWs : List ℕ) (r L : ℕ) : List ℕ :=
  let shift := 8 ^ r; let mask := 8 ^ L; packedWs.map (fun pw ↦ (pw / shift) % mask)
private lemma check_ochem_period_95 :
    let packed3 := ochemFactors3.map (fun w ↦ packFin (expandBlocks ochemBlockList w))
    (List.range 95).all (fun r ↦ noHalfFlipCodes 95 (sliceCodesAt packed3 r 190)) = true := by
  decide +kernel

/-- The pure morphic word `ochemWord` contains no half-flip of period `95`. -/
theorem not_hasHalfFlipOfPeriod_ochemWord_95 : ¬ InfiniteWord.HasHalfFlipOfPeriod 95 ochemWord := by
  intro hhf
  rcases InfiniteWord.hasHalfFlipOfPeriod_iff.mp hhf with ⟨_, u, v, hu, hv, ⟨i, hi⟩, ⟨j, hj⟩⟩
  rw [show (u ++ v).length = 190 by rw [List.length_append, hu, hv]] at hi
  rw [show (v ++ u).length = 190 by rw [List.length_append, hv, hu]] at hj
  have hi_u : List.infSlice ochemWord i u.length = u := by
    have h := congrArg (List.take 95) hi
    rwa [List.infSlice_take, Nat.min_eq_left (by omega), List.take_left' hu, ← hu] at h
  have hj_u : List.infSlice ochemWord (j + 95) u.length = u := by
    have h := congrArg (List.drop 95) hj
    rwa [List.infSlice_drop, List.drop_left' hv, show 190 - 95 = u.length by omega] at h
  have hmod : i % 95 = j % 95 := by
    have hm := unique_mod95_of_len44_ochemWord (by omega : 44 ≤ u.length) hi_u hj_u
    rwa [Nat.add_mod_right] at hm
  let r := i % 95
  let packed3 := ochemFactors3.map (fun w ↦ packFin (expandBlocks ochemBlockList w))
  have hr_ok := List.all_eq_true.mp check_ochem_period_95 r
    (List.mem_range.mpr (Nat.mod_lt i (by omega)))
  have hslice_mem : ∀ n, n % 95 = r →
      packFin (List.infSlice ochemWord n 190) ∈ sliceCodesAt packed3 r 190 := fun n hn_mod ↦ by
    rw [infSlice_ochemWord_eq_applyUniform, packFin_infSlice_applyUniform_eq (by omega : 5 ≤ 8)
      (by omega : 0 < 95) (m := 3) (by omega) ochemMorphism.block ochemBlockList ofFn_ochemBlock,
      hn_mod]
    exact List.mem_map.mpr ⟨_, List.mem_map_of_mem (mem_ochemFactors3_of_factor
      (List.isFactorOfInf_infSlice _ _ _) (List.length_infSlice _ _ _)), rfl⟩
  have hfalse := List.all_eq_true.mp hr_ok (packFin (u ++ v)) (hi ▸ hslice_mem i rfl)
  rw [swapOct_packFin (by omega : 5 ≤ 8) hu hv,
    nsetMem_trieOfList (hj ▸ hslice_mem j hmod.symm)] at hfalse
  exact Bool.noConfusion hfalse

/-! ### 2. Section 3 Synchronization, Block Discrimination, and Base Cases -/

/-- The `31` admissible length-`5` factors of `ochemWord`. -/
@[expose] def ochemFactors5 : List (List (Fin 5)) :=
  [[0, 1, 2, 4, 0], [0, 1, 3, 0, 2], [0, 2, 3, 0, 1], [0, 2, 3, 4, 1], [0, 2, 4, 0, 2],
   [0, 2, 4, 1, 3], [1, 2, 4, 0, 2], [1, 3, 0, 1, 2], [1, 3, 0, 2, 4], [1, 3, 4, 1, 2],
   [2, 3, 0, 1, 2], [2, 3, 0, 1, 3], [2, 3, 4, 1, 2], [2, 3, 4, 1, 3], [2, 4, 0, 2, 3],
   [2, 4, 0, 2, 4]] ++
  [[2, 4, 1, 3, 0], [2, 4, 1, 3, 4], [3, 0, 1, 2, 4], [3, 0, 1, 3, 0], [3, 0, 2, 4, 0],
   [3, 0, 2, 4, 1], [3, 4, 1, 2, 4], [3, 4, 1, 3, 0], [4, 0, 2, 3, 0], [4, 0, 2, 3, 4],
   [4, 0, 2, 4, 1], [4, 1, 2, 4, 0], [4, 1, 3, 0, 1], [4, 1, 3, 0, 2], [4, 1, 3, 4, 1]]

private lemma check_ochemFactors5_windows :
    let allowed := ochemFactors5.map packFin
    (ochemFactors2.map (fun w ↦ packFin (expandBlocks ochemBlockList w))).all (fun pw ↦
      (List.range 186).all (fun i ↦ allowed.any (Nat.beq ((pw / 8 ^ i) % 8 ^ 5)))) = true := by
  decide +kernel
private lemma length_of_mem_ochemFactors5 : ∀ v ∈ ochemFactors5, v.length = 5 := by decide

/-- Every length-`5` factor of `ochemWord` belongs to `ochemFactors5`. -/
theorem mem_ochemFactors5_of_factor {u : List (Fin 5)}
    (hu : List.IsFactorOfInf u ochemWord) (hlen : u.length = 5) : u ∈ ochemFactors5 := by
  rcases exists_factor_infix_expandWord_ochemWord hu with ⟨w, hw_len, hw_fac, ⟨s, r, hsr⟩⟩
  rw [hlen] at hw_len
  have hexp : ochemMorphism.expandWord w = expandBlocks ochemBlockList w :=
    (expandWord_ochemMorphism_eq_expandUniform w).trans
      (expandUniform_eq_expandBlocks _ _ ofFn_ochemBlock w)
  have hs_le : s.length < 186 := by
    have h := congrArg List.length hsr
    simp only [List.length_append, hlen, ochemMorphism.length_expandWord, hw_len] at h; omega
  have hu_eq : ((expandBlocks ochemBlockList w).drop s.length).take 5 = u := by
    rw [← hexp, ← hsr, List.append_assoc, List.drop_left, List.take_left' hlen]
  have h2 := List.all_eq_true.mp (List.all_eq_true.mp check_ochemFactors5_windows _
    (List.mem_map_of_mem (mem_ochemFactors2_of_factor hw_fac hw_len))) s.length
    (List.mem_range.mpr hs_le)
  rw [packFin_drop_take (by omega : 5 ≤ 8), hu_eq, List.any_eq_true] at h2
  rcases h2 with ⟨x, hx_mem, hx_eq⟩; rcases List.mem_map.mp hx_mem with ⟨v, hv_mem, rfl⟩
  exact packFin_injective (by omega : 5 ≤ 8)
    ((length_of_mem_ochemFactors5 v hv_mem).trans hlen.symm) (Nat.beq_eq.mp hx_eq).symm ▸ hv_mem

private lemma infSlice5_mem (k : ℕ) : List.infSlice ochemWord k 5 ∈ ochemFactors5 :=
  mem_ochemFactors5_of_factor (List.isFactorOfInf_infSlice _ _ _) (List.length_infSlice _ _ _)
private lemma infSlice3_mem (k : ℕ) : List.infSlice ochemWord k 3 ∈ ochemFactors3 :=
  mem_ochemFactors3_of_factor (List.isFactorOfInf_infSlice _ _ _) (List.length_infSlice _ _ _)
private lemma f3Block_sync_two_zero_aux : ∀ u ∈ ochemFactors2, ∀ i ∈ List.range 13,
    ((expandBlocks f3BlockList u).drop i).take 2 = [2, 0] ↔ i = 6 := by decide

/-- Inside the `f_3`-expansion of any `[a, b] ∈ ochemFactors2`, `[2, 0]` occurs only at `6`. -/
theorem f3Block_sync_two_zero {a b : Fin 5} (hab : [a, b] ∈ ochemFactors2) (i : ℕ)
    (hi : i + 2 ≤ 14) :
    ((List.ofFn (f3Block a) ++ List.ofFn (f3Block b)).drop i).take 2 = [2, 0] ↔ i = 6 := by
  rw [ofFn_f3Block, ofFn_f3Block, show f3BlockList a ++ f3BlockList b =
    expandBlocks f3BlockList [a, b] by simp [expandBlocks]]
  exact f3Block_sync_two_zero_aux [a, b] hab i (List.mem_range.mpr (by omega))

private lemma two_zero_infix_f3_aux : ∀ u ∈ ochemFactors3, ∀ r ∈ List.range 7,
    ([2, 0] : List (Fin 3)) <:+: ((expandBlocks f3BlockList u).drop r).take 8 := by decide

/-- Every factor of `f3Word` of length at least `8` contains `[2, 0]` as a contiguous factor. -/
theorem two_zero_infix_of_len8_f3Word {t : List (Fin 3)} (ht_fac : List.IsFactorOfInf t f3Word)
    (ht_len : 8 ≤ t.length) : ([2, 0] : List (Fin 3)) <:+: t := by
  rcases ht_fac with ⟨n, hn⟩
  have htake : List.infSlice f3Word n 8 = t.take 8 := by
    have h := congrArg (List.take 8) hn; rwa [List.infSlice_take, Nat.min_eq_left ht_len] at h
  suffices h8 : ([2, 0] : List (Fin 3)) <:+: t.take 8 from h8.trans (List.take_prefix 8 t).isInfix
  rw [← htake, f3Word_def,
    infSlice_applyUniform_eq_drop_take_of_le (by omega : 0 < 7) f3Block ochemWord 3 n 8 (by omega),
    expandUniform_eq_expandBlocks _ _ ofFn_f3Block]
  exact two_zero_infix_f3_aux _ (infSlice3_mem _) (n % 7)
    (List.mem_range.mpr (Nat.mod_lt n (by omega)))

/-- Every factor of `f3Word` of length at least `8` occurs at a unique starting residue mod `7`. -/
theorem unique_mod7_of_len8_f3Word {t : List (Fin 3)} (ht : 8 ≤ t.length) {i j : ℕ}
    (hi : List.infSlice f3Word i t.length = t)
    (hj : List.infSlice f3Word j t.length = t) : i % 7 = j % 7 := by
  rcases two_zero_infix_of_len8_f3Word ⟨i, hi⟩ ht with ⟨s, r, hsr⟩
  have hlen_le : 2 ≤ t.length - s.length := by
    have h := congrArg List.length hsr
    simp only [List.length_append, List.length_cons, List.length_nil] at h; omega
  have hsync : ∀ n, List.infSlice f3Word n t.length = t → (n + s.length) % 7 = 6 := fun n hn ↦ by
    have h := congrArg (fun l ↦ (l.drop s.length).take 2) hn
    rw [List.infSlice_drop, List.infSlice_take, Nat.min_eq_left hlen_le] at h
    have hsub : List.infSlice f3Word (n + s.length) 2 = [2, 0] := by
      rw [h, ← hsr, List.append_assoc, List.drop_left]; rfl
    let m := n + s.length
    have hpair : List.infSlice ochemWord (m / 7) 2 = [ochemWord (m / 7), ochemWord (m / 7 + 1)] :=
      by rw [List.infSlice_succ, List.infSlice_one, Nat.add_zero]; rfl
    have hm_eq : List.infSlice f3Word m 2 = ((List.ofFn (f3Block (ochemWord (m / 7))) ++
        List.ofFn (f3Block (ochemWord (m / 7 + 1)))).drop (m % 7)).take 2 := by
      rw [f3Word_def, infSlice_applyUniform_eq_drop_take_of_le (by omega : 0 < 7) f3Block
        ochemWord 2 m 2 (by omega), hpair]; simp
    have hm_mod : m % 7 < 7 := Nat.mod_lt m (by omega)
    exact (f3Block_sync_two_zero (hpair ▸ infSlice_two_mem_ochemFactors2 (m / 7))
      (m % 7) (by omega)).mp (hm_eq ▸ hsub)
  have hi6 := hsync i hi; have hj6 := hsync j hj; omega

private lemma check_unique_mod7_len9_f2 : pairsConsistent
    (slicePairs (ochemFactors3.map (fun w ↦ packFin (expandBlocks f2BlockList w))) 7 9) = true :=
  by decide +kernel

/-- Every factor of `f2Word` of length at least `9` occurs at a unique starting residue mod `7`. -/
theorem unique_mod7_of_len9_f2Word {t : List (Fin 2)} (ht : 9 ≤ t.length) {i j : ℕ}
    (hi : List.infSlice f2Word i t.length = t)
    (hj : List.infSlice f2Word j t.length = t) : i % 7 = j % 7 := by
  rw [f2Word_def] at hi hj
  exact unique_mod_applyUniform (by omega : 2 ≤ 8) (by omega : 0 < 7) (by omega) f2Block
    f2BlockList ofFn_f2Block ochemFactors3 infSlice3_mem
    check_unique_mod7_len9_f2 ht hi hj

/-- Distinct letters in `Fin 5` have distinct `7`-letter images under `f3Block`. -/
theorem f3Block_injective : Function.Injective (fun a : Fin 5 ↦ List.ofFn (f3Block a)) := by
  intro a b hab; simp only [ofFn_f3Block] at hab; revert a b hab; decide
/-- Distinct letters in `Fin 5` have distinct length-`4` prefixes under `f3Block`. -/
theorem f3Block_prefix4_injective :
    Function.Injective (fun a : Fin 5 ↦ (List.ofFn (f3Block a)).take 4) := by
  intro a b hab; simp only [ofFn_f3Block] at hab; revert a b hab; decide
/-- Two `f3Block` blocks share their length-`4` suffix iff they are equal or form `{1, 4}`. -/
theorem f3Block_suffix4_eq_iff (a b : Fin 5) :
    (List.ofFn (f3Block a)).drop 3 = (List.ofFn (f3Block b)).drop 3 ↔
      a = b ∨ (a = 1 ∧ b = 4) ∨ (a = 4 ∧ b = 1) := by
  rw [ofFn_f3Block, ofFn_f3Block]; revert a b; decide
/-- Distinct letters in `Fin 5` have distinct `7`-letter images under `f2Block`. -/
theorem f2Block_injective : Function.Injective (fun a : Fin 5 ↦ List.ofFn (f2Block a)) := by
  intro a b hab; simp only [ofFn_f2Block] at hab; revert a b hab; decide
/-- Distinct letters in `Fin 5` have distinct length-`4` prefixes under `f2Block`. -/
theorem f2Block_prefix4_injective :
    Function.Injective (fun a : Fin 5 ↦ (List.ofFn (f2Block a)).take 4) := by
  intro a b hab; simp only [ofFn_f2Block] at hab; revert a b hab; decide
/-- Distinct letters in `Fin 5` have distinct length-`4` suffixes under `f2Block`. -/
theorem f2Block_suffix4_injective :
    Function.Injective (fun a : Fin 5 ↦ (List.ofFn (f2Block a)).drop 3) := by
  intro a b hab; simp only [ofFn_f2Block] at hab; revert a b hab; decide

private lemma check_f3_periods_2_to_13 :
    let packed := ochemFactors5.map (fun w ↦ packFin (expandBlocks f3BlockList w))
    ((List.range 12).map (· + 2)).all (noHalfFlipPeriod packed 7) = true := by decide +kernel
/-- The ternary morphic word `f3Word` contains no half-flip of period `p` for `2 ≤ p ≤ 13`. -/
theorem not_hasHalfFlipOfPeriod_f3Word_two_to_13 {p : ℕ} (hp2 : 2 ≤ p) (hp13 : p ≤ 13) :
    ¬ InfiniteWord.HasHalfFlipOfPeriod p f3Word := by
  rw [f3Word_def]
  exact not_hasHalfFlipOfPeriod_applyUniform (by omega : 3 ≤ 8) (by omega : 0 < 7)
    (by omega : 7 - 1 + 2 * p ≤ 7 * 5) f3Block f3BlockList ofFn_f3Block ochemFactors5
    infSlice5_mem (List.all_eq_true.mp check_f3_periods_2_to_13 p
      (List.mem_map.mpr ⟨p - 2, List.mem_range.mpr (by omega), by omega⟩))

private lemma check_f2_periods_4_to_13 :
    let packed := ochemFactors5.map (fun w ↦ packFin (expandBlocks f2BlockList w))
    ((List.range 10).map (· + 4)).all (noHalfFlipPeriod packed 7) = true := by decide +kernel
/-- The binary morphic word `f2Word` contains no half-flip of period `p` for `4 ≤ p ≤ 13`. -/
theorem not_hasHalfFlipOfPeriod_f2Word_four_to_13 {p : ℕ} (hp4 : 4 ≤ p) (hp13 : p ≤ 13) :
    ¬ InfiniteWord.HasHalfFlipOfPeriod p f2Word := by
  rw [f2Word_def]
  exact not_hasHalfFlipOfPeriod_applyUniform (by omega : 2 ≤ 8) (by omega : 0 < 7)
    (by omega : 7 - 1 + 2 * p ≤ 7 * 5) f2Block f2BlockList ofFn_f2Block ochemFactors5
    infSlice5_mem (List.all_eq_true.mp check_f2_periods_4_to_13 p
      (List.mem_map.mpr ⟨p - 4, List.mem_range.mpr (by omega), by omega⟩))

end Papers.arxiv_2605_18811
end

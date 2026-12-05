module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Opler, "Inapproximability of
   Counting Permutation Patterns", arXiv:2601.05166, https://arxiv.org/abs/2601.05166. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.Promise.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.GroupTheory.Perm.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Tactic.PolyTime
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Permutation Patterns, Embeddings, Inflations, and Counting Problems

Core combinatorial definitions and preliminaries for Section 2 of Michal Opler,
"Inapproximability of Counting Permutation Patterns" (`arXiv:2601.05166`,
`main.tex`, `sec:prelim`).

## Main definitions

* `FinPerm`, `PermPair`, `encFinPerm`, `encPermPair`: finite permutations and pattern-text pairs
  together with their canonical binary encodings.
* `PatternEmbedding`, `patternCount`, `PatternEmbedding.IsLeftAligned`, `HasLeftAlignedCopy`,
  `leftAlignedCount`: pattern embeddings, left-aligned copies, and exact counts.
* `LPPM`, `GapSPPM`, `IsLittleOOverLog`: the decision problem `Left PPM`, the promise problem
  `(n^(εk), n^((1-ε)k))-GAP #PPM`, and the asymptotic exponent condition `o(k / log k)`.
* `deleteLeftmost`, `increasingPerm`, `decreasingPerm`, `layeredPerm`, `inflatePerm`,
  `inflateLeftmost`, `IsLayered`, `IsCoLayered`: leftmost deletion, general and leftmost
  inflations, and layered/co-layered permutations.

## Main results

* `patternCount_le_choose`, `patternCount_le_pow`: upper bounds on the number of pattern copies.
* `patternCount_eq_leftAlignedCount_add_deleteLeftmost`: exact decomposition `#π(τ) = #_L π(τ) +
  #π(τ')` used in Theorem 3.2 (`thm:sppm-hard`).
-/

public section

namespace Papers.arxiv_2601_05166

open Turing.MultiTapeTM Cslib.Complexity

/-! ### Finite permutations and binary encodings -/

/-- A finite permutation of length `len`, represented by a bijection on `Fin len`. -/
structure FinPerm where
  /-- The length of the permutation. -/
  len : ℕ
  /-- The underlying bijection on `Fin len`. -/
  perm : Equiv.Perm (Fin len)

/-- The canonical list representation `[π(0), π(1), ..., π(n - 1)]` of a finite permutation. -/
@[expose] def FinPerm.toList (p : FinPerm) : List ℕ :=
  List.ofFn fun i : Fin p.len => (p.perm i).val

/-- The list representation of a finite permutation has length `p.len`. -/
@[simp] theorem FinPerm.length_toList (p : FinPerm) : p.toList.length = p.len := by
  simp [FinPerm.toList]

/-- Reading the `i`-th entry of `p.toList` returns `(p.perm i).val`. -/
@[simp] theorem FinPerm.getElem_toList (p : FinPerm) (i : ℕ) (hi : i < p.len) :
    p.toList[i]'(by simpa using hi) = (p.perm ⟨i, hi⟩).val := by
  simp [FinPerm.toList]

/-- `FinPerm.toList` is injective. -/
theorem FinPerm.toList_injective : Function.Injective FinPerm.toList := by
  rintro ⟨n₁, π₁⟩ ⟨n₂, π₂⟩ h
  have hlen : n₁ = n₂ := by
    have := congrArg List.length h
    simpa [FinPerm.toList] using this
  subst hlen
  congr 1
  ext i
  have hi := congrArg (fun l : List ℕ => l[i.val]?) h
  simpa [FinPerm.toList] using hi

/-- Binary encoding of a finite permutation as the list of its values in binary. -/
@[expose] def encFinPerm : FinPerm ↪ List Bool :=
  ⟨fun p => encList encNat p.toList,
    (encList encNat).injective.comp FinPerm.toList_injective⟩

/-- `encFinPerm` applies `encList encNat` to `p.toList`. -/
@[simp] theorem encFinPerm_apply (p : FinPerm) :
    encFinPerm p = encList encNat p.toList := rfl

/-- The length of a permutation is at most its encoded bit-length. -/
theorem FinPerm.len_le_encFinPerm_length (p : FinPerm) :
    p.len ≤ (encFinPerm p).length := by
  have h := length_le_length_encList encNat p.toList
  simpa [encFinPerm] using h

/-- The encoded bit-length of a permutation of length `n` is at most `n * (2 * n + 1)`. -/
theorem FinPerm.encFinPerm_length_le (p : FinPerm) :
    (encFinPerm p).length ≤ p.len * (2 * p.len + 1) := by
  rw [encFinPerm_apply]
  have h := length_encList_le encNat p.toList (b := p.len) fun a ha => by
    simp only [FinPerm.toList, List.mem_ofFn] at ha
    obtain ⟨i, rfl⟩ := ha
    exact (length_encNat_le_self _).trans (p.perm i).isLt.le
  simpa only [FinPerm.length_toList] using h

/-- An instance `(pattern, text)` of permutation pattern matching or counting problems. -/
@[ext]
structure PermPair where
  /-- The pattern permutation `π`. -/
  pattern : FinPerm
  /-- The text permutation `τ`. -/
  text : FinPerm

/-- The length `k` of the pattern permutation in a `PermPair`. -/
@[expose] def PermPair.patternLen (x : PermPair) : ℕ := x.pattern.len

/-- The length `n` of the text permutation in a `PermPair`. -/
@[expose] def PermPair.textLen (x : PermPair) : ℕ := x.text.len

/-- Pattern length of a constructed `PermPair`. -/
@[simp] theorem PermPair.patternLen_mk (π τ : FinPerm) :
    (PermPair.mk π τ).patternLen = π.len := rfl

/-- Text length of a constructed `PermPair`. -/
@[simp] theorem PermPair.textLen_mk (π τ : FinPerm) :
    (PermPair.mk π τ).textLen = τ.len := rfl

/-- `x.patternLen` equals `x.pattern.len`. -/
theorem PermPair.patternLen_eq_len (x : PermPair) : x.patternLen = x.pattern.len := rfl

/-- `x.textLen` equals `x.text.len`. -/
theorem PermPair.textLen_eq_len (x : PermPair) : x.textLen = x.text.len := rfl

/-- Binary encoding of a `PermPair` as a framed pair of encoded permutations. -/
@[expose] def encPermPair : PermPair ↪ List Bool :=
  ⟨fun x => encPair encFinPerm encFinPerm (x.pattern, x.text), fun x y h => by
    have h' := (encPair encFinPerm encFinPerm).injective h
    exact PermPair.ext (Prod.mk.inj h').1 (Prod.mk.inj h').2⟩

/-- `encPermPair` applies `encPair encFinPerm encFinPerm`. -/
@[simp] theorem encPermPair_apply (x : PermPair) :
    encPermPair x = encPair encFinPerm encFinPerm (x.pattern, x.text) := rfl

/-- The pattern length is at most the encoded length of the pair. -/
theorem PermPair.patternLen_le_enc_length (x : PermPair) :
    x.patternLen ≤ (encPermPair x).length := by
  have h1 := x.pattern.len_le_encFinPerm_length
  have h2 := length_le_encPair_left encFinPerm encFinPerm (x.pattern, x.text)
  exact h1.trans h2

/-- The text length is at most the encoded length of the pair. -/
theorem PermPair.textLen_le_enc_length (x : PermPair) :
    x.textLen ≤ (encPermPair x).length := by
  have h1 := x.text.len_le_encFinPerm_length
  have h2 := length_le_encPair_right encFinPerm encFinPerm (x.pattern, x.text)
  exact h1.trans h2

/-- Quadratic upper bound on the encoded bit-length of a `PermPair` in terms of `k` and `n`. -/
theorem PermPair.encPermPair_length_le (x : PermPair) :
    (encPermPair x).length + 1 ≤
      6 * (x.patternLen + 1) ^ 2 * (x.textLen + 1) ^ 2 := by
  rw [encPermPair_apply, length_encPair]
  have hp := x.pattern.encFinPerm_length_le
  have ht := x.text.encFinPerm_length_le
  change 2 * (encFinPerm x.pattern).length + 1 + (encFinPerm x.text).length + 1 ≤
    6 * (x.pattern.len + 1) ^ 2 * (x.text.len + 1) ^ 2
  have h1 : x.pattern.len * (2 * x.pattern.len + 1) ≤ 2 * (x.pattern.len + 1) ^ 2 := by nlinarith
  have h2 : x.text.len * (2 * x.text.len + 1) ≤ 2 * (x.text.len + 1) ^ 2 := by nlinarith
  have hp1 : 1 ≤ (x.pattern.len + 1) ^ 2 := by nlinarith
  have ht1 : 1 ≤ (x.text.len + 1) ^ 2 := by nlinarith
  nlinarith

/-- Constructing a `FinPerm` from a list of `ℕ` that is a permutation of `List.range l.length`. -/
noncomputable def FinPerm.ofList (l : List ℕ)
    (hbound : ∀ i (hi : i < l.length), l[i] < l.length)
    (hinj : ∀ i j (hi : i < l.length) (hj : j < l.length), l[i] = l[j] → i = j) : FinPerm where
  len := l.length
  perm := Equiv.ofBijective (fun i : Fin l.length => ⟨l[i.val], hbound i.val i.isLt⟩)
    (Finite.injective_iff_bijective.mp fun i j h =>
      Fin.ext (hinj i.val j.val i.isLt j.isLt (congrArg Fin.val h)))

/-- The list representation of `FinPerm.ofList l` is `l`. -/
@[simp] theorem FinPerm.toList_ofList (l : List ℕ)
    (hbound : ∀ i (hi : i < l.length), l[i] < l.length)
    (hinj : ∀ i j (hi : i < l.length) (hj : j < l.length), l[i] = l[j] → i = j) :
    (FinPerm.ofList l hbound hinj).toList = l := by
  refine List.ext_getElem (by simp [FinPerm.ofList]) fun i hi _ => ?_
  simp only [FinPerm.toList, List.getElem_ofFn]
  rfl

/-- Evaluating `FinPerm.ofList` at `i` gives `l[i]`. -/
@[simp] theorem FinPerm.ofList_apply (l : List ℕ)
    (hbound : ∀ i (hi : i < l.length), l[i] < l.length)
    (hinj : ∀ i j (hi : i < l.length) (hj : j < l.length), l[i] = l[j] → i = j)
    (i : Fin (FinPerm.ofList l hbound hinj).len) :
    ((FinPerm.ofList l hbound hinj).perm i).val =
      l[i.val]'(by simpa [FinPerm.ofList] using i.isLt) := by
  rfl

/-- Projecting `FinPerm.toList` is polynomial-time. -/
theorem computableInPolyTime_finPerm_toList :
    ComputableInPolyTime FinPerm.toList encFinPerm (encList encNat) :=
  ComputableInPolyTime.id'.of_enc_eq fun _ => rfl

/-- Projecting `FinPerm.len` in unary is polynomial-time. -/
theorem computableInPolyTime_finPerm_len_unary :
    ComputableInPolyTime FinPerm.len encFinPerm encUnary := by
  have h : FinPerm.len = List.length ∘ FinPerm.toList := by funext p; simp
  rw [h]
  exact (ComputableInPolyTime.length_list encNat).comp computableInPolyTime_finPerm_toList

/-- Projecting `FinPerm.len` in binary is polynomial-time. -/
theorem computableInPolyTime_finPerm_len :
    ComputableInPolyTime FinPerm.len encFinPerm encNat :=
  ComputableInPolyTime.unary_to_binary.comp computableInPolyTime_finPerm_len_unary

private theorem computableInPolyTime_permPair_toProd :
    ComputableInPolyTime (fun x : PermPair => (x.pattern, x.text)) encPermPair
      (encPair encFinPerm encFinPerm) :=
  ComputableInPolyTime.id'.of_enc_eq fun _ => rfl

/-- Projecting `PermPair.pattern` is polynomial-time. -/
theorem computableInPolyTime_permPair_pattern :
    ComputableInPolyTime PermPair.pattern encPermPair encFinPerm :=
  (ComputableInPolyTime.fst encFinPerm encFinPerm).comp computableInPolyTime_permPair_toProd

/-- Projecting `PermPair.text` is polynomial-time. -/
theorem computableInPolyTime_permPair_text :
    ComputableInPolyTime PermPair.text encPermPair encFinPerm :=
  (ComputableInPolyTime.snd encFinPerm encFinPerm).comp computableInPolyTime_permPair_toProd

/-- Constructing a `PermPair` from two polynomial-time functions is polynomial-time. -/
theorem computableInPolyTime_permPair_mk {γ : Type} {encIn : γ ↪ List Bool}
    {f g : γ → FinPerm} (hf : ComputableInPolyTime f encIn encFinPerm)
    (hg : ComputableInPolyTime g encIn encFinPerm) :
    ComputableInPolyTime (fun x => PermPair.mk (f x) (g x)) encIn encPermPair :=
  (hf.prod hg).of_enc_eq fun _ => rfl

/-- Certifying `ComputableInPolyTime` for a `FinPerm`-valued function via its list output. -/
theorem computableInPolyTime_finPerm_of_toList {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → FinPerm} (h : ComputableInPolyTime (fun x => (f x).toList) encIn (encList encNat)) :
    ComputableInPolyTime f encIn encFinPerm :=
  h.of_enc_eq fun _ => rfl

/-! ### Pattern embeddings, copies, left-aligned copies, and counting -/

/-- An embedding of a `k`-pattern `π` into an `n`-permutation `τ`: a strictly increasing map
`Fin k → Fin n` preserving the relative order of permutation values. -/
@[ext]
structure PatternEmbedding {k n : ℕ} (π : Equiv.Perm (Fin k)) (τ : Equiv.Perm (Fin n)) where
  /-- The underlying index map `Fin k → Fin n`. -/
  toFun : Fin k → Fin n
  /-- The map preserves horizontal order (`i < j → toFun i < toFun j`). -/
  strictMono : StrictMono toFun
  /-- The map preserves vertical relative order (`π i < π j ↔ τ (toFun i) < τ (toFun j)`). -/
  preservesOrder : ∀ i j : Fin k, π i < π j ↔ τ (toFun i) < τ (toFun j)

/-- A `PatternEmbedding` is determined by its underlying function, so the type is finite. -/
noncomputable instance {k n : ℕ} (π : Equiv.Perm (Fin k)) (τ : Equiv.Perm (Fin n)) :
    Fintype (PatternEmbedding π τ) :=
  Fintype.ofInjective PatternEmbedding.toFun fun _ _ h => PatternEmbedding.ext h

/-- The number `#π(τ)` of copies (embeddings) of `π` in `τ`. -/
noncomputable def patternCount {k n : ℕ} (π : Equiv.Perm (Fin k)) (τ : Equiv.Perm (Fin n)) : ℕ :=
  Fintype.card (PatternEmbedding π τ)

/-- Unfolding `patternCount` into the cardinality of `PatternEmbedding`. -/
theorem patternCount_eq_card {k n : ℕ} (π : Equiv.Perm (Fin k)) (τ : Equiv.Perm (Fin n)) :
    patternCount π τ = Fintype.card (PatternEmbedding π τ) := by
  simp [patternCount]

/-- The number `#π(τ)` of copies of the pattern in the text of a `PermPair`. -/
noncomputable def patternCountPair (x : PermPair) : ℕ :=
  patternCount x.pattern.perm x.text.perm

/-- Unfolding `patternCountPair` into `patternCount`. -/
@[simp] theorem patternCountPair_eq (x : PermPair) :
    patternCountPair x = patternCount x.pattern.perm x.text.perm := by
  simp [patternCountPair]

/-- Every pattern embedding into `τ` injects into `k`-element subsets of `Fin n`, so
`patternCount π τ ≤ Nat.choose n k`. -/
theorem patternCount_le_choose {k n : ℕ} (π : Equiv.Perm (Fin k)) (τ : Equiv.Perm (Fin n)) :
    patternCount π τ ≤ n.choose k := by
  classical
  let toSub : PatternEmbedding π τ → {s : Finset (Fin n) // s.card = k} :=
    fun e => ⟨Finset.univ.image e.toFun, by
      rw [Finset.card_image_of_injective _ e.strictMono.injective, Finset.card_univ,
        Fintype.card_fin]⟩
  have hinj : Function.Injective toSub := by
    intro e₁ e₂ h
    have himg : Finset.univ.image e₁.toFun = Finset.univ.image e₂.toFun := congrArg Subtype.val h
    ext i
    have hcard (e : PatternEmbedding π τ) (i : Fin k) :
        ((Finset.univ.image e.toFun).filter (· < e.toFun i)).card = i.val := by
      have hfilt : (Finset.univ.image e.toFun).filter (· < e.toFun i) =
          (Finset.univ.filter (· < i)).image e.toFun := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨a, rfl⟩, hlt⟩
          exact ⟨a, e.strictMono.lt_iff_lt.mp hlt, rfl⟩
        · rintro ⟨a, hlt, rfl⟩
          exact ⟨⟨a, rfl⟩, e.strictMono hlt⟩
      rw [hfilt, Finset.card_image_of_injective _ e.strictMono.injective]
      have hbij : (Finset.univ.filter (fun a : Fin k => a < i)).image Fin.val =
          Finset.range i.val := by
        ext m
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_range]
        constructor
        · rintro ⟨a, ha, rfl⟩; exact ha
        · intro hm; exact ⟨⟨m, hm.trans i.isLt⟩, hm, rfl⟩
      rw [← Finset.card_range i.val, ← hbij, Finset.card_image_of_injective _ Fin.val_injective]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hss : (Finset.univ.image e₁.toFun).filter (· < e₁.toFun i) ⊂
          (Finset.univ.image e₂.toFun).filter (· < e₂.toFun i) := by
        rw [← himg, Finset.ssubset_iff_subset_ne]
        refine ⟨fun x hx => ?_, fun heq => ?_⟩
        · simp only [Finset.mem_filter] at hx ⊢
          exact ⟨hx.1, hx.2.trans hlt⟩
        · have hin : e₁.toFun i ∈ (Finset.univ.image e₁.toFun).filter (· < e₂.toFun i) :=
            Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hlt⟩
          rw [← heq] at hin
          exact lt_irrefl _ (Finset.mem_filter.mp hin).2
      have hltc := Finset.card_lt_card hss
      rw [hcard e₁ i, hcard e₂ i] at hltc
      exact lt_irrefl _ hltc
    · have hss : (Finset.univ.image e₂.toFun).filter (· < e₂.toFun i) ⊂
          (Finset.univ.image e₁.toFun).filter (· < e₁.toFun i) := by
        rw [himg, Finset.ssubset_iff_subset_ne]
        refine ⟨fun x hx => ?_, fun heq => ?_⟩
        · simp only [Finset.mem_filter] at hx ⊢
          exact ⟨hx.1, hx.2.trans hgt⟩
        · have hin : e₂.toFun i ∈ (Finset.univ.image e₂.toFun).filter (· < e₁.toFun i) :=
            Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hgt⟩
          rw [← heq] at hin
          exact lt_irrefl _ (Finset.mem_filter.mp hin).2
      have hltc := Finset.card_lt_card hss
      rw [hcard e₁ i, hcard e₂ i] at hltc
      exact lt_irrefl _ hltc
  have hcard := Fintype.card_le_of_injective toSub hinj
  have hpowset : Fintype.card {s : Finset (Fin n) // s.card = k} = n.choose k := by
    rw [Fintype.card_subtype]
    have hset : (Finset.univ.filter fun s : Finset (Fin n) => s.card = k) =
        Finset.powersetCard k (Finset.univ : Finset (Fin n)) := by
      ext s; simp [Finset.mem_powersetCard]
    rw [hset, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  exact hcard.trans_eq hpowset

/-- `patternCount π τ ≤ n ^ k`. -/
theorem patternCount_le_pow {k n : ℕ} (π : Equiv.Perm (Fin k)) (τ : Equiv.Perm (Fin n)) :
    patternCount π τ ≤ n ^ k :=
  (patternCount_le_choose π τ).trans (Nat.choose_le_pow n k)

/-- An embedding `e` is left-aligned if both permutations are non-empty and `e` maps the leftmost
element `0` of `π` to the leftmost element `0` of `τ`. -/
@[expose] def PatternEmbedding.IsLeftAligned {k n : ℕ}
    {π : Equiv.Perm (Fin k)} {τ : Equiv.Perm (Fin n)} (e : PatternEmbedding π τ) : Prop :=
  ∃ (hk : 0 < k) (hn : 0 < n), e.toFun ⟨0, hk⟩ = ⟨0, hn⟩

/-- Whether `τ` contains a left-aligned copy of `π`. -/
@[expose] def HasLeftAlignedCopy {k n : ℕ}
    (π : Equiv.Perm (Fin k)) (τ : Equiv.Perm (Fin n)) : Prop :=
  ∃ e : PatternEmbedding π τ, e.IsLeftAligned

/-- The number of left-aligned copies of `π` in `τ`. -/
noncomputable def leftAlignedCount {k n : ℕ}
    (π : Equiv.Perm (Fin k)) (τ : Equiv.Perm (Fin n)) : ℕ := by
  classical
  exact Fintype.card {e : PatternEmbedding π τ // e.IsLeftAligned}

/-- `HasLeftAlignedCopy π τ` holds iff `0 < leftAlignedCount π τ`. -/
theorem hasLeftAlignedCopy_iff_pos {k n : ℕ}
    (π : Equiv.Perm (Fin k)) (τ : Equiv.Perm (Fin n)) :
    HasLeftAlignedCopy π τ ↔ 0 < leftAlignedCount π τ := by
  classical
  simp [HasLeftAlignedCopy, leftAlignedCount, Fintype.card_pos_iff]

/-! ### Computational problems `Left PPM`, `Gap #PPM`, and `o(k / log k)` -/

/-- The decision problem `Left PPM`: pattern-text pairs `(π, τ)` such that `τ` contains a
left-aligned copy of `π`. -/
@[expose] def LPPM : Set PermPair :=
  {x | HasLeftAlignedCopy x.pattern.perm x.text.perm}

/-- Membership in `LPPM`. -/
theorem mem_LPPM_iff (x : PermPair) :
    x ∈ LPPM ↔ HasLeftAlignedCopy x.pattern.perm x.text.perm := Iff.rfl

/-- Membership in `LPPM` in terms of an explicit left-aligned `PatternEmbedding`. -/
theorem mem_LPPM_iff_exists (x : PermPair) :
    x ∈ LPPM ↔ ∃ e : PatternEmbedding x.pattern.perm x.text.perm, e.IsLeftAligned := Iff.rfl

/-- The promise problem `(n^(εk), n^((1-ε)k))-GAP #PPM` for `ε < 1/2`: distinguish whether
`#π(τ) ≥ n^((1 - ε)k)` or `#π(τ) ≤ n^(εk)` on non-degenerate instances (`n ≥ 2`, `k ≥ 1`). -/
def GapSPPM (ε : ℝ) (hε : ε < 1 / 2) : PromiseProblem PermPair where
  yes := {x | 2 ≤ x.text.len ∧ 1 ≤ x.pattern.len ∧
    (x.text.len : ℝ) ^ ((1 - ε) * (x.pattern.len : ℝ)) ≤ (patternCountPair x : ℝ)}
  no := {x | 2 ≤ x.text.len ∧ 1 ≤ x.pattern.len ∧
    (patternCountPair x : ℝ) ≤ (x.text.len : ℝ) ^ (ε * (x.pattern.len : ℝ))}
  disjoint := by
    rw [Set.disjoint_left]
    rintro x ⟨hn, hk, hyes⟩ ⟨_, _, hno⟩
    have hn1 : (1 : ℝ) < (x.text.len : ℝ) := by exact_mod_cast (show 1 < x.text.len by omega)
    have hkpos : (0 : ℝ) < (x.pattern.len : ℝ) := by
      exact_mod_cast (show 0 < x.pattern.len by omega)
    have hexp : ε * (x.pattern.len : ℝ) < (1 - ε) * (x.pattern.len : ℝ) :=
      mul_lt_mul_of_pos_right (by linarith) hkpos
    have hlt : (x.text.len : ℝ) ^ (ε * (x.pattern.len : ℝ)) <
        (x.text.len : ℝ) ^ ((1 - ε) * (x.pattern.len : ℝ)) :=
      Real.rpow_lt_rpow_of_exponent_lt hn1 hexp
    linarith

/-- Membership in the yes-set of `GapSPPM`. -/
@[simp] theorem mem_GapSPPM_yes (ε : ℝ) (hε : ε < 1 / 2) (x : PermPair) :
    x ∈ (GapSPPM ε hε).yes ↔
      2 ≤ x.text.len ∧ 1 ≤ x.pattern.len ∧
      (x.text.len : ℝ) ^ ((1 - ε) * (x.pattern.len : ℝ)) ≤ (patternCountPair x : ℝ) := by
  simp [GapSPPM]

/-- Membership in the no-set of `GapSPPM`. -/
@[simp] theorem mem_GapSPPM_no (ε : ℝ) (hε : ε < 1 / 2) (x : PermPair) :
    x ∈ (GapSPPM ε hε).no ↔
      2 ≤ x.text.len ∧ 1 ≤ x.pattern.len ∧
      (patternCountPair x : ℝ) ≤ (x.text.len : ℝ) ^ (ε * (x.pattern.len : ℝ)) := by
  simp [GapSPPM]

/-- Upper-bound formulation of `g(k) = o(k / log k)`: for every `c > 0`, eventually
`g(k) ≤ c * (k / Real.log k)` for all `k ≥ 2`. -/
@[expose] def IsLittleOOverLog (g : ℕ → ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → 2 ≤ k →
    g k ≤ c * ((k : ℝ) / Real.log (k : ℝ))

/-- `k / Real.log k` grows unboundedly, so every constant `B` is eventually below
`c * (k / Real.log k)`. -/
theorem exists_const_le_mul_div_log (B : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → 2 ≤ k → B ≤ c * ((k : ℝ) / Real.log (k : ℝ)) := by
  let M : ℕ := ⌈(2 * max B 0 / c) ^ 2⌉₊ + 2
  refine ⟨M, fun k hk hk2 => ?_⟩
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < k by omega))
  have hlog_le : Real.log (k : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 2) / ((1 : ℝ) / 2) :=
    Real.log_le_rpow_div hkpos.le (by norm_num)
  have hsqrt_eq : (k : ℝ) ^ ((1 : ℝ) / 2) = Real.sqrt (k : ℝ) := by
    rw [Real.sqrt_eq_rpow]
  rw [hsqrt_eq] at hlog_le
  have hdiv : Real.sqrt (k : ℝ) / 2 ≤ (k : ℝ) / Real.log (k : ℝ) := by
    rw [div_le_div_iff₀ (by norm_num) hlog_pos]
    have hsq : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := Real.mul_self_sqrt hkpos.le
    nlinarith
  have hMle : (2 * max B 0 / c) ^ 2 ≤ (k : ℝ) := by
    have h1 : (2 * max B 0 / c) ^ 2 ≤ (⌈(2 * max B 0 / c) ^ 2⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈(2 * max B 0 / c) ^ 2⌉₊ : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast (show ⌈(2 * max B 0 / c) ^ 2⌉₊ ≤ k by dsimp [M] at hk; omega)
    linarith
  have hsqrt_ge : 2 * max B 0 / c ≤ Real.sqrt (k : ℝ) := by
    have hnn : 0 ≤ 2 * max B 0 / c := by positivity
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_le_sqrt hMle
  have hB : max B 0 ≤ c * (Real.sqrt (k : ℝ) / 2) := by
    rw [div_le_iff₀ hc] at hsqrt_ge
    linarith
  have hcdiv : c * (Real.sqrt (k : ℝ) / 2) ≤ c * ((k : ℝ) / Real.log (k : ℝ)) :=
    mul_le_mul_of_nonneg_left hdiv hc.le
  linarith [le_max_left B 0]

/-- Linearly rescaling the argument, taking `max · 0`, multiplying by a nonnegative constant, and
adding a constant preserve `IsLittleOOverLog`. -/
theorem IsLittleOOverLog.linear_rescale {g : ℕ → ℝ} (hg : IsLittleOOverLog g)
    {A B : ℝ} (hA : 0 ≤ A) (M D : ℕ) (hM : 1 ≤ M) :
    IsLittleOOverLog (fun k => A * max (g (M * k + D)) 0 + B) := by
  intro c hc
  have hscale_pos : (0 : ℝ) < (A + 1) * ((M + D : ℕ) : ℝ) := by
    have : (1 : ℝ) ≤ (M + D : ℕ) := by exact_mod_cast (show 1 ≤ M + D by omega)
    positivity
  obtain ⟨k₁, hk₁⟩ := hg (c / (2 * (A + 1) * ((M + D : ℕ) : ℝ))) (by positivity)
  obtain ⟨k₂, hk₂⟩ := exists_const_le_mul_div_log B (c := c / 2) (by positivity)
  refine ⟨max k₁ k₂, fun k hk hk2_le => ?_⟩
  have hkk₁ : k₁ ≤ M * k + D := by
    have : k₁ ≤ k := (le_max_left k₁ k₂).trans hk
    nlinarith
  have hkk₂ : k₂ ≤ k := (le_max_right k₁ k₂).trans hk
  have hmk2 : 2 ≤ M * k + D := by nlinarith
  have hlog_pos : 0 < Real.log (k : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < k by omega))
  have hlog_le : Real.log (k : ℝ) ≤ Real.log ((M * k + D : ℕ) : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast (show k ≤ M * k + D by nlinarith))
  have hmk_le : ((M * k + D : ℕ) : ℝ) ≤ ((M + D : ℕ) : ℝ) * (k : ℝ) := by
    have : M * k + D ≤ (M + D) * k := by nlinarith
    exact_mod_cast this
  have hratio : ((M * k + D : ℕ) : ℝ) / Real.log ((M * k + D : ℕ) : ℝ) ≤
      ((M + D : ℕ) : ℝ) * ((k : ℝ) / Real.log (k : ℝ)) := by
    have hdiv1 := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ ((M * k + D : ℕ) : ℝ))
      hlog_pos hlog_le
    calc ((M * k + D : ℕ) : ℝ) / Real.log ((M * k + D : ℕ) : ℝ)
        ≤ ((M * k + D : ℕ) : ℝ) / Real.log (k : ℝ) := hdiv1
      _ ≤ (((M + D : ℕ) : ℝ) * (k : ℝ)) / Real.log (k : ℝ) :=
          div_le_div_of_nonneg_right hmk_le hlog_pos.le
      _ = ((M + D : ℕ) : ℝ) * ((k : ℝ) / Real.log (k : ℝ)) := by ring
  have hg1 : g (M * k + D) ≤ (c / (2 * (A + 1) * ((M + D : ℕ) : ℝ))) *
      (((M * k + D : ℕ) : ℝ) / Real.log ((M * k + D : ℕ) : ℝ)) :=
    hk₁ (M * k + D) hkk₁ hmk2
  have hg2 : max (g (M * k + D)) 0 ≤
      (c / (2 * (A + 1))) * ((k : ℝ) / Real.log (k : ℝ)) := by
    refine max_le ?_ (by positivity)
    calc g (M * k + D)
        ≤ (c / (2 * (A + 1) * ((M + D : ℕ) : ℝ))) *
            (((M + D : ℕ) : ℝ) * ((k : ℝ) / Real.log (k : ℝ))) :=
          hg1.trans (mul_le_mul_of_nonneg_left hratio (by positivity))
      _ = (c / (2 * (A + 1))) * ((k : ℝ) / Real.log (k : ℝ)) := by
          have hMD : ((M + D : ℕ) : ℝ) ≠ 0 := by
            exact_mod_cast (show M + D ≠ 0 by omega)
          field_simp
  have hAterm : A * max (g (M * k + D)) 0 ≤ (c / 2) * ((k : ℝ) / Real.log (k : ℝ)) := by
    calc A * max (g (M * k + D)) 0
        ≤ A * ((c / (2 * (A + 1))) * ((k : ℝ) / Real.log (k : ℝ))) :=
          mul_le_mul_of_nonneg_left hg2 hA
      _ ≤ (A + 1) * ((c / (2 * (A + 1))) * ((k : ℝ) / Real.log (k : ℝ))) := by
          gcongr; linarith
      _ = (c / 2) * ((k : ℝ) / Real.log (k : ℝ)) := by
          have hA1 : (A + 1 : ℝ) ≠ 0 := by positivity
          field_simp
  have hBterm := hk₂ k hkk₂ hk2_le
  linarith

/-! ### Deleting the leftmost point (`thm:sppm-hard`) -/

/-- List representation of deleting the leftmost element of a permutation and reducing the
remaining values. -/
@[expose] def deleteLeftmostList (l : List ℕ) : List ℕ :=
  match l with
  | [] => []
  | a :: rest => rest.map fun y => if y < a then y else y - 1

/-- Deleting the leftmost element of `τ` and standardizing the remaining `n - 1` entries. -/
noncomputable def deleteLeftmost (τ : FinPerm) : FinPerm where
  len := τ.len - 1
  perm :=
    if h0 : τ.len = 0 then
      Equiv.refl (Fin (τ.len - 1))
    else
      Equiv.ofBijective
        (fun i : Fin (τ.len - 1) =>
          let a := (τ.perm ⟨0, by omega⟩).val
          let y := (τ.perm ⟨i.val + 1, by omega⟩).val
          ⟨if y < a then y else y - 1, by
            have hy := (τ.perm ⟨i.val + 1, by omega⟩).isLt
            have ha := (τ.perm ⟨0, by omega⟩).isLt
            have hne : y ≠ a := fun h => by
              have h1 := congrArg Fin.val (τ.perm.injective (Fin.ext h))
              dsimp at h1; omega
            split_ifs <;> omega⟩)
        (Finite.injective_iff_bijective.mp fun i j h => by
          have hv : (if (τ.perm ⟨i.val + 1, by omega⟩).val < (τ.perm ⟨0, by omega⟩).val
              then (τ.perm ⟨i.val + 1, by omega⟩).val
              else (τ.perm ⟨i.val + 1, by omega⟩).val - 1) =
            (if (τ.perm ⟨j.val + 1, by omega⟩).val < (τ.perm ⟨0, by omega⟩).val
              then (τ.perm ⟨j.val + 1, by omega⟩).val
              else (τ.perm ⟨j.val + 1, by omega⟩).val - 1) := congrArg Fin.val h
          have hnei : (τ.perm ⟨i.val + 1, by omega⟩).val ≠ (τ.perm ⟨0, by omega⟩).val := fun h => by
            have h1 := congrArg Fin.val (τ.perm.injective (Fin.ext h)); dsimp at h1; omega
          have hnej : (τ.perm ⟨j.val + 1, by omega⟩).val ≠ (τ.perm ⟨0, by omega⟩).val := fun h => by
            have h1 := congrArg Fin.val (τ.perm.injective (Fin.ext h)); dsimp at h1; omega
          have heq : (τ.perm ⟨i.val + 1, by omega⟩).val = (τ.perm ⟨j.val + 1, by omega⟩).val := by
            split_ifs at hv <;> omega
          have h1 := congrArg Fin.val (τ.perm.injective (Fin.ext heq))
          dsimp at h1
          exact Fin.ext (by omega))

/-- The length of `deleteLeftmost τ` is `τ.len - 1`. -/
@[simp] theorem deleteLeftmost_len (τ : FinPerm) :
    (deleteLeftmost τ).len = τ.len - 1 := by
  simp [deleteLeftmost]

/-- Explicit value of `deleteLeftmost τ` when `0 < τ.len`. -/
theorem deleteLeftmost_apply {τ : FinPerm} (hτ : 0 < τ.len) (i : Fin (deleteLeftmost τ).len) :
    ((deleteLeftmost τ).perm i).val =
      if (τ.perm ⟨i.val + 1, by have := deleteLeftmost_len τ; have := i.isLt; omega⟩).val <
          (τ.perm ⟨0, hτ⟩).val
      then (τ.perm ⟨i.val + 1, by have := deleteLeftmost_len τ; have := i.isLt; omega⟩).val
      else
        (τ.perm ⟨i.val + 1, by have := deleteLeftmost_len τ; have := i.isLt; omega⟩).val - 1 := by
  have hne : τ.len ≠ 0 := hτ.ne'
  dsimp only [deleteLeftmost]
  simp only [hne, ↓reduceDIte]
  rfl

/-- The list representation of `deleteLeftmost τ` equals `deleteLeftmostList τ.toList`. -/
theorem deleteLeftmost_toList (τ : FinPerm) :
    (deleteLeftmost τ).toList = deleteLeftmostList τ.toList := by
  rcases τ with ⟨n, π⟩
  cases n with
  | zero => simp [deleteLeftmost, FinPerm.toList, deleteLeftmostList]
  | succ m =>
    have htl : (FinPerm.mk (m + 1) π).toList =
        (π ⟨0, by omega⟩).val :: List.ofFn (fun j : Fin m => (π ⟨j.val + 1, by omega⟩).val) := by
      refine List.ext_getElem (by simp [FinPerm.toList]) fun r hr _ => ?_
      cases r <;> simp [FinPerm.toList]
    rw [htl]
    refine List.ext_getElem (by simp [deleteLeftmost_len, deleteLeftmostList]) fun i hi _ => ?_
    have him : i < (deleteLeftmost ⟨m + 1, π⟩).len := by simpa using hi
    have h1 := FinPerm.getElem_toList (deleteLeftmost ⟨m + 1, π⟩) i him
    rw [h1, deleteLeftmost_apply (τ := ⟨m + 1, π⟩) (Nat.succ_pos m) ⟨i, him⟩]
    simp [deleteLeftmostList]

/-- `deleteLeftmost τ` preserves relative order on indices `i + 1, j + 1`. -/
theorem deleteLeftmost_lt_iff {τ : FinPerm} (i j : Fin (deleteLeftmost τ).len) :
    (deleteLeftmost τ).perm i < (deleteLeftmost τ).perm j ↔
      τ.perm ⟨i.val + 1, by have := deleteLeftmost_len τ; have := i.isLt; omega⟩ <
        τ.perm ⟨j.val + 1, by have := deleteLeftmost_len τ; have := j.isLt; omega⟩ := by
  have hi' : i.val + 1 < τ.len := by have := deleteLeftmost_len τ; have := i.isLt; omega
  have hj' : j.val + 1 < τ.len := by have := deleteLeftmost_len τ; have := j.isLt; omega
  have hτ : 0 < τ.len := by omega
  have hnei : (τ.perm ⟨i.val + 1, hi'⟩).val ≠ (τ.perm ⟨0, hτ⟩).val := fun h => by
    have h1 := congrArg Fin.val (τ.perm.injective (Fin.ext h)); dsimp at h1; omega
  have hnej : (τ.perm ⟨j.val + 1, hj'⟩).val ≠ (τ.perm ⟨0, hτ⟩).val := fun h => by
    have h1 := congrArg Fin.val (τ.perm.injective (Fin.ext h)); dsimp at h1; omega
  simp only [Fin.lt_def]
  rw [deleteLeftmost_apply hτ i, deleteLeftmost_apply hτ j]
  split_ifs <;> omega

private theorem pos_of_not_isLeftAligned {k n : ℕ}
    {π : Equiv.Perm (Fin k)} {τ : Equiv.Perm (Fin n)}
    {e : PatternEmbedding π τ} (hne : ¬e.IsLeftAligned) (i : Fin k) :
    0 < (e.toFun i).val := by
  by_contra h0
  have hz : (e.toFun i).val = 0 := by omega
  have hk : 0 < k := Nat.pos_of_ne_zero fun h => by have := i.isLt; omega
  have hn : 0 < n := Nat.pos_of_ne_zero fun h => by have := (e.toFun i).isLt; omega
  have hi0 : i = ⟨0, hk⟩ := by
    by_contra hne0
    have hgt : (⟨0, hk⟩ : Fin k) < i := by
      change 0 < i.val
      exact Nat.pos_of_ne_zero fun h => hne0 (Fin.ext h)
    have hlt' : (e.toFun ⟨0, hk⟩).val < (e.toFun i).val := e.strictMono hgt
    omega
  exact hne ⟨hk, hn, by rw [← hi0]; exact Fin.ext hz⟩

/-- Exact decomposition of pattern copies into left-aligned copies and copies avoiding the
leftmost point (`main.tex` line 458): `#π(τ) = #_L π(τ) + #π(τ')`. -/
theorem patternCount_eq_leftAlignedCount_add_deleteLeftmost (π τ : FinPerm) :
    patternCount π.perm τ.perm =
      leftAlignedCount π.perm τ.perm + patternCount π.perm (deleteLeftmost τ).perm := by
  classical
  have hsplit : Fintype.card (PatternEmbedding π.perm τ.perm) =
      Fintype.card {e : PatternEmbedding π.perm τ.perm // e.IsLeftAligned} +
      Fintype.card {e : PatternEmbedding π.perm τ.perm // ¬e.IsLeftAligned} := by
    rw [← Fintype.card_sum]
    exact Fintype.card_congr (Equiv.sumCompl PatternEmbedding.IsLeftAligned).symm
  rw [patternCount, leftAlignedCount, patternCount, hsplit]
  congr 1
  refine Fintype.card_congr ?_
  refine Equiv.ofBijective
    (fun e : {e : PatternEmbedding π.perm τ.perm // ¬e.IsLeftAligned} =>
      { toFun := fun i =>
          ⟨(e.1.toFun i).val - 1, by
            rw [deleteLeftmost_len]
            have hlt := (e.1.toFun i).isLt
            have hpos := pos_of_not_isLeftAligned e.2 i
            omega⟩
        strictMono := fun i j hij => by
          have hlt := e.1.strictMono hij
          have hpos := pos_of_not_isLeftAligned e.2 i
          change (e.1.toFun i).val - 1 < (e.1.toFun j).val - 1
          omega
        preservesOrder := fun i j => by
          rw [deleteLeftmost_lt_iff]
          have hposi := pos_of_not_isLeftAligned e.2 i
          have hposj := pos_of_not_isLeftAligned e.2 j
          have hei : (⟨(e.1.toFun i).val - 1 + 1, by
              have := (e.1.toFun i).isLt; omega⟩ : Fin τ.len) = e.1.toFun i := by
            ext; dsimp; omega
          have hej : (⟨(e.1.toFun j).val - 1 + 1, by
              have := (e.1.toFun j).isLt; omega⟩ : Fin τ.len) = e.1.toFun j := by
            ext; dsimp; omega
          simpa only [hei, hej] using e.1.preservesOrder i j })
    (by
      refine ⟨fun e₁ e₂ h => ?_, fun e' => ?_⟩
      · apply Subtype.ext
        ext i
        have hpos₁ := pos_of_not_isLeftAligned e₁.2 i
        have hpos₂ := pos_of_not_isLeftAligned e₂.2 i
        have hval : (e₁.1.toFun i).val - 1 = (e₂.1.toFun i).val - 1 :=
          congrArg (fun f : PatternEmbedding π.perm (deleteLeftmost τ).perm => (f.toFun i).val) h
        omega
      · refine ⟨⟨{
          toFun := fun i =>
            ⟨(e'.toFun i).val + 1, by
              have hlen := deleteLeftmost_len τ
              have hlt := (e'.toFun i).isLt
              omega⟩
          strictMono := fun i j hij => by
            change (e'.toFun i).val + 1 < (e'.toFun j).val + 1
            have := e'.strictMono hij
            omega
          preservesOrder := fun i j => by
            have h := e'.preservesOrder i j
            rw [deleteLeftmost_lt_iff] at h
            exact h }, ?_⟩, ?_⟩
        · rintro ⟨hk, hn, h0⟩
          have : (e'.toFun ⟨0, hk⟩).val + 1 = 0 := congrArg Fin.val h0
          omega
        · ext i
          simp)

/-- Computing `deleteLeftmost` is polynomial-time. -/
theorem computableInPolyTime_deleteLeftmost :
    ComputableInPolyTime deleteLeftmost encFinPerm encFinPerm := by
  refine computableInPolyTime_finPerm_of_toList ?_
  have heq : (fun τ : FinPerm => (deleteLeftmost τ).toList) =
      fun τ => deleteLeftmostList τ.toList := funext deleteLeftmost_toList
  rw [heq]
  have hlist : ComputableInPolyTime deleteLeftmostList (encList encNat) (encList encNat) := by
    have hrec : deleteLeftmostList = fun l : List ℕ =>
        if l.isEmpty then []
        else l.tail.map fun y => if y < l.headD 0 then y else y - 1 := by
      funext l; cases l <;> rfl
    rw [hrec]
    polytime
  exact hlist.comp computableInPolyTime_finPerm_toList

/-! ### Inflations, layered, and co-layered permutations -/

/-- The increasing permutation `1, 2, ..., m` of length `m`. -/
def increasingPerm (m : ℕ) : FinPerm where
  len := m
  perm := Equiv.refl (Fin m)

/-- The length of `increasingPerm m` is `m`. -/
@[simp] theorem increasingPerm_len (m : ℕ) : (increasingPerm m).len = m := by
  simp [increasingPerm]

/-- Evaluating `increasingPerm m` at index `i`. -/
@[simp] theorem increasingPerm_apply (m : ℕ) (i : Fin (increasingPerm m).len) :
    ((increasingPerm m).perm i).val = i.val := by
  dsimp [increasingPerm]; rfl

/-- The list representation of `increasingPerm m` is `List.range m`. -/
theorem increasingPerm_toList (m : ℕ) : (increasingPerm m).toList = List.range m := by
  refine List.ext_getElem (by simp [FinPerm.toList]) fun i hi _ => ?_
  have him : i < (increasingPerm m).len := by simpa using hi
  rw [FinPerm.getElem_toList (increasingPerm m) i him]
  simp [List.getElem_range]

/-- The decreasing permutation `m, m - 1, ..., 1` of length `m`. -/
def decreasingPerm (m : ℕ) : FinPerm where
  len := m
  perm :=
    { toFun := fun i : Fin m => ⟨m - 1 - i.val, by omega⟩
      invFun := fun i : Fin m => ⟨m - 1 - i.val, by omega⟩
      left_inv := fun i => Fin.ext (by dsimp; omega)
      right_inv := fun i => Fin.ext (by dsimp; omega) }

/-- The length of `decreasingPerm m` is `m`. -/
@[simp] theorem decreasingPerm_len (m : ℕ) : (decreasingPerm m).len = m := by
  simp [decreasingPerm]

/-- Evaluating `decreasingPerm m` at index `i`. -/
@[simp] theorem decreasingPerm_apply (m : ℕ) (i : Fin (decreasingPerm m).len) :
    ((decreasingPerm m).perm i).val = m - 1 - i.val := by
  dsimp [decreasingPerm]; rfl

/-- The list representation of `decreasingPerm m`. -/
theorem decreasingPerm_toList (m : ℕ) :
    (decreasingPerm m).toList = (List.range m).map (fun i => m - 1 - i) := by
  refine List.ext_getElem (by simp [FinPerm.toList]) fun i hi _ => ?_
  have him : i < (decreasingPerm m).len := by simpa using hi
  rw [FinPerm.getElem_toList (decreasingPerm m) i him]
  simp [List.getElem_range]

/-- The layered permutation with `a` decreasing layers, each of size `b` (total length `a * b`). -/
noncomputable def layeredPerm (a b : ℕ) : FinPerm where
  len := a * b
  perm :=
    if hb : b = 0 then
      Equiv.refl (Fin (a * b))
    else
      Equiv.ofBijective
        (fun i : Fin (a * b) =>
          ⟨(i.val / b) * b + (b - 1 - i.val % b), by
            have hq : i.val / b < a := Nat.div_lt_of_lt_mul (by
              rw [Nat.mul_comm b a]; exact i.isLt)
            have hr : i.val % b < b := Nat.mod_lt _ (Nat.pos_of_ne_zero hb)
            have : (i.val / b + 1) * b ≤ a * b := Nat.mul_le_mul_right b hq
            have hadd : (i.val / b) * b + b = (i.val / b + 1) * b := by ring
            omega⟩)
        (Finite.injective_iff_bijective.mp fun i j h => by
          have hv : (i.val / b) * b + (b - 1 - i.val % b) =
              (j.val / b) * b + (b - 1 - j.val % b) := congrArg Fin.val h
          have hri : i.val % b < b := Nat.mod_lt _ (Nat.pos_of_ne_zero hb)
          have hrj : j.val % b < b := Nat.mod_lt _ (Nat.pos_of_ne_zero hb)
          have hq : i.val / b = j.val / b := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have h1 : (i.val / b + 1) * b ≤ (j.val / b) * b := Nat.mul_le_mul_right b hlt
              have h2 : (i.val / b) * b + b = (i.val / b + 1) * b := by ring
              omega
            · have h1 : (j.val / b + 1) * b ≤ (i.val / b) * b := Nat.mul_le_mul_right b hgt
              have h2 : (j.val / b) * b + b = (j.val / b + 1) * b := by ring
              omega
          have hr : i.val % b = j.val % b := by rw [hq] at hv; omega
          have hi : b * (i.val / b) + i.val % b = i.val := Nat.div_add_mod i.val b
          have hj : b * (j.val / b) + j.val % b = j.val := Nat.div_add_mod j.val b
          exact Fin.ext (by rw [← hi, ← hj, hq, hr]))

/-- The length of `layeredPerm a b` is `a * b`. -/
@[simp] theorem layeredPerm_len (a b : ℕ) : (layeredPerm a b).len = a * b := by
  simp [layeredPerm]

/-- Explicit value of `layeredPerm a b` when `0 < b`. -/
theorem layeredPerm_apply {a b : ℕ} (hb : 0 < b) (i : Fin (layeredPerm a b).len) :
    ((layeredPerm a b).perm i).val = (i.val / b) * b + (b - 1 - i.val % b) := by
  have hne : b ≠ 0 := hb.ne'
  dsimp only [layeredPerm]
  split_ifs
  · exact (hne ‹_›).elim
  · rfl

/-- The list representation of `layeredPerm a b` when `0 < b`. -/
theorem layeredPerm_toList {a b : ℕ} (hb : 0 < b) :
    (layeredPerm a b).toList =
      (List.range (a * b)).map (fun i => (i / b) * b + (b - 1 - i % b)) := by
  refine List.ext_getElem (by simp [FinPerm.toList]) fun i hi _ => ?_
  have him : i < (layeredPerm a b).len := by simpa using hi
  rw [FinPerm.getElem_toList (layeredPerm a b) i him, layeredPerm_apply hb]
  simp [List.getElem_range]

/-- General inflation of an `m`-permutation `σ` by `m` permutations `blocks : Fin m → FinPerm`
(`main.tex` line 285): each point `(i, σ i)` is replaced by a scaled copy of `blocks i`. -/
noncomputable def inflatePerm {m : ℕ} (σ : Equiv.Perm (Fin m))
    (blocks : Fin m → FinPerm) : FinPerm := by
  let total : ℕ := ∑ i : Fin m, (blocks i).len
  let xOff (i : Fin m) : ℕ := ∑ j ∈ Finset.univ.filter (· < i), (blocks j).len
  let yOff (i : Fin m) : ℕ := ∑ j ∈ Finset.univ.filter (fun j => σ j < σ i), (blocks j).len
  let toX : (Σ i : Fin m, Fin (blocks i).len) → Fin total := fun ⟨i, r⟩ =>
    ⟨xOff i + r.val, by
      have hdisj : Disjoint (Finset.univ.filter (· < i)) {i} := by simp
      have hsub : Finset.univ.filter (· < i) ∪ {i} ⊆ Finset.univ := Finset.subset_univ _
      have hsum : xOff i + (blocks i).len ≤ total := by
        have h := Finset.sum_le_sum_of_subset (f := fun j : Fin m => (blocks j).len) hsub
        rw [Finset.sum_union hdisj, Finset.sum_singleton] at h
        exact h
      have := r.isLt
      omega⟩
  have htoX_inj : Function.Injective toX := by
    rintro ⟨i₁, r₁⟩ ⟨i₂, r₂⟩ h
    have hv : xOff i₁ + r₁.val = xOff i₂ + r₂.val := congrArg Fin.val h
    have hi : i₁ = i₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hsub : Finset.univ.filter (· < i₁) ∪ {i₁} ⊆ Finset.univ.filter (· < i₂) := by
          intro x hx
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_singleton] at hx ⊢
          rcases hx with hx | rfl
          · exact hx.trans hlt
          · exact hlt
        have hdisj : Disjoint (Finset.univ.filter (· < i₁)) {i₁} := by simp
        have hsum : xOff i₁ + (blocks i₁).len ≤ xOff i₂ := by
          have h := Finset.sum_le_sum_of_subset (f := fun j : Fin m => (blocks j).len) hsub
          rw [Finset.sum_union hdisj, Finset.sum_singleton] at h
          exact h
        have := r₁.isLt; omega
      · have hsub : Finset.univ.filter (· < i₂) ∪ {i₂} ⊆ Finset.univ.filter (· < i₁) := by
          intro x hx
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_singleton] at hx ⊢
          rcases hx with hx | rfl
          · exact hx.trans hgt
          · exact hgt
        have hdisj : Disjoint (Finset.univ.filter (· < i₂)) {i₂} := by simp
        have hsum : xOff i₂ + (blocks i₂).len ≤ xOff i₁ := by
          have h := Finset.sum_le_sum_of_subset (f := fun j : Fin m => (blocks j).len) hsub
          rw [Finset.sum_union hdisj, Finset.sum_singleton] at h
          exact h
        have := r₂.isLt; omega
    subst hi
    congr 1
    exact Fin.ext (by omega)
  let toY : (Σ i : Fin m, Fin (blocks i).len) → Fin total := fun ⟨i, r⟩ =>
    ⟨yOff i + ((blocks i).perm r).val, by
      have hdisj : Disjoint (Finset.univ.filter (fun j => σ j < σ i)) {i} := by simp
      have hsub : Finset.univ.filter (fun j => σ j < σ i) ∪ {i} ⊆ Finset.univ :=
        Finset.subset_univ _
      have hsum : yOff i + (blocks i).len ≤ total := by
        have h := Finset.sum_le_sum_of_subset (f := fun j : Fin m => (blocks j).len) hsub
        rw [Finset.sum_union hdisj, Finset.sum_singleton] at h
        exact h
      have := ((blocks i).perm r).isLt
      omega⟩
  have htoY_inj : Function.Injective toY := by
    rintro ⟨i₁, r₁⟩ ⟨i₂, r₂⟩ h
    have hv : yOff i₁ + ((blocks i₁).perm r₁).val = yOff i₂ + ((blocks i₂).perm r₂).val :=
      congrArg Fin.val h
    have hi : i₁ = i₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne (fun hσ => hne (σ.injective hσ)) with hlt | hgt
      · have hsub : Finset.univ.filter (fun j => σ j < σ i₁) ∪ {i₁} ⊆
            Finset.univ.filter (fun j => σ j < σ i₂) := by
          intro x hx
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_singleton] at hx ⊢
          rcases hx with hx | rfl
          · exact hx.trans hlt
          · exact hlt
        have hdisj : Disjoint (Finset.univ.filter (fun j => σ j < σ i₁)) {i₁} := by simp
        have hsum : yOff i₁ + (blocks i₁).len ≤ yOff i₂ := by
          have h := Finset.sum_le_sum_of_subset (f := fun j : Fin m => (blocks j).len) hsub
          rw [Finset.sum_union hdisj, Finset.sum_singleton] at h
          exact h
        have := ((blocks i₁).perm r₁).isLt; omega
      · have hsub : Finset.univ.filter (fun j => σ j < σ i₂) ∪ {i₂} ⊆
            Finset.univ.filter (fun j => σ j < σ i₁) := by
          intro x hx
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_singleton] at hx ⊢
          rcases hx with hx | rfl
          · exact hx.trans hgt
          · exact hgt
        have hdisj : Disjoint (Finset.univ.filter (fun j => σ j < σ i₂)) {i₂} := by simp
        have hsum : yOff i₂ + (blocks i₂).len ≤ yOff i₁ := by
          have h := Finset.sum_le_sum_of_subset (f := fun j : Fin m => (blocks j).len) hsub
          rw [Finset.sum_union hdisj, Finset.sum_singleton] at h
          exact h
        have := ((blocks i₂).perm r₂).isLt; omega
    subst hi
    congr 1
    exact (blocks i₁).perm.injective (Fin.ext (by omega))
  have hcard : Fintype.card (Σ i : Fin m, Fin (blocks i).len) = Fintype.card (Fin total) := by
    simp [total]
  let eqX : (Σ i : Fin m, Fin (blocks i).len) ≃ Fin total :=
    Equiv.ofBijective toX ((Fintype.bijective_iff_injective_and_card toX).mpr ⟨htoX_inj, hcard⟩)
  let eqY : (Σ i : Fin m, Fin (blocks i).len) ≃ Fin total :=
    Equiv.ofBijective toY ((Fintype.bijective_iff_injective_and_card toY).mpr ⟨htoY_inj, hcard⟩)
  exact ⟨total, eqX.symm.trans eqY⟩

/-- A permutation is layered if it is an inflation of an increasing permutation by non-empty
decreasing permutations (`main.tex` line 287). -/
def IsLayered (p : FinPerm) : Prop :=
  ∃ (m : ℕ) (sizes : Fin m → ℕ),
    (∀ i, 0 < sizes i) ∧
    p = inflatePerm (Equiv.refl (Fin m)) (fun i => decreasingPerm (sizes i))

/-- A permutation is co-layered if it is an inflation of a decreasing permutation by non-empty
increasing permutations (`main.tex` line 290). -/
def IsCoLayered (p : FinPerm) : Prop :=
  ∃ (m : ℕ) (sizes : Fin m → ℕ),
    (∀ i, 0 < sizes i) ∧
    p = inflatePerm (decreasingPerm m).perm (fun i => increasingPerm (sizes i))

/-- List representation of inflating the leftmost element of `σ` by `β`:
the first `β.length` entries are `σ[0] + β[r]`, and each remaining entry `y` of `σ.tail` shifts
up by `β.length - 1` when `y > σ[0]`. -/
@[expose] def inflateLeftmostList (σ β : List ℕ) : List ℕ :=
  match σ with
  | [] => []
  | a :: rest =>
    (β.map fun x => a + x) ++
    (rest.map fun y => if y < a then y else y + (β.length - 1))

/-- Inflating the leftmost element of a non-empty permutation `σ` by a non-empty permutation `β`. -/
noncomputable def inflateLeftmost (σ β : FinPerm) (hσ : 0 < σ.len) (hβ : 0 < β.len) : FinPerm where
  len := β.len + (σ.len - 1)
  perm := Equiv.ofBijective
    (fun i : Fin (β.len + (σ.len - 1)) =>
      if h : i.val < β.len then
        ⟨(σ.perm ⟨0, hσ⟩).val + (β.perm ⟨i.val, h⟩).val, by
          have ha := (σ.perm ⟨0, hσ⟩).isLt
          have hb := (β.perm ⟨i.val, h⟩).isLt
          omega⟩
      else
        let y := (σ.perm ⟨i.val - β.len + 1, by omega⟩).val
        ⟨if y < (σ.perm ⟨0, hσ⟩).val then y else y + (β.len - 1), by
          have hy := (σ.perm ⟨i.val - β.len + 1, by omega⟩).isLt
          have ha := (σ.perm ⟨0, hσ⟩).isLt
          split_ifs <;> omega⟩)
    (Finite.injective_iff_bijective.mp fun i j heq => by
      have hv := congrArg Fin.val heq
      dsimp only at hv
      by_cases hri : i.val < β.len <;> by_cases hrj : j.val < β.len
      · simp only [hri, hrj, ↓reduceDIte] at hv
        have hbe : (β.perm ⟨i.val, hri⟩).val = (β.perm ⟨j.val, hrj⟩).val := by omega
        have h1 := congrArg Fin.val (β.perm.injective (Fin.ext hbe))
        dsimp at h1
        exact Fin.ext h1
      · simp only [hri, hrj, ↓reduceDIte] at hv
        have hb := (β.perm ⟨i.val, hri⟩).isLt
        have hne : (σ.perm ⟨j.val - β.len + 1, by omega⟩).val ≠ (σ.perm ⟨0, hσ⟩).val := fun h => by
          have h1 := congrArg Fin.val (σ.perm.injective (Fin.ext h)); dsimp at h1; omega
        split_ifs at hv <;> omega
      · simp only [hri, hrj, ↓reduceDIte] at hv
        have hb := (β.perm ⟨j.val, hrj⟩).isLt
        have hne : (σ.perm ⟨i.val - β.len + 1, by omega⟩).val ≠ (σ.perm ⟨0, hσ⟩).val := fun h => by
          have h1 := congrArg Fin.val (σ.perm.injective (Fin.ext h)); dsimp at h1; omega
        split_ifs at hv <;> omega
      · simp only [hri, hrj, ↓reduceDIte] at hv
        have hnei : (σ.perm ⟨i.val - β.len + 1, by omega⟩).val ≠ (σ.perm ⟨0, hσ⟩).val := fun h => by
          have h1 := congrArg Fin.val (σ.perm.injective (Fin.ext h)); dsimp at h1; omega
        have hnej : (σ.perm ⟨j.val - β.len + 1, by omega⟩).val ≠ (σ.perm ⟨0, hσ⟩).val := fun h => by
          have h1 := congrArg Fin.val (σ.perm.injective (Fin.ext h)); dsimp at h1; omega
        have hy : (σ.perm ⟨i.val - β.len + 1, by omega⟩).val =
            (σ.perm ⟨j.val - β.len + 1, by omega⟩).val := by
          split_ifs at hv <;> omega
        have h1 := congrArg Fin.val (σ.perm.injective (Fin.ext hy))
        dsimp at h1
        exact Fin.ext (by omega))

/-- The length of `inflateLeftmost σ β` is `β.len + (σ.len - 1)`. -/
@[simp] theorem inflateLeftmost_len (σ β : FinPerm) (hσ : 0 < σ.len) (hβ : 0 < β.len) :
    (inflateLeftmost σ β hσ hβ).len = β.len + (σ.len - 1) := by
  simp [inflateLeftmost]

/-- Evaluating `inflateLeftmost σ β` inside the initial block (`r < β.len`). -/
theorem inflateLeftmost_apply_lt (σ β : FinPerm) (hσ : 0 < σ.len) (hβ : 0 < β.len)
    {r : ℕ} (hr : r < β.len) :
    ((inflateLeftmost σ β hσ hβ).perm
      ⟨r, by rw [inflateLeftmost_len]; omega⟩).val =
      (σ.perm ⟨0, hσ⟩).val + (β.perm ⟨r, hr⟩).val := by
  change (if h : r < β.len then _ else _ : Fin (β.len + (σ.len - 1))).val = _
  simp only [hr, ↓reduceDIte]

/-- Evaluating `inflateLeftmost σ β` outside the initial block (`β.len ≤ r`). -/
theorem inflateLeftmost_apply_ge (σ β : FinPerm) (hσ : 0 < σ.len) (hβ : 0 < β.len)
    {r : ℕ} (hr1 : β.len ≤ r) (hr2 : r < β.len + (σ.len - 1)) :
    ((inflateLeftmost σ β hσ hβ).perm
      ⟨r, by rw [inflateLeftmost_len]; exact hr2⟩).val =
      let y := (σ.perm ⟨r - β.len + 1, by omega⟩).val
      if y < (σ.perm ⟨0, hσ⟩).val then y else y + (β.len - 1) := by
  have hnot : ¬(r < β.len) := by omega
  change (if h : r < β.len then _ else _ : Fin (β.len + (σ.len - 1))).val = _
  simp only [hnot, ↓reduceDIte]

/-- The list representation of `inflateLeftmost σ β` equals `inflateLeftmostList σ.toList
β.toList`. -/
theorem inflateLeftmost_toList (σ β : FinPerm) (hσ : 0 < σ.len) (hβ : 0 < β.len) :
    (inflateLeftmost σ β hσ hβ).toList = inflateLeftmostList σ.toList β.toList := by
  rcases σ with ⟨n, π⟩
  cases n with
  | zero => exact (Nat.lt_irrefl 0 hσ).elim
  | succ m =>
    have htl : (FinPerm.mk (m + 1) π).toList =
        (π ⟨0, hσ⟩).val :: List.ofFn (fun j : Fin m => (π ⟨j.val + 1, by omega⟩).val) := by
      refine List.ext_getElem (by simp [FinPerm.toList]) fun r hr _ => ?_
      cases r <;> simp [FinPerm.toList]
    rw [htl]
    refine List.ext_getElem (by simp [inflateLeftmost_len, inflateLeftmostList]) fun i hi _ => ?_
    have hi' : i < (inflateLeftmost ⟨m + 1, π⟩ β hσ hβ).len := by simpa using hi
    have hi_bm : i < β.len + m := by simpa [inflateLeftmost_len] using hi'
    rw [FinPerm.getElem_toList (inflateLeftmost ⟨m + 1, π⟩ β hσ hβ) i hi']
    simp only [inflateLeftmostList]
    by_cases hlt : i < β.len
    · have hlen1 : i < (β.toList.map fun x => (π ⟨0, hσ⟩).val + x).length := by
        rw [List.length_map, FinPerm.length_toList]; exact hlt
      rw [List.getElem_append_left hlen1, List.getElem_map, FinPerm.getElem_toList]
      exact inflateLeftmost_apply_lt ⟨m + 1, π⟩ β hσ hβ hlt
    · have hlen1 : (β.toList.map fun x => (π ⟨0, hσ⟩).val + x).length ≤ i := by
        rw [List.length_map, FinPerm.length_toList]; omega
      rw [List.getElem_append_right hlen1, List.getElem_map]
      simp only [List.length_map, FinPerm.length_toList, List.getElem_ofFn]
      exact inflateLeftmost_apply_ge ⟨m + 1, π⟩ β hσ hβ (by omega) hi_bm

/-- Computing `inflateLeftmostList` is polynomial-time. -/
theorem computableInPolyTime_inflateLeftmostList :
    ComputableInPolyTime (fun p : List ℕ × List ℕ => inflateLeftmostList p.1 p.2)
      (encPair (encList encNat) (encList encNat)) (encList encNat) := by
  have hrec : (fun p : List ℕ × List ℕ => inflateLeftmostList p.1 p.2) =
      fun p => if p.1.isEmpty then []
        else
          (p.2.map fun x => p.1.headD 0 + x) ++
          (p.1.tail.map fun y => if y < p.1.headD 0 then y else y + (p.2.length - 1)) := by
    funext ⟨l₁, l₂⟩; cases l₁ <;> rfl
  rw [hrec]
  polytime

end Papers.arxiv_2601_05166

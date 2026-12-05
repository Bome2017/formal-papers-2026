module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnd Hartmanns, Robert Modderman, "Path
   Abstraction for Markov Reward Models", arXiv:2608.25139, https://arxiv.org/abs/2608.25139.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Computability.Language
public import Mathlib.Data.Set.Card
public import Mathlib.InformationTheory.Coding.PrefixFree

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Infix
import Mathlib.Data.Set.Pairwise.Basic

/-!
# Languages, Factor Occurrences, and the Reduction Operator

Formalization of Section 2.1 ("Languages and Combinatorics on Words") of Hartmanns and Modderman,
"Path Abstraction for Markov Reward Models" (`arXiv:2608.25139`).

## Main definitions

* `letterLang`, `allLetters`, `kplus`: single-letter languages and Kleene plus on `Language α`.
* `pathConcat`: path concatenation `K ⋆ L = K · tail(L)`.
* `IsStrictPrefix`, `prefixMin`, `IsPrefixCode`: strict prefix order, prefix-minimal part `L_⊥`,
  and prefix codes.
* `factorOcc`: number of factor occurrences `|x|_{x'}`.
* `red`, `redPreimage`: word reduction operator `red(A, x)` and inverse image `red(A)⁻¹(L)`.

## Main results

* `prefixMin_eq_self_iff_isPrefixFree`: equivalence between `L = L_⊥` and
  `InformationTheory.IsPrefixFree L`.
* `redPreimage_pair`: 4-case characterization of `red(A)⁻¹({ab})`.
* `pathConcat_prefixMin_redPreimage`, `prefixMin_redPreimage_le_right`,
  `prefixMin_redPreimage_le_left`, and `pathConcatEquiv`: Theorem 1.
* `prefixMin_redPreimage_eq_biSup`, `pairwiseDisjoint_prefixMin_redPreimage`, and
  `redUnionEquiv`: Theorem 2.
-/

public section

open scoped Computability

namespace Papers.arxiv_2608_25139

section Languages

variable {α : Type*}

/-- The language of 1-letter words with letters in `A ⊆ α`. -/
def letterLang (A : Set α) : Language α :=
  {w | ∃ a ∈ A, w = [a]}

/-- The language of all 1-letter words over `α`. -/
def allLetters : Language α :=
  letterLang Set.univ

/-- The Kleene plus `L⁺ = ⨆_{n ≥ 1} L^n` of a language `L`. -/
def kplus (L : Language α) : Language α :=
  ⨆ n : ℕ, L ^ (n + 1)

/-- `x'` is a strict prefix of `x` (`x' < x` in the prefix order). -/
def IsStrictPrefix (x' x : List α) : Prop :=
  x' <+: x ∧ x' ≠ x

/-- The tail image `tail(L) = {tail(v) | v ∈ L}` of a language `L`. -/
def tailLang (L : Language α) : Language α :=
  {w | ∃ v ∈ L, v.tail = w}

/-- Path concatenation `K ⋆ L = K (tail L)`. -/
def pathConcat (K L : Language α) : Language α :=
  K * tailLang L

/-- The prefix-minimal part `L_⊥` of a language `L`. -/
def prefixMin (L : Language α) : Language α :=
  {x | x ∈ L ∧ ∀ x', IsStrictPrefix x' x → x' ∉ L}

/-- A language `L` is a prefix code if it coincides with its prefix-minimal part `L = L_⊥`. -/
def IsPrefixCode (L : Language α) : Prop :=
  L = prefixMin L

/-- Number of factor occurrences `|x|_{x'} = |{(y, z) | x = y x' z}|`. -/
noncomputable def factorOcc (x x' : List α) : ℕ :=
  Set.ncard {p : List α × List α | p.1 ++ x' ++ p.2 = x}

theorem mem_letterLang {A : Set α} {w : List α} :
    w ∈ letterLang A ↔ ∃ a ∈ A, w = [a] := Iff.rfl

@[simp]
theorem singleton_mem_letterLang {A : Set α} {a : α} :
    [a] ∈ letterLang A ↔ a ∈ A := by
  change (∃ b ∈ A, [a] = [b]) ↔ a ∈ A
  constructor
  · rintro ⟨b, hb, h⟩; cases h; exact hb
  · intro ha; exact ⟨a, ha, rfl⟩

theorem mem_allLetters {w : List α} :
    w ∈ (allLetters : Language α) ↔ ∃ a : α, w = [a] := by
  change (∃ a ∈ (Set.univ : Set α), w = [a]) ↔ ∃ a : α, w = [a]
  simp

theorem mem_kplus {L : Language α} {w : List α} :
    w ∈ kplus L ↔ ∃ n : ℕ, w ∈ L ^ (n + 1) :=
  Language.mem_iSup

theorem kplus_eq_mul_kstar (L : Language α) : kplus L = L * L∗ := by
  ext w
  rw [mem_kplus, Language.kstar_eq_iSup_pow, Language.mul_iSup, Language.mem_iSup]
  simp only [pow_succ']

theorem mem_pow_letterLang {A : Set α} {n : ℕ} {w : List α} :
    w ∈ letterLang A ^ n ↔ w.length = n ∧ ∀ a ∈ w, a ∈ A := by
  induction n generalizing w with
  | zero =>
    simp only [pow_zero, Language.mem_one, List.length_eq_zero_iff]
    constructor
    · rintro rfl; exact ⟨rfl, by simp⟩
    · exact And.left
  | succ n ih =>
    rw [pow_succ', Language.mem_mul]
    constructor
    · rintro ⟨u, hu, v, hv, rfl⟩
      rcases hu with ⟨a, ha, rfl⟩
      rcases ih.mp hv with ⟨hvlen, hvmem⟩
      refine ⟨by simp [hvlen], fun b hb ↦ ?_⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ha
      · exact hvmem b hb
    · rintro ⟨hlen, hmem⟩
      cases w with
      | nil => simp at hlen
      | cons a v =>
        refine ⟨[a], ⟨a, hmem a List.mem_cons_self, rfl⟩, v, ih.mpr ⟨?_, ?_⟩, rfl⟩
        · simpa using hlen
        · exact fun b hb ↦ hmem b (List.mem_cons_of_mem a hb)

theorem mem_kstar_letterLang {A : Set α} {w : List α} :
    w ∈ (letterLang A)∗ ↔ ∀ a ∈ w, a ∈ A := by
  rw [Language.kstar_eq_iSup_pow, Language.mem_iSup]
  constructor
  · rintro ⟨n, hn⟩; exact (mem_pow_letterLang.mp hn).2
  · intro h; exact ⟨w.length, mem_pow_letterLang.mpr ⟨rfl, h⟩⟩

theorem mem_pow_allLetters {n : ℕ} {w : List α} :
    w ∈ (allLetters : Language α) ^ n ↔ w.length = n := by
  simp [allLetters, mem_pow_letterLang]

theorem mem_pathConcat {K L : Language α} {w : List α} :
    w ∈ pathConcat K L ↔ ∃ u ∈ K, ∃ v ∈ L, u ++ v.tail = w := by
  rw [pathConcat, Language.mem_mul]
  constructor
  · rintro ⟨u, hu, t, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨u, hu, v, hv, rfl⟩
  · rintro ⟨u, hu, v, hv, rfl⟩; exact ⟨u, hu, v.tail, ⟨v, hv, rfl⟩, rfl⟩

theorem isStrictPrefix_iff_prefix_length_lt {x' x : List α} :
    IsStrictPrefix x' x ↔ x' <+: x ∧ x'.length < x.length := by
  constructor
  · rintro ⟨hp, hne⟩
    refine ⟨hp, lt_of_le_of_ne hp.length_le fun hlen ↦ hne ?_⟩
    rcases hp with ⟨t, rfl⟩
    have htlen : t.length = 0 := by
      have hlen' : x'.length + t.length = x'.length := by simpa using hlen.symm
      omega
    have ht : t = [] := List.eq_nil_of_length_eq_zero htlen
    simp [ht]
  · rintro ⟨hp, hlt⟩
    exact ⟨hp, fun h ↦ by subst h; exact lt_irrefl _ hlt⟩

theorem mem_prefixMin {L : Language α} {x : List α} :
    x ∈ prefixMin L ↔ x ∈ L ∧ ∀ x', IsStrictPrefix x' x → x' ∉ L := Iff.rfl

theorem prefixMin_le (L : Language α) : prefixMin L ≤ L :=
  fun _ hx ↦ hx.1

theorem isPrefixFree_prefixMin (L : Language α) :
    InformationTheory.IsPrefixFree (prefixMin L) := by
  intro x hx y hy hxy
  by_contra hne
  exact hy.2 x ⟨hxy, hne⟩ hx.1

theorem prefixMin_eq_self_of_isPrefixFree {L : Language α}
    (hL : InformationTheory.IsPrefixFree L) : prefixMin L = L := by
  ext x
  refine ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, fun x' hx' hx'L ↦ hx'.2 (hL x' hx'L x hx hx'.1)⟩⟩

theorem prefixMin_eq_self_iff_isPrefixFree (L : Language α) :
    prefixMin L = L ↔ InformationTheory.IsPrefixFree L :=
  ⟨fun h ↦ h ▸ isPrefixFree_prefixMin L, prefixMin_eq_self_of_isPrefixFree⟩

theorem isPrefixCode_iff_isPrefixFree (L : Language α) :
    IsPrefixCode L ↔ InformationTheory.IsPrefixFree L := by
  rw [IsPrefixCode, eq_comm, prefixMin_eq_self_iff_isPrefixFree]

@[simp]
theorem prefixMin_idem (L : Language α) : prefixMin (prefixMin L) = prefixMin L :=
  prefixMin_eq_self_of_isPrefixFree (isPrefixFree_prefixMin L)

@[simp]
theorem prefixMin_zero : prefixMin (0 : Language α) = 0 := by
  ext x
  exact ⟨fun hx ↦ hx.1, fun hx ↦ hx.elim⟩

@[simp]
theorem prefixMin_singleton (w : List α) : prefixMin ({w} : Language α) = {w} := by
  apply prefixMin_eq_self_of_isPrefixFree
  intro x hx y hy _
  have hx' : x = w := hx
  have hy' : y = w := hy
  rw [hx', hy']

theorem exists_prefixMin_prefix {L : Language α} {x : List α} (hx : x ∈ L) :
    ∃ y ∈ prefixMin L, y <+: x := by
  classical
  induction hn : x.length using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    by_cases hmin : ∀ x', IsStrictPrefix x' x → x' ∉ L
    · exact ⟨x, ⟨hx, hmin⟩, List.prefix_rfl⟩
    · push Not at hmin
      rcases hmin with ⟨x', hx'p, hx'L⟩
      have hlt : x'.length < n := hn ▸ (isStrictPrefix_iff_prefix_length_lt.mp hx'p).2
      obtain ⟨y, hymin, hyx'⟩ := ih x'.length hlt hx'L rfl
      exact ⟨y, hymin, hyx'.trans hx'p.1⟩

private theorem injOn_fst_length (x x' : List α) :
    Set.InjOn (fun p : List α × List α ↦ p.1.length)
      {p : List α × List α | p.1 ++ x' ++ p.2 = x} := by
  rintro ⟨y₁, z₁⟩ h₁ ⟨y₂, z₂⟩ h₂ hlen
  dsimp only at h₁ h₂ hlen
  have h₁' : y₁ ++ (x' ++ z₁) = x := by simpa [List.append_assoc] using h₁
  have h₂' : y₂ ++ (x' ++ z₂) = x := by simpa [List.append_assoc] using h₂
  have hy : y₁ = y₂ := by
    have ht₁ : x.take y₁.length = y₁ := by rw [← h₁', List.take_left]
    have ht₂ : x.take y₂.length = y₂ := by rw [← h₂', List.take_left]
    rw [← ht₁, hlen, ht₂]
  subst hy
  have hz : z₁ = z₂ := List.append_cancel_left (List.append_cancel_left (h₁'.trans h₂'.symm))
  exact Prod.ext rfl hz

/-- The set of factor-occurrence decompositions `{ (y, z) | y ++ x' ++ z = x }` is finite. -/
theorem finite_factorDecomp (x x' : List α) :
    {p : List α × List α | p.1 ++ x' ++ p.2 = x}.Finite := by
  refine Set.Finite.of_finite_image (f := fun p : List α × List α ↦ p.1.length) ?_
    (injOn_fst_length x x')
  refine (Finset.range (x.length + 1)).finite_toSet.subset ?_
  rintro _ ⟨⟨y, z⟩, h, rfl⟩
  have hlen : y.length ≤ x.length := by
    have h1 := congrArg List.length h
    simp only [List.length_append] at h1
    omega
  exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hlen))

/-- Index-filtering characterization of `factorOcc x x'`. -/
theorem factorOcc_eq_card_filter (x x' : List α) [DecidablePred (fun k ↦ x' <+: x.drop k)] :
    factorOcc x x' = ((Finset.range (x.length + 1)).filter (fun k ↦ x' <+: x.drop k)).card := by
  classical
  have hS : {p : List α × List α | p.1 ++ x' ++ p.2 = x}.Finite := finite_factorDecomp x x'
  rw [factorOcc, Set.ncard_eq_toFinset_card _ hS]
  have hinj : Set.InjOn (fun p : List α × List α ↦ p.1.length) (hS.toFinset : Set _) := by
    rw [hS.coe_toFinset]
    exact injOn_fst_length x x'
  rw [← Finset.card_image_of_injOn hinj]
  congr 1
  ext k
  simp only [Finset.mem_image, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_filter,
    Finset.mem_range]
  constructor
  · rintro ⟨⟨y, z⟩, h, rfl⟩
    have hlen : y.length ≤ x.length := by
      have h1 := congrArg List.length h
      simp only [List.length_append] at h1
      omega
    refine ⟨Nat.lt_succ_of_le hlen, ⟨z, ?_⟩⟩
    have h' : y ++ (x' ++ z) = x := by simpa [List.append_assoc] using h
    rw [← h', List.drop_left]
  · rintro ⟨hk, ⟨z, hz⟩⟩
    refine ⟨(x.take k, z), ?_, List.length_take_of_le (by omega)⟩
    rw [List.append_assoc, hz, List.take_append_drop]

theorem factorOcc_pos_iff_isInfix (x x' : List α) :
    0 < factorOcc x x' ↔ x' <:+: x := by
  rw [factorOcc, Set.ncard_pos (finite_factorDecomp x x')]
  constructor
  · rintro ⟨⟨y, z⟩, h⟩; exact ⟨y, z, h⟩
  · rintro ⟨y, z, h⟩; exact ⟨(y, z), h⟩

theorem factorOcc_pos_of_isPrefix {x x' : List α} (h : x' <+: x) :
    0 < factorOcc x x' :=
  (factorOcc_pos_iff_isInfix x x').mpr h.isInfix

@[simp]
theorem factorOcc_nil_right (x : List α) : factorOcc x [] = x.length + 1 := by
  classical
  rw [factorOcc_eq_card_filter]
  simp

theorem factorOcc_eq_zero_of_length_lt {x x' : List α} (h : x.length < x'.length) :
    factorOcc x x' = 0 := by
  by_contra hne
  obtain ⟨y, z, hyz⟩ := (factorOcc_pos_iff_isInfix x x').mp (Nat.pos_of_ne_zero hne)
  have h1 := congrArg List.length hyz
  simp only [List.length_append] at h1
  omega

theorem factorOcc_cons (a : α) (t x' : List α) :
    factorOcc (a :: t) x' =
      (by classical exact if x' <+: a :: t then 1 else 0) + factorOcc t x' := by
  classical
  rw [factorOcc_eq_card_filter, factorOcc_eq_card_filter]
  have hsplit :
      (Finset.range ((a :: t).length + 1)).filter (fun k ↦ x' <+: (a :: t).drop k) =
        (if x' <+: a :: t then {0} else ∅) ∪
          ((Finset.range (t.length + 1)).filter (fun k ↦ x' <+: t.drop k)).image Nat.succ := by
    ext k
    cases k with
    | zero =>
      simp only [Finset.mem_filter, Finset.mem_range, List.length_cons, Nat.zero_lt_succ,
        true_and, List.drop_zero, Finset.mem_union, Finset.mem_image, Nat.succ_ne_zero,
        and_false, exists_false, or_false]
      split_ifs with h <;> simp [h]
    | succ k =>
      simp only [Finset.mem_filter, Finset.mem_range, List.length_cons, Nat.succ_lt_succ_iff,
        List.drop_succ_cons, Finset.mem_union, Finset.mem_image, Nat.succ_inj, exists_eq_right]
      split_ifs <;> simp
  rw [hsplit, Finset.card_union_of_disjoint, Finset.card_image_of_injective _ Nat.succ_injective]
  · split_ifs <;> simp
  · rw [Finset.disjoint_left]
    intro k hk₁ hk₂
    simp only [Finset.mem_image] at hk₂
    rcases hk₂ with ⟨m, _, rfl⟩
    split_ifs at hk₁ <;> simp at hk₁

theorem factorOcc_singleton_eq_count [DecidableEq α] (x : List α) (a : α) :
    factorOcc x [a] = x.count a := by
  induction x with
  | nil => simp [factorOcc_eq_zero_of_length_lt]
  | cons b t ih =>
    rw [factorOcc_cons b t [a], ih, List.count_cons]
    have hpre : ([a] <+: b :: t) ↔ b = a := by
      constructor
      · rintro ⟨r, hr⟩; cases hr; rfl
      · rintro rfl; exact ⟨t, rfl⟩
    by_cases hba : b = a
    · simp [hba, Nat.add_comm]
    · have hne : (b == a) = false := beq_eq_false_iff_ne.mpr hba
      simp [hpre, hba, hne]

theorem sum_factorOcc_singleton [Fintype α] (x : List α) :
    ∑ a : α, factorOcc x [a] = x.length := by
  classical
  simp_rw [factorOcc_singleton_eq_count]
  induction x with
  | nil => simp
  | cons b t ih =>
    simp only [List.count_cons, Finset.sum_add_distrib, ih, List.length_cons]
    have h1 : ∑ a : α, (if (b == a) = true then 1 else 0) = 1 := by
      simp [beq_iff_eq]
    rw [h1, Nat.add_comm]

theorem factorOcc_cons_cons_pair (a b i j : α) (t : List α) :
    factorOcc (a :: b :: t) [i, j] =
      (by classical exact if a = i ∧ b = j then 1 else 0) + factorOcc (b :: t) [i, j] := by
  classical
  rw [factorOcc_cons a (b :: t) [i, j]]
  have hpre : ([i, j] <+: a :: b :: t) ↔ a = i ∧ b = j := by
    constructor
    · rintro ⟨r, hr⟩; cases hr; exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩; exact ⟨t, rfl⟩
  simp [hpre]

theorem factorOcc_pair_eq_card_range (x : List α) (i j : α)
    [DecidablePred (fun k ↦ [i, j] <+: x.drop k)] :
    factorOcc x [i, j] =
      ((Finset.range (x.length - 1)).filter (fun k ↦ [i, j] <+: x.drop k)).card := by
  classical
  rw [factorOcc_eq_card_filter]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨_, hpre⟩
    refine ⟨?_, hpre⟩
    have hle := hpre.length_le
    simp only [List.length_cons, List.length_nil, List.length_drop] at hle
    omega
  · rintro ⟨hk, hpre⟩
    exact ⟨by omega, hpre⟩

theorem factorOcc_replicate (a : α) (n m : ℕ) :
    factorOcc (List.replicate n a) (List.replicate m a) = if m ≤ n then n - m + 1 else 0 := by
  classical
  rw [factorOcc_eq_card_filter]
  simp only [List.length_replicate, List.drop_replicate]
  have hpre : ∀ k, List.replicate m a <+: List.replicate (n - k) a ↔ m ≤ n - k := by
    intro k
    constructor
    · intro h; simpa using h.length_le
    · intro h
      refine ⟨List.replicate (n - k - m) a, ?_⟩
      rw [← List.replicate_add, Nat.add_sub_cancel' h]
  simp_rw [hpre]
  split_ifs with hmn
  · have hset :
        (Finset.range (n + 1)).filter (fun k ↦ m ≤ n - k) = Finset.range (n - m + 1) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hset, Finset.card_range]
  · have hset : (Finset.range (n + 1)).filter (fun k ↦ m ≤ n - k) = ∅ := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
      omega
    rw [hset, Finset.card_empty]

/-! ### Reduction operator `red` -/

/-- The word reduction operator `red(A, x)` collapsing maximal factors in `A⁺` to their first
letter. -/
noncomputable def red (A : Set α) : List α → List α
  | [] => []
  | [a] => [a]
  | a :: b :: x => by
    classical
    exact if a ∈ A ∧ b ∈ A then red A (a :: x) else a :: red A (b :: x)
termination_by l => l.length

/-- Inverse image of a language under `red A`, viewed as a `Language α`. -/
def redPreimage (A : Set α) (L : Language α) : Language α :=
  {w | red A w ∈ L}

@[simp]
theorem mem_redPreimage {A : Set α} {L : Language α} {w : List α} :
    w ∈ redPreimage A L ↔ red A w ∈ L := Iff.rfl

theorem mem_redPreimage_singleton {A : Set α} {x w : List α} :
    w ∈ redPreimage A {x} ↔ red A w = x := Iff.rfl

@[simp]
theorem red_nil (A : Set α) : red A [] = [] := by
  rw [red]

@[simp]
theorem red_singleton (A : Set α) (a : α) : red A [a] = [a] := by
  rw [red]

theorem red_cons_cons_of_mem {A : Set α} {a b : α} (ha : a ∈ A) (hb : b ∈ A) (x : List α) :
    red A (a :: b :: x) = red A (a :: x) := by
  rw [red]
  simp [ha, hb]

theorem red_cons_cons_of_not_mem {A : Set α} {a b : α} (h : ¬(a ∈ A ∧ b ∈ A)) (x : List α) :
    red A (a :: b :: x) = a :: red A (b :: x) := by
  rw [red]
  simp [h]

/-- Every letter appearing in `red A w` also appears in `w`. -/
theorem mem_of_mem_red (A : Set α) (w : List α) {c : α} (hc : c ∈ red A w) : c ∈ w := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    match w with
    | [] => simp at hc
    | [a] => simpa using hc
    | a :: b :: t =>
      by_cases hab : a ∈ A ∧ b ∈ A
      · rw [red_cons_cons_of_mem hab.1 hab.2] at hc
        have hc' := ih (a :: t).length (by simp [← hn]) (a :: t) hc rfl
        rcases List.mem_cons.mp hc' with rfl | ht
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem a (List.mem_cons_of_mem b ht)
      · rw [red_cons_cons_of_not_mem hab] at hc
        rcases List.mem_cons.mp hc with rfl | ht
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem a (ih (b :: t).length (by simp [← hn]) (b :: t) ht rfl)

/-- Inserting a letter `s` not occurring in `w` does not affect `red A w`. -/
theorem red_insert_eq_of_not_mem {A : Set α} {s : α} {w : List α} (hw : s ∉ w) :
    red (insert s A) w = red A w := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    match w with
    | [] => simp
    | [a] => simp
    | a :: b :: t =>
      have ha_ne : a ≠ s := fun h ↦ hw (h ▸ List.mem_cons_self)
      have hb_ne : b ≠ s := fun h ↦ hw (h ▸ List.mem_cons_of_mem a List.mem_cons_self)
      have hiff : (a ∈ insert s A ∧ b ∈ insert s A) ↔ (a ∈ A ∧ b ∈ A) := by
        simp [Set.mem_insert_iff, ha_ne, hb_ne]
      by_cases hab : a ∈ A ∧ b ∈ A
      · have hab' : a ∈ insert s A ∧ b ∈ insert s A := hiff.mpr hab
        rw [red_cons_cons_of_mem hab'.1 hab'.2, red_cons_cons_of_mem hab.1 hab.2]
        refine ih (a :: t).length (by simp [← hn]) (fun h ↦ hw ?_) rfl
        rcases List.mem_cons.mp h with rfl | ht
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem a (List.mem_cons_of_mem b ht)
      · have hab' : ¬(a ∈ insert s A ∧ b ∈ insert s A) := fun h ↦ hab (hiff.mp h)
        rw [red_cons_cons_of_not_mem hab', red_cons_cons_of_not_mem hab]
        congr 1
        exact ih (b :: t).length (by simp [← hn]) (fun h ↦ hw (List.mem_cons_of_mem a h)) rfl

theorem red_empty (x : List α) : red (∅ : Set α) x = x := by
  induction hn : x.length using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    match x with
    | [] => simp
    | [a] => simp
    | a :: b :: t =>
      rw [red_cons_cons_of_not_mem (by simp)]
      congr 1
      exact ih (b :: t).length (by simp [← hn]) (b :: t) rfl

theorem red_length_le (A : Set α) (x : List α) : (red A x).length ≤ x.length := by
  induction hn : x.length using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    match x with
    | [] => simp
    | [a] => simp [← hn]
    | a :: b :: t =>
      by_cases hab : a ∈ A ∧ b ∈ A
      · rw [red_cons_cons_of_mem hab.1 hab.2]
        have h1 := ih (a :: t).length (by simp [← hn]) (a :: t) rfl
        simp only [List.length_cons] at h1 hn
        omega
      · rw [red_cons_cons_of_not_mem hab]
        have h1 := ih (b :: t).length (by simp [← hn]) (b :: t) rfl
        simp only [List.length_cons] at h1 hn ⊢
        omega

@[simp]
theorem red_eq_nil_iff (A : Set α) (x : List α) : red A x = [] ↔ x = [] := by
  induction hn : x.length using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    match x with
    | [] => simp
    | [a] => simp
    | a :: b :: t =>
      by_cases hab : a ∈ A ∧ b ∈ A
      · rw [red_cons_cons_of_mem hab.1 hab.2, ih (a :: t).length (by simp [← hn]) (a :: t) rfl]
        simp
      · rw [red_cons_cons_of_not_mem hab]
        simp

theorem head?_red (A : Set α) (x : List α) : (red A x).head? = x.head? := by
  induction hn : x.length using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    match x with
    | [] => simp
    | [a] => simp
    | a :: b :: t =>
      by_cases hab : a ∈ A ∧ b ∈ A
      · rw [red_cons_cons_of_mem hab.1 hab.2]
        simpa using ih (a :: t).length (by simp [← hn]) (a :: t) rfl
      · rw [red_cons_cons_of_not_mem hab]
        simp

theorem red_cons_eq_cons (A : Set α) (a : α) (x : List α) :
    ∃ t, red A (a :: x) = a :: t := by
  have h := head?_red A (a :: x)
  cases hr : red A (a :: x) with
  | nil => simp [hr] at h
  | cons c t =>
    simp only [hr, List.head?_cons, Option.some.injEq] at h
    exact ⟨t, by rw [h]⟩

private theorem getLast?_red_mem_iff (A : Set α) (x : List α) :
    (∃ c, (red A x).getLast? = some c ∧ c ∈ A) ↔ (∃ c, x.getLast? = some c ∧ c ∈ A) := by
  induction hn : x.length using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    match x with
    | [] => simp
    | [a] => simp
    | a :: b :: t =>
      by_cases hab : a ∈ A ∧ b ∈ A
      · rw [red_cons_cons_of_mem hab.1 hab.2, ih (a :: t).length (by simp [← hn]) (a :: t) rfl]
        cases t with
        | nil => simp [hab.1, hab.2]
        | cons d u => simp [List.getLast?_cons_cons]
      · rw [red_cons_cons_of_not_mem hab]
        have hne : red A (b :: t) ≠ [] := by simp
        rw [List.getLast?_cons_of_ne_nil hne, ih (b :: t).length (by simp [← hn]) (b :: t) rfl]
        simp [List.getLast?_cons_cons]

private theorem getLast?_red_eq_of_not_mem (A : Set α) {x : List α} {c : α}
    (hx : x.getLast? = some c) (hc : c ∉ A) :
    (red A x).getLast? = some c := by
  induction hn : x.length using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    match x with
    | [] => simp at hx
    | [a] => simpa using hx
    | a :: b :: t =>
      by_cases hab : a ∈ A ∧ b ∈ A
      · rw [red_cons_cons_of_mem hab.1 hab.2]
        cases t with
        | nil =>
          simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hx
          exact absurd (hx ▸ hab.2) hc
        | cons d u =>
          exact ih (a :: d :: u).length (by simp [← hn])
            (by simpa [List.getLast?_cons_cons] using hx) rfl
      · rw [red_cons_cons_of_not_mem hab]
        have hne : red A (b :: t) ≠ [] := by simp
        rw [List.getLast?_cons_of_ne_nil hne]
        exact ih (b :: t).length (by simp [← hn])
          (by simpa [List.getLast?_cons_cons] using hx) rfl

/-- Appending a letter `b ∈ A` to a word ending in `A` is absorbed by `red A`. -/
theorem red_append_singleton_of_mem {A : Set α} {u : List α} {b : α}
    (hu : ∃ c, u.getLast? = some c ∧ c ∈ A) (hb : b ∈ A) :
    red A (u ++ [b]) = red A u := by
  induction hn : u.length using Nat.strong_induction_on generalizing u with
  | ind n ih =>
    match u with
    | [] => simp at hu
    | [a] =>
      rcases hu with ⟨c, hc, hcA⟩
      simp only [List.getLast?_singleton, Option.some.injEq] at hc
      subst hc
      exact red_cons_cons_of_mem hcA hb []
    | a :: c :: t =>
      have h1 : (a :: c :: t) ++ [b] = a :: c :: (t ++ [b]) := rfl
      rw [h1]
      by_cases hac : a ∈ A ∧ c ∈ A
      · rw [red_cons_cons_of_mem hac.1 hac.2, red_cons_cons_of_mem hac.1 hac.2]
        have hu' : ∃ d, (a :: t).getLast? = some d ∧ d ∈ A := by
          cases t with
          | nil => exact ⟨a, by simp, hac.1⟩
          | cons e w => simpa [List.getLast?_cons_cons] using hu
        simpa using ih (a :: t).length (by simp [← hn]) hu' rfl
      · rw [red_cons_cons_of_not_mem hac, red_cons_cons_of_not_mem hac]
        have hu' : ∃ d, (c :: t).getLast? = some d ∧ d ∈ A := by
          simpa [List.getLast?_cons_cons] using hu
        congr 1
        simpa using ih (c :: t).length (by simp [← hn]) hu' rfl

/-- Appending a letter `b` when not both `u.getLast?` and `b` lie in `A` appends `b` to
`red A u`. -/
theorem red_append_singleton_of_not_mem {A : Set α} {u : List α} {b : α}
    (h : ¬((∃ c, u.getLast? = some c ∧ c ∈ A) ∧ b ∈ A)) :
    red A (u ++ [b]) = red A u ++ [b] := by
  induction hn : u.length using Nat.strong_induction_on generalizing u with
  | ind n ih =>
    match u with
    | [] => simp
    | [a] =>
      have hab : ¬(a ∈ A ∧ b ∈ A) := fun hab ↦ h ⟨⟨a, by simp, hab.1⟩, hab.2⟩
      simpa using red_cons_cons_of_not_mem hab []
    | a :: c :: t =>
      have h1 : (a :: c :: t) ++ [b] = a :: c :: (t ++ [b]) := rfl
      rw [h1]
      by_cases hac : a ∈ A ∧ c ∈ A
      · rw [red_cons_cons_of_mem hac.1 hac.2, red_cons_cons_of_mem hac.1 hac.2]
        have h' : ¬((∃ d, (a :: t).getLast? = some d ∧ d ∈ A) ∧ b ∈ A) := by
          rintro ⟨⟨d, hd, hdA⟩, hbA⟩
          cases t with
          | nil => exact h ⟨⟨c, by simp, hac.2⟩, hbA⟩
          | cons e w => exact h ⟨⟨d, by simpa [List.getLast?_cons_cons] using hd, hdA⟩, hbA⟩
        simpa using ih (a :: t).length (by simp [← hn]) h' rfl
      · rw [red_cons_cons_of_not_mem hac, red_cons_cons_of_not_mem hac]
        have h' : ¬((∃ d, (c :: t).getLast? = some d ∧ d ∈ A) ∧ b ∈ A) := by
          rintro ⟨⟨d, hd, hdA⟩, hbA⟩
          exact h ⟨⟨d, by simpa [List.getLast?_cons_cons] using hd, hdA⟩, hbA⟩
        have hrec := ih (c :: t).length (by simp [← hn]) h' rfl
        simpa using congrArg (a :: ·) hrec

/-- `red A` is monotone with respect to the prefix order. -/
theorem red_isPrefix_mono (A : Set α) {u v : List α} (h : u <+: v) :
    red A u <+: red A v := by
  rcases h with ⟨w, rfl⟩
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w b ih =>
    rw [← List.append_assoc]
    by_cases hcond : (∃ c, (u ++ w).getLast? = some c ∧ c ∈ A) ∧ b ∈ A
    · rw [red_append_singleton_of_mem hcond.1 hcond.2]
      exact ih
    · rw [red_append_singleton_of_not_mem hcond]
      exact ih.trans (List.prefix_append _ _)

/-- Discrete intermediate value property: every prefix of `red A w` is the image of some prefix
of `w`. -/
theorem exists_prefix_red_eq (A : Set α) {w y : List α} (hy : y <+: red A w) :
    ∃ u, u <+: w ∧ red A u = y := by
  induction w using List.reverseRecOn with
  | nil =>
    simp only [red_nil, List.prefix_nil] at hy
    exact ⟨[], List.prefix_rfl, by simp [hy]⟩
  | append_singleton u b ih =>
    by_cases hcond : (∃ c, u.getLast? = some c ∧ c ∈ A) ∧ b ∈ A
    · rw [red_append_singleton_of_mem hcond.1 hcond.2] at hy
      obtain ⟨p, hp, hred⟩ := ih hy
      exact ⟨p, hp.trans (List.prefix_append u [b]), hred⟩
    · rw [red_append_singleton_of_not_mem hcond] at hy
      by_cases hlen : y.length ≤ (red A u).length
      · have hyu : y <+: red A u := (List.isPrefix_append_of_length hlen).mp hy
        obtain ⟨p, hp, hred⟩ := ih hyu
        exact ⟨p, hp.trans (List.prefix_append u [b]), hred⟩
      · have hle : y.length ≤ (red A u ++ [b]).length := hy.length_le
        have hy' : red A u ++ [b] = y := by
          rcases hy with ⟨r, hr⟩
          have hrlen : r.length = 0 := by
            have h1 := congrArg List.length hr
            simp only [List.length_append, List.length_singleton] at h1 hle
            omega
          have hr0 : r = [] := List.eq_nil_of_length_eq_zero hrlen
          simpa [hr0] using hr.symm
        exact ⟨u ++ [b], List.prefix_rfl, by
          rw [red_append_singleton_of_not_mem hcond, hy']⟩

/-- Junction lemma: if `u` and `a` cannot collapse into a single `A`-run, then `red A` distributes
over `u ++ a :: v`. -/
theorem red_append_cons_of_not_both (A : Set α) (u v : List α) (a : α)
    (h : ∀ c, u.getLast? = some c → ¬(c ∈ A ∧ a ∈ A)) :
    red A (u ++ a :: v) = red A u ++ red A (a :: v) := by
  induction hn : u.length using Nat.strong_induction_on generalizing u with
  | ind n ih =>
    match u with
    | [] => simp
    | [c] =>
      have hca : ¬(c ∈ A ∧ a ∈ A) := h c (by simp)
      simpa using red_cons_cons_of_not_mem hca v
    | c₁ :: c₂ :: u' =>
      have h1 : (c₁ :: c₂ :: u') ++ a :: v = c₁ :: c₂ :: (u' ++ a :: v) := rfl
      rw [h1]
      by_cases hc : c₁ ∈ A ∧ c₂ ∈ A
      · rw [red_cons_cons_of_mem hc.1 hc.2, red_cons_cons_of_mem hc.1 hc.2]
        have h' : ∀ c, (c₁ :: u').getLast? = some c → ¬(c ∈ A ∧ a ∈ A) := by
          intro c hc'
          cases u' with
          | nil =>
            have ha : a ∉ A := fun haA ↦ h c₂ (by simp) ⟨hc.2, haA⟩
            exact fun hboth ↦ ha hboth.2
          | cons d u'' =>
            exact h c (by simpa [List.getLast?_cons_cons] using hc')
        simpa using ih (c₁ :: u').length (by simp [← hn]) (c₁ :: u') h' rfl
      · rw [red_cons_cons_of_not_mem hc, red_cons_cons_of_not_mem hc]
        have h' : ∀ c, (c₂ :: u').getLast? = some c → ¬(c ∈ A ∧ a ∈ A) := by
          intro c hc'
          exact h c (by simpa [List.getLast?_cons_cons] using hc')
        have hrec := ih (c₂ :: u').length (by simp [← hn]) (c₂ :: u') h' rfl
        simpa using congrArg (c₁ :: ·) hrec

/-- Composition law: for `A ⊆ B`, `red B (red A w) = red B w`. -/
theorem red_comp_of_subset {A B : Set α} (hAB : A ⊆ B) (w : List α) :
    red B (red A w) = red B w := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton u b ih =>
    have hlastB : (∃ c, (red A u).getLast? = some c ∧ c ∈ B) ↔
        (∃ c, u.getLast? = some c ∧ c ∈ B) := by
      constructor
      · rintro ⟨c, hc, hcB⟩
        cases hu : u.getLast? with
        | none =>
          have hu' : u = [] := List.getLast?_eq_none_iff.mp hu
          simp [hu'] at hc
        | some d =>
          refine ⟨d, rfl, ?_⟩
          by_cases hdA : d ∈ A
          · exact hAB hdA
          · have hred := getLast?_red_eq_of_not_mem A hu hdA
            rw [hc] at hred
            cases hred
            exact hcB
      · rintro ⟨d, hd, hdB⟩
        by_cases hdA : d ∈ A
        · obtain ⟨c, hc, hcA⟩ := (getLast?_red_mem_iff A u).mpr ⟨d, hd, hdA⟩
          exact ⟨c, hc, hAB hcA⟩
        · exact ⟨d, getLast?_red_eq_of_not_mem A hd hdA, hdB⟩
    by_cases hA : (∃ c, u.getLast? = some c ∧ c ∈ A) ∧ b ∈ A
    · have hB : (∃ c, u.getLast? = some c ∧ c ∈ B) ∧ b ∈ B := by
        rcases hA with ⟨⟨c, hc, hcA⟩, hbA⟩
        exact ⟨⟨c, hc, hAB hcA⟩, hAB hbA⟩
      rw [red_append_singleton_of_mem hA.1 hA.2, red_append_singleton_of_mem hB.1 hB.2, ih]
    · rw [red_append_singleton_of_not_mem hA]
      by_cases hB : (∃ c, u.getLast? = some c ∧ c ∈ B) ∧ b ∈ B
      · rw [red_append_singleton_of_mem (hlastB.mpr hB.1) hB.2,
          red_append_singleton_of_mem hB.1 hB.2, ih]
      · have hB' : ¬((∃ c, (red A u).getLast? = some c ∧ c ∈ B) ∧ b ∈ B) :=
          fun h ↦ hB ⟨hlastB.mp h.1, h.2⟩
        rw [red_append_singleton_of_not_mem hB', red_append_singleton_of_not_mem hB, ih]

/-- Idempotence of `red A`. -/
@[simp]
theorem red_idem (A : Set α) (w : List α) : red A (red A w) = red A w :=
  red_comp_of_subset Set.Subset.rfl w

/-- `red A w` never contains two consecutive letters in `A`. -/
theorem no_adjacent_mem_red (A : Set α) (w : List α) :
    ∀ u a b v, red A w = u ++ a :: b :: v → ¬(a ∈ A ∧ b ∈ A) := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    match w with
    | [] => intro u a b v h; simp at h
    | [c] =>
      intro u a b v h
      have hlen := congrArg List.length h
      simp at hlen
      omega
    | c₁ :: c₂ :: t =>
      by_cases hc : c₁ ∈ A ∧ c₂ ∈ A
      · rw [red_cons_cons_of_mem hc.1 hc.2]
        exact ih (c₁ :: t).length (by simp [← hn]) (c₁ :: t) rfl
      · rw [red_cons_cons_of_not_mem hc]
        intro u a b v h
        cases u with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at h
          rcases h with ⟨rfl, htail⟩
          have hhead := head?_red A (c₂ :: t)
          rw [htail] at hhead
          simp only [List.head?_cons, Option.some.injEq] at hhead
          rw [hhead]
          exact hc
        | cons d u' =>
          simp only [List.cons_append, List.cons.injEq] at h
          exact ih (c₂ :: t).length (by simp [← hn]) (c₂ :: t) rfl u' a b v h.2

/-- A word is fixed by `red A` if and only if it has no two consecutive letters in `A`. -/
theorem red_eq_self_iff (A : Set α) (w : List α) :
    red A w = w ↔ ∀ u a b v, w = u ++ a :: b :: v → ¬(a ∈ A ∧ b ∈ A) := by
  constructor
  · intro h u a b v hw
    exact no_adjacent_mem_red A w u a b v (h.trans hw)
  · intro h
    induction hn : w.length using Nat.strong_induction_on generalizing w with
    | ind n ih =>
      match w with
      | [] => simp
      | [a] => simp
      | a :: b :: t =>
        have hab : ¬(a ∈ A ∧ b ∈ A) := h [] a b t rfl
        rw [red_cons_cons_of_not_mem hab]
        congr 1
        refine ih (b :: t).length (by simp [← hn]) (b :: t) ?_ rfl
        intro u c d v hbt
        exact h (a :: u) c d v (by simp [hbt])

/-- Words in `(red A)⁻¹({x ++ [a]})_⊥` end in `a` and have no `A`-collapse at the last step. -/
private theorem mem_prefixMin_redPreimage_append_singleton {A : Set α} {x : List α} {a : α}
    {w : List α} (hw : w ∈ prefixMin (redPreimage A {x ++ [a]})) :
    ∃ u, w = u ++ [a] ∧ red A u = x ∧ ∀ c, u.getLast? = some c → ¬(c ∈ A ∧ a ∈ A) := by
  cases w using List.reverseRecOn with
  | nil =>
    have hred : red A [] = x ++ [a] := hw.1
    simp at hred
  | append_singleton u b =>
    have hred : red A (u ++ [b]) = x ++ [a] := hw.1
    by_cases hcond : (∃ c, u.getLast? = some c ∧ c ∈ A) ∧ b ∈ A
    · rw [red_append_singleton_of_mem hcond.1 hcond.2] at hred
      have hstrict : IsStrictPrefix u (u ++ [b]) :=
        ⟨List.prefix_append u [b], fun h ↦ by have := congrArg List.length h; simp at this⟩
      exact absurd hred (hw.2 u hstrict)
    · rw [red_append_singleton_of_not_mem hcond] at hred
      have hba : [b] = [a] := List.append_inj_right' hred rfl
      cases hba
      have hru : red A u = x := List.append_inj_left' hred rfl
      exact ⟨u, rfl, hru, fun c hc hboth ↦ hcond ⟨⟨c, hc, hboth.1⟩, hboth.2⟩⟩

/-! ### Example from Section 2.1 -/

private theorem red_cons_of_all_mem {A : Set α} {a : α} (ha : a ∈ A) :
    ∀ u : List α, (∀ e ∈ u, e ∈ A) → red A (a :: u) = [a]
  | [], _ => by simp
  | e :: u', hu => by
    rw [red_cons_cons_of_mem ha (hu e List.mem_cons_self)]
    exact red_cons_of_all_mem ha u' (fun x hx ↦ hu x (List.mem_cons_of_mem e hx))

/-- Characterization of `red(A)⁻¹({[a, b]})` in all four membership cases. -/
theorem redPreimage_pair (A : Set α) (a b : α) :
    (a ∈ A ∧ b ∈ A → redPreimage A {[a, b]} = 0) ∧
    (a ∈ A ∧ b ∉ A → redPreimage A {[a, b]} = {[a]} * (letterLang A)∗ * {[b]}) ∧
    (a ∉ A ∧ b ∈ A → redPreimage A {[a, b]} = {[a, b]} * (letterLang A)∗) ∧
    (a ∉ A ∧ b ∉ A → redPreimage A {[a, b]} = {[a, b]}) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨ha, hb⟩
    ext w
    change red A w = [a, b] ↔ False
    simp only [iff_false]
    intro hw
    exact no_adjacent_mem_red A w [] a b [] hw ⟨ha, hb⟩
  · rintro ⟨ha, hb⟩
    ext w
    rw [mem_redPreimage, Language.mem_mul]
    simp_rw [Language.mem_mul]
    change red A w = [a, b] ↔
      ∃ x, (∃ x₁ ∈ ({[a]} : Language α), ∃ x₂ ∈ (letterLang A)∗, x₁ ++ x₂ = x) ∧
        ∃ y ∈ ({[b]} : Language α), x ++ y = w
    constructor
    · intro hw
      cases w using List.reverseRecOn with
      | nil => simp at hw
      | append_singleton w' c =>
        have hlast : (red A (w' ++ [c])).getLast? = some b := by rw [hw]; simp
        have hc : c = b := by
          by_contra hcb
          by_cases hcA : c ∈ A
          · have hm : ∃ d, (red A (w' ++ [c])).getLast? = some d ∧ d ∈ A :=
              (getLast?_red_mem_iff A (w' ++ [c])).mpr ⟨c, by simp, hcA⟩
            rw [hlast] at hm
            rcases hm with ⟨d, hd, hdA⟩
            cases hd
            exact hb hdA
          · have hl := getLast?_red_eq_of_not_mem A (x := w' ++ [c]) (by simp) hcA
            rw [hlast] at hl
            cases hl
            exact hcb rfl
        subst hc
        cases w' with
        | nil => simp at hw
        | cons d u =>
          have hhd : (red A ((d :: u) ++ [c])).head? = some a := by rw [hw]; simp
          rw [head?_red] at hhd
          simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hhd
          subst hhd
          have huA : ∀ e ∈ u, e ∈ A := by
            intro e he
            by_contra heA
            obtain ⟨p, q, rfl⟩ := List.append_of_mem he
            have h1 : red A ((d :: (p ++ e :: q)) ++ [c]) =
                red A (d :: p) ++ red A (e :: (q ++ [c])) := by
              simpa [List.append_assoc] using
                red_append_cons_of_not_both A (d :: p) (q ++ [c]) e (fun _ _ h ↦ heA h.2)
            have h2 : red A (e :: (q ++ [c])) = red A (e :: q) ++ [c] := by
              simpa [List.append_assoc] using
                red_append_singleton_of_not_mem (A := A) (u := e :: q) (b := c) (fun h ↦ hb h.2)
            rw [h1, h2] at hw
            have hlen := congrArg List.length hw
            have hp1 : 0 < (red A (d :: p)).length := List.length_pos_iff.mpr (by simp)
            have hq1 : 0 < (red A (e :: q)).length := List.length_pos_iff.mpr (by simp)
            simp only [List.length_append, List.length_cons, List.length_nil] at hlen
            omega
          exact ⟨d :: u, ⟨[d], rfl, u, mem_kstar_letterLang.mpr huA, rfl⟩, [c], rfl, rfl⟩
    · rintro ⟨_, ⟨_, rfl, u, hu, rfl⟩, _, rfl, rfl⟩
      have huA : ∀ e ∈ u, e ∈ A := mem_kstar_letterLang.mp hu
      change red A ((a :: u) ++ [b]) = [a, b]
      rw [red_append_singleton_of_not_mem (fun h ↦ hb h.2), red_cons_of_all_mem ha u huA]
      rfl
  · rintro ⟨ha, hb⟩
    ext w
    rw [mem_redPreimage, Language.mem_mul]
    change red A w = [a, b] ↔
      ∃ x ∈ ({[a, b]} : Language α), ∃ y ∈ (letterLang A)∗, x ++ y = w
    constructor
    · intro hw
      cases w with
      | nil => simp at hw
      | cons c t =>
        cases t with
        | nil => simp at hw
        | cons d u =>
          have hca : c = a := by
            have := head?_red A (c :: d :: u)
            rw [hw] at this
            simpa using this.symm
          subst hca
          rw [red_cons_cons_of_not_mem (fun h ↦ ha h.1)] at hw
          simp only [List.cons.injEq, true_and] at hw
          have hdb : d = b := by
            have := head?_red A (d :: u)
            rw [hw] at this
            simpa using this.symm
          subst hdb
          have huA : ∀ e ∈ u, e ∈ A := by
            intro e he
            by_contra heA
            obtain ⟨p, q, rfl⟩ := List.append_of_mem he
            have h1 : red A (d :: (p ++ e :: q)) = red A (d :: p) ++ red A (e :: q) := by
              simpa [List.append_assoc] using
                red_append_cons_of_not_both A (d :: p) q e (fun _ _ h ↦ heA h.2)
            rw [h1] at hw
            have hlen := congrArg List.length hw
            have hp1 : 0 < (red A (d :: p)).length := List.length_pos_iff.mpr (by simp)
            have hq1 : 0 < (red A (e :: q)).length := List.length_pos_iff.mpr (by simp)
            simp only [List.length_append, List.length_cons, List.length_nil] at hlen
            omega
          exact ⟨[c, d], rfl, u, mem_kstar_letterLang.mpr huA, rfl⟩
    · rintro ⟨_, rfl, u, hu, rfl⟩
      have huA : ∀ e ∈ u, e ∈ A := mem_kstar_letterLang.mp hu
      change red A (a :: b :: u) = [a, b]
      rw [red_cons_cons_of_not_mem (fun h ↦ ha h.1), red_cons_of_all_mem hb u huA]
  · rintro ⟨ha, hb⟩
    ext w
    change red A w = [a, b] ↔ w = [a, b]
    constructor
    · intro hw
      cases w with
      | nil => simp at hw
      | cons c t =>
        cases t with
        | nil => simp at hw
        | cons d u =>
          have hca : c = a := by
            have := head?_red A (c :: d :: u)
            rw [hw] at this
            simpa using this.symm
          subst hca
          rw [red_cons_cons_of_not_mem (fun h ↦ ha h.1)] at hw
          simp only [List.cons.injEq, true_and] at hw
          have hdb : d = b := by
            have := head?_red A (d :: u)
            rw [hw] at this
            simpa using this.symm
          subst hdb
          cases u with
          | nil => rfl
          | cons e u' =>
            rw [red_cons_cons_of_not_mem (fun h ↦ hb h.1)] at hw
            simp only [List.cons.injEq, true_and] at hw
            exact absurd hw (by simp)
    · rintro rfl
      rw [red_cons_cons_of_not_mem (fun h ↦ ha h.1), red_singleton]

/-! ### Theorem 1 -/

/-- First inclusion of Theorem 1: every word in
`(red(A)⁻¹(xa))_⊥` ends with `a`. -/
theorem prefixMin_redPreimage_le_right (A : Set α) (x : List α) (a : α) :
    prefixMin (redPreimage A {x ++ [a]}) ≤ (⊤ : Language α) * {[a]} := by
  intro w hw
  obtain ⟨u, rfl, _, _⟩ := mem_prefixMin_redPreimage_append_singleton hw
  exact ⟨u, trivial, [a], rfl, rfl⟩

/-- Second inclusion of Theorem 1: every word in
`(red(A)⁻¹(ay))_⊥` starts with `a`. -/
theorem prefixMin_redPreimage_le_left (A : Set α) (a : α) (y : List α) :
    prefixMin (redPreimage A {a :: y}) ≤ {[a]} * (⊤ : Language α) := by
  intro w hw
  have hhd := head?_red A w
  rw [show red A w = a :: y from hw.1] at hhd
  cases w with
  | nil => simp at hhd
  | cons c t =>
    simp only [List.head?_cons, Option.some.injEq] at hhd
    subst hhd
    exact ⟨[a], rfl, t, trivial, rfl⟩

/-- Main identity of Theorem 1:
`(red(A)⁻¹(xa))_⊥ ⋆ (red(A)⁻¹(ay))_⊥ = (red(A)⁻¹(xay))_⊥`. -/
theorem pathConcat_prefixMin_redPreimage (A : Set α) (x y : List α) (a : α) :
    pathConcat (prefixMin (redPreimage A {x ++ [a]})) (prefixMin (redPreimage A {a :: y})) =
      prefixMin (redPreimage A {x ++ a :: y}) := by
  ext w
  rw [mem_pathConcat]
  constructor
  · rintro ⟨u, hu, v, hv, rfl⟩
    obtain ⟨u', rfl, hru', hno⟩ := mem_prefixMin_redPreimage_append_singleton hu
    obtain ⟨_, h1, v', _, hv'⟩ := prefixMin_redPreimage_le_left A a y hv
    have h1' : _ = [a] := h1
    subst h1'
    have hveq : v = a :: v' := by simpa using hv'.symm
    rw [hveq, List.tail_cons, List.append_assoc]
    have hred_w : red A (u' ++ a :: v') = x ++ a :: y := by
      rw [red_append_cons_of_not_both A u' v' a hno, hru']
      have hvred : red A v = a :: y := hv.1
      rw [hveq] at hvred
      exact congrArg (x ++ ·) hvred
    refine ⟨hred_w, fun w₀ hw₀ hw₀red ↦ ?_⟩
    rcases hw₀ with ⟨⟨r, hr⟩, hne⟩
    by_cases hlen : w₀.length ≤ u'.length
    · have hw₀u' : w₀ <+: u' := (List.isPrefix_append_of_length hlen).mp ⟨r, hr⟩
      have hpr := red_isPrefix_mono A hw₀u'
      rw [show red A w₀ = x ++ a :: y from hw₀red, hru'] at hpr
      have hprlen := hpr.length_le
      simp only [List.length_append, List.length_cons] at hprlen
      omega
    · have hu'w₀ : u' <+: w₀ := by
        rcases List.append_eq_append_iff.mp hr with ⟨t, ht, _⟩ | ⟨t, ht, _⟩
        · exfalso
          have hlen' := congrArg List.length ht
          simp only [List.length_append] at hlen'
          omega
        · exact ⟨t, ht.symm⟩
      rcases hu'w₀ with ⟨t, rfl⟩
      have ht_ne : t ≠ [] := by
        rintro rfl; simp at hlen
      have htr : t ++ r = a :: v' := by simpa [List.append_assoc] using hr
      cases t with
      | nil => exact absurd rfl ht_ne
      | cons c t' =>
        simp only [List.cons_append, List.cons.injEq] at htr
        rcases htr with ⟨rfl, ht'r⟩
        have hred0 : red A (u' ++ c :: t') = x ++ red A (c :: t') := by
          rw [red_append_cons_of_not_both A u' t' c hno, hru']
        have hred_ct : red A (c :: t') = c :: y :=
          List.append_cancel_left (hred0.symm.trans hw₀red)
        have hstrict : IsStrictPrefix (c :: t') v := by
          rw [hveq]
          refine ⟨⟨r, by simp [ht'r]⟩, fun heq ↦ hne ?_⟩
          simp [heq]
        exact hv.2 (c :: t') hstrict hred_ct
  · intro hw
    have hpre : x ++ [a] <+: red A w := by
      rw [show red A w = x ++ a :: y from hw.1]
      exact ⟨y, by simp⟩
    obtain ⟨u₀, hu₀w, hru₀⟩ := exists_prefix_red_eq A hpre
    obtain ⟨u, humin, huu₀⟩ := exists_prefixMin_prefix (L := redPreimage A {x ++ [a]}) hru₀
    have huw : u <+: w := huu₀.trans hu₀w
    obtain ⟨u', rfl, hru', hno⟩ := mem_prefixMin_redPreimage_append_singleton humin
    rcases huw with ⟨v', hv'⟩
    have hv_red : red A (a :: v') = a :: y := by
      have h1 : red A (u' ++ a :: v') = x ++ a :: y := by
        have hweq : u' ++ a :: v' = w := by simpa [List.append_assoc] using hv'
        rw [hweq]
        exact hw.1
      rw [red_append_cons_of_not_both A u' v' a hno, hru'] at h1
      exact List.append_cancel_left h1
    have hv_min : a :: v' ∈ prefixMin (redPreimage A {a :: y}) := by
      refine ⟨hv_red, fun v₀ hv₀ hv₀red ↦ ?_⟩
      have hhd := head?_red A v₀
      rw [show red A v₀ = a :: y from hv₀red] at hhd
      cases v₀ with
      | nil => simp at hhd
      | cons c v₀' =>
        simp only [List.head?_cons, Option.some.injEq] at hhd
        have hac : a = c := hhd
        subst hac
        have hstrict : IsStrictPrefix (u' ++ a :: v₀') w := by
          rcases hv₀ with ⟨⟨r, hr⟩, hne⟩
          refine ⟨⟨r, ?_⟩, fun heq ↦ hne ?_⟩
          · rw [← hv', List.append_assoc]
            simpa [List.append_assoc] using congrArg (u' ++ ·) hr
          · have h2 : u' ++ a :: v₀' = u' ++ a :: v' := by
              simpa [List.append_assoc] using heq.trans hv'.symm
            exact List.append_cancel_left h2
        have hred0 : red A (u' ++ a :: v₀') = x ++ a :: y := by
          rw [red_append_cons_of_not_both A u' v₀' a hno, hru']
          exact congrArg (x ++ ·) hv₀red
        exact hw.2 (u' ++ a :: v₀') hstrict hred0
    refine ⟨u' ++ [a], humin, a :: v', hv_min, ?_⟩
    simpa [List.append_assoc] using hv'

/-- Unique path-concatenation decomposition equivalence for Theorem 1:
`(red(A)⁻¹(xa))_⊥ × (red(A)⁻¹(ay))_⊥ ≃ (red(A)⁻¹(xay))_⊥`. -/
noncomputable def pathConcatEquiv (A : Set α) (x y : List α) (a : α) :
    {u : List α // u ∈ prefixMin (redPreimage A {x ++ [a]})} ×
      {v : List α // v ∈ prefixMin (redPreimage A {a :: y})} ≃
      {w : List α // w ∈ prefixMin (redPreimage A {x ++ a :: y})} :=
  Equiv.ofBijective
    (fun p ↦ ⟨p.1.1 ++ p.2.1.tail, by
      rw [← pathConcat_prefixMin_redPreimage A x y a]
      exact mem_pathConcat.mpr ⟨p.1.1, p.1.2, p.2.1, p.2.2, rfl⟩⟩)
    (by
      constructor
      · rintro ⟨⟨u₁, hu₁⟩, ⟨v₁, hv₁⟩⟩ ⟨⟨u₂, hu₂⟩, ⟨v₂, hv₂⟩⟩ h
        simp only [Subtype.mk.injEq] at h
        have hpre : u₁ <+: u₂ ∨ u₂ <+: u₁ :=
          List.prefix_or_prefix_of_prefix ⟨v₁.tail, h⟩ ⟨v₂.tail, rfl⟩
        have hu : u₁ = u₂ := hpre.elim
          (fun hp ↦ isPrefixFree_prefixMin _ u₁ hu₁ u₂ hu₂ hp)
          (fun hp ↦ (isPrefixFree_prefixMin _ u₂ hu₂ u₁ hu₁ hp).symm)
        subst hu
        have htail : v₁.tail = v₂.tail := List.append_cancel_left h
        obtain ⟨_, h1, t₁, _, hv₁'⟩ := prefixMin_redPreimage_le_left A a y hv₁
        obtain ⟨_, h2, t₂, _, hv₂'⟩ := prefixMin_redPreimage_le_left A a y hv₂
        have h1' : _ = [a] := h1
        have h2' : _ = [a] := h2
        subst h1' h2'
        have hv : v₁ = v₂ := by
          rw [← hv₁', ← hv₂'] at htail ⊢
          simp only [List.singleton_append, List.tail_cons] at htail
          rw [htail]
        exact Prod.ext (Subtype.ext rfl) (Subtype.ext hv)
      · rintro ⟨w, hw⟩
        rw [← pathConcat_prefixMin_redPreimage A x y a, mem_pathConcat] at hw
        rcases hw with ⟨u, hu, v, hv, rfl⟩
        exact ⟨(⟨u, hu⟩, ⟨v, hv⟩), rfl⟩)

@[simp]
theorem pathConcatEquiv_apply (A : Set α) (x y : List α) (a : α)
    (u : {u : List α // u ∈ prefixMin (redPreimage A {x ++ [a]})})
    (v : {v : List α // v ∈ prefixMin (redPreimage A {a :: y})}) :
    (pathConcatEquiv A x y a (u, v)).1 = u.1 ++ v.1.tail := by
  simp [pathConcatEquiv]
  rfl

/-! ### Theorem 2 -/

/-- Pairwise disjointness in Theorem 2. -/
theorem pairwiseDisjoint_prefixMin_redPreimage (A B : Set α) (x : List α) :
    Set.PairwiseDisjoint {y : List α | y ∈ prefixMin (redPreimage B {x}) ∧ red A y = y}
      (fun y ↦ prefixMin (redPreimage A {y})) := by
  intro y₁ _ y₂ _ hne
  dsimp only [Function.onFun]
  rw [disjoint_iff_inf_le]
  intro z hz
  have h1 : red A z = y₁ := hz.1.1
  have h2 : red A z = y₂ := hz.2.1
  exact hne (h1.symm.trans h2)

/-- Main decomposition of Theorem 2: for `A ⊆ B ⊆ α` and
`x ∈ α*`, `(red(B)⁻¹(x))_⊥` is the disjoint union of `(red(A)⁻¹(y))_⊥` over all `A`-reduced
`y ∈ (red(B)⁻¹(x))_⊥`. -/
theorem prefixMin_redPreimage_eq_biSup {A B : Set α} (hAB : A ⊆ B) (x : List α) :
    prefixMin (redPreimage B {x}) =
      ⨆ y ∈ {y : List α | y ∈ prefixMin (redPreimage B {x}) ∧ red A y = y},
        prefixMin (redPreimage A {y}) := by
  ext z
  rw [Language.mem_iSup]
  simp only [Language.mem_iSup, Set.mem_ofPred_eq]
  constructor
  · intro hz
    refine ⟨red A z, ⟨⟨?_, ?_⟩, red_idem A z⟩, ⟨rfl, ?_⟩⟩
    · change red B (red A z) = x
      rw [red_comp_of_subset hAB z]
      exact hz.1
    · intro y' hy' hy'B
      obtain ⟨z', hz'z, hredz'⟩ := exists_prefix_red_eq A hy'.1
      have hstrict : IsStrictPrefix z' z :=
        ⟨hz'z, fun heq ↦ hy'.2 (hredz'.symm.trans (congrArg (red A) heq))⟩
      have hz'B : red B z' = x := by
        rw [← red_comp_of_subset hAB z', hredz']
        exact hy'B
      exact hz.2 z' hstrict hz'B
    · intro z' hz' hz'A
      have hz'B : red B z' = x := by
        rw [← red_comp_of_subset hAB z', show red A z' = red A z from hz'A,
          red_comp_of_subset hAB z]
        exact hz.1
      exact hz.2 z' hz' hz'B
  · rintro ⟨y, ⟨hyB, _⟩, hzA⟩
    have hzB : red B z = x := by
      rw [← red_comp_of_subset hAB z, show red A z = y from hzA.1]
      exact hyB.1
    refine ⟨hzB, fun z' hz' hz'B ↦ ?_⟩
    have hpre : red A z' <+: y := by
      rw [← show red A z = y from hzA.1]
      exact red_isPrefix_mono A hz'.1
    by_cases heq : red A z' = y
    · exact hzA.2 z' hz' heq
    · have hstrict : IsStrictPrefix (red A z') y := ⟨hpre, heq⟩
      have hB' : red B (red A z') = x := by
        rw [red_comp_of_subset hAB z']
        exact hz'B
      exact hyB.2 (red A z') hstrict hB'

/-- Explicit sigma-type equivalence witnessing the disjoint union of Theorem 2. -/
noncomputable def redUnionEquiv {A B : Set α} (hAB : A ⊆ B) (x : List α) :
    (y : {y : List α // y ∈ prefixMin (redPreimage B {x}) ∧ red A y = y}) ×
      {z : List α // z ∈ prefixMin (redPreimage A {y.1})} ≃
      {z : List α // z ∈ prefixMin (redPreimage B {x})} :=
  Equiv.ofBijective
    (fun p ↦ ⟨p.2.1, by
      have hmem := (Language.ext_iff.mp (prefixMin_redPreimage_eq_biSup hAB x) p.2.1).mpr
      exact hmem (Language.mem_iSup.mpr ⟨p.1.1, Language.mem_iSup.mpr ⟨p.1.2, p.2.2⟩⟩)⟩)
    (by
      constructor
      · rintro ⟨⟨y₁, hy₁⟩, ⟨z₁, hz₁⟩⟩ ⟨⟨y₂, hy₂⟩, ⟨z₂, hz₂⟩⟩ h
        simp only [Subtype.mk.injEq] at h
        subst h
        have hy : y₁ = y₂ := (show red A z₁ = y₁ from hz₁.1).symm.trans hz₂.1
        subst hy
        rfl
      · rintro ⟨z, hz⟩
        have hz' := (Language.ext_iff.mp (prefixMin_redPreimage_eq_biSup hAB x) z).mp hz
        rw [Language.mem_iSup] at hz'
        rcases hz' with ⟨y, hy⟩
        rw [Language.mem_iSup] at hy
        rcases hy with ⟨hy_mem, hzy⟩
        exact ⟨⟨⟨y, hy_mem⟩, ⟨z, hzy⟩⟩, rfl⟩)

@[simp]
theorem redUnionEquiv_apply {A B : Set α} (hAB : A ⊆ B) (x : List α)
    (p : (y : {y : List α // y ∈ prefixMin (redPreimage B {x}) ∧ red A y = y}) ×
      {z : List α // z ∈ prefixMin (redPreimage A {y.1})}) :
    (redUnionEquiv hAB x p).1 = p.2.1 := by
  simp [redUnionEquiv]
  rfl

/-- Any language of the form `{[r]} * (letterLang A)∗ * letterLang B` with `B ⊆ Aᶜ` is
prefix-free. -/
theorem isPrefixFree_singleton_kstar_letterLang {r : α} {A B : Set α} (hAB : B ⊆ Aᶜ) :
    InformationTheory.IsPrefixFree (({[r]} : Language α) * (letterLang A)∗ * letterLang B) := by
  intro x hx y hy hxy
  rcases Language.mem_mul.mp hx with ⟨_, ⟨_, h1, u₁, hu₁, rfl⟩, _, hb₁, rfl⟩
  rcases Language.mem_mul.mp hy with ⟨_, ⟨_, h2, u₂, hu₂, rfl⟩, _, hb₂, rfl⟩
  have h1' : _ = [r] := h1
  have h2' : _ = [r] := h2
  subst h1' h2'
  rcases mem_letterLang.mp hb₁ with ⟨t₁, ht₁B, rfl⟩
  rcases mem_letterLang.mp hb₂ with ⟨t₂, ht₂B, rfl⟩
  have hu₂A : ∀ a ∈ u₂, a ∈ A := mem_kstar_letterLang.mp hu₂
  rcases hxy with ⟨z, hz⟩
  have hz' : u₁ ++ t₁ :: z = u₂ ++ [t₂] := by
    simpa [List.append_assoc] using hz
  cases z with
  | nil => simpa [List.append_assoc] using hz
  | cons c z' =>
    exfalso
    have hlen := congrArg List.length hz'
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen
    have hlen1 : u₁.length < u₂.length := by omega
    have hget : (u₁ ++ t₁ :: c :: z')[u₁.length]'(by simp) =
        (u₂ ++ [t₂])[u₁.length]'(by simp; omega) := by
      simp_rw [hz']
    simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero,
      List.getElem_append_left hlen1] at hget
    exact hAB ht₁B (hu₂A _ (hget ▸ List.getElem_mem hlen1))

/-- Any language `{[s]} * (letterLang A)∗ * {[t]}` with `t ∉ A` is prefix-free. -/
theorem isPrefixFree_singleton_kstar_singleton {s t : α} {A : Set α} (ht : t ∉ A) :
    InformationTheory.IsPrefixFree (({[s]} : Language α) * (letterLang A)∗ * {[t]}) := by
  have hEq : (({[s]} : Language α) * (letterLang A)∗ * {[t]}) =
      ({[s]} : Language α) * (letterLang A)∗ * letterLang {t} := by
    congr 1
    ext w
    rw [mem_letterLang]
    change w = [t] ↔ ∃ a ∈ ({t} : Set α), w = [a]
    simp
  have hpf := isPrefixFree_singleton_kstar_letterLang (r := s) (A := A) (B := {t}) (fun a ha ↦ by
    rw [Set.mem_singleton_iff] at ha; subst ha; exact ht)
  change InformationTheory.IsPrefixFree
    ((({[s]} : Language α) * (letterLang A)∗ * {[t]} : Language α) : Set (List α))
  rw [hEq]
  exact hpf

/-- Prefix-minimal part of `red(A)⁻¹({[a, b]})` in all four membership cases. -/
theorem prefixMin_redPreimage_pair (A : Set α) (a b : α) :
    (a ∈ A ∧ b ∈ A → prefixMin (redPreimage A {[a, b]}) = 0) ∧
    (a ∈ A ∧ b ∉ A → prefixMin (redPreimage A {[a, b]}) = {[a]} * (letterLang A)∗ * {[b]}) ∧
    (a ∉ A ∧ b ∈ A → prefixMin (redPreimage A {[a, b]}) = {[a, b]}) ∧
    (a ∉ A ∧ b ∉ A → prefixMin (redPreimage A {[a, b]}) = {[a, b]}) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; rw [(redPreimage_pair A a b).1 h, prefixMin_zero]
  · intro h
    rw [(redPreimage_pair A a b).2.1 h]
    exact prefixMin_eq_self_of_isPrefixFree (isPrefixFree_singleton_kstar_singleton h.2)
  · intro h
    rw [(redPreimage_pair A a b).2.2.1 h]
    ext w
    constructor
    · intro hw
      rcases Language.mem_mul.mp (mem_prefixMin.mp hw).1 with ⟨_, h1, u, _, rfl⟩
      have h1' : _ = [a, b] := h1
      subst h1'
      by_cases hu : u = []
      · subst hu; exact List.append_nil [a, b]
      · exfalso
        have hstrict : IsStrictPrefix [a, b] ([a, b] ++ u) :=
          ⟨List.prefix_append _ _, fun heq ↦ hu (by simpa using heq.symm)⟩
        exact (mem_prefixMin.mp hw).2 [a, b] hstrict
          ⟨[a, b], rfl, [], Language.nil_mem_kstar _, by simp⟩
    · intro hw
      have hweq : w = [a, b] := hw
      subst hweq
      refine mem_prefixMin.mpr ⟨⟨[a, b], rfl, [], Language.nil_mem_kstar _, by simp⟩,
        fun w' hw' hw'm ↦ ?_⟩
      rcases Language.mem_mul.mp hw'm with ⟨_, h1, u, _, rfl⟩
      have h1' : _ = [a, b] := h1
      subst h1'
      have hlt := (isStrictPrefix_iff_prefix_length_lt.mp hw').2
      simp at hlt
  · intro h; rw [(redPreimage_pair A a b).2.2.2 h, prefixMin_singleton]

end Languages

end Papers.arxiv_2608_25139

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samruddhi Pednekar, Supartha Podder, "On
   the Approximate Non-Deterministic Degree of Total Boolean Functions", arXiv:2605.23336,
   https://arxiv.org/abs/2605.23336. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_23336.Defs
public import Papers.arxiv_2605_23336.MarkovNor
import CslibFrontier.Computability.DecisionTree.Certificate
import CslibFrontier.Computability.QueryComplexity.Relations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Monotone paths, alternating number, and zebra functions (Section 3.4.1)

This module formalizes monotone paths, alternating number `alt(f)`, max terms, min terms, and
zebra functions (Definitions 14–16), together with subcube restrictions, universal bottom/top
certificate bounds, and the zebra-function results:

- **Theorem `zebra`**: for every zebra Boolean function `f`,
  `C(f) ≤ 8 * alt(f) * M(f)²`.
- **Corollary `zebra_D_approxndeg`**: for every zebra Boolean function `f`,
  `D(f) ≤ 64 * alt(f)² * M(f)⁴`, together with the polylogarithmic-alternation corollary.
-/

public section

namespace Papers.arxiv_2605_23336

open Cslib Cslib.BitString Cslib.QueryComplexity Cslib.DecisionTree Finset

/-! ### Cube extrema, input negation, and monotone paths (Definitions 14–16) -/

/-- The all-zeros bitstring `0ⁿ`. -/
abbrev botBit (n : ℕ) : BitString n := ⊥

/-- The all-ones bitstring `1ⁿ`. -/
abbrev topBit (n : ℕ) : BitString n := ⊤

theorem botBit_apply (n : ℕ) (i : Fin n) : botBit n i = false := rfl

theorem topBit_apply (n : ℕ) (i : Fin n) : topBit n i = true := rfl

/-- Bitwise complement `¬x`. -/
@[expose] def notBit {n : ℕ} (x : BitString n) : BitString n := fun i => !x i

/-- Input-complemented Boolean function `x ↦ f(¬x)`. -/
@[expose] def flipInputs {n : ℕ} (f : BooleanFunction n) : BooleanFunction n :=
  fun x => f (notBit x)

theorem flipInputs_apply {n : ℕ} (f : BooleanFunction n) (x : BitString n) :
    flipInputs f x = f (notBit x) := rfl

@[simp] theorem notBit_notBit {n : ℕ} (x : BitString n) : notBit (notBit x) = x := by
  funext i; simp [notBit]

@[simp] theorem notBit_botBit (n : ℕ) : notBit (botBit n) = topBit n := by
  funext i; rfl

@[simp] theorem notBit_topBit (n : ℕ) : notBit (topBit n) = botBit n := by
  funext i; rfl

theorem botBit_le {n : ℕ} (x : BitString n) : botBit n ≤ x := fun i => Bool.false_le (x i)

theorem le_topBit {n : ℕ} (x : BitString n) : x ≤ topBit n := fun i => Bool.le_true (x i)

theorem notBit_le_notBit {n : ℕ} {x y : BitString n} (h : x ≤ y) : notBit y ≤ notBit x := by
  intro i
  have hi := h i
  simp only [notBit]
  cases hx : x i <;> cases hy : y i <;> simp_all

theorem flipInputs_flipInputs {n : ℕ} (f : BooleanFunction n) :
    flipInputs (flipInputs f) = f := by
  funext x; simp [flipInputs]

theorem norFunc_botBit (m : ℕ) : norFunc m (botBit m) = true :=
  norFunc_zero m

theorem maxApproxNdegThird_flipInputs {n : ℕ} (f : BooleanFunction n) :
    maxApproxNdegThird (flipInputs f) = maxApproxNdegThird f :=
  maxApproxNdeg_comp_not (by norm_num) f

/-- **Definition 14** (single step): `b` is obtained from `a` by flipping one `0`-coordinate to
`1`. -/
@[expose] def IsMonotoneStep {n : ℕ} (a b : BitString n) : Prop :=
  ∃ j : Fin n, a j = false ∧ b = Function.update a j true

theorem IsMonotoneStep.le {n : ℕ} {a b : BitString n} (h : IsMonotoneStep a b) : a ≤ b := by
  obtain ⟨j, hj, rfl⟩ := h
  intro i
  by_cases hi : i = j
  · subst hi; simp [hj]
  · simp [hi]

theorem IsMonotoneStep.weight_eq {n : ℕ} {a b : BitString n} (h : IsMonotoneStep a b) :
    weight b = weight a + 1 := by
  obtain ⟨j, hj, rfl⟩ := h
  have hset : (univ.filter fun i : Fin n => Function.update a j true i = true) =
      insert j (univ.filter fun i : Fin n => a i = true) := by
    ext i
    by_cases hi : i = j
    · subst hi; simp
    · simp [hi]
  have hnotmem : j ∉ (univ.filter fun i : Fin n => a i = true) := by simp [hj]
  simp only [weight, hset, card_insert_of_notMem hnotmem]

theorem IsMonotoneStep.lt {n : ℕ} {a b : BitString n} (h : IsMonotoneStep a b) : a < b := by
  refine lt_of_le_of_ne h.le fun heq => ?_
  have hw := h.weight_eq
  rw [heq] at hw
  omega

theorem IsMonotoneStep.notBit {n : ℕ} {a b : BitString n} (h : IsMonotoneStep a b) :
    IsMonotoneStep (notBit b) (notBit a) := by
  obtain ⟨j, hj, rfl⟩ := h
  refine ⟨j, by simp [Papers.arxiv_2605_23336.notBit], ?_⟩
  funext i
  by_cases hi : i = j
  · subst hi; simp [Papers.arxiv_2605_23336.notBit, hj]
  · simp [Papers.arxiv_2605_23336.notBit, hi]

/-- **Definition 14**: `p` is a monotone path from `x` to `y` if consecutive entries differ by
flipping a single `0` to `1`, `p` starts at `x`, and `p` ends at `y`. -/
@[expose] def IsMonotonePathFrom {n : ℕ} (p : List (BitString n)) (x y : BitString n) : Prop :=
  p.IsChain IsMonotoneStep ∧ p.head? = some x ∧ p.getLast? = some y

/-- **Definition 15** (alternating number of a path): the number of consecutive indices along `p`
at which `f` changes value. -/
@[expose] def pathAlt {n : ℕ} (f : BooleanFunction n) : List (BitString n) → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: rest => (if f a ≠ f b then 1 else 0) + pathAlt f (b :: rest)

theorem pathAlt_nil {n : ℕ} (f : BooleanFunction n) : pathAlt f [] = 0 := rfl

theorem pathAlt_singleton {n : ℕ} (f : BooleanFunction n) (a : BitString n) :
    pathAlt f [a] = 0 := rfl

theorem pathAlt_cons_cons {n : ℕ} (f : BooleanFunction n) (a b : BitString n)
    (rest : List (BitString n)) :
    pathAlt f (a :: b :: rest) = (if f a ≠ f b then 1 else 0) + pathAlt f (b :: rest) := rfl

theorem pathAlt_negBool {n : ℕ} (f : BooleanFunction n) :
    ∀ p : List (BitString n), pathAlt (negBool f) p = pathAlt f p
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    simp only [pathAlt, negBool_apply]
    rw [pathAlt_negBool f (b :: rest)]
    by_cases h : f a = f b <;> simp [h]

theorem IsMonotonePathFrom.ne_nil {n : ℕ} {p : List (BitString n)} {x y : BitString n}
    (hp : IsMonotonePathFrom p x y) : p ≠ [] := by
  intro h; rw [h] at hp; exact nomatch hp.2.1

theorem IsMonotonePathFrom.length_eq {n : ℕ} :
    ∀ {p : List (BitString n)} {x y : BitString n},
      IsMonotonePathFrom p x y → p.length + weight x = weight y + 1
  | [], _, _, hp => nomatch hp.2.1
  | [a], x, y, hp => by
    obtain ⟨_, hx, hy⟩ := hp
    simp only [List.head?_cons, Option.some.injEq] at hx
    simp only [List.getLast?_singleton, Option.some.injEq] at hy
    subst hx hy; simp [add_comm]
  | a :: b :: rest, x, y, hp => by
    obtain ⟨hch, hx, hy⟩ := hp
    simp only [List.head?_cons, Option.some.injEq] at hx
    subst hx
    rw [List.isChain_cons_cons] at hch
    have htail : IsMonotonePathFrom (b :: rest) b y := ⟨hch.2, rfl, by simpa using hy⟩
    have ih := IsMonotonePathFrom.length_eq htail
    have hw := hch.1.weight_eq
    simp only [List.length_cons] at ih ⊢
    omega

theorem IsMonotonePathFrom.le {n : ℕ} :
    ∀ {p : List (BitString n)} {x y : BitString n}, IsMonotonePathFrom p x y → x ≤ y
  | [], _, _, hp => nomatch hp.2.1
  | [a], x, y, hp => by
    obtain ⟨_, hx, hy⟩ := hp
    simp only [List.head?_cons, Option.some.injEq] at hx
    simp only [List.getLast?_singleton, Option.some.injEq] at hy
    subst hx hy; exact le_rfl
  | a :: b :: rest, x, y, hp => by
    obtain ⟨hch, hx, hy⟩ := hp
    simp only [List.head?_cons, Option.some.injEq] at hx
    subst hx
    rw [List.isChain_cons_cons] at hch
    exact hch.1.le.trans (IsMonotonePathFrom.le ⟨hch.2, rfl, by simpa using hy⟩)

theorem IsMonotonePathFrom.mem_bounds {n : ℕ} :
    ∀ {p : List (BitString n)} {x y z : BitString n},
      IsMonotonePathFrom p x y → z ∈ p → x ≤ z ∧ z ≤ y
  | [], _, _, _, hp, _ => nomatch hp.2.1
  | [a], x, y, z, hp, hz => by
    obtain ⟨_, hx, hy⟩ := hp
    simp only [List.head?_cons, Option.some.injEq] at hx
    simp only [List.getLast?_singleton, Option.some.injEq] at hy
    simp only [List.mem_singleton] at hz
    subst hx hy hz; exact ⟨le_rfl, le_rfl⟩
  | a :: b :: rest, x, y, z, hp, hz => by
    obtain ⟨hch, hx, hy⟩ := hp
    simp only [List.head?_cons, Option.some.injEq] at hx
    subst hx
    rw [List.isChain_cons_cons] at hch
    have htail : IsMonotonePathFrom (b :: rest) b y := ⟨hch.2, rfl, by simpa using hy⟩
    rcases List.mem_cons.1 hz with rfl | hmem
    · exact ⟨le_rfl, hch.1.le.trans htail.le⟩
    · have hb := htail.mem_bounds hmem
      exact ⟨hch.1.le.trans hb.1, hb.2⟩

theorem pathAlt_add_one_le_length {n : ℕ} (f : BooleanFunction n) :
    ∀ {p : List (BitString n)}, p ≠ [] → pathAlt f p + 1 ≤ p.length
  | [], h => absurd rfl h
  | [_], _ => by simp [pathAlt]
  | a :: b :: rest, _ => by
    have ih := pathAlt_add_one_le_length f (p := b :: rest) (List.cons_ne_nil _ _)
    simp only [pathAlt, List.length_cons] at ih ⊢
    split_ifs <;> omega

theorem IsMonotonePathFrom.pathAlt_le {n : ℕ} (f : BooleanFunction n)
    {p : List (BitString n)} {x y : BitString n} (hp : IsMonotonePathFrom p x y) :
    pathAlt f p ≤ weight y - weight x := by
  have h1 := pathAlt_add_one_le_length f hp.ne_nil
  have h2 := hp.length_eq
  omega

theorem pathAlt_ge_one_of_ne {n : ℕ} (f : BooleanFunction n) :
    ∀ {p : List (BitString n)} {x y : BitString n},
      p.head? = some x → p.getLast? = some y → f x ≠ f y → 1 ≤ pathAlt f p
  | [], _, _, hx, _, _ => by simp at hx
  | [a], x, y, hx, hy, hne => by
    simp only [List.head?_cons, Option.some.injEq] at hx
    simp only [List.getLast?_singleton, Option.some.injEq] at hy
    subst hx hy; exact absurd rfl hne
  | a :: b :: rest, x, y, hx, hy, hne => by
    simp only [List.head?_cons, Option.some.injEq] at hx
    subst hx
    simp only [pathAlt]
    by_cases hab : f a = f b
    · rw [hab] at hne
      have ih := pathAlt_ge_one_of_ne f (p := b :: rest) rfl (by simpa using hy) hne
      omega
    · simp [hab]

theorem pathAlt_eq_zero_of_forall_eq {n : ℕ} (f : BooleanFunction n) (c : Bool) :
    ∀ {p : List (BitString n)}, (∀ z ∈ p, f z = c) → pathAlt f p = 0
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: rest, hall => by
    have ha : f a = c := hall a (by simp)
    have hb : f b = c := hall b (by simp)
    have hrest : ∀ z ∈ b :: rest, f z = c := fun z hz => hall z (List.mem_cons_of_mem a hz)
    simp [pathAlt, ha, hb, pathAlt_eq_zero_of_forall_eq f c hrest]

theorem exists_isMonotonePathFrom {n : ℕ} {x y : BitString n} (hxy : x ≤ y) :
    ∃ p : List (BitString n), IsMonotonePathFrom p x y := by
  have hmain : ∀ k : ℕ, ∀ x y : BitString n, x ≤ y → weight y - weight x = k →
      ∃ p : List (BitString n), IsMonotonePathFrom p x y := by
    intro k
    induction k with
    | zero =>
      intro x y hxy hdiff
      have hsub : (univ.filter fun i => x i = true) ⊆ (univ.filter fun i => y i = true) := by
        intro i hi
        simp only [mem_filter, mem_univ, true_and] at hi ⊢
        have := hxy i; rw [hi] at this; exact le_antisymm (Bool.le_true _) this
      have hwle : weight x ≤ weight y := card_le_card hsub
      have hweq : weight x = weight y := by omega
      have hfeq : (univ.filter fun i => x i = true) = (univ.filter fun i => y i = true) :=
        Finset.eq_of_subset_of_card_le hsub (by simpa [weight] using hweq.ge)
      have heq : x = y := by
        funext i
        have hiff : x i = true ↔ y i = true := by
          have := Finset.ext_iff.1 hfeq i
          simpa using this
        cases hx : x i <;> cases hy : y i <;> simp_all
      subst heq
      exact ⟨[x], List.isChain_singleton x, rfl, rfl⟩
    | succ k ih =>
      intro x y hxy hdiff
      have hex : ∃ j : Fin n, x j = false ∧ y j = true := by
        by_contra hall
        push Not at hall
        have hsub : (univ.filter fun i => y i = true) ⊆ (univ.filter fun i => x i = true) := by
          intro i hi
          simp only [mem_filter, mem_univ, true_and] at hi ⊢
          cases hx : x i with
          | true => rfl
          | false => exact absurd hi (hall i hx)
        have : weight y ≤ weight x := card_le_card hsub
        omega
      obtain ⟨j, hxj, hyj⟩ := hex
      set x' := Function.update x j true
      have hstep : IsMonotoneStep x x' := ⟨j, hxj, rfl⟩
      have hx'y : x' ≤ y := fun i => by
        by_cases hi : i = j
        · subst hi; simp [x', hyj]
        · simp [x', hi, hxy i]
      have hdiff' : weight y - weight x' = k := by
        have hw := hstep.weight_eq
        have hle' : weight x' ≤ weight y := card_le_card fun i hi => by
          simp only [mem_filter, mem_univ, true_and] at hi ⊢
          have := hx'y i; rw [hi] at this; exact le_antisymm (Bool.le_true _) this
        omega
      obtain ⟨q, hqch, hqh, hql⟩ := ih x' y hx'y hdiff'
      cases q with
      | nil => simp at hqh
      | cons b rest =>
        simp only [List.head?_cons, Option.some.injEq] at hqh
        subst hqh
        refine ⟨x :: x' :: rest, ?_, rfl, by simpa using hql⟩
        rw [List.isChain_cons_cons]
        exact ⟨hstep, hqch⟩
  exact hmain (weight y - weight x) x y hxy rfl

/-- Concatenating two monotone paths sharing an endpoint preserves `IsMonotonePathFrom` and adds
their alternating numbers. -/
theorem isMonotonePathFrom_append_tail {n : ℕ} (f : BooleanFunction n) :
    ∀ {p q : List (BitString n)} {x z y : BitString n},
      IsMonotonePathFrom p x z → IsMonotonePathFrom q z y →
      IsMonotonePathFrom (p ++ q.tail) x y ∧
        pathAlt f (p ++ q.tail) = pathAlt f p + pathAlt f q
  | [], _, _, _, _, hp, _ => nomatch hp.2.1
  | [a], q, x, z, y, hp, hq => by
    obtain ⟨_, hx, hz⟩ := hp
    simp only [List.head?_cons, Option.some.injEq] at hx
    simp only [List.getLast?_singleton, Option.some.injEq] at hz
    subst hx hz
    cases q with
    | nil => exact nomatch hq.2.1
    | cons c r =>
      obtain ⟨hqch, hqh, hql⟩ := hq
      simp only [List.head?_cons, Option.some.injEq] at hqh
      subst hqh
      simp [IsMonotonePathFrom, hqch, hql, pathAlt]
  | a :: b :: rest, q, x, z, y, hp, hq => by
    obtain ⟨hpch, hph, hpl⟩ := hp
    simp only [List.head?_cons, Option.some.injEq] at hph
    subst hph
    rw [List.isChain_cons_cons] at hpch
    have hptail : IsMonotonePathFrom (b :: rest) b z := ⟨hpch.2, rfl, by simpa using hpl⟩
    obtain ⟨⟨hch', hh', hl'⟩, halt'⟩ := isMonotonePathFrom_append_tail f hptail hq
    have hcons : (a :: b :: rest) ++ q.tail = a :: ((b :: rest) ++ q.tail) := rfl
    rw [hcons]
    have hsub : (b :: rest) ++ q.tail = b :: (rest ++ q.tail) := rfl
    rw [hsub] at hch' hh' hl' halt' ⊢
    refine ⟨⟨?_, rfl, by simpa using hl'⟩, ?_⟩
    · rw [List.isChain_cons_cons]
      exact ⟨hpch.1, hch'⟩
    · simp only [pathAlt] at halt' ⊢
      omega

/-- Reversing a monotone path and complementing every bitstring produces a monotone path for
`flipInputs f` with the same alternating number. -/
theorem isMonotonePathFrom_reverse_map_notBit {n : ℕ} (f : BooleanFunction n) :
    ∀ {p : List (BitString n)} {x y : BitString n},
      IsMonotonePathFrom p x y →
      IsMonotonePathFrom (p.reverse.map notBit) (notBit y) (notBit x) ∧
        pathAlt (flipInputs f) (p.reverse.map notBit) = pathAlt f p
  | [], _, _, hp => nomatch hp.2.1
  | [a], x, y, hp => by
    obtain ⟨_, hx, hy⟩ := hp
    simp only [List.head?_cons, Option.some.injEq] at hx
    simp only [List.getLast?_singleton, Option.some.injEq] at hy
    subst hx hy
    simp [IsMonotonePathFrom, pathAlt]
  | a :: b :: rest, x, y, hp => by
    obtain ⟨hpch, hph, hpl⟩ := hp
    simp only [List.head?_cons, Option.some.injEq] at hph
    subst hph
    rw [List.isChain_cons_cons] at hpch
    have hptail : IsMonotonePathFrom (b :: rest) b y := ⟨hpch.2, rfl, by simpa using hpl⟩
    obtain ⟨hrev, halt⟩ := isMonotonePathFrom_reverse_map_notBit f hptail
    have hstep_path : IsMonotonePathFrom [notBit b, notBit a] (notBit b) (notBit a) := by
      refine ⟨?_, rfl, rfl⟩
      rw [List.isChain_cons_cons]
      exact ⟨hpch.1.notBit, List.isChain_singleton _⟩
    obtain ⟨hcat, hcat_alt⟩ :=
      isMonotonePathFrom_append_tail (flipInputs f) hrev hstep_path
    have hlist : (a :: b :: rest).reverse.map notBit =
        ((b :: rest).reverse.map notBit) ++ ([notBit b, notBit a]).tail := by
      simp [List.reverse_cons]
    rw [hlist]
    refine ⟨hcat, ?_⟩
    rw [hcat_alt, halt]
    simp only [pathAlt, flipInputs, notBit_notBit, add_zero]
    by_cases h : f a = f b
    · simp [h]
    · have h' : f b ≠ f a := Ne.symm h
      simp [h, h', add_comm]

/-- Splitting a monotone path at its first value change yields a suffix of alternation `pathAlt - 1`
starting at a point `z` with `f z ≠ f x`. -/
theorem exists_suffix_of_pathAlt_pos {n : ℕ} (f : BooleanFunction n) :
    ∀ {p : List (BitString n)} {x y : BitString n},
      IsMonotonePathFrom p x y → 1 ≤ pathAlt f p →
      ∃ z q, x ≤ z ∧ z ≤ y ∧ f z ≠ f x ∧ IsMonotonePathFrom q z y ∧
        pathAlt f p = 1 + pathAlt f q
  | [], _, _, hp, _ => nomatch hp.2.1
  | [_], _, _, _, hpos => by simp [pathAlt] at hpos
  | a :: b :: rest, x, y, hp, hpos => by
    obtain ⟨hch, hx, hy⟩ := hp
    simp only [List.head?_cons, Option.some.injEq] at hx
    subst hx
    rw [List.isChain_cons_cons] at hch
    have htail : IsMonotonePathFrom (b :: rest) b y := ⟨hch.2, rfl, by simpa using hy⟩
    by_cases hab : f a ≠ f b
    · refine ⟨b, b :: rest, hch.1.le, htail.le, hab.symm, htail, ?_⟩
      simp [pathAlt, hab]
    · push Not at hab
      simp only [pathAlt, hab, ne_eq, not_true_eq_false, ↓reduceIte, zero_add] at hpos ⊢
      obtain ⟨z, q, hbz, hzy, hfz, hq, halt⟩ := exists_suffix_of_pathAlt_pos f htail hpos
      exact ⟨z, q, hch.1.le.trans hbz, hzy, hab ▸ hfz, hq, halt⟩

/-! ### Alternating number `altBetween`, `alt`, max/min terms, and zebra functions -/

/-- **Definition 15** (`alt(x, y)`): the maximum alternating number of any monotone path from `x`
to `y`. -/
noncomputable def altBetween {n : ℕ} (f : BooleanFunction n) (x y : BitString n) : ℕ :=
  sSup {m | ∃ p : List (BitString n), IsMonotonePathFrom p x y ∧ pathAlt f p = m}

/-- **Definition 15** (`alt(f)`): the maximum alternating number of any monotone path from `0ⁿ` to
`1ⁿ`. -/
@[expose] noncomputable def alt {n : ℕ} (f : BooleanFunction n) : ℕ :=
  altBetween f (botBit n) (topBit n)

/-- **Definition 15a** (max term): `u ≠ 1ⁿ` such that every `z > u` has `f(z) = f(1ⁿ) ≠ f(u)`. -/
@[expose] def IsMaxTerm {n : ℕ} (f : BooleanFunction n) (u : BitString n) : Prop :=
  u ≠ topBit n ∧ ∀ z : BitString n, u < z → f z = f (topBit n) ∧ f z ≠ f u

/-- **Definition 15b** (min term): `d ≠ 0ⁿ` such that every `z < d` has `f(z) = f(0ⁿ) ≠ f(d)`. -/
@[expose] def IsMinTerm {n : ℕ} (f : BooleanFunction n) (d : BitString n) : Prop :=
  d ≠ botBit n ∧ ∀ z : BitString n, z < d → f z = f (botBit n) ∧ f z ≠ f d

/-- **Definition 16** (zebra function): every monotone path from `0ⁿ` to `1ⁿ` has the same
alternating number. -/
@[expose] def IsZebra {n : ℕ} (f : BooleanFunction n) : Prop :=
  ∀ p q : List (BitString n),
    IsMonotonePathFrom p (botBit n) (topBit n) →
    IsMonotonePathFrom q (botBit n) (topBit n) →
    pathAlt f p = pathAlt f q

theorem altBetween_bddAbove {n : ℕ} (f : BooleanFunction n) (x y : BitString n) :
    BddAbove {m | ∃ p : List (BitString n), IsMonotonePathFrom p x y ∧ pathAlt f p = m} := by
  refine ⟨n, ?_⟩
  rintro m ⟨p, hp, rfl⟩
  have hw : weight y ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  exact (hp.pathAlt_le f).trans ((Nat.sub_le _ _).trans hw)

theorem pathAlt_le_altBetween {n : ℕ} {f : BooleanFunction n} {p : List (BitString n)}
    {x y : BitString n} (hp : IsMonotonePathFrom p x y) :
    pathAlt f p ≤ altBetween f x y := by
  unfold altBetween
  exact le_csSup (altBetween_bddAbove f x y) ⟨p, hp, rfl⟩

theorem altBetween_le_of_forall {n : ℕ} {f : BooleanFunction n} {x y : BitString n} {k : ℕ}
    (hxy : x ≤ y) (h : ∀ p, IsMonotonePathFrom p x y → pathAlt f p ≤ k) :
    altBetween f x y ≤ k := by
  unfold altBetween
  obtain ⟨p₀, hp₀⟩ := exists_isMonotonePathFrom hxy
  refine csSup_le ⟨pathAlt f p₀, p₀, hp₀, rfl⟩ ?_
  rintro m ⟨p, hp, rfl⟩
  exact h p hp

theorem exists_isMonotonePathFrom_pathAlt_eq {n : ℕ} (f : BooleanFunction n)
    {x y : BitString n} (hxy : x ≤ y) :
    ∃ p : List (BitString n), IsMonotonePathFrom p x y ∧ pathAlt f p = altBetween f x y := by
  unfold altBetween
  obtain ⟨p₀, hp₀⟩ := exists_isMonotonePathFrom hxy
  have hne : ({m | ∃ p : List (BitString n), IsMonotonePathFrom p x y ∧ pathAlt f p = m} :
      Set ℕ).Nonempty := ⟨pathAlt f p₀, p₀, hp₀, rfl⟩
  exact Nat.sSup_mem hne (altBetween_bddAbove f x y)

theorem altBetween_le_weight_sub {n : ℕ} (f : BooleanFunction n) {x y : BitString n}
    (hxy : x ≤ y) : altBetween f x y ≤ weight y - weight x :=
  altBetween_le_of_forall hxy fun _ hp => hp.pathAlt_le f

theorem altBetween_self {n : ℕ} (f : BooleanFunction n) (x : BitString n) :
    altBetween f x x = 0 :=
  Nat.le_zero.1 ((altBetween_le_weight_sub f le_rfl).trans (by simp))

theorem altBetween_add_le {n : ℕ} (f : BooleanFunction n) {x z y : BitString n}
    (hxz : x ≤ z) (hzy : z ≤ y) :
    altBetween f x z + altBetween f z y ≤ altBetween f x y := by
  obtain ⟨p, hp, hpa⟩ := exists_isMonotonePathFrom_pathAlt_eq f hxz
  obtain ⟨q, hq, hqa⟩ := exists_isMonotonePathFrom_pathAlt_eq f hzy
  obtain ⟨hcat, hcat_alt⟩ := isMonotonePathFrom_append_tail f hp hq
  rw [← hpa, ← hqa, ← hcat_alt]
  exact pathAlt_le_altBetween hcat

theorem altBetween_ge_one_of_ne {n : ℕ} (f : BooleanFunction n) {x y : BitString n}
    (hxy : x ≤ y) (hne : f x ≠ f y) : 1 ≤ altBetween f x y := by
  obtain ⟨p, hp⟩ := exists_isMonotonePathFrom hxy
  exact (pathAlt_ge_one_of_ne f hp.2.1 hp.2.2 hne).trans (pathAlt_le_altBetween hp)

theorem altBetween_eq_zero_iff {n : ℕ} (f : BooleanFunction n) {x y : BitString n}
    (hxy : x ≤ y) : altBetween f x y = 0 ↔ ∀ z, x ≤ z → z ≤ y → f z = f x := by
  constructor
  · intro h0 z hxz hzy
    by_contra hne
    have h1 := altBetween_ge_one_of_ne f hxz (Ne.symm hne)
    have hadd := altBetween_add_le f hxz hzy
    omega
  · intro hall
    refine Nat.le_zero.1 (altBetween_le_of_forall hxy fun p hp => ?_)
    rw [pathAlt_eq_zero_of_forall_eq f (f x) fun z hz => by
      have hb := hp.mem_bounds hz
      exact hall z hb.1 hb.2]

theorem alt_eq_zero_iff {n : ℕ} (f : BooleanFunction n) :
    alt f = 0 ↔ Function.IsConst f := by
  rw [alt, altBetween_eq_zero_iff f (botBit_le _)]
  constructor
  · intro h x y
    rw [h x (botBit_le x) (le_topBit x), h y (botBit_le y) (le_topBit y)]
  · intro h z _ _
    exact h z (botBit n)

theorem altBetween_flipInputs {n : ℕ} (f : BooleanFunction n) {x y : BitString n}
    (hxy : x ≤ y) :
    altBetween (flipInputs f) (notBit y) (notBit x) = altBetween f x y := by
  refine le_antisymm ?_ ?_
  · refine altBetween_le_of_forall (notBit_le_notBit hxy) fun p hp => ?_
    obtain ⟨hp', halt⟩ := isMonotonePathFrom_reverse_map_notBit (flipInputs f) hp
    rw [notBit_notBit, notBit_notBit] at hp'
    rw [flipInputs_flipInputs] at halt
    rw [← halt]
    exact pathAlt_le_altBetween hp'
  · refine altBetween_le_of_forall hxy fun p hp => ?_
    obtain ⟨hp', halt⟩ := isMonotonePathFrom_reverse_map_notBit f hp
    rw [← halt]
    exact pathAlt_le_altBetween hp'

theorem alt_flipInputs {n : ℕ} (f : BooleanFunction n) :
    alt (flipInputs f) = alt f := by
  simpa [alt] using altBetween_flipInputs f (botBit_le (topBit n))

theorem alt_negBool {n : ℕ} (f : BooleanFunction n) :
    alt (negBool f) = alt f := by
  refine le_antisymm ?_ ?_
  · refine altBetween_le_of_forall (botBit_le _) fun p hp => ?_
    rw [pathAlt_negBool]
    exact pathAlt_le_altBetween hp
  · refine altBetween_le_of_forall (botBit_le _) fun p hp => ?_
    rw [← pathAlt_negBool f p]
    exact pathAlt_le_altBetween hp

theorem IsZebra.pathAlt_eq_alt {n : ℕ} {f : BooleanFunction n} (hz : IsZebra f)
    {p : List (BitString n)} (hp : IsMonotonePathFrom p (botBit n) (topBit n)) :
    pathAlt f p = alt f := by
  obtain ⟨q, hq, hq_eq⟩ := exists_isMonotonePathFrom_pathAlt_eq f (botBit_le (topBit n))
  exact (hz p q hp hq).trans hq_eq

theorem isZebra_flipInputs {n : ℕ} {f : BooleanFunction n} (hz : IsZebra f) :
    IsZebra (flipInputs f) := by
  intro p q hp hq
  obtain ⟨hp', haltp⟩ := isMonotonePathFrom_reverse_map_notBit (flipInputs f) hp
  obtain ⟨hq', haltq⟩ := isMonotonePathFrom_reverse_map_notBit (flipInputs f) hq
  rw [notBit_topBit, notBit_botBit] at hp' hq'
  rw [flipInputs_flipInputs] at haltp haltq
  rw [← haltp, ← haltq]
  exact hz _ _ hp' hq'

theorem exists_isMinTerm_le_of_ne {n : ℕ} {f : BooleanFunction n} {w : BitString n}
    (hw : f w ≠ f (botBit n)) : ∃ d : BitString n, d ≤ w ∧ IsMinTerm f d := by
  let S : Finset (BitString n) := univ.filter fun z => z ≤ w ∧ f z ≠ f (botBit n)
  have hne : S.Nonempty := ⟨w, mem_filter.2 ⟨mem_univ w, le_rfl, hw⟩⟩
  obtain ⟨d, hdS, hmin⟩ := exists_min_image S weight hne
  obtain ⟨hdw, hfd⟩ := (mem_filter.1 hdS).2
  refine ⟨d, hdw, ?_, ?_⟩
  · intro heq; rw [heq] at hfd; exact hfd rfl
  · intro z hzd
    have hzw : z ≤ w := hzd.le.trans hdw
    have hwlt : weight z < weight d := by
      have hsub : (univ.filter fun i => z i = true) ⊂ (univ.filter fun i => d i = true) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun i hi => ?_, fun heq => hzd.ne ?_⟩
        · simp only [mem_filter, mem_univ, true_and] at hi ⊢
          have := hzd.le i; rw [hi] at this; exact le_antisymm (Bool.le_true _) this
        · funext i
          have hiff : z i = true ↔ d i = true := by
            have := Finset.ext_iff.1 heq i; simpa using this
          cases hz' : z i <;> cases hd' : d i <;> simp_all
      exact card_lt_card hsub
    have hfz : f z = f (botBit n) := by
      by_contra hne'
      have hzS : z ∈ S := mem_filter.2 ⟨mem_univ z, hzw, hne'⟩
      have := hmin z hzS
      omega
    exact ⟨hfz, hfz.symm ▸ hfd.symm⟩

theorem exists_isMaxTerm_ge_of_ne {n : ℕ} {f : BooleanFunction n} {w : BitString n}
    (hw : f w ≠ f (topBit n)) : ∃ u : BitString n, w ≤ u ∧ IsMaxTerm f u := by
  have hw' : flipInputs f (notBit w) ≠ flipInputs f (botBit n) := by
    simpa [flipInputs] using hw
  obtain ⟨d, hdw, hd_ne, hd_lt⟩ := exists_isMinTerm_le_of_ne hw'
  refine ⟨notBit d, ?_, ?_, ?_⟩
  · simpa using notBit_le_notBit hdw
  · intro heq; apply hd_ne; rw [← notBit_notBit d, heq, notBit_topBit]
  · intro z huz
    have hlt : notBit z < d := by
      refine lt_of_le_of_ne (by simpa using notBit_le_notBit huz.le) fun heq => huz.ne ?_
      rw [← notBit_notBit z, heq]
    have hres := hd_lt (notBit z) hlt
    simpa [flipInputs] using hres

theorem altBetween_eq_one_of_isMaxTerm {n : ℕ} {f : BooleanFunction n} {u : BitString n}
    (hu : IsMaxTerm f u) : altBetween f u (topBit n) = 1 := by
  have hult : u < topBit n := lt_of_le_of_ne (le_topBit u) hu.1
  have hne : f u ≠ f (topBit n) := (hu.2 (topBit n) hult).2.symm
  refine le_antisymm ?_ (altBetween_ge_one_of_ne f (le_topBit u) hne)
  refine altBetween_le_of_forall (le_topBit u) fun p hp => ?_
  cases p with
  | nil => exact nomatch hp.2.1
  | cons a rest =>
    obtain ⟨hch, ha, hlast⟩ := hp
    simp only [List.head?_cons, Option.some.injEq] at ha
    subst ha
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      exact absurd hlast hu.1
    | cons b r =>
      rw [List.isChain_cons_cons] at hch
      have htail : IsMonotonePathFrom (b :: r) b (topBit n) := ⟨hch.2, rfl, by simpa using hlast⟩
      have hconst : ∀ z ∈ b :: r, f z = f (topBit n) := fun z hz =>
        (hu.2 z (lt_of_lt_of_le hch.1.lt (htail.mem_bounds hz).1)).1
      simp only [pathAlt, pathAlt_eq_zero_of_forall_eq f (f (topBit n)) hconst, add_zero]
      split_ifs <;> omega

theorem altBetween_eq_one_of_isMinTerm {n : ℕ} {f : BooleanFunction n} {d : BitString n}
    (hd : IsMinTerm f d) : altBetween f (botBit n) d = 1 := by
  have hmax : IsMaxTerm (flipInputs f) (notBit d) := by
    refine ⟨fun heq => hd.1 (by rw [← notBit_notBit d, heq, notBit_topBit]), fun z hz => ?_⟩
    have hlt : notBit z < d := by
      refine lt_of_le_of_ne (by simpa using notBit_le_notBit hz.le) fun heq => hz.ne ?_
      rw [← notBit_notBit z, heq]
    simpa [flipInputs] using hd.2 (notBit z) hlt
  have h1 := altBetween_eq_one_of_isMaxTerm hmax
  rw [← notBit_botBit n, altBetween_flipInputs f (botBit_le d)] at h1
  exact h1

/-! ### Subcube restrictions and their alternating number, certificates, and block sensitivity -/

/-- Coordinates where `u` equals `true`. -/
@[expose] def onesSet {n : ℕ} (u : BitString n) : Finset (Fin n) :=
  univ.filter fun i => u i = true

/-- Coordinates where `u` equals `false`. -/
@[expose] def zerosSet {n : ℕ} (u : BitString n) : Finset (Fin n) :=
  univ.filter fun i => u i = false

theorem mem_onesSet {n : ℕ} {u : BitString n} {i : Fin n} :
    i ∈ onesSet u ↔ u i = true := by
  simp [onesSet]

theorem mem_zerosSet {n : ℕ} {u : BitString n} {i : Fin n} :
    i ∈ zerosSet u ↔ u i = false := by
  simp [zerosSet]

/-- Canonical bijection `Fin #S ≃ S`. -/
noncomputable def finEquivSet {n : ℕ} (S : Finset (Fin n)) : Fin #S ≃ S :=
  (Fintype.equivOfCardEq (by simp)).symm

/-- Embed a bitstring on `#S` coordinates into `{0,1}ⁿ` by fixing outside `S` to `x`. -/
@[expose] noncomputable def subcubeEmbed {n : ℕ} (x : BitString n) (S : Finset (Fin n))
    (y : BitString #S) : BitString n :=
  fun i => if hi : i ∈ S then y ((finEquivSet S).symm ⟨i, hi⟩) else x i

theorem subcubeEmbed_apply_mem {n : ℕ} (x : BitString n) (S : Finset (Fin n))
    (y : BitString #S) {i : Fin n} (hi : i ∈ S) :
    subcubeEmbed x S y i = y ((finEquivSet S).symm ⟨i, hi⟩) := by
  simp [subcubeEmbed, hi]

theorem subcubeEmbed_apply_notMem {n : ℕ} (x : BitString n) (S : Finset (Fin n))
    (y : BitString #S) {i : Fin n} (hi : i ∉ S) :
    subcubeEmbed x S y i = x i := by
  simp [subcubeEmbed, hi]

/-- Project a bitstring on `{0,1}ⁿ` onto `#S` coordinates. -/
@[expose] noncomputable def subcubeProj {n : ℕ} (S : Finset (Fin n))
    (z : BitString n) : BitString #S :=
  fun j => z (finEquivSet S j).1

theorem subcubeProj_apply {n : ℕ} (S : Finset (Fin n)) (z : BitString n) (j : Fin #S) :
    subcubeProj S z j = z (finEquivSet S j).1 := rfl

/-- Restriction of `f` to the subcube fixing coordinates outside `S` to `x`. -/
@[expose] noncomputable def subcubeRestrict {n : ℕ} (f : BooleanFunction n) (x : BitString n)
    (S : Finset (Fin n)) : BooleanFunction #S :=
  fun y => f (subcubeEmbed x S y)

theorem subcubeRestrict_apply {n : ℕ} (f : BooleanFunction n) (x : BitString n)
    (S : Finset (Fin n)) (y : BitString #S) :
    subcubeRestrict f x S y = f (subcubeEmbed x S y) := rfl

theorem subcubeEmbed_subcubeProj {n : ℕ} {x z : BitString n} {S : Finset (Fin n)}
    (hagree : ∀ i, i ∉ S → z i = x i) :
    subcubeEmbed x S (subcubeProj S z) = z := by
  funext i
  by_cases hi : i ∈ S
  · simp only [subcubeEmbed, subcubeProj, hi, ↓reduceDIte, Equiv.apply_symm_apply]
  · simp only [subcubeEmbed, hi, ↓reduceDIte, hagree i hi]

theorem subcubeProj_subcubeEmbed {n : ℕ} (x : BitString n) (S : Finset (Fin n))
    (y : BitString #S) : subcubeProj S (subcubeEmbed x S y) = y := by
  funext j
  have hj : (finEquivSet S j).1 ∈ S := (finEquivSet S j).2
  simp only [subcubeProj, subcubeEmbed, hj, ↓reduceDIte]
  have hsymm : (finEquivSet S).symm ⟨(finEquivSet S j).1, hj⟩ = j := by
    change (finEquivSet S).symm (finEquivSet S j) = j
    exact (finEquivSet S).symm_apply_apply j
  rw [hsymm]

theorem maxApproxNdegThird_subcubeRestrict_le {n : ℕ} (f : BooleanFunction n)
    (x : BitString n) (S : Finset (Fin n)) :
    maxApproxNdegThird (subcubeRestrict f x S) ≤ maxApproxNdegThird f := by
  refine max_le ?_ ?_
  · exact (approxNdeg_restrict_le (by norm_num) f x S (finEquivSet S)).trans (le_max_left _ _)
  · exact (approxNdeg_restrict_le (by norm_num) (negBool f) x S (finEquivSet S)).trans
      (le_max_right _ _)

private theorem isMonotoneStep_subcubeEmbed {n : ℕ} (x : BitString n) (S : Finset (Fin n))
    {a b : BitString #S} (h : IsMonotoneStep a b) :
    IsMonotoneStep (subcubeEmbed x S a) (subcubeEmbed x S b) := by
  obtain ⟨j, hj, rfl⟩ := h
  set i₀ := (finEquivSet S j).1
  have hi₀ : i₀ ∈ S := (finEquivSet S j).2
  have hsymm : (finEquivSet S).symm ⟨i₀, hi₀⟩ = j := by
    change (finEquivSet S).symm (finEquivSet S j) = j
    exact (finEquivSet S).symm_apply_apply j
  refine ⟨i₀, by simp [subcubeEmbed, hi₀, hsymm, hj], ?_⟩
  funext i
  by_cases hi : i = i₀
  · subst hi; simp [subcubeEmbed, hi₀, hsymm]
  · rw [Function.update_of_ne hi]
    by_cases hiS : i ∈ S
    · have hne : (finEquivSet S).symm ⟨i, hiS⟩ ≠ j := fun heq => hi <| by
        have := congrArg (fun k => (finEquivSet S k).1) heq
        simpa [i₀] using this
      simp [subcubeEmbed, hiS, hne]
    · simp [subcubeEmbed, hiS]

private theorem isMonotonePathFrom_map_subcubeEmbed {n : ℕ} (f : BooleanFunction n)
    (x : BitString n) (S : Finset (Fin n)) :
    ∀ {p : List (BitString #S)} {a b : BitString #S},
      IsMonotonePathFrom p a b →
      IsMonotonePathFrom (p.map (subcubeEmbed x S)) (subcubeEmbed x S a) (subcubeEmbed x S b) ∧
        pathAlt f (p.map (subcubeEmbed x S)) = pathAlt (subcubeRestrict f x S) p
  | [], _, _, hp => nomatch hp.2.1
  | [u], a, b, hp => by
    obtain ⟨_, ha, hb⟩ := hp
    simp only [List.head?_cons, Option.some.injEq] at ha
    simp only [List.getLast?_singleton, Option.some.injEq] at hb
    subst ha hb
    simp [IsMonotonePathFrom, pathAlt]
  | u :: v :: rest, a, b, hp => by
    obtain ⟨hch, ha, hb⟩ := hp
    simp only [List.head?_cons, Option.some.injEq] at ha
    subst ha
    rw [List.isChain_cons_cons] at hch
    have htail : IsMonotonePathFrom (v :: rest) v b := ⟨hch.2, rfl, by simpa using hb⟩
    obtain ⟨⟨hch', hh', hl'⟩, halt⟩ := isMonotonePathFrom_map_subcubeEmbed f x S htail
    refine ⟨⟨?_, rfl, by simpa using hl'⟩, ?_⟩
    · rw [List.map_cons, List.map_cons, List.isChain_cons_cons]
      exact ⟨isMonotoneStep_subcubeEmbed x S hch.1, hch'⟩
    · simp only [List.map_cons, pathAlt, subcubeRestrict] at halt ⊢
      rw [halt]
      by_cases h : f (subcubeEmbed x S u) = f (subcubeEmbed x S v) <;> simp [h]

private theorem isMonotonePathFrom_map_subcubeProj {n : ℕ} (f : BooleanFunction n)
    (x : BitString n) (S : Finset (Fin n)) :
    ∀ {p : List (BitString n)} {a b : BitString n},
      IsMonotonePathFrom p a b →
      (∀ i, i ∉ S → a i = x i ∧ b i = x i) →
      IsMonotonePathFrom (p.map (subcubeProj S)) (subcubeProj S a) (subcubeProj S b) ∧
        pathAlt (subcubeRestrict f x S) (p.map (subcubeProj S)) = pathAlt f p
  | [], _, _, hp, _ => nomatch hp.2.1
  | [u], a, b, hp, _ => by
    obtain ⟨_, ha, hb⟩ := hp
    simp only [List.head?_cons, Option.some.injEq] at ha
    simp only [List.getLast?_singleton, Option.some.injEq] at hb
    subst ha hb
    simp [IsMonotonePathFrom, pathAlt]
  | u :: v :: rest, a, b, hp, hfix => by
    obtain ⟨hch, ha, hb⟩ := hp
    simp only [List.head?_cons, Option.some.injEq] at ha
    subst ha
    rw [List.isChain_cons_cons] at hch
    have htail : IsMonotonePathFrom (v :: rest) v b := ⟨hch.2, rfl, by simpa using hb⟩
    have hv_fix : ∀ i, i ∉ S → v i = x i ∧ b i = x i := fun i hi => by
      have h1 := hch.1.le i
      have h2 := htail.le i
      have ha' := (hfix i hi).1
      have hb' := (hfix i hi).2
      rw [ha'] at h1; rw [hb'] at h2
      exact ⟨le_antisymm h2 h1, hb'⟩
    obtain ⟨⟨hch', hh', hl'⟩, halt⟩ := isMonotonePathFrom_map_subcubeProj f x S htail hv_fix
    obtain ⟨j, hj, hv_eq⟩ := hch.1
    have hjS : j ∈ S := by
      by_contra hjnot
      have h1 : v j = x j := (hv_fix j hjnot).1
      have h2 : u j = x j := (hfix j hjnot).1
      have h3 : v j = true := by rw [hv_eq]; simp
      rw [hj] at h2; rw [h3] at h1; rw [← h2] at h1; exact Bool.noConfusion h1
    have hstep' : IsMonotoneStep (subcubeProj S u) (subcubeProj S v) := by
      refine ⟨(finEquivSet S).symm ⟨j, hjS⟩, ?_, ?_⟩
      · simp [subcubeProj, hj]
      · funext k
        by_cases hk : k = (finEquivSet S).symm ⟨j, hjS⟩
        · subst hk; simp [subcubeProj, hv_eq]
        · have hne : (finEquivSet S k).1 ≠ j := fun heq => hk <| by
            have hpair : finEquivSet S k = ⟨j, hjS⟩ := Subtype.ext heq
            rw [← hpair, Equiv.symm_apply_apply]
          simp [subcubeProj, hv_eq, hk, hne]
    have hu_emb : subcubeEmbed x S (subcubeProj S u) = u :=
      subcubeEmbed_subcubeProj fun i hi => (hfix i hi).1
    have hv_emb : subcubeEmbed x S (subcubeProj S v) = v :=
      subcubeEmbed_subcubeProj fun i hi => (hv_fix i hi).1
    refine ⟨⟨?_, rfl, by simpa using hl'⟩, ?_⟩
    · rw [List.map_cons, List.map_cons, List.isChain_cons_cons]
      exact ⟨hstep', hch'⟩
    · simp only [List.map_cons, pathAlt, subcubeRestrict, hu_emb, hv_emb] at halt ⊢
      rw [halt]

theorem altBetween_subcubeRestrict {n : ℕ} (f : BooleanFunction n)
    (x : BitString n) (S : Finset (Fin n)) {a b : BitString #S} (hab : a ≤ b) :
    altBetween (subcubeRestrict f x S) a b =
      altBetween f (subcubeEmbed x S a) (subcubeEmbed x S b) := by
  have hle : subcubeEmbed x S a ≤ subcubeEmbed x S b := fun i => by
    by_cases hi : i ∈ S
    · simp [subcubeEmbed, hi, hab _]
    · simp [subcubeEmbed, hi]
  refine le_antisymm ?_ ?_
  · refine altBetween_le_of_forall hab fun p hp => ?_
    obtain ⟨hp', halt⟩ := isMonotonePathFrom_map_subcubeEmbed f x S hp
    rw [← halt]
    exact pathAlt_le_altBetween hp'
  · refine altBetween_le_of_forall hle fun p hp => ?_
    obtain ⟨hp', halt⟩ := isMonotonePathFrom_map_subcubeProj f x S hp fun i hi => by
      simp [subcubeEmbed, hi]
    rw [subcubeProj_subcubeEmbed, subcubeProj_subcubeEmbed] at hp'
    rw [← halt]
    exact pathAlt_le_altBetween hp'

theorem subcubeEmbed_lower_bot {n : ℕ} (u : BitString n) :
    subcubeEmbed (botBit n) (onesSet u) (botBit #(onesSet u)) = botBit n := by
  funext i
  by_cases hi : i ∈ onesSet u <;> simp [subcubeEmbed, botBit, hi]

theorem subcubeEmbed_lower_top {n : ℕ} (u : BitString n) :
    subcubeEmbed (botBit n) (onesSet u) (topBit #(onesSet u)) = u := by
  funext i
  by_cases hi : i ∈ onesSet u
  · simp only [subcubeEmbed, topBit, hi, ↓reduceDIte]
    exact ((mem_filter.1 hi).2).symm
  · simp only [subcubeEmbed, botBit, hi, ↓reduceDIte]
    simp only [onesSet, mem_filter, mem_univ, true_and, Bool.not_eq_true] at hi
    exact hi.symm

theorem subcubeEmbed_upper_bot {n : ℕ} (u : BitString n) :
    subcubeEmbed (topBit n) (zerosSet u) (botBit #(zerosSet u)) = u := by
  funext i
  by_cases hi : i ∈ zerosSet u
  · simp only [subcubeEmbed, botBit, hi, ↓reduceDIte]
    exact ((mem_filter.1 hi).2).symm
  · simp only [subcubeEmbed, topBit, hi, ↓reduceDIte]
    simp only [zerosSet, mem_filter, mem_univ, true_and, Bool.not_eq_false] at hi
    exact hi.symm

theorem subcubeEmbed_upper_top {n : ℕ} (u : BitString n) :
    subcubeEmbed (topBit n) (zerosSet u) (topBit #(zerosSet u)) = topBit n := by
  funext i
  by_cases hi : i ∈ zerosSet u <;> simp [subcubeEmbed, topBit, hi]

theorem alt_lowerRestrict {n : ℕ} (f : BooleanFunction n) (u : BitString n) :
    alt (subcubeRestrict f (botBit n) (onesSet u)) = altBetween f (botBit n) u := by
  rw [alt, altBetween_subcubeRestrict f (botBit n) (onesSet u) (botBit_le _),
    subcubeEmbed_lower_bot, subcubeEmbed_lower_top]

theorem alt_upperRestrict {n : ℕ} (f : BooleanFunction n) (u : BitString n) :
    alt (subcubeRestrict f (topBit n) (zerosSet u)) = altBetween f u (topBit n) := by
  rw [alt, altBetween_subcubeRestrict f (topBit n) (zerosSet u) (botBit_le _),
    subcubeEmbed_upper_bot, subcubeEmbed_upper_top]

private theorem isZebra_lowerRestrict {n : ℕ} {f : BooleanFunction n} (hz : IsZebra f)
    (u : BitString n) : IsZebra (subcubeRestrict f (botBit n) (onesSet u)) := by
  intro p q hp hq
  obtain ⟨hp', haltp⟩ := isMonotonePathFrom_map_subcubeEmbed f (botBit n) (onesSet u) hp
  obtain ⟨hq', haltq⟩ := isMonotonePathFrom_map_subcubeEmbed f (botBit n) (onesSet u) hq
  rw [subcubeEmbed_lower_bot, subcubeEmbed_lower_top] at hp' hq'
  obtain ⟨r, hr⟩ := exists_isMonotonePathFrom (le_topBit u)
  obtain ⟨hpr, haltpr⟩ := isMonotonePathFrom_append_tail f hp' hr
  obtain ⟨hqr, haltqr⟩ := isMonotonePathFrom_append_tail f hq' hr
  have heq := hz _ _ hpr hqr
  omega

private theorem isZebra_upperRestrict {n : ℕ} {f : BooleanFunction n} (hz : IsZebra f)
    (u : BitString n) : IsZebra (subcubeRestrict f (topBit n) (zerosSet u)) := by
  intro p q hp hq
  obtain ⟨hp', haltp⟩ := isMonotonePathFrom_map_subcubeEmbed f (topBit n) (zerosSet u) hp
  obtain ⟨hq', haltq⟩ := isMonotonePathFrom_map_subcubeEmbed f (topBit n) (zerosSet u) hq
  rw [subcubeEmbed_upper_bot, subcubeEmbed_upper_top] at hp' hq'
  obtain ⟨r, hr⟩ := exists_isMonotonePathFrom (botBit_le u)
  obtain ⟨hrp, haltrp⟩ := isMonotonePathFrom_append_tail f hr hp'
  obtain ⟨hrq, haltrq⟩ := isMonotonePathFrom_append_tail f hr hq'
  have heq := hz _ _ hrp hrq
  omega

theorem certificateComplexityAt_le_subcubeRestrict_add {n : ℕ} (f : BooleanFunction n)
    {x z : BitString n} (S : Finset (Fin n)) (hagree : ∀ i, i ∉ S → z i = x i) :
    certificateComplexityAt f z ≤
      certificateComplexityAt (subcubeRestrict f x S) (subcubeProj S z) + #(Sᶜ) := by
  obtain ⟨T, hTcert, hTcard⟩ :=
    exists_isCertificate_card_eq (subcubeRestrict f x S) (subcubeProj S z)
  let C : Finset (Fin n) := T.image (fun j => (finEquivSet S j).1) ∪ Sᶜ
  have hCcert : IsCertificate f z C := by
    intro w hw
    have hw_out : ∀ i, i ∉ S → w i = x i := fun i hi => by
      have hiC : i ∈ C := mem_union_right _ (mem_compl.2 hi)
      rw [hw i hiC, hagree i hi]
    have hw_emb : subcubeEmbed x S (subcubeProj S w) = w := subcubeEmbed_subcubeProj hw_out
    have hz_emb : subcubeEmbed x S (subcubeProj S z) = z := subcubeEmbed_subcubeProj hagree
    have hproj_eq : ∀ j ∈ T, subcubeProj S w j = subcubeProj S z j := fun j hj => by
      exact hw (finEquivSet S j).1 (mem_union_left _ (mem_image.2 ⟨j, hj, rfl⟩))
    have hval := hTcert (subcubeProj S w) hproj_eq
    simpa [subcubeRestrict, hw_emb, hz_emb] using hval
  calc certificateComplexityAt f z ≤ #C := certificateComplexityAt_le hCcert
    _ ≤ #(T.image (fun j => (finEquivSet S j).1)) + #(Sᶜ) := card_union_le _ _
    _ ≤ #T + #(Sᶜ) := Nat.add_le_add_right card_image_le _
    _ = certificateComplexityAt (subcubeRestrict f x S) (subcubeProj S z) + #(Sᶜ) := by
        rw [hTcard]

theorem blockSensitivityAt_le_subcubeRestrict_add {n : ℕ} (f : BooleanFunction n)
    {x z : BitString n} (S : Finset (Fin n)) (hagree : ∀ i, i ∉ S → z i = x i) :
    blockSensitivityAt f z ≤
      blockSensitivityAt (subcubeRestrict f x S) (subcubeProj S z) + #(Sᶜ) := by
  classical
  refine Finset.sup_le fun F hF => ?_
  have hFs : IsSensitiveFamily f z F := mem_sensitiveFamilies.1 hF
  let F₁ : Finset (Block n) := F.filter fun B => B ⊆ S
  let F₂ : Finset (Block n) := F.filter fun B => ¬ B ⊆ S
  have hcardF : #F = #F₁ + #F₂ := (card_filter_add_card_filter_not _).symm
  let pullBlock : Block n → Block #S :=
    fun B => univ.filter fun j : Fin #S => (finEquivSet S j).1 ∈ B
  have hpull_inj : Set.InjOn pullBlock F₁ := by
    intro B₁ hB₁ B₂ hB₂ heq
    have hsub₁ : B₁ ⊆ S := (mem_filter.1 hB₁).2
    have hsub₂ : B₂ ⊆ S := (mem_filter.1 hB₂).2
    ext i
    constructor
    · intro hi₁
      have hiS : i ∈ S := hsub₁ hi₁
      set j := (finEquivSet S).symm ⟨i, hiS⟩
      have hj₁ : j ∈ pullBlock B₁ := mem_filter.2 ⟨mem_univ j, by simpa [j] using hi₁⟩
      rw [heq] at hj₁
      simpa [pullBlock, j] using (mem_filter.1 hj₁).2
    · intro hi₂
      have hiS : i ∈ S := hsub₂ hi₂
      set j := (finEquivSet S).symm ⟨i, hiS⟩
      have hj₂ : j ∈ pullBlock B₂ := mem_filter.2 ⟨mem_univ j, by simpa [j] using hi₂⟩
      rw [← heq] at hj₂
      simpa [pullBlock, j] using (mem_filter.1 hj₂).2
  have hfam₁ :
      IsSensitiveFamily (subcubeRestrict f x S) (subcubeProj S z) (F₁.image pullBlock) := by
    constructor
    · intro B' hB'
      obtain ⟨B, hBF₁, rfl⟩ := mem_image.1 hB'
      have hBF : B ∈ F := (mem_filter.1 hBF₁).1
      have hBS : B ⊆ S := (mem_filter.1 hBF₁).2
      have hsensB : f (flipBlock B z) ≠ f z := hFs.1 B hBF
      have hz_emb : subcubeEmbed x S (subcubeProj S z) = z := subcubeEmbed_subcubeProj hagree
      have hflip_emb :
          subcubeEmbed x S (flipBlock (pullBlock B) (subcubeProj S z)) = flipBlock B z := by
        funext i
        by_cases hiS : i ∈ S
        · set j := (finEquivSet S).symm ⟨i, hiS⟩
          have hj_mem : j ∈ pullBlock B ↔ i ∈ B := by simp [pullBlock, j]
          by_cases hiB : i ∈ B
          · simp [subcubeEmbed, hiS, j, flipBlock_apply_of_mem (hj_mem.2 hiB),
              flipBlock_apply_of_mem hiB, subcubeProj]
          · simp [subcubeEmbed, hiS, j, flipBlock_apply_of_notMem (mt hj_mem.1 hiB),
              flipBlock_apply_of_notMem hiB, subcubeProj]
        · have hiB : i ∉ B := fun hiB => hiS (hBS hiB)
          simp [subcubeEmbed, hiS, flipBlock_apply_of_notMem hiB, hagree i hiS]
      change subcubeRestrict f x S (flipBlock (pullBlock B) (subcubeProj S z)) ≠
        subcubeRestrict f x S (subcubeProj S z)
      simp only [subcubeRestrict, hflip_emb, hz_emb]
      exact hsensB
    · intro P' hP' Q' hQ' hne
      obtain ⟨P, hPF₁, rfl⟩ := mem_image.1 hP'
      obtain ⟨Q, hQF₁, rfl⟩ := mem_image.1 hQ'
      have hPQ : P ≠ Q := fun heq => hne (congrArg pullBlock heq)
      have hdisj : Disjoint P Q := hFs.2 (mem_filter.1 hPF₁).1 (mem_filter.1 hQF₁).1 hPQ
      refine Finset.disjoint_left.2 fun j hjP hjQ => ?_
      exact Finset.disjoint_left.1 hdisj (mem_filter.1 hjP).2 (mem_filter.1 hjQ).2
  have hle₁ : #F₁ ≤ blockSensitivityAt (subcubeRestrict f x S) (subcubeProj S z) := by
    rw [← card_image_of_injOn hpull_inj]
    exact card_le_blockSensitivityAt hfam₁
  have hle₂ : #F₂ ≤ #(Sᶜ) := by
    have hmeet : ∀ B ∈ F₂, (B ∩ Sᶜ).Nonempty := fun B hB => by
      have hnsub : ¬ B ⊆ S := (mem_filter.1 hB).2
      rw [Finset.not_subset] at hnsub
      obtain ⟨i, hiB, hiS⟩ := hnsub
      exact ⟨i, mem_inter.2 ⟨hiB, mem_compl.2 hiS⟩⟩
    calc #F₂ ≤ #(F₂.biUnion fun B => B ∩ Sᶜ) :=
          Finset.card_le_card_biUnion
            (fun P hP Q hQ hPQ => Disjoint.mono inter_subset_left inter_subset_left
              (hFs.2 (mem_filter.1 hP).1 (mem_filter.1 hQ).1 hPQ))
            hmeet
      _ ≤ #(Sᶜ) := card_le_card (biUnion_subset.2 fun _ _ => inter_subset_right)
  omega

/-- **Equation (1) (`zero_indices`)**: if `u` is a max term of `f`, then the number of `0`-entries
of `u` is at most `8 * M(f)²`. -/
theorem card_zerosSet_le_of_isMaxTerm {n : ℕ} {f : BooleanFunction n} {u : BitString n}
    (hu : IsMaxTerm f u) :
    #(zerosSet u) ≤ 8 * maxApproxNdegThird f ^ 2 := by
  let g : BooleanFunction #(zerosSet u) := subcubeRestrict f (topBit n) (zerosSet u)
  have hg_bot : g (botBit #(zerosSet u)) = f u := by
    simp [g, subcubeRestrict, subcubeEmbed_upper_bot]
  have hg_ne : ∀ y : BitString #(zerosSet u), y ≠ botBit #(zerosSet u) →
      g y = f (topBit n) ∧ g y ≠ f u := by
    intro y hy
    have hgt : u < subcubeEmbed (topBit n) (zerosSet u) y := by
      refine lt_of_le_of_ne ?_ fun heq => hy ?_
      · intro i
        by_cases hi : i ∈ zerosSet u
        · have hui : u i = false := (mem_filter.1 hi).2
          rw [hui]; exact Bool.false_le _
        · simp [subcubeEmbed, hi, topBit]
      · have := congrArg (subcubeProj (zerosSet u)) heq
        rw [subcubeProj_subcubeEmbed] at this
        funext j
        have hj : (finEquivSet (zerosSet u) j).1 ∈ zerosSet u := (finEquivSet (zerosSet u) j).2
        have hu0 : u (finEquivSet (zerosSet u) j).1 = false := (mem_filter.1 hj).2
        have hproj := congrFun this j
        simpa [subcubeProj, botBit, hu0] using hproj.symm
    exact hu.2 _ hgt
  have hnor_le : approxNdegThird (norFunc #(zerosSet u)) ≤ maxApproxNdegThird g := by
    cases hfu : f u with
    | true =>
      have hgeq : g = norFunc #(zerosSet u) := by
        funext y
        by_cases hy : y = botBit #(zerosSet u)
        · subst hy; rw [hg_bot, hfu, norFunc_botBit]
        · have hne := (hg_ne y hy).2
          rw [hfu] at hne
          have hgf : g y = false := Bool.eq_false_iff.2 hne
          have hnf : norFunc #(zerosSet u) y = false := by
            cases h : norFunc #(zerosSet u) y with
            | false => rfl
            | true => exact absurd ((norFunc_eq_true_iff y).1 h) hy
          rw [hgf, hnf]
      rw [← hgeq]
      exact le_max_left _ _
    | false =>
      have hgeq : negBool g = norFunc #(zerosSet u) := by
        funext y
        by_cases hy : y = botBit #(zerosSet u)
        · subst hy; simp only [negBool_apply, hg_bot, hfu, norFunc_botBit]; rfl
        · have hne := (hg_ne y hy).2
          rw [hfu] at hne
          have hgt : g y = true := Bool.eq_true_of_not_eq_false hne
          have hnf : norFunc #(zerosSet u) y = false := by
            cases h : norFunc #(zerosSet u) y with
            | false => rfl
            | true => exact absurd ((norFunc_eq_true_iff y).1 h) hy
          simp [negBool_apply, hgt, hnf]
      rw [← hgeq]
      exact le_max_right _ _
  have hM : maxApproxNdegThird g ≤ maxApproxNdegThird f :=
    maxApproxNdegThird_subcubeRestrict_le f (topBit n) (zerosSet u)
  calc #(zerosSet u) ≤ 8 * approxNdegThird (norFunc #(zerosSet u)) ^ 2 :=
        (nor_approxNdegThird_lower _).1
    _ ≤ 8 * maxApproxNdegThird g ^ 2 := Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hnor_le 2)
    _ ≤ 8 * maxApproxNdegThird f ^ 2 := Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hM 2)

/-- Dual bound for a min term `d`: the number of `1`-entries of `d` is at most `8 * M(f)²`. -/
theorem card_onesSet_le_of_isMinTerm {n : ℕ} {f : BooleanFunction n} {d : BitString n}
    (hd : IsMinTerm f d) :
    #(onesSet d) ≤ 8 * maxApproxNdegThird f ^ 2 := by
  have hmax : IsMaxTerm (flipInputs f) (notBit d) := by
    refine ⟨fun heq => hd.1 (by rw [← notBit_notBit d, heq, notBit_topBit]), fun z hz => ?_⟩
    have hlt : notBit z < d := by
      refine lt_of_le_of_ne (by simpa using notBit_le_notBit hz.le) fun heq => hz.ne ?_
      rw [← notBit_notBit z, heq]
    simpa [flipInputs] using hd.2 (notBit z) hlt
  have hset : zerosSet (notBit d) = onesSet d := by
    ext i; simp [zerosSet, onesSet, notBit]
  have hM : maxApproxNdegThird (flipInputs f) = maxApproxNdegThird f :=
    maxApproxNdegThird_flipInputs f
  simpa [hset, hM] using card_zerosSet_le_of_isMaxTerm hmax

/-! ### Universal bottom/top certificate bound (for all Boolean functions) -/

/-- Input-complementing `f` preserves certificate complexity at complemented inputs. -/
theorem certificateComplexityAt_flipInputs {n : ℕ} (f : BooleanFunction n) (x : BitString n) :
    certificateComplexityAt (flipInputs f) (notBit x) = certificateComplexityAt f x := by
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hS, hScard⟩ := exists_isCertificate_card_eq f x
    refine (certificateComplexityAt_le (S := S) fun y hy => ?_).trans_eq hScard
    have hny : ∀ i ∈ S, notBit y i = x i := fun i hi => by
      have := hy i hi; simp only [notBit] at this ⊢; rw [this, Bool.not_not]
    simpa [flipInputs] using hS (notBit y) hny
  · obtain ⟨S, hS, hScard⟩ := exists_isCertificate_card_eq (flipInputs f) (notBit x)
    refine (certificateComplexityAt_le (S := S) fun y hy => ?_).trans_eq hScard
    have hny : ∀ i ∈ S, notBit y i = notBit x i := fun i hi => by
      simp [notBit, hy i hi]
    simpa [flipInputs] using hS (notBit y) hny

/-- Input-complementing `f` preserves block sensitivity at complemented inputs. -/
theorem blockSensitivityAt_flipInputs {n : ℕ} (f : BooleanFunction n) (x : BitString n) :
    blockSensitivityAt (flipInputs f) (notBit x) = blockSensitivityAt f x := by
  have hsens : ∀ B : Block n,
      IsSensitiveBlock (flipInputs f) (notBit x) B ↔ IsSensitiveBlock f x B := by
    intro B
    have hflip : notBit (flipBlock B (notBit x)) = flipBlock B x := by
      funext i
      by_cases hi : i ∈ B <;> simp [notBit, flipBlock, hi]
    change flipInputs f (flipBlock B (notBit x)) ≠ flipInputs f (notBit x) ↔
      f (flipBlock B x) ≠ f x
    simp only [flipInputs, hflip, notBit_notBit]
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun F hF => ?_
    have hFs : IsSensitiveFamily (flipInputs f) (notBit x) F := mem_sensitiveFamilies.1 hF
    exact card_le_blockSensitivityAt ⟨fun B hB => (hsens B).1 (hFs.1 B hB), hFs.2⟩
  · refine Finset.sup_le fun F hF => ?_
    have hFs : IsSensitiveFamily f x F := mem_sensitiveFamilies.1 hF
    exact card_le_blockSensitivityAt ⟨fun B hB => (hsens B).2 (hFs.1 B hB), hFs.2⟩

/-- For every Boolean function `f` (not necessarily zebra), the certificate complexity at `0ⁿ` is
at most `8 * alt(f) * M(f)²`. -/
theorem certificateComplexityAt_botBit_le {n : ℕ} (f : BooleanFunction n) :
    certificateComplexityAt f (botBit n) ≤ 8 * alt f * maxApproxNdegThird f ^ 2 := by
  have hstrong : ∀ k : ℕ, ∀ {m : ℕ} (g : BooleanFunction m), alt g ≤ k →
      certificateComplexityAt g (botBit m) ≤ 8 * alt g * maxApproxNdegThird g ^ 2 := by
    intro k
    induction k with
    | zero =>
      intro m g hg
      have hconst : Function.IsConst g := (alt_eq_zero_iff g).1 (Nat.le_zero.1 hg)
      have hcert : IsCertificate g (botBit m) ∅ := fun y _ => hconst y (botBit m)
      have h0 : certificateComplexityAt g (botBit m) = 0 :=
        Nat.le_zero.1 (certificateComplexityAt_le hcert)
      omega
    | succ k ih =>
      intro m g hg
      rcases Nat.eq_zero_or_pos (alt g) with h0 | hpos
      · have hconst : Function.IsConst g := (alt_eq_zero_iff g).1 h0
        have hcert : IsCertificate g (botBit m) ∅ := fun y _ => hconst y (botBit m)
        have hc0 : certificateComplexityAt g (botBit m) = 0 :=
          Nat.le_zero.1 (certificateComplexityAt_le hcert)
        omega
      · have hnotconst : ∃ w, g w ≠ g (topBit m) := by
          by_contra hall
          push Not at hall
          have hc : Function.IsConst g := fun x y => by rw [hall x, hall y]
          have := (alt_eq_zero_iff g).2 hc
          omega
        obtain ⟨w, hw⟩ := hnotconst
        obtain ⟨u, _, hu⟩ := exists_isMaxTerm_ge_of_ne hw
        let g₁ : BooleanFunction #(onesSet u) := subcubeRestrict g (botBit m) (onesSet u)
        have halt_u1 : altBetween g u (topBit m) = 1 := altBetween_eq_one_of_isMaxTerm hu
        have halt_g₁ : alt g₁ + 1 ≤ alt g := by
          rw [alt_lowerRestrict, ← halt_u1]
          exact altBetween_add_le g (botBit_le u) (le_topBit u)
        have hM₁ : maxApproxNdegThird g₁ ≤ maxApproxNdegThird g :=
          maxApproxNdegThird_subcubeRestrict_le g (botBit m) (onesSet u)
        have hproj : subcubeProj (onesSet u) (botBit m) = botBit #(onesSet u) := by
          funext j; rfl
        have hcompl : (onesSet u)ᶜ = zerosSet u := by
          ext i; simp [onesSet, zerosSet]
        have hstep := certificateComplexityAt_le_subcubeRestrict_add g (x := botBit m)
          (z := botBit m) (onesSet u) (fun _ _ => rfl)
        rw [hproj, hcompl] at hstep
        have hih := ih g₁ (by omega)
        have hzeros := card_zerosSet_le_of_isMaxTerm hu
        have hih' : certificateComplexityAt g₁ (botBit #(onesSet u)) ≤
            8 * alt g₁ * maxApproxNdegThird g ^ 2 :=
          hih.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hM₁ 2))
        calc certificateComplexityAt g (botBit m)
            ≤ certificateComplexityAt g₁ (botBit #(onesSet u)) + #(zerosSet u) := hstep
          _ ≤ 8 * alt g₁ * maxApproxNdegThird g ^ 2 + 8 * maxApproxNdegThird g ^ 2 :=
              Nat.add_le_add hih' hzeros
          _ = 8 * (alt g₁ + 1) * maxApproxNdegThird g ^ 2 := by ring
          _ ≤ 8 * alt g * maxApproxNdegThird g ^ 2 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 halt_g₁)
  exact hstrong (alt f) f le_rfl

/-- For every Boolean function `f`, the certificate complexity at `1ⁿ` is at most
`8 * alt(f) * M(f)²`. -/
theorem certificateComplexityAt_topBit_le {n : ℕ} (f : BooleanFunction n) :
    certificateComplexityAt f (topBit n) ≤ 8 * alt f * maxApproxNdegThird f ^ 2 := by
  have h := certificateComplexityAt_botBit_le (flipInputs f)
  have h1 : certificateComplexityAt (flipInputs f) (botBit n) =
      certificateComplexityAt f (topBit n) := by
    rw [← notBit_topBit n, certificateComplexityAt_flipInputs]
  rw [h1, alt_flipInputs, maxApproxNdegThird_flipInputs] at h
  exact h

/-! ### Zebra functions (Theorem 1 & Corollaries, Section 3.4.1) -/

/-- **Theorem 1** (`zebra`): for every zebra Boolean function `f`,
`C(f) ≤ 8 * alt(f) * M(f)²`. -/
theorem certificateComplexity_le_of_isZebra {n : ℕ} {f : BooleanFunction n} (hz : IsZebra f) :
    certificateComplexity f ≤ 8 * alt f * maxApproxNdegThird f ^ 2 := by
  have hstrong : ∀ k : ℕ, ∀ {m : ℕ} (g : BooleanFunction m), IsZebra g → alt g ≤ k →
      certificateComplexity g ≤ 8 * alt g * maxApproxNdegThird g ^ 2 := by
    intro k
    induction k with
    | zero =>
      intro m g _ hg
      have hconst : Function.IsConst g := (alt_eq_zero_iff g).1 (Nat.le_zero.1 hg)
      refine Finset.sup_le fun x _ => ?_
      have hcert : IsCertificate g x ∅ := fun y _ => hconst y x
      have h0 : certificateComplexityAt g x = 0 := Nat.le_zero.1 (certificateComplexityAt_le hcert)
      omega
    | succ k ih =>
      intro m g hzg hg
      rcases Nat.eq_zero_or_pos (alt g) with h0 | hpos
      · have hconst : Function.IsConst g := (alt_eq_zero_iff g).1 h0
        refine Finset.sup_le fun x _ => ?_
        have hcert : IsCertificate g x ∅ := fun y _ => hconst y x
        have hc0 : certificateComplexityAt g x = 0 :=
          Nat.le_zero.1 (certificateComplexityAt_le hcert)
        omega
      · refine Finset.sup_le fun x _ => ?_
        obtain ⟨p₁, hp₁⟩ := exists_isMonotonePathFrom (botBit_le x)
        obtain ⟨p₂, hp₂⟩ := exists_isMonotonePathFrom (le_topBit x)
        obtain ⟨hcat, hcat_alt⟩ := isMonotonePathFrom_append_tail g hp₁ hp₂
        have hsum_alt : pathAlt g p₁ + pathAlt g p₂ = alt g := by
          rw [← hcat_alt, hzg.pathAlt_eq_alt hcat]
        have hcases : 1 ≤ altBetween g x (topBit m) ∨ 1 ≤ altBetween g (botBit m) x := by
          have h1 := pathAlt_le_altBetween (f := g) hp₁
          have h2 := pathAlt_le_altBetween (f := g) hp₂
          omega
        rcases hcases with hup | hlo
        · have hex : ∃ w, x ≤ w ∧ g w ≠ g (topBit m) := by
            by_contra hall
            push Not at hall
            have hconst : ∀ z, x ≤ z → z ≤ topBit m → g z = g x := fun z hxz _ => by
              rw [hall z hxz, hall x le_rfl]
            have h0 := (altBetween_eq_zero_iff g (le_topBit x)).2 hconst
            omega
          obtain ⟨w, hxw, hwg⟩ := hex
          obtain ⟨u, hwu, hu⟩ := exists_isMaxTerm_ge_of_ne hwg
          have hxu : x ≤ u := hxw.trans hwu
          let g₁ : BooleanFunction #(onesSet u) := subcubeRestrict g (botBit m) (onesSet u)
          have hagree : ∀ i, i ∉ onesSet u → x i = botBit m i := fun i hi => by
            simp only [onesSet, mem_filter, mem_univ, true_and, Bool.not_eq_true] at hi
            have := hxu i; rw [hi] at this; exact le_antisymm this (Bool.false_le _)
          have hcompl : (onesSet u)ᶜ = zerosSet u := by ext i; simp [onesSet, zerosSet]
          have hstep := certificateComplexityAt_le_subcubeRestrict_add g (x := botBit m) (z := x)
            (onesSet u) hagree
          rw [hcompl] at hstep
          have halt_u1 : altBetween g u (topBit m) = 1 := altBetween_eq_one_of_isMaxTerm hu
          have halt_g₁ : alt g₁ + 1 ≤ alt g := by
            rw [alt_lowerRestrict, ← halt_u1]
            exact altBetween_add_le g (botBit_le u) (le_topBit u)
          have hM₁ : maxApproxNdegThird g₁ ≤ maxApproxNdegThird g :=
            maxApproxNdegThird_subcubeRestrict_le g (botBit m) (onesSet u)
          have hih :=
            (certificateComplexityAt_le_certificateComplexity g₁ (subcubeProj (onesSet u) x)).trans
              (ih g₁ (isZebra_lowerRestrict hzg u) (by omega))
          have hih' : certificateComplexityAt g₁ (subcubeProj (onesSet u) x) ≤
              8 * alt g₁ * maxApproxNdegThird g ^ 2 :=
            hih.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hM₁ 2))
          have hzeros := card_zerosSet_le_of_isMaxTerm hu
          calc certificateComplexityAt g x
              ≤ certificateComplexityAt g₁ (subcubeProj (onesSet u) x) + #(zerosSet u) := hstep
            _ ≤ 8 * alt g₁ * maxApproxNdegThird g ^ 2 + 8 * maxApproxNdegThird g ^ 2 :=
                Nat.add_le_add hih' hzeros
            _ = 8 * (alt g₁ + 1) * maxApproxNdegThird g ^ 2 := by ring
            _ ≤ 8 * alt g * maxApproxNdegThird g ^ 2 :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 halt_g₁)
        · have hex : ∃ w, w ≤ x ∧ g w ≠ g (botBit m) := by
            by_contra hall
            push Not at hall
            have hconst : ∀ z, botBit m ≤ z → z ≤ x → g z = g (botBit m) := fun z _ hzx =>
              hall z hzx
            have h0 := (altBetween_eq_zero_iff g (botBit_le x)).2 hconst
            omega
          obtain ⟨w, hwx, hwg⟩ := hex
          obtain ⟨d, hdw, hd⟩ := exists_isMinTerm_le_of_ne hwg
          have hdx : d ≤ x := hdw.trans hwx
          let g₁ : BooleanFunction #(zerosSet d) := subcubeRestrict g (topBit m) (zerosSet d)
          have hagree : ∀ i, i ∉ zerosSet d → x i = topBit m i := fun i hi => by
            simp only [zerosSet, mem_filter, mem_univ, true_and, Bool.not_eq_false] at hi
            have := hdx i; rw [hi] at this; exact le_antisymm (Bool.le_true _) this
          have hcompl : (zerosSet d)ᶜ = onesSet d := by ext i; simp [onesSet, zerosSet]
          have hstep := certificateComplexityAt_le_subcubeRestrict_add g (x := topBit m) (z := x)
            (zerosSet d) hagree
          rw [hcompl] at hstep
          have halt_d1 : altBetween g (botBit m) d = 1 := altBetween_eq_one_of_isMinTerm hd
          have halt_g₁ : alt g₁ + 1 ≤ alt g := by
            rw [alt_upperRestrict, ← halt_d1, add_comm]
            exact altBetween_add_le g (botBit_le d) (le_topBit d)
          have hM₁ : maxApproxNdegThird g₁ ≤ maxApproxNdegThird g :=
            maxApproxNdegThird_subcubeRestrict_le g (topBit m) (zerosSet d)
          have hih :=
            (certificateComplexityAt_le_certificateComplexity g₁ (subcubeProj (zerosSet d) x)).trans
              (ih g₁ (isZebra_upperRestrict hzg d) (by omega))
          have hih' : certificateComplexityAt g₁ (subcubeProj (zerosSet d) x) ≤
              8 * alt g₁ * maxApproxNdegThird g ^ 2 :=
            hih.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hM₁ 2))
          have hones := card_onesSet_le_of_isMinTerm hd
          calc certificateComplexityAt g x
              ≤ certificateComplexityAt g₁ (subcubeProj (zerosSet d) x) + #(onesSet d) := hstep
            _ ≤ 8 * alt g₁ * maxApproxNdegThird g ^ 2 + 8 * maxApproxNdegThird g ^ 2 :=
                Nat.add_le_add hih' hones
            _ = 8 * (alt g₁ + 1) * maxApproxNdegThird g ^ 2 := by ring
            _ ≤ 8 * alt g * maxApproxNdegThird g ^ 2 :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 halt_g₁)
  exact hstrong (alt f) f hz le_rfl

/-- **Corollary `zebra_D_approxndeg`**: for every zebra Boolean function `f`,
`D(f) ≤ 64 * alt(f)² * M(f)⁴`. -/
theorem complexity_le_of_isZebra {n : ℕ} {f : BooleanFunction n} (hz : IsZebra f) :
    complexity f ≤ 64 * alt f ^ 2 * maxApproxNdegThird f ^ 4 := by
  have hC := certificateComplexity_le_of_isZebra hz
  calc complexity f ≤ certificateComplexity f ^ 2 := complexity_le_certificateComplexity_sq f
    _ ≤ (8 * alt f * maxApproxNdegThird f ^ 2) ^ 2 := Nat.pow_le_pow_left hC 2
    _ = 64 * alt f ^ 2 * maxApproxNdegThird f ^ 4 := by ring

/-- **Corollary (Section 3.4.1, polylog-alternation zebra functions)**: if `f` is a non-constant
zebra function with `alt(f) ≤ B`, then `D(f) ≤ 64 * B² * N(f)⁴ * N(¬f)⁴`. -/
theorem complexity_le_polylog_of_isZebra {n : ℕ} {f : BooleanFunction n} (hz : IsZebra f)
    (hnc : ¬ Function.IsConst f) {B : ℝ} (hB : (alt f : ℝ) ≤ B) :
    (complexity f : ℝ) ≤
      64 * B ^ 2 * ((approxNdegThird f : ℝ) ^ 4 * (approxNdegThird (negBool f) : ℝ) ^ 4) := by
  have hD := complexity_le_of_isZebra hz
  have hN1 : 1 ≤ approxNdegThird f :=
    one_le_approxNdeg_of_not_isConst (by norm_num) (by norm_num) hnc
  have hN2 : 1 ≤ approxNdegThird (negBool f) :=
    one_le_approxNdeg_of_not_isConst (by norm_num) (by norm_num) fun hc => hnc fun x y => by
      have := hc x y
      simp only [negBool_apply, Bool.not_inj_iff] at this
      exact this
  have hM_le : maxApproxNdegThird f ≤ approxNdegThird f * approxNdegThird (negBool f) := by
    refine max_le ?_ ?_
    · exact Nat.le_mul_of_pos_right _ hN2
    · exact Nat.le_mul_of_pos_left _ hN1
  have hDR : (complexity f : ℝ) ≤ 64 * (alt f : ℝ) ^ 2 * (maxApproxNdegThird f : ℝ) ^ 4 := by
    exact_mod_cast hD
  have hMR : (maxApproxNdegThird f : ℝ) ≤
      (approxNdegThird f : ℝ) * (approxNdegThird (negBool f) : ℝ) := by
    exact_mod_cast hM_le
  have hBsq : (alt f : ℝ) ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hB 2
  have hM4 : (maxApproxNdegThird f : ℝ) ^ 4 ≤
      ((approxNdegThird f : ℝ) * (approxNdegThird (negBool f) : ℝ)) ^ 4 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hMR 4
  calc (complexity f : ℝ)
      ≤ 64 * (alt f : ℝ) ^ 2 * (maxApproxNdegThird f : ℝ) ^ 4 := hDR
    _ ≤ 64 * B ^ 2 * (((approxNdegThird f : ℝ) * (approxNdegThird (negBool f) : ℝ)) ^ 4) := by
        gcongr
    _ = 64 * B ^ 2 * ((approxNdegThird f : ℝ) ^ 4 * (approxNdegThird (negBool f) : ℝ) ^ 4) := by
        ring

end Papers.arxiv_2605_23336

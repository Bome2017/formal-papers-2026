module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhengmao He, "The product of two Scott sober complete lattices is not always Scott sober",
arXiv:2609.39246 (2026), https://arxiv.org/abs/2609.39246. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Topology.Order.ScottLawson
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.BoundedOrder.Basic
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.Directed
public import Mathlib.Order.Preorder.Chain

import Mathlib.Data.List.Infix
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Data.Set.Finite.Range

/-!
# Construction of the Miao–Xi–Jia–Li–Zhao Dcpos $P_1$ and $P_2$

This module constructs the base posets and directed-complete posets $B$, $P_1$, and $P_2$ from
the counterexample of Miao, Xi, Jia, Li, and Zhao, together with their partial-order
characterizations, maximal-element classifications, and directed-supremum computations.

## Main declarations

- `Papers.arxiv_2609_39246.Word`: nonempty finite words over `ℕ` ordered by prefix (`<+:`), with
  `Word.single`, `Word.snoc`, `Word.ofCons`, and `Word.finite_Iic`.
- `Papers.arxiv_2609_39246.BaseM`: disjoint sum poset `ℕ ⊔ Word`.
- `Papers.arxiv_2609_39246.Delta`, `Papers.arxiv_2609_39246.phi`,
  `Papers.arxiv_2609_39246.wordCode`, `Papers.arxiv_2609_39246.f`,
  `Papers.arxiv_2609_39246.iSet`, `Papers.arxiv_2609_39246.E`: the index set
  `{(a, b) ∈ ℕ² | a < b}`, triangular bijection `ℕ ≃ Delta`, prefix-strictly-increasing
  encoding `wordCode`, and pairwise disjoint sets `iSet δ` and `E n`.
- `Papers.arxiv_2609_39246.BaseL`: poset `(Delta × BaseM) ⊔ {⊤}`.
- `Papers.arxiv_2609_39246.BaseB`, `Papers.arxiv_2609_39246.rel1`,
  `Papers.arxiv_2609_39246.rel2`, `Papers.arxiv_2609_39246.rel3`,
  `Papers.arxiv_2609_39246.rel4`, `Papers.arxiv_2609_39246.ltB`,
  `Papers.arxiv_2609_39246.leB`, `Papers.arxiv_2609_39246.ltB_trans`,
  `Papers.arxiv_2609_39246.ltB_irrefl`, `Papers.arxiv_2609_39246.maxB_iff`,
  `Papers.arxiv_2609_39246.directedOn_no_greatest_baseB`, `Order.IsDirectedComplete BaseB`:
  the dcpo `B = ℕ × ℕ × BaseL`.
- `Papers.arxiv_2609_39246.DcpoP1`, `Papers.arxiv_2609_39246.le_iff_of_least_p1`,
  `Papers.arxiv_2609_39246.directedOn_no_greatest_p1`, `Papers.arxiv_2609_39246.base_isLUB_iff`,
  `Order.IsDirectedComplete DcpoP1`: the dcpo
  $P_1 = (\mathbb{N}^{\mathbb{N}} \times \mathbb{N}) \sqcup B \sqcup \{\top_1\}$.
- `Papers.arxiv_2609_39246.Chi`, `Papers.arxiv_2609_39246.DcpoP2`,
  `Papers.arxiv_2609_39246.le_iff_of_least_p2`,
  `Papers.arxiv_2609_39246.directedOn_no_greatest_p2`,
  `Papers.arxiv_2609_39246.base_isLUB_iff_p2`, `Order.IsDirectedComplete DcpoP2`: the dcpo
  $P_2 = (\chi \times \mathbb{N} \times \mathbb{N}) \sqcup B \sqcup \{\top_2\}$.

## Source correspondence

- `arXiv:2609.39246`
  `The_product_of_wo_Scott_sober_complete_lattices_is_not_always_Scott_sober_.tex`:
  Section "The dcpos $P_1$ and $P_2$" (compiled lines 224–359).

## Formalization Notes

None.
-/

@[expose] public section

open Set

namespace Papers.arxiv_2609_39246

/-! ### 1. Nonempty finite words `Word` -/

/-- Nonempty finite words over `ℕ`, ordered by prefix extension. -/
@[ext]
structure Word where
  /-- Underlying nonempty list of natural numbers. -/
  val : List ℕ
  /-- Witness that the word is nonempty. -/
  ne_nil : val ≠ []
  deriving DecidableEq

namespace Word

/-- A single-letter word `[k]`. -/
def single (k : ℕ) : Word := ⟨[k], List.cons_ne_nil k []⟩
/-- Append a single natural number `j` to the right of a word `s`. -/
def snoc (s : Word) (j : ℕ) : Word :=
  ⟨s.val ++ [j], List.append_ne_nil_of_left_ne_nil s.ne_nil [j]⟩
/-- Prepend `r` to a possibly empty list `s : List ℕ`, producing a nonempty word `r :: s`. -/
def ofCons (r : ℕ) (s : List ℕ) : Word := ⟨r :: s, List.cons_ne_nil r s⟩

@[simp] theorem val_single (k : ℕ) : (single k).val = [k] := rfl
@[simp] theorem val_snoc (s : Word) (j : ℕ) : (snoc s j).val = s.val ++ [j] := rfl
@[simp] theorem val_ofCons (r : ℕ) (s : List ℕ) : (ofCons r s).val = r :: s := rfl
@[simp] theorem ofCons_nil (r : ℕ) : ofCons r [] = single r := rfl
@[simp] theorem single_inj {j k : ℕ} : single j = single k ↔ j = k := by simp [Word.ext_iff]
@[simp] theorem snoc_inj {s t : Word} {j k : ℕ} : snoc s j = snoc t k ↔ s = t ∧ j = k := by
  simp [Word.ext_iff]
@[simp] theorem ofCons_inj {r₁ r₂ : ℕ} {s₁ s₂ : List ℕ} :
    ofCons r₁ s₁ = ofCons r₂ s₂ ↔ r₁ = r₂ ∧ s₁ = s₂ := by simp [Word.ext_iff]
@[simp] theorem snoc_ofCons (r : ℕ) (s : List ℕ) (j : ℕ) :
    snoc (ofCons r s) j = ofCons r (s ++ [j]) := rfl

/-- Prefix partial order on nonempty words `Word`. -/
instance : PartialOrder Word where
  le s t := s.val <+: t.val
  le_refl _ := List.prefix_rfl
  le_trans _ _ _ := List.IsPrefix.trans
  le_antisymm _ _ h₁ h₂ :=
    Word.ext (h₁.eq_of_length (le_antisymm h₁.length_le h₂.length_le))

@[simp, grind =] theorem le_iff (s t : Word) : s ≤ t ↔ s.val <+: t.val := Iff.rfl
@[simp, grind =]
theorem lt_iff (s t : Word) : s < t ↔ s.val <+: t.val ∧ s.val ≠ t.val :=
  ⟨fun h ↦ ⟨h.1, fun heq ↦ h.ne (Word.ext heq)⟩,
   fun ⟨hp, hne⟩ ↦ lt_of_le_of_ne hp fun heq ↦ hne (congrArg Word.val heq)⟩

/-- Strict prefix order on `Word` expressed via list length. -/
theorem lt_iff_length (s t : Word) :
    s < t ↔ s.val <+: t.val ∧ s.val.length < t.val.length := by
  rw [lt_iff]
  exact ⟨fun ⟨hp, hne⟩ ↦ ⟨hp, Nat.lt_of_le_of_ne hp.length_le fun hl ↦ hne (hp.eq_of_length hl)⟩,
    fun ⟨hp, hl⟩ ↦ ⟨hp, fun heq ↦ hl.ne (congrArg List.length heq)⟩⟩

/-- Every word `s` is a strict prefix of `snoc s j`. -/
theorem lt_snoc (s : Word) (j : ℕ) : s < snoc s j := by
  rw [lt_iff_length]; exact ⟨List.prefix_append s.val [j], by simp⟩

/-- Every word `s` is a prefix of `snoc s j`. -/
theorem le_snoc (s : Word) (j : ℕ) : s ≤ snoc s j := (lt_snoc s j).le

/-- A word is a prefix of `snoc s j` iff it is a prefix of `s` or equals `snoc s j`. -/
theorem le_snoc_iff {u s : Word} {j : ℕ} : u ≤ snoc s j ↔ u ≤ s ∨ u = snoc s j := by
  constructor
  · rintro ⟨r, hr⟩
    cases r using List.reverseRecOn with
    | nil => exact Or.inr (Word.ext (by simpa using hr))
    | append_singleton t a =>
      left; rw [val_snoc, ← List.append_assoc] at hr; exact ⟨t, (List.append_inj' hr (by simp)).1⟩
  · exact fun h ↦ h.elim (fun h' ↦ h'.trans (le_snoc s j)) fun h' ↦ h' ▸ le_rfl

/-- The only nonempty prefix of a singleton word `single k` is `single k` itself. -/
theorem le_single_iff {w : Word} {k : ℕ} : w ≤ single k ↔ w = single k := by
  refine ⟨fun ⟨r, hr⟩ ↦ ?_, fun h ↦ h ▸ le_rfl⟩
  cases hval : w.val with
  | nil => exact absurd hval w.ne_nil
  | cons a t =>
    simp only [val_single, hval, List.cons_append, List.cons.injEq] at hr
    obtain ⟨rfl, ht⟩ := hr; obtain ⟨rfl, _⟩ := List.append_eq_nil_iff.mp ht; exact Word.ext hval

/-- `single r₁` is a prefix of `ofCons r₂ s` iff `r₁ = r₂`. -/
theorem single_le_ofCons_iff (r₁ r₂ : ℕ) (s : List ℕ) : single r₁ ≤ ofCons r₂ s ↔ r₁ = r₂ := by
  refine ⟨fun ⟨r, hr⟩ ↦ ?_, fun h ↦ h ▸ ⟨s, rfl⟩⟩
  simp only [val_single, val_ofCons, List.singleton_append, List.cons.injEq] at hr; exact hr.1

/-- Prefix comparison between `ofCons r₁ s₁` and `ofCons r₂ s₂`. -/
theorem ofCons_le_ofCons_iff (r₁ r₂ : ℕ) (s₁ s₂ : List ℕ) :
    ofCons r₁ s₁ ≤ ofCons r₂ s₂ ↔ r₁ = r₂ ∧ s₁ <+: s₂ := by simp [le_iff]

/-- Every nonempty word has only finitely many nonempty prefixes. -/
theorem finite_Iic (t : Word) : {w : Word | w ≤ t}.Finite := by
  have hsub : Word.val '' {w : Word | w ≤ t} ⊆
      range (fun i : Fin (t.val.length + 1) ↦ t.val.take i.1) := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨⟨w.val.length, Nat.lt_succ_of_le hw.length_le⟩, (List.prefix_iff_eq_take.mp hw).symm⟩
  exact ((finite_range _).subset hsub).of_finite_image fun _ _ _ _ h ↦ Word.ext h

/-- Any two prefixes of a common word `t` are comparable. -/
theorem comparable_of_le_le {u v t : Word} (hu : u ≤ t) (hv : v ≤ t) : u ≤ v ∨ v ≤ u := by
  have hu' := List.prefix_iff_eq_take.mp hu; have hv' := List.prefix_iff_eq_take.mp hv
  rcases le_total u.val.length v.val.length with hlen | hlen
  · left; rw [le_iff, hu', hv']; exact List.take_prefix_take_left hlen
  · right; rw [le_iff, hu', hv']; exact List.take_prefix_take_left hlen

/-- Every upward-directed set of words is a chain. -/
theorem isChain_of_directedOn {E : Set Word} (hdir : DirectedOn (· ≤ ·) E) :
    IsChain (· ≤ ·) E := fun u hu v hv _ ↦ by
  obtain ⟨t, _, hut, hvt⟩ := hdir u hu v hv; exact comparable_of_le_le hut hvt

/-- A nonempty directed set of words with no greatest element contains words of unbounded
length. -/
theorem unbounded_length_of_directedOn_no_greatest {E : Set Word} (hne : E.Nonempty)
    (hdir : DirectedOn (· ≤ ·) E) (hnog : ¬ ∃ g, IsGreatest E g) :
    ∀ n : ℕ, ∃ w ∈ E, n < w.val.length := by
  by_contra! hbd; obtain ⟨N, hN⟩ := hbd
  have hLfin : ((fun w : Word ↦ w.val.length) '' E).Finite :=
    (finite_le_nat N).subset fun _ ⟨w, hw, hwk⟩ ↦ hwk ▸ hN w hw
  obtain ⟨_, ⟨g, hgE, rfl⟩, hmmax⟩ := exists_max_image _ id hLfin (hne.image _)
  refine hnog ⟨g, hgE, fun w hw ↦ ?_⟩
  obtain ⟨t, htE, hgt, hwt⟩ := hdir g hgE w hw
  have hlen : g.val.length = t.val.length :=
    (le_antisymm (hmmax t.val.length ⟨t, htE, rfl⟩) hgt.length_le).symm
  exact (Word.ext (hgt.eq_of_length hlen)) ▸ hwt

end Word

/-! ### 2. Poset `BaseM` = `ℕ ⊔ Word` -/

/-- Disjoint sum poset $M = \mathbb{N} \sqcup \mathbb{N}^{<\omega}$. -/
inductive BaseM
  /-- A natural-number component. -/
  | nat (k : ℕ)
  /-- A nonempty-word component. -/
  | word (w : Word)
  deriving DecidableEq

namespace BaseM

/-- Partial order relation on `BaseM`. -/
protected def le : BaseM → BaseM → Prop
  | .nat j, .nat k => j ≤ k | .word x, .word y => x ≤ y | _, _ => False

/-- Disjoint-sum partial order on `BaseM`. -/
instance : PartialOrder BaseM where
  le := BaseM.le
  le_refl | .nat _ => le_rfl | .word _ => le_rfl
  le_trans
    | .nat _, .nat _, .nat _, h₁, h₂ => h₁.trans h₂
    | .word _, .word _, .word _, h₁, h₂ => h₁.trans h₂
    | .nat _, .word _, _, h₁, _ | .word _, .nat _, _, h₁, _ => False.elim h₁
    | .nat _, .nat _, .word _, _, h₂ | .word _, .word _, .nat _, _, h₂ => False.elim h₂
  le_antisymm
    | .nat _, .nat _, h₁, h₂ => congrArg BaseM.nat (le_antisymm h₁ h₂)
    | .word _, .word _, h₁, h₂ => congrArg BaseM.word (le_antisymm h₁ h₂)
    | .nat _, .word _, h₁, _ | .word _, .nat _, h₁, _ => False.elim h₁

@[simp, grind =] theorem nat_le_nat_iff (j k : ℕ) : BaseM.nat j ≤ BaseM.nat k ↔ j ≤ k := Iff.rfl
@[simp, grind =] theorem word_le_word_iff (x y : Word) :
    BaseM.word x ≤ BaseM.word y ↔ x ≤ y := Iff.rfl
@[simp] theorem not_nat_le_word (k : ℕ) (w : Word) : ¬ BaseM.nat k ≤ BaseM.word w := not_false
@[simp] theorem not_word_le_nat (w : Word) (k : ℕ) : ¬ BaseM.word w ≤ BaseM.nat k := not_false
@[simp, grind =] theorem nat_lt_nat_iff (j k : ℕ) : BaseM.nat j < BaseM.nat k ↔ j < k :=
  ⟨fun h ↦ lt_of_le_not_ge h.1 h.2, fun h ↦ ⟨h.le, h.not_ge⟩⟩
@[simp, grind =] theorem word_lt_word_iff (x y : Word) :
    BaseM.word x < BaseM.word y ↔ x < y :=
  ⟨fun h ↦ lt_of_le_not_ge h.1 h.2, fun h ↦ ⟨h.le, h.not_ge⟩⟩
@[simp] theorem not_nat_lt_word (k : ℕ) (w : Word) : ¬ BaseM.nat k < BaseM.word w :=
  fun h ↦ not_nat_le_word k w h.le
@[simp] theorem not_word_lt_nat (w : Word) (k : ℕ) : ¬ BaseM.word w < BaseM.nat k :=
  fun h ↦ not_word_le_nat w k h.le

/-- Characterization of elements below `BaseM.nat k`. -/
theorem le_nat_iff {x : BaseM} {k : ℕ} :
    x ≤ BaseM.nat k ↔ ∃ j ≤ k, x = BaseM.nat j := by cases x <;> simp
/-- Characterization of elements above `BaseM.nat k`. -/
theorem nat_le_iff {k : ℕ} {y : BaseM} :
    BaseM.nat k ≤ y ↔ ∃ m ≥ k, y = BaseM.nat m := by cases y <;> simp
/-- Characterization of elements below `BaseM.word w`. -/
theorem le_word_iff {x : BaseM} {w : Word} :
    x ≤ BaseM.word w ↔ ∃ u ≤ w, x = BaseM.word u := by cases x <;> simp
/-- Characterization of elements above `BaseM.word w`. -/
theorem word_le_iff {w : Word} {y : BaseM} :
    BaseM.word w ≤ y ↔ ∃ v ≥ w, y = BaseM.word v := by cases y <;> simp

end BaseM

/-! ### 3. Index set `Delta`, bijection `phi`, and injections `f`, `iSet`, `E` -/

/-- Index set $\Delta = \{(a, b) \in \mathbb{N}^2 : a < b\}$. -/
@[ext]
structure Delta where
  /-- First coordinate. -/
  fst : ℕ
  /-- Second coordinate. -/
  snd : ℕ
  /-- Strict ordering invariant `fst < snd`. -/
  lt : fst < snd
  deriving DecidableEq

/-- Auxiliary triangular encoder for `Delta`. -/
def deltaToNat (d : Delta) : ℕ := (d.snd - 1) * d.snd / 2 + d.fst

/-- Auxiliary triangular decoder from `ℕ` to `Delta`. -/
def deltaOfAux (rem m : ℕ) : Delta :=
  if h : rem ≤ m then ⟨rem, m + 1, Nat.lt_succ_of_le h⟩
  else deltaOfAux (rem - (m + 1)) (m + 1)
termination_by rem
decreasing_by omega

private lemma tri_succ (m : ℕ) : (m + 1) * (m + 2) / 2 = m * (m + 1) / 2 + (m + 1) := by
  have h : (m + 1) * (m + 2) = m * (m + 1) + 2 * (m + 1) := by
    calc (m + 1) * (m + 2) = (m + 1) * m + (m + 1) * 2 := Nat.mul_add (m + 1) m 2
      _ = m * (m + 1) + 2 * (m + 1) := by rw [Nat.mul_comm (m + 1) m, Nat.mul_comm (m + 1) 2]
  rw [h, Nat.add_mul_div_left _ _ (by omega)]

private lemma deltaOfAux_tri (k m a : ℕ) (hm : m ≤ k) (ha : a ≤ k) :
    deltaOfAux (k * (k + 1) / 2 - m * (m + 1) / 2 + a) m =
      ⟨a, k + 1, Nat.lt_succ_of_le ha⟩ := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hm
  induction d generalizing m with
  | zero =>
    have hkm : m = k := by omega
    subst hkm
    simp [deltaOfAux, ha]
  | succ d ih =>
    have hlt : m < k := by omega
    have htri_lt : m * (m + 1) / 2 + (m + 1) ≤ k * (k + 1) / 2 := by
      rw [← tri_succ m]
      exact Nat.div_le_div_right (Nat.mul_le_mul hlt (Nat.add_le_add_right hlt 1))
    have hnot : ¬ (k * (k + 1) / 2 - m * (m + 1) / 2 + a ≤ m) := by omega
    rw [deltaOfAux, dite_eq_right_of_eq_false (eq_false hnot)]
    have hrem : k * (k + 1) / 2 - m * (m + 1) / 2 + a - (m + 1) =
        k * (k + 1) / 2 - (m + 1) * (m + 2) / 2 + a := by rw [tri_succ m]; omega
    rw [hrem]; exact ih (m + 1) (by omega) (by omega)

private lemma deltaToNat_deltaOfAux (rem m : ℕ) :
    deltaToNat (deltaOfAux rem m) = m * (m + 1) / 2 + rem := by
  induction rem using Nat.strongRecOn generalizing m with
  | ind rem ih =>
    rw [deltaOfAux]; split_ifs with h
    · simp [deltaToNat]
    · rw [ih (rem - (m + 1)) (by omega) (m + 1), tri_succ m]; omega

/-- Explicit bijection `ℕ ≃ Delta` via triangular numbers. -/
def phi : ℕ ≃ Delta where
  toFun n := deltaOfAux n 0
  invFun := deltaToNat
  left_inv n := by simpa using deltaToNat_deltaOfAux n 0
  right_inv d := by
    obtain ⟨a, b, hab⟩ := d
    cases b with
    | zero => omega
    | succ k =>
      simpa [deltaToNat] using deltaOfAux_tri k 0 a (Nat.zero_le k) (Nat.lt_succ_iff.mp hab)

/-- Explicit injective word code strictly monotone on proper prefixes. -/
def wordCode (l : List ℕ) : ℕ := l.foldl (fun acc a ↦ Nat.pair acc a + 1) 0

/-- Unfolding equation for `wordCode`. -/
theorem wordCode_def (l : List ℕ) :
    wordCode l = l.foldl (fun acc a ↦ Nat.pair acc a + 1) 0 := rfl
@[simp] theorem wordCode_nil : wordCode [] = 0 := rfl
@[simp] theorem wordCode_append_singleton (l : List ℕ) (a : ℕ) :
    wordCode (l ++ [a]) = Nat.pair (wordCode l) a + 1 := by simp [wordCode, List.foldl_append]

private lemma wordCode_le_append (l r : List ℕ) : wordCode l ≤ wordCode (l ++ r) := by
  induction r using List.reverseRecOn with
  | nil => simp
  | append_singleton t a ih =>
    rw [← List.append_assoc, wordCode_append_singleton]
    exact ih.trans (Nat.le_succ_of_le (Nat.left_le_pair _ a))

/-- `wordCode` is injective on `List ℕ`. -/
theorem wordCode_injective : Function.Injective wordCode := by
  intro l₁ l₂
  induction l₂ using List.reverseRecOn generalizing l₁ with
  | nil => cases l₁ using List.reverseRecOn with
    | nil => intro _; rfl
    | append_singleton s a => simp [wordCode_append_singleton]
  | append_singleton t b ih => cases l₁ using List.reverseRecOn with
    | nil => simp [wordCode_append_singleton]
    | append_singleton s a =>
      intro h
      simp only [wordCode_append_singleton, Nat.add_right_cancel_iff, Nat.pair_eq_pair] at h
      rcases h with ⟨hs, rfl⟩
      rw [ih hs]

/-- `wordCode` is strictly increasing on proper prefixes. -/
theorem wordCode_strictMono_prefix {l₁ l₂ : List ℕ} (hp : l₁ <+: l₂) (hne : l₁ ≠ l₂) :
    wordCode l₁ < wordCode l₂ := by
  obtain ⟨r, rfl⟩ := hp
  cases r with
  | nil => exact absurd (List.append_nil l₁).symm hne
  | cons a r' =>
    have hlt : wordCode l₁ < wordCode (l₁ ++ [a]) := by
      rw [wordCode_append_singleton]; exact Nat.lt_succ_of_le (Nat.left_le_pair _ a)
    exact lt_of_lt_of_le hlt (by simpa [List.append_assoc] using wordCode_le_append (l₁ ++ [a]) r')

/-- Canonical injection `f : Delta → Word → ℕ`. -/
def f (δ : Delta) (w : Word) : ℕ := Nat.pair (phi.symm δ) (wordCode w.val + δ.snd + 1)

/-- Unfolding equation for `f`. -/
theorem f_def (δ : Delta) (w : Word) :
    f δ w = Nat.pair (phi.symm δ) (wordCode w.val + δ.snd + 1) := rfl

/-- Every value `f δ w` strictly exceeds `δ.snd`. -/
theorem gt_snd_f (δ : Delta) (w : Word) : δ.snd < f δ w := by
  rw [f_def]; exact lt_of_lt_of_le (by omega) (Nat.right_le_pair _ _)

/-- For each `δ : Delta`, `f δ` is strictly monotone (hence order-preserving and injective). -/
theorem strictMono_f (δ : Delta) : StrictMono (f δ) := fun w₁ w₂ hw ↦ by
  rw [Word.lt_iff] at hw; rw [f_def, f_def]; apply Nat.pair_lt_pair_right
  have hwc := wordCode_strictMono_prefix hw.1 hw.2; omega

/-- For each `δ : Delta`, `f δ` is monotone. -/
theorem monotone_f (δ : Delta) : Monotone (f δ) := (strictMono_f δ).monotone

/-- `f` is jointly injective on `Delta × Word`. -/
theorem f_injective : Function.Injective (fun p : Delta × Word ↦ f p.1 p.2) := by
  rintro ⟨δ₁, w₁⟩ ⟨δ₂, w₂⟩ h; simp only [f_def, Nat.pair_eq_pair] at h
  rcases h with ⟨hδ, hw⟩; have hδ' : δ₁ = δ₂ := phi.symm.injective hδ; subst hδ'
  have hwc : wordCode w₁.val = wordCode w₂.val := by omega
  simp [Word.ext (wordCode_injective hwc)]

@[simp] theorem f_eq_f_iff {δ₁ δ₂ : Delta} {w₁ w₂ : Word} :
    f δ₁ w₁ = f δ₂ w₂ ↔ δ₁ = δ₂ ∧ w₁ = w₂ :=
  ⟨fun h ↦ Prod.ext_iff.mp (@f_injective (δ₁, w₁) (δ₂, w₂) h), fun ⟨h₁, h₂⟩ ↦ h₁ ▸ h₂ ▸ rfl⟩

/-- Disjoint image set `i(δ) ⊆ ℕ` associated to `δ : Delta`. -/
def iSet (δ : Delta) : Set ℕ := range (f δ)
/-- Unfolding equation for `iSet`. -/
theorem iSet_def (δ : Delta) : iSet δ = range (f δ) := rfl
@[simp, grind =] theorem mem_iSet_iff {δ : Delta} {k : ℕ} :
    k ∈ iSet δ ↔ ∃ w : Word, f δ w = k := Iff.rfl

/-- Every element of `iSet δ` strictly exceeds `δ.snd`. -/
theorem gt_snd_of_mem_iSet {δ : Delta} {k : ℕ} (hk : k ∈ iSet δ) : δ.snd < k := by
  obtain ⟨w, rfl⟩ := hk; exact gt_snd_f δ w

/-- Distinct indices in `Delta` yield disjoint sets `iSet`. -/
theorem disjoint_iSet {δ₁ δ₂ : Delta} (h : δ₁ ≠ δ₂) : Disjoint (iSet δ₁) (iSet δ₂) :=
  disjoint_left.2 fun _ ⟨_, hw₁⟩ ⟨_, hw₂⟩ ↦ h (f_eq_f_iff.mp (hw₁.trans hw₂.symm)).1

/-- The map `iSet : Delta → Set ℕ` is injective. -/
theorem iSet_injective : Function.Injective iSet := fun δ₁ δ₂ heq ↦ by
  obtain ⟨_, hw₂⟩ : f δ₁ (Word.single 0) ∈ iSet δ₂ := heq ▸ ⟨Word.single 0, rfl⟩
  exact (f_eq_f_iff.mp hw₂.symm).1

/-- Indexed family `E n = iSet (phi n)` of pairwise disjoint nonempty subsets of `ℕ`. -/
def E (n : ℕ) : Set ℕ := iSet (phi n)
/-- Unfolding equation for `E`. -/
theorem E_def (n : ℕ) : E n = iSet (phi n) := rfl
@[simp, grind =] theorem mem_E_iff {n k : ℕ} : k ∈ E n ↔ k ∈ iSet (phi n) := Iff.rfl
/-- Each set `E n` is nonempty. -/
theorem E_nonempty (n : ℕ) : (E n).Nonempty := ⟨f (phi n) (Word.single 0), Word.single 0, rfl⟩
/-- Distinct indices `m ≠ n` give disjoint sets `E m` and `E n`. -/
theorem disjoint_E {m n : ℕ} (h : m ≠ n) : Disjoint (E m) (E n) :=
  disjoint_iSet (phi.injective.ne h)
/-- The indexing `E : ℕ → Set ℕ` is injective. -/
theorem E_injective : Function.Injective E := iSet_injective.comp phi.injective

/-! ### 4. Poset `BaseL` = `(Delta × BaseM) ⊔ {⊤}` -/

/-- Poset $L = (\Delta \times M) \sqcup \{\top\}$. -/
inductive BaseL
  /-- An element `x_{a,b} = ((a,b), x)` for `δ = (a,b) ∈ Δ` and `x ∈ M`. -/
  | elem (δ : Delta) (x : BaseM)
  /-- Top element `⊤` of `L`. -/
  | top
  deriving DecidableEq

namespace BaseL

/-- Partial order relation on `BaseL`. -/
protected def le : BaseL → BaseL → Prop
  | _, .top => True | .elem δ₁ x₁, .elem δ₂ x₂ => δ₁ = δ₂ ∧ x₁ ≤ x₂ | .top, .elem _ _ => False

/-- Partial order on `BaseL = (Delta × BaseM) ⊔ {⊤}`. -/
instance : PartialOrder BaseL where
  le := BaseL.le
  le_refl | .elem _ _ => ⟨rfl, le_rfl⟩ | .top => trivial
  le_trans
    | .elem _ _, .elem _ _, .elem _ _, ⟨rfl, h₁⟩, ⟨rfl, h₂⟩ => ⟨rfl, h₁.trans h₂⟩
    | _, _, .top, _, _ => trivial
    | .top, .elem _ _, .elem _ _, _, _ | _, .top, .elem _ _, _, _ => False.elim ‹_›
  le_antisymm
    | .elem _ _, .elem _ _, ⟨rfl, h₁⟩, ⟨_, h₂⟩ => congrArg (BaseL.elem _) (le_antisymm h₁ h₂)
    | .top, .top, _, _ => rfl
    | .elem _ _, .top, _, _ | .top, .elem _ _, _, _ => False.elim ‹_›

/-- Top element `⊤` instance for `BaseL`. -/
instance : OrderTop BaseL where
  top := .top
  le_top | .elem _ _ => trivial | .top => trivial

@[simp] theorem top_eq : (⊤ : BaseL) = BaseL.top := rfl
@[simp, grind =] theorem elem_le_elem_iff (δ₁ δ₂ : Delta) (x₁ x₂ : BaseM) :
    BaseL.elem δ₁ x₁ ≤ BaseL.elem δ₂ x₂ ↔ δ₁ = δ₂ ∧ x₁ ≤ x₂ := Iff.rfl
@[simp] theorem not_top_le_elem (δ : Delta) (x : BaseM) :
    ¬ BaseL.top ≤ BaseL.elem δ x := not_false
@[simp, grind =] theorem elem_lt_elem_iff (δ₁ δ₂ : Delta) (x₁ x₂ : BaseM) :
    BaseL.elem δ₁ x₁ < BaseL.elem δ₂ x₂ ↔ δ₁ = δ₂ ∧ x₁ < x₂ :=
  ⟨fun h ↦ by
    obtain ⟨⟨rfl, h₁⟩, h₂⟩ := lt_iff_le_not_ge.mp h
    exact ⟨rfl, lt_of_le_not_ge h₁ fun h' ↦ h₂ ⟨rfl, h'⟩⟩,
   fun ⟨hδ, h⟩ ↦ lt_iff_le_not_ge.mpr ⟨⟨hδ, h.le⟩, fun ⟨_, h'⟩ ↦ h.not_ge h'⟩⟩
@[simp] theorem elem_lt_top (δ : Delta) (x : BaseM) : BaseL.elem δ x < BaseL.top :=
  lt_of_le_not_ge le_top (not_top_le_elem δ x)

/-- Characterization of `u ≤ BaseL.elem δ x`. -/
theorem le_elem_iff {u : BaseL} {δ : Delta} {x : BaseM} :
    u ≤ BaseL.elem δ x ↔ ∃ y ≤ x, u = BaseL.elem δ y := by
  cases u with
  | elem _ y =>
    exact ⟨fun ⟨hδ, hyx⟩ ↦ ⟨y, hyx, hδ ▸ rfl⟩, fun ⟨_, hyx, hu⟩ ↦ by cases hu; exact ⟨rfl, hyx⟩⟩
  | top => simp

/-- Characterization of `u < BaseL.elem δ x`. -/
theorem lt_elem_iff {u : BaseL} {δ : Delta} {x : BaseM} :
    u < BaseL.elem δ x ↔ ∃ y < x, u = BaseL.elem δ y := by
  cases u with
  | elem _ y =>
    exact ⟨fun h ↦ by obtain ⟨hδ, hyx⟩ := (elem_lt_elem_iff _ _ _ _).mp h; exact ⟨y, hyx, hδ ▸ rfl⟩,
      fun ⟨_, hyx, hu⟩ ↦ by cases hu; exact (elem_lt_elem_iff _ _ _ _).mpr ⟨rfl, hyx⟩⟩
  | top => simp only [← top_eq, not_top_lt, false_iff, not_exists, not_and]; intro _ _ h; cases h

end BaseL

/-! ### 5. Poset `BaseB` = `ℕ × ℕ × BaseL` -/

/-- The common base poset $B = \mathbb{N} \times \mathbb{N} \times L$. -/
@[ext]
structure BaseB where
  /-- First coordinate. -/
  fst : ℕ
  /-- Second coordinate (level index). -/
  snd : ℕ
  /-- Value in `BaseL`. -/
  val : BaseL
  deriving DecidableEq

namespace BaseB

/-- Local top element $T_{m,n} = (m, n, \top)$ in `BaseB`. -/
def topAt (m n : ℕ) : BaseB := ⟨m, n, .top⟩
/-- Unfolding equation for `BaseB.topAt`. -/
theorem topAt_def (m n : ℕ) : topAt m n = ⟨m, n, .top⟩ := rfl
@[simp] theorem fst_topAt (m n : ℕ) : (topAt m n).fst = m := rfl
@[simp] theorem snd_topAt (m n : ℕ) : (topAt m n).snd = n := rfl
@[simp] theorem val_topAt (m n : ℕ) : (topAt m n).val = .top := rfl
@[simp] theorem topAt_inj {m₁ n₁ m₂ n₂ : ℕ} :
    topAt m₁ n₁ = topAt m₂ n₂ ↔ m₁ = m₂ ∧ n₁ = n₂ := by simp [BaseB.ext_iff]

end BaseB

/-- First generating relation $\sqsubset_1$ on `BaseB`. -/
def rel1 (u v : BaseB) : Prop := u.fst = v.fst ∧ u.snd = v.snd ∧ u.val < v.val
/-- Second generating relation $\sqsubset_2$ on `BaseB`. -/
def rel2 (u v : BaseB) : Prop :=
  ∃ (δ : Delta) (n : ℕ) (x : Word),
    u = ⟨δ.fst, n, .elem δ (.word x)⟩ ∧ v = BaseB.topAt (f δ x) (n + 1)
/-- Third generating relation $\sqsubset_3$ on `BaseB`. -/
def rel3 (u v : BaseB) : Prop :=
  ∃ (δ : Delta) (n k : ℕ),
    u = ⟨δ.snd, n, .elem δ (.nat k)⟩ ∧ v = BaseB.topAt (f δ (Word.single k)) (n + 1)
/-- Fourth generating relation $\sqsubset_4$ on `BaseB`. -/
def rel4 (u v : BaseB) : Prop :=
  ∃ (δ : Delta) (n : ℕ) (s : Word) (k : ℕ),
    u = ⟨f δ s, n, .elem δ (.nat k)⟩ ∧ v = BaseB.topAt (f δ (s.snoc k)) n
/-- Relational composition $R \mathbin{;} S$ on `BaseB`. -/
def relComp (R S : BaseB → BaseB → Prop) (x z : BaseB) : Prop := ∃ y : BaseB, R x y ∧ S y z
/-- Strict order relation $\sqsubset$ on `BaseB`. -/
def ltB (u v : BaseB) : Prop :=
  rel1 u v ∨ rel2 u v ∨ rel3 u v ∨ rel4 u v ∨
    relComp rel1 rel2 u v ∨ relComp rel1 rel3 u v ∨ relComp rel1 rel4 u v
/-- Reflexive partial order relation $\sqsubseteq$ on `BaseB`. -/
def leB (u v : BaseB) : Prop := u = v ∨ ltB u v

private lemma rel1_trans {u v w : BaseB} (h₁ : rel1 u v) (h₂ : rel1 v w) : rel1 u w :=
  ⟨h₁.1.trans h₂.1, h₁.2.1.trans h₂.2.1, h₁.2.2.trans h₂.2.2⟩

private lemma val_ne_top_of_ltB_non_rel1 {u v : BaseB}
    (h : rel2 u v ∨ rel3 u v ∨ rel4 u v ∨
      relComp rel1 rel2 u v ∨ relComp rel1 rel3 u v ∨ relComp rel1 rel4 u v) :
    u.val ≠ .top ∧ v.val = .top := by
  rcases h with ⟨_, _, _, rfl, rfl⟩ | ⟨_, _, _, rfl, rfl⟩ | ⟨_, _, _, _, rfl, rfl⟩ |
    ⟨_, ⟨_, _, hlt⟩, _, _, _, rfl, rfl⟩ | ⟨_, ⟨_, _, hlt⟩, _, _, _, rfl, rfl⟩ |
    ⟨_, ⟨_, _, hlt⟩, _, _, _, _, rfl, rfl⟩
  · simp
  · simp
  · simp
  · obtain ⟨_, _, hu⟩ := BaseL.lt_elem_iff.mp hlt; exact ⟨by simp [hu], rfl⟩
  · obtain ⟨_, _, hu⟩ := BaseL.lt_elem_iff.mp hlt; exact ⟨by simp [hu], rfl⟩
  · obtain ⟨_, _, hu⟩ := BaseL.lt_elem_iff.mp hlt; exact ⟨by simp [hu], rfl⟩

private lemma not_ltB_of_val_top {u v : BaseB} (hu : u.val = .top) : ¬ ltB u v := by
  rintro (⟨_, _, hlt⟩ | hrest)
  · rw [hu] at hlt; exact not_top_lt hlt
  · exact (val_ne_top_of_ltB_non_rel1 hrest).1 hu

/-- Strict order `ltB` is transitive. -/
theorem ltB_trans {u v w : BaseB} (huv : ltB u v) (hvw : ltB v w) : ltB u w := by
  rcases hvw with hvw1 | hvwRest
  · rcases huv with huv1 | huvRest
    · exact Or.inl (rel1_trans huv1 hvw1)
    · have hvtop := (val_ne_top_of_ltB_non_rel1 huvRest).2
      have hlt : v.val < w.val := hvw1.2.2; rw [hvtop] at hlt; exact absurd hlt not_top_lt
  · have hvne := (val_ne_top_of_ltB_non_rel1 hvwRest).1
    rcases huv with huv1 | huvRest
    · rcases hvwRest with h2 | h3 | h4 | ⟨y, hy1, hy2⟩ | ⟨y, hy1, hy3⟩ | ⟨y, hy1, hy4⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v, huv1, h2⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v, huv1, h3⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨v, huv1, h4⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨y, rel1_trans huv1 hy1, hy2⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨y, rel1_trans huv1 hy1, hy3⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨y, rel1_trans huv1 hy1, hy4⟩)))))
    · exact absurd (val_ne_top_of_ltB_non_rel1 huvRest).2 hvne

/-- Strict order `ltB` is irreflexive. -/
theorem ltB_irrefl (u : BaseB) : ¬ ltB u u := by
  rintro (⟨_, _, hlt⟩ | hrest)
  · exact hlt.false
  · exact (val_ne_top_of_ltB_non_rel1 hrest).1 (val_ne_top_of_ltB_non_rel1 hrest).2

/-- Partial order `leB` on `BaseB`. -/
instance : PartialOrder BaseB where
  le := leB
  lt := ltB
  le_refl _ := Or.inl rfl
  le_trans _ _ _ h₁ h₂ := h₁.elim (fun h ↦ h ▸ h₂) fun h₁' ↦
    h₂.elim (fun h ↦ h ▸ Or.inr h₁') fun h₂' ↦ Or.inr (ltB_trans h₁' h₂')
  le_antisymm u _ h₁ h₂ := h₁.elim id fun h₁' ↦ h₂.elim (fun h ↦ h.symm) fun h₂' ↦
    absurd (ltB_trans h₁' h₂') (ltB_irrefl u)
  lt_iff_le_not_ge u _ :=
    ⟨fun h ↦ ⟨Or.inr h, fun hge ↦ hge.elim (fun heq ↦ ltB_irrefl u (heq ▸ h))
      fun h' ↦ ltB_irrefl u (ltB_trans h h')⟩,
     fun ⟨hle, hnge⟩ ↦ hle.elim (fun heq ↦ absurd (Or.inl heq.symm) hnge) id⟩

/-- Unfolding characterization of `rel1`. -/
theorem rel1_def (u v : BaseB) :
    rel1 u v = (u.fst = v.fst ∧ u.snd = v.snd ∧ u.val < v.val) := rfl
/-- Unfolding characterization of `rel2`. -/
theorem rel2_def (u v : BaseB) : rel2 u v = (∃ (δ : Delta) (n : ℕ) (x : Word),
    u = ⟨δ.fst, n, .elem δ (.word x)⟩ ∧ v = BaseB.topAt (f δ x) (n + 1)) := rfl
/-- Unfolding characterization of `rel3`. -/
theorem rel3_def (u v : BaseB) : rel3 u v = (∃ (δ : Delta) (n k : ℕ),
    u = ⟨δ.snd, n, .elem δ (.nat k)⟩ ∧ v = BaseB.topAt (f δ (Word.single k)) (n + 1)) := rfl
/-- Unfolding characterization of `rel4`. -/
theorem rel4_def (u v : BaseB) : rel4 u v = (∃ (δ : Delta) (n : ℕ) (s : Word) (k : ℕ),
    u = ⟨f δ s, n, .elem δ (.nat k)⟩ ∧ v = BaseB.topAt (f δ (s.snoc k)) n) := rfl
/-- Unfolding characterization of `relComp`. -/
theorem relComp_def (R S : BaseB → BaseB → Prop) (x z : BaseB) :
    relComp R S x z = (∃ y : BaseB, R x y ∧ S y z) := rfl
/-- Unfolding characterization of `ltB`. -/
theorem ltB_def (u v : BaseB) : ltB u v = (rel1 u v ∨ rel2 u v ∨ rel3 u v ∨ rel4 u v ∨
    relComp rel1 rel2 u v ∨ relComp rel1 rel3 u v ∨ relComp rel1 rel4 u v) := rfl
/-- Unfolding characterization of `leB`. -/
theorem leB_def (u v : BaseB) : leB u v = (u = v ∨ ltB u v) := rfl
/-- Unfolding characterization of `u ≤ v` on `BaseB`. -/
theorem BaseB.le_iff (u v : BaseB) : u ≤ v ↔ leB u v := Iff.rfl
/-- Unfolding characterization of `u < v` on `BaseB`. -/
theorem BaseB.lt_iff (u v : BaseB) : u < v ↔ ltB u v := Iff.rfl

/-- Explicit description of `relComp rel1 rel2`. -/
theorem relComp_rel1_rel2_iff {u v : BaseB} :
    relComp rel1 rel2 u v ↔ ∃ (δ : Delta) (n : ℕ) (w x : Word),
      w < x ∧ u = ⟨δ.fst, n, .elem δ (.word w)⟩ ∧ v = BaseB.topAt (f δ x) (n + 1) := by
  constructor
  · rintro ⟨_, ⟨h1, h2, hlt⟩, δ, n, x, rfl, rfl⟩
    obtain ⟨_, hm, hu⟩ := BaseL.lt_elem_iff.mp hlt; obtain ⟨w, _, rfl⟩ := BaseM.le_word_iff.mp hm.le
    exact ⟨δ, n, w, x, (BaseM.word_lt_word_iff w x).mp hm, BaseB.ext h1 h2 hu, rfl⟩
  · rintro ⟨δ, n, w, x, hwx, rfl, rfl⟩
    exact ⟨⟨δ.fst, n, .elem δ (.word x)⟩, ⟨rfl, rfl, by simp [hwx]⟩, δ, n, x, rfl, rfl⟩

/-- Explicit description of `relComp rel1 rel3`. -/
theorem relComp_rel1_rel3_iff {u v : BaseB} :
    relComp rel1 rel3 u v ↔ ∃ (δ : Delta) (n j k : ℕ), j < k ∧
      u = ⟨δ.snd, n, .elem δ (.nat j)⟩ ∧ v = BaseB.topAt (f δ (Word.single k)) (n + 1) := by
  constructor
  · rintro ⟨_, ⟨h1, h2, hlt⟩, δ, n, k, rfl, rfl⟩
    obtain ⟨_, hm, hu⟩ := BaseL.lt_elem_iff.mp hlt; obtain ⟨j, _, rfl⟩ := BaseM.le_nat_iff.mp hm.le
    exact ⟨δ, n, j, k, (BaseM.nat_lt_nat_iff j k).mp hm, BaseB.ext h1 h2 hu, rfl⟩
  · rintro ⟨δ, n, j, k, hjk, rfl, rfl⟩
    exact ⟨⟨δ.snd, n, .elem δ (.nat k)⟩, ⟨rfl, rfl, by simp [hjk]⟩, δ, n, k, rfl, rfl⟩

/-- Explicit description of `relComp rel1 rel4`. -/
theorem relComp_rel1_rel4_iff {u v : BaseB} :
    relComp rel1 rel4 u v ↔ ∃ (δ : Delta) (n : ℕ) (s : Word) (j k : ℕ), j < k ∧
      u = ⟨f δ s, n, .elem δ (.nat j)⟩ ∧ v = BaseB.topAt (f δ (s.snoc k)) n := by
  constructor
  · rintro ⟨_, ⟨h1, h2, hlt⟩, δ, n, s, k, rfl, rfl⟩
    obtain ⟨_, hm, hu⟩ := BaseL.lt_elem_iff.mp hlt; obtain ⟨j, _, rfl⟩ := BaseM.le_nat_iff.mp hm.le
    exact ⟨δ, n, s, j, k, (BaseM.nat_lt_nat_iff j k).mp hm, BaseB.ext h1 h2 hu, rfl⟩
  · rintro ⟨δ, n, s, j, k, hjk, rfl, rfl⟩
    exact ⟨⟨f δ s, n, .elem δ (.nat k)⟩, ⟨rfl, rfl, by simp [hjk]⟩, δ, n, s, k, rfl, rfl⟩

namespace BaseB

@[simp] theorem topAt_le_iff {m n : ℕ} {v : BaseB} : topAt m n ≤ v ↔ v = topAt m n :=
  ⟨fun h ↦ h.elim Eq.symm fun hlt ↦ absurd hlt (not_ltB_of_val_top rfl), fun h ↦ h ▸ le_rfl⟩
@[simp] theorem not_topAt_lt {m n : ℕ} {v : BaseB} : ¬ topAt m n < v :=
  fun h ↦ h.ne' (topAt_le_iff.mp h.le)

/-- Lifting the order on `BaseL` to `BaseB` at fixed `(m, n)`. -/
theorem le_of_val_le {m n : ℕ} {z y : BaseL} (h : z ≤ y) :
    (⟨m, n, z⟩ : BaseB) ≤ ⟨m, n, y⟩ :=
  (eq_or_lt_of_le h).elim (fun h' ↦ h' ▸ le_rfl) fun hlt ↦ Or.inr (Or.inl ⟨rfl, rfl, hlt⟩)

private lemma le_of_eq_fst_snd_val_le {u v : BaseB}
    (h1 : u.fst = v.fst) (h2 : u.snd = v.snd) (h3 : u.val ≤ v.val) : u ≤ v := by
  rcases u with ⟨u1, u2, uv⟩; rcases v with ⟨v1, v2, vv⟩; cases h1; cases h2; exact le_of_val_le h3

/-- Constructor for `rel2` strict inequalities in `BaseB`. -/
theorem rel2_lt {δ : Delta} (n : ℕ) {w x : Word} (hwx : w ≤ x) :
    (⟨δ.fst, n, .elem δ (.word w)⟩ : BaseB) < topAt (f δ x) (n + 1) :=
  (eq_or_lt_of_le hwx).elim (fun h ↦ h ▸ Or.inr (Or.inl ⟨δ, n, w, rfl, rfl⟩))
    fun hlt ↦ Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (relComp_rel1_rel2_iff.mpr ⟨δ, n, w, x, hlt, rfl, rfl⟩)))))

/-- Constructor for `rel3` strict inequalities in `BaseB`. -/
theorem rel3_lt {δ : Delta} (n : ℕ) {j k : ℕ} (hjk : j ≤ k) :
    (⟨δ.snd, n, .elem δ (.nat j)⟩ : BaseB) < topAt (f δ (Word.single k)) (n + 1) :=
  (eq_or_lt_of_le hjk).elim (fun h ↦ h ▸ Or.inr (Or.inr (Or.inl ⟨δ, n, j, rfl, rfl⟩)))
    fun hlt ↦ Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (relComp_rel1_rel3_iff.mpr ⟨δ, n, j, k, hlt, rfl, rfl⟩))))))

/-- Constructor for `rel4` strict inequalities in `BaseB`. -/
theorem rel4_lt {δ : Delta} (n : ℕ) (s : Word) {j k : ℕ} (hjk : j ≤ k) :
    (⟨f δ s, n, .elem δ (.nat j)⟩ : BaseB) < topAt (f δ (s.snoc k)) n :=
  (eq_or_lt_of_le hjk).elim (fun h ↦ h ▸ Or.inr (Or.inr (Or.inr (Or.inl ⟨δ, n, s, j, rfl, rfl⟩))))
    fun hlt ↦ Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (relComp_rel1_rel4_iff.mpr ⟨δ, n, s, j, k, hlt, rfl, rfl⟩))))))

/-- Complete characterization of `u ≤ BaseB.topAt m n`. -/
theorem le_topAt_iff {u : BaseB} {m n : ℕ} :
    u ≤ topAt m n ↔
      (u.fst = m ∧ u.snd = n) ∨
      (∃ (δ : Delta) (w x : Word),
        w ≤ x ∧ u = ⟨δ.fst, u.snd, .elem δ (.word w)⟩ ∧ m = f δ x ∧ n = u.snd + 1) ∨
      (∃ (δ : Delta) (j k : ℕ), j ≤ k ∧
        u = ⟨δ.snd, u.snd, .elem δ (.nat j)⟩ ∧ m = f δ (Word.single k) ∧ n = u.snd + 1) ∨
      (∃ (δ : Delta) (s : Word) (j k : ℕ),
        j ≤ k ∧ u = ⟨f δ s, n, .elem δ (.nat j)⟩ ∧ m = f δ (s.snoc k) ∧ u.snd = n) := by
  constructor
  · rintro (rfl | hlt)
    · exact Or.inl ⟨rfl, rfl⟩
    · rcases hlt with ⟨h1, h2, _⟩ | ⟨δ, _, x, rfl, htop⟩ | ⟨δ, _, k, rfl, htop⟩ |
        ⟨δ, _, s, k, rfl, htop⟩ | hc2 | hc3 | hc4
      · exact Or.inl ⟨h1, h2⟩
      · obtain ⟨rfl, rfl⟩ := topAt_inj.mp htop
        exact Or.inr (Or.inl ⟨δ, x, x, le_rfl, rfl, rfl, rfl⟩)
      · obtain ⟨rfl, rfl⟩ := topAt_inj.mp htop
        exact Or.inr (Or.inr (Or.inl ⟨δ, k, k, le_rfl, rfl, rfl, rfl⟩))
      · obtain ⟨rfl, rfl⟩ := topAt_inj.mp htop
        exact Or.inr (Or.inr (Or.inr ⟨δ, s, k, k, le_rfl, rfl, rfl, rfl⟩))
      · obtain ⟨δ, _, w, x, hwx, rfl, htop⟩ := relComp_rel1_rel2_iff.mp hc2
        obtain ⟨rfl, rfl⟩ := topAt_inj.mp htop
        exact Or.inr (Or.inl ⟨δ, w, x, hwx.le, rfl, rfl, rfl⟩)
      · obtain ⟨δ, _, j, k, hjk, rfl, htop⟩ := relComp_rel1_rel3_iff.mp hc3
        obtain ⟨rfl, rfl⟩ := topAt_inj.mp htop
        exact Or.inr (Or.inr (Or.inl ⟨δ, j, k, hjk.le, rfl, rfl, rfl⟩))
      · obtain ⟨δ, _, s, j, k, hjk, rfl, htop⟩ := relComp_rel1_rel4_iff.mp hc4
        obtain ⟨rfl, rfl⟩ := topAt_inj.mp htop
        exact Or.inr (Or.inr (Or.inr ⟨δ, s, j, k, hjk.le, rfl, rfl, rfl⟩))
  · rintro (⟨rfl, rfl⟩ | ⟨_, _, _, hwx, hu, rfl, rfl⟩ | ⟨_, _, _, hjk, hu, rfl, rfl⟩ |
      ⟨_, s, _, _, hjk, hu, rfl, _⟩)
    · exact le_of_val_le le_top
    · rw [hu]; exact (rel2_lt u.snd hwx).le
    · rw [hu]; exact (rel3_lt u.snd hjk).le
    · rw [hu]; exact (rel4_lt n s hjk).le

/-- Simplified characterization of `u ≤ v` when `v.val ≠ .top`. -/
theorem le_of_val_ne_top {u v : BaseB} (hle : u ≤ v) (hv : v.val ≠ .top) :
    u.fst = v.fst ∧ u.snd = v.snd ∧ u.val ≤ v.val := by
  rcases hle with rfl | (⟨h1, h2, hlt⟩ | hrest)
  · exact ⟨rfl, rfl, le_rfl⟩
  · exact ⟨h1, h2, hlt.le⟩
  · exact absurd (val_ne_top_of_ltB_non_rel1 hrest).2 hv

/-- Case-split characterization of `u ≤ v` on `BaseB`. -/
theorem le_iff_cases {u v : BaseB} :
    u ≤ v ↔
      (u.fst = v.fst ∧ u.snd = v.snd ∧ u.val ≤ v.val) ∨
      (v.val = .top ∧ (
        (∃ (δ : Delta) (w x : Word),
          w ≤ x ∧ u = ⟨δ.fst, u.snd, .elem δ (.word w)⟩ ∧ v = topAt (f δ x) (u.snd + 1)) ∨
        (∃ (δ : Delta) (j k : ℕ), j ≤ k ∧
          u = ⟨δ.snd, u.snd, .elem δ (.nat j)⟩ ∧ v = topAt (f δ (Word.single k)) (u.snd + 1)) ∨
        (∃ (δ : Delta) (s : Word) (j k : ℕ),
          j ≤ k ∧ u = ⟨f δ s, v.snd, .elem δ (.nat j)⟩ ∧
            v = topAt (f δ (s.snoc k)) v.snd ∧ u.snd = v.snd))) := by
  constructor
  · intro h; rcases v with ⟨vm, vn, lv⟩
    cases lv with
    | elem _ _ =>
      obtain ⟨h1, h2, hval⟩ := le_of_val_ne_top h (by simp); exact Or.inl ⟨h1, h2, hval⟩
    | top =>
      change u ≤ topAt vm vn at h
      rcases le_topAt_iff.mp h with ⟨h1, h2⟩ | ⟨δ, w, x, hwx, hu, rfl, rfl⟩ |
        ⟨δ, j, k, hjk, hu, rfl, rfl⟩ | ⟨δ, s, j, k, hjk, hu, rfl, hsnd⟩
      · exact Or.inl ⟨h1, h2, le_top⟩
      · exact Or.inr ⟨rfl, Or.inl ⟨δ, w, x, hwx, hu, rfl⟩⟩
      · exact Or.inr ⟨rfl, Or.inr (Or.inl ⟨δ, j, k, hjk, hu, rfl⟩)⟩
      · exact Or.inr ⟨rfl, Or.inr (Or.inr ⟨δ, s, j, k, hjk, hu, rfl, hsnd⟩)⟩
  · rintro (⟨h1, h2, hval⟩ | ⟨_, ⟨_, _, _, hwx, hu, rfl⟩ | ⟨_, _, _, hjk, hu, rfl⟩ |
      ⟨_, s, _, _, hjk, hu, hv, _⟩⟩)
    · exact le_of_eq_fst_snd_val_le h1 h2 hval
    · rw [hu]; exact (rel2_lt u.snd hwx).le
    · rw [hu]; exact (rel3_lt u.snd hjk).le
    · rw [hu, hv]; exact (rel4_lt v.snd s hjk).le

/-- First coordinate is monotone along `BaseB`. -/
theorem fst_le_of_le {u v : BaseB} (h : u ≤ v) : u.fst ≤ v.fst := by
  rcases le_iff_cases.mp h with ⟨h1, _⟩ | ⟨_, ⟨δ, _, x, _, hu, hv⟩ | ⟨δ, _, k, _, hu, hv⟩ |
      ⟨δ, s, _, k, _, hu, hv, _⟩⟩
  · exact h1.le
  · rw [hu, hv]; exact (δ.lt.trans (gt_snd_f δ x)).le
  · rw [hu, hv]; exact (gt_snd_f δ (Word.single k)).le
  · rw [hu, hv]; exact (strictMono_f δ (s.lt_snoc k)).le

/-- Second coordinate (level index) is monotone along `BaseB`. -/
theorem snd_le_of_le {u v : BaseB} (h : u ≤ v) : u.snd ≤ v.snd := by
  rcases le_iff_cases.mp h with ⟨_, h2, _⟩ | ⟨_, ⟨_, _, _, _, _, hv⟩ | ⟨_, _, _, _, _, hv⟩ |
      ⟨_, _, _, _, _, _, _, hsnd⟩⟩
  · exact h2.le
  · rw [hv]; exact Nat.le_succ _
  · rw [hv]; exact Nat.le_succ _
  · exact hsnd.le

/-- Any comparison `u ≤ v` in `BaseB` increases the second coordinate by at most `1`. -/
theorem le_snd_add_one_of_le {u v : BaseB} (h : u ≤ v) : v.snd ≤ u.snd + 1 := by
  rcases le_iff_cases.mp h with ⟨_, h2, _⟩ | ⟨_, ⟨_, _, _, _, _, hv⟩ | ⟨_, _, _, _, _, hv⟩ |
      ⟨_, _, _, _, _, _, _, hsnd⟩⟩
  · exact h2 ▸ Nat.le_succ _
  · rw [hv, snd_topAt]
  · rw [hv, snd_topAt]
  · exact hsnd ▸ Nat.le_succ _

/-- Strict increase in the second coordinate forces `v.val = .top`. -/
theorem val_eq_top_of_le_of_snd_lt {u v : BaseB} (h : u ≤ v) (hsnd : u.snd < v.snd) :
    v.val = .top := by by_contra hne; exact hsnd.ne (le_of_val_ne_top h hne).2.1

/-- Strict increase in the first coordinate forces `v.val = .top`. -/
theorem val_eq_top_of_le_of_fst_lt {u v : BaseB} (h : u ≤ v) (hfst : u.fst < v.fst) :
    v.val = .top := by by_contra hne; exact hfst.ne (le_of_val_ne_top h hne).1

@[simp] theorem elem_word_le_topAt_iff (δ : Delta) (n : ℕ) (w x : Word) :
    (⟨δ.fst, n, .elem δ (.word w)⟩ : BaseB) ≤ topAt (f δ x) (n + 1) ↔ w ≤ x := by
  refine ⟨fun h ↦ ?_, fun h ↦ (rel2_lt n h).le⟩
  rcases le_topAt_iff.mp h with ⟨_, hsnd⟩ | ⟨_, _, _, hwx, hu, hf, _⟩ |
    ⟨_, _, _, _, hu, _, _⟩ | ⟨_, _, _, _, _, _, _, hsnd⟩
  · exact absurd hsnd (Nat.ne_of_lt (Nat.lt_succ_self n))
  · simp only [mk.injEq, BaseL.elem.injEq, BaseM.word.injEq] at hu
    rcases hu with ⟨_, _, rfl, rfl⟩; exact (f_eq_f_iff.mp hf).2 ▸ hwx
  · simp at hu
  · exact absurd hsnd (Nat.ne_of_lt (Nat.lt_succ_self n))

@[simp] theorem elem_nat_le_topAt_succ_iff (δ : Delta) (n j k : ℕ) :
    (⟨δ.snd, n, .elem δ (.nat j)⟩ : BaseB) ≤ topAt (f δ (Word.single k)) (n + 1) ↔ j ≤ k := by
  refine ⟨fun h ↦ ?_, fun h ↦ (rel3_lt n h).le⟩
  rcases le_topAt_iff.mp h with ⟨_, hsnd⟩ | ⟨_, _, _, _, hu, _, _⟩ |
    ⟨_, _, _, hjk, hu, hf, _⟩ | ⟨_, _, _, _, _, _, _, hsnd⟩
  · exact absurd hsnd (Nat.ne_of_lt (Nat.lt_succ_self n))
  · simp at hu
  · simp only [mk.injEq, BaseL.elem.injEq, BaseM.nat.injEq] at hu
    rcases hu with ⟨_, _, rfl, rfl⟩; exact (Word.single_inj.mp (f_eq_f_iff.mp hf).2) ▸ hjk
  · exact absurd hsnd (Nat.ne_of_lt (Nat.lt_succ_self n))

@[simp] theorem elem_nat_le_topAt_same_iff (δ : Delta) (n : ℕ) (s : Word) (j k : ℕ) :
    (⟨f δ s, n, .elem δ (.nat j)⟩ : BaseB) ≤ topAt (f δ (s.snoc k)) n ↔ j ≤ k := by
  refine ⟨fun h ↦ ?_, fun h ↦ (rel4_lt n s h).le⟩
  rcases le_topAt_iff.mp h with ⟨hfst, _⟩ | ⟨_, _, _, _, _, _, hns⟩ |
    ⟨_, _, _, _, _, _, hns⟩ | ⟨_, _, _, _, hjk, hu, hf, _⟩
  · exact absurd hfst (strictMono_f δ (s.lt_snoc k)).ne
  · exact absurd hns (Nat.ne_of_lt (Nat.lt_succ_self n))
  · exact absurd hns (Nat.ne_of_lt (Nat.lt_succ_self n))
  · simp only [mk.injEq, BaseL.elem.injEq, BaseM.nat.injEq] at hu
    rcases hu with ⟨_, _, rfl, rfl⟩; exact (Word.snoc_inj.mp (f_eq_f_iff.mp hf).2).2 ▸ hjk

end BaseB

/-- Characterization of maximal elements in `BaseB`: `u` is maximal iff `u.val = .top`. -/
theorem maxB_iff (u : BaseB) : u.val = .top ↔ ∀ v : BaseB, u ≤ v → v = u :=
  ⟨fun hu _ huv ↦ by
    have hutop : u = BaseB.topAt u.fst u.snd := BaseB.ext rfl rfl hu
    rw [hutop] at huv ⊢; exact BaseB.topAt_le_iff.mp huv,
   fun hmax ↦ congrArg BaseB.val (hmax (BaseB.topAt u.fst u.snd) (BaseB.le_of_val_le le_top)).symm⟩

private lemma exists_gt_of_infinite_nat {A : Set ℕ} (hA : A.Infinite) (N : ℕ) :
    ∃ k ∈ A, N < k := by
  by_contra! hbd; exact hA ((finite_le_nat N).subset fun k hk ↦ hbd k hk)

private lemma baseB_infinite_nat_of_no_greatest {m n : ℕ} {δ : Delta} {D : Set BaseB}
    (hne : D.Nonempty) (hnog : ¬ ∃ g, IsGreatest D g)
    (hsub : ∀ u ∈ D, ∃ k : ℕ, u = ⟨m, n, .elem δ (.nat k)⟩) :
    {k : ℕ | (⟨m, n, .elem δ (.nat k)⟩ : BaseB) ∈ D}.Infinite := by
  intro hfin; obtain ⟨u₀, hu₀⟩ := hne; obtain ⟨k₀, rfl⟩ := hsub u₀ hu₀
  obtain ⟨kmax, hkmax, hmax⟩ :=
    exists_max_image {k : ℕ | (⟨m, n, .elem δ (.nat k)⟩ : BaseB) ∈ D} id hfin ⟨k₀, hu₀⟩
  refine hnog ⟨⟨m, n, .elem δ (.nat kmax)⟩, hkmax, fun u hu ↦ ?_⟩
  obtain ⟨k, rfl⟩ := hsub u hu
  exact BaseB.le_of_val_le ((BaseL.elem_le_elem_iff δ δ (.nat k) (.nat kmax)).mpr ⟨rfl, hmax k hu⟩)

private lemma word_single_ne_snoc (r : ℕ) (s : Word) (r' : ℕ) : Word.single r ≠ s.snoc r' := by
  intro h; have hlen := congrArg (fun w : Word ↦ w.val.length) h
  simp only [Word.val_single, Word.val_snoc, List.length_singleton, List.length_append] at hlen
  have : 0 < s.val.length := List.length_pos_iff.mpr s.ne_nil; omega

private lemma baseB_unique_ub_nat {m n : ℕ} {δ : Delta} {D : Set BaseB}
    (hne : D.Nonempty) (hsub : ∀ u ∈ D, ∃ k : ℕ, u = ⟨m, n, .elem δ (.nat k)⟩)
    (hinf : {k : ℕ | (⟨m, n, .elem δ (.nat k)⟩ : BaseB) ∈ D}.Infinite)
    {b : BaseB} (hb : b ∈ upperBounds D) : b = BaseB.topAt m n := by
  rcases b with ⟨mb, nb, lb⟩
  cases lb with
  | elem _ _ =>
    exfalso; obtain ⟨u₀, hu₀⟩ := hne; obtain ⟨k₀, rfl⟩ := hsub u₀ hu₀
    obtain ⟨rfl, hky⟩ := (BaseL.elem_le_elem_iff _ _ _ _).mp
      (BaseB.le_of_val_ne_top (hb hu₀) (by simp)).2.2
    obtain ⟨kb, _, rfl⟩ := BaseM.nat_le_iff.mp hky
    obtain ⟨k, hk, hkkb⟩ := exists_gt_of_infinite_nat hinf kb
    exact hkkb.not_ge ((BaseL.elem_le_elem_iff _ _ _ _).mp
      (BaseB.le_of_val_ne_top (hb hk) (by simp)).2.2).2
  | top =>
    change BaseB.topAt mb nb = BaseB.topAt m n; by_contra hne_top
    obtain ⟨u₀, hu₀⟩ := hne; obtain ⟨k₀, rfl⟩ := hsub u₀ hu₀
    rcases BaseB.le_topAt_iff.mp (hb hu₀) with ⟨rfl, rfl⟩ | ⟨_, _, _, _, h0', _⟩ |
      ⟨_, _, r, _, h0', hmb, rfl⟩ | ⟨_, s, _, r, _, h0', hmb, rfl⟩
    · exact hne_top rfl
    · simp at h0'
    · simp only [BaseB.mk.injEq, BaseL.elem.injEq, BaseM.nat.injEq] at h0'
      rcases h0' with ⟨rfl, _, rfl, _⟩
      obtain ⟨k, hk, hkr⟩ := exists_gt_of_infinite_nat hinf r
      rcases BaseB.le_topAt_iff.mp (hb hk) with ⟨_, h2⟩ | ⟨_, _, _, _, hk', _⟩ |
        ⟨_, _, r', _, hk', hmb', _⟩ | ⟨_, s', _, r', _, hk', hmb', _⟩
      · exact (Nat.ne_of_lt (Nat.lt_succ_self n)) h2
      · simp at hk'
      · simp only [BaseB.mk.injEq, BaseL.elem.injEq, BaseM.nat.injEq] at hk'
        rcases hk' with ⟨_, _, rfl, rfl⟩
        have hrr' := Word.single_inj.mp (f_eq_f_iff.mp (hmb.symm.trans hmb')).2; omega
      · simp only [BaseB.mk.injEq, BaseL.elem.injEq, BaseM.nat.injEq] at hk'
        rcases hk' with ⟨_, _, rfl, rfl⟩
        exact word_single_ne_snoc r s' r' (f_eq_f_iff.mp (hmb.symm.trans hmb')).2
    · simp only [BaseB.mk.injEq, BaseL.elem.injEq, BaseM.nat.injEq] at h0'
      rcases h0' with ⟨rfl, _, rfl, _⟩
      obtain ⟨k, hk, hkr⟩ := exists_gt_of_infinite_nat hinf r
      rcases BaseB.le_topAt_iff.mp (hb hk) with ⟨h1, _⟩ | ⟨_, _, _, _, hk', _⟩ |
        ⟨_, _, r', _, hk', hmb', _⟩ | ⟨_, s', _, r', _, hk', hmb', _⟩
      · exact (strictMono_f δ (s.lt_snoc r)).ne (h1.trans hmb)
      · simp at hk'
      · simp only [BaseB.mk.injEq, BaseL.elem.injEq, BaseM.nat.injEq] at hk'
        rcases hk' with ⟨_, _, rfl, rfl⟩
        exact word_single_ne_snoc r' s r (f_eq_f_iff.mp (hmb.symm.trans hmb')).2.symm
      · simp only [BaseB.mk.injEq, BaseL.elem.injEq, BaseM.nat.injEq] at hk'
        rcases hk' with ⟨_, _, rfl, rfl⟩
        have hsn := (Word.snoc_inj.mp (f_eq_f_iff.mp (hmb.symm.trans hmb')).2).2; omega

private lemma baseB_unique_ub_word {m n : ℕ} {δ : Delta} {D : Set BaseB}
    (hne : D.Nonempty) (hsub : ∀ u ∈ D, ∃ w : Word, u = ⟨m, n, .elem δ (.word w)⟩)
    (hunb : ∀ l : ℕ, ∃ w ∈ {w : Word | (⟨m, n, .elem δ (.word w)⟩ : BaseB) ∈ D},
      l < w.val.length)
    {b : BaseB} (hb : b ∈ upperBounds D) : b = BaseB.topAt m n := by
  rcases b with ⟨mb, nb, lb⟩
  cases lb with
  | elem _ _ =>
    exfalso; obtain ⟨u₀, hu₀⟩ := hne; obtain ⟨w₀, rfl⟩ := hsub u₀ hu₀
    obtain ⟨rfl, hwy⟩ := (BaseL.elem_le_elem_iff _ _ _ _).mp
      (BaseB.le_of_val_ne_top (hb hu₀) (by simp)).2.2
    obtain ⟨wb, _, rfl⟩ := BaseM.word_le_iff.mp hwy
    obtain ⟨w, hw, hlen⟩ := hunb wb.val.length
    exact hlen.not_ge (((BaseL.elem_le_elem_iff _ _ _ _).mp
      (BaseB.le_of_val_ne_top (hb hw) (by simp)).2.2).2 : w ≤ wb).length_le
  | top =>
    change BaseB.topAt mb nb = BaseB.topAt m n; by_contra hne_top
    obtain ⟨u₀, hu₀⟩ := hne; obtain ⟨w₀, rfl⟩ := hsub u₀ hu₀
    rcases BaseB.le_topAt_iff.mp (hb hu₀) with ⟨rfl, rfl⟩ |
      ⟨_, _, x, _, h0', hmb, rfl⟩ | ⟨_, _, _, _, h0', _⟩ | ⟨_, _, _, _, _, h0', _⟩
    · exact hne_top rfl
    · simp only [BaseB.mk.injEq, BaseL.elem.injEq, BaseM.word.injEq] at h0'
      rcases h0' with ⟨rfl, _, rfl, _⟩; obtain ⟨w, hw, hlen⟩ := hunb x.val.length
      rcases BaseB.le_topAt_iff.mp (hb hw) with ⟨_, h2⟩ |
        ⟨_, _, x', hwx', hk', hmb', _⟩ | ⟨_, _, _, _, hk', _⟩ | ⟨_, _, _, _, _, hk', _⟩
      · exact (Nat.ne_of_lt (Nat.lt_succ_self n)) h2
      · simp only [BaseB.mk.injEq, BaseL.elem.injEq, BaseM.word.injEq] at hk'
        rcases hk' with ⟨_, _, rfl, rfl⟩
        have hxx' := (f_eq_f_iff.mp (hmb.symm.trans hmb')).2
        rw [← hxx'] at hwx'; exact hlen.not_ge hwx'.length_le
      · simp at hk'
      · simp at hk'
    · simp at h0'
    · simp at h0'

/-- Every nonempty upward-directed subset `D ⊆ BaseB` with no greatest element is either an
infinite `ℕ`-chain in a single fiber or an unbounded-length `Word`-chain in a single fiber, and in
both cases admits `BaseB.topAt m n` as its unique upper bound (and least upper bound). -/
theorem directedOn_no_greatest_baseB {D : Set BaseB} (hne : D.Nonempty)
    (hdir : DirectedOn (· ≤ ·) D) (hnog : ¬ ∃ g, IsGreatest D g) :
    ∃ (m n : ℕ) (δ : Delta),
      (((∀ u ∈ D, ∃ k : ℕ, u = ⟨m, n, .elem δ (.nat k)⟩) ∧
          {k : ℕ | (⟨m, n, .elem δ (.nat k)⟩ : BaseB) ∈ D}.Infinite) ∨
        ((∀ u ∈ D, ∃ w : Word, u = ⟨m, n, .elem δ (.word w)⟩) ∧
          IsChain (· ≤ ·) {w : Word | (⟨m, n, .elem δ (.word w)⟩ : BaseB) ∈ D} ∧
          ∀ l : ℕ, ∃ w ∈ {w : Word | (⟨m, n, .elem δ (.word w)⟩ : BaseB) ∈ D},
            l < w.val.length)) ∧
      IsLUB D (BaseB.topAt m n) ∧ ∀ b ∈ upperBounds D, b = BaseB.topAt m n := by
  have hnot_top : ∀ u ∈ D, u.val ≠ .top := fun u hu hutop ↦ hnog ⟨u, hu, fun v hv ↦ by
    obtain ⟨w, _, huw, hvw⟩ := hdir u hu v hv; exact ((maxB_iff u).mp hutop w huw) ▸ hvw⟩
  obtain ⟨u₀, hu₀⟩ := hne; rcases u₀ with ⟨m, n, v₀⟩
  cases v₀ with
  | top => exact absurd rfl (hnot_top _ hu₀)
  | elem δ x₀ =>
    have hfib : ∀ v ∈ D, ∃ z : BaseM, v = ⟨m, n, .elem δ z⟩ ∧
        (∃ y : BaseM, x₀ ≤ y ∧ z ≤ y) := fun v hv ↦ by
      obtain ⟨w, hw, huw, hvw⟩ := hdir ⟨m, n, .elem δ x₀⟩ hu₀ v hv; have hwnet := hnot_top w hw
      obtain ⟨hw1, hw2, hwval⟩ := BaseB.le_of_val_ne_top huw hwnet
      obtain ⟨hv1, hv2, hvval⟩ := BaseB.le_of_val_ne_top hvw hwnet
      cases hwv : w.val with
      | top => exact absurd hwv hwnet
      | elem δ' y =>
        rw [hwv] at hwval hvval; obtain ⟨rfl, hxy⟩ := (BaseL.elem_le_elem_iff _ _ _ _).mp hwval
        obtain ⟨z, hzy, hzv⟩ := BaseL.le_elem_iff.mp hvval
        exact ⟨z, BaseB.ext (hv1.trans hw1.symm) (hv2.trans hw2.symm) hzv, y, hxy, hzy⟩
    cases x₀ with
    | nat k₀ =>
      have hsub : ∀ v ∈ D, ∃ k : ℕ, v = ⟨m, n, .elem δ (.nat k)⟩ := fun v hv ↦ by
        obtain ⟨_, rfl, y, hky, hzy⟩ := hfib v hv
        obtain ⟨_, _, rfl⟩ := BaseM.nat_le_iff.mp hky; obtain ⟨k, _, rfl⟩ := BaseM.le_nat_iff.mp hzy
        exact ⟨k, rfl⟩
      have hinf := baseB_infinite_nat_of_no_greatest ⟨⟨m, n, .elem δ (.nat k₀)⟩, hu₀⟩ hnog hsub
      have hub : ∀ b ∈ upperBounds D, b = BaseB.topAt m n := fun _ hb ↦
        baseB_unique_ub_nat ⟨⟨m, n, .elem δ (.nat k₀)⟩, hu₀⟩ hsub hinf hb
      refine ⟨m, n, δ, Or.inl ⟨hsub, hinf⟩, ⟨fun v hv ↦ ?_, fun b hb ↦ (hub b hb).symm.le⟩, hub⟩
      obtain ⟨_, rfl⟩ := hsub v hv; exact BaseB.le_of_val_le le_top
    | word w₀ =>
      have hsub : ∀ v ∈ D, ∃ w : Word, v = ⟨m, n, .elem δ (.word w)⟩ := fun v hv ↦ by
        obtain ⟨_, rfl, y, hwy, hzy⟩ := hfib v hv
        obtain ⟨_, _, rfl⟩ := BaseM.word_le_iff.mp hwy
        obtain ⟨w, _, rfl⟩ := BaseM.le_word_iff.mp hzy; exact ⟨w, rfl⟩
      let E_w : Set Word := {w : Word | (⟨m, n, .elem δ (.word w)⟩ : BaseB) ∈ D}
      have hEdir : DirectedOn (· ≤ ·) E_w := fun _ hw₁ _ hw₂ ↦ by
        obtain ⟨t, ht, h₁, h₂⟩ := hdir _ hw₁ _ hw₂; obtain ⟨wt, rfl⟩ := hsub t ht
        exact ⟨wt, ht,
          ((BaseL.elem_le_elem_iff _ _ _ _).mp (BaseB.le_of_val_ne_top h₁ (by simp)).2.2).2,
          ((BaseL.elem_le_elem_iff _ _ _ _).mp (BaseB.le_of_val_ne_top h₂ (by simp)).2.2).2⟩
      have hEnog : ¬ ∃ g, IsGreatest E_w g := by
        rintro ⟨g, hg, hmax⟩; refine hnog ⟨⟨m, n, .elem δ (.word g)⟩, hg, fun v hv ↦ ?_⟩
        obtain ⟨w, rfl⟩ := hsub v hv
        exact BaseB.le_of_val_le ((BaseL.elem_le_elem_iff _ _ _ _).mpr ⟨rfl, hmax hv⟩)
      have hunb := Word.unbounded_length_of_directedOn_no_greatest ⟨w₀, hu₀⟩ hEdir hEnog
      have hub : ∀ b ∈ upperBounds D, b = BaseB.topAt m n := fun _ hb ↦
        baseB_unique_ub_word ⟨⟨m, n, .elem δ (.word w₀)⟩, hu₀⟩ hsub hunb hb
      refine ⟨m, n, δ, Or.inr ⟨hsub, Word.isChain_of_directedOn hEdir, hunb⟩,
        ⟨fun v hv ↦ ?_, fun b hb ↦ (hub b hb).symm.le⟩, hub⟩
      obtain ⟨_, rfl⟩ := hsub v hv; exact BaseB.le_of_val_le le_top

/-- Every nonempty upward-directed subset of `BaseB` admits a least upper bound. -/
theorem exists_isLUB_baseB {D : Set BaseB} (hne : D.Nonempty) (hdir : DirectedOn (· ≤ ·) D) :
    ∃ u : BaseB, IsLUB D u := by
  by_cases hg : ∃ g, IsGreatest D g
  · obtain ⟨g, hgt⟩ := hg; exact ⟨g, hgt.isLUB⟩
  · obtain ⟨m, n, _, _, hLUB, _⟩ := directedOn_no_greatest_baseB hne hdir hg
    exact ⟨BaseB.topAt m n, hLUB⟩

/-- Directed-completeness instance for `BaseB`. -/
instance : Order.IsDirectedComplete BaseB where
  exists_isLUB _ := exists_isLUB_baseB

/-! ### 6. Dcpo `DcpoP1` -/

/-- The first Miao–Xi–Jia–Li–Zhao dcpo
$P_1 = (\mathbb{N}^{\mathbb{N}} \times \mathbb{N}) \sqcup B \sqcup \{\top_1\}$. -/
inductive DcpoP1
  /-- Chain branch `(h, n) ∈ ℕ^ℕ × ℕ`. -/
  | chain (h : ℕ → ℕ) (n : ℕ)
  /-- Base poset element `b ∈ BaseB`. -/
  | base (b : BaseB)
  /-- Top element `⊤₁`. -/
  | top

namespace DcpoP1

/-- Partial order relation on `DcpoP1`. -/
protected def le : DcpoP1 → DcpoP1 → Prop
  | _, .top => True | .base b₁, .base b₂ => b₁ ≤ b₂ | .chain h n, .chain k m => h = k ∧ n ≤ m
  | .chain h n, .base b => ∃ m ≥ n, b = BaseB.topAt (h m) m | _, _ => False

/-- Partial order on `DcpoP1`. -/
instance : PartialOrder DcpoP1 where
  le := DcpoP1.le
  le_refl x := by cases x <;> simp [DcpoP1.le]
  le_trans x y z h₁ h₂ := by
    cases x <;> cases y <;> cases z <;> simp only [DcpoP1.le] at h₁ h₂ ⊢
    · rcases h₁ with ⟨rfl, h₁⟩; rcases h₂ with ⟨rfl, h₂⟩; exact ⟨rfl, h₁.trans h₂⟩
    · rcases h₁ with ⟨rfl, h₁⟩; rcases h₂ with ⟨m, hm, rfl⟩; exact ⟨m, h₁.trans hm, rfl⟩
    · rcases h₁ with ⟨m, hm, rfl⟩; exact ⟨m, hm, BaseB.topAt_le_iff.mp h₂⟩
    · exact h₁.trans h₂
  le_antisymm x y h₁ h₂ := by
    cases x <;> cases y <;> simp only [DcpoP1.le] at h₁ h₂
    · rcases h₁ with ⟨rfl, h₁⟩; exact congrArg (DcpoP1.chain _) (le_antisymm h₁ h₂.2)
    · exact congrArg DcpoP1.base (le_antisymm h₁ h₂)
    · rfl

/-- Top element `⊤₁` instance for `DcpoP1`. -/
instance : OrderTop DcpoP1 where top := .top; le_top x := by cases x <;> trivial

@[simp] theorem top_eq : (⊤ : DcpoP1) = DcpoP1.top := rfl
@[simp, grind =] theorem base_le_base_iff (b₁ b₂ : BaseB) :
    DcpoP1.base b₁ ≤ DcpoP1.base b₂ ↔ b₁ ≤ b₂ := Iff.rfl
@[simp, grind =] theorem chain_le_chain_iff (h k : ℕ → ℕ) (n m : ℕ) :
    DcpoP1.chain h n ≤ DcpoP1.chain k m ↔ h = k ∧ n ≤ m := Iff.rfl
@[simp, grind =] theorem chain_le_base_iff (h : ℕ → ℕ) (n : ℕ) (b : BaseB) :
    DcpoP1.chain h n ≤ DcpoP1.base b ↔ ∃ m ≥ n, b = BaseB.topAt (h m) m := Iff.rfl
@[simp] theorem not_base_le_chain (b : BaseB) (h : ℕ → ℕ) (n : ℕ) :
    ¬ DcpoP1.base b ≤ DcpoP1.chain h n := not_false
@[simp] theorem not_top_le_base (b : BaseB) : ¬ DcpoP1.top ≤ DcpoP1.base b := not_false
@[simp] theorem not_top_le_chain (h : ℕ → ℕ) (n : ℕ) :
    ¬ DcpoP1.top ≤ DcpoP1.chain h n := not_false

/-- Strict inequality `(h, n) < base (topAt (h n) n)` in `DcpoP1`. -/
theorem chain_lt_topAt (h : ℕ → ℕ) (n : ℕ) :
    DcpoP1.chain h n < DcpoP1.base (BaseB.topAt (h n) n) :=
  lt_of_le_not_ge ⟨n, le_rfl, rfl⟩ (not_base_le_chain _ _ _)

end DcpoP1

/-- `DcpoP1` carries the least partial order extending `ℕ^ℕ × ℕ` and `BaseB` with
`(h, n) < base (topAt (h n) n)` and `u < top`. -/
theorem le_iff_of_least_p1 (u v : DcpoP1) :
    u ≤ v ↔
      ∀ (r : DcpoP1 → DcpoP1 → Prop),
        (∀ x, r x x) → (∀ x y z, r x y → r y z → r x z) →
        (∀ h n m, n ≤ m → r (.chain h n) (.chain h m)) →
        (∀ b₁ b₂, b₁ ≤ b₂ → r (.base b₁) (.base b₂)) →
        (∀ h n, r (.chain h n) (.base (BaseB.topAt (h n) n))) →
        (∀ x, r x .top) → r u v := by
  constructor
  · intro huv r hr_refl hr_trans hr_chain hr_base hr_topAt hr_top
    cases u <;> cases v
    · obtain ⟨rfl, hnm⟩ := huv; exact hr_chain _ _ _ hnm
    · obtain ⟨m, hnm, rfl⟩ := huv
      exact hr_trans _ (.chain _ m) _ (hr_chain _ _ m hnm) (hr_topAt _ m)
    · exact hr_top _
    · exact absurd huv (DcpoP1.not_base_le_chain _ _ _)
    · exact hr_base _ _ huv
    · exact hr_top _
    · exact absurd huv (DcpoP1.not_top_le_chain _ _)
    · exact absurd huv (DcpoP1.not_top_le_base _)
    · exact hr_refl .top
  · exact fun H ↦ H (· ≤ ·) (fun _ ↦ le_rfl) (fun _ _ _ ↦ le_trans) (fun _ _ _ hnm ↦ ⟨rfl, hnm⟩)
      (fun _ _ h ↦ h) (fun _ n ↦ ⟨n, le_rfl, rfl⟩) (fun _ ↦ le_top)

/-- Every nonempty directed subset `D ⊆ DcpoP1` without a greatest element either lies inside
`Set.range DcpoP1.base` with least upper bound `.base (BaseB.topAt m n)` or forms an infinite
chain `{DcpoP1.chain h n | n ∈ S}` with least upper bound `.top`. -/
theorem directedOn_no_greatest_p1 {D : Set DcpoP1} (hne : D.Nonempty)
    (hdir : DirectedOn (· ≤ ·) D) (hnog : ¬ ∃ g, IsGreatest D g) :
    (∃ (D_B : Set BaseB) (m n : ℕ), D_B.Nonempty ∧ DirectedOn (· ≤ ·) D_B ∧
        D = DcpoP1.base '' D_B ∧ IsLUB D_B (BaseB.topAt m n) ∧
        IsLUB D (.base (BaseB.topAt m n))) ∨
      (∃ (h : ℕ → ℕ), (∀ x ∈ D, ∃ n : ℕ, x = .chain h n) ∧
        {n : ℕ | DcpoP1.chain h n ∈ D}.Infinite ∧
        IsLUB D .top ∧ ∀ u ∈ upperBounds D, u = .top) := by
  have hnot_top : DcpoP1.top ∉ D := fun htop ↦ hnog ⟨.top, htop, fun _ _ ↦ le_top⟩
  by_cases hbase : ∃ b, DcpoP1.base b ∈ D
  · left
    have hsub_base : ∀ x ∈ D, ∃ b, x = .base b := fun x hx ↦ by
      cases x with
      | base b => exact ⟨b, rfl⟩
      | top => exact absurd hx hnot_top
      | chain h n =>
        exfalso; obtain ⟨b₀, hb₀⟩ := hbase
        obtain ⟨w, hw, hbw, hcw⟩ := hdir (.base b₀) hb₀ (.chain h n) hx
        cases w with
        | top => exact hnot_top hw
        | chain _ _ => exact hbw
        | base b =>
          obtain ⟨m, _, rfl⟩ := hcw
          refine hnog ⟨.base (BaseB.topAt (h m) m), hw, fun u hu ↦ ?_⟩
          obtain ⟨v, hv, hwv, huv⟩ := hdir _ hw u hu
          cases v with
          | top => exact absurd hv hnot_top
          | chain _ _ => exact absurd hwv (DcpoP1.not_base_le_chain _ _ _)
          | base _ => exact (BaseB.topAt_le_iff.mp hwv) ▸ huv
    let D_B : Set BaseB := {b : BaseB | DcpoP1.base b ∈ D}; obtain ⟨b₀, hb₀⟩ := hbase
    have hDBdir : DirectedOn (· ≤ ·) D_B := fun _ hb₁ _ hb₂ ↦ by
      obtain ⟨w, hw, h₁, h₂⟩ := hdir _ hb₁ _ hb₂; obtain ⟨bw, rfl⟩ := hsub_base w hw
      exact ⟨bw, hw, h₁, h₂⟩
    have hDBnog : ¬ ∃ g, IsGreatest D_B g := by
      rintro ⟨g, hg, hgmax⟩; refine hnog ⟨.base g, hg, fun x hx ↦ ?_⟩
      obtain ⟨b, rfl⟩ := hsub_base x hx; exact hgmax hx
    obtain ⟨m, n, _, _, hBLUB, _⟩ := directedOn_no_greatest_baseB ⟨b₀, hb₀⟩ hDBdir hDBnog
    have himg : D = DcpoP1.base '' D_B := by
      ext x; exact ⟨fun hx ↦ let ⟨b, hb⟩ := hsub_base x hx;
        ⟨b, show DcpoP1.base b ∈ D from hb ▸ hx, hb.symm⟩, fun ⟨_, hb, hbx⟩ ↦ hbx ▸ hb⟩
    refine ⟨D_B, m, n, ⟨b₀, hb₀⟩, hDBdir, himg, hBLUB, fun x hx ↦ ?_, fun u hu ↦ ?_⟩
    · obtain ⟨b, rfl⟩ := hsub_base x hx; exact hBLUB.1 hx
    · cases u with
      | top => exact le_top
      | chain _ _ => exact absurd (hu hb₀) (DcpoP1.not_base_le_chain _ _ _)
      | base _ => exact hBLUB.2 fun _ hb' ↦ hu hb'
  · right
    have hsub0 : ∀ x ∈ D, ∃ h n, x = DcpoP1.chain h n := fun x hx ↦ by
      cases x with
      | chain h n => exact ⟨h, n, rfl⟩
      | base b => exact absurd ⟨b, hx⟩ hbase
      | top => exact absurd hx hnot_top
    obtain ⟨x₀, hx₀⟩ := hne; obtain ⟨h, n₀, rfl⟩ := hsub0 x₀ hx₀
    have hsub : ∀ x ∈ D, ∃ n : ℕ, x = .chain h n := fun x hx ↦ by
      obtain ⟨k, m, rfl⟩ := hsub0 x hx
      obtain ⟨w, hw, h₁, h₂⟩ := hdir (.chain h n₀) hx₀ (.chain k m) hx
      obtain ⟨_, _, rfl⟩ := hsub0 w hw; rcases h₁ with ⟨rfl, _⟩; rcases h₂ with ⟨rfl, _⟩
      exact ⟨m, rfl⟩
    let S : Set ℕ := {n : ℕ | DcpoP1.chain h n ∈ D}
    have hSinf : S.Infinite := fun hfin ↦ by
      obtain ⟨nmax, hnmax, hmax⟩ := exists_max_image S id hfin ⟨n₀, hx₀⟩
      refine hnog ⟨.chain h nmax, hnmax, fun x hx ↦ ?_⟩
      obtain ⟨n, rfl⟩ := hsub x hx; exact ⟨rfl, hmax n hx⟩
    have hub : ∀ u ∈ upperBounds D, u = .top := fun u hu ↦ by
      cases u with
      | top => rfl
      | chain _ p =>
        obtain ⟨n, hn, hpn⟩ := exists_gt_of_infinite_nat hSinf p; exact absurd (hu hn).2 hpn.not_ge
      | base _ =>
        obtain ⟨m₁, _, rfl⟩ := hu hx₀; obtain ⟨n, hn, hmn⟩ := exists_gt_of_infinite_nat hSinf m₁
        obtain ⟨m₂, hm₂, heq⟩ := hu hn; have hm := (BaseB.topAt_inj.mp heq).2; omega
    exact ⟨h, hsub, hSinf, ⟨fun _ _ ↦ le_top, fun u hu ↦ (hub u hu).symm.le⟩, hub⟩

/-- Every nonempty upward-directed subset of `DcpoP1` admits a least upper bound. -/
theorem exists_isLUB_dcpoP1 {D : Set DcpoP1} (hne : D.Nonempty) (hdir : DirectedOn (· ≤ ·) D) :
    ∃ u : DcpoP1, IsLUB D u := by
  by_cases hg : ∃ g, IsGreatest D g
  · obtain ⟨g, hgt⟩ := hg; exact ⟨g, hgt.isLUB⟩
  · rcases directedOn_no_greatest_p1 hne hdir hg with
      ⟨_, m, n, _, _, _, _, hLUB⟩ | ⟨_, _, _, hLUB, _⟩
    · exact ⟨.base (BaseB.topAt m n), hLUB⟩
    · exact ⟨.top, hLUB⟩

/-- Directed-completeness instance for `DcpoP1`. -/
instance : Order.IsDirectedComplete DcpoP1 where
  exists_isLUB _ := exists_isLUB_dcpoP1

/-- A nonempty subset `D ⊆ BaseB` has least upper bound `u` in `BaseB` if and only if its
image `DcpoP1.base '' D` has least upper bound `DcpoP1.base u` in `DcpoP1`. -/
theorem base_isLUB_iff {D : Set BaseB} (hDne : D.Nonempty) {u : BaseB} :
    IsLUB (DcpoP1.base '' D) (DcpoP1.base u) ↔ IsLUB D u := by
  constructor
  · rintro ⟨hub, hleast⟩
    refine ⟨fun b hb ↦ hub ⟨b, hb, rfl⟩, fun b hb ↦ ?_⟩
    rw [← DcpoP1.base_le_base_iff]; exact hleast fun _ ⟨b', hb', hbb'⟩ ↦ hbb' ▸ hb hb'
  · rintro ⟨hub, hleast⟩
    refine ⟨fun _ ⟨b, hb, hbx⟩ ↦ hbx ▸ hub hb, fun v hv ↦ ?_⟩
    cases v with
    | top => exact le_top
    | chain _ _ =>
      obtain ⟨b₀, hb₀⟩ := hDne; exact absurd (hv ⟨b₀, hb₀, rfl⟩) (DcpoP1.not_base_le_chain _ _ _)
    | base _ => exact hleast fun b' hb' ↦ hv ⟨b', hb', rfl⟩

/-! ### 7. Dcpo `DcpoP2` -/

/-- Choice functions `χ = {g : ℕ → ℕ // ∀ n, g n ∈ E n}`. -/
abbrev Chi : Type := {g : ℕ → ℕ // ∀ n : ℕ, g n ∈ E n}

/-- The second Miao–Xi–Jia–Li–Zhao dcpo
$P_2 = (\chi \times \mathbb{N} \times \mathbb{N}) \sqcup B \sqcup \{\top_2\}$. -/
inductive DcpoP2
  /-- Chain branch `(g, n, k) ∈ χ × ℕ × ℕ`. -/
  | chain (g : Chi) (n k : ℕ)
  /-- Base poset element `b ∈ BaseB`. -/
  | base (b : BaseB)
  /-- Top element `⊤₂`. -/
  | top

namespace DcpoP2

/-- Partial order relation on `DcpoP2`. -/
protected def le : DcpoP2 → DcpoP2 → Prop
  | _, .top => True | .base b₁, .base b₂ => b₁ ≤ b₂
  | .chain g n k, .chain g' m p => g = g' ∧ k = p ∧ n ≤ m
  | .chain g n k, .base b => ∃ m ≥ n, b = BaseB.topAt (g.1 m) k | _, _ => False

/-- Partial order on `DcpoP2`. -/
instance : PartialOrder DcpoP2 where
  le := DcpoP2.le
  le_refl x := by cases x <;> simp [DcpoP2.le]
  le_trans x y z h₁ h₂ := by
    cases x <;> cases y <;> cases z <;> simp only [DcpoP2.le] at h₁ h₂ ⊢
    · rcases h₁ with ⟨rfl, rfl, h₁⟩; rcases h₂ with ⟨rfl, rfl, h₂⟩; exact ⟨rfl, rfl, h₁.trans h₂⟩
    · rcases h₁ with ⟨rfl, rfl, h₁⟩; rcases h₂ with ⟨m, hm, rfl⟩; exact ⟨m, h₁.trans hm, rfl⟩
    · rcases h₁ with ⟨m, hm, rfl⟩; exact ⟨m, hm, BaseB.topAt_le_iff.mp h₂⟩
    · exact h₁.trans h₂
  le_antisymm x y h₁ h₂ := by
    cases x <;> cases y <;> simp only [DcpoP2.le] at h₁ h₂
    · rcases h₁ with ⟨rfl, rfl, h₁⟩
      exact congrArg (fun m ↦ DcpoP2.chain _ m _) (le_antisymm h₁ h₂.2.2)
    · exact congrArg DcpoP2.base (le_antisymm h₁ h₂)
    · rfl

/-- Top element `⊤₂` instance for `DcpoP2`. -/
instance : OrderTop DcpoP2 where top := .top; le_top x := by cases x <;> trivial

@[simp] theorem top_eq : (⊤ : DcpoP2) = DcpoP2.top := rfl
@[simp, grind =] theorem base_le_base_iff (b₁ b₂ : BaseB) :
    DcpoP2.base b₁ ≤ DcpoP2.base b₂ ↔ b₁ ≤ b₂ := Iff.rfl
@[simp, grind =] theorem chain_le_chain_iff (g g' : Chi) (n k m p : ℕ) :
    DcpoP2.chain g n k ≤ DcpoP2.chain g' m p ↔ g = g' ∧ k = p ∧ n ≤ m := Iff.rfl
@[simp, grind =] theorem chain_le_base_iff (g : Chi) (n k : ℕ) (b : BaseB) :
    DcpoP2.chain g n k ≤ DcpoP2.base b ↔ ∃ m ≥ n, b = BaseB.topAt (g.1 m) k := Iff.rfl
@[simp] theorem not_base_le_chain (b : BaseB) (g : Chi) (n k : ℕ) :
    ¬ DcpoP2.base b ≤ DcpoP2.chain g n k := not_false
@[simp] theorem not_top_le_base (b : BaseB) : ¬ DcpoP2.top ≤ DcpoP2.base b := not_false
@[simp] theorem not_top_le_chain (g : Chi) (n k : ℕ) :
    ¬ DcpoP2.top ≤ DcpoP2.chain g n k := not_false

/-- Strict inequality `(g, n, k) < base (topAt (g n) k)` in `DcpoP2`. -/
theorem chain_lt_topAt (g : Chi) (n k : ℕ) :
    DcpoP2.chain g n k < DcpoP2.base (BaseB.topAt (g.1 n) k) :=
  lt_of_le_not_ge ⟨n, le_rfl, rfl⟩ (not_base_le_chain _ _ _ _)

end DcpoP2

/-- `DcpoP2` carries the least partial order extending `χ × ℕ × ℕ` and `BaseB` with
`(g, n, k) < base (topAt (g n) k)` and `u < top`. -/
theorem le_iff_of_least_p2 (u v : DcpoP2) :
    u ≤ v ↔
      ∀ (r : DcpoP2 → DcpoP2 → Prop),
        (∀ x, r x x) → (∀ x y z, r x y → r y z → r x z) →
        (∀ g n m k, n ≤ m → r (.chain g n k) (.chain g m k)) →
        (∀ b₁ b₂, b₁ ≤ b₂ → r (.base b₁) (.base b₂)) →
        (∀ g n k, r (.chain g n k) (.base (BaseB.topAt (g.1 n) k))) →
        (∀ x, r x .top) → r u v := by
  constructor
  · intro huv r hr_refl hr_trans hr_chain hr_base hr_topAt hr_top
    cases u <;> cases v
    · obtain ⟨rfl, rfl, hnm⟩ := huv; exact hr_chain _ _ _ _ hnm
    · obtain ⟨m, hnm, rfl⟩ := huv
      exact hr_trans _ (.chain _ m _) _ (hr_chain _ _ m _ hnm) (hr_topAt _ m _)
    · exact hr_top _
    · exact absurd huv (DcpoP2.not_base_le_chain _ _ _ _)
    · exact hr_base _ _ huv
    · exact hr_top _
    · exact absurd huv (DcpoP2.not_top_le_chain _ _ _)
    · exact absurd huv (DcpoP2.not_top_le_base _)
    · exact hr_refl .top
  · exact fun H ↦ H (· ≤ ·) (fun _ ↦ le_rfl) (fun _ _ _ ↦ le_trans)
      (fun _ _ _ _ hnm ↦ ⟨rfl, rfl, hnm⟩) (fun _ _ h ↦ h) (fun _ n _ ↦ ⟨n, le_rfl, rfl⟩)
      (fun _ ↦ le_top)

/-- Every nonempty directed subset `D ⊆ DcpoP2` without a greatest element either lies inside
`Set.range DcpoP2.base` with least upper bound `.base (BaseB.topAt m n)` or forms an infinite
chain `{DcpoP2.chain g n k | n ∈ S}` with least upper bound `.top`. -/
theorem directedOn_no_greatest_p2 {D : Set DcpoP2} (hne : D.Nonempty)
    (hdir : DirectedOn (· ≤ ·) D) (hnog : ¬ ∃ g, IsGreatest D g) :
    (∃ (D_B : Set BaseB) (m n : ℕ), D_B.Nonempty ∧ DirectedOn (· ≤ ·) D_B ∧
        D = DcpoP2.base '' D_B ∧ IsLUB D_B (BaseB.topAt m n) ∧
        IsLUB D (.base (BaseB.topAt m n))) ∨
      (∃ (g : Chi) (k : ℕ), (∀ x ∈ D, ∃ n : ℕ, x = .chain g n k) ∧
        {n : ℕ | DcpoP2.chain g n k ∈ D}.Infinite ∧
        IsLUB D .top ∧ ∀ u ∈ upperBounds D, u = .top) := by
  have hnot_top : DcpoP2.top ∉ D := fun htop ↦ hnog ⟨.top, htop, fun _ _ ↦ le_top⟩
  by_cases hbase : ∃ b, DcpoP2.base b ∈ D
  · left
    have hsub_base : ∀ x ∈ D, ∃ b, x = .base b := fun x hx ↦ by
      cases x with
      | base b => exact ⟨b, rfl⟩
      | top => exact absurd hx hnot_top
      | chain g n k =>
        exfalso; obtain ⟨b₀, hb₀⟩ := hbase
        obtain ⟨w, hw, hbw, hcw⟩ := hdir (.base b₀) hb₀ (.chain g n k) hx
        cases w with
        | top => exact hnot_top hw
        | chain _ _ _ => exact hbw
        | base b =>
          obtain ⟨m, _, rfl⟩ := hcw
          refine hnog ⟨.base (BaseB.topAt (g.1 m) k), hw, fun u hu ↦ ?_⟩
          obtain ⟨v, hv, hwv, huv⟩ := hdir _ hw u hu
          cases v with
          | top => exact absurd hv hnot_top
          | chain _ _ _ => exact absurd hwv (DcpoP2.not_base_le_chain _ _ _ _)
          | base _ => exact (BaseB.topAt_le_iff.mp hwv) ▸ huv
    let D_B : Set BaseB := {b : BaseB | DcpoP2.base b ∈ D}; obtain ⟨b₀, hb₀⟩ := hbase
    have hDBdir : DirectedOn (· ≤ ·) D_B := fun _ hb₁ _ hb₂ ↦ by
      obtain ⟨w, hw, h₁, h₂⟩ := hdir _ hb₁ _ hb₂; obtain ⟨bw, rfl⟩ := hsub_base w hw
      exact ⟨bw, hw, h₁, h₂⟩
    have hDBnog : ¬ ∃ g, IsGreatest D_B g := by
      rintro ⟨g, hg, hgmax⟩; refine hnog ⟨.base g, hg, fun x hx ↦ ?_⟩
      obtain ⟨b, rfl⟩ := hsub_base x hx; exact hgmax hx
    obtain ⟨m, n, _, _, hBLUB, _⟩ := directedOn_no_greatest_baseB ⟨b₀, hb₀⟩ hDBdir hDBnog
    have himg : D = DcpoP2.base '' D_B := by
      ext x; exact ⟨fun hx ↦ let ⟨b, hb⟩ := hsub_base x hx;
        ⟨b, show DcpoP2.base b ∈ D from hb ▸ hx, hb.symm⟩, fun ⟨_, hb, hbx⟩ ↦ hbx ▸ hb⟩
    refine ⟨D_B, m, n, ⟨b₀, hb₀⟩, hDBdir, himg, hBLUB, fun x hx ↦ ?_, fun u hu ↦ ?_⟩
    · obtain ⟨b, rfl⟩ := hsub_base x hx; exact hBLUB.1 hx
    · cases u with
      | top => exact le_top
      | chain _ _ _ => exact absurd (hu hb₀) (DcpoP2.not_base_le_chain _ _ _ _)
      | base _ => exact hBLUB.2 fun _ hb' ↦ hu hb'
  · right
    have hsub0 : ∀ x ∈ D, ∃ g n k, x = DcpoP2.chain g n k := fun x hx ↦ by
      cases x with
      | chain g n k => exact ⟨g, n, k, rfl⟩
      | base b => exact absurd ⟨b, hx⟩ hbase
      | top => exact absurd hx hnot_top
    obtain ⟨x₀, hx₀⟩ := hne; obtain ⟨g, n₀, k, rfl⟩ := hsub0 x₀ hx₀
    have hsub : ∀ x ∈ D, ∃ n : ℕ, x = .chain g n k := fun x hx ↦ by
      obtain ⟨g', m, p, rfl⟩ := hsub0 x hx
      obtain ⟨w, hw, h₁, h₂⟩ := hdir (.chain g n₀ k) hx₀ (.chain g' m p) hx
      obtain ⟨_, _, _, rfl⟩ := hsub0 w hw
      rcases h₁ with ⟨rfl, rfl, _⟩; rcases h₂ with ⟨rfl, rfl, _⟩; exact ⟨m, rfl⟩
    let S : Set ℕ := {n : ℕ | DcpoP2.chain g n k ∈ D}
    have hSinf : S.Infinite := fun hfin ↦ by
      obtain ⟨nmax, hnmax, hmax⟩ := exists_max_image S id hfin ⟨n₀, hx₀⟩
      refine hnog ⟨.chain g nmax k, hnmax, fun x hx ↦ ?_⟩
      obtain ⟨n, rfl⟩ := hsub x hx; exact ⟨rfl, rfl, hmax n hx⟩
    have hub : ∀ u ∈ upperBounds D, u = .top := fun u hu ↦ by
      cases u with
      | top => rfl
      | chain _ p _ =>
        obtain ⟨n, hn, hpn⟩ := exists_gt_of_infinite_nat hSinf p
        exact absurd (hu hn).2.2 hpn.not_ge
      | base _ =>
        exfalso; obtain ⟨m₁, _, rfl⟩ := hu hx₀
        obtain ⟨n, hn, hmn⟩ := exists_gt_of_infinite_nat hSinf m₁
        obtain ⟨m₂, hm₂, heq⟩ := hu hn; have hgm := (BaseB.topAt_inj.mp heq).1
        exact Set.disjoint_left.mp (disjoint_E (by omega)) (g.2 m₁) (hgm ▸ g.2 m₂)
    exact ⟨g, k, hsub, hSinf, ⟨fun _ _ ↦ le_top, fun u hu ↦ (hub u hu).symm.le⟩, hub⟩

/-- Every nonempty upward-directed subset of `DcpoP2` admits a least upper bound. -/
theorem exists_isLUB_dcpoP2 {D : Set DcpoP2} (hne : D.Nonempty) (hdir : DirectedOn (· ≤ ·) D) :
    ∃ u : DcpoP2, IsLUB D u := by
  by_cases hg : ∃ g, IsGreatest D g
  · obtain ⟨g, hgt⟩ := hg; exact ⟨g, hgt.isLUB⟩
  · rcases directedOn_no_greatest_p2 hne hdir hg with
      ⟨_, m, n, _, _, _, _, hLUB⟩ | ⟨_, _, _, _, hLUB, _⟩
    · exact ⟨.base (BaseB.topAt m n), hLUB⟩
    · exact ⟨.top, hLUB⟩

/-- Directed-completeness instance for `DcpoP2`. -/
instance : Order.IsDirectedComplete DcpoP2 where
  exists_isLUB _ := exists_isLUB_dcpoP2

/-- A nonempty subset `D ⊆ BaseB` has least upper bound `u` in `BaseB` if and only if its
image `DcpoP2.base '' D` has least upper bound `DcpoP2.base u` in `DcpoP2`. -/
theorem base_isLUB_iff_p2 {D : Set BaseB} (hDne : D.Nonempty) {u : BaseB} :
    IsLUB (DcpoP2.base '' D) (DcpoP2.base u) ↔ IsLUB D u := by
  constructor
  · rintro ⟨hub, hleast⟩
    refine ⟨fun b hb ↦ hub ⟨b, hb, rfl⟩, fun b hb ↦ ?_⟩
    rw [← DcpoP2.base_le_base_iff]; exact hleast fun _ ⟨b', hb', hbb'⟩ ↦ hbb' ▸ hb hb'
  · rintro ⟨hub, hleast⟩
    refine ⟨fun _ ⟨b, hb, hbx⟩ ↦ hbx ▸ hub hb, fun v hv ↦ ?_⟩
    cases v with
    | top => exact le_top
    | chain _ _ _ =>
      obtain ⟨b₀, hb₀⟩ := hDne; exact absurd (hv ⟨b₀, hb₀, rfl⟩) (DcpoP2.not_base_le_chain _ _ _ _)
    | base _ => exact hleast fun b' hb' ↦ hv ⟨b', hb', rfl⟩

end Papers.arxiv_2609_39246

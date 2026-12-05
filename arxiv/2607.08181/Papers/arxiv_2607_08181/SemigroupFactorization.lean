module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabian Lehr, Florian Bruse, "Finite
   Convergence of the Modal Mu-Calculus on Almost-Periodic Words", arXiv:2607.08181,
   https://arxiv.org/abs/2607.08181. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.OmegaSequence.Defs
public import Cslib.Foundations.Data.OmegaSequence.Init
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Basic.Finite.Defs
public import Papers.arxiv_2607_08181.Words

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Infix
import Papers.arxiv_2607_08181.TrivialAutomata

/-!
# Uniform Bounded-Idempotent Semigroup Factorizations on Almost-Periodic Words

Proves the uniform bounded-idempotent factorization theorem for finite semigroup morphisms on
almost-periodic words, using the finite 3-clique Ramsey lemma (`exists_ramsey_triangle`),
non-recurrent factor cutoffs (`exists_cutoff_factors_infFactors`), Green's minimal-ideal group
structure in finite semigroups, and DFA-run preservation (`dfaRun_isAlmostPeriodic`).

## Main results

* `exists_bounded_idempotent_factorization`: for any finite semigroup `S`, semigroup morphism
  `h : List α → S` on nonempty words, and almost-periodic word `w : Cslib.ωSequence α`, there
  exist an idempotent `f : S` (`f * f = f`), a uniform gap bound `L : ℕ`, and a strictly
  increasing sequence `q : ℕ → ℕ` with `q (m + 1) - q m ≤ L` and
  `h (w.extract (q m) (q (m + 1))) = f` for all `m : ℕ`.
-/

public section

namespace Papers.arxiv_2607_08181

open Cslib Cslib.ωSequence

universe u v

variable {α : Type u} {S : Type v}

/-! ### Finite Monoid Two-Sided Inverse Lemma -/

/-- Two-sided principal ideal `S¹ s S¹` in a semigroup `S`. -/
private def idealPred [Semigroup S] (s x : S) : Prop :=
  x = s ∨ (∃ a : S, a * s = x) ∨ (∃ b : S, s * b = x) ∨ (∃ a b : S, a * s * b = x)

private lemma idealPred_refl [Semigroup S] (s : S) : idealPred s s :=
  Or.inl rfl

private lemma idealPred_trans [Semigroup S] {x y z : S}
    (hxy : idealPred x y) (hyz : idealPred y z) : idealPred x z := by
  rcases hxy with rfl | ⟨a₁, rfl⟩ | ⟨b₁, rfl⟩ | ⟨a₁, b₁, rfl⟩ <;>
  rcases hyz with rfl | ⟨a₂, rfl⟩ | ⟨b₂, rfl⟩ | ⟨a₂, b₂, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨a₂, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨b₂, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨a₂, b₂, rfl⟩))
  · exact Or.inr (Or.inl ⟨a₁, rfl⟩)
  · exact Or.inr (Or.inl ⟨a₂ * a₁, by rw [mul_assoc]⟩)
  · exact Or.inr (Or.inr (Or.inr ⟨a₁, b₂, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨a₂ * a₁, b₂, by simp only [mul_assoc]⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨b₁, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨a₂, b₁, by simp only [mul_assoc]⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨b₁ * b₂, by simp only [mul_assoc]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨a₂, b₁ * b₂, by simp only [mul_assoc]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨a₁, b₁, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨a₂ * a₁, b₁, by simp only [mul_assoc]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨a₁, b₁ * b₂, by simp only [mul_assoc]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨a₂ * a₁, b₁ * b₂, by simp only [mul_assoc]⟩))

/-- In the finite local monoid `e S e` around an idempotent `e`, any element `x ∈ e S e` with
`e ∈ S¹ x S¹` has a two-sided inverse in `e S e`. -/
private lemma exists_local_inv_of_ideal [Finite S] [Semigroup S] {e x : S}
    (he : e * e = e) (hl : e * x = x) (hr : x * e = x) (hid : idealPred x e) :
    ∃ y : S, e * y = y ∧ y * e = y ∧ x * y = e ∧ y * x = e := by
  let Me := {z : S // e * z = z ∧ z * e = z}
  have hMe_fin : Finite Me := inferInstance
  have hmul_Me : ∀ a b : Me, e * (a.1 * b.1) = a.1 * b.1 ∧ (a.1 * b.1) * e = a.1 * b.1 :=
    fun a b ↦ ⟨by rw [← mul_assoc, a.2.1], by rw [mul_assoc, b.2.2]⟩
  let mkMe : (a b : Me) → Me := fun a b ↦ ⟨a.1 * b.1, hmul_Me a b⟩
  let eM : Me := ⟨e, he, he⟩
  let xM : Me := ⟨x, hl, hr⟩
  have hright_inv_of_left : ∀ a b : Me, mkMe a b = eM → mkMe b a = eM := by
    intro a b hab
    have hsurj : Function.Surjective (fun z : Me ↦ mkMe a z) := by
      intro z
      refine ⟨mkMe b z, Subtype.ext ?_⟩
      change a.1 * (b.1 * z.1) = z.1
      have h1 : a.1 * b.1 = e := congrArg Subtype.val hab
      rw [← mul_assoc, h1, z.2.1]
    have hinj : Function.Injective (fun z : Me ↦ mkMe a z) :=
      Finite.injective_iff_surjective.mpr hsurj
    apply hinj
    apply Subtype.ext
    change a.1 * (b.1 * a.1) = a.1 * e
    have h1 : a.1 * b.1 = e := congrArg Subtype.val hab
    rw [← mul_assoc, h1, a.2.1, a.2.2]
  have huv : ∃ u v : Me, mkMe (mkMe u xM) v = eM := by
    rcases hid with rfl | ⟨a, ha⟩ | ⟨b, hb⟩ | ⟨a, b, hab⟩
    · exact ⟨eM, eM, Subtype.ext (by change e * e * e = e; rw [he, he])⟩
    · refine ⟨⟨e * a * e, by rw [← mul_assoc, ← mul_assoc, he], by rw [mul_assoc, he]⟩, eM,
        Subtype.ext ?_⟩
      change e * a * e * x * e = e
      rw [mul_assoc (e * a) e x, hl, mul_assoc e a x, ha, he, he]
    · refine ⟨eM, ⟨e * b * e, by rw [← mul_assoc, ← mul_assoc, he], by rw [mul_assoc, he]⟩,
        Subtype.ext ?_⟩
      change e * x * (e * b * e) = e
      rw [hl, ← mul_assoc x (e * b) e, ← mul_assoc x e b, hr, hb, he]
    · refine ⟨⟨e * a * e, by rw [← mul_assoc, ← mul_assoc, he], by rw [mul_assoc, he]⟩,
        ⟨e * b * e, by rw [← mul_assoc, ← mul_assoc, he], by rw [mul_assoc, he]⟩,
        Subtype.ext ?_⟩
      change e * a * e * x * (e * b * e) = e
      calc e * a * e * x * (e * b * e)
          = (e * a) * (e * x) * ((e * b) * e) := by simp only [mul_assoc]
        _ = e * (a * x) * (e * b * e) := by rw [hl]; simp only [mul_assoc]
        _ = e * (a * (x * e)) * b * e := by simp only [mul_assoc]
        _ = e * (a * x * b) * e := by rw [hr]; simp only [mul_assoc]
        _ = e * e * e := by rw [hab]
        _ = e := by rw [he, he]
  obtain ⟨u, v, huv⟩ := huv
  have huv' : mkMe u (mkMe xM v) = eM := Subtype.ext (by
    have h := congrArg Subtype.val huv
    change u.1 * x * v.1 = e at h
    change u.1 * (x * v.1) = e
    rwa [← mul_assoc])
  have hxu : mkMe (mkMe xM v) u = eM := hright_inv_of_left u (mkMe xM v) huv'
  have hxy : mkMe xM (mkMe v u) = eM := Subtype.ext (by
    have h := congrArg Subtype.val hxu
    change x * v.1 * u.1 = e at h
    change x * (v.1 * u.1) = e
    rwa [← mul_assoc])
  have hyx : mkMe (mkMe v u) xM = eM := hright_inv_of_left xM (mkMe v u) hxy
  exact ⟨(mkMe v u).1, (mkMe v u).2.1, (mkMe v u).2.2,
    congrArg Subtype.val hxy, congrArg Subtype.val hyx⟩

/-- Elements of the local group of units inside `e S e`. -/
private def LocalGroup [Semigroup S] (e : S) : Type v :=
  {x : S // e * x = x ∧ x * e = x ∧ ∃ y : S, e * y = y ∧ y * e = y ∧ x * y = e ∧ y * x = e}

private lemma localGroup_mul_mem [Semigroup S] {e : S} (_he : e * e = e)
    (g₁ g₂ : LocalGroup e) :
    e * (g₁.1 * g₂.1) = g₁.1 * g₂.1 ∧ (g₁.1 * g₂.1) * e = g₁.1 * g₂.1 ∧
    ∃ y : S, e * y = y ∧ y * e = y ∧ (g₁.1 * g₂.1) * y = e ∧ y * (g₁.1 * g₂.1) = e := by
  obtain ⟨hl1, hr1, y₁, hly1, hry1, h1r, h1l⟩ := g₁.2
  obtain ⟨hl2, hr2, y₂, hly2, hry2, h2r, h2l⟩ := g₂.2
  refine ⟨by rw [← mul_assoc, hl1], by rw [mul_assoc, hr2], y₂ * y₁,
    by rw [← mul_assoc, hly2], by rw [mul_assoc, hry1], ?_, ?_⟩
  · calc g₁.1 * g₂.1 * (y₂ * y₁) = g₁.1 * (g₂.1 * y₂) * y₁ := by simp only [mul_assoc]
      _ = g₁.1 * e * y₁ := by rw [h2r]
      _ = g₁.1 * y₁ := by rw [hr1]
      _ = e := h1r
  · calc y₂ * y₁ * (g₁.1 * g₂.1) = y₂ * (y₁ * g₁.1) * g₂.1 := by simp only [mul_assoc]
      _ = y₂ * e * g₂.1 := by rw [h1l]
      _ = y₂ * g₂.1 := by rw [hry2]
      _ = e := h2l

private def localGroupMul [Semigroup S] {e : S} (he : e * e = e)
    (g₁ g₂ : LocalGroup e) : LocalGroup e :=
  ⟨g₁.1 * g₂.1, localGroup_mul_mem he g₁ g₂⟩

private def localGroupOne [Semigroup S] {e : S} (he : e * e = e) : LocalGroup e :=
  ⟨e, he, he, e, he, he, he, he⟩

private noncomputable def localGroupInv [Semigroup S] {e : S} (g : LocalGroup e) : LocalGroup e :=
  let y := Classical.choose g.2.2.2
  have hy := Classical.choose_spec g.2.2.2
  ⟨y, hy.1, hy.2.1, g.1, g.2.1, g.2.2.1, hy.2.2.2, hy.2.2.1⟩

private lemma localGroup_mul_left_cancel [Semigroup S] {e : S} (he : e * e = e)
    {a b c : LocalGroup e} (h : localGroupMul he a b = localGroupMul he a c) : b = c := by
  apply Subtype.ext
  have hv : a.1 * b.1 = a.1 * c.1 := congrArg Subtype.val h
  obtain ⟨_, _, y, _, _, _, hya⟩ := a.2
  calc b.1 = e * b.1 := b.2.1.symm
    _ = (y * a.1) * b.1 := by rw [hya]
    _ = y * (a.1 * b.1) := by rw [mul_assoc]
    _ = y * (a.1 * c.1) := by rw [hv]
    _ = (y * a.1) * c.1 := by rw [← mul_assoc]
    _ = e * c.1 := by rw [hya]
    _ = c.1 := c.2.1

/-! ### Greedy Block-Parsing DFA State and Helper Lemmas -/

/-- State of the finite DFA that greedily parses non-overlapping `v`-blocks and accumulates
their images in the local group `LocalGroup e`. -/
private structure BlockDfaState (S : Type v) [Semigroup S] (e : S) (m : ℕ) where
  matched : Fin m
  curS : Option S
  prodG : LocalGroup e
  seenFirst : Bool
  justFinished : Bool

private lemma finite_blockDfaState [Finite S] [Semigroup S] (e : S) (m : ℕ) :
    Finite (BlockDfaState S e m) := by
  classical
  have : Fintype S := Fintype.ofFinite S
  have : Finite (LocalGroup e) := Subtype.finite
  have : Fintype (LocalGroup e) := Fintype.ofFinite (LocalGroup e)
  refine Finite.of_equiv (Fin m × Option S × LocalGroup e × Bool × Bool)
    { toFun := fun t ↦ ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2⟩
      invFun := fun s ↦ (s.matched, s.curS, s.prodG, s.seenFirst, s.justFinished)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private lemma finite_fin_prod {α : Type u} {β : Type v} [Finite α] [Finite β] (n : ℕ) :
    Finite (Fin n → α × β) := by
  have : Fintype α := Fintype.ofFinite α
  have : Fintype β := Fintype.ofFinite β
  exact Finite.of_fintype (Fin n → α × β)

/-- Helper lemma: extracting `w.extract a c` splits cleanly at `b` when `a ≤ b ≤ c`. -/
private lemma extract_split_eq {w : ωSequence α} {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    w.extract a b ++ w.extract b c = w.extract a c :=
  ωSequence.append_extract_extract hab hbc

/-- Evaluating a semigroup morphism on a nonempty finite word by folding letters. -/
private lemma h_extract_append [Semigroup S] (h : List α → S)
    (hh : ∀ u v : List α, u ≠ [] → v ≠ [] → h (u ++ v) = h u * h v)
    {w : ωSequence α} {a b c : ℕ} (hab : a < b) (hbc : b < c) :
    h (w.extract a c) = h (w.extract a b) * h (w.extract b c) := by
  rw [← extract_split_eq (le_of_lt hab) (le_of_lt hbc)]
  apply hh
  · intro heq; have := ωSequence.extract_eq_nil_iff.mp heq; omega
  · intro heq; have := ωSequence.extract_eq_nil_iff.mp heq; omega

/-- Fold evaluation of `h` on a nonempty suffix of `w`. -/
private def foldS [Semigroup S] (h : List α → S) (cur : Option S) (a : α) : S :=
  match cur with
  | none => h [a]
  | some s => s * h [a]

private lemma foldS_extract [Semigroup S] (h : List α → S)
    (hh : ∀ u v : List α, u ≠ [] → v ≠ [] → h (u ++ v) = h u * h v)
    (w : ωSequence α) (t : ℕ) :
    ∀ d : ℕ, 0 < d →
      (Nat.rec (none : Option S) (fun k acc ↦ some (foldS h acc (w (t + k)))) d) =
        some (h (w.extract t (t + d))) := by
  intro d hd
  induction d with
  | zero => omega
  | succ d ih =>
    cases d with
    | zero =>
      change some (h [w (t + 0)]) = some (h (w.extract t (t + 1)))
      rw [Nat.add_zero]
      have hsing : [w t] = w.extract t (t + 1) := by
        refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
        have hi0 : i = 0 := by simp at hi; omega
        subst hi0
        rw [ωSequence.get_extract (by omega), Nat.add_zero]
        rfl
      rw [hsing]
    | succ d' =>
      have ih' := ih (Nat.succ_pos d')
      change some (foldS h
        (Nat.rec none (fun k acc ↦ some (foldS h acc (w (t + k)))) (d' + 1))
        (w (t + (d' + 1)))) = _
      rw [ih']
      simp only [foldS]
      congr 1
      have hcat : w.extract t (t + (d' + 1)) ++ [w (t + (d' + 1))] =
          w.extract t (t + (d' + 2)) := by
        have hsing : [w (t + (d' + 1))] = w.extract (t + (d' + 1)) (t + (d' + 2)) := by
          refine List.ext_getElem (by simp; omega) fun i hi _ ↦ ?_
          have hi0 : i = 0 := by simp at hi; omega
          subst hi0
          rw [ωSequence.get_extract (by omega), Nat.add_zero]
          rfl
        rw [hsing]
        exact extract_split_eq (by omega) (by omega)
      rw [← hcat]
      exact (hh _ _ (fun heq ↦ by have := ωSequence.extract_eq_nil_iff.mp heq; omega)
        (List.cons_ne_nil _ _)).symm

/-- **Uniform Bounded-Idempotent Factorization Theorem**: for any finite semigroup `S`,
semigroup morphism `h : List α → S` on nonempty words, and almost-periodic word `w` over a
finite alphabet `α`, there exist an idempotent `f : S` (`f * f = f`), a uniform gap bound
`L : ℕ`, and a strictly increasing sequence `q : ℕ → ℕ` such that `q (m + 1) - q m ≤ L` and
`h (w.extract (q m) (q (m + 1))) = f` for all `m : ℕ`. -/
theorem exists_bounded_idempotent_factorization [Finite α] [Finite S] [Semigroup S]
    {w : ωSequence α} (hw : IsAlmostPeriodic w)
    (h : List α → S) (hh : ∀ u v : List α, u ≠ [] → v ≠ [] → h (u ++ v) = h u * h v) :
    ∃ (f : S) (L : ℕ) (q : ℕ → ℕ),
      f * f = f ∧
      (∀ m : ℕ, q m < q (m + 1)) ∧
      (∀ m : ℕ, q (m + 1) - q m ≤ L) ∧
      (∀ m : ℕ, h (w.extract (q m) (q (m + 1))) = f) := by
  classical
  have : Fintype S := Fintype.ofFinite S
  -- Step 1: Minimal ideal element `m₀ ∈ T = {h u | u ∈ infFactors w, u ≠ []}`.
  let T : Finset S := Finset.univ.filter fun s ↦ ∃ u ∈ infFactors w, u ≠ [] ∧ h u = s
  have hT_nonempty : T.Nonempty := by
    obtain ⟨u, hu_inf, hu_len⟩ := exists_infFactor_of_length w 1
    refine ⟨h u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hu_inf, ?_, rfl⟩⟩
    intro heq; rw [heq] at hu_len; simp at hu_len
  let idealCard : S → ℕ := fun s ↦ (Finset.univ.filter fun x ↦ idealPred s x).card
  obtain ⟨m₀, hm₀T, hm₀_min⟩ := Finset.exists_min_image T idealCard hT_nonempty
  obtain ⟨v₀, hv₀_inf, hv₀_ne, hv₀_h⟩ := (Finset.mem_filter.mp hm₀T).2
  have hv₀_pos : 0 < v₀.length := List.length_pos_iff.mpr hv₀_ne
  obtain ⟨K₀, hK₀⟩ := isUniformlyRecurrentFactor_iff.mp
    (isAlmostPeriodic_iff_infFactors.mp hw v₀ hv₀_inf)
  -- Step 2: Ramsey triangle of `v₀`-aligned occurrences produces minimal idempotent `e = h v`.
  obtain ⟨M, hRamsey⟩ := exists_ramsey_triangle S
  let bound₀ := M * (K₀ + v₀.length)
  obtain ⟨N₁, hN₁⟩ := exists_cutoff_factors_infFactors w bound₀
  have hnext_v₀ : ∀ pos : ℕ, ∃ p : ℕ, pos ≤ p ∧ p + v₀.length ≤ pos + K₀ ∧
      w.extract p (p + v₀.length) = v₀ := by
    intro pos
    obtain ⟨p, hp1, hp2, hpeq⟩ :=
      exists_extract_of_infix_extract (Nat.le_add_right pos K₀) (hK₀ pos)
    exact ⟨p, hp1, hp2, hpeq⟩
  choose nextV₀ hnextV₀_ge hnextV₀_le hnextV₀_eq using hnext_v₀
  let pSeq : ℕ → ℕ := fun n ↦ Nat.rec (nextV₀ N₁) (fun _ cur ↦ nextV₀ (cur + v₀.length)) n
  have hpSeq_eq : ∀ n : ℕ, w.extract (pSeq n) (pSeq n + v₀.length) = v₀ := by
    intro n
    cases n with
    | zero => exact hnextV₀_eq N₁
    | succ k => exact hnextV₀_eq (pSeq k + v₀.length)
  have hpSeq_step : ∀ n : ℕ, pSeq n + v₀.length ≤ pSeq (n + 1) ∧
      pSeq (n + 1) ≤ pSeq n + v₀.length + K₀ := by
    intro n
    have hsucc : pSeq (n + 1) = nextV₀ (pSeq n + v₀.length) := rfl
    rw [hsucc]
    exact ⟨hnextV₀_ge _, by have := hnextV₀_le (pSeq n + v₀.length); omega⟩
  have hpSeq_mono : ∀ {i j : ℕ}, i < j → pSeq i + v₀.length ≤ pSeq j := by
    intro i j hij
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases hij' : i = j
      · subst hij'; exact (hpSeq_step i).1
      · have h1 := ih (by omega)
        have h2 := (hpSeq_step j).1
        omega
  have hpSeq_le : ∀ n : ℕ, pSeq n ≤ pSeq 0 + n * (K₀ + v₀.length) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := (hpSeq_step n).2
      rw [Nat.add_mul, Nat.one_mul]
      omega
  have hpSeq_ge_N1 : ∀ n : ℕ, N₁ ≤ pSeq n := by
    intro n
    induction n with
    | zero => exact hnextV₀_ge N₁
    | succ n ih => have := (hpSeq_step n).1; omega
  let color : ℕ → ℕ → S := fun i j ↦ h (w.extract (pSeq i) (pSeq j))
  obtain ⟨a, b, c, hab, hbc, hcM, hcab_bc, hcab_ac⟩ := hRamsey color
  let e : S := color a b
  have hcab : color a b = e := rfl
  have hcbc : color b c = e := hcab_bc.symm
  have hcac : color a c = e := hcab_ac.symm
  have he_idem : e * e = e := by
    have hpa : pSeq a < pSeq b := by have := hpSeq_mono hab; omega
    have hpb : pSeq b < pSeq c := by have := hpSeq_mono hbc; omega
    have hmul := h_extract_append (w := w) h hh hpa hpb
    change color a c = color a b * color b c at hmul
    rw [hcac, hcab, hcbc] at hmul
    exact hmul.symm
  let v : List α := w.extract (pSeq a) (pSeq b)
  have hv_len : v.length = pSeq b - pSeq a := by simp [v]
  have hv_pos : 0 < v.length := by
    have := hpSeq_mono hab
    rw [hv_len]; omega
  have hv_ne : v ≠ [] := List.ne_nil_of_length_pos hv_pos
  have hv_h : h v = e := hcab
  have hv_inf : v ∈ infFactors w := by
    have hlen_le : v.length ≤ bound₀ := by
      have h1 := hpSeq_le b
      have h2 : pSeq 0 ≤ pSeq a := by
        by_cases ha0 : a = 0
        · rw [ha0]
        · have := hpSeq_mono (Nat.pos_of_ne_zero ha0); omega
      have hblt : b ≤ M := by omega
      have hmul_le : b * (K₀ + v₀.length) ≤ M * (K₀ + v₀.length) :=
        Nat.mul_le_mul_right _ hblt
      rw [hv_len]
      change pSeq b - pSeq a ≤ M * (K₀ + v₀.length)
      omega
    have hv_fac : v ∈ factors (w.drop N₁) := by
      refine mem_factors_iff.mpr ⟨pSeq a - N₁, ?_⟩
      rw [ωSequence.extract_drop, hv_len]
      have hge := hpSeq_ge_N1 a
      have hlt : pSeq a ≤ pSeq b := by have := hpSeq_mono hab; omega
      congr 1 <;> omega
    exact hN₁ v hlen_le hv_fac
  have he_T : e ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hv_inf, hv_ne, hv_h⟩
  have he_ideal_m₀ : idealPred m₀ e := by
    have hpb : pSeq a + v₀.length ≤ pSeq b := hpSeq_mono hab
    rcases eq_or_lt_of_le hpb with heq | hlt
    · have hveq : v = v₀ := by
        change w.extract (pSeq a) (pSeq b) = v₀
        rw [← heq]; exact hpSeq_eq a
      rw [← hv_h, hveq, hv₀_h]
      exact idealPred_refl m₀
    · have hmul := h_extract_append (w := w) h hh (by omega : pSeq a < pSeq a + v₀.length) hlt
      rw [hpSeq_eq a, hv₀_h] at hmul
      exact Or.inr (Or.inr (Or.inl ⟨h (w.extract (pSeq a + v₀.length) (pSeq b)),
        hmul.symm.trans hv_h⟩))
  have hideal_min : ∀ x ∈ T, idealPred e x → idealPred x e := by
    intro x hxT hex
    have hsub : (Finset.univ.filter fun z ↦ idealPred x z) ⊆
        (Finset.univ.filter fun z ↦ idealPred m₀ z) := by
      intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact idealPred_trans he_ideal_m₀ (idealPred_trans hex hz)
    have hcard_le : idealCard x ≤ idealCard m₀ := Finset.card_le_card hsub
    have hcard_ge : idealCard m₀ ≤ idealCard x := hm₀_min x hxT
    have heq_set : (Finset.univ.filter fun z ↦ idealPred x z) =
        (Finset.univ.filter fun z ↦ idealPred m₀ z) :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    have he_mem : e ∈ Finset.univ.filter fun z ↦ idealPred m₀ z :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, he_ideal_m₀⟩
    rw [← heq_set] at he_mem
    exact (Finset.mem_filter.mp he_mem).2
  -- Step 3: Cutoff `N₀` and greedy `v`-block DFA on `w' = w.drop N₀`.
  obtain ⟨K, hK⟩ := isUniformlyRecurrentFactor_iff.mp
    (isAlmostPeriodic_iff_infFactors.mp hw v hv_inf)
  have hK_ge : v.length ≤ K := by
    simpa using List.IsInfix.length_le (hK 0)
  obtain ⟨N₀, hN₀⟩ := exists_cutoff_factors_infFactors w (K + v.length)
  let w' : ωSequence α := w.drop N₀
  have hw'_ap : IsAlmostPeriodic w' := isAlmostPeriodic_drop hw N₀
  let oneG : LocalGroup e := localGroupOne he_idem
  let δ : BlockDfaState S e v.length → α → BlockDfaState S e v.length := fun st a ↦
    let s' := foldS h st.curS a
    let nxt := kmpStep v ⟨st.matched.1, Nat.lt_succ_of_lt st.matched.2⟩ a
    if hlt : nxt.1 < v.length then
      ⟨⟨nxt.1, hlt⟩, some s', st.prodG, st.seenFirst, false⟩
    else
      if st.seenFirst then
        if hg : ∃ y : S, e * y = y ∧ y * e = y ∧ (e * s') * y = e ∧ y * (e * s') = e then
          if hse : (e * s') * e = e * s' then
            let g : LocalGroup e := ⟨e * s', by rw [← mul_assoc, he_idem], hse, hg⟩
            ⟨⟨0, hv_pos⟩, none, localGroupMul he_idem st.prodG g, true, true⟩
          else
            ⟨⟨0, hv_pos⟩, none, st.prodG, true, false⟩
        else
          ⟨⟨0, hv_pos⟩, none, st.prodG, true, false⟩
      else
        ⟨⟨0, hv_pos⟩, none, oneG, true, false⟩
  let d₀ : BlockDfaState S e v.length := ⟨⟨0, hv_pos⟩, none, oneG, false, false⟩
  let ρ : ωSequence (BlockDfaState S e v.length) := dfaRun δ d₀ w'
  -- Step 4: Block behavior lemma for `ρ` starting from any reset position `t`.
  have hblock : ∀ (t : ℕ) (P : LocalGroup e) (sf jf : Bool),
      ρ t = ⟨⟨0, hv_pos⟩, none, P, sf, jf⟩ →
      (sf = true → t ≥ v.length ∧ w'.extract (t - v.length) t = v) →
      ∃ d : ℕ, v.length ≤ d ∧ d ≤ K ∧
        w'.extract (t + d - v.length) (t + d) = v ∧
        (∀ r, 0 < r → r < d → (ρ (t + r)).justFinished = false) ∧
        (sf = false → ρ (t + d) = ⟨⟨0, hv_pos⟩, none, oneG, true, false⟩) ∧
        (sf = true → ∃ g : LocalGroup e,
          g.1 = e * h (w'.extract t (t + d)) ∧
          h (w'.extract t (t + d)) * e = h (w'.extract t (t + d)) ∧
          ρ (t + d) = ⟨⟨0, hv_pos⟩, none, localGroupMul he_idem P g, true, true⟩) := by
    intro t P sf jf hρt hsf_pre
    have hinf_t : v <:+: (w'.drop t).take K := by
      rw [← ωSequence.extract_eq_take, ωSequence.extract_drop, Nat.add_zero,
        ωSequence.extract_drop, ← Nat.add_assoc]
      exact hK (N₀ + t)
    obtain ⟨d, hvd, hdK, hkmp_lt, hkmp_end, hextr_v⟩ := kmpTrA_stopsAt_of_infix hinf_t
    have hd_pos : 0 < d := lt_of_lt_of_le hv_pos hvd
    have hextr_v' : w'.extract (t + d - v.length) (t + d) = v := by
      rw [ωSequence.extract_drop] at hextr_v
      have h1 : t + (d - v.length) = t + d - v.length := by omega
      rwa [h1] at hextr_v
    let curRec : ℕ → Option S :=
      fun r ↦ Nat.rec none (fun k acc ↦ some (foldS h acc (w' (t + k)))) r
    have hρ_pre : ∀ r (hr : r < d),
        ρ (t + r) = ⟨⟨((kmpTrA v).stateAt (kmpTrA v).init (w'.drop t) r).1, hkmp_lt r hr⟩,
          curRec r, P, sf, if r = 0 then jf else false⟩ := by
      intro r
      induction r with
      | zero =>
        intro _
        simpa [curRec] using hρt
      | succ r ih =>
        intro hr1
        have hr : r < d := Nat.lt_of_succ_lt hr1
        have ih' := ih hr
        have hstep_ρ : ρ (t + (r + 1)) = δ (ρ (t + r)) (w' (t + r)) := by
          rw [← Nat.add_assoc]; exact dfaRun_succ δ d₀ w' (t + r)
        rw [hstep_ρ, ih']
        have hkmp_eq : kmpStep v
            ⟨((kmpTrA v).stateAt (kmpTrA v).init (w'.drop t) r).1,
              Nat.lt_succ_of_lt (hkmp_lt r hr)⟩ (w' (t + r)) =
            (kmpTrA v).stateAt (kmpTrA v).init (w'.drop t) (r + 1) := by
          conv_rhs => rw [TrivialAutomaton.stateAt_succ, kmpTrA_step, ωSequence.get_drop]
        have hlt_next : (kmpStep v
            ⟨((kmpTrA v).stateAt (kmpTrA v).init (w'.drop t) r).1,
              Nat.lt_succ_of_lt (hkmp_lt r hr)⟩ (w' (t + r))).1 < v.length := by
          rw [hkmp_eq]; exact hkmp_lt (r + 1) hr1
        dsimp only [δ]
        simp only [hlt_next, ↓reduceDIte, Nat.succ_ne_zero, ↓reduceIte]
        congr 1
        exact Fin.ext (congrArg (Fin.val (n := v.length + 1)) hkmp_eq)
    have hρ_end_step : ρ (t + d) = δ (ρ (t + (d - 1))) (w' (t + (d - 1))) := by
      have hd1 : t + d = (t + (d - 1)) + 1 := by omega
      rw [hd1]; exact dfaRun_succ δ d₀ w' (t + (d - 1))
    have hpre_last := hρ_pre (d - 1) (by omega)
    have hkmp_last : kmpStep v
        ⟨((kmpTrA v).stateAt (kmpTrA v).init (w'.drop t) (d - 1)).1,
          Nat.lt_succ_of_lt (hkmp_lt (d - 1) (by omega))⟩ (w' (t + (d - 1))) =
        (kmpTrA v).stateAt (kmpTrA v).init (w'.drop t) d := by
      have hd1 : d = (d - 1) + 1 := by omega
      conv_rhs => rw [hd1, TrivialAutomaton.stateAt_succ, kmpTrA_step, ωSequence.get_drop]
    have hnot_lt_end : ¬ (kmpStep v
        ⟨((kmpTrA v).stateAt (kmpTrA v).init (w'.drop t) (d - 1)).1,
          Nat.lt_succ_of_lt (hkmp_lt (d - 1) (by omega))⟩ (w' (t + (d - 1)))).1 < v.length := by
      rw [hkmp_last, hkmp_end]; exact lt_irrefl _
    have hs'_eq : foldS h (curRec (d - 1)) (w' (t + (d - 1))) = h (w'.extract t (t + d)) := by
      have hcur : curRec d = some (h (w'.extract t (t + d))) := foldS_extract h hh w' t d hd_pos
      have hcur_step : curRec d = some (foldS h (curRec (d - 1)) (w' (t + (d - 1)))) := by
        have hd1 : d = (d - 1) + 1 := by omega
        conv_lhs => rw [hd1]
      exact Option.some.inj (hcur_step.symm.trans hcur)
    refine ⟨d, hvd, hdK, hextr_v', fun r hr0 hrd ↦ ?_, fun hsf0 ↦ ?_, fun hsf1 ↦ ?_⟩
    · rw [hρ_pre r hrd]
      simp [Nat.ne_of_gt hr0]
    · rw [hρ_end_step, hpre_last]
      dsimp only [δ]
      simp only [hnot_lt_end, ↓reduceDIte, hsf0, Bool.false_eq_true, ↓reduceIte]
    · obtain ⟨ht_ge, hprev_v⟩ := hsf_pre hsf1
      have hmul_e : h (w'.extract t (t + d)) * e = h (w'.extract t (t + d)) := by
        by_cases hdeq : d = v.length
        · have hb_eq : w'.extract t (t + d) = v := by
            have hsub : t + d - v.length = t := by omega
            rwa [hsub] at hextr_v'
          rw [hb_eq, hv_h, he_idem]
        · have hlt_v : t < t + d - v.length := by omega
          have hlt_end : t + d - v.length < t + d := by omega
          rw [h_extract_append h hh hlt_v hlt_end, hextr_v', hv_h, mul_assoc, he_idem]
      have heb_T : e * h (w'.extract t (t + d)) ∈ T := by
        have hcat : v ++ w'.extract t (t + d) = w'.extract (t - v.length) (t + d) := by
          conv_lhs => rw [← hprev_v]
          exact extract_split_eq (by omega) (by omega)
        have hlen_vb : (v ++ w'.extract t (t + d)).length ≤ K + v.length := by
          simp only [List.length_append, ωSequence.length_extract]; omega
        have hvb_fac : v ++ w'.extract t (t + d) ∈ factors (w.drop N₀) := by
          rw [hcat]; exact extract_mem_factors w' (t - v.length) (t + d)
        have hvb_inf : v ++ w'.extract t (t + d) ∈ infFactors w := hN₀ _ hlen_vb hvb_fac
        have hvb_ne : v ++ w'.extract t (t + d) ≠ [] := by
          intro heq; exact hv_ne (List.append_eq_nil_iff.mp heq).1
        have hvb_h : h (v ++ w'.extract t (t + d)) = e * h (w'.extract t (t + d)) := by
          rw [hh v _ hv_ne (fun heq ↦ by have := ωSequence.extract_eq_nil_iff.mp heq; omega), hv_h]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, hvb_inf, hvb_ne, hvb_h⟩
      have hid_eb : idealPred (e * h (w'.extract t (t + d))) e :=
        hideal_min _ heb_T (Or.inr (Or.inr (Or.inl ⟨h (w'.extract t (t + d)), rfl⟩)))
      have hse_eq : (e * h (w'.extract t (t + d))) * e = e * h (w'.extract t (t + d)) := by
        rw [mul_assoc, hmul_e]
      have hinv := exists_local_inv_of_ideal he_idem (by rw [← mul_assoc, he_idem]) hse_eq hid_eb
      let g : LocalGroup e := ⟨e * h (w'.extract t (t + d)),
        by rw [← mul_assoc, he_idem], hse_eq, hinv⟩
      refine ⟨g, rfl, hmul_e, ?_⟩
      rw [hρ_end_step, hpre_last]
      dsimp only [δ]
      simp only [hnot_lt_end, ↓reduceDIte, hsf1, ↓reduceIte, hs'_eq, hinv, hse_eq]
      rfl
  -- Step 5: Build the infinite sequence of `v`-block endpoints `B 0 < B 1 < ...` in `w'`.
  obtain ⟨t₀, ht₀_ge, ht₀_le, ht₀_v, _, ht₀_ρ, _⟩ :=
    hblock 0 oneG false false (dfaRun_zero δ d₀ w') (fun h ↦ Bool.false_ne_true h |>.elim)
  have ht₀_ρ' : ρ t₀ = ⟨⟨0, hv_pos⟩, none, oneG, true, false⟩ := by simpa using ht₀_ρ rfl
  have ht₀_v' : w'.extract (t₀ - v.length) t₀ = v := by simpa using ht₀_v
  have hnext_blk : ∀ (s : {t : ℕ // ∃ P jf, ρ t = ⟨⟨0, hv_pos⟩, none, P, true, jf⟩ ∧
      t ≥ v.length ∧ w'.extract (t - v.length) t = v}),
      ∃ t' : ℕ, s.1 + v.length ≤ t' ∧ t' ≤ s.1 + K ∧
        t' ≥ v.length ∧ w'.extract (t' - v.length) t' = v ∧
        (∀ r, s.1 < r → r < t' → (ρ r).justFinished = false) ∧
        (∃ g : LocalGroup e,
          g.1 = e * h (w'.extract s.1 t') ∧
          h (w'.extract s.1 t') * e = h (w'.extract s.1 t') ∧
          ρ t' = ⟨⟨0, hv_pos⟩, none, localGroupMul he_idem (ρ s.1).prodG g, true, true⟩) := by
    rintro ⟨t, P, jf, hρt, ht_ge, ht_v⟩
    dsimp only
    obtain ⟨d, hvd, hdK, hdv, hno_jf, _, hfin⟩ := hblock t P true jf hρt (fun _ ↦ ⟨ht_ge, ht_v⟩)
    obtain ⟨g, hge, hme, hρd⟩ := hfin rfl
    have hprod_eq : (ρ t).prodG = P := by rw [hρt]
    refine ⟨t + d, by omega, by omega, by omega, hdv, fun r hr1 hr2 ↦ ?_,
      g, hge, hme, by rwa [hprod_eq]⟩
    have hreq : r = t + (r - t) := by omega
    rw [hreq]
    exact hno_jf (r - t) (by omega) (by omega)
  choose nextT hnextT_ge hnextT_le hnextT_vge hnextT_v hnextT_nojf hnextT_g using hnext_blk
  let BState := {t : ℕ // ∃ P jf, ρ t = ⟨⟨0, hv_pos⟩, none, P, true, jf⟩ ∧
    t ≥ v.length ∧ w'.extract (t - v.length) t = v}
  let b0 : BState := ⟨t₀, oneG, false, ht₀_ρ', ht₀_ge, ht₀_v'⟩
  let stepB : BState → BState := fun s ↦
    ⟨nextT s, localGroupMul he_idem (ρ s.1).prodG (Classical.choose (hnextT_g s)), true,
      (Classical.choose_spec (hnextT_g s)).2.2, hnextT_vge s, hnextT_v s⟩
  let Brec : ℕ → BState := fun k ↦ Nat.rec b0 (fun _ acc ↦ stepB acc) k
  let B : ℕ → ℕ := fun k ↦ (Brec k).1
  let gB : ℕ → LocalGroup e := fun k ↦ Classical.choose (hnextT_g (Brec k))
  have hB_zero : B 0 = t₀ := rfl
  have hB_step : ∀ k : ℕ, B k + v.length ≤ B (k + 1) ∧ B (k + 1) ≤ B k + K ∧
      (∀ r, B k < r → r < B (k + 1) → (ρ r).justFinished = false) ∧
      (gB k).1 = e * h (w'.extract (B k) (B (k + 1))) ∧
      h (w'.extract (B k) (B (k + 1))) * e = h (w'.extract (B k) (B (k + 1))) ∧
      ρ (B (k + 1)) = ⟨⟨0, hv_pos⟩, none,
        localGroupMul he_idem (ρ (B k)).prodG (gB k), true, true⟩ := by
    intro k
    have hsp := Classical.choose_spec (hnextT_g (Brec k))
    exact ⟨hnextT_ge (Brec k), hnextT_le (Brec k), hnextT_nojf (Brec k),
      hsp.1, hsp.2.1, hsp.2.2⟩
  have hB_strictMono : StrictMono B := strictMono_nat_of_lt_succ fun k ↦ by
    have := (hB_step k).1; omega
  have hB_prod : ∀ k : ℕ, (ρ (B (k + 1))).prodG =
      localGroupMul he_idem (ρ (B k)).prodG (gB k) := by
    intro k; rw [(hB_step k).2.2.2.2.2]
  have hB_jf_true : ∀ k : ℕ, (ρ (B (k + 1))).justFinished = true := by
    intro k; rw [(hB_step k).2.2.2.2.2]
  have hB_jf_iff : ∀ t ≥ t₀, (ρ t).justFinished = true ↔ ∃ k : ℕ, t = B (k + 1) := by
    intro t ht
    constructor
    · intro hjf
      have hgt : t₀ < t := by
        by_contra hle
        have hteq : t = t₀ := by omega
        subst hteq
        rw [ht₀_ρ'] at hjf
        simp at hjf
      have hex_gt : ∃ k : ℕ, t ≤ B k := by
        refine ⟨t, ?_⟩
        have hgrow : ∀ k : ℕ, t₀ + k ≤ B k := by
          intro k
          induction k with
          | zero => simp [hB_zero]
          | succ k ih => have := (hB_step k).1; omega
        have := hgrow t; omega
      let k := Nat.find hex_gt
      have hk_pos : 0 < k := by
        by_contra hk0
        have hk_eq : k = 0 := by omega
        have hle : t ≤ B 0 := hk_eq ▸ Nat.find_spec hex_gt
        rw [hB_zero] at hle; omega
      have hprev_lt : B (k - 1) < t := by
        have hnot := Nat.find_min hex_gt (by omega : k - 1 < k)
        omega
      have hk_le : t ≤ B k := Nat.find_spec hex_gt
      by_cases hteq : t = B k
      · exact ⟨k - 1, by rwa [Nat.sub_add_cancel hk_pos]⟩
      · have hlt : t < B ((k - 1) + 1) := by rw [Nat.sub_add_cancel hk_pos]; omega
        have hfalse := (hB_step (k - 1)).2.2.1 t hprev_lt hlt
        rw [hfalse] at hjf
        exact False.elim (Bool.false_ne_true hjf)
    · rintro ⟨k, rfl⟩
      exact hB_jf_true k
  -- Chain product lemma along consecutive blocks `B a, B (a + 1), ..., B (a + n)`.
  have hchain : ∀ (a n : ℕ), 1 ≤ n →
      ∃ Q : LocalGroup e,
        h (w'.extract (B a) (B (a + n))) = h (w'.extract (B a) (B (a + 1))) * Q.1 ∧
        (ρ (B (a + n))).prodG =
          localGroupMul he_idem (localGroupMul he_idem (ρ (B a)).prodG (gB a)) Q := by
    intro a n hn
    induction n with
    | zero => omega
    | succ n ih =>
      cases n with
      | zero =>
        refine ⟨oneG, (hB_step a).2.2.2.2.1.symm, ?_⟩
        apply Subtype.ext
        change (ρ (B (a + 1))).prodG.1 = ((ρ (B a)).prodG.1 * (gB a).1) * e
        rw [hB_prod a]
        change (ρ (B a)).prodG.1 * (gB a).1 = ((ρ (B a)).prodG.1 * (gB a).1) * e
        rw [mul_assoc, (gB a).2.2.1]
      | succ n' =>
        obtain ⟨Q, hQ_h, hQ_P⟩ := ih (Nat.succ_pos n')
        let Q' := localGroupMul he_idem Q (gB (a + (n' + 1)))
        refine ⟨Q', ?_, ?_⟩
        · have hlt1 : B a < B (a + (n' + 1)) :=
            hB_strictMono (Nat.lt_add_of_pos_right (Nat.succ_pos n'))
          have hlt2 : B (a + (n' + 1)) < B (a + (n' + 2)) :=
            hB_strictMono (by omega : a + (n' + 1) < a + (n' + 2))
          rw [h_extract_append h hh hlt1 hlt2, hQ_h]
          have hstep_g := (hB_step (a + (n' + 1))).2.2.2.1
          change h (w'.extract (B a) (B (a + 1))) * Q.1 *
              h (w'.extract (B (a + (n' + 1))) (B (a + (n' + 1) + 1))) =
            h (w'.extract (B a) (B (a + 1))) * (Q.1 * (gB (a + (n' + 1))).1)
          rw [hstep_g]
          conv_lhs => rw [← Q.2.2.1]
          simp only [mul_assoc]
        · have hstep_P := hB_prod (a + (n' + 1))
          have hidx : a + (n' + 2) = a + (n' + 1) + 1 := by omega
          rw [hidx, hstep_P, hQ_P]
          apply Subtype.ext
          change ((ρ (B a)).prodG.1 * (gB a).1) * Q.1 * (gB (a + (n' + 1))).1 =
            ((ρ (B a)).prodG.1 * (gB a).1) * (Q.1 * (gB (a + (n' + 1))).1)
          rw [mul_assoc]
  -- Step 6: Almost-periodicity of the paired letter-state word `wρ` yields the idempotent `f`.
  have hfin_st : Finite (BlockDfaState S e v.length) := finite_blockDfaState e v.length
  let wρ : ωSequence (α × BlockDfaState S e v.length) := ωSequence.mk (fun n ↦ (w' n, ρ n))
  have hwρ_ap : IsAlmostPeriodic wρ := dfaRun_isAlmostPeriodic hw'_ap δ d₀
  have hfin_fn : Finite (Fin (K + 1) → α × BlockDfaState S e v.length) :=
    @finite_fin_prod α (BlockDfaState S e v.length) _ hfin_st (K + 1)
  have hwin_fin : Finite {u : List (α × BlockDfaState S e v.length) // u.length = K + 1} :=
    @Finite.of_injective _ _ hfin_fn (fun l (i : Fin (K + 1)) ↦ l.1[i.1]'(by omega))
      fun l₁ l₂ hfun ↦ Subtype.ext (List.ext_getElem (by rw [l₁.2, l₂.2]) fun i hi _ ↦
        congrFun hfun ⟨i, by omega⟩)
  let winOf : ℕ → {u : List (α × BlockDfaState S e v.length) // u.length = K + 1} := fun k ↦
    ⟨wρ.extract (B (k + 1)) (B (k + 1) + (K + 1)), by simp⟩
  obtain ⟨⟨U, hU_len⟩, hU_inf_fiber⟩ := Finite.exists_infinite_fiber winOf
  have hU_inf_set : Set.Infinite {k : ℕ | winOf k = ⟨U, hU_len⟩} :=
    Set.infinite_coe_iff.mp hU_inf_fiber
  have hU_inf : U ∈ infFactors wρ := by
    rw [mem_infFactors_iff]
    intro M₀
    obtain ⟨k, hk_eq, hk_gt⟩ := hU_inf_set.exists_gt M₀
    refine ⟨B (k + 1), ?_, ?_⟩
    · have hgrow : ∀ j : ℕ, j ≤ B j := by
        intro j
        induction j with
        | zero => exact Nat.zero_le _
        | succ j ih => have := (hB_step j).1; omega
      have := hgrow (k + 1); omega
    · rw [hU_len]
      exact congrArg Subtype.val hk_eq
  obtain ⟨k₁, hk₁_eq⟩ := hU_inf_set.nonempty
  have hk₁_extr : wρ.extract (B (k₁ + 1)) (B (k₁ + 1) + (K + 1)) = U :=
    congrArg Subtype.val hk₁_eq
  set a₁ := k₁ + 1
  set h₀ := h (w'.extract (B a₁) (B (a₁ + 1)))
  set g₀ := gB a₁
  have hg₀_eq : g₀.1 = e * h₀ := (hB_step a₁).2.2.2.1
  have hh₀_e : h₀ * e = h₀ := (hB_step a₁).2.2.2.2.1
  let f : S := h₀ * (localGroupInv g₀).1
  have hf_idem : f * f = f := by
    have hinv_r : g₀.1 * (localGroupInv g₀).1 = e := (Classical.choose_spec g₀.2.2.2).2.2.1
    have hinv_l : (localGroupInv g₀).1 * g₀.1 = e := (Classical.choose_spec g₀.2.2.2).2.2.2
    have hinv_re : (localGroupInv g₀).1 * e = (localGroupInv g₀).1 :=
      (Classical.choose_spec g₀.2.2.2).2.1
    have hinv_le : e * (localGroupInv g₀).1 = (localGroupInv g₀).1 :=
      (Classical.choose_spec g₀.2.2.2).1
    calc f * f = h₀ * (localGroupInv g₀).1 * (h₀ * (localGroupInv g₀).1) := rfl
      _ = h₀ * (((localGroupInv g₀).1 * e) * h₀) * (localGroupInv g₀).1 := by
          rw [hinv_re]; simp only [mul_assoc]
      _ = h₀ * ((localGroupInv g₀).1 * (e * h₀)) * (localGroupInv g₀).1 := by
          simp only [mul_assoc]
      _ = h₀ * ((localGroupInv g₀).1 * g₀.1) * (localGroupInv g₀).1 := by rw [hg₀_eq]
      _ = h₀ * e * (localGroupInv g₀).1 := by rw [hinv_l]
      _ = h₀ * (localGroupInv g₀).1 := by rw [hh₀_e]
      _ = f := rfl
  -- Any occurrence `s ≥ t₀` of `U` in `wρ` aligns with a block `B a` sharing `P_{a₁}`, `h₀`, `g₀`.
  have hocc_U : ∀ s : ℕ, t₀ ≤ s → wρ.extract s (s + (K + 1)) = U →
      ∃ a : ℕ, s = B a ∧ (ρ (B a)).prodG = (ρ (B a₁)).prodG ∧
        h (w'.extract (B a) (B (a + 1))) = h₀ ∧ gB a = g₀ := by
    intro s hs hsextr
    have h0_eq : wρ s = wρ (B a₁) := by
      have h1 := congrArg (fun l ↦ l[0]?) (hsextr.trans hk₁_extr.symm)
      rw [List.getElem?_eq_getElem (by simp), List.getElem?_eq_getElem (by simp)] at h1
      have h2 := Option.some.inj h1
      rw [ωSequence.get_extract (by omega), ωSequence.get_extract (by omega)] at h2
      simpa using h2
    have hρs_eq : ρ s = ρ (B a₁) := congrArg Prod.snd h0_eq
    have hjf_s : (ρ s).justFinished = true := by rw [hρs_eq]; exact hB_jf_true k₁
    obtain ⟨k, rfl⟩ := (hB_jf_iff s hs).mp hjf_s
    set a := k + 1
    have hP_eq : (ρ (B a)).prodG = (ρ (B a₁)).prodG := by rw [hρs_eq]
    have hstep_eq : ∀ j ≤ K, wρ (B a + j) = wρ (B a₁ + j) := by
      intro j hj
      have h1 := congrArg (fun l ↦ l[j]?) (hsextr.trans hk₁_extr.symm)
      rw [List.getElem?_eq_getElem (by simp; omega),
        List.getElem?_eq_getElem (by simp; omega)] at h1
      have h2 := Option.some.inj h1
      rw [ωSequence.get_extract (by omega), ωSequence.get_extract (by omega)] at h2
      exact h2
    have hd_a_le : B (a + 1) - B a ≤ K := by have := (hB_step a).2.1; omega
    have hd_a1_le : B (a₁ + 1) - B a₁ ≤ K := by have := (hB_step a₁).2.1; omega
    have hd_a_pos : 0 < B (a + 1) - B a := by have := (hB_step a).1; omega
    have hd_a1_pos : 0 < B (a₁ + 1) - B a₁ := by have := (hB_step a₁).1; omega
    have hd_eq : B (a + 1) - B a = B (a₁ + 1) - B a₁ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 := hstep_eq (B (a + 1) - B a) hd_a_le
        have hρ1 : ρ (B (a + 1)) = ρ (B a₁ + (B (a + 1) - B a)) := by
          have hadd : B a + (B (a + 1) - B a) = B (a + 1) := by omega
          simpa [wρ, hadd] using congrArg Prod.snd h1
        have htrue : (ρ (B (a + 1))).justFinished = true := hB_jf_true a
        have hfalse : (ρ (B a₁ + (B (a + 1) - B a))).justFinished = false :=
          (hB_step a₁).2.2.1 _ (by omega) (by omega)
        rw [hρ1, hfalse] at htrue
        exact Bool.false_ne_true htrue
      · have h1 := hstep_eq (B (a₁ + 1) - B a₁) hd_a1_le
        have hρ1 : ρ (B a + (B (a₁ + 1) - B a₁)) = ρ (B (a₁ + 1)) := by
          have hadd : B a₁ + (B (a₁ + 1) - B a₁) = B (a₁ + 1) := by omega
          simpa [wρ, hadd] using congrArg Prod.snd h1
        have htrue : (ρ (B (a₁ + 1))).justFinished = true := hB_jf_true a₁
        have hfalse : (ρ (B a + (B (a₁ + 1) - B a₁))).justFinished = false :=
          (hB_step a).2.2.1 _ (by omega) (by omega)
        rw [← hρ1, hfalse] at htrue
        exact Bool.false_ne_true htrue
    have hword_eq : w'.extract (B a) (B (a + 1)) = w'.extract (B a₁) (B (a₁ + 1)) := by
      refine List.ext_getElem (by simp; omega) fun j hj _ ↦ ?_
      have hj_le : j < B (a + 1) - B a := by simp at hj; omega
      rw [ωSequence.get_extract (by omega), ωSequence.get_extract (by omega)]
      have h1 := congrArg Prod.fst (hstep_eq j (by omega))
      simpa [wρ] using h1
    have hh_eq : h (w'.extract (B a) (B (a + 1))) = h₀ := congrArg h hword_eq
    have hg_eq : gB a = g₀ := by
      apply Subtype.ext
      rw [(hB_step a).2.2.2.1, hh_eq, hg₀_eq]
    exact ⟨a, rfl, hP_eq, hh_eq, hg_eq⟩
  obtain ⟨L_U, hL_U⟩ := isUniformlyRecurrentFactor_iff.mp
    (isAlmostPeriodic_iff_infFactors.mp hwρ_ap U hU_inf)
  have hnext_U : ∀ pos : ℕ, ∃ s : ℕ, pos ≤ s ∧ s + (K + 1) ≤ pos + L_U ∧
      wρ.extract s (s + (K + 1)) = U := by
    intro pos
    obtain ⟨s, hs1, hs2, hseq⟩ :=
      exists_extract_of_infix_extract (Nat.le_add_right pos L_U) (hL_U pos)
    rw [hU_len] at hs2 hseq
    exact ⟨s, hs1, hs2, hseq⟩
  choose nextU hnextU_ge hnextU_le hnextU_eq using hnext_U
  let sSeq : ℕ → ℕ := fun m ↦ Nat.rec (nextU t₀) (fun _ cur ↦ nextU (cur + 1)) m
  have hsSeq_succ : ∀ m : ℕ, sSeq (m + 1) = nextU (sSeq m + 1) := fun _ ↦ rfl
  have hsSeq_eq : ∀ m : ℕ, wρ.extract (sSeq m) (sSeq m + (K + 1)) = U := by
    intro m
    cases m with
    | zero => exact hnextU_eq t₀
    | succ m => exact hnextU_eq (sSeq m + 1)
  have hsSeq_ge_t₀ : ∀ m : ℕ, t₀ ≤ sSeq m := by
    intro m
    induction m with
    | zero => exact hnextU_ge t₀
    | succ m ih =>
      rw [hsSeq_succ]
      have := hnextU_ge (sSeq m + 1)
      omega
  have hsSeq_step : ∀ m : ℕ, sSeq m < sSeq (m + 1) ∧ sSeq (m + 1) - sSeq m ≤ L_U + 1 := by
    intro m
    rw [hsSeq_succ]
    have h1 := hnextU_ge (sSeq m + 1)
    have h2 := hnextU_le (sSeq m + 1)
    exact ⟨by omega, by omega⟩
  refine ⟨f, L_U + 1, fun m ↦ N₀ + sSeq m, hf_idem,
    fun m ↦ by dsimp only; have := (hsSeq_step m).1; omega,
    fun m ↦ by dsimp only; have := (hsSeq_step m).2; omega,
    fun m ↦ ?_⟩
  have hextr_drop : w.extract (N₀ + sSeq m) (N₀ + sSeq (m + 1)) =
      w'.extract (sSeq m) (sSeq (m + 1)) := by
    rw [ωSequence.extract_drop]
  rw [hextr_drop]
  obtain ⟨a, ha_eq, hPa_eq, hha_eq, hga_eq⟩ := hocc_U (sSeq m) (hsSeq_ge_t₀ m) (hsSeq_eq m)
  obtain ⟨b, hb_eq, hPb_eq, _, _⟩ :=
    hocc_U (sSeq (m + 1)) (hsSeq_ge_t₀ (m + 1)) (hsSeq_eq (m + 1))
  have hab_lt : a < b := by
    by_contra hle
    have hge : B b ≤ B a := hB_strictMono.monotone (by omega)
    have hlt := (hsSeq_step m).1
    rw [ha_eq, hb_eq] at hlt
    omega
  obtain ⟨Q, hQ_h, hQ_P⟩ := hchain a (b - a) (by omega)
  have hba_eq : a + (b - a) = b := by omega
  rw [hba_eq] at hQ_h hQ_P
  rw [ha_eq, hb_eq, hQ_h, hha_eq]
  have hP_ab : (ρ (B b)).prodG = (ρ (B a)).prodG := hPb_eq.trans hPa_eq.symm
  rw [hP_ab] at hQ_P
  have hcancel : localGroupMul he_idem (gB a) Q = oneG := by
    apply localGroup_mul_left_cancel he_idem (a := (ρ (B a)).prodG)
    apply Subtype.ext
    have hv := congrArg Subtype.val hQ_P
    change (ρ (B a)).prodG.1 = ((ρ (B a)).prodG.1 * (gB a).1) * Q.1 at hv
    change (ρ (B a)).prodG.1 * ((gB a).1 * Q.1) = (ρ (B a)).prodG.1 * e
    rw [← mul_assoc, ← hv, (ρ (B a)).prodG.2.2.1]
  have hQ_inv : Q.1 = (localGroupInv g₀).1 := by
    have hv := congrArg Subtype.val hcancel
    change (gB a).1 * Q.1 = e at hv
    rw [hga_eq] at hv
    have hinv_l : (localGroupInv g₀).1 * g₀.1 = e := (Classical.choose_spec g₀.2.2.2).2.2.2
    have hinv_re : (localGroupInv g₀).1 * e = (localGroupInv g₀).1 :=
      (Classical.choose_spec g₀.2.2.2).2.1
    calc Q.1 = e * Q.1 := Q.2.1.symm
      _ = ((localGroupInv g₀).1 * g₀.1) * Q.1 := by rw [hinv_l]
      _ = (localGroupInv g₀).1 * (g₀.1 * Q.1) := by rw [mul_assoc]
      _ = (localGroupInv g₀).1 * e := by rw [hv]
      _ = (localGroupInv g₀).1 := hinv_re
  rw [hQ_inv]

end Papers.arxiv_2607_08181

module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
P. M. Catarino and P. M. Higgins, "The Monoid of Orientation-preserving Mappings on a Chain",
arXiv:2611.20987 (v1), https://arxiv.org/abs/2611.20987. Original paper copyright (c) 1999, 2026
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.GroupTheory.Semigroup.Regular
public import Mathlib.Data.Nat.Fib.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Finite.Sigma
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Finset.Sort

/-!
# The Monoid of Order-Preserving Mappings on a Finite Chain

Formalization of the foundational results on the monoid $O_n$ of order-preserving self-mappings
on a finite chain `Fin n` (embedded as a submonoid of `(Function.End (Fin n))ᵐᵒᵖ` under
diagram composition) from P. M. Catarino and P. M. Higgins, *The Monoid of
Orientation-preserving Mappings on a Chain* (`main.tex`,
`arXiv:2611.20987v1`).

## Main declarations

- `Papers.arxiv_2611_20987.orderPreservingMonoid`,
  `Papers.arxiv_2611_20987.orderPreservingMonoid_def`,
  `Papers.arxiv_2611_20987.mem_orderPreservingMonoid_iff`: the submonoid $O_n$ of
  `(Function.End (Fin n))ᵐᵒᵖ` consisting of monotone maps.
- `Papers.arxiv_2611_20987.isRegular_orderPreservingMonoid`,
  `Papers.arxiv_2611_20987.isRegularSubsemigroup_orderPreservingMonoid`: von Neumann regularity of
  $O_n$.
- `Papers.arxiv_2611_20987.card_orderPreservingMonoid`,
  `Papers.arxiv_2611_20987.natCard_orderPreservingMonoid`: cardinality
  $|O_n| = \binom{2n - 1}{n - 1}$ for $n \ge 1$.
- `Papers.arxiv_2611_20987.sum_fib_even`, `Papers.arxiv_2611_20987.sum_fib_odd`: even- and
  odd-index Fibonacci sum identities.
- `Papers.arxiv_2611_20987.card_idempotents_orderPreservingMonoid`,
  `Papers.arxiv_2611_20987.natCard_idempotents_orderPreservingMonoid`: idempotent count
  $|E(O_n)| = F_{2n}$ for $n \ge 1$.
- `Papers.arxiv_2611_20987.closure_idempotents_orderPreservingMonoid`: idempotent generation
  $\langle E(O_n) \rangle = O_n$ (Howie's theorem).
- `Papers.arxiv_2611_20987.exists_fixedPoint_of_mem_orderPreservingMonoid`: every element of $O_n$
  ($n \ge 1$) has a fixed point.

## Source correspondence

- `main.tex` (`arXiv:2611.20987v1`):
  - Section 1 (`lines 68–88`): `Papers.arxiv_2611_20987.orderPreservingMonoid`,
    `Papers.arxiv_2611_20987.orderPreservingMonoid_def`,
    `Papers.arxiv_2611_20987.mem_orderPreservingMonoid_iff`.
  - Section 2 (`lines 353–366`, `\label{cor:2.7}`, citing Howie 1971):
    `Papers.arxiv_2611_20987.card_orderPreservingMonoid`,
    `Papers.arxiv_2611_20987.natCard_orderPreservingMonoid`.
  - Section 2 (`lines 386–418`, `\label{lem:2.9}` part (i)):
    `Papers.arxiv_2611_20987.card_idempotents_orderPreservingMonoid`,
    `Papers.arxiv_2611_20987.natCard_idempotents_orderPreservingMonoid`.
  - Section 2 (`lines 441–443`, Fibonacci sum identities): `Papers.arxiv_2611_20987.sum_fib_even`,
    `Papers.arxiv_2611_20987.sum_fib_odd`.
  - Section 3 (`lines 521–522`): `Papers.arxiv_2611_20987.isRegular_orderPreservingMonoid`,
    `Papers.arxiv_2611_20987.isRegularSubsemigroup_orderPreservingMonoid`.
  - Section 4 (`lines 807–809`, `line 981`, citing Howie 1971):
    `Papers.arxiv_2611_20987.closure_idempotents_orderPreservingMonoid`.
  - Section 4 (`lines 812–822`):
    `Papers.arxiv_2611_20987.exists_fixedPoint_of_mem_orderPreservingMonoid`.
-/

@[expose] public section

namespace Papers.arxiv_2611_20987

section OrderPreservingMonoid

/-- The monoid $O_n$ of order-preserving (monotone) self-mappings on `Fin n`, realized as a
submonoid of `(Function.End (Fin n))ᵐᵒᵖ` under diagram-order composition. -/
def orderPreservingMonoid (n : ℕ) : Submonoid (Function.End (Fin n))ᵐᵒᵖ where
  carrier := {α | Monotone α.unop}
  one_mem' := monotone_id
  mul_mem' {_ _} hα hβ := hβ.comp hα

/-- Definitional unfolding of `Papers.arxiv_2611_20987.orderPreservingMonoid`. -/
lemma orderPreservingMonoid_def (n : ℕ) :
    (orderPreservingMonoid n : Set (Function.End (Fin n))ᵐᵒᵖ) = {α | Monotone α.unop} := rfl

/-- Membership characterization for `Papers.arxiv_2611_20987.orderPreservingMonoid`. -/
@[simp, grind =] theorem mem_orderPreservingMonoid_iff {n : ℕ}
    {α : (Function.End (Fin n))ᵐᵒᵖ} :
    α ∈ orderPreservingMonoid n ↔ Monotone α.unop := Iff.rfl

/-- Every order-preserving transformation monoid `Papers.arxiv_2611_20987.orderPreservingMonoid n`
is von Neumann regular. -/
theorem isRegular_orderPreservingMonoid (n : ℕ) :
    Semigroup.IsRegular (orderPreservingMonoid n) := by
  intro a
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨a, Subtype.ext (MulOpposite.unop_injective (funext fun x ↦ x.elim0))⟩
  · have : NeZero n := ⟨hn.ne'⟩
    let f : Fin n → Fin n := a.1.unop
    have hf : Monotone f := a.2
    let S : Fin n → Finset (Fin n) := fun y ↦ Finset.univ.filter fun x ↦ f x ≤ y
    let g : Function.End (Fin n) := fun y ↦
      if h : (S y).Nonempty then (S y).max' h else 0
    have hg_mono : Monotone g := by
      intro y₁ y₂ hy
      by_cases h₁ : (S y₁).Nonempty
      · have hsub : S y₁ ⊆ S y₂ := fun x hx ↦ by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          exact hx.trans hy
        have h₂ : (S y₂).Nonempty := h₁.mono hsub
        simp only [g, h₁, ↓reduceDIte, h₂]
        exact Finset.le_max' (S y₂) ((S y₁).max' h₁) (hsub (Finset.max'_mem (S y₁) h₁))
      · simp only [g, h₁, ↓reduceDIte]
        exact Fin.zero_le _
    refine ⟨⟨MulOpposite.op g, hg_mono⟩,
      Subtype.ext (MulOpposite.unop_injective (funext fun x ↦ ?_))⟩
    change f (g (f x)) = f x
    have hxS : x ∈ S (f x) := by simp [S]
    have hne : (S (f x)).Nonempty := ⟨x, hxS⟩
    have hgfx : g (f x) = (S (f x)).max' hne := by simp only [g, hne, ↓reduceDIte]
    have hle₁ : f (g (f x)) ≤ f x := by
      have hmem : g (f x) ∈ S (f x) := hgfx ▸ Finset.max'_mem (S (f x)) hne
      simpa [S] using hmem
    have hle₂ : f x ≤ f (g (f x)) := hf (hgfx ▸ Finset.le_max' (S (f x)) x hxS)
    exact le_antisymm hle₁ hle₂

/-- `Papers.arxiv_2611_20987.orderPreservingMonoid n` is a regular subsemigroup of
`(Function.End (Fin n))ᵐᵒᵖ`. -/
theorem isRegularSubsemigroup_orderPreservingMonoid (n : ℕ) :
    Semigroup.IsRegularSubsemigroup (orderPreservingMonoid n).toSubsemigroup := by
  rw [Semigroup.isRegularSubsemigroup_iff]
  intro a ha
  obtain ⟨x, hx⟩ := isRegular_orderPreservingMonoid n ⟨a, ha⟩
  exact ⟨x.1, x.2, congrArg Subtype.val hx⟩

/-- Every element of `Papers.arxiv_2611_20987.orderPreservingMonoid n` for `n ≥ 1` has at least
one fixed point. -/
theorem exists_fixedPoint_of_mem_orderPreservingMonoid {n : ℕ} [NeZero n]
    {α : (Function.End (Fin n))ᵐᵒᵖ} (hα : α ∈ orderPreservingMonoid n) :
    ∃ x : Fin n, α.unop x = x := by
  let f : Fin n → Fin n := α.unop
  have hf : Monotone f := hα
  let A : Finset (Fin n) := Finset.univ.filter fun x ↦ x ≤ f x
  have h0 : (0 : Fin n) ∈ A := by simp [A]
  have hne : A.Nonempty := ⟨0, h0⟩
  let a : Fin n := A.max' hne
  have ha_le : a ≤ f a := (Finset.mem_filter.mp (Finset.max'_mem A hne)).2
  have hfa_mem : f a ∈ A := by
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hf ha_le
  have hfa_le : f a ≤ a := Finset.le_max' A (f a) hfa_mem
  exact ⟨a, (le_antisymm ha_le hfa_le).symm⟩

end OrderPreservingMonoid

section Cardinality

private lemma orderEmbOfFin_eq_of_strictMono' {m r : ℕ} {s : Finset (Fin m)} (hs : s.card = r)
    {φ : Fin r → Fin m} (hmem : ∀ i, φ i ∈ s) (hmono : StrictMono φ) (i : Fin r) :
    s.orderEmbOfFin hs i = φ i := by
  let f : Fin r ↪o s := OrderEmbedding.ofStrictMono (fun j ↦ ⟨φ j, hmem j⟩) hmono
  have hbij : Function.Bijective f := by
    have hcard : Fintype.card (Fin r) = Fintype.card s := by
      rw [Fintype.card_fin, Fintype.card_coe, hs]
    exact (Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, hcard⟩
  let iso : Fin r ≃o s := RelIso.ofSurjective f hbij.2
  have h : s.orderIsoOfFin hs = iso := Subsingleton.elim _ _
  exact congrArg (fun e : Fin r ≃o s ↦ (e i).1) h

private lemma orderEmb_diff_le {n m : ℕ} (e : Fin n ↪o Fin m) {i j : Fin n} (hij : i ≤ j) :
    (e i).1 + (j.1 - i.1) ≤ (e j).1 := by
  have hstep : ∀ (k : ℕ) (a : Fin n) (hak : a.1 + k < n),
      (e a).1 + k ≤ (e ⟨a.1 + k, hak⟩).1 := by
    intro k
    induction k with
    | zero => intro a _; simp
    | succ k ih =>
      intro a hak
      have hlt : e ⟨a.1 + k, by omega⟩ < e ⟨a.1 + (k + 1), hak⟩ :=
        e.strictMono (Fin.mk_lt_mk.mpr (by omega))
      have ih' := ih a (by omega)
      have hlt' : (e ⟨a.1 + k, by omega⟩).1 < (e ⟨a.1 + (k + 1), hak⟩).1 := hlt
      omega
  have hres := hstep (j.1 - i.1) i (by have := j.2; omega)
  have heq : (⟨i.1 + (j.1 - i.1), by have := j.2; omega⟩ : Fin n) = j :=
    Fin.ext (Nat.add_sub_of_le hij)
  rw [heq] at hres
  exact hres

private lemma orderEmb_val_ge {n m : ℕ} [NeZero n] (e : Fin n ↪o Fin m) (i : Fin n) :
    i.1 ≤ (e i).1 := by
  have h0 := orderEmb_diff_le e (Fin.zero_le i)
  simp only [Fin.val_zero, tsub_zero] at h0
  omega

private def orderPreservingEquivPowersetCard (n : ℕ) [NeZero n] :
    orderPreservingMonoid n ≃
      Finset.powersetCard n (Finset.univ : Finset (Fin (2 * n - 1))) where
  toFun a :=
    let φ : Fin n → Fin (2 * n - 1) := fun i ↦
      ⟨(a.1.unop i).1 + i.1, by
        have h1 := (a.1.unop i).2
        have h2 := i.2
        have hn := NeZero.pos n
        omega⟩
    have hmono : StrictMono φ := fun i j hij ↦ by
      change (a.1.unop i).1 + i.1 < (a.1.unop j).1 + j.1
      have hle : a.1.unop i ≤ a.1.unop j := a.2 hij.le
      exact Nat.add_lt_add_of_le_of_lt hle hij
    ⟨Finset.univ.image φ, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
      rw [Finset.card_image_of_injective _ hmono.injective, Finset.card_fin]⟩⟩
  invFun s :=
    let hs : s.1.card = n := (Finset.mem_powersetCard.mp s.2).2
    let e : Fin n ↪o Fin (2 * n - 1) := s.1.orderEmbOfFin hs
    have h_lt_n : ∀ i : Fin n, (e i).1 - i.1 < n := by
      intro i
      let last : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩
      have hlast : i ≤ last := Fin.mk_le_mk.mpr (by have := i.2; omega)
      have hd := orderEmb_diff_le e hlast
      have helast : (e last).1 < 2 * n - 1 := (e last).2
      have hle_last : last.1 = n - 1 := rfl
      omega
    let g : Fin n → Fin n := fun i ↦ ⟨(e i).1 - i.1, h_lt_n i⟩
    have hg_mono : Monotone g := fun i j hij ↦ by
      change (e i).1 - i.1 ≤ (e j).1 - j.1
      have hd := orderEmb_diff_le e hij
      have hi := orderEmb_val_ge e i
      have hj := orderEmb_val_ge e j
      omega
    ⟨MulOpposite.op g, hg_mono⟩
  left_inv a := by
    apply Subtype.ext
    apply MulOpposite.unop_injective
    refine funext fun i ↦ ?_
    let φ : Fin n → Fin (2 * n - 1) := fun j ↦
      ⟨(a.1.unop j).1 + j.1, by
        have h1 := (a.1.unop j).2
        have h2 := j.2
        have hn := NeZero.pos n
        omega⟩
    have hmono : StrictMono φ := fun j₁ j₂ hj ↦
      Nat.add_lt_add_of_le_of_lt (a.2 hj.le) hj
    have hmem : ∀ j, φ j ∈ Finset.univ.image φ :=
      fun j ↦ Finset.mem_image_of_mem φ (Finset.mem_univ j)
    have hcard : (Finset.univ.image φ).card = n := by
      rw [Finset.card_image_of_injective _ hmono.injective, Finset.card_fin]
    have heq := orderEmbOfFin_eq_of_strictMono' hcard hmem hmono i
    apply Fin.ext
    change ((Finset.univ.image φ).orderEmbOfFin hcard i).1 - i.1 = (a.1.unop i).1
    have heq' : ((Finset.univ.image φ).orderEmbOfFin hcard i).1 = (φ i).1 := congrArg Fin.val heq
    rw [heq']
    change (a.1.unop i).1 + i.1 - i.1 = (a.1.unop i).1
    omega
  right_inv s := by
    apply Subtype.ext
    ext y
    let hs : s.1.card = n := (Finset.mem_powersetCard.mp s.2).2
    let e : Fin n ↪o Fin (2 * n - 1) := s.1.orderEmbOfFin hs
    change y ∈ Finset.univ.image (fun i : Fin n ↦
      (⟨(e i).1 - i.1 + i.1, by
        have := (e i).2
        have hi := orderEmb_val_ge e i
        omega⟩ : Fin (2 * n - 1))) ↔ y ∈ s.1
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi⟩
      have hiy : e i = y := by
        apply Fin.ext
        have hval := congrArg Fin.val hi
        have hle := orderEmb_val_ge e i
        change (e i).1 - i.1 + i.1 = y.1 at hval
        omega
      rw [← hiy]
      exact Finset.orderEmbOfFin_mem s.1 hs i
    · intro hy
      let i := (s.1.orderIsoOfFin hs).symm ⟨y, hy⟩
      refine ⟨i, Fin.ext ?_⟩
      have hval : (e i).1 = y.1 :=
        congrArg (fun z : s.1 ↦ z.1.1) ((s.1.orderIsoOfFin hs).apply_symm_apply ⟨y, hy⟩)
      have hle := orderEmb_val_ge e i
      change (e i).1 - i.1 + i.1 = y.1
      omega

/-- The cardinality of $O_n$ as a `Fintype.card` identity:
$|O_n| = \binom{2n - 1}{n - 1}$ for all $n \ge 1$. -/
theorem card_orderPreservingMonoid (n : ℕ) [NeZero n] [Fintype (orderPreservingMonoid n)] :
    Fintype.card (orderPreservingMonoid n) = Nat.choose (2 * n - 1) (n - 1) := by
  classical
  have h1 : Fintype.card (orderPreservingMonoid n) =
      Fintype.card (Finset.powersetCard n (Finset.univ : Finset (Fin (2 * n - 1)))) :=
    Fintype.card_congr (orderPreservingEquivPowersetCard n)
  rw [h1, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hch := Nat.choose_symm (n := 2 * n - 1) (k := n - 1) (by have := NeZero.pos n; omega)
  rwa [show 2 * n - 1 - (n - 1) = n by have := NeZero.pos n; omega] at hch

/-- The cardinality of $O_n$ as a `Nat.card` identity:
$|O_n| = \binom{2n - 1}{n - 1}$ for all $n \ge 1$. -/
theorem natCard_orderPreservingMonoid (n : ℕ) [NeZero n] :
    Nat.card (orderPreservingMonoid n) = Nat.choose (2 * n - 1) (n - 1) := by
  rw [Nat.card_congr (orderPreservingEquivPowersetCard n), Nat.card_eq_fintype_card,
    Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hch := Nat.choose_symm (n := 2 * n - 1) (k := n - 1) (by have := NeZero.pos n; omega)
  rwa [show 2 * n - 1 - (n - 1) = n by have := NeZero.pos n; omega] at hch

end Cardinality

section FibonacciSums

/-- Sum of even-indexed Fibonacci numbers:
$\sum_{k=0}^{n} F_{2k} = F_{2n+1} - 1$. -/
theorem sum_fib_even (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), Nat.fib (2 * k) = Nat.fib (2 * n + 1) - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have hpos : 1 ≤ Nat.fib (2 * n + 1) := Nat.fib_pos.mpr (by omega)
    have hrec : Nat.fib (2 * (n + 1) + 1) = Nat.fib (2 * n + 1) + Nat.fib (2 * n + 2) := by
      rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, Nat.fib_add_two]
    rw [hrec, show 2 * (n + 1) = 2 * n + 2 by omega]
    omega

/-- Sum of odd-indexed Fibonacci numbers:
$\sum_{k=0}^{n} F_{2k+1} = F_{2n+2}$. -/
theorem sum_fib_odd (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), Nat.fib (2 * k + 1) = Nat.fib (2 * n + 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : 2 * (n + 1) + 1 = 2 * n + 3 := by omega
    have h2 : 2 * (n + 1) + 2 = (2 * n + 2) + 2 := by omega
    rw [h1]
    conv_rhs => rw [h2, Nat.fib_add_two]

end FibonacciSums

section IdempotentCount

private abbrev IdemO (n : ℕ) : Type := {e : orderPreservingMonoid n // IsIdempotentElem e}

private lemma idemO_apply_apply {n : ℕ} (e : IdemO n) (x : Fin n) :
    e.1.1.unop (e.1.1.unop x) = e.1.1.unop x :=
  congrFun (congrArg (fun γ : orderPreservingMonoid n ↦ γ.1.unop) e.2.eq) x

private lemma idemO_ext {n : ℕ} {e₁ e₂ : IdemO n}
    (h : ∀ x : Fin n, e₁.1.1.unop x = e₂.1.1.unop x) : e₁ = e₂ :=
  Subtype.ext (Subtype.ext (MulOpposite.unop_injective (funext h)))

private def mkIdemO {n : ℕ} (f : Fin n → Fin n) (hf_mono : Monotone f)
    (hf_idem : ∀ x, f (f x) = f x) : IdemO n :=
  ⟨⟨MulOpposite.op f, hf_mono⟩, Subtype.ext (MulOpposite.unop_injective (funext hf_idem))⟩

private lemma mkIdemO_apply {n : ℕ} (f : Fin n → Fin n) (hf_mono : Monotone f)
    (hf_idem : ∀ x, f (f x) = f x) (x : Fin n) :
    (mkIdemO f hf_mono hf_idem).1.1.unop x = f x := rfl

private def topPreimageFinset (n : ℕ) (e : IdemO (n + 1)) : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun x ↦ (e.1.1.unop x).1 = n

private lemma mem_topPreimageFinset_iff {n : ℕ} {e : IdemO (n + 1)} {x : Fin (n + 1)} :
    x ∈ topPreimageFinset n e ↔ e.1.1.unop x = Fin.last n := by
  simp [topPreimageFinset, Fin.ext_iff, Fin.val_last]

private lemma topPreimageFinset_nonempty {n : ℕ} {e : IdemO (n + 1)}
    (hlast : e.1.1.unop (Fin.last n) = Fin.last n) :
    (topPreimageFinset n e).Nonempty :=
  ⟨Fin.last n, mem_topPreimageFinset_iff.mpr hlast⟩

private lemma idemSucc_lt_min {n : ℕ} (e : IdemO (n + 1))
    (hS : (topPreimageFinset n e).Nonempty)
    (j : Fin (n + 1)) (hj : j < (topPreimageFinset n e).min' hS) :
    (e.1.1.unop j).1 < ((topPreimageFinset n e).min' hS).1 := by
  by_contra hge
  push Not at hge
  have hij : (topPreimageFinset n e).min' hS ≤ e.1.1.unop j := Fin.mk_le_mk.mpr hge
  have hfi : e.1.1.unop ((topPreimageFinset n e).min' hS) ≤ e.1.1.unop (e.1.1.unop j) := e.1.2 hij
  rw [idemO_apply_apply e j, mem_topPreimageFinset_iff.mp (Finset.min'_mem _ hS)] at hfi
  have hfj : e.1.1.unop j = Fin.last n := le_antisymm (Fin.le_last _) hfi
  exact absurd (Finset.min'_le _ j (mem_topPreimageFinset_iff.mpr hfj)) (not_le_of_gt hj)

private def idemSuccToFun (n : ℕ) (e : IdemO (n + 1)) :
    IdemO n ⊕ Option (Σ k : Fin n, IdemO (k.1 + 1)) :=
  let f : Fin (n + 1) → Fin (n + 1) := e.1.1.unop
  if hlast : f (Fin.last n) = Fin.last n then
    have hS : (topPreimageFinset n e).Nonempty := topPreimageFinset_nonempty hlast
    let i : Fin (n + 1) := (topPreimageFinset n e).min' hS
    if hi0 : i = 0 then
      Sum.inr none
    else
      have hi_pos : 0 < i.1 := Nat.pos_of_ne_zero fun h ↦ hi0 (Fin.ext h)
      let k : Fin n := ⟨i.1 - 1, by have := i.2; omega⟩
      have hlt_i : ∀ j : Fin (k.1 + 1), (f ⟨j.1, by omega⟩).1 < k.1 + 1 := fun j ↦ by
        have hlt := idemSucc_lt_min e hS ⟨j.1, by omega⟩ (Fin.mk_lt_mk.mpr (by
          change j.1 < i.1; have := j.2; dsimp [k] at this; omega))
        have hi_eq : i.1 = k.1 + 1 := by dsimp [k]; omega
        exact Nat.lt_of_lt_of_eq hlt hi_eq
      let g : IdemO (k.1 + 1) := mkIdemO
        (fun j ↦ ⟨(f ⟨j.1, by omega⟩).1, hlt_i j⟩)
        (fun j₁ j₂ hj ↦ e.1.2 (Fin.mk_le_mk.mpr hj))
        (fun j ↦ Fin.ext <| by
          have h1 := idemO_apply_apply e ⟨j.1, by omega⟩
          have hcast :
              (⟨(f ⟨j.1, by omega⟩).1, by omega⟩ : Fin (n + 1)) = f ⟨j.1, by omega⟩ :=
            Fin.ext rfl
          change (f ⟨(f ⟨j.1, by omega⟩).1, by omega⟩).1 = (f ⟨j.1, by omega⟩).1
          rw [hcast]
          exact congrArg Fin.val h1)
      Sum.inr (some ⟨k, g⟩)
  else
    have hlt : ∀ x : Fin n, (f x.castSucc).1 < n := fun x ↦ by
      have hle : (f x.castSucc).1 ≤ (f (Fin.last n)).1 := e.1.2 (Fin.le_last _)
      have hne : (f (Fin.last n)).1 ≠ n := fun h ↦ hlast (Fin.ext h)
      have hlt_last : (f (Fin.last n)).1 < n := Nat.lt_of_le_of_ne (Fin.is_le _) hne
      omega
    let g : IdemO n := mkIdemO
      (fun x ↦ ⟨(f x.castSucc).1, hlt x⟩)
      (fun x₁ x₂ hx ↦ e.1.2 (Fin.castSucc_le_castSucc_iff.mpr hx))
      (fun x ↦ Fin.ext <| by
        have h1 := idemO_apply_apply e x.castSucc
        have hcast : (⟨(f x.castSucc).1, hlt x⟩ : Fin n).castSucc = f x.castSucc :=
          Fin.ext rfl
        change (f (⟨(f x.castSucc).1, hlt x⟩ : Fin n).castSucc).1 = (f x.castSucc).1
        rw [hcast]
        exact congrArg Fin.val h1)
    Sum.inl g

private def idemSuccInvFun (n : ℕ) (hn : 1 ≤ n) :
    IdemO n ⊕ Option (Σ k : Fin n, IdemO (k.1 + 1)) → IdemO (n + 1)
  | Sum.inl g =>
    mkIdemO
      (fun x ↦ if hx : x.1 < n then (g.1.1.unop ⟨x.1, hx⟩).castSucc
        else (g.1.1.unop ⟨n - 1, by omega⟩).castSucc)
      (fun x₁ x₂ hx ↦ by
        by_cases h₁ : x₁.1 < n <;> by_cases h₂ : x₂.1 < n
        · simp only [h₁, ↓reduceDIte, h₂, Fin.castSucc_le_castSucc_iff]
          exact g.1.2 (Fin.mk_le_mk.mpr hx)
        · simp only [h₁, ↓reduceDIte, h₂, Fin.castSucc_le_castSucc_iff]
          exact g.1.2 (Fin.mk_le_mk.mpr (by omega))
        · exact absurd hx (not_le_of_gt (by omega))
        · simp only [h₁, ↓reduceDIte, h₂, le_rfl])
      (fun x ↦ by
        by_cases hx : x.1 < n
        · have hlt : ((g.1.1.unop ⟨x.1, hx⟩).castSucc).1 < n := (g.1.1.unop ⟨x.1, hx⟩).2
          simp only [hx, ↓reduceDIte, hlt]
          congr 1
          have h1 := idemO_apply_apply g ⟨x.1, hx⟩
          have hcast : (⟨((g.1.1.unop ⟨x.1, hx⟩).castSucc).1, hlt⟩ : Fin n) =
              g.1.1.unop ⟨x.1, hx⟩ := Fin.ext rfl
          rw [hcast]
          exact h1
        · have hlt : ((g.1.1.unop ⟨n - 1, by omega⟩).castSucc).1 < n :=
            (g.1.1.unop ⟨n - 1, by omega⟩).2
          simp only [hx, ↓reduceDIte, hlt]
          congr 1
          have h1 := idemO_apply_apply g ⟨n - 1, by omega⟩
          have hcast : (⟨((g.1.1.unop ⟨n - 1, by omega⟩).castSucc).1, hlt⟩ : Fin n) =
              g.1.1.unop ⟨n - 1, by omega⟩ := Fin.ext rfl
          rw [hcast]
          exact h1)
  | Sum.inr none =>
    mkIdemO (fun _ ↦ Fin.last n) (fun _ _ _ ↦ le_rfl) (fun _ ↦ rfl)
  | Sum.inr (some ⟨k, g⟩) =>
    mkIdemO
      (fun x ↦ if hx : x.1 < k.1 + 1 then ⟨(g.1.1.unop ⟨x.1, hx⟩).1, by omega⟩
        else Fin.last n)
      (fun x₁ x₂ hx ↦ by
        by_cases h₁ : x₁.1 < k.1 + 1 <;> by_cases h₂ : x₂.1 < k.1 + 1
        · simp only [h₁, ↓reduceDIte, h₂]
          exact g.1.2 (Fin.mk_le_mk.mpr hx)
        · simp only [h₁, ↓reduceDIte, h₂, Fin.le_last]
        · exact absurd hx (not_le_of_gt (by omega))
        · simp only [h₁, ↓reduceDIte, h₂, le_rfl])
      (fun x ↦ by
        by_cases hx : x.1 < k.1 + 1
        · have hlt : (g.1.1.unop ⟨x.1, hx⟩).1 < k.1 + 1 := (g.1.1.unop ⟨x.1, hx⟩).2
          simp only [hx, ↓reduceDIte, hlt]
          apply Fin.ext
          have h1 := idemO_apply_apply g ⟨x.1, hx⟩
          have hcast : (⟨(g.1.1.unop ⟨x.1, hx⟩).1, hlt⟩ : Fin (k.1 + 1)) =
              g.1.1.unop ⟨x.1, hx⟩ := Fin.ext rfl
          change (g.1.1.unop ⟨(g.1.1.unop ⟨x.1, hx⟩).1, hlt⟩).1 =
            (g.1.1.unop ⟨x.1, hx⟩).1
          rw [hcast]
          exact congrArg Fin.val h1
        · have hnot : ¬ (Fin.last n).1 < k.1 + 1 := by
            change ¬ n < k.1 + 1; omega
          simp only [hx, ↓reduceDIte, hnot])

private lemma idemSuccInvFun_inl (n : ℕ) (hn : 1 ≤ n) (g : IdemO n) (x : Fin (n + 1)) :
    (idemSuccInvFun n hn (Sum.inl g)).1.1.unop x =
      if hx : x.1 < n then (g.1.1.unop ⟨x.1, hx⟩).castSucc
      else (g.1.1.unop ⟨n - 1, by omega⟩).castSucc := rfl

private lemma idemSuccInvFun_inr_none (n : ℕ) (hn : 1 ≤ n) (x : Fin (n + 1)) :
    (idemSuccInvFun n hn (Sum.inr none)).1.1.unop x = Fin.last n := rfl

private lemma idemSuccInvFun_inr_some (n : ℕ) (hn : 1 ≤ n) (k : Fin n) (g : IdemO (k.1 + 1))
    (x : Fin (n + 1)) :
    (idemSuccInvFun n hn (Sum.inr (some ⟨k, g⟩))).1.1.unop x =
      if hx : x.1 < k.1 + 1 then ⟨(g.1.1.unop ⟨x.1, hx⟩).1, by omega⟩
      else Fin.last n := rfl

private lemma idemSucc_left_inv (n : ℕ) (hn : 1 ≤ n) (e : IdemO (n + 1)) :
    idemSuccInvFun n hn (idemSuccToFun n e) = e := by
  dsimp only [idemSuccToFun]
  split_ifs with hlast hi0
  · apply idemO_ext
    intro x
    rw [idemSuccInvFun_inr_none]
    have hS : (topPreimageFinset n e).Nonempty := topPreimageFinset_nonempty hlast
    have h0S : e.1.1.unop 0 = Fin.last n :=
      hi0 ▸ mem_topPreimageFinset_iff.mp (Finset.min'_mem _ hS)
    exact (le_antisymm (Fin.le_last _) (h0S ▸ e.1.2 (Fin.zero_le x))).symm
  · apply idemO_ext
    intro x
    rw [idemSuccInvFun_inr_some]
    have hS : (topPreimageFinset n e).Nonempty := topPreimageFinset_nonempty hlast
    set i := (topPreimageFinset n e).min' hS
    have hi_pos : 0 < i.1 := Nat.pos_of_ne_zero fun h ↦ hi0 (Fin.ext h)
    split_ifs with hx
    · rfl
    · have hnot : ¬ x.1 < i.1 - 1 + 1 := by
        change ¬ x.1 < ((topPreimageFinset n e).min' hS).1 - 1 + 1
        exact hx
      have hi_le : i.1 ≤ x.1 := by omega
      have hix : i ≤ x := Fin.mk_le_mk.mpr hi_le
      have hfi : e.1.1.unop i = Fin.last n := mem_topPreimageFinset_iff.mp (Finset.min'_mem _ hS)
      exact (le_antisymm (Fin.le_last _) (hfi ▸ e.1.2 hix)).symm
  · apply idemO_ext
    intro x
    rw [idemSuccInvFun_inl]
    by_cases hx : x.1 < n
    · simp only [hx, ↓reduceDIte]
      rfl
    · simp only [hx, ↓reduceDIte]
      have hxn : x.1 = n := by have := x.2; omega
      have hx_last : x = Fin.last n := Fin.ext hxn
      subst hx_last
      have hlt_last : (e.1.1.unop (Fin.last n)).1 < n :=
        Nat.lt_of_le_of_ne (by have := (e.1.1.unop (Fin.last n)).2; omega)
          (fun h ↦ hlast (Fin.ext h))
      let y : Fin (n + 1) := (⟨n - 1, by omega⟩ : Fin n).castSucc
      have hle1 : e.1.1.unop (Fin.last n) ≤ y := Fin.mk_le_mk.mpr (by
        change (e.1.1.unop (Fin.last n)).1 ≤ n - 1; omega)
      have hle2 : e.1.1.unop (e.1.1.unop (Fin.last n)) ≤ e.1.1.unop y := e.1.2 hle1
      rw [idemO_apply_apply e (Fin.last n)] at hle2
      have hle3 : e.1.1.unop y ≤ e.1.1.unop (Fin.last n) := e.1.2 (Fin.le_last y)
      exact (le_antisymm hle2 hle3).symm

private lemma idemSucc_right_inv (n : ℕ) (hn : 1 ≤ n)
    (x : IdemO n ⊕ Option (Σ k : Fin n, IdemO (k.1 + 1))) :
    idemSuccToFun n (idemSuccInvFun n hn x) = x := by
  rcases x with g | (_ | ⟨k, g⟩)
  · unfold idemSuccToFun
    have hnl : ¬ (Fin.last n).1 < n := by change ¬ n < n; omega
    have hlast : (idemSuccInvFun n hn (Sum.inl g)).1.1.unop (Fin.last n) ≠ Fin.last n := by
      rw [idemSuccInvFun_inl]
      simp only [hnl, ↓reduceDIte]
      intro h
      have hval := congrArg Fin.val h
      change (g.1.1.unop ⟨n - 1, by omega⟩).1 = n at hval
      have := (g.1.1.unop ⟨n - 1, by omega⟩).2
      omega
    simp only [hlast, ↓reduceDIte]
    congr 1
    apply idemO_ext
    intro y
    apply Fin.ext
    change ((idemSuccInvFun n hn (Sum.inl g)).1.1.unop y.castSucc).1 = (g.1.1.unop y).1
    rw [idemSuccInvFun_inl]
    have hy : y.castSucc.1 < n := y.2
    simp only [hy, ↓reduceDIte]
    rfl
  · unfold idemSuccToFun
    have hlast : (idemSuccInvFun n hn (Sum.inr none)).1.1.unop (Fin.last n) = Fin.last n :=
      idemSuccInvFun_inr_none n hn (Fin.last n)
    have hS := topPreimageFinset_nonempty hlast
    have hi0 : (topPreimageFinset n (idemSuccInvFun n hn (Sum.inr none))).min' hS = 0 := by
      apply le_antisymm
      · exact Finset.min'_le _ 0 (mem_topPreimageFinset_iff.mpr (idemSuccInvFun_inr_none n hn 0))
      · exact Fin.zero_le _
    simp only [hlast, ↓reduceDIte, hi0]
  · unfold idemSuccToFun
    have hnl : ¬ (Fin.last n).1 < k.1 + 1 := by change ¬ n < k.1 + 1; omega
    have hlast : (idemSuccInvFun n hn (Sum.inr (some ⟨k, g⟩))).1.1.unop (Fin.last n) =
        Fin.last n := by
      rw [idemSuccInvFun_inr_some]
      simp only [hnl, ↓reduceDIte]
    have hS := topPreimageFinset_nonempty hlast
    have hmin : (topPreimageFinset n (idemSuccInvFun n hn (Sum.inr (some ⟨k, g⟩)))).min' hS =
        ⟨k.1 + 1, by omega⟩ := by
      apply le_antisymm
      · apply Finset.min'_le
        rw [mem_topPreimageFinset_iff, idemSuccInvFun_inr_some]
        have hnk : ¬ (⟨k.1 + 1, by omega⟩ : Fin (n + 1)).1 < k.1 + 1 := by
          change ¬ k.1 + 1 < k.1 + 1; omega
        simp only [hnk, ↓reduceDIte]
      · apply Finset.le_min'
        intro y hy
        rw [mem_topPreimageFinset_iff, idemSuccInvFun_inr_some] at hy
        by_contra hlt
        have hylt : y.1 < k.1 + 1 := Fin.mk_lt_mk.mp (lt_of_not_ge hlt)
        simp only [hylt, ↓reduceDIte] at hy
        have hval := congrArg Fin.val hy
        change (g.1.1.unop ⟨y.1, hylt⟩).1 = n at hval
        have hlt2 := (g.1.1.unop ⟨y.1, hylt⟩).2
        omega
    have hi0 :
        (topPreimageFinset n (idemSuccInvFun n hn (Sum.inr (some ⟨k, g⟩)))).min' hS ≠ 0 := by
      rw [hmin]
      intro h
      have hval := congrArg Fin.val h
      change k.1 + 1 = 0 at hval
      omega
    simp only [hlast, ↓reduceDIte, hi0]
    congr 2
    set i := (topPreimageFinset n (idemSuccInvFun n hn (Sum.inr (some ⟨k, g⟩)))).min' hS
    have hk_eq : (⟨i.1 - 1, by have := i.2; omega⟩ : Fin n) = k := by
      apply Fin.ext
      have hval : i.1 = k.1 + 1 := congrArg Fin.val hmin
      change i.1 - 1 = k.1
      omega
    refine Sigma.ext hk_eq ?_
    have hsigma : ∀ {k₁ k₂ : Fin n} {g₁ : IdemO (k₁.1 + 1)} {g₂ : IdemO (k₂.1 + 1)}
        (hk : k₁ = k₂)
        (hg : ∀ j : Fin (k₁.1 + 1),
          (g₁.1.1.unop j).1 = (g₂.1.1.unop ⟨j.1, by omega⟩).1),
        HEq g₁ g₂ := by
      intro k₁ k₂ g₁ g₂ hk hg
      subst hk
      exact heq_of_eq (idemO_ext fun j ↦ Fin.ext (hg j))
    apply hsigma hk_eq
    intro j
    have hj : j.1 < k.1 + 1 := by
      have := j.2
      have hk1 : i.1 - 1 = k.1 := congrArg Fin.val hk_eq
      omega
    change ((idemSuccInvFun n hn (Sum.inr (some ⟨k, g⟩))).1.1.unop ⟨j.1, by omega⟩).1 =
      (g.1.1.unop ⟨j.1, hj⟩).1
    rw [idemSuccInvFun_inr_some]
    have hj' : (⟨j.1, by omega⟩ : Fin (n + 1)).1 < k.1 + 1 := hj
    simp only [hj', ↓reduceDIte]

private def idemSuccEquiv (n : ℕ) (hn : 1 ≤ n) :
    IdemO (n + 1) ≃ IdemO n ⊕ (Unit ⊕ Σ k : Fin n, IdemO (k.1 + 1)) :=
  let e1 : IdemO (n + 1) ≃ IdemO n ⊕ Option (Σ k : Fin n, IdemO (k.1 + 1)) :=
    Equiv.mk (idemSuccToFun n) (idemSuccInvFun n hn)
      (idemSucc_left_inv n hn) (idemSucc_right_inv n hn)
  let e2 : Option (Σ k : Fin n, IdemO (k.1 + 1)) ≃ Unit ⊕ Σ k : Fin n, IdemO (k.1 + 1) :=
    (Equiv.optionEquivSumPUnit _).trans (Equiv.sumComm _ _)
  e1.trans (Equiv.sumCongr (Equiv.refl _) e2)

private instance instFiniteIdemO (m : ℕ) : Finite (IdemO m) :=
  Finite.of_injective (fun e (x : Fin m) ↦ e.1.1.unop x) fun _ _ h ↦ idemO_ext (congrFun h)

/-- The number of idempotent elements in $O_n$ as a `Nat.card` identity:
$|E(O_n)| = F_{2n}$ for all $n \ge 1$. -/
theorem natCard_idempotents_orderPreservingMonoid (n : ℕ) (hn : 1 ≤ n) :
    Nat.card {e : orderPreservingMonoid n // IsIdempotentElem e} = Nat.fib (2 * n) := by
  have hstrong : ∀ m : ℕ, 1 ≤ m → Nat.card (IdemO m) = Nat.fib (2 * m) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      rcases eq_or_lt_of_le hm with rfl | hm2
      · have : Unique (IdemO 1) :=
          { default := ⟨1, one_mul 1⟩
            uniq := fun e ↦ idemO_ext fun x ↦ by
              fin_cases x; exact Subsingleton.elim _ _ }
        rw [Nat.card_unique]
        decide
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
        change Nat.card (IdemO (k + 1)) = Nat.fib (2 * (k + 1))
        have hk : 1 ≤ k := by omega
        have hcard := Nat.card_congr (idemSuccEquiv k hk)
        rw [Nat.card_sum, Nat.card_sum, Nat.card_unique (α := Unit), Nat.card_sigma] at hcard
        have ih_k := ih k (Nat.lt_succ_self k) hk
        have ih_fin : ∀ i : Fin k, Nat.card (IdemO (i.1 + 1)) = Nat.fib (2 * (i.1 + 1)) :=
          fun i ↦ ih (i.1 + 1) (by omega) (by omega)
        rw [ih_k, Finset.sum_congr rfl (fun i _ ↦ ih_fin i)] at hcard
        have hsum_fin : 1 + ∑ i : Fin k, Nat.fib (2 * (i.1 + 1)) =
            (∑ j ∈ Finset.range (k + 1), Nat.fib (2 * j)) + 1 := by
          rw [add_comm 1 _, Fin.sum_univ_eq_sum_range (fun j ↦ Nat.fib (2 * (j + 1)))]
          have hshift : ∑ j ∈ Finset.range (k + 1), Nat.fib (2 * j) =
              Nat.fib 0 + ∑ j ∈ Finset.range k, Nat.fib (2 * (j + 1)) := by
            rw [Finset.sum_range_succ']
            simp only [mul_zero, Nat.fib_zero, zero_add, add_zero]
          rw [hshift, Nat.fib_zero, zero_add]
        rw [hcard, hsum_fin, sum_fib_even]
        have hpos : 1 ≤ Nat.fib (2 * k + 1) := Nat.fib_pos.mpr (by omega)
        have hfib : Nat.fib (2 * (k + 1)) = Nat.fib (2 * k) + Nat.fib (2 * k + 1) := by
          rw [show 2 * (k + 1) = 2 * k + 2 by omega, Nat.fib_add_two]
        omega
  exact hstrong n hn

/-- The number of idempotent elements in $O_n$ as a `Fintype.card` identity:
$|E(O_n)| = F_{2n}$ for all $n \ge 1$. -/
theorem card_idempotents_orderPreservingMonoid (n : ℕ) (hn : 1 ≤ n)
    [Fintype {e : orderPreservingMonoid n // IsIdempotentElem e}] :
    Fintype.card {e : orderPreservingMonoid n // IsIdempotentElem e} = Nat.fib (2 * n) := by
  rw [← Nat.card_eq_fintype_card, natCard_idempotents_orderPreservingMonoid n hn]

end IdempotentCount

section IdempotentGeneration

private def eDown (n : ℕ) (m : ℕ) (hm : m + 1 < n) : orderPreservingMonoid n where
  val := MulOpposite.op (fun x : Fin n ↦ if x.1 = m + 1 then ⟨m, by omega⟩ else x)
  property := fun x y hxy ↦ by
    change (if x.1 = m + 1 then (⟨m, by omega⟩ : Fin n) else x) ≤
      (if y.1 = m + 1 then (⟨m, by omega⟩ : Fin n) else y)
    by_cases hx : x.1 = m + 1 <;> by_cases hy : y.1 = m + 1
    · simp [hx, hy]
    · simp only [hx, ↓reduceIte, hy]
      exact Fin.mk_le_mk.mpr (by have : x.1 ≤ y.1 := hxy; omega)
    · simp only [hx, ↓reduceIte, hy]
      exact Fin.mk_le_mk.mpr (by have : x.1 ≤ y.1 := hxy; omega)
    · simp [hx, hy, hxy]

private lemma isIdempotentElem_eDown (n : ℕ) (m : ℕ) (hm : m + 1 < n) :
    IsIdempotentElem (eDown n m hm) := by
  apply Subtype.ext
  apply MulOpposite.unop_injective
  refine funext fun x ↦ ?_
  apply Fin.ext
  change (if (if x.1 = m + 1 then (⟨m, by omega⟩ : Fin n) else x).1 = m + 1 then
    (⟨m, by omega⟩ : Fin n) else (if x.1 = m + 1 then ⟨m, by omega⟩ else x)).1 =
    (if x.1 = m + 1 then (⟨m, by omega⟩ : Fin n) else x).1
  by_cases hx : x.1 = m + 1
  · simp [hx]
  · simp [hx]

private lemma regressive_mem_closure_idempotents (n : ℕ) :
    ∀ (d : ℕ) (a : orderPreservingMonoid n),
      (∀ x : Fin n, a.1.unop x ≤ x) →
      (∑ x : Fin n, (x.1 - (a.1.unop x).1)) = d →
      a ∈ Subsemigroup.closure {e : orderPreservingMonoid n | IsIdempotentElem e} := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro a hreg hsum
    by_cases hid : a = 1
    · subst hid
      exact Subsemigroup.subset_closure (one_mul (1 : orderPreservingMonoid n))
    · have hex : ∃ x : Fin n, a.1.unop x < x := by
        by_contra hno
        push Not at hno
        apply hid
        apply Subtype.ext
        apply MulOpposite.unop_injective
        exact funext fun x ↦ le_antisymm (hreg x) (hno x)
      let S : Finset (Fin n) := Finset.univ.filter fun x ↦ a.1.unop x < x
      have hS : S.Nonempty := by
        obtain ⟨x, hx⟩ := hex
        exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
      let x₀ : Fin n := S.max' hS
      have hx₀_lt : a.1.unop x₀ < x₀ := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
      let m : ℕ := (a.1.unop x₀).1
      have hm_lt : m + 1 < n := by
        have h1 : m < x₀.1 := hx₀_lt
        have h2 := x₀.2
        omega
      let gfun : Fin n → Fin n := fun x ↦ if x = x₀ then ⟨m + 1, by omega⟩ else a.1.unop x
      have hg_mono : Monotone gfun := fun x y hxy ↦ by
        by_cases hx : x = x₀ <;> by_cases hy : y = x₀
        · simp [gfun, hx, hy]
        · rw [hx]
          have hlt : x₀ < y := lt_of_le_of_ne (hx ▸ hxy) (Ne.symm hy)
          have hy_not : y ∉ S := fun hmem ↦ absurd (Finset.le_max' S y hmem) (not_le_of_gt hlt)
          have hyeq : a.1.unop y = y := by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hy_not
            exact le_antisymm (hreg y) hy_not
          simp only [gfun, ↓reduceIte, hy, hyeq]
          exact Fin.mk_le_mk.mpr
            (by have h1 : m < x₀.1 := hx₀_lt; have h2 : x₀.1 < y.1 := hlt; omega)
        · rw [hy]
          simp only [gfun, hx, ↓reduceIte]
          have hle : a.1.unop x ≤ a.1.unop x₀ := a.2 (hy ▸ hxy)
          exact Fin.mk_le_mk.mpr (Nat.le_succ_of_le hle)
        · simp only [gfun, hx, ↓reduceIte, hy]
          exact a.2 hxy
      let g : orderPreservingMonoid n := ⟨MulOpposite.op gfun, hg_mono⟩
      have hg_reg : ∀ x : Fin n, g.1.unop x ≤ x := fun x ↦ by
        change gfun x ≤ x
        by_cases hx : x = x₀
        · rw [hx]
          simp only [gfun, ↓reduceIte]
          exact Fin.mk_le_mk.mpr hx₀_lt
        · simp only [gfun, hx, ↓reduceIte]
          exact hreg x
      have hg_sum_lt : ∑ x : Fin n, (x.1 - (g.1.unop x).1) < d := by
        rw [← hsum]
        apply Finset.sum_lt_sum
        · intro x _
          by_cases hx : x = x₀
          · rw [hx]
            have hgx₀ : g.1.unop x₀ = ⟨m + 1, hm_lt⟩ := by
              change (if x₀ = x₀ then ⟨m + 1, hm_lt⟩ else a.1.unop x₀) =
                ⟨m + 1, hm_lt⟩
              simp only [↓reduceIte]
            rw [hgx₀]
            change x₀.1 - (m + 1) ≤ x₀.1 - m
            omega
          · have hgx : g.1.unop x = a.1.unop x := by
              change (if x = x₀ then ⟨m + 1, hm_lt⟩ else a.1.unop x) = a.1.unop x
              simp only [hx, ↓reduceIte]
            rw [hgx]
        · refine ⟨x₀, Finset.mem_univ _, ?_⟩
          have hgx₀ : g.1.unop x₀ = ⟨m + 1, hm_lt⟩ := by
            change (if x₀ = x₀ then ⟨m + 1, hm_lt⟩ else a.1.unop x₀) = ⟨m + 1, hm_lt⟩
            simp only [↓reduceIte]
          rw [hgx₀]
          change x₀.1 - (m + 1) < x₀.1 - m
          have h1 : m < x₀.1 := hx₀_lt
          omega
      have hg_mem := ih _ hg_sum_lt g hg_reg rfl
      have he_mem : eDown n m hm_lt ∈
          Subsemigroup.closure {e : orderPreservingMonoid n | IsIdempotentElem e} :=
        Subsemigroup.subset_closure (isIdempotentElem_eDown n m hm_lt)
      have ha_eq : a = g * eDown n m hm_lt := by
        apply Subtype.ext
        apply MulOpposite.unop_injective
        refine funext fun x ↦ ?_
        change a.1.unop x =
          (if (gfun x).1 = m + 1 then (⟨m, by omega⟩ : Fin n) else gfun x)
        rcases lt_trichotomy x x₀ with hx_lt | rfl | hx_gt
        · have hx_ne : x ≠ x₀ := hx_lt.ne
          have hle : (a.1.unop x).1 ≤ m := a.2 hx_lt.le
          have hne : (a.1.unop x).1 ≠ m + 1 := by omega
          simp [gfun, hx_ne, hne]
        · simp [gfun, m]
        · have hx_ne : x ≠ x₀ := hx_gt.ne'
          have hx_not : x ∉ S :=
            fun hmem ↦ absurd (Finset.le_max' S x hmem) (not_le_of_gt hx_gt)
          have hxeq : a.1.unop x = x := by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hx_not
            exact le_antisymm (hreg x) hx_not
          have hne : (a.1.unop x).1 ≠ m + 1 := by
            rw [hxeq]
            have h1 : m < x₀.1 := hx₀_lt
            have h2 : x₀.1 < x.1 := hx_gt
            omega
          simp [gfun, hx_ne, hne]
      rw [ha_eq]
      exact Subsemigroup.mul_mem _ hg_mem he_mem

private def revConj {n : ℕ} (a : orderPreservingMonoid n) : orderPreservingMonoid n where
  val := MulOpposite.op (fun x : Fin n ↦ (a.1.unop x.rev).rev)
  property := fun _ _ hxy ↦ Fin.rev_le_rev.mpr (a.2 (Fin.rev_le_rev.mpr hxy))

private lemma revConj_revConj {n : ℕ} (a : orderPreservingMonoid n) :
    revConj (revConj a) = a := by
  apply Subtype.ext
  apply MulOpposite.unop_injective
  refine funext fun x ↦ ?_
  change ((a.1.unop x.rev.rev).rev).rev = a.1.unop x
  simp only [Fin.rev_rev]

private lemma revConj_mul {n : ℕ} (a b : orderPreservingMonoid n) :
    revConj (a * b) = revConj a * revConj b := by
  apply Subtype.ext
  apply MulOpposite.unop_injective
  refine funext fun x ↦ ?_
  change (b.1.unop (a.1.unop x.rev)).rev = (b.1.unop ((a.1.unop x.rev).rev.rev)).rev
  simp only [Fin.rev_rev]

private lemma revConj_mem_closure_idempotents {n : ℕ} {a : orderPreservingMonoid n}
    (ha : a ∈ Subsemigroup.closure {e : orderPreservingMonoid n | IsIdempotentElem e}) :
    revConj a ∈ Subsemigroup.closure {e : orderPreservingMonoid n | IsIdempotentElem e} := by
  induction ha using Subsemigroup.closure_induction with
  | mem e he =>
    refine Subsemigroup.subset_closure ?_
    change revConj e * revConj e = revConj e
    rw [← revConj_mul, he.eq]
  | mul _ _ _ _ ih₁ ih₂ =>
    rw [revConj_mul]
    exact Subsemigroup.mul_mem _ ih₁ ih₂

/-- Howie's theorem: $O_n$ is generated as a semigroup by its idempotents. -/
theorem closure_idempotents_orderPreservingMonoid (n : ℕ) :
    Subsemigroup.closure {e : orderPreservingMonoid n | IsIdempotentElem e} = ⊤ := by
  rw [Subsemigroup.eq_top_iff']
  intro a
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have ha : a = 1 := Subtype.ext (MulOpposite.unop_injective (funext fun x ↦ x.elim0))
    rw [ha]
    exact Subsemigroup.subset_closure (one_mul (1 : orderPreservingMonoid 0))
  · have : NeZero n := ⟨hn.ne'⟩
    let f : Fin n → Fin n := a.1.unop
    have hf : Monotone f := a.2
    let hfun : Fin n → Fin n := fun x ↦ min x (f x)
    have hh_mono : Monotone hfun := fun x y hxy ↦ min_le_min hxy (hf hxy)
    let h : orderPreservingMonoid n := ⟨MulOpposite.op hfun, hh_mono⟩
    have hh_reg : ∀ x : Fin n, h.1.unop x ≤ x := fun x ↦ min_le_left x (f x)
    have hh_mem : h ∈ Subsemigroup.closure {e : orderPreservingMonoid n | IsIdempotentElem e} :=
      regressive_mem_closure_idempotents n _ h hh_reg rfl
    let gfun : Fin n → Fin n := fun y ↦
      y ⊔ Finset.sup (Finset.univ.filter fun x ↦ hfun x ≤ y) f
    have hg_mono : Monotone gfun := fun y₁ y₂ hy ↦ by
      apply sup_le_sup hy
      apply Finset.sup_mono
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hx.trans hy
    let g : orderPreservingMonoid n := ⟨MulOpposite.op gfun, hg_mono⟩
    have hg_ext : ∀ y : Fin n, y ≤ g.1.unop y := fun y ↦ le_sup_left
    have hrev_reg : ∀ x : Fin n, (revConj g).1.unop x ≤ x := fun x ↦ by
      change (g.1.unop x.rev).rev ≤ x
      rw [← Fin.rev_rev x, Fin.rev_le_rev, Fin.rev_rev]
      exact hg_ext x.rev
    have hrev_mem := regressive_mem_closure_idempotents n _ (revConj g) hrev_reg rfl
    have hg_mem :
        g ∈ Subsemigroup.closure {e : orderPreservingMonoid n | IsIdempotentElem e} := by
      rw [← revConj_revConj g]
      exact revConj_mem_closure_idempotents hrev_mem
    have ha_eq : a = h * g := by
      apply Subtype.ext
      apply MulOpposite.unop_injective
      refine funext fun x₀ ↦ ?_
      change f x₀ = gfun (hfun x₀)
      apply le_antisymm
      · refine le_sup_of_le_right ?_
        apply Finset.le_sup
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, le_rfl]
      · refine sup_le (min_le_right x₀ (f x₀)) ?_
        apply Finset.sup_le
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        rcases le_total x (f x) with hxf | hfx
        · have hx_eq : hfun x = x := min_eq_left hxf
          rw [hx_eq] at hx
          exact hf (hx.trans (min_le_left x₀ (f x₀)))
        · have hx_eq : hfun x = f x := min_eq_right hfx
          rw [hx_eq] at hx
          exact hx.trans (min_le_right x₀ (f x₀))
    rw [ha_eq]
    exact Subsemigroup.mul_mem _ hh_mem hg_mem

end IdempotentGeneration

end Papers.arxiv_2611_20987

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jae Oh Woo, "Rényi stability of $B_h$ sets:
   a two-order phase diagram and sharp deletion principles", arXiv:2609.23922,
   https://arxiv.org/abs/2609.23922. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.HigherSidon
public import PaperLib.InformationTheory.Renyi.Entropy

import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Rényi Stability of $B_h$ Sets: Core Definitions and Data Processing Inequalities

This module formalizes the core probabilistic, information-theoretic, and additive-combinatorial
definitions and discrete data processing inequalities from Jae Oh Woo's paper *"Rényi stability
of $B_h$ sets: a two-order phase diagram and sharp deletion principles"* (`arXiv:2609.23922`).

## Main declarations

* `Papers.arxiv_2609_23922.tupleToSym`, `Papers.arxiv_2609_23922.iidTuplePMF`,
  `Papers.arxiv_2609_23922.multisetLaw`, `Papers.arxiv_2609_23922.tupleMultiplicity`,
  `Papers.arxiv_2609_23922.symSum`, `Papers.arxiv_2609_23922.sumLaw`:
  unordered $h$-multiset laws $U_h$, realization multiplicities $\nu_u$, and sum laws $S_h$.
* `Papers.arxiv_2609_23922.powerSum`, `Papers.arxiv_2609_23922.realPowerSum`,
  `Papers.arxiv_2609_23922.renyiMoment`, `Papers.arxiv_2609_23922.realRenyiMoment`,
  `Papers.arxiv_2609_23922.renyiEntropy`,
  `Papers.arxiv_2609_23922.RenyiDeficitWellDefined`,
  `Papers.arxiv_2609_23922.renyiDeficit`, `Papers.arxiv_2609_23922.listDeficit`,
  `Papers.arxiv_2609_23922.listSidonDeficit`:
  power sums $P_r(p)$, Rényi moments $M_\alpha(q)$, Rényi entropies $H_\alpha(q)$, Rényi coarsening
  deficits $\Delta_{\alpha,\pi}(X)$, and $g$-list deficits $\Delta^{[g]}_{\alpha,f}(X)$ and
  $\Delta^{[g]}_{\alpha,h}(X)$.
* `Papers.arxiv_2609_23922.IsAdmissible`, `Papers.arxiv_2609_23922.deletionCostOn`,
  `Papers.arxiv_2609_23922.sidonDeletionCost`, `Papers.arxiv_2609_23922.maxSidonSubcard`,
  `Papers.arxiv_2609_23922.uniformFinsetPMF`,
  `Papers.arxiv_2609_23922.extremalListStability`,
  `Papers.arxiv_2609_23922.extremalListStabilityZ`,
  `Papers.arxiv_2609_23922.phaseExponent`:
  $(f, g)$-admissibility, deletion costs $\delta_{f,g}(X)$ and $\delta_{h,g}(X)$, largest
  $B_h[g]$-subset cardinality $b_{h,g}(A)$, extremal stability moduli
  $\Phi^{[g]}_{\alpha,\beta,D,h}(C)$ and $\Phi^{\mathbb{Z},[g]}_{\alpha,\beta,D,h}(C)$, and the
  subcritical phase exponent $\Theta_h(\alpha, \beta)$.
* Discrete data processing inequalities and chain rule (`renyiMoment_map_le_of_lt_one`,
  `le_renyiMoment_map_of_one_lt`, `pmfShannonEntropy_eq_add_cond`, `pmfShannonEntropy_map_le`,
  `pmfRenyiEntropy_map_le`, `pmfShannonEntropy_multisetLaw_le_mul`).

## Source correspondence

* `\label{sec:intro}` and `\label{sec:prelim}` (definitions and discrete DPI) of
  `arXiv:2609.23922`; the preliminary moment, deficit, and zero-deficit propositions are
  formalized in `Papers.arxiv_2609_23922.Prelim`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators ENNReal
open Finset

namespace Papers.arxiv_2609_23922

private lemma ennreal_tsum_prod' {α β : Type*} (f : α × β → ℝ≥0∞) :
    (∑' p : α × β, f p) = ∑' (a) (b), f (a, b) := tsum_prod'

private lemma ennreal_tsum_mul_tsum {α β : Type*} (f : α → ℝ≥0∞) (g : β → ℝ≥0∞) :
    (∑' a, f a) * (∑' b, g b) = ∑' p : α × β, f p.1 * g p.2 := by
  rw [ennreal_tsum_prod', ← ENNReal.tsum_mul_right]
  exact tsum_congr fun a ↦ ENNReal.tsum_mul_left.symm

private lemma ennreal_tsum_add {α : Type*} (f g : α → ℝ≥0∞) :
    (∑' a, (f a + g a)) = ∑' a, f a + ∑' a, g a :=
  Summable.tsum_add CompleteLattice.summable CompleteLattice.summable

private lemma ennreal_tsum_le_tsum {α : Type*} {f g : α → ℝ≥0∞} (h : ∀ a, f a ≤ g a) :
    (∑' a, f a) ≤ ∑' a, g a :=
  CompleteLattice.summable.tsum_le_tsum h CompleteLattice.summable

private lemma ennreal_tsum_ite_eq {α : Type*} (a : α) (f : α → ℝ≥0∞)
    (d : ∀ _x, Decidable (_x = a)) :
    (∑' x, @ite _ (x = a) (d x) (f x) 0) = f a :=
  (tsum_eq_single a fun _x hx ↦ ite_eq_right hx).trans (ite_eq_left rfl)

/-! ### Multiset and Sum Laws -/

section MultisetAndSumLaws

/-- Map an ordered $h$-tuple `a : Fin h → G` to its underlying unordered $h$-multiset
`Sym G h`. -/
def tupleToSym (h : ℕ) {G : Type*} (a : Fin h → G) : Sym G h := ⟨↑(List.ofFn a), by simp⟩

/-- Definitional unfolding of `tupleToSym`. -/
theorem tupleToSym_def (h : ℕ) {G : Type*} (a : Fin h → G) :
    tupleToSym h a = ⟨↑(List.ofFn a), by simp⟩ := rfl

@[simp, grind =]
theorem tupleToSym_coe (h : ℕ) {G : Type*} (a : Fin h → G) :
    ((tupleToSym h a : Sym G h) : Multiset G) = ↑(List.ofFn a) := rfl

@[simp, grind =]
theorem mem_tupleToSym_iff {h : ℕ} {G : Type*} (a : Fin h → G) (x : G) :
    x ∈ tupleToSym h a ↔ ∃ i, a i = x := by simp [tupleToSym]

@[simp]
theorem tupleToSym_zero {G : Type*} (a : Fin 0 → G) : tupleToSym 0 a = Sym.nil :=
  Sym.eq_nil_of_card_zero _

theorem tupleToSym_cons {h : ℕ} {G : Type*} (x : G) (a : Fin h → G) :
    tupleToSym (h + 1) (Fin.cons x a) = x ::ₛ tupleToSym h a := by
  apply Sym.ext; change (↑(List.ofFn (Fin.cons x a)) : Multiset G) = x ::ₘ ↑(List.ofFn a)
  rw [List.ofFn_cons, Multiset.cons_coe]

/-- Equivalence splitting `Fin (h + 1) → G` into head coordinate and tail tuple. -/
def finConsEquiv (G : Type*) (h : ℕ) : G × (Fin h → G) ≃ (Fin (h + 1) → G) where
  toFun x := Fin.cons x.1 x.2
  invFun a := (a 0, fun i : Fin h ↦ a i.succ)
  left_inv x := by ext <;> simp
  right_inv a := by ext i; refine Fin.cases rfl (fun _ ↦ rfl) i

@[simp, grind =]
theorem finConsEquiv_apply (G : Type*) (h : ℕ) (x : G × (Fin h → G)) :
    finConsEquiv G h x = Fin.cons x.1 x.2 := rfl

/-- The joint law of $h$ independent copies $(X_1, \dots, X_h)$ drawn from `p : PMF G`,
constructed recursively from `PMF.pure` and `PMF.prod`. -/
noncomputable def iidTuplePMF {G : Type*} (p : PMF G) : ∀ h : ℕ, PMF (Fin h → G)
  | 0 => PMF.pure Fin.elim0
  | h + 1 => (p.prod (iidTuplePMF p h)).map (fun x ↦ Fin.cons x.1 x.2)

/-- Definitional unfolding of `iidTuplePMF`. -/
theorem iidTuplePMF_def {G : Type*} (p : PMF G) (h : ℕ) :
    iidTuplePMF p h = match h with
      | 0 => PMF.pure Fin.elim0
      | k + 1 => (p.prod (iidTuplePMF p k)).map (fun x ↦ Fin.cons x.1 x.2) := by cases h <;> rfl

@[simp]
theorem iidTuplePMF_zero {G : Type*} (p : PMF G) :
    iidTuplePMF p 0 = PMF.pure Fin.elim0 := rfl

@[simp]
theorem iidTuplePMF_succ {G : Type*} (p : PMF G) (h : ℕ) :
    iidTuplePMF p (h + 1) = (p.prod (iidTuplePMF p h)).map (fun x ↦ Fin.cons x.1 x.2) := rfl

@[simp, grind =]
theorem iidTuplePMF_apply {G : Type*} (p : PMF G) (h : ℕ) (a : Fin h → G) :
    iidTuplePMF p h a = ∏ i, p (a i) := by
  induction h with
  | zero => obtain rfl : a = Fin.elim0 := Subsingleton.elim _ _; simp [iidTuplePMF]
  | succ h ih =>
    classical
    have ha : a = Fin.cons (a 0) (fun i : Fin h ↦ a i.succ) :=
      ((finConsEquiv G h).right_inv a).symm
    rw [iidTuplePMF, PMF.map_apply]
    refine (tsum_eq_single (a 0, fun i : Fin h ↦ a i.succ) fun x hx ↦ ?_).trans ?_
    · exact ite_eq_right fun hax ↦
        False.elim (hx ((finConsEquiv G h).injective (hax.symm.trans ha)))
    · rw [ite_eq_left ha, PMF.prod_apply, ih, Fin.prod_univ_succ]

@[grind =]
theorem mem_support_iidTuplePMF_iff {G : Type*} (p : PMF G) (h : ℕ) (a : Fin h → G) :
    a ∈ (iidTuplePMF p h).support ↔ ∀ i, a i ∈ p.support := by
  simp [PMF.mem_support_iff, Finset.prod_ne_zero_iff]

/-- The induced probability mass function of the unordered random $h$-multiset
$U_h = \{X_1, \dots, X_h\}$ on `Sym G h`. -/
noncomputable def multisetLaw {G : Type*} (p : PMF G) (h : ℕ) : PMF (Sym G h) :=
  (iidTuplePMF p h).map (tupleToSym h)

/-- Definitional unfolding of `multisetLaw`. -/
theorem multisetLaw_def {G : Type*} (p : PMF G) (h : ℕ) :
    multisetLaw p h = (iidTuplePMF p h).map (tupleToSym h) := rfl

/-- The number $\nu_u$ of ordered $h$-tuples in `Fin h → G` whose underlying unordered multiset
is `u : Sym G h`. -/
noncomputable def tupleMultiplicity {G : Type*} {h : ℕ} (u : Sym G h) : ℕ :=
  Nat.card { a : Fin h → G // tupleToSym h a = u }

/-- Definitional unfolding of `tupleMultiplicity`. -/
theorem tupleMultiplicity_def {G : Type*} {h : ℕ} (u : Sym G h) :
    tupleMultiplicity u = Nat.card { a : Fin h → G // tupleToSym h a = u } := rfl

private lemma finite_tupleFiber {G : Type*} {h : ℕ} (u : Sym G h) :
    Finite { a : Fin h → G // tupleToSym h a = u } := by
  classical
  let l : List G := Quotient.out (u : Multiset G)
  exact Finite.of_injective
    (fun a : { a : Fin h → G // tupleToSym h a = u } ↦
      (⟨List.ofFn a.1, List.mem_toFinset.mpr (List.mem_permutations.mpr
        (Multiset.coe_eq_coe.mp ((congrArg Sym.toMultiset a.2).trans (Quotient.out_eq _).symm)))⟩ :
        { x : List G // x ∈ l.permutations.toFinset }))
    fun a b hab ↦ Subtype.ext (List.ofFn_injective (Subtype.mk.inj hab))

/-- Every $h$-multiset `u : Sym G h` is realized by at least one ordered $h$-tuple, so
`1 ≤ tupleMultiplicity u`. -/
theorem tupleMultiplicity_pos {G : Type*} {h : ℕ} (u : Sym G h) : 1 ≤ tupleMultiplicity u := by
  have : Finite { a : Fin h → G // tupleToSym h a = u } := finite_tupleFiber u
  let l : List G := Quotient.out (u : Multiset G)
  have hl_coe : (l : Multiset G) = (u : Multiset G) := Quotient.out_eq _
  have hl_len : l.length = h := (congrArg Multiset.card hl_coe).trans u.2
  let a : Fin h → G := fun i ↦ l[i.cast hl_len.symm]
  have ha_eq : tupleToSym h a = u := by
    apply Sym.ext; change (↑(List.ofFn a) : Multiset G) = (u : Multiset G)
    rw [← hl_coe, Multiset.coe_eq_coe]
    exact List.Perm.of_eq (List.ext_get (l₁ := List.ofFn a) (l₂ := l) (by simp [hl_len])
      fun i _ _ ↦ by simp [a])
  have : Nonempty { a : Fin h → G // tupleToSym h a = u } := ⟨⟨a, ha_eq⟩⟩; exact Nat.card_pos

/-- Every $h$-multiset `u : Sym G h` has at most $h!$ ordered $h$-tuple realizations. -/
theorem tupleMultiplicity_le_factorial {G : Type*} {h : ℕ} (u : Sym G h) :
    tupleMultiplicity u ≤ h.factorial := by
  classical
  have : Finite { a : Fin h → G // tupleToSym h a = u } := finite_tupleFiber u
  let l : List G := Quotient.out (u : Multiset G)
  have hl_coe : (l : Multiset G) = (u : Multiset G) := Quotient.out_eq _
  have hl_len : l.length = h := (congrArg Multiset.card hl_coe).trans u.2
  let f : { a : Fin h → G // tupleToSym h a = u } →
      { x : List G // x ∈ l.permutations.toFinset } :=
    fun a ↦ ⟨List.ofFn a.1, List.mem_toFinset.mpr (List.mem_permutations.mpr
      (Multiset.coe_eq_coe.mp ((congrArg Sym.toMultiset a.2).trans hl_coe.symm)))⟩
  calc tupleMultiplicity u = Nat.card { a : Fin h → G // tupleToSym h a = u } := rfl
    _ ≤ Nat.card { x : List G // x ∈ l.permutations.toFinset } :=
        Nat.card_le_card_of_injective f fun a b hab ↦
          Subtype.ext (List.ofFn_injective (Subtype.mk.inj hab))
    _ = l.permutations.toFinset.card := Nat.card_eq_fintype_card.trans (Fintype.card_coe _)
    _ ≤ l.permutations.length := List.toFinset_card_le _
    _ = h.factorial := by rw [List.length_permutations, hl_len]

/-- Explicit cons normal form for `tupleToSym 2 a`. -/
theorem tupleToSym_two {G : Type*} (a : Fin 2 → G) :
    tupleToSym 2 a = a 0 ::ₛ a 1 ::ₛ Sym.nil := by
  apply Sym.ext; change (↑(List.ofFn a) : Multiset G) = a 0 ::ₘ a 1 ::ₘ 0
  rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]; rfl

@[simp]
theorem tupleMultiplicity_two_diag {G : Type*} (x : G) :
    tupleMultiplicity (x ::ₛ x ::ₛ Sym.nil) = 1 := by
  have : Subsingleton { a : Fin 2 → G // tupleToSym 2 a = x ::ₛ x ::ₛ Sym.nil } :=
    ⟨fun a b ↦ Subtype.ext (funext fun i ↦ by
      have ha := (mem_tupleToSym_iff a.1 (a.1 i)).mpr ⟨i, rfl⟩
      have hb := (mem_tupleToSym_iff b.1 (b.1 i)).mpr ⟨i, rfl⟩
      rw [a.2] at ha; rw [b.2] at hb
      simp only [Sym.mem_cons, Sym.notMem_nil, or_false, or_self] at ha hb; exact ha.trans hb.symm)⟩
  have : Nonempty { a : Fin 2 → G // tupleToSym 2 a = x ::ₛ x ::ₛ Sym.nil } :=
    ⟨⟨fun _ ↦ x, tupleToSym_two _⟩⟩
  exact Nat.card_unique

/-- Equality of unordered $2$-multisets `a ::ₛ b ::ₛ Sym.nil = x ::ₛ y ::ₛ Sym.nil` decomposes
into the two coordinate permutations. -/
theorem sym_two_eq_cases {G : Type*} {a b x y : G}
    (h : (a ::ₛ b ::ₛ Sym.nil : Sym G 2) = x ::ₛ y ::ₛ Sym.nil) :
    (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
  have hm : (a ::ₘ {b} : Multiset G) = x ::ₘ {y} := by
    simpa [Sym.coe_cons, Sym.coe_nil] using congrArg Sym.toMultiset h
  rw [Multiset.cons_eq_cons] at hm; rcases hm with ⟨ha, hb⟩ | ⟨_, u, hu1, hu2⟩
  · exact Or.inl ⟨ha, Multiset.singleton_inj.mp hb⟩
  · have hcard : u.card = 0 := by simpa using congrArg Multiset.card hu1
    rw [Multiset.card_eq_zero.mp hcard] at hu1 hu2
    exact Or.inr ⟨(Multiset.singleton_inj.mp hu2).symm, Multiset.singleton_inj.mp hu1⟩

@[simp]
theorem tupleMultiplicity_two_ne {G : Type*} {x y : G} (hxy : x ≠ y) :
    tupleMultiplicity (x ::ₛ y ::ₛ Sym.nil) = 2 := by
  let S := { a : Fin 2 → G // tupleToSym 2 a = x ::ₛ y ::ₛ Sym.nil }
  let f : Bool → S := fun b ↦ if b then ⟨![x, y], tupleToSym_two ![x, y]⟩
    else ⟨![y, x], (tupleToSym_two ![y, x]).trans (Sym.cons_swap y x Sym.nil)⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun b₁ b₂ hb ↦ ?_, fun ⟨a, ha⟩ ↦ ?_⟩
    · cases b₁ <;> cases b₂ <;> simp only [f] at hb
      · rfl
      · exact False.elim (hxy.symm (congrFun (Subtype.mk.inj hb) 0))
      · exact False.elim (hxy (congrFun (Subtype.mk.inj hb) 0))
      · rfl
    · rcases sym_two_eq_cases ((tupleToSym_two a).symm.trans ha) with ⟨h0, h1'⟩ | ⟨h0, h1'⟩
      · refine ⟨true, Subtype.ext (funext fun i ↦ ?_)⟩; fin_cases i <;> simp [f, h0, h1']
      · refine ⟨false, Subtype.ext (funext fun i ↦ ?_)⟩; fin_cases i <;> simp [f, h0, h1']
  have : Fintype S := Fintype.ofBijective f hbij
  rw [tupleMultiplicity_def, Nat.card_eq_fintype_card, ← Fintype.card_of_bijective hbij,
    Fintype.card_bool]

/-- Sum of a constant over all ordered $h$-tuples in the fibre of `u : Sym G h`. -/
theorem tsum_tupleFiber_const {G : Type*} {h : ℕ} (u : Sym G h)
    (d : ∀ a : Fin h → G, Decidable (tupleToSym h a = u)) (c : ℝ≥0∞) :
    (∑' a : Fin h → G, @ite _ (tupleToSym h a = u) (d a) c 0) =
      (tupleMultiplicity u : ℝ≥0∞) * c := by
  have : Finite { a : Fin h → G // tupleToSym h a = u } := finite_tupleFiber u
  let instF : Fintype { a : Fin h → G // tupleToSym h a = u } := Fintype.ofFinite _
  let s : Finset (Fin h → G) := (@Finset.univ _ instF).map ⟨Subtype.val, Subtype.val_injective⟩
  have hsum : (∑' a : Fin h → G, @ite _ (tupleToSym h a = u) (d a) c 0) =
      ∑ a ∈ s, @ite _ (tupleToSym h a = u) (d a) c 0 :=
    tsum_eq_sum fun a ha ↦ by
      by_cases hau : tupleToSym h a = u
      · exact False.elim (ha (Finset.mem_map.mpr ⟨⟨a, hau⟩, @Finset.mem_univ _ instF _, rfl⟩))
      · simp [hau]
  have hcongr : (∑ a ∈ s, @ite _ (tupleToSym h a = u) (d a) c 0) = ∑ _a ∈ s, c := by
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    obtain ⟨⟨a', ha'⟩, _, rfl⟩ := Finset.mem_map.mp ha; simp [ha']
  rw [hsum, hcongr, Finset.sum_const, Finset.card_map, @Finset.card_univ _ instF, nsmul_eq_mul,
    tupleMultiplicity_def, @Nat.card_eq_fintype_card _ instF]

/-- Product of `f` over the underlying multiset of `tupleToSym h a`. -/
theorem prod_tupleToSym {G : Type*} {h : ℕ} (f : G → ℝ≥0∞) (a : Fin h → G) :
    ((tupleToSym h a : Multiset G).map f).prod = ∏ i, f (a i) := by
  rw [tupleToSym_coe, Multiset.map_coe, Multiset.prod_coe, List.map_ofFn, List.prod_ofFn]; rfl

@[simp, grind =]
theorem multisetLaw_apply {G : Type*} (p : PMF G) (h : ℕ) (u : Sym G h) :
    multisetLaw p h u = (tupleMultiplicity u : ℝ≥0∞) * ((u : Multiset G).map p).prod := by
  rw [multisetLaw, PMF.map_apply]
  have hcongr : (∑' a : Fin h → G, @ite _ (u = tupleToSym h a) (Classical.propDecidable _)
        (iidTuplePMF p h a) 0) =
      ∑' a : Fin h → G, @ite _ (tupleToSym h a = u) (Classical.propDecidable _)
        ((u : Multiset G).map p).prod 0 :=
    tsum_congr fun a ↦ by
      by_cases ha : tupleToSym h a = u
      · subst ha; rw [iidTuplePMF_apply, ← prod_tupleToSym]
      · simp [ha, Ne.symm ha]
  exact hcongr.trans (tsum_tupleFiber_const u _ _)

@[grind =]
theorem mem_support_multisetLaw_iff {G : Type*} (p : PMF G) (h : ℕ) (u : Sym G h) :
    u ∈ (multisetLaw p h).support ↔ ∀ a ∈ u, a ∈ p.support := by
  rw [PMF.mem_support_iff, multisetLaw_apply, mul_ne_zero_iff]
  have hmult : (tupleMultiplicity u : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (tupleMultiplicity_pos u))
  simp [hmult, Sym.mem_coe]

/-- The sum $s(u)$ of the elements of an unordered $h$-multiset `u : Sym G h` counted with
multiplicity. -/
def symSum {G : Type*} [AddCommMonoid G] (h : ℕ) (u : Sym G h) : G := (u : Multiset G).sum

/-- Definitional unfolding of `symSum`. -/
theorem symSum_def {G : Type*} [AddCommMonoid G] (h : ℕ) (u : Sym G h) :
    symSum h u = (u : Multiset G).sum := rfl

@[simp]
theorem symSum_tupleToSym {G : Type*} [AddCommMonoid G] (h : ℕ) (a : Fin h → G) :
    symSum h (tupleToSym h a) = ∑ i, a i := by
  change ((List.ofFn a : Multiset G)).sum = ∑ i, a i; rw [Multiset.sum_coe, List.sum_ofFn]

/-- The induced probability mass function of the $h$-fold sum $S_h = X_1 + \dots + X_h = s(U_h)$
on an additive commutative monoid `G`. -/
noncomputable def sumLaw {G : Type*} [AddCommMonoid G] (p : PMF G) (h : ℕ) : PMF G :=
  (multisetLaw p h).map (symSum h)

/-- Definitional unfolding of `sumLaw`. -/
theorem sumLaw_def {G : Type*} [AddCommMonoid G] (p : PMF G) (h : ℕ) :
    sumLaw p h = (multisetLaw p h).map (symSum h) := rfl

theorem sumLaw_eq_map_iidTuplePMF {G : Type*} [AddCommMonoid G] (p : PMF G) (h : ℕ) :
    sumLaw p h = (iidTuplePMF p h).map (fun a ↦ ∑ i, a i) := by
  rw [sumLaw_def, multisetLaw_def, PMF.map_comp]; congr 1; funext a; exact symSum_tupleToSym h a

/-- The multiset law of a Dirac distribution `PMF.pure x` is `PMF.pure (Sym.replicate h x)`. -/
theorem multisetLaw_pure {G : Type*} (x : G) (h : ℕ) :
    multisetLaw (PMF.pure x) h = PMF.pure (Sym.replicate h x) := by
  have hiid : iidTuplePMF (PMF.pure x) h = PMF.pure (fun _ : Fin h ↦ x) := by
    induction h with
    | zero => rw [iidTuplePMF]; congr 1; exact Subsingleton.elim _ _
    | succ h ih =>
      rw [iidTuplePMF, ih]
      have hprod : (PMF.pure x).prod (PMF.pure (fun _ : Fin h ↦ x)) =
          PMF.pure (x, fun _ : Fin h ↦ x) := by
        ext ⟨y, b⟩
        classical
        by_cases hy : y = x <;> by_cases hb : b = (fun _ : Fin h ↦ x) <;>
          simp [PMF.prod_apply, PMF.pure_apply, hy, hb, Prod.ext_iff]
      rw [hprod, PMF.pure_map]; congr 1; funext i; refine Fin.cases rfl (fun _ ↦ rfl) i
  rw [multisetLaw_def, hiid, PMF.pure_map]; congr 1; apply Sym.ext
  change (↑(List.ofFn fun _ : Fin h ↦ x) : Multiset G) = ↑(Sym.replicate h x)
  rw [List.ofFn_const, Multiset.coe_replicate, Sym.coe_replicate]

end MultisetAndSumLaws

/-! ### Moments, Entropies, Deficits, Deletion Cost, and Phase Functions -/

section CoreDefinitions

/-- The extended-real $r$-th power sum $P_r(p) = \sum_x p(x)^r \in [0, \infty]$. -/
noncomputable def powerSum (r : ℝ) {X : Type*} (p : PMF X) : ℝ≥0∞ := ∑' x, p x ^ r

/-- Definitional unfolding of `powerSum`. -/
theorem powerSum_def (r : ℝ) {X : Type*} (p : PMF X) : powerSum r p = ∑' x, p x ^ r := rfl

/-- The real-valued $r$-th power sum $P_r(p) = \sum_x p(x)^r$ (equal to `0` when infinite). -/
noncomputable def realPowerSum (r : ℝ) {X : Type*} (p : PMF X) : ℝ := (powerSum r p).toReal

/-- Definitional unfolding of `realPowerSum`. -/
theorem realPowerSum_def (r : ℝ) {X : Type*} (p : PMF X) :
    realPowerSum r p = (powerSum r p).toReal := rfl

/-- The extended-real Rényi moment $M_\alpha(q) = \sum_x q(x)^\alpha \in [0, \infty]$. -/
noncomputable def renyiMoment (α : ℝ) {X : Type*} (q : PMF X) : ℝ≥0∞ := ∑' x, q x ^ α

/-- Definitional unfolding of `renyiMoment`. -/
theorem renyiMoment_def (α : ℝ) {X : Type*} (q : PMF X) : renyiMoment α q = ∑' x, q x ^ α := rfl

/-- The real-valued Rényi moment $M_\alpha(q) = \sum_x q(x)^\alpha$ (equal to `0` when
infinite). -/
noncomputable def realRenyiMoment (α : ℝ) {X : Type*} (q : PMF X) : ℝ := (renyiMoment α q).toReal

/-- Definitional unfolding of `realRenyiMoment`. -/
theorem realRenyiMoment_def (α : ℝ) {X : Type*} (q : PMF X) :
    realRenyiMoment α q = (renyiMoment α q).toReal := rfl

/-- The discrete Rényi entropy $H_\alpha(q) \in [0, \infty]$ of real order $\alpha$. -/
noncomputable def renyiEntropy (α : ℝ) {X : Type*} (q : PMF X) : ℝ≥0∞ :=
  InformationTheory.pmfRenyiEntropy (ENNReal.ofReal α) q

/-- Definitional unfolding of `renyiEntropy`. -/
theorem renyiEntropy_def (α : ℝ) {X : Type*} (q : PMF X) :
    renyiEntropy α q = InformationTheory.pmfRenyiEntropy (ENNReal.ofReal α) q := rfl

@[simp]
theorem renyiEntropy_one {X : Type*} (q : PMF X) :
    renyiEntropy 1 q = InformationTheory.pmfShannonEntropy q := by simp [renyiEntropy_def]

/-- Finiteness condition under which the order-$\alpha$ Rényi coarsening deficit on $U_h$ is well
defined: $H(X) < \infty$ when $\alpha = 1$, and $M_\alpha(U_h) < \infty$ when $\alpha \ne 1$. -/
def RenyiDeficitWellDefined (α : ℝ) (h : ℕ) {G : Type*} (p : PMF G) : Prop :=
  if α = 1 then InformationTheory.pmfShannonEntropy p ≠ ⊤
  else renyiMoment α (multisetLaw p h) ≠ ⊤

/-- Definitional unfolding of `RenyiDeficitWellDefined`. -/
theorem renyiDeficitWellDefined_def (α : ℝ) (h : ℕ) {G : Type*} (p : PMF G) :
    RenyiDeficitWellDefined α h p =
      (if α = 1 then InformationTheory.pmfShannonEntropy p ≠ ⊤
       else renyiMoment α (multisetLaw p h) ≠ ⊤) := rfl

/-- The Rényi coarsening deficit $\Delta_{\alpha,\pi}(X) = H_\alpha(U_h) - H_\alpha(\pi(U_h))$
for a map $\pi$ on unordered $h$-multisets. -/
noncomputable def renyiDeficit (α : ℝ) {G Z : Type*} {h : ℕ} (π : Sym G h → Z) (p : PMF G) :
    ℝ :=
  (renyiEntropy α (multisetLaw p h)).toReal -
    (renyiEntropy α ((multisetLaw p h).map π)).toReal

/-- Definitional unfolding of `renyiDeficit`. -/
theorem renyiDeficit_def (α : ℝ) {G Z : Type*} {h : ℕ} (π : Sym G h → Z) (p : PMF G) :
    renyiDeficit α π p =
      (renyiEntropy α (multisetLaw p h)).toReal -
        (renyiEntropy α ((multisetLaw p h).map π)).toReal := rfl

/-- The $g$-list Rényi deficit $\Delta^{[g]}_{\alpha,f}(X) = \inf_{\chi : \mathcal{U}_h \to
\{1,\dots,g\}} \Delta_{\alpha,(f,\chi)}(X)$ of a map $f$ on $h$-multisets. -/
noncomputable def listDeficit (g : ℕ) (α : ℝ) {G Z : Type*} {h : ℕ} (f : Sym G h → Z)
    (p : PMF G) : ℝ :=
  sInf { r : ℝ | ∃ χ : Sym G h → Fin g, r = renyiDeficit α (fun u ↦ (f u, χ u)) p }

/-- Definitional unfolding of `listDeficit`. -/
theorem listDeficit_def (g : ℕ) (α : ℝ) {G Z : Type*} {h : ℕ} (f : Sym G h → Z) (p : PMF G) :
    listDeficit g α f p =
      sInf { r : ℝ | ∃ χ : Sym G h → Fin g, r = renyiDeficit α (fun u ↦ (f u, χ u)) p } := rfl

/-- The $g$-list Sidon Rényi deficit $\Delta^{[g]}_{\alpha,h}(X) = \Delta^{[g]}_{\alpha,s}(X)$
for the $h$-fold sum map $s$. -/
noncomputable def listSidonDeficit (g : ℕ) (α : ℝ) (h : ℕ) {G : Type*} [AddCommMonoid G]
    (p : PMF G) : ℝ := listDeficit g α (symSum h) p

/-- Definitional unfolding of `listSidonDeficit`. -/
theorem listSidonDeficit_def (g : ℕ) (α : ℝ) (h : ℕ) {G : Type*} [AddCommMonoid G]
    (p : PMF G) : listSidonDeficit g α h p = listDeficit g α (symSum h) p := rfl

/-- A subset $B \subseteq G$ is $(f, g)$-admissible if every fibre of $f$ contains at most $g$
unordered $h$-multisets with all elements in $B$. -/
def IsAdmissible {G Z : Type*} {h : ℕ} (f : Sym G h → Z) (g : ℕ) (B : Set G) : Prop :=
  ∀ z : Z, ∀ F : Finset (Sym G h), (∀ u ∈ F, (∀ a ∈ u, a ∈ B) ∧ f u = z) → F.card ≤ g

/-- Definitional unfolding of `IsAdmissible`. -/
theorem isAdmissible_def {G Z : Type*} {h : ℕ} (f : Sym G h → Z) (g : ℕ) (B : Set G) :
    IsAdmissible f g B = (∀ z : Z, ∀ F : Finset (Sym G h),
      (∀ u ∈ F, (∀ a ∈ u, a ∈ B) ∧ f u = z) → F.card ≤ g) := rfl

@[simp, grind =]
theorem isAdmissible_iff {G Z : Type*} {h : ℕ} (f : Sym G h → Z) (g : ℕ) (B : Set G) :
    IsAdmissible f g B ↔ ∀ z : Z, ∀ F : Finset (Sym G h),
      (∀ u ∈ F, (∀ a ∈ u, a ∈ B) ∧ f u = z) → F.card ≤ g := Iff.rfl

private lemma IsAdmissible.mono {G Z : Type*} {h : ℕ} {f : Sym G h → Z} {g : ℕ}
    {B₁ B₂ : Set G} (hsub : B₁ ⊆ B₂) (hB₂ : IsAdmissible f g B₂) : IsAdmissible f g B₁ :=
  fun z F hF ↦ hB₂ z F fun u hu ↦ ⟨fun a ha ↦ hsub ((hF u hu).1 a ha), (hF u hu).2⟩

theorem isAdmissible_symSum_iff {G : Type*} [AddCommMonoid G] {h g : ℕ} {B : Set G} :
    IsAdmissible (symSum h) g B ↔ Set.IsAddSidonOfOrder B h g := Iff.rfl

/-- The $(f, g)$-deletion cost $\delta_{f,g}(X) = 1 - \sup\{\mathbb{P}(X \in B) :
B \subseteq \mathrm{supp}\, X \text{ is } (f, g)\text{-admissible}\}$. -/
noncomputable def deletionCostOn {G Z : Type*} {h : ℕ} (f : Sym G h → Z) (g : ℕ)
    (p : PMF G) : ℝ :=
  1 - sSup { r : ℝ | ∃ B ⊆ p.support, IsAdmissible f g B ∧ r = (p.toOuterMeasure B).toReal }

/-- Definitional unfolding of `deletionCostOn`. -/
theorem deletionCostOn_def {G Z : Type*} {h : ℕ} (f : Sym G h → Z) (g : ℕ) (p : PMF G) :
    deletionCostOn f g p = 1 - sSup { r : ℝ | ∃ B ⊆ p.support, IsAdmissible f g B ∧
      r = (p.toOuterMeasure B).toReal } := rfl

/-- Total mass upper bound `p.toOuterMeasure B ≤ 1` for any subset `B`. -/
theorem toOuterMeasure_le_one {G : Type*} (p : PMF G) (B : Set G) :
    p.toOuterMeasure B ≤ 1 :=
  ((p.toOuterMeasure_apply_eq_one_iff Set.univ).mpr (Set.subset_univ _)) ▸
    p.toOuterMeasure.mono (Set.subset_univ B)

private lemma bddAbove_deletionCostSet {G Z : Type*} {h : ℕ} (f : Sym G h → Z) (g : ℕ)
    (p : PMF G) :
    BddAbove { r : ℝ | ∃ B ⊆ p.support, IsAdmissible f g B ∧ r = (p.toOuterMeasure B).toReal } :=
  ⟨1, fun _ ⟨B, _, _, hr⟩ ↦ hr ▸ ENNReal.toReal_mono ENNReal.one_ne_top (toOuterMeasure_le_one p B)⟩

theorem deletionCostOn_nonneg {G Z : Type*} {h : ℕ} (f : Sym G h → Z) (g : ℕ) (p : PMF G) :
    0 ≤ deletionCostOn f g p := by
  rw [deletionCostOn_def, sub_nonneg]
  set S := { r : ℝ | ∃ B ⊆ p.support, IsAdmissible f g B ∧ r = (p.toOuterMeasure B).toReal }
  by_cases hne : S.Nonempty
  · exact csSup_le hne fun _ ⟨B, _, _, hr⟩ ↦
      hr ▸ ENNReal.toReal_mono ENNReal.one_ne_top (toOuterMeasure_le_one p B)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]; exact zero_le_one

theorem deletionCostOn_le_one {G Z : Type*} {h : ℕ} (f : Sym G h → Z) (g : ℕ) (p : PMF G) :
    deletionCostOn f g p ≤ 1 := by
  rw [deletionCostOn_def, sub_le_self_iff]
  exact Real.sSup_nonneg fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ ENNReal.toReal_nonneg

theorem deletionCostOn_le_of_subset {G Z : Type*} {h : ℕ} (f : Sym G h → Z) (g : ℕ)
    (p : PMF G) {B : Set G} (hBsub : B ⊆ p.support) (hB : IsAdmissible f g B) :
    deletionCostOn f g p ≤ 1 - (p.toOuterMeasure B).toReal :=
  sub_le_sub_left (le_csSup (bddAbove_deletionCostSet f g p) ⟨B, hBsub, hB, rfl⟩) 1

theorem deletionCostOn_le_of_finset {G Z : Type*} {h : ℕ} (f : Sym G h → Z) (g : ℕ)
    (p : PMF G) {B : Finset G} (hB : IsAdmissible f g (B : Set G)) :
    deletionCostOn f g p ≤ 1 - ∑ a ∈ B, (p a).toReal := by
  have hle := deletionCostOn_le_of_subset f g p Set.inter_subset_right
    (hB.mono Set.inter_subset_left)
  have hmeas : (p.toOuterMeasure ((B : Set G) ∩ p.support)).toReal = ∑ a ∈ B, (p a).toReal := by
    rw [p.toOuterMeasure_apply_inter_support, p.toOuterMeasure_apply_finset,
      ENNReal.toReal_sum fun a _ ↦ p.apply_ne_top a]
  exact hmeas ▸ hle

/-- The $B_h[g]$ deletion cost $\delta_{h,g}(X) = \delta_{s,g}(X)$ of a `PMF G`. -/
noncomputable def sidonDeletionCost (g h : ℕ) {G : Type*} [AddCommMonoid G] (p : PMF G) : ℝ :=
  deletionCostOn (symSum h) g p

/-- Definitional unfolding of `sidonDeletionCost`. -/
theorem sidonDeletionCost_def (g h : ℕ) {G : Type*} [AddCommMonoid G] (p : PMF G) :
    sidonDeletionCost g h p = deletionCostOn (symSum h) g p := rfl

/-- The largest cardinality $b_{h,g}(A)$ of an additive $B_h[g]$ subset of a finite set
`A : Finset G`. -/
noncomputable def maxSidonSubcard (h g : ℕ) {G : Type*} [AddCommMonoid G] (A : Finset G) : ℕ :=
  Finset.sup (@Finset.filter (Finset G) (fun B : Finset G ↦
    Set.IsAddSidonOfOrder (B : Set G) h g) (Classical.decPred _) A.powerset) Finset.card

/-- Definitional unfolding of `maxSidonSubcard`. -/
theorem maxSidonSubcard_def (h g : ℕ) {G : Type*} [AddCommMonoid G] (A : Finset G) :
    maxSidonSubcard h g A = Finset.sup (@Finset.filter (Finset G) (fun B : Finset G ↦
      Set.IsAddSidonOfOrder (B : Set G) h g) (Classical.decPred _) A.powerset) Finset.card := rfl

theorem maxSidonSubcard_le_card (h g : ℕ) {G : Type*} [AddCommMonoid G] (A : Finset G) :
    maxSidonSubcard h g A ≤ A.card := by
  let S := @Finset.filter (Finset G) (fun B : Finset G ↦ Set.IsAddSidonOfOrder (B : Set G) h g)
    (Classical.decPred _) A.powerset
  change S.sup Finset.card ≤ A.card
  exact Finset.sup_le fun B hB ↦ Finset.card_le_card
    (Finset.mem_powerset.mp ((@Finset.mem_filter (Finset G) _ (Classical.decPred _) _ _).mp hB).1)

theorem le_maxSidonSubcard {h g : ℕ} {G : Type*} [AddCommMonoid G] {A B : Finset G}
    (hBA : B ⊆ A) (hB : Set.IsAddSidonOfOrder (B : Set G) h g) :
    B.card ≤ maxSidonSubcard h g A := by
  let S := @Finset.filter (Finset G) (fun B : Finset G ↦ Set.IsAddSidonOfOrder (B : Set G) h g)
    (Classical.decPred _) A.powerset
  change B.card ≤ S.sup Finset.card
  exact Finset.le_sup ((@Finset.mem_filter (Finset G) _ (Classical.decPred _) _ _).mpr
    ⟨Finset.mem_powerset.mpr hBA, hB⟩)

theorem exists_subset_isAddSidonOfOrder_card_eq (h : ℕ) {g : ℕ} (hg : 1 ≤ g)
    {G : Type*} [AddCommMonoid G] (A : Finset G) :
    ∃ B ⊆ A, Set.IsAddSidonOfOrder (B : Set G) h g ∧ B.card = maxSidonSubcard h g A := by
  let S := @Finset.filter (Finset G) (fun B : Finset G ↦ Set.IsAddSidonOfOrder (B : Set G) h g)
    (Classical.decPred _) A.powerset
  have hS_ne : S.Nonempty := by
    refine ⟨∅, (@Finset.mem_filter (Finset G) _ (Classical.decPred _) _ _).mpr
      ⟨Finset.empty_mem_powerset A, ?_⟩⟩
    rw [Finset.coe_empty]
    rcases eq_or_ne h 0 with rfl | hh
    · exact Set.isAddSidonOfOrder_zero hg
    · exact Set.isAddSidonOfOrder_empty (Nat.pos_of_ne_zero hh)
  obtain ⟨B, hBS, hBmax⟩ := Finset.exists_mem_eq_sup S hS_ne Finset.card
  have hBS' := (@Finset.mem_filter (Finset G) _ (Classical.decPred _) _ _).mp hBS
  exact ⟨B, Finset.mem_powerset.mp hBS'.1, hBS'.2, hBmax.symm⟩

/-- The uniform probability mass function supported on a nonempty finite set `A : Finset G`. -/
noncomputable def uniformFinsetPMF {G : Type*} (A : Finset G) (hA : A.Nonempty) : PMF G := by
  classical
  exact PMF.ofFinset (fun a ↦ if a ∈ A then (A.card : ℝ≥0∞)⁻¹ else 0) A
    (by rw [Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, nsmul_eq_mul,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hA.card_pos.ne') (ENNReal.natCast_ne_top _)])
    (fun a ha ↦ ite_eq_right ha)

/-- Definitional unfolding of `uniformFinsetPMF`. -/
theorem uniformFinsetPMF_def {G : Type*} (A : Finset G) (hA : A.Nonempty) :
    (uniformFinsetPMF A hA : G → ℝ≥0∞) =
      Set.indicator (A : Set G) (fun _ ↦ (A.card : ℝ≥0∞)⁻¹) := by
  classical
  ext a; simp [uniformFinsetPMF, Set.indicator_apply]

@[simp, grind =]
theorem uniformFinsetPMF_apply {G : Type*} (A : Finset G) (hA : A.Nonempty) (a : G) :
    uniformFinsetPMF A hA a = Set.indicator (A : Set G) (fun _ ↦ (A.card : ℝ≥0∞)⁻¹) a :=
  congrFun (uniformFinsetPMF_def A hA) a

@[simp]
theorem support_uniformFinsetPMF {G : Type*} (A : Finset G) (hA : A.Nonempty) :
    (uniformFinsetPMF A hA).support = (A : Set G) := by
  ext a; simp [PMF.mem_support_iff, ENNReal.natCast_ne_top]

theorem sidonDeletionCost_uniformFinsetPMF (g h : ℕ) {G : Type*} [AddCommMonoid G]
    (A : Finset G) (hA : A.Nonempty) :
    sidonDeletionCost g h (uniformFinsetPMF A hA) = 1 - (maxSidonSubcard h g A : ℝ) / A.card := by
  let p := uniformFinsetPMF A hA
  have hp_supp : p.support = (A : Set G) := support_uniformFinsetPMF A hA
  have hmeas_fin : ∀ B : Finset G, B ⊆ A →
      (p.toOuterMeasure (B : Set G)).toReal = (B.card : ℝ) / A.card := fun B hBA ↦ by
    rw [p.toOuterMeasure_apply_finset, ENNReal.toReal_sum fun a _ ↦ p.apply_ne_top a]
    have hsum : (∑ a ∈ B, (p a).toReal) = ∑ _a ∈ B, (A.card : ℝ)⁻¹ :=
      Finset.sum_congr rfl fun a ha ↦ by
        simp [p, Set.indicator_of_mem (Finset.mem_coe.mpr (hBA ha))]
    rw [hsum, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  rcases eq_or_ne g 0 with rfl | hg0
  · have hmax0 : maxSidonSubcard h 0 A = 0 := by
      let S := @Finset.filter (Finset G) (fun B : Finset G ↦ Set.IsAddSidonOfOrder (B : Set G) h 0)
        (Classical.decPred _) A.powerset
      change S.sup Finset.card = 0; refine Nat.eq_zero_of_le_zero (Finset.sup_le fun B hB ↦ ?_)
      have hBs := ((@Finset.mem_filter (Finset G) _ (Classical.decPred _) _ _).mp hB).2
      rcases eq_or_ne h 0 with rfl | hh0
      · rw [Set.isAddSidonOfOrder_zero_iff] at hBs; omega
      · rw [Set.isAddSidonOfOrder_zero_bound_iff (Nat.pos_of_ne_zero hh0),
          Finset.coe_eq_empty] at hBs; simp [hBs]
    have hset_le0 : ∀ r ∈ { r : ℝ | ∃ B ⊆ p.support, IsAdmissible (symSum h) 0 B ∧
        r = (p.toOuterMeasure B).toReal }, r = 0 := by
      rintro r ⟨B, _, hB, rfl⟩
      rcases eq_or_ne h 0 with rfl | hh0
      · rw [isAdmissible_symSum_iff, Set.isAddSidonOfOrder_zero_iff] at hB; omega
      · obtain rfl : B = ∅ := (Set.isAddSidonOfOrder_zero_bound_iff (Nat.pos_of_ne_zero hh0)).mp hB
        simp
    have hsup0 : sSup { r : ℝ | ∃ B ⊆ p.support, IsAdmissible (symSum h) 0 B ∧
        r = (p.toOuterMeasure B).toReal } = 0 := by
      set S := { r : ℝ | ∃ B ⊆ p.support, IsAdmissible (symSum h) 0 B ∧
        r = (p.toOuterMeasure B).toReal }
      by_cases hne : S.Nonempty
      · obtain ⟨r₀, hr₀⟩ := hne
        exact le_antisymm (csSup_le ⟨r₀, hr₀⟩ fun r hr ↦ (hset_le0 r hr).le)
          (le_csSup ⟨0, fun r hr ↦ (hset_le0 r hr).le⟩ ((hset_le0 r₀ hr₀) ▸ hr₀))
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    rw [sidonDeletionCost_def, deletionCostOn_def, hsup0, hmax0]; simp
  · obtain ⟨B₀, hB₀A, hB₀_sidon, hB₀_card⟩ :=
      exists_subset_isAddSidonOfOrder_card_eq h (Nat.pos_of_ne_zero hg0) A
    have hle : sidonDeletionCost g h p ≤ 1 - (maxSidonSubcard h g A : ℝ) / A.card := by
      rw [sidonDeletionCost_def]
      refine (deletionCostOn_le_of_finset (symSum h) g p
        (isAdmissible_symSum_iff.mpr hB₀_sidon)).trans_eq ?_
      rw [← hB₀_card, ← hmeas_fin B₀ hB₀A, p.toOuterMeasure_apply_finset,
        ENNReal.toReal_sum fun a _ ↦ p.apply_ne_top a]
    have hge : 1 - (maxSidonSubcard h g A : ℝ) / A.card ≤ sidonDeletionCost g h p := by
      rw [sidonDeletionCost_def, deletionCostOn_def]; refine sub_le_sub_left ?_ 1
      set S := { r : ℝ | ∃ B ⊆ p.support, IsAdmissible (symSum h) g B ∧
        r = (p.toOuterMeasure B).toReal }
      have hS_ne : S.Nonempty := ⟨(maxSidonSubcard h g A : ℝ) / A.card, B₀,
        hp_supp ▸ Finset.coe_subset.mpr hB₀A, isAdmissible_symSum_iff.mpr hB₀_sidon,
        by rw [← hB₀_card, hmeas_fin B₀ hB₀A]⟩
      refine csSup_le hS_ne fun r ⟨B, hBsupp, hBadm, hr⟩ ↦ ?_
      have hBfin : B.Finite := A.finite_toSet.subset (hp_supp ▸ hBsupp)
      let B_fin : Finset G := hBfin.toFinset
      have hBcoe : (B_fin : Set G) = B := hBfin.coe_toFinset
      have hBsubA : B_fin ⊆ A := Finset.coe_subset.mp (hBcoe.symm ▸ hp_supp ▸ hBsupp)
      rw [hr, ← hBcoe, hmeas_fin B_fin hBsubA]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (le_maxSidonSubcard hBsubA
        (hBcoe.symm ▸ isAdmissible_symSum_iff.mp hBadm))) (Nat.cast_nonneg _)
    exact le_antisymm hle hge

/-- The extremal two-order $B_h[g]$-stability modulus $\Phi^{[g]}_{\alpha,\beta,D,h}(C)$, taking
the supremum of $\delta_{h,g}(X)$ over all abelian groups $G$ and all distributions $X$ on $G$
with well-defined deficit, $\Delta^{[g]}_{\alpha,h}(X) \le C$, and $H_\beta(X) \le D$. -/
noncomputable def extremalListStability (g : ℕ) (α β D : ℝ) (h : ℕ) (C : ℝ) : ℝ :=
  sSup { r : ℝ | ∃ (G : Type) (_ : AddCommGroup G) (p : PMF G),
    RenyiDeficitWellDefined α h p ∧ listSidonDeficit g α h p ≤ C ∧
      renyiEntropy β p ≤ ENNReal.ofReal D ∧ r = sidonDeletionCost g h p }

/-- Definitional unfolding of `extremalListStability`. -/
theorem extremalListStability_def (g : ℕ) (α β D : ℝ) (h : ℕ) (C : ℝ) :
    extremalListStability g α β D h C = sSup { r : ℝ | ∃ (G : Type) (_ : AddCommGroup G)
      (p : PMF G), RenyiDeficitWellDefined α h p ∧ listSidonDeficit g α h p ≤ C ∧
      renyiEntropy β p ≤ ENNReal.ofReal D ∧ r = sidonDeletionCost g h p } := rfl

/-- The integer-restricted extremal two-order $B_h[g]$-stability modulus
$\Phi^{\mathbb{Z},[g]}_{\alpha,\beta,D,h}(C)$. -/
noncomputable def extremalListStabilityZ (g : ℕ) (α β D : ℝ) (h : ℕ) (C : ℝ) : ℝ :=
  sSup { r : ℝ | ∃ p : PMF ℤ, RenyiDeficitWellDefined α h p ∧ listSidonDeficit g α h p ≤ C ∧
    renyiEntropy β p ≤ ENNReal.ofReal D ∧ r = sidonDeletionCost g h p }

/-- Definitional unfolding of `extremalListStabilityZ`. -/
theorem extremalListStabilityZ_def (g : ℕ) (α β D : ℝ) (h : ℕ) (C : ℝ) :
    extremalListStabilityZ g α β D h C = sSup { r : ℝ | ∃ p : PMF ℤ,
      RenyiDeficitWellDefined α h p ∧ listSidonDeficit g α h p ≤ C ∧
      renyiEntropy β p ≤ ENNReal.ofReal D ∧ r = sidonDeletionCost g h p } := rfl

/-- The subcritical stability exponent
$\Theta_h(\alpha, \beta) = \min\bigl\{\frac{1}{h\alpha}, \frac{1-\beta}{h\alpha-\beta}\bigr\}$. -/
noncomputable def phaseExponent (h : ℕ) (α β : ℝ) : ℝ :=
  min (1 / (h * α)) ((1 - β) / (h * α - β))

/-- Definitional unfolding of `phaseExponent`. -/
theorem phaseExponent_def (h : ℕ) (α β : ℝ) :
    phaseExponent h α β = min (1 / (h * α)) ((1 - β) / (h * α - β)) := rfl

theorem phaseExponent_eq_ite_of_mul_gt {h : ℕ} {α β : ℝ}
    (hβ0 : 0 < β) (_hβ1 : β < 1) (hlt : β < (h : ℝ) * α) :
    phaseExponent h α β =
      if (h : ℝ) * α ≤ 1 then 1 / ((h : ℝ) * α) else (1 - β) / ((h : ℝ) * α - β) := by
  have ha_pos : 0 < (h : ℝ) * α := hβ0.trans hlt
  have hsub_pos : 0 < (h : ℝ) * α - β := sub_pos.mpr hlt
  have hdiff : (1 - β) / ((h : ℝ) * α - β) - 1 / ((h : ℝ) * α) =
      β * (1 - (h : ℝ) * α) / (((h : ℝ) * α) * ((h : ℝ) * α - β)) := by
    field_simp [left_ne_zero_of_mul ha_pos.ne', right_ne_zero_of_mul ha_pos.ne', hsub_pos.ne']; ring
  rw [phaseExponent_def]; split_ifs with hle
  · refine min_eq_left ?_; rw [← sub_nonneg, hdiff]
    exact div_nonneg (mul_nonneg hβ0.le (sub_nonneg.mpr hle)) (mul_pos ha_pos hsub_pos).le
  · refine min_eq_right ?_; rw [← sub_nonpos, hdiff]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hβ0.le (sub_nonpos.mpr (not_le.mp hle).le))
      (mul_pos ha_pos hsub_pos).le

theorem phaseExponent_eq_ite {h : ℕ} (hh : 2 ≤ h) {α β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hβα : β ≤ α) :
    phaseExponent h α β =
      if (h : ℝ) * α ≤ 1 then 1 / ((h : ℝ) * α) else (1 - β) / ((h : ℝ) * α - β) :=
  phaseExponent_eq_ite_of_mul_gt hβ0 hβ1 (by
    have hh2 : (2 : ℝ) ≤ h := by exact_mod_cast hh
    nlinarith)

end CoreDefinitions

/-! ### Discrete Data Processing, Chain Rule, and Pushforward Invariance -/

section DataProcessingAndInvariance

/-- Subadditivity of `x ↦ x ^ α` over finite sums for `0 < α ≤ 1`. -/
theorem rpow_sum_le_sum_rpow {X : Type*} (f : X → ℝ≥0∞) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (s : Finset X) : (∑ x ∈ s, f x) ^ α ≤ ∑ x ∈ s, f x ^ α := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ENNReal.zero_rpow_of_pos hα0]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (ENNReal.rpow_add_le_add_rpow _ _ hα0.le hα1).trans (by gcongr)

/-- Superadditivity of `x ↦ x ^ α` over finite sums for `1 ≤ α`. -/
theorem sum_rpow_le_rpow_sum {X : Type*} (f : X → ℝ≥0∞) {α : ℝ}
    (hα : 1 ≤ α) (s : Finset X) : ∑ x ∈ s, f x ^ α ≤ (∑ x ∈ s, f x) ^ α := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ENNReal.zero_rpow_of_pos (zero_lt_one.trans_le hα)]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (by gcongr : f a ^ α + ∑ x ∈ s, f x ^ α ≤ f a ^ α + (∑ x ∈ s, f x) ^ α).trans
      (ENNReal.add_rpow_le_rpow_add _ _ hα)

/-- Subadditivity of `x ↦ x ^ α` over infinite sums for `0 < α ≤ 1`. -/
theorem rpow_tsum_le_tsum_rpow {X : Type*} (f : X → ℝ≥0∞) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) : (∑' x, f x) ^ α ≤ ∑' x, f x ^ α := by
  have h1 : ∑' x, f x ≤ (∑' x, f x ^ α) ^ α⁻¹ := by
    rw [tsum_eq_iSup_sum]; refine iSup_le fun s ↦ ?_
    calc ∑ x ∈ s, f x = ((∑ x ∈ s, f x) ^ α) ^ α⁻¹ := (ENNReal.rpow_rpow_inv hα0.ne' _).symm
      _ ≤ (∑ x ∈ s, f x ^ α) ^ α⁻¹ :=
          ENNReal.rpow_le_rpow (rpow_sum_le_sum_rpow f hα0 hα1 s) (inv_nonneg.mpr hα0.le)
      _ ≤ (∑' x, f x ^ α) ^ α⁻¹ := ENNReal.rpow_le_rpow (sum_le_tsum s) (inv_nonneg.mpr hα0.le)
  calc (∑' x, f x) ^ α ≤ ((∑' x, f x ^ α) ^ α⁻¹) ^ α := ENNReal.rpow_le_rpow h1 hα0.le
    _ = ∑' x, f x ^ α := ENNReal.rpow_inv_rpow hα0.ne' _

/-- Superadditivity of `x ↦ x ^ α` over infinite sums for `1 ≤ α`. -/
theorem tsum_rpow_le_rpow_tsum {X : Type*} (f : X → ℝ≥0∞) {α : ℝ}
    (hα : 1 ≤ α) : ∑' x, f x ^ α ≤ (∑' x, f x) ^ α := by
  rw [tsum_eq_iSup_sum]
  exact iSup_le fun s ↦ (sum_rpow_le_rpow_sum f hα s).trans
    (ENNReal.rpow_le_rpow (sum_le_tsum s) (zero_le_one.trans hα))

/-- Fibrewise decomposition of `renyiMoment α q` along any map `π : X → Y`. -/
theorem tsum_fiber_rpow_eq {X Y : Type*} [DecidableEq Y] (q : PMF X) (π : X → Y)
    {α : ℝ} (hα : 0 < α) :
    (∑' y : Y, ∑' x : X, (if y = π x then q x else 0) ^ α) = renyiMoment α q := by
  rw [tsum_comm, renyiMoment_def]
  refine tsum_congr fun x ↦ (tsum_eq_single (π x) fun y hy ↦ ?_).trans (by rw [ite_eq_left rfl])
  rw [ite_eq_right hy, ENNReal.zero_rpow_of_pos hα]

/-- Discrete data processing inequality for Rényi moments of order $0 < \alpha < 1$:
pushing forward along any map $\pi$ does not increase $M_\alpha$. -/
theorem renyiMoment_map_le_of_lt_one {X Y : Type*} (q : PMF X) (π : X → Y)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) : renyiMoment α (q.map π) ≤ renyiMoment α q := by
  classical
  rw [renyiMoment_def]
  have hpt : ∀ y : Y, (q.map π y) ^ α ≤ ∑' x : X, (if y = π x then q x else 0) ^ α := fun y ↦ by
    rw [PMF.map_apply]; exact rpow_tsum_le_tsum_rpow (fun x ↦ if y = π x then q x else 0) hα0 hα1.le
  exact (ennreal_tsum_le_tsum hpt).trans_eq (tsum_fiber_rpow_eq q π hα0)

/-- Discrete data processing inequality for Rényi moments of order $\alpha > 1$:
pushing forward along any map $\pi$ does not decrease $M_\alpha$. -/
theorem le_renyiMoment_map_of_one_lt {X Y : Type*} (q : PMF X) (π : X → Y)
    {α : ℝ} (hα : 1 < α) : renyiMoment α q ≤ renyiMoment α (q.map π) := by
  classical
  rw [renyiMoment_def]
  have hpt : ∀ y : Y, (∑' x : X, (if y = π x then q x else 0) ^ α) ≤ (q.map π y) ^ α := fun y ↦ by
    rw [PMF.map_apply]; exact tsum_rpow_le_rpow_tsum (fun x ↦ if y = π x then q x else 0) hα.le
  exact (tsum_fiber_rpow_eq q π (zero_lt_one.trans hα)).symm.trans_le (ennreal_tsum_le_tsum hpt)

/-- Each point's probability mass is bounded above by the pushforward mass at its image. -/
theorem apply_le_map_apply {X Y : Type*} (q : PMF X) (π : X → Y) (x : X) :
    q x ≤ (q.map π) (π x) := by
  classical
  rw [PMF.map_apply]
  exact (ite_eq_left rfl).symm.trans_le (le_tsum (fun x' ↦ if π x = π x' then q x' else 0) x)

/-- Pointwise conditional Shannon entropy term `q x * log ((q.map π) (π x) / q x)` is nonneg. -/
theorem condEntropyTerm_nonneg {X Y : Type*} (q : PMF X) (π : X → Y) (x : X) :
    0 ≤ (q x).toReal * Real.log (((q.map π) (π x)).toReal / (q x).toReal) := by
  rcases eq_or_ne (q x).toReal 0 with hqx | hqx
  · simp [hqx]
  · have hqx_pos : 0 < (q x).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg hqx.symm
    have hle : (q x).toReal ≤ ((q.map π) (π x)).toReal :=
      ENNReal.toReal_mono ((q.map π).apply_ne_top (π x)) (apply_le_map_apply q π x)
    exact mul_nonneg hqx_pos.le (Real.log_nonneg ((one_le_div hqx_pos).mpr hle))

/-- Exact discrete Shannon entropy chain rule:
$H_1(q) = H_1(\pi_* q) + \sum_x q(x) \log\bigl((\pi_* q)(\pi(x)) / q(x)\bigr)$. -/
theorem pmfShannonEntropy_eq_add_cond {X Y : Type*} (q : PMF X) (π : X → Y) :
    InformationTheory.pmfShannonEntropy q = InformationTheory.pmfShannonEntropy (q.map π) +
      ∑' x, ENNReal.ofReal ((q x).toReal * Real.log (((q.map π) (π x)).toReal / (q x).toReal)) := by
  classical
  have hpt : ∀ x : X, ENNReal.ofReal (-(q x).toReal * Real.log (q x).toReal) =
      ENNReal.ofReal ((q x).toReal * (-Real.log ((q.map π) (π x)).toReal)) +
        ENNReal.ofReal ((q x).toReal * Real.log (((q.map π) (π x)).toReal / (q x).toReal)) := by
    intro x
    have h1 : 0 ≤ (q x).toReal * (-Real.log ((q.map π) (π x)).toReal) :=
      mul_nonneg ENNReal.toReal_nonneg (neg_nonneg.mpr (Real.log_nonpos ENNReal.toReal_nonneg
        (ENNReal.toReal_mono ENNReal.one_ne_top ((q.map π).coe_le_one (π x)))))
    rw [← ENNReal.ofReal_add h1 (condEntropyTerm_nonneg q π x)]; congr 1
    rcases eq_or_ne (q x).toReal 0 with hqx | hqx
    · simp [hqx]
    · have hqx_pos : 0 < (q x).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg hqx.symm
      have hmap_pos : 0 < ((q.map π) (π x)).toReal :=
        hqx_pos.trans_le (ENNReal.toReal_mono ((q.map π).apply_ne_top (π x))
          (apply_le_map_apply q π x))
      rw [Real.log_div hmap_pos.ne' hqx_pos.ne']; ring
  have hfirst : (∑' x : X, ENNReal.ofReal ((q x).toReal * (-Real.log ((q.map π) (π x)).toReal))) =
      InformationTheory.pmfShannonEntropy (q.map π) := by
    let c : Y → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (-Real.log ((q.map π) y).toReal)
    have hrew : (∑' x : X, ENNReal.ofReal ((q x).toReal * (-Real.log ((q.map π) (π x)).toReal))) =
        ∑' x : X, ∑' y : Y, if y = π x then q x * c y else 0 := by
      refine tsum_congr fun x ↦ ?_
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (q.apply_ne_top x)]
      exact (ennreal_tsum_ite_eq (π x) (fun y ↦ q x * c y) _).symm
    rw [hrew, tsum_comm, InformationTheory.pmfShannonEntropy_def]
    refine tsum_congr fun y ↦ ?_
    have hfactor : (∑' x : X, if y = π x then q x * c y else 0) =
        (∑' x : X, if y = π x then q x else 0) * c y := by
      rw [← ENNReal.tsum_mul_right]; exact tsum_congr fun x ↦ by split_ifs <;> simp
    rw [hfactor, ← PMF.map_apply]
    conv_lhs => rw [← ENNReal.ofReal_toReal ((q.map π).apply_ne_top y)]
    rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg]; ring_nf
  rw [InformationTheory.pmfShannonEntropy_def, tsum_congr hpt, ennreal_tsum_add, hfirst]

/-- Discrete data processing inequality for Shannon entropy:
$H_1(\pi_* q) \le H_1(q)$ for every map $\pi$. -/
theorem pmfShannonEntropy_map_le {X Y : Type*} (q : PMF X) (π : X → Y) :
    InformationTheory.pmfShannonEntropy (q.map π) ≤ InformationTheory.pmfShannonEntropy q := by
  rw [pmfShannonEntropy_eq_add_cond q π]; exact le_self_add

/-- Strict positivity of the Rényi moment `0 < renyiMoment α q` for any `PMF`. -/
theorem renyiMoment_pos {X : Type*} (q : PMF X) {α : ℝ} : 0 < renyiMoment α q := by
  obtain ⟨a, ha⟩ := q.support_nonempty
  exact (ENNReal.rpow_pos ((q.apply_pos_iff a).mpr ha) (q.apply_ne_top a)).trans_le
    (le_tsum (fun x ↦ q x ^ α) a)

/-- Upper bound `renyiMoment α q ≤ 1` for orders `1 < α`. -/
theorem renyiMoment_le_one_of_one_lt {X : Type*} (q : PMF X) {α : ℝ} (hα : 1 < α) :
    renyiMoment α q ≤ 1 := by
  rw [renyiMoment_def]; refine (tsum_le_tsum fun x ↦ ?_).trans_eq q.tsum_coe
  simpa using ENNReal.rpow_le_rpow_of_exponent_ge (q.coe_le_one x) hα.le

/-- Exact real representation of `renyiEntropy α q` for `0 < α`, `α ≠ 1`, and finite moment. -/
theorem renyiEntropy_eq_ofReal_of_ne_one {X : Type*} (q : PMF X) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≠ 1) (hfin : renyiMoment α q ≠ ⊤) :
    renyiEntropy α q = ENNReal.ofReal ((1 - α)⁻¹ * Real.log (renyiMoment α q).toReal) ∧
      0 ≤ (1 - α)⁻¹ * Real.log (renyiMoment α q).toReal := by
  have h0 : ENNReal.ofReal α ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hα0
  have h1 : ENNReal.ofReal α ≠ 1 := fun h1' ↦ hα1 (ENNReal.ofReal_eq_one.mp h1')
  have htop : ENNReal.ofReal α ≠ ∞ := ENNReal.ofReal_ne_top
  have hpos : 0 < renyiMoment α q := renyiMoment_pos q
  have hrpos : 0 < (renyiMoment α q).toReal := ENNReal.toReal_pos hpos.ne' hfin
  have heq : renyiEntropy α q = ENNReal.ofReal ((1 - α)⁻¹ * Real.log (renyiMoment α q).toReal) := by
    rw [renyiEntropy_def, InformationTheory.pmfRenyiEntropy_of_ne h0 h1 htop,
      ENNReal.toReal_ofReal hα0.le, ← renyiMoment_def, ENNReal.log_pos_real hpos.ne' hfin,
      ← EReal.coe_mul, EReal.real_coe_toENNReal]
  have hnn : 0 ≤ (1 - α)⁻¹ * Real.log (renyiMoment α q).toReal := by
    rcases lt_or_gt_of_ne hα1 with hlt | hgt
    · have hge1 : 1 ≤ renyiMoment α q := q.tsum_coe ▸ tsum_le_tsum fun x ↦ by
        simpa using ENNReal.rpow_le_rpow_of_exponent_ge (q.coe_le_one x) hlt.le
      exact mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hlt.le))
        (Real.log_nonneg (by simpa using ENNReal.toReal_mono hfin hge1))
    · exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr (sub_nonpos.mpr hgt.le))
        (Real.log_nonpos hrpos.le
          (ENNReal.toReal_mono ENNReal.one_ne_top (renyiMoment_le_one_of_one_lt q hgt)))
  exact ⟨heq, hnn⟩

/-- Discrete data processing inequality for Rényi entropy of order $\alpha \in [0, \infty]$:
$H_\alpha(\pi_* q) \le H_\alpha(q)$ for every map $\pi$. -/
theorem pmfRenyiEntropy_map_le {X Y : Type*} (α : ℝ≥0∞) (q : PMF X) (π : X → Y) :
    InformationTheory.pmfRenyiEntropy α (q.map π) ≤ InformationTheory.pmfRenyiEntropy α q := by
  by_cases h0 : α = 0
  · subst h0
    rw [InformationTheory.pmfRenyiEntropy_zero, InformationTheory.pmfRenyiEntropy_zero,
      InformationTheory.pmfHartleyEntropy_def, InformationTheory.pmfHartleyEntropy_def,
      PMF.support_map]
    exact EReal.toENNReal_le_toENNReal
      (ENNReal.log_monotone (ENat.toENNReal_mono (Set.encard_image_le π q.support)))
  by_cases h1 : α = 1
  · subst h1; simpa using pmfShannonEntropy_map_le q π
  by_cases htop : α = ∞
  · subst htop
    rw [InformationTheory.pmfRenyiEntropy_top, InformationTheory.pmfRenyiEntropy_top,
      InformationTheory.pmfMinEntropy_def, InformationTheory.pmfMinEntropy_def]
    exact EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.mpr (ENNReal.log_monotone
      (iSup_le fun x ↦ (apply_le_map_apply q π x).trans (le_iSup (fun y ↦ (q.map π) y) (π x)))))
  have hr0 : 0 < α.toReal := ENNReal.toReal_pos h0 htop
  have hr1 : α.toReal ≠ 1 := fun h ↦ h1 ((ENNReal.toReal_eq_one_iff α).mp h)
  have hofReal : α = ENNReal.ofReal α.toReal := (ENNReal.ofReal_toReal htop).symm
  rcases lt_or_gt_of_ne hr1 with hr_lt | hr_gt
  · by_cases hq_top : renyiMoment α.toReal q = ⊤
    · have hpos_inv : 0 < (1 - α.toReal)⁻¹ := inv_pos.mpr (sub_pos.mpr hr_lt)
      rw [InformationTheory.pmfRenyiEntropy_of_ne h0 h1 htop,
        InformationTheory.pmfRenyiEntropy_of_ne h0 h1 htop, ← renyiMoment_def, ← renyiMoment_def,
        hq_top, ENNReal.log_top, EReal.coe_mul_top_of_pos hpos_inv, EReal.toENNReal_top]
      exact le_top
    · have hmap_top : renyiMoment α.toReal (q.map π) ≠ ⊤ :=
        ne_top_of_le_ne_top hq_top (renyiMoment_map_le_of_lt_one q π hr0 hr_lt)
      rw [hofReal, ← renyiEntropy_def, ← renyiEntropy_def,
        (renyiEntropy_eq_ofReal_of_ne_one (q.map π) hr0 hr1 hmap_top).1,
        (renyiEntropy_eq_ofReal_of_ne_one q hr0 hr1 hq_top).1,
        ENNReal.ofReal_le_ofReal_iff (renyiEntropy_eq_ofReal_of_ne_one q hr0 hr1 hq_top).2]
      exact mul_le_mul_of_nonneg_left
        (Real.log_le_log (ENNReal.toReal_pos (renyiMoment_pos (q.map π)).ne' hmap_top)
          (ENNReal.toReal_mono hq_top (renyiMoment_map_le_of_lt_one q π hr0 hr_lt)))
        (inv_nonneg.mpr (sub_nonneg.mpr hr_lt.le))
  · have hq_top : renyiMoment α.toReal q ≠ ⊤ :=
      ((renyiMoment_le_one_of_one_lt q hr_gt).trans_lt ENNReal.one_lt_top).ne
    have hmap_top : renyiMoment α.toReal (q.map π) ≠ ⊤ :=
      ((renyiMoment_le_one_of_one_lt (q.map π) hr_gt).trans_lt ENNReal.one_lt_top).ne
    rw [hofReal, ← renyiEntropy_def, ← renyiEntropy_def,
      (renyiEntropy_eq_ofReal_of_ne_one (q.map π) hr0 hr1 hmap_top).1,
      (renyiEntropy_eq_ofReal_of_ne_one q hr0 hr1 hq_top).1,
      ENNReal.ofReal_le_ofReal_iff (renyiEntropy_eq_ofReal_of_ne_one q hr0 hr1 hq_top).2]
    exact mul_le_mul_of_nonpos_left
      (Real.log_le_log (ENNReal.toReal_pos (renyiMoment_pos q).ne' hq_top)
        (ENNReal.toReal_mono hmap_top (le_renyiMoment_map_of_one_lt q π hr_gt)))
      (inv_nonpos.mpr (sub_nonpos.mpr hr_gt.le))

private lemma pmfShannonEntropy_iidTuplePMF {G : Type*} (p : PMF G) (h : ℕ) :
    InformationTheory.pmfShannonEntropy (iidTuplePMF p h) =
      h * InformationTheory.pmfShannonEntropy p := by
  induction h with
  | zero => rw [iidTuplePMF, InformationTheory.pmfShannonEntropy_pure, Nat.cast_zero, zero_mul]
  | succ h ih =>
    rw [iidTuplePMF]
    have heq : (p.prod (iidTuplePMF p h)).map (fun x ↦ Fin.cons x.1 x.2) =
        (p.prod (iidTuplePMF p h)).map (finConsEquiv G h) := rfl
    rw [heq, ← InformationTheory.pmfRenyiEntropy_one,
      InformationTheory.pmfRenyiEntropy_map_equiv (finConsEquiv G h) 1,
      InformationTheory.pmfRenyiEntropy_prod 1 p (iidTuplePMF p h),
      InformationTheory.pmfRenyiEntropy_one, InformationTheory.pmfRenyiEntropy_one, ih,
      Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]

/-- Subadditivity of Shannon entropy for the unordered $h$-multiset law:
$H(U_h) \le h H(X)$. -/
theorem pmfShannonEntropy_multisetLaw_le_mul {G : Type*} (p : PMF G) (h : ℕ) :
    InformationTheory.pmfShannonEntropy (multisetLaw p h) ≤
      h * InformationTheory.pmfShannonEntropy p := by
  rw [multisetLaw_def]
  exact (pmfShannonEntropy_map_le (iidTuplePMF p h) (tupleToSym h)).trans_eq
    (pmfShannonEntropy_iidTuplePMF p h)

private lemma map_apply_of_injOn {X Y : Type*} (q : PMF X) {f : X → Y}
    (hinj : Set.InjOn f q.support) {x : X} (hx : x ∈ q.support) : (q.map f) (f x) = q x := by
  classical
  rw [PMF.map_apply]; refine (tsum_eq_single x fun x' hx' ↦ ?_).trans (ite_eq_left rfl)
  by_cases hx's : x' ∈ q.support
  · exact ite_eq_right fun hfx ↦ False.elim (hx' (hinj hx's hx hfx.symm))
  · rw [(q.apply_eq_zero_iff x').mpr hx's, ite_self]

private lemma tsum_comp_map_of_injOn {X Y : Type*} (q : PMF X) {f : X → Y}
    (hinj : Set.InjOn f q.support) (g : ℝ≥0∞ → ℝ≥0∞) (hg0 : g 0 = 0) :
    ∑' y : Y, g ((q.map f) y) = ∑' x : X, g (q x) := by
  let f' : q.support → Y := fun x ↦ f x.1
  have hf' : Function.Injective f' := fun x₁ x₂ h ↦ Subtype.ext (hinj x₁.2 x₂.2 h)
  have h1 : ∑' x : X, g (q x) = ∑' x : q.support, g (q x.1) :=
    (tsum_subtype_eq_of_support_subset (f := fun x ↦ g (q x)) (s := q.support) fun x hx ↦ by
      by_contra hsupp; rw [Function.mem_support, (q.apply_eq_zero_iff x).mpr hsupp, hg0] at hx
      exact hx rfl).symm
  have h2 : ∑' y : Y, g ((q.map f) y) = ∑' x : q.support, g ((q.map f) (f' x)) := by
    refine (Function.Injective.tsum_eq (f := fun y ↦ g ((q.map f) y)) hf' fun y hy ↦ ?_).symm
    have hy_supp : y ∈ (q.map f).support := by
      by_contra hnot
      rw [Function.mem_support, (PMF.apply_eq_zero_iff (q.map f) y).mpr hnot, hg0] at hy
      exact hy rfl
    rcases (PMF.mem_support_map_iff f q y).mp hy_supp with ⟨x, hx, hfx⟩; exact ⟨⟨x, hx⟩, hfx⟩
  rw [h1, h2]; exact tsum_congr fun x ↦ congrArg g (map_apply_of_injOn q hinj x.2)

/-- Invariance of `renyiMoment α` under maps injective on `q.support`. -/
theorem renyiMoment_map_of_injOn {X Y : Type*} (q : PMF X) {f : X → Y}
    (hinj : Set.InjOn f q.support) {α : ℝ} (hα : 0 < α) :
    renyiMoment α (q.map f) = renyiMoment α q :=
  tsum_comp_map_of_injOn q hinj (· ^ α) (ENNReal.zero_rpow_of_pos hα)

/-- Invariance of `pmfRenyiEntropy α` under maps injective on `q.support`. -/
theorem pmfRenyiEntropy_map_of_injOn {X Y : Type*} (q : PMF X) {f : X → Y}
    (hinj : Set.InjOn f q.support) (α : ℝ≥0∞) :
    InformationTheory.pmfRenyiEntropy α (q.map f) = InformationTheory.pmfRenyiEntropy α q := by
  by_cases h0 : α = 0
  · subst h0; rw [InformationTheory.pmfRenyiEntropy_zero, InformationTheory.pmfRenyiEntropy_zero,
      InformationTheory.pmfHartleyEntropy_def, InformationTheory.pmfHartleyEntropy_def,
      PMF.support_map, hinj.encard_image]
  by_cases h1 : α = 1
  · subst h1; rw [InformationTheory.pmfRenyiEntropy_one, InformationTheory.pmfRenyiEntropy_one,
      InformationTheory.pmfShannonEntropy_def, InformationTheory.pmfShannonEntropy_def]
    exact tsum_comp_map_of_injOn q hinj
      (fun t ↦ ENNReal.ofReal (-t.toReal * Real.log t.toReal)) (by simp)
  by_cases htop : α = ∞
  · subst htop; refine le_antisymm (pmfRenyiEntropy_map_le ∞ q f) ?_
    rw [InformationTheory.pmfRenyiEntropy_top, InformationTheory.pmfRenyiEntropy_top,
      InformationTheory.pmfMinEntropy_def, InformationTheory.pmfMinEntropy_def]
    have hsup : (⨆ y, (q.map f) y) ≤ ⨆ x, q x := iSup_le fun y ↦ by
      by_cases hy : y ∈ (q.map f).support
      · obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff f q y).mp hy
        rw [map_apply_of_injOn q hinj hx]; exact le_iSup q x
      · rw [(PMF.apply_eq_zero_iff (q.map f) y).mpr hy]; exact bot_le
    exact EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.mpr (ENNReal.log_monotone hsup))
  have hr0 : 0 < α.toReal := ENNReal.toReal_pos h0 htop
  rw [InformationTheory.pmfRenyiEntropy_of_ne h0 h1 htop,
    InformationTheory.pmfRenyiEntropy_of_ne h0 h1 htop]
  have hmom := renyiMoment_map_of_injOn q hinj hr0
  rw [renyiMoment_def, renyiMoment_def] at hmom; rw [hmom]

/-- Product of pushforward distributions equals pushforward of the product distribution. -/
theorem prod_map_prod {X₁ X₂ Y₁ Y₂ : Type*} (p₁ : PMF X₁) (p₂ : PMF X₂)
    (f₁ : X₁ → Y₁) (f₂ : X₂ → Y₂) :
    (p₁.map f₁).prod (p₂.map f₂) = (p₁.prod p₂).map (Prod.map f₁ f₂) := by
  ext ⟨y₁, y₂⟩
  classical
  simp only [PMF.prod_apply, PMF.map_apply]; rw [ennreal_tsum_mul_tsum]
  refine tsum_congr fun ⟨x₁, x₂⟩ ↦ ?_
  by_cases h1 : y₁ = f₁ x₁ <;> by_cases h2 : y₂ = f₂ x₂ <;> simp [h1, h2, Prod.ext_iff]

/-- Functoriality of `iidTuplePMF` under pushforward `p.map f`. -/
theorem iidTuplePMF_map {G G' : Type*} (p : PMF G) (f : G → G') (h : ℕ) :
    iidTuplePMF (p.map f) h = (iidTuplePMF p h).map (fun a i ↦ f (a i)) := by
  induction h with
  | zero => rw [iidTuplePMF, iidTuplePMF, PMF.pure_map]; congr 1; exact Subsingleton.elim _ _
  | succ h ih =>
    rw [iidTuplePMF, iidTuplePMF, ih, prod_map_prod, PMF.map_comp, PMF.map_comp]
    congr 1; funext ⟨x, a⟩; ext i; refine Fin.cases rfl (fun _ ↦ rfl) i

/-- Functoriality of `multisetLaw` under pushforward `p.map f`. -/
theorem multisetLaw_map {G G' : Type*} (p : PMF G) (f : G → G') (h : ℕ) :
    multisetLaw (p.map f) h = (multisetLaw p h).map (Sym.map f) := by
  rw [multisetLaw_def, multisetLaw_def, iidTuplePMF_map, PMF.map_comp, PMF.map_comp]
  congr 1; funext a; apply Sym.ext; dsimp only [Function.comp_apply]
  rw [Sym.coe_map, tupleToSym_coe, tupleToSym_coe, Multiset.map_coe, List.map_ofFn]; rfl

/-- Injectivity of `Sym.map f` on $h$-multisets supported on a set `s` where `f` is injective. -/
theorem sym_map_injOn {G G' : Type*} {s : Set G} {f : G → G'} (hf : Set.InjOn f s)
    {h : ℕ} : Set.InjOn (Sym.map f : Sym G h → Sym G' h) { u : Sym G h | ∀ a ∈ u, a ∈ s } := by
  intro u₁ hu₁ u₂ hu₂ hmap; apply Sym.ext
  have hm : ((u₁ : Multiset G).map f) = ((u₂ : Multiset G).map f) := by
    simpa [Sym.coe_map] using congrArg Sym.toMultiset hmap
  classical
  ext x; by_cases hx : x ∈ s
  · have hcount : ∀ u : Sym G h, (∀ a ∈ u, a ∈ s) →
        Multiset.count (f x) ((u : Multiset G).map f) = Multiset.count x (u : Multiset G) := by
      intro u hu; rw [Multiset.count_map]
      have hfilt : ((u : Multiset G).filter fun a ↦ f x = f a) =
          (u : Multiset G).filter fun a ↦ x = a :=
        Multiset.filter_congr fun a ha ↦ ⟨fun hfa ↦ hf hx (hu a ha) hfa, fun hxa ↦ hxa ▸ rfl⟩
      rw [hfilt, Multiset.count_eq_card_filter_eq]
    rw [← hcount u₁ hu₁, ← hcount u₂ hu₂, hm]
  · exact (Multiset.count_eq_zero.mpr fun hmem ↦ hx (hu₁ x hmem)).trans
      (Multiset.count_eq_zero.mpr fun hmem ↦ hx (hu₂ x hmem)).symm

/-- Closure of an `AddSubgroup` under multiset sums. -/
theorem multiset_sum_mem_addSubgroup {G : Type*} [AddCommGroup G] (H : AddSubgroup G)
    (m : Multiset G) (hm : ∀ a ∈ m, a ∈ H) : m.sum ∈ H := by
  induction m using Multiset.induction_on with
  | empty => simp [zero_mem]
  | cons a m ih =>
    rw [Multiset.sum_cons]
    exact add_mem (hm a (Multiset.mem_cons_self a m))
      (ih fun b hb ↦ hm b (Multiset.mem_cons_of_mem hb))

end DataProcessingAndInvariance

end Papers.arxiv_2609_23922
end

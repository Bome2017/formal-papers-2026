module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaibhav Keshari, Taher I. Mayassi, Madeti
   Prabhakar, Mohamad N. Nasser, "Presentations and Representations of the Multi-Virtual Twin
   Group and Associated Subgroups", arXiv:2605.13090, https://arxiv.org/abs/2605.13090. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_13090.PureConjugation

import Mathlib.Data.ZMod.Basic

/-!
# Presentation of the Multi-Virtual Pure Twin Group $M_kVPT_n$

This module formalizes the presentation of $M_kVPT_n$ from Section 3 of Keshari, Mayassi,
Prabhakar, and Nasser (`arXiv:2605.13090`, Theorem 3.2, lines 496–594), together with
counterexamples proving that the literal relation list printed in displays (3.10)–(3.16) omits
necessary type-$0$ relations, plus shared presentation helpers reused for $M_kVHT_n$ in
`Papers.arxiv_2605_13090.SemiPurePresentation`.

## Main declarations

* `PureTwinGen`, `pureGenWord`, `SemiPureTwinGen`, `semiPureGenWord`, `optToFin`: generator types
  and unified free-group generator words for $M_kVPT_n$ and $M_kVHT_n$.
* `LiteralPureTwinRel`, `literalPureTwinRels`, `LiteralPureMultiVirtualTwinGroup`: literal
  presentation (3.10)–(3.16) from Theorem 3.2.
* `PureTwinRel`, `pureTwinRels`, `PureMultiVirtualTwinGroup`, `purePresGen`, `pureToSubgroup`,
  `purePermAct`, `purePresentationEquiv`: completed presentation and group isomorphism with
  $M_kVPT_n$ for all $k \ge 1, n \in \mathbb{N}$.
* `literalPureTwinRels_1_2_eq_empty`, `literalPure_1_2_nonabelian`, `pureSubgroup_1_2_comm`,
  `not_nonempty_mulEquiv_literalPure_pureSubgroup_1_2`, `literalPure_zero_pos_not_commute_2_4`,
  `pureGen_zero_pos_commute_2_4`: counterexamples to the literal relation list of Theorem 3.2.

## Formalization Notes

* Theorem 3.2 (`main.tex:496-508`): displays (3.10)–(3.16) omit $\lambda_{i,j}^0 \lambda_{j,i}^0
  = 1$ and $\lambda_{i,j}^0 \lambda_{c,d}^\gamma = \lambda_{c,d}^\gamma \lambda_{i,j}^0$.
-/

public section

namespace Papers.arxiv_2605_13090

open TauCeti

/-- Generators of the presentations of $M_kVPT_n$ and $M_kVHT_n$: `zero a b hab` (type-$0$,
$a \neq b$) and `pos β a b hab` (type $\beta + 1$, $a < b$, $\beta \in \mathrm{Fin}(k - 1)$). -/
inductive PureTwinGen (k n : ℕ) : Type
  | zero (a b : Fin n) (hab : a ≠ b) : PureTwinGen k n
  | pos (β : Fin (k - 1)) (a b : Fin n) (hab : a < b) : PureTwinGen k n
  deriving DecidableEq

/-- Unified free-group generator word for $M_kVPT_n$: sends `none` to $\lambda_{a,b}^0$,
`some β` with $a < b$ to $\lambda_{a,b}^{\beta+1}$, and `some β` with $b < a$ to
$(\lambda_{b,a}^{\beta+1})^{-1}$. -/
def pureGenWord (k n : ℕ) :
    Option (Fin (k - 1)) → (a b : Fin n) → a ≠ b → FreeGroup (PureTwinGen k n)
  | none, a, b, hab => FreeGroup.of (.zero a b hab)
  | some β, a, b, hab =>
    if h : a < b then FreeGroup.of (.pos β a b h)
    else (FreeGroup.of (.pos β b a (lt_of_le_of_ne (le_of_not_gt h) hab.symm)))⁻¹

@[simp] theorem pureGenWord_none (k n : ℕ) (a b : Fin n) (hab : a ≠ b) :
    pureGenWord k n none a b hab = FreeGroup.of (.zero a b hab) := by rfl

theorem pureGenWord_some_lt (k n : ℕ) (β : Fin (k - 1)) {a b : Fin n} (h : a < b) :
    pureGenWord k n (some β) a b h.ne = FreeGroup.of (.pos β a b h) := by simp [pureGenWord, h]

theorem pureGenWord_some_gt (k n : ℕ) (β : Fin (k - 1)) {a b : Fin n} (h : b < a) :
    pureGenWord k n (some β) a b h.ne.symm = (FreeGroup.of (.pos β b a h))⁻¹ := by
  have hnot : ¬ (a < b) := not_lt.mpr h.le; simp [pureGenWord, hnot]

/-- Generators of the presentation of $M_kVHT_n$ ($\kappa_{a,b}^0$ for $a \neq b$ and
$\kappa_{a,b}^{\beta+1}$ for $a < b$, $\beta \in \mathrm{Fin}(k - 1)$). -/
abbrev SemiPureTwinGen (k n : ℕ) : Type := PureTwinGen k n

/-- Unified free-group generator word for $M_kVHT_n$ ($\kappa_{a,b}^0$ and
$\kappa_{a,b}^{\beta+1}$ with $\kappa_{b,a}^{\beta+1} = (\kappa_{a,b}^{\beta+1})^{-1}$). -/
abbrev semiPureGenWord (k n : ℕ) :
    Option (Fin (k - 1)) → (a b : Fin n) → a ≠ b → FreeGroup (SemiPureTwinGen k n) :=
  pureGenWord k n

/-- Definitional equation for `semiPureGenWord`. -/
theorem semiPureGenWord_def (k n : ℕ) (α : Option (Fin (k - 1))) (a b : Fin n) (hab : a ≠ b) :
    semiPureGenWord k n α a b hab = pureGenWord k n α a b hab := rfl

/-- Map `Option (Fin (k - 1))` to `Fin k` sending `none ↦ 0` and `some β ↦ β + 1`. -/
def optToFin {k : ℕ} (hk : 1 ≤ k) : Option (Fin (k - 1)) → Fin k
  | none => ⟨0, hk⟩
  | some β => MultiVirtualTwinGroup.posFin hk β

@[simp] theorem optToFin_none {k : ℕ} (hk : 1 ≤ k) : optToFin hk none = ⟨0, hk⟩ := by rfl
@[simp] theorem optToFin_some {k : ℕ} (hk : 1 ≤ k) (β : Fin (k - 1)) :
    optToFin hk (some β) = MultiVirtualTwinGroup.posFin hk β := by rfl

section SharedHelpers
open MultiVirtualTwinGroup BraidGroup

private lemma fin_mk_ne {n a b : ℕ} {ha : a < n} {hb : b < n} (h : a ≠ b) :
    (⟨a, ha⟩ : Fin n) ≠ ⟨b, hb⟩ := fun heq ↦ h (congrArg Fin.val heq)
private lemma strand_mk {n m : ℕ} (h : m < n - 1) : strand (n := n) ⟨m, h⟩ = ⟨m, by omega⟩ :=
  Fin.ext (val_strand _)
private lemma strandSucc_mk {n m : ℕ} (h : m < n - 1) :
    strandSucc (n := n) ⟨m, h⟩ = ⟨m + 1, by omega⟩ := Fin.ext (val_strandSucc _)
/-- The transpositions `(0 1)` and `(1 2)` in `S_3` do not commute. -/
theorem swap_01_12_ne :
    Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 ≠ Equiv.swap 1 2 * Equiv.swap 0 1 := fun h ↦
  absurd (congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ 0) h) (by decide)
/-- Far indices `|i - j| ≥ 2` produce four pairwise distinct strand endpoints. -/
theorem strand_pair_ne {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) : strand i ≠ strand j ∧
    strand i ≠ strandSucc j ∧ strandSucc i ≠ strand j ∧ strandSucc i ≠ strandSucc j := by
  have hnd := nodup_strand_strandSucc_strand_strandSucc h
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  exact ⟨hnd.1.2.1, hnd.1.2.2, hnd.2.1.1, hnd.2.1.2⟩
/-- A transposition at `i` fixes both strand endpoints of any far index `j`. -/
theorem transposition_apply_far {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    transposition i (strand j) = strand j ∧ transposition i (strandSucc j) = strandSucc j := by
  have hne := strand_pair_ne h; rw [transposition_eq_swap]
  exact ⟨Equiv.swap_apply_of_ne_of_ne hne.1.symm hne.2.2.1.symm,
    Equiv.swap_apply_of_ne_of_ne hne.2.1.symm hne.2.2.2.symm⟩
/-- Action of adjacent transpositions `i` and `j = i + 1` on their three strands. -/
theorem transposition_apply_adj {n : ℕ} {i j : Fin (n - 1)} (hij : (i : ℕ) + 1 = j) :
    transposition i (strandSucc j) = strandSucc j ∧ transposition j (strand i) = strand i ∧
    transposition j (strandSucc i) = strandSucc j := by
  have hji := strand_eq_strandSucc_of_succ hij
  refine ⟨?_, ?_, by rw [← hji]; exact transposition_apply_strand j⟩ <;> rw [transposition_eq_swap]
  · exact Equiv.swap_apply_of_ne_of_ne (strand_ne_strandSucc_of_succ hij).symm
      (hji ▸ (strand_ne_strandSucc j).symm)
  · exact Equiv.swap_apply_of_ne_of_ne (hji ▸ strand_ne_strandSucc i)
      (strand_ne_strandSucc_of_succ hij)
private lemma perm_extend {n : ℕ} (σ : Equiv.Perm (Fin n)) (p y : Fin n) :
    (σ * Equiv.swap p (σ⁻¹ y)) p = y ∧
      ∀ q : Fin n, q ≠ p → σ q ≠ y → (σ * Equiv.swap p (σ⁻¹ y)) q = σ q :=
  ⟨by rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]; exact σ.apply_symm_apply y, fun q hqp hqy ↦
    by rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hqp fun h ↦
      hqy (by rw [h]; exact σ.apply_symm_apply y)]⟩
private lemma exists_perm_two {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    ∃ (h2 : 2 ≤ n) (π : Equiv.Perm (Fin n)), π ⟨0, by omega⟩ = a ∧ π ⟨1, by omega⟩ = b := by
  have h2 : 2 ≤ n := by have := Fin.val_ne_of_ne hab; omega
  have h0 : Equiv.swap ⟨0, by omega⟩ a ⟨0, by omega⟩ = a := Equiv.swap_apply_left _ _
  have he := perm_extend (Equiv.swap ⟨0, by omega⟩ a) ⟨1, by omega⟩ b
  exact ⟨h2, _, (he.2 _ (fin_mk_ne (by omega)) (h0.symm ▸ hab)).trans h0, he.1⟩
private lemma exists_perm_three {n : ℕ} {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ (h3 : 3 ≤ n) (π : Equiv.Perm (Fin n)),
      π ⟨0, by omega⟩ = a ∧ π ⟨1, by omega⟩ = b ∧ π ⟨2, by omega⟩ = c := by
  have h3 : 3 ≤ n := by
    have := a.isLt; have := b.isLt; have := c.isLt
    have := Fin.val_ne_of_ne hab; have := Fin.val_ne_of_ne hac; have := Fin.val_ne_of_ne hbc
    omega
  obtain ⟨_, σ, h0, h1⟩ := exists_perm_two hab; have he := perm_extend σ ⟨2, by omega⟩ c
  exact ⟨h3, _, (he.2 _ (fin_mk_ne (by omega)) (h0.symm ▸ hac)).trans h0,
    (he.2 _ (fin_mk_ne (by omega)) (h1.symm ▸ hbc)).trans h1, he.1⟩
private lemma exists_perm_four {n : ℕ} {a b c d : Fin n} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : ∃ (h4 : 4 ≤ n) (π : Equiv.Perm (Fin n)),
    π ⟨0, by omega⟩ = a ∧ π ⟨1, by omega⟩ = b ∧ π ⟨2, by omega⟩ = c ∧ π ⟨3, by omega⟩ = d := by
  have h4 : 4 ≤ n := by
    have := a.isLt; have := b.isLt; have := c.isLt; have := d.isLt
    have := Fin.val_ne_of_ne hab; have := Fin.val_ne_of_ne hac; have := Fin.val_ne_of_ne had
    have := Fin.val_ne_of_ne hbc; have := Fin.val_ne_of_ne hbd; have := Fin.val_ne_of_ne hcd
    omega
  obtain ⟨_, σ, h0, h1, h2⟩ := exists_perm_three hab hac hbc
  have he := perm_extend σ ⟨3, by omega⟩ d
  exact ⟨h4, _, (he.2 _ (fin_mk_ne (by omega)) (h0.symm ▸ had)).trans h0,
    (he.2 _ (fin_mk_ne (by omega)) (h1.symm ▸ hbd)).trans h1,
    (he.2 _ (fin_mk_ne (by omega)) (h2.symm ▸ hcd)).trans h2, he.1⟩
private lemma comm_mul_mul {G : Type*} [Group G] {a b c d : G}
    (hac : a * c = c * a) (had : a * d = d * a) (hbc : b * c = c * b) (hbd : b * d = d * b) :
    (a * b) * (c * d) = (c * d) * (a * b) := by
  rw [mul_assoc a, ← mul_assoc b, hbc, mul_assoc c, hbd, ← mul_assoc a, hac, mul_assoc c,
    ← mul_assoc a, had, mul_assoc, mul_assoc]
private lemma conj_mul2 {G : Type*} [Group G] (g a b c d : G) (h : a * b = c * d) :
    (g * a * g⁻¹) * (g * b * g⁻¹) = (g * c * g⁻¹) * (g * d * g⁻¹) := by
  simpa only [mul_assoc, inv_mul_cancel_left] using congrArg (fun x ↦ g * x * g⁻¹) h
private lemma conj_mul3 {G : Type*} [Group G] (g a b c d e f : G) (h : a * b * c = d * e * f) :
    (g * a * g⁻¹) * (g * b * g⁻¹) * (g * c * g⁻¹) =
      (g * d * g⁻¹) * (g * e * g⁻¹) * (g * f * g⁻¹) := by
  simpa only [mul_assoc, inv_mul_cancel_left] using congrArg (fun x ↦ g * x * g⁻¹) h
private lemma pureGen_adj_eq {k n : ℕ} (hk : 1 ≤ k) (α : Fin k) (i : Fin (n - 1)) :
    pureGen k n hk α (strand i) (strandSucc i) (strand_ne_strandSucc i) =
      if (α : ℕ) = 0 then virtualGen ⟨0, hk⟩ i * twinGen i
      else virtualGen ⟨0, hk⟩ i * virtualGen α i := by
  by_cases hα : (α : ℕ) = 0
  · obtain rfl : α = ⟨0, hk⟩ := Fin.ext hα; simp [pureGen_zero_adj_right]
  · obtain ⟨β, rfl⟩ : ∃ β : Fin (k - 1), α = posFin hk β :=
      ⟨⟨α.1 - 1, by omega⟩, Fin.ext (by simp [val_posFin]; omega)⟩
    simp [val_posFin, pureGen_pos_adj_right]
private lemma pureGen_mk_adj {k n m : ℕ} (hk : 1 ≤ k) (α : Fin k) (h : m < n - 1) :
    pureGen k n hk α ⟨m, by omega⟩ ⟨m + 1, by omega⟩ (fin_mk_ne (by omega)) =
      if (α : ℕ) = 0 then virtualGen ⟨0, hk⟩ ⟨m, h⟩ * twinGen ⟨m, h⟩
      else virtualGen ⟨0, hk⟩ ⟨m, h⟩ * virtualGen α ⟨m, h⟩ :=
  (show _ = pureGen k n hk α (strand ⟨m, h⟩) (strandSucc ⟨m, h⟩) (strand_ne_strandSucc _) by
    congr 1; exacts [(strand_mk h).symm, (strandSucc_mk h).symm]).trans (pureGen_adj_eq hk α ⟨m, h⟩)
private lemma pureGen_zero_two_r1 {k n : ℕ} (hk : 1 ≤ k) (h3 : 3 ≤ n) (β : Fin (k - 1)) :
    pureGen k n hk (posFin hk β) ⟨0, by omega⟩ ⟨2, by omega⟩ (fin_mk_ne (by omega)) =
      virtualGen ⟨0, hk⟩ ⟨1, by omega⟩ * (virtualGen ⟨0, hk⟩ ⟨0, by omega⟩ *
        virtualGen (posFin hk β) ⟨0, by omega⟩) * virtualGen ⟨0, hk⟩ ⟨1, by omega⟩ := by
  rw [pureGen_lt_pos hk β (by simp [Fin.lt_def])]
  have h1 : (2 : ℕ) - 0 - 1 = 1 := rfl; rw [h1, conjUp_succ_of_lt hk 0 0 _ (by omega), conjUp_zero]
private lemma pureGen_zero_two_r0 {k n : ℕ} (hk : 1 ≤ k) (h3 : 3 ≤ n) (β : Fin (k - 1)) :
    pureGen k n hk (posFin hk β) ⟨0, by omega⟩ ⟨2, by omega⟩ (fin_mk_ne (by omega)) =
      virtualGen ⟨0, hk⟩ ⟨0, by omega⟩ * (virtualGen ⟨0, hk⟩ ⟨1, by omega⟩ *
        virtualGen (posFin hk β) ⟨1, by omega⟩) * virtualGen ⟨0, hk⟩ ⟨0, by omega⟩ := by
  have hconj := permSection_conj_pureGen k n hk (transposition ⟨0, by omega⟩) (posFin hk β)
    (strand ⟨1, by omega⟩) (strandSucc ⟨1, by omega⟩) (strand_ne_strandSucc _)
  rw [permSection_transposition, virtualGen_inv, pureGen_pos_adj_right] at hconj
  have ht1 : transposition (n := n) ⟨0, by omega⟩ (strand ⟨1, by omega⟩) = ⟨0, by omega⟩ :=
    Fin.ext (by rw [val_transposition_apply]; simp [val_strand])
  have ht2 : transposition (n := n) ⟨0, by omega⟩ (strandSucc ⟨1, by omega⟩) = ⟨2, by omega⟩ :=
    Fin.ext (by rw [val_transposition_apply]; simp [val_strandSucc])
  simpa only [ht1, ht2] using hconj.symm
private lemma vpos_r1_r0 {k n : ℕ} (hk : 1 ≤ k) (h3 : 3 ≤ n) (β : Fin (k - 1)) :
    virtualGen (n := n) (posFin hk β) ⟨0, by omega⟩ * virtualGen ⟨0, hk⟩ ⟨1, by omega⟩ *
        virtualGen ⟨0, hk⟩ ⟨0, by omega⟩ =
      virtualGen ⟨0, hk⟩ ⟨1, by omega⟩ * virtualGen ⟨0, hk⟩ ⟨0, by omega⟩ *
        virtualGen (posFin hk β) ⟨1, by omega⟩ := by
  simpa only [mul_inv_rev, virtualGen_inv, mul_assoc] using congrArg Inv.inv
    (virtualGen_mixed_braid_left (k := k) (n := n) (α := ⟨0, hk⟩) (β := posFin hk β)
      (zero_lt_posFin hk β) (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) rfl)
private lemma vpos_r0_r1 {k n : ℕ} (hk : 1 ≤ k) (h3 : 3 ≤ n) (β : Fin (k - 1)) :
    virtualGen (n := n) (posFin hk β) ⟨1, by omega⟩ * virtualGen ⟨0, hk⟩ ⟨0, by omega⟩ *
        virtualGen ⟨0, hk⟩ ⟨1, by omega⟩ =
      virtualGen ⟨0, hk⟩ ⟨0, by omega⟩ * virtualGen ⟨0, hk⟩ ⟨1, by omega⟩ *
        virtualGen (posFin hk β) ⟨0, by omega⟩ :=
  (virtualGen_mixed_braid_left (k := k) (n := n) (α := ⟨0, hk⟩) (β := posFin hk β)
    (zero_lt_posFin hk β) (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) rfl).symm
private lemma far_comm_of_conj {k n : ℕ} (hk : 1 ≤ k)
    (f g : (a b : Fin n) → a ≠ b → MultiVirtualTwinGroup k n)
    (hf : ∀ π a b hab, permSection k n hk π * f a b hab * (permSection k n hk π)⁻¹ =
      f (π a) (π b) (π.injective.ne hab))
    (hg : ∀ π a b hab, permSection k n hk π * g a b hab * (permSection k n hk π)⁻¹ =
      g (π a) (π b) (π.injective.ne hab))
    (hbase : ∀ h4 : 4 ≤ n,
      f (strand ⟨0, by omega⟩) (strandSucc ⟨0, by omega⟩) (strand_ne_strandSucc _) *
        g (strand ⟨2, by omega⟩) (strandSucc ⟨2, by omega⟩) (strand_ne_strandSucc _) =
      g (strand ⟨2, by omega⟩) (strandSucc ⟨2, by omega⟩) (strand_ne_strandSucc _) *
        f (strand ⟨0, by omega⟩) (strandSucc ⟨0, by omega⟩) (strand_ne_strandSucc _))
    {i j c d : Fin n} (hij : i ≠ j) (hic : i ≠ c) (hid : i ≠ d)
    (hjc : j ≠ c) (hjd : j ≠ d) (hcd : c ≠ d) : f i j hij * g c d hcd = g c d hcd * f i j hij := by
  obtain ⟨h4, π, h0, h1, h2, h3⟩ := exists_perm_four hij hic hid hjc hjd hcd
  have hconj := conj_mul2 (permSection k n hk π) _ _ _ _ (hbase h4)
  rw [hf, hg] at hconj; simpa only [strand_mk, strandSucc_mk, h0, h1, h2, h3] using hconj
/-- Far pure generators on four distinct strands commute in `M_kVT_n`. -/
theorem pureGen_far_comm {k n : ℕ} (hk : 1 ≤ k) (α γ : Fin k) {i j c d : Fin n}
    (hij : i ≠ j) (hic : i ≠ c) (hid : i ≠ d) (hjc : j ≠ c) (hjd : j ≠ d) (hcd : c ≠ d) :
    pureGen k n hk α i j hij * pureGen k n hk γ c d hcd =
      pureGen k n hk γ c d hcd * pureGen k n hk α i j hij :=
  far_comm_of_conj hk (pureGen k n hk α) (pureGen k n hk γ)
    (fun π ↦ permSection_conj_pureGen k n hk π α) (fun π ↦ permSection_conj_pureGen k n hk π γ)
    (fun _ ↦ by
      rw [pureGen_adj_eq, pureGen_adj_eq]; split_ifs <;> exact comm_mul_mul
        (virtualGen_mul_virtualGen_comm _ _ (Or.inl le_rfl))
        (by first | exact virtualGen_mul_twinGen_comm _ (Or.inl le_rfl)
                  | exact virtualGen_mul_virtualGen_comm _ _ (Or.inl le_rfl))
        (by first | exact (virtualGen_mul_twinGen_comm _ (Or.inr le_rfl)).symm
                  | exact virtualGen_mul_virtualGen_comm _ _ (Or.inl le_rfl))
        (by first | exact twinGen_mul_twinGen_comm (Or.inl le_rfl)
                  | exact (virtualGen_mul_twinGen_comm _ (Or.inr le_rfl)).symm
                  | exact virtualGen_mul_twinGen_comm _ (Or.inl le_rfl)
                  | exact virtualGen_mul_virtualGen_comm _ _ (Or.inl le_rfl)))
    hij hic hid hjc hjd hcd
/-- Far type-0 semi-pure generators commute in `M_kVT_n`. -/
theorem semiPureGen_zero_far_comm {k n : ℕ} (hk : 1 ≤ k) {i j c d : Fin n}
    (hij : i ≠ j) (hic : i ≠ c) (hid : i ≠ d) (hjc : j ≠ c) (hjd : j ≠ d) (hcd : c ≠ d) :
    semiPureGen k n hk ⟨0, hk⟩ i j hij * semiPureGen k n hk ⟨0, hk⟩ c d hcd =
      semiPureGen k n hk ⟨0, hk⟩ c d hcd * semiPureGen k n hk ⟨0, hk⟩ i j hij :=
  far_comm_of_conj hk (semiPureGen k n hk ⟨0, hk⟩) (semiPureGen k n hk ⟨0, hk⟩)
    (fun π ↦ permSection_conj_semiPureGen k n hk π ⟨0, hk⟩)
    (fun π ↦ permSection_conj_semiPureGen k n hk π ⟨0, hk⟩)
    (fun _ ↦ by
      rw [semiPureGen_zero_adj_right, semiPureGen_zero_adj_right]
      exact twinGen_mul_twinGen_comm (Or.inl le_rfl)) hij hic hid hjc hjd hcd
/-- Type-0 and positive-type semi-pure generators on disjoint pairs commute. -/
theorem semiPureGen_zero_pos_far_comm {k n : ℕ} (hk : 1 ≤ k) (γ : Fin (k - 1))
    {i j c d : Fin n} (hij : i ≠ j) (hic : i ≠ c) (hid : i ≠ d) (hjc : j ≠ c)
    (hjd : j ≠ d) (hcd : c ≠ d) :
    semiPureGen k n hk ⟨0, hk⟩ i j hij * semiPureGen k n hk (posFin hk γ) c d hcd =
      semiPureGen k n hk (posFin hk γ) c d hcd * semiPureGen k n hk ⟨0, hk⟩ i j hij :=
  far_comm_of_conj hk (semiPureGen k n hk ⟨0, hk⟩) (semiPureGen k n hk (posFin hk γ))
    (fun π ↦ permSection_conj_semiPureGen k n hk π ⟨0, hk⟩)
    (fun π ↦ permSection_conj_semiPureGen k n hk π (posFin hk γ))
    (fun _ ↦ by
      rw [semiPureGen_zero_adj_right, semiPureGen_pos_eq, pureGen_pos_adj_right]
      rw [← mul_assoc, (virtualGen_mul_twinGen_comm (k := k) (n := n) ⟨0, hk⟩
        (i := ⟨2, by omega⟩) (j := ⟨0, by omega⟩) (Or.inr le_rfl)).symm, mul_assoc,
        (virtualGen_mul_twinGen_comm (k := k) (n := n) (posFin hk γ)
          (i := ⟨2, by omega⟩) (j := ⟨0, by omega⟩) (Or.inr le_rfl)).symm, ← mul_assoc])
    hij hic hid hjc hjd hcd
private lemma pureGen_triple_template {k n : ℕ} (hk : 1 ≤ k) (α β : Fin (k - 1)) (γ : Fin k)
    {i j c : Fin n} (hij : i ≠ j) (hic : i ≠ c) (hjc : j ≠ c)
    (hbase : ∀ h3 : 3 ≤ n, ∃ X0 X1 : MultiVirtualTwinGroup k n,
      pureGen k n hk γ ⟨1, by omega⟩ ⟨2, by omega⟩ (fin_mk_ne (by omega)) =
        virtualGen ⟨0, hk⟩ ⟨1, by omega⟩ * X1 ∧
      X1 * virtualGen ⟨0, hk⟩ ⟨0, by omega⟩ * virtualGen ⟨0, hk⟩ ⟨1, by omega⟩ =
        virtualGen ⟨0, hk⟩ ⟨0, by omega⟩ * virtualGen ⟨0, hk⟩ ⟨1, by omega⟩ * X0 ∧
      virtualGen (posFin hk α) ⟨1, by omega⟩ * virtualGen (posFin hk β) ⟨0, by omega⟩ * X1 =
        X0 * virtualGen (posFin hk β) ⟨1, by omega⟩ * virtualGen (posFin hk α) ⟨0, by omega⟩) :
    pureGen k n hk (posFin hk α) i j hij * pureGen k n hk (posFin hk β) i c hic *
        pureGen k n hk γ j c hjc =
      pureGen k n hk γ j c hjc * pureGen k n hk (posFin hk β) i c hic *
        pureGen k n hk (posFin hk α) i j hij := by
  obtain ⟨h3, π, h0, h1, h2⟩ := exists_perm_three hij hic hjc
  obtain ⟨X0, X1, hγ1, hX1, hmid⟩ := hbase h3
  have h01 : pureGen k n hk (posFin hk α) ⟨0, by omega⟩ ⟨1, by omega⟩ (fin_mk_ne (by omega)) =
      virtualGen ⟨0, hk⟩ ⟨0, by omega⟩ * virtualGen (posFin hk α) ⟨0, by omega⟩ := by
    simpa [val_posFin] using pureGen_mk_adj (n := n) hk (posFin hk α) (m := 0) (by omega)
  have h3eq : pureGen k n hk (posFin hk α) ⟨0, by omega⟩ ⟨1, by omega⟩ (fin_mk_ne (by omega)) *
      pureGen k n hk (posFin hk β) ⟨0, by omega⟩ ⟨2, by omega⟩ (fin_mk_ne (by omega)) *
      pureGen k n hk γ ⟨1, by omega⟩ ⟨2, by omega⟩ (fin_mk_ne (by omega)) =
    pureGen k n hk γ ⟨1, by omega⟩ ⟨2, by omega⟩ (fin_mk_ne (by omega)) *
      pureGen k n hk (posFin hk β) ⟨0, by omega⟩ ⟨2, by omega⟩ (fin_mk_ne (by omega)) *
      pureGen k n hk (posFin hk α) ⟨0, by omega⟩ ⟨1, by omega⟩ (fin_mk_ne (by omega)) := by
    rw [h01, hγ1]
    set r0 := virtualGen (k := k) (n := n) ⟨0, hk⟩ ⟨0, by omega⟩
    set r1 := virtualGen (k := k) (n := n) ⟨0, hk⟩ ⟨1, by omega⟩
    set a0 := virtualGen (k := k) (n := n) (posFin hk α) ⟨0, by omega⟩
    set a1 := virtualGen (k := k) (n := n) (posFin hk α) ⟨1, by omega⟩
    set b0 := virtualGen (k := k) (n := n) (posFin hk β) ⟨0, by omega⟩
    set b1 := virtualGen (k := k) (n := n) (posFin hk β) ⟨1, by omega⟩
    calc _ = r0 * (a0 * r1 * r0) * b0 * (r1 * r1) * X1 := by
          rw [pureGen_zero_two_r1 hk h3 β]; simp only [r0, r1, a0, b0, mul_assoc]
      _ = (r0 * r1 * r0) * (a1 * b0 * X1) := by
          rw [vpos_r1_r0 hk h3 α, virtualGen_mul_self]; simp only [r0, r1, a1, mul_one, mul_assoc]
      _ = r1 * (r0 * r1 * X0) * b1 * a0 := by
          rw [virtualGen_braid (k := k) (n := n) ⟨0, hk⟩ (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩)
            rfl, hmid]; simp only [r0, r1, mul_assoc]
      _ = r1 * X1 * r0 * r1 * b1 * (r0 * r0) * a0 := by
          rw [← hX1, virtualGen_mul_self]; simp only [mul_one, mul_assoc]
      _ = _ := by rw [pureGen_zero_two_r0 hk h3 β]; simp only [r0, r1, a0, b1, mul_assoc]
  have hconj := conj_mul3 (permSection k n hk π) _ _ _ _ _ _ h3eq
  rw [permSection_conj_pureGen, permSection_conj_pureGen, permSection_conj_pureGen] at hconj
  simpa only [h0, h1, h2] using hconj
/-- Yang–Baxter triple relations for pure generators in `M_kVT_n`. -/
theorem pureGen_pos_triple {k n : ℕ} (hk : 1 ≤ k) (α β : Fin (k - 1)) (γ : Fin k)
    {i j c : Fin n} (hij : i ≠ j) (hic : i ≠ c) (hjc : j ≠ c)
    (hcase : (α = β ∧ γ = posFin hk β) ∨ (α < β ∧ γ = posFin hk β) ∨
      (α = β ∧ γ = ⟨0, hk⟩) ∨ ∃ β' : Fin (k - 1), α < β' ∧ β = α ∧ γ = posFin hk β') :
    pureGen k n hk (posFin hk α) i j hij * pureGen k n hk (posFin hk β) i c hic *
        pureGen k n hk γ j c hjc =
      pureGen k n hk γ j c hjc * pureGen k n hk (posFin hk β) i c hic *
        pureGen k n hk (posFin hk α) i j hij := by
  apply pureGen_triple_template hk α β γ hij hic hjc; intro h3
  rcases hcase with ⟨rfl, rfl⟩ | ⟨hαβ, rfl⟩ | ⟨rfl, rfl⟩ | ⟨β', hlt, rfl, rfl⟩
  · exact ⟨_, _, by simpa [val_posFin] using pureGen_mk_adj hk (posFin hk α) (m := 1) (by omega),
      vpos_r0_r1 hk h3 α, (virtualGen_braid (k := k) (n := n) (posFin hk α)
        (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) rfl).symm⟩
  · exact ⟨_, _, by simpa [val_posFin] using pureGen_mk_adj hk (posFin hk β) (m := 1) (by omega),
      vpos_r0_r1 hk h3 β, by simpa only [mul_inv_rev, virtualGen_inv, mul_assoc] using (congrArg
        Inv.inv (virtualGen_mixed_braid_right (k := k) (n := n) ((posFin_lt_posFin_iff hk).mpr hαβ)
          (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) rfl)).symm⟩
  · exact ⟨twinGen ⟨0, by omega⟩, twinGen ⟨1, by omega⟩,
      by simpa using pureGen_mk_adj hk ⟨0, hk⟩ (m := 1) (by omega),
      (virtualGen_twinGen_braid (k := k) (n := n) ⟨0, hk⟩
        (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) rfl).symm, by
        simpa only [mul_inv_rev, virtualGen_inv, twinGen_inv, mul_assoc] using (congrArg Inv.inv
          (virtualGen_twinGen_braid (k := k) (n := n) (posFin hk α)
            (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) rfl)).symm⟩
  · exact ⟨_, _, by simpa [val_posFin] using pureGen_mk_adj hk (posFin hk β') (m := 1) (by omega),
      vpos_r0_r1 hk h3 β', by simpa only [mul_inv_rev, virtualGen_inv, mul_assoc] using (congrArg
        Inv.inv (virtualGen_mixed_braid_left (k := k) (n := n) ((posFin_lt_posFin_iff hk).mpr hlt)
          (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) rfl)).symm⟩
/-- Right-shared-endpoint commutation for positive pure generators. -/
theorem pureGen_pos_share_right {k n : ℕ} (hk : 1 ≤ k) (β : Fin (k - 1)) {i j c : Fin n}
    (hij : i ≠ j) (hic : i ≠ c) (hjc : j ≠ c) :
    pureGen k n hk (posFin hk β) i c hic * pureGen k n hk (posFin hk β) j c hjc =
      pureGen k n hk (posFin hk β) j c hjc * pureGen k n hk (posFin hk β) i c hic := by
  obtain ⟨h3, π, h0, h1, h2⟩ := exists_perm_three hij hic hjc; let p := pureGen k n hk (posFin hk β)
  have hbase : p ⟨0, by omega⟩ ⟨2, by omega⟩ (fin_mk_ne (by omega)) *
        p ⟨1, by omega⟩ ⟨2, by omega⟩ (fin_mk_ne (by omega)) =
      p ⟨1, by omega⟩ ⟨2, by omega⟩ (fin_mk_ne (by omega)) *
        p ⟨0, by omega⟩ ⟨2, by omega⟩ (fin_mk_ne (by omega)) := by
    have h12 : p ⟨1, by omega⟩ ⟨2, by omega⟩ (fin_mk_ne (by omega)) =
        virtualGen ⟨0, hk⟩ ⟨1, by omega⟩ * virtualGen (posFin hk β) ⟨1, by omega⟩ := by
      simpa [p, val_posFin] using pureGen_mk_adj (n := n) hk (posFin hk β) (m := 1) (by omega)
    have hmix : virtualGen (n := n) (posFin hk β) ⟨0, by omega⟩ *
          virtualGen (posFin hk β) ⟨1, by omega⟩ * virtualGen ⟨0, hk⟩ ⟨0, by omega⟩ =
        virtualGen ⟨0, hk⟩ ⟨1, by omega⟩ * virtualGen (posFin hk β) ⟨0, by omega⟩ *
          virtualGen (posFin hk β) ⟨1, by omega⟩ := by
      simpa only [mul_inv_rev, virtualGen_inv, mul_assoc] using congrArg Inv.inv
        (virtualGen_mixed_braid_right (k := k) (n := n) (zero_lt_posFin hk β)
          (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) rfl)
    rw [h12]; dsimp only [p]
    set r0 := virtualGen (k := k) (n := n) ⟨0, hk⟩ ⟨0, by omega⟩
    set r1 := virtualGen (k := k) (n := n) ⟨0, hk⟩ ⟨1, by omega⟩
    set b0 := virtualGen (k := k) (n := n) (posFin hk β) ⟨0, by omega⟩
    set b1 := virtualGen (k := k) (n := n) (posFin hk β) ⟨1, by omega⟩
    have h1 : r1 * r0 * (r1 * r1) * b0 * b1 = r1 * r0 * b0 * b1 := by
      rw [virtualGen_mul_self, mul_one]
    calc _ = r1 * r0 * b0 * (r1 * r1) * b1 := by
          rw [pureGen_zero_two_r1 hk h3 β]; simp only [r0, r1, b0, b1, mul_assoc]
      _ = r1 * (r0 * r1) * (r1 * b0 * b1) := by
          rw [virtualGen_mul_self, mul_one, ← h1]; simp only [mul_assoc]
      _ = r1 * (r0 * r1 * b0) * b1 * r0 := by rw [← hmix]; simp only [mul_assoc]
      _ = r1 * (b1 * r0 * r1) * b1 * r0 := by rw [← vpos_r0_r1 hk h3 β]
      _ = _ := by rw [pureGen_zero_two_r0 hk h3 β]; simp only [r0, r1, b1, mul_assoc]
  have hconj := conj_mul2 (permSection k n hk π) _ _ _ _ hbase
  rw [permSection_conj_pureGen, permSection_conj_pureGen] at hconj
  simpa only [h0, h1, h2] using hconj
/-- Mixed positive/type-0 Yang–Baxter relation for semi-pure generators. -/
theorem semiPureGen_pos_zero_yb {k n : ℕ} (hk : 1 ≤ k) (α : Fin (k - 1)) {i j c : Fin n}
    (hij : i ≠ j) (hic : i ≠ c) (hjc : j ≠ c) :
    semiPureGen k n hk (posFin hk α) i c hic * semiPureGen k n hk (posFin hk α) i j hij *
        semiPureGen k n hk ⟨0, hk⟩ j c hjc =
      semiPureGen k n hk ⟨0, hk⟩ j c hjc * semiPureGen k n hk (posFin hk α) i c hic *
        semiPureGen k n hk (posFin hk α) i j hij := by
  obtain ⟨h3, π, h0, h1, h2⟩ := exists_perm_three hij hic hjc; let sp := semiPureGen k n hk
  have hbase : sp (posFin hk α) ⟨0, by omega⟩ ⟨2, by omega⟩ (fin_mk_ne (by omega)) *
        sp (posFin hk α) ⟨0, by omega⟩ ⟨1, by omega⟩ (fin_mk_ne (by omega)) *
        sp ⟨0, hk⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (fin_mk_ne (by omega)) =
      sp ⟨0, hk⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (fin_mk_ne (by omega)) *
        sp (posFin hk α) ⟨0, by omega⟩ ⟨2, by omega⟩ (fin_mk_ne (by omega)) *
        sp (posFin hk α) ⟨0, by omega⟩ ⟨1, by omega⟩ (fin_mk_ne (by omega)) := by
    have htwin0 := virtualGen_twinGen_braid (k := k) (n := n) ⟨0, hk⟩
      (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) rfl
    have htwinα : virtualGen (n := n) (posFin hk α) ⟨1, by omega⟩ *
          virtualGen (posFin hk α) ⟨0, by omega⟩ * twinGen ⟨1, by omega⟩ =
        twinGen ⟨0, by omega⟩ * virtualGen (posFin hk α) ⟨1, by omega⟩ *
          virtualGen (posFin hk α) ⟨0, by omega⟩ := by
      simpa only [mul_inv_rev, virtualGen_inv, twinGen_inv, mul_assoc] using (congrArg Inv.inv
        (virtualGen_twinGen_braid (k := k) (n := n) (posFin hk α)
          (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) rfl)).symm
    have h01 : pureGen k n hk (posFin hk α) ⟨0, by omega⟩ ⟨1, by omega⟩ (fin_mk_ne (by omega)) =
        virtualGen ⟨0, hk⟩ ⟨0, by omega⟩ * virtualGen (posFin hk α) ⟨0, by omega⟩ := by
      simpa [val_posFin] using pureGen_mk_adj (n := n) hk (posFin hk α) (m := 0) (by omega)
    have hs12 : sp ⟨0, hk⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (fin_mk_ne (by omega)) =
        twinGen ⟨1, by omega⟩ := by
      simpa only [sp, strand_mk (n := n) (m := 1) (by omega), strandSucc_mk (n := n) (m := 1)
        (by omega)] using semiPureGen_zero_adj_right (n := n) hk ⟨1, by omega⟩
    dsimp only [sp] at hs12 ⊢
    rw [semiPureGen_pos_eq, semiPureGen_pos_eq, hs12, pureGen_zero_two_r0 hk h3 α, h01]
    set r0 := virtualGen (k := k) (n := n) ⟨0, hk⟩ ⟨0, by omega⟩
    set r1 := virtualGen (k := k) (n := n) ⟨0, hk⟩ ⟨1, by omega⟩
    set a0 := virtualGen (k := k) (n := n) (posFin hk α) ⟨0, by omega⟩
    set a1 := virtualGen (k := k) (n := n) (posFin hk α) ⟨1, by omega⟩
    have hprod : (r0 * (r1 * a1) * r0) * (r0 * a0) = r0 * r1 * a1 * a0 := by
      calc _ = r0 * r1 * a1 * (r0 * r0) * a0 := by simp only [r0, r1, a0, a1, mul_assoc]
        _ = _ := by rw [virtualGen_mul_self, mul_one]
    rw [hprod, mul_assoc (twinGen _), hprod]
    calc _ = r0 * r1 * (a1 * a0 * twinGen ⟨1, by omega⟩) := by simp only [mul_assoc]
      _ = (r0 * r1 * twinGen ⟨0, by omega⟩) * a1 * a0 := by rw [htwinα]; simp only [mul_assoc]
      _ = _ := by rw [htwin0]; simp only [mul_assoc]
  have hconj := conj_mul3 (permSection k n hk π) _ _ _ _ _ _ hbase
  rw [permSection_conj_semiPureGen, permSection_conj_semiPureGen,
    permSection_conj_semiPureGen] at hconj; simpa only [h0, h1, h2] using hconj
/-- Generator word element inside a presented group on `PureTwinGen k n`. -/
@[expose] def presMk {k n : ℕ} (rels : Set (FreeGroup (PureTwinGen k n)))
    (α : Option (Fin (k - 1))) (a b : Fin n) (hab : a ≠ b) : PresentedGroup rels :=
  PresentedGroup.mk rels (pureGenWord k n α a b hab)
/-- Definitional unfolding of `presMk`. -/
theorem presMk_def {k n : ℕ} (rels : Set (FreeGroup (PureTwinGen k n)))
    (α : Option (Fin (k - 1))) (a b : Fin n) (hab : a ≠ b) :
    PresentedGroup.mk rels (pureGenWord k n α a b hab) = presMk rels α a b hab := rfl
/-- Free-group commutator relator word for two `pureGenWord` generators. -/
abbrev commRelWord {k n : ℕ} (α γ : Option (Fin (k - 1))) {i j c d : Fin n}
    (hij : i ≠ j) (hcd : c ≠ d) : FreeGroup (PureTwinGen k n) :=
  pureGenWord k n α i j hij * pureGenWord k n γ c d hcd *
    (pureGenWord k n γ c d hcd * pureGenWord k n α i j hij)⁻¹
/-- Free-group Yang–Baxter triple relator word for three `pureGenWord` generators. -/
abbrev ybRelWord {k n : ℕ} (α β γ : Option (Fin (k - 1))) {i j c : Fin n}
    (hij : i ≠ j) (hic : i ≠ c) (hjc : j ≠ c) : FreeGroup (PureTwinGen k n) :=
  pureGenWord k n α i j hij * pureGenWord k n β i c hic * pureGenWord k n γ j c hjc *
    (pureGenWord k n γ j c hjc * pureGenWord k n β i c hic * pureGenWord k n α i j hij)⁻¹
private lemma freeGroup_lift_pureGenWord {k n : ℕ} {G : Type*} [Group G]
    (g0 : (a b : Fin n) → a ≠ b → G) (g1 : Fin (k - 1) → (a b : Fin n) → a ≠ b → G)
    (hinv : ∀ β a b hab, (g1 β a b hab)⁻¹ = g1 β b a hab.symm)
    (α : Option (Fin (k - 1))) (a b : Fin n) (hab : a ≠ b) :
    FreeGroup.lift (fun x : PureTwinGen k n ↦ match x with
        | .zero a b hab => g0 a b hab | .pos β a b hab => g1 β a b hab.ne)
      (pureGenWord k n α a b hab) = match α with | none => g0 a b hab | some β => g1 β a b hab := by
  cases α with
  | none => simp [pureGenWord]
  | some β => rcases lt_or_gt_of_ne hab with h | h <;>
      simp [pureGenWord_some_lt, pureGenWord_some_gt, h, hinv]
/-- Homomorphism extensionality on presented groups generated by `PureTwinGen k n`. -/
theorem pres_hom_ext {k n : ℕ} {rels : Set (FreeGroup (PureTwinGen k n))} {G : Type*}
    [Group G] {φ ψ : PresentedGroup rels →* G}
    (h0 : ∀ a b hab, φ (presMk rels none a b hab) = ψ (presMk rels none a b hab))
    (h1 : ∀ β a b hab, φ (presMk rels (some β) a b hab) = ψ (presMk rels (some β) a b hab)) :
    φ = ψ := by
  apply PresentedGroup.ext; rintro (⟨a, b, hab⟩ | ⟨β, a, b, hab⟩)
  · exact h0 a b hab
  · exact (show PresentedGroup.of (rels := rels) (.pos β a b hab) = presMk rels (some β) a b hab.ne
      by simp [presMk, pureGenWord_some_lt k n β hab]; rfl) ▸ h1 β a b hab.ne
/-- Inversion of a positive-type generator word reverses its strand endpoints. -/
theorem pres_pos_inv {k n : ℕ} {rels : Set (FreeGroup (PureTwinGen k n))} (β : Fin (k - 1))
    (a b : Fin n) (hab : a ≠ b) :
    (presMk rels (some β) a b hab)⁻¹ = presMk rels (some β) b a hab.symm := by
  rcases lt_or_gt_of_ne hab with h | h
  · rw [presMk, presMk, pureGenWord_some_lt k n β h, pureGenWord_some_gt k n β h, map_inv]
  · rw [presMk, presMk, pureGenWord_some_gt k n β h, pureGenWord_some_lt k n β h, map_inv, inv_inv]
/-- Uniform far-commutation helper in a presented group on `PureTwinGen k n`. -/
theorem pres_far_comm {k n : ℕ} {rels : Set (FreeGroup (PureTwinGen k n))}
    (h00 : ∀ {i j c d : Fin n} (hij : i ≠ j), i ≠ c → i ≠ d → j ≠ c → j ≠ d → ∀ (hcd : c ≠ d),
      commRelWord none none hij hcd ∈ rels)
    (h01 : ∀ (γ : Fin (k - 1)) {i j c d : Fin n} (hij : i ≠ j), i ≠ c → i ≠ d → j ≠ c → j ≠ d →
      ∀ (hcd : c ≠ d), commRelWord none (some γ) hij hcd ∈ rels)
    (h11 : ∀ {α γ : Fin (k - 1)}, α ≤ γ → ∀ {i j c d : Fin n} (hij : i ≠ j),
      i ≠ c → i ≠ d → j ≠ c → j ≠ d → ∀ (hcd : c ≠ d),
      commRelWord (some α) (some γ) hij hcd ∈ rels)
    (α γ : Option (Fin (k - 1))) {i j c d : Fin n} (hij : i ≠ j) (hic : i ≠ c) (hid : i ≠ d)
    (hjc : j ≠ c) (hjd : j ≠ d) (hcd : c ≠ d) :
    presMk rels α i j hij * presMk rels γ c d hcd =
      presMk rels γ c d hcd * presMk rels α i j hij := by
  cases α with
  | none => cases γ with
    | none => simpa only [map_mul, presMk_def] using
        PresentedGroup.mk_eq_mk_of_mul_inv_mem (h00 hij hic hid hjc hjd hcd)
    | some γ => simpa only [map_mul, presMk_def] using
        PresentedGroup.mk_eq_mk_of_mul_inv_mem (h01 γ hij hic hid hjc hjd hcd)
  | some α => cases γ with
    | none => simpa only [map_mul, presMk_def] using (PresentedGroup.mk_eq_mk_of_mul_inv_mem
        (h01 α hcd hic.symm hjc.symm hid.symm hjd.symm hij)).symm
    | some γ =>
      rcases le_total α γ with hle | hle
      · simpa only [map_mul, presMk_def] using
          PresentedGroup.mk_eq_mk_of_mul_inv_mem (h11 hle hij hic hid hjc hjd hcd)
      · simpa only [map_mul, presMk_def] using (PresentedGroup.mk_eq_mk_of_mul_inv_mem
          (h11 hle hcd hic.symm hjc.symm hid.symm hjd.symm hij)).symm
/-- Strand-permuting endomorphism of `FreeGroup (PureTwinGen k n)`. -/
@[expose] def permFreeEndo {k n : ℕ} (π : Equiv.Perm (Fin n)) :
    FreeGroup (PureTwinGen k n) →* FreeGroup (PureTwinGen k n) :=
  FreeGroup.lift fun g ↦ match g with
    | .zero a b hab => pureGenWord k n none (π a) (π b) (π.injective.ne hab)
    | .pos β a b hab => pureGenWord k n (some β) (π a) (π b) (π.injective.ne hab.ne)
/-- Action of `permFreeEndo` on `pureGenWord`. -/
theorem permFreeEndo_pureGenWord {k n : ℕ} (π : Equiv.Perm (Fin n))
    (α : Option (Fin (k - 1))) (a b : Fin n) (hab : a ≠ b) :
    permFreeEndo π (pureGenWord k n α a b hab) =
      pureGenWord k n α (π a) (π b) (π.injective.ne hab) := by
  cases α with | none => simp [permFreeEndo, pureGenWord] | some β =>
    rcases lt_or_gt_of_ne hab with h | h
    · simp [permFreeEndo, pureGenWord_some_lt k n β h]
    · rw [pureGenWord_some_gt k n β h, map_inv]
      have hof : permFreeEndo π (FreeGroup.of (.pos β b a h)) =
          pureGenWord k n (some β) (π b) (π a) (π.injective.ne h.ne) := by simp [permFreeEndo]
      rw [hof]; rcases lt_or_gt_of_ne (π.injective.ne h.ne) with h' | h'
      · rw [pureGenWord_some_lt k n β h', pureGenWord_some_gt k n β h']
      · rw [pureGenWord_some_gt k n β h', pureGenWord_some_lt k n β h', inv_inv]
/-- Action of `permFreeEndo` on a commutator relator word. -/
theorem permFreeEndo_commRelWord {k n : ℕ} (π : Equiv.Perm (Fin n))
    (α γ : Option (Fin (k - 1))) {i j c d : Fin n} (hij : i ≠ j) (hcd : c ≠ d) :
    permFreeEndo π (commRelWord α γ hij hcd) =
      commRelWord α γ (π.injective.ne hij) (π.injective.ne hcd) := by
  simp only [map_mul, map_inv, permFreeEndo_pureGenWord]
/-- Action of `permFreeEndo` on a Yang–Baxter relator word. -/
theorem permFreeEndo_ybRelWord {k n : ℕ} (π : Equiv.Perm (Fin n))
    (α β γ : Option (Fin (k - 1))) {i j c : Fin n} (hij : i ≠ j) (hic : i ≠ c) (hjc : j ≠ c) :
    permFreeEndo π (ybRelWord α β γ hij hic hjc) =
      ybRelWord α β γ (π.injective.ne hij) (π.injective.ne hic) (π.injective.ne hjc) := by
  simp only [map_mul, map_inv, permFreeEndo_pureGenWord]
private lemma lift_permFreeEndo_eq {k n : ℕ} (rels : Set (FreeGroup (PureTwinGen k n)))
    (π : Equiv.Perm (Fin n)) :
    FreeGroup.lift (fun g ↦ PresentedGroup.mk rels (permFreeEndo π (FreeGroup.of g))) =
      (PresentedGroup.mk rels).comp (permFreeEndo π) := FreeGroup.ext_hom _ _ fun g ↦ by simp
/-- Construct an `S_n`-action by automorphisms on a perm-invariant presentation. -/
def mkPresPermAct {k n : ℕ} {rels : Set (FreeGroup (PureTwinGen k n))}
    (hclosed : ∀ (π : Equiv.Perm (Fin n)) (r : FreeGroup (PureTwinGen k n)),
      r ∈ rels → permFreeEndo π r ∈ rels) : Equiv.Perm (Fin n) →* MulAut (PresentedGroup rels) :=
  let endo : Equiv.Perm (Fin n) → (PresentedGroup rels →* PresentedGroup rels) := fun π ↦
    PresentedGroup.toGroup (rels := rels)
      (f := fun g ↦ PresentedGroup.mk rels (permFreeEndo π (FreeGroup.of g))) (fun r hr ↦ by
        rw [lift_permFreeEndo_eq, MonoidHom.comp_apply]
        exact PresentedGroup.one_of_mem (rels := rels) (hclosed π r hr))
  have hendo : ∀ π α a b hab, endo π (presMk rels α a b hab) =
      presMk rels α (π a) (π b) (π.injective.ne hab) := fun π α a b hab ↦ by
    dsimp only [endo, presMk]; rw [PresentedGroup.toGroup_mk, lift_permFreeEndo_eq,
      MonoidHom.comp_apply, permFreeEndo_pureGenWord]
  have hone : endo 1 = MonoidHom.id _ :=
    pres_hom_ext (fun _ _ _ ↦ hendo 1 none _ _ _) (fun _ _ _ _ ↦ hendo 1 (some _) _ _ _)
  have hmul : ∀ π₁ π₂, endo (π₁ * π₂) = (endo π₁).comp (endo π₂) := fun π₁ π₂ ↦
    pres_hom_ext (fun _ _ _ ↦ by rw [MonoidHom.comp_apply, hendo, hendo, hendo]; rfl)
      (fun _ _ _ _ ↦ by rw [MonoidHom.comp_apply, hendo, hendo, hendo]; rfl)
  { toFun := fun π ↦
      { toFun := endo π
        invFun := endo π⁻¹
        map_mul' := (endo π).map_mul
        left_inv := fun x ↦ DFunLike.congr_fun
          ((hmul π⁻¹ π).symm.trans (by rw [inv_mul_cancel, hone])) x
        right_inv := fun x ↦ DFunLike.congr_fun
          ((hmul π π⁻¹).symm.trans (by rw [mul_inv_cancel, hone])) x }
    map_one' := by ext x; exact DFunLike.congr_fun hone x
    map_mul' := fun π₁ π₂ ↦ by ext x; exact DFunLike.congr_fun (hmul π₁ π₂) x }
/-- Evaluation of `mkPresPermAct` on generator words. -/
theorem mkPresPermAct_apply {k n : ℕ} {rels : Set (FreeGroup (PureTwinGen k n))}
    (hclosed : ∀ (π : Equiv.Perm (Fin n)) (r : FreeGroup (PureTwinGen k n)),
      r ∈ rels → permFreeEndo π r ∈ rels)
    (π : Equiv.Perm (Fin n)) (α : Option (Fin (k - 1))) (a b : Fin n) (hab : a ≠ b) :
    mkPresPermAct hclosed π (presMk rels α a b hab) =
      presMk rels α (π a) (π b) (π.injective.ne hab) := by
  dsimp only [mkPresPermAct, presMk, MonoidHom.coe_mk, OneHom.coe_mk, MulEquiv.coe_mk,
    Equiv.coe_fn_mk]
  rw [PresentedGroup.toGroup_mk, lift_permFreeEndo_eq, MonoidHom.comp_apply,
    permFreeEndo_pureGenWord]
/-- Semidirect-product element pairing a generator word with a transposition. -/
@[expose] def sdpElem {k n : ℕ} {rels : Set (FreeGroup (PureTwinGen k n))}
    (act : Equiv.Perm (Fin n) →* MulAut (PresentedGroup rels))
    (α : Option (Fin (k - 1))) (i : Fin (n - 1)) : PresentedGroup rels ⋊[act] Equiv.Perm (Fin n) :=
  SemidirectProduct.inl (presMk rels α (strandSucc i) (strand i) (strand_ne_strandSucc i).symm) *
    SemidirectProduct.inr (transposition i)
/-- Definitional equation for `sdpElem`. -/
theorem sdpElem_def {k n : ℕ} {rels : Set (FreeGroup (PureTwinGen k n))}
    (act : Equiv.Perm (Fin n) →* MulAut (PresentedGroup rels))
    (α : Option (Fin (k - 1))) (i : Fin (n - 1)) :
    sdpElem act α i = SemidirectProduct.inl
      (presMk rels α (strandSucc i) (strand i) (strand_ne_strandSucc i).symm) *
        SemidirectProduct.inr (transposition i) := rfl
/-- Virtual-generator image in the semidirect product `P ⋊ S_n`. -/
@[expose] def sdpVirtualGen {k n : ℕ} {rels : Set (FreeGroup (PureTwinGen k n))}
    (act : Equiv.Perm (Fin n) →* MulAut (PresentedGroup rels)) (α : Fin k) (i : Fin (n - 1)) :
    PresentedGroup rels ⋊[act] Equiv.Perm (Fin n) :=
  if _ : (α : ℕ) = 0 then SemidirectProduct.inr (transposition i)
  else sdpElem act (some ⟨α.1 - 1, by omega⟩) i
/-- Definitional equation for `sdpVirtualGen`. -/
theorem sdpVirtualGen_def {k n : ℕ} {rels : Set (FreeGroup (PureTwinGen k n))}
    (act : Equiv.Perm (Fin n) →* MulAut (PresentedGroup rels)) (α : Fin k) (i : Fin (n - 1)) :
    sdpVirtualGen act α i =
      if _ : (α : ℕ) = 0 then SemidirectProduct.inr (transposition i)
      else sdpElem act (some ⟨α.1 - 1, by omega⟩) i := rfl
/-- Multiplication formula for two pairs `(a, σ)` and `(b, τ)` in `PresentedGroup rels ⋊ S_n`. -/
theorem sdp_mul_pair {k n : ℕ} {rels : Set (FreeGroup (PureTwinGen k n))}
    {act : Equiv.Perm (Fin n) →* MulAut (PresentedGroup rels)}
    (a b : PresentedGroup rels) (σ τ : Equiv.Perm (Fin n)) :
    (SemidirectProduct.inl (φ := act) a * SemidirectProduct.inr σ) *
      (SemidirectProduct.inl (φ := act) b * SemidirectProduct.inr τ) =
      SemidirectProduct.inl (a * act σ b) * SemidirectProduct.inr (σ * τ) :=
  SemidirectProduct.ext (by simp [SemidirectProduct.mul_left])
    (by simp [SemidirectProduct.mul_right])
/-- Moving `inr σ` past `inl b` in `PresentedGroup rels ⋊ S_n`. -/
theorem sdp_inr_mul_inl {k n : ℕ} {rels : Set (FreeGroup (PureTwinGen k n))}
    {act : Equiv.Perm (Fin n) →* MulAut (PresentedGroup rels)}
    (σ : Equiv.Perm (Fin n)) (b : PresentedGroup rels) : SemidirectProduct.inr (φ := act) σ *
      SemidirectProduct.inl b = SemidirectProduct.inl (act σ b) * SemidirectProduct.inr σ :=
  SemidirectProduct.ext (by simp [SemidirectProduct.mul_left])
    (by simp [SemidirectProduct.mul_right])
private lemma sdp_inr_mul_pair {k n : ℕ} {rels : Set (FreeGroup (PureTwinGen k n))}
    {act : Equiv.Perm (Fin n) →* MulAut (PresentedGroup rels)}
    (σ τ : Equiv.Perm (Fin n)) (b : PresentedGroup rels) :
    SemidirectProduct.inr (φ := act) σ * (SemidirectProduct.inl b * SemidirectProduct.inr τ) =
      SemidirectProduct.inl (act σ b) * SemidirectProduct.inr (σ * τ) := by
  rw [← mul_assoc, sdp_inr_mul_inl, mul_assoc, ← map_mul]
/-- Multiplying `(a, σ)` on the right by `inl b` in `PresentedGroup rels ⋊ S_n`. -/
theorem sdp_pair_mul_inl {k n : ℕ} {rels : Set (FreeGroup (PureTwinGen k n))}
    {act : Equiv.Perm (Fin n) →* MulAut (PresentedGroup rels)}
    (a b : PresentedGroup rels) (σ : Equiv.Perm (Fin n)) :
    (SemidirectProduct.inl (φ := act) a * SemidirectProduct.inr σ) * SemidirectProduct.inl b =
      SemidirectProduct.inl (a * act σ b) * SemidirectProduct.inr σ := by
  rw [mul_assoc, sdp_inr_mul_inl, ← mul_assoc, ← map_mul]
/-- Multiplying `inl b` on the right by `(a, σ)` in `PresentedGroup rels ⋊ S_n`. -/
theorem sdp_inl_mul_pair {k n : ℕ} {rels : Set (FreeGroup (PureTwinGen k n))}
    {act : Equiv.Perm (Fin n) →* MulAut (PresentedGroup rels)}
    (b a : PresentedGroup rels) (σ : Equiv.Perm (Fin n)) :
    SemidirectProduct.inl (φ := act) b * (SemidirectProduct.inl a * SemidirectProduct.inr σ) =
      SemidirectProduct.inl (b * a) * SemidirectProduct.inr σ := by rw [← mul_assoc, ← map_mul]
private lemma sdp_triple_rel {k n : ℕ} {rels : Set (FreeGroup (PureTwinGen k n))}
    {act : Equiv.Perm (Fin n) →* MulAut (PresentedGroup rels)}
    (hact : ∀ π α a b hab, act π (presMk rels α a b hab) =
      presMk rels α (π a) (π b) (π.injective.ne hab))
    (α₁ α₂ α₃ : Option (Fin (k - 1))) {i j : Fin (n - 1)} (hij : (i : ℕ) + 1 = j)
    (hrel : presMk rels α₁ (strandSucc i) (strand i) (strand_ne_strandSucc i).symm *
      presMk rels α₂ (strandSucc j) (strand i) (strand_ne_strandSucc_of_succ hij).symm *
      presMk rels α₃ (strandSucc j) (strandSucc i)
        (strand_eq_strandSucc_of_succ hij ▸ (strand_ne_strandSucc j).symm) =
      presMk rels α₃ (strandSucc j) (strandSucc i)
        (strand_eq_strandSucc_of_succ hij ▸ (strand_ne_strandSucc j).symm) *
      presMk rels α₂ (strandSucc j) (strand i) (strand_ne_strandSucc_of_succ hij).symm *
      presMk rels α₁ (strandSucc i) (strand i) (strand_ne_strandSucc i).symm) :
    sdpElem act α₁ i * sdpElem act α₂ j * sdpElem act α₃ i =
      sdpElem act α₃ j * sdpElem act α₂ i * sdpElem act α₁ j := by
  have hji := strand_eq_strandSucc_of_succ hij; have hadj := transposition_apply_adj hij
  dsimp only [sdpElem]; rw [sdp_mul_pair, sdp_mul_pair, sdp_mul_pair, sdp_mul_pair]; congr 1
  · congr 1; simp only [hact, Equiv.Perm.mul_apply, hji, hadj.1, hadj.2.1, hadj.2.2,
      transposition_apply_strand, transposition_apply_strandSucc]; exact hrel
  · exact congrArg SemidirectProduct.inr (transposition_braid (Or.inl hij))
private lemma sdp_triple_pos_yb {k n : ℕ} {rels : Set (FreeGroup (PureTwinGen k n))}
    {act : Equiv.Perm (Fin n) →* MulAut (PresentedGroup rels)}
    (hact : ∀ π α a b hab, act π (presMk rels α a b hab) =
      presMk rels α (π a) (π b) (π.injective.ne hab))
    (α₁ α₂ α₃ : Fin (k - 1)) {i j : Fin (n - 1)} (hij : (i : ℕ) + 1 = j)
    (hmem : ybRelWord (some α₁) (some α₂) (some α₃) (strand_ne_strandSucc i)
      (strand_ne_strandSucc_of_succ hij)
      (strand_eq_strandSucc_of_succ hij ▸ strand_ne_strandSucc j) ∈ rels) :
    sdpElem act (some α₁) i * sdpElem act (some α₂) j * sdpElem act (some α₃) i =
      sdpElem act (some α₃) j * sdpElem act (some α₂) i * sdpElem act (some α₁) j :=
  sdp_triple_rel hact (some α₁) (some α₂) (some α₃) hij (by
    simpa only [map_mul, presMk_def, mul_inv_rev, pres_pos_inv, mul_assoc] using
      (congrArg Inv.inv (PresentedGroup.mk_eq_mk_of_mul_inv_mem hmem)).symm)
private lemma sdp_triv_braid_0 {k n : ℕ} {rels : Set (FreeGroup (PureTwinGen k n))}
    {act : Equiv.Perm (Fin n) →* MulAut (PresentedGroup rels)}
    (hact : ∀ π α a b hab, act π (presMk rels α a b hab) =
      presMk rels α (π a) (π b) (π.injective.ne hab))
    (α : Option (Fin (k - 1))) {i j : Fin (n - 1)} (hij : (i : ℕ) + 1 = j) :
    SemidirectProduct.inr (φ := act) (transposition i) * SemidirectProduct.inr (transposition j) *
        sdpElem act α i = sdpElem act α j * SemidirectProduct.inr (transposition i) *
        SemidirectProduct.inr (transposition j) := by
  have hji := strand_eq_strandSucc_of_succ hij; have hadj := transposition_apply_adj hij
  dsimp only [sdpElem]; rw [← map_mul, sdp_inr_mul_pair, mul_assoc (SemidirectProduct.inl _),
    ← map_mul, mul_assoc (SemidirectProduct.inl _), ← map_mul, transposition_braid (Or.inl hij)]
  congr 2; simp only [hact, Equiv.Perm.mul_apply, hji, hadj.1, hadj.2.1, hadj.2.2,
    transposition_apply_strand]
/-- Universal homomorphism `M_kVT_n →* P ⋊ S_n` from a perm-equivariant presentation. -/
def mkToSemidirect {k n : ℕ} {rels : Set (FreeGroup (PureTwinGen k n))}
    (act : Equiv.Perm (Fin n) →* MulAut (PresentedGroup rels))
    (hact : ∀ π α a b hab, act π (presMk rels α a b hab) =
      presMk rels α (π a) (π b) (π.injective.ne hab))
    (f : Fin (n - 1) → PresentedGroup rels ⋊[act] Equiv.Perm (Fin n))
    (hcomm : ∀ (α γ : Option (Fin (k - 1))) {i j c d : Fin n} (hij : i ≠ j),
      i ≠ c → i ≠ d → j ≠ c → j ≠ d → ∀ (hcd : c ≠ d),
      presMk rels α i j hij * presMk rels γ c d hcd = presMk rels γ c d hcd * presMk rels α i j hij)
    (hyb : ∀ α {i j c : Fin n} (hij : i ≠ j) (hic : i ≠ c) (hjc : j ≠ c),
      ybRelWord (some α) (some α) (some α) hij hic hjc ∈ rels)
    (hshare : ∀ β {i j c : Fin n}, i ≠ j → ∀ (hic : i ≠ c) (hjc : j ≠ c),
      commRelWord (some β) (some β) hic hjc ∈ rels)
    (hmixR : ∀ {α β : Fin (k - 1)}, α < β → ∀ {i j c : Fin n} (hij : i ≠ j)
      (hic : i ≠ c) (hjc : j ≠ c), ybRelWord (some α) (some β) (some β) hij hic hjc ∈ rels)
    (hmixL : ∀ {α β : Fin (k - 1)}, α < β → ∀ {i j c : Fin n} (hij : i ≠ j)
      (hic : i ≠ c) (hjc : j ≠ c), ybRelWord (some α) (some α) (some β) hij hic hjc ∈ rels)
    (hf_self : ∀ i, f i * f i = 1)
    (hf_comm : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i → f i * f j = f j * f i)
    (hvf_comm : ∀ {α : Fin k} {i j : Fin (n - 1)}, (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i →
      sdpVirtualGen act α i * f j = f j * sdpVirtualGen act α i)
    (hvf_braid : ∀ {α : Fin k} {i j : Fin (n - 1)}, (i : ℕ) + 1 = j →
      sdpVirtualGen act α i * sdpVirtualGen act α j * f i =
      f j * sdpVirtualGen act α i * sdpVirtualGen act α j) :
    MultiVirtualTwinGroup k n →* PresentedGroup rels ⋊[act] Equiv.Perm (Fin n) :=
  MultiVirtualTwinGroup.lift f (sdpVirtualGen act) hf_self hf_comm
    (fun α i ↦ by
      unfold sdpVirtualGen; split_ifs
      · rw [← map_mul, transposition_mul_self, map_one]
      · dsimp only [sdpElem]; rw [sdp_mul_pair, transposition_mul_self, map_one, mul_one, hact]
        simp only [transposition_apply_strand, transposition_apply_strandSucc]
        rw [← pres_pos_inv _ (strandSucc i) (strand i) (strand_ne_strandSucc i).symm,
          mul_inv_cancel, map_one])
    (fun {α β i j} h ↦ by
      unfold sdpVirtualGen; have hne := strand_pair_ne h
      have hfi := transposition_apply_far h; have hfj := transposition_apply_far h.symm
      have htc := transposition_mul_transposition_comm h; split_ifs
      · rw [← map_mul, ← map_mul, htc]
      · dsimp only [sdpElem]; rw [sdp_inr_mul_pair, hact, htc, map_mul, ← mul_assoc]
        simp only [hfi.1, hfi.2]
      · dsimp only [sdpElem]; rw [mul_assoc, ← map_mul, htc, sdp_inr_mul_pair, hact]
        simp only [hfj.1, hfj.2]
      · dsimp only [sdpElem]; rw [sdp_mul_pair, sdp_mul_pair, htc]; congr 2
        simp only [hact, hfi.1, hfi.2, hfj.1, hfj.2]
        exact hcomm _ _ (strand_ne_strandSucc i).symm hne.2.2.2 hne.2.2.1 hne.2.1 hne.1
          (strand_ne_strandSucc j).symm)
    hvf_comm
    (fun {α i j} hij ↦ by
      unfold sdpVirtualGen; split_ifs
      · rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, transposition_braid (Or.inl hij)]
      · exact sdp_triple_pos_yb hact ⟨α.1 - 1, by omega⟩ _ _ hij (hyb _ _ _ _))
    (fun {α β i j} hαβ hij ↦ by
      unfold sdpVirtualGen; have hβ0 : (β : ℕ) ≠ 0 := by omega
      have hji := strand_eq_strandSucc_of_succ hij; have hadj := transposition_apply_adj hij
      simp only [hβ0, ↓reduceDIte]; let β' : Fin (k - 1) := ⟨β.1 - 1, by omega⟩; split_ifs
      · dsimp only [sdpElem]; rw [sdp_inr_mul_pair, sdp_mul_pair, sdp_mul_pair,
          mul_assoc (SemidirectProduct.inl _), ← map_mul, transposition_braid (Or.inl hij)]
        congr 2; simp only [hact, Equiv.Perm.mul_apply, hji, hadj.1, hadj.2.1, hadj.2.2,
          transposition_apply_strand, transposition_apply_strandSucc]
        have hinvS := congrArg Inv.inv (PresentedGroup.mk_eq_mk_of_mul_inv_mem (hshare
          ⟨β.1 - 1, by omega⟩ (strand_ne_strandSucc i) (strand_ne_strandSucc_of_succ hij)
          (hji ▸ strand_ne_strandSucc j)))
        simpa only [map_mul, presMk_def, mul_inv_rev, pres_pos_inv] using hinvS.symm
      · let α' : Fin (k - 1) := ⟨α.1 - 1, by omega⟩; exact sdp_triple_pos_yb hact α' β' β' hij
          (hmixR (show α' < β' by simp [α', β', Fin.lt_def]; omega) _ _ _))
    (fun {α β i j} hαβ hij ↦ by
      unfold sdpVirtualGen; have hβ0 : (β : ℕ) ≠ 0 := by omega
      simp only [hβ0, ↓reduceDIte]; let β' : Fin (k - 1) := ⟨β.1 - 1, by omega⟩; split_ifs
      · exact sdp_triv_braid_0 hact (some β') hij
      · let α' : Fin (k - 1) := ⟨α.1 - 1, by omega⟩; exact sdp_triple_pos_yb hact α' α' β' hij
          (hmixL (show α' < β' by simp [α', β', Fin.lt_def]; omega) _ _ _))
    hvf_braid
/-- Evaluation of `mkToSemidirect` on a twin generator `twinGen i`. -/
@[simp] theorem mkToSemidirect_twinGen {k n : ℕ} {rels : Set (FreeGroup (PureTwinGen k n))}
    {act : Equiv.Perm (Fin n) →* MulAut (PresentedGroup rels)}
    {hact : ∀ π α a b hab, act π (presMk rels α a b hab) =
      presMk rels α (π a) (π b) (π.injective.ne hab)}
    {f : Fin (n - 1) → PresentedGroup rels ⋊[act] Equiv.Perm (Fin n)}
    {hcomm : ∀ (α γ : Option (Fin (k - 1))) {i j c d : Fin n} (hij : i ≠ j),
      i ≠ c → i ≠ d → j ≠ c → j ≠ d → ∀ (hcd : c ≠ d),
      presMk rels α i j hij * presMk rels γ c d hcd = presMk rels γ c d hcd * presMk rels α i j hij}
    {hyb : ∀ α {i j c : Fin n} (hij : i ≠ j) (hic : i ≠ c) (hjc : j ≠ c),
      ybRelWord (some α) (some α) (some α) hij hic hjc ∈ rels}
    {hshare : ∀ β {i j c : Fin n}, i ≠ j → ∀ (hic : i ≠ c) (hjc : j ≠ c),
      commRelWord (some β) (some β) hic hjc ∈ rels}
    {hmixR : ∀ {α β : Fin (k - 1)}, α < β → ∀ {i j c : Fin n} (hij : i ≠ j)
      (hic : i ≠ c) (hjc : j ≠ c), ybRelWord (some α) (some β) (some β) hij hic hjc ∈ rels}
    {hmixL : ∀ {α β : Fin (k - 1)}, α < β → ∀ {i j c : Fin n} (hij : i ≠ j)
      (hic : i ≠ c) (hjc : j ≠ c), ybRelWord (some α) (some α) (some β) hij hic hjc ∈ rels}
    {hf_self : ∀ i, f i * f i = 1}
    {hf_comm : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i → f i * f j = f j * f i}
    {hvf_comm : ∀ {α : Fin k} {i j : Fin (n - 1)}, (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i →
      sdpVirtualGen act α i * f j = f j * sdpVirtualGen act α i}
    {hvf_braid : ∀ {α : Fin k} {i j : Fin (n - 1)}, (i : ℕ) + 1 = j →
      sdpVirtualGen act α i * sdpVirtualGen act α j * f i =
      f j * sdpVirtualGen act α i * sdpVirtualGen act α j}
    (i : Fin (n - 1)) :
    mkToSemidirect act hact f hcomm hyb hshare hmixR hmixL hf_self hf_comm hvf_comm hvf_braid
      (twinGen i) = f i := by
  simp only [mkToSemidirect, lift_twinGen]
/-- Evaluation of `mkToSemidirect` on a virtual generator `virtualGen α i`. -/
@[simp] theorem mkToSemidirect_virtualGen {k n : ℕ} {rels : Set (FreeGroup (PureTwinGen k n))}
    {act : Equiv.Perm (Fin n) →* MulAut (PresentedGroup rels)}
    {hact : ∀ π α a b hab, act π (presMk rels α a b hab) =
      presMk rels α (π a) (π b) (π.injective.ne hab)}
    {f : Fin (n - 1) → PresentedGroup rels ⋊[act] Equiv.Perm (Fin n)}
    {hcomm : ∀ (α γ : Option (Fin (k - 1))) {i j c d : Fin n} (hij : i ≠ j),
      i ≠ c → i ≠ d → j ≠ c → j ≠ d → ∀ (hcd : c ≠ d),
      presMk rels α i j hij * presMk rels γ c d hcd = presMk rels γ c d hcd * presMk rels α i j hij}
    {hyb : ∀ α {i j c : Fin n} (hij : i ≠ j) (hic : i ≠ c) (hjc : j ≠ c),
      ybRelWord (some α) (some α) (some α) hij hic hjc ∈ rels}
    {hshare : ∀ β {i j c : Fin n}, i ≠ j → ∀ (hic : i ≠ c) (hjc : j ≠ c),
      commRelWord (some β) (some β) hic hjc ∈ rels}
    {hmixR : ∀ {α β : Fin (k - 1)}, α < β → ∀ {i j c : Fin n} (hij : i ≠ j)
      (hic : i ≠ c) (hjc : j ≠ c), ybRelWord (some α) (some β) (some β) hij hic hjc ∈ rels}
    {hmixL : ∀ {α β : Fin (k - 1)}, α < β → ∀ {i j c : Fin n} (hij : i ≠ j)
      (hic : i ≠ c) (hjc : j ≠ c), ybRelWord (some α) (some α) (some β) hij hic hjc ∈ rels}
    {hf_self : ∀ i, f i * f i = 1}
    {hf_comm : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i → f i * f j = f j * f i}
    {hvf_comm : ∀ {α : Fin k} {i j : Fin (n - 1)}, (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i →
      sdpVirtualGen act α i * f j = f j * sdpVirtualGen act α i}
    {hvf_braid : ∀ {α : Fin k} {i j : Fin (n - 1)}, (i : ℕ) + 1 = j →
      sdpVirtualGen act α i * sdpVirtualGen act α j * f i =
      f j * sdpVirtualGen act α i * sdpVirtualGen act α j}
    (α : Fin k) (i : Fin (n - 1)) :
    mkToSemidirect act hact f hcomm hyb hshare hmixR hmixL hf_self hf_comm hvf_comm hvf_braid
      (virtualGen α i) = sdpVirtualGen act α i := by
  simp only [mkToSemidirect, lift_virtualGen]
/-- Extract `PresentedGroup rels ≃* πHom.ker` from a compatible semidirect splitting. -/
noncomputable def subgroupEquivOfSemidirect {k n : ℕ} (hk : 1 ≤ k)
    {rels : Set (FreeGroup (PureTwinGen k n))}
    (πHom : MultiVirtualTwinGroup k n →* Equiv.Perm (Fin n))
    (act : Equiv.Perm (Fin n) →* MulAut (PresentedGroup rels))
    (fwd : PresentedGroup rels →* πHom.ker)
    (toSemi : MultiVirtualTwinGroup k n →* PresentedGroup rels ⋊[act] Equiv.Perm (Fin n))
    (ht0 : (a b : Fin n) → a ≠ b → MultiVirtualTwinGroup k n)
    (hfT : ∀ i, ∃ x π, toSemi (twinGen i) = SemidirectProduct.inl x * SemidirectProduct.inr π ∧
      (fwd x : MultiVirtualTwinGroup k n) * permSection k n hk π = twinGen i ∧ π = πHom (twinGen i))
    (hv : ∀ α i, toSemi (virtualGen α i) = sdpVirtualGen act α i)
    (hπv : ∀ α i, πHom (virtualGen α i) = transposition i)
    (hact : ∀ π α a b hab, act π (presMk rels α a b hab) =
      presMk rels α (π a) (π b) (π.injective.ne hab))
    (hfwd0 : ∀ a b hab, (fwd (presMk rels none a b hab) : MultiVirtualTwinGroup k n) = ht0 a b hab)
    (hfwdPos : ∀ β a b hab, (fwd (presMk rels (some β) a b hab) : MultiVirtualTwinGroup k n) =
      pureGen k n hk (posFin hk β) a b hab)
    (hconj0 : ∀ π a b hab, permSection k n hk π * ht0 a b hab * (permSection k n hk π)⁻¹ =
      ht0 (π a) (π b) (π.injective.ne hab))
    (hbase0 : ∀ h2 : 2 ≤ n, toSemi (ht0 (strand ⟨0, by omega⟩) (strandSucc ⟨0, by omega⟩)
        (strand_ne_strandSucc _)) = SemidirectProduct.inl (presMk rels none (strand ⟨0, by omega⟩)
          (strandSucc ⟨0, by omega⟩) (strand_ne_strandSucc _))) :
    PresentedGroup rels ≃* πHom.ker := by
  have hconjFwd : ∀ π x, (fwd (act π x) : MultiVirtualTwinGroup k n) =
      permSection k n hk π * (fwd x : MultiVirtualTwinGroup k n) * (permSection k n hk π)⁻¹ :=
    fun π ↦ DFunLike.congr_fun (pres_hom_ext
      (φ := (πHom.ker.subtype.comp fwd).comp (act π).toMonoidHom)
      (ψ := (MulAut.conj (permSection k n hk π)).toMonoidHom.comp (πHom.ker.subtype.comp fwd))
      (fun _ _ _ ↦ by simp [hact, hfwd0, hconj0])
      (fun _ _ _ _ ↦ by simp [hact, hfwdPos, permSection_conj_pureGen]))
  have hright : SemidirectProduct.rightHom.comp toSemi = πHom := MultiVirtualTwinGroup.hom_ext
    (fun i ↦ by obtain ⟨x, π, h1, _, h3⟩ := hfT i; simp [h1, h3])
    (fun α i ↦ by simp only [MonoidHom.comp_apply, hv, hπv, sdpVirtualGen, sdpElem]
                  split_ifs <;> simp)
  have hsec : ∀ π : Equiv.Perm (Fin n), toSemi (permSection k n hk π) = SemidirectProduct.inr π :=
    fun π ↦ DFunLike.congr_fun ((TauCeti.permCoxeterSystem n).ext_simple
      (φ₁ := toSemi.comp (permSection k n hk)) (φ₂ := SemidirectProduct.inr) fun i ↦ by
        simp [TauCeti.permCoxeterSystem_simple, hv, sdpVirtualGen]) π
  have hlift : (SemidirectProduct.lift (πHom.ker.subtype.comp fwd) (permSection k n hk)
      (fun π ↦ MonoidHom.ext (hconjFwd π))).comp toSemi = MonoidHom.id _ :=
    MultiVirtualTwinGroup.hom_ext (fun i ↦ by obtain ⟨x, π, h1, h2, _⟩ := hfT i; simp [h1, h2])
      (fun α i ↦ by
        simp only [MonoidHom.comp_apply, MonoidHom.id_apply, hv, sdpVirtualGen, sdpElem]
        split_ifs with hα
        · obtain rfl : α = ⟨0, hk⟩ := Fin.ext hα; simp
        · simp only [map_mul, SemidirectProduct.lift_inl, SemidirectProduct.lift_inr,
            MonoidHom.comp_apply, Subgroup.coe_subtype, hfwdPos, permSection_transposition]
          have hαeq : posFin hk ⟨α.1 - 1, by omega⟩ = α := Fin.ext (by simp [val_posFin]; omega)
          rw [hαeq, ← pureGen_inv_eq k n hk α _ _ (strand_ne_strandSucc i), ← hαeq,
            pureGen_pos_adj_right, mul_inv_rev, virtualGen_inv, virtualGen_inv, hαeq,
            mul_virtualGen_mul_self])
  have hgen : ∀ (α : Option (Fin (k - 1))) (gen : (a b : Fin n) → a ≠ b → MultiVirtualTwinGroup k n)
      (_ : ∀ π a b hab, permSection k n hk π * gen a b hab * (permSection k n hk π)⁻¹ =
        gen (π a) (π b) (π.injective.ne hab))
      (_ : ∀ h2 : 2 ≤ n, toSemi (gen (strand ⟨0, by omega⟩) (strandSucc ⟨0, by omega⟩)
          (strand_ne_strandSucc _)) = SemidirectProduct.inl (presMk rels α (strand ⟨0, by omega⟩)
            (strandSucc ⟨0, by omega⟩) (strand_ne_strandSucc _)))
      (a b : Fin n) (hab : a ≠ b), toSemi (gen a b hab) =
        SemidirectProduct.inl (presMk rels α a b hab) := fun α gen hc hb a b hab ↦ by
    obtain ⟨h2, π, h0, h1⟩ := exists_perm_two hab
    have hconj := congrArg toSemi (hc π (strand ⟨0, by omega⟩) (strandSucc ⟨0, by omega⟩)
      (strand_ne_strandSucc _))
    rw [map_mul, map_mul, ← map_inv (permSection k n hk), hsec, hsec, hb h2,
      ← SemidirectProduct.inl_aut, hact] at hconj
    simpa only [strand_mk, strandSucc_mk, h0, h1] using hconj.symm
  have hgenPos : ∀ β a b hab, toSemi (pureGen k n hk (posFin hk β) a b hab) =
      SemidirectProduct.inl (presMk rels (some β) a b hab) :=
    fun β ↦ hgen (some β) (pureGen k n hk (posFin hk β))
      (fun π ↦ permSection_conj_pureGen k n hk π (posFin hk β)) fun _ ↦ by
        rw [pureGen_pos_adj_right, map_mul, hv, hv]
        simp only [sdpVirtualGen, ↓reduceDIte, val_posFin, Nat.add_one_ne_zero, sdpElem]
        rw [sdp_inr_mul_pair, transposition_mul_self, map_one, mul_one, hact]
        simp only [transposition_apply_strand, transposition_apply_strandSucc, Nat.add_sub_cancel]
  let invHom : πHom.ker →* PresentedGroup rels :=
    { toFun := fun x ↦ (toSemi x.1).left, map_one' := by simp
      map_mul' := fun x y ↦ by
        have hx : (toSemi x.1).right = 1 := by
          simpa [MonoidHom.mem_ker.mp x.2] using DFunLike.congr_fun hright x.1
        simp [SemidirectProduct.mul_left, hx] }
  exact
    { toFun := fwd
      invFun := invHom
      map_mul' := fwd.map_mul
      left_inv := fun z ↦ DFunLike.congr_fun
        (pres_hom_ext (φ := invHom.comp fwd) (ψ := MonoidHom.id _)
          (fun a b hab ↦ by dsimp [invHom]; rw [hfwd0, hgen none ht0 hconj0 hbase0]; rfl)
          (fun β a b hab ↦ by dsimp [invHom]; rw [hfwdPos, hgenPos]; rfl)) z
      right_inv := fun x ↦ Subtype.ext (by
        have hx : (toSemi x.1).right = 1 := by
          simpa [MonoidHom.mem_ker.mp x.2] using DFunLike.congr_fun hright x.1
        have h1 := DFunLike.congr_fun hlift x.1
        rw [MonoidHom.comp_apply, MonoidHom.id_apply, (SemidirectProduct.ext rfl hx :
          toSemi x.1 = SemidirectProduct.inl (toSemi x.1).left), SemidirectProduct.lift_inl] at h1
        exact h1) }
/-- The underlying forward map of `subgroupEquivOfSemidirect` is `fwd`. -/
@[simp] theorem subgroupEquivOfSemidirect_apply {k n : ℕ} (hk : 1 ≤ k)
    {rels : Set (FreeGroup (PureTwinGen k n))}
    (πHom : MultiVirtualTwinGroup k n →* Equiv.Perm (Fin n))
    (act : Equiv.Perm (Fin n) →* MulAut (PresentedGroup rels))
    (fwd : PresentedGroup rels →* πHom.ker)
    (toSemi : MultiVirtualTwinGroup k n →* PresentedGroup rels ⋊[act] Equiv.Perm (Fin n))
    (ht0 : (a b : Fin n) → a ≠ b → MultiVirtualTwinGroup k n)
    (hfT : ∀ i, ∃ x π, toSemi (twinGen i) = SemidirectProduct.inl x * SemidirectProduct.inr π ∧
      (fwd x : MultiVirtualTwinGroup k n) * permSection k n hk π = twinGen i ∧ π = πHom (twinGen i))
    (hv : ∀ α i, toSemi (virtualGen α i) = sdpVirtualGen act α i)
    (hπv : ∀ α i, πHom (virtualGen α i) = transposition i)
    (hact : ∀ π α a b hab, act π (presMk rels α a b hab) =
      presMk rels α (π a) (π b) (π.injective.ne hab))
    (hfwd0 : ∀ a b hab, (fwd (presMk rels none a b hab) : MultiVirtualTwinGroup k n) = ht0 a b hab)
    (hfwdPos : ∀ β a b hab, (fwd (presMk rels (some β) a b hab) : MultiVirtualTwinGroup k n) =
      pureGen k n hk (posFin hk β) a b hab)
    (hconj0 : ∀ π a b hab, permSection k n hk π * ht0 a b hab * (permSection k n hk π)⁻¹ =
      ht0 (π a) (π b) (π.injective.ne hab))
    (hbase0 : ∀ h2 : 2 ≤ n, toSemi (ht0 (strand ⟨0, by omega⟩) (strandSucc ⟨0, by omega⟩)
      (strand_ne_strandSucc _)) = SemidirectProduct.inl (presMk rels none (strand ⟨0, by omega⟩)
        (strandSucc ⟨0, by omega⟩) (strand_ne_strandSucc _)))
    (z : PresentedGroup rels) :
    subgroupEquivOfSemidirect hk πHom act fwd toSemi ht0 hfT hv hπv hact hfwd0 hfwdPos hconj0
      hbase0 z = fwd z := by
  rfl
/-- Evaluate a lifted subgroup homomorphism on `pureGenWord`. -/
theorem mkToSubgroupWord {k n : ℕ} (hk : 1 ≤ k) {H : Subgroup (MultiVirtualTwinGroup k n)}
    (gen0 : (a b : Fin n) → a ≠ b → H) (genPos : Fin (k - 1) → (a b : Fin n) → a ≠ b → H)
    (val0 : (a b : Fin n) → a ≠ b → MultiVirtualTwinGroup k n)
    (h0 : ∀ a b hab, (gen0 a b hab : MultiVirtualTwinGroup k n) = val0 a b hab)
    (hpos : ∀ β a b hab, (genPos β a b hab : MultiVirtualTwinGroup k n) =
      pureGen k n hk (posFin hk β) a b hab)
    (hinv : ∀ β a b hab, (genPos β a b hab)⁻¹ = genPos β b a hab.symm)
    (α : Option (Fin (k - 1))) (a b : Fin n) (hab : a ≠ b) :
    ((FreeGroup.lift (fun g : PureTwinGen k n ↦ match g with
        | .zero a b hab => gen0 a b hab | .pos β a b hab => genPos β a b hab.ne)
      (pureGenWord k n α a b hab) : H) : MultiVirtualTwinGroup k n) =
      match α with | none => val0 a b hab | some β => pureGen k n hk (posFin hk β) a b hab := by
  have h := congrArg Subtype.val (freeGroup_lift_pureGenWord gen0 genPos hinv α a b hab)
  cases α <;> simp only [h0, hpos] at h ⊢ <;> exact h
/-- A commutator relator maps to `1` when its generator images commute. -/
theorem lift_commRelWord_eq_one {k n : ℕ} {H : Subgroup (MultiVirtualTwinGroup k n)}
    {φ : FreeGroup (PureTwinGen k n) →* H}
    {val : Option (Fin (k - 1)) → (a b : Fin n) → a ≠ b → MultiVirtualTwinGroup k n}
    (hw : ∀ α a b hab, ((φ (pureGenWord k n α a b hab) : H) : MultiVirtualTwinGroup k n) =
      val α a b hab)
    {α γ : Option (Fin (k - 1))} {i j c d : Fin n} (hij : i ≠ j) (hcd : c ≠ d)
    (hcomm : val α i j hij * val γ c d hcd = val γ c d hcd * val α i j hij) :
    ((φ (commRelWord α γ hij hcd) : H) : MultiVirtualTwinGroup k n) = 1 := by
  simp only [map_mul, map_inv, Subgroup.coe_mul, InvMemClass.coe_inv]
  rw [hw, hw]; exact mul_inv_eq_one.mpr hcomm
/-- A Yang–Baxter relator maps to `1` when its generator images satisfy YB. -/
theorem lift_ybRelWord_eq_one {k n : ℕ} {H : Subgroup (MultiVirtualTwinGroup k n)}
    {φ : FreeGroup (PureTwinGen k n) →* H}
    {val : Option (Fin (k - 1)) → (a b : Fin n) → a ≠ b → MultiVirtualTwinGroup k n}
    (hw : ∀ α a b hab, ((φ (pureGenWord k n α a b hab) : H) : MultiVirtualTwinGroup k n) =
      val α a b hab)
    {α β γ : Option (Fin (k - 1))} {i j c : Fin n} (hij : i ≠ j) (hic : i ≠ c) (hjc : j ≠ c)
    (hyb : val α i j hij * val β i c hic * val γ j c hjc =
      val γ j c hjc * val β i c hic * val α i j hij) :
    ((φ (ybRelWord α β γ hij hic hjc) : H) : MultiVirtualTwinGroup k n) = 1 := by
  simp only [map_mul, map_inv, Subgroup.coe_mul, InvMemClass.coe_inv]
  rw [hw, hw, hw]; exact mul_inv_eq_one.mpr hyb

/-- Test map from `PureTwinGen 2 4` to `S_3` separating omitted mixed relations. -/
@[expose] def literal24Map (sym0 : Bool) : PureTwinGen 2 4 → Equiv.Perm (Fin 3)
  | .zero a b _ => if (a = 0 ∧ b = 1) ∨ (sym0 && (a = 1 && b = 0)) then Equiv.swap 0 1 else 1
  | .pos _ a b _ => if a = 2 ∧ b = 3 then Equiv.swap 1 2 else 1
/-- Evaluation of `literal24Map` on a type-$0$ generator. -/
theorem literal24Map_zero (sym0 : Bool) (a b : Fin 4) (hab : a ≠ b) :
    literal24Map sym0 (.zero a b hab) =
      if (a = 0 ∧ b = 1) ∨ (sym0 && (a = 1 && b = 0)) then Equiv.swap 0 1 else 1 := rfl
/-- Evaluation of `literal24Map` on a positive-type generator. -/
theorem literal24Map_pos_gen (sym0 : Bool) (β : Fin 1) (a b : Fin 4) (hab : a < b) :
    literal24Map sym0 (.pos β a b hab) = if a = 2 ∧ b = 3 then Equiv.swap 1 2 else 1 := rfl
/-- Evaluation of `FreeGroup.lift (literal24Map sym0)` on positive words. -/
theorem literal24Map_pos (sym0 : Bool) (β : Fin 1) (a b : Fin 4) (hab : a ≠ b) :
    FreeGroup.lift (literal24Map sym0) (pureGenWord 2 4 (some β) a b hab) =
      if (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) then Equiv.swap 1 2 else 1 := by
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | simp [pureGenWord, literal24Map]

end SharedHelpers

/-! ### Theorem 3.2: Presentation of $M_kVPT_n$ and literal counterexamples -/

/-- Literal defining relators (3.10)–(3.16) printed in Theorem 3.2 of `arXiv:2605.13090`. -/
inductive LiteralPureTwinRel (k n : ℕ) : FreeGroup (PureTwinGen k n) → Prop
  | zero_far_comm {i j c d : Fin n} (hij : i ≠ j) (hic : i ≠ c) (hid : i ≠ d) (hjc : j ≠ c)
      (hjd : j ≠ d) (hcd : c ≠ d) : LiteralPureTwinRel k n
      (pureGenWord k n none i j hij * pureGenWord k n none c d hcd *
        (pureGenWord k n none c d hcd * pureGenWord k n none i j hij)⁻¹)
  | pos_far_comm {α γ : Fin (k - 1)} (hαγ : α ≤ γ) {i j c d : Fin n} (hij : i ≠ j) (hic : i ≠ c)
      (hid : i ≠ d) (hjc : j ≠ c) (hjd : j ≠ d) (hcd : c ≠ d) : LiteralPureTwinRel k n
      (pureGenWord k n (some α) i j hij * pureGenWord k n (some γ) c d hcd *
        (pureGenWord k n (some γ) c d hcd * pureGenWord k n (some α) i j hij)⁻¹)
  | pos_yb (α : Fin (k - 1)) {i j c : Fin n} (hij : i ≠ j) (hic : i ≠ c) (hjc : j ≠ c) :
      LiteralPureTwinRel k n (pureGenWord k n (some α) i j hij * pureGenWord k n (some α) i c hic *
        pureGenWord k n (some α) j c hjc * (pureGenWord k n (some α) j c hjc *
          pureGenWord k n (some α) i c hic * pureGenWord k n (some α) i j hij)⁻¹)
  | pos_mixed_right {α β : Fin (k - 1)} (hαβ : α < β) {i j c : Fin n} (hij : i ≠ j) (hic : i ≠ c)
      (hjc : j ≠ c) : LiteralPureTwinRel k n (pureGenWord k n (some α) i j hij *
      pureGenWord k n (some β) i c hic * pureGenWord k n (some β) j c hjc *
        (pureGenWord k n (some β) j c hjc * pureGenWord k n (some β) i c hic *
          pureGenWord k n (some α) i j hij)⁻¹)
  | pos_mixed_left {α β : Fin (k - 1)} (hαβ : α < β) {i j c : Fin n} (hij : i ≠ j) (hic : i ≠ c)
      (hjc : j ≠ c) : LiteralPureTwinRel k n (pureGenWord k n (some α) i j hij *
      pureGenWord k n (some α) i c hic * pureGenWord k n (some β) j c hjc *
        (pureGenWord k n (some β) j c hjc * pureGenWord k n (some α) i c hic *
          pureGenWord k n (some α) i j hij)⁻¹)
  | pos_zero_yb (α : Fin (k - 1)) {i j c : Fin n} (hij : i ≠ j) (hic : i ≠ c) (hjc : j ≠ c) :
      LiteralPureTwinRel k n (pureGenWord k n (some α) i j hij * pureGenWord k n (some α) i c hic *
        pureGenWord k n none j c hjc * (pureGenWord k n none j c hjc *
          pureGenWord k n (some α) i c hic * pureGenWord k n (some α) i j hij)⁻¹)
  | pos_share_right (β : Fin (k - 1)) {i j c : Fin n} (hij : i ≠ j) (hic : i ≠ c) (hjc : j ≠ c) :
      LiteralPureTwinRel k n (pureGenWord k n (some β) i c hic * pureGenWord k n (some β) j c hjc *
        (pureGenWord k n (some β) j c hjc * pureGenWord k n (some β) i c hic)⁻¹)

/-- The set of literal defining relators (3.10)–(3.16) of Theorem 3.2. -/
def literalPureTwinRels (k n : ℕ) : Set (FreeGroup (PureTwinGen k n)) :=
  {r | LiteralPureTwinRel k n r}

/-- The group presented by the literal relation list (3.10)–(3.16) of Theorem 3.2. -/
abbrev LiteralPureMultiVirtualTwinGroup (k n : ℕ) : Type :=
  PresentedGroup (literalPureTwinRels k n)

/-- Completed defining relators for $M_kVPT_n$: extends `LiteralPureTwinRel` with
$\lambda_{i,j}^0 \lambda_{j,i}^0 = 1$ and $\lambda_{i,j}^0 \lambda_{c,d}^\gamma =
\lambda_{c,d}^\gamma \lambda_{i,j}^0$. -/
inductive PureTwinRel (k n : ℕ) : FreeGroup (PureTwinGen k n) → Prop
  | of_literal {r : FreeGroup (PureTwinGen k n)} (hr : LiteralPureTwinRel k n r) :
      PureTwinRel k n r
  | zero_inv {i j : Fin n} (hij : i ≠ j) :
      PureTwinRel k n (pureGenWord k n none i j hij * pureGenWord k n none j i hij.symm)
  | zero_pos_far_comm (γ : Fin (k - 1)) {i j c d : Fin n} (hij : i ≠ j) (hic : i ≠ c)
      (hid : i ≠ d) (hjc : j ≠ c) (hjd : j ≠ d) (hcd : c ≠ d) :
      PureTwinRel k n (pureGenWord k n none i j hij * pureGenWord k n (some γ) c d hcd *
        (pureGenWord k n (some γ) c d hcd * pureGenWord k n none i j hij)⁻¹)

/-- The completed relator set for $M_kVPT_n$. -/
def pureTwinRels (k n : ℕ) : Set (FreeGroup (PureTwinGen k n)) := {r | PureTwinRel k n r}

/-- The completed presented group isomorphic to $M_kVPT_n$. -/
abbrev PureMultiVirtualTwinGroup (k n : ℕ) : Type := PresentedGroup (pureTwinRels k n)

/-- Unified generator element in `PureMultiVirtualTwinGroup k n`. -/
def purePresGen (k n : ℕ) (α : Option (Fin (k - 1))) (a b : Fin n) (hab : a ≠ b) :
    PureMultiVirtualTwinGroup k n :=
  PresentedGroup.mk (pureTwinRels k n) (pureGenWord k n α a b hab)

section PurePresentation
open MultiVirtualTwinGroup BraidGroup

private lemma purePresGen_inv {k n : ℕ} (α : Option (Fin (k - 1))) (a b : Fin n) (hab : a ≠ b) :
    (purePresGen k n α a b hab)⁻¹ = purePresGen k n α b a hab.symm := by
  cases α with
  | none => exact inv_eq_of_mul_eq_one_right ((map_mul (PresentedGroup.mk _) _ _).symm.trans
      (PresentedGroup.one_of_mem (rels := pureTwinRels k n) (PureTwinRel.zero_inv hab)))
  | some β => exact pres_pos_inv β a b hab
private lemma purePresGen_far_comm {k n : ℕ} (α γ : Option (Fin (k - 1))) {i j c d : Fin n}
    (hij : i ≠ j) (hic : i ≠ c) (hid : i ≠ d) (hjc : j ≠ c) (hjd : j ≠ d) (hcd : c ≠ d) :
    purePresGen k n α i j hij * purePresGen k n γ c d hcd =
      purePresGen k n γ c d hcd * purePresGen k n α i j hij :=
  pres_far_comm (fun hij hic hid hjc hjd hcd ↦ PureTwinRel.of_literal
      (LiteralPureTwinRel.zero_far_comm (k := k) hij hic hid hjc hjd hcd))
    (fun γ {_ _ _ _} ↦ PureTwinRel.zero_pos_far_comm γ)
    (fun {_ _} hle {_ _ _ _} hij hic hid hjc hjd hcd ↦ PureTwinRel.of_literal
      (LiteralPureTwinRel.pos_far_comm hle hij hic hid hjc hjd hcd)) α γ hij hic hid hjc hjd hcd

/-- Forward homomorphism from `PureMultiVirtualTwinGroup k n` into `pureSubgroup k n`. -/
def pureToSubgroup (k n : ℕ) (hk : 1 ≤ k) : PureMultiVirtualTwinGroup k n →* pureSubgroup k n :=
  let g0 : (a b : Fin n) → a ≠ b → pureSubgroup k n :=
    fun a b hab ↦ ⟨pureGen k n hk ⟨0, hk⟩ a b hab, pureGen_mem_pureSubgroup ..⟩
  let g1 : Fin (k - 1) → (a b : Fin n) → a ≠ b → pureSubgroup k n :=
    fun β a b hab ↦ ⟨pureGen k n hk (posFin hk β) a b hab, pureGen_mem_pureSubgroup ..⟩
  PresentedGroup.toGroup (rels := pureTwinRels k n) (f := fun g ↦ match g with
      | .zero a b hab => g0 a b hab | .pos β a b hab => g1 β a b hab.ne) (by
    have hw := mkToSubgroupWord hk g0 g1 (pureGen k n hk ⟨0, hk⟩) (fun _ _ _ ↦ rfl)
      (fun _ _ _ _ ↦ rfl)
      (fun β a b hab ↦ Subtype.ext (pureGen_inv_eq k n hk (posFin hk β) a b hab))
    rintro r hr; apply Subtype.ext; cases hr with
    | of_literal hr => cases hr with
      | zero_far_comm h1 h2 h3 h4 h5 h6 | pos_far_comm _ h1 h2 h3 h4 h5 h6 =>
        exact lift_commRelWord_eq_one hw h1 h6 (pureGen_far_comm hk _ _ h1 h2 h3 h4 h5 h6)
      | pos_yb _ h1 h2 h3 =>
        exact lift_ybRelWord_eq_one hw h1 h2 h3
          (pureGen_pos_triple hk _ _ _ h1 h2 h3 (.inl ⟨rfl, rfl⟩))
      | pos_mixed_right hαβ h1 h2 h3 =>
        exact lift_ybRelWord_eq_one hw h1 h2 h3
          (pureGen_pos_triple hk _ _ _ h1 h2 h3 (.inr (.inl ⟨hαβ, rfl⟩)))
      | pos_mixed_left hαβ h1 h2 h3 =>
        exact lift_ybRelWord_eq_one hw h1 h2 h3
          (pureGen_pos_triple hk _ _ _ h1 h2 h3 (.inr (.inr (.inr ⟨_, hαβ, rfl, rfl⟩))))
      | pos_zero_yb _ h1 h2 h3 =>
        exact lift_ybRelWord_eq_one hw h1 h2 h3
          (pureGen_pos_triple hk _ _ _ h1 h2 h3 (.inr (.inr (.inl ⟨rfl, rfl⟩))))
      | pos_share_right _ h1 h2 h3 =>
        exact lift_commRelWord_eq_one hw h2 h3 (pureGen_pos_share_right hk _ h1 h2 h3)
    | zero_inv hij =>
      simp only [pureGenWord_none, map_mul, FreeGroup.lift_apply_of, Subgroup.coe_mul,
        OneMemClass.coe_one, g0]
      rw [← pureGen_inv_eq k n hk ⟨0, hk⟩ _ _ hij, mul_inv_cancel]
    | zero_pos_far_comm _ h1 h2 h3 h4 h5 h6 =>
      exact lift_commRelWord_eq_one hw h1 h6 (pureGen_far_comm hk _ _ h1 h2 h3 h4 h5 h6))

@[simp] theorem pureToSubgroup_purePresGen (k n : ℕ) (hk : 1 ≤ k) (α : Option (Fin (k - 1)))
    (a b : Fin n) (hab : a ≠ b) :
    ((pureToSubgroup k n hk (purePresGen k n α a b hab) : pureSubgroup k n) :
      MultiVirtualTwinGroup k n) = pureGen k n hk (optToFin hk α) a b hab := by
  cases α with
  | none => simp [pureToSubgroup, purePresGen, pureGenWord]
  | some β => rcases lt_or_gt_of_ne hab with h | h <;>
      simp [pureToSubgroup, purePresGen, pureGenWord_some_lt, pureGenWord_some_gt, h, optToFin_some]

private lemma pureTwinRels_perm_closed {k n : ℕ} (π : Equiv.Perm (Fin n))
    (r : FreeGroup (PureTwinGen k n)) (hr : r ∈ pureTwinRels k n) :
    permFreeEndo π r ∈ pureTwinRels k n := by
  have hi := fun {x y : Fin n} (h : x ≠ y) ↦ π.injective.ne h
  cases hr with
  | of_literal hr => apply PureTwinRel.of_literal; cases hr with
    | zero_far_comm h1 h2 h3 h4 h5 h6 =>
      rw [permFreeEndo_commRelWord]
      exact .zero_far_comm (hi h1) (hi h2) (hi h3) (hi h4) (hi h5) (hi h6)
    | pos_far_comm h h1 h2 h3 h4 h5 h6 =>
      rw [permFreeEndo_commRelWord]
      exact .pos_far_comm h (hi h1) (hi h2) (hi h3) (hi h4) (hi h5) (hi h6)
    | pos_yb α h1 h2 h3 => rw [permFreeEndo_ybRelWord]; exact .pos_yb α (hi h1) (hi h2) (hi h3)
    | pos_mixed_right h h1 h2 h3 =>
      rw [permFreeEndo_ybRelWord]; exact .pos_mixed_right h (hi h1) (hi h2) (hi h3)
    | pos_mixed_left h h1 h2 h3 =>
      rw [permFreeEndo_ybRelWord]; exact .pos_mixed_left h (hi h1) (hi h2) (hi h3)
    | pos_zero_yb α h1 h2 h3 =>
      rw [permFreeEndo_ybRelWord]; exact .pos_zero_yb α (hi h1) (hi h2) (hi h3)
    | pos_share_right β h1 h2 h3 =>
      rw [permFreeEndo_commRelWord]; exact .pos_share_right β (hi h1) (hi h2) (hi h3)
  | zero_inv hij => simp only [map_mul, permFreeEndo_pureGenWord]; exact .zero_inv (hi hij)
  | zero_pos_far_comm γ h1 h2 h3 h4 h5 h6 =>
    rw [permFreeEndo_commRelWord]
    exact .zero_pos_far_comm γ (hi h1) (hi h2) (hi h3) (hi h4) (hi h5) (hi h6)

/-- Symmetric-group action $S_n \to^* \mathrm{Aut}(P_{k,n})$ permuting strand indices. -/
def purePermAct (k n : ℕ) : Equiv.Perm (Fin n) →* MulAut (PureMultiVirtualTwinGroup k n) :=
  mkPresPermAct (pureTwinRels_perm_closed (k := k) (n := n))

@[simp] theorem purePermAct_purePresGen (k n : ℕ) (π : Equiv.Perm (Fin n))
    (α : Option (Fin (k - 1))) (a b : Fin n) (hab : a ≠ b) :
    purePermAct k n π (purePresGen k n α a b hab) =
      purePresGen k n α (π a) (π b) (π.injective.ne hab) :=
  mkPresPermAct_apply pureTwinRels_perm_closed π α a b hab

private def pureToSemidirect (k n : ℕ) : MultiVirtualTwinGroup k n →*
    PureMultiVirtualTwinGroup k n ⋊[purePermAct k n] Equiv.Perm (Fin n) :=
  let hact : ∀ π α a b hab, purePermAct k n π (presMk (pureTwinRels k n) α a b hab) =
      presMk (pureTwinRels k n) α (π a) (π b) (π.injective.ne hab) := purePermAct_purePresGen k n
  mkToSemidirect (purePermAct k n) hact (sdpElem (purePermAct k n) none)
    (fun α γ {_ _ _ _} ↦ purePresGen_far_comm α γ)
    (fun α {_ _ _} hij hic hjc ↦ PureTwinRel.of_literal (.pos_yb α hij hic hjc))
    (fun β {_ _ _} hij hic hjc ↦ PureTwinRel.of_literal (.pos_share_right β hij hic hjc))
    (fun {_ _} hlt {_ _ _} hij hic hjc ↦ PureTwinRel.of_literal (.pos_mixed_right hlt hij hic hjc))
    (fun {_ _} hlt {_ _ _} hij hic hjc ↦ PureTwinRel.of_literal (.pos_mixed_left hlt hij hic hjc))
    (fun i ↦ by
      dsimp only [sdpElem]; rw [sdp_mul_pair, transposition_mul_self, map_one, mul_one, hact]
      simp only [transposition_apply_strand, transposition_apply_strandSucc]
      change SemidirectProduct.inl (purePresGen k n none (strandSucc i) (strand i) _ *
        purePresGen k n none (strand i) (strandSucc i) _) = 1
      rw [← purePresGen_inv none (strandSucc i) (strand i) (strand_ne_strandSucc i).symm,
        mul_inv_cancel, map_one])
    (fun {i j} h ↦ by
      dsimp only [sdpElem]; have hne := strand_pair_ne h
      have hfi := transposition_apply_far h; have hfj := transposition_apply_far h.symm
      rw [sdp_mul_pair, sdp_mul_pair, transposition_mul_transposition_comm h]; congr 2
      simp only [hact, hfi.1, hfi.2, hfj.1, hfj.2]
      exact purePresGen_far_comm none none (strand_ne_strandSucc i).symm
        hne.2.2.2 hne.2.2.1 hne.2.1 hne.1 (strand_ne_strandSucc j).symm)
    (fun {α i j} h ↦ by
      unfold sdpVirtualGen; have hne := strand_pair_ne h
      have hfi := transposition_apply_far h; have hfj := transposition_apply_far h.symm
      have htc := transposition_mul_transposition_comm h; split_ifs
      · dsimp only [sdpElem]
        rw [sdp_inr_mul_pair, hact, htc, map_mul, ← mul_assoc]; simp only [hfi.1, hfi.2]
      · dsimp only [sdpElem]; rw [sdp_mul_pair, sdp_mul_pair, htc]; congr 2
        simp only [hact, hfi.1, hfi.2, hfj.1, hfj.2]
        exact purePresGen_far_comm (some _) none (strand_ne_strandSucc i).symm
          hne.2.2.2 hne.2.2.1 hne.2.1 hne.1 (strand_ne_strandSucc j).symm)
    (fun {α i j} hij ↦ by
      unfold sdpVirtualGen; have hji := strand_eq_strandSucc_of_succ hij; split_ifs
      · exact sdp_triv_braid_0 hact none hij
      · let α' : Fin (k - 1) := ⟨α.1 - 1, by omega⟩
        have hrel0 := congrArg Inv.inv (PresentedGroup.mk_eq_mk_of_mul_inv_mem
          (rels := pureTwinRels k n) (PureTwinRel.of_literal (.pos_zero_yb α'
            (strand_ne_strandSucc i) (strand_ne_strandSucc_of_succ hij)
            (hji ▸ strand_ne_strandSucc j))))
        have hz : (presMk (pureTwinRels k n) none (strandSucc i) (strandSucc j)
            (hji ▸ strand_ne_strandSucc j))⁻¹ = presMk (pureTwinRels k n) none (strandSucc j)
              (strandSucc i) (hji ▸ (strand_ne_strandSucc j).symm) := purePresGen_inv none _ _ _
        exact sdp_triple_rel hact (some α') (some α') none hij
          (by simpa only [map_mul, presMk_def, mul_inv_rev, hz, pres_pos_inv, mul_assoc] using
            hrel0.symm))

/-- Theorem 3.2 (completed): group isomorphism between `PureMultiVirtualTwinGroup k n` and
`MultiVirtualTwinGroup.pureSubgroup k n` ($M_kVPT_n$) for all $k \ge 1$ and $n \in \mathbb{N}$. -/
noncomputable def purePresentationEquiv (k n : ℕ) (hk : 1 ≤ k) :
    PureMultiVirtualTwinGroup k n ≃* pureSubgroup k n :=
  subgroupEquivOfSemidirect hk (permHom k n) (purePermAct k n) (pureToSubgroup k n hk)
    (pureToSemidirect k n) (pureGen k n hk ⟨0, hk⟩)
    (fun i ↦ ⟨purePresGen k n none (strandSucc i) (strand i) (strand_ne_strandSucc i).symm,
      transposition i, by simp [pureToSemidirect, mkToSemidirect, sdpElem, purePresGen, presMk], by
        simp [pureToSubgroup_purePresGen, pureGen_zero_adj_left, permSection_transposition,
          mul_virtualGen_mul_self], (permHom_twinGen k n i).symm⟩)
    (fun α i ↦ by simp only [pureToSemidirect, mkToSemidirect, lift_virtualGen])
    (permHom_virtualGen k n) (purePermAct_purePresGen k n)
    (fun a b hab ↦ pureToSubgroup_purePresGen k n hk none a b hab)
    (fun β a b hab ↦ pureToSubgroup_purePresGen k n hk (some β) a b hab)
    (fun π ↦ permSection_conj_pureGen k n hk π ⟨0, hk⟩)
    (fun _ ↦ by
      rw [pureGen_zero_adj_right, map_mul]; simp only [pureToSemidirect, mkToSemidirect,
        lift_virtualGen, lift_twinGen, sdpVirtualGen, ↓reduceDIte, sdpElem]
      rw [sdp_inr_mul_pair, transposition_mul_self, map_one, mul_one]
      have hact0 := purePermAct_purePresGen k n (transposition ⟨0, by omega⟩) none
        (strandSucc ⟨0, by omega⟩) (strand ⟨0, by omega⟩) (strand_ne_strandSucc _).symm
      simp only [transposition_apply_strand, transposition_apply_strandSucc] at hact0
      exact congrArg SemidirectProduct.inl hact0)

@[simp] theorem purePresentationEquiv_purePresGen (k n : ℕ) (hk : 1 ≤ k) (α : Option (Fin (k - 1)))
    (a b : Fin n) (hab : a ≠ b) :
    ((purePresentationEquiv k n hk (purePresGen k n α a b hab) : pureSubgroup k n) :
      MultiVirtualTwinGroup k n) = pureGen k n hk (optToFin hk α) a b hab := by
  simp only [purePresentationEquiv, subgroupEquivOfSemidirect, MulEquiv.coe_mk, Equiv.coe_fn_mk,
    pureToSubgroup_purePresGen]

/-! #### Counterexamples to the literal relation list of Theorem 3.2 -/

/-- At `(k, n) = (1, 2)`, the literal relation set (3.10)–(3.16) of Theorem 3.2 is empty. -/
theorem literalPureTwinRels_1_2_eq_empty : literalPureTwinRels 1 2 = ∅ := by
  ext r; simp only [literalPureTwinRels, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro hr; cases hr with
  | zero_far_comm hij hic _ hjc _ _ => omega
  | @pos_far_comm α _ _ _ _ _ _ _ _ _ _ _ _ => exact α.elim0
  | pos_yb α _ _ _ | pos_zero_yb α _ _ _ | pos_share_right α _ _ _ => exact α.elim0
  | @pos_mixed_right α _ _ _ _ _ _ _ _ | @pos_mixed_left α _ _ _ _ _ _ _ _ => exact α.elim0

/-- In `LiteralPureMultiVirtualTwinGroup 1 2`, $\lambda_{0,1}^0$ and $\lambda_{1,0}^0$ do not
commute. -/
theorem literalPure_1_2_nonabelian :
    ∃ x y : LiteralPureMultiVirtualTwinGroup 1 2, x * y ≠ y * x := by
  let f : PureTwinGen 1 2 → Equiv.Perm (Fin 3)
    | .zero a _ _ => if a = 0 then Equiv.swap 0 1 else Equiv.swap 1 2
    | .pos β _ _ _ => β.elim0
  let φ : LiteralPureMultiVirtualTwinGroup 1 2 →* Equiv.Perm (Fin 3) :=
    PresentedGroup.toGroup (rels := literalPureTwinRels 1 2) (f := f) (fun r hr ↦ by
      rw [literalPureTwinRels_1_2_eq_empty] at hr; exact hr.elim)
  exact ⟨PresentedGroup.of (.zero 0 1 (by decide)), PresentedGroup.of (.zero 1 0 (by decide)),
    fun h ↦ swap_01_12_ne (by simpa [φ, f] using congrArg φ h)⟩

/-- The actual pure subgroup `pureSubgroup 1 2` is abelian (cyclic generated by
$\lambda_{0,1}^0$). -/
theorem pureSubgroup_1_2_comm (x y : pureSubgroup 1 2) : x * y = y * x := by
  have heq := purePresentationEquiv 1 2 le_rfl
  let g0 : PureMultiVirtualTwinGroup 1 2 := purePresGen 1 2 none 0 1 (by decide)
  have hmem : ∀ z : PureMultiVirtualTwinGroup 1 2, z ∈ Subgroup.zpowers g0 :=
    PresentedGroup.generated_by (pureTwinRels 1 2) (Subgroup.zpowers g0) (by
      rintro (⟨a, b, hab⟩ | ⟨β, _, _, _⟩)
      · fin_cases a <;> fin_cases b
        · exact absurd rfl hab
        · exact ⟨1, by simp [g0, purePresGen, pureGenWord]; rfl⟩
        · exact ⟨-1, by
            change g0 ^ (-1 : ℤ) = purePresGen 1 2 none 1 0 _; rw [zpow_neg_one, purePresGen_inv]⟩
        · exact absurd rfl hab
      · exact β.elim0)
  obtain ⟨m, hm⟩ := hmem (heq.symm x); obtain ⟨l, hl⟩ := hmem (heq.symm y)
  apply heq.symm.injective; rw [map_mul, map_mul, ← hm, ← hl, ← zpow_add, ← zpow_add, add_comm]

/-- Literal Theorem 3.2 fails at `(k, n) = (1, 2)`: the literal presented group is non-abelian
whereas $M_1VPT_2$ is abelian. -/
theorem not_nonempty_mulEquiv_literalPure_pureSubgroup_1_2 :
    ¬ Nonempty (LiteralPureMultiVirtualTwinGroup 1 2 ≃* pureSubgroup 1 2) := by
  rintro ⟨e⟩; obtain ⟨x, y, hxy⟩ := literalPure_1_2_nonabelian
  exact hxy (e.injective (by rw [map_mul, map_mul]; exact pureSubgroup_1_2_comm (e x) (e y)))

/-- At `(k, n) = (2, 4)`, the literal Theorem 3.2 presentation does not force $\lambda_{0,1}^0$
and $\lambda_{2,3}^1$ to commute (witnessing the omission of mixed far commutation). -/
theorem literalPure_zero_pos_not_commute_2_4 :
    PresentedGroup.of (rels := literalPureTwinRels 2 4) (.zero 0 1 (by decide)) *
      PresentedGroup.of (rels := literalPureTwinRels 2 4) (.pos 0 2 3 (by decide)) ≠
    PresentedGroup.of (rels := literalPureTwinRels 2 4) (.pos 0 2 3 (by decide)) *
      PresentedGroup.of (rels := literalPureTwinRels 2 4) (.zero 0 1 (by decide)) := by
  have hword0 : ∀ (a b : Fin 4) (hab : a ≠ b),
      FreeGroup.lift (literal24Map true) (pureGenWord 2 4 none a b hab) =
        if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) then Equiv.swap 0 1 else 1 := fun _ _ _ ↦ by
    simp [pureGenWord, literal24Map]
  let φ : LiteralPureMultiVirtualTwinGroup 2 4 →* Equiv.Perm (Fin 3) :=
    PresentedGroup.toGroup (rels := literalPureTwinRels 2 4) (f := literal24Map true) (by
      rintro r hr; cases hr with
      | zero_far_comm => simp only [map_mul, map_inv, hword0]; split_ifs <;> simp
      | pos_far_comm | pos_yb | pos_share_right =>
        simp only [map_mul, map_inv, literal24Map_pos]; split_ifs <;> simp
      | pos_mixed_right hαβ | pos_mixed_left hαβ => exact absurd hαβ (by omega)
      | pos_zero_yb α hij hic hjc =>
        rename_i i j c; simp only [map_mul, map_inv, hword0, literal24Map_pos]
        have hnot : ¬ ((((i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)) ∨
              ((i = 2 ∧ c = 3) ∨ (i = 3 ∧ c = 2))) ∧ ((j = 0 ∧ c = 1) ∨ (j = 1 ∧ c = 0))) := by
          fin_cases i <;> fin_cases j <;> fin_cases c <;> decide
        split_ifs at hnot ⊢ <;> simp_all)
  exact fun h ↦ swap_01_12_ne (by simpa [φ, literal24Map] using congrArg φ h)

/-- By contrast, in $M_2VPT_4$ the actual pure generators $\lambda_{0,1}^0$ and $\lambda_{2,3}^1$
commute. -/
theorem pureGen_zero_pos_commute_2_4 :
    pureGen 2 4 (by omega) 0 0 1 (by decide) * pureGen 2 4 (by omega) 1 2 3 (by decide) =
      pureGen 2 4 (by omega) 1 2 3 (by decide) * pureGen 2 4 (by omega) 0 0 1 (by decide) :=
  pureGen_far_comm (by omega) 0 1 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)

end PurePresentation


end Papers.arxiv_2605_13090

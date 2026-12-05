module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sachin Sarode, Chetan Patil, Vinayak Joshi,
   "On $S$-prime and $S$-primary elements in multiplicative lattices", arXiv:2606.11932,
   https://arxiv.org/abs/2606.11932. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sachin Sarode, Chetan Patil, and Vinayak Joshi,
"On S-prime and S-primary elements in multiplicative lattices", arXiv:2606.11932 (v1),
https://arxiv.org/abs/2606.11932. Original paper copyright (c) 2026 Sachin Sarode, Chetan Patil,
and Vinayak Joshi, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2606_11932/README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Ring.Ext
public import Mathlib.Algebra.Ring.Subring.Defs
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Data.List.TFAE
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2606_11932.Defs
public import Papers.arxiv_2606_11932.MulClosed

/-!
# Weakly $S$-Prime Elements: Subset Change, Saturation, Quotients, and Direct Products

Formalizes Section 4 (lines 606–727) of `arXiv:2606.11932v1` (*On $S$-prime and $S$-primary
elements in multiplicative lattices* by Sachin Sarode, Chetan Patil, and Vinayak Joshi) in
`namespace Papers.arxiv_2606_11932` under standard Lean axioms, covering subset descent and
monotonicity (`IsWeaklySPrime.of_subset_exists_mul_mem`, `IsWeaklySPrime.mono_of_forall_not_le`),
`ZMod 12` and `Ideal ℤ` benchmarks, saturation (`isWeaklySPrime_iff_saturation`), bottom upgrade,
`S`-absorption (`mul_of_exists_le`, `inf_of_exists_le`), quotients (`IsWeaklySPrime.quotient`,
`isSPrime_of_quotient_isWeaklySPrime`, `isWeaklySPrime_of_quotient_isWeaklySPrime`), binary and
finite direct products (`isSPrime_prod_iff`, `isWeaklySPrime_prod_iff`,
`isWeaklySPrime_prod_tfae`, `isWeaklySPrime_pi_iff`), and `SBranchRing`.

## Source correspondence

`On_S-prime_and_S-primary_elements_10June_2026.tex` (`arXiv:2606.11932v1`), Section 4 (lines
606–727): lines 606, 614, 622, 633, 638, 647, 655, 666, 695, 699, and 718.

## Formalization Notes

- **Lemma `\label{L4.20}` (lines 614–620)**: Missing `∀ t ∈ S', ¬ t ≤ p` when enlarging `S ⊆ S'`
  (`not_mono_isWeaklySPrime_without_disjoint`;
  repaired in `IsWeaklySPrime.mono_of_forall_not_le`).
- **Quotient proof typos (lines 666–691)**: Line 683 writes "$\bar{S}$-primary" for "weakly
  $\bar{S}$-prime" and line 682 has a stray "Let $xy=0$."; compactness of `i` is unneeded.
- **Direct-product remark (line 695)**: Claims `9ℤ` and `4ℤ` are weakly `{ℤ}`-prime in `Id(ℤ)`
  (`not_isWeaklyPrime_span_nine_int`); we verify `not_isWeaklySPrime_prod_nine_four_int` and
  supply the genuine prime witness `(3ℤ, 2ℤ)`.
- **Finite-product corollary (line 718)**: Omits `2 ≤ Fintype.card ι` and `p ≠ ⊥`
  (`not_isWeaklySPrime_pi_iff_of_bot`, `not_isWeaklySPrime_pi_iff_of_card_one_ne_bot` via
  `SBranchRing`); `isWeaklySPrime_pi_iff` gives the sharp equivalence under both hypotheses.
-/

public section

namespace Papers.arxiv_2606_11932

open MultiplicativeLattice
open scoped MultiplicativeLattice

/-! ### Subset Descent, Monotonicity, and `ZMod 12` Benchmarks -/

/-- If `S ⊆ S'` in a `V`-lattice `L` and every `s ∈ S'` admits `t ∈ S'` with `s * t ∈ S`, then any
weakly `S'`-prime element is weakly `S`-prime. -/
theorem IsWeaklySPrime.of_subset_exists_mul_mem {L : Type*} [CommMonoid L] [CompleteLattice L]
    [IsVLattice L] {S S' : Set L} (hsub : S ⊆ S')
    (hmul_mem : ∀ s ∈ S', ∃ t ∈ S', s * t ∈ S) {p : L} (hp : IsWeaklySPrime S' p) :
    IsWeaklySPrime S p := by
  rw [isWeaklySPrime_iff] at hp ⊢
  obtain ⟨hp_prop, hdisj, s, hs', hmul⟩ := hp; obtain ⟨t, _, hst⟩ := hmul_mem s hs'
  refine ⟨hp_prop, fun u hu ↦ hdisj u (hsub hu), s * t, hst, fun a b hab0 hab ↦ ?_⟩
  exact (hmul a b hab0 hab).imp (fun ha ↦ (mul_le_mul_left (vMul_le_left s t) a).trans ha)
    (fun hb ↦ (mul_le_mul_left (vMul_le_left s t) b).trans hb)

/-- If `S ⊆ S'` and `∀ t ∈ S', ¬ t ≤ p`, then every weakly `S`-prime element `p` is weakly
`S'`-prime (sharp repair for `\label{L4.20}`). -/
theorem IsWeaklySPrime.mono_of_forall_not_le {L : Type*} [CommMonoid L] [CompleteLattice L]
    {S S' : Set L} {p : L} (hp : IsWeaklySPrime S p) (hsub : S ⊆ S')
    (hdisj : ∀ t ∈ S', ¬ t ≤ p) : IsWeaklySPrime S' p := by
  rw [isWeaklySPrime_iff] at hp ⊢; obtain ⟨hp_prop, _, s, hs, hmul⟩ := hp
  exact ⟨hp_prop, hdisj, s, hsub hs, hmul⟩

private lemma span_eq_span_zmod12 {a b : ZMod 12} (h1 : ∃ k : ZMod 12, a = b * k)
    (h2 : ∃ k : ZMod 12, b = a * k) : Ideal.span {a} = Ideal.span {b} :=
  le_antisymm ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton.mpr h1))
    ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton.mpr h2))

private lemma mem_span_three_zmod12_iff {x : ZMod 12} :
    x ∈ Ideal.span {(3 : ZMod 12)} ↔ (4 : ZMod 12) * x = 0 := by
  have hdiv : ∀ y : ZMod 12, (4 : ZMod 12) * y = 0 →
      y = 3 * ((y.val / 3 : ℕ) : ZMod 12) := by decide
  refine ⟨fun hx ↦ ?_, fun hx ↦ Ideal.mem_span_singleton.mpr ⟨_, hdiv x hx⟩⟩
  obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton.mp hx
  rw [← mul_assoc, show (4 : ZMod 12) * 3 = 0 by decide, zero_mul]

/-- Counterexample refuting `\label{L4.20}` without disjointness from `S'`: in `Ideal (ZMod 12)`
with `S = {(1)} ⊆ S' = {(1), (3)}` and `p = (3)`, `p` is weakly `S`-prime yet not weakly
`S'`-prime. -/
theorem not_mono_isWeaklySPrime_without_disjoint :
    let S : Set (Ideal (ZMod 12)) := {(1 : Ideal (ZMod 12))}
    let S' : Set (Ideal (ZMod 12)) := {(1 : Ideal (ZMod 12)), Ideal.span {(3 : ZMod 12)}}
    let p : Ideal (ZMod 12) := Ideal.span {(3 : ZMod 12)}
    IsMulClosed S ∧ IsMulClosed S' ∧ S ⊆ S' ∧ IsWeaklySPrime S p ∧ ¬ IsWeaklySPrime S' p := by
  intro S S' p
  have hbot_ne_top : (⊥ : Ideal (ZMod 12)) ≠ ⊤ := fun h ↦ absurd
    ((Submodule.mem_bot (ZMod 12)).mp (h ▸ Submodule.mem_top : (1 : ZMod 12) ∈ ⊥)) (by decide)
  have : Nontrivial (Ideal (ZMod 12)) := ⟨⟨⊥, ⊤, hbot_ne_top⟩⟩
  have hS' : IsMulClosed S' := by
    rw [isMulClosed_iff]; refine ⟨?_, Or.inl rfl, ?_, ?_⟩
    · rintro _ (rfl | rfl)
      · rw [Ideal.one_eq_top]; exact Ideal.isCompactElement_top
      · exact (Submodule.fg_iff_compact _).mp (Submodule.fg_span_singleton _)
    · rintro (h | h)
      · exact hbot_ne_top (h.trans Ideal.one_eq_top)
      · exact absurd (Ideal.span_singleton_eq_bot.mp h.symm) (by decide)
    · rintro _ _ (rfl | rfl) (rfl | rfl)
      · exact Or.inl (one_mul _)
      · exact Or.inr (one_mul _)
      · exact Or.inr (mul_one _)
      · rw [Ideal.span_singleton_mul_span_singleton, show (3 : ZMod 12) * 3 = 9 by decide]
        exact Or.inr (span_eq_span_zmod12 ⟨3, by decide⟩ ⟨3, by decide⟩)
  have hp_prime : IsPrime p := by
    rw [isPrime_ideal_iff, Ideal.isPrime_iff]
    refine ⟨fun htop ↦ absurd (mem_span_three_zmod12_iff.mp
        (htop.symm ▸ (Submodule.mem_top : (1 : ZMod 12) ∈ ⊤))) (by decide), fun {x y} hxy ↦ ?_⟩
    rw [mem_span_three_zmod12_iff, mem_span_three_zmod12_iff]
    exact (by decide : ∀ a b : ZMod 12, (4 : ZMod 12) * (a * b) = 0 →
      (4 : ZMod 12) * a = 0 ∨ (4 : ZMod 12) * b = 0) x y (mem_span_three_zmod12_iff.mp hxy)
  exact ⟨isMulClosed_singleton_one', hS', Set.singleton_subset_iff.mpr (Or.inl rfl),
    isWeaklySPrime_singleton_one_iff.mpr hp_prime.isWeaklyPrime,
    fun hp ↦ hp.not_le (Or.inr rfl) le_rfl⟩

private lemma span_mem_zmod12_one_two_four {x : ZMod 12} (hx : x = 1 ∨ x = 2 ∨ x = 4 ∨ x = 8) :
    Ideal.span {x} ∈ ({Ideal.span {(1 : ZMod 12)}, Ideal.span {2}, Ideal.span {4}} :
      Set (Ideal (ZMod 12))) := by
  rcases hx with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inr (span_eq_span_zmod12 ⟨2, by decide⟩ ⟨2, by decide⟩))

/-- In `Ideal (ZMod 12)`, `{(1), (2), (4)}` is multiplicatively closed. -/
theorem isMulClosed_zmod12_one_two_four :
    IsMulClosed ({Ideal.span {(1 : ZMod 12)}, Ideal.span {2}, Ideal.span {4}} :
      Set (Ideal (ZMod 12))) := by
  rw [isMulClosed_iff]
  refine ⟨?_, Or.inl (Ideal.one_eq_top.trans Ideal.span_singleton_one.symm), ?_, ?_⟩
  · rintro _ (rfl | rfl | rfl) <;>
      exact (Submodule.fg_iff_compact _).mp (Submodule.fg_span_singleton _)
  · rintro (h | h | h) <;> exact absurd (Ideal.span_singleton_eq_bot.mp h.symm) (by decide)
  · rintro _ _ (rfl | rfl | rfl) (rfl | rfl | rfl) <;>
      rw [Ideal.span_singleton_mul_span_singleton] <;>
      exact span_mem_zmod12_one_two_four (by decide)

private lemma two_mul_eq_zero_of_mem_span_six_zmod12 {x : ZMod 12}
    (hx : x ∈ Ideal.span {(6 : ZMod 12)}) : (2 : ZMod 12) * x = 0 := by
  obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton.mp hx
  rw [← mul_assoc, show (2 : ZMod 12) * 6 = 0 by decide, zero_mul]

/-- In `Ideal (ZMod 12)`, `(6)` is weakly `{(1), (2), (4)}`-prime. -/
theorem isWeaklySPrime_span_six_zmod12 :
    IsWeaklySPrime ({Ideal.span {(1 : ZMod 12)}, Ideal.span {2}, Ideal.span {4}} :
      Set (Ideal (ZMod 12))) (Ideal.span {(6 : ZMod 12)}) := by
  have hdisj : ∀ t ∈ ({Ideal.span {(1 : ZMod 12)}, Ideal.span {2}, Ideal.span {4}} :
      Set (Ideal (ZMod 12))), ¬ t ≤ Ideal.span {(6 : ZMod 12)} := by
    rintro _ (rfl | rfl | rfl) hle <;>
      exact absurd (two_mul_eq_zero_of_mem_span_six_zmod12
        ((Ideal.span_singleton_le_iff_mem _).mp hle)) (by decide)
  have hprop : IsProper (Ideal.span {(6 : ZMod 12)}) := isProper_ideal_iff.mpr fun htop ↦
    absurd (two_mul_eq_zero_of_mem_span_six_zmod12
      (htop ▸ Submodule.mem_top : (1 : ZMod 12) ∈ _)) (by decide)
  rw [isWeaklySPrime_iff, ← isProper_iff]
  refine ⟨hprop, hdisj, Ideal.span {(2 : ZMod 12)}, Or.inr (Or.inl rfl), fun I J _ hIJ ↦ ?_⟩
  by_contra hnot
  rw [not_or, Ideal.span_singleton_mul_le_iff, Ideal.span_singleton_mul_le_iff] at hnot
  obtain ⟨hnotI, hnotJ⟩ := hnot; push Not at hnotI hnotJ
  obtain ⟨a, haI, ha6⟩ := hnotI; obtain ⟨b, hbJ, hb6⟩ := hnotJ
  have hab := two_mul_eq_zero_of_mem_span_six_zmod12 (hIJ (Ideal.mul_mem_mul haI hbJ))
  have hmem : ∀ x : ZMod 12, (4 : ZMod 12) * x = 0 →
      (2 : ZMod 12) * x ∈ Ideal.span {(6 : ZMod 12)} := fun x hx ↦
    Ideal.mem_span_singleton.mpr ⟨((x.val / 3 : ℕ) : ZMod 12), (by decide : ∀ y : ZMod 12,
      (4 : ZMod 12) * y = 0 → (2 : ZMod 12) * y = 6 * ((y.val / 3 : ℕ) : ZMod 12)) x hx⟩
  exact (((by decide : ∀ x y : ZMod 12, (2 : ZMod 12) * (x * y) = 0 →
    (4 : ZMod 12) * x = 0 ∨ (4 : ZMod 12) * y = 0) a b hab).imp (hmem a) (hmem b)).elim ha6 hb6

/-- In `Ideal (ZMod 12)`, `(6)` is not weakly prime (`(2) * (3) = (6) ≠ ⊥`). -/
theorem not_isWeaklyPrime_span_six_zmod12 : ¬ IsWeaklyPrime (Ideal.span {(6 : ZMod 12)}) := by
  rw [isWeaklyPrime_iff]; rintro ⟨_, hmul⟩
  have h23 : Ideal.span {(2 : ZMod 12)} * Ideal.span {3} = Ideal.span {6} := by
    rw [Ideal.span_singleton_mul_span_singleton]; norm_num
  have hne : Ideal.span {(2 : ZMod 12)} * Ideal.span {3} ≠ ⊥ := by
    rw [h23]; exact fun hbot ↦ absurd (Ideal.span_singleton_eq_bot.mp hbot) (by decide)
  rcases hmul _ _ hne h23.le with h2 | h3 <;>
    exact absurd (two_mul_eq_zero_of_mem_span_six_zmod12
      ((Ideal.span_singleton_le_iff_mem _).mp ‹_›)) (by decide)

/-- In `Ideal (ZMod 12)`, `(6)` is not weakly `{(1)}`-prime. -/
theorem not_isWeaklySPrime_singleton_one_span_six_zmod12 :
    ¬ IsWeaklySPrime ({(1 : Ideal (ZMod 12))} : Set (Ideal (ZMod 12)))
      (Ideal.span {(6 : ZMod 12)}) := by
  rw [isWeaklySPrime_singleton_one_iff]; exact not_isWeaklyPrime_span_six_zmod12

private lemma decomp_two_zmod12 :
    ∀ x : ZMod 12, (∃ k : ZMod 12, x = 2 * k) ∨ ∃ k : ZMod 12, 1 = x - 2 * k := by decide

private lemma decomp_four_zmod12 :
    ∀ x : ZMod 12, (∃ k : ZMod 12, x = 4 * k) ∨
      (∃ a b : ZMod 12, a * x + b * 4 = 1 ∨ a * x + b * 4 = 2) := by decide

/-- In `Ideal (ZMod 12)`, the saturation of `S = {(1), (4)}` equals `{(1), (2), (4)}`. -/
theorem saturation_span_one_four_zmod12 :
    saturation ({Ideal.span {(1 : ZMod 12)}, Ideal.span {4}} : Set (Ideal (ZMod 12))) =
      {Ideal.span {1}, Ideal.span {2}, Ideal.span {4}} := by
  ext I; rw [mem_saturation_iff]; constructor
  · rintro ⟨_, J, _, hIJ⟩
    have h4I : (4 : ZMod 12) ∈ I := hIJ.elim (fun h1 ↦ (h1 ▸ mul_le_left I J) (by simp))
      (fun h4 ↦ (h4 ▸ mul_le_left I J) (Ideal.mem_span_singleton_self 4))
    by_cases h1I : (1 : ZMod 12) ∈ I
    · exact Or.inl (le_antisymm (by simp) ((Ideal.span_singleton_le_iff_mem I).mpr h1I))
    · by_cases h2I : (2 : ZMod 12) ∈ I
      · refine Or.inr (Or.inl (le_antisymm (fun x hxI ↦ ?_)
          ((Ideal.span_singleton_le_iff_mem I).mpr h2I)))
        rcases decomp_two_zmod12 x with hk | ⟨k, h1⟩
        · exact Ideal.mem_span_singleton.mpr hk
        · exact absurd (h1 ▸ I.sub_mem hxI (I.mul_mem_right k h2I)) h1I
      · refine Or.inr (Or.inr (le_antisymm (fun x hxI ↦ ?_)
          ((Ideal.span_singleton_le_iff_mem I).mpr h4I)))
        rcases decomp_four_zmod12 x with hk | ⟨a, b, h1 | h2⟩
        · exact Ideal.mem_span_singleton.mpr hk
        · exact absurd (h1 ▸ I.add_mem (I.mul_mem_left a hxI) (I.mul_mem_left b h4I)) h1I
        · exact absurd (h2 ▸ I.add_mem (I.mul_mem_left a hxI) (I.mul_mem_left b h4I)) h2I
  · have hcomp : ∀ r : ZMod 12, IsCompactElement (Ideal.span {r}) :=
      fun r ↦ (Submodule.fg_iff_compact _).mp (Submodule.fg_span_singleton r)
    rintro (rfl | rfl | rfl)
    · exact ⟨hcomp 1, _, hcomp 1,
        Or.inl (by rw [Ideal.span_singleton_mul_span_singleton, one_mul])⟩
    · exact ⟨hcomp 2, _, hcomp 2, Or.inr (Set.mem_singleton_iff.mpr <| by
        rw [Ideal.span_singleton_mul_span_singleton]
        exact congrArg (fun r : ZMod 12 ↦ Ideal.span {r}) (by decide))⟩
    · exact ⟨hcomp 4, _, hcomp 1, Or.inr (Set.mem_singleton_iff.mpr <| by
        rw [Ideal.span_singleton_mul_span_singleton, mul_one])⟩

/-! ### Saturation, Bottom Upgrade, `S`-Absorption, and Quotients -/

section VLatticeProperties

variable {L : Type*} [CommMonoid L] [CompleteLattice L] [IsVLattice L]

/-- In a `V`-lattice, `p` is weakly `S`-prime iff `p` is weakly `saturation S`-prime. -/
theorem isWeaklySPrime_iff_saturation {S : Set L} (hS : IsMulClosed S) {p : L} :
    IsWeaklySPrime S p ↔ IsWeaklySPrime (saturation S) p := by
  refine ⟨fun hp ↦ hp.mono_of_forall_not_le (subset_saturation hS)
    ((forall_not_le_saturation_iff hS).mpr fun _ ht ↦ hp.not_le ht), fun hp ↦ ?_⟩
  rw [isWeaklySPrime_iff] at hp ⊢
  obtain ⟨hp_prop, hdisj_sat, sStar, hsStar, hmul⟩ := hp
  obtain ⟨_, y, _, hsStary⟩ := mem_saturation_iff.mp hsStar
  refine ⟨hp_prop, (forall_not_le_saturation_iff hS).mp hdisj_sat, sStar * y, hsStary,
    fun a b hab0 hab ↦ (hmul a b hab0 hab).imp
      (fun ha ↦ (mul_le_mul_left (vMul_le_left sStar y) a).trans ha)
      (fun hb ↦ (mul_le_mul_left (vMul_le_left sStar y) b).trans hb)⟩

/-- In a `V`-lattice, if `p` is weakly `S`-prime and `⊥` is `S`-prime, then `p` is `S`-prime. -/
theorem IsWeaklySPrime.isSPrime_of_isSPrime_bot {S : Set L} (hS : IsMulClosed S) {p : L}
    (hp : IsWeaklySPrime S p) (hbot : IsSPrime S ⊥) : IsSPrime S p := by
  rw [isWeaklySPrime_iff] at hp; rw [isSPrime_iff] at hbot ⊢
  obtain ⟨hp_prop, hdisj, s₁, hs₁, hmul₁⟩ := hp; obtain ⟨_, _, s₂, hs₂, hmul₂⟩ := hbot
  refine ⟨hp_prop, hdisj, s₁ * s₂, hS.mul_mem hs₁ hs₂, fun a b hab ↦ ?_⟩
  by_cases hab0 : a * b ≠ ⊥
  · exact (hmul₁ a b hab0 hab).imp (fun ha ↦ (mul_le_mul_left (vMul_le_left s₁ s₂) a).trans ha)
      (fun hb ↦ (mul_le_mul_left (vMul_le_left s₁ s₂) b).trans hb)
  · push Not at hab0
    exact (hmul₂ a b hab0.le).imp
      (fun ha ↦ (mul_le_mul_left (vMul_le_right s₁ s₂) a).trans (ha.trans bot_le))
      (fun hb ↦ (mul_le_mul_left (vMul_le_right s₁ s₂) b).trans (hb.trans bot_le))

/-- In a `V`-lattice, if `p` is weakly `S`-prime and `t ≤ q` for some `t ∈ S`, then `p * q` is
weakly `S`-prime. -/
theorem IsWeaklySPrime.mul_of_exists_le {S : Set L} (hS : IsMulClosed S) {p q : L}
    (hp : IsWeaklySPrime S p) (hq : ∃ t ∈ S, t ≤ q) : IsWeaklySPrime S (p * q) := by
  rw [isWeaklySPrime_iff] at hp ⊢
  obtain ⟨hp_prop, hdisj, s, hs, hmul⟩ := hp; obtain ⟨t₀, ht₀, ht₀q⟩ := hq
  refine ⟨(vMul_le_left p q).trans_lt hp_prop,
    fun t ht hle ↦ hdisj t ht (hle.trans (vMul_le_left p q)), s * t₀, hS.mul_mem hs ht₀,
    fun c d hcd0 hcd ↦ (hmul c d hcd0 (hcd.trans (vMul_le_left p q))).imp
      (fun hc ↦ (mul_right_comm s t₀ c).le.trans (mul_le_mul' hc ht₀q))
      (fun hd ↦ (mul_right_comm s t₀ d).le.trans (mul_le_mul' hd ht₀q))⟩

/-- In a `V`-lattice, if `p` is weakly `S`-prime and `t ≤ q` for some `t ∈ S`, then `p ⊓ q` is
weakly `S`-prime. -/
theorem IsWeaklySPrime.inf_of_exists_le {S : Set L} (hS : IsMulClosed S) {p q : L}
    (hp : IsWeaklySPrime S p) (hq : ∃ t ∈ S, t ≤ q) : IsWeaklySPrime S (p ⊓ q) := by
  rw [isWeaklySPrime_iff] at hp ⊢
  obtain ⟨hp_prop, hdisj, s, hs, hmul⟩ := hp; obtain ⟨t₀, ht₀, ht₀q⟩ := hq
  refine ⟨inf_le_left.trans_lt hp_prop, fun t ht hle ↦ hdisj t ht (hle.trans inf_le_left),
    s * t₀, hS.mul_mem hs ht₀, fun c d hcd0 hcd ↦ (hmul c d hcd0 (hcd.trans inf_le_left)).imp
      (fun hc ↦ ((mul_right_comm s t₀ c).le.trans (mul_le_mul' hc ht₀q)).trans (vMul_le_inf p q))
      (fun hd ↦ ((mul_right_comm s t₀ d).le.trans (mul_le_mul' hd ht₀q)).trans (vMul_le_inf p q))⟩

end VLatticeProperties

section QuotientWeaklySPrime

variable {L : Type*} [CommMonoid L] [CompleteLattice L] [IsQuantale L] [IsIntegral L]

/-- If `i ≤ j` and `j` is weakly `S`-prime, then `⟨j, hij⟩` is weakly `quotientImageSet i S`-prime
in `Quotient i`. -/
theorem IsWeaklySPrime.quotient {S : Set L} {i j : L} (hij : i ≤ j) (hj : IsWeaklySPrime S j) :
    IsWeaklySPrime (quotientImageSet i S) (⟨j, hij⟩ : Quotient i) := by
  rw [isWeaklySPrime_iff] at hj ⊢; obtain ⟨hj_prop, hdisj, s, hs, hmul⟩ := hj
  refine ⟨isProper_quotient_iff.mpr (isProper_iff.mpr hj_prop),
    (forall_not_le_quotientImageSet_iff hij).mpr hdisj,
    ⟨s ⊔ i, le_sup_right⟩, mk_sup_mem_quotientImageSet hs, fun x y hxy_ne hxy_le ↦ ?_⟩
  have hval_ne : x.val * y.val ≠ ⊥ := fun h0 ↦ hxy_ne <| Quotient.ext <| by
    rw [Quotient.val_mul, h0, bot_sup_eq, Quotient.val_bot]
  refine (hmul x.val y.val hval_ne (le_sup_left.trans hxy_le)).imp (fun hx ↦ ?_) (fun hy ↦ ?_)
  · change (s ⊔ i) * x.val ⊔ i ≤ j; rw [Quantale.sup_mul_distrib]
    exact sup_le (sup_le hx ((mul_le_left i x.val).trans hij)) hij
  · change (s ⊔ i) * y.val ⊔ i ≤ j; rw [Quantale.sup_mul_distrib]
    exact sup_le (sup_le hy ((mul_le_left i y.val).trans hij)) hij

private lemma quotient_mul_not_le_case {i j s₁ s₂ a b : L} (hij : i ≤ j)
    (hmul_j : ∀ x y : Quotient i, x * y ≠ ⊥ → x * y ≤ ⟨j, hij⟩ →
      ⟨s₁ ⊔ i, le_sup_right⟩ * x ≤ ⟨j, hij⟩ ∨ ⟨s₁ ⊔ i, le_sup_right⟩ * y ≤ ⟨j, hij⟩)
    (hab : a * b ≤ j) (habi : ¬ a * b ≤ i) : (s₁ * s₂) * a ≤ j ∨ (s₁ * s₂) * b ≤ j := by
  let x : Quotient i := ⟨a ⊔ i, le_sup_right⟩; let y : Quotient i := ⟨b ⊔ i, le_sup_right⟩
  have hxy_ne : x * y ≠ ⊥ := fun hbot ↦
    habi (by simpa [x, y, quotient_mk_sup_mul_mk_sup] using congrArg Quotient.val hbot)
  have hxy_le : x * y ≤ ⟨j, hij⟩ := by rw [quotient_mk_sup_mul_mk_sup]; exact sup_le hab hij
  refine (hmul_j x y hxy_ne hxy_le).imp (fun hx ↦ ?_) (fun hy ↦ ?_)
  · rw [quotient_mk_sup_mul_mk_sup] at hx
    exact (mul_le_mul_left (mul_le_left s₁ s₂) a).trans (le_sup_left.trans hx)
  · rw [quotient_mk_sup_mul_mk_sup] at hy
    exact (mul_le_mul_left (mul_le_left s₁ s₂) b).trans (le_sup_left.trans hy)

/-- If `i ≤ j`, `⟨j, hij⟩` is weakly `quotientImageSet i S`-prime in `Quotient i`, and `i` is
`S`-prime, then `j` is `S`-prime. -/
theorem isSPrime_of_quotient_isWeaklySPrime {S : Set L} (hS : IsMulClosed S) {i j : L}
    (hij : i ≤ j) (hj : IsWeaklySPrime (quotientImageSet i S) (⟨j, hij⟩ : Quotient i))
    (hi : IsSPrime S i) : IsSPrime S j := by
  rw [isWeaklySPrime_iff] at hj; rw [isSPrime_iff] at hi ⊢
  obtain ⟨hj_prop, hdisj_q, sbar, hsbar, hmul_j⟩ := hj
  obtain ⟨s₁, hs₁, rfl⟩ := mem_quotientImageSet_iff.mp hsbar; obtain ⟨_, _, s₂, hs₂, hmul_i⟩ := hi
  refine ⟨isProper_iff.mp (isProper_quotient_iff.mp (isProper_iff.mpr hj_prop)),
    (forall_not_le_quotientImageSet_iff hij).mp hdisj_q, s₁ * s₂, hS.mul_mem hs₁ hs₂,
    fun a b hab ↦ ?_⟩
  by_cases habi : a * b ≤ i
  · exact (hmul_i a b habi).imp (fun ha ↦ (mul_le_mul_left (mul_le_right s₁ s₂) a).trans
      (ha.trans hij)) (fun hb ↦ (mul_le_mul_left (mul_le_right s₁ s₂) b).trans (hb.trans hij))
  · exact quotient_mul_not_le_case hij hmul_j hab habi

/-- If `i ≤ j`, `⟨j, hij⟩` is weakly `quotientImageSet i S`-prime in `Quotient i`, and `i` is
weakly `S`-prime, then `j` is weakly `S`-prime. -/
theorem isWeaklySPrime_of_quotient_isWeaklySPrime {S : Set L} (hS : IsMulClosed S) {i j : L}
    (hij : i ≤ j) (hj : IsWeaklySPrime (quotientImageSet i S) (⟨j, hij⟩ : Quotient i))
    (hi : IsWeaklySPrime S i) : IsWeaklySPrime S j := by
  rw [isWeaklySPrime_iff] at hj hi ⊢
  obtain ⟨hj_prop, hdisj_q, sbar, hsbar, hmul_j⟩ := hj
  obtain ⟨s₁, hs₁, rfl⟩ := mem_quotientImageSet_iff.mp hsbar; obtain ⟨_, _, s₂, hs₂, hmul_i⟩ := hi
  refine ⟨isProper_iff.mp (isProper_quotient_iff.mp (isProper_iff.mpr hj_prop)),
    (forall_not_le_quotientImageSet_iff hij).mp hdisj_q, s₁ * s₂, hS.mul_mem hs₁ hs₂,
    fun a b hab0 hab ↦ ?_⟩
  by_cases habi : a * b ≤ i
  · exact (hmul_i a b hab0 habi).imp (fun ha ↦ (mul_le_mul_left (mul_le_right s₁ s₂) a).trans
      (ha.trans hij)) (fun hb ↦ (mul_le_mul_left (mul_le_right s₁ s₂) b).trans (hb.trans hij))
  · exact quotient_mul_not_le_case hij hmul_j hab habi

end QuotientWeaklySPrime

/-! ### Binary and Finite Direct Products -/

private lemma not_isWeaklySPrime_prod_span_int {m n : ℤ} (hm : m ≠ 0)
    (hm1 : 1 < m) (hn1 : 1 < n) :
    ¬ IsWeaklySPrime (({(1 : Ideal ℤ)} : Set (Ideal ℤ)) ×ˢ {(1 : Ideal ℤ)})
      (Ideal.span {m}, Ideal.span {n}) := by
  rw [isWeaklySPrime_iff]; rintro ⟨_, _, ⟨_, _⟩, ⟨rfl, rfl⟩, hmul⟩
  have hne : ((Ideal.span {m}, (1 : Ideal ℤ)) * ((1 : Ideal ℤ), Ideal.span {n})) ≠ ⊥ := fun hbot ↦
    hm (Ideal.span_singleton_eq_bot.mp (by simpa using congrArg Prod.fst hbot))
  have hnot_one : ∀ r : ℤ, 1 < r → ¬ (1 : Ideal ℤ) ≤ Ideal.span {r} := fun r hr hle ↦ by
    obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp (hle (by simp : (1 : ℤ) ∈ (1 : Ideal ℤ)))
    have hk_ne : k ≠ 0 := by rintro rfl; omega
    rcases lt_or_gt_of_ne hk_ne with hlt | hgt <;> nlinarith
  rcases hmul _ _ hne (by simp) with h1 | h2
  · exact hnot_one n hn1 (by simpa using h1.2)
  · exact hnot_one m hm1 (by simpa using h2.1)

/-- In `Ideal ℤ × Ideal ℤ`, `(9ℤ, 4ℤ)` is not weakly `({(1)} ×ˢ {(1)})`-prime. -/
theorem not_isWeaklySPrime_prod_nine_four_int :
    ¬ IsWeaklySPrime (({(1 : Ideal ℤ)} : Set (Ideal ℤ)) ×ˢ {(1 : Ideal ℤ)})
      (Ideal.span {(9 : ℤ)}, Ideal.span {(4 : ℤ)}) :=
  not_isWeaklySPrime_prod_span_int (by decide) (by decide) (by decide)

/-- In `Ideal ℤ`, `(9ℤ)` is not weakly prime (`(3ℤ) * (3ℤ) = (9ℤ) ≠ ⊥` while `3 ∉ 9ℤ`),
refuting the claim in the source Remark that `9ℤ` is weakly `{ℤ}`-prime. -/
theorem not_isWeaklyPrime_span_nine_int : ¬ IsWeaklyPrime (Ideal.span {(9 : ℤ)}) := by
  rw [isWeaklyPrime_iff]; rintro ⟨_, hmul⟩
  have h33 : Ideal.span {(3 : ℤ)} * Ideal.span {3} = Ideal.span {9} := by
    rw [Ideal.span_singleton_mul_span_singleton]; norm_num
  have hne : Ideal.span {(3 : ℤ)} * Ideal.span {3} ≠ ⊥ := by
    rw [h33]; exact fun hbot ↦ absurd (Ideal.span_singleton_eq_bot.mp hbot) (by norm_num)
  obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp
    ((Ideal.span_singleton_le_iff_mem _).mp ((hmul _ _ hne h33.le).elim id id))
  omega

private lemma isWeaklySPrime_span_int_of {q : ℤ} (hq : 1 < q)
    (hprime : ∀ x y : ℤ, q ∣ x * y → q ∣ x ∨ q ∣ y) :
    IsWeaklySPrime ({(1 : Ideal ℤ)} : Set (Ideal ℤ)) (Ideal.span {q}) := by
  rw [isWeaklySPrime_singleton_one_iff]
  refine IsPrime.isWeaklyPrime (isPrime_ideal_iff.mpr (Ideal.isPrime_iff.mpr ⟨fun htop ↦ ?_, ?_⟩))
  · obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp (htop ▸ Submodule.mem_top : (1 : ℤ) ∈ _)
    rcases le_or_gt k 0 with hk0 | hk1 <;> nlinarith
  · intro x y hxy; simp only [Ideal.mem_span_singleton] at hxy ⊢; exact hprime x y hxy

/-- In `Ideal ℤ`, `(3ℤ)` is weakly `{(1)}`-prime. -/
theorem isWeaklySPrime_span_three_int :
    IsWeaklySPrime ({(1 : Ideal ℤ)} : Set (Ideal ℤ)) (Ideal.span {(3 : ℤ)}) :=
  isWeaklySPrime_span_int_of (by decide) fun x y ⟨m, hm⟩ ↦ by
    by_cases hx : (3 : ℤ) ∣ x
    · exact Or.inl hx
    · have hcop : IsCoprime (3 : ℤ) x :=
        if hrem : x % 3 = 1 then ⟨-(x / 3), 1, by omega⟩ else ⟨(x + 1) / 3, -1, by omega⟩
      exact Or.inr (hcop.dvd_of_dvd_mul_left ⟨m, hm⟩)

/-- In `Ideal ℤ`, `(2ℤ)` is weakly `{(1)}`-prime. -/
theorem isWeaklySPrime_span_two_int :
    IsWeaklySPrime ({(1 : Ideal ℤ)} : Set (Ideal ℤ)) (Ideal.span {(2 : ℤ)}) :=
  isWeaklySPrime_span_int_of (by decide) fun x y ⟨m, hm⟩ ↦ by
    by_cases hx : (2 : ℤ) ∣ x
    · exact Or.inl hx
    · have hcop : IsCoprime (2 : ℤ) x := ⟨-(x / 2), 1, by omega⟩
      exact Or.inr (hcop.dvd_of_dvd_mul_left ⟨m, hm⟩)

/-- In `Ideal ℤ × Ideal ℤ`, `(3ℤ, 2ℤ)` is not weakly `({(1)} ×ˢ {(1)})`-prime even though both
factors `(3ℤ)` and `(2ℤ)` are weakly `{(1)}`-prime. -/
theorem not_isWeaklySPrime_prod_three_two_int :
    ¬ IsWeaklySPrime (({(1 : Ideal ℤ)} : Set (Ideal ℤ)) ×ˢ {(1 : Ideal ℤ)})
      (Ideal.span {(3 : ℤ)}, Ideal.span {(2 : ℤ)}) :=
  not_isWeaklySPrime_prod_span_int (by decide) (by decide) (by decide)

section BinaryDirectProduct

variable {L₁ L₂ : Type*} [CommMonoid L₁] [CompleteLattice L₁] [IsVLattice L₁]
  [CommMonoid L₂] [CompleteLattice L₂] [IsVLattice L₂]

/-- In `L₁ × L₂`, `(p₁, p₂)` is `(S₁ ×ˢ S₂)`-prime iff `p₁` is `S₁`-prime and
`∃ t₂ ∈ S₂, t₂ ≤ p₂`, or `p₂` is `S₂`-prime and `∃ t₁ ∈ S₁, t₁ ≤ p₁`. -/
theorem isSPrime_prod_iff {S₁ : Set L₁} {S₂ : Set L₂} (hS₁ : IsMulClosed S₁)
    (hS₂ : IsMulClosed S₂) {p₁ : L₁} {p₂ : L₂} :
    IsSPrime (S₁ ×ˢ S₂) (p₁, p₂) ↔
      (IsSPrime S₁ p₁ ∧ ∃ t₂ ∈ S₂, t₂ ≤ p₂) ∨ (IsSPrime S₂ p₂ ∧ ∃ t₁ ∈ S₁, t₁ ≤ p₁) := by
  constructor
  · intro hp; rw [isSPrime_iff] at hp; obtain ⟨_, hdisj, ⟨s₁, s₂⟩, ⟨hs₁, hs₂⟩, hmul⟩ := hp
    have hbot : ((1 : L₁), (⊥ : L₂)) * ((⊥ : L₁), (1 : L₂)) ≤ (p₁, p₂) := by
      change (1 * ⊥, ⊥ * 1) ≤ (p₁, p₂); simp
    rcases hmul (1, ⊥) (⊥, 1) hbot with hleft | hright
    · have hs₁_le : s₁ ≤ p₁ := by simpa using hleft.1
      have hdisj₂ : ∀ t₂ ∈ S₂, ¬ t₂ ≤ p₂ := fun t₂ ht₂ ht₂p ↦
        hdisj (s₁, t₂) ⟨hs₁, ht₂⟩ ⟨hs₁_le, ht₂p⟩
      refine Or.inr ⟨isSPrime_iff.mpr ⟨hS₂.isProper_of_forall_not_le hdisj₂, hdisj₂, s₂, hs₂,
        fun c d hcd ↦ (hmul (s₁, c) (1, d) ⟨by simpa using hs₁_le, hcd⟩).imp
          (fun h ↦ h.2) (fun h ↦ h.2)⟩, s₁, hs₁, hs₁_le⟩
    · have hs₂_le : s₂ ≤ p₂ := by simpa using hright.2
      have hdisj₁ : ∀ t₁ ∈ S₁, ¬ t₁ ≤ p₁ := fun t₁ ht₁ ht₁p ↦
        hdisj (t₁, s₂) ⟨ht₁, hs₂⟩ ⟨ht₁p, hs₂_le⟩
      refine Or.inl ⟨isSPrime_iff.mpr ⟨hS₁.isProper_of_forall_not_le hdisj₁, hdisj₁, s₁, hs₁,
        fun a b hab ↦ (hmul (a, s₂) (b, 1) ⟨hab, by simpa using hs₂_le⟩).imp
          (fun h ↦ h.1) (fun h ↦ h.1)⟩, s₂, hs₂, hs₂_le⟩
  · rintro (⟨hp₁, t₂, ht₂, ht₂p⟩ | ⟨hp₂, t₁, ht₁, ht₁p⟩)
    · rw [isSPrime_iff] at hp₁ ⊢; obtain ⟨hp₁_prop, hdisj₁, s₁, hs₁, hmul₁⟩ := hp₁
      refine ⟨lt_top_iff_ne_top.mpr fun htop ↦ hp₁_prop.ne (congrArg Prod.fst htop),
        fun t ht hle ↦ hdisj₁ t.1 ht.1 hle.1, (s₁, t₂), ⟨hs₁, ht₂⟩, fun a b hab ↦
          (hmul₁ a.1 b.1 hab.1).imp (fun ha ↦ ⟨ha, (vMul_le_left t₂ a.2).trans ht₂p⟩)
            (fun hb ↦ ⟨hb, (vMul_le_left t₂ b.2).trans ht₂p⟩)⟩
    · rw [isSPrime_iff] at hp₂ ⊢; obtain ⟨hp₂_prop, hdisj₂, s₂, hs₂, hmul₂⟩ := hp₂
      refine ⟨lt_top_iff_ne_top.mpr fun htop ↦ hp₂_prop.ne (congrArg Prod.snd htop),
        fun t ht hle ↦ hdisj₂ t.2 ht.2 hle.2, (t₁, s₂), ⟨ht₁, hs₂⟩, fun a b hab ↦
          (hmul₂ a.2 b.2 hab.2).imp (fun ha ↦ ⟨(vMul_le_left t₁ a.1).trans ht₁p, ha⟩)
            (fun hb ↦ ⟨(vMul_le_left t₁ b.1).trans ht₁p, hb⟩)⟩

/-- For `p₁ ≠ ⊥` and `p₂ ≠ ⊥` in `L₁ × L₂`, `(p₁, p₂)` is weakly `(S₁ ×ˢ S₂)`-prime iff either
`p₁` is `S₁`-prime and `∃ t₂ ∈ S₂, t₂ ≤ p₂`, or `p₂` is `S₂`-prime and `∃ t₁ ∈ S₁, t₁ ≤ p₁`. -/
theorem isWeaklySPrime_prod_iff {S₁ : Set L₁} {S₂ : Set L₂} (hS₁ : IsMulClosed S₁)
    (hS₂ : IsMulClosed S₂) {p₁ : L₁} {p₂ : L₂} (hp₁ : p₁ ≠ ⊥) (hp₂ : p₂ ≠ ⊥) :
    IsWeaklySPrime (S₁ ×ˢ S₂) (p₁, p₂) ↔
      (IsSPrime S₁ p₁ ∧ ∃ t₂ ∈ S₂, t₂ ≤ p₂) ∨ (IsSPrime S₂ p₂ ∧ ∃ t₁ ∈ S₁, t₁ ≤ p₁) := by
  refine ⟨fun hp ↦ ?_, fun h ↦ ((isSPrime_prod_iff hS₁ hS₂).mpr h).isWeaklySPrime⟩
  rw [isWeaklySPrime_iff] at hp; obtain ⟨_, hdisj, ⟨s₁, s₂⟩, ⟨hs₁, hs₂⟩, hmul⟩ := hp
  have hp_ne : ((p₁, (1 : L₂)) * ((1 : L₁), p₂)) ≠ ⊥ :=
    fun hbot ↦ hp₁ (by simpa using congrArg Prod.fst hbot)
  rcases hmul (p₁, 1) (1, p₂) hp_ne (by simp) with hleft | hright
  · have hs₂_le : s₂ ≤ p₂ := by simpa using hleft.2
    have hdisj₁ : ∀ t₁ ∈ S₁, ¬ t₁ ≤ p₁ := fun t₁ ht₁ ht₁p ↦
      hdisj (t₁, s₂) ⟨ht₁, hs₂⟩ ⟨ht₁p, hs₂_le⟩
    refine Or.inl ⟨isSPrime_iff.mpr ⟨hS₁.isProper_of_forall_not_le hdisj₁, hdisj₁, s₁, hs₁,
      fun a b hab ↦ ?_⟩, s₂, hs₂, hs₂_le⟩
    have hne : ((a, p₂) * (b, (1 : L₂))) ≠ ⊥ :=
      fun hbot ↦ hp₂ (by simpa using congrArg Prod.snd hbot)
    exact (hmul (a, p₂) (b, 1) hne ⟨hab, by simp⟩).imp (fun h ↦ h.1) (fun h ↦ h.1)
  · have hs₁_le : s₁ ≤ p₁ := by simpa using hright.1
    have hdisj₂ : ∀ t₂ ∈ S₂, ¬ t₂ ≤ p₂ := fun t₂ ht₂ ht₂p ↦
      hdisj (s₁, t₂) ⟨hs₁, ht₂⟩ ⟨hs₁_le, ht₂p⟩
    refine Or.inr ⟨isSPrime_iff.mpr ⟨hS₂.isProper_of_forall_not_le hdisj₂, hdisj₂, s₂, hs₂,
      fun c d hcd ↦ ?_⟩, s₁, hs₁, hs₁_le⟩
    have hne : ((p₁, c) * ((1 : L₁), d)) ≠ ⊥ :=
      fun hbot ↦ hp₁ (by simpa using congrArg Prod.fst hbot)
    exact (hmul (p₁, c) (1, d) hne ⟨by simp, hcd⟩).imp (fun h ↦ h.2) (fun h ↦ h.2)

/-- For `p₁ ≠ ⊥` and `p₂ ≠ ⊥` in `L₁ × L₂`, `(p₁, p₂)` is weakly `(S₁ ×ˢ S₂)`-prime iff it is
`(S₁ ×ˢ S₂)`-prime. -/
theorem isWeaklySPrime_prod_iff_isSPrime {S₁ : Set L₁} {S₂ : Set L₂} (hS₁ : IsMulClosed S₁)
    (hS₂ : IsMulClosed S₂) {p₁ : L₁} {p₂ : L₂} (hp₁ : p₁ ≠ ⊥) (hp₂ : p₂ ≠ ⊥) :
    IsWeaklySPrime (S₁ ×ˢ S₂) (p₁, p₂) ↔ IsSPrime (S₁ ×ˢ S₂) (p₁, p₂) :=
  (isWeaklySPrime_prod_iff hS₁ hS₂ hp₁ hp₂).trans (isSPrime_prod_iff hS₁ hS₂).symm

/-- Three-way equivalence (`List.TFAE`) for `(p₁, p₂)` with `p₁ ≠ ⊥` and `p₂ ≠ ⊥` in `L₁ × L₂`. -/
theorem isWeaklySPrime_prod_tfae {S₁ : Set L₁} {S₂ : Set L₂} (hS₁ : IsMulClosed S₁)
    (hS₂ : IsMulClosed S₂) {p₁ : L₁} {p₂ : L₂} (hp₁ : p₁ ≠ ⊥) (hp₂ : p₂ ≠ ⊥) :
    List.TFAE
      [IsWeaklySPrime (S₁ ×ˢ S₂) (p₁, p₂),
       (IsSPrime S₁ p₁ ∧ ∃ t₂ ∈ S₂, t₂ ≤ p₂) ∨ (IsSPrime S₂ p₂ ∧ ∃ t₁ ∈ S₁, t₁ ≤ p₁),
       IsSPrime (S₁ ×ˢ S₂) (p₁, p₂)] := by
  tfae_have 1 ↔ 2 := isWeaklySPrime_prod_iff hS₁ hS₂ hp₁ hp₂
  tfae_have 3 ↔ 2 := isSPrime_prod_iff hS₁ hS₂
  tfae_finish

end BinaryDirectProduct

/-- Sharp repair for Corollary 4.30: over `ι` with `2 ≤ Fintype.card ι`, `p ≠ ⊥` in `∀ i, L i`
is weakly `(Set.univ.pi S)`-prime iff some `p j` is `(S j)`-prime and every `i ≠ j` admits
`t ∈ S i` with `t ≤ p i`. -/
theorem isWeaklySPrime_pi_iff {ι : Type*} [Fintype ι] (hcard : 2 ≤ Fintype.card ι)
    {L : ι → Type*} [∀ i, CommMonoid (L i)] [∀ i, CompleteLattice (L i)] [∀ i, IsVLattice (L i)]
    {S : ∀ i, Set (L i)} (hS : ∀ i, IsMulClosed (S i)) {p : ∀ i, L i} (hp : p ≠ ⊥) :
    IsWeaklySPrime (Set.univ.pi S) p ↔
      ∃ j : ι, IsSPrime (S j) (p j) ∧ ∀ i : ι, i ≠ j → ∃ t ∈ S i, t ≤ p i := by
  classical
  constructor
  · intro hw; rw [isWeaklySPrime_iff] at hw; obtain ⟨_, hdisj, s, hs, hmul⟩ := hw
    have hex_j : ∃ j : ι, ∀ t ∈ S j, ¬ t ≤ p j := by
      by_contra hall; push Not at hall; choose t ht htp using hall
      exact hdisj t (fun i _ ↦ ht i) htp
    obtain ⟨j, hj_disj⟩ := hex_j
    have hall_other : ∀ i : ι, i ≠ j → ∃ t ∈ S i, t ≤ p i := fun i hij ↦ by
      let u := Function.update (1 : ∀ k, L k) j (p j); let v := Function.update p j 1
      have huv : u * v = p := funext fun k ↦ by
        change u k * v k = p k; by_cases hkj : k = j <;> [subst hkj; skip] <;> simp [u, v, *]
      rcases hmul u v (huv ▸ hp) huv.le with hsu | hsv
      · exact ⟨s i, hs i (Set.mem_univ i), by simpa [u, hij] using hsu i⟩
      · exact absurd (by simpa [v] using hsv j) (hj_disj (s j) (hs j (Set.mem_univ j)))
    obtain ⟨i₀, hi₀j⟩ := Fintype.exists_ne_of_one_lt_card (Nat.one_lt_two.trans_le hcard) j
    obtain ⟨t₀, ht₀, ht₀p⟩ := hall_other i₀ hi₀j
    refine ⟨j, isSPrime_iff.mpr ⟨(hS j).isProper_of_forall_not_le hj_disj, hj_disj,
      s j, hs j (Set.mem_univ j), fun c d hcd ↦ ?_⟩, hall_other⟩
    let a := Function.update (Function.update (⊥ : ∀ k, L k) i₀ t₀) j c
    let b := Function.update (Function.update (⊥ : ∀ k, L k) i₀ 1) j d
    have hab_ne : a * b ≠ ⊥ := fun hbot ↦ (hS i₀).ne_bot ht₀ <|
      (show a i₀ * b i₀ = t₀ by simp [a, b, hi₀j]).symm.trans (congrFun hbot i₀)
    have hab_le : a * b ≤ p := fun k ↦ by
      change a k * b k ≤ p k
      by_cases hkj : k = j
      · subst hkj; simpa [a, b] using hcd
      · by_cases hki₀ : k = i₀
        · subst hki₀; simpa [a, b, hi₀j] using ht₀p
        · simp [a, b, hkj, hki₀]
    exact (hmul a b hab_ne hab_le).imp (fun hsa ↦ by simpa [a] using hsa j)
      (fun hsb ↦ by simpa [b] using hsb j)
  · rintro ⟨j, hpj, hall_other⟩
    rw [isSPrime_iff] at hpj; obtain ⟨hpj_prop, hj_disj, sj, hsj, hmul_j⟩ := hpj
    choose t ht htp using fun i : {k : ι // k ≠ j} ↦ hall_other i.1 i.2
    let s : ∀ i, L i := fun i ↦ if h : i = j then h ▸ sj else t ⟨i, h⟩
    have hs_mem : s ∈ Set.univ.pi S := fun i _ ↦ by
      by_cases hij : i = j
      · subst hij; simpa [s] using hsj
      · simpa [s, hij] using ht ⟨i, hij⟩
    have hmul_coord : ∀ x : ∀ i, L i, sj * x j ≤ p j → s * x ≤ p := fun x hx i ↦ by
      change s i * x i ≤ p i
      by_cases hij : i = j
      · subst hij; simpa [s] using hx
      · simpa [s, hij] using (vMul_le_left (t ⟨i, hij⟩) (x i)).trans (htp ⟨i, hij⟩)
    rw [isWeaklySPrime_iff]
    refine ⟨lt_top_iff_ne_top.mpr fun htop ↦ hpj_prop.ne (congrFun htop j),
      fun u hu hle ↦ hj_disj (u j) (hu j (Set.mem_univ j)) (hle j), s, hs_mem,
      fun a b _ hab ↦ (hmul_j (a j) (b j) (hab j)).imp (hmul_coord a) (hmul_coord b)⟩

/-! ### Shared Counterexample Algebra `SBranchRing` and `C4.30` Erratum Counterexamples -/

/-- The subring of `TrivSqZeroExt (ZMod 2) (ZMod 2) × Polynomial (ZMod 2) × Polynomial (ZMod 2)`
of triples `(u, f, g)` with `u.fst = f.eval 0` and `u.fst = g.eval 0`, modeling
`𝔽₂[x, y, z] / (x ^ 2, x * y, x * z, y * z)`. -/
def SBranchRing :
    Subring (TrivSqZeroExt (ZMod 2) (ZMod 2) × Polynomial (ZMod 2) × Polynomial (ZMod 2)) where
  carrier := {t | t.1.fst = t.2.1.eval 0 ∧ t.1.fst = t.2.2.eval 0}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Prod.fst_mul, Prod.snd_mul, TrivSqZeroExt.fst_mul,
      Polynomial.eval_mul] at ha hb ⊢; exact ⟨by rw [ha.1, hb.1], by rw [ha.2, hb.2]⟩
  one_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, TrivSqZeroExt.fst_add,
      Polynomial.eval_add] at ha hb ⊢; exact ⟨by rw [ha.1, hb.1], by rw [ha.2, hb.2]⟩
  zero_mem' := by simp
  neg_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq, Prod.fst_neg, Prod.snd_neg, TrivSqZeroExt.fst_neg,
      Polynomial.eval_neg] at ha ⊢; exact ⟨by rw [ha.1], by rw [ha.2]⟩

@[simp, grind =]
lemma mem_sBranchRing_iff
    {t : TrivSqZeroExt (ZMod 2) (ZMod 2) × Polynomial (ZMod 2) × Polynomial (ZMod 2)} :
    t ∈ SBranchRing ↔ t.1.fst = t.2.1.eval 0 ∧ t.1.fst = t.2.2.eval 0 := Iff.rfl

/-- The nilpotent generator `x` in `SBranchRing`, represented by `((0, 1), 0, 0)`. -/
noncomputable def sBranchX : SBranchRing := ⟨(TrivSqZeroExt.inr (1 : ZMod 2), 0, 0), by simp⟩

@[simp, grind =]
lemma val_sBranchX :
    sBranchX.1 = (TrivSqZeroExt.inr (1 : ZMod 2), (0 : Polynomial (ZMod 2)), 0) := by rfl

/-- The branch generator `y` in `SBranchRing`, represented by `((0, 0), X, 0)`. -/
noncomputable def sBranchY : SBranchRing := ⟨(0, Polynomial.X, 0), by simp⟩

@[simp, grind =]
lemma val_sBranchY :
    sBranchY.1 = ((0 : TrivSqZeroExt (ZMod 2) (ZMod 2)), Polynomial.X, 0) := by rfl

/-- The branch generator `z` in `SBranchRing`, represented by `((0, 0), 0, X)`. -/
noncomputable def sBranchZ : SBranchRing := ⟨(0, 0, Polynomial.X), by simp⟩

@[simp, grind =]
lemma val_sBranchZ :
    sBranchZ.1 =
      ((0 : TrivSqZeroExt (ZMod 2) (ZMod 2)), (0 : Polynomial (ZMod 2)), Polynomial.X) := by rfl

/-- The principal ideal `(x)` of `SBranchRing`. -/
noncomputable def sBranchIdeal : Ideal SBranchRing := Ideal.span {sBranchX}

lemma sBranchIdeal_def : sBranchIdeal = Ideal.span {sBranchX} := by rfl

private lemma zmod2_eq_zero_or_one : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide

private lemma sBranchX_mul_eq_zero_or_self (a : SBranchRing) :
    sBranchX * a = 0 ∨ sBranchX * a = sBranchX := by
  rcases zmod2_eq_zero_or_one a.1.1.fst with h0 | h1
  · left; refine Subtype.ext (Prod.ext (TrivSqZeroExt.ext (by simp) ?_)
      (Prod.ext (by simp) (by simp)))
    simp [TrivSqZeroExt.snd_mul, smul_eq_mul, h0]
  · right; refine Subtype.ext (Prod.ext (TrivSqZeroExt.ext (by simp) ?_)
      (Prod.ext (by simp) (by simp)))
    simp [TrivSqZeroExt.snd_mul, smul_eq_mul, h1]

/-- The ideal `sBranchIdeal` consists precisely of `0` and `sBranchX`. -/
@[simp, grind =]
theorem mem_sBranchIdeal_iff {u : SBranchRing} : u ∈ sBranchIdeal ↔ u = 0 ∨ u = sBranchX := by
  constructor
  · intro hu; rw [sBranchIdeal_def, Ideal.mem_span_singleton] at hu
    obtain ⟨a, rfl⟩ := hu; exact sBranchX_mul_eq_zero_or_self a
  · rintro (rfl | rfl)
    · exact sBranchIdeal.zero_mem
    · rw [sBranchIdeal_def]; exact Ideal.subset_span rfl

/-- The generator `sBranchX` is nonzero in `SBranchRing`. -/
theorem sBranchX_ne_zero : sBranchX ≠ 0 := fun h ↦
  absurd (congrArg (fun t : SBranchRing ↦ t.1.1.snd) h) (by change (1 : ZMod 2) ≠ 0; decide)

/-- The ideal `sBranchIdeal` is nonzero in `Ideal SBranchRing`. -/
theorem sBranchIdeal_ne_bot : sBranchIdeal ≠ ⊥ := fun hbot ↦
  sBranchX_ne_zero ((Submodule.mem_bot SBranchRing).mp
    (hbot ▸ mem_sBranchIdeal_iff.mpr (Or.inr rfl)))

/-- `sBranchY * sBranchZ = 0` in `SBranchRing`. -/
@[simp, grind =]
theorem sBranchY_mul_sBranchZ : sBranchY * sBranchZ = 0 :=
  Subtype.ext (Prod.ext (TrivSqZeroExt.ext (by simp) (by simp)) (Prod.ext (by simp) (by simp)))

/-- `sBranchY` does not belong to `sBranchIdeal`. -/
theorem sBranchY_not_mem_sBranchIdeal : sBranchY ∉ sBranchIdeal := by
  rw [mem_sBranchIdeal_iff]; rintro (h | h) <;>
    exact Polynomial.X_ne_zero (R := ZMod 2)
      (by simpa using congrArg (fun t : SBranchRing ↦ t.1.2.1) h)

/-- No natural power of `sBranchZ` belongs to `sBranchIdeal`. -/
theorem sBranchZ_pow_not_mem_sBranchIdeal (n : ℕ) : sBranchZ ^ n ∉ sBranchIdeal := by
  have : NoZeroDivisors (ZMod 2) := ⟨by decide⟩
  have hpow : ∀ m : ℕ, (Polynomial.X : Polynomial (ZMod 2)) ^ m ≠ 0 := Nat.rec (by simp)
    fun m ih ↦ by rw [pow_succ]; exact mul_ne_zero ih Polynomial.X_ne_zero
  rw [mem_sBranchIdeal_iff]
  rcases n with _ | k
  · rintro (h | h) <;>
      exact absurd (by simpa using congrArg (fun t : SBranchRing ↦ t.1.1.fst) h)
        (by decide : (1 : ZMod 2) ≠ 0)
  · rintro (h | h) <;>
      exact hpow (k + 1) (by simpa using congrArg (fun t : SBranchRing ↦ t.1.2.2) h)

private lemma sBranchRing_eq_mem_sBranchIdeal_of_fst_zero_of_poly_zero {a : SBranchRing}
    (hfst : a.1.1.fst = 0) (hf : a.1.2.1 = 0) (hg : a.1.2.2 = 0) : a ∈ sBranchIdeal := by
  rw [mem_sBranchIdeal_iff]
  rcases zmod2_eq_zero_or_one a.1.1.snd with hsnd | hsnd
  · left; exact Subtype.ext (Prod.ext (TrivSqZeroExt.ext hfst hsnd) (Prod.ext hf hg))
  · right; exact Subtype.ext (Prod.ext (TrivSqZeroExt.ext hfst hsnd) (Prod.ext hf hg))

private lemma sBranchIdeal_elem_weaklyPrime {a b : SBranchRing} (hab0 : a * b ≠ 0)
    (hab : a * b ∈ sBranchIdeal) : a ∈ sBranchIdeal ∨ b ∈ sBranchIdeal := by
  have : NoZeroDivisors (ZMod 2) := ⟨by decide⟩
  have habx : a * b = sBranchX := (mem_sBranchIdeal_iff.mp hab).resolve_left hab0
  have hfst : a.1.1.fst * b.1.1.fst = 0 := by
    simpa using congrArg (fun t : SBranchRing ↦ t.1.1.fst) habx
  have hsnd : a.1.1.fst * b.1.1.snd + a.1.1.snd * b.1.1.fst = 1 := by
    simpa [TrivSqZeroExt.snd_mul, op_smul_eq_smul, smul_eq_mul] using
      congrArg (fun t : SBranchRing ↦ t.1.1.snd) habx
  have hf : a.1.2.1 * b.1.2.1 = 0 := by simpa using congrArg (fun t : SBranchRing ↦ t.1.2.1) habx
  have hg : a.1.2.2 * b.1.2.2 = 0 := by simpa using congrArg (fun t : SBranchRing ↦ t.1.2.2) habx
  have hside : ∀ u v : SBranchRing, u.1.1.fst = 0 → v.1.1.fst = 1 →
      u.1.2.1 * v.1.2.1 = 0 → u.1.2.2 * v.1.2.2 = 0 → u ∈ sBranchIdeal := by
    intro u v hu0 hv1 huf hug
    have hvf : v.1.2.1 ≠ 0 := fun h0 ↦
      absurd (by simpa [hv1, h0] using v.2.1) (by decide : (1 : ZMod 2) ≠ 0)
    have hvg : v.1.2.2 ≠ 0 := fun h0 ↦
      absurd (by simpa [hv1, h0] using v.2.2) (by decide : (1 : ZMod 2) ≠ 0)
    exact sBranchRing_eq_mem_sBranchIdeal_of_fst_zero_of_poly_zero hu0
      ((mul_eq_zero.mp huf).resolve_right hvf) ((mul_eq_zero.mp hug).resolve_right hvg)
  rcases zmod2_eq_zero_or_one a.1.1.fst with ha0 | ha1 <;>
    rcases zmod2_eq_zero_or_one b.1.1.fst with hb0 | hb1
  · simp [ha0, hb0] at hsnd
  · exact Or.inl (hside a b ha0 hb1 hf hg)
  · exact Or.inr (hside b a hb0 ha1 (by rwa [mul_comm]) (by rwa [mul_comm]))
  · rw [ha1, hb1, mul_one] at hfst; exact absurd hfst (by decide)

private lemma isWeaklyPrime_ideal_of_elem {R : Type*} [CommRing R] {P : Ideal R}
    (hP_top : P ≠ ⊤) (helem : ∀ a b : R, a * b ≠ 0 → a * b ∈ P → a ∈ P ∨ b ∈ P) :
    IsWeaklyPrime P := by
  rw [isWeaklyPrime_iff, ← isProper_iff, isProper_ideal_iff]
  refine ⟨hP_top, fun I J hIJ_ne hIJ_le ↦ ?_⟩; by_contra hnot
  rw [not_or, IsConcreteLE.not_le_iff_exists, IsConcreteLE.not_le_iff_exists] at hnot
  obtain ⟨⟨a₀, ha₀I, ha₀P⟩, ⟨b₀, hb₀J, hb₀P⟩⟩ := hnot
  have hzero : ∀ a ∈ I, a ∉ P → ∀ y ∈ J, a * y = 0 := fun a haI haP y hyJ ↦ by
    have hab₀ : a * b₀ = 0 := by
      by_contra hne; exact (helem a b₀ hne (hIJ_le (Ideal.mul_mem_mul haI hb₀J))).elim haP hb₀P
    by_contra hay
    have hyP : y ∈ P := (helem a y hay (hIJ_le (Ideal.mul_mem_mul haI hyJ))).resolve_left haP
    have hadd_0 : a * (y + b₀) = 0 := by
      by_contra hne; exact (helem a (y + b₀) hne
        (hIJ_le (Ideal.mul_mem_mul haI (J.add_mem hyJ hb₀J)))).elim haP
          fun hmem ↦ hb₀P ((P.add_mem_iff_right hyP).mp hmem)
    rw [mul_add, hab₀, add_zero] at hadd_0; exact hay hadd_0
  refine hIJ_ne (le_bot_iff.mp (Ideal.mul_le.mpr fun x hxI y hyJ ↦ (Submodule.mem_bot R).mpr ?_))
  by_cases hxP : x ∈ P
  · have h1 : (x + a₀) * y = 0 := hzero (x + a₀) (I.add_mem hxI ha₀I)
      (fun hmem ↦ ha₀P ((P.add_mem_iff_right hxP).mp hmem)) y hyJ
    rwa [add_mul, hzero a₀ ha₀I ha₀P y hyJ, add_zero] at h1
  · exact hzero x hxI hxP y hyJ

/-- The ideal `sBranchIdeal` is weakly prime in `Ideal SBranchRing`. -/
theorem isWeaklyPrime_sBranchIdeal : IsWeaklyPrime sBranchIdeal :=
  isWeaklyPrime_ideal_of_elem (fun htop ↦ by
    rcases mem_sBranchIdeal_iff.mp (htop ▸ Submodule.mem_top : (1 : SBranchRing) ∈ sBranchIdeal)
      with h | h <;> exact absurd (by simpa using congrArg (fun t : SBranchRing ↦ t.1.1.fst) h)
        (by decide : (1 : ZMod 2) ≠ 0))
    fun _ _ ↦ sBranchIdeal_elem_weaklyPrime

/-- The ideal `sBranchIdeal` is weakly `{(1)}`-prime in `Ideal SBranchRing`. -/
theorem isWeaklySPrime_sBranchIdeal :
    IsWeaklySPrime ({(1 : Ideal SBranchRing)} : Set (Ideal SBranchRing)) sBranchIdeal :=
  isWeaklySPrime_singleton_one_iff.mpr isWeaklyPrime_sBranchIdeal

/-- The ideal `sBranchIdeal` is weakly primary in `Ideal SBranchRing`. -/
theorem isWeaklyPrimary_sBranchIdeal : IsWeaklyPrimary sBranchIdeal :=
  isWeaklyPrime_sBranchIdeal.isWeaklyPrimary

/-- The ideal `sBranchIdeal` is weakly `{(1)}`-primary in `Ideal SBranchRing`. -/
theorem isWeaklySPrimary_sBranchIdeal :
    IsWeaklySPrimary ({(1 : Ideal SBranchRing)} : Set (Ideal SBranchRing)) sBranchIdeal :=
  isWeaklySPrimary_singleton_one_iff.mpr isWeaklyPrimary_sBranchIdeal

/-- The ideal `sBranchIdeal` is not primary (`sBranchY * sBranchZ = 0 ∈ sBranchIdeal`, while
`sBranchY ∉ sBranchIdeal` and `∀ n, sBranchZ ^ n ∉ sBranchIdeal`). -/
theorem not_isPrimary_sBranchIdeal : ¬ IsPrimary sBranchIdeal := by
  rw [isPrimary_ideal_iff, Ideal.isPrimary_iff]; rintro ⟨_, hprim⟩
  rcases hprim (sBranchY_mul_sBranchZ ▸ sBranchIdeal.zero_mem) with hy | hz
  · exact sBranchY_not_mem_sBranchIdeal hy
  · obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hz; exact sBranchZ_pow_not_mem_sBranchIdeal n hn

/-- The ideal `sBranchIdeal` is not prime in `Ideal SBranchRing`. -/
theorem not_isPrime_sBranchIdeal : ¬ IsPrime sBranchIdeal :=
  fun hp ↦ not_isPrimary_sBranchIdeal hp.isPrimary

/-- The ideal `sBranchIdeal` is not `{(1)}`-prime in `Ideal SBranchRing`. -/
theorem not_isSPrime_singleton_one_sBranchIdeal :
    ¬ IsSPrime ({(1 : Ideal SBranchRing)} : Set (Ideal SBranchRing)) sBranchIdeal :=
  fun h ↦ not_isPrime_sBranchIdeal (isSPrime_singleton_one_iff.mp h)

/-- The ideal `sBranchIdeal` is not `{(1)}`-primary in `Ideal SBranchRing`. -/
theorem not_isSPrimary_singleton_one_sBranchIdeal :
    ¬ IsSPrimary ({(1 : Ideal SBranchRing)} : Set (Ideal SBranchRing)) sBranchIdeal :=
  fun h ↦ not_isPrimary_sBranchIdeal (isSPrimary_singleton_one_iff.mp h)

/-- `Ideal SBranchRing` is nontrivial since `sBranchIdeal ≠ ⊥`. -/
theorem nontrivial_ideal_sBranchRing : Nontrivial (Ideal SBranchRing) :=
  ⟨⟨sBranchIdeal, ⊥, sBranchIdeal_ne_bot⟩⟩

/-- `{1}` is multiplicatively closed in `Ideal SBranchRing`. -/
theorem isMulClosed_singleton_one_sBranchRing :
    IsMulClosed ({(1 : Ideal SBranchRing)} : Set (Ideal SBranchRing)) :=
  have := nontrivial_ideal_sBranchRing; isMulClosed_singleton_one'

/-- Counterexample refuting Corollary 4.30 when `p = ⊥`: in `Fin 2 → Ideal ℤ` with `S _ = {(1)}`,
`p = ⊥` is weakly `(Set.univ.pi S)`-prime yet fails the coordinatewise `S`-prime condition. -/
theorem not_isWeaklySPrime_pi_iff_of_bot :
    let L := fun _ : Fin 2 ↦ Ideal ℤ
    let S : ∀ i : Fin 2, Set (L i) := fun _ ↦ {(1 : Ideal ℤ)}
    let p : ∀ i : Fin 2, L i := ⊥
    (∀ i, IsMulClosed (S i)) ∧ IsWeaklySPrime (Set.univ.pi S) p ∧
      ¬ (∃ j : Fin 2, IsSPrime (S j) (p j) ∧ ∀ i : Fin 2, i ≠ j → ∃ t ∈ S i, t ≤ p i) := by
  intro L S p
  have : Nontrivial (Ideal ℤ) := ⟨⟨⊥, ⊤, bot_ne_top⟩⟩
  have hS : ∀ i : Fin 2, IsMulClosed (S i) := fun _ ↦ isMulClosed_singleton_one'
  refine ⟨hS, isWeaklySPrime_bot (IsMulClosed.pi hS), ?_⟩
  rintro ⟨j, _, hall⟩; let i : Fin 2 := if j = 0 then 1 else 0
  obtain ⟨t, ht, htle⟩ := hall i (by fin_cases j <;> decide)
  rw [Set.mem_singleton_iff.mp ht, Ideal.one_eq_top] at htle
  exact top_ne_bot (le_bot_iff.mp htle)

/-- Counterexample refuting Corollary 4.30 when `Fintype.card ι = 1` and `p ≠ ⊥`: in
`Fin 1 → Ideal SBranchRing` with `S _ = {(1)}` and `p _ = sBranchIdeal`, `p` is nonzero and weakly
`(Set.univ.pi S)`-prime yet fails the coordinatewise `S`-prime condition. -/
theorem not_isWeaklySPrime_pi_iff_of_card_one_ne_bot :
    let L := fun _ : Fin 1 ↦ Ideal SBranchRing
    let S : ∀ i : Fin 1, Set (L i) := fun _ ↦ {(1 : Ideal SBranchRing)}
    let p : ∀ i : Fin 1, L i := fun _ ↦ sBranchIdeal
    (∀ i, IsMulClosed (S i)) ∧ p ≠ ⊥ ∧ IsWeaklySPrime (Set.univ.pi S) p ∧
      ¬ (∃ j : Fin 1, IsSPrime (S j) (p j) ∧ ∀ i : Fin 1, i ≠ j → ∃ t ∈ S i, t ≤ p i) := by
  intro L S p
  have hS : ∀ i : Fin 1, IsMulClosed (S i) := fun _ ↦ isMulClosed_singleton_one_sBranchRing
  have hw0 := isWeaklySPrime_sBranchIdeal; rw [isWeaklySPrime_iff] at hw0
  obtain ⟨hw0_prop, hw0_disj, s0, hs0, hw0_mul⟩ := hw0
  refine ⟨hS, fun hbot ↦ sBranchIdeal_ne_bot (congrFun hbot 0), ?_, fun ⟨j, hj, _⟩ ↦
    not_isSPrime_singleton_one_sBranchIdeal hj⟩
  rw [isWeaklySPrime_iff]
  refine ⟨lt_top_iff_ne_top.mpr fun htop ↦ hw0_prop.ne (congrFun htop 0),
    fun t ht hle ↦ hw0_disj (t 0) (ht 0 (Set.mem_univ 0)) (hle 0),
    fun _ ↦ s0, fun _ _ ↦ hs0, fun a b hab0 hab ↦ ?_⟩
  have hab0' : a 0 * b 0 ≠ ⊥ := fun h0 ↦
    hab0 <| funext fun i ↦ by rw [Fin.fin_one_eq_zero i]; exact h0
  exact (hw0_mul (a 0) (b 0) hab0' (hab 0)).imp
    (fun ha i ↦ by rw [Fin.fin_one_eq_zero i]; exact ha)
    (fun hb i ↦ by rw [Fin.fin_one_eq_zero i]; exact hb)

end Papers.arxiv_2606_11932

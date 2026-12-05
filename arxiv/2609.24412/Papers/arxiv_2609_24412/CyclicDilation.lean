module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omkar Baraskar, Prashant Gokhale, Sarvagya
   Jain, Adam Kieżun, "Asymptotic Behavior of Iterated Sets of Remainders", arXiv:2609.24412,
   https://arxiv.org/abs/2609.24412. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.ZMod.Basic

import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import TauCeti.Data.Int.ChineseRemainder
import TauCeti.Data.ZMod.Count
import TauCeti.Data.ZMod.Units

/-!
# The Cyclic Dilation Lemma and Finite-System Chinese Remainder Counting

This module formalizes the Cyclic Dilation Lemma and the finite-system Chinese remainder
counting identities for unions of residue classes modulo `M > 0`, as used in the density
analysis of Pierce-type and Engel-type iterated remainder sets.

## Main declarations

- `Papers.arxiv_2609_24412.dilationUnion`, `Papers.arxiv_2609_24412.dilationUnion_def`,
  `Papers.arxiv_2609_24412.dilationUnion_zero_mod`,
  `Papers.arxiv_2609_24412.dilationUnion_empty`,
  `Papers.arxiv_2609_24412.mem_dilationUnion_iff`,
  `Papers.arxiv_2609_24412.mem_dilationUnion_intCast`,
  `Papers.arxiv_2609_24412.mem_dilationUnion_natCast`,
  `Papers.arxiv_2609_24412.mem_dilationUnion_zero`,
  `Papers.arxiv_2609_24412.mem_dilationUnion_one`:
  the union $U(a) = \bigcup_{i \in I} \{x \in \mathbb{Z}/M\mathbb{Z} : x \equiv a b_i \pmod{m_i}\}$
  and its membership equivalences.
- `Papers.arxiv_2609_24412.card_dilationUnion_unit_mul`,
  `Papers.arxiv_2609_24412.card_dilationUnion_unit`,
  `Papers.arxiv_2609_24412.card_dilationUnion_unit_eq_unit`:
  unit invariance of $|U(a)|$.
- `Papers.arxiv_2609_24412.card_dilationUnion_prime_mul_le`,
  `Papers.arxiv_2609_24412.card_dilationUnion_natCast_mul_le`:
  the prime dilation inequality $|U(\ell c)| \le |U(c)|$ and its iteration to arbitrary natural
  multipliers.
- `Papers.arxiv_2609_24412.cyclic_dilation`, `Papers.arxiv_2609_24412.cyclic_dilation_one`:
  the Cyclic Dilation Lemma $|U(0)| \le |U(a)| \le |U(u)|$ and constant cardinality over units
  $u \in (\mathbb{Z}/M\mathbb{Z})^\times$.
- `Papers.arxiv_2609_24412.exists_forall_mem_modEq_iff_pairwise_gcd`,
  `Papers.arxiv_2609_24412.filter_inter_residueClass_eq_empty`,
  `Papers.arxiv_2609_24412.card_inter_residueClass_eq_of_pairwise`,
  `Papers.arxiv_2609_24412.card_inter_residueClass_eq`,
  `Papers.arxiv_2609_24412.card_inter_residueClass_zero`:
  finite-system Chinese remainder theorem and residue-count formulas over intersections of
  congruence classes modulo divisors of $M$.
- `Papers.arxiv_2609_24412.card_dilationUnion_zero_eq_inclusion_exclusion`,
  `Papers.arxiv_2609_24412.card_dilationUnion_one_eq_inclusion_exclusion`,
  `Papers.arxiv_2609_24412.inclusion_exclusion_zero_le_one`:
  inclusion-exclusion density formulas for $|U(0)| / M$ and $|U(1)| / M$ (featuring the
  compatibility indicator $1_{\mathrm{CRT}}$) and the resulting density inequality.

## Source correspondence

Corresponds to `paper_draft_limit_nonexistence.tex`:
- Section 4:
  `Papers.arxiv_2609_24412.dilationUnion`,
  `Papers.arxiv_2609_24412.card_dilationUnion_unit_eq_unit`,
  `Papers.arxiv_2609_24412.card_dilationUnion_prime_mul_le`,
  `Papers.arxiv_2609_24412.cyclic_dilation`,
  `Papers.arxiv_2609_24412.cyclic_dilation_one`.
- Section 2 (`\label{eq:def-A}`, $1_{\mathrm{CRT}}(B; \sigma)$) and Section 4 inclusion-exclusion
  densities: `Papers.arxiv_2609_24412.exists_forall_mem_modEq_iff_pairwise_gcd`,
  `Papers.arxiv_2609_24412.card_inter_residueClass_eq`,
  `Papers.arxiv_2609_24412.card_dilationUnion_zero_eq_inclusion_exclusion`,
  `Papers.arxiv_2609_24412.card_dilationUnion_one_eq_inclusion_exclusion`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_24412

open Finset

/-! ### Dilation unions and membership equivalences -/

/-- The union of residue classes $\bigcup_{i \in I} \{x \in \mathbb{Z}/M\mathbb{Z} :
x \equiv a b_i \pmod{m_i}\}$, represented on `ZMod M` via canonical least nonnegative
representatives when $M > 0$ (and `∅` when $M = 0$). -/
def dilationUnion {ι : Type*} (M : ℕ) (I : Finset ι) (m : ι → ℕ) (b : ι → ℤ)
    (a : ZMod M) : Finset (ZMod M) :=
  if hM : M = 0 then ∅
  else
    have : NeZero M := ⟨hM⟩
    Finset.univ.filter
      (fun x : ZMod M ↦ ∃ i ∈ I, (x.val : ℤ) ≡ (a.val : ℤ) * b i [ZMOD m i])

/-- Definitional characterization of `dilationUnion` as a filtered `Finset.univ` when `NeZero M`. -/
theorem dilationUnion_def {ι : Type*} (M : ℕ) [NeZero M] (I : Finset ι) (m : ι → ℕ)
    (b : ι → ℤ) (a : ZMod M) :
    dilationUnion M I m b a =
      Finset.univ.filter
        (fun x : ZMod M ↦ ∃ i ∈ I, (x.val : ℤ) ≡ (a.val : ℤ) * b i [ZMOD m i]) := by
  simp [dilationUnion, NeZero.ne M]

/-- When the modulus is `0`, `dilationUnion` is empty. -/
@[simp]
theorem dilationUnion_zero_mod {ι : Type*} (I : Finset ι) (m : ι → ℕ) (b : ι → ℤ)
    (a : ZMod 0) : dilationUnion 0 I m b a = ∅ := by
  simp [dilationUnion]

/-- When the index set is empty, `dilationUnion` is empty. -/
@[simp]
theorem dilationUnion_empty {ι : Type*} (M : ℕ) (m : ι → ℕ) (b : ι → ℤ) (a : ZMod M) :
    dilationUnion M ∅ m b a = ∅ := by
  by_cases hM : M = 0
  · subst hM; exact dilationUnion_zero_mod ∅ m b a
  · have : NeZero M := ⟨hM⟩
    rw [dilationUnion_def]
    simp

/-- Membership in `dilationUnion` for a positive modulus `M`. -/
@[simp, grind =]
theorem mem_dilationUnion_iff {ι : Type*} {M : ℕ} (hM : 0 < M) {I : Finset ι} {m : ι → ℕ}
    {b : ι → ℤ} {a x : ZMod M} :
    x ∈ dilationUnion M I m b a ↔ ∃ i ∈ I, (x.val : ℤ) ≡ (a.val : ℤ) * b i [ZMOD m i] := by
  have : NeZero M := ⟨hM.ne'⟩
  rw [dilationUnion_def]
  simp

private theorem modEq_dilation_iff_castHom {M : ℕ} [NeZero M] {d : ℕ} (hd : d ∣ M)
    (x a : ZMod M) (bi : ℤ) :
    (x.val : ℤ) ≡ (a.val : ℤ) * bi [ZMOD d] ↔
      ZMod.castHom hd (ZMod d) x = ZMod.castHom hd (ZMod d) a * (bi : ZMod d) := by
  rw [← ZMod.intCast_eq_intCast_iff, ZMod.castHom_apply, ZMod.castHom_apply,
    ZMod.cast_eq_val, ZMod.cast_eq_val]
  push_cast
  rfl

/-- Membership in `dilationUnion` at an integer-cast dilation parameter `c : ZMod M` when every
modulus `m i` divides `M`. -/
theorem mem_dilationUnion_intCast {ι : Type*} {M : ℕ} (hM : 0 < M) {I : Finset ι}
    {m : ι → ℕ} (hm : ∀ i ∈ I, m i ∣ M) {b : ι → ℤ} {c : ℤ} {x : ZMod M} :
    x ∈ dilationUnion M I m b (c : ZMod M) ↔ ∃ i ∈ I, (x.val : ℤ) ≡ c * b i [ZMOD m i] := by
  have : NeZero M := ⟨hM.ne'⟩
  rw [mem_dilationUnion_iff hM]
  refine exists_congr fun i ↦ and_congr_right fun hi ↦ ?_
  have hval : ((c : ZMod M).val : ℤ) ≡ c [ZMOD m i] := by
    rw [ZMod.val_intCast]
    exact (Int.mod_modEq c M).of_dvd (Int.natCast_dvd_natCast.mpr (hm i hi))
  have hmul : ((c : ZMod M).val : ℤ) * b i ≡ c * b i [ZMOD m i] := hval.mul_right (b i)
  exact ⟨fun h ↦ h.trans hmul, fun h ↦ h.trans hmul.symm⟩

/-- Membership in `dilationUnion` at a natural-cast dilation parameter `c : ZMod M` when every
modulus `m i` divides `M`. -/
theorem mem_dilationUnion_natCast {ι : Type*} {M : ℕ} (hM : 0 < M) {I : Finset ι}
    {m : ι → ℕ} (hm : ∀ i ∈ I, m i ∣ M) {b : ι → ℤ} {c : ℕ} {x : ZMod M} :
    x ∈ dilationUnion M I m b (c : ZMod M) ↔
      ∃ i ∈ I, (x.val : ℤ) ≡ (c : ℤ) * b i [ZMOD m i] := by
  simpa only [Int.cast_natCast] using mem_dilationUnion_intCast hM hm (c := (c : ℤ))

/-- Membership in `dilationUnion` at `0 : ZMod M`. -/
theorem mem_dilationUnion_zero {ι : Type*} {M : ℕ} (hM : 0 < M) {I : Finset ι} {m : ι → ℕ}
    {b : ι → ℤ} {x : ZMod M} :
    x ∈ dilationUnion M I m b 0 ↔ ∃ i ∈ I, (x.val : ℤ) ≡ 0 [ZMOD m i] := by
  rw [mem_dilationUnion_iff hM]
  simp

/-- Membership in `dilationUnion` at `1 : ZMod M` when every modulus `m i` divides `M`. -/
theorem mem_dilationUnion_one {ι : Type*} {M : ℕ} (hM : 0 < M) {I : Finset ι} {m : ι → ℕ}
    (hm : ∀ i ∈ I, m i ∣ M) {b : ι → ℤ} {x : ZMod M} :
    x ∈ dilationUnion M I m b 1 ↔ ∃ i ∈ I, (x.val : ℤ) ≡ b i [ZMOD m i] := by
  simpa using mem_dilationUnion_natCast hM hm (c := 1)

/-! ### Unit invariance and prime dilation inequality -/

/-- Multiplying the dilation parameter by a unit `u : (ZMod M)ˣ` preserves the cardinality of
`dilationUnion` when `0 < M` and every modulus `m i` divides `M`. -/
theorem card_dilationUnion_unit_mul {ι : Type*} {M : ℕ} (hM : 0 < M) {I : Finset ι}
    {m : ι → ℕ} (hm : ∀ i ∈ I, m i ∣ M) (b : ι → ℤ) (u : (ZMod M)ˣ) (a : ZMod M) :
    (dilationUnion M I m b ((u : ZMod M) * a)).card = (dilationUnion M I m b a).card := by
  have : NeZero M := ⟨hM.ne'⟩
  refine Finset.card_bij (fun x _ ↦ ((u⁻¹ : (ZMod M)ˣ) : ZMod M) * x) ?_ ?_ ?_
  · intro x hx
    rw [mem_dilationUnion_iff hM] at hx ⊢
    obtain ⟨i, hi, hxi⟩ := hx
    refine ⟨i, hi, ?_⟩
    rw [modEq_dilation_iff_castHom (hm i hi)] at hxi ⊢
    simp only [map_mul] at hxi ⊢
    have hu_inv : ZMod.castHom (hm i hi) (ZMod (m i)) ((u⁻¹ : (ZMod M)ˣ) : ZMod M) *
        ZMod.castHom (hm i hi) (ZMod (m i)) (u : ZMod M) = 1 := by
      rw [← map_mul, Units.inv_mul, map_one]
    calc
      ZMod.castHom (hm i hi) (ZMod (m i)) ((u⁻¹ : (ZMod M)ˣ) : ZMod M) *
          ZMod.castHom (hm i hi) (ZMod (m i)) x
        = ZMod.castHom (hm i hi) (ZMod (m i)) ((u⁻¹ : (ZMod M)ˣ) : ZMod M) *
            (ZMod.castHom (hm i hi) (ZMod (m i)) (u : ZMod M) *
              ZMod.castHom (hm i hi) (ZMod (m i)) a * (b i : ZMod (m i))) := by
            rw [hxi]
      _ = (ZMod.castHom (hm i hi) (ZMod (m i)) ((u⁻¹ : (ZMod M)ˣ) : ZMod M) *
            ZMod.castHom (hm i hi) (ZMod (m i)) (u : ZMod M)) *
            (ZMod.castHom (hm i hi) (ZMod (m i)) a * (b i : ZMod (m i))) := by ring
      _ = ZMod.castHom (hm i hi) (ZMod (m i)) a * (b i : ZMod (m i)) := by
            rw [hu_inv, one_mul]
  · intro x₁ _ x₂ _ h
    exact (Units.mul_right_inj (u⁻¹ : (ZMod M)ˣ)).mp h
  · intro y hy
    refine ⟨(u : ZMod M) * y, ?_, ?_⟩
    · rw [mem_dilationUnion_iff hM] at hy ⊢
      obtain ⟨i, hi, hyi⟩ := hy
      refine ⟨i, hi, ?_⟩
      rw [modEq_dilation_iff_castHom (hm i hi)] at hyi ⊢
      rw [map_mul, map_mul, hyi]
      ring
    · rw [← mul_assoc, Units.inv_mul, one_mul]

/-- Every unit `u : (ZMod M)ˣ` produces the same `dilationUnion` cardinality as `1 : ZMod M`. -/
theorem card_dilationUnion_unit {ι : Type*} {M : ℕ} (hM : 0 < M) {I : Finset ι}
    {m : ι → ℕ} (hm : ∀ i ∈ I, m i ∣ M) (b : ι → ℤ) (u : (ZMod M)ˣ) :
    (dilationUnion M I m b (u : ZMod M)).card = (dilationUnion M I m b 1).card := by
  simpa only [mul_one] using card_dilationUnion_unit_mul hM hm b u 1

/-- Any two units `u, v : (ZMod M)ˣ` give the same `dilationUnion` cardinality. -/
theorem card_dilationUnion_unit_eq_unit {ι : Type*} {M : ℕ} (hM : 0 < M) {I : Finset ι}
    {m : ι → ℕ} (hm : ∀ i ∈ I, m i ∣ M) (b : ι → ℤ) (u v : (ZMod M)ˣ) :
    (dilationUnion M I m b (u : ZMod M)).card = (dilationUnion M I m b (v : ZMod M)).card :=
  (card_dilationUnion_unit hM hm b u).trans (card_dilationUnion_unit hM hm b v).symm

private lemma ordCompl_dvd_ordCompl_of_dvd {d M l : ℕ} (hM : M ≠ 0) (hdM : d ∣ M) :
    d / l ^ d.factorization l ∣ M / l ^ M.factorization l := by
  have hd : d ≠ 0 := ne_zero_of_dvd_ne_zero hM hdM
  have hcd : d / l ^ d.factorization l ≠ 0 := (Nat.ordCompl_pos l hd).ne'
  have hcM : M / l ^ M.factorization l ≠ 0 := (Nat.ordCompl_pos l hM).ne'
  refine (Nat.factorization_le_iff_dvd hcd hcM).mp fun q ↦ ?_
  rw [Nat.factorization_ordCompl, Nat.factorization_ordCompl, Finsupp.erase_apply,
    Finsupp.erase_apply]
  split_ifs with hq
  · exact le_rfl
  · exact (Nat.factorization_le_iff_dvd hd hM).mpr hdM q

private lemma prime_pow_class_card_eq_div {L l e : ℕ} [NeZero L] (hle : l ^ e ∣ L)
    (b : ℤ) (y₁ : ZMod L) :
    l ^ e * (Finset.univ.filter (fun y : ZMod L ↦
      ZMod.castHom hle (ZMod (l ^ e)) y =
        ZMod.castHom hle (ZMod (l ^ e)) y₁ * (b : ZMod (l ^ e)))).card = L := by
  have hle_ne : l ^ e ≠ 0 := ne_zero_of_dvd_ne_zero (NeZero.ne L) hle
  have : NeZero (l ^ e) := ⟨hle_ne⟩
  let rhs : ZMod (l ^ e) := ZMod.castHom hle (ZMod (l ^ e)) y₁ * (b : ZMod (l ^ e))
  have hcongr : Finset.univ.filter (fun y : ZMod L ↦
      ZMod.castHom hle (ZMod (l ^ e)) y = rhs) =
      Finset.univ.filter (fun y : ZMod L ↦ (y.val : ZMod (l ^ e)) = rhs) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ZMod.castHom_apply, ZMod.cast_eq_val]
  rw [hcongr]
  have hcnt := ZMod.mul_card_filter_natCast_val hle (fun z : ZMod (l ^ e) ↦ z = rhs)
  simpa only [Finset.filter_eq', Finset.mem_univ, ↓reduceIte, Finset.card_singleton,
    mul_one] using hcnt

private lemma prime_pow_class_card_eq {L l e : ℕ} [NeZero L] (hle : l ^ e ∣ L)
    (b : ℤ) (y₁ y₂ : ZMod L) :
    (Finset.univ.filter (fun y : ZMod L ↦
      ZMod.castHom hle (ZMod (l ^ e)) y =
        ZMod.castHom hle (ZMod (l ^ e)) y₁ * (b : ZMod (l ^ e)))).card =
      (Finset.univ.filter (fun y : ZMod L ↦
        ZMod.castHom hle (ZMod (l ^ e)) y =
          ZMod.castHom hle (ZMod (l ^ e)) y₂ * (b : ZMod (l ^ e)))).card := by
  have hle_ne : l ^ e ≠ 0 := ne_zero_of_dvd_ne_zero (NeZero.ne L) hle
  have h1 := prime_pow_class_card_eq_div hle b y₁
  have h2 := prime_pow_class_card_eq_div hle b y₂
  exact Nat.mul_left_cancel (Nat.pos_of_ne_zero hle_ne) (h1.trans h2.symm)

private lemma prime_pow_class_nonempty {L l e : ℕ} [NeZero L] (hle : l ^ e ∣ L)
    (b : ℤ) (y₁ : ZMod L) :
    (Finset.univ.filter (fun y : ZMod L ↦
      ZMod.castHom hle (ZMod (l ^ e)) y =
        ZMod.castHom hle (ZMod (l ^ e)) y₁ * (b : ZMod (l ^ e)))).Nonempty := by
  refine ⟨y₁ * (b : ZMod L), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  rw [map_mul, map_intCast]

private lemma castHom_comp_apply {A B C : ℕ} (hAB : A ∣ B) (hBC : B ∣ C) (x : ZMod C) :
    ZMod.castHom hAB (ZMod A) (ZMod.castHom hBC (ZMod B) x) =
      ZMod.castHom (hAB.trans hBC) (ZMod A) x := by
  have h := RingHom.congr_fun (ZMod.castHom_comp hAB hBC) x
  simpa only [RingHom.comp_apply] using h

private lemma prime_pow_class_subset_or_subset {L l e₁ e₂ : ℕ} [NeZero L]
    (hle₁ : l ^ e₁ ∣ L) (hle₂ : l ^ e₂ ∣ L) (b₁ b₂ : ℤ) (y₀ : ZMod L)
    (h_inter : ∃ y : ZMod L,
      ZMod.castHom hle₁ (ZMod (l ^ e₁)) y =
        ZMod.castHom hle₁ (ZMod (l ^ e₁)) y₀ * (b₁ : ZMod (l ^ e₁)) ∧
      ZMod.castHom hle₂ (ZMod (l ^ e₂)) y =
        ZMod.castHom hle₂ (ZMod (l ^ e₂)) y₀ * (b₂ : ZMod (l ^ e₂))) :
    let R := fun {e : ℕ} (hle : l ^ e ∣ L) (b : ℤ) (y₁ : ZMod L) ↦
      Finset.univ.filter (fun y : ZMod L ↦
        ZMod.castHom hle (ZMod (l ^ e)) y =
          ZMod.castHom hle (ZMod (l ^ e)) y₁ * (b : ZMod (l ^ e)))
    (e₂ ≤ e₁ → R hle₁ b₁ y₀ ⊆ R hle₂ b₂ y₀ ∧
      R hle₁ b₁ ((l : ZMod L) * y₀) ⊆ R hle₂ b₂ ((l : ZMod L) * y₀)) ∧
    (e₁ ≤ e₂ → R hle₂ b₂ y₀ ⊆ R hle₁ b₁ y₀ ∧
      R hle₂ b₂ ((l : ZMod L) * y₀) ⊆ R hle₁ b₁ ((l : ZMod L) * y₀)) := by
  have step : ∀ {ea eb : ℕ} (ha : l ^ ea ∣ L) (hb : l ^ eb ∣ L) (ba bb : ℤ),
      eb ≤ ea →
      (∃ y : ZMod L,
        ZMod.castHom ha (ZMod (l ^ ea)) y =
          ZMod.castHom ha (ZMod (l ^ ea)) y₀ * (ba : ZMod (l ^ ea)) ∧
        ZMod.castHom hb (ZMod (l ^ eb)) y =
          ZMod.castHom hb (ZMod (l ^ eb)) y₀ * (bb : ZMod (l ^ eb))) →
      (Finset.univ.filter (fun y : ZMod L ↦
        ZMod.castHom ha (ZMod (l ^ ea)) y =
          ZMod.castHom ha (ZMod (l ^ ea)) y₀ * (ba : ZMod (l ^ ea))) ⊆
       Finset.univ.filter (fun y : ZMod L ↦
        ZMod.castHom hb (ZMod (l ^ eb)) y =
          ZMod.castHom hb (ZMod (l ^ eb)) y₀ * (bb : ZMod (l ^ eb)))) ∧
      (Finset.univ.filter (fun y : ZMod L ↦
        ZMod.castHom ha (ZMod (l ^ ea)) y =
          ZMod.castHom ha (ZMod (l ^ ea)) ((l : ZMod L) * y₀) * (ba : ZMod (l ^ ea))) ⊆
       Finset.univ.filter (fun y : ZMod L ↦
        ZMod.castHom hb (ZMod (l ^ eb)) y =
          ZMod.castHom hb (ZMod (l ^ eb)) ((l : ZMod L) * y₀) * (bb : ZMod (l ^ eb)))) := by
    intro ea eb ha hb ba bb hba ⟨y, hya, hyb⟩
    have h_dvd : l ^ eb ∣ l ^ ea := pow_dvd_pow l hba
    have heq_y0 : ZMod.castHom hb (ZMod (l ^ eb)) y₀ * (ba : ZMod (l ^ eb)) =
        ZMod.castHom hb (ZMod (l ^ eb)) y₀ * (bb : ZMod (l ^ eb)) := by
      have h1 := congrArg (ZMod.castHom h_dvd (ZMod (l ^ eb))) hya
      rw [map_mul, map_intCast, castHom_comp_apply, castHom_comp_apply, hyb] at h1
      exact h1.symm
    constructor
    · intro y' hy'
      rw [Finset.mem_filter] at hy' ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have h1 := congrArg (ZMod.castHom h_dvd (ZMod (l ^ eb))) hy'.2
      rw [map_mul, map_intCast, castHom_comp_apply, castHom_comp_apply] at h1
      exact h1.trans heq_y0
    · intro y' hy'
      rw [Finset.mem_filter] at hy' ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have h1 := congrArg (ZMod.castHom h_dvd (ZMod (l ^ eb))) hy'.2
      rw [map_mul, map_intCast, castHom_comp_apply, castHom_comp_apply] at h1
      rw [h1, map_mul, mul_assoc, mul_assoc, heq_y0]
  refine ⟨fun h ↦ step hle₁ hle₂ b₁ b₂ h h_inter, fun h ↦ step hle₂ hle₁ b₂ b₁ h ?_⟩
  rcases h_inter with ⟨y, h1, h2⟩
  exact ⟨y, h2, h1⟩

private lemma exists_maximal_finset_cover {α : Type*} (F : Finset (Finset α)) :
    ∀ S ∈ F, ∃ T ∈ F, (∀ U ∈ F, T ⊆ U → T = U) ∧ S ⊆ T := by
  classical
  intro S hSF
  let cand := F.filter (fun T ↦ S ⊆ T)
  have hcand : cand.Nonempty := ⟨S, Finset.mem_filter.mpr ⟨hSF, Subset.rfl⟩⟩
  obtain ⟨T, hTc, hTmax⟩ := Finset.exists_max_image cand Finset.card hcand
  have hTF : T ∈ F := (Finset.mem_filter.mp hTc).1
  have hST : S ⊆ T := (Finset.mem_filter.mp hTc).2
  refine ⟨T, hTF, fun U hUF hTU ↦ ?_, hST⟩
  exact Finset.eq_of_subset_of_card_le hTU
    (hTmax U (Finset.mem_filter.mpr ⟨hUF, hST.trans hTU⟩))

private lemma prime_pow_union_dil_le {ι : Type*} {L l : ℕ} [NeZero L] (hl : l.Prime)
    (J₀ : Finset ι) (e : ι → ℕ) (he : ∀ i, l ^ e i ∣ L) (b : ι → ℤ) (y₀ : ZMod L) :
    (J₀.biUnion (fun i ↦
      Finset.univ.filter (fun y : ZMod L ↦
        ZMod.castHom (he i) (ZMod (l ^ e i)) y =
          ZMod.castHom (he i) (ZMod (l ^ e i)) ((l : ZMod L) * y₀) *
            (b i : ZMod (l ^ e i))))).card ≤
    (J₀.biUnion (fun i ↦
      Finset.univ.filter (fun y : ZMod L ↦
        ZMod.castHom (he i) (ZMod (l ^ e i)) y =
          ZMod.castHom (he i) (ZMod (l ^ e i)) y₀ *
            (b i : ZMod (l ^ e i))))).card := by
  classical
  have : DecidableEq ι := Classical.decEq ι
  let R : ι → ZMod L → Finset (ZMod L) := fun i y₁ ↦
    Finset.univ.filter (fun y : ZMod L ↦
      ZMod.castHom (he i) (ZMod (l ^ e i)) y =
        ZMod.castHom (he i) (ZMod (l ^ e i)) y₁ * (b i : ZMod (l ^ e i)))
  change (J₀.biUnion (fun i ↦ R i ((l : ZMod L) * y₀))).card ≤
    (J₀.biUnion (fun i ↦ R i y₀)).card
  let F : Finset (Finset (ZMod L)) := J₀.image (fun i ↦ R i y₀)
  let Msets : Finset (Finset (ZMod L)) := F.filter (fun S ↦ ∀ T ∈ F, S ⊆ T → S = T)
  have hcov : ∀ S ∈ F, ∃ T ∈ Msets, S ⊆ T := by
    intro S hSF
    obtain ⟨T, hTF, hTmax, hST⟩ := exists_maximal_finset_cover F S hSF
    exact ⟨T, Finset.mem_filter.mpr ⟨hTF, hTmax⟩, hST⟩
  have hdisj : (Msets : Set (Finset (ZMod L))).Pairwise Disjoint := by
    intro T₁ hT₁ T₂ hT₂ hne
    rw [Finset.mem_coe, Finset.mem_filter] at hT₁ hT₂
    obtain ⟨i₁, hi₁, rfl⟩ := Finset.mem_image.mp hT₁.1
    obtain ⟨i₂, hi₂, rfl⟩ := Finset.mem_image.mp hT₂.1
    rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    rw [Finset.mem_filter] at hy₁ hy₂
    have hsub := prime_pow_class_subset_or_subset (he i₁) (he i₂) (b i₁) (b i₂) y₀
      ⟨y, hy₁.2, hy₂.2⟩
    rcases le_total (e i₁) (e i₂) with hle | hle
    · exact hne (hT₂.2 (R i₁ y₀) (Finset.mem_image_of_mem _ hi₁) (hsub.2 hle).1).symm
    · exact hne (hT₁.2 (R i₂ y₀) (Finset.mem_image_of_mem _ hi₂) (hsub.1 hle).1)
  have hrep : ∀ T ∈ Msets, ∃ j ∈ J₀, R j y₀ = T := fun T hT ↦
    Finset.mem_image.mp (Finset.mem_filter.mp hT).1
  let rep : {T : Finset (ZMod L) // T ∈ Msets} → ι := fun T ↦ (hrep T.1 T.2).choose
  let J : Finset ι := Msets.attach.image rep
  have hrep_spec : ∀ T : {T : Finset (ZMod L) // T ∈ Msets},
      rep T ∈ J₀ ∧ R (rep T) y₀ = T.1 := fun T ↦ (hrep T.1 T.2).choose_spec
  have hJ_sub : J ⊆ J₀ := fun j hj ↦ by
    obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hj
    exact (hrep_spec T).1
  have hJ_disj : (J : Set ι).PairwiseDisjoint (fun j ↦ R j y₀) := by
    intro j₁ hj₁ j₂ hj₂ hne
    obtain ⟨T₁, _, rfl⟩ := Finset.mem_image.mp hj₁
    obtain ⟨T₂, _, rfl⟩ := Finset.mem_image.mp hj₂
    dsimp only [Function.onFun]
    rw [(hrep_spec T₁).2, (hrep_spec T₂).2]
    exact hdisj T₁.2 T₂.2 (fun h ↦ hne (congrArg rep (Subtype.ext h)))
  have hcover_dil : J₀.biUnion (fun i ↦ R i ((l : ZMod L) * y₀)) ⊆
      J.biUnion (fun i ↦ R i ((l : ZMod L) * y₀)) := by
    intro y hy
    obtain ⟨i, hi, hyi⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨T, hTM, hiT⟩ := hcov (R i y₀) (Finset.mem_image_of_mem _ hi)
    let j := rep ⟨T, hTM⟩
    have hjJ : j ∈ J := Finset.mem_image_of_mem rep (Finset.mem_attach _ ⟨T, hTM⟩)
    have hR₀_sub : R i y₀ ⊆ R j y₀ := by rwa [(hrep_spec ⟨T, hTM⟩).2]
    have hcard_le : (R i y₀).card ≤ (R j y₀).card := Finset.card_le_card hR₀_sub
    have he_le : e j ≤ e i := by
      have h1 : l ^ e i * (R i y₀).card = L := prime_pow_class_card_eq_div (he i) (b i) y₀
      have h2 : l ^ e j * (R j y₀).card = L := prime_pow_class_card_eq_div (he j) (b j) y₀
      have hpos_i : 0 < (R i y₀).card := (prime_pow_class_nonempty (he i) (b i) y₀).card_pos
      by_contra! hlt
      have hpow_lt : l ^ e i < l ^ e j := Nat.pow_lt_pow_right hl.one_lt hlt
      have hmul_lt : l ^ e i * (R i y₀).card < l ^ e j * (R j y₀).card :=
        (Nat.mul_lt_mul_of_pos_right hpow_lt hpos_i).trans_le (Nat.mul_le_mul_left _ hcard_le)
      rw [h1, h2] at hmul_lt
      exact lt_irrefl L hmul_lt
    obtain ⟨w, hw⟩ := prime_pow_class_nonempty (he i) (b i) y₀
    have hw_j : w ∈ R j y₀ := hR₀_sub hw
    rw [Finset.mem_filter] at hw hw_j
    have hsub := prime_pow_class_subset_or_subset (he i) (he j) (b i) (b j) y₀ ⟨w, hw.2, hw_j.2⟩
    exact Finset.mem_biUnion.mpr ⟨j, hjJ, (hsub.1 he_le).2 hyi⟩
  have hcover_orig : J.biUnion (fun i ↦ R i y₀) = J₀.biUnion (fun i ↦ R i y₀) := by
    apply Subset.antisymm
    · exact Finset.biUnion_subset_biUnion_of_subset_left _ hJ_sub
    · intro y hy
      obtain ⟨i, hi, hyi⟩ := Finset.mem_biUnion.mp hy
      obtain ⟨T, hTM, hiT⟩ := hcov (R i y₀) (Finset.mem_image_of_mem _ hi)
      refine Finset.mem_biUnion.mpr ⟨rep ⟨T, hTM⟩,
        Finset.mem_image_of_mem rep (Finset.mem_attach _ ⟨T, hTM⟩), ?_⟩
      rw [(hrep_spec ⟨T, hTM⟩).2]; exact hiT hyi
  have hcard_eq : ∀ j ∈ J, (R j ((l : ZMod L) * y₀)).card = (R j y₀).card := fun j _ ↦
    prime_pow_class_card_eq (he j) (b j) ((l : ZMod L) * y₀) y₀
  calc
    (J₀.biUnion (fun i ↦ R i ((l : ZMod L) * y₀))).card
      ≤ (J.biUnion (fun i ↦ R i ((l : ZMod L) * y₀))).card := Finset.card_le_card hcover_dil
    _ ≤ ∑ j ∈ J, (R j ((l : ZMod L) * y₀)).card := Finset.card_biUnion_le
    _ = ∑ j ∈ J, (R j y₀).card := Finset.sum_congr rfl hcard_eq
    _ = (J.biUnion (fun i ↦ R i y₀)).card := (Finset.card_biUnion hJ_disj).symm
    _ = (J₀.biUnion (fun i ↦ R i y₀)).card := by rw [hcover_orig]

private lemma zmod_dilation_split_iff {M L N m le n : ℕ} [NeZero M]
    (hmM : m ∣ M) (hLM : L ∣ M) (hNM : N ∣ M) (hleL : le ∣ L) (hnN : n ∣ N)
    (hm_eq : le * n = m) (hcop : Nat.Coprime le n) (x a : ZMod M) (bi : ℤ) :
    (x.val : ℤ) ≡ (a.val : ℤ) * bi [ZMOD m] ↔
      (ZMod.castHom hleL (ZMod le) (ZMod.castHom hLM (ZMod L) x) =
        ZMod.castHom hleL (ZMod le) (ZMod.castHom hLM (ZMod L) a) * (bi : ZMod le) ∧
      ZMod.castHom hnN (ZMod n) (ZMod.castHom hNM (ZMod N) x) =
        ZMod.castHom hnN (ZMod n) (ZMod.castHom hNM (ZMod N) a) * (bi : ZMod n)) := by
  have hle_m : le ∣ m := hm_eq ▸ dvd_mul_right le n
  have hn_m : n ∣ m := hm_eq ▸ dvd_mul_left n le
  rw [modEq_dilation_iff_castHom hmM]
  constructor
  · intro h
    constructor
    · have h1 := congrArg (ZMod.castHom hle_m (ZMod le)) h
      rw [map_mul, map_intCast, castHom_comp_apply, castHom_comp_apply] at h1
      simpa only [castHom_comp_apply] using h1
    · have h2 := congrArg (ZMod.castHom hn_m (ZMod n)) h
      rw [map_mul, map_intCast, castHom_comp_apply, castHom_comp_apply] at h2
      simpa only [castHom_comp_apply] using h2
  · rintro ⟨h1, h2⟩
    let e_m : ZMod m ≃+* ZMod le × ZMod n :=
      (ZMod.ringEquivCongr hm_eq.symm).trans (ZMod.chineseRemainder hcop)
    apply e_m.injective
    have hf1 : ∀ z : ZMod m, (e_m z).1 = ZMod.castHom hle_m (ZMod le) z := fun z ↦
      RingHom.congr_fun
        (Subsingleton.elim ((RingHom.fst (ZMod le) (ZMod n)).comp e_m.toRingHom)
          (ZMod.castHom hle_m (ZMod le))) z
    have hf2 : ∀ z : ZMod m, (e_m z).2 = ZMod.castHom hn_m (ZMod n) z := fun z ↦
      RingHom.congr_fun
        (Subsingleton.elim ((RingHom.snd (ZMod le) (ZMod n)).comp e_m.toRingHom)
          (ZMod.castHom hn_m (ZMod n))) z
    ext
    · rw [hf1, hf1, map_mul, map_intCast, castHom_comp_apply, castHom_comp_apply]
      simpa only [castHom_comp_apply] using h1
    · rw [hf2, hf2, map_mul, map_intCast, castHom_comp_apply, castHom_comp_apply]
      simpa only [castHom_comp_apply] using h2

/-- **Prime dilation inequality**: multiplying the dilation parameter by any prime `l` cannot
increase the cardinality of `dilationUnion`, provided `0 < M` and every `m i` divides `M`. -/
theorem card_dilationUnion_prime_mul_le {ι : Type*} {M : ℕ} (hM : 0 < M) {I : Finset ι}
    {m : ι → ℕ} (hm : ∀ i ∈ I, m i ∣ M) (b : ι → ℤ) {l : ℕ} (hl : l.Prime) (c : ZMod M) :
    (dilationUnion M I m b ((l : ZMod M) * c)).card ≤ (dilationUnion M I m b c).card := by
  classical
  have : DecidableEq ι := Classical.decEq ι
  have : NeZero M := ⟨hM.ne'⟩
  let L : ℕ := l ^ M.factorization l
  let N : ℕ := M / l ^ M.factorization l
  have hLN_eq : L * N = M := Nat.ordProj_mul_ordCompl_eq_self M l
  have hLpos : 0 < L := Nat.ordProj_pos M l
  have hNpos : 0 < N := Nat.ordCompl_pos l hM.ne'
  have : NeZero L := ⟨hLpos.ne'⟩
  have : NeZero N := ⟨hNpos.ne'⟩
  have hlN : Nat.Coprime l N := Nat.coprime_ordCompl hl hM.ne'
  have hLN : Nat.Coprime L N := hlN.pow_left (M.factorization l)
  have hLM : L ∣ M := Nat.ordProj_dvd M l
  have hNM : N ∣ M := Nat.ordCompl_dvd M l
  let eCRT : ZMod M ≃+* ZMod L × ZMod N :=
    (ZMod.ringEquivCongr hLN_eq.symm).trans (ZMod.chineseRemainder hLN)
  have heCRT_fst : ∀ x : ZMod M, (eCRT x).1 = ZMod.castHom hLM (ZMod L) x := fun x ↦
    RingHom.congr_fun
      (Subsingleton.elim ((RingHom.fst (ZMod L) (ZMod N)).comp eCRT.toRingHom)
        (ZMod.castHom hLM (ZMod L))) x
  have heCRT_snd : ∀ x : ZMod M, (eCRT x).2 = ZMod.castHom hNM (ZMod N) x := fun x ↦
    RingHom.congr_fun
      (Subsingleton.elim ((RingHom.snd (ZMod L) (ZMod N)).comp eCRT.toRingHom)
        (ZMod.castHom hNM (ZMod N))) x
  let e : ι → ℕ := fun i ↦ if i ∈ I then (m i).factorization l else 0
  let n : ι → ℕ := fun i ↦ if i ∈ I then m i / l ^ (m i).factorization l else 1
  have he_dvd : ∀ i, l ^ e i ∣ L := fun i ↦ by
    dsimp only [e]
    split_ifs with hi
    · exact pow_dvd_pow l ((Nat.factorization_le_iff_dvd
        (ne_zero_of_dvd_ne_zero hM.ne' (hm i hi)) hM.ne').mpr (hm i hi) l)
    · simp
  have hn_dvd : ∀ i, n i ∣ N := fun i ↦ by
    dsimp only [n]
    split_ifs with hi
    · exact ordCompl_dvd_ordCompl_of_dvd hM.ne' (hm i hi)
    · exact one_dvd N
  have hsplit : ∀ (a x : ZMod M) (i : ι), i ∈ I →
      ((x.val : ℤ) ≡ (a.val : ℤ) * b i [ZMOD m i] ↔
        (ZMod.castHom (he_dvd i) (ZMod (l ^ e i)) (eCRT x).1 =
          ZMod.castHom (he_dvd i) (ZMod (l ^ e i)) (eCRT a).1 * (b i : ZMod (l ^ e i)) ∧
        ZMod.castHom (hn_dvd i) (ZMod (n i)) (eCRT x).2 =
          ZMod.castHom (hn_dvd i) (ZMod (n i)) (eCRT a).2 * (b i : ZMod (n i)))) := by
    intro a x i hi
    have hmi_ne : m i ≠ 0 := ne_zero_of_dvd_ne_zero hM.ne' (hm i hi)
    have he_eq : e i = (m i).factorization l := by simp only [e, hi, ↓reduceIte]
    have hn_eq : n i = m i / l ^ (m i).factorization l := by simp only [n, hi, ↓reduceIte]
    have hm_eq : l ^ e i * n i = m i := by
      rw [he_eq, hn_eq]; exact Nat.ordProj_mul_ordCompl_eq_self (m i) l
    have hcop_i : Nat.Coprime (l ^ e i) (n i) := by
      rw [he_eq, hn_eq]; exact (Nat.coprime_ordCompl hl hmi_ne).pow_left _
    rw [heCRT_fst x, heCRT_fst a, heCRT_snd x, heCRT_snd a]
    exact zmod_dilation_split_iff (hm i hi) hLM hNM (he_dvd i) (hn_dvd i) hm_eq hcop_i x a (b i)
  let active : ZMod M → ZMod N → Finset ι := fun a z ↦
    I.filter (fun i ↦
      ZMod.castHom (hn_dvd i) (ZMod (n i)) z =
        ZMod.castHom (hn_dvd i) (ZMod (n i)) (eCRT a).2 * (b i : ZMod (n i)))
  let fiber : ZMod M → ZMod N → Finset (ZMod L) := fun a z ↦
    (active a z).biUnion (fun i ↦
      Finset.univ.filter (fun y : ZMod L ↦
        ZMod.castHom (he_dvd i) (ZMod (l ^ e i)) y =
          ZMod.castHom (he_dvd i) (ZMod (l ^ e i)) (eCRT a).1 * (b i : ZMod (l ^ e i))))
  have hcard_sum : ∀ a : ZMod M,
      (dilationUnion M I m b a).card = ∑ z : ZMod N, (fiber a z).card := by
    intro a
    let U' : Finset (ZMod L × ZMod N) := (dilationUnion M I m b a).image eCRT
    have hU'_card : (dilationUnion M I m b a).card = U'.card :=
      (Finset.card_image_of_injective _ eCRT.injective).symm
    have hU'_fiber : ∀ z : ZMod N,
        U'.filter (fun p ↦ p.2 = z) = (fiber a z).image (fun y ↦ (y, z)) := by
      intro z
      ext ⟨y, z'⟩
      simp only [U', Finset.mem_filter, Finset.mem_image, mem_dilationUnion_iff hM]
      constructor
      · rintro ⟨⟨x, ⟨i, hi, hxi⟩, hxe⟩, rfl⟩
        have hxi' := (hsplit a x i hi).1 hxi
        rw [hxe] at hxi'
        refine ⟨y, Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hxi'.2⟩, ?_⟩, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxi'.1⟩
      · rintro ⟨y', hy', hp⟩
        rcases Prod.ext_iff.mp hp with ⟨rfl, rfl⟩
        obtain ⟨i, hiA, hyi⟩ := Finset.mem_biUnion.mp hy'
        have hiI : i ∈ I := (Finset.mem_filter.mp hiA).1
        have hz_cond : ZMod.castHom (hn_dvd i) (ZMod (n i)) z =
            ZMod.castHom (hn_dvd i) (ZMod (n i)) (eCRT a).2 * (b i : ZMod (n i)) :=
          (Finset.mem_filter.mp hiA).2
        have hy_cond : ZMod.castHom (he_dvd i) (ZMod (l ^ e i)) y' =
            ZMod.castHom (he_dvd i) (ZMod (l ^ e i)) (eCRT a).1 * (b i : ZMod (l ^ e i)) :=
          (Finset.mem_filter.mp hyi).2
        refine ⟨⟨eCRT.symm (y', z), ⟨i, hiI, (hsplit a (eCRT.symm (y', z)) i hiI).2 ?_⟩,
          eCRT.apply_symm_apply _⟩, rfl⟩
        rw [eCRT.apply_symm_apply]
        exact ⟨hy_cond, hz_cond⟩
    rw [hU'_card, Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := Finset.univ)
      (fun p _ ↦ Finset.mem_univ p.2)]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [hU'_fiber z, Finset.card_image_of_injective]
    intro y₁ y₂ h
    exact (Prod.ext_iff.mp h).1
  rw [hcard_sum ((l : ZMod M) * c), hcard_sum c]
  let uN : (ZMod N)ˣ := ZMod.unitOfCoprime l hlN
  let mul_uN : ZMod N ≃ ZMod N :=
    { toFun := fun z ↦ (uN : ZMod N) * z
      invFun := fun z ↦ ((uN⁻¹ : (ZMod N)ˣ) : ZMod N) * z
      left_inv := fun z ↦ by dsimp only; rw [← mul_assoc, Units.inv_mul, one_mul]
      right_inv := fun z ↦ by dsimp only; rw [← mul_assoc, Units.mul_inv, one_mul] }
  have hsum_shift :
      ∑ z : ZMod N, (fiber ((l : ZMod M) * c) z).card =
        ∑ z : ZMod N, (fiber ((l : ZMod M) * c) ((uN : ZMod N) * z)).card :=
    (Fintype.sum_equiv mul_uN _ (fun z ↦ (fiber ((l : ZMod M) * c) z).card)
      fun _ ↦ rfl).symm
  rw [hsum_shift]
  refine Finset.sum_le_sum fun z _ ↦ ?_
  have heCRT_mul_l : eCRT ((l : ZMod M) * c) = ((l : ZMod L) * (eCRT c).1,
      (uN : ZMod N) * (eCRT c).2) := by
    rw [map_mul, map_natCast]
    ext <;> simp [uN]
  have hactive_eq : active ((l : ZMod M) * c) ((uN : ZMod N) * z) = active c z := by
    ext i
    simp only [active, Finset.mem_filter]
    refine and_congr_right fun _ ↦ ?_
    simp only [heCRT_mul_l]
    have hunit_i : IsUnit (ZMod.castHom (hn_dvd i) (ZMod (n i)) (uN : ZMod N)) :=
      (ZMod.unitsMap (hn_dvd i) uN).isUnit
    rw [map_mul, map_mul, mul_assoc]
    exact hunit_i.mul_right_inj
  dsimp only [fiber]
  rw [hactive_eq, heCRT_mul_l]
  exact prime_pow_union_dil_le hl (active c z) e he_dvd b (eCRT c).1

/-- Multiplying the dilation parameter by any natural number `n : ℕ` cannot increase the
cardinality of `dilationUnion` when `0 < M` and every `m i` divides `M`. -/
theorem card_dilationUnion_natCast_mul_le {ι : Type*} {M : ℕ} (hM : 0 < M) {I : Finset ι}
    {m : ι → ℕ} (hm : ∀ i ∈ I, m i ∣ M) (b : ι → ℤ) (n : ℕ) (c : ZMod M) :
    (dilationUnion M I m b ((n : ZMod M) * c)).card ≤ (dilationUnion M I m b c).card := by
  have aux : ∀ k : ℕ, 0 < k → ∀ c' : ZMod M,
      (dilationUnion M I m b ((k : ZMod M) * c')).card ≤ (dilationUnion M I m b c').card := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk c'
      rcases Nat.eq_or_lt_of_le hk with rfl | hk1
      · simp
      · let l := k.minFac
        have hl : l.Prime := Nat.minFac_prime (by omega)
        have hlk : l ∣ k := Nat.minFac_dvd k
        let q := k / l
        have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd hk hlk) hl.pos
        have hq_lt : q < k := Nat.div_lt_self hk hl.one_lt
        have hk_eq : l * q = k := Nat.mul_div_cancel' hlk
        calc
          (dilationUnion M I m b ((k : ZMod M) * c')).card
            = (dilationUnion M I m b ((l : ZMod M) * ((q : ZMod M) * c'))).card := by
                rw [← hk_eq, Nat.cast_mul, mul_assoc]
          _ ≤ (dilationUnion M I m b ((q : ZMod M) * c')).card :=
                card_dilationUnion_prime_mul_le hM hm b hl ((q : ZMod M) * c')
          _ ≤ (dilationUnion M I m b c').card := ih q hq_lt hq_pos c'
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using aux M hM c
  · exact aux n hn c

/-- **The Cyclic Dilation Lemma**: for `0 < M` and divisors `m i ∣ M` (`i ∈ I`), the cardinality
of `dilationUnion M I m b a` is minimized at `a = 0` and maximized at every unit
`u : (ZMod M)ˣ`, and all units yield the same cardinality. -/
theorem cyclic_dilation {ι : Type*} (M : ℕ) (hM : 0 < M) (I : Finset ι) (m : ι → ℕ)
    (hm : ∀ i ∈ I, m i ∣ M) (b : ι → ℤ) :
    (∀ a : ZMod M, ∀ u : (ZMod M)ˣ,
      (dilationUnion M I m b 0).card ≤ (dilationUnion M I m b a).card ∧
      (dilationUnion M I m b a).card ≤ (dilationUnion M I m b (u : ZMod M)).card) ∧
    (∀ u v : (ZMod M)ˣ,
      (dilationUnion M I m b (u : ZMod M)).card = (dilationUnion M I m b (v : ZMod M)).card) := by
  have : NeZero M := ⟨hM.ne'⟩
  refine ⟨fun a u ↦ ⟨?_, ?_⟩, fun u v ↦ card_dilationUnion_unit_eq_unit hM hm b u v⟩
  · simpa only [Nat.cast_zero, zero_mul] using card_dilationUnion_natCast_mul_le hM hm b 0 a
  · calc
      (dilationUnion M I m b a).card
        = (dilationUnion M I m b ((a.val : ZMod M) * 1)).card := by
            rw [ZMod.natCast_zmod_val, mul_one]
      _ ≤ (dilationUnion M I m b 1).card := card_dilationUnion_natCast_mul_le hM hm b a.val 1
      _ = (dilationUnion M I m b (u : ZMod M)).card := (card_dilationUnion_unit hM hm b u).symm

/-- Specialized Cyclic Dilation bounds comparing `a : ZMod M` against `0` and `1`. -/
theorem cyclic_dilation_one {ι : Type*} (M : ℕ) (hM : 0 < M) (I : Finset ι) (m : ι → ℕ)
    (hm : ∀ i ∈ I, m i ∣ M) (b : ι → ℤ) (a : ZMod M) :
    (dilationUnion M I m b 0).card ≤ (dilationUnion M I m b a).card ∧
    (dilationUnion M I m b a).card ≤ (dilationUnion M I m b 1).card := by
  simpa using (cyclic_dilation M hM I m hm b).1 a 1

/-! ### Finite-system Chinese remainder theorem and inclusion-exclusion densities -/

private lemma nat_gcd_lcm_distrib_left (a b c : ℕ) :
    Nat.gcd a (Nat.lcm b c) = Nat.lcm (Nat.gcd a b) (Nat.gcd a c) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  rcases eq_or_ne b 0 with rfl | hb
  · simp only [Nat.lcm_zero_left, Nat.gcd_zero_right]
    exact (Nat.lcm_eq_left (Nat.gcd_dvd_left a c)).symm
  rcases eq_or_ne c 0 with rfl | hc
  · simp only [Nat.lcm_zero_right, Nat.gcd_zero_right]
    exact (Nat.lcm_eq_right (Nat.gcd_dvd_left a b)).symm
  have h1 : Nat.gcd a (Nat.lcm b c) ≠ 0 := Nat.gcd_ne_zero_left ha
  have h2 : Nat.lcm (Nat.gcd a b) (Nat.gcd a c) ≠ 0 :=
    Nat.lcm_ne_zero (Nat.gcd_ne_zero_left ha) (Nat.gcd_ne_zero_left ha)
  refine Nat.eq_of_factorization_eq h1 h2 fun p ↦ ?_
  rw [Nat.factorization_gcd ha (Nat.lcm_ne_zero hb hc),
    Nat.factorization_lcm (Nat.gcd_ne_zero_left ha) (Nat.gcd_ne_zero_left ha),
    Nat.factorization_lcm hb hc, Nat.factorization_gcd ha hb, Nat.factorization_gcd ha hc]
  exact min_max_distrib_left _ _ _

private lemma nat_gcd_finset_lcm_distrib_left {ι : Type*} (a : ℕ) (s : Finset ι)
    (m : ι → ℕ) :
    Nat.gcd a (s.lcm m) = s.lcm (fun d ↦ Nat.gcd a (m d)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert d s _ ih =>
    rw [Finset.lcm_insert, Finset.lcm_insert, _root_.lcm_eq_nat_lcm, _root_.lcm_eq_nat_lcm,
      nat_gcd_lcm_distrib_left, ih]

/-- **Finite-system Chinese Remainder Theorem**: a finite system of congruences
`x ≡ r d [ZMOD m d]` (`d ∈ B`) has a simultaneous integer solution if and only if every pair
`d, e ∈ B` satisfies `r d ≡ r e [ZMOD Nat.gcd (m d) (m e)]`. -/
theorem exists_forall_mem_modEq_iff_pairwise_gcd {ι : Type*} (B : Finset ι) (m : ι → ℕ)
    (r : ι → ℤ) :
    (∃ x : ℤ, ∀ d ∈ B, x ≡ r d [ZMOD m d]) ↔
      ∀ d ∈ B, ∀ e ∈ B, r d ≡ r e [ZMOD Nat.gcd (m d) (m e)] := by
  classical
  constructor
  · rintro ⟨x, hx⟩ d hd e he
    have hxd : x ≡ r d [ZMOD Nat.gcd (m d) (m e)] :=
      (hx d hd).of_dvd (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left (m d) (m e)))
    have hxe : x ≡ r e [ZMOD Nat.gcd (m d) (m e)] :=
      (hx e he).of_dvd (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right (m d) (m e)))
    exact hxd.symm.trans hxe
  · induction B using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨0, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
    | insert a s _ ih =>
      intro H
      have Hs : ∀ d ∈ s, ∀ e ∈ s, r d ≡ r e [ZMOD Nat.gcd (m d) (m e)] := fun d hd e he ↦
        H d (Finset.mem_insert_of_mem hd) e (Finset.mem_insert_of_mem he)
      obtain ⟨x₀, hx₀⟩ := ih Hs
      have hcompat : r a ≡ x₀ [ZMOD Nat.gcd (m a) (s.lcm m)] := by
        rw [nat_gcd_finset_lcm_distrib_left, Int.modEq_iff_dvd, Int.natCast_dvd]
        refine Finset.lcm_dvd fun d hd ↦ ?_
        rw [← Int.natCast_dvd, ← Int.modEq_iff_dvd]
        have had : r a ≡ r d [ZMOD Nat.gcd (m a) (m d)] :=
          H a (Finset.mem_insert_self a s) d (Finset.mem_insert_of_mem hd)
        have hdx₀ : r d ≡ x₀ [ZMOD Nat.gcd (m a) (m d)] :=
          (hx₀ d hd).symm.of_dvd (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right (m a) (m d)))
        exact had.trans hdx₀
      rw [← Int.gcd_natCast_natCast, ← Int.exists_modEq_and_modEq_iff_modEq_gcd] at hcompat
      obtain ⟨x, hxa, hxs⟩ := hcompat
      refine ⟨x, fun d hd ↦ ?_⟩
      rcases Finset.mem_insert.mp hd with rfl | hds
      · exact hxa
      · have hxd : x ≡ x₀ [ZMOD m d] :=
          hxs.of_dvd (Int.natCast_dvd_natCast.mpr (Finset.dvd_lcm hds))
        exact hxd.trans (hx₀ d hds)

/-- When the pairwise gcd compatibility condition fails on `B`, the filtered intersection of
residue classes in `ZMod M` is empty. -/
theorem filter_inter_residueClass_eq_empty {ι : Type*} {M : ℕ} [NeZero M] {B : Finset ι}
    (m : ι → ℕ) (r : ι → ℤ)
    (h : ¬ ∀ d ∈ B, ∀ e ∈ B, r d ≡ r e [ZMOD Nat.gcd (m d) (m e)]) :
    Finset.univ.filter (fun x : ZMod M ↦ ∀ d ∈ B, (x.val : ℤ) ≡ r d [ZMOD m d]) = ∅ := by
  rw [Finset.filter_eq_empty_iff]
  intro x _ hx
  exact h ((exists_forall_mem_modEq_iff_pairwise_gcd B m r).mp ⟨(x.val : ℤ), hx⟩)

/-- When the pairwise gcd compatibility condition holds on `B` and every `m d` divides `M`, the
number of residues `x : ZMod M` satisfying `x.val ≡ r d [ZMOD m d]` for all `d ∈ B` equals
`M / B.lcm m`. -/
theorem card_inter_residueClass_eq_of_pairwise {ι : Type*} {M : ℕ} [NeZero M] {B : Finset ι}
    (m : ι → ℕ) (hm : ∀ d ∈ B, m d ∣ M) (r : ι → ℤ)
    (hr : ∀ d ∈ B, ∀ e ∈ B, r d ≡ r e [ZMOD Nat.gcd (m d) (m e)]) :
    (Finset.univ.filter (fun x : ZMod M ↦ ∀ d ∈ B, (x.val : ℤ) ≡ r d [ZMOD m d])).card =
      M / B.lcm m := by
  obtain ⟨x₀, hx₀⟩ := (exists_forall_mem_modEq_iff_pairwise_gcd B m r).mpr hr
  let L : ℕ := B.lcm m
  have hLM : L ∣ M := Finset.lcm_dvd hm
  have hL_ne : L ≠ 0 := ne_zero_of_dvd_ne_zero (NeZero.ne M) hLM
  have : NeZero L := ⟨hL_ne⟩
  have hfilter :
      Finset.univ.filter (fun x : ZMod M ↦ ∀ d ∈ B, (x.val : ℤ) ≡ r d [ZMOD m d]) =
        Finset.univ.filter (fun x : ZMod M ↦ (x.val : ZMod L) = (x₀ : ZMod L)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hx
      rw [← Int.cast_natCast (R := ZMod L), ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd,
        Int.natCast_dvd]
      refine Finset.lcm_dvd fun d hd ↦ ?_
      rw [← Int.natCast_dvd, ← Int.modEq_iff_dvd]
      exact (hx d hd).trans (hx₀ d hd).symm
    · intro hx d hd
      rw [← Int.cast_natCast (R := ZMod L), ZMod.intCast_eq_intCast_iff] at hx
      exact (hx.of_dvd (Int.natCast_dvd_natCast.mpr (Finset.dvd_lcm hd))).trans (hx₀ d hd)
  rw [hfilter]
  have hcnt := ZMod.mul_card_filter_natCast_val hLM (fun y : ZMod L ↦ y = (x₀ : ZMod L))
  simp only [Finset.filter_eq', Finset.mem_univ, ↓reduceIte, Finset.card_singleton,
    mul_one] at hcnt
  exact Nat.eq_div_of_mul_eq_right hL_ne hcnt

/-- Cardinality of a finite intersection of residue classes in `ZMod M`, equal to `M / B.lcm m`
when pairwise gcd compatibility holds and `0` otherwise. -/
theorem card_inter_residueClass_eq {ι : Type*} {M : ℕ} [NeZero M] {B : Finset ι} (m : ι → ℕ)
    (hm : ∀ d ∈ B, m d ∣ M) (r : ι → ℤ) :
    (Finset.univ.filter (fun x : ZMod M ↦ ∀ d ∈ B, (x.val : ℤ) ≡ r d [ZMOD m d])).card =
      if ∀ d ∈ B, ∀ e ∈ B, r d ≡ r e [ZMOD Nat.gcd (m d) (m e)] then M / B.lcm m else 0 := by
  split_ifs with hr
  · exact card_inter_residueClass_eq_of_pairwise m hm r hr
  · rw [filter_inter_residueClass_eq_empty m r hr, Finset.card_empty]

/-- Cardinality of a finite intersection of zero residue classes `(x.val : ℤ) ≡ 0 [ZMOD m d]`
in `ZMod M` when every `m d` divides `M`. -/
theorem card_inter_residueClass_zero {ι : Type*} {M : ℕ} [NeZero M] {B : Finset ι} (m : ι → ℕ)
    (hm : ∀ d ∈ B, m d ∣ M) :
    (Finset.univ.filter (fun x : ZMod M ↦ ∀ d ∈ B, (x.val : ℤ) ≡ 0 [ZMOD m d])).card =
      M / B.lcm m :=
  card_inter_residueClass_eq_of_pairwise m hm (fun _ ↦ 0) (fun _ _ _ _ ↦ Int.ModEq.rfl)

/-- Inclusion-exclusion density formula for `dilationUnion M I m b 0` over any characteristic-zero
field `K`. -/
theorem card_dilationUnion_zero_eq_inclusion_exclusion {ι : Type*} {M : ℕ} (hM : 0 < M)
    (I : Finset ι) (m : ι → ℕ) (hm : ∀ i ∈ I, m i ∣ M) (b : ι → ℤ) {K : Type*} [Field K]
    [CharZero K] :
    ((dilationUnion M I m b 0).card : K) / M =
      ∑ B ∈ I.powerset.filter Finset.Nonempty, (-1 : K) ^ (B.card + 1) / ((B.lcm m : ℕ) : K) := by
  have : NeZero M := ⟨hM.ne'⟩
  let S : ι → Finset (ZMod M) := fun i ↦
    Finset.univ.filter (fun x : ZMod M ↦ (x.val : ℤ) ≡ 0 [ZMOD m i])
  have hU : dilationUnion M I m b 0 = I.biUnion S := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_dilationUnion_zero hM, S]
  have hie := Finset.inclusion_exclusion_card_biUnion I S
  rw [← hU] at hie
  have hie' : ((dilationUnion M I m b 0).card : ℤ) =
      ∑ B ∈ I.powerset.filter Finset.Nonempty, (-1 : ℤ) ^ (B.card + 1) *
        ((Finset.univ.filter (fun x : ZMod M ↦ ∀ d ∈ B, (x.val : ℤ) ≡ 0 [ZMOD m d])).card :
          ℤ) := by
    rw [hie, ← Finset.sum_attach (I.powerset.filter Finset.Nonempty) (fun B ↦
      (-1 : ℤ) ^ (B.card + 1) *
        ((Finset.univ.filter (fun x : ZMod M ↦ ∀ d ∈ B, (x.val : ℤ) ≡ 0 [ZMOD m d])).card : ℤ))]
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    refine congrArg (fun T : Finset (ZMod M) ↦ (-1 : ℤ) ^ (B.1.card + 1) * (T.card : ℤ)) ?_
    ext x
    simp only [Finset.mem_inf', Finset.mem_filter, Finset.mem_univ, true_and, S]
  have hieK := congrArg (Int.cast : ℤ → K) hie'
  push_cast at hieK
  have hM0 : (M : K) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [hieK, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun B hB ↦ ?_
  obtain ⟨hBI, _⟩ := Finset.mem_filter.mp hB
  have hBI' : B ⊆ I := Finset.mem_powerset.mp hBI
  have hmB : ∀ d ∈ B, m d ∣ M := fun d hd ↦ hm d (hBI' hd)
  have hL_dvd : B.lcm m ∣ M := Finset.lcm_dvd hmB
  have hL_ne : B.lcm m ≠ 0 := ne_zero_of_dvd_ne_zero hM.ne' hL_dvd
  have hL0 : ((B.lcm m : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr hL_ne
  rw [card_inter_residueClass_zero m hmB, Nat.cast_div hL_dvd hL0, mul_assoc,
    ← div_eq_mul_inv ((M : K) / _), div_div, mul_comm ((B.lcm m : ℕ) : K), ← div_div,
    div_self hM0, one_div, div_eq_mul_inv]

/-- Inclusion-exclusion density formula for `dilationUnion M I m b 1` over any characteristic-zero
field `K`, incorporating the pairwise CRT compatibility condition. -/
theorem card_dilationUnion_one_eq_inclusion_exclusion {ι : Type*} {M : ℕ} (hM : 0 < M)
    (I : Finset ι) (m : ι → ℕ) (hm : ∀ i ∈ I, m i ∣ M) (b : ι → ℤ) {K : Type*} [Field K]
    [CharZero K] :
    ((dilationUnion M I m b 1).card : K) / M =
      ∑ B ∈ I.powerset.filter Finset.Nonempty, (-1 : K) ^ (B.card + 1) *
        (if ∀ d ∈ B, ∀ e ∈ B, b d ≡ b e [ZMOD Nat.gcd (m d) (m e)] then
          1 / ((B.lcm m : ℕ) : K) else 0) := by
  have : NeZero M := ⟨hM.ne'⟩
  let S : ι → Finset (ZMod M) := fun i ↦
    Finset.univ.filter (fun x : ZMod M ↦ (x.val : ℤ) ≡ b i [ZMOD m i])
  have hU : dilationUnion M I m b 1 = I.biUnion S := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_dilationUnion_one hM hm, S]
  have hie := Finset.inclusion_exclusion_card_biUnion I S
  rw [← hU] at hie
  have hie' : ((dilationUnion M I m b 1).card : ℤ) =
      ∑ B ∈ I.powerset.filter Finset.Nonempty, (-1 : ℤ) ^ (B.card + 1) *
        ((Finset.univ.filter (fun x : ZMod M ↦
          ∀ d ∈ B, (x.val : ℤ) ≡ b d [ZMOD m d])).card : ℤ) := by
    rw [hie, ← Finset.sum_attach (I.powerset.filter Finset.Nonempty) (fun B ↦
      (-1 : ℤ) ^ (B.card + 1) *
        ((Finset.univ.filter (fun x : ZMod M ↦ ∀ d ∈ B, (x.val : ℤ) ≡ b d [ZMOD m d])).card : ℤ))]
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    refine congrArg (fun T : Finset (ZMod M) ↦ (-1 : ℤ) ^ (B.1.card + 1) * (T.card : ℤ)) ?_
    ext x
    simp only [Finset.mem_inf', Finset.mem_filter, Finset.mem_univ, true_and, S]
  have hieK := congrArg (Int.cast : ℤ → K) hie'
  push_cast at hieK
  have hM0 : (M : K) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [hieK, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun B hB ↦ ?_
  obtain ⟨hBI, _⟩ := Finset.mem_filter.mp hB
  have hBI' : B ⊆ I := Finset.mem_powerset.mp hBI
  have hmB : ∀ d ∈ B, m d ∣ M := fun d hd ↦ hm d (hBI' hd)
  have hL_dvd : B.lcm m ∣ M := Finset.lcm_dvd hmB
  have hL_ne : B.lcm m ≠ 0 := ne_zero_of_dvd_ne_zero hM.ne' hL_dvd
  have hL0 : ((B.lcm m : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr hL_ne
  rw [card_inter_residueClass_eq m hmB b]
  split_ifs
  · rw [Nat.cast_div hL_dvd hL0, mul_assoc, ← div_eq_mul_inv ((M : K) / _), div_div,
      mul_comm ((B.lcm m : ℕ) : K), ← div_div, div_self hM0, one_div]
  · simp

/-- Inclusion-exclusion density inequality: for any finite family of positive moduli `m i`
(`i ∈ I`) and residues `b i : ℤ`, the zero-shift inclusion-exclusion sum is at most the
CRT-filtered inclusion-exclusion sum in any ordered field `K`. -/
theorem inclusion_exclusion_zero_le_one {ι : Type*} (I : Finset ι) {m : ι → ℕ}
    (hm : ∀ i ∈ I, 0 < m i) (b : ι → ℤ) {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] :
    (∑ B ∈ I.powerset.filter Finset.Nonempty, (-1 : K) ^ (B.card + 1) / ((B.lcm m : ℕ) : K)) ≤
      ∑ B ∈ I.powerset.filter Finset.Nonempty, (-1 : K) ^ (B.card + 1) *
        (if ∀ d ∈ B, ∀ e ∈ B, b d ≡ b e [ZMOD Nat.gcd (m d) (m e)] then
          1 / ((B.lcm m : ℕ) : K) else 0) := by
  let M : ℕ := I.lcm m
  have hM_ne : M ≠ 0 := by
    rw [Finset.lcm_ne_zero_iff]
    exact fun i hi ↦ (hm i hi).ne'
  have hM : 0 < M := Nat.pos_of_ne_zero hM_ne
  have hmM : ∀ i ∈ I, m i ∣ M := fun i hi ↦ Finset.dvd_lcm hi
  rw [← card_dilationUnion_zero_eq_inclusion_exclusion hM I m hmM b,
    ← card_dilationUnion_one_eq_inclusion_exclusion hM I m hmM b]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg M)
  exact Nat.cast_le.mpr (cyclic_dilation_one M hM I m hmM b 0).2

end Papers.arxiv_2609_24412

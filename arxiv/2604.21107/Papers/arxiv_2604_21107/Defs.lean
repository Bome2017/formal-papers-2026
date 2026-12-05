module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cody Baker, Moshe Cohen, Henry Dam, Rebecca
   Felber, Neal Madras, Ritvik Saha, Daisy Thackrah, "A central limit theorem for the signatures
   of 2-bridge knots", arXiv:2604.21107, https://arxiv.org/abs/2604.21107. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.KnotTheory.SeifertMatrix.TwoBridge
public import Papers.arxiv_2604_21107.BinomialCLT
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Int.Interval

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice

/-!
# Canonical Two-Bridge Knot Sets, Quotients, and Signature Counts

This module defines the finite sets of even continued fraction representations of two-bridge knots
at fixed crossing number `c`, the reversal involution and palindromes, the unoriented and chiral
quotients, the canonical Seifert-matrix signature, and the exact and cumulative signature counting
functions used throughout the formalization, proved entirely under standard Lean axioms:

1. Signed even continued fractions `SignedEvenCF`, crossing-number bounds on length and entry size,
   and finiteness of the fixed-crossing sets.
2. The finite sets `twoBridgeSet` (`T(c)`) and `signedTwoBridgeSet` (`T±(c)`), together with the
   bijection `twoBridgeSetEquivSchubert` to Schubert normal form parameters.
3. The canonical reversal involution `revInv` and palindrome subset `twoBridgePalindromes`
   (`T_p(c)`).
4. The unoriented quotient `TwoBridgeKnot` / `twoBridgeK` (`K(c)`) and the Burnside identity
   `two_mul_card_twoBridgeK`.
5. The chiral quotient `ChiralTwoBridgeKnot` / `twoBridgeChiralK` (`K_chiral(c)`).
6. The canonical Seifert-matrix signature `knotSig`, its signed and quotient counterparts
   `signedKnotSig`, `chiralKnotSig`, and `absKnotSig`, and parity/reversal identities.
7. Exact and cumulative signature counts (`sigCount`, `palSigCount`, `cumSigCount`,
   `palCumSigCount`, `avgKnotSigCount`, `avgKnotCumSigCount`, `chiralKnotSigCount`,
   `chiralKnotCumSigCount`, `absKnotCumSigCount`) and their summation, monotonicity, and parity
   identities.
-/

public section

namespace Papers.arxiv_2604_21107

open KnotTheory.TwoBridge

/-! ### 1. Signed Even Continued Fractions and Crossing Bounds -/

/-- Subtype of nonzero even continued fractions (with unrestricted head sign). -/
abbrev SignedEvenCF : Type :=
  { b : List ℤ // KnotTheory.TwoBridge.IsNonzeroEvenCF b }

private theorem sum_two_natAbs_eq (b : List ℤ) :
    (b.map (fun x ↦ 2 * x.natAbs)).sum = 2 * (b.map Int.natAbs).sum := by
  induction b with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

private theorem length_le_sum_natAbs {b : List ℤ} (hb : ∀ x ∈ b, x ≠ 0) :
    b.length ≤ (b.map Int.natAbs).sum := by
  induction b with
  | nil => simp
  | cons a t ih =>
    have ha : a ≠ 0 := hb a (List.mem_cons_self ..)
    have ht : ∀ x ∈ t, x ≠ 0 := fun x hx ↦ hb x (List.mem_cons_of_mem a hx)
    have h1 : 1 ≤ a.natAbs := Int.natAbs_pos.mpr ha
    have hih := ih ht
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

/-- A nonempty nonzero list `b` has crossing number at least `b.length + 1`. -/
theorem length_add_one_le_evenCFCrossing {b : List ℤ} (hne : b ≠ []) (hb : ∀ x ∈ b, x ≠ 0) :
    b.length + 1 ≤ KnotTheory.TwoBridge.evenCFCrossing b := by
  rw [evenCFCrossing_def, sum_two_natAbs_eq]
  have hlen : b.length ≤ (b.map Int.natAbs).sum := length_le_sum_natAbs hb
  have hadj : evenCFSameSignAdj b ≤ b.length - 1 := evenCFSameSignAdj_le_length_pred b
  have hpos : 1 ≤ b.length := List.length_pos_of_ne_nil hne
  omega

/-- Every entry `x` of a nonzero list `b` satisfies `|x| ≤ evenCFCrossing b`. -/
theorem natAbs_le_evenCFCrossing {b : List ℤ} (hb : ∀ x ∈ b, x ≠ 0) {x : ℤ} (hx : x ∈ b) :
    x.natAbs ≤ KnotTheory.TwoBridge.evenCFCrossing b := by
  rw [evenCFCrossing_def, sum_two_natAbs_eq]
  have hmem : x.natAbs ≤ (b.map Int.natAbs).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem (f := Int.natAbs) hx)
  have hlen : b.length ≤ (b.map Int.natAbs).sum := length_le_sum_natAbs hb
  have hadj : evenCFSameSignAdj b ≤ b.length - 1 := evenCFSameSignAdj_le_length_pred b
  omega

private theorem finite_lists_length_le {α : Type*} {s : Set α} (hs : s.Finite) :
    ∀ n : ℕ, { l : List α | l.length ≤ n ∧ ∀ x ∈ l, x ∈ s }.Finite
  | 0 => by
    refine (Set.finite_singleton ([] : List α)).subset ?_
    rintro l ⟨hlen, _⟩
    exact Set.mem_singleton_iff.mpr (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen))
  | n + 1 => by
    have hih := finite_lists_length_le hs n
    have hfin : ({([] : List α)} ∪
        (fun p : α × List α ↦ p.1 :: p.2) ''
          (s ×ˢ { l : List α | l.length ≤ n ∧ ∀ x ∈ l, x ∈ s })).Finite :=
      (Set.finite_singleton []).union ((hs.prod hih).image _)
    refine hfin.subset ?_
    rintro (_ | ⟨a, t⟩) ⟨hlen, hmem⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨(a, t), ⟨hmem a (List.mem_cons_self ..), ?_, ?_⟩, rfl⟩
      · exact Nat.le_of_succ_le_succ hlen
      · exact fun x hx ↦ hmem x (List.mem_cons_of_mem a hx)

private theorem finite_nonzero_lists_crossing (c : ℕ) :
    { b : List ℤ | b ≠ [] ∧ (∀ x ∈ b, x ≠ 0) ∧ evenCFCrossing b = c }.Finite := by
  have hIcc : ((Finset.Icc (-(c : ℤ)) (c : ℤ) : Finset ℤ) : Set ℤ).Finite :=
    Finset.finite_toSet _
  refine (finite_lists_length_le hIcc c).subset ?_
  rintro b ⟨hne, hnz, hcross⟩
  refine ⟨?_, ?_⟩
  · have h := length_add_one_le_evenCFCrossing hne hnz
    omega
  · intro x hx
    have h := natAbs_le_evenCFCrossing hnz hx
    rw [hcross] at h
    rw [Finset.mem_coe, Finset.mem_Icc]
    have hle : (x.natAbs : ℤ) ≤ (c : ℤ) := Int.ofNat_le.mpr h
    exact ⟨by omega, by omega⟩

/-- The set of positive-head even continued fractions with crossing number `c` is finite. -/
theorem finite_twoBridgeSet_set (c : ℕ) :
    { b : KnotTheory.TwoBridge.PosHeadEvenCF |
        KnotTheory.TwoBridge.evenCFCrossing b.val = c }.Finite := by
  refine ((finite_nonzero_lists_crossing c).preimage Subtype.val_injective.injOn).subset ?_
  intro b hb
  exact ⟨b.property.ne_nil, fun x hx ↦ b.property.mem_ne_zero hx, hb⟩

/-- The set of signed nonzero even continued fractions with crossing number `c` is finite. -/
theorem finite_signedTwoBridgeSet_set (c : ℕ) :
    { b : SignedEvenCF | KnotTheory.TwoBridge.evenCFCrossing b.val = c }.Finite := by
  refine ((finite_nonzero_lists_crossing c).preimage Subtype.val_injective.injOn).subset ?_
  intro b hb
  rcases isNonzeroEvenCF_iff.mp b.property with ⟨_, hne, hnz⟩
  exact ⟨hne, hnz, hb⟩

/-! ### 2. Finite Sets `T(c)` and `T±(c)` and Schubert Equivalence -/

/-- The finite set `T(c)` of positive-head even continued fractions of crossing number `c`. -/
noncomputable def twoBridgeSet (c : ℕ) : Finset KnotTheory.TwoBridge.PosHeadEvenCF :=
  (finite_twoBridgeSet_set c).toFinset

/-- Definitional characterization of `twoBridgeSet`. -/
theorem twoBridgeSet_def (c : ℕ) :
    twoBridgeSet c = (finite_twoBridgeSet_set c).toFinset := by
  rfl

/-- Membership characterization for `twoBridgeSet c`. -/
@[simp]
theorem mem_twoBridgeSet_iff {c : ℕ} {b : KnotTheory.TwoBridge.PosHeadEvenCF} :
    b ∈ twoBridgeSet c ↔ KnotTheory.TwoBridge.evenCFCrossing b.val = c := by
  simp [twoBridgeSet]

/-- Every positive-head even continued fraction has crossing number at least `3`, so `T(c) = ∅`
for `c < 3`. -/
theorem twoBridgeSet_eq_empty_of_lt_three {c : ℕ} (hc : c < 3) : twoBridgeSet c = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro b hb
  have hcross : evenCFCrossing b.val = c := mem_twoBridgeSet_iff.mp hb
  have hlen := length_add_one_le_evenCFCrossing b.property.ne_nil
    (fun x hx ↦ b.property.mem_ne_zero hx)
  have hpos : 0 < b.val.length := List.length_pos_of_ne_nil b.property.ne_nil
  rcases b.property.even_length with ⟨k, hk⟩
  omega

/-- Canonical bijection between `T(c)` and Schubert normal form parameters with Euclidean crossing
sum `c`. -/
noncomputable def twoBridgeSetEquivSchubert (c : ℕ) :
    { b // b ∈ twoBridgeSet c } ≃
      { s : KnotTheory.TwoBridge.SchubertParam //
          KnotTheory.TwoBridge.cfCrossingSum s.p s.r = c } where
  toFun b := ⟨evenCFToSchubert b.1, by
    rw [cfCrossingSum_evenCFToSchubert]
    exact mem_twoBridgeSet_iff.mp b.2⟩
  invFun s := ⟨schubertToEvenCF s.1, by
    rw [mem_twoBridgeSet_iff, ← cfCrossingSum_evenCFToSchubert,
      evenCFToSchubert_schubertToEvenCF]
    exact s.2⟩
  left_inv b := Subtype.ext (schubertToEvenCF_evenCFToSchubert b.1)
  right_inv s := Subtype.ext (evenCFToSchubert_schubertToEvenCF s.1)

/-- Action of `twoBridgeSetEquivSchubert` on underlying Schubert parameters. -/
@[simp]
theorem twoBridgeSetEquivSchubert_apply_val (c : ℕ) (b : { b // b ∈ twoBridgeSet c }) :
    (twoBridgeSetEquivSchubert c b).1 = KnotTheory.TwoBridge.evenCFToSchubert b.1 := by
  rfl

/-- Inverse action of `twoBridgeSetEquivSchubert` on underlying even continued fractions. -/
@[simp]
theorem twoBridgeSetEquivSchubert_symm_apply_val (c : ℕ)
    (s : { s : KnotTheory.TwoBridge.SchubertParam //
        KnotTheory.TwoBridge.cfCrossingSum s.p s.r = c }) :
    ((twoBridgeSetEquivSchubert c).symm s).1 = KnotTheory.TwoBridge.schubertToEvenCF s.1 := by
  rfl

/-- The finite set `T±(c)` of signed nonzero even continued fractions of crossing number `c`. -/
noncomputable def signedTwoBridgeSet (c : ℕ) : Finset SignedEvenCF :=
  (finite_signedTwoBridgeSet_set c).toFinset

/-- Definitional characterization of `signedTwoBridgeSet`. -/
theorem signedTwoBridgeSet_def (c : ℕ) :
    signedTwoBridgeSet c = (finite_signedTwoBridgeSet_set c).toFinset := by
  rfl

/-- Membership characterization for `signedTwoBridgeSet c`. -/
@[simp]
theorem mem_signedTwoBridgeSet_iff {c : ℕ} {b : SignedEvenCF} :
    b ∈ signedTwoBridgeSet c ↔ KnotTheory.TwoBridge.evenCFCrossing b.val = c := by
  simp [signedTwoBridgeSet]

/-- Every signed nonzero even continued fraction has crossing number at least `3`, so `T±(c) = ∅`
for `c < 3`. -/
theorem signedTwoBridgeSet_eq_empty_of_lt_three {c : ℕ} (hc : c < 3) :
    signedTwoBridgeSet c = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro b hb
  have hcross : evenCFCrossing b.val = c := mem_signedTwoBridgeSet_iff.mp hb
  rcases isNonzeroEvenCF_iff.mp b.property with ⟨⟨k, hk⟩, hne, hnz⟩
  have hlen := length_add_one_le_evenCFCrossing hne hnz
  have hpos : 0 < b.val.length := List.length_pos_of_ne_nil hne
  omega

/-! ### 3. Canonical Reversal Involution and Palindromes `T_p(c)` -/

/-- Canonical reversal involution on positive-head even continued fractions. -/
def revInv (b : KnotTheory.TwoBridge.PosHeadEvenCF) : KnotTheory.TwoBridge.PosHeadEvenCF :=
  ⟨KnotTheory.TwoBridge.evenCFRev b.val,
    KnotTheory.TwoBridge.isPosHeadEvenCF_evenCFRev b.property⟩

/-- Underlying list of `revInv b`. -/
@[simp]
theorem revInv_val (b : KnotTheory.TwoBridge.PosHeadEvenCF) :
    (revInv b).val = KnotTheory.TwoBridge.evenCFRev b.val := by
  rfl

/-- `revInv` is an involution. -/
@[simp]
theorem revInv_revInv (b : KnotTheory.TwoBridge.PosHeadEvenCF) : revInv (revInv b) = b :=
  Subtype.ext (evenCFRev_evenCFRev b.property)

/-- `revInv` is involutive as a function. -/
theorem revInv_involutive : Function.Involutive revInv :=
  revInv_revInv

/-- `revInv` is injective. -/
theorem revInv_injective : Function.Injective revInv :=
  revInv_involutive.injective

/-- `revInv` preserves the crossing number. -/
theorem evenCFCrossing_revInv (b : KnotTheory.TwoBridge.PosHeadEvenCF) :
    KnotTheory.TwoBridge.evenCFCrossing (revInv b).val =
      KnotTheory.TwoBridge.evenCFCrossing b.val := by
  rw [revInv_val, evenCFCrossing_evenCFRev]

/-- `revInv` preserves membership in `twoBridgeSet c`. -/
theorem revInv_mem_twoBridgeSet_iff {c : ℕ} {b : KnotTheory.TwoBridge.PosHeadEvenCF} :
    revInv b ∈ twoBridgeSet c ↔ b ∈ twoBridgeSet c := by
  rw [mem_twoBridgeSet_iff, mem_twoBridgeSet_iff, evenCFCrossing_revInv]

/-- The finite set `T_p(c)` of palindromic elements of `T(c)` (fixed points of `revInv`). -/
noncomputable def twoBridgePalindromes (c : ℕ) : Finset KnotTheory.TwoBridge.PosHeadEvenCF :=
  (twoBridgeSet c).filter (fun b ↦ revInv b = b)

/-- Definitional characterization of `twoBridgePalindromes`. -/
theorem twoBridgePalindromes_def (c : ℕ) :
    twoBridgePalindromes c = (twoBridgeSet c).filter (fun b ↦ revInv b = b) := by
  rfl

/-- Membership characterization for `twoBridgePalindromes c`. -/
@[simp]
theorem mem_twoBridgePalindromes_iff {c : ℕ} {b : KnotTheory.TwoBridge.PosHeadEvenCF} :
    b ∈ twoBridgePalindromes c ↔
      KnotTheory.TwoBridge.evenCFCrossing b.val = c ∧ revInv b = b := by
  simp [twoBridgePalindromes]

/-- Palindromes of crossing number `c` form a subset of `T(c)`. -/
theorem twoBridgePalindromes_subset (c : ℕ) : twoBridgePalindromes c ⊆ twoBridgeSet c :=
  Finset.filter_subset _ _

/-! ### 4. Unoriented Quotient `K(c)` and Burnside Identity -/

/-- Equivalence relation identifying positive-head even continued fractions under `revInv`. -/
def twoBridgeSetoid : Setoid KnotTheory.TwoBridge.PosHeadEvenCF where
  r b₁ b₂ := b₁ = b₂ ∨ b₁ = revInv b₂
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := by
        rintro b₁ b₂ (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr (revInv_revInv b₂).symm
      trans := by
        rintro b₁ b₂ b₃ (rfl | rfl) (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inr rfl
        · exact Or.inl (revInv_revInv b₃) }

/-- Relation characterization for `twoBridgeSetoid`. -/
theorem twoBridgeSetoid_r_iff {b₁ b₂ : KnotTheory.TwoBridge.PosHeadEvenCF} :
    twoBridgeSetoid.r b₁ b₂ ↔ b₁ = b₂ ∨ b₁ = revInv b₂ := by
  rfl

/-- Decidability of the equivalence relation `twoBridgeSetoid.r`. -/
instance instDecidableRelTwoBridgeSetoid : DecidableRel twoBridgeSetoid.r :=
  fun b₁ b₂ ↦ decidable_of_iff (b₁ = b₂ ∨ b₁ = revInv b₂) twoBridgeSetoid_r_iff.symm

/-- Unoriented unchirally identified two-bridge knots (up to mirror image). -/
abbrev TwoBridgeKnot : Type :=
  Quotient twoBridgeSetoid

/-- Equality criterion in the quotient `TwoBridgeKnot`. -/
theorem twoBridgeKnot_mk_eq_iff {b₁ b₂ : KnotTheory.TwoBridge.PosHeadEvenCF} :
    Quotient.mk twoBridgeSetoid b₁ = Quotient.mk twoBridgeSetoid b₂ ↔
      b₁ = b₂ ∨ b₁ = revInv b₂ := by
  exact Quotient.eq (r := twoBridgeSetoid)

/-- The finite set `K(c)` of unoriented two-bridge knots of crossing number `c`. -/
noncomputable def twoBridgeK (c : ℕ) : Finset TwoBridgeKnot :=
  (twoBridgeSet c).image (Quotient.mk twoBridgeSetoid)

/-- Definitional characterization of `twoBridgeK`. -/
theorem twoBridgeK_def (c : ℕ) :
    twoBridgeK c = (twoBridgeSet c).image (Quotient.mk twoBridgeSetoid) := by
  rfl

/-- Membership characterization for `twoBridgeK c`. -/
theorem mem_twoBridgeK_iff {c : ℕ} {K : TwoBridgeKnot} :
    K ∈ twoBridgeK c ↔ ∃ b ∈ twoBridgeSet c, Quotient.mk twoBridgeSetoid b = K := by
  rw [twoBridgeK_def]
  simp

/-- Burnside orbit-counting identity: `2 |K(c)| = |T(c)| + |T_p(c)|`. -/
theorem two_mul_card_twoBridgeK (c : ℕ) :
    2 * (twoBridgeK c).card = (twoBridgeSet c).card + (twoBridgePalindromes c).card := by
  have hT : (twoBridgeSet c).card = ∑ K ∈ twoBridgeK c,
      ((twoBridgeSet c).filter (fun b ↦ Quotient.mk twoBridgeSetoid b = K)).card :=
    Finset.card_eq_sum_card_fiberwise (fun b hb ↦ mem_twoBridgeK_iff.mpr ⟨b, hb, rfl⟩)
  have hP : (twoBridgePalindromes c).card = ∑ K ∈ twoBridgeK c,
      ((twoBridgePalindromes c).filter (fun b ↦ Quotient.mk twoBridgeSetoid b = K)).card :=
    Finset.card_eq_sum_card_fiberwise (fun b hb ↦
      mem_twoBridgeK_iff.mpr ⟨b, twoBridgePalindromes_subset c hb, rfl⟩)
  rw [hT, hP, ← Finset.sum_add_distrib]
  have hterm : ∀ K ∈ twoBridgeK c,
      ((twoBridgeSet c).filter (fun b ↦ Quotient.mk twoBridgeSetoid b = K)).card +
      ((twoBridgePalindromes c).filter (fun b ↦ Quotient.mk twoBridgeSetoid b = K)).card = 2 := by
    intro K hK
    rcases mem_twoBridgeK_iff.mp hK with ⟨b₀, hb₀, rfl⟩
    have hrev_mem : revInv b₀ ∈ twoBridgeSet c := revInv_mem_twoBridgeSet_iff.mpr hb₀
    have hfiber : (twoBridgeSet c).filter
        (fun b ↦ Quotient.mk twoBridgeSetoid b = Quotient.mk twoBridgeSetoid b₀) =
        {b₀, revInv b₀} := by
      ext b
      simp only [Finset.mem_filter, twoBridgeKnot_mk_eq_iff, Finset.mem_insert,
        Finset.mem_singleton]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨by rcases h with rfl | rfl; exacts [hb₀, hrev_mem], h⟩⟩
    rw [hfiber]
    by_cases hfix : revInv b₀ = b₀
    · have hpair : ({b₀, revInv b₀} : Finset PosHeadEvenCF) = {b₀} := by simp [hfix]
      have hpal : (twoBridgePalindromes c).filter
          (fun b ↦ Quotient.mk twoBridgeSetoid b = Quotient.mk twoBridgeSetoid b₀) = {b₀} := by
        ext b
        simp only [Finset.mem_filter, mem_twoBridgePalindromes_iff, twoBridgeKnot_mk_eq_iff,
          Finset.mem_singleton, hfix, or_self]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨h ▸ mem_twoBridgeSet_iff.mp hb₀, h ▸ hfix⟩, h⟩⟩
      rw [hpair, hpal]
      simp
    · have hne : b₀ ≠ revInv b₀ := fun h ↦ hfix h.symm
      have hpal : (twoBridgePalindromes c).filter
          (fun b ↦ Quotient.mk twoBridgeSetoid b = Quotient.mk twoBridgeSetoid b₀) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro b hb heq
        have hbfix : revInv b = b := (mem_twoBridgePalindromes_iff.mp hb).2
        rcases twoBridgeKnot_mk_eq_iff.mp heq with rfl | rfl
        · exact hfix hbfix
        · exact hne (by simpa using hbfix)
      rw [hpal, Finset.card_pair hne, Finset.card_empty]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]

/-! ### 5. Chiral Quotient `K_chiral(c)` -/

/-- Reversal involution on signed nonzero even continued fractions. -/
def signedRev (b : SignedEvenCF) : SignedEvenCF :=
  ⟨b.val.reverse, by
    rcases isNonzeroEvenCF_iff.mp b.property with ⟨heven, hne, hnz⟩
    rw [isNonzeroEvenCF_iff]
    exact ⟨by simpa using heven, List.reverse_ne_nil_iff.mpr hne,
      fun x hx ↦ hnz x (List.mem_reverse.mp hx)⟩⟩

/-- Underlying list of `signedRev b`. -/
@[simp]
theorem signedRev_val (b : SignedEvenCF) : (signedRev b).val = b.val.reverse := by
  rfl

/-- `signedRev` is an involution. -/
@[simp]
theorem signedRev_signedRev (b : SignedEvenCF) : signedRev (signedRev b) = b :=
  Subtype.ext (List.reverse_reverse b.val)

/-- `signedRev` is involutive as a function. -/
theorem signedRev_involutive : Function.Involutive signedRev :=
  signedRev_signedRev

/-- `signedRev` is injective. -/
theorem signedRev_injective : Function.Injective signedRev :=
  signedRev_involutive.injective

/-- `signedRev` preserves the crossing number. -/
theorem evenCFCrossing_signedRev (b : SignedEvenCF) :
    KnotTheory.TwoBridge.evenCFCrossing (signedRev b).val =
      KnotTheory.TwoBridge.evenCFCrossing b.val := by
  rw [signedRev_val, evenCFCrossing_reverse]

/-- Equivalence relation identifying signed nonzero even continued fractions under reversal. -/
def chiralSetoid : Setoid SignedEvenCF where
  r b₁ b₂ := b₁ = b₂ ∨ b₁ = signedRev b₂
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := by
        rintro b₁ b₂ (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr (signedRev_signedRev b₂).symm
      trans := by
        rintro b₁ b₂ b₃ (rfl | rfl) (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inr rfl
        · exact Or.inl (signedRev_signedRev b₃) }

/-- Relation characterization for `chiralSetoid`. -/
theorem chiralSetoid_r_iff {b₁ b₂ : SignedEvenCF} :
    chiralSetoid.r b₁ b₂ ↔ b₁ = b₂ ∨ b₁ = signedRev b₂ := by
  rfl

/-- Decidability of the equivalence relation `chiralSetoid.r`. -/
instance instDecidableRelChiralSetoid : DecidableRel chiralSetoid.r :=
  fun b₁ b₂ ↦ decidable_of_iff (b₁ = b₂ ∨ b₁ = signedRev b₂) chiralSetoid_r_iff.symm

/-- Chiral two-bridge knots (distinguishing a knot from its mirror image). -/
abbrev ChiralTwoBridgeKnot : Type :=
  Quotient chiralSetoid

/-- Equality criterion in the quotient `ChiralTwoBridgeKnot`. -/
theorem chiralTwoBridgeKnot_mk_eq_iff {b₁ b₂ : SignedEvenCF} :
    Quotient.mk chiralSetoid b₁ = Quotient.mk chiralSetoid b₂ ↔
      b₁ = b₂ ∨ b₁ = signedRev b₂ := by
  exact Quotient.eq (r := chiralSetoid)

/-- The finite set `K_chiral(c)` of chiral two-bridge knots of crossing number `c`. -/
noncomputable def twoBridgeChiralK (c : ℕ) : Finset ChiralTwoBridgeKnot :=
  (signedTwoBridgeSet c).image (Quotient.mk chiralSetoid)

/-- Definitional characterization of `twoBridgeChiralK`. -/
theorem twoBridgeChiralK_def (c : ℕ) :
    twoBridgeChiralK c = (signedTwoBridgeSet c).image (Quotient.mk chiralSetoid) := by
  rfl

/-- Membership characterization for `twoBridgeChiralK c`. -/
theorem mem_twoBridgeChiralK_iff {c : ℕ} {K : ChiralTwoBridgeKnot} :
    K ∈ twoBridgeChiralK c ↔ ∃ b ∈ signedTwoBridgeSet c, Quotient.mk chiralSetoid b = K := by
  rw [twoBridgeChiralK_def]
  simp

/-! ### 6. Canonical Seifert Matrix Signature -/

private theorem even_sum_sign_add_length {b : List ℤ} (hb : ∀ x ∈ b, x ≠ 0) :
    Even ((b.map Int.sign).sum + (b.length : ℤ)) := by
  induction b with
  | nil => simp
  | cons a t ih =>
    have ha : a ≠ 0 := hb a (List.mem_cons_self ..)
    have ht : ∀ x ∈ t, x ≠ 0 := fun x hx ↦ hb x (List.mem_cons_of_mem a hx)
    rcases ih ht with ⟨m, hm⟩
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    rcases lt_or_gt_of_ne ha with hneg | hpos
    · rw [Int.sign_eq_neg_one_of_neg hneg]
      exact ⟨m, by omega⟩
    · rw [Int.sign_eq_one_of_pos hpos]
      exact ⟨m + 1, by omega⟩

private theorem even_evenCFSignature {b : List ℤ} (heven : Even b.length)
    (hb : ∀ x ∈ b, x ≠ 0) : Even (evenCFSignature b) := by
  rw [evenCFSignature_def]
  rcases even_sum_sign_add_length hb with ⟨m, hm⟩
  rcases heven with ⟨k, hk⟩
  exact ⟨m - k, by omega⟩

private theorem natAbs_evenCFSignature_le_length (b : List ℤ) :
    (evenCFSignature b).natAbs ≤ b.length := by
  rw [evenCFSignature_def]
  induction b with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have hsign : (Int.sign a).natAbs ≤ 1 := by
      rcases lt_trichotomy a 0 with hneg | rfl | hpos
      · rw [Int.sign_eq_neg_one_of_neg hneg]; decide
      · rw [Int.sign_zero]; decide
      · rw [Int.sign_eq_one_of_pos hpos]; decide
    have htri := Int.natAbs_add_le (Int.sign a) (t.map Int.sign).sum
    omega

/-- Canonical signature of a positive-head even continued fraction, defined as the Sylvester
signature of its real Seifert matrix `V + Vᵀ`. -/
noncomputable def knotSig (b : KnotTheory.TwoBridge.PosHeadEvenCF) : ℤ :=
  Matrix.signature ((KnotTheory.TwoBridge.evenCFSeifertMatrix b.val).map (Int.cast : ℤ → ℝ))

/-- Definitional characterization of `knotSig`. -/
theorem knotSig_def (b : KnotTheory.TwoBridge.PosHeadEvenCF) :
    knotSig b =
      Matrix.signature
        ((KnotTheory.TwoBridge.evenCFSeifertMatrix b.val).map (Int.cast : ℤ → ℝ)) := by
  rfl

/-- `knotSig` equals the combinatorial sign-sum `evenCFSignature`. -/
theorem knotSig_eq_evenCFSignature (b : KnotTheory.TwoBridge.PosHeadEvenCF) :
    knotSig b = KnotTheory.TwoBridge.evenCFSignature b.val := by
  rw [knotSig_def]
  exact signature_evenCFSeifertMatrix (𝕜 := ℝ) (fun x hx ↦ b.property.mem_ne_zero hx)

/-- The knot signature of every two-bridge knot is even. -/
theorem knotSig_even (b : KnotTheory.TwoBridge.PosHeadEvenCF) : Even (knotSig b) := by
  rw [knotSig_eq_evenCFSignature]
  exact even_evenCFSignature b.property.even_length (fun x hx ↦ b.property.mem_ne_zero hx)

/-- The absolute value of `knotSig b` is bounded by the crossing number. -/
theorem natAbs_knotSig_le_crossing (b : KnotTheory.TwoBridge.PosHeadEvenCF) :
    (knotSig b).natAbs ≤ KnotTheory.TwoBridge.evenCFCrossing b.val := by
  rw [knotSig_eq_evenCFSignature]
  have h1 := natAbs_evenCFSignature_le_length b.val
  have h2 := length_add_one_le_evenCFCrossing b.property.ne_nil
    (fun x hx ↦ b.property.mem_ne_zero hx)
  omega

/-- For odd crossing number, `revInv` preserves `knotSig`. -/
theorem knotSig_revInv_of_odd {b : KnotTheory.TwoBridge.PosHeadEvenCF}
    (hodd : Odd (KnotTheory.TwoBridge.evenCFCrossing b.val)) :
    knotSig (revInv b) = knotSig b := by
  rw [knotSig_eq_evenCFSignature, knotSig_eq_evenCFSignature, revInv_val]
  exact evenCFSignature_evenCFRev_of_odd b.property hodd

/-- For even crossing number, `revInv` negates `knotSig`. -/
theorem knotSig_revInv_of_even {b : KnotTheory.TwoBridge.PosHeadEvenCF}
    (heven : Even (KnotTheory.TwoBridge.evenCFCrossing b.val)) :
    knotSig (revInv b) = -knotSig b := by
  rw [knotSig_eq_evenCFSignature, knotSig_eq_evenCFSignature, revInv_val]
  exact evenCFSignature_evenCFRev_of_even b.property heven

/-- Every palindromic two-bridge knot of even crossing number has zero signature. -/
theorem knotSig_eq_zero_of_pal_of_even {b : KnotTheory.TwoBridge.PosHeadEvenCF}
    (heven : Even (KnotTheory.TwoBridge.evenCFCrossing b.val)) (hpal : revInv b = b) :
    knotSig b = 0 := by
  rw [knotSig_eq_evenCFSignature]
  exact evenCFSignature_eq_zero_of_evenCFRev_eq_of_even b.property heven
    (congrArg Subtype.val hpal)

/-- `revInv` always preserves `|knotSig b|`. -/
theorem natAbs_knotSig_revInv (b : KnotTheory.TwoBridge.PosHeadEvenCF) :
    (knotSig (revInv b)).natAbs = (knotSig b).natAbs := by
  rcases Nat.even_or_odd (evenCFCrossing b.val) with heven | hodd
  · rw [knotSig_revInv_of_even heven, Int.natAbs_neg]
  · rw [knotSig_revInv_of_odd hodd]

/-- Canonical signature of a signed nonzero even continued fraction, defined via the real Seifert
matrix. -/
noncomputable def signedKnotSig (b : SignedEvenCF) : ℤ :=
  Matrix.signature ((KnotTheory.TwoBridge.evenCFSeifertMatrix b.val).map (Int.cast : ℤ → ℝ))

/-- Definitional characterization of `signedKnotSig`. -/
theorem signedKnotSig_def (b : SignedEvenCF) :
    signedKnotSig b =
      Matrix.signature
        ((KnotTheory.TwoBridge.evenCFSeifertMatrix b.val).map (Int.cast : ℤ → ℝ)) := by
  rfl

/-- `signedKnotSig` equals the combinatorial sign-sum `evenCFSignature`. -/
theorem signedKnotSig_eq_evenCFSignature (b : SignedEvenCF) :
    signedKnotSig b = KnotTheory.TwoBridge.evenCFSignature b.val := by
  rw [signedKnotSig_def]
  exact signature_evenCFSeifertMatrix (𝕜 := ℝ) (isNonzeroEvenCF_iff.mp b.property).2.2

/-- Reversing a signed even continued fraction preserves its signature. -/
@[simp]
theorem signedKnotSig_signedRev (b : SignedEvenCF) :
    signedKnotSig (signedRev b) = signedKnotSig b := by
  rw [signedKnotSig_eq_evenCFSignature, signedKnotSig_eq_evenCFSignature, signedRev_val,
    evenCFSignature_reverse]

/-- Well-defined signature of a chiral two-bridge knot. -/
noncomputable def chiralKnotSig : ChiralTwoBridgeKnot → ℤ :=
  Quotient.lift signedKnotSig <| by
    rintro b₁ b₂ (rfl | rfl)
    · rfl
    · exact signedKnotSig_signedRev b₂

/-- Evaluation of `chiralKnotSig` on a quotient representative. -/
@[simp]
theorem chiralKnotSig_mk (b : SignedEvenCF) :
    chiralKnotSig (Quotient.mk chiralSetoid b) = signedKnotSig b := by
  rfl

/-- Well-defined absolute signature of an unoriented two-bridge knot. -/
noncomputable def absKnotSig : TwoBridgeKnot → ℕ :=
  Quotient.lift (fun b ↦ (knotSig b).natAbs) <| by
    rintro b₁ b₂ (rfl | rfl)
    · rfl
    · exact natAbs_knotSig_revInv b₂

/-- Evaluation of `absKnotSig` on a quotient representative. -/
@[simp]
theorem absKnotSig_mk (b : KnotTheory.TwoBridge.PosHeadEvenCF) :
    absKnotSig (Quotient.mk twoBridgeSetoid b) = (knotSig b).natAbs := by
  rfl

/-! ### 7. Signature Counts and Cumulative Counts -/

/-- Number of elements of `T(c)` with signature equal to `σ`. -/
noncomputable def sigCount (c : ℕ) (σ : ℤ) : ℕ :=
  ((twoBridgeSet c).filter (fun b ↦ knotSig b = σ)).card

/-- Definitional characterization of `sigCount`. -/
theorem sigCount_def (c : ℕ) (σ : ℤ) :
    sigCount c σ = ((twoBridgeSet c).filter (fun b ↦ knotSig b = σ)).card := by
  rfl

/-- Number of palindromes in `T_p(c)` with signature equal to `σ`. -/
noncomputable def palSigCount (c : ℕ) (σ : ℤ) : ℕ :=
  ((twoBridgePalindromes c).filter (fun b ↦ knotSig b = σ)).card

/-- Definitional characterization of `palSigCount`. -/
theorem palSigCount_def (c : ℕ) (σ : ℤ) :
    palSigCount c σ = ((twoBridgePalindromes c).filter (fun b ↦ knotSig b = σ)).card := by
  rfl

/-- Number of elements of `T(c)` with signature at most `x`. -/
noncomputable def cumSigCount (c : ℕ) (x : ℝ) : ℕ :=
  (@Finset.filter _ (fun b ↦ (knotSig b : ℝ) ≤ x) (fun _ ↦ Classical.propDecidable _)
    (twoBridgeSet c)).card

/-- Definitional characterization of `cumSigCount`. -/
theorem cumSigCount_def (c : ℕ) (x : ℝ) :
    cumSigCount c x =
      (@Finset.filter _ (fun b ↦ (knotSig b : ℝ) ≤ x) (fun _ ↦ Classical.propDecidable _)
        (twoBridgeSet c)).card := by
  rfl

/-- Number of palindromes in `T_p(c)` with signature at most `x`. -/
noncomputable def palCumSigCount (c : ℕ) (x : ℝ) : ℕ :=
  (@Finset.filter _ (fun b ↦ (knotSig b : ℝ) ≤ x) (fun _ ↦ Classical.propDecidable _)
    (twoBridgePalindromes c)).card

/-- Definitional characterization of `palCumSigCount`. -/
theorem palCumSigCount_def (c : ℕ) (x : ℝ) :
    palCumSigCount c x =
      (@Finset.filter _ (fun b ↦ (knotSig b : ℝ) ≤ x) (fun _ ↦ Classical.propDecidable _)
        (twoBridgePalindromes c)).card := by
  rfl

/-- Burnside-averaged knot signature count `(|T(c, σ)| + |T_p(c, σ)|) / 2`. -/
noncomputable def avgKnotSigCount (c : ℕ) (σ : ℤ) : ℝ :=
  ((sigCount c σ : ℝ) + (palSigCount c σ : ℝ)) / 2

/-- Definitional characterization of `avgKnotSigCount`. -/
theorem avgKnotSigCount_def (c : ℕ) (σ : ℤ) :
    avgKnotSigCount c σ = ((sigCount c σ : ℝ) + (palSigCount c σ : ℝ)) / 2 := by
  rfl

/-- Burnside-averaged cumulative knot signature count. -/
noncomputable def avgKnotCumSigCount (c : ℕ) (x : ℝ) : ℝ :=
  ((cumSigCount c x : ℝ) + (palCumSigCount c x : ℝ)) / 2

/-- Definitional characterization of `avgKnotCumSigCount`. -/
theorem avgKnotCumSigCount_def (c : ℕ) (x : ℝ) :
    avgKnotCumSigCount c x = ((cumSigCount c x : ℝ) + (palCumSigCount c x : ℝ)) / 2 := by
  rfl

/-- Number of chiral two-bridge knots of crossing number `c` with signature `σ`. -/
noncomputable def chiralKnotSigCount (c : ℕ) (σ : ℤ) : ℕ :=
  ((twoBridgeChiralK c).filter (fun K ↦ chiralKnotSig K = σ)).card

/-- Definitional characterization of `chiralKnotSigCount`. -/
theorem chiralKnotSigCount_def (c : ℕ) (σ : ℤ) :
    chiralKnotSigCount c σ =
      ((twoBridgeChiralK c).filter (fun K ↦ chiralKnotSig K = σ)).card := by
  rfl

/-- Number of chiral two-bridge knots of crossing number `c` with signature at most `x`. -/
noncomputable def chiralKnotCumSigCount (c : ℕ) (x : ℝ) : ℕ :=
  (@Finset.filter _ (fun K ↦ (chiralKnotSig K : ℝ) ≤ x) (fun _ ↦ Classical.propDecidable _)
    (twoBridgeChiralK c)).card

/-- Definitional characterization of `chiralKnotCumSigCount`. -/
theorem chiralKnotCumSigCount_def (c : ℕ) (x : ℝ) :
    chiralKnotCumSigCount c x =
      (@Finset.filter _ (fun K ↦ (chiralKnotSig K : ℝ) ≤ x) (fun _ ↦ Classical.propDecidable _)
        (twoBridgeChiralK c)).card := by
  rfl

/-- Number of unoriented two-bridge knots of crossing number `c` with absolute signature at most
`x`. -/
noncomputable def absKnotCumSigCount (c : ℕ) (x : ℝ) : ℕ :=
  (@Finset.filter _ (fun K ↦ (absKnotSig K : ℝ) ≤ x) (fun _ ↦ Classical.propDecidable _)
    (twoBridgeK c)).card

/-- Definitional characterization of `absKnotCumSigCount`. -/
theorem absKnotCumSigCount_def (c : ℕ) (x : ℝ) :
    absKnotCumSigCount c x =
      (@Finset.filter _ (fun K ↦ (absKnotSig K : ℝ) ≤ x) (fun _ ↦ Classical.propDecidable _)
        (twoBridgeK c)).card := by
  rfl

/-- No element of `T(c)` has an odd signature. -/
theorem sigCount_eq_zero_of_odd {c : ℕ} {σ : ℤ} (hodd : Odd σ) : sigCount c σ = 0 := by
  rw [sigCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro b _ hEq
  have heven := knotSig_even b
  rw [hEq] at heven
  exact Int.not_even_iff_odd.mpr hodd heven

/-- No element of `T(c)` has signature exceeding `c` in absolute value. -/
theorem sigCount_eq_zero_of_lt_natAbs {c : ℕ} {σ : ℤ} (h : c < σ.natAbs) : sigCount c σ = 0 := by
  rw [sigCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro b hb hEq
  have hle := natAbs_knotSig_le_crossing b
  rw [mem_twoBridgeSet_iff.mp hb, hEq] at hle
  omega

/-- For `c < 3`, every signature count vanishes. -/
theorem sigCount_eq_zero_of_lt_three {c : ℕ} (hc : c < 3) (σ : ℤ) : sigCount c σ = 0 := by
  rw [sigCount_def, twoBridgeSet_eq_empty_of_lt_three hc]
  simp

private theorem knotSig_mem_Icc_of_mem_twoBridgeSet {c : ℕ} {b : PosHeadEvenCF}
    (hb : b ∈ twoBridgeSet c) : knotSig b ∈ Finset.Icc (-(c : ℤ)) (c : ℤ) := by
  have hle : (knotSig b).natAbs ≤ c := by
    simpa [mem_twoBridgeSet_iff.mp hb] using natAbs_knotSig_le_crossing b
  have hleZ : ((knotSig b).natAbs : ℤ) ≤ (c : ℤ) := Int.ofNat_le.mpr hle
  rw [Finset.mem_Icc]
  exact ⟨by omega, by omega⟩

/-- The signature counts over `[-c, c]` sum to `|T(c)|`. -/
theorem sum_sigCount_eq_card (c : ℕ) :
    ∑ σ ∈ Finset.Icc (-(c : ℤ)) (c : ℤ), sigCount c σ = (twoBridgeSet c).card := by
  symm
  simpa [sigCount_def] using Finset.card_eq_sum_card_fiberwise
    (f := knotSig) (s := twoBridgeSet c) (t := Finset.Icc (-(c : ℤ)) (c : ℤ))
    (fun _ hb ↦ knotSig_mem_Icc_of_mem_twoBridgeSet hb)

/-- The cumulative signature count equals the sum of exact counts over `σ ∈ [-c, c]` with
`σ ≤ x`. -/
theorem cumSigCount_eq_sum_sigCount (c : ℕ) (x : ℝ) :
    cumSigCount c x =
      ∑ σ ∈ @Finset.filter ℤ (fun σ : ℤ ↦ (σ : ℝ) ≤ x) (fun _ ↦ Classical.propDecidable _)
          (Finset.Icc (-(c : ℤ)) (c : ℤ)), sigCount c σ := by
  classical
  rw [cumSigCount_def]
  have hfib := Finset.card_eq_sum_card_fiberwise
    (f := knotSig)
    (s := (twoBridgeSet c).filter (fun b ↦ (knotSig b : ℝ) ≤ x))
    (t := (Finset.Icc (-(c : ℤ)) (c : ℤ)).filter (fun σ : ℤ ↦ (σ : ℝ) ≤ x))
    (fun b hb ↦ by
      rcases Finset.mem_filter.mp hb with ⟨hbT, hbx⟩
      exact Finset.mem_filter.mpr ⟨knotSig_mem_Icc_of_mem_twoBridgeSet hbT, hbx⟩)
  rw [hfib]
  refine Finset.sum_congr rfl fun σ hσ ↦ ?_
  rw [sigCount_def]
  congr 1
  ext b
  simp only [Finset.mem_filter]
  exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2 ▸ (Finset.mem_filter.mp hσ).2⟩, h.2⟩⟩

/-- The palindrome cumulative signature count equals the sum of palindrome exact counts over
`σ ∈ [-c, c]` with `σ ≤ x`. -/
theorem palCumSigCount_eq_sum_palSigCount (c : ℕ) (x : ℝ) :
    palCumSigCount c x =
      ∑ σ ∈ @Finset.filter ℤ (fun σ : ℤ ↦ (σ : ℝ) ≤ x) (fun _ ↦ Classical.propDecidable _)
          (Finset.Icc (-(c : ℤ)) (c : ℤ)), palSigCount c σ := by
  classical
  rw [palCumSigCount_def]
  have hfib := Finset.card_eq_sum_card_fiberwise
    (f := knotSig)
    (s := (twoBridgePalindromes c).filter (fun b ↦ (knotSig b : ℝ) ≤ x))
    (t := (Finset.Icc (-(c : ℤ)) (c : ℤ)).filter (fun σ : ℤ ↦ (σ : ℝ) ≤ x))
    (fun b hb ↦ by
      rcases Finset.mem_filter.mp hb with ⟨hbP, hbx⟩
      exact Finset.mem_filter.mpr
        ⟨knotSig_mem_Icc_of_mem_twoBridgeSet (twoBridgePalindromes_subset c hbP), hbx⟩)
  rw [hfib]
  refine Finset.sum_congr rfl fun σ hσ ↦ ?_
  rw [palSigCount_def]
  congr 1
  ext b
  simp only [Finset.mem_filter]
  exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2 ▸ (Finset.mem_filter.mp hσ).2⟩, h.2⟩⟩

/-- `cumSigCount c` is monotone in the threshold `x`. -/
theorem cumSigCount_mono (c : ℕ) : Monotone (cumSigCount c) := by
  classical
  intro x y hxy
  rw [cumSigCount_def, cumSigCount_def]
  refine Finset.card_le_card fun b hb ↦ ?_
  simp only [Finset.mem_filter] at hb ⊢
  exact ⟨hb.1, le_trans hb.2 hxy⟩

/-- `palCumSigCount c` is monotone in the threshold `x`. -/
theorem palCumSigCount_mono (c : ℕ) : Monotone (palCumSigCount c) := by
  classical
  intro x y hxy
  rw [palCumSigCount_def, palCumSigCount_def]
  refine Finset.card_le_card fun b hb ↦ ?_
  simp only [Finset.mem_filter] at hb ⊢
  exact ⟨hb.1, le_trans hb.2 hxy⟩

/-- The cumulative signature count never exceeds `|T(c)|`. -/
theorem cumSigCount_le_card (c : ℕ) (x : ℝ) : cumSigCount c x ≤ (twoBridgeSet c).card := by
  classical
  rw [cumSigCount_def]
  exact Finset.card_filter_le _ _

/-- The palindrome cumulative signature count never exceeds `|T_p(c)|`. -/
theorem palCumSigCount_le_card (c : ℕ) (x : ℝ) :
    palCumSigCount c x ≤ (twoBridgePalindromes c).card := by
  classical
  rw [palCumSigCount_def]
  exact Finset.card_filter_le _ _

/-- For even crossing number `c`, every palindromic knot has signature `0`, so `palSigCount c σ = 0`
for `σ ≠ 0`. -/
theorem palSigCount_eq_zero_of_even_ne_zero {c : ℕ} (hc : Even c) {σ : ℤ} (hσ : σ ≠ 0) :
    palSigCount c σ = 0 := by
  rw [palSigCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro b hb hEq
  rcases mem_twoBridgePalindromes_iff.mp hb with ⟨hcross, hpal⟩
  have h0 : knotSig b = 0 := knotSig_eq_zero_of_pal_of_even (hcross.symm ▸ hc) hpal
  exact hσ (hEq.symm.trans h0)

/-- Because every signature is even, `cumSigCount c x` depends only on `2 * ⌊x / 2⌋`. -/
theorem cumSigCount_eq_two_mul_floor (c : ℕ) (x : ℝ) :
    cumSigCount c x = cumSigCount c ((2 * ⌊x / 2⌋ : ℤ) : ℝ) := by
  classical
  rw [cumSigCount_def, cumSigCount_def]
  congr 1
  refine Finset.filter_congr fun b _ ↦ ?_
  rcases knotSig_even b with ⟨k, hk⟩
  have h2k : knotSig b = 2 * k := by omega
  rw [h2k]
  push_cast
  constructor
  · intro h
    have hk_le : k ≤ ⌊x / 2⌋ := Int.le_floor.mpr (by linarith)
    have hk_leR : (k : ℝ) ≤ (⌊x / 2⌋ : ℝ) := Int.cast_le.mpr hk_le
    linarith
  · intro h
    have hfl : (⌊x / 2⌋ : ℝ) ≤ x / 2 := Int.floor_le (x / 2)
    linarith

/-- The Burnside-averaged cumulative signature count equals the sum of Burnside-averaged exact
counts over `σ ∈ [-c, c]` with `σ ≤ x`. -/
theorem avgKnotCumSigCount_eq_sum (c : ℕ) (x : ℝ) :
    avgKnotCumSigCount c x =
      ∑ σ ∈ @Finset.filter ℤ (fun σ : ℤ ↦ (σ : ℝ) ≤ x) (fun _ ↦ Classical.propDecidable _)
          (Finset.Icc (-(c : ℤ)) (c : ℤ)), avgKnotSigCount c σ := by
  classical
  rw [avgKnotCumSigCount_def, cumSigCount_eq_sum_sigCount, palCumSigCount_eq_sum_palSigCount]
  simp only [avgKnotSigCount_def, Nat.cast_sum, ← Finset.sum_add_distrib, ← Finset.sum_div]

end Papers.arxiv_2604_21107

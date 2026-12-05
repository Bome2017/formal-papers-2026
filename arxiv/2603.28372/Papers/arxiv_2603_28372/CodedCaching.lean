module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kagan Akcay, MohammadJavad Salehi, Giuseppe
   Caire, "Fairness Scheduling for Coded Caching in Multi-AP Wireless Local Area Networks",
   arXiv:2603.28372 (v1), https://arxiv.org/abs/2603.28372v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_28372.Defs
public import PaperLib.InformationTheory.NetworkInformation.CodedCaching.MaddahAliNiesen

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Multi-AP Coded Caching Placement, Phantom-User Codewords, and Rate Properties

Formalizes Section III placement size identities, `L = 1` uncoded caching, feasible subset
enumeration, phantom-user XOR codeword formation, zero-error decoding, transmission slot counts,
and instantaneous rate monotonicity/plateau/upper-bound properties.

## Main declarations

- Placement & uncoded caching: `card_profileSubpackets_zero`, `card_profileSubpackets_of_pos`,
  `cache_fraction_eq`, `cache_subpackets_bits_eq`, `profile_cache_log_card`,
  `uncoded_caching_card_eq_one`, `uncoded_caching_instantRate`.
- Feasible subsets: `feasibleSubsetEquiv`, `card_feasibleSubsets`.
- Codewords & decoding: `profileUser`, `extendedLibrary`, `extendedDemand`, `transmittedSubsets`,
  `preliminaryCodeword`, `transmittedCodeword`, `transmittedCodeword_eq_preliminary`,
  `transmittedCodewords_card`, `transmittedDelivery`, `cachedPartnerSum`, `decodeSubpacket`,
  `codeword_decode_missing_subfile`, `codeword_decode_correct`.
- Rate properties: `transmissionSlots_pos`, `instantRate_pos`, `instantRate_eq_bits_div`,
  `instantRate_le_choose`, `scheduleRateVector_le_choose`, `instantRate_strictAntiOn`,
  `instantRate_const_of_ge`, `instantRate_const_eq_div`, `instantRate_antitoneOn`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2603.28372v1`):
- Section III-A (`main.tex:517-551`).
- Section III-C & III-D (`main.tex:612-726`).
- Section V (`main.tex:1178`): upper bound `instantRate L t m ≤ L.choose t`.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2603_28372

open PaperLib.InformationTheory

/-! ### Placement phase size identities and uncoded caching -/

section Placement

/-- When `t = 0`, every cache profile `l : Fin L` stores `0` subpackets per chunk. -/
theorem card_profileSubpackets_zero (L : ℕ) (l : Fin L) :
    (((Finset.univ : Finset (Fin L)).powersetCard 0).filter (l ∈ ·)).card = 0 := by
  rw [Finset.powersetCard_zero, Finset.filter_singleton]; simp

/-- For `0 < t`, profile `l : Fin L` stores `(L - 1).choose (t - 1)` subpackets per chunk. -/
theorem card_profileSubpackets_of_pos {L t : ℕ} (ht : 0 < t) (l : Fin L) :
    (((Finset.univ : Finset (Fin L)).powersetCard t).filter (l ∈ ·)).card =
      (L - 1).choose (t - 1) := by
  have hflt : ((Finset.univ : Finset (Fin L)).powersetCard t).filter (l ∈ ·) =
      ((Finset.univ : Finset (Fin L)).powersetCard t).filter ({l} ⊆ ·) := by
    ext S; simp only [Finset.mem_filter, Finset.singleton_subset_iff]
  rw [hflt, Finset.card_filter_powersetCard_subset {l} Finset.univ t
    (Finset.singleton_subset_iff.mpr (Finset.mem_univ l))
    (by rw [Finset.card_singleton]; exact ht)]
  simp

/-- Cache placement bit-count identity for `1 ≤ t ≤ L`: storing `(L - 1).choose (t - 1)`
subpackets of size `W_bits / L.choose t` per chunk equals `W_bits * (t / L)` cached bits. -/
theorem cache_fraction_eq {L t : ℕ} (ht1 : 1 ≤ t) (htL : t ≤ L) (W_bits : ℝ) :
    W_bits * ((L - 1).choose (t - 1) : ℝ) / (L.choose t : ℝ) =
      W_bits * ((t : ℝ) / (L : ℝ)) := by
  have hL_pos : 0 < L := Nat.le_trans ht1 htL
  have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL_pos.ne'
  have hch_ne : (L.choose t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos htL).ne'
  have hbinom : L * (L - 1).choose (t - 1) = L.choose t * t := by
    have h := Nat.add_one_mul_choose_eq (L - 1) (t - 1)
    rwa [Nat.sub_add_cancel hL_pos, Nat.sub_add_cancel ht1] at h
  have hbinom_r :
      (L : ℝ) * (((L - 1).choose (t - 1) : ℕ) : ℝ) = (L.choose t : ℝ) * (t : ℝ) := by
    exact_mod_cast hbinom
  field_simp [hL_ne, hch_ne]
  linear_combination W_bits * hbinom_r

/-- Exact cached bit count per chunk across all `t ≤ L`, including the `t = 0` boundary case. -/
theorem cache_subpackets_bits_eq {L t : ℕ} (htL : t ≤ L) (l : Fin L) (W_bits : ℝ) :
    W_bits * ((((Finset.univ : Finset (Fin L)).powersetCard t).filter (l ∈ ·)).card : ℝ) /
        (L.choose t : ℝ) = W_bits * ((t : ℝ) / (L : ℝ)) := by
  rcases eq_or_ne t 0 with rfl | ht0
  · rw [card_profileSubpackets_zero, Nat.cast_zero, mul_zero, zero_div, zero_div, mul_zero]
  · have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht0
    rw [card_profileSubpackets_of_pos ht1 l]
    exact cache_fraction_eq ht1 htL W_bits

/-- Profile cache alphabet log-cardinality identity on `Fin L`, bridging to
`InformationTheory.mnCacheType_log_card`. -/
theorem profile_cache_log_card {File : Type*} [Fintype File] [DecidableEq File]
    {L t B : ℕ} (ht : t ≤ L) (l : Fin L) :
    Real.log (Fintype.card (mnCacheType (Fin L) File t B l) : ℝ) =
      ((t : ℝ) * (Fintype.card File : ℝ) / (L : ℝ)) *
        Real.log (Fintype.card (mnFileWord (Fin L) t B) : ℝ) := by
  simpa [Fintype.card_fin] using mnCacheType_log_card (User := Fin L) (File := File)
    (by simpa [Fintype.card_fin] using ht) l

/-- Uncoded caching special case (`L = 1`): every feasible multicast subset has cardinality `1`. -/
theorem uncoded_caching_card_eq_one {H K L : ℕ} (hL : L = 1) (net : MultiAPNetwork H K L)
    {p : Fin H → Bool} {i : Fin H} {V : Finset (Fin K)} (hV : net.IsFeasibleSubset p i V) :
    V.card = 1 := by
  have hpos := ((MultiAPNetwork.isFeasibleSubset_iff ..).mp hV).1.card_pos
  have hle := hV.card_le_L; omega

/-- When `L = 1` and `t = 0`, serving any feasible subset uses `1` slot and achieves rate `1`. -/
theorem uncoded_caching_instantRate {H K : ℕ} (net : MultiAPNetwork H K 1)
    {p : Fin H → Bool} {i : Fin H} {V : Finset (Fin K)} (hV : net.IsFeasibleSubset p i V) :
    transmissionSlots 1 0 V.card = 1 ∧ instantRate 1 0 V.card = 1 := by
  rw [uncoded_caching_card_eq_one rfl net hV, instantRate_def, transmissionSlots_def]
  simp [Nat.choose_self]

end Placement

/-! ### Feasible multicast subset enumeration -/

section FeasibleCount

private def choiceToFinset {H K L : ℕ} (net : MultiAPNetwork H K L) (p : Fin H → Bool)
    (i : Fin H) (c : ∀ l : Fin L, Option (net.servableUsersByProfile p i l)) : Finset (Fin K) :=
  Finset.univ.biUnion fun l ↦ Option.elim (c l) ∅ fun u ↦ {u.1}

private lemma mem_choiceToFinset_iff {H K L : ℕ} {net : MultiAPNetwork H K L} {p : Fin H → Bool}
    {i : Fin H} {c : ∀ l : Fin L, Option (net.servableUsersByProfile p i l)} {k : Fin K} :
    k ∈ choiceToFinset net p i c ↔ ∃ l u, c l = some u ∧ u.1 = k := by
  simp only [choiceToFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨l, hl⟩; cases hcl : c l with
    | none => simp [hcl] at hl
    | some u => rw [hcl] at hl; exact ⟨l, u, hcl, (Finset.mem_singleton.mp hl).symm⟩
  · rintro ⟨l, u, hcl, rfl⟩; exact ⟨l, by simp [hcl]⟩

/-- Explicit bijection between feasible multicast user subsets `V` for AP `i` under pattern `p`
and nonempty profile-choice maps selecting at most one user from each
`servableUsersByProfile`. -/
noncomputable def feasibleSubsetEquiv {H K L : ℕ} (net : MultiAPNetwork H K L)
    (p : Fin H → Bool) (i : Fin H) :
    { V : Finset (Fin K) // net.IsFeasibleSubset p i V } ≃
      { c : ∀ l : Fin L, Option (net.servableUsersByProfile p i l) //
        ∃ l : Fin L, (c l).isSome } := by
  classical
  refine ⟨fun V ↦ ?_, fun c ↦ ?_, fun V ↦ ?_, fun c ↦ ?_⟩
  · have hV := (MultiAPNetwork.isFeasibleSubset_iff ..).mp V.2
    refine ⟨fun l ↦
      if h : ∃ k ∈ V.1, net.cacheAssign k = l then
        some ⟨h.choose, (MultiAPNetwork.mem_servableUsersByProfile_iff ..).mpr
          ⟨hV.2.1 h.choose_spec.1, h.choose_spec.2⟩⟩
      else none, ?_⟩
    obtain ⟨k, hk⟩ := hV.1
    have hex : ∃ k' ∈ V.1, net.cacheAssign k' = net.cacheAssign k := ⟨k, hk, rfl⟩
    exact ⟨net.cacheAssign k, by simp [dite_eq_left hex]⟩
  · refine ⟨choiceToFinset net p i c.1, (MultiAPNetwork.isFeasibleSubset_iff ..).mpr ⟨?_, ?_, ?_⟩⟩
    · obtain ⟨l, hl⟩ := c.2; obtain ⟨u, hcl⟩ := Option.isSome_iff_exists.mp hl
      exact ⟨u.1, mem_choiceToFinset_iff.mpr ⟨l, u, hcl, rfl⟩⟩
    · intro k hk; obtain ⟨l, u, _, rfl⟩ := mem_choiceToFinset_iff.mp hk
      exact ((MultiAPNetwork.mem_servableUsersByProfile_iff ..).mp u.2).1
    · intro k₁ hk₁ k₂ hk₂ heq
      obtain ⟨l₁, u₁, hc₁, rfl⟩ := mem_choiceToFinset_iff.mp hk₁
      obtain ⟨l₂, u₂, hc₂, rfl⟩ := mem_choiceToFinset_iff.mp hk₂
      have hl₁ := ((MultiAPNetwork.mem_servableUsersByProfile_iff ..).mp u₁.2).2
      have hl₂ := ((MultiAPNetwork.mem_servableUsersByProfile_iff ..).mp u₂.2).2
      have hl_eq : l₁ = l₂ := hl₁.symm.trans (heq.trans hl₂)
      subst hl_eq; exact congrArg Subtype.val (Option.some.inj (hc₁.symm.trans hc₂))
  · have hV := (MultiAPNetwork.isFeasibleSubset_iff ..).mp V.2
    apply Subtype.ext; ext k; rw [mem_choiceToFinset_iff]
    constructor
    · rintro ⟨l, u, hlu, rfl⟩; dsimp only at hlu; split_ifs at hlu with hex
      simp only [Option.some.injEq] at hlu; rw [← hlu]; exact hex.choose_spec.1
    · intro hkV
      have hex : ∃ k' ∈ V.1, net.cacheAssign k' = net.cacheAssign k := ⟨k, hkV, rfl⟩
      refine ⟨net.cacheAssign k, ⟨hex.choose, (MultiAPNetwork.mem_servableUsersByProfile_iff ..).mpr
        ⟨hV.2.1 hex.choose_spec.1, hex.choose_spec.2⟩⟩, ?_,
        hV.2.2 hex.choose_spec.1 hkV hex.choose_spec.2⟩
      simp [dite_eq_left hex]
  · apply Subtype.ext; funext l; dsimp only
    cases hcl : c.1 l with
    | none =>
      rw [dite_eq_right]; rintro ⟨k, hk, hkl⟩
      obtain ⟨l', u, hcl', rfl⟩ := mem_choiceToFinset_iff.mp hk
      have heq := ((MultiAPNetwork.mem_servableUsersByProfile_iff ..).mp u.2).2.symm.trans hkl
      subst heq; rw [hcl] at hcl'; cases hcl'
    | some u =>
      have hex : ∃ k ∈ choiceToFinset net p i c.1, net.cacheAssign k = l :=
        ⟨u.1, mem_choiceToFinset_iff.mpr ⟨l, u, hcl, rfl⟩,
          ((MultiAPNetwork.mem_servableUsersByProfile_iff ..).mp u.2).2⟩
      rw [dite_eq_left hex]; congr 1; apply Subtype.ext
      obtain ⟨l', v, hcl', hv⟩ := mem_choiceToFinset_iff.mp hex.choose_spec.1
      have hl_eq : l' = l :=
        ((MultiAPNetwork.mem_servableUsersByProfile_iff ..).mp v.2).2.symm.trans
          (hv ▸ hex.choose_spec.2)
      subst hl_eq; rw [hcl] at hcl'
      exact hv.symm.trans (congrArg Subtype.val (Option.some.inj hcl'.symm))

/-- Exact count of feasible multicast user subsets `V` for AP `i` under activation pattern `p`:
`(∏ l : Fin L, ((net.servableUsersByProfile p i l).card + 1)) - 1`. -/
theorem card_feasibleSubsets {H K L : ℕ} (net : MultiAPNetwork H K L) (p : Fin H → Bool)
    (i : Fin H) [Fintype { V : Finset (Fin K) // net.IsFeasibleSubset p i V }] :
    Fintype.card { V : Finset (Fin K) // net.IsFeasibleSubset p i V } =
      (∏ l : Fin L, ((net.servableUsersByProfile p i l).card + 1)) - 1 := by
  classical
  rw [Fintype.card_congr (feasibleSubsetEquiv net p i), Fintype.card_subtype]
  let Choice := ∀ l : Fin L, Option (net.servableUsersByProfile p i l)
  have hcomp :
      (Finset.univ.filter fun c : Choice ↦ ∃ l : Fin L, (c l).isSome) =
        Finset.univ \ {fun _ : Fin L ↦ none} := by
    ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      Finset.mem_singleton]
    refine ⟨fun ⟨l, hl⟩ hnone ↦ by simp [congrFun hnone l] at hl, fun hne ↦ ?_⟩
    by_contra hall; apply hne; funext l
    cases hcl : c l with
    | none => rfl
    | some u => exact False.elim (hall ⟨l, by simp [hcl]⟩)
  rw [hcomp, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Finset.card_singleton, Fintype.card_pi]
  congr 1; refine Finset.prod_congr rfl fun l _ ↦ ?_; rw [Fintype.card_option, Fintype.card_coe]

end FeasibleCount

/-! ### Phantom-user XOR codeword formation and zero-error decoding -/

section CodewordFormation

private lemma sum_attach_inter_eq {α : Type*} [DecidableEq α] {B : ℕ}
    (S A : Finset α) (f : α → (Fin B → ZMod 2)) (hf : ∀ x ∈ S, x ∉ A → f x = 0) :
    ∑ x ∈ (S ∩ A).attach, f x.1 = ∑ x ∈ S.attach, f x.1 := by
  rw [Finset.sum_attach (S ∩ A) f, Finset.sum_attach S f]
  exact Finset.sum_subset Finset.inter_subset_left fun x hxS hx ↦
    hf x hxS fun hxA ↦ hx (Finset.mem_inter.mpr ⟨hxS, hxA⟩)

/-- Selects a real user `u_l ∈ V` assigned to profile `l ∈ V.image net.cacheAssign`. -/
noncomputable def profileUser {H K L : ℕ} (net : MultiAPNetwork H K L) {V : Finset (Fin K)}
    (l : Fin L) (hl : l ∈ V.image net.cacheAssign) : Fin K :=
  (Finset.mem_image.mp hl).choose

/-- Definitional unfolding of `profileUser`. -/
theorem profileUser_def {H K L : ℕ} (net : MultiAPNetwork H K L) {V : Finset (Fin K)}
    (l : Fin L) (hl : l ∈ V.image net.cacheAssign) :
    profileUser net l hl = (Finset.mem_image.mp hl).choose := by rfl

/-- The selected user `profileUser net l hl` belongs to `V`. -/
theorem profileUser_mem {H K L : ℕ} (net : MultiAPNetwork H K L) {V : Finset (Fin K)}
    (l : Fin L) (hl : l ∈ V.image net.cacheAssign) :
    profileUser net l hl ∈ V := (Finset.mem_image.mp hl).choose_spec.1

/-- The selected user `profileUser net l hl` has cache profile `l`. -/
@[simp, grind =]
theorem cacheAssign_profileUser {H K L : ℕ} (net : MultiAPNetwork H K L) {V : Finset (Fin K)}
    (l : Fin L) (hl : l ∈ V.image net.cacheAssign) :
    net.cacheAssign (profileUser net l hl) = l := (Finset.mem_image.mp hl).choose_spec.2

/-- On a feasible subset `V`, `profileUser` recovers `k` from `net.cacheAssign k`. -/
theorem profileUser_cacheAssign {H K L : ℕ} (net : MultiAPNetwork H K L) {p : Fin H → Bool}
    {i : Fin H} {V : Finset (Fin K)} (hV : net.IsFeasibleSubset p i V) {k : Fin K}
    (hk : k ∈ V) (hl : net.cacheAssign k ∈ V.image net.cacheAssign) :
    profileUser net (net.cacheAssign k) hl = k :=
  ((MultiAPNetwork.isFeasibleSubset_iff ..).mp hV).2.2
    (profileUser_mem net _ hl) hk (cacheAssign_profileUser net _ hl)

/-- Extended file library on `Option File`, mapping `some f` to `w f` and phantom `none` to `0`. -/
def extendedLibrary {L t B : ℕ} {File : Type*} (w : File → mnFileWord (Fin L) t B) :
    Option File → mnFileWord (Fin L) t B
  | none => 0
  | some f => w f

/-- Evaluation of `extendedLibrary` on the phantom placeholder `none`. -/
@[simp, grind =]
theorem extendedLibrary_none {L t B : ℕ} {File : Type*} (w : File → mnFileWord (Fin L) t B) :
    extendedLibrary w none = 0 := by rfl

/-- Evaluation of `extendedLibrary` on a real file `some f`. -/
@[simp, grind =]
theorem extendedLibrary_some {L t B : ℕ} {File : Type*} (w : File → mnFileWord (Fin L) t B)
    (f : File) : extendedLibrary w (some f) = w f := by rfl

/-- Extended profile demand vector `Fin L → Option File` mapping active profiles
`l ∈ V.image net.cacheAssign` to `some (d (profileUser net l hl))` and phantoms to `none`. -/
noncomputable def extendedDemand {H K L : ℕ} {File : Type*} (net : MultiAPNetwork H K L)
    (V : Finset (Fin K)) (d : Fin K → File) (l : Fin L) : Option File :=
  if hl : l ∈ V.image net.cacheAssign then some (d (profileUser net l hl)) else none

/-- Definitional unfolding of `extendedDemand`. -/
theorem extendedDemand_def {H K L : ℕ} {File : Type*} (net : MultiAPNetwork H K L)
    (V : Finset (Fin K)) (d : Fin K → File) (l : Fin L) :
    extendedDemand net V d l =
      if hl : l ∈ V.image net.cacheAssign then some (d (profileUser net l hl)) else none := by rfl

/-- Evaluation of `extendedDemand` at an active profile `l ∈ V.image net.cacheAssign`. -/
@[simp]
theorem extendedDemand_of_mem {H K L : ℕ} {File : Type*} (net : MultiAPNetwork H K L)
    {V : Finset (Fin K)} (d : Fin K → File) {l : Fin L} (hl : l ∈ V.image net.cacheAssign) :
    extendedDemand net V d l = some (d (profileUser net l hl)) := by
  rw [extendedDemand_def, dite_eq_left hl]

/-- Evaluation of `extendedDemand` at a phantom profile `l ∉ V.image net.cacheAssign`. -/
@[simp]
theorem extendedDemand_of_notMem {H K L : ℕ} {File : Type*} (net : MultiAPNetwork H K L)
    {V : Finset (Fin K)} (d : Fin K → File) {l : Fin L} (hl : l ∉ V.image net.cacheAssign) :
    extendedDemand net V d l = none := by
  rw [extendedDemand_def, dite_eq_right hl]

/-- On a feasible subset `V`, `extendedDemand` at `net.cacheAssign k` equals `some (d k)`. -/
theorem extendedDemand_cacheAssign {H K L : ℕ} {File : Type*} (net : MultiAPNetwork H K L)
    {p : Fin H → Bool} {i : Fin H} {V : Finset (Fin K)} (hV : net.IsFeasibleSubset p i V)
    (d : Fin K → File) {k : Fin K} (hk : k ∈ V) :
    extendedDemand net V d (net.cacheAssign k) = some (d k) := by
  have hl : net.cacheAssign k ∈ V.image net.cacheAssign := Finset.mem_image_of_mem _ hk
  rw [extendedDemand_of_mem net d hl, profileUser_cacheAssign net hV hk hl]

/-- Collection of `(t + 1)`-subsets of cache profiles `Fin L` meeting `V.image net.cacheAssign`. -/
def transmittedSubsets {H K L : ℕ} (net : MultiAPNetwork H K L) (V : Finset (Fin K))
    (t : ℕ) : Finset (Finset (Fin L)) :=
  ((Finset.univ : Finset (Fin L)).powersetCard (t + 1)).filter
    fun S ↦ (S ∩ V.image net.cacheAssign).Nonempty

/-- Definitional unfolding of `transmittedSubsets`. -/
theorem transmittedSubsets_def {H K L : ℕ} (net : MultiAPNetwork H K L) (V : Finset (Fin K))
    (t : ℕ) : transmittedSubsets net V t =
      ((Finset.univ : Finset (Fin L)).powersetCard (t + 1)).filter
        fun S ↦ (S ∩ V.image net.cacheAssign).Nonempty := by rfl

/-- Membership characterization for `transmittedSubsets`. -/
@[simp, grind =]
theorem mem_transmittedSubsets_iff {H K L : ℕ} (net : MultiAPNetwork H K L) (V : Finset (Fin K))
    (t : ℕ) (S : Finset (Fin L)) :
    S ∈ transmittedSubsets net V t ↔
      S.card = t + 1 ∧ (S ∩ V.image net.cacheAssign).Nonempty := by
  rw [transmittedSubsets_def, Finset.mem_filter, Finset.mem_powersetCard]; simp

/-- Preliminary XOR codeword summing over all `(t + 1)` profiles in `S` (real and phantom). -/
noncomputable def preliminaryCodeword {H K L t B : ℕ} {File : Type*}
    (net : MultiAPNetwork H K L) (V : Finset (Fin K)) (d : Fin K → File)
    (w : File → mnFileWord (Fin L) t B) (S : Finset (Fin L)) (hS : S.card = t + 1) :
    Fin B → ZMod 2 :=
  mnXorPacket (extendedDemand net V d) (extendedLibrary w) S hS

/-- Definitional unfolding of `preliminaryCodeword`. -/
theorem preliminaryCodeword_def {H K L t B : ℕ} {File : Type*}
    (net : MultiAPNetwork H K L) (V : Finset (Fin K)) (d : Fin K → File)
    (w : File → mnFileWord (Fin L) t B) (S : Finset (Fin L)) (hS : S.card = t + 1) :
    preliminaryCodeword net V d w S hS =
      mnXorPacket (extendedDemand net V d) (extendedLibrary w) S hS := by rfl

/-- Real-user-only transmitted XOR codeword summing over `l ∈ S ∩ V.image net.cacheAssign`. -/
noncomputable def transmittedCodeword {H K L t B : ℕ} {File : Type*}
    (net : MultiAPNetwork H K L) (V : Finset (Fin K)) (d : Fin K → File)
    (w : File → mnFileWord (Fin L) t B) (S : Finset (Fin L)) (hS : S.card = t + 1) :
    Fin B → ZMod 2 :=
  ∑ l ∈ (S ∩ V.image net.cacheAssign).attach,
    w (d (profileUser net l.1 (Finset.mem_inter.mp l.2).2))
      ⟨S.erase l.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
        rw [Finset.card_erase_of_mem (Finset.mem_inter.mp l.2).1, hS]; omega⟩⟩

/-- Definitional unfolding of `transmittedCodeword`. -/
theorem transmittedCodeword_def {H K L t B : ℕ} {File : Type*}
    (net : MultiAPNetwork H K L) (V : Finset (Fin K)) (d : Fin K → File)
    (w : File → mnFileWord (Fin L) t B) (S : Finset (Fin L)) (hS : S.card = t + 1) :
    transmittedCodeword net V d w S hS =
      ∑ l ∈ (S ∩ V.image net.cacheAssign).attach,
        w (d (profileUser net l.1 (Finset.mem_inter.mp l.2).2))
          ⟨S.erase l.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
            rw [Finset.card_erase_of_mem (Finset.mem_inter.mp l.2).1, hS]; omega⟩⟩ := by rfl

/-- Removing phantom users preserves the XOR codeword because phantom subfiles are zero. -/
theorem transmittedCodeword_eq_preliminary {H K L t B : ℕ} {File : Type*}
    (net : MultiAPNetwork H K L) (V : Finset (Fin K)) (d : Fin K → File)
    (w : File → mnFileWord (Fin L) t B) (S : Finset (Fin L)) (hS : S.card = t + 1) :
    transmittedCodeword net V d w S hS = preliminaryCodeword net V d w S hS := by
  rw [transmittedCodeword_def, preliminaryCodeword_def, mnXorPacket_def]
  let g : Fin L → (Fin B → ZMod 2) := fun l ↦
    if hl : l ∈ S then
      extendedLibrary w (extendedDemand net V d l) ⟨S.erase l, Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, by rw [Finset.card_erase_of_mem hl, hS]; omega⟩⟩
    else 0
  calc (∑ l ∈ (S ∩ V.image net.cacheAssign).attach,
        w (d (profileUser net l.1 (Finset.mem_inter.mp l.2).2))
          ⟨S.erase l.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
            rw [Finset.card_erase_of_mem (Finset.mem_inter.mp l.2).1, hS]; omega⟩⟩)
      = ∑ l ∈ (S ∩ V.image net.cacheAssign).attach, g l.1 :=
        Finset.sum_congr rfl fun l _ ↦ by
          dsimp only [g]; rw [dite_eq_left (Finset.mem_inter.mp l.2).1,
            extendedDemand_of_mem net d (Finset.mem_inter.mp l.2).2, extendedLibrary_some]
    _ = ∑ l ∈ S.attach, g l.1 :=
        sum_attach_inter_eq S (V.image net.cacheAssign) g fun l hlS hlV ↦ by
          dsimp only [g]; rw [dite_eq_left hlS, extendedDemand_of_notMem net d hlV,
            extendedLibrary_none]; rfl
    _ = ∑ l ∈ S.attach, extendedLibrary w (extendedDemand net V d l.1)
          ⟨S.erase l.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
            rw [Finset.card_erase_of_mem l.2, hS]; omega⟩⟩ :=
        Finset.sum_congr rfl fun l _ ↦ by dsimp only [g]; rw [dite_eq_left l.2]

/-- Exact number of transmitted `(t + 1)`-subsets for a feasible multicast set `V`:
`L.choose (t + 1) - (L - V.card).choose (t + 1)`. -/
theorem transmittedCodewords_card {H K L : ℕ} (net : MultiAPNetwork H K L)
    {p : Fin H → Bool} {i : Fin H} {V : Finset (Fin K)} (hV : net.IsFeasibleSubset p i V)
    (t : ℕ) : (transmittedSubsets net V t).card = transmissionSlots L t V.card := by
  let P := (Finset.univ : Finset (Fin L)).powersetCard (t + 1)
  let A := V.image net.cacheAssign
  have hneg : P.filter (fun S ↦ ¬(S ∩ A).Nonempty) = (Finset.univ \ A).powersetCard (t + 1) := by
    ext S; simp only [P, Finset.mem_filter, Finset.mem_powersetCard,
      Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty,
      Finset.subset_sdiff]; tauto
  have hpart := Finset.card_filter_add_card_filter_not (s := P) (p := fun S ↦ (S ∩ A).Nonempty)
  have hP_card : P.card = L.choose (t + 1) := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hA_card : A.card = V.card :=
    Finset.card_image_of_injOn ((MultiAPNetwork.isFeasibleSubset_iff ..).mp hV).2.2
  have hneg_card : (P.filter (fun S ↦ ¬(S ∩ A).Nonempty)).card = (L - V.card).choose (t + 1) := by
    rw [hneg, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ A),
      Finset.card_univ, Fintype.card_fin, hA_card]
  rw [transmittedSubsets_def, transmissionSlots_def]
  change (P.filter fun S ↦ (S ∩ A).Nonempty).card = L.choose (t + 1) - (L - V.card).choose (t + 1)
  omega

/-- Transmitted broadcast message assigning each subset in `transmittedSubsets net V t` to its
real-user-only XOR codeword. -/
noncomputable def transmittedDelivery {H K L t B : ℕ} {File : Type*}
    (net : MultiAPNetwork H K L) (V : Finset (Fin K)) (d : Fin K → File)
    (w : File → mnFileWord (Fin L) t B) :
    ↥(transmittedSubsets net V t) → (Fin B → ZMod 2) :=
  fun S ↦ transmittedCodeword net V d w S.1 ((mem_transmittedSubsets_iff net V t S.1).mp S.2).1

/-- Evaluation of `transmittedDelivery` at an active `(t + 1)`-subset. -/
@[simp, grind =]
theorem transmittedDelivery_apply {H K L t B : ℕ} {File : Type*}
    (net : MultiAPNetwork H K L) (V : Finset (Fin K)) (d : Fin K → File)
    (w : File → mnFileWord (Fin L) t B) (S : ↥(transmittedSubsets net V t)) :
    transmittedDelivery net V d w S =
      transmittedCodeword net V d w S.1 ((mem_transmittedSubsets_iff net V t S.1).mp S.2).1 := by
  rfl

/-- For `k ∈ V` and `net.cacheAssign k ∉ T.1`, `insert (net.cacheAssign k) T.1` meets
`V.image net.cacheAssign` and lies in `transmittedSubsets net V t`. -/
theorem insert_cacheAssign_mem_transmittedSubsets {H K L t : ℕ} (net : MultiAPNetwork H K L)
    {V : Finset (Fin K)} {k : Fin K} (hk : k ∈ V)
    (T : ↥((Finset.univ : Finset (Fin L)).powersetCard t)) (hkT : net.cacheAssign k ∉ T.1) :
    insert (net.cacheAssign k) T.1 ∈ transmittedSubsets net V t := by
  rw [mem_transmittedSubsets_iff]
  refine ⟨?_, ⟨net.cacheAssign k, Finset.mem_inter.mpr
    ⟨Finset.mem_insert_self _ _, Finset.mem_image_of_mem _ hk⟩⟩⟩
  rw [Finset.card_insert_of_notMem hkT, (Finset.mem_powersetCard.mp T.2).2]

/-- XOR sum of user `k`'s cached subpackets at real profiles `v ∈ T.1 ∩ V.image net.cacheAssign`
indexed by `(insert (net.cacheAssign k) T.1).erase v`. -/
noncomputable def cachedPartnerSum {H K L t B : ℕ} {File : Type*}
    (net : MultiAPNetwork H K L) (V : Finset (Fin K)) (d : Fin K → File)
    (k : Fin K) (z : mnCacheType (Fin L) File t B (net.cacheAssign k))
    (T : ↥((Finset.univ : Finset (Fin L)).powersetCard t)) (hkT : net.cacheAssign k ∉ T.1) :
    Fin B → ZMod 2 :=
  ∑ v ∈ (T.1 ∩ V.image net.cacheAssign).attach,
    z (d (profileUser net v.1 (Finset.mem_inter.mp v.2).2))
      ⟨(insert (net.cacheAssign k) T.1).erase v.1, Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
          rw [Finset.card_erase_of_mem (Finset.mem_insert_of_mem (Finset.mem_inter.mp v.2).1),
            Finset.card_insert_of_notMem hkT, (Finset.mem_powersetCard.mp T.2).2]; omega⟩,
         Finset.mem_erase.mpr ⟨fun hvk ↦ hkT (hvk ▸ (Finset.mem_inter.mp v.2).1),
           Finset.mem_insert_self _ T.1⟩⟩⟩

/-- Definitional unfolding of `cachedPartnerSum`. -/
theorem cachedPartnerSum_def {H K L t B : ℕ} {File : Type*}
    (net : MultiAPNetwork H K L) (V : Finset (Fin K)) (d : Fin K → File)
    (k : Fin K) (z : mnCacheType (Fin L) File t B (net.cacheAssign k))
    (T : ↥((Finset.univ : Finset (Fin L)).powersetCard t)) (hkT : net.cacheAssign k ∉ T.1) :
    cachedPartnerSum net V d k z T hkT =
      ∑ v ∈ (T.1 ∩ V.image net.cacheAssign).attach,
        z (d (profileUser net v.1 (Finset.mem_inter.mp v.2).2))
          ⟨(insert (net.cacheAssign k) T.1).erase v.1, Finset.mem_filter.mpr
            ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
              rw [Finset.card_erase_of_mem (Finset.mem_insert_of_mem (Finset.mem_inter.mp v.2).1),
                Finset.card_insert_of_notMem hkT, (Finset.mem_powersetCard.mp T.2).2]; omega⟩,
             Finset.mem_erase.mpr ⟨fun hvk ↦ hkT (hvk ▸ (Finset.mem_inter.mp v.2).1),
               Finset.mem_insert_self _ T.1⟩⟩⟩ := by rfl

/-- Local subpacket recovery map for user `k ∈ V` using only its cached subpackets `z` and the
transmitted real-user XOR packets `msg`. -/
noncomputable def decodeSubpacket {H K L t B : ℕ} {File : Type*}
    (net : MultiAPNetwork H K L) (V : Finset (Fin K)) (d : Fin K → File)
    (k : Fin K) (hk : k ∈ V) (z : mnCacheType (Fin L) File t B (net.cacheAssign k))
    (msg : ↥(transmittedSubsets net V t) → (Fin B → ZMod 2))
    (T : ↥((Finset.univ : Finset (Fin L)).powersetCard t)) : Fin B → ZMod 2 :=
  if hkT : net.cacheAssign k ∈ T.1 then z (d k) ⟨T.1, Finset.mem_filter.mpr ⟨T.2, hkT⟩⟩
  else msg ⟨insert (net.cacheAssign k) T.1,
    insert_cacheAssign_mem_transmittedSubsets net hk T hkT⟩ +
    cachedPartnerSum net V d k z T hkT

/-- When `net.cacheAssign k ∈ T.1`, `decodeSubpacket` reads user `k`'s cache directly. -/
@[simp]
theorem decodeSubpacket_of_mem {H K L t B : ℕ} {File : Type*}
    (net : MultiAPNetwork H K L) (V : Finset (Fin K)) (d : Fin K → File)
    (k : Fin K) (hk : k ∈ V) (z : mnCacheType (Fin L) File t B (net.cacheAssign k))
    (msg : ↥(transmittedSubsets net V t) → (Fin B → ZMod 2))
    (T : ↥((Finset.univ : Finset (Fin L)).powersetCard t)) (hkT : net.cacheAssign k ∈ T.1) :
    decodeSubpacket net V d k hk z msg T = z (d k) ⟨T.1, Finset.mem_filter.mpr ⟨T.2, hkT⟩⟩ := by
  change (if hkT' : net.cacheAssign k ∈ T.1 then _ else _) = _; rw [dite_eq_left hkT]

/-- When `net.cacheAssign k ∉ T.1`, `decodeSubpacket` XORs the transmitted packet on
`insert (net.cacheAssign k) T.1` with `cachedPartnerSum`. -/
@[simp]
theorem decodeSubpacket_of_notMem {H K L t B : ℕ} {File : Type*}
    (net : MultiAPNetwork H K L) (V : Finset (Fin K)) (d : Fin K → File)
    (k : Fin K) (hk : k ∈ V) (z : mnCacheType (Fin L) File t B (net.cacheAssign k))
    (msg : ↥(transmittedSubsets net V t) → (Fin B → ZMod 2))
    (T : ↥((Finset.univ : Finset (Fin L)).powersetCard t)) (hkT : net.cacheAssign k ∉ T.1) :
    decodeSubpacket net V d k hk z msg T =
      msg ⟨insert (net.cacheAssign k) T.1,
        insert_cacheAssign_mem_transmittedSubsets net hk T hkT⟩ +
        cachedPartnerSum net V d k z T hkT := by
  change (if hkT' : net.cacheAssign k ∈ T.1 then _ else _) = _; rw [dite_eq_right hkT]

/-- Missing-subpacket XOR recovery identity for `k ∈ V`: when `net.cacheAssign k ∉ T.1`,
`w (d k) T` equals `transmittedCodeword` on `insert (net.cacheAssign k) T.1` XORed with
`cachedPartnerSum` on `mnPlace t B (net.cacheAssign k) w`. -/
theorem codeword_decode_missing_subfile {H K L t B : ℕ} {File : Type*}
    (net : MultiAPNetwork H K L) {p : Fin H → Bool} {i : Fin H} {V : Finset (Fin K)}
    (hV : net.IsFeasibleSubset p i V) (d : Fin K → File) (w : File → mnFileWord (Fin L) t B)
    {k : Fin K} (hk : k ∈ V) (T : ↥((Finset.univ : Finset (Fin L)).powersetCard t))
    (hkT : net.cacheAssign k ∉ T.1) :
    let S := insert (net.cacheAssign k) T.1
    let hS : S.card = t + 1 := by
      rw [Finset.card_insert_of_notMem hkT, (Finset.mem_powersetCard.mp T.2).2]
    w (d k) T = transmittedCodeword net V d w S hS +
      cachedPartnerSum net V d k (mnPlace t B (net.cacheAssign k) w) T hkT := by
  intro S hS
  have hmn := mnDecode_missing_subfile (extendedDemand net V d) (extendedLibrary w)
    (net.cacheAssign k) T hkT
  rw [extendedDemand_cacheAssign net hV d hk, extendedLibrary_some] at hmn
  rw [hmn, transmittedCodeword_eq_preliminary, preliminaryCodeword_def, cachedPartnerSum_def]
  congr 1
  let g : Fin L → (Fin B → ZMod 2) := fun v ↦
    if hv : v ∈ T.1 then
      extendedLibrary w (extendedDemand net V d v)
        ⟨S.erase v, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
          rw [Finset.card_erase_of_mem (Finset.mem_insert_of_mem hv), hS]; omega⟩⟩
    else 0
  calc (∑ v ∈ T.1.attach,
        extendedLibrary w (extendedDemand net V d v.1) ⟨S.erase v.1, Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, by
            rw [Finset.card_erase_of_mem (Finset.mem_insert_of_mem v.2), hS]; omega⟩⟩)
      = ∑ v ∈ T.1.attach, g v.1 :=
        Finset.sum_congr rfl fun v _ ↦ by dsimp only [g]; rw [dite_eq_left v.2]
    _ = ∑ v ∈ (T.1 ∩ V.image net.cacheAssign).attach, g v.1 :=
        (sum_attach_inter_eq T.1 (V.image net.cacheAssign) g fun v hvT hvV ↦ by
          dsimp only [g]; rw [dite_eq_left hvT, extendedDemand_of_notMem net d hvV,
            extendedLibrary_none]; rfl).symm
    _ = ∑ v ∈ (T.1 ∩ V.image net.cacheAssign).attach,
          mnPlace t B (net.cacheAssign k) w
            (d (profileUser net v.1 (Finset.mem_inter.mp v.2).2)) _ :=
        Finset.sum_congr rfl fun v _ ↦ by
          rw [mnPlace_apply]; dsimp only [g]
          rw [dite_eq_left (Finset.mem_inter.mp v.2).1,
            extendedDemand_of_mem net d (Finset.mem_inter.mp v.2).2, extendedLibrary_some]

/-- **Zero-error decodability**: every real user `k ∈ V` in a feasible subset `V` recovers every
subpacket `w (d k) T` from its cache `mnPlace t B (net.cacheAssign k) w` and the transmitted
real-user XOR codewords `transmittedDelivery net V d w`. -/
theorem codeword_decode_correct {H K L t B : ℕ} {File : Type*}
    (net : MultiAPNetwork H K L) {p : Fin H → Bool} {i : Fin H} {V : Finset (Fin K)}
    (hV : net.IsFeasibleSubset p i V) (d : Fin K → File) (w : File → mnFileWord (Fin L) t B)
    {k : Fin K} (hk : k ∈ V) (T : ↥((Finset.univ : Finset (Fin L)).powersetCard t)) :
    decodeSubpacket net V d k hk (mnPlace t B (net.cacheAssign k) w)
        (transmittedDelivery net V d w) T = w (d k) T := by
  by_cases hkT : net.cacheAssign k ∈ T.1
  · rw [decodeSubpacket_of_mem net V d k hk _ _ T hkT, mnPlace_apply]
  · rw [decodeSubpacket_of_notMem net V d k hk _ _ T hkT, transmittedDelivery_apply]
    exact (codeword_decode_missing_subfile net hV d w hk T hkT).symm

end CodewordFormation

/-! ### Transmission slot positivity and instantaneous rate properties -/

section RateProperties

private lemma choose_succ_lt_choose_succ {a b t : ℕ} (ht : t + 1 ≤ a) (hab : a < b) :
    a.choose (t + 1) < b.choose (t + 1) := by
  have hpas : (a + 1).choose (t + 1) = a.choose t + a.choose (t + 1) := Nat.choose_succ_succ a t
  have hpos : 0 < a.choose t := Nat.choose_pos (by omega)
  have hle : (a + 1).choose (t + 1) ≤ b.choose (t + 1) := Nat.choose_le_choose (t + 1) hab
  omega

/-- For `t < L` and `1 ≤ m`, the number of coded transmission slots is strictly positive. -/
theorem transmissionSlots_pos {L t m : ℕ} (ht : t < L) (hm : 1 ≤ m) :
    0 < transmissionSlots L t m := by
  rw [transmissionSlots_def]
  rcases lt_or_ge (L - m) (t + 1) with hlt | hle
  · rw [Nat.choose_eq_zero_of_lt hlt, Nat.sub_zero]; exact Nat.choose_pos ht
  · have hlt := choose_succ_lt_choose_succ hle (by omega : L - m < L); omega

/-- For `t < L` and `1 ≤ m`, the instantaneous delivery rate is strictly positive. -/
theorem instantRate_pos {L t m : ℕ} (ht : t < L) (hm : 1 ≤ m) : 0 < instantRate L t m := by
  rw [instantRate_def]
  exact div_pos (Nat.cast_pos.mpr (Nat.choose_pos ht.le))
    (Nat.cast_pos.mpr (transmissionSlots_pos ht hm))

/-- Bit-level rate identity: `W_bits` in `transmissionSlots L t m` slots of `W_bits / L.choose t`
bits yields `instantRate L t m`. -/
theorem instantRate_eq_bits_div {L t m : ℕ} (ht : t < L) (hm : 1 ≤ m) {W_bits : ℝ}
    (hW : W_bits ≠ 0) :
    W_bits / ((transmissionSlots L t m : ℝ) * (W_bits / (L.choose t : ℝ))) =
      instantRate L t m := by
  have hch_ne : (L.choose t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos ht.le).ne'
  have hslots_ne : (transmissionSlots L t m : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (transmissionSlots_pos ht hm).ne'
  rw [instantRate_def]; field_simp [hW, hch_ne, hslots_ne]

/-- Every instantaneous delivery rate with `t < L` and `1 ≤ m` is at most `(L.choose t : ℝ)`. -/
theorem instantRate_le_choose {L t m : ℕ} (ht : t < L) (hm : 1 ≤ m) :
    instantRate L t m ≤ (L.choose t : ℝ) := by
  rw [instantRate_def]
  exact div_le_self (Nat.cast_nonneg _) (by exact_mod_cast transmissionSlots_pos ht hm)

/-- Every component of `scheduleRateVector net t p sched` is at most `(L.choose t : ℝ)` when
`t < L`. -/
theorem scheduleRateVector_le_choose {H K L : ℕ} (net : MultiAPNetwork H K L) {t : ℕ}
    (ht : t < L) (p : ActivationPattern H) (sched : PatternSchedule net p) (k : Fin K) :
    scheduleRateVector net t p sched k ≤ (L.choose t : ℝ) := by
  by_cases hex : ∃ i : { i : Fin H // p.isActive i = true }, k ∈ sched.subset i
  · obtain ⟨i, hi⟩ := hex; rw [scheduleRateVector_apply_of_mem hi]
    exact instantRate_le_choose ht
      ((MultiAPNetwork.isFeasibleSubset_iff ..).mp (sched.feasible i)).1.card_pos
  · push Not at hex; rw [scheduleRateVector_apply_of_notMem hex]; exact Nat.cast_nonneg _

/-- For `t < L`, `m ↦ instantRate L t m` is strictly decreasing on `{ m | 1 ≤ m ∧ m ≤ L - t }`. -/
theorem instantRate_strictAntiOn {L t : ℕ} (ht : t < L) :
    StrictAntiOn (instantRate L t) { m : ℕ | 1 ≤ m ∧ m ≤ L - t } := by
  intro m₁ ⟨hm₁_ge, _⟩ m₂ ⟨_, hm₂_le⟩ hlt
  have hslots_lt : transmissionSlots L t m₁ < transmissionSlots L t m₂ := by
    rw [transmissionSlots_def, transmissionSlots_def]
    have hchoose_lt : (L - m₂).choose (t + 1) < (L - m₁).choose (t + 1) := by
      rcases lt_or_ge (L - m₂) (t + 1) with hlt2 | hle2
      · rw [Nat.choose_eq_zero_of_lt hlt2]; exact Nat.choose_pos (by omega)
      · exact choose_succ_lt_choose_succ hle2 (by omega)
    have hchoose_le := Nat.choose_le_choose (t + 1) (Nat.sub_le L m₁); omega
  rw [instantRate_def, instantRate_def]
  exact div_lt_div_of_pos_left (Nat.cast_pos.mpr (Nat.choose_pos ht.le))
    (Nat.cast_pos.mpr (transmissionSlots_pos ht hm₁_ge)) (by exact_mod_cast hslots_lt)

/-- For `t < L` and `L - t ≤ m`, `instantRate L t m` stays constant at
`(L.choose t : ℝ) / (L.choose (t + 1) : ℝ)`. -/
theorem instantRate_const_of_ge {L t m : ℕ} (ht : t < L) (hm : L - t ≤ m) :
    instantRate L t m = (L.choose t : ℝ) / (L.choose (t + 1) : ℝ) := by
  have h0 : (L - m).choose (t + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
  rw [instantRate_def, transmissionSlots_def, h0, Nat.sub_zero]

/-- Closed-form plateau rate `((t : ℝ) + 1) / ((L : ℝ) - (t : ℝ))` for `t < L` and `L - t ≤ m`. -/
theorem instantRate_const_eq_div {L t m : ℕ} (ht : t < L) (hm : L - t ≤ m) :
    instantRate L t m = ((t : ℝ) + 1) / ((L : ℝ) - (t : ℝ)) := by
  rw [instantRate_const_of_ge ht hm]
  have hch_ne : (L.choose (t + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos ht).ne'
  have hsub_ne : (L : ℝ) - (t : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ht.ne')
  have hid : (L.choose (t + 1) : ℝ) * ((t : ℝ) + 1) = ((L : ℝ) - (t : ℝ)) * (L.choose t : ℝ) := by
    rw [mul_comm ((L : ℝ) - (t : ℝ)), ← Nat.cast_sub ht.le]
    exact_mod_cast Nat.choose_succ_right_eq L t
  rw [div_eq_div_iff hch_ne hsub_ne]; linarith [hid]

/-- For `t < L`, `m ↦ instantRate L t m` is antitone on `{ m : ℕ | 1 ≤ m ∧ m ≤ L }` (strictly
decreasing on `[1, L - t]` and constant on `[L - t, L]`). -/
theorem instantRate_antitoneOn {L t : ℕ} (ht : t < L) :
    AntitoneOn (instantRate L t) { m : ℕ | 1 ≤ m ∧ m ≤ L } := by
  intro m₁ ⟨hm₁_ge, _⟩ m₂ ⟨hm₂_ge, _⟩ hle
  rcases le_or_gt m₂ (L - t) with hm₂_le | hm₂_gt
  · exact (instantRate_strictAntiOn ht).antitoneOn ⟨hm₁_ge, hle.trans hm₂_le⟩ ⟨hm₂_ge, hm₂_le⟩ hle
  · rcases le_or_gt m₁ (L - t) with hm₁_le | hm₁_gt
    · rw [instantRate_const_of_ge ht hm₂_gt.le, ← instantRate_const_of_ge ht (le_refl (L - t))]
      exact (instantRate_strictAntiOn ht).antitoneOn ⟨hm₁_ge, hm₁_le⟩ ⟨by omega, le_rfl⟩ hm₁_le
    · rw [instantRate_const_of_ge ht hm₁_gt.le, instantRate_const_of_ge ht hm₂_gt.le]

end RateProperties

end Papers.arxiv_2603_28372

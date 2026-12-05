module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Min Tang and Wenjing He,
   "On a problem of minimal additive complements for not eventually periodic S-difference sets",
   arXiv:2607.27059 (v1), https://arxiv.org/abs/2607.27059v1. Original paper copyright (c) 2026
   Min Tang and Wenjing He, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_27059.Defs

import Mathlib.Tactic.Linarith
import PaperLib.Combinatorics.Additive.MinimalAddComplement.Dilation

/-!
# Scaling Lemma and GCD Reduction for INEP S-Difference Sets

This module formalizes Section 2 Lemma `\label{lem2}` (scaling preservation of `S`-difference sets,
INEP `S`-difference sets, and minimal additive complements under positive integer dilation
`W ↦ (d * ·) '' W`) together with the `Finset ℕ` GCD-reduction lemmas used to reduce a general
difference set `S` with `gcd(S) = d ≥ 1` to the coprime set `S₀ = S / d` with `gcd(S₀) = 1`, all
inside `namespace Papers.arxiv_2607_27059`.

## Main declarations

- `Papers.arxiv_2607_27059.isDiffSet_image_mul`,
  `Papers.arxiv_2607_27059.isInepDiffSet_image_mul`,
  `Papers.arxiv_2607_27059.hasMinimalAddComplement_image_mul`:
  dilation preservation for `S`-difference sets, INEP `S`-difference sets, and minimal additive
  complements.
- `Papers.arxiv_2607_27059.scale_hasMinimalAddComplement_of_isDiffSet`,
  `Papers.arxiv_2607_27059.scale_hasMinimalAddComplement_of_isInepDiffSet`:
  Section 2 scaling lemma for `S`-difference sets and INEP `S`-difference sets.
- `Papers.arxiv_2607_27059.gcd_id_pos_of_pos`,
  `Papers.arxiv_2607_27059.mem_image_div_gcd_pos`,
  `Papers.arxiv_2607_27059.gcd_image_div_gcd_eq_one`,
  `Papers.arxiv_2607_27059.image_mul_image_div_gcd_eq`,
  `Papers.arxiv_2607_27059.card_image_div_gcd`:
  GCD-reduction lemmas for finite sets of positive natural numbers.

## Source correspondence

Corresponds to Section 2 Lemma `\label{lem2}` and the GCD-reduction step in the proof of
Theorem `\label{thm1}` of `arXiv:2607.27059v1`:

- `\label{lem2}`: `isDiffSet_image_mul`, `isInepDiffSet_image_mul`,
  `hasMinimalAddComplement_image_mul`, `scale_hasMinimalAddComplement_of_isDiffSet`,
  `scale_hasMinimalAddComplement_of_isInepDiffSet`.
- Section 3 GCD reduction: `gcd_id_pos_of_pos`, `mem_image_div_gcd_pos`,
  `gcd_image_div_gcd_eq_one`, `image_mul_image_div_gcd_eq`, `card_image_div_gcd`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_27059

/-! ### 1. Dilation preservation and Section 2 scaling lemma -/

/-- Scaling preservation of `IsDiffSet`: if `1 ≤ d` and `W` is an `S₀`-difference set, then
`(d * ·) '' W` is an `(S₀.image (d * ·))`-difference set. -/
theorem isDiffSet_image_mul {d : ℕ} (hd : 1 ≤ d) {S₀ : Finset ℕ} {W : Set ℕ}
    (hW : IsDiffSet S₀ W) :
    IsDiffSet (S₀.image (d * ·)) ((d * ·) '' W) := by
  rw [isDiffSet_iff] at hW ⊢
  have hmono : StrictMono (d * ·) := fun a b hab ↦ Nat.mul_lt_mul_of_pos_left hab hd
  have hW_inf : W.Infinite := hW.1
  have hdW_inf : ((d * ·) '' W).Infinite := hW_inf.image hmono.injective.injOn
  have hnth_eq : ∀ i : ℕ, Nat.nth (· ∈ (d * ·) '' W) i = d * Nat.nth (· ∈ W) i := by
    intro i
    have hcomp := Nat.nth_comp_of_strictMono (p := (· ∈ (d * ·) '' W)) hmono
      (fun k ⟨w, _, hwk⟩ ↦ ⟨w, hwk⟩) (fun hf ↦ absurd hf hdW_inf) (n := i)
    have hpred : (fun j : ℕ ↦ d * j ∈ (d * ·) '' W) = (· ∈ W) := by
      funext j
      exact propext ⟨fun ⟨w, hw, hweq⟩ ↦ (hmono.injective hweq) ▸ hw, fun hj ↦ ⟨j, hj, rfl⟩⟩
    rw [hpred] at hcomp
    exact hcomp.symm
  refine ⟨hdW_inf, fun i ↦ ?_, fun s hs ↦ ?_⟩
  · rw [hnth_eq (i + 1), hnth_eq i, ← Nat.mul_sub_left_distrib]
    exact Finset.mem_image_of_mem (d * ·) (hW.2.1 i)
  · obtain ⟨s₀, hs₀, rfl⟩ := Finset.mem_image.mp hs
    have hset_eq :
        {i : ℕ | Nat.nth (· ∈ (d * ·) '' W) (i + 1) - Nat.nth (· ∈ (d * ·) '' W) i = d * s₀} =
          {i : ℕ | Nat.nth (· ∈ W) (i + 1) - Nat.nth (· ∈ W) i = s₀} := by
      ext i
      simp only [Set.mem_ofPred_eq, hnth_eq (i + 1), hnth_eq i, ← Nat.mul_sub_left_distrib]
      exact ⟨fun h ↦ hmono.injective h, fun h ↦ congrArg (d * ·) h⟩
    rw [hset_eq]
    exact hW.2.2 s₀ hs₀

/-- Scaling preservation of `IsInepDiffSet`: if `1 ≤ d` and `W` is an INEP `S₀`-difference set,
then `(d * ·) '' W` is an INEP `(S₀.image (d * ·))`-difference set. -/
theorem isInepDiffSet_image_mul {d : ℕ} (hd : 1 ≤ d) {S₀ : Finset ℕ} {W : Set ℕ}
    (hW : IsInepDiffSet S₀ W) :
    IsInepDiffSet (S₀.image (d * ·)) ((d * ·) '' W) := by
  rw [isInepDiffSet_iff] at hW ⊢
  refine ⟨isDiffSet_image_mul hd hW.1, ?_⟩
  rw [isEventuallyPeriodicSet_image_mul_iff hd]
  exact hW.2

/-- Scaling preservation for minimal additive complements on `Set ℕ`: if `1 ≤ d` and `W` has a
minimal additive complement in `ℤ`, then so does `(d * ·) '' W`. -/
theorem hasMinimalAddComplement_image_mul {d : ℕ} (hd : 1 ≤ d) {W : Set ℕ}
    (hW : HasMinimalAddComplement W) :
    HasMinimalAddComplement ((d * ·) '' W) := by
  rw [hasMinimalAddComplement_iff] at hW ⊢
  obtain ⟨C, hC⟩ := hW
  exact ⟨PaperLib.MinimalAddComplement.dilateAddComplement d C,
    (PaperLib.MinimalAddComplement.isMinimalAddComplement_dilateAddComplement_image_natCast_iff
      hd).mpr hC⟩

/-- **Scaling lemma (Section 2)**: if `1 ≤ d`, `W` is an `S₀`-difference set, and
`W` has a minimal additive complement, then `(d * ·) '' W` is an `(S₀.image (d * ·))`-difference
set and has a minimal additive complement. -/
theorem scale_hasMinimalAddComplement_of_isDiffSet {d : ℕ} (hd : 1 ≤ d) {S₀ : Finset ℕ}
    {W : Set ℕ} (hW : IsDiffSet S₀ W) (hC : HasMinimalAddComplement W) :
    IsDiffSet (S₀.image (d * ·)) ((d * ·) '' W) ∧
      HasMinimalAddComplement ((d * ·) '' W) :=
  ⟨isDiffSet_image_mul hd hW, hasMinimalAddComplement_image_mul hd hC⟩

/-- **INEP scaling lemma (Section 2)**: if `1 ≤ d`, `W` is an INEP `S₀`-difference
set, and `W` has a minimal additive complement, then `(d * ·) '' W` is an INEP
`(S₀.image (d * ·))`-difference set and has a minimal additive complement. -/
theorem scale_hasMinimalAddComplement_of_isInepDiffSet {d : ℕ} (hd : 1 ≤ d) {S₀ : Finset ℕ}
    {W : Set ℕ} (hW : IsInepDiffSet S₀ W) (hC : HasMinimalAddComplement W) :
    IsInepDiffSet (S₀.image (d * ·)) ((d * ·) '' W) ∧
      HasMinimalAddComplement ((d * ·) '' W) :=
  ⟨isInepDiffSet_image_mul hd hW, hasMinimalAddComplement_image_mul hd hC⟩

/-! ### 2. GCD reduction for finite sets of positive natural numbers -/

/-- Positivity of `S.gcd id` for a nonempty finite set `S : Finset ℕ` of positive integers. -/
theorem gcd_id_pos_of_pos {S : Finset ℕ} (hne : S.Nonempty) (hpos : ∀ s ∈ S, 0 < s) :
    0 < S.gcd id := by
  obtain ⟨s₀, hs₀⟩ := hne
  exact Nat.pos_of_dvd_of_pos (Finset.gcd_dvd hs₀) (hpos s₀ hs₀)

/-- Every element of `S.image (· / S.gcd id)` is positive when all elements of `S` are positive. -/
theorem mem_image_div_gcd_pos {S : Finset ℕ} (hpos : ∀ s ∈ S, 0 < s) :
    ∀ s ∈ S.image (· / S.gcd id), 0 < s := by
  intro s hs
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hs
  have hd_dvd : S.gcd id ∣ a := Finset.gcd_dvd ha
  have hd_pos : 0 < S.gcd id := gcd_id_pos_of_pos ⟨a, ha⟩ hpos
  exact Nat.div_pos (Nat.le_of_dvd (hpos a ha) hd_dvd) hd_pos

/-- Dividing a nonempty finite set of positive integers by its GCD yields a set with GCD `1`. -/
theorem gcd_image_div_gcd_eq_one {S : Finset ℕ} (hne : S.Nonempty) (hpos : ∀ s ∈ S, 0 < s) :
    (S.image (· / S.gcd id)).gcd id = 1 := by
  let d := S.gcd id
  let S₀ := S.image (· / d)
  let g := S₀.gcd id
  have hd_pos : 0 < d := gcd_id_pos_of_pos hne hpos
  obtain ⟨s₀, hs₀⟩ := hne
  have hg_pos : 0 < g := by
    have hs₀_mem : s₀ / d ∈ S₀ := Finset.mem_image_of_mem _ hs₀
    exact Nat.pos_of_dvd_of_pos (Finset.gcd_dvd hs₀_mem)
      (mem_image_div_gcd_pos hpos _ hs₀_mem)
  have hdg_dvd_d : d * g ∣ d := by
    refine Finset.dvd_gcd fun a ha ↦ ?_
    have ha_div : d * (a / d) = a := Nat.mul_div_cancel' (Finset.gcd_dvd ha)
    have hg_dvd : g ∣ a / d := Finset.gcd_dvd (Finset.mem_image_of_mem _ ha)
    exact ha_div ▸ Nat.mul_dvd_mul_left d hg_dvd
  have hle : d * g ≤ d := Nat.le_of_dvd hd_pos hdg_dvd_d
  nlinarith

/-- Reconstructing `S` by scaling `S.image (· / S.gcd id)` by `S.gcd id`. -/
theorem image_mul_image_div_gcd_eq (S : Finset ℕ) :
    (S.image (· / S.gcd id)).image (S.gcd id * ·) = S := by
  ext a
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    exact (Nat.mul_div_cancel' (Finset.gcd_dvd hb)).symm ▸ hb
  · intro ha
    exact ⟨a / S.gcd id, ⟨a, ha, rfl⟩, Nat.mul_div_cancel' (Finset.gcd_dvd ha)⟩

/-- Dividing `S` by `S.gcd id` preserves cardinality. -/
theorem card_image_div_gcd (S : Finset ℕ) :
    (S.image (· / S.gcd id)).card = S.card := by
  refine Finset.card_image_of_injOn fun a ha b hb hab ↦ ?_
  have hda : S.gcd id ∣ a := Finset.gcd_dvd ha
  have hdb : S.gcd id ∣ b := Finset.gcd_dvd hb
  have ha_eq := Nat.mul_div_cancel' hda
  have hb_eq := Nat.mul_div_cancel' hdb
  have hmul : S.gcd id * (a / S.gcd id) = S.gcd id * (b / S.gcd id) := congrArg (S.gcd id * ·) hab
  rw [← ha_eq, ← hb_eq, hmul]

end Papers.arxiv_2607_27059

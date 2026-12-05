module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Murali Menon, "Two Questions on
   $G$-harmonic Tuples", arXiv:2608.15873, https://arxiv.org/abs/2608.15873. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Perm.Fin
public import Papers.arxiv_2608_15873.Preliminaries

import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.FinCases

/-!
# Impossibility of the Margolis–Schnabel Length-`5` Harmonic Tuple Pattern

This module formalizes the subgroup intersection obstruction, the Margolis–Schnabel
$\alpha$-parameter restriction, and the unconditional impossibility of every length-`5` tuple in
the family `(3 * r₁, 3 * r₂, 6 * r₃, 6 * r₄, 6 * r₅)` with pairwise coprime positive `r₁, …, r₅`
and odd `r₁, r₂` from Murali Menon, *Two Questions on $G$-Harmonic Tuples* (`arXiv:2608.15873`), in
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2608_15873.not_subgroupAlpha_three_one_one`: for any group `G`, subgroups
  `U₃, U₄, U₅ ≤ G` of indices `6 * r₃`, `6 * r₄`, `6 * r₅` with `r₃, r₄, r₅` pairwise coprime and
  `¬ 3 ∣ r₃ * r₄ * r₅` cannot simultaneously satisfy `subgroupAlpha U₃ U₄ = 3`,
  `subgroupAlpha U₃ U₅ = 1`, and `subgroupAlpha U₄ U₅ = 1`.
- `Papers.arxiv_2608_15873.exists_subgroupAlpha_three_one_one_of_three_dvd`: sharpness witness
  showing that the hypothesis `¬ 3 ∣ r₃ * r₄ * r₅` in `not_subgroupAlpha_three_one_one` cannot be
  omitted, exhibited on the non-abelian group `Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)` with
  `(r₃, r₄, r₅) = (1, 1, 3)`.
- `Papers.arxiv_2608_15873.exists_nonAbelian_three_six_index_subgroups`: non-vacuity witness
  exhibiting subgroups `U₃, U₄, U₅` of indices `6, 12, 30` (`(r₃, r₄, r₅) = (1, 2, 5)`,
  `¬ 3 ∣ 1 * 2 * 5`) in a finite non-abelian group satisfying all hypotheses of
  `not_subgroupAlpha_three_one_one`.
- `Papers.arxiv_2608_15873.margolis_schnabel_lemma_4_6`: for any group `G` and subgroups
  `U : Fin 5 → Subgroup G` of indices `3 * r 0, 3 * r 1, 6 * r 2, 6 * r 3, 6 * r 4` with positive
  pairwise coprime `r i` and odd `r 0, r 1`, pairwise disjointness of left cosets `g i • U i`
  forces, up to a permutation of `{0, 1}` and a permutation of `{2, 3, 4}`, the exact
  Margolis–Schnabel `subgroupAlpha` table together with `3 ∣ r (f 1)` and `2 ∣ r (f 2)`.
- `Papers.arxiv_2608_15873.not_isGHarmonic_three_three_six_six_six` and
  `Papers.arxiv_2608_15873.not_isGHarmonic_ms46_pattern`: for every group `G` and pairwise
  coprime positive integers `r₁, …, r₅` with `r₁, r₂` odd, `(3 * r₁, 3 * r₂, 6 * r₃, 6 * r₄,
  6 * r₅)` is not $G$-harmonic, together with concrete instances `(3, 9, 12, 30, 42)` and
  `(3, 15, 42, 66, 78)`.

## Source correspondence

- `main.tex`, Section 1, Lemma 1.1 (,
  lines 47–61): `margolis_schnabel_lemma_4_6`.
- `main.tex`, Section 4, Proposition 4.1 (,
  lines 172–213): `not_subgroupAlpha_three_one_one`,
  `exists_subgroupAlpha_three_one_one_of_three_dvd`,
  `exists_nonAbelian_three_six_index_subgroups`.
- `main.tex`, Section 4, Theorem 4.2
  (, lines 215–229): `not_isGHarmonic_three_three_six_six_six`,
  `not_isGHarmonic_ms46_pattern`, `not_isGHarmonic_three_nine_twelve_thirty_fortytwo`,
  `not_isGHarmonic_three_fifteen_fortytwo_sixtysix_seventyeight`.

## Formalization Notes

None.
-/

public section
open scoped Pointwise
namespace Papers.arxiv_2608_15873

/-! ### 1. Arithmetic of pairwise coprime index multiples -/
section CoprimeIndexArithmetic

private lemma coprime_three_of_not_dvd {n : ℕ} (h : ¬ 3 ∣ n) : Nat.Coprime 3 n :=
  (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr h

private lemma coprime_five_of_not_dvd {n : ℕ} (h : ¬ 5 ∣ n) : Nat.Coprime 5 n :=
  (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr h

private lemma coprime_two_of_odd {n : ℕ} (h : Odd n) : Nat.Coprime n 2 := by
  rw [Nat.coprime_two_right]
  exact h

private lemma gcd_mul_left_of_coprime (k : ℕ) {a b : ℕ} (hab : a.Coprime b) :
    Nat.gcd (k * a) (k * b) = k := by
  rw [Nat.gcd_mul_left, hab.gcd_eq_one, mul_one]

private lemma lcm_mul_left_of_coprime (k : ℕ) {a b : ℕ} (hab : a.Coprime b) :
    Nat.lcm (k * a) (k * b) = k * a * b := by
  rw [Nat.lcm_mul_left, hab.lcm_eq_mul, mul_assoc]

private lemma gcd_three_mul_six_mul {a b : ℕ} (hab : a.Coprime b) (ha : Odd a) :
    Nat.gcd (3 * a) (6 * b) = 3 := by
  have hc : a.Coprime (2 * b) := (coprime_two_of_odd ha).mul_right hab
  simpa only [show 6 * b = 3 * (2 * b) by ring] using gcd_mul_left_of_coprime 3 hc

private lemma lcm_three_mul_six_mul {a b : ℕ} (hab : a.Coprime b) (ha : Odd a) :
    Nat.lcm (3 * a) (6 * b) = 6 * a * b := by
  have hc : a.Coprime (2 * b) := (coprime_two_of_odd ha).mul_right hab
  calc Nat.lcm (3 * a) (6 * b)
      = Nat.lcm (3 * a) (3 * (2 * b)) := by rw [show 6 * b = 3 * (2 * b) by ring]
    _ = 3 * a * (2 * b) := lcm_mul_left_of_coprime 3 hc
    _ = 6 * a * b := by ring

private lemma lcm_triple_eighteen_six_six {r₃ r₄ r₅ : ℕ}
    (h45 : r₄.Coprime r₅) (hndvd5 : ¬ 3 ∣ r₅) :
    Nat.lcm (Nat.lcm (18 * r₃ * r₄) (6 * r₃ * r₅)) (6 * r₄ * r₅) = 18 * r₃ * r₄ * r₅ := by
  have hc35 : Nat.Coprime 3 r₅ := coprime_three_of_not_dvd hndvd5
  have hc : (3 * r₄).Coprime r₅ := hc35.mul_left h45
  have h12 : Nat.lcm (18 * r₃ * r₄) (6 * r₃ * r₅) = 18 * r₃ * r₄ * r₅ := by
    calc Nat.lcm (18 * r₃ * r₄) (6 * r₃ * r₅)
        = Nat.lcm ((6 * r₃) * (3 * r₄)) ((6 * r₃) * r₅) := by ring_nf
      _ = (6 * r₃) * (3 * r₄) * r₅ := lcm_mul_left_of_coprime (6 * r₃) hc
      _ = 18 * r₃ * r₄ * r₅ := by ring
  rw [h12]
  exact Nat.lcm_eq_left ⟨3 * r₃, by ring⟩

private lemma lcm_01j_eq {r₀ r₁ rj a01 a0j a1j : ℕ}
    (h01 : r₀.Coprime r₁)
    (hodd0 : Odd r₀) (hodd1 : Odd r₁)
    (ha01 : a01 = 1 ∨ a01 = 2) (ha0j : a0j = 1 ∨ a0j = 2) (ha1j : a1j = 1 ∨ a1j = 2) :
    Nat.lcm (Nat.lcm (3 * r₀ * r₁ * a01) (6 * r₀ * rj * a0j)) (6 * r₁ * rj * a1j) =
      6 * r₀ * r₁ * rj * Nat.lcm a0j a1j := by
  have h_pair : Nat.lcm (r₀ * a0j) (r₁ * a1j) = r₀ * r₁ * Nat.lcm a0j a1j := by
    rcases ha0j with rfl | rfl <;> rcases ha1j with rfl | rfl
    · simp [h01.lcm_eq_mul]
    · have hc : r₀.Coprime (r₁ * 2) := h01.mul_right (coprime_two_of_odd hodd0)
      simpa only [mul_one, Nat.lcm_one_left, mul_assoc] using hc.lcm_eq_mul
    · have hc : (r₀ * 2).Coprime r₁ := h01.mul_left (coprime_two_of_odd hodd1).symm
      calc Nat.lcm (r₀ * 2) (r₁ * 1)
          = (r₀ * 2) * r₁ := by simpa only [mul_one] using hc.lcm_eq_mul
        _ = r₀ * r₁ * 2 := by ring
        _ = r₀ * r₁ * Nat.lcm 2 1 := by rfl
    · calc Nat.lcm (r₀ * 2) (r₁ * 2)
          = Nat.lcm (2 * r₀) (2 * r₁) := by rw [mul_comm r₀ 2, mul_comm r₁ 2]
        _ = 2 * r₀ * r₁ := lcm_mul_left_of_coprime 2 h01
        _ = r₀ * r₁ * 2 := by ring
        _ = r₀ * r₁ * Nat.lcm 2 2 := by rfl
  have h_right :
      Nat.lcm (6 * r₀ * rj * a0j) (6 * r₁ * rj * a1j) =
        6 * r₀ * r₁ * rj * Nat.lcm a0j a1j := by
    calc Nat.lcm (6 * r₀ * rj * a0j) (6 * r₁ * rj * a1j)
        = Nat.lcm ((6 * rj) * (r₀ * a0j)) ((6 * rj) * (r₁ * a1j)) := by ring_nf
      _ = (6 * rj) * Nat.lcm (r₀ * a0j) (r₁ * a1j) := Nat.lcm_mul_left _ _ _
      _ = (6 * rj) * (r₀ * r₁ * Nat.lcm a0j a1j) := by rw [h_pair]
      _ = 6 * r₀ * r₁ * rj * Nat.lcm a0j a1j := by ring
  have hdvd_first : 3 * r₀ * r₁ * a01 ∣ 6 * r₀ * r₁ * rj * Nat.lcm a0j a1j := by
    rcases ha01 with rfl | rfl
    · exact ⟨2 * rj * Nat.lcm a0j a1j, by ring⟩
    · exact ⟨rj * Nat.lcm a0j a1j, by ring⟩
  have hcomm :
      Nat.lcm (Nat.lcm (3 * r₀ * r₁ * a01) (6 * r₀ * rj * a0j)) (6 * r₁ * rj * a1j) =
        Nat.lcm (3 * r₀ * r₁ * a01) (Nat.lcm (6 * r₀ * rj * a0j) (6 * r₁ * rj * a1j)) :=
    Nat.lcm_assoc _ _ _
  rw [hcomm, h_right]
  exact Nat.lcm_eq_right hdvd_first

end CoprimeIndexArithmetic

/-! ### 2. Subgroup triple-intersection obstruction -/
section TripleObstruction

private lemma natCard_le_of_subset {α : Type*} [Finite α] {s t : Set α} (h : s ⊆ t) :
    Nat.card s ≤ Nat.card t :=
  Nat.card_le_card_of_injective (Set.inclusion h) (Set.inclusion_injective h)

private lemma eq_of_subset_of_natCard_le {α : Type*} [Finite α] {s t : Set α}
    (h : s ⊆ t) (hc : Nat.card t ≤ Nat.card s) : s = t := by
  refine Set.Subset.antisymm h fun x hxt ↦ ?_
  by_contra hxs
  let e : s ⊕ Unit → t := Sum.elim (Set.inclusion h) (fun _ ↦ ⟨x, hxt⟩)
  have hinj : Function.Injective e := by
    rintro (a | ⟨⟩) (b | ⟨⟩) hab
    · exact congrArg Sum.inl (Set.inclusion_injective h hab)
    · exfalso
      have hval : a.1 = x := congrArg Subtype.val hab
      exact hxs (hval ▸ a.2)
    · exfalso
      have hval : b.1 = x := congrArg Subtype.val hab.symm
      exact hxs (hval ▸ b.2)
    · rfl
  have hle := Nat.card_le_card_of_injective e hinj
  have hunit : Nat.card Unit = 1 := Nat.card_unique
  rw [Nat.card_sum, hunit] at hle
  omega

private lemma lcm_index_inf_triple_dvd {G : Type*} [Group G] (A B C : Subgroup G) :
    Nat.lcm (Nat.lcm (A ⊓ B).index (A ⊓ C).index) (B ⊓ C).index ∣ (A ⊓ (B ⊓ C)).index := by
  refine Nat.lcm_dvd (Nat.lcm_dvd ?_ ?_) ?_
  · rw [← Subgroup.relIndex_mul_index (show A ⊓ (B ⊓ C) ≤ A ⊓ B from
      inf_le_inf_left A inf_le_left)]
    exact dvd_mul_left _ _
  · rw [← Subgroup.relIndex_mul_index (show A ⊓ (B ⊓ C) ≤ A ⊓ C from
      inf_le_inf_left A inf_le_right)]
    exact dvd_mul_left _ _
  · rw [← Subgroup.relIndex_mul_index (show A ⊓ (B ⊓ C) ≤ B ⊓ C from inf_le_right)]
    exact dvd_mul_left _ _

/-- **Triple-subgroup intersection obstruction**: if `U₃, U₄, U₅` are subgroups of a group `G` of
indices `6 * r₃`, `6 * r₄`, `6 * r₅` where `r₃, r₄, r₅` are pairwise coprime and
`¬ 3 ∣ r₃ * r₄ * r₅`, then `subgroupAlpha U₃ U₄ = 3`, `subgroupAlpha U₃ U₅ = 1`, and
`subgroupAlpha U₄ U₅ = 1` cannot hold simultaneously. -/
theorem not_subgroupAlpha_three_one_one {G : Type*} [Group G]
    {U₃ U₄ U₅ : Subgroup G} {r₃ r₄ r₅ : ℕ}
    (h3 : U₃.index = 6 * r₃) (h4 : U₄.index = 6 * r₄) (h5 : U₅.index = 6 * r₅)
    (h34 : r₃.Coprime r₄) (h35 : r₃.Coprime r₅) (h45 : r₄.Coprime r₅)
    (hndvd3 : ¬ 3 ∣ r₃ * r₄ * r₅) :
    ¬ (subgroupAlpha U₃ U₄ = 3 ∧ subgroupAlpha U₃ U₅ = 1 ∧ subgroupAlpha U₄ U₅ = 1) := by
  rintro ⟨ha34, ha35, ha45⟩
  have hprod_ne : r₃ * r₄ * r₅ ≠ 0 := fun h0 ↦ hndvd3 (h0 ▸ dvd_zero 3)
  have hr3 : 0 < r₃ := Nat.pos_of_ne_zero fun h0 ↦ hprod_ne (by simp [h0])
  have hr4 : 0 < r₄ := Nat.pos_of_ne_zero fun h0 ↦ hprod_ne (by simp [h0])
  have hr5 : 0 < r₅ := Nat.pos_of_ne_zero fun h0 ↦ hprod_ne (by simp [h0])
  have hndvd5 : ¬ 3 ∣ r₅ := fun hd ↦ hndvd3 (dvd_mul_of_dvd_right hd (r₃ * r₄))
  let fam : Fin 3 → Subgroup G := ![U₃, U₄, U₅]
  have hfam_fin : ∀ i, (fam i).FiniteIndex := by
    intro i
    fin_cases i
    · exact ⟨by change U₃.index ≠ 0; omega⟩
    · exact ⟨by change U₄.index ≠ 0; omega⟩
    · exact ⟨by change U₅.index ≠ 0; omega⟩
  let N := normalCoreInf fam
  have : Finite (G ⧸ N) := finite_quotient_normalCoreInf fam hfam_fin
  let V₃ : Subgroup (G ⧸ N) := (fam 0).map (QuotientGroup.mk' N)
  let V₄ : Subgroup (G ⧸ N) := (fam 1).map (QuotientGroup.mk' N)
  let V₅ : Subgroup (G ⧸ N) := (fam 2).map (QuotientGroup.mk' N)
  have hV3 : V₃.index = 6 * r₃ := (index_map_mk'_normalCoreInf fam 0).trans h3
  have hV4 : V₄.index = 6 * r₄ := (index_map_mk'_normalCoreInf fam 1).trans h4
  have hV5 : V₅.index = 6 * r₅ := (index_map_mk'_normalCoreInf fam 2).trans h5
  have hVa34 : subgroupAlpha V₃ V₄ = 3 :=
    (subgroupAlpha_map_mk'_normalCoreInf fam 0 1).trans ha34
  have hVa35 : subgroupAlpha V₃ V₅ = 1 :=
    (subgroupAlpha_map_mk'_normalCoreInf fam 0 2).trans ha35
  have hVa45 : subgroupAlpha V₄ V₅ = 1 :=
    (subgroupAlpha_map_mk'_normalCoreInf fam 1 2).trans ha45
  have hgcd34 : Nat.gcd V₃.index V₄.index = 6 := by
    rw [hV3, hV4]; exact gcd_mul_left_of_coprime 6 h34
  have hgcd35 : Nat.gcd V₃.index V₅.index = 6 := by
    rw [hV3, hV5]; exact gcd_mul_left_of_coprime 6 h35
  have hlcm34 : Nat.lcm V₃.index V₄.index = 6 * r₃ * r₄ := by
    rw [hV3, hV4]; exact lcm_mul_left_of_coprime 6 h34
  have hlcm35 : Nat.lcm V₃.index V₅.index = 6 * r₃ * r₅ := by
    rw [hV3, hV5]; exact lcm_mul_left_of_coprime 6 h35
  have hlcm45 : Nat.lcm V₄.index V₅.index = 6 * r₄ * r₅ := by
    rw [hV4, hV5]; exact lcm_mul_left_of_coprime 6 h45
  have hinf34 : (V₃ ⊓ V₄).index = 18 * r₃ * r₄ := by
    rw [← lcm_index_mul_subgroupAlpha V₃ V₄, hlcm34, hVa34]; ring
  have hinf35 : (V₃ ⊓ V₅).index = 6 * r₃ * r₅ := by
    rw [← lcm_index_mul_subgroupAlpha V₃ V₅, hlcm35, hVa35]; ring
  have hinf45 : (V₄ ⊓ V₅).index = 6 * r₄ * r₅ := by
    rw [← lcm_index_mul_subgroupAlpha V₄ V₅, hlcm45, hVa45]; ring
  have hcard34 : 2 * Nat.card ((V₃ : Set (G ⧸ N)) * (V₄ : Set (G ⧸ N)) : Set (G ⧸ N)) =
      Nat.card (G ⧸ N) := by
    have h := natCard_mul_subgroup_mul_gcd_index V₃ V₄
    rw [hgcd34, hVa34] at h
    omega
  have hcard35 : 6 * Nat.card ((V₃ : Set (G ⧸ N)) * (V₅ : Set (G ⧸ N)) : Set (G ⧸ N)) =
      Nat.card (G ⧸ N) := by
    have h := natCard_mul_subgroup_mul_gcd_index V₃ V₅
    rw [hgcd35, hVa35] at h
    omega
  have hdvdK : 18 * r₃ * r₄ * r₅ ∣ (V₃ ⊓ (V₄ ⊓ V₅)).index := by
    have hd := lcm_index_inf_triple_dvd V₃ V₄ V₅
    rwa [hinf34, hinf35, hinf45, lcm_triple_eighteen_six_six h45 hndvd5] at hd
  obtain ⟨m, hmK⟩ := hdvdK
  have hKpos : 0 < (V₃ ⊓ (V₄ ⊓ V₅)).index := Subgroup.index_pos
  have hm_pos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [mul_zero] at hmK; omega
    · exact hm
  have hprod_inf : 2 * Nat.card
      ((V₃ : Set (G ⧸ N)) * ((V₄ ⊓ V₅ : Subgroup (G ⧸ N)) : Set (G ⧸ N)) : Set (G ⧸ N)) =
      m * Nat.card (G ⧸ N) := by
    have h := natCard_mul_subgroup_inf_mul_index V₃ V₄ V₅
    rw [hV3, hinf45, hmK] at h
    have hpos_r : 0 < 18 * r₃ * r₄ * r₅ := by positivity
    refine Nat.eq_of_mul_eq_mul_right hpos_r ?_
    calc 2 * Nat.card ((V₃ : Set (G ⧸ N)) * ((V₄ ⊓ V₅ : Subgroup (G ⧸ N)) : Set (G ⧸ N)) :
            Set (G ⧸ N)) * (18 * r₃ * r₄ * r₅)
        = Nat.card ((V₃ : Set (G ⧸ N)) * ((V₄ ⊓ V₅ : Subgroup (G ⧸ N)) : Set (G ⧸ N)) :
            Set (G ⧸ N)) * (6 * r₃ * (6 * r₄ * r₅)) := by ring
      _ = Nat.card (G ⧸ N) * (18 * r₃ * r₄ * r₅ * m) := h
      _ = m * Nat.card (G ⧸ N) * (18 * r₃ * r₄ * r₅) := by ring
  have hsub4 : ((V₃ : Set (G ⧸ N)) * ((V₄ ⊓ V₅ : Subgroup (G ⧸ N)) : Set (G ⧸ N)) : Set (G ⧸ N)) ⊆
      (V₃ : Set (G ⧸ N)) * (V₄ : Set (G ⧸ N)) :=
    Set.mul_subset_mul_left (show ((V₄ ⊓ V₅ : Subgroup (G ⧸ N)) : Set (G ⧸ N)) ⊆ V₄ from
      inf_le_left)
  have hsub5 : ((V₃ : Set (G ⧸ N)) * ((V₄ ⊓ V₅ : Subgroup (G ⧸ N)) : Set (G ⧸ N)) : Set (G ⧸ N)) ⊆
      (V₃ : Set (G ⧸ N)) * (V₅ : Set (G ⧸ N)) :=
    Set.mul_subset_mul_left (show ((V₄ ⊓ V₅ : Subgroup (G ⧸ N)) : Set (G ⧸ N)) ⊆ V₅ from
      inf_le_right)
  have hle4 : Nat.card
      ((V₃ : Set (G ⧸ N)) * ((V₄ ⊓ V₅ : Subgroup (G ⧸ N)) : Set (G ⧸ N)) : Set (G ⧸ N)) ≤
      Nat.card ((V₃ : Set (G ⧸ N)) * (V₄ : Set (G ⧸ N)) : Set (G ⧸ N)) :=
    natCard_le_of_subset hsub4
  have hGpos : 0 < Nat.card (G ⧸ N) := Nat.card_pos
  have hm_eq : m = 1 := by
    have hmul : m * Nat.card (G ⧸ N) ≤ 1 * Nat.card (G ⧸ N) := by omega
    have hm_le : m ≤ 1 := Nat.le_of_mul_le_mul_right hmul hGpos
    omega
  have hcard_eq : Nat.card
      ((V₃ : Set (G ⧸ N)) * ((V₄ ⊓ V₅ : Subgroup (G ⧸ N)) : Set (G ⧸ N)) : Set (G ⧸ N)) =
      Nat.card ((V₃ : Set (G ⧸ N)) * (V₄ : Set (G ⧸ N)) : Set (G ⧸ N)) := by
    rw [hm_eq, one_mul] at hprod_inf
    omega
  have hset_eq :
      ((V₃ : Set (G ⧸ N)) * ((V₄ ⊓ V₅ : Subgroup (G ⧸ N)) : Set (G ⧸ N)) : Set (G ⧸ N)) =
      (V₃ : Set (G ⧸ N)) * (V₄ : Set (G ⧸ N)) :=
    eq_of_subset_of_natCard_le hsub4 (le_of_eq hcard_eq.symm)
  have h34_le_35 :
      Nat.card ((V₃ : Set (G ⧸ N)) * (V₄ : Set (G ⧸ N)) : Set (G ⧸ N)) ≤
      Nat.card ((V₃ : Set (G ⧸ N)) * (V₅ : Set (G ⧸ N)) : Set (G ⧸ N)) :=
    natCard_le_of_subset (hset_eq ▸ hsub5)
  omega

private lemma prod_inf_prod_eq {G H : Type*} [Group G] [Group H]
    (A C : Subgroup G) (B D : Subgroup H) :
    A.prod B ⊓ C.prod D = (A ⊓ C).prod (B ⊓ D) := by
  ext ⟨g, h⟩
  simp [Subgroup.mem_prod]
  tauto

/-- **Sharpness of `¬ 3 ∣ r₃ * r₄ * r₅`**: in the finite non-abelian group
`Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)` (order `36`), there exist subgroups `U₃, U₄, U₅` of
indices `6 * 1`, `6 * 1`, `6 * 3` (`(r₃, r₄, r₅) = (1, 1, 3)` pairwise coprime, with
`3 ∣ r₃ * r₄ * r₅`) satisfying `subgroupAlpha U₃ U₄ = 3`, `subgroupAlpha U₃ U₅ = 1`, and
`subgroupAlpha U₄ U₅ = 1`. -/
theorem exists_subgroupAlpha_three_one_one_of_three_dvd :
    ∃ (U₃ U₄ U₅ : Subgroup (Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3))),
      (∃ x y : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3), x * y ≠ y * x) ∧
      U₃.index = 6 * 1 ∧ U₄.index = 6 * 1 ∧ U₅.index = 6 * 3 ∧
      Nat.Coprime 1 1 ∧ Nat.Coprime 1 3 ∧ Nat.Coprime 1 3 ∧
      subgroupAlpha U₃ U₄ = 3 ∧ subgroupAlpha U₃ U₅ = 1 ∧ subgroupAlpha U₄ U₅ = 1 := by
  let s : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let c : Equiv.Perm (Fin 3) := finRotate 3
  let Hs : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.zpowers s
  let Hc : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.zpowers c
  have hG : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card]
    decide
  have hHc_card : Nat.card Hc = 3 := by
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    rw [Nat.card_zpowers]
    exact orderOf_eq_prime (by decide : c ^ 3 = 1) (by decide : c ≠ 1)
  have hHs_card : Nat.card Hs = 2 := by
    let _ : Fact (Nat.Prime 2) := ⟨by decide⟩
    rw [Nat.card_zpowers]
    exact orderOf_eq_prime (by decide : s ^ 2 = 1) (by decide : s ≠ 1)
  have hHc : Hc.index = 2 := by
    have hmul := Hc.card_mul_index
    rw [hHc_card, hG] at hmul
    omega
  have hHs : Hs.index = 3 := by
    have hmul := Hs.card_mul_index
    rw [hHs_card, hG] at hmul
    omega
  refine ⟨Hc.prod Hs, (⊥ : Subgroup (Equiv.Perm (Fin 3))).prod ⊤,
    (⊥ : Subgroup (Equiv.Perm (Fin 3))).prod Hs,
    ⟨(s, 1), (c, 1), by decide⟩, ?_, ?_, ?_, by decide, by decide, by decide, ?_, ?_, ?_⟩
  · rw [Subgroup.index_prod, hHc, hHs]
  · rw [Subgroup.index_prod, Subgroup.index_bot, Subgroup.index_top, hG]
  · rw [Subgroup.index_prod, Subgroup.index_bot, hG, hHs]
  · rw [subgroupAlpha_def, prod_inf_prod_eq, inf_bot_eq, inf_top_eq,
      Subgroup.index_prod, Subgroup.index_prod, Subgroup.index_prod,
      Subgroup.index_bot, Subgroup.index_top, hG, hHc, hHs]
    decide
  · rw [subgroupAlpha_def, prod_inf_prod_eq, inf_bot_eq, inf_idem,
      Subgroup.index_prod, Subgroup.index_prod, Subgroup.index_bot, hG, hHc, hHs]
    decide
  · rw [subgroupAlpha_def, prod_inf_prod_eq, inf_idem, top_inf_eq,
      Subgroup.index_prod, Subgroup.index_prod, Subgroup.index_bot, Subgroup.index_top, hG, hHs]
    decide

/-- **Joint hypothesis non-vacuity for `not_subgroupAlpha_three_one_one`**: in the finite
non-abelian group `Equiv.Perm (Fin 3) × Multiplicative (ZMod 2) × Multiplicative (ZMod 5)`, there
exist subgroups `U₃, U₄, U₅` of distinct indices `6 * 1`, `6 * 2`, `6 * 5` satisfying all
hypotheses of `not_subgroupAlpha_three_one_one` (`(1, 2, 5)` pairwise coprime and
`¬ 3 ∣ 1 * 2 * 5`). -/
theorem exists_nonAbelian_three_six_index_subgroups :
    ∃ (U₃ U₄ U₅ : Subgroup
        (Equiv.Perm (Fin 3) × Multiplicative (ZMod 2) × Multiplicative (ZMod 5))),
      (∃ x y : Equiv.Perm (Fin 3) × Multiplicative (ZMod 2) × Multiplicative (ZMod 5),
        x * y ≠ y * x) ∧
      U₃.index = 6 * 1 ∧ U₄.index = 6 * 2 ∧ U₅.index = 6 * 5 ∧
      Nat.Coprime 1 2 ∧ Nat.Coprime 1 5 ∧ Nat.Coprime 2 5 ∧ ¬ 3 ∣ 1 * 2 * 5 := by
  have hS3 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by rw [Nat.card_eq_fintype_card]; decide
  have hZ2 : Nat.card (Multiplicative (ZMod 2)) = 2 := by rw [Nat.card_eq_fintype_card]; decide
  have hZ5 : Nat.card (Multiplicative (ZMod 5)) = 5 := by rw [Nat.card_eq_fintype_card]; decide
  refine ⟨(⊥ : Subgroup (Equiv.Perm (Fin 3))).prod ⊤,
    (⊥ : Subgroup (Equiv.Perm (Fin 3))).prod
      ((⊥ : Subgroup (Multiplicative (ZMod 2))).prod ⊤),
    (⊥ : Subgroup (Equiv.Perm (Fin 3))).prod
      ((⊤ : Subgroup (Multiplicative (ZMod 2))).prod ⊥),
    ⟨(Equiv.swap 0 1, 1, 1), (finRotate 3, 1, 1), by decide⟩,
    ?_, ?_, ?_, by decide, by decide, by decide, by decide⟩
  · rw [Subgroup.index_prod, Subgroup.index_bot, Subgroup.index_top, hS3]
  · rw [Subgroup.index_prod, Subgroup.index_prod, Subgroup.index_bot, Subgroup.index_bot,
      Subgroup.index_top, hS3, hZ2]
  · rw [Subgroup.index_prod, Subgroup.index_prod, Subgroup.index_bot, Subgroup.index_bot,
      Subgroup.index_top, hS3, hZ5]

end TripleObstruction

/-! ### 3. General impossibility and the Margolis–Schnabel $\alpha$-restriction -/
section MargolisSchnabelImpossibility

private lemma triple_alpha_ineq {G : Type*} [Group G] [Finite G] (A B C : Subgroup G) :
    Nat.lcm (Nat.lcm (A ⊓ B).index (A ⊓ C).index) (B ⊓ C).index * Nat.gcd A.index B.index ≤
      A.index * (B ⊓ C).index * subgroupAlpha A B := by
  let L := Nat.lcm (Nat.lcm (A ⊓ B).index (A ⊓ C).index) (B ⊓ C).index
  obtain ⟨m, hm⟩ := lcm_index_inf_triple_dvd A B C
  have hKpos : 0 < (A ⊓ (B ⊓ C)).index := Subgroup.index_pos
  have hm_pos : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · simp only [mul_zero] at hm; omega
    · exact hpos
  have hsub : ((A : Set G) * ((B ⊓ C : Subgroup G) : Set G) : Set G) ⊆
      (A : Set G) * (B : Set G) :=
    Set.mul_subset_mul_left (show ((B ⊓ C : Subgroup G) : Set G) ⊆ B from inf_le_left)
  have hcard_le : Nat.card ((A : Set G) * ((B ⊓ C : Subgroup G) : Set G) : Set G) ≤
      Nat.card ((A : Set G) * (B : Set G) : Set G) :=
    natCard_le_of_subset hsub
  have h1 := natCard_mul_subgroup_inf_mul_index A B C
  have h2 := natCard_mul_subgroup_mul_gcd_index A B
  have hGpos : 0 < Nat.card G := Nat.card_pos
  have hmul : Nat.card G * (L * m * Nat.gcd A.index B.index) ≤
      Nat.card G * (A.index * (B ⊓ C).index * subgroupAlpha A B) := by
    calc Nat.card G * (L * m * Nat.gcd A.index B.index)
        = (Nat.card G * (A ⊓ (B ⊓ C)).index) * Nat.gcd A.index B.index := by
          rw [hm]; ring
      _ = Nat.card ((A : Set G) * ((B ⊓ C : Subgroup G) : Set G) : Set G) *
            (A.index * (B ⊓ C).index) * Nat.gcd A.index B.index := by rw [← h1]
      _ ≤ Nat.card ((A : Set G) * (B : Set G) : Set G) *
            (A.index * (B ⊓ C).index) * Nat.gcd A.index B.index := by
          gcongr
      _ = (Nat.card ((A : Set G) * (B : Set G) : Set G) * Nat.gcd A.index B.index) *
            (A.index * (B ⊓ C).index) := by ring
      _ = Nat.card G * (A.index * (B ⊓ C).index * subgroupAlpha A B) := by
          rw [h2]; ring
  have hm_le := Nat.le_of_mul_le_mul_left hmul hGpos
  calc L * Nat.gcd A.index B.index
      = L * 1 * Nat.gcd A.index B.index := by ring
    _ ≤ L * m * Nat.gcd A.index B.index := by gcongr
    _ ≤ A.index * (B ⊓ C).index * subgroupAlpha A B := hm_le

private lemma mul_subset_mul_of_triple_alpha_eq {G : Type*} [Group G] [Finite G]
    (A B C : Subgroup G)
    (heq : Nat.lcm (Nat.lcm (A ⊓ B).index (A ⊓ C).index) (B ⊓ C).index *
      Nat.gcd A.index B.index = A.index * (B ⊓ C).index * subgroupAlpha A B) :
    ((A : Set G) * (B : Set G) : Set G) ⊆ (A : Set G) * (C : Set G) := by
  let L := Nat.lcm (Nat.lcm (A ⊓ B).index (A ⊓ C).index) (B ⊓ C).index
  obtain ⟨m, hm⟩ := lcm_index_inf_triple_dvd A B C
  have hsubB : ((A : Set G) * ((B ⊓ C : Subgroup G) : Set G) : Set G) ⊆
      (A : Set G) * (B : Set G) :=
    Set.mul_subset_mul_left (show ((B ⊓ C : Subgroup G) : Set G) ⊆ B from inf_le_left)
  have hsubC : ((A : Set G) * ((B ⊓ C : Subgroup G) : Set G) : Set G) ⊆
      (A : Set G) * (C : Set G) :=
    Set.mul_subset_mul_left (show ((B ⊓ C : Subgroup G) : Set G) ⊆ C from inf_le_right)
  have hcard_le : Nat.card ((A : Set G) * ((B ⊓ C : Subgroup G) : Set G) : Set G) ≤
      Nat.card ((A : Set G) * (B : Set G) : Set G) :=
    natCard_le_of_subset hsubB
  have h1 := natCard_mul_subgroup_inf_mul_index A B C
  have h2 := natCard_mul_subgroup_mul_gcd_index A B
  have hAgcd_pos : 0 < A.index * (B ⊓ C).index * Nat.gcd A.index B.index := by
    have hA : 0 < A.index := Subgroup.index_pos
    have hBC : 0 < (B ⊓ C).index := Subgroup.index_pos
    have hgcd : 0 < Nat.gcd A.index B.index := Nat.gcd_pos_of_pos_left _ hA
    positivity
  have hmul_eq :
      Nat.card ((A : Set G) * ((B ⊓ C : Subgroup G) : Set G) : Set G) *
        (A.index * (B ⊓ C).index * Nat.gcd A.index B.index) =
      (m * Nat.card ((A : Set G) * (B : Set G) : Set G)) *
        (A.index * (B ⊓ C).index * Nat.gcd A.index B.index) := by
    calc Nat.card ((A : Set G) * ((B ⊓ C : Subgroup G) : Set G) : Set G) *
            (A.index * (B ⊓ C).index * Nat.gcd A.index B.index)
        = (Nat.card ((A : Set G) * ((B ⊓ C : Subgroup G) : Set G) : Set G) *
            (A.index * (B ⊓ C).index)) * Nat.gcd A.index B.index := by ring
      _ = Nat.card G * (L * m) * Nat.gcd A.index B.index := by rw [h1, hm]
      _ = m * (Nat.card G * (L * Nat.gcd A.index B.index)) := by ring
      _ = m * (Nat.card G * subgroupAlpha A B * (A.index * (B ⊓ C).index)) := by
          rw [heq]; ring
      _ = (m * Nat.card ((A : Set G) * (B : Set G) : Set G)) *
            (A.index * (B ⊓ C).index * Nat.gcd A.index B.index) := by
          rw [← h2]; ring
  have hcard_m :
      Nat.card ((A : Set G) * ((B ⊓ C : Subgroup G) : Set G) : Set G) =
        m * Nat.card ((A : Set G) * (B : Set G) : Set G) :=
    Nat.eq_of_mul_eq_mul_right hAgcd_pos hmul_eq
  have hAB_pos : 0 < Nat.card ((A : Set G) * (B : Set G) : Set G) := by
    refine Nat.card_pos_iff.mpr ⟨⟨1, Set.mem_mul.mpr ⟨1, A.one_mem, 1, B.one_mem, mul_one 1⟩⟩,
      inferInstance⟩
  have hKpos : 0 < (A ⊓ (B ⊓ C)).index := Subgroup.index_pos
  have hm_pos : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · simp only [mul_zero] at hm; omega
    · exact hpos
  have hm1 : m = 1 := by
    have : m * Nat.card ((A : Set G) * (B : Set G) : Set G) ≤
        1 * Nat.card ((A : Set G) * (B : Set G) : Set G) := by omega
    have hm_le := Nat.le_of_mul_le_mul_right this hAB_pos
    omega
  rw [hm1, one_mul] at hcard_m
  have heq_set := eq_of_subset_of_natCard_le hsubB (le_of_eq hcard_m.symm)
  exact heq_set ▸ hsubC

private lemma disjoint_smul_mul_leftCoset {G : Type*} [Group G] {gx gk : G}
    {Ux Uk : Subgroup G} (hdisj : Disjoint (gx • (Ux : Set G)) (gk • (Uk : Set G))) :
    Disjoint (gx • ((Ux : Set G) * (Uk : Set G))) (gk • (Uk : Set G)) := by
  rw [Set.disjoint_left]
  intro z hzx hzk
  rcases hzx with ⟨w, hw, rfl⟩
  rcases Set.mem_mul.mp hw with ⟨ux, hux, uk, huk, rfl⟩
  rw [mem_leftCoset_iff, SetLike.mem_coe] at hzk
  have hmem_x : gx * ux ∈ gx • (Ux : Set G) := by
    rw [mem_leftCoset_iff, SetLike.mem_coe, inv_mul_cancel_left]
    exact hux
  have hmem_k : gx * ux ∈ gk • (Uk : Set G) := by
    rw [mem_leftCoset_iff, SetLike.mem_coe]
    have : gk⁻¹ * (gx * ux) = (gk⁻¹ * (gx • (ux * uk))) * uk⁻¹ := by
      change gk⁻¹ * (gx * ux) = (gk⁻¹ * (gx * (ux * uk))) * uk⁻¹
      group
    rw [this]
    exact Uk.mul_mem hzk (Uk.inv_mem huk)
  exact Set.disjoint_left.mp hdisj hmem_x hmem_k

private lemma disjoint_smul_mul_of_subset {G : Type*} [Group G] {gx gy : G}
    {Ux Uy Uk : Subgroup G}
    (hdisj : Disjoint (gx • (Ux : Set G)) (gy • (Uy : Set G)))
    (hsub : ((Uy : Set G) * (Uk : Set G) : Set G) ⊆ (Uy : Set G) * (Ux : Set G)) :
    Disjoint (gx • ((Ux : Set G) * (Uk : Set G))) (gy • ((Uy : Set G) * (Uk : Set G))) := by
  rw [Set.disjoint_left]
  intro z hzx hzy
  rcases hzx with ⟨wx, hwx, rfl⟩
  rcases Set.mem_mul.mp hwx with ⟨ux, hux, uk, huk, rfl⟩
  rcases hzy with ⟨wy, hwy, hz_eq⟩
  rcases Set.mem_mul.mp hwy with ⟨uy, huy, uk', huk', rfl⟩
  change gy * (uy * uk') = gx * (ux * uk) at hz_eq
  have hprod_mem : uy * (uk' * uk⁻¹) ∈ (Uy : Set G) * (Uk : Set G) :=
    Set.mem_mul.mpr ⟨uy, huy, uk' * uk⁻¹, Uk.mul_mem huk' (Uk.inv_mem huk), rfl⟩
  rcases Set.mem_mul.mp (hsub hprod_mem) with ⟨uy', huy', ux', hux', h_eq⟩
  have hinv_mem : gy⁻¹ * gx ∈ (Uy : Set G) * (Ux : Set G) := by
    refine Set.mem_mul.mpr ⟨uy', huy', ux' * ux⁻¹, Ux.mul_mem hux' (Ux.inv_mem hux), ?_⟩
    have hcalc : gy⁻¹ * gx = (uy * (uk' * uk⁻¹)) * ux⁻¹ := by
      calc gy⁻¹ * gx
          = gy⁻¹ * (gx * (ux * uk)) * uk⁻¹ * ux⁻¹ := by group
        _ = gy⁻¹ * (gy * (uy * uk')) * uk⁻¹ * ux⁻¹ := by rw [← hz_eq]
        _ = (uy * (uk' * uk⁻¹)) * ux⁻¹ := by group
    rw [hcalc, ← h_eq, mul_assoc]
  exact disjoint_leftCoset_iff_inv_mul_notMem_mul.mp hdisj hinv_mem

private lemma natCard_smul_set {G : Type*} [Group G] (g : G) (s : Set G) :
    Nat.card ↥(g • s) = Nat.card s := by
  refine Nat.card_congr ⟨fun x ↦ ⟨g⁻¹ * x.1, ?_⟩, fun y ↦ ⟨g * y.1, ?_⟩,
    fun x ↦ Subtype.ext (by simp), fun y ↦ Subtype.ext (by simp)⟩
  · rcases x.2 with ⟨z, hz, hzx⟩
    change g * z = x.1 at hzx
    rw [← hzx, inv_mul_cancel_left]
    exact hz
  · exact ⟨y.1, y.2, rfl⟩

private lemma natCard_disjoint_union_le {α : Type*} [Finite α] {s t : Set α}
    (h : Disjoint s t) : Nat.card s + Nat.card t ≤ Nat.card ↥(s ∪ t) := by
  let f : s ⊕ t → ↥(s ∪ t) := Sum.elim (Set.inclusion Set.subset_union_left)
    (Set.inclusion Set.subset_union_right)
  have hinj : Function.Injective f := by
    rintro (a | a) (b | b) hab
    · exact congrArg Sum.inl (Set.inclusion_injective Set.subset_union_left hab)
    · exfalso; exact Set.disjoint_left.mp h a.2 (congrArg Subtype.val hab ▸ b.2)
    · exfalso; exact Set.disjoint_left.mp h (congrArg Subtype.val hab ▸ b.2) a.2
    · exact congrArg Sum.inr (Set.inclusion_injective Set.subset_union_right hab)
  simpa only [Nat.card_sum] using Nat.card_le_card_of_injective f hinj

private lemma natCard_set_le {α : Type*} [Finite α] (s : Set α) :
    Nat.card s ≤ Nat.card α :=
  Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

private lemma card_union_disjoint_lt_natCard {G : Type*} [Finite G]
    {S₁ S₂ K : Set G} (h12 : Disjoint S₁ S₂) (h1K : Disjoint S₁ K) (h2K : Disjoint S₂ K)
    (hK : K.Nonempty) :
    Nat.card S₁ + Nat.card S₂ < Nat.card G := by
  have h1 : Nat.card S₁ + Nat.card S₂ ≤ Nat.card ↥(S₁ ∪ S₂) := natCard_disjoint_union_le h12
  have h2 : Nat.card ↥(S₁ ∪ S₂) + Nat.card K ≤ Nat.card ↥((S₁ ∪ S₂) ∪ K) :=
    natCard_disjoint_union_le (Set.disjoint_union_left.mpr ⟨h1K, h2K⟩)
  have h3 : Nat.card ↥((S₁ ∪ S₂) ∪ K) ≤ Nat.card G := natCard_set_le _
  have hKpos : 0 < Nat.card K := by
    rcases hK with ⟨x, hx⟩
    exact Nat.card_pos_iff.mpr ⟨⟨x, hx⟩, inferInstance⟩
  omega

private lemma card_three_disjoint_lt_natCard {G : Type*} [Finite G]
    {S₁ S₂ S₃ K : Set G}
    (h12 : Disjoint S₁ S₂) (h13 : Disjoint S₁ S₃) (h23 : Disjoint S₂ S₃)
    (h1K : Disjoint S₁ K) (h2K : Disjoint S₂ K) (h3K : Disjoint S₃ K)
    (hK : K.Nonempty) :
    Nat.card S₁ + Nat.card S₂ + Nat.card S₃ < Nat.card G := by
  have h1 : Nat.card S₁ + Nat.card S₂ ≤ Nat.card ↥(S₁ ∪ S₂) := natCard_disjoint_union_le h12
  have h2 : Nat.card ↥(S₁ ∪ S₂) + Nat.card S₃ < Nat.card G :=
    card_union_disjoint_lt_natCard (Set.disjoint_union_left.mpr ⟨h13, h23⟩)
      (Set.disjoint_union_left.mpr ⟨h1K, h2K⟩) h3K hK
  omega

private lemma card_four_disjoint_lt_natCard {G : Type*} [Finite G]
    {S₁ S₂ S₃ S₄ K : Set G}
    (h12 : Disjoint S₁ S₂) (h13 : Disjoint S₁ S₃) (h14 : Disjoint S₁ S₄)
    (h23 : Disjoint S₂ S₃) (h24 : Disjoint S₂ S₄) (h34 : Disjoint S₃ S₄)
    (h1K : Disjoint S₁ K) (h2K : Disjoint S₂ K) (h3K : Disjoint S₃ K) (h4K : Disjoint S₄ K)
    (hK : K.Nonempty) :
    Nat.card S₁ + Nat.card S₂ + Nat.card S₃ + Nat.card S₄ < Nat.card G := by
  have h1 : Nat.card S₁ + Nat.card S₂ ≤ Nat.card ↥(S₁ ∪ S₂) := natCard_disjoint_union_le h12
  have h2 : Nat.card ↥(S₁ ∪ S₂) + Nat.card S₃ + Nat.card S₄ < Nat.card G :=
    card_three_disjoint_lt_natCard (Set.disjoint_union_left.mpr ⟨h13, h23⟩)
      (Set.disjoint_union_left.mpr ⟨h14, h24⟩) h34
      (Set.disjoint_union_left.mpr ⟨h1K, h2K⟩) h3K h4K hK
  omega

/-- Conjugate duality on disjoint left cosets: replacing `(U_i, g_i)` by
`((U_i).map (MulAut.conj g_i), g_i⁻¹)` preserves subgroup indices and pairwise coset disjointness,
while satisfying
`subgroupAlpha U_i U_j + subgroupAlpha U'_i U'_j ≤ gcd(U_i.index, U_j.index)`. -/
private lemma conj_coset_duality {G : Type*} [Group G] [Finite G] {ι : Type*}
    {U : ι → Subgroup G} {g : ι → G}
    (hdisj : Set.PairwiseDisjoint Set.univ fun i ↦ g i • (U i : Set G)) :
    let U' : ι → Subgroup G := fun i ↦ (U i).map (MulAut.conj (g i)).toMonoidHom
    (∀ i, (U' i).index = (U i).index) ∧
    Set.PairwiseDisjoint Set.univ (fun i ↦ (g i)⁻¹ • (U' i : Set G)) ∧
    ∀ ⦃i j : ι⦄, i ≠ j →
      subgroupAlpha (U i) (U j) + subgroupAlpha (U' i) (U' j) ≤
        Nat.gcd (U i).index (U j).index := by
  intro U'
  have hidx' : ∀ i, (U' i).index = (U i).index := by
    intro i
    let e := MulAut.conj (g i)
    have hsurj : Function.Surjective e.toMonoidHom := e.surjective
    have hcomap : ((U i).map e.toMonoidHom).comap e.toMonoidHom = U i :=
      Subgroup.comap_map_eq_self_of_injective e.injective (U i)
    rw [← Subgroup.index_comap_of_surjective ((U i).map e.toMonoidHom) hsurj, hcomap]
  refine ⟨hidx', fun i _ j _ hij ↦ ?_, fun i j hij ↦ ?_⟩
  · refine Set.disjoint_left.mpr fun x hxi hxj ↦ ?_
    rw [mem_leftCoset_iff, SetLike.mem_coe, Subgroup.mem_map] at hxi hxj
    obtain ⟨ui, hui, heui⟩ := hxi
    obtain ⟨uj, huj, heuj⟩ := hxj
    change g i * ui * (g i)⁻¹ = ((g i)⁻¹)⁻¹ * x at heui
    change g j * uj * (g j)⁻¹ = ((g j)⁻¹)⁻¹ * x at heuj
    have hmi : x⁻¹ ∈ g i • (U i : Set G) := by
      rw [mem_leftCoset_iff, SetLike.mem_coe]
      have : (g i)⁻¹ * x⁻¹ = ui⁻¹ := by
        have hx : x = ui * (g i)⁻¹ := by
          calc x = (g i)⁻¹ * (((g i)⁻¹)⁻¹ * x) := by group
            _ = (g i)⁻¹ * (g i * ui * (g i)⁻¹) := by rw [← heui]
            _ = ui * (g i)⁻¹ := by group
        rw [hx]
        group
      exact this ▸ (U i).inv_mem hui
    have hmj : x⁻¹ ∈ g j • (U j : Set G) := by
      rw [mem_leftCoset_iff, SetLike.mem_coe]
      have : (g j)⁻¹ * x⁻¹ = uj⁻¹ := by
        have hx : x = uj * (g j)⁻¹ := by
          calc x = (g j)⁻¹ * (((g j)⁻¹)⁻¹ * x) := by group
            _ = (g j)⁻¹ * (g j * uj * (g j)⁻¹) := by rw [← heuj]
            _ = uj * (g j)⁻¹ := by group
        rw [hx]
        group
      exact this ▸ (U j).inv_mem huj
    exact Set.disjoint_left.mp (hdisj trivial trivial hij) hmi hmj
  · let D₁ : Set G := (U i : Set G) * (U j : Set G)
    let D₂ : Set G := (fun x : G ↦ (g i)⁻¹ * x * g j) '' ((U' i : Set G) * (U' j : Set G))
    have hdisj_D : Disjoint D₁ D₂ := by
      rw [Set.disjoint_left]
      intro z hz1 hz2
      rcases Set.mem_mul.mp hz1 with ⟨ui, hui, uj, huj, rfl⟩
      rcases hz2 with ⟨w, hw, hw_eq⟩
      rcases Set.mem_mul.mp hw with ⟨wi, hwi, wj, hwj, rfl⟩
      rcases Subgroup.mem_map.mp hwi with ⟨ui', hui', rfl⟩
      rcases Subgroup.mem_map.mp hwj with ⟨uj', huj', rfl⟩
      change (g i)⁻¹ * ((g i * ui' * (g i)⁻¹) * (g j * uj' * (g j)⁻¹)) * g j = ui * uj at hw_eq
      have hmem : (g i)⁻¹ * g j ∈ (U i : Set G) * (U j : Set G) := by
        refine Set.mem_mul.mpr ⟨ui'⁻¹ * ui, (U i).mul_mem ((U i).inv_mem hui') hui,
          uj * uj'⁻¹, (U j).mul_mem huj ((U j).inv_mem huj'), ?_⟩
        calc (ui'⁻¹ * ui) * (uj * uj'⁻¹)
            = ui'⁻¹ * (ui * uj) * uj'⁻¹ := by group
          _ = ui'⁻¹ * ((g i)⁻¹ * ((g i * ui' * (g i)⁻¹) * (g j * uj' * (g j)⁻¹)) * g j) *
                uj'⁻¹ := by rw [← hw_eq]
          _ = (g i)⁻¹ * g j := by group
      exact disjoint_leftCoset_iff_inv_mul_notMem_mul'.mp (hdisj trivial trivial hij) hmem
    have hcard_D2 : Nat.card D₂ = Nat.card ((U' i : Set G) * (U' j : Set G) : Set G) := by
      refine Nat.card_congr ⟨fun x ↦ ?_, fun y ↦ ⟨(g i)⁻¹ * y.1 * g j, ⟨y.1, y.2, rfl⟩⟩, ?_, ?_⟩
      · refine ⟨g i * x.1 * (g j)⁻¹, ?_⟩
        rcases x.2 with ⟨w, hw, hw_eq⟩
        have : g i * x.1 * (g j)⁻¹ = w := by
          calc g i * x.1 * (g j)⁻¹
              = g i * ((g i)⁻¹ * w * g j) * (g j)⁻¹ := by rw [← hw_eq]
            _ = w := by group
        exact this ▸ hw
      · intro x
        refine Subtype.ext ?_
        change (g i)⁻¹ * (g i * x.1 * (g j)⁻¹) * g j = x.1
        group
      · intro y
        refine Subtype.ext ?_
        change g i * ((g i)⁻¹ * y.1 * g j) * (g j)⁻¹ = y.1
        group
    have hsum_le : Nat.card D₁ + Nat.card D₂ ≤ Nat.card G :=
      (natCard_disjoint_union_le hdisj_D).trans (natCard_set_le _)
    rw [hcard_D2] at hsum_le
    have h1 := natCard_mul_subgroup_mul_gcd_index (U i) (U j)
    have h2 := natCard_mul_subgroup_mul_gcd_index (U' i) (U' j)
    rw [hidx' i, hidx' j] at h2
    have hGpos : 0 < Nat.card G := Nat.card_pos
    have hmul : Nat.card G * (subgroupAlpha (U i) (U j) + subgroupAlpha (U' i) (U' j)) ≤
        Nat.card G * Nat.gcd (U i).index (U j).index := by
      calc Nat.card G * (subgroupAlpha (U i) (U j) + subgroupAlpha (U' i) (U' j))
          = Nat.card G * subgroupAlpha (U i) (U j) + Nat.card G * subgroupAlpha (U' i) (U' j) := by
            ring
        _ = (Nat.card D₁ + Nat.card ((U' i : Set G) * (U' j : Set G) : Set G)) *
              Nat.gcd (U i).index (U j).index := by
            change Nat.card G * subgroupAlpha (U i) (U j) +
                Nat.card G * subgroupAlpha (U' i) (U' j) =
              (Nat.card ((U i : Set G) * (U j : Set G) : Set G) +
                Nat.card ((U' i : Set G) * (U' j : Set G) : Set G)) *
                Nat.gcd (U i).index (U j).index
            rw [← h1, ← h2]
            ring
        _ ≤ Nat.card G * Nat.gcd (U i).index (U j).index := by gcongr
    exact Nat.le_of_mul_le_mul_left hmul hGpos

private lemma alpha_01_eq_one_forces_0j_1j_eq_one {G : Type*} [Group G] [Finite G]
    {U₀ U₁ Uj : Subgroup G} {g₀ g₁ gj : G} {r₀ r₁ rj : ℕ}
    (hr0 : 0 < r₀) (hr1 : 0 < r₁) (hrj : 0 < rj)
    (h01 : r₀.Coprime r₁) (h0j : r₀.Coprime rj) (h1j : r₁.Coprime rj)
    (hodd0 : Odd r₀) (hodd1 : Odd r₁)
    (hU0 : U₀.index = 3 * r₀) (hU1 : U₁.index = 3 * r₁) (hUj : Uj.index = 6 * rj)
    (hd01 : Disjoint (g₀ • (U₀ : Set G)) (g₁ • (U₁ : Set G)))
    (hd0j : Disjoint (g₀ • (U₀ : Set G)) (gj • (Uj : Set G)))
    (hd1j : Disjoint (g₁ • (U₁ : Set G)) (gj • (Uj : Set G)))
    (ha01 : subgroupAlpha U₀ U₁ = 1) :
    subgroupAlpha U₀ Uj = 1 ∧ subgroupAlpha U₁ Uj = 1 := by
  have hgcd01 : Nat.gcd U₀.index U₁.index = 3 := by
    rw [hU0, hU1]; exact gcd_mul_left_of_coprime 3 h01
  have hgcd0j : Nat.gcd U₀.index Uj.index = 3 := by
    rw [hU0, hUj]; exact gcd_three_mul_six_mul h0j hodd0
  have hgcd1j : Nat.gcd U₁.index Uj.index = 3 := by
    rw [hU1, hUj]; exact gcd_three_mul_six_mul h1j hodd1
  have hlcm01 : Nat.lcm U₀.index U₁.index = 3 * r₀ * r₁ := by
    rw [hU0, hU1]; exact lcm_mul_left_of_coprime 3 h01
  have hlcm0j : Nat.lcm U₀.index Uj.index = 6 * r₀ * rj := by
    rw [hU0, hUj]; exact lcm_three_mul_six_mul h0j hodd0
  have hlcm1j : Nat.lcm U₁.index Uj.index = 6 * r₁ * rj := by
    rw [hU1, hUj]; exact lcm_three_mul_six_mul h1j hodd1
  have ha0j_pos : 0 < subgroupAlpha U₀ Uj := subgroupAlpha_pos U₀ Uj
  have ha1j_pos : 0 < subgroupAlpha U₁ Uj := subgroupAlpha_pos U₁ Uj
  have ha0j_lt : subgroupAlpha U₀ Uj < 3 :=
    hgcd0j ▸ subgroupAlpha_lt_gcd_of_disjoint_leftCoset hd0j
  have ha1j_lt : subgroupAlpha U₁ Uj < 3 :=
    hgcd1j ▸ subgroupAlpha_lt_gcd_of_disjoint_leftCoset hd1j
  have ha0j_or : subgroupAlpha U₀ Uj = 1 ∨ subgroupAlpha U₀ Uj = 2 := by omega
  have ha1j_or : subgroupAlpha U₁ Uj = 1 ∨ subgroupAlpha U₁ Uj = 2 := by omega
  have hI01 : (U₀ ⊓ U₁).index = 3 * r₀ * r₁ * 1 := by
    rw [← lcm_index_mul_subgroupAlpha U₀ U₁, hlcm01, ha01]
  have hI0j : (U₀ ⊓ Uj).index = 6 * r₀ * rj * subgroupAlpha U₀ Uj := by
    rw [← lcm_index_mul_subgroupAlpha U₀ Uj, hlcm0j]
  have hI1j : (U₁ ⊓ Uj).index = 6 * r₁ * rj * subgroupAlpha U₁ Uj := by
    rw [← lcm_index_mul_subgroupAlpha U₁ Uj, hlcm1j]
  have hL01j :
      Nat.lcm (Nat.lcm (U₀ ⊓ U₁).index (U₀ ⊓ Uj).index) (U₁ ⊓ Uj).index =
        6 * r₀ * r₁ * rj * Nat.lcm (subgroupAlpha U₀ Uj) (subgroupAlpha U₁ Uj) := by
    rw [hI01, hI0j, hI1j]
    exact lcm_01j_eq h01 hodd0 hodd1 (Or.inl rfl) ha0j_or ha1j_or
  have hineq1 : Nat.lcm (subgroupAlpha U₀ Uj) (subgroupAlpha U₁ Uj) ≤ subgroupAlpha U₁ Uj := by
    have h := triple_alpha_ineq U₀ U₁ Uj
    rw [hL01j, hgcd01, hU0, hI1j, ha01] at h
    have hpos : 0 < 18 * r₀ * r₁ * rj := by positivity
    refine Nat.le_of_mul_le_mul_left ?_ hpos
    calc (18 * r₀ * r₁ * rj) * Nat.lcm (subgroupAlpha U₀ Uj) (subgroupAlpha U₁ Uj)
        = 6 * r₀ * r₁ * rj * Nat.lcm (subgroupAlpha U₀ Uj) (subgroupAlpha U₁ Uj) * 3 := by ring
      _ ≤ 3 * r₀ * (6 * r₁ * rj * subgroupAlpha U₁ Uj) * 1 := h
      _ = (18 * r₀ * r₁ * rj) * subgroupAlpha U₁ Uj := by ring
  have hineq2 : Nat.lcm (subgroupAlpha U₀ Uj) (subgroupAlpha U₁ Uj) ≤ subgroupAlpha U₀ Uj := by
    have h := triple_alpha_ineq U₁ U₀ Uj
    have hL10j :
        Nat.lcm (Nat.lcm (U₁ ⊓ U₀).index (U₁ ⊓ Uj).index) (U₀ ⊓ Uj).index =
          6 * r₀ * r₁ * rj * Nat.lcm (subgroupAlpha U₀ Uj) (subgroupAlpha U₁ Uj) := by
      rw [inf_comm U₁ U₀, Nat.lcm_assoc, Nat.lcm_comm (U₁ ⊓ Uj).index, ← Nat.lcm_assoc, hL01j]
    rw [hL10j, Nat.gcd_comm, hgcd01, hU1, hI0j, subgroupAlpha_comm U₁ U₀, ha01] at h
    have hpos : 0 < 18 * r₀ * r₁ * rj := by positivity
    refine Nat.le_of_mul_le_mul_left ?_ hpos
    calc (18 * r₀ * r₁ * rj) * Nat.lcm (subgroupAlpha U₀ Uj) (subgroupAlpha U₁ Uj)
        = 6 * r₀ * r₁ * rj * Nat.lcm (subgroupAlpha U₀ Uj) (subgroupAlpha U₁ Uj) * 3 := by ring
      _ ≤ 3 * r₁ * (6 * r₀ * rj * subgroupAlpha U₀ Uj) * 1 := h
      _ = (18 * r₀ * r₁ * rj) * subgroupAlpha U₀ Uj := by ring
  rcases ha0j_or with ha0 | ha0 <;> rcases ha1j_or with ha1 | ha1
  · exact ⟨ha0, ha1⟩
  · rw [ha0, ha1] at hineq2
    exact absurd hineq2 (by decide)
  · rw [ha0, ha1] at hineq1
    exact absurd hineq1 (by decide)
  · exfalso
    have hL_j01 :
        Nat.lcm (Nat.lcm (Uj ⊓ U₀).index (Uj ⊓ U₁).index) (U₀ ⊓ U₁).index *
          Nat.gcd Uj.index U₀.index = Uj.index * (U₀ ⊓ U₁).index * subgroupAlpha Uj U₀ := by
      have hcommL :
          Nat.lcm (Nat.lcm (Uj ⊓ U₀).index (Uj ⊓ U₁).index) (U₀ ⊓ U₁).index =
            Nat.lcm (Nat.lcm (U₀ ⊓ U₁).index (U₀ ⊓ Uj).index) (U₁ ⊓ Uj).index := by
        rw [inf_comm Uj U₀, inf_comm Uj U₁, Nat.lcm_comm _ (U₀ ⊓ U₁).index, ← Nat.lcm_assoc]
      rw [hcommL, hL01j, ha0, ha1, show Nat.lcm 2 2 = 2 by decide, Nat.gcd_comm, hgcd0j, hUj,
        hI01, subgroupAlpha_comm Uj U₀, ha0]
      ring
    have hsub : ((Uj : Set G) * (U₀ : Set G) : Set G) ⊆ (Uj : Set G) * (U₁ : Set G) :=
      mul_subset_mul_of_triple_alpha_eq Uj U₀ U₁ hL_j01
    let S₁ : Set G := g₁ • ((U₁ : Set G) * (U₀ : Set G))
    let Sj : Set G := gj • ((Uj : Set G) * (U₀ : Set G))
    let K : Set G := g₀ • (U₀ : Set G)
    have hd_1j : Disjoint S₁ Sj := disjoint_smul_mul_of_subset hd1j hsub
    have hd_1K : Disjoint S₁ K := disjoint_smul_mul_leftCoset hd01.symm
    have hd_jK : Disjoint Sj K := disjoint_smul_mul_leftCoset hd0j.symm
    have hK_ne : K.Nonempty := ⟨g₀ * 1, ⟨1, U₀.one_mem, rfl⟩⟩
    have hlt := card_union_disjoint_lt_natCard hd_1j hd_1K hd_jK hK_ne
    rw [natCard_smul_set, natCard_smul_set] at hlt
    have hc1 := natCard_mul_subgroup_mul_gcd_index U₁ U₀
    have hcj := natCard_mul_subgroup_mul_gcd_index Uj U₀
    rw [Nat.gcd_comm, hgcd01, subgroupAlpha_comm, ha01, mul_one] at hc1
    rw [Nat.gcd_comm, hgcd0j, subgroupAlpha_comm, ha0] at hcj
    omega

private lemma alpha_jk_le_two_of_alpha_0_1_eq_one {G : Type*} [Group G] [Finite G]
    {U₀ U₁ Uj Uk : Subgroup G} {gj gk : G} {r₀ r₁ rj rk : ℕ}
    (hr0 : 0 < r₀) (hr1 : 0 < r₁) (hrj : 0 < rj) (hrk : 0 < rk)
    (h01 : r₀.Coprime r₁) (h0j : r₀.Coprime rj) (h0k : r₀.Coprime rk)
    (h1j : r₁.Coprime rj) (h1k : r₁.Coprime rk) (hjk : rj.Coprime rk)
    (hodd0 : Odd r₀) (hodd1 : Odd r₁)
    (hU0 : U₀.index = 3 * r₀) (hU1 : U₁.index = 3 * r₁)
    (hUj : Uj.index = 6 * rj) (hUk : Uk.index = 6 * rk)
    (hdjk : Disjoint (gj • (Uj : Set G)) (gk • (Uk : Set G)))
    (ha0j : subgroupAlpha U₀ Uj = 1) (ha0k : subgroupAlpha U₀ Uk = 1)
    (ha1j : subgroupAlpha U₁ Uj = 1) (ha1k : subgroupAlpha U₁ Uk = 1) :
    subgroupAlpha Uj Uk = 1 ∨ subgroupAlpha Uj Uk = 2 := by
  have hgcd_jk : Nat.gcd Uj.index Uk.index = 6 := by
    rw [hUj, hUk]; exact gcd_mul_left_of_coprime 6 hjk
  have hlcm_jk : Nat.lcm Uj.index Uk.index = 6 * rj * rk := by
    rw [hUj, hUk]; exact lcm_mul_left_of_coprime 6 hjk
  have ha_pos : 0 < subgroupAlpha Uj Uk := subgroupAlpha_pos Uj Uk
  have ha_lt : subgroupAlpha Uj Uk < 6 :=
    hgcd_jk ▸ subgroupAlpha_lt_gcd_of_disjoint_leftCoset hdjk
  have hIjk : (Uj ⊓ Uk).index = 6 * rj * rk * subgroupAlpha Uj Uk := by
    rw [← lcm_index_mul_subgroupAlpha Uj Uk, hlcm_jk]
  have hbound : ∀ (Ui : Subgroup G) (ri : ℕ), 0 < ri → Odd ri →
      ri.Coprime rj → ri.Coprime rk → Ui.index = 3 * ri →
      subgroupAlpha Ui Uj = 1 → subgroupAlpha Ui Uk = 1 →
      Nat.lcm ri (subgroupAlpha Uj Uk) ≤ 2 * ri := by
    intro Ui ri _ hoddi hij hik hUi haij haik
    have hgcd_ij : Nat.gcd Uj.index Ui.index = 3 := by
      rw [Nat.gcd_comm, hUi, hUj]; exact gcd_three_mul_six_mul hij hoddi
    have hlcm_ij : Nat.lcm Uj.index Ui.index = 6 * ri * rj := by
      rw [Nat.lcm_comm, hUi, hUj]; exact lcm_three_mul_six_mul hij hoddi
    have hlcm_ik : Nat.lcm Ui.index Uk.index = 6 * ri * rk := by
      rw [hUi, hUk]; exact lcm_three_mul_six_mul hik hoddi
    have hIij : (Uj ⊓ Ui).index = 6 * ri * rj := by
      rw [← lcm_index_mul_subgroupAlpha Uj Ui, hlcm_ij, subgroupAlpha_comm, haij, mul_one]
    have hIik : (Ui ⊓ Uk).index = 6 * ri * rk := by
      rw [← lcm_index_mul_subgroupAlpha Ui Uk, hlcm_ik, haik, mul_one]
    have h12 : Nat.lcm (6 * ri * rj) (6 * ri * rk) = 6 * ri * rj * rk := by
      calc Nat.lcm (6 * ri * rj) (6 * ri * rk)
          = Nat.lcm ((6 * ri) * rj) ((6 * ri) * rk) := by ring_nf
        _ = (6 * ri) * rj * rk := lcm_mul_left_of_coprime (6 * ri) hjk
        _ = 6 * ri * rj * rk := by ring
    have hL_eq :
        Nat.lcm (Nat.lcm (Uj ⊓ Ui).index (Uj ⊓ Uk).index) (Ui ⊓ Uk).index =
          6 * rj * rk * Nat.lcm ri (subgroupAlpha Uj Uk) := by
      have hcomm :
          Nat.lcm (Nat.lcm (Uj ⊓ Ui).index (Uj ⊓ Uk).index) (Ui ⊓ Uk).index =
            Nat.lcm (Nat.lcm (Uj ⊓ Ui).index (Ui ⊓ Uk).index) (Uj ⊓ Uk).index := by
        rw [Nat.lcm_assoc, Nat.lcm_comm (Uj ⊓ Uk).index, ← Nat.lcm_assoc]
      rw [hcomm, hIij, hIik, h12, hIjk]
      calc Nat.lcm (6 * ri * rj * rk) (6 * rj * rk * subgroupAlpha Uj Uk)
          = Nat.lcm ((6 * rj * rk) * ri) ((6 * rj * rk) * subgroupAlpha Uj Uk) := by ring_nf
        _ = (6 * rj * rk) * Nat.lcm ri (subgroupAlpha Uj Uk) := Nat.lcm_mul_left _ _ _
    have hineq := triple_alpha_ineq Uj Ui Uk
    rw [hL_eq, hgcd_ij, hUj, hIik, subgroupAlpha_comm Uj Ui, haij, mul_one] at hineq
    have hpos : 0 < 18 * rj * rk := by positivity
    refine Nat.le_of_mul_le_mul_left ?_ hpos
    calc (18 * rj * rk) * Nat.lcm ri (subgroupAlpha Uj Uk)
        = 6 * rj * rk * Nat.lcm ri (subgroupAlpha Uj Uk) * 3 := by ring
      _ ≤ 6 * rj * (6 * ri * rk) := hineq
      _ = (18 * rj * rk) * (2 * ri) := by ring
  have hb0 := hbound U₀ r₀ hr0 hodd0 h0j h0k hU0 ha0j ha0k
  have hb1 := hbound U₁ r₁ hr1 hodd1 h1j h1k hU1 ha1j ha1k
  have ha_cases : subgroupAlpha Uj Uk = 1 ∨ subgroupAlpha Uj Uk = 2 ∨
      subgroupAlpha Uj Uk = 3 ∨ subgroupAlpha Uj Uk = 4 ∨ subgroupAlpha Uj Uk = 5 := by omega
  rcases ha_cases with h1 | h2 | h3 | h4 | h5
  · exact Or.inl h1
  · exact Or.inr h2
  · exfalso
    rw [h3] at hb0 hb1
    by_cases hd0 : 3 ∣ r₀
    · have hnd1 : ¬ 3 ∣ r₁ := fun hd1 ↦
        absurd (Nat.dvd_gcd hd0 hd1) (by rw [h01.gcd_eq_one]; decide)
      have hc1 : r₁.Coprime 3 := (coprime_three_of_not_dvd hnd1).symm
      rw [hc1.lcm_eq_mul] at hb1
      omega
    · have hc0 : r₀.Coprime 3 := (coprime_three_of_not_dvd hd0).symm
      rw [hc0.lcm_eq_mul] at hb0
      omega
  · exfalso
    rw [h4] at hb0
    have hc0 : r₀.Coprime 4 := by
      have hc2 := coprime_two_of_odd hodd0
      simpa using hc2.mul_right hc2
    rw [hc0.lcm_eq_mul] at hb0
    omega
  · exfalso
    rw [h5] at hb0 hb1
    by_cases hd0 : 5 ∣ r₀
    · have hnd1 : ¬ 5 ∣ r₁ := fun hd1 ↦
        absurd (Nat.dvd_gcd hd0 hd1) (by rw [h01.gcd_eq_one]; decide)
      have hc1 : r₁.Coprime 5 := (coprime_five_of_not_dvd hnd1).symm
      rw [hc1.lcm_eq_mul] at hb1
      omega
    · have hc0 : r₀.Coprime 5 := (coprime_five_of_not_dvd hd0).symm
      rw [hc0.lcm_eq_mul] at hb0
      omega

private lemma subset_j0k_of_alpha_two {G : Type*} [Group G] [Finite G]
    {U₀ Uj Uk : Subgroup G} {r₀ rj rk : ℕ}
    (h0j : r₀.Coprime rj) (h0k : r₀.Coprime rk) (hjk : rj.Coprime rk)
    (hodd0 : Odd r₀)
    (hU0 : U₀.index = 3 * r₀) (hUj : Uj.index = 6 * rj) (hUk : Uk.index = 6 * rk)
    (ha0j : subgroupAlpha U₀ Uj = 1) (ha0k : subgroupAlpha U₀ Uk = 1)
    (hajk : subgroupAlpha Uj Uk = 2) :
    ((Uj : Set G) * (U₀ : Set G) : Set G) ⊆ (Uj : Set G) * (Uk : Set G) := by
  have hgcd_j0 : Nat.gcd Uj.index U₀.index = 3 := by
    rw [Nat.gcd_comm, hU0, hUj]; exact gcd_three_mul_six_mul h0j hodd0
  have hlcm_0j : Nat.lcm Uj.index U₀.index = 6 * r₀ * rj := by
    rw [Nat.lcm_comm, hU0, hUj]; exact lcm_three_mul_six_mul h0j hodd0
  have hlcm_0k : Nat.lcm U₀.index Uk.index = 6 * r₀ * rk := by
    rw [hU0, hUk]; exact lcm_three_mul_six_mul h0k hodd0
  have hlcm_jk : Nat.lcm Uj.index Uk.index = 6 * rj * rk := by
    rw [hUj, hUk]; exact lcm_mul_left_of_coprime 6 hjk
  have hIj0 : (Uj ⊓ U₀).index = 6 * r₀ * rj := by
    rw [← lcm_index_mul_subgroupAlpha Uj U₀, hlcm_0j, subgroupAlpha_comm, ha0j, mul_one]
  have hI0k : (U₀ ⊓ Uk).index = 6 * r₀ * rk := by
    rw [← lcm_index_mul_subgroupAlpha U₀ Uk, hlcm_0k, ha0k, mul_one]
  have hIjk : (Uj ⊓ Uk).index = 12 * rj * rk := by
    rw [← lcm_index_mul_subgroupAlpha Uj Uk, hlcm_jk, hajk]; ring
  have h12 : Nat.lcm (6 * r₀ * rj) (6 * r₀ * rk) = 6 * r₀ * rj * rk := by
    calc Nat.lcm (6 * r₀ * rj) (6 * r₀ * rk)
        = Nat.lcm ((6 * r₀) * rj) ((6 * r₀) * rk) := by ring_nf
      _ = (6 * r₀) * rj * rk := lcm_mul_left_of_coprime (6 * r₀) hjk
      _ = 6 * r₀ * rj * rk := by ring
  have hc02 : r₀.Coprime 2 := coprime_two_of_odd hodd0
  have hL :
      Nat.lcm (Nat.lcm (Uj ⊓ U₀).index (Uj ⊓ Uk).index) (U₀ ⊓ Uk).index =
        12 * r₀ * rj * rk := by
    have hcomm :
        Nat.lcm (Nat.lcm (Uj ⊓ U₀).index (Uj ⊓ Uk).index) (U₀ ⊓ Uk).index =
          Nat.lcm (Nat.lcm (Uj ⊓ U₀).index (U₀ ⊓ Uk).index) (Uj ⊓ Uk).index := by
      rw [Nat.lcm_assoc, Nat.lcm_comm (Uj ⊓ Uk).index, ← Nat.lcm_assoc]
    rw [hcomm, hIj0, hI0k, h12, hIjk]
    calc Nat.lcm (6 * r₀ * rj * rk) (12 * rj * rk)
        = Nat.lcm ((6 * rj * rk) * r₀) ((6 * rj * rk) * 2) := by ring_nf
      _ = (6 * rj * rk) * (r₀ * 2) := by rw [Nat.lcm_mul_left, hc02.lcm_eq_mul]
      _ = 12 * r₀ * rj * rk := by ring
  refine mul_subset_mul_of_triple_alpha_eq Uj U₀ Uk ?_
  rw [hL, hgcd_j0, hUj, hI0k, subgroupAlpha_comm Uj U₀, ha0j]
  ring

private lemma subset_j01_of_all_one {G : Type*} [Group G] [Finite G]
    {U₀ U₁ Uj : Subgroup G} {r₀ r₁ rj : ℕ}
    (h01 : r₀.Coprime r₁) (h0j : r₀.Coprime rj) (h1j : r₁.Coprime rj)
    (hodd0 : Odd r₀) (hodd1 : Odd r₁)
    (hU0 : U₀.index = 3 * r₀) (hU1 : U₁.index = 3 * r₁) (hUj : Uj.index = 6 * rj)
    (ha01 : subgroupAlpha U₀ U₁ = 1) (ha0j : subgroupAlpha U₀ Uj = 1)
    (ha1j : subgroupAlpha U₁ Uj = 1) :
    ((Uj : Set G) * (U₀ : Set G) : Set G) ⊆ (Uj : Set G) * (U₁ : Set G) ∧
    ((U₀ : Set G) * (Uj : Set G) : Set G) ⊆ (U₀ : Set G) * (U₁ : Set G) := by
  have hgcd0j : Nat.gcd U₀.index Uj.index = 3 := by
    rw [hU0, hUj]; exact gcd_three_mul_six_mul h0j hodd0
  have hlcm01 : Nat.lcm U₀.index U₁.index = 3 * r₀ * r₁ := by
    rw [hU0, hU1]; exact lcm_mul_left_of_coprime 3 h01
  have hlcm0j : Nat.lcm U₀.index Uj.index = 6 * r₀ * rj := by
    rw [hU0, hUj]; exact lcm_three_mul_six_mul h0j hodd0
  have hlcm1j : Nat.lcm U₁.index Uj.index = 6 * r₁ * rj := by
    rw [hU1, hUj]; exact lcm_three_mul_six_mul h1j hodd1
  have hI01 : (U₀ ⊓ U₁).index = 3 * r₀ * r₁ := by
    rw [← lcm_index_mul_subgroupAlpha U₀ U₁, hlcm01, ha01, mul_one]
  have hI0j : (U₀ ⊓ Uj).index = 6 * r₀ * rj := by
    rw [← lcm_index_mul_subgroupAlpha U₀ Uj, hlcm0j, ha0j, mul_one]
  have hI1j : (U₁ ⊓ Uj).index = 6 * r₁ * rj := by
    rw [← lcm_index_mul_subgroupAlpha U₁ Uj, hlcm1j, ha1j, mul_one]
  have hL01j :
      Nat.lcm (Nat.lcm (U₀ ⊓ U₁).index (U₀ ⊓ Uj).index) (U₁ ⊓ Uj).index =
        6 * r₀ * r₁ * rj := by
    have := lcm_01j_eq (rj := rj) h01 hodd0 hodd1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
    simpa only [mul_one, Nat.lcm_self, ← hI01, ← hI0j, ← hI1j] using this
  refine ⟨?_, ?_⟩
  · refine mul_subset_mul_of_triple_alpha_eq Uj U₀ U₁ ?_
    have hcommL :
        Nat.lcm (Nat.lcm (Uj ⊓ U₀).index (Uj ⊓ U₁).index) (U₀ ⊓ U₁).index =
          6 * r₀ * r₁ * rj := by
      rw [inf_comm Uj U₀, inf_comm Uj U₁, Nat.lcm_comm _ (U₀ ⊓ U₁).index, ← Nat.lcm_assoc, hL01j]
    rw [hcommL, Nat.gcd_comm, hgcd0j, hUj, hI01, subgroupAlpha_comm Uj U₀, ha0j]
    ring
  · refine mul_subset_mul_of_triple_alpha_eq U₀ Uj U₁ ?_
    have hcommL :
        Nat.lcm (Nat.lcm (U₀ ⊓ Uj).index (U₀ ⊓ U₁).index) (Uj ⊓ U₁).index =
          6 * r₀ * r₁ * rj := by
      rw [Nat.lcm_comm (U₀ ⊓ Uj).index, inf_comm Uj U₁, hL01j]
    rw [hcommL, hgcd0j, hU0, inf_comm Uj U₁, hI1j, ha0j]
    ring

private lemma subset_abc_of_all_one {G : Type*} [Group G] [Finite G]
    {Ua Ub Uc : Subgroup G} {ra rb rc : ℕ}
    (hab : ra.Coprime rb) (hac : ra.Coprime rc) (hbc : rb.Coprime rc)
    (hUa : Ua.index = 6 * ra) (hUb : Ub.index = 6 * rb) (hUc : Uc.index = 6 * rc)
    (ha_ab : subgroupAlpha Ua Ub = 1) (ha_ac : subgroupAlpha Ua Uc = 1)
    (ha_bc : subgroupAlpha Ub Uc = 1) :
    ((Ua : Set G) * (Ub : Set G) : Set G) ⊆ (Ua : Set G) * (Uc : Set G) := by
  have hgcd_ab : Nat.gcd Ua.index Ub.index = 6 := by
    rw [hUa, hUb]; exact gcd_mul_left_of_coprime 6 hab
  have hlcm_ab : Nat.lcm Ua.index Ub.index = 6 * ra * rb := by
    rw [hUa, hUb]; exact lcm_mul_left_of_coprime 6 hab
  have hlcm_ac : Nat.lcm Ua.index Uc.index = 6 * ra * rc := by
    rw [hUa, hUc]; exact lcm_mul_left_of_coprime 6 hac
  have hlcm_bc : Nat.lcm Ub.index Uc.index = 6 * rb * rc := by
    rw [hUb, hUc]; exact lcm_mul_left_of_coprime 6 hbc
  have hIab : (Ua ⊓ Ub).index = 6 * ra * rb := by
    rw [← lcm_index_mul_subgroupAlpha Ua Ub, hlcm_ab, ha_ab, mul_one]
  have hIac : (Ua ⊓ Uc).index = 6 * ra * rc := by
    rw [← lcm_index_mul_subgroupAlpha Ua Uc, hlcm_ac, ha_ac, mul_one]
  have hIbc : (Ub ⊓ Uc).index = 6 * rb * rc := by
    rw [← lcm_index_mul_subgroupAlpha Ub Uc, hlcm_bc, ha_bc, mul_one]
  have hL :
      Nat.lcm (Nat.lcm (Ua ⊓ Ub).index (Ua ⊓ Uc).index) (Ub ⊓ Uc).index =
        6 * ra * rb * rc := by
    rw [hIab, hIac, hIbc]
    have h12 : Nat.lcm (6 * ra * rb) (6 * ra * rc) = 6 * ra * rb * rc := by
      calc Nat.lcm (6 * ra * rb) (6 * ra * rc)
          = Nat.lcm ((6 * ra) * rb) ((6 * ra) * rc) := by ring_nf
        _ = (6 * ra) * rb * rc := lcm_mul_left_of_coprime (6 * ra) hbc
        _ = 6 * ra * rb * rc := by ring
    rw [h12]
    exact Nat.lcm_eq_left ⟨ra, by ring⟩
  refine mul_subset_mul_of_triple_alpha_eq Ua Ub Uc ?_
  rw [hL, hgcd_ab, hUa, hIbc, ha_ab]
  ring

private lemma subset_jki_of_all_one {G : Type*} [Group G] [Finite G]
    {Ui Uj Uk : Subgroup G} {ri rj rk : ℕ}
    (hij : ri.Coprime rj) (hik : ri.Coprime rk) (hjk : rj.Coprime rk) (hoddi : Odd ri)
    (hUi : Ui.index = 3 * ri) (hUj : Uj.index = 6 * rj) (hUk : Uk.index = 6 * rk)
    (haij : subgroupAlpha Ui Uj = 1) (haik : subgroupAlpha Ui Uk = 1)
    (hajk : subgroupAlpha Uj Uk = 1) :
    ((Uj : Set G) * (Uk : Set G) : Set G) ⊆ (Uj : Set G) * (Ui : Set G) := by
  have hgcd_jk : Nat.gcd Uj.index Uk.index = 6 := by
    rw [hUj, hUk]; exact gcd_mul_left_of_coprime 6 hjk
  have hlcm_ij : Nat.lcm Ui.index Uj.index = 6 * ri * rj := by
    rw [hUi, hUj]; exact lcm_three_mul_six_mul hij hoddi
  have hlcm_ik : Nat.lcm Ui.index Uk.index = 6 * ri * rk := by
    rw [hUi, hUk]; exact lcm_three_mul_six_mul hik hoddi
  have hlcm_jk : Nat.lcm Uj.index Uk.index = 6 * rj * rk := by
    rw [hUj, hUk]; exact lcm_mul_left_of_coprime 6 hjk
  have hIjk : (Uj ⊓ Uk).index = 6 * rj * rk := by
    rw [← lcm_index_mul_subgroupAlpha Uj Uk, hlcm_jk, hajk, mul_one]
  have hIji : (Uj ⊓ Ui).index = 6 * ri * rj := by
    rw [← lcm_index_mul_subgroupAlpha Uj Ui, Nat.lcm_comm, hlcm_ij, subgroupAlpha_comm, haij,
      mul_one]
  have hIki : (Uk ⊓ Ui).index = 6 * ri * rk := by
    rw [← lcm_index_mul_subgroupAlpha Uk Ui, Nat.lcm_comm, hlcm_ik, subgroupAlpha_comm, haik,
      mul_one]
  have hL :
      Nat.lcm (Nat.lcm (Uj ⊓ Uk).index (Uj ⊓ Ui).index) (Uk ⊓ Ui).index =
        6 * ri * rj * rk := by
    rw [hIjk, hIji, hIki]
    have h12 : Nat.lcm (6 * rj * rk) (6 * ri * rj) = 6 * ri * rj * rk := by
      calc Nat.lcm (6 * rj * rk) (6 * ri * rj)
          = Nat.lcm ((6 * rj) * rk) ((6 * rj) * ri) := by ring_nf
        _ = (6 * rj) * rk * ri := lcm_mul_left_of_coprime (6 * rj) hik.symm
        _ = 6 * ri * rj * rk := by ring
    rw [h12]; exact Nat.lcm_eq_left ⟨rj, by ring⟩
  refine mul_subset_mul_of_triple_alpha_eq Uj Uk Ui ?_
  rw [hL, hgcd_jk, hUj, hIki, hajk]; ring

private lemma not_alpha_01_eq_one {G : Type*} [Group G] [Finite G]
    {U : Fin 5 → Subgroup G} {g : Fin 5 → G} {r : Fin 5 → ℕ}
    (hr_pos : ∀ i, 0 < r i) (hr_coprime : Pairwise fun i j ↦ (r i).Coprime (r j))
    (hr0_odd : Odd (r 0)) (hr1_odd : Odd (r 1))
    (hU0 : (U 0).index = 3 * r 0) (hU1 : (U 1).index = 3 * r 1)
    (hU2 : (U 2).index = 6 * r 2) (hU3 : (U 3).index = 6 * r 3) (hU4 : (U 4).index = 6 * r 4)
    (hdisj : Set.PairwiseDisjoint Set.univ fun i ↦ g i • (U i : Set G))
    (ha01 : subgroupAlpha (U 0) (U 1) = 1) : False := by
  have hd (i j : Fin 5) (hij : i ≠ j) : Disjoint (g i • (U i : Set G)) (g j • (U j : Set G)) :=
    hdisj trivial trivial hij
  have hc (i j : Fin 5) (hij : i ≠ j) : (r i).Coprime (r j) := hr_coprime hij
  obtain ⟨ha02, ha12⟩ := alpha_01_eq_one_forces_0j_1j_eq_one (hr_pos 0) (hr_pos 1) (hr_pos 2)
    (hc 0 1 (by decide)) (hc 0 2 (by decide)) (hc 1 2 (by decide)) hr0_odd hr1_odd hU0 hU1 hU2
    (hd 0 1 (by decide)) (hd 0 2 (by decide)) (hd 1 2 (by decide)) ha01
  obtain ⟨ha03, ha13⟩ := alpha_01_eq_one_forces_0j_1j_eq_one (hr_pos 0) (hr_pos 1) (hr_pos 3)
    (hc 0 1 (by decide)) (hc 0 3 (by decide)) (hc 1 3 (by decide)) hr0_odd hr1_odd hU0 hU1 hU3
    (hd 0 1 (by decide)) (hd 0 3 (by decide)) (hd 1 3 (by decide)) ha01
  obtain ⟨ha04, ha14⟩ := alpha_01_eq_one_forces_0j_1j_eq_one (hr_pos 0) (hr_pos 1) (hr_pos 4)
    (hc 0 1 (by decide)) (hc 0 4 (by decide)) (hc 1 4 (by decide)) hr0_odd hr1_odd hU0 hU1 hU4
    (hd 0 1 (by decide)) (hd 0 4 (by decide)) (hd 1 4 (by decide)) ha01
  have ha23_or := alpha_jk_le_two_of_alpha_0_1_eq_one (hr_pos 0) (hr_pos 1) (hr_pos 2) (hr_pos 3)
    (hc 0 1 (by decide)) (hc 0 2 (by decide)) (hc 0 3 (by decide))
    (hc 1 2 (by decide)) (hc 1 3 (by decide)) (hc 2 3 (by decide))
    hr0_odd hr1_odd hU0 hU1 hU2 hU3 (hd 2 3 (by decide)) ha02 ha03 ha12 ha13
  have ha24_or := alpha_jk_le_two_of_alpha_0_1_eq_one (hr_pos 0) (hr_pos 1) (hr_pos 2) (hr_pos 4)
    (hc 0 1 (by decide)) (hc 0 2 (by decide)) (hc 0 4 (by decide))
    (hc 1 2 (by decide)) (hc 1 4 (by decide)) (hc 2 4 (by decide))
    hr0_odd hr1_odd hU0 hU1 hU2 hU4 (hd 2 4 (by decide)) ha02 ha04 ha12 ha14
  have ha34_or := alpha_jk_le_two_of_alpha_0_1_eq_one (hr_pos 0) (hr_pos 1) (hr_pos 3) (hr_pos 4)
    (hc 0 1 (by decide)) (hc 0 3 (by decide)) (hc 0 4 (by decide))
    (hc 1 3 (by decide)) (hc 1 4 (by decide)) (hc 3 4 (by decide))
    hr0_odd hr1_odd hU0 hU1 hU3 hU4 (hd 3 4 (by decide)) ha03 ha04 ha13 ha14
  have htwo_kill : ∀ (j k : Fin 5), j ≠ k →
      (j = 2 ∨ j = 3 ∨ j = 4) → (k = 2 ∨ k = 3 ∨ k = 4) →
      (U j).index = 6 * r j → (U k).index = 6 * r k →
      subgroupAlpha (U 0) (U j) = 1 → subgroupAlpha (U 0) (U k) = 1 →
      subgroupAlpha (U 1) (U j) = 1 → subgroupAlpha (U 1) (U k) = 1 →
      subgroupAlpha (U j) (U k) = 2 → False := by
    intro j k hjk hj_mem hk_mem hUj hUk h0j h0k h1j h1k hjk2
    have h0_ne_j : (0 : Fin 5) ≠ j := by rcases hj_mem with rfl | rfl | rfl <;> decide
    have h0_ne_k : (0 : Fin 5) ≠ k := by rcases hk_mem with rfl | rfl | rfl <;> decide
    have h1_ne_j : (1 : Fin 5) ≠ j := by rcases hj_mem with rfl | rfl | rfl <;> decide
    have h1_ne_k : (1 : Fin 5) ≠ k := by rcases hk_mem with rfl | rfl | rfl <;> decide
    have hsub_j01 := (subset_j01_of_all_one (hc 0 1 (by decide)) (hc 0 j h0_ne_j) (hc 1 j h1_ne_j)
      hr0_odd hr1_odd hU0 hU1 hUj ha01 h0j h1j).1
    have hsub_k01 := (subset_j01_of_all_one (hc 0 1 (by decide)) (hc 0 k h0_ne_k) (hc 1 k h1_ne_k)
      hr0_odd hr1_odd hU0 hU1 hUk ha01 h0k h1k).1
    have hsub_j0k := subset_j0k_of_alpha_two (hc 0 j h0_ne_j) (hc 0 k h0_ne_k) (hc j k hjk)
      hr0_odd hU0 hUj hUk h0j h0k hjk2
    let S₁ : Set G := g 1 • ((U 1 : Set G) * (U 0 : Set G))
    let Sj : Set G := g j • ((U j : Set G) * (U 0 : Set G))
    let Sk : Set G := g k • ((U k : Set G) * (U 0 : Set G))
    let K : Set G := g 0 • (U 0 : Set G)
    have hd_1j : Disjoint S₁ Sj := disjoint_smul_mul_of_subset (hd 1 j h1_ne_j) hsub_j01
    have hd_1k : Disjoint S₁ Sk := disjoint_smul_mul_of_subset (hd 1 k h1_ne_k) hsub_k01
    have hd_kj : Disjoint Sk Sj := disjoint_smul_mul_of_subset (hd k j hjk.symm) hsub_j0k
    have hd_1K : Disjoint S₁ K := disjoint_smul_mul_leftCoset (hd 1 0 (by decide))
    have hd_jK : Disjoint Sj K := disjoint_smul_mul_leftCoset (hd j 0 h0_ne_j.symm)
    have hd_kK : Disjoint Sk K := disjoint_smul_mul_leftCoset (hd k 0 h0_ne_k.symm)
    have hK_ne : K.Nonempty := ⟨g 0 * 1, ⟨1, (U 0).one_mem, rfl⟩⟩
    have hlt := card_three_disjoint_lt_natCard hd_1j hd_1k hd_kj.symm hd_1K hd_jK hd_kK hK_ne
    rw [natCard_smul_set, natCard_smul_set, natCard_smul_set] at hlt
    have hc1 := natCard_mul_subgroup_mul_gcd_index (U 1) (U 0)
    have hcj := natCard_mul_subgroup_mul_gcd_index (U j) (U 0)
    have hck := natCard_mul_subgroup_mul_gcd_index (U k) (U 0)
    have hgcd10 : Nat.gcd (U 1).index (U 0).index = 3 := by
      rw [Nat.gcd_comm, hU0, hU1]; exact gcd_mul_left_of_coprime 3 (hc 0 1 (by decide))
    have hgcdj0 : Nat.gcd (U j).index (U 0).index = 3 := by
      rw [Nat.gcd_comm, hU0, hUj]; exact gcd_three_mul_six_mul (hc 0 j h0_ne_j) hr0_odd
    have hgcdk0 : Nat.gcd (U k).index (U 0).index = 3 := by
      rw [Nat.gcd_comm, hU0, hUk]; exact gcd_three_mul_six_mul (hc 0 k h0_ne_k) hr0_odd
    rw [hgcd10, subgroupAlpha_comm, ha01, mul_one] at hc1
    rw [hgcdj0, subgroupAlpha_comm, h0j, mul_one] at hcj
    rw [hgcdk0, subgroupAlpha_comm, h0k, mul_one] at hck
    omega
  rcases ha23_or with ha23 | ha23
  · rcases ha24_or with ha24 | ha24
    · rcases ha34_or with ha34 | ha34
      · have hsub_021 := (subset_j01_of_all_one (hc 0 1 (by decide)) (hc 0 2 (by decide))
          (hc 1 2 (by decide)) hr0_odd hr1_odd hU0 hU1 hU2 ha01 ha02 ha12).2
        have hsub_320 := subset_jki_of_all_one (hc 0 3 (by decide)) (hc 0 2 (by decide))
          (hc 3 2 (by decide)) hr0_odd hU0 hU3 hU2 ha03 ha02 (by rwa [subgroupAlpha_comm])
        have hsub_321 := subset_jki_of_all_one (hc 1 3 (by decide)) (hc 1 2 (by decide))
          (hc 3 2 (by decide)) hr1_odd hU1 hU3 hU2 ha13 ha12 (by rwa [subgroupAlpha_comm])
        have hsub_420 := subset_jki_of_all_one (hc 0 4 (by decide)) (hc 0 2 (by decide))
          (hc 4 2 (by decide)) hr0_odd hU0 hU4 hU2 ha04 ha02 (by rwa [subgroupAlpha_comm])
        have hsub_421 := subset_jki_of_all_one (hc 1 4 (by decide)) (hc 1 2 (by decide))
          (hc 4 2 (by decide)) hr1_odd hU1 hU4 hU2 ha14 ha12 (by rwa [subgroupAlpha_comm])
        have hsub_324 := subset_abc_of_all_one (hc 3 2 (by decide)) (hc 3 4 (by decide))
          (hc 2 4 (by decide)) hU3 hU2 hU4 (by rwa [subgroupAlpha_comm]) ha34 ha24
        let S₀ : Set G := g 0 • ((U 0 : Set G) * (U 2 : Set G))
        let S₁ : Set G := g 1 • ((U 1 : Set G) * (U 2 : Set G))
        let S₃ : Set G := g 3 • ((U 3 : Set G) * (U 2 : Set G))
        let S₄ : Set G := g 4 • ((U 4 : Set G) * (U 2 : Set G))
        let K : Set G := g 2 • (U 2 : Set G)
        have hd_10 : Disjoint S₁ S₀ := disjoint_smul_mul_of_subset (hd 1 0 (by decide)) hsub_021
        have hd_03 : Disjoint S₀ S₃ := disjoint_smul_mul_of_subset (hd 0 3 (by decide)) hsub_320
        have hd_04 : Disjoint S₀ S₄ := disjoint_smul_mul_of_subset (hd 0 4 (by decide)) hsub_420
        have hd_13 : Disjoint S₁ S₃ := disjoint_smul_mul_of_subset (hd 1 3 (by decide)) hsub_321
        have hd_14 : Disjoint S₁ S₄ := disjoint_smul_mul_of_subset (hd 1 4 (by decide)) hsub_421
        have hd_43 : Disjoint S₄ S₃ := disjoint_smul_mul_of_subset (hd 4 3 (by decide)) hsub_324
        have hd_0K : Disjoint S₀ K := disjoint_smul_mul_leftCoset (hd 0 2 (by decide))
        have hd_1K : Disjoint S₁ K := disjoint_smul_mul_leftCoset (hd 1 2 (by decide))
        have hd_3K : Disjoint S₃ K := disjoint_smul_mul_leftCoset (hd 3 2 (by decide))
        have hd_4K : Disjoint S₄ K := disjoint_smul_mul_leftCoset (hd 4 2 (by decide))
        have hK_ne : K.Nonempty := ⟨g 2 * 1, ⟨1, (U 2).one_mem, rfl⟩⟩
        have hlt := card_four_disjoint_lt_natCard hd_10.symm hd_03 hd_04 hd_13 hd_14 hd_43.symm
          hd_0K hd_1K hd_3K hd_4K hK_ne
        rw [natCard_smul_set, natCard_smul_set, natCard_smul_set, natCard_smul_set] at hlt
        have hc0 := natCard_mul_subgroup_mul_gcd_index (U 0) (U 2)
        have hc1 := natCard_mul_subgroup_mul_gcd_index (U 1) (U 2)
        have hc3 := natCard_mul_subgroup_mul_gcd_index (U 3) (U 2)
        have hc4 := natCard_mul_subgroup_mul_gcd_index (U 4) (U 2)
        have hgcd02 : Nat.gcd (U 0).index (U 2).index = 3 := by
          rw [hU0, hU2]; exact gcd_three_mul_six_mul (hc 0 2 (by decide)) hr0_odd
        have hgcd12 : Nat.gcd (U 1).index (U 2).index = 3 := by
          rw [hU1, hU2]; exact gcd_three_mul_six_mul (hc 1 2 (by decide)) hr1_odd
        have hgcd32 : Nat.gcd (U 3).index (U 2).index = 6 := by
          rw [hU3, hU2]; exact gcd_mul_left_of_coprime 6 (hc 3 2 (by decide))
        have hgcd42 : Nat.gcd (U 4).index (U 2).index = 6 := by
          rw [hU4, hU2]; exact gcd_mul_left_of_coprime 6 (hc 4 2 (by decide))
        rw [hgcd02, ha02, mul_one] at hc0; rw [hgcd12, ha12, mul_one] at hc1
        rw [hgcd32, subgroupAlpha_comm, ha23, mul_one] at hc3
        rw [hgcd42, subgroupAlpha_comm, ha24, mul_one] at hc4
        omega
      · exact htwo_kill 3 4 (by decide) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
          hU3 hU4 ha03 ha04 ha13 ha14 ha34
    · exact htwo_kill 2 4 (by decide) (Or.inl rfl) (Or.inr (Or.inr rfl))
        hU2 hU4 ha02 ha04 ha12 ha14 ha24
  · exact htwo_kill 2 3 (by decide) (Or.inl rfl) (Or.inr (Or.inl rfl))
      hU2 hU3 ha02 ha03 ha12 ha13 ha23

private lemma not_exists_ms46_witness {G : Type*} [Group G]
    {U : Fin 5 → Subgroup G} {g : Fin 5 → G} {r : Fin 5 → ℕ}
    (hr_pos : ∀ i, 0 < r i) (hr_coprime : Pairwise fun i j ↦ (r i).Coprime (r j))
    (hr0_odd : Odd (r 0)) (hr1_odd : Odd (r 1))
    (hU0 : (U 0).index = 3 * r 0) (hU1 : (U 1).index = 3 * r 1)
    (hU2 : (U 2).index = 6 * r 2) (hU3 : (U 3).index = 6 * r 3) (hU4 : (U 4).index = 6 * r 4)
    (hdisj : Set.PairwiseDisjoint Set.univ fun i ↦ g i • (U i : Set G)) : False := by
  have hfin : ∀ i, (U i).FiniteIndex := fun i ↦ by
    fin_cases i
    · exact ⟨by change (U 0).index ≠ 0; have := hr_pos 0; omega⟩
    · exact ⟨by change (U 1).index ≠ 0; have := hr_pos 1; omega⟩
    · exact ⟨by change (U 2).index ≠ 0; have := hr_pos 2; omega⟩
    · exact ⟨by change (U 3).index ≠ 0; have := hr_pos 3; omega⟩
    · exact ⟨by change (U 4).index ≠ 0; have := hr_pos 4; omega⟩
  let N := normalCoreInf U
  have : Finite (G ⧸ N) := finite_quotient_normalCoreInf U hfin
  let V : Fin 5 → Subgroup (G ⧸ N) := fun i ↦ (U i).map (QuotientGroup.mk' N)
  let q : Fin 5 → G ⧸ N := fun i ↦ QuotientGroup.mk' N (g i)
  have hV0 : (V 0).index = 3 * r 0 := (index_map_mk'_normalCoreInf U 0).trans hU0
  have hV1 : (V 1).index = 3 * r 1 := (index_map_mk'_normalCoreInf U 1).trans hU1
  have hV2 : (V 2).index = 6 * r 2 := (index_map_mk'_normalCoreInf U 2).trans hU2
  have hV3 : (V 3).index = 6 * r 3 := (index_map_mk'_normalCoreInf U 3).trans hU3
  have hV4 : (V 4).index = 6 * r 4 := (index_map_mk'_normalCoreInf U 4).trans hU4
  have hdisjV : Set.PairwiseDisjoint Set.univ fun i ↦ q i • (V i : Set (G ⧸ N)) :=
    (pairwiseDisjoint_smul_map_mk'_normalCoreInf_iff U g).mpr hdisj
  let V' : Fin 5 → Subgroup (G ⧸ N) := fun i ↦ (V i).map (MulAut.conj (q i)).toMonoidHom
  have hdual := conj_coset_duality (U := V) (g := q) hdisjV
  have hidx' : ∀ i, (V' i).index = (V i).index := hdual.1
  have hdisj' : Set.PairwiseDisjoint Set.univ (fun i ↦ (q i)⁻¹ • (V' i : Set (G ⧸ N))) :=
    hdual.2.1
  have hsum' : ∀ ⦃i j : Fin 5⦄, i ≠ j →
      subgroupAlpha (V i) (V j) + subgroupAlpha (V' i) (V' j) ≤
        Nat.gcd (V i).index (V j).index := hdual.2.2
  have hgcd01 : Nat.gcd (V 0).index (V 1).index = 3 := by
    rw [hV0, hV1]; exact gcd_mul_left_of_coprime 3 (hr_coprime (by decide : (0 : Fin 5) ≠ 1))
  have ha01_pos : 0 < subgroupAlpha (V 0) (V 1) := subgroupAlpha_pos (V 0) (V 1)
  have ha01'_pos : 0 < subgroupAlpha (V' 0) (V' 1) := subgroupAlpha_pos (V' 0) (V' 1)
  have hsum01 : subgroupAlpha (V 0) (V 1) + subgroupAlpha (V' 0) (V' 1) ≤ 3 :=
    hgcd01 ▸ hsum' (by decide : (0 : Fin 5) ≠ 1)
  have hor : subgroupAlpha (V 0) (V 1) = 1 ∨ subgroupAlpha (V' 0) (V' 1) = 1 := by omega
  rcases hor with h1 | h1'
  · exact not_alpha_01_eq_one hr_pos hr_coprime hr0_odd hr1_odd hV0 hV1 hV2 hV3 hV4 hdisjV h1
  · exact not_alpha_01_eq_one hr_pos hr_coprime hr0_odd hr1_odd
      ((hidx' 0).trans hV0) ((hidx' 1).trans hV1) ((hidx' 2).trans hV2)
      ((hidx' 3).trans hV3) ((hidx' 4).trans hV4) hdisj' h1'

/-- **Margolis–Schnabel $\alpha$-parameter restriction**: if `U : Fin 5 → Subgroup G` has indices
`3 * r 0`, `3 * r 1`, `6 * r 2`, `6 * r 3`, `6 * r 4` where `r : Fin 5 → ℕ` consists of pairwise
coprime positive integers with `r 0` and `r 1` odd, and if left cosets `g i • U i` are pairwise
disjoint, then up to a permutation `σ` of `Fin 2` and a permutation `τ` of `Fin 3`, the pairwise
`subgroupAlpha` values follow the Margolis–Schnabel table with `3 ∣ r (f 1)` and `2 ∣ r (f 2)`. -/
theorem margolis_schnabel_lemma_4_6 {G : Type*} [Group G]
    {U : Fin 5 → Subgroup G} {g : Fin 5 → G} {r : Fin 5 → ℕ}
    (hr_pos : ∀ i, 0 < r i) (hr_coprime : Pairwise fun i j ↦ (r i).Coprime (r j))
    (hr0_odd : Odd (r 0)) (hr1_odd : Odd (r 1))
    (hU0 : (U 0).index = 3 * r 0) (hU1 : (U 1).index = 3 * r 1)
    (hU2 : (U 2).index = 6 * r 2) (hU3 : (U 3).index = 6 * r 3) (hU4 : (U 4).index = 6 * r 4)
    (hdisj : Set.PairwiseDisjoint Set.univ fun i ↦ g i • (U i : Set G)) :
    ∃ (σ : Equiv.Perm (Fin 2)) (τ : Equiv.Perm (Fin 3)),
      let f : Fin 5 → Fin 5 := Fin.append (fun i ↦ Fin.castAdd 3 (σ i))
        (fun j ↦ Fin.natAdd 2 (τ j))
      subgroupAlpha (U (f 0)) (U (f 1)) = 2 ∧ subgroupAlpha (U (f 0)) (U (f 2)) = 1 ∧
      subgroupAlpha (U (f 0)) (U (f 3)) = 2 ∧ subgroupAlpha (U (f 0)) (U (f 4)) = 2 ∧
      subgroupAlpha (U (f 1)) (U (f 2)) = 1 ∧ subgroupAlpha (U (f 1)) (U (f 3)) = 2 ∧
      subgroupAlpha (U (f 1)) (U (f 4)) = 2 ∧ subgroupAlpha (U (f 2)) (U (f 3)) = 3 ∧
      subgroupAlpha (U (f 2)) (U (f 4)) = 1 ∧ subgroupAlpha (U (f 3)) (U (f 4)) = 1 ∧
      3 ∣ r (f 1) ∧ 2 ∣ r (f 2) :=
  False.elim (not_exists_ms46_witness hr_pos hr_coprime hr0_odd hr1_odd hU0 hU1 hU2 hU3 hU4 hdisj)

/-- **Impossibility of the Margolis–Schnabel length-`5` family (indexed form)**: for every group
`G` and every family `r : Fin 5 → ℕ` of pairwise coprime positive integers with `r 0` and `r 1`
odd, the tuple `![3 * r 0, 3 * r 1, 6 * r 2, 6 * r 3, 6 * r 4]` is not $G$-harmonic. -/
theorem not_isGHarmonic_ms46_pattern (G : Type*) [Group G] {r : Fin 5 → ℕ}
    (hr_pos : ∀ i, 0 < r i) (hr_coprime : Pairwise fun i j ↦ (r i).Coprime (r j))
    (hodd0 : Odd (r 0)) (hodd1 : Odd (r 1)) :
    ¬ IsGHarmonic G ![3 * r 0, 3 * r 1, 6 * r 2, 6 * r 3, 6 * r 4] := by
  intro hGH
  obtain ⟨_, U, g, hidx, hdisj⟩ := isGHarmonic_iff.mp hGH
  obtain ⟨σ, τ, _, _, _, _, _, _, _, ha23, ha24, ha34, hdvd3, _⟩ :=
    margolis_schnabel_lemma_4_6 hr_pos hr_coprime hodd0 hodd1
      (hidx 0) (hidx 1) (hidx 2) (hidx 3) (hidx 4) hdisj
  let f : Fin 5 → Fin 5 := Fin.append (fun i ↦ Fin.castAdd 3 (σ i)) (fun j ↦ Fin.natAdd 2 (τ j))
  have hf2_eq : f 2 = Fin.natAdd 2 (τ 0) := by
    change Fin.append _ _ (Fin.natAdd 2 (0 : Fin 3)) = _; rw [Fin.append_right]
  have hf3_eq : f 3 = Fin.natAdd 2 (τ 1) := by
    change Fin.append _ _ (Fin.natAdd 2 (1 : Fin 3)) = _; rw [Fin.append_right]
  have hf4_eq : f 4 = Fin.natAdd 2 (τ 2) := by
    change Fin.append _ _ (Fin.natAdd 2 (2 : Fin 3)) = _; rw [Fin.append_right]
  have hf1_eq : f 1 = Fin.castAdd 3 (σ 1) := by
    change Fin.append _ _ (Fin.castAdd 3 (1 : Fin 2)) = _; rw [Fin.append_left]
  have hidx_natAdd : ∀ j : Fin 3, (U (Fin.natAdd 2 j)).index = 6 * r (Fin.natAdd 2 j) := fun j ↦ by
    fin_cases j
    · exact hidx 2
    · exact hidx 3
    · exact hidx 4
  have hU_f2 : (U (f 2)).index = 6 * r (f 2) := hf2_eq ▸ hidx_natAdd (τ 0)
  have hU_f3 : (U (f 3)).index = 6 * r (f 3) := hf3_eq ▸ hidx_natAdd (τ 1)
  have hU_f4 : (U (f 4)).index = 6 * r (f 4) := hf4_eq ▸ hidx_natAdd (τ 2)
  have h23_ne : f 2 ≠ f 3 := by
    rw [hf2_eq, hf3_eq]; exact fun h ↦ absurd (τ.injective (Fin.natAdd_injective 3 2 h)) (by decide)
  have h24_ne : f 2 ≠ f 4 := by
    rw [hf2_eq, hf4_eq]; exact fun h ↦ absurd (τ.injective (Fin.natAdd_injective 3 2 h)) (by decide)
  have h34_ne : f 3 ≠ f 4 := by
    rw [hf3_eq, hf4_eq]; exact fun h ↦ absurd (τ.injective (Fin.natAdd_injective 3 2 h)) (by decide)
  have h1_ne_natAdd : ∀ j : Fin 3, f 1 ≠ Fin.natAdd 2 j := fun j ↦ by
    rw [hf1_eq]
    have hlt : (Fin.castAdd 3 (σ 1)).1 < 2 := (σ 1).2
    have hge : 2 ≤ (Fin.natAdd 2 j).1 := by simp [Fin.natAdd]
    exact fun h ↦ by have := congrArg Fin.val h; omega
  have hndvd_j : ∀ j : Fin 3, ¬ 3 ∣ r (Fin.natAdd 2 j) := fun j hd ↦ by
    have hg := Nat.dvd_gcd hdvd3 hd
    rw [(hr_coprime (h1_ne_natAdd j)).gcd_eq_one] at hg; exact absurd hg (by decide)
  have hndvd_prod : ¬ 3 ∣ r (f 2) * r (f 3) * r (f 4) := fun hd ↦ by
    have hp : Nat.Prime 3 := by decide
    rcases hp.dvd_mul.mp hd with hd23 | hd4
    · rcases hp.dvd_mul.mp hd23 with hd2 | hd3
      · exact hndvd_j (τ 0) (hf2_eq ▸ hd2)
      · exact hndvd_j (τ 1) (hf3_eq ▸ hd3)
    · exact hndvd_j (τ 2) (hf4_eq ▸ hd4)
  exact not_subgroupAlpha_three_one_one hU_f2 hU_f3 hU_f4
    (hr_coprime h23_ne) (hr_coprime h24_ne) (hr_coprime h34_ne) hndvd_prod ⟨ha23, ha24, ha34⟩

/-- **Impossibility of the Margolis–Schnabel length-`5` family**: for every group `G` and pairwise
coprime positive integers `r₁, r₂, r₃, r₄, r₅` with `r₁` and `r₂` odd, the tuple
`(3 * r₁, 3 * r₂, 6 * r₃, 6 * r₄, 6 * r₅)` is not $G$-harmonic. -/
theorem not_isGHarmonic_three_three_six_six_six (G : Type*) [Group G]
    {r₁ r₂ r₃ r₄ r₅ : ℕ}
    (hr1 : 0 < r₁) (hr2 : 0 < r₂) (hr3 : 0 < r₃) (hr4 : 0 < r₄) (hr5 : 0 < r₅)
    (h12 : r₁.Coprime r₂) (h13 : r₁.Coprime r₃) (h14 : r₁.Coprime r₄) (h15 : r₁.Coprime r₅)
    (h23 : r₂.Coprime r₃) (h24 : r₂.Coprime r₄) (h25 : r₂.Coprime r₅)
    (h34 : r₃.Coprime r₄) (h35 : r₃.Coprime r₅) (h45 : r₄.Coprime r₅)
    (hodd1 : Odd r₁) (hodd2 : Odd r₂) :
    ¬ IsGHarmonic G ![3 * r₁, 3 * r₂, 6 * r₃, 6 * r₄, 6 * r₅] := by
  let r : Fin 5 → ℕ := ![r₁, r₂, r₃, r₄, r₅]
  have hr_pos : ∀ i, 0 < r i := fun i ↦ by fin_cases i <;> assumption
  have hr_cop : Pairwise fun i j ↦ (r i).Coprime (r j) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    all_goals first | exact absurd rfl hij | assumption | exact Nat.Coprime.symm ‹_›
  exact not_isGHarmonic_ms46_pattern G hr_pos hr_cop hodd1 hodd2

/-- Concrete instance `(r₁, r₂, r₃, r₄, r₅) = (1, 3, 2, 5, 7)`: `(3, 9, 12, 30, 42)` is not
$G$-harmonic for any group `G` (including the case `3 ∣ r₂` and `2 ∣ r₃`). -/
theorem not_isGHarmonic_three_nine_twelve_thirty_fortytwo (G : Type*) [Group G] :
    ¬ IsGHarmonic G ![3, 9, 12, 30, 42] := by
  simpa using not_isGHarmonic_three_three_six_six_six G
    (r₁ := 1) (r₂ := 3) (r₃ := 2) (r₄ := 5) (r₅ := 7)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide)

/-- Concrete instance `(r₁, r₂, r₃, r₄, r₅) = (1, 5, 7, 11, 13)`: `(3, 15, 42, 66, 78)` is not
$G$-harmonic for any group `G`. -/
theorem not_isGHarmonic_three_fifteen_fortytwo_sixtysix_seventyeight (G : Type*) [Group G] :
    ¬ IsGHarmonic G ![3, 15, 42, 66, 78] := by
  simpa using not_isGHarmonic_three_three_six_six_six G
    (r₁ := 1) (r₂ := 5) (r₃ := 7) (r₄ := 11) (r₅ := 13)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide)

end MargolisSchnabelImpossibility
end Papers.arxiv_2608_15873

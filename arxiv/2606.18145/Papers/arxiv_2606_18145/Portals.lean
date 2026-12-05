module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shouzhen Gu, Lily Wang, Aleksander Kubica,
   "A polynomial-time approximation scheme for minimum-weight decoding of topological codes",
   arXiv:2606.18145, https://arxiv.org/abs/2606.18145. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_18145.Dissection

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Portals, Portal Nestedness, and `r`-Light Errors

This file formalizes the portal placement on square boundaries (`main.tex:189-191`) and
Definition 1 (`r`-light errors, `main.tex:197-200`) of Gu–Wang–Kubica (`arXiv:2606.18145`).

## Main definitions

* `PortalSpec`: a power-of-two `GridSpec` (`s₀ = 2^k₀ ≥ 4`) equipped with portal spacing exponent
  `portalExp` (`m' = 2^portalExp + 1`) and lightness bound `r`.
* `segPortalSites`, `segPortals`, `segInteriorPortals`, `squarePortals`: portal vertices and
  qubits on line segments and square boundaries.
* `IsRLight`: Definition 1 (`main.tex:197-200`), errors whose support on every line segment `T`
  lies in `P_T` and whose weight on `T^\circ` is at most `r`.

## Main results

* `card_segInteriorPortals_le`: at most `m = (3m' - 2)q` interior portals per segment.
* `segEndPortalSites_subset_interiorPortals`: the four endpoint-adjacent vertices
  `{1, 2, s - 2, s - 1}` are always interior portals.
* `squarePortals_subset_biUnion_subsquares`: hierarchical nestedness
  `P_S ⊆ ⋃_{j=1}^4 P_{S_j}`.
* `portalGap_spec`: decomposition of non-portal interior vertices into disjoint intervals
  `[a_k, b_k]` with portal caps `{a_k - 1, a_k, b_k, b_k + 1}` and length `≤ Δ - 2`.
-/

public section

namespace Papers.arxiv_2606_18145

/-- A full dissection specification with power-of-two base size `s₀ = 2^k₀` (`k₀ ≥ 2`, so `s₀ ≥ 4`),
portal spacing parameter `portalExp` (`m' = 2^portalExp + 1`), and lightness bound `r`. -/
@[ext]
structure PortalSpec extends GridSpec where
  /-- Base-square log side length (`s₀ = 2^k₀`). -/
  k₀ : ℕ
  /-- `k₀ ≥ 2` ensures `s₀ = 2^k₀ ≥ 4`. -/
  hk₀ : 2 ≤ k₀
  /-- Power-of-two side length `s₀ = 2^k₀`. -/
  hs₀_pow : s₀ = 2 ^ k₀
  /-- Portal spacing exponent `p`, giving `m' = 2^p + 1` equally spaced anchor vertices. -/
  portalExp : ℕ
  /-- Lightness bound `r` on each segment interior. -/
  r : ℕ

namespace PortalSpec

/-- Number of equally spaced portal anchors per side: `m' = 2 ^ portalExp + 1 ≥ 2`. -/
@[expose] def mPrime (P : PortalSpec) : ℕ := 2 ^ P.portalExp + 1

/-- Explicit formula `P.mPrime = 2 ^ P.portalExp + 1`. -/
theorem mPrime_eq (P : PortalSpec) : P.mPrime = 2 ^ P.portalExp + 1 := rfl

/-- `2 ≤ mPrime`. -/
theorem two_le_mPrime (P : PortalSpec) : 2 ≤ P.mPrime := by
  unfold mPrime; have := Nat.one_le_two_pow (n := P.portalExp); omega

/-- Interior portal qubit count bound per segment: `m = (3 * m' - 2) * q` (`main.tex:190`). -/
@[expose] def portalBound (P : PortalSpec) : ℕ := (3 * P.mPrime - 2) * P.q

/-- `portalBound ≥ 4`. -/
theorem four_le_portalBound (P : PortalSpec) : 4 ≤ P.portalBound := by
  unfold portalBound
  have h1 := P.two_le_mPrime
  have h2 := P.hq
  have h3 : 4 ≤ 3 * P.mPrime - 2 := by omega
  calc 4 = 4 * 1 := (mul_one 4).symm
    _ ≤ (3 * P.mPrime - 2) * P.q := Nat.mul_le_mul h3 h2

/-- `portalBound ≤ 4 * (m' - 1) * q` (`main.tex:413, 553`). -/
theorem portalBound_le_four_mul (P : PortalSpec) :
    P.portalBound ≤ 4 * (P.mPrime - 1) * P.q := by
  unfold portalBound
  have h1 := P.two_le_mPrime
  have h2 : 3 * P.mPrime - 2 ≤ 4 * (P.mPrime - 1) := by omega
  exact Nat.mul_le_mul_right P.q h2

/-- `4 ≤ sideLen i` for every level `i`. -/
theorem four_le_sideLen (P : PortalSpec) (i : ℕ) : 4 ≤ P.sideLen i := by
  have h1 := P.s₀_le_sideLen i
  rw [P.hs₀_pow] at h1
  have h2 : 4 ≤ 2 ^ P.k₀ := by
    have : 2 ^ 2 ≤ 2 ^ P.k₀ := Nat.pow_le_pow_right (by decide) P.hk₀
    simpa using this
  omega

/-- `sideLen i = 2 ^ (k₀ + i₀ - i)` for `i ≤ i₀`. -/
theorem sideLen_eq_pow (P : PortalSpec) {i : ℕ} (hi : i ≤ P.i₀) :
    P.sideLen i = 2 ^ (P.k₀ + P.i₀ - i) := by
  rw [P.toGridSpec.sideLen_eq, P.hs₀_pow, ← pow_add]
  congr 1
  omega

/-- If `2 * m' ≤ sideLen i`, then `4 * 2 ^ portalExp ≤ sideLen i` and
`2 ^ portalExp ∣ sideLen i`. -/
theorem portalStep_spec (P : PortalSpec) {i : ℕ} (hi : i ≤ P.i₀)
    (hge : 2 * P.mPrime ≤ P.sideLen i) :
    4 * 2 ^ P.portalExp ≤ P.sideLen i ∧ 2 ^ P.portalExp ∣ P.sideLen i := by
  rw [P.sideLen_eq_pow hi] at hge ⊢
  unfold mPrime at hge
  have hexp : P.portalExp + 2 ≤ P.k₀ + P.i₀ - i := by
    by_contra hlt
    push Not at hlt
    have hle : P.k₀ + P.i₀ - i ≤ P.portalExp + 1 := by omega
    have hpow : 2 ^ (P.k₀ + P.i₀ - i) ≤ 2 ^ (P.portalExp + 1) :=
      Nat.pow_le_pow_right (by decide) hle
    rw [pow_succ] at hpow
    omega
  constructor
  · calc 4 * 2 ^ P.portalExp = 2 ^ (P.portalExp + 2) := by rw [pow_add]; ring
      _ ≤ 2 ^ (P.k₀ + P.i₀ - i) := Nat.pow_le_pow_right (by decide) hexp
  · exact Nat.pow_dvd_pow 2 (by omega)

/-- Portal spacing `Δ = sideLen i / (m' - 1) = sideLen i / 2 ^ portalExp`. -/
def portalStep (P : PortalSpec) (i : ℕ) : ℕ := P.sideLen i / 2 ^ P.portalExp

/-- When `2 * m' ≤ sideLen i`, `portalStep i ≥ 4` and `portalStep i * 2^portalExp = sideLen i`. -/
theorem four_le_portalStep (P : PortalSpec) {i : ℕ} (hi : i ≤ P.i₀)
    (hge : 2 * P.mPrime ≤ P.sideLen i) :
    4 ≤ P.portalStep i ∧ P.portalStep i * 2 ^ P.portalExp = P.sideLen i := by
  obtain ⟨h4, hdvd⟩ := P.portalStep_spec hi hge
  have hmul : P.portalStep i * 2 ^ P.portalExp = P.sideLen i := Nat.div_mul_cancel hdvd
  refine ⟨?_, hmul⟩
  have hpos := Nat.two_pow_pos P.portalExp
  nlinarith

/-- Predicate for offset `t ∈ [0, sideLen i]` to be a portal offset on a level-`i` segment
(`main.tex:189`). -/
@[expose] def IsPortalOffset (P : PortalSpec) (i t : ℕ) : Prop :=
  t ≤ P.sideLen i ∧
    (P.sideLen i < 2 * P.mPrime ∨
      t ≤ 2 ∨ P.sideLen i - 2 ≤ t ∨
      ∃ k : ℕ, k ≤ 2 ^ P.portalExp ∧
        (t = k * P.portalStep i ∨ t + 1 = k * P.portalStep i ∨ t = k * P.portalStep i + 1))

instance instDecidableIsPortalOffset (P : PortalSpec) (i t : ℕ) :
    Decidable (P.IsPortalOffset i t) := by
  unfold IsPortalOffset
  infer_instance

/-- Finset of all portal offsets `t ∈ [0, sideLen i]` on a level-`i` segment. -/
def segPortalOffsets (P : PortalSpec) (i : ℕ) : Finset ℕ :=
  (Finset.range (P.sideLen i + 1)).filter (P.IsPortalOffset i)

/-- Finset of interior portal offsets `t ∈ (0, sideLen i)` on a level-`i` segment. -/
def segInteriorPortalOffsets (P : PortalSpec) (i : ℕ) : Finset ℕ :=
  (Finset.Ioo 0 (P.sideLen i)).filter (P.IsPortalOffset i)

/-- Membership in `segInteriorPortalOffsets`. -/
theorem mem_segInteriorPortalOffsets (P : PortalSpec) (i t : ℕ) :
    t ∈ P.segInteriorPortalOffsets i ↔ 0 < t ∧ t < P.sideLen i ∧ P.IsPortalOffset i t := by
  simp only [segInteriorPortalOffsets, Finset.mem_filter, Finset.mem_Ioo, and_assoc]

/-- The four endpoint-adjacent offsets `{1, 2, s - 2, s - 1}` are always interior portals. -/
theorem endPortals_mem_segInteriorPortalOffsets (P : PortalSpec) (i : ℕ) :
    1 ∈ P.segInteriorPortalOffsets i ∧
    2 ∈ P.segInteriorPortalOffsets i ∧
    P.sideLen i - 2 ∈ P.segInteriorPortalOffsets i ∧
    P.sideLen i - 1 ∈ P.segInteriorPortalOffsets i := by
  have hs4 := P.four_le_sideLen i
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [segInteriorPortalOffsets, Finset.mem_filter, Finset.mem_Ioo, IsPortalOffset] <;>
    omega

/-- The number of interior portal vertices on a level-`i` segment is at most `3 * m' - 2`
(`main.tex:190`). -/
theorem card_segInteriorPortalOffsets_le (P : PortalSpec) {i : ℕ} (hi : i ≤ P.i₀) :
    (P.segInteriorPortalOffsets i).card ≤ 3 * P.mPrime - 2 := by
  by_cases hlt : P.sideLen i < 2 * P.mPrime
  · calc (P.segInteriorPortalOffsets i).card
        ≤ (Finset.Ioo 0 (P.sideLen i)).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = P.sideLen i - 1 := by simp
      _ ≤ 3 * P.mPrime - 2 := by have := P.two_le_mPrime; omega
  · push Not at hlt
    obtain ⟨hstep4, hmul⟩ := P.four_le_portalStep hi hlt
    let ends : Finset ℕ := {1, 2, P.sideLen i - 2, P.sideLen i - 1}
    let mids : Finset ℕ :=
      (Finset.Ioo 0 (2 ^ P.portalExp)).biUnion fun k ↦
        {k * P.portalStep i - 1, k * P.portalStep i, k * P.portalStep i + 1}
    have hsub : P.segInteriorPortalOffsets i ⊆ ends ∪ mids := by
      intro t ht
      simp only [segInteriorPortalOffsets, Finset.mem_filter, Finset.mem_Ioo, IsPortalOffset] at ht
      rcases ht with ⟨⟨ht0, hts⟩, _, hcases⟩
      rw [Finset.mem_union]
      rcases hcases with hlt' | ht2 | hts2 | ⟨k, hk, htk⟩
      · omega
      · left; simp only [ends, Finset.mem_insert, Finset.mem_singleton]; omega
      · left; simp only [ends, Finset.mem_insert, Finset.mem_singleton]; omega
      · by_cases hk0 : k = 0
        · subst hk0; left
          simp only [ends, Finset.mem_insert, Finset.mem_singleton]
          rcases htk with h | h | h <;> omega
        · by_cases hkmax : k = 2 ^ P.portalExp
          · subst hkmax; left
            simp only [ends, Finset.mem_insert, Finset.mem_singleton]
            rw [mul_comm, hmul] at htk
            rcases htk with h | h | h <;> omega
          · right
            refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, ?_⟩
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rcases htk with h | h | h <;> omega
    have hends : ends.card ≤ 4 := by
      unfold ends
      calc ({1, 2, P.sideLen i - 2, P.sideLen i - 1} : Finset ℕ).card
          ≤ ({2, P.sideLen i - 2, P.sideLen i - 1} : Finset ℕ).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({P.sideLen i - 2, P.sideLen i - 1} : Finset ℕ).card + 1 + 1 := by
            gcongr; exact Finset.card_insert_le _ _
        _ ≤ ({P.sideLen i - 1} : Finset ℕ).card + 1 + 1 + 1 := by
            gcongr; exact Finset.card_insert_le _ _
        _ = 4 := by simp
    have hmids : mids.card ≤ 3 * (2 ^ P.portalExp - 1) := by
      calc mids.card
          ≤ ∑ k ∈ Finset.Ioo 0 (2 ^ P.portalExp),
              ({k * P.portalStep i - 1, k * P.portalStep i, k * P.portalStep i + 1} :
                Finset ℕ).card := Finset.card_biUnion_le
        _ ≤ ∑ _k ∈ Finset.Ioo 0 (2 ^ P.portalExp), 3 := Finset.sum_le_sum fun k _ ↦ by
            calc ({k * P.portalStep i - 1, k * P.portalStep i, k * P.portalStep i + 1} :
                  Finset ℕ).card
                ≤ ({k * P.portalStep i, k * P.portalStep i + 1} : Finset ℕ).card + 1 :=
                  Finset.card_insert_le _ _
              _ ≤ ({k * P.portalStep i + 1} : Finset ℕ).card + 1 + 1 := by
                  gcongr; exact Finset.card_insert_le _ _
              _ = 3 := by simp
        _ = 3 * (2 ^ P.portalExp - 1) := by simp [mul_comm]
    calc (P.segInteriorPortalOffsets i).card
        ≤ (ends ∪ mids).card := Finset.card_le_card hsub
      _ ≤ ends.card + mids.card := Finset.card_union_le _ _
      _ ≤ 4 + 3 * (2 ^ P.portalExp - 1) := Nat.add_le_add hends hmids
      _ = 3 * P.mPrime - 2 := by
          unfold mPrime
          have h1 : 1 ≤ 2 ^ P.portalExp := Nat.one_le_two_pow
          omega

/-- Hierarchical nestedness of portal offsets on the left half-segment (`main.tex:191`). -/
theorem portalOffset_nested_left (P : PortalSpec) {i t : ℕ} (hi : i < P.i₀)
    (ht : P.IsPortalOffset i t) (hleft : t ≤ P.sideLen (i + 1)) :
    P.IsPortalOffset (i + 1) t := by
  have hs2 := P.sideLen_eq_two_mul_succ hi
  refine ⟨hleft, ?_⟩
  by_cases hsmall : P.sideLen (i + 1) < 2 * P.mPrime
  · exact Or.inl hsmall
  · push Not at hsmall
    have hbig : 2 * P.mPrime ≤ P.sideLen i := by omega
    obtain ⟨_, hmul⟩ := P.four_le_portalStep (Nat.le_of_lt hi) hbig
    obtain ⟨hstep_pos, hmul'⟩ := P.four_le_portalStep hi hsmall
    have hstep2 : P.portalStep i = 2 * P.portalStep (i + 1) := by
      have hpow := Nat.two_pow_pos P.portalExp
      have : P.portalStep i * 2 ^ P.portalExp = (2 * P.portalStep (i + 1)) * 2 ^ P.portalExp := by
        rw [hmul, hs2, mul_assoc, hmul']
      exact Nat.eq_of_mul_eq_mul_right hpow this
    rcases ht.2 with hlt | ht2 | hts2 | ⟨k, hk, htk⟩
    · omega
    · exact Or.inr (Or.inl ht2)
    · right; right; left; omega
    · by_cases hkmid : 2 * k ≤ 2 ^ P.portalExp
      · right; right; right
        refine ⟨2 * k, hkmid, ?_⟩
        rw [hstep2] at htk
        rcases htk with h | h | h
        · left; linarith
        · right; left; linarith
        · right; right; linarith
      · have hge : 2 ^ P.portalExp + 1 ≤ 2 * k := by omega
        have hk_step : k * P.portalStep i ≥ P.sideLen (i + 1) + P.portalStep (i + 1) := by
          rw [hstep2, ← hmul']
          calc k * (2 * P.portalStep (i + 1)) = (2 * k) * P.portalStep (i + 1) := by ring
            _ ≥ (2 ^ P.portalExp + 1) * P.portalStep (i + 1) := Nat.mul_le_mul_right _ hge
            _ = P.portalStep (i + 1) * 2 ^ P.portalExp + P.portalStep (i + 1) := by ring
        rcases htk with h | h | h <;> omega

/-- Hierarchical nestedness of portal offsets on the right half-segment (`main.tex:191`). -/
theorem portalOffset_nested_right (P : PortalSpec) {i t : ℕ} (hi : i < P.i₀)
    (ht : P.IsPortalOffset i t) (hright : P.sideLen (i + 1) ≤ t) :
    P.IsPortalOffset (i + 1) (t - P.sideLen (i + 1)) := by
  have hs2 := P.sideLen_eq_two_mul_succ hi
  refine ⟨by have := ht.1; omega, ?_⟩
  by_cases hsmall : P.sideLen (i + 1) < 2 * P.mPrime
  · exact Or.inl hsmall
  · push Not at hsmall
    have hbig : 2 * P.mPrime ≤ P.sideLen i := by omega
    obtain ⟨_, hmul⟩ := P.four_le_portalStep (Nat.le_of_lt hi) hbig
    obtain ⟨hstep_pos, hmul'⟩ := P.four_le_portalStep hi hsmall
    have hstep2 : P.portalStep i = 2 * P.portalStep (i + 1) := by
      have hpow := Nat.two_pow_pos P.portalExp
      have : P.portalStep i * 2 ^ P.portalExp = (2 * P.portalStep (i + 1)) * 2 ^ P.portalExp := by
        rw [hmul, hs2, mul_assoc, hmul']
      exact Nat.eq_of_mul_eq_mul_right hpow this
    rcases ht.2 with hlt | ht2 | hts2 | ⟨k, hk, htk⟩
    · omega
    · have hs4 := P.four_le_sideLen (i + 1); omega
    · right; right; left; omega
    · by_cases hkge : 2 ^ P.portalExp ≤ 2 * k
      · right; right; right
        refine ⟨2 * k - 2 ^ P.portalExp, by omega, ?_⟩
        have hshift : (2 * k - 2 ^ P.portalExp) * P.portalStep (i + 1) + P.sideLen (i + 1) =
            k * P.portalStep i := by
          rw [hstep2, ← hmul']
          zify [hkge]
          ring
        rcases htk with h | h | h
        · left; omega
        · right; left; omega
        · right; right; omega
      · have hle : 2 * k + 1 ≤ 2 ^ P.portalExp := by omega
        have hk_step : k * P.portalStep i + P.portalStep (i + 1) ≤ P.sideLen (i + 1) := by
          rw [hstep2, ← hmul']
          calc k * (2 * P.portalStep (i + 1)) + P.portalStep (i + 1)
              = (2 * k + 1) * P.portalStep (i + 1) := by ring
            _ ≤ 2 ^ P.portalExp * P.portalStep (i + 1) := Nat.mul_le_mul_right _ hle
            _ = P.portalStep (i + 1) * 2 ^ P.portalExp := mul_comm _ _
        rcases htk with h | h | h <;> omega

/-- Portal sites on a level-`i` segment `T`. -/
def segPortalSites (P : PortalSpec) (sh : Shift P.toGridSpec) {i : ℕ} (T : Segment P.toGridSpec i) :
    Finset (Site P.L) :=
  (P.segPortalOffsets i).image (segPoint sh T)

/-- Membership in `segPortalSites`. -/
theorem mem_segPortalSites (P : PortalSpec) (sh : Shift P.toGridSpec) {i : ℕ}
    (T : Segment P.toGridSpec i) {v : Site P.L} :
    v ∈ P.segPortalSites sh T ↔ ∃ t ≤ P.sideLen i, P.IsPortalOffset i t ∧ segPoint sh T t = v := by
  simp only [segPortalSites, segPortalOffsets, Finset.mem_image, Finset.mem_filter,
    Finset.mem_range, Nat.lt_succ_iff, and_assoc]

/-- Portal qubits `P_T` on a level-`i` segment `T`. -/
def segPortals (P : PortalSpec) (sh : Shift P.toGridSpec) {i : ℕ} (T : Segment P.toGridSpec i) :
    Finset (Qubit P.L P.q) :=
  siteQubits P.q (P.segPortalSites sh T)

/-- Membership in `segPortals`. -/
@[simp]
theorem mem_segPortals (P : PortalSpec) (sh : Shift P.toGridSpec) {i : ℕ}
    (T : Segment P.toGridSpec i) {q : Qubit P.L P.q} :
    q ∈ P.segPortals sh T ↔ q.1 ∈ P.segPortalSites sh T := by
  unfold segPortals; exact mem_siteQubits

/-- Interior portal sites on a level-`i` segment `T`. -/
def segInteriorPortalSites (P : PortalSpec) (sh : Shift P.toGridSpec) {i : ℕ}
    (T : Segment P.toGridSpec i) : Finset (Site P.L) :=
  (P.segInteriorPortalOffsets i).image (segPoint sh T)

/-- Membership in `segInteriorPortalSites`. -/
theorem mem_segInteriorPortalSites (P : PortalSpec) (sh : Shift P.toGridSpec) {i : ℕ}
    (T : Segment P.toGridSpec i) {v : Site P.L} :
    v ∈ P.segInteriorPortalSites sh T ↔
      ∃ t ∈ P.segInteriorPortalOffsets i, segPoint sh T t = v := by
  simp [segInteriorPortalSites]

/-- Interior portal qubits on a level-`i` segment `T`. -/
def segInteriorPortals (P : PortalSpec) (sh : Shift P.toGridSpec) {i : ℕ}
    (T : Segment P.toGridSpec i) : Finset (Qubit P.L P.q) :=
  siteQubits P.q (P.segInteriorPortalSites sh T)

/-- Membership in `segInteriorPortals`. -/
@[simp]
theorem mem_segInteriorPortals (P : PortalSpec) (sh : Shift P.toGridSpec) {i : ℕ}
    (T : Segment P.toGridSpec i) {q : Qubit P.L P.q} :
    q ∈ P.segInteriorPortals sh T ↔ q.1 ∈ P.segInteriorPortalSites sh T := by
  unfold segInteriorPortals; exact mem_siteQubits

/-- The endpoint-adjacent sites `{1, 2, s - 2, s - 1}` are always interior portal sites. -/
theorem segEndPortalSites_subset_interiorPortals (P : PortalSpec) (sh : Shift P.toGridSpec)
    {i : ℕ} (T : Segment P.toGridSpec i) :
    segEndPortalSites sh T ⊆ P.segInteriorPortalSites sh T := by
  obtain ⟨h1, h2, h3, h4⟩ := P.endPortals_mem_segInteriorPortalOffsets i
  intro v hv
  rw [mem_segEndPortalSites] at hv
  simp only [segInteriorPortalSites, Finset.mem_image]
  rcases hv with rfl | rfl | rfl | rfl
  · exact ⟨1, h1, rfl⟩
  · exact ⟨2, h2, rfl⟩
  · exact ⟨P.sideLen i - 2, h3, rfl⟩
  · exact ⟨P.sideLen i - 1, h4, rfl⟩

/-- The number of interior portals on any level-`i` segment `T` is at most `m = (3m' - 2)q`
(`main.tex:190`). -/
theorem card_segInteriorPortals_le (P : PortalSpec) (sh : Shift P.toGridSpec)
    {i : ℕ} (hi : i ≤ P.i₀) (T : Segment P.toGridSpec i) :
    (P.segInteriorPortals sh T).card ≤ P.portalBound := by
  unfold segInteriorPortals segInteriorPortalSites portalBound
  rw [card_siteQubits]
  exact Nat.mul_le_mul_right P.q
    (Finset.card_image_le.trans (P.card_segInteriorPortalOffsets_le hi))

/-- Portal sites `P_S` of a level-`i` square `S` (`∅` at level `0`, union of its four sides'
portals at level `i ≥ 1`). -/
@[expose] def squarePortalSites (P : PortalSpec) (sh : Shift P.toGridSpec) {i : ℕ}
    (S : Square P.toGridSpec i) : Finset (Site P.L) :=
  if i = 0 then ∅
  else Finset.univ.biUnion fun k : Fin 4 ↦ P.segPortalSites sh (squareSides S k)

/-- At level `0`, `squarePortalSites` is empty. -/
@[simp]
theorem squarePortalSites_zero (P : PortalSpec) (sh : Shift P.toGridSpec)
    (S : Square P.toGridSpec 0) : P.squarePortalSites sh S = ∅ := by simp [squarePortalSites]

/-- For `i ≠ 0`, `squarePortalSites` is the union over the four sides of `S`. -/
theorem squarePortalSites_of_ne_zero (P : PortalSpec) (sh : Shift P.toGridSpec) {i : ℕ}
    (hi : i ≠ 0) (S : Square P.toGridSpec i) :
    P.squarePortalSites sh S =
      Finset.univ.biUnion fun k : Fin 4 ↦ P.segPortalSites sh (squareSides S k) := by
  simp [squarePortalSites, hi]

/-- Portal qubits `P_S` of a level-`i` square `S`. -/
@[expose] def squarePortals (P : PortalSpec) (sh : Shift P.toGridSpec) {i : ℕ}
    (S : Square P.toGridSpec i) : Finset (Qubit P.L P.q) :=
  siteQubits P.q (P.squarePortalSites sh S)

/-- Qubit characterization of `squarePortals`. -/
theorem squarePortals_eq_siteQubits (P : PortalSpec) (sh : Shift P.toGridSpec) {i : ℕ}
    (S : Square P.toGridSpec i) :
    P.squarePortals sh S = siteQubits P.q (P.squarePortalSites sh S) := rfl

/-- `segPortalSites sh T ⊆ segSites sh T`. -/
theorem segPortalSites_subset_segSites (P : PortalSpec) (sh : Shift P.toGridSpec)
    {i : ℕ} (T : Segment P.toGridSpec i) :
    P.segPortalSites sh T ⊆ segSites sh T := by
  intro v hv
  simp only [segPortalSites, segPortalOffsets, Finset.mem_image, Finset.mem_filter,
    Finset.mem_range] at hv
  obtain ⟨t, ⟨ht, _⟩, rfl⟩ := hv
  exact (mem_segSites sh T).mpr ⟨t, by omega, rfl⟩

/-- `segInteriorPortalSites sh T ⊆ segPortalSites sh T`. -/
theorem segInteriorPortalSites_subset_segPortalSites (P : PortalSpec) (sh : Shift P.toGridSpec)
    {i : ℕ} (T : Segment P.toGridSpec i) :
    P.segInteriorPortalSites sh T ⊆ P.segPortalSites sh T := by
  refine Finset.image_subset_image fun t ht ↦ ?_
  simp only [segInteriorPortalOffsets, segPortalOffsets, Finset.mem_filter, Finset.mem_Ioo,
    Finset.mem_range] at ht ⊢
  exact ⟨by omega, ht.2⟩

/-- `squarePortalSites sh S ⊆ squareBoundary sh S`. -/
theorem squarePortalSites_subset_boundary (P : PortalSpec) (sh : Shift P.toGridSpec)
    {i : ℕ} (S : Square P.toGridSpec i) :
    P.squarePortalSites sh S ⊆ squareBoundary sh S := by
  intro v hv
  rw [mem_squareBoundary]
  unfold squarePortalSites at hv
  split_ifs at hv with hi0
  · simp at hv
  · rw [Finset.mem_biUnion] at hv
    obtain ⟨k, _, hk⟩ := hv
    exact ⟨hi0, k, P.segPortalSites_subset_segSites sh (squareSides S k) hk⟩

/-- **Portal Nestedness (`main.tex:191`)**: for any square `S` of level `i < i₀`, every portal of
`S` is a portal of one of its four level-`(i + 1)` subsquares (`P_S ⊆ ⋃_{j=1}^4 P_{S_j}`). -/
theorem squarePortals_subset_biUnion_subsquares (P : PortalSpec) (sh : Shift P.toGridSpec)
    {i : ℕ} (hi : i < P.i₀) (S : Square P.toGridSpec i) :
    P.squarePortals sh S ⊆
      Finset.univ.biUnion fun j : Fin 4 ↦ P.squarePortals sh (subsquares S j) := by
  intro ⟨v, b⟩ hv
  unfold squarePortals at hv
  rw [mem_siteQubits] at hv
  rw [Finset.mem_biUnion]
  by_cases hi0 : i = 0
  · simp [squarePortalSites, hi0] at hv
  · simp only [squarePortalSites, hi0, ↓reduceIte, Finset.mem_biUnion, Finset.mem_univ,
      true_and, segPortalSites, Finset.mem_image, segPortalOffsets, Finset.mem_filter,
      Finset.mem_range] at hv
    obtain ⟨side, t, ⟨ht_rng, ht_port⟩, rfl⟩ := hv
    have hs2 := P.sideLen_eq_two_mul_succ hi
    have hsucc_ne : i + 1 ≠ 0 := Nat.succ_ne_zero i
    have hmod_add : ∀ (x : Fin (2 ^ i)),
        (2 * x.val + 1 + 1) % 2 ^ (i + 1) = 2 * ((x.val + 1) % 2 ^ i) := by
      intro x
      have hx := x.isLt
      by_cases hlast : x.val + 1 = 2 ^ i
      · have h1 : 2 * x.val + 1 + 1 = 2 ^ (i + 1) := by rw [pow_succ]; omega
        rw [h1, hlast, Nat.mod_self, Nat.mod_self, mul_zero]
      · have hlt1 : x.val + 1 < 2 ^ i := by omega
        have hlt2 : 2 * x.val + 1 + 1 < 2 ^ (i + 1) := by rw [pow_succ]; omega
        rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]; ring
    have hpick : ∀ (j : Fin 4) (side' : Fin 4) (t' : ℕ),
        P.IsPortalOffset (i + 1) t' →
        segPoint sh (squareSides (subsquares S j) side') t' =
          segPoint sh (squareSides S side) t →
        ∃ j ∈ (Finset.univ : Finset (Fin 4)),
          (segPoint sh (squareSides S side) t, b) ∈
            P.squarePortals sh (subsquares S j) := by
      intro j side' t' ht' heq
      refine ⟨j, Finset.mem_univ j, ?_⟩
      simp only [squarePortals, mem_siteQubits, squarePortalSites, hsucc_ne, ↓reduceIte,
        Finset.mem_biUnion, Finset.mem_univ, true_and, segPortalSites, Finset.mem_image,
        segPortalOffsets, Finset.mem_filter, Finset.mem_range]
      exact ⟨side', t', ⟨by have := ht'.1; omega, ht'⟩, heq⟩
    by_cases hleft : t ≤ P.sideLen (i + 1)
    · have ht' := P.portalOffset_nested_left hi ht_port hleft
      fin_cases side
      · refine hpick 0 0 t ht' ?_
        simp only [Fin.reduceFinMk, squareSides_zero, subsquares_zero, segPoint_horiz, hs2]
        congr 2 <;> ring
      · refine hpick 2 1 t ht' ?_
        simp only [Fin.reduceFinMk, squareSides_one, subsquares_two, segPoint_horiz, hs2, hmod_add]
        congr 2 <;> ring
      · refine hpick 0 2 t ht' ?_
        simp only [Fin.reduceFinMk, squareSides_two, subsquares_zero, segPoint_vert, hs2]
        congr 2 <;> ring
      · refine hpick 1 3 t ht' ?_
        simp only [Fin.reduceFinMk, squareSides_three, subsquares_one, segPoint_vert, hs2, hmod_add]
        congr 2 <;> ring
    · have hright : P.sideLen (i + 1) ≤ t := by omega
      have ht' := P.portalOffset_nested_right hi ht_port hright
      have hmul_eq : ∀ u : ℕ, (2 * u + 1) * P.sideLen (i + 1) =
          u * (2 * P.sideLen (i + 1)) + P.sideLen (i + 1) := fun u ↦ by ring
      fin_cases side
      · refine hpick 1 0 (t - P.sideLen (i + 1)) ht' ?_
        simp only [Fin.reduceFinMk, squareSides_zero, subsquares_one, segPoint_horiz, hs2]
        congr 2
        · have := hmul_eq S.ux.val; omega
        · ring
      · refine hpick 3 1 (t - P.sideLen (i + 1)) ht' ?_
        simp only [Fin.reduceFinMk, squareSides_one, subsquares_three, segPoint_horiz, hs2,
          hmod_add]
        congr 2
        · have := hmul_eq S.ux.val; omega
        · ring
      · refine hpick 2 2 (t - P.sideLen (i + 1)) ht' ?_
        simp only [Fin.reduceFinMk, squareSides_two, subsquares_two, segPoint_vert, hs2]
        congr 2
        · ring
        · have := hmul_eq S.uy.val; omega
      · refine hpick 3 3 (t - P.sideLen (i + 1)) ht' ?_
        simp only [Fin.reduceFinMk, squareSides_three, subsquares_three, segPoint_vert, hs2,
          hmod_add]
        congr 2
        · ring
        · have := hmul_eq S.uy.val; omega

/-- Left endpoint `a_k` of the `k`-th portal gap interval `T_k = [a_k, b_k]` on a level-`i`
segment when `2 * m' ≤ sideLen i`. -/
@[expose] def gapLeft (P : PortalSpec) (i k : ℕ) : ℕ :=
  if k = 0 then 2 else k * P.portalStep i + 1

/-- Left endpoint for `k = 0`. -/
@[simp]
theorem gapLeft_zero (P : PortalSpec) (i : ℕ) : P.gapLeft i 0 = 2 := by simp [gapLeft]

/-- Left endpoint for `k ≠ 0`. -/
theorem gapLeft_of_ne_zero (P : PortalSpec) (i : ℕ) {k : ℕ} (hk : k ≠ 0) :
    P.gapLeft i k = k * P.portalStep i + 1 := by simp [gapLeft, hk]

/-- Right endpoint `b_k` of the `k`-th portal gap interval `T_k = [a_k, b_k]` on a level-`i`
segment when `2 * m' ≤ sideLen i`. -/
@[expose] def gapRight (P : PortalSpec) (i k : ℕ) : ℕ :=
  if k + 1 = 2 ^ P.portalExp then P.sideLen i - 2 else (k + 1) * P.portalStep i - 1

/-- Right endpoint for the last gap `k + 1 = 2 ^ portalExp`. -/
theorem gapRight_of_last (P : PortalSpec) (i : ℕ) {k : ℕ} (hk : k + 1 = 2 ^ P.portalExp) :
    P.gapRight i k = P.sideLen i - 2 := by simp [gapRight, hk]

/-- Right endpoint for non-final gaps `k + 1 ≠ 2 ^ portalExp`. -/
theorem gapRight_of_ne_last (P : PortalSpec) (i : ℕ) {k : ℕ} (hk : k + 1 ≠ 2 ^ P.portalExp) :
    P.gapRight i k = (k + 1) * P.portalStep i - 1 := by simp [gapRight, hk]

/-- Structural properties of portal gap intervals `[a_k, b_k]` when `2 * m' ≤ sideLen i`:
1. Each `k < 2^portalExp` satisfies `2 ≤ a_k`, `b_k ≤ s - 2`, `b_k - a_k ≤ Δ - 2`.
2. Distinct intervals are separated by at least `2` (`b_{k₁} + 2 ≤ a_{k₂}` for `k₁ < k₂`).
3. Every non-portal interior offset `t ∈ (0, s)` lies strictly inside `(a_k, b_k)` for
   `k = t / Δ < 2^portalExp`.
4. All four cap offsets `a_k - 1, a_k, b_k, b_k + 1` are interior portals. -/
theorem portalGap_spec (P : PortalSpec) {i : ℕ} (hi : i ≤ P.i₀)
    (hge : 2 * P.mPrime ≤ P.sideLen i) :
    (∀ k < 2 ^ P.portalExp,
      2 ≤ P.gapLeft i k ∧ P.gapRight i k ≤ P.sideLen i - 2 ∧
      P.gapRight i k - P.gapLeft i k ≤ P.portalStep i - 2) ∧
    (∀ k₁ k₂, k₁ < k₂ → k₂ < 2 ^ P.portalExp → P.gapRight i k₁ + 2 ≤ P.gapLeft i k₂) ∧
    (∀ t, 0 < t → t < P.sideLen i → ¬ P.IsPortalOffset i t →
      let k := t / P.portalStep i
      k < 2 ^ P.portalExp ∧ P.gapLeft i k < t ∧ t < P.gapRight i k) ∧
    (∀ k < 2 ^ P.portalExp,
      P.gapLeft i k - 1 ∈ P.segInteriorPortalOffsets i ∧
      P.gapLeft i k ∈ P.segInteriorPortalOffsets i ∧
      P.gapRight i k ∈ P.segInteriorPortalOffsets i ∧
      P.gapRight i k + 1 ∈ P.segInteriorPortalOffsets i) := by
  obtain ⟨hstep4, hmul⟩ := P.four_le_portalStep hi hge
  have hs4 := P.four_le_sideLen i
  have hstep_pos : 0 < P.portalStep i := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k hk
    unfold gapLeft gapRight
    split_ifs with h1 h2 h2
    · subst h1
      have hseq : P.sideLen i = P.portalStep i := by rw [← hmul, ← h2]; ring
      omega
    · subst h1
      have h2p : 2 ≤ 2 ^ P.portalExp := by omega
      have h2step : 2 * P.portalStep i ≤ P.sideLen i := by
        rw [← hmul, mul_comm (P.portalStep i)]
        exact Nat.mul_le_mul_right _ h2p
      have h1step : (0 + 1) * P.portalStep i = P.portalStep i := by ring
      omega
    · have hk_pos : 1 ≤ k * P.portalStep i := by
        have : 1 ≤ k := by omega
        nlinarith
      have hseq : k * P.portalStep i + P.portalStep i = P.sideLen i := by
        calc k * P.portalStep i + P.portalStep i
            = (k + 1) * P.portalStep i := by ring
          _ = P.portalStep i * 2 ^ P.portalExp := by rw [h2, mul_comm]
          _ = P.sideLen i := hmul
      omega
    · have hk_pos : 1 ≤ k * P.portalStep i := by
        have : 1 ≤ k := by omega
        nlinarith
      have hlt : (k + 1) * P.portalStep i < P.sideLen i := by
        rw [← hmul, mul_comm (P.portalStep i)]
        exact Nat.mul_lt_mul_of_pos_right (by omega) hstep_pos
      have hsub : (k + 1) * P.portalStep i = k * P.portalStep i + P.portalStep i := by ring
      omega
  · intro k₁ k₂ h12 hk₂
    unfold gapLeft gapRight
    have hk₁_ne : k₁ + 1 ≠ 2 ^ P.portalExp := by omega
    have hk₂_ne : k₂ ≠ 0 := by omega
    simp only [hk₁_ne, hk₂_ne, ↓reduceIte]
    have hle : (k₁ + 1) * P.portalStep i ≤ k₂ * P.portalStep i :=
      Nat.mul_le_mul_right _ (by omega)
    have hpos : 1 ≤ (k₁ + 1) * P.portalStep i := by nlinarith
    omega
  · intro t ht0 hts hnot
    dsimp only
    generalize hkdef : t / P.portalStep i = k
    have hk_lt : k < 2 ^ P.portalExp := by
      rw [← hkdef, Nat.div_lt_iff_lt_mul hstep_pos, mul_comm, hmul]
      exact hts
    have hdiv_le : k * P.portalStep i ≤ t := by
      rw [← hkdef, mul_comm]; exact Nat.mul_div_le t (P.portalStep i)
    have hlt_succ : t < (k + 1) * P.portalStep i := by
      have := Nat.lt_mul_div_succ t hstep_pos
      rw [hkdef] at this
      simpa [mul_comm, add_mul] using this
    have hnot_cases : ¬ (t ≤ 2) ∧ ¬ (P.sideLen i - 2 ≤ t) ∧
        ∀ m ≤ 2 ^ P.portalExp, t ≠ m * P.portalStep i ∧ t + 1 ≠ m * P.portalStep i ∧
          t ≠ m * P.portalStep i + 1 := by
      refine ⟨fun h ↦ hnot ⟨by omega, Or.inr (Or.inl h)⟩,
        fun h ↦ hnot ⟨by omega, Or.inr (Or.inr (Or.inl h))⟩,
        fun m hm ↦ ⟨fun h ↦ hnot ⟨by omega, Or.inr (Or.inr (Or.inr ⟨m, hm, Or.inl h⟩))⟩,
          fun h ↦ hnot ⟨by omega, Or.inr (Or.inr (Or.inr ⟨m, hm, Or.inr (Or.inl h)⟩))⟩,
          fun h ↦ hnot ⟨by omega, Or.inr (Or.inr (Or.inr ⟨m, hm, Or.inr (Or.inr h)⟩))⟩⟩⟩
    obtain ⟨hn2, hns2, hnm⟩ := hnot_cases
    have hk_ne := hnm k (by omega)
    have hk1_ne := hnm (k + 1) (by omega)
    refine ⟨hk_lt, ?_, ?_⟩
    · unfold gapLeft
      split_ifs with hk0
      · omega
      · omega
    · unfold gapRight
      split_ifs with hklast
      · omega
      · omega
  · intro k hk
    have hends := P.endPortals_mem_segInteriorPortalOffsets i
    have hleft_mem : P.gapLeft i k - 1 ∈ P.segInteriorPortalOffsets i ∧
        P.gapLeft i k ∈ P.segInteriorPortalOffsets i := by
      unfold gapLeft
      split_ifs with hk0
      · exact ⟨hends.1, hends.2.1⟩
      · have hpos : 4 ≤ k * P.portalStep i := by
          have : 1 ≤ k := by omega
          nlinarith
        have hlt : k * P.portalStep i + 1 < P.sideLen i := by
          have hle1 : (k + 1) * P.portalStep i ≤ P.sideLen i := by
            rw [← hmul, mul_comm (P.portalStep i)]
            exact Nat.mul_le_mul_right _ (by omega)
          have hsub1 : (k + 1) * P.portalStep i = k * P.portalStep i + P.portalStep i := by ring
          omega
        refine ⟨?_, ?_⟩
        · simp only [segInteriorPortalOffsets, Finset.mem_filter, Finset.mem_Ioo, IsPortalOffset,
            Nat.add_sub_cancel]
          exact ⟨⟨by omega, by omega⟩, by omega,
            Or.inr (Or.inr (Or.inr ⟨k, by omega, Or.inl rfl⟩))⟩
        · simp only [segInteriorPortalOffsets, Finset.mem_filter, Finset.mem_Ioo, IsPortalOffset]
          exact ⟨⟨by omega, hlt⟩, by omega,
            Or.inr (Or.inr (Or.inr ⟨k, by omega, Or.inr (Or.inr rfl)⟩))⟩
    have hright_mem : P.gapRight i k ∈ P.segInteriorPortalOffsets i ∧
        P.gapRight i k + 1 ∈ P.segInteriorPortalOffsets i := by
      unfold gapRight
      split_ifs with hklast
      · have : P.sideLen i - 2 + 1 = P.sideLen i - 1 := by omega
        rw [this]; exact ⟨hends.2.2.1, hends.2.2.2⟩
      · have hpos : 4 ≤ (k + 1) * P.portalStep i := by nlinarith
        have hlt : (k + 1) * P.portalStep i < P.sideLen i := by
          rw [← hmul, mul_comm (P.portalStep i)]
          exact Nat.mul_lt_mul_of_pos_right (by omega) hstep_pos
        refine ⟨?_, ?_⟩
        · simp only [segInteriorPortalOffsets, Finset.mem_filter, Finset.mem_Ioo, IsPortalOffset]
          exact ⟨⟨by omega, by omega⟩, by omega,
            Or.inr (Or.inr (Or.inr ⟨k + 1, by omega, Or.inr (Or.inl (by omega))⟩))⟩
        · simp only [segInteriorPortalOffsets, Finset.mem_filter, Finset.mem_Ioo, IsPortalOffset,
            Nat.sub_add_cancel (by omega : 1 ≤ (k + 1) * P.portalStep i)]
          exact ⟨⟨by omega, hlt⟩, by omega,
            Or.inr (Or.inr (Or.inr ⟨k + 1, by omega, Or.inl rfl⟩))⟩
    exact ⟨hleft_mem.1, hleft_mem.2, hright_mem.1, hright_mem.2⟩

/-- **Definition 1 (`main.tex:197-200`)**: an error `e` is `r`-light with respect to `P` and shift
`sh` if for every level `1 ≤ i ≤ i₀` and every level-`i` segment `T`:
1. `errorSupport e ∩ siteQubits q (segSites sh T) ⊆ segPortals sh T`, and
2. `(errorSupport e ∩ siteQubits q (segInterior sh T)).card ≤ P.r`. -/
@[expose] def IsRLight (P : PortalSpec) (sh : Shift P.toGridSpec) (e : PauliError P.L P.q) : Prop :=
  ∀ (i : ℕ), 1 ≤ i → i ≤ P.i₀ → ∀ (T : Segment P.toGridSpec i),
    errorSupport e ∩ siteQubits P.q (segSites sh T) ⊆ P.segPortals sh T ∧
    (errorSupport e ∩ siteQubits P.q (segInterior sh T)).card ≤ P.r

/-- The zero error is always `r`-light. -/
theorem isRLight_zero (P : PortalSpec) (sh : Shift P.toGridSpec) :
    P.IsRLight sh 0 := by
  intro i _ _ T
  simp

/-- Restricting an `r`-light error to any subset of qubits remains `r`-light. -/
theorem isRLight_restrict (P : PortalSpec) (sh : Shift P.toGridSpec)
    {e : PauliError P.L P.q} (he : P.IsRLight sh e) (A : Finset (Qubit P.L P.q)) :
    P.IsRLight sh (restrictError A e) := by
  intro i hi1 hi2 T
  obtain ⟨hport, hcard⟩ := he i hi1 hi2 T
  refine ⟨?_, ?_⟩
  · rw [errorSupport_restrictError]
    exact (Finset.inter_subset_inter_right Finset.inter_subset_left).trans hport
  · rw [errorSupport_restrictError]
    exact (Finset.card_le_card
      (Finset.inter_subset_inter_right Finset.inter_subset_left)).trans hcard

end PortalSpec

end Papers.arxiv_2606_18145

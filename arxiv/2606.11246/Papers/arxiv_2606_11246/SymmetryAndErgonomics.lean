module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pawel Nurowski, "Nineteen to the Dozen:
   Embedding the Neo-Riemannian Tonnetz into a Cyclic 19_3 Symmetric Configuration",
   arXiv:2606.11246 (v1), https://arxiv.org/abs/2606.11246v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_11246.TonnetzConfigs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.ENNReal.Basic

import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Affine Pitch-Class Symmetries, Harmonic Cryptography, and 19-TET Keyboard Ergonomics

This module formalizes Sections 5 and 7 (including Figure 4) of Pawel Nurowski's
`arXiv:2606.11246v1` (*"Nineteen to the Dozen: Embedding the Neo-Riemannian Tonnetz into a
Cyclic $19_3$ Symmetric Configuration"*), building on `Papers.arxiv_2606_11246.TonnetzConfigs`.

## Main declarations

- `Papers.arxiv_2606_11246.affinePitchMap19`,
  `Papers.arxiv_2606_11246.affinePitchMap19_bijective`:
  affine pitch-class bijections $f_{a,b}(n) = a n + b$ on $\mathbb{Z}_{19}$ for
  $a \in (\mathbb{Z}/19\mathbb{Z})^\times$ and $b \in \mathbb{Z}_{19}$.
- `Papers.arxiv_2606_11246.tonnetz19_triad_step_span`,
  `Papers.arxiv_2606_11246.affinePitchMap19_preserves_intervals_iff`:
  every $19_3$ triad has unsigned step triple $\{5, 6, 8\}$, and $f_{a,b}$ preserves this
  acoustic interval set across all triads if and only if $a \in \{\pm 1\}$.
- `Papers.arxiv_2606_11246.transposition19Iso`:
  transposition automorphism ($a = 1$) of `tonnetz19` shifting Major and minor triads by $+b$.
- `Papers.arxiv_2606_11246.negativeHarmony19Iso`:
  Riemannian dualism / Negative Harmony involution ($a = -1$) of `tonnetz19` exchanging Major
  triads $M^{19}_r$ and minor triads $m^{19}_{-r + b - 11}$.
- `Papers.arxiv_2606_11246.tonnetz19ShadowIso`,
  `Papers.arxiv_2606_11246.harmonicCryptography19_shadow_iso`:
  harmonic cryptography ($a = 2$) mapping `tonnetz19` triads onto the blocks of
  `cyclicLevi19 {0, 12, 3}` while scaling $\{5, 6, 8\}$ to $\{3, 7, 9\}$.
- `Papers.arxiv_2606_11246.keyboard19Centroid`,
  `Papers.arxiv_2606_11246.keyboard19Centroid_injective`:
  2D millimeter centroid coordinates of the 19-TET split-key keyboard layout from Figure 4.
- `Papers.arxiv_2606_11246.handSpanLimit`, `Papers.arxiv_2606_11246.ergoPenalty`,
  `Papers.arxiv_2606_11246.chordMaxSpan`, `Papers.arxiv_2606_11246.voiceLeadingMoveCost`,
  `Papers.arxiv_2606_11246.biomechanicalCost`:
  the total biomechanical cost function $E_{\text{total}}(\pi)$ over $\mathbb{R}_{\ge 0}^\infty$.
- `Papers.arxiv_2606_11246.exists_optimal_keyboard_perm`,
  `Papers.arxiv_2606_11246.biomechanicalCost_lt_top_iff`,
  `Papers.arxiv_2606_11246.preserved_edge_voice_leading_single_term`,
  `Papers.arxiv_2606_11246.keyboard19_sequential_exceeds_handSpan`:
  existence of a global minimizer over $S_{19}$, anatomical playability equivalence
  ($E_{\text{total}}(\pi) < \infty \iff d \le 165\text{ mm}$), single-term simplification on
  two-common-tone edges, and separation between the unplayable sequential layout and an
  ergonomic permutation on the 24 repaired $D_{222}$ chords.

## Source correspondence

Corresponds to `5_solutions.tex` (`arXiv:2606.11246v1`),
Sections 5 and 7:
- Section 5.1 (`5_solutions.tex:616-622`): `affinePitchMap19`, `affinePitchMap19_bijective`,
  `tonnetz19_triad_step_span`, `affinePitchMap19_preserves_intervals_iff`,
  `transposition19Iso`, `negativeHarmony19Iso`.
- Section 5.2 (`5_solutions.tex:623-627`): `tonnetz19ShadowIso`,
  `harmonicCryptography19_shadow_iso`.
- Section 7 & Figure 4 (`5_solutions.tex:636-706`):
  `keyboard19Centroid`, `keyboard19Centroid_injective`, `handSpanLimit`, `ergoPenalty`,
  `chordMaxSpan`, `voiceLeadingMoveCost`, `biomechanicalCost`,
  `exists_optimal_keyboard_perm`, `biomechanicalCost_lt_top_iff`,
  `preserved_edge_voice_leading_single_term`, `repairedD222Vertices19`, `repairedD222Chords19`,
  `keyboard19_sequential_exceeds_handSpan`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_11246

open SimpleGraph
open scoped ENNReal NNReal

/-! ### Section 5: Affine Pitch-Class Bijections and Harmonic Cryptography -/

/-- Affine pitch-class transformation $f_{a,b}(n) = a n + b \pmod{19}$ for
$a \in (\mathbb{Z}/19\mathbb{Z})^\times$ and $b \in \mathbb{Z}_{19}$. -/
def affinePitchMap19 (a : (ZMod 19)ˣ) (b : ZMod 19) (n : ZMod 19) : ZMod 19 :=
  a.1 * n + b

/-- Every affine pitch-class transformation $f_{a,b} : \mathbb{Z}_{19} \to \mathbb{Z}_{19}$
($a \in (\mathbb{Z}/19\mathbb{Z})^\times$) is bijective. -/
theorem affinePitchMap19_bijective (a : (ZMod 19)ˣ) (b : ZMod 19) :
    Function.Bijective (affinePitchMap19 a b) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨fun y => a⁻¹.1 * (y - b), ?_, ?_⟩
  · intro n
    simp only [affinePitchMap19, add_sub_cancel_right, ← mul_assoc, ← Units.val_mul,
      inv_mul_cancel, Units.val_one, one_mul]
  · intro y
    simp only [affinePitchMap19, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      one_mul, sub_add_cancel]

private theorem mem_blockDiffSet19_iff (S : Finset (ZMod 19)) (d : ℕ) :
    d ∈ blockDiffSet19 S ↔
      ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ unsignedMod19 (p - q) = d := by
  rw [blockDiffSet19_def]
  simp [Finset.mem_offDiag, Prod.exists, and_assoc]

private theorem blockDiffSet19_image_add (S : Finset (ZMod 19)) (b : ZMod 19) :
    blockDiffSet19 (S.image (fun z => z + b)) = blockDiffSet19 S := by
  ext d
  simp only [mem_blockDiffSet19_iff, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, _, ⟨q, hq, rfl⟩, hpq, rfl⟩
    refine ⟨p, hp, q, hq, fun h => hpq (by rw [h]), ?_⟩
    simp
  · rintro ⟨p, hp, q, hq, hpq, rfl⟩
    refine ⟨p + b, ⟨p, hp, rfl⟩, q + b, ⟨q, hq, rfl⟩, fun h => hpq (add_right_cancel h), ?_⟩
    simp

private theorem blockDiffSet19_base_major :
    blockDiffSet19 ({0, 6, 11} : Finset (ZMod 19)) = {5, 6, 8} := by
  ext d
  rw [mem_blockDiffSet19_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨p, hp | hp | hp, q, hq | hq | hq, hpq, rfl⟩ <;> subst hp <;> subst hq
    all_goals first | exact absurd rfl hpq | decide
  · rintro (rfl | rfl | rfl)
    · exact ⟨11, Or.inr (Or.inr rfl), 6, Or.inr (Or.inl rfl), by decide, by decide⟩
    · exact ⟨6, Or.inr (Or.inl rfl), 0, Or.inl rfl, by decide, by decide⟩
    · exact ⟨11, Or.inr (Or.inr rfl), 0, Or.inl rfl, by decide, by decide⟩

private theorem blockDiffSet19_base_minor :
    blockDiffSet19 ({0, 5, 11} : Finset (ZMod 19)) = {5, 6, 8} := by
  ext d
  rw [mem_blockDiffSet19_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨p, hp | hp | hp, q, hq | hq | hq, hpq, rfl⟩ <;> subst hp <;> subst hq
    all_goals first | exact absurd rfl hpq | decide
  · rintro (rfl | rfl | rfl)
    · exact ⟨5, Or.inr (Or.inl rfl), 0, Or.inl rfl, by decide, by decide⟩
    · exact ⟨11, Or.inr (Or.inr rfl), 5, Or.inr (Or.inl rfl), by decide, by decide⟩
    · exact ⟨11, Or.inr (Or.inr rfl), 0, Or.inl rfl, by decide, by decide⟩

private theorem majorTriad19_eq_image_add (r : ZMod 19) :
    majorTriad19 r = ({0, 6, 11} : Finset (ZMod 19)).image (fun z => z + r) := by
  ext z
  simp only [majorTriad19_def, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image]
  constructor
  · rintro (hz | hz | hz)
    · exact ⟨0, Or.inl rfl, by rw [hz, zero_add]⟩
    · exact ⟨6, Or.inr (Or.inl rfl), by rw [hz, add_comm]⟩
    · exact ⟨11, Or.inr (Or.inr rfl), by rw [hz, add_comm]⟩
  · rintro ⟨w, hw | hw | hw, hwr⟩
    · exact Or.inl (by rw [← hwr, hw, zero_add])
    · exact Or.inr (Or.inl (by rw [← hwr, hw, add_comm]))
    · exact Or.inr (Or.inr (by rw [← hwr, hw, add_comm]))

private theorem minorTriad19_eq_image_add (r : ZMod 19) :
    minorTriad19 r = ({0, 5, 11} : Finset (ZMod 19)).image (fun z => z + r) := by
  ext z
  simp only [minorTriad19_def, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image]
  constructor
  · rintro (hz | hz | hz)
    · exact ⟨0, Or.inl rfl, by rw [hz, zero_add]⟩
    · exact ⟨5, Or.inr (Or.inl rfl), by rw [hz, add_comm]⟩
    · exact ⟨11, Or.inr (Or.inr rfl), by rw [hz, add_comm]⟩
  · rintro ⟨w, hw | hw | hw, hwr⟩
    · exact Or.inl (by rw [← hwr, hw, zero_add])
    · exact Or.inr (Or.inl (by rw [← hwr, hw, add_comm]))
    · exact Or.inr (Or.inr (by rw [← hwr, hw, add_comm]))

/-- Every Major and minor triad of the $19_3$ configuration has unsigned interval triple
$\{5, 6, 8\} \subset \{1, \dots, 9\}$. -/
theorem tonnetz19_triad_step_span (c : ZMod 19 ⊕ ZMod 19) :
    blockDiffSet19 (triad19Pitches c) = {5, 6, 8} := by
  cases c with
  | inl r =>
    simp only [triad19Pitches_inl]
    rw [majorTriad19_eq_image_add, blockDiffSet19_image_add, blockDiffSet19_base_major]
  | inr r =>
    simp only [triad19Pitches_inr]
    rw [minorTriad19_eq_image_add, blockDiffSet19_image_add, blockDiffSet19_base_minor]

private theorem blockDiffSet19_image_affine (S : Finset (ZMod 19))
    (a : (ZMod 19)ˣ) (b : ZMod 19) :
    blockDiffSet19 (S.image (affinePitchMap19 a b)) =
      blockDiffSet19 (S.image (fun n => a.1 * n)) := by
  have himg : S.image (affinePitchMap19 a b) =
      (S.image (fun n => a.1 * n)).image (fun z => z + b) := by
    ext z
    simp only [affinePitchMap19, Finset.mem_image]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨a.1 * w, ⟨w, hw, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨w, hw, rfl⟩
  rw [himg, blockDiffSet19_image_add]

private theorem blockDiffSet19_image_neg (S : Finset (ZMod 19)) :
    blockDiffSet19 (S.image (fun n => -n)) = blockDiffSet19 S := by
  ext d
  simp only [mem_blockDiffSet19_iff, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, _, ⟨q, hq, rfl⟩, hpq, rfl⟩
    refine ⟨q, hq, p, hp, fun h => hpq (by rw [h]), ?_⟩
    have hsub : -p - -q = q - p := by ring
    rw [hsub]
  · rintro ⟨p, hp, q, hq, hpq, rfl⟩
    refine ⟨-q, ⟨q, hq, rfl⟩, -p, ⟨p, hp, rfl⟩, fun h => hpq (neg_inj.mp h).symm, ?_⟩
    have hsub : -q - -p = p - q := by ring
    rw [hsub]

private theorem unit_val_eq_one_or_eighteen :
    ∀ k : Fin 19,
      (∃ p : ZMod 19, (p = 0 ∨ p = 6 ∨ p = 11) ∧
        ∃ q : ZMod 19, (q = 0 ∨ q = 6 ∨ q = 11) ∧
          (k.val : ZMod 19) * p ≠ (k.val : ZMod 19) * q ∧
          unsignedMod19 ((k.val : ZMod 19) * p - (k.val : ZMod 19) * q) = 5) →
      (∃ p : ZMod 19, (p = 0 ∨ p = 6 ∨ p = 11) ∧
        ∃ q : ZMod 19, (q = 0 ∨ q = 6 ∨ q = 11) ∧
          (k.val : ZMod 19) * p ≠ (k.val : ZMod 19) * q ∧
          unsignedMod19 ((k.val : ZMod 19) * p - (k.val : ZMod 19) * q) = 6) →
      (∃ p : ZMod 19, (p = 0 ∨ p = 6 ∨ p = 11) ∧
        ∃ q : ZMod 19, (q = 0 ∨ q = 6 ∨ q = 11) ∧
          (k.val : ZMod 19) * p ≠ (k.val : ZMod 19) * q ∧
          unsignedMod19 ((k.val : ZMod 19) * p - (k.val : ZMod 19) * q) = 8) →
      k.val = 1 ∨ k.val = 18 := by
  decide

/-- An affine pitch-class bijection $f_{a,b}(n) = a n + b$ preserves the unsigned triad step
triple $\{5, 6, 8\}$ across all $19_3$ triads if and only if $a \in \{\pm 1\}$. -/
theorem affinePitchMap19_preserves_intervals_iff (a : (ZMod 19)ˣ) (b : ZMod 19) :
    (∀ c : ZMod 19 ⊕ ZMod 19,
      blockDiffSet19 ((triad19Pitches c).image (affinePitchMap19 a b)) = {5, 6, 8}) ↔
      a = 1 ∨ a = -1 := by
  constructor
  · intro h
    have h0 := h (Sum.inl 0)
    simp only [triad19Pitches_inl, majorTriad19_def, zero_add] at h0
    rw [blockDiffSet19_image_affine] at h0
    have h5 := (Finset.ext_iff.mp h0 5).mpr (by decide)
    have h6 := (Finset.ext_iff.mp h0 6).mpr (by decide)
    have h8 := (Finset.ext_iff.mp h0 8).mpr (by decide)
    rw [mem_blockDiffSet19_iff] at h5 h6 h8
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at h5 h6 h8
    have hcast : ((⟨a.1.val, a.1.val_lt⟩ : Fin 19).val : ZMod 19) = a.1 :=
      ZMod.natCast_zmod_val a.1
    have h5' : ∃ p : ZMod 19, (p = 0 ∨ p = 6 ∨ p = 11) ∧
        ∃ q : ZMod 19, (q = 0 ∨ q = 6 ∨ q = 11) ∧
          a.1 * p ≠ a.1 * q ∧ unsignedMod19 (a.1 * p - a.1 * q) = 5 := by
      rcases h5 with ⟨_, ⟨p, hp, rfl⟩, _, ⟨q, hq, rfl⟩, hpq, hd⟩
      exact ⟨p, hp, q, hq, hpq, hd⟩
    have h6' : ∃ p : ZMod 19, (p = 0 ∨ p = 6 ∨ p = 11) ∧
        ∃ q : ZMod 19, (q = 0 ∨ q = 6 ∨ q = 11) ∧
          a.1 * p ≠ a.1 * q ∧ unsignedMod19 (a.1 * p - a.1 * q) = 6 := by
      rcases h6 with ⟨_, ⟨p, hp, rfl⟩, _, ⟨q, hq, rfl⟩, hpq, hd⟩
      exact ⟨p, hp, q, hq, hpq, hd⟩
    have h8' : ∃ p : ZMod 19, (p = 0 ∨ p = 6 ∨ p = 11) ∧
        ∃ q : ZMod 19, (q = 0 ∨ q = 6 ∨ q = 11) ∧
          a.1 * p ≠ a.1 * q ∧ unsignedMod19 (a.1 * p - a.1 * q) = 8 := by
      rcases h8 with ⟨_, ⟨p, hp, rfl⟩, _, ⟨q, hq, rfl⟩, hpq, hd⟩
      exact ⟨p, hp, q, hq, hpq, hd⟩
    rw [← hcast] at h5' h6' h8'
    rcases unit_val_eq_one_or_eighteen ⟨a.1.val, a.1.val_lt⟩ h5' h6' h8' with h1 | h18
    · left
      apply Units.ext
      rw [← hcast, h1]
      rfl
    · right
      apply Units.ext
      rw [← hcast, h18]
      decide
  · rintro (rfl | rfl) c
    · rw [blockDiffSet19_image_affine]
      have hid : (triad19Pitches c).image (fun n : ZMod 19 => (1 : (ZMod 19)ˣ).1 * n) =
          triad19Pitches c := by
        ext z
        simp
      rw [hid, tonnetz19_triad_step_span]
    · rw [blockDiffSet19_image_affine]
      have hneg : (triad19Pitches c).image (fun n : ZMod 19 => (-1 : (ZMod 19)ˣ).1 * n) =
          (triad19Pitches c).image (fun n : ZMod 19 => -n) := by
        ext z
        simp
      rw [hneg, blockDiffSet19_image_neg, tonnetz19_triad_step_span]

/-- Transposition ($a = 1$) as a graph automorphism of `tonnetz19`, rotating Major and minor
triads rigidly by $+b \pmod{19}$. -/
def transposition19Iso (b : ZMod 19) : tonnetz19 ≃g tonnetz19 where
  toFun
    | Sum.inl r => Sum.inl (r + b)
    | Sum.inr r => Sum.inr (r + b)
  invFun
    | Sum.inl r => Sum.inl (r - b)
    | Sum.inr r => Sum.inr (r - b)
  left_inv u := by cases u <;> simp
  right_inv u := by cases u <;> simp
  map_rel_iff' {u v} := by
    cases u with
    | inl r =>
      cases v with
      | inl r' => simp [tonnetz19_adj]
      | inr r' =>
        simp only [Equiv.coe_fn_mk, tonnetz19_adj, tonnetz19Adj_inl_inr]
        constructor
        · rintro (h | h | h)
          · exact Or.inl (add_right_cancel h)
          · exact Or.inr (Or.inl (add_right_cancel (by linear_combination h)))
          · exact Or.inr (Or.inr (add_right_cancel (by linear_combination h)))
        · rintro (rfl | rfl | rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inl (by ring))
          · exact Or.inr (Or.inr (by ring))
    | inr r =>
      cases v with
      | inl r' =>
        simp only [Equiv.coe_fn_mk, tonnetz19_adj, tonnetz19Adj_inr_inl]
        constructor
        · rintro (h | h | h)
          · exact Or.inl (add_right_cancel h)
          · exact Or.inr (Or.inl (add_right_cancel (by linear_combination h)))
          · exact Or.inr (Or.inr (add_right_cancel (by linear_combination h)))
        · rintro (rfl | rfl | rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inl (by ring))
          · exact Or.inr (Or.inr (by ring))
      | inr r' => simp [tonnetz19_adj]

/-- `transposition19Iso b` acts on pitch-class triads via `affinePitchMap19 1 b`. -/
theorem transposition19Iso_triad19Pitches (b : ZMod 19) (c : ZMod 19 ⊕ ZMod 19) :
    triad19Pitches (transposition19Iso b c) =
      (triad19Pitches c).image (affinePitchMap19 1 b) := by
  cases c with
  | inl r =>
    ext z
    simp only [transposition19Iso, RelIso.coe_fn_mk, Equiv.coe_fn_mk, triad19Pitches_inl,
      majorTriad19_def, affinePitchMap19, Units.val_one, one_mul, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_image]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨r, Or.inl rfl, rfl⟩
      · exact ⟨r + 6, Or.inr (Or.inl rfl), by ring⟩
      · exact ⟨r + 11, Or.inr (Or.inr rfl), by ring⟩
    · rintro ⟨w, rfl | rfl | rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (by ring))
      · exact Or.inr (Or.inr (by ring))
  | inr r =>
    ext z
    simp only [transposition19Iso, RelIso.coe_fn_mk, Equiv.coe_fn_mk, triad19Pitches_inr,
      minorTriad19_def, affinePitchMap19, Units.val_one, one_mul, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_image]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨r, Or.inl rfl, rfl⟩
      · exact ⟨r + 5, Or.inr (Or.inl rfl), by ring⟩
      · exact ⟨r + 11, Or.inr (Or.inr rfl), by ring⟩
    · rintro ⟨w, rfl | rfl | rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (by ring))
      · exact Or.inr (Or.inr (by ring))

/-- Under pitch-class inversion $n \mapsto -n + b$, Major triad $M^{19}_r$ maps identically
to minor triad $m^{19}_{-r + b - 11}$. -/
theorem triad19Pitches_inl_image_neg_add (r b : ZMod 19) :
    (triad19Pitches (Sum.inl r)).image (fun n => -n + b) =
      triad19Pitches (Sum.inr (-r + b - 11)) := by
  ext z
  simp only [triad19Pitches_inl, triad19Pitches_inr, majorTriad19_def, minorTriad19_def,
    Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨w, rfl | rfl | rfl, rfl⟩
    · exact Or.inr (Or.inr (by ring))
    · exact Or.inr (Or.inl (by ring))
    · exact Or.inl (by ring)
  · rintro (rfl | rfl | rfl)
    · exact ⟨r + 11, Or.inr (Or.inr rfl), by ring⟩
    · exact ⟨r + 6, Or.inr (Or.inl rfl), by ring⟩
    · exact ⟨r, Or.inl rfl, by ring⟩

/-- Under pitch-class inversion $n \mapsto -n + b$, minor triad $m^{19}_r$ maps identically
to Major triad $M^{19}_{-r + b - 11}$. -/
theorem triad19Pitches_inr_image_neg_add (r b : ZMod 19) :
    (triad19Pitches (Sum.inr r)).image (fun n => -n + b) =
      triad19Pitches (Sum.inl (-r + b - 11)) := by
  ext z
  simp only [triad19Pitches_inr, triad19Pitches_inl, majorTriad19_def, minorTriad19_def,
    Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨w, rfl | rfl | rfl, rfl⟩
    · exact Or.inr (Or.inr (by ring))
    · exact Or.inr (Or.inl (by ring))
    · exact Or.inl (by ring)
  · rintro (rfl | rfl | rfl)
    · exact ⟨r + 11, Or.inr (Or.inr rfl), by ring⟩
    · exact ⟨r + 5, Or.inr (Or.inl rfl), by ring⟩
    · exact ⟨r, Or.inl rfl, by ring⟩

/-- Riemannian dualism / Negative Harmony ($a = -1$) as an involutive graph automorphism of
`tonnetz19`, exchanging Major triads $M^{19}_r$ and minor triads $m^{19}_{-r + b - 11}$. -/
def negativeHarmony19Iso (b : ZMod 19) : tonnetz19 ≃g tonnetz19 where
  toFun
    | Sum.inl r => Sum.inr (-r + b - 11)
    | Sum.inr r => Sum.inl (-r + b - 11)
  invFun
    | Sum.inl r => Sum.inr (-r + b - 11)
    | Sum.inr r => Sum.inl (-r + b - 11)
  left_inv u := by
    cases u with
    | inl r => simp only [Sum.inl.injEq]; ring
    | inr r => simp only [Sum.inr.injEq]; ring
  right_inv u := by
    cases u with
    | inl r => simp only [Sum.inl.injEq]; ring
    | inr r => simp only [Sum.inr.injEq]; ring
  map_rel_iff' {u v} := by
    cases u with
    | inl r =>
      cases v with
      | inl r' => simp [tonnetz19_adj]
      | inr r' =>
        simp only [Equiv.coe_fn_mk, tonnetz19_adj, tonnetz19Adj_inr_inl, tonnetz19Adj_inl_inr]
        constructor
        · rintro (h | h | h)
          · exact Or.inl (by linear_combination -h)
          · have h13 : (13 : ZMod 19) = -6 := by decide
            rw [h13] at h
            exact Or.inr (Or.inl (by linear_combination -h))
          · have h5 : (5 : ZMod 19) = -14 := by decide
            rw [h5] at h
            exact Or.inr (Or.inr (by linear_combination -h))
        · rintro (rfl | rfl | rfl)
          · exact Or.inl rfl
          · right; left
            have h13 : (13 : ZMod 19) = -6 := by decide
            rw [h13]; ring
          · right; right
            have h5 : (5 : ZMod 19) = -14 := by decide
            rw [h5]; ring
    | inr r =>
      cases v with
      | inl r' =>
        simp only [Equiv.coe_fn_mk, tonnetz19_adj, tonnetz19Adj_inl_inr, tonnetz19Adj_inr_inl]
        constructor
        · rintro (h | h | h)
          · exact Or.inl (by linear_combination -h)
          · have h6 : (6 : ZMod 19) = -13 := by decide
            rw [h6] at h
            exact Or.inr (Or.inl (by linear_combination -h))
          · have h14 : (14 : ZMod 19) = -5 := by decide
            rw [h14] at h
            exact Or.inr (Or.inr (by linear_combination -h))
        · rintro (rfl | rfl | rfl)
          · exact Or.inl rfl
          · right; left
            have h6 : (6 : ZMod 19) = -13 := by decide
            rw [h6]; ring
          · right; right
            have h14 : (14 : ZMod 19) = -5 := by decide
            rw [h14]; ring
      | inr r' => simp [tonnetz19_adj]

/-- `negativeHarmony19Iso b` acts on pitch-class triads via `affinePitchMap19 (-1) b`. -/
theorem negativeHarmony19Iso_triad19Pitches (b : ZMod 19) (c : ZMod 19 ⊕ ZMod 19) :
    triad19Pitches (negativeHarmony19Iso b c) =
      (triad19Pitches c).image (affinePitchMap19 (-1) b) := by
  have hfn : affinePitchMap19 (-1) b = fun n : ZMod 19 => -n + b := by
    funext n
    simp [affinePitchMap19]
  rw [hfn]
  cases c with
  | inl r => exact (triad19Pitches_inl_image_neg_add r b).symm
  | inr r => exact (triad19Pitches_inr_image_neg_add r b).symm

/-- Explicit graph isomorphism from `tonnetz19` onto the shadow cyclic $19_3$ configuration
`cyclicLevi19 {0, 12, 3}` induced by affine scaling by $-2 \pmod{19}$. -/
def tonnetz19ShadowIso (b : ZMod 19) : tonnetz19 ≃g cyclicLevi19 {0, 12, 3} where
  toFun
    | Sum.inl r => Sum.inl (-2 * r + b)
    | Sum.inr r => Sum.inr (-2 * r + b + 12)
  invFun
    | Sum.inl r => Sum.inl (9 * (r - b))
    | Sum.inr r => Sum.inr (9 * (r - b - 12))
  left_inv u := by
    have h18 : (-18 : ZMod 19) = 1 := by decide
    cases u with
    | inl r =>
      simp only [Sum.inl.injEq]
      calc 9 * (-2 * r + b - b) = (-18) * r := by ring
        _ = 1 * r := by rw [h18]
        _ = r := one_mul r
    | inr r =>
      simp only [Sum.inr.injEq]
      calc 9 * (-2 * r + b + 12 - b - 12) = (-18) * r := by ring
        _ = 1 * r := by rw [h18]
        _ = r := one_mul r
  right_inv u := by
    have h18 : (-18 : ZMod 19) = 1 := by decide
    cases u with
    | inl r =>
      simp only [Sum.inl.injEq]
      calc -2 * (9 * (r - b)) + b = (-18) * (r - b) + b := by ring
        _ = 1 * (r - b) + b := by rw [h18]
        _ = r := by ring
    | inr r =>
      simp only [Sum.inr.injEq]
      calc -2 * (9 * (r - b - 12)) + b + 12 = (-18) * (r - b - 12) + b + 12 := by ring
        _ = 1 * (r - b - 12) + b + 12 := by rw [h18]
        _ = r := by ring
  map_rel_iff' {u v} := by
    have h18 : (-18 : ZMod 19) = 1 := by decide
    cases u with
    | inl r =>
      cases v with
      | inl r' => simp [tonnetz19_adj]
      | inr r' =>
        simp only [Equiv.coe_fn_mk, tonnetz19_adj, tonnetz19Adj_inl_inr, cyclicLevi19_adj_inl_inr,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (h | h | h)
          · right; left
            have hd : -2 * (r' - r) = -12 := by linear_combination h
            have hd' : r' - r = 6 := by
              calc r' - r = 1 * (r' - r) := (one_mul _).symm
                _ = (-18) * (r' - r) := by rw [h18]
                _ = 9 * (-2 * (r' - r)) := by ring
                _ = 9 * (-12) := by rw [hd]
                _ = 6 := by decide
            exact sub_eq_iff_eq_add'.mp hd'
          · left
            have hd : -2 * (r' - r) = 0 := by linear_combination h
            have hd' : r' - r = 0 := by
              calc r' - r = 1 * (r' - r) := (one_mul _).symm
                _ = (-18) * (r' - r) := by rw [h18]
                _ = 9 * (-2 * (r' - r)) := by ring
                _ = 0 := by rw [hd]; ring
            exact sub_eq_zero.mp hd'
          · right; right
            have hd : -2 * (r' - r) = -9 := by linear_combination h
            have hd' : r' - r = 14 := by
              calc r' - r = 1 * (r' - r) := (one_mul _).symm
                _ = (-18) * (r' - r) := by rw [h18]
                _ = 9 * (-2 * (r' - r)) := by ring
                _ = 9 * (-9) := by rw [hd]
                _ = 14 := by decide
            exact sub_eq_iff_eq_add'.mp hd'
        · rintro (rfl | rfl | rfl)
          · right; left; ring
          · left
            have h12 : (-12 : ZMod 19) + 12 = 0 := by decide
            calc -2 * (r + 6) + b + 12 - (-2 * r + b) = (-12) + 12 := by ring
              _ = 0 := h12
          · right; right
            have h16 : (-28 : ZMod 19) + 12 = 3 := by decide
            calc -2 * (r + 14) + b + 12 - (-2 * r + b) = (-28) + 12 := by ring
              _ = 3 := h16
    | inr r =>
      cases v with
      | inl r' =>
        simp only [Equiv.coe_fn_mk, tonnetz19_adj, tonnetz19Adj_inr_inl, cyclicLevi19_adj_inr_inl,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (h | h | h)
          · right; left
            have hd : -2 * (r - r') = -12 := by linear_combination h
            have hd' : r - r' = 6 := by
              calc r - r' = 1 * (r - r') := (one_mul _).symm
                _ = (-18) * (r - r') := by rw [h18]
                _ = 9 * (-2 * (r - r')) := by ring
                _ = 9 * (-12) := by rw [hd]
                _ = 6 := by decide
            have h13 : (6 : ZMod 19) = -13 := by decide
            rw [h13] at hd'
            linear_combination -hd'
          · left
            have hd : -2 * (r - r') = 0 := by linear_combination h
            have hd' : r - r' = 0 := by
              calc r - r' = 1 * (r - r') := (one_mul _).symm
                _ = (-18) * (r - r') := by rw [h18]
                _ = 9 * (-2 * (r - r')) := by ring
                _ = 0 := by rw [hd]; ring
            exact (sub_eq_zero.mp hd').symm
          · right; right
            have hd : -2 * (r - r') = -9 := by linear_combination h
            have hd' : r - r' = 14 := by
              calc r - r' = 1 * (r - r') := (one_mul _).symm
                _ = (-18) * (r - r') := by rw [h18]
                _ = 9 * (-2 * (r - r')) := by ring
                _ = 9 * (-9) := by rw [hd]
                _ = 14 := by decide
            have h5 : (14 : ZMod 19) = -5 := by decide
            rw [h5] at hd'
            linear_combination -hd'
        · rintro (rfl | rfl | rfl)
          · right; left; ring
          · left
            have h12 : (26 : ZMod 19) + 12 = 0 := by decide
            calc -2 * r + b + 12 - (-2 * (r + 13) + b) = (26 : ZMod 19) + 12 := by ring
              _ = 0 := h12
          · right; right
            have h16 : (10 : ZMod 19) + 12 = 3 := by decide
            calc -2 * r + b + 12 - (-2 * (r + 5) + b) = (10 : ZMod 19) + 12 := by ring
              _ = 3 := h16
      | inr r' => simp [tonnetz19_adj]

private theorem blockDiffSet19_double_major :
    blockDiffSet19 (({0, 6, 11} : Finset (ZMod 19)).image (fun n : ZMod 19 => 2 * n)) =
      {3, 7, 9} := by
  ext d
  rw [mem_blockDiffSet19_iff]
  simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨_, ⟨p, hp | hp | hp, rfl⟩, _, ⟨q, hq | hq | hq, rfl⟩, hpq, rfl⟩ <;>
      subst hp <;> subst hq
    all_goals first | exact absurd rfl hpq | decide
  · rintro (rfl | rfl | rfl)
    · exact ⟨2 * 11, ⟨11, Or.inr (Or.inr rfl), rfl⟩, 2 * 0, ⟨0, Or.inl rfl, rfl⟩,
        by decide, by decide⟩
    · exact ⟨2 * 6, ⟨6, Or.inr (Or.inl rfl), rfl⟩, 2 * 0, ⟨0, Or.inl rfl, rfl⟩,
        by decide, by decide⟩
    · exact ⟨2 * 11, ⟨11, Or.inr (Or.inr rfl), rfl⟩, 2 * 6, ⟨6, Or.inr (Or.inl rfl), rfl⟩,
        by decide, by decide⟩

private theorem blockDiffSet19_double_minor :
    blockDiffSet19 (({0, 5, 11} : Finset (ZMod 19)).image (fun n : ZMod 19 => 2 * n)) =
      {3, 7, 9} := by
  ext d
  rw [mem_blockDiffSet19_iff]
  simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨_, ⟨p, hp | hp | hp, rfl⟩, _, ⟨q, hq | hq | hq, rfl⟩, hpq, rfl⟩ <;>
      subst hp <;> subst hq
    all_goals first | exact absurd rfl hpq | decide
  · rintro (rfl | rfl | rfl)
    · exact ⟨2 * 11, ⟨11, Or.inr (Or.inr rfl), rfl⟩, 2 * 0, ⟨0, Or.inl rfl, rfl⟩,
        by decide, by decide⟩
    · exact ⟨2 * 11, ⟨11, Or.inr (Or.inr rfl), rfl⟩, 2 * 5, ⟨5, Or.inr (Or.inl rfl), rfl⟩,
        by decide, by decide⟩
    · exact ⟨2 * 5, ⟨5, Or.inr (Or.inl rfl), rfl⟩, 2 * 0, ⟨0, Or.inl rfl, rfl⟩,
        by decide, by decide⟩

/-- Harmonic cryptography ($a = 2$): `affinePitchMap19 2 b` maps every Major and minor triad of
`tonnetz19` onto a translate/reflection of the base block $\{0, 12, 3\}$, induces a graph
isomorphism `tonnetz19 ≃g cyclicLevi19 {0, 12, 3}`, and scales the unsigned step triple
$\{5, 6, 8\}$ to $\{3, 7, 9\}$. -/
theorem harmonicCryptography19_shadow_iso (b : ZMod 19) :
    let a : (ZMod 19)ˣ := Units.mkOfMulEqOne 2 10 (by decide)
    Nonempty (tonnetz19 ≃g cyclicLevi19 {0, 12, 3}) ∧
      (∀ r : ZMod 19,
        (triad19Pitches (Sum.inl r)).image (affinePitchMap19 a b) =
          ({0, 12, 3} : Finset (ZMod 19)).image (fun x => x + (2 * r + b))) ∧
      (∀ r : ZMod 19,
        (triad19Pitches (Sum.inr r)).image (affinePitchMap19 a b) =
          ({0, 12, 3} : Finset (ZMod 19)).image (fun x => (2 * r + b + 3) - x)) ∧
      (∀ c : ZMod 19 ⊕ ZMod 19,
        blockDiffSet19 ((triad19Pitches c).image (affinePitchMap19 a b)) = {3, 7, 9}) := by
  dsimp only
  refine ⟨⟨tonnetz19ShadowIso b⟩, ?_, ?_, ?_⟩
  · intro r
    ext z
    simp only [triad19Pitches_inl, majorTriad19_def, affinePitchMap19, Units.val_mkOfMulEqOne,
      Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    have h22 : (22 : ZMod 19) = 3 := by decide
    constructor
    · rintro ⟨w, hw | hw | hw, hwr⟩
      · exact ⟨0, Or.inl rfl, by rw [← hwr, hw]; ring⟩
      · exact ⟨12, Or.inr (Or.inl rfl), by rw [← hwr, hw]; ring⟩
      · refine ⟨3, Or.inr (Or.inr rfl), ?_⟩
        rw [← hwr, hw]
        calc 3 + (2 * r + b) = 2 * r + b + 3 := by ring
          _ = 2 * r + b + 22 := by rw [h22]
          _ = 2 * (r + 11) + b := by ring
    · rintro ⟨w, hw | hw | hw, hwr⟩
      · exact ⟨r, Or.inl rfl, by rw [← hwr, hw]; ring⟩
      · exact ⟨r + 6, Or.inr (Or.inl rfl), by rw [← hwr, hw]; ring⟩
      · refine ⟨r + 11, Or.inr (Or.inr rfl), ?_⟩
        rw [← hwr, hw]
        calc 2 * (r + 11) + b = 2 * r + b + 22 := by ring
          _ = 2 * r + b + 3 := by rw [h22]
          _ = 3 + (2 * r + b) := by ring
  · intro r
    ext z
    simp only [triad19Pitches_inr, minorTriad19_def, affinePitchMap19, Units.val_mkOfMulEqOne,
      Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    have h22 : (22 : ZMod 19) = 3 := by decide
    have h10 : (10 : ZMod 19) = -9 := by decide
    constructor
    · rintro ⟨w, hw | hw | hw, hwr⟩
      · exact ⟨3, Or.inr (Or.inr rfl), by rw [← hwr, hw]; ring⟩
      · refine ⟨12, Or.inr (Or.inl rfl), ?_⟩
        rw [← hwr, hw]
        calc 2 * r + b + 3 - 12 = 2 * r + b + (-9) := by ring
          _ = 2 * r + b + 10 := by rw [h10]
          _ = 2 * (r + 5) + b := by ring
      · refine ⟨0, Or.inl rfl, ?_⟩
        rw [← hwr, hw]
        calc 2 * r + b + 3 - 0 = 2 * r + b + 3 := by ring
          _ = 2 * r + b + 22 := by rw [h22]
          _ = 2 * (r + 11) + b := by ring
    · rintro ⟨w, hw | hw | hw, hwr⟩
      · refine ⟨r + 11, Or.inr (Or.inr rfl), ?_⟩
        rw [← hwr, hw]
        calc 2 * (r + 11) + b = 2 * r + b + 22 := by ring
          _ = 2 * r + b + 3 := by rw [h22]
          _ = 2 * r + b + 3 - 0 := by ring
      · refine ⟨r + 5, Or.inr (Or.inl rfl), ?_⟩
        rw [← hwr, hw]
        calc 2 * (r + 5) + b = 2 * r + b + 10 := by ring
          _ = 2 * r + b + (-9) := by rw [h10]
          _ = 2 * r + b + 3 - 12 := by ring
      · exact ⟨r, Or.inl rfl, by rw [← hwr, hw]; ring⟩
  · intro c
    rw [blockDiffSet19_image_affine]
    cases c with
    | inl r =>
      simp only [triad19Pitches_inl, Units.val_mkOfMulEqOne]
      rw [majorTriad19_eq_image_add]
      have himg : (({0, 6, 11} : Finset (ZMod 19)).image (fun z => z + r)).image
          (fun n => (2 : ZMod 19) * n) =
          (({0, 6, 11} : Finset (ZMod 19)).image (fun n => (2 : ZMod 19) * n)).image
            (fun z => z + 2 * r) := by
        ext z
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
          exact ⟨2 * w, ⟨w, hw, rfl⟩, by ring⟩
        · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
          exact ⟨w + r, ⟨w, hw, rfl⟩, by ring⟩
      rw [himg, blockDiffSet19_image_add, blockDiffSet19_double_major]
    | inr r =>
      simp only [triad19Pitches_inr, Units.val_mkOfMulEqOne]
      rw [minorTriad19_eq_image_add]
      have himg : (({0, 5, 11} : Finset (ZMod 19)).image (fun z => z + r)).image
          (fun n => (2 : ZMod 19) * n) =
          (({0, 5, 11} : Finset (ZMod 19)).image (fun n => (2 : ZMod 19) * n)).image
            (fun z => z + 2 * r) := by
        ext z
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
          exact ⟨2 * w, ⟨w, hw, rfl⟩, by ring⟩
        · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
          exact ⟨w + r, ⟨w, hw, rfl⟩, by ring⟩
      rw [himg, blockDiffSet19_image_add, blockDiffSet19_double_minor]

/-! ### Section 7 & Figure 4: 19-TET Keyboard Layout and Biomechanical Cost Function -/

/-- Exact integer horizontal coordinate (in units of $1/70\text{ mm}$, i.e., $165/7\text{ mm}$
scaled by $70$) of key $k : \mathrm{Fin}\,19$ on the split-key keyboard (`fig:keyboard`). -/
def keyboard19CoordXInt : Fin 19 → ℤ
  | ⟨0, _⟩       => 1320
  | ⟨1, _⟩       => 2475
  | ⟨2, _⟩       => 2475
  | ⟨3, _⟩       => 4620
  | ⟨4, _⟩       => 5775
  | ⟨5, _⟩       => 5775
  | ⟨6, _⟩       => 7920
  | ⟨7, _⟩       => 9075
  | ⟨8, _⟩       => 11220
  | ⟨9, _⟩       => 12375
  | ⟨10, _⟩      => 12375
  | ⟨11, _⟩      => 14520
  | ⟨12, _⟩      => 15675
  | ⟨13, _⟩      => 15675
  | ⟨14, _⟩      => 17820
  | ⟨15, _⟩      => 18975
  | ⟨16, _⟩      => 18975
  | ⟨17, _⟩      => 21120
  | ⟨18, _⟩      => 22275
  | ⟨_ + 19, h⟩  => absurd h (by omega)

/-- Exact integer vertical depth coordinate (in units of $1/70\text{ mm}$, i.e., $165/7\text{ mm}$
scaled by $70$) of key $k : \mathrm{Fin}\,19$ on the split-key keyboard (`fig:keyboard`). -/
def keyboard19CoordYInt : Fin 19 → ℤ
  | ⟨0, _⟩       => 4785
  | ⟨1, _⟩       => 6600
  | ⟨2, _⟩       => 9900
  | ⟨3, _⟩       => 4785
  | ⟨4, _⟩       => 6600
  | ⟨5, _⟩       => 9900
  | ⟨6, _⟩       => 4785
  | ⟨7, _⟩       => 8250
  | ⟨8, _⟩       => 4785
  | ⟨9, _⟩       => 6600
  | ⟨10, _⟩      => 9900
  | ⟨11, _⟩      => 4785
  | ⟨12, _⟩      => 6600
  | ⟨13, _⟩      => 9900
  | ⟨14, _⟩      => 4785
  | ⟨15, _⟩      => 6600
  | ⟨16, _⟩      => 9900
  | ⟨17, _⟩      => 4785
  | ⟨18, _⟩      => 8250
  | ⟨_ + 19, h⟩  => absurd h (by omega)

/-- Real-valued horizontal centroid coordinate (in millimeters) of key $i : \mathrm{Fin}\,19$. -/
noncomputable def keyboard19CoordX (i : Fin 19) : ℝ :=
  (keyboard19CoordXInt i : ℝ) / 70

/-- Real-valued vertical centroid coordinate (in millimeters) of key $i : \mathrm{Fin}\,19$. -/
noncomputable def keyboard19CoordY (i : Fin 19) : ℝ :=
  (keyboard19CoordYInt i : ℝ) / 70

/-- Physical 2D centroid $\mathbf{p}_k \in \mathbb{R}^2$ (in millimeters) of key
$k \in \mathbb{Z}_{19}$ on the 19-TET split-key keyboard layout from Figure 4
(`fig:keyboard`). -/
noncomputable def keyboard19Centroid (k : ZMod 19) : EuclideanSpace ℝ (Fin 2) :=
  !₂[keyboard19CoordX ⟨k.val, k.val_lt⟩, keyboard19CoordY ⟨k.val, k.val_lt⟩]

private theorem keyboard19CoordInt_pair_injective :
    ∀ i j : Fin 19,
      keyboard19CoordXInt i = keyboard19CoordXInt j →
      keyboard19CoordYInt i = keyboard19CoordYInt j → i = j := by
  decide

/-- All $19$ physical key centroids of `keyboard19Centroid` are pairwise distinct. -/
theorem keyboard19Centroid_injective : Function.Injective keyboard19Centroid := by
  intro k₁ k₂ h
  have h0 : (keyboard19Centroid k₁).ofLp 0 = (keyboard19Centroid k₂).ofLp 0 :=
    congrFun (congrArg WithLp.ofLp h) 0
  have h1 : (keyboard19Centroid k₁).ofLp 1 = (keyboard19Centroid k₂).ofLp 1 :=
    congrFun (congrArg WithLp.ofLp h) 1
  simp only [keyboard19Centroid, keyboard19CoordX, keyboard19CoordY,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
  have hx : (keyboard19CoordXInt ⟨k₁.val, k₁.val_lt⟩ : ℝ) =
      (keyboard19CoordXInt ⟨k₂.val, k₂.val_lt⟩ : ℝ) := by
    linarith
  have hy : (keyboard19CoordYInt ⟨k₁.val, k₁.val_lt⟩ : ℝ) =
      (keyboard19CoordYInt ⟨k₂.val, k₂.val_lt⟩ : ℝ) := by
    linarith
  have hfin : (⟨k₁.val, k₁.val_lt⟩ : Fin 19) = ⟨k₂.val, k₂.val_lt⟩ :=
    keyboard19CoordInt_pair_injective _ _ (Int.cast_injective hx) (Int.cast_injective hy)
  have hval : k₁.val = k₂.val := congrArg Fin.val hfin
  exact ZMod.val_injective 19 hval

/-- Maximum anatomical span of the human hand ($165\text{ mm}$). -/
def handSpanLimit : ℝ := 165

/-- Non-linear anatomical penalty step-function $\mathcal{P}_{\text{ergo}}(d)$: $0$ when
$d \le \text{limit}$ and $\infty$ when $d > \text{limit}$. -/
noncomputable def ergoPenalty (limit d : ℝ) : ℝ≥0∞ :=
  if d ≤ limit then 0 else ⊤

/-- Maximum penalized span $\max_{x, y \in c} (\|\mathbf{p}_{\pi(x)} - \mathbf{p}_{\pi(y)}\|_2 +
\mathcal{P}_{\text{ergo}}(\|\mathbf{p}_{\pi(x)} - \mathbf{p}_{\pi(y)}\|_2))$ of a chord
$c \subseteq \mathbb{Z}_{19}$ under keyboard bijection $\pi : \mathbb{Z}_{19} \simeq K$. -/
noncomputable def chordMaxSpan {K : Type*} (pos : K → EuclideanSpace ℝ (Fin 2))
    (π : ZMod 19 ≃ K) (c : Finset (ZMod 19)) : ℝ≥0∞ :=
  (c ×ˢ c).sup (fun p =>
    let d := dist (pos (π p.1)) (pos (π p.2))
    ENNReal.ofReal d + ergoPenalty handSpanLimit d)

/-- Dynamic voice-leading movement cost $\sum_{n_1 \in c_1 \setminus c_2,\,
n_2 \in c_2 \setminus c_1} \|\mathbf{p}_{\pi(n_1)} - \mathbf{p}_{\pi(n_2)}\|_2$ across an edge
$(c_1, c_2)$ under keyboard bijection $\pi : \mathbb{Z}_{19} \simeq K$. -/
noncomputable def voiceLeadingMoveCost {K : Type*} (pos : K → EuclideanSpace ℝ (Fin 2))
    (π : ZMod 19 ≃ K) (c₁ c₂ : Finset (ZMod 19)) : ℝ≥0∞ :=
  ∑ n₁ ∈ c₁ \ c₂, ∑ n₂ ∈ c₂ \ c₁, ENNReal.ofReal (dist (pos (π n₁)) (pos (π n₂)))

/-- Total biomechanical cost function $E_{\text{total}}(\pi)$ balancing static chord hand-span
comfort (weight $\alpha$) against dynamic voice-leading distance (weight $\beta$). -/
noncomputable def biomechanicalCost {K : Type*}
    (pos : K → EuclideanSpace ℝ (Fin 2))
    (chords : Finset (Finset (ZMod 19)))
    (edges : Finset (Finset (ZMod 19) × Finset (ZMod 19)))
    (α β : ℝ≥0) (π : ZMod 19 ≃ K) : ℝ≥0∞ :=
  (α : ℝ≥0∞) * ∑ c ∈ chords, chordMaxSpan pos π c +
    (β : ℝ≥0∞) * ∑ e ∈ edges, voiceLeadingMoveCost pos π e.1 e.2

/-- Over the finite symmetric group $S_{19}$ (`ZMod 19 ≃ K` for $|K| = 19$), there always exists
at least one global minimizer $\pi_0$ of $E_{\text{total}}(\pi)$. -/
theorem exists_optimal_keyboard_perm {K : Type*} [Fintype K]
    (hK : Fintype.card K = 19)
    (pos : K → EuclideanSpace ℝ (Fin 2))
    (chords : Finset (Finset (ZMod 19)))
    (edges : Finset (Finset (ZMod 19) × Finset (ZMod 19)))
    (α β : ℝ≥0) :
    ∃ π₀ : ZMod 19 ≃ K, ∀ π : ZMod 19 ≃ K,
      biomechanicalCost pos chords edges α β π₀ ≤
        biomechanicalCost pos chords edges α β π := by
  classical
  have hcard : Fintype.card (ZMod 19) = Fintype.card K := by
    rw [ZMod.card, hK]
  have hne : Nonempty (ZMod 19 ≃ K) := ⟨Fintype.equivOfCardEq hcard⟩
  obtain ⟨π₀, _, hmin⟩ :=
    Finset.exists_min_image Finset.univ (biomechanicalCost pos chords edges α β)
      Finset.univ_nonempty
  exact ⟨π₀, fun π => hmin π (Finset.mem_univ π)⟩

private theorem chordMaxSpan_lt_top_iff {K : Type*} (pos : K → EuclideanSpace ℝ (Fin 2))
    (π : ZMod 19 ≃ K) (c : Finset (ZMod 19)) :
    chordMaxSpan pos π c < ⊤ ↔
      ∀ x ∈ c, ∀ y ∈ c, dist (pos (π x)) (pos (π y)) ≤ handSpanLimit := by
  unfold chordMaxSpan
  rw [Finset.sup_lt_iff ENNReal.zero_lt_top]
  simp only [Finset.mem_product, and_imp, Prod.forall, ergoPenalty]
  constructor
  · intro h x hx y hy
    have hxy := h x y hx hy
    by_cases hd : dist (pos (π x)) (pos (π y)) ≤ handSpanLimit
    · exact hd
    · simp [hd] at hxy
  · intro h x y hx hy
    simp [h x hx y hy]

private theorem voiceLeadingMoveCost_lt_top {K : Type*} (pos : K → EuclideanSpace ℝ (Fin 2))
    (π : ZMod 19 ≃ K) (c₁ c₂ : Finset (ZMod 19)) :
    voiceLeadingMoveCost pos π c₁ c₂ < ⊤ := by
  unfold voiceLeadingMoveCost
  rw [ENNReal.sum_lt_top]
  intro n₁ _
  rw [ENNReal.sum_lt_top]
  intro n₂ _
  exact ENNReal.ofReal_lt_top

/-- For positive static weight $\alpha > 0$, a keyboard permutation $\pi$ achieves finite
biomechanical cost $E_{\text{total}}(\pi) < \infty$ if and only if every chord $c \in \mathcal{C}$
has all pairwise key-centroid distances within `handSpanLimit` ($165\text{ mm}$). -/
theorem biomechanicalCost_lt_top_iff {K : Type*}
    (pos : K → EuclideanSpace ℝ (Fin 2))
    (chords : Finset (Finset (ZMod 19)))
    (edges : Finset (Finset (ZMod 19) × Finset (ZMod 19)))
    {α : ℝ≥0} (hα : 0 < α) (β : ℝ≥0) (π : ZMod 19 ≃ K) :
    biomechanicalCost pos chords edges α β π < ⊤ ↔
      ∀ c ∈ chords, ∀ x ∈ c, ∀ y ∈ c,
        dist (pos (π x)) (pos (π y)) ≤ handSpanLimit := by
  unfold biomechanicalCost
  have hβ : (β : ℝ≥0∞) * ∑ e ∈ edges, voiceLeadingMoveCost pos π e.1 e.2 < ⊤ := by
    refine ENNReal.mul_lt_top ENNReal.coe_lt_top ?_
    rw [ENNReal.sum_lt_top]
    intro e _
    exact voiceLeadingMoveCost_lt_top pos π e.1 e.2
  have hα0 : (α : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr (ne_of_gt hα)
  rw [ENNReal.add_lt_top, and_iff_left hβ, ENNReal.mul_lt_top_iff]
  simp only [ENNReal.coe_lt_top, true_and, hα0, false_or]
  have hsum : (∑ c ∈ chords, chordMaxSpan pos π c < ⊤ ∨
      ∑ c ∈ chords, chordMaxSpan pos π c = 0) ↔
      ∑ c ∈ chords, chordMaxSpan pos π c < ⊤ :=
    ⟨fun h => h.elim id (fun hz => hz ▸ ENNReal.zero_lt_top), Or.inl⟩
  rw [hsum, ENNReal.sum_lt_top]
  constructor
  · intro h c hc
    exact (chordMaxSpan_lt_top_iff pos π c).mp (h c hc)
  · intro h c hc
    exact (chordMaxSpan_lt_top_iff pos π c).mpr (h c hc)

/-- For any two triads $c_1, c_2 \subset \mathbb{Z}_{19}$ sharing two common tones
($|c_1| = |c_2| = 3$, $|c_1 \cap c_2| = 2$), the voice-leading sum over
$(n_1, n_2) \in (c_1 \setminus c_2) \times (c_2 \setminus c_1)$ collapses to a single
Euclidean finger-movement distance. -/
theorem preserved_edge_voice_leading_single_term {K : Type*}
    (pos : K → EuclideanSpace ℝ (Fin 2)) (π : ZMod 19 ≃ K)
    {c₁ c₂ : Finset (ZMod 19)}
    (hc₁ : c₁.card = 3) (hc₂ : c₂.card = 3) (hinter : (c₁ ∩ c₂).card = 2) :
    ∃ n₁ n₂ : ZMod 19,
      c₁ \ c₂ = {n₁} ∧ c₂ \ c₁ = {n₂} ∧
        voiceLeadingMoveCost pos π c₁ c₂ =
          ENNReal.ofReal (dist (pos (π n₁)) (pos (π n₂))) := by
  have hcard1 : (c₁ \ c₂).card = 1 := by
    have hsum := Finset.card_sdiff_add_card_inter c₁ c₂
    omega
  have hcard2 : (c₂ \ c₁).card = 1 := by
    have hsum := Finset.card_sdiff_add_card_inter c₂ c₁
    rw [Finset.inter_comm] at hsum
    omega
  obtain ⟨n₁, hn₁⟩ := Finset.card_eq_one.mp hcard1
  obtain ⟨n₂, hn₂⟩ := Finset.card_eq_one.mp hcard2
  refine ⟨n₁, n₂, hn₁, hn₂, ?_⟩
  simp [voiceLeadingMoveCost, hn₁, hn₂]

/-- Root pitch classes of the $12$ Major triads in the canonical repaired $D_{222}$ embedding. -/
def repairedD222MajRoots19 : Finset (ZMod 19) :=
  {0, 2, 3, 5, 7, 8, 10, 11, 13, 14, 16, 18}

/-- Root pitch classes of the $12$ minor triads in the canonical repaired $D_{222}$ embedding. -/
def repairedD222MinRoots19 : Finset (ZMod 19) :=
  {0, 2, 3, 5, 6, 8, 9, 11, 13, 14, 16, 17}

/-- The $24$ active vertices in $\mathbb{Z}_{19} \oplus \mathbb{Z}_{19}$ of the canonical
Solution 1 embedding of $D_{222}$ into $19_3$ (`5_solutions.tex`, Table 1 & Figure 3):
$12$ Major triads and $12$ minor triads. -/
def repairedD222Vertices19 : Finset (ZMod 19 ⊕ ZMod 19) :=
  repairedD222MajRoots19.image Sum.inl ∪ repairedD222MinRoots19.image Sum.inr

/-- The set $\mathcal{C}$ of $24$ pitch-class triads in $\mathbb{Z}_{19}$ of the canonical
repaired $D_{222}$ Tonnetz (`repairedD222Vertices19.image triad19Pitches`). -/
def repairedD222Chords19 : Finset (Finset (ZMod 19)) :=
  repairedD222Vertices19.image triad19Pitches

private theorem triad19Pitches_injective : Function.Injective triad19Pitches := by
  intro u v huv
  cases u with
  | inl r =>
    cases v with
    | inl r' =>
      have huv' : ({r, r + 6, r + 11} : Finset (ZMod 19)) = {r', r' + 6, r' + 11} := huv
      have h0 : r ∈ ({r', r' + 6, r' + 11} : Finset (ZMod 19)) := by
        rw [← Finset.ext_iff.mp huv' r]
        simp
      have h6 : r + 6 ∈ ({r', r' + 6, r' + 11} : Finset (ZMod 19)) := by
        rw [← Finset.ext_iff.mp huv' (r + 6)]
        simp
      have h11 : r + 11 ∈ ({r', r' + 6, r' + 11} : Finset (ZMod 19)) := by
        rw [← Finset.ext_iff.mp huv' (r + 11)]
        simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at h0 h6 h11
      have heq : r = r' := by
        revert r r' h0 h6 h11
        decide
      exact congrArg Sum.inl heq
    | inr r' =>
      exfalso
      have huv' : ({r, r + 6, r + 11} : Finset (ZMod 19)) = {r', r' + 5, r' + 11} := huv
      have h0 : r ∈ ({r', r' + 5, r' + 11} : Finset (ZMod 19)) := by
        rw [← Finset.ext_iff.mp huv' r]
        simp
      have h6 : r + 6 ∈ ({r', r' + 5, r' + 11} : Finset (ZMod 19)) := by
        rw [← Finset.ext_iff.mp huv' (r + 6)]
        simp
      have h11 : r + 11 ∈ ({r', r' + 5, r' + 11} : Finset (ZMod 19)) := by
        rw [← Finset.ext_iff.mp huv' (r + 11)]
        simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at h0 h6 h11
      revert r r' h0 h6 h11
      decide
  | inr r =>
    cases v with
    | inl r' =>
      exfalso
      have huv' : ({r, r + 5, r + 11} : Finset (ZMod 19)) = {r', r' + 6, r' + 11} := huv
      have h0 : r ∈ ({r', r' + 6, r' + 11} : Finset (ZMod 19)) := by
        rw [← Finset.ext_iff.mp huv' r]
        simp
      have h5 : r + 5 ∈ ({r', r' + 6, r' + 11} : Finset (ZMod 19)) := by
        rw [← Finset.ext_iff.mp huv' (r + 5)]
        simp
      have h11 : r + 11 ∈ ({r', r' + 6, r' + 11} : Finset (ZMod 19)) := by
        rw [← Finset.ext_iff.mp huv' (r + 11)]
        simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at h0 h5 h11
      revert r r' h0 h5 h11
      decide
    | inr r' =>
      have huv' : ({r, r + 5, r + 11} : Finset (ZMod 19)) = {r', r' + 5, r' + 11} := huv
      have h0 : r ∈ ({r', r' + 5, r' + 11} : Finset (ZMod 19)) := by
        rw [← Finset.ext_iff.mp huv' r]
        simp
      have h5 : r + 5 ∈ ({r', r' + 5, r' + 11} : Finset (ZMod 19)) := by
        rw [← Finset.ext_iff.mp huv' (r + 5)]
        simp
      have h11 : r + 11 ∈ ({r', r' + 5, r' + 11} : Finset (ZMod 19)) := by
        rw [← Finset.ext_iff.mp huv' (r + 11)]
        simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at h0 h5 h11
      have heq : r = r' := by
        revert r r' h0 h5 h11
        decide
      exact congrArg Sum.inr heq

/-- The canonical repaired $D_{222}$ chord collection $\mathcal{C}$ has cardinality $24$. -/
theorem repairedD222Chords19_card : repairedD222Chords19.card = 24 := by
  have hmaj : repairedD222MajRoots19.card = 12 := by
    unfold repairedD222MajRoots19
    repeat' rw [Finset.card_insert_of_notMem (by decide)]
    rw [Finset.card_singleton]
  have hmin : repairedD222MinRoots19.card = 12 := by
    unfold repairedD222MinRoots19
    repeat' rw [Finset.card_insert_of_notMem (by decide)]
    rw [Finset.card_singleton]
  have hdisj : Disjoint (repairedD222MajRoots19.image Sum.inl)
      (repairedD222MinRoots19.image Sum.inr) := by
    rw [Finset.disjoint_left]
    simp
  have hv : repairedD222Vertices19.card = 24 := by
    unfold repairedD222Vertices19
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_image_of_injective _ Sum.inr_injective, hmaj, hmin]
  unfold repairedD222Chords19
  rw [Finset.card_image_of_injective _ triad19Pitches_injective, hv]

/-- Forward lookup table on `Fin 19` for the ergonomic key-assignment permutation. -/
def ergonomicPerm19Val : Fin 19 → Fin 19
  | ⟨0, _⟩       => 10
  | ⟨1, _⟩       => 1
  | ⟨2, _⟩       => 12
  | ⟨3, _⟩       => 4
  | ⟨4, _⟩       => 18
  | ⟨5, _⟩       => 11
  | ⟨6, _⟩       => 5
  | ⟨7, _⟩       => 14
  | ⟨8, _⟩       => 8
  | ⟨9, _⟩       => 0
  | ⟨10, _⟩      => 15
  | ⟨11, _⟩      => 7
  | ⟨12, _⟩      => 17
  | ⟨13, _⟩      => 13
  | ⟨14, _⟩      => 6
  | ⟨15, _⟩      => 2
  | ⟨16, _⟩      => 9
  | ⟨17, _⟩      => 3
  | ⟨18, _⟩      => 16
  | ⟨_ + 19, h⟩  => absurd h (by omega)

/-- Inverse lookup table on `Fin 19` for the ergonomic key-assignment permutation. -/
def ergonomicPerm19InvVal : Fin 19 → Fin 19
  | ⟨0, _⟩       => 9
  | ⟨1, _⟩       => 1
  | ⟨2, _⟩       => 15
  | ⟨3, _⟩       => 17
  | ⟨4, _⟩       => 3
  | ⟨5, _⟩       => 6
  | ⟨6, _⟩       => 14
  | ⟨7, _⟩       => 11
  | ⟨8, _⟩       => 8
  | ⟨9, _⟩       => 16
  | ⟨10, _⟩      => 0
  | ⟨11, _⟩      => 5
  | ⟨12, _⟩      => 2
  | ⟨13, _⟩      => 13
  | ⟨14, _⟩      => 7
  | ⟨15, _⟩      => 10
  | ⟨16, _⟩      => 18
  | ⟨17, _⟩      => 12
  | ⟨18, _⟩      => 4
  | ⟨_ + 19, h⟩  => absurd h (by omega)

/-- Explicit ergonomic key-assignment permutation $\pi : \mathbb{Z}_{19} \simeq \mathbb{Z}_{19}$
that keeps all $24$ repaired $D_{222}$ chords within the $165\text{ mm}$ anatomical hand span. -/
def ergonomicPerm19 : ZMod 19 ≃ ZMod 19 where
  toFun k := ((ergonomicPerm19Val ⟨k.val, k.val_lt⟩).val : ZMod 19)
  invFun k := ((ergonomicPerm19InvVal ⟨k.val, k.val_lt⟩).val : ZMod 19)
  left_inv k := by revert k; decide
  right_inv k := by revert k; decide

private theorem dist_keyboard19Centroid_sq (k₁ k₂ : ZMod 19) :
    dist (keyboard19Centroid k₁) (keyboard19Centroid k₂) ^ 2 =
      (keyboard19CoordX ⟨k₁.val, k₁.val_lt⟩ - keyboard19CoordX ⟨k₂.val, k₂.val_lt⟩) ^ 2 +
        (keyboard19CoordY ⟨k₁.val, k₁.val_lt⟩ - keyboard19CoordY ⟨k₂.val, k₂.val_lt⟩) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [keyboard19Centroid, Real.dist_eq, sq_abs]

private theorem dist_keyboard19Centroid_le_handSpan (k₁ k₂ : ZMod 19)
    (h : (keyboard19CoordXInt ⟨k₁.val, k₁.val_lt⟩ -
          keyboard19CoordXInt ⟨k₂.val, k₂.val_lt⟩) ^ 2 +
         (keyboard19CoordYInt ⟨k₁.val, k₁.val_lt⟩ -
          keyboard19CoordYInt ⟨k₂.val, k₂.val_lt⟩) ^ 2 ≤ (165 * 70 : ℤ) ^ 2) :
    dist (keyboard19Centroid k₁) (keyboard19Centroid k₂) ≤ handSpanLimit := by
  have hreal : (keyboard19CoordX ⟨k₁.val, k₁.val_lt⟩ - keyboard19CoordX ⟨k₂.val, k₂.val_lt⟩) ^ 2 +
      (keyboard19CoordY ⟨k₁.val, k₁.val_lt⟩ - keyboard19CoordY ⟨k₂.val, k₂.val_lt⟩) ^ 2 ≤
        (165 : ℝ) ^ 2 := by
    have hcast : ((keyboard19CoordXInt ⟨k₁.val, k₁.val_lt⟩ : ℝ) -
        (keyboard19CoordXInt ⟨k₂.val, k₂.val_lt⟩ : ℝ)) ^ 2 +
        ((keyboard19CoordYInt ⟨k₁.val, k₁.val_lt⟩ : ℝ) -
        (keyboard19CoordYInt ⟨k₂.val, k₂.val_lt⟩ : ℝ)) ^ 2 ≤ (165 * 70 : ℝ) ^ 2 := by
      exact_mod_cast h
    unfold keyboard19CoordX keyboard19CoordY
    linarith
  have hsq : dist (keyboard19Centroid k₁) (keyboard19Centroid k₂) ^ 2 ≤ (165 : ℝ) ^ 2 := by
    rw [dist_keyboard19Centroid_sq]
    exact hreal
  have hle : dist (keyboard19Centroid k₁) (keyboard19Centroid k₂) ≤ 165 := by
    nlinarith [dist_nonneg (x := keyboard19Centroid k₁) (y := keyboard19Centroid k₂)]
  exact hle

private theorem handSpan_lt_dist_keyboard19Centroid (k₁ k₂ : ZMod 19)
    (h : (165 * 70 : ℤ) ^ 2 <
         (keyboard19CoordXInt ⟨k₁.val, k₁.val_lt⟩ -
          keyboard19CoordXInt ⟨k₂.val, k₂.val_lt⟩) ^ 2 +
         (keyboard19CoordYInt ⟨k₁.val, k₁.val_lt⟩ -
          keyboard19CoordYInt ⟨k₂.val, k₂.val_lt⟩) ^ 2) :
    handSpanLimit < dist (keyboard19Centroid k₁) (keyboard19Centroid k₂) := by
  have hreal : (165 : ℝ) ^ 2 <
      (keyboard19CoordX ⟨k₁.val, k₁.val_lt⟩ - keyboard19CoordX ⟨k₂.val, k₂.val_lt⟩) ^ 2 +
      (keyboard19CoordY ⟨k₁.val, k₁.val_lt⟩ - keyboard19CoordY ⟨k₂.val, k₂.val_lt⟩) ^ 2 := by
    have hcast : (165 * 70 : ℝ) ^ 2 <
        ((keyboard19CoordXInt ⟨k₁.val, k₁.val_lt⟩ : ℝ) -
        (keyboard19CoordXInt ⟨k₂.val, k₂.val_lt⟩ : ℝ)) ^ 2 +
        ((keyboard19CoordYInt ⟨k₁.val, k₁.val_lt⟩ : ℝ) -
        (keyboard19CoordYInt ⟨k₂.val, k₂.val_lt⟩ : ℝ)) ^ 2 := by
      exact_mod_cast h
    unfold keyboard19CoordX keyboard19CoordY
    linarith
  have hsq : (165 : ℝ) ^ 2 < dist (keyboard19Centroid k₁) (keyboard19Centroid k₂) ^ 2 := by
    rw [dist_keyboard19Centroid_sq]
    exact hreal
  have hlt : (165 : ℝ) < dist (keyboard19Centroid k₁) (keyboard19Centroid k₂) := by
    nlinarith [dist_nonneg (x := keyboard19Centroid k₁) (y := keyboard19Centroid k₂)]
  exact hlt

private theorem ergonomicPerm19_maj_pair_int_sq_le :
    ∀ (r x y : Fin 19),
      (r.val = 0 ∨ r.val = 2 ∨ r.val = 3 ∨ r.val = 5 ∨ r.val = 7 ∨ r.val = 8 ∨
       r.val = 10 ∨ r.val = 11 ∨ r.val = 13 ∨ r.val = 14 ∨ r.val = 16 ∨ r.val = 18) →
      (x.val = r.val ∨ x.val = (r.val + 6) % 19 ∨ x.val = (r.val + 11) % 19) →
      (y.val = r.val ∨ y.val = (r.val + 6) % 19 ∨ y.val = (r.val + 11) % 19) →
      (keyboard19CoordXInt (ergonomicPerm19Val x) -
       keyboard19CoordXInt (ergonomicPerm19Val y)) ^ 2 +
      (keyboard19CoordYInt (ergonomicPerm19Val x) -
       keyboard19CoordYInt (ergonomicPerm19Val y)) ^ 2 ≤ (165 * 70 : ℤ) ^ 2 := by
  decide

private theorem ergonomicPerm19_min_pair_int_sq_le :
    ∀ (r x y : Fin 19),
      (r.val = 0 ∨ r.val = 2 ∨ r.val = 3 ∨ r.val = 5 ∨ r.val = 6 ∨ r.val = 8 ∨
       r.val = 9 ∨ r.val = 11 ∨ r.val = 13 ∨ r.val = 14 ∨ r.val = 16 ∨ r.val = 17) →
      (x.val = r.val ∨ x.val = (r.val + 5) % 19 ∨ x.val = (r.val + 11) % 19) →
      (y.val = r.val ∨ y.val = (r.val + 5) % 19 ∨ y.val = (r.val + 11) % 19) →
      (keyboard19CoordXInt (ergonomicPerm19Val x) -
       keyboard19CoordXInt (ergonomicPerm19Val y)) ^ 2 +
      (keyboard19CoordYInt (ergonomicPerm19Val x) -
       keyboard19CoordYInt (ergonomicPerm19Val y)) ^ 2 ≤ (165 * 70 : ℤ) ^ 2 := by
  decide

private theorem ergonomicPerm19_val_eq (x : ZMod 19) :
    (⟨(ergonomicPerm19 x).val, (ergonomicPerm19 x).val_lt⟩ : Fin 19) =
      ergonomicPerm19Val ⟨x.val, x.val_lt⟩ := by
  ext
  exact ZMod.val_natCast_of_lt (ergonomicPerm19Val ⟨x.val, x.val_lt⟩).isLt

private theorem zmod19_mem_maj_val_iff (r x : ZMod 19) (hx : x ∈ majorTriad19 r) :
    x.val = r.val ∨ x.val = (r.val + 6) % 19 ∨ x.val = (r.val + 11) % 19 := by
  rw [majorTriad19_def] at hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · exact Or.inl rfl
  · right; left; exact ZMod.val_add r 6
  · right; right; exact ZMod.val_add r 11

private theorem zmod19_mem_min_val_iff (r x : ZMod 19) (hx : x ∈ minorTriad19 r) :
    x.val = r.val ∨ x.val = (r.val + 5) % 19 ∨ x.val = (r.val + 11) % 19 := by
  rw [minorTriad19_def] at hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · exact Or.inl rfl
  · right; left; exact ZMod.val_add r 5
  · right; right; exact ZMod.val_add r 11

/-- On the physical split-key keyboard layout `keyboard19Centroid`, the sequential pitch-class
mapping `Equiv.refl (ZMod 19)` violates `handSpanLimit` ($165\text{ mm}$) on wide triads of
`repairedD222Chords19` (yielding $E_{\text{total}}(\mathrm{id}) = \infty$ for $\alpha > 0$),
whereas `ergonomicPerm19` achieves finite biomechanical cost $E_{\text{total}}(\pi) < \infty$. -/
theorem keyboard19_sequential_exceeds_handSpan
    (edges : Finset (Finset (ZMod 19) × Finset (ZMod 19)))
    {α : ℝ≥0} (hα : 0 < α) (β : ℝ≥0) :
    biomechanicalCost keyboard19Centroid repairedD222Chords19 edges α β
        (Equiv.refl (ZMod 19)) = ⊤ ∧
      ∃ π : ZMod 19 ≃ ZMod 19,
        biomechanicalCost keyboard19Centroid repairedD222Chords19 edges α β π < ⊤ := by
  constructor
  · by_contra hne
    have hlt : biomechanicalCost keyboard19Centroid repairedD222Chords19 edges α β
        (Equiv.refl (ZMod 19)) < ⊤ := lt_top_iff_ne_top.mpr hne
    have hspan := (biomechanicalCost_lt_top_iff keyboard19Centroid repairedD222Chords19
      edges hα β (Equiv.refl (ZMod 19))).mp hlt
    have hc0 : ({0, 6, 11} : Finset (ZMod 19)) ∈ repairedD222Chords19 := by
      refine Finset.mem_image.mpr ⟨Sum.inl 0, ?_, by simp⟩
      refine Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨0, ?_, rfl⟩))
      simp [repairedD222MajRoots19]
    have h0mem : (0 : ZMod 19) ∈ ({0, 6, 11} : Finset (ZMod 19)) := by simp
    have h11mem : (11 : ZMod 19) ∈ ({0, 6, 11} : Finset (ZMod 19)) := by simp
    have hle := hspan {0, 6, 11} hc0 0 h0mem 11 h11mem
    have hgt : handSpanLimit <
        dist (keyboard19Centroid (Equiv.refl (ZMod 19) 0))
          (keyboard19Centroid (Equiv.refl (ZMod 19) 11)) := by
      refine handSpan_lt_dist_keyboard19Centroid 0 11 ?_
      decide
    linarith
  · refine ⟨ergonomicPerm19, ?_⟩
    rw [biomechanicalCost_lt_top_iff keyboard19Centroid repairedD222Chords19 edges hα β]
    intro c hc x hx y hy
    rcases Finset.mem_image.mp hc with ⟨v, hv, rfl⟩
    rcases Finset.mem_union.mp hv with hmaj | hmin
    · rcases Finset.mem_image.mp hmaj with ⟨r, hr, rfl⟩
      refine dist_keyboard19Centroid_le_handSpan _ _ ?_
      rw [ergonomicPerm19_val_eq, ergonomicPerm19_val_eq]
      have hr' : r.val = 0 ∨ r.val = 2 ∨ r.val = 3 ∨ r.val = 5 ∨ r.val = 7 ∨ r.val = 8 ∨
          r.val = 10 ∨ r.val = 11 ∨ r.val = 13 ∨ r.val = 14 ∨ r.val = 16 ∨ r.val = 18 := by
        unfold repairedD222MajRoots19 at hr
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          decide
      exact ergonomicPerm19_maj_pair_int_sq_le ⟨r.val, r.val_lt⟩ ⟨x.val, x.val_lt⟩
        ⟨y.val, y.val_lt⟩ hr' (zmod19_mem_maj_val_iff r x hx) (zmod19_mem_maj_val_iff r y hy)
    · rcases Finset.mem_image.mp hmin with ⟨r, hr, rfl⟩
      refine dist_keyboard19Centroid_le_handSpan _ _ ?_
      rw [ergonomicPerm19_val_eq, ergonomicPerm19_val_eq]
      have hr' : r.val = 0 ∨ r.val = 2 ∨ r.val = 3 ∨ r.val = 5 ∨ r.val = 6 ∨ r.val = 8 ∨
          r.val = 9 ∨ r.val = 11 ∨ r.val = 13 ∨ r.val = 14 ∨ r.val = 16 ∨ r.val = 17 := by
        unfold repairedD222MinRoots19 at hr
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          decide
      exact ergonomicPerm19_min_pair_int_sq_le ⟨r.val, r.val_lt⟩ ⟨x.val, x.val_lt⟩
        ⟨y.val, y.val_lt⟩ hr' (zmod19_mem_min_val_iff r x hx) (zmod19_mem_min_val_iff r y hy)

end Papers.arxiv_2606_11246

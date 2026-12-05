module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ömer Eğecioğlu, Collier Gaiser, Mei Yin,
   "Pattern avoidance in permutations and their rotations", arXiv:2607.20750 (v1),
   https://arxiv.org/abs/2607.20750v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_20750.Defs
public import Papers.arxiv_2607_20750.ClassicalAvoidance
import Mathlib.Algebra.BigOperators.Fin

/-!
# Cubic Rotational 2-Chain Avoidance: The `(123 : 231)` Orbit

Complete formalization under standard Lean axioms of the cubic rotational 2-chain enumeration
`|S_n^{(2)}(123 : 231)| = n + 2 * Nat.choose n 3` (`n ≥ 2`, OEIS A116731), its full dihedral
symmetry orbit, and its strict separation from classical pair avoidance `|S_n(123, 231)|` (`n ≥ 3`),
from Section 5 of Ömer Eğecioğlu, Collier Gaiser, and Mei Yin, *Pattern avoidance in permutations
and their rotations* (`arXiv:2607.20750v1`, lines 509 and 630–677):

1. **Structural decomposition by leading entry `p 0 = ℓ`** (`n = m + 3 ≥ 3`):
   - **Case 1 (`ℓ = 0`)**: unique decreasing-tail rotation `(0, n - 1, ..., 1)` (`1` permutation).
   - **Case 2 (`ℓ = 1`)**: `0` placed at any index in `{1, ..., n - 1}` with `{2, ..., n - 1}`
     strictly decreasing (`n - 1` permutations).
   - **Case 3 (`ℓ = n - 1`)**: `consLastPerm β` for `β ∈ avoidsPairFinset (n - 1) 123 231`
     (`Nat.choose (n - 1) 2 + 1` permutations).
   - **Case 4 (`2 ≤ ℓ ≤ n - 2`, `n ≥ 4`)**: classified via the induced subpermutation `p'` on
     `{0, ..., ℓ - 1}` into Subcase 4.1 (`p' = Fin.revPerm`, `n - ℓ` permutations), Subcase 4.2
     (`0 < (p'.symm (Fin.last _)).val`, `(ℓ - 1) * (n - ℓ)` permutations via `splitDecrPerm`), and
     Subcase 4.3 (`p' 0 = Fin.last _` with `p' ≠ Fin.revPerm`, `Nat.choose (ℓ - 1) 2` permutations).
2. **Closed-form cubic enumeration, dihedral orbit, and classical separation**:
   summing the four cases yields `n + 2 * Nat.choose n 3` for `(123 : 231)` and, by complement,
   reverse, and reverse-complement symmetries, for `(321 : 213)`, `(132 : 321)`, and `(312 : 123)`.

## Main declarations

- `Papers.arxiv_2607_20750.card_posRot2ChainFinset_perm123_perm231`:
  `|S_n^{(2)}(123 : 231)| = n + 2 * Nat.choose n 3` for `2 ≤ n`.
- `Papers.arxiv_2607_20750.card_posRot2ChainFinset_perm321_perm213`,
  `Papers.arxiv_2607_20750.card_posRot2ChainFinset_perm132_perm321`,
  `Papers.arxiv_2607_20750.card_posRot2ChainFinset_perm312_perm123`,
  `Papers.arxiv_2607_20750.card_posRot2ChainFinset_orbit_perm123_perm231`:
  dihedral symmetry orbit enumerations and all-`n` orbit equalities.
- `Papers.arxiv_2607_20750.card_avoidsPair_lt_card_posRot2ChainFinset_perm123_perm231`,
  `Papers.arxiv_2607_20750.card_posRot2ChainFinset_perm123_perm231_ne_avoidsPair`:
  strict inequality and inequality between `|S_n^{(2)}(123 : 231)|` and `|S_n(123, 231)|` for
  `3 ≤ n`.
- `Papers.arxiv_2607_20750.card_posRot2ChainFinset_perm123_perm231_small`:
  concrete OEIS A116731 benchmark values `2, 5, 12` for `n = 2, 3, 4`.

## Source correspondence

Section 5 of `Rotations_7-22-2026.tex` (`arXiv:2607.20750v1`):
- Dihedral orbit equation (line 509) and separation note (line 586):
  `card_posRot2ChainFinset_orbit_perm123_perm231`,
  `card_posRot2ChainFinset_perm321_perm213`,
  `card_posRot2ChainFinset_perm132_perm321`,
  `card_posRot2ChainFinset_perm312_perm123`,
  `card_posRot2ChainFinset_perm123_perm231_ne_avoidsPair`.
- Proposition 5.8 (`\label{Prop:123;231}`, lines 630–673; note the Subcase 4.2 prose on lines
  657–658 prints `(ℓ - 2)(n - ℓ + 2)` for the product of `ℓ - 2` and `n - ℓ + 1`, whereas the
  displayed summation on line 669 uses `(ℓ - 2)(n - ℓ + 1)`):
  `card_posRot2ChainFinset_perm123_perm231`.
- Remark 5.9 (`\label{Remark:123;231}`, lines 674–676, OEIS A116731):
  `card_posRot2ChainFinset_perm123_perm231_small`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_20750

/-! ### 1. Top-insertion, order-embedding, and decreasing-interval helpers -/

section StructuralHelpers

private def consLastPerm {k : ℕ} (β : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (k + 1)) where
  toFun := Fin.cases (Fin.last k) (fun j ↦ (β j).castSucc)
  invFun := Fin.lastCases 0 (fun y ↦ (β.symm y).succ)
  left_inv x := Fin.cases (by simp) (fun j ↦ by simp) x
  right_inv y := Fin.lastCases (by simp) (fun y ↦ by simp) y

@[simp] private lemma consLastPerm_zero {k : ℕ} (β : Equiv.Perm (Fin k)) :
    consLastPerm β 0 = Fin.last k := rfl

@[simp] private lemma consLastPerm_succ {k : ℕ} (β : Equiv.Perm (Fin k)) (j : Fin k) :
    consLastPerm β j.succ = (β j).castSucc := rfl

private lemma consLastPerm_injective {k : ℕ} :
    Function.Injective (consLastPerm (k := k)) := fun β₁ β₂ h ↦ by
  ext j; simpa using congrArg (fun p : Equiv.Perm (Fin (k + 1)) ↦ (p j.succ).val) h

private def tailAtLast {k : ℕ} (p : Equiv.Perm (Fin (k + 1))) (hp0 : p 0 = Fin.last k) :
    Equiv.Perm (Fin k) where
  toFun j := ⟨(p j.succ).val, by
    have hne : p j.succ ≠ Fin.last k := hp0 ▸ fun h ↦ Fin.succ_ne_zero j (p.injective h)
    have := (p j.succ).isLt; have := Fin.val_ne_of_ne hne; rw [Fin.val_last] at this; omega⟩
  invFun y := (p.symm y.castSucc).pred fun h ↦ by
    have hp := (p.apply_symm_apply y.castSucc).symm.trans (congrArg p h)
    rw [hp0] at hp; exact (Fin.castSucc_lt_last y).ne hp
  left_inv j := Fin.ext <| by
    dsimp only
    have hlt : (p j.succ).val < k := by
      have hne : p j.succ ≠ Fin.last k := hp0 ▸ fun h ↦ Fin.succ_ne_zero j (p.injective h)
      have := (p j.succ).isLt; have := Fin.val_ne_of_ne hne; rw [Fin.val_last] at this; omega
    have hcast : Fin.castSucc ⟨(p j.succ).val, hlt⟩ = p j.succ := Fin.ext rfl
    have hinj : (p.symm (Fin.castSucc ⟨(p j.succ).val, hlt⟩)).val = j.val + 1 := by
      rw [hcast, p.symm_apply_apply, Fin.val_succ]
    rw [Fin.val_pred, hinj, Nat.add_sub_cancel]
  right_inv y := Fin.ext <| by dsimp only; rw [Fin.succ_pred, p.apply_symm_apply, Fin.val_castSucc]

private lemma consLastPerm_tailAtLast {k : ℕ} (p : Equiv.Perm (Fin (k + 1)))
    (hp0 : p 0 = Fin.last k) : consLastPerm (tailAtLast p hp0) = p := by
  ext x; refine Fin.cases (by simp [hp0]) (fun j ↦ by simp [tailAtLast]) x

private lemma posRot_two_castSucc {m : ℕ} (p : Equiv.Perm (Fin (m + 1))) (j : Fin m) :
    posRot p 2 j.castSucc = p j.succ := by
  rw [posRot_apply_of_lt p (by rw [Fin.val_castSucc]; omega)]
  exact congrArg p (Fin.ext (by simp [Fin.val_castSucc]))

private lemma posRot_two_last {m : ℕ} (p : Equiv.Perm (Fin (m + 1))) :
    posRot p 2 (Fin.last m) = p 0 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact Fin.ext (by omega)
  · rw [posRot_apply_of_ge p (by omega : 2 ≤ m + 1) (by simp)]; exact congrArg p (Fin.ext (by simp))

private lemma strictAnti_fin_eq {k : ℕ} {g : Fin k → Fin k} (hg : StrictAnti g) (i : Fin k) :
    (g i).val = k - 1 - i.val := by
  have hm : StrictMono (fun x : Fin k ↦ (g x).rev) := fun a b hab ↦ Fin.rev_lt_rev.mpr (hg hab)
  have hgi : g i = i.rev := by
    simpa only [Fin.rev_rev, id_eq] using congrArg Fin.rev (congrFun hm.eq_id i)
  rw [hgi, Fin.val_rev]; omega

private lemma consLastPerm_mem_avoidsPair_iff {k : ℕ} (β : Equiv.Perm (Fin k)) :
    consLastPerm β ∈ avoidsPairFinset (k + 1) PatternPerm.perm123 PatternPerm.perm231 ↔
      β ∈ avoidsPairFinset k PatternPerm.perm123 PatternPerm.perm231 := by
  rw [mem_avoidsPairFinset, mem_avoidsPairFinset, Equiv.Perm.avoidsPattern_perm123_iff,
    Equiv.Perm.avoidsPattern_perm231_iff, Equiv.Perm.avoidsPattern_perm123_iff,
    Equiv.Perm.avoidsPattern_perm231_iff]
  refine ⟨fun ⟨h123, h231⟩ ↦ ⟨fun i j l hij hjl ⟨h1, h2⟩ ↦ h123 i.succ j.succ l.succ
      (Fin.succ_lt_succ_iff.mpr hij) (Fin.succ_lt_succ_iff.mpr hjl) ⟨by simpa using h1,
      by simpa using h2⟩, fun i j l hij hjl ⟨h1, h2⟩ ↦ h231 i.succ j.succ l.succ
      (Fin.succ_lt_succ_iff.mpr hij) (Fin.succ_lt_succ_iff.mpr hjl) ⟨by simpa using h1,
      by simpa using h2⟩⟩, fun ⟨h123, h231⟩ ↦ ⟨fun a b c hab hbc ⟨h1, h2⟩ ↦ ?_,
      fun a b c hab hbc ⟨h1, h2⟩ ↦ ?_⟩⟩
  · have hb0 : b ≠ 0 := ((Fin.zero_le a).trans_lt hab).ne'
    have hc0 : c ≠ 0 := ((Fin.zero_le a).trans_lt (hab.trans hbc)).ne'
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨i, rfl⟩
    · rw [consLastPerm_zero] at h1; exact (Fin.le_last _).not_gt h1
    · obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero hb0
      obtain ⟨l, rfl⟩ := Fin.eq_succ_of_ne_zero hc0
      exact h123 i j l (Fin.succ_lt_succ_iff.mp hab) (Fin.succ_lt_succ_iff.mp hbc)
        ⟨by simpa using h1, by simpa using h2⟩
  · have hb0 : b ≠ 0 := ((Fin.zero_le a).trans_lt hab).ne'
    have hc0 : c ≠ 0 := ((Fin.zero_le a).trans_lt (hab.trans hbc)).ne'
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨i, rfl⟩
    · rw [consLastPerm_zero] at h2; exact (Fin.le_last _).not_gt h2
    · obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero hb0
      obtain ⟨l, rfl⟩ := Fin.eq_succ_of_ne_zero hc0
      exact h231 i j l (Fin.succ_lt_succ_iff.mp hab) (Fin.succ_lt_succ_iff.mp hbc)
        ⟨by simpa using h1, by simpa using h2⟩

private lemma consLastPerm_mem_posRot2Chain_iff {k : ℕ} (β : Equiv.Perm (Fin k)) :
    consLastPerm β ∈ posRot2ChainFinset (k + 1) PatternPerm.perm123 PatternPerm.perm231 ↔
      β ∈ avoidsPairFinset k PatternPerm.perm123 PatternPerm.perm231 := by
  rw [mem_posRot2ChainFinset, mem_avoidsPairFinset, Equiv.Perm.avoidsPattern_perm123_iff,
    Equiv.Perm.avoidsPattern_perm231_iff, Equiv.Perm.avoidsPattern_perm123_iff,
    Equiv.Perm.avoidsPattern_perm231_iff]
  refine ⟨fun ⟨h123, h231⟩ ↦ ⟨fun i j l hij hjl ⟨h1, h2⟩ ↦ h123 i.succ j.succ l.succ
      (Fin.succ_lt_succ_iff.mpr hij) (Fin.succ_lt_succ_iff.mpr hjl)
      ⟨by simpa using h1, by simpa using h2⟩, fun i j l hij hjl ⟨h1, h2⟩ ↦ by
      refine h231 i.castSucc j.castSucc l.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hij)
        (Fin.castSucc_lt_castSucc_iff.mpr hjl) ?_
      rw [posRot_two_castSucc, posRot_two_castSucc, posRot_two_castSucc]
      exact ⟨by simpa using h1, by simpa using h2⟩⟩, fun ⟨h123, h231⟩ ↦
      ⟨fun a b c hab hbc ⟨h1, h2⟩ ↦ ?_, fun a b c hab hbc ⟨h1, h2⟩ ↦ ?_⟩⟩
  · have hb0 : b ≠ 0 := ((Fin.zero_le a).trans_lt hab).ne'
    have hc0 : c ≠ 0 := ((Fin.zero_le a).trans_lt (hab.trans hbc)).ne'
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨i, rfl⟩
    · rw [consLastPerm_zero] at h1; exact (Fin.le_last _).not_gt h1
    · obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero hb0
      obtain ⟨l, rfl⟩ := Fin.eq_succ_of_ne_zero hc0
      exact h123 i j l (Fin.succ_lt_succ_iff.mp hab) (Fin.succ_lt_succ_iff.mp hbc)
        ⟨by simpa using h1, by simpa using h2⟩
  · have ha_lt : a.val < k := by have := hab.trans hbc; have := c.isLt; omega
    have hb_lt : b.val < k := by have : b.val < c.val := hbc; have := c.isLt; omega
    let i : Fin k := ⟨a.val, ha_lt⟩; let j : Fin k := ⟨b.val, hb_lt⟩
    have hai : a = i.castSucc := Fin.ext rfl; have hbj : b = j.castSucc := Fin.ext rfl
    by_cases hcl : c = Fin.last k
    · rw [hcl, posRot_two_last, consLastPerm_zero] at h1; exact (Fin.le_last _).not_gt h1
    · let l : Fin k := ⟨c.val, by
        have := c.isLt; have := Fin.val_ne_of_ne hcl; rw [Fin.val_last] at this; omega⟩
      have hcl' : c = l.castSucc := Fin.ext rfl
      have h1' : posRot (consLastPerm β) 2 l.castSucc <
          posRot (consLastPerm β) 2 i.castSucc := by rw [← hai, ← hcl']; exact h1
      have h2' : posRot (consLastPerm β) 2 i.castSucc <
          posRot (consLastPerm β) 2 j.castSucc := by rw [← hai, ← hbj]; exact h2
      rw [posRot_two_castSucc, posRot_two_castSucc, consLastPerm_succ, consLastPerm_succ] at h1' h2'
      exact h231 i j l (Fin.lt_def.mpr hab) (Fin.lt_def.mpr hbc)
        ⟨Fin.castSucc_lt_castSucc_iff.mp h1', Fin.castSucc_lt_castSucc_iff.mp h2'⟩

private lemma consLastPerm_eq_revPerm_iff {k : ℕ} (β : Equiv.Perm (Fin k)) :
    consLastPerm β = Fin.revPerm ↔ β = Fin.revPerm := by
  constructor
  · intro h; ext j
    have hj := congrArg (fun p : Equiv.Perm (Fin (k + 1)) ↦ (p j.succ).val) h
    simp only [consLastPerm_succ, Fin.val_castSucc, Fin.revPerm_apply, Fin.val_rev,
      Fin.val_succ] at hj
    rw [Fin.revPerm_apply, Fin.val_rev]; have := j.isLt; omega
  · rintro rfl; ext x; refine Fin.cases (by simp) (fun j ↦ ?_) x
    simp only [consLastPerm_succ, Fin.val_castSucc, Fin.revPerm_apply, Fin.val_rev, Fin.val_succ]
    have := j.isLt; omega

private lemma revPerm_mem_avoidsPairFinset (k : ℕ) :
    (Fin.revPerm : Equiv.Perm (Fin k)) ∈
      avoidsPairFinset k PatternPerm.perm123 PatternPerm.perm231 := by
  rw [mem_avoidsPairFinset, ← posRot_one (Fin.revPerm : Equiv.Perm (Fin k))]
  exact ⟨posRot_revPerm_avoidsPattern_perm123 k 1, posRot_revPerm_avoidsPattern_perm231 k 1⟩

private lemma card_avoidsPair_erase_revPerm {k : ℕ} (hk : 1 ≤ k) :
    ((avoidsPairFinset k PatternPerm.perm123 PatternPerm.perm231).erase Fin.revPerm).card =
      Nat.choose k 2 := by
  rw [Finset.card_erase_of_mem (revPerm_mem_avoidsPairFinset k),
    card_avoidsPairFinset_perm123_perm231 hk, Nat.add_sub_cancel]

private lemma orderEmb_val_ge_add {d N : ℕ} (e : Fin d ↪o Fin N) :
    ∀ (s : ℕ) {a b : Fin d}, a.val + s = b.val → (e a).val + s ≤ (e b).val
  | 0, a, b, h => by have hab : a = b := Fin.ext (by omega); rw [hab, Nat.add_zero]
  | s + 1, a, b, h => by
    let b' : Fin d := ⟨a.val + s, by have := b.isLt; omega⟩
    have hprev := orderEmb_val_ge_add e s (a := a) (b := b') rfl
    have hlt : (e b').val < (e b).val := e.strictMono (Fin.lt_def.mpr (by dsimp [b']; omega))
    omega

private lemma orderEmb_val_eq_of_no_gap {d N : ℕ} (e : Fin d ↪o Fin N) {a b : Fin d}
    (hab : a ≤ b) (hgap : ∀ z : Fin N, e a < z → z < e b → ∃ t : Fin d, e t = z) :
    (e b).val = (e a).val + (b.val - a.val) := by
  have hab' : a.val ≤ b.val := hab
  have hge := orderEmb_val_ge_add e (b.val - a.val) (a := a) (b := b) (by omega)
  by_contra hne
  have hgt : (e a).val + (b.val - a.val) < (e b).val := by omega
  set K := (e b).val - (e a).val
  have hex : ∀ s : Fin (K + 1),
      ∃ t : Fin d, e t = ⟨(e a).val + s.val, by have := (e b).isLt; have := s.isLt; omega⟩ := by
    intro s
    by_cases hs0 : s.val = 0
    · exact ⟨a, Fin.ext (by dsimp; omega)⟩
    · by_cases hsK : s.val = K
      · exact ⟨b, Fin.ext (by dsimp; omega)⟩
      · have hs_lt : s.val < K := by have := s.isLt; omega
        exact hgap ⟨(e a).val + s.val, by have := (e b).isLt; omega⟩
          (Fin.lt_def.mpr (by dsimp; omega)) (Fin.lt_def.mpr (by dsimp; omega))
  let g : Fin (K + 1) → Fin (b.val - a.val + 1) := fun s ↦
    let t := (hex s).choose
    have ht_spec := (hex s).choose_spec
    have hat : a.val ≤ t.val := e.le_iff_le.mp (Fin.le_def.mpr (by rw [ht_spec]; dsimp; omega))
    have htb : t.val ≤ b.val :=
      e.le_iff_le.mp (Fin.le_def.mpr (by rw [ht_spec]; dsimp; have := s.isLt; omega))
    ⟨t.val - a.val, by omega⟩
  have hg : Function.Injective g := fun s₁ s₂ h ↦ by
    have hv := congrArg Fin.val h; dsimp only [g] at hv
    set t₁ := (hex s₁).choose; set t₂ := (hex s₂).choose
    have h1 := (hex s₁).choose_spec; have h2 := (hex s₂).choose_spec
    have hat₁ : a.val ≤ t₁.val := e.le_iff_le.mp (Fin.le_def.mpr (by rw [h1]; dsimp; omega))
    have hat₂ : a.val ≤ t₂.val := e.le_iff_le.mp (Fin.le_def.mpr (by rw [h2]; dsimp; omega))
    have he_eq := congrArg (fun x ↦ (e x).val) (Fin.ext (by omega) : t₁ = t₂)
    rw [h1, h2] at he_eq; exact Fin.ext (by dsimp at he_eq; omega)
  have hcard : K + 1 ≤ b.val - a.val + 1 := by simpa using Fintype.card_le_of_injective g hg
  omega

private lemma orderEmb_last_eq_of_no_gt {d N : ℕ} (e : Fin (d + 1) ↪o Fin (N + 1))
    (hno : ∀ z : Fin (N + 1), e (Fin.last d) < z → False) : (e (Fin.last d)).val = N := by
  have hlt := (e (Fin.last d)).isLt
  by_contra hne; exact hno (Fin.last N) (Fin.lt_def.mpr (by rw [Fin.val_last]; omega))

private lemma val_large_of_two_intervals {m : ℕ} {p : Equiv.Perm (Fin (m + 3))}
    (hp123 : p.AvoidsPattern PatternPerm.perm123) {k B u₂ : ℕ}
    (hu : k + u₂ = m + 2 - (p 0).val) (hkB : 0 < u₂ → k + 1 ≤ B) (hBN : 0 < u₂ → B + u₂ ≤ m + 3)
    (hgt₁ : ∀ i : Fin (m + 3), 1 ≤ i.val → i.val ≤ k → p 0 < p i)
    (hgt₂ : ∀ i : Fin (m + 3), B ≤ i.val → i.val < B + u₂ → p 0 < p i) :
    (∀ i : Fin (m + 3), 1 ≤ i.val → i.val ≤ k → (p i).val = m + 3 - i.val) ∧
      (∀ i : Fin (m + 3), B ≤ i.val → i.val < B + u₂ → (p i).val = m + 2 - k - (i.val - B)) := by
  let idx : Fin (m + 2 - (p 0).val) → Fin (m + 3) := fun s ↦
    if hs : s.val < k then ⟨1 + s.val, by have := s.isLt; omega⟩
    else ⟨B + (s.val - k), by have := s.isLt; have := hBN (by omega); omega⟩
  have hidx_mono : StrictMono idx := fun s₁ s₂ hs ↦ by
    have hs' : s₁.val < s₂.val := hs; dsimp only [idx]; split_ifs with h1 h2 h2
    · exact Fin.lt_def.mpr (by dsimp; omega)
    · have hb := hkB (by have := s₂.isLt; omega); exact Fin.lt_def.mpr (by dsimp; omega)
    · omega
    · exact Fin.lt_def.mpr (by dsimp; omega)
  have hidx_pos : ∀ s, 0 < (idx s).val := fun s ↦ by
    dsimp only [idx]; split_ifs with hs
    · dsimp; omega
    · have hb := hkB (by have := s.isLt; omega); dsimp; omega
  have hidx_gt : ∀ s, p 0 < p (idx s) := fun s ↦ by
    by_cases hs : s.val < k
    · exact hgt₁ (idx s) (by simp [idx, hs]) (by simp [idx, hs]; omega)
    · exact hgt₂ (idx s) (by simp [idx, hs]) (by simp [idx, hs]; have := s.isLt; omega)
  let g : Fin (m + 2 - (p 0).val) → Fin (m + 2 - (p 0).val) := fun s ↦
    ⟨(p (idx s)).val - ((p 0).val + 1), by
      have hgt : (p 0).val < (p (idx s)).val := hidx_gt s; have := (p (idx s)).isLt; omega⟩
  have hg : StrictAnti g := fun a b hab ↦ by
    have hxab : idx a < idx b := hidx_mono hab
    have hnlt : ¬ p (idx a) < p (idx b) := fun hlt ↦
      (Equiv.Perm.avoidsPattern_perm123_iff p).mp hp123 0 (idx a) (idx b)
        (Fin.lt_def.mpr (hidx_pos a)) hxab ⟨hidx_gt a, hlt⟩
    have hpba : (p (idx b)).val < (p (idx a)).val :=
      lt_of_le_of_ne (Fin.le_def.mp (not_lt.mp hnlt))
        fun heq ↦ hxab.ne (p.injective (Fin.ext heq.symm))
    have ha' := hidx_gt a; have hb' := hidx_gt b; exact Fin.lt_def.mpr (by dsimp [g]; omega)
  have hg_eq : ∀ s, (p (idx s)).val = m + 2 - s.val := fun s ↦ by
    have hv := strictAnti_fin_eq hg s; have hgt := hidx_gt s; have := s.isLt; dsimp [g] at hv; omega
  refine ⟨fun i hi1 hik ↦ ?_, fun i hiB hiBu ↦ ?_⟩
  · let s : Fin (m + 2 - (p 0).val) := ⟨i.val - 1, by omega⟩
    have hs : idx s = i := Fin.ext (by simp [idx, s, show i.val - 1 < k by omega]; omega)
    have hv := hg_eq s; rw [hs] at hv; dsimp [s] at hv; omega
  · let s : Fin (m + 2 - (p 0).val) := ⟨k + (i.val - B), by omega⟩
    have hs : idx s = i := Fin.ext (by simp [idx, s, show ¬ k + (i.val - B) < k by omega]; omega)
    have hv := hg_eq s; rw [hs] at hv; dsimp [s] at hv; omega

end StructuralHelpers

/-! ### 2. Explicit permutation constructors for Cases 1, 2, 4.1, 4.2, and 4.3 -/

section BlockConstructors

private def case1Perm (m : ℕ) : Equiv.Perm (Fin (m + 3)) := posRot Fin.revPerm (m + 3)

private lemma val_case1Perm_zero (m : ℕ) : (case1Perm m 0).val = 0 := by
  rw [case1Perm, posRot_apply_of_lt Fin.revPerm (by dsimp; omega)]; simp

private lemma val_case1Perm_pos {m : ℕ} {i : Fin (m + 3)} (hi : 0 < i.val) :
    (case1Perm m i).val = m + 3 - i.val := by
  rw [case1Perm, posRot_apply_of_ge Fin.revPerm (le_refl (m + 3)) (by omega)]
  simp only [Fin.revPerm_apply, Fin.val_rev]; omega

private lemma case1Perm_mem (m : ℕ) :
    case1Perm m ∈ posRot2ChainFinset (m + 3) PatternPerm.perm123 PatternPerm.perm231 := by
  rw [mem_posRot2ChainFinset]
  refine ⟨posRot_revPerm_avoidsPattern_perm123 (m + 3) (m + 3), ?_⟩
  rw [case1Perm, posRot_add_shift _ (by omega) (by omega)]
  exact posRot_revPerm_avoidsPattern_perm231 (m + 3) _

private lemma block_avoids_pair {N : ℕ} (f : Fin N → ℕ) (blk lo hi : Fin N → ℕ)
    (hmono : Monotone blk) (hbounds : ∀ x, lo x ≤ f x ∧ f x ≤ hi x)
    (hanti : ∀ x y, x < y → blk x = blk y → f y < f x) :
    (∀ a b c, a < b → b < c → f a < f b → f b < f c →
      blk a < blk b ∧ blk b < blk c ∧ lo a < hi b ∧ lo b < hi c) ∧
    (∀ a b c, a < b → b < c → f c < f a → f a < f b →
      blk a < blk b ∧ (blk b < blk c ∨ blk b = blk c) ∧ lo c < hi a ∧ lo a < hi b) := by
  have step : ∀ {x y}, x < y → f x < f y → blk x < blk y ∧ lo x < hi y := fun {x y} hxy hfxy ↦
    ⟨lt_of_le_of_ne (hmono hxy.le) fun heq ↦ hfxy.asymm (hanti x y hxy heq),
     by have := (hbounds x).1; have := (hbounds y).2; omega⟩
  refine ⟨fun a b c hab hbc hfab hfbc ↦ ?_, fun a b c hab hbc hfca hfab ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := step hab hfab; obtain ⟨h3, h4⟩ := step hbc hfbc; exact ⟨h1, h3, h2, h4⟩
  · obtain ⟨h1, h2⟩ := step hab hfab; have := (hbounds c).1; have := (hbounds a).2
    exact ⟨h1, lt_or_eq_of_le (hmono hbc.le), by omega, h2⟩

private lemma piecewise_strictAnti_inj {N : ℕ} (f blk lo hi : Fin N → ℕ)
    (hmono : Monotone blk) (hbounds : ∀ x, lo x ≤ f x ∧ f x ≤ hi x)
    (hdisj : ∀ x y, blk x < blk y → hi x < lo y ∨ hi y < lo x)
    (hanti : ∀ x y, x < y → blk x = blk y → f y < f x) : Function.Injective f := fun x y hxy ↦ by
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · by_cases hblk : blk x = blk y
    · exact absurd hxy (hanti x y hlt hblk).ne'
    · have := hbounds x; have := hbounds y
      rcases hdisj x y (lt_of_le_of_ne (hmono hlt.le) hblk) with h1 | h2 <;> omega
  · rfl
  · by_cases hblk : blk y = blk x
    · exact absurd hxy (hanti y x hgt hblk).ne
    · have := hbounds x; have := hbounds y
      rcases hdisj y x (lt_of_le_of_ne (hmono hgt.le) hblk) with h1 | h2 <;> omega

private noncomputable def revBlockPerm {m : ℕ} (l : Fin (m + 3)) (k : Fin (m + 3 - l.val)) :
    Equiv.Perm (Fin (m + 3)) :=
  let toN : Fin (m + 3) → ℕ := fun i ↦
    if i.val = 0 then l.val
    else if i.val ≤ k.val then m + 3 - i.val
    else if i.val ≤ k.val + l.val then k.val + l.val - i.val
    else m + 3 + l.val - i.val
  have hlt := l.isLt; have hkt := k.isLt
  have hltN : ∀ i, toN i < m + 3 := fun i ↦ by
    have := i.isLt; dsimp only [toN]; split_ifs <;> omega
  have hinj : Function.Injective toN := by
    let blk : Fin (m + 3) → ℕ := fun i ↦
      if i.val = 0 then 0 else if i.val ≤ k.val then 1 else if i.val ≤ k.val + l.val then 2 else 3
    let lo : Fin (m + 3) → ℕ := fun i ↦
      if i.val = 0 then l.val else if i.val ≤ k.val then m + 3 - k.val
      else if i.val ≤ k.val + l.val then 0 else l.val + 1
    let hi : Fin (m + 3) → ℕ := fun i ↦
      if i.val = 0 then l.val else if i.val ≤ k.val then m + 2
      else if i.val ≤ k.val + l.val then l.val - 1 else m + 2 - k.val
    refine piecewise_strictAnti_inj toN blk lo hi
      (fun x y hxy ↦ by have : x.val ≤ y.val := hxy; dsimp only [blk]; split_ifs <;> omega)
      (fun x ↦ by have := x.isLt; dsimp only [toN, blk, lo, hi]; split_ifs <;> omega)
      (fun x y hxy ↦ by dsimp only [blk, lo, hi] at hxy ⊢; split_ifs at hxy ⊢ <;> omega)
      (fun x y hxy hblk ↦ by
        have hxy' : x.val < y.val := hxy
        dsimp only [toN, blk] at hblk ⊢; split_ifs at hblk ⊢ <;> omega)
  Equiv.ofBijective (fun i ↦ ⟨toN i, hltN i⟩) <|
    (Fintype.bijective_iff_injective_and_card (fun i ↦ (⟨toN i, hltN i⟩ : Fin (m + 3)))).mpr
      ⟨fun _ _ h ↦ hinj (congrArg Fin.val h), rfl⟩

private lemma val_revBlockPerm {m : ℕ} (l : Fin (m + 3)) (k : Fin (m + 3 - l.val))
    (i : Fin (m + 3)) :
    (revBlockPerm l k i).val =
      if i.val = 0 then l.val
      else if i.val ≤ k.val then m + 3 - i.val
      else if i.val ≤ k.val + l.val then k.val + l.val - i.val
      else m + 3 + l.val - i.val := rfl

private lemma val_posRot_two_revBlockPerm {m : ℕ} (l : Fin (m + 3)) (k : Fin (m + 3 - l.val))
    (x : Fin (m + 3)) :
    (posRot (revBlockPerm l k) 2 x).val =
      if x.val < k.val then m + 2 - x.val
      else if x.val < k.val + l.val then k.val + l.val - 1 - x.val
      else if x.val < m + 2 then m + 2 + l.val - x.val
      else l.val := by
  by_cases hxm : x.val < m + 2
  · let t : Fin (m + 2) := ⟨x.val, hxm⟩
    have hxt : x = t.castSucc := Fin.ext rfl
    conv_lhs => rw [hxt, posRot_two_castSucc, val_revBlockPerm]
    simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte]; dsimp only [t]; split_ifs <;> omega
  · have hlast : x = Fin.last (m + 2) := Fin.ext (by rw [Fin.val_last]; have := x.isLt; omega)
    have hxv : x.val = m + 2 := by have := x.isLt; omega
    conv_lhs => rw [hlast, posRot_two_last, val_revBlockPerm]
    simp only [Fin.val_zero, ↓reduceIte, hxv]
    have := l.isLt; have := k.isLt; split_ifs <;> omega

private lemma revBlockPerm_mem {m : ℕ} (l : Fin (m + 3)) (k : Fin (m + 3 - l.val)) :
    revBlockPerm l k ∈ posRot2ChainFinset (m + 3) PatternPerm.perm123 PatternPerm.perm231 := by
  rw [mem_posRot2ChainFinset, Equiv.Perm.avoidsPattern_perm123_iff,
    Equiv.Perm.avoidsPattern_perm231_iff]
  have hl_lt := l.isLt; have hk_lt := k.isLt
  refine ⟨fun a b c hab hbc ⟨hab', hbc'⟩ ↦ ?_, fun a b c hab hbc ⟨hca', hab'⟩ ↦ ?_⟩
  · let blk : Fin (m + 3) → ℕ := fun i ↦
      if i.val = 0 then 0 else if i.val ≤ k.val then 1 else if i.val ≤ k.val + l.val then 2 else 3
    let lo : Fin (m + 3) → ℕ := fun i ↦
      if i.val = 0 then l.val else if i.val ≤ k.val then m + 3 - k.val
      else if i.val ≤ k.val + l.val then 0 else l.val + 1
    let hi : Fin (m + 3) → ℕ := fun i ↦
      if i.val = 0 then l.val else if i.val ≤ k.val then m + 2
      else if i.val ≤ k.val + l.val then l.val - 1 else m + 2 - k.val
    rcases (block_avoids_pair (fun i ↦ (revBlockPerm l k i).val) blk lo hi
        (fun x y hxy ↦ by have : x.val ≤ y.val := hxy; dsimp only [blk]; split_ifs <;> omega)
        (fun x ↦ by
          have := x.isLt; rw [val_revBlockPerm]; dsimp only [blk, lo, hi]; split_ifs <;> omega)
        (fun x y hxy hblk ↦ by
          have hxy' : x.val < y.val := hxy
          rw [val_revBlockPerm, val_revBlockPerm]; dsimp only [blk] at hblk
          split_ifs at hblk ⊢ <;> omega)).1 a b c hab hbc hab' hbc' with ⟨h1, h2, h3, h4⟩
    have hlo_hi : ∀ x y : Fin (m + 3), blk x < blk y → lo x < hi y →
        (blk x = 0 ∧ blk y = 1) ∨ (blk x = 0 ∧ blk y = 3) ∨
          (blk x = 2 ∧ blk y = 3) := fun x y hxy hlt ↦ by
      dsimp only [blk, lo, hi] at hxy hlt ⊢; split_ifs at hxy hlt ⊢ <;> omega
    rcases hlo_hi a b h1 h3 with ⟨_, hb⟩ | ⟨_, hb⟩ | ⟨_, hb⟩ <;>
      rcases hlo_hi b c h2 h4 with ⟨hb', _⟩ | ⟨hb', _⟩ | ⟨hb', _⟩ <;> omega
  · let blk : Fin (m + 3) → ℕ := fun x ↦
      if x.val < k.val then 0 else if x.val < k.val + l.val then 1
      else if x.val < m + 2 then 2 else 3
    let lo : Fin (m + 3) → ℕ := fun x ↦
      if x.val < k.val then m + 3 - k.val else if x.val < k.val + l.val then 0
      else if x.val < m + 2 then l.val + 1 else l.val
    let hi : Fin (m + 3) → ℕ := fun x ↦
      if x.val < k.val then m + 2 else if x.val < k.val + l.val then l.val - 1
      else if x.val < m + 2 then m + 2 - k.val else l.val
    rcases (block_avoids_pair (fun x ↦ (posRot (revBlockPerm l k) 2 x).val) blk lo hi
        (fun x y hxy ↦ by have : x.val ≤ y.val := hxy; dsimp only [blk]; split_ifs <;> omega)
        (fun x ↦ by
          have := x.isLt; rw [val_posRot_two_revBlockPerm]; dsimp only [blk, lo, hi]
          split_ifs <;> omega)
        (fun x y hxy hblk ↦ by
          have hxy' : x.val < y.val := hxy
          rw [val_posRot_two_revBlockPerm, val_posRot_two_revBlockPerm]
          dsimp only [blk] at hblk; split_ifs at hblk ⊢ <;> omega)).2
        a b c hab hbc hca' hab' with ⟨h1, h2, h3, h4⟩
    have hlo_hi : ∀ x y : Fin (m + 3), blk x < blk y → lo x < hi y →
        blk x = 1 ∧ (blk y = 2 ∨ blk y = 3) := fun x y hxy hlt ↦ by
      dsimp only [blk, lo, hi] at hxy hlt ⊢; split_ifs at hxy hlt ⊢ <;> omega
    obtain ⟨ha1, hb23⟩ := hlo_hi a b h1 h4
    have hbc_blk : blk b ≤ blk c := h2.elim le_of_lt le_of_eq
    have hge_c : ∀ x, blk x = 2 ∨ blk x = 3 → l.val ≤ lo x := fun x hx ↦ by
      dsimp only [blk, lo] at hx ⊢; split_ifs at hx ⊢ <;> omega
    have hhi_a : hi a < l.val := by dsimp only [blk, hi] at ha1 ⊢; split_ifs at ha1 ⊢ <;> omega
    have hc23 : blk c = 2 ∨ blk c = 3 := by
      have : blk c ≤ 3 := by dsimp only [blk]; split_ifs <;> omega
      omega
    have := hge_c c hc23; omega

private noncomputable def splitBlockPerm (m : ℕ) (j : Fin m) (r₀ : Fin (j.val + 1))
    (k : Fin (m + 1 - j.val)) : Equiv.Perm (Fin (m + 3)) :=
  let toN : Fin (m + 3) → ℕ := fun i ↦
    if i.val = 0 then j.val + 2
    else if i.val ≤ k.val then m + 3 - i.val
    else if i.val ≤ k.val + r₀.val + 1 then k.val + r₀.val + 1 - i.val
    else if i.val ≤ m + 1 - j.val + r₀.val then m + 4 + r₀.val - i.val
    else m + 3 + r₀.val - i.val
  have hj := j.isLt; have hr := r₀.isLt; have hk := k.isLt
  have hltN : ∀ i, toN i < m + 3 := fun i ↦ by
    have := i.isLt; dsimp only [toN]; split_ifs <;> omega
  have hinj : Function.Injective toN := by
    let blk : Fin (m + 3) → ℕ := fun i ↦
      if i.val = 0 then 0 else if i.val ≤ k.val then 1
      else if i.val ≤ k.val + r₀.val + 1 then 2
      else if i.val ≤ m + 1 - j.val + r₀.val then 3 else 4
    let lo : Fin (m + 3) → ℕ := fun i ↦
      if i.val = 0 then j.val + 2 else if i.val ≤ k.val then m + 3 - k.val
      else if i.val ≤ k.val + r₀.val + 1 then 0
      else if i.val ≤ m + 1 - j.val + r₀.val then j.val + 3 else r₀.val + 1
    let hi : Fin (m + 3) → ℕ := fun i ↦
      if i.val = 0 then j.val + 2 else if i.val ≤ k.val then m + 2
      else if i.val ≤ k.val + r₀.val + 1 then r₀.val
      else if i.val ≤ m + 1 - j.val + r₀.val then m + 2 - k.val else j.val + 1
    refine piecewise_strictAnti_inj toN blk lo hi
      (fun x y hxy ↦ by have : x.val ≤ y.val := hxy; dsimp only [blk]; split_ifs <;> omega)
      (fun x ↦ by have := x.isLt; dsimp only [toN, blk, lo, hi]; split_ifs <;> omega)
      (fun x y hxy ↦ by dsimp only [blk, lo, hi] at hxy ⊢; split_ifs at hxy ⊢ <;> omega)
      (fun x y hxy hblk ↦ by
        have hxy' : x.val < y.val := hxy
        dsimp only [toN, blk] at hblk ⊢; split_ifs at hblk ⊢ <;> omega)
  Equiv.ofBijective (fun i ↦ ⟨toN i, hltN i⟩) <|
    (Fintype.bijective_iff_injective_and_card (fun i ↦ (⟨toN i, hltN i⟩ : Fin (m + 3)))).mpr
      ⟨fun _ _ h ↦ hinj (congrArg Fin.val h), rfl⟩

private lemma val_splitBlockPerm (m : ℕ) (j : Fin m) (r₀ : Fin (j.val + 1))
    (k : Fin (m + 1 - j.val)) (i : Fin (m + 3)) :
    (splitBlockPerm m j r₀ k i).val =
      if i.val = 0 then j.val + 2
      else if i.val ≤ k.val then m + 3 - i.val
      else if i.val ≤ k.val + r₀.val + 1 then k.val + r₀.val + 1 - i.val
      else if i.val ≤ m + 1 - j.val + r₀.val then m + 4 + r₀.val - i.val
      else m + 3 + r₀.val - i.val := rfl

private lemma val_posRot_two_splitBlockPerm (m : ℕ) (j : Fin m) (r₀ : Fin (j.val + 1))
    (k : Fin (m + 1 - j.val)) (x : Fin (m + 3)) :
    (posRot (splitBlockPerm m j r₀ k) 2 x).val =
      if x.val < k.val then m + 2 - x.val
      else if x.val < k.val + r₀.val + 1 then k.val + r₀.val - x.val
      else if x.val < m + 1 - j.val + r₀.val then m + 3 + r₀.val - x.val
      else if x.val < m + 2 then m + 2 + r₀.val - x.val
      else j.val + 2 := by
  by_cases hxm : x.val < m + 2
  · let t : Fin (m + 2) := ⟨x.val, hxm⟩
    have hxt : x = t.castSucc := Fin.ext rfl
    conv_lhs => rw [hxt, posRot_two_castSucc, val_splitBlockPerm]
    simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte]; dsimp only [t]; split_ifs <;> omega
  · have hlast : x = Fin.last (m + 2) := Fin.ext (by rw [Fin.val_last]; have := x.isLt; omega)
    have hxv : x.val = m + 2 := by have := x.isLt; omega
    conv_lhs => rw [hlast, posRot_two_last, val_splitBlockPerm]
    simp only [Fin.val_zero, ↓reduceIte, hxv]
    have := j.isLt; have := r₀.isLt; have := k.isLt; split_ifs <;> omega

private lemma splitBlockPerm_mem (m : ℕ) (j : Fin m) (r₀ : Fin (j.val + 1))
    (k : Fin (m + 1 - j.val)) :
    splitBlockPerm m j r₀ k ∈
      posRot2ChainFinset (m + 3) PatternPerm.perm123 PatternPerm.perm231 := by
  rw [mem_posRot2ChainFinset, Equiv.Perm.avoidsPattern_perm123_iff,
    Equiv.Perm.avoidsPattern_perm231_iff]
  have hj_lt := j.isLt; have hr_lt := r₀.isLt; have hk_lt := k.isLt
  refine ⟨fun a b c hab hbc ⟨hab', hbc'⟩ ↦ ?_, fun a b c hab hbc ⟨hca', hab'⟩ ↦ ?_⟩
  · let blk : Fin (m + 3) → ℕ := fun i ↦
      if i.val = 0 then 0 else if i.val ≤ k.val then 1
      else if i.val ≤ k.val + r₀.val + 1 then 2
      else if i.val ≤ m + 1 - j.val + r₀.val then 3 else 4
    let lo : Fin (m + 3) → ℕ := fun i ↦
      if i.val = 0 then j.val + 2 else if i.val ≤ k.val then m + 3 - k.val
      else if i.val ≤ k.val + r₀.val + 1 then 0
      else if i.val ≤ m + 1 - j.val + r₀.val then j.val + 3 else r₀.val + 1
    let hi : Fin (m + 3) → ℕ := fun i ↦
      if i.val = 0 then j.val + 2 else if i.val ≤ k.val then m + 2
      else if i.val ≤ k.val + r₀.val + 1 then r₀.val
      else if i.val ≤ m + 1 - j.val + r₀.val then m + 2 - k.val else j.val + 1
    rcases (block_avoids_pair (fun i ↦ (splitBlockPerm m j r₀ k i).val) blk lo hi
        (fun x y hxy ↦ by have : x.val ≤ y.val := hxy; dsimp only [blk]; split_ifs <;> omega)
        (fun x ↦ by
          have := x.isLt; rw [val_splitBlockPerm]; dsimp only [blk, lo, hi]; split_ifs <;> omega)
        (fun x y hxy hblk ↦ by
          have hxy' : x.val < y.val := hxy
          rw [val_splitBlockPerm, val_splitBlockPerm]; dsimp only [blk] at hblk
          split_ifs at hblk ⊢ <;> omega)).1 a b c hab hbc hab' hbc' with ⟨h1, h2, h3, h4⟩
    have hstep : ∀ x y : Fin (m + 3), blk x < blk y → lo x < hi y →
        (blk x = 0 ∧ (blk y = 1 ∨ blk y = 3)) ∨
          (blk x = 2 ∧ (blk y = 3 ∨ blk y = 4)) := fun x y hxy hlt ↦ by
      dsimp only [blk, lo, hi] at hxy hlt ⊢; split_ifs at hxy hlt ⊢ <;> omega
    rcases hstep a b h1 h3 with ⟨_, hb1 | hb3⟩ | ⟨_, hb3 | hb4⟩ <;>
      rcases hstep b c h2 h4 with ⟨hb', _⟩ | ⟨hb', _⟩ <;> omega
  · let blk : Fin (m + 3) → ℕ := fun x ↦
      if x.val < k.val then 0 else if x.val < k.val + r₀.val + 1 then 1
      else if x.val < m + 1 - j.val + r₀.val then 2 else if x.val < m + 2 then 3 else 4
    let lo : Fin (m + 3) → ℕ := fun x ↦
      if x.val < k.val then m + 3 - k.val else if x.val < k.val + r₀.val + 1 then 0
      else if x.val < m + 1 - j.val + r₀.val then j.val + 3
      else if x.val < m + 2 then r₀.val + 1 else j.val + 2
    let hi : Fin (m + 3) → ℕ := fun x ↦
      if x.val < k.val then m + 2 else if x.val < k.val + r₀.val + 1 then r₀.val
      else if x.val < m + 1 - j.val + r₀.val then m + 2 - k.val
      else if x.val < m + 2 then j.val + 1 else j.val + 2
    rcases (block_avoids_pair (fun x ↦ (posRot (splitBlockPerm m j r₀ k) 2 x).val) blk lo hi
        (fun x y hxy ↦ by have : x.val ≤ y.val := hxy; dsimp only [blk]; split_ifs <;> omega)
        (fun x ↦ by
          have := x.isLt; rw [val_posRot_two_splitBlockPerm]; dsimp only [blk, lo, hi]
          split_ifs <;> omega)
        (fun x y hxy hblk ↦ by
          have hxy' : x.val < y.val := hxy
          rw [val_posRot_two_splitBlockPerm, val_posRot_two_splitBlockPerm]
          dsimp only [blk] at hblk; split_ifs at hblk ⊢ <;> omega)).2
        a b c hab hbc hca' hab' with ⟨h1, h2, h3, h4⟩
    have hbc_blk : blk b ≤ blk c := h2.elim le_of_lt le_of_eq
    have hblk_le : ∀ x, blk x ≤ 4 := fun x ↦ by dsimp only [blk]; split_ifs <;> omega
    have hlo0 : ∀ x, blk x = 0 → lo x = m + 3 - k.val := fun x hx ↦ by
      dsimp only [blk, lo] at hx ⊢; split_ifs at hx ⊢; omega
    have hhi1 : ∀ x, blk x = 1 → hi x = r₀.val := fun x hx ↦ by
      dsimp only [blk, hi] at hx ⊢; split_ifs at hx ⊢ <;> omega
    have h2 : ∀ x, blk x = 2 → lo x = j.val + 3 ∧ hi x = m + 2 - k.val := fun x hx ↦ by
      dsimp only [blk, lo, hi] at hx ⊢; split_ifs at hx ⊢ <;> omega
    have h3 : ∀ x, blk x = 3 → r₀.val + 1 ≤ lo x ∧ hi x = j.val + 1 := fun x hx ↦ by
      dsimp only [blk, lo, hi] at hx ⊢; split_ifs at hx ⊢ <;> omega
    have h4 : ∀ x, blk x = 4 → lo x = j.val + 2 ∧ hi x = j.val + 2 := fun x hx ↦ by
      dsimp only [blk, lo, hi] at hx ⊢; split_ifs at hx ⊢ <;> omega
    have ha_le := hblk_le a; have hb_le := hblk_le b; have hc_le := hblk_le c
    rcases (by omega : blk a = 0 ∨ blk a = 1 ∨ blk a = 2 ∨ blk a = 3) with ha | ha | ha | ha
    · have := hlo0 a ha
      rcases (by omega : blk b = 1 ∨ blk b = 2 ∨ blk b = 3 ∨ blk b = 4) with hb | hb | hb | hb
      · have := hhi1 b hb; omega
      · have := (h2 b hb).2; omega
      · have := (h3 b hb).2; omega
      · have := (h4 b hb).2; omega
    · have := hhi1 a ha
      rcases (by omega : blk c = 2 ∨ blk c = 3 ∨ blk c = 4) with hc | hc | hc
      · have := (h2 c hc).1; omega
      · have := (h3 c hc).1; omega
      · have := (h4 c hc).1; omega
    · have := h2 a ha
      rcases (by omega : blk b = 3 ∨ blk b = 4) with hb | hb
      · have := (h3 b hb).2; omega
      · have := (h4 b hb).2; omega
    · have := (h3 a ha).2; have := (h4 c (by omega : blk c = 4)).1; omega

private noncomputable def prefixLargePerm (m : ℕ) (j : Fin m) (β : Equiv.Perm (Fin (j.val + 1))) :
    Equiv.Perm (Fin (m + 3)) :=
  let toN : Fin (m + 3) → ℕ := fun i ↦
    if i.val = 0 then j.val + 2
    else if i.val ≤ m - j.val then m + 3 - i.val
    else if i.val = m + 1 - j.val then j.val + 1
    else (β ⟨i.val - (m + 2 - j.val), by have := i.isLt; have := j.isLt; omega⟩).val
  have hj := j.isLt
  have hltN : ∀ i, toN i < m + 3 := fun i ↦ by
    have := i.isLt; dsimp only [toN]; split_ifs with h0 hl ht
    · omega
    · omega
    · omega
    · have := (β ⟨i.val - (m + 2 - j.val), by omega⟩).isLt; omega
  have hinj : Function.Injective toN := fun i₁ i₂ h ↦ Fin.ext <| by
    have hi₁ := i₁.isLt; have hi₂ := i₂.isLt; dsimp only [toN] at h
    by_cases h1 : i₁.val ≤ m + 1 - j.val <;> by_cases h2 : i₂.val ≤ m + 1 - j.val
    · split_ifs at h <;> omega
    · have h20 : i₂.val ≠ 0 := by omega
      have h2l : ¬ i₂.val ≤ m - j.val := by omega
      have h2t : i₂.val ≠ m + 1 - j.val := by omega
      have := (β ⟨i₂.val - (m + 2 - j.val), by omega⟩).isLt
      simp only [h20, h2l, h2t, ↓reduceIte] at h
      split_ifs at h <;> omega
    · have h10 : i₁.val ≠ 0 := by omega
      have h1l : ¬ i₁.val ≤ m - j.val := by omega
      have h1t : i₁.val ≠ m + 1 - j.val := by omega
      have := (β ⟨i₁.val - (m + 2 - j.val), by omega⟩).isLt
      simp only [h10, h1l, h1t, ↓reduceIte] at h
      split_ifs at h <;> omega
    · have h10 : i₁.val ≠ 0 := by omega
      have h1l : ¬ i₁.val ≤ m - j.val := by omega
      have h1t : i₁.val ≠ m + 1 - j.val := by omega
      have h20 : i₂.val ≠ 0 := by omega
      have h2l : ¬ i₂.val ≤ m - j.val := by omega
      have h2t : i₂.val ≠ m + 1 - j.val := by omega
      simp only [h10, h1l, h1t, h20, h2l, h2t, ↓reduceIte] at h
      have hinj' := congrArg Fin.val (β.injective (Fin.ext h)); dsimp only at hinj'; omega
  Equiv.ofBijective (fun i ↦ ⟨toN i, hltN i⟩) <|
    (Fintype.bijective_iff_injective_and_card (fun i ↦ (⟨toN i, hltN i⟩ : Fin (m + 3)))).mpr
      ⟨fun _ _ h ↦ hinj (congrArg Fin.val h), rfl⟩

private lemma val_prefixLargePerm (m : ℕ) (j : Fin m) (β : Equiv.Perm (Fin (j.val + 1)))
    (i : Fin (m + 3)) :
    (prefixLargePerm m j β i).val =
      if i.val = 0 then j.val + 2
      else if i.val ≤ m - j.val then m + 3 - i.val
      else if i.val = m + 1 - j.val then j.val + 1
      else (β ⟨i.val - (m + 2 - j.val), by have := i.isLt; have := j.isLt; omega⟩).val := rfl

private lemma val_posRot_two_prefixLargePerm (m : ℕ) (j : Fin m)
    (β : Equiv.Perm (Fin (j.val + 1))) (x : Fin (m + 3)) :
    (posRot (prefixLargePerm m j β) 2 x).val =
      if x.val < m - j.val then m + 2 - x.val
      else if x.val = m - j.val then j.val + 1
      else if hx3 : x.val < m + 2 then
        (β ⟨x.val - (m + 1 - j.val), by have := j.isLt; omega⟩).val
      else j.val + 2 := by
  have hj := j.isLt
  by_cases hxm : x.val < m + 2
  · let t : Fin (m + 2) := ⟨x.val, hxm⟩
    have hxt : x = t.castSucc := Fin.ext rfl
    conv_lhs => rw [hxt, posRot_two_castSucc, val_prefixLargePerm]
    simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte]; dsimp only [t]
    by_cases hx1 : x.val < m - j.val
    · have hle : x.val + 1 ≤ m - j.val := by omega
      simp only [hle, hx1, ↓reduceIte]; omega
    · have hnle : ¬ x.val + 1 ≤ m - j.val := by omega
      simp only [hnle, hx1, ↓reduceIte]
      by_cases hx2 : x.val = m - j.val
      · rw [ite_eq_left (by omega : x.val + 1 = m + 1 - j.val), ite_eq_left hx2]
      · have hneq : x.val + 1 ≠ m + 1 - j.val := by omega
        simp only [hneq, hx2, hxm, ↓reduceIte, ↓reduceDIte]
        exact congrArg Fin.val (congrArg β (Fin.ext (by dsimp; omega)))
  · have hlast : x = Fin.last (m + 2) := Fin.ext (by rw [Fin.val_last]; have := x.isLt; omega)
    conv_lhs => rw [hlast, posRot_two_last, val_prefixLargePerm]
    have hx1 : ¬ x.val < m - j.val := by have := x.isLt; omega
    have hx2 : x.val ≠ m - j.val := by have := x.isLt; omega
    simp only [Fin.val_zero, hx1, hx2, hxm, ↓reduceIte, ↓reduceDIte]

private lemma prefixLargePerm_mem (m : ℕ) (j : Fin m) {β : Equiv.Perm (Fin (j.val + 1))}
    (hβ : β ∈ avoidsPairFinset (j.val + 1) PatternPerm.perm123 PatternPerm.perm231) :
    prefixLargePerm m j β ∈
      posRot2ChainFinset (m + 3) PatternPerm.perm123 PatternPerm.perm231 := by
  obtain ⟨hβ123, hβ231⟩ := mem_avoidsPairFinset.mp hβ
  have hj := j.isLt
  rw [mem_posRot2ChainFinset, Equiv.Perm.avoidsPattern_perm123_iff,
    Equiv.Perm.avoidsPattern_perm231_iff]
  refine ⟨fun a b c hab hbc ⟨hab', hbc'⟩ ↦ ?_, fun a b c hab hbc ⟨hca', hab'⟩ ↦ ?_⟩
  · have : a.val < b.val := hab; have : b.val < c.val := hbc; have := c.isLt
    rw [Fin.lt_def, val_prefixLargePerm, val_prefixLargePerm] at hab' hbc'
    by_cases ha_pre : a.val ≤ m + 1 - j.val
    · by_cases hb_pre : b.val ≤ m + 1 - j.val
      · by_cases hc_pre : c.val ≤ m + 1 - j.val
        · split_ifs at hab' hbc' <;> omega
        · have := (β ⟨c.val - (m + 2 - j.val), by omega⟩).isLt
          split_ifs at hab' hbc' <;> omega
      · have := (β ⟨b.val - (m + 2 - j.val), by omega⟩).isLt
        split_ifs at hab' <;> omega
    · have ha0 : a.val ≠ 0 := by omega
      have hal : ¬ a.val ≤ m - j.val := by omega
      have hat : a.val ≠ m + 1 - j.val := by omega
      have hb0 : b.val ≠ 0 := by omega
      have hbl : ¬ b.val ≤ m - j.val := by omega
      have hbt : b.val ≠ m + 1 - j.val := by omega
      have hc0 : c.val ≠ 0 := by omega
      have hcl : ¬ c.val ≤ m - j.val := by omega
      have hct : c.val ≠ m + 1 - j.val := by omega
      simp only [ha0, hal, hat, hb0, hbl, hbt, hc0, hcl, hct, ↓reduceIte] at hab' hbc'
      exact (Equiv.Perm.avoidsPattern_perm123_iff β).mp hβ123
        ⟨a.val - (m + 2 - j.val), by omega⟩ ⟨b.val - (m + 2 - j.val), by omega⟩
        ⟨c.val - (m + 2 - j.val), by omega⟩
        (Fin.lt_def.mpr (by dsimp; omega)) (Fin.lt_def.mpr (by dsimp; omega))
        ⟨Fin.lt_def.mpr hab', Fin.lt_def.mpr hbc'⟩
  · have : a.val < b.val := hab; have : b.val < c.val := hbc; have := c.isLt
    rw [Fin.lt_def, val_posRot_two_prefixLargePerm, val_posRot_two_prefixLargePerm] at hca' hab'
    by_cases ha_pre : a.val ≤ m - j.val
    · by_cases hb_pre : b.val ≤ m - j.val
      · split_ifs at hab' <;> omega
      · by_cases hbc_pre : b.val < m + 2
        · have := (β ⟨b.val - (m + 1 - j.val), by omega⟩).isLt
          split_ifs at hab' <;> omega
        · omega
    · have ha1 : ¬ a.val < m - j.val := by omega
      have ha2 : a.val ≠ m - j.val := by omega
      have ha3 : a.val < m + 2 := by omega
      have hb1 : ¬ b.val < m - j.val := by omega
      have hb2 : b.val ≠ m - j.val := by omega
      have hb3 : b.val < m + 2 := by omega
      have hc1 : ¬ c.val < m - j.val := by omega
      have hc2 : c.val ≠ m - j.val := by omega
      by_cases hc3 : c.val < m + 2
      · simp only [ha1, ha2, ha3, hc1, hc2, hc3, ↓reduceIte, ↓reduceDIte] at hca'
        simp only [ha1, ha2, ha3, hb1, hb2, hb3, ↓reduceIte, ↓reduceDIte] at hab'
        exact (Equiv.Perm.avoidsPattern_perm231_iff β).mp hβ231
          ⟨a.val - (m + 1 - j.val), by omega⟩ ⟨b.val - (m + 1 - j.val), by omega⟩
          ⟨c.val - (m + 1 - j.val), by omega⟩
          (Fin.lt_def.mpr (by dsimp; omega)) (Fin.lt_def.mpr (by dsimp; omega))
          ⟨Fin.lt_def.mpr hca', Fin.lt_def.mpr hab'⟩
      · simp only [ha1, ha2, ha3, hc1, hc2, hc3, ↓reduceIte, ↓reduceDIte] at hca'
        have := (β ⟨a.val - (m + 1 - j.val), by omega⟩).isLt; omega

end BlockConstructors

/-! ### 3. Exact bijection and cubic summation identity for `n = m + 3` -/

section CubicBijectionAndSum

private abbrev CubicCase4Param (m : ℕ) (j : Fin m) : Type :=
  Fin (m + 1 - j.val) ⊕ (Fin (j.val + 1) × Fin (m + 1 - j.val)) ⊕
    ↥((avoidsPairFinset (j.val + 1) PatternPerm.perm123 PatternPerm.perm231).erase Fin.revPerm)

private abbrev CubicParam (m : ℕ) : Type :=
  Unit ⊕ Fin (m + 2) ⊕ avoidsPairFinset (m + 2) PatternPerm.perm123 PatternPerm.perm231 ⊕
    ((j : Fin m) × CubicCase4Param m j)

private noncomputable def cubicBuildCase4 (m : ℕ) (j : Fin m) :
    CubicCase4Param m j → posRot2ChainFinset (m + 3) PatternPerm.perm123 PatternPerm.perm231
  | Sum.inl k =>
    let l : Fin (m + 3) := ⟨j.val + 2, by have := j.isLt; omega⟩
    ⟨revBlockPerm l (k.cast (by dsimp [l]; omega)), revBlockPerm_mem _ _⟩
  | Sum.inr (Sum.inl (r₀, k)) => ⟨splitBlockPerm m j r₀ k, splitBlockPerm_mem m j r₀ k⟩
  | Sum.inr (Sum.inr β) =>
    ⟨prefixLargePerm m j β.1, prefixLargePerm_mem m j (Finset.mem_of_mem_erase β.2)⟩

private noncomputable def cubicBuild (m : ℕ) :
    CubicParam m → posRot2ChainFinset (m + 3) PatternPerm.perm123 PatternPerm.perm231
  | Sum.inl () => ⟨case1Perm m, case1Perm_mem m⟩
  | Sum.inr (Sum.inl k) => ⟨revBlockPerm ⟨1, by omega⟩ k, revBlockPerm_mem ⟨1, by omega⟩ k⟩
  | Sum.inr (Sum.inr (Sum.inl β)) =>
    ⟨consLastPerm β.1, (consLastPerm_mem_posRot2Chain_iff β.1).mpr β.2⟩
  | Sum.inr (Sum.inr (Sum.inr ⟨j, c⟩)) => cubicBuildCase4 m j c

private def cubicTag (m : ℕ) : CubicParam m → ℕ
  | Sum.inl () => 0 | Sum.inr (Sum.inl _) => 1 | Sum.inr (Sum.inr (Sum.inl _)) => m + 2
  | Sum.inr (Sum.inr (Sum.inr ⟨j, _⟩)) => j.val + 2

private lemma val_cubicBuild_zero (m : ℕ) (x : CubicParam m) :
    ((cubicBuild m x).1 0).val = cubicTag m x := by
  rcases x with ⟨⟩ | k | β | ⟨j, c⟩
  · exact val_case1Perm_zero m
  · dsimp only [cubicBuild, cubicTag]; rw [val_revBlockPerm]; simp
  · simp [cubicBuild, cubicTag]
  · rcases c with k | ⟨r₀, k⟩ | β <;>
      simp [cubicBuild, cubicBuildCase4, cubicTag, val_revBlockPerm, val_splitBlockPerm,
        val_prefixLargePerm]

private lemma symm_zero_revBlockPerm {m : ℕ} (l : Fin (m + 3)) (hl : 1 ≤ l.val)
    (k : Fin (m + 3 - l.val)) : ((revBlockPerm l k).symm 0).val = k.val + l.val := by
  have hk := k.isLt; let idx : Fin (m + 3) := ⟨k.val + l.val, by omega⟩
  have hval : revBlockPerm l k idx = 0 := Fin.ext <| by
    rw [val_revBlockPerm]; dsimp [idx]; split_ifs <;> omega
  simpa [idx] using congrArg Fin.val ((revBlockPerm l k).symm_apply_eq.mpr hval.symm)

private lemma symm_top_revBlockPerm (m : ℕ) (j : Fin m)
    (k : Fin (m + 3 - (⟨j.val + 2, by have := j.isLt; omega⟩ : Fin (m + 3)).val)) :
    ((revBlockPerm ⟨j.val + 2, by have := j.isLt; omega⟩ k).symm
      ⟨j.val + 1, by have := j.isLt; omega⟩).val = k.val + 1 := by
  have hk := k.isLt; have hj := j.isLt; dsimp at hk
  let idx : Fin (m + 3) := ⟨k.val + 1, by omega⟩
  have hval : revBlockPerm ⟨j.val + 2, by omega⟩ k idx = ⟨j.val + 1, by omega⟩ := Fin.ext <| by
    rw [val_revBlockPerm]; dsimp [idx]; split_ifs <;> omega
  simpa [idx] using congrArg Fin.val ((revBlockPerm _ k).symm_apply_eq.mpr hval.symm)

private lemma symm_zero_splitBlockPerm (m : ℕ) (j : Fin m) (r₀ : Fin (j.val + 1))
    (k : Fin (m + 1 - j.val)) : ((splitBlockPerm m j r₀ k).symm 0).val = k.val + r₀.val + 1 := by
  have hj := j.isLt; have hr := r₀.isLt; have hk := k.isLt
  let idx : Fin (m + 3) := ⟨k.val + r₀.val + 1, by omega⟩
  have hval : splitBlockPerm m j r₀ k idx = 0 := Fin.ext <| by
    rw [val_splitBlockPerm]; dsimp [idx]; split_ifs <;> omega
  simpa [idx] using congrArg Fin.val ((splitBlockPerm m j r₀ k).symm_apply_eq.mpr hval.symm)

private lemma symm_top_splitBlockPerm (m : ℕ) (j : Fin m) (r₀ : Fin (j.val + 1))
    (k : Fin (m + 1 - j.val)) :
    ((splitBlockPerm m j r₀ k).symm ⟨j.val + 1, by have := j.isLt; omega⟩).val =
      m + 2 - j.val + r₀.val := by
  have hj := j.isLt; have hr := r₀.isLt; have hk := k.isLt
  let idx : Fin (m + 3) := ⟨m + 2 - j.val + r₀.val, by omega⟩
  have hval : splitBlockPerm m j r₀ k idx = ⟨j.val + 1, by omega⟩ := Fin.ext <| by
    rw [val_splitBlockPerm]; dsimp [idx]; split_ifs <;> omega
  simpa [idx] using congrArg Fin.val ((splitBlockPerm m j r₀ k).symm_apply_eq.mpr hval.symm)

private lemma symm_top_prefixLargePerm (m : ℕ) (j : Fin m) (β : Equiv.Perm (Fin (j.val + 1))) :
    ((prefixLargePerm m j β).symm ⟨j.val + 1, by have := j.isLt; omega⟩).val = m + 1 - j.val := by
  have hj := j.isLt; let idx : Fin (m + 3) := ⟨m + 1 - j.val, by omega⟩
  have hval : prefixLargePerm m j β idx = ⟨j.val + 1, by omega⟩ := Fin.ext <| by
    rw [val_prefixLargePerm]; dsimp [idx]; split_ifs <;> omega
  simpa [idx] using congrArg Fin.val ((prefixLargePerm m j β).symm_apply_eq.mpr hval.symm)

private lemma symm_zero_prefixLargePerm_gt (m : ℕ) (j : Fin m)
    (β : Equiv.Perm (Fin (j.val + 1))) : m + 1 - j.val < ((prefixLargePerm m j β).symm 0).val := by
  have hj := j.isLt
  let idx : Fin (m + 3) := ⟨m + 2 - j.val + (β.symm 0).val, by have := (β.symm 0).isLt; omega⟩
  have hval : prefixLargePerm m j β idx = 0 := Fin.ext <| by
    rw [val_prefixLargePerm]
    have hn0 : idx.val ≠ 0 := by dsimp [idx]; omega
    have hnl : ¬ idx.val ≤ m - j.val := by dsimp [idx]; omega
    have hnt : idx.val ≠ m + 1 - j.val := by dsimp [idx]; omega
    simp only [hn0, hnl, hnt, ↓reduceIte]
    have hidx : (⟨idx.val - (m + 2 - j.val), by omega⟩ : Fin (j.val + 1)) = β.symm 0 :=
      Fin.ext (by dsimp [idx]; omega)
    simp [hidx]
  rw [(prefixLargePerm m j β).symm_apply_eq.mpr hval.symm]; dsimp [idx]; omega

private lemma cubicBuildCase4_injective (m : ℕ) (j : Fin m) :
    Function.Injective (cubicBuildCase4 m j) := by
  have hj := j.isLt; let vtop : Fin (m + 3) := ⟨j.val + 1, by omega⟩
  have hl_pos : 1 ≤ (⟨j.val + 2, by omega⟩ : Fin (m + 3)).val := by dsimp; omega
  have h_not_41_43 : ∀ (k : Fin (m + 1 - j.val))
      (β : ↥((avoidsPairFinset (j.val + 1) PatternPerm.perm123 PatternPerm.perm231).erase
        Fin.revPerm)),
      (cubicBuildCase4 m j (Sum.inl k)).1 ≠ (cubicBuildCase4 m j (Sum.inr (Sum.inr β))).1 := by
    intro k β hp
    have htop := congrArg (fun p : Equiv.Perm (Fin (m + 3)) ↦ (p.symm vtop).val) hp
    dsimp only [cubicBuildCase4] at htop
    rw [symm_top_revBlockPerm, symm_top_prefixLargePerm] at htop
    have hk_eq : k.val = m - j.val := by dsimp at htop; omega
    have hβ_rev : β.1 = Fin.revPerm := by
      ext t; let idx : Fin (m + 3) := ⟨m + 2 - j.val + t.val, by have := t.isLt; omega⟩
      have ht := congrArg (fun p : Equiv.Perm (Fin (m + 3)) ↦ (p idx).val) hp
      dsimp only [cubicBuildCase4] at ht; rw [val_revBlockPerm, val_prefixLargePerm] at ht
      have hn0 : idx.val ≠ 0 := by dsimp [idx]; omega
      have hnl : ¬ idx.val ≤ m - j.val := by dsimp [idx]; omega
      have hnt : idx.val ≠ m + 1 - j.val := by dsimp [idx]; omega
      have hnle_k : ¬ idx.val ≤ k.val := by dsimp [idx]; omega
      have hle_kl : idx.val ≤ k.val + (j.val + 2) := by dsimp [idx]; have := t.isLt; omega
      dsimp only [Fin.val_cast] at ht
      change (if idx.val = 0 then j.val + 2 else if idx.val ≤ k.val then m + 3 - idx.val
        else if idx.val ≤ k.val + (j.val + 2) then k.val + (j.val + 2) - idx.val
        else m + 3 + (j.val + 2) - idx.val) = _ at ht
      simp only [hn0, hnle_k, hle_kl, hnl, hnt, ↓reduceIte] at ht
      have hidx : (⟨idx.val - (m + 2 - j.val), by omega⟩ : Fin (j.val + 1)) = t :=
        Fin.ext (by dsimp [idx]; omega)
      rw [hidx] at ht; dsimp [idx] at ht; rw [Fin.revPerm_apply, Fin.val_rev]; omega
    exact (Finset.ne_of_mem_erase β.2) hβ_rev
  intro c₁ c₂ h
  have hp : (cubicBuildCase4 m j c₁).1 = (cubicBuildCase4 m j c₂).1 := congrArg Subtype.val h
  rcases c₁ with k₁ | ⟨r₁, k₁⟩ | β₁ <;> rcases c₂ with k₂ | ⟨r₂, k₂⟩ | β₂
  · have htop := congrArg (fun p : Equiv.Perm (Fin (m + 3)) ↦ (p.symm vtop).val) hp
    dsimp only [cubicBuildCase4] at htop; rw [symm_top_revBlockPerm, symm_top_revBlockPerm] at htop
    exact congrArg Sum.inl (Fin.ext (by dsimp at htop; omega))
  · have h0 := congrArg (fun p : Equiv.Perm (Fin (m + 3)) ↦ (p.symm 0).val) hp
    have htop := congrArg (fun p : Equiv.Perm (Fin (m + 3)) ↦ (p.symm vtop).val) hp
    dsimp only [cubicBuildCase4] at h0 htop
    rw [symm_zero_revBlockPerm _ hl_pos, symm_zero_splitBlockPerm] at h0
    rw [symm_top_revBlockPerm, symm_top_splitBlockPerm] at htop
    dsimp at h0 htop; have := k₂.isLt; omega
  · exact absurd hp (h_not_41_43 k₁ β₂)
  · have h0 := congrArg (fun p : Equiv.Perm (Fin (m + 3)) ↦ (p.symm 0).val) hp
    have htop := congrArg (fun p : Equiv.Perm (Fin (m + 3)) ↦ (p.symm vtop).val) hp
    dsimp only [cubicBuildCase4] at h0 htop
    rw [symm_zero_splitBlockPerm, symm_zero_revBlockPerm _ hl_pos] at h0
    rw [symm_top_splitBlockPerm, symm_top_revBlockPerm] at htop
    dsimp at h0 htop; have := k₁.isLt; omega
  · have h0 := congrArg (fun p : Equiv.Perm (Fin (m + 3)) ↦ (p.symm 0).val) hp
    have htop := congrArg (fun p : Equiv.Perm (Fin (m + 3)) ↦ (p.symm vtop).val) hp
    dsimp only [cubicBuildCase4] at h0 htop
    rw [symm_zero_splitBlockPerm, symm_zero_splitBlockPerm] at h0
    rw [symm_top_splitBlockPerm, symm_top_splitBlockPerm] at htop
    have hr : r₁ = r₂ := Fin.ext (by omega)
    have hk : k₁ = k₂ := Fin.ext (by omega)
    rw [hr, hk]
  · have h0 := congrArg (fun p : Equiv.Perm (Fin (m + 3)) ↦ (p.symm 0).val) hp
    have htop := congrArg (fun p : Equiv.Perm (Fin (m + 3)) ↦ (p.symm vtop).val) hp
    dsimp only [cubicBuildCase4] at h0 htop
    rw [symm_zero_splitBlockPerm] at h0
    rw [symm_top_splitBlockPerm, symm_top_prefixLargePerm] at htop
    have := symm_zero_prefixLargePerm_gt m j β₂.1; have := k₁.isLt; omega
  · exact absurd hp.symm (h_not_41_43 k₂ β₁)
  · have h0 := congrArg (fun p : Equiv.Perm (Fin (m + 3)) ↦ (p.symm 0).val) hp
    have htop := congrArg (fun p : Equiv.Perm (Fin (m + 3)) ↦ (p.symm vtop).val) hp
    dsimp only [cubicBuildCase4] at h0 htop
    rw [symm_zero_splitBlockPerm] at h0
    rw [symm_top_prefixLargePerm, symm_top_splitBlockPerm] at htop
    have := symm_zero_prefixLargePerm_gt m j β₁.1; have := k₂.isLt; omega
  · refine congrArg (fun z ↦ Sum.inr (Sum.inr z)) (Subtype.ext (Equiv.ext fun t ↦ Fin.ext ?_))
    let idx : Fin (m + 3) := ⟨m + 2 - j.val + t.val, by have := t.isLt; omega⟩
    have ht := congrArg (fun p : Equiv.Perm (Fin (m + 3)) ↦ (p idx).val) hp
    dsimp only [cubicBuildCase4] at ht; rw [val_prefixLargePerm, val_prefixLargePerm] at ht
    have hn0 : idx.val ≠ 0 := by dsimp [idx]; omega
    have hnl : ¬ idx.val ≤ m - j.val := by dsimp [idx]; omega
    have hnt : idx.val ≠ m + 1 - j.val := by dsimp [idx]; omega
    simp only [hn0, hnl, hnt, ↓reduceIte] at ht
    have hidx : (⟨idx.val - (m + 2 - j.val), by omega⟩ : Fin (j.val + 1)) = t :=
      Fin.ext (by dsimp [idx]; omega)
    simpa only [hidx] using ht

private lemma cubicBuild_injective (m : ℕ) : Function.Injective (cubicBuild m) := by
  have hl1 : 1 ≤ (⟨1, by omega⟩ : Fin (m + 3)).val := Nat.le_refl 1
  intro x₁ x₂ h
  have h0 : ((cubicBuild m x₁).1 0).val = ((cubicBuild m x₂).1 0).val :=
    congrArg (fun y ↦ (y.1 0).val) h
  rw [val_cubicBuild_zero, val_cubicBuild_zero] at h0
  rcases x₁ with ⟨⟩ | k₁ | β₁ | ⟨j₁, c₁⟩ <;> rcases x₂ with ⟨⟩ | k₂ | β₂ | ⟨j₂, c₂⟩
  all_goals first
    | rfl
    | (dsimp only [cubicTag] at h0; first | omega | (have := j₂.isLt; omega) |
        (have := j₁.isLt; omega))
    | (have hp : revBlockPerm ⟨1, by omega⟩ k₁ = revBlockPerm ⟨1, by omega⟩ k₂ :=
          congrArg Subtype.val h
       have hs := congrArg (fun p : Equiv.Perm (Fin (m + 3)) ↦ (p.symm 0).val) hp
       rw [symm_zero_revBlockPerm ⟨1, by omega⟩ hl1 k₁,
         symm_zero_revBlockPerm ⟨1, by omega⟩ hl1 k₂] at hs
       dsimp at hs; exact congrArg (fun z ↦ Sum.inr (Sum.inl z)) (Fin.ext (by omega)))
    | exact congrArg (fun z ↦ Sum.inr (Sum.inr (Sum.inl z)))
        (Subtype.ext (consLastPerm_injective (congrArg Subtype.val h)))
    | (dsimp only [cubicTag] at h0; have hj : j₁ = j₂ := Fin.ext (by omega); subst hj
       exact congrArg (fun c ↦ Sum.inr (Sum.inr (Sum.inr
         (⟨j₁, c⟩ : (j : Fin m) × CubicCase4Param m j)))) (cubicBuildCase4_injective m j₁ h))

private lemma posRot_two_231_of_pos_indices {m : ℕ} {p : Equiv.Perm (Fin (m + 3))}
    (h231 : (posRot p 2).AvoidsPattern PatternPerm.perm231)
    {a b c : Fin (m + 3)} (ha0 : 0 < a.val) (hab : a < b) (hbc : b < c)
    (hca_val : p c < p a) (hab_val : p a < p b) : False := by
  have hab' : a.val < b.val := hab; have hbc' : b.val < c.val := hbc
  have hc_lt : c.val < m + 3 := c.isLt
  let xa : Fin (m + 2) := ⟨a.val - 1, by omega⟩
  let xb : Fin (m + 2) := ⟨b.val - 1, by omega⟩
  let xc : Fin (m + 2) := ⟨c.val - 1, by omega⟩
  have hxa : xa.succ = a := Fin.ext (by dsimp [xa]; omega)
  have hxb : xb.succ = b := Fin.ext (by dsimp [xb]; omega)
  have hxc : xc.succ = c := Fin.ext (by dsimp [xc]; omega)
  refine (Equiv.Perm.avoidsPattern_perm231_iff (posRot p 2)).mp h231
    xa.castSucc xb.castSucc xc.castSucc
    (Fin.castSucc_lt_castSucc_iff.mpr (Fin.lt_def.mpr (by dsimp [xa, xb]; omega)))
    (Fin.castSucc_lt_castSucc_iff.mpr (Fin.lt_def.mpr (by dsimp [xb, xc]; omega))) ?_
  rw [posRot_two_castSucc, posRot_two_castSucc, posRot_two_castSucc, hxa, hxb, hxc]
  exact ⟨hca_val, hab_val⟩

private lemma structure_case4 (m : ℕ) {p : Equiv.Perm (Fin (m + 3))}
    (hp : p ∈ posRot2ChainFinset (m + 3) PatternPerm.perm123 PatternPerm.perm231)
    (j : Fin m) (hj0 : (p 0).val = j.val + 2) :
    ∃ c : CubicCase4Param m j, (cubicBuildCase4 m j c).1 = p := by
  obtain ⟨h123, h231⟩ := mem_posRot2ChainFinset.mp hp
  have hj_lt := j.isLt
  let S : Finset (Fin (m + 3)) := Finset.univ.filter fun x ↦ (p x).val < j.val + 2
  have hS_card : S.card = j.val + 2 := by
    have hcard : (Finset.univ : Finset (Fin (j.val + 2))).card = S.card :=
      Finset.card_bij
        (fun t _ ↦ p.symm ⟨t.val, by have := t.isLt; omega⟩)
        (fun t _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [t.isLt]⟩)
        (fun t₁ _ t₂ _ h ↦ Fin.ext <| by simpa using congrArg (fun x ↦ (p x).val) h)
        (fun x hx ↦ ⟨⟨(p x).val, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, by simp⟩)
    simpa only [Finset.card_univ, Fintype.card_fin] using hcard.symm
  let e : Fin (j.val + 2) ↪o Fin (m + 3) :=
    (Fin.castOrderIso hS_card.symm).toOrderEmbedding.trans (PatternPerm.enumFinset S)
  have he_mem : ∀ t : Fin (j.val + 2), e t ∈ S := fun t ↦
    PatternPerm.enumFinset_mem S (t.cast hS_card.symm)
  have he_iff : ∀ x : Fin (m + 3), x ∈ S ↔ ∃ t : Fin (j.val + 2), e t = x := fun x ↦ by
    constructor
    · intro hx
      have hx' : x ∈ Finset.univ.map (PatternPerm.enumFinset S).toEmbedding :=
        (PatternPerm.map_univ_enumFinset S).symm ▸ hx
      rcases Finset.mem_map.mp hx' with ⟨s, _, rfl⟩
      exact ⟨s.cast hS_card, rfl⟩
    · rintro ⟨t, rfl⟩; exact he_mem t
  have he_pos : ∀ t : Fin (j.val + 2), 0 < (e t).val := fun t ↦ by
    have hlt : (p (e t)).val < j.val + 2 := (Finset.mem_filter.mp (he_mem t)).2
    exact Nat.pos_of_ne_zero fun h0 ↦ by
      have he0 : e t = 0 := Fin.ext h0; rw [he0, hj0] at hlt; omega
  have hz_gt_of_notMem : ∀ {z : Fin (m + 3)}, 0 < z.val → z ∉ S → p 0 < p z := by
    intro z hz0 hzS
    have hge : j.val + 2 ≤ (p z).val := not_lt.mp fun hlt ↦
      hzS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
    have hne : (p z).val ≠ j.val + 2 := fun heq ↦ by
      have hpz : p z = p 0 := Fin.ext (heq.trans hj0.symm)
      exact (Nat.ne_of_gt hz0) (congrArg Fin.val (p.injective hpz))
    exact Fin.lt_def.mpr (by omega)
  let f : Fin (j.val + 2) → Fin (j.val + 2) := fun t ↦
    ⟨(p (e t)).val, (Finset.mem_filter.mp (he_mem t)).2⟩
  have hf_inj : Function.Injective f := fun t₁ t₂ h ↦ by
    have hv : (f t₁).val = (f t₂).val := congrArg Fin.val h
    exact e.injective (p.injective (Fin.ext hv))
  let p' : Equiv.Perm (Fin (j.val + 2)) :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
  have hp'_val : ∀ t : Fin (j.val + 2), (p' t).val = (p (e t)).val := fun _ ↦ rfl
  have hp'_mem : p' ∈ avoidsPairFinset (j.val + 2) PatternPerm.perm123 PatternPerm.perm231 := by
    rw [mem_avoidsPairFinset, Equiv.Perm.avoidsPattern_perm123_iff,
      Equiv.Perm.avoidsPattern_perm231_iff]
    refine ⟨fun a b c hab hbc ⟨hab', hbc'⟩ ↦ ?_, fun a b c hab hbc ⟨hca', hab'⟩ ↦ ?_⟩
    · exact (Equiv.Perm.avoidsPattern_perm123_iff p).mp h123 (e a) (e b) (e c)
        (e.strictMono hab) (e.strictMono hbc)
        ⟨Fin.lt_def.mpr (by simpa only [hp'_val] using Fin.lt_def.mp hab'),
         Fin.lt_def.mpr (by simpa only [hp'_val] using Fin.lt_def.mp hbc')⟩
    · exact posRot_two_231_of_pos_indices h231 (he_pos a) (e.strictMono hab) (e.strictMono hbc)
        (Fin.lt_def.mpr (by simpa only [hp'_val] using Fin.lt_def.mp hca'))
        (Fin.lt_def.mpr (by simpa only [hp'_val] using Fin.lt_def.mp hab'))
  by_cases hp'_rev : p' = Fin.revPerm
  · -- Subcase 4.1: `p' = Fin.revPerm`
    have hp'_at : ∀ t : Fin (j.val + 2), (p (e t)).val = j.val + 1 - t.val := fun t ↦ by
      rw [← hp'_val t, hp'_rev, Fin.revPerm_apply, Fin.val_rev]; omega
    have he_gap : ∀ t : Fin (j.val + 2), (e t).val = (e 0).val + t.val := fun t ↦ by
      simpa using orderEmb_val_eq_of_no_gap e (Fin.zero_le t) fun z h0z hzt ↦ by
        rw [← he_iff]; by_contra hzS
        have hpz : p 0 < p z := hz_gt_of_notMem ((he_pos 0).trans h0z) hzS
        have ht_pos : 0 < t.val := e.lt_iff_lt.mp (h0z.trans hzt)
        have hp_et_e0 : p (e t) < p (e 0) := Fin.lt_def.mpr <| by
          rw [hp'_at t, hp'_at 0]; simp only [Fin.val_zero, Nat.sub_zero]; omega
        exact posRot_two_231_of_pos_indices h231 (he_pos 0) h0z hzt hp_et_e0
          ((Fin.lt_def.mpr (by rw [hp'_at 0, hj0]; simp)).trans hpz)
    have he0_pos : 1 ≤ (e 0).val := he_pos 0
    have he_last := he_gap (Fin.last (j.val + 1))
    have he_last_lt := (e (Fin.last (j.val + 1))).isLt
    rw [Fin.val_last] at he_last
    let k : Fin (m + 1 - j.val) := ⟨(e 0).val - 1, by omega⟩
    have he_formula : ∀ t : Fin (j.val + 2), (e t).val = k.val + 1 + t.val := fun t ↦ by
      rw [he_gap t]; dsimp [k]; omega
    have hgt₁ : ∀ i : Fin (m + 3), 1 ≤ i.val → i.val ≤ k.val → p 0 < p i := fun i hi1 hik ↦
      hz_gt_of_notMem hi1 fun hiS ↦ by
        rcases (he_iff i).mp hiS with ⟨t, rfl⟩; rw [he_formula t] at hik; omega
    have hgt₂ : ∀ i : Fin (m + 3), k.val + j.val + 3 ≤ i.val →
        i.val < (k.val + j.val + 3) + (m - j.val - k.val) → p 0 < p i := fun i hiB _ ↦
      hz_gt_of_notMem (by omega) fun hiS ↦ by
        rcases (he_iff i).mp hiS with ⟨t, rfl⟩; rw [he_formula t] at hiB; have := t.isLt; omega
    obtain ⟨hl₁, hl₂⟩ := val_large_of_two_intervals h123
      (k := k.val) (B := k.val + j.val + 3) (u₂ := m - j.val - k.val)
      (by rw [hj0]; have := k.isLt; omega) (by omega) (by have := k.isLt; omega) hgt₁ hgt₂
    refine ⟨Sum.inl k, Equiv.ext fun i ↦ Fin.ext ?_⟩
    dsimp only [cubicBuildCase4]; rw [val_revBlockPerm]; dsimp only [Fin.val_cast]
    split_ifs with hi0 hik hil
    · have hi_eq : i = 0 := Fin.ext hi0; rw [hi_eq, hj0]
    · exact (hl₁ i (Nat.pos_of_ne_zero hi0) hik).symm
    · let t : Fin (j.val + 2) := ⟨i.val - (k.val + 1), by omega⟩
      have het : e t = i := Fin.ext (by rw [he_formula t]; dsimp [t]; omega)
      have hpi := hp'_at t; rw [het] at hpi; rw [hpi]; dsimp [t]; omega
    · have hv := hl₂ i (by omega) (by have := i.isLt; have := k.isLt; omega); omega
  · by_cases hr_pos : 0 < (p'.symm (Fin.last (j.val + 1))).val
    · -- Subcase 4.2: `0 < (p'.symm (Fin.last (j.val + 1))).val`
      let r := p'.symm (Fin.last (j.val + 1))
      have hp'_eq := eq_splitDecrPerm_of_avoidsPair_perm123_perm231 hp'_mem hr_pos
      let r₀ : Fin (j.val + 1) := ⟨r.val - 1, by have := r.isLt; omega⟩
      have hr_val : r.val = r₀.val + 1 := by dsimp [r₀]; omega
      let t₁ : Fin (j.val + 2) := ⟨r₀.val, by have := r₀.isLt; omega⟩
      let t₂ : Fin (j.val + 2) := Fin.last (j.val + 1)
      have hp'_lt : ∀ {t : Fin (j.val + 2)}, t.val < r₀.val + 1 → (p (e t)).val = r₀.val - t.val :=
        fun {t} ht ↦ by rw [← hp'_val t, hp'_eq, val_splitDecrPerm_lt r (by omega), hr_val]; omega
      have hp'_ge : ∀ {t : Fin (j.val + 2)}, r₀.val + 1 ≤ t.val →
          (p (e t)).val = j.val + 2 + r₀.val - t.val := fun {t} ht ↦ by
        rw [← hp'_val t, hp'_eq, val_splitDecrPerm_ge r (by omega), hr_val]; omega
      have he_left : ∀ {t : Fin (j.val + 2)}, t.val ≤ r₀.val → (e t).val = (e 0).val + t.val :=
        fun {t} ht ↦ by
          simpa using orderEmb_val_eq_of_no_gap e (Fin.zero_le t) fun z h0z hzt ↦ by
            rw [← he_iff]; by_contra hzS
            have hzt₁ : z < e t₁ := hzt.trans_le (e.monotone (Fin.le_def.mpr ht))
            have hpz : p 0 < p z := hz_gt_of_notMem ((he_pos 0).trans h0z) hzS
            have hr₀_pos : 0 < r₀.val := e.lt_iff_lt.mp (h0z.trans hzt₁)
            have hp_t₁_0 : p (e t₁) < p (e 0) := Fin.lt_def.mpr <| by
              rw [hp'_lt (by dsimp [t₁]; omega), hp'_lt (by simp)]; dsimp [t₁]; omega
            exact posRot_two_231_of_pos_indices h231 (he_pos 0) h0z hzt₁ hp_t₁_0
              ((Fin.lt_def.mpr (by rw [hp'_lt (by simp), hj0]; have := r₀.isLt; omega)).trans hpz)
      have hno_after_t₂ : ∀ z : Fin (m + 3), e t₂ < z → False := fun z htz ↦ by
        have hzS : z ∉ S := fun hzS ↦ by
          rcases (he_iff z).mp hzS with ⟨t, rfl⟩; exact (Fin.le_last t).not_gt (e.lt_iff_lt.mp htz)
        have hpz : p 0 < p z := hz_gt_of_notMem ((he_pos t₂).trans htz) hzS
        have hp_t₁_r : p (e t₁) < p (e r) := Fin.lt_def.mpr <| by
          rw [hp'_lt (by dsimp [t₁]; omega), hp'_ge (by omega), hr_val]; dsimp [t₁]; omega
        have hp_r_z : p (e r) < p z :=
          (Fin.lt_def.mpr (by rw [hp'_ge (by omega), hr_val, hj0]; omega)).trans hpz
        exact (Equiv.Perm.avoidsPattern_perm123_iff p).mp h123 (e t₁) (e r) z
          (e.strictMono (Fin.lt_def.mpr (by dsimp [t₁]; omega)))
          ((e.monotone (Fin.le_last r)).trans_lt htz) ⟨hp_t₁_r, hp_r_z⟩
      have he_t₂_val : (e t₂).val = m + 2 := orderEmb_last_eq_of_no_gt e hno_after_t₂
      have he_right_gap : ∀ {t : Fin (j.val + 2)} (ht : r ≤ t),
          (e t).val = (e r).val + (t.val - r.val) := fun {t} ht ↦
        orderEmb_val_eq_of_no_gap e ht fun z hrz hzt ↦ by
          rw [← he_iff]; by_contra hzS
          have hzt₂ : z < e t₂ := hzt.trans_le (e.monotone (Fin.le_last t))
          have hpz : p 0 < p z := hz_gt_of_notMem ((he_pos r).trans hrz) hzS
          have hr_lt_t₂ : r.val < j.val + 1 :=
            Fin.lt_def.mp (by simpa only [t₂] using e.lt_iff_lt.mp (hrz.trans hzt₂))
          have hp_t₂_r : p (e t₂) < p (e r) := Fin.lt_def.mpr <| by
            rw [hp'_ge (by simp [t₂]; omega), hp'_ge (by omega)]
            simp only [t₂, Fin.val_last]; omega
          exact posRot_two_231_of_pos_indices h231 (he_pos r) hrz hzt₂ hp_t₂_r
            ((Fin.lt_def.mpr (by rw [hp'_ge (by omega), hr_val, hj0]; omega)).trans hpz)
      have her_val : (e r).val = m + 2 - j.val + r₀.val := by
        have h := he_right_gap (Fin.le_last r); change (e t₂).val = _ at h
        rw [he_t₂_val, Fin.val_last, hr_val] at h; have := r₀.isLt; omega
      have he_right : ∀ {t : Fin (j.val + 2)}, r₀.val + 1 ≤ t.val →
          (e t).val = m + 1 - j.val + t.val := fun {t} ht ↦ by
        rw [he_right_gap (Fin.le_def.mpr (by omega)), her_val, hr_val]; omega
      have he0_pos : 1 ≤ (e 0).val := he_pos 0
      have ht₁_lt_er : (e t₁).val < (e r).val :=
        e.strictMono (Fin.lt_def.mpr (by dsimp [t₁]; omega))
      rw [he_left (le_refl r₀.val), her_val] at ht₁_lt_er; dsimp [t₁] at ht₁_lt_er
      let k : Fin (m + 1 - j.val) := ⟨(e 0).val - 1, by omega⟩
      have he_left' : ∀ {t : Fin (j.val + 2)}, t.val ≤ r₀.val →
          (e t).val = k.val + 1 + t.val := fun ht ↦ by rw [he_left ht]; dsimp [k]; omega
      have hgt₁ : ∀ i : Fin (m + 3), 1 ≤ i.val → i.val ≤ k.val → p 0 < p i := fun i hi1 hik ↦
        hz_gt_of_notMem hi1 fun hiS ↦ by
          rcases (he_iff i).mp hiS with ⟨t, rfl⟩; by_cases ht : t.val ≤ r₀.val
          · rw [he_left' ht] at hik; omega
          · rw [he_right (by omega)] at hik; have := k.isLt; omega
      have hgt₂ : ∀ i : Fin (m + 3), k.val + r₀.val + 2 ≤ i.val →
          i.val < (k.val + r₀.val + 2) + (m - j.val - k.val) → p 0 < p i := fun i hiB hiBu ↦
        hz_gt_of_notMem (by omega) fun hiS ↦ by
          rcases (he_iff i).mp hiS with ⟨t, rfl⟩; by_cases ht : t.val ≤ r₀.val
          · rw [he_left' ht] at hiB; omega
          · rw [he_right (by omega)] at hiBu; omega
      obtain ⟨hl₁, hl₂⟩ := val_large_of_two_intervals h123
        (k := k.val) (B := k.val + r₀.val + 2) (u₂ := m - j.val - k.val)
        (by rw [hj0]; have := k.isLt; omega) (by omega)
        (by have := k.isLt; have := r₀.isLt; omega) hgt₁ hgt₂
      refine ⟨Sum.inr (Sum.inl (r₀, k)), Equiv.ext fun i ↦ Fin.ext ?_⟩
      dsimp only [cubicBuildCase4]; rw [val_splitBlockPerm]
      split_ifs with hi0 hik hir him
      · have hi_eq : i = 0 := Fin.ext hi0; rw [hi_eq, hj0]
      · exact (hl₁ i (Nat.pos_of_ne_zero hi0) hik).symm
      · let t : Fin (j.val + 2) := ⟨i.val - (k.val + 1), by have := r₀.isLt; omega⟩
        have het : e t = i := Fin.ext (by rw [he_left' (by dsimp [t]; omega)]; dsimp [t]; omega)
        have hpi := hp'_lt (t := t) (by dsimp [t]; omega)
        rw [het] at hpi; rw [hpi]; dsimp [t]; omega
      · have := k.isLt; have := r₀.isLt; have hv := hl₂ i (by omega) (by omega); omega
      · let t : Fin (j.val + 2) := ⟨i.val - (m + 1 - j.val), by have := i.isLt; omega⟩
        have het : e t = i := Fin.ext (by rw [he_right (by dsimp [t]; omega)]; dsimp [t]; omega)
        have hpi := hp'_ge (t := t) (by dsimp [t]; omega)
        rw [het] at hpi; rw [hpi]; dsimp [t]; omega
    · -- Subcase 4.3: `p' 0 = Fin.last (j.val + 1)` and `p' ≠ Fin.revPerm`
      have hr0 : p'.symm (Fin.last (j.val + 1)) = 0 := Fin.ext (Nat.eq_zero_of_not_pos hr_pos)
      have hp'0 : p' 0 = Fin.last (j.val + 1) := by simpa using (congrArg p' hr0).symm
      have hex_inc : ∃ a b : Fin (j.val + 2), 0 < a.val ∧ a < b ∧ p' a < p' b := by
        by_contra hno; push Not at hno
        have hanti : StrictAnti p' := fun a b hab ↦ by
          by_cases ha0 : a.val = 0
          · have ha_eq : a = 0 := Fin.ext ha0; rw [ha_eq, hp'0]
            exact lt_of_le_of_ne (Fin.le_last _) fun heq ↦
              (ha_eq ▸ hab).ne' (p'.injective (heq.trans hp'0.symm))
          · exact lt_of_le_of_ne (hno a b (Nat.pos_of_ne_zero ha0) hab)
              fun heq ↦ hab.ne (p'.injective heq.symm)
        refine hp'_rev (Equiv.ext fun t ↦ Fin.ext ?_)
        rw [strictAnti_fin_eq hanti t, Fin.revPerm_apply, Fin.val_rev]; omega
      obtain ⟨a, b, ha_pos, hab, hp'ab⟩ := hex_inc
      have hp_ab : p (e a) < p (e b) :=
        Fin.lt_def.mpr (by simpa only [hp'_val] using Fin.lt_def.mp hp'ab)
      have hp_b_0 : p (e b) < p (e 0) := Fin.lt_def.mpr <| by
        have hne : p' b ≠ p' 0 := fun h ↦ (Nat.ne_of_gt (ha_pos.trans hab))
          (congrArg Fin.val (p'.injective h))
        have hlt : (p' b).val < j.val + 1 := by
          rw [hp'0] at hne
          have := (p' b).isLt; have := Fin.val_ne_of_ne hne; rw [Fin.val_last] at this; omega
        have h0_val : (p (e 0)).val = j.val + 1 := by rw [← hp'_val 0, hp'0, Fin.val_last]
        rw [← hp'_val b, h0_val]; exact hlt
      have hz_before_e0 : ∀ {z : Fin (m + 3)}, 0 < z.val → z ∉ S → z < e 0 := by
        intro z hz0 hzS; have hpz : p 0 < p z := hz_gt_of_notMem hz0 hzS; by_contra hnge
        have he0z : e 0 < z := lt_of_le_of_ne (not_lt.mp hnge)
          fun heq ↦ hzS ((he_iff z).mpr ⟨0, heq⟩)
        by_cases hzb : z < e b
        · exact posRot_two_231_of_pos_indices h231 (he_pos 0) he0z hzb hp_b_0
            ((Fin.lt_def.mpr (by rw [← hp'_val 0, hp'0, Fin.val_last, hj0]; omega)).trans hpz)
        · have hebz : e b < z := lt_of_le_of_ne (not_lt.mp hzb)
            fun heq ↦ hzS ((he_iff z).mpr ⟨b, heq⟩)
          have hp_bz : p (e b) < p z :=
            (Fin.lt_def.mpr (by have := (p' b).isLt; rw [← hp'_val b, hj0]; omega)).trans hpz
          exact (Equiv.Perm.avoidsPattern_perm123_iff p).mp h123 (e a) (e b) z
            (e.strictMono hab) hebz ⟨hp_ab, hp_bz⟩
      have he_gap : ∀ t : Fin (j.val + 2), (e t).val = (e 0).val + t.val := fun t ↦ by
        simpa using orderEmb_val_eq_of_no_gap e (Fin.zero_le t) fun z h0z _ ↦ by
          rw [← he_iff]; by_contra hzS
          exact h0z.asymm (hz_before_e0 ((he_pos 0).trans h0z) hzS)
      have he_last : (e (Fin.last (j.val + 1))).val = m + 2 :=
        orderEmb_last_eq_of_no_gt e fun z hlast_z ↦ by
          have hzS : z ∉ S := fun hzS ↦ by
            rcases (he_iff z).mp hzS with ⟨t, rfl⟩
            exact (Fin.le_last t).not_gt (e.lt_iff_lt.mp hlast_z)
          exact ((e.monotone (Fin.zero_le _)).trans_lt hlast_z).asymm
            (hz_before_e0 ((he_pos _).trans hlast_z) hzS)
      have he0_val : (e 0).val = m + 1 - j.val := by
        have h := he_gap (Fin.last (j.val + 1)); rw [he_last, Fin.val_last] at h; omega
      have he_formula : ∀ t : Fin (j.val + 2), (e t).val = m + 1 - j.val + t.val := fun t ↦ by
        rw [he_gap t, he0_val]
      let β : Equiv.Perm (Fin (j.val + 1)) := tailAtLast p' hp'0
      have hp'_cons : consLastPerm β = p' := consLastPerm_tailAtLast p' hp'0
      have hβ_mem : β ∈ avoidsPairFinset (j.val + 1) PatternPerm.perm123 PatternPerm.perm231 :=
        (consLastPerm_mem_avoidsPair_iff β).mp (hp'_cons.symm ▸ hp'_mem)
      have hβ_ne : β ≠ Fin.revPerm := fun hrev ↦
        hp'_rev (hp'_cons.symm.trans ((consLastPerm_eq_revPerm_iff β).mpr hrev))
      have hgt₁ : ∀ i : Fin (m + 3), 1 ≤ i.val → i.val ≤ m - j.val → p 0 < p i :=
        fun i hi1 hik ↦ hz_gt_of_notMem hi1 fun hiS ↦ by
          rcases (he_iff i).mp hiS with ⟨t, rfl⟩; rw [he_formula t] at hik; omega
      obtain ⟨hl₁, _⟩ := val_large_of_two_intervals h123
        (k := m - j.val) (B := m + 3) (u₂ := 0)
        (by rw [hj0]; omega) (by omega) (by omega) hgt₁ (by intro _ _ h; omega)
      refine ⟨Sum.inr (Sum.inr ⟨β, Finset.mem_erase.mpr ⟨hβ_ne, hβ_mem⟩⟩),
        Equiv.ext fun i ↦ Fin.ext ?_⟩
      dsimp only [cubicBuildCase4]; rw [val_prefixLargePerm]
      split_ifs with hi0 hil hit
      · have hi_eq : i = 0 := Fin.ext hi0; rw [hi_eq, hj0]
      · exact (hl₁ i (Nat.pos_of_ne_zero hi0) hil).symm
      · have het0 : e 0 = i := Fin.ext (by rw [he_formula 0]; omega)
        rw [← het0, ← hp'_val 0, hp'0, Fin.val_last]
      · let s : Fin (j.val + 1) := ⟨i.val - (m + 2 - j.val), by have := i.isLt; omega⟩
        have hes : e s.succ = i :=
          Fin.ext (by rw [he_formula s.succ, Fin.val_succ]; dsimp [s]; omega)
        have hps : (p' s.succ).val = (β s).val := by
          rw [← hp'_cons, consLastPerm_succ, Fin.val_castSucc]
        have hpi := hp'_val s.succ; rw [hes] at hpi; rw [← hpi, hps]

private lemma cubicBuild_surjective (m : ℕ) : Function.Surjective (cubicBuild m) := by
  rintro ⟨p, hp⟩
  obtain ⟨h123, _⟩ := mem_posRot2ChainFinset.mp hp
  by_cases hl0 : (p 0).val = 0
  · -- Case 1: `p 0 = 0`
    have hp0 : p 0 = 0 := Fin.ext hl0
    have hgt₁ : ∀ i : Fin (m + 3), 1 ≤ i.val → i.val ≤ m + 2 → p 0 < p i := fun i hi1 _ ↦ by
      have hne : p i ≠ 0 := fun h ↦
        (Nat.ne_of_gt hi1) (congrArg Fin.val (p.injective (h.trans hp0.symm)))
      rw [hp0]; exact Fin.pos_iff_ne_zero.mpr hne
    obtain ⟨hl₁, _⟩ := val_large_of_two_intervals h123 (k := m + 2) (B := m + 3) (u₂ := 0)
      (by rw [hl0]; omega) (by omega) (by omega) hgt₁ (by intro _ _ h; omega)
    refine ⟨Sum.inl (), Subtype.ext (Equiv.ext fun i ↦ Fin.ext ?_)⟩
    dsimp only [cubicBuild]
    by_cases hi0 : i.val = 0
    · have hi_eq : i = 0 := Fin.ext hi0; rw [hi_eq, hl0]; exact val_case1Perm_zero m
    · rw [val_case1Perm_pos (Nat.pos_of_ne_zero hi0),
        hl₁ i (Nat.pos_of_ne_zero hi0) (by have := i.isLt; omega)]
  · by_cases hl1 : (p 0).val = 1
    · -- Case 2: `p 0 = 1`
      let i₀ := p.symm 0
      have hi₀_pos : 1 ≤ i₀.val := Nat.pos_of_ne_zero fun h0 ↦ by
        have hp0 := congrArg (fun x ↦ (p x).val) (Fin.ext h0 : i₀ = 0)
        simp only [i₀, p.apply_symm_apply, Fin.val_zero, hl1] at hp0; omega
      let k : Fin (m + 2) := ⟨i₀.val - 1, by have := i₀.isLt; omega⟩
      have hi₀_val : i₀.val = k.val + 1 := by dsimp [k]; omega
      have hgt_of_ne : ∀ {i : Fin (m + 3)}, 1 ≤ i.val → i.val ≠ k.val + 1 → p 0 < p i :=
        fun {i} hi1 hine ↦ by
          have hne0 : (p i).val ≠ 0 := fun h ↦ hine <| by
            have hp_i₀ : (p i₀).val = 0 := by simp [i₀]
            rw [p.injective (Fin.ext (h.trans hp_i₀.symm)), hi₀_val]
          have hne1 : (p i).val ≠ 1 := fun h ↦ (Nat.ne_of_gt hi1) <|
            congrArg Fin.val (p.injective (Fin.ext (h.trans hl1.symm)))
          exact Fin.lt_def.mpr (by omega)
      obtain ⟨hL₁, hL₂⟩ := val_large_of_two_intervals h123
        (k := k.val) (B := k.val + 2) (u₂ := m + 1 - k.val)
        (by rw [hl1]; have := k.isLt; omega) (by omega) (by have := k.isLt; omega)
        (fun i hi1 hik ↦ hgt_of_ne hi1 (by omega))
        (fun i hiB _ ↦ hgt_of_ne (by omega) (by omega))
      refine ⟨Sum.inr (Sum.inl k), Subtype.ext (Equiv.ext fun i ↦ Fin.ext ?_)⟩
      dsimp only [cubicBuild]; rw [val_revBlockPerm]; dsimp only
      split_ifs with hi0 hik hil
      · have hi_eq : i = 0 := Fin.ext hi0; rw [hi_eq, hl1]
      · exact (hL₁ i (Nat.pos_of_ne_zero hi0) hik).symm
      · have hp_i₀ : (p i₀).val = 0 := by simp [i₀]
        have hi_eq : i = i₀ := Fin.ext (by omega); rw [hi_eq, hp_i₀]; omega
      · have hv := hL₂ i (by omega) (by have := i.isLt; have := k.isLt; omega); omega
    · by_cases hllast : (p 0).val = m + 2
      · -- Case 3: `p 0 = Fin.last (m + 2)`
        have hp0 : p 0 = Fin.last (m + 2) := Fin.ext hllast
        let β := tailAtLast p hp0
        have hp_cons : consLastPerm β = p := consLastPerm_tailAtLast p hp0
        have hβ_mem : β ∈ avoidsPairFinset (m + 2) PatternPerm.perm123 PatternPerm.perm231 :=
          (consLastPerm_mem_posRot2Chain_iff β).mp (hp_cons.symm ▸ hp)
        exact ⟨Sum.inr (Sum.inr (Sum.inl ⟨β, hβ_mem⟩)), Subtype.ext hp_cons⟩
      · -- Case 4: `2 ≤ (p 0).val ≤ m + 1`
        have hp0_lt := (p 0).isLt
        let j : Fin m := ⟨(p 0).val - 2, by omega⟩
        obtain ⟨c, hc⟩ := structure_case4 m hp j (by dsimp [j]; omega)
        exact ⟨Sum.inr (Sum.inr (Sum.inr ⟨j, c⟩)), Subtype.ext hc⟩

private noncomputable def posRot2Chain123And231Equiv (m : ℕ) :
    CubicParam m ≃ posRot2ChainFinset (m + 3) PatternPerm.perm123 PatternPerm.perm231 :=
  Equiv.ofBijective (cubicBuild m) ⟨cubicBuild_injective m, cubicBuild_surjective m⟩

private lemma sum_fin_add_two (m : ℕ) :
    ∑ j : Fin m, (j.val + 2) = Nat.choose m 2 + 2 * m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last, ih]
    have hch : Nat.choose (m + 1) 2 = m + Nat.choose m 2 := by
      simpa [Nat.choose_one_right] using Nat.choose_succ_succ m 1
    omega

private lemma cubic_sum_identity (m : ℕ) :
    1 + (m + 2) + (Nat.choose (m + 2) 2 + 1) +
        ∑ j : Fin m,
          ((m + 1 - j.val) + (j.val + 1) * (m + 1 - j.val) + Nat.choose (j.val + 1) 2) =
      (m + 3) + 2 * Nat.choose (m + 3) 3 := by
  have hterm : ∀ k u : ℕ, u + (k + 1) * u = (k + 2) * u := fun k u ↦ by ring
  simp_rw [hterm]
  induction m with
  | zero => decide
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
    have hsplit : ∀ j : Fin m,
        (j.val + 2) * (m + 2 - j.val) + Nat.choose (j.val + 1) 2 =
          ((j.val + 2) * (m + 1 - j.val) + Nat.choose (j.val + 1) 2) + (j.val + 2) := fun j ↦ by
      have hsub : m + 2 - j.val = (m + 1 - j.val) + 1 := by have := j.isLt; omega
      rw [hsub]; ring
    simp_rw [hsplit]; rw [Finset.sum_add_distrib, sum_fin_add_two]
    have hc1 : Nat.choose (m + 1) 2 = m + Nat.choose m 2 := by
      simpa [Nat.choose_one_right] using Nat.choose_succ_succ m 1
    have hc2 : Nat.choose (m + 2) 2 = (m + 1) + Nat.choose (m + 1) 2 := by
      simpa [Nat.choose_one_right] using Nat.choose_succ_succ (m + 1) 1
    have hc3 : Nat.choose (m + 3) 2 = (m + 2) + Nat.choose (m + 2) 2 := by
      simpa [Nat.choose_one_right] using Nat.choose_succ_succ (m + 2) 1
    have hc4 : Nat.choose (m + 4) 3 = Nat.choose (m + 3) 2 + Nat.choose (m + 3) 3 :=
      Nat.choose_succ_succ (m + 3) 2
    rw [show m + 1 + 1 - m = 2 by omega]
    change 1 + (m + 3) + (Nat.choose (m + 3) 2 + 1) +
        ((∑ x : Fin m, ((x.val + 2) * (m + 1 - x.val) + Nat.choose (x.val + 1) 2)) +
          (Nat.choose m 2 + 2 * m) + ((m + 2) * 2 + Nat.choose (m + 1) 2)) =
      (m + 4) + 2 * Nat.choose (m + 4) 3
    omega

end CubicBijectionAndSum

/-! ### 4. Main cubic enumeration, dihedral symmetry orbit, and classical separation -/

section MainEnumerationAndOrbit

/-- For `2 ≤ n`, the number of permutations `p` of `Fin n` such that `p` avoids `123` and
`posRot p 2` avoids `231` equals `n + 2 * Nat.choose n 3`. -/
theorem card_posRot2ChainFinset_perm123_perm231 {n : ℕ} (hn : 2 ≤ n) :
    (posRot2ChainFinset n PatternPerm.perm123 PatternPerm.perm231).card =
      n + 2 * Nat.choose n 3 := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · decide
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    have heq := Fintype.card_congr (posRot2Chain123And231Equiv m)
    simp only [CubicParam, CubicCase4Param, Fintype.card_sum, Fintype.card_sigma,
      Fintype.card_prod, Fintype.card_unit, Fintype.card_fin, Fintype.card_coe] at heq
    rw [← heq, card_avoidsPairFinset_perm123_perm231 (by omega : 1 ≤ m + 2)]
    have hinner : ∀ j : Fin m,
        ((avoidsPairFinset (j.val + 1) PatternPerm.perm123 PatternPerm.perm231).erase
          Fin.revPerm).card = Nat.choose (j.val + 1) 2 :=
      fun j ↦ card_avoidsPair_erase_revPerm (by omega)
    simp_rw [hinner, ← Nat.add_assoc]; simpa only [Nat.add_assoc] using cubic_sum_identity m

/-- Dihedral symmetry orbit identity for `(123 : 231)` across all `n : ℕ`:
`|S_n^{(2)}(123 : 231)| = |S_n^{(2)}(321 : 213)| = |S_n^{(2)}(132 : 321)| =
|S_n^{(2)}(312 : 123)|`. -/
theorem card_posRot2ChainFinset_orbit_perm123_perm231 (n : ℕ) :
    (posRot2ChainFinset n PatternPerm.perm321 PatternPerm.perm213).card =
      (posRot2ChainFinset n PatternPerm.perm123 PatternPerm.perm231).card ∧
    (posRot2ChainFinset n PatternPerm.perm132 PatternPerm.perm321).card =
      (posRot2ChainFinset n PatternPerm.perm123 PatternPerm.perm231).card ∧
    (posRot2ChainFinset n PatternPerm.perm312 PatternPerm.perm123).card =
      (posRot2ChainFinset n PatternPerm.perm123 PatternPerm.perm231).card := by
  refine ⟨?_, ?_, ?_⟩
  · conv_lhs => rw [← PatternPerm.complement_perm123, ← PatternPerm.complement_perm231]
    exact card_posRot2ChainFinset_complement n PatternPerm.perm123 PatternPerm.perm231
  · conv_lhs => rw [← PatternPerm.reverse_perm231, ← PatternPerm.reverse_perm123]
    exact card_posRot2ChainFinset_reverse n PatternPerm.perm123 PatternPerm.perm231
  · conv_lhs => rw [← PatternPerm.revComplement_perm231, ← PatternPerm.revComplement_perm123]
    exact card_posRot2ChainFinset_revComplement n PatternPerm.perm123 PatternPerm.perm231

/-- For `2 ≤ n`, `|S_n^{(2)}(321 : 213)| = n + 2 * Nat.choose n 3`. -/
theorem card_posRot2ChainFinset_perm321_perm213 {n : ℕ} (hn : 2 ≤ n) :
    (posRot2ChainFinset n PatternPerm.perm321 PatternPerm.perm213).card =
      n + 2 * Nat.choose n 3 := by
  rw [(card_posRot2ChainFinset_orbit_perm123_perm231 n).1,
    card_posRot2ChainFinset_perm123_perm231 hn]

/-- For `2 ≤ n`, `|S_n^{(2)}(132 : 321)| = n + 2 * Nat.choose n 3`. -/
theorem card_posRot2ChainFinset_perm132_perm321 {n : ℕ} (hn : 2 ≤ n) :
    (posRot2ChainFinset n PatternPerm.perm132 PatternPerm.perm321).card =
      n + 2 * Nat.choose n 3 := by
  rw [(card_posRot2ChainFinset_orbit_perm123_perm231 n).2.1,
    card_posRot2ChainFinset_perm123_perm231 hn]

/-- For `2 ≤ n`, `|S_n^{(2)}(312 : 123)| = n + 2 * Nat.choose n 3`. -/
theorem card_posRot2ChainFinset_perm312_perm123 {n : ℕ} (hn : 2 ≤ n) :
    (posRot2ChainFinset n PatternPerm.perm312 PatternPerm.perm123).card =
      n + 2 * Nat.choose n 3 := by
  rw [(card_posRot2ChainFinset_orbit_perm123_perm231 n).2.2,
    card_posRot2ChainFinset_perm123_perm231 hn]

/-- For `3 ≤ n`, classical pair avoidance `|S_n(123, 231)|` is strictly smaller than rotational
2-chain avoidance `|S_n^{(2)}(123 : 231)|`. -/
theorem card_avoidsPair_lt_card_posRot2ChainFinset_perm123_perm231 {n : ℕ} (hn : 3 ≤ n) :
    (avoidsPairFinset n PatternPerm.perm123 PatternPerm.perm231).card <
      (posRot2ChainFinset n PatternPerm.perm123 PatternPerm.perm231).card := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [card_avoidsPairFinset_perm123_perm231 (by omega : 1 ≤ m + 3),
    card_posRot2ChainFinset_perm123_perm231 (by omega : 2 ≤ m + 3)]
  have hc2 : Nat.choose (m + 3) 2 = (m + 2) + Nat.choose (m + 2) 2 := by
    simpa [Nat.choose_one_right] using Nat.choose_succ_succ (m + 2) 1
  have hc3 : Nat.choose (m + 3) 3 = Nat.choose (m + 2) 2 + Nat.choose (m + 2) 3 :=
    Nat.choose_succ_succ (m + 2) 2
  have hpos : 1 ≤ Nat.choose (m + 2) 2 := by
    simpa using Nat.choose_le_choose 2 (by omega : 2 ≤ m + 2)
  rw [hc2, hc3]; omega

/-- For `3 ≤ n`, `|S_n^{(2)}(123 : 231)| ≠ |S_n(123, 231)|`. -/
theorem card_posRot2ChainFinset_perm123_perm231_ne_avoidsPair {n : ℕ} (hn : 3 ≤ n) :
    (posRot2ChainFinset n PatternPerm.perm123 PatternPerm.perm231).card ≠
      (avoidsPairFinset n PatternPerm.perm123 PatternPerm.perm231).card :=
  (card_avoidsPair_lt_card_posRot2ChainFinset_perm123_perm231 hn).ne'

/-- Concrete benchmark values `2, 5, 12` for `|S_n^{(2)}(123 : 231)|` at `n = 2, 3, 4`
(OEIS A116731). -/
theorem card_posRot2ChainFinset_perm123_perm231_small :
    (posRot2ChainFinset 2 PatternPerm.perm123 PatternPerm.perm231).card = 2 ∧
    (posRot2ChainFinset 3 PatternPerm.perm123 PatternPerm.perm231).card = 5 ∧
    (posRot2ChainFinset 4 PatternPerm.perm123 PatternPerm.perm231).card = 12 := by
  refine ⟨by decide, by decide, ?_⟩
  rw [card_posRot2ChainFinset_perm123_perm231 (by decide : 2 ≤ 4)]; decide

end MainEnumerationAndOrbit
end Papers.arxiv_2607_20750
end

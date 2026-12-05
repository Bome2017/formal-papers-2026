module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaping Mao, Qinghong Zhao, "Gap spectra and
   densities of slow Fibonacci walks", arXiv:2608.19886, https://arxiv.org/abs/2608.19886.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Nth
public import Papers.arxiv_2608_19886.Walks

/-!
# Canonical Representations, Slow Walks, Down/Up Sets, and Gap Spectra

Canonical Fibonacci representations `n = a * F_t + b * F_{t - 1}`, the Chung–Graham–Spiro
maximal-index theorem, canonical phase `ε_n`, the down/up sets `D` and `U`, and the `ℓ`-th gap
spectra and refined occurrence sets from Sections 1 and 2 of Yaping Mao and Qinghong Zhao,
*Gap spectra and densities of slow Fibonacci walks*
(`Manuscript.tex`, `arXiv:2608.19886`).

## Main declarations

* **Canonical representation**: `canonicalSet`, `existsUnique_canonicalRep`, `canonicalIndex`,
  `canonicalA`, `canonicalB`, `canonicalIndex_eq_of_rep`, `mem_canonicalSet_iff`,
  `canonicalIndex_eq_iff`, `canonicalRep_spec`.
* **Chung–Graham–Spiro theorem**: `maxSlowIndex_eq_canonicalIndex_add_one`,
  `isGoodPair_canonical`, `fibWalk_canonical_succ`.
* **Canonical phase**: `eps`, `eps_eq_eSeq`, `eps_eq_formula`, `eps_pos`, `eps_lt_one`.
* **Down/Up sets and gap spectra**: `downSet`, `upSet`, `downSet_disjoint_upSet`,
  `downSet_union_upSet`, `downSet_infinite`, `upSet_infinite`, `downSeq`, `upSeq`,
  `gapSpectrum`, `gapOccurrences`, `downSpectrum`, `upSpectrum`, `downOccurrences`,
  `upOccurrences`, `mem_gapOccurrences_iff`.

## Source correspondence

* `Manuscript.tex` (`arXiv:2608.19886`):
  * Section 1 (`lines 112–116`): `canonicalSet`, `existsUnique_canonicalRep`, `canonicalIndex`,
    `maxSlowIndex_eq_canonicalIndex_add_one`, `isGoodPair_canonical`, `fibWalk_canonical_succ`,
    `downSet`, `upSet`, `downSeq`, `upSeq`, `gapSpectrum`, `gapOccurrences`, `downSpectrum`,
    `upSpectrum`, `downOccurrences`, `upOccurrences`.
  * Section 2 (`lines 185–207`, Lemma `\label{lem:candidate}`(i)): `eps`, `eps_eq_formula`,
    `canonicalIndex_eq_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_19886

open scoped goldenRatio

/-! ### 1. Canonical representation and Chung–Graham–Spiro theorem -/
section CanonicalRep

/-- The `t`-th canonical block `S_t = {a F_t + b F_{t - 1} | 1 ≤ a ≤ b ≤ F_t}`. -/
def canonicalSet (t : ℕ) : Set ℕ :=
  {n | ∃ a b, 1 ≤ a ∧ a ≤ b ∧ b ≤ Nat.fib t ∧ n = a * Nat.fib t + b * Nat.fib (t - 1)}

theorem canonicalSet_def (t : ℕ) : canonicalSet t =
    {n | ∃ a b, 1 ≤ a ∧ a ≤ b ∧ b ≤ Nat.fib t ∧ n = a * Nat.fib t + b * Nat.fib (t - 1)} := by
  rfl

private lemma one_le_bCand {s n : ℕ} (hn : 1 ≤ n) : 1 ≤ bCand s n := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (0 : ℝ) < φ ^ (-(s : ℤ)) * n := mul_pos (zpow_pos Real.goldenRatio_pos _) hn_pos
  have h2 : 0 ≤ (Nat.fib s : ℝ) * eSeq s n := mul_nonneg (Nat.cast_nonneg _) (eSeq_nonneg _ _)
  exact Int.cast_pos.mp (by rw [bCand_cast_eq]; linarith)

private lemma one_le_aCand_two {n : ℕ} (hn : 2 ≤ n) : 1 ≤ aCand 2 n := by
  have hsqrt : (2 : ℝ) < √5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hphi : (3 / 2 : ℝ) < φ := by rw [Real.goldenRatio]; linarith
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hfloor : (n : ℤ) + 1 ≤ ⌊φ * n⌋ := Int.le_floor.mpr (by push_cast; nlinarith)
  have ha2 : aCand 2 n = ⌊φ * n⌋ - n := by
    simp only [aCand_def, vSeq_def, even_two, ↓reduceIte, Nat.fib_two]; norm_num
  omega

private lemma fib_le_goldenRatio_pow (m : ℕ) : (Nat.fib m : ℝ) ≤ φ ^ m := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => simpa using Real.one_lt_goldenRatio.le
  | more m ih0 ih1 =>
    have hfib : (Nat.fib (m + 2) : ℝ) = Nat.fib m + Nat.fib (m + 1) := by
      exact_mod_cast Nat.fib_add_two
    calc _ ≤ φ ^ m + φ ^ (m + 1) := by linarith
      _ = φ ^ m * φ ^ 2 := by rw [Real.goldenRatio_sq]; ring
      _ = φ ^ (m + 2) := by ring

private lemma lt_fib_add_two (n : ℕ) : n < Nat.fib (n + 2) := by
  rcases lt_or_ge n 4 with hn4 | hn4
  · interval_cases n <;> decide
  · have := Nat.le_fib_self (show 5 ≤ n + 2 by omega); omega

private lemma aCand_le_zero_of_add_three_le {s n : ℕ} (hn : 2 ≤ n) (hs : n + 3 ≤ s) :
    aCand s n ≤ 0 := by
  have hfib_le : (n : ℝ) < φ ^ (s - 1) := by
    have h12 : (n : ℝ) < Nat.fib (s - 1) := by
      exact_mod_cast lt_of_lt_of_le (lt_fib_add_two n) (Nat.fib_mono (by omega))
    linarith [fib_le_goldenRatio_pow (s - 1)]
  have hdiv : φ ^ (1 - (s : ℤ)) * n < 1 := by
    rw [show (1 - (s : ℤ)) = -((s - 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast,
      inv_mul_lt_one₀ (pow_pos Real.goldenRatio_pos _)]
    exact hfib_le
  have hnonneg : 0 ≤ (Nat.fib (s - 1) : ℝ) * eSeq s n :=
    mul_nonneg (Nat.cast_nonneg _) (eSeq_nonneg _ _)
  have hlt : (aCand s n : ℝ) < ((1 : ℤ) : ℝ) := by
    push_cast; linarith [aCand_cast_eq (show 1 ≤ s by omega) n]
  have := Int.cast_lt.mp hlt; omega

private lemma cand_nonpos_above {t n s : ℕ} (ht : 1 ≤ t) (hn : 1 ≤ n)
    (h2 : aCand t n ≤ bCand t n) (h3 : bCand t n ≤ Nat.fib t) (hts : t + 1 ≤ s) :
    aCand s n ≤ 0 ∧ bCand s n ≤ Nat.fib s := by
  induction s, hts using Nat.le_induction with
  | base => rw [aCand_succ t hn, bCand_succ ht hn]; omega
  | succ s _ ih =>
    have hb := one_le_bCand (s := s) hn
    have hrec : (Nat.fib (s + 1) : ℤ) = Nat.fib (s - 1) + Nat.fib s := by
      exact_mod_cast Nat.fib_add_one (by omega)
    rw [aCand_succ s hn, bCand_succ (by omega) hn]; omega

private lemma cand_of_canonical {a b t n : ℕ} (ht : 2 ≤ t) (ha : 1 ≤ a) (hab : a ≤ b)
    (hb : b ≤ Nat.fib t) (hn : n = a * Nat.fib t + b * Nat.fib (t - 1)) :
    (a : ℤ) = aCand t n ∧ (b : ℤ) = bCand t n := by
  let eta : ℝ := φ ^ (-(t : ℤ)) * (φ * b - a)
  have hba_r : (a : ℝ) ≤ b := by exact_mod_cast hab
  have ha1_r : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hbF_r : (b : ℝ) ≤ Nat.fib t := by exact_mod_cast hb
  have hF1_r : (1 : ℝ) ≤ Nat.fib (t - 1) := by exact_mod_cast Nat.fib_pos.mpr (by omega)
  have hmul := goldenRatio_mul_fib_add_fib (show 1 ≤ t by omega)
  have heta_pos : 0 < eta :=
    mul_pos (zpow_pos Real.goldenRatio_pos _) (by nlinarith [Real.one_lt_goldenRatio])
  have heta_lt : eta < 1 := calc
    eta = φ ^ (-(t : ℤ)) * (φ * b - a) := rfl
    _ < φ ^ (-(t : ℤ)) * φ ^ t :=
      mul_lt_mul_of_pos_left (by nlinarith [Real.goldenRatio_pos])
        (zpow_pos Real.goldenRatio_pos _)
    _ = 1 := by
      rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ Real.goldenRatio_ne_zero)]
  have hphi_n :
      φ * n = ((a * Nat.fib (t + 1) + b * Nat.fib t : ℕ) : ℝ) + (-1 : ℝ) ^ t * eta := by
    have hnc : (n : ℝ) = a * Nat.fib t + b * Nat.fib (t - 1) := by exact_mod_cast hn
    have hdiff : φ * (a * Nat.fib t + b * Nat.fib (t - 1)) -
        (a * Nat.fib (t + 1) + b * Nat.fib t) = (-1 : ℝ) ^ t * eta := by
      calc _ = a * (φ * Nat.fib t - Nat.fib (t + 1)) -
            b * (Nat.fib t - φ * Nat.fib (t - 1)) := by ring
        _ = a * ((-1 : ℝ) ^ (t + 1) * φ ^ (-(t : ℤ))) -
              b * ((-1 : ℝ) ^ (t + 1) * φ ^ (1 - (t : ℤ))) := by
            rw [goldenRatio_mul_fib_sub_fib_succ t, fib_sub_goldenRatio_mul_fib (by omega)]
        _ = (-1 : ℝ) ^ t * eta := by
            rw [show (1 - (t : ℤ)) = 1 + (-(t : ℤ)) by ring,
              zpow_add₀ Real.goldenRatio_ne_zero, zpow_one, pow_succ]
            dsimp [eta]; ring
    rw [hnc]; push_cast at hdiff ⊢; linarith
  have hv : vSeq t n = (a * Nat.fib (t + 1) + b * Nat.fib t : ℕ) := by
    have hc : ((a * Nat.fib (t + 1) + b * Nat.fib t : ℕ) : ℝ) =
        ((a * Nat.fib (t + 1) + b * Nat.fib t : ℤ) : ℝ) := by push_cast; rfl
    rw [vSeq_def]; rcases Nat.even_or_odd t with ht_e | ht_o
    · simp only [ht_e, ↓reduceIte, hphi_n, ht_e.neg_one_pow, one_mul, hc, Int.floor_intCast_add,
        Int.floor_eq_zero_iff.mpr ⟨heta_pos.le, heta_lt⟩, add_zero]; push_cast; rfl
    · simp only [Nat.not_even_iff_odd.mpr ht_o, ↓reduceIte, hphi_n, ht_o.neg_one_pow, neg_one_mul,
        ← sub_eq_add_neg, hc, Int.ceil_eq_iff]; push_cast; constructor <;> linarith
  refine unique_cand_sol (show 1 ≤ t by omega) ?_ ?_
  · exact_mod_cast (by linarith : (Nat.fib t : ℕ) * a + Nat.fib (t - 1) * b = n)
  · exact_mod_cast (by rw [mul_comm (Nat.fib (t + 1)), mul_comm (Nat.fib t)]; exact hv.symm)

/-- **Canonical Representation Theorem (Chung–Graham–Spiro)**: unique representation
`n = a * F_t + b * F_{t - 1}` with `t ≥ 2` and `1 ≤ a ≤ b ≤ F_t` for `n ≥ 2`. -/
theorem existsUnique_canonicalRep {n : ℕ} (hn : 2 ≤ n) :
    ∃! x : ℕ × ℕ × ℕ, 2 ≤ x.2.2 ∧ 1 ≤ x.1 ∧ x.1 ≤ x.2.1 ∧ x.2.1 ≤ Nat.fib x.2.2 ∧
      n = x.1 * Nat.fib x.2.2 + x.2.1 * Nat.fib (x.2.2 - 1) := by
  let S : Set ℕ := {s | 2 ≤ s ∧ 1 ≤ aCand s n}
  have hS_ne : S.Nonempty := ⟨2, le_rfl, one_le_aCand_two hn⟩
  have hS_bdd : BddAbove S := ⟨n + 2, fun s (hs : 2 ≤ s ∧ 1 ≤ aCand s n) ↦ by
    by_contra hgt; have := aCand_le_zero_of_add_three_le (s := s) hn (by omega); omega⟩
  set t : ℕ := sSup S; have ht_mem : t ∈ S := Nat.sSup_mem hS_ne hS_bdd
  have ht2 : 2 ≤ t := ht_mem.1; have ha_ge : 1 ≤ aCand t n := ht_mem.2
  have ha1_le : aCand (t + 1) n ≤ 0 := by
    by_contra hgt; have := le_csSup hS_bdd (show t + 1 ∈ S from ⟨by omega, by omega⟩); omega
  have ha2_le : aCand (t + 2) n ≤ 0 := by
    by_contra hgt; have := le_csSup hS_bdd (show t + 2 ∈ S from ⟨by omega, by omega⟩); omega
  have hb_le : bCand t n ≤ Nat.fib t := by have := aCand_succ t (by omega) (n := n); omega
  have ha_le_b : aCand t n ≤ bCand t n := by
    have := aCand_add_two (show 1 ≤ t by omega) (by omega) (n := n); omega
  have hb_ge := one_le_bCand (s := t) (by omega : 1 ≤ n)
  let a : ℕ := (aCand t n).toNat; let b : ℕ := (bCand t n).toNat
  have ha_c : (a : ℤ) = aCand t n := Int.toNat_of_nonneg (by omega)
  have hb_c : (b : ℤ) = bCand t n := Int.toNat_of_nonneg (by omega)
  have ha_1 : 1 ≤ a := by omega
  have hab : a ≤ b := by omega
  have hb_F : b ≤ Nat.fib t := by omega
  have hn_eq : n = a * Nat.fib t + b * Nat.fib (t - 1) := by
    have hsys := fib_aCand_add_fib_bCand (show 1 ≤ t by omega) n; rw [← ha_c, ← hb_c] at hsys
    exact_mod_cast (by linarith : (a : ℤ) * Nat.fib t + b * Nat.fib (t - 1) = n).symm
  refine ⟨(a, b, t), ⟨ht2, ha_1, hab, hb_F, hn_eq⟩, ?_⟩
  rintro ⟨a', b', t'⟩ ⟨ht'2, ha'1, ha'b', hb't', hn'⟩; dsimp only at ht'2 ha'1 ha'b' hb't' hn'
  have hc1 := cand_of_canonical ht2 ha_1 hab hb_F hn_eq
  have hc2 := cand_of_canonical ht'2 ha'1 ha'b' hb't' hn'
  have ht_eq : t' = t := by
    rcases lt_trichotomy t' t with hlt | rfl | hgt
    · have := cand_nonpos_above (n := n) (by omega) (by omega)
        (by rw [← hc2.1, ← hc2.2]; exact_mod_cast ha'b')
        (by rw [← hc2.2]; exact_mod_cast hb't') (by omega : t' + 1 ≤ t); omega
    · rfl
    · have := cand_nonpos_above (n := n) (by omega) (by omega) ha_le_b hb_le
        (by omega : t + 1 ≤ t'); omega
  subst ht_eq
  exact Prod.ext (Int.ofNat.inj (hc2.1.trans hc1.1.symm))
    (Prod.ext (Int.ofNat.inj (hc2.2.trans hc1.2.symm)) rfl)

/-- The unique canonical index `τ(n)` for `n ≥ 2` (and `0` for `n < 2`). -/
noncomputable def canonicalIndex (n : ℕ) : ℕ := sSup {t : ℕ | 2 ≤ t ∧ n ∈ canonicalSet t}

theorem canonicalIndex_def (n : ℕ) :
    canonicalIndex n = sSup {t : ℕ | 2 ≤ t ∧ n ∈ canonicalSet t} := by rfl

/-- The canonical first coefficient `a(n)`. -/
noncomputable def canonicalA (n : ℕ) : ℕ := (aCand (canonicalIndex n) n).toNat

theorem canonicalA_def (n : ℕ) : canonicalA n = (aCand (canonicalIndex n) n).toNat := by rfl

/-- The canonical second coefficient `b(n)`. -/
noncomputable def canonicalB (n : ℕ) : ℕ := (bCand (canonicalIndex n) n).toNat

theorem canonicalB_def (n : ℕ) : canonicalB n = (bCand (canonicalIndex n) n).toNat := by rfl

/-- If `n = a * F_t + b * F_{t - 1}` is a valid canonical representation, then `τ(n) = t`. -/
theorem canonicalIndex_eq_of_rep {n a b t : ℕ} (ht : 2 ≤ t) (ha : 1 ≤ a) (hab : a ≤ b)
    (hb : b ≤ Nat.fib t) (hn : n = a * Nat.fib t + b * Nat.fib (t - 1)) :
    canonicalIndex n = t := by
  have hn2 : 2 ≤ n := by
    have := Nat.fib_pos.mpr (show 0 < t by omega)
    have := Nat.fib_pos.mpr (show 0 < t - 1 by omega); nlinarith
  obtain ⟨⟨a₀, b₀, t₀⟩, h₀, huniq⟩ := existsUnique_canonicalRep hn2
  have ht_eq : t = t₀ :=
    congrArg (fun p : ℕ × ℕ × ℕ ↦ p.2.2) (huniq (a, b, t) ⟨ht, ha, hab, hb, hn⟩)
  have hset : {s : ℕ | 2 ≤ s ∧ n ∈ canonicalSet s} = {t₀} := by
    ext s
    refine ⟨fun ⟨hs2, a', b', ha'1, ha'b', hb's, hns⟩ ↦
      congrArg (fun p : ℕ × ℕ × ℕ ↦ p.2.2) (huniq (a', b', s) ⟨hs2, ha'1, ha'b', hb's, hns⟩), ?_⟩
    rintro rfl; exact ⟨h₀.1, a₀, b₀, h₀.2.1, h₀.2.2.1, h₀.2.2.2.1, h₀.2.2.2.2⟩
  rw [canonicalIndex_def, hset, csSup_singleton, ht_eq]

/-- Lower bound `2 ≤ τ(n)` for `n ≥ 2`. -/
theorem two_le_canonicalIndex {n : ℕ} (hn : 2 ≤ n) : 2 ≤ canonicalIndex n := by
  obtain ⟨⟨a, b, t⟩, ⟨ht, ha, hab, hb, hneq⟩, _⟩ := existsUnique_canonicalRep hn
  rw [canonicalIndex_eq_of_rep ht ha hab hb hneq]; exact ht

/-- Membership characterization of `canonicalSet t` for `t ≥ 2`. -/
theorem mem_canonicalSet_iff {t n : ℕ} (ht : 2 ≤ t) :
    n ∈ canonicalSet t ↔ 2 ≤ n ∧ canonicalIndex n = t := by
  constructor
  · rintro ⟨a, b, ha, hab, hb, hneq⟩
    have := Nat.fib_pos.mpr (show 0 < t by omega)
    have := Nat.fib_pos.mpr (show 0 < t - 1 by omega)
    exact ⟨by nlinarith, canonicalIndex_eq_of_rep ht ha hab hb hneq⟩
  · rintro ⟨hn2, rfl⟩
    obtain ⟨⟨a, b, t₀⟩, ⟨ht₀, ha, hab, hb, hneq⟩, _⟩ := existsUnique_canonicalRep hn2
    rw [canonicalIndex_eq_of_rep ht₀ ha hab hb hneq]; exact ⟨a, b, ha, hab, hb, hneq⟩

/-- Candidate-solver characterization of the canonical index: for `2 ≤ s` and `2 ≤ n`,
`τ(n) = s ↔ 1 ≤ a_s(n) ≤ b_s(n) ≤ F_s`. -/
theorem canonicalIndex_eq_iff {s n : ℕ} (hs : 2 ≤ s) (hn : 2 ≤ n) :
    canonicalIndex n = s ↔ 1 ≤ aCand s n ∧ aCand s n ≤ bCand s n ∧ bCand s n ≤ Nat.fib s := by
  constructor
  · rintro rfl
    obtain ⟨⟨a, b, t⟩, ⟨ht, ha, hab, hb, hneq⟩, _⟩ := existsUnique_canonicalRep hn
    rw [canonicalIndex_eq_of_rep ht ha hab hb hneq]
    have hc := cand_of_canonical ht ha hab hb hneq; rw [← hc.1, ← hc.2]
    exact ⟨by omega, by omega, by omega⟩
  · rintro ⟨h1, h2, h3⟩
    let a : ℕ := (aCand s n).toNat; let b : ℕ := (bCand s n).toNat
    have ha_c : (a : ℤ) = aCand s n := Int.toNat_of_nonneg (by omega)
    have hb_c : (b : ℤ) = bCand s n := Int.toNat_of_nonneg (by omega)
    have hn_eq : n = a * Nat.fib s + b * Nat.fib (s - 1) := by
      have hsys := fib_aCand_add_fib_bCand (show 1 ≤ s by omega) n
      rw [← ha_c, ← hb_c] at hsys
      exact_mod_cast (by linarith : (a : ℤ) * Nat.fib s + b * Nat.fib (s - 1) = n).symm
    exact canonicalIndex_eq_of_rep hs (by omega) (by omega) (by omega) hn_eq

/-- Equality `(canonicalA n : ℤ) = aCand (canonicalIndex n) n` for `n ≥ 2`. -/
theorem canonicalA_eq_aCand {n : ℕ} (hn : 2 ≤ n) :
    (canonicalA n : ℤ) = aCand (canonicalIndex n) n := by
  have := (canonicalIndex_eq_iff (two_le_canonicalIndex hn) hn).mp rfl
  rw [canonicalA_def]; exact Int.toNat_of_nonneg (by omega)

/-- Equality `(canonicalB n : ℤ) = bCand (canonicalIndex n) n` for `n ≥ 2`. -/
theorem canonicalB_eq_bCand {n : ℕ} (hn : 2 ≤ n) :
    (canonicalB n : ℤ) = bCand (canonicalIndex n) n := by
  have := (canonicalIndex_eq_iff (two_le_canonicalIndex hn) hn).mp rfl
  rw [canonicalB_def]; exact Int.toNat_of_nonneg (by omega)

/-- Bounds and representation identity for `(canonicalA n, canonicalB n)` for `n ≥ 2`. -/
theorem canonicalRep_spec {n : ℕ} (hn : 2 ≤ n) :
    1 ≤ canonicalA n ∧ canonicalA n ≤ canonicalB n ∧ canonicalB n ≤ Nat.fib (canonicalIndex n) ∧
      n = canonicalA n * Nat.fib (canonicalIndex n) +
        canonicalB n * Nat.fib (canonicalIndex n - 1) := by
  have h := (canonicalIndex_eq_iff (two_le_canonicalIndex hn) hn).mp rfl
  have hsys := fib_aCand_add_fib_bCand (show 1 ≤ canonicalIndex n by
    have := two_le_canonicalIndex hn; omega) n
  rw [← canonicalA_eq_aCand hn, ← canonicalB_eq_bCand hn] at hsys h
  exact ⟨by omega, by omega, by omega, by exact_mod_cast (by linarith :
    (canonicalA n : ℤ) * Nat.fib (canonicalIndex n) +
      canonicalB n * Nat.fib (canonicalIndex n - 1) = n).symm⟩

/-- For `t ≥ 2`, `F_{t + 1} ∈ canonicalSet t`. -/
theorem fib_succ_mem_canonicalSet {t : ℕ} (ht : 2 ≤ t) : Nat.fib (t + 1) ∈ canonicalSet t := by
  refine ⟨1, 1, le_rfl, le_rfl, Nat.fib_pos.mpr (by omega), ?_⟩
  rw [one_mul, one_mul, Nat.fib_add_one (by omega), add_comm]

private lemma fib_shift_add {t : ℕ} (ht : 1 ≤ t) (k : ℕ) :
    Nat.fib (t + k) = Nat.fib (t - 1) * Nat.fib k + Nat.fib t * Nat.fib (k + 1) := by
  have h := Nat.fib_add (t - 1) k
  rwa [show t - 1 + k + 1 = t + k by omega, show t - 1 + 1 = t by omega] at h

private lemma fibWalk_shift_decomp {a₁ a₂ t k : ℕ} (ht : 2 ≤ t) :
    a₁ * Nat.fib (t + k) + a₂ * Nat.fib (t + (k + 1)) =
      (a₁ * Nat.fib (k + 1) + a₂ * Nat.fib (k + 2)) * Nat.fib t +
        (a₁ * Nat.fib k + a₂ * Nat.fib (k + 1)) * Nat.fib (t - 1) := by
  rw [fib_shift_add (by omega) k, fib_shift_add (by omega) (k + 1)]; ring

/-- **Chung–Graham–Spiro Maximal Index Theorem**: for `n ≥ 2`, `s(n) = τ(n) + 1`. -/
theorem maxSlowIndex_eq_canonicalIndex_add_one {n : ℕ} (hn : 2 ≤ n) :
    maxSlowIndex n = canonicalIndex n + 1 := by
  obtain ⟨ha1, _, _, hn_eq⟩ := canonicalRep_spec hn
  have ht := two_le_canonicalIndex hn
  have hwalk_eq : fibWalk (canonicalB n) (canonicalA n) (canonicalIndex n + 1) = n := by
    rw [fibWalk_eq_fib_linear (by omega),
      show canonicalIndex n + 1 - 2 = canonicalIndex n - 1 by omega, Nat.add_sub_cancel]; linarith
  have hw_idx : walkMaxIndex n (canonicalB n) (canonicalA n) = ↑(canonicalIndex n + 1) :=
    walkMaxIndex_eq_of_two_le (by omega) ha1 (by omega) hwalk_eq
  refine le_antisymm ?_ ?_
  · rw [maxSlowIndex_def]
    refine csSup_le ⟨canonicalIndex n + 1, canonicalB n, canonicalA n, by omega, ha1, hw_idx⟩ ?_
    rintro s ⟨a₁, a₂, ha₁, ha₂, hs⟩
    obtain ⟨_, hsn, _⟩ := fibWalk_of_walkMaxIndex_eq_coe ha₁ ha₂ hs
    by_contra hgt
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (show canonicalIndex n + 2 ≤ s by omega)
    let A := a₁ * Nat.fib (k + 1) + a₂ * Nat.fib (k + 2)
    let B := a₁ * Nat.fib k + a₂ * Nat.fib (k + 1)
    have hAB_eq : n = A * Nat.fib (canonicalIndex n) + B * Nat.fib (canonicalIndex n - 1) := by
      conv_lhs => rw [← hsn]
      rw [fibWalk_eq_fib_linear (by omega), show s = canonicalIndex n + 2 + k by omega,
        show canonicalIndex n + 2 + k - 2 = canonicalIndex n + k by omega,
        show canonicalIndex n + 2 + k - 1 = canonicalIndex n + (k + 1) by omega,
        fibWalk_shift_decomp ht]
    have hB_lt_A : B < A := by
      cases k with
      | zero => dsimp [A, B]; simp; omega
      | succ k' =>
        have := Nat.fib_le_fib_succ (n := k' + 1)
        have := Nat.fib_lt_fib_succ (show 2 ≤ k' + 2 by omega); dsimp [A, B]; nlinarith
    have hB_pos : 1 ≤ B := by
      have := Nat.fib_pos.mpr (show 0 < k + 1 by omega); dsimp [B]; nlinarith
    have hlin_z : ((A : ℤ) - canonicalA n) * Nat.fib (canonicalIndex n) =
        ((canonicalB n : ℤ) - B) * Nat.fib (canonicalIndex n - 1) := by
      have hz1 : (n : ℤ) = (canonicalA n : ℤ) * Nat.fib (canonicalIndex n) +
          canonicalB n * Nat.fib (canonicalIndex n - 1) := by exact_mod_cast hn_eq
      have hz2 : (n : ℤ) = (A : ℤ) * Nat.fib (canonicalIndex n) +
          B * Nat.fib (canonicalIndex n - 1) := by exact_mod_cast hAB_eq
      linarith
    have hcop : IsCoprime (Nat.fib (canonicalIndex n) : ℤ)
        (Nat.fib (canonicalIndex n - 1) : ℤ) := by
      have hc := Nat.fib_coprime_fib_succ (canonicalIndex n - 1)
      rw [show canonicalIndex n - 1 + 1 = canonicalIndex n by omega] at hc
      exact Nat.isCoprime_iff_coprime.mpr hc.symm
    have hdvd : (Nat.fib (canonicalIndex n) : ℤ) ∣ (canonicalB n : ℤ) - B :=
      hcop.dvd_of_dvd_mul_right ⟨(A : ℤ) - canonicalA n, by linarith⟩
    rcases lt_trichotomy B (canonicalB n) with hlt | heq | hgt'
    · have := Int.le_of_dvd (by omega : 0 < (canonicalB n : ℤ) - B) hdvd; omega
    · have hzero : ((A : ℤ) - canonicalA n) * Nat.fib (canonicalIndex n) = 0 := by
        rw [hlin_z, heq, sub_self, zero_mul]
      have hf_ne : (Nat.fib (canonicalIndex n) : ℤ) ≠ 0 := by
        exact_mod_cast (Nat.fib_pos.mpr (by omega)).ne'
      have := sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right hf_ne); omega
    · have hf1 : (0 : ℤ) < Nat.fib (canonicalIndex n - 1) := by
        exact_mod_cast Nat.fib_pos.mpr (by omega)
      have hf_pos : (0 : ℤ) < Nat.fib (canonicalIndex n) := by
        exact_mod_cast Nat.fib_pos.mpr (by omega)
      have hneg : ((A : ℤ) - canonicalA n) * Nat.fib (canonicalIndex n) < 0 := by
        rw [hlin_z]; exact mul_neg_of_neg_of_pos (by omega) hf1
      rcases le_or_gt 0 ((A : ℤ) - canonicalA n) with hnn | hlt'
      · exact absurd (mul_nonneg hnn hf_pos.le) hneg.not_ge
      · omega
  · have hle := walkMaxIndex_le_maxSlowIndex (n := n) (show 1 ≤ canonicalB n by omega) ha1
    rw [hw_idx] at hle; exact WithBot.coe_le_coe.mp hle

/-- The canonical initial pair `(canonicalB n, canonicalA n)` is `n`-good for every `n ≥ 2`. -/
theorem isGoodPair_canonical {n : ℕ} (hn : 2 ≤ n) :
    IsGoodPair n (canonicalB n) (canonicalA n) := by
  obtain ⟨ha1, _, _, hn_eq⟩ := canonicalRep_spec hn
  have ht := two_le_canonicalIndex hn
  have hwalk_eq : fibWalk (canonicalB n) (canonicalA n) (canonicalIndex n + 1) = n := by
    rw [fibWalk_eq_fib_linear (by omega),
      show canonicalIndex n + 1 - 2 = canonicalIndex n - 1 by omega, Nat.add_sub_cancel]; linarith
  rw [isGoodPair_iff]
  refine ⟨by omega, ha1, ?_⟩
  rw [walkMaxIndex_eq_of_two_le (by omega) ha1 (by omega) hwalk_eq,
    maxSlowIndex_eq_canonicalIndex_add_one hn]

/-- The term after `n` in the canonical slow walk is `⌊φ n⌋` (even `τ(n)`) or `⌈φ n⌉` (odd). -/
theorem fibWalk_canonical_succ {n : ℕ} (hn : 2 ≤ n) :
    (fibWalk (canonicalB n) (canonicalA n) (canonicalIndex n + 2) : ℤ) =
      if Even (canonicalIndex n) then ⌊Real.goldenRatio * n⌋ else ⌈Real.goldenRatio * n⌉ := by
  have ht := two_le_canonicalIndex hn
  have hwalk : fibWalk (canonicalB n) (canonicalA n) (canonicalIndex n + 2) =
      Nat.fib (canonicalIndex n + 1) * canonicalA n +
        Nat.fib (canonicalIndex n) * canonicalB n := by
    rw [fibWalk_eq_fib_linear (by omega), Nat.add_sub_cancel,
      show canonicalIndex n + 2 - 1 = canonicalIndex n + 1 by omega]; ring
  have hsys := fib_succ_aCand_add_fib_bCand (show 1 ≤ canonicalIndex n by omega) n
  rw [← canonicalA_eq_aCand hn, ← canonicalB_eq_bCand hn] at hsys
  rw [hwalk, ← vSeq_def]; exact_mod_cast hsys

/-- Canonical phase `ε_n` for `n ≥ 2`: `δ_n` if `τ(n)` is even and `1 - δ_n` if odd. -/
noncomputable def eps (n : ℕ) : ℝ := if Even (canonicalIndex n) then delta n else 1 - delta n

theorem eps_def (n : ℕ) :
    eps n = if Even (canonicalIndex n) then delta n else 1 - delta n := by rfl

/-- Equivalence `eps n = e_{τ(n)}(n)` for `n ≥ 2`. -/
theorem eps_eq_eSeq {n : ℕ} (hn : 2 ≤ n) : eps n = eSeq (canonicalIndex n) n := by
  have hn1 : 1 ≤ n := by omega
  rw [eps_def]; split_ifs with he
  · exact (eSeq_even he n).symm
  · exact (eSeq_odd (Nat.not_even_iff_odd.mp he) hn1).symm

/-- Formula `ε_n = φ ^ (-τ(n)) * (φ * b(n) - a(n))` for `n ≥ 2`. -/
theorem eps_eq_formula {n : ℕ} (hn : 2 ≤ n) :
    eps n = Real.goldenRatio ^ (-(canonicalIndex n : ℤ)) *
      (Real.goldenRatio * canonicalB n - canonicalA n) := by
  have ht := two_le_canonicalIndex hn
  have hsub := phi_mul_bCand_sub_aCand (show 1 ≤ canonicalIndex n by omega) n
  rw [← canonicalA_eq_aCand hn, ← canonicalB_eq_bCand hn] at hsub; push_cast at hsub
  rw [eps_eq_eSeq hn, hsub, zpow_neg, zpow_natCast,
    inv_mul_cancel_left₀ (pow_ne_zero _ Real.goldenRatio_ne_zero)]

/-- Positivity `0 < ε_n` for `n ≥ 2`. -/
theorem eps_pos {n : ℕ} (hn : 2 ≤ n) : 0 < eps n := by
  rw [eps_eq_eSeq hn]; exact eSeq_pos_of_pos _ (by omega)

/-- Strict upper bound `ε_n < 1` for `n ≥ 2`. -/
theorem eps_lt_one {n : ℕ} (hn : 2 ≤ n) : eps n < 1 := by
  rw [eps_eq_eSeq hn]; exact eSeq_lt_one _ _

end CanonicalRep

/-! ### 2. Down/Up sets, gap spectra, and refined occurrence sets -/
section Spectra

/-- The set `D = {n ≥ 2 | Even (τ(n))}` of down-integers. -/
def downSet : Set ℕ := {n | 2 ≤ n ∧ Even (canonicalIndex n)}

theorem downSet_def : downSet = {n | 2 ≤ n ∧ Even (canonicalIndex n)} := by rfl

@[simp] theorem mem_downSet_iff {n : ℕ} :
    n ∈ downSet ↔ 2 ≤ n ∧ Even (canonicalIndex n) := by rfl

/-- The set `U = {n ≥ 2 | Odd (τ(n))}` of up-integers. -/
def upSet : Set ℕ := {n | 2 ≤ n ∧ Odd (canonicalIndex n)}

theorem upSet_def : upSet = {n | 2 ≤ n ∧ Odd (canonicalIndex n)} := by rfl

@[simp] theorem mem_upSet_iff {n : ℕ} : n ∈ upSet ↔ 2 ≤ n ∧ Odd (canonicalIndex n) := by rfl

/-- Canonical phase on down-integers: `ε_n = δ_n` for `n ∈ D`. -/
theorem eps_eq_delta_of_mem_downSet {n : ℕ} (hn : n ∈ downSet) : eps n = delta n := by
  simp [eps_def, hn.2]

/-- Canonical phase on up-integers: `ε_n = 1 - δ_n` for `n ∈ U`. -/
theorem eps_eq_one_sub_delta_of_mem_upSet {n : ℕ} (hn : n ∈ upSet) : eps n = 1 - delta n := by
  simp [eps_def, Nat.not_even_iff_odd.mpr hn.2]

/-- `D` and `U` are disjoint. -/
theorem downSet_disjoint_upSet : Disjoint downSet upSet :=
  Set.disjoint_left.mpr fun _ hnD hnU ↦ Nat.not_even_iff_odd.mpr hnU.2 hnD.2

/-- Partition `D ∪ U = {n | 2 ≤ n}`. -/
theorem downSet_union_upSet : downSet ∪ upSet = Set.Ici 2 := by
  ext n; simp only [Set.mem_union, mem_downSet_iff, mem_upSet_iff, Set.mem_Ici]
  rcases Nat.even_or_odd (canonicalIndex n) with h | h <;> tauto

/-- For `n ≥ 2`, `n ∉ downSet ↔ n ∈ upSet`. -/
theorem notMem_downSet_iff {n : ℕ} (hn : 2 ≤ n) : n ∉ downSet ↔ n ∈ upSet := by
  simp [hn, Nat.not_even_iff_odd]

/-- For `n ≥ 2`, `n ∉ upSet ↔ n ∈ downSet`. -/
theorem notMem_upSet_iff {n : ℕ} (hn : 2 ≤ n) : n ∉ upSet ↔ n ∈ downSet := by
  simp [hn, Nat.not_odd_iff_even]

private lemma fib_parity_infinite {S : Set ℕ} (offset : ℕ) (hoff : 1 ≤ offset)
    (h : ∀ M : ℕ, Nat.fib (2 * M + offset + 1) ∈ S) : S.Infinite :=
  Set.infinite_of_not_bddAbove fun ⟨M, hM⟩ ↦ by
    have hle := hM (h M)
    have hbig := lt_fib_add_two (2 * M + offset - 1)
    rw [show 2 * M + offset - 1 + 2 = 2 * M + offset + 1 by omega] at hbig; omega

/-- `D` is infinite. -/
theorem downSet_infinite : downSet.Infinite := fib_parity_infinite 2 (by decide) fun M ↦ by
  have hc := (mem_canonicalSet_iff (t := 2 * M + 2) (by omega)).mp
    (fib_succ_mem_canonicalSet (t := 2 * M + 2) (by omega))
  exact ⟨hc.1, by rw [hc.2]; exact ⟨M + 1, by ring⟩⟩

/-- `U` is infinite. -/
theorem upSet_infinite : upSet.Infinite := fib_parity_infinite 3 (by decide) fun M ↦ by
  have hc := (mem_canonicalSet_iff (t := 2 * M + 3) (by omega)).mp
    (fib_succ_mem_canonicalSet (t := 2 * M + 3) (by omega))
  exact ⟨hc.1, by rw [hc.2]; exact ⟨M + 1, by ring⟩⟩

private lemma guarded_nth_strictMono {S : Set ℕ} (hS : S.Infinite) (h2 : ∀ x ∈ S, 2 ≤ x) :
    StrictMono (fun k ↦ if 1 ≤ k then Nat.nth (· ∈ S) (k - 1) else 0) := fun a b hab ↦ by
  rcases eq_or_ne a 0 with rfl | ha0
  · have hb1 : 1 ≤ b := by omega
    simp only [show ¬(1 ≤ (0 : ℕ)) by omega, ↓reduceIte, hb1]
    exact lt_of_lt_of_le (by decide : 0 < 2) (h2 _ (Nat.nth_mem_of_infinite hS (b - 1)))
  · have ha1 : 1 ≤ a := by omega
    have hb1 : 1 ≤ b := by omega
    simp only [ha1, hb1, ↓reduceIte]; exact (Nat.nth_lt_nth hS).mpr (by omega)

/-- `1`-indexed enumeration `d_k` of `D`. -/
noncomputable def downSeq (k : ℕ) : ℕ := if 1 ≤ k then Nat.nth (· ∈ downSet) (k - 1) else 0

theorem downSeq_def (k : ℕ) :
    downSeq k = if 1 ≤ k then Nat.nth (· ∈ downSet) (k - 1) else 0 := by rfl

@[simp] theorem downSeq_zero : downSeq 0 = 0 := by rfl

/-- Value `downSeq k = Nat.nth (· ∈ D) (k - 1)` for `1 ≤ k`. -/
theorem downSeq_eq_nth {k : ℕ} (hk : 1 ≤ k) : downSeq k = Nat.nth (· ∈ downSet) (k - 1) := by
  simp [downSeq_def, hk]

/-- Membership `downSeq k ∈ D` for `1 ≤ k`. -/
theorem downSeq_mem {k : ℕ} (hk : 1 ≤ k) : downSeq k ∈ downSet :=
  downSeq_eq_nth hk ▸ Nat.nth_mem_of_infinite downSet_infinite (k - 1)

/-- Strict monotonicity of `downSeq`. -/
theorem downSeq_strictMono : StrictMono downSeq :=
  guarded_nth_strictMono downSet_infinite fun _ h ↦ h.1

/-- `1`-indexed enumeration `u_k` of `U`. -/
noncomputable def upSeq (k : ℕ) : ℕ := if 1 ≤ k then Nat.nth (· ∈ upSet) (k - 1) else 0

theorem upSeq_def (k : ℕ) :
    upSeq k = if 1 ≤ k then Nat.nth (· ∈ upSet) (k - 1) else 0 := by rfl

@[simp] theorem upSeq_zero : upSeq 0 = 0 := by rfl

/-- Value `upSeq k = Nat.nth (· ∈ U) (k - 1)` for `1 ≤ k`. -/
theorem upSeq_eq_nth {k : ℕ} (hk : 1 ≤ k) : upSeq k = Nat.nth (· ∈ upSet) (k - 1) := by
  simp [upSeq_def, hk]

/-- Membership `upSeq k ∈ U` for `1 ≤ k`. -/
theorem upSeq_mem {k : ℕ} (hk : 1 ≤ k) : upSeq k ∈ upSet :=
  upSeq_eq_nth hk ▸ Nat.nth_mem_of_infinite upSet_infinite (k - 1)

/-- Strict monotonicity of `upSeq`. -/
theorem upSeq_strictMono : StrictMono upSeq :=
  guarded_nth_strictMono upSet_infinite fun _ h ↦ h.1

/-- The `ℓ`-th gap spectrum of `E ⊆ ℕ` (`1 ≤ ℓ`). -/
noncomputable def gapSpectrum (E : Set ℕ) (ℓ : ℕ) : Set ℕ :=
  {m | 1 ≤ ℓ ∧ ∃ k : ℕ, (∀ hf : E.Finite, k + ℓ < hf.toFinset.card) ∧
    Nat.nth (· ∈ E) (k + ℓ) - Nat.nth (· ∈ E) k = m}

theorem gapSpectrum_def (E : Set ℕ) (ℓ : ℕ) :
    gapSpectrum E ℓ = {m | 1 ≤ ℓ ∧ ∃ k : ℕ, (∀ hf : E.Finite, k + ℓ < hf.toFinset.card) ∧
      Nat.nth (· ∈ E) (k + ℓ) - Nat.nth (· ∈ E) k = m} := by rfl

/-- Refined occurrence set of `ℓ`-th gaps equal to `m` in `E ⊆ ℕ`. -/
noncomputable def gapOccurrences (E : Set ℕ) (ℓ m : ℕ) : Set ℕ :=
  {n | 1 ≤ ℓ ∧ 1 ≤ m ∧ ∃ k : ℕ, (∀ hf : E.Finite, k + ℓ < hf.toFinset.card) ∧
    Nat.nth (· ∈ E) k = n ∧ Nat.nth (· ∈ E) (k + ℓ) - Nat.nth (· ∈ E) k = m}

theorem gapOccurrences_def (E : Set ℕ) (ℓ m : ℕ) :
    gapOccurrences E ℓ m = {n | 1 ≤ ℓ ∧ 1 ≤ m ∧ ∃ k : ℕ,
      (∀ hf : E.Finite, k + ℓ < hf.toFinset.card) ∧
      Nat.nth (· ∈ E) k = n ∧ Nat.nth (· ∈ E) (k + ℓ) - Nat.nth (· ∈ E) k = m} := by rfl

/-- The `ℓ`-th gap spectrum `D_ℓ` of `downSet`. -/
noncomputable def downSpectrum (ℓ : ℕ) : Set ℕ := gapSpectrum downSet ℓ

theorem downSpectrum_def (ℓ : ℕ) : downSpectrum ℓ = gapSpectrum downSet ℓ := by rfl

/-- The `ℓ`-th gap spectrum `U_ℓ` of `upSet`. -/
noncomputable def upSpectrum (ℓ : ℕ) : Set ℕ := gapSpectrum upSet ℓ

theorem upSpectrum_def (ℓ : ℕ) : upSpectrum ℓ = gapSpectrum upSet ℓ := by rfl

/-- The refined occurrence set `D_ℓ(m)` of `downSet`. -/
noncomputable def downOccurrences (ℓ m : ℕ) : Set ℕ := gapOccurrences downSet ℓ m

theorem downOccurrences_def (ℓ m : ℕ) : downOccurrences ℓ m = gapOccurrences downSet ℓ m := by rfl

/-- The refined occurrence set `U_ℓ(m)` of `upSet`. -/
noncomputable def upOccurrences (ℓ m : ℕ) : Set ℕ := gapOccurrences upSet ℓ m

theorem upOccurrences_def (ℓ m : ℕ) : upOccurrences ℓ m = gapOccurrences upSet ℓ m := by rfl

/-- `1`-indexed sequence characterization of `D_ℓ`: `m ∈ D_ℓ ↔ ∃ k ≥ 1, d_{k + ℓ} - d_k = m`. -/
theorem mem_downSpectrum_iff {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) :
    m ∈ downSpectrum ℓ ↔ ∃ k ≥ 1, downSeq (k + ℓ) - downSeq k = m := by
  rw [downSpectrum_def, gapSpectrum_def]; simp only [Set.mem_ofPred_eq, hℓ, true_and]
  constructor
  · rintro ⟨k, _, hk⟩
    refine ⟨k + 1, by omega, ?_⟩
    rw [downSeq_eq_nth (by omega), downSeq_eq_nth (by omega)]
    simpa [Nat.add_right_comm] using hk
  · rintro ⟨k, hk, hdiff⟩
    refine ⟨k - 1, fun hf ↦ absurd hf downSet_infinite, ?_⟩
    rw [downSeq_eq_nth (by omega), downSeq_eq_nth hk] at hdiff
    rwa [show k + ℓ - 1 = k - 1 + ℓ by omega] at hdiff

/-- `1`-indexed sequence characterization of `U_ℓ`: `m ∈ U_ℓ ↔ ∃ k ≥ 1, u_{k + ℓ} - u_k = m`. -/
theorem mem_upSpectrum_iff {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) :
    m ∈ upSpectrum ℓ ↔ ∃ k ≥ 1, upSeq (k + ℓ) - upSeq k = m := by
  rw [upSpectrum_def, gapSpectrum_def]; simp only [Set.mem_ofPred_eq, hℓ, true_and]
  constructor
  · rintro ⟨k, _, hk⟩
    refine ⟨k + 1, by omega, ?_⟩
    rw [upSeq_eq_nth (by omega), upSeq_eq_nth (by omega)]
    simpa [Nat.add_right_comm] using hk
  · rintro ⟨k, hk, hdiff⟩
    refine ⟨k - 1, fun hf ↦ absurd hf upSet_infinite, ?_⟩
    rw [upSeq_eq_nth (by omega), upSeq_eq_nth hk] at hdiff
    rwa [show k + ℓ - 1 = k - 1 + ℓ by omega] at hdiff

/-- `1`-indexed sequence characterization of `D_ℓ(m)`. -/
theorem mem_downOccurrences_iff_seq {ℓ m n : ℕ} (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) :
    n ∈ downOccurrences ℓ m ↔ ∃ k ≥ 1, downSeq k = n ∧ downSeq (k + ℓ) - downSeq k = m := by
  rw [downOccurrences_def, gapOccurrences_def]
  simp only [Set.mem_ofPred_eq, hℓ, hm, true_and]
  constructor
  · rintro ⟨k, _, hk1, hk2⟩
    refine ⟨k + 1, by omega, ?_, ?_⟩
    · rw [downSeq_eq_nth (by omega)]; simpa using hk1
    · rw [downSeq_eq_nth (by omega), downSeq_eq_nth (by omega)]
      simpa [Nat.add_right_comm] using hk2
  · rintro ⟨k, hk, hk1, hk2⟩
    refine ⟨k - 1, fun hf ↦ absurd hf downSet_infinite, ?_, ?_⟩
    · rwa [downSeq_eq_nth hk] at hk1
    · rw [downSeq_eq_nth (by omega), downSeq_eq_nth hk] at hk2
      rwa [show k + ℓ - 1 = k - 1 + ℓ by omega] at hk2

/-- `1`-indexed sequence characterization of `U_ℓ(m)`. -/
theorem mem_upOccurrences_iff_seq {ℓ m n : ℕ} (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) :
    n ∈ upOccurrences ℓ m ↔ ∃ k ≥ 1, upSeq k = n ∧ upSeq (k + ℓ) - upSeq k = m := by
  rw [upOccurrences_def, gapOccurrences_def]
  simp only [Set.mem_ofPred_eq, hℓ, hm, true_and]
  constructor
  · rintro ⟨k, _, hk1, hk2⟩
    refine ⟨k + 1, by omega, ?_, ?_⟩
    · rw [upSeq_eq_nth (by omega)]; simpa using hk1
    · rw [upSeq_eq_nth (by omega), upSeq_eq_nth (by omega)]
      simpa [Nat.add_right_comm] using hk2
  · rintro ⟨k, hk, hk1, hk2⟩
    refine ⟨k - 1, fun hf ↦ absurd hf upSet_infinite, ?_, ?_⟩
    · rwa [upSeq_eq_nth hk] at hk1
    · rw [upSeq_eq_nth (by omega), upSeq_eq_nth hk] at hk2
      rwa [show k + ℓ - 1 = k - 1 + ℓ by omega] at hk2

/-- Interval-counting characterization of `gapOccurrences E ℓ m` for infinite `E ⊆ ℕ`. -/
theorem mem_gapOccurrences_iff {E : Set ℕ} (hE : E.Infinite) {ℓ m n : ℕ}
    (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) :
    n ∈ gapOccurrences E ℓ m ↔ n ∈ E ∧ n + m ∈ E ∧ (E ∩ Set.Icc n (n + m)).ncard = ℓ + 1 := by
  let e : ℕ → ℕ := Nat.nth (· ∈ E)
  have hm_e : StrictMono e := Nat.nth_strictMono hE
  have hr_e : Set.range e = E := Nat.range_nth_of_infinite hE
  have hi_eq : ∀ {a b : ℕ}, E ∩ Set.Icc (e a) (e b) = e '' Set.Icc a b := by
    intro a b; ext x; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_image]
    refine ⟨fun ⟨hxE, hxa, hxb⟩ ↦ ?_, fun ⟨j, ⟨haj, hjb⟩, hj⟩ ↦
      ⟨hj ▸ hr_e ▸ ⟨j, rfl⟩, hj ▸ hm_e.monotone haj, hj ▸ hm_e.monotone hjb⟩⟩
    rcases hr_e.symm ▸ hxE with ⟨j, hj⟩; rw [← hj] at hxa hxb
    exact ⟨j, ⟨(Nat.nth_le_nth hE).mp hxa, (Nat.nth_le_nth hE).mp hxb⟩, hj⟩
  have hnc : ∀ {a b : ℕ}, (Set.Icc a b).ncard = b + 1 - a := fun {a b} ↦ by
    rw [← Finset.coe_Icc a b, Set.ncard_coe_finset, Nat.card_Icc]
  constructor
  · rintro ⟨_, _, k, _, hk_eq, hdiff⟩
    change e k = n at hk_eq; change e (k + ℓ) - e k = m at hdiff; subst hk_eq
    have hlt : e k < e (k + ℓ) := hm_e (by omega)
    have hadd : e k + m = e (k + ℓ) := by omega
    refine ⟨hr_e ▸ ⟨k, rfl⟩, hadd ▸ hr_e ▸ ⟨k + ℓ, rfl⟩, ?_⟩
    rw [hadd, hi_eq, Set.ncard_image_of_injective _ hm_e.injective, hnc]; omega
  · rintro ⟨hnE, hnmE, hcard⟩
    rcases hr_e.symm ▸ hnE with ⟨k, rfl⟩; rcases hr_e.symm ▸ hnmE with ⟨k', hk'⟩
    have hlt_idx : k < k' := hm_e.lt_iff_lt.mp (by rw [hk']; omega)
    rw [← hk', hi_eq, Set.ncard_image_of_injective _ hm_e.injective, hnc] at hcard
    refine ⟨hℓ, hm, k, fun hf ↦ absurd hf hE, rfl, ?_⟩
    change e (k + ℓ) - e k = m; rw [show k + ℓ = k' by omega, hk']; omega

/-- Interval-counting characterization of `D_ℓ(m)`. -/
theorem mem_downOccurrences_iff {ℓ m n : ℕ} (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) :
    n ∈ downOccurrences ℓ m ↔
      n ∈ downSet ∧ n + m ∈ downSet ∧ (downSet ∩ Set.Icc n (n + m)).ncard = ℓ + 1 :=
  mem_gapOccurrences_iff downSet_infinite hℓ hm

/-- Interval-counting characterization of `U_ℓ(m)`. -/
theorem mem_upOccurrences_iff {ℓ m n : ℕ} (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) :
    n ∈ upOccurrences ℓ m ↔
      n ∈ upSet ∧ n + m ∈ upSet ∧ (upSet ∩ Set.Icc n (n + m)).ncard = ℓ + 1 :=
  mem_gapOccurrences_iff upSet_infinite hℓ hm

/-- Relation between `D_ℓ` and `D_ℓ(m)`: `m ∈ D_ℓ ↔ (D_ℓ(m)).Nonempty` for `ℓ ≥ 1`, `m ≥ 1`. -/
theorem mem_downSpectrum_iff_nonempty {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) :
    m ∈ downSpectrum ℓ ↔ (downOccurrences ℓ m).Nonempty := by
  rw [mem_downSpectrum_iff hℓ]; constructor
  · rintro ⟨k, hk, hdiff⟩
    exact ⟨downSeq k, (mem_downOccurrences_iff_seq hℓ hm).mpr ⟨k, hk, rfl, hdiff⟩⟩
  · rintro ⟨n, hn⟩; obtain ⟨k, hk, _, hdiff⟩ := (mem_downOccurrences_iff_seq hℓ hm).mp hn
    exact ⟨k, hk, hdiff⟩

/-- Relation between `U_ℓ` and `U_ℓ(m)`: `m ∈ U_ℓ ↔ (U_ℓ(m)).Nonempty` for `ℓ ≥ 1`, `m ≥ 1`. -/
theorem mem_upSpectrum_iff_nonempty {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) :
    m ∈ upSpectrum ℓ ↔ (upOccurrences ℓ m).Nonempty := by
  rw [mem_upSpectrum_iff hℓ]; constructor
  · rintro ⟨k, hk, hdiff⟩
    exact ⟨upSeq k, (mem_upOccurrences_iff_seq hℓ hm).mpr ⟨k, hk, rfl, hdiff⟩⟩
  · rintro ⟨n, hn⟩; obtain ⟨k, hk, _, hdiff⟩ := (mem_upOccurrences_iff_seq hℓ hm).mp hn
    exact ⟨k, hk, hdiff⟩

end Spectra

end Papers.arxiv_2608_19886

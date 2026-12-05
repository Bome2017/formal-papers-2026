module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Enkai Zhang, "Sharp order-preserving integer models for short additive equalities",
arXiv:2609.08915, https://arxiv.org/abs/2609.08915. Original paper copyright (c) 2026 the author,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2609_08915.TransferMinor

import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Five-Letter Rank-One Support Reduction and Insertion Lemmas

Insertion lemmas (`M-lem:append-qc-plus-one`, `M-lem:model-near-end` insertion step,
`M-lem:model-append-minus-one`) and the five-case complete support and sign reduction for primitive
rank-one balanced relations on five letters (`M-lem:rank-one-support`) from Section 6 (`M-sec:five`)
of Enkai Zhang, *Sharp order-preserving integer models for short additive equalities*
(`arXiv:2609.08915`).

## Source correspondence
- `M-lem:append-qc-plus-one` (lines 705–718): `hasNoShortRelInt_append_qc_plus_one`.
- `M-lem:model-near-end` (lines 739–753): `insertOneMulQ`, `insertOneMulQ_no_new_rel`,
  `exists_zsmul_eq_of_shortRelRank_one`, `isOrderModel_insertOneMulQ`.
- `M-lem:model-append-minus-one` (lines 756–771): `no_new_short_rel_append_q_mul_sub_one`,
  `mem_zeroProfile_snoc_q_mul_sub_one_iff`, `isOrderModel_snoc_q_mul_sub_one`.
- `M-lem:rank-one-support` (lines 806–861): `symRel`, `tailGapRow`, `mergeAdjacent`,
  `HasMassDropFacet`, `HasTwoZeroGapFace`, `IsThreeAnchorSupport`, `IsMiddleFreeCoprime`,
  `rank_one_support_reduction`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2609_08915

section InsertionLemmas

private lemma strictMono_snoc_of_lt {m : ℕ} (hm : 1 ≤ m) {S : Fin m → ℤ} (hS : StrictMono S)
    {D : ℤ} (hD : S ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ < D) :
    StrictMono (Fin.snoc S D : Fin (m + 1) → ℤ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]; exact hD
  · rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]; exact hS j.castSucc_lt_succ

private lemma dotInt_snoc {m : ℕ} (S : Fin m → ℤ) (D : ℤ) (δ : Fin (m + 1) → ℤ) :
    dotInt (Fin.snoc S D : Fin (m + 1) → ℤ) δ =
      ∑ i : Fin m, δ i.castSucc * S i + δ (Fin.last m) * D := by
  rw [dotInt_def, Fin.sum_univ_castSucc]; simp [Fin.snoc_castSucc, Fin.snoc_last]

private lemma sum_neg_part_le {m q : ℕ} {γ : Fin (m + 1) → ℤ} (hbal : IsBalanced γ)
    (hmass : balancedMass γ ≤ q) : ∑ i : Fin m, ((-γ i.castSucc).toNat : ℤ) ≤ q := by
  have h1 : ∑ i : Fin m, (-γ i.castSucc).toNat ≤ balancedMass (-γ) := by
    rw [balancedMass_def, Fin.sum_univ_castSucc]; exact Nat.le_add_right _ _
  rw [hbal.balancedMass_neg_eq] at h1; exact_mod_cast h1.trans hmass

private lemma sum_neg_part_mul_le {m q : ℕ} {S : Fin m → ℤ} (h0 : ∀ i, 0 ≤ S i) {C : ℤ}
    (hC0 : 0 ≤ C) (hC : ∀ i, S i ≤ C) {γ : Fin (m + 1) → ℤ} (hbal : IsBalanced γ)
    (hmass : balancedMass γ ≤ q) : -((q : ℤ) * C) ≤ ∑ i : Fin m, γ i.castSucc * S i := by
  have hneg := sum_neg_part_le hbal hmass
  calc -((q : ℤ) * C) ≤ -(∑ i : Fin m, ((-γ i.castSucc).toNat : ℤ)) * C := by nlinarith
    _ = ∑ i : Fin m, -((-γ i.castSucc).toNat : ℤ) * C := by
      simp [← Finset.sum_mul, Finset.sum_neg_distrib]
    _ ≤ ∑ i : Fin m, γ i.castSucc * S i := Finset.sum_le_sum fun i _ ↦ by
      nlinarith [h0 i, hC i, show -((-γ i.castSucc).toNat : ℤ) ≤ γ i.castSucc by omega,
        show -((-γ i.castSucc).toNat : ℤ) ≤ 0 by omega]

private lemma restrict_last_zero {m q : ℕ} {δ : Fin (m + 1) → ℤ} (hbal : IsBalanced δ)
    (hmass : balancedMass δ ≤ q) (hz : δ (Fin.last m) = 0) :
    IsBalanced (δ ∘ Fin.castSucc) ∧ balancedMass (δ ∘ Fin.castSucc) = balancedMass δ ∧
      balancedMass (δ ∘ Fin.castSucc) ≤ q := by
  have hb : IsBalanced (δ ∘ Fin.castSucc) :=
    (isBalanced_iff _).mpr <| by simpa [Fin.sum_univ_castSucc, hz] using (isBalanced_iff δ).mp hbal
  have hm : balancedMass (δ ∘ Fin.castSucc) = balancedMass δ := by
    simp [balancedMass_def, Fin.sum_univ_castSucc, hz]
  exact ⟨hb, hm, hm.le.trans hmass⟩

private lemma eq_zero_of_not_pos_bal {n q : ℕ} {S' : Fin n → ℤ} {δ : Fin n → ℤ}
    (hbal : IsBalanced δ) (hmass : balancedMass δ ≤ q) (hdot : dotInt S' δ = 0) (j : Fin n)
    (hno : ∀ γ : Fin n → ℤ, IsBalanced γ → balancedMass γ ≤ q → dotInt S' γ = 0 →
      0 < γ j → False) : δ j = 0 := by
  by_contra hne; rcases lt_or_gt_of_ne hne with _ | hgt
  · exact hno (-δ) hbal.neg (by rwa [hbal.balancedMass_neg_eq])
      (by rw [dotInt_neg_right, hdot, neg_zero]) (by simp; omega)
  · exact hno δ hbal hmass hdot hgt

private lemma mul_nonneg_ne_one {a b : ℤ} (ha : 0 ≤ a) (hb : b = 0 ∨ 2 ≤ b) :
    0 ≤ a * b ∧ a * b ≠ 1 := by
  rcases hb with rfl | _ <;> [exact ⟨by simp, by simp⟩;
    exact ⟨mul_nonneg ha (by omega), fun h ↦ by rcases le_or_gt a 0 with _ | _ <;> nlinarith⟩]

/-- Appending any integer letter to a primitive integer alphabet preserves primitivity. -/
theorem isPrimitiveAlphabet_snoc {m : ℕ} {S : Fin m → ℤ} (hS : IsPrimitiveAlphabet S)
    (x : ℤ) : IsPrimitiveAlphabet (Fin.snoc S x : Fin (m + 1) → ℤ) := by
  obtain ⟨hm, h0, hgcd⟩ := hS
  refine ⟨Nat.succ_pos m, ?_, Nat.dvd_one.mp ?_⟩
  · change (Fin.snoc S x : Fin (m + 1) → ℤ) (⟨0, hm⟩ : Fin m).castSucc = 0
    rw [Fin.snoc_castSucc, h0]
  · have hd : Finset.univ.gcd (fun j : Fin (m + 1) ↦
        ((Fin.snoc S x : Fin (m + 1) → ℤ) j).natAbs) ∣
        Finset.univ.gcd fun i : Fin m ↦ (S i).natAbs :=
      Finset.dvd_gcd fun i _ ↦ by
        simpa [Fin.snoc_castSucc] using Finset.gcd_dvd
          (f := fun j : Fin (m + 1) ↦ ((Fin.snoc S x : Fin (m + 1) → ℤ) j).natAbs)
          (Finset.mem_univ i.castSucc)
    rwa [hgcd] at hd

/-- Appending `1` to `![0]` yields the primitive alphabet `![0, 1]`. -/
theorem isPrimitiveAlphabet_snoc_one {S : Fin 1 → ℤ} (hS0 : S 0 = 0) :
    IsPrimitiveAlphabet (Fin.snoc S (1 : ℤ) : Fin 2 → ℤ) := by
  rw [isPrimitiveAlphabet_iff]
  refine ⟨by change (Fin.snoc S (1 : ℤ) : Fin 2 → ℤ) (0 : Fin 1).castSucc = 0; simp [hS0],
    Nat.dvd_one.mp ?_⟩
  have hd := Finset.gcd_dvd
    (f := fun j : Fin 2 ↦ ((Fin.snoc S (1 : ℤ) : Fin 2 → ℤ) j).natAbs)
    (Finset.mem_univ (Fin.last 1))
  rwa [Fin.snoc_last, Int.natAbs_one] at hd

/-- Diameter of `Fin.snoc S D` when `1 ≤ m`, `S 0 = 0`, and `0 ≤ D`. -/
theorem alphabetDiam_snoc_of_nonneg {m : ℕ} (hm : 1 ≤ m) {S : Fin m → ℤ}
    (hS0 : S ⟨0, hm⟩ = 0) {D : ℤ} (_hD : 0 ≤ D) :
    alphabetDiam (Fin.snoc S D : Fin (m + 1) → ℤ) = D.toNat := by
  have h0 : (Fin.snoc S D : Fin (m + 1) → ℤ) 0 = 0 := by
    change (Fin.snoc S D : Fin (m + 1) → ℤ) (⟨0, hm⟩ : Fin m).castSucc = 0
    rw [Fin.snoc_castSucc, hS0]
  rw [alphabetDiam_succ, Fin.snoc_last, h0, sub_zero]

/-- **`M-lem:append-qc-plus-one`**: if `S : Fin m → ℤ` (`m ≥ 1`, `S 0 = 0`) has no nonzero
balanced relation of mass at most `q ≥ 1` and `c = S (m - 1)`, then `Fin.snoc S (q * c + 1)` also
has no nonzero balanced relation of mass at most `q`. -/
theorem hasNoShortRelInt_append_qc_plus_one {m q : ℕ} (hm : 1 ≤ m) (hq : 1 ≤ q)
    {S : Fin m → ℤ} (hS : HasNoShortRelInt q S) (hS0 : S ⟨0, hm⟩ = 0) :
    HasNoShortRelInt q (Fin.snoc S ((q : ℤ) * S ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ + 1) :
      Fin (m + 1) → ℤ) := by
  set c := S ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩; set D := (q : ℤ) * c + 1
  have hS0' : ∀ i : Fin m, 0 ≤ S i :=
    fun i ↦ hS0 ▸ hS.1.monotone (Fin.le_iff_val_le_val.mpr (Nat.zero_le i.val))
  have hSc : ∀ i : Fin m, S i ≤ c :=
    fun i ↦ hS.1.monotone (Fin.le_iff_val_le_val.mpr (Nat.le_sub_one_of_lt i.isLt))
  have hc0 : 0 ≤ c := hS0' ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩
  refine ⟨strictMono_snoc_of_lt hm hS.1 (by dsimp [D]; nlinarith), fun δ hbal hmass hdot ↦ ?_⟩
  have hlast : δ (Fin.last m) = 0 := eq_zero_of_not_pos_bal hbal hmass hdot (Fin.last m)
    fun γ hγb hγm hγd hγp ↦ by
      have := sum_neg_part_mul_le hS0' hc0 hSc hγb hγm
      have : D ≤ γ (Fin.last m) * D := le_mul_of_one_le_left (by dsimp [D]; nlinarith) hγp
      rw [dotInt_snoc] at hγd; dsimp [D] at hγd this; omega
  obtain ⟨hbal', _, hmass'⟩ := restrict_last_zero hbal hmass hlast
  have hsub := hS.2 (δ ∘ Fin.castSucc) hbal' hmass'
    (by rwa [dotInt_snoc, hlast, zero_mul, add_zero] at hdot)
  ext i; exact Fin.lastCases hlast (fun j ↦ congrFun hsub j) i

/-- **`M-lem:model-append-minus-one`**: let `S : Fin m → ℤ` (`m ≥ 2`) be strictly increasing with
`S 0 = 0`, smallest positive letter `S 1 ≥ 2`, and last gap `C - S (m - 2) ≥ 2` where
`C = S (m - 1)`. For `q ≥ 2`, appending `q * C - 1` produces a strictly increasing alphabet and
creates no new balanced relation of mass at most `q`. -/
theorem no_new_short_rel_append_q_mul_sub_one {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q)
    {S : Fin m → ℤ} (hS : StrictMono S) (hS0 : S ⟨0, by omega⟩ = 0)
    (hS1 : 2 ≤ S ⟨1, by omega⟩) (hgap : 2 ≤ S ⟨m - 1, by omega⟩ - S ⟨m - 2, by omega⟩) :
    let C := S ⟨m - 1, by omega⟩
    let S' : Fin (m + 1) → ℤ := Fin.snoc S ((q : ℤ) * C - 1)
    StrictMono S' ∧
      ∀ δ' : Fin (m + 1) → ℤ, IsBalanced δ' → balancedMass δ' ≤ q → dotInt S' δ' = 0 →
        δ' (Fin.last m) = 0 ∧ IsBalanced (δ' ∘ Fin.castSucc) ∧
          balancedMass (δ' ∘ Fin.castSucc) = balancedMass δ' ∧
          dotInt S (δ' ∘ Fin.castSucc) = 0 := by
  set C := S ⟨m - 1, by omega⟩; set D := (q : ℤ) * C - 1
  have hS0' : ∀ i : Fin m, 0 ≤ S i :=
    fun i ↦ hS0 ▸ hS.monotone (Fin.le_iff_val_le_val.mpr (Nat.zero_le i.val))
  have hSC : ∀ i : Fin m, S i ≤ C :=
    fun i ↦ hS.monotone (Fin.le_iff_val_le_val.mpr (Nat.le_sub_one_of_lt i.isLt))
  have hC2 : 2 ≤ C := by have := hSC ⟨1, by omega⟩; omega
  have hD0 : 0 < D := by dsimp [D]; nlinarith
  refine ⟨strictMono_snoc_of_lt (by omega) hS (by nlinarith), fun δ' hbal hmass hdot ↦ ?_⟩
  have hlast : δ' (Fin.last m) = 0 := eq_zero_of_not_pos_bal hbal hmass hdot (Fin.last m)
    fun γ hγb hγm hγd hγp ↦ by
      have hlow := sum_neg_part_mul_le hS0' (by omega) hSC hγb hγm
      have hγ1 : γ (Fin.last m) = 1 := by
        by_contra h2
        have : 2 * D ≤ γ (Fin.last m) * D := by nlinarith [show 2 ≤ γ (Fin.last m) by omega]
        rw [dotInt_snoc] at hγd; dsimp [D] at hγd this; nlinarith
      have hneg := sum_neg_part_le hγb hγm
      set p : ℤ := (q : ℤ) - ∑ i : Fin m, ((-γ i.castSucc).toNat : ℤ)
      let f (i : Fin m) : ℤ :=
        ((-γ i.castSucc).toNat : ℤ) * (C - S i) + ((γ i.castSucc).toNat : ℤ) * S i
      have hid : ∑ i : Fin m, f i =
          (∑ i : Fin m, ((-γ i.castSucc).toNat : ℤ)) * C + ∑ i : Fin m, γ i.castSucc * S i := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hg : γ i.castSucc = ((γ i.castSucc).toNat : ℤ) -
            ((-γ i.castSucc).toNat : ℤ) := by omega
        calc f i = ((-γ i.castSucc).toNat : ℤ) * C +
            (((γ i.castSucc).toNat : ℤ) - ((-γ i.castSucc).toNat : ℤ)) * S i := by
              dsimp [f]; ring
          _ = ((-γ i.castSucc).toNat : ℤ) * C + γ i.castSucc * S i := by rw [← hg]
      rw [dotInt_snoc, hγ1, one_mul] at hγd
      have hsum1 : p * C + ∑ i : Fin m, f i = 1 := by dsimp [p, D] at *; linarith
      have hf (i : Fin m) : 0 ≤ f i ∧ f i ≠ 1 := by
        have h1 : C - S i = 0 ∨ 2 ≤ C - S i := by
          by_cases hl : i.val = m - 1
          · left; rw [show i = ⟨m - 1, by omega⟩ from Fin.ext hl, sub_self]
          · right; have := hS.monotone ((Fin.le_iff_val_le_val (a := i)
              (b := ⟨m - 2, by omega⟩)).mpr (by dsimp; omega)); omega
        have h2 : S i = 0 ∨ 2 ≤ S i := by
          by_cases hz : i.val = 0
          · left; rw [show i = ⟨0, by omega⟩ from Fin.ext hz, hS0]
          · right; have := hS.monotone ((Fin.le_iff_val_le_val (a := ⟨1, by omega⟩)
              (b := i)).mpr (by dsimp; omega)); omega
        rcases le_or_gt (γ i.castSucc) 0 with hle | hgt
        · simp only [f, Int.toNat_of_nonpos hle, Nat.cast_zero, zero_mul, add_zero]
          exact mul_nonneg_ne_one (Int.natCast_nonneg _) h1
        · simp only [f, Int.toNat_of_nonpos (by omega : -γ i.castSucc ≤ 0),
            Nat.cast_zero, zero_mul, zero_add]
          exact mul_nonneg_ne_one (Int.natCast_nonneg _) h2
      have hp01 := mul_nonneg_ne_one (by omega : 0 ≤ p) (Or.inr hC2)
      have hfz : ∀ i : Fin m, f i = 0 := fun i ↦ by
        have := Finset.single_le_sum (fun j _ ↦ (hf j).1) (Finset.mem_univ i)
        have := (hf i).1; have := (hf i).2; omega
      rw [Finset.sum_eq_zero fun i _ ↦ hfz i] at hsum1; omega
  obtain ⟨hbal', hmass', _⟩ := restrict_last_zero hbal hmass hlast
  exact ⟨hlast, hbal', hmass', by rwa [dotInt_snoc, hlast, zero_mul, add_zero] at hdot⟩

/-- Zero-profile characterization of the `M-lem:model-append-minus-one` extension. -/
theorem mem_zeroProfile_snoc_q_mul_sub_one_iff {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q)
    {S : Fin m → ℤ} (hS : StrictMono S) (hS0 : S ⟨0, by omega⟩ = 0)
    (hS1 : 2 ≤ S ⟨1, by omega⟩) (hgap : 2 ≤ S ⟨m - 1, by omega⟩ - S ⟨m - 2, by omega⟩)
    (δ' : Fin (m + 1) → ℤ) :
    δ' ∈ zeroProfile q
      (fun i ↦ ((Fin.snoc S ((q : ℤ) * S ⟨m - 1, by omega⟩ - 1) : Fin (m + 1) → ℤ) i : ℝ)) ↔
      δ' (Fin.last m) = 0 ∧ (δ' ∘ Fin.castSucc) ∈ zeroProfile q (fun i ↦ (S i : ℝ)) := by
  have hmain := no_new_short_rel_append_q_mul_sub_one hm hq hS hS0 hS1 hgap
  simp only [mem_zeroProfile_iff, dotReal_intCast_eq, Int.cast_eq_zero]
  refine ⟨fun ⟨hb, hm', hd⟩ ↦ ?_, fun ⟨hl, hb, hm', hd⟩ ↦ ⟨?_, ?_, ?_⟩⟩
  · obtain ⟨hl, hb', hme, hd'⟩ := hmain.2 δ' hb hm' hd; exact ⟨hl, hb', hme.le.trans hm', hd'⟩
  · rw [isBalanced_iff, Fin.sum_univ_castSucc, hl, add_zero]; exact (isBalanced_iff _).mp hb
  · rw [balancedMass_def, Fin.sum_univ_castSucc, hl]; simpa [balancedMass_def] using hm'
  · rw [dotInt_snoc, hl, zero_mul, add_zero]; exact hd

/-- Model-extension corollary of `M-lem:model-append-minus-one`. -/
theorem isOrderModel_snoc_q_mul_sub_one {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q)
    {T : Fin (m + 1) → ℝ} (hT : StrictMono T)
    (hlast : ∀ δ' ∈ zeroProfile q T, δ' (Fin.last m) = 0)
    {S : Fin m → ℤ} (hmod : IsOrderModel q (T ∘ Fin.castSucc) S)
    (hS0 : S ⟨0, by omega⟩ = 0) (hS1 : 2 ≤ S ⟨1, by omega⟩)
    (hgap : 2 ≤ S ⟨m - 1, by omega⟩ - S ⟨m - 2, by omega⟩) :
    IsOrderModel q T (Fin.snoc S ((q : ℤ) * S ⟨m - 1, by omega⟩ - 1) : Fin (m + 1) → ℤ) := by
  have hmain := no_new_short_rel_append_q_mul_sub_one hm hq hmod.strictMono_int hS0 hS1 hgap
  rw [isOrderModel_iff_int]
  refine ⟨hT, hmain.1, fun δ' hbal hmass ↦ ⟨fun hdot ↦ ?_, fun hdot ↦ ?_⟩⟩
  · have hdz := hlast δ' ⟨hbal, hmass, hdot⟩
    obtain ⟨hbal', _, hmass'⟩ := restrict_last_zero hbal hmass hdz
    have hdotR' : dotReal (T ∘ Fin.castSucc) (δ' ∘ Fin.castSucc) = 0 := by
      rwa [dotReal_def, Fin.sum_univ_castSucc, hdz, Int.cast_zero, zero_mul, add_zero] at hdot
    rw [dotInt_snoc, hdz, zero_mul, add_zero]
    exact ((isOrderModel_iff_int.mp hmod).2.2 _ hbal' hmass').mp hdotR'
  · obtain ⟨hdz, hbal', hmass', hdotI'⟩ := hmain.2 δ' hbal hmass hdot
    have hdotR' := ((isOrderModel_iff_int.mp hmod).2.2 _ hbal' (hmass'.le.trans hmass)).mpr hdotI'
    rwa [dotReal_def, Fin.sum_univ_castSucc, hdz, Int.cast_zero, zero_mul, add_zero]

/-- Five-letter insertion `![0, 1, q * S 1, q * S 2, q * S 3]` from `M-lem:model-near-end`. -/
def insertOneMulQ (q : ℕ) (S : Fin 4 → ℤ) : Fin 5 → ℤ :=
  ![0, 1, (q : ℤ) * S 1, (q : ℤ) * S 2, (q : ℤ) * S 3]
/-- Definitional unfolding of `insertOneMulQ`. -/
theorem insertOneMulQ_def (q : ℕ) (S : Fin 4 → ℤ) :
    insertOneMulQ q S = ![0, 1, (q : ℤ) * S 1, (q : ℤ) * S 2, (q : ℤ) * S 3] := by rfl
@[simp, grind =] theorem insertOneMulQ_zero (q : ℕ) (S : Fin 4 → ℤ) :
    insertOneMulQ q S 0 = 0 := by rfl
@[simp, grind =] theorem insertOneMulQ_one (q : ℕ) (S : Fin 4 → ℤ) :
    insertOneMulQ q S 1 = 1 := by rfl
@[simp, grind =] theorem insertOneMulQ_two (q : ℕ) (S : Fin 4 → ℤ) :
    insertOneMulQ q S 2 = (q : ℤ) * S 1 := by rfl
@[simp, grind =] theorem insertOneMulQ_three (q : ℕ) (S : Fin 4 → ℤ) :
    insertOneMulQ q S 3 = (q : ℤ) * S 2 := by rfl
@[simp, grind =] theorem insertOneMulQ_four (q : ℕ) (S : Fin 4 → ℤ) :
    insertOneMulQ q S 4 = (q : ℤ) * S 3 := by rfl

/-- `insertOneMulQ q S` is strictly increasing when `1 ≤ q`, `S` is strictly increasing, and
`2 ≤ S 1`. -/
theorem strictMono_insertOneMulQ {q : ℕ} (hq : 1 ≤ q) {S : Fin 4 → ℤ} (hS : StrictMono S)
    (hS1 : 2 ≤ S 1) : StrictMono (insertOneMulQ q S) := by
  refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
  fin_cases i
  · simp
  · simp; nlinarith
  · exact mul_lt_mul_of_pos_left (hS (by decide : (1 : Fin 4) < 2)) (by omega)
  · exact mul_lt_mul_of_pos_left (hS (by decide : (2 : Fin 4) < 3)) (by omega)

/-- `insertOneMulQ q S` is always a primitive integer alphabet. -/
theorem isPrimitiveAlphabet_insertOneMulQ (q : ℕ) (S : Fin 4 → ℤ) :
    IsPrimitiveAlphabet (insertOneMulQ q S) := by
  rw [isPrimitiveAlphabet_iff]; refine ⟨insertOneMulQ_zero q S, Nat.dvd_one.mp ?_⟩
  simpa [insertOneMulQ_one] using
    Finset.gcd_dvd (f := fun i : Fin 5 ↦ (insertOneMulQ q S i).natAbs) (Finset.mem_univ 1)

/-- Diameter of `insertOneMulQ q S`. -/
theorem alphabetDiam_insertOneMulQ (q : ℕ) (S : Fin 4 → ℤ) :
    alphabetDiam (insertOneMulQ q S) = ((q : ℤ) * S 3).toNat := by
  rw [alphabetDiam_succ, show (Fin.last 4 : Fin 5) = 4 from rfl, insertOneMulQ_four,
    insertOneMulQ_zero, sub_zero]

private lemma restrict_one_zero {γ : Fin 5 → ℤ} (hbal : IsBalanced γ) (hz : γ 1 = 0) :
    IsBalanced (γ ∘ Fin.succAbove 1) ∧ balancedMass (γ ∘ Fin.succAbove 1) = balancedMass γ := by
  refine ⟨(isBalanced_iff _).mpr ?_, ?_⟩
  · have hs := (isBalanced_iff γ).mp hbal
    rw [Fin.sum_univ_five, hz] at hs
    rw [Fin.sum_univ_four]; dsimp [Fin.succAbove]; omega
  · rw [balancedMass_def, balancedMass_def, Fin.sum_univ_four, Fin.sum_univ_five, hz]
    simp [Fin.succAbove, add_assoc]

/-- Insertion part of `M-lem:model-near-end`: any balanced `q`-relation vanishing on
`insertOneMulQ q S` has coefficient `0` at index `1` and restricts to a balanced `q`-relation of
the same mass vanishing on `S`. -/
theorem insertOneMulQ_no_new_rel {q : ℕ} (hq : 1 ≤ q) {S : Fin 4 → ℤ} (hS : StrictMono S)
    (hS0 : S 0 = 0) (hS1 : 2 ≤ S 1) (δ' : Fin 5 → ℤ) (hbal : IsBalanced δ')
    (hmass : balancedMass δ' ≤ q) (hdot : dotInt (insertOneMulQ q S) δ' = 0) :
    δ' 1 = 0 ∧ IsBalanced (δ' ∘ Fin.succAbove 1) ∧
      balancedMass (δ' ∘ Fin.succAbove 1) = balancedMass δ' ∧
      dotInt S (δ' ∘ Fin.succAbove 1) = 0 := by
  have h1_zero : δ' 1 = 0 := eq_zero_of_not_pos_bal hbal hmass hdot 1 fun γ _ hγm hγd hγp ↦ by
    have hm5 : (γ 0).toNat + (γ 1).toNat + (γ 2).toNat + (γ 3).toNat + (γ 4).toNat ≤ q := by
      simpa [balancedMass_def, Fin.sum_univ_five, add_assoc] using hγm
    rw [dotInt_def, Fin.sum_univ_five] at hγd
    simp only [insertOneMulQ_zero, insertOneMulQ_one, insertOneMulQ_two, insertOneMulQ_three,
      insertOneMulQ_four, mul_zero, zero_add, mul_one] at hγd
    obtain ⟨k, hk⟩ := (⟨-(γ 2 * S 1 + γ 3 * S 2 + γ 4 * S 3), by linarith⟩ : (q : ℤ) ∣ γ 1)
    have hγ1 : γ 1 = q := by
      have hgle : γ 1 ≤ q := by omega
      have : k = 1 := by
        rcases (by omega : k ≤ 0 ∨ k = 1 ∨ 2 ≤ k) with _ | rfl | _ <;> nlinarith
      simp [hk, this]
    have hnp : γ 0 ≤ 0 ∧ γ 2 ≤ 0 ∧ γ 3 ≤ 0 ∧ γ 4 ≤ 0 := by rw [hγ1] at hm5; omega
    have hsum1 : (-γ 2) * S 1 + (-γ 3) * S 2 + (-γ 4) * S 3 = 1 := by
      have := (mul_eq_zero.mp (by rw [hγ1] at hγd; linarith :
        (q : ℤ) * (1 + (γ 2 * S 1 + γ 3 * S 2 + γ 4 * S 3)) = 0)).resolve_left (by omega)
      linarith
    have hS2 : 2 ≤ S 2 := le_trans hS1 (hS (by decide : (1 : Fin 4) < 2)).le
    have hS3 : 2 ≤ S 3 := le_trans hS2 (hS (by decide : (2 : Fin 4) < 3)).le
    have := mul_nonneg_ne_one (by omega : 0 ≤ -γ 2) (Or.inr hS1)
    have := mul_nonneg_ne_one (by omega : 0 ≤ -γ 3) (Or.inr hS2)
    have := mul_nonneg_ne_one (by omega : 0 ≤ -γ 4) (Or.inr hS3)
    omega
  obtain ⟨hbal', hmass'⟩ := restrict_one_zero hbal h1_zero
  refine ⟨h1_zero, hbal', hmass', ?_⟩
  rw [dotInt_def, Fin.sum_univ_four]
  change δ' 0 * S 0 + δ' 2 * S 1 + δ' 3 * S 2 + δ' 4 * S 3 = 0
  rw [dotInt_def, Fin.sum_univ_five] at hdot
  simp only [insertOneMulQ_zero, insertOneMulQ_one, insertOneMulQ_two, insertOneMulQ_three,
    insertOneMulQ_four, mul_zero, zero_add, h1_zero] at hdot
  have hmul0 := (mul_eq_zero.mp (by linarith :
    (q : ℤ) * (δ' 2 * S 1 + δ' 3 * S 2 + δ' 4 * S 3) = 0)).resolve_left (by omega)
  rw [hS0, mul_zero, zero_add]; exact hmul0

end InsertionLemmas

section RankOneInsertion

private lemma alphabetGcd_deleteZero_eq_one {n : ℕ} {δ : Fin (n + 1) → ℤ}
    (hbal : IsBalanced δ) (hgcd : alphabetGcd δ = 1) : alphabetGcd (deleteZero δ) = 1 := by
  refine Nat.dvd_one.mp ?_; rw [← hgcd, alphabetGcd_def]
  refine Finset.dvd_gcd fun i _ ↦ Fin.cases ?_ (fun j ↦ ?_) i
  · have h0 : δ 0 = -∑ j : Fin n, deleteZero δ j := by
      have hs := (isBalanced_iff δ).mp hbal
      rw [Fin.sum_univ_succ] at hs; simp only [deleteZero_apply]; omega
    rw [h0, Int.natAbs_neg]
    exact Int.ofNat_dvd_left.mp (Finset.dvd_sum fun j _ ↦ Int.ofNat_dvd_left.mpr
      (Finset.gcd_dvd (f := fun k : Fin n ↦ (deleteZero δ k).natAbs) (Finset.mem_univ j)))
  · simpa [deleteZero_apply] using
      Finset.gcd_dvd (f := fun j : Fin n ↦ (deleteZero δ j).natAbs) (Finset.mem_univ j)

/-- In a rank-one `q`-profile with primitive generator `δ`, every vanishing `q`-relation is an
integer multiple of `δ`. -/
theorem exists_zsmul_eq_of_shortRelRank_one {n q : ℕ} {T : Fin (n + 1) → ℝ}
    (hrank : shortRelRank q T = 1) {δ : Fin (n + 1) → ℤ} (hδ : δ ∈ zeroProfile q T)
    (hgcd : alphabetGcd δ = 1) {γ : Fin (n + 1) → ℤ} (hγ : γ ∈ zeroProfile q T) :
    ∃ k : ℤ, γ = k • δ := by
  have hd_ne : deleteZero δ ≠ 0 := fun hz ↦ by
    have h0 : ∀ i : Fin (n + 1), δ i = 0 := fun i ↦ by
      rw [← hδ.1.restoreZero_deleteZero, hz]; exact Fin.cases (by simp) (fun _ ↦ by simp) i
    rw [alphabetGcd_def, Finset.gcd_eq_zero_iff.mpr fun i _ ↦ by simp [h0 i]] at hgcd; omega
  let dQ : Fin n → ℚ := fun i ↦ (deleteZero δ i : ℚ)
  have hdQ_ne : dQ ≠ 0 := fun hz ↦ hd_ne (funext fun i ↦ Int.cast_eq_zero.mp (congrFun hz i))
  have hli : LinearIndependent ℚ (fun _ : Fin 1 ↦ dQ) :=
    Fintype.linearIndependent_iff.mpr fun c hc i ↦ Fin.eq_zero i ▸
      (smul_eq_zero.mp (by simpa [Fin.sum_univ_one] using hc)).resolve_right hdQ_ne
  have hspan : Submodule.span ℚ {dQ} = shortRelSubspace q T := by
    refine Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (deleteZero_mem_shortRelSubspace hδ))) ?_
    have hr : Set.range (fun _ : Fin 1 ↦ dQ) = {dQ} := by ext x; simp
    rw [← hr, finrank_span_eq_card hli, Fintype.card_fin, ← shortRelRank_def, hrank]
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    (hspan ▸ deleteZero_mem_shortRelSubspace hγ : (fun i ↦ (deleteZero γ i : ℚ)) ∈ _)
  have hmul : ∀ i : Fin n, (c.den : ℤ) * deleteZero γ i = c.num * deleteZero δ i := fun i ↦ by
    have hcd : (c.num : ℚ) / (c.den : ℚ) * (c.den : ℚ) = c.num :=
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr c.den_nz)
    rw [Rat.num_div_den] at hcd
    have hci : c * (deleteZero δ i : ℚ) = (deleteZero γ i : ℚ) := congrFun hc i
    exact Int.cast_injective (α := ℚ) (by
      push_cast; rw [← hci]; calc (c.den : ℚ) * (c * (deleteZero δ i : ℚ))
          = (c * (c.den : ℚ)) * (deleteZero δ i : ℚ) := by ring
        _ = (c.num : ℚ) * (deleteZero δ i : ℚ) := by rw [hcd])
  have hden1 : c.den = 1 := Nat.dvd_one.mp <| by
    rw [← alphabetGcd_deleteZero_eq_one hδ.1 hgcd, alphabetGcd_def]
    refine Finset.dvd_gcd fun i _ ↦ ?_
    have h1 := Int.ofNat_dvd_left.mp ⟨deleteZero γ i, (hmul i).symm⟩
    rw [Int.natAbs_mul] at h1; exact c.reduced.symm.dvd_of_dvd_mul_left h1
  refine ⟨c.num, ?_⟩
  have hdel : deleteZero γ = c.num • deleteZero δ :=
    funext fun i ↦ by have := hmul i; rw [hden1] at this; simpa using this
  rw [← hγ.1.restoreZero_deleteZero, ← hδ.1.restoreZero_deleteZero]
  ext i; refine Fin.cases ?_ (fun j ↦ by simp [hdel]) i
  simp only [restoreZero_zero, hdel, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_neg]

/-- Model-insertion corollary of `M-lem:model-near-end`. -/
theorem isOrderModel_insertOneMulQ {q : ℕ} (hq : 1 ≤ q) {T : Fin 5 → ℝ} (hT : StrictMono T)
    (h1 : ∀ γ ∈ zeroProfile q T, γ 1 = 0) {S : Fin 4 → ℤ}
    (hmod : IsOrderModel q (T ∘ Fin.succAbove 1) S) (hS0 : S 0 = 0) (hS1 : 2 ≤ S 1) :
    IsOrderModel q T (insertOneMulQ q S) ∧ IsPrimitiveAlphabet (insertOneMulQ q S) := by
  have hdR (γ : Fin 5 → ℤ) (hg1 : γ 1 = 0) :
      dotReal (T ∘ Fin.succAbove 1) (γ ∘ Fin.succAbove 1) = dotReal T γ := by
    rw [dotReal_def, Fin.sum_univ_four, dotReal_def, Fin.sum_univ_five, hg1]
    dsimp [Fin.succAbove]; ring
  refine ⟨isOrderModel_iff_int.mpr ⟨hT, strictMono_insertOneMulQ hq hmod.strictMono_int hS1,
    fun γ hbal hmass ↦ ⟨fun hdotR ↦ ?_, fun hdotI ↦ ?_⟩⟩, isPrimitiveAlphabet_insertOneMulQ q S⟩
  · have hg1 := h1 γ ⟨hbal, hmass, hdotR⟩; obtain ⟨hbal', hmass'⟩ := restrict_one_zero hbal hg1
    have hdotI' := ((isOrderModel_iff_int.mp hmod).2.2 _ hbal' (hmass'.le.trans hmass)).mp
      ((hdR γ hg1).trans hdotR)
    rw [dotInt_def, Fin.sum_univ_four] at hdotI'
    change γ 0 * S 0 + γ 2 * S 1 + γ 3 * S 2 + γ 4 * S 3 = 0 at hdotI'
    rw [hS0, mul_zero, zero_add] at hdotI'
    rw [dotInt_def, Fin.sum_univ_five, insertOneMulQ_zero, insertOneMulQ_one, insertOneMulQ_two,
      insertOneMulQ_three, insertOneMulQ_four, hg1, zero_mul, mul_zero, zero_add, zero_add]
    calc γ 2 * ((q : ℤ) * S 1) + γ 3 * ((q : ℤ) * S 2) + γ 4 * ((q : ℤ) * S 3)
        = (q : ℤ) * (γ 2 * S 1 + γ 3 * S 2 + γ 4 * S 3) := by ring
      _ = 0 := by rw [hdotI', mul_zero]
  · obtain ⟨hg1, hbal', hmass', hdotI'⟩ :=
      insertOneMulQ_no_new_rel hq hmod.strictMono_int hS0 hS1 γ hbal hmass hdotI
    exact (hdR γ hg1).symm.trans
      (((isOrderModel_iff_int.mp hmod).2.2 _ hbal' (hmass'.le.trans hmass)).mpr hdotI')

end RankOneInsertion

section TailSumsAndMerges

/-- Apply optional index reversal (`Fin.rev`) and optional sign negation to `δ : Fin m → ℤ`. -/
def symRel {m : ℕ} (bRev bNeg : Bool) (δ : Fin m → ℤ) : Fin m → ℤ :=
  fun i ↦ (if bNeg then -1 else 1) * δ (if bRev then Fin.rev i else i)
/-- Definitional unfolding of `symRel`. -/
theorem symRel_def {m : ℕ} (bRev bNeg : Bool) (δ : Fin m → ℤ) :
    symRel bRev bNeg δ =
      fun i ↦ (if bNeg then -1 else 1) * δ (if bRev then Fin.rev i else i) := by rfl
/-- Pointwise evaluation of `symRel`. -/
@[simp, grind =] theorem symRel_apply {m : ℕ} (bRev bNeg : Bool) (δ : Fin m → ℤ) (i : Fin m) :
    symRel bRev bNeg δ i = (if bNeg then -1 else 1) * δ (if bRev then Fin.rev i else i) := by rfl
@[simp] theorem symRel_false_false {m : ℕ} (δ : Fin m → ℤ) :
    symRel false false δ = δ := by ext i; simp
@[simp] theorem symRel_false_true {m : ℕ} (δ : Fin m → ℤ) :
    symRel false true δ = -δ := by ext i; simp
@[simp] theorem symRel_true_false {m : ℕ} (δ : Fin m → ℤ) :
    symRel true false δ = δ ∘ Fin.rev := by ext i; simp
@[simp] theorem symRel_true_true {m : ℕ} (δ : Fin m → ℤ) :
    symRel true true δ = -(δ ∘ Fin.rev) := by ext i; simp

/-- Composing two `symRel` actions adds their reflection and sign-flip flags mod `2`. -/
theorem symRel_symRel {m : ℕ} (r₁ n₁ r₂ n₂ : Bool) (δ : Fin m → ℤ) :
    symRel r₁ n₁ (symRel r₂ n₂ δ) = symRel (xor r₁ r₂) (xor n₁ n₂) δ := by
  ext i; cases r₁ <;> cases n₁ <;> cases r₂ <;> cases n₂ <;> simp

/-- `symRel` preserves `IsBalanced`. -/
theorem isBalanced_symRel {m : ℕ} {δ : Fin m → ℤ} (hbal : IsBalanced δ) (bRev bNeg : Bool) :
    IsBalanced (symRel bRev bNeg δ) := by
  rw [isBalanced_iff]
  have hs : ∑ i : Fin m, δ (if bRev then Fin.rev i else i) = 0 := by
    cases bRev
    · simpa using (isBalanced_iff δ).mp hbal
    · simpa using (Equiv.sum_comp ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩ δ).trans
        ((isBalanced_iff δ).mp hbal)
  simp only [symRel_apply, ← Finset.mul_sum, hs, mul_zero]

/-- `symRel` preserves `balancedMass` for balanced vectors. -/
theorem IsBalanced.balancedMass_symRel {m : ℕ} {δ : Fin m → ℤ} (hbal : IsBalanced δ)
    (bRev bNeg : Bool) : balancedMass (symRel bRev bNeg δ) = balancedMass δ := by
  have hrev : balancedMass (symRel bRev false δ) = balancedMass δ := by
    rw [balancedMass_def, balancedMass_def]; cases bRev
    · simp
    · simpa [symRel_true_false] using
        Equiv.sum_comp ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩ fun i ↦ (δ i).toNat
  cases bNeg
  · exact hrev
  · have hneg : symRel bRev true δ = -symRel bRev false δ := by ext i; simp
    rw [hneg, (isBalanced_symRel hbal bRev false).balancedMass_neg_eq, hrev]

/-- `symRel` preserves `alphabetGcd`. -/
theorem alphabetGcd_symRel {m : ℕ} (bRev bNeg : Bool) (δ : Fin m → ℤ) :
    alphabetGcd (symRel bRev bNeg δ) = alphabetGcd δ := by
  rw [alphabetGcd_def, alphabetGcd_def]
  have hc (i : Fin m) :
      (symRel bRev bNeg δ i).natAbs = (δ (if bRev then Fin.rev i else i)).natAbs := by
    cases bNeg <;> simp
  simp only [hc]; cases bRev
  · simp
  · refine Nat.dvd_antisymm (Finset.dvd_gcd fun i _ ↦ ?_) (Finset.dvd_gcd fun i _ ↦ ?_)
    · simpa using Finset.gcd_dvd
        (f := fun j : Fin m ↦ (δ (Fin.rev j)).natAbs) (Finset.mem_univ (Fin.rev i))
    · exact Finset.gcd_dvd (f := fun j : Fin m ↦ (δ j).natAbs) (Finset.mem_univ (Fin.rev i))

/-- Transforming `T` by reflection when `bRev = true` gives a strictly increasing alphabet on
which `symRel bRev bNeg δ` vanishes whenever `dotReal T δ = 0`. -/
theorem dotReal_symRel_eq_zero {m : ℕ} {T : Fin m → ℝ} (hT : StrictMono T) {δ : Fin m → ℤ}
    (hdot : dotReal T δ = 0) (bRev bNeg : Bool) :
    let T' : Fin m → ℝ := if bRev then fun i ↦ -T (Fin.rev i) else T
    StrictMono T' ∧ dotReal T' (symRel bRev bNeg δ) = 0 := by
  refine ⟨by cases bRev <;> [exact hT;
      exact fun _ _ hij ↦ neg_lt_neg (hT (Fin.rev_lt_rev.mpr hij))], ?_⟩
  have hneg (U : Fin m → ℝ) (γ : Fin m → ℤ) :
      dotReal U (if bNeg then -γ else γ) = (if bNeg then -1 else 1) * dotReal U γ := by
    cases bNeg <;> simp [dotReal_def, Finset.sum_neg_distrib]
  have hb : symRel bRev bNeg δ = if bNeg then -(symRel bRev false δ) else symRel bRev false δ := by
    ext i; cases bNeg <;> simp
  rw [hb, hneg]; cases bRev
  · simp [hdot]
  · have hrev : dotReal (fun i ↦ -T (Fin.rev i)) (symRel true false δ) = -dotReal T δ := by
      simp only [dotReal_def, symRel_true_false, Function.comp_apply, mul_neg,
        Finset.sum_neg_distrib, neg_inj]
      exact Equiv.sum_comp ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩ fun i ↦ (δ i : ℝ) * T i
    simp only [↓reduceIte, hrev, hdot]; cases bNeg <;> simp

/-- Cumulative-tail gap row `A_j = ∑_{i ≥ j + 1} δ_i` for `δ : Fin (m + 1) → ℤ`. -/
def tailGapRow {m : ℕ} (δ : Fin (m + 1) → ℤ) : Fin m → ℤ :=
  fun j ↦ ∑ i : Fin (m + 1), if j.succ ≤ i then δ i else 0
/-- Definitional unfolding of `tailGapRow`. -/
theorem tailGapRow_def {m : ℕ} (δ : Fin (m + 1) → ℤ) :
    tailGapRow δ = fun j ↦ ∑ i : Fin (m + 1), if j.succ ≤ i then δ i else 0 := by rfl
/-- Pointwise evaluation of `tailGapRow`. -/
theorem tailGapRow_apply {m : ℕ} (δ : Fin (m + 1) → ℤ) (j : Fin m) :
    tailGapRow δ j = ∑ i : Fin (m + 1), if j.succ ≤ i then δ i else 0 := by rfl
@[simp, grind =] theorem tailGapRow_zero {m : ℕ} : tailGapRow (0 : Fin (m + 1) → ℤ) = 0 := by
  ext j; simp [tailGapRow_apply]
@[simp, grind =] theorem tailGapRow_neg {m : ℕ} (δ : Fin (m + 1) → ℤ) :
    tailGapRow (-δ) = -tailGapRow δ := by
  ext j; simp only [Pi.neg_apply, tailGapRow_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp

/-- For a balanced `δ`, reversing coordinates negates and reverses `tailGapRow`. -/
theorem IsBalanced.tailGapRow_rev {m : ℕ} {δ : Fin (m + 1) → ℤ} (hbal : IsBalanced δ)
    (j : Fin m) : tailGapRow (δ ∘ Fin.rev) j = -tailGapRow δ (Fin.rev j) := by
  have hcomp : (∑ i : Fin (m + 1), if j.succ ≤ i then δ (Fin.rev i) else 0) =
      ∑ i : Fin (m + 1), if j.succ ≤ Fin.rev i then δ i else 0 :=
    (Equiv.sum_comp ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
      fun i ↦ if j.succ ≤ i then δ (Fin.rev i) else 0).symm.trans
      (Finset.sum_congr rfl fun i _ ↦ by simp)
  have hsum : (∑ i : Fin (m + 1), if j.succ ≤ Fin.rev i then δ i else 0) +
      (∑ i : Fin (m + 1), if (Fin.rev j).succ ≤ i then δ i else 0) = ∑ i : Fin (m + 1), δ i := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hiff : j.succ ≤ Fin.rev i ↔ ¬ (Fin.rev j).succ ≤ i := by
      simp only [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_rev]; omega
    by_cases h : (Fin.rev j).succ ≤ i <;> [have h' := hiff.not.mpr (not_not.mpr h);
      have h' := hiff.mpr h] <;> simp [h, h']
  have hs := (isBalanced_iff δ).mp hbal
  rw [tailGapRow_apply, tailGapRow_apply]; dsimp [Function.comp_apply]; omega

private lemma sum_gap_prefix {m : ℕ} (T : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    (∑ j : Fin m, if j.succ ≤ i then T j.succ - T j.castSucc else 0) = T i - T 0 := by
  induction i using Fin.induction with
  | zero => simp
  | succ k ih =>
    have hsplit (j : Fin m) : (if j.succ ≤ k.succ then T j.succ - T j.castSucc else 0) =
        (if j.succ ≤ k.castSucc then T j.succ - T j.castSucc else 0) +
          (if j = k then T j.succ - T j.castSucc else 0) := by
      by_cases hj : j = k
      · subst hj; simp
      · have hiff : j.succ ≤ k.succ ↔ j.succ ≤ k.castSucc := by
          simp only [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]
          have := Fin.val_ne_iff.mpr hj; omega
        simp [hiff, hj]
    rw [Finset.sum_congr rfl fun j _ ↦ hsplit j, Finset.sum_add_distrib, ih]; simp

/-- Gap-coordinate pairing formula for `tailGapRow`. -/
theorem IsBalanced.dotReal_eq_sum_tailGapRow {m : ℕ} (T : Fin (m + 1) → ℝ)
    {δ : Fin (m + 1) → ℤ} (hδ : IsBalanced δ) :
    dotReal T δ = ∑ j : Fin m, (tailGapRow δ j : ℝ) * (T j.succ - T j.castSucc) := by
  have hsum : (∑ j : Fin m, (tailGapRow δ j : ℝ) * (T j.succ - T j.castSucc)) =
      ∑ i : Fin (m + 1), (δ i : ℝ) * (T i - T 0) := by
    calc ∑ j : Fin m, (tailGapRow δ j : ℝ) * (T j.succ - T j.castSucc)
        = ∑ j : Fin m, ∑ i : Fin (m + 1),
            (δ i : ℝ) * (if j.succ ≤ i then T j.succ - T j.castSucc else 0) :=
          Finset.sum_congr rfl fun j _ ↦ by
            simp only [tailGapRow_apply, Int.cast_sum, apply_ite Int.cast, Int.cast_zero,
              Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
      _ = ∑ i : Fin (m + 1), ∑ j : Fin m,
            (δ i : ℝ) * (if j.succ ≤ i then T j.succ - T j.castSucc else 0) := Finset.sum_comm
      _ = ∑ i : Fin (m + 1), (δ i : ℝ) * (T i - T 0) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.mul_sum, sum_gap_prefix]
  rw [hsum, dotReal_def]; simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  have hb : ∑ i : Fin (m + 1), (δ i : ℝ) = 0 := by exact_mod_cast (isBalanced_iff δ).mp hδ
  rw [hb, zero_mul, sub_zero]

/-- Recovering `δ 0` from `tailGapRow δ 0` for balanced vectors. -/
theorem IsBalanced.zero_eq_neg_tailGapRow_zero {m : ℕ} (hm : 1 ≤ m) {δ : Fin (m + 1) → ℤ}
    (hbal : IsBalanced δ) : δ 0 = -tailGapRow δ ⟨0, hm⟩ := by
  have hs := (isBalanced_iff δ).mp hbal; rw [Fin.sum_univ_succ] at hs
  have ht : tailGapRow δ ⟨0, hm⟩ = ∑ j : Fin m, δ j.succ := by
    rw [tailGapRow_apply, Fin.sum_univ_succ]
    simp only [Fin.not_le.mpr (Fin.succ_pos _), ↓reduceIte, zero_add]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [Fin.le_iff_val_le_val]
  omega

/-- Recovering `δ j.succ` from consecutive entries of `tailGapRow δ`. -/
theorem tailGapRow_sub_succ {m : ℕ} (δ : Fin (m + 1) → ℤ) (j : Fin m) :
    δ j.succ = tailGapRow δ j -
      if h : j.val + 1 < m then tailGapRow δ ⟨j.val + 1, h⟩ else 0 := by
  rw [tailGapRow_apply]; split_ifs with h
  · rw [tailGapRow_apply, ← Finset.sum_sub_distrib]
    have hsum : ∑ i : Fin (m + 1), ((if j.succ ≤ i then δ i else 0) -
        if (⟨j.val + 1, h⟩ : Fin m).succ ≤ i then δ i else 0) =
        ∑ i : Fin (m + 1), if i = j.succ then δ i else 0 :=
      Finset.sum_congr rfl fun i _ ↦ by
        split_ifs <;>
          (simp only [Fin.ext_iff, Fin.le_iff_val_le_val, Fin.val_succ] at *; omega)
    rw [hsum, Finset.sum_ite_eq']; simp
  · rw [sub_zero]
    have hsum : ∑ i : Fin (m + 1), (if j.succ ≤ i then δ i else 0) =
        ∑ i : Fin (m + 1), if i = j.succ then δ i else 0 :=
      Finset.sum_congr rfl fun i _ ↦ by
        have hiff : j.succ ≤ i ↔ i = j.succ := by
          have := i.isLt; simp only [Fin.le_iff_val_le_val, Fin.ext_iff, Fin.val_succ]; omega
        simp [hiff]
    rw [hsum, Finset.sum_ite_eq']; simp

/-- A balanced vector vanishes iff its `tailGapRow` vanishes. -/
theorem IsBalanced.tailGapRow_eq_zero_iff {m : ℕ} {δ : Fin (m + 1) → ℤ} (hbal : IsBalanced δ) :
    tailGapRow δ = 0 ↔ δ = 0 := by
  refine ⟨fun hz ↦ ?_, by rintro rfl; simp⟩
  rcases m with _ | n
  · ext i; rw [Fin.eq_zero i]; simpa [Fin.sum_univ_one] using (isBalanced_iff δ).mp hbal
  · ext i; refine Fin.cases ?_ (fun j ↦ ?_) i
    · rw [hbal.zero_eq_neg_tailGapRow_zero (Nat.succ_pos n), hz]; simp
    · rw [tailGapRow_sub_succ δ j, hz]; simp

/-- Any nonzero balanced relation vanishing on a strictly increasing real alphabet has mass
`≥ 2`. -/
theorem two_le_balancedMass_of_strictMono {m : ℕ} {T : Fin m → ℝ} (hT : StrictMono T)
    {δ : Fin m → ℤ} (hbal : IsBalanced δ) (hne : δ ≠ 0) (hdot : dotReal T δ = 0) :
    2 ≤ balancedMass δ := by
  by_contra hlt
  have h1 : balancedMass δ = 1 := by
    rcases (by omega : balancedMass δ = 0 ∨ balancedMass δ = 1) with h0 | h1
    · exact absurd (hbal.balancedMass_eq_zero_iff.mp h0) hne
    · exact h1
  have hsum : ∑ i : Fin m, (δ i).natAbs = 2 := by
    have := hbal.two_mul_balancedMass_eq_sum_natAbs; omega
  have hex_pos {v : Fin m → ℤ} (hv : ∑ i : Fin m, (v i).toNat = 1) : ∃ p : Fin m, 0 < v p := by
    by_contra h; push Not at h
    have : ∑ i : Fin m, (v i).toNat = 0 := Finset.sum_eq_zero fun i _ ↦ Int.toNat_of_nonpos (h i)
    omega
  obtain ⟨p, hp⟩ := hex_pos (by simpa [balancedMass_def] using h1)
  obtain ⟨n, hn⟩ := hex_pos (by simpa [balancedMass_def] using hbal.balancedMass_neg_eq.trans h1)
  have hn' : δ n < 0 := by omega
  have hpn : p ≠ n := fun h ↦ by subst h; omega
  have hsub := Finset.add_sum_erase (Finset.univ : Finset (Fin m)) (fun i ↦ (δ i).natAbs)
    (Finset.mem_univ p)
  have hsub2 := Finset.add_sum_erase (Finset.univ.erase p) (fun i ↦ (δ i).natAbs)
    (Finset.mem_erase.mpr ⟨hpn.symm, Finset.mem_univ n⟩)
  rw [← hsub2, hsum] at hsub
  have hp1 : δ p = 1 := by omega
  have hn1 : δ n = -1 := by omega
  have hz (i : Fin m) (hi : i ∈ (Finset.univ.erase p).erase n) : (δ i : ℝ) * T i = 0 := by
    have : (δ i).natAbs = 0 := (Finset.sum_eq_zero_iff.mp (by omega :
      ∑ j ∈ (Finset.univ.erase p).erase n, (δ j).natAbs = 0)) i hi
    simp [Int.natAbs_eq_zero.mp this]
  rw [dotReal_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ p),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hpn.symm, Finset.mem_univ n⟩),
    Finset.sum_eq_zero hz] at hdot
  simp only [hp1, hn1, Int.cast_one, Int.cast_neg, one_mul, neg_mul, add_zero] at hdot
  exact hpn (hT.injective (by linarith))

private lemma exists_pos_of_sum_mul_eq_zero {m : ℕ} {v : Fin m → ℤ} {c : Fin m → ℝ}
    (hv : v ≠ 0) (hc : ∀ j, 0 < c j) (hsum : ∑ j : Fin m, (v j : ℝ) * c j = 0) :
    ∃ j : Fin m, 0 < v j := by
  by_contra hno; push Not at hno; obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hv
  have ht : (v j₀ : ℝ) * c j₀ < 0 :=
    mul_neg_of_neg_of_pos (by exact_mod_cast lt_of_le_of_ne (hno j₀) hj₀) (hc j₀)
  have hr : ∑ j ∈ Finset.univ.erase j₀, (v j : ℝ) * c j ≤ 0 :=
    Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hno j) (hc j).le
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)] at hsum; linarith

/-- If a nonzero balanced `δ` vanishes on strictly increasing `T`, then `tailGapRow δ` takes both
positive and negative values. -/
theorem tailGapRow_pos_and_neg_of_strictMono {m : ℕ} {T : Fin (m + 1) → ℝ} (hT : StrictMono T)
    {δ : Fin (m + 1) → ℤ} (hbal : IsBalanced δ) (hne : δ ≠ 0) (hdot : dotReal T δ = 0) :
    (∃ j₁ : Fin m, 0 < tailGapRow δ j₁) ∧ (∃ j₂ : Fin m, tailGapRow δ j₂ < 0) := by
  have hA : tailGapRow δ ≠ 0 := fun hz ↦ hne (hbal.tailGapRow_eq_zero_iff.mp hz)
  have hsum : ∑ j : Fin m, (tailGapRow δ j : ℝ) * (T j.succ - T j.castSucc) = 0 := by
    rw [← hbal.dotReal_eq_sum_tailGapRow T, hdot]
  have hg : ∀ j : Fin m, 0 < T j.succ - T j.castSucc :=
    fun j ↦ sub_pos.mpr (hT Fin.castSucc_lt_succ)
  refine ⟨exists_pos_of_sum_mul_eq_zero hA hg hsum, ?_⟩
  obtain ⟨j, hj⟩ := exists_pos_of_sum_mul_eq_zero (v := -tailGapRow δ) (by simp [hA]) hg
    (by simpa [Finset.sum_neg_distrib] using neg_eq_zero.mpr hsum)
  exact ⟨j, by simp only [Pi.neg_apply] at hj; omega⟩

/-- Merge adjacent coordinates `i.castSucc` and `i.succ` of `δ : Fin (n + 2) → ℤ`. -/
def mergeAdjacent {n : ℕ} (δ : Fin (n + 2) → ℤ) (i : Fin (n + 1)) : Fin (n + 1) → ℤ :=
  fun k ↦ if k.val < i.val then δ k.castSucc
    else if k.val = i.val then δ i.castSucc + δ i.succ else δ k.succ
/-- Definitional unfolding of `mergeAdjacent`. -/
theorem mergeAdjacent_def {n : ℕ} (δ : Fin (n + 2) → ℤ) (i : Fin (n + 1)) :
    mergeAdjacent δ i = fun k ↦ if k.val < i.val then δ k.castSucc
      else if k.val = i.val then δ i.castSucc + δ i.succ else δ k.succ := by rfl
/-- Pointwise evaluation of `mergeAdjacent`. -/
@[simp, grind =] theorem mergeAdjacent_apply {n : ℕ} (δ : Fin (n + 2) → ℤ) (i k : Fin (n + 1)) :
    mergeAdjacent δ i k = if k.val < i.val then δ k.castSucc
      else if k.val = i.val then δ i.castSucc + δ i.succ else δ k.succ := by rfl

private lemma val_succAbove {n : ℕ} (i : Fin (n + 1)) (k : Fin n) :
    (i.succAbove k).val = if k.val < i.val then k.val else k.val + 1 := by
  by_cases h : k.val < i.val
  · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr h)]; simp [h]
  · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_iff_val_le_val.mpr (by simp; omega))]; simp [h]

private lemma mergeAdjacent_eq_succAbove {n : ℕ} (δ : Fin (n + 2) → ℤ) (i x : Fin (n + 1)) :
    mergeAdjacent δ i x = δ (i.succ.succAbove x) + (if x = i then δ i.succ else 0) := by
  rw [mergeAdjacent_apply]; by_cases hlt : x.val < i.val
  · have hs : i.succ.succAbove x = x.castSucc :=
      Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by simp; omega))
    simp [hlt, hs, show x ≠ i from fun h ↦ by subst h; omega]
  · by_cases heq : x.val = i.val
    · obtain rfl : x = i := Fin.ext heq
      have hs : x.succ.succAbove x = x.castSucc :=
        Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by simp))
      simp [hs]
    · have hs : i.succ.succAbove x = x.succ :=
        Fin.succAbove_of_le_castSucc _ _ (Fin.le_iff_val_le_val.mpr (by simp; omega))
      simp [hlt, heq, hs, show x ≠ i from fun h ↦ heq (congrArg Fin.val h)]

/-- `mergeAdjacent` preserves `IsBalanced`. -/
theorem isBalanced_mergeAdjacent {n : ℕ} {δ : Fin (n + 2) → ℤ} (hbal : IsBalanced δ)
    (i : Fin (n + 1)) : IsBalanced (mergeAdjacent δ i) := by
  rw [isBalanced_iff, Finset.sum_congr rfl fun x _ ↦ mergeAdjacent_eq_succAbove δ i x,
    Finset.sum_add_distrib, Finset.sum_ite_eq']
  simpa [add_comm, ← Fin.sum_univ_succAbove δ i.succ] using (isBalanced_iff δ).mp hbal

/-- Deleting gap `i` from `tailGapRow δ` yields `tailGapRow (mergeAdjacent δ i)`. -/
theorem tailGapRow_mergeAdjacent {n : ℕ} (δ : Fin (n + 2) → ℤ) (i : Fin (n + 1)) :
    tailGapRow (mergeAdjacent δ i) = tailGapRow δ ∘ i.succAbove := by
  ext k; rw [tailGapRow_apply, Function.comp_apply, tailGapRow_apply]
  have hiff₁ (x : Fin (n + 1)) : k.succ ≤ x ↔ (i.succAbove k).succ ≤ i.succ.succAbove x := by
    simp only [Fin.le_iff_val_le_val, Fin.val_succ, val_succAbove]; split_ifs <;> omega
  have hiff₂ : k.succ ≤ i ↔ (i.succAbove k).succ ≤ i.succ := by
    simp only [Fin.le_iff_val_le_val, Fin.val_succ, val_succAbove]; split_ifs <;> omega
  have hterm (x : Fin (n + 1)) : (if k.succ ≤ x then mergeAdjacent δ i x else 0) =
      (if (i.succAbove k).succ ≤ i.succ.succAbove x then δ (i.succ.succAbove x) else 0) +
        (if x = i then (if (i.succAbove k).succ ≤ i.succ then δ i.succ else 0) else 0) := by
    rw [mergeAdjacent_eq_succAbove]; simp only [← hiff₁ x, ← hiff₂]
    by_cases hxi : x = i <;> [subst hxi; simp [hxi]]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun x _ ↦ hterm x, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  rw [add_comm, ← Fin.sum_univ_succAbove
    (fun y : Fin (n + 2) ↦ if (i.succAbove k).succ ≤ y then δ y else 0) i.succ]

private lemma balancedMass_eq_succAbove {n : ℕ} (δ : Fin (n + 2) → ℤ) (i : Fin (n + 1)) :
    balancedMass δ = ∑ x : Fin (n + 1),
      ((δ (i.succ.succAbove x)).toNat + if x = i then (δ i.succ).toNat else 0) := by
  rw [balancedMass_def, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp [Fin.sum_univ_succAbove _ i.succ, add_comm]

private lemma mergeAdjacent_toNat_le {n : ℕ} (δ : Fin (n + 2) → ℤ) (i x : Fin (n + 1)) :
    (mergeAdjacent δ i x).toNat ≤
      (δ (i.succ.succAbove x)).toNat + if x = i then (δ i.succ).toNat else 0 := by
  by_cases hxi : x = i
  · subst hxi
    have hsi : x.succ.succAbove x = x.castSucc :=
      Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by simp))
    simp only [mergeAdjacent_eq_succAbove, hsi, ↓reduceIte]; omega
  · simp only [mergeAdjacent_eq_succAbove, hxi, ↓reduceIte, add_zero, le_rfl]

/-- Merging adjacent coordinates does not increase `balancedMass`. -/
theorem balancedMass_mergeAdjacent_le {n : ℕ} (δ : Fin (n + 2) → ℤ) (i : Fin (n + 1)) :
    balancedMass (mergeAdjacent δ i) ≤ balancedMass δ := by
  rw [balancedMass_def, balancedMass_eq_succAbove δ i]
  exact Finset.sum_le_sum fun x _ ↦ mergeAdjacent_toNat_le δ i x

/-- Merging adjacent coordinates of opposite signs strictly decreases `balancedMass`. -/
theorem balancedMass_mergeAdjacent_lt {n : ℕ} {δ : Fin (n + 2) → ℤ} {i : Fin (n + 1)}
    (hsign : δ i.castSucc * δ i.succ < 0) :
    balancedMass (mergeAdjacent δ i) < balancedMass δ := by
  rw [balancedMass_def, balancedMass_eq_succAbove δ i]
  refine Finset.sum_lt_sum (fun x _ ↦ mergeAdjacent_toNat_le δ i x) ⟨i, Finset.mem_univ i, ?_⟩
  have hsi : i.succ.succAbove i = i.castSucc :=
    Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by simp))
  simp only [mergeAdjacent_eq_succAbove, hsi, ↓reduceIte]
  rcases mul_neg_iff.mp hsign with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

/-- A nonzero vector `δ : Fin m → ℤ` has positive `alphabetGcd`. -/
theorem alphabetGcd_pos_of_ne_zero {m : ℕ} {δ : Fin m → ℤ} (hne : δ ≠ 0) : 0 < alphabetGcd δ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  rw [alphabetGcd_def, Nat.pos_iff_ne_zero, ne_eq, Finset.gcd_eq_zero_iff]; push Not
  exact ⟨i, Finset.mem_univ i, Int.natAbs_ne_zero.mpr hi⟩

private lemma alphabetGcd_mul_gcdReduce_rel {m : ℕ} (δ : Fin m → ℤ) (i : Fin m) :
    (alphabetGcd δ : ℤ) * gcdReduce δ i = δ i :=
  Int.mul_ediv_cancel' (Int.ofNat_dvd_left.mpr (Finset.gcd_dvd (Finset.mem_univ i)))

/-- `gcdReduce` preserves `IsBalanced`. -/
theorem isBalanced_gcdReduce {m : ℕ} {δ : Fin m → ℤ} (hbal : IsBalanced δ) :
    IsBalanced (gcdReduce δ) := by
  by_cases h0 : δ = 0
  · subst h0; simp [gcdReduce_def]
  · have hg : (alphabetGcd δ : ℤ) ≠ 0 := by exact_mod_cast (alphabetGcd_pos_of_ne_zero h0).ne'
    rw [isBalanced_iff]
    have hmul : (alphabetGcd δ : ℤ) * ∑ i : Fin m, gcdReduce δ i = 0 := by
      rw [Finset.mul_sum]; simpa [alphabetGcd_mul_gcdReduce_rel] using (isBalanced_iff δ).mp hbal
    exact (mul_eq_zero.mp hmul).resolve_left hg

/-- Dividing a nonzero vector `δ` by `alphabetGcd δ` yields `alphabetGcd (gcdReduce δ) = 1`. -/
theorem alphabetGcd_gcdReduce_eq_one {m : ℕ} {δ : Fin m → ℤ} (hne : δ ≠ 0) :
    alphabetGcd (gcdReduce δ) = 1 := by
  have hg := alphabetGcd_pos_of_ne_zero hne
  have hdvd : alphabetGcd δ * alphabetGcd (gcdReduce δ) ∣ alphabetGcd δ := by
    rw [alphabetGcd_def]; refine Finset.dvd_gcd fun i _ ↦ ?_
    rw [show (δ i).natAbs = alphabetGcd δ * (gcdReduce δ i).natAbs by
      rw [← alphabetGcd_mul_gcdReduce_rel δ i, Int.natAbs_mul, Int.natAbs_natCast]]
    exact Nat.mul_dvd_mul_left _ (Finset.gcd_dvd (Finset.mem_univ i))
  exact Nat.dvd_one.mp ((Nat.mul_dvd_mul_iff_left hg).mp (by simpa using hdvd))

/-- Multiplying `balancedMass (gcdReduce δ)` by `alphabetGcd δ` recovers `balancedMass δ`. -/
theorem balancedMass_gcdReduce_mul {m : ℕ} (δ : Fin m → ℤ) :
    alphabetGcd δ * balancedMass (gcdReduce δ) = balancedMass δ := by
  have hsmul : (alphabetGcd δ : ℕ) • gcdReduce δ = δ := by
    ext i; simp [alphabetGcd_mul_gcdReduce_rel]
  rw [← balancedMass_nsmul, hsmul]

/-- `gcdReduce` never increases `balancedMass`. -/
theorem balancedMass_gcdReduce_le {m : ℕ} (δ : Fin m → ℤ) :
    balancedMass (gcdReduce δ) ≤ balancedMass δ := by
  by_cases h0 : δ = 0
  · subst h0; simp [gcdReduce_def, balancedMass_def]
  · rw [← balancedMass_gcdReduce_mul δ]
    exact Nat.le_mul_of_pos_left _ (alphabetGcd_pos_of_ne_zero h0)

end TailSumsAndMerges

section RankOneSupportReduction

/-- Genuine mass-dropping ordering facet (`M-lem:rank-one-support` (2)): collapsing adjacent
coordinates `i` and `i + 1` gives a nonzero balanced 4-vector whose tail row takes both signs and
whose gcd-reduced primitive relation has mass strictly less than `μ`. -/
def HasMassDropFacet (δ : Fin 5 → ℤ) (μ : ℕ) : Prop :=
  ∃ i : Fin 4, mergeAdjacent δ i ≠ 0 ∧ (∃ a : Fin 3, 0 < tailGapRow (mergeAdjacent δ i) a) ∧
    (∃ b : Fin 3, tailGapRow (mergeAdjacent δ i) b < 0) ∧
    balancedMass (gcdReduce (mergeAdjacent δ i)) < μ
/-- Definitional unfolding of `HasMassDropFacet`. -/
theorem hasMassDropFacet_def (δ : Fin 5 → ℤ) (μ : ℕ) :
    HasMassDropFacet δ μ = (∃ i : Fin 4, mergeAdjacent δ i ≠ 0 ∧
      (∃ a : Fin 3, 0 < tailGapRow (mergeAdjacent δ i) a) ∧
      (∃ b : Fin 3, tailGapRow (mergeAdjacent δ i) b < 0) ∧
      balancedMass (gcdReduce (mergeAdjacent δ i)) < μ) := by rfl
@[simp, grind =] theorem hasMassDropFacet_iff (δ : Fin 5 → ℤ) (μ : ℕ) :
    HasMassDropFacet δ μ ↔ ∃ i : Fin 4, mergeAdjacent δ i ≠ 0 ∧
      (∃ a : Fin 3, 0 < tailGapRow (mergeAdjacent δ i) a) ∧
      (∃ b : Fin 3, tailGapRow (mergeAdjacent δ i) b < 0) ∧
      balancedMass (gcdReduce (mergeAdjacent δ i)) < μ := by rfl

/-- Two-zero-gap ordering face (`M-lem:rank-one-support` (3)): setting gap `j` to `0` forces the
nonzero gap coefficient `k` to have `g_k = 0`, leaving the remaining two gaps free. -/
def HasTwoZeroGapFace (δ : Fin 5 → ℤ) : Prop :=
  ∃ j k : Fin 4, j ≠ k ∧ tailGapRow δ j ≠ 0 ∧ tailGapRow δ k ≠ 0 ∧
    ∀ m : Fin 4, m ≠ j → m ≠ k → tailGapRow δ m = 0
/-- Definitional unfolding of `HasTwoZeroGapFace`. -/
theorem hasTwoZeroGapFace_def (δ : Fin 5 → ℤ) :
    HasTwoZeroGapFace δ = (∃ j k : Fin 4, j ≠ k ∧ tailGapRow δ j ≠ 0 ∧ tailGapRow δ k ≠ 0 ∧
      ∀ m : Fin 4, m ≠ j → m ≠ k → tailGapRow δ m = 0) := by rfl
@[simp, grind =] theorem hasTwoZeroGapFace_iff (δ : Fin 5 → ℤ) :
    HasTwoZeroGapFace δ ↔ ∃ j k : Fin 4, j ≠ k ∧ tailGapRow δ j ≠ 0 ∧ tailGapRow δ k ≠ 0 ∧
      ∀ m : Fin 4, m ≠ j → m ≠ k → tailGapRow δ m = 0 := by rfl

/-- Outer-free three-anchor support `{0, 1, 3}` (`M-lem:rank-one-support` (4)). -/
def IsThreeAnchorSupport (δ : Fin 5 → ℤ) (μ : ℕ) : Prop :=
  ∃ s : ℕ, 1 ≤ s ∧ s < μ ∧ Nat.gcd s μ = 1 ∧
    δ = ![-((μ : ℤ) - (s : ℤ)), (μ : ℤ), 0, -(s : ℤ), 0]
/-- Definitional unfolding of `IsThreeAnchorSupport`. -/
theorem isThreeAnchorSupport_def (δ : Fin 5 → ℤ) (μ : ℕ) :
    IsThreeAnchorSupport δ μ = (∃ s : ℕ, 1 ≤ s ∧ s < μ ∧ Nat.gcd s μ = 1 ∧
      δ = ![-((μ : ℤ) - (s : ℤ)), (μ : ℤ), 0, -(s : ℤ), 0]) := by rfl
@[simp, grind =] theorem isThreeAnchorSupport_iff (δ : Fin 5 → ℤ) (μ : ℕ) :
    IsThreeAnchorSupport δ μ ↔ ∃ s : ℕ, 1 ≤ s ∧ s < μ ∧ Nat.gcd s μ = 1 ∧
      δ = ![-((μ : ℤ) - (s : ℤ)), (μ : ℤ), 0, -(s : ℤ), 0] := by rfl

/-- Coprime middle-free support (`M-lem:rank-one-support` (5)). -/
def IsMiddleFreeCoprime (δ : Fin 5 → ℤ) (μ : ℕ) : Prop :=
  ∃ R u N : ℕ, 0 < R ∧ 0 < u ∧ 0 < N ∧ μ = R + u + N ∧ Nat.gcd N μ = 1 ∧
    δ = ![(R : ℤ), (u : ℤ), 0, -(μ : ℤ), (N : ℤ)]
/-- Definitional unfolding of `IsMiddleFreeCoprime`. -/
theorem isMiddleFreeCoprime_def (δ : Fin 5 → ℤ) (μ : ℕ) :
    IsMiddleFreeCoprime δ μ = (∃ R u N : ℕ, 0 < R ∧ 0 < u ∧ 0 < N ∧ μ = R + u + N ∧
      Nat.gcd N μ = 1 ∧ δ = ![(R : ℤ), (u : ℤ), 0, -(μ : ℤ), (N : ℤ)]) := by rfl
@[simp, grind =] theorem isMiddleFreeCoprime_iff (δ : Fin 5 → ℤ) (μ : ℕ) :
    IsMiddleFreeCoprime δ μ ↔ ∃ R u N : ℕ, 0 < R ∧ 0 < u ∧ 0 < N ∧ μ = R + u + N ∧
      Nat.gcd N μ = 1 ∧ δ = ![(R : ℤ), (u : ℤ), 0, -(μ : ℤ), (N : ℤ)] := by rfl

private lemma coords_eq_tailGapRow {δ : Fin 5 → ℤ} (hbal : IsBalanced δ) :
    δ 0 = -tailGapRow δ 0 ∧ δ 1 = tailGapRow δ 0 - tailGapRow δ 1 ∧
      δ 2 = tailGapRow δ 1 - tailGapRow δ 2 ∧ δ 3 = tailGapRow δ 2 - tailGapRow δ 3 ∧
      δ 4 = tailGapRow δ 3 :=
  ⟨hbal.zero_eq_neg_tailGapRow_zero (by omega), by simpa using tailGapRow_sub_succ δ 0,
    by simpa using tailGapRow_sub_succ δ 1, by simpa using tailGapRow_sub_succ δ 2,
    by simpa using tailGapRow_sub_succ δ 3⟩

private lemma hasMassDropFacet_of_mul_neg {δ : Fin 5 → ℤ} {i : Fin 4}
    (hsign : δ i.castSucc * δ i.succ < 0) (ha : ∃ a : Fin 4, a ≠ i ∧ 0 < tailGapRow δ a)
    (hb : ∃ b : Fin 4, b ≠ i ∧ tailGapRow δ b < 0) :
    HasMassDropFacet δ (balancedMass δ) := by
  obtain ⟨a, hai, ha_pos⟩ := ha; obtain ⟨b, hbi, hb_neg⟩ := hb
  obtain ⟨a', rfl⟩ := Fin.exists_succAbove_eq hai; obtain ⟨b', rfl⟩ := Fin.exists_succAbove_eq hbi
  have ha' : 0 < tailGapRow (mergeAdjacent δ i) a' := by rw [tailGapRow_mergeAdjacent]; exact ha_pos
  have hb' : tailGapRow (mergeAdjacent δ i) b' < 0 := by rw [tailGapRow_mergeAdjacent]; exact hb_neg
  exact ⟨i, fun hz ↦ by rw [hz, tailGapRow_zero] at ha'; simp at ha', ⟨a', ha'⟩, ⟨b', hb'⟩,
    (balancedMass_gcdReduce_le _).trans_lt (balancedMass_mergeAdjacent_lt hsign)⟩

private lemma drop_of_two_pos_no_middle {δ : Fin 5 → ℤ} (hbal : IsBalanced δ) (h1 : δ 1 ≠ 0)
    (h2 : δ 2 ≠ 0) (h3 : δ 3 ≠ 0)
    (hpos2 : ∃ p₁ p₂ : Fin 4, p₁ ≠ p₂ ∧ 0 < tailGapRow δ p₁ ∧ 0 < tailGapRow δ p₂)
    (hneg : ∃ n : Fin 4, tailGapRow δ n < 0) :
    HasMassDropFacet δ (balancedMass δ) := by
  obtain ⟨p₁, p₂, hp12, hp1, hp2⟩ := hpos2; obtain ⟨n, hn⟩ := hneg
  obtain ⟨p₀, _, hp₀⟩ := Finset.exists_max_image Finset.univ (tailGapRow δ) Finset.univ_nonempty
  have hp₀_pos : 0 < tailGapRow δ p₀ := lt_of_lt_of_le hp1 (hp₀ p₁ (Finset.mem_univ p₁))
  have ha : ∃ a : Fin 4, a ≠ p₀ ∧ 0 < tailGapRow δ a :=
    if h : p₁ = p₀ then ⟨p₂, by rw [← h]; exact hp12.symm, hp2⟩ else ⟨p₁, h, hp1⟩
  have hb : ∃ b : Fin 4, b ≠ p₀ ∧ tailGapRow δ b < 0 := ⟨n, fun h ↦ by rw [h] at hn; omega, hn⟩
  obtain ⟨hd0, hd1, hd2, hd3, hd4⟩ := coords_eq_tailGapRow hbal
  have hlt (j : Fin 4) : tailGapRow δ j ≤ tailGapRow δ p₀ := hp₀ j (Finset.mem_univ j)
  rcases (by omega : p₀.val = 0 ∨ p₀.val = 1 ∨ p₀.val = 2 ∨ p₀.val = 3) with h | h | h | h
  · obtain rfl : p₀ = 0 := Fin.ext h; have := hlt 1; exact hasMassDropFacet_of_mul_neg (i := 0)
      (by change δ 0 * δ 1 < 0; rw [hd0, hd1]; exact mul_neg_of_neg_of_pos (by omega) (by omega))
      ha hb
  · obtain rfl : p₀ = 1 := Fin.ext h; have := hlt 0; have := hlt 2
    exact hasMassDropFacet_of_mul_neg (i := 1)
      (by change δ 1 * δ 2 < 0; rw [hd1, hd2]; exact mul_neg_of_neg_of_pos (by omega) (by omega))
      ha hb
  · obtain rfl : p₀ = 2 := Fin.ext h; have := hlt 1; have := hlt 3
    exact hasMassDropFacet_of_mul_neg (i := 2)
      (by change δ 2 * δ 3 < 0; rw [hd2, hd3]; exact mul_neg_of_neg_of_pos (by omega) (by omega))
      ha hb
  · obtain rfl : p₀ = 3 := Fin.ext h; have := hlt 2; exact hasMassDropFacet_of_mul_neg (i := 3)
      (by change δ 3 * δ 4 < 0; rw [hd3, hd4]; exact mul_neg_of_neg_of_pos (by omega) (by omega))
      ha hb

private lemma rank_one_three_anchor_aux {δ : Fin 5 → ℤ} (hbal : IsBalanced δ)
    (hgcd : alphabetGcd δ = 1) (h12 : tailGapRow δ 1 = tailGapRow δ 2) (h3 : tailGapRow δ 3 = 0)
    (hpos : 0 < tailGapRow δ 0) (hneg : tailGapRow δ 1 < 0) :
    IsThreeAnchorSupport δ (balancedMass δ) := by
  obtain ⟨hd0, hd1, hd2, hd3, hd4⟩ := coords_eq_tailGapRow hbal; set μ := balancedMass δ
  have hd2_0 : δ 2 = 0 := by omega
  have hd4_0 : δ 4 = 0 := by omega
  have hμ_eq : (μ : ℤ) = tailGapRow δ 0 - tailGapRow δ 1 := by
    have hsum : μ = (δ 0).toNat + (δ 1).toNat + (δ 2).toNat + (δ 3).toNat + (δ 4).toNat := by
      rw [show μ = balancedMass δ from rfl, balancedMass_def, Fin.sum_univ_five]
    rw [hd0, hd1, hd2_0, hd3, h3, ← h12, hd4_0] at hsum; omega
  set s := (-tailGapRow δ 1).toNat
  have hs_eq : (s : ℤ) = -tailGapRow δ 1 := by dsimp [s]; omega
  have hgcd_s : Nat.gcd s μ = 1 := by
    refine Nat.dvd_one.mp ?_; rw [← hgcd, alphabetGcd_def]; refine Finset.dvd_gcd fun i _ ↦ ?_
    have hds := Nat.gcd_dvd_left s μ; have hdm := Nat.gcd_dvd_right s μ
    have hd0n : (δ 0).natAbs = μ - s := by rw [hd0]; omega
    have hd1n : (δ 1).natAbs = μ := by rw [hd1]; omega
    have hd3n : (δ 3).natAbs = s := by rw [hd3, h3, ← h12]; omega
    fin_cases i <;> simp [hd0n, hd1n, hd2_0, hd3n, hd4_0, Nat.dvd_sub hdm hds, hdm, hds]
  refine ⟨s, by omega, by omega, hgcd_s, ?_⟩
  ext i; fin_cases i <;> simp [hd0, hd1, hd2_0, hd3, hd4_0, h12, h3] <;> omega

private lemma three_anchor_of_tail3_zero {δ' : Fin 5 → ℤ} (hbal' : IsBalanced δ')
    (hgcd' : alphabetGcd δ' = 1) (h12' : tailGapRow δ' 1 = tailGapRow δ' 2)
    (h3' : tailGapRow δ' 3 = 0) (hp : ∃ p : Fin 4, 0 < tailGapRow δ' p)
    (hn : ∃ n : Fin 4, tailGapRow δ' n < 0) :
    ∃ bNeg : Bool, IsThreeAnchorSupport (symRel false bNeg δ') (balancedMass δ') := by
  obtain ⟨p, hp⟩ := hp; obtain ⟨n, hn⟩ := hn
  have hopp : (0 < tailGapRow δ' 0 ∧ tailGapRow δ' 1 < 0) ∨
      (tailGapRow δ' 0 < 0 ∧ 0 < tailGapRow δ' 1) := by
    fin_cases p <;> fin_cases n <;> simp_all <;> omega
  rcases hopp with ⟨hp0, hn1⟩ | ⟨hn0, hp1⟩
  · exact ⟨false, by simpa using rank_one_three_anchor_aux hbal' hgcd' h12' h3' hp0 hn1⟩
  · have hgcd_n : alphabetGcd (-δ') = 1 := by
      simpa using (alphabetGcd_symRel false true δ').trans hgcd'
    have h3n := rank_one_three_anchor_aux hbal'.neg hgcd_n
      (by simp [h12']) (by simp [h3']) (by simp; omega) (by simp; omega)
    rw [hbal'.balancedMass_neg_eq] at h3n; exact ⟨true, by simpa using h3n⟩

private lemma rank_one_middle_zero_normalized {δ : Fin 5 → ℤ} (hbal : IsBalanced δ)
    (h0 : tailGapRow δ 0 < 0) (h12 : tailGapRow δ 1 = tailGapRow δ 2) (h1 : tailGapRow δ 1 < 0)
    (h3 : 0 < tailGapRow δ 3) (hne01 : tailGapRow δ 0 ≠ tailGapRow δ 1) :
    HasMassDropFacet δ (balancedMass δ) ∨ IsMiddleFreeCoprime δ (balancedMass δ) := by
  obtain ⟨hd0, hd1, hd2, hd3, hd4⟩ := coords_eq_tailGapRow hbal
  rcases lt_or_gt_of_ne hne01 with hlt | hgt
  · exact Or.inl (hasMassDropFacet_of_mul_neg (i := 0)
      (by change δ 0 * δ 1 < 0; rw [hd0, hd1]; exact mul_neg_of_pos_of_neg (by omega) (by omega))
      ⟨3, by decide, h3⟩ ⟨1, by decide, h1⟩)
  · set R := (-tailGapRow δ 0).toNat; set P := (-tailGapRow δ 1).toNat
    set u := P - R; set N := (tailGapRow δ 3).toNat; set μ := balancedMass δ
    have hR : (R : ℤ) = -tailGapRow δ 0 := by dsimp [R]; omega
    have hP : (P : ℤ) = -tailGapRow δ 1 := by dsimp [P]; omega
    have hN : (N : ℤ) = tailGapRow δ 3 := by dsimp [N]; omega
    have hd2_0 : δ 2 = 0 := by omega
    have hμ_eq : μ = P + N := by
      have hsum : μ = (δ 0).toNat + (δ 1).toNat + (δ 2).toNat + (δ 3).toNat + (δ 4).toNat := by
        rw [show μ = balancedMass δ from rfl, balancedMass_def, Fin.sum_univ_five]
      rw [hd0, hd1, hd2_0, hd3, h12, hd4] at hsum; omega
    by_cases hg1 : 1 < Nat.gcd N μ
    · left; let η := mergeAdjacent δ 0
      have hη_eq : η = ![(P : ℤ), 0, -(μ : ℤ), (N : ℤ)] := by
        ext k; dsimp [η]; fin_cases k <;> simp [hd0, hd1, hd2_0, hd3, hd4, h12] <;> omega
      have htail : tailGapRow η = ![-(P : ℤ), -(P : ℤ), (N : ℤ)] := by
        ext k; rw [tailGapRow_mergeAdjacent]; fin_cases k <;> simp <;> omega
      have hη_ne : η ≠ 0 := fun hz ↦ by
        have := congrFun htail 2; rw [hz, tailGapRow_zero] at this; simp at this; omega
      have hgcd_dvd : Nat.gcd N μ ∣ alphabetGcd η := by
        rw [alphabetGcd_def]; refine Finset.dvd_gcd fun k _ ↦ ?_
        have hNd := Nat.gcd_dvd_left N μ; have hμd := Nat.gcd_dvd_right N μ
        have hPd : Nat.gcd N μ ∣ P := by rw [show P = μ - N by omega]; exact Nat.dvd_sub hμd hNd
        rw [hη_eq]; fin_cases k <;> simp [hPd, hμd, hNd]
      have hgcd_gt : 1 < alphabetGcd η :=
        lt_of_lt_of_le hg1 (Nat.le_of_dvd (alphabetGcd_pos_of_ne_zero hη_ne) hgcd_dvd)
      have hmul := balancedMass_gcdReduce_mul η
      rw [show balancedMass η = μ by rw [balancedMass_def, hη_eq, Fin.sum_univ_four]; simp [hμ_eq]]
        at hmul
      have hdrop : balancedMass (gcdReduce η) < μ := by
        nlinarith [show 0 < balancedMass (gcdReduce η) by
          by_contra h0; rw [show balancedMass (gcdReduce η) = 0 by omega, mul_zero] at hmul; omega]
      exact ⟨0, hη_ne, ⟨2, by rw [htail]; simp; omega⟩, ⟨0, by rw [htail]; simp; omega⟩, hdrop⟩
    · right
      have hgcd_ne : Nat.gcd N μ ≠ 0 := fun h ↦ by have := Nat.gcd_eq_zero_iff.mp h; omega
      refine ⟨R, u, N, by omega, by omega, by omega, by dsimp [u]; omega, by omega, ?_⟩
      ext i; fin_cases i <;> simp [hd0, hd1, hd2_0, hd3, hd4, h12] <;> omega

/-- **`M-lem:rank-one-support`**: every primitive balanced relation `δ : Fin 5 → ℤ` of mass `μ`
vanishing on a strictly increasing five-element real alphabet reduces, after optional coordinate
reflection and sign reversal `symRel bRev bNeg δ`, to one of five cases:
(1) `δ' 1 = 0 ∨ δ' 3 = 0`;
(2) a genuine mass-dropping ordering facet `HasMassDropFacet δ' μ`;
(3) a two-zero-gap ordering face `HasTwoZeroGapFace δ'`;
(4) the outer-free three-anchor support `{0, 1, 3}` (`IsThreeAnchorSupport δ' μ`);
(5) the coprime middle-free shape (`IsMiddleFreeCoprime δ' μ`). -/
theorem rank_one_support_reduction {T : Fin 5 → ℝ} (hT : StrictMono T) {δ : Fin 5 → ℤ}
    (hbal : IsBalanced δ) (hgcd : alphabetGcd δ = 1) (hdot : dotReal T δ = 0) :
    ∃ bRev bNeg : Bool,
      let δ' := symRel bRev bNeg δ; let μ := balancedMass δ
      (δ' 1 = 0 ∨ δ' 3 = 0) ∨ HasMassDropFacet δ' μ ∨ HasTwoZeroGapFace δ' ∨
        IsThreeAnchorSupport δ' μ ∨ IsMiddleFreeCoprime δ' μ := by
  have hne : δ ≠ 0 := fun h0 ↦ by
    subst h0
    have hz : (Finset.univ.gcd fun i : Fin 5 ↦ ((0 : Fin 5 → ℤ) i).natAbs) = 0 :=
      Finset.gcd_eq_zero_iff.mpr fun _ _ ↦ rfl
    rw [alphabetGcd_def, hz] at hgcd; omega
  obtain ⟨⟨p, hp⟩, ⟨n, hn⟩⟩ := tailGapRow_pos_and_neg_of_strictMono hT hbal hne hdot
  by_cases h13 : δ 1 = 0 ∨ δ 3 = 0
  · exact ⟨false, false, Or.inl (by simpa using h13)⟩
  push Not at h13; obtain ⟨h1, h3⟩ := h13
  by_cases h2 : δ 2 ≠ 0
  · by_cases hpos2 : ∃ p₁ p₂ : Fin 4, p₁ ≠ p₂ ∧ 0 < tailGapRow δ p₁ ∧ 0 < tailGapRow δ p₂
    · exact ⟨false, false, Or.inr (Or.inl (by
        simpa using drop_of_two_pos_no_middle hbal h1 h2 h3 hpos2 ⟨n, hn⟩))⟩
    · by_cases hneg2 : ∃ n₁ n₂ : Fin 4, n₁ ≠ n₂ ∧ tailGapRow δ n₁ < 0 ∧ tailGapRow δ n₂ < 0
      · obtain ⟨n₁, n₂, hn12, hn1, hn2⟩ := hneg2
        have hd := drop_of_two_pos_no_middle hbal.neg (by simp [h1]) (by simp [h2]) (by simp [h3])
          ⟨n₁, n₂, hn12, by simp; omega, by simp; omega⟩ ⟨p, by simp; omega⟩
        rw [hbal.balancedMass_neg_eq] at hd
        exact ⟨false, true, Or.inr (Or.inl (by simpa using hd))⟩
      · push Not at hpos2 hneg2
        refine ⟨false, false, Or.inr (Or.inr (Or.inl ?_))⟩; simp only [symRel_false_false]
        refine ⟨p, n, fun h ↦ by rw [h] at hp; omega, by omega, by omega, fun m hmp hmn ↦ ?_⟩
        have hnp : ¬ 0 < tailGapRow δ m := fun hm ↦
          hmp (by by_contra h; exact absurd hm (not_lt.mpr (hpos2 p m (Ne.symm h) hp)))
        have hnn : ¬ tailGapRow δ m < 0 := fun hm ↦
          hmn (by by_contra h; exact absurd hm (not_lt.mpr (hneg2 n m (Ne.symm h) hn)))
        omega
  push Not at h2; obtain ⟨hd0, hd1, hd2, hd3, hd4⟩ := coords_eq_tailGapRow hbal
  have h12 : tailGapRow δ 1 = tailGapRow δ 2 := by omega
  have hne01 : tailGapRow δ 0 ≠ tailGapRow δ 1 := by omega
  have hrev_idx : (0 : Fin 4).rev = 3 ∧ (1 : Fin 4).rev = 2 ∧
      (2 : Fin 4).rev = 1 ∧ (3 : Fin 4).rev = 0 := ⟨rfl, rfl, rfl, rfl⟩
  by_cases ha3 : tailGapRow δ 3 = 0
  · obtain ⟨bNeg, hb⟩ := three_anchor_of_tail3_zero hbal hgcd h12 ha3 ⟨p, hp⟩ ⟨n, hn⟩
    exact ⟨false, bNeg, Or.inr (Or.inr (Or.inr (Or.inl hb)))⟩
  by_cases ha0 : tailGapRow δ 0 = 0
  · obtain ⟨bNeg, hb⟩ := three_anchor_of_tail3_zero (isBalanced_symRel hbal true false)
      ((alphabetGcd_symRel true false δ).trans hgcd)
      (by simp [hbal.tailGapRow_rev, hrev_idx, h12])
      (by simp [hbal.tailGapRow_rev, hrev_idx, ha0])
      ⟨Fin.rev n, by simp [hbal.tailGapRow_rev]; omega⟩
      ⟨Fin.rev p, by simp [hbal.tailGapRow_rev]; omega⟩
    simp only [symRel_symRel, Bool.false_xor, Bool.xor_false, hbal.balancedMass_symRel] at hb
    exact ⟨true, bNeg, Or.inr (Or.inr (Or.inr (Or.inl hb)))⟩
  by_cases ha1 : tailGapRow δ 1 = 0
  · refine ⟨false, false, Or.inr (Or.inr (Or.inl ⟨0, 3, by decide, ?_, ?_, fun m _ _ ↦ ?_⟩))⟩
    · simpa using ha0
    · simpa using ha3
    · simp only [symRel_false_false]; fin_cases m <;> simp_all
  have hsame_or_opp : ((0 < tailGapRow δ 0 ∧ 0 < tailGapRow δ 3) ∨
      (tailGapRow δ 0 < 0 ∧ tailGapRow δ 3 < 0)) ∨
      ((tailGapRow δ 0 < 0 ∧ 0 < tailGapRow δ 3) ∨ (0 < tailGapRow δ 0 ∧ tailGapRow δ 3 < 0)) := by
    omega
  rcases hsame_or_opp with (⟨hp0, hp3⟩ | ⟨hn0, hn3⟩) | h03
  · have hm_neg : tailGapRow δ 1 < 0 := by fin_cases n <;> simp_all <;> omega
    exact ⟨false, false, Or.inr (Or.inl (by
      simpa using hasMassDropFacet_of_mul_neg (i := 0)
        (by change δ 0 * δ 1 < 0; rw [hd0, hd1]; exact mul_neg_of_neg_of_pos (by omega) (by omega))
        ⟨3, by decide, hp3⟩ ⟨1, by decide, hm_neg⟩))⟩
  · have hm_pos : 0 < tailGapRow δ 1 := by fin_cases p <;> simp_all <;> omega
    exact ⟨false, false, Or.inr (Or.inl (by
      simpa using hasMassDropFacet_of_mul_neg (i := 0)
        (by change δ 0 * δ 1 < 0; rw [hd0, hd1]; exact mul_neg_of_pos_of_neg (by omega) (by omega))
        ⟨1, by decide, hm_pos⟩ ⟨3, by decide, hn3⟩))⟩
  · have hcases : ∃ bRev bNeg : Bool, let δ' := symRel bRev bNeg δ
        tailGapRow δ' 0 < 0 ∧ tailGapRow δ' 1 = tailGapRow δ' 2 ∧ tailGapRow δ' 1 < 0 ∧
          0 < tailGapRow δ' 3 ∧ tailGapRow δ' 0 ≠ tailGapRow δ' 1 := by
      rcases h03 with ⟨hn0, hp3⟩ | ⟨hp0, hn3⟩ <;> rcases lt_or_gt_of_ne ha1 with hm_neg | hm_pos
      · exact ⟨false, false, by simpa using hn0, by simpa using h12,
          by simpa using hm_neg, by simpa using hp3, by simpa using hne01⟩
      · refine ⟨true, false, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp [hbal.tailGapRow_rev, hrev_idx, h12] <;> omega
      · refine ⟨true, true, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp [hbal.tailGapRow_rev, hrev_idx, h12] <;> omega
      · refine ⟨false, true, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [h12] <;> omega
    obtain ⟨bRev, bNeg, ha0', h12', hm1', ha3', hne01'⟩ := hcases
    have hres := rank_one_middle_zero_normalized (isBalanced_symRel hbal bRev bNeg)
      ha0' h12' hm1' ha3' hne01'
    rw [hbal.balancedMass_symRel] at hres
    rcases hres with h2' | h5'
    · exact ⟨bRev, bNeg, Or.inr (Or.inl h2')⟩
    · exact ⟨bRev, bNeg, Or.inr (Or.inr (Or.inr (Or.inr h5')))⟩

end RankOneSupportReduction

end Papers.arxiv_2609_08915

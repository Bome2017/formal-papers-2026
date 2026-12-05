module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Venkata Subbaiah Yerrapati, Rahul Dixit,
   Ajay Kumar Shukla, "Twisted Frobenius-Schur Indicators and Character Degree Sums in Dihedral
   Groups", arXiv:2605.22127, https://arxiv.org/abs/2605.22127. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_22127.Defs
public import PaperLib.GroupTheory.SpecificGroups.Dihedral

import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Automorphisms, Character Degrees, and Twisted Involutions of Dihedral Groups

This module formalizes the dihedral group results of `arXiv:2605.22127` under standard Lean
axioms, using `DihedralGroup l`, `DihedralGroup.affineMulEquivMulAut`, and `TauCeti`'s complex
character-table API:

1. Parameterization and characterization of `MulAut (DihedralGroup l)` for `3 ≤ l` via
   `dihedralAutParam`, `dihedralAutEquiv`, and `automorphism_characterization_of_dihedralGroup`,
   where `dihedralAutParam l a b` uniformly fixes `r 1 ↦ r (b : ZMod l)` and
   `sr 0 ↦ r a * sr 0`.
2. Irreducible complex character degrees of `DihedralGroup l` (`l > 0`) in the even and odd
   cases (`characterDegree_dihedralGroup_eq_one_or_two`, `degrres_irr_of_dihedral_even`,
   `degrres_irr_of_dihedral_odd`), and the character degree sum `characterDegreeSum_dihedralGroup`.
3. Counting identity-twisted involutions (`twistedInvolutionCount_one_dihedralGroup`) and proving
   `T(D_l) = m_e` (`characterDegreeSum_eq_twistedInvolutionCount_one_dihedralGroup`).
4. Exact count `twistedInvolutionCount_dihedralAutParam` for `dihedralAutParam l a b` and the
   sharp bounds `twistedInvolutionCount_le_one_dihedralGroup` (`m_e ≥ m_σ`) and
   `twistedInvolutionCount_le_characterDegreeSum_dihedralGroup` (`T(D_l) ≥ |S_α|`).

## Main declarations

* `dihedralAutParam`, `dihedralAutEquiv`, `automorphism_characterization_of_dihedralGroup`:
  explicit parameterization and characterization of `MulAut (DihedralGroup l)` for `3 ≤ l`.
* `characterDegree_dihedralGroup_eq_one_or_two`, `degrres_irr_of_dihedral_even`,
  `degrres_irr_of_dihedral_odd`: exact counts of degree-1 and degree-2 complex irreducible
  characters of `DihedralGroup l`.
* `characterDegreeSum_dihedralGroup`, `twistedInvolutionCount_one_dihedralGroup`,
  `characterDegreeSum_eq_twistedInvolutionCount_one_dihedralGroup`: exact evaluation of `T(D_l)`
  and `m_e`, establishing `T(D_l) = m_e`.
* `twistedInvolutionCount_dihedralAutParam`, `twistedInvolutionCount_le_one_dihedralGroup`,
  `twistedInvolutionCount_le_characterDegreeSum_dihedralGroup`,
  `card_twistedInvolutionSet_le_characterDegreeSum_dihedralGroup`: exact formula for `m_{f_{a,b}}`
  and proofs of `m_e ≥ m_σ` and `T(D_l) ≥ |S_α|` for all `0 < l` and `α : MulAut (DihedralGroup l)`.

## Source correspondence

* `main.tex`:
  - Lemma 1.5 (lines 127-129):
    `dihedralAutParam`, `dihedralAutEquiv`, `automorphism_characterization_of_dihedralGroup`.
  - Proposition 1.12 (lines 210-216):
    `characterDegree_dihedralGroup_eq_one_or_two`, `degrres_irr_of_dihedral_even`,
    `degrres_irr_of_dihedral_odd`.
  - Corollary 1.13 (lines 218-220):
    `characterDegreeSum_dihedralGroup`, `characterDegreeSum_dihedralGroup_even`,
    `characterDegreeSum_dihedralGroup_odd`.
  - Lemma 2.1 (lines 225-242): `twistedInvolutionCount_one_dihedralGroup`.
  - Lemma 2.2 (lines 244-246): `characterDegreeSum_eq_twistedInvolutionCount_one_dihedralGroup`.
  - Lemma 2.3 (lines 248-267):
    `twistedInvolutionCount_dihedralAutParam`, `twistedInvolutionCount_le_one_dihedralGroup`.
  - Corollary 2.4 (lines 270-272):
    `twistedInvolutionCount_le_characterDegreeSum_dihedralGroup`,
    `card_twistedInvolutionSet_le_characterDegreeSum_dihedralGroup`.
-/

public section

namespace Papers.arxiv_2605_22127

open TauCeti

/-! ### 1. Automorphism Characterization of `DihedralGroup l` -/

section Automorphisms

/-- The automorphism `f_{a,b}` of `DihedralGroup l` sending `r 1 ↦ r (b : ZMod l)` and
`sr 0 ↦ r a * sr 0` (equivalently `r k ↦ r (b * k)` and `sr k ↦ sr (b * k - a)`). -/
def dihedralAutParam (l : ℕ) (a : ZMod l) (b : (ZMod l)ˣ) : MulAut (DihedralGroup l) :=
  DihedralGroup.autOfAffine l ⟨Multiplicative.ofAdd (-a), b⟩

/-- Defining formula for `dihedralAutParam`. -/
theorem dihedralAutParam_def (l : ℕ) (a : ZMod l) (b : (ZMod l)ˣ) :
    dihedralAutParam l a b = DihedralGroup.autOfAffine l ⟨Multiplicative.ofAdd (-a), b⟩ :=
  (rfl)

/-- Action of `dihedralAutParam l a b` on an arbitrary rotation `r k`. -/
@[simp, grind =]
theorem dihedralAutParam_r (l : ℕ) (a : ZMod l) (b : (ZMod l)ˣ) (k : ZMod l) :
    dihedralAutParam l a b (DihedralGroup.r k) = DihedralGroup.r ((b : ZMod l) * k) := by
  rw [dihedralAutParam_def, DihedralGroup.autOfAffine_r]

/-- Action of `dihedralAutParam l a b` on an arbitrary reflection `sr k`. -/
@[simp, grind =]
theorem dihedralAutParam_sr (l : ℕ) (a : ZMod l) (b : (ZMod l)ˣ) (k : ZMod l) :
    dihedralAutParam l a b (DihedralGroup.sr k) = DihedralGroup.sr ((b : ZMod l) * k - a) := by
  rw [dihedralAutParam_def, DihedralGroup.autOfAffine_sr]
  simp [sub_eq_add_neg]

/-- Action of `dihedralAutParam l a b` on the canonical rotation generator `r 1`. -/
@[grind =]
theorem dihedralAutParam_r_one (l : ℕ) (a : ZMod l) (b : (ZMod l)ˣ) :
    dihedralAutParam l a b (DihedralGroup.r 1) = DihedralGroup.r (b : ZMod l) := by
  simp

/-- Action of `dihedralAutParam l a b` on the canonical reflection generator `sr 0`. -/
@[grind =]
theorem dihedralAutParam_sr_zero (l : ℕ) (a : ZMod l) (b : (ZMod l)ˣ) :
    dihedralAutParam l a b (DihedralGroup.sr 0) = DihedralGroup.r a * DihedralGroup.sr 0 := by
  simp

/-- Action of `dihedralAutParam l a b` on a reflection written as `r k * sr 0`. -/
@[grind =]
theorem dihedralAutParam_r_mul_sr_zero (l : ℕ) (a : ZMod l) (b : (ZMod l)ˣ) (k : ZMod l) :
    dihedralAutParam l a b (DihedralGroup.r k * DihedralGroup.sr 0) =
      DihedralGroup.r ((b : ZMod l) * k + a) * DihedralGroup.sr 0 := by
  simp only [DihedralGroup.r_mul_sr, zero_sub, dihedralAutParam_sr, mul_neg]
  congr 1
  ring

/-- The parameterization `(a, b) ↦ dihedralAutParam l a b` is injective for every `l : ℕ`. -/
theorem dihedralAutParam_injective (l : ℕ) :
    Function.Injective (fun p : ZMod l × (ZMod l)ˣ ↦ dihedralAutParam l p.1 p.2) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  have h1 := DFunLike.congr_fun h (DihedralGroup.r 1)
  have h0 := DFunLike.congr_fun h (DihedralGroup.sr 0)
  simp only [dihedralAutParam_r, mul_one, DihedralGroup.r.injEq,
    dihedralAutParam_sr, mul_zero, zero_sub, DihedralGroup.sr.injEq, neg_inj] at h1 h0
  exact Prod.ext h0 (Units.ext h1)

/-- For `3 ≤ l`, `dihedralAutParam l` yields a bijection `ZMod l × (ZMod l)ˣ ≃ MulAut
(DihedralGroup l)`. -/
noncomputable def dihedralAutEquiv (l : ℕ) (hl : 3 ≤ l) :
    ZMod l × (ZMod l)ˣ ≃ MulAut (DihedralGroup l) where
  toFun p := dihedralAutParam l p.1 p.2
  invFun φ :=
    let g := (DihedralGroup.affineMulEquivMulAut (by omega : l ≠ 1) (by omega : l ≠ 2)).symm φ
    (-Multiplicative.toAdd g.left, g.right)
  left_inv p := by
    rcases p with ⟨a, b⟩
    dsimp only
    set e := DihedralGroup.affineMulEquivMulAut (by omega : l ≠ 1) (by omega : l ≠ 2)
    have hEq : e.symm (dihedralAutParam l a b) = ⟨Multiplicative.ofAdd (-a), b⟩ := by
      apply e.injective
      rw [e.apply_symm_apply, DihedralGroup.affineMulEquivMulAut_apply]
      exact (dihedralAutParam_def l a b).symm
    rw [hEq]
    simp
  right_inv φ := by
    set e := DihedralGroup.affineMulEquivMulAut (by omega : l ≠ 1) (by omega : l ≠ 2)
    change dihedralAutParam l (-Multiplicative.toAdd (e.symm φ).left) (e.symm φ).right = φ
    rw [dihedralAutParam_def, neg_neg, ofAdd_toAdd]
    have hpair : (⟨(e.symm φ).left, (e.symm φ).right⟩ : TauCeti.AffineGroup (ZMod l)) =
        e.symm φ := rfl
    rw [hpair, ← DihedralGroup.affineMulEquivMulAut_apply (by omega) (by omega)]
    exact e.apply_symm_apply φ

/-- Evaluation of `dihedralAutEquiv` at `(a, b)` equals `dihedralAutParam l a b`. -/
@[simp, grind =]
theorem dihedralAutEquiv_apply (l : ℕ) (hl : 3 ≤ l) (p : ZMod l × (ZMod l)ˣ) :
    dihedralAutEquiv l hl p = dihedralAutParam l p.1 p.2 :=
  (rfl)

/-- For `3 ≤ l`, `(a, b) ↦ dihedralAutParam l a b` is bijective. -/
theorem dihedralAutParam_bijective {l : ℕ} (hl : 3 ≤ l) :
    Function.Bijective (fun p : ZMod l × (ZMod l)ˣ ↦ dihedralAutParam l p.1 p.2) :=
  (dihedralAutEquiv l hl).bijective

/-- A group endomorphism of `DihedralGroup l` sending `r 1 ↦ (r 1) ^ b` and
`sr 0 ↦ (r 1) ^ a * sr 0` (with `Nat.gcd b l = 1`) agrees everywhere with
`dihedralAutParam l a (ZMod.unitOfCoprime b hcop)`. -/
theorem monoidHom_eq_dihedralAutParam {l : ℕ} (f : DihedralGroup l →* DihedralGroup l)
    {a b : ℕ} (hcop : Nat.Coprime b l)
    (hfr : f (DihedralGroup.r 1) = (DihedralGroup.r 1) ^ b)
    (hfs : f (DihedralGroup.sr 0) = (DihedralGroup.r 1) ^ a * DihedralGroup.sr 0) :
    ∀ x : DihedralGroup l, f x = dihedralAutParam l (a : ZMod l) (ZMod.unitOfCoprime b hcop) x := by
  have hr_eq (k : ZMod l) : f (DihedralGroup.r k) =
      dihedralAutParam l (a : ZMod l) (ZMod.unitOfCoprime b hcop) (DihedralGroup.r k) := by
    have hk : DihedralGroup.r k = (DihedralGroup.r 1 : DihedralGroup l) ^ (ZMod.cast k : ℤ) := by
      rw [DihedralGroup.r_one_zpow, ZMod.intCast_zmod_cast]
    rw [hk, map_zpow, hfr, DihedralGroup.r_one_pow, DihedralGroup.r_zpow,
      map_zpow, dihedralAutParam_r_one, ZMod.coe_unitOfCoprime, DihedralGroup.r_zpow]
  rintro (k | k)
  · exact hr_eq k
  · have hsr : DihedralGroup.sr k = DihedralGroup.sr 0 * DihedralGroup.r k := by
      rw [DihedralGroup.sr_mul_r, zero_add]
    rw [hsr, map_mul, hfs, hr_eq k, DihedralGroup.r_one_pow, DihedralGroup.r_mul_sr, zero_sub,
      map_mul, dihedralAutParam_r, dihedralAutParam_sr, ZMod.coe_unitOfCoprime,
      DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_r, DihedralGroup.sr.injEq]
    ring

/-- Characterization of `Aut(D_l)` for `l ≥ 3` (Lemma 1.5):
every automorphism is uniquely determined by `r 1 ↦ (r 1) ^ b` and `sr 0 ↦ (r 1) ^ a * sr 0`
with `0 ≤ a ≤ l - 1`, `1 ≤ b ≤ l - 1`, and `Nat.gcd b l = 1`, and `|Aut(D_l)| = l * φ(l)`. -/
theorem automorphism_characterization_of_dihedralGroup {l : ℕ} (hl : 3 ≤ l) :
    (Set.univ : Set (MulAut (DihedralGroup l))) =
      {φ : MulAut (DihedralGroup l) |
        ∃ a b : ℕ, Nat.gcd b l = 1 ∧
          a ≤ l - 1 ∧ 1 ≤ b ∧ b ≤ l - 1 ∧
            φ (DihedralGroup.r 1) = (DihedralGroup.r 1) ^ b ∧
            φ (DihedralGroup.sr 0) = (DihedralGroup.r 1) ^ a * DihedralGroup.sr 0} ∧
    (∀ (a b : ℕ), Nat.gcd b l = 1 →
      ∃! φ : MulAut (DihedralGroup l),
        φ (DihedralGroup.r 1) = (DihedralGroup.r 1) ^ b ∧
        φ (DihedralGroup.sr 0) = (DihedralGroup.r 1) ^ a * DihedralGroup.sr 0) ∧
    Nat.card (MulAut (DihedralGroup l)) = l * Nat.totient l := by
  have : NeZero l := ⟨by omega⟩
  refine ⟨?_, ?_, DihedralGroup.natCard_mulAut hl⟩
  · ext φ
    simp only [Set.mem_univ, Set.mem_ofPred_eq, true_iff]
    obtain ⟨⟨a, b⟩, hab⟩ := (dihedralAutParam_bijective hl).2 φ
    have hcop : Nat.gcd (b : ZMod l).val l = 1 := by
      change Nat.Coprime (b : ZMod l).val l
      rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
      exact b.isUnit
    have hb0 : (b : ZMod l).val ≠ 0 := by
      intro h0
      rw [h0, Nat.gcd_zero_left] at hcop
      omega
    refine ⟨a.val, (b : ZMod l).val, hcop, Nat.le_pred_of_lt a.val_lt, Nat.pos_of_ne_zero hb0,
      Nat.le_pred_of_lt (b : ZMod l).val_lt, ?_, ?_⟩
    · rw [← hab, dihedralAutParam_r_one, DihedralGroup.r_one_pow, ZMod.natCast_zmod_val]
    · rw [← hab, dihedralAutParam_sr_zero, DihedralGroup.r_one_pow, ZMod.natCast_zmod_val]
  · intro a b hcop
    refine ⟨dihedralAutParam l (a : ZMod l) (ZMod.unitOfCoprime b hcop), ⟨?_, ?_⟩,
      fun ψ ⟨hψr, hψs⟩ ↦ MulEquiv.ext
        (monoidHom_eq_dihedralAutParam (ψ : DihedralGroup l →* DihedralGroup l)
          hcop hψr hψs)⟩
    · rw [dihedralAutParam_r_one, ZMod.coe_unitOfCoprime, DihedralGroup.r_one_pow]
    · rw [dihedralAutParam_sr_zero, DihedralGroup.r_one_pow]

end Automorphisms

/-! ### 2. Irreducible Complex Character Degrees of `DihedralGroup l` -/

section CharacterDegrees

private lemma neZero_of_finite_dihedral {l : ℕ} [Finite (DihedralGroup l)] : NeZero l := by
  refine ⟨fun h0 ↦ ?_⟩
  subst h0
  exact not_finite (α := DihedralGroup 0)

private lemma pos_of_finite_dihedral {l : ℕ} [Finite (DihedralGroup l)] : 0 < l :=
  Nat.pos_of_ne_zero (neZero_of_finite_dihedral (l := l)).ne

private lemma card_conjClasses_dihedral_even {k : ℕ} [Finite (DihedralGroup (2 * k))] :
    Nat.card (ConjClasses (DihedralGroup (2 * k))) = k + 3 := by
  have hk0 : k ≠ 0 := fun h0 ↦ by
    have := (neZero_of_finite_dihedral (l := 2 * k)).ne
    omega
  exact DihedralGroup.card_conjClasses_even hk0

private lemma card_conjClasses_dihedral_odd (k : ℕ) :
    Nat.card (ConjClasses (DihedralGroup (2 * k + 1))) = k + 2 := by
  rw [DihedralGroup.card_conjClasses_odd (odd_two_mul_add_one k)]
  omega

private lemma degree_dichotomy_of_counts {G : Type*} [Group G] [Finite G]
    (m n : ℕ) (hclass : Nat.card (ConjClasses G) = m + n)
    (hlin : (TauCeti.linearDegreeRows ℂ G).card = m)
    (hcard : Nat.card G = m + 4 * n) :
    (∀ i : Fin (Nat.card (ConjClasses G)),
      TauCeti.characterDegree ℂ i = 1 ∨ TauCeti.characterDegree ℂ i = 2) ∧
    (Finset.univ.filter fun i : Fin (Nat.card (ConjClasses G)) ↦
      TauCeti.characterDegree ℂ i = 2).card = n := by
  set L := TauCeti.linearDegreeRows ℂ G
  set N := Finset.univ \ L
  have hsum_sq := (TauCeti.sum_characterDegree_sq_eq_card (k := ℂ) (G := G)).trans hcard
  have hsplit := Finset.sum_sdiff (f := fun i ↦ TauCeti.characterDegree ℂ i ^ 2)
    (Finset.subset_univ L)
  rw [hsum_sq] at hsplit
  have hsum_L : ∑ i ∈ L, TauCeti.characterDegree ℂ i ^ 2 = m := by
    calc ∑ i ∈ L, TauCeti.characterDegree ℂ i ^ 2
        = ∑ _ ∈ L, 1 := Finset.sum_congr rfl fun i hi ↦ by
          rw [TauCeti.mem_linearDegreeRows_iff.mp hi]; norm_num
      _ = L.card := by simp
      _ = m := hlin
  have hN_card : N.card = n := by
    have hs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ L)
    have huniv : (Finset.univ : Finset (Fin (Nat.card (ConjClasses G)))).card = m + n := by
      rw [Finset.card_univ, Fintype.card_fin, hclass]
    rw [huniv, hlin] at hs
    change N.card + m = m + n at hs
    omega
  have hsum_N : ∑ i ∈ N, TauCeti.characterDegree ℂ i ^ 2 = ∑ _ ∈ N, 4 := by
    rw [Finset.sum_const, smul_eq_mul, hN_card]
    rw [hsum_L] at hsplit
    change ∑ i ∈ N, TauCeti.characterDegree ℂ i ^ 2 + m = m + 4 * n at hsplit
    omega
  have hle_N : ∀ i ∈ N, 4 ≤ TauCeti.characterDegree ℂ i ^ 2 := fun i hi ↦ by
    have hnot : TauCeti.characterDegree ℂ i ≠ 1 := fun h1 ↦
      (Finset.mem_sdiff.mp hi).2 (TauCeti.mem_linearDegreeRows_iff.mpr h1)
    have hpos := TauCeti.characterDegree_pos ℂ i
    have hge2 : 2 ≤ TauCeti.characterDegree ℂ i := by omega
    nlinarith
  have hdeg2 : ∀ i ∈ N, TauCeti.characterDegree ℂ i = 2 := fun i hi ↦ by
    have heq := (Finset.sum_eq_sum_iff_of_le hle_N).mp hsum_N.symm i hi
    have hpos := TauCeti.characterDegree_pos ℂ i
    nlinarith
  have hfilt : (Finset.univ.filter fun i : Fin (Nat.card (ConjClasses G)) ↦
      TauCeti.characterDegree ℂ i = 2) = N := by
    ext i
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    constructor
    · intro h2
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_univ i, fun hiL ↦ ?_⟩
      have h1 := TauCeti.mem_linearDegreeRows_iff.mp hiL
      omega
    · intro hiN
      exact hdeg2 i hiN
  refine ⟨fun i ↦ ?_, by rw [hfilt, hN_card]⟩
  by_cases hi : i ∈ L
  · exact Or.inl (TauCeti.mem_linearDegreeRows_iff.mp hi)
  · exact Or.inr (hdeg2 i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩))

private lemma card_irreducibleCharacters_deg_eq {G : Type*} [Group G] [Finite G] (d : ℕ) :
    Nat.card {f : TauCeti.irreducibleCharacters ℂ G // f.1 1 = (d : ℂ)} =
      (Finset.univ.filter fun i : Fin (Nat.card (ConjClasses G)) ↦
        TauCeti.characterDegree ℂ i = d).card := by
  let S := Finset.univ.filter fun i : Fin (Nat.card (ConjClasses G)) ↦
    TauCeti.characterDegree ℂ i = d
  rw [← Nat.card_eq_finsetCard S]
  refine (Nat.card_congr ?_).symm
  refine Equiv.ofBijective
    (fun i : S ↦ ⟨TauCeti.finEquivIrreducibleCharacters ℂ G i.1, ?_⟩) ⟨?_, ?_⟩
  · rw [TauCeti.coe_finEquivIrreducibleCharacters_apply, TauCeti.irreducibleCharacter_one]
    exact congrArg Nat.cast (Finset.mem_filter.mp i.2).2
  · intro i j hij
    exact Subtype.ext ((TauCeti.finEquivIrreducibleCharacters ℂ G).injective
      (congrArg Subtype.val hij))
  · rintro ⟨f, hf⟩
    obtain ⟨i, hi⟩ := (TauCeti.finEquivIrreducibleCharacters ℂ G).surjective f
    have hd : TauCeti.characterDegree ℂ i = d := by
      apply Nat.cast_injective (R := ℂ)
      rw [← TauCeti.irreducibleCharacter_one ℂ i,
        ← TauCeti.coe_finEquivIrreducibleCharacters_apply, hi]
      exact hf
    exact ⟨⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hd⟩⟩, Subtype.ext hi⟩

/-- For `l = 2 * k` with `0 < k` (`[Finite (DihedralGroup (2 * k))]`), `DihedralGroup (2 * k)` has
four degree-1 rows and `k - 1` degree-2 rows, and all degrees are `1` or `2`
(Proposition 1.12 part 1). -/
theorem degrres_irr_of_dihedral_even {k : ℕ} [Finite (DihedralGroup (2 * k))] :
    (TauCeti.linearDegreeRows ℂ (DihedralGroup (2 * k))).card = 4 ∧
    (Finset.univ.filter fun i : Fin (Nat.card (ConjClasses (DihedralGroup (2 * k)))) ↦
      TauCeti.characterDegree ℂ i = 2).card = k - 1 ∧
    Nat.card {f : TauCeti.irreducibleCharacters ℂ (DihedralGroup (2 * k)) // f.1 1 = 1} = 4 ∧
    Nat.card {f : TauCeti.irreducibleCharacters ℂ (DihedralGroup (2 * k)) // f.1 1 = 2} = k - 1 ∧
    (∀ i : Fin (Nat.card (ConjClasses (DihedralGroup (2 * k)))),
      TauCeti.characterDegree ℂ i = 1 ∨ TauCeti.characterDegree ℂ i = 2) := by
  have hkpos : 0 < k := by
    have := pos_of_finite_dihedral (l := 2 * k)
    omega
  have hclass : Nat.card (ConjClasses (DihedralGroup (2 * k))) = 4 + (k - 1) := by
    rw [card_conjClasses_dihedral_even]
    omega
  have hlin : (TauCeti.linearDegreeRows ℂ (DihedralGroup (2 * k))).card = 4 := by
    rw [TauCeti.card_linearDegreeRows_eq_index_commutator,
      DihedralGroup.index_commutator_of_even (even_two_mul k)]
  have hcard : Nat.card (DihedralGroup (2 * k)) = 4 + 4 * (k - 1) := by
    rw [DihedralGroup.nat_card]
    omega
  obtain ⟨hdeg, htwo⟩ := degree_dichotomy_of_counts (G := DihedralGroup (2 * k)) 4 (k - 1)
    hclass hlin hcard
  have hc1 := card_irreducibleCharacters_deg_eq (G := DihedralGroup (2 * k)) 1
  have hc2 := card_irreducibleCharacters_deg_eq (G := DihedralGroup (2 * k)) 2
  rw [Nat.cast_one] at hc1
  rw [Nat.cast_ofNat] at hc2
  have hfilt1 : (Finset.univ.filter fun i : Fin (Nat.card (ConjClasses (DihedralGroup (2 * k)))) ↦
      TauCeti.characterDegree ℂ i = 1) = TauCeti.linearDegreeRows ℂ (DihedralGroup (2 * k)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, TauCeti.mem_linearDegreeRows_iff]
  rw [hfilt1, hlin] at hc1
  rw [htwo] at hc2
  exact ⟨hlin, htwo, hc1, hc2, hdeg⟩

/-- For `l = 2 * k + 1`, `DihedralGroup (2 * k + 1)` has two degree-1 rows and `k` degree-2 rows,
and all degrees are `1` or `2` (Proposition 1.12 part 2). -/
theorem degrres_irr_of_dihedral_odd (k : ℕ) :
    (TauCeti.linearDegreeRows ℂ (DihedralGroup (2 * k + 1))).card = 2 ∧
    (Finset.univ.filter fun i : Fin (Nat.card (ConjClasses (DihedralGroup (2 * k + 1)))) ↦
      TauCeti.characterDegree ℂ i = 2).card = k ∧
    Nat.card {f : TauCeti.irreducibleCharacters ℂ (DihedralGroup (2 * k + 1)) // f.1 1 = 1} = 2 ∧
    Nat.card {f : TauCeti.irreducibleCharacters ℂ (DihedralGroup (2 * k + 1)) // f.1 1 = 2} = k ∧
    (∀ i : Fin (Nat.card (ConjClasses (DihedralGroup (2 * k + 1)))),
      TauCeti.characterDegree ℂ i = 1 ∨ TauCeti.characterDegree ℂ i = 2) := by
  have hclass : Nat.card (ConjClasses (DihedralGroup (2 * k + 1))) = 2 + k := by
    rw [card_conjClasses_dihedral_odd]
    omega
  have hlin : (TauCeti.linearDegreeRows ℂ (DihedralGroup (2 * k + 1))).card = 2 := by
    rw [TauCeti.card_linearDegreeRows_eq_index_commutator,
      DihedralGroup.index_commutator_of_odd (odd_two_mul_add_one k)]
  have hcard : Nat.card (DihedralGroup (2 * k + 1)) = 2 + 4 * k := by
    rw [DihedralGroup.nat_card]
    ring
  obtain ⟨hdeg, htwo⟩ := degree_dichotomy_of_counts (G := DihedralGroup (2 * k + 1)) 2 k
    hclass hlin hcard
  have hc1 := card_irreducibleCharacters_deg_eq (G := DihedralGroup (2 * k + 1)) 1
  have hc2 := card_irreducibleCharacters_deg_eq (G := DihedralGroup (2 * k + 1)) 2
  rw [Nat.cast_one] at hc1
  rw [Nat.cast_ofNat] at hc2
  have hfilt1 : (Finset.univ.filter
      fun i : Fin (Nat.card (ConjClasses (DihedralGroup (2 * k + 1)))) ↦
        TauCeti.characterDegree ℂ i = 1) =
      TauCeti.linearDegreeRows ℂ (DihedralGroup (2 * k + 1)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, TauCeti.mem_linearDegreeRows_iff]
  rw [hfilt1, hlin] at hc1
  rw [htwo] at hc2
  exact ⟨hlin, htwo, hc1, hc2, hdeg⟩

/-- Every complex irreducible character of `DihedralGroup l` (`0 < l`) has degree `1` or `2`. -/
theorem characterDegree_dihedralGroup_eq_one_or_two {l : ℕ} [Finite (DihedralGroup l)]
    (i : Fin (Nat.card (ConjClasses (DihedralGroup l)))) :
    TauCeti.characterDegree ℂ i = 1 ∨ TauCeti.characterDegree ℂ i = 2 := by
  rcases Nat.even_or_odd l with heven | hodd
  · obtain ⟨k, rfl⟩ := even_iff_exists_two_mul.mp heven
    exact (degrres_irr_of_dihedral_even (k := k)).2.2.2.2 i
  · obtain ⟨k, rfl⟩ := hodd
    exact (degrres_irr_of_dihedral_odd k).2.2.2.2 i

/-- Every irreducible complex representation of `DihedralGroup l` (`0 < l`) has dimension `1` or
`2`. -/
theorem irrep_finrank_dihedralGroup_eq_one_or_two {l : ℕ} [Finite (DihedralGroup l)]
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (DihedralGroup l) V) [ρ.IsIrreducible] :
    Module.finrank ℂ V = 1 ∨ Module.finrank ℂ V = 2 := by
  obtain ⟨i, hi⟩ := TauCeti.exists_irreducibleCharacter_eq ℂ
    (TauCeti.character_mem_irreducibleCharacters ρ)
  have hdeg : Module.finrank ℂ V = TauCeti.characterDegree ℂ i := by
    apply Nat.cast_injective (R := ℂ)
    calc (Module.finrank ℂ V : ℂ)
        = ρ.character 1 := (Representation.char_one ρ).symm
      _ = TauCeti.irreducibleCharacter ℂ i 1 := congrFun hi.symm 1
      _ = (TauCeti.characterDegree ℂ i : ℂ) := TauCeti.irreducibleCharacter_one ℂ i
  rw [hdeg]
  exact characterDegree_dihedralGroup_eq_one_or_two i

end CharacterDegrees

/-! ### 3. Sum of Irreducible Degrees `T(D_l)` -/

section CharacterDegreeSumDihedral

/-- For `l = 2 * k` (`0 < k`), the sum of the degrees of irreducible complex representations of
`DihedralGroup (2 * k)` is `2 * k + 2`. -/
theorem characterDegreeSum_dihedralGroup_even {k : ℕ} [Finite (DihedralGroup (2 * k))] :
    characterDegreeSum (DihedralGroup (2 * k)) = 2 * k + 2 := by
  have hkpos : 0 < k := by
    have := pos_of_finite_dihedral (l := 2 * k)
    omega
  rw [characterDegreeSum_eq_sum]
  set L := TauCeti.linearDegreeRows ℂ (DihedralGroup (2 * k))
  set N := Finset.univ \ L
  obtain ⟨hlin, htwo, _, _, hdeg⟩ := degrres_irr_of_dihedral_even (k := k)
  have hN_eq : N = Finset.univ.filter
      fun i : Fin (Nat.card (ConjClasses (DihedralGroup (2 * k)))) ↦
        TauCeti.characterDegree ℂ i = 2 := by
    ext i
    rw [Finset.mem_filter, Finset.mem_sdiff]
    simp only [Finset.mem_univ, true_and]
    have hLmem : i ∈ L ↔ TauCeti.characterDegree ℂ i = 1 := TauCeti.mem_linearDegreeRows_iff
    rcases hdeg i with h1 | h2
    · exact ⟨fun h ↦ absurd (hLmem.mpr h1) h, fun h ↦ by omega⟩
    · exact ⟨fun _ ↦ h2, fun _ ↦ fun hiL ↦ by have := hLmem.mp hiL; omega⟩
  have hN_card : N.card = k - 1 := hN_eq ▸ htwo
  rw [← Finset.sum_sdiff (Finset.subset_univ L)]
  have hL : ∑ i ∈ L, TauCeti.characterDegree ℂ i = 4 := by
    calc ∑ i ∈ L, TauCeti.characterDegree ℂ i
        = ∑ _ ∈ L, 1 := Finset.sum_congr rfl fun i hi ↦ TauCeti.mem_linearDegreeRows_iff.mp hi
      _ = L.card := by simp
      _ = 4 := hlin
  have hN : ∑ i ∈ N, TauCeti.characterDegree ℂ i = 2 * (k - 1) := by
    calc ∑ i ∈ N, TauCeti.characterDegree ℂ i
        = ∑ _ ∈ N, 2 := Finset.sum_congr rfl fun i hi ↦ by
          rw [hN_eq, Finset.mem_filter] at hi
          exact hi.2
      _ = N.card * 2 := by simp
      _ = 2 * (k - 1) := by rw [hN_card, mul_comm]
  rw [hL, hN]
  omega

/-- For `l = 2 * k + 1`, the sum of the degrees of irreducible complex representations of
`DihedralGroup (2 * k + 1)` is `2 * k + 2`. -/
theorem characterDegreeSum_dihedralGroup_odd (k : ℕ) :
    characterDegreeSum (DihedralGroup (2 * k + 1)) = (2 * k + 1) + 1 := by
  rw [characterDegreeSum_eq_sum]
  set L := TauCeti.linearDegreeRows ℂ (DihedralGroup (2 * k + 1))
  set N := Finset.univ \ L
  obtain ⟨hlin, htwo, _, _, hdeg⟩ := degrres_irr_of_dihedral_odd k
  have hN_eq : N = Finset.univ.filter
      fun i : Fin (Nat.card (ConjClasses (DihedralGroup (2 * k + 1)))) ↦
        TauCeti.characterDegree ℂ i = 2 := by
    ext i
    rw [Finset.mem_filter, Finset.mem_sdiff]
    simp only [Finset.mem_univ, true_and]
    have hLmem : i ∈ L ↔ TauCeti.characterDegree ℂ i = 1 := TauCeti.mem_linearDegreeRows_iff
    rcases hdeg i with h1 | h2
    · exact ⟨fun h ↦ absurd (hLmem.mpr h1) h, fun h ↦ by omega⟩
    · exact ⟨fun _ ↦ h2, fun _ ↦ fun hiL ↦ by have := hLmem.mp hiL; omega⟩
  have hN_card : N.card = k := hN_eq ▸ htwo
  rw [← Finset.sum_sdiff (Finset.subset_univ L)]
  have hL : ∑ i ∈ L, TauCeti.characterDegree ℂ i = 2 := by
    calc ∑ i ∈ L, TauCeti.characterDegree ℂ i
        = ∑ _ ∈ L, 1 := Finset.sum_congr rfl fun i hi ↦ TauCeti.mem_linearDegreeRows_iff.mp hi
      _ = L.card := by simp
      _ = 2 := hlin
  have hN : ∑ i ∈ N, TauCeti.characterDegree ℂ i = 2 * k := by
    calc ∑ i ∈ N, TauCeti.characterDegree ℂ i
        = ∑ _ ∈ N, 2 := Finset.sum_congr rfl fun i hi ↦ by
          rw [hN_eq, Finset.mem_filter] at hi
          exact hi.2
      _ = N.card * 2 := by simp
      _ = 2 * k := by rw [hN_card, mul_comm]
  rw [hL, hN]

/-- The sum `T(D_l)` of degrees of irreducible complex representations of `DihedralGroup l`
(`0 < l`) is `l + 2` if `l` is even and `l + 1` if `l` is odd (Corollary 1.13). -/
theorem characterDegreeSum_dihedralGroup {l : ℕ} [Finite (DihedralGroup l)] :
    characterDegreeSum (DihedralGroup l) = if Even l then l + 2 else l + 1 := by
  rcases Nat.even_or_odd l with heven | hodd
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h heven).elim)]
    obtain ⟨k, rfl⟩ := even_iff_exists_two_mul.mp heven
    exact characterDegreeSum_dihedralGroup_even
  · rw [ite_eq_right_iff.mpr (fun h ↦ (Nat.not_even_iff_odd.mpr hodd h).elim)]
    obtain ⟨k, rfl⟩ := hodd
    exact characterDegreeSum_dihedralGroup_odd k

end CharacterDegreeSumDihedral

/-! ### 4. Identity Involutions and `T(D_l) = m_e` -/

section IdentityInvolutions

/-- The number of solutions `k : ZMod l` to `(c : ZMod l) * k = t` for `l > 0` equals
`Nat.gcd c l` when `Nat.gcd c l ∣ t.val`, and `0` otherwise. -/
private lemma natCard_zmod_mul_eq (l : ℕ) [NeZero l] (c : ℕ) (t : ZMod l) :
    Nat.card {k : ZMod l // (c : ZMod l) * k = t} =
      if Nat.gcd c l ∣ t.val then Nat.gcd c l else 0 := by
  let f : ZMod l →+ ZMod l := nsmulAddMonoidHom c
  have hf_apply (k : ZMod l) : f k = (c : ZMod l) * k := by
    simp [f, nsmulAddMonoidHom_apply, nsmul_eq_mul]
  have hker_card : Nat.card f.ker = Nat.gcd c l := by
    rw [IsAddCyclic.card_nsmulAddMonoidHom_ker (G := ZMod l) c, Nat.card_zmod, Nat.gcd_comm]
  have hrange_iff : t ∈ f.range ↔ Nat.gcd c l ∣ t.val := by
    constructor
    · rintro ⟨k, hk⟩
      rw [hf_apply] at hk
      have hmod : c * k.val ≡ t.val [MOD l] := by
        rw [← ZMod.natCast_eq_natCast_iff]
        push_cast
        simpa [ZMod.natCast_zmod_val] using hk
      have hmod_eq : (c * k.val) % l = t.val := by
        change (c * k.val) % l = t.val % l at hmod
        rwa [Nat.mod_eq_of_lt t.val_lt] at hmod
      have hdvd_mod : Nat.gcd c l ∣ (c * k.val) % l := by
        have hd : Nat.gcd c l ∣ c * k.val := dvd_mul_of_dvd_left (Nat.gcd_dvd_left c l) k.val
        have hl : Nat.gcd c l ∣ l := Nat.gcd_dvd_right c l
        exact (Nat.dvd_mod_iff hl).mpr hd
      rwa [hmod_eq] at hdvd_mod
    · rintro ⟨m, hm⟩
      have hbez : (Nat.gcd c l : ℤ) = (c : ℤ) * c.gcdA l + (l : ℤ) * c.gcdB l :=
        Nat.gcd_eq_gcd_ab c l
      have hcast : ((Nat.gcd c l : ℕ) : ZMod l) = (c : ZMod l) * (c.gcdA l : ZMod l) := by
        have h := congrArg (Int.cast : ℤ → ZMod l) hbez
        push_cast at h
        simpa [ZMod.natCast_self] using h
      refine ⟨(c.gcdA l : ZMod l) * (m : ZMod l), ?_⟩
      rw [hf_apply, ← mul_assoc, ← hcast, ← Nat.cast_mul, ← hm, ZMod.natCast_zmod_val]
  split_ifs with hdvd
  · obtain ⟨k₀, hk₀⟩ := hrange_iff.mpr hdvd
    rw [← hker_card]
    refine Nat.card_congr ?_
    refine
      { toFun := fun k ↦ ⟨k.1 - k₀, by
          rw [AddMonoidHom.mem_ker, map_sub, hf_apply, k.2, hk₀, sub_self]⟩
        invFun := fun x ↦ ⟨x.1 + k₀, by
          have hx : f x.1 = 0 := AddMonoidHom.mem_ker.mp x.2
          rw [← hf_apply, map_add, hx, zero_add, hk₀]⟩
        left_inv := fun k ↦ Subtype.ext (sub_add_cancel k.1 k₀)
        right_inv := fun x ↦ Subtype.ext (add_sub_cancel_right x.1 k₀) }
  · have : IsEmpty {k : ZMod l // (c : ZMod l) * k = t} := ⟨fun k ↦
      hdvd (hrange_iff.mp ⟨k.1, (hf_apply k.1).trans k.2⟩)⟩
    exact Nat.card_of_isEmpty

/-- For `l > 0`, the identity automorphism of `DihedralGroup l` has `l + 2` involutions when `l`
is even and `l + 1` involutions when `l` is odd (Lemma 2.1). -/
theorem twistedInvolutionCount_one_dihedralGroup {l : ℕ} (hl : 0 < l) :
    twistedInvolutionCount (1 : MulAut (DihedralGroup l)) =
      if Even l then l + 2 else l + 1 := by
  have : NeZero l := ⟨hl.ne'⟩
  rw [twistedInvolutionCount_one_eq_card_sq_eq_one]
  have heq : {g : DihedralGroup l // g * g = 1} ≃
      {k : ZMod l // (2 : ZMod l) * k = 0} ⊕ ZMod l :=
    { toFun := fun
        | ⟨DihedralGroup.r k, hk⟩ => Sum.inl ⟨k, by
            rw [DihedralGroup.r_mul_r, DihedralGroup.one_def, DihedralGroup.r.injEq,
              ← two_mul] at hk
            exact hk⟩
        | ⟨DihedralGroup.sr k, _⟩ => Sum.inr k
      invFun := fun
        | Sum.inl ⟨k, hk⟩ => ⟨DihedralGroup.r k, by
            rw [DihedralGroup.r_mul_r, DihedralGroup.one_def, DihedralGroup.r.injEq, ← two_mul]
            exact hk⟩
        | Sum.inr k => ⟨DihedralGroup.sr k, DihedralGroup.sr_mul_self k⟩
      left_inv := by rintro ⟨k | k, _⟩ <;> rfl
      right_inv := by rintro (⟨k, _⟩ | k) <;> rfl }
  rw [Nat.card_congr heq, Nat.card_sum, Nat.card_zmod]
  have h2 := natCard_zmod_mul_eq l 2 0
  rw [ZMod.val_zero] at h2
  simp only [Nat.cast_ofNat, dvd_zero, ↓reduceIte] at h2
  rw [h2]
  by_cases heven : Even l
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h heven).elim),
      Nat.gcd_eq_left (even_iff_two_dvd.mp heven), add_comm]
  · have hodd : Odd l := Nat.not_even_iff_odd.mp heven
    rw [ite_eq_right_iff.mpr (fun h ↦ (heven h).elim), hodd.coprime_two_left, add_comm]

/-- For every `l > 0`, the character degree sum `T(D_l)` equals the identity-involution count
`m_e` (Lemma 2.2). -/
theorem characterDegreeSum_eq_twistedInvolutionCount_one_dihedralGroup {l : ℕ}
    [Finite (DihedralGroup l)] :
    characterDegreeSum (DihedralGroup l) =
      twistedInvolutionCount (1 : MulAut (DihedralGroup l)) := by
  rw [characterDegreeSum_dihedralGroup,
    twistedInvolutionCount_one_dihedralGroup (pos_of_finite_dihedral (l := l))]

end IdentityInvolutions

/-! ### 5. Exact `m_σ` Formula, `m_e ≥ m_σ`, and `T(D_l) ≥ |S_α|` -/

section MainInequality

/-- Exact count of twisted involutions of `dihedralAutParam l a b` for `0 < l` (in particular
for all `3 ≤ l`): `m_{f_{a,b}} = (if gcd(b - 1, l) ∣ a then gcd(b - 1, l) else 0) + gcd(b + 1, l)`.
-/
theorem twistedInvolutionCount_dihedralAutParam {l : ℕ} (hl : 0 < l)
    (a : ZMod l) (b : (ZMod l)ˣ) :
    twistedInvolutionCount (dihedralAutParam l a b) =
      (if Nat.gcd ((b : ZMod l).val - 1) l ∣ a.val then Nat.gcd ((b : ZMod l).val - 1) l else 0) +
        Nat.gcd ((b : ZMod l).val + 1) l := by
  have : NeZero l := ⟨hl.ne'⟩
  rw [twistedInvolutionCount_def]
  have heq : {g : DihedralGroup l // g ∈ twistedInvolutionSet (dihedralAutParam l a b)} ≃
      {k : ZMod l // ((b : ZMod l) - 1) * k = a} ⊕
      {k : ZMod l // ((b : ZMod l) + 1) * k = 0} :=
    { toFun := fun
        | ⟨DihedralGroup.r k, hk⟩ => Sum.inr ⟨k, by
            rw [mem_twistedInvolutionSet_iff, dihedralAutParam_r, DihedralGroup.inv_r,
              DihedralGroup.r.injEq] at hk
            linear_combination hk⟩
        | ⟨DihedralGroup.sr k, hk⟩ => Sum.inl ⟨k, by
            rw [mem_twistedInvolutionSet_iff, dihedralAutParam_sr, DihedralGroup.inv_sr,
              DihedralGroup.sr.injEq] at hk
            linear_combination hk⟩
      invFun := fun
        | Sum.inl ⟨k, hk⟩ => ⟨DihedralGroup.sr k, by
            rw [mem_twistedInvolutionSet_iff, dihedralAutParam_sr, DihedralGroup.inv_sr,
              DihedralGroup.sr.injEq]
            linear_combination hk⟩
        | Sum.inr ⟨k, hk⟩ => ⟨DihedralGroup.r k, by
            rw [mem_twistedInvolutionSet_iff, dihedralAutParam_r, DihedralGroup.inv_r,
              DihedralGroup.r.injEq]
            linear_combination hk⟩
      left_inv := by rintro ⟨k | k, _⟩ <;> rfl
      right_inv := by rintro (⟨k, _⟩ | ⟨k, _⟩) <;> rfl }
  rw [Nat.card_congr heq, Nat.card_sum]
  have hsub : (((b : ZMod l).val - 1 : ℕ) : ZMod l) = (b : ZMod l) - 1 := by
    by_cases hl1 : l = 1
    · subst hl1; exact Subsingleton.elim _ _
    · have : Nontrivial (ZMod l) := ZMod.nontrivial_iff.mpr hl1
      have hb0 : (b : ZMod l) ≠ 0 := b.ne_zero
      have hval_pos : 1 ≤ (b : ZMod l).val :=
        Nat.pos_of_ne_zero fun h0 ↦ hb0 (by
          rw [← ZMod.natCast_zmod_val (b : ZMod l), h0, Nat.cast_zero])
      rw [Nat.cast_sub hval_pos, Nat.cast_one, ZMod.natCast_zmod_val]
  have hadd : (((b : ZMod l).val + 1 : ℕ) : ZMod l) = (b : ZMod l) + 1 := by
    rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
  have hrefl := natCard_zmod_mul_eq l ((b : ZMod l).val - 1) a
  have hrot := natCard_zmod_mul_eq l ((b : ZMod l).val + 1) 0
  rw [hsub] at hrefl
  rw [hadd, ZMod.val_zero] at hrot
  simp only [dvd_zero, ↓reduceIte] at hrot
  rw [hrefl, hrot]

/-- For every `l > 0` and every automorphism `α` of `DihedralGroup l`, the number of `α`-twisted
involutions is at most the number of identity-twisted involutions (Lemma 2.3). -/
theorem twistedInvolutionCount_le_one_dihedralGroup {l : ℕ} (hl : 0 < l)
    (α : MulAut (DihedralGroup l)) :
    twistedInvolutionCount α ≤ twistedInvolutionCount (1 : MulAut (DihedralGroup l)) := by
  have : NeZero l := ⟨hl.ne'⟩
  by_cases hl3 : 3 ≤ l
  · obtain ⟨⟨a, b⟩, hab⟩ := (dihedralAutParam_bijective hl3).2 α
    rw [← hab, twistedInvolutionCount_dihedralAutParam hl a b,
      twistedInvolutionCount_one_dihedralGroup hl]
    set b₀ := (b : ZMod l).val
    have hb_lt : b₀ < l := (b : ZMod l).val_lt
    have hb_ne0 : b₀ ≠ 0 := by
      have : Nontrivial (ZMod l) := ZMod.nontrivial_iff.mpr (by omega)
      intro h0
      apply b.ne_zero
      rw [← ZMod.natCast_zmod_val (b : ZMod l)]
      change (b₀ : ZMod l) = 0
      rw [h0, Nat.cast_zero]
    by_cases hb1 : b₀ = 1
    · rw [hb1, Nat.sub_self, Nat.gcd_zero_left]
      have hgcd2 : Nat.gcd 2 l = if Even l then 2 else 1 := by
        by_cases heven : Even l
        · rw [ite_eq_left_iff.mpr (fun h ↦ (h heven).elim),
            Nat.gcd_eq_left (even_iff_two_dvd.mp heven)]
        · rw [ite_eq_right_iff.mpr (fun h ↦ (heven h).elim)]
          exact (Nat.not_even_iff_odd.mp heven).coprime_two_left
      rw [hgcd2]
      split_ifs with hdvd heven heven
      · exact le_rfl
      · exact le_rfl
      · omega
      · omega
    · have hb2 : 2 ≤ b₀ := by omega
      have hstep : (if Nat.gcd (b₀ - 1) l ∣ a.val then Nat.gcd (b₀ - 1) l else 0) +
          Nat.gcd (b₀ + 1) l ≤ Nat.gcd (b₀ - 1) l + Nat.gcd (b₀ + 1) l := by
        split_ifs <;> omega
      set g₁ := Nat.gcd (b₀ - 1) l
      set g₂ := Nat.gcd (b₀ + 1) l
      have hlcm_le : Nat.lcm g₁ g₂ ≤ l :=
        Nat.le_of_dvd hl (Nat.lcm_dvd (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
      have hgcd_dvd_b : Nat.gcd g₁ g₂ ∣ Nat.gcd (b₀ - 1) (b₀ + 1) :=
        Nat.dvd_gcd ((Nat.gcd_dvd_left g₁ g₂).trans (Nat.gcd_dvd_left _ _))
          ((Nat.gcd_dvd_right g₁ g₂).trans (Nat.gcd_dvd_left _ _))
      have hgcd_pos : 0 < Nat.gcd g₁ g₂ :=
        Nat.gcd_pos_of_pos_left g₂ (Nat.gcd_pos_of_pos_right _ hl)
      have hgcd_le2 : Nat.gcd g₁ g₂ ≤ 2 := by
        have h2pos : 0 < Nat.gcd (b₀ - 1) (b₀ + 1) :=
          Nat.gcd_pos_of_pos_left (b₀ + 1) (by omega)
        have hle := Nat.le_of_dvd h2pos hgcd_dvd_b
        rw [gcd_pred_succ_eq b₀] at hle
        split_ifs at hle <;> omega
      have hineq : g₁ + g₂ ≤ l + Nat.gcd g₁ g₂ :=
        (add_le_lcm_add_gcd g₁ g₂).trans (Nat.add_le_add_right hlcm_le _)
      refine hstep.trans (hineq.trans ?_)
      split_ifs with heven
      · omega
      · have hodd : Odd l := Nat.not_even_iff_odd.mp heven
        have hdvd_l : Nat.gcd g₁ g₂ ∣ l :=
          (Nat.gcd_dvd_left g₁ g₂).trans (Nat.gcd_dvd_right _ _)
        have hodd_g : Odd (Nat.gcd g₁ g₂) := hodd.of_dvd_nat hdvd_l
        have hg_eq1 : Nat.gcd g₁ g₂ = 1 := by
          obtain ⟨m, hm⟩ := hodd_g
          omega
        omega
  · have hcard_eq : Nat.card (DihedralGroup l) =
        twistedInvolutionCount (1 : MulAut (DihedralGroup l)) := by
      rw [DihedralGroup.nat_card, twistedInvolutionCount_one_dihedralGroup hl]
      have hl12 : l = 1 ∨ l = 2 := by omega
      rcases hl12 with rfl | rfl <;> simp
    rw [← hcard_eq]
    exact twistedInvolutionCount_le_card α

/-- Main theorem for dihedral groups (Corollary 2.4): for all `l > 0` and all
`α ∈ Aut(D_l)`, `T(D_l) ≥ m_α`. -/
theorem twistedInvolutionCount_le_characterDegreeSum_dihedralGroup {l : ℕ}
    [Finite (DihedralGroup l)] (α : MulAut (DihedralGroup l)) :
    twistedInvolutionCount α ≤ characterDegreeSum (DihedralGroup l) := by
  rw [characterDegreeSum_eq_twistedInvolutionCount_one_dihedralGroup]
  exact twistedInvolutionCount_le_one_dihedralGroup (pos_of_finite_dihedral (l := l)) α

/-- Set-cardinality formulation of Corollary 2.4: for all `l > 0` and all
`α ∈ Aut(D_l)`, `|S_α| ≤ T(D_l)`. -/
theorem card_twistedInvolutionSet_le_characterDegreeSum_dihedralGroup {l : ℕ}
    [Finite (DihedralGroup l)] (α : MulAut (DihedralGroup l)) :
    Nat.card (twistedInvolutionSet α) ≤ characterDegreeSum (DihedralGroup l) := by
  rw [← twistedInvolutionCount_eq_card_set]
  exact twistedInvolutionCount_le_characterDegreeSum_dihedralGroup α

end MainInequality

end Papers.arxiv_2605_22127

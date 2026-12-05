module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meng-Yuan Li, "Quantum bootstrap product
   codes", arXiv:2601.22363 (v1), https://arxiv.org/abs/2601.22363. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_22363.ToricTDParameters

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Code Distances of General `(p, q, 0)` QBP, Dual TD Codes, and `[D - 2, D - 1, D, D]` Family

Formalizes exact `Z`, `X`, and CSS distances (`zDist = L`, `xDist = L ^ (p - q)`, `dist = L`) for
all `(p, q, 0)` QBP codes (`1 ≤ q < p`, `[NeZero L]`) and their dual `[p - q - 1, p - q,
p - q + 1, p]` TD codes, together with the `[D - 2, D - 1, D, D]` toric TD code specialization
and the Fig. 4 TD code parameter instances `[0, 1, 2, 2]`, `[1, 2, 3, 3]`, `[2, 3, 4, 4]`, and
`[1, 2, 3, 4]` (`arXiv:2601.22363v1`, `QBP20260129.tex:250, 265, 269-270, 1253`) under standard
Lean axioms.

## Main declarations

* `Papers.«arxiv-2601.22363».qbpPQ0LogicalZString`, `qbpPQ0DualXMembrane`,
  `hammingNorm_qbpPQ0LogicalZString`, `hammingNorm_qbpPQ0DualXMembrane`, `qbpPQ0Code_zDist`,
  `qbpPQ0Code_xDist`, `qbpPQ0Code_dist`, `tdCode_step_one_dist`.
* `Papers.«arxiv-2601.22363».toricTD_commutes`, `toricTD_card_qubits`, `toricTD_xCheckWeight`,
  `toricTD_zCheckWeight`, `toricTD_logicalDim`, `toricTD_zDist`, `toricTD_xDist`,
  `toricTD_dist`.
* `Papers.«arxiv-2601.22363».td0122_params`, `td1233_params`, `td2344_params`, `td1234_params`.

## Source correspondence

* `QBP20260129.tex:250, 265`: `(p, q, 0)` QBP and dual `[p - q - 1, p - q, p - q + 1, p]` TD.
* `QBP20260129.tex:269-270` (Fig. 4): `[0, 1, 2, 2]`, `[1, 2, 3, 3]`, `[2, 3, 4, 4]`, and
  `[1, 2, 3, 4]`.
* `QBP20260129.tex:1253`: `[D - 2, D - 1, D, D]` toric TD code family.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2601_22363

open Finset Matrix Module PiTensorProduct QuantumCoding
open scoped TensorProduct

/-! ### 1. Exact Distances of General `(p, q, 0)` QBP and Dual TD Codes -/

section GeneralPQ0Distances

private lemma adaptedLocalBasis_repr_local_inl_eq_zero {L : ℕ} [NeZero L] (m₀ u : Fin L)
    (hu : u ≠ m₀) :
    (adaptedLocalBasis L m₀).repr (localSpaceBasis (Fin L) (Fin L) (.inl u)) (.inl m₀) = 0 := by
  rw [localSpaceBasis_inl, ← rep1DBitBasis_of_ne L hu, ← adaptedLocalBasis_inl, Basis.repr_self,
    Finsupp.single_apply]
  simp [hu]

private lemma adaptedLocalBasis_repr_local_inr_eq_zero {L : ℕ} [NeZero L] (m₀ c : Fin L) :
    (adaptedLocalBasis L m₀).repr (localSpaceBasis (Fin L) (Fin L) (.inr c)) (.inl m₀) = 0 := by
  rw [localSpaceBasis_inr]
  have hmem : ((0 : Fin L → ZMod 2), Pi.single c (1 : ZMod 2)) ∈
      Submodule.span (ZMod 2) ((adaptedLocalBasis L m₀) '' Set.range Sum.inr) := by
    have hsp : Pi.single c (1 : ZMod 2) ∈
        Submodule.span (ZMod 2) (Set.range (rep1DCheckBasis L m₀)) := by
      rw [(rep1DCheckBasis L m₀).span_eq]; exact Submodule.mem_top
    rw [Submodule.mem_span_range_iff_exists_fun] at hsp
    obtain ⟨a, ha⟩ := hsp
    have hpair : ((0 : Fin L → ZMod 2), Pi.single c (1 : ZMod 2)) =
        ∑ k : Fin L, a k • adaptedLocalBasis L m₀ (.inr k) := by
      rw [← ha]
      ext i <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, adaptedLocalBasis_inr]
    rw [hpair]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨.inr k, ⟨k, rfl⟩, rfl⟩)
  rw [Basis.mem_span_image] at hmem
  by_contra hnz
  rcases hmem (Finsupp.mem_support_iff.mpr hnz) with ⟨k, hk⟩
  cases hk

private lemma coe_tpChainGroupEquiv_symm {p k : ℕ} {Bit Check : Fin p → Type*}
    [∀ i, Fintype (Bit i)] [∀ i, Fintype (Check i)] (f : TPBasisIdx Bit Check k → ZMod 2) :
    ((tpChainGroupEquiv Bit Check k).symm f : GlobalSpace Bit Check) =
      ∑ q : TPBasisIdx Bit Check k, f q • globalBasis q.1 := by
  classical
  let eSymm := (tpChainGroupEquiv Bit Check k).symm.toLinearMap
  have hf : f = ∑ q : TPBasisIdx Bit Check k, f q • Pi.single q (1 : ZMod 2) := by
    funext q'; simp [Finset.sum_apply, Pi.single_apply]
  have h1 : eSymm f = ∑ q : TPBasisIdx Bit Check k, f q • eSymm (Pi.single q (1 : ZMod 2)) := by
    conv_lhs => rw [hf]
    simp_rw [map_sum, map_smul]
  change (eSymm f : GlobalSpace Bit Check) = _
  rw [h1, Submodule.coe_sum]
  exact Finset.sum_congr rfl fun q _ ↦ by
    rw [Submodule.coe_smul_of_tower, LinearEquiv.coe_toLinearMap, coe_tpChainGroupEquiv_symm_single]

private lemma exists_missing_axis_coord_Q {p q L : ℕ}
    (v : TPBasisIdx (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) q → ZMod 2)
    (hlt : hammingNorm v < L) (i : Fin p) :
    ∃ m₀ : Fin L, ∀ q' : TPBasisIdx (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) q,
      (q'.1 i).elim id id = m₀ → v q' = 0 := by
  classical
  let img := (CSSCode.support v).image fun q' ↦ (q'.1 i).elim id id
  have hcard : img.card < (Finset.univ : Finset (Fin L)).card := calc
    img.card ≤ (CSSCode.support v).card := Finset.card_image_le
    _ = hammingNorm v := CSSCode.card_support_eq_hammingNorm v
    _ < L := hlt
    _ = (Finset.univ : Finset (Fin L)).card := (Finset.card_fin L).symm
  obtain ⟨m₀, _, hm₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  refine ⟨m₀, fun q' hq ↦ by_contra fun hnz ↦ ?_⟩
  exact hm₀ (Finset.mem_image.mpr ⟨q', CSSCode.mem_support_iff.mpr hnz, hq⟩)

private lemma repr_monomialOp_globalBasis_Q {p : ℕ} {Bit Check : Fin p → Type*}
    [∀ i, Finite (Bit i)] [∀ i, Finite (Check i)]
    [∀ i, DecidableEq (Bit i)] [∀ i, DecidableEq (Check i)]
    (C : Π i : Fin p, ClassicalCode (Bit i) (Check i))
    (S : Finset (Fin p)) (x y : Π i : Fin p, Bit i ⊕ Check i) :
    (globalBasis (Bit := Bit) (Check := Check)).repr
        (monomialOp C S (globalBasis x)) y =
      ∏ i : Fin p, if i ∈ S then
        (match x i, y i with | .inl b, .inr c => (C i).δ (Pi.single b 1) c | _, _ => 0)
      else if x i = y i then 1 else 0 := by
  classical
  rw [globalBasis_apply, monomialOp_tprod, globalBasis_repr_tprod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ S
  · simp only [ite_eq_left hi]; cases x i <;> cases y i <;> simp [extDiff_apply]
  · simp only [ite_eq_right hi, Basis.repr_self, Finsupp.single_apply]

private lemma rep1D_const_one_delta_zero (L : ℕ) [NeZero L] :
    (rep1DCode L).δ (fun _ ↦ (1 : ZMod 2)) = 0 := by
  rw [← ClassicalCode.mem_codeSubspace_iff, ker_rep1DCode_eq_repetitionCode,
    TauCeti.mem_repetitionCode]
  exact ⟨1, rfl⟩

private def pq0BasisSet (p q : ℕ) : Finset (Fin p) :=
  Finset.univ.filter fun i : Fin p ↦ i.1 < q

private lemma card_pq0BasisSet {p q : ℕ} (hqp : q ≤ p) : (pq0BasisSet p q).card = q := by
  have hbij : (pq0BasisSet p q).card = (Finset.univ : Finset (Fin q)).card :=
    Finset.card_bij (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun j _ ↦ ⟨Fin.castLE hqp j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩,
        Fin.ext rfl⟩)
  simpa using hbij

private lemma card_pq0BasisSet_compl {p q : ℕ} (hqp : q ≤ p) :
    (pq0BasisSet p q)ᶜ.card = p - q := by
  rw [Finset.card_compl, Fintype.card_fin, card_pq0BasisSet hqp]

private def pq0ZIdx {p q L : ℕ} [NeZero L] (hq : 1 ≤ q) (hqp : q < p) (t : Fin L) :
    TPBasisIdx (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) q :=
  ⟨fun i : Fin p ↦
      if i = ⟨0, by omega⟩ then .inl t
      else if i.1 < q then .inl 0 else .inr 0, by
    have hbs : bitSupport (fun i : Fin p ↦
        if i = ⟨0, by omega⟩ then (.inl t : Fin L ⊕ Fin L)
        else if i.1 < q then .inl 0 else .inr 0) = pq0BasisSet p q := by
      ext i
      simp only [mem_bitSupport_iff, pq0BasisSet, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hi0 : i = ⟨0, by omega⟩
      · subst hi0; simp; omega
      · by_cases hiq : i.1 < q <;> simp [hi0, hiq]
    rw [hbs, card_pq0BasisSet hqp.le]⟩

private def pq0XIdx {p q L : ℕ} [NeZero L] (hqp : q < p)
    (t : ↑(pq0BasisSet p q)ᶜ → Fin L) :
    TPBasisIdx (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) q :=
  ⟨fun i : Fin p ↦ if hi : i ∈ pq0BasisSet p q then .inl 0
      else .inr (t ⟨i, Finset.mem_compl.mpr hi⟩), by
    have hbs : bitSupport (fun i : Fin p ↦
        if hi : i ∈ pq0BasisSet p q then (.inl 0 : Fin L ⊕ Fin L)
        else .inr (t ⟨i, Finset.mem_compl.mpr hi⟩)) = pq0BasisSet p q := by
      ext i
      rw [mem_bitSupport_iff]
      by_cases hi : i ∈ pq0BasisSet p q <;> simp [hi]
    rw [hbs, card_pq0BasisSet hqp.le]⟩

/-- Explicit weight-`L` logical `Z`-string operator for `qbpPQ0Code p q L` (`1 ≤ q < p`). -/
def qbpPQ0LogicalZString (p q L : ℕ) [NeZero L] (hq : 1 ≤ q) (hqp : q < p) :
    TPBasisIdx (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) q → ZMod 2 :=
  fun q' ↦ if ∃ t : Fin L,
      q'.1 = (fun i : Fin p ↦
        if i = ⟨0, by omega⟩ then .inl t
        else if i.1 < q then .inl 0 else .inr 0)
    then 1 else 0

/-- Definitional unfolding of `qbpPQ0LogicalZString`. -/
theorem qbpPQ0LogicalZString_def (p q L : ℕ) [NeZero L] (hq : 1 ≤ q) (hqp : q < p) :
    qbpPQ0LogicalZString p q L hq hqp =
      (fun q' ↦ if ∃ t : Fin L,
        q'.1 = (fun i : Fin p ↦
          if i = ⟨0, by omega⟩ then .inl t
          else if i.1 < q then .inl 0 else .inr 0)
      then 1 else 0) := (rfl)

/-- Explicit weight-`L ^ (p - q)` logical `X`-membrane operator for `qbpPQ0Code p q L`
(`1 ≤ q < p`). -/
def qbpPQ0DualXMembrane (p q L : ℕ) [NeZero L] :
    TPBasisIdx (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) q → ZMod 2 :=
  fun q' ↦ if ∃ t : ↑(Finset.univ.filter fun i : Fin p ↦ i.1 < q)ᶜ → Fin L,
      q'.1 = (fun i : Fin p ↦
        if hi : i ∈ Finset.univ.filter fun i : Fin p ↦ i.1 < q then .inl 0
        else .inr (t ⟨i, Finset.mem_compl.mpr hi⟩))
    then 1 else 0

/-- Definitional unfolding of `qbpPQ0DualXMembrane`. -/
theorem qbpPQ0DualXMembrane_def (p q L : ℕ) [NeZero L] :
    qbpPQ0DualXMembrane p q L =
      (fun q' ↦ if ∃ t : ↑(Finset.univ.filter fun i : Fin p ↦ i.1 < q)ᶜ → Fin L,
        q'.1 = (fun i : Fin p ↦
          if hi : i ∈ Finset.univ.filter fun i : Fin p ↦ i.1 < q then .inl 0
          else .inr (t ⟨i, Finset.mem_compl.mpr hi⟩))
      then 1 else 0) :=
  (rfl)

private lemma pq0ZIdx_injective {p q L : ℕ} [NeZero L] (hq : 1 ≤ q) (hqp : q < p) :
    Function.Injective (pq0ZIdx (L := L) hq hqp) := fun _ _ h ↦ by
  simpa [pq0ZIdx] using congrFun (congrArg Subtype.val h) ⟨0, by omega⟩

private lemma pq0XIdx_injective {p q L : ℕ} [NeZero L] (hqp : q < p) :
    Function.Injective (pq0XIdx (L := L) hqp) := fun t₁ t₂ h ↦ funext fun ⟨j, hj⟩ ↦ by
  have hj' : j ∉ pq0BasisSet p q := Finset.mem_compl.mp hj
  have hval : (pq0XIdx (L := L) hqp t₁).1 j = (pq0XIdx (L := L) hqp t₂).1 j :=
    congrFun (congrArg Subtype.val h) j
  dsimp only [pq0XIdx] at hval
  rw [dite_eq_right hj', dite_eq_right hj'] at hval
  exact Sum.inr.inj hval

/-- Hamming weight of `qbpPQ0LogicalZString p q L hq hqp` is `L`. -/
theorem hammingNorm_qbpPQ0LogicalZString (p q L : ℕ) [NeZero L] (hq : 1 ≤ q) (hqp : q < p) :
    hammingNorm (qbpPQ0LogicalZString p q L hq hqp) = L := by
  classical
  rw [← CSSCode.card_support_eq_hammingNorm]
  have hsupp : CSSCode.support (qbpPQ0LogicalZString p q L hq hqp) =
      Finset.univ.image (pq0ZIdx hq hqp) := by
    ext q'; simp only [CSSCode.mem_support_iff, qbpPQ0LogicalZString_def, Finset.mem_image,
      Finset.mem_univ, true_and, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not]
    exact ⟨fun ⟨t, ht⟩ ↦ ⟨t, Subtype.ext ht.symm⟩, fun ⟨t, ht⟩ ↦ ⟨t, congrArg Subtype.val ht.symm⟩⟩
  rw [hsupp, Finset.card_image_of_injective _ (pq0ZIdx_injective hq hqp), Finset.card_univ,
    Fintype.card_fin]

/-- Hamming weight of `qbpPQ0DualXMembrane p q L` is `L ^ (p - q)`. -/
theorem hammingNorm_qbpPQ0DualXMembrane (p q L : ℕ) [NeZero L] (hqp : q < p) :
    hammingNorm (qbpPQ0DualXMembrane p q L) = L ^ (p - q) := by
  classical
  rw [← CSSCode.card_support_eq_hammingNorm]
  have hsupp : CSSCode.support (qbpPQ0DualXMembrane p q L) =
      Finset.univ.image (pq0XIdx hqp) := by
    ext q'; simp only [CSSCode.mem_support_iff, qbpPQ0DualXMembrane_def, Finset.mem_image,
      Finset.mem_univ, true_and, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not]
    exact ⟨fun ⟨t, ht⟩ ↦ ⟨t, Subtype.ext ht.symm⟩, fun ⟨t, ht⟩ ↦ ⟨t, congrArg Subtype.val ht.symm⟩⟩
  rw [hsupp, Finset.card_image_of_injective _ (pq0XIdx_injective hqp), Finset.card_univ,
    Fintype.card_fun, Fintype.card_coe, card_pq0BasisSet_compl hqp.le, Fintype.card_fin]

/-- `qbpPQ0DualXMembrane` and `qbpPQ0LogicalZString` anticommute: dot product is `1`. -/
theorem qbpPQ0DualXMembrane_dotProduct_logicalZString (p q L : ℕ) [NeZero L] (hq : 1 ≤ q)
    (hqp : q < p) :
    qbpPQ0DualXMembrane p q L ⬝ᵥ qbpPQ0LogicalZString p q L hq hqp = 1 := by
  classical
  let q₀ := pq0ZIdx (L := L) hq hqp 0
  have hq₀_eq : q₀ = pq0XIdx hqp (fun _ ↦ 0) := Subtype.ext (funext fun i ↦ by
    dsimp only [q₀, pq0ZIdx, pq0XIdx, pq0BasisSet]
    by_cases hi0 : i = ⟨0, by omega⟩
    · subst hi0; simp [show (0 : ℕ) < q by omega]
    · by_cases hiq : i.1 < q <;> simp [hi0, hiq])
  rw [dotProduct, Finset.sum_eq_single q₀]
  · have hx : qbpPQ0DualXMembrane p q L q₀ = 1 := by
      rw [hq₀_eq, qbpPQ0DualXMembrane_def]; exact ite_eq_left ⟨fun _ ↦ 0, rfl⟩
    have hz : qbpPQ0LogicalZString p q L hq hqp q₀ = 1 := by
      rw [qbpPQ0LogicalZString_def]; exact ite_eq_left ⟨0, rfl⟩
    rw [hx, hz, mul_one]
  · intro q' _ hne
    by_cases hz : qbpPQ0LogicalZString p q L hq hqp q' = 0
    · rw [hz, mul_zero]
    · have hex : ∃ t : Fin L, q' = pq0ZIdx hq hqp t := by
        rw [qbpPQ0LogicalZString_def] at hz
        by_contra hno
        exact hz (ite_eq_right fun ⟨t, ht⟩ ↦ hno ⟨t, Subtype.ext ht⟩)
      obtain ⟨t, rfl⟩ := hex
      have ht0 : t ≠ 0 := fun h ↦ hne (h ▸ rfl)
      have hx0 : qbpPQ0DualXMembrane p q L (pq0ZIdx hq hqp t) = 0 := by
        rw [qbpPQ0DualXMembrane_def, ite_eq_right_iff]
        rintro ⟨t', ht'⟩
        have h0 := congrFun ht' ⟨0, by omega⟩
        dsimp only [pq0ZIdx] at h0
        have hmem : (⟨0, by omega⟩ : Fin p) ∈ Finset.univ.filter fun i : Fin p ↦ i.1 < q :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩
        rw [ite_eq_left rfl, dite_eq_left hmem] at h0
        exact False.elim (ht0 (Sum.inl.inj h0))
      rw [hx0, zero_mul]
  · intro hm; exact absurd (Finset.mem_univ q₀) hm

/-- `qbpPQ0LogicalZString` belongs to `(qbpPQ0Code p q L).zNormalizerCode`. -/
theorem qbpPQ0LogicalZString_mem_zNormalizerCode (p q L : ℕ) [NeZero L] (hq : 1 ≤ q)
    (hqp : q < p) :
    qbpPQ0LogicalZString p q L hq hqp ∈ (qbpPQ0Code p q L).zNormalizerCode := by
  classical
  let j₀ : Fin p := ⟨0, by omega⟩
  let S₀ := pq0BasisSet p q
  let v : GlobalSpace (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) :=
    ⨂ₜ[ZMod 2] i : Fin p,
      if i = j₀ then (fun _ ↦ 1, 0)
      else if i.1 < q then (Pi.single 0 1, 0) else (0, Pi.single 0 1)
  have hv_sec : v ∈ sectorSubmodule (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) S₀ :=
    tprod_mem_sectorSubmodule S₀ _
      (fun i hi ↦ by
        have hiq : i.1 < q := (Finset.mem_filter.mp hi).2
        by_cases hi0 : i = j₀ <;> simp [hi0, hiq])
      (fun j hj ↦ by
        have hjq : ¬ j.1 < q := fun h ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have hj0 : j ≠ j₀ := fun h ↦ hjq (h ▸ (by dsimp [j₀]; omega))
        simp [hj0, hjq])
  have hv_tp : v ∈ tpChainGroup (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) q := by
    rw [tpChainGroup_eq_iSup_sector]
    exact Submodule.mem_iSup_of_mem S₀ (Submodule.mem_iSup_of_mem
      (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, card_pq0BasisSet hqp.le⟩) hv_sec)
  have hker : ⟨v, hv_tp⟩ ∈
      LinearMap.ker (qbpBoundary1 (fun _ : Fin p ↦ rep1DCode L) q 0 (Nat.zero_le q)) := by
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    rw [coe_qbpBoundary1_apply, qbpBoundary1Poly_def, Nat.sub_zero, elemSym_def, map_sum,
      LinearMap.sum_apply, Submodule.coe_zero]
    refine Finset.sum_eq_zero fun T hT ↦ ?_
    rw [polyRep_monomial, monomialOp_tprod, PiTensorProduct.tprod_eq_tprodCoeff_one]
    rcases Finset.mem_powersetCard.mp hT with ⟨_, hTc⟩
    by_cases hTS : T = S₀
    · subst hTS
      refine PiTensorProduct.zero_tprodCoeff' (1 : ZMod 2) _ j₀ ?_
      have hj₀ : j₀ ∈ S₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [j₀]; omega⟩
      simp [hj₀, extDiff_apply, rep1D_const_one_delta_zero]
    · obtain ⟨j, hjT, hjS⟩ : ∃ j ∈ T, j ∉ S₀ := by
        by_contra hno; push Not at hno
        exact hTS (Finset.eq_of_subset_of_card_le hno (by rw [hTc, card_pq0BasisSet hqp.le]))
      refine PiTensorProduct.zero_tprodCoeff' (1 : ZMod 2) _ j ?_
      have hjq : ¬ j.1 < q := fun h ↦ hjS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hj0 : j ≠ j₀ := fun h ↦ hjq (h ▸ (by dsimp [j₀]; omega))
      simp [hjT, hj0, hjq]
  have heq : tpChainGroupEquiv (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) q ⟨v, hv_tp⟩ =
      qbpPQ0LogicalZString p q L hq hqp := by
    ext q'
    rw [tpChainGroupEquiv_apply, globalBasis_repr_tprod]
    by_cases hq' : ∃ t : Fin L, q' = pq0ZIdx hq hqp t
    · obtain ⟨t, rfl⟩ := hq'
      have hval : qbpPQ0LogicalZString p q L hq hqp (pq0ZIdx hq hqp t) = 1 := by
        rw [qbpPQ0LogicalZString_def]
        exact ite_eq_left ⟨t, rfl⟩
      rw [hval]
      refine Finset.prod_eq_one fun i _ ↦ ?_
      by_cases hi0 : i = j₀
      · subst hi0; simp [pq0ZIdx, j₀, localSpaceBasis_repr_apply]
      · have hine : i ≠ ⟨0, by omega⟩ := hi0
        by_cases hiq : i.1 < q <;> simp [pq0ZIdx, hi0, hine, hiq, localSpaceBasis_repr_apply]
    · have hval : qbpPQ0LogicalZString p q L hq hqp q' = 0 := by
        rw [qbpPQ0LogicalZString_def]
        exact ite_eq_right fun ⟨t, ht⟩ ↦ hq' ⟨t, Subtype.ext ht⟩
      rw [hval]
      have hbad : ∃ i : Fin p, (localSpaceBasis (Fin L) (Fin L)).repr
          (if i = j₀ then (fun _ ↦ 1, 0)
            else if i.1 < q then (Pi.single 0 1, 0) else (0, Pi.single 0 1)) (q'.1 i) = 0 := by
        by_contra hall; push Not at hall
        have hq0_l : (q'.1 j₀).isLeft := by
          by_contra hnl
          have h0 := hall j₀
          cases hqj : q'.1 j₀ with
          | inl _ => simp [hqj] at hnl
          | inr _ => simp [hqj, localSpaceBasis_repr_apply] at h0
        cases hq0 : q'.1 j₀ with
        | inr _ => simp [hq0] at hq0_l
        | inl t =>
          apply hq'; refine ⟨t, Subtype.ext (funext fun i ↦ ?_)⟩
          by_cases hi0 : i = j₀
          · subst hi0; simp [pq0ZIdx, j₀, hq0]
          · have hi := hall i
            have hine : i ≠ ⟨0, by omega⟩ := hi0
            by_cases hiq : i.1 < q
            · simp only [ite_eq_right hi0, ite_eq_left hiq, localSpaceBasis_repr_apply] at hi
              cases hqi : q'.1 i with
              | inr _ => simp [hqi] at hi
              | inl b =>
                have hb0 : b = 0 := by_contra fun hn ↦ by
                  rw [hqi, Sum.elim_inl, Pi.single_apply, ite_eq_right hn] at hi
                  exact hi rfl
                rw [hb0]
                dsimp only [pq0ZIdx]
                rw [ite_eq_right hine, ite_eq_left hiq]
            · simp only [ite_eq_right hi0, ite_eq_right hiq, localSpaceBasis_repr_apply] at hi
              cases hqi : q'.1 i with
              | inl _ => simp [hqi] at hi
              | inr c =>
                have hc0 : c = 0 := by_contra fun hn ↦ by
                  rw [hqi, Sum.elim_inr, Pi.single_apply, ite_eq_right hn] at hi
                  exact hi rfl
                rw [hc0]
                dsimp only [pq0ZIdx]
                rw [ite_eq_right hine, ite_eq_right hiq]
      obtain ⟨i, hi⟩ := hbad
      exact Finset.prod_eq_zero (Finset.mem_univ i) hi
  rw [← heq, zNormalizerCode_qbpPQ0Code_eq_map]
  exact ⟨⟨v, hv_tp⟩, hker, rfl⟩

/-- `qbpPQ0DualXMembrane` belongs to `(qbpPQ0Code p q L).xNormalizerCode`. -/
theorem qbpPQ0DualXMembrane_mem_xNormalizerCode (p q L : ℕ) [NeZero L] (hqp : q < p) :
    qbpPQ0DualXMembrane p q L ∈ (qbpPQ0Code p q L).xNormalizerCode := by
  classical
  rw [CSSCode.mem_xNormalizerCode_iff_xSyndrome]
  ext ⟨l, z⟩
  rw [Pi.zero_apply, CSSCode.xSyndrome_def, Matrix.mulVec_apply, dotProduct]
  simp_rw [Matrix.row_apply, qbpPQ0Code_hZ_apply, fractonBranches_poly, map_add,
    LinearMap.add_apply, LinearEquiv.map_add, Finsupp.add_apply, add_mul, Finset.sum_add_distrib]
  have hk_zero : ∀ k ∈ l.1.1,
      (∑ q' : TPBasisIdx (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) q,
        (globalBasis (Bit := fun _ : Fin p ↦ Fin L) (Check := fun _ : Fin p ↦ Fin L)).repr
          (polyRep (fun _ : Fin p ↦ rep1DCode L) (delta p k) (globalBasis z.1)) q'.1 *
          qbpPQ0DualXMembrane p q L q') = 0 := fun k hkI ↦ by
    have hzI : bitSupport z.1 = l.1.1 := z.2.trans (fractonBranches_support p q l)
    obtain ⟨b_k, hzb_k⟩ := (mem_bitSupport_iff z.1 k).mp (hzI ▸ hkI)
    have hsum_supp :
        (∑ q' : TPBasisIdx (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) q,
          (globalBasis (Bit := fun _ : Fin p ↦ Fin L) (Check := fun _ : Fin p ↦ Fin L)).repr
            (polyRep (fun _ : Fin p ↦ rep1DCode L) (delta p k) (globalBasis z.1)) q'.1 *
            qbpPQ0DualXMembrane p q L q') =
        ∑ t : ↑(pq0BasisSet p q)ᶜ → Fin L,
          (globalBasis (Bit := fun _ : Fin p ↦ Fin L) (Check := fun _ : Fin p ↦ Fin L)).repr
            (monomialOp (fun _ : Fin p ↦ rep1DCode L) {k} (globalBasis z.1))
            (pq0XIdx hqp t).1 := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (pq0XIdx (L := L) hqp)))]
      · rw [Finset.sum_image (fun _ _ _ _ h ↦ pq0XIdx_injective hqp h)]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        have hx1 : qbpPQ0DualXMembrane p q L (pq0XIdx hqp t) = 1 := by
          rw [qbpPQ0DualXMembrane_def]; exact ite_eq_left ⟨t, rfl⟩
        rw [polyRep_delta, hx1, mul_one]
      · intro q' _ hq'
        have hx0 : qbpPQ0DualXMembrane p q L q' = 0 := by
          rw [qbpPQ0DualXMembrane_def]
          exact ite_eq_right fun ⟨t, ht⟩ ↦
            hq' (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, Subtype.ext ht.symm⟩)
        rw [hx0, mul_zero]
    rw [hsum_supp]
    by_cases hIk : l.1.1.erase k = pq0BasisSet p q
    · have hk_not : k ∉ pq0BasisSet p q := hIk ▸ Finset.notMem_erase k l.1.1
      by_cases hmatch : (∀ i ∈ pq0BasisSet p q, z.1 i = .inl 0) ∧
          (∀ j ∈ l.1.1ᶜ, ∃ c₀ : Fin L, z.1 j = .inr c₀)
      · obtain ⟨hmS, hmC⟩ := hmatch
        choose c₀ hc₀ using fun j : ↑(l.1.1ᶜ) ↦ hmC j.1 j.2
        let t₀ : ↑(pq0BasisSet p q)ᶜ → Fin L := fun j ↦
          if hj : j.1 ∈ l.1.1ᶜ then c₀ ⟨j.1, hj⟩ else 0
        have honly : ∀ t : ↑(pq0BasisSet p q)ᶜ → Fin L,
            (∀ j : ↑(l.1.1ᶜ), t ⟨j.1, Finset.mem_compl.mpr fun hm ↦
              Finset.mem_compl.mp j.2 (Finset.erase_subset k l.1.1 (hIk ▸ hm))⟩ = c₀ j) →
            (globalBasis (Bit := fun _ : Fin p ↦ Fin L) (Check := fun _ : Fin p ↦ Fin L)).repr
              (monomialOp (fun _ : Fin p ↦ rep1DCode L) {k} (globalBasis z.1))
              (pq0XIdx hqp t).1 = (rep1DCode L).δ (Pi.single b_k 1)
                (t ⟨k, Finset.mem_compl.mpr hk_not⟩) := fun t ht ↦ by
          rw [repr_monomialOp_globalBasis_Q]
          refine (Finset.prod_eq_single k (fun i _ hik ↦ ?_)
            (fun h ↦ absurd (Finset.mem_univ k) h)).trans ?_
          · rw [ite_eq_right (Finset.mem_singleton.not.mpr hik)]
            by_cases hiS : i ∈ pq0BasisSet p q
            · simp [pq0XIdx, hiS, hmS i hiS]
            · have hiIc : i ∈ l.1.1ᶜ := Finset.mem_compl.mpr fun hiI ↦
                hiS (hIk ▸ Finset.mem_erase.mpr ⟨hik, hiI⟩)
              refine ite_eq_left ?_
              dsimp only [pq0XIdx]
              rw [dite_eq_right hiS, hc₀ ⟨i, hiIc⟩, ht ⟨i, hiIc⟩]
          · dsimp only [pq0XIdx]
            rw [ite_eq_left (Finset.mem_singleton_self k), dite_eq_right hk_not, hzb_k]
        let f : Fin L → (↑(pq0BasisSet p q)ᶜ → Fin L) := fun c j ↦
          if j.1 = k then c else t₀ j
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)) fun t _ ht ↦ ?_]
        · rw [Finset.sum_image fun c₁ _ c₂ _ he ↦ by
            simpa [f] using congrFun he ⟨k, Finset.mem_compl.mpr hk_not⟩]
          have hfin : (∑ c : Fin L, (rep1DCode L).δ (Pi.single b_k 1) c) = 0 := by
            have hs : (rep1DCode L).δ (Pi.single b_k 1) ∈
                TauCeti.singleParityCheckCode (ZMod 2) (Fin L) := by
              rw [← range_rep1DCode_eq_singleParityCheckCode L, ClassicalCode.syndromeImage_def]
              exact ⟨Pi.single b_k 1, rfl⟩
            exact (TauCeti.mem_singleParityCheckCode (ZMod 2) (Fin L)).mp hs
          rw [← hfin]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          have ht_eq := honly (f c) fun j ↦ by
            have hjk : j.1 ≠ k := fun heq ↦ Finset.mem_compl.mp j.2 (heq ▸ hkI)
            dsimp only [f, t₀]
            rw [ite_eq_right hjk, dite_eq_left j.2]
          simpa [f] using ht_eq
        · by_contra hnz
          rw [repr_monomialOp_globalBasis_Q] at hnz
          have hall_eq : ∀ i ≠ k, z.1 i = (pq0XIdx hqp t).1 i := fun i hik ↦ by
            by_contra hne
            have h0 : (if i ∈ ({k} : Finset (Fin p)) then
                (match z.1 i, (pq0XIdx hqp t).1 i with
                | .inl b, .inr c => (rep1DCode L).δ (Pi.single b 1) c
                | _, _ => 0) else
                if z.1 i = (pq0XIdx hqp t).1 i then (1 : ZMod 2) else 0) = 0 := by
              rw [ite_eq_right (Finset.mem_singleton.not.mpr hik), ite_eq_right hne]
            exact hnz (Finset.prod_eq_zero (Finset.mem_univ i)
              (by rw [ite_eq_right (Finset.mem_singleton.not.mpr hik), ite_eq_right hne]))
          apply ht; refine Finset.mem_image.mpr ⟨t ⟨k, Finset.mem_compl.mpr hk_not⟩,
            Finset.mem_univ _, funext fun j ↦ ?_⟩
          by_cases hjk : j.1 = k
          · have hjeq : (⟨k, Finset.mem_compl.mpr hk_not⟩ : ↑(pq0BasisSet p q)ᶜ) = j :=
              Subtype.ext hjk.symm
            dsimp only [f]; rw [ite_eq_left hjk]; exact congrArg t hjeq
          · have hjS : j.1 ∉ pq0BasisSet p q := Finset.mem_compl.mp j.2
            have hjIc : j.1 ∈ l.1.1ᶜ := Finset.mem_compl.mpr fun hm ↦
              hjS ((congrArg (j.1 ∈ ·) hIk).mp (Finset.mem_erase.mpr ⟨hjk, hm⟩))
            have heq := hall_eq j.1 hjk
            dsimp only [pq0XIdx] at heq
            rw [hc₀ ⟨j.1, hjIc⟩, dite_eq_right hjS] at heq
            dsimp only [f, t₀]
            rw [ite_eq_right hjk, dite_eq_left hjIc]
            exact Sum.inr.inj heq
      · refine Finset.sum_eq_zero fun t _ ↦ ?_
        rw [repr_monomialOp_globalBasis_Q]
        by_cases hmS : ∀ i ∈ pq0BasisSet p q, z.1 i = .inl 0
        · have hex : ∃ j ∈ l.1.1ᶜ, ¬ ∃ c₀ : Fin L, z.1 j = .inr c₀ := by
            by_contra hno; push Not at hno; exact hmatch ⟨hmS, hno⟩
          obtain ⟨j, hjIc, hjno⟩ := hex
          cases hzj : z.1 j with
          | inr c => exact absurd ⟨c, hzj⟩ hjno
          | inl b =>
            exact absurd ((mem_bitSupport_iff z.1 j).mpr ⟨b, hzj⟩)
              (hzI ▸ Finset.mem_compl.mp hjIc)
        · push Not at hmS; obtain ⟨i, hiS, hzi⟩ := hmS
          have hik : i ≠ k := fun heq ↦ hk_not (heq ▸ hiS)
          refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
          simp [Finset.mem_singleton.not.mpr hik, pq0XIdx, hiS, hzi]
    · obtain ⟨i, hiS, hiIk⟩ : ∃ i ∈ pq0BasisSet p q, i ∉ l.1.1.erase k := by
        by_contra hno; push Not at hno
        exact hIk (Finset.eq_of_subset_of_card_le hno (by
          rw [card_pq0BasisSet hqp.le, Finset.card_erase_of_mem hkI, l.1.2]; omega)).symm
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      rw [repr_monomialOp_globalBasis_Q]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      by_cases hik : i = k
      · subst hik; simp [pq0XIdx, hiS]
      · have hiI : i ∉ l.1.1 := fun hm ↦ hiIk (Finset.mem_erase.mpr ⟨hik, hm⟩)
        cases hzi : z.1 i with
        | inl b => exact absurd ((mem_bitSupport_iff z.1 i).mpr ⟨b, hzi⟩) (hzI ▸ hiI)
        | inr c => simp [Finset.mem_singleton.not.mpr hik, pq0XIdx, hiS]
  have hk_a : fractonPivot l.1.2 ∈ l.1.1 := fractonPivot_mem l.1.2
  have hk_b : l.2.1 ∈ l.1.1 := (Finset.mem_sdiff.mp l.2.2).1
  rw [hk_zero _ hk_a, hk_zero _ hk_b, add_zero]

/-- `qbpPQ0LogicalZString` is not in `(qbpPQ0Code p q L).zStabilizerCode`. -/
theorem qbpPQ0LogicalZString_notMem_zStabilizerCode (p q L : ℕ) [NeZero L] (hq : 1 ≤ q)
    (hqp : q < p) :
    qbpPQ0LogicalZString p q L hq hqp ∉ (qbpPQ0Code p q L).zStabilizerCode := by
  intro hz
  have hx := qbpPQ0DualXMembrane_mem_xNormalizerCode p q L hqp
  rw [CSSCode.xNormalizerCode_eq_euclideanDual_zStabilizerCode, Submodule.mem_euclideanDual] at hx
  have h0 := hx _ hz
  rw [dotProduct_comm, qbpPQ0DualXMembrane_dotProduct_logicalZString] at h0
  exact one_ne_zero h0

/-- `qbpPQ0DualXMembrane` is not in `(qbpPQ0Code p q L).xStabilizerCode`. -/
theorem qbpPQ0DualXMembrane_notMem_xStabilizerCode (p q L : ℕ) [NeZero L] (hq : 1 ≤ q)
    (hqp : q < p) :
    qbpPQ0DualXMembrane p q L ∉ (qbpPQ0Code p q L).xStabilizerCode := by
  intro hx
  have hz := qbpPQ0LogicalZString_mem_zNormalizerCode p q L hq hqp
  rw [CSSCode.zNormalizerCode_eq_euclideanDual_xStabilizerCode, Submodule.mem_euclideanDual] at hz
  have h0 := hz _ hx
  rw [qbpPQ0DualXMembrane_dotProduct_logicalZString] at h0
  exact one_ne_zero h0

/-- **Exact `Z`-distance in `ℕ∞`**: `(qbpPQ0Code p q L).zDistENat = L` (`1 ≤ q < p`). -/
theorem qbpPQ0Code_zDistENat (p q L : ℕ) [NeZero L] (hq : 1 ≤ q) (hqp : q < p) :
    (qbpPQ0Code p q L).zDistENat = L := by
  refine le_antisymm ?_ ?_
  · calc (qbpPQ0Code p q L).zDistENat
        ≤ (hammingNorm (qbpPQ0LogicalZString p q L hq hqp) : ℕ∞) :=
          CSSCode.zDistENat_le_hammingNorm
            (qbpPQ0LogicalZString_mem_zNormalizerCode p q L hq hqp)
            (qbpPQ0LogicalZString_notMem_zStabilizerCode p q L hq hqp)
      _ = L := by rw [hammingNorm_qbpPQ0LogicalZString]
  · rw [CSSCode.le_zDistENat_iff]
    intro z hz_norm hz_nStab
    rw [Nat.cast_le]; by_contra hlt; push Not at hlt
    choose m hm using fun i : Fin p ↦ exists_missing_axis_coord_Q z hlt i
    let e := tpChainGroupEquiv (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) q
    let zv := e.symm z
    have hzv_ker : zv ∈
        LinearMap.ker (qbpBoundary1 (fun _ : Fin p ↦ rep1DCode L) q 0 (Nat.zero_le q)) := by
      have hz' := hz_norm
      rw [zNormalizerCode_qbpPQ0Code_eq_map, Submodule.mem_map] at hz'
      obtain ⟨w, hw, hwz⟩ := hz'
      have hzv_eq : zv = w := by dsimp only [zv]; rw [← hwz]; exact e.symm_apply_apply w
      exact hzv_eq ▸ hw
    rw [ker_qbpBoundary1_Q_eq_imD2_sup_hRep p q L m hq, Submodule.mem_sup] at hzv_ker
    obtain ⟨s, hs, h, hh, hsh⟩ := hzv_ker
    have hcoeff_zv : ∀ S b, (∃ i₀ ∈ S.1, b i₀ = m i₀) →
        (adaptedQBasis p q L m).repr zv (S, b) = 0 := by
      rintro S b ⟨i₀, hi₀S, hi₀m⟩
      let x : Fin p → Fin L ⊕ Fin L := fun i ↦ if i ∈ S.1 then .inl (b i) else .inr (b i)
      have hrepr_eq : (adaptedQBasis p q L m).repr zv (S, b) =
          (adaptedGlobalBasis L m).repr (zv : GlobalSpace _ _) x := by
        have hzv_coe : (zv : GlobalSpace (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L)) =
            ∑ Sb : {S : Finset (Fin p) // S.card = q} × (Fin p → Fin L),
              (adaptedQBasis p q L m).repr zv Sb •
                adaptedGlobalBasis L m
                  (fun i ↦ if i ∈ Sb.1.1 then .inl (Sb.2 i) else .inr (Sb.2 i)) := by
          have hsum := congrArg Subtype.val ((adaptedQBasis p q L m).sum_repr zv).symm
          simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, coe_adaptedQBasis_apply]
            at hsum
          exact hsum
        conv_rhs => rw [hzv_coe, ← Module.Basis.coord_apply, map_sum]
        simp_rw [map_smul, smul_eq_mul, Module.Basis.coord_apply, Basis.repr_self,
          Finsupp.single_apply]
        rw [Finset.sum_eq_single (S, b)]
        · simp [x]
        · rintro ⟨S', b'⟩ _ hne
          have hne_x : (fun i ↦ if i ∈ S'.1 then (.inl (b' i) : Fin L ⊕ Fin L)
              else .inr (b' i)) ≠ x := fun heq ↦ by
            have hS_eq : S' = S := Subtype.ext (Finset.ext fun i ↦ by
              have hi := congrFun heq i
              by_cases h1 : i ∈ S'.1 <;> by_cases h2 : i ∈ S.1 <;> simp [x, h1, h2] at hi ⊢)
            subst hS_eq
            have hb_eq : b' = b := funext fun i ↦ by
              have hi := congrFun heq i
              by_cases hiS : i ∈ S'.1 <;> simpa [x, hiS] using hi
            exact hne (Prod.ext rfl hb_eq)
          simp [hne_x]
        · intro hm'; exact absurd (Finset.mem_univ (S, b)) hm'
      rw [hrepr_eq, coe_tpChainGroupEquiv_symm, ← Module.Basis.coord_apply, map_sum]
      refine Finset.sum_eq_zero fun q' _ ↦ ?_
      by_cases hzq : z q' = 0
      · rw [hzq, zero_smul, map_zero]
      · rw [map_smul, smul_eq_mul, Module.Basis.coord_apply, globalBasis_apply,
          adaptedGlobalBasis_repr_tprod]
        have hxi₀ : x i₀ = .inl (m i₀) := by simp [x, hi₀S, hi₀m]
        have hfac : (adaptedLocalBasis L (m i₀)).repr
            (localSpaceBasis (Fin L) (Fin L) (q'.1 i₀)) (x i₀) = 0 := by
          rw [hxi₀]
          cases hqi : q'.1 i₀ with
          | inl u =>
            exact adaptedLocalBasis_repr_local_inl_eq_zero (m i₀) u
              fun heq ↦ hzq (hm i₀ q' (by simp [hqi, heq]))
          | inr c => exact adaptedLocalBasis_repr_local_inr_eq_zero (m i₀) c
        rw [Finset.prod_eq_zero (Finset.mem_univ i₀) hfac, mul_zero]
    have hh0 : h = 0 := by
      apply (adaptedQBasis p q L m).repr.injective
      ext ⟨S, b⟩
      rw [map_zero, Finsupp.zero_apply]
      by_cases hcond : (∀ j ∉ S.1, b j = m j) ∧ ∃ i ∈ S.1, b i = m i
      · have hs_zero : (adaptedQBasis p q L m).repr s (S, b) = 0 :=
          ((mem_imD2Q_iff m hq s).mp hs).1 S b hcond.1
        have hzv_zero : (adaptedQBasis p q L m).repr zv (S, b) = 0 := hcoeff_zv S b hcond.2
        have hsum := congrArg (fun u ↦ (adaptedQBasis p q L m).repr u (S, b)) hsh
        rw [map_add, Finsupp.add_apply, hs_zero, zero_add] at hsum
        exact hsum.trans hzv_zero
      · exact (mem_hRepQGlobal_iff m h).mp hh S b hcond
    rw [hh0, add_zero] at hsh
    have hz_stab : z ∈ (qbpPQ0Code p q L).zStabilizerCode := by
      rw [qbpPQ0Code_def, zStabilizerCode_fractonQBPComplex_eq_map, ← tpChainGroupEquiv_def,
        Submodule.mem_map]
      exact ⟨s, hs, by rw [hsh]; exact e.apply_symm_apply z⟩
    exact hz_nStab hz_stab

private noncomputable def hVecPQ0 {p : ℕ} (L : ℕ) [NeZero L]
    (S₀ : Finset (Fin p)) (b₀ t : Fin p → Fin L) :
    GlobalSpace (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) :=
  ⨂ₜ[ZMod 2] i : Fin p,
    if i ∈ S₀ then (rep1DBitBasis L 0 (b₀ i), 0) else (0, Pi.single (t i) 1)

private lemma hVecPQ0_mem_tpChainGroup {p q L : ℕ} [NeZero L]
    (S₀ : {S : Finset (Fin p) // S.card = q}) (b₀ t : Fin p → Fin L) :
    hVecPQ0 L S₀.1 b₀ t ∈ tpChainGroup (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) q := by
  rw [tpChainGroup_eq_iSup_sector]
  refine Submodule.mem_iSup_of_mem S₀.1 (Submodule.mem_iSup_of_mem
    (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S₀.2⟩) ?_)
  exact tprod_mem_sectorSubmodule S₀.1 _ (fun i hi ↦ by simp [hi]) (fun j hj ↦ by simp [hj])

private lemma hVecPQ0_add_update_mem_zStabilizer {p q L : ℕ} [NeZero L]
    (S₀ : {S : Finset (Fin p) // S.card = q}) (b₀ t : Fin p → Fin L)
    {i₀ : Fin p} (hi₀ : i₀ ∈ S₀.1) (hb₀ : b₀ i₀ = 0)
    {j₀ : Fin p} (hj₀ : j₀ ∉ S₀.1) (c' : Fin L) :
    tpChainGroupEquiv (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) q
        ⟨hVecPQ0 L S₀.1 b₀ t, hVecPQ0_mem_tpChainGroup S₀ b₀ t⟩ +
      tpChainGroupEquiv (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) q
        ⟨hVecPQ0 L S₀.1 b₀ (Function.update t j₀ c'),
          hVecPQ0_mem_tpChainGroup S₀ b₀ _⟩ ∈
      (qbpPQ0Code p q L).zStabilizerCode := by
  classical
  have hsy : Pi.single (t j₀) (1 : ZMod 2) + Pi.single c' 1 ∈ (rep1DCode L).syndromeImage := by
    rw [range_rep1DCode_eq_singleParityCheckCode, TauCeti.mem_singleParityCheckCode]
    simp [Finset.sum_add_distrib, show (1 + 1 : ZMod 2) = 0 by decide]
  rw [ClassicalCode.syndromeImage_def, LinearMap.mem_range] at hsy
  obtain ⟨u, hu⟩ := hsy
  let I := insert j₀ S₀.1
  have hI : I.card = q + 1 := by rw [Finset.card_insert_of_notMem hj₀, S₀.2]
  have hi₀I : i₀ ∈ I := Finset.mem_insert_of_mem hi₀
  have hj₀I : j₀ ∈ I := Finset.mem_insert_self j₀ S₀.1
  have hij : i₀ ≠ j₀ := fun h ↦ hj₀ (h ▸ hi₀)
  let f₀ : Fin p → LocalSpace (Fin L) (Fin L) := fun i ↦
    if i ∈ S₀.1 then (rep1DBitBasis L 0 (b₀ i), 0) else (0, Pi.single (t i) 1)
  let f₁ : Fin p → LocalSpace (Fin L) (Fin L) := fun i ↦
    if i ∈ S₀.1 then (rep1DBitBasis L 0 (b₀ i), 0)
    else (0, Pi.single (Function.update t j₀ c' i) 1)
  let w₀ : Fin p → LocalSpace (Fin L) (Fin L) := fun i ↦
    if i = j₀ then (u, 0) else f₀ i
  let w : GlobalSpace (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) := ⨂ₜ[ZMod 2] i, w₀ i
  have hw_sec : w ∈ sectorSubmodule (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) I :=
    tprod_mem_sectorSubmodule I _
      (fun i hi ↦ by
        rcases Finset.mem_insert.mp hi with rfl | hiS
        · simp [w₀]
        · have hij' : i ≠ j₀ := fun h ↦ hj₀ (h ▸ hiS)
          simp [w₀, f₀, hij', hiS])
      (fun j hj ↦ by
        have h1 : j ≠ j₀ := fun h ↦ hj (h ▸ hj₀I)
        have h2 : j ∉ S₀.1 := fun h ↦ hj (Finset.mem_insert_of_mem h)
        simp [w₀, f₀, h1, h2])
  let br := fractonBranch hI hi₀I hj₀I
  have hbr_eq : br = branchOfSol (by omega : q < I.card)
      (fractonBranch_mem_solSpace hI hi₀I hj₀I) :=
    BootstrapBranch.ext (by simp [br]) (by simp [br])
  have hw_dom : w ∈ br.domain (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) := by
    rw [BootstrapBranch.domain_def, fractonBranch_support]; exact hw_sec
  have hmem_im : br.branchMap (fun _ : Fin p ↦ rep1DCode L) ⟨w, hw_dom⟩ ∈
      ⨆ l : FractonBranchIdx p q,
        LinearMap.range ((fractonBranches p q l).branchMap (fun _ : Fin p ↦ rep1DCode L)) :=
    (hbr_eq ▸ solSpace_branch_range_le_fractonQBPComplex (fun _ : Fin p ↦ rep1DCode L)
      (by omega : q < I.card) (fractonBranch_mem_solSpace hI hi₀I hj₀I)) ⟨_, rfl⟩
  have hmi₀ : monomialOp (fun _ : Fin p ↦ rep1DCode L) {i₀} w = 0 := by
    rw [monomialOp_tprod, PiTensorProduct.tprod_eq_tprodCoeff_one]
    refine PiTensorProduct.zero_tprodCoeff' (1 : ZMod 2) _ i₀ ?_
    simp [w₀, f₀, hij, hi₀, hb₀, extDiff_apply, rep1D_const_one_delta_zero]
  have hmj₀ : monomialOp (fun _ : Fin p ↦ rep1DCode L) {j₀} w =
      hVecPQ0 L S₀.1 b₀ t + hVecPQ0 L S₀.1 b₀ (Function.update t j₀ c') := by
    rw [monomialOp_tprod]
    have hfun : (fun i ↦ if i ∈ ({j₀} : Finset (Fin p)) then extDiff (rep1DCode L) (w₀ i)
        else w₀ i) = Function.update f₀ j₀ (f₀ j₀ + f₁ j₀) := funext fun i ↦ by
      by_cases hij' : i = j₀
      · subst hij'
        simp only [Finset.mem_singleton, ↓reduceIte, w₀, f₀, f₁, ite_eq_right hj₀, extDiff_apply,
          Function.update_self, Prod.mk_add_mk, add_zero, Prod.mk.injEq, true_and]
        rw [hu]
      · simp [w₀, f₀, hij']
    have hf₀_upd : Function.update f₀ j₀ (f₀ j₀) = f₀ := Function.update_eq_self j₀ f₀
    have hf₁_upd : Function.update f₀ j₀ (f₁ j₀) = f₁ := funext fun i ↦ by
      by_cases hij' : i = j₀
      · subst hij'; simp
      · simp [f₀, f₁, hij']
    rw [hfun]
    change (PiTensorProduct.tprod (ZMod 2)) (Function.update f₀ j₀ (f₀ j₀ + f₁ j₀)) = _
    rw [(PiTensorProduct.tprod (ZMod 2)).map_update_add, hf₀_upd, hf₁_upd]
    rfl
  have hcoe_eq : br.branchMap (fun _ : Fin p ↦ rep1DCode L) ⟨w, hw_dom⟩ =
      ⟨hVecPQ0 L S₀.1 b₀ t, hVecPQ0_mem_tpChainGroup S₀ b₀ t⟩ +
        ⟨hVecPQ0 L S₀.1 b₀ (Function.update t j₀ c'), hVecPQ0_mem_tpChainGroup S₀ b₀ _⟩ :=
    Subtype.ext <| by
      rw [BootstrapBranch.coe_branchMap_apply, fractonBranch_poly, map_add, LinearMap.add_apply,
        polyRep_delta, polyRep_delta, hmi₀, hmj₀, zero_add, Submodule.coe_add]
  rw [qbpPQ0Code_def, zStabilizerCode_fractonQBPComplex_eq_map, ← tpChainGroupEquiv_def,
    Submodule.mem_map]
  exact ⟨br.branchMap (fun _ : Fin p ↦ rep1DCode L) ⟨w, hw_dom⟩, hmem_im,
    by rw [hcoe_eq]; exact (tpChainGroupEquiv _ _ q).map_add _ _⟩

/-- **Exact `X`-distance in `ℕ∞`**: `(qbpPQ0Code p q L).xDistENat = L ^ (p - q)`
(`1 ≤ q < p`). -/
theorem qbpPQ0Code_xDistENat (p q L : ℕ) [NeZero L] (hq : 1 ≤ q) (hqp : q < p) :
    (qbpPQ0Code p q L).xDistENat = (L ^ (p - q) : ℕ) := by
  classical
  refine le_antisymm ?_ ?_
  · calc (qbpPQ0Code p q L).xDistENat
        ≤ (hammingNorm (qbpPQ0DualXMembrane p q L) : ℕ∞) :=
          CSSCode.xDistENat_le_hammingNorm
            (qbpPQ0DualXMembrane_mem_xNormalizerCode p q L hqp)
            (qbpPQ0DualXMembrane_notMem_xStabilizerCode p q L hq hqp)
      _ = (L ^ (p - q) : ℕ) := by rw [hammingNorm_qbpPQ0DualXMembrane p q L hqp]
  · rw [CSSCode.le_xDistENat_iff]
    intro x hx_norm hx_nStab
    rw [Nat.cast_le]
    have hx_nDual : x ∉ Submodule.euclideanDual (qbpPQ0Code p q L).zNormalizerCode := by
      rwa [CSSCode.zNormalizerCode_eq_euclideanDual_xStabilizerCode,
        Submodule.euclideanDual_euclideanDual]
    rw [Submodule.mem_euclideanDual'] at hx_nDual; push Not at hx_nDual
    obtain ⟨z, hz_norm, hxz⟩ := hx_nDual
    rw [zNormalizerCode_qbpPQ0Code_eq_zStabilizer_sup_hRep p q L (fun _ ↦ 0) hq,
      Submodule.mem_sup] at hz_norm
    obtain ⟨s, hs, h, hh, rfl⟩ := hz_norm
    have hxs : x ⬝ᵥ s = 0 := by
      rw [CSSCode.xNormalizerCode_eq_euclideanDual_zStabilizerCode, Submodule.mem_euclideanDual]
        at hx_norm
      rw [dotProduct_comm]; exact hx_norm s hs
    have hxh : x ⬝ᵥ h ≠ 0 := by
      rw [dotProduct_add, hxs, zero_add] at hxz; exact hxz
    rw [hRepQSubspace_def, Submodule.mem_map] at hh
    obtain ⟨h₀, hh₀, rfl⟩ := hh
    rw [hRepQGlobal_def, Submodule.mem_span_range_iff_exists_fun] at hh₀
    obtain ⟨c, rfl⟩ := hh₀
    have hex_sb : ∃ Sb : {Sb : {S : Finset (Fin p) // S.card = q} × (Fin p → Fin L) //
        (∀ j ∉ Sb.1.1, Sb.2 j = 0) ∧ ∃ i ∈ Sb.1.1, Sb.2 i = 0},
        x ⬝ᵥ tpChainGroupEquiv _ _ q (adaptedQBasis p q L (fun _ ↦ 0) Sb.1) ≠ 0 := by
      by_contra hno; push Not at hno
      apply hxh
      rw [map_sum, dotProduct_sum]
      refine Finset.sum_eq_zero fun Sb _ ↦ ?_
      rw [map_smul, dotProduct_comm, smul_dotProduct, smul_eq_mul, dotProduct_comm]
      exact mul_eq_zero_of_right (c Sb) (hno Sb)
    obtain ⟨⟨⟨S₀, b₀⟩, hfix, i₀, hi₀, hb₀⟩, hdot0⟩ := hex_sb
    let e := tpChainGroupEquiv (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) q
    have h0_eq : hVecPQ0 L S₀.1 b₀ 0 =
        (adaptedQBasis p q L (fun _ ↦ 0) (S₀, b₀) : GlobalSpace _ _) := by
      rw [coe_adaptedQBasis_apply, adaptedGlobalBasis_apply, hVecPQ0]
      refine congrArg (PiTensorProduct.tprod (ZMod 2)) (funext fun i ↦ ?_)
      by_cases hi : i ∈ S₀.1
      · simp [hi]
      · rw [ite_eq_right hi, ite_eq_right hi, adaptedLocalBasis_inr, hfix i hi,
          rep1DCheckBasis_self, Pi.zero_apply]
    have hdot_all : ∀ t : Fin p → Fin L,
        x ⬝ᵥ e ⟨hVecPQ0 L S₀.1 b₀ t, hVecPQ0_mem_tpChainGroup S₀ b₀ t⟩ ≠ 0 := by
      intro t
      have hdiff_stab :
          e ⟨hVecPQ0 L S₀.1 b₀ t, hVecPQ0_mem_tpChainGroup S₀ b₀ t⟩ +
            e ⟨hVecPQ0 L S₀.1 b₀ 0, hVecPQ0_mem_tpChainGroup S₀ b₀ 0⟩ ∈
          (qbpPQ0Code p q L).zStabilizerCode := by
        let suppT : Finset (Fin p) := S₀.1ᶜ.filter fun j ↦ t j ≠ 0
        have hsupp : ∀ J : Finset (Fin p), J ⊆ S₀.1ᶜ → ∀ t' : Fin p → Fin L,
            (∀ j ∈ S₀.1ᶜ, j ∉ J → t' j = 0) →
            e ⟨hVecPQ0 L S₀.1 b₀ t', hVecPQ0_mem_tpChainGroup S₀ b₀ t'⟩ +
              e ⟨hVecPQ0 L S₀.1 b₀ 0, hVecPQ0_mem_tpChainGroup S₀ b₀ 0⟩ ∈
            (qbpPQ0Code p q L).zStabilizerCode := by
          intro J
          induction J using Finset.induction_on with
          | empty =>
            intro _ t' ht'
            have heqv : hVecPQ0 L S₀.1 b₀ t' = hVecPQ0 L S₀.1 b₀ 0 := by
              refine congrArg (PiTensorProduct.tprod (ZMod 2)) (funext fun i ↦ ?_)
              by_cases hi : i ∈ S₀.1
              · simp [hi]
              · simp [hi, ht' i (Finset.mem_compl.mpr hi) (Finset.notMem_empty i)]
            have hchain : (⟨hVecPQ0 L S₀.1 b₀ t', hVecPQ0_mem_tpChainGroup S₀ b₀ t'⟩ :
                tpChainGroup _ _ q) = ⟨hVecPQ0 L S₀.1 b₀ 0, hVecPQ0_mem_tpChainGroup S₀ b₀ 0⟩ :=
              Subtype.ext heqv
            rw [hchain, ← two_smul (ZMod 2), show (2 : ZMod 2) = 0 by decide, zero_smul]
            exact Submodule.zero_mem _
          | @insert j J hj ih =>
            intro hsub t' ht'
            have hjc : j ∉ S₀.1 := Finset.mem_compl.mp (hsub (Finset.mem_insert_self j J))
            have hstep := hVecPQ0_add_update_mem_zStabilizer S₀ b₀ t' hi₀ hb₀ hjc 0
            have hih := ih (fun k hk ↦ hsub (Finset.mem_insert_of_mem hk))
              (Function.update t' j 0) fun k hkS hkJ ↦ by
                by_cases hkj : k = j
                · subst hkj; simp
                · rw [Function.update_of_ne hkj]
                  exact ht' k hkS fun hm ↦ (Finset.mem_insert.mp hm).elim hkj hkJ
            have hadd := Submodule.add_mem _ hstep hih
            have hcancel : (e ⟨hVecPQ0 L S₀.1 b₀ (Function.update t' j 0),
                  hVecPQ0_mem_tpChainGroup S₀ b₀ _⟩ +
                e ⟨hVecPQ0 L S₀.1 b₀ (Function.update t' j 0),
                  hVecPQ0_mem_tpChainGroup S₀ b₀ _⟩) = 0 := by
              rw [← two_smul (ZMod 2), show (2 : ZMod 2) = 0 by decide, zero_smul]
            have hsum_eq : e ⟨hVecPQ0 L S₀.1 b₀ t', hVecPQ0_mem_tpChainGroup S₀ b₀ t'⟩ +
                  e ⟨hVecPQ0 L S₀.1 b₀ 0, hVecPQ0_mem_tpChainGroup S₀ b₀ 0⟩ =
                (e ⟨hVecPQ0 L S₀.1 b₀ t', hVecPQ0_mem_tpChainGroup S₀ b₀ t'⟩ +
                    e ⟨hVecPQ0 L S₀.1 b₀ (Function.update t' j 0),
                      hVecPQ0_mem_tpChainGroup S₀ b₀ _⟩) +
                  (e ⟨hVecPQ0 L S₀.1 b₀ (Function.update t' j 0),
                      hVecPQ0_mem_tpChainGroup S₀ b₀ _⟩ +
                    e ⟨hVecPQ0 L S₀.1 b₀ 0, hVecPQ0_mem_tpChainGroup S₀ b₀ 0⟩) := by
              rw [add_assoc, ← add_assoc (e ⟨hVecPQ0 L S₀.1 b₀ (Function.update t' j 0), _⟩),
                hcancel, zero_add]
            exact hsum_eq ▸ hadd
        exact hsupp (S₀.1ᶜ) Subset.rfl t fun j hj1 hj2 ↦ absurd hj1 hj2
      have hxs_diff : x ⬝ᵥ (e ⟨hVecPQ0 L S₀.1 b₀ t, hVecPQ0_mem_tpChainGroup S₀ b₀ t⟩ +
          e ⟨hVecPQ0 L S₀.1 b₀ 0, hVecPQ0_mem_tpChainGroup S₀ b₀ 0⟩) = 0 := by
        rw [CSSCode.xNormalizerCode_eq_euclideanDual_zStabilizerCode, Submodule.mem_euclideanDual]
          at hx_norm
        rw [dotProduct_comm]; exact hx_norm _ hdiff_stab
      rw [dotProduct_add, add_eq_zero_iff_eq_neg] at hxs_diff
      have hbase_eq : e ⟨hVecPQ0 L S₀.1 b₀ 0, hVecPQ0_mem_tpChainGroup S₀ b₀ 0⟩ =
          e (adaptedQBasis p q L (fun _ ↦ 0) (S₀, b₀)) := congrArg e (Subtype.ext h0_eq)
      rw [hxs_diff, hbase_eq]
      simpa using hdot0
    have hex_q : ∀ t : ↑(S₀.1ᶜ) → Fin L, ∃ q' : {q' // q' ∈ CSSCode.support x},
        ∀ j : ↑(S₀.1ᶜ), q'.1.1 j.1 = .inr (t j) := by
      intro t
      let tFull : Fin p → Fin L := fun i ↦
        if hi : i ∈ S₀.1 then 0 else t ⟨i, Finset.mem_compl.mpr hi⟩
      have hne := hdot_all tFull
      rw [dotProduct] at hne
      obtain ⟨q', _, hq'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      rw [mul_ne_zero_iff] at hq'
      refine ⟨⟨q', CSSCode.mem_support_iff.mpr hq'.1⟩, fun ⟨j, hj⟩ ↦ ?_⟩
      by_contra hne_j
      have hzero : e ⟨hVecPQ0 L S₀.1 b₀ tFull, hVecPQ0_mem_tpChainGroup S₀ b₀ tFull⟩ q' = 0 := by
        rw [tpChainGroupEquiv_apply]
        dsimp only [hVecPQ0]
        rw [globalBasis_repr_tprod]
        refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        have hj' : j ∉ S₀.1 := Finset.mem_compl.mp hj
        simp only [ite_eq_right hj', localSpaceBasis_repr_apply, tFull, dite_eq_right hj']
        cases hqj : q'.1 j with
        | inl _ => simp
        | inr c =>
          simp only [Sum.elim_inr, Pi.single_apply]
          exact ite_eq_right_iff.mpr fun hc ↦ absurd (hqj ▸ hc ▸ rfl) hne_j
      exact hq'.2 hzero
    choose f hf using hex_q
    have hinj : Function.Injective f := fun t₁ t₂ he ↦ funext fun j ↦ by
      have h1 := hf t₁ j
      have h2 := hf t₂ j
      rw [he] at h1
      exact Sum.inr.inj (h1.symm.trans h2)
    calc L ^ (p - q) = Fintype.card (↑(S₀.1ᶜ) → Fin L) := by
          rw [Fintype.card_fun, Fintype.card_coe, Finset.card_compl, Fintype.card_fin, S₀.2,
            Fintype.card_fin]
      _ ≤ Fintype.card {q' // q' ∈ CSSCode.support x} := Fintype.card_le_of_injective f hinj
      _ = (CSSCode.support x).card := Fintype.card_coe _
      _ = hammingNorm x := CSSCode.card_support_eq_hammingNorm x

/-- **Exact `Z`-distance**: `(qbpPQ0Code p q L).zDist = L` (`1 ≤ q < p`, `[NeZero L]`). -/
theorem qbpPQ0Code_zDist (p q L : ℕ) [NeZero L] (hq : 1 ≤ q) (hqp : q < p) :
    (qbpPQ0Code p q L).zDist = L := by
  rw [CSSCode.zDist_def, qbpPQ0Code_zDistENat p q L hq hqp, ENat.toNat_natCast]

/-- **Exact `X`-distance**: `(qbpPQ0Code p q L).xDist = L ^ (p - q)` (`1 ≤ q < p`). -/
theorem qbpPQ0Code_xDist (p q L : ℕ) [NeZero L] (hq : 1 ≤ q) (hqp : q < p) :
    (qbpPQ0Code p q L).xDist = L ^ (p - q) := by
  rw [CSSCode.xDist_def, qbpPQ0Code_xDistENat p q L hq hqp, ENat.toNat_natCast]

/-- **Exact CSS distance**: `(qbpPQ0Code p q L).dist = L` (`1 ≤ q < p`, `[NeZero L]`). -/
theorem qbpPQ0Code_dist (p q L : ℕ) [NeZero L] (hq : 1 ≤ q) (hqp : q < p) :
    (qbpPQ0Code p q L).dist = L := by
  rw [CSSCode.dist_def, qbpPQ0Code_xDist p q L hq hqp, qbpPQ0Code_zDist p q L hq hqp]
  have hle : L ≤ L ^ (p - q) := by
    calc L = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ (p - q) := Nat.pow_le_pow_right NeZero.one_le (by omega)
  exact min_eq_right hle

/-- **Exact distances of dual `[p - q - 1, p - q, p - q + 1, p]` TD code** (`1 ≤ q < p`):
`zDist = L`, `xDist = L ^ (p - q)`, and `dist = L` (`QBP20260129.tex:265`). -/
theorem tdCode_step_one_dist (p q L : ℕ) [NeZero L] (hq : 1 ≤ q) (hqp : q < p) :
    (tdCode p L (p - q - 1) (p - q) (p - q + 1)).zDist = L ∧
      (tdCode p L (p - q - 1) (p - q) (p - q + 1)).xDist = L ^ (p - q) ∧
      (tdCode p L (p - q - 1) (p - q) (p - q + 1)).dist = L := by
  have h := tdCode_dist_eq_qbpPQ0Code p q L _ _ _ hq hqp rfl rfl rfl
  exact ⟨h.1.trans (qbpPQ0Code_zDist p q L hq hqp),
    h.2.1.trans (qbpPQ0Code_xDist p q L hq hqp),
    h.2.2.trans (qbpPQ0Code_dist p q L hq hqp)⟩

end GeneralPQ0Distances

/-! ### 2. `[D - 2, D - 1, D, D]` Toric TD Family and Fig. 4 Specializations -/

section ToricTDAndSpecializations

/-- Commutativity of `[D - 2, D - 1, D, D]` toric TD code (`2 ≤ D`, `[NeZero L]`). -/
theorem toricTD_commutes (D L : ℕ) [NeZero L] (hD : 2 ≤ D) :
    (tdCode D L (D - 2) (D - 1) D).Commutes := by
  have h := tdCode_commutes_of_step_one D L (D - 2)
  rwa [show D - 2 + 1 = D - 1 by omega, show D - 2 + 2 = D by omega] at h

/-- Physical qubit count of `[D - 2, D - 1, D, D]` toric TD code (`2 ≤ D`): `D * L ^ D`. -/
theorem toricTD_card_qubits (D L : ℕ) (hD : 2 ≤ D) :
    Fintype.card (TDCellIdx D L (D - 1)) = D * L ^ D := by
  rw [tdCode_card_qubits D L (D - 2) (D - 1) D, ← Nat.choose_symm (by omega : D - 1 ≤ D),
    show D - (D - 1) = 1 by omega, Nat.choose_one_right]

/-- `X`-check weight of `[D - 2, D - 1, D, D]` toric TD code (`2 ≤ D`, `2 ≤ L`): `2 * D`. -/
theorem toricTD_xCheckWeight (D L : ℕ) [NeZero L] (hD : 2 ≤ D) (hL : 2 ≤ L)
    (c : Fin D → Fin L) :
    (Finset.univ.filter fun q : TDCellIdx D L (D - 1) ↦
      (tdCode D L (D - 2) (D - 1) D).hX c q ≠ 0).card = 2 * D := by
  rw [tdCode_xCheckWeight D L (D - 2) (D - 1) D hL (by omega) c,
    ← Nat.choose_symm (by omega : D - 1 ≤ D), show D - (D - 1) = 1 by omega,
    Nat.choose_one_right, pow_one, mul_comm]

/-- `Z`-check weight of `[D - 2, D - 1, D, D]` toric TD code (`2 ≤ D`, `2 ≤ L`): `4`. -/
theorem toricTD_zCheckWeight (D L : ℕ) [NeZero L] (hD : 2 ≤ D) (hL : 2 ≤ L)
    (z : TDZCheckIdx D L (D - 2) D) :
    (Finset.univ.filter fun q : TDCellIdx D L (D - 1) ↦
      (tdCode D L (D - 2) (D - 1) D).hZ z q ≠ 0).card = 4 := by
  rw [tdCode_zCheckWeight D L (D - 2) (D - 1) D hL (by omega) (by omega) z,
    show D - (D - 2) = 2 by omega, show D - 1 - (D - 2) = 1 by omega]
  decide

/-- Logical dimension of `[D - 2, D - 1, D, D]` toric TD code (`2 ≤ D`, `[NeZero L]`):
constant `k = D` independent of `L` (`QBP20260129.tex:270, 1253`). -/
theorem toricTD_logicalDim (D L : ℕ) [NeZero L] (hD : 2 ≤ D) :
    (tdCode D L (D - 2) (D - 1) D).logicalDim = D := by
  have h := tdCode_step_one_logicalDim D 1 L le_rfl (by omega)
  rw [show D - 1 - 1 = D - 2 by omega, show D - 1 + 1 = D by omega, Nat.choose_one_right,
    pow_one, pow_one] at h
  have hL : 1 ≤ L := NeZero.one_le
  rwa [show L - (L - 1) = 1 by omega, mul_one] at h

/-- `Z`-distance of `[D - 2, D - 1, D, D]` toric TD code (`2 ≤ D`): `L`. -/
theorem toricTD_zDist (D L : ℕ) [NeZero L] (hD : 2 ≤ D) :
    (tdCode D L (D - 2) (D - 1) D).zDist = L := by
  have h := (tdCode_step_one_dist D 1 L le_rfl (by omega)).1
  rwa [show D - 1 - 1 = D - 2 by omega, show D - 1 + 1 = D by omega] at h

/-- `X`-distance of `[D - 2, D - 1, D, D]` toric TD code (`2 ≤ D`): `L ^ (D - 1)`. -/
theorem toricTD_xDist (D L : ℕ) [NeZero L] (hD : 2 ≤ D) :
    (tdCode D L (D - 2) (D - 1) D).xDist = L ^ (D - 1) := by
  have h := (tdCode_step_one_dist D 1 L le_rfl (by omega)).2.1
  rwa [show D - 1 - 1 = D - 2 by omega, show D - 1 + 1 = D by omega] at h

/-- CSS distance of `[D - 2, D - 1, D, D]` toric TD code (`2 ≤ D`): `L`. -/
theorem toricTD_dist (D L : ℕ) [NeZero L] (hD : 2 ≤ D) :
    (tdCode D L (D - 2) (D - 1) D).dist = L := by
  have h := (tdCode_step_one_dist D 1 L le_rfl (by omega)).2.2
  rwa [show D - 1 - 1 = D - 2 by omega, show D - 1 + 1 = D by omega] at h

/-- `[0, 1, 2, 2]` 2D toric code parameters: `[[2 * L ^ 2, 2, L]]`
(`QBP20260129.tex:250, 269`, Fig. 4). -/
theorem td0122_params (L : ℕ) [NeZero L] :
    (tdCode 2 L 0 1 2).Commutes ∧
      Fintype.card (TDCellIdx 2 L 1) = 2 * L ^ 2 ∧
      (tdCode 2 L 0 1 2).logicalDim = 2 ∧
      (tdCode 2 L 0 1 2).dist = L :=
  ⟨toricTD_commutes 2 L (by decide), toricTD_card_qubits 2 L (by decide),
    toricTD_logicalDim 2 L (by decide), toricTD_dist 2 L (by decide)⟩

/-- `[1, 2, 3, 3]` 3D toric code parameters: `[[3 * L ^ 3, 3, L]]` with `xDist = L ^ 2`
(`QBP20260129.tex:250, 269`, Fig. 4). -/
theorem td1233_params (L : ℕ) [NeZero L] :
    (tdCode 3 L 1 2 3).Commutes ∧
      Fintype.card (TDCellIdx 3 L 2) = 3 * L ^ 3 ∧
      (tdCode 3 L 1 2 3).logicalDim = 3 ∧
      (tdCode 3 L 1 2 3).zDist = L ∧
      (tdCode 3 L 1 2 3).xDist = L ^ 2 ∧
      (tdCode 3 L 1 2 3).dist = L :=
  ⟨toricTD_commutes 3 L (by decide), toricTD_card_qubits 3 L (by decide),
    toricTD_logicalDim 3 L (by decide), toricTD_zDist 3 L (by decide),
    toricTD_xDist 3 L (by decide), toricTD_dist 3 L (by decide)⟩

/-- `[2, 3, 4, 4]` 4D point-membrane toric code parameters: `[[4 * L ^ 4, 4, L]]` with
`xDist = L ^ 3` (`QBP20260129.tex:269-270`, Fig. 4). -/
theorem td2344_params (L : ℕ) [NeZero L] :
    (tdCode 4 L 2 3 4).Commutes ∧
      Fintype.card (TDCellIdx 4 L 3) = 4 * L ^ 4 ∧
      (tdCode 4 L 2 3 4).logicalDim = 4 ∧
      (tdCode 4 L 2 3 4).zDist = L ∧
      (tdCode 4 L 2 3 4).xDist = L ^ 3 ∧
      (tdCode 4 L 2 3 4).dist = L :=
  ⟨toricTD_commutes 4 L (by decide), toricTD_card_qubits 4 L (by decide),
    toricTD_logicalDim 4 L (by decide), toricTD_zDist 4 L (by decide),
    toricTD_xDist 4 L (by decide), toricTD_dist 4 L (by decide)⟩

/-- `[1, 2, 3, 4]` 4D TD code parameters (`(4, 2, 0)` QBP dual):
`[[6 * L ^ 4, 6 * (L ^ 2 - (L - 1) ^ 2) = 12 * L - 6, L]]` with `xDist = L ^ 2`
(`QBP20260129.tex:269`, Fig. 4). -/
theorem td1234_params (L : ℕ) [NeZero L] :
    (tdCode 4 L 1 2 3).Commutes ∧
      Fintype.card (TDCellIdx 4 L 2) = 6 * L ^ 4 ∧
      (tdCode 4 L 1 2 3).logicalDim = 6 * (L ^ 2 - (L - 1) ^ 2) ∧
      (tdCode 4 L 1 2 3).logicalDim = 12 * L - 6 ∧
      (tdCode 4 L 1 2 3).zDist = L ∧
      (tdCode 4 L 1 2 3).xDist = L ^ 2 ∧
      (tdCode 4 L 1 2 3).dist = L := by
  have hdim : (tdCode 4 L 1 2 3).logicalDim = 6 * (L ^ 2 - (L - 1) ^ 2) := by
    simpa [show Nat.choose 4 2 = 6 by decide] using
      tdCode_step_one_logicalDim 4 2 L (by decide) (by decide)
  have hlin : 6 * (L ^ 2 - (L - 1) ^ 2) = 12 * L - 6 := by
    have hL : 1 ≤ L := NeZero.one_le
    have h1 : (L - 1) ^ 2 ≤ L ^ 2 := Nat.pow_le_pow_left (Nat.sub_le L 1) 2
    have h2 : 6 ≤ 12 * L := by omega
    zify [hL, h1, h2]; ring
  have hd := tdCode_step_one_dist 4 2 L (by decide) (by decide)
  refine ⟨tdCode_dual_commutes 4 2 L 1 2 3 (by decide) (by decide) rfl rfl rfl, ?_,
    hdim, hdim.trans hlin, hd.1, hd.2.1, hd.2.2⟩
  rw [tdCode_card_qubits 4 L 1 2 3, show Nat.choose 4 2 = 6 by decide]

end ToricTDAndSpecializations

end Papers.arxiv_2601_22363

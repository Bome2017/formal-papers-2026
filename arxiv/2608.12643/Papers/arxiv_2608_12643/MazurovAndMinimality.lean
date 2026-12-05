module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruslan Skuratovskii, "On minimal involutive
   generic sets of Extended Special Linear group $ESL_n(\mathbb{F}_p)$", arXiv:2608.12643,
   https://arxiv.org/abs/2608.12643. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_12643/README.md.
-/

public import PaperLib.GroupTheory.SpecificGroups.InvolutionPairClosure
public import Papers.arxiv_2608_12643.Defs
public import Papers.arxiv_2608_12643.DimFiveGeneration
public import Papers.arxiv_2608_12643.SmallDimGeneration
public import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Perfect
public import TauCeti.LinearAlgebra.Projectivization.PSL.Simple

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.IsPerfect
import Mathlib.GroupTheory.Solvable
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Papers.arxiv_2608_12643.CenterAndQuotients

/-!
# Involutive Minimality Lower Bounds and Dimension-Five Mazurov / SGGI Triples

Formalizes the involutive generating-set lower bounds and dimension-five Mazurov $(2 \times 2, 2)$
and SGGI triples of Ruslan Skuratovskii, *"On minimal involutive generic sets of Extended Special
Linear group $ESL_n(\mathbb{F}_p)$"* (`arXiv:2608.12643`), inside
`namespace Papers.arxiv_2608_12643` under standard Lean axioms.

## Main declarations

* Non-involutive 2-generation counterexamples: `closure_mapESL_M6_t12_eq_top`,
  `exists_pair_closure_esl_fin3_zmod_eq_top`, `exists_pair_closure_esl_fin5_zmod_eq_top`.
* Finite-field involutive lower bounds: `not_isSolvable_esl_fin2_zmod`, `card_eslTwoZModThree`,
  `pow_eight_or_six_or_four_eq_one_eslTwoZModThree`, `orderOf_le_eight_eslTwoZModThree`,
  `orderOf_ne_twentyfour_eslTwoZModThree`, `not_closure_pair_sq_eq_one_esl_zmod`,
  `not_exists_pair_involutions_esl_zmod`.
* Projective lower bounds: `not_isSolvable_psl_zmod`, `not_isSolvable_pesl_zmod`,
  `card_center_eslTwoZModThree`, `card_peslTwoZModThree`,
  `pow_four_or_three_eq_one_peslTwoZModThree`, `orderOf_le_four_peslTwoZModThree`,
  `not_closure_pair_sq_eq_one_pesl_zmod`, `not_exists_pair_involutions_pesl_zmod`.
* Integer-ring lower bounds: `not_closure_triple_sq_eq_one_commute_eslTwoZModThree`,
  `not_closure_triple_sq_eq_one_commute_esl_int`, `not_exists_triple_involutions_commute_esl_int`,
  `not_closure_pair_sq_eq_one_esl_int`, `not_exists_pair_involutions_esl_int`,
  `not_exists_pair_involutions_esl_int_of_two_lt`.
* Dimension-five Mazurov / SGGI triples and counterexamples: `I43_5`, `I54_5`, `I23_43`,
  `I23_printed_L1624`, `I23_54`, `G_I23_54`, `I12_54`, `D0_4`, `FL_4`, `I12_43_4`,
  `closure_D0_FL_I23_43_zmod_two_ne_top`, `closure_D0_FL_I23_43_int_ne_top`,
  `isMazurovTriple_D0_FL_I23_43_zmod`, `closure_FL_D0_I23_54_zmod_three_ne_top`,
  `closure_FL_D0_I23_54_int_ne_top`, `isMazurovTriple_FL_D0_I23_54_zmod`,
  `isMazurovTriple_D0_FL_I12_54_int`, `isSGGIGroup_esl_fin5_int`,
  `isMazurovTriple_D0_FL_I12_54_zmod`, `isSGGIGroup_esl_fin5_zmod`,
  `isMazurovTriple_pesl_fin5_zmod`, `isSGGIGroup_pesl_fin5_zmod`,
  `closure_D0_FL_I12_43_fin4_zmod_three_ne_top`, `closure_D0_FL_I12_43_fin4_int_ne_top`.

## Source correspondence (`ESLUMArxivA4fromAnat.tex`)

* Lines 1158–1175 (Theorem `\label{minimal3gen}`, non-involutive omission):
  `closure_mapESL_M6_t12_eq_top`, `exists_pair_closure_esl_fin3_zmod_eq_top`.
* Lines 1439–1472 (Theorems `\label{minimal3gen}` for `ESL_n(𝔽_p)` and `PESL_n(𝔽_p)`):
  `not_closure_pair_sq_eq_one_esl_zmod`, `not_exists_pair_involutions_esl_zmod`,
  `not_closure_pair_sq_eq_one_pesl_zmod`, `not_exists_pair_involutions_pesl_zmod`,
  `card_eslTwoZModThree`, `card_peslTwoZModThree`, `isMazurovTriple_pesl_fin5_zmod`.
* Lines 1614–1718 (Theorem `\label{Maztriple}`, Remark on `I_{23,54}`, Corollary):
  `I43_5`, `I54_5`, `I23_43`, `I23_54`, counterexamples mod 2 / mod 3 / over `ℤ`, and sharp
  repairs for `p ≠ 2` and `p ≠ 3`.
* Lines 1709–1710, 1778–1786, 1812 (Remarks on `I_{12,54}` & `sggi`):
  `I12_54`, `isMazurovTriple_D0_FL_I12_54_int`, `isSGGIGroup_esl_fin5_int`,
  `isMazurovTriple_D0_FL_I12_54_zmod`, `isSGGIGroup_esl_fin5_zmod`, and `n = 4` counterexample.
* Lines 2011–2070 (Proposition `\label{Growth}` & Corollary `\label{minimal3}`):
  `not_closure_triple_sq_eq_one_commute_esl_int`, `not_closure_pair_sq_eq_one_esl_int`.

## Formalization Notes

* Line 1158 omits "involutive"; `{M_6, t_{12}}` generates `ESL_3(𝔽_p)` with 2 generators.
* Line 1624 prints `-1` in entry `(5,5)` of `I_{23}` instead of `1`.
* Lines 1657–1696, 1713–1718: `{D_0, F_L, I_{23,43}}` fixes covector `(1,1,1,1,1)` mod 2 (so
  fails over `𝔽_2` and `ℤ`, and L1658 prints `ESL_3[ℤ]`); sharp repair holds for all `p ≠ 2`.
* Lines 1698–1706: `{F_L, D_0, I_{23,54}}` preserves `G_I23_54` mod 3 (so fails over `𝔽_3` and
  `ℤ`); sharp repair holds for all `p ≠ 3`.
* Line 1779 prints `ESL_n(𝔽_p)` instead of `ESL_5(𝔽_p)`; the `n = 4` analog fails mod 3, while
  `{D_0, F_L, I_{12,54}}` works unconditionally over `ℤ` and every `𝔽_p`. See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2608_12643

open Matrix

/-! ### 1. Private Helpers for Generation, Solvability, and Involutions -/

section Helpers

variable {n : Type*} [DecidableEq n] [Fintype n] {R S : Type*} [CommRing R] [CommRing S]

private theorem slToESL_transvection {i j : n} (hij : i ≠ j) (c : R) :
    slToESL (SpecialLinearGroup.transvection hij c) = eslTransvection hij c :=
  esl_ext (by simp [SpecialLinearGroup.transvection_coe, Matrix.transvection])

private theorem eslTransvection_pow {i j : n} (hij : i ≠ j) (c : R) (k : ℕ) :
    (eslTransvection hij c) ^ k = eslTransvection hij (k • c) := by
  rw [← slToESL_transvection, ← map_pow, SpecialLinearGroup.transvection_pow,
    slToESL_transvection]

private theorem eslTransvection_zpow {i j : n} (hij : i ≠ j) (c : R) (k : ℤ) :
    (eslTransvection hij c) ^ k = eslTransvection hij (k • c) := by
  rw [← slToESL_transvection, ← map_zpow, SpecialLinearGroup.transvection_zpow,
    slToESL_transvection]

private theorem eslTransvection_commutator {i j l : n} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (c d : R) :
    eslTransvection hij c * eslTransvection hjl d *
      (eslTransvection hij c)⁻¹ * (eslTransvection hjl d)⁻¹ = eslTransvection hil (c * d) := by
  rw [← slToESL_transvection hij, ← slToESL_transvection hjl, ← slToESL_transvection hil,
    ← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul]
  congr 1
  simpa only [commutatorElement_def] using
    SpecialLinearGroup.commutatorElement_transvection hij hjl hil c d

private theorem mapESL_eslTransvection (f : R →+* S) {i j : n} (hij : i ≠ j) (c : R) :
    mapESL f (eslTransvection hij c) = eslTransvection hij (f c) := by
  rw [← slToESL_transvection, mapESL_slToESL, SpecialLinearGroup.map_transvection,
    slToESL_transvection]

private theorem esl_eq_of_mulVec_single {g h : ESL n R}
    (hvec : ∀ j : n, eslVal g *ᵥ Pi.single j 1 = eslVal h *ᵥ Pi.single j 1) : g = h := by
  apply esl_ext; ext i j; simpa [Matrix.mulVec_single] using congrFun (hvec j) i

private theorem eslTransvection_mulVec_single {a b : n} (hab : a ≠ b) (c : R) (j : n) :
    eslVal (eslTransvection hab c) *ᵥ Pi.single j (1 : R) =
      if j = b then Pi.single b 1 + c • Pi.single a 1 else Pi.single j 1 := by
  ext i
  rw [eslVal_eslTransvection, Matrix.transvection, Matrix.add_mulVec, Matrix.one_mulVec,
    Pi.add_apply, Matrix.mulVec, dotProduct, Finset.sum_eq_single j]
  · simp only [Pi.single_eq_same, mul_one, Matrix.single_apply]
    by_cases hjb : j = b
    · subst hjb; by_cases hia : i = a <;> simp [hia, Ne.symm]
    · simp [hjb, Ne.symm hjb]
  · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

private def IsPermMat (P : ESL n R) (σ : Equiv.Perm n) : Prop :=
  ∀ j : n, eslVal P *ᵥ Pi.single j 1 = Pi.single (σ j) 1

private theorem isPermMat_inv_mulVec {P : ESL n R} {σ : Equiv.Perm n}
    (hP : IsPermMat P σ) (j : n) : eslVal P⁻¹ *ᵥ Pi.single (σ j) 1 = Pi.single j 1 := by
  have h1 := congrArg (fun v ↦ eslVal P⁻¹ *ᵥ v) (hP j)
  rw [Matrix.mulVec_mulVec, ← eslVal_mul, inv_mul_cancel, eslVal_one, Matrix.one_mulVec] at h1
  exact h1.symm

private theorem conj_eslTransvection_of_isPermMat {P : ESL n R} {σ : Equiv.Perm n}
    (hP : IsPermMat P σ) {a b : n} (hab : a ≠ b) (c : R) :
    P * eslTransvection hab c * P⁻¹ = eslTransvection (σ.injective.ne hab) c := by
  apply esl_eq_of_mulVec_single; intro k; obtain ⟨j, rfl⟩ := σ.surjective k
  rw [eslVal_mul, eslVal_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    isPermMat_inv_mulVec hP j, eslTransvection_mulVec_single, eslTransvection_mulVec_single]
  by_cases hjb : j = b
  · subst hjb
    simp only [↓reduceIte, Matrix.mulVec_add, Matrix.mulVec_smul]
    rw [hP j, hP a]
  · simp only [hjb, σ.injective.ne hjb, ↓reduceIte]
    exact hP j

private theorem isPermMat_mapESL (f : R →+* S) {P : ESL n R} {σ : Equiv.Perm n}
    (hP : IsPermMat P σ) : IsPermMat (mapESL f P) σ := fun j ↦ funext fun i ↦ by
  have hij := congrArg f (congrFun (hP j) i)
  by_cases h : i = σ j <;>
    (simp [Matrix.mulVec_single, h] at hij;
      simpa [eslVal_mapESL, Matrix.mulVec_single, h] using hij)

private theorem all_unit_transvections_of_perm_and_step {H : Subgroup (ESL n R)}
    {P : ESL n R} {σ : Equiv.Perm n} (hPmem : P ∈ H) (hP : IsPermMat P σ)
    (htrans : ∀ x y : n, ∃ k : ℕ, σ^[k] x = y) {a : n} (ha : a ≠ σ a)
    (ht : eslTransvection ha 1 ∈ H) : ∀ {u v : n} (huv : u ≠ v), eslTransvection huv 1 ∈ H := by
  have hstep : ∀ {u v : n} (huv : u ≠ v), eslTransvection huv 1 ∈ H →
      eslTransvection (σ.injective.ne huv) 1 ∈ H := fun huv hmem ↦ by
    have hconj := H.mul_mem (H.mul_mem hPmem hmem) (H.inv_mem hPmem)
    rwa [conj_eslTransvection_of_isPermMat hP huv 1] at hconj
  have hiter : ∀ (k : ℕ) {u v : n} (huv : u ≠ v), eslTransvection huv 1 ∈ H →
      eslTransvection ((σ.injective.iterate k).ne huv) 1 ∈ H := fun k ↦ by
    induction k with
    | zero => intro _ _ _ h; exact h
    | succ k ih =>
      intro _ _ huv h; simpa [Function.iterate_succ_apply'] using hstep _ (ih huv h)
  have hall_one : ∀ (x : n) (hx : x ≠ σ x), eslTransvection hx 1 ∈ H := fun x hx ↦ by
    obtain ⟨k, hk⟩ := htrans a x
    have hsk : σ^[k] (σ a) = σ x := by
      rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hk]
    rw [show eslTransvection hx (1 : R) = eslTransvection ((σ.injective.iterate k).ne ha) 1 from
      esl_ext (by simp only [eslVal_eslTransvection, hk, hsk])]
    exact hiter k ha ht
  have hnofix : ∀ x : n, x ≠ σ x := fun x hfix ↦ by
    obtain ⟨k, hk⟩ := htrans a x
    exact ha ((σ.injective.iterate k) (by
      rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hk, ← hfix])).symm
  have hall_k : ∀ (k : ℕ) (x : n) (hx : x ≠ σ^[k] x), eslTransvection hx 1 ∈ H := fun k ↦ by
    induction k with
    | zero => exact fun _ hx ↦ (hx rfl).elim
    | succ k ih =>
      intro x hx; by_cases hk : x = σ^[k] x
      · rw [show eslTransvection hx (1 : R) = eslTransvection (hnofix x) 1 from
          esl_ext (by simp only [eslVal_eslTransvection, Function.iterate_succ_apply', ← hk])]
        exact hall_one x (hnofix x)
      · have h1 := ih x hk; have h2 := hall_one (σ^[k] x) (hnofix (σ^[k] x))
        have hcomm := H.mul_mem (H.mul_mem (H.mul_mem h1 h2) (H.inv_mem h1)) (H.inv_mem h2)
        have hne' : x ≠ σ (σ^[k] x) := by simpa [Function.iterate_succ_apply'] using hx
        rw [eslTransvection_commutator hk (hnofix (σ^[k] x)) hne', one_mul] at hcomm
        rwa [show eslTransvection hne' (1 : R) = eslTransvection hx 1 from
          esl_ext (by simp only [eslVal_eslTransvection, Function.iterate_succ_apply'])] at hcomm
  intro u v huv; obtain ⟨k, hk⟩ := htrans u v
  have hxk : u ≠ σ^[k] u := hk.symm ▸ huv
  rw [show eslTransvection huv (1 : R) = eslTransvection hxk 1 from
    esl_ext (by simp only [eslVal_eslTransvection, hk])]
  exact hall_k k u hxk

private theorem slSubgroupESL_le_of_all_transvections {H : Subgroup (ESL n R)}
    (hgen : Subgroup.closure (Set.range (TransvectionStruct.toSpecialLinearGroup :
      TransvectionStruct n R → SpecialLinearGroup n R)) = ⊤)
    (ht : ∀ {u v : n} (huv : u ≠ v) (c : R), eslTransvection huv c ∈ H) :
    slSubgroupESL (n := n) (R := R) ≤ H := by
  intro g hg
  let s : SpecialLinearGroup n R := ⟨eslVal g, mem_slSubgroupESL_iff.mp hg⟩
  rw [esl_ext (eslVal_slToESL s).symm]
  have hle : Subgroup.closure (Set.range (TransvectionStruct.toSpecialLinearGroup :
      TransvectionStruct n R → SpecialLinearGroup n R)) ≤ H.comap slToESL := by
    rw [Subgroup.closure_le]; rintro _ ⟨⟨i, j, hij, c⟩, rfl⟩
    change slToESL (TransvectionStruct.mk i j hij c).toSpecialLinearGroup ∈ H
    rw [TransvectionStruct.toSpecialLinearGroup_mk, slToESL_transvection]; exact ht hij c
  exact hle (hgen.symm ▸ trivial)

private theorem slSubgroupESL_le_of_all_unit_transvections_int {H : Subgroup (ESL n ℤ)}
    (ht : ∀ {u v : n} (huv : u ≠ v), eslTransvection huv 1 ∈ H) :
    slSubgroupESL (n := n) (R := ℤ) ≤ H :=
  slSubgroupESL_le_of_all_transvections
    SpecialLinearGroup.closure_range_toSpecialLinearGroup_eq_top fun hij c ↦ by
      simpa [eslTransvection_zpow] using H.zpow_mem (ht hij) c

private theorem slSubgroupESL_le_of_all_unit_transvections_zmod {p : ℕ} [Fact p.Prime]
    {H : Subgroup (ESL n (ZMod p))}
    (ht : ∀ {u v : n} (huv : u ≠ v), eslTransvection huv 1 ∈ H) :
    slSubgroupESL (n := n) (R := ZMod p) ≤ H :=
  slSubgroupESL_le_of_all_transvections
    SpecialLinearGroup.closure_range_toSpecialLinearGroup_eq_top_of_field fun hij c ↦ by
      simpa [eslTransvection_pow, nsmul_eq_mul, ZMod.natCast_zmod_val] using
        H.pow_mem (ht hij) c.val

private theorem isInvolution_of_offdiag_sq_one {g : ESL n ℤ} {i j : n} (hij : i ≠ j)
    (h0 : eslVal g i j ≠ 0) (hsq : eslVal g * eslVal g = 1) : Group.IsInvolution g :=
  Group.isInvolution_iff.mpr
    ⟨esl_ext (by simpa [sq] using hsq),
     fun h1 ↦ h0 (by simp [h1, Matrix.one_apply_ne hij])⟩

private theorem isInvolution_mapESL_of_offdiag {g : ESL n ℤ} (hg : Group.IsInvolution g)
    {i j : n} (hij : i ≠ j) (h1 : eslVal g i j = 1 ∨ eslVal g i j = -1)
    (p : ℕ) [Fact p.Prime] : Group.IsInvolution (mapESL (Int.castRingHom (ZMod p)) g) := by
  refine Group.isInvolution_iff.mpr
    ⟨by rw [← map_pow, hg.sq_eq_one, map_one], fun hEq ↦ ?_⟩
  have hij0 := congrFun (congrFun (congrArg eslVal hEq) i) j
  simp only [eslVal_mapESL, Matrix.map_apply, eslVal_one, Matrix.one_apply_ne hij] at hij0
  rcases h1 with h | h
  · rw [h, map_one] at hij0; exact one_ne_zero hij0
  · rw [h, map_neg, map_one, neg_eq_zero] at hij0; exact one_ne_zero hij0

private theorem not_isSolvable_of_injective {G H : Type*} [Group G] [Group H]
    (f : H →* G) (hf : Function.Injective f) (hH : ¬ Group.IsSolvable H) :
    ¬ Group.IsSolvable G := fun hG ↦ hH <| by
  obtain ⟨k, hk⟩ := hG.solvable
  have hmap : ∀ j : ℕ, (Subgroup.derivedSeries H j).map f ≤ Subgroup.derivedSeries G j :=
    fun j ↦ by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Subgroup.derivedSeries_succ, Subgroup.derivedSeries_succ, Subgroup.map_commutator]
        exact Subgroup.commutator_mono ih ih
  refine ⟨⟨k, eq_bot_iff.mpr fun x hx ↦ ?_⟩⟩
  have hfx : f x ∈ Subgroup.derivedSeries G k := hmap k ⟨x, hx, rfl⟩
  rw [hk, Subgroup.mem_bot] at hfx
  exact Subgroup.mem_bot.mpr (hf (by simpa using hfx))

private theorem not_isSolvable_of_commutator_eq_top {G : Type*} [Group G] [Nontrivial G]
    (hperf : commutator G = ⊤) : ¬ Group.IsSolvable G := by
  have : Group.IsPerfect G := ⟨hperf⟩
  exact Group.IsPerfect.not_isSolvable G

private theorem natCard_closure_pair_sq_eq_one_le {G : Type*} [Group G] [Finite G]
    {a b : G} (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) :
    Nat.card ↥(Subgroup.closure ({a, b} : Set G)) ≤ 2 * orderOf (a * b) := by
  let k := orderOf (a * b)
  have : NeZero k := ⟨(orderOf_pos (a * b)).ne'⟩
  have ha' : a * a = 1 := (sq a).symm.trans ha
  have hb' : b * b = 1 := (sq b).symm.trans hb
  let φ : DihedralGroup k →* G := TauCeti.dihedralHom ha' hb' (pow_orderOf_eq_one (a * b))
  have hcard : Nat.card ↥φ.range ≤ Nat.card (DihedralGroup k) :=
    Nat.card_le_card_of_surjective φ.rangeRestrict φ.rangeRestrict_surjective
  rw [TauCeti.range_dihedralHom ha' hb' (pow_orderOf_eq_one (a * b)),
    DihedralGroup.nat_card] at hcard
  exact hcard

private noncomputable def peslEquivQuotientCenter :
    PESL n R ≃* ESL n R ⧸ Subgroup.center (ESL n R) :=
  (QuotientGroup.quotientKerEquivOfSurjective (peslMk (n := n) (R := R))
    peslMk_surjective).symm.trans
    (QuotientGroup.quotientMulEquivOfEq (ker_peslMk (n := n) (R := R)))

private theorem not_top_of_covector_line {S : Set (ESL n R)} (w : n → R)
    (hS : ∀ g ∈ S, w ᵥ* eslVal g = w ∨ w ᵥ* eslVal g = -w)
    (t : ESL n R) (ht : w ᵥ* eslVal t ≠ w ∧ w ᵥ* eslVal t ≠ -w) :
    Subgroup.closure S ≠ ⊤ := by
  let stab : Subgroup (ESL n R) :=
    { carrier := {g | w ᵥ* eslVal g = w ∨ w ᵥ* eslVal g = -w}
      one_mem' := Or.inl (by simp)
      mul_mem' := fun {a b} ha hb ↦ by
        change w ᵥ* eslVal (a * b) = w ∨ w ᵥ* eslVal (a * b) = -w
        change w ᵥ* eslVal a = w ∨ w ᵥ* eslVal a = -w at ha
        change w ᵥ* eslVal b = w ∨ w ᵥ* eslVal b = -w at hb
        rw [eslVal_mul, ← Matrix.vecMul_vecMul]
        rcases ha with ha | ha <;> rcases hb with hb | hb
        · exact Or.inl (by rw [ha, hb])
        · exact Or.inr (by rw [ha, hb])
        · exact Or.inr (by rw [ha, Matrix.neg_vecMul, hb])
        · exact Or.inl (by rw [ha, Matrix.neg_vecMul, hb, neg_neg])
      inv_mem' := fun {a} ha ↦ by
        change w ᵥ* eslVal a⁻¹ = w ∨ w ᵥ* eslVal a⁻¹ = -w
        change w ᵥ* eslVal a = w ∨ w ᵥ* eslVal a = -w at ha
        rcases ha with ha | ha
        · left
          have h1 := congrArg (fun v ↦ v ᵥ* eslVal a⁻¹) ha
          rw [Matrix.vecMul_vecMul, ← eslVal_mul, mul_inv_cancel, eslVal_one,
            Matrix.vecMul_one] at h1
          exact h1.symm
        · right
          have h1 := congrArg (fun v ↦ v ᵥ* eslVal a⁻¹) ha
          rw [Matrix.vecMul_vecMul, ← eslVal_mul, mul_inv_cancel, eslVal_one,
            Matrix.vecMul_one, Matrix.neg_vecMul] at h1
          exact neg_eq_iff_eq_neg.mp h1.symm }
  intro htop
  have hle : Subgroup.closure S ≤ stab := by rwa [Subgroup.closure_le]
  have hmem : t ∈ stab := hle (htop.symm ▸ trivial)
  rcases hmem with h1 | h2
  · exact ht.1 h1
  · exact ht.2 h2

end Helpers

/-! ### 2. Minimality Lower Bounds for `ESL_n(𝔽_p)` and `PESL_n(𝔽_p)` -/

section FiniteFieldMinimality

/-- **Erratum counterexample for the non-involutive statement of Theorem `\label{minimal3gen}`**:
for every prime $p$, the mod-$p$ reduction of `{M_6, t_{12}}` generates `ESL (Fin 3) (ZMod p)`
using only $2$ (non-involutive) generators. -/
theorem closure_mapESL_M6_t12_eq_top (p : ℕ) [Fact p.Prime] :
    Subgroup.closure ({mapESL (Int.castRingHom (ZMod p)) M6_3,
      mapESL (Int.castRingHom (ZMod p)) t12_3} : Set (ESL (Fin 3) (ZMod p))) = ⊤ := by
  simpa [Set.image_insert_eq] using
    closure_mapESL_eq_top_of_closure_eq_top (by decide : 1 ≤ 3) p closure_M6_t12_eq_top

/-- For every prime $p$, `ESL (Fin 3) (ZMod p)` admits a $2$-element generating set (showing
that the "involutive" hypothesis in Theorem `\label{minimal3gen}` is essential). -/
theorem exists_pair_closure_esl_fin3_zmod_eq_top (p : ℕ) [Fact p.Prime] :
    ∃ a b : ESL (Fin 3) (ZMod p), Subgroup.closure ({a, b} : Set (ESL (Fin 3) (ZMod p))) = ⊤ :=
  ⟨mapESL (Int.castRingHom (ZMod p)) M6_3, mapESL (Int.castRingHom (ZMod p)) t12_3,
    closure_mapESL_M6_t12_eq_top p⟩

/-- For every prime $p$, `ESL (Fin 5) (ZMod p)` likewise admits a $2$-element non-involutive
generating set via `{M_5, t_{12}}`. -/
theorem exists_pair_closure_esl_fin5_zmod_eq_top (p : ℕ) [Fact p.Prime] :
    ∃ a b : ESL (Fin 5) (ZMod p), Subgroup.closure ({a, b} : Set (ESL (Fin 5) (ZMod p))) = ⊤ :=
  ⟨mapESL (Int.castRingHom (ZMod p)) M5, mapESL (Int.castRingHom (ZMod p)) t12_5, by
    simpa [Set.image_insert_eq] using
      closure_mapESL_eq_top_of_closure_eq_top (by decide : 1 ≤ 5) p closure_M5_t12_eq_top⟩

/-- For every prime $p \ge 5$, `ESL (Fin 2) (ZMod p)` is not solvable (since its subgroup
`SL (Fin 2) (ZMod p)` is perfect and nontrivial). -/
theorem not_isSolvable_esl_fin2_zmod {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) :
    ¬ Group.IsSolvable (ESL (Fin 2) (ZMod p)) := by
  have hperf : commutator (SpecialLinearGroup (Fin 2) (ZMod p)) = ⊤ :=
    SpecialLinearGroup.commutator_eq_top_of_four_le_natCard (by rw [Nat.card_zmod]; omega)
  have : Nontrivial (SpecialLinearGroup (Fin 2) (ZMod p)) :=
    ⟨⟨SpecialLinearGroup.transvection (by decide : (0 : Fin 2) ≠ 1) (1 : ZMod p), 1, fun h ↦ by
      have h01 := congrFun (congrFun (congrArg Subtype.val h) 0) 1
      simp [SpecialLinearGroup.transvection_coe] at h01⟩⟩
  exact not_isSolvable_of_injective slToESL slToESL_injective
    (not_isSolvable_of_commutator_eq_top hperf)

/-- The order of $\mathrm{ESL}_2(\mathbb{F}_3) = \mathrm{GL}_2(\mathbb{F}_3)$ is $48$. -/
theorem card_eslTwoZModThree : Nat.card (ESL (Fin 2) (ZMod 3)) = 48 := by
  let e : ESL (Fin 2) (ZMod 3) ≃ GL (Fin 2) (ZMod 3) :=
    { toFun := Subtype.val
      invFun := fun g ↦ ⟨g, by rw [extendedSpecialLinearGroup_zmod_three_eq_top]; trivial⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Matrix.card_GL_field (n := 2) (𝔽 := ZMod 3)]
  norm_num [ZMod.card, Fin.prod_univ_two]

private theorem mat_fin2_zmod3_pow_eight_six_four :
    ∀ a b c d : ZMod 3, a * d - b * c ≠ 0 →
      let M : Matrix (Fin 2) (Fin 2) (ZMod 3) := Matrix.of ![![a, b], ![c, d]]
      let M2 := M * M
      let M4 := M2 * M2
      M4 * M4 = 1 ∨ M4 * M2 = 1 ∨ M4 = 1 := by
  decide

/-- Every element of $\mathrm{ESL}_2(\mathbb{F}_3)$ satisfies $g^8 = 1$, $g^6 = 1$, or
$g^4 = 1$. -/
theorem pow_eight_or_six_or_four_eq_one_eslTwoZModThree (g : ESL (Fin 2) (ZMod 3)) :
    g ^ 8 = 1 ∨ g ^ 6 = 1 ∨ g ^ 4 = 1 := by
  set M := eslVal g
  have hM : M = Matrix.of ![![M 0 0, M 0 1], ![M 1 0, M 1 1]] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 ≠ 0 := by
    rw [← Matrix.det_fin_two M]
    rcases eslVal_det_eq_one_or_neg_one g with h | h <;> rw [h] <;> decide
  have hpow := mat_fin2_zmod3_pow_eight_six_four (M 0 0) (M 0 1) (M 1 0) (M 1 1) hdet
  rw [← hM] at hpow
  rcases hpow with h | h | h
  · left; apply esl_ext; simpa [eslVal_pow, pow_succ, Matrix.mul_assoc] using h
  · right; left; apply esl_ext; simpa [eslVal_pow, pow_succ, Matrix.mul_assoc] using h
  · right; right; apply esl_ext; simpa [eslVal_pow, pow_succ, Matrix.mul_assoc] using h

/-- Every element of $\mathrm{ESL}_2(\mathbb{F}_3)$ has order at most $8$. -/
theorem orderOf_le_eight_eslTwoZModThree (g : ESL (Fin 2) (ZMod 3)) : orderOf g ≤ 8 := by
  rcases pow_eight_or_six_or_four_eq_one_eslTwoZModThree g with h | h | h
  · exact orderOf_le_of_pow_eq_one (by omega) h
  · exact (orderOf_le_of_pow_eq_one (by omega) h).trans (by omega)
  · exact (orderOf_le_of_pow_eq_one (by omega) h).trans (by omega)

/-- In particular, $\mathrm{ESL}_2(\mathbb{F}_3)$ contains no element of order $24$. -/
theorem orderOf_ne_twentyfour_eslTwoZModThree (g : ESL (Fin 2) (ZMod 3)) : orderOf g ≠ 24 := by
  have := orderOf_le_eight_eslTwoZModThree g; omega

/-- Any subgroup of $\mathrm{ESL}_2(\mathbb{F}_3)$ generated by two elements of order dividing $2$
has cardinality at most $16$. -/
theorem natCard_closure_pair_sq_eq_one_eslTwoZModThree_le {a b : ESL (Fin 2) (ZMod 3)}
    (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) :
    Nat.card ↥(Subgroup.closure ({a, b} : Set (ESL (Fin 2) (ZMod 3)))) ≤ 16 := by
  have h1 := natCard_closure_pair_sq_eq_one_le ha hb
  have h2 := orderOf_le_eight_eslTwoZModThree (a * b)
  omega

/-- **Theorem `\label{minimal3gen}` (involutive lower bound for `ESL_n(𝔽_p)`)**: for every
$m \ge 2$ and prime $p$ with $(m, p) \ne (2, 2)$, no two elements $a, b$ satisfying
$a^2 = b^2 = 1$ generate `ESL (Fin m) (ZMod p)`. -/
theorem not_closure_pair_sq_eq_one_esl_zmod {m : ℕ} (hm : 2 ≤ m) {p : ℕ} [Fact p.Prime]
    (hmp : (m, p) ≠ (2, 2)) {a b : ESL (Fin m) (ZMod p)} (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) :
    Subgroup.closure ({a, b} : Set (ESL (Fin m) (ZMod p))) ≠ ⊤ := by
  by_cases h3 : 3 ≤ m
  · exact Group.not_closure_pair_involutions_eq_top_of_not_isSolvable
      (not_isSolvable_esl_zmod h3 p) ha hb
  · have hm2 : m = 2 := by omega
    subst hm2
    have hp2 : p ≠ 2 := fun h ↦ hmp (by rw [h])
    by_cases hp3 : p = 3
    · subst hp3; intro htop
      have hle := natCard_closure_pair_sq_eq_one_eslTwoZModThree_le ha hb
      rw [htop, Nat.card_congr Subgroup.topEquiv.toEquiv, card_eslTwoZModThree] at hle
      omega
    · have hp5 : 5 ≤ p := by
        have hp_ge : 2 ≤ p := (Fact.out : p.Prime).two_le
        have hp4 : p ≠ 4 := fun h ↦ by
          have hp' : p.Prime := Fact.out; rw [h] at hp'; exact absurd hp' (by decide)
        omega
      exact Group.not_closure_pair_involutions_eq_top_of_not_isSolvable
        (not_isSolvable_esl_fin2_zmod hp5) ha hb

/-- **Theorem `\label{minimal3gen}` (existential form)**: for every $m \ge 2$ and prime $p$ with
$(m, p) \ne (2, 2)$, `ESL (Fin m) (ZMod p)` has no $2$-involution generating set. -/
theorem not_exists_pair_involutions_esl_zmod {m : ℕ} (hm : 2 ≤ m) {p : ℕ} [Fact p.Prime]
    (hmp : (m, p) ≠ (2, 2)) :
    ¬ ∃ a b : ESL (Fin m) (ZMod p), Group.IsInvolution a ∧ Group.IsInvolution b ∧
      Subgroup.closure ({a, b} : Set (ESL (Fin m) (ZMod p))) = ⊤ := by
  rintro ⟨a, b, ha, hb, hgen⟩
  exact not_closure_pair_sq_eq_one_esl_zmod hm hmp ha.sq_eq_one hb.sq_eq_one hgen

/-- For $m \ge 2$ and prime $p$ with $m \ge 3$ or $p \ge 5$,
`ProjectiveSpecialLinearGroup (Fin m) (ZMod p)` is a simple group. -/
theorem isSimpleGroup_psl_zmod {m : ℕ} (hm : 2 ≤ m) {p : ℕ} [Fact p.Prime]
    (h : 3 ≤ m ∨ 5 ≤ p) :
    IsSimpleGroup (ProjectiveSpecialLinearGroup (Fin m) (ZMod p)) := by
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm
  rcases h with h3 | h5
  · exact ProjectiveSpecialLinearGroup.isSimpleGroup_of_three_le_card (by simpa using h3)
  · exact ProjectiveSpecialLinearGroup.isSimpleGroup_of_four_le_natCard (by
      rw [Nat.card_zmod]; omega)

/-- For $m \ge 2$ and prime $p$ with $m \ge 3$ or $p \ge 5$,
`ProjectiveSpecialLinearGroup (Fin m) (ZMod p)` is not solvable (as a non-abelian simple
group). -/
theorem not_isSolvable_psl_zmod {m : ℕ} (hm : 2 ≤ m) {p : ℕ} [Fact p.Prime]
    (h : 3 ≤ m ∨ 5 ≤ p) :
    ¬ Group.IsSolvable (ProjectiveSpecialLinearGroup (Fin m) (ZMod p)) := by
  have : Nontrivial (ProjectiveSpecialLinearGroup (Fin m) (ZMod p)) := by
    let t := SpecialLinearGroup.transvection
      (show (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ by simp) (1 : ZMod p)
    refine ⟨⟨(t : ProjectiveSpecialLinearGroup (Fin m) (ZMod p)), 1, fun h1 ↦ ?_⟩⟩
    have h2 : peslMk (slToESL t) = 1 := by
      simpa [pslToPESL_mk] using congrArg pslToPESL h1
    rw [← MonoidHom.mem_ker, ker_peslMk] at h2
    obtain ⟨r, -, hr⟩ := (mem_center_esl_iff_scalar (by simpa using hm) _).mp h2
    have h01 := congrFun (congrFun hr ⟨0, by omega⟩) ⟨1, by omega⟩
    simp [t, SpecialLinearGroup.transvection_coe] at h01
  have hperf_sl : commutator (SpecialLinearGroup (Fin m) (ZMod p)) = ⊤ := by
    rcases h with h3 | h5
    · exact SpecialLinearGroup.commutator_eq_top_of_three_le_card (by simpa using h3)
    · exact SpecialLinearGroup.commutator_eq_top_of_four_le_natCard (by
        rw [Nat.card_zmod]; omega)
  let q := QuotientGroup.mk' (Subgroup.center (SpecialLinearGroup (Fin m) (ZMod p)))
  have hperf_psl : commutator (ProjectiveSpecialLinearGroup (Fin m) (ZMod p)) = ⊤ := by
    have hmap : (commutator (SpecialLinearGroup (Fin m) (ZMod p))).map q =
        commutator (ProjectiveSpecialLinearGroup (Fin m) (ZMod p)) := by
      change (⁅(⊤ : Subgroup _), (⊤ : Subgroup _)⁆).map q = ⁅(⊤ : Subgroup _), (⊤ : Subgroup _)⁆
      rw [Subgroup.map_commutator,
        Subgroup.map_top_of_surjective q (QuotientGroup.mk'_surjective _)]
    rw [← hmap, hperf_sl, Subgroup.map_top_of_surjective q (QuotientGroup.mk'_surjective _)]
  exact not_isSolvable_of_commutator_eq_top hperf_psl

/-- For $m \ge 2$ and prime $p$ with $m \ge 3$ or $p \ge 5$, `PESL (Fin m) (ZMod p)` is not
solvable (via the canonical injection `pslToPESL`). -/
theorem not_isSolvable_pesl_zmod {m : ℕ} (hm : 2 ≤ m) {p : ℕ} [Fact p.Prime]
    (h : 3 ≤ m ∨ 5 ≤ p) : ¬ Group.IsSolvable (PESL (Fin m) (ZMod p)) :=
  not_isSolvable_of_injective pslToPESL pslToPESL_injective (not_isSolvable_psl_zmod hm h)

/-- The center of $\mathrm{ESL}_2(\mathbb{F}_3)$ has cardinality $2$ (namely $\{I, -I\}$). -/
theorem card_center_eslTwoZModThree :
    Nat.card ↥(Subgroup.center (ESL (Fin 2) (ZMod 3))) = 2 := by
  have hne : (1 : ESL (Fin 2) (ZMod 3)) ≠ negOneESL := fun h ↦ by
    have h00 := congrFun (congrFun (congrArg eslVal h) 0) 0
    simp only [eslVal_one, eslVal_negOneESL, Matrix.one_apply_eq, Matrix.neg_apply] at h00
    exact absurd h00 (by decide)
  let fwd : Bool → ↥(Subgroup.center (ESL (Fin 2) (ZMod 3))) :=
    fun b ↦ if b then ⟨negOneESL, negOneESL_mem_center⟩ else ⟨1, one_mem _⟩
  have hbij : Function.Bijective fwd := by
    refine ⟨fun a b hab ↦ ?_, fun ⟨g, hg⟩ ↦ ?_⟩
    · cases a <;> cases b
      · rfl
      · exact (hne (congrArg Subtype.val hab)).elim
      · exact (hne (congrArg Subtype.val hab).symm).elim
      · rfl
    · obtain ⟨r, -, hr⟩ :=
        (mem_center_esl_iff_scalar (by decide : 2 ≤ Fintype.card (Fin 2)) g).mp hg
      have hr0 : r ≠ 0 := fun h0 ↦ by
        have hdet := eslVal_det_eq_one_or_neg_one g
        rw [hr, h0, Matrix.det_diagonal] at hdet
        rcases hdet with h1 | h1 <;> exact absurd h1 (by decide)
      fin_cases r
      · exact (hr0 rfl).elim
      · refine ⟨false, Subtype.ext (esl_ext ?_)⟩
        simp only [fwd, Bool.false_eq_true, ↓reduceIte, eslVal_one, hr]
        exact (Matrix.diagonal_one (n := Fin 2) (α := ZMod 3)).symm
      · refine ⟨true, Subtype.ext (esl_ext ?_)⟩
        simp only [fwd, ↓reduceIte, eslVal_negOneESL, hr]
        ext i j; fin_cases i <;> fin_cases j <;> decide
  rw [← Nat.card_congr (Equiv.ofBijective fwd hbij)]; simp

/-- The order of $\mathrm{PESL}_2(\mathbb{F}_3) = \mathrm{ESL}_2(\mathbb{F}_3) / \{\pm I\}$ is
$24$. -/
theorem card_peslTwoZModThree : Nat.card (PESL (Fin 2) (ZMod 3)) = 24 := by
  have hlag := (Subgroup.card_eq_card_quotient_mul_card_subgroup
    (Subgroup.center (ESL (Fin 2) (ZMod 3)))).symm
  rw [← Nat.card_congr (peslEquivQuotientCenter (n := Fin 2) (R := ZMod 3)).toEquiv,
    card_center_eslTwoZModThree, card_eslTwoZModThree] at hlag
  omega

private theorem mat_fin2_zmod3_pow_four_three_proj :
    ∀ a b c d : ZMod 3, a * d - b * c ≠ 0 →
      let M : Matrix (Fin 2) (Fin 2) (ZMod 3) := Matrix.of ![![a, b], ![c, d]]
      let M2 := M * M
      let M3 := M2 * M
      let M4 := M2 * M2
      M4 = 1 ∨ M4 = -1 ∨ M3 = 1 ∨ M3 = -1 := by
  decide

/-- Every element of $\mathrm{PESL}_2(\mathbb{F}_3)$ satisfies $x^4 = 1$ or $x^3 = 1$. -/
theorem pow_four_or_three_eq_one_peslTwoZModThree (x : PESL (Fin 2) (ZMod 3)) :
    x ^ 4 = 1 ∨ x ^ 3 = 1 := by
  obtain ⟨g, rfl⟩ := peslMk_surjective x
  set M := eslVal g
  have hM : M = Matrix.of ![![M 0 0, M 0 1], ![M 1 0, M 1 1]] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 ≠ 0 := by
    rw [← Matrix.det_fin_two M]
    rcases eslVal_det_eq_one_or_neg_one g with h | h <;> rw [h] <;> decide
  have hneg1 : peslMk (negOneESL (n := Fin 2) (R := ZMod 3)) = 1 := by
    rw [← MonoidHom.mem_ker, ker_peslMk]; exact negOneESL_mem_center
  have hpow := mat_fin2_zmod3_pow_four_three_proj (M 0 0) (M 0 1) (M 1 0) (M 1 1) hdet
  rw [← hM] at hpow
  rcases hpow with h | h | h | h
  · left; rw [← map_pow, esl_ext (by simpa [eslVal_pow, pow_succ, Matrix.mul_assoc] using h :
      eslVal (g ^ 4) = eslVal 1), map_one]
  · left; rw [← map_pow, esl_ext (by simpa [eslVal_pow, pow_succ, Matrix.mul_assoc,
      eslVal_negOneESL] using h : eslVal (g ^ 4) = eslVal negOneESL), hneg1]
  · right; rw [← map_pow, esl_ext (by simpa [eslVal_pow, pow_succ, Matrix.mul_assoc] using h :
      eslVal (g ^ 3) = eslVal 1), map_one]
  · right; rw [← map_pow, esl_ext (by simpa [eslVal_pow, pow_succ, Matrix.mul_assoc,
      eslVal_negOneESL] using h : eslVal (g ^ 3) = eslVal negOneESL), hneg1]

/-- Every element of $\mathrm{PESL}_2(\mathbb{F}_3)$ has order at most $4$. -/
theorem orderOf_le_four_peslTwoZModThree (x : PESL (Fin 2) (ZMod 3)) : orderOf x ≤ 4 := by
  rcases pow_four_or_three_eq_one_peslTwoZModThree x with h | h
  · exact orderOf_le_of_pow_eq_one (by omega) h
  · exact (orderOf_le_of_pow_eq_one (by omega) h).trans (by omega)

/-- **Theorem `\label{minimal3gen}` (involutive lower bound for `PESL_n(𝔽_p)`)**: for every
$m \ge 2$ and odd prime $p$, no two elements $a, b$ with $a^2 = b^2 = 1$ generate
`PESL (Fin m) (ZMod p)`. -/
theorem not_closure_pair_sq_eq_one_pesl_zmod {m : ℕ} (hm : 2 ≤ m) {p : ℕ} [Fact p.Prime]
    (hp : p ≠ 2) {a b : PESL (Fin m) (ZMod p)} (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) :
    Subgroup.closure ({a, b} : Set (PESL (Fin m) (ZMod p))) ≠ ⊤ := by
  by_cases h3 : 3 ≤ m
  · exact Group.not_closure_pair_involutions_eq_top_of_not_isSolvable
      (not_isSolvable_pesl_zmod hm (Or.inl h3)) ha hb
  · have hm2 : m = 2 := by omega
    subst hm2
    by_cases hp3 : p = 3
    · subst hp3; intro htop
      have : Finite (PESL (Fin 2) (ZMod 3)) := Finite.of_surjective peslMk peslMk_surjective
      have hle := natCard_closure_pair_sq_eq_one_le ha hb
      have hord := orderOf_le_four_peslTwoZModThree (a * b)
      rw [htop, Nat.card_congr Subgroup.topEquiv.toEquiv, card_peslTwoZModThree] at hle
      omega
    · have hp5 : 5 ≤ p := by
        have hp_ge : 2 ≤ p := (Fact.out : p.Prime).two_le
        have hp4 : p ≠ 4 := fun h ↦ by
          have hp' : p.Prime := Fact.out; rw [h] at hp'; exact absurd hp' (by decide)
        omega
      exact Group.not_closure_pair_involutions_eq_top_of_not_isSolvable
        (not_isSolvable_pesl_zmod hm (Or.inr hp5)) ha hb

/-- **Theorem `\label{minimal3gen}` (existential form for `PESL_n(𝔽_p)`)**: for every $m \ge 2$
and odd prime $p$, `PESL (Fin m) (ZMod p)` has no $2$-involution generating set. -/
theorem not_exists_pair_involutions_pesl_zmod {m : ℕ} (hm : 2 ≤ m) {p : ℕ} [Fact p.Prime]
    (hp : p ≠ 2) :
    ¬ ∃ a b : PESL (Fin m) (ZMod p), Group.IsInvolution a ∧ Group.IsInvolution b ∧
      Subgroup.closure ({a, b} : Set (PESL (Fin m) (ZMod p))) = ⊤ := by
  rintro ⟨a, b, ha, hb, hgen⟩
  exact not_closure_pair_sq_eq_one_pesl_zmod hm hp ha.sq_eq_one hb.sq_eq_one hgen

end FiniteFieldMinimality

/-! ### 3. Proposition `\label{Growth}` and Corollary `\label{minimal3}` for `ESL_n(ℤ)` -/

section IntegerMinimality

/-- Over $\mathbb{F}_3$, no triple $(a, b, c)$ of elements of order dividing $2$ with $c$
commuting with both $a$ and $b$ generates $\mathrm{ESL}_2(\mathbb{F}_3)$. -/
theorem not_closure_triple_sq_eq_one_commute_eslTwoZModThree
    {a b c : ESL (Fin 2) (ZMod 3)} (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) (hc : c ^ 2 = 1)
    (hca : Commute c a) (hcb : Commute c b) :
    Subgroup.closure ({a, b, c} : Set (ESL (Fin 2) (ZMod 3))) ≠ ⊤ := by
  intro htop
  let H := Subgroup.closure ({a, b} : Set (ESL (Fin 2) (ZMod 3)))
  have hc_comm : ∀ x ∈ H, c * x = x * c := fun x hx ↦ by
    refine Subgroup.closure_induction (p := fun y _ ↦ c * y = y * c) ?_ ?_ ?_ ?_ hx
    · rintro y (rfl | rfl)
      · exact hca
      · exact hcb
    · simp
    · intro x y _ _ hx' hy'
      calc
        c * (x * y) = (c * x) * y := (mul_assoc _ _ _).symm
        _ = (x * c) * y := by rw [hx']
        _ = x * (c * y) := mul_assoc _ _ _
        _ = x * (y * c) := by rw [hy']
        _ = (x * y) * c := (mul_assoc _ _ _).symm
    · intro x _ hx'
      have := congrArg (fun t ↦ x⁻¹ * t * x⁻¹) hx'.symm
      simpa [mul_assoc] using this
  have hcc : c * c = 1 := (sq c).symm.trans hc
  let K : Subgroup (ESL (Fin 2) (ZMod 3)) :=
    { carrier := {g | ∃ x ∈ H, g = x ∨ g = x * c}
      one_mem' := ⟨1, one_mem H, Or.inl rfl⟩
      mul_mem' := fun {g₁ g₂} h₁ h₂ ↦ by
        rcases h₁ with ⟨x, hx, h1 | h1⟩ <;> rcases h₂ with ⟨y, hy, h2 | h2⟩
        · exact ⟨x * y, H.mul_mem hx hy, Or.inl (by rw [h1, h2])⟩
        · exact ⟨x * y, H.mul_mem hx hy, Or.inr (by rw [h1, h2, mul_assoc])⟩
        · refine ⟨x * y, H.mul_mem hx hy, Or.inr ?_⟩
          rw [h1, h2, mul_assoc, hc_comm y hy, ← mul_assoc]
        · refine ⟨x * y, H.mul_mem hx hy, Or.inl ?_⟩
          rw [h1, h2]
          calc
            x * c * (y * c) = x * (c * y) * c := by simp only [mul_assoc]
            _ = x * (y * c) * c := by rw [hc_comm y hy]
            _ = x * y * (c * c) := by simp only [mul_assoc]
            _ = x * y := by rw [hcc, mul_one]
      inv_mem' := fun {g} hg ↦ by
        rcases hg with ⟨x, hx, h1 | h1⟩
        · exact ⟨x⁻¹, H.inv_mem hx, Or.inl (by rw [h1])⟩
        · refine ⟨x⁻¹, H.inv_mem hx, Or.inr ?_⟩
          have hcinv : c⁻¹ = c := inv_eq_of_mul_eq_one_right hcc
          rw [h1, _root_.mul_inv_rev, hcinv, hc_comm x⁻¹ (H.inv_mem hx)] }
  have hK_top : K = ⊤ := by
    rw [eq_top_iff, ← htop, Subgroup.closure_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with hx | hx | hx
    · exact ⟨a, Subgroup.subset_closure (by simp), Or.inl hx⟩
    · exact ⟨b, Subgroup.subset_closure (by simp), Or.inl hx⟩
    · exact ⟨1, one_mem H, Or.inr (by rw [hx, one_mul])⟩
  let φ : ↥H × Bool → ESL (Fin 2) (ZMod 3) := fun p ↦ if p.2 then p.1.1 * c else p.1.1
  have hsurj : Function.Surjective φ := fun g ↦ by
    have hg : g ∈ K := hK_top.symm ▸ trivial
    rcases hg with ⟨x, hx, h1 | h1⟩
    · exact ⟨(⟨x, hx⟩, false), by simpa [φ] using h1.symm⟩
    · exact ⟨(⟨x, hx⟩, true), by simpa [φ] using h1.symm⟩
  have hcard : Nat.card (ESL (Fin 2) (ZMod 3)) ≤ Nat.card (↥H × Bool) :=
    Nat.card_le_card_of_surjective φ hsurj
  have hbool : Nat.card Bool = 2 := by simp
  rw [card_eslTwoZModThree, Nat.card_prod, hbool] at hcard
  have hH : Nat.card ↥H ≤ 16 := natCard_closure_pair_sq_eq_one_eslTwoZModThree_le ha hb
  omega

/-- **Proposition `\label{Growth}` (strong form, all $m \ge 2$)**: no triple $(a, b, c)$ of
elements of order dividing $2$ in `ESL (Fin m) ℤ` with $c$ commuting with both $a$ and $b$
generates `ESL (Fin m) ℤ`. -/
theorem not_closure_triple_sq_eq_one_commute_esl_int {m : ℕ} (hm : 2 ≤ m)
    {a b c : ESL (Fin m) ℤ} (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) (hc : c ^ 2 = 1)
    (hca : Commute c a) (hcb : Commute c b) :
    Subgroup.closure ({a, b, c} : Set (ESL (Fin m) ℤ)) ≠ ⊤ := by
  intro htop
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let f := mapESL (n := Fin m) (Int.castRingHom (ZMod 3))
  have h3 : Subgroup.closure ({f a, f b, f c} : Set (ESL (Fin m) (ZMod 3))) = ⊤ := by
    simpa [Set.image_insert_eq, f] using
      closure_mapESL_eq_top_of_closure_eq_top (by omega : 1 ≤ m) 3 htop
  have ha' : f a ^ 2 = 1 := by rw [← map_pow, ha, map_one]
  have hb' : f b ^ 2 = 1 := by rw [← map_pow, hb, map_one]
  have hc' : f c ^ 2 = 1 := by rw [← map_pow, hc, map_one]
  by_cases h3m : 3 ≤ m
  · exact Group.not_closure_triple_involutions_eq_top_of_commute_of_not_isSolvable
      (not_isSolvable_esl_zmod h3m 3) ha' hb' (hca.map f) (hcb.map f) h3
  · have hm2 : m = 2 := by omega
    subst hm2
    exact not_closure_triple_sq_eq_one_commute_eslTwoZModThree ha' hb' hc'
      (hca.map f) (hcb.map f) h3

/-- **Proposition `\label{Growth}` (existential form)**: for all $m \ge 2$, `ESL (Fin m) ℤ` has
no generating triple of involutions in which one commutes with the other two. -/
theorem not_exists_triple_involutions_commute_esl_int {m : ℕ} (hm : 2 ≤ m) :
    ¬ ∃ a b c : ESL (Fin m) ℤ, Group.IsInvolution a ∧ Group.IsInvolution b ∧
      Group.IsInvolution c ∧ Commute c a ∧ Commute c b ∧
      Subgroup.closure ({a, b, c} : Set (ESL (Fin m) ℤ)) = ⊤ := by
  rintro ⟨a, b, c, ha, hb, hc, hca, hcb, hgen⟩
  exact not_closure_triple_sq_eq_one_commute_esl_int hm
    ha.sq_eq_one hb.sq_eq_one hc.sq_eq_one hca hcb hgen

/-- **Corollary `\label{minimal3}` (all $m \ge 2$)**: no pair of elements of order dividing $2$
generates `ESL (Fin m) ℤ`. -/
theorem not_closure_pair_sq_eq_one_esl_int {m : ℕ} (hm : 2 ≤ m)
    {a b : ESL (Fin m) ℤ} (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) :
    Subgroup.closure ({a, b} : Set (ESL (Fin m) ℤ)) ≠ ⊤ := fun htop ↦
  not_closure_triple_sq_eq_one_commute_esl_int hm ha hb (one_pow 2)
    (Commute.one_left a) (Commute.one_left b) <| by
      rw [eq_top_iff, ← htop]
      exact Subgroup.closure_mono (by
        intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
        rcases hx with rfl | rfl <;> simp)

/-- **Corollary `\label{minimal3}` (existential form for all $m \ge 2$)**: `ESL (Fin m) ℤ` admits
no $2$-involution generating set. -/
theorem not_exists_pair_involutions_esl_int {m : ℕ} (hm : 2 ≤ m) :
    ¬ ∃ a b : ESL (Fin m) ℤ, Group.IsInvolution a ∧ Group.IsInvolution b ∧
      Subgroup.closure ({a, b} : Set (ESL (Fin m) ℤ)) = ⊤ := by
  rintro ⟨a, b, ha, hb, hgen⟩
  exact not_closure_pair_sq_eq_one_esl_int hm ha.sq_eq_one hb.sq_eq_one hgen

/-- **Corollary `\label{minimal3}` ($m > 2$)**: specialization to $m > 2$. -/
theorem not_exists_pair_involutions_esl_int_of_two_lt {m : ℕ} (hm : 2 < m) :
    ¬ ∃ a b : ESL (Fin m) ℤ, Group.IsInvolution a ∧ Group.IsInvolution b ∧
      Subgroup.closure ({a, b} : Set (ESL (Fin m) ℤ)) = ⊤ :=
  not_exists_pair_involutions_esl_int (by omega)

end IntegerMinimality

/-! ### 4. Mazurov Triples `(2 × 2, 2)` and SGGI Triples in Dimension 5 -/

section MazurovTriples

private def shiftOnePerm : Equiv.Perm (Fin 5) :=
  ⟨![1, 2, 3, 4, 0], ![4, 0, 1, 2, 3], by decide, by decide⟩

private def shiftTwoPerm : Equiv.Perm (Fin 5) :=
  ⟨![2, 3, 4, 0, 1], ![3, 4, 0, 1, 2], by decide, by decide⟩

private theorem transitive_fin5 (σ : Equiv.Perm (Fin 5))
    (h : ∀ x y : Fin 5, ∃ k ∈ Finset.range 5, σ^[k] x = y) :
    ∀ x y : Fin 5, ∃ k : ℕ, σ^[k] x = y := fun x y ↦ let ⟨k, _, hk⟩ := h x y; ⟨k, hk⟩

private theorem shiftOnePerm_trans : ∀ x y : Fin 5, ∃ k : ℕ, shiftOnePerm^[k] x = y :=
  transitive_fin5 shiftOnePerm (by decide)

private theorem shiftTwoPerm_trans : ∀ x y : Fin 5, ∃ k : ℕ, shiftTwoPerm^[k] x = y :=
  transitive_fin5 shiftTwoPerm (by decide)

/-- The square of `D0_5 * FL_5` is the unsigned $5$-cycle `P5_ID0FU`. -/
theorem D0_5_mul_FL_5_sq : (D0_5 * FL_5) ^ 2 = P5_ID0FU :=
  esl_ext (by
    simp only [eslVal_pow, eslVal_mul, eslVal_D0_5, eslVal_FL_5, eslVal_P5_ID0FU]; decide)

/-- Determinant of `D0_5` is $-1$. -/
theorem det_D0_5 : (eslVal D0_5).det = -1 := by
  let σ : Equiv.Perm (Fin 5) := Equiv.swap 0 4 * Equiv.swap 1 3
  have hmat : eslVal D0_5 = -((1 : Matrix (Fin 5) (Fin 5) ℤ).submatrix σ id) := by
    rw [eslVal_D0_5]; ext i j; fin_cases i <;> fin_cases j <;> decide
  have hsign : (Equiv.Perm.sign σ : ℤ) = 1 := by
    simp [σ, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (by decide : (0 : Fin 5) ≠ 4),
      Equiv.Perm.sign_swap (by decide : (1 : Fin 5) ≠ 3)]
  rw [hmat, Matrix.det_neg, Matrix.det_permute, Matrix.det_one, mul_one, hsign]
  norm_num

private theorem P5_inv_eq : P5_ID0FU⁻¹ = P5_ID0FU ^ 4 :=
  inv_eq_of_mul_eq_one_right <| esl_ext (by
    simp only [eslVal_mul, eslVal_pow, eslVal_P5_ID0FU, eslVal_one]; decide)

private theorem isPermMat_P5_sq : IsPermMat (P5_ID0FU ^ 2) shiftOnePerm := fun j ↦ by
  ext i; simp only [eslVal_pow, eslVal_P5_ID0FU, Matrix.mulVec_single]
  fin_cases j <;> fin_cases i <;> decide

private theorem isPermMat_P5_pow_four : IsPermMat (P5_ID0FU ^ 4) shiftTwoPerm := fun j ↦ by
  ext i; simp only [eslVal_pow, eslVal_P5_ID0FU, Matrix.mulVec_single]
  fin_cases j <;> fin_cases i <;> decide

private theorem conj_pow_mem {G : Type*} [Group G] {H : Subgroup G} {P X : G}
    (hP : P ∈ H) (hX : X ∈ H) (k : ℕ) : P ^ k * X * (P⁻¹) ^ k ∈ H :=
  H.mul_mem (H.mul_mem (H.pow_mem hP k) hX) (H.pow_mem (H.inv_mem hP) k)

/-- Involution $I_{43} = D_0 I_{23} D_0 \in \mathrm{ESL}_5(\mathbb{Z})$. -/
noncomputable def I43_5 : ESL (Fin 5) ℤ := D0_5 * I23_5 * D0_5

@[simp]
theorem eslVal_I43_5 :
    eslVal I43_5 = Matrix.of ![![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0], ![0, 0, 1, 0, 0],
      ![0, 0, 1, -1, 0], ![0, 0, 0, 0, 1]] := by
  simp only [I43_5, eslVal_mul, eslVal_D0_5, eslVal_I23_5]; decide

/-- Involution $I_{54} = F_L I_{23} F_L = D_0 I_{12} D_0 \in \mathrm{ESL}_5(\mathbb{Z})$. -/
noncomputable def I54_5 : ESL (Fin 5) ℤ := FL_5 * I23_5 * FL_5

@[simp]
theorem eslVal_I54_5 :
    eslVal I54_5 = Matrix.of ![![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0], ![0, 0, 1, 0, 0],
      ![0, 0, 0, 1, 0], ![0, 0, 0, 1, -1]] := by
  simp only [I54_5, eslVal_mul, eslVal_FL_5, eslVal_I23_5]; decide

/-- Conjugation identity $D_0 I_{12} D_0 = I_{54}$. -/
theorem I54_5_eq_D0_conj_I12_5 : D0_5 * I12_5 * D0_5 = I54_5 :=
  esl_ext (by simp only [eslVal_mul, eslVal_D0_5, eslVal_I12_5, eslVal_I54_5]; decide)

private theorem closure_zmod_eq_top_of_fin5_transvection {S : Set (ESL (Fin 5) ℤ)}
    (hD : D0_5 ∈ S) (hF : FL_5 ∈ S) {r : ℕ} {σ : Equiv.Perm (Fin 5)}
    (hP : IsPermMat (P5_ID0FU ^ r) σ) (htrans : ∀ x y : Fin 5, ∃ k : ℕ, σ^[k] x = y)
    {b : Fin 5} (hb : (0 : Fin 5) ≠ b) (hσ0 : σ 0 = b) {c : ℤ}
    (ht_int : eslTransvection hb c ∈ Subgroup.closure S)
    (p : ℕ) [Fact p.Prime] (hc_ne : (c : ZMod p) ≠ 0) :
    Subgroup.closure (mapESL (Int.castRingHom (ZMod p)) '' S) = ⊤ := by
  let f := Int.castRingHom (ZMod p)
  set H := Subgroup.closure (mapESL f '' S)
  have htc : eslTransvection hb (c : ZMod p) ∈ H := by
    have hm := Subgroup.mem_map_of_mem (mapESL f) ht_int
    rw [MonoidHom.map_closure, mapESL_eslTransvection] at hm
    simpa [f, H] using hm
  have h0b : (0 : Fin 5) ≠ σ 0 := hσ0.symm ▸ hb
  have ht0 : eslTransvection h0b (1 : ZMod p) ∈ H := by
    have hpow := H.pow_mem htc ((c : ZMod p)⁻¹).val
    rw [eslTransvection_pow, nsmul_eq_mul, ZMod.natCast_zmod_val, inv_mul_cancel₀ hc_ne] at hpow
    rwa [show eslTransvection h0b (1 : ZMod p) = eslTransvection hb (1 : ZMod p) from
      esl_ext (by simp [eslVal_eslTransvection, hσ0])]
  have hPr : mapESL f (P5_ID0FU ^ r) ∈ H := by
    rw [← D0_5_mul_FL_5_sq, map_pow, map_pow, map_mul]
    exact H.pow_mem (H.pow_mem (H.mul_mem
      (Subgroup.subset_closure ⟨D0_5, hD, rfl⟩)
      (Subgroup.subset_closure ⟨FL_5, hF, rfl⟩)) 2) r
  have hsl := slSubgroupESL_le_of_all_unit_transvections_zmod <|
    all_unit_transvections_of_perm_and_step hPr (isPermMat_mapESL f hP) htrans h0b ht0
  have hdetD : (eslVal (mapESL f D0_5)).det = -1 := by
    rw [eslVal_mapESL]; change (f.mapMatrix (eslVal D0_5)).det = -1
    rw [← RingHom.map_det, det_D0_5, map_neg, map_one]
  exact closure_eq_top_of_slSubgroupESL_le_of_det_eq_neg_one hsl ⟨D0_5, hD, rfl⟩ hdetD

/-! #### 4A. Theorem `\label{Maztriple}` and Corollary (`⟨D_0, F_L, I_{23,43}⟩`) -/

/-- Commuting product involution $I_{23,43} = I_{23} I_{43} \in \mathrm{ESL}_5(\mathbb{Z})$. -/
noncomputable def I23_43 : ESL (Fin 5) ℤ := I23_5 * I43_5

@[simp]
theorem eslVal_I23_43 :
    eslVal I23_43 = Matrix.of ![![1, 0, 0, 0, 0], ![0, -1, 1, 0, 0], ![0, 0, 1, 0, 0],
      ![0, 0, 1, -1, 0], ![0, 0, 0, 0, 1]] := by
  simp only [I23_43, eslVal_mul, eslVal_I23_5, eslVal_I43_5]; decide

theorem commute_I23_5_I43_5 : Commute I23_5 I43_5 :=
  esl_ext (by simp only [eslVal_mul, eslVal_I23_5, eslVal_I43_5]; decide)

theorem isInvolution_I23_43 : Group.IsInvolution I23_43 :=
  isInvolution_of_offdiag_sq_one (i := 1) (j := 2) (by decide)
    (by simp [eslVal_I23_43]) (by rw [eslVal_I23_43]; decide)

theorem isInvolution_mapESL_I23_43 (p : ℕ) [Fact p.Prime] :
    Group.IsInvolution (mapESL (Int.castRingHom (ZMod p)) I23_43) :=
  isInvolution_mapESL_of_offdiag isInvolution_I23_43 (by decide : (1 : Fin 5) ≠ 2)
    (Or.inl (by simp [eslVal_I23_43])) p

theorem commute_D0_5_I23_43 : Commute D0_5 I23_43 :=
  esl_ext (by simp only [eslVal_mul, eslVal_D0_5, eslVal_I23_43]; decide)

/-- Printed matrix $I_{23}$ with $-1$ in entry $(5, 5)$ (erratum witness: its product with
$I_{43}$ disagrees with $I_{23,43}$ in entry $(5, 5)$). -/
noncomputable def I23_printed_L1624 : ESL (Fin 5) ℤ := elemDiagESL 4 * I23_5

theorem I23_printed_L1624_mul_I43_ne : I23_printed_L1624 * I43_5 ≠ I23_43 := fun h ↦ by
  have h44 := congrFun (congrFun (congrArg eslVal h) 4) 4
  simp only [eslVal_mul, I23_printed_L1624, eslVal_elemDiagESL, eslVal_I23_5, eslVal_I43_5,
    eslVal_I23_43] at h44
  exact absurd h44 (by decide)

/-- **Erratum counterexample over $\mathbb{F}_2$**: $\{D_0, F_L, I_{23,43}\}$ preserves the
all-ones covector $(1, 1, 1, 1, 1) \in \mathbb{F}_2^5$, hence does not generate
$\mathrm{ESL}_5(\mathbb{F}_2)$. -/
theorem closure_D0_FL_I23_43_zmod_two_ne_top :
    Subgroup.closure ({mapESL (Int.castRingHom (ZMod 2)) D0_5,
      mapESL (Int.castRingHom (ZMod 2)) FL_5,
      mapESL (Int.castRingHom (ZMod 2)) I23_43} : Set (ESL (Fin 5) (ZMod 2))) ≠ ⊤ :=
  not_top_of_covector_line (![1, 1, 1, 1, 1] : Fin 5 → ZMod 2)
    (by rintro x (rfl | rfl | rfl) <;> left
        · rw [eslVal_mapESL, eslVal_D0_5]; decide
        · rw [eslVal_mapESL, eslVal_FL_5]; decide
        · rw [eslVal_mapESL, eslVal_I23_43]; decide)
    (eslTransvection (by decide : (0 : Fin 5) ≠ 1) (1 : ZMod 2))
    ⟨by rw [eslVal_eslTransvection]; decide, by rw [eslVal_eslTransvection]; decide⟩

theorem not_isMazurovTriple_D0_FL_I23_43_zmod_two :
    ¬ IsMazurovTriple (mapESL (Int.castRingHom (ZMod 2)) D0_5)
      (mapESL (Int.castRingHom (ZMod 2)) FL_5)
      (mapESL (Int.castRingHom (ZMod 2)) I23_43) := fun h ↦
  closure_D0_FL_I23_43_zmod_two_ne_top (isMazurovTriple_iff.mp h).2.2.2.2

/-- **Erratum counterexample over $\mathbb{Z}$**: since its mod-$2$ reduction fails to generate
$\mathrm{ESL}_5(\mathbb{F}_2)$, $\{D_0, F_L, I_{23,43}\}$ does not generate
$\mathrm{ESL}_5(\mathbb{Z})$. -/
theorem closure_D0_FL_I23_43_int_ne_top :
    Subgroup.closure ({D0_5, FL_5, I23_43} : Set (ESL (Fin 5) ℤ)) ≠ ⊤ := fun htop ↦ by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2 := closure_mapESL_eq_top_of_closure_eq_top (by decide : 1 ≤ 5) 2 htop
  rw [Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton] at h2
  exact closure_D0_FL_I23_43_zmod_two_ne_top h2

theorem not_isMazurovTriple_D0_FL_I23_43_int : ¬ IsMazurovTriple D0_5 FL_5 I23_43 := fun h ↦
  closure_D0_FL_I23_43_int_ne_top (isMazurovTriple_iff.mp h).2.2.2.2

/-- Explicit word over $\mathbb{Z}$ in $\langle D_0, F_L, I_{23,43} \rangle$ producing the
transvection $t_{13}(2)$, proving that $p = 2$ is the sole prime obstruction. -/
theorem eslTransvection_02_two_mem_closure_D0_FL_I23_43 :
    eslTransvection (by decide : (0 : Fin 5) ≠ 2) (2 : ℤ) ∈
      Subgroup.closure ({D0_5, FL_5, I23_43} : Set (ESL (Fin 5) ℤ)) := by
  set H := Subgroup.closure ({D0_5, FL_5, I23_43} : Set (ESL (Fin 5) ℤ))
  have hD : D0_5 ∈ H := Subgroup.subset_closure (by simp)
  have hF : FL_5 ∈ H := Subgroup.subset_closure (by simp)
  have hX : I23_43 ∈ H := Subgroup.subset_closure (by simp)
  have hP : P5_ID0FU ∈ H := by rw [← D0_5_mul_FL_5_sq]; exact H.pow_mem (H.mul_mem hD hF) 2
  let X2 := P5_ID0FU ^ 2 * I23_43 * (P5_ID0FU⁻¹) ^ 2
  let X3 := P5_ID0FU ^ 3 * I23_43 * (P5_ID0FU⁻¹) ^ 3
  let X4 := P5_ID0FU ^ 4 * I23_43 * (P5_ID0FU⁻¹) ^ 4
  let U := (X4 * X3) ^ 2
  let u := U * X2 * I23_43
  let v := U * I23_43 * X2
  have hX2 : X2 ∈ H := conj_pow_mem hP hX 2
  have hX3 : X3 ∈ H := conj_pow_mem hP hX 3
  have hX4 : X4 ∈ H := conj_pow_mem hP hX 4
  have hU : U ∈ H := H.pow_mem (H.mul_mem hX4 hX3) 2
  have huv : u * v ∈ H := H.mul_mem (H.mul_mem (H.mul_mem hU hX2) hX)
    (H.mul_mem (H.mul_mem hU hX) hX2)
  have hval2 : eslVal X2 = Matrix.of ![![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0], ![0, 0, -1, 1, 0],
      ![0, 0, 0, 1, 0], ![0, 0, 0, 1, -1]] := by
    simp only [X2, P5_inv_eq, eslVal_mul, eslVal_pow, eslVal_P5_ID0FU, eslVal_I23_43]; decide
  have hval3 : eslVal X3 = Matrix.of ![![-1, 1, 0, 0, 0], ![0, 1, 0, 0, 0], ![0, 1, -1, 0, 0],
      ![0, 0, 0, 1, 0], ![0, 0, 0, 0, 1]] := by
    simp only [X3, P5_inv_eq, eslVal_mul, eslVal_pow, eslVal_P5_ID0FU, eslVal_I23_43]; decide
  have hval4 : eslVal X4 = Matrix.of ![![-1, 0, 0, 0, 1], ![0, 1, 0, 0, 0], ![0, 0, 1, 0, 0],
      ![0, 0, 0, -1, 1], ![0, 0, 0, 0, 1]] := by
    simp only [X4, P5_inv_eq, eslVal_mul, eslVal_pow, eslVal_P5_ID0FU, eslVal_I23_43]; decide
  have hvalU : eslVal U = Matrix.of ![![1, -2, 0, 0, 2], ![0, 1, 0, 0, 0], ![0, 0, 1, 0, 0],
      ![0, 0, 0, 1, 0], ![0, 0, 0, 0, 1]] := by
    simp only [U, eslVal_pow, eslVal_mul, hval4, hval3]; decide
  have hvalu : eslVal u = Matrix.of ![![1, 2, 0, -2, -2], ![0, -1, 1, 0, 0], ![0, 0, 0, -1, 0],
      ![0, 0, 1, -1, 0], ![0, 0, 1, -1, -1]] := by
    simp only [u, eslVal_mul, hvalU, hval2, eslVal_I23_43]; decide
  have hvalv : eslVal v = Matrix.of ![![1, 2, 2, 0, -2], ![0, -1, -1, 1, 0], ![0, 0, -1, 1, 0],
      ![0, 0, -1, 0, 0], ![0, 0, 0, 1, -1]] := by
    simp only [v, eslVal_mul, hvalU, hval2, eslVal_I23_43]; decide
  rwa [show u * v = eslTransvection (by decide : (0 : Fin 5) ≠ 2) (2 : ℤ) from
    esl_ext (by rw [eslVal_mul, hvalu, hvalv, eslVal_eslTransvection]; decide)] at huv

/-- **Sharp repaired Corollary for `{D_0, F_L, I_{23,43}}`**: for every odd prime $p \ne 2$,
the mod-$p$ reduction of $\{D_0, F_L, I_{23,43}\}$ generates $\mathrm{ESL}_5(\mathbb{F}_p)$. -/
theorem closure_D0_FL_I23_43_zmod_eq_top (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    Subgroup.closure ({mapESL (Int.castRingHom (ZMod p)) D0_5,
      mapESL (Int.castRingHom (ZMod p)) FL_5,
      mapESL (Int.castRingHom (ZMod p)) I23_43} : Set (ESL (Fin 5) (ZMod p))) = ⊤ := by
  have hne2 : ((2 : ℤ) : ZMod p) ≠ 0 := fun h0 ↦ hp <|
    (Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0))
  simpa [Set.image_insert_eq] using closure_zmod_eq_top_of_fin5_transvection
    (S := {D0_5, FL_5, I23_43}) (by simp) (by simp) isPermMat_P5_pow_four shiftTwoPerm_trans
    (by decide : (0 : Fin 5) ≠ 2) rfl eslTransvection_02_two_mem_closure_D0_FL_I23_43 p hne2

/-- For every odd prime $p \ne 2$, `(D_0, F_L, I_{23,43})` is a Mazurov triple of type
$(2 \times 2, 2)$ in $\mathrm{ESL}_5(\mathbb{F}_p)$. -/
theorem isMazurovTriple_D0_FL_I23_43_zmod (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    IsMazurovTriple (mapESL (Int.castRingHom (ZMod p)) D0_5)
      (mapESL (Int.castRingHom (ZMod p)) FL_5)
      (mapESL (Int.castRingHom (ZMod p)) I23_43) :=
  isMazurovTriple_iff.mpr
    ⟨isInvolution_mapESL_D0_5 p, isInvolution_mapESL_FL_5 p, isInvolution_mapESL_I23_43 p,
     commute_D0_5_I23_43.map _, closure_D0_FL_I23_43_zmod_eq_top p hp⟩

/-- For every odd prime $p \ne 2$, `![D_0, F_L, I_{23,43}]` is a rank-$3$ SGGI tuple for
$\mathrm{ESL}_5(\mathbb{F}_p)$. -/
theorem isSGGITuple_D0_FL_I23_43_zmod (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    IsSGGITuple ![mapESL (Int.castRingHom (ZMod p)) D0_5,
      mapESL (Int.castRingHom (ZMod p)) FL_5,
      mapESL (Int.castRingHom (ZMod p)) I23_43] :=
  (isMazurovTriple_D0_FL_I23_43_zmod p hp).isSGGITuple

/-! #### 4B. Remark on `⟨F_L, D_0, I_{23,54}⟩` -/

/-- Commuting product involution $I_{23,54} = I_{23} I_{54} \in \mathrm{ESL}_5(\mathbb{Z})$. -/
noncomputable def I23_54 : ESL (Fin 5) ℤ := I23_5 * I54_5

@[simp]
theorem eslVal_I23_54 :
    eslVal I23_54 = Matrix.of ![![1, 0, 0, 0, 0], ![0, -1, 1, 0, 0], ![0, 0, 1, 0, 0],
      ![0, 0, 0, 1, 0], ![0, 0, 0, 1, -1]] := by
  simp only [I23_54, eslVal_mul, eslVal_I23_5, eslVal_I54_5]; decide

theorem commute_I23_5_I54_5 : Commute I23_5 I54_5 :=
  esl_ext (by simp only [eslVal_mul, eslVal_I23_5, eslVal_I54_5]; decide)

theorem isInvolution_I23_54 : Group.IsInvolution I23_54 :=
  isInvolution_of_offdiag_sq_one (i := 1) (j := 2) (by decide)
    (by simp [eslVal_I23_54]) (by rw [eslVal_I23_54]; decide)

theorem isInvolution_mapESL_I23_54 (p : ℕ) [Fact p.Prime] :
    Group.IsInvolution (mapESL (Int.castRingHom (ZMod p)) I23_54) :=
  isInvolution_mapESL_of_offdiag isInvolution_I23_54 (by decide : (1 : Fin 5) ≠ 2)
    (Or.inl (by simp [eslVal_I23_54])) p

theorem commute_FL_5_I23_54 : Commute FL_5 I23_54 :=
  esl_ext (by simp only [eslVal_mul, eslVal_FL_5, eslVal_I23_54]; decide)

/-- Circulant symmetric form over $\mathbb{F}_3$ preserved by $\{F_L, D_0, I_{23,54}\}$. -/
def G_I23_54 : Matrix (Fin 5) (Fin 5) (ZMod 3) :=
  Matrix.of ![![0, 0, 1, 1, 0], ![0, 0, 0, 1, 1], ![1, 0, 0, 0, 1],
    ![1, 1, 0, 0, 0], ![0, 1, 1, 0, 0]]

/-- **Erratum counterexample over $\mathbb{F}_3$**: $\{F_L, D_0, I_{23,54}\}$ preserves the
symmetric bilinear form `G_I23_54` ($M^T G M = G$) over $\mathbb{F}_3$, whereas $t_{12}(1)$
does not, so $\{F_L, D_0, I_{23,54}\}$ does not generate $\mathrm{ESL}_5(\mathbb{F}_3)$. -/
theorem closure_FL_D0_I23_54_zmod_three_ne_top :
    Subgroup.closure ({mapESL (Int.castRingHom (ZMod 3)) FL_5,
      mapESL (Int.castRingHom (ZMod 3)) D0_5,
      mapESL (Int.castRingHom (ZMod 3)) I23_54} : Set (ESL (Fin 5) (ZMod 3))) ≠ ⊤ := by
  let orth : Subgroup (ESL (Fin 5) (ZMod 3)) :=
    { carrier := {g | (eslVal g)ᵀ * G_I23_54 * eslVal g = G_I23_54}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb ↦ by
        change (eslVal (a * b))ᵀ * G_I23_54 * eslVal (a * b) = G_I23_54
        change (eslVal a)ᵀ * G_I23_54 * eslVal a = G_I23_54 at ha
        change (eslVal b)ᵀ * G_I23_54 * eslVal b = G_I23_54 at hb
        calc
          (eslVal (a * b))ᵀ * G_I23_54 * eslVal (a * b) =
              (eslVal b)ᵀ * ((eslVal a)ᵀ * G_I23_54 * eslVal a) * eslVal b := by
            simp only [eslVal_mul, Matrix.transpose_mul, Matrix.mul_assoc]
          _ = G_I23_54 := by rw [ha, hb]
      inv_mem' := fun {a} ha ↦ by
        change (eslVal a⁻¹)ᵀ * G_I23_54 * eslVal a⁻¹ = G_I23_54
        change (eslVal a)ᵀ * G_I23_54 * eslVal a = G_I23_54 at ha
        have h1 : eslVal a * eslVal a⁻¹ = 1 := by rw [← eslVal_mul, mul_inv_cancel, eslVal_one]
        have h2 : (eslVal a⁻¹)ᵀ * (eslVal a)ᵀ = 1 := by
          rw [← Matrix.transpose_mul, h1, Matrix.transpose_one]
        calc
          (eslVal a⁻¹)ᵀ * G_I23_54 * eslVal a⁻¹ =
              (eslVal a⁻¹)ᵀ * ((eslVal a)ᵀ * G_I23_54 * eslVal a) * eslVal a⁻¹ := by rw [ha]
          _ = ((eslVal a⁻¹)ᵀ * (eslVal a)ᵀ) * G_I23_54 * (eslVal a * eslVal a⁻¹) := by
            simp only [Matrix.mul_assoc]
          _ = G_I23_54 := by rw [h2, h1, Matrix.one_mul, Matrix.mul_one] }
  have hle : Subgroup.closure ({mapESL (Int.castRingHom (ZMod 3)) FL_5,
      mapESL (Int.castRingHom (ZMod 3)) D0_5,
      mapESL (Int.castRingHom (ZMod 3)) I23_54} : Set (ESL (Fin 5) (ZMod 3))) ≤ orth := by
    rw [Subgroup.closure_le]
    rintro x (rfl | rfl | rfl)
    · change (eslVal (mapESL (Int.castRingHom (ZMod 3)) FL_5))ᵀ * G_I23_54 *
        eslVal (mapESL (Int.castRingHom (ZMod 3)) FL_5) = G_I23_54
      rw [eslVal_mapESL, eslVal_FL_5, G_I23_54]; decide
    · change (eslVal (mapESL (Int.castRingHom (ZMod 3)) D0_5))ᵀ * G_I23_54 *
        eslVal (mapESL (Int.castRingHom (ZMod 3)) D0_5) = G_I23_54
      rw [eslVal_mapESL, eslVal_D0_5, G_I23_54]; decide
    · change (eslVal (mapESL (Int.castRingHom (ZMod 3)) I23_54))ᵀ * G_I23_54 *
        eslVal (mapESL (Int.castRingHom (ZMod 3)) I23_54) = G_I23_54
      rw [eslVal_mapESL, eslVal_I23_54, G_I23_54]; decide
  intro htop
  have ht : eslTransvection (by decide : (0 : Fin 5) ≠ 1) (1 : ZMod 3) ∈ orth :=
    hle (htop.symm ▸ trivial)
  change (eslVal (eslTransvection (by decide : (0 : Fin 5) ≠ 1) (1 : ZMod 3)))ᵀ * G_I23_54 *
    eslVal (eslTransvection (by decide : (0 : Fin 5) ≠ 1) (1 : ZMod 3)) = G_I23_54 at ht
  rw [eslVal_eslTransvection, G_I23_54] at ht
  exact absurd ht (by decide)

theorem not_isMazurovTriple_FL_D0_I23_54_zmod_three :
    ¬ IsMazurovTriple (mapESL (Int.castRingHom (ZMod 3)) FL_5)
      (mapESL (Int.castRingHom (ZMod 3)) D0_5)
      (mapESL (Int.castRingHom (ZMod 3)) I23_54) := fun h ↦
  closure_FL_D0_I23_54_zmod_three_ne_top (isMazurovTriple_iff.mp h).2.2.2.2

/-- **Erratum counterexample over $\mathbb{Z}$**: since its mod-$3$ reduction fails to generate
$\mathrm{ESL}_5(\mathbb{F}_3)$, $\{F_L, D_0, I_{23,54}\}$ does not generate
$\mathrm{ESL}_5(\mathbb{Z})$. -/
theorem closure_FL_D0_I23_54_int_ne_top :
    Subgroup.closure ({FL_5, D0_5, I23_54} : Set (ESL (Fin 5) ℤ)) ≠ ⊤ := fun htop ↦ by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h3 := closure_mapESL_eq_top_of_closure_eq_top (by decide : 1 ≤ 5) 3 htop
  rw [Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton] at h3
  exact closure_FL_D0_I23_54_zmod_three_ne_top h3

theorem not_isMazurovTriple_FL_D0_I23_54_int : ¬ IsMazurovTriple FL_5 D0_5 I23_54 := fun h ↦
  closure_FL_D0_I23_54_int_ne_top (isMazurovTriple_iff.mp h).2.2.2.2

/-- Explicit word over $\mathbb{Z}$ in $\langle F_L, D_0, I_{23,54} \rangle$ producing the
transvection $t_{12}(3)$, proving that $p = 3$ is the sole prime obstruction. -/
theorem eslTransvection_01_three_mem_closure_FL_D0_I23_54 :
    eslTransvection (by decide : (0 : Fin 5) ≠ 1) (3 : ℤ) ∈
      Subgroup.closure ({FL_5, D0_5, I23_54} : Set (ESL (Fin 5) ℤ)) := by
  set H := Subgroup.closure ({FL_5, D0_5, I23_54} : Set (ESL (Fin 5) ℤ))
  have hF : FL_5 ∈ H := Subgroup.subset_closure (by simp)
  have hD : D0_5 ∈ H := Subgroup.subset_closure (by simp)
  have hX : I23_54 ∈ H := Subgroup.subset_closure (by simp)
  have hP : P5_ID0FU ∈ H := by rw [← D0_5_mul_FL_5_sq]; exact H.pow_mem (H.mul_mem hD hF) 2
  let X2 := P5_ID0FU ^ 2 * I23_54 * (P5_ID0FU⁻¹) ^ 2
  let X3 := P5_ID0FU ^ 3 * I23_54 * (P5_ID0FU⁻¹) ^ 3
  let X4 := P5_ID0FU ^ 4 * I23_54 * (P5_ID0FU⁻¹) ^ 4
  let u := X3 * I23_54 * X4 * X2 * I23_54
  let va := X3 * X2 * X4 * I23_54
  let d := (D0_5 * FL_5) ^ 3 * D0_5
  have hX2 : X2 ∈ H := conj_pow_mem hP hX 2
  have hX3 : X3 ∈ H := conj_pow_mem hP hX 3
  have hX4 : X4 ∈ H := conj_pow_mem hP hX 4
  have hu : u ∈ H := H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem hX3 hX) hX4) hX2) hX
  have hva : va ∈ H := H.mul_mem (H.mul_mem (H.mul_mem hX3 hX2) hX4) hX
  have hd : d ∈ H := H.mul_mem (H.pow_mem (H.mul_mem hD hF) 3) hD
  have hmem : u * va * d ∈ H := H.mul_mem (H.mul_mem hu hva) hd
  have hval2 : eslVal X2 = Matrix.of ![![-1, 0, 0, 0, 1], ![0, 1, 0, 0, 0], ![0, 0, -1, 1, 0],
      ![0, 0, 0, 1, 0], ![0, 0, 0, 0, 1]] := by
    simp only [X2, P5_inv_eq, eslVal_mul, eslVal_pow, eslVal_P5_ID0FU, eslVal_I23_54]; decide
  have hval3 : eslVal X3 = Matrix.of ![![-1, 1, 0, 0, 0], ![0, 1, 0, 0, 0], ![0, 0, 1, 0, 0],
      ![0, 0, 1, -1, 0], ![0, 0, 0, 0, 1]] := by
    simp only [X3, P5_inv_eq, eslVal_mul, eslVal_pow, eslVal_P5_ID0FU, eslVal_I23_54]; decide
  have hval4 : eslVal X4 = Matrix.of ![![1, 0, 0, 0, 0], ![1, -1, 0, 0, 0], ![0, 0, 1, 0, 0],
      ![0, 0, 0, -1, 1], ![0, 0, 0, 0, 1]] := by
    simp only [X4, P5_inv_eq, eslVal_mul, eslVal_pow, eslVal_P5_ID0FU, eslVal_I23_54]; decide
  have hvald : eslVal d = Matrix.of ![![0, 1, 0, 0, 0], ![1, 0, 0, 0, 0], ![0, 0, 0, 0, 1],
      ![0, 0, 0, 1, 0], ![0, 0, 1, 0, 0]] := by
    simp only [d, eslVal_mul, eslVal_pow, eslVal_D0_5, eslVal_FL_5]; decide
  have hvalu : eslVal u = Matrix.of ![![2, -1, 0, -1, 2], ![1, -1, 0, 0, 1], ![0, 0, -1, 1, 0],
      ![0, 0, -1, 1, 1], ![0, 0, 0, -1, 0]] := by
    simp only [u, eslVal_mul, hval3, hval4, hval2, eslVal_I23_54]; decide
  have hvalva : eslVal va = Matrix.of ![![2, 1, -1, -1, 1], ![1, 1, -1, 0, 0], ![0, 0, -1, 0, -1],
      ![0, 0, -1, 0, 0], ![0, 0, 0, 1, -1]] := by
    simp only [va, eslVal_mul, hval3, hval2, hval4, eslVal_I23_54]; decide
  rwa [show u * va * d = eslTransvection (by decide : (0 : Fin 5) ≠ 1) (3 : ℤ) from
    esl_ext (by simp only [eslVal_mul, hvalu, hvalva, hvald, eslVal_eslTransvection]; decide)]
    at hmem

/-- **Sharp repaired theorem for `{F_L, D_0, I_{23,54}}`**: for every prime $p \ne 3$, the
mod-$p$ reduction of $\{F_L, D_0, I_{23,54}\}$ generates $\mathrm{ESL}_5(\mathbb{F}_p)$. -/
theorem closure_FL_D0_I23_54_zmod_eq_top (p : ℕ) [Fact p.Prime] (hp : p ≠ 3) :
    Subgroup.closure ({mapESL (Int.castRingHom (ZMod p)) FL_5,
      mapESL (Int.castRingHom (ZMod p)) D0_5,
      mapESL (Int.castRingHom (ZMod p)) I23_54} : Set (ESL (Fin 5) (ZMod p))) = ⊤ := by
  have hne3 : ((3 : ℤ) : ZMod p) ≠ 0 := fun h0 ↦ hp <|
    (Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_three).mp
      ((ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h0))
  simpa [Set.image_insert_eq] using closure_zmod_eq_top_of_fin5_transvection
    (S := {FL_5, D0_5, I23_54}) (by simp) (by simp) isPermMat_P5_sq shiftOnePerm_trans
    (by decide : (0 : Fin 5) ≠ 1) rfl eslTransvection_01_three_mem_closure_FL_D0_I23_54 p hne3

/-- For every prime $p \ne 3$, `(F_L, D_0, I_{23,54})` is a Mazurov triple of type
$(2 \times 2, 2)$ in $\mathrm{ESL}_5(\mathbb{F}_p)$. -/
theorem isMazurovTriple_FL_D0_I23_54_zmod (p : ℕ) [Fact p.Prime] (hp : p ≠ 3) :
    IsMazurovTriple (mapESL (Int.castRingHom (ZMod p)) FL_5)
      (mapESL (Int.castRingHom (ZMod p)) D0_5)
      (mapESL (Int.castRingHom (ZMod p)) I23_54) :=
  isMazurovTriple_iff.mpr
    ⟨isInvolution_mapESL_FL_5 p, isInvolution_mapESL_D0_5 p, isInvolution_mapESL_I23_54 p,
     commute_FL_5_I23_54.map _, closure_FL_D0_I23_54_zmod_eq_top p hp⟩

/-- For every prime $p \ne 3$, `![F_L, D_0, I_{23,54}]` is a rank-$3$ SGGI tuple for
$\mathrm{ESL}_5(\mathbb{F}_p)$. -/
theorem isSGGITuple_FL_D0_I23_54_zmod (p : ℕ) [Fact p.Prime] (hp : p ≠ 3) :
    IsSGGITuple ![mapESL (Int.castRingHom (ZMod p)) FL_5,
      mapESL (Int.castRingHom (ZMod p)) D0_5,
      mapESL (Int.castRingHom (ZMod p)) I23_54] :=
  (isMazurovTriple_FL_D0_I23_54_zmod p hp).isSGGITuple

/-! #### 4C. Unconditional Mazurov Triple `⟨D_0, F_L, I_{12,54}⟩` and `n = 4` Witness -/

/-- Commuting product involution $I_{12,54} = I_{12} I_{54} \in \mathrm{ESL}_5(\mathbb{Z})$. -/
noncomputable def I12_54 : ESL (Fin 5) ℤ := I12_5 * I54_5

@[simp]
theorem eslVal_I12_54 :
    eslVal I12_54 = Matrix.of ![![-1, 1, 0, 0, 0], ![0, 1, 0, 0, 0], ![0, 0, 1, 0, 0],
      ![0, 0, 0, 1, 0], ![0, 0, 0, 1, -1]] := by
  simp only [I12_54, eslVal_mul, eslVal_I12_5, eslVal_I54_5]; decide

theorem commute_I12_5_I54_5 : Commute I12_5 I54_5 :=
  esl_ext (by simp only [eslVal_mul, eslVal_I12_5, eslVal_I54_5]; decide)

theorem isInvolution_I12_54 : Group.IsInvolution I12_54 :=
  isInvolution_of_offdiag_sq_one (i := 0) (j := 1) (by decide)
    (by simp [eslVal_I12_54]) (by rw [eslVal_I12_54]; decide)

theorem isInvolution_mapESL_I12_54 (p : ℕ) [Fact p.Prime] :
    Group.IsInvolution (mapESL (Int.castRingHom (ZMod p)) I12_54) :=
  isInvolution_mapESL_of_offdiag isInvolution_I12_54 (by decide : (0 : Fin 5) ≠ 1)
    (Or.inl (by simp [eslVal_I12_54])) p

theorem commute_D0_5_I12_54 : Commute D0_5 I12_54 :=
  esl_ext (by simp only [eslVal_mul, eslVal_D0_5, eslVal_I12_54]; decide)

/-- Explicit word over $\mathbb{Z}$ in $\langle D_0, F_L, I_{12,54} \rangle$ producing the
elementary transvection $t_{12}(1)$ unconditionally over $\mathbb{Z}$. -/
theorem eslTransvection_01_one_mem_closure_D0_FL_I12_54 :
    eslTransvection (by decide : (0 : Fin 5) ≠ 1) (1 : ℤ) ∈
      Subgroup.closure ({D0_5, FL_5, I12_54} : Set (ESL (Fin 5) ℤ)) := by
  set H := Subgroup.closure ({D0_5, FL_5, I12_54} : Set (ESL (Fin 5) ℤ))
  have hD : D0_5 ∈ H := Subgroup.subset_closure (by simp)
  have hF : FL_5 ∈ H := Subgroup.subset_closure (by simp)
  have hX : I12_54 ∈ H := Subgroup.subset_closure (by simp)
  have hP : P5_ID0FU ∈ H := by rw [← D0_5_mul_FL_5_sq]; exact H.pow_mem (H.mul_mem hD hF) 2
  let X2 := P5_ID0FU ^ 2 * I12_54 * (P5_ID0FU⁻¹) ^ 2
  let X3 := P5_ID0FU ^ 3 * I12_54 * (P5_ID0FU⁻¹) ^ 3
  let u := X3 * X2 * I12_54 * X3
  let v := I12_54 * X3 * X2 * X3
  have hX2 : X2 ∈ H := conj_pow_mem hP hX 2
  have hX3 : X3 ∈ H := conj_pow_mem hP hX 3
  have huv : u * v ∈ H := H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem hX3 hX2) hX) hX3)
    (H.mul_mem (H.mul_mem (H.mul_mem hX hX3) hX2) hX3)
  have hval2 : eslVal X2 = Matrix.of ![![-1, 0, 0, 0, 1], ![0, -1, 1, 0, 0], ![0, 0, 1, 0, 0],
      ![0, 0, 0, 1, 0], ![0, 0, 0, 0, 1]] := by
    simp only [X2, P5_inv_eq, eslVal_mul, eslVal_pow, eslVal_P5_ID0FU, eslVal_I12_54]; decide
  have hval3 : eslVal X3 = Matrix.of ![![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0], ![0, 0, 1, 0, 0],
      ![0, 0, 1, -1, 0], ![1, 0, 0, 0, -1]] := by
    simp only [X3, P5_inv_eq, eslVal_mul, eslVal_pow, eslVal_P5_ID0FU, eslVal_I12_54]; decide
  have hvalu : eslVal u = Matrix.of ![![0, -1, 1, -1, 1], ![0, -1, 1, 0, 0], ![0, 0, 1, 0, 0],
      ![0, 0, 0, 1, 0], ![1, -1, 0, 0, 0]] := by
    simp only [u, eslVal_mul, hval3, hval2, eslVal_I12_54]; decide
  have hvalv : eslVal v = Matrix.of ![![0, -1, 1, 0, 1], ![0, -1, 1, 0, 0], ![0, 0, 1, 0, 0],
      ![0, 0, 0, 1, 0], ![1, 0, 0, 1, 0]] := by
    simp only [v, eslVal_mul, hval3, hval2, eslVal_I12_54]; decide
  rwa [show u * v = eslTransvection (by decide : (0 : Fin 5) ≠ 1) (1 : ℤ) from
    esl_ext (by rw [eslVal_mul, hvalu, hvalv, eslVal_eslTransvection]; decide)] at huv

/-- **Unconditional generation over $\mathbb{Z}$**: $\{D_0, F_L, I_{12,54}\}$ generates all of
$\mathrm{ESL}_5(\mathbb{Z})$. -/
theorem closure_D0_FL_I12_54_int_eq_top :
    Subgroup.closure ({D0_5, FL_5, I12_54} : Set (ESL (Fin 5) ℤ)) = ⊤ := by
  set H := Subgroup.closure ({D0_5, FL_5, I12_54} : Set (ESL (Fin 5) ℤ))
  have hD : D0_5 ∈ H := Subgroup.subset_closure (by simp)
  have hF : FL_5 ∈ H := Subgroup.subset_closure (by simp)
  have hP2 : P5_ID0FU ^ 2 ∈ H := by
    rw [← D0_5_mul_FL_5_sq]; exact H.pow_mem (H.pow_mem (H.mul_mem hD hF) 2) 2
  have h01 : (0 : Fin 5) ≠ shiftOnePerm 0 := by decide
  have ht01 : eslTransvection h01 (1 : ℤ) ∈ H := by
    rw [show eslTransvection h01 (1 : ℤ) =
      eslTransvection (by decide : (0 : Fin 5) ≠ 1) (1 : ℤ) from esl_ext rfl]
    exact eslTransvection_01_one_mem_closure_D0_FL_I12_54
  exact closure_eq_top_of_slSubgroupESL_le_of_det_eq_neg_one
    (slSubgroupESL_le_of_all_unit_transvections_int <|
      all_unit_transvections_of_perm_and_step hP2 isPermMat_P5_sq shiftOnePerm_trans h01 ht01)
    (by simp) det_D0_5

/-- `(D_0, F_L, I_{12,54})` is a Mazurov triple of type $(2 \times 2, 2)$ generating
$\mathrm{ESL}_5(\mathbb{Z})$. -/
theorem isMazurovTriple_D0_FL_I12_54_int : IsMazurovTriple D0_5 FL_5 I12_54 :=
  isMazurovTriple_iff.mpr
    ⟨isInvolution_D0_5, isInvolution_FL_5, isInvolution_I12_54, commute_D0_5_I12_54,
     closure_D0_FL_I12_54_int_eq_top⟩

/-- `![D_0, F_L, I_{12,54}]` is a rank-$3$ SGGI generating tuple for
$\mathrm{ESL}_5(\mathbb{Z})$. -/
theorem isSGGITuple_D0_FL_I12_54_int : IsSGGITuple ![D0_5, FL_5, I12_54] :=
  isMazurovTriple_D0_FL_I12_54_int.isSGGITuple

/-- $\mathrm{ESL}_5(\mathbb{Z})$ is an SGGI group of minimal rank $3$. -/
theorem isSGGIGroup_esl_fin5_int : IsSGGIGroup (ESL (Fin 5) ℤ) 3 :=
  isMazurovTriple_D0_FL_I12_54_int.isSGGIGroup

/-- **Unconditional generation over $\mathbb{F}_p$**: for every prime $p$ (including $p = 2$ and
$p = 3$), the mod-$p$ reduction of $\{D_0, F_L, I_{12,54}\}$ generates
$\mathrm{ESL}_5(\mathbb{F}_p)$. -/
theorem closure_D0_FL_I12_54_zmod_eq_top (p : ℕ) [Fact p.Prime] :
    Subgroup.closure ({mapESL (Int.castRingHom (ZMod p)) D0_5,
      mapESL (Int.castRingHom (ZMod p)) FL_5,
      mapESL (Int.castRingHom (ZMod p)) I12_54} : Set (ESL (Fin 5) (ZMod p))) = ⊤ := by
  simpa [Set.image_insert_eq] using
    closure_mapESL_eq_top_of_closure_eq_top (by decide : 1 ≤ 5) p closure_D0_FL_I12_54_int_eq_top

/-- For every prime $p$, `(D_0, F_L, I_{12,54})` mod $p$ is a Mazurov triple of type
$(2 \times 2, 2)$ in $\mathrm{ESL}_5(\mathbb{F}_p)$. -/
theorem isMazurovTriple_D0_FL_I12_54_zmod (p : ℕ) [Fact p.Prime] :
    IsMazurovTriple (mapESL (Int.castRingHom (ZMod p)) D0_5)
      (mapESL (Int.castRingHom (ZMod p)) FL_5)
      (mapESL (Int.castRingHom (ZMod p)) I12_54) :=
  isMazurovTriple_iff.mpr
    ⟨isInvolution_mapESL_D0_5 p, isInvolution_mapESL_FL_5 p, isInvolution_mapESL_I12_54 p,
     commute_D0_5_I12_54.map _, closure_D0_FL_I12_54_zmod_eq_top p⟩

/-- For every prime $p$, `![D_0, F_L, I_{12,54}]` mod $p$ is a rank-$3$ SGGI tuple for
$\mathrm{ESL}_5(\mathbb{F}_p)$. -/
theorem isSGGITuple_D0_FL_I12_54_zmod (p : ℕ) [Fact p.Prime] :
    IsSGGITuple ![mapESL (Int.castRingHom (ZMod p)) D0_5,
      mapESL (Int.castRingHom (ZMod p)) FL_5,
      mapESL (Int.castRingHom (ZMod p)) I12_54] :=
  (isMazurovTriple_D0_FL_I12_54_zmod p).isSGGITuple

/-- For every prime $p$, $\mathrm{ESL}_5(\mathbb{F}_p)$ is an SGGI group of minimal rank $3$. -/
theorem isSGGIGroup_esl_fin5_zmod (p : ℕ) [Fact p.Prime] :
    IsSGGIGroup (ESL (Fin 5) (ZMod p)) 3 :=
  (isMazurovTriple_D0_FL_I12_54_zmod p).isSGGIGroup

private theorem peslMk_ne_one_of_offdiag {p : ℕ} [Fact p.Prime] {g : ESL (Fin 5) ℤ}
    {i j : Fin 5} (hij : i ≠ j) (h1 : eslVal g i j = 1 ∨ eslVal g i j = -1) :
    peslMk (mapESL (Int.castRingHom (ZMod p)) g) ≠ 1 := fun hEq ↦ by
  rw [← MonoidHom.mem_ker, ker_peslMk] at hEq
  obtain ⟨r, -, hr⟩ :=
    (mem_center_esl_iff_scalar (by decide : 2 ≤ Fintype.card (Fin 5)) _).mp hEq
  have hij0 := congrFun (congrFun hr i) j
  simp only [eslVal_mapESL, Matrix.map_apply, Matrix.diagonal_apply_ne _ hij] at hij0
  rcases h1 with h | h
  · rw [h, map_one] at hij0; exact one_ne_zero hij0
  · rw [h, map_neg, map_one, neg_eq_zero] at hij0; exact one_ne_zero hij0

/-- Passing to the projective quotient $\mathrm{PESL}_5(\mathbb{F}_p)$ preserves the Mazurov
triple `(D_0, F_L, I_{12,54})` for every prime $p$. -/
theorem isMazurovTriple_pesl_fin5_zmod (p : ℕ) [Fact p.Prime] :
    IsMazurovTriple (peslMk (mapESL (Int.castRingHom (ZMod p)) D0_5))
      (peslMk (mapESL (Int.castRingHom (ZMod p)) FL_5))
      (peslMk (mapESL (Int.castRingHom (ZMod p)) I12_54)) := by
  rcases isMazurovTriple_iff.mp (isMazurovTriple_D0_FL_I12_54_zmod p) with
    ⟨hD, hF, hI, hcomm, hgen⟩
  refine isMazurovTriple_iff.mpr
    ⟨Group.isInvolution_iff.mpr
      ⟨by rw [← map_pow, hD.sq_eq_one, map_one],
       peslMk_ne_one_of_offdiag (by decide : (0 : Fin 5) ≠ 4) (Or.inr (by simp [eslVal_D0_5]))⟩,
     Group.isInvolution_iff.mpr
      ⟨by rw [← map_pow, hF.sq_eq_one, map_one],
       peslMk_ne_one_of_offdiag (by decide : (1 : Fin 5) ≠ 4) (Or.inl (by simp [eslVal_FL_5]))⟩,
     Group.isInvolution_iff.mpr
      ⟨by rw [← map_pow, hI.sq_eq_one, map_one],
       peslMk_ne_one_of_offdiag (by decide : (0 : Fin 5) ≠ 1) (Or.inl (by simp [eslVal_I12_54]))⟩,
     hcomm.map peslMk, ?_⟩
  have hmap := congrArg (Subgroup.map peslMk) hgen
  rw [MonoidHom.map_closure, Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton,
    Subgroup.map_top_of_surjective peslMk peslMk_surjective] at hmap
  exact hmap

/-- For every prime $p$, $\mathrm{PESL}_5(\mathbb{F}_p)$ is an SGGI group of rank $3$ (minimal
for all odd $p$). -/
theorem isSGGIGroup_pesl_fin5_zmod (p : ℕ) [Fact p.Prime] :
    IsSGGIGroup (PESL (Fin 5) (ZMod p)) 3 :=
  (isMazurovTriple_pesl_fin5_zmod p).isSGGIGroup

/-- Dimension-$4$ anti-diagonal involution $D_0^{(4)} \in \mathrm{ESL}_4(\mathbb{Z})$. -/
noncomputable def D0_4 : ESL (Fin 4) ℤ :=
  mkESL (Matrix.of ![![0, 0, 0, -1], ![0, 0, -1, 0], ![0, -1, 0, 0], ![-1, 0, 0, 0]])
    (Or.inl (by decide))

/-- Dimension-$4$ reflection $F_L^{(4)} \in \mathrm{ESL}_4(\mathbb{Z})$ fixing $0$ and reversing
$\{1, 2, 3\}$. -/
noncomputable def FL_4 : ESL (Fin 4) ℤ :=
  mkESL (Matrix.of ![![1, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, 1, 0], ![0, 1, 0, 0]])
    (Or.inr (by decide))

/-- Dimension-$4$ analog $I_{12,43}^{(4)} = I_{12} (D_0 I_{12} D_0) \in
\mathrm{ESL}_4(\mathbb{Z})$. -/
noncomputable def I12_43_4 : ESL (Fin 4) ℤ :=
  mkESL (Matrix.of ![![-1, 1, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 1, -1]])
    (Or.inl (by decide))

@[simp]
theorem eslVal_D0_4 :
    eslVal D0_4 = Matrix.of ![![0, 0, 0, -1], ![0, 0, -1, 0],
      ![0, -1, 0, 0], ![-1, 0, 0, 0]] := by
  simp [D0_4]

@[simp]
theorem eslVal_FL_4 :
    eslVal FL_4 = Matrix.of ![![1, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, 1, 0], ![0, 1, 0, 0]] := by
  simp [FL_4]

@[simp]
theorem eslVal_I12_43_4 :
    eslVal I12_43_4 = Matrix.of ![![-1, 1, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0],
      ![0, 0, 1, -1]] := by
  simp [I12_43_4]

theorem isInvolution_D0_4 : Group.IsInvolution D0_4 :=
  isInvolution_of_offdiag_sq_one (i := 0) (j := 3) (by decide)
    (by simp [eslVal_D0_4]) (by rw [eslVal_D0_4]; decide)

theorem isInvolution_FL_4 : Group.IsInvolution FL_4 :=
  isInvolution_of_offdiag_sq_one (i := 1) (j := 3) (by decide)
    (by simp [eslVal_FL_4]) (by rw [eslVal_FL_4]; decide)

theorem isInvolution_I12_43_4 : Group.IsInvolution I12_43_4 :=
  isInvolution_of_offdiag_sq_one (i := 0) (j := 1) (by decide)
    (by simp [eslVal_I12_43_4]) (by rw [eslVal_I12_43_4]; decide)

theorem commute_D0_4_I12_43_4 : Commute D0_4 I12_43_4 :=
  esl_ext (by simp only [eslVal_mul, eslVal_D0_4, eslVal_I12_43_4]; decide)

/-- **Erratum counterexample for the dimension-$n$ statement in Remark on `I_{12,54}`**: in
dimension $n = 4$ over $\mathbb{F}_3$, the natural analog $\{D_0^{(4)}, F_L^{(4)},
I_{12,43}^{(4)}\}$ preserves the covector line $\pm(1, 1, 1, 1) \in \mathbb{F}_3^4$, whereas
$t_{12}(1)$ does not, so the triple does not generate $\mathrm{ESL}_4(\mathbb{F}_3)$. -/
theorem closure_D0_FL_I12_43_fin4_zmod_three_ne_top :
    Subgroup.closure ({mapESL (Int.castRingHom (ZMod 3)) D0_4,
      mapESL (Int.castRingHom (ZMod 3)) FL_4,
      mapESL (Int.castRingHom (ZMod 3)) I12_43_4} : Set (ESL (Fin 4) (ZMod 3))) ≠ ⊤ :=
  not_top_of_covector_line (![1, 1, 1, 1] : Fin 4 → ZMod 3)
    (by rintro x (rfl | rfl | rfl)
        · right; rw [eslVal_mapESL, eslVal_D0_4]; decide
        · left; rw [eslVal_mapESL, eslVal_FL_4]; decide
        · right; rw [eslVal_mapESL, eslVal_I12_43_4]; decide)
    (eslTransvection (by decide : (0 : Fin 4) ≠ 1) (1 : ZMod 3))
    ⟨by rw [eslVal_eslTransvection]; decide, by rw [eslVal_eslTransvection]; decide⟩

/-- The dimension-$4$ analog $\{D_0^{(4)}, F_L^{(4)}, I_{12,43}^{(4)}\}$ likewise fails to
generate $\mathrm{ESL}_4(\mathbb{Z})$. -/
theorem closure_D0_FL_I12_43_fin4_int_ne_top :
    Subgroup.closure ({D0_4, FL_4, I12_43_4} : Set (ESL (Fin 4) ℤ)) ≠ ⊤ := fun htop ↦ by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h3 := closure_mapESL_eq_top_of_closure_eq_top (by decide : 1 ≤ 4) 3 htop
  rw [Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton] at h3
  exact closure_D0_FL_I12_43_fin4_zmod_three_ne_top h3

end MazurovTriples

end Papers.arxiv_2608_12643

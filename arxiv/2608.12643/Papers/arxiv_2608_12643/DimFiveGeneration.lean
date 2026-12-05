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
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Perfect

import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Tactic.FinCases

/-!
# Dimension-Five and General-Dimension Generating Sets for `ESL_n`

Formalizes the dimension-five and general-dimension generating sets, word identities, minimality
bounds, erratum counterexamples, and sharp repaired theorems of Ruslan Skuratovskii, *"On minimal
involutive generic sets of Extended Special Linear group $ESL_n(\mathbb{F}_p)$"*
(`arXiv:2608.12643`), inside `namespace Papers.arxiv_2608_12643` under standard Lean axioms.

## Source correspondence

* `ESLUMArxivA4fromAnat.tex`:
  * Lines 919–964: `i11_F2`, `i12_F2`, `D0_pos_F2`, `B_F2`, `i11_mul_i12_sq_F2`,
    `i12_mul_i11_sq_F2`, `closure_four_involutions_esl_F2_eq_top`.
  * Lines 977–1017: `M5`, `t12_5`, `M5_pow_five`, `M5_pow_ten`, `closure_M5_t12_eq_top`.
  * Lines 1178–1240 (Proposition 2, `\label{I_{12},D_{1}, F_L}`): `I12_5`, `D1_5`, `FL_5`,
    `P_prop2`, `t41_word_prop2`, `P_prop2_word`, `FL_conj_I12_5`,
    `closure_I12_D1_FL_int_eq_top`, `closure_I12_D1_FL_zmod_eq_top`.
  * Lines 1249–1437 (Theorem `\label{ID0FU}`, Corollary, Remark `\label{FL}`): `D0_5`, `FU_5`,
    `negD0_5`, `I23_5`, `P5_ID0FU`, `t25_word_ID0FU`, `closure_D0_FU_I12_int_eq_top`,
    `t41_word_negD0`, `closure_I12_negD0_FU_int_eq_top`, `FL_5_eq_D0_FU_D0`,
    `closure_I12_D0_FL_eq_closure_I12_D0_FU`.
  * Lines 1475–1538: `I12_dim_F2`, `negD0_dim_F2`, `FU_dim_F2`,
    `closure_I12_negD0_FU_esl_F2_eq_top`.
  * Lines 1543–1561: `word_L1548_ne_t13`, `closure_D1_FU_I12_zmod_three_ne_top`,
    `closure_D1_FU_I12_int_ne_top`, `closure_D1_FU_I12_zmod_eq_top_of_ne_three`.
  * Lines 1565–1590: `P12_dim_F3`, `I12_dim_F3`, `negD0_dim_F3`, `FU_dim_F3`,
    `closure_P12_negD0_FU_esl_F3_ne_top`, `P_cube_F3_ne_neg_t13`,
    `closure_I12_negD0_FU_esl_F3_ne_top_of_even`, `closure_I12_negD0_FU_esl_F3_eq_top_of_odd`.

## Formalization Notes

* Theorem `\label{ID0FU}` (lines 1249–1277): `(D_0 F_U)^5 = -I ≠ I` over `ℤ` (and `𝔽_p`, `p > 2`)
  and `(D_0 F_U)^4 I_{12} (F_U D_0)^4 I_{12}^{-1} ≠ I`; repaired to `(D_0 F_U)^10 = I` and
  `(D_0 F_U)^5 I_{12} (F_U D_0)^5 I_{12}^{-1} = I`.
* Theorem (lines 1543–1561): `{D_1, F_U, I_{12}}` stabilizes `span{(1,2,2,1,1)}` mod 3, so fails
  over `𝔽_3` and `ℤ` (12-letter word `≠ t_{13}`); sharp repair holds for all primes `p ≠ 3`.
* Theorem (lines 1568–1589): `{P_{12}, -D_0, F_U}` fixes `(1,…,1)^T` over `𝔽_3` for all `n ≥ 3`;
  `{I_{12}, -D_0, F_U}` stabilizes `span{(1,2,1,2,…)}` for even `n ≥ 4`, and generates
  `ESL_n(𝔽_3)` for all odd `n ≥ 3`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2608_12643

open Matrix

/-! ### 1. General `ESL_m` Generation Engine, Reduction Surjectivity, and Non-Solvability -/

section GenerationEngine
section MatrixEngine
variable {n : Type*} [DecidableEq n] [Fintype n] {R S : Type*} [CommRing R] [CommRing S]

private theorem slToESL_transvection {i j : n} (hij : i ≠ j) (c : R) :
    slToESL (SpecialLinearGroup.transvection hij c) = eslTransvection hij c :=
  esl_ext (by simp [SpecialLinearGroup.transvection_coe, Matrix.transvection])
private theorem eslTransvection_inv {i j : n} (hij : i ≠ j) (c : R) :
    (eslTransvection hij c)⁻¹ = eslTransvection hij (-c) := by
  rw [← slToESL_transvection, ← map_inv, SpecialLinearGroup.transvection_inv,
    slToESL_transvection]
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
  congr 1; simpa only [commutatorElement_def] using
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
  ext i; rw [eslVal_eslTransvection, Matrix.transvection, Matrix.add_mulVec, Matrix.one_mulVec,
    Pi.add_apply, Matrix.mulVec, dotProduct, Finset.sum_eq_single j]
  · simp only [Pi.single_eq_same, mul_one, Matrix.single_apply]
    by_cases hjb : j = b
    · subst hjb; by_cases hia : i = a <;> simp [hia, Ne.symm]
    · simp [hjb, Ne.symm hjb]
  · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
  · intro hj; exact (hj (Finset.mem_univ j)).elim
private def IsSignedPermMatrix (P : ESL n R) (σ : Equiv.Perm n) (ε : n → R) : Prop :=
  (∀ j, eslVal P *ᵥ Pi.single j 1 = ε j • Pi.single (σ j) 1) ∧ (∀ j, ε j = 1 ∨ ε j = -1)
private theorem isSignedPermMatrix_inv_mulVec {P : ESL n R} {σ : Equiv.Perm n} {ε : n → R}
    (hP : IsSignedPermMatrix P σ ε) (j : n) :
    eslVal P⁻¹ *ᵥ Pi.single (σ j) 1 = ε j • Pi.single j 1 := by
  have h1 := congrArg (fun v ↦ ε j • (eslVal P⁻¹ *ᵥ v)) (hP.1 j)
  rw [Matrix.mulVec_mulVec, ← eslVal_mul, inv_mul_cancel, eslVal_one, Matrix.one_mulVec,
    Matrix.mulVec_smul, smul_smul] at h1
  have hsq : ε j * ε j = 1 := by rcases hP.2 j with h | h <;> simp [h]
  rw [hsq, one_smul] at h1; exact h1.symm
private theorem conj_eslTransvection_of_isSignedPermMatrix {P : ESL n R} {σ : Equiv.Perm n}
    {ε : n → R} (hP : IsSignedPermMatrix P σ ε) {a b : n} (hab : a ≠ b) (c : R) :
    P * eslTransvection hab c * P⁻¹ = eslTransvection (σ.injective.ne hab) (ε a * ε b * c) := by
  apply esl_eq_of_mulVec_single; intro k; obtain ⟨j, rfl⟩ := σ.surjective k
  rw [eslVal_mul, eslVal_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    isSignedPermMatrix_inv_mulVec hP j, Matrix.mulVec_smul, Matrix.mulVec_smul,
    eslTransvection_mulVec_single, eslTransvection_mulVec_single]
  have hsq : ε j * ε j = 1 := by rcases hP.2 j with h | h <;> simp [h]
  by_cases hjb : j = b
  · subst hjb; simp only [↓reduceIte, Matrix.mulVec_add, Matrix.mulVec_smul, hP.1, smul_add,
      smul_smul, hsq, one_smul]; congr 2; ring
  · simp [hjb, σ.injective.ne hjb, hP.1, smul_smul, hsq]
private theorem isSignedPermMatrix_mapESL (f : R →+* S) {P : ESL n R}
    {σ : Equiv.Perm n} {ε : n → R} (hP : IsSignedPermMatrix P σ ε) :
    IsSignedPermMatrix (mapESL f P) σ (fun j ↦ f (ε j)) := by
  refine ⟨fun j ↦ funext fun i ↦ ?_,
    fun j ↦ by rcases hP.2 j with h | h <;> [left; right] <;> simp [h]⟩
  have hij := congrArg f (congrFun (hP.1 j) i)
  by_cases h : i = σ j <;>
    (simp [Matrix.mulVec_single, h] at hij;
      simpa [eslVal_mapESL, Matrix.mulVec_single, h] using hij)
private theorem all_unit_transvections_of_step_and_transitive {H : Subgroup (ESL n R)}
    {P : ESL n R} {σ : Equiv.Perm n} {ε : n → R} (hPmem : P ∈ H) (hP : IsSignedPermMatrix P σ ε)
    (htrans : ∀ x y : n, ∃ k : ℕ, σ^[k] x = y) {a : n} (ha : a ≠ σ a)
    (ht : eslTransvection ha 1 ∈ H) : ∀ {u v : n} (huv : u ≠ v), eslTransvection huv 1 ∈ H := by
  have hstep : ∀ {u v : n} (huv : u ≠ v), eslTransvection huv 1 ∈ H →
      eslTransvection (σ.injective.ne huv) 1 ∈ H := fun {u v} huv hmem ↦ by
    have hconj := H.mul_mem (H.mul_mem hPmem hmem) (H.inv_mem hPmem)
    rw [conj_eslTransvection_of_isSignedPermMatrix hP huv 1, mul_one] at hconj
    rcases (by rcases hP.2 u with h | h <;> rcases hP.2 v with h' | h' <;> simp [h, h'] :
        ε u * ε v = 1 ∨ ε u * ε v = -1) with hs | hs
    · simpa [hs] using hconj
    · simpa [hs, eslTransvection_inv] using H.inv_mem hconj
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
private theorem closure_eq_top_of_int_gen {S : Set (ESL n ℤ)} (P : ESL n ℤ) (σ : Equiv.Perm n)
    (ε : n → ℤ) (hPmem : P ∈ Subgroup.closure S) (hP : IsSignedPermMatrix P σ ε)
    (htrans : ∀ x y : n, ∃ k : ℕ, σ^[k] x = y) {a : n} (ha : a ≠ σ a)
    (ht : eslTransvection ha 1 ∈ Subgroup.closure S) (g : ESL n ℤ) (hg : g ∈ S)
    (hdet : (eslVal g).det = -1) : Subgroup.closure S = ⊤ :=
  closure_eq_top_of_slSubgroupESL_le_of_det_eq_neg_one
    (slSubgroupESL_le_of_all_unit_transvections_int <|
      all_unit_transvections_of_step_and_transitive hPmem hP htrans ha ht) hg hdet
end MatrixEngine

/-- Modulo any prime $p$, the reduction homomorphism
`mapESL (Int.castRingHom (ZMod p)) : ESL (Fin m) ℤ →* ESL (Fin m) (ZMod p)` is surjective for all
$m \ge 1$. -/
theorem surjective_mapESL_zmod {m : ℕ} (hm : 1 ≤ m) (p : ℕ) [Fact p.Prime] :
    Function.Surjective (mapESL (n := Fin m) (Int.castRingHom (ZMod p))) := by
  rw [← MonoidHom.range_eq_top]
  let f := Int.castRingHom (ZMod p)
  have hsl : slSubgroupESL (n := Fin m) (R := ZMod p) ≤ (mapESL (n := Fin m) f).range :=
    slSubgroupESL_le_of_all_unit_transvections_zmod fun huv ↦
      ⟨eslTransvection huv (1 : ℤ), by simp [mapESL_eslTransvection]⟩
  have hdiag : elemDiagESL (n := Fin m) (R := ZMod p) ⟨0, hm⟩ ∈
      (mapESL (n := Fin m) f).range := by
    refine ⟨elemDiagESL (n := Fin m) (R := ℤ) ⟨0, hm⟩, esl_ext ?_⟩; ext i j
    simp only [eslVal_mapESL, Matrix.map_apply, eslVal_elemDiagESL, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; by_cases hi : i = ⟨0, hm⟩ <;> simp [hi]
    · simp [hij]
  rw [← Subgroup.closure_eq (mapESL (n := Fin m) f).range]
  exact closure_eq_top_of_slSubgroupESL_le_of_det_eq_neg_one
    (by rw [Subgroup.closure_eq]; exact hsl) hdiag
    (det_elemDiagESL (n := Fin m) (R := ZMod p) ⟨0, hm⟩)

/-- Any generating set of `ESL (Fin m) ℤ` ($m \ge 1$) maps onto a generating set of
`ESL (Fin m) (ZMod p)` under reduction modulo any prime $p$. -/
theorem closure_mapESL_eq_top_of_closure_eq_top {m : ℕ} (hm : 1 ≤ m) (p : ℕ) [Fact p.Prime]
    {S : Set (ESL (Fin m) ℤ)} (hS : Subgroup.closure S = ⊤) :
    Subgroup.closure (mapESL (Int.castRingHom (ZMod p)) '' S) = ⊤ := by
  rw [← MonoidHom.map_closure, hS,
    Subgroup.map_top_of_surjective _ (surjective_mapESL_zmod hm p)]

/-- For every $m \ge 3$ and every prime $p$, `ESL (Fin m) (ZMod p)` is not solvable (because its
subgroup `SL (Fin m) (ZMod p)` is perfect and nontrivial). -/
theorem not_isSolvable_esl_zmod {m : ℕ} (hm : 3 ≤ m) (p : ℕ) [Fact p.Prime] :
    ¬ Group.IsSolvable (ESL (Fin m) (ZMod p)) := fun hsolv ↦ by
  have hperf : commutator (SpecialLinearGroup (Fin m) (ZMod p)) = ⊤ :=
    SpecialLinearGroup.commutator_eq_top_of_three_le_card (by simpa using hm)
  have hmap : ∀ k : ℕ, (Subgroup.derivedSeries (SpecialLinearGroup (Fin m) (ZMod p)) k).map
      slToESL ≤ Subgroup.derivedSeries (ESL (Fin m) (ZMod p)) k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Subgroup.derivedSeries_succ, Subgroup.derivedSeries_succ, Subgroup.map_commutator]
      exact Subgroup.commutator_mono ih ih
  have htop : ∀ k : ℕ, Subgroup.derivedSeries (SpecialLinearGroup (Fin m) (ZMod p)) k = ⊤ :=
    fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih => rw [Subgroup.derivedSeries_succ, ih]; exact hperf
  obtain ⟨k, hk⟩ := hsolv.solvable
  let t := SpecialLinearGroup.transvection
    (show (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ by simp) (1 : ZMod p)
  have ht_mem : slToESL t ∈ Subgroup.derivedSeries (ESL (Fin m) (ZMod p)) k :=
    hmap k ⟨t, by rw [htop k]; trivial, rfl⟩
  rw [hk, Subgroup.mem_bot] at ht_mem
  have ht1 : t = 1 := slToESL_injective (by simpa using ht_mem)
  have h01 := congrFun (congrFun (congrArg Subtype.val ht1) ⟨0, by omega⟩) ⟨1, by omega⟩
  simp [t, SpecialLinearGroup.transvection_coe] at h01

/-- For every $m \ge 3$, `ESL (Fin m) ℤ` is not solvable (since it surjects onto the non-solvable
group `ESL (Fin m) (ZMod 2)`). -/
theorem not_isSolvable_esl_int {m : ℕ} (hm : 3 ≤ m) :
    ¬ Group.IsSolvable (ESL (Fin m) ℤ) := fun _ ↦ by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact not_isSolvable_esl_zmod hm 2
    (Group.isSolvable_of_surjective (surjective_mapESL_zmod (by omega : 1 ≤ m) 2))
/-- For every $m \ge 3$ and every prime $p$, no pair of involutions generates
`ESL (Fin m) (ZMod p)`. -/
theorem not_closure_pair_involutions_esl_zmod {m : ℕ} (hm : 3 ≤ m) (p : ℕ) [Fact p.Prime]
    {a b : ESL (Fin m) (ZMod p)} (ha : Group.IsInvolution a) (hb : Group.IsInvolution b) :
    Subgroup.closure ({a, b} : Set (ESL (Fin m) (ZMod p))) ≠ ⊤ :=
  Group.not_closure_pair_involutions_eq_top_of_not_isSolvable
    (not_isSolvable_esl_zmod hm p) ha.sq_eq_one hb.sq_eq_one
/-- For every $m \ge 3$, no pair of involutions generates `ESL (Fin m) ℤ`. -/
theorem not_closure_pair_involutions_esl_int {m : ℕ} (hm : 3 ≤ m)
    {a b : ESL (Fin m) ℤ} (ha : Group.IsInvolution a) (hb : Group.IsInvolution b) :
    Subgroup.closure ({a, b} : Set (ESL (Fin m) ℤ)) ≠ ⊤ :=
  Group.not_closure_pair_involutions_eq_top_of_not_isSolvable
    (not_isSolvable_esl_int hm) ha.sq_eq_one hb.sq_eq_one
/-- For every $m \ge 3$, `ESL (Fin m) ℤ` is not cyclic. -/
theorem not_zpowers_eq_top_esl_int {m : ℕ} (hm : 3 ≤ m) (g : ESL (Fin m) ℤ) :
    Subgroup.zpowers g ≠ ⊤ := fun htop ↦
  not_isSolvable_esl_int hm <| Group.isSolvable_of_comm fun x y ↦ by
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (htop ▸ (trivial : x ∈ ⊤))
    obtain ⟨l, rfl⟩ := Subgroup.mem_zpowers_iff.mp (htop ▸ (trivial : y ∈ ⊤))
    rw [← _root_.zpow_add, add_comm, _root_.zpow_add]
private def cyclePerm (m : ℕ) [NeZero m] : Equiv.Perm (Fin m) where
  toFun j := ⟨(j.1 + 1) % m, Nat.mod_lt _ (NeZero.pos m)⟩
  invFun j := ⟨(j.1 + (m - 1)) % m, Nat.mod_lt _ (NeZero.pos m)⟩
  left_inv j := by
    ext; have hm := NeZero.pos m; have hj := j.2; simp only [Nat.mod_add_mod]
    rw [show j.1 + 1 + (m - 1) = j.1 + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  right_inv j := by
    ext; have hm := NeZero.pos m; have hj := j.2; simp only [Nat.mod_add_mod]
    rw [show j.1 + (m - 1) + 1 = j.1 + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
private theorem cyclePerm_transitive (m : ℕ) [NeZero m] :
    ∀ x y : Fin m, ∃ k : ℕ, (cyclePerm m)^[k] x = y := by
  have hval : ∀ (k : ℕ) (x : Fin m), ((cyclePerm m)^[k] x).1 = (x.1 + k) % m := fun k x ↦ by
    induction k with
    | zero => simp [Nat.mod_eq_of_lt x.2]
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      change (((cyclePerm m)^[k] x).1 + 1) % m = (x.1 + (k + 1)) % m
      rw [ih, Nat.mod_add_mod, add_assoc]
  intro x y; refine ⟨(y.1 + m - x.1) % m, Fin.ext ?_⟩; rw [hval, Nat.add_mod_mod]
  have hm := NeZero.pos m; have hx := x.2; have hy := y.2
  rw [show x.1 + (y.1 + m - x.1) = y.1 + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hy]
private def antiDiagPerm (m : ℕ) : Equiv.Perm (Fin m) :=
  ⟨fun i ↦ ⟨m - 1 - i.1, by omega⟩, fun i ↦ ⟨m - 1 - i.1, by omega⟩,
   fun i ↦ by ext; simp only; omega, fun i ↦ by ext; simp only; omega⟩
private def upperFlipPerm (m : ℕ) : Equiv.Perm (Fin m) :=
  let f : Fin m → Fin m := fun i ↦ if h : i.1 < m - 1 then ⟨m - 2 - i.1, by omega⟩ else i
  have hf : ∀ i, f (f i) = i := fun i ↦ by
    ext; dsimp only [f]; by_cases h : i.1 < m - 1
    · simp only [h, show m - 2 - i.1 < m - 1 by omega, ↓reduceDIte]; omega
    · simp only [h, ↓reduceDIte]
  ⟨f, f, hf, hf⟩
section PermESL
variable {m : ℕ} {R : Type*} [CommRing R]
private noncomputable def permESL (σ : Equiv.Perm (Fin m)) : ESL (Fin m) R :=
  mkESL (σ.permMatrix R) <| by
    rw [Matrix.det_permutation]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> [left; right] <;> simp [h]
private theorem permESL_mulVec (σ : Equiv.Perm (Fin m)) (v : Fin m → R) :
    eslVal (permESL (R := R) σ) *ᵥ v = v ∘ σ := by simp [permESL, Matrix.permMatrix_mulVec]
private theorem eslVal_permESL (σ : Equiv.Perm (Fin m)) (i j : Fin m) :
    eslVal (permESL (R := R) σ) i j = if σ i = j then 1 else 0 := by
  simpa [Matrix.mulVec_single, Pi.single_apply, eq_comm] using
    congrFun (permESL_mulVec (R := R) σ (Pi.single j (1 : R))) i
private theorem permESL_mul (σ τ : Equiv.Perm (Fin m)) :
    permESL (R := R) σ * permESL (R := R) τ = permESL (R := R) (τ * σ) :=
  esl_ext (by simp [permESL, Matrix.permMatrix_mul])
private theorem isInvolution_permESL_of_involution [Nontrivial R] {σ : Equiv.Perm (Fin m)}
    (hσ : ∀ i, σ (σ i) = i) {i0 : Fin m} (h0 : σ i0 ≠ i0) :
    Group.IsInvolution (permESL (R := R) σ) := by
  rw [Group.isInvolution_iff]; refine ⟨?_, fun h ↦ ?_⟩
  · rw [sq, permESL_mul]; apply esl_ext
    have h1 : σ * σ = 1 := by ext i; exact congrArg Fin.val (hσ i)
    simp [permESL, h1]
  · have h00 := congrFun (congrFun (congrArg eslVal h) i0) i0
    rw [eslVal_permESL, eslVal_one, Matrix.one_apply_eq] at h00; simp [h0] at h00
private theorem isInvolution_antiDiag (hm : 3 ≤ m) [Nontrivial R] :
    Group.IsInvolution (permESL (R := R) (antiDiagPerm m)) :=
  isInvolution_permESL_of_involution (fun i ↦ (antiDiagPerm m).left_inv i)
    (i0 := ⟨0, by omega⟩) fun h ↦ by
      have := congrArg Fin.val h; dsimp [antiDiagPerm] at this; omega
private theorem isInvolution_upperFlip (hm : 3 ≤ m) [Nontrivial R] :
    Group.IsInvolution (permESL (R := R) (upperFlipPerm m)) :=
  isInvolution_permESL_of_involution (fun i ↦ (upperFlipPerm m).left_inv i)
    (i0 := ⟨0, by omega⟩) fun h ↦ by
      have := congrArg Fin.val h; dsimp [upperFlipPerm] at this
      simp [show (0 : ℕ) < m - 1 by omega] at this; omega
private theorem antiDiag_mul_upperFlip_eq [NeZero m] :
    permESL (R := R) (antiDiagPerm m) * permESL (R := R) (upperFlipPerm m) =
      permESL (R := R) (cyclePerm m).symm := by
  rw [permESL_mul]; congr 1; ext i; have hm := NeZero.pos m; have hi := i.2
  change (upperFlipPerm m (antiDiagPerm m i)).1 = ((cyclePerm m).symm i).1
  dsimp only [upperFlipPerm, antiDiagPerm, cyclePerm, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
  split_ifs with hlt
  · rw [show i.1 + (m - 1) = (i.1 - 1) + m by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]; dsimp only; omega
  · simp [show i.1 = 0 by omega, Nat.mod_eq_of_lt (by omega : m - 1 < m)]
private theorem antiDiag_mul_upperFlip_isSignedPerm [NeZero m] :
    IsSignedPermMatrix
      (permESL (R := R) (antiDiagPerm m) * permESL (R := R) (upperFlipPerm m))
      (cyclePerm m) (fun _ ↦ 1) := by
  rw [antiDiag_mul_upperFlip_eq]
  refine ⟨fun j ↦ funext fun i ↦ ?_, fun _ ↦ Or.inl rfl⟩
  rw [permESL_mulVec]; simp [Pi.single_apply, Equiv.symm_apply_eq]
end PermESL
private theorem isInvolution_of_offdiag_sq_one {m : ℕ} {g : ESL (Fin m) ℤ} {i j : Fin m}
    (hij : i ≠ j) (hne : eslVal g i j ≠ 0) (hsq : eslVal g ^ 2 = 1) : Group.IsInvolution g := by
  rw [Group.isInvolution_iff]
  refine ⟨esl_ext (by rwa [eslVal_pow, eslVal_one]), fun h ↦ hne ?_⟩
  have := congrFun (congrFun (congrArg eslVal h) i) j
  rwa [eslVal_one, Matrix.one_apply_ne hij] at this
private theorem isInvolution_mapESL_of_offdiag {m : ℕ} {g : ESL (Fin m) ℤ}
    (hg : Group.IsInvolution g) {i j : Fin m} (hij : i ≠ j)
    (hent : eslVal g i j = 1 ∨ eslVal g i j = -1) (p : ℕ) [Fact p.Prime] :
    Group.IsInvolution (mapESL (Int.castRingHom (ZMod p)) g) := by
  rw [Group.isInvolution_iff]
  refine ⟨by rw [← map_pow, hg.sq_eq_one, map_one], fun h ↦ ?_⟩
  have h' := congrFun (congrFun (congrArg eslVal h) i) j
  rw [eslVal_mapESL, Matrix.map_apply, eslVal_one, Matrix.one_apply_ne hij] at h'
  rcases hent with he | he <;> simp [he] at h'
private theorem inv_eq_self_of_isInvolution {G : Type*} [Group G] {g : G}
    (hg : Group.IsInvolution g) : g⁻¹ = g := hg.inv_eq
private theorem trans_symm_of_trans {α : Type*} {σ : Equiv.Perm α}
    (ht : ∀ x y : α, ∃ k : ℕ, σ^[k] x = y) :
    ∀ x y : α, ∃ k : ℕ, σ.symm^[k] x = y := fun x y ↦ by
  obtain ⟨k, hk⟩ := ht y x
  exact ⟨k, by rw [← hk]; exact Function.LeftInverse.iterate (fun z ↦ σ.symm_apply_apply z) k y⟩
private theorem mem_closure_mul_of_three {G : Type*} [Group G] {a b c : G}
    {H : Subgroup G} (ha : a ∈ H) (hb : b ∈ H) (hc : c ∈ H) (l : List (Fin 3)) :
    (l.map fun i ↦ match i with | 0 => a | 1 => b | 2 => c).prod ∈ H :=
  H.list_prod_mem fun _ hx ↦ by
    rcases List.mem_map.mp hx with ⟨i, -, rfl⟩; fin_cases i <;> assumption
private theorem transitive_of_fin {m : ℕ} {σ : Equiv.Perm (Fin m)}
    (h : ∀ x y : Fin m, ∃ k : Fin m, σ^[k.1] x = y) :
    ∀ x y : Fin m, ∃ k : ℕ, σ^[k] x = y := fun x y ↦ let ⟨k, hk⟩ := h x y; ⟨k.1, hk⟩
end GenerationEngine

/-! ### 2. Minimal Two-Element Generating Set `⟨M_5, t_12⟩` of `ESL_5(ℤ)` -/

section LemmaM5
/-- The signed 5-cycle generator $M_5 \in \mathrm{ESL}_5(\mathbb{Z})$ of order $10$ and
determinant $-1$. -/
noncomputable def M5 : ESL (Fin 5) ℤ := elemDiagESL 0 * permESL (cyclePerm 5).symm
@[simp] theorem eslVal_M5 :
    eslVal M5 = Matrix.of ![![0, 0, 0, 0, -1], ![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0],
      ![0, 0, 1, 0, 0], ![0, 0, 0, 1, 0]] := by
  ext i j; rw [M5, eslVal_mul, eslVal_elemDiagESL, Matrix.diagonal_mul, eslVal_permESL]
  fin_cases i <;> fin_cases j <;> decide
/-- The elementary transvection $t_{12} \in \mathrm{ESL}_5(\mathbb{Z})$. -/
def t12_5 : ESL (Fin 5) ℤ := eslTransvection (by decide : (0 : Fin 5) ≠ 1) 1
theorem M5_pow_five : M5 ^ 5 = negOneESL :=
  esl_ext (by simp only [eslVal_pow, eslVal_M5, eslVal_negOneESL]; decide)
theorem M5_pow_ten : M5 ^ 10 = 1 := by
  rw [show (10 : ℕ) = 5 * 2 from rfl, pow_mul, M5_pow_five, negOneESL_sq]
theorem det_M5 : (eslVal M5).det = -1 := by
  have h5 : (eslVal M5).det ^ 5 = -1 := by
    rw [← Matrix.det_pow, ← eslVal_pow, M5_pow_five, eslVal_negOneESL, Matrix.det_neg,
      Matrix.det_one]; decide
  rcases eslVal_det_eq_one_or_neg_one M5 with h | h
  · rw [h] at h5; norm_num at h5
  · exact h
/-- **Lemma (Section "The case `n = 5`")**: `{M_5, t_12}` generates `ESL (Fin 5) ℤ`. -/
theorem closure_M5_t12_eq_top : Subgroup.closure ({M5, t12_5} : Set (ESL (Fin 5) ℤ)) = ⊤ :=
  closure_eq_top_of_int_gen M5 (cyclePerm 5) ![1, 1, 1, 1, -1]
    (Subgroup.subset_closure (by simp))
    ⟨fun j ↦ by rw [eslVal_M5]; fin_cases j <;> decide, fun j ↦ by fin_cases j <;> simp⟩
    (cyclePerm_transitive 5) (by decide : (0 : Fin 5) ≠ cyclePerm 5 0)
    (by rw [show eslTransvection (by decide : (0 : Fin 5) ≠ cyclePerm 5 0) (1 : ℤ) = t12_5 from
          esl_ext rfl]; exact Subgroup.subset_closure (by simp)) M5 (by simp) det_M5
/-- Minimality of the two-generator set `{M_5, t_12}`: `ESL (Fin 5) ℤ` is not cyclic. -/
theorem not_zpowers_eq_top_esl_five_int (g : ESL (Fin 5) ℤ) : Subgroup.zpowers g ≠ ⊤ :=
  not_zpowers_eq_top_esl_int (by decide : 3 ≤ 5) g
end LemmaM5

/-! ### 3. Four-Involution Generating Set `{i_11, i_12, D_0, B}` for `ESL_n(𝔽₂)` (`n ≥ 3`) -/

section PropFourInvolutionsF2
/-- Involution $i_{11} = t_{12} \in \mathrm{ESL}_m(\mathbb{F}_2)$ for $m \ge 3$. -/
def i11_F2 (m : ℕ) (hm : 3 ≤ m) : ESL (Fin m) (ZMod 2) :=
  eslTransvection (show (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ by simp) 1
/-- Involution $i_{12} = t_{23} \in \mathrm{ESL}_m(\mathbb{F}_2)$ for $m \ge 3$. -/
def i12_F2 (m : ℕ) (hm : 3 ≤ m) : ESL (Fin m) (ZMod 2) :=
  eslTransvection (show (⟨1, by omega⟩ : Fin m) ≠ ⟨2, by omega⟩ by simp) 1
/-- Anti-diagonal involution $D_0 \in \mathrm{ESL}_m(\mathbb{F}_2)$ (with $+1$ on the
anti-diagonal). -/
noncomputable def D0_pos_F2 (m : ℕ) : ESL (Fin m) (ZMod 2) := permESL (antiDiagPerm m)
/-- Involution $B \in \mathrm{ESL}_m(\mathbb{F}_2)$ reversing $\{0, \dots, m - 2\}$ and fixing
$m - 1$. -/
noncomputable def B_F2 (m : ℕ) : ESL (Fin m) (ZMod 2) := permESL (upperFlipPerm m)
private theorem isInvolution_eslTransvection_F2 {m : ℕ} {a b : Fin m} (hab : a ≠ b) :
    Group.IsInvolution (eslTransvection (R := ZMod 2) hab 1) := by
  rw [Group.isInvolution_iff]
  refine ⟨by
    rw [eslTransvection_pow, show (2 : ℕ) • (1 : ZMod 2) = 0 by decide]
    exact esl_ext (by simp [Matrix.transvection]), fun h ↦ ?_⟩
  have := congrFun (congrFun (congrArg eslVal h) a) b; simp [Matrix.transvection, hab] at this
theorem isInvolution_i11_F2 {m : ℕ} (hm : 3 ≤ m) : Group.IsInvolution (i11_F2 m hm) :=
  isInvolution_eslTransvection_F2 _
theorem isInvolution_i12_F2 {m : ℕ} (hm : 3 ≤ m) : Group.IsInvolution (i12_F2 m hm) :=
  isInvolution_eslTransvection_F2 _
theorem isInvolution_D0_pos_F2 {m : ℕ} (hm : 3 ≤ m) : Group.IsInvolution (D0_pos_F2 m) :=
  isInvolution_antiDiag hm
theorem isInvolution_B_F2 {m : ℕ} (hm : 3 ≤ m) : Group.IsInvolution (B_F2 m) :=
  isInvolution_upperFlip hm
/-- Over $\mathbb{F}_2$, $(i_{11} i_{12})^2 = t_{13}$ for every $m \ge 3$. -/
theorem i11_mul_i12_sq_F2 {m : ℕ} (hm : 3 ≤ m) :
    (i11_F2 m hm * i12_F2 m hm) ^ 2 =
      eslTransvection (show (⟨0, by omega⟩ : Fin m) ≠ ⟨2, by omega⟩ by simp) 1 := by
  have hcomm := eslTransvection_commutator (R := ZMod 2)
    (show (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ by simp)
    (show (⟨1, by omega⟩ : Fin m) ≠ ⟨2, by omega⟩ by simp)
    (show (⟨0, by omega⟩ : Fin m) ≠ ⟨2, by omega⟩ by simp) 1 1
  rw [one_mul] at hcomm
  change i11_F2 m hm * i12_F2 m hm * (i11_F2 m hm)⁻¹ * (i12_F2 m hm)⁻¹ = _ at hcomm
  rw [inv_eq_self_of_isInvolution (isInvolution_i11_F2 hm),
    inv_eq_self_of_isInvolution (isInvolution_i12_F2 hm)] at hcomm
  simpa [sq, mul_assoc] using hcomm
/-- Over $\mathbb{F}_2$, $(i_{12} i_{11})^2 = t_{13}$ for every $m \ge 3$. -/
theorem i12_mul_i11_sq_F2 {m : ℕ} (hm : 3 ≤ m) :
    (i12_F2 m hm * i11_F2 m hm) ^ 2 =
      eslTransvection (show (⟨0, by omega⟩ : Fin m) ≠ ⟨2, by omega⟩ by simp) 1 := by
  have h := congrArg Inv.inv (i11_mul_i12_sq_F2 hm)
  rw [eslTransvection_inv, show (-1 : ZMod 2) = 1 by decide] at h
  simpa [sq, _root_.mul_inv_rev, inv_eq_self_of_isInvolution (isInvolution_i11_F2 hm),
    inv_eq_self_of_isInvolution (isInvolution_i12_F2 hm), mul_assoc] using h
/-- **Proposition (4-involution generating set of `ESL_n(𝔽₂)`)**: for every $m \ge 3$, the four
involutions $\{i_{11}, i_{12}, D_0, B\}$ generate `ESL (Fin m) (ZMod 2)`. -/
theorem closure_four_involutions_esl_F2_eq_top {m : ℕ} (hm : 3 ≤ m) :
    Subgroup.closure ({i11_F2 m hm, i12_F2 m hm, D0_pos_F2 m, B_F2 m} :
      Set (ESL (Fin m) (ZMod 2))) = ⊤ := by
  have : NeZero m := ⟨by omega⟩
  set S : Set (ESL (Fin m) (ZMod 2)) := {i11_F2 m hm, i12_F2 m hm, D0_pos_F2 m, B_F2 m}
  have hCmem : D0_pos_F2 m * B_F2 m ∈ Subgroup.closure S :=
    Subgroup.mul_mem _ (Subgroup.subset_closure (by simp [S]))
      (Subgroup.subset_closure (by simp [S]))
  have hc0 : cyclePerm m ⟨0, by omega⟩ = ⟨1, by omega⟩ :=
    Fin.ext (Nat.mod_eq_of_lt (by omega : 1 < m))
  have h01 : (⟨0, by omega⟩ : Fin m) ≠ cyclePerm m ⟨0, by omega⟩ := by rw [hc0]; simp
  have htmem : eslTransvection h01 (1 : ZMod 2) ∈ Subgroup.closure S := by
    rw [show eslTransvection h01 (1 : ZMod 2) = i11_F2 m hm from
      esl_ext (by simp only [i11_F2, eslVal_eslTransvection, hc0])]
    exact Subgroup.subset_closure (by simp [S])
  have hsl := slSubgroupESL_le_of_all_unit_transvections_zmod <|
    all_unit_transvections_of_step_and_transitive hCmem
      (antiDiag_mul_upperFlip_isSignedPerm (m := m) (R := ZMod 2))
      (cyclePerm_transitive m) h01 htmem
  rw [slSubgroupESL_zmod_two_eq_top] at hsl; exact top_unique hsl
/-- Specialization to $m = 5$: `{i_11, i_12, D_0, B}` generates `ESL (Fin 5) (ZMod 2)`. -/
theorem closure_four_involutions_esl_five_F2_eq_top :
    Subgroup.closure ({i11_F2 5 (by decide), i12_F2 5 (by decide),
      D0_pos_F2 5, B_F2 5} : Set (ESL (Fin 5) (ZMod 2))) = ⊤ :=
  closure_four_involutions_esl_F2_eq_top (by decide : 3 ≤ 5)
end PropFourInvolutionsF2

/-! ### 4. Proposition 2 (`{I_12, D_1, F_L}` for `ESL_5(ℤ)` and `ESL_5(𝔽_p)`) -/

section Prop2
private def permFL5 : Equiv.Perm (Fin 5) :=
  ⟨![0, 4, 3, 2, 1], ![0, 4, 3, 2, 1], by decide, by decide⟩
private def permProp2 : Equiv.Perm (Fin 5) :=
  ⟨![2, 4, 1, 0, 3], ![3, 2, 0, 4, 1], by decide, by decide⟩
/-- Involution $I_{12} \in \mathrm{ESL}_5(\mathbb{Z})$. -/
noncomputable def I12_5 : ESL (Fin 5) ℤ :=
  elemDiagESL 0 * eslTransvection (by decide : (0 : Fin 5) ≠ 1) (-1)
@[simp] theorem eslVal_I12_5 :
    eslVal I12_5 = Matrix.of ![![-1, 1, 0, 0, 0], ![0, 1, 0, 0, 0], ![0, 0, 1, 0, 0],
      ![0, 0, 0, 1, 0], ![0, 0, 0, 0, 1]] := by
  ext i j; rw [I12_5, eslVal_mul, eslVal_elemDiagESL, Matrix.diagonal_mul, eslVal_eslTransvection]
  fin_cases i <;> fin_cases j <;> decide
/-- Involution $D_1 \in \mathrm{ESL}_5(\mathbb{Z})$ with alternating anti-diagonal signs
$(-1, 1, -1, 1, -1)$. -/
noncomputable def D1_5 : ESL (Fin 5) ℤ :=
  elemDiagESL 0 * elemDiagESL 2 * elemDiagESL 4 * permESL (antiDiagPerm 5)
@[simp] theorem eslVal_D1_5 :
    eslVal D1_5 = Matrix.of ![![0, 0, 0, 0, -1], ![0, 0, 0, 1, 0], ![0, 0, -1, 0, 0],
      ![0, 1, 0, 0, 0], ![-1, 0, 0, 0, 0]] := by
  ext i j; simp only [D1_5, eslVal_mul, eslVal_elemDiagESL, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul, eslVal_permESL]; fin_cases i <;> fin_cases j <;> decide
/-- Involution $F_L \in \mathrm{ESL}_5(\mathbb{Z})$ fixing index $0$ and reversing $\{1,2,3,4\}$.
-/
noncomputable def FL_5 : ESL (Fin 5) ℤ := permESL permFL5
@[simp] theorem eslVal_FL_5 :
    eslVal FL_5 = Matrix.of ![![1, 0, 0, 0, 0], ![0, 0, 0, 0, 1], ![0, 0, 0, 1, 0],
      ![0, 0, 1, 0, 0], ![0, 1, 0, 0, 0]] := by
  ext i j; rw [FL_5, eslVal_permESL]; fin_cases i <;> fin_cases j <;> decide
/-- The 5-cycle permutation matrix $P \in \mathrm{ESL}_5(\mathbb{Z})$ constructed in the proof of
Proposition 2. -/
noncomputable def P_prop2 : ESL (Fin 5) ℤ := permESL permProp2.symm
@[simp] theorem eslVal_P_prop2 :
    eslVal P_prop2 = Matrix.of ![![0, 0, 0, 1, 0], ![0, 0, 1, 0, 0], ![1, 0, 0, 0, 0],
      ![0, 0, 0, 0, 1], ![0, 1, 0, 0, 0]] := by
  ext i j; rw [P_prop2, eslVal_permESL]; fin_cases i <;> fin_cases j <;> decide
theorem isInvolution_I12_5 : Group.IsInvolution I12_5 :=
  isInvolution_of_offdiag_sq_one (i := 0) (j := 1) (by decide)
    (by simp [eslVal_I12_5]) (by rw [eslVal_I12_5]; decide)
theorem isInvolution_D1_5 : Group.IsInvolution D1_5 :=
  isInvolution_of_offdiag_sq_one (i := 0) (j := 4) (by decide)
    (by simp [eslVal_D1_5]) (by rw [eslVal_D1_5]; decide)
theorem isInvolution_FL_5 : Group.IsInvolution FL_5 :=
  isInvolution_of_offdiag_sq_one (i := 1) (j := 4) (by decide)
    (by simp [eslVal_FL_5]) (by rw [eslVal_FL_5]; decide)
theorem isInvolution_mapESL_I12_5 (p : ℕ) [Fact p.Prime] :
    Group.IsInvolution (mapESL (Int.castRingHom (ZMod p)) I12_5) :=
  isInvolution_mapESL_of_offdiag isInvolution_I12_5 (by decide : (0 : Fin 5) ≠ 1)
    (Or.inl (by simp [eslVal_I12_5])) p
theorem isInvolution_mapESL_D1_5 (p : ℕ) [Fact p.Prime] :
    Group.IsInvolution (mapESL (Int.castRingHom (ZMod p)) D1_5) :=
  isInvolution_mapESL_of_offdiag isInvolution_D1_5 (by decide : (1 : Fin 5) ≠ 3)
    (Or.inl (by simp [eslVal_D1_5])) p
theorem isInvolution_mapESL_FL_5 (p : ℕ) [Fact p.Prime] :
    Group.IsInvolution (mapESL (Int.castRingHom (ZMod p)) FL_5) :=
  isInvolution_mapESL_of_offdiag isInvolution_FL_5 (by decide : (1 : Fin 5) ≠ 4)
    (Or.inl (by simp [eslVal_FL_5])) p
theorem det_I12_5 : (eslVal I12_5).det = -1 := by
  rw [I12_5, eslVal_mul, Matrix.det_mul, det_elemDiagESL, ← slToESL_transvection,
    eslVal_slToESL, SpecialLinearGroup.det_coe, mul_one]

/-- Exact 26-letter word expressing $t_{41}$ in `{I_12, D_1, F_L}` (Proposition 2). -/
theorem t41_word_prop2 :
    I12_5 * D1_5 * FL_5 * I12_5 * D1_5 * FL_5 * I12_5 * D1_5 * I12_5 * D1_5 * FL_5 *
    I12_5 * D1_5 * I12_5 * D1_5 * FL_5 * I12_5 * D1_5 * I12_5 * D1_5 * FL_5 * I12_5 *
    D1_5 * FL_5 * D1_5 * I12_5 =
      eslTransvection (by decide : (3 : Fin 5) ≠ 0) 1 := by
  let u := I12_5 * D1_5 * FL_5 * I12_5 * D1_5 * FL_5 * I12_5 * D1_5 * I12_5 * D1_5 * FL_5 *
    I12_5 * D1_5
  let v := I12_5 * D1_5 * FL_5 * I12_5 * D1_5 * I12_5 * D1_5 * FL_5 * I12_5 * D1_5 * FL_5 *
    D1_5 * I12_5
  have hu : eslVal u = Matrix.of ![![0, 1, 1, 0, 0], ![0, 0, 1, 0, 0], ![0, 0, -1, 1, 0],
      ![1, 0, 0, 1, 1], ![1, -1, 0, 0, 0]] := by
    simp only [u, eslVal_mul, eslVal_I12_5, eslVal_D1_5, eslVal_FL_5]; decide
  have hv : eslVal v = Matrix.of ![![1, -1, 0, 0, 1], ![1, -1, 0, 0, 0], ![0, 1, 0, 0, 0],
      ![0, 1, 1, 0, 0], ![0, 0, -1, 1, -1]] := by
    simp only [v, eslVal_mul, eslVal_I12_5, eslVal_D1_5, eslVal_FL_5]; decide
  exact (by simp only [u, v, mul_assoc] : _ = u * v).trans <|
    esl_ext (by rw [eslVal_mul, hu, hv, eslVal_eslTransvection]; decide)

/-- Exact 22-letter word expressing the 5-cycle $P$ in `{I_12, D_1, F_L}` (Proposition 2). -/
theorem P_prop2_word :
    I12_5 * FL_5 * D1_5 * FL_5 * I12_5 * D1_5 * I12_5 * D1_5 * FL_5 * D1_5 * FL_5 *
    I12_5 * D1_5 * FL_5 * D1_5 * I12_5 * FL_5 * D1_5 * FL_5 * I12_5 * FL_5 * D1_5 = P_prop2 := by
  let u := I12_5 * FL_5 * D1_5 * FL_5 * I12_5 * D1_5 * I12_5 * D1_5 * FL_5 * D1_5 * FL_5
  let v := I12_5 * D1_5 * FL_5 * D1_5 * I12_5 * FL_5 * D1_5 * FL_5 * I12_5 * FL_5 * D1_5
  have hu : eslVal u = Matrix.of ![![0, -1, 0, 0, 0], ![1, -1, 0, 0, 0], ![0, 0, -1, 1, 0],
      ![0, 0, 0, 1, 0], ![0, 0, 0, 0, 1]] := by
    simp only [u, eslVal_mul, eslVal_I12_5, eslVal_D1_5, eslVal_FL_5]; decide
  have hv : eslVal v = Matrix.of ![![0, 0, 1, -1, 0], ![0, 0, 0, -1, 0], ![-1, 0, 0, 0, 1],
      ![0, 0, 0, 0, 1], ![0, 1, 0, 0, 0]] := by
    simp only [v, eslVal_mul, eslVal_I12_5, eslVal_D1_5, eslVal_FL_5]; decide
  exact (by simp only [u, v, mul_assoc] : _ = u * v).trans <|
    esl_ext (by rw [eslVal_mul, hu, hv, eslVal_P_prop2]; decide)

/-- Conjugation identity $F_L I_{12} F_L = I_{15}$ in `ESL (Fin 5) ℤ`. -/
theorem FL_conj_I12_5 :
    eslVal (FL_5 * I12_5 * FL_5) = Matrix.of ![![-1, 0, 0, 0, 1], ![0, 1, 0, 0, 0],
      ![0, 0, 1, 0, 0], ![0, 0, 0, 1, 0], ![0, 0, 0, 0, 1]] := by
  simp only [eslVal_mul, eslVal_FL_5, eslVal_I12_5]; decide

/-- **Proposition 2 (`\label{I_{12},D_{1}, F_L}`)**: `{I_12, D_1, F_L}` generates `ESL (Fin 5) ℤ`
(and is a minimal involutive generating set by `not_closure_pair_involutions_esl_int`). -/
theorem closure_I12_D1_FL_int_eq_top :
    Subgroup.closure ({I12_5, D1_5, FL_5} : Set (ESL (Fin 5) ℤ)) = ⊤ := by
  set H := Subgroup.closure ({I12_5, D1_5, FL_5} : Set (ESL (Fin 5) ℤ))
  have hI : I12_5 ∈ H := Subgroup.subset_closure (by simp)
  have hD : D1_5 ∈ H := Subgroup.subset_closure (by simp)
  have hF : FL_5 ∈ H := Subgroup.subset_closure (by simp)
  refine closure_eq_top_of_int_gen P_prop2 permProp2 (fun _ ↦ 1)
    (by rw [← P_prop2_word]; simpa [List.map, mul_assoc] using mem_closure_mul_of_three hI hD hF
          [0, 2, 1, 2, 0, 1, 0, 1, 2, 1, 2, 0, 1, 2, 1, 0, 2, 1, 2, 0, 2, 1])
    ⟨fun j ↦ by rw [eslVal_P_prop2]; fin_cases j <;> decide, fun _ ↦ Or.inl rfl⟩
    (transitive_of_fin (by decide)) (by decide : (3 : Fin 5) ≠ permProp2 3)
    (by rw [show eslTransvection (by decide : (3 : Fin 5) ≠ permProp2 3) (1 : ℤ) =
          eslTransvection (by decide : (3 : Fin 5) ≠ 0) 1 from esl_ext rfl, ← t41_word_prop2]
        simpa [List.map, mul_assoc] using mem_closure_mul_of_three hI hD hF
          [0, 1, 2, 0, 1, 2, 0, 1, 0, 1, 2, 0, 1, 0, 1, 2, 0, 1, 0, 1, 2, 0, 1, 2, 1, 0])
    I12_5 (by simp) det_I12_5

/-- **Proposition 2 over $\mathbb{F}_p$**: for every prime $p$, the mod-$p$ reduction of
`{I_12, D_1, F_L}` is a minimal 3-involution generating set of `ESL (Fin 5) (ZMod p)`. -/
theorem closure_I12_D1_FL_zmod_eq_top (p : ℕ) [Fact p.Prime] :
    Subgroup.closure ({mapESL (Int.castRingHom (ZMod p)) I12_5,
      mapESL (Int.castRingHom (ZMod p)) D1_5,
      mapESL (Int.castRingHom (ZMod p)) FL_5} : Set (ESL (Fin 5) (ZMod p))) = ⊤ := by
  simpa [Set.image_insert_eq] using
    closure_mapESL_eq_top_of_closure_eq_top (by decide : 1 ≤ 5) p closure_I12_D1_FL_int_eq_top
end Prop2

/-! ### 5. Theorem `\label{ID0FU}`, Corollary, Remark `\label{FL}`, and Relation Errata -/

section ThmID0FU
private def permID0FU : Equiv.Perm (Fin 5) :=
  ⟨![3, 4, 0, 1, 2], ![2, 3, 4, 0, 1], by decide, by decide⟩

/-- Positive anti-diagonal involution $-D_0 \in \mathrm{ESL}_5(\mathbb{Z})$. -/
noncomputable def negD0_5 : ESL (Fin 5) ℤ := permESL (antiDiagPerm 5)
@[simp] theorem eslVal_negD0_5 :
    eslVal negD0_5 = Matrix.of ![![0, 0, 0, 0, 1], ![0, 0, 0, 1, 0], ![0, 0, 1, 0, 0],
      ![0, 1, 0, 0, 0], ![1, 0, 0, 0, 0]] := by
  ext i j; rw [negD0_5, eslVal_permESL]; fin_cases i <;> fin_cases j <;> decide
/-- Anti-diagonal involution $D_0 \in \mathrm{ESL}_5(\mathbb{Z})$ with $-1$ on the
anti-diagonal. -/
noncomputable def D0_5 : ESL (Fin 5) ℤ := negOneESL * negD0_5
@[simp] theorem eslVal_D0_5 :
    eslVal D0_5 = Matrix.of ![![0, 0, 0, 0, -1], ![0, 0, 0, -1, 0], ![0, 0, -1, 0, 0],
      ![0, -1, 0, 0, 0], ![-1, 0, 0, 0, 0]] := by
  rw [D0_5, eslVal_mul, eslVal_negOneESL, eslVal_negD0_5]; decide
/-- Involution $F_U \in \mathrm{ESL}_5(\mathbb{Z})$ reversing $\{0, 1, 2, 3\}$ and fixing $4$. -/
noncomputable def FU_5 : ESL (Fin 5) ℤ := permESL (upperFlipPerm 5)
@[simp] theorem eslVal_FU_5 :
    eslVal FU_5 = Matrix.of ![![0, 0, 0, 1, 0], ![0, 0, 1, 0, 0], ![0, 1, 0, 0, 0],
      ![1, 0, 0, 0, 0], ![0, 0, 0, 0, 1]] := by
  ext i j; rw [FU_5, eslVal_permESL]; fin_cases i <;> fin_cases j <;> decide
/-- Involution $I_{23} \in \mathrm{ESL}_5(\mathbb{Z})$. -/
noncomputable def I23_5 : ESL (Fin 5) ℤ :=
  elemDiagESL 1 * eslTransvection (by decide : (1 : Fin 5) ≠ 2) (-1)
@[simp] theorem eslVal_I23_5 :
    eslVal I23_5 = Matrix.of ![![1, 0, 0, 0, 0], ![0, -1, 1, 0, 0], ![0, 0, 1, 0, 0],
      ![0, 0, 0, 1, 0], ![0, 0, 0, 0, 1]] := by
  ext i j; rw [I23_5, eslVal_mul, eslVal_elemDiagESL, Matrix.diagonal_mul, eslVal_eslTransvection]
  fin_cases i <;> fin_cases j <;> decide
/-- The 5-cycle permutation matrix $P_5 = F_U D_0 F_U D_0 = F_U (-D_0) F_U (-D_0)$ in
`ESL (Fin 5) ℤ`. -/
noncomputable def P5_ID0FU : ESL (Fin 5) ℤ := FU_5 * D0_5 * FU_5 * D0_5
@[simp] theorem eslVal_P5_ID0FU :
    eslVal P5_ID0FU = Matrix.of ![![0, 0, 1, 0, 0], ![0, 0, 0, 1, 0], ![0, 0, 0, 0, 1],
      ![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0]] := by
  simp only [P5_ID0FU, eslVal_mul, eslVal_FU_5, eslVal_D0_5]; decide

theorem isInvolution_D0_5 : Group.IsInvolution D0_5 :=
  isInvolution_of_offdiag_sq_one (i := 0) (j := 4) (by decide)
    (by simp [eslVal_D0_5]) (by rw [eslVal_D0_5]; decide)
theorem isInvolution_FU_5 : Group.IsInvolution FU_5 := isInvolution_upperFlip (by decide : 3 ≤ 5)
theorem isInvolution_negD0_5 : Group.IsInvolution negD0_5 :=
  isInvolution_antiDiag (by decide : 3 ≤ 5)
theorem isInvolution_mapESL_D0_5 (p : ℕ) [Fact p.Prime] :
    Group.IsInvolution (mapESL (Int.castRingHom (ZMod p)) D0_5) :=
  isInvolution_mapESL_of_offdiag isInvolution_D0_5 (by decide : (0 : Fin 5) ≠ 4)
    (Or.inr (by simp [eslVal_D0_5])) p
theorem isInvolution_mapESL_FU_5 (p : ℕ) [Fact p.Prime] :
    Group.IsInvolution (mapESL (Int.castRingHom (ZMod p)) FU_5) :=
  isInvolution_mapESL_of_offdiag isInvolution_FU_5 (by decide : (0 : Fin 5) ≠ 3)
    (Or.inl (by simp [eslVal_FU_5])) p
theorem isInvolution_mapESL_negD0_5 (p : ℕ) [Fact p.Prime] :
    Group.IsInvolution (mapESL (Int.castRingHom (ZMod p)) negD0_5) :=
  isInvolution_mapESL_of_offdiag isInvolution_negD0_5 (by decide : (0 : Fin 5) ≠ 4)
    (Or.inl (by simp [eslVal_negD0_5])) p

/-- Diagonal shift relation $D_0 F_U I_{12} F_U D_0 = I_{23}$. -/
theorem D0_FU_conj_I12_5 : D0_5 * FU_5 * I12_5 * FU_5 * D0_5 = I23_5 :=
  esl_ext (by
    simp only [eslVal_mul, eslVal_D0_5, eslVal_FU_5, eslVal_I12_5, eslVal_I23_5]; decide)
/-- Valid relation $(I_{12} D_0)^4 = 1$. -/
theorem I12_mul_D0_pow_four : (I12_5 * D0_5) ^ 4 = 1 :=
  esl_ext (by simp only [eslVal_pow, eslVal_mul, eslVal_I12_5, eslVal_D0_5, eslVal_one]; decide)
/-- Valid relation $(I_{12} F_U)^4 = 1$. -/
theorem I12_mul_FU_pow_four : (I12_5 * FU_5) ^ 4 = 1 :=
  esl_ext (by simp only [eslVal_pow, eslVal_mul, eslVal_I12_5, eslVal_FU_5, eslVal_one]; decide)
/-- Exact fifth power $(D_0 F_U)^5 = -I$ (showing the order of $D_0 F_U$ is $10$, not $5$). -/
theorem D0_mul_FU_pow_five : (D0_5 * FU_5) ^ 5 = negOneESL :=
  esl_ext (by
    simp only [eslVal_pow, eslVal_mul, eslVal_D0_5, eslVal_FU_5, eslVal_negOneESL]; decide)
/-- Repaired order relation $(D_0 F_U)^{10} = 1$. -/
theorem D0_mul_FU_pow_ten : (D0_5 * FU_5) ^ 10 = 1 := by
  rw [show (10 : ℕ) = 5 * 2 from rfl, pow_mul, D0_mul_FU_pow_five, negOneESL_sq]
/-- Erratum counterexample for Theorem `\label{ID0FU}`: $(D_0 F_U)^5 \ne 1$ in `ESL (Fin 5) ℤ`.
-/
theorem D0_mul_FU_pow_five_ne_one_int : (D0_5 * FU_5) ^ 5 ≠ 1 := by
  rw [D0_mul_FU_pow_five]; intro h
  have := congrFun (congrFun (congrArg eslVal h) 0) 0; simp at this
/-- Erratum counterexample over $\mathbb{F}_p$ ($p > 2$): $(D_0 F_U)^5 \ne 1$ in
`ESL (Fin 5) (ZMod p)`. -/
theorem D0_mul_FU_pow_five_ne_one_zmod {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    (mapESL (Int.castRingHom (ZMod p)) D0_5 *
      mapESL (Int.castRingHom (ZMod p)) FU_5) ^ 5 ≠ 1 := by
  rw [← map_mul, ← map_pow, D0_mul_FU_pow_five]; intro h
  have h00 := congrFun (congrFun (congrArg eslVal h) 0) 0
  simp only [eslVal_mapESL, Matrix.map_apply, eslVal_negOneESL, Matrix.neg_apply,
    Matrix.one_apply_eq, map_neg, map_one, eslVal_one] at h00
  exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp
    ((ZMod.natCast_eq_zero_iff 2 p).mp (by linear_combination -h00)))
/-- Erratum counterexample for Theorem `\label{ID0FU}`:
$(D_0 F_U)^4 I_{12} (F_U D_0)^4 I_{12}^{-1} \ne 1$ in `ESL (Fin 5) ℤ`. -/
theorem D0_mul_FU_pow_four_conj_I12_ne_one_int :
    (D0_5 * FU_5) ^ 4 * I12_5 * (FU_5 * D0_5) ^ 4 * I12_5⁻¹ ≠ 1 := by
  rw [inv_eq_self_of_isInvolution isInvolution_I12_5]; intro h
  have h40 := congrFun (congrFun (congrArg eslVal h) 4) 0
  simp only [eslVal_mul, eslVal_pow, eslVal_D0_5, eslVal_FU_5, eslVal_I12_5, eslVal_one] at h40
  revert h40; decide
/-- Repaired commutation relation $(D_0 F_U)^5 I_{12} (F_U D_0)^5 I_{12}^{-1} = 1$. -/
theorem D0_mul_FU_pow_five_comm_I12 :
    (D0_5 * FU_5) ^ 5 * I12_5 * (FU_5 * D0_5) ^ 5 * I12_5⁻¹ = 1 := by
  have hinv : (FU_5 * D0_5) ^ 5 = negOneESL := esl_ext (by
    simp only [eslVal_pow, eslVal_mul, eslVal_FU_5, eslVal_D0_5, eslVal_negOneESL]; decide)
  rw [D0_mul_FU_pow_five, hinv]
  have hcomm := (Subgroup.mem_center_iff.mp negOneESL_mem_center I12_5).symm
  calc negOneESL * I12_5 * negOneESL * I12_5⁻¹
      = I12_5 * (negOneESL ^ 2) * I12_5⁻¹ := by rw [hcomm]; simp [sq, mul_assoc]
    _ = 1 := by simp

/-- Exact 26-letter word expressing $t_{25}$ in `{D_0, F_U, I_{12}}` (Theorem `\label{ID0FU}`). -/
theorem t25_word_ID0FU :
    D0_5 * I12_5 * FU_5 * I12_5 * D0_5 * I12_5 * FU_5 * I12_5 * D0_5 * I12_5 *
    D0_5 * FU_5 * I12_5 * D0_5 * I12_5 * D0_5 * FU_5 * I12_5 * D0_5 * I12_5 *
    D0_5 * FU_5 * D0_5 * FU_5 * I12_5 * D0_5 =
      eslTransvection (by decide : (1 : Fin 5) ≠ 4) 1 := by
  let u := D0_5 * I12_5 * FU_5 * I12_5 * D0_5 * I12_5 * FU_5 * I12_5 * D0_5 * I12_5 * D0_5 *
    FU_5 * I12_5
  let v := D0_5 * I12_5 * D0_5 * FU_5 * I12_5 * D0_5 * I12_5 * D0_5 * FU_5 * D0_5 * FU_5 *
    I12_5 * D0_5
  have hu : eslVal u = Matrix.of ![![1, 0, 0, 0, 0], ![1, -1, 1, -1, 1], ![0, 0, 1, -1, 0],
      ![0, 0, 1, 0, 0], ![0, -1, 1, 0, 0]] := by
    simp only [u, eslVal_mul, eslVal_D0_5, eslVal_I12_5, eslVal_FU_5]; decide
  have hv : eslVal v = Matrix.of ![![1, 0, 0, 0, 0], ![0, 0, 0, 1, -1], ![0, 0, 0, 1, 0],
      ![0, 0, -1, 1, 0], ![-1, 1, -1, 1, 0]] := by
    simp only [v, eslVal_mul, eslVal_D0_5, eslVal_I12_5, eslVal_FU_5]; decide
  exact (by simp only [u, v, mul_assoc] : _ = u * v).trans <|
    esl_ext (by rw [eslVal_mul, hu, hv, eslVal_eslTransvection]; decide)

/-- **Theorem**: `{D_0, F_U, I_{12}}` is a minimal 3-involution generating set
of `ESL (Fin 5) ℤ`. -/
theorem closure_D0_FU_I12_int_eq_top :
    Subgroup.closure ({D0_5, FU_5, I12_5} : Set (ESL (Fin 5) ℤ)) = ⊤ := by
  set H := Subgroup.closure ({D0_5, FU_5, I12_5} : Set (ESL (Fin 5) ℤ))
  have hD : D0_5 ∈ H := Subgroup.subset_closure (by simp)
  have hF : FU_5 ∈ H := Subgroup.subset_closure (by simp)
  have hI : I12_5 ∈ H := Subgroup.subset_closure (by simp)
  refine closure_eq_top_of_int_gen P5_ID0FU permID0FU (fun _ ↦ 1)
    (by rw [P5_ID0FU]; exact H.mul_mem (H.mul_mem (H.mul_mem hF hD) hF) hD)
    ⟨fun j ↦ by rw [eslVal_P5_ID0FU]; fin_cases j <;> decide, fun _ ↦ Or.inl rfl⟩
    (transitive_of_fin (by decide)) (by decide : (1 : Fin 5) ≠ permID0FU 1)
    (by rw [show eslTransvection (by decide : (1 : Fin 5) ≠ permID0FU 1) (1 : ℤ) =
          eslTransvection (by decide : (1 : Fin 5) ≠ 4) 1 from esl_ext rfl, ← t25_word_ID0FU]
        simpa [List.map, mul_assoc] using mem_closure_mul_of_three hD hF hI
          [0, 2, 1, 2, 0, 2, 1, 2, 0, 2, 0, 1, 2, 0, 2, 0, 1, 2, 0, 2, 0, 1, 0, 1, 2, 0])
    I12_5 (by simp) det_I12_5

/-- **Theorem over $\mathbb{F}_p$**: for every prime $p$, the mod-$p$ reduction
of `{D_0, F_U, I_{12}}` is a minimal 3-involution generating set of `ESL (Fin 5) (ZMod p)`. -/
theorem closure_D0_FU_I12_zmod_eq_top (p : ℕ) [Fact p.Prime] :
    Subgroup.closure ({mapESL (Int.castRingHom (ZMod p)) D0_5,
      mapESL (Int.castRingHom (ZMod p)) FU_5,
      mapESL (Int.castRingHom (ZMod p)) I12_5} : Set (ESL (Fin 5) (ZMod p))) = ⊤ := by
  simpa [Set.image_insert_eq] using
    closure_mapESL_eq_top_of_closure_eq_top (by decide : 1 ≤ 5) p closure_D0_FU_I12_int_eq_top

/-- Identity $P_5 = F_U (-D_0) F_U (-D_0)$ used in the Corollary to Theorem `\label{ID0FU}`. -/
theorem P5_ID0FU_eq_FU_negD0_sq : P5_ID0FU = FU_5 * negD0_5 * FU_5 * negD0_5 :=
  esl_ext (by simp only [eslVal_P5_ID0FU, eslVal_mul, eslVal_FU_5, eslVal_negD0_5]; decide)

/-- Exact 24-letter word expressing $t_{41}$ in `{I_{12}, -D_0, F_U}` (Corollary). -/
theorem t41_word_negD0 :
    I12_5 * FU_5 * I12_5 * negD0_5 * I12_5 * FU_5 * I12_5 * negD0_5 * I12_5 * negD0_5 *
    FU_5 * I12_5 * negD0_5 * I12_5 * negD0_5 * FU_5 * I12_5 * negD0_5 * I12_5 * negD0_5 *
    FU_5 * negD0_5 * FU_5 * I12_5 =
      eslTransvection (by decide : (3 : Fin 5) ≠ 0) 1 := by
  let u := I12_5 * FU_5 * I12_5 * negD0_5 * I12_5 * FU_5 * I12_5 * negD0_5 * I12_5 * negD0_5 *
    FU_5 * I12_5
  let v := negD0_5 * I12_5 * negD0_5 * FU_5 * I12_5 * negD0_5 * I12_5 * negD0_5 * FU_5 *
    negD0_5 * FU_5 * I12_5
  have hu : eslVal u = Matrix.of ![![0, -1, 1, 0, 0], ![0, 0, 1, 0, 0], ![0, 0, 1, -1, 0],
      ![1, -1, 1, -1, 1], ![1, 0, 0, 0, 0]] := by
    simp only [u, eslVal_mul, eslVal_I12_5, eslVal_FU_5, eslVal_negD0_5]; decide
  have hv : eslVal v = Matrix.of ![![0, 0, 0, 0, 1], ![-1, 1, 0, 0, 0], ![0, 1, 0, 0, 0],
      ![0, 1, -1, 0, 0], ![0, 1, -1, 1, -1]] := by
    simp only [v, eslVal_mul, eslVal_I12_5, eslVal_FU_5, eslVal_negD0_5]; decide
  exact (by simp only [u, v, mul_assoc] : _ = u * v).trans <|
    esl_ext (by rw [eslVal_mul, hu, hv, eslVal_eslTransvection]; decide)

/-- **Corollary (replacing $D_0$ by $-D_0$)**: `{I_{12}, -D_0, F_U}` generates `ESL (Fin 5) ℤ`.
-/
theorem closure_I12_negD0_FU_int_eq_top :
    Subgroup.closure ({I12_5, negD0_5, FU_5} : Set (ESL (Fin 5) ℤ)) = ⊤ := by
  set H := Subgroup.closure ({I12_5, negD0_5, FU_5} : Set (ESL (Fin 5) ℤ))
  have hI : I12_5 ∈ H := Subgroup.subset_closure (by simp)
  have hD : negD0_5 ∈ H := Subgroup.subset_closure (by simp)
  have hF : FU_5 ∈ H := Subgroup.subset_closure (by simp)
  have hPinv_eq : P5_ID0FU⁻¹ = negD0_5 * FU_5 * negD0_5 * FU_5 :=
    inv_eq_of_mul_eq_one_right (esl_ext (by
      simp only [eslVal_mul, eslVal_P5_ID0FU, eslVal_negD0_5, eslVal_FU_5, eslVal_one]; decide))
  refine closure_eq_top_of_int_gen P5_ID0FU⁻¹ permID0FU.symm (fun _ ↦ 1)
    (H.inv_mem <| by
      rw [P5_ID0FU_eq_FU_negD0_sq]; exact H.mul_mem (H.mul_mem (H.mul_mem hF hD) hF) hD)
    ⟨fun j ↦ by rw [hPinv_eq]; simp only [eslVal_mul, eslVal_negD0_5, eslVal_FU_5]
                fin_cases j <;> decide, fun _ ↦ Or.inl rfl⟩
    (trans_symm_of_trans (transitive_of_fin (by decide)))
    (by decide : (3 : Fin 5) ≠ permID0FU.symm 3)
    (by rw [show eslTransvection (by decide : (3 : Fin 5) ≠ permID0FU.symm 3) (1 : ℤ) =
          eslTransvection (by decide : (3 : Fin 5) ≠ 0) 1 from esl_ext rfl, ← t41_word_negD0]
        simpa [List.map, mul_assoc] using mem_closure_mul_of_three hI hD hF
          [0, 2, 0, 1, 0, 2, 0, 1, 0, 1, 2, 0, 1, 0, 1, 2, 0, 1, 0, 1, 2, 1, 2, 0])
    I12_5 (by simp) det_I12_5

/-- Corollary over $\mathbb{F}_p$: `{I_{12}, -D_0, F_U}` generates `ESL (Fin 5) (ZMod p)` for
every prime $p$. -/
theorem closure_I12_negD0_FU_zmod_eq_top (p : ℕ) [Fact p.Prime] :
    Subgroup.closure ({mapESL (Int.castRingHom (ZMod p)) I12_5,
      mapESL (Int.castRingHom (ZMod p)) negD0_5,
      mapESL (Int.castRingHom (ZMod p)) FU_5} : Set (ESL (Fin 5) (ZMod p))) = ⊤ := by
  simpa [Set.image_insert_eq] using
    closure_mapESL_eq_top_of_closure_eq_top (by decide : 1 ≤ 5) p closure_I12_negD0_FU_int_eq_top

/-- **Remark**: $F_L = D_0 F_U D_0$ in `ESL (Fin 5) ℤ`. -/
theorem FL_5_eq_D0_FU_D0 : FL_5 = D0_5 * FU_5 * D0_5 :=
  esl_ext (by simp only [eslVal_FL_5, eslVal_mul, eslVal_D0_5, eslVal_FU_5]; decide)
/-- **Remark**: `{I_{12}, D_0, F_L}` and `{I_{12}, D_0, F_U}` generate the exact
same subgroup of `ESL (Fin 5) ℤ`. -/
theorem closure_I12_D0_FL_eq_closure_I12_D0_FU :
    Subgroup.closure ({I12_5, D0_5, FL_5} : Set (ESL (Fin 5) ℤ)) =
      Subgroup.closure ({D0_5, FU_5, I12_5} : Set (ESL (Fin 5) ℤ)) := by
  have hFU : FU_5 = D0_5 * FL_5 * D0_5 :=
    esl_ext (by simp only [eslVal_FU_5, eslVal_mul, eslVal_D0_5, eslVal_FL_5]; decide)
  apply le_antisymm <;> rw [Subgroup.closure_le] <;> rintro x (rfl | rfl | rfl)
  · exact Subgroup.subset_closure (by simp)
  · exact Subgroup.subset_closure (by simp)
  · rw [FL_5_eq_D0_FU_D0]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
      (Subgroup.subset_closure (by simp))) (Subgroup.subset_closure (by simp))
  · exact Subgroup.subset_closure (by simp)
  · rw [hFU]; exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
      (Subgroup.subset_closure (by simp))) (Subgroup.subset_closure (by simp))
  · exact Subgroup.subset_closure (by simp)
/-- Consequently `{I_{12}, D_0, F_L}` generates `ESL (Fin 5) ℤ`. -/
theorem closure_I12_D0_FL_int_eq_top :
    Subgroup.closure ({I12_5, D0_5, FL_5} : Set (ESL (Fin 5) ℤ)) = ⊤ := by
  rw [closure_I12_D0_FL_eq_closure_I12_D0_FU]; exact closure_D0_FU_I12_int_eq_top
end ThmID0FU

/-! ### 6. Minimal Three-Involution Generating Set `{I_12, -D_0, F_U}` for `ESL_n(𝔽₂)` (`n ≥ 3`)
-/

section ThmThreeInvolutionsF2

/-- Involution $I_{12} \in \mathrm{ESL}_m(\mathbb{F}_2)$ for $m \ge 3$ (coinciding with $i_{11}$
over $\mathbb{F}_2$). -/
def I12_dim_F2 (m : ℕ) (hm : 3 ≤ m) : ESL (Fin m) (ZMod 2) := i11_F2 m hm
/-- Involution $-D_0 \in \mathrm{ESL}_m(\mathbb{F}_2)$ (anti-diagonal $+1$ matrix). -/
noncomputable def negD0_dim_F2 (m : ℕ) : ESL (Fin m) (ZMod 2) := D0_pos_F2 m
/-- Involution $F_U \in \mathrm{ESL}_m(\mathbb{F}_2)$ (reversing $\{0, \dots, m - 2\}$ and fixing
$m - 1$). -/
noncomputable def FU_dim_F2 (m : ℕ) : ESL (Fin m) (ZMod 2) := B_F2 m

/-- Conjugation shift $(-D_0) F_U I_{12} F_U (-D_0) = I_{23}$ over $\mathbb{F}_2$ for all
$m \ge 3$. -/
theorem negD0_FU_conj_I12_F2 {m : ℕ} (hm : 3 ≤ m) :
    negD0_dim_F2 m * FU_dim_F2 m * I12_dim_F2 m hm * FU_dim_F2 m * negD0_dim_F2 m =
      i12_F2 m hm := by
  have : NeZero m := ⟨by omega⟩
  have hCinv : (negD0_dim_F2 m * FU_dim_F2 m)⁻¹ = FU_dim_F2 m * negD0_dim_F2 m := by
    rw [_root_.mul_inv_rev, negD0_dim_F2, FU_dim_F2,
      inv_eq_self_of_isInvolution (isInvolution_D0_pos_F2 hm),
      inv_eq_self_of_isInvolution (isInvolution_B_F2 hm)]
  have hconj := conj_eslTransvection_of_isSignedPermMatrix
    (antiDiag_mul_upperFlip_isSignedPerm (m := m) (R := ZMod 2))
    (show (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ by simp) (1 : ZMod 2)
  change (negD0_dim_F2 m * FU_dim_F2 m) * I12_dim_F2 m hm *
    (negD0_dim_F2 m * FU_dim_F2 m)⁻¹ = _ at hconj
  rw [hCinv, ← mul_assoc] at hconj; rw [hconj]
  have hc0 : cyclePerm m ⟨0, by omega⟩ = ⟨1, by omega⟩ :=
    Fin.ext (Nat.mod_eq_of_lt (by omega : 1 < m))
  have hc1 : cyclePerm m ⟨1, by omega⟩ = ⟨2, by omega⟩ :=
    Fin.ext (Nat.mod_eq_of_lt (by omega : 2 < m))
  exact esl_ext (by simp only [i12_F2, eslVal_eslTransvection, hc0, hc1, one_mul])

/-- Relation $(I_{12} I_{23})^2 = t_{13}$ over $\mathbb{F}_2$ for all $m \ge 3$. -/
theorem I12_mul_I23_sq_F2 {m : ℕ} (hm : 3 ≤ m) :
    (I12_dim_F2 m hm *
      (negD0_dim_F2 m * FU_dim_F2 m * I12_dim_F2 m hm * FU_dim_F2 m * negD0_dim_F2 m)) ^ 2 =
      eslTransvection (show (⟨0, by omega⟩ : Fin m) ≠ ⟨2, by omega⟩ by simp) 1 := by
  rw [negD0_FU_conj_I12_F2 hm]; exact i11_mul_i12_sq_F2 hm

/-- **Theorem (`{I_{12}, -D_0, F_U}` over $\mathbb{F}_2$)**: for every $m \ge 3$,
`{I_12, -D_0, F_U}` is a minimal 3-involution generating set of `ESL (Fin m) (ZMod 2)`
(minimality is given by `not_closure_pair_involutions_esl_zmod hm 2`). -/
theorem closure_I12_negD0_FU_esl_F2_eq_top {m : ℕ} (hm : 3 ≤ m) :
    Subgroup.closure ({I12_dim_F2 m hm, negD0_dim_F2 m, FU_dim_F2 m} :
      Set (ESL (Fin m) (ZMod 2))) = ⊤ := by
  set H := Subgroup.closure ({I12_dim_F2 m hm, negD0_dim_F2 m, FU_dim_F2 m} :
    Set (ESL (Fin m) (ZMod 2)))
  have hI : I12_dim_F2 m hm ∈ H := Subgroup.subset_closure (by simp)
  have hD : negD0_dim_F2 m ∈ H := Subgroup.subset_closure (by simp)
  have hF : FU_dim_F2 m ∈ H := Subgroup.subset_closure (by simp)
  have hle : Subgroup.closure ({i11_F2 m hm, i12_F2 m hm, D0_pos_F2 m, B_F2 m} :
      Set (ESL (Fin m) (ZMod 2))) ≤ H := by
    rw [Subgroup.closure_le]; rintro x (rfl | rfl | rfl | rfl)
    · exact hI
    · rw [← negD0_FU_conj_I12_F2 hm]
      exact H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem hD hF) hI) hF) hD
    · exact hD
    · exact hF
  rw [closure_four_involutions_esl_F2_eq_top hm] at hle; exact top_unique hle
/-- Specialization to $m = 5$: `{I_{12}, -D_0, F_U}` generates `ESL (Fin 5) (ZMod 2)`. -/
theorem closure_I12_negD0_FU_esl_five_F2_eq_top :
    Subgroup.closure ({I12_dim_F2 5 (by decide), negD0_dim_F2 5, FU_dim_F2 5} :
      Set (ESL (Fin 5) (ZMod 2))) = ⊤ :=
  closure_I12_negD0_FU_esl_F2_eq_top (by decide : 3 ≤ 5)
end ThmThreeInvolutionsF2

/-! ### 7. Triple `{D_1, F_U, I_12}` in Dimension 5: Erratum Counterexample and `p ≠ 3` Repair -/

section ThmD1FUI12
/-- Erratum verification: the 12-letter word in `{I_{12}, D_1, F_U}` evaluates to
$I + 2 E_{12} + E_{13}$, not the elementary transvection $t_{13}$. -/
theorem word_L1548_ne_t13 :
    (I12_5 * D1_5 * FU_5 * I12_5 * FU_5 * D1_5) ^ 2 ≠
      eslTransvection (by decide : (0 : Fin 5) ≠ 2) 1 := fun h ↦ by
  have h01 := congrFun (congrFun (congrArg eslVal h) 0) 1
  simp only [eslVal_pow, eslVal_mul, eslVal_I12_5, eslVal_D1_5, eslVal_FU_5,
    eslVal_eslTransvection] at h01; revert h01; decide
private def lineStabilizer {n : Type*} [DecidableEq n] [Fintype n]
    {F : Type*} [Field F] (v : n → F) : Subgroup (ESL n F) where
  carrier := {g : ESL n F | ∃ c : F, c ≠ 0 ∧ eslVal g *ᵥ v = c • v}
  one_mem' := ⟨1, one_ne_zero, by simp⟩
  mul_mem' := fun ⟨ca, hca, ha⟩ ⟨cb, hcb, hb⟩ ↦ ⟨ca * cb, mul_ne_zero hca hcb, by
    rw [eslVal_mul, ← Matrix.mulVec_mulVec, hb, Matrix.mulVec_smul, ha, smul_smul, mul_comm]⟩
  inv_mem' := by
    rintro a ⟨c, hc, ha⟩; refine ⟨c⁻¹, inv_ne_zero hc, ?_⟩
    have h1 := congrArg (fun u ↦ c⁻¹ • (eslVal a⁻¹ *ᵥ u)) ha
    rw [Matrix.mulVec_mulVec, ← eslVal_mul, inv_mul_cancel, eslVal_one, Matrix.one_mulVec,
      Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ hc, one_smul] at h1; exact h1.symm
/-- **Erratum counterexample over $\mathbb{F}_3$**: every element of
$\langle D_1, F_U, I_{12} \rangle \le \mathrm{ESL}_5(\mathbb{F}_3)$ preserves the line spanned by
$(1, 2, 2, 1, 1)^T$, so `{D_1, F_U, I_{12}}` does NOT generate `ESL (Fin 5) (ZMod 3)`. -/
theorem closure_D1_FU_I12_zmod_three_ne_top :
    Subgroup.closure ({mapESL (Int.castRingHom (ZMod 3)) D1_5,
      mapESL (Int.castRingHom (ZMod 3)) FU_5,
      mapESL (Int.castRingHom (ZMod 3)) I12_5} : Set (ESL (Fin 5) (ZMod 3))) ≠ ⊤ := by
  let v : Fin 5 → ZMod 3 := ![1, 2, 2, 1, 1]
  have hle : Subgroup.closure ({mapESL (Int.castRingHom (ZMod 3)) D1_5,
      mapESL (Int.castRingHom (ZMod 3)) FU_5,
      mapESL (Int.castRingHom (ZMod 3)) I12_5} : Set (ESL (Fin 5) (ZMod 3))) ≤
      lineStabilizer v := by
    rw [Subgroup.closure_le]; rintro x (rfl | rfl | rfl)
    · exact ⟨2, by decide, by rw [eslVal_mapESL, eslVal_D1_5]; decide⟩
    · exact ⟨1, by decide, by rw [eslVal_mapESL, eslVal_FU_5]; decide⟩
    · exact ⟨1, by decide, by rw [eslVal_mapESL, eslVal_I12_5]; decide⟩
  intro htop
  rcases hle (htop ▸ (trivial :
      eslTransvection (by decide : (1 : Fin 5) ≠ 0) (1 : ZMod 3) ∈ ⊤)) with ⟨c, -, hc⟩
  have h0 := congrFun hc 0; have h1 := congrFun hc 1
  rw [show (eslVal (eslTransvection (by decide : (1 : Fin 5) ≠ 0) (1 : ZMod 3)) *ᵥ v) 0 = 1 by
    rw [eslVal_eslTransvection]; decide] at h0
  rw [show (eslVal (eslTransvection (by decide : (1 : Fin 5) ≠ 0) (1 : ZMod 3)) *ᵥ v) 1 = 0 by
    rw [eslVal_eslTransvection]; decide] at h1
  have hc1 : c = 1 := by simpa [v] using h0.symm
  rw [hc1] at h1; revert h1; decide
/-- **Erratum counterexample over $\mathbb{Z}$**: `{D_1, F_U, I_12}` does NOT generate
`ESL (Fin 5) ℤ` (since its mod-3 reduction fails to generate `ESL (Fin 5) (ZMod 3)`). -/
theorem closure_D1_FU_I12_int_ne_top :
    Subgroup.closure ({D1_5, FU_5, I12_5} : Set (ESL (Fin 5) ℤ)) ≠ ⊤ := fun htop ↦ by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h3 := closure_mapESL_eq_top_of_closure_eq_top (by decide : 1 ≤ 5) 3 htop
  rw [Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton] at h3
  exact closure_D1_FU_I12_zmod_three_ne_top h3
/-- Word identity in `{D_1, F_U, I_{12}}` producing the transvection $t_{15}(-3)$ over
$\mathbb{Z}$, showing that the only prime obstruction is $p = 3$. -/
theorem eslTransvection_04_neg_three_mem_closure_D1_FU_I12 :
    eslTransvection (by decide : (0 : Fin 5) ≠ 4) (-3 : ℤ) ∈
      Subgroup.closure ({D1_5, FU_5, I12_5} : Set (ESL (Fin 5) ℤ)) := by
  set H := Subgroup.closure ({D1_5, FU_5, I12_5} : Set (ESL (Fin 5) ℤ))
  have hD : D1_5 ∈ H := Subgroup.subset_closure (by simp)
  have hF : FU_5 ∈ H := Subgroup.subset_closure (by simp)
  have hI : I12_5 ∈ H := Subgroup.subset_closure (by simp)
  let w2 := (I12_5 * D1_5 * FU_5 * I12_5 * FU_5 * D1_5) ^ 2
  let w2i := I12_5 * w2 * I12_5
  let c2 := (D1_5 * FU_5) ^ 2 * w2 * (FU_5 * D1_5) ^ 2
  let c2i := (D1_5 * FU_5) ^ 2 * w2i * (FU_5 * D1_5) ^ 2
  let b := (D1_5 * FU_5 * D1_5) * w2 * (D1_5 * FU_5 * D1_5)
  have hw2 : w2 ∈ H := H.pow_mem
    (H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem hI hD) hF) hI) hF) hD) 2
  have hw2i : w2i ∈ H := H.mul_mem (H.mul_mem hI hw2) hI
  have hDF2 := H.pow_mem (H.mul_mem hD hF) 2; have hFD2 := H.pow_mem (H.mul_mem hF hD) 2
  have hDFD := H.mul_mem (H.mul_mem hD hF) hD
  have hmem : w2 * c2 * w2i * c2i * b ^ 2 ∈ H :=
    H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem hw2 (H.mul_mem (H.mul_mem hDF2 hw2) hFD2)) hw2i)
      (H.mul_mem (H.mul_mem hDF2 hw2i) hFD2)) (H.pow_mem (H.mul_mem (H.mul_mem hDFD hw2) hDFD) 2)
  have hW : eslVal w2 = Matrix.of ![![1, 2, 1, 0, 0], ![0, 1, 0, 0, 0], ![0, 0, 1, 0, 0],
      ![0, 0, 0, 1, 0], ![0, 0, 0, 0, 1]] := by
    simp only [w2, eslVal_pow, eslVal_mul, eslVal_I12_5, eslVal_D1_5, eslVal_FU_5]; decide
  have hWi : eslVal w2i = Matrix.of ![![1, -2, -1, 0, 0], ![0, 1, 0, 0, 0], ![0, 0, 1, 0, 0],
      ![0, 0, 0, 1, 0], ![0, 0, 0, 0, 1]] := by
    simp only [w2i, eslVal_mul, hW, eslVal_I12_5]; decide
  have hC2 : eslVal c2 = Matrix.of ![![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0], ![0, 0, 1, 2, 1],
      ![0, 0, 0, 1, 0], ![0, 0, 0, 0, 1]] := by
    simp only [c2, eslVal_mul, eslVal_pow, hW, eslVal_D1_5, eslVal_FU_5]; decide
  have hC2i : eslVal c2i = Matrix.of ![![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0], ![0, 0, 1, -2, -1],
      ![0, 0, 0, 1, 0], ![0, 0, 0, 0, 1]] := by
    simp only [c2i, eslVal_mul, eslVal_pow, hWi, eslVal_D1_5, eslVal_FU_5]; decide
  have hB : eslVal b = Matrix.of ![![1, 0, 0, -1, -2], ![0, 1, 0, 0, 0], ![0, 0, 1, 0, 0],
      ![0, 0, 0, 1, 0], ![0, 0, 0, 0, 1]] := by
    simp only [b, eslVal_mul, hW, eslVal_D1_5, eslVal_FU_5]; decide
  rwa [show w2 * c2 * w2i * c2i * b ^ 2 = eslTransvection (by decide : (0 : Fin 5) ≠ 4) (-3 : ℤ)
    from esl_ext (by
      simp only [eslVal_mul, eslVal_pow, hW, hC2, hWi, hC2i, hB, eslVal_eslTransvection]; decide)]
    at hmem
/-- **Sharp repaired theorem for `{D_1, F_U, I_12}`**: for every prime $p \ne 3$, the mod-$p$
reduction of `{D_1, F_U, I_12}` is a minimal 3-involution generating set of
`ESL (Fin 5) (ZMod p)`. -/
theorem closure_D1_FU_I12_zmod_eq_top_of_ne_three (p : ℕ) [Fact p.Prime] (hp3 : p ≠ 3) :
    Subgroup.closure ({mapESL (Int.castRingHom (ZMod p)) D1_5,
      mapESL (Int.castRingHom (ZMod p)) FU_5,
      mapESL (Int.castRingHom (ZMod p)) I12_5} : Set (ESL (Fin 5) (ZMod p))) = ⊤ := by
  let f := Int.castRingHom (ZMod p)
  set S : Set (ESL (Fin 5) (ZMod p)) := {mapESL f D1_5, mapESL f FU_5, mapESL f I12_5}
  set H := Subgroup.closure S
  have htneg3 : eslTransvection (by decide : (0 : Fin 5) ≠ 4) (-3 : ZMod p) ∈ H := by
    have hm := Subgroup.mem_map_of_mem (mapESL f)
      eslTransvection_04_neg_three_mem_closure_D1_FU_I12
    rw [MonoidHom.map_closure, Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton,
      mapESL_eslTransvection] at hm; simpa [f, S, H] using hm
  have hne3 : (-3 : ZMod p) ≠ 0 := fun h0 ↦ hp3 <|
    (Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_three).mp
      ((ZMod.natCast_eq_zero_iff 3 p).mp (by linear_combination -h0))
  have h04 : (0 : Fin 5) ≠ (cyclePerm 5).symm 0 := by decide
  have ht04 : eslTransvection h04 (1 : ZMod p) ∈ H := by
    have hpow := H.pow_mem htneg3 ((-3 : ZMod p)⁻¹).val
    rw [eslTransvection_pow, nsmul_eq_mul, ZMod.natCast_zmod_val, inv_mul_cancel₀ hne3] at hpow
    rwa [show eslTransvection h04 (1 : ZMod p) =
      eslTransvection (by decide : (0 : Fin 5) ≠ 4) (1 : ZMod p) from esl_ext rfl]
  have hFD_int : IsSignedPermMatrix (FU_5 * D1_5) (cyclePerm 5).symm ![-1, 1, -1, 1, -1] :=
    ⟨fun j ↦ by simp only [eslVal_mul, eslVal_FU_5, eslVal_D1_5]; fin_cases j <;> decide,
     fun j ↦ by fin_cases j <;> simp⟩
  have hFD_mem : mapESL f (FU_5 * D1_5) ∈ H := by
    rw [map_mul]; exact H.mul_mem (Subgroup.subset_closure (by simp [S]))
      (Subgroup.subset_closure (by simp [S]))
  have hsl := slSubgroupESL_le_of_all_unit_transvections_zmod <|
    all_unit_transvections_of_step_and_transitive hFD_mem (isSignedPermMatrix_mapESL f hFD_int)
      (trans_symm_of_trans (cyclePerm_transitive 5)) h04 ht04
  have hdetI : (eslVal (mapESL f I12_5)).det = -1 := by
    rw [eslVal_mapESL]; change (f.mapMatrix (eslVal I12_5)).det = -1
    rw [← RingHom.map_det, det_I12_5, map_neg, map_one]
  exact closure_eq_top_of_slSubgroupESL_le_of_det_eq_neg_one hsl (by simp [S]) hdetI
end ThmD1FUI12

/-! ### 8. Theorem for `ESL_n(𝔽₃)`: Erratum Counterexamples and Sharp Odd-Dimension Repair -/

section ThmESL3
private noncomputable def refl01_F3 (m : ℕ) (hm : 3 ≤ m) (c : ZMod 3) : ESL (Fin m) (ZMod 3) :=
  elemDiagESL ⟨0, by omega⟩ *
    eslTransvection (show (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ by simp) (-c)
private theorem refl01_F3_mulVec {m : ℕ} (hm : 3 ≤ m) (c : ZMod 3) (v : Fin m → ZMod 3)
    (i : Fin m) :
    (eslVal (refl01_F3 m hm c) *ᵥ v) i =
      if i.1 = 0 then -v ⟨0, by omega⟩ + c * v ⟨1, by omega⟩ else v i := by
  rw [refl01_F3, eslVal_mul, ← Matrix.mulVec_mulVec, eslVal_elemDiagESL, Matrix.mulVec_diagonal,
    eslVal_eslTransvection, Matrix.transvection, Matrix.add_mulVec, Matrix.one_mulVec,
    Pi.add_apply]
  have hsingle : (Matrix.single (⟨0, by omega⟩ : Fin m) ⟨1, by omega⟩ (-c) *ᵥ v) i =
      if i = ⟨0, by omega⟩ then (-c) * v ⟨1, by omega⟩ else 0 := by
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ⟨1, by omega⟩]
    · by_cases hi : i = ⟨0, by omega⟩ <;> simp [hi, Ne.symm]
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hsingle]; by_cases hi : i = ⟨0, by omega⟩
  · subst hi; simp; ring
  · simp [hi, show i.1 ≠ 0 from fun h ↦ hi (Fin.ext h)]
private theorem isInvolution_refl01_F3 {m : ℕ} (hm : 3 ≤ m) (c : ZMod 3) :
    Group.IsInvolution (refl01_F3 m hm c) := by
  rw [Group.isInvolution_iff]; refine ⟨?_, fun h ↦ ?_⟩
  · apply esl_eq_of_mulVec_single; intro j; ext i
    rw [eslVal_pow, sq, eslVal_one, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, refl01_F3_mulVec]
    by_cases hi0 : i.1 = 0
    · simp only [hi0, ↓reduceIte, refl01_F3_mulVec, one_ne_zero]
      rw [show i = ⟨0, by omega⟩ from Fin.ext hi0]; ring
    · simp [hi0, refl01_F3_mulVec]
  · have h0 := congrFun (congrArg (fun g ↦ eslVal g *ᵥ Pi.single ⟨0, by omega⟩ (1 : ZMod 3)) h)
      ⟨0, by omega⟩
    rw [refl01_F3_mulVec, eslVal_one, Matrix.one_mulVec] at h0
    simp only [↓reduceIte, Pi.single_eq_same] at h0
    rw [Pi.single_eq_of_ne (show (⟨1, by omega⟩ : Fin m) ≠ ⟨0, by omega⟩ by simp),
      mul_zero, add_zero] at h0; revert h0; decide
private theorem elemDiag_notMem_lineStabilizer_F3 {m : ℕ} (hm : 3 ≤ m) {v : Fin m → ZMod 3}
    (hv0 : v ⟨0, by omega⟩ ≠ 0) (hv1 : v ⟨1, by omega⟩ ≠ 0) :
    elemDiagESL (n := Fin m) (R := ZMod 3) ⟨0, by omega⟩ ∉ lineStabilizer v := by
  rintro ⟨c, -, hc⟩
  have h0 := congrFun hc ⟨0, by omega⟩; have h1 := congrFun hc ⟨1, by omega⟩
  have h10 : (⟨1, by omega⟩ : Fin m) ≠ ⟨0, by omega⟩ := by simp
  simp only [eslVal_elemDiagESL, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul,
    Function.update_self, Function.update_of_ne h10, one_mul, neg_one_mul] at h0 h1
  have hc1 : c = 1 := mul_right_cancel₀ hv1 (by simpa [one_mul] using h1.symm)
  have h2 : (2 : ZMod 3) * v ⟨0, by omega⟩ = 0 := by
    rw [hc1, one_mul] at h0; linear_combination -h0
  exact hv0 ((mul_eq_zero.mp h2).resolve_left (by decide))

/-- Paper's involution $P_{12} \in \mathrm{ESL}_m(\mathbb{F}_3)$ (with $p - 1 = 2$ at entry
$(0, 1)$). -/
noncomputable def P12_dim_F3 (m : ℕ) (hm : 3 ≤ m) : ESL (Fin m) (ZMod 3) := refl01_F3 m hm 2
/-- Repaired involution $I_{12} \in \mathrm{ESL}_m(\mathbb{F}_3)$ (with $1$ at entry $(0, 1)$).
-/
noncomputable def I12_dim_F3 (m : ℕ) (hm : 3 ≤ m) : ESL (Fin m) (ZMod 3) := refl01_F3 m hm 1
/-- Anti-diagonal involution $-D_0 \in \mathrm{ESL}_m(\mathbb{F}_3)$. -/
noncomputable def negD0_dim_F3 (m : ℕ) : ESL (Fin m) (ZMod 3) := permESL (antiDiagPerm m)
/-- Involution $F_U \in \mathrm{ESL}_m(\mathbb{F}_3)$ reversing $\{0, \dots, m - 2\}$ and fixing
$m - 1$. -/
noncomputable def FU_dim_F3 (m : ℕ) : ESL (Fin m) (ZMod 3) := permESL (upperFlipPerm m)
theorem isInvolution_I12_dim_F3 {m : ℕ} (hm : 3 ≤ m) : Group.IsInvolution (I12_dim_F3 m hm) :=
  isInvolution_refl01_F3 hm 1
theorem isInvolution_P12_dim_F3 {m : ℕ} (hm : 3 ≤ m) : Group.IsInvolution (P12_dim_F3 m hm) :=
  isInvolution_refl01_F3 hm 2
theorem isInvolution_negD0_dim_F3 {m : ℕ} (hm : 3 ≤ m) : Group.IsInvolution (negD0_dim_F3 m) :=
  isInvolution_antiDiag hm
theorem isInvolution_FU_dim_F3 {m : ℕ} (hm : 3 ≤ m) : Group.IsInvolution (FU_dim_F3 m) :=
  isInvolution_upperFlip hm

/-- **Erratum counterexample for Theorem (`ESL_n(𝔽₃)`)**: for EVERY $m \ge 3$, `{P_12, -D_0, F_U}`
fixes the all-ones vector $(1, \dots, 1)^T$, hence does NOT generate `ESL (Fin m) (ZMod 3)`. -/
theorem closure_P12_negD0_FU_esl_F3_ne_top {m : ℕ} (hm : 3 ≤ m) :
    Subgroup.closure ({P12_dim_F3 m hm, negD0_dim_F3 m, FU_dim_F3 m} :
      Set (ESL (Fin m) (ZMod 3))) ≠ ⊤ := by
  let v : Fin m → ZMod 3 := fun _ ↦ 1
  have hle : Subgroup.closure ({P12_dim_F3 m hm, negD0_dim_F3 m, FU_dim_F3 m} :
      Set (ESL (Fin m) (ZMod 3))) ≤ lineStabilizer v := by
    rw [Subgroup.closure_le]; rintro x (rfl | rfl | rfl)
    · refine ⟨1, by decide, funext fun i ↦ ?_⟩; rw [P12_dim_F3, refl01_F3_mulVec]
      by_cases hi0 : i.1 = 0
      · simp only [hi0, ↓reduceIte, Pi.smul_apply, smul_eq_mul, one_mul, v]; decide
      · simp [hi0, v]
    · exact ⟨1, by decide, funext fun i ↦ by rw [negD0_dim_F3, permESL_mulVec]; simp [v]⟩
    · exact ⟨1, by decide, funext fun i ↦ by rw [FU_dim_F3, permESL_mulVec]; simp [v]⟩
  intro htop
  exact elemDiag_notMem_lineStabilizer_F3 hm (v := v)
    (by decide) (by decide) (hle (htop ▸ trivial))
/-- **Erratum counterexample for the matrix cube in `ESL_3(𝔽₃)`**: the element
$P = P_{12} ((-D_0) F_U P_{12} F_U (-D_0))$ satisfies $(P^3)_{1,2} = 2 \ne 0$ in $\mathbb{F}_3$,
hence $P^3 \ne -t_{13}$. -/
theorem P_cube_F3_ne_neg_t13 :
    let P := P12_dim_F3 3 (by decide) *
      (negD0_dim_F3 3 * FU_dim_F3 3 * P12_dim_F3 3 (by decide) * FU_dim_F3 3 * negD0_dim_F3 3)
    (eslVal (P ^ 3)) 1 2 = 2 ∧
    P ^ 3 ≠ negOneESL * eslTransvection (by decide : (0 : Fin 3) ≠ 2) (1 : ZMod 3) := by
  intro P
  have hP12 : eslVal (P12_dim_F3 3 (by decide)) =
      Matrix.of ![![2, 2, 0], ![0, 1, 0], ![0, 0, 1]] := by
    ext i j; rw [P12_dim_F3, refl01_F3, eslVal_mul, eslVal_elemDiagESL, Matrix.diagonal_mul,
      eslVal_eslTransvection]; fin_cases i <;> fin_cases j <;> decide
  have hD0 : eslVal (negD0_dim_F3 3) = Matrix.of ![![0, 0, 1], ![0, 1, 0], ![1, 0, 0]] := by
    ext i j; rw [negD0_dim_F3, eslVal_permESL]; fin_cases i <;> fin_cases j <;> decide
  have hFU : eslVal (FU_dim_F3 3) = Matrix.of ![![0, 1, 0], ![1, 0, 0], ![0, 0, 1]] := by
    ext i j; rw [FU_dim_F3, eslVal_permESL]; fin_cases i <;> fin_cases j <;> decide
  have h12 : (eslVal (P ^ 3)) 1 2 = 2 := by
    simp only [P, eslVal_pow, eslVal_mul, hP12, hD0, hFU]; decide
  refine ⟨h12, fun heq ↦ ?_⟩
  have h' := congrFun (congrFun (congrArg eslVal heq) 1) 2
  rw [h12, eslVal_mul, eslVal_negOneESL, eslVal_eslTransvection] at h'; revert h'; decide
/-- **Parity obstruction for `{I_12, -D_0, F_U}` over $\mathbb{F}_3$**: for every EVEN $m \ge 4$,
all three generators preserve the alternating line $\mathrm{span}\{(1, 2, 1, 2, \dots)^T\}$, so
`{I_12, -D_0, F_U}` does NOT generate `ESL (Fin m) (ZMod 3)`. -/
theorem closure_I12_negD0_FU_esl_F3_ne_top_of_even {m : ℕ} (hm : 3 ≤ m) (heven : Even m) :
    Subgroup.closure ({I12_dim_F3 m hm, negD0_dim_F3 m, FU_dim_F3 m} :
      Set (ESL (Fin m) (ZMod 3))) ≠ ⊤ := by
  let v : Fin m → ZMod 3 := fun i ↦ if Even i.1 then 1 else 2
  have hle : Subgroup.closure ({I12_dim_F3 m hm, negD0_dim_F3 m, FU_dim_F3 m} :
      Set (ESL (Fin m) (ZMod 3))) ≤ lineStabilizer v := by
    rw [Subgroup.closure_le]; rintro x (rfl | rfl | rfl)
    · refine ⟨1, by decide, funext fun i ↦ ?_⟩; rw [I12_dim_F3, refl01_F3_mulVec]
      by_cases hi0 : i.1 = 0
      · have h0 : Even (0 : ℕ) := ⟨0, rfl⟩; have h1 : ¬ Even (1 : ℕ) := by decide
        simp only [hi0, ↓reduceIte, Pi.smul_apply, smul_eq_mul, one_mul, v, h0, h1]; decide
      · simp [hi0, v]
    · refine ⟨2, by decide, funext fun i ↦ ?_⟩; rw [negD0_dim_F3, permESL_mulVec]
      simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, v, antiDiagPerm,
        Equiv.coe_fn_mk]
      rcases heven with ⟨k, hk⟩; have hi := i.2
      by_cases he : Even i.1
      · simp [he, show ¬ Even (m - 1 - i.1) by rcases he with ⟨r, hr⟩; rw [Nat.even_iff]; omega]
      · simp only [he, show Even (m - 1 - i.1) by rw [Nat.even_iff] at he ⊢; omega, ↓reduceIte]
        decide
    · refine ⟨1, by decide, funext fun i ↦ ?_⟩; rw [FU_dim_F3, permESL_mulVec]
      simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, one_mul, v, upperFlipPerm,
        Equiv.coe_fn_mk]
      rcases heven with ⟨k, hk⟩; have hi := i.2
      by_cases hlt : i.1 < m - 1
      · simp only [hlt, ↓reduceDIte]
        by_cases he : Even i.1
        · simp [he, show Even (m - 2 - i.1) by rcases he with ⟨r, hr⟩; rw [Nat.even_iff]; omega]
        · simp [he, show ¬ Even (m - 2 - i.1) by rw [Nat.even_iff] at he ⊢; omega]
      · simp [hlt]
  intro htop
  have hv1 : v ⟨1, by omega⟩ = 2 := by
    have hnot : ¬ Even (1 : ℕ) := by decide
    simp only [v, hnot, ↓reduceIte]
  exact elemDiag_notMem_lineStabilizer_F3 hm (v := v)
    (by simp [v]) (by rw [hv1]; decide) (hle (htop ▸ trivial))
private theorem signedCycle_pow_mulVec_single {m : ℕ} (hm : 3 ≤ m) {W : ESL (Fin m) (ZMod 3)}
    (hW0 : eslVal W *ᵥ Pi.single ⟨0, by omega⟩ 1 = -Pi.single ⟨0, by omega⟩ 1)
    (hWstep : ∀ (j : ℕ), 1 ≤ j → ∀ (hjm : j < m - 1),
      eslVal W *ᵥ Pi.single ⟨j, by omega⟩ 1 = Pi.single ⟨j + 1, by omega⟩ 1)
    (hWlast : eslVal W *ᵥ Pi.single ⟨m - 1, by omega⟩ 1 = -Pi.single ⟨1, by omega⟩ 1) :
    ∀ (k : ℕ) (hk : k ≤ m - 1),
      (eslVal (W ^ k) *ᵥ Pi.single ⟨0, by omega⟩ 1 =
        (-1 : ZMod 3) ^ k • Pi.single ⟨0, by omega⟩ 1) ∧
      ∀ (j : ℕ), 1 ≤ j → ∀ (hjm : j < m),
        (∀ hlt : j + k < m, eslVal (W ^ k) *ᵥ Pi.single ⟨j, hjm⟩ 1 = Pi.single ⟨j + k, hlt⟩ 1) ∧
        (m ≤ j + k →
          eslVal (W ^ k) *ᵥ Pi.single ⟨j, hjm⟩ 1 = -Pi.single ⟨j + k - (m - 1), by omega⟩ 1) := by
  intro k; induction k with
  | zero =>
    intro _; refine ⟨by rw [pow_zero, eslVal_one, Matrix.one_mulVec, pow_zero, one_smul],
      fun j _ hjm ↦ ⟨fun _ ↦ by rw [pow_zero, eslVal_one, Matrix.one_mulVec]; rfl,
        fun _ ↦ by omega⟩⟩
  | succ k ih =>
    intro hk; obtain ⟨ih0, ihj⟩ := ih (by omega)
    refine ⟨by rw [pow_succ', eslVal_mul, ← Matrix.mulVec_mulVec, ih0, Matrix.mulVec_smul, hW0,
        pow_succ', smul_neg, ← neg_smul, neg_one_mul],
      fun j hj1 hjm ↦ ⟨fun hlt' ↦ ?_, fun hge' ↦ ?_⟩⟩
    · rw [pow_succ', eslVal_mul, ← Matrix.mulVec_mulVec, (ihj j hj1 hjm).1 (by omega)]
      simpa [add_assoc] using hWstep (j + k) (by omega) (by omega)
    · rw [pow_succ', eslVal_mul, ← Matrix.mulVec_mulVec]
      by_cases hlt : j + k < m
      · rw [(ihj j hj1 hjm).1 hlt,
          show (⟨j + k, hlt⟩ : Fin m) = ⟨m - 1, by omega⟩ from Fin.ext (by dsimp; omega), hWlast,
          show (⟨j + (k + 1) - (m - 1), by omega⟩ : Fin m) = ⟨1, by omega⟩ from
            Fin.ext (by dsimp; omega)]
      · rw [(ihj j hj1 hjm).2 (by omega), Matrix.mulVec_neg,
          hWstep (j + k - (m - 1)) (by omega) (by omega)]
        congr 2; exact Fin.ext (by dsimp; omega)
private theorem two_smul_two_zmod3 : (2 : ℕ) • (2 : ZMod 3) = 1 := by decide
private theorem I12_dim_F3_mulVec_single {m : ℕ} (hm : 3 ≤ m) (j : Fin m) :
    eslVal (I12_dim_F3 m hm) *ᵥ Pi.single j 1 =
      if j.1 = 0 then -Pi.single ⟨0, by omega⟩ 1
      else if j.1 = 1 then Pi.single ⟨0, by omega⟩ 1 + Pi.single ⟨1, by omega⟩ 1
      else Pi.single j 1 := by
  ext i; rw [I12_dim_F3, refl01_F3_mulVec]
  by_cases hj0 : j.1 = 0
  · rw [show j = ⟨0, by omega⟩ from Fin.ext hj0]
    by_cases hi0 : i.1 = 0
    · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0]; simp
    · simp [hi0, show i ≠ ⟨0, by omega⟩ from fun h ↦ hi0 (congrArg Fin.val h)]
  · by_cases hj1 : j.1 = 1
    · rw [show j = ⟨1, by omega⟩ from Fin.ext hj1]
      by_cases hi0 : i.1 = 0
      · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0]; simp
      · simp [hi0, show i ≠ ⟨0, by omega⟩ from fun h ↦ hi0 (congrArg Fin.val h)]
    · simp only [hj0, hj1, ↓reduceIte]
      by_cases hi0 : i.1 = 0
      · have h0j : (⟨0, by omega⟩ : Fin m) ≠ j := fun h ↦ hj0 (congrArg Fin.val h).symm
        have h1j : (⟨1, by omega⟩ : Fin m) ≠ j := fun h ↦ hj1 (congrArg Fin.val h).symm
        have hij : i ≠ j := fun h ↦ hj0 (hi0 ▸ congrArg Fin.val h).symm
        rw [ite_eq_left_iff.mpr fun h ↦ (h hi0).elim,
          Pi.single_eq_of_ne h0j, Pi.single_eq_of_ne h1j, Pi.single_eq_of_ne hij]; ring
      · rw [ite_eq_right_iff.mpr fun h ↦ (hi0 h).elim]
private theorem rho01_eval {m : ℕ} (hm : 3 ≤ m) [NeZero m] (j : Fin m) :
    let ρ := antiDiagPerm m * ((cyclePerm m).symm * (cyclePerm m).symm)
    ρ (ρ j) = j ∧ ρ ⟨0, by omega⟩ = ⟨1, by omega⟩ ∧ ρ ⟨1, by omega⟩ = ⟨0, by omega⟩ ∧
      (2 ≤ j.1 → 2 ≤ (ρ j).1) := by
  intro ρ
  have hval : ∀ k : Fin m, (ρ k).1 =
      if k.1 = 0 then 1 else if k.1 = 1 then 0 else m + 1 - k.1 := fun k ↦ by
    have hk := k.2; change m - 1 - (((k.1 + (m - 1)) % m + (m - 1)) % m) = _
    by_cases h0 : k.1 = 0
    · simp only [h0, ↓reduceIte, zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m)]
      rw [show m - 1 + (m - 1) = (m - 2) + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : m - 2 < m)]; omega
    · by_cases h1 : k.1 = 1
      · simp only [h1, one_ne_zero, ↓reduceIte]
        rw [show 1 + (m - 1) = m by omega, Nat.mod_self, zero_add,
          Nat.mod_eq_of_lt (by omega : m - 1 < m)]; omega
      · simp only [h0, h1, ↓reduceIte]
        rw [show k.1 + (m - 1) = (k.1 - 1) + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : k.1 - 1 < m),
          show k.1 - 1 + (m - 1) = (k.1 - 2) + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : k.1 - 2 < m)]; omega
  refine ⟨Fin.ext ?_, Fin.ext (by simp [hval]), Fin.ext (by simp [hval]), fun hj ↦ ?_⟩
  · have hj2 := j.2; rw [hval, hval]; by_cases h0 : j.1 = 0
    · simp [h0]
    · by_cases h1 : j.1 = 1
      · simp [h1]
      · simp only [h0, h1, ↓reduceIte, show m + 1 - j.1 ≠ 0 by omega,
          show m + 1 - j.1 ≠ 1 by omega]; omega
  · have hj2 := j.2; rw [hval, ite_eq_right_iff.mpr fun h ↦ by omega,
      ite_eq_right_iff.mpr fun h ↦ by omega]; omega

/-- **Sharp repaired theorem for `ESL_n(𝔽₃)`**: for every ODD $m \ge 3$, `{I_12, -D_0, F_U}` is a
minimal 3-involution generating set of `ESL (Fin m) (ZMod 3)` (minimality is given by
`not_closure_pair_involutions_esl_zmod hm 3`). -/
theorem closure_I12_negD0_FU_esl_F3_eq_top_of_odd {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) :
    Subgroup.closure ({I12_dim_F3 m hm, negD0_dim_F3 m, FU_dim_F3 m} :
      Set (ESL (Fin m) (ZMod 3))) = ⊤ := by
  have : NeZero m := ⟨by omega⟩
  set S : Set (ESL (Fin m) (ZMod 3)) := {I12_dim_F3 m hm, negD0_dim_F3 m, FU_dim_F3 m}
  set H := Subgroup.closure S
  have hI : I12_dim_F3 m hm ∈ H := Subgroup.subset_closure (by simp [S])
  have hD : negD0_dim_F3 m ∈ H := Subgroup.subset_closure (by simp [S])
  have hF : FU_dim_F3 m ∈ H := Subgroup.subset_closure (by simp [S])
  let e : Fin m → (Fin m → ZMod 3) := fun j ↦ Pi.single j 1
  let e0 : Fin m := ⟨0, by omega⟩; let e1 : Fin m := ⟨1, by omega⟩
  have hI_e0 : eslVal (I12_dim_F3 m hm) *ᵥ e e0 = -e e0 := by
    simpa [e, e0] using I12_dim_F3_mulVec_single hm e0
  have hI_e1 : eslVal (I12_dim_F3 m hm) *ᵥ e e1 = e e0 + e e1 := by
    simpa [e, e0, e1] using I12_dim_F3_mulVec_single hm e1
  have hI_ej : ∀ j : Fin m, 2 ≤ j.1 → eslVal (I12_dim_F3 m hm) *ᵥ e j = e j := fun j hj ↦ by
    simpa [e, show j.1 ≠ 0 by omega, show j.1 ≠ 1 by omega] using I12_dim_F3_mulVec_single hm j
  let C : ESL (Fin m) (ZMod 3) := negD0_dim_F3 m * FU_dim_F3 m
  have hCmem : C ∈ H := H.mul_mem hD hF
  have hCeq : C = permESL (cyclePerm m).symm := antiDiag_mul_upperFlip_eq (m := m) (R := ZMod 3)
  have hC_e : ∀ j : Fin m, eslVal C *ᵥ e j = e (cyclePerm m j) := fun j ↦ by
    rw [hCeq, permESL_mulVec]; ext i; simp [e, Pi.single_apply, Equiv.symm_apply_eq]
  let ρ := antiDiagPerm m * ((cyclePerm m).symm * (cyclePerm m).symm)
  let R : ESL (Fin m) (ZMod 3) := C ^ 2 * negD0_dim_F3 m
  have hReq : R = permESL ρ := by simp only [R, sq, hCeq, negD0_dim_F3, permESL_mul, ρ]
  have hρ_inv : ∀ j : Fin m, ρ (ρ j) = j := fun j ↦ (rho01_eval hm j).1
  have hρ_e0 : ρ e0 = e1 := (rho01_eval hm e0).2.1
  have hρ_e1 : ρ e1 = e0 := (rho01_eval hm e0).2.2.1
  have hR_e : ∀ j : Fin m, eslVal R *ᵥ e j = e (ρ j) := fun j ↦ by
    rw [hReq, permESL_mulVec]; ext i
    simp [e, Pi.single_apply,
      show ρ i = j ↔ i = ρ j from ⟨fun h ↦ by rw [← h, hρ_inv], fun h ↦ by rw [h, hρ_inv]⟩]
  let I10 : ESL (Fin m) (ZMod 3) := R * I12_dim_F3 m hm * R
  have hI10mem : I10 ∈ H :=
    have hR := H.mul_mem (H.pow_mem hCmem 2) hD; H.mul_mem (H.mul_mem hR hI) hR
  have hI10_e0 : eslVal I10 *ᵥ e e0 = e e0 + e e1 := by
    simp only [I10, eslVal_mul, ← Matrix.mulVec_mulVec, hR_e, hρ_e0, hI_e1, Matrix.mulVec_add,
      hρ_e1, add_comm]
  have hI10_e1 : eslVal I10 *ᵥ e e1 = -e e1 := by
    simp only [I10, eslVal_mul, ← Matrix.mulVec_mulVec, hR_e, hρ_e1, hI_e0, Matrix.mulVec_neg,
      hρ_e0]
  have hI10_ej : ∀ j : Fin m, 2 ≤ j.1 → eslVal I10 *ᵥ e j = e j := fun j hj ↦ by
    simp only [I10, eslVal_mul, ← Matrix.mulVec_mulVec, hR_e,
      hI_ej (ρ j) ((rho01_eval hm j).2.2.2 hj), hρ_inv]
  let S01 : ESL (Fin m) (ZMod 3) := I12_dim_F3 m hm * I10 * I12_dim_F3 m hm
  have hS01_e0 : eslVal S01 *ᵥ e e0 = -e e1 := by
    simp only [S01, eslVal_mul, ← Matrix.mulVec_mulVec, hI_e0, Matrix.mulVec_neg, hI10_e0,
      Matrix.mulVec_add, hI_e1]; ext i; simp only [Pi.neg_apply, Pi.add_apply]; ring
  have hS01_e1 : eslVal S01 *ᵥ e e1 = -e e0 := by
    simp only [S01, eslVal_mul, ← Matrix.mulVec_mulVec, hI_e1, Matrix.mulVec_add, hI10_e0,
      hI10_e1, Matrix.mulVec_neg, hI_e0]; ext i; simp only [Pi.add_apply, Pi.neg_apply]; ring
  have hS01_ej : ∀ j : Fin m, 2 ≤ j.1 → eslVal S01 *ᵥ e j = e j := fun j hj ↦ by
    simp only [S01, eslVal_mul, ← Matrix.mulVec_mulVec, hI_ej j hj, hI10_ej j hj]
  let W : ESL (Fin m) (ZMod 3) := S01 * C
  have hWmem : W ∈ H := H.mul_mem (H.mul_mem (H.mul_mem hI hI10mem) hI) hCmem
  have hc0 : cyclePerm m e0 = e1 := Fin.ext (Nat.mod_eq_of_lt (by omega : 1 < m))
  have hW0 : eslVal W *ᵥ e e0 = -e e0 := by
    rw [eslVal_mul, ← Matrix.mulVec_mulVec, hC_e, hc0, hS01_e1]
  have hWstep : ∀ (j : ℕ), 1 ≤ j → ∀ (hjm : j < m - 1),
      eslVal W *ᵥ e ⟨j, by omega⟩ = e ⟨j + 1, by omega⟩ := fun j hj1 hjm ↦ by
    have hc : cyclePerm m ⟨j, by omega⟩ = ⟨j + 1, by omega⟩ :=
      Fin.ext (by dsimp [cyclePerm]; exact Nat.mod_eq_of_lt (by omega))
    rw [eslVal_mul, ← Matrix.mulVec_mulVec, hC_e, hc,
      hS01_ej ⟨j + 1, by omega⟩ (show 2 ≤ j + 1 by omega)]
  have hWlast : eslVal W *ᵥ e ⟨m - 1, by omega⟩ = -e e1 := by
    have hclast : cyclePerm m ⟨m - 1, by omega⟩ = e0 :=
      Fin.ext (by dsimp [cyclePerm, e0]; rw [Nat.sub_add_cancel (by omega : 1 ≤ m), Nat.mod_self])
    rw [eslVal_mul, ← Matrix.mulVec_mulVec, hC_e, hclast, hS01_e0]
  obtain ⟨hWm1_0, hWm1_j⟩ := signedCycle_pow_mulVec_single hm hW0 hWstep hWlast (m - 1) le_rfl
  rw [(show Even (m - 1) by rcases hodd with ⟨k, rfl⟩; exact ⟨k, by omega⟩).neg_one_pow,
    one_smul] at hWm1_0
  have hWm1_e0 : eslVal (W ^ (m - 1)) *ᵥ e e0 = e e0 := hWm1_0
  have hWm1_pos : ∀ j : Fin m, 1 ≤ j.1 → eslVal (W ^ (m - 1)) *ᵥ e j = -e j := fun j hj1 ↦ by
    simpa [e, show (⟨j.1 + (m - 1) - (m - 1), by have := j.2; omega⟩ : Fin m) = j from
      Fin.ext (by dsimp; omega)] using (hWm1_j j.1 hj1 j.2).2 (by omega)
  let T : ESL (Fin m) (ZMod 3) := I12_dim_F3 m hm * (W ^ (m - 1) * I12_dim_F3 m hm * W ^ (m - 1))
  have hTmem : T ∈ H :=
    H.mul_mem hI (H.mul_mem (H.mul_mem (H.pow_mem hWmem (m - 1)) hI) (H.pow_mem hWmem (m - 1)))
  have h01 : e0 ≠ cyclePerm m e0 := by rw [hc0]; simp [e0, e1]
  have hTeq : T = eslTransvection h01 2 := by
    apply esl_eq_of_mulVec_single; intro j; rw [eslTransvection_mulVec_single, hc0]
    change eslVal T *ᵥ e j = if j = e1 then e e1 + (2 : ZMod 3) • e e0 else e j
    by_cases hj0 : j = e0
    · rw [hj0, ite_eq_right_iff.mpr fun h ↦ ((show e0 ≠ e1 by simp [e0, e1]) h).elim]
      simp only [T, eslVal_mul, ← Matrix.mulVec_mulVec, hWm1_e0, hI_e0, Matrix.mulVec_neg,
        neg_neg]
    · by_cases hj1 : j = e1
      · rw [hj1, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
        have h1a : eslVal (W ^ (m - 1)) *ᵥ e e1 = -e e1 := hWm1_pos e1 le_rfl
        simp only [T, eslVal_mul, ← Matrix.mulVec_mulVec, h1a, Matrix.mulVec_neg, hI_e1, neg_add,
          Matrix.mulVec_add, hWm1_e0, neg_neg, hI_e0]
        ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      · rw [ite_eq_right_iff.mpr fun h ↦ (hj1 h).elim]
        have hj2 : 2 ≤ j.1 := by
          have : j.1 ≠ 0 := fun h ↦ hj0 (Fin.ext h)
          have : j.1 ≠ 1 := fun h ↦ hj1 (Fin.ext h); omega
        simp only [T, eslVal_mul, ← Matrix.mulVec_mulVec, hWm1_pos j (by omega),
          Matrix.mulVec_neg, hI_ej j hj2, neg_neg]
  have ht01 : eslTransvection h01 (1 : ZMod 3) ∈ H := by
    have hT2 := H.pow_mem hTmem 2; rwa [hTeq, eslTransvection_pow, two_smul_two_zmod3] at hT2
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hdetI : (eslVal (I12_dim_F3 m hm)).det = -1 := by
    rw [I12_dim_F3, refl01_F3, eslVal_mul, Matrix.det_mul, det_elemDiagESL,
      ← slToESL_transvection, eslVal_slToESL, SpecialLinearGroup.det_coe, mul_one]
  exact closure_eq_top_of_slSubgroupESL_le_of_det_eq_neg_one
    (slSubgroupESL_le_of_all_unit_transvections_zmod <|
      all_unit_transvections_of_step_and_transitive hCmem
        (antiDiag_mul_upperFlip_isSignedPerm (m := m) (R := ZMod 3))
        (cyclePerm_transitive m) h01 ht01) (by simp [S]) hdetI
end ThmESL3
end Papers.arxiv_2608_12643

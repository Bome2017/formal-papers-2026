module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eliseo Sarmiento-Rosales, José Alberto
   Guzmán-Vega, Juan Carlos Jiménez-Cervantes, "Generalized Hamming Weights of AJ-Gorenstein
   One-Point Codes", arXiv:2608.29508 (v1), https://arxiv.org/abs/2608.29508v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_29508.Defs

import TauCeti.FieldTheory.FunctionField.Differential.CanonicalDivisor
import TauCeti.FieldTheory.FunctionField.Differential.LocalComponent
import TauCeti.FieldTheory.FunctionField.Divisor.DisjointSupport

/-!
# Twisted Duality and the Upper–Lower Block Dictionary

This module formalizes Sections 5.1–5.2 of `arXiv:2608.29508v1`: twisted duality
`C_X(h Q)^{⊥_v} = C_X((N - h) Q)` along the one-point code flag for a fixed unit vector
`v : ι → kˣ`, the lower plateau `λ_j ≤ h < λ_{j + 1}` and reflected upper block
`N - λ_{j + 1} < h ≤ N - λ_j`, and the upper–lower block dictionary determining the dimensions
and generalized Hamming weight sets of both blocks from the `j`-th zero row `M_{j, s}`.

## Main declarations

* `Papers.arxiv_2608_29508.exists_units_scaledDual_onePointCode_eq`,
  `Papers.arxiv_2608_29508.exists_units_scaledDual_onePointCode_eq_of_mem_Icc`,
  `Papers.arxiv_2608_29508.coweightFinset_onePointCode_compl`: twisted duality and complementary
  coweight profiles along the one-point flag.
* `Papers.arxiv_2608_29508.lowerBlockSet`, `Papers.arxiv_2608_29508.upperBlockSet`: lower and
  upper pole-order blocks attached to row `j`.
* `Papers.arxiv_2608_29508.lower_block_eq_and_generalizedHammingWeight`,
  `Papers.arxiv_2608_29508.upper_block_finrank_and_ghwFinset`: the upper–lower block dictionary.

## Source correspondence

* `gHwAJG1pc.tex` (`arXiv:2608.29508v1`, Sections 5.1–5.2):
  `\label{prop:twisted-duality}`, `\label{thm:block-dictionary}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_29508

open TauCeti TauCeti.AlgebraicGeometry InformationTheory

/-! ### Twisted duality along the one-point flag -/

section TwistedDuality

variable {k F ι : Type*} [Field k] [Field F] [Algebra k F]

private theorem valuation_le_exp_neg_one_of_lt_one {Q : Place k F} {x : F}
    (hlt : Q.valuation x < 1) : Q.valuation x ≤ WithZero.exp (-1 : ℤ) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hpos := (Q.valuation_lt_one_iff_ord_pos hx).mp hlt
    rw [Q.valuation_eq_exp_neg_ord hx, WithZero.exp_le_exp]
    omega

private theorem repartitionDualComponent_apply_eq_evalAtRational_mul
    {D : Divisor k F} {ω : Module.Dual k ↥(repartitionSpace k F)}
    (hω : ω ∈ weilDifferentialFiltration D) {Q : Place k F} (hQ : Q.degree = 1)
    (hDQ : D.coeff Q = -1) (z : Q.integers) :
    repartitionDualComponent ω Q (z : F) =
      Q.evalAtRational hQ z * repartitionDualComponent ω Q 1 := by
  set c : k := Q.evalAtRational hQ z
  have hle : Q.valuation ((z : F) - algebraMap k F c) ≤ WithZero.exp (D.coeff Q) :=
    hDQ ▸ valuation_le_exp_neg_one_of_lt_one (Q.valuation_sub_evalAtRational_lt_one hQ z)
  have hkill := repartitionDualComponent_apply_eq_zero_of_le hω Q hle
  have hsmul : algebraMap k F c = c • (1 : F) := by rw [Algebra.smul_def, mul_one]
  rw [map_sub, hsmul, map_smul, smul_eq_mul, sub_eq_zero] at hkill
  exact hkill

variable [Fintype ι] {Q : Place k F} {P : ι → Place k F}

/-- **Twisted duality**: in an AJ-Gorenstein triple `(F / k, Q, P)`, there exists a fixed vector
of coordinate units `v : ι → kˣ` such that `C_X(h Q)^{⊥_v} = C_X((N - h) Q)` for every `h : ℤ`,
where `N = ajThreshold k F |ι|`. -/
theorem exists_units_scaledDual_onePointCode_eq (hAJ : IsAJGorenstein k F Q P) :
    ∃ v : ι → kˣ, ∀ h : ℤ,
      scaledDual (onePointCode Q P hAJ.degree_eval hAJ.ne_point h) v =
        onePointCode Q P hAJ.degree_eval hAJ.ne_point
          ((ajThreshold k F (Fintype.card ι) : ℤ) - h) := by
  have hF := hAJ.isFunctionField
  have hex := hAJ.isIntegrallyClosedIn
  obtain ⟨ω, hωmem, _, hW⟩ := hAJ.exists_weilDifferential_isGreatest
  set W : Divisor k F :=
    (ajThreshold k F (Fintype.card ι) : ℤ) • WeilDivisor.ofPoint Q - Divisor.goppaEvalDivisor P
  have hW_coeff (i : ι) : W.coeff (P i) = -1 := by
    rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_zsmul,
      WeilDivisor.coeff_ofPoint_of_ne (hAJ.ne_point i), mul_zero, zero_sub,
      Divisor.coeff_goppaEvalDivisor_apply hAJ.injective_eval i]
  have hv₀ (i : ι) : repartitionDualComponent ω (P i) 1 ≠ 0 := by
    intro h0
    set W' : Divisor k F := W + WeilDivisor.ofPoint (P i)
    have hmemW' : ω ∈ weilDifferentialFiltration W' := by
      rw [mem_weilDifferentialFiltration_iff_repartitionDualComponent_eq_zero hωmem]
      intro R x hx
      rcases eq_or_ne R (P i) with rfl | hR
      · have hcoeff : W'.coeff (P i) = 0 := by
          rw [WeilDivisor.coeff_add, hW_coeff i, WeilDivisor.coeff_ofPoint_self]
          omega
        have hx_int : x ∈ (P i).integers := by
          rw [(P i).mem_integers_iff]
          simpa [hcoeff] using hx
        rw [repartitionDualComponent_apply_eq_evalAtRational_mul hW.1 (hAJ.degree_eval i)
          (hW_coeff i) ⟨x, hx_int⟩, h0, mul_zero]
      · have hcoeff : W'.coeff R = W.coeff R := by
          rw [WeilDivisor.coeff_add, WeilDivisor.coeff_ofPoint_of_ne hR, add_zero]
        exact repartitionDualComponent_apply_eq_zero_of_le hW.1 R (hcoeff ▸ hx)
    have hle := WeilDivisor.coeff_le_coeff (hW.2 hmemW') (P i)
    rw [WeilDivisor.coeff_add, hW_coeff i, WeilDivisor.coeff_ofPoint_self] at hle
    omega
  let v : ι → kˣ := fun i ↦ Units.mk0 (repartitionDualComponent ω (P i) 1) (hv₀ i)
  refine ⟨v, fun h ↦ ?_⟩
  let G : Divisor k F := onePointDivisor Q h
  let G' : Divisor k F := onePointDivisor Q ((ajThreshold k F (Fintype.card ι) : ℤ) - h)
  have hW_sub : W - (G - Divisor.goppaEvalDivisor P) = G' := by
    simp only [W, G, G', onePointDivisor_def, sub_smul]
    abel
  have hmap :=
    map_riemannRochSpace_repartitionDualMulRight hF hex hW (G - Divisor.goppaEvalDivisor P)
  rw [hW_sub] at hmap
  have hdiff : Divisor.goppaDiffCode P G =
      (onePointCode Q P hAJ.degree_eval hAJ.ne_point
        ((ajThreshold k F (Fintype.card ι) : ℤ) - h)).map
        (monomialEquiv v (Equiv.refl ι)).toLinearMap := by
    ext w
    rw [Divisor.mem_goppaDiffCode_iff, Submodule.mem_map]
    constructor
    · rintro ⟨⟨η, hη⟩, rfl⟩
      rw [← hmap, Submodule.mem_map] at hη
      obtain ⟨x, hxG', rfl⟩ := hη
      refine ⟨onePointEvalLinearMap Q P hAJ.degree_eval hAJ.ne_point
          ((ajThreshold k F (Fintype.card ι) : ℤ) - h) ⟨x, hxG'⟩,
        mem_onePointCode_iff.mpr ⟨⟨x, hxG'⟩, rfl⟩, funext fun i ↦ ?_⟩
      simp only [LinearEquiv.coe_coe, monomialEquiv_apply, Equiv.refl_symm, Equiv.refl_apply,
        Divisor.goppaDiffLinearMap_apply, repartitionDualMulRight_apply,
        repartitionDualComponent_repartitionDualMul hF, mul_one, onePointEvalLinearMap_apply]
      have hx_int : x ∈ (P i).integers :=
        Divisor.mem_integers_of_mem_riemannRochSpace
          (coeff_onePointDivisor_of_ne (hAJ.ne_point i)
            ((ajThreshold k F (Fintype.card ι) : ℤ) - h)) hxG'
      rw [repartitionDualComponent_apply_eq_evalAtRational_mul hW.1 (hAJ.degree_eval i)
        (hW_coeff i) ⟨x, hx_int⟩, mul_comm]
      rfl
    · rintro ⟨c, hc, rfl⟩
      obtain ⟨⟨x, hxG'⟩, rfl⟩ := mem_onePointCode_iff.mp hc
      have hη : repartitionDualMulRight hF ω x ∈
          weilDifferentialFiltration (G - Divisor.goppaEvalDivisor P) := by
        rw [← hmap]
        exact Submodule.mem_map_of_mem hxG'
      refine ⟨⟨repartitionDualMulRight hF ω x, hη⟩, funext fun i ↦ ?_⟩
      simp only [LinearEquiv.coe_coe, monomialEquiv_apply, Equiv.refl_symm, Equiv.refl_apply,
        Divisor.goppaDiffLinearMap_apply, repartitionDualMulRight_apply,
        repartitionDualComponent_repartitionDualMul hF, mul_one, onePointEvalLinearMap_apply]
      have hx_int : x ∈ (P i).integers :=
        Divisor.mem_integers_of_mem_riemannRochSpace
          (coeff_onePointDivisor_of_ne (hAJ.ne_point i)
            ((ajThreshold k F (Fintype.card ι) : ℤ) - h)) hxG'
      rw [repartitionDualComponent_apply_eq_evalAtRational_mul hW.1 (hAJ.degree_eval i)
        (hW_coeff i) ⟨x, hx_int⟩, mul_comm]
      rfl
  have hdual := Divisor.goppaDiffCode_eq_euclideanDual_goppaEvalCode hF hex
    hAJ.injective_eval hAJ.degree_eval (fun i ↦ coeff_onePointDivisor_of_ne (hAJ.ne_point i) h)
  rw [scaledDual_def, onePointCode_def, ← hdual]
  change (Divisor.goppaDiffCode P G).map (monomialEquiv v⁻¹ (Equiv.refl ι)).toLinearMap = _
  rw [hdiff]
  ext y
  simp only [Submodule.mem_map, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
    have hfun : (monomialEquiv v⁻¹ (Equiv.refl ι)) ((monomialEquiv v (Equiv.refl ι)) c) = c :=
      funext fun i ↦ by
        rw [monomialEquiv_apply, monomialEquiv_apply]
        simp
    rwa [hfun]
  · intro hy
    refine ⟨_, ⟨y, hy, rfl⟩, funext fun i ↦ ?_⟩
    rw [monomialEquiv_apply, monomialEquiv_apply]
    simp

/-- Twisted duality restricted to the full-diagram interval `0 ≤ h ≤ N`. -/
theorem exists_units_scaledDual_onePointCode_eq_of_mem_Icc (hAJ : IsAJGorenstein k F Q P) :
    ∃ v : ι → kˣ, ∀ h : ℤ, 0 ≤ h → h ≤ ajThreshold k F (Fintype.card ι) →
      scaledDual (onePointCode Q P hAJ.degree_eval hAJ.ne_point h) v =
        onePointCode Q P hAJ.degree_eval hAJ.ne_point
          ((ajThreshold k F (Fintype.card ι) : ℤ) - h) := by
  obtain ⟨v, hv⟩ := exists_units_scaledDual_onePointCode_eq hAJ
  exact ⟨v, fun h _ _ ↦ hv h⟩

/-- Complementary coweight profile identity along the one-point flag:
`M(C_X(h Q)) = {0, ..., n - 1} \ {n - 1 - m | m ∈ M(C_X((N - h) Q))}`. -/
theorem coweightFinset_onePointCode_compl (hAJ : IsAJGorenstein k F Q P) (h : ℤ) :
    coweightFinset (onePointCode Q P hAJ.degree_eval hAJ.ne_point h) =
      Finset.range (Fintype.card ι) \
        (coweightFinset
          (onePointCode Q P hAJ.degree_eval hAJ.ne_point
            ((ajThreshold k F (Fintype.card ι) : ℤ) - h))).image
          (fun m ↦ Fintype.card ι - 1 - m) := by
  obtain ⟨v, hv⟩ := exists_units_scaledDual_onePointCode_eq hAJ
  have hv_compl := hv ((ajThreshold k F (Fintype.card ι) : ℤ) - h)
  have hsub : (ajThreshold k F (Fintype.card ι) : ℤ) -
      ((ajThreshold k F (Fintype.card ι) : ℤ) - h) = h := by abel
  rw [hsub] at hv_compl
  rw [← hv_compl, coweightFinset_scaledDual]

end TwistedDuality

/-! ### Upper and lower blocks and the block dictionary -/

section BlockDictionary

/-- The `j`-th **upper block** `{h : ℤ | N - λ_{j + 1} < h ≤ N - λ_j}` on the pole-order axis,
where `N = ajThreshold k F n`. -/
def upperBlockSet (k F : Type*) [Field k] [Field F] [Algebra k F]
    (Q : Place k F) (n j : ℕ) : Set ℤ :=
  {h : ℤ | (ajThreshold k F n : ℤ) - Q.weierstrassNongap (j + 1) < h ∧
    h ≤ (ajThreshold k F n : ℤ) - Q.weierstrassNongap j}

/-- Definitional formula for `upperBlockSet`. -/
theorem upperBlockSet_def (k F : Type*) [Field k] [Field F] [Algebra k F]
    (Q : Place k F) (n j : ℕ) :
    upperBlockSet k F Q n j =
      {h : ℤ | (ajThreshold k F n : ℤ) - Q.weierstrassNongap (j + 1) < h ∧
        h ≤ (ajThreshold k F n : ℤ) - Q.weierstrassNongap j} :=
  rfl

variable {k F ι : Type*} [Field k] [Field F] [Algebra k F]

/-- The `j`-th **lower block** `{h : ℤ | λ_j ≤ h < λ_{j + 1}}` on the pole-order axis. -/
def lowerBlockSet (Q : Place k F) (j : ℕ) : Set ℤ :=
  {h : ℤ | (Q.weierstrassNongap j : ℤ) ≤ h ∧ h < Q.weierstrassNongap (j + 1)}

/-- Definitional formula for `lowerBlockSet`. -/
theorem lowerBlockSet_def (Q : Place k F) (j : ℕ) :
    lowerBlockSet Q j =
      {h : ℤ | (Q.weierstrassNongap j : ℤ) ≤ h ∧ h < Q.weierstrassNongap (j + 1)} :=
  rfl

/-- Membership in `lowerBlockSet Q j`. -/
@[simp, grind =]
theorem mem_lowerBlockSet_iff {Q : Place k F} {j : ℕ} {h : ℤ} :
    h ∈ lowerBlockSet Q j ↔
      (Q.weierstrassNongap j : ℤ) ≤ h ∧ h < Q.weierstrassNongap (j + 1) :=
  Iff.rfl

/-- Membership in `upperBlockSet k F Q n j`. -/
@[simp, grind =]
theorem mem_upperBlockSet_iff {Q : Place k F} {n j : ℕ} {h : ℤ} :
    h ∈ upperBlockSet k F Q n j ↔
      (ajThreshold k F n : ℤ) - Q.weierstrassNongap (j + 1) < h ∧
        h ≤ (ajThreshold k F n : ℤ) - Q.weierstrassNongap j :=
  Iff.rfl

/-- Closed-interval characterization of integer membership in `upperBlockSet k F Q n j`:
`N - λ_{j + 1} + 1 ≤ h ≤ N - λ_j`. -/
theorem mem_upperBlockSet_iff_le {Q : Place k F} {n j : ℕ} {h : ℤ} :
    h ∈ upperBlockSet k F Q n j ↔
      (ajThreshold k F n : ℤ) - Q.weierstrassNongap (j + 1) + 1 ≤ h ∧
        h ≤ (ajThreshold k F n : ℤ) - Q.weierstrassNongap j := by
  rw [mem_upperBlockSet_iff]
  omega

/-- Reflection `h ↦ N - h` sends `upperBlockSet k F Q n j` into `lowerBlockSet Q j`. -/
theorem sub_mem_lowerBlockSet_of_mem_upperBlockSet {Q : Place k F} {n j : ℕ} {h : ℤ}
    (hh : h ∈ upperBlockSet k F Q n j) :
    (ajThreshold k F n : ℤ) - h ∈ lowerBlockSet Q j := by
  rw [mem_upperBlockSet_iff] at hh
  rw [mem_lowerBlockSet_iff]
  omega

/-- Reflection `h ↦ N - h` sends `lowerBlockSet Q j` into `upperBlockSet k F Q n j`. -/
theorem sub_mem_upperBlockSet_of_mem_lowerBlockSet {Q : Place k F} {n j : ℕ} {h : ℤ}
    (hh : h ∈ lowerBlockSet Q j) :
    (ajThreshold k F n : ℤ) - h ∈ upperBlockSet k F Q n j := by
  rw [mem_lowerBlockSet_iff] at hh
  rw [mem_upperBlockSet_iff]
  omega

private theorem ghwFinset_eq_sdiff_image_coweightFinset_scaledDual [Fintype ι]
    (C : LinearCode k ι) (v : ι → kˣ) :
    ghwFinset C =
      Finset.Icc 1 (Fintype.card ι) \
        (coweightFinset (scaledDual C v)).image (fun m ↦ m + 1) := by
  rw [coweightFinset_scaledDual]
  ext d
  simp only [mem_ghwFinset, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_image,
    Finset.mem_range, mem_coweightFinset]
  constructor
  · rintro ⟨r, hr1, hrk, rfl⟩
    have hd1 := TauCeti.one_le_generalizedHammingWeight C hr1 hrk
    have hdn := TauCeti.generalizedHammingWeight_le_card C hrk
    refine ⟨⟨hd1, hdn⟩, ?_⟩
    rintro ⟨m, ⟨_, hnot⟩, hmd⟩
    apply hnot
    have hsum := generalizedHammingWeight_add_generalizedCoweight C hrk
    exact ⟨generalizedCoweight C r, ⟨r, hr1, hrk, rfl⟩, by omega⟩
  · rintro ⟨⟨hd1, hdn⟩, hnot⟩
    have hlt : d - 1 < Fintype.card ι := by omega
    have hex : ∃ s, 1 ≤ s ∧ s ≤ Module.finrank k C ∧
        Fintype.card ι - 1 - generalizedCoweight C s = d - 1 := by
      by_contra hno
      exact hnot ⟨d - 1, ⟨hlt, fun ⟨a, ⟨s, hs1, hsk, hsa⟩, ha⟩ ↦
        hno ⟨s, hs1, hsk, hsa ▸ ha⟩⟩, by omega⟩
    obtain ⟨s, hs1, hsk, hseq⟩ := hex
    have hsum := generalizedHammingWeight_add_generalizedCoweight C hsk
    have hd_pos := TauCeti.one_le_generalizedHammingWeight C hs1 hsk
    exact ⟨s, hs1, hsk, by omega⟩

variable [Fintype ι] {Q : Place k F} {P : ι → Place k F}

/-- **Upper–lower block dictionary, part (i)**: for `λ_{j + 1} ≤ |ι|` and `h` in the `j`-th
lower block `λ_j ≤ h < λ_{j + 1}`, the code `C_X(h Q)` equals `C_j` and its generalized Hamming
weights are `d_s(C_X(h Q)) = |ι| - M_{j, s}` for `1 ≤ s ≤ j + 1`. -/
theorem lower_block_eq_and_generalizedHammingWeight (hAJ : IsAJGorenstein k F Q P) {j : ℕ}
    (hj : Q.weierstrassNongap (j + 1) ≤ Fintype.card ι) {h : ℤ}
    (hh : h ∈ lowerBlockSet Q j) :
    onePointCode Q P hAJ.degree_eval hAJ.ne_point h =
        nongapCode Q P hAJ.degree_eval hAJ.ne_point j ∧
      ∀ s : ℕ, 1 ≤ s → s ≤ j + 1 →
        generalizedHammingWeight (onePointCode Q P hAJ.degree_eval hAJ.ne_point h) s =
          Fintype.card ι - zeroRowEntry Q P hAJ.degree_eval hAJ.ne_point j s := by
  have heq := onePointCode_eq_nongapCode Q P hAJ.degree_eval hAJ.ne_point hh.1 hh.2
  refine ⟨heq, fun s hs1 hsj ↦ ?_⟩
  rw [heq, zeroRowEntry_def]
  have hj_lt : Q.weierstrassNongap j < Fintype.card ι :=
    (Q.weierstrassNongap_strictMono hAJ.isFunctionField (Nat.lt_succ_self j)).trans_le hj
  have hfin : Module.finrank k (nongapCode Q P hAJ.degree_eval hAJ.ne_point j) = j + 1 :=
    finrank_nongapCode_of_lt_card hAJ hj_lt
  have hsum := generalizedHammingWeight_add_generalizedCoweight
    (nongapCode Q P hAJ.degree_eval hAJ.ne_point j) (s := s) (by rw [hfin]; exact hsj)
  omega

/-- **Upper–lower block dictionary, part (ii)**: for `λ_{j + 1} ≤ |ι|` and `h` in the `j`-th
upper block `N - λ_{j + 1} < h ≤ N - λ_j`, `C_X(h Q)` has dimension `|ι| - j - 1` and its
generalized Hamming weight set is `{1, ..., |ι|} \ {M_{j, s} + 1 | 1 ≤ s ≤ j + 1}`. -/
theorem upper_block_finrank_and_ghwFinset (hAJ : IsAJGorenstein k F Q P) {j : ℕ}
    (hj : Q.weierstrassNongap (j + 1) ≤ Fintype.card ι) {h : ℤ}
    (hh : h ∈ upperBlockSet k F Q (Fintype.card ι) j) :
    Module.finrank k (onePointCode Q P hAJ.degree_eval hAJ.ne_point h) =
        Fintype.card ι - j - 1 ∧
      ghwFinset (onePointCode Q P hAJ.degree_eval hAJ.ne_point h) =
        Finset.Icc 1 (Fintype.card ι) \
          (Finset.Icc 1 (j + 1)).image
            (fun s ↦ zeroRowEntry Q P hAJ.degree_eval hAJ.ne_point j s + 1) := by
  have hh' := sub_mem_lowerBlockSet_of_mem_upperBlockSet hh
  have hj_lt : Q.weierstrassNongap j < Fintype.card ι :=
    (Q.weierstrassNongap_strictMono hAJ.isFunctionField (Nat.lt_succ_self j)).trans_le hj
  have hlow := onePointCode_eq_nongapCode Q P hAJ.degree_eval hAJ.ne_point hh'.1 hh'.2
  have hfin_low : Module.finrank k
      (onePointCode Q P hAJ.degree_eval hAJ.ne_point
        ((ajThreshold k F (Fintype.card ι) : ℤ) - h)) = j + 1 := by
    rw [hlow]
    exact finrank_nongapCode_of_lt_card hAJ hj_lt
  have hsum := finrank_onePointCode_add_compl hAJ h
  refine ⟨by omega, ?_⟩
  obtain ⟨v, hv⟩ := exists_units_scaledDual_onePointCode_eq hAJ
  rw [ghwFinset_eq_sdiff_image_coweightFinset_scaledDual _ v, hv h, hlow]
  congr 1
  rw [coweightFinset_def, finrank_nongapCode_of_lt_card hAJ hj_lt, Finset.image_image]
  rfl

end BlockDictionary

end Papers.arxiv_2608_29508

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Bertuzzo, Alberto Ravagnani, Eitan
   Yaakobi, "The DNA Coverage Depth Problem: Duality, Weight Distributions, and Applications",
   arXiv:2603.06489, https://arxiv.org/abs/2603.06489, DOI:
   https://doi.org/10.1109/tit.2026.3744572. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.PuncturedTernaryGolay
public import PaperLib.InformationTheory.Coding.TernaryGolay
public import Papers.arxiv_2603_06489.Duality
public import Papers.arxiv_2603_06489.InfoSets

/-!
# Expected Coverage Depth of the Ternary Golay Codes

This module formalizes Section 5 (`Theorem exp_ternary_Golay` and
`Theorem exp_extended_ternary_Golay`) of Bertuzzo–Ravagnani–Yaakobi (`arXiv:2603.06489`):

* `card_sub_one_mul_choose_sub_alpha_eq_weightDistribution_euclideanDual` and
  `alpha_eq_choose_sub_weightDistribution_div` — for any code `C` of positive dimension `k`
  whose Euclidean dual has minimum distance at least `k`, every nonzero dual codeword supported
  inside a `k`-subset `S` has exact support `S` and generates a `1`-dimensional line, yielding
  $$(q - 1)\bigl(\binom{n}{k} - \alpha(\mathcal{C}, k)\bigr) = W_k(\mathcal{C}^\perp).$$
* `expectedCoverageDepth_puncturedTernaryGolay_formula`,
  `expectedCoverageDepth_puncturedTernaryGolay`, and
  `expectedCoverageDepth_puncturedTernaryGolay_approx` — **Theorem (`exp_ternary_Golay`)**:
  for the `[11, 6, 5]_3` punctured ternary Golay code,
  $$\mathbb{E}[\mathcal{C}] = 11(H_{11} - H_4) -
    \frac{\binom{11}{6} - W_6(\mathcal{C}^\perp)/2}{\binom{10}{6}} = \frac{21209}{2520}
    \approx 8.416.$$
* `expectedCoverageDepth_ternaryGolay_formula`, `expectedCoverageDepth_ternaryGolay`, and
  `expectedCoverageDepth_ternaryGolay_approx` — **Theorem (`exp_extended_ternary_Golay`)**:
  for the `[12, 6, 6]_3` extended ternary Golay code,
  $$\mathbb{E}[\mathcal{C}] = 12(H_{12} - H_5) -
    \frac{\binom{12}{6} - W_6(\mathcal{C})/2}{\binom{11}{6}} = \frac{2681}{330}
    \approx 8.124.$$
-/

public section

noncomputable section

open scoped BigOperators
open Finset TauCeti InformationTheory

namespace Papers.arxiv_2603_06489

/-! ### Dual-weight characterization of `alpha C k` when `k ≤ d(C⊥)` -/

section DualWeightAlpha

private lemma finrank_supportedSubcode_compl_add_card {F ι : Type*} [Field F] [Fintype ι]
    (C : LinearCode F ι) (S : Finset ι) :
    Module.finrank F (C.supportedSubcode (S : Set ι)ᶜ) + S.card =
      Module.finrank F C +
        Module.finrank F (LinearCode.supportedSubcode C.euclideanDual (S : Set ι)) := by
  classical
  have h := TauCeti.LinearCode.finrank_supportedSubcode_finset_add_card_sub C Sᶜ
  have hcoe : ((Sᶜ : Finset ι) : Set ι) = (S : Set ι)ᶜ := Finset.coe_compl S
  have hcoe2 : (S : Set ι)ᶜᶜ = (S : Set ι) := compl_compl (S : Set ι)
  have hcard : Fintype.card ι - (Sᶜ : Finset ι).card = S.card := by
    rw [Finset.card_compl, Nat.sub_sub_self (Finset.card_le_univ S)]
  rw [hcoe, hcoe2, hcard] at h
  exact h

/-- A coordinate subset `S` of cardinality `Module.finrank F C` is a spanning information set of
`C` if and only if `C.euclideanDual` contains no nonzero codeword supported in `S`. -/
theorem isSpanningInfoSet_iff_euclideanDual_supportedSubcode_eq_bot {F ι : Type*} [Field F]
    [Fintype ι] (C : LinearCode F ι) {S : Finset ι} (hS : S.card = Module.finrank F C) :
    IsSpanningInfoSet C S ↔ LinearCode.supportedSubcode C.euclideanDual (S : Set ι) = ⊥ := by
  have hdim := finrank_supportedSubcode_compl_add_card C S
  rw [hS] at hdim
  have hfin : Module.finrank F (C.supportedSubcode (S : Set ι)ᶜ) =
      Module.finrank F (LinearCode.supportedSubcode C.euclideanDual (S : Set ι)) := by
    omega
  rw [isSpanningInfoSet_iff_supportedSubcode_compl_eq_bot, ← Submodule.finrank_eq_zero,
    ← Submodule.finrank_eq_zero, hfin]

/-- A `dim C`-element subset `S` fails to be a spanning information set of `C` if and only if
some nonzero codeword of `C.euclideanDual` has support contained in `S`. -/
theorem not_isSpanningInfoSet_iff_exists_euclideanDual_support_subset {F ι : Type*} [Field F]
    [Fintype ι] (C : LinearCode F ι) {S : Finset ι} (hS : S.card = Module.finrank F C) :
    ¬ IsSpanningInfoSet C S ↔
      ∃ x ∈ C.euclideanDual, x ≠ 0 ∧ ∀ i : ι, x i ≠ 0 → i ∈ S := by
  rw [isSpanningInfoSet_iff_euclideanDual_supportedSubcode_eq_bot C hS, Submodule.eq_bot_iff]
  push Not
  constructor
  · rintro ⟨x, hx, hx0⟩
    rw [LinearCode.mem_supportedSubcode] at hx
    refine ⟨x, hx.1, hx0, fun i hxi ↦ ?_⟩
    by_contra hiS
    exact hxi (hx.2 i hiS)
  · rintro ⟨x, hx, hx0, hsupp⟩
    refine ⟨x, LinearCode.mem_supportedSubcode.mpr ⟨hx, fun i hiS ↦ ?_⟩, hx0⟩
    by_contra hxi
    exact hiS (hsupp i hxi)

private lemma support_eq_of_mem_euclideanDual_subset {F ι : Type*} [Field F] [DecidableEq F]
    [Fintype ι] {C : LinearCode F ι} {S : Finset ι} (hS : S.card = Module.finrank F C)
    (hd : Module.finrank F C ≤ (C.euclideanDual : Set (ι → F)).hammingMinDist)
    {x : ι → F} (hx : x ∈ C.euclideanDual) (hx0 : x ≠ 0) (hsupp : ∀ i : ι, x i ≠ 0 → i ∈ S) :
    (Finset.univ.filter fun i : ι ↦ x i ≠ 0) = S := by
  refine Finset.eq_of_subset_of_card_le (fun i hi ↦ hsupp i (Finset.mem_filter.mp hi).2) ?_
  have hd_le : (C.euclideanDual : Set (ι → F)).hammingMinDist ≤ hammingNorm x :=
    Set.hammingMinDist_le_hammingNorm C.euclideanDual.zero_mem hx hx0
  have hle : Module.finrank F C ≤ hammingNorm x := hd.trans hd_le
  rw [hammingNorm] at hle
  omega

private lemma eq_smul_of_support_eq_of_hammingMinDist {F ι : Type*} [Field F] [DecidableEq F]
    [Fintype ι] {C : LinearCode F ι} {S : Finset ι} (hS : S.card = Module.finrank F C)
    (hk : 0 < Module.finrank F C)
    (hd : Module.finrank F C ≤ (C.euclideanDual : Set (ι → F)).hammingMinDist)
    {x₀ x : ι → F} (hx₀ : x₀ ∈ C.euclideanDual)
    (hx₀_supp : (Finset.univ.filter fun i ↦ x₀ i ≠ 0) = S)
    (hx : x ∈ C.euclideanDual) (hx_supp : (Finset.univ.filter fun i ↦ x i ≠ 0) = S) :
    ∃ c : Fˣ, (c : F) • x₀ = x := by
  classical
  have hSne : S.Nonempty := Finset.card_pos.mp (hS ▸ hk)
  obtain ⟨i₀, hi₀⟩ := hSne
  have hi₀_x₀ : i₀ ∈ Finset.univ.filter fun i ↦ x₀ i ≠ 0 := hx₀_supp.symm ▸ hi₀
  have hi₀_x : i₀ ∈ Finset.univ.filter fun i ↦ x i ≠ 0 := hx_supp.symm ▸ hi₀
  have hx₀i : x₀ i₀ ≠ 0 := (Finset.mem_filter.mp hi₀_x₀).2
  have hxi : x i₀ ≠ 0 := (Finset.mem_filter.mp hi₀_x).2
  let c₀ : Fˣ := Units.mk0 (x i₀ * (x₀ i₀)⁻¹) (mul_ne_zero hxi (inv_ne_zero hx₀i))
  refine ⟨c₀, ?_⟩
  by_contra hne
  let z : ι → F := x - (c₀ : F) • x₀
  have hz_mem : z ∈ C.euclideanDual :=
    C.euclideanDual.sub_mem hx (C.euclideanDual.smul_mem (c₀ : F) hx₀)
  have hz0 : z ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hzi₀ : z i₀ = 0 := by
    simp [z, c₀, mul_assoc, inv_mul_cancel₀ hx₀i]
  have hsub : (Finset.univ.filter fun i : ι ↦ z i ≠ 0) ⊆ S.erase i₀ := by
    intro i hi
    have hzi : z i ≠ 0 := (Finset.mem_filter.mp hi).2
    have hine : i ≠ i₀ := fun heq ↦ hzi (heq ▸ hzi₀)
    refine Finset.mem_erase.mpr ⟨hine, ?_⟩
    by_contra hiS
    have hx_i : x i = 0 := by
      by_contra h
      exact hiS (hx_supp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
    have hx₀_i : x₀ i = 0 := by
      by_contra h
      exact hiS (hx₀_supp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
    exact hzi (by simp [z, hx_i, hx₀_i])
  have hnorm_lt : hammingNorm z < Module.finrank F C := by
    have hcard_le := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hi₀, hS] at hcard_le
    change hammingNorm z ≤ Module.finrank F C - 1 at hcard_le
    omega
  have hd_le := Set.hammingMinDist_le_hammingNorm C.euclideanDual.zero_mem hz_mem hz0
  omega

/-- **Dual-weight relation for `alpha C k`**: when `0 < k = Module.finrank F C` and the
Euclidean dual has minimum distance at least `k`,
$$(q - 1)\bigl(\binom{n}{k} - \alpha(\mathcal{C}, k)\bigr) = W_k(\mathcal{C}^\perp).$$ -/
theorem card_sub_one_mul_choose_sub_alpha_eq_weightDistribution_euclideanDual
    {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]
    (C : LinearCode F ι) (hk_pos : 0 < Module.finrank F C)
    (hd_dual : Module.finrank F C ≤ (C.euclideanDual : Set (ι → F)).hammingMinDist) :
    (Fintype.card F - 1) * ((Fintype.card ι).choose (Module.finrank F C) -
        alpha C (Module.finrank F C)) =
      (C.euclideanDual : Set (ι → F)).weightDistribution (Module.finrank F C) := by
  classical
  let k : ℕ := Module.finrank F C
  let g : (ι → F) → Finset ι := fun x ↦ Finset.univ.filter fun i : ι ↦ x i ≠ 0
  let W : Finset (ι → F) := Finset.univ.filter fun x : ι → F ↦
    x ∈ C.euclideanDual ∧ hammingNorm x = k
  let B : Finset (Finset ι) := Finset.univ.filter fun S : Finset ι ↦
    S.card = k ∧ ¬ IsSpanningInfoSet C S
  have hW_card : W.card = (C.euclideanDual : Set (ι → F)).weightDistribution k := by
    rw [Set.weightDistribution_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
    rfl
  have hB_card : B.card = (Fintype.card ι).choose k - alpha C k := by
    let P : Finset (Finset ι) := (Finset.univ : Finset ι).powersetCard k
    have hsplit := Finset.card_filter_add_card_filter_not (s := P)
      (fun S ↦ IsSpanningInfoSet C S)
    have hP_card : P.card = (Fintype.card ι).choose k := by
      rw [Finset.card_powersetCard, Finset.card_univ]
    have hgood : (P.filter fun S ↦ IsSpanningInfoSet C S).card = alpha C k := by
      rw [alpha_eq_finset_card]
      congr 1
      ext S
      simp only [P, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.mem_univ]
    have hbad : (P.filter fun S ↦ ¬ IsSpanningInfoSet C S) = B := by
      ext S
      simp only [P, B, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.mem_univ]
    rw [hP_card, hgood, hbad] at hsplit
    omega
  have hmaps : ∀ x ∈ W, g x ∈ B := by
    intro x hx
    rw [Finset.mem_filter] at hx
    have hx_mem : x ∈ C.euclideanDual := hx.2.1
    have hx_norm : hammingNorm x = k := hx.2.2
    have hcard : (g x).card = k := hx_norm
    have hx0 : x ≠ 0 := by
      intro h0
      rw [h0, hammingNorm_zero] at hx_norm
      omega
    have hnot : ¬ IsSpanningInfoSet C (g x) :=
      (not_isSpanningInfoSet_iff_exists_euclideanDual_support_subset C hcard).mpr
        ⟨x, hx_mem, hx0, fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard, hnot⟩
  have hfib_card : ∀ S ∈ B, (W.filter fun x ↦ g x = S).card = Fintype.card F - 1 := by
    intro S hS
    rw [Finset.mem_filter] at hS
    have hScard : S.card = k := hS.2.1
    have hSnot : ¬ IsSpanningInfoSet C S := hS.2.2
    obtain ⟨x₀, hx₀, hx₀_ne, hx₀_sub⟩ :=
      (not_isSpanningInfoSet_iff_exists_euclideanDual_support_subset C hScard).mp hSnot
    have hx₀_supp : g x₀ = S :=
      support_eq_of_mem_euclideanDual_subset hScard hd_dual hx₀ hx₀_ne hx₀_sub
    have hSne : S.Nonempty := Finset.card_pos.mp (hScard ▸ hk_pos)
    obtain ⟨i₀, hi₀⟩ := hSne
    have hi₀_x₀ : i₀ ∈ g x₀ := hx₀_supp.symm ▸ hi₀
    have hx₀i₀ : x₀ i₀ ≠ 0 := (Finset.mem_filter.mp hi₀_x₀).2
    have hcard_units : (Finset.univ : Finset Fˣ).card = Fintype.card F - 1 := by
      rw [Finset.card_univ]
      convert Fintype.card_units F
    rw [← hcard_units]
    symm
    refine Finset.card_bij (s := (Finset.univ : Finset Fˣ))
      (fun c _ ↦ (c : F) • x₀) (fun c _ ↦ ?_) (fun c₁ _ c₂ _ heq ↦ ?_)
      (fun x hx ↦ ?_)
    · have hg_smul : g ((c : F) • x₀) = g x₀ := by
        ext i
        simp only [g, Finset.mem_filter, Finset.mem_univ, true_and, Pi.smul_apply, smul_eq_mul]
        exact mul_ne_zero_iff_left c.ne_zero
      have hnorm : hammingNorm ((c : F) • x₀) = k := by
        change (g ((c : F) • x₀)).card = k
        rw [hg_smul, hx₀_supp, hScard]
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, C.euclideanDual.smul_mem (c : F) hx₀, hnorm⟩,
          hg_smul.trans hx₀_supp⟩
    · have hval : (c₁ : F) * x₀ i₀ = (c₂ : F) * x₀ i₀ := congrFun heq i₀
      exact Units.ext (mul_right_cancel₀ hx₀i₀ hval)
    · rw [Finset.mem_filter, Finset.mem_filter] at hx
      obtain ⟨c, hc⟩ :=
        eq_smul_of_support_eq_of_hammingMinDist hScard hk_pos hd_dual hx₀ hx₀_supp hx.1.2.1 hx.2
      exact ⟨c, Finset.mem_univ c, hc⟩
  have hsum := Finset.card_eq_sum_card_fiberwise hmaps
  rw [hW_card] at hsum
  rw [hsum, Finset.sum_congr rfl hfib_card, Finset.sum_const, smul_eq_mul, hB_card, mul_comm]

/-- Real-valued dual-weight formula for `alpha C k`: when `0 < k = Module.finrank F C` and
`k ≤ d(C⊥)`,
$$\alpha(\mathcal{C}, k) = \binom{n}{k} - \frac{W_k(\mathcal{C}^\perp)}{q - 1}.$$ -/
theorem alpha_eq_choose_sub_weightDistribution_div
    {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]
    (C : LinearCode F ι) (hk_pos : 0 < Module.finrank F C)
    (hd_dual : Module.finrank F C ≤ (C.euclideanDual : Set (ι → F)).hammingMinDist) :
    (alpha C (Module.finrank F C) : ℝ) =
      ((Fintype.card ι).choose (Module.finrank F C) : ℝ) -
        ((C.euclideanDual : Set (ι → F)).weightDistribution (Module.finrank F C) : ℝ) /
          ((Fintype.card F - 1 : ℕ) : ℝ) := by
  have hnat :=
    card_sub_one_mul_choose_sub_alpha_eq_weightDistribution_euclideanDual C hk_pos hd_dual
  have hle : alpha C (Module.finrank F C) ≤ (Fintype.card ι).choose (Module.finrank F C) :=
    alpha_le_choose C (Module.finrank F C)
  have hq : 1 < Fintype.card F := Fintype.one_lt_card_iff.mpr ⟨0, 1, zero_ne_one⟩
  have hq0 : ((Fintype.card F - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcast : ((Fintype.card F - 1 : ℕ) : ℝ) *
      (((Fintype.card ι).choose (Module.finrank F C) : ℝ) - (alpha C (Module.finrank F C) : ℝ)) =
      ((C.euclideanDual : Set (ι → F)).weightDistribution (Module.finrank F C) : ℝ) := by
    rw [← Nat.cast_sub hle, ← Nat.cast_mul]
    exact_mod_cast hnat
  have hdiv : ((Fintype.card ι).choose (Module.finrank F C) : ℝ) -
        (alpha C (Module.finrank F C) : ℝ) =
      ((C.euclideanDual : Set (ι → F)).weightDistribution (Module.finrank F C) : ℝ) /
        ((Fintype.card F - 1 : ℕ) : ℝ) :=
    (eq_div_iff_mul_eq hq0).mpr (by rw [mul_comm]; exact hcast)
  linarith

/-- Coverage depth formula for any nonzero linear code satisfying `k + d = n` and `k ≤ d(C⊥)`. -/
theorem expectedCoverageDepth_eq_of_finrank_add_hammingMinDist_eq
    {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι] [Nonempty ι]
    (C : LinearCode F ι) (hk_pos : 0 < Module.finrank F C)
    (hkd : Module.finrank F C + (C : Set (ι → F)).hammingMinDist = Fintype.card ι)
    (hd_dual : Module.finrank F C ≤ (C.euclideanDual : Set (ι → F)).hammingMinDist) :
    expectedCoverageDepth C =
      (Fintype.card ι : ℝ) *
          ((harmonic (Fintype.card ι) : ℝ) -
            (harmonic ((C : Set (ι → F)).hammingMinDist - 1) : ℝ)) -
        (((Fintype.card ι).choose (Module.finrank F C) : ℝ) -
          ((C.euclideanDual : Set (ι → F)).weightDistribution (Module.finrank F C) : ℝ) /
            ((Fintype.card F - 1 : ℕ) : ℝ)) /
          (((Fintype.card ι - 1).choose (Module.finrank F C) : ℕ) : ℝ) := by
  have hC : C ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hk_pos
    omega
  rw [expectedCoverageDepth_eq_harmonic_sub_sum_alpha_sub_hammingMinDist hC]
  have hsub : Fintype.card ι - (C : Set (ι → F)).hammingMinDist = Module.finrank F C := by
    omega
  rw [hsub, Finset.Icc_self, Finset.sum_singleton,
    alpha_eq_choose_sub_weightDistribution_div C hk_pos hd_dual]

end DualWeightAlpha

/-! ### Punctured ternary Golay code (`Theorem exp_ternary_Golay`) -/

section PuncturedTernaryGolay

/-- For the `[11, 6, 5]_3` punctured ternary Golay code, `alpha puncturedCode 6 = 396`. -/
theorem alpha_puncturedTernaryGolay_six :
    alpha InformationTheory.TernaryGolay.puncturedCode 6 = 396 := by
  have h := card_sub_one_mul_choose_sub_alpha_eq_weightDistribution_euclideanDual
    InformationTheory.TernaryGolay.puncturedCode (by simp)
    (by simp)
  rw [InformationTheory.TernaryGolay.finrank_puncturedCode,
    InformationTheory.TernaryGolay.weightDistribution_euclideanDual_puncturedCode,
    Fintype.card_fin, ZMod.card] at h
  have hle : alpha InformationTheory.TernaryGolay.puncturedCode 6 ≤ (11 : ℕ).choose 6 := by
    simpa [InformationTheory.TernaryGolay.finrank_puncturedCode, Fintype.card_fin] using
      alpha_le_choose InformationTheory.TernaryGolay.puncturedCode 6
  norm_num [Nat.choose] at h hle
  omega

/-- **Theorem (`exp_ternary_Golay`, formula)**: expected coverage depth of the `[11, 6, 5]_3`
punctured ternary Golay code in terms of `harmonic` and `W_6(C⊥)`. -/
theorem expectedCoverageDepth_puncturedTernaryGolay_formula :
    expectedCoverageDepth InformationTheory.TernaryGolay.puncturedCode =
      11 * ((harmonic 11 : ℝ) - (harmonic 4 : ℝ)) -
        ((11 : ℕ).choose 6 -
          ((InformationTheory.TernaryGolay.puncturedCode.euclideanDual :
            Set (Fin 11 → ZMod 3)).weightDistribution 6 : ℝ) / 2) /
          (((10 : ℕ).choose 6 : ℕ) : ℝ) := by
  have h := expectedCoverageDepth_eq_of_finrank_add_hammingMinDist_eq
    InformationTheory.TernaryGolay.puncturedCode
    (by simp) (by simp) (by simp)
  simpa [InformationTheory.TernaryGolay.finrank_puncturedCode,
    InformationTheory.TernaryGolay.hammingMinDist_puncturedCode,
    Fintype.card_fin, ZMod.card] using h

/-- **Theorem (`exp_ternary_Golay`, exact value)**:
$$\mathbb{E}[\mathcal{G}_{11}] = \frac{21209}{2520}.$$ -/
theorem expectedCoverageDepth_puncturedTernaryGolay :
    expectedCoverageDepth InformationTheory.TernaryGolay.puncturedCode = (21209 : ℝ) / 2520 := by
  rw [expectedCoverageDepth_puncturedTernaryGolay_formula,
    InformationTheory.TernaryGolay.weightDistribution_euclideanDual_puncturedCode]
  have hq : harmonic 11 - harmonic 4 = (25961 : ℚ) / 27720 := by
    simp only [harmonic_succ]
    norm_num
  have hhar : (harmonic 11 : ℝ) - (harmonic 4 : ℝ) = (25961 : ℝ) / 27720 := by
    rw [← Rat.cast_sub, hq]
    push_cast
    rfl
  rw [hhar]
  norm_num [Nat.choose]

/-- **Theorem (`exp_ternary_Golay`, decimal approximation)**:
$$8.416 < \mathbb{E}[\mathcal{G}_{11}] < 8.417.$$ -/
theorem expectedCoverageDepth_puncturedTernaryGolay_approx :
    (8.416 : ℝ) < expectedCoverageDepth InformationTheory.TernaryGolay.puncturedCode ∧
      expectedCoverageDepth InformationTheory.TernaryGolay.puncturedCode < (8.417 : ℝ) := by
  rw [expectedCoverageDepth_puncturedTernaryGolay]
  constructor <;> norm_num

end PuncturedTernaryGolay

/-! ### Extended ternary Golay code (`Theorem exp_extended_ternary_Golay`) -/

section ExtendedTernaryGolay

/-- For the `[12, 6, 6]_3` extended ternary Golay code, `alpha code 6 = 792`. -/
theorem alpha_ternaryGolay_six :
    alpha TauCeti.TernaryGolay.code 6 = 792 := by
  have h := card_sub_one_mul_choose_sub_alpha_eq_weightDistribution_euclideanDual
    TauCeti.TernaryGolay.code
    (by rw [TauCeti.TernaryGolay.finrank_code]; omega)
    (by rw [TauCeti.TernaryGolay.finrank_code, TauCeti.TernaryGolay.euclideanDual_code,
      TauCeti.TernaryGolay.hammingMinDist_code])
  rw [TauCeti.TernaryGolay.finrank_code, TauCeti.TernaryGolay.euclideanDual_code,
    TauCeti.TernaryGolay.weightDistribution_code, Fintype.card_fin, ZMod.card] at h
  have hle : alpha TauCeti.TernaryGolay.code 6 ≤ (12 : ℕ).choose 6 := by
    simpa [TauCeti.TernaryGolay.finrank_code, Fintype.card_fin] using
      alpha_le_choose TauCeti.TernaryGolay.code 6
  norm_num [Nat.choose] at h hle
  omega

/-- **Theorem (`exp_extended_ternary_Golay`, formula)**: expected coverage depth of the
`[12, 6, 6]_3` extended ternary Golay code in terms of `harmonic` and `W_6(C)`. -/
theorem expectedCoverageDepth_ternaryGolay_formula :
    expectedCoverageDepth TauCeti.TernaryGolay.code =
      12 * ((harmonic 12 : ℝ) - (harmonic 5 : ℝ)) -
        ((12 : ℕ).choose 6 -
          ((TauCeti.TernaryGolay.code : Set (Fin 12 → ZMod 3)).weightDistribution 6 : ℝ) / 2) /
          (((11 : ℕ).choose 6 : ℕ) : ℝ) := by
  have h := expectedCoverageDepth_eq_of_finrank_add_hammingMinDist_eq
    TauCeti.TernaryGolay.code
    (by rw [TauCeti.TernaryGolay.finrank_code]; omega)
    (by rw [TauCeti.TernaryGolay.finrank_code, TauCeti.TernaryGolay.hammingMinDist_code,
      Fintype.card_fin])
    (by rw [TauCeti.TernaryGolay.finrank_code, TauCeti.TernaryGolay.euclideanDual_code,
      TauCeti.TernaryGolay.hammingMinDist_code])
  simpa [TauCeti.TernaryGolay.finrank_code, TauCeti.TernaryGolay.hammingMinDist_code,
    TauCeti.TernaryGolay.euclideanDual_code, Fintype.card_fin, ZMod.card] using h

/-- **Theorem (`exp_extended_ternary_Golay`, exact value)**:
$$\mathbb{E}[\mathcal{G}_{12}] = \frac{2681}{330}.$$ -/
theorem expectedCoverageDepth_ternaryGolay :
    expectedCoverageDepth TauCeti.TernaryGolay.code = (2681 : ℝ) / 330 := by
  rw [expectedCoverageDepth_ternaryGolay_formula, TauCeti.TernaryGolay.weightDistribution_code]
  have hq : harmonic 12 - harmonic 5 = (22727 : ℚ) / 27720 := by
    simp only [harmonic_succ]
    norm_num
  have hhar : (harmonic 12 : ℝ) - (harmonic 5 : ℝ) = (22727 : ℝ) / 27720 := by
    rw [← Rat.cast_sub, hq]
    push_cast
    rfl
  rw [hhar]
  norm_num [Nat.choose]

/-- **Theorem (`exp_extended_ternary_Golay`, decimal approximation)**:
$$8.124 < \mathbb{E}[\mathcal{G}_{12}] < 8.125.$$ -/
theorem expectedCoverageDepth_ternaryGolay_approx :
    (8.124 : ℝ) < expectedCoverageDepth TauCeti.TernaryGolay.code ∧
      expectedCoverageDepth TauCeti.TernaryGolay.code < (8.125 : ℝ) := by
  rw [expectedCoverageDepth_ternaryGolay]
  constructor <;> norm_num

end ExtendedTernaryGolay

end Papers.arxiv_2603_06489

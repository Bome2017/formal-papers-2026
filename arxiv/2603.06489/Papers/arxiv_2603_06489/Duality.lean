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

public import PaperLib.InformationTheory.Coding.ExtendedWeightEnumerator.SupportedSubcode
public import PaperLib.InformationTheory.Coding.SingletonBound
public import Papers.arxiv_2603_06489.Basic
public import Papers.arxiv_2603_06489.Defs
public import Papers.arxiv_2603_06489.InfoSets

/-!
# Duality Result and Distance-Refined Coverage Depth Formula

This module formalizes Section 4 (`Notation beta_definition`, `Lemma duality_lemma`, and Corollary
`\eqref{exp_in_terms_of_beta}`) and the distance-enhanced general formula from Section 5
(`Corollary E[C]_general_enhanced`) of Bertuzzo–Ravagnani–Yaakobi (`arXiv:2603.06489`):

* `beta C ℓ s` — the number $\beta_\ell(\mathcal{C}, s)$ of cardinality-`s` subsets `S` for which
  $\dim(\mathcal{C}(S^{\mathsf{c}})) = \ell$, with `beta_zero_eq_alpha`.
* `beta_eq_beta_euclideanDual` (`Lemma duality_lemma`):
  $\beta_\ell(\mathcal{C}, s) = \beta_{\ell+s-k}(\mathcal{C}^\perp, n - s)$ and
  $\alpha(\mathcal{C}, s) = \beta_{s-k}(\mathcal{C}^\perp, n - s)$, together with the guarded
  `ℕ`-subtraction version `beta_eq_ite_beta_euclideanDual`.
* `expectedCoverageDepth_eq_harmonic_sub_sum_beta_euclideanDual` — Corollary
  `\eqref{exp_in_terms_of_beta}`.
* `expectedCoverageDepth_eq_harmonic_sub_sum_alpha_sub_hammingMinDist` —
  **Corollary (`E[C]_general_enhanced`)**:
  $$\mathbb{E}[\mathcal{C}] = n(H_n - H_{d-1}) - \sum_{s=k}^{n-d}
  \frac{\alpha(\mathcal{C}, s)}{\binom{n-1}{s}}.$$
-/

public section

noncomputable section

open scoped BigOperators
open Finset TauCeti

namespace Papers.arxiv_2603_06489

/-! ### `beta C ℓ s` and `Lemma duality_lemma` -/

section Duality

/-- **Notation (`beta_definition`)**: the number `β_ℓ(𝒞, s)` of cardinality-`s` coordinate
subsets `S` for which the supported subcode `C.supportedSubcode (S : Set ι)ᶜ` has dimension `ℓ`. -/
def beta {F ι : Type*} [Field F] (C : LinearCode F ι) (ℓ s : ℕ) : ℕ :=
  Nat.card {S : Finset ι // S.card = s ∧ Module.finrank F (C.supportedSubcode (S : Set ι)ᶜ) = ℓ}

/-- Unfolding formula for `beta`. -/
theorem beta_def {F ι : Type*} [Field F] (C : LinearCode F ι) (ℓ s : ℕ) :
    beta C ℓ s =
      Nat.card
        {S : Finset ι // S.card = s ∧ Module.finrank F (C.supportedSubcode (S : Set ι)ᶜ) = ℓ} :=
  (rfl)

/-- `Finset.card` characterization of `beta C ℓ s` for any decidable predicate instance. -/
theorem beta_eq_finset_card {F ι : Type*} [Field F] [Fintype ι] (C : LinearCode F ι) (ℓ s : ℕ)
    [DecidablePred fun S : Finset ι ↦
      S.card = s ∧ Module.finrank F (C.supportedSubcode (S : Set ι)ᶜ) = ℓ] :
    beta C ℓ s =
      #{S : Finset ι | S.card = s ∧ Module.finrank F (C.supportedSubcode (S : Set ι)ᶜ) = ℓ} := by
  rw [beta_def, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- `β_0(𝒞, s) = α(𝒞, s)` (`\eqref{dual_eq_alpha_beta0}`). -/
theorem beta_zero_eq_alpha {F ι : Type*} [Field F] [Finite ι] (C : LinearCode F ι) (s : ℕ) :
    beta C 0 s = alpha C s := by
  rw [beta_def, alpha_def]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun S ↦ ?_)
  refine and_congr_right fun _ ↦ ?_
  rw [isSpanningInfoSet_iff_supportedSubcode_compl_eq_bot, Submodule.finrank_eq_zero]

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

/-- When `ℓ + s < Module.finrank F C`, no subset `S` of size `s` can have
`dim (C.supportedSubcode Sᶜ) = ℓ`, so `beta C ℓ s = 0`. -/
theorem beta_eq_zero_of_add_lt {F ι : Type*} [Field F] [Finite ι] (C : LinearCode F ι)
    {ℓ s : ℕ} (hlt : ℓ + s < Module.finrank F C) :
    beta C ℓ s = 0 := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [beta_def, Nat.card_eq_zero]
  left
  refine ⟨fun ⟨S, hS, hℓ⟩ ↦ ?_⟩
  have h := finrank_supportedSubcode_compl_add_card C S
  rw [hS, hℓ] at h
  omega

/-- **Lemma (`duality_lemma`, first identity)**: for `s ≤ Fintype.card ι` and
`Module.finrank F C ≤ ℓ + s`,
$$\beta_\ell(\mathcal{C}, s) = \beta_{\ell + s - k}(\mathcal{C}^\perp, n - s).$$ -/
theorem beta_eq_beta_euclideanDual {F ι : Type*} [Field F] [Fintype ι] (C : LinearCode F ι)
    {ℓ s : ℕ} (hk : Module.finrank F C ≤ ℓ + s) (hs : s ≤ Fintype.card ι) :
    beta C ℓ s =
      beta C.euclideanDual (ℓ + s - Module.finrank F C) (Fintype.card ι - s) := by
  classical
  rw [beta_def, beta_def]
  let A := {S : Finset ι // S.card = s ∧ Module.finrank F (C.supportedSubcode (S : Set ι)ᶜ) = ℓ}
  let B := {T : Finset ι //
    T.card = Fintype.card ι - s ∧
      Module.finrank F (LinearCode.supportedSubcode C.euclideanDual (T : Set ι)ᶜ) =
        ℓ + s - Module.finrank F C}
  refine Nat.card_congr (α := A) (β := B) ?_
  refine
    { toFun := fun S ↦ ⟨S.1ᶜ, ?_, ?_⟩
      invFun := fun T ↦ ⟨T.1ᶜ, ?_, ?_⟩
      left_inv := fun S ↦ Subtype.ext (compl_compl S.1)
      right_inv := fun T ↦ Subtype.ext (compl_compl T.1) }
  · rw [Finset.card_compl, S.2.1]
  · have hcoe : ((S.1ᶜ : Finset ι) : Set ι)ᶜ = (S.1 : Set ι) := by
      rw [Finset.coe_compl, compl_compl]
    have h := finrank_supportedSubcode_compl_add_card C S.1
    rw [S.2.1, S.2.2] at h
    rw [hcoe]
    omega
  · rw [Finset.card_compl, T.2.1, Nat.sub_sub_self hs]
  · have hcoe₁ : ((T.1ᶜ : Finset ι) : Set ι) = (T.1 : Set ι)ᶜ := Finset.coe_compl T.1
    have hcoe₂ : ((T.1 : Set ι)ᶜ)ᶜ = (T.1 : Set ι) := compl_compl (T.1 : Set ι)
    have h := finrank_supportedSubcode_compl_add_card C T.1ᶜ
    rw [hcoe₁, hcoe₂, Finset.card_compl, T.2.1, Nat.sub_sub_self hs, T.2.2] at h
    rw [hcoe₁, hcoe₂]
    omega

/-- Guarded version of **Lemma (`duality_lemma`, first identity)** valid for all `ℓ` and
`s ≤ Fintype.card ι` without underflowing `ℕ` subtraction when `ℓ + s < dim C`. -/
theorem beta_eq_ite_beta_euclideanDual {F ι : Type*} [Field F] [Fintype ι] (C : LinearCode F ι)
    {ℓ s : ℕ} (hs : s ≤ Fintype.card ι) :
    beta C ℓ s =
      if Module.finrank F C ≤ ℓ + s then
        beta C.euclideanDual (ℓ + s - Module.finrank F C) (Fintype.card ι - s)
      else 0 := by
  by_cases hk : Module.finrank F C ≤ ℓ + s
  · simp only [hk, ↓reduceIte]
    exact beta_eq_beta_euclideanDual C hk hs
  · simp only [hk, ↓reduceIte]
    exact beta_eq_zero_of_add_lt C (Nat.lt_of_not_le hk)

/-- **Lemma (`duality_lemma`, second identity)**: for `dim C ≤ s ≤ card ι`,
$$\alpha(\mathcal{C}, s) = \beta_{s - k}(\mathcal{C}^\perp, n - s).$$ -/
theorem alpha_eq_beta_euclideanDual {F ι : Type*} [Field F] [Fintype ι] (C : LinearCode F ι)
    {s : ℕ} (hks : Module.finrank F C ≤ s) (hs : s ≤ Fintype.card ι) :
    alpha C s =
      beta C.euclideanDual (s - Module.finrank F C) (Fintype.card ι - s) := by
  rw [← beta_zero_eq_alpha C s]
  simpa using beta_eq_beta_euclideanDual C (ℓ := 0) (by omega) hs

/-- **Corollary (`\eqref{exp_in_terms_of_beta}`)**: coverage depth expressed in terms of the dual
code's `beta` counts:
$$\mathbb{E}[\mathcal{C}] = n H_n - \sum_{s=k}^{n-1}
  \frac{\beta_{s-k}(\mathcal{C}^\perp, n - s)}{\binom{n-1}{s}}.$$ -/
theorem expectedCoverageDepth_eq_harmonic_sub_sum_beta_euclideanDual {F ι : Type*} [Field F]
    [Fintype ι] [Nonempty ι] (C : LinearCode F ι) :
    expectedCoverageDepth C =
      (Fintype.card ι : ℝ) * (harmonic (Fintype.card ι) : ℝ) -
        ∑ s ∈ Finset.Icc (Module.finrank F C) (Fintype.card ι - 1),
          (beta C.euclideanDual (s - Module.finrank F C) (Fintype.card ι - s) : ℝ) /
            (((Fintype.card ι - 1).choose s : ℕ) : ℝ) := by
  rw [expectedCoverageDepth_eq_harmonic_sub_sum_alpha]
  congr 1
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [Finset.mem_Icc] at hs
  rw [alpha_eq_beta_euclideanDual C hs.1 (by omega)]

end Duality

/-! ### Distance-enhanced general formula (`Corollary E[C]_general_enhanced`) -/

section EnhancedFormula

/-- When `card ι - S.card < d(C)`, `S` is a spanning information set of `C`. -/
theorem isSpanningInfoSet_of_card_sub_lt_hammingMinDist {F ι : Type*} [Field F] [DecidableEq F]
    [Fintype ι] {C : LinearCode F ι} {S : Finset ι}
    (hlt : Fintype.card ι - S.card < (C : Set (ι → F)).hammingMinDist) :
    IsSpanningInfoSet C S := by
  classical
  rw [isSpanningInfoSet_iff_supportedSubcode_compl_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  rw [LinearCode.mem_supportedSubcode] at hx
  by_contra hx0
  have hd_le : (C : Set (ι → F)).hammingMinDist ≤ hammingNorm x :=
    Set.hammingMinDist_le_hammingNorm C.zero_mem hx.1 hx0
  have hsupp_sub : (Finset.univ.filter fun i : ι ↦ x i ≠ 0) ⊆ Sᶜ := by
    intro i hi
    rw [Finset.mem_filter] at hi
    rw [Finset.mem_compl]
    intro hiS
    exact hi.2 (hx.2 i (fun hm ↦ hm hiS))
  have hnorm_le : hammingNorm x ≤ Fintype.card ι - S.card := by
    calc hammingNorm x = #{i : ι | x i ≠ 0} := rfl
      _ ≤ Sᶜ.card := Finset.card_le_card hsupp_sub
      _ = Fintype.card ι - S.card := Finset.card_compl S
  omega

/-- When `card ι - s < d(C)`, `alpha C s = (Fintype.card ι).choose s`. -/
theorem alpha_eq_choose_of_card_sub_lt_hammingMinDist {F ι : Type*} [Field F] [DecidableEq F]
    [Fintype ι] (C : LinearCode F ι) {s : ℕ}
    (hlt : Fintype.card ι - s < (C : Set (ι → F)).hammingMinDist) :
    alpha C s = (Fintype.card ι).choose s := by
  let pow := (Finset.univ : Finset ι).powersetCard s
  let e : {S : Finset ι // S.card = s ∧ IsSpanningInfoSet C S} ≃ pow :=
    { toFun := fun S ↦ ⟨S.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2.1⟩⟩
      invFun := fun S ↦ ⟨S.1, (Finset.mem_powersetCard.mp S.2).2,
        isSpanningInfoSet_of_card_sub_lt_hammingMinDist
          (by simpa [(Finset.mem_powersetCard.mp S.2).2] using hlt)⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  calc alpha C s
      = Nat.card {S : Finset ι // S.card = s ∧ IsSpanningInfoSet C S} := alpha_def C s
    _ = Nat.card pow := Nat.card_congr e
    _ = pow.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    _ = (Fintype.card ι).choose s := by rw [Finset.card_powersetCard, Finset.card_univ]

/-- **Corollary (`E[C]_general_enhanced`)**: for any nonzero linear code `C ≤ ι → F` of length
`n = Fintype.card ι`, dimension `k = Module.finrank F C`, and minimum distance
`d = (C : Set (ι → F)).hammingMinDist`,
$$\mathbb{E}[\mathcal{C}] = n(H_n - H_{d-1}) - \sum_{s=k}^{n-d}
  \frac{\alpha(\mathcal{C}, s)}{\binom{n-1}{s}}.$$ -/
theorem expectedCoverageDepth_eq_harmonic_sub_sum_alpha_sub_hammingMinDist {F ι : Type*} [Field F]
    [DecidableEq F] [Fintype ι] [Nonempty ι] {C : LinearCode F ι} (hC : C ≠ ⊥) :
    expectedCoverageDepth C =
      (Fintype.card ι : ℝ) *
          ((harmonic (Fintype.card ι) : ℝ) -
            (harmonic ((C : Set (ι → F)).hammingMinDist - 1) : ℝ)) -
        ∑ s ∈ Finset.Icc (Module.finrank F C)
            (Fintype.card ι - (C : Set (ι → F)).hammingMinDist),
          (alpha C s : ℝ) / (((Fintype.card ι - 1).choose s : ℕ) : ℝ) := by
  let n : ℕ := Fintype.card ι
  let k : ℕ := Module.finrank F C
  let d : ℕ := (C : Set (ι → F)).hammingMinDist
  have hn_pos : 0 < n := Fintype.card_pos
  have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp hC)
  have hd_pos : 1 ≤ d := by
    rw [Nat.succ_le_iff]
    refine Set.hammingMinDist_pos_iff.mpr ?_
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC
    exact ⟨x, hx, 0, C.zero_mem, hx0⟩
  have hsing : k + d ≤ n + 1 := TauCeti.finrank_add_hammingMinDist_le_card_add_one hC
  have hdn : d ≤ n := by omega
  let a : ℕ := n - d + 1
  have hka : k ≤ a := by omega
  have han : a ≤ n := by omega
  have hIcc_union : Finset.Icc k (n - 1) = Finset.Icc k (n - d) ∪ Finset.Icc a (n - 1) := by
    ext s
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc k (n - d)) (Finset.Icc a (n - 1)) := by
    rw [Finset.disjoint_left]
    intro s hs₁ hs₂
    rw [Finset.mem_Icc] at hs₁ hs₂
    omega
  have htail : ∑ s ∈ Finset.Icc a (n - 1),
        (alpha C s : ℝ) / (((n - 1).choose s : ℕ) : ℝ) =
      (n : ℝ) * (harmonic (d - 1) : ℝ) := by
    have hcongr : ∑ s ∈ Finset.Icc a (n - 1),
          (alpha C s : ℝ) / (((n - 1).choose s : ℕ) : ℝ) =
        ∑ s ∈ Finset.Icc a (n - 1), ((n.choose s : ℕ) : ℝ) / (((n - 1).choose s : ℕ) : ℝ) := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [Finset.mem_Icc] at hs
      rw [alpha_eq_choose_of_card_sub_lt_hammingMinDist C (by omega)]
    rw [hcongr, sum_Icc_choose_div_choose hn_pos han]
    have hsub : n - a = d - 1 := by omega
    rw [hsub]
  rw [expectedCoverageDepth_eq_harmonic_sub_sum_alpha, hIcc_union, Finset.sum_union hdisj, htail]
  change (n : ℝ) * (harmonic n : ℝ) -
      (∑ s ∈ Finset.Icc k (n - d), (alpha C s : ℝ) / (((n - 1).choose s : ℕ) : ℝ) +
        (n : ℝ) * (harmonic (d - 1) : ℝ)) =
    (n : ℝ) * ((harmonic n : ℝ) - (harmonic (d - 1) : ℝ)) -
      ∑ s ∈ Finset.Icc k (n - d), (alpha C s : ℝ) / (((n - 1).choose s : ℕ) : ℝ)
  ring

end EnhancedFormula

end Papers.arxiv_2603_06489

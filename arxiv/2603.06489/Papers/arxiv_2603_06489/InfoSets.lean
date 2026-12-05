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
public import Papers.arxiv_2603_06489.Defs

/-!
# Information Sets and $\alpha(\mathcal{C}, s)$

This module formalizes Section 4 of Bertuzzo–Ravagnani–Yaakobi (`arXiv:2603.06489`) on spanning
information sets:

* `IsSpanningInfoSet C S` — coordinate subsets `S` on which the punctured code
  `TauCeti.puncture C S` has full dimension `Module.finrank F C`, together with
  supported-subcode and column-span characterizations and monotonicity.
* `alpha C s` — the count $\alpha(\mathcal{C}, s)$ of `s`-element spanning information sets of `C`,
  vanishing below `Module.finrank F C`, binomial upper bound, and the MDS characterization
  `alpha C (Module.finrank F C) = (Fintype.card ι).choose (Module.finrank F C) ↔ IsMDS C`.
-/

public section

noncomputable section

open scoped BigOperators Matrix
open Finset TauCeti InformationTheory

namespace Papers.arxiv_2603_06489

/-! ### Information sets and `alpha C s` -/

section AlphaAndSpanning

/-- A coordinate subset `S : Finset ι` is an information set in the sense of Section 4 of
`arXiv:2603.06489` when the projection `TauCeti.puncture C S` has dimension equal to
`Module.finrank F C`. -/
def IsSpanningInfoSet {F ι : Type*} [Field F] (C : LinearCode F ι)
    (S : Finset ι) : Prop :=
  Module.finrank F (TauCeti.puncture C (S : Set ι)) = Module.finrank F C

/-- Unfolding formula for `IsSpanningInfoSet`. -/
theorem isSpanningInfoSet_def {F ι : Type*} [Field F] (C : LinearCode F ι)
    (S : Finset ι) :
    IsSpanningInfoSet C S ↔
      Module.finrank F (TauCeti.puncture C (S : Set ι)) = Module.finrank F C :=
  (Iff.rfl)

/-- `IsSpanningInfoSet C S` holds iff `C.supportedSubcode (S : Set ι)ᶜ = ⊥`. -/
theorem isSpanningInfoSet_iff_supportedSubcode_compl_eq_bot {F ι : Type*} [Field F] [Finite ι]
    (C : LinearCode F ι) (S : Finset ι) :
    IsSpanningInfoSet C S ↔ C.supportedSubcode (S : Set ι)ᶜ = ⊥ := by
  have hdim := TauCeti.LinearCode.finrank_puncture_add_finrank_supportedSubcode_compl C (S : Set ι)
  rw [isSpanningInfoSet_def]
  constructor
  · intro h
    have hz : Module.finrank F (C.supportedSubcode (S : Set ι)ᶜ) = 0 := by omega
    exact Submodule.finrank_eq_zero.mp hz
  · intro h
    rw [h, finrank_bot, add_zero] at hdim
    exact hdim

/-- Monotonicity of `IsSpanningInfoSet` under coordinate-set inclusion. -/
theorem isSpanningInfoSet_mono {F ι : Type*} [Field F] [Finite ι] {C : LinearCode F ι}
    {S T : Finset ι} (hST : S ⊆ T) (hS : IsSpanningInfoSet C S) :
    IsSpanningInfoSet C T := by
  rw [isSpanningInfoSet_iff_supportedSubcode_compl_eq_bot] at hS ⊢
  have hle : C.supportedSubcode (T : Set ι)ᶜ ≤ C.supportedSubcode (S : Set ι)ᶜ :=
    LinearCode.supportedSubcode_mono le_rfl (Set.compl_subset_compl.mpr (Finset.coe_subset.mpr hST))
  rw [hS] at hle
  exact eq_bot_iff.mpr hle

/-- For a subset `S` of cardinality `Module.finrank F C`, `IsSpanningInfoSet C S` agrees with
`TauCeti.IsInformationSet C S`. -/
theorem isSpanningInfoSet_iff_isInformationSet {F ι : Type*} [Field F] [Finite ι]
    {C : LinearCode F ι} {S : Finset ι} (hcard : S.card = Module.finrank F C) :
    IsSpanningInfoSet C S ↔ TauCeti.IsInformationSet C (S : Set ι) := by
  let T : Set ι := S
  let _ : Fintype T := Fintype.ofFinite _
  have hdim_coe : Module.finrank F (T → F) = S.card := by
    rw [Module.finrank_fintype_fun_eq_card F, ← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq, Set.ncard_coe_finset]
  constructor
  · intro h
    rw [TauCeti.isInformationSet_iff_puncture_eq_top_and_shorten_compl_eq_bot]
    have hpunc_top : TauCeti.puncture C (S : Set ι) = ⊤ := by
      refine Submodule.eq_top_of_finrank_eq ?_
      change Module.finrank F (TauCeti.puncture C (S : Set ι)) = Module.finrank F (T → F)
      rw [(isSpanningInfoSet_def C S).mp h, hdim_coe, hcard]
    have hbot : TauCeti.shorten C (S : Set ι)ᶜ = ⊥ := by
      have hdim := TauCeti.finrank_puncture_add_finrank_shorten_compl C (S : Set ι)
      rw [(isSpanningInfoSet_def C S).mp h] at hdim
      exact Submodule.finrank_eq_zero.mp (by omega)
    exact ⟨hpunc_top, hbot⟩
  · intro h
    rw [isSpanningInfoSet_iff_supportedSubcode_compl_eq_bot]
    have hbot := h.shorten_compl_eq_bot
    have hcard_eq := TauCeti.LinearCode.finrank_supportedSubcode_eq_finrank_shorten C (S : Set ι)ᶜ
    rw [hbot, finrank_bot] at hcard_eq
    exact Submodule.finrank_eq_zero.mp hcard_eq

/-- For a full-row-rank generator matrix `G` of `C`, `IsSpanningInfoSet C S` holds iff the columns
indexed by `S` span `⊤`. -/
theorem isSpanningInfoSet_iff_span_col {F ι ρ : Type*} [Field F] [Finite ι] [Fintype ρ]
    {C : LinearCode F ι} {G : Matrix ρ ι F} (hG : C.IsGeneratorMatrix G)
    (hli : LinearIndependent F G.row) (S : Finset ι) :
    IsSpanningInfoSet C S ↔ Submodule.span F (G.col '' (S : Set ι)) = ⊤ := by
  have hGC : G.generatedBy = C := (TauCeti.LinearCode.isGeneratorMatrix_def C G).mp hG
  rw [isSpanningInfoSet_def, ← hGC, span_col_image_eq_top_iff_finrank_puncture G hli (S : Set ι)]

/-- The number `α(𝒞, s)` of cardinality-`s` coordinate subsets `S` for which `π_S(𝒞)` has full
dimension `Module.finrank F 𝒞`. -/
def alpha {F ι : Type*} [Field F] (C : LinearCode F ι) (s : ℕ) : ℕ :=
  Nat.card {S : Finset ι // S.card = s ∧ IsSpanningInfoSet C S}

/-- Unfolding formula for `alpha`. -/
theorem alpha_def {F ι : Type*} [Field F] (C : LinearCode F ι) (s : ℕ) :
    alpha C s = Nat.card {S : Finset ι // S.card = s ∧ IsSpanningInfoSet C S} :=
  (rfl)

/-- `Finset.card` characterization of `alpha C s` for any decidable predicate instance. -/
theorem alpha_eq_finset_card {F ι : Type*} [Field F] [Fintype ι] (C : LinearCode F ι) (s : ℕ)
    [DecidablePred fun S : Finset ι ↦ S.card = s ∧ IsSpanningInfoSet C S] :
    alpha C s = #{S : Finset ι | S.card = s ∧ IsSpanningInfoSet C S} := by
  rw [alpha_def, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Generator-matrix characterization of `alpha C s`: the number of `s`-element column subsets
spanning `⊤`. -/
theorem alpha_eq_card_span_col {F ι ρ : Type*} [Field F] [Finite ι] [Fintype ρ]
    {C : LinearCode F ι} {G : Matrix ρ ι F} (hG : C.IsGeneratorMatrix G)
    (hli : LinearIndependent F G.row) (s : ℕ) :
    alpha C s =
      Nat.card {S : Finset ι // S.card = s ∧ Submodule.span F (G.col '' (S : Set ι)) = ⊤} := by
  rw [alpha_def]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun S ↦
    and_congr_right fun _ ↦ isSpanningInfoSet_iff_span_col hG hli S)

/-- `alpha C s = 0` whenever `s < Module.finrank F C`. -/
theorem alpha_eq_zero_of_lt {F ι : Type*} [Field F] (C : LinearCode F ι) {s : ℕ}
    (hs : s < Module.finrank F C) :
    alpha C s = 0 := by
  rw [alpha_def, Nat.card_eq_zero]
  left
  refine ⟨fun ⟨S, hScard, hinfo⟩ ↦ ?_⟩
  let T : Set ι := S
  let _ : Fintype T := Fintype.ofFinite _
  have hle : Module.finrank F (TauCeti.puncture C (S : Set ι)) ≤ S.card := by
    calc Module.finrank F (TauCeti.puncture C (S : Set ι))
        ≤ Module.finrank F (T → F) := Submodule.finrank_le _
      _ = Fintype.card T := Module.finrank_fintype_fun_eq_card F
      _ = S.card := by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  rw [(isSpanningInfoSet_def C S).mp hinfo] at hle
  omega

/-- Trivial binomial upper bound `alpha C s ≤ (Fintype.card ι).choose s`. -/
theorem alpha_le_choose {F ι : Type*} [Field F] [Fintype ι] (C : LinearCode F ι) (s : ℕ) :
    alpha C s ≤ (Fintype.card ι).choose s := by
  let pow : Finset (Finset ι) := (Finset.univ : Finset ι).powersetCard s
  let f : {S : Finset ι // S.card = s ∧ IsSpanningInfoSet C S} → pow :=
    fun S ↦ ⟨S.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2.1⟩⟩
  have hf : Function.Injective f := fun _ _ h ↦
    Subtype.ext (congrArg (Subtype.val : pow → Finset ι) h)
  calc alpha C s
      = Nat.card {S : Finset ι // S.card = s ∧ IsSpanningInfoSet C S} := alpha_def C s
    _ ≤ Nat.card pow := Nat.card_le_card_of_injective f hf
    _ = pow.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    _ = (Fintype.card ι).choose s := by rw [Finset.card_powersetCard, Finset.card_univ]

/-- For an MDS code `C`, `alpha C s = (Fintype.card ι).choose s` for all `dim C ≤ s ≤ card ι`. -/
theorem alpha_eq_choose_of_isMDS {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]
    {C : LinearCode F ι} (hmds : IsMDS C) {s : ℕ} (hks : Module.finrank F C ≤ s)
    (_hsn : s ≤ Fintype.card ι) :
    alpha C s = (Fintype.card ι).choose s := by
  let pow := (Finset.univ : Finset ι).powersetCard s
  let e : {S : Finset ι // S.card = s ∧ IsSpanningInfoSet C S} ≃ pow :=
    { toFun := fun S ↦ ⟨S.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2.1⟩⟩
      invFun := fun S ↦ ⟨S.1, (Finset.mem_powersetCard.mp S.2).2, by
        have hScard : S.1.card = s := (Finset.mem_powersetCard.mp S.2).2
        obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq (hScard ▸ hks)
        have hTncard : (T : Set ι).ncard = Module.finrank F C := by
          rw [Set.ncard_coe_finset, hTcard]
        have hTinfo : TauCeti.IsInformationSet C (T : Set ι) :=
          (TauCeti.isMDS_iff_forall_isInformationSet hmds.ne_bot).mp hmds (T : Set ι) hTncard
        exact isSpanningInfoSet_mono hTS
          ((isSpanningInfoSet_iff_isInformationSet hTcard).mpr hTinfo)⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  calc alpha C s
      = Nat.card {S : Finset ι // S.card = s ∧ IsSpanningInfoSet C S} := alpha_def C s
    _ = Nat.card pow := Nat.card_congr e
    _ = pow.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    _ = (Fintype.card ι).choose s := by rw [Finset.card_powersetCard, Finset.card_univ]

/-- A nonzero linear code `C` of dimension `k` is MDS iff `alpha C k = n.choose k`. -/
theorem alpha_eq_choose_iff_isMDS {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]
    {C : LinearCode F ι} (hC : C ≠ ⊥) :
    alpha C (Module.finrank F C) = (Fintype.card ι).choose (Module.finrank F C) ↔ IsMDS C := by
  have hkn : Module.finrank F C ≤ Fintype.card ι := by
    calc Module.finrank F C ≤ Module.finrank F (ι → F) := Submodule.finrank_le _
      _ = Fintype.card ι := Module.finrank_fintype_fun_eq_card F
  constructor
  · intro halpha
    rw [TauCeti.isMDS_iff_forall_isInformationSet hC]
    intro s hs
    have hs_fin : s.Finite := Set.toFinite s
    let S : Finset ι := hs_fin.toFinset
    have hScard : S.card = Module.finrank F C := by
      rw [← Set.ncard_coe_finset S, hs_fin.coe_toFinset, hs]
    let A := {T : Finset ι // T.card = Module.finrank F C ∧ IsSpanningInfoSet C T}
    let B : Finset (Finset ι) := (Finset.univ : Finset ι).powersetCard (Module.finrank F C)
    let f : A → B := fun T ↦ ⟨T.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, T.2.1⟩⟩
    have hf_inj : Function.Injective f := fun _ _ h ↦
      Subtype.ext (congrArg (Subtype.val : B → Finset ι) h)
    let _ : Fintype A := Fintype.ofFinite A
    have hcard_eq : Fintype.card A = Fintype.card B := by
      have hA : Fintype.card A = alpha C (Module.finrank F C) :=
        (Nat.card_eq_fintype_card (α := A)).symm
      have hB : Fintype.card B = (Fintype.card ι).choose (Module.finrank F C) := by
        rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ]
      exact hA.trans (halpha.trans hB.symm)
    have hf_surj : Function.Surjective f :=
      (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq hcard_eq)).mp hf_inj
    have hS_mem : S ∈ B := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hScard⟩
    obtain ⟨T, hT⟩ := hf_surj ⟨S, hS_mem⟩
    have hTS : T.1 = S := congrArg (Subtype.val : B → Finset ι) hT
    have hSinfo : IsSpanningInfoSet C S := hTS ▸ T.2.2
    have hcoe : (S : Set ι) = s := hs_fin.coe_toFinset
    simpa [hcoe] using (isSpanningInfoSet_iff_isInformationSet hScard).mp hSinfo
  · intro hmds
    exact alpha_eq_choose_of_isMDS hmds le_rfl hkn

end AlphaAndSpanning

end Papers.arxiv_2603_06489

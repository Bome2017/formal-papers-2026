module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yufeng Zhou, Hua Sun, "On the Computation
   Rate of All-Reduce", arXiv:2602.22482 (v1), https://arxiv.org/abs/2602.22482. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_22482.Model
public import PaperLib.InformationTheory.Entropy.Conditional

/-!
# Cut-Set Upper Bound for All-Reduce

Information-theoretic and operational cut-set converse bounds for the All-Reduce problem over
directed bandwidth networks, establishing $R^* \le \overline{R}$.

## Main declarations

- `Papers.arxiv_2602_22482.entropic_cutCapacity_bound`: cut-set capacity upper bound on any
  finite probability space across a fixed nonempty proper node cut.
- `Papers.arxiv_2602_22482.entropic_cutSet_bound`: information-theoretic cut-set upper bound
  $L / n \le \overline{R}$ from the Section 2 entropy axioms.
- `Papers.arxiv_2602_22482.protocol_cutSet_bound`: operational converse bound $L / n \le
  \overline{R}$ for any causal zero-error All-Reduce protocol.
- `Papers.arxiv_2602_22482.bddAbove_achievableRates`: boundedness above of `achievableRates N F`.
- `Papers.arxiv_2602_22482.maxComputationRate_le_cutSetBound`: Theorem 1,
  `maxComputationRate N F ≤ cutSetBound N hK`.

## Source correspondence

Corresponds to Section 3.1 (Cut-Set Upper Bound, Theorem 1, Eqs. (6)–(14)) of `arXiv:2602.22482v1`.
-/

public section

open scoped ENNReal
open Finset BigOperators MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2602_22482

/-! ### 1. Information-Theoretic Chain Rule and Subadditivity Helpers -/

section EntropyHelpers

private lemma measurable_of_finite {α β : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] (f : α → β) : Measurable f :=
  fun s _ ↦ (f ⁻¹' s).toFinite.measurableSet

private lemma sum_ne_eq_sum_erase {V M : Type*} [Fintype V] [DecidableEq V] [AddCommMonoid M]
    (s : V) (f : V → M) :
    (∑ k : {k : V // k ≠ s}, f k.1) = ∑ k ∈ Finset.univ.erase s, f k :=
  (Finset.sum_subtype (Finset.univ.erase s) (p := fun k ↦ k ≠ s)
    (fun k ↦ Finset.mem_erase.trans (and_iff_left (Finset.mem_univ k))) f).symm

private lemma sum_not_mem_eq_sum_sdiff {V M : Type*} [Fintype V] [DecidableEq V]
    [AddCommMonoid M] (S : Finset V) (f : V → M) :
    (∑ j : {j : V // j ∉ S}, f j.1) = ∑ j ∈ Finset.univ \ S, f j :=
  (Finset.sum_subtype (Finset.univ \ S) (p := fun j ↦ j ∉ S)
    (fun j ↦ Finset.mem_sdiff.trans (and_iff_right (Finset.mem_univ j))) f).symm

private lemma sum_mem_eq_sum {V M : Type*} [AddCommMonoid M] (S : Finset V) (f : V → M) :
    (∑ i : {i : V // i ∈ S}, f i.1) = ∑ i ∈ S, f i :=
  (Finset.sum_subtype S (p := fun i ↦ i ∈ S) (fun _ ↦ Iff.rfl) f).symm

private lemma shannonEntropyRVReal_pi_fin_le_sum {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {α : Fin m → Type*} [∀ k, Fintype (α k)] [∀ k, MeasurableSpace (α k)]
    [∀ k, MeasurableSingletonClass (α k)] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : ∀ k : Fin m, Ω → α k} (hU : ∀ k, AEMeasurable (U k) P) :
    InformationTheory.shannonEntropyRVReal (fun ω (k : Fin m) ↦ U k ω) P ≤
      ∑ k : Fin m, InformationTheory.shannonEntropyRVReal (U k) P := by
  rw [InformationTheory.shannonEntropyRVReal_pi_fin hU]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  exact InformationTheory.condEntropyRVReal_le_shannonEntropyRVReal (hU k)
    (AEMeasurable.of_eval fun j ↦ hU ⟨j.val, j.isLt.trans k.isLt⟩)

private lemma shannonEntropyRVReal_pi_le_sum {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)]
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : ∀ i : ι, Ω → α i}
    (hU : ∀ i, AEMeasurable (U i) P) :
    InformationTheory.shannonEntropyRVReal (fun ω (i : ι) ↦ U i ω) P ≤
      ∑ i : ι, InformationTheory.shannonEntropyRVReal (U i) P := by
  let e := Fintype.equivFin ι
  let ePi : (∀ i : ι, α i) ≃ᵐ (∀ k : Fin (Fintype.card ι), α (e.symm k)) :=
    ⟨Equiv.piCongrLeft' α e, measurable_of_finite _, measurable_of_finite _⟩
  have hcomp := InformationTheory.shannonEntropyRVReal_comp_equiv ePi (AEMeasurable.of_eval hU)
  change InformationTheory.shannonEntropyRVReal
      (fun ω (k : Fin (Fintype.card ι)) ↦ U (e.symm k) ω) P = _ at hcomp
  rw [← hcomp]
  refine (shannonEntropyRVReal_pi_fin_le_sum fun k ↦ hU (e.symm k)).trans_eq ?_
  exact e.symm.sum_comp fun i ↦ InformationTheory.shannonEntropyRVReal (U i) P

private lemma condEntropyRVReal_pi_fin_le_sum {Ω Z : Type*} [MeasurableSpace Ω] {m : ℕ}
    {α : Fin m → Type*} [∀ k, Fintype (α k)] [∀ k, MeasurableSpace (α k)]
    [∀ k, MeasurableSingletonClass (α k)] [Fintype Z] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : ∀ k : Fin m, Ω → α k} (hU : ∀ k, AEMeasurable (U k) P)
    {W : Ω → Z} (hW : AEMeasurable W P) :
    InformationTheory.condEntropyRVReal (fun ω (k : Fin m) ↦ U k ω) W P ≤
      ∑ k : Fin m, InformationTheory.condEntropyRVReal (U k) W P := by
  induction m with
  | zero =>
    have huniq : Unique (∀ k : Fin 0, α k) := inferInstance
    rw [show (fun ω (k : Fin 0) ↦ U k ω) = fun _ ↦ default from
        funext fun _ ↦ Unique.eq_default _,
      InformationTheory.condEntropyRVReal_const_left _ hW, Finset.univ_eq_empty,
      Finset.sum_empty]
  | succ m ih =>
    let e : (∀ k : Fin (m + 1), α k) ≃ᵐ α (Fin.last m) × (∀ j : Fin m, α j.castSucc) :=
      ⟨(Fin.snocEquiv α).symm, measurable_of_finite _, measurable_of_finite _⟩
    have hcomp := InformationTheory.condEntropyRVReal_comp_equiv_left e
      (AEMeasurable.of_eval hU) hW
    change InformationTheory.condEntropyRVReal
        (fun ω ↦ (U (Fin.last m) ω, fun j : Fin m ↦ U j.castSucc ω)) W P = _ at hcomp
    rw [← hcomp, InformationTheory.condEntropyRVReal_prod_left (hU (Fin.last m))
      (AEMeasurable.of_eval fun j : Fin m ↦ hU j.castSucc) hW, Fin.sum_univ_castSucc]
    linarith [ih fun j ↦ hU j.castSucc,
      InformationTheory.condEntropyRVReal_prod_right_le (hU (Fin.last m))
        (AEMeasurable.of_eval fun j : Fin m ↦ hU j.castSucc) hW]

private lemma condEntropyRVReal_pi_le_sum {Ω ι Z : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)]
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : ∀ i : ι, Ω → α i}
    (hU : ∀ i, AEMeasurable (U i) P) {W : Ω → Z} (hW : AEMeasurable W P) :
    InformationTheory.condEntropyRVReal (fun ω (i : ι) ↦ U i ω) W P ≤
      ∑ i : ι, InformationTheory.condEntropyRVReal (U i) W P := by
  let e := Fintype.equivFin ι
  let ePi : (∀ i : ι, α i) ≃ᵐ (∀ k : Fin (Fintype.card ι), α (e.symm k)) :=
    ⟨Equiv.piCongrLeft' α e, measurable_of_finite _, measurable_of_finite _⟩
  have hcomp := InformationTheory.condEntropyRVReal_comp_equiv_left ePi
    (AEMeasurable.of_eval hU) hW
  change InformationTheory.condEntropyRVReal
      (fun ω (k : Fin (Fintype.card ι)) ↦ U (e.symm k) ω) W P = _ at hcomp
  rw [← hcomp]
  refine (condEntropyRVReal_pi_fin_le_sum (fun k ↦ hU (e.symm k)) hW).trans_eq ?_
  exact e.symm.sum_comp fun i ↦ InformationTheory.condEntropyRVReal (U i) W P

private lemma condEntropyRVReal_le_comp_left {Ω X Y Z : Type*} [MeasurableSpace Ω]
    [Fintype X] [Fintype Y] [Fintype Z] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → X} (hU : AEMeasurable U P) {W : Ω → Z} (hW : AEMeasurable W P)
    {f : X → Y} (hf : Measurable f) :
    InformationTheory.condEntropyRVReal (f ∘ U) W P ≤
      InformationTheory.condEntropyRVReal U W P := by
  have h1 := InformationTheory.condEntropyRVReal_prod_left hU (hf.comp_aemeasurable hU) hW
  have h2 := InformationTheory.condEntropyRVReal_prod_left (hf.comp_aemeasurable hU) hU hW
  have hswap := InformationTheory.condEntropyRVReal_comp_equiv_left
    (MeasurableEquiv.prodComm (α := X) (β := Y)) (hU.prodMk (hf.comp_aemeasurable hU)) hW
  change InformationTheory.condEntropyRVReal (fun ω ↦ ((f ∘ U) ω, U ω)) W P = _ at hswap
  have hdet : InformationTheory.condEntropyRVReal (f ∘ U) (fun ω ↦ (U ω, W ω)) P = 0 := by
    change InformationTheory.condEntropyRVReal ((f ∘ Prod.fst) ∘ fun ω ↦ (U ω, W ω))
      (fun ω ↦ (U ω, W ω)) P = 0
    exact InformationTheory.condEntropyRVReal_comp_self (hf.comp measurable_fst) (hU.prodMk hW)
  linarith [InformationTheory.condEntropyRVReal_nonneg U (fun ω ↦ ((f ∘ U) ω, W ω)) P]

private lemma condMutualInfoRVReal_comp_equiv_right {Ω X Y Y' Z : Type*} [MeasurableSpace Ω]
    [Fintype X] [Fintype Y] [Fintype Y'] [Fintype Z] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y]
    [MeasurableSpace Y'] [MeasurableSingletonClass Y'] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] (e : Y ≃ᵐ Y') {U : Ω → X} {V : Ω → Y} {W : Ω → Z}
    {P : Measure Ω} (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hW : AEMeasurable W P) :
    InformationTheory.condMutualInfoRVReal U (e ∘ V) W P =
      InformationTheory.condMutualInfoRVReal U V W P := by
  rw [InformationTheory.condMutualInfoRVReal_def, InformationTheory.condMutualInfoRVReal_def,
    InformationTheory.condEntropyRVReal_comp_equiv_left e hV hW]
  have hp := InformationTheory.condEntropyRVReal_comp_equiv_left
    ((MeasurableEquiv.refl X).prodCongr e) (hU.prodMk hV) hW
  change InformationTheory.condEntropyRVReal (fun ω ↦ (U ω, (e ∘ V) ω)) W P = _ at hp
  rw [hp]

private lemma condMutualInfoRVReal_prod_elim_right {Ω X Y₁ Y₂ Z : Type*} [MeasurableSpace Ω]
    [Fintype X] [Fintype Y₁] [Fintype Y₂] [Fintype Z] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y₁] [MeasurableSingletonClass Y₁]
    [MeasurableSpace Y₂] [MeasurableSingletonClass Y₂] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] {U : Ω → X} {V₁ : Ω → Y₁} {V₂ : Ω → Y₂} {W : Ω → Z}
    {P : Measure Ω} [IsProbabilityMeasure P] (hU : AEMeasurable U P)
    (hV₁ : AEMeasurable V₁ P) (hV₂ : AEMeasurable V₂ P) (hW : AEMeasurable W P)
    (h0 : InformationTheory.condEntropyRVReal V₂ (fun ω ↦ (V₁ ω, W ω)) P = 0) :
    InformationTheory.condMutualInfoRVReal U (fun ω ↦ (V₁ ω, V₂ ω)) W P =
      InformationTheory.condMutualInfoRVReal U V₁ W P := by
  have h1 : InformationTheory.condEntropyRVReal (fun ω ↦ (V₁ ω, V₂ ω)) W P =
      InformationTheory.condEntropyRVReal V₁ W P := by
    have hswap := InformationTheory.condEntropyRVReal_comp_equiv_left
      (MeasurableEquiv.prodComm (α := Y₂) (β := Y₁)) (hV₂.prodMk hV₁) hW
    change InformationTheory.condEntropyRVReal (fun ω ↦ (V₁ ω, V₂ ω)) W P = _ at hswap
    rw [hswap, InformationTheory.condEntropyRVReal_prod_left hV₂ hV₁ hW, h0, add_zero]
  have h2 : InformationTheory.condEntropyRVReal (fun ω ↦ (U ω, (V₁ ω, V₂ ω))) W P =
      InformationTheory.condEntropyRVReal (fun ω ↦ (U ω, V₁ ω)) W P := by
    let e : X × (Y₁ × Y₂) ≃ᵐ Y₂ × (X × Y₁) :=
      MeasurableEquiv.prodAssoc.symm.trans MeasurableEquiv.prodComm
    have hswap := InformationTheory.condEntropyRVReal_comp_equiv_left e
      (hU.prodMk (hV₁.prodMk hV₂)) hW
    change InformationTheory.condEntropyRVReal (fun ω ↦ (V₂ ω, (U ω, V₁ ω))) W P = _ at hswap
    rw [← hswap, InformationTheory.condEntropyRVReal_prod_left hV₂ (hU.prodMk hV₁) hW]
    have hsub : InformationTheory.condEntropyRVReal V₂ (fun ω ↦ ((U ω, V₁ ω), W ω)) P = 0 := by
      have heq := InformationTheory.condEntropyRVReal_comp_equiv_right
        (MeasurableEquiv.prodAssoc (α := X) (β := Y₁) (γ := Z)) hV₂
        ((hU.prodMk hV₁).prodMk hW)
      change InformationTheory.condEntropyRVReal V₂ (fun ω ↦ (U ω, (V₁ ω, W ω))) P = _ at heq
      rw [← heq]
      exact le_antisymm
        ((InformationTheory.condEntropyRVReal_prod_right_le hV₂ hU (hV₁.prodMk hW)).trans_eq h0)
        (InformationTheory.condEntropyRVReal_nonneg _ _ _)
    rw [hsub, add_zero]
  rw [InformationTheory.condMutualInfoRVReal_def, InformationTheory.condMutualInfoRVReal_def,
    h1, h2]

private lemma condMutualInfoRVReal_le_shannonEntropyRVReal {Ω X Y Z : Type*} [MeasurableSpace Ω]
    [Fintype X] [Fintype Y] [Fintype Z] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] {U : Ω → X} {V : Ω → Y} {W : Ω → Z}
    {P : Measure Ω} [IsProbabilityMeasure P] (hU : AEMeasurable U P)
    (hV : AEMeasurable V P) (hW : AEMeasurable W P) :
    InformationTheory.condMutualInfoRVReal U V W P ≤
      InformationTheory.shannonEntropyRVReal V P := by
  rw [InformationTheory.condMutualInfoRVReal_comm hU hV hW,
    InformationTheory.condMutualInfoRVReal_eq_cond_sub hV hU hW]
  linarith [InformationTheory.condEntropyRVReal_nonneg V (fun ω ↦ (U ω, W ω)) P,
    InformationTheory.condEntropyRVReal_le_shannonEntropyRVReal hV hW]

end EntropyHelpers

/-! ### 2. Information-Theoretic Cut-Set Upper Bound -/

section EntropicCutSet

private lemma shannonEntropyRVReal_finFun_le {Ω F : Type*} [MeasurableSpace Ω]
    [Fintype F] [MeasurableSpace F] [MeasurableSingletonClass F]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (m : ℕ) (U : Ω → (Fin m → F)) :
    InformationTheory.shannonEntropyRVReal U μ ≤ (m : ℝ) * Real.log (Fintype.card F) := by
  rw [InformationTheory.shannonEntropyRVReal_def]
  refine (InformationTheory.shannonEntropyReal_le_log_card (μ.map U)).trans_eq ?_
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]

private lemma sum_entropy_and_cond_eq_of_cut {Ω V F : Type*} [Fintype V] [DecidableEq V]
    [AddCommGroup F] [Fintype F] [MeasurableSpace F] [MeasurableSingletonClass F]
    [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (L : ℕ) (s : V)
    (W : V → Ω → (Fin L → F))
    (hW_ent : ∀ k : V, InformationTheory.shannonEntropyRVReal (W k) μ =
      (L : ℝ) * Real.log (Fintype.card F))
    (hW_indep : InformationTheory.shannonEntropyRVReal (fun ω k ↦ W k ω) μ =
      ∑ k : V, InformationTheory.shannonEntropyRVReal (W k) μ) :
    let Z : Ω → (Fin L → F) := fun ω ℓ ↦ ∑ k : V, W k ω ℓ
    let W_nes : Ω → ((k : {k : V // k ≠ s}) → (Fin L → F)) := fun ω k ↦ W k.1 ω
    InformationTheory.shannonEntropyRVReal Z μ = (L : ℝ) * Real.log (Fintype.card F) ∧
      InformationTheory.condEntropyRVReal Z W_nes μ =
        InformationTheory.shannonEntropyRVReal Z μ := by
  intro Z W_nes
  have hW : ∀ k : V, AEMeasurable (W k) μ := fun k ↦ (measurable_of_finite (W k)).aemeasurable
  have hZ : AEMeasurable Z μ := (measurable_of_finite Z).aemeasurable
  have hW_nes : AEMeasurable W_nes μ := (measurable_of_finite W_nes).aemeasurable
  let eW : (∀ k : V, Fin L → F) ≃ᵐ (Fin L → F) × ((k : {k : V // k ≠ s}) → (Fin L → F)) :=
    ⟨{ toFun := fun w ↦ (w s, fun k ↦ w k.1)
       invFun := fun p k ↦ if hk : k = s then p.1 else p.2 ⟨k, hk⟩
       left_inv := fun w ↦ funext fun k ↦ by by_cases hk : k = s <;> simp [hk]
       right_inv := fun p ↦ Prod.ext (dite_eq_left rfl)
         (funext fun ⟨k, hk⟩ ↦ dite_eq_right hk) },
      measurable_of_finite _, measurable_of_finite _⟩
  have hW_split :
      InformationTheory.shannonEntropyRVReal (fun ω k ↦ W k ω) μ =
      InformationTheory.shannonEntropyRVReal W_nes μ +
        InformationTheory.condEntropyRVReal (W s) W_nes μ := by
    have hcomp := InformationTheory.shannonEntropyRVReal_comp_equiv eW (AEMeasurable.of_eval hW)
    change InformationTheory.shannonEntropyRVReal (fun ω ↦ (W s ω, W_nes ω)) μ = _ at hcomp
    rw [← hcomp, InformationTheory.shannonEntropyRVReal_prod_eq_right (hW s) hW_nes]
  have hW_nes_le :
      InformationTheory.shannonEntropyRVReal W_nes μ ≤
      ∑ k : {k : V // k ≠ s}, InformationTheory.shannonEntropyRVReal (W k.1) μ :=
    shannonEntropyRVReal_pi_le_sum fun k ↦ hW k.1
  have hWs_le :
      InformationTheory.condEntropyRVReal (W s) W_nes μ ≤
      InformationTheory.shannonEntropyRVReal (W s) μ :=
    InformationTheory.condEntropyRVReal_le_shannonEntropyRVReal (hW s) hW_nes
  have hsum_split :
      (∑ k : V, InformationTheory.shannonEntropyRVReal (W k) μ) =
      InformationTheory.shannonEntropyRVReal (W s) μ +
        ∑ k : {k : V // k ≠ s}, InformationTheory.shannonEntropyRVReal (W k.1) μ := by
    rw [sum_ne_eq_sum_erase s (fun k ↦ InformationTheory.shannonEntropyRVReal (W k) μ),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s)]
  have hWs_cond :
      InformationTheory.condEntropyRVReal (W s) W_nes μ =
      (L : ℝ) * Real.log (Fintype.card F) := by
    rw [← hW_ent s]
    linarith
  let eSum : (Fin L → F) × ((k : {k : V // k ≠ s}) → (Fin L → F)) ≃ᵐ
      (Fin L → F) × ((k : {k : V // k ≠ s}) → (Fin L → F)) :=
    ⟨{ toFun := fun p ↦ (fun ℓ ↦ p.1 ℓ + ∑ k : {k : V // k ≠ s}, p.2 k ℓ, p.2)
       invFun := fun q ↦ (fun ℓ ↦ q.1 ℓ - ∑ k : {k : V // k ≠ s}, q.2 k ℓ, q.2)
       left_inv := fun p ↦ Prod.ext (funext fun ℓ ↦ add_sub_cancel_right _ _) rfl
       right_inv := fun q ↦ Prod.ext (funext fun ℓ ↦ sub_add_cancel _ _) rfl },
      measurable_of_finite _, measurable_of_finite _⟩
  have heSum_apply : ∀ ω, eSum (W s ω, W_nes ω) = (Z ω, W_nes ω) := by
    intro ω
    ext ℓ
    · dsimp [eSum, Z, W_nes]
      rw [sum_ne_eq_sum_erase s (fun k ↦ W k ω ℓ),
        Finset.add_sum_erase Finset.univ (fun k ↦ W k ω ℓ) (Finset.mem_univ s)]
    · rfl
  have hZ_cond :
      InformationTheory.condEntropyRVReal Z W_nes μ =
      InformationTheory.condEntropyRVReal (W s) W_nes μ := by
    have hprod_eq :
        InformationTheory.shannonEntropyRVReal (fun ω ↦ (Z ω, W_nes ω)) μ =
        InformationTheory.shannonEntropyRVReal (fun ω ↦ (W s ω, W_nes ω)) μ := by
      have hfn : (fun ω ↦ (Z ω, W_nes ω)) = eSum ∘ fun ω ↦ (W s ω, W_nes ω) :=
        funext fun ω ↦ (heSum_apply ω).symm
      rw [hfn]
      exact InformationTheory.shannonEntropyRVReal_comp_equiv eSum ((hW s).prodMk hW_nes)
    rw [InformationTheory.shannonEntropyRVReal_prod_eq_right hZ hW_nes,
      InformationTheory.shannonEntropyRVReal_prod_eq_right (hW s) hW_nes] at hprod_eq
    linarith
  have hZ_le : InformationTheory.shannonEntropyRVReal Z μ ≤
      (L : ℝ) * Real.log (Fintype.card F) :=
    shannonEntropyRVReal_finFun_le L Z
  have hZ_ge : InformationTheory.condEntropyRVReal Z W_nes μ ≤
      InformationTheory.shannonEntropyRVReal Z μ :=
    InformationTheory.condEntropyRVReal_le_shannonEntropyRVReal hZ hW_nes
  refine ⟨?_, ?_⟩ <;> linarith

private lemma condEntropyRVReal_superDest_tx_eq_zero {Ω V F : Type*} [Fintype V] [DecidableEq V]
    [Fintype F] [MeasurableSpace F] [MeasurableSingletonClass F]
    [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (N : Network V) (μ : Measure Ω) [IsProbabilityMeasure μ] (L n : ℕ)
    (S : Finset V) (s : V) (hs : s ∈ S)
    (W : V → Ω → (Fin L → F))
    (X : Fin n → ∀ i j : V, Ω → (Fin (N.bw i j) → F))
    (hdet : ∀ (t : Fin n) (i : V),
      InformationTheory.condEntropyRVReal (fun ω j ↦ X t i j ω)
        (fun ω ↦ (W i ω,
          fun (r : Fin t.val) (m : V) ↦ X ⟨r.val, r.isLt.trans t.isLt⟩ m i ω)) μ = 0) :
    let X_S_Sc : Ω → (Fin n → (i : {i : V // i ∈ S}) → (j : {j : V // j ∉ S}) →
        Fin (N.bw i.1 j.1) → F) := fun ω t i j ↦ X t i.1 j.1 ω
    let X_Sc_Sc : Ω → (Fin n → (i : {i : V // i ∉ S}) → (j : {j : V // j ∉ S}) →
        Fin (N.bw i.1 j.1) → F) := fun ω t i j ↦ X t i.1 j.1 ω
    let W_nes : Ω → ((k : {k : V // k ≠ s}) → (Fin L → F)) := fun ω k ↦ W k.1 ω
    InformationTheory.condEntropyRVReal X_Sc_Sc (fun ω ↦ (X_S_Sc ω, W_nes ω)) μ = 0 := by
  intro X_S_Sc X_Sc_Sc W_nes
  let C : Ω → _ := fun ω ↦ (X_S_Sc ω, W_nes ω)
  have hC : AEMeasurable C μ := (measurable_of_finite C).aemeasurable
  suffices h : ∀ (m : ℕ) (hm : m ≤ n),
      InformationTheory.condEntropyRVReal
        (fun ω (t : Fin m) (i : {i : V // i ∉ S}) (j : {j : V // j ∉ S}) ↦
          X ⟨t.val, Nat.lt_of_lt_of_le t.isLt hm⟩ i.1 j.1 ω) C μ = 0 by
    exact h n le_rfl
  intro m
  induction m with
  | zero =>
    intro hm
    let U₀ : Ω → (Fin 0 → (i : {i : V // i ∉ S}) → (j : {j : V // j ∉ S}) →
        Fin (N.bw i.1 j.1) → F) :=
      fun ω t i j ↦ X ⟨t.val, Nat.lt_of_lt_of_le t.isLt hm⟩ i.1 j.1 ω
    have huniq : Unique (Fin 0 → (i : {i : V // i ∉ S}) → (j : {j : V // j ∉ S}) →
        Fin (N.bw i.1 j.1) → F) := inferInstance
    change InformationTheory.condEntropyRVReal U₀ C μ = 0
    rw [show U₀ = fun _ ↦ default from funext fun _ ↦ Unique.eq_default _,
      InformationTheory.condEntropyRVReal_const_left _ hC]
  | succ m ih =>
    intro hm
    let t₀ : Fin n := ⟨m, hm⟩
    let U_succ : Ω → (Fin (m + 1) → (i : {i : V // i ∉ S}) → (j : {j : V // j ∉ S}) →
        Fin (N.bw i.1 j.1) → F) :=
      fun ω t i j ↦ X ⟨t.val, Nat.lt_of_lt_of_le t.isLt hm⟩ i.1 j.1 ω
    let U_prev : Ω → (Fin m → (i : {i : V // i ∉ S}) → (j : {j : V // j ∉ S}) →
        Fin (N.bw i.1 j.1) → F) :=
      fun ω t i j ↦ X ⟨t.val, Nat.lt_of_lt_of_le t.isLt (le_of_lt hm)⟩ i.1 j.1 ω
    let V_t0 : Ω → ((i : {i : V // i ∉ S}) → (j : {j : V // j ∉ S}) →
        Fin (N.bw i.1 j.1) → F) :=
      fun ω i j ↦ X t₀ i.1 j.1 ω
    let β : Fin (m + 1) → Type _ :=
      fun _ ↦ (i : {i : V // i ∉ S}) → (j : {j : V // j ∉ S}) → Fin (N.bw i.1 j.1) → F
    let e : (∀ k : Fin (m + 1), β k) ≃ᵐ β (Fin.last m) × (∀ j : Fin m, β j.castSucc) :=
      ⟨(Fin.snocEquiv β).symm, measurable_of_finite _, measurable_of_finite _⟩
    have hcomp := InformationTheory.condEntropyRVReal_comp_equiv_left e
      (measurable_of_finite U_succ).aemeasurable hC
    change InformationTheory.condEntropyRVReal (fun ω ↦ (V_t0 ω, U_prev ω)) C μ = _ at hcomp
    change InformationTheory.condEntropyRVReal U_succ C μ = 0
    rw [← hcomp, InformationTheory.condEntropyRVReal_prod_left
        (measurable_of_finite V_t0).aemeasurable (measurable_of_finite U_prev).aemeasurable hC,
      ih (le_of_lt hm), zero_add]
    refine le_antisymm ?_ (InformationTheory.condEntropyRVReal_nonneg _ _ _)
    refine (condEntropyRVReal_pi_le_sum (fun (_ : {i : V // i ∉ S}) ↦
      (measurable_of_finite _).aemeasurable) (measurable_of_finite _).aemeasurable).trans ?_
    refine Finset.sum_nonpos fun i _ ↦ ?_
    have hi_ne : i.1 ≠ s := fun h ↦ i.2 (h ▸ hs)
    let proj_Sc : (∀ j : V, Fin (N.bw i.1 j) → F) →
        ((j : {j : V // j ∉ S}) → Fin (N.bw i.1 j.1) → F) :=
      fun x j ↦ x j.1
    have hleft :
        InformationTheory.condEntropyRVReal (fun ω (j : {j : V // j ∉ S}) ↦ X t₀ i.1 j.1 ω)
          (fun ω ↦ (U_prev ω, C ω)) μ ≤
        InformationTheory.condEntropyRVReal (fun ω j ↦ X t₀ i.1 j ω)
          (fun ω ↦ (U_prev ω, C ω)) μ := by
      change InformationTheory.condEntropyRVReal (proj_Sc ∘ fun ω j ↦ X t₀ i.1 j ω)
        (fun ω ↦ (U_prev ω, C ω)) μ ≤ _
      exact condEntropyRVReal_le_comp_left (measurable_of_finite _).aemeasurable
        (measurable_of_finite _).aemeasurable (measurable_of_finite proj_Sc)
    let g : (Fin m → (i' : {i' : V // i' ∉ S}) → (j : {j : V // j ∉ S}) →
          Fin (N.bw i'.1 j.1) → F) ×
        ((Fin n → (i' : {i' : V // i' ∈ S}) → (j : {j : V // j ∉ S}) →
          Fin (N.bw i'.1 j.1) → F) ×
          ((k : {k : V // k ≠ s}) → (Fin L → F))) →
        (Fin L → F) × (Fin t₀.val → ∀ u : V, Fin (N.bw u i.1) → F) :=
      fun p ↦ (p.2.2 ⟨i.1, hi_ne⟩, fun r u ↦
        if hu : u ∈ S then
          p.2.1 ⟨r.val, Nat.lt_trans r.isLt hm⟩ ⟨u, hu⟩ i
        else
          p.1 r ⟨u, hu⟩ i)
    have hright :
        InformationTheory.condEntropyRVReal (fun ω j ↦ X t₀ i.1 j ω)
          (fun ω ↦ (U_prev ω, C ω)) μ ≤
        InformationTheory.condEntropyRVReal (fun ω j ↦ X t₀ i.1 j ω)
          (g ∘ fun ω ↦ (U_prev ω, C ω)) μ :=
      InformationTheory.condEntropyRVReal_le_comp_right
        (measurable_of_finite _).aemeasurable (measurable_of_finite _).aemeasurable
        (measurable_of_finite g)
    have hg_eq :
        (g ∘ fun ω ↦ (U_prev ω, C ω)) =
        fun ω ↦ (W i.1 ω, fun (r : Fin t₀.val) (u : V) ↦
          X ⟨r.val, r.isLt.trans t₀.isLt⟩ u i.1 ω) := by
      funext ω
      ext1
      · rfl
      · funext r u
        dsimp [g, U_prev, C, X_S_Sc, W_nes]
        split_ifs <;> rfl
    rw [hg_eq, hdet t₀ i.1] at hright
    exact hleft.trans hright

/-- **Information-theoretic cut-set capacity bound** across a fixed nonempty proper node cut `S`
on a finite probability space. -/
theorem entropic_cutCapacity_bound {V : Type*} [Fintype V] [DecidableEq V]
    (N : Network V) {F : Type*} [AddCommGroup F] [Fintype F]
    [MeasurableSpace F] [MeasurableSingletonClass F] (hF : 2 ≤ Fintype.card F)
    {Ω : Type*} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {L n : ℕ} (hn : 0 < n)
    (S : Finset V) (hne : S.Nonempty) (hnu : S ≠ Finset.univ)
    (W : V → Ω → (Fin L → F))
    (X : Fin n → ∀ i j : V, Ω → (Fin (N.bw i j) → F))
    (hW_ent : ∀ k : V, InformationTheory.shannonEntropyRVReal (W k) μ =
      (L : ℝ) * Real.log (Fintype.card F))
    (hW_indep : InformationTheory.shannonEntropyRVReal (fun ω k ↦ W k ω) μ =
      ∑ k : V, InformationTheory.shannonEntropyRVReal (W k) μ)
    (hdet : ∀ (t : Fin n) (i : V),
      InformationTheory.condEntropyRVReal (fun ω j ↦ X t i j ω)
        (fun ω ↦ (W i ω,
          fun (r : Fin t.val) (m : V) ↦ X ⟨r.val, r.isLt.trans t.isLt⟩ m i ω)) μ = 0)
    (hdec : ∀ i : V,
      InformationTheory.condEntropyRVReal (fun ω ℓ ↦ ∑ k : V, W k ω ℓ)
        (fun ω ↦ (W i ω, fun (t : Fin n) (k : V) ↦ X t k i ω)) μ = 0) :
    (L : ℝ) / (n : ℝ) ≤ (cutCapacity N S : ℝ) := by
  let _ : Fintype Ω := Fintype.ofFinite Ω
  obtain ⟨s, hs⟩ := hne
  have hj₀_ex : ∃ j₀ : V, j₀ ∉ S := by
    by_contra hall
    push Not at hall
    exact hnu (Finset.eq_univ_iff_forall.mpr hall)
  obtain ⟨j₀, hj₀⟩ := hj₀_ex
  have hj₀_ne : j₀ ≠ s := fun h ↦ hj₀ (h ▸ hs)
  let Z : Ω → (Fin L → F) := fun ω ℓ ↦ ∑ k : V, W k ω ℓ
  let W_nes : Ω → ((k : {k : V // k ≠ s}) → (Fin L → F)) := fun ω k ↦ W k.1 ω
  let Y_Sc : Ω → (Fin n → (j : {j : V // j ∉ S}) → ∀ i : V, Fin (N.bw i j.1) → F) :=
    fun ω t j i ↦ X t i j.1 ω
  let X_all_Sc : Ω → (Fin n → (i : V) → (j : {j : V // j ∉ S}) → Fin (N.bw i j.1) → F) :=
    fun ω t i j ↦ X t i j.1 ω
  let X_S_Sc : Ω → (Fin n → (i : {i : V // i ∈ S}) → (j : {j : V // j ∉ S}) →
      Fin (N.bw i.1 j.1) → F) := fun ω t i j ↦ X t i.1 j.1 ω
  let X_Sc_Sc : Ω → (Fin n → (i : {i : V // i ∉ S}) → (j : {j : V // j ∉ S}) →
      Fin (N.bw i.1 j.1) → F) := fun ω t i j ↦ X t i.1 j.1 ω
  have hZ : AEMeasurable Z μ := (measurable_of_finite Z).aemeasurable
  have hW_nes : AEMeasurable W_nes μ := (measurable_of_finite W_nes).aemeasurable
  have hY_Sc : AEMeasurable Y_Sc μ := (measurable_of_finite Y_Sc).aemeasurable
  have hX_all_Sc : AEMeasurable X_all_Sc μ := (measurable_of_finite X_all_Sc).aemeasurable
  have hX_S_Sc : AEMeasurable X_S_Sc μ := (measurable_of_finite X_S_Sc).aemeasurable
  have hX_Sc_Sc : AEMeasurable X_Sc_Sc μ := (measurable_of_finite X_Sc_Sc).aemeasurable
  obtain ⟨he1, he3_cond⟩ := sum_entropy_and_cond_eq_of_cut μ L s W hW_ent hW_indep
  have hdec_cut : InformationTheory.condEntropyRVReal Z (fun ω ↦ (Y_Sc ω, W_nes ω)) μ = 0 := by
    let projDec :
        (Fin n → (j : {j : V // j ∉ S}) → ∀ i : V, Fin (N.bw i j.1) → F) ×
          ((k : {k : V // k ≠ s}) → (Fin L → F)) →
        (Fin L → F) × (Fin n → ∀ k : V, Fin (N.bw k j₀) → F) :=
      fun p ↦ (p.2 ⟨j₀, hj₀_ne⟩, fun t k ↦ p.1 t ⟨j₀, hj₀⟩ k)
    have hle := InformationTheory.condEntropyRVReal_le_comp_right
      hZ (hY_Sc.prodMk hW_nes) (h := projDec) (measurable_of_finite projDec)
    have hproj_eq :
        (projDec ∘ fun ω ↦ (Y_Sc ω, W_nes ω)) =
        fun ω ↦ (W j₀ ω, fun (t : Fin n) (k : V) ↦ X t k j₀ ω) := rfl
    rw [hproj_eq, hdec j₀] at hle
    exact le_antisymm hle (InformationTheory.condEntropyRVReal_nonneg _ _ _)
  have he2 :
      InformationTheory.shannonEntropyRVReal Z μ =
      (InformationTheory.mutualInfoRV Z (fun ω ↦ (Y_Sc ω, W_nes ω)) μ).toReal := by
    rw [InformationTheory.toReal_mutualInfoRV_eq_sub_condEntropyRVReal hZ (hY_Sc.prodMk hW_nes),
      hdec_cut, sub_zero]
  have he3 :
      (InformationTheory.mutualInfoRV Z (fun ω ↦ (Y_Sc ω, W_nes ω)) μ).toReal =
      InformationTheory.condMutualInfoRVReal Z Y_Sc W_nes μ := by
    rw [← he2, InformationTheory.condMutualInfoRVReal_eq_cond_sub hZ hY_Sc hW_nes,
      he3_cond, hdec_cut, sub_zero]
  let eRx :
      (Fin n → (j : {j : V // j ∉ S}) → ∀ i : V, Fin (N.bw i j.1) → F) ≃ᵐ
      (Fin n → (i : V) → (j : {j : V // j ∉ S}) → Fin (N.bw i j.1) → F) :=
    ⟨{ toFun := fun y t i j ↦ y t j i
       invFun := fun x t j i ↦ x t i j
       left_inv := fun _ ↦ rfl
       right_inv := fun _ ↦ rfl }, measurable_of_finite _, measurable_of_finite _⟩
  have he4 :
      InformationTheory.condMutualInfoRVReal Z Y_Sc W_nes μ =
      InformationTheory.condMutualInfoRVReal Z X_all_Sc W_nes μ := by
    change _ = InformationTheory.condMutualInfoRVReal Z (eRx ∘ Y_Sc) W_nes μ
    exact (condMutualInfoRVReal_comp_equiv_right eRx hZ hY_Sc hW_nes).symm
  let eSplit :
      (Fin n → (i : V) → (j : {j : V // j ∉ S}) → Fin (N.bw i j.1) → F) ≃ᵐ
      (Fin n → (i : {i : V // i ∈ S}) → (j : {j : V // j ∉ S}) → Fin (N.bw i.1 j.1) → F) ×
        (Fin n → (i : {i : V // i ∉ S}) → (j : {j : V // j ∉ S}) → Fin (N.bw i.1 j.1) → F) :=
    ⟨{ toFun := fun x ↦ (fun t i j ↦ x t i.1 j, fun t i j ↦ x t i.1 j)
       invFun := fun p t i j ↦ if hi : i ∈ S then p.1 t ⟨i, hi⟩ j else p.2 t ⟨i, hi⟩ j
       left_inv := fun x ↦ funext fun t ↦ funext fun i ↦ funext fun j ↦ by
         dsimp only; split_ifs <;> rfl
       right_inv := fun p ↦ Prod.ext
         (funext fun t ↦ funext fun ⟨i, hi⟩ ↦ funext fun j ↦ dite_eq_left hi)
         (funext fun t ↦ funext fun ⟨i, hi⟩ ↦ funext fun j ↦ dite_eq_right hi) },
      measurable_of_finite _, measurable_of_finite _⟩
  have hdet_cut :
      InformationTheory.condEntropyRVReal X_Sc_Sc (fun ω ↦ (X_S_Sc ω, W_nes ω)) μ = 0 :=
    condEntropyRVReal_superDest_tx_eq_zero N μ L n S s hs W X hdet
  have he5 :
      InformationTheory.condMutualInfoRVReal Z X_all_Sc W_nes μ =
      InformationTheory.condMutualInfoRVReal Z X_S_Sc W_nes μ := by
    have hsp := condMutualInfoRVReal_comp_equiv_right eSplit hZ hX_all_Sc hW_nes
    change InformationTheory.condMutualInfoRVReal Z (fun ω ↦ (X_S_Sc ω, X_Sc_Sc ω)) W_nes μ = _
      at hsp
    rw [← hsp]
    exact condMutualInfoRVReal_prod_elim_right hZ hX_S_Sc hX_Sc_Sc hW_nes hdet_cut
  have he6 :
      InformationTheory.condMutualInfoRVReal Z X_S_Sc W_nes μ ≤
      InformationTheory.shannonEntropyRVReal X_S_Sc μ :=
    condMutualInfoRVReal_le_shannonEntropyRVReal hZ hX_S_Sc hW_nes
  have he7 :
      InformationTheory.shannonEntropyRVReal X_S_Sc μ ≤
      (n : ℝ) * (cutCapacity N S : ℝ) * Real.log (Fintype.card F) := by
    have hsub1 :
        InformationTheory.shannonEntropyRVReal X_S_Sc μ ≤
        ∑ t : Fin n, InformationTheory.shannonEntropyRVReal
          (fun ω (i : {i : V // i ∈ S}) (j : {j : V // j ∉ S}) ↦ X t i.1 j.1 ω) μ :=
      shannonEntropyRVReal_pi_le_sum fun _ ↦ (measurable_of_finite _).aemeasurable
    have hterm :
        ∀ t : Fin n,
          InformationTheory.shannonEntropyRVReal
            (fun ω (i : {i : V // i ∈ S}) (j : {j : V // j ∉ S}) ↦ X t i.1 j.1 ω) μ ≤
          (cutCapacity N S : ℝ) * Real.log (Fintype.card F) := by
      intro t
      have hsub2 :
          InformationTheory.shannonEntropyRVReal
            (fun ω (i : {i : V // i ∈ S}) (j : {j : V // j ∉ S}) ↦ X t i.1 j.1 ω) μ ≤
          ∑ i : {i : V // i ∈ S}, InformationTheory.shannonEntropyRVReal
            (fun ω (j : {j : V // j ∉ S}) ↦ X t i.1 j.1 ω) μ :=
        shannonEntropyRVReal_pi_le_sum fun _ ↦ (measurable_of_finite _).aemeasurable
      have hsub3 :
          ∀ i : {i : V // i ∈ S},
            InformationTheory.shannonEntropyRVReal
              (fun ω (j : {j : V // j ∉ S}) ↦ X t i.1 j.1 ω) μ ≤
            ∑ j : {j : V // j ∉ S}, (N.bw i.1 j.1 : ℝ) * Real.log (Fintype.card F) := by
        intro i
        refine (shannonEntropyRVReal_pi_le_sum fun _ ↦
          (measurable_of_finite _).aemeasurable).trans ?_
        exact Finset.sum_le_sum fun j _ ↦ shannonEntropyRVReal_finFun_le (N.bw i.1 j.1) _
      refine hsub2.trans ((Finset.sum_le_sum fun i _ ↦ hsub3 i).trans_eq ?_)
      simp_rw [← Finset.sum_mul]
      congr 1
      have hinner :
          (∑ i : {i : V // i ∈ S}, ∑ j : {j : V // j ∉ S}, (N.bw i.1 j.1 : ℝ)) =
          ∑ i : {i : V // i ∈ S}, ∑ j ∈ Finset.univ \ S, (N.bw i.1 j : ℝ) :=
        Finset.sum_congr rfl fun i _ ↦ sum_not_mem_eq_sum_sdiff S (fun j ↦ (N.bw i.1 j : ℝ))
      rw [hinner, sum_mem_eq_sum S (fun i ↦ ∑ j ∈ Finset.univ \ S, (N.bw i j : ℝ)),
        cutCapacity_def, Nat.cast_sum]
      exact Finset.sum_congr rfl fun i _ ↦ (Nat.cast_sum _ _).symm
    refine hsub1.trans ((Finset.sum_le_sum fun _ _ ↦ hterm _).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  have hmul_le :
      (L : ℝ) * Real.log (Fintype.card F) ≤
      (n : ℝ) * (cutCapacity N S : ℝ) * Real.log (Fintype.card F) := by
    linarith [he1, he2, he3, he4, he5, he6, he7]
  have hlog_pos : 0 < Real.log (Fintype.card F) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < Fintype.card F))
  have hL_le : (L : ℝ) ≤ (cutCapacity N S : ℝ) * (n : ℝ) := by
    have h1 := le_of_mul_le_mul_right hmul_le hlog_pos
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  exact (div_le_iff₀ hn_pos).mpr hL_le

/-- **Information-theoretic cut-set upper bound** on the computation rate $L / n \le \overline{R}$
for any finite probability space satisfying the input entropy, causality, and decoding laws. -/
theorem entropic_cutSet_bound {V : Type*} [Fintype V] [DecidableEq V]
    (N : Network V) (hK : 2 ≤ Fintype.card V)
    {F : Type*} [AddCommGroup F] [Fintype F]
    [MeasurableSpace F] [MeasurableSingletonClass F] (hF : 2 ≤ Fintype.card F)
    {Ω : Type*} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {L n : ℕ} (hn : 0 < n)
    (W : V → Ω → (Fin L → F))
    (X : Fin n → ∀ i j : V, Ω → (Fin (N.bw i j) → F))
    (hW_ent : ∀ k : V, InformationTheory.shannonEntropyRVReal (W k) μ =
      (L : ℝ) * Real.log (Fintype.card F))
    (hW_indep : InformationTheory.shannonEntropyRVReal (fun ω k ↦ W k ω) μ =
      ∑ k : V, InformationTheory.shannonEntropyRVReal (W k) μ)
    (hdet : ∀ (t : Fin n) (i : V),
      InformationTheory.condEntropyRVReal (fun ω j ↦ X t i j ω)
        (fun ω ↦ (W i ω,
          fun (r : Fin t.val) (m : V) ↦ X ⟨r.val, r.isLt.trans t.isLt⟩ m i ω)) μ = 0)
    (hdec : ∀ i : V,
      InformationTheory.condEntropyRVReal (fun ω ℓ ↦ ∑ k : V, W k ω ℓ)
        (fun ω ↦ (W i ω, fun (t : Fin n) (k : V) ↦ X t k i ω)) μ = 0) :
    (L : ℝ) / (n : ℝ) ≤ cutSetBound N hK := by
  rw [le_cutSetBound_iff]
  intro S hne hnu
  exact entropic_cutCapacity_bound N hF μ hn S hne hnu W X hW_ent hW_indep hdet hdec

end EntropicCutSet

/-! ### 3. Operational Cut-Set Theorem for All-Reduce Protocols -/

section OperationalCutSet

private lemma uniform_coord_entropy {V F : Type*} [Fintype V]
    (hK : 2 ≤ Fintype.card V)
    [Fintype F] [Nonempty F] [MeasurableSpace F] [MeasurableSingletonClass F] (L : ℕ)
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (e : Ω ≃ (V → (Fin L → F))) (k : V) :
    InformationTheory.shannonEntropyRVReal (fun ω : Ω ↦ e ω k)
      (PMF.uniformFintype Ω).toMeasure = (L : ℝ) * Real.log (Fintype.card F) := by
  classical
  let μ : Measure Ω := (PMF.uniformFintype Ω).toMeasure
  let A := Fin L → F
  let eval : Ω → A := fun ω ↦ e ω k
  have heval_meas : Measurable eval := measurable_of_finite eval
  have hcard_Ω : Fintype.card Ω = Fintype.card A ^ Fintype.card V := by
    rw [Fintype.card_congr e, Fintype.card_fun]
  have hcard_A : Fintype.card A = Fintype.card F ^ L := by
    rw [Fintype.card_fun, Fintype.card_fin]
  have hmap_unif : ∀ w : A, (μ.map eval) {w} = (Fintype.card A : ℝ≥0∞)⁻¹ := by
    intro w
    rw [Measure.map_apply heval_meas (measurableSet_singleton w),
      (PMF.uniformFintype Ω).toMeasure_apply (heval_meas (measurableSet_singleton w)),
      tsum_fintype]
    have hsum :
        (∑ ω : Ω, (eval ⁻¹' {w}).indicator (PMF.uniformFintype Ω) ω) =
        ((Finset.univ.filter (fun ω : Ω ↦ eval ω = w)).card : ℝ≥0∞) *
          (Fintype.card Ω : ℝ≥0∞)⁻¹ := by
      have hite :
          (∑ ω : Ω, (eval ⁻¹' {w}).indicator (PMF.uniformFintype Ω) ω) =
          ∑ ω : Ω, if eval ω = w then (Fintype.card Ω : ℝ≥0∞)⁻¹ else 0 := by
        refine Finset.sum_congr rfl fun ω _ ↦ ?_
        by_cases hω : eval ω = w
        · simp [Set.indicator_of_mem, hω, PMF.uniformFintype_apply]
        · simp [Set.indicator_of_notMem, hω]
      rw [hite, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hsum]
    have hfib_eq : {ω : Ω // eval ω = w} ≃ ({v : V // v ≠ k} → A) :=
      { toFun := fun ⟨ω, _⟩ v ↦ e ω v.1
        invFun := fun f ↦ ⟨e.symm fun v ↦ if hv : v = k then w else f ⟨v, hv⟩, by
          simp [eval]⟩
        left_inv := fun ⟨ω, hω⟩ ↦ Subtype.ext (e.injective (funext fun v ↦ by
          dsimp only
          rw [e.apply_symm_apply]
          split_ifs with hv
          · exact hv ▸ hω.symm
          · rfl))
        right_inv := fun f ↦ funext fun ⟨v, hv⟩ ↦ by simp [hv] }
    have hfilt_card :
        (Finset.univ.filter (fun ω : Ω ↦ eval ω = w)).card =
        Fintype.card A ^ (Fintype.card V - 1) := by
      rw [← Fintype.card_subtype, Fintype.card_congr hfib_eq, Fintype.card_fun,
        Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    rw [hfilt_card, hcard_Ω]
    have hV_sub : Fintype.card V = (Fintype.card V - 1) + 1 := by omega
    have hpow : Fintype.card A ^ Fintype.card V =
        Fintype.card A ^ (Fintype.card V - 1) * Fintype.card A := by
      conv_lhs => rw [hV_sub, pow_succ]
    rw [hpow, Nat.cast_mul, Nat.cast_pow]
    have ha_ne0 : (Fintype.card A : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have ha_top : (Fintype.card A : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    have hm_ne0 : (Fintype.card A : ℝ≥0∞) ^ (Fintype.card V - 1) ≠ 0 :=
      pow_ne_zero (Fintype.card V - 1) ha_ne0
    have hm_top : (Fintype.card A : ℝ≥0∞) ^ (Fintype.card V - 1) ≠ ⊤ :=
      ENNReal.pow_ne_top ha_top
    rw [ENNReal.mul_inv (Or.inl hm_ne0) (Or.inl hm_top), ← mul_assoc,
      ENNReal.mul_inv_cancel hm_ne0 hm_top, one_mul]
  rw [InformationTheory.shannonEntropyRVReal_def,
    (InformationTheory.shannonEntropyReal_eq_log_card_iff (μ.map eval)).mpr hmap_unif,
    hcard_A, Nat.cast_pow, Real.log_pow]

/-- **Operational cut-set upper bound** for any causal zero-error All-Reduce protocol:
every achievable rate $L / n$ satisfies $L / n \le \overline{R}$. -/
theorem protocol_cutSet_bound {V : Type*} [Fintype V] [DecidableEq V]
    {N : Network V} (hK : 2 ≤ Fintype.card V)
    {F : Type*} [Field F] [Finite F] {L n : ℕ} (hn : 0 < n)
    (P : AllReduceProtocol N F L n) :
    (L : ℝ) / (n : ℝ) ≤ cutSetBound N hK := by
  let _ : Fintype F := Fintype.ofFinite F
  let _ : MeasurableSpace F := ⊤
  have _ : MeasurableSingletonClass F := ⟨fun _ ↦ trivial⟩
  let Ω := V → (Fin L → F)
  let μ : Measure Ω := (PMF.uniformFintype Ω).toMeasure
  have hF : 2 ≤ Fintype.card F := Fintype.one_lt_card
  let W : V → Ω → (Fin L → F) := fun k ω ↦ ω k
  let X : Fin n → ∀ i j : V, Ω → (Fin (N.bw i j) → F) :=
    fun t i j ω ↦ tx N P.encode ω t.val t.isLt i j
  have hW_ent : ∀ k : V, InformationTheory.shannonEntropyRVReal (W k) μ =
      (L : ℝ) * Real.log (Fintype.card F) :=
    fun k ↦ uniform_coord_entropy hK L (Equiv.refl Ω) k
  have hW_indep : InformationTheory.shannonEntropyRVReal (fun ω k ↦ W k ω) μ =
      ∑ k : V, InformationTheory.shannonEntropyRVReal (W k) μ := by
    rw [show (fun ω k ↦ W k ω) = (id : Ω → Ω) from rfl,
      InformationTheory.shannonEntropyRVReal_def, Measure.map_id,
      InformationTheory.shannonEntropyReal_toMeasure,
      (InformationTheory.pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype Ω)).mpr rfl]
    have hcard : Fintype.card Ω = (Fintype.card F ^ L) ^ Fintype.card V := by
      simp [Ω]
    rw [hcard, Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow]
    simp_rw [hW_ent, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hdet : ∀ (t : Fin n) (i : V),
      InformationTheory.condEntropyRVReal (fun ω j ↦ X t i j ω)
        (fun ω ↦ (W i ω,
          fun (r : Fin t.val) (m : V) ↦ X ⟨r.val, r.isLt.trans t.isLt⟩ m i ω)) μ = 0 := by
    intro t i
    have hfn :
        (fun ω j ↦ X t i j ω) =
        (Function.uncurry (P.encode t i)) ∘
          (fun ω ↦ (W i ω,
            fun (r : Fin t.val) (m : V) ↦ X ⟨r.val, r.isLt.trans t.isLt⟩ m i ω)) := by
      funext ω j
      exact tx_eq N P.encode ω t.val t.isLt i j
    rw [hfn]
    exact InformationTheory.condEntropyRVReal_comp_self (measurable_of_finite _)
      (measurable_of_finite _).aemeasurable
  have hdec : ∀ i : V,
      InformationTheory.condEntropyRVReal (fun ω ℓ ↦ ∑ k : V, W k ω ℓ)
        (fun ω ↦ (W i ω, fun (t : Fin n) (k : V) ↦ X t k i ω)) μ = 0 := by
    intro i
    have hfn :
        (fun ω ℓ ↦ ∑ k : V, W k ω ℓ) =
        (Function.uncurry (P.decode i)) ∘
          (fun ω ↦ (W i ω, fun (t : Fin n) (k : V) ↦ X t k i ω)) := by
      funext ω ℓ
      exact congrFun (P.correct ω i).symm ℓ
    rw [hfn]
    exact InformationTheory.condEntropyRVReal_comp_self (measurable_of_finite _)
      (measurable_of_finite _).aemeasurable
  exact entropic_cutSet_bound N hK hF μ hn W X hW_ent hW_indep hdet hdec

/-- The set of achievable All-Reduce computation rates is bounded above by the cut-set bound
whenever the network has at least two nodes. -/
theorem bddAbove_achievableRates {V : Type*} [Fintype V] (N : Network V)
    (hK : 2 ≤ Fintype.card V) (F : Type*) [Field F] [Finite F] :
    BddAbove (achievableRates N F) := by
  classical
  refine ⟨cutSetBound N hK, fun r ⟨L, n, hn, ⟨P⟩, hr⟩ ↦ ?_⟩
  rw [hr]
  exact protocol_cutSet_bound hK hn P

/-- **Cut-Set Upper Bound**: for any communication network `N` on at least two nodes and any finite
field `F`, the maximum All-Reduce computation rate satisfies `maxComputationRate N F ≤
cutSetBound N hK`. -/
theorem maxComputationRate_le_cutSetBound {V : Type*} [Fintype V] [DecidableEq V]
    (N : Network V) (hK : 2 ≤ Fintype.card V) (F : Type*) [Field F] [Finite F] :
    maxComputationRate N F ≤ cutSetBound N hK := by
  rw [maxComputationRate_def]
  refine csSup_le (achievableRates_nonempty N F) fun r ⟨L, n, hn, ⟨P⟩, hr⟩ ↦ ?_
  rw [hr]
  exact protocol_cutSet_bound hK hn P

end OperationalCutSet

end Papers.arxiv_2602_22482

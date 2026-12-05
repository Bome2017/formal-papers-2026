module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simone Costa, "Anticoncentration of Random
   Sums in $\mathbb{Z}_p$", arXiv:2602.16595 (v1), https://arxiv.org/abs/2602.16595. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2602_16595.Defs
public import Papers.arxiv_2602_16595.GeneralThreeSum

import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Iterated Anticoncentration Bounds and Power-Law Decay in `ZMod p`

This module formalizes the iterated block-sum induction, arbitrary-`ℓ` anticoncentration bounds,
power-law exponent `nuExponent`, and concrete non-uniform intended-domain witness from Section 3
and Subsection 3.1 ("Conclusive Remarks") of Simone Costa, *Anticoncentration of Random Sums in
$\mathbb{Z}_p$* (`arXiv:2602.16595v1`), proved completely under standard Lean axioms:

1. **Monotone summand-count extension and block-of-three independence**:
   - Convolution monotonicity (`sSup_measureReal_sum_le_of_le_len`): if the sum of the first `m`
     summands of a mutually independent family `Y : Fin ℓ → Ω → ZMod k` (`m ≤ ℓ`) has point
     masses bounded above by `M`, then the full `ℓ`-fold sum also has point masses bounded above
     by `M`.
   - Block-of-three grouping: partitioning `3 ^ (k + 1)` i.i.d. `ZMod p`-valued random variables
     into `3` contiguous blocks of length `3 ^ k` produces `3` mutually independent, identically
     distributed block sums whose sum equals the full `3 ^ (k + 1)`-fold sum.
2. **Arbitrary-`ℓ` and small-`ℓ` anticoncentration bounds (`Theorem 3.5` and `Remark 3.6`)**:
   - Power-of-three induction and monotone extension (`anticoncentration_pow_three`) yielding
     `c3Const ^ k * lam` decay for `ℓ ≥ 3 ^ k`, explicit and eventual `ε * lam` bounds for
     `lam ≤ 9 / 10` (`thm_general_ell_explicit`, `thm_general_ell`) and for arbitrary `lam < 1`
     (`rem_general_ell_lt_one_explicit`, `rem_general_ell_lt_one`), and small-`ℓ` regimes
     `3 ≤ ℓ < 9` (`anticoncentration_three_to_eight`) and `9 ≤ ℓ < 27`
     (`anticoncentration_nine_to_twentySix`).
3. **Explicit power-law exponent `nuExponent` and concrete non-uniform witness in `ZMod 11`**:
   - Power-law exponent `nuExponent = -Real.logb 3 c3Const` with positivity (`nuExponent_pos`),
     lower bound `1.19 * 10 ^ (-12) < nuExponent` (`nuExponent_gt`), and power-law bounds
     `thm_general_ell_power_law` and `thm_general_ell_power_law_sharp`.
   - Concrete i.i.d. non-uniform distribution on `{0, 1, 2, 3} ⊆ ZMod 11` with weights
     `(2 / 5, 1 / 5, 1 / 5, 1 / 5)` (`nonuniformZMod11_properties`,
     `exists_nonuniform_zmod_anticoncentration_witness`) simultaneously verifying all hypotheses
     of `thm_general_three`, `anticoncentration_three_to_eight`,
     `anticoncentration_nine_to_twentySix`, `thm_general_ell_power_law`, and
     `thm_general_ell_power_law_sharp`.

## Main declarations

* `Papers.arxiv_2602_16595.sSup_measureReal_sum_le_of_le_len`
* `Papers.arxiv_2602_16595.anticoncentration_pow_three`,
  `Papers.arxiv_2602_16595.thm_general_ell_explicit`,
  `Papers.arxiv_2602_16595.thm_general_ell`,
  `Papers.arxiv_2602_16595.rem_general_ell_lt_one_explicit`,
  `Papers.arxiv_2602_16595.rem_general_ell_lt_one`
* `Papers.arxiv_2602_16595.anticoncentration_three_to_eight`,
  `Papers.arxiv_2602_16595.anticoncentration_nine_to_twentySix`
* `Papers.arxiv_2602_16595.nuExponent`,
  `Papers.arxiv_2602_16595.nuExponent_def`,
  `Papers.arxiv_2602_16595.nuExponent_pos`,
  `Papers.arxiv_2602_16595.nuExponent_gt`,
  `Papers.arxiv_2602_16595.thm_general_ell_power_law`,
  `Papers.arxiv_2602_16595.thm_general_ell_power_law_sharp`
* `Papers.arxiv_2602_16595.nonuniformZMod11Val`,
  `Papers.arxiv_2602_16595.nonuniformZMod11Measure`,
  `Papers.arxiv_2602_16595.nonuniformZMod11Var`,
  `Papers.arxiv_2602_16595.nonuniformZMod11_properties`,
  `Papers.arxiv_2602_16595.exists_nonuniform_zmod_anticoncentration_witness`

## Source correspondence

* `Anticoncentration.tex`, lines 505–530: `sSup_measureReal_sum_le_of_le_len`,
  `anticoncentration_pow_three`, `thm_general_ell_explicit`, `thm_general_ell`.
* `Anticoncentration.tex`, lines 531–538:
  `rem_general_ell_lt_one_explicit`, `rem_general_ell_lt_one`.
* `Anticoncentration.tex`, lines 120–123 and 540–553 (small-`ℓ`
  bounds, `\nu = -\log_3 C_3`, `\nu > 1.19 \cdot 10^{-12}`, and power-law restatement):
  `anticoncentration_three_to_eight`, `anticoncentration_nine_to_twentySix`, `nuExponent`,
  `nuExponent_def`, `nuExponent_pos`, `nuExponent_gt`, `thm_general_ell_power_law`,
  `thm_general_ell_power_law_sharp`.

## Formalization Notes

None in this module (note: inside the proof of `\label{Generalell}`, line 513 writes `\mathbb{Z}`
in `\eqref{induction}` as a minor typographical slip for `\mathbb{Z}_p`).
-/

public section

namespace Papers.arxiv_2602_16595

open MeasureTheory ProbabilityTheory Finset

universe u

/-! ### 1. Point-Mass Positivity, Monotone Convolution Extension, and Block-of-Three Grouping -/

private lemma measureReal_le_one_prob {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (s : Set Ω) : P.real s ≤ 1 :=
  (measureReal_mono (Set.subset_univ s)).trans_eq probReal_univ

private lemma sum_measureReal_singleton_eq_one {Ω G : Type*} [MeasurableSpace Ω]
    [MeasurableSpace G] [DiscreteMeasurableSpace G] [Fintype G]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → G} (hX : AEMeasurable X P) :
    ∑ x : G, P.real {ω | X ω = x} = 1 := by
  let X' : Ω → G := hX.mk X
  have hX'_meas : Measurable X' := hX.measurable_mk
  have hX'_ae : X =ᵐ[P] X' := hX.ae_eq_mk
  have huniv_ae : (Set.univ : Set Ω) =ᵐ[P] ⋃ x ∈ (Finset.univ : Finset G), X' ⁻¹' {x} := by
    filter_upwards [] with ω
    simp
  have hdisj : ((Finset.univ : Finset G) : Set G).PairwiseDisjoint
      fun x ↦ (X' ⁻¹' {x} : Set Ω) := by
    intro x₁ _ x₂ _ hne
    exact Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne (h₁.symm.trans h₂)
  have h1 : (1 : ℝ) = P.real Set.univ := probReal_univ.symm
  rw [h1, Measure.real, measure_congr huniv_ae,
    measure_biUnion_finset hdisj fun x _ ↦ hX'_meas (measurableSet_singleton x),
    ENNReal.toReal_sum fun _ _ ↦ measure_ne_top P _]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [Measure.real]
  exact congrArg ENNReal.toReal
    (measure_congr (hX'_ae.mono fun ω hω ↦ by simp [hω]))

private lemma lam_pos_of_pointwise_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ} [Fact p.Prime]
    {X : Ω → ZMod p} (hX : AEMeasurable X P) {lam : ℝ}
    (hbound : ∀ x : ZMod p, P.real {ω | X ω = x} ≤ lam) : 0 < lam := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have h1 : (1 : ℝ) ≤ (p : ℝ) * lam := by
    calc
      (1 : ℝ) = ∑ x : ZMod p, P.real {ω | X ω = x} := (sum_measureReal_singleton_eq_one hX).symm
      _ ≤ ∑ _x : ZMod p, lam := Finset.sum_le_sum fun x _ ↦ hbound x
      _ = (p : ℝ) * lam := by simp [ZMod.card]
  exact pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one h1) hp_pos.le

/-- **Monotone convolution extension for independent sums in `ZMod k`**: if `m ≤ ℓ`
(`[NeZero k]`), `Y : Fin ℓ → Ω → ZMod k` are mutually independent `P`-a.e. measurable random
variables on a probability space `(Ω, P)`, and the `m`-fold prefix sum has maximum point mass at
most `M`, then the full `ℓ`-fold sum also has maximum point mass at most `M`. -/
theorem sSup_measureReal_sum_le_of_le_len {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k : ℕ} [NeZero k]
    {m ℓ : ℕ} (hmℓ : m ≤ ℓ) {Y : Fin ℓ → Ω → ZMod k}
    (hind : iIndepFun Y P) (hY : ∀ i : Fin ℓ, AEMeasurable (Y i) P) {M : ℝ}
    (hM : sSup (Set.range fun x : ZMod k ↦
      P.real {ω | ∑ j : Fin m, Y ⟨j.1, lt_of_lt_of_le j.2 hmℓ⟩ ω = x}) ≤ M) :
    sSup (Set.range fun x : ZMod k ↦ P.real {ω | ∑ i : Fin ℓ, Y i ω = x}) ≤ M := by
  let S : Finset (Fin ℓ) := Finset.univ.filter fun i : Fin ℓ ↦ i.1 < m
  let T : Finset (Fin ℓ) := Finset.univ.filter fun i : Fin ℓ ↦ m ≤ i.1
  have hST : Disjoint S T := Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ by omega
  have hST_union : S ∪ T = Finset.univ := by
    ext i
    simp only [S, T, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact lt_or_ge i.1 m
  have hind_tuple := hind.indepFun_finset₀ S T hST hY
  have hmeas_sumS : Measurable (fun f : S → ZMod k ↦ ∑ i : S, f i) :=
    Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i
  have hmeas_sumT : Measurable (fun g : T → ZMod k ↦ ∑ i : T, g i) :=
    Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i
  let U : Ω → ZMod k := fun ω ↦ ∑ i ∈ S, Y i ω
  let V : Ω → ZMod k := fun ω ↦ ∑ i ∈ T, Y i ω
  have hU_eq : U = (fun f : S → ZMod k ↦ ∑ i : S, f i) ∘ (fun ω (i : S) ↦ Y i ω) := by
    ext ω
    exact (Finset.sum_coe_sort S (fun i ↦ Y i ω)).symm
  have hV_eq : V = (fun g : T → ZMod k ↦ ∑ i : T, g i) ∘ (fun ω (i : T) ↦ Y i ω) := by
    ext ω
    exact (Finset.sum_coe_sort T (fun i ↦ Y i ω)).symm
  have hind_UV : IndepFun U V P := by
    rw [hU_eq, hV_eq]
    exact hind_tuple.comp hmeas_sumS hmeas_sumT
  have hU_meas : AEMeasurable U P := by
    rw [hU_eq]
    exact hmeas_sumS.comp_aemeasurable (AEMeasurable.of_eval fun i : S ↦ hY i)
  have hV_meas : AEMeasurable V P := by
    rw [hV_eq]
    exact hmeas_sumT.comp_aemeasurable (AEMeasurable.of_eval fun i : T ↦ hY i)
  have hU_prefix : ∀ ω : Ω, U ω = ∑ j : Fin m, Y ⟨j.1, lt_of_lt_of_le j.2 hmℓ⟩ ω := by
    intro ω
    symm
    refine Finset.sum_bij (fun (j : Fin m) _ ↦ (⟨j.1, lt_of_lt_of_le j.2 hmℓ⟩ : Fin ℓ))
      ?_ ?_ ?_ ?_
    · intro j _
      simp [S, j.2]
    · intro j₁ _ j₂ _ h
      exact Fin.ext (Fin.mk.inj h)
    · intro i hi
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨⟨i.1, hi⟩, Finset.mem_univ _, rfl⟩
    · intro _ _
      rfl
  have hbdd_pref : BddAbove (Set.range fun x : ZMod k ↦
      P.real {ω | ∑ j : Fin m, Y ⟨j.1, lt_of_lt_of_le j.2 hmℓ⟩ ω = x}) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact measureReal_le_one_prob P _
  have hU_le : ∀ z : ZMod k, P.real {ω | U ω = z} ≤ M := by
    intro z
    have hset : {ω | U ω = z} = {ω | ∑ j : Fin m, Y ⟨j.1, lt_of_lt_of_le j.2 hmℓ⟩ ω = z} := by
      ext ω
      simp [hU_prefix ω]
    rw [hset]
    exact (le_csSup hbdd_pref ⟨z, rfl⟩).trans hM
  have hM_nonneg : 0 ≤ M := le_trans measureReal_nonneg (hU_le 0)
  have hsum_V : ∑ v : ZMod k, P.real {ω | V ω = v} = 1 := sum_measureReal_singleton_eq_one hV_meas
  refine csSup_le ⟨P.real {ω | ∑ i : Fin ℓ, Y i ω = 0}, 0, rfl⟩ ?_
  rintro _ ⟨x, rfl⟩
  dsimp only
  have hsplit : {ω | ∑ i : Fin ℓ, Y i ω = x} = {ω | U ω + V ω = x} := by
    ext ω
    simp only [Set.mem_ofPred_eq, U, V]
    rw [← Finset.sum_union hST, hST_union]
  rw [hsplit, measureReal_add_eq_sum_mul hU_meas hV_meas hind_UV x]
  calc
    ∑ v : ZMod k, P.real {ω | U ω = x - v} * P.real {ω | V ω = v}
      ≤ ∑ v : ZMod k, M * P.real {ω | V ω = v} :=
        Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_right (hU_le (x - v)) measureReal_nonneg
    _ = M * ∑ v : ZMod k, P.real {ω | V ω = v} := (Finset.mul_sum _ _ _).symm
    _ = M := by rw [hsum_V, mul_one]

private def blockIdx {k : ℕ} (r : Fin 3) (j : Fin (3 ^ k)) : Fin (3 ^ (k + 1)) :=
  Fin.cast (by ring) (finProdFinEquiv (r, j))

private lemma blockIdx_injective {k : ℕ} :
    Function.Injective (fun q : Fin 3 × Fin (3 ^ k) ↦ blockIdx q.1 q.2) := by
  intro q₁ q₂ h
  exact finProdFinEquiv.injective ((Fin.cast_injective _) h)

private def blockIdxEquiv (k : ℕ) : Fin 3 × Fin (3 ^ k) ≃ Fin (3 ^ (k + 1)) :=
  finProdFinEquiv.trans (Fin.castOrderIso (by ring)).toEquiv

private lemma blockIdxEquiv_apply {k : ℕ} (r : Fin 3) (j : Fin (3 ^ k)) :
    blockIdxEquiv k (r, j) = blockIdx r j :=
  rfl

private def blockSum {Ω G : Type*} [AddCommMonoid G] {k : ℕ}
    (Y : Fin (3 ^ (k + 1)) → Ω → G) (r : Fin 3) (ω : Ω) : G :=
  ∑ j : Fin (3 ^ k), Y (blockIdx r j) ω

private lemma sum_blockSum_eq {Ω G : Type*} [AddCommMonoid G] {k : ℕ}
    (Y : Fin (3 ^ (k + 1)) → Ω → G) (ω : Ω) :
    ∑ r : Fin 3, blockSum Y r ω = ∑ i : Fin (3 ^ (k + 1)), Y i ω := by
  dsimp only [blockSum, ← blockIdxEquiv_apply]
  rw [← Fintype.sum_prod_type']
  exact Equiv.sum_comp (blockIdxEquiv k) (fun i ↦ Y i ω)

private lemma iIndepFun_and_identDistrib_blockSum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ} [Fact p.Prime] {k : ℕ}
    {Y : Fin (3 ^ (k + 1)) → Ω → ZMod p} (hind : iIndepFun Y P)
    (hident : ∀ i : Fin (3 ^ (k + 1)), IdentDistrib (Y i) (Y ⟨0, by positivity⟩) P P) :
    iIndepFun (blockSum Y) P ∧
      ∀ r : Fin 3, IdentDistrib (blockSum Y r) (blockSum Y 0) P P := by
  let i₀ : Fin (3 ^ (k + 1)) := ⟨0, by positivity⟩
  have hY : ∀ i, AEMeasurable (Y i) P := fun i ↦ (hident i).aemeasurable_fst
  let ν : Measure (ZMod p) := P.map (Y i₀)
  have _ : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.map_apply_of_aemeasurable (hY i₀) MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have hmapY : ∀ i, P.map (Y i) = ν := fun i ↦ (hident i).map_eq
  let T : Fin 3 → Ω → (Fin (3 ^ k) → ZMod p) := fun r ω j ↦ Y (blockIdx r j) ω
  have hT_meas : ∀ r : Fin 3, AEMeasurable (T r) P :=
    fun r ↦ AEMeasurable.of_eval fun j ↦ hY (blockIdx r j)
  have hmapT : ∀ r : Fin 3, P.map (T r) = Measure.pi (fun _ : Fin (3 ^ k) ↦ ν) := by
    intro r
    have hinj_r : Function.Injective (fun j : Fin (3 ^ k) ↦ blockIdx r j) :=
      fun j₁ j₂ h ↦ (Prod.mk.inj (blockIdx_injective h)).2
    have hind_r : iIndepFun (fun j : Fin (3 ^ k) ↦ Y (blockIdx r j)) P :=
      hind.precomp hinj_r
    rw [hind_r.map_fun_eq_pi_map (fun j ↦ hY (blockIdx r j))]
    congr 1
    funext j
    exact hmapY (blockIdx r j)
  have hsum_meas : Measurable (fun t : Fin (3 ^ k) → ZMod p ↦ ∑ j : Fin (3 ^ k), t j) :=
    Finset.measurable_sum Finset.univ fun j _ ↦ measurable_pi_apply j
  have hident_B : ∀ r : Fin 3, IdentDistrib (blockSum Y r) (blockSum Y 0) P P := by
    intro r
    have hident_T : IdentDistrib (T r) (T 0) P P :=
      ⟨hT_meas r, hT_meas 0, (hmapT r).trans (hmapT 0).symm⟩
    exact hident_T.comp hsum_meas
  have hind_T : iIndepFun T P := by
    rw [iIndepFun_iff_map_fun_eq_pi_map hT_meas]
    refine Measure.ext_of_singleton fun f ↦ ?_
    let Ψ : (Fin (3 ^ (k + 1)) → ZMod p) ≃ (Fin 3 → Fin (3 ^ k) → ZMod p) :=
      { toFun := fun g r j ↦ g (blockIdxEquiv k (r, j))
        invFun := fun h i ↦ h ((blockIdxEquiv k).symm i).1 ((blockIdxEquiv k).symm i).2
        left_inv := fun g ↦ funext fun i ↦ by simp
        right_inv := fun h ↦ funext fun r ↦ funext fun j ↦ by simp }
    have hΨ_meas : Measurable Ψ :=
      Measurable.of_eval fun r ↦ Measurable.of_eval fun j ↦
        measurable_pi_apply (blockIdxEquiv k (r, j))
    have hcomp : (fun ω (r : Fin 3) ↦ T r ω) = Ψ ∘ (fun ω i ↦ Y i ω) := rfl
    have hY_all_meas : AEMeasurable (fun ω i ↦ Y i ω) P :=
      AEMeasurable.of_eval hY
    have hpre : Ψ ⁻¹' ({f} : Set (Fin 3 → Fin (3 ^ k) → ZMod p)) = {Ψ.symm f} := by
      ext g
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact Ψ.eq_symm_apply.symm
    have hmap_all : P.map (fun ω i ↦ Y i ω) = Measure.pi (fun _ : Fin (3 ^ (k + 1)) ↦ ν) := by
      rw [hind.map_fun_eq_pi_map hY]
      congr 1
      funext i
      exact hmapY i
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hΨ_meas.aemeasurable hY_all_meas,
      Measure.map_apply hΨ_meas (measurableSet_singleton f), hpre, hmap_all,
      Measure.pi_singleton, Measure.pi_singleton]
    have hprod_rhs :
        ∏ r : Fin 3, P.map (T r) {f r} = ∏ q : Fin 3 × Fin (3 ^ k), ν {f q.1 q.2} := by
      calc
        ∏ r : Fin 3, P.map (T r) {f r}
          = ∏ r : Fin 3, ∏ j : Fin (3 ^ k), ν {f r j} := by
              refine Finset.prod_congr rfl fun r _ ↦ ?_
              rw [hmapT r, Measure.pi_singleton]
        _ = ∏ q : Fin 3 × Fin (3 ^ k), ν {f q.1 q.2} :=
              (Fintype.prod_prod_type fun q : Fin 3 × Fin (3 ^ k) ↦ ν {f q.1 q.2}).symm
    rw [hprod_rhs, ← Equiv.prod_comp (blockIdxEquiv k) (fun i ↦ ν {Ψ.symm f i})]
    refine Finset.prod_congr rfl fun q _ ↦ ?_
    simp [Ψ]
  exact ⟨hind_T.comp _ (fun _ ↦ hsum_meas), hident_B⟩

/-! ### 2. Parametric Induction Over Powers of Three and Consequences -/

private lemma sSup_singleton_sum_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ} [Fact p.Prime]
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {Y : Fin ℓ → Ω → ZMod p}
    (hind : iIndepFun Y P) (hY : ∀ i : Fin ℓ, AEMeasurable (Y i) P) {lam : ℝ}
    (hbound : ∀ x : ZMod p, P.real {ω | Y ⟨0, by omega⟩ ω = x} ≤ lam) :
    sSup (Set.range fun x : ZMod p ↦ P.real {ω | ∑ i : Fin ℓ, Y i ω = x}) ≤ lam := by
  refine sSup_measureReal_sum_le_of_le_len hℓ hind hY ?_
  refine csSup_le ⟨P.real {ω | ∑ j : Fin 1, Y ⟨j.1, lt_of_lt_of_le j.2 hℓ⟩ ω = 0}, 0, rfl⟩ ?_
  rintro _ ⟨x, rfl⟩
  simpa [Fin.sum_univ_one] using hbound x

private lemma anticoncentration_exact_pow_three_of_step {p : ℕ} [Fact p.Prime]
    {C lam₀ : ℝ} (hC_pos : 0 < C) (hC_lt : C < 1)
    (hstep : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
      {lam' : ℝ}, lam' ≤ lam₀ → 2 / lam' < (p : ℝ) →
      ∀ {Z : Fin 3 → Ω' → ZMod p}, iIndepFun Z P' →
        (∀ i : Fin 3, IdentDistrib (Z i) (Z 0) P' P') →
        (∀ x : ZMod p, P'.real {ω | Z 0 ω = x} ≤ lam') →
        sSup (Set.range fun x : ZMod p ↦ P'.real {ω | ∑ i : Fin 3, Z i ω = x}) ≤ C * lam') :
    ∀ {k : ℕ} (_hk : 1 ≤ k) {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {lam : ℝ},
      lam ≤ lam₀ → 2 / (C ^ (k - 1) * lam) < (p : ℝ) →
      ∀ {Y : Fin (3 ^ k) → Ω → ZMod p}, iIndepFun Y P →
        (∀ i : Fin (3 ^ k), IdentDistrib (Y i) (Y ⟨0, by positivity⟩) P P) →
        (∀ x : ZMod p, P.real {ω | Y ⟨0, by positivity⟩ ω = x} ≤ lam) →
        sSup (Set.range fun x : ZMod p ↦ P.real {ω | ∑ i : Fin (3 ^ k), Y i ω = x}) ≤
          C ^ k * lam := by
  intro k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero =>
    intro Ω _ P _ lam hlam hp Y hind hident hbound
    simp only [zero_add, Nat.sub_self, pow_zero, one_mul, pow_one] at hp ⊢
    exact hstep hlam hp hind hident hbound
  | succ m ih =>
    intro Ω _ P _ lam hlam hp Y hind hident hbound
    have hm1 : 1 ≤ m + 1 := by omega
    have hlam_pos : 0 < lam :=
      lam_pos_of_pointwise_le (hident ⟨0, by positivity⟩).aemeasurable_fst hbound
    have hpow_le : C ^ (m + 1) * lam ≤ C ^ (m + 1 - 1) * lam := by
      refine mul_le_mul_of_nonneg_right ?_ hlam_pos.le
      exact pow_le_pow_of_le_one hC_pos.le hC_lt.le (by omega)
    have hp_prev : 2 / (C ^ (m + 1 - 1) * lam) < (p : ℝ) := by
      have hpos1 : 0 < C ^ (m + 1) * lam := mul_pos (pow_pos hC_pos _) hlam_pos
      have hle_div : 2 / (C ^ (m + 1 - 1) * lam) ≤ 2 / (C ^ (m + 1) * lam) :=
        div_le_div_of_nonneg_left (by norm_num) hpos1 hpow_le
      have hp' : 2 / (C ^ (m + 1) * lam) < (p : ℝ) := by simpa using hp
      exact lt_of_le_of_lt hle_div hp'
    let Z0 : Fin (3 ^ (m + 1)) → Ω → ZMod p := fun j ↦ Y (blockIdx 0 j)
    have hinj0 : Function.Injective (fun j : Fin (3 ^ (m + 1)) ↦ blockIdx 0 j) :=
      fun j₁ j₂ h ↦ (Prod.mk.inj (blockIdx_injective h)).2
    have hind_Z0 : iIndepFun Z0 P := hind.precomp hinj0
    have hident_Z0 : ∀ j : Fin (3 ^ (m + 1)),
        IdentDistrib (Z0 j) (Z0 ⟨0, by positivity⟩) P P := fun j ↦
      (hident (blockIdx 0 j)).trans (hident (blockIdx 0 ⟨0, by positivity⟩)).symm
    have hbound_Z0 : ∀ x : ZMod p, P.real {ω | Z0 ⟨0, by positivity⟩ ω = x} ≤ lam := by
      intro x
      have heq : P.real {ω | Z0 ⟨0, by positivity⟩ ω = x} =
          P.real {ω | Y ⟨0, by positivity⟩ ω = x} := by
        have hid := hident (blockIdx 0 ⟨0, by positivity⟩)
        change P.real (Z0 ⟨0, by positivity⟩ ⁻¹' {x}) = P.real (Y ⟨0, by positivity⟩ ⁻¹' {x})
        rw [Measure.real, Measure.real,
          ← Measure.map_apply_of_aemeasurable hid.aemeasurable_fst (measurableSet_singleton x),
          ← Measure.map_apply_of_aemeasurable hid.aemeasurable_snd (measurableSet_singleton x),
          hid.map_eq]
      rw [heq]
      exact hbound x
    have hB0_sup := ih hm1 hlam hp_prev hind_Z0 hident_Z0 hbound_Z0
    have hbdd_B0 : BddAbove (Set.range fun x : ZMod p ↦ P.real {ω | blockSum Y 0 ω = x}) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨x, rfl⟩
      exact measureReal_le_one_prob P _
    have hB0_pt : ∀ x : ZMod p, P.real {ω | blockSum Y 0 ω = x} ≤ C ^ (m + 1) * lam :=
      fun x ↦ (le_csSup hbdd_B0 ⟨x, rfl⟩).trans hB0_sup
    obtain ⟨hind_B, hident_B⟩ := iIndepFun_and_identDistrib_blockSum hind hident
    have hlam'_le : C ^ (m + 1) * lam ≤ lam₀ := by
      calc
        C ^ (m + 1) * lam ≤ 1 * lam :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ hC_pos.le hC_lt.le) hlam_pos.le
        _ = lam := one_mul lam
        _ ≤ lam₀ := hlam
    have hp_curr : 2 / (C ^ (m + 1) * lam) < (p : ℝ) := by simpa using hp
    have hstep_B := hstep hlam'_le hp_curr hind_B hident_B hB0_pt
    have hfn_eq :
        (fun x : ZMod p ↦ P.real {ω | ∑ i : Fin (3 ^ (m + 1 + 1)), Y i ω = x}) =
          (fun x : ZMod p ↦ P.real {ω | ∑ r : Fin 3, blockSum Y r ω = x}) := by
      ext x
      congr 1
      ext ω
      simp [sum_blockSum_eq]
    rw [hfn_eq]
    calc
      sSup (Set.range fun x : ZMod p ↦ P.real {ω | ∑ r : Fin 3, blockSum Y r ω = x})
        ≤ C * (C ^ (m + 1) * lam) := hstep_B
      _ = C ^ (m + 1 + 1) * lam := by ring

private lemma anticoncentration_pow_three_of_step {Ω : Type u} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ} [Fact p.Prime]
    {C lam₀ : ℝ} (hC_pos : 0 < C) (hC_lt : C < 1)
    (hstep : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
      {lam' : ℝ}, lam' ≤ lam₀ → 2 / lam' < (p : ℝ) →
      ∀ {Z : Fin 3 → Ω' → ZMod p}, iIndepFun Z P' →
        (∀ i : Fin 3, IdentDistrib (Z i) (Z 0) P' P') →
        (∀ x : ZMod p, P'.real {ω | Z 0 ω = x} ≤ lam') →
        sSup (Set.range fun x : ZMod p ↦ P'.real {ω | ∑ i : Fin 3, Z i ω = x}) ≤ C * lam')
    {k : ℕ} (hk : 1 ≤ k) {lam : ℝ} (hlam : lam ≤ lam₀)
    (hp : 2 / (C ^ (k - 1) * lam) < (p : ℝ))
    {ℓ : ℕ} (hℓ : 3 ^ k ≤ ℓ) {Y : Fin ℓ → Ω → ZMod p}
    (hind : iIndepFun Y P)
    (hident : ∀ i : Fin ℓ,
      IdentDistrib (Y i) (Y ⟨0, lt_of_lt_of_le (by positivity) hℓ⟩) P P)
    (hbound : ∀ x : ZMod p,
      P.real {ω | Y ⟨0, lt_of_lt_of_le (by positivity) hℓ⟩ ω = x} ≤ lam) :
    sSup (Set.range fun x : ZMod p ↦ P.real {ω | ∑ i : Fin ℓ, Y i ω = x}) ≤ C ^ k * lam := by
  have hY : ∀ i : Fin ℓ, AEMeasurable (Y i) P := fun i ↦ (hident i).aemeasurable_fst
  let emb : Fin (3 ^ k) → Fin ℓ := fun j ↦ ⟨j.1, lt_of_lt_of_le j.2 hℓ⟩
  have hinj : Function.Injective emb := by
    intro j₁ j₂ h
    exact Fin.ext (by simpa [emb] using congrArg Fin.val h)
  have hind_pref : iIndepFun (fun j : Fin (3 ^ k) ↦ Y (emb j)) P := hind.precomp hinj
  have hident_pref : ∀ j : Fin (3 ^ k),
      IdentDistrib (Y (emb j)) (Y (emb ⟨0, by positivity⟩)) P P :=
    fun j ↦ hident (emb j)
  have hpref := anticoncentration_exact_pow_three_of_step hC_pos hC_lt hstep hk hlam hp
    hind_pref hident_pref hbound
  exact sSup_measureReal_sum_le_of_le_len hℓ hind hY hpref

private lemma thm_general_ell_explicit_of_step {Ω : Type u} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ} [Fact p.Prime]
    {C lam₀ : ℝ} (hC_pos : 0 < C) (hC_lt : C < 1)
    (hstep : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
      {lam' : ℝ}, lam' ≤ lam₀ → 2 / lam' < (p : ℝ) →
      ∀ {Z : Fin 3 → Ω' → ZMod p}, iIndepFun Z P' →
        (∀ i : Fin 3, IdentDistrib (Z i) (Z 0) P' P') →
        (∀ x : ZMod p, P'.real {ω | Z 0 ω = x} ≤ lam') →
        sSup (Set.range fun x : ZMod p ↦ P'.real {ω | ∑ i : Fin 3, Z i ω = x}) ≤ C * lam')
    {lam ε : ℝ} (hlam : lam ≤ lam₀) (hε : 0 < ε) (hp : 2 / (lam * ε) < (p : ℝ))
    {k₀ : ℕ} (hk₀ : 1 ≤ k₀) (hε_lo : C ^ k₀ < ε) (hε_hi : ε ≤ C ^ (k₀ - 1))
    {ℓ : ℕ} (hℓ : 3 ^ k₀ ≤ ℓ) {Y : Fin ℓ → Ω → ZMod p}
    (hind : iIndepFun Y P)
    (hident : ∀ i : Fin ℓ,
      IdentDistrib (Y i) (Y ⟨0, lt_of_lt_of_le (by positivity) hℓ⟩) P P)
    (hbound : ∀ x : ZMod p,
      P.real {ω | Y ⟨0, lt_of_lt_of_le (by positivity) hℓ⟩ ω = x} ≤ lam) :
    sSup (Set.range fun x : ZMod p ↦ P.real {ω | ∑ i : Fin ℓ, Y i ω = x}) ≤ ε * lam := by
  have hlam_pos : 0 < lam :=
    lam_pos_of_pointwise_le (hident ⟨0, lt_of_lt_of_le (by positivity) hℓ⟩).aemeasurable_fst
      hbound
  have hp_pow : 2 / (C ^ (k₀ - 1) * lam) < (p : ℝ) := by
    have hle : 2 / (C ^ (k₀ - 1) * lam) ≤ 2 / (lam * ε) := by
      refine div_le_div_of_nonneg_left (by norm_num) (mul_pos hlam_pos hε) ?_
      calc
        lam * ε ≤ lam * C ^ (k₀ - 1) := mul_le_mul_of_nonneg_left hε_hi hlam_pos.le
        _ = C ^ (k₀ - 1) * lam := mul_comm _ _
    exact lt_of_le_of_lt hle hp
  calc
    sSup (Set.range fun x : ZMod p ↦ P.real {ω | ∑ i : Fin ℓ, Y i ω = x})
      ≤ C ^ k₀ * lam :=
        anticoncentration_pow_three_of_step hC_pos hC_lt hstep hk₀ hlam hp_pow hℓ
          hind hident hbound
    _ ≤ ε * lam := mul_le_mul_of_nonneg_right hε_lo.le hlam_pos.le

private lemma exists_pow_straddle_of_lt_one {C ε : ℝ} (hC_pos : 0 < C) (hC_lt : C < 1)
    (hε_pos : 0 < ε) (hε_lt : ε < 1) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ C ^ k₀ < ε ∧ ε ≤ C ^ (k₀ - 1) := by
  have hlogC_neg : Real.log C < 0 := Real.log_neg hC_pos hC_lt
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.log ε / Real.log C)
  have hN_pos : 1 ≤ N := by
    by_contra hN0
    have h0 : N = 0 := by omega
    subst h0
    have hdiv_pos : 0 < Real.log ε / Real.log C :=
      div_pos_of_neg_of_neg (Real.log_neg hε_pos hε_lt) hlogC_neg
    linarith [show ((0 : ℕ) : ℝ) = 0 by norm_num]
  have hpow_lt : C ^ N < ε := by
    have hmul : (N : ℝ) * Real.log C < Real.log ε := (div_lt_iff_of_neg hlogC_neg).mp hN
    rw [← Real.log_pow] at hmul
    exact (Real.log_lt_log_iff (pow_pos hC_pos N) hε_pos).mp hmul
  classical
  let hex : ∃ k : ℕ, 1 ≤ k ∧ C ^ k < ε := ⟨N, hN_pos, hpow_lt⟩
  let k₀ : ℕ := Nat.find hex
  have hk₀_spec : 1 ≤ k₀ ∧ C ^ k₀ < ε := Nat.find_spec hex
  refine ⟨k₀, hk₀_spec.1, hk₀_spec.2, ?_⟩
  rcases eq_or_lt_of_le hk₀_spec.1 with hk1 | hk_gt
  · have hk1' : k₀ = 1 := hk1.symm
    rw [hk1']
    simp [hε_lt.le]
  · have hprev_not := Nat.find_min hex (by omega : k₀ - 1 < k₀)
    push Not at hprev_not
    exact hprev_not (by omega)

private lemma thm_general_ell_of_step {C lam₀ : ℝ} (hC_pos : 0 < C) (hC_lt : C < 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (ℓ₀ : ℕ) (hℓ₀ : 1 ≤ ℓ₀),
      ∀ {p : ℕ} [Fact p.Prime],
        (∀ {Ω' : Type u} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
          {lam' : ℝ}, lam' ≤ lam₀ → 2 / lam' < (p : ℝ) →
          ∀ {Z : Fin 3 → Ω' → ZMod p}, iIndepFun Z P' →
            (∀ i : Fin 3, IdentDistrib (Z i) (Z 0) P' P') →
            (∀ x : ZMod p, P'.real {ω | Z 0 ω = x} ≤ lam') →
            sSup (Set.range fun x : ZMod p ↦ P'.real {ω | ∑ i : Fin 3, Z i ω = x}) ≤ C * lam') →
        ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
          {lam : ℝ}, lam ≤ lam₀ → 2 / (lam * ε) < (p : ℝ) →
          ∀ {ℓ : ℕ} (hℓ : ℓ₀ ≤ ℓ) {Y : Fin ℓ → Ω → ZMod p},
            iIndepFun Y P →
            (∀ i : Fin ℓ, IdentDistrib (Y i) (Y ⟨0, lt_of_lt_of_le hℓ₀ hℓ⟩) P P) →
            (∀ x : ZMod p, P.real {ω | Y ⟨0, lt_of_lt_of_le hℓ₀ hℓ⟩ ω = x} ≤ lam) →
            sSup (Set.range fun x : ZMod p ↦ P.real {ω | ∑ i : Fin ℓ, Y i ω = x}) ≤ ε * lam := by
  by_cases hε1 : 1 ≤ ε
  · refine ⟨1, le_rfl, fun {p} _ _ {Ω} _ {P} _ {lam} _ _ {ℓ} hℓ {Y} hind hident hbound ↦ ?_⟩
    have hY : ∀ i : Fin ℓ, AEMeasurable (Y i) P := fun i ↦ (hident i).aemeasurable_fst
    have hlam_pos : 0 < lam := lam_pos_of_pointwise_le (hY ⟨0, by omega⟩) hbound
    calc
      sSup (Set.range fun x : ZMod p ↦ P.real {ω | ∑ i : Fin ℓ, Y i ω = x})
        ≤ lam := sSup_singleton_sum_le hℓ hind hY hbound
      _ = 1 * lam := (one_mul lam).symm
      _ ≤ ε * lam := mul_le_mul_of_nonneg_right hε1 hlam_pos.le
  · push Not at hε1
    obtain ⟨k₀, hk₀, hlo, hhi⟩ := exists_pow_straddle_of_lt_one hC_pos hC_lt hε hε1
    refine ⟨3 ^ k₀, Nat.one_le_pow k₀ 3 (by decide),
      fun {p} _ hstep {Ω} _ {P} _ {lam} hlam hp {ℓ} hℓ {Y} hind hident hbound ↦ ?_⟩
    exact thm_general_ell_explicit_of_step hC_pos hC_lt hstep hlam hε hp hk₀ hlo hhi hℓ
      hind hident hbound

/-! ### 3. Power-Law Exponent `nuExponent` and Explicit Lower Bound -/

/-- The explicit positive power-law anticoncentration exponent `ν = -log_3(C_3)` associated to the
three-summand contraction constant `c3Const = 1 - 4 * 10 ^ (-12)`. -/
noncomputable def nuExponent : ℝ := -Real.logb 3 c3Const

theorem nuExponent_def : nuExponent = -Real.logb 3 c3Const := by
  rfl

/-- `nuExponent` is strictly positive. -/
theorem nuExponent_pos : 0 < nuExponent := by
  rw [nuExponent_def, neg_pos]
  exact Real.logb_neg (by norm_num : (1 : ℝ) < 3) c3Const_pos c3Const_lt_one

/-- `nuExponent` strictly exceeds `1.19 * 10 ^ (-12)`. -/
theorem nuExponent_gt : 1.19 * (10 : ℝ) ^ (-12 : ℤ) < nuExponent := by
  rw [nuExponent_def, ← Real.log_div_log]
  have hlog_c : Real.log c3Const ≤ c3Const - 1 :=
    Real.log_le_sub_one_of_pos c3Const_pos
  have hneg_log_c : (4 / 1000000000000 : ℝ) ≤ -Real.log c3Const := by
    rw [c3Const_def] at hlog_c ⊢
    linarith
  have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hexp2 : (3 : ℝ) < Real.exp 2 := by
    have h2 : ((2 : ℝ) : ℝ) = 1 + 1 := by norm_num
    rw [h2, Real.exp_add]
    nlinarith
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog3_lt : Real.log 3 < 2 := by
    calc
      Real.log 3 < Real.log (Real.exp 2) := Real.log_lt_log (by norm_num) hexp2
      _ = 2 := Real.log_exp 2
  have hdiv_gt : (4 / 1000000000000 : ℝ) / 2 < -Real.log c3Const / Real.log 3 := by
    calc
      (4 / 1000000000000 : ℝ) / 2 < (4 / 1000000000000 : ℝ) / Real.log 3 :=
        div_lt_div_of_pos_left (by norm_num) hlog3_pos hlog3_lt
      _ ≤ -Real.log c3Const / Real.log 3 :=
        div_le_div_of_nonneg_right hneg_log_c hlog3_pos.le
  rw [← neg_div]
  linarith [show 1.19 * (10 : ℝ) ^ (-12 : ℤ) < (4 / 1000000000000 : ℝ) / 2 by norm_num]

private lemma rpow_neg_logb_three {C : ℝ} (hC : 0 < C) (k : ℕ) :
    ((3 : ℝ) ^ k) ^ (Real.logb 3 C) = C ^ k := by
  rw [← Real.rpow_natCast (3 : ℝ) k, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
    mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
    Real.rpow_logb (by norm_num : (0 : ℝ) < 3) (by norm_num : (3 : ℝ) ≠ 1) hC,
    Real.rpow_natCast]

private lemma three_div_pow_three_rpow_neg_logb {C : ℝ} (hC : 0 < C) {k₀ : ℕ} (hk₀ : 1 ≤ k₀) :
    (3 / ((3 ^ k₀ : ℕ) : ℝ)) ^ (-Real.logb 3 C) = C ^ (k₀ - 1) ∧
      (((3 ^ k₀ : ℕ) : ℝ) / 3) ^ (-Real.logb 3 C) = (C ^ (k₀ - 1))⁻¹ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk₀
  rw [Nat.add_sub_cancel]
  have h1 : (3 : ℝ) / ((3 ^ (m + 1) : ℕ) : ℝ) = ((3 : ℝ) ^ m)⁻¹ := by
    rw [Nat.cast_pow, pow_succ]
    field_simp [pow_ne_zero m (by norm_num : (3 : ℝ) ≠ 0)]
    push_cast
    ring
  have h2 : ((3 ^ (m + 1) : ℕ) : ℝ) / 3 = (3 : ℝ) ^ m := by
    rw [Nat.cast_pow, pow_succ]
    field_simp
    push_cast
    ring
  have hpos_m : 0 < (3 : ℝ) ^ m := by positivity
  refine ⟨?_, ?_⟩
  · rw [h1, Real.inv_rpow hpos_m.le, Real.rpow_neg hpos_m.le, inv_inv, rpow_neg_logb_three hC m]
  · rw [h2, Real.rpow_neg hpos_m.le, rpow_neg_logb_three hC m]

private lemma pow_three_rpow_logb {C : ℝ} (hC : 0 < C) (k₀ : ℕ) :
    (((3 ^ k₀ : ℕ) : ℝ)) ^ (Real.logb 3 C) = C ^ k₀ := by
  rw [Nat.cast_pow]
  exact rpow_neg_logb_three hC k₀

private lemma thm_general_ell_power_law_sharp_of_step {Ω : Type u} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ} [Fact p.Prime]
    {C lam₀ : ℝ} (hC_pos : 0 < C) (hC_lt : C < 1)
    (hstep : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
      {lam' : ℝ}, lam' ≤ lam₀ → 2 / lam' < (p : ℝ) →
      ∀ {Z : Fin 3 → Ω' → ZMod p}, iIndepFun Z P' →
        (∀ i : Fin 3, IdentDistrib (Z i) (Z 0) P' P') →
        (∀ x : ZMod p, P'.real {ω | Z 0 ω = x} ≤ lam') →
        sSup (Set.range fun x : ZMod p ↦ P'.real {ω | ∑ i : Fin 3, Z i ω = x}) ≤ C * lam')
    {lam : ℝ} (hlam : lam ≤ lam₀) {k₀ : ℕ} (hk₀ : 1 ≤ k₀)
    (hp : (2 / lam) * (((3 ^ k₀ : ℕ) : ℝ) / 3) ^ (-Real.logb 3 C) < (p : ℝ))
    {ℓ : ℕ} (hℓ : 3 ^ k₀ ≤ ℓ) {Y : Fin ℓ → Ω → ZMod p}
    (hind : iIndepFun Y P)
    (hident : ∀ i : Fin ℓ,
      IdentDistrib (Y i) (Y ⟨0, lt_of_lt_of_le (by positivity) hℓ⟩) P P)
    (hbound : ∀ x : ZMod p,
      P.real {ω | Y ⟨0, lt_of_lt_of_le (by positivity) hℓ⟩ ω = x} ≤ lam) :
    sSup (Set.range fun x : ZMod p ↦ P.real {ω | ∑ i : Fin ℓ, Y i ω = x}) ≤
      lam * ((3 ^ k₀ : ℕ) : ℝ) ^ (Real.logb 3 C) := by
  obtain ⟨_, hinv⟩ := three_div_pow_three_rpow_neg_logb hC_pos hk₀
  have hp' : 2 / (C ^ (k₀ - 1) * lam) < (p : ℝ) := by
    have heq : 2 / (C ^ (k₀ - 1) * lam) = (2 / lam) * (C ^ (k₀ - 1))⁻¹ := by ring
    rwa [heq, ← hinv]
  rw [pow_three_rpow_logb hC_pos k₀, mul_comm lam]
  exact anticoncentration_pow_three_of_step hC_pos hC_lt hstep hk₀ hlam hp' hℓ hind hident hbound

private lemma thm_general_ell_power_law_of_step {Ω : Type u} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ} [Fact p.Prime]
    {C lam₀ : ℝ} (hC_pos : 0 < C) (hC_lt : C < 1)
    (hstep : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
      {lam' : ℝ}, lam' ≤ lam₀ → 2 / lam' < (p : ℝ) →
      ∀ {Z : Fin 3 → Ω' → ZMod p}, iIndepFun Z P' →
        (∀ i : Fin 3, IdentDistrib (Z i) (Z 0) P' P') →
        (∀ x : ZMod p, P'.real {ω | Z 0 ω = x} ≤ lam') →
        sSup (Set.range fun x : ZMod p ↦ P'.real {ω | ∑ i : Fin 3, Z i ω = x}) ≤ C * lam')
    {lam : ℝ} (hlam : lam ≤ lam₀) {k₀ : ℕ}
    (hp : (2 / lam) * (((3 ^ k₀ : ℕ) : ℝ) / 3) ^ (-Real.logb 3 C) < (p : ℝ))
    {ℓ : ℕ} (hℓ : 3 ^ k₀ ≤ ℓ) {Y : Fin ℓ → Ω → ZMod p}
    (hind : iIndepFun Y P)
    (hident : ∀ i : Fin ℓ,
      IdentDistrib (Y i) (Y ⟨0, lt_of_lt_of_le (by positivity) hℓ⟩) P P)
    (hbound : ∀ x : ZMod p,
      P.real {ω | Y ⟨0, lt_of_lt_of_le (by positivity) hℓ⟩ ω = x} ≤ lam) :
    sSup (Set.range fun x : ZMod p ↦ P.real {ω | ∑ i : Fin ℓ, Y i ω = x}) ≤
      lam * (3 / ((3 ^ k₀ : ℕ) : ℝ)) ^ (-Real.logb 3 C) := by
  have hY : ∀ i : Fin ℓ, AEMeasurable (Y i) P := fun i ↦ (hident i).aemeasurable_fst
  have hlam_pos : 0 < lam :=
    lam_pos_of_pointwise_le (hY ⟨0, lt_of_lt_of_le (by positivity) hℓ⟩) hbound
  rcases Nat.eq_zero_or_pos k₀ with rfl | hk₀
  · have hℓ1 : 1 ≤ ℓ := by simpa using hℓ
    have hrpow : (3 / ((3 ^ 0 : ℕ) : ℝ)) ^ (-Real.logb 3 C) = C⁻¹ := by
      simp only [pow_zero, Nat.cast_one, div_one]
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3),
        Real.rpow_logb (by norm_num : (0 : ℝ) < 3) (by norm_num : (3 : ℝ) ≠ 1) hC_pos]
    have h1_le_inv : (1 : ℝ) ≤ C⁻¹ := one_le_inv₀ hC_pos |>.mpr hC_lt.le
    calc
      sSup (Set.range fun x : ZMod p ↦ P.real {ω | ∑ i : Fin ℓ, Y i ω = x})
        ≤ lam := sSup_singleton_sum_le hℓ1 hind hY hbound
      _ = lam * 1 := (mul_one lam).symm
      _ ≤ lam * C⁻¹ := mul_le_mul_of_nonneg_left h1_le_inv hlam_pos.le
      _ = lam * (3 / ((3 ^ 0 : ℕ) : ℝ)) ^ (-Real.logb 3 C) := by rw [hrpow]
  · obtain ⟨hpow_eq, _⟩ := three_div_pow_three_rpow_neg_logb hC_pos hk₀
    have hsharp := thm_general_ell_power_law_sharp_of_step hC_pos hC_lt hstep hlam hk₀ hp hℓ
      hind hident hbound
    rw [pow_three_rpow_logb hC_pos k₀] at hsharp
    rw [hpow_eq]
    exact hsharp.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hC_pos.le hC_lt.le (Nat.sub_le k₀ 1)) hlam_pos.le)

private lemma anticoncentration_natLog_three_of_step {Ω : Type u} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ} [Fact p.Prime]
    {C lam₀ : ℝ} (hC_pos : 0 < C) (hC_lt : C < 1)
    (hstep : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
      {lam' : ℝ}, lam' ≤ lam₀ → 2 / lam' < (p : ℝ) →
      ∀ {Z : Fin 3 → Ω' → ZMod p}, iIndepFun Z P' →
        (∀ i : Fin 3, IdentDistrib (Z i) (Z 0) P' P') →
        (∀ x : ZMod p, P'.real {ω | Z 0 ω = x} ≤ lam') →
        sSup (Set.range fun x : ZMod p ↦ P'.real {ω | ∑ i : Fin 3, Z i ω = x}) ≤ C * lam')
    {lam : ℝ} (hlam : lam ≤ lam₀) {ℓ : ℕ} (hℓ3 : 3 ≤ ℓ)
    (hp : 2 / (C ^ (Nat.log 3 ℓ - 1) * lam) < (p : ℝ)) {Y : Fin ℓ → Ω → ZMod p}
    (hind : iIndepFun Y P)
    (hident : ∀ i : Fin ℓ, IdentDistrib (Y i) (Y ⟨0, by omega⟩) P P)
    (hbound : ∀ x : ZMod p, P.real {ω | Y ⟨0, by omega⟩ ω = x} ≤ lam) :
    sSup (Set.range fun x : ZMod p ↦ P.real {ω | ∑ i : Fin ℓ, Y i ω = x}) ≤
      C ^ (Nat.log 3 ℓ) * lam := by
  have hk : 1 ≤ Nat.log 3 ℓ := Nat.le_log_of_pow_le (by decide) (by simpa using hℓ3)
  have hpow_le : 3 ^ (Nat.log 3 ℓ) ≤ ℓ := Nat.pow_log_le_self 3 (by omega)
  exact anticoncentration_pow_three_of_step hC_pos hC_lt hstep hk hlam hp hpow_le
    hind hident hbound

private lemma anticoncentration_three_to_eight_of_step {Ω : Type u} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ} [Fact p.Prime]
    {C lam₀ : ℝ} (hC_pos : 0 < C) (hC_lt : C < 1)
    (hstep : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
      {lam' : ℝ}, lam' ≤ lam₀ → 2 / lam' < (p : ℝ) →
      ∀ {Z : Fin 3 → Ω' → ZMod p}, iIndepFun Z P' →
        (∀ i : Fin 3, IdentDistrib (Z i) (Z 0) P' P') →
        (∀ x : ZMod p, P'.real {ω | Z 0 ω = x} ≤ lam') →
        sSup (Set.range fun x : ZMod p ↦ P'.real {ω | ∑ i : Fin 3, Z i ω = x}) ≤ C * lam')
    {lam : ℝ} (hlam : lam ≤ lam₀) (hp : 2 / lam < (p : ℝ))
    {ℓ : ℕ} (hℓ_lo : 3 ≤ ℓ) (hℓ_hi : ℓ < 9) {Y : Fin ℓ → Ω → ZMod p}
    (hind : iIndepFun Y P)
    (hident : ∀ i : Fin ℓ, IdentDistrib (Y i) (Y ⟨0, by omega⟩) P P)
    (hbound : ∀ x : ZMod p, P.real {ω | Y ⟨0, by omega⟩ ω = x} ≤ lam) :
    sSup (Set.range fun x : ZMod p ↦ P.real {ω | ∑ i : Fin ℓ, Y i ω = x}) ≤ C * lam := by
  have hlog : Nat.log 3 ℓ = 1 :=
    le_antisymm
      (Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) (by simpa using hℓ_hi)))
      (Nat.le_log_of_pow_le (by decide) (by simpa using hℓ_lo))
  have hp' : 2 / (C ^ (Nat.log 3 ℓ - 1) * lam) < (p : ℝ) := by
    simpa [hlog] using hp
  simpa [hlog] using anticoncentration_natLog_three_of_step hC_pos hC_lt hstep hlam hℓ_lo hp'
    hind hident hbound

private lemma anticoncentration_nine_to_twentySix_of_step {Ω : Type u} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ} [Fact p.Prime]
    {C lam₀ : ℝ} (hC_pos : 0 < C) (hC_lt : C < 1)
    (hstep : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
      {lam' : ℝ}, lam' ≤ lam₀ → 2 / lam' < (p : ℝ) →
      ∀ {Z : Fin 3 → Ω' → ZMod p}, iIndepFun Z P' →
        (∀ i : Fin 3, IdentDistrib (Z i) (Z 0) P' P') →
        (∀ x : ZMod p, P'.real {ω | Z 0 ω = x} ≤ lam') →
        sSup (Set.range fun x : ZMod p ↦ P'.real {ω | ∑ i : Fin 3, Z i ω = x}) ≤ C * lam')
    {lam : ℝ} (hlam : lam ≤ lam₀) (hp : 2 / (C * lam) < (p : ℝ))
    {ℓ : ℕ} (hℓ_lo : 9 ≤ ℓ) (hℓ_hi : ℓ < 27) {Y : Fin ℓ → Ω → ZMod p}
    (hind : iIndepFun Y P)
    (hident : ∀ i : Fin ℓ, IdentDistrib (Y i) (Y ⟨0, by omega⟩) P P)
    (hbound : ∀ x : ZMod p, P.real {ω | Y ⟨0, by omega⟩ ω = x} ≤ lam) :
    sSup (Set.range fun x : ZMod p ↦ P.real {ω | ∑ i : Fin ℓ, Y i ω = x}) ≤ C ^ 2 * lam := by
  have hlog : Nat.log 3 ℓ = 2 :=
    le_antisymm
      (Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) (by simpa using hℓ_hi)))
      (Nat.le_log_of_pow_le (by decide) (by show 3 ^ 2 ≤ ℓ; omega))
  have hp' : 2 / (C ^ (Nat.log 3 ℓ - 1) * lam) < (p : ℝ) := by
    simpa [hlog] using hp
  exact hlog ▸ anticoncentration_natLog_three_of_step hC_pos hC_lt hstep hlam (by omega) hp'
    hind hident hbound

/-! ### 4. Public Iterated, Small-`ℓ`, and Power-Law Bounds in `ZMod p` -/

/-- **Iterated `3 ^ k`-fold anticoncentration bound in `ZMod p`** (`\eqref{induction}`): for
`lam ≤ 9 / 10`, `1 ≤ k`, prime `p > 2 / (c3Const ^ (k - 1) * lam)`, and `3 ^ k ≤ ℓ`, the sum
of `ℓ` i.i.d. `ZMod p`-valued random variables with point masses at most `lam` satisfies
`sup_{x : ZMod p} P[∑ i, Y_i = x] ≤ c3Const ^ k * lam`. -/
theorem anticoncentration_pow_three {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ} [Fact p.Prime]
    {lam : ℝ} (hlam : lam ≤ 9 / 10) {k : ℕ} (hk : 1 ≤ k)
    (hp : 2 / (c3Const ^ (k - 1) * lam) < (p : ℝ))
    {ℓ : ℕ} (hℓ : 3 ^ k ≤ ℓ) {Y : Fin ℓ → Ω → ZMod p}
    (hind : iIndepFun Y P)
    (hident : ∀ i : Fin ℓ,
      IdentDistrib (Y i) (Y ⟨0, lt_of_lt_of_le (by positivity) hℓ⟩) P P)
    (hbound : ∀ x : ZMod p,
      P.real {ω | Y ⟨0, lt_of_lt_of_le (by positivity) hℓ⟩ ω = x} ≤ lam) :
    sSup (Set.range fun x : ZMod p ↦ P.real {ω | ∑ i : Fin ℓ, Y i ω = x}) ≤
      c3Const ^ k * lam :=
  anticoncentration_pow_three_of_step c3Const_pos c3Const_lt_one
    (fun hlam' hp' _ hind' hident' hbound' ↦ thm_general_three hlam' hp' hind' hident' hbound')
    hk hlam hp hℓ hind hident hbound

/-- **Explicit threshold form of Theorem 3.5**: for `lam ≤ 9 / 10`,
`0 < ε`, `p > 2 / (lam * ε)`, `1 ≤ k₀` with `c3Const ^ k₀ < ε ≤ c3Const ^ (k₀ - 1)`, and
`3 ^ k₀ ≤ ℓ`, the `ℓ`-fold i.i.d. sum in `ZMod p` satisfies
`sup_{x : ZMod p} P[∑ i, Y_i = x] ≤ ε * lam`. -/
theorem thm_general_ell_explicit {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ} [Fact p.Prime]
    {lam ε : ℝ} (hlam : lam ≤ 9 / 10) (hε : 0 < ε) (hp : 2 / (lam * ε) < (p : ℝ))
    {k₀ : ℕ} (hk₀ : 1 ≤ k₀) (hε_lo : c3Const ^ k₀ < ε) (hε_hi : ε ≤ c3Const ^ (k₀ - 1))
    {ℓ : ℕ} (hℓ : 3 ^ k₀ ≤ ℓ) {Y : Fin ℓ → Ω → ZMod p}
    (hind : iIndepFun Y P)
    (hident : ∀ i : Fin ℓ,
      IdentDistrib (Y i) (Y ⟨0, lt_of_lt_of_le (by positivity) hℓ⟩) P P)
    (hbound : ∀ x : ZMod p,
      P.real {ω | Y ⟨0, lt_of_lt_of_le (by positivity) hℓ⟩ ω = x} ≤ lam) :
    sSup (Set.range fun x : ZMod p ↦ P.real {ω | ∑ i : Fin ℓ, Y i ω = x}) ≤ ε * lam :=
  thm_general_ell_explicit_of_step c3Const_pos c3Const_lt_one
    (fun hlam' hp' _ hind' hident' hbound' ↦ thm_general_three hlam' hp' hind' hident' hbound')
    hlam hε hp hk₀ hε_lo hε_hi hℓ hind hident hbound

/-- **Theorem 3.5**: for every `ε > 0`, there exists `ℓ₀ ≥ 1` (depending
only on `ε`) such that for any probability space `(Ω, P)`, prime `p`, `lam ≤ 9 / 10` with
`2 / (lam * ε) < p`, and `ℓ ≥ ℓ₀`, the `ℓ`-fold sum of i.i.d. `ZMod p`-valued random variables
with point masses bounded by `lam` satisfies `sup_{x : ZMod p} P[∑ i, Y_i = x] ≤ ε * lam`. -/
theorem thm_general_ell {ε : ℝ} (hε : 0 < ε) :
    ∃ ℓ₀ : ℕ, 1 ≤ ℓ₀ ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {p : ℕ} [Fact p.Prime] {lam : ℝ},
        lam ≤ 9 / 10 → 2 / (lam * ε) < (p : ℝ) →
        ∀ {ℓ : ℕ}, ℓ₀ ≤ ℓ → ∀ {Y : Fin ℓ → Ω → ZMod p},
          iIndepFun Y P →
          (∀ i j : Fin ℓ, IdentDistrib (Y i) (Y j) P P) →
          (∀ i : Fin ℓ, ∀ x : ZMod p, P.real {ω | Y i ω = x} ≤ lam) →
          sSup (Set.range fun x : ZMod p ↦ P.real {ω | ∑ i : Fin ℓ, Y i ω = x}) ≤ ε * lam := by
  obtain ⟨ℓ₀, hℓ₀, hmain⟩ := thm_general_ell_of_step c3Const_pos c3Const_lt_one hε
  refine ⟨ℓ₀, hℓ₀, fun {Ω} _ {P} _ {p} _ {lam} hlam hp {ℓ} hℓ {Y} hind hident hbound ↦ ?_⟩
  let i₀ : Fin ℓ := ⟨0, lt_of_lt_of_le hℓ₀ hℓ⟩
  exact hmain
    (fun hlam' hp' _ hind' hident' hbound' ↦ thm_general_three hlam' hp' hind' hident' hbound')
    hlam hp hℓ hind (fun i ↦ hident i i₀) (hbound i₀)

/-- **Explicit threshold form of Remark 3.6**: for arbitrary `lam < 1`,
`0 < ε`, `p > 2 / (lam * ε)`, `1 ≤ k₀` with `(c3LambdaConst lam) ^ k₀ < ε` and
`ε ≤ (c3LambdaConst lam) ^ (k₀ - 1)`, and `3 ^ k₀ ≤ ℓ`,
`sup_{x : ZMod p} P[∑ i, Y_i = x] ≤ ε * lam`. -/
theorem rem_general_ell_lt_one_explicit {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ} [Fact p.Prime]
    {lam ε : ℝ} (hlam : lam < 1) (hε : 0 < ε) (hp : 2 / (lam * ε) < (p : ℝ))
    {k₀ : ℕ} (hk₀ : 1 ≤ k₀) (hε_lo : (c3LambdaConst lam) ^ k₀ < ε)
    (hε_hi : ε ≤ (c3LambdaConst lam) ^ (k₀ - 1))
    {ℓ : ℕ} (hℓ : 3 ^ k₀ ≤ ℓ) {Y : Fin ℓ → Ω → ZMod p}
    (hind : iIndepFun Y P)
    (hident : ∀ i : Fin ℓ,
      IdentDistrib (Y i) (Y ⟨0, lt_of_lt_of_le (by positivity) hℓ⟩) P P)
    (hbound : ∀ x : ZMod p,
      P.real {ω | Y ⟨0, lt_of_lt_of_le (by positivity) hℓ⟩ ω = x} ≤ lam) :
    sSup (Set.range fun x : ZMod p ↦ P.real {ω | ∑ i : Fin ℓ, Y i ω = x}) ≤ ε * lam :=
  thm_general_ell_explicit_of_step (c3LambdaConst_pos hlam) (c3LambdaConst_lt_one hlam)
    (fun hlam' hp' _ hind' hident' hbound' ↦
      rem_general_three_lt_one hlam hlam' hp' hind' hident' hbound')
    le_rfl hε hp hk₀ hε_lo hε_hi hℓ hind hident hbound

/-- **Remark 3.6**: for every `lam < 1` and `ε > 0`, there exists `ℓ₀ ≥ 1`
(depending on `lam` and `ε`) such that for any probability space `(Ω, P)`, prime `p` with
`2 / (lam * ε) < p`, and `ℓ ≥ ℓ₀`, the `ℓ`-fold sum of i.i.d. `ZMod p`-valued random variables
with point masses bounded by `lam` satisfies `sup_{x : ZMod p} P[∑ i, Y_i = x] ≤ ε * lam`. -/
theorem rem_general_ell_lt_one {lam ε : ℝ} (hlam : lam < 1) (hε : 0 < ε) :
    ∃ ℓ₀ : ℕ, 1 ≤ ℓ₀ ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {p : ℕ} [Fact p.Prime], 2 / (lam * ε) < (p : ℝ) →
        ∀ {ℓ : ℕ}, ℓ₀ ≤ ℓ → ∀ {Y : Fin ℓ → Ω → ZMod p},
          iIndepFun Y P →
          (∀ i j : Fin ℓ, IdentDistrib (Y i) (Y j) P P) →
          (∀ i : Fin ℓ, ∀ x : ZMod p, P.real {ω | Y i ω = x} ≤ lam) →
          sSup (Set.range fun x : ZMod p ↦ P.real {ω | ∑ i : Fin ℓ, Y i ω = x}) ≤ ε * lam := by
  obtain ⟨ℓ₀, hℓ₀, hmain⟩ :=
    thm_general_ell_of_step (c3LambdaConst_pos hlam) (c3LambdaConst_lt_one hlam) hε
  refine ⟨ℓ₀, hℓ₀, fun {Ω} _ {P} _ {p} _ hp {ℓ} hℓ {Y} hind hident hbound ↦ ?_⟩
  let i₀ : Fin ℓ := ⟨0, lt_of_lt_of_le hℓ₀ hℓ⟩
  exact hmain
    (fun hlam' hp' _ hind' hident' hbound' ↦
      rem_general_three_lt_one hlam hlam' hp' hind' hident' hbound')
    le_rfl hp hℓ hind (fun i ↦ hident i i₀) (hbound i₀)

/-- **Small-`ℓ` regime `3 ≤ ℓ < 9`**: for `lam ≤ 9 / 10` and prime `p > 2 / lam`, the `ℓ`-fold
i.i.d. sum in `ZMod p` satisfies `sup_{x : ZMod p} P[∑ i, Y_i = x] ≤ c3Const * lam`. -/
theorem anticoncentration_three_to_eight {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ} [Fact p.Prime]
    {lam : ℝ} (hlam : lam ≤ 9 / 10) (hp : 2 / lam < (p : ℝ))
    {ℓ : ℕ} (hℓ_lo : 3 ≤ ℓ) (hℓ_hi : ℓ < 9) {Y : Fin ℓ → Ω → ZMod p}
    (hind : iIndepFun Y P)
    (hident : ∀ i : Fin ℓ, IdentDistrib (Y i) (Y ⟨0, by omega⟩) P P)
    (hbound : ∀ x : ZMod p, P.real {ω | Y ⟨0, by omega⟩ ω = x} ≤ lam) :
    sSup (Set.range fun x : ZMod p ↦ P.real {ω | ∑ i : Fin ℓ, Y i ω = x}) ≤ c3Const * lam :=
  anticoncentration_three_to_eight_of_step c3Const_pos c3Const_lt_one
    (fun hlam' hp' _ hind' hident' hbound' ↦ thm_general_three hlam' hp' hind' hident' hbound')
    hlam hp hℓ_lo hℓ_hi hind hident hbound

/-- **Small-`ℓ` regime `9 ≤ ℓ < 27`**: for `lam ≤ 9 / 10` and prime `p > 2 / (c3Const * lam)`,
the `ℓ`-fold i.i.d. sum in `ZMod p` satisfies
`sup_{x : ZMod p} P[∑ i, Y_i = x] ≤ c3Const ^ 2 * lam`. -/
theorem anticoncentration_nine_to_twentySix {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ} [Fact p.Prime]
    {lam : ℝ} (hlam : lam ≤ 9 / 10) (hp : 2 / (c3Const * lam) < (p : ℝ))
    {ℓ : ℕ} (hℓ_lo : 9 ≤ ℓ) (hℓ_hi : ℓ < 27) {Y : Fin ℓ → Ω → ZMod p}
    (hind : iIndepFun Y P)
    (hident : ∀ i : Fin ℓ, IdentDistrib (Y i) (Y ⟨0, by omega⟩) P P)
    (hbound : ∀ x : ZMod p, P.real {ω | Y ⟨0, by omega⟩ ω = x} ≤ lam) :
    sSup (Set.range fun x : ZMod p ↦ P.real {ω | ∑ i : Fin ℓ, Y i ω = x}) ≤
      c3Const ^ 2 * lam :=
  anticoncentration_nine_to_twentySix_of_step c3Const_pos c3Const_lt_one
    (fun hlam' hp' _ hind' hident' hbound' ↦ thm_general_three hlam' hp' hind' hident' hbound')
    hlam hp hℓ_lo hℓ_hi hind hident hbound

/-- **Power-law restatement of Theorem 3.5**: for `lam ≤ 9 / 10`, a power of three
`ℓ₀ = 3 ^ k₀`, prime `p > (2 / lam) * (ℓ₀ / 3) ^ nuExponent`, and `ℓ ≥ ℓ₀`, the `ℓ`-fold i.i.d.
sum in `ZMod p` satisfies `sup_{x : ZMod p} P[∑ i, Y_i = x] ≤ lam * (3 / ℓ₀) ^ nuExponent`. -/
theorem thm_general_ell_power_law {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ} [Fact p.Prime]
    {lam : ℝ} (hlam : lam ≤ 9 / 10) {k₀ ℓ₀ : ℕ} (hℓ₀ : ℓ₀ = 3 ^ k₀)
    (hp : (2 / lam) * ((ℓ₀ : ℝ) / 3) ^ nuExponent < (p : ℝ))
    {ℓ : ℕ} (hℓ : ℓ₀ ≤ ℓ) {Y : Fin ℓ → Ω → ZMod p}
    (hind : iIndepFun Y P)
    (hident : ∀ i : Fin ℓ,
      IdentDistrib (Y i)
        (Y ⟨0, lt_of_lt_of_le (hℓ₀ ▸ Nat.one_le_pow k₀ 3 (by decide)) hℓ⟩) P P)
    (hbound : ∀ x : ZMod p,
      P.real {ω | Y ⟨0, lt_of_lt_of_le (hℓ₀ ▸ Nat.one_le_pow k₀ 3 (by decide)) hℓ⟩ ω = x} ≤
        lam) :
    sSup (Set.range fun x : ZMod p ↦ P.real {ω | ∑ i : Fin ℓ, Y i ω = x}) ≤
      lam * (3 / (ℓ₀ : ℝ)) ^ nuExponent := by
  subst hℓ₀
  rw [nuExponent_def] at hp ⊢
  exact thm_general_ell_power_law_of_step c3Const_pos c3Const_lt_one
    (fun hlam' hp' _ hind' hident' hbound' ↦ thm_general_three hlam' hp' hind' hident' hbound')
    hlam hp hℓ hind hident hbound

/-- **Sharp power-law bound for `ℓ ≥ ℓ₀ = 3 ^ k₀`** (`1 ≤ k₀`): under
`p > (2 / lam) * (ℓ₀ / 3) ^ nuExponent`, the `ℓ`-fold i.i.d. sum satisfies the strictly stronger
bound `sup_{x : ZMod p} P[∑ i, Y_i = x] ≤ lam * ℓ₀ ^ (-nuExponent)` (`= c3Const ^ k₀ * lam`). -/
theorem thm_general_ell_power_law_sharp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ} [Fact p.Prime]
    {lam : ℝ} (hlam : lam ≤ 9 / 10) {k₀ ℓ₀ : ℕ} (hk₀ : 1 ≤ k₀) (hℓ₀ : ℓ₀ = 3 ^ k₀)
    (hp : (2 / lam) * ((ℓ₀ : ℝ) / 3) ^ nuExponent < (p : ℝ))
    {ℓ : ℕ} (hℓ : ℓ₀ ≤ ℓ) {Y : Fin ℓ → Ω → ZMod p}
    (hind : iIndepFun Y P)
    (hident : ∀ i : Fin ℓ,
      IdentDistrib (Y i)
        (Y ⟨0, lt_of_lt_of_le (hℓ₀ ▸ Nat.one_le_pow k₀ 3 (by decide)) hℓ⟩) P P)
    (hbound : ∀ x : ZMod p,
      P.real {ω | Y ⟨0, lt_of_lt_of_le (hℓ₀ ▸ Nat.one_le_pow k₀ 3 (by decide)) hℓ⟩ ω = x} ≤
        lam) :
    sSup (Set.range fun x : ZMod p ↦ P.real {ω | ∑ i : Fin ℓ, Y i ω = x}) ≤
      lam * (ℓ₀ : ℝ) ^ (-nuExponent) := by
  subst hℓ₀
  rw [nuExponent_def] at hp ⊢
  rw [neg_neg]
  exact thm_general_ell_power_law_sharp_of_step c3Const_pos c3Const_lt_one
    (fun hlam' hp' _ hind' hident' hbound' ↦ thm_general_three hlam' hp' hind' hident' hbound')
    hlam hk₀ hp hℓ hind hident hbound

/-! ### 5. Concrete Non-Uniform Intended-Domain Witness in `ZMod 11` -/

/-- Value map `Fin 5 → ZMod 11` sending `0, 1 ↦ 0`, `2 ↦ 1`, `3 ↦ 2`, `4 ↦ 3`, inducing the
non-uniform distribution `(2 / 5, 1 / 5, 1 / 5, 1 / 5)` on `{0, 1, 2, 3} ⊆ ZMod 11`. -/
def nonuniformZMod11Val : Fin 5 → ZMod 11 :=
  ![0, 0, 1, 2, 3]

/-- Canonical product probability measure on `Fin ℓ → Fin 5` underlying the concrete non-uniform
`ZMod 11` witness. -/
noncomputable def nonuniformZMod11Measure (ℓ : ℕ) : Measure (Fin ℓ → Fin 5) :=
  uniformTupleMeasure (Finset.univ : Finset (Fin 5)) ℓ

theorem nonuniformZMod11Measure_def (ℓ : ℕ) :
    nonuniformZMod11Measure ℓ = uniformTupleMeasure (Finset.univ : Finset (Fin 5)) ℓ := by
  rfl

/-- Coordinate random variables `Y_i(ω) = nonuniformZMod11Val (ω_i)` in `ZMod 11` with weights
`2 / 5` at `0` and `1 / 5` at `1, 2, 3`. -/
def nonuniformZMod11Var (ℓ : ℕ) (i : Fin ℓ) (ω : Fin ℓ → Fin 5) : ZMod 11 :=
  nonuniformZMod11Val (uniformTupleCoord ℓ i ω)

@[simp]
theorem nonuniformZMod11Var_apply (ℓ : ℕ) (i : Fin ℓ) (ω : Fin ℓ → Fin 5) :
    nonuniformZMod11Var ℓ i ω = nonuniformZMod11Val (uniformTupleCoord ℓ i ω) := by
  rfl

/-- Verification of all probabilistic, non-uniformity, and parameter hypotheses on the concrete
`ZMod 11` witness `(nonuniformZMod11Measure ℓ, nonuniformZMod11Var ℓ)` for `1 ≤ ℓ`:
`nonuniformZMod11Measure ℓ` is a probability measure, `nonuniformZMod11Var ℓ` are mutually
independent and identically distributed, the marginal attains `2 / 5` at `0` and `1 / 5` at `1`
(hence is non-uniform on its support), every point mass is at most `2 / 5 ≤ 9 / 10`, and `p = 11`
satisfies `(2 / (2 / 5)) * ((3 ^ 2) / 3) ^ nuExponent < 11`. -/
theorem nonuniformZMod11_properties {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    let P := nonuniformZMod11Measure ℓ
    let Y := nonuniformZMod11Var ℓ
    let i₀ : Fin ℓ := ⟨0, hℓ⟩
    Nat.Prime 11 ∧
      IsProbabilityMeasure P ∧
      iIndepFun Y P ∧
      (∀ i : Fin ℓ, IdentDistrib (Y i) (Y i₀) P P) ∧
      P.real {ω | Y i₀ ω = 0} = 2 / 5 ∧
      P.real {ω | Y i₀ ω = 1} = 1 / 5 ∧
      (∀ x : ZMod 11, P.real {ω | Y i₀ ω = x} ≤ 2 / 5) ∧
      (2 / (2 / 5 : ℝ)) * (((3 ^ 2 : ℕ) : ℝ) / 3) ^ nuExponent < (11 : ℝ) := by
  dsimp only
  let S : Finset (Fin 5) := Finset.univ
  have hS_ne : S.Nonempty := Finset.univ_nonempty
  let P := nonuniformZMod11Measure ℓ
  let Y := nonuniformZMod11Var ℓ
  let i₀ : Fin ℓ := ⟨0, hℓ⟩
  have hprob : IsProbabilityMeasure P := by
    dsimp only [P]
    rw [nonuniformZMod11Measure_def]
    exact isProbabilityMeasure_uniformTupleMeasure hS_ne ℓ
  let _ : IsProbabilityMeasure P := hprob
  have hval_meas : Measurable nonuniformZMod11Val := measurable_of_finite nonuniformZMod11Val
  have hcoord_meas : ∀ i : Fin ℓ, AEMeasurable (uniformTupleCoord (α := Fin 5) ℓ i) P := by
    intro i
    have heq : (uniformTupleCoord (α := Fin 5) ℓ i) = fun ω : Fin ℓ → Fin 5 ↦ ω i :=
      funext (uniformTupleCoord_apply ℓ i)
    rw [heq]
    exact (measurable_pi_apply i).aemeasurable
  have hind : iIndepFun Y P := by
    have hind_c : iIndepFun (uniformTupleCoord (α := Fin 5) ℓ) P := by
      dsimp only [P]
      rw [nonuniformZMod11Measure_def]
      exact iIndepFun_uniformTupleCoord hS_ne ℓ
    exact hind_c.comp (fun _ ↦ nonuniformZMod11Val) (fun _ ↦ hval_meas)
  have hmap_coord : ∀ i : Fin ℓ, P.map (uniformTupleCoord ℓ i) = uniformOn (S : Set (Fin 5)) := by
    intro i
    dsimp only [P]
    rw [nonuniformZMod11Measure_def]
    exact map_uniformTupleCoord hS_ne ℓ i
  have hident : ∀ i : Fin ℓ, IdentDistrib (Y i) (Y i₀) P P := by
    intro i
    have hc : IdentDistrib (uniformTupleCoord ℓ i) (uniformTupleCoord ℓ i₀) P P :=
      ⟨hcoord_meas i, hcoord_meas i₀, (hmap_coord i).trans (hmap_coord i₀).symm⟩
    exact hc.comp hval_meas
  have hpt_formula : ∀ x : ZMod 11,
      P.real {ω | Y i₀ ω = x} =
        ((S.filter fun u : Fin 5 ↦ nonuniformZMod11Val u = x).card : ℝ) / 5 := by
    intro x
    let E : Finset (Fin 5) := S.filter fun u ↦ nonuniformZMod11Val u = x
    have hpre : {ω | Y i₀ ω = x} = (uniformTupleCoord ℓ i₀) ⁻¹' (E : Set (Fin 5)) := by
      ext ω
      simp [Y, E, S]
    have hmeas_eq : P {ω | Y i₀ ω = x} = (E.card : ENNReal) / 5 := by
      rw [hpre, ← Measure.map_apply_of_aemeasurable (hcoord_meas i₀) E.finite_toSet.measurableSet,
        hmap_coord i₀, ProbabilityTheory.uniformOn_apply_finset]
      have hinter : S ∩ E = E := Finset.inter_eq_right.mpr (Finset.filter_subset _ _)
      have hScard : S.card = 5 := by decide
      rw [hinter, hScard]
      norm_num
    rw [Measure.real, hmeas_eq, ENNReal.toReal_div, ENNReal.toReal_natCast]
    dsimp only [E]
    norm_num
  have hp0 : P.real {ω | Y i₀ ω = 0} = 2 / 5 := by
    rw [hpt_formula 0]
    have hc0 : (S.filter fun u : Fin 5 ↦ nonuniformZMod11Val u = 0).card = 2 := by
      decide
    rw [hc0]
    norm_num
  have hp1 : P.real {ω | Y i₀ ω = 1} = 1 / 5 := by
    rw [hpt_formula 1]
    have hc1 : (S.filter fun u : Fin 5 ↦ nonuniformZMod11Val u = 1).card = 1 := by
      decide
    rw [hc1]
    norm_num
  have hp_le : ∀ x : ZMod 11, P.real {ω | Y i₀ ω = x} ≤ 2 / 5 := by
    intro x
    rw [hpt_formula x]
    have hle2 : ∀ z : ZMod 11, (S.filter fun u : Fin 5 ↦ nonuniformZMod11Val u = z).card ≤ 2 := by
      decide
    have hcast : ((S.filter fun u : Fin 5 ↦ nonuniformZMod11Val u = x).card : ℝ) ≤ 2 := by
      exact_mod_cast hle2 x
    linarith
  have hp_param : (2 / (2 / 5 : ℝ)) * (((3 ^ 2 : ℕ) : ℝ) / 3) ^ nuExponent < (11 : ℝ) := by
    rw [nuExponent_def]
    obtain ⟨_, hinv⟩ := three_div_pow_three_rpow_neg_logb c3Const_pos (by omega : 1 ≤ 2)
    rw [hinv, c3Const_def]
    norm_num
  exact ⟨by decide, hprob, hind, hident, hp0, hp1, hp_le, hp_param⟩

/-- **Joint non-vacuity and non-triviality witness for `ZMod 11`**: instantiates
`thm_general_three`, `anticoncentration_three_to_eight`, `anticoncentration_nine_to_twentySix`,
`thm_general_ell_power_law`, and `thm_general_ell_power_law_sharp` simultaneously on the concrete
non-uniform i.i.d. distribution `(2 / 5, 1 / 5, 1 / 5, 1 / 5)` on `{0, 1, 2, 3} ⊆ ZMod 11` at
`ℓ = 3`, `ℓ = 4`, and `ℓ = 9`, proving strict contraction below `λ = 2 / 5`. -/
theorem exists_nonuniform_zmod_anticoncentration_witness :
    let P3 := nonuniformZMod11Measure 3
    let Y3 := nonuniformZMod11Var 3
    let P4 := nonuniformZMod11Measure 4
    let Y4 := nonuniformZMod11Var 4
    let P9 := nonuniformZMod11Measure 9
    let Y9 := nonuniformZMod11Var 9
    let lam : ℝ := 2 / 5
    Nat.Prime 11 ∧
      lam ≤ 9 / 10 ∧
      IsProbabilityMeasure P3 ∧
      IsProbabilityMeasure P4 ∧
      IsProbabilityMeasure P9 ∧
      P3.real {ω | Y3 0 ω = 0} = 2 / 5 ∧
      P3.real {ω | Y3 0 ω = 1} = 1 / 5 ∧
      2 / lam < (11 : ℝ) ∧
      2 / (c3Const * lam) < (11 : ℝ) ∧
      sSup (Set.range fun x : ZMod 11 ↦ P3.real {ω | ∑ i : Fin 3, Y3 i ω = x}) ≤
        c3Const * lam ∧
      sSup (Set.range fun x : ZMod 11 ↦ P4.real {ω | ∑ i : Fin 4, Y4 i ω = x}) ≤
        c3Const * lam ∧
      sSup (Set.range fun x : ZMod 11 ↦ P9.real {ω | ∑ i : Fin 9, Y9 i ω = x}) ≤
        c3Const ^ 2 * lam ∧
      sSup (Set.range fun x : ZMod 11 ↦ P9.real {ω | ∑ i : Fin 9, Y9 i ω = x}) ≤
        lam * (3 / (9 : ℝ)) ^ nuExponent ∧
      sSup (Set.range fun x : ZMod 11 ↦ P9.real {ω | ∑ i : Fin 9, Y9 i ω = x}) ≤
        lam * (9 : ℝ) ^ (-nuExponent) ∧
      c3Const ^ 2 * lam < lam := by
  dsimp only
  obtain ⟨hp11, hP3, hind3, hident3, h0, h1, hle3, _⟩ :=
    nonuniformZMod11_properties (ℓ := 3) (by decide)
  obtain ⟨_, hP4, hind4, hident4, _, _, hle4, _⟩ :=
    nonuniformZMod11_properties (ℓ := 4) (by decide)
  obtain ⟨_, hP9, hind9, hident9, _, _, hle9, hp_pow⟩ :=
    nonuniformZMod11_properties (ℓ := 9) (by decide)
  let _ : Fact (Nat.Prime 11) := ⟨hp11⟩
  let _ : IsProbabilityMeasure (nonuniformZMod11Measure 3) := hP3
  let _ : IsProbabilityMeasure (nonuniformZMod11Measure 4) := hP4
  let _ : IsProbabilityMeasure (nonuniformZMod11Measure 9) := hP9
  have hlam : (2 / 5 : ℝ) ≤ 9 / 10 := by norm_num
  have hp3 : 2 / (2 / 5 : ℝ) < (11 : ℝ) := by norm_num
  have hp9 : 2 / (c3Const * (2 / 5 : ℝ)) < (11 : ℝ) := by
    rw [c3Const_def]
    norm_num
  have hsup3 :
      sSup (Set.range fun x : ZMod 11 ↦
        (nonuniformZMod11Measure 3).real {ω | ∑ i : Fin 3, nonuniformZMod11Var 3 i ω = x}) ≤
        c3Const * (2 / 5) :=
    thm_general_three hlam hp3 hind3 hident3 hle3
  have hsup4 :
      sSup (Set.range fun x : ZMod 11 ↦
        (nonuniformZMod11Measure 4).real {ω | ∑ i : Fin 4, nonuniformZMod11Var 4 i ω = x}) ≤
        c3Const * (2 / 5) :=
    anticoncentration_three_to_eight hlam hp3 (by decide) (by decide) hind4 hident4 hle4
  have hsup9_a :
      sSup (Set.range fun x : ZMod 11 ↦
        (nonuniformZMod11Measure 9).real {ω | ∑ i : Fin 9, nonuniformZMod11Var 9 i ω = x}) ≤
        c3Const ^ 2 * (2 / 5) :=
    anticoncentration_nine_to_twentySix hlam hp9 (by decide) (by decide) hind9 hident9 hle9
  have hp_pow9 : (2 / (2 / 5 : ℝ)) * ((9 : ℝ) / 3) ^ nuExponent < (11 : ℝ) := by
    simpa using hp_pow
  have hsup9_pow :
      sSup (Set.range fun x : ZMod 11 ↦
        (nonuniformZMod11Measure 9).real {ω | ∑ i : Fin 9, nonuniformZMod11Var 9 i ω = x}) ≤
        (2 / 5 : ℝ) * (3 / (9 : ℝ)) ^ nuExponent :=
    thm_general_ell_power_law hlam (k₀ := 2) rfl hp_pow9 le_rfl hind9 hident9 hle9
  have hsup9_sharp :
      sSup (Set.range fun x : ZMod 11 ↦
        (nonuniformZMod11Measure 9).real {ω | ∑ i : Fin 9, nonuniformZMod11Var 9 i ω = x}) ≤
        (2 / 5 : ℝ) * (9 : ℝ) ^ (-nuExponent) :=
    thm_general_ell_power_law_sharp hlam (k₀ := 2) (by decide) rfl hp_pow9 le_rfl hind9
      hident9 hle9
  have hstrict : c3Const ^ 2 * (2 / 5 : ℝ) < 2 / 5 := by
    rw [c3Const_def]
    norm_num
  exact ⟨hp11, hlam, hP3, hP4, hP9, h0, h1, hp3, hp9,
    hsup3, hsup4, hsup9_a, hsup9_pow, hsup9_sharp, hstrict⟩

end Papers.arxiv_2602_16595

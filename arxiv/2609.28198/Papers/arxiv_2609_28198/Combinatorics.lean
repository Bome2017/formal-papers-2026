module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian E. Häggblom, "Gaussian
   Critical-Threshold Instability in Real Phase Retrieval", arXiv:2609.28198,
   https://arxiv.org/abs/2609.28198. Original paper copyright (c) 2026 Christian E. Häggblom,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2609_28198.Defs

import PaperLib.Probability.RandomMatrix.GaussianMatrixGram
import PaperLib.Probability.RandomMatrix.InverseWishartMoments
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Probability.Distributions.Wishart.Inverse.Moments

/-!
# Combinatorial Overlap Decomposition, Tails, and Inverse-Wishart Trace Concentration

This module formalizes the combinatorial and second-moment foundations of Christian E. Häggblom,
"Gaussian Critical-Threshold Instability in Real Phase Retrieval" (`arXiv:2609.28198`), covering
Sections 4–5, Section 7, Section 9.3 (Lemma on inverse-Wishart trace concentration), and
Appendices C–D. All proofs use standard Lean axioms.

## Main declarations

* Counting, exchangeability, and overlap decomposition (Sections 4–5):
  `card_powersetCard_diff_eq`, `sum_overlapCount_eq_K_M`, `sum_overlapCount_Icc_eq`,
  `measureReal_badMinorEvent_eq`, `integral_condBadCompletionProb_eq_singleMinorProb`,
  `measureReal_badMinorEvent_inter_eq_pairOverlapProb`, `badMinorCount_le_K_M`,
  `integrable_badMinorCount`, `memLp_two_badMinorCount`, `integral_badMinorCount_eq`,
  `integral_badMinorCount_sq_eq`, `variance_badMinorCount_le`.
* Central binomial bounds, hypergeometric overlap tails (Appendix D), and overlap summation
  (Section 7): `K_M_bounds`, `tendsto_log_sqrt_mul_K_M_div`, `hypergeometric_overlap_chernoff`,
  `tendsto_noncentral_weighted_overlap_sum`, `overlap_summation_main`,
  `overlap_summation_s1_negligible`, `tendsto_overlap_s1_subexp`.
* Inverse-Wishart trace concentration (Section 9.3 and Appendix C):
  `inverse_wishart_trace_concentration`.
-/

public section

open scoped ENNReal Matrix Real
open Filter MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability Topology

namespace Papers.arxiv_2609_28198

/-! ### Part 1: Counting, Exchangeability, and Overlap Decomposition (Sections 4–5) -/

section CountingAndOverlap

/-- Two `M`-subsets of `Fin (2M - 1)` (`1 ≤ M`) satisfy `|T \ U| < M`. -/
private theorem card_sdiff_lt_of_card_eq {M : ℕ} (hM : 1 ≤ M)
    {T U : Finset (Fin (2 * M - 1))} (hT : T.card = M) (hU : U.card = M) :
    (T \ U).card < M := by
  have h1 := Finset.card_sdiff_add_card_inter T U
  have h2 := Finset.card_sdiff_add_card_inter U T
  rw [Finset.inter_comm] at h2
  have hle : (U \ T).card ≤ Tᶜ.card := Finset.card_le_card fun x hx ↦
    Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2
  have hTc : Tᶜ.card = M - 1 := by rw [Finset.card_compl, Fintype.card_fin, hT]; omega
  omega

/-- For any `M`-subset `T ⊆ Fin (2M - 1)` (`1 ≤ M`), the number of `M`-subsets `U` with
`|T \ U| = s` equals `overlapCount M s = C(M, s) * C(M - 1, s)`. -/
theorem card_powersetCard_diff_eq {M : ℕ} (hM : 1 ≤ M) (T : Finset (Fin (2 * M - 1)))
    (hT : T.card = M) (s : ℕ) :
    (((Finset.univ : Finset (Fin (2 * M - 1))).powersetCard M).filter
      (fun U ↦ (T \ U).card = s)).card = overlapCount M s := by
  have hTc : Tᶜ.card = M - 1 := by rw [Finset.card_compl, Fintype.card_fin, hT]; omega
  have hcard :
      (((Finset.univ : Finset (Fin (2 * M - 1))).powersetCard M).filter
        (fun U ↦ (T \ U).card = s)).card =
        (T.powersetCard s ×ˢ Tᶜ.powersetCard s).card := by
    refine Finset.card_bij (fun U _ ↦ (T \ U, U \ T)) ?_ ?_ ?_
    · intro U hU
      rcases Finset.mem_filter.mp hU with ⟨hU_mem, hdiff⟩
      have hU_card : U.card = M := (Finset.mem_powersetCard.mp hU_mem).2
      have hUT : (U \ T).card = s := by
        have h1 := Finset.card_sdiff_add_card_inter T U
        have h2 := Finset.card_sdiff_add_card_inter U T
        rw [Finset.inter_comm] at h2; omega
      refine Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset, hdiff⟩,
        Finset.mem_powersetCard.mpr ⟨fun x hx ↦ Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2,
          hUT⟩⟩
    · intro U₁ _ U₂ _ heq
      have h1 : T \ U₁ = T \ U₂ := congrArg Prod.fst heq
      have h2 : U₁ \ T = U₂ \ T := congrArg Prod.snd heq
      ext x
      by_cases hx : x ∈ T
      · have hmem : ∀ U, x ∉ U ↔ x ∈ T \ U := fun U ↦ by simp [hx]
        rw [← not_iff_not, hmem U₁, hmem U₂, h1]
      · have hmem : ∀ U, x ∈ U ↔ x ∈ U \ T := fun U ↦ by simp [hx]
        rw [hmem U₁, hmem U₂, h2]
    · rintro ⟨A, B⟩ hAB
      rcases Finset.mem_product.mp hAB with ⟨hA, hB⟩
      rcases Finset.mem_powersetCard.mp hA with ⟨hAT, hAcard⟩
      rcases Finset.mem_powersetCard.mp hB with ⟨hBTc, hBcard⟩
      have hdisj : Disjoint (T \ A) B := by
        rw [Finset.disjoint_left]
        intro x hx hxB
        exact (Finset.mem_compl.mp (hBTc hxB)) (Finset.mem_sdiff.mp hx).1
      have hsle : s ≤ M := by have := Finset.card_le_card hAT; omega
      have hdiff1 : T \ ((T \ A) ∪ B) = A := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_union, not_or, not_and, not_not]
        exact ⟨fun ⟨hxT, h1, _⟩ ↦ h1 hxT, fun hxA ↦
          ⟨hAT hxA, fun _ ↦ hxA, fun hxB ↦ (Finset.mem_compl.mp (hBTc hxB)) (hAT hxA)⟩⟩
      have hdiff2 : ((T \ A) ∪ B) \ T = B := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_union]
        exact ⟨fun ⟨hx, hxT⟩ ↦ hx.elim (fun h ↦ False.elim (hxT h.1)) id,
          fun hxB ↦ ⟨Or.inr hxB, Finset.mem_compl.mp (hBTc hxB)⟩⟩
      refine ⟨(T \ A) ∪ B, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, ?_⟩, by rw [hdiff1, hAcard]⟩, Prod.ext hdiff1 hdiff2⟩
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_sdiff_of_subset hAT, hT, hAcard, hBcard]
      omega
  rw [hcard, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard, hT, hTc,
    overlapCount_def]

/-- Vandermonde identity for the overlap counts: `∑_{s=0}^{M-1} a_s = K_M` for `1 ≤ M`. -/
theorem sum_overlapCount_eq_K_M {M : ℕ} (hM : 1 ≤ M) :
    ∑ s ∈ Finset.range M, overlapCount M s = K_M M := by
  let emb : Fin M ↪ Fin (2 * M - 1) :=
    ⟨Fin.castLE (by omega), Fin.castLE_injective (by omega)⟩
  let T : Finset (Fin (2 * M - 1)) := Finset.univ.map emb
  have hT : T.card = M := by simp [T]
  let P := (Finset.univ : Finset (Fin (2 * M - 1))).powersetCard M
  have hsum := Finset.card_eq_sum_card_fiberwise (f := fun U ↦ (T \ U).card) (s := P)
    (t := Finset.range M) fun U hU ↦
      Finset.mem_range.mpr (card_sdiff_lt_of_card_eq hM hT (Finset.mem_powersetCard.mp hU).2)
  have hPcard : P.card = K_M M := by simp [P, Finset.card_powersetCard, K_M_def]
  rw [hPcard] at hsum
  rw [hsum]
  exact Finset.sum_congr rfl fun s _ ↦ (card_powersetCard_diff_eq hM T hT s).symm

/-- Nonzero-overlap sum: `∑_{s=1}^{M-1} a_s = K_M - 1` for `1 ≤ M`. -/
theorem sum_overlapCount_Icc_eq {M : ℕ} (hM : 1 ≤ M) :
    ∑ s ∈ Finset.Icc 1 (M - 1), overlapCount M s = K_M M - 1 := by
  have hrange : Finset.range M = insert 0 (Finset.Icc 1 (M - 1)) := by
    ext s; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have hsum := sum_overlapCount_eq_K_M hM
  rw [hrange, Finset.sum_insert (by simp : (0 : ℕ) ∉ Finset.Icc 1 (M - 1))] at hsum
  have ha0 : overlapCount M 0 = 1 := by simp [overlapCount_def]
  omega

/-- Extracting rows along any injection `f : Fin k ↪ Fin m` preserves the standard Gaussian
matrix law. -/
private theorem measurePreserving_submatrix_stdGaussianMatrix {m k n : ℕ} (f : Fin k ↪ Fin m) :
    MeasurePreserving (fun G : Matrix (Fin m) (Fin n) ℝ ↦ G.submatrix f id)
      (stdGaussianMatrix m n) (stdGaussianMatrix k n) := by
  let Q : Matrix (Fin m) (Fin k) ℝ := Matrix.of fun i j ↦ if i = f j then (1 : ℝ) else 0
  have hQ : Qᵀ * Q = 1 := by
    ext j₁ j₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Q, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (f j₁)]
    · by_cases h : j₁ = j₂
      · subst h; simp
      · simp [h, show f j₁ ≠ f j₂ from fun heq ↦ h (f.injective heq)]
    · intro i _ hi; simp [hi]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hmap : (fun G : Matrix (Fin m) (Fin n) ℝ ↦ Qᵀ * G) =
      fun G : Matrix (Fin m) (Fin n) ℝ ↦ G.submatrix f id := by
    ext G j l
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Q, Matrix.of_apply,
      Matrix.submatrix_apply, id_eq]
    rw [Finset.sum_eq_single (f j)]
    · simp
    · intro i _ hi; simp [hi]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  simpa only [hmap] using measurePreserving_transpose_mul_stdGaussianMatrix (n := n) hQ

/-- Disjoint-range injectivity criterion for `Fin.addCases`. -/
private theorem fin_addCases_injective {a b : ℕ} {α : Type*} {f : Fin a → α} {g : Fin b → α}
    (hf : Function.Injective f) (hg : Function.Injective g) (hdisj : ∀ i j, f i ≠ g j) :
    Function.Injective (Fin.addCases f g) := by
  intro x y hxy
  refine Fin.addCases (fun i₁ ↦ ?_) (fun j₁ ↦ ?_) x hxy
  · refine Fin.addCases (fun i₂ ↦ ?_) (fun j₂ ↦ ?_) y
    · intro h; simp only [Fin.addCases_left] at h; exact congrArg (Fin.castAdd b) (hf h)
    · intro h; simp only [Fin.addCases_left, Fin.addCases_right] at h
      exact False.elim (hdisj i₁ j₂ h)
  · refine Fin.addCases (fun i₂ ↦ ?_) (fun j₂ ↦ ?_) y
    · intro h; simp only [Fin.addCases_left, Fin.addCases_right] at h
      exact False.elim (hdisj i₂ j₁ h.symm)
    · intro h; simp only [Fin.addCases_right] at h; exact congrArg (Fin.natAdd a) (hg h)

/-- By row exchangeability, every `M`-row minor bad event `E_T(t)` has probability
`singleMinorProb M t`. -/
theorem measureReal_badMinorEvent_eq {M : ℕ} (T : Finset (Fin (2 * M - 1)))
    (hT : T.card = M) (t : ℝ) :
    (stdGaussianMatrix (2 * M - 1) M).real (badMinorEvent T t) = singleMinorProb M t := by
  let f : Fin M ↪ Fin (2 * M - 1) := (T.orderEmbOfFin hT).toEmbedding
  have hmp := measurePreserving_submatrix_stdGaussianMatrix (n := M) f
  let S : Set (Matrix (Fin M) (Fin M) ℝ) := {B | sigmaMin B ≤ t / Real.sqrt (M : ℝ)}
  have hS : MeasurableSet S := measurableSet_le measurable_sigmaMin measurable_const
  have hpre : badMinorEvent T t = (fun G : Matrix (Fin (2 * M - 1)) (Fin M) ℝ ↦
      G.submatrix f id) ⁻¹' S := by
    ext A
    simp only [mem_badMinorEvent, Set.mem_preimage, Set.mem_ofPred_eq, S]
    have hsub : A.submatrix f id = rowSubmatrixFin A T hT := by rw [rowSubmatrixFin_def]; rfl
    rw [hsub, sigmaMin_rowSubmatrixFin_eq A T hT]
  rw [singleMinorProb_def, Measure.real_def, Measure.real_def, hpre,
    hmp.measure_preimage hS.nullMeasurableSet]

/-- Law of total probability for conditional bad-completion probabilities:
`E_C[q_C(t)] = p_M(t)` for `s ≤ M`. -/
theorem integral_condBadCompletionProb_eq_singleMinorProb {M s : ℕ} (hs : s ≤ M) (t : ℝ) :
    ∫ C, condBadCompletionProb (M := M) (s := s) C t ∂(stdGaussianMatrix (M - s) M) =
      singleMinorProb M t := by
  have hadd : M - s + s = M := Nat.sub_add_cancel hs
  let μ₁ := stdGaussianMatrix (M - s) M
  let μ₂ := stdGaussianMatrix s M
  let S : Set (Matrix (Fin (M - s)) (Fin M) ℝ × Matrix (Fin s) (Fin M) ℝ) :=
    {p | sigmaMin (vertStack p.1 p.2) ≤ t / Real.sqrt (M : ℝ)}
  have hS : MeasurableSet S :=
    measurableSet_le (measurable_sigmaMin.comp measurable_vertStack) measurable_const
  have hmp := (measurePreserving_splitRows_stdGaussianMatrix (M - s) s M).comp
    (measurePreserving_submatrix_stdGaussianMatrix (n := M) (finCongr hadd).toEmbedding)
  have hpre : (fun G : Matrix (Fin M) (Fin M) ℝ ↦
      ((G.submatrix (finCongr hadd) id).submatrix (Fin.castAdd s) id,
        (G.submatrix (finCongr hadd) id).submatrix (Fin.natAdd (M - s)) id)) ⁻¹' S =
      {G : Matrix (Fin M) (Fin M) ℝ | sigmaMin G ≤ t / Real.sqrt (M : ℝ)} := by
    ext G
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, S]
    have hstack : vertStack ((G.submatrix (finCongr hadd) id).submatrix (Fin.castAdd s) id)
        ((G.submatrix (finCongr hadd) id).submatrix (Fin.natAdd (M - s)) id) =
        G.submatrix (finCongr hadd) id := by
      ext i j; refine Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) i
    rw [hstack, sigmaMin_submatrix_equiv G (finCongr hadd)]
  have hmeas_eq : (μ₁.prod μ₂) S =
      (stdGaussianMatrix M M) {G | sigmaMin G ≤ t / Real.sqrt (M : ℝ)} := by
    rw [← hpre]; exact (hmp.measure_preimage hS.nullMeasurableSet).symm
  have hlint : ∫⁻ C, μ₂ (Prod.mk C ⁻¹' S) ∂μ₁ =
      ∫⁻ C, ENNReal.ofReal (condBadCompletionProb (M := M) (s := s) C t) ∂μ₁ := by
    refine lintegral_congr fun C ↦ ?_
    rw [condBadCompletionProb_def, Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rfl
  rw [singleMinorProb_def, Measure.real_def, ← hmeas_eq, Measure.prod_apply hS, hlint]
  exact integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun C ↦ condBadCompletionProb_nonneg C t)
    (measurable_condBadCompletionProb M s t).aestronglyMeasurable

/-- Pair-overlap factorization: for `M`-subsets `T, U ⊆ Fin (2M - 1)` with `|T \ U| = s`,
`P(E_T(t) ∩ E_U(t)) = q_{M, s}(t) = E_C[q_C(t)^2]`. -/
theorem measureReal_badMinorEvent_inter_eq_pairOverlapProb {M : ℕ}
    {T U : Finset (Fin (2 * M - 1))} (hT : T.card = M) (hU : U.card = M)
    {s : ℕ} (hs : (T \ U).card = s) (t : ℝ) :
    (stdGaussianMatrix (2 * M - 1) M).real (badMinorEvent T t ∩ badMinorEvent U t) =
      pairOverlapProb M s t := by
  have hs_le : s ≤ M := by have := Finset.card_sdiff_add_card_inter T U; omega
  have hm_card : (T ∩ U).card = M - s := by
    have := Finset.card_sdiff_add_card_inter T U; omega
  have hUT_card : (U \ T).card = s := by
    have h1 := Finset.card_sdiff_add_card_inter T U
    have h2 := Finset.card_sdiff_add_card_inter U T
    rw [Finset.inter_comm] at h2; omega
  let eTU := (T ∩ U).orderEmbOfFin hm_card
  let eTsU := (T \ U).orderEmbOfFin hs
  let eUsT := (U \ T).orderEmbOfFin hUT_card
  have hdisj_TU_TsU : ∀ i j, eTU i ≠ eTsU j := fun i j h ↦ by
    have h1 := Finset.orderEmbOfFin_mem _ hm_card i
    have h2 := Finset.orderEmbOfFin_mem _ hs j
    rw [← h] at h2; exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hdisj_TU_UsT : ∀ i k, eTU i ≠ eUsT k := fun i k h ↦ by
    have h1 := Finset.orderEmbOfFin_mem _ hm_card i
    have h2 := Finset.orderEmbOfFin_mem _ hUT_card k
    rw [← h] at h2; exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1
  have hdisj_TsU_UsT : ∀ j k, eTsU j ≠ eUsT k := fun j k h ↦ by
    have h1 := Finset.orderEmbOfFin_mem _ hs j
    have h2 := Finset.orderEmbOfFin_mem _ hUT_card k
    rw [h] at h1; exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  let fR : Fin (s + s) → Fin (2 * M - 1) := Fin.addCases (fun j ↦ eTsU j) (fun k ↦ eUsT k)
  have hfR_inj : Function.Injective fR :=
    fin_addCases_injective eTsU.injective eUsT.injective hdisj_TsU_UsT
  let fFun : Fin ((M - s) + (s + s)) → Fin (2 * M - 1) := Fin.addCases (fun i ↦ eTU i) fR
  have hf_inj : Function.Injective fFun :=
    fin_addCases_injective eTU.injective hfR_inj fun i j ↦
      Fin.addCases
        (fun j₁ ↦ by simp only [fR, Fin.addCases_left]; exact hdisj_TU_TsU i j₁)
        (fun k₁ ↦ by simp only [fR, Fin.addCases_right]; exact hdisj_TU_UsT i k₁) j
  let f : Fin ((M - s) + (s + s)) ↪ Fin (2 * M - 1) := ⟨fFun, hf_inj⟩
  let μC := stdGaussianMatrix (M - s) M
  let μs := stdGaussianMatrix s M
  have hmp :=
    (((MeasurePreserving.id μC).prod (measurePreserving_splitRows_stdGaussianMatrix s s M)).comp
      (measurePreserving_splitRows_stdGaussianMatrix (M - s) (s + s) M)).comp
    (measurePreserving_submatrix_stdGaussianMatrix (n := M) f)
  let E : Set (Matrix (Fin (M - s)) (Fin M) ℝ ×
      (Matrix (Fin s) (Fin M) ℝ × Matrix (Fin s) (Fin M) ℝ)) :=
    {p | sigmaMin (vertStack p.1 p.2.1) ≤ t / Real.sqrt (M : ℝ) ∧
      sigmaMin (vertStack p.1 p.2.2) ≤ t / Real.sqrt (M : ℝ)}
  have hE : MeasurableSet E :=
    (measurableSet_le (measurable_sigmaMin.comp
      (measurable_vertStack.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))))
      measurable_const).inter
    (measurableSet_le (measurable_sigmaMin.comp
      (measurable_vertStack.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))))
      measurable_const)
  let eTFun : Fin (M - s + s) → T := Fin.addCases
    (fun i ↦ ⟨eTU i, (Finset.mem_inter.mp (Finset.orderEmbOfFin_mem _ hm_card i)).1⟩)
    (fun j ↦ ⟨eTsU j, (Finset.mem_sdiff.mp (Finset.orderEmbOfFin_mem _ hs j)).1⟩)
  have heT_inj : Function.Injective eTFun := fin_addCases_injective
    (fun _ _ h ↦ eTU.injective (Subtype.mk.inj h))
    (fun _ _ h ↦ eTsU.injective (Subtype.mk.inj h))
    (fun i j h ↦ hdisj_TU_TsU i j (Subtype.mk.inj h))
  let eT : Fin (M - s + s) ≃ T := Equiv.ofBijective eTFun
    ((Fintype.bijective_iff_injective_and_card eTFun).mpr
      ⟨heT_inj, by simp [Fintype.card_coe, hT]; omega⟩)
  let eUFun : Fin (M - s + s) → U := Fin.addCases
    (fun i ↦ ⟨eTU i, (Finset.mem_inter.mp (Finset.orderEmbOfFin_mem _ hm_card i)).2⟩)
    (fun k ↦ ⟨eUsT k, (Finset.mem_sdiff.mp (Finset.orderEmbOfFin_mem _ hUT_card k)).1⟩)
  have heU_inj : Function.Injective eUFun := fin_addCases_injective
    (fun _ _ h ↦ eTU.injective (Subtype.mk.inj h))
    (fun _ _ h ↦ eUsT.injective (Subtype.mk.inj h))
    (fun i k h ↦ hdisj_TU_UsT i k (Subtype.mk.inj h))
  let eU : Fin (M - s + s) ≃ U := Equiv.ofBijective eUFun
    ((Fintype.bijective_iff_injective_and_card eUFun).mpr
      ⟨heU_inj, by simp [Fintype.card_coe, hU]; omega⟩)
  have hpre : badMinorEvent T t ∩ badMinorEvent U t =
      ((Prod.map id (fun G : Matrix (Fin (s + s)) (Fin M) ℝ ↦
        (G.submatrix (Fin.castAdd s) id, G.submatrix (Fin.natAdd s) id)) ∘
      (fun G : Matrix (Fin ((M - s) + (s + s))) (Fin M) ℝ ↦
        (G.submatrix (Fin.castAdd (s + s)) id, G.submatrix (Fin.natAdd (M - s)) id))) ∘
      (fun A : Matrix (Fin (2 * M - 1)) (Fin M) ℝ ↦ A.submatrix f id)) ⁻¹' E := by
    ext A
    simp only [Set.mem_inter_iff, mem_badMinorEvent, Set.mem_preimage, Function.comp_apply,
      Prod.map_apply, id_eq, Set.mem_ofPred_eq, E]
    have hT_eq : vertStack ((A.submatrix f id).submatrix (Fin.castAdd (s + s)) id)
        (((A.submatrix f id).submatrix (Fin.natAdd (M - s)) id).submatrix (Fin.castAdd s) id) =
        (rowSubmatrix A T).submatrix eT id := by
      ext i j
      refine Fin.addCases (fun i₁ ↦ ?_) (fun j₁ ↦ ?_) i
      · simp only [vertStack_castAdd, Matrix.submatrix_apply, id_eq, rowSubmatrix_apply,
          eT, Equiv.ofBijective_apply, eTFun, f, Function.Embedding.coeFn_mk, fFun,
          Fin.addCases_left]
      · simp only [vertStack_natAdd, Matrix.submatrix_apply, id_eq, rowSubmatrix_apply,
          eT, Equiv.ofBijective_apply, eTFun, f, Function.Embedding.coeFn_mk, fFun, fR,
          Fin.addCases_right, Fin.addCases_left]
    have hU_eq : vertStack ((A.submatrix f id).submatrix (Fin.castAdd (s + s)) id)
        (((A.submatrix f id).submatrix (Fin.natAdd (M - s)) id).submatrix (Fin.natAdd s) id) =
        (rowSubmatrix A U).submatrix eU id := by
      ext i j
      refine Fin.addCases (fun i₁ ↦ ?_) (fun k₁ ↦ ?_) i
      · simp only [vertStack_castAdd, Matrix.submatrix_apply, id_eq, rowSubmatrix_apply,
          eU, Equiv.ofBijective_apply, eUFun, f, Function.Embedding.coeFn_mk, fFun,
          Fin.addCases_left]
      · simp only [vertStack_natAdd, Matrix.submatrix_apply, id_eq, rowSubmatrix_apply,
          eU, Equiv.ofBijective_apply, eUFun, f, Function.Embedding.coeFn_mk, fFun, fR,
          Fin.addCases_right]
    rw [hT_eq, hU_eq, sigmaMin_submatrix_equiv (rowSubmatrix A T) eT,
      sigmaMin_submatrix_equiv (rowSubmatrix A U) eU]
  have hlint : ∫⁻ C, (μs.prod μs) (Prod.mk C ⁻¹' E) ∂μC =
      ∫⁻ C, ENNReal.ofReal ((condBadCompletionProb (M := M) (s := s) C t) ^ 2) ∂μC := by
    refine lintegral_congr fun C ↦ ?_
    let S_C : Set (Matrix (Fin s) (Fin M) ℝ) :=
      {G | sigmaMin (vertStack C G) ≤ t / Real.sqrt (M : ℝ)}
    have hsec : Prod.mk C ⁻¹' E = S_C ×ˢ S_C := rfl
    rw [hsec, Measure.prod_prod, condBadCompletionProb_def, Measure.real_def, sq,
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [Measure.real_def, hpre, hmp.measure_preimage hE.nullMeasurableSet,
    Measure.prod_apply hE, hlint, pairOverlapProb_def]
  exact (integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun C ↦ sq_nonneg _)
    ((measurable_condBadCompletionProb M s t).pow_const 2).aestronglyMeasurable).symm

/-- `badMinorCount M t` is bounded above by `K_M M`. -/
theorem badMinorCount_le_K_M (M : ℕ) (t : ℝ) (A : Matrix (Fin (2 * M - 1)) (Fin M) ℝ) :
    badMinorCount M t A ≤ (K_M M : ℝ) := by
  rw [badMinorCount_def]
  calc
    ∑ T ∈ (Finset.univ : Finset (Fin (2 * M - 1))).powersetCard M,
        (badMinorEvent T t).indicator (fun _ ↦ (1 : ℝ)) A
      ≤ ∑ _T ∈ (Finset.univ : Finset (Fin (2 * M - 1))).powersetCard M, (1 : ℝ) :=
        Finset.sum_le_sum fun T _ ↦ by
          by_cases hA : A ∈ badMinorEvent T t <;> simp [hA]
    _ = (K_M M : ℝ) := by simp [Finset.card_powersetCard, K_M_def]

/-- `badMinorCount M t` is square-integrable under `stdGaussianMatrix (2 * M - 1) M`. -/
theorem memLp_two_badMinorCount (M : ℕ) (t : ℝ) :
    MemLp (badMinorCount M t) 2 (stdGaussianMatrix (2 * M - 1) M) :=
  MemLp.of_bound (measurable_badMinorCount M t).aestronglyMeasurable (K_M M : ℝ) <|
    Filter.Eventually.of_forall fun A ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (badMinorCount_nonneg M t A)]
      exact badMinorCount_le_K_M M t A

/-- `badMinorCount M t` is integrable under `stdGaussianMatrix (2 * M - 1) M`. -/
theorem integrable_badMinorCount (M : ℕ) (t : ℝ) :
    Integrable (badMinorCount M t) (stdGaussianMatrix (2 * M - 1) M) :=
  (memLp_two_badMinorCount M t).integrable one_le_two

/-- First moment of the bad-minor count: `E[Z_t] = K_M * p_M(t)`. -/
theorem integral_badMinorCount_eq (M : ℕ) (t : ℝ) :
    ∫ A, badMinorCount M t A ∂(stdGaussianMatrix (2 * M - 1) M) =
      (K_M M : ℝ) * singleMinorProb M t := by
  have hfun : badMinorCount M t = fun A ↦
      ∑ T ∈ (Finset.univ : Finset (Fin (2 * M - 1))).powersetCard M,
        (badMinorEvent T t).indicator (fun _ ↦ (1 : ℝ)) A := by
    ext A; exact badMinorCount_def M t A
  rw [hfun, integral_finsetSum _ fun T _ ↦
    (integrable_const (1 : ℝ)).indicator (measurableSet_badMinorEvent T t)]
  calc
    ∑ T ∈ (Finset.univ : Finset (Fin (2 * M - 1))).powersetCard M,
        ∫ A, (badMinorEvent T t).indicator (fun _ ↦ (1 : ℝ)) A
          ∂(stdGaussianMatrix (2 * M - 1) M)
      = ∑ _T ∈ (Finset.univ : Finset (Fin (2 * M - 1))).powersetCard M, singleMinorProb M t := by
        refine Finset.sum_congr rfl fun T hT ↦ ?_
        rw [integral_indicator_const (1 : ℝ) (measurableSet_badMinorEvent T t),
          smul_eq_mul, mul_one]
        exact measureReal_badMinorEvent_eq T (Finset.mem_powersetCard.mp hT).2 t
    _ = (K_M M : ℝ) * singleMinorProb M t := by simp [Finset.card_powersetCard, K_M_def]

/-- Second-moment overlap decomposition:
`E[Z_t^2] = K_M * p_M(t) + K_M * ∑_{s=1}^{M-1} a_s * q_{M, s}(t)`. -/
theorem integral_badMinorCount_sq_eq {M : ℕ} (hM : 1 ≤ M) (t : ℝ) :
    ∫ A, (badMinorCount M t A) ^ 2 ∂(stdGaussianMatrix (2 * M - 1) M) =
      (K_M M : ℝ) * singleMinorProb M t +
        (K_M M : ℝ) * ∑ s ∈ Finset.Icc 1 (M - 1),
          (overlapCount M s : ℝ) * pairOverlapProb M s t := by
  let P := (Finset.univ : Finset (Fin (2 * M - 1))).powersetCard M
  let μ := stdGaussianMatrix (2 * M - 1) M
  have hsq : (fun A ↦ (badMinorCount M t A) ^ 2) = fun A ↦
      ∑ T ∈ P, ∑ U ∈ P, (badMinorEvent T t ∩ badMinorEvent U t).indicator (fun _ ↦ (1 : ℝ)) A := by
    ext A
    rw [badMinorCount_def, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun U _ ↦ ?_
    by_cases hT : A ∈ badMinorEvent T t <;> by_cases hU : A ∈ badMinorEvent U t <;> simp [hT, hU]
  rw [hsq, integral_finsetSum _ fun T _ ↦ integrable_finsetSum P fun U _ ↦
    (integrable_const (1 : ℝ)).indicator
      ((measurableSet_badMinorEvent T t).inter (measurableSet_badMinorEvent U t))]
  have hinner : ∀ T ∈ P,
      ∫ A, (∑ U ∈ P,
        (badMinorEvent T t ∩ badMinorEvent U t).indicator (fun _ ↦ (1 : ℝ)) A) ∂μ =
        singleMinorProb M t +
          ∑ s ∈ Finset.Icc 1 (M - 1), (overlapCount M s : ℝ) * pairOverlapProb M s t := by
    intro T hT
    have hTcard : T.card = M := (Finset.mem_powersetCard.mp hT).2
    rw [integral_finsetSum _ fun U _ ↦ (integrable_const (1 : ℝ)).indicator
      ((measurableSet_badMinorEvent T t).inter (measurableSet_badMinorEvent U t))]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun U ↦ (T \ U).card) (t := Finset.range M)
      fun U hU ↦ Finset.mem_range.mpr
        (card_sdiff_lt_of_card_eq hM hTcard (Finset.mem_powersetCard.mp hU).2)]
    have hrange : Finset.range M = insert 0 (Finset.Icc 1 (M - 1)) := by
      ext s; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hrange, Finset.sum_insert (by simp : (0 : ℕ) ∉ Finset.Icc 1 (M - 1))]
    congr 1
    · have hfib0 : P.filter (fun U ↦ (T \ U).card = 0) = {T} := by
        ext U
        simp only [Finset.mem_filter, Finset.mem_singleton, Finset.card_eq_zero,
          Finset.sdiff_eq_empty_iff_subset]
        exact ⟨fun ⟨hU, hTU⟩ ↦ (Finset.eq_of_subset_of_card_le hTU
          (by rw [(Finset.mem_powersetCard.mp hU).2, hTcard])).symm,
          fun h ↦ h.symm ▸ ⟨hT, Finset.Subset.refl T⟩⟩
      rw [hfib0, Finset.sum_singleton, Set.inter_self,
        integral_indicator_const (1 : ℝ) (measurableSet_badMinorEvent T t), smul_eq_mul, mul_one]
      exact measureReal_badMinorEvent_eq T hTcard t
    · refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hconst : ∀ U ∈ P.filter (fun U ↦ (T \ U).card = s),
          ∫ A, (badMinorEvent T t ∩ badMinorEvent U t).indicator (fun _ ↦ (1 : ℝ)) A ∂μ =
            pairOverlapProb M s t := by
        intro U hU
        rcases Finset.mem_filter.mp hU with ⟨hUP, hsU⟩
        rw [integral_indicator_const (1 : ℝ)
          ((measurableSet_badMinorEvent T t).inter (measurableSet_badMinorEvent U t)),
          smul_eq_mul, mul_one]
        exact measureReal_badMinorEvent_inter_eq_pairOverlapProb hTcard
          (Finset.mem_powersetCard.mp hUP).2 hsU t
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
        card_powersetCard_diff_eq hM T hTcard s]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, mul_add]
  have hPcard : (P.card : ℝ) = (K_M M : ℝ) := by simp [P, Finset.card_powersetCard, K_M_def]
  rw [hPcard]

/-- Variance profile bound:
`Var(Z_t) ≤ K_M * p_M(t) + K_M * ∑_{s=1}^{M-1} a_s * (q_{M, s}(t) - p_M(t)^2)`. -/
theorem variance_badMinorCount_le {M : ℕ} (hM : 1 ≤ M) (t : ℝ) :
    ProbabilityTheory.variance (badMinorCount M t) (stdGaussianMatrix (2 * M - 1) M) ≤
      (K_M M : ℝ) * singleMinorProb M t +
        (K_M M : ℝ) * ∑ s ∈ Finset.Icc 1 (M - 1),
          (overlapCount M s : ℝ) * (pairOverlapProb M s t - (singleMinorProb M t) ^ 2) := by
  rw [ProbabilityTheory.variance_eq_sub (memLp_two_badMinorCount M t)]
  simp only [Pi.pow_apply]
  rw [integral_badMinorCount_sq_eq hM t, integral_badMinorCount_eq M t]
  have hsum_a : ∑ s ∈ Finset.Icc 1 (M - 1), (overlapCount M s : ℝ) = (K_M M : ℝ) - 1 := by
    have hKpos : 1 ≤ K_M M := by rw [K_M_def]; exact Nat.choose_pos (by omega)
    have hcast : ((∑ s ∈ Finset.Icc 1 (M - 1), overlapCount M s : ℕ) : ℝ) =
        ((K_M M - 1 : ℕ) : ℝ) := by exact_mod_cast sum_overlapCount_Icc_eq hM
    rwa [Nat.cast_sum, Nat.cast_sub hKpos, Nat.cast_one] at hcast
  have hsplit :
      ∑ s ∈ Finset.Icc 1 (M - 1),
        (overlapCount M s : ℝ) * (pairOverlapProb M s t - (singleMinorProb M t) ^ 2) =
      (∑ s ∈ Finset.Icc 1 (M - 1), (overlapCount M s : ℝ) * pairOverlapProb M s t) -
        ((K_M M : ℝ) - 1) * (singleMinorProb M t) ^ 2 := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_a]
  rw [hsplit]
  have hnonneg : 0 ≤ (K_M M : ℝ) * (singleMinorProb M t) ^ 2 := by positivity
  linarith

end CountingAndOverlap

/-! ### Part 2: Central Binomial Bounds, Hypergeometric Tails (App. D), and Overlap Summation
(Section 7) -/

section CentralBinomialAndTails

/-- Polynomial-times-exponential decay: `M^k * exp(-c * M) → 0` for any `c > 0` and `k : ℕ`. -/
private theorem tendsto_natCast_pow_mul_exp_neg_mul {c : ℝ} (hc : 0 < c) (k : ℕ) :
    Filter.Tendsto (fun M : ℕ ↦ (M : ℝ) ^ k * Real.exp (-c * (M : ℝ)))
      Filter.atTop (nhds 0) := by
  have h0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
    ((Filter.tendsto_id.const_mul_atTop hc).comp tendsto_natCast_atTop_atTop)
  have hscale := h0.const_mul (c ^ k)⁻¹
  rw [mul_zero] at hscale
  refine hscale.congr fun M ↦ ?_
  simp only [Function.comp_def, id_eq, mul_pow, neg_mul]
  field_simp [hc.ne']

/-- Elementary two-sided bounds `4^M / (4M) ≤ K_M ≤ 4^M` for `1 ≤ M`. -/
theorem K_M_bounds {M : ℕ} (hM : 1 ≤ M) :
    (4 : ℝ) ^ M / (4 * (M : ℝ)) ≤ (K_M M : ℝ) ∧ (K_M M : ℝ) ≤ (4 : ℝ) ^ M := by
  have hdouble : (2 * M).choose M = 2 * K_M M := by
    rw [K_M_def]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hM
    have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h1, Nat.add_sub_cancel, Nat.choose_succ_succ]
    have hsym := Nat.choose_symm (show k ≤ 2 * k + 1 by omega)
    rw [show 2 * k + 1 - k = k + 1 by omega] at hsym
    simp only [Nat.succ_eq_add_one]
    omega
  have hsum : ∑ k ∈ Finset.range (2 * M + 1), (2 * M).choose k = 4 ^ M := by
    rw [Nat.sum_range_choose, show (4 : ℕ) ^ M = 2 ^ (2 * M) by rw [pow_mul]; norm_num]
  have hKpos : 1 ≤ K_M M := by rw [K_M_def]; exact Nat.choose_pos (by omega)
  constructor
  · have h4M : 4 ^ M ≤ 4 * M * K_M M := by
      have hdecomp : Finset.range (2 * M + 1) =
          insert 0 (insert (2 * M) (Finset.Icc 1 (2 * M - 1))) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      have hmid : ∑ k ∈ Finset.Icc 1 (2 * M - 1), (2 * M).choose k ≤
          (2 * M - 1) * (2 * M).choose M := by
        calc
          ∑ k ∈ Finset.Icc 1 (2 * M - 1), (2 * M).choose k
            ≤ ∑ _k ∈ Finset.Icc 1 (2 * M - 1), (2 * M).choose M :=
              Finset.sum_le_sum fun k _ ↦ by
                simpa [Nat.mul_div_right M (show 0 < 2 by omega)] using
                  Nat.choose_le_middle k (2 * M)
          _ = (2 * M - 1) * (2 * M).choose M := by simp [Nat.card_Icc]
      rw [← hsum, hdecomp, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
        Nat.choose_zero_right, Nat.choose_self]
      have hge2 : 2 ≤ (2 * M).choose M := by omega
      have hmul : (2 * M).choose M + (2 * M - 1) * (2 * M).choose M =
          2 * M * (2 * M).choose M := by
        calc _ = (1 + (2 * M - 1)) * (2 * M).choose M := by ring
          _ = 2 * M * (2 * M).choose M := by rw [show 1 + (2 * M - 1) = 2 * M by omega]
      calc
        1 + (1 + ∑ k ∈ Finset.Icc 1 (2 * M - 1), (2 * M).choose k)
          = 2 + ∑ k ∈ Finset.Icc 1 (2 * M - 1), (2 * M).choose k := by ring
        _ ≤ (2 * M).choose M + (2 * M - 1) * (2 * M).choose M := Nat.add_le_add hge2 hmid
        _ = 4 * M * K_M M := by rw [hmul, hdouble]; ring
    have h4M_real : (4 : ℝ) ^ M ≤ 4 * (M : ℝ) * (K_M M : ℝ) := by exact_mod_cast h4M
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (M : ℝ))).mpr (by linarith)
  · have hle : K_M M ≤ 4 ^ M := by
      have hsingle := Finset.single_le_sum (f := fun k ↦ (2 * M).choose k)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega : M < 2 * M + 1))
      omega
    exact_mod_cast hle

/-- Logarithmic asymptotics `log(√M * K_M) / M → log 4`. -/
theorem tendsto_log_sqrt_mul_K_M_div :
    Filter.Tendsto (fun M : ℕ ↦ Real.log (Real.sqrt (M : ℝ) * (K_M M : ℝ)) / (M : ℝ))
      Filter.atTop (nhds (Real.log 4)) := by
  have hlog_div : Filter.Tendsto (fun M : ℕ ↦ Real.log (M : ℝ) / (M : ℝ))
      Filter.atTop (nhds 0) := by
    simpa only [Function.comp_def, pow_one, one_mul, add_zero] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp tendsto_natCast_atTop_atTop
  have hhalf : Filter.Tendsto (fun M : ℕ ↦ (Real.log (M : ℝ) / 2) / (M : ℝ))
      Filter.atTop (nhds 0) := by
    simpa only [div_right_comm, zero_div] using hlog_div.div_const 2
  have hlo : Filter.Tendsto (fun M : ℕ ↦
      Real.log 4 - (Real.log 4 + Real.log (M : ℝ) / 2) / (M : ℝ))
      Filter.atTop (nhds (Real.log 4)) := by
    have h1 : Filter.Tendsto (fun M : ℕ ↦ Real.log 4 / (M : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hadd : Filter.Tendsto (fun M : ℕ ↦ (Real.log 4 + Real.log (M : ℝ) / 2) / (M : ℝ))
        Filter.atTop (nhds (0 + 0)) := by simpa only [add_div] using h1.add hhalf
    simpa only [add_zero, sub_zero] using tendsto_const_nhds.sub hadd
  have hhi : Filter.Tendsto (fun M : ℕ ↦ Real.log 4 + (Real.log (M : ℝ) / 2) / (M : ℝ))
      Filter.atTop (nhds (Real.log 4)) := by
    simpa only [add_zero] using tendsto_const_nhds.add hhalf
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with M hM
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsqrt_pos : (0 : ℝ) < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hMpos
    have hprod_ge : (4 : ℝ) ^ M / (4 * Real.sqrt (M : ℝ)) ≤
        Real.sqrt (M : ℝ) * (K_M M : ℝ) := by
      calc
        (4 : ℝ) ^ M / (4 * Real.sqrt (M : ℝ))
          = Real.sqrt (M : ℝ) * ((4 : ℝ) ^ M / (4 * (M : ℝ))) := by
            field_simp [hsqrt_pos.ne', hMpos.ne']
            exact (Real.sq_sqrt hMpos.le).symm
        _ ≤ Real.sqrt (M : ℝ) * (K_M M : ℝ) :=
          mul_le_mul_of_nonneg_left (K_M_bounds hM).1 hsqrt_pos.le
    have hlog_le := Real.log_le_log (by positivity) hprod_ge
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow,
      Real.log_mul (by norm_num) hsqrt_pos.ne', Real.log_sqrt hMpos.le] at hlog_le
    have hdiv := div_le_div_of_nonneg_right hlog_le hMpos.le
    have hsimp : ((M : ℝ) * Real.log 4 - (Real.log 4 + Real.log (M : ℝ) / 2)) / (M : ℝ) =
        Real.log 4 - (Real.log 4 + Real.log (M : ℝ) / 2) / (M : ℝ) := by field_simp [hMpos.ne']
    linarith
  · filter_upwards [Filter.eventually_ge_atTop 1] with M hM
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsqrt_pos : (0 : ℝ) < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hMpos
    have hKpos : (0 : ℝ) < (K_M M : ℝ) := Nat.cast_pos.mpr (by
      rw [K_M_def]; exact Nat.choose_pos (by omega))
    have hlog_le := Real.log_le_log (mul_pos hsqrt_pos hKpos)
      (mul_le_mul_of_nonneg_left (K_M_bounds hM).2 hsqrt_pos.le)
    have hrhs : Real.log (Real.sqrt (M : ℝ) * (4 : ℝ) ^ M) =
        Real.log (M : ℝ) / 2 + (M : ℝ) * Real.log 4 := by
      rw [Real.log_mul hsqrt_pos.ne' (by positivity), Real.log_sqrt hMpos.le, Real.log_pow]
    rw [hrhs] at hlog_le
    have hdiv := div_le_div_of_nonneg_right hlog_le hMpos.le
    have hsimp : (Real.log (M : ℝ) / 2 + (M : ℝ) * Real.log 4) / (M : ℝ) =
        Real.log 4 + (Real.log (M : ℝ) / 2) / (M : ℝ) := by field_simp [hMpos.ne']; ring
    linarith

/-- Binary entropy bound: for `0 < η < 1/2`, `-η log η - (1 - η) log(1 - η) < log 2`. -/
private theorem binaryEntropy_lt_log_two {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2) :
    -η * Real.log η - (1 - η) * Real.log (1 - η) < Real.log 2 := by
  have h1m : 0 < 1 - η := by linarith
  have hlt1 : Real.log (1 / (2 * η)) < 1 / (2 * η) - 1 :=
    Real.log_lt_sub_one_of_pos (by positivity) fun heq ↦ by
      have := (div_eq_one_iff_eq (by positivity : (2 * η : ℝ) ≠ 0)).mp heq; linarith
  have hlt2 : Real.log (1 / (2 * (1 - η))) < 1 / (2 * (1 - η)) - 1 :=
    Real.log_lt_sub_one_of_pos (by positivity) fun heq ↦ by
      have := (div_eq_one_iff_eq (by positivity : (2 * (1 - η) : ℝ) ≠ 0)).mp heq; linarith
  have hm1 : η * Real.log (1 / (2 * η)) < 1 / 2 - η := by
    have := mul_lt_mul_of_pos_left hlt1 hη0
    have hsimp : η * (1 / (2 * η) - 1) = 1 / 2 - η := by field_simp [hη0.ne']
    linarith
  have hm2 : (1 - η) * Real.log (1 / (2 * (1 - η))) < 1 / 2 - (1 - η) := by
    have := mul_lt_mul_of_pos_left hlt2 h1m
    have hsimp : (1 - η) * (1 / (2 * (1 - η)) - 1) = 1 / 2 - (1 - η) := by field_simp [h1m.ne']
    linarith
  have hlog1 : Real.log (1 / (2 * η)) = -Real.log 2 - Real.log η := by
    rw [one_div, Real.log_inv, Real.log_mul (by norm_num) hη0.ne']; ring
  have hlog2 : Real.log (1 / (2 * (1 - η))) = -Real.log 2 - Real.log (1 - η) := by
    rw [one_div, Real.log_inv, Real.log_mul (by norm_num) h1m.ne']; ring
  rw [hlog1] at hm1; rw [hlog2] at hm2; linarith

/-- Binomial Chernoff upper bound: for `0 < η < 1/2` and `s ≤ η * M`,
`C(M, s) ≤ exp(M * H(η))`. -/
private theorem choose_le_exp_binaryEntropy {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2)
    {M s : ℕ} (hsM : s ≤ M) (hs : (s : ℝ) ≤ η * (M : ℝ)) :
    (M.choose s : ℝ) ≤ Real.exp ((M : ℝ) * (-η * Real.log η - (1 - η) * Real.log (1 - η))) := by
  have h1m : 0 < 1 - η := by linarith
  let x : ℝ := η / (1 - η)
  have hx_pos : 0 < x := div_pos hη0 h1m
  have hx_le_one : x ≤ 1 := (div_le_one h1m).mpr (by linarith)
  have h1px : 1 + x = (1 - η)⁻¹ := by simp only [x]; field_simp [h1m.ne']; ring
  have hbinom : (M.choose s : ℝ) * x ^ s ≤ (1 + x) ^ M := by
    have hsum : (1 + x) ^ M = ∑ k ∈ Finset.range (M + 1), (M.choose k : ℝ) * x ^ k := by
      rw [add_comm, add_pow]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm]
    rw [hsum]
    exact Finset.single_le_sum (f := fun k ↦ (M.choose k : ℝ) * x ^ k)
      (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (by omega))
  have hrpow : x ^ (η * (M : ℝ)) ≤ x ^ s := by
    rw [← Real.rpow_natCast x s]
    exact Real.rpow_le_rpow_of_exponent_ge hx_pos hx_le_one hs
  have hdiv : (M.choose s : ℝ) ≤ (1 + x) ^ M / x ^ (η * (M : ℝ)) :=
    (le_div_iff₀ (Real.rpow_pos_of_pos hx_pos _)).mpr <|
      le_trans (mul_le_mul_of_nonneg_left hrpow (Nat.cast_nonneg _)) hbinom
  have hexp : (1 + x) ^ M / x ^ (η * (M : ℝ)) =
      Real.exp ((M : ℝ) * (-η * Real.log η - (1 - η) * Real.log (1 - η))) := by
    rw [← Real.exp_log (div_pos (pow_pos (by linarith) M) (Real.rpow_pos_of_pos hx_pos _))]
    congr 1
    rw [Real.log_div (by positivity) (Real.rpow_pos_of_pos hx_pos _).ne', Real.log_pow,
      Real.log_rpow hx_pos, h1px, Real.log_inv]
    simp only [x, Real.log_div hη0.ne' h1m.ne']; ring
  exact hdiv.trans_eq hexp

/-- Hypergeometric overlap tail bound: for every `η ∈ (0, 1/2)`, the total mass of
non-central overlaps `s ∉ [η M, (1 - η) M]` decays exponentially in `M`. -/
theorem hypergeometric_overlap_chernoff {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2)
    [∀ M, DecidablePred (· ∈ centralOverlapSet η M)] :
    ∃ c > 0, ∃ M₀ : ℕ, ∀ M ≥ M₀,
      (∑ s ∈ (Finset.range M).filter (fun s ↦ s ∉ centralOverlapSet η M),
        (overlapCount M s : ℝ)) / (K_M M : ℝ) ≤ Real.exp (-c * (M : ℝ)) := by
  let H : ℝ := -η * Real.log η - (1 - η) * Real.log (1 - η)
  let δ : ℝ := Real.log 2 - H
  have hδ : 0 < δ := sub_pos.mpr (binaryEntropy_lt_log_two hη0 hη1)
  have hterm : Filter.Tendsto (fun M : ℕ ↦ 4 * (M : ℝ) ^ 2 * Real.exp (-δ * (M : ℝ)))
      Filter.atTop (nhds 0) := by
    simpa only [mul_assoc, mul_zero] using (tendsto_natCast_pow_mul_exp_neg_mul hδ 2).const_mul 4
  have hev : ∀ᶠ M : ℕ in Filter.atTop, 4 * (M : ℝ) ^ 2 * Real.exp (-δ * (M : ℝ)) ≤ 1 :=
    (hterm.eventually (gt_mem_nhds one_pos)).mono fun _ h ↦ h.le
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨M₁, hM₁⟩
  refine ⟨δ, hδ, max M₁ 1, fun M hM ↦ ?_⟩
  have hM1 : 1 ≤ M := le_trans (le_max_right _ _) hM
  have hM₁' : M₁ ≤ M := le_trans (le_max_left _ _) hM
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsingle : ∀ s ∈ (Finset.range M).filter (fun s ↦ s ∉ centralOverlapSet η M),
      (overlapCount M s : ℝ) ≤ (4 : ℝ) ^ M * Real.exp (-2 * δ * (M : ℝ)) := by
    intro s hs
    rcases Finset.mem_filter.mp hs with ⟨hs_range, hs_nc⟩
    have hsM : s ≤ M := le_of_lt (Finset.mem_range.mp hs_range)
    have hchoose_le : (M.choose s : ℝ) ≤ Real.exp ((M : ℝ) * H) := by
      rw [mem_centralOverlapSet, not_and_or, not_le, not_le] at hs_nc
      rcases hs_nc with hlt | hgt
      · exact choose_le_exp_binaryEntropy hη0 hη1 hsM hlt.le
      · rw [← Nat.choose_symm hsM]
        exact choose_le_exp_binaryEntropy hη0 hη1 (Nat.sub_le M s)
          (by rw [Nat.cast_sub hsM]; linarith)
    have ha_le : (overlapCount M s : ℝ) ≤ (M.choose s : ℝ) ^ 2 := by
      rw [overlapCount_def, Nat.cast_mul, sq]
      exact mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (Nat.choose_le_choose s (Nat.sub_le M 1))) (Nat.cast_nonneg _)
    have hexp_eq : Real.exp ((M : ℝ) * H) ^ 2 = (4 : ℝ) ^ M * Real.exp (-2 * δ * (M : ℝ)) := by
      rw [← Real.exp_nat_mul]
      have h4 : (4 : ℝ) ^ M = Real.exp ((M : ℝ) * (2 * Real.log 2)) := by
        have h4eq : (4 : ℝ) = Real.exp (2 * Real.log 2) := by
          rw [show (2 : ℝ) * Real.log 2 = ((2 : ℕ) : ℝ) * Real.log 2 by norm_num,
            ← Real.log_pow, Real.exp_log (by norm_num)]
          norm_num
        rw [h4eq, ← Real.exp_nat_mul]
      rw [h4, ← Real.exp_add]; congr 1; simp only [δ]; ring
    exact ha_le.trans ((pow_le_pow_left₀ (Nat.cast_nonneg _) hchoose_le 2).trans_eq hexp_eq)
  have hsum_le :
      ∑ s ∈ (Finset.range M).filter (fun s ↦ s ∉ centralOverlapSet η M),
        (overlapCount M s : ℝ) ≤
      (M : ℝ) * ((4 : ℝ) ^ M * Real.exp (-2 * δ * (M : ℝ))) := by
    calc
      _ ≤ ∑ _s ∈ (Finset.range M).filter (fun s ↦ s ∉ centralOverlapSet η M),
            ((4 : ℝ) ^ M * Real.exp (-2 * δ * (M : ℝ))) := Finset.sum_le_sum hsingle
      _ = (((Finset.range M).filter (fun s ↦ s ∉ centralOverlapSet η M)).card : ℝ) *
            ((4 : ℝ) ^ M * Real.exp (-2 * δ * (M : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (M : ℝ) * ((4 : ℝ) ^ M * Real.exp (-2 * δ * (M : ℝ))) := by
          have hcard : ((Finset.range M).filter (fun s ↦ s ∉ centralOverlapSet η M)).card ≤ M := by
            simpa [Finset.card_range] using
              Finset.card_filter_le (Finset.range M) (fun s ↦ s ∉ centralOverlapSet η M)
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)
  have hdiv_le :
      (∑ s ∈ (Finset.range M).filter (fun s ↦ s ∉ centralOverlapSet η M),
        (overlapCount M s : ℝ)) / (K_M M : ℝ) ≤
      (4 * (M : ℝ) ^ 2 * Real.exp (-δ * (M : ℝ))) * Real.exp (-δ * (M : ℝ)) := by
    calc
      _ ≤ ((M : ℝ) * ((4 : ℝ) ^ M * Real.exp (-2 * δ * (M : ℝ)))) /
            ((4 : ℝ) ^ M / (4 * (M : ℝ))) :=
          div_le_div₀ (by positivity) hsum_le (by positivity) (K_M_bounds hM1).1
      _ = 4 * (M : ℝ) ^ 2 * Real.exp (-2 * δ * (M : ℝ)) := by
          field_simp [show ((4 : ℝ) ^ M) ≠ 0 by positivity, hMpos.ne']
      _ = (4 * (M : ℝ) ^ 2 * Real.exp (-δ * (M : ℝ))) * Real.exp (-δ * (M : ℝ)) := by
          rw [mul_assoc (4 * (M : ℝ) ^ 2), ← Real.exp_add]; congr 2; ring
  exact hdiv_le.trans (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (hM₁ M hM₁') (Real.exp_nonneg _))

/-- Weighted non-central overlap tail vanishes:
`(1 / K_M) * ∑_{1 ≤ s ≤ M - 1, s ∉ C_{η, M}} a_s * (M / s) → 0`. -/
theorem tendsto_noncentral_weighted_overlap_sum {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2)
    [∀ M, DecidablePred (· ∈ centralOverlapSet η M)] :
    Filter.Tendsto (fun M : ℕ ↦
      (1 / (K_M M : ℝ)) *
        ∑ s ∈ (Finset.Icc 1 (M - 1)).filter (fun s ↦ s ∉ centralOverlapSet η M),
          (overlapCount M s : ℝ) * ((M : ℝ) / (s : ℝ)))
      Filter.atTop (nhds 0) := by
  rcases hypergeometric_overlap_chernoff hη0 hη1 with ⟨c, hc, M₀, hM₀⟩
  have hupper : Filter.Tendsto (fun M : ℕ ↦ (M : ℝ) * Real.exp (-c * (M : ℝ)))
      Filter.atTop (nhds 0) := by
    simpa only [pow_one] using tendsto_natCast_pow_mul_exp_neg_mul hc 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · exact Filter.Eventually.of_forall fun _ ↦
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
  · filter_upwards [Filter.eventually_ge_atTop (max M₀ 1)] with M hM
    have hM1 : 1 ≤ M := le_trans (le_max_right _ _) hM
    have hM₀' : M₀ ≤ M := le_trans (le_max_left _ _) hM
    have hsub : (Finset.Icc 1 (M - 1)).filter (fun s ↦ s ∉ centralOverlapSet η M) ⊆
        (Finset.range M).filter (fun s ↦ s ∉ centralOverlapSet η M) := fun s hs ↦ by
      rcases Finset.mem_filter.mp hs with ⟨hsIcc, hsnc⟩
      have := (Finset.mem_Icc.mp hsIcc).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hsnc⟩
    have hsum_le :
        ∑ s ∈ (Finset.Icc 1 (M - 1)).filter (fun s ↦ s ∉ centralOverlapSet η M),
          (overlapCount M s : ℝ) * ((M : ℝ) / (s : ℝ)) ≤
        (M : ℝ) * ∑ s ∈ (Finset.range M).filter (fun s ↦ s ∉ centralOverlapSet η M),
          (overlapCount M s : ℝ) := by
      calc
        _ ≤ ∑ s ∈ (Finset.Icc 1 (M - 1)).filter (fun s ↦ s ∉ centralOverlapSet η M),
              (overlapCount M s : ℝ) * (M : ℝ) := Finset.sum_le_sum fun s hs ↦ by
            have hs1 : (1 : ℝ) ≤ (s : ℝ) := by
              exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).1
            exact mul_le_mul_of_nonneg_left
              (div_le_self (Nat.cast_nonneg M) hs1) (Nat.cast_nonneg _)
        _ ≤ ∑ s ∈ (Finset.range M).filter (fun s ↦ s ∉ centralOverlapSet η M),
              (overlapCount M s : ℝ) * (M : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
        _ = (M : ℝ) * ∑ s ∈ (Finset.range M).filter (fun s ↦ s ∉ centralOverlapSet η M),
              (overlapCount M s : ℝ) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    calc
      (1 / (K_M M : ℝ)) * _
        ≤ (1 / (K_M M : ℝ)) * ((M : ℝ) *
            ∑ s ∈ (Finset.range M).filter (fun s ↦ s ∉ centralOverlapSet η M),
              (overlapCount M s : ℝ)) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (M : ℝ) * ((∑ s ∈ (Finset.range M).filter (fun s ↦ s ∉ centralOverlapSet η M),
            (overlapCount M s : ℝ)) / (K_M M : ℝ)) := by ring
      _ ≤ (M : ℝ) * Real.exp (-c * (M : ℝ)) :=
          mul_le_mul_of_nonneg_left (hM₀ M hM₀') (Nat.cast_nonneg M)

/-- Overlap summation bound: there is an absolute constant `C > 0` such that
`∑_{s=1}^{M-1} C(M, s) * C(M - 1, s) * (M / s) ≤ C * K_M` for all `M ≥ 2`. -/
theorem overlap_summation_main :
    ∃ C > 0, ∀ M : ℕ, 2 ≤ M →
      ∑ s ∈ Finset.Icc 1 (M - 1), (overlapCount M s : ℝ) * ((M : ℝ) / (s : ℝ)) ≤
        C * (K_M M : ℝ) := by
  classical
  have ht := tendsto_noncentral_weighted_overlap_sum (η := (1 : ℝ) / 4) (by norm_num) (by norm_num)
  have hev : ∀ᶠ M : ℕ in Filter.atTop,
      (1 / (K_M M : ℝ)) *
        ∑ s ∈ (Finset.Icc 1 (M - 1)).filter (fun s ↦ s ∉ centralOverlapSet (1 / 4) M),
          (overlapCount M s : ℝ) * ((M : ℝ) / (s : ℝ)) ≤ 1 :=
    (ht.eventually (gt_mem_nhds one_pos)).mono fun _ h ↦ h.le
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨M₀, hM₀⟩
  refine ⟨max 5 (M₀ : ℝ), by positivity, fun M hM ↦ ?_⟩
  have hM1 : 1 ≤ M := by omega
  have hKpos : (0 : ℝ) < (K_M M : ℝ) := Nat.cast_pos.mpr (by
    rw [K_M_def]; exact Nat.choose_pos (by omega))
  have hsum_a_le : ∑ s ∈ Finset.Icc 1 (M - 1), (overlapCount M s : ℝ) ≤ (K_M M : ℝ) := by
    have hnat : ∑ s ∈ Finset.Icc 1 (M - 1), overlapCount M s ≤ K_M M := by
      rw [sum_overlapCount_Icc_eq hM1]; exact Nat.sub_le _ _
    exact_mod_cast hnat
  by_cases hbig : M₀ ≤ M
  · rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (M - 1))
      (fun s ↦ s ∈ centralOverlapSet (1 / 4) M)]
    have hcentral :
        ∑ s ∈ (Finset.Icc 1 (M - 1)).filter (fun s ↦ s ∈ centralOverlapSet (1 / 4) M),
          (overlapCount M s : ℝ) * ((M : ℝ) / (s : ℝ)) ≤ 4 * (K_M M : ℝ) := by
      calc
        _ ≤ ∑ s ∈ (Finset.Icc 1 (M - 1)).filter (fun s ↦ s ∈ centralOverlapSet (1 / 4) M),
              (overlapCount M s : ℝ) * 4 := Finset.sum_le_sum fun s hs ↦ by
            rcases Finset.mem_filter.mp hs with ⟨hsIcc, hsc⟩
            have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hsIcc).1
            have hdiv : (M : ℝ) / (s : ℝ) ≤ 4 :=
              (div_le_iff₀ hs_pos).mpr (by have := (mem_centralOverlapSet.mp hsc).1; linarith)
            exact mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg _)
        _ ≤ ∑ s ∈ Finset.Icc 1 (M - 1), (overlapCount M s : ℝ) * 4 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by
              positivity
        _ = 4 * ∑ s ∈ Finset.Icc 1 (M - 1), (overlapCount M s : ℝ) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
        _ ≤ 4 * (K_M M : ℝ) := mul_le_mul_of_nonneg_left hsum_a_le (by norm_num)
    have hnoncentral :
        ∑ s ∈ (Finset.Icc 1 (M - 1)).filter (fun s ↦ s ∉ centralOverlapSet (1 / 4) M),
          (overlapCount M s : ℝ) * ((M : ℝ) / (s : ℝ)) ≤ (K_M M : ℝ) := by
      have := mul_le_mul_of_nonneg_left (hM₀ M hbig) hKpos.le
      rwa [← mul_assoc, mul_one_div_cancel hKpos.ne', one_mul, mul_one] at this
    have h5 : (5 : ℝ) ≤ max 5 (M₀ : ℝ) := le_max_left _ _
    nlinarith
  · have hMlt : (M : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast (show M ≤ M₀ by omega)
    calc
      ∑ s ∈ Finset.Icc 1 (M - 1), (overlapCount M s : ℝ) * ((M : ℝ) / (s : ℝ))
        ≤ ∑ s ∈ Finset.Icc 1 (M - 1), (overlapCount M s : ℝ) * (M : ℝ) :=
          Finset.sum_le_sum fun s hs ↦ by
            have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hs).1
            exact mul_le_mul_of_nonneg_left
              (div_le_self (Nat.cast_nonneg M) hs1) (Nat.cast_nonneg _)
      _ = (M : ℝ) * ∑ s ∈ Finset.Icc 1 (M - 1), (overlapCount M s : ℝ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      _ ≤ (M : ℝ) * (K_M M : ℝ) := mul_le_mul_of_nonneg_left hsum_a_le (Nat.cast_nonneg M)
      _ ≤ max 5 (M₀ : ℝ) * (K_M M : ℝ) :=
          mul_le_mul_of_nonneg_right (hMlt.trans (le_max_right _ _)) hKpos.le

/-- General subexponential `s = 1` decay helper for any positive `w : ℕ → ℝ` with
`log(w M) / M → 0`. -/
private theorem tendsto_overlap_s1_of_pos_subexp {w : ℕ → ℝ}
    (hw_pos : ∀ᶠ M in Filter.atTop, 0 < w M)
    (hw_log : Filter.Tendsto (fun M : ℕ ↦ Real.log (w M) / (M : ℝ)) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun M : ℕ ↦
      (overlapCount M 1 : ℝ) * (M : ℝ) *
        Real.log (Real.exp 1 / ((w M / (K_M M : ℝ)) * Real.sqrt (M : ℝ))) / (K_M M : ℝ))
      Filter.atTop (nhds 0) := by
  have hc : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hdom : Filter.Tendsto (fun M : ℕ ↦
      20 * (M : ℝ) ^ 5 * Real.exp (-Real.log 4 * (M : ℝ))) Filter.atTop (nhds 0) := by
    simpa only [mul_assoc, mul_zero] using (tendsto_natCast_pow_mul_exp_neg_mul hc 5).const_mul 20
  have hlog_small : ∀ᶠ M : ℕ in Filter.atTop, |Real.log (w M) / (M : ℝ)| ≤ 1 := by
    have h0 : Filter.Tendsto (fun M : ℕ ↦ |Real.log (w M) / (M : ℝ)|) Filter.atTop (nhds 0) := by
      simpa only [abs_zero] using hw_log.abs
    exact (h0.eventually (gt_mem_nhds one_pos)).mono fun _ h ↦ h.le
  refine squeeze_zero_norm' ?_ hdom
  filter_upwards [Filter.eventually_ge_atTop 1, hw_pos, hlog_small] with M hM hwM hlogM
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : (0 : ℝ) < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hMpos
  have hKpos : (0 : ℝ) < (K_M M : ℝ) := Nat.cast_pos.mpr (by
    rw [K_M_def]; exact Nat.choose_pos (by omega))
  have hlog_w : |Real.log (w M)| ≤ (M : ℝ) := by
    rw [abs_div, abs_of_pos hMpos] at hlogM; exact (div_le_one hMpos).mp hlogM
  have hlog_K : |Real.log (K_M M : ℝ)| ≤ (M : ℝ) * Real.log 4 := by
    have hKge1 : (1 : ℝ) ≤ (K_M M : ℝ) := Nat.one_le_cast.mpr (by
      rw [K_M_def]; exact Nat.choose_pos (by omega))
    rw [abs_of_nonneg (Real.log_nonneg hKge1)]
    simpa only [Real.log_pow] using Real.log_le_log hKpos (K_M_bounds hM).2
  have hlog_sqrt : |Real.log (Real.sqrt (M : ℝ))| ≤ (M : ℝ) := by
    have hge1 : (1 : ℝ) ≤ Real.sqrt (M : ℝ) := by
      rw [Real.le_sqrt zero_le_one hMpos.le]; exact_mod_cast hM
    rw [abs_of_nonneg (Real.log_nonneg hge1), Real.log_sqrt hMpos.le]
    linarith [Real.log_le_sub_one_of_pos hMpos]
  have hlog_expr :
      Real.log (Real.exp 1 / ((w M / (K_M M : ℝ)) * Real.sqrt (M : ℝ))) =
        1 - Real.log (w M) + Real.log (K_M M : ℝ) - Real.log (Real.sqrt (M : ℝ)) := by
    rw [Real.log_div (Real.exp_pos 1).ne' (by positivity), Real.log_exp,
      Real.log_mul (div_pos hwM hKpos).ne' hsqrt_pos.ne', Real.log_div hwM.ne' hKpos.ne']; ring
  have hlog4 : Real.log 4 ≤ 2 := by
    have h4 : (4 : ℝ) ≤ Real.exp 2 := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ Real.exp 1 ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
        _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
    simpa [Real.log_exp] using Real.log_le_log (by norm_num) h4
  have hlog_abs :
      |Real.log (Real.exp 1 / ((w M / (K_M M : ℝ)) * Real.sqrt (M : ℝ)))| ≤ 5 * (M : ℝ) := by
    rw [hlog_expr]
    have hMge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have h1 := abs_sub (1 - Real.log (w M) + Real.log (K_M M : ℝ)) (Real.log (Real.sqrt (M : ℝ)))
    have h2 := abs_add_le (1 - Real.log (w M)) (Real.log (K_M M : ℝ))
    have h3 := abs_sub (1 : ℝ) (Real.log (w M))
    rw [abs_one] at h3; nlinarith
  have ha1 : (overlapCount M 1 : ℝ) ≤ (M : ℝ) ^ 2 := by
    rw [overlapCount_def, Nat.choose_one_right, Nat.choose_one_right, Nat.cast_mul, sq]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le M 1)) (Nat.cast_nonneg M)
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_pos hMpos, abs_of_pos hKpos]
  have hnum : (overlapCount M 1 : ℝ) * (M : ℝ) *
      |Real.log (Real.exp 1 / ((w M / (K_M M : ℝ)) * Real.sqrt (M : ℝ)))| ≤ 5 * (M : ℝ) ^ 4 := by
    calc _ ≤ (M : ℝ) ^ 2 * (M : ℝ) * (5 * (M : ℝ)) := by gcongr
      _ = 5 * (M : ℝ) ^ 4 := by ring
  calc
    _ ≤ (5 * (M : ℝ) ^ 4) / ((4 : ℝ) ^ M / (4 * (M : ℝ))) :=
        div_le_div₀ (by positivity) hnum (by positivity) (K_M_bounds hM).1
    _ = 20 * (M : ℝ) ^ 5 * ((4 : ℝ) ^ M)⁻¹ := by field_simp [hMpos.ne']; ring
    _ = 20 * (M : ℝ) ^ 5 * Real.exp (-Real.log 4 * (M : ℝ)) := by
        congr 1
        rw [show -Real.log 4 * (M : ℝ) = -((M : ℝ) * Real.log 4) by ring,
          Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num)]

/-- General subexponential `s = 1` logarithmic overlap decay bound. -/
theorem tendsto_overlap_s1_subexp {w : ℕ → ℝ}
    (hw_ge : ∀ᶠ M in Filter.atTop, 1 ≤ w M)
    (hw_log : Filter.Tendsto (fun M : ℕ ↦ Real.log (w M) / (M : ℝ)) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun M : ℕ ↦
      (overlapCount M 1 : ℝ) * (M : ℝ) *
        Real.log (Real.exp 1 / ((w M / (K_M M : ℝ)) * Real.sqrt (M : ℝ))) / (K_M M : ℝ))
      Filter.atTop (nhds 0) :=
  tendsto_overlap_s1_of_pos_subexp (hw_ge.mono fun _ h ↦ lt_of_lt_of_le one_pos h) hw_log

/-- Negligibility of the exceptional `s = 1` logarithmic overlap contribution:
for fixed `C > 0` and `λ > 0`, with `t = λ / K_M`, the `s = 1` logarithmic contribution is
bounded by `C * K_M * t^2` for all sufficiently large `M`. -/
theorem overlap_summation_s1_negligible :
    ∀ C > 0, ∀ lam : ℝ, 0 < lam → ∃ M₀ : ℕ, ∀ M ≥ M₀,
      let t := lam / (K_M M : ℝ)
      (overlapCount M 1 : ℝ) * t ^ 2 * (M : ℝ) *
        Real.log (Real.exp 1 / (t * Real.sqrt (M : ℝ))) ≤ C * (K_M M : ℝ) * t ^ 2 := by
  intro C hC lam hlam
  have hlog : Filter.Tendsto (fun M : ℕ ↦ Real.log lam / (M : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht := tendsto_overlap_s1_of_pos_subexp (Filter.Eventually.of_forall fun _ ↦ hlam) hlog
  have hev := (ht.eventually (gt_mem_nhds hC)).mono fun _ h ↦ h.le
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨M₁, hM₁⟩
  refine ⟨max M₁ 1, fun M hM ↦ ?_⟩
  have hM1 : 1 ≤ M := le_trans (le_max_right _ _) hM
  have hKpos : (0 : ℝ) < (K_M M : ℝ) := Nat.cast_pos.mpr (by
    rw [K_M_def]; exact Nat.choose_pos (by omega))
  dsimp only
  let t := lam / (K_M M : ℝ)
  have hmul := mul_le_mul_of_nonneg_right (hM₁ M (le_trans (le_max_left _ _) hM))
    (mul_nonneg hKpos.le (sq_nonneg t))
  have hlhs :
      (overlapCount M 1 : ℝ) * (M : ℝ) *
        Real.log (Real.exp 1 / (t * Real.sqrt (M : ℝ))) / (K_M M : ℝ) *
        ((K_M M : ℝ) * t ^ 2) =
      (overlapCount M 1 : ℝ) * t ^ 2 * (M : ℝ) *
        Real.log (Real.exp 1 / (t * Real.sqrt (M : ℝ))) := by field_simp [hKpos.ne']
  linarith

end CentralBinomialAndTails

/-! ### Part 3: Inverse-Wishart Trace Concentration (Section 9.3 and Appendix C) -/

section InverseWishartConcentration

/-- Inverse-Wishart trace concentration: uniformly for `s ∈ C_{η, M}` (with `m = M - s` and
`β = s / M`), `tr((C Cᵀ)⁻¹)` concentrates in `L²` around `(1 - β) / β` at rate `O_η(M⁻²)` and
`E[tr((C Cᵀ)⁻²)] = O_η(M⁻¹)`. -/
theorem inverse_wishart_trace_concentration {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2) :
    ∃ M₀ : ℕ, ∃ C > 0, ∀ M s : ℕ, M₀ ≤ M → s ∈ centralOverlapSet η M →
      let m := M - s
      let β := (s : ℝ) / (M : ℝ)
      let μC := stdGaussianMatrix m M
      Integrable (fun X : Matrix (Fin m) (Fin M) ℝ ↦
        ((X * Xᵀ)⁻¹.trace - (1 - β) / β) ^ 2) μC ∧
      (∫ X, ((X * Xᵀ)⁻¹.trace - (1 - β) / β) ^ 2 ∂μC ≤ C / (M : ℝ) ^ 2) ∧
      Integrable (fun X : Matrix (Fin m) (Fin M) ℝ ↦
        ((X * Xᵀ)⁻¹ * (X * Xᵀ)⁻¹).trace) μC ∧
      (∫ X, ((X * Xᵀ)⁻¹ * (X * Xᵀ)⁻¹).trace ∂μC ≤ C / (M : ℝ)) := by
  let M₀ : ℕ := max (Nat.ceil (8 / η)) 1
  let C : ℝ := max (20 / η ^ 4 + 16 / η ^ 3) (4 / η ^ 3)
  refine ⟨M₀, C, by positivity, fun M s hM hs ↦ ?_⟩
  dsimp only
  set m := M - s
  set β := (s : ℝ) / (M : ℝ)
  set μC := stdGaussianMatrix m M
  have hM1 : 1 ≤ M := le_trans (le_max_right _ _) hM
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM8 : 8 ≤ η * (M : ℝ) := by
    have hle : 8 / η ≤ (M : ℝ) :=
      (Nat.le_ceil (8 / η)).trans (Nat.cast_le.mpr (le_trans (le_max_left _ _) hM))
    linarith [(div_le_iff₀ hη0).mp hle]
  rcases mem_centralOverlapSet.mp hs with ⟨hs_lo, hs_hi⟩
  have hs_ge8 : (8 : ℝ) ≤ (s : ℝ) := hM8.trans hs_lo
  have hs_pos : (0 : ℝ) < (s : ℝ) := by linarith
  have hs_le_M : s ≤ M := by exact_mod_cast (show (s : ℝ) ≤ (M : ℝ) by nlinarith)
  have hm_le_M : m ≤ M := Nat.sub_le M s
  have hm_real : (m : ℝ) = (M : ℝ) - (s : ℝ) := Nat.cast_sub hs_le_M
  have hn_gt : (m : ℝ) + 3 < (M : ℝ) := by linarith
  have hs_sub1 : (η / 2) * (M : ℝ) ≤ (s : ℝ) - 1 := by linarith
  have hs_sub3 : (η / 2) * (M : ℝ) ≤ (s : ℝ) - 3 := by linarith
  have hsub_eq : (M : ℝ) - (m : ℝ) = (s : ℝ) := by linarith
  set ν := nonsingularWishartMeasure (M : ℝ) (1 : Matrix (Fin m) (Fin m) ℝ)
  have hmap : μC.map gaussianGram = ν :=
    map_gaussianGram_stdGaussianMatrix_eq_nonsingular hm_le_M
  let f₁ : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) → ℝ :=
    fun W ↦ (W : Matrix (Fin m) (Fin m) ℝ)⁻¹.trace
  let f₂ : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) → ℝ :=
    fun W ↦ ((W : Matrix (Fin m) (Fin m) ℝ)⁻¹ * (W : Matrix (Fin m) (Fin m) ℝ)⁻¹).trace
  have hmem_ν : MemLp f₁ 2 ν :=
    memLp_two_trace_inv_nonsingularWishartMeasure_one (p := m) (n := (M : ℝ)) hn_gt
  have hmeas_f₁ : AEStronglyMeasurable f₁ (μC.map gaussianGram) :=
    hmap.symm ▸ hmem_ν.aestronglyMeasurable
  have hmem_C : MemLp (fun X : Matrix (Fin m) (Fin M) ℝ ↦ (X * Xᵀ)⁻¹.trace) 2 μC := by
    have h : MemLp f₁ 2 (μC.map gaussianGram) := hmap.symm ▸ hmem_ν
    rw [memLp_map_measure_iff hmeas_f₁ (measurable_gaussianGram m M).aemeasurable] at h
    simpa only [Function.comp_def, f₁, gaussianGram_coe] using h
  have hint_sq_sub : Integrable (fun X : Matrix (Fin m) (Fin M) ℝ ↦
      ((X * Xᵀ)⁻¹.trace - (1 - β) / β) ^ 2) μC :=
    (hmem_C.sub (memLp_const ((1 - β) / β))).integrable_sq
  have hmean_C : ∫ X, (X * Xᵀ)⁻¹.trace ∂μC = (m : ℝ) / ((s : ℝ) - 1) := by
    have hpush := integral_map (μ := μC) (φ := gaussianGram) (f := f₁)
      (measurable_gaussianGram m M).aemeasurable hmeas_f₁
    rw [hmap] at hpush
    have hiw_eq : inverseWishartMeasure (M : ℝ) (1 : Matrix (Fin m) (Fin m) ℝ) =
        ν.map symmetricInv := by rw [inverseWishartMeasure_def, inv_one]
    let trL : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) →L[ℝ] ℝ :=
      (Matrix.traceLinearMap (Fin m) ℝ ℝ ∘ₗ
        (selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)).subtype).toContinuousLinearMap
    have hpush2 := integral_map (μ := ν) (φ := symmetricInv)
      (f := fun B : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) ↦
        (B : Matrix (Fin m) (Fin m) ℝ).trace)
      measurable_symmetricInv.aemeasurable trL.continuous.aestronglyMeasurable
    rw [← hiw_eq] at hpush2
    have hcomm := trL.integral_comp_comm
      (integrable_id_inverseWishartMeasure (p := m) (n := (M : ℝ)) Matrix.PosDef.one (by linarith))
    have hwish : ∫ W, f₁ W ∂ν = (m : ℝ) / ((s : ℝ) - 1) := by
      have h1 : ∫ W, f₁ W ∂ν = ∫ B : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ),
          (B : Matrix (Fin m) (Fin m) ℝ).trace ∂inverseWishartMeasure (M : ℝ) 1 := by
        simpa only [f₁, coe_symmetricInv] using hpush2.symm
      rw [h1, show (∫ B : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ),
          (B : Matrix (Fin m) (Fin m) ℝ).trace ∂inverseWishartMeasure (M : ℝ) 1) =
          trL (∫ B, B ∂inverseWishartMeasure (M : ℝ) 1) from hcomm,
        integral_id_inverseWishartMeasure Matrix.PosDef.one (by linarith)]
      have hsub : (M : ℝ) - (m : ℝ) - 1 = (s : ℝ) - 1 := by linarith
      simp [trL, hsub, Matrix.trace_one, div_eq_inv_mul]
    simpa only [f₁, gaussianGram_coe] using hpush.symm.trans hwish
  have hvar_C : Var[fun X : Matrix (Fin m) (Fin M) ℝ ↦ (X * Xᵀ)⁻¹.trace; μC] =
      2 * (m : ℝ) / (((s : ℝ) - 1) ^ 2 * ((s : ℝ) - 3)) +
        2 * (m : ℝ) * ((m : ℝ) - 1) /
          ((s : ℝ) * ((s : ℝ) - 1) ^ 2 * ((s : ℝ) - 3)) := by
    have hpush := variance_map (μ := μC) (Y := gaussianGram) (X := f₁)
      hmeas_f₁.aemeasurable (measurable_gaussianGram m M).aemeasurable
    rw [hmap] at hpush
    have hwish := variance_trace_inv_nonsingularWishartMeasure_one (p := m) (n := (M : ℝ)) hn_gt
    rw [hsub_eq] at hwish
    simpa only [Function.comp_def, f₁, gaussianGram_coe] using hpush.symm.trans hwish
  have hbeta_eq : (1 - β) / β = (m : ℝ) / (s : ℝ) := by
    simp only [β]; field_simp [hMpos.ne', hs_pos.ne']; linarith
  have hbias_le :
      ((∫ X, (X * Xᵀ)⁻¹.trace ∂μC) - (1 - β) / β) ^ 2 ≤ 4 / (η ^ 4 * (M : ℝ) ^ 2) := by
    rw [hmean_C, hbeta_eq]
    have hs1_pos : (0 : ℝ) < (s : ℝ) - 1 := by linarith
    have hdiff : (m : ℝ) / ((s : ℝ) - 1) - (m : ℝ) / (s : ℝ) =
        (m : ℝ) / ((s : ℝ) * ((s : ℝ) - 1)) := by field_simp [hs_pos.ne', hs1_pos.ne']; ring
    rw [hdiff]
    have hden : (η ^ 2 / 2) * (M : ℝ) ^ 2 ≤ (s : ℝ) * ((s : ℝ) - 1) := by
      have := mul_le_mul hs_lo hs_sub1 (by positivity) hs_pos.le; linarith
    have hquot : (m : ℝ) / ((s : ℝ) * ((s : ℝ) - 1)) ≤ 2 / (η ^ 2 * (M : ℝ)) := by
      calc _ ≤ (M : ℝ) / ((η ^ 2 / 2) * (M : ℝ) ^ 2) :=
            div_le_div₀ hMpos.le (Nat.cast_le.mpr hm_le_M) (by positivity) hden
        _ = 2 / (η ^ 2 * (M : ℝ)) := by field_simp [hη0.ne', hMpos.ne']
    calc _ ≤ (2 / (η ^ 2 * (M : ℝ))) ^ 2 :=
          pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) (mul_pos hs_pos hs1_pos).le) hquot 2
      _ = 4 / (η ^ 4 * (M : ℝ) ^ 2) := by ring
  have hvar_le :
      Var[fun X : Matrix (Fin m) (Fin M) ℝ ↦ (X * Xᵀ)⁻¹.trace; μC] ≤
        (16 / η ^ 3 + 16 / η ^ 4) / (M : ℝ) ^ 2 := by
    rw [hvar_C]
    have hnum_mm : (m : ℝ) * ((m : ℝ) - 1) ≤ (M : ℝ) ^ 2 := by
      by_cases hm0 : m = 0
      · rw [hm0]; simp
      · have : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hm0)
        have : (m : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hm_le_M
        nlinarith
    have hden1 : (η / 2) ^ 3 * (M : ℝ) ^ 3 ≤ ((s : ℝ) - 1) ^ 2 * ((s : ℝ) - 3) := by
      have := mul_le_mul (pow_le_pow_left₀ (by positivity) hs_sub1 2) hs_sub3
        (by positivity) (sq_nonneg _)
      linarith
    have hterm1 : 2 * (m : ℝ) / (((s : ℝ) - 1) ^ 2 * ((s : ℝ) - 3)) ≤
        16 / (η ^ 3 * (M : ℝ) ^ 2) := by
      calc _ ≤ 2 * (M : ℝ) / ((η / 2) ^ 3 * (M : ℝ) ^ 3) :=
            div_le_div₀ (by positivity) (by linarith [Nat.cast_le (α := ℝ).mpr hm_le_M])
              (by positivity) hden1
        _ = 16 / (η ^ 3 * (M : ℝ) ^ 2) := by field_simp [hη0.ne', hMpos.ne']; norm_num
    have hden2 : (η ^ 4 / 8) * (M : ℝ) ^ 4 ≤ (s : ℝ) * ((s : ℝ) - 1) ^ 2 * ((s : ℝ) - 3) := by
      have := mul_le_mul hs_lo hden1 (by positivity) hs_pos.le; linarith
    have hterm2 : 2 * (m : ℝ) * ((m : ℝ) - 1) / ((s : ℝ) * ((s : ℝ) - 1) ^ 2 * ((s : ℝ) - 3)) ≤
        16 / (η ^ 4 * (M : ℝ) ^ 2) := by
      calc _ = (2 * ((m : ℝ) * ((m : ℝ) - 1))) /
            ((s : ℝ) * ((s : ℝ) - 1) ^ 2 * ((s : ℝ) - 3)) := by
            ring
        _ ≤ (2 * (M : ℝ) ^ 2) / ((η ^ 4 / 8) * (M : ℝ) ^ 4) :=
            div_le_div₀ (by positivity) (by linarith) (by positivity) hden2
        _ = 16 / (η ^ 4 * (M : ℝ) ^ 2) := by field_simp [hη0.ne', hMpos.ne']; ring
    have hsum : 16 / (η ^ 3 * (M : ℝ) ^ 2) + 16 / (η ^ 4 * (M : ℝ) ^ 2) =
        (16 / η ^ 3 + 16 / η ^ 4) / (M : ℝ) ^ 2 := by field_simp [hη0.ne', hMpos.ne']
    linarith
  have hmse_eq :
      ∫ X, ((X * Xᵀ)⁻¹.trace - (1 - β) / β) ^ 2 ∂μC =
        Var[fun X : Matrix (Fin m) (Fin M) ℝ ↦ (X * Xᵀ)⁻¹.trace; μC] +
          ((∫ X, (X * Xᵀ)⁻¹.trace ∂μC) - (1 - β) / β) ^ 2 := by
    let g : Matrix (Fin m) (Fin M) ℝ → ℝ := fun X ↦ (X * Xᵀ)⁻¹.trace
    have hg_int : Integrable g μC := hmem_C.integrable one_le_two
    have hg2_int : Integrable (fun X ↦ g X ^ 2) μC := hmem_C.integrable_sq
    rw [ProbabilityTheory.variance_eq_sub hmem_C]
    simp only [Pi.pow_apply]
    have hsub_int : Integrable (fun X ↦ g X ^ 2 - (2 * ((1 - β) / β)) * g X) μC :=
      hg2_int.sub (hg_int.const_mul _)
    have hexp : ∫ X, (g X - (1 - β) / β) ^ 2 ∂μC =
        ∫ X, ((g X ^ 2 - (2 * ((1 - β) / β)) * g X) + ((1 - β) / β) ^ 2) ∂μC :=
      integral_congr_ae (Filter.Eventually.of_forall fun X ↦ by ring)
    change ∫ X, (g X - (1 - β) / β) ^ 2 ∂μC =
      (∫ X, g X ^ 2 ∂μC - (∫ X, g X ∂μC) ^ 2) + ((∫ X, g X ∂μC) - (1 - β) / β) ^ 2
    rw [hexp, integral_add hsub_int (integrable_const _),
      integral_sub hg2_int (hg_int.const_mul _), integral_const_mul, integral_const,
      probReal_univ, one_smul]
    ring
  have hmse_le : ∫ X, ((X * Xᵀ)⁻¹.trace - (1 - β) / β) ^ 2 ∂μC ≤ C / (M : ℝ) ^ 2 := by
    rw [hmse_eq]
    have hcomb : (16 / η ^ 3 + 16 / η ^ 4) / (M : ℝ) ^ 2 + 4 / (η ^ 4 * (M : ℝ) ^ 2) =
        (20 / η ^ 4 + 16 / η ^ 3) / (M : ℝ) ^ 2 := by field_simp [hη0.ne', hMpos.ne']; ring
    calc _ ≤ (16 / η ^ 3 + 16 / η ^ 4) / (M : ℝ) ^ 2 + 4 / (η ^ 4 * (M : ℝ) ^ 2) :=
          add_le_add hvar_le hbias_le
      _ = (20 / η ^ 4 + 16 / η ^ 3) / (M : ℝ) ^ 2 := hcomb
      _ ≤ C / (M : ℝ) ^ 2 := div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  have hint2_ν : Integrable f₂ ν :=
    integrable_trace_inv_sq_nonsingularWishartMeasure_one (p := m) (n := (M : ℝ)) hn_gt
  have hmeas_f₂ : AEStronglyMeasurable f₂ (μC.map gaussianGram) :=
    hmap.symm ▸ hint2_ν.aestronglyMeasurable
  have hint2_C : Integrable (fun X : Matrix (Fin m) (Fin M) ℝ ↦
      ((X * Xᵀ)⁻¹ * (X * Xᵀ)⁻¹).trace) μC := by
    have h : Integrable f₂ (μC.map gaussianGram) := hmap.symm ▸ hint2_ν
    simpa only [Function.comp_def, f₂, gaussianGram_coe] using
      (integrable_map_measure hmeas_f₂ (measurable_gaussianGram m M).aemeasurable).mp h
  have hint2_le : ∫ X, ((X * Xᵀ)⁻¹ * (X * Xᵀ)⁻¹).trace ∂μC ≤ C / (M : ℝ) := by
    have hpush := integral_map (μ := μC) (φ := gaussianGram) (f := f₂)
      (measurable_gaussianGram m M).aemeasurable hmeas_f₂
    rw [hmap] at hpush
    have hwish := integral_trace_inv_sq_nonsingularWishartMeasure_one (p := m) (n := (M : ℝ)) hn_gt
    rw [hsub_eq] at hwish
    have heq : ∫ X, ((X * Xᵀ)⁻¹ * (X * Xᵀ)⁻¹).trace ∂μC =
        (m : ℝ) * ((M : ℝ) - 1) / ((s : ℝ) * ((s : ℝ) - 1) * ((s : ℝ) - 3)) := by
      simpa only [f₂, gaussianGram_coe] using hpush.symm.trans hwish
    rw [heq]
    have hnum : (m : ℝ) * ((M : ℝ) - 1) ≤ (M : ℝ) ^ 2 := by
      have : (m : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hm_le_M; nlinarith
    have hden : (η ^ 3 / 4) * (M : ℝ) ^ 3 ≤ (s : ℝ) * ((s : ℝ) - 1) * ((s : ℝ) - 3) := by
      have hs1_nn : (0 : ℝ) ≤ (s : ℝ) - 1 := by linarith
      have h12 := mul_le_mul hs_lo hs_sub1 (by positivity) hs_pos.le
      have h123 := mul_le_mul h12 hs_sub3 (by positivity) (mul_nonneg hs_pos.le hs1_nn)
      linarith
    calc _ ≤ (M : ℝ) ^ 2 / ((η ^ 3 / 4) * (M : ℝ) ^ 3) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = (4 / η ^ 3) / (M : ℝ) := by field_simp [hη0.ne', hMpos.ne']
      _ ≤ C / (M : ℝ) := div_le_div_of_nonneg_right (le_max_right _ _) hMpos.le
  exact ⟨hint_sq_sub, hmse_le, hint2_C, hint2_le⟩

end InverseWishartConcentration

end Papers.arxiv_2609_28198

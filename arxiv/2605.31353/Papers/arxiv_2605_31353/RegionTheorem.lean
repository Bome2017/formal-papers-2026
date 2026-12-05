module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Geng, Wenyi Zhang, "Sensing with Random
   Signals: The Role of Time Sharing", arXiv:2605.31353 (v1), https://arxiv.org/abs/2605.31353v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_31353.DiscreteDefs

import PaperLib.Geometry.Convex.FenchelCaratheodory
import PaperLib.InformationTheory.ChannelCapacity.Converse
import PaperLib.InformationTheory.Entropy.Conditional
import Mathlib.Analysis.LocallyConvex.Separation
import Papers.arxiv_2605_31353.ConstantComposition
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Single-Letter Communication--Sensing Region Theorem (§III & Appendices A--B)

Formalization of Proposition 1 (marginal invariance), Lemma 1 (convexity of symbol-unaware sensing
mutual information $D(P_X) = I(S; V)$), the Fenchel--Eggleston binary time-sharing cardinality
bound $|\mathcal{Q}| \le 2$, and Theorem 1 (single-letter communication--sensing region and upper
concave envelope characterization) of `arXiv:2605.31353v1` (*Sensing with Random Signals: The Role
of Time Sharing*) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2605_31353.prop_marginal_invariance_block`,
  `Papers.arxiv_2605_31353.prop_marginal_invariance`.
- `Papers.arxiv_2605_31353.lemma_sensRate_convex`,
  `Papers.arxiv_2605_31353.sensRate_bind_le`.
- `Papers.arxiv_2605_31353.isCompact_singleModeISACSet`,
  `Papers.arxiv_2605_31353.isPreconnected_singleModeISACSet`,
  `Papers.arxiv_2605_31353.exists_binary_timeSharing_of_mem_convexHull`,
  `Papers.arxiv_2605_31353.isCompact_singleLetterISACRegion`,
  `Papers.arxiv_2605_31353.isClosed_singleLetterISACRegion`,
  `Papers.arxiv_2605_31353.mem_singleLetterISACRegion_of_finite_timeSharing`.
- `Papers.arxiv_2605_31353.isAchievableISACPair_of_lt`,
  `Papers.arxiv_2605_31353.mem_singleLetterISACRegion_of_tendsto_codes`,
  `Papers.arxiv_2605_31353.mem_singleLetterISACRegion_of_isAchievableISACPair`,
  `Papers.arxiv_2605_31353.thm_main_region`,
  `Papers.arxiv_2605_31353.mem_singleLetterISACRegion_iff_upperConcaveFrontier`,
  `Papers.arxiv_2605_31353.witness_thm_main_region`.

## Source correspondence

`full_v1.tex` (`arXiv:2605.31353v1`):
- §III (L145--165) & Appendix A (L693--718): Proposition 1 (marginal invariance).
- Appendix B (L808--836): Lemma 1 (convexity of $D(P_X) = I(S; V)$).
- Remark 2 (L213--215) & Appendix B (L946--975): compactness, connectedness, and binary
  time-sharing bound $|\mathcal{Q}| \le 2$.
- §III (L170--211) & Appendix B (L720--982): Theorem 1 (achievability, converse, region equality,
  and upper concave envelope boundary).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_31353

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory InformationTheory Set

section MarginalInvariance

/-- **Proposition 1 (block-level marginal invariance)**: two joint channels `W` and `W'` sharing
the same communication marginal and sensing marginal induce identical $n$-letter communication
output laws and identical coordinatewise state-sensing laws for every blocklength `n`, codeword
`x`, and coordinate `i`. -/
theorem prop_marginal_invariance_block {X S Y V : Type*} (pS : PMF S)
    (W W' : DiscreteChannel (X × S) (Y × V))
    (hWc : commMarginal pS W = commMarginal pS W')
    (hWs : sensMarginal W = sensMarginal W')
    (n : ℕ) (x : Fin n → X) (i : Fin n) :
    (blockJointLaw n pS W x).map (fun z ↦ z.2.1) =
      (blockJointLaw n pS W' x).map (fun z ↦ z.2.1) ∧
    (blockJointLaw n pS W x).map (fun z ↦ (z.1 i, z.2.2 i)) =
      (blockJointLaw n pS W' x).map (fun z ↦ (z.1 i, z.2.2 i)) := by
  rw [map_commOutput_blockJointLaw, map_commOutput_blockJointLaw,
    map_sensCoord_blockJointLaw, map_sensCoord_blockJointLaw, hWc, hWs]
  exact ⟨rfl, rfl⟩

/-- **Proposition 1 (region marginal invariance)**: two joint channels `W` and `W'` sharing the
same communication and sensing marginals have identical achievable ISAC pairs and identical
single-letter regions. -/
theorem prop_marginal_invariance {X S Y V : Type*} [Fintype X] [Fintype S] [Fintype Y]
    [Fintype V] (pS : PMF S) (W W' : DiscreteChannel (X × S) (Y × V))
    (hWc : commMarginal pS W = commMarginal pS W')
    (hWs : sensMarginal W = sensMarginal W') :
    (∀ R D, IsAchievableISACPair pS W R D ↔ IsAchievableISACPair pS W' R D) ∧
    singleLetterISACRegion pS W = singleLetterISACRegion pS W' := by
  refine ⟨fun R D ↦ ?_, ?_⟩
  · simp only [isAchievableISACPair_def, hWc, hWs]
  · ext z
    simp only [mem_singleLetterISACRegion_iff, condCommMutualInfo_def, commRate_def, hWc, hWs]

end MarginalInvariance

section SensRateConvexity

/-- **Lemma 1 (convexity of symbol-unaware sensing mutual information)**: for fixed state law `pS`
and sensing marginal `Ws`, the sensing rate `sensRate pS Ws` is convex in the input distribution
`pX`. -/
theorem lemma_sensRate_convex {X S V : Type*} [Fintype S] [Fintype V]
    {a b : ℝ≥0} (hab : a + b = 1) (pS : PMF S) (Ws : DiscreteChannel (X × S) V)
    (p₁ p₂ : PMF X) :
    sensRate pS Ws (p₁.mix hab p₂) ≤
      (a : ℝ) * sensRate pS Ws p₁ + (b : ℝ) * sensRate pS Ws p₂ := by
  rw [sensRate_def, sensRate_def, sensRate_def, sensingStateChannel_mix hab p₁ p₂ Ws]
  exact channelMutualInfo_channelMix_le hab pS _ _

private lemma sensRate_bind_le_fin : ∀ (n : ℕ) {X S V : Type*} [Fintype S] [Fintype V]
    (pS : PMF S) (Ws : DiscreteChannel (X × S) V) (q : PMF (Fin n)) (f : Fin n → PMF X),
    sensRate pS Ws (q.bind f) ≤ ∑ i : Fin n, (q i).toReal * sensRate pS Ws (f i) := by
  intro n
  induction n with
  | zero => intro X S V _ _ pS Ws q; exact Fin.elim0 q.support_nonempty.choose
  | succ m ih =>
      intro X S V _ _ pS Ws q f
      have hsum_er : q 0 + ∑ i : Fin m, q i.succ = 1 := by
        simpa [Fin.sum_univ_succ] using (tsum_fintype q).symm.trans q.tsum_coe
      set u : ℝ≥0 := (q 0).toNNReal
      set v : ℝ≥0 := (∑ i : Fin m, q i.succ).toNNReal
      have hu_coe : (u : ℝ≥0∞) = q 0 := ENNReal.coe_toNNReal (q.apply_ne_top 0)
      have hv_coe : (v : ℝ≥0∞) = ∑ i : Fin m, q i.succ :=
        ENNReal.coe_toNNReal (ENNReal.sum_ne_top.mpr fun i _ ↦ q.apply_ne_top i.succ)
      by_cases hv : v = 0
      · have hv0 : ∑ i : Fin m, q i.succ = 0 := by rw [← hv_coe, hv, ENNReal.coe_zero]
        have hzero : ∀ i : Fin m, q i.succ = 0 := fun i ↦
          Finset.sum_eq_zero_iff.mp hv0 i (Finset.mem_univ i)
        have hq0 : q 0 = 1 := by simpa [hv0] using hsum_er
        have hq_pure : q = PMF.pure 0 := by
          ext i; cases i using Fin.cases with
          | zero => simp [hq0]
          | succ j => simp [hzero j, Fin.succ_ne_zero]
        rw [hq_pure, PMF.pure_bind, Fin.sum_univ_succ]
        simp [Fin.succ_ne_zero]
      · have huv1 : u + v = 1 := by
          apply ENNReal.coe_injective; push_cast; rw [hu_coe, hv_coe]; exact hsum_er
        let q' : PMF (Fin m) := PMF.ofFintype (fun i : Fin m ↦ ((q i.succ).toNNReal / v : ℝ≥0∞))
          (by rw [← ENNReal.sum_div,
              Finset.sum_congr rfl fun i _ ↦ ENNReal.coe_toNNReal (q.apply_ne_top i.succ), hv_coe]
              exact ENNReal.div_self (hv_coe ▸ by simp [hv]) (hv_coe ▸ ENNReal.coe_ne_top))
        have hq_mix : q = (PMF.pure 0).mix huv1 (q'.map Fin.succ) := by
          ext i; rw [PMF.mix_apply, PMF.pure_apply, PMF.map_apply, tsum_fintype]
          cases i using Fin.cases with
          | zero =>
              have h0 : ∀ b : Fin m, ¬((0 : Fin (m + 1)) = b.succ) := fun b h ↦
                Fin.succ_ne_zero b h.symm
              simp [h0, hu_coe]
          | succ j =>
              have h1 : ∀ b : Fin m, (j.succ = b.succ) = (b = j) := fun b ↦
                propext ⟨fun h ↦ (Fin.succ_injective (n := m) h).symm, fun h ↦ h ▸ rfl⟩
              simp only [Fin.succ_ne_zero j, ↓reduceIte, mul_zero, zero_add, h1,
                Finset.sum_ite_eq', Finset.mem_univ, q', PMF.ofFintype_apply,
                ENNReal.coe_toNNReal (q.apply_ne_top j.succ)]
              exact (ENNReal.mul_div_cancel (ENNReal.coe_ne_zero.mpr hv) ENNReal.coe_ne_top).symm
        have hbind_mix : q.bind f = (f 0).mix huv1 (q'.bind (f ∘ Fin.succ)) := by
          rw [hq_mix]; ext x
          simp only [PMF.bind_apply, PMF.mix_apply, add_mul, tsum_add, PMF.pure_apply]
          congr 1
          · rw [tsum_fintype, Finset.sum_eq_single 0 (fun i _ hi ↦ by simp [hi])
              (fun h ↦ absurd (Finset.mem_univ 0) h)]; simp
          · have h1 : (q'.map Fin.succ).bind f = q'.bind (f ∘ Fin.succ) := PMF.bind_map ..
            have h2 := congrArg (fun μ : PMF X ↦ (v : ℝ≥0∞) * μ x) h1
            simpa only [PMF.bind_apply, ← ENNReal.tsum_mul_left, mul_assoc] using h2
        rw [hbind_mix, Fin.sum_univ_succ]
        have hih : sensRate pS Ws (q'.bind (f ∘ Fin.succ)) ≤
            ∑ i : Fin m, (q' i).toReal * sensRate pS Ws (f i.succ) :=
          ih pS Ws q' (f ∘ Fin.succ)
        calc sensRate pS Ws ((f 0).mix huv1 (q'.bind (f ∘ Fin.succ)))
            ≤ (u : ℝ) * sensRate pS Ws (f 0) +
                (v : ℝ) * sensRate pS Ws (q'.bind (f ∘ Fin.succ)) :=
              lemma_sensRate_convex huv1 pS Ws (f 0) _
          _ ≤ (u : ℝ) * sensRate pS Ws (f 0) +
                (v : ℝ) * ∑ i : Fin m, (q' i).toReal * sensRate pS Ws (f i.succ) := by gcongr
          _ = (q 0).toReal * sensRate pS Ws (f 0) +
                ∑ i : Fin m, (q i.succ).toReal * sensRate pS Ws (f i.succ) := by
              have hu_real : (u : ℝ) = (q 0).toReal := ENNReal.coe_toNNReal_eq_toReal (q 0)
              rw [hu_real, Finset.mul_sum]; congr 1
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              simp only [q', PMF.ofFintype_apply, ENNReal.toReal_div,
                ENNReal.coe_toNNReal (q.apply_ne_top i.succ), ENNReal.coe_toReal, ← mul_assoc,
                mul_div_cancel₀ _ (NNReal.coe_ne_zero.mpr hv)]

/-- **Finite Jensen inequality for `sensRate`**: for any finite index type `ι`, distribution
`q : PMF ι`, and family `f : ι → PMF X`, `sensRate pS Ws (q.bind f)` is bounded above by the
`q`-expectation of `sensRate pS Ws (f i)`. -/
theorem sensRate_bind_le {X S V ι : Type*} [Fintype S] [Fintype V] [Fintype ι]
    (pS : PMF S) (Ws : DiscreteChannel (X × S) V) (q : PMF ι) (f : ι → PMF X) :
    sensRate pS Ws (q.bind f) ≤ ∑ i : ι, (q i).toReal * sensRate pS Ws (f i) := by
  classical
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hbind : q.bind f = (q.map e).bind (f ∘ e.symm) := by
    rw [PMF.bind_map]; congr 1; funext i; simp
  rw [hbind, ← e.symm.sum_comp]
  refine (sensRate_bind_le_fin (Fintype.card ι) pS Ws (q.map e) (f ∘ e.symm)).trans_eq ?_
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hmap : (q.map e) k = q (e.symm k) := by
    rw [PMF.map_apply, tsum_fintype]
    have hEq : ∀ a : ι, (k = e a) = (a = e.symm k) := fun a ↦
      propext ⟨fun h ↦ (e.eq_symm_apply.mpr h.symm), fun h ↦ (e.eq_symm_apply.mp h).symm⟩
    simp [hEq]
  rw [hmap]; rfl

end SensRateConvexity

section SingleModeGeometry

private def simplexSet (X : Type*) [Fintype X] : Set (X → ℝ) :=
  {w : X → ℝ | (∀ x, 0 ≤ w x) ∧ ∑ x : X, w x = 1}

private lemma isCompact_simplexSet (X : Type*) [Fintype X] : IsCompact (simplexSet X) := by
  have hsub : simplexSet X ⊆ Set.pi Set.univ fun _ : X ↦ Set.Icc (0 : ℝ) 1 :=
    fun w ⟨hw0, hw1⟩ x _ ↦
      ⟨hw0 x, (Finset.single_le_sum (fun y _ ↦ hw0 y) (Finset.mem_univ x)).trans_eq hw1⟩
  have h1 : IsClosed {w : X → ℝ | ∀ x : X, 0 ≤ w x} := by
    rw [show {w : X → ℝ | ∀ x : X, 0 ≤ w x} = ⋂ x : X, {w : X → ℝ | 0 ≤ w x} from by ext; simp]
    exact isClosed_iInter fun x ↦ isClosed_le continuous_const (continuous_apply x)
  have h2 : IsClosed {w : X → ℝ | ∑ x : X, w x = 1} := isClosed_eq (by fun_prop) continuous_const
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset (h1.inter h2) hsub

private lemma convex_simplexSet (X : Type*) [Fintype X] : Convex ℝ (simplexSet X) :=
  fun _ ⟨h10, h11⟩ _ ⟨h20, h21⟩ a b ha hb hab ↦
    ⟨fun x ↦ add_nonneg (mul_nonneg ha (h10 x)) (mul_nonneg hb (h20 x)), by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, h11, h21, mul_one, hab]⟩

private def pmfOfSimplex {X : Type*} [Fintype X] {w : X → ℝ} (hw : w ∈ simplexSet X) : PMF X :=
  PMF.ofFintype (fun x ↦ ENNReal.ofReal (w x))
    (by rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hw.1 x), hw.2, ENNReal.ofReal_one])

private lemma toReal_pmfOfSimplex {X : Type*} [Fintype X] {w : X → ℝ} (hw : w ∈ simplexSet X) :
    (fun x ↦ (pmfOfSimplex hw x).toReal) = w :=
  funext fun x ↦ ENNReal.toReal_ofReal (hw.1 x)

private def commRateSimplexFn {X S Y V : Type*} [Fintype X] [Fintype Y]
    (pS : PMF S) (W : DiscreteChannel (X × S) (Y × V)) (w : X → ℝ) : ℝ :=
  ((∑ y : Y, Real.negMulLog (∑ x : X, w x * (commMarginal pS W x y).toReal)) -
    ∑ x : X, w x * pmfShannonEntropyReal (commMarginal pS W x)) / Real.log 2

private def sensRateSimplexFn {X S V : Type*} [Fintype X] [Fintype S] [Fintype V]
    (pS : PMF S) (Ws : DiscreteChannel (X × S) V) (w : X → ℝ) : ℝ :=
  ((∑ v : V, Real.negMulLog (∑ s : S, (pS s).toReal * ∑ x : X, w x * (Ws (x, s) v).toReal)) -
    ∑ s : S, (pS s).toReal *
      ∑ v : V, Real.negMulLog (∑ x : X, w x * (Ws (x, s) v).toReal)) / Real.log 2

private lemma continuous_singleModeSimplexMap {X S Y V : Type*} [Fintype X] [Fintype S]
    [Fintype Y] [Fintype V] (pS : PMF S) (W : DiscreteChannel (X × S) (Y × V)) :
    Continuous (fun w : X → ℝ ↦
      (commRateSimplexFn pS W w, sensRateSimplexFn pS (sensMarginal W) w)) := by
  refine Continuous.prodMk ?_ ?_
  · unfold commRateSimplexFn; fun_prop
  · unfold sensRateSimplexFn; fun_prop

private lemma commRateSimplexFn_toReal {X S Y V : Type*} [Fintype X] [Fintype Y]
    (pS : PMF S) (W : DiscreteChannel (X × S) (Y × V)) (pX : PMF X) :
    commRateSimplexFn pS W (fun x ↦ (pX x).toReal) = commRate pS W pX := by
  unfold commRateSimplexFn
  rw [commRate_def, channelMutualInfo_def, pmfShannonEntropyReal_def]
  simp_rw [← toReal_channelOutputPMF_apply]

private lemma sensRateSimplexFn_toReal {X S V : Type*} [Fintype X] [Fintype S] [Fintype V]
    (pS : PMF S) (Ws : DiscreteChannel (X × S) V) (pX : PMF X) :
    sensRateSimplexFn pS Ws (fun x ↦ (pX x).toReal) = sensRate pS Ws pX := by
  unfold sensRateSimplexFn
  rw [sensRate_def, channelMutualInfo_def, pmfShannonEntropyReal_def]
  have hsum : ∀ s v, (sensingStateChannel pX Ws s v).toReal =
      ∑ x : X, (pX x).toReal * (Ws (x, s) v).toReal := fun s v ↦ by
    rw [sensingStateChannel_apply, ENNReal.toReal_sum fun x _ ↦
      ENNReal.mul_ne_top (pX.apply_ne_top x) ((Ws (x, s)).apply_ne_top v)]
    exact Finset.sum_congr rfl fun x _ ↦ ENNReal.toReal_mul
  have hV : ∀ v : V, (channelOutputPMF pS (sensingStateChannel pX Ws) v).toReal =
      ∑ s : S, (pS s).toReal * ∑ x : X, (pX x).toReal * (Ws (x, s) v).toReal := fun v ↦ by
    rw [toReal_channelOutputPMF_apply]; exact Finset.sum_congr rfl fun s _ ↦ by rw [hsum s v]
  have hS : ∀ s : S, pmfShannonEntropyReal (sensingStateChannel pX Ws s) =
      ∑ v : V, Real.negMulLog (∑ x : X, (pX x).toReal * (Ws (x, s) v).toReal) := fun s ↦ by
    rw [pmfShannonEntropyReal_def]; exact Finset.sum_congr rfl fun v _ ↦ by rw [hsum s v]
  simp_rw [hV, hS]

private lemma singleModeISACSet_eq_image_simplex {X S Y V : Type*} [Fintype X] [Fintype S]
    [Fintype Y] [Fintype V] (pS : PMF S) (W : DiscreteChannel (X × S) (Y × V)) :
    singleModeISACSet pS W =
      (fun w : X → ℝ ↦ (commRateSimplexFn pS W w, sensRateSimplexFn pS (sensMarginal W) w)) ''
        simplexSet X := by
  ext z; simp only [mem_singleModeISACSet_iff, Set.mem_image]
  refine ⟨fun ⟨pX, hpX⟩ ↦ ⟨_, ⟨fun _ ↦ ENNReal.toReal_nonneg, pX.sum_toReal_eq_one⟩, by
      rw [commRateSimplexFn_toReal, sensRateSimplexFn_toReal, hpX]⟩,
    fun ⟨w, hw, hw_eq⟩ ↦ ⟨pmfOfSimplex hw, by
      rw [← commRateSimplexFn_toReal pS W (pmfOfSimplex hw),
        ← sensRateSimplexFn_toReal pS (sensMarginal W) (pmfOfSimplex hw),
        toReal_pmfOfSimplex hw, hw_eq]⟩⟩

/-- Compactness of the single-mode operating set $\mathcal{A}$ (Remark 2, Appendix B). -/
theorem isCompact_singleModeISACSet {X S Y V : Type*} [Fintype X] [Fintype S] [Fintype Y]
    [Fintype V] (pS : PMF S) (W : DiscreteChannel (X × S) (Y × V)) :
    IsCompact (singleModeISACSet pS W) := by
  rw [singleModeISACSet_eq_image_simplex]
  exact (isCompact_simplexSet X).image (continuous_singleModeSimplexMap pS W)

/-- Preconnectedness of the single-mode operating set $\mathcal{A}$ (Remark 2, Appendix B). -/
theorem isPreconnected_singleModeISACSet {X S Y V : Type*} [Fintype X] [Fintype S] [Fintype Y]
    [Fintype V] (pS : PMF S) (W : DiscreteChannel (X × S) (Y × V)) :
    IsPreconnected (singleModeISACSet pS W) := by
  rw [singleModeISACSet_eq_image_simplex]
  exact (convex_simplexSet X).isPreconnected.image _
    (continuous_singleModeSimplexMap pS W).continuousOn

/-- **Fenchel--Eggleston binary time-sharing cardinality bound (`|Q| ≤ 2`)**: every point in
`convexHull ℝ (singleModeISACSet pS W)` is achieved by a binary time-sharing law on `Fin 2`. -/
theorem exists_binary_timeSharing_of_mem_convexHull {X S Y V : Type*} [Fintype X] [Fintype S]
    [Fintype Y] [Fintype V] (pS : PMF S) (W : DiscreteChannel (X × S) (Y × V))
    {z : ℝ × ℝ} (hz : z ∈ convexHull ℝ (singleModeISACSet pS W)) :
    ∃ (pQ : PMF (Fin 2)) (pXgQ : Fin 2 → PMF X),
      z = (condCommMutualInfo pS W pQ pXgQ, condSensMutualInfo pS (sensMarginal W) pQ pXgQ) := by
  obtain ⟨k, hk, v, w, hv, hw0, hw1, hsum⟩ :=
    Convex.exists_fin_le_finrank_convex_combination_of_isPreconnected
      (isPreconnected_singleModeISACSet pS W) hz
  rw [Module.finrank_prod, Module.finrank_self] at hk
  have hk_ne0 : k ≠ 0 := fun h0 ↦ by subst h0; simp at hw1
  rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl
  · obtain ⟨p₀, hp₀⟩ := (mem_singleModeISACSet_iff pS W (v 0)).mp (hv 0)
    refine ⟨PMF.pure 0, fun _ ↦ p₀, ?_⟩
    rw [← hsum, Fin.sum_univ_one, show w 0 = 1 by simpa using hw1, one_smul, ← hp₀]
    ext <;> simp [condCommMutualInfo_def, condSensMutualInfo_def]
  · obtain ⟨p₀, hp₀⟩ := (mem_singleModeISACSet_iff pS W (v 0)).mp (hv 0)
    obtain ⟨p₁, hp₁⟩ := (mem_singleModeISACSet_iff pS W (v 1)).mp (hv 1)
    have hw_mem : w ∈ simplexSet (Fin 2) := ⟨hw0, hw1⟩
    refine ⟨pmfOfSimplex hw_mem, ![p₀, p₁], ?_⟩
    have hpQ_toReal : ∀ i : Fin 2, (pmfOfSimplex hw_mem i).toReal = w i :=
      congrFun (toReal_pmfOfSimplex hw_mem)
    rw [← hsum, Fin.sum_univ_two, ← hp₀, ← hp₁]
    ext <;> simp [condCommMutualInfo_def, condSensMutualInfo_def, Fin.sum_univ_two, hpQ_toReal]

private lemma singleMode_nonneg_of_mem_convexHull {X S Y V : Type*} [Fintype X] [Fintype S]
    [Fintype Y] [Fintype V] (pS : PMF S) (W : DiscreteChannel (X × S) (Y × V))
    {u : ℝ × ℝ} (hu : u ∈ convexHull ℝ (singleModeISACSet pS W)) :
    0 ≤ u.1 ∧ 0 ≤ u.2 := by
  have hsub : singleModeISACSet pS W ⊆ {z : ℝ × ℝ | 0 ≤ z.1 ∧ 0 ≤ z.2} := fun z hz ↦ by
    obtain ⟨pX, rfl⟩ := (mem_singleModeISACSet_iff pS W z).mp hz
    exact ⟨commRate_nonneg pS W pX, sensRate_nonneg pS (sensMarginal W) pX⟩
  have hconv : Convex ℝ {z : ℝ × ℝ | 0 ≤ z.1 ∧ 0 ≤ z.2} := fun _ hx _ hy a b ha hb _ ↦
    ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),
      add_nonneg (mul_nonneg ha hx.2) (mul_nonneg hb hy.2)⟩
  exact convexHull_min hsub hconv hu

private lemma centerMass_pair_eq {Q : Type*} [Fintype Q] (pQ : PMF Q) (f g : Q → ℝ) :
    Finset.univ.centerMass (fun q : Q ↦ (pQ q).toReal) (fun q : Q ↦ (f q, g q)) =
      (∑ q : Q, (pQ q).toReal * f q, ∑ q : Q, (pQ q).toReal * g q) := by
  rw [Finset.centerMass_eq_of_sum_1 _ _ pQ.sum_toReal_eq_one]
  ext <;> simp [Prod.fst_sum, Prod.snd_sum]

private lemma mem_singleLetterISACRegion_iff_exists_mem_convexHull {X S Y V : Type*} [Fintype X]
    [Fintype S] [Fintype Y] [Fintype V] (pS : PMF S) (W : DiscreteChannel (X × S) (Y × V))
    (z : ℝ × ℝ) :
    z ∈ singleLetterISACRegion pS W ↔
      0 ≤ z.1 ∧ 0 ≤ z.2 ∧
        ∃ u ∈ convexHull ℝ (singleModeISACSet pS W), z.1 ≤ u.1 ∧ z.2 ≤ u.2 := by
  rw [mem_singleLetterISACRegion_iff]
  refine ⟨fun ⟨pQ, pXgQ, hz1, hz1_le, hz2, hz2_le⟩ ↦ ⟨hz1, hz2,
      (condCommMutualInfo pS W pQ pXgQ, condSensMutualInfo pS (sensMarginal W) pQ pXgQ),
      ?_, hz1_le, hz2_le⟩,
    fun ⟨hz1, hz2, u, hu, h1, h2⟩ ↦ ?_⟩
  · rw [condCommMutualInfo_def, condSensMutualInfo_def, ← centerMass_pair_eq]
    exact Finset.centerMass_mem_convexHull _ (fun _ _ ↦ ENNReal.toReal_nonneg)
      (by rw [pQ.sum_toReal_eq_one]; positivity)
      (fun q _ ↦ (mem_singleModeISACSet_iff pS W _).mpr ⟨pXgQ q, rfl⟩)
  · obtain ⟨pQ, pXgQ, rfl⟩ := exists_binary_timeSharing_of_mem_convexHull pS W hu
    exact ⟨pQ, pXgQ, hz1, h1, hz2, h2⟩

private lemma convex_singleLetterISACRegion {X S Y V : Type*} [Fintype X] [Fintype S]
    [Fintype Y] [Fintype V] (pS : PMF S) (W : DiscreteChannel (X × S) (Y × V)) :
    Convex ℝ (singleLetterISACRegion pS W) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  rw [mem_singleLetterISACRegion_iff_exists_mem_convexHull] at hz₁ hz₂ ⊢
  obtain ⟨hz₁1, hz₁2, u₁, hu₁, h11, h12⟩ := hz₁
  obtain ⟨hz₂1, hz₂2, u₂, hu₂, h21, h22⟩ := hz₂
  refine ⟨add_nonneg (mul_nonneg ha hz₁1) (mul_nonneg hb hz₂1),
    add_nonneg (mul_nonneg ha hz₁2) (mul_nonneg hb hz₂2),
    a • u₁ + b • u₂, convex_convexHull ℝ _ hu₁ hu₂ ha hb hab, ?_, ?_⟩
  · change a * z₁.1 + b * z₂.1 ≤ a * u₁.1 + b * u₂.1; gcongr
  · change a * z₁.2 + b * z₂.2 ≤ a * u₁.2 + b * u₂.2; gcongr

/-- Compactness of `singleLetterISACRegion pS W`. -/
theorem isCompact_singleLetterISACRegion {X S Y V : Type*} [Fintype X] [Fintype S] [Fintype Y]
    [Fintype V] (pS : PMF S) (W : DiscreteChannel (X × S) (Y × V)) :
    IsCompact (singleLetterISACRegion pS W) := by
  have heq : singleLetterISACRegion pS W =
      (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ (p.2.1 * p.1.1, p.2.2 * p.1.2)) ''
        (convexHull ℝ (singleModeISACSet pS W) ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) := by
    ext z; rw [mem_singleLetterISACRegion_iff_exists_mem_convexHull, Set.mem_image]
    constructor
    · rintro ⟨hz1, hz2, u, hu, h1, h2⟩
      obtain ⟨hu1, hu2⟩ := singleMode_nonneg_of_mem_convexHull pS W hu
      let a : ℝ := if u.1 = 0 then 0 else z.1 / u.1
      let b : ℝ := if u.2 = 0 then 0 else z.2 / u.2
      refine ⟨(u, (a, b)), ⟨hu, ?_, ?_⟩, ?_⟩
      · dsimp [a]; split_ifs with h0
        · exact ⟨le_rfl, zero_le_one⟩
        · exact ⟨div_nonneg hz1 hu1, (div_le_one (lt_of_le_of_ne hu1 (Ne.symm h0))).mpr h1⟩
      · dsimp [b]; split_ifs with h0
        · exact ⟨le_rfl, zero_le_one⟩
        · exact ⟨div_nonneg hz2 hu2, (div_le_one (lt_of_le_of_ne hu2 (Ne.symm h0))).mpr h2⟩
      · ext
        · dsimp [a]; split_ifs with h0
          · simp [h0]; linarith
          · exact div_mul_cancel₀ z.1 h0
        · dsimp [b]; split_ifs with h0
          · simp [h0]; linarith
          · exact div_mul_cancel₀ z.2 h0
    · rintro ⟨⟨u, ⟨a, b⟩⟩, ⟨hu, ⟨ha0, ha1⟩, ⟨hb0, hb1⟩⟩, rfl⟩
      obtain ⟨hu1, hu2⟩ := singleMode_nonneg_of_mem_convexHull pS W hu
      exact ⟨mul_nonneg ha0 hu1, mul_nonneg hb0 hu2, u, hu,
        mul_le_of_le_one_left hu1 ha1, mul_le_of_le_one_left hu2 hb1⟩
  rw [heq]
  exact ((isCompact_singleModeISACSet pS W).convexHull.prod
    (isCompact_Icc.prod isCompact_Icc)).image (by fun_prop)

/-- Closedness of `singleLetterISACRegion pS W`. -/
theorem isClosed_singleLetterISACRegion {X S Y V : Type*} [Fintype X] [Fintype S] [Fintype Y]
    [Fintype V] (pS : PMF S) (W : DiscreteChannel (X × S) (Y × V)) :
    IsClosed (singleLetterISACRegion pS W) :=
  (isCompact_singleLetterISACRegion pS W).isClosed

/-- Any rate-sensing pair dominated by a finite time-sharing law on an arbitrary finite alphabet `Q`
belongs to the binary time-sharing region `singleLetterISACRegion pS W`. -/
theorem mem_singleLetterISACRegion_of_finite_timeSharing {X S Y V Q : Type*} [Fintype X]
    [Fintype S] [Fintype Y] [Fintype V] [Fintype Q] (pS : PMF S)
    (W : DiscreteChannel (X × S) (Y × V)) (pQ : PMF Q) (pXgQ : Q → PMF X) {R D : ℝ}
    (hR0 : 0 ≤ R) (hR : R ≤ condCommMutualInfo pS W pQ pXgQ)
    (hD0 : 0 ≤ D) (hD : D ≤ condSensMutualInfo pS (sensMarginal W) pQ pXgQ) :
    (R, D) ∈ singleLetterISACRegion pS W := by
  rw [mem_singleLetterISACRegion_iff_exists_mem_convexHull]
  refine ⟨hR0, hD0,
    (condCommMutualInfo pS W pQ pXgQ, condSensMutualInfo pS (sensMarginal W) pQ pXgQ),
    ?_, hR, hD⟩
  rw [condCommMutualInfo_def, condSensMutualInfo_def, ← centerMass_pair_eq]
  exact Finset.centerMass_mem_convexHull _ (fun _ _ ↦ ENNReal.toReal_nonneg)
    (by rw [pQ.sum_toReal_eq_one]; positivity)
    (fun q _ ↦ (mem_singleModeISACSet_iff pS W _).mpr ⟨pXgQ q, rfl⟩)

end SingleModeGeometry

section Achievability

private lemma sum_pi_eval_mul_het {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] (μ : ∀ i, PMF (α i)) (i : ι) (g : α i → ℝ) :
    (∑ w : ∀ j, α j, (PMF.pi μ w).toReal * g (w i)) = ∑ a : α i, (μ i a).toReal * g a := by
  let eqv := (Equiv.piSplitAt i α).symm
  rw [← eqv.sum_comp, Fintype.sum_prod_type]
  have hsplit : ∀ (a : α i) (rest : ∀ k : {k // k ≠ i}, α k.1),
      (PMF.pi μ (eqv (a, rest))).toReal =
        (μ i a).toReal * (PMF.pi (fun k : {k // k ≠ i} ↦ μ k.1) rest).toReal := fun a rest ↦ by
    rw [PMF.pi_apply, PMF.pi_apply, ENNReal.toReal_prod, ENNReal.toReal_prod,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hi : eqv (a, rest) i = a := by simp [eqv]
    rw [hi]; congr 1; rw [← Finset.prod_coe_sort (Finset.univ.erase i)]
    let esub : ↥(Finset.univ.erase i) ≃ {k : ι // k ≠ i} :=
      { toFun := fun k ↦ ⟨k.1, (Finset.mem_erase.mp k.2).1⟩
        invFun := fun k ↦ ⟨k.1, Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [← esub.symm.prod_comp]
    exact Finset.prod_congr rfl fun k _ ↦ by
      have hk : eqv (a, rest) k.1 = rest k := by simp [eqv, k.2]
      change (μ k.1 (eqv (a, rest) k.1)).toReal = (μ k.1 (rest k)).toReal; rw [hk]
  have hterm : ∀ (a : α i) (rest : ∀ k : {k // k ≠ i}, α k.1),
      (PMF.pi μ (eqv (a, rest))).toReal * g (eqv (a, rest) i) =
        ((μ i a).toReal * g a) * (PMF.pi (fun k : {k // k ≠ i} ↦ μ k.1) rest).toReal :=
    fun a rest ↦ by
      have hi : eqv (a, rest) i = a := by simp [eqv]
      rw [hi, hsplit a rest]; ring
  simp_rw [hterm, ← Finset.mul_sum,
    (PMF.pi (fun k : {k // k ≠ i} ↦ μ k.1)).sum_toReal_eq_one, mul_one]

private lemma sum_fin_pi_eval_div {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ι → ℕ) (hM : ∀ i, 1 ≤ M i) (i : ι) (g : Fin (M i) → ℝ) :
    (∑ w : ∀ j, Fin (M j), g (w i)) / ((∏ j : ι, M j : ℕ) : ℝ) =
      (∑ a : Fin (M i), g a) / (M i : ℝ) := by
  have _ : ∀ j, Nonempty (Fin (M j)) := fun j ↦ Fin.pos_iff_nonempty.mp (hM j)
  let μ : ∀ j, PMF (Fin (M j)) := fun j ↦ PMF.uniformFintype (Fin (M j))
  have h := sum_pi_eval_mul_het μ i g
  have hpi : ∀ w : ∀ j, Fin (M j), (PMF.pi μ w).toReal = ((∏ j : ι, M j : ℕ) : ℝ)⁻¹ := fun w ↦ by
    rw [PMF.pi_apply, ENNReal.toReal_prod, Nat.cast_prod, ← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ by simp [μ, PMF.uniformFintype_apply]
  have hi : ∀ a : Fin (M i), (μ i a).toReal = (M i : ℝ)⁻¹ := fun a ↦ by
    simp [μ, PMF.uniformFintype_apply]
  simp_rw [hpi, hi, ← Finset.mul_sum, ← div_eq_inv_mul] at h; exact h

private lemma concat_subcodes_spec {X S Y V : Type*} [Fintype S] [Fintype Y] [Fintype V]
    (pS : PMF S) (W : DiscreteChannel (X × S) (Y × V))
    {K n : ℕ} (len : Fin K → ℕ) (hlen_pos : ∀ q, 1 ≤ len q) (hlen_sum : ∑ q : Fin K, len q = n)
    (hn_pos : 0 < n) (M : Fin K → ℕ) (hM : ∀ q, 1 ≤ M q) (p : Fin K → PMF X)
    (C : ∀ q : Fin K, ChannelBlockCode X Y (len q) (M q))
    (hcomp : ∀ q, isConstantComposition (hlen_pos q) (p q) (C q)) :
    ∃ (M_tot : ℕ) (C_tot : ChannelBlockCode X Y n M_tot),
      M_tot = ∏ q : Fin K, M q ∧ 1 ≤ M_tot ∧
      avgBlockError (commMarginal pS W) C_tot ≤
        ∑ q : Fin K, avgBlockError (commMarginal pS W) (C q) ∧
      (∑ q : Fin K, ((len q : ℝ) / (n : ℝ)) * sensRate pS (sensMarginal W) (p q)) ≤
        avgBlockSensing pS (sensMarginal W) C_tot := by
  classical
  let M_tot : ℕ := ∏ q : Fin K, M q
  have hM_tot : 1 ≤ M_tot := Finset.one_le_prod fun q _ ↦ hM q
  let eCoord : (Σ q : Fin K, Fin (len q)) ≃ Fin n :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma, hlen_sum])
  let eMsg : (∀ q : Fin K, Fin (M q)) ≃ Fin M_tot :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_pi, M_tot])
  let C_tot : ChannelBlockCode X Y n M_tot :=
    { encoder := fun m i ↦ (C (eCoord.symm i).1).encoder (eMsg.symm m (eCoord.symm i).1)
        (eCoord.symm i).2
      decoder := fun y ↦ eMsg fun q ↦ (C q).decoder fun j ↦ y (eCoord ⟨q, j⟩) }
  have hC_enc : ∀ (w : ∀ r : Fin K, Fin (M r)) (q : Fin K) (j : Fin (len q)),
      C_tot.encoder (eMsg w) (eCoord ⟨q, j⟩) = (C q).encoder (w q) j := fun w q j ↦ by
    dsimp only [C_tot]; rw [eCoord.symm_apply_apply, eMsg.symm_apply_apply]
  refine ⟨M_tot, C_tot, rfl, hM_tot, ?_, ?_⟩
  · let Wc := commMarginal pS W
    let invY : (∀ q : Fin K, Fin (len q) → Y) → (Fin n → Y) :=
      fun z i ↦ z (eCoord.symm i).1 (eCoord.symm i).2
    have hinvY : ∀ z q j, invY z (eCoord ⟨q, j⟩) = z q j := fun z q j ↦ by
      dsimp only [invY]; rw [eCoord.symm_apply_apply]
    let eY : (Fin n → Y) ≃ (∀ q : Fin K, Fin (len q) → Y) :=
      { toFun := fun y q j ↦ y (eCoord ⟨q, j⟩), invFun := invY,
        left_inv := fun y ↦ funext fun i ↦ by simp [invY],
        right_inv := fun z ↦ funext fun q ↦ funext fun j ↦ hinvY z q j }
    have hcw_le : ∀ w : ∀ q : Fin K, Fin (M q),
        codeWordError Wc C_tot (eMsg w) ≤ ∑ q : Fin K, codeWordError Wc (C q) (w q) := fun w ↦ by
      rw [codeWordError_def, ← eY.symm.sum_comp]
      have hdmc : ∀ z : ∀ q : Fin K, Fin (len q) → Y,
          dmcExtend n Wc (C_tot.encoder (eMsg w)) (eY.symm z) =
            PMF.pi (fun q : Fin K ↦ dmcExtend (len q) Wc ((C q).encoder (w q))) z := fun z ↦ by
        rw [dmcExtend_apply, PMF.pi_apply, PMF.pi_apply, ← eCoord.prod_comp, Fintype.prod_sigma]
        refine Finset.prod_congr rfl fun q _ ↦ ?_
        rw [dmcExtend_apply, PMF.pi_apply]
        exact Finset.prod_congr rfl fun j _ ↦ by
          change Wc (C_tot.encoder (eMsg w) (eCoord ⟨q, j⟩)) (invY z (eCoord ⟨q, j⟩)) =
            Wc ((C q).encoder (w q) j) (z q j)
          rw [hC_enc w q j, hinvY z q j]
      have hdec_pt : ∀ z : ∀ q : Fin K, Fin (len q) → Y,
          (if C_tot.decoder (eY.symm z) ≠ eMsg w then
              (dmcExtend n Wc (C_tot.encoder (eMsg w)) (eY.symm z)).toReal else 0) ≤
            ∑ q : Fin K, (PMF.pi (fun r ↦ dmcExtend (len r) Wc ((C r).encoder (w r))) z).toReal *
              if (C q).decoder (z q) ≠ w q then (1 : ℝ) else 0 := fun z ↦ by
        rw [hdmc z, ← Finset.mul_sum]
        have hnn : 0 ≤ (PMF.pi (fun r ↦ dmcExtend (len r) Wc ((C r).encoder (w r))) z).toReal :=
          ENNReal.toReal_nonneg
        split_ifs with hne
        · obtain ⟨q₀, hq₀⟩ : ∃ q : Fin K, (C q).decoder (z q) ≠ w q := by
            by_contra hall; push Not at hall; apply hne
            change eMsg (fun q ↦ (C q).decoder fun j ↦ invY z (eCoord ⟨q, j⟩)) = eMsg w
            congr 1; funext q; simp_rw [hinvY z q]; exact hall q
          have h1 : (1 : ℝ) ≤ ∑ q : Fin K, if (C q).decoder (z q) ≠ w q then (1 : ℝ) else 0 :=
            (show (1 : ℝ) = if (C q₀).decoder (z q₀) ≠ w q₀ then 1 else 0 by simp [hq₀]).trans_le
              (Finset.single_le_sum (f := fun q : Fin K ↦
                if (C q).decoder (z q) ≠ w q then (1 : ℝ) else 0)
                (fun _ _ ↦ by split_ifs <;> norm_num) (Finset.mem_univ q₀))
          simpa using mul_le_mul_of_nonneg_left h1 hnn
        · exact mul_nonneg hnn (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)
      refine (Finset.sum_le_sum fun z _ ↦ hdec_pt z).trans_eq ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [sum_pi_eval_mul_het (fun r ↦ dmcExtend (len r) Wc ((C r).encoder (w r))) q
        (fun yq ↦ if (C q).decoder yq ≠ w q then (1 : ℝ) else 0), codeWordError_def]
      exact Finset.sum_congr rfl fun yq _ ↦ by split_ifs <;> simp
    rw [avgBlockError_def, ← eMsg.sum_comp]
    calc (∑ w : ∀ q : Fin K, Fin (M q), codeWordError Wc C_tot (eMsg w)) / (M_tot : ℝ)
        ≤ (∑ w : ∀ q : Fin K, Fin (M q), ∑ q : Fin K, codeWordError Wc (C q) (w q)) /
            (M_tot : ℝ) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun w _ ↦ hcw_le w) (Nat.cast_nonneg _)
      _ = ∑ q : Fin K, (∑ w : ∀ r : Fin K, Fin (M r), codeWordError Wc (C q) (w q)) /
            (M_tot : ℝ) := by rw [Finset.sum_comm, Finset.sum_div]
      _ = ∑ q : Fin K, avgBlockError Wc (C q) := Finset.sum_congr rfl fun q _ ↦ by
            rw [avgBlockError_def]; exact sum_fin_pi_eval_div M hM q _
  · let Ws := sensMarginal W
    rw [avgBlockSensing_of_pos hn_pos hM_tot, ← eCoord.sum_comp, Fintype.sum_sigma, Finset.mul_sum]
    refine Finset.sum_le_sum fun q _ ↦ ?_
    have hcard : ∀ {N : ℕ} (f : Fin N → X) (x : X),
        ((Finset.univ.filter fun m : Fin N ↦ f m = x).card : ℝ) =
          ∑ m : Fin N, if f m = x then (1 : ℝ) else 0 := fun f x ↦ by
      rw [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by split_ifs <;> simp
    have hmarg_eq : ∀ j : Fin (len q),
        codeInputMarginal hM_tot C_tot (eCoord ⟨q, j⟩) = codeInputMarginal (hM q) (C q) j :=
      fun j ↦ by
        ext x
        refine (ENNReal.toReal_eq_toReal_iff' ((codeInputMarginal hM_tot C_tot _).apply_ne_top x)
          ((codeInputMarginal (hM q) (C q) j).apply_ne_top x)).mp ?_
        rw [codeInputMarginal_apply, codeInputMarginal_apply, hcard, hcard, ← div_eq_inv_mul,
          ← div_eq_inv_mul, ← eMsg.sum_comp]
        simp_rw [hC_enc _ q j]
        exact sum_fin_pi_eval_div M hM q (fun mq ↦ if (C q).encoder mq j = x then (1 : ℝ) else 0)
    have _ : Nonempty (Fin (len q)) := Fin.pos_iff_nonempty.mp (hlen_pos q)
    let uq : PMF (Fin (len q)) := PMF.uniformFintype (Fin (len q))
    have huq : ∀ j : Fin (len q), (uq j).toReal = (len q : ℝ)⁻¹ := fun j ↦ by
      simp [uq, PMF.uniformFintype_apply]
    have hbind_eq : uq.bind (fun j ↦ codeInputMarginal (hM q) (C q) j) = p q := by
      ext x
      refine (ENNReal.toReal_eq_toReal_iff'
        ((uq.bind _).apply_ne_top x) ((p q).apply_ne_top x)).mp ?_
      rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun j _ ↦
        ENNReal.mul_ne_top (uq.apply_ne_top j) ((codeInputMarginal (hM q) (C q) j).apply_ne_top x)]
      simp_rw [ENNReal.toReal_mul, huq, codeInputMarginal_apply]
      have hcard_swap :
          (∑ j : Fin (len q), (len q : ℝ)⁻¹ * ((M q : ℝ)⁻¹ *
            ((Finset.univ.filter fun m : Fin (M q) ↦ (C q).encoder m j = x).card : ℝ))) =
          (M q : ℝ)⁻¹ * ∑ m : Fin (M q),
            ((Finset.univ.filter fun j : Fin (len q) ↦ (C q).encoder m j = x).card : ℝ) /
              (len q : ℝ) := by
        have h1 : ∀ j : Fin (len q),
            (len q : ℝ)⁻¹ * ((M q : ℝ)⁻¹ *
              ((Finset.univ.filter fun m : Fin (M q) ↦ (C q).encoder m j = x).card : ℝ)) =
            ∑ m : Fin (M q), (len q : ℝ)⁻¹ * ((M q : ℝ)⁻¹ *
              if (C q).encoder m j = x then (1 : ℝ) else 0) := fun j ↦ by
          rw [hcard, Finset.mul_sum, Finset.mul_sum]
        have h2 : (M q : ℝ)⁻¹ * ∑ m : Fin (M q),
            ((Finset.univ.filter fun j : Fin (len q) ↦ (C q).encoder m j = x).card : ℝ) /
              (len q : ℝ) =
            ∑ m : Fin (M q), ∑ j : Fin (len q), (M q : ℝ)⁻¹ *
              ((if (C q).encoder m j = x then (1 : ℝ) else 0) * (len q : ℝ)⁻¹) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [hcard, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_congr rfl fun j _ ↦ h1 j, h2, Finset.sum_comm]
        exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hcard_swap]
      have hMq_ne : (M q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (hM q))
      have hcc := (isConstantComposition_iff_card_div (hlen_pos q) (p q) (C q)).mp (hcomp q)
      simp_rw [hcc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← mul_assoc, inv_mul_cancel₀ hMq_ne, one_mul]
    have hjensen := sensRate_bind_le pS Ws uq (fun j ↦ codeInputMarginal (hM q) (C q) j)
    rw [hbind_eq] at hjensen
    have hsum_j : (∑ j : Fin (len q), (uq j).toReal *
        sensRate pS Ws (codeInputMarginal (hM q) (C q) j)) =
        (len q : ℝ)⁻¹ * ∑ j : Fin (len q),
          sensRate pS Ws (codeInputMarginal hM_tot C_tot (eCoord ⟨q, j⟩)) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [huq j, hmarg_eq j]
    rw [hsum_j] at hjensen
    have hmul := mul_le_mul_of_nonneg_left hjensen
      (div_nonneg (Nat.cast_nonneg (len q)) (Nat.cast_nonneg n))
    refine hmul.trans_eq ?_
    have hlen_ne : (len q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (hlen_pos q))
    change ((len q : ℝ) / (n : ℝ)) *
      ((len q : ℝ)⁻¹ * ∑ j : Fin (len q), sensRate pS Ws (codeInputMarginal hM_tot C_tot _)) = _
    rw [div_eq_mul_inv, mul_comm (len q : ℝ) (n : ℝ)⁻¹, mul_assoc,
      ← mul_assoc (len q : ℝ), mul_inv_cancel₀ hlen_ne, one_mul]

private lemma tendsto_finset_sum_nat {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (b : ι → ℝ)
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (b i))) :
    Filter.Tendsto (fun n ↦ ∑ i ∈ s, f i n) Filter.atTop (nhds (∑ i ∈ s, b i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma exists_timeSharing_eps_code {X S Y V Q : Type*} [Fintype X] [Nonempty X]
    [Fintype S] [Fintype Y] [Fintype V] [Fintype Q]
    (pS : PMF S) (W : DiscreteChannel (X × S) (Y × V))
    (pQ : PMF Q) (pXgQ : Q → PMF X) {R : ℝ}
    (hR0 : 0 ≤ R) (hR : R = 0 ∨ R < condCommMutualInfo pS W pQ pXgQ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n, N ≤ n → ∃ (M : ℕ) (C : ChannelBlockCode X Y n M),
      1 ≤ M ∧ R ≤ Real.logb 2 M / (n : ℝ) ∧
      avgBlockError (commMarginal pS W) C ≤ ε ∧
      condSensMutualInfo pS (sensMarginal W) pQ pXgQ - ε ≤
        avgBlockSensing pS (sensMarginal W) C := by
  classical
  let Q₀ := {q : Q // 0 < (pQ q).toReal}
  obtain ⟨q_supp, hq_supp⟩ := pQ.support_nonempty
  have hq_supp_pos : 0 < (pQ q_supp).toReal :=
    ENNReal.toReal_pos ((pQ.mem_support_iff _).mp hq_supp) (pQ.apply_ne_top _)
  have _ : Nonempty Q₀ := ⟨⟨q_supp, hq_supp_pos⟩⟩
  let K : ℕ := Fintype.card Q₀
  have hK_pos : 0 < K := Fintype.card_pos
  let eQ : Fin K ≃ Q₀ := (Fintype.equivFin Q₀).symm
  let α : Fin K → ℝ := fun k ↦ (pQ (eQ k).1).toReal
  let p_k : Fin K → PMF X := fun k ↦ pXgQ (eQ k).1
  have hα_pos : ∀ k : Fin K, 0 < α k := fun k ↦ (eQ k).2
  have hsum_restrict : ∀ g : Q → ℝ,
      (∑ q : Q, (pQ q).toReal * g q) = ∑ k : Fin K, α k * g (eQ k).1 := fun g ↦ by
    have he1 : (∑ k : Fin K, α k * g (eQ k).1) = ∑ q : Q₀, (pQ q.1).toReal * g q.1 :=
      eQ.sum_comp (fun q : Q₀ ↦ (pQ q.1).toReal * g q.1)
    rw [he1]
    let sPos : Finset Q := Finset.univ.filter fun q : Q ↦ 0 < (pQ q).toReal
    let esub : Q₀ ≃ ↥sPos :=
      { toFun := fun q ↦ ⟨q.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩⟩
        invFun := fun q ↦ ⟨q.1, (Finset.mem_filter.mp q.2).2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    have he2 : (∑ q : ↥sPos, (pQ q.1).toReal * g q.1) = ∑ q : Q₀, (pQ q.1).toReal * g q.1 :=
      esub.symm.sum_comp (fun q : Q₀ ↦ (pQ q.1).toReal * g q.1)
    rw [← he2, Finset.sum_coe_sort sPos (fun q ↦ (pQ q).toReal * g q), Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    split_ifs with hpos
    · rfl
    · have h0 : (pQ q).toReal = 0 := le_antisymm (not_lt.mp hpos) ENNReal.toReal_nonneg
      simp [h0]
  have hα_sum : ∑ k : Fin K, α k = 1 := by
    have h1 := (hsum_restrict (fun _ ↦ 1)).symm
    simp only [mul_one] at h1; exact h1.trans pQ.sum_toReal_eq_one
  have hcomm_eq : condCommMutualInfo pS W pQ pXgQ =
      ∑ k : Fin K, α k * commRate pS W (p_k k) := by
    rw [condCommMutualInfo_def]; exact hsum_restrict _
  have hsens_eq : condSensMutualInfo pS (sensMarginal W) pQ pXgQ =
      ∑ k : Fin K, α k * sensRate pS (sensMarginal W) (p_k k) := by
    rw [condSensMutualInfo_def]; exact hsum_restrict _
  let I_tot : ℝ := ∑ k : Fin K, α k * commRate pS W (p_k k)
  let η : ℝ := if R = 0 then 0 else (R / I_tot + 1) / 2
  let R_k : Fin K → ℝ := fun k ↦ η * commRate pS W (p_k k)
  have hR_k_valid : ∀ k : Fin K,
      0 ≤ R_k k ∧ (R_k k = 0 ∨ R_k k < channelMutualInfo (p_k k) (commMarginal pS W)) := fun k ↦ by
    rw [← commRate_def]
    rcases hR with rfl | hR_lt
    · simp [R_k, η]
    · by_cases hRzero : R = 0
      · simp [R_k, η, hRzero]
      · have hItot_pos : 0 < I_tot := by linarith [hcomm_eq]
        have hη0 : 0 < η := by
          dsimp [η]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hRzero]
          linarith [div_nonneg hR0 hItot_pos.le]
        have hη1 : η < 1 := by
          dsimp [η]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hRzero]
          have hdiv_lt : R / I_tot < 1 := (div_lt_one hItot_pos).mpr (by linarith [hcomm_eq])
          linarith
        refine ⟨mul_nonneg hη0.le (commRate_nonneg pS W (p_k k)), ?_⟩
        rcases eq_or_lt_of_le (commRate_nonneg pS W (p_k k)) with h0 | hpos
        · exact Or.inl (by dsimp [R_k]; rw [← h0, mul_zero])
        · exact Or.inr (by dsimp [R_k]; nlinarith)
  let kLast : Fin K := ⟨K - 1, Nat.sub_lt hK_pos Nat.one_pos⟩
  let len : ℕ → Fin K → ℕ := fun n k ↦
    if k = kLast then n - ∑ j ∈ Finset.univ.erase kLast, ⌊α j * (n : ℝ)⌋₊ else ⌊α k * (n : ℝ)⌋₊
  have hlen_sum : ∀ n : ℕ, ∑ k : Fin K, len n k = n := fun n ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ kLast)]
    have hrest : ∑ j ∈ Finset.univ.erase kLast, len n j =
        ∑ j ∈ Finset.univ.erase kLast, ⌊α j * (n : ℝ)⌋₊ :=
      Finset.sum_congr rfl fun j hj ↦ by dsimp [len]; simp [(Finset.mem_erase.mp hj).1]
    rw [hrest, show len n kLast = n - ∑ j ∈ Finset.univ.erase kLast, ⌊α j * (n : ℝ)⌋₊ by
      simp [len]]
    have hle_n : ∑ j ∈ Finset.univ.erase kLast, ⌊α j * (n : ℝ)⌋₊ ≤ n := by
      have hreal : ((∑ j ∈ Finset.univ.erase kLast, ⌊α j * (n : ℝ)⌋₊ : ℕ) : ℝ) ≤ (n : ℝ) := by
        rw [Nat.cast_sum]
        calc ∑ j ∈ Finset.univ.erase kLast, (⌊α j * (n : ℝ)⌋₊ : ℝ)
            ≤ ∑ j ∈ Finset.univ.erase kLast, α j * (n : ℝ) :=
              Finset.sum_le_sum fun j _ ↦
                Nat.floor_le (mul_nonneg (hα_pos j).le (Nat.cast_nonneg n))
          _ = (∑ j ∈ Finset.univ.erase kLast, α j) * (n : ℝ) := (Finset.sum_mul ..).symm
          _ ≤ (∑ j : Fin K, α j) * (n : ℝ) := mul_le_mul_of_nonneg_right
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun j _ _ ↦
                (hα_pos j).le) (Nat.cast_nonneg n)
          _ = n := by rw [hα_sum, one_mul]
      exact_mod_cast hreal
    omega
  have hlen_ratio : ∀ k : Fin K,
      Filter.Tendsto (fun n : ℕ ↦ (len n k : ℝ) / (n : ℝ)) Filter.atTop (nhds (α k)) := by
    have hother : ∀ j ∈ Finset.univ.erase kLast,
        Filter.Tendsto (fun n : ℕ ↦ (len n j : ℝ) / (n : ℝ)) Filter.atTop (nhds (α j)) := by
      intro j hj; have hj_ne : j ≠ kLast := (Finset.mem_erase.mp hj).1
      have hlo : Filter.Tendsto (fun n : ℕ ↦ α j - 1 / (n : ℝ)) Filter.atTop (nhds (α j)) := by
        simpa [sub_zero] using (tendsto_const_nhds (x := α j)).sub
          tendsto_one_div_atTop_nhds_zero_nat
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
        have hfl := Nat.sub_one_lt_floor (α j * (n : ℝ))
        have hlen_j : len n j = ⌊α j * (n : ℝ)⌋₊ := by dsimp [len]; simp [hj_ne]
        rw [hlen_j, le_div_iff₀ hn_pos]; nlinarith [div_mul_cancel₀ (1 : ℝ) hn_pos.ne']
      · filter_upwards [eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
        have hlen_j : len n j = ⌊α j * (n : ℝ)⌋₊ := by dsimp [len]; simp [hj_ne]
        rw [hlen_j, div_le_iff₀ hn_pos]; exact Nat.floor_le (mul_nonneg (hα_pos j).le hn_pos.le)
    intro k; by_cases hk : k = kLast
    · subst hk
      have hsum_lim := tendsto_const_nhds (x := (1 : ℝ)) |>.sub
        (tendsto_finset_sum_nat (Finset.univ.erase kLast)
          (fun j n ↦ (len n j : ℝ) / (n : ℝ)) α hother)
      have hα_last : 1 - ∑ j ∈ Finset.univ.erase kLast, α j = α kLast := by
        linarith [Finset.add_sum_erase Finset.univ α (Finset.mem_univ kLast), hα_sum]
      rw [hα_last] at hsum_lim
      refine hsum_lim.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_ne : (n : ℝ) ≠ 0 := by positivity
      have hsum_div : (len n kLast : ℝ) / (n : ℝ) +
          ∑ j ∈ Finset.univ.erase kLast, (len n j : ℝ) / (n : ℝ) = 1 := by
        rw [← Finset.sum_div, ← add_div, ← Nat.cast_sum, ← Nat.cast_add,
          Finset.add_sum_erase _ _ (Finset.mem_univ kLast), hlen_sum n, div_self hn_ne]
      linarith
    · exact hother k (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)
  have hlen_atTop : ∀ k : Fin K,
      Filter.Tendsto (fun n : ℕ ↦ len n k) Filter.atTop Filter.atTop := by
    intro k; rw [Filter.tendsto_atTop]; intro b
    have hlow : ∀ᶠ n : ℕ in Filter.atTop, α k / 2 < (len n k : ℝ) / (n : ℝ) :=
      (hlen_ratio k).eventually (lt_mem_nhds (half_lt_self (hα_pos k)))
    filter_upwards [hlow, eventually_ge_atTop (max 1 ⌈(b : ℝ) / (α k / 2)⌉₊)] with n hratio hn
    have hn1 : (0 : ℝ) < n := by exact_mod_cast (le_max_left 1 _).trans hn
    have h1 : (α k / 2) * (n : ℝ) ≤ (len n k : ℝ) := ((lt_div_iff₀ hn1).mp hratio).le
    have hceil : (b : ℝ) / (α k / 2) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 1 _).trans hn)
    exact_mod_cast (by linarith [(div_le_iff₀ (half_pos (hα_pos k))).mp hceil] :
      (b : ℝ) ≤ (α k / 2) * (n : ℝ)).trans h1
  have hεK : 0 < ε / (K : ℝ) := div_pos hε (by positivity)
  choose Nk pk_n hNk1 hpk_l1 hsub_code using fun k ↦
    exists_constComp_blockCode_of_lt_isConstantComposition (p_k k) (commMarginal pS W)
      (hR_k_valid k).1 (hR_k_valid k).2 hεK
  have hlen_ge_ev : ∀ᶠ n in Filter.atTop, ∀ k : Fin K, Nk k ≤ len n k :=
    Filter.eventually_all.mpr fun k ↦ (Filter.tendsto_atTop.mp (hlen_atTop k)) (Nk k)
  have hrate_ev : ∀ᶠ n in Filter.atTop, R ≤ ∑ k : Fin K, ((len n k : ℝ) / (n : ℝ)) * R_k k := by
    rcases hR with rfl | hR_lt
    · exact Eventually.of_forall fun n ↦ Finset.sum_nonneg fun k _ ↦
        mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (hR_k_valid k).1
    · by_cases hRzero : R = 0
      · subst hRzero; exact Eventually.of_forall fun n ↦ Finset.sum_nonneg fun k _ ↦
          mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (hR_k_valid k).1
      · have hItot_pos : 0 < I_tot := by linarith [hcomm_eq]
        have hlim := tendsto_finset_sum_nat (Finset.univ : Finset (Fin K))
          (fun k n ↦ ((len n k : ℝ) / (n : ℝ)) * R_k k) (fun k ↦ α k * R_k k)
          fun k _ ↦ (hlen_ratio k).mul (tendsto_const_nhds (x := R_k k))
        have hR_lt_sum : R < ∑ k : Fin K, α k * R_k k := by
          have hsum_eq : ∑ k : Fin K, α k * R_k k = η * I_tot := by
            dsimp [R_k, I_tot]; rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ ↦ by ring
          rw [hsum_eq]; dsimp [η]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hRzero]
          nlinarith [div_mul_cancel₀ R hItot_pos.ne', hcomm_eq]
        filter_upwards [hlim.eventually (lt_mem_nhds hR_lt_sum)] with n hn using hn.le
  have hsens_ev : ∀ᶠ n in Filter.atTop,
      condSensMutualInfo pS (sensMarginal W) pQ pXgQ - ε ≤
        ∑ k : Fin K, ((len n k : ℝ) / (n : ℝ)) *
          sensRate pS (sensMarginal W) (pk_n k (len n k)) := by
    have hlim : Filter.Tendsto
        (fun n : ℕ ↦ ∑ k : Fin K, ((len n k : ℝ) / (n : ℝ)) *
          sensRate pS (sensMarginal W) (pk_n k (len n k)))
        Filter.atTop (nhds (condSensMutualInfo pS (sensMarginal W) pQ pXgQ)) := by
      rw [hsens_eq]
      exact tendsto_finset_sum_nat Finset.univ
        (fun k n ↦ ((len n k : ℝ) / (n : ℝ)) * sensRate pS (sensMarginal W) (pk_n k (len n k)))
        (fun k ↦ α k * sensRate pS (sensMarginal W) (p_k k)) fun k _ ↦
        (hlen_ratio k).mul
          ((tendsto_sensRate_of_pmfL1Dist pS (sensMarginal W) (hpk_l1 k)).comp (hlen_atTop k))
    have hlt : condSensMutualInfo pS (sensMarginal W) pQ pXgQ - ε <
        condSensMutualInfo pS (sensMarginal W) pQ pXgQ := sub_lt_self _ hε
    filter_upwards [hlim.eventually (lt_mem_nhds hlt)] with n hn using hn.le
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hlen_ge_ev.and (hrate_ev.and hsens_ev))
  refine ⟨max 1 N₀, le_max_left 1 N₀, fun n hn ↦ ?_⟩
  have hn_pos : 0 < n := (le_max_left 1 N₀).trans hn
  obtain ⟨hlen_ge, hrate_n, hsens_n⟩ := hN₀ n ((le_max_right 1 N₀).trans hn)
  have hlen_pos : ∀ k : Fin K, 1 ≤ len n k := fun k ↦ (hNk1 k).trans (hlen_ge k)
  choose _ M_k C_k hMk1 hMk_rate hMk_err hMk_comp using fun k ↦ hsub_code k (len n k) (hlen_ge k)
  obtain ⟨M_tot, C_tot, hM_eq, hM_tot1, herr_tot, hsens_tot⟩ :=
    concat_subcodes_spec pS W (len n) hlen_pos (hlen_sum n) hn_pos M_k hMk1
      (fun k ↦ pk_n k (len n k)) C_k hMk_comp
  refine ⟨M_tot, C_tot, hM_tot1, ?_, ?_, hsens_n.trans hsens_tot⟩
  · have hlog_prod : Real.logb 2 (M_tot : ℝ) = ∑ k : Fin K, Real.logb 2 (M_k k : ℝ) := by
      rw [hM_eq, Nat.cast_prod, Real.logb,
        Real.log_prod fun k _ ↦ Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (hMk1 k)),
        Finset.sum_div]; rfl
    rw [hlog_prod, Finset.sum_div]
    refine hrate_n.trans (Finset.sum_le_sum fun k _ ↦ ?_)
    have hlk_pos : (0 : ℝ) < len n k := by exact_mod_cast hlen_pos k
    have hmul : (len n k : ℝ) * R_k k ≤ Real.logb 2 (M_k k : ℝ) := by
      linarith [(le_div_iff₀ hlk_pos).mp (hMk_rate k)]
    simpa [div_mul_eq_mul_div, mul_div_assoc] using
      div_le_div_of_nonneg_right hmul (Nat.cast_nonneg n)
  · refine herr_tot.trans ?_
    calc ∑ k : Fin K, avgBlockError (commMarginal pS W) (C_k k)
        ≤ ∑ _k : Fin K, ε / (K : ℝ) := Finset.sum_le_sum fun k _ ↦ hMk_err k
      _ = ε := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_div_cancel₀ ε (by positivity)]

private def diagThresh (N_raw : ℕ → ℕ) : ℕ → ℕ
  | 0 => max 1 (N_raw 0)
  | k + 1 => max (diagThresh N_raw k + 1) (N_raw (k + 1))

/-- **Theorem 1 (achievability)**: for any finite time-sharing law `(pQ, pXgQ)`, every
communication--sensing pair `(R, D)` with `0 ≤ R`, `0 ≤ D`, `(R = 0 ∨ R < I(X; Y | Q))`, and
`D ≤ I(S; V | Q)` is operationally achievable. -/
theorem isAchievableISACPair_of_lt {X S Y V Q : Type*} [Fintype X] [Nonempty X]
    [Fintype S] [Fintype Y] [Fintype V] [Fintype Q]
    (pS : PMF S) (W : DiscreteChannel (X × S) (Y × V))
    (pQ : PMF Q) (pXgQ : Q → PMF X) {R D : ℝ}
    (hR0 : 0 ≤ R) (hD0 : 0 ≤ D)
    (hR : R = 0 ∨ R < condCommMutualInfo pS W pQ pXgQ)
    (hD : D ≤ condSensMutualInfo pS (sensMarginal W) pQ pXgQ) :
    IsAchievableISACPair pS W R D := by
  classical
  have _ : Nonempty S := ⟨pS.support_nonempty.choose⟩
  choose N_raw _ hcode_raw using fun k : ℕ ↦
    exists_timeSharing_eps_code pS W pQ pXgQ hR0 hR (ε := 1 / ((k : ℝ) + 1)) (by positivity)
  let T : ℕ → ℕ := diagThresh N_raw
  have hT_mono : StrictMono T := strictMono_nat_of_lt_succ fun k ↦ by
    change diagThresh N_raw k < max (diagThresh N_raw k + 1) (N_raw (k + 1)); omega
  have hT_ge_raw : ∀ k : ℕ, N_raw k ≤ T k := fun k ↦ by
    cases k <;> exact le_max_right _ _
  let kSet : ℕ → Finset ℕ := fun n ↦ (Finset.range (n + 1)).filter fun k ↦ T k ≤ n
  let x₀ : X := Classical.arbitrary X
  have hex_n : ∀ n : ℕ, ∃ (M : ℕ) (C : ChannelBlockCode X Y n M),
      (1 ≤ n → 1 ≤ M ∧ R ≤ Real.logb 2 M / (n : ℝ)) ∧
      (∀ k : ℕ, T k ≤ n →
        avgBlockError (commMarginal pS W) C ≤ 1 / ((k : ℝ) + 1) ∧
        condSensMutualInfo pS (sensMarginal W) pQ pXgQ - 1 / ((k : ℝ) + 1) ≤
          avgBlockSensing pS (sensMarginal W) C) := fun n ↦ by
    by_cases hT0 : T 0 ≤ n
    · have hne : (kSet n).Nonempty :=
        ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos n), hT0⟩⟩
      let kn : ℕ := (kSet n).max' hne
      have hTkn_le : T kn ≤ n := (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2
      obtain ⟨M, C, hM1, hMR, herr, hsens⟩ := hcode_raw kn n ((hT_ge_raw kn).trans hTkn_le)
      refine ⟨M, C, fun _ ↦ ⟨hM1, hMR⟩, fun k hk ↦ ?_⟩
      have hk_mem : k ∈ kSet n := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ((hT_mono.id_le k).trans hk)), hk⟩
      have hinv : 1 / ((kn : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right (Finset.le_max' _ k hk_mem) 1)
      exact ⟨herr.trans hinv, by linarith⟩
    · set M : ℕ := max 1 ⌈(2 : ℝ) ^ ((n : ℝ) * R)⌉₊
      have hM1 : 1 ≤ M := le_max_left 1 _
      refine ⟨M, { encoder := fun _ _ ↦ x₀, decoder := fun _ ↦ ⟨0, hM1⟩ }, fun hn1 ↦ ⟨hM1, ?_⟩,
        fun k hk ↦ False.elim (hT0 ((hT_mono.monotone (Nat.zero_le k)).trans hk))⟩
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlog_le : Real.log ((2 : ℝ) ^ ((n : ℝ) * R)) ≤ Real.log (M : ℝ) :=
        Real.log_le_log (Real.rpow_pos_of_pos (by norm_num) ((n : ℝ) * R))
          ((Nat.le_ceil ((2 : ℝ) ^ ((n : ℝ) * R))).trans (Nat.cast_le.mpr (le_max_right 1 _)))
      rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog_le
      rw [Real.logb, div_div, le_div_iff₀ (mul_pos hlog2 hn_pos)]; linarith
  choose M C hC_rate hC_acc using hex_n
  rw [isAchievableISACPair_def]
  refine ⟨hR0, hD0, M, C, hC_rate, ?_, ?_⟩
  · rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    refine ⟨T k, fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n :=
      (le_max_left 1 (N_raw 0)).trans ((hT_mono.monotone (Nat.zero_le k)).trans hn)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (avgBlockError_nonneg _ _ (hC_rate n hn1).1)]
    exact lt_of_le_of_lt (hC_acc n k hn).1 hk
  · have hbdd_hi : Filter.IsBoundedUnder (fun x1 x2 : ℝ ↦ x1 ≤ x2) Filter.atTop
        (fun n : ℕ ↦ avgBlockSensing pS (sensMarginal W) (C n)) :=
      Filter.isBoundedUnder_of ⟨Real.logb 2 (Fintype.card S), fun n : ℕ ↦
        avgBlockSensing_le_logb_card pS (sensMarginal W) (C n)⟩
    refine hD.trans (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    have hev : ∀ᶠ n in Filter.atTop,
        condSensMutualInfo pS (sensMarginal W) pQ pXgQ - ε ≤
          avgBlockSensing pS (sensMarginal W) (C n) := by
      filter_upwards [eventually_ge_atTop (T k)] with n hn; linarith [(hC_acc n k hn).2]
    linarith [Filter.le_liminf_of_le hbdd_hi.isCoboundedUnder_ge hev]

end Achievability

section ConverseAndMain

private lemma one_sub_avgBlockError_mul_logb_le_sum {X Y : Type*} [Fintype X] [Fintype Y]
    {n M : ℕ} (hM : 0 < M) (W : DiscreteChannel X Y) (C : ChannelBlockCode X Y n M) :
    (1 - avgBlockError W C) * Real.logb 2 M ≤
      (∑ i : Fin n, channelMutualInfo (codeInputMarginal hM C i) W) + 1 := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hM) with hM1 | hM2
  · subst hM1; simp only [Nat.cast_one, Real.logb_one, mul_zero]
    linarith [Finset.sum_nonneg (s := (Finset.univ : Finset (Fin n))) fun i _ ↦
      channelMutualInfo_nonneg (codeInputMarginal hM C i) W]
  · have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have _ : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
    let _ : MeasurableSpace (Fin M) := ⊤
    let _ : MeasurableSpace (Fin n → Y) := ⊤
    have _ : DiscreteMeasurableSpace (Fin M) := ⟨fun _ ↦ trivial⟩
    have _ : DiscreteMeasurableSpace (Fin n → Y) := ⟨fun _ ↦ trivial⟩
    let u : PMF (Fin M) := PMF.uniformFintype (Fin M)
    let V : DiscreteChannel (Fin M) (Fin n → Y) := dmcExtend n W ∘ C.encoder
    let P : Measure (Fin M × (Fin n → Y)) := (channelJointPMF u V).toMeasure
    have hmap_fst : P.map Prod.fst = u.toMeasure := by
      dsimp [P]; rw [PMF.toMeasure_map Prod.fst _ measurable_fst, map_fst_channelJointPMF]
    have hent_U : shannonEntropyRVReal Prod.fst P = Real.log M := by
      rw [shannonEntropyRVReal_def, hmap_fst, shannonEntropyReal_toMeasure,
        (pmfShannonEntropyReal_eq_log_card_iff u).mpr rfl, Fintype.card_fin]
    have hmi_eq : (mutualInfoRV Prod.fst Prod.snd P).toReal =
        Real.log 2 * channelMutualInfo u V := by
      rw [mutualInfoRV_def, show P.map (fun ω : Fin M × (Fin n → Y) ↦ (ω.1, ω.2)) = P from
        Measure.map_id]
      linarith [(div_eq_iff hlog2.ne').mp (toReal_mutualInfo_channelJointPMF u V)]
    have hmi_le : (mutualInfoRV Prod.fst Prod.snd P).toReal ≤
        Real.log 2 * ∑ i : Fin n, channelMutualInfo (codeInputMarginal hM C i) W := by
      rw [hmi_eq]; dsimp [V]; rw [channelMutualInfo_comp_left]
      refine mul_le_mul_of_nonneg_left
        ((channelMutualInfo_dmcExtend_le_sum n W (u.map C.encoder)).trans_eq ?_) hlog2.le
      exact Finset.sum_congr rfl fun i _ ↦ by rw [PMF.map_comp, codeInputMarginal_def]; rfl
    have herr_eq : P.real {ω : Fin M × (Fin n → Y) | C.decoder ω.2 ≠ ω.1} =
        avgBlockError W C := by
      classical
      let S : Finset (Fin M × (Fin n → Y)) := Finset.univ.filter fun ω ↦ C.decoder ω.2 ≠ ω.1
      have hS : ({ω : Fin M × (Fin n → Y) | C.decoder ω.2 ≠ ω.1} : Set _) = (S : Set _) := by
        ext ω; simp [S]
      rw [hS, Measure.real, ← sum_measure_singleton,
        ENNReal.toReal_sum fun _ _ ↦ measure_ne_top P _, Finset.sum_filter]
      have hsing : ∀ ω : Fin M × (Fin n → Y),
          (P {ω}).toReal = (M : ℝ)⁻¹ * (dmcExtend n W (C.encoder ω.1) ω.2).toReal := fun ⟨m, y⟩ ↦ by
        dsimp [P, u, V]
        rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), channelJointPMF_apply,
          PMF.uniformFintype_apply, Fintype.card_fin, ENNReal.toReal_mul, ENNReal.toReal_inv,
          ENNReal.toReal_natCast]; rfl
      simp_rw [hsing, Fintype.sum_prod_type]
      rw [avgBlockError_def, div_eq_inv_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [codeWordError_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> simp
    have hfano := condEntropyRVReal_sub_log_two_le_mul_error (P := P)
      (by rw [Fintype.card_fin]; omega : 2 ≤ Fintype.card (Fin M))
      measurable_fst.aemeasurable measurable_snd.aemeasurable
      (gHat := C.decoder) Measurable.of_discrete
    rw [Fintype.card_fin, herr_eq] at hfano
    have hcond_eq := toReal_mutualInfoRV_eq_sub_condEntropyRVReal
      (P := P) measurable_fst.aemeasurable measurable_snd.aemeasurable
    rw [hent_U] at hcond_eq
    have hM_ge2 : (2 : ℝ) ≤ M := by exact_mod_cast hM2
    have hmul_log : avgBlockError W C * Real.log ((M : ℝ) - 1) ≤ avgBlockError W C * Real.log M :=
      mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) (by linarith))
        (avgBlockError_nonneg W C hM)
    rw [Real.logb, ← mul_div_assoc, div_le_iff₀ hlog2]; linarith

private lemma isBoundedUnder_rate_of_tendsto_err {X Y : Type*} [Finite X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) {M : ℕ → ℕ} {C : ∀ n, ChannelBlockCode X Y n (M n)}
    (hM : ∀ᶠ n in Filter.atTop, 1 ≤ M n)
    (herr : Filter.Tendsto (fun n ↦ avgBlockError W (C n)) Filter.atTop (nhds 0)) :
    Filter.IsBoundedUnder (fun x1 x2 : ℝ ↦ x1 ≤ x2) Filter.atTop
      (fun n ↦ Real.logb 2 (M n) / (n : ℝ)) := by
  cases nonempty_fintype X
  refine ⟨2 * (infoCapacity W + 1), ?_⟩
  rw [Filter.eventually_map]
  have herr_half : ∀ᶠ n in Filter.atTop, avgBlockError W (C n) < 1 / 2 :=
    herr.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [hM, eventually_ge_atTop 1, herr_half] with n hMn hn1 herr_lt
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hdiv := div_le_div_of_nonneg_right
    (one_sub_avgBlockError_mul_logb_le hMn W (C n)) hn_pos.le
  rw [mul_div_assoc, add_div, mul_div_cancel_left₀ _ hn_pos.ne'] at hdiv
  have h1n : 1 / (n : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hn1) hn_pos.le
  have hlog_nn : 0 ≤ Real.logb 2 (M n) / (n : ℝ) :=
    div_nonneg (Real.logb_nonneg (by norm_num) (by exact_mod_cast hMn)) hn_pos.le
  nlinarith

/-- **Theorem 1 (general converse for code sequences)**: any nonnegative pair `(R, D)` dominated by
the limiting communication rate and `liminf` sensing performance of a sequence of block codes with
vanishing average block error belongs to `singleLetterISACRegion pS W`. -/
theorem mem_singleLetterISACRegion_of_tendsto_codes {X S Y V : Type*} [Fintype X] [Nonempty X]
    [Fintype S] [Fintype Y] [Fintype V] (pS : PMF S) (W : DiscreteChannel (X × S) (Y × V))
    {R D : ℝ} (hR0 : 0 ≤ R) (hD0 : 0 ≤ D)
    {M : ℕ → ℕ} {C : ∀ n, ChannelBlockCode X Y n (M n)}
    (hM : ∀ᶠ n in Filter.atTop, 1 ≤ M n)
    (hR : R ≤ Filter.liminf (fun n ↦ Real.logb 2 (M n) / (n : ℝ)) Filter.atTop)
    (herr : Filter.Tendsto (fun n ↦ avgBlockError (commMarginal pS W) (C n))
      Filter.atTop (nhds 0))
    (hD : D ≤ Filter.liminf (fun n ↦ avgBlockSensing pS (sensMarginal W) (C n)) Filter.atTop) :
    (R, D) ∈ singleLetterISACRegion pS W := by
  classical
  have _ : Nonempty S := ⟨pS.support_nonempty.choose⟩
  let Wc := commMarginal pS W; let Ws := sensMarginal W; let x₀ : X := Classical.arbitrary X
  let u : ℕ → ℝ × ℝ := fun n ↦
    if h : 0 < n ∧ 0 < M n then
      ((n : ℝ)⁻¹ * ∑ i : Fin n, commRate pS W (codeInputMarginal h.2 (C n) i),
        avgBlockSensing pS Ws (C n))
    else (commRate pS W (PMF.pure x₀), sensRate pS Ws (PMF.pure x₀))
  have hu_mem : ∀ n : ℕ, u n ∈ convexHull ℝ (singleModeISACSet pS W) := fun n ↦ by
    dsimp [u]; split_ifs with h
    · rw [avgBlockSensing_of_pos h.1 h.2]
      have hsum1 : ∑ _i : Fin n, (n : ℝ)⁻¹ = 1 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_inv_cancel₀ (by exact_mod_cast h.1.ne')]
      have hcm : ((n : ℝ)⁻¹ * ∑ i : Fin n, commRate pS W (codeInputMarginal h.2 (C n) i),
          (n : ℝ)⁻¹ * ∑ i : Fin n, sensRate pS Ws (codeInputMarginal h.2 (C n) i)) =
          Finset.univ.centerMass (fun _ : Fin n ↦ (n : ℝ)⁻¹)
            (fun i : Fin n ↦ (commRate pS W (codeInputMarginal h.2 (C n) i),
              sensRate pS Ws (codeInputMarginal h.2 (C n) i))) := by
        rw [Finset.centerMass_eq_of_sum_1 _ _ hsum1]; ext <;> simp [Finset.mul_sum, Prod.fst_sum,
          Prod.snd_sum]
      rw [hcm]
      exact Finset.centerMass_mem_convexHull _
        (fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg n)) (by rw [hsum1]; norm_num)
        (fun i _ ↦ (mem_singleModeISACSet_iff pS W _).mpr ⟨codeInputMarginal h.2 (C n) i, rfl⟩)
    · exact subset_convexHull ℝ _ ((mem_singleModeISACSet_iff pS W _).mpr ⟨PMF.pure x₀, rfl⟩)
  obtain ⟨uBar, huBar_mem, φ, hφ_strict, hφ_lim⟩ :=
    (isCompact_singleModeISACSet pS W).convexHull.tendsto_subseq hu_mem
  have hφ_atTop : Filter.Tendsto φ Filter.atTop Filter.atTop := hφ_strict.tendsto_atTop
  have hr_bdd_lo : Filter.IsBoundedUnder (fun x1 x2 : ℝ ↦ x1 ≥ x2) Filter.atTop
      (fun n : ℕ ↦ Real.logb 2 (M n) / (n : ℝ)) :=
    Filter.isBoundedUnder_of ⟨0, fun n : ℕ ↦ by
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · simp
      · rcases Nat.eq_zero_or_pos (M n) with hM0 | hM_pos
        · simp [hM0]
        · exact div_nonneg (Real.logb_nonneg (by norm_num) (by exact_mod_cast hM_pos))
            (Nat.cast_nonneg n)⟩
  have hD_bdd_lo : Filter.IsBoundedUnder (fun x1 x2 : ℝ ↦ x1 ≥ x2) Filter.atTop
      (fun n : ℕ ↦ avgBlockSensing pS Ws (C n)) :=
    Filter.isBoundedUnder_of ⟨0, fun n : ℕ ↦ avgBlockSensing_nonneg pS Ws (C n)⟩
  have hR_le : R ≤ uBar.1 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hR_ev : ∀ᶠ n : ℕ in Filter.atTop, R - ε < Real.logb 2 (M n) / (n : ℝ) :=
      Filter.eventually_lt_of_lt_liminf (by linarith) hr_bdd_lo
    have herr1 : ∀ᶠ n : ℕ in Filter.atTop, avgBlockError Wc (C n) < 1 :=
      herr.eventually (gt_mem_nhds one_pos)
    have hineq_ev : ∀ᶠ k : ℕ in Filter.atTop,
        (1 - avgBlockError Wc (C (φ k))) * (R - ε) ≤ (u (φ k)).1 + 1 / (φ k : ℝ) := by
      filter_upwards [hφ_atTop.eventually hM, hφ_atTop.eventually (eventually_ge_atTop 1),
        hφ_atTop.eventually hR_ev, hφ_atTop.eventually herr1] with k hMk hnk hRk herr_lt
      have hnk_pos : (0 : ℝ) < φ k := by exact_mod_cast hnk
      have hdiv := div_le_div_of_nonneg_right
        (one_sub_avgBlockError_mul_logb_le_sum hMk Wc (C (φ k))) hnk_pos.le
      rw [mul_div_assoc, add_div, div_eq_inv_mul (∑ i, _)] at hdiv
      have hu1 : (u (φ k)).1 =
          (φ k : ℝ)⁻¹ * ∑ i : Fin (φ k), commRate pS W (codeInputMarginal hMk (C (φ k)) i) := by
        dsimp [u]; rw [dite_eq_left ⟨hnk, hMk⟩]
      rw [hu1]; simp_rw [commRate_def]
      exact (mul_le_mul_of_nonneg_left hRk.le (by linarith)).trans hdiv
    have hlhs : Filter.Tendsto (fun k ↦ (1 - avgBlockError Wc (C (φ k))) * (R - ε))
        Filter.atTop (nhds ((1 - 0) * (R - ε))) :=
      (tendsto_const_nhds.sub (herr.comp hφ_atTop)).mul tendsto_const_nhds
    have hrhs : Filter.Tendsto (fun k ↦ (u (φ k)).1 + 1 / (φ k : ℝ))
        Filter.atTop (nhds (uBar.1 + 0)) :=
      ((continuous_fst.tendsto uBar).comp hφ_lim).add
        (tendsto_one_div_atTop_nhds_zero_nat.comp hφ_atTop)
    linarith [le_of_tendsto_of_tendsto hlhs hrhs hineq_ev]
  have hD_le : D ≤ uBar.2 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hD_ev : ∀ᶠ n : ℕ in Filter.atTop, D - ε < avgBlockSensing pS Ws (C n) :=
      Filter.eventually_lt_of_lt_liminf (by linarith) hD_bdd_lo
    have hineq_ev : ∀ᶠ k : ℕ in Filter.atTop, D - ε ≤ (u (φ k)).2 := by
      filter_upwards [hφ_atTop.eventually hM, hφ_atTop.eventually (eventually_ge_atTop 1),
        hφ_atTop.eventually hD_ev] with k hMk hnk hDk
      have hu2 : (u (φ k)).2 = avgBlockSensing pS Ws (C (φ k)) := by
        dsimp [u]; rw [dite_eq_left ⟨hnk, hMk⟩]
      rw [hu2]; exact hDk.le
    linarith [le_of_tendsto_of_tendsto tendsto_const_nhds
      ((continuous_snd.tendsto uBar).comp hφ_lim) hineq_ev]
  rw [mem_singleLetterISACRegion_iff_exists_mem_convexHull]
  exact ⟨hR0, hD0, uBar, huBar_mem, hR_le, hD_le⟩

/-- **Theorem 1 (converse for operationally achievable pairs)**: every achievable ISAC pair lies
in `singleLetterISACRegion pS W`. -/
theorem mem_singleLetterISACRegion_of_isAchievableISACPair {X S Y V : Type*} [Fintype X]
    [Nonempty X] [Fintype S] [Fintype Y] [Fintype V] (pS : PMF S)
    (W : DiscreteChannel (X × S) (Y × V)) {R D : ℝ} (h : IsAchievableISACPair pS W R D) :
    (R, D) ∈ singleLetterISACRegion pS W := by
  rw [isAchievableISACPair_def] at h
  obtain ⟨hR0, hD0, M, C, hrate, herr, hD⟩ := h
  have hM_ev : ∀ᶠ n in Filter.atTop, 1 ≤ M n := by
    filter_upwards [eventually_ge_atTop 1] with n hn using (hrate n hn).1
  have hr_bdd_hi := isBoundedUnder_rate_of_tendsto_err (commMarginal pS W) hM_ev herr
  have hR_liminf : R ≤ Filter.liminf (fun n ↦ Real.logb 2 (M n) / (n : ℝ)) Filter.atTop :=
    Filter.le_liminf_of_le hr_bdd_hi.isCoboundedUnder_ge <| by
      filter_upwards [eventually_ge_atTop 1] with n hn using (hrate n hn).2
  exact mem_singleLetterISACRegion_of_tendsto_codes pS W hR0 hD0 hM_ev hR_liminf herr hD

/-- **Theorem 1 (single-letter communication--sensing region)**: the closure of all operationally
achievable communication--sensing pairs equals the binary time-sharing single-letter region
`singleLetterISACRegion pS W`. -/
theorem thm_main_region {X S Y V : Type*} [Fintype X] [Nonempty X] [Fintype S] [Fintype Y]
    [Fintype V] (pS : PMF S) (W : DiscreteChannel (X × S) (Y × V)) :
    closure {z : ℝ × ℝ | IsAchievableISACPair pS W z.1 z.2} = singleLetterISACRegion pS W := by
  refine subset_antisymm
    (closure_minimal (fun _ hz ↦ mem_singleLetterISACRegion_of_isAchievableISACPair pS W hz)
      (isClosed_singleLetterISACRegion pS W)) ?_
  rintro ⟨R, D⟩ hz
  obtain ⟨pQ, pXgQ, hR0, hR_le, hD0, hD_le⟩ := (mem_singleLetterISACRegion_iff pS W (R, D)).mp hz
  rcases eq_or_lt_of_le hR0 with rfl | hR_pos
  · exact subset_closure (isAchievableISACPair_of_lt pS W pQ pXgQ le_rfl hD0 (Or.inl rfl) hD_le)
  · have hseq : ∀ k : ℕ, ((1 - 1 / ((k : ℝ) + 2)) * R, D) ∈
        {z : ℝ × ℝ | IsAchievableISACPair pS W z.1 z.2} := fun k ↦ by
      have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have h1 : 1 / ((k : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ (by linarith) hk_pos.le
      have hpos : 0 < 1 / ((k : ℝ) + 2) := div_pos one_pos hk_pos
      exact isAchievableISACPair_of_lt pS W pQ pXgQ (mul_nonneg (by linarith) hR0) hD0
        (Or.inr (by nlinarith)) hD_le
    have hinv : Filter.Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) Filter.atTop (nhds 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun k ↦ by
        simp [Nat.cast_add]; ring
    have h1 : Filter.Tendsto (fun k : ℕ ↦ (1 - 1 / ((k : ℝ) + 2)) * R)
        Filter.atTop (nhds ((1 - 0) * R)) :=
      (tendsto_const_nhds.sub hinv).mul tendsto_const_nhds
    rw [sub_zero, one_mul] at h1
    exact mem_closure_of_tendsto (h1.prodMk_nhds tendsto_const_nhds) (Eventually.of_forall hseq)

end ConverseAndMain

section UpperConcaveEnvelope

private lemma isGreatest_range_sensRate {X S V : Type*} [Finite X] [Nonempty X] [Fintype S]
    [Fintype V] (pS : PMF S) (Ws : DiscreteChannel (X × S) V) :
    IsGreatest (Set.range fun pX : PMF X ↦ sensRate pS Ws pX) (maxSingleModeSens pS Ws) := by
  cases nonempty_fintype X
  have heq : (Set.range fun pX : PMF X ↦ sensRate pS Ws pX) =
      sensRateSimplexFn pS Ws '' simplexSet X := by
    ext d; simp only [Set.mem_range, Set.mem_image]
    refine ⟨fun ⟨pX, hpX⟩ ↦ ⟨_, ⟨fun _ ↦ ENNReal.toReal_nonneg, pX.sum_toReal_eq_one⟩,
        (sensRateSimplexFn_toReal pS Ws pX).trans hpX⟩,
      fun ⟨w, hw, hw_eq⟩ ↦ ⟨pmfOfSimplex hw, by
        rw [← sensRateSimplexFn_toReal pS Ws (pmfOfSimplex hw), toReal_pmfOfSimplex hw, hw_eq]⟩⟩
  have hcomp : IsCompact (Set.range fun pX : PMF X ↦ sensRate pS Ws pX) := by
    rw [heq]; exact (isCompact_simplexSet X).image (by unfold sensRateSimplexFn; fun_prop)
  have hne : (Set.range fun pX : PMF X ↦ sensRate pS Ws pX).Nonempty :=
    ⟨sensRate pS Ws (PMF.pure (Classical.arbitrary X)), PMF.pure (Classical.arbitrary X), rfl⟩
  rw [maxSingleModeSens_def]; exact hcomp.isGreatest_sSup hne

private lemma isGreatest_singleModeFrontier_set {X S Y V : Type*} [Fintype X] [Nonempty X]
    [Fintype S] [Fintype Y] [Fintype V] (pS : PMF S) (W : DiscreteChannel (X × S) (Y × V))
    {D : ℝ} (hD : D ≤ maxSingleModeSens pS (sensMarginal W)) :
    IsGreatest {r : ℝ | ∃ pX : PMF X, r = commRate pS W pX ∧
      D ≤ sensRate pS (sensMarginal W) pX} (singleModeFrontierFn pS W D) := by
  let S_D : Set (ℝ × ℝ) := singleModeISACSet pS W ∩ {u : ℝ × ℝ | D ≤ u.2}
  have hproj : {r : ℝ | ∃ pX : PMF X, r = commRate pS W pX ∧
      D ≤ sensRate pS (sensMarginal W) pX} = Prod.fst '' S_D := by
    ext r; simp only [Set.mem_image, S_D, Set.mem_inter_iff, mem_singleModeISACSet_iff]
    constructor
    · rintro ⟨pX, hr, hle⟩
      exact ⟨(commRate pS W pX, sensRate pS (sensMarginal W) pX), ⟨⟨pX, rfl⟩, hle⟩, hr.symm⟩
    · rintro ⟨u, ⟨⟨pX, hpX⟩, hle⟩, hr⟩
      have hu2 : u.2 = sensRate pS (sensMarginal W) pX := congrArg Prod.snd hpX.symm
      exact ⟨pX, hr.symm.trans (congrArg Prod.fst hpX.symm), hu2 ▸ hle⟩
  have hcomp : IsCompact (Prod.fst '' S_D) :=
    ((isCompact_singleModeISACSet pS W).inter_right
      (isClosed_le continuous_const continuous_snd)).image continuous_fst
  obtain ⟨pX_max, hpX_max⟩ := (isGreatest_range_sensRate pS (sensMarginal W)).1
  have hne : (Prod.fst '' S_D).Nonempty :=
    ⟨commRate pS W pX_max, (commRate pS W pX_max, sensRate pS (sensMarginal W) pX_max),
      ⟨(mem_singleModeISACSet_iff pS W _).mpr ⟨pX_max, rfl⟩,
        show D ≤ sensRate pS (sensMarginal W) pX_max by simpa [hpX_max] using hD⟩, rfl⟩
  rw [singleModeFrontierFn_def, hproj]; exact hcomp.isGreatest_sSup hne

/-- **Theorem 1 (upper concave envelope characterization)**: a pair `z = (R, D)` lies in
`singleLetterISACRegion pS W` if and only if `0 ≤ R`, `0 ≤ D ≤ maxSingleModeSens`, and `R` is
bounded above by `upperConcaveFrontier pS W D`. -/
theorem mem_singleLetterISACRegion_iff_upperConcaveFrontier {X S Y V : Type*} [Fintype X]
    [Nonempty X] [Fintype S] [Fintype Y] [Fintype V] (pS : PMF S)
    (W : DiscreteChannel (X × S) (Y × V)) (z : ℝ × ℝ) :
    z ∈ singleLetterISACRegion pS W ↔
      0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.2 ≤ maxSingleModeSens pS (sensMarginal W) ∧
        z.1 ≤ upperConcaveFrontier pS W z.2 := by
  let Ws := sensMarginal W; let Dmax := maxSingleModeSens pS Ws; let K : Set ℝ := Set.Icc 0 Dmax
  have hDmax_great := isGreatest_range_sensRate pS Ws
  have hDmax_nn : 0 ≤ Dmax :=
    (sensRate_nonneg pS Ws (PMF.pure (Classical.arbitrary X))).trans
      (hDmax_great.2 ⟨PMF.pure (Classical.arbitrary X), rfl⟩)
  constructor
  · intro hz
    obtain ⟨pQ, pXgQ, hz1, hz1_le, hz2, hz2_le⟩ := (mem_singleLetterISACRegion_iff pS W z).mp hz
    have hD_le_max : z.2 ≤ Dmax := hz2_le.trans <| by
      calc condSensMutualInfo pS Ws pQ pXgQ
          = ∑ q : Fin 2, (pQ q).toReal * sensRate pS Ws (pXgQ q) := condSensMutualInfo_def ..
        _ ≤ ∑ q : Fin 2, (pQ q).toReal * Dmax := Finset.sum_le_sum fun q _ ↦
            mul_le_mul_of_nonneg_left (hDmax_great.2 ⟨pXgQ q, rfl⟩) ENNReal.toReal_nonneg
        _ = Dmax := by rw [← Finset.sum_mul, pQ.sum_toReal_eq_one, one_mul]
    have hz2_K : z.2 ∈ K := ⟨hz2, hD_le_max⟩
    refine ⟨hz1, hz2, hD_le_max, ?_⟩
    rw [upperConcaveFrontier_of_mem pS W hz2_K, Convex.upperConcaveEnvelope_def]
    have hne : {r : ℝ | ∃ (l : StrongDual ℝ ℝ) (c : ℝ),
        (∀ w : K, singleModeFrontierFn pS W w.1 ≤ l w.1 + c) ∧ r = l z.2 + c}.Nonempty := by
      refine ⟨Real.logb 2 (Fintype.card X), 0, Real.logb 2 (Fintype.card X), fun w ↦ ?_, by simp⟩
      obtain ⟨pX, hpX, _⟩ := (isGreatest_singleModeFrontier_set pS W w.2.2).1
      rw [hpX, zero_apply, zero_add, commRate_def]
      exact channelMutualInfo_le_logb_card_left pX _
    refine le_csInf hne ?_
    rintro _ ⟨l, c, hlc, rfl⟩
    have hbound0 : z.1 ≤ l 0 + c := by
      have hf0 : ∀ q : Fin 2, commRate pS W (pXgQ q) ≤ singleModeFrontierFn pS W 0 := fun q ↦
        (isGreatest_singleModeFrontier_set pS W hDmax_nn).2
          ⟨pXgQ q, rfl, sensRate_nonneg pS Ws (pXgQ q)⟩
      rw [condCommMutualInfo_def] at hz1_le
      calc z.1 ≤ ∑ q : Fin 2, (pQ q).toReal * commRate pS W (pXgQ q) := hz1_le
        _ ≤ ∑ q : Fin 2, (pQ q).toReal * singleModeFrontierFn pS W 0 :=
            Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_left (hf0 q) ENNReal.toReal_nonneg
        _ = singleModeFrontierFn pS W 0 := by rw [← Finset.sum_mul, pQ.sum_toReal_eq_one, one_mul]
        _ ≤ l 0 + c := hlc ⟨0, ⟨le_rfl, hDmax_nn⟩⟩
    let D' : ℝ := condSensMutualInfo pS Ws pQ pXgQ
    have hboundD' : z.1 ≤ l D' + c := by
      have hlin : l D' + c = ∑ q : Fin 2, (pQ q).toReal * (l (sensRate pS Ws (pXgQ q)) + c) := by
        dsimp [D']; rw [condSensMutualInfo_def, map_sum]
        have hterm : ∀ q : Fin 2,
            l ((pQ q).toReal * sensRate pS Ws (pXgQ q)) =
              (pQ q).toReal * l (sensRate pS Ws (pXgQ q)) := fun q ↦ by
          rw [← smul_eq_mul, map_smul, smul_eq_mul]
        simp_rw [hterm, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
          pQ.sum_toReal_eq_one, one_mul]
      rw [hlin]
      have hz1' : z.1 ≤ ∑ q : Fin 2, (pQ q).toReal * commRate pS W (pXgQ q) := by
        rw [condCommMutualInfo_def] at hz1_le; exact hz1_le
      refine hz1'.trans (Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_left ?_
        ENNReal.toReal_nonneg)
      have hDq_K : sensRate pS Ws (pXgQ q) ∈ K :=
        ⟨sensRate_nonneg pS Ws (pXgQ q), hDmax_great.2 ⟨pXgQ q, rfl⟩⟩
      exact ((isGreatest_singleModeFrontier_set pS W hDq_K.2).2 ⟨pXgQ q, rfl, le_rfl⟩).trans
        (hlc ⟨_, hDq_K⟩)
    by_cases hD'0 : D' = 0
    · have hz2_0 : z.2 = 0 := le_antisymm (by linarith) hz2
      change z.1 ≤ l z.2 + c; rw [hz2_0]; exact hbound0
    · have hD'_pos : 0 < D' := lt_of_le_of_ne (hz2.trans hz2_le) (Ne.symm hD'0)
      let t : ℝ := z.2 / D'
      have ht0 : 0 ≤ t := div_nonneg hz2 hD'_pos.le
      have ht1 : t ≤ 1 := (div_le_one hD'_pos).mpr hz2_le
      have hinterp : l z.2 + c = (1 - t) * (l 0 + c) + t * (l D' + c) := by
        rw [show z.2 = t • D' from (div_mul_cancel₀ z.2 hD'0).symm, map_smul, smul_eq_mul,
          map_zero]; ring
      change z.1 ≤ l z.2 + c; rw [hinterp]; nlinarith
  · rintro ⟨hz1, hz2, hz2_max, hz1_le⟩
    have hz2_K : z.2 ∈ K := ⟨hz2, hz2_max⟩
    rw [upperConcaveFrontier_of_mem pS W hz2_K] at hz1_le
    by_contra hnot
    obtain ⟨L, u, hL_lt, hu_lt⟩ := geometric_hahn_banach_closed_point
      (convex_singleLetterISACRegion pS W) (isClosed_singleLetterISACRegion pS W) hnot
    let α : ℝ := L (1, 0); let β : ℝ := L (0, 1)
    have hL_eval : ∀ r d : ℝ, L (r, d) = α * r + β * d := fun r d ↦ by
      have hdecomp : (r, d) = r • ((1 : ℝ), (0 : ℝ)) + d • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      rw [hdecomp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
    obtain ⟨pX_max, hpX_max⟩ := hDmax_great.1
    have h0z2_mem : (0, z.2) ∈ singleLetterISACRegion pS W := by
      rw [mem_singleLetterISACRegion_iff]
      refine ⟨PMF.pure 0, fun _ ↦ pX_max, le_rfl, ?_, hz2, ?_⟩
      · simp [condCommMutualInfo_def, commRate_nonneg]
      · simp only [condSensMutualInfo_def, Fin.sum_univ_two, PMF.pure_apply, ↓reduceIte,
          ENNReal.toReal_one, one_mul, Fin.isValue, one_ne_zero, ENNReal.toReal_zero, zero_mul,
          add_zero]
        exact hz2_max.trans_eq hpX_max.symm
    have hL_0z2 := hL_lt (0, z.2) h0z2_mem; rw [hL_eval] at hL_0z2
    have hL_z : α * z.1 + β * z.2 = L z := (hL_eval z.1 z.2).symm
    have hα_pos : 0 < α := by
      have hprod : 0 < α * z.1 := by linarith
      rcases eq_or_lt_of_le hz1 with hz1_0 | hz1_pos
      · rw [← hz1_0, mul_zero] at hprod; exact absurd hprod (lt_irrefl 0)
      · exact pos_of_mul_pos_left hprod hz1_pos.le
    let l : StrongDual ℝ ℝ := (-β / α) • ContinuousLinearMap.id ℝ ℝ
    let c : ℝ := u / α
    have hlc : ∀ w : K, singleModeFrontierFn pS W w.1 ≤ l w.1 + c := fun w ↦ by
      obtain ⟨pXw, hpXw, hDw⟩ := (isGreatest_singleModeFrontier_set pS W w.2.2).1
      have hmem_w : (singleModeFrontierFn pS W w.1, w.1) ∈ singleLetterISACRegion pS W := by
        rw [mem_singleLetterISACRegion_iff]
        refine ⟨PMF.pure 0, fun _ ↦ pXw, ?_, ?_, w.2.1, ?_⟩
        · rw [hpXw]; exact commRate_nonneg pS W pXw
        · simp [condCommMutualInfo_def, hpXw]
        · simp only [condSensMutualInfo_def, Fin.sum_univ_two, PMF.pure_apply, ↓reduceIte,
            ENNReal.toReal_one, one_mul, Fin.isValue, one_ne_zero, ENNReal.toReal_zero, zero_mul,
            add_zero]
          exact hDw
      have hLw := hL_lt _ hmem_w; rw [hL_eval] at hLw
      change singleModeFrontierFn pS W w.1 ≤ (-β / α) * w.1 + u / α
      have hdiv := (le_div_iff₀ hα_pos).mpr
        (show singleModeFrontierFn pS W w.1 * α ≤ u - β * w.1 by linarith)
      linarith [show (u - β * w.1) / α = (-β / α) * w.1 + u / α by ring]
    have hmul : α * z.1 ≤ α * ((-β / α) * z.2 + u / α) :=
      mul_le_mul_of_nonneg_left
        (hz1_le.trans (Convex.upperConcaveEnvelope_le hlc ⟨z.2, hz2_K⟩)) hα_pos.le
    have hrhs : α * ((-β / α) * z.2 + u / α) = -β * z.2 + u := by field_simp
    linarith

end UpperConcaveEnvelope

section NonDegenerateWitness

/-- **Non-degenerate witness for Theorem 1**: on `X = S = Y = V = Bool`, the uniform state law
and deterministic multiplicative-sensing channel `W (x, s) = δ_{(x, x ∧ s)}` admit a strictly
positive achievable pair `(R, D) = (1/4, 1/2)` inside `singleLetterISACRegion pS W`. -/
theorem witness_thm_main_region :
    ∃ (pS : PMF Bool) (W : DiscreteChannel (Bool × Bool) (Bool × Bool)) (R D : ℝ),
      0 < R ∧ 0 < D ∧
      IsAchievableISACPair pS W R D ∧
      (R, D) ∈ singleLetterISACRegion pS W := by
  let pS : PMF Bool := PMF.uniformFintype Bool
  let W : DiscreteChannel (Bool × Bool) (Bool × Bool) := fun xs ↦ PMF.pure (xs.1, xs.1 && xs.2)
  let pUnif : PMF Bool := PMF.uniformFintype Bool
  let pQ : PMF (Fin 2) := PMF.uniformFintype (Fin 2)
  let pXgQ : Fin 2 → PMF Bool := ![pUnif, PMF.pure true]
  have hWc : commMarginal pS W = fun x ↦ PMF.pure x := by
    funext x; ext y; rw [commMarginal_apply]
    cases x <;> cases y <;> simp [W, pS, PMF.uniformFintype_apply, ← two_mul,
      ENNReal.mul_inv_cancel]
  have hpure_MI : channelMutualInfo pUnif (fun x : Bool ↦ PMF.pure x) = 1 := by
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    have hout : channelOutputPMF pUnif (fun x : Bool ↦ PMF.pure x) = pUnif := by
      rw [channelOutputPMF_def]; exact PMF.bind_pure pUnif
    have hent_unif : pmfShannonEntropyReal pUnif = Real.log 2 := by
      simpa using (pmfShannonEntropyReal_eq_log_card_iff pUnif).mpr rfl
    have hent_pure : ∀ x : Bool, pmfShannonEntropyReal (PMF.pure x) = 0 := fun x ↦ by
      rw [pmfShannonEntropyReal_def]; refine Finset.sum_eq_zero fun y _ ↦ ?_
      by_cases hy : y = x
      · subst hy; simp [Real.negMulLog]
      · simp [PMF.pure_apply, hy, Real.negMulLog]
    rw [channelMutualInfo_def, hout, hent_unif]
    simp_rw [hent_pure, mul_zero, Finset.sum_const_zero, sub_zero, div_self hlog2]
  have hcomm0 : commRate pS W pUnif = 1 := by rw [commRate_def, hWc]; exact hpure_MI
  have hsens1 : sensRate pS (sensMarginal W) (PMF.pure true) = 1 := by
    rw [sensRate_def]
    have hch : sensingStateChannel (PMF.pure true) (sensMarginal W) = fun s ↦ PMF.pure s := by
      funext s; ext v; rw [sensingStateChannel_apply, Fintype.sum_bool]
      cases s <;> cases v <;> simp [sensMarginal_apply, W, PMF.pure_apply]
    rw [hch]; exact hpure_MI
  have hpQ0 : (pQ 0).toReal = 1 / 2 := by simp [pQ, PMF.uniformFintype_apply]
  have hpQ1 : (pQ 1).toReal = 1 / 2 := by simp [pQ, PMF.uniformFintype_apply]
  have hcond_comm : (1 / 2 : ℝ) ≤ condCommMutualInfo pS W pQ pXgQ := by
    rw [condCommMutualInfo_def, Fin.sum_univ_two, hpQ0, hpQ1]; dsimp [pXgQ]; rw [hcomm0]
    linarith [commRate_nonneg pS W (PMF.pure true)]
  have hcond_sens : (1 / 2 : ℝ) ≤ condSensMutualInfo pS (sensMarginal W) pQ pXgQ := by
    rw [condSensMutualInfo_def, Fin.sum_univ_two, hpQ0, hpQ1]; dsimp [pXgQ]; rw [hsens1]
    linarith [sensRate_nonneg pS (sensMarginal W) pUnif]
  have hach : IsAchievableISACPair pS W (1 / 4) (1 / 2) :=
    isAchievableISACPair_of_lt pS W pQ pXgQ (by norm_num) (by norm_num)
      (Or.inr (by linarith)) hcond_sens
  exact ⟨pS, W, 1 / 4, 1 / 2, by norm_num, by norm_num, hach,
    mem_singleLetterISACRegion_of_isAchievableISACPair pS W hach⟩

end NonDegenerateWitness

end Papers.arxiv_2605_31353

end

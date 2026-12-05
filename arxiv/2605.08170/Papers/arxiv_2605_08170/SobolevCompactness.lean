module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicole Hao, "Quantitative Sobolev
   Approximation Bounds for Neural Operators with Empirical Validation on Burgers Equation",
   arXiv:2605.08170 (v2), https://arxiv.org/abs/2605.08170. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.BoundaryChart
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Papers.arxiv_2605_08170.SobolevFoundations

import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
import PaperLib.Analysis.EllipticBoundarySystems.VectorSobolev
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Normed.Affine.Isometry
import Mathlib.Basic.Denumerable
import Papers.arxiv_2605_08170.SobolevEquivalence
import TauCeti.Analysis.Sobolev.Wkp.Classical

/-!
# Rellich–Kondrachov Compactness and Countable Hilbert Bases for `H^s(Ω)`

This module derives the Rellich–Kondrachov compact embedding theorem on bounded Lipschitz domains
(`Section 2.2`, Theorem 1 , `main.tex:144-160`) and constructs countable
orthonormal Hilbert bases for separable real Hilbert spaces and `H^s(Ω)` (`Section 3`,
`main.tex:178`) of `arXiv:2605.08170v2` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_08170.isCompactOperator_sobolevEmbedL_of_lt`: compactness of
  `sobolevEmbedL : H^s(Ω) →L[ℝ] H^t(Ω)` for all `t < s` on bounded Lipschitz domains.
* `Papers.arxiv_2605_08170.rellich_kondrachov_compact_embedding`,
  `Papers.arxiv_2605_08170.rellich_kondrachov_seq_compact`: Rellich–Kondrachov compact
  embedding (`s > t + d / 2`) and sequential compactness.
* `Papers.arxiv_2605_08170.exists_countable_hilbertBasis`,
  `Papers.arxiv_2605_08170.exists_nat_hilbertBasis_of_not_finiteDimensional`,
  `Papers.arxiv_2605_08170.not_finiteDimensional_hilbertSobolevSpace`,
  `Papers.arxiv_2605_08170.exists_nat_hilbertBasis_hilbertSobolevSpace`: countable orthonormal
  Hilbert bases on separable Hilbert spaces and `H^s(Ω)`.

## Source correspondence

* Section 2.2 (Theorem 1 , Appendix A.1 ,
  `main.tex:144-160, 872-882`): `isCompactOperator_sobolevEmbedL_of_lt`,
  `rellich_kondrachov_compact_embedding`, `rellich_kondrachov_seq_compact`.
* Section 3 (, countable Hilbert basis `\{φ_k\}_{k=1}^\infty ⊂ H^s(D)`,
  `main.tex:178`): `exists_countable_hilbertBasis`, `exists_nat_hilbertBasis_hilbertSobolevSpace`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_08170

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### Section 1: Rellich–Kondrachov Compactness on Bounded Lipschitz Domains -/

section RellichKondrachov

variable {d : ℕ}

private lemma notMem_tsupport_zero'' {E : Type*} [TopologicalSpace E] {f : E → ℝ} {x : E}
    (hx : x ∉ tsupport f) : f x = 0 := by
  by_contra h0
  exact hx (subset_tsupport f h0)

private lemma pos_dim_of_isBoundedLipschitzDomain
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω) : 0 < d := by
  rcases (MeasureTheory.isBoundedLipschitzDomain_iff.mp hΩ).2 with ⟨_, _, hLip⟩
  exact (MeasureTheory.hasLipschitzBoundary_iff.mp hLip).1

/-- **Order-Lowering Rellich–Kondrachov Compactness**: on a bounded Lipschitz domain `Ω ⊆ ℝ^d`,
the canonical embedding `sobolevEmbedL : H^s(Ω) →L[ℝ] H^t(Ω)` is a compact linear operator for
every `t < s`. -/
theorem isCompactOperator_sobolevEmbedL_of_lt
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {t s : ℕ} (hts : t < s) :
    IsCompactOperator (sobolevEmbedL (Ω := Ω) hts.le) := by
  have hd : 0 < d := pos_dim_of_isBoundedLipschitzDomain hΩ
  obtain ⟨L, hLip, _⟩ :=
    TauCeti.PDE.IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hd
  have hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    (MeasureTheory.isBoundedLipschitzDomain_iff.mp hΩ).1
  have hK : IsCompactOperator (TauCeti.PDE.wkpCastLEL (Ω := Ω) hts.le) :=
    TauCeti.PDE.isCompactOperator_wkpCastLEL_of_isLipschitzDomainWith
      (TauCeti.PDE.euclideanSplitEquiv hd).toAffineIsometryEquiv hLip hb hts
  have hfactor : sobolevEmbedL (Ω := Ω) hts.le =
      (hilbertSobolevEquivWkp Ω t).symm.toContinuousLinearMap.comp
        ((TauCeti.PDE.wkpCastLEL (Ω := Ω) hts.le).comp
          (hilbertSobolevEquivWkp Ω s).toContinuousLinearMap) := by
    ext f : 1
    apply (hilbertSobolevEquivWkp Ω t).injective
    apply TauCeti.Wkp.ext t
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply, hilbertSobolevEquivWkp_value,
      sobolevEmbedL_value, TauCeti.PDE.value_wkpCastLEL]
  rw [hfactor]
  exact (hK.comp_clm (hilbertSobolevEquivWkp Ω s).toContinuousLinearMap).clm_comp
    (hilbertSobolevEquivWkp Ω t).symm.toContinuousLinearMap

/-- **Rellich–Kondrachov Compact Embedding Theorem (`Section 2.2`)**: if `Ω ⊂ ℝ^d` is a bounded
Lipschitz domain and `s > t + d / 2`, then `t ≤ s` and the Sobolev embedding
`H^s(Ω) →L[ℝ] H^t(Ω)` is a compact operator. -/
theorem rellich_kondrachov_compact_embedding
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {t s : ℕ} (hst : (t : ℝ) + (d : ℝ) / 2 < (s : ℝ)) :
    ∃ hts : t ≤ s, IsCompactOperator (sobolevEmbedL (Ω := Ω) hts) := by
  have hd : 0 < d := pos_dim_of_isBoundedLipschitzDomain hΩ
  have hd_pos : (0 : ℝ) < (d : ℝ) / 2 := half_pos (Nat.cast_pos.mpr hd)
  have hlt_real : (t : ℝ) < (s : ℝ) := by linarith
  have hlt : t < s := Nat.cast_lt.mp hlt_real
  exact ⟨hlt.le, isCompactOperator_sobolevEmbedL_of_lt hΩ hlt⟩

/-- **Sequential Rellich–Kondrachov Compactness (`Section 2.2`)**: every norm-bounded sequence in
`H^s(Ω)` over a bounded Lipschitz domain `Ω ⊂ ℝ^d` with `s > t + d / 2` admits a subsequence
converging in `H^t(Ω)`. -/
theorem rellich_kondrachov_seq_compact
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {t s : ℕ} (hst : (t : ℝ) + (d : ℝ) / 2 < (s : ℝ))
    {u : ℕ → HilbertSobolevSpace Ω s} {R : ℝ} (hu : ∀ n, ‖u n‖ ≤ R) :
    ∃ (hts : t ≤ s) (w : HilbertSobolevSpace Ω t) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto (fun n ↦ sobolevEmbedL hts (u (φ n))) atTop (𝓝 w) := by
  obtain ⟨hts, hK⟩ := rellich_kondrachov_compact_embedding hΩ hst
  have hr : 0 < max R 1 := by positivity
  have hK_ball : IsCompact (closure (sobolevEmbedL hts '' Metric.closedBall 0 (max R 1))) :=
    (isCompactOperator_iff_isCompact_closure_image_closedBall _ hr).mp hK
  have hsub : range u ⊆ Metric.closedBall 0 (max R 1) := by
    rintro _ ⟨n, rfl⟩
    simp only [Metric.mem_closedBall, dist_zero_right]
    exact (hu n).trans (le_max_left _ _)
  have hcomp : IsCompact (closure (sobolevEmbedL hts '' range u)) :=
    IsCompact.of_isClosed_subset hK_ball isClosed_closure (closure_mono (Set.image_mono hsub))
  obtain ⟨w, _, φ, hφ, hlim⟩ := hcomp.tendsto_subseq fun n ↦
    subset_closure ⟨u n, mem_range_self n, rfl⟩
  exact ⟨hts, w, φ, hφ, hlim⟩

end RellichKondrachov

/-! ### Section 2: Countable Orthonormal Hilbert Basis -/

section CountableBasis

/-- Every separable real Hilbert space admits a countable orthonormal `HilbertBasis`. -/
theorem exists_countable_hilbertBasis
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] :
    ∃ (w : Set H) (b : HilbertBasis w ℝ H), Countable w ∧ ⇑b = ((↑) : w → H) := by
  obtain ⟨w, b, hb⟩ := exists_hilbertBasis ℝ H
  have horth : Orthonormal ℝ ((↑) : w → H) := hb ▸ b.orthonormal
  have hdisj : Pairwise fun x y : w ↦
      Disjoint (Metric.ball x.1 (1 / 2 : ℝ)) (Metric.ball y.1 (1 / 2 : ℝ)) := by
    intro x y hxy
    have hinner : ⟪x.1, y.1⟫_ℝ = 0 := horth.2 hxy
    have hx1 : ‖x.1‖ = 1 := horth.1 x
    have hy1 : ‖y.1‖ = 1 := horth.1 y
    have hsq : ‖x.1 - y.1‖ ^ 2 = 2 := by
      rw [norm_sub_sq_real, hx1, hy1, hinner]
      ring
    have hdist : (1 : ℝ) / 2 + 1 / 2 ≤ dist x.1 y.1 := by
      rw [dist_eq_norm]
      nlinarith [norm_nonneg (x.1 - y.1)]
    exact Metric.ball_disjoint_ball hdist
  have hcnt : Countable w :=
    hdisj.countable_of_isOpen_disjoint (fun _ ↦ Metric.isOpen_ball)
      (fun x ↦ ⟨x.1, Metric.mem_ball_self (by norm_num)⟩)
  exact ⟨w, b, hcnt, hb⟩

/-- Every separable infinite-dimensional real Hilbert space admits a `ℕ`-indexed orthonormal
`HilbertBasis`. -/
theorem exists_nat_hilbertBasis_of_not_finiteDimensional
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (hinf : ¬ FiniteDimensional ℝ H) :
    Nonempty (HilbertBasis ℕ ℝ H) := by
  obtain ⟨w, b, hcnt, _⟩ := exists_countable_hilbertBasis H
  have hwinf : Infinite w := by
    rw [← not_finite_iff_infinite]
    intro hfin
    have : Fintype w := Fintype.ofFinite w
    exact hinf b.toOrthonormalBasis.toBasis.finiteDimensional_of_finite
  have : Encodable w := Encodable.ofCountable w
  have : Denumerable w := Denumerable.ofEncodableOfInfinite w
  let e : ℕ ≃ w := (Denumerable.eqv w).symm
  exact ⟨HilbertBasis.mk (b.orthonormal.comp e e.injective)
    (by rw [e.surjective.range_comp b, b.dense_span])⟩

/-- On any nonempty open set `Ω ⊆ ℝ^d` in positive dimension `d > 0`, the Hilbert Sobolev space
`H^s(Ω)` is infinite-dimensional. -/
theorem not_finiteDimensional_hilbertSobolevSpace
    {d : ℕ} (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty) (s : ℕ) :
    ¬ FiniteDimensional ℝ (HilbertSobolevSpace Ω s) := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨R, hR, hballR⟩ := Metric.isOpen_iff.mp Ω.2 x₀ hx₀
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let c : ℕ → EuclideanSpace ℝ (Fin d) := fun n ↦ x₀ + ((R / 2) * (1 / 2 : ℝ) ^ n) • e₀
  let r : ℕ → ℝ := fun n ↦ (R / 8) * (1 / 2 : ℝ) ^ n
  have hr_pos : ∀ n, 0 < r n := fun n ↦ by
    dsimp [r]
    positivity
  have hball_sub : ∀ n, Metric.ball (c n) (r n) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
    intro n y hy
    apply hballR
    rw [Metric.mem_ball] at hy ⊢
    have hpow : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hdist_c : dist (c n) x₀ = (R / 2) * (1 / 2 : ℝ) ^ n := by
      rw [dist_eq_norm]
      dsimp [c]
      rw [add_sub_cancel_left, norm_smul, he₀, mul_one, Real.norm_eq_abs]
      exact abs_of_nonneg (by positivity)
    calc dist y x₀ ≤ dist y (c n) + dist (c n) x₀ := dist_triangle y (c n) x₀
      _ < r n + (R / 2) * (1 / 2 : ℝ) ^ n := by linarith
      _ = (5 / 8 : ℝ) * R * (1 / 2 : ℝ) ^ n := by dsimp [r]; ring
      _ ≤ (5 / 8 : ℝ) * R * 1 := by nlinarith
      _ < R := by linarith
  have hball_disj : Pairwise fun m n ↦
      Disjoint (Metric.ball (c m) (r m)) (Metric.ball (c n) (r n)) := by
    suffices hlt : ∀ m n : ℕ, m < n →
        Disjoint (Metric.ball (c m) (r m)) (Metric.ball (c n) (r n)) by
      intro m n hmn
      rcases lt_trichotomy m n with h1 | rfl | h2
      · exact hlt m n h1
      · exact (hmn rfl).elim
      · exact (hlt n m h2).symm
    intro m n hmn
    apply Metric.ball_disjoint_ball
    have hpow_le : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ (m + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hmn
    have hpow_succ : (1 / 2 : ℝ) ^ (m + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m := by ring
    have hdiff : c m - c n = ((R / 2) * ((1 / 2 : ℝ) ^ m - (1 / 2 : ℝ) ^ n)) • e₀ := by
      dsimp [c]
      rw [add_sub_add_left_eq_sub, ← sub_smul]
      ring_nf
    have hnonneg : 0 ≤ (R / 2) * ((1 / 2 : ℝ) ^ m - (1 / 2 : ℝ) ^ n) := by
      have : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ m :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hmn.le
      nlinarith
    rw [dist_eq_norm, hdiff, norm_smul, he₀, mul_one, Real.norm_eq_abs, abs_of_nonneg hnonneg]
    dsimp [r]
    nlinarith [pow_pos (show (0 : ℝ) < 1 / 2 by norm_num) m]
  have hbump : ∀ n : ℕ, ∃ φ : EuclideanSpace ℝ (Fin d) → ℝ,
      tsupport φ ⊆ Metric.ball (c n) (r n) ∧
        HasCompactSupport φ ∧ ContDiff ℝ (⊤ : ℕ∞) φ ∧ φ (c n) = 1 := by
    intro n
    obtain ⟨φ, hts, hcs, hcd, _, h1⟩ :=
      exists_contDiff_tsupport_subset (x := c n) (n := (⊤ : ℕ∞))
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (hr_pos n)))
    exact ⟨φ, hts, hcs, hcd, h1⟩
  choose φ hφ_ts hφ_cs hφ_cd hφ_one using hbump
  have hw_ex : ∀ n : ℕ, ∃ w : TauCeti.Wkp volume Ω 2 s,
      (TauCeti.Wkp.value s w : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict Ω] φ n := by
    intro n
    have hcd_s : ContDiff ℝ s (φ n) := (hφ_cd n).of_le (WithTop.coe_le_coe.mpr le_top)
    refine TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn s hcd_s.contDiffOn fun i _ ↦ ?_
    have hcd_i : Continuous (iteratedFDeriv ℝ i (φ n)) :=
      (hφ_cd n).continuous_iteratedFDeriv (by simp)
    have hcs_i : HasCompactSupport (iteratedFDeriv ℝ i (φ n)) :=
      (hφ_cs n).iteratedFDeriv i
    exact (hcd_i.memLp_of_hasCompactSupport hcs_i).restrict _
  choose w hw using hw_ex
  let v : ℕ → HilbertSobolevSpace Ω s := fun n ↦ (hilbertSobolevEquivWkp Ω s).symm (w n)
  have hv_ae : ∀ n : ℕ, (v n).value =ᵐ[volume.restrict Ω] φ n := by
    intro n
    have hv_eq : (v n).value = TauCeti.Wkp.value s (w n) :=
      hilbertSobolevEquivWkp_symm_value Ω s (w n)
    rw [hv_eq]
    exact hw n
  have hli : LinearIndependent ℝ v := by
    rw [linearIndependent_iff']
    intro S a ha m hm
    have hsum_val : ∀ T : Finset ℕ, (∑ n ∈ T, a n • v n).value = ∑ n ∈ T, a n • (v n).value := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | insert k T' hk ih =>
          rw [Finset.sum_insert hk, Finset.sum_insert hk, HilbertSobolevSpace.value_add,
            HilbertSobolevSpace.value_smul, ih]
    have hval0 : (∑ n ∈ S, a n • v n).value = 0 := by rw [ha, HilbertSobolevSpace.value_zero]
    have hae_lin : ∀ T : Finset ℕ, ((∑ n ∈ T, a n • (v n).value :
        Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) : _ → ℝ) =ᵐ[
        volume.restrict Ω] fun x ↦ ∑ n ∈ T, a n * (v n).value x := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
          filter_upwards [Lp.coeFn_zero ℝ 2
            (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))] with x hx
          simpa using hx
      | insert k T' hk ih =>
          simp only [Finset.sum_insert hk]
          filter_upwards [Lp.coeFn_add (a k • (v k).value) (∑ n ∈ T', a n • (v n).value),
            Lp.coeFn_smul (a k) (v k).value, ih] with x hadd hsmul hrest
          rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hrest]
    have hae_sum : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ∑ n ∈ S, a n * φ n x = 0 := by
      have hae0 : ((∑ n ∈ S, a n • v n).value : _ → ℝ) =ᵐ[volume.restrict Ω] 0 := by
        rw [hval0]
        exact Lp.coeFn_zero _ _ _
      have hae_fin : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ∀ n ∈ S, (v n).value x = φ n x :=
        ae_ball_iff (Finset.countable_toSet S) |>.mpr fun n _ ↦ hv_ae n
      filter_upwards [hae0, hae_lin S, hae_fin] with x hx0 hlin hfin
      rw [hsum_val S] at hx0
      have h1 : ∑ n ∈ S, a n * (v n).value x = 0 := by
        rw [← hlin, hx0]
        rfl
      calc ∑ n ∈ S, a n * φ n x = ∑ n ∈ S, a n * (v n).value x :=
            Finset.sum_congr rfl fun n hn ↦ by rw [hfin n hn]
        _ = 0 := h1
    let U : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball (c m) (r m) ∩ {x | φ m x ≠ 0}
    have hU_open : IsOpen U :=
      Metric.isOpen_ball.inter ((hφ_cd m).continuous.isOpen_preimage {0}ᶜ isOpen_compl_singleton)
    have hU_ne : U.Nonempty := ⟨c m, Metric.mem_ball_self (hr_pos m), by simp [hφ_one m]⟩
    have hU_sub : U ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
      inter_subset_left.trans (hball_sub m)
    have hU_pos : (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) U ≠ 0 := by
      rw [Measure.restrict_apply hU_open.measurableSet, inter_eq_left.mpr hU_sub]
      exact (hU_open.measure_pos volume hU_ne).ne'
    have hex_pt : ∃ x ∈ U, ∑ n ∈ S, a n * φ n x = 0 := by
      by_contra hnone
      push Not at hnone
      have hsub_ae : U ⊆ {x | ∑ n ∈ S, a n * φ n x ≠ 0} := fun x hx ↦ hnone x hx
      have hzero_meas : (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) U = 0 :=
        measure_mono_null hsub_ae (ae_iff.mp hae_sum)
      exact hU_pos hzero_meas
    obtain ⟨x, hxU, hxsum⟩ := hex_pt
    have hsingle : ∑ n ∈ S, a n * φ n x = a m * φ m x := by
      refine Finset.sum_eq_single m ?_ (fun hnm ↦ (hnm hm).elim)
      intro n _ hnm
      have hnot_ball : x ∉ Metric.ball (c n) (r n) :=
        Set.disjoint_left.mp (hball_disj hnm.symm) hxU.1
      have hnot_supp : x ∉ tsupport (φ n) := fun hmem ↦ hnot_ball (hφ_ts n hmem)
      rw [notMem_tsupport_zero'' hnot_supp, mul_zero]
    rw [hsingle] at hxsum
    exact (mul_eq_zero.mp hxsum).resolve_right hxU.2
  intro hfd
  let N := Module.finrank ℝ (HilbertSobolevSpace Ω s)
  have hli_fin : LinearIndependent ℝ (v ∘ Fin.val : Fin (N + 1) → HilbertSobolevSpace Ω s) :=
    hli.comp Fin.val Fin.val_injective
  have hcard := hli_fin.fintype_card_le_finrank
  simp [N] at hcard

/-- **Countable Orthonormal Basis of `H^s(Ω)` (`Section 3`, `\{φ_k\}_{k=1}^\infty ⊂ H^s(D)`)**:
for any nonempty open set `Ω ⊆ ℝ^d` in positive dimension `d > 0` and any `s : ℕ`,
`HilbertSobolevSpace Ω s` admits a `ℕ`-indexed orthonormal `HilbertBasis`. -/
theorem exists_nat_hilbertBasis_hilbertSobolevSpace
    {d : ℕ} (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty) (s : ℕ) :
    Nonempty (HilbertBasis ℕ ℝ (HilbertSobolevSpace Ω s)) :=
  exists_nat_hilbertBasis_of_not_finiteDimensional (HilbertSobolevSpace Ω s)
    (not_finiteDimensional_hilbertSobolevSpace hd hne s)

end CountableBasis

end Papers.arxiv_2605_08170

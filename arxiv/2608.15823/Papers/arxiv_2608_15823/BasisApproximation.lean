module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Reza Haj Saeedi Sadegh, Jody Trout,
   "Fredholm Δ-Filtrations of Fredholm Groups", arXiv:2608.15823,
   https://arxiv.org/abs/2608.15823. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fredholm.PerturbationClass
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.Bases
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import PaperLib.Analysis.GammaRadonifying.SchattenSquareFunction
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Basic.Denumerable
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.OperatorIdeal.Family
import TauCeti.Analysis.OperatorIdeal.Family.Schatten

/-!
# Shrinking Schauder Bases and Compact / Schatten Sandwich Approximations

This module develops the functional-analytic approximation machinery supporting Proposition 4(a)
and Proposition 4(b) of `arXiv:2608.15823`:

1. **Shrinking Schauder bases**: tail subspaces `basisTailSubspace`, restricted dual norms
   `tailDualNorm`, the shrinking property `IsShrinking`, kernel identification
   `ker_proj_eq_basisTailSubspace`, and operator-norm convergence `f ∘ (I - P_n) → 0`
   (`tendsto_comp_one_sub_proj_of_isShrinking`).
2. **Compact-operator approximation**: norm convergence `P_n ∘ T → T` for every compact operator
   `T` and Schauder basis (`tendsto_proj_comp_of_isCompactOperator`), together with right and
   two-sided sandwich convergence `T ∘ P_n → T` and `P_n ∘ T ∘ P_n → T` when the basis is
   shrinking (`tendsto_comp_proj_of_isShrinking`, `tendsto_sandwich_of_isShrinking`,
   `tendsto_sandwich_compact`).
3. **Hilbert-space orthonormal bases and Schatten-class sandwich approximation**: every countable
   orthonormal basis is shrinking (`hilbertBasis_isShrinking`), every separable
   infinite-dimensional real Hilbert space admits a `HilbertBasis ℕ ℝ E`
   (`exists_hilbertBasis_nat`), and `P_n ∘ T ∘ P_n → T` in every Schatten class `P_q(E)`
   (`1 ≤ q < ∞`, `tendsto_sandwich_schatten`).
4. **Negative benchmark**: the standard unit vector basis `stdL1Basis` of `ℓ¹(ℕ, ℝ)` (`RealL1`) is
   a Schauder basis that is not shrinking (`not_isShrinking_stdL1Basis`).

All results in this module are proved under standard Lean axioms.
-/

public section

noncomputable section

open Filter Set Topology
open scoped BigOperators ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2608_15823

/-! ### Section 1: Shrinking Schauder Bases -/

private lemma tendsto_finset_sum_zero {ι M : Type*} [TopologicalSpace M] [AddCommMonoid M]
    [ContinuousAdd M] (s : Finset ι) (g : ι → ℕ → M)
    (hg : ∀ i ∈ s, Tendsto (g i) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑ i ∈ s, g i n) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact tendsto_const_nhds
  | @insert a s ha ih =>
    have h1 : Tendsto (g a) atTop (𝓝 0) := hg a (Finset.mem_insert_self a s)
    have h2 : Tendsto (fun n ↦ ∑ i ∈ s, g i n) atTop (𝓝 0) :=
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have hsum : (fun n ↦ ∑ i ∈ insert a s, g i n) = fun n ↦ g a n + ∑ i ∈ s, g i n := by
      funext n
      exact Finset.sum_insert ha
    rw [hsum]
    simpa only [add_zero] using h1.add h2

section ShrinkingBasis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The closed linear span of the tail `{b i : i ≥ n}` of a Schauder basis `b`. -/
def basisTailSubspace (b : SchauderBasis ℝ E) (n : ℕ) : Submodule ℝ E :=
  (Submodule.span ℝ (b '' Set.Ici n)).topologicalClosure

/-- Definitional unfolding lemma for `basisTailSubspace`. -/
theorem basisTailSubspace_def (b : SchauderBasis ℝ E) (n : ℕ) :
    basisTailSubspace b n = (Submodule.span ℝ (b '' Set.Ici n)).topologicalClosure := by
  rfl

/-- The operator norm `‖f‖_n` of a bounded linear functional `f` restricted to the `n`-th tail
subspace `basisTailSubspace b n`. -/
def tailDualNorm (b : SchauderBasis ℝ E) (f : StrongDual ℝ E) (n : ℕ) : ℝ :=
  ‖f.comp (basisTailSubspace b n).subtypeL‖

/-- Definitional unfolding lemma for `tailDualNorm`. -/
theorem tailDualNorm_def (b : SchauderBasis ℝ E) (f : StrongDual ℝ E) (n : ℕ) :
    tailDualNorm b f n = ‖f.comp (basisTailSubspace b n).subtypeL‖ := by
  rfl

/-- A Schauder basis `b` is shrinking if `tailDualNorm b f n → 0` as `n → ∞` for every continuous
linear functional `f : StrongDual ℝ E`. -/
def IsShrinking (b : SchauderBasis ℝ E) : Prop :=
  ∀ f : StrongDual ℝ E, Tendsto (fun n ↦ tailDualNorm b f n) atTop (𝓝 0)

/-- Characterization lemma for `IsShrinking`. -/
theorem isShrinking_iff (b : SchauderBasis ℝ E) :
    IsShrinking b ↔ ∀ f : StrongDual ℝ E, Tendsto (fun n ↦ tailDualNorm b f n) atTop (𝓝 0) :=
  Iff.rfl

/-- The kernel of the `n`-th basis projection `b.proj n` coincides with the closed tail subspace
`basisTailSubspace b n`. -/
theorem ker_proj_eq_basisTailSubspace (b : SchauderBasis ℝ E) (n : ℕ) :
    (b.proj n).toLinearMap.ker = basisTailSubspace b n := by
  apply le_antisymm
  · intro x hx
    have hpx : b.proj n x = 0 := hx
    have hmem : ∀ᶠ m in atTop, b.proj m x ∈ (Submodule.span ℝ (b '' Set.Ici n) : Set E) := by
      refine Filter.eventually_atTop.2 ⟨n, fun m hnm ↦ ?_⟩
      have hsub : b.proj m x = ∑ i ∈ Finset.Ico n m, b.coord i x • b i := by
        have hsplit : Finset.range m = Finset.range n ∪ Finset.Ico n m := by
          ext i
          simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
          omega
        have hdisj : Disjoint (Finset.range n) (Finset.Ico n m) := by
          rw [Finset.disjoint_left]
          intro i hi1 hi2
          simp only [Finset.mem_range, Finset.mem_Ico] at hi1 hi2
          omega
        rw [b.proj_apply, hsplit, Finset.sum_union hdisj, ← b.proj_apply, hpx, zero_add]
      rw [hsub]
      refine Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact ⟨i, (Finset.mem_Ico.1 hi).1, rfl⟩
    exact mem_closure_of_tendsto (b.tendsto_proj x) hmem
  · rw [basisTailSubspace_def]
    have hclosed : IsClosed ((b.proj n).toLinearMap.ker : Set E) := (b.proj n).isClosed_ker
    refine (Submodule.span ℝ (b '' Set.Ici n)).topologicalClosure_minimal ?_ hclosed
    rw [Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    have hni : ¬ i < n := Nat.not_lt.mpr hi
    change b.proj n (b i) = 0
    rw [b.proj_apply_basis_mem, ite_eq_right_iff.mpr fun h ↦ (hni h).elim]

private lemma one_sub_proj_mem_basisTailSubspace (b : SchauderBasis ℝ E) (n : ℕ) (x : E) :
    (1 - b.proj n) x ∈ basisTailSubspace b n := by
  rw [← ker_proj_eq_basisTailSubspace]
  change b.proj n (x - b.proj n x) = 0
  rw [map_sub, b.proj_comp, min_self, sub_self]

private lemma norm_one_sub_proj_le [CompleteSpace E] (b : SchauderBasis ℝ E) (n : ℕ) :
    ‖(1 : E →L[ℝ] E) - b.proj n‖ ≤ 1 + (b.nnNormProjBound : ℝ) := by
  calc ‖(1 : E →L[ℝ] E) - b.proj n‖
      ≤ ‖(1 : E →L[ℝ] E)‖ + ‖b.proj n‖ := norm_sub_le _ _
    _ ≤ 1 + (b.nnNormProjBound : ℝ) := by
        gcongr
        · exact ContinuousLinearMap.norm_id_le
        · exact b.norm_proj_le_nnNormProjBound n

/-- If `b` is a shrinking Schauder basis of a Banach space `E`, then `f ∘ (I - P_n) → 0` in
operator norm for every `f : StrongDual ℝ E`. -/
theorem tendsto_comp_one_sub_proj_of_isShrinking [CompleteSpace E] {b : SchauderBasis ℝ E}
    (hb : IsShrinking b) (f : StrongDual ℝ E) :
    Tendsto (fun n ↦ f.comp (1 - b.proj n)) atTop (𝓝 0) := by
  have hC : 0 ≤ 1 + (b.nnNormProjBound : ℝ) := by positivity
  have hle : ∀ n, ‖f.comp (1 - b.proj n)‖ ≤
      tailDualNorm b f n * (1 + (b.nnNormProjBound : ℝ)) := by
    intro n
    have htd : 0 ≤ tailDualNorm b f n := by
      rw [tailDualNorm_def]
      exact norm_nonneg (f.comp (basisTailSubspace b n).subtypeL)
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg htd hC) fun x ↦ ?_
    let y : basisTailSubspace b n := ⟨(1 - b.proj n) x, one_sub_proj_mem_basisTailSubspace b n x⟩
    have hy : (f.comp (1 - b.proj n)) x = (f.comp (basisTailSubspace b n).subtypeL) y := rfl
    rw [hy, tailDualNorm_def]
    calc ‖(f.comp (basisTailSubspace b n).subtypeL) y‖
        ≤ ‖f.comp (basisTailSubspace b n).subtypeL‖ * ‖y‖ :=
          ContinuousLinearMap.le_opNorm _ y
      _ = ‖f.comp (basisTailSubspace b n).subtypeL‖ * ‖(1 - b.proj n) x‖ := rfl
      _ ≤ ‖f.comp (basisTailSubspace b n).subtypeL‖ *
            (‖(1 : E →L[ℝ] E) - b.proj n‖ * ‖x‖) := by
          gcongr; exact ContinuousLinearMap.le_opNorm _ x
      _ ≤ ‖f.comp (basisTailSubspace b n).subtypeL‖ *
            ((1 + (b.nnNormProjBound : ℝ)) * ‖x‖) := by
          gcongr; exact norm_one_sub_proj_le b n
      _ = ‖f.comp (basisTailSubspace b n).subtypeL‖ *
            (1 + (b.nnNormProjBound : ℝ)) * ‖x‖ := by ring
  have hlim : Tendsto (fun n ↦ tailDualNorm b f n * (1 + (b.nnNormProjBound : ℝ))) atTop (𝓝 0) := by
    simpa only [zero_mul] using (hb f).mul_const (1 + (b.nnNormProjBound : ℝ))
  exact squeeze_zero_norm hle hlim

/-! ### Section 2: Compact-Operator Approximation -/

/-- For any Schauder basis `b` of a Banach space `E` and any compact operator `T : E →L[ℝ] E`,
the left-truncated operators `P_n ∘ T` converge to `T` in operator norm. -/
theorem tendsto_proj_comp_of_isCompactOperator [CompleteSpace E] (b : SchauderBasis ℝ E)
    {T : E →L[ℝ] E} (hT : IsCompactOperator T) :
    Tendsto (fun n ↦ (b.proj n).comp T) atTop (𝓝 T) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set C : ℝ := 1 + (b.nnNormProjBound : ℝ)
  have hC_pos : 0 < C := by positivity
  set δ : ℝ := ε / (4 * C)
  have hδ_pos : 0 < δ := by positivity
  have hK : IsCompact (closure (T '' Metric.closedBall (0 : E) 1)) :=
    (isCompactOperator_iff_isCompact_closure_image_closedBall T.toLinearMap zero_lt_one).1 hT
  obtain ⟨t, ht_fin, ht_cov⟩ := Metric.totallyBounded_iff.1 hK.totallyBounded δ hδ_pos
  have hev : ∀ᶠ n in atTop, ∀ y ∈ ht_fin.toFinset, ‖b.proj n y - y‖ < ε / 4 := by
    rw [Finset.eventually_all]
    intro y _
    have hty : Tendsto (fun n ↦ ‖b.proj n y - y‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.1 (b.tendsto_proj y)
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1 hty (ε / 4) (by positivity)
    exact Filter.eventually_atTop.2 ⟨M, fun n hn ↦ by
      simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hM n hn⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hev
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm]
  have hnorm_le : ‖(b.proj n).comp T - T‖ ≤ ε / 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    by_cases hx : x = 0
    · simp [hx]
    · have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx
      set u : E := ‖x‖⁻¹ • x
      have hu_norm : ‖u‖ = 1 := by
        simp [u, norm_smul, inv_mul_cancel₀ hxpos.ne']
      have hTu_mem : T u ∈ closure (T '' Metric.closedBall (0 : E) 1) :=
        subset_closure ⟨u, by simp [Metric.mem_closedBall, hu_norm], rfl⟩
      obtain ⟨y, hy_mem, hTu_ball⟩ := Set.mem_iUnion₂.1 (ht_cov hTu_mem)
      have hTu_dist : ‖T u - y‖ < δ := by
        simpa [Metric.mem_ball, dist_eq_norm] using hTu_ball
      have hy_fin : y ∈ ht_fin.toFinset := ht_fin.mem_toFinset.2 hy_mem
      have hproj_y : ‖b.proj n y - y‖ < ε / 4 := hN n hn y hy_fin
      have hproj_diff : ‖b.proj n (T u - y) - (T u - y)‖ ≤ C * ‖T u - y‖ := by
        calc ‖b.proj n (T u - y) - (T u - y)‖
            ≤ ‖b.proj n (T u - y)‖ + ‖T u - y‖ := norm_sub_le _ _
          _ ≤ ‖b.proj n‖ * ‖T u - y‖ + ‖T u - y‖ := by
              gcongr; exact ContinuousLinearMap.le_opNorm _ _
          _ ≤ (b.nnNormProjBound : ℝ) * ‖T u - y‖ + ‖T u - y‖ := by
              gcongr; exact b.norm_proj_le_nnNormProjBound n
          _ = C * ‖T u - y‖ := by ring
      have hTu_est : ‖((b.proj n).comp T - T) u‖ ≤ ε / 2 := by
        have hdecomp : ((b.proj n).comp T - T) u =
            (b.proj n (T u - y) - (T u - y)) + (b.proj n y - y) := by
          simp only [sub_apply, ContinuousLinearMap.comp_apply, map_sub]
          abel
        rw [hdecomp]
        have h1 : C * ‖T u - y‖ < ε / 4 := by
          calc C * ‖T u - y‖ < C * δ := by gcongr
            _ = ε / 4 := by dsimp [δ]; field_simp [hC_pos.ne']
        linarith [norm_add_le (b.proj n (T u - y) - (T u - y)) (b.proj n y - y)]
      have hx_eq : x = ‖x‖ • u := by
        simp [u, smul_smul, mul_inv_cancel₀ hxpos.ne']
      calc ‖((b.proj n).comp T - T) x‖
          = ‖((b.proj n).comp T - T) (‖x‖ • u)‖ := by rw [← hx_eq]
        _ = ‖x‖ * ‖((b.proj n).comp T - T) u‖ := by
            rw [map_smul, norm_smul, Real.norm_of_nonneg (norm_nonneg x)]
        _ ≤ ‖x‖ * (ε / 2) := by gcongr
        _ = ε / 2 * ‖x‖ := mul_comm _ _
  linarith

/-- If `b` is a shrinking Schauder basis of a Banach space `E`, then `T ∘ P_n → T` in operator norm
for every compact operator `T : E →L[ℝ] E`. -/
theorem tendsto_comp_proj_of_isShrinking [CompleteSpace E] {b : SchauderBasis ℝ E}
    (hb : IsShrinking b) {T : E →L[ℝ] E} (hT : IsCompactOperator T) :
    Tendsto (fun n ↦ T.comp (b.proj n)) atTop (𝓝 T) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set C : ℝ := 1 + (b.nnNormProjBound : ℝ)
  have hC_pos : 0 < C := by positivity
  obtain ⟨m, hm⟩ :=
    Metric.tendsto_atTop.1 (tendsto_proj_comp_of_isCompactOperator b hT) (ε / (2 * C))
      (by positivity)
  have hm0 : ‖T - (b.proj m).comp T‖ < ε / (2 * C) := by
    simpa [dist_eq_norm, norm_sub_rev] using hm m le_rfl
  have hfin_lim :
      Tendsto (fun n ↦ ((b.proj m).comp T).comp (1 - b.proj n)) atTop (𝓝 0) := by
    have hsum_eq : ∀ n, ((b.proj m).comp T).comp (1 - b.proj n) =
        ∑ i ∈ Finset.range m, (((b.coord i).comp T).comp (1 - b.proj n)).smulRight (b i) := by
      intro n
      ext x
      simp only [ContinuousLinearMap.comp_apply, FunLike.coe_sum,
        Finset.sum_apply, ContinuousLinearMap.smulRight_apply, b.proj_apply]
    simp_rw [hsum_eq]
    have hterm : ∀ i ∈ Finset.range m,
        Tendsto (fun n ↦ (((b.coord i).comp T).comp (1 - b.proj n)).smulRight (b i))
          atTop (𝓝 0) := by
      intro i _
      have h0 := tendsto_comp_one_sub_proj_of_isShrinking hb ((b.coord i).comp T)
      have h1 := (((ContinuousLinearMap.smulRightL ℝ E E).flip (b i)).continuous.tendsto 0).comp h0
      change Tendsto (fun n ↦ (((b.coord i).comp T).comp (1 - b.proj n)).smulRight (b i))
        atTop (𝓝 (((ContinuousLinearMap.smulRightL ℝ E E).flip (b i)) 0)) at h1
      rwa [map_zero] at h1
    clear hsum_eq
    exact tendsto_finset_sum_zero (Finset.range m)
      (fun i n ↦ (((b.coord i).comp T).comp (1 - b.proj n)).smulRight (b i)) hterm
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hfin_lim (ε / 2) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm]
  have hrew : T.comp (b.proj n) - T = -(T.comp (1 - b.proj n)) := by
    ext x
    simp
  have hsplit : T.comp (1 - b.proj n) =
      (T - (b.proj m).comp T).comp (1 - b.proj n) +
        ((b.proj m).comp T).comp (1 - b.proj n) := by
    rw [← ContinuousLinearMap.add_comp, sub_add_cancel]
  rw [hrew, norm_neg, hsplit]
  have h1 : ‖(T - (b.proj m).comp T).comp (1 - b.proj n)‖ < ε / 2 := by
    calc ‖(T - (b.proj m).comp T).comp (1 - b.proj n)‖
        ≤ ‖T - (b.proj m).comp T‖ * ‖(1 : E →L[ℝ] E) - b.proj n‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖T - (b.proj m).comp T‖ * C := by
          gcongr; exact norm_one_sub_proj_le b n
      _ < (ε / (2 * C)) * C := by gcongr
      _ = ε / 2 := by field_simp [hC_pos.ne']
  have h2 : ‖((b.proj m).comp T).comp (1 - b.proj n)‖ < ε / 2 := by
    simpa [dist_zero_right] using hN n hn
  linarith [norm_add_le ((T - (b.proj m).comp T).comp (1 - b.proj n))
    (((b.proj m).comp T).comp (1 - b.proj n))]

/-- If `b` is a shrinking Schauder basis of a Banach space `E`, then the two-sided sandwich
approximations `P_n ∘ T ∘ P_n` converge to `T` in operator norm for every compact operator `T`. -/
theorem tendsto_sandwich_of_isShrinking [CompleteSpace E] {b : SchauderBasis ℝ E}
    (hb : IsShrinking b) {T : E →L[ℝ] E} (hT : IsCompactOperator T) :
    Tendsto (fun n ↦ ((b.proj n).comp T).comp (b.proj n)) atTop (𝓝 T) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hle : ∀ n, ‖((b.proj n).comp T).comp (b.proj n) - T‖ ≤
      (b.nnNormProjBound : ℝ) * ‖T.comp (b.proj n) - T‖ + ‖(b.proj n).comp T - T‖ := by
    intro n
    have hsplit : ((b.proj n).comp T).comp (b.proj n) - T =
        (b.proj n).comp (T.comp (b.proj n) - T) + ((b.proj n).comp T - T) := by
      ext x
      simp
    rw [hsplit]
    calc ‖(b.proj n).comp (T.comp (b.proj n) - T) + ((b.proj n).comp T - T)‖
        ≤ ‖(b.proj n).comp (T.comp (b.proj n) - T)‖ + ‖(b.proj n).comp T - T‖ := norm_add_le _ _
      _ ≤ ‖b.proj n‖ * ‖T.comp (b.proj n) - T‖ + ‖(b.proj n).comp T - T‖ := by
          gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (b.nnNormProjBound : ℝ) * ‖T.comp (b.proj n) - T‖ + ‖(b.proj n).comp T - T‖ := by
          gcongr; exact b.norm_proj_le_nnNormProjBound n
  have h1 : Tendsto (fun n ↦ (b.nnNormProjBound : ℝ) * ‖T.comp (b.proj n) - T‖) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_comp_proj_of_isShrinking hb hT)).const_mul
        (b.nnNormProjBound : ℝ)
  have h2 : Tendsto (fun n ↦ ‖(b.proj n).comp T - T‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_proj_comp_of_isCompactOperator b hT)
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hle (by simpa only [add_zero] using h1.add h2)

/-- Carrier-level sandwich convergence in `compactBanachPerturbationClass ℝ E` for a shrinking
Schauder basis `b`. -/
theorem tendsto_sandwich_compact [CompleteSpace E] {b : SchauderBasis ℝ E} (hb : IsShrinking b)
    (T : (ContinuousLinearMap.compactBanachPerturbationClass ℝ E).Carrier) :
    Tendsto (fun n ↦
      (ContinuousLinearMap.compactBanachPerturbationClass ℝ E).toNormedPerturbationClass.sandwichL
        (b.proj n) (b.proj n) T)
      atTop (𝓝 T) := by
  have hT : IsCompactOperator T.toCLM := by
    have hmem :
        T.toCLM ∈ (ContinuousLinearMap.compactBanachPerturbationClass ℝ E).toPerturbationClass :=
      ContinuousLinearMap.BanachPerturbationClass.mem_toPerturbationClass_of_carrier T
    exact (ContinuousLinearMap.mem_compactBanachPerturbationClass_iff ℝ).1 hmem
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm : ∀ n,
      ‖(ContinuousLinearMap.compactBanachPerturbationClass ℝ E).toNormedPerturbationClass.sandwichL
          (b.proj n) (b.proj n) T - T‖ =
        ‖((b.proj n).comp T.toCLM).comp (b.proj n) - T.toCLM‖ := by
    intro n
    rw [ContinuousLinearMap.compactBanachPerturbationClass_norm,
      ContinuousLinearMap.NormedPerturbationClass.Carrier.toCLM_sub,
      ContinuousLinearMap.NormedPerturbationClass.toCLM_sandwichL]
  simp_rw [hnorm]
  exact tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_sandwich_of_isShrinking hb hT)

end ShrinkingBasis

/-! ### Section 3: Hilbert-Space Orthonormal Bases and Schatten Approximation -/

section HilbertAndSchatten

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma hilbertProj_inner_symm (b : HilbertBasis ℕ ℝ E) (n : ℕ) (x y : E) :
    ⟪b.toSchauderBasis.proj n x, y⟫_ℝ = ⟪x, b.toSchauderBasis.proj n y⟫_ℝ := by
  simp only [SchauderBasis.proj_apply, HilbertBasis.toSchauderBasis_coord,
    HilbertBasis.toSchauderBasis_basis, innerSL_apply_apply, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_comm x (b i), mul_comm]

private lemma norm_hilbertProj_le_one (b : HilbertBasis ℕ ℝ E) (n : ℕ) :
    ‖b.toSchauderBasis.proj n‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  set P := b.toSchauderBasis.proj n
  have horth : ⟪P x, x - P x⟫_ℝ = 0 := by
    rw [hilbertProj_inner_symm, map_sub, b.toSchauderBasis.proj_comp, min_self, sub_self,
      inner_zero_right]
  have hsq : ‖P x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    have hadd : x = P x + (x - P x) := by abel
    have hpyth : ‖x‖ ^ 2 = ‖P x‖ ^ 2 + 2 * ⟪P x, x - P x⟫_ℝ + ‖x - P x‖ ^ 2 := by
      conv_lhs => rw [hadd]
      rw [norm_add_sq_real]
    rw [horth, mul_zero, add_zero] at hpyth
    nlinarith [sq_nonneg ‖x - P x‖]
  nlinarith [norm_nonneg (P x), norm_nonneg x]

/-- Every countable orthonormal basis of a real Hilbert space is a shrinking Schauder basis. -/
theorem hilbertBasis_isShrinking [CompleteSpace E] (b : HilbertBasis ℕ ℝ E) :
    IsShrinking b.toSchauderBasis := by
  intro f
  set v : E := (InnerProductSpace.toDual ℝ E).symm f
  have hfv : ∀ x : E, f x = ⟪v, x⟫_ℝ := fun x ↦ by
    simp [v]
  have hle : ∀ n, tailDualNorm b.toSchauderBasis f n ≤
      ‖b.toSchauderBasis.proj n v - v‖ := by
    intro n
    rw [tailDualNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    have hpx : b.toSchauderBasis.proj n x.1 = 0 := by
      have hxmem : x.1 ∈ (b.toSchauderBasis.proj n).toLinearMap.ker := by
        rw [ker_proj_eq_basisTailSubspace]
        exact x.2
      exact hxmem
    have hfx : (f.comp (basisTailSubspace b.toSchauderBasis n).subtypeL) x =
        ⟪v - b.toSchauderBasis.proj n v, x.1⟫_ℝ := by
      change f x.1 = _
      rw [hfv, inner_sub_left, hilbertProj_inner_symm b n v x.1, hpx, inner_zero_right, sub_zero]
    rw [hfx, Real.norm_eq_abs]
    calc |⟪v - b.toSchauderBasis.proj n v, x.1⟫_ℝ|
        ≤ ‖v - b.toSchauderBasis.proj n v‖ * ‖x.1‖ := abs_real_inner_le_norm _ _
      _ = ‖b.toSchauderBasis.proj n v - v‖ * ‖x‖ := by rw [norm_sub_rev]; rfl
  have hlim : Tendsto (fun n ↦ ‖b.toSchauderBasis.proj n v - v‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 (b.toSchauderBasis.tendsto_proj v)
  have hnonneg : ∀ n, 0 ≤ tailDualNorm b.toSchauderBasis f n := fun n ↦ by
    rw [tailDualNorm_def]
    exact norm_nonneg (f.comp (basisTailSubspace b.toSchauderBasis n).subtypeL)
  exact squeeze_zero hnonneg hle hlim

/-- Every separable infinite-dimensional real Hilbert space admits a countable orthonormal basis
indexed by `ℕ`. -/
theorem exists_hilbertBasis_nat [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    (hinf : ¬ FiniteDimensional ℝ E) : Nonempty (HilbertBasis ℕ ℝ E) := by
  classical
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℝ E
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense E
  have hball_nonempty : ∀ i : w, (Metric.ball (b i) (1 / 2) ∩ D).Nonempty := fun i ↦
    hD_dense.inter_open_nonempty (Metric.ball (b i) (1 / 2)) Metric.isOpen_ball
      (Metric.nonempty_ball.2 (by positivity))
  choose g hgb hgD using hball_nonempty
  have hg_inj : Function.Injective g := by
    intro i j hij
    by_contra hne
    have hdist_lt : dist (b i) (b j) < 1 := by
      have hi : dist (g i) (b i) < 1 / 2 := Metric.mem_ball.1 (hgb i)
      have hj : dist (g j) (b j) < 1 / 2 := Metric.mem_ball.1 (hgb j)
      rw [← hij] at hj
      calc dist (b i) (b j)
          ≤ dist (b i) (g i) + dist (g i) (b j) := dist_triangle _ _ _
        _ = dist (g i) (b i) + dist (g i) (b j) := by rw [dist_comm (b i) (g i)]
        _ < 1 / 2 + 1 / 2 := add_lt_add hi hj
        _ = 1 := by norm_num
    have hsq : dist (b i) (b j) ^ 2 = 2 := by
      rw [dist_eq_norm, norm_sub_sq_real, b.orthonormal.1 i, b.orthonormal.1 j,
        b.orthonormal.2 hne]
      norm_num
    nlinarith [dist_nonneg (x := b i) (y := b j)]
  have hcount_w : Countable w := by
    have hD_sub : Countable D := hD_count.to_subtype
    exact Function.Injective.countable (f := fun i : w ↦ (⟨g i, hgD i⟩ : D)) fun i j h ↦
      hg_inj (congrArg Subtype.val h)
  have hinf_w : Infinite w := by
    rw [← not_finite_iff_infinite]
    intro hfin
    have : Fintype w := Fintype.ofFinite w
    exact hinf (Module.Finite.of_basis b.toOrthonormalBasis.toBasis)
  have : Encodable w := Encodable.ofCountable w
  have : Denumerable w := Denumerable.ofEncodableOfInfinite w
  let e : ℕ ≃ w := (Denumerable.eqv w).symm
  refine ⟨HilbertBasis.mk (b.orthonormal.comp e e.injective) ?_⟩
  rw [Set.range_comp, e.surjective.range_eq, Set.image_univ]
  exact b.dense_span.ge

private lemma mem_schattenToSubmodule [CompleteSpace E] {q : ℝ} (hq : 1 ≤ q) {T : E →L[ℝ] E}
    (hT : TauCeti.IsSchatten q hq T) :
    T ∈
      ((ContinuousLinearMap.schattenBanachPerturbationClass ℝ E q
        hq).toNormedPerturbationClass).toSubmodule := by
  have hmem : T ∈
      (ContinuousLinearMap.schattenBanachPerturbationClass ℝ E q hq).toPerturbationClass :=
    (ContinuousLinearMap.mem_schattenBanachPerturbationClass_iff ℝ).2 hT
  rw [← ContinuousLinearMap.BanachPerturbationClass.toNormedPerturbationClass_toPerturbationClass]
    at hmem
  exact ContinuousLinearMap.PerturbationClass.mem_toSubmodule.2 hmem

private lemma norm_sandwich_schatten_le [CompleteSpace E] (b : HilbertBasis ℕ ℝ E)
    {q : ℝ} (hq : 1 ≤ q) (n : ℕ)
    (S : (ContinuousLinearMap.schattenBanachPerturbationClass ℝ E q hq).Carrier) :
    ‖(ContinuousLinearMap.schattenBanachPerturbationClass ℝ E q
        hq).toNormedPerturbationClass.sandwichL
        (b.toSchauderBasis.proj n) (b.toSchauderBasis.proj n) S‖ ≤ ‖S‖ := by
  let Φ := TauCeti.OperatorIdealFamily.schatten ℝ q hq
  have hPn : ‖b.toSchauderBasis.proj n‖ ≤ 1 := norm_hilbertProj_le_one b n
  rw [ContinuousLinearMap.schattenBanachPerturbationClass_norm,
    ContinuousLinearMap.schattenBanachPerturbationClass_norm,
    ContinuousLinearMap.NormedPerturbationClass.toCLM_sandwichL]
  have hfin : Φ.gauge S.toCLM ≠ ⊤ := by
    have hmem : TauCeti.IsSchatten q hq S.toCLM :=
      (ContinuousLinearMap.mem_schattenBanachPerturbationClass_iff ℝ).1
        (ContinuousLinearMap.BanachPerturbationClass.mem_toPerturbationClass_of_carrier S)
    have hlt : (Φ.operatorGauge E E) S.toCLM < ⊤ :=
      TauCeti.OperatorGauge.mem_finiteSubmodule.1 hmem
    rw [TauCeti.OperatorIdealFamily.operatorGauge_apply] at hlt
    exact hlt.ne
  refine ENNReal.toReal_mono hfin ?_
  exact (Φ.gauge_comp_right_le_self _ hPn).trans (Φ.gauge_comp_left_le_self hPn S.toCLM)

private lemma tendsto_sandwich_schatten_rankOne [CompleteSpace E] (b : HilbertBasis ℕ ℝ E)
    {q : ℝ} (hq : 1 ≤ q) (h v : E) :
    let P := ContinuousLinearMap.schattenBanachPerturbationClass ℝ E q hq
    let R : P.Carrier := ⟨(innerSL ℝ h).smulRight v, mem_schattenToSubmodule hq (by
      have hr := (TauCeti.SchattenSpace.rankOne (𝕜 := ℝ) q hq h v).mem_finiteSubmodule
      rwa [TauCeti.SchattenSpace.toContinuousLinearMap_rankOne] at hr)⟩
    Tendsto (fun n ↦ P.toNormedPerturbationClass.sandwichL
      (b.toSchauderBasis.proj n) (b.toSchauderBasis.proj n) R) atTop (𝓝 R) := by
  intro P R
  let Φ := TauCeti.OperatorIdealFamily.schatten ℝ q hq
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hle : ∀ n,
      ‖P.toNormedPerturbationClass.sandwichL (b.toSchauderBasis.proj n)
          (b.toSchauderBasis.proj n) R - R‖ ≤
        ‖h - b.toSchauderBasis.proj n h‖ * ‖v‖ + ‖h‖ * ‖v - b.toSchauderBasis.proj n v‖ := by
    intro n
    set Pn := b.toSchauderBasis.proj n
    let A : P.Carrier := ⟨(innerSL ℝ (h - Pn h)).smulRight v, mem_schattenToSubmodule hq (by
      have hr := (TauCeti.SchattenSpace.rankOne (𝕜 := ℝ) q hq (h - Pn h) v).mem_finiteSubmodule
      rwa [TauCeti.SchattenSpace.toContinuousLinearMap_rankOne] at hr)⟩
    let B : P.Carrier := ⟨(innerSL ℝ (Pn h)).smulRight (v - Pn v), mem_schattenToSubmodule hq (by
      have hr := (TauCeti.SchattenSpace.rankOne (𝕜 := ℝ) q hq (Pn h) (v - Pn v)).mem_finiteSubmodule
      rwa [TauCeti.SchattenSpace.toContinuousLinearMap_rankOne] at hr)⟩
    have hdiff : R - P.toNormedPerturbationClass.sandwichL Pn Pn R = A + B := by
      apply ContinuousLinearMap.NormedPerturbationClass.Carrier.toCLM_injective
      rw [ContinuousLinearMap.NormedPerturbationClass.Carrier.toCLM_sub,
        ContinuousLinearMap.NormedPerturbationClass.toCLM_sandwichL,
        ContinuousLinearMap.NormedPerturbationClass.Carrier.toCLM_add]
      ext x
      simp only [R, A, B, sub_apply, add_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
        innerSL_apply_apply, map_smul, inner_sub_left, smul_sub, sub_smul]
      rw [hilbertProj_inner_symm b n h x]
      abel
    have hnormA : ‖A‖ = ‖h - Pn h‖ * ‖v‖ := by
      rw [ContinuousLinearMap.schattenBanachPerturbationClass_norm]
      change (Φ.gauge ((innerSL ℝ (h - Pn h)).smulRight v)).toReal = _
      rw [TauCeti.gauge_schatten_smulRight, ENNReal.toReal_mul, toReal_eNorm, toReal_eNorm]
    have hnormB : ‖B‖ = ‖Pn h‖ * ‖v - Pn v‖ := by
      rw [ContinuousLinearMap.schattenBanachPerturbationClass_norm]
      change (Φ.gauge ((innerSL ℝ (Pn h)).smulRight (v - Pn v))).toReal = _
      rw [TauCeti.gauge_schatten_smulRight, ENNReal.toReal_mul, toReal_eNorm, toReal_eNorm]
    have hPnh : ‖Pn h‖ ≤ ‖h‖ := by
      calc ‖Pn h‖ ≤ ‖Pn‖ * ‖h‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1 * ‖h‖ := by gcongr; exact norm_hilbertProj_le_one b n
        _ = ‖h‖ := one_mul _
    rw [norm_sub_rev, hdiff]
    calc ‖A + B‖ ≤ ‖A‖ + ‖B‖ := norm_add_le A B
      _ = ‖h - Pn h‖ * ‖v‖ + ‖Pn h‖ * ‖v - Pn v‖ := by rw [hnormA, hnormB]
      _ ≤ ‖h - Pn h‖ * ‖v‖ + ‖h‖ * ‖v - Pn v‖ := by gcongr
  have h1 : Tendsto (fun n ↦ ‖h - b.toSchauderBasis.proj n h‖ * ‖v‖) atTop (𝓝 0) := by
    have hh : Tendsto (fun n ↦ ‖h - b.toSchauderBasis.proj n h‖) atTop (𝓝 0) := by
      simpa only [norm_sub_rev] using
        tendsto_iff_norm_sub_tendsto_zero.1 (b.toSchauderBasis.tendsto_proj h)
    simpa only [zero_mul] using hh.mul_const ‖v‖
  have h2 : Tendsto (fun n ↦ ‖h‖ * ‖v - b.toSchauderBasis.proj n v‖) atTop (𝓝 0) := by
    have hv : Tendsto (fun n ↦ ‖v - b.toSchauderBasis.proj n v‖) atTop (𝓝 0) := by
      simpa only [norm_sub_rev] using
        tendsto_iff_norm_sub_tendsto_zero.1 (b.toSchauderBasis.tendsto_proj v)
    simpa only [mul_zero] using hv.const_mul ‖h‖
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hle (by simpa only [add_zero] using h1.add h2)

private lemma tendsto_sandwich_schatten_finiteRank [CompleteSpace E] (b : HilbertBasis ℕ ℝ E)
    {q : ℝ} (hq : 1 ≤ q)
    (R : (ContinuousLinearMap.schattenBanachPerturbationClass ℝ E q hq).Carrier)
    (hR : Module.Finite ℝ (LinearMap.range (R.toCLM : E →ₗ[ℝ] E))) :
    Tendsto (fun n ↦
      (ContinuousLinearMap.schattenBanachPerturbationClass ℝ E q
        hq).toNormedPerturbationClass.sandwichL
        (b.toSchauderBasis.proj n) (b.toSchauderBasis.proj n) R)
      atTop (𝓝 R) := by
  let P := ContinuousLinearMap.schattenBanachPerturbationClass ℝ E q hq
  let V : Submodule ℝ E := LinearMap.range (R.toCLM : E →ₗ[ℝ] E)
  have : FiniteDimensional ℝ V := hR
  let e := stdOrthonormalBasis ℝ V
  let term : Fin (Module.finrank ℝ V) → P.Carrier := fun i ↦
    ⟨(innerSL ℝ (ContinuousLinearMap.adjoint R.toCLM (e i : E))).smulRight (e i : E),
      mem_schattenToSubmodule hq (by
        have hr := (TauCeti.SchattenSpace.rankOne (𝕜 := ℝ) q hq
          (ContinuousLinearMap.adjoint R.toCLM (e i : E)) (e i : E)).mem_finiteSubmodule
        rwa [TauCeti.SchattenSpace.toContinuousLinearMap_rankOne] at hr)⟩
  have hR_eq : R = ∑ i : Fin (Module.finrank ℝ V), term i := by
    apply ContinuousLinearMap.NormedPerturbationClass.Carrier.toCLM_injective
    have hsum_clm : (∑ i : Fin (Module.finrank ℝ V), term i).toCLM =
        ∑ i : Fin (Module.finrank ℝ V), (term i).toCLM := by
      simpa only [ContinuousLinearMap.NormedPerturbationClass.inclL_apply] using
        map_sum P.toNormedPerturbationClass.inclL term Finset.univ
    rw [hsum_clm]
    ext x
    let y : V := ⟨R.toCLM x, ⟨x, rfl⟩⟩
    have hy : y = ∑ i : Fin (Module.finrank ℝ V), ⟪e i, y⟫_ℝ • e i := (e.sum_repr' y).symm
    have hy_coe :
        R.toCLM x = ∑ i : Fin (Module.finrank ℝ V), ⟪(e i : E), R.toCLM x⟫_ℝ • (e i : E) := by
      simpa only [y, Submodule.coe_sum, Submodule.coe_smul_of_tower, Submodule.coe_inner] using
        congrArg Subtype.val hy
    rw [hy_coe]
    simp only [term, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
  rw [hR_eq]
  simp_rw [map_sum]
  let S : ℕ → P.Carrier →L[ℝ] P.Carrier := fun n ↦
    P.toNormedPerturbationClass.sandwichL
      (b.toSchauderBasis.proj n) (b.toSchauderBasis.proj n)
  have hterm : ∀ i ∈ Finset.univ, Tendsto (fun n ↦ S n (term i)) atTop (𝓝 (term i)) :=
    fun i _ ↦ tendsto_sandwich_schatten_rankOne b hq
      (ContinuousLinearMap.adjoint R.toCLM (e i : E)) (e i : E)
  have hzero : ∀ i ∈ Finset.univ, Tendsto (fun n ↦ S n (term i) - term i) atTop (𝓝 0) :=
    fun i hi ↦ sub_self (term i) ▸ (hterm i hi).sub tendsto_const_nhds
  have hsum0 := tendsto_finset_sum_zero Finset.univ (fun i n ↦ S n (term i) - term i) hzero
  have hsum_eq : (fun n ↦ ∑ i : Fin (Module.finrank ℝ V), S n (term i)) =
      fun n ↦ (∑ i : Fin (Module.finrank ℝ V), (S n (term i) - term i)) +
        ∑ i : Fin (Module.finrank ℝ V), term i := by
    funext n
    rw [Finset.sum_sub_distrib, sub_add_cancel]
  change Tendsto (fun n ↦ ∑ i : Fin (Module.finrank ℝ V), S n (term i)) atTop (𝓝 _)
  rw [hsum_eq]
  simpa only [zero_add] using hsum0.add tendsto_const_nhds

/-- For any countable orthonormal basis `b` of a real Hilbert space `E` and any `1 ≤ q < ∞`, the
two-sided orthogonal-projection sandwiches `P_n ∘ T ∘ P_n` converge to `T` in the Schatten
`q`-class `schattenBanachPerturbationClass ℝ E q hq`. -/
theorem tendsto_sandwich_schatten [CompleteSpace E] (b : HilbertBasis ℕ ℝ E)
    {q : ℝ} (hq : 1 ≤ q)
    (T : (ContinuousLinearMap.schattenBanachPerturbationClass ℝ E q hq).Carrier) :
    Tendsto (fun n ↦
      (ContinuousLinearMap.schattenBanachPerturbationClass ℝ E q
        hq).toNormedPerturbationClass.sandwichL
        (b.toSchauderBasis.proj n) (b.toSchauderBasis.proj n) T)
      atTop (𝓝 T) := by
  let P := ContinuousLinearMap.schattenBanachPerturbationClass ℝ E q hq
  rw [Metric.tendsto_atTop]
  intro ε hε
  let A : TauCeti.SchattenEnd ℝ E q hq :=
    ⟨T.toCLM, (ContinuousLinearMap.mem_schattenBanachPerturbationClass_iff ℝ).1
      (ContinuousLinearMap.BanachPerturbationClass.mem_toPerturbationClass_of_carrier T)⟩
  obtain ⟨R₀, hR₀_fin, hR₀_lt⟩ :=
    TauCeti.SchattenSpace.exists_finiteRank_norm_sub_lt A (by positivity : 0 < ε / 3)
  let R : P.Carrier := ⟨R₀.toContinuousLinearMap, mem_schattenToSubmodule hq R₀.mem_finiteSubmodule⟩
  have hTR_lt : ‖T - R‖ < ε / 3 := by
    have heq : ‖T - R‖ = ‖A - R₀‖ := by
      rw [ContinuousLinearMap.schattenBanachPerturbationClass_norm,
        TauCeti.SchattenSpace.norm_def,
        ContinuousLinearMap.NormedPerturbationClass.Carrier.toCLM_sub,
        TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_sub]
    rwa [heq]
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1
    (tendsto_sandwich_schatten_finiteRank b hq R hR₀_fin) (ε / 3) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm]
  set S_n := P.toNormedPerturbationClass.sandwichL
    (b.toSchauderBasis.proj n) (b.toSchauderBasis.proj n)
  have hdecomp : S_n T - T = S_n (T - R) + (S_n R - R) + (R - T) := by
    rw [map_sub]
    abel
  rw [hdecomp]
  have h1 : ‖S_n (T - R)‖ ≤ ‖T - R‖ := norm_sandwich_schatten_le b hq n (T - R)
  have h2 : ‖S_n R - R‖ < ε / 3 := by
    rw [← dist_eq_norm]
    exact hN n hn
  have h3 : ‖R - T‖ = ‖T - R‖ := norm_sub_rev R T
  have htri : ‖S_n (T - R) + (S_n R - R) + (R - T)‖ ≤
      ‖S_n (T - R)‖ + ‖S_n R - R‖ + ‖R - T‖ := by
    calc ‖S_n (T - R) + (S_n R - R) + (R - T)‖
        ≤ ‖S_n (T - R) + (S_n R - R)‖ + ‖R - T‖ := norm_add_le _ _
      _ ≤ (‖S_n (T - R)‖ + ‖S_n R - R‖) + ‖R - T‖ := by
          gcongr
          exact norm_add_le (S_n (T - R)) (S_n R - R)
      _ = ‖S_n (T - R)‖ + ‖S_n R - R‖ + ‖R - T‖ := rfl
  linarith

end HilbertAndSchatten

/-! ### Section 4: Negative Benchmark on `ℓ¹(ℕ, ℝ)` -/

section L1Benchmark

/-- The real sequence space `ℓ¹(ℕ, ℝ)`. -/
abbrev RealL1 := lp (fun _ : ℕ ↦ ℝ) 1

/-- The standard unit vector basis `{e_n}_{n ∈ ℕ}` of `ℓ¹(ℕ, ℝ)` as a `SchauderBasis`. -/
def stdL1Basis : SchauderBasis ℝ RealL1 where
  basis i := lp.single (E := fun _ : ℕ ↦ ℝ) 1 i (1 : ℝ)
  coord i := lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 i
  ortho i j := by
    simp only [lp.evalCLM_apply, lp.coeFn_single, Pi.single_apply]
    split_ifs with h1 <;> simp_all
  expansion x := by
    have hsum : HasSum (fun i : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 1 i (x i)) x :=
      lp.hasSum_single (p := 1) ENNReal.one_ne_top x
    have hcongr : (fun i : ℕ ↦ (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 i) x •
        lp.single (E := fun _ : ℕ ↦ ℝ) 1 i (1 : ℝ)) =
        fun i : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 1 i (x i) := by
      funext i
      ext j
      simp only [lp.evalCLM_apply, lp.coeFn_smul, lp.coeFn_single, Pi.smul_apply, smul_eq_mul]
      by_cases hij : j = i
      · subst hij; simp
      · simp [Pi.single_eq_of_ne hij]
    rw [hcongr]
    exact hsum.mono_left SummationFilter.le_atTop

/-- The `i`-th basis vector of `stdL1Basis` is `lp.single 1 i 1`. -/
@[simp]
theorem stdL1Basis_apply (i : ℕ) :
    stdL1Basis i = lp.single (E := fun _ : ℕ ↦ ℝ) 1 i (1 : ℝ) := by
  rfl

/-- The `i`-th coordinate functional of `stdL1Basis` is coordinate evaluation at `i`. -/
@[simp]
theorem stdL1Basis_coord (i : ℕ) (x : RealL1) :
    stdL1Basis.coord i x = x i := by
  change lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 i x = x i
  exact lp.evalCLM_apply (𝕜 := ℝ) (E := fun _ : ℕ ↦ ℝ) (p := 1) i x

private def l1SumFunctional : StrongDual ℝ RealL1 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ∑' i : ℕ, x i
      map_add' := fun x y ↦ by
        have hx : Summable (fun i : ℕ ↦ x i) := (lp.hasSum_norm_one x).summable.of_norm
        have hy : Summable (fun i : ℕ ↦ y i) := (lp.hasSum_norm_one y).summable.of_norm
        simpa [lp.coeFn_add] using hx.tsum_add hy
      map_smul' := fun c x ↦ by
        simpa [lp.coeFn_smul, smul_eq_mul] using tsum_mul_left (a := c) (f := fun i : ℕ ↦ x i) }
    1
    (fun x ↦ by
      rw [one_mul]
      have hx_norm : HasSum (fun i : ℕ ↦ ‖x i‖) ‖x‖ := lp.hasSum_norm_one x
      calc ‖∑' i : ℕ, x i‖
          ≤ ∑' i : ℕ, ‖x i‖ := norm_tsum_le_tsum_norm hx_norm.summable
        _ = ‖x‖ := hx_norm.tsum_eq)

private lemma l1SumFunctional_apply (x : RealL1) :
    l1SumFunctional x = ∑' i : ℕ, x i :=
  rfl

/-- The standard unit vector Schauder basis of `ℓ¹(ℕ, ℝ)` is not shrinking. -/
theorem not_isShrinking_stdL1Basis : ¬ IsShrinking stdL1Basis := by
  intro hshrink
  have hge : ∀ n : ℕ, 1 ≤ tailDualNorm stdL1Basis l1SumFunctional n := by
    intro n
    have hmem : stdL1Basis n ∈ basisTailSubspace stdL1Basis n := by
      rw [basisTailSubspace_def]
      exact Submodule.le_topologicalClosure _
        (Submodule.subset_span ⟨n, Set.mem_Ici.mpr le_rfl, rfl⟩)
    let y : basisTailSubspace stdL1Basis n := ⟨stdL1Basis n, hmem⟩
    have hy_norm : ‖y‖ = 1 := by
      change ‖stdL1Basis n‖ = 1
      rw [stdL1Basis_apply, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 1), norm_one]
    have hfy : (l1SumFunctional.comp (basisTailSubspace stdL1Basis n).subtypeL) y = 1 := by
      change l1SumFunctional (stdL1Basis n) = 1
      rw [l1SumFunctional_apply, stdL1Basis_apply]
      have hfn : (fun i : ℕ ↦ (lp.single (E := fun _ : ℕ ↦ ℝ) 1 n (1 : ℝ)) i) =
          Pi.single n (1 : ℝ) := by
        funext i
        rw [lp.coeFn_single]
      rw [hfn, tsum_pi_single]
    have hbound := ContinuousLinearMap.le_opNorm
      (l1SumFunctional.comp (basisTailSubspace stdL1Basis n).subtypeL) y
    rw [hfy, norm_one, hy_norm, mul_one] at hbound
    exact hbound
  have hlim : Tendsto (fun n ↦ tailDualNorm stdL1Basis l1SumFunctional n) atTop (𝓝 0) :=
    hshrink l1SumFunctional
  have hle0 : (1 : ℝ) ≤ 0 := ge_of_tendsto hlim (Filter.Eventually.of_forall hge)
  norm_num at hle0

end L1Benchmark

end Papers.arxiv_2608_15823

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Elhachemy, "On a class of
   Reflected Mean-Field Stochastic Differential Equations with jumps", arXiv:2606.18433v1,
   https://arxiv.org/abs/2606.18433v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_18433.PoissonDyadicApprox

import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Function.Floor
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Linear-Coefficient Ball Non-Existence Example for Section 5 `\eqref{008}` (`arXiv:2606.18433`)

Shows that on the convex unit ball `Metric.ball 0 1 ⊂ ℝ²` with `ζ = (4 / 5) e₁`,
`μ(r, x', x) = 3 x`, `σ = 0`, `γ(r, x', x, e) = 3 x`, and `λ = δ_{e₀}`, no continuous-`A`
reflected SDE solution `(X, A)` exists on `[0, 1]`.

## Main declarations

* `Papers.«arxiv-2606.18433».no_cont_A_ball1_lin_3`: non-existence of a continuous-`A` solution on
  `Metric.ball 0 1` for linear drift and jump coefficient `3 x` starting at `(4 / 5) e₁`.

## Source correspondence

* `MF_SDEJ_280626.tex`: Section 5, `\eqref{008}` continuous-`A`
  existence claim (lines 387–396).
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Set
open TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2606_18433

section LinearJumpBall

private lemma zero_count_const_path
    {X Xgood : ℝ≥0 → CanonicalOmega 2 1 → EuclideanSpace ℝ (Fin 2)}
    {A : ℝ≥0 → CanonicalOmega 2 1 → ℝ}
    {I_W I_N : ℝ≥0 → CanonicalOmega 2 1 → EuclideanSpace ℝ (Fin 2)}
    {M₁ : ℝ} (hM₁_pos : 0 < M₁)
    (hM₁_bound : ∀ x : EuclideanSpace ℝ (Fin 2), ‖gradient (ballDefiningFn 2 1) x‖ ≤ M₁)
    (φ_seq : {p : ℕ × ℕ // 0 < dyadicQ p ∧ dyadicQ p ≤ 1} → Fin 2 → ℕ → ℕ)
    (hφ_mono : ∀ p i, StrictMono (φ_seq p i))
    {ω : CanonicalOmega 2 1}
    (hXgood_eq : ∀ s, Xgood s ω = X s ω)
    (hX_cad : IsCadlag (fun s ↦ X s ω))
    (hX_ball : ∀ s ∈ Set.Icc (0 : ℝ≥0) 1, X s ω ∈ closure (Metric.ball 0 1))
    (hXgood_leftLim : ∀ r ∈ Set.Icc (0 : ℝ≥0) 1, ‖leftLimProcess Xgood r ω‖ ≤ 1)
    (hA0 : A 0 ω = 0) (hA_mono : MonotoneOn (fun s ↦ A s ω) (Set.Icc 0 1))
    (hA_cad : IsCadlag (fun s ↦ A s ω)) (hA_c : ContinuousOn (fun s ↦ A s ω) (Set.Icc 0 1))
    (hIW : ∀ s : ℝ≥0, I_W s ω = 0)
    (hIN0 : I_N 0 ω = 0) (hIN_cad : IsCadlag (fun s ↦ I_N s ω))
    (hφ : ∀ (p : {p : ℕ × ℕ // 0 < dyadicQ p ∧ dyadicQ p ≤ 1}) (i : Fin 2),
      let u := dyadicQ p.1
      Tendsto (fun m ↦
        let pts : ℕ → ℝ≥0 := fun j ↦ ((j : ℝ≥0) / (2 : ℝ≥0) ^ (φ_seq p i m)) * u
        let terms : List (SimplePoissonTerm 1 (CanonicalOmega 2 1)) :=
          (List.range (2 ^ (φ_seq p i m))).map fun j ↦
            ⟨pts j, pts (j + 1), Set.univ,
              fun ω' ↦ (3 : ℝ) * (leftLimProcess Xgood (pts j) ω').ofLp i⟩
        simplePoissonGain (canonicalPoisson 2 1) diracLevyMeasure terms u ω)
        atTop (𝓝 ((I_N u ω).ofLp i)))
    (hRefl : ∀ s ∈ Set.Icc (0 : ℝ≥0) 1,
      A s ω = ∫ r in Set.Ioc (0 : ℝ) (s : ℝ),
        (frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)).indicator
          (fun _ ↦ (1 : ℝ)) (X r.toNNReal ω)
        ∂(stieltjesOfSegment (fun u ↦ A u ω) 0 1).measure)
    (hSDE : ∀ s ∈ Set.Icc (0 : ℝ≥0) 1,
      IntegrableOn (fun r : ℝ ↦ (3 : ℝ) • X r.toNNReal ω) (Set.Ioc (0 : ℝ) (s : ℝ)) volume ∧
      IntegrableOn (fun r : ℝ ↦ gradient (ballDefiningFn 2 1) (X r.toNNReal ω))
        (Set.Ioc (0 : ℝ) (s : ℝ)) (stieltjesOfSegment (fun u ↦ A u ω) 0 1).measure ∧
      X s ω = (4 / 5 : ℝ) • unitVecE1 +
        (∫ r in Set.Ioc (0 : ℝ) (s : ℝ), (3 : ℝ) • X r.toNNReal ω) +
        (I_W s ω - I_W 0 ω) + (I_N s ω - I_N 0 ω) +
        ∫ r in Set.Ioc (0 : ℝ) (s : ℝ), gradient (ballDefiningFn 2 1) (X r.toNNReal ω)
          ∂(stieltjesOfSegment (fun u ↦ A u ω) 0 1).measure)
    {p₀ : {p : ℕ × ℕ // 0 < dyadicQ p ∧ dyadicQ p ≤ 1}}
    (hN0 : canonicalPoisson 2 1 ω (Set.Ioc 0 (dyadicQ p₀.1) ×ˢ Set.univ) = 0) :
    I_N (dyadicQ p₀.1) ω =
      - ∫ r in Set.Ioc (0 : ℝ) ((dyadicQ p₀.1 : ℝ)), (3 : ℝ) • X r.toNNReal ω ∧
    ∀ s ∈ Set.Icc (0 : ℝ≥0) (dyadicQ p₀.1), X s ω = (4 / 5 : ℝ) • unitVecE1 := by
  let N := canonicalPoisson 2 1
  let G := Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1
  let φ := ballDefiningFn 2 1
  let v := dyadicQ p₀.1
  have hv_pos : 0 < v := p₀.2.1
  have hv_le1 : v ≤ 1 := p₀.2.2
  have hXgood_cad : IsCadlag (fun s ↦ Xgood s ω) := by simpa [hXgood_eq] using hX_cad
  have hIN_dyad : ∀ (p : {p : ℕ × ℕ // 0 < dyadicQ p ∧ dyadicQ p ≤ 1}),
      dyadicQ p.1 ≤ v →
      I_N (dyadicQ p.1) ω =
        - ∫ r in Set.Ioc (0 : ℝ) (dyadicQ p.1 : ℝ), (3 : ℝ) • X r.toNNReal ω := by
    intro p hpv
    let u := dyadicQ p.1
    have hu_pos : 0 < u := p.2.1
    have hu_le1 : u ≤ 1 := p.2.2
    have hcoord : ∀ i : Fin 2,
        (I_N u ω).ofLp i =
          (- ∫ r in Set.Ioc (0 : ℝ) (u : ℝ), (3 : ℝ) • X r.toNNReal ω).ofLp i := by
      intro i
      let pts : ℕ → ℕ → ℝ≥0 := fun m j ↦ ((j : ℝ≥0) / (2 : ℝ≥0) ^ m) * u
      have hgain_eq : ∀ m,
          simplePoissonGain N diracLevyMeasure
            ((List.range (2 ^ (φ_seq p i m))).map fun j ↦
              ⟨pts (φ_seq p i m) j, pts (φ_seq p i m) (j + 1), Set.univ,
                fun ω' ↦ (3 : ℝ) * (leftLimProcess Xgood (pts (φ_seq p i m) j) ω').ofLp i⟩)
            u ω =
          - ∑ j ∈ Finset.range (2 ^ (φ_seq p i m)),
              ((3 : ℝ) * (leftLimProcess Xgood (pts (φ_seq p i m) j) ω).ofLp i) *
                ((pts (φ_seq p i m) (j + 1) : ℝ) - (pts (φ_seq p i m) j : ℝ)) := fun m ↦ by
        simp only [simplePoissonGain_def, List.map_map, Function.comp_def]
        rw [list_sum_map_range' (2 ^ (φ_seq p i m)) _]
        have hterm_eq : ∀ j ∈ Finset.range (2 ^ (φ_seq p i m)),
            (3 : ℝ) * (leftLimProcess Xgood (pts (φ_seq p i m) j) ω).ofLp i *
              ((N ω (Set.Ioc (min (pts (φ_seq p i m) j) u)
                  (min (pts (φ_seq p i m) (j + 1)) u) ×ˢ Set.univ)).toReal -
                (((min (pts (φ_seq p i m) (j + 1)) u : ℝ≥0) : ℝ) -
                  ((min (pts (φ_seq p i m) j) u : ℝ≥0) : ℝ)) *
                  (diracLevyMeasure Set.univ).toReal) =
            - (((3 : ℝ) * (leftLimProcess Xgood (pts (φ_seq p i m) j) ω).ofLp i) *
              ((pts (φ_seq p i m) (j + 1) : ℝ) - (pts (φ_seq p i m) j : ℝ))) := by
          intro j hj
          have hj_lt : j < 2 ^ (φ_seq p i m) := Finset.mem_range.mp hj
          have hpts_le : pts (φ_seq p i m) (j + 1) ≤ u := by
            have h1 : pts (φ_seq p i m) (j + 1) ≤ 1 * u := by
              dsimp only [pts]
              gcongr
              exact (div_le_one (by positivity)).mpr (by exact_mod_cast hj_lt)
            simpa [one_mul] using h1
          have hmin1 : min (pts (φ_seq p i m) j) u = pts (φ_seq p i m) j :=
            min_eq_left (((dyadic_pts_partition hu_pos (φ_seq p i m)).2.2.1 j).trans hpts_le)
          have hmin2 : min (pts (φ_seq p i m) (j + 1)) u = pts (φ_seq p i m) (j + 1) :=
            min_eq_left hpts_le
          have hN_zero : N ω (Set.Ioc (pts (φ_seq p i m) j) (pts (φ_seq p i m) (j + 1)) ×ˢ
              Set.univ) = 0 :=
            le_antisymm (hN0 ▸ measure_mono (Set.prod_mono
              (Set.Ioc_subset_Ioc (zero_le : (0 : ℝ≥0) ≤ _) (hpts_le.trans hpv)) Subset.rfl))
              zero_le
          rw [hmin1, hmin2, hN_zero, ENNReal.toReal_zero, diracLevyMeasure_univ_toReal, mul_one,
            zero_sub]
          ring
        rw [Finset.sum_congr rfl hterm_eq, Finset.sum_neg_distrib]
      have hriem := (tendsto_dyadic_riemann_leftLim hXgood_cad hXgood_leftLim hu_pos hu_le1 i).comp
        (hφ_mono p i).tendsto_atTop
      have hriem_neg : Tendsto (fun m ↦
          simplePoissonGain N diracLevyMeasure
            ((List.range (2 ^ (φ_seq p i m))).map fun j ↦
              ⟨pts (φ_seq p i m) j, pts (φ_seq p i m) (j + 1), Set.univ,
                fun ω' ↦ (3 : ℝ) * (leftLimProcess Xgood (pts (φ_seq p i m) j) ω').ofLp i⟩)
            u ω) atTop
          (𝓝 (- ∫ r in Set.Ioc (0 : ℝ) (u : ℝ), (3 : ℝ) * (Xgood r.toNNReal ω).ofLp i)) := by
        simpa only [Function.comp_def, hgain_eq] using hriem.neg
      have heq_coord : - (∫ r in Set.Ioc (0 : ℝ) (u : ℝ),
            (3 : ℝ) * (Xgood r.toNNReal ω).ofLp i) =
          (- ∫ r in Set.Ioc (0 : ℝ) (u : ℝ), (3 : ℝ) • X r.toNNReal ω).ofLp i := by
        have hint_u : IntegrableOn (fun r : ℝ ↦ (3 : ℝ) • X r.toNNReal ω)
            (Set.Ioc (0 : ℝ) (u : ℝ)) volume :=
          (hSDE 1 ⟨bot_le, le_rfl⟩).1.mono_set
            (Set.Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr hu_le1))
        have hproj := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) i).integral_comp_comm hint_u
        simp only [PiLp.proj_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, hXgood_eq]
          at hproj ⊢
        rw [hproj]
      rw [← heq_coord]
      exact tendsto_nhds_unique (hφ p i) hriem_neg
    ext i
    exact hcoord i
  have hIN_all : ∀ s ∈ Set.Icc (0 : ℝ≥0) v,
      I_N s ω = - ∫ r in Set.Ioc (0 : ℝ) (s : ℝ), (3 : ℝ) • X r.toNNReal ω := by
    intro s hs
    rcases eq_or_lt_of_le hs.2 with rfl | hsv
    · exact hIN_dyad p₀ le_rfl
    · have hpick : ∀ k : ℕ, ∃ p : {p : ℕ × ℕ // 0 < dyadicQ p ∧ dyadicQ p ≤ 1},
          s < dyadicQ p.1 ∧ dyadicQ p.1 ≤ v ∧
            (dyadicQ p.1 : ℝ) < (s : ℝ) + 1 / ((k : ℝ) + 1) := by
        intro k
        let y : ℝ := min (v : ℝ) ((s : ℝ) + 1 / ((k : ℝ) + 1))
        have hsy : (s : ℝ) < y := lt_min (NNReal.coe_lt_coe.mpr hsv)
          (lt_add_of_pos_right (s : ℝ) (by positivity))
        obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hsy) (by norm_num : (1 / 2 : ℝ) < 1)
        let j : ℕ := Nat.floor ((s : ℝ) * (2 : ℝ) ^ m) + 1
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
        have hs_lt : (s : ℝ) < (j : ℝ) / (2 : ℝ) ^ m := by
          rw [lt_div_iff₀ h2pos]
          dsimp only [j]
          push_cast
          exact Nat.lt_floor_add_one _
        have hj_lt_y : (j : ℝ) / (2 : ℝ) ^ m < y := by
          have hfl : (Nat.floor ((s : ℝ) * (2 : ℝ) ^ m) : ℝ) ≤ (s : ℝ) * (2 : ℝ) ^ m :=
            Nat.floor_le (by positivity)
          have hdiv : ((j : ℝ) / (2 : ℝ) ^ m) ≤ (s : ℝ) + (1 / 2 : ℝ) ^ m := by
            dsimp only [j]; push_cast
            rw [add_div, one_div, ← inv_pow, ← one_div]
            have : (Nat.floor ((s : ℝ) * (2 : ℝ) ^ m) : ℝ) / (2 : ℝ) ^ m ≤ (s : ℝ) :=
              (div_le_iff₀ h2pos).mpr hfl
            linarith
          linarith
        have hq_pos : 0 < dyadicQ (m, j) := NNReal.coe_lt_coe.mp <| by
          have : (dyadicQ (m, j) : ℝ) = (j : ℝ) / (2 : ℝ) ^ m := by simp [dyadicQ_def]
          rw [this]; exact (NNReal.coe_nonneg s).trans_lt hs_lt
        have hq_le_v : dyadicQ (m, j) ≤ v := NNReal.coe_le_coe.mp <| by
          have : (dyadicQ (m, j) : ℝ) = (j : ℝ) / (2 : ℝ) ^ m := by simp [dyadicQ_def]
          rw [this]; exact hj_lt_y.le.trans (min_le_left _ _)
        refine ⟨⟨(m, j), hq_pos, hq_le_v.trans hv_le1⟩, ?_, hq_le_v, ?_⟩
        · rw [← NNReal.coe_lt_coe]; simpa [dyadicQ_def] using hs_lt
        · simpa [dyadicQ_def] using hj_lt_y.trans_le (min_le_right _ _)
      choose r hr_gt hr_v hr_ub using hpick
      have hr_tend : Tendsto (fun k ↦ dyadicQ (r k).1) atTop (𝓝[>] s) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hr_gt⟩
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
        refine ⟨K, fun k hk ↦ ?_⟩
        rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hr_gt k).le))]
        have hk' : 1 / ((k : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hk)
        linarith [hr_ub k]
      have hlhs : Tendsto (fun k ↦ I_N (dyadicQ (r k).1) ω) atTop (𝓝 (I_N s ω)) :=
        (hIN_cad.isRightContinuous s).tendsto.comp hr_tend
      have hrhs_eq : ∀ k, I_N (dyadicQ (r k).1) ω =
          - ∫ z in Set.Ioc (0 : ℝ) (dyadicQ (r k).1 : ℝ), (3 : ℝ) • X z.toNNReal ω := fun k ↦
        hIN_dyad (r k) (hr_v k)
      have hrhs : Tendsto (fun k ↦
          - ∫ z in Set.Ioc (0 : ℝ) (dyadicQ (r k).1 : ℝ), (3 : ℝ) • X z.toNNReal ω) atTop
          (𝓝 (- ∫ z in Set.Ioc (0 : ℝ) (s : ℝ), (3 : ℝ) • X z.toNNReal ω)) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨K, hK⟩ := exists_nat_one_div_lt (div_pos hε (by norm_num : (0 : ℝ) < 3))
        refine ⟨K, fun k hk ↦ ?_⟩
        have hs_le_rk : (s : ℝ) ≤ (dyadicQ (r k).1 : ℝ) := NNReal.coe_le_coe.mpr (hr_gt k).le
        have hint_rk : IntegrableOn (fun z : ℝ ↦ (3 : ℝ) • X z.toNNReal ω)
            (Set.Ioc (0 : ℝ) (dyadicQ (r k).1 : ℝ)) volume :=
          (hSDE 1 ⟨bot_le, le_rfl⟩).1.mono_set
            (Set.Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr ((hr_v k).trans hv_le1)))
        have hint_s : IntegrableOn (fun z : ℝ ↦ (3 : ℝ) • X z.toNNReal ω)
            (Set.Ioc (0 : ℝ) (s : ℝ)) volume :=
          hint_rk.mono_set (Set.Ioc_subset_Ioc_right hs_le_rk)
        have hint_sr : IntegrableOn (fun z : ℝ ↦ (3 : ℝ) • X z.toNNReal ω)
            (Set.Ioc (s : ℝ) (dyadicQ (r k).1 : ℝ)) volume :=
          hint_rk.mono_set (Set.Ioc_subset_Ioc_left (NNReal.coe_nonneg s))
        have hsplit : ∫ z in Set.Ioc (0 : ℝ) (dyadicQ (r k).1 : ℝ), (3 : ℝ) • X z.toNNReal ω =
            (∫ z in Set.Ioc (0 : ℝ) (s : ℝ), (3 : ℝ) • X z.toNNReal ω) +
              ∫ z in Set.Ioc (s : ℝ) (dyadicQ (r k).1 : ℝ), (3 : ℝ) • X z.toNNReal ω := by
          have hu_eq : Set.Ioc (0 : ℝ) (dyadicQ (r k).1 : ℝ) =
              Set.Ioc (0 : ℝ) (s : ℝ) ∪ Set.Ioc (s : ℝ) (dyadicQ (r k).1 : ℝ) :=
            (Set.Ioc_union_Ioc_eq_Ioc (NNReal.coe_nonneg s) hs_le_rk).symm
          have hdisj : Disjoint (Set.Ioc (0 : ℝ) (s : ℝ))
              (Set.Ioc (s : ℝ) (dyadicQ (r k).1 : ℝ)) :=
            Set.disjoint_left.mpr fun z h1 h2 ↦ absurd (h1.2.trans_lt h2.1) (lt_irrefl z)
          rw [hu_eq, setIntegral_union hdisj measurableSet_Ioc hint_s hint_sr]
        have hdiff_eq : dist (- ∫ z in Set.Ioc (0 : ℝ) (dyadicQ (r k).1 : ℝ),
              (3 : ℝ) • X z.toNNReal ω)
            (- ∫ z in Set.Ioc (0 : ℝ) (s : ℝ), (3 : ℝ) • X z.toNNReal ω) =
            ‖∫ z in Set.Ioc (s : ℝ) (dyadicQ (r k).1 : ℝ), (3 : ℝ) • X z.toNNReal ω‖ := by
          rw [dist_eq_norm, neg_sub_neg, hsplit, sub_add_cancel_left, norm_neg]
        have hnorm_le : ‖∫ z in Set.Ioc (s : ℝ) (dyadicQ (r k).1 : ℝ),
            (3 : ℝ) • X z.toNNReal ω‖ ≤ 3 * ((dyadicQ (r k).1 : ℝ) - (s : ℝ)) := by
          have : IsFiniteMeasure (volume.restrict (Set.Ioc (s : ℝ) (dyadicQ (r k).1 : ℝ))) :=
            ⟨by simp⟩
          calc ‖∫ z in Set.Ioc (s : ℝ) (dyadicQ (r k).1 : ℝ), (3 : ℝ) • X z.toNNReal ω‖
              ≤ ∫ z in Set.Ioc (s : ℝ) (dyadicQ (r k).1 : ℝ),
                  ‖(3 : ℝ) • X z.toNNReal ω‖ := norm_integral_le_integral_norm _
            _ ≤ ∫ _ in Set.Ioc (s : ℝ) (dyadicQ (r k).1 : ℝ), (3 : ℝ) := by
                refine setIntegral_mono_on hint_sr.norm (integrableOn_const (by simp))
                  measurableSet_Ioc fun z hz ↦ ?_
                have hz_mem : z.toNNReal ∈ Set.Icc (0 : ℝ≥0) 1 :=
                  ⟨bot_le, Real.toNNReal_le_iff_le_coe.mpr
                    (hz.2.trans (NNReal.coe_le_coe.mpr ((hr_v k).trans hv_le1)))⟩
                have hz_ball := hX_ball z.toNNReal hz_mem
                rw [closure_ball 0 one_ne_zero, mem_closedBall_zero_iff] at hz_ball
                rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
                linarith
            _ = 3 * ((dyadicQ (r k).1 : ℝ) - (s : ℝ)) := by
                rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
                  ENNReal.toReal_ofReal (sub_nonneg.mpr hs_le_rk), mul_comm]
        have hk' : 1 / ((k : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hk)
        have hstep_lt : (dyadicQ (r k).1 : ℝ) - (s : ℝ) < ε / 3 := by linarith [hr_ub k]
        rw [hdiff_eq]
        linarith
      exact tendsto_nhds_unique (hlhs.congr fun k ↦ hrhs_eq k) hrhs
  have hX_refl_only : ∀ s ∈ Set.Icc (0 : ℝ≥0) v,
      X s ω = (4 / 5 : ℝ) • unitVecE1 +
        ∫ r in Set.Ioc (0 : ℝ) (s : ℝ), gradient φ (X r.toNNReal ω)
          ∂(stieltjesOfSegment (fun u ↦ A u ω) 0 1).measure := fun s hs ↦ by
    have hSDE_s := hSDE s ⟨hs.1, hs.2.trans hv_le1⟩
    rw [hSDE_s.2.2, hIW s, hIW 0, hIN0, hIN_all s hs]
    abel
  have hA_rc : ∀ s ∈ Set.Ico (0 : ℝ≥0) 1, ContinuousWithinAt (fun u ↦ A u ω) (Set.Ici s) s :=
    fun s _ ↦ continuousWithinAt_Ioi_iff_Ici.mp (hA_cad.1 s)
  have hX_cont : ContinuousOn (fun s ↦ X s ω) (Set.Icc 0 v) := by
    rw [Metric.continuousOn_iff]
    intro s hs ε hε
    have hs_01 : s ∈ Set.Icc (0 : ℝ≥0) 1 := ⟨hs.1, hs.2.trans hv_le1⟩
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp hA_c s hs_01 (ε / (2 * M₁)) (by positivity)
    refine ⟨δ, hδ_pos, fun y hy hdist ↦ ?_⟩
    have hy_01 : y ∈ Set.Icc (0 : ℝ≥0) 1 := ⟨hy.1, hy.2.trans hv_le1⟩
    have hAy_diff : |A y ω - A s ω| < ε / (2 * M₁) := by
      simpa [Real.dist_eq] using hδ y hy_01 hdist
    let μA := (stieltjesOfSegment (fun u ↦ A u ω) 0 1).measure
    rcases le_total y s with hys | hsy
    · have hint_s := (hSDE s hs_01).2.1
      have hint_y := hint_s.mono_set (Set.Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr hys))
      have hint_ys := hint_s.mono_set (Set.Ioc_subset_Ioc_left (NNReal.coe_nonneg y))
      have hsplit : ∫ r in Set.Ioc (0 : ℝ) (s : ℝ), gradient φ (X r.toNNReal ω) ∂μA =
          (∫ r in Set.Ioc (0 : ℝ) (y : ℝ), gradient φ (X r.toNNReal ω) ∂μA) +
            ∫ r in Set.Ioc (y : ℝ) (s : ℝ), gradient φ (X r.toNNReal ω) ∂μA := by
        have hu_eq : Set.Ioc (0 : ℝ) (s : ℝ) =
            Set.Ioc (0 : ℝ) (y : ℝ) ∪ Set.Ioc (y : ℝ) (s : ℝ) :=
          (Set.Ioc_union_Ioc_eq_Ioc (NNReal.coe_nonneg y) (NNReal.coe_le_coe.mpr hys)).symm
        have hdisj : Disjoint (Set.Ioc (0 : ℝ) (y : ℝ)) (Set.Ioc (y : ℝ) (s : ℝ)) :=
          Set.disjoint_left.mpr fun z h1 h2 ↦ absurd (h1.2.trans_lt h2.1) (lt_irrefl z)
        rw [hu_eq, setIntegral_union hdisj measurableSet_Ioc hint_y hint_ys]
      have hsub_eq : X s ω - X y ω =
          ∫ r in Set.Ioc (y : ℝ) (s : ℝ), gradient φ (X r.toNNReal ω) ∂μA := by
        rw [hX_refl_only s hs, hX_refl_only y hy, hsplit]; abel
      have hle := stieltjes_norm_integral_le' (X := fun u ↦ X u ω) hM₁_bound (le_of_lt one_pos)
        hA0 hA_mono hA_rc bot_le hys hs_01.2 hint_s
      rw [dist_comm, dist_eq_norm, hsub_eq]
      have hA_diff' : A s ω - A y ω ≤ |A y ω - A s ω| := by rw [abs_sub_comm]; exact le_abs_self _
      have hmul : M₁ * (A s ω - A y ω) < M₁ * (ε / (2 * M₁)) :=
        mul_lt_mul_of_pos_left (hA_diff'.trans_lt hAy_diff) hM₁_pos
      have hdiv : M₁ * (ε / (2 * M₁)) = ε / 2 := by field_simp [hM₁_pos.ne']
      linarith
    · have hint_y := (hSDE y hy_01).2.1
      have hint_s := hint_y.mono_set (Set.Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr hsy))
      have hint_sy := hint_y.mono_set (Set.Ioc_subset_Ioc_left (NNReal.coe_nonneg s))
      have hsplit : ∫ r in Set.Ioc (0 : ℝ) (y : ℝ), gradient φ (X r.toNNReal ω) ∂μA =
          (∫ r in Set.Ioc (0 : ℝ) (s : ℝ), gradient φ (X r.toNNReal ω) ∂μA) +
            ∫ r in Set.Ioc (s : ℝ) (y : ℝ), gradient φ (X r.toNNReal ω) ∂μA := by
        have hu_eq : Set.Ioc (0 : ℝ) (y : ℝ) =
            Set.Ioc (0 : ℝ) (s : ℝ) ∪ Set.Ioc (s : ℝ) (y : ℝ) :=
          (Set.Ioc_union_Ioc_eq_Ioc (NNReal.coe_nonneg s) (NNReal.coe_le_coe.mpr hsy)).symm
        have hdisj : Disjoint (Set.Ioc (0 : ℝ) (s : ℝ)) (Set.Ioc (s : ℝ) (y : ℝ)) :=
          Set.disjoint_left.mpr fun z h1 h2 ↦ absurd (h1.2.trans_lt h2.1) (lt_irrefl z)
        rw [hu_eq, setIntegral_union hdisj measurableSet_Ioc hint_s hint_sy]
      have hsub_eq : X y ω - X s ω =
          ∫ r in Set.Ioc (s : ℝ) (y : ℝ), gradient φ (X r.toNNReal ω) ∂μA := by
        rw [hX_refl_only y hy, hX_refl_only s hs, hsplit]; abel
      have hle := stieltjes_norm_integral_le' (X := fun u ↦ X u ω) hM₁_bound (le_of_lt one_pos)
        hA0 hA_mono hA_rc bot_le hsy hy_01.2 hint_y
      rw [dist_eq_norm, hsub_eq]
      have hA_diff' : A y ω - A s ω ≤ |A y ω - A s ω| := le_abs_self _
      have hmul : M₁ * (A y ω - A s ω) < M₁ * (ε / (2 * M₁)) :=
        mul_lt_mul_of_pos_left (hA_diff'.trans_lt hAy_diff) hM₁_pos
      have hdiv : M₁ * (ε / (2 * M₁)) = ε / 2 := by field_simp [hM₁_pos.ne']
      linarith
  let S : Set ℝ≥0 := Set.Icc 0 v ∩ {s : ℝ≥0 | ‖X s ω‖ = 1}
  have hS_empty : S = ∅ := by
    by_contra hSne
    obtain ⟨s₀, hs₀⟩ := Set.nonempty_iff_ne_empty.mpr hSne
    have hS_closed : IsClosed S :=
      (continuous_norm.comp_continuousOn hX_cont).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_singleton
    let τ : ℝ≥0 := sInf S
    have hτ_mem : τ ∈ S := hS_closed.csInf_mem ⟨s₀, hs₀⟩ ⟨0, fun _ _ ↦ bot_le⟩
    have hτ_pos : 0 < τ := by
      by_contra hτ0
      have hτ_eq : τ = 0 := le_antisymm (not_lt.mp hτ0) bot_le
      have hX0 : X 0 ω = (4 / 5 : ℝ) • unitVecE1 := by
        simpa using hX_refl_only 0 ⟨le_rfl, bot_le⟩
      have hnorm0 : ‖X 0 ω‖ = 4 / 5 := by
        rw [hX0, norm_smul, Real.norm_of_nonneg (by norm_num), norm_unitVecE1, mul_one]
      have h1 := hτ_mem.2
      change ‖X τ ω‖ = 1 at h1
      rw [hτ_eq, hnorm0] at h1
      norm_num at h1
    have hA_zero_lt : ∀ s ∈ Set.Ico (0 : ℝ≥0) τ, A s ω = 0 := fun s hs ↦ by
      rw [hRefl s ⟨hs.1, hs.2.le.trans (hτ_mem.1.2.trans hv_le1)⟩]
      refine setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ ?_
      have hr_nn_mem : r.toNNReal ∈ Set.Icc (0 : ℝ≥0) v :=
        ⟨bot_le, Real.toNNReal_le_iff_le_coe.mpr
          (hr.2.trans (NNReal.coe_le_coe.mpr (hs.2.le.trans hτ_mem.1.2)))⟩
      have hr_lt_τ : r.toNNReal < τ :=
        NNReal.coe_lt_coe.mp (by
          rw [Real.coe_toNNReal r hr.1.le]
          exact hr.2.trans_lt (NNReal.coe_lt_coe.mpr hs.2))
      have hnot_fr : X r.toNNReal ω ∉ frontier G := fun hfr ↦ by
        rw [frontier_ball 0 one_ne_zero, mem_sphere_zero_iff_norm] at hfr
        exact absurd (csInf_le ⟨0, fun _ _ ↦ bot_le⟩ (⟨hr_nn_mem, hfr⟩ : r.toNNReal ∈ S))
          (not_le_of_gt hr_lt_τ)
      exact Set.indicator_of_notMem hnot_fr _
    have hAτ : A τ ω = 0 := by
      let u : ℕ → ℝ≥0 := fun k ↦ τ - min τ (1 / ((k : ℝ≥0) + 1))
      have hu_mem_Ico : ∀ k, u k ∈ Set.Ico (0 : ℝ≥0) τ := fun k ↦ by
        refine ⟨bot_le, tsub_lt_self hτ_pos (lt_min hτ_pos (by positivity))⟩
      have hu_mem_Icc : ∀ k, u k ∈ Set.Icc (0 : ℝ≥0) 1 := fun k ↦
        ⟨bot_le, (hu_mem_Ico k).2.le.trans (hτ_mem.1.2.trans hv_le1)⟩
      have hu_tend : Tendsto u atTop (𝓝[Set.Icc (0 : ℝ≥0) 1] τ) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hu_mem_Icc⟩
        have htend0 : Tendsto (fun k : ℕ ↦ min τ (1 / ((k : ℝ≥0) + 1))) atTop (𝓝 0) := by
          have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ≥0) / ((k : ℝ≥0) + 1)) atTop (𝓝 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          simpa using tendsto_const_nhds.min h1
        simpa [u] using (tendsto_const_nhds (x := τ)).sub htend0
      have hAu : Tendsto (fun k ↦ A (u k) ω) atTop (𝓝 (A τ ω)) :=
        (hA_c τ ⟨bot_le, hτ_mem.1.2.trans hv_le1⟩).tendsto.comp hu_tend
      have hfun : (fun k : ℕ ↦ A (u k) ω) = fun _ ↦ (0 : ℝ) :=
        funext fun k ↦ hA_zero_lt (u k) (hu_mem_Ico k)
      rw [hfun] at hAu
      exact tendsto_nhds_unique hAu tendsto_const_nhds
    have hμA_τ : (stieltjesOfSegment (fun u ↦ A u ω) 0 1).measure
        (Set.Ioc (0 : ℝ) (τ : ℝ)) = 0 := by
      rw [← NNReal.coe_zero, stieltjesOfSegment_measure_Ioc zero_le_one hA0 hA_mono hA_rc bot_le
        (hτ_mem.1.2.trans hv_le1), hAτ, ENNReal.ofReal_zero]
    have hXτ : X τ ω = (4 / 5 : ℝ) • unitVecE1 := by
      have heq := hX_refl_only τ hτ_mem.1
      rw [setIntegral_measure_zero _ hμA_τ, add_zero] at heq
      exact heq
    have hnormτ : ‖X τ ω‖ = 4 / 5 := by
      rw [hXτ, norm_smul, Real.norm_of_nonneg (by norm_num), norm_unitVecE1, mul_one]
    have h1 := hτ_mem.2
    change ‖X τ ω‖ = 1 at h1
    rw [hnormτ] at h1
    norm_num at h1
  have hAv : A v ω = 0 := by
    rw [hRefl v ⟨bot_le, hv_le1⟩]
    refine setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ ?_
    have hr_mem : r.toNNReal ∈ Set.Icc (0 : ℝ≥0) v :=
      ⟨bot_le, Real.toNNReal_le_iff_le_coe.mpr hr.2⟩
    have hnot_fr : X r.toNNReal ω ∉ frontier G := fun hfr ↦ by
      rw [frontier_ball 0 one_ne_zero, mem_sphere_zero_iff_norm] at hfr
      have hmem : r.toNNReal ∈ S := ⟨hr_mem, hfr⟩
      rw [hS_empty] at hmem
      exact hmem
    exact Set.indicator_of_notMem hnot_fr _
  refine ⟨hIN_dyad p₀ le_rfl, fun s hs ↦ ?_⟩
  have hAs : A s ω = 0 := le_antisymm
    ((hA_mono ⟨hs.1, hs.2.trans hv_le1⟩ ⟨bot_le, hv_le1⟩ hs.2).trans_eq hAv)
    (hA0 ▸ hA_mono ⟨le_rfl, zero_le_one⟩ ⟨hs.1, hs.2.trans hv_le1⟩ hs.1)
  have hμA_s : (stieltjesOfSegment (fun u ↦ A u ω) 0 1).measure
      (Set.Ioc (0 : ℝ) (s : ℝ)) = 0 := by
    rw [← NNReal.coe_zero, stieltjesOfSegment_measure_Ioc zero_le_one hA0 hA_mono hA_rc bot_le
      (hs.2.trans hv_le1), hAs, ENNReal.ofReal_zero]
  have heq := hX_refl_only s hs
  rwa [setIntegral_measure_zero _ hμA_s, add_zero] at heq

/-- Non-existence of a continuous-`A` reflected solution on `Metric.ball 0 1 ⊂ ℝ²` with
`μ(r, x', x) = 3 x`, `σ = 0`, `γ(r, x', x, e) = 3 x`, `λ = δ_{e₀}`, and `ζ = (4 / 5) e₁`. -/
theorem no_cont_A_ball1_lin_3 :
    ¬ ∃ (X : ℝ≥0 → CanonicalOmega 2 1 → EuclideanSpace ℝ (Fin 2))
        (A : ℝ≥0 → CanonicalOmega 2 1 → ℝ),
        IsContReflectedMFSDEJumpSolution
          (isReflectedMFSDEFrame_canonical (d := 2) (k := 1) (T := 1) (by decide) (by decide)
            one_pos diracLevyMeasure diracLevyMeasure_isLevyIntensity)
          (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (ballDefiningFn 2 1)
          (fun _ _ _ x ↦ (3 : ℝ) • x)
          (fun _ _ _ _ ↦ (0 : Matrix (Fin 2) (Fin 2) ℝ))
          (fun _ _ _ x _ ↦ (3 : ℝ) • x)
          0 (fun _ ↦ (4 / 5 : ℝ) • unitVecE1) X A := by
  classical
  rintro ⟨X, A, hCont⟩
  let hF := isReflectedMFSDEFrame_canonical (d := 2) (k := 1) (T := 1) (by decide) (by decide)
    one_pos diracLevyMeasure diracLevyMeasure_isLevyIntensity
  let P := canonicalMeasure 2 1 diracLevyMeasure
  let N := canonicalPoisson 2 1
  let ℱ := canonicalFiltration 2 1 diracLevyMeasure
  let G := Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1
  let φ := ballDefiningFn 2 1
  let ζ₀ : EuclideanSpace ℝ (Fin 2) := (4 / 5 : ℝ) • unitVecE1
  rcases (isContReflectedMFSDEJumpSolution_iff hF).mp hCont with ⟨hCad, hA_cont⟩
  rcases (isCadlagReflectedMFSDEJumpSolution_iff hF).mp hCad with
    ⟨_, _, _, _, hX_adapt, _, hX_cad, hX_G, _, hA_prop, hRefl, I_W, I_N, hIW_spec, hIN_spec, hSDE⟩
  have hIW_zero : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, I_W s ω = 0 := by
    refine ae_itoIntegral_eq_zero_of_zero hF fun i j ↦ ?_
    simpa [partialExpectation_const_left] using hIW_spec i j
  let badSet : Set (CanonicalOmega 2 1) :=
    {ω | ¬ (IsCadlag (fun s ↦ X s ω) ∧ ∀ s ∈ Set.Icc (0 : ℝ≥0) 1, X s ω ∈ closure G)}
  have hbad_null : P badSet = 0 := ae_iff.mp (hX_cad.and hX_G)
  obtain ⟨S₀, hbad_sub, hS₀_meas, hS₀_null⟩ := exists_measurable_superset_of_null hbad_null
  let Xgood : ℝ≥0 → CanonicalOmega 2 1 → EuclideanSpace ℝ (Fin 2) :=
    fun s ω ↦ if ω ∈ S₀ then 0 else X s ω
  have hXgood_adapt : StronglyAdapted ℱ Xgood := fun s ↦
    StronglyMeasurable.ite (hF.measurableSet_of_null s hS₀_meas hS₀_null)
      stronglyMeasurable_const (hX_adapt s)
  have hXgood_cad : ∀ ω, IsCadlag (fun s ↦ Xgood s ω) := fun ω ↦ by
    by_cases hω : ω ∈ S₀
    · simp only [Xgood, hω, ↓reduceIte]; exact Continuous.isCadlag continuous_const
    · have hok : IsCadlag (fun s ↦ X s ω) := by
        by_contra hc
        exact hω (hbad_sub fun h ↦ hc h.1)
      simpa only [Xgood, hω, ↓reduceIte] using hok
  have hXgood_bdd : ∀ ω, ∀ s ∈ Set.Icc (0 : ℝ≥0) 1, ‖Xgood s ω‖ ≤ 1 := fun ω s hs ↦ by
    by_cases hω : ω ∈ S₀
    · simp [Xgood, hω]
    · have hok : X s ω ∈ closure G := by
        by_contra hm
        exact hω (hbad_sub fun h ↦ hm (h.2 s hs))
      rw [closure_ball 0 one_ne_zero, mem_closedBall_zero_iff] at hok
      simpa only [Xgood, hω, ↓reduceIte] using hok
  have hXgood_leftLim := isBounded_leftLimProcess_of_isCadlag hXgood_cad hXgood_bdd
  have hIN_good : IsVecCompensatedPoissonIntegral ℱ N diracLevyMeasure P
      (fun r _ ω ↦ if (0 : ℝ≥0) < r ∧ r ≤ 1 then (3 : ℝ) • leftLimProcess Xgood r ω else 0)
      I_N := by
    rw [isVecCompensatedPoissonIntegral_iff] at hIN_spec ⊢
    intro i
    rcases isCompensatedPoissonIntegral_iff.mp (hIN_spec i) with
      ⟨hmart, hcadI, hLI, hzeroI, _, hseq⟩
    refine isCompensatedPoissonIntegral_iff.mpr
      ⟨hmart, hcadI, hLI, hzeroI, ?_, fun t terms hv ht ↦ ?_⟩
    · intro t
      have hae : (fun p : (ℝ≥0 × NonZeroEuclidean 1) × CanonicalOmega 2 1 ↦
            (if (0 : ℝ≥0) < p.1.1 ∧ p.1.1 ≤ 1 then
              partialExpectation P (fun _ ω₀ ↦ (3 : ℝ) • leftLimProcess X p.1.1 ω₀) p.2
            else 0).ofLp i) =ᵐ[((nnvolume.restrict (Set.Ioc 0 t)).prod diracLevyMeasure).prod P]
          (fun p : (ℝ≥0 × NonZeroEuclidean 1) × CanonicalOmega 2 1 ↦
            (if (0 : ℝ≥0) < p.1.1 ∧ p.1.1 ≤ 1 then
              (3 : ℝ) • leftLimProcess Xgood p.1.1 p.2 else 0).ofLp i) := by
        have hS_null : (((nnvolume.restrict (Set.Ioc 0 t)).prod diracLevyMeasure).prod P)
            (Set.univ ×ˢ S₀) = 0 := by
          rw [Measure.prod_prod, hS₀_null, mul_zero]
        filter_upwards [compl_mem_ae_iff.mpr hS_null] with ⟨⟨r, e⟩, ω⟩ hω
        have hω' : ω ∉ S₀ := fun hm ↦ hω ⟨Set.mem_univ _, hm⟩
        have hll : leftLimProcess X r ω = leftLimProcess Xgood r ω := by
          have heq : (fun s ↦ X s ω) = (fun s ↦ Xgood s ω) := by
            ext s; simp [Xgood, hω']
          simp only [leftLimProcess_apply, heq]
        simp only [partialExpectation_const_left, hll]
      have h1 := (isCompensatedPoissonIntegral_iff.mp (hIN_spec i)).2.2.2.2.1 t
      rcases h1 with ⟨terms, hv', ht'⟩
      exact ⟨terms, hv', ht'.congr fun m ↦ eLpNorm_congr_ae (EventuallyEq.rfl.sub hae)⟩
    · have hae : (fun p : (ℝ≥0 × NonZeroEuclidean 1) × CanonicalOmega 2 1 ↦
            (if (0 : ℝ≥0) < p.1.1 ∧ p.1.1 ≤ 1 then
              (3 : ℝ) • leftLimProcess Xgood p.1.1 p.2 else 0).ofLp i) =ᵐ[
            ((nnvolume.restrict (Set.Ioc 0 t)).prod diracLevyMeasure).prod P]
          (fun p : (ℝ≥0 × NonZeroEuclidean 1) × CanonicalOmega 2 1 ↦
            (if (0 : ℝ≥0) < p.1.1 ∧ p.1.1 ≤ 1 then
              partialExpectation P (fun _ ω₀ ↦ (3 : ℝ) • leftLimProcess X p.1.1 ω₀) p.2
            else 0).ofLp i) := by
        have hS_null : (((nnvolume.restrict (Set.Ioc 0 t)).prod diracLevyMeasure).prod P)
            (Set.univ ×ˢ S₀) = 0 := by
          rw [Measure.prod_prod, hS₀_null, mul_zero]
        filter_upwards [compl_mem_ae_iff.mpr hS_null] with ⟨⟨r, e⟩, ω⟩ hω
        have hω' : ω ∉ S₀ := fun hm ↦ hω ⟨Set.mem_univ _, hm⟩
        have hll : leftLimProcess Xgood r ω = leftLimProcess X r ω := by
          have heq : (fun s ↦ Xgood s ω) = (fun s ↦ X s ω) := by
            ext s; simp [Xgood, hω']
          simp only [leftLimProcess_apply, heq]
        simp only [partialExpectation_const_left, hll]
      exact hseq t terms hv (ht.congr fun m ↦ eLpNorm_congr_ae (EventuallyEq.rfl.sub hae))
  let D := {p : ℕ × ℕ // 0 < dyadicQ p ∧ dyadicQ p ≤ 1}
  have hseq_all : ∀ (p : D) (i : Fin 2),
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ω ∂P,
        Tendsto (fun m ↦
          let u := dyadicQ p.1
          let pts : ℕ → ℝ≥0 := fun j ↦ ((j : ℝ≥0) / (2 : ℝ≥0) ^ (φ m)) * u
          let terms : List (SimplePoissonTerm 1 (CanonicalOmega 2 1)) :=
            (List.range (2 ^ (φ m))).map fun j ↦
              ⟨pts j, pts (j + 1), Set.univ,
                fun ω' ↦ (3 : ℝ) * (leftLimProcess Xgood (pts j) ω').ofLp i⟩
          simplePoissonGain N diracLevyMeasure terms u ω)
          atTop (𝓝 ((I_N (dyadicQ p.1) ω).ofLp i)) := fun p i ↦
    exists_seq_simplePoissonGain_tendsto_IN hXgood_adapt hXgood_cad hXgood_leftLim hIN_good
      p.2.1 p.2.2 i
  choose φ_seq hφ_mono hφ_ae using hseq_all
  have hφ_all : ∀ᵐ ω ∂P, ∀ (p : D) (i : Fin 2),
      Tendsto (fun m ↦
        let u := dyadicQ p.1
        let pts : ℕ → ℝ≥0 := fun j ↦ ((j : ℝ≥0) / (2 : ℝ≥0) ^ (φ_seq p i m)) * u
        let terms : List (SimplePoissonTerm 1 (CanonicalOmega 2 1)) :=
          (List.range (2 ^ (φ_seq p i m))).map fun j ↦
            ⟨pts j, pts (j + 1), Set.univ,
              fun ω' ↦ (3 : ℝ) * (leftLimProcess Xgood (pts j) ω').ofLp i⟩
        simplePoissonGain N diracLevyMeasure terms u ω)
        atTop (𝓝 ((I_N (dyadicQ p.1) ω).ofLp i)) := by
    rw [ae_all_iff]; intro p; rw [ae_all_iff]; exact hφ_ae p
  have hIN0_ae : ∀ᵐ ω ∂P, I_N 0 ω = 0 := by
    have h0 := fun i : Fin 2 ↦ (isCompensatedPoissonIntegral_iff.mp
      ((isVecCompensatedPoissonIntegral_iff.mp hIN_good) i)).2.2.2.1
    rw [← ae_all_iff] at h0
    filter_upwards [h0] with ω hω
    ext i
    exact hω i
  have hIN_cad_ae : ∀ᵐ ω ∂P, IsCadlag (fun s ↦ I_N s ω) := by
    have hc := fun i : Fin 2 ↦ (isCompensatedPoissonIntegral_iff.mp
      ((isVecCompensatedPoissonIntegral_iff.mp hIN_good) i)).2.1
    rw [← ae_all_iff] at hc
    filter_upwards [hc] with ω hω
    have hdecomp : (fun s ↦ I_N s ω) =
        fun s ↦ (I_N s ω).ofLp 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          (I_N s ω).ofLp 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      ext s j
      fin_cases j <;> simp
    rw [hdecomp]
    exact ((hω 0).continuous_comp (continuous_id.smul continuous_const)).continuous_comp₂
      ((hω 1).continuous_comp (continuous_id.smul continuous_const)) continuous_add
  have hΛ_fin : ∀ r : ℝ≥0, (nnvolume.prod diracLevyMeasure) (Set.Ioc 0 r ×ˢ Set.univ) < ⊤ :=
    fun r ↦ by
      rw [Measure.prod_prod, nnvolume_Ioc]
      exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top diracLevyMeasure _)
  have hN_nat_dyadic : ∀ᵐ ω ∂P, ∀ p : ℕ × ℕ,
      ∃ m : ℕ, N ω (Set.Ioc 0 (dyadicQ p) ×ˢ Set.univ) = (m : ℝ≥0∞) := by
    rw [ae_all_iff]
    intro p
    exact hF.isPoissonRandomMeasure.ae_exists_eq_natCast
      (measurableSet_Ioc.prod MeasurableSet.univ) (hΛ_fin (dyadicQ p))
  have hN_cad_ae : ∀ᵐ ω ∂P,
      IsCadlag (fun s : ℝ≥0 ↦ (N ω (Set.Ioc 0 (min 1 s) ×ˢ Set.univ)).toReal) := by
    have hI_comp : IsCompensatedPoissonIntegral ℱ N diracLevyMeasure P
        (fun r _ _ ↦ if (0 : ℝ≥0) < r ∧ r ≤ 1 then (1 : ℝ) else 0)
        (finitePoissonIntegral N diracLevyMeasure (fun _ ↦ 1) 0 1) :=
      isCompensatedPoissonIntegral_const_finite hF.isPoissonRandomMeasure hF.measurable_N_Ioc
        hF.indep_restrict_Ioi (fun t _ hs hP ↦ hF.measurableSet_of_null t hs hP)
        (le_of_lt one_pos) 1
    filter_upwards [(isCompensatedPoissonIntegral_iff.mp hI_comp).2.1] with ω hω
    have heq : (fun s : ℝ≥0 ↦ (N ω (Set.Ioc 0 (min 1 s) ×ˢ Set.univ)).toReal) =
        fun s ↦ finitePoissonIntegral N diracLevyMeasure (fun _ ↦ 1) 0 1 s ω +
          ((min (1 : ℝ≥0) s : ℝ≥0) : ℝ) := by
      ext s
      rw [finitePoissonIntegral_def, setIntegral_const, smul_eq_mul, mul_one, integral_const,
        smul_eq_mul, mul_one, Measure.real, Measure.real, diracLevyMeasure_univ_toReal,
        min_eq_left (by positivity : (0 : ℝ≥0) ≤ s), NNReal.coe_min, NNReal.coe_one,
        NNReal.coe_zero, min_eq_left (NNReal.coe_nonneg s), sub_zero, mul_one]
      ring
    have hcont : Continuous (fun s : ℝ≥0 ↦ ((min (1 : ℝ≥0) s : ℝ≥0) : ℝ)) :=
      NNReal.continuous_coe.comp (continuous_const.min continuous_id)
    rw [heq]
    exact hω.continuous_comp₂ hcont.isCadlag continuous_add
  have hN1_nat : ∀ᵐ ω ∂P, (⌊(N ω (Set.Ioc 0 1 ×ˢ Set.univ)).toNNReal⌋₊ : ℝ≥0∞) =
      N ω (Set.Ioc 0 1 ×ˢ Set.univ) :=
    hF.isPoissonRandomMeasure.ae_natCast_natFloor_eq
      (measurableSet_Ioc.prod MeasurableSet.univ) (hΛ_fin 1)
  have hE1_pos : P {ω | ⌊(N ω (Set.Ioc 0 1 ×ˢ Set.univ)).toNNReal⌋₊ = 1} ≠ 0 := by
    have hlaw := hF.isPoissonRandomMeasure.hasLaw_natFloor
      (measurableSet_Ioc.prod MeasurableSet.univ) (hΛ_fin 1)
    have hΛ1 : ((nnvolume.prod diracLevyMeasure) (Set.Ioc (0 : ℝ≥0) 1 ×ˢ Set.univ)).toNNReal =
        1 := by
      simp [Measure.prod_prod, nnvolume_Ioc, diracLevyMeasure_univ]
    have hpre : {ω | ⌊(N ω (Set.Ioc 0 1 ×ˢ Set.univ)).toNNReal⌋₊ = 1} =
        (fun ω ↦ ⌊(N ω (Set.Ioc 0 1 ×ˢ Set.univ)).toNNReal⌋₊) ⁻¹' {1} := rfl
    have heq_map : P ((fun ω ↦ ⌊(N ω (Set.Ioc 0 1 ×ˢ Set.univ)).toNNReal⌋₊) ⁻¹' {1}) =
        (P.map (fun ω ↦ ⌊(N ω (Set.Ioc 0 1 ×ˢ Set.univ)).toNNReal⌋₊)) {1} :=
      (Measure.map_apply_of_aemeasurable hlaw.aemeasurable (measurableSet_singleton 1)).symm
    rw [hpre, heq_map, hlaw.map_eq, hΛ1]
    exact (poissonMeasure_singleton_ne_zero_iff 1 1).mpr (Or.inl one_ne_zero)
  have hSDE' : ∀ᵐ ω ∂P, ∀ s ∈ Set.Icc (0 : ℝ≥0) 1,
      IntegrableOn (fun r : ℝ ↦ (3 : ℝ) • X r.toNNReal ω) (Set.Ioc (0 : ℝ) (s : ℝ)) volume ∧
      IntegrableOn (fun r : ℝ ↦ gradient φ (X r.toNNReal ω))
        (Set.Ioc (0 : ℝ) (s : ℝ)) (stieltjesOfSegment (fun u ↦ A u ω) 0 1).measure ∧
      X s ω = ζ₀ + (∫ r in Set.Ioc (0 : ℝ) (s : ℝ), (3 : ℝ) • X r.toNNReal ω) +
        (I_W s ω - I_W 0 ω) + (I_N s ω - I_N 0 ω) +
        ∫ r in Set.Ioc (0 : ℝ) (s : ℝ), gradient φ (X r.toNNReal ω)
          ∂(stieltjesOfSegment (fun u ↦ A u ω) 0 1).measure := by
    filter_upwards [hSDE] with ω hω s hs
    simpa [partialExpectation_const_left, ζ₀] using hω s hs
  have hnotS0 : ∀ᵐ ω ∂P, ω ∉ S₀ := ae_iff.mpr (by simpa using hS₀_null)
  have hall_good :=
    hnotS0.and (hX_cad.and (hX_G.and (hA_prop.and (hA_cont.and (hIW_zero.and
      (hIN0_ae.and (hIN_cad_ae.and (hφ_all.and (hN_nat_dyadic.and (hN_cad_ae.and
        (hRefl.and (hSDE'.and hN1_nat))))))))))))
  have hnonempty : ({ω | ⌊(N ω (Set.Ioc 0 1 ×ˢ Set.univ)).toNNReal⌋₊ = 1} ∩
      {ω | ω ∉ S₀ ∧ IsCadlag (fun s ↦ X s ω) ∧
        (∀ s ∈ Set.Icc (0 : ℝ≥0) 1, X s ω ∈ closure G) ∧
        (A 0 ω = 0 ∧ MonotoneOn (fun s ↦ A s ω) (Set.Icc (0 : ℝ≥0) 1) ∧
          IsCadlag (fun s ↦ A s ω)) ∧
        ContinuousOn (fun s ↦ A s ω) (Set.Icc (0 : ℝ≥0) 1) ∧
        (∀ s : ℝ≥0, I_W s ω = 0) ∧ I_N 0 ω = 0 ∧ IsCadlag (fun s ↦ I_N s ω) ∧
        (∀ (p : D) (i : Fin 2), Tendsto (fun m ↦
          let u := dyadicQ p.1
          let pts : ℕ → ℝ≥0 := fun j ↦ ((j : ℝ≥0) / (2 : ℝ≥0) ^ (φ_seq p i m)) * u
          let terms : List (SimplePoissonTerm 1 (CanonicalOmega 2 1)) :=
            (List.range (2 ^ (φ_seq p i m))).map fun j ↦
              ⟨pts j, pts (j + 1), Set.univ,
                fun ω' ↦ (3 : ℝ) * (leftLimProcess Xgood (pts j) ω').ofLp i⟩
          simplePoissonGain N diracLevyMeasure terms u ω)
          atTop (𝓝 ((I_N (dyadicQ p.1) ω).ofLp i))) ∧
        (∀ p : ℕ × ℕ, ∃ m : ℕ, N ω (Set.Ioc 0 (dyadicQ p) ×ˢ Set.univ) = (m : ℝ≥0∞)) ∧
        IsCadlag (fun s : ℝ≥0 ↦ (N ω (Set.Ioc 0 (min 1 s) ×ˢ Set.univ)).toReal) ∧
        (∀ s ∈ Set.Icc (0 : ℝ≥0) 1,
          A s ω = ∫ r in Set.Ioc (0 : ℝ) (s : ℝ),
            (frontier G).indicator (fun _ ↦ (1 : ℝ)) (X r.toNNReal ω)
            ∂(stieltjesOfSegment (fun u ↦ A u ω) 0 1).measure) ∧
        (∀ s ∈ Set.Icc (0 : ℝ≥0) 1,
          IntegrableOn (fun r : ℝ ↦ (3 : ℝ) • X r.toNNReal ω) (Set.Ioc (0 : ℝ) (s : ℝ)) volume ∧
          IntegrableOn (fun r : ℝ ↦ gradient φ (X r.toNNReal ω))
            (Set.Ioc (0 : ℝ) (s : ℝ)) (stieltjesOfSegment (fun u ↦ A u ω) 0 1).measure ∧
          X s ω = ζ₀ + (∫ r in Set.Ioc (0 : ℝ) (s : ℝ), (3 : ℝ) • X r.toNNReal ω) +
            (I_W s ω - I_W 0 ω) + (I_N s ω - I_N 0 ω) +
            ∫ r in Set.Ioc (0 : ℝ) (s : ℝ), gradient φ (X r.toNNReal ω)
              ∂(stieltjesOfSegment (fun u ↦ A u ω) 0 1).measure) ∧
        (⌊(N ω (Set.Ioc 0 1 ×ˢ Set.univ)).toNNReal⌋₊ : ℝ≥0∞) =
          N ω (Set.Ioc 0 1 ×ˢ Set.univ)}).Nonempty := by
    by_contra h_empty
    rw [Set.not_nonempty_iff_eq_empty] at h_empty
    have hsub : {ω | ⌊(N ω (Set.Ioc 0 1 ×ˢ Set.univ)).toNNReal⌋₊ = 1} ⊆
        {ω | ¬ (ω ∉ S₀ ∧ IsCadlag (fun s ↦ X s ω) ∧
          (∀ s ∈ Set.Icc (0 : ℝ≥0) 1, X s ω ∈ closure G) ∧
          (A 0 ω = 0 ∧ MonotoneOn (fun s ↦ A s ω) (Set.Icc (0 : ℝ≥0) 1) ∧
            IsCadlag (fun s ↦ A s ω)) ∧
          ContinuousOn (fun s ↦ A s ω) (Set.Icc (0 : ℝ≥0) 1) ∧
          (∀ s : ℝ≥0, I_W s ω = 0) ∧ I_N 0 ω = 0 ∧ IsCadlag (fun s ↦ I_N s ω) ∧
          (∀ (p : D) (i : Fin 2), Tendsto (fun m ↦
            let u := dyadicQ p.1
            let pts : ℕ → ℝ≥0 := fun j ↦ ((j : ℝ≥0) / (2 : ℝ≥0) ^ (φ_seq p i m)) * u
            let terms : List (SimplePoissonTerm 1 (CanonicalOmega 2 1)) :=
              (List.range (2 ^ (φ_seq p i m))).map fun j ↦
                ⟨pts j, pts (j + 1), Set.univ,
                  fun ω' ↦ (3 : ℝ) * (leftLimProcess Xgood (pts j) ω').ofLp i⟩
            simplePoissonGain N diracLevyMeasure terms u ω)
            atTop (𝓝 ((I_N (dyadicQ p.1) ω).ofLp i))) ∧
          (∀ p : ℕ × ℕ, ∃ m : ℕ, N ω (Set.Ioc 0 (dyadicQ p) ×ˢ Set.univ) = (m : ℝ≥0∞)) ∧
          IsCadlag (fun s : ℝ≥0 ↦ (N ω (Set.Ioc 0 (min 1 s) ×ˢ Set.univ)).toReal) ∧
          (∀ s ∈ Set.Icc (0 : ℝ≥0) 1,
            A s ω = ∫ r in Set.Ioc (0 : ℝ) (s : ℝ),
              (frontier G).indicator (fun _ ↦ (1 : ℝ)) (X r.toNNReal ω)
              ∂(stieltjesOfSegment (fun u ↦ A u ω) 0 1).measure) ∧
          (∀ s ∈ Set.Icc (0 : ℝ≥0) 1,
            IntegrableOn (fun r : ℝ ↦ (3 : ℝ) • X r.toNNReal ω) (Set.Ioc (0 : ℝ) (s : ℝ)) volume ∧
            IntegrableOn (fun r : ℝ ↦ gradient φ (X r.toNNReal ω))
              (Set.Ioc (0 : ℝ) (s : ℝ)) (stieltjesOfSegment (fun u ↦ A u ω) 0 1).measure ∧
            X s ω = ζ₀ + (∫ r in Set.Ioc (0 : ℝ) (s : ℝ), (3 : ℝ) • X r.toNNReal ω) +
              (I_W s ω - I_W 0 ω) + (I_N s ω - I_N 0 ω) +
              ∫ r in Set.Ioc (0 : ℝ) (s : ℝ), gradient φ (X r.toNNReal ω)
                ∂(stieltjesOfSegment (fun u ↦ A u ω) 0 1).measure) ∧
          (⌊(N ω (Set.Ioc 0 1 ×ˢ Set.univ)).toNNReal⌋₊ : ℝ≥0∞) =
            N ω (Set.Ioc 0 1 ×ˢ Set.univ))} := fun ω h1 h2 ↦
      (Set.ext_iff.mp h_empty ω).mp ⟨h1, h2⟩ |>.elim
    exact hE1_pos (measure_mono_null hsub (ae_iff.mp hall_good))
  rcases hnonempty with ⟨ω, hN1_floor, hnotS0_ω, hX_cad_ω, hX_ball_ω, ⟨hA0, hA_mono, hA_cad⟩,
    hA_c, hIW, hIN0, hIN_cad, hφ_ω, hN_nat, hN_cad, hRefl_ω, hSDE_ω, hN1_eq⟩
  have hXgood_eq_ω : ∀ s, Xgood s ω = X s ω := fun s ↦ by simp [Xgood, hnotS0_ω]
  have hN1 : N ω (Set.Ioc 0 1 ×ˢ Set.univ) = 1 := by rw [← hN1_eq, hN1_floor]; norm_num
  have hA_rc : ∀ s ∈ Set.Ico (0 : ℝ≥0) 1, ContinuousWithinAt (fun u ↦ A u ω) (Set.Ici s) s :=
    fun s _ ↦ continuousWithinAt_Ioi_iff_Ici.mp (hA_cad.1 s)
  rcases (isSmoothDefiningDomain_iff.mp
    (isSmoothDefiningDomain_ball (d := 2) (by decide) one_pos)).2.2.2.2.2.2.1 with
    ⟨M₁_raw, hM₁_ub⟩
  let M₁ : ℝ := max 1 M₁_raw
  have hM₁_pos : 0 < M₁ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hM₁_bound : ∀ x : EuclideanSpace ℝ (Fin 2), ‖gradient φ x‖ ≤ M₁ := fun x ↦ by
    rw [norm_gradient_eq_norm_fderiv]
    exact (hM₁_ub (Set.mem_range_self x)).trans (le_max_right _ _)
  have hr₀_ex : ∃ n₀ : ℕ, 0 < dyadicQ (n₀, 1) ∧ dyadicQ (n₀, 1) ≤ 1 ∧
      N ω (Set.Ioc 0 (dyadicQ (n₀, 1)) ×ˢ Set.univ) = 0 := by
    have hrc0 := (hN_cad.isRightContinuous 0).tendsto
    have hN0_eq : (N ω (Set.Ioc 0 (min 1 (0 : ℝ≥0)) ×ˢ Set.univ)).toReal = 0 := by simp
    rw [hN0_eq] at hrc0
    have hev := hrc0 (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2))
    rw [Filter.mem_map, Metric.mem_nhdsWithin_iff] at hev
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hev
    obtain ⟨n₀, hn₀⟩ := exists_pow_lt_of_lt_one (lt_min hδ₀_pos one_pos)
      (by norm_num : (1 / 2 : ℝ) < 1)
    let r₀ := dyadicQ (n₀, 1)
    have hr₀_eq : (r₀ : ℝ) = (1 / 2 : ℝ) ^ n₀ := by
      simp [r₀, dyadicQ_def, one_div, inv_pow]
    have hr₀_pos : 0 < r₀ := by
      rw [← NNReal.coe_pos, hr₀_eq]; positivity
    have hr₀_le1 : r₀ ≤ 1 := by
      rw [← NNReal.coe_le_coe, hr₀_eq]; exact hn₀.le.trans (min_le_right _ _)
    have hr₀_mem : r₀ ∈ Metric.ball (0 : ℝ≥0) δ₀ ∩ Set.Ioi (0 : ℝ≥0) := by
      refine ⟨?_, hr₀_pos⟩
      rw [Metric.mem_ball, NNReal.dist_eq, NNReal.coe_zero, sub_zero,
        abs_of_nonneg (NNReal.coe_nonneg r₀), hr₀_eq]
      exact hn₀.trans_le (min_le_left _ _)
    have hlt_half : (N ω (Set.Ioc 0 r₀ ×ˢ Set.univ)).toReal < 1 / 2 := by
      have h1 := hδ₀ hr₀_mem
      simp only [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, min_eq_right hr₀_le1,
        sub_zero] at h1
      exact (le_abs_self _).trans_lt h1
    rcases hN_nat (n₀, 1) with ⟨m, hm⟩
    have hm_zero : m = 0 := by
      have hm_lt : (m : ℝ) < 1 / 2 := by
        simpa [hm, r₀] using hlt_half
      have hm1 : (m : ℝ) < 1 := by linarith
      exact Nat.lt_one_iff.mp (by exact_mod_cast hm1)
    refine ⟨n₀, hr₀_pos, hr₀_le1, ?_⟩
    rw [hm, hm_zero, Nat.cast_zero]
  rcases hr₀_ex with ⟨n₀, hr₀_pos, _, hNr₀⟩
  let r₀ : ℝ≥0 := dyadicQ (n₀, 1)
  have hA_uc : UniformContinuousOn (fun u : ℝ≥0 ↦ A u ω) (Set.Icc 0 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hA_c
  rw [Metric.uniformContinuousOn_iff] at hA_uc
  obtain ⟨δ, hδ_pos, hδ⟩ := hA_uc (1 / (10 * M₁)) (by positivity)
  obtain ⟨n, hn_pow⟩ := exists_pow_lt_of_lt_one (lt_min hδ_pos (NNReal.coe_pos.mpr hr₀_pos))
    (by norm_num : (1 / 2 : ℝ) < 1)
  have h2n_mem : ∃ k : ℕ, k ≤ 2 ^ n ∧ N ω (Set.Ioc 0 (dyadicQ (n, k)) ×ˢ Set.univ) = 1 := by
    refine ⟨2 ^ n, le_rfl, ?_⟩
    have hqn : dyadicQ (n, 2 ^ n) = 1 := by simp [dyadicQ_def]
    rwa [hqn]
  let k₀ : ℕ := Nat.find h2n_mem
  have hk₀_spec : k₀ ≤ 2 ^ n ∧ N ω (Set.Ioc 0 (dyadicQ (n, k₀)) ×ˢ Set.univ) = 1 :=
    Nat.find_spec h2n_mem
  have hk₀_pos : 0 < k₀ := by
    by_contra hk0
    have hk0_eq : k₀ = 0 := Nat.eq_zero_of_not_pos hk0
    have hN0 : N ω (Set.Ioc 0 (dyadicQ (n, 0)) ×ˢ Set.univ) = 0 := by simp [dyadicQ_def]
    have h10 := hk₀_spec.2
    rw [hk0_eq, hN0] at h10
    exact zero_ne_one h10
  let k : ℕ := k₀ - 1
  have hk_lt : k < k₀ := Nat.sub_lt hk₀_pos one_pos
  have hk_add : k + 1 = k₀ := Nat.sub_add_cancel hk₀_pos
  let a : ℝ≥0 := dyadicQ (n, k)
  let b : ℝ≥0 := dyadicQ (n, k + 1)
  have hab : a ≤ b := by
    dsimp [a, b]; rw [dyadicQ_def, dyadicQ_def]; gcongr; exact Nat.le_succ k
  have hb_pos : 0 < b := by
    dsimp [b]; rw [dyadicQ_def]
    exact div_pos (Nat.cast_pos.mpr (hk_add ▸ hk₀_pos)) (by positivity)
  have hb_le1 : b ≤ 1 := by
    dsimp [b]; rw [dyadicQ_def, hk_add, div_le_iff₀ (by positivity)]
    simpa [one_mul] using (Nat.cast_le (α := ℝ≥0)).mpr hk₀_spec.1
  have ha_mem : a ∈ Set.Icc (0 : ℝ≥0) 1 := ⟨bot_le, hab.trans hb_le1⟩
  have hb_mem : b ∈ Set.Icc (0 : ℝ≥0) 1 := ⟨bot_le, hb_le1⟩
  have hNb : N ω (Set.Ioc 0 b ×ˢ Set.univ) = 1 := by
    dsimp only [b]; rw [hk_add]; exact hk₀_spec.2
  have hNa : N ω (Set.Ioc 0 a ×ˢ Set.univ) = 0 := by
    rcases hN_nat (n, k) with ⟨m, hm⟩
    have hm_le1 : (m : ℝ≥0∞) ≤ 1 := by
      rw [← hm, ← hNb]
      exact measure_mono (Set.prod_mono (Set.Ioc_subset_Ioc_right hab) Subset.rfl)
    have hm_ne1 : N ω (Set.Ioc 0 a ×ˢ Set.univ) ≠ 1 := fun heq ↦
      Nat.find_min h2n_mem hk_lt ⟨(hk_lt.le.trans hk₀_spec.1), heq⟩
    have hm_nat_le1 : m ≤ 1 := by exact_mod_cast hm_le1
    have hm_zero : m = 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm_nat_le1 with rfl | rfl
      · rfl
      · exact absurd (by simpa using hm) hm_ne1
    rw [hm, hm_zero, Nat.cast_zero]
  have hba_real : (b : ℝ) - (a : ℝ) = (1 / 2 : ℝ) ^ n := by
    dsimp [a, b]; rw [dyadicQ_def, dyadicQ_def]; push_cast; rw [one_div, inv_pow]; ring
  have hIN_a : I_N a ω = - ∫ r in Set.Ioc (0 : ℝ) (a : ℝ), (3 : ℝ) • X r.toNNReal ω := by
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ a) with ha0 | ha_pos
    · have ha0' : a = 0 := ha0.symm
      rw [ha0', hIN0]
      simp
    · exact (zero_count_const_path hM₁_pos hM₁_bound φ_seq hφ_mono hXgood_eq_ω hX_cad_ω
        hX_ball_ω (fun r hr ↦ hXgood_leftLim ω r hr) hA0 hA_mono hA_cad hA_c hIW hIN0 hIN_cad
        hφ_ω hRefl_ω hSDE_ω (p₀ := ⟨(n, k), ha_pos, hab.trans hb_le1⟩) hNa).1
  let pb : D := ⟨(n, k + 1), hb_pos, hb_le1⟩
  let ptsb : ℕ → ℕ → ℝ≥0 := fun m j ↦ ((j : ℝ≥0) / (2 : ℝ≥0) ^ m) * b
  obtain ⟨M₀, hM₀⟩ := exists_pow_lt_of_lt_one (NNReal.coe_pos.mpr hr₀_pos)
    (by norm_num : (1 / 2 : ℝ) < 1)
  have hgain_b_tail : ∀ m ≥ M₀,
      simplePoissonGain N diracLevyMeasure
        ((List.range (2 ^ (φ_seq pb 0 m))).map fun j ↦
          ⟨ptsb (φ_seq pb 0 m) j, ptsb (φ_seq pb 0 m) (j + 1), Set.univ,
            fun ω' ↦ (3 : ℝ) * (leftLimProcess Xgood (ptsb (φ_seq pb 0 m) j) ω').ofLp 0⟩)
        b ω =
      (12 / 5 : ℝ) - ∑ j ∈ Finset.range (2 ^ (φ_seq pb 0 m)),
        ((3 : ℝ) * (leftLimProcess Xgood (ptsb (φ_seq pb 0 m) j) ω).ofLp 0) *
          ((ptsb (φ_seq pb 0 m) (j + 1) : ℝ) - (ptsb (φ_seq pb 0 m) j : ℝ)) := by
    intro m hm
    let M := φ_seq pb 0 m
    have hM_ge : M₀ ≤ M := hm.trans ((hφ_mono pb 0).id_le m)
    have hpts_dyad : ∀ j, ptsb M j = dyadicQ (n + M, j * k₀) := fun j ↦ by
      dsimp only [ptsb, b]
      rw [dyadicQ_def, dyadicQ_def, hk_add, pow_add]
      push_cast
      ring
    have hptsb_end : ptsb M (2 ^ M) = b := by
      dsimp only [ptsb]
      rw [Nat.cast_pow, Nat.cast_ofNat, div_self (by positivity), one_mul]
    have hpts_ex : ∃ j : ℕ, j ≤ 2 ^ M ∧ N ω (Set.Ioc 0 (ptsb M j) ×ˢ Set.univ) = 1 := by
      refine ⟨2 ^ M, le_rfl, ?_⟩
      rwa [hptsb_end]
    let j₁ : ℕ := Nat.find hpts_ex
    have hj₁_spec : j₁ ≤ 2 ^ M ∧ N ω (Set.Ioc 0 (ptsb M j₁) ×ˢ Set.univ) = 1 :=
      Nat.find_spec hpts_ex
    have hj₁_pos : 0 < j₁ := by
      by_contra hj0
      have hj0_eq : j₁ = 0 := Nat.eq_zero_of_not_pos hj0
      have h0 : N ω (Set.Ioc 0 (ptsb M 0) ×ˢ Set.univ) = 0 := by simp [ptsb]
      have h10 := hj₁_spec.2
      rw [hj0_eq, h0] at h10
      exact zero_ne_one h10
    let j₀ : ℕ := j₁ - 1
    have hj₀_lt : j₀ < 2 ^ M := (Nat.sub_lt hj₁_pos one_pos).trans_le hj₁_spec.1
    have hj₀_add : j₀ + 1 = j₁ := Nat.sub_add_cancel hj₁_pos
    have hN_j_nat : ∀ j : ℕ, ∃ c : ℕ, N ω (Set.Ioc 0 (ptsb M j) ×ˢ Set.univ) = (c : ℝ≥0∞) :=
      fun j ↦ hpts_dyad j ▸ hN_nat (n + M, j * k₀)
    have hN_j0 : N ω (Set.Ioc 0 (ptsb M j₀) ×ˢ Set.univ) = 0 := by
      rcases hN_j_nat j₀ with ⟨c, hc⟩
      have hc_le1 : (c : ℝ≥0∞) ≤ 1 := by
        rw [← hc, ← hj₁_spec.2]
        exact measure_mono (Set.prod_mono (Set.Ioc_subset_Ioc_right (by
          rw [← hj₀_add]; exact (dyadic_pts_partition hb_pos M).2.2.1 j₀)) Subset.rfl)
      have hne1 : N ω (Set.Ioc 0 (ptsb M j₀) ×ˢ Set.univ) ≠ 1 := fun heq ↦
        Nat.find_min hpts_ex (Nat.sub_lt hj₁_pos one_pos) ⟨hj₀_lt.le, heq⟩
      have hc_nat_le1 : c ≤ 1 := by exact_mod_cast hc_le1
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc_nat_le1 with rfl | rfl
      · simpa using hc
      · exact absurd (by simpa using hc) hne1
    have hN_j1 : N ω (Set.Ioc 0 (ptsb M (j₀ + 1)) ×ˢ Set.univ) = 1 := by
      rw [hj₀_add]; exact hj₁_spec.2
    have hstep_lt_r0 : (ptsb M (j₀ + 1) : ℝ) - (ptsb M j₀ : ℝ) < (r₀ : ℝ) := by
      have hdiff : (ptsb M (j₀ + 1) : ℝ) - (ptsb M j₀ : ℝ) = (b : ℝ) * (1 / 2 : ℝ) ^ M := by
        dsimp only [ptsb]; push_cast; rw [one_div, inv_pow]; ring
      have hb1_r : (b : ℝ) ≤ 1 := hb_le1
      have hpow_le : (1 / 2 : ℝ) ^ M ≤ (1 / 2 : ℝ) ^ M₀ :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hM_ge
      nlinarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ M by positivity]
    have hr0_lt_j1 : r₀ < ptsb M (j₀ + 1) := by
      by_contra hle
      have h0 : N ω (Set.Ioc 0 (ptsb M (j₀ + 1)) ×ˢ Set.univ) = 0 :=
        le_antisymm (hNr₀ ▸ measure_mono (Set.prod_mono
          (Set.Ioc_subset_Ioc_right (not_lt.mp hle)) Subset.rfl)) zero_le
      rw [hN_j1] at h0
      exact one_ne_zero h0
    have hj0_pos : 0 < ptsb M j₀ := by
      rw [← NNReal.coe_pos]
      have hlt : (r₀ : ℝ) < (ptsb M (j₀ + 1) : ℝ) := hr0_lt_j1
      linarith
    have hj0_le1 : ptsb M j₀ ≤ 1 := by
      have h1 : ptsb M j₀ ≤ ptsb M (2 ^ M) := by dsimp [ptsb]; gcongr
      rw [hptsb_end] at h1
      exact h1.trans hb_le1
    have hconst_j0 : ∀ s ∈ Set.Icc (0 : ℝ≥0) (ptsb M j₀), X s ω = (4 / 5 : ℝ) • unitVecE1 := by
      have hN_j0' : N ω (Set.Ioc 0 (dyadicQ (n + M, j₀ * k₀)) ×ˢ Set.univ) = 0 := by
        simpa [← hpts_dyad j₀] using hN_j0
      have hpos' : 0 < dyadicQ (n + M, j₀ * k₀) := by simpa [← hpts_dyad j₀] using hj0_pos
      have hle1' : dyadicQ (n + M, j₀ * k₀) ≤ 1 := by simpa [← hpts_dyad j₀] using hj0_le1
      have hres := (zero_count_const_path hM₁_pos hM₁_bound φ_seq hφ_mono hXgood_eq_ω hX_cad_ω
        hX_ball_ω (fun r hr ↦ hXgood_leftLim ω r hr) hA0 hA_mono hA_cad hA_c hIW hIN0 hIN_cad
        hφ_ω hRefl_ω hSDE_ω (p₀ := ⟨(n + M, j₀ * k₀), hpos', hle1'⟩) hN_j0').2
      simpa [← hpts_dyad j₀] using hres
    have hll_j0 : leftLimProcess Xgood (ptsb M j₀) ω = (4 / 5 : ℝ) • unitVecE1 := by
      have : (𝓝[<] (ptsb M j₀)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hj0_pos⟩
      have hev : (fun s ↦ Xgood s ω) =ᶠ[𝓝[<] (ptsb M j₀)] fun _ ↦ (4 / 5 : ℝ) • unitVecE1 := by
        filter_upwards [Ioo_mem_nhdsLT hj0_pos] with s hs
        rw [hXgood_eq_ω s]
        exact hconst_j0 s ⟨hs.1.le, hs.2.le⟩
      rw [leftLimProcess_apply]
      exact leftLim_eq_of_tendsto (tendsto_const_nhds.congr' hev.symm)
    have hcoeff_j0 : (3 : ℝ) * (leftLimProcess Xgood (ptsb M j₀) ω).ofLp 0 = 12 / 5 := by
      rw [hll_j0, PiLp.smul_apply, smul_eq_mul, unitVecE1_ofLp_zero]
      norm_num
    have hN_sub_val : ∀ j ∈ Finset.range (2 ^ M),
        (N ω (Set.Ioc (ptsb M j) (ptsb M (j + 1)) ×ˢ Set.univ)).toReal =
          if j = j₀ then (1 : ℝ) else 0 := by
      intro j hj
      have hj_lt : j < 2 ^ M := Finset.mem_range.mp hj
      have hle_b : ptsb M (j + 1) ≤ b := by
        rw [← hptsb_end]; dsimp [ptsb]; gcongr; exact hj_lt
      have hfin_b : N ω (Set.Ioc 0 b ×ˢ Set.univ) ≠ ⊤ := by rw [hNb]; simp
      have hfin_j : N ω (Set.Ioc 0 (ptsb M j) ×ˢ Set.univ) ≠ ⊤ :=
        (lt_of_le_of_lt (measure_mono (Set.prod_mono (Set.Ioc_subset_Ioc_right
          (((dyadic_pts_partition hb_pos M).2.2.1 j).trans hle_b)) Subset.rfl)) hfin_b.lt_top).ne
      have hfin_j1 : N ω (Set.Ioc 0 (ptsb M (j + 1)) ×ˢ Set.univ) ≠ ⊤ :=
        (lt_of_le_of_lt (measure_mono (Set.prod_mono (Set.Ioc_subset_Ioc_right hle_b)
          Subset.rfl)) hfin_b.lt_top).ne
      have hunion : Set.Ioc 0 (ptsb M (j + 1)) ×ˢ (Set.univ : Set (NonZeroEuclidean 1)) =
          (Set.Ioc 0 (ptsb M j) ×ˢ Set.univ) ∪
            (Set.Ioc (ptsb M j) (ptsb M (j + 1)) ×ˢ Set.univ) := by
        have h0_le_j : (0 : ℝ≥0) ≤ ptsb M j := zero_le
        have hj_le_j1 : ptsb M j ≤ ptsb M (j + 1) := by dsimp [ptsb]; gcongr; exact Nat.le_succ j
        rw [← Set.union_prod, Set.Ioc_union_Ioc_eq_Ioc h0_le_j hj_le_j1]
      have hdisj : Disjoint (Set.Ioc 0 (ptsb M j) ×ˢ (Set.univ : Set (NonZeroEuclidean 1)))
          (Set.Ioc (ptsb M j) (ptsb M (j + 1)) ×ˢ Set.univ) :=
        Set.disjoint_left.mpr fun ⟨r, _⟩ h1 h2 ↦ absurd (h1.1.2.trans_lt h2.1.1) (lt_irrefl r)
      have hadd : N ω (Set.Ioc 0 (ptsb M (j + 1)) ×ˢ Set.univ) =
          N ω (Set.Ioc 0 (ptsb M j) ×ˢ Set.univ) +
            N ω (Set.Ioc (ptsb M j) (ptsb M (j + 1)) ×ˢ Set.univ) := by
        rw [hunion, measure_union hdisj (measurableSet_Ioc.prod MeasurableSet.univ)]
      have hsub : (N ω (Set.Ioc (ptsb M j) (ptsb M (j + 1)) ×ˢ Set.univ)).toReal =
          (N ω (Set.Ioc 0 (ptsb M (j + 1)) ×ˢ Set.univ)).toReal -
            (N ω (Set.Ioc 0 (ptsb M j) ×ˢ Set.univ)).toReal := by
        have hfin_d : N ω (Set.Ioc (ptsb M j) (ptsb M (j + 1)) ×ˢ Set.univ) ≠ ⊤ :=
          (lt_of_le_of_lt (by rw [hadd]; exact le_add_self) hfin_j1.lt_top).ne
        have hadd_r := congr_arg ENNReal.toReal hadd
        rw [ENNReal.toReal_add hfin_j hfin_d] at hadd_r
        linarith
      rw [hsub]
      split_ifs with heq
      · rw [heq, hN_j1, hN_j0]; simp
      · rcases lt_or_gt_of_ne heq with hlt | hgt
        · have hle1 : N ω (Set.Ioc 0 (ptsb M (j + 1)) ×ˢ Set.univ) = 0 :=
            le_antisymm (hN_j0 ▸ measure_mono (Set.prod_mono (Set.Ioc_subset_Ioc_right (by
              dsimp [ptsb]; gcongr; exact hlt)) Subset.rfl)) zero_le
          have hle0 : N ω (Set.Ioc 0 (ptsb M j) ×ˢ Set.univ) = 0 :=
            le_antisymm (hN_j0 ▸ measure_mono (Set.prod_mono (Set.Ioc_subset_Ioc_right (by
              dsimp [ptsb]; gcongr)) Subset.rfl)) zero_le
          rw [hle1, hle0]; simp
        · have hge1 : N ω (Set.Ioc 0 (ptsb M j) ×ˢ Set.univ) = 1 := by
            refine le_antisymm ?_ ?_
            · rw [← hNb]
              exact measure_mono (Set.prod_mono (Set.Ioc_subset_Ioc_right
                (((dyadic_pts_partition hb_pos M).2.2.1 j).trans hle_b)) Subset.rfl)
            · rw [← hN_j1]
              exact measure_mono (Set.prod_mono (Set.Ioc_subset_Ioc_right (by
                dsimp [ptsb]; gcongr; exact hgt)) Subset.rfl)
          have hge1' : N ω (Set.Ioc 0 (ptsb M (j + 1)) ×ˢ Set.univ) = 1 := by
            refine le_antisymm ?_ ?_
            · rw [← hNb]
              exact measure_mono (Set.prod_mono (Set.Ioc_subset_Ioc_right hle_b) Subset.rfl)
            · rw [← hN_j1]
              exact measure_mono (Set.prod_mono (Set.Ioc_subset_Ioc_right (by
                dsimp [ptsb]; gcongr)) Subset.rfl)
          rw [hge1', hge1]; simp
    simp only [simplePoissonGain_def, List.map_map, Function.comp_def]
    rw [list_sum_map_range' (2 ^ M) _]
    have hsplit_term : ∀ j ∈ Finset.range (2 ^ M),
        (3 : ℝ) * (leftLimProcess Xgood (ptsb M j) ω).ofLp 0 *
          ((N ω (Set.Ioc (min (ptsb M j) b) (min (ptsb M (j + 1)) b) ×ˢ Set.univ)).toReal -
            (((min (ptsb M (j + 1)) b : ℝ≥0) : ℝ) - ((min (ptsb M j) b : ℝ≥0) : ℝ)) *
              (diracLevyMeasure Set.univ).toReal) =
        (if j = j₀ then (12 / 5 : ℝ) else 0) -
          ((3 : ℝ) * (leftLimProcess Xgood (ptsb M j) ω).ofLp 0) *
            ((ptsb M (j + 1) : ℝ) - (ptsb M j : ℝ)) := by
      intro j hj
      have hj_lt : j < 2 ^ M := Finset.mem_range.mp hj
      have hpts_le : ptsb M (j + 1) ≤ b := by
        rw [← hptsb_end]; dsimp [ptsb]; gcongr; exact hj_lt
      have hmin1 : min (ptsb M j) b = ptsb M j :=
        min_eq_left (((dyadic_pts_partition hb_pos M).2.2.1 j).trans hpts_le)
      have hmin2 : min (ptsb M (j + 1)) b = ptsb M (j + 1) := min_eq_left hpts_le
      rw [hmin1, hmin2, hN_sub_val j hj, diracLevyMeasure_univ_toReal, mul_one]
      split_ifs with heq
      · rw [mul_sub, heq, mul_one, hcoeff_j0]
      · simp [mul_sub]
    rw [Finset.sum_congr rfl hsplit_term, Finset.sum_sub_distrib,
      Finset.sum_ite_eq' (Finset.range (2 ^ M)) j₀ (fun _ ↦ (12 / 5 : ℝ))]
    simp [hj₀_lt, M]
  have hIN_b_zero : (I_N b ω).ofLp 0 =
      12 / 5 - ∫ r in Set.Ioc (0 : ℝ) (b : ℝ), (3 : ℝ) * (X r.toNNReal ω).ofLp 0 := by
    have hriem := (tendsto_dyadic_riemann_leftLim (by simpa [hXgood_eq_ω] using hX_cad_ω)
      (fun r hr ↦ hXgood_leftLim ω r hr) hb_pos hb_le1 0).comp (hφ_mono pb 0).tendsto_atTop
    have hlim_rhs : Tendsto (fun m ↦
        simplePoissonGain N diracLevyMeasure
          ((List.range (2 ^ (φ_seq pb 0 m))).map fun j ↦
            ⟨ptsb (φ_seq pb 0 m) j, ptsb (φ_seq pb 0 m) (j + 1), Set.univ,
              fun ω' ↦ (3 : ℝ) * (leftLimProcess Xgood (ptsb (φ_seq pb 0 m) j) ω').ofLp 0⟩)
          b ω) atTop
        (𝓝 (12 / 5 - ∫ r in Set.Ioc (0 : ℝ) (b : ℝ), (3 : ℝ) * (Xgood r.toNNReal ω).ofLp 0)) := by
      refine (tendsto_const_nhds.sub hriem).congr' ?_
      exact eventually_atTop.mpr ⟨M₀, fun m hm ↦ (hgain_b_tail m hm).symm⟩
    have heq_f : (fun r : ℝ ↦ (3 : ℝ) * (Xgood r.toNNReal ω).ofLp 0) =
        fun r : ℝ ↦ (3 : ℝ) * (X r.toNNReal ω).ofLp 0 := by
      ext r; simp [hXgood_eq_ω]
    rw [heq_f] at hlim_rhs
    exact tendsto_nhds_unique (hφ_ω pb 0) hlim_rhs
  have hIN_diff_0 : (I_N b ω - I_N a ω).ofLp 0 =
      12 / 5 - ∫ r in Set.Ioc (a : ℝ) (b : ℝ), (3 : ℝ) * (X r.toNNReal ω).ofLp 0 := by
    have hSDE_b := hSDE_ω b hb_mem
    have hint_b : IntegrableOn (fun r : ℝ ↦ (3 : ℝ) * (X r.toNNReal ω).ofLp 0)
        (Set.Ioc (0 : ℝ) (b : ℝ)) volume := by
      have h := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0).integrable_comp hSDE_b.1
      change Integrable (fun r : ℝ ↦ (3 : ℝ) * (X r.toNNReal ω).ofLp 0) _
      simpa [PiLp.smul_apply, smul_eq_mul] using h
    have hint_a : IntegrableOn (fun r : ℝ ↦ (3 : ℝ) * (X r.toNNReal ω).ofLp 0)
        (Set.Ioc (0 : ℝ) (a : ℝ)) volume :=
      hint_b.mono_set (Set.Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr hab))
    have hint_ab : IntegrableOn (fun r : ℝ ↦ (3 : ℝ) * (X r.toNNReal ω).ofLp 0)
        (Set.Ioc (a : ℝ) (b : ℝ)) volume :=
      hint_b.mono_set (Set.Ioc_subset_Ioc_left (NNReal.coe_nonneg a))
    have hsplit : ∫ r in Set.Ioc (0 : ℝ) (b : ℝ), (3 : ℝ) * (X r.toNNReal ω).ofLp 0 =
        (∫ r in Set.Ioc (0 : ℝ) (a : ℝ), (3 : ℝ) * (X r.toNNReal ω).ofLp 0) +
          ∫ r in Set.Ioc (a : ℝ) (b : ℝ), (3 : ℝ) * (X r.toNNReal ω).ofLp 0 := by
      have hu_eq : Set.Ioc (0 : ℝ) (b : ℝ) = Set.Ioc (0 : ℝ) (a : ℝ) ∪ Set.Ioc (a : ℝ) (b : ℝ) :=
        (Set.Ioc_union_Ioc_eq_Ioc (NNReal.coe_nonneg a) (NNReal.coe_le_coe.mpr hab)).symm
      have hdisj : Disjoint (Set.Ioc (0 : ℝ) (a : ℝ)) (Set.Ioc (a : ℝ) (b : ℝ)) :=
        Set.disjoint_left.mpr fun x h1 h2 ↦ absurd (h1.2.trans_lt h2.1) (lt_irrefl x)
      rw [hu_eq, setIntegral_union hdisj measurableSet_Ioc hint_a hint_ab]
    have hint_vec_a : IntegrableOn (fun r : ℝ ↦ (3 : ℝ) • X r.toNNReal ω)
        (Set.Ioc (0 : ℝ) (a : ℝ)) volume :=
      hSDE_b.1.mono_set (Set.Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr hab))
    have hIN_a0 : (I_N a ω).ofLp 0 =
        - ∫ r in Set.Ioc (0 : ℝ) (a : ℝ), (3 : ℝ) * (X r.toNNReal ω).ofLp 0 := by
      rw [hIN_a, PiLp.neg_apply]
      have hproj :=
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0).integral_comp_comm hint_vec_a
      simpa [PiLp.smul_apply, smul_eq_mul] using congr_arg Neg.neg hproj.symm
    rw [PiLp.sub_apply, hIN_b_zero, hIN_a0, hsplit]
    ring
  have hSDE_a := hSDE_ω a ha_mem
  have hSDE_b := hSDE_ω b hb_mem
  let μA := (stieltjesOfSegment (fun u ↦ A u ω) 0 1).measure
  have hint_dr_a : IntegrableOn (fun r : ℝ ↦ (3 : ℝ) • X r.toNNReal ω)
      (Set.Ioc (0 : ℝ) (a : ℝ)) volume :=
    hSDE_b.1.mono_set (Set.Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr hab))
  have hint_dr_ab : IntegrableOn (fun r : ℝ ↦ (3 : ℝ) • X r.toNNReal ω)
      (Set.Ioc (a : ℝ) (b : ℝ)) volume :=
    hSDE_b.1.mono_set (Set.Ioc_subset_Ioc_left (NNReal.coe_nonneg a))
  have hsplit_dr : ∫ r in Set.Ioc (0 : ℝ) (b : ℝ), (3 : ℝ) • X r.toNNReal ω =
      (∫ r in Set.Ioc (0 : ℝ) (a : ℝ), (3 : ℝ) • X r.toNNReal ω) +
        ∫ r in Set.Ioc (a : ℝ) (b : ℝ), (3 : ℝ) • X r.toNNReal ω := by
    have hu_eq : Set.Ioc (0 : ℝ) (b : ℝ) = Set.Ioc (0 : ℝ) (a : ℝ) ∪ Set.Ioc (a : ℝ) (b : ℝ) :=
      (Set.Ioc_union_Ioc_eq_Ioc (NNReal.coe_nonneg a) (NNReal.coe_le_coe.mpr hab)).symm
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) (a : ℝ)) (Set.Ioc (a : ℝ) (b : ℝ)) :=
      Set.disjoint_left.mpr fun x h1 h2 ↦ absurd (h1.2.trans_lt h2.1) (lt_irrefl x)
    rw [hu_eq, setIntegral_union hdisj measurableSet_Ioc hint_dr_a hint_dr_ab]
  have hint_rf_a : IntegrableOn (fun r : ℝ ↦ gradient φ (X r.toNNReal ω))
      (Set.Ioc (0 : ℝ) (a : ℝ)) μA :=
    hSDE_b.2.1.mono_set (Set.Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr hab))
  have hint_rf_ab : IntegrableOn (fun r : ℝ ↦ gradient φ (X r.toNNReal ω))
      (Set.Ioc (a : ℝ) (b : ℝ)) μA :=
    hSDE_b.2.1.mono_set (Set.Ioc_subset_Ioc_left (NNReal.coe_nonneg a))
  have hsplit_rf : ∫ r in Set.Ioc (0 : ℝ) (b : ℝ), gradient φ (X r.toNNReal ω) ∂μA =
      (∫ r in Set.Ioc (0 : ℝ) (a : ℝ), gradient φ (X r.toNNReal ω) ∂μA) +
        ∫ r in Set.Ioc (a : ℝ) (b : ℝ), gradient φ (X r.toNNReal ω) ∂μA := by
    have hu_eq : Set.Ioc (0 : ℝ) (b : ℝ) = Set.Ioc (0 : ℝ) (a : ℝ) ∪ Set.Ioc (a : ℝ) (b : ℝ) :=
      (Set.Ioc_union_Ioc_eq_Ioc (NNReal.coe_nonneg a) (NNReal.coe_le_coe.mpr hab)).symm
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) (a : ℝ)) (Set.Ioc (a : ℝ) (b : ℝ)) :=
      Set.disjoint_left.mpr fun x h1 h2 ↦ absurd (h1.2.trans_lt h2.1) (lt_irrefl x)
    rw [hu_eq, setIntegral_union hdisj measurableSet_Ioc hint_rf_a hint_rf_ab]
  have hX_eq : X b ω - X a ω =
      (∫ r in Set.Ioc (a : ℝ) (b : ℝ), (3 : ℝ) • X r.toNNReal ω) + (I_N b ω - I_N a ω) +
        ∫ r in Set.Ioc (a : ℝ) (b : ℝ), gradient φ (X r.toNNReal ω) ∂μA := by
    rw [hSDE_b.2.2, hSDE_a.2.2, hIW a, hIW b, hIW 0, hsplit_dr, hsplit_rf]
    simp only [sub_self, add_zero]
    abel
  have hX0_eq : (X b ω - X a ω).ofLp 0 = 12 / 5 +
      (∫ r in Set.Ioc (a : ℝ) (b : ℝ), gradient φ (X r.toNNReal ω) ∂μA).ofLp 0 := by
    have hproj := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0).integral_comp_comm hint_dr_ab
    have h0 : (∫ r in Set.Ioc (a : ℝ) (b : ℝ), (3 : ℝ) • X r.toNNReal ω).ofLp 0 =
        ∫ r in Set.Ioc (a : ℝ) (b : ℝ), (3 : ℝ) * (X r.toNNReal ω).ofLp 0 := by
      simpa [PiLp.smul_apply, smul_eq_mul] using hproj.symm
    rw [hX_eq, PiLp.add_apply, PiLp.add_apply, h0, hIN_diff_0]
    ring
  have hA_diff_lt : |A b ω - A a ω| < 1 / (10 * M₁) := by
    have hdist_ab : dist b a < δ := by
      rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab)), hba_real]
      exact hn_pow.trans_le (min_le_left _ _)
    simpa [Real.dist_eq] using hδ b hb_mem a ha_mem hdist_ab
  have hStieltjes_bound :
      ‖∫ r in Set.Ioc (a : ℝ) (b : ℝ), gradient φ (X r.toNNReal ω) ∂μA‖ ≤ 1 / 10 := by
    have h1 := stieltjes_norm_integral_le' (X := fun u ↦ X u ω) hM₁_bound (le_of_lt one_pos)
      hA0 hA_mono hA_rc bot_le hab hb_le1 hSDE_b.2.1
    have h2 : M₁ * (A b ω - A a ω) ≤ M₁ * (1 / (10 * M₁)) :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans hA_diff_lt.le) hM₁_pos.le
    have h3 : M₁ * (1 / (10 * M₁)) = 1 / 10 := by field_simp [hM₁_pos.ne']
    exact h1.trans (h2.trans_eq h3)
  have hStieltjes_0 :
      |(∫ r in Set.Ioc (a : ℝ) (b : ℝ), gradient φ (X r.toNNReal ω) ∂μA).ofLp 0| ≤ 1 / 10 :=
    ((Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le _ 0)).trans hStieltjes_bound
  have hXa_norm : ‖X a ω‖ ≤ 1 := by
    have ha_cl := hX_ball_ω a ha_mem
    rw [closure_ball 0 one_ne_zero, mem_closedBall_zero_iff] at ha_cl
    exact ha_cl
  have hXb_norm : ‖X b ω‖ ≤ 1 := by
    have hb_cl := hX_ball_ω b hb_mem
    rw [closure_ball 0 one_ne_zero, mem_closedBall_zero_iff] at hb_cl
    exact hb_cl
  have hX0_le : |(X b ω - X a ω).ofLp 0| ≤ 2 :=
    ((Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le _ 0)).trans
      ((norm_sub_le (X b ω) (X a ω)).trans (by linarith))
  have hlo : 23 / 10 ≤ (X b ω - X a ω).ofLp 0 := by
    have hneg := (abs_le.mp hStieltjes_0).1
    linarith
  linarith [(abs_le.mp hX0_le).2]

end LinearJumpBall

end Papers.arxiv_2606_18433

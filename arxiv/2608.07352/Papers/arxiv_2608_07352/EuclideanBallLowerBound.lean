module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hadley Black, Geelon So, "Learning
   Nearest-Neighbor Maps from Adaptive Queries", arXiv:2608.07352,
   https://arxiv.org/abs/2608.07352. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_07352.SegmentLowerBound
public import Papers.arxiv_2608_07352.SphericalCap

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Additive Lower Bound in the Euclidean Unit Ball

This module proves Theorem `thm:lower-bound-ball` (Section 3.1 of arXiv:2608.07352) and the
closed unit-ball half of Theorem `thm:lower-bound-nice-domains`:

* `nearestOfFin`: a canonical, explicitly measurable nearest-point selector over a nonempty finite
  tuple of points in any normed space (shared with `EuclideanConeLowerBound`).
* `lower_bound_ball_exp`: for every $d \ge 2$, $n \ge 2$, and $p > 0$, any measurable randomized
  adaptive algorithm that recovers every $n$-point hidden set in the closed $\ell_2$-unit ball
  $\overline{B}_2^d$ with probability at least $p$ makes at least
  $(p / c_{1/2}) \cdot (4/3)^{d/2}$ queries.
* `lower_bound_ball` (Theorem `thm:lower-bound-ball`): the $n = 2$ specialization yielding
  $\Omega((4/3)^{d/2})$ queries.
* `lower_bound_nice_ball` (Theorem `thm:lower-bound-nice-domains`, bullet 1): combining
  `lower_bound_ball_exp`, `two_rpow_02075_le_four_thirds_rpow`, and `segment_lower_bound_inner`
  gives $\Omega(n + 2^{0.2075 d})$ queries for every $d \ge 2$ and $n \ge 2$.
-/

public section

open MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2608_07352

/-! ### Measurable Nearest-Point Selector Over Finite Tuples -/

section NearestOfFin

/-- Explicitly recursive nearest-point selector over a nonempty finite tuple `pts : Fin m → E`. -/
noncomputable def nearestOfFin {E : Type*} [NormedAddCommGroup E] :
    ∀ {m : ℕ}, 0 < m → (Fin m → E) → E → E
  | 0, hm, _, _ => absurd hm (Nat.lt_irrefl 0)
  | 1, _, pts, _ => pts 0
  | m + 2, _, pts, q =>
    let best := nearestOfFin (Nat.succ_pos m) (fun i : Fin (m + 1) ↦ pts i.castSucc) q
    if ‖q - pts (Fin.last (m + 1))‖ < ‖q - best‖ then pts (Fin.last (m + 1)) else best

theorem nearestOfFin_mem {E : Type*} [NormedAddCommGroup E] :
    ∀ {m : ℕ} (hm : 0 < m) (pts : Fin m → E) (q : E), nearestOfFin hm pts q ∈ Set.range pts
  | 0, hm, _, _ => absurd hm (Nat.lt_irrefl 0)
  | 1, _, pts, _ => ⟨0, rfl⟩
  | m + 2, _, pts, q => by
    dsimp only [nearestOfFin]
    split_ifs
    · exact ⟨Fin.last (m + 1), rfl⟩
    · obtain ⟨i, hi⟩ := nearestOfFin_mem (Nat.succ_pos m) (fun j ↦ pts j.castSucc) q
      exact ⟨i.castSucc, hi⟩

theorem nearestOfFin_le {E : Type*} [NormedAddCommGroup E] :
    ∀ {m : ℕ} (hm : 0 < m) (pts : Fin m → E) (q : E) (i : Fin m),
      ‖q - nearestOfFin hm pts q‖ ≤ ‖q - pts i‖
  | 0, hm, _, _, _ => absurd hm (Nat.lt_irrefl 0)
  | 1, _, pts, q, i => by
    fin_cases i
    exact le_rfl
  | m + 2, _, pts, q, i => by
    dsimp only [nearestOfFin]
    set best := nearestOfFin (Nat.succ_pos m) (fun j : Fin (m + 1) ↦ pts j.castSucc) q
    have ih : ∀ j : Fin (m + 1), ‖q - best‖ ≤ ‖q - pts j.castSucc‖ :=
      fun j ↦ nearestOfFin_le (Nat.succ_pos m) (fun k ↦ pts k.castSucc) q j
    split_ifs with hlt
    · refine Fin.lastCases le_rfl (fun j ↦ hlt.le.trans (ih j)) i
    · refine Fin.lastCases (le_of_not_gt hlt) (fun j ↦ ih j) i

theorem measurable_nearestOfFin {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] :
    ∀ {m : ℕ} (hm : 0 < m) (pts : Fin m → E), Measurable (nearestOfFin hm pts)
  | 0, hm, _ => absurd hm (Nat.lt_irrefl 0)
  | 1, _, _ => measurable_const
  | m + 2, _, pts => by
    have ih : Measurable (nearestOfFin (Nat.succ_pos m) (fun j : Fin (m + 1) ↦ pts j.castSucc)) :=
      measurable_nearestOfFin (Nat.succ_pos m) (fun j ↦ pts j.castSucc)
    have hset : MeasurableSet {q : E | ‖q - pts (Fin.last (m + 1))‖ <
        ‖q - nearestOfFin (Nat.succ_pos m) (fun j : Fin (m + 1) ↦ pts j.castSucc) q‖} :=
      measurableSet_lt (continuous_id.sub continuous_const).norm.measurable
        ((measurable_id.sub ih).norm)
    exact Measurable.ite hset measurable_const ih

end NearestOfFin

/-! ### Exponential Lower Bound in the Closed Euclidean Unit Ball -/

section BallLowerBound

/-- **Unified Exponential Ball Lower Bound** (for all `d ≥ 2`, `n ≥ 2`, `p > 0`):
any measurable randomized adaptive algorithm recovering every `n`-point hidden set in the closed
unit Euclidean ball `closedBall 0 1 ⊆ ℝ^d` with probability at least `p` in `M` queries satisfies
`(p / sphericalCapConst (1 / 2)) * (4 / 3) ^ (d / 2) ≤ M`. -/
theorem lower_bound_ball_exp {d n : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n) {p : ℝ}
    {Ω : Type*} [MeasurableSpace Ω]
    (R : RandomizedQueryAlg Ω (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
      (EuclideanSpace ℝ (Fin d)) (FinSeq (EuclideanSpace ℝ (Fin d))))
    (M : ℕ) (hR : R.IsMeasurable)
    (hrec : ∀ (H : Set (EuclideanSpace ℝ (Fin d)))
      (o : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 → EuclideanSpace ℝ (Fin d)),
      H ⊆ closedBall 0 1 → H.Finite → H.ncard = n →
      IsNearestNeighborMap (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) H o →
      R.QueryBound o M ∧
      ENNReal.ofReal p ≤ R.prob {ω | ∃ out : FinSeq (EuclideanSpace ℝ (Fin d)),
        (R.alg ω).Outputs o out ∧ out.toSet = H}) :
    (p / sphericalCapConst (1 / 2)) * ((4 : ℝ) / 3) ^ ((d : ℝ) / 2) ≤ (M : ℝ) := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  let K : Set E := closedBall (0 : E) 1
  have _ : IsProbabilityMeasure R.prob := R.isProbabilityMeasure
  have _ : Nontrivial E := by
    have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr hd
    exact inferInstance
  let ν : Measure (sphere (0 : E) 1) := TauCeti.Probability.uniformSphereMeasure E
  have _ : IsProbabilityMeasure ν := TauCeti.Probability.isProbabilityMeasure_uniformSphereMeasure
  have hfinrank : Module.finrank ℝ E = d := finrank_euclideanSpace_fin
  have hAtomless : ∀ a : sphere (0 : E) 1, ν {a} = 0 := fun a ↦
    uniformSphereMeasure_singleton_eq_zero (hfinrank.symm ▸ hd) a
  -- Construct `n - 1` fixed points `fixPts` in `ball 0 (1/4)` with `fixPts 0 = 0`, plus 1 random
  -- unit vector `u 0 ∈ sphere 0 1`.
  let e₀ : E := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).1 ⟨0, by omega⟩
  have he₀_ne : e₀ ≠ 0 := by intro h; rw [h, norm_zero] at he₀_norm; norm_num at he₀_norm
  let mFix : ℕ := n - 1
  have hmFix_pos : 0 < mFix := by omega
  let fixPts : Fin mFix → E := fun j ↦ ((j.val : ℝ) / (4 * (n : ℝ))) • e₀
  have hfix_norm : ∀ j : Fin mFix, ‖fixPts j‖ < 1 / 4 := fun j ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hj_lt : (j.val : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : j.val < n)
    dsimp only [fixPts]
    rw [norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * (n : ℝ))]
    linarith
  have hfix_zero : fixPts ⟨0, hmFix_pos⟩ = 0 := by simp [fixPts]
  have hfix_inj : Function.Injective fixPts := fun j₁ j₂ h ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have h1 := smul_left_injective ℝ he₀_ne h
    have h2 : (j₁.val : ℝ) = (j₂.val : ℝ) := by
      have := (div_left_inj₀ (by positivity : (4 * (n : ℝ)) ≠ 0)).mp h1
      exact this
    exact Fin.ext (by exact_mod_cast h2)
  let Hseq : (Fin 1 → sphere (0 : E) 1) → FinSeq E := fun u ↦
    FinSeq.append ⟨mFix, fixPts⟩ (FinSeq.singleton (u 0 : E))
  have hH_toSet : ∀ u : Fin 1 → sphere (0 : E) 1,
      (Hseq u).toSet = Set.range fixPts ∪ {(u 0 : E)} := fun u ↦ by
    ext x
    rw [show (Hseq u).toSet = (FinSeq.append ⟨mFix, fixPts⟩ (FinSeq.singleton (u 0 : E))).toSet
      from rfl, FinSeq.mem_toSet_append, FinSeq.toSet_singleton]
    simp only [FinSeq.mem_toSet_iff, mem_union, mem_range, mem_singleton_iff]
  have hH_sub : ∀ u : Fin 1 → sphere (0 : E) 1, (Hseq u).toSet ⊆ K := fun u x hx ↦ by
    rw [hH_toSet] at hx
    rcases hx with ⟨j, rfl⟩ | rfl
    · rw [mem_closedBall_zero_iff]
      linarith [hfix_norm j]
    · exact sphere_subset_closedBall (u 0).property
  have hH_card : ∀ u : Fin 1 → sphere (0 : E) 1, (Hseq u).toSet.ncard = n := fun u ↦ by
    rw [hH_toSet]
    have hnotmem : (u 0 : E) ∉ Set.range fixPts := by
      rintro ⟨j, hj⟩
      have h1 := hfix_norm j
      have h2 : ‖(u 0 : E)‖ = 1 := mem_sphere_zero_iff_norm.mp (u 0).property
      rw [hj] at h1
      linarith
    rw [Set.union_singleton, Set.ncard_insert_of_notMem hnotmem (Set.finite_range _),
      Set.ncard_range_of_injective hfix_inj, Nat.card_fin]
    omega
  -- Block oracle (with `k = 1` block).
  let baseOracle : K → E := fun q ↦ nearestOfFin hmFix_pos fixPts (q : E)
  let blockOf : K → Option (Fin 1) := fun _ ↦ some 0
  let Hits : Fin 1 → K → sphere (0 : E) 1 → Prop := fun _ q a ↦
    ‖(q : E) - (a : E)‖ < ‖(q : E) - baseOracle q‖
  let hitAns : Fin 1 → sphere (0 : E) 1 → E := fun _ a ↦ (a : E)
  let o : (Fin 1 → sphere (0 : E) 1) → K → E := blockOracle baseOracle blockOf Hits hitAns
  have ho_nn : ∀ u : Fin 1 → sphere (0 : E) 1, IsNearestNeighborMap K (Hseq u).toSet (o u) := by
    intro u
    refine isNearestNeighborMap_iff_norm.mpr fun q ↦ ?_
    by_cases hhit : Hits 0 q (u 0)
    · have hoq : o u q = (u 0 : E) := by simp [o, blockOracle_eq, blockOf, hhit, hitAns]
      rw [hoq]
      refine ⟨by rw [hH_toSet]; exact Or.inr rfl, fun h hh ↦ ?_⟩
      rw [hH_toSet] at hh
      rcases hh with ⟨j, rfl⟩ | rfl
      · exact hhit.le.trans (nearestOfFin_le hmFix_pos fixPts (q : E) j)
      · exact le_rfl
    · have hoq : o u q = baseOracle q := by simp [o, blockOracle_eq, blockOf, hhit]
      rw [hoq]
      refine ⟨by rw [hH_toSet]; exact Or.inl (nearestOfFin_mem hmFix_pos fixPts (q : E)),
        fun h hh ↦ ?_⟩
      rw [hH_toSet] at hh
      rcases hh with ⟨j, rfl⟩ | rfl
      · exact nearestOfFin_le hmFix_pos fixPts (q : E) j
      · exact le_of_not_gt hhit
  -- Measurability of `baseOracle`, `Hits`, `o`, and `Hseq`.
  have hbase_meas : Measurable baseOracle :=
    (measurable_nearestOfFin hmFix_pos fixPts).comp measurable_subtype_coe
  have hHits_meas : ∀ i : Fin 1,
      MeasurableSet {z : K × sphere (0 : E) 1 | Hits i z.1 z.2} := fun _ ↦
    measurableSet_lt
      (((measurable_subtype_coe.comp measurable_fst).sub
        (measurable_subtype_coe.comp measurable_snd)).norm)
      (((measurable_subtype_coe.comp measurable_fst).sub (hbase_meas.comp measurable_fst)).norm)
  have hHit_slice_meas : ∀ (i : Fin 1) (q : K), blockOf q = some i →
      MeasurableSet {a : sphere (0 : E) 1 | Hits i q a} := fun _ q _ ↦
    measurableSet_lt ((measurable_const.sub measurable_subtype_coe).norm) measurable_const
  have ho_meas : Measurable (Function.uncurry o) := by
    have hm : Measurable fun z : (Fin 1 → sphere (0 : E) 1) × K ↦ (z.2, z.1 0) :=
      measurable_snd.prodMk ((measurable_pi_apply (0 : Fin 1)).comp measurable_fst)
    have hcond : MeasurableSet {z : (Fin 1 → sphere (0 : E) 1) × K | Hits 0 z.2 (z.1 0)} :=
      hm (hHits_meas 0)
    have heq : Function.uncurry o = fun z ↦
        if Hits 0 z.2 (z.1 0) then ((z.1 0 : sphere (0 : E) 1) : E) else baseOracle z.2 := by
      funext ⟨u, q⟩
      simp [Function.uncurry, o, blockOracle_eq, blockOf, hitAns]
    rw [heq]
    exact Measurable.ite hcond
      (measurable_subtype_coe.comp ((measurable_pi_apply 0).comp measurable_fst))
      (hbase_meas.comp measurable_snd)
  have hHseq_meas : Measurable Hseq := by
    have hsing : Measurable fun u : Fin 1 → sphere (0 : E) 1 ↦ FinSeq.singleton (u 0 : E) := by
      have hmk : Measurable fun f : Fin 1 → E ↦ (⟨1, f⟩ : FinSeq E) :=
        fun _ hs ↦ MeasurableSpace.measurableSet_iInf.mp hs 1
      exact hmk.comp (Measurable.of_eval fun _ ↦
        measurable_subtype_coe.comp (measurable_pi_apply 0))
    exact FinSeq.measurable_append.comp (measurable_const.prodMk hsing)
  -- Spherical cap probability bound `p_cap := c_{1/2} * (3/4)^(d/2)`.
  set pCap : ℝ := sphericalCapConst (1 / 2) * ((3 : ℝ) / 4) ^ ((d : ℝ) / 2)
  have hpCap_pos : 0 < pCap := by
    have hc := sphericalCapConst_pos (by norm_num : (0 : ℝ) < 1 / 2)
    positivity
  have hHitProb : ∀ (i : Fin 1) (q : K), blockOf q = some i →
      ν {a : sphere (0 : E) 1 | Hits i q a} ≤ ENNReal.ofReal pCap := by
    intro _ q _
    by_cases hq0 : (q : E) = 0
    · have hemp : {a : sphere (0 : E) 1 | Hits 0 q a} = ∅ := by
        ext a
        simp only [mem_ofPred_eq, Hits, mem_empty_iff_false, iff_false, not_lt]
        have hle0 : ‖(q : E) - baseOracle q‖ ≤ ‖(q : E) - fixPts ⟨0, hmFix_pos⟩‖ :=
          nearestOfFin_le hmFix_pos fixPts (q : E) ⟨0, hmFix_pos⟩
        rw [hq0, hfix_zero, sub_zero, norm_zero, zero_sub, norm_neg] at hle0
        simp only [hq0, zero_sub, norm_neg]
        have ha1 : ‖(a : E)‖ = 1 := mem_sphere_zero_iff_norm.mp a.property
        linarith
      rw [hemp, measure_empty]
      exact zero_le
    · have hqnorm_le : ‖(q : E)‖ ≤ 1 := mem_closedBall_zero_iff.mp q.property
      have hqnorm_pos : 0 < ‖(q : E)‖ := norm_pos_iff.mpr hq0
      have hsub : {a : sphere (0 : E) 1 | Hits 0 q a} ⊆
          {a : sphere (0 : E) 1 | (1 / 2 : ℝ) ≤ ⟪(a : E), (q : E)⟫ / ‖(q : E)‖} := by
        intro a ha
        have hle0 : ‖(q : E) - baseOracle q‖ ≤ ‖(q : E)‖ := by
          have := nearestOfFin_le hmFix_pos fixPts (q : E) ⟨0, hmFix_pos⟩
          rwa [hfix_zero, sub_zero] at this
        have hlt : ‖(q : E) - (a : E)‖ < ‖(q : E)‖ := lt_of_lt_of_le ha hle0
        have hsq : ‖(q : E) - (a : E)‖ ^ 2 < ‖(q : E)‖ ^ 2 :=
          sq_lt_sq' (by linarith [norm_nonneg ((q : E) - (a : E))]) hlt
        rw [norm_sub_sq_real] at hsq
        have ha1 : ‖(a : E)‖ = 1 := mem_sphere_zero_iff_norm.mp a.property
        rw [ha1, one_pow] at hsq
        have hinner : (1 / 2 : ℝ) < ⟪(a : E), (q : E)⟫ := by
          rw [real_inner_comm]
          linarith
        change (1 / 2 : ℝ) ≤ ⟪(a : E), (q : E)⟫ / ‖(q : E)‖
        rw [le_div_iff₀ hqnorm_pos]
        nlinarith
      have hcap := spherical_cap_uniform_bound hd (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (1 / 2 : ℝ) ≤ 1) hq0
      have hsqrt_le : Real.sqrt (1 / (d : ℝ)) ≤ 1 := by
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
        have hdiv : 1 / (d : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hd1
        calc
          Real.sqrt (1 / (d : ℝ)) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hdiv
          _ = 1 := Real.sqrt_one
      have hcap' :
          (ν {a : sphere (0 : E) 1 | (1 / 2 : ℝ) ≤ ⟪(a : E), (q : E)⟫ / ‖(q : E)‖}).toReal ≤
            pCap := by
        have h34 : (1 : ℝ) - (1 / 2 : ℝ) ^ 2 = 3 / 4 := by norm_num
        rw [h34] at hcap
        have hc_nonneg : 0 ≤ sphericalCapConst (1 / 2) :=
          (sphericalCapConst_pos (by norm_num)).le
        calc
          (ν {a : sphere (0 : E) 1 | (1 / 2 : ℝ) ≤ ⟪(a : E), (q : E)⟫ / ‖(q : E)‖}).toReal
              ≤ sphericalCapConst (1 / 2) * Real.sqrt (1 / (d : ℝ)) *
                  ((3 : ℝ) / 4) ^ ((d : ℝ) / 2) := hcap
          _ ≤ sphericalCapConst (1 / 2) * 1 * ((3 : ℝ) / 4) ^ ((d : ℝ) / 2) := by
                gcongr
          _ = pCap := by dsimp only [pCap]; ring
      calc
        ν {a : sphere (0 : E) 1 | Hits 0 q a}
            ≤ ν {a : sphere (0 : E) 1 | (1 / 2 : ℝ) ≤ ⟪(a : E), (q : E)⟫ / ‖(q : E)‖} :=
              measure_mono hsub
        _ = ENNReal.ofReal
              (ν {a : sphere (0 : E) 1 | (1 / 2 : ℝ) ≤ ⟪(a : E), (q : E)⟫ / ‖(q : E)‖}).toReal :=
              (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
        _ ≤ ENNReal.ofReal pCap := ENNReal.ofReal_le_ofReal hcap'
  -- Apply Yao's minimax principle + `pascal_hitAll_bound` + `neverHit_recovery_measure_zero`.
  have hrec_u : ∀ u : Fin 1 → sphere (0 : E) 1, R.QueryBound (o u) M ∧
      ENNReal.ofReal p ≤ R.prob {ω | ∃ out : FinSeq E,
        (R.alg ω).Outputs (o u) out ∧ out.toSet = (Hseq u).toSet} := fun u ↦
    hrec (Hseq u).toSet (o u) (hH_sub u) (Hseq u).toSet_finite (hH_card u) (ho_nn u)
  let S : Set (Ω × (Fin 1 → sphere (0 : E) 1)) := {z | ∃ out : FinSeq E,
    (R.alg z.1).Outputs (o z.2) out ∧ out.toSet = (Hseq z.2).toSet}
  have hS_meas : MeasurableSet S :=
    measurableSet_recovery_param R hR ho_meas hHseq_meas (fun u ↦ (hrec_u u).1)
  have hdet : ∀ ω : Ω,
      Measure.pi (fun _ : Fin 1 ↦ ν) {u : Fin 1 → sphere (0 : E) 1 | (ω, u) ∈ S} ≤
        ENNReal.ofReal ((M : ℝ) * pCap) := by
    intro ω
    have hstep_meas : Measurable (R.alg ω).step := by
      rw [RandomizedQueryAlg.alg_step]
      exact (RandomizedQueryAlg.isMeasurable_iff.mp hR).comp
        (measurable_const.prodMk measurable_id)
    have hblk_meas : ∀ i : Fin 1, MeasurableSet {q : K | blockOf q = some i} := fun i ↦ by
      fin_cases i; simp [blockOf]
    have hhitAns_meas : ∀ i : Fin 1, Measurable (hitAns i) := fun _ ↦ measurable_subtype_coe
    obtain ⟨hHitAll_meas, hNotMem_meas⟩ :=
      measurable_hitAll_and_notMem hstep_meas hbase_meas hblk_meas hHits_meas hhitAns_meas
    set Eω := {u : Fin 1 → sphere (0 : E) 1 | (ω, u) ∈ S}
    set HitAll := {u : Fin 1 → sphere (0 : E) 1 |
      Finset.univ ⊆ simHitSet (R.alg ω) baseOracle blockOf Hits hitAns u M initSimState}
    have hEω_meas : MeasurableSet Eω := hS_meas.preimage (measurable_const.prodMk measurable_id)
    have hHitAll_m : MeasurableSet HitAll := by
      have h := hHitAll_meas M ∅ (fun _ ↦ ⟨e₀, by simp [he₀_norm]⟩) initSimState
      simpa only [Finset.compl_empty, mergeBlocks_empty] using h
    have hnever : Measure.pi (fun _ : Fin 1 ↦ ν) (Eω \ HitAll) = 0 := by
      refine neverHit_recovery_measure_zero ν hAtomless (R.alg ω) baseOracle blockOf Hits hitAns
        (fun _ a ↦ (a : E)) (fun _ ↦ Subtype.val_injective) M (hEω_meas.diff hHitAll_m) ?_
        (hNotMem_meas M)
      intro u ⟨huE, huNot⟩
      obtain ⟨out, hout, hset⟩ := huE
      have hqb := (RandomizedQueryAlg.queryBound_iff.mp (hrec_u u).1) ω
      have hfin := finalOutput_simRun_eq_some_of_outputs hqb hout
      refine ⟨⟨out, hfin, fun i ↦ ?_⟩, huNot⟩
      fin_cases i
      rw [hset, hH_toSet]
      exact Or.inr rfl
    have hpascal := pascal_hitAll_bound ν (R.alg ω) baseOracle blockOf Hits hitAns hpCap_pos.le
      hHit_slice_meas hHitProb hHitAll_meas M ∅ (fun _ ↦ ⟨e₀, by simp [he₀_norm]⟩) initSimState
    simp only [Finset.compl_empty, Finset.card_empty, Nat.sub_zero, mergeBlocks_empty,
      Nat.choose_one_right, pow_one] at hpascal
    have hsub : Eω ⊆ HitAll ∪ (Eω \ HitAll) := fun u hu ↦ by
      by_cases h : u ∈ HitAll
      · exact Or.inl h
      · exact Or.inr ⟨hu, h⟩
    calc
      Measure.pi (fun _ : Fin 1 ↦ ν) Eω
          ≤ Measure.pi (fun _ : Fin 1 ↦ ν) (HitAll ∪ (Eω \ HitAll)) := measure_mono hsub
      _ ≤ Measure.pi (fun _ : Fin 1 ↦ ν) HitAll + Measure.pi (fun _ : Fin 1 ↦ ν) (Eω \ HitAll) :=
            measure_union_le _ _
      _ = Measure.pi (fun _ : Fin 1 ↦ ν) HitAll := by rw [hnever, add_zero]
      _ ≤ ENNReal.ofReal ((M : ℝ) * pCap) := hpascal
  have hyao := yao_lower_bound (P := R.prob) (μ := Measure.pi fun _ : Fin 1 ↦ ν)
    hS_meas (fun u ↦ (hrec_u u).2) hdet
  have hp_le : p ≤ (M : ℝ) * pCap :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hyao
  have hc_pos : 0 < sphericalCapConst (1 / 2) := sphericalCapConst_pos (by norm_num)
  have hprod_one : ((3 : ℝ) / 4) ^ ((d : ℝ) / 2) * ((4 : ℝ) / 3) ^ ((d : ℝ) / 2) = 1 := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]
    norm_num
  have hmul := mul_le_mul_of_nonneg_right hp_le
    (by positivity : (0 : ℝ) ≤ ((4 : ℝ) / 3) ^ ((d : ℝ) / 2))
  have hrhs : (M : ℝ) * pCap * ((4 : ℝ) / 3) ^ ((d : ℝ) / 2) =
      (M : ℝ) * sphericalCapConst (1 / 2) := by
    dsimp only [pCap]
    calc
      (M : ℝ) * (sphericalCapConst (1 / 2) * ((3 : ℝ) / 4) ^ ((d : ℝ) / 2)) *
          ((4 : ℝ) / 3) ^ ((d : ℝ) / 2)
          = (M : ℝ) * sphericalCapConst (1 / 2) *
              (((3 : ℝ) / 4) ^ ((d : ℝ) / 2) * ((4 : ℝ) / 3) ^ ((d : ℝ) / 2)) := by ring
      _ = (M : ℝ) * sphericalCapConst (1 / 2) := by rw [hprod_one, mul_one]
  rw [hrhs] at hmul
  rw [div_mul_eq_mul_div, div_le_iff₀ hc_pos]
  exact hmul

/-- **Theorem `thm:lower-bound-ball` (Lower Bound in the Ball, Section 3.1)**:
For every `p ∈ (0, 1]`, there exists a constant `c > 0` (depending only on `p`) such that for every
dimension `d ≥ 2`, every measurable randomized adaptive algorithm that recovers every `2`-point
hidden set in the closed unit Euclidean ball with probability at least `p` in `M` queries satisfies
`c * (4 / 3) ^ (d / 2) ≤ M`. -/
theorem lower_bound_ball {p : ℝ} (hp : 0 < p) :
    ∃ c > (0 : ℝ), ∀ (d : ℕ), 2 ≤ d →
      ∀ {Ω : Type*} [MeasurableSpace Ω]
        (R : RandomizedQueryAlg Ω (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
          (EuclideanSpace ℝ (Fin d)) (FinSeq (EuclideanSpace ℝ (Fin d))))
        (M : ℕ),
        R.IsMeasurable →
        (∀ (H : Set (EuclideanSpace ℝ (Fin d)))
          (o : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 → EuclideanSpace ℝ (Fin d)),
          H ⊆ closedBall 0 1 → H.Finite → H.ncard = 2 →
          IsNearestNeighborMap (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) H o →
          R.QueryBound o M ∧
          ENNReal.ofReal p ≤ R.prob {ω | ∃ out : FinSeq (EuclideanSpace ℝ (Fin d)),
            (R.alg ω).Outputs o out ∧ out.toSet = H}) →
        c * ((4 : ℝ) / 3) ^ ((d : ℝ) / 2) ≤ (M : ℝ) := by
  refine ⟨p / sphericalCapConst (1 / 2), div_pos hp (sphericalCapConst_pos (by norm_num)),
    fun d hd Ω _ R M hR hrec ↦ lower_bound_ball_exp hd le_rfl R M hR hrec⟩

/-- **Theorem `thm:lower-bound-nice-domains` (Bullet 1 — Closed Unit Euclidean Ball)**:
There exists a universal constant `c > 0` such that for every `d ≥ 2` and `n ≥ 2`, every measurable
randomized adaptive algorithm that recovers every `n`-point hidden set in the closed unit Euclidean
ball with probability at least `1 / 10` in `M` queries satisfies
`c * (n + 2 ^ (0.2075 * d)) ≤ M`. -/
theorem lower_bound_nice_ball :
    ∃ c > (0 : ℝ), ∀ (d n : ℕ), 2 ≤ d → 2 ≤ n →
      ∀ {Ω : Type*} [MeasurableSpace Ω]
        (R : RandomizedQueryAlg Ω (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
          (EuclideanSpace ℝ (Fin d)) (FinSeq (EuclideanSpace ℝ (Fin d))))
        (M : ℕ),
        R.IsMeasurable →
        (∀ (H : Set (EuclideanSpace ℝ (Fin d)))
          (o : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 → EuclideanSpace ℝ (Fin d)),
          H ⊆ closedBall 0 1 → H.Finite → H.ncard = n →
          IsNearestNeighborMap (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) H o →
          R.QueryBound o M ∧
          ENNReal.ofReal (1 / 10 : ℝ) ≤ R.prob {ω | ∃ out : FinSeq (EuclideanSpace ℝ (Fin d)),
            (R.alg ω).Outputs o out ∧ out.toSet = H}) →
        c * ((n : ℝ) + (2 : ℝ) ^ ((0.2075 : ℝ) * (d : ℝ))) ≤ (M : ℝ) := by
  let cExp : ℝ := (1 / 10 : ℝ) / sphericalCapConst (1 / 2)
  have hcExp : 0 < cExp := div_pos (by norm_num) (sphericalCapConst_pos (by norm_num))
  refine ⟨min (1 / 8 : ℝ) (cExp / 2), lt_min (by norm_num) (by positivity),
    fun d n hd hn Ω _ R M hR hrec ↦ ?_⟩
  have hexp1 := lower_bound_ball_exp hd hn R M hR hrec
  have hexp2 : cExp * (2 : ℝ) ^ ((0.2075 : ℝ) * (d : ℝ)) ≤ (M : ℝ) :=
    (mul_le_mul_of_nonneg_left (two_rpow_02075_le_four_thirds_rpow d) hcExp.le).trans hexp1
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_ne : e₀ ≠ 0 := by intro h; rw [h, norm_zero] at he₀_norm; norm_num at he₀_norm
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (0 : EuclideanSpace ℝ (Fin d)) + t • e₀ ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    intro t ht
    rw [zero_add, mem_closedBall_zero_iff, norm_smul, he₀_norm, mul_one, Real.norm_eq_abs,
      abs_of_nonneg ht.1]
    exact ht.2
  have hlin := segment_lower_bound_inner he₀_ne zero_lt_one hseg
    (by norm_num : (0 : ℝ) < 1 / 10) hn R M hR hrec
  have h1 : min (1 / 8 : ℝ) (cExp / 2) ≤ 1 / 8 := min_le_left _ _
  have h2 : min (1 / 8 : ℝ) (cExp / 2) ≤ cExp / 2 := min_le_right _ _
  have hpow_pos : (0 : ℝ) ≤ (2 : ℝ) ^ ((0.2075 : ℝ) * (d : ℝ)) := by positivity
  have hn_pos : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  calc
    min (1 / 8 : ℝ) (cExp / 2) * ((n : ℝ) + (2 : ℝ) ^ ((0.2075 : ℝ) * (d : ℝ)))
        = min (1 / 8 : ℝ) (cExp / 2) * (n : ℝ) +
            min (1 / 8 : ℝ) (cExp / 2) * (2 : ℝ) ^ ((0.2075 : ℝ) * (d : ℝ)) := by ring
    _ ≤ (1 / 8 : ℝ) * (n : ℝ) + (cExp / 2) * (2 : ℝ) ^ ((0.2075 : ℝ) * (d : ℝ)) :=
          add_le_add (mul_le_mul_of_nonneg_right h1 hn_pos) (mul_le_mul_of_nonneg_right h2 hpow_pos)
    _ ≤ (M : ℝ) / 2 + (M : ℝ) / 2 := by linarith
    _ = (M : ℝ) := by ring

end BallLowerBound

end Papers.arxiv_2608_07352

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Yue, "Linear hereditary
   quasirandomness", arXiv:2610.39317, https://arxiv.org/abs/2610.39317. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_39317.InducedPatterns
public import Papers.arxiv_2610_39317.Polarization

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Star Expansions and Centered Degree Bounds

Exact one-root and two-root star expansion identities for centered graphon perturbations
`U = W - p`, degree-polynomial coercivity, and elementary `L¹` / `L²` / cut-norm bounds on the
centered degree deviation `a = T_U 1`, from Section 5 of Jun Yue's *"Linear hereditary
quasirandomness"* (`arXiv:2610.39317`).

## Main declarations

* `Papers.«arxiv-2610.39317».starCount`, `Papers.«arxiv-2610.39317».twoStarRatio`,
  `Papers.«arxiv-2610.39317».starDegreePoly`, `Papers.«arxiv-2610.39317».isStarEdges`: Star
  counts `s_k`, two-star ratio `κ = s_2 / (m p)`, degree polynomial `Φ_H(t)`, and star edge-set
  predicate.
* `Papers.«arxiv-2610.39317».starDegreePoly_coercive`,
  `Papers.«arxiv-2610.39317».abasic_bounds`: Coercivity `2 p^{m-1} t^2 ≤ t Φ_H(t)` for `t ≥ -p`
  and elementary centered degree bounds.
* `Papers.«arxiv-2610.39317».edgeFinset_fromEdgeSet_subset`,
  `Papers.«arxiv-2610.39317».fromEdgeSet_le_of_subset`,
  `Papers.«arxiv-2610.39317».isStarEdges_iff_isStarWithIsolated`: Spanning-subgraph bridge lemmas
  for `SimpleGraph.fromEdgeSet`.
* `Papers.«arxiv-2610.39317».star_one_root_identity`,
  `Papers.«arxiv-2610.39317».star_two_root_identity`: Exact one-root and two-root star expansion
  identities and two-root remainder cut-norm bound.

## Source correspondence

Section 5 (`\label{eq:abasic}`, `\label{eq:staridentity}`, `\label{eq:twoidentity}`) of
`linear_quasirandomness_clean.tex` (`arXiv:2610.39317`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_39317

open MeasureTheory ProbabilityTheory TauCeti.DenseGraphLimits

/-- Number `s_k = ∑ v, (deg_H v).choose k` of `k`-edge stars in `H`. -/
def starCount {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj] (k : ℕ) : ℕ :=
  ∑ v : V, (H.degree v).choose k

/-- Defining formula for `starCount`. -/
theorem starCount_def {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj] (k : ℕ) :
    starCount H k = ∑ v : V, (H.degree v).choose k := by rfl

/-- Ratio `κ = s_2 / (m * p)` governing the quadratic composition term `U^2` in `M_H`. -/
noncomputable def twoStarRatio {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (p : ℝ) : ℝ :=
  (starCount H 2 : ℝ) / ((H.edgeFinset.card : ℝ) * p)

/-- Defining formula for `twoStarRatio`. -/
theorem twoStarRatio_def {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (p : ℝ) :
    twoStarRatio H p = (starCount H 2 : ℝ) / ((H.edgeFinset.card : ℝ) * p) := by rfl

/-- Nonnegativity of `twoStarRatio H p` for `0 ≤ p`. -/
theorem twoStarRatio_nonneg {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    {p : ℝ} (hp : 0 ≤ p) : 0 ≤ twoStarRatio H p := by
  rw [twoStarRatio_def]; positivity

/-- Star expansion form of `Φ_H(t) = 2 m p^{m-1} t + ∑_{k=2}^m s_k p^{m-k} t^k`. -/
noncomputable def starDegreePoly {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (p t : ℝ) : ℝ :=
  2 * (H.edgeFinset.card : ℝ) * p ^ (H.edgeFinset.card - 1) * t +
    ∑ k ∈ Finset.Icc 2 H.edgeFinset.card,
      (starCount H k : ℝ) * p ^ (H.edgeFinset.card - k) * t ^ k

/-- Defining formula for `starDegreePoly`. -/
theorem starDegreePoly_def {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (p t : ℝ) :
    starDegreePoly H p t =
      2 * (H.edgeFinset.card : ℝ) * p ^ (H.edgeFinset.card - 1) * t +
        ∑ k ∈ Finset.Icc 2 H.edgeFinset.card,
          (starCount H k : ℝ) * p ^ (H.edgeFinset.card - k) * t ^ k := by rfl

/-- Predicate characterizing a nonempty edge set forming a star (all edges share a center). -/
def isStarEdges {V : Type*} (J : Finset (Sym2 V)) : Prop :=
  J.Nonempty ∧ ∃ c : V, ∀ e ∈ J, c ∈ e

/-- Characterization of `isStarEdges` as nonemptiness plus existence of a common incident vertex. -/
@[simp]
theorem isStarEdges_iff {V : Type*} (J : Finset (Sym2 V)) :
    isStarEdges J ↔ J.Nonempty ∧ ∃ c : V, ∀ e ∈ J, c ∈ e := by rfl

private lemma deg_le_edges {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (v : V) : H.degree v ≤ H.edgeFinset.card := by
  classical
  rw [← H.card_neighborFinset_eq_degree, ← Finset.card_image_of_injOn (f := fun w ↦ s(v, w))
    (fun _ _ _ _ h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, h2⟩ <;> [exact h2; exact h1 ▸ h2])]
  exact Finset.card_le_card fun e he ↦ by
    rcases Finset.mem_image.mp he with ⟨w, hw, rfl⟩
    exact SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_neighborFinset _ _ _).mp hw)

/-- When `H` has only `1` edge, `starCount H 2 = 0`. -/
theorem starCount_two_zero_of_card_eq_one {V : Type*} [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (hm : H.edgeFinset.card = 1) : starCount H 2 = 0 :=
  Finset.sum_eq_zero fun v _ ↦ Nat.choose_eq_zero_of_lt ((deg_le_edges H v).trans_lt (by omega))

/-- Coercivity of `starDegreePoly`: `2 p^{m-1} t^2 ≤ t Φ_H(t)` for `0 < p` and `-p ≤ t`. -/
theorem starDegreePoly_coercive {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hH : H.edgeFinset.Nonempty)
    {p t : ℝ} (hp : 0 < p) (ht : -p ≤ t) :
    2 * p ^ (H.edgeFinset.card - 1) * t ^ 2 ≤ t * starDegreePoly H p t := by
  classical
  set m : ℕ := H.edgeFinset.card
  have hm1 : 1 ≤ m := Finset.card_pos.mpr hH
  have hsum_deg : (∑ v : V, (H.degree v : ℝ)) = 2 * (m : ℝ) := by
    exact_mod_cast H.sum_degrees_eq_twice_card_edges
  have hpoly : starDegreePoly H p t =
      ∑ v : V, p ^ (m - H.degree v) * ((p + t) ^ H.degree v - p ^ H.degree v) := by
    have hv : ∀ v : V, p ^ (m - H.degree v) * ((p + t) ^ H.degree v - p ^ H.degree v) =
        (H.degree v : ℝ) * p ^ (m - 1) * t +
          ∑ k ∈ Finset.Icc 2 m, ((H.degree v).choose k : ℝ) * p ^ (m - k) * t ^ k := fun v ↦ by
      set d := H.degree v; have hdm : d ≤ m := deg_le_edges H v
      have hexp : (p + t) ^ d - p ^ d =
          ∑ k ∈ Finset.Icc 1 d, (d.choose k : ℝ) * p ^ (d - k) * t ^ k := by
        rw [add_comm p t, add_pow,
          ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.succ_pos d))]
        simp only [pow_zero, one_mul, mul_one, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one,
          add_sub_cancel_left]
        rw [show (Finset.range (d + 1)).erase 0 = Finset.Icc 1 d by ext k; simp; omega]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hexp, Finset.mul_sum, Finset.sum_subset (Finset.Icc_subset_Icc_right hdm)
        (fun k hk hkn ↦ by
          have : d < k := lt_of_not_ge fun hle ↦
            hkn (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, hle⟩)
          simp [Nat.choose_eq_zero_of_lt this])]
      have hcg : (∑ k ∈ Finset.Icc 1 m, p ^ (m - d) * ((d.choose k : ℝ) * p ^ (d - k) * t ^ k)) =
          ∑ k ∈ Finset.Icc 1 m, (d.choose k : ℝ) * p ^ (m - k) * t ^ k :=
        Finset.sum_congr rfl fun k _ ↦ by
          by_cases hkd : k ≤ d
          · calc p ^ (m - d) * ((d.choose k : ℝ) * p ^ (d - k) * t ^ k)
                = (d.choose k : ℝ) * (p ^ (m - d) * p ^ (d - k)) * t ^ k := by ring
              _ = (d.choose k : ℝ) * p ^ (m - k) * t ^ k := by
                  rw [← pow_add, show m - d + (d - k) = m - k by omega]
          · simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge hkd)]
      rw [hcg, ← Finset.add_sum_erase _ _ (Finset.mem_Icc.mpr ⟨le_rfl, hm1⟩),
        Nat.choose_one_right, pow_one,
        show (Finset.Icc 1 m).erase 1 = Finset.Icc 2 m by ext k; simp; omega]
    rw [starDegreePoly_def]
    simp_rw [hv, Finset.sum_add_distrib]
    congr 1
    · simp_rw [← Finset.sum_mul, hsum_deg]; rfl
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ by
        simp_rw [← Finset.sum_mul, starCount_def, Nat.cast_sum]; rfl
  have hpos_deg : 2 ≤ (Finset.univ.filter fun v : V ↦ 1 ≤ H.degree v).card := by
    obtain ⟨⟨u, v⟩, he⟩ := hH; rw [SimpleGraph.mem_edgeFinset] at he
    refine (Finset.card_pair (H.ne_of_adj he)).symm.trans_le (Finset.card_le_card fun w hw ↦ ?_)
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ w, ?_⟩
    rw [← H.card_neighborFinset_eq_degree]; refine Finset.card_pos.mpr ?_
    rcases Finset.mem_insert.mp hw with rfl | hw'
    · exact ⟨v, (SimpleGraph.mem_neighborFinset _ _ _).mpr he⟩
    · rw [Finset.mem_singleton.mp hw']
      exact ⟨u, (SimpleGraph.mem_neighborFinset _ _ _).mpr he.symm⟩
  have hsingle : ∀ d : ℕ, 1 ≤ d → d ≤ m →
      p ^ (m - 1) * t ^ 2 ≤ t * (p ^ (m - d) * ((p + t) ^ d - p ^ d)) := fun d hd hdm ↦ by
    have hid : (p + t) ^ d - p ^ d =
        t * ∑ j ∈ Finset.range d, (p + t) ^ j * p ^ (d - 1 - j) := by
      have htele := geom_sum₂_mul (p + t) p d
      rw [show p + t - p = t by ring, mul_comm] at htele; exact htele.symm
    have hge : p ^ (d - 1) ≤ ∑ j ∈ Finset.range d, (p + t) ^ j * p ^ (d - 1 - j) :=
      (Finset.single_le_sum
        (fun _ _ ↦ mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg hp.le _))
        (Finset.mem_range.mpr (by omega : 0 < d))).trans_eq' (by simp)
    rw [hid]
    calc p ^ (m - 1) * t ^ 2 = t ^ 2 * (p ^ (m - d) * p ^ (d - 1)) := by
            rw [← pow_add, show m - d + (d - 1) = m - 1 by omega]; ring
      _ ≤ t ^ 2 * (p ^ (m - d) * ∑ j ∈ Finset.range d, (p + t) ^ j * p ^ (d - 1 - j)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hge (pow_nonneg hp.le _))
              (sq_nonneg t)
      _ = t * (p ^ (m - d) * (t * ∑ j ∈ Finset.range d, (p + t) ^ j * p ^ (d - 1 - j))) := by
            ring
  rw [hpoly, Finset.mul_sum]
  calc 2 * p ^ (m - 1) * t ^ 2
      ≤ ((Finset.univ.filter fun v : V ↦ 1 ≤ H.degree v).card : ℝ) * (p ^ (m - 1) * t ^ 2) := by
        have h2c : (2 : ℝ) ≤ ((Finset.univ.filter fun v : V ↦ 1 ≤ H.degree v).card : ℝ) := by
          exact_mod_cast hpos_deg
        have hnn : 0 ≤ p ^ (m - 1) * t ^ 2 := mul_nonneg (pow_nonneg hp.le _) (sq_nonneg t)
        nlinarith
    _ = ∑ _v ∈ Finset.univ.filter (fun v : V ↦ 1 ≤ H.degree v), p ^ (m - 1) * t ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ v ∈ Finset.univ.filter (fun v : V ↦ 1 ≤ H.degree v),
          t * (p ^ (m - H.degree v) * ((p + t) ^ H.degree v - p ^ H.degree v)) :=
        Finset.sum_le_sum fun v hv ↦ hsingle _ (Finset.mem_filter.mp hv).2 (deg_le_edges H v)
    _ = ∑ v : V, t * (p ^ (m - H.degree v) * ((p + t) ^ H.degree v - p ^ H.degree v)) := by
        have hzero : ∑ v ∈ Finset.univ.filter (fun v : V ↦ ¬ 1 ≤ H.degree v),
            t * (p ^ (m - H.degree v) * ((p + t) ^ H.degree v - p ^ H.degree v)) = 0 :=
          Finset.sum_eq_zero fun v hv ↦ by
            have h0 : H.degree v = 0 := Nat.lt_one_iff.mp (not_le.mp (Finset.mem_filter.mp hv).2)
            simp [h0]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v : V ↦ 1 ≤ H.degree v),
          hzero, add_zero]

section StarHelpers

private lemma nonempty_prob {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] : Nonempty Ω := by
  by_contra h; rw [not_nonempty_iff] at h
  have hu : μ Set.univ = 1 := measure_univ; simp [Set.univ_eq_empty_iff.mpr h] at hu

private lemma int_eq_sum {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (f : Ω → ℝ) :
    ∫ x, f x ∂μ = ∑ x : Ω, μ.real {x} * f x := by
  rw [integral_fintype Integrable.of_finite]; simp [smul_eq_mul]

private lemma pi_real_singleton {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (z : ι → Ω) :
    (Measure.pi fun _ : ι ↦ μ).real {z} = ∏ i : ι, μ.real {z i} := by
  rw [measureReal_def, ← Set.univ_pi_singleton, Measure.pi_pi, ENNReal.toReal_prod]; rfl

private lemma prod_int_pi {Ω ι : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Fintype ι] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (g : ι → Ω → ℝ) :
    ∫ z : ι → Ω, (∏ i : ι, g i (z i)) ∂(Measure.pi fun _ : ι ↦ μ) = ∏ i : ι, ∫ y, g i y ∂μ := by
  classical
  let _instΩ : Fintype Ω := Fintype.ofFinite Ω
  rw [integral_fintype Integrable.of_finite]
  simp_rw [smul_eq_mul, pi_real_singleton, ← Finset.prod_mul_distrib, int_eq_sum]
  exact (Fintype.prod_sum fun i y ↦ μ.real {y} * g i y).symm

private lemma pi_splitOne {Ω ι : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (v : ι) (F : (ι → Ω) → ℝ) :
    (∑ x : ι → Ω, (Measure.pi fun _ : ι ↦ μ).real {x} * F x) =
      ∑ a : Ω, μ.real {a} * ∑ y : {u : ι // u ≠ v} → Ω,
        (Measure.pi fun _ : {u : ι // u ≠ v} ↦ μ).real {y} *
          F (fun u ↦ if h : u = v then a else y ⟨u, h⟩) := by
  let e : (Ω × ({u : ι // u ≠ v} → Ω)) ≃ (ι → Ω) :=
    { toFun := fun q u ↦ if h : u = v then q.1 else q.2 ⟨u, h⟩
      invFun := fun x ↦ (x v, fun u ↦ x u.1)
      left_inv := fun q ↦ Prod.ext (by simp) (funext fun u ↦ by simp [u.2])
      right_inv := fun x ↦ funext fun u ↦ by dsimp only; split_ifs with h <;> simp [h] }
  rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hpi : (Measure.pi fun _ : ι ↦ μ).real {e (a, y)} =
      μ.real {a} * (Measure.pi fun _ : {u : ι // u ≠ v} ↦ μ).real {y} := by
    rw [pi_real_singleton, pi_real_singleton,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v),
      show e (a, y) v = a from by simp [e]]
    congr 1
    rw [Finset.prod_subtype (p := fun u : ι ↦ u ≠ v) (Finset.univ.erase v)
      (fun _ ↦ by simp [Finset.mem_erase]) (fun u ↦ μ.real {e (a, y) u})]
    exact Finset.prod_congr rfl fun u _ ↦ by simp [e, u.2]
  rw [hpi, mul_assoc]; rfl

private lemma pi_prod_ker_pow {Ω ι : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Fintype ι] [DecidableEq ι] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (K : Ω → Ω → ℝ) (S : Finset ι) (zc : Ω) :
    (∑ z : ι → Ω, (Measure.pi fun _ : ι ↦ μ).real {z} * ∏ u ∈ S, K zc (z u)) =
      kernelOp μ K (fun _ ↦ 1) zc ^ S.card := by
  have hpi := prod_int_pi μ (fun u : ι ↦ fun y : Ω ↦ if u ∈ S then K zc y else 1)
  rw [integral_fintype Integrable.of_finite] at hpi; simp only [smul_eq_mul] at hpi
  have hlhs : (∑ z : ι → Ω, (Measure.pi fun _ : ι ↦ μ).real {z} * ∏ u ∈ S, K zc (z u)) =
      ∏ u : ι, ∫ y, (if u ∈ S then K zc y else 1) ∂μ := by
    rw [← hpi]; refine Finset.sum_congr rfl fun z _ ↦ congrArg _ ?_
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.filter_mem_eq_inter,
      Finset.univ_inter]
  have hite : ∀ u : ι, (∫ y, (if u ∈ S then K zc y else 1) ∂μ) =
      if u ∈ S then kernelOp μ K (fun _ ↦ 1) zc else 1 := fun u ↦ by
    by_cases hu : u ∈ S <;> simp [hu, kernelOp_def]
  rw [hlhs, Finset.prod_congr rfl fun u _ ↦ hite u, Finset.prod_ite, Finset.prod_const_one,
    mul_one, Finset.prod_const, Finset.filter_mem_eq_inter, Finset.univ_inter]

private lemma pi_eval_sum {Ω ι : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Fintype ι] [DecidableEq ι] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (i₀ : ι) (g : Ω → ℝ) :
    (∑ y : ι → Ω, (Measure.pi fun _ : ι ↦ μ).real {y} * g (y i₀)) = ∫ x, g x ∂μ := by
  have h1 : (∑ z : {u : ι // u ≠ i₀} → Ω, (Measure.pi fun _ ↦ μ).real {z}) = 1 := by
    have h := prod_int_pi μ (fun (_ : {u : ι // u ≠ i₀}) (_ : Ω) ↦ (1 : ℝ))
    rw [integral_fintype Integrable.of_finite] at h
    simp only [Finset.prod_const_one, mul_one, integral_const, probReal_univ, smul_eq_mul] at h
    exact h
  rw [pi_splitOne μ i₀, int_eq_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by
    simp only [↓reduceDIte]; rw [← Finset.sum_mul, h1, one_mul]

/-- Edge finset of `SimpleGraph.fromEdgeSet J` equals `J` whenever `J ⊆ H.edgeFinset`. -/
theorem edgeFinset_fromEdgeSet_subset {V : Type*} [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {J : Finset (Sym2 V)} (hJ : J ⊆ H.edgeFinset)
    {dF : Fintype (SimpleGraph.fromEdgeSet (J : Set (Sym2 V))).edgeSet} :
    @SimpleGraph.edgeFinset V (SimpleGraph.fromEdgeSet (J : Set (Sym2 V))) dF = J := by
  ext e
  rw [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, Finset.mem_coe]
  exact ⟨fun h ↦ h.1, fun he ↦
    ⟨he, SimpleGraph.not_isDiag_of_mem_edgeSet H (SimpleGraph.mem_edgeFinset.mp (hJ he))⟩⟩

/-- `SimpleGraph.fromEdgeSet J ≤ H` whenever `J ⊆ H.edgeFinset`. -/
theorem fromEdgeSet_le_of_subset {V : Type*} [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {J : Finset (Sym2 V)} (hJ : J ⊆ H.edgeFinset) :
    SimpleGraph.fromEdgeSet (J : Set (Sym2 V)) ≤ H := fun _ _ hab ↦ by
  rw [SimpleGraph.fromEdgeSet_adj] at hab; exact SimpleGraph.mem_edgeFinset.mp (hJ hab.1)

/-- Equivalence between `isStarEdges J` and `IsStarWithIsolated (fromEdgeSet J)`. -/
theorem isStarEdges_iff_isStarWithIsolated {V : Type*} [Fintype V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {J : Finset (Sym2 V)} (hJ : J ⊆ H.edgeFinset) (hJne : J.Nonempty) :
    isStarEdges J ↔ IsStarWithIsolated (SimpleGraph.fromEdgeSet (J : Set (Sym2 V))) := by
  rw [isStarEdges_iff, isStarWithIsolated_iff]
  constructor
  · rintro ⟨_, c, hc⟩
    have hex : ∃ u v, (SimpleGraph.fromEdgeSet (J : Set (Sym2 V))).Adj u v := by
      obtain ⟨⟨a, b⟩, hab⟩ := hJne
      exact ⟨a, b, by
        rw [SimpleGraph.fromEdgeSet_adj]
        exact ⟨hab, H.ne_of_adj (SimpleGraph.mem_edgeFinset.mp (hJ hab))⟩⟩
    refine ⟨hex, c, fun a b hab ↦ ?_⟩
    rw [SimpleGraph.fromEdgeSet_adj] at hab
    exact Sym2.mem_iff.mp (hc s(a, b) hab.1) |>.imp Eq.symm Eq.symm
  · rintro ⟨_, c, hc⟩
    refine ⟨hJne, c, fun e he ↦ ?_⟩
    rcases e with ⟨a, b⟩
    have hne : a ≠ b := H.ne_of_adj (SimpleGraph.mem_edgeFinset.mp (hJ he))
    exact Sym2.mem_iff.mpr ((hc a b (by rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨he, hne⟩)).imp
      Eq.symm Eq.symm)

private lemma prod_ker_add_const {Ω V : Type*} {K : Ω → Ω → ℝ}
    (hKs : ∀ x y, K x y = K y x) (E : Finset (Sym2 V)) (p : ℝ) (z : V → Ω) :
    (∏ e ∈ E, kernelEdgeFactor (fun x y ↦ K x y + p) z e) =
      ∑ J ∈ E.powerset, p ^ (E.card - J.card) * ∏ e ∈ J, kernelEdgeFactor K z e := by
  classical
  have hsp : ∀ e ∈ E, kernelEdgeFactor (fun x y ↦ K x y + p) z e = kernelEdgeFactor K z e + p :=
    fun e _ ↦ by rcases e with ⟨a, b⟩; simp only [kernelEdgeFactor_mk, hKs (z a) (z b)]; ring
  rw [Finset.prod_congr rfl hsp, Finset.prod_add]
  exact Finset.sum_congr rfl fun J hJ ↦ by
    rw [Finset.prod_const, Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hJ), mul_comm]

private lemma rootedOne_expand {Ω V : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Fintype V] [DecidableEq V] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (H : SimpleGraph V) [DecidableRel H.Adj]
    (W : Ω → Ω → ℝ) (hWs : ∀ x y, W x y = W y x) (p : ℝ) (v : V) (x : Ω) :
    rootedOneDensity μ H W v x - p ^ H.edgeFinset.card =
      ∑ J ∈ H.edgeFinset.powerset.filter Finset.Nonempty, p ^ (H.edgeFinset.card - J.card) *
        let F := SimpleGraph.fromEdgeSet (J : Set (Sym2 V))
        let _ : DecidableRel F.Adj := Classical.decRel _
        rootedOneDensity μ F (fun a b ↦ W a b - p) v x := by
  let K : Ω → Ω → ℝ := fun a b ↦ W a b - p
  have hKs : ∀ a b, K a b = K b a := fun a b ↦ by simp [K, hWs a b]
  rw [rootedOneDensity_def]
  have hf : ∀ y : {u : V // u ≠ v} → Ω, (∏ e ∈ H.edgeFinset, kernelEdgeFactor W
      (fun u ↦ if h : u = v then x else y ⟨u, h⟩) e) = ∑ J ∈ H.edgeFinset.powerset,
      p ^ (H.edgeFinset.card - J.card) * ∏ e ∈ J, kernelEdgeFactor K
        (fun u ↦ if h : u = v then x else y ⟨u, h⟩) e := fun _ ↦ by
    conv_lhs => rw [show W = fun a b ↦ K a b + p from by ext a b; simp [K]]
    exact prod_ker_add_const hKs H.edgeFinset p _
  simp_rw [hf]
  rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite,
    ← Finset.add_sum_erase _ _ (Finset.mem_powerset.mpr (Finset.empty_subset _))]
  have h0 : (∫ _y : {u : V // u ≠ v} → Ω,
      p ^ (H.edgeFinset.card - (∅ : Finset (Sym2 V)).card) *
        ∏ e ∈ (∅ : Finset (Sym2 V)), kernelEdgeFactor K
          (fun u ↦ if h : u = v then x else _y ⟨u, h⟩) e
      ∂(Measure.pi fun _ : {u : V // u ≠ v} ↦ μ)) = p ^ H.edgeFinset.card := by simp
  rw [h0, add_sub_cancel_left, show H.edgeFinset.powerset.erase ∅ =
      H.edgeFinset.powerset.filter Finset.Nonempty by
        ext J; simp [Finset.nonempty_iff_ne_empty, and_comm]]
  refine Finset.sum_congr rfl fun J hJ ↦ ?_
  rw [integral_const_mul, rootedOneDensity_def]
  congr 1; refine integral_congr_ae (ae_of_all _ fun _ ↦ ?_)
  dsimp only
  rw [edgeFinset_fromEdgeSet_subset (Finset.mem_powerset.mp (Finset.mem_filter.mp hJ).1)]

private lemma rootedTwo_expand {Ω V : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Fintype V] [DecidableEq V] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (H : SimpleGraph V) [DecidableRel H.Adj]
    (W : Ω → Ω → ℝ) (hWs : ∀ x y, W x y = W y x) (p : ℝ) (v w : V) (x y : Ω) :
    rootedTwoDensity μ H W v w x y - p ^ H.edgeFinset.card =
      ∑ J ∈ H.edgeFinset.powerset.filter Finset.Nonempty, p ^ (H.edgeFinset.card - J.card) *
        let F := SimpleGraph.fromEdgeSet (J : Set (Sym2 V))
        let _ : DecidableRel F.Adj := Classical.decRel _
        rootedTwoDensity μ F (fun a b ↦ W a b - p) v w x y := by
  let K : Ω → Ω → ℝ := fun a b ↦ W a b - p
  have hKs : ∀ a b, K a b = K b a := fun a b ↦ by simp [K, hWs a b]
  rw [rootedTwoDensity_def]
  have hf : ∀ z : {u : V // u ≠ v ∧ u ≠ w} → Ω, (∏ e ∈ H.edgeFinset, kernelEdgeFactor W
      (fun u ↦ if hv : u = v then x else if hw : u = w then y else z ⟨u, hv, hw⟩) e) =
      ∑ J ∈ H.edgeFinset.powerset, p ^ (H.edgeFinset.card - J.card) *
        ∏ e ∈ J, kernelEdgeFactor K (fun u ↦ if hv : u = v then x else if hw : u = w then y else
          z ⟨u, hv, hw⟩) e := fun _ ↦ by
    conv_lhs => rw [show W = fun a b ↦ K a b + p from by ext a b; simp [K]]
    exact prod_ker_add_const hKs H.edgeFinset p _
  simp_rw [hf]
  rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite,
    ← Finset.add_sum_erase _ _ (Finset.mem_powerset.mpr (Finset.empty_subset _))]
  have h0 : (∫ _z : {u : V // u ≠ v ∧ u ≠ w} → Ω,
      p ^ (H.edgeFinset.card - (∅ : Finset (Sym2 V)).card) *
        ∏ e ∈ (∅ : Finset (Sym2 V)), kernelEdgeFactor K
          (fun u ↦ if hv : u = v then x else if hw : u = w then y else _z ⟨u, hv, hw⟩) e
      ∂(Measure.pi fun _ : {u : V // u ≠ v ∧ u ≠ w} ↦ μ)) = p ^ H.edgeFinset.card := by simp
  rw [h0, add_sub_cancel_left, show H.edgeFinset.powerset.erase ∅ =
      H.edgeFinset.powerset.filter Finset.Nonempty by
        ext J; simp [Finset.nonempty_iff_ne_empty, and_comm]]
  refine Finset.sum_congr rfl fun J hJ ↦ ?_
  rw [integral_const_mul, rootedTwoDensity_def]
  congr 1; refine integral_congr_ae (ae_of_all _ fun _ ↦ ?_)
  dsimp only
  rw [edgeFinset_fromEdgeSet_subset (Finset.mem_powerset.mp (Finset.mem_filter.mp hJ).1)]

private lemma star_center_uniq {V : Type*} {J : Finset (Sym2 V)} (hJ2 : 2 ≤ J.card)
    {c₁ c₂ : V} (h₁ : ∀ e ∈ J, c₁ ∈ e) (h₂ : ∀ e ∈ J, c₂ ∈ e) : c₁ = c₂ := by
  by_contra hne
  have hsub : J ⊆ {s(c₁, c₂)} := fun e he ↦ by
    rcases e with ⟨a, b⟩
    rcases Sym2.mem_iff.mp (h₁ s(a, b) he) with h1 | h1 <;>
      rcases Sym2.mem_iff.mp (h₂ s(a, b) he) with h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · subst h1 h2; simp
    · subst h1 h2; simp [Sym2.eq_swap]
    · exact absurd (h1.trans h2.symm) hne
  have := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _); omega

private def incEdges {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (c : V) : Finset (Sym2 V) :=
  (H.neighborFinset c).image fun w ↦ s(c, w)

private lemma mem_incEdges {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {c : V} {e : Sym2 V} :
    e ∈ incEdges H c ↔ e ∈ H.edgeFinset ∧ c ∈ e := by
  constructor
  · intro he; rcases Finset.mem_image.mp he with ⟨w, hw, rfl⟩
    exact ⟨SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_neighborFinset _ _ _).mp hw), by simp⟩
  · rintro ⟨he, hc⟩; rcases e with ⟨a, b⟩
    rw [SimpleGraph.mem_edgeFinset] at he; rw [incEdges, Finset.mem_image]
    rcases Sym2.mem_iff.mp hc with hca | hcb
    · subst hca; exact ⟨b, (SimpleGraph.mem_neighborFinset _ _ _).mpr he, rfl⟩
    · subst hcb; exact ⟨a, (SimpleGraph.mem_neighborFinset _ _ _).mpr he.symm, Sym2.eq_swap⟩

private lemma card_incEdges {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (c : V) : (incEdges H c).card = H.degree c := by
  rw [incEdges, Finset.card_image_of_injOn, H.card_neighborFinset_eq_degree]
  intro _ _ _ _ h
  rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, h2⟩ <;> [exact h2; exact h1 ▸ h2]

private lemma filter_star_ge2 {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] {k : ℕ} (hk : 2 ≤ k)
    [DecidablePred (fun J : Finset (Sym2 V) ↦ J.card = k ∧ isStarEdges J)] :
    H.edgeFinset.powerset.filter (fun J ↦ J.card = k ∧ isStarEdges J) =
      Finset.univ.biUnion fun c : V ↦ (incEdges H c).powersetCard k := by
  ext J; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_univ,
    true_and, Finset.mem_powersetCard, isStarEdges_iff]
  exact ⟨fun ⟨hs, hc, _, c, hce⟩ ↦ ⟨c, fun e he ↦ mem_incEdges.mpr ⟨hs he, hce e he⟩, hc⟩,
    fun ⟨c, hs, hc⟩ ↦ ⟨fun e he ↦ (mem_incEdges.mp (hs he)).1, hc, Finset.card_pos.mp (by omega),
      c, fun e he ↦ (mem_incEdges.mp (hs he)).2⟩⟩

private lemma disj_incEdges_powersetCard {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {k : ℕ} (hk : 2 ≤ k) :
    ((Finset.univ : Finset V) : Set V).PairwiseDisjoint
      fun c : V ↦ (incEdges H c).powersetCard k := by
  intro c₁ _ c₂ _ hne
  refine Finset.disjoint_left.mpr fun J h1 h2 ↦ ?_
  rw [Finset.mem_powersetCard] at h1 h2
  exact hne (star_center_uniq (hk.trans_eq h1.2.symm)
    (fun _ he ↦ (mem_incEdges.mp (h1.1 he)).2) (fun _ he ↦ (mem_incEdges.mp (h2.1 he)).2))

private lemma rootedOne_singleEdge_sum {Ω V : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Fintype V] [DecidableEq V] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {H : SimpleGraph V} [DecidableRel H.Adj]
    (K : Ω → Ω → ℝ) (hKs : ∀ x y, K x y = K y x) {e : Sym2 V} (he : e ∈ H.edgeFinset) (x : Ω) :
    let F := SimpleGraph.fromEdgeSet (({e} : Finset (Sym2 V)) : Set (Sym2 V))
    let _ : DecidableRel F.Adj := Classical.decRel _
    (∑ v : V, rootedOneDensity μ F K v x) =
      2 * kernelOp μ K (fun _ ↦ 1) x +
        ((Fintype.card V : ℝ) - 2) * ∫ y, kernelOp μ K (fun _ ↦ 1) y ∂μ := by
  let _instΩ : Fintype Ω := Fintype.ofFinite Ω
  rcases e with ⟨u₁, u₂⟩
  have hu₁₂ : u₁ ≠ u₂ := H.ne_of_adj (SimpleGraph.mem_edgeFinset.mp he)
  have h2le : 2 ≤ Fintype.card V := two_le_card_of_edgeFinset_nonempty ⟨s(u₁, u₂), he⟩
  let J₀ : Finset (Sym2 V) := {s(u₁, u₂)}
  have hval : ∀ v : V, (let F := SimpleGraph.fromEdgeSet (J₀ : Set (Sym2 V))
      let _ : DecidableRel F.Adj := Classical.decRel _
      rootedOneDensity μ F K v x) =
      if v = u₁ ∨ v = u₂ then kernelOp μ K (fun _ ↦ 1) x
      else ∫ y, kernelOp μ K (fun _ ↦ 1) y ∂μ := fun v ↦ by
    dsimp only [J₀]
    rw [rootedOneDensity_def, edgeFinset_fromEdgeSet_subset (Finset.singleton_subset_iff.mpr he)]
    simp_rw [Finset.prod_singleton, kernelEdgeFactor_mk_of_symm hKs]
    by_cases hv1 : v = u₁
    · subst hv1
      simp only [true_or, ↓reduceIte, ↓reduceDIte, hu₁₂.symm,
        integral_fintype Integrable.of_finite]
      simp_rw [smul_eq_mul]
      rw [pi_eval_sum μ (⟨u₂, hu₁₂.symm⟩ : {u : V // u ≠ v}) (K x), kernelOp_def]; simp
    · by_cases hv2 : v = u₂
      · subst hv2
        simp only [hv1, or_true, ↓reduceIte, hu₁₂, ↓reduceDIte, hKs _ x,
          integral_fintype Integrable.of_finite]
        simp_rw [smul_eq_mul]
        rw [pi_eval_sum μ (⟨u₁, hu₁₂⟩ : {u : V // u ≠ v}) (K x), kernelOp_def]; simp
      · have hu₁v : u₁ ≠ v := Ne.symm hv1
        simp only [hv1, hv2, or_self, ↓reduceIte]
        rw [integral_fintype Integrable.of_finite]
        simp_rw [smul_eq_mul]; rw [pi_splitOne μ (⟨u₁, hu₁v⟩ : {u : V // u ≠ v})]
        have h12 : (⟨u₂, Ne.symm hv2⟩ : {u : V // u ≠ v}) ≠ ⟨u₁, hu₁v⟩ :=
          fun h ↦ hu₁₂.symm (congrArg Subtype.val h)
        have hterm : ∀ a : Ω, (∑ y : {u : {u : V // u ≠ v} // u ≠ ⟨u₁, hu₁v⟩} → Ω,
            (Measure.pi fun _ ↦ μ).real {y} *
              K (if h : u₁ = v then x
                  else if h' : (⟨u₁, h⟩ : {u : V // u ≠ v}) = ⟨u₁, hu₁v⟩ then a else y ⟨_, h'⟩)
                (if h : u₂ = v then x
                  else if h' : (⟨u₂, h⟩ : {u : V // u ≠ v}) = ⟨u₁, hu₁v⟩ then a
                  else y ⟨_, h'⟩)) =
            kernelOp μ K (fun _ ↦ 1) a := fun a ↦ by
          simp only [hu₁v, Ne.symm hv2, ↓reduceDIte, h12]
          rw [pi_eval_sum μ (⟨⟨u₂, Ne.symm hv2⟩, h12⟩ :
            {u : {u : V // u ≠ v} // u ≠ ⟨u₁, hu₁v⟩}) (K a), kernelOp_def]
          simp
        rw [int_eq_sum]; exact Finset.sum_congr rfl fun a _ ↦ congrArg (μ.real {a} * ·) (hterm a)
  dsimp only
  simp_rw [show ({s(u₁, u₂)} : Finset (Sym2 V)) = J₀ from rfl, hval,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v : V ↦ v = u₁ ∨ v = u₂)]
  have hs_rest : ∑ v ∈ Finset.univ.filter (fun v : V ↦ ¬ (v = u₁ ∨ v = u₂)),
      (if v = u₁ ∨ v = u₂ then kernelOp μ K (fun _ ↦ 1) x
       else ∫ y, kernelOp μ K (fun _ ↦ 1) y ∂μ) =
      ∑ _v ∈ Finset.univ.filter (fun v : V ↦ ¬ (v = u₁ ∨ v = u₂)),
        ∫ y, kernelOp μ K (fun _ ↦ 1) y ∂μ :=
    Finset.sum_congr rfl fun _ hv ↦ by simp [(Finset.mem_filter.mp hv).2]
  rw [show Finset.univ.filter (fun v : V ↦ v = u₁ ∨ v = u₂) = {u₁, u₂} by ext v; simp,
    Finset.sum_pair hu₁₂, hs_rest,
    Finset.sum_const, show (Finset.univ.filter (fun v : V ↦ ¬ (v = u₁ ∨ v = u₂))).card =
      Fintype.card V - 2 by
      rw [show Finset.univ.filter (fun v : V ↦ ¬ (v = u₁ ∨ v = u₂)) = Finset.univ \ {u₁, u₂} by
          ext v; simp,
        Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Finset.card_pair hu₁₂],
    nsmul_eq_mul, Nat.cast_sub h2le]
  simp; ring

private lemma rootedOne_star_sum {Ω V : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Fintype V] [DecidableEq V] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {H : SimpleGraph V} [DecidableRel H.Adj]
    (K : Ω → Ω → ℝ) (hKs : ∀ x y, K x y = K y x) {c : V} {k : ℕ}
    {J : Finset (Sym2 V)} (hJ : J ∈ (incEdges H c).powersetCard k) (x : Ω) :
    let F := SimpleGraph.fromEdgeSet (J : Set (Sym2 V))
    let _ : DecidableRel F.Adj := Classical.decRel _
    (∑ v : V, rootedOneDensity μ F K v x) =
      kernelOp μ K (fun _ ↦ 1) x ^ k +
        (k : ℝ) * kernelOp μ K (fun y ↦ kernelOp μ K (fun _ ↦ 1) y ^ (k - 1)) x +
        ((Fintype.card V : ℝ) - k - 1) * ∫ y, kernelOp μ K (fun _ ↦ 1) y ^ k ∂μ := by
  let _instΩ : Fintype Ω := Fintype.ofFinite Ω
  rcases Finset.mem_powersetCard.mp hJ with ⟨hJinc, hJcard⟩
  have hJsub : J ⊆ H.edgeFinset := fun e he ↦ (mem_incEdges.mp (hJinc he)).1
  let L : Finset V := (H.neighborFinset c).filter fun w ↦ s(c, w) ∈ J
  have hL_inj : Set.InjOn (fun w : V ↦ s(c, w)) (L : Set V) := fun _ _ _ _ h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, h2⟩ <;> [exact h2; exact h1 ▸ h2]
  have hJL : J = L.image (fun w ↦ s(c, w)) := by
    ext e; simp only [L, Finset.mem_image, Finset.mem_filter]
    exact ⟨fun he ↦ by
        rcases Finset.mem_image.mp (hJinc he) with ⟨w, hw, hwe⟩
        exact ⟨w, ⟨hw, hwe.symm ▸ he⟩, hwe⟩,
      fun ⟨_, ⟨_, hwJ⟩, hwe⟩ ↦ hwe ▸ hwJ⟩
  have hLc : L.card = k := by rw [hJL, Finset.card_image_of_injOn hL_inj] at hJcard; exact hJcard
  have hcL : c ∉ L := fun h ↦
    H.loopless.irrefl c ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_filter.mp h).1)
  have hkr : k + 1 ≤ Fintype.card V := by
    rw [← hLc, ← Finset.card_insert_of_notMem hcL]; exact Finset.card_le_univ _
  let a : Ω → ℝ := kernelOp μ K (fun _ ↦ 1)
  have hval : ∀ v : V, (let F := SimpleGraph.fromEdgeSet (J : Set (Sym2 V))
      let _ : DecidableRel F.Adj := Classical.decRel _
      rootedOneDensity μ F K v x) =
      if v = c then a x ^ k
      else if v ∈ L then kernelOp μ K (fun y ↦ a y ^ (k - 1)) x
      else ∫ y, a y ^ k ∂μ := fun v ↦ by
    dsimp only; rw [rootedOneDensity_def, edgeFinset_fromEdgeSet_subset hJsub, hJL]
    simp_rw [Finset.prod_image hL_inj, kernelEdgeFactor_mk_of_symm hKs]
    rcases eq_or_ne v c with rfl | hvc
    · simp only [↓reduceIte, ↓reduceDIte]; rw [integral_fintype Integrable.of_finite]
      simp_rw [smul_eq_mul]
      let S : Finset {u : V // u ≠ v} := Finset.univ.filter fun u ↦ u.1 ∈ L
      have hSc : S.card = k := hLc ▸ Finset.card_bij (fun u _ ↦ u.1)
        (fun _ hu ↦ (Finset.mem_filter.mp hu).2) (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun w hw ↦ ⟨⟨w, fun h ↦ hcL (h ▸ hw)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩)
      have hp : ∀ y : {u : V // u ≠ v} → Ω,
          (∏ w ∈ L, K x (if h : w = v then x else y ⟨w, h⟩)) = ∏ u ∈ S, K x (y u) := fun y ↦
        Finset.prod_bij (fun w hw ↦ ⟨w, fun h ↦ hcL (h ▸ hw)⟩)
          (fun _ hw ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩)
          (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun u hu ↦ ⟨u.1, (Finset.mem_filter.mp hu).2, Subtype.ext rfl⟩)
          fun w hw ↦ by simp [show w ≠ v from fun h ↦ hcL (h ▸ hw)]
      simp_rw [hp]; rw [pi_prod_ker_pow μ K S x, hSc]
    · rw [show (if v = c then a x ^ k
          else if v ∈ L then kernelOp μ K (fun y ↦ a y ^ (k - 1)) x else ∫ y, a y ^ k ∂μ) =
          (if v ∈ L then kernelOp μ K (fun y ↦ a y ^ (k - 1)) x else ∫ y, a y ^ k ∂μ) by
          simp [hvc],
        integral_fintype Integrable.of_finite]
      simp only [smul_eq_mul, hvc.symm, ↓reduceDIte]
      rw [pi_splitOne μ (⟨c, hvc.symm⟩ : {u : V // u ≠ v})]
      dsimp only; simp only [↓reduceDIte]
      let L' := L.erase v
      let S : Finset {u : {u : V // u ≠ v} // u ≠ ⟨c, hvc.symm⟩} :=
        Finset.univ.filter fun u ↦ u.1.1 ∈ L'
      have hwc_not : ∀ {w : V} (hw : w ∈ L'),
          (⟨w, Finset.ne_of_mem_erase hw⟩ : {u : V // u ≠ v}) ≠ ⟨c, hvc.symm⟩ :=
        fun hw h ↦ by
          have hwc : _ = c := congrArg Subtype.val h
          exact hcL (hwc ▸ Finset.mem_of_mem_erase hw)
      have hSc : S.card = L'.card := Finset.card_bij (fun u _ ↦ u.1.1)
        (fun _ hu ↦ (Finset.mem_filter.mp hu).2) (fun _ _ _ _ h ↦ Subtype.ext (Subtype.ext h))
        (fun w hw ↦ ⟨⟨⟨w, Finset.ne_of_mem_erase hw⟩, hwc_not hw⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩)
      have hpS : ∀ (zc : Ω) (z : {u : {u : V // u ≠ v} // u ≠ ⟨c, hvc.symm⟩} → Ω),
          (∏ w ∈ L', K zc
            (if h : w = v then x else if hc' : (⟨w, h⟩ : {u : V // u ≠ v}) = ⟨c, hvc.symm⟩
              then zc else z ⟨⟨w, h⟩, hc'⟩)) = ∏ u ∈ S, K zc (z u) := fun zc z ↦
        Finset.prod_bij (fun w hw ↦ ⟨⟨w, Finset.ne_of_mem_erase hw⟩, hwc_not hw⟩)
          (fun _ hw ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩)
          (fun _ _ _ _ h ↦ congrArg (fun t ↦ t.1.1) h)
          (fun u hu ↦ ⟨u.1.1, (Finset.mem_filter.mp hu).2, Subtype.ext (Subtype.ext rfl)⟩)
          fun w hw ↦ by
            have h1 : w ≠ v := Finset.ne_of_mem_erase hw
            have h2 : w ≠ c := fun h ↦ hcL (h ▸ Finset.mem_of_mem_erase hw)
            simp [h1, Subtype.ext_iff, h2]
      by_cases hvL : v ∈ L
      · simp only [hvL, ↓reduceIte]
        have hzc : ∀ zc : Ω, (∑ z : {u : {u : V // u ≠ v} // u ≠ ⟨c, hvc.symm⟩} → Ω,
            (Measure.pi fun _ ↦ μ).real {z} * ∏ w ∈ L,
              K zc (if h : w = v then x else if hc' : (⟨w, h⟩ : {u : V // u ≠ v}) = ⟨c, hvc.symm⟩
                then zc else z ⟨⟨w, h⟩, hc'⟩)) = K x zc * a zc ^ (k - 1) := fun zc ↦ by
          have hp : ∀ z : {u : {u : V // u ≠ v} // u ≠ ⟨c, hvc.symm⟩} → Ω,
              (∏ w ∈ L, K zc
                (if h : w = v then x else if hc' : (⟨w, h⟩ : {u : V // u ≠ v}) = ⟨c, hvc.symm⟩
                  then zc else z ⟨⟨w, h⟩, hc'⟩)) = K x zc * ∏ u ∈ S, K zc (z u) := fun z ↦ by
            rw [← Finset.mul_prod_erase L _ hvL]
            simp only [↓reduceDIte]
            rw [hKs zc x, hpS zc z]
          simp_rw [hp, mul_left_comm _ (K x zc), ← Finset.mul_sum]
          rw [pi_prod_ker_pow μ K S zc, hSc, Finset.card_erase_of_mem hvL, hLc]
        simp_rw [hzc]; rw [kernelOp_def, int_eq_sum]
      · simp only [hvL, ↓reduceIte]
        have hL'_eq : L' = L := Finset.erase_eq_of_notMem hvL
        have hzc : ∀ zc : Ω, (∑ z : {u : {u : V // u ≠ v} // u ≠ ⟨c, hvc.symm⟩} → Ω,
            (Measure.pi fun _ ↦ μ).real {z} * ∏ w ∈ L,
              K zc (if h : w = v then x else if hc' : (⟨w, h⟩ : {u : V // u ≠ v}) = ⟨c, hvc.symm⟩
                then zc else z ⟨⟨w, h⟩, hc'⟩)) = a zc ^ k := fun zc ↦ by
          have hp : ∀ z : {u : {u : V // u ≠ v} // u ≠ ⟨c, hvc.symm⟩} → Ω,
              (∏ w ∈ L, K zc
                (if h : w = v then x else if hc' : (⟨w, h⟩ : {u : V // u ≠ v}) = ⟨c, hvc.symm⟩
                  then zc else z ⟨⟨w, h⟩, hc'⟩)) = ∏ u ∈ S, K zc (z u) := fun z ↦ by
            rw [← hL'_eq]; exact hpS zc z
          simp_rw [hp]; rw [pi_prod_ker_pow μ K S zc, hSc, hL'_eq, hLc]
        simp_rw [hzc]; rw [int_eq_sum]
  dsimp only
  simp_rw [hval, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c)]
  simp only [↓reduceIte]
  have hs_er : ∑ v ∈ Finset.univ.erase c,
      (if v = c then a x ^ k
       else if v ∈ L then kernelOp μ K (fun y ↦ a y ^ (k - 1)) x
       else ∫ y, a y ^ k ∂μ) =
      ∑ v ∈ Finset.univ.erase c,
        (if v ∈ L then kernelOp μ K (fun y ↦ a y ^ (k - 1)) x else ∫ y, a y ^ k ∂μ) :=
    Finset.sum_congr rfl fun v hv ↦ by simp [Finset.ne_of_mem_erase hv]
  have hs_in : ∑ v ∈ L,
      (if v ∈ L then kernelOp μ K (fun y ↦ a y ^ (k - 1)) x else ∫ y, a y ^ k ∂μ) =
      ∑ _v ∈ L, kernelOp μ K (fun y ↦ a y ^ (k - 1)) x :=
    Finset.sum_congr rfl fun _ hv ↦ by simp [hv]
  have hs_out : ∑ v ∈ (Finset.univ.erase c).filter (fun v ↦ v ∉ L),
      (if v ∈ L then kernelOp μ K (fun y ↦ a y ^ (k - 1)) x else ∫ y, a y ^ k ∂μ) =
      ∑ _v ∈ (Finset.univ.erase c).filter (fun v ↦ v ∉ L), ∫ y, a y ^ k ∂μ :=
    Finset.sum_congr rfl fun _ hv ↦ by simp [(Finset.mem_filter.mp hv).2]
  rw [hs_er, ← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase c) (fun v ↦ v ∈ L),
    show (Finset.univ.erase c).filter (fun v ↦ v ∈ L) = L by
      ext v; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun h ↦ h.2, fun hv ↦ ⟨fun h ↦ hcL (h ▸ hv), hv⟩⟩,
    hs_in, Finset.sum_const, hLc, nsmul_eq_mul,
    hs_out, Finset.sum_const,
    show ((Finset.univ.erase c).filter (fun v ↦ v ∉ L)).card = Fintype.card V - k - 1 by
      rw [show (Finset.univ.erase c).filter (fun v ↦ v ∉ L) = Finset.univ \ insert c L by
          ext v; simp [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert],
        Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Finset.card_insert_of_notMem hcL, hLc]; omega,
    nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ Fintype.card V - k),
    Nat.cast_sub (by omega : k ≤ Fintype.card V), Nat.cast_one]
  dsimp only [a]; ring

private lemma rootedTwo_singleEdge {Ω V : Type*} [MeasurableSpace Ω]
    [Fintype V] [DecidableEq V] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {H : SimpleGraph V} [DecidableRel H.Adj]
    (K : Ω → Ω → ℝ) (hKs : ∀ x y, K x y = K y x) {v w : V} (hvw : v ≠ w)
    (he : s(v, w) ∈ H.edgeFinset) (x y : Ω) :
    let F := SimpleGraph.fromEdgeSet (({s(v, w)} : Finset (Sym2 V)) : Set (Sym2 V))
    let _ : DecidableRel F.Adj := Classical.decRel _
    rootedTwoDensity μ F K v w x y = K x y := by
  dsimp only
  rw [rootedTwoDensity_def, edgeFinset_fromEdgeSet_subset (Finset.singleton_subset_iff.mpr he)]
  simp [hvw.symm, kernelEdgeFactor_mk_of_symm hKs]

private lemma rootedTwo_starLeaves {Ω V : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Fintype V] [DecidableEq V] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {H : SimpleGraph V} [DecidableRel H.Adj]
    (K : Ω → Ω → ℝ) (hKs : ∀ x y, K x y = K y x) {c v w : V} (hvw : v ≠ w)
    (hcv : s(c, v) ∈ H.edgeFinset) (hcw : s(c, w) ∈ H.edgeFinset) (x y : Ω) :
    let F := SimpleGraph.fromEdgeSet (({s(c, v), s(c, w)} : Finset (Sym2 V)) : Set (Sym2 V))
    let _ : DecidableRel F.Adj := Classical.decRel _
    rootedTwoDensity μ F K v w x y = kernelComp μ K K x y := by
  let _instΩ : Fintype Ω := Fintype.ofFinite Ω
  have hsub : ({s(c, v), s(c, w)} : Finset (Sym2 V)) ⊆ H.edgeFinset := fun e he ↦ by
    rcases Finset.mem_insert.mp he with rfl | he'
    exacts [hcv, (Finset.mem_singleton.mp he') ▸ hcw]
  have hcv' : c ≠ v := H.ne_of_adj (SimpleGraph.mem_edgeFinset.mp hcv)
  have hcw' : c ≠ w := H.ne_of_adj (SimpleGraph.mem_edgeFinset.mp hcw)
  have hne : s(c, v) ≠ s(c, w) := fun h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩; exacts [hvw h2, hcw' h1]
  dsimp only; rw [rootedTwoDensity_def, edgeFinset_fromEdgeSet_subset hsub]
  have hp : ∀ z : {u : V // u ≠ v ∧ u ≠ w} → Ω, (∏ e ∈ ({s(c, v), s(c, w)} : Finset (Sym2 V)),
      kernelEdgeFactor K (fun u ↦ if hv : u = v then x else if hw : u = w then y else
        z ⟨u, hv, hw⟩) e) = ∏ i : {u : V // u ≠ v ∧ u ≠ w},
        if i = ⟨c, hcv', hcw'⟩ then K x (z i) * K (z i) y else 1 := fun z ↦ by
    rw [Finset.prod_insert (by simp [hne]), Finset.prod_singleton,
      kernelEdgeFactor_mk_of_symm hKs, kernelEdgeFactor_mk_of_symm hKs, Finset.prod_ite_eq']
    simp [hcv', hcw', hvw.symm, hKs]
  simp_rw [hp]
  rw [prod_int_pi μ
      (fun (i : {u : V // u ≠ v ∧ u ≠ w}) (u : Ω) ↦ if i = ⟨c, hcv', hcw'⟩ then K x u * K u y
        else 1),
    Finset.prod_eq_single ⟨c, hcv', hcw'⟩ (fun _ _ hb ↦ by simp [hb])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp only [↓reduceIte, kernelComp_def]

private lemma cutNorm_rootedTwo_leaf {Ω V : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Fintype V] [DecidableEq V] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {K : Ω → Ω → ℝ} (hKs : ∀ x y, K x y = K y x)
    (hKb : ∀ x y, |K x y| ≤ 1) {H : SimpleGraph V} [DecidableRel H.Adj]
    {J : Finset (Sym2 V)} (hJ : J ⊆ H.edgeFinset) {v w : V} (hvw : v ≠ w)
    (l₀ : V) (hlv : l₀ ≠ v) (hlw : l₀ ≠ w) (c₀ : V) (hcl : c₀ ≠ l₀) (hinc : s(c₀, l₀) ∈ J)
    (hoth : ∀ e ∈ J, e ≠ s(c₀, l₀) → l₀ ∉ e) :
    let F := SimpleGraph.fromEdgeSet (J : Set (Sym2 V))
    let _ : DecidableRel F.Adj := Classical.decRel _
    kernelCutNorm μ (rootedTwoDensity μ F K v w) ≤ ∫ x, |kernelOp μ K (fun _ ↦ 1) x| ∂μ := by
  let _instΩ : Fintype Ω := Fintype.ofFinite Ω
  set F := SimpleGraph.fromEdgeSet (J : Set (Sym2 V))
  let _instF : DecidableRel F.Adj := Classical.decRel _
  refine kernelCutNorm_le μ fun A B ↦ ?_
  let f : V → Ω → ℝ := fun u x ↦
    if u = v then A.indicator (1 : Ω → ℝ) x else if u = w then B.indicator (1 : Ω → ℝ) x else 1
  have hrect : kernelRectIntegral μ (@rootedTwoDensity Ω V _ _ _ μ F _instF K v w) A B =
      ∑ x : V → Ω, (Measure.pi fun _ : V ↦ μ).real {x} *
        ((∏ e ∈ J, kernelEdgeFactor K x e) * ∏ u : V, f u (x u)) := by
    let eTwo : Ω × Ω × ({u : V // u ≠ v ∧ u ≠ w} → Ω) ≃ (V → Ω) :=
      { toFun := fun p u ↦
          if hv : u = v then p.1 else if hw : u = w then p.2.1 else p.2.2 ⟨u, hv, hw⟩
        invFun := fun x ↦ (x v, x w, fun u ↦ x u.1)
        left_inv := fun ⟨_, _, _⟩ ↦ Prod.ext (by simp)
          (Prod.ext (by simp [hvw.symm]) (funext fun ⟨_, hu⟩ ↦ by simp [hu.1, hu.2]))
        right_inv := fun _ ↦ funext fun u ↦ by
          by_cases hv : u = v; · simp [hv]
          · by_cases hw : u = w; · simp [hw, hvw.symm]
            · simp [hv, hw] }
    rw [← Fintype.sum_equiv eTwo _ _ (fun _ ↦ rfl), kernelRectIntegral_def,
      ← integral_indicator (MeasurableSet.of_discrete.prod MeasurableSet.of_discrete),
      integral_prod _ Integrable.of_finite]
    simp only [Fintype.sum_prod_type, rootedTwoDensity_def,
      integral_fintype Integrable.of_finite, Finset.mul_sum, smul_eq_mul]
    refine Finset.sum_congr rfl fun x₀ _ ↦ Finset.sum_congr rfl fun y₀ _ ↦ ?_
    have hw : w ∈ Finset.univ.erase v := Finset.mem_erase.mpr ⟨hvw.symm, Finset.mem_univ w⟩
    have hf : ∀ z, (∏ u : V, f u (eTwo (x₀, y₀, z) u)) =
        A.indicator (1 : Ω → ℝ) x₀ * B.indicator (1 : Ω → ℝ) y₀ := fun z ↦ by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v),
        ← Finset.mul_prod_erase (Finset.univ.erase v) _ hw,
        Finset.prod_eq_one (fun u hu ↦ by
          simp [f, (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1,
            (Finset.mem_erase.mp hu).1]), mul_one]
      simp [f, eTwo, hvw.symm]
    by_cases hx : x₀ ∈ A <;> by_cases hy : y₀ ∈ B
    · simp only [Set.mem_prod, hx, hy, and_self, Set.indicator_of_mem, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [edgeFinset_fromEdgeSet_subset hJ]
      have hμ : (Measure.pi fun _ : V ↦ μ).real {eTwo (x₀, y₀, z)} =
          μ.real {x₀} * μ.real {y₀} *
            (Measure.pi fun _ : {u : V // u ≠ v ∧ u ≠ w} ↦ μ).real {z} := by
        rw [pi_real_singleton, pi_real_singleton,
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v),
          ← Finset.mul_prod_erase (Finset.univ.erase v) _ hw, ← mul_assoc,
          Finset.prod_subtype (p := fun u : V ↦ u ≠ v ∧ u ≠ w)
            ((Finset.univ.erase v).erase w) (fun _ ↦ by simp [and_comm])
            (fun u ↦ μ.real {eTwo (x₀, y₀, z) u})]
        exact congrArg₂ (· * ·) (by simp [eTwo, hvw.symm])
          (Finset.prod_congr rfl fun ⟨_, hu⟩ _ ↦ by simp [eTwo, hu.1, hu.2])
      rw [hμ, hf z]; simp [hx, hy, eTwo]; ring
    · simp [Set.mem_prod, hx, hy, hf]
    · simp [Set.mem_prod, hx, hy, hf]
    · simp [Set.mem_prod, hx, hy, hf]
  rw [hrect, pi_splitOne μ l₀]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  let eF : ({u : V // u ≠ l₀} → Ω) → Sym2 V → ℝ := fun z' ed ↦
    Sym2.lift ⟨fun p q ↦ if hp : p = l₀ then 0 else if hq : q = l₀ then 0 else
      K (z' ⟨p, hp⟩) (z' ⟨q, hq⟩),
      fun p q ↦ by by_cases hp : p = l₀ <;> by_cases hq : q = l₀ <;> simp [hp, hq, hKs]⟩ ed
  have hterm : ∀ z' : {u : V // u ≠ l₀} → Ω,
      (∑ a : Ω, μ.real {a} * ((Measure.pi fun _ ↦ μ).real {z'} *
          ((∏ ed ∈ J, kernelEdgeFactor K (fun u ↦ if h : u = l₀ then a else z' ⟨u, h⟩) ed) *
            ∏ u : V, f u (if h : u = l₀ then a else z' ⟨u, h⟩)))) =
        (Measure.pi fun _ ↦ μ).real {z'} * (∏ ed ∈ J.erase s(c₀, l₀), eF z' ed) *
          (∏ u : {u : V // u ≠ l₀}, f u.1 (z' u)) *
          kernelOp μ K (fun _ ↦ 1) (z' ⟨c₀, hcl⟩) := fun z' ↦ by
    have hJ' : ∀ a : Ω, (∏ ed ∈ J, kernelEdgeFactor K
        (fun u ↦ if h : u = l₀ then a else z' ⟨u, h⟩) ed) =
        K (z' ⟨c₀, hcl⟩) a * ∏ ed ∈ J.erase s(c₀, l₀), eF z' ed := fun a ↦ by
      rw [← Finset.mul_prod_erase J _ hinc, kernelEdgeFactor_mk_of_symm hKs]
      simp only [hcl, ↓reduceDIte]
      congr 1; refine Finset.prod_congr rfl fun ed hed ↦ ?_
      rcases ed with ⟨p, q⟩
      have hnl := hoth s(p, q) (Finset.mem_of_mem_erase hed) (Finset.ne_of_mem_erase hed)
      have hp : p ≠ l₀ := fun h ↦ hnl (by simp [h])
      have hq : q ≠ l₀ := fun h ↦ hnl (by simp [h])
      simp [eF, kernelEdgeFactor_mk_of_symm hKs, hp, hq]
    have hf' : ∀ a : Ω, (∏ u : V, f u (if h : u = l₀ then a else z' ⟨u, h⟩)) =
        ∏ u : {u : V // u ≠ l₀}, f u.1 (z' u) := fun a ↦ by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l₀)]
      simp only [↓reduceDIte, show f l₀ a = 1 by simp [f, hlv, hlw], one_mul]
      rw [Finset.prod_subtype (p := fun u : V ↦ u ≠ l₀) (Finset.univ.erase l₀)
        (fun _ ↦ by simp [Finset.mem_erase])
        (fun u ↦ f u (if h : u = l₀ then a else z' ⟨u, h⟩))]
      exact Finset.prod_congr rfl fun u _ ↦ by simp [u.2]
    simp_rw [hJ', hf', kernelOp_def, int_eq_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hterm]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun z' _ ↦ ?_).trans_eq
    (pi_eval_sum μ ⟨c₀, hcl⟩ (fun x ↦ |kernelOp μ K (fun _ ↦ 1) x|)))
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg measureReal_nonneg]
  have hb1 : |∏ ed ∈ J.erase s(c₀, l₀), eF z' ed| ≤ 1 := by
    rw [Finset.abs_prod]; exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun ed _ ↦ by
      rcases ed with ⟨p, q⟩; dsimp only [eF]; simp only [Sym2.lift_mk]; split_ifs <;> simp [hKb]
  have hb2 : |∏ u : {u : V // u ≠ l₀}, f u.1 (z' u)| ≤ 1 := by
    rw [Finset.abs_prod]; exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun u _ ↦ by
      dsimp only [f]; split_ifs
      · by_cases hx : z' u ∈ A <;> simp [hx]
      · by_cases hx : z' u ∈ B <;> simp [hx]
      · norm_num
  have h12 : |∏ ed ∈ J.erase s(c₀, l₀), eF z' ed| * |∏ u : {u : V // u ≠ l₀}, f u.1 (z' u)| ≤ 1 :=
    (mul_le_mul hb1 hb2 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  calc (Measure.pi fun _ ↦ μ).real {z'} * |∏ ed ∈ J.erase s(c₀, l₀), eF z' ed| *
          |∏ u : {u : V // u ≠ l₀}, f u.1 (z' u)| * |kernelOp μ K (fun _ ↦ 1) (z' ⟨c₀, hcl⟩)|
      = (Measure.pi fun _ ↦ μ).real {z'} *
          (|∏ ed ∈ J.erase s(c₀, l₀), eF z' ed| * |∏ u : {u : V // u ≠ l₀}, f u.1 (z' u)|) *
          |kernelOp μ K (fun _ ↦ 1) (z' ⟨c₀, hcl⟩)| := by ring
    _ ≤ (Measure.pi fun _ ↦ μ).real {z'} * 1 * |kernelOp μ K (fun _ ↦ 1) (z' ⟨c₀, hcl⟩)| := by
          gcongr
    _ = (Measure.pi fun _ ↦ μ).real {z'} * |kernelOp μ K (fun _ ↦ 1) (z' ⟨c₀, hcl⟩)| := by ring

private lemma cutNorm_rootedTwo_star_other {Ω V : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Fintype V] [DecidableEq V] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {H : SimpleGraph V} [DecidableRel H.Adj]
    {K : Ω → Ω → ℝ} (hKs : ∀ x y, K x y = K y x) (hKb : ∀ x y, |K x y| ≤ 1)
    {J : Finset (Sym2 V)} (hJ : J ⊆ H.edgeFinset) (hJs : isStarEdges J) {v w : V} (hvw : v ≠ w)
    (h1 : J ≠ {s(v, w)}) (h2 : ¬ ∃ c : V, J = {s(c, v), s(c, w)}) :
    let F := SimpleGraph.fromEdgeSet (J : Set (Sym2 V))
    let _ : DecidableRel F.Adj := Classical.decRel _
    kernelCutNorm μ (rootedTwoDensity μ F K v w) ≤ ∫ x, |kernelOp μ K (fun _ ↦ 1) x| ∂μ := by
  rcases hJs with ⟨hJne, c, hc⟩
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Finset.card_pos.mpr hJne)) with hc1 | hc2
  · obtain ⟨e₀, hJe₀⟩ := Finset.card_eq_one.mp hc1.symm
    subst hJe₀
    rcases e₀ with ⟨p, q⟩
    have hpq : p ≠ q :=
      H.ne_of_adj (SimpleGraph.mem_edgeFinset.mp (hJ (Finset.mem_singleton_self _)))
    have hex : (p ≠ v ∧ p ≠ w) ∨ (q ≠ v ∧ q ≠ w) := by
      by_contra! hall
      by_cases hpv : p = v
      · by_cases hqv : q = v
        · exact hpq (hpv.trans hqv.symm)
        · exact h1 (by rw [hpv, hall.2 hqv])
      · have hpw : p = w := hall.1 hpv
        by_cases hqv : q = v
        · exact h1 (by rw [hpw, hqv, Sym2.eq_swap])
        · exact hpq (hpw.trans (hall.2 hqv).symm)
    rcases hex with ⟨hpv, hpw⟩ | ⟨hqv, hqw⟩
    · exact cutNorm_rootedTwo_leaf μ hKs hKb hJ hvw p hpv hpw q hpq.symm (by simp [Sym2.eq_swap])
        (fun _ hed hne ↦ absurd ((Finset.mem_singleton.mp hed).trans Sym2.eq_swap) hne)
    · exact cutNorm_rootedTwo_leaf μ hKs hKb hJ hvw q hqv hqw p hpq (Finset.mem_singleton_self _)
        (fun _ hed hne ↦ absurd (Finset.mem_singleton.mp hed) hne)
  · have hex : ∃ l₀ : V, l₀ ≠ v ∧ l₀ ≠ w ∧ s(c, l₀) ∈ J := by
      by_contra! hall
      have hsub : J ⊆ {s(c, v), s(c, w)} := fun e he ↦ by
        rcases e with ⟨p, q⟩
        rcases Sym2.mem_iff.mp (hc s(p, q) he) with hcp | hcq
        · subst hcp
          by_cases hqv : q = v
          · simp [hqv]
          · have hqw : q = w := by_contra fun hqw ↦ hall q hqv hqw he
            simp [hqw]
        · subst hcq
          by_cases hpv : p = v
          · simp [hpv, Sym2.eq_swap]
          · have hpw : p = w :=
              by_contra fun hpw ↦ hall p hpv hpw (by simpa [Sym2.eq_swap] using he)
            simp [hpw, Sym2.eq_swap]
      have hle2 : ({s(c, v), s(c, w)} : Finset (Sym2 V)).card ≤ 2 := Finset.card_le_two
      exact h2 ⟨c, Finset.eq_of_subset_of_card_le hsub (by omega)⟩
    obtain ⟨l₀, hlv, hlw, hinc⟩ := hex
    have hcl : c ≠ l₀ := H.ne_of_adj (SimpleGraph.mem_edgeFinset.mp (hJ hinc))
    refine cutNorm_rootedTwo_leaf μ hKs hKb hJ hvw l₀ hlv hlw c hcl hinc fun ed hed hne hl ↦ ?_
    rcases ed with ⟨p, q⟩
    rcases Sym2.mem_iff.mp (hc s(p, q) hed) with hcp | hcq <;>
      rcases Sym2.mem_iff.mp hl with hlp | hlq
    · exact hcl (hcp.trans hlp.symm)
    · subst hcp hlq; exact hne rfl
    · subst hcq hlp; exact hne Sym2.eq_swap
    · exact hcl (hcq.trans hlq.symm)

/-- Elementary pointwise, `L¹`, mean, and moment bounds for the centered degree deviation
`a = T_U 1` where `U = W - p`. -/
theorem abasic_bounds {Ω : Type*} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {W : Ω → Ω → ℝ}
    (hW01 : ∀ x y, W x y ∈ Set.Icc (0 : ℝ) 1) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    let K := fun x y ↦ W x y - p; let a := kernelOp μ K (fun _ ↦ 1)
    (∀ x, |a x| ≤ 1 ∧ -p ≤ a x) ∧ (∫ x, |a x| ∂μ ≤ 4 * kernelCutNorm μ K) ∧
      (|∫ x, a x ∂μ| ≤ kernelCutNorm μ K) ∧
      (∀ k : ℕ, 1 ≤ k → |∫ x, a x ^ k ∂μ| ≤ ∫ x, |a x| ∂μ) ∧
      (∀ k : ℕ, 2 ≤ k → ∫ x, |a x ^ k| ∂μ ≤ ∫ x, a x ^ 2 ∂μ) := by
  let _instΩ : Fintype Ω := Fintype.ofFinite Ω
  let K := fun x y ↦ W x y - p; let a := kernelOp μ K (fun _ ↦ 1)
  have ha : ∀ x, |a x| ≤ 1 ∧ -p ≤ a x := fun x ↦ by
    have hl : -p ≤ a x := by
      have hc : (∫ _y : Ω, -p ∂μ) = -p := by simp
      dsimp only [a]; rw [← hc, kernelOp_def]
      exact integral_mono (integrable_const _) Integrable.of_finite fun y ↦ by
        simp [K]; linarith [(hW01 x y).1]
    have hh : a x ≤ 1 - p := by
      have hc : (∫ _y : Ω, 1 - p ∂μ) = 1 - p := by simp
      dsimp only [a]; rw [← hc, kernelOp_def]
      exact integral_mono Integrable.of_finite (integrable_const _) fun y ↦ by
        simp [K]; linarith [(hW01 x y).2]
    exact ⟨abs_le.2 ⟨by linarith [hp.2], by linarith [hp.1]⟩, hl⟩
  have h1 : ∫ x, |a x| ∂μ ≤ 4 * kernelCutNorm μ K := by
    have _ := nonempty_prob μ
    simpa [a, show (⨆ _x : Ω, |(1 : ℝ)|) = 1 by simp [ciSup_const]] using
      integral_abs_kernelOp_le μ K (fun _ ↦ 1)
  have hμ : |∫ x, a x ∂μ| ≤ kernelCutNorm μ K := by
    have heq : ∫ x, a x ∂μ = kernelRectIntegral μ K Set.univ Set.univ := by
      rw [kernelRectIntegral_def,
        ← integral_indicator (MeasurableSet.of_discrete.prod MeasurableSet.of_discrete),
        integral_prod _ Integrable.of_finite]
      simp only [a, kernelOp_def, int_eq_sum, mul_one, Finset.mul_sum, Set.mem_univ, Set.mem_prod,
        and_self, Set.indicator_of_mem]
    rw [heq]; exact abs_kernelRectIntegral_le_kernelCutNorm μ K Set.univ Set.univ
  refine ⟨ha, h1, hμ, fun k hk ↦ abs_integral_le_integral_abs.trans
      (integral_mono Integrable.of_finite.abs Integrable.of_finite.abs fun x ↦ by
        rw [abs_pow]; exact pow_le_of_le_one (abs_nonneg _) (ha x).1 (by omega)),
    fun k hk ↦ integral_mono Integrable.of_finite.abs Integrable.of_finite fun x ↦ by
      rw [abs_pow, ← sq_abs (a x)]; exact pow_le_pow_of_le_one (abs_nonneg _) (ha x).1 hk⟩

private lemma cutNorm_sum_le {Ω ι : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (s : Finset ι) (F : ι → Ω → Ω → ℝ) :
    kernelCutNorm μ (fun x y ↦ ∑ i ∈ s, F i x y) ≤ ∑ i ∈ s, kernelCutNorm μ (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact kernelCutNorm_le_of_abs_le μ fun _ _ ↦ by simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (kernelCutNorm_add_le μ (F a) _).trans (add_le_add le_rfl ih)

/-- Exact one-root star expansion identity decomposing `r * R_H` into `Φ_H(a)`, mean and star
operator terms, and nonstar spanning subgraphs. -/
theorem star_one_root_identity {Ω V : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Fintype V] [DecidableEq V] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (H : SimpleGraph V) [DecidableRel H.Adj] (hH : H.edgeFinset.Nonempty)
    (W : Ω → Ω → ℝ) (hWs : ∀ x y, W x y = W y x) (p : ℝ)
    [DecidablePred (fun J : Finset (Sym2 V) ↦ J.Nonempty ∧ ¬ isStarEdges J)] :
    let K := fun x y ↦ W x y - p; let a := kernelOp μ K (fun _ ↦ 1)
    let m := H.edgeFinset.card; let r := Fintype.card V
    ∀ x : Ω, (r : ℝ) * avgRootedOneDensity μ H W p x =
      starDegreePoly H p (a x) +
        ((m : ℝ) * ((r : ℝ) - 2) * p ^ (m - 1) * ∫ y, a y ∂μ +
          ∑ k ∈ Finset.Icc 2 m, (starCount H k : ℝ) * p ^ (m - k) *
            ((k : ℝ) * kernelOp μ K (fun y ↦ a y ^ (k - 1)) x +
              ((r : ℝ) - k - 1) * ∫ y, a y ^ k ∂μ)) +
        ∑ J ∈ H.edgeFinset.powerset.filter (fun J ↦ J.Nonempty ∧ ¬ isStarEdges J),
          p ^ (m - J.card) *
            let F := SimpleGraph.fromEdgeSet (J : Set (Sym2 V))
            let _ : DecidableRel F.Adj := Classical.decRel _
            ∑ v : V, rootedOneDensity μ F K v x := by
  classical
  intro K a m r x
  have hr_ne : (r : ℝ) ≠ 0 := by have := two_le_card_of_edgeFinset_nonempty hH; positivity
  have hL : (r : ℝ) * avgRootedOneDensity μ H W p x =
      ∑ J ∈ H.edgeFinset.powerset.filter Finset.Nonempty, p ^ (m - J.card) *
        let F := SimpleGraph.fromEdgeSet (J : Set (Sym2 V))
        let _ : DecidableRel F.Adj := Classical.decRel _
        ∑ v : V, rootedOneDensity μ F K v x := by
    rw [avgRootedOneDensity_def, mul_sub, ← mul_assoc, mul_inv_cancel₀ hr_ne, one_mul,
      show (r : ℝ) * p ^ H.edgeFinset.card = ∑ _v : V, p ^ H.edgeFinset.card by simp [r],
      ← Finset.sum_sub_distrib]
    simp_rw [rootedOne_expand μ H W hWs p _ x]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hL, ← Finset.sum_filter_add_sum_filter_not (H.edgeFinset.powerset.filter Finset.Nonempty)
    isStarEdges]
  have hns : (H.edgeFinset.powerset.filter Finset.Nonempty).filter (fun J ↦ ¬ isStarEdges J) =
      H.edgeFinset.powerset.filter (fun J ↦ J.Nonempty ∧ ¬ isStarEdges J) := by
    ext J; simp [and_assoc]
  rw [hns]
  have hs : (H.edgeFinset.powerset.filter Finset.Nonempty).filter isStarEdges =
      H.edgeFinset.powerset.filter (fun J ↦ J.card = 1) ∪
        (Finset.Icc 2 m).biUnion
          (fun k ↦ H.edgeFinset.powerset.filter (fun J ↦ J.card = k ∧ isStarEdges J)) := by
    ext J
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_union, Finset.mem_biUnion,
      Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hsub, hne⟩, hst⟩
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Finset.card_pos.mpr hne)) with h1 | h2
      · exact Or.inl ⟨hsub, h1.symm⟩
      · exact Or.inr ⟨J.card, ⟨h2, Finset.card_le_card hsub⟩, hsub, rfl, hst⟩
    · rintro (⟨hsub, h1⟩ | ⟨k, ⟨hk2, _⟩, hsub, rfl, hst⟩)
      · rcases Finset.card_eq_one.mp h1 with ⟨⟨u, v⟩, rfl⟩
        exact ⟨⟨hsub, Finset.singleton_nonempty _⟩, ⟨Finset.singleton_nonempty _, u, fun _ he' ↦ by
          rw [Finset.mem_singleton.mp he']; simp⟩⟩
      · exact ⟨⟨hsub, Finset.card_pos.mp (by omega)⟩, hst⟩
  have hd1 : Disjoint (H.edgeFinset.powerset.filter (fun J ↦ J.card = 1))
      ((Finset.Icc 2 m).biUnion
        fun k ↦ H.edgeFinset.powerset.filter (fun J ↦ J.card = k ∧ isStarEdges J)) := by
    rw [Finset.disjoint_left]; intro J h1 h2
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Icc] at h1 h2
    rcases h2 with ⟨k, ⟨_, _⟩, _, rfl, _⟩; omega
  have hdk : ((Finset.Icc 2 m : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun k ↦ H.edgeFinset.powerset.filter (fun J ↦ J.card = k ∧ isStarEdges J)) :=
    fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      simp only [Finset.mem_filter] at h1 h2
      exact hne (h1.2.1.symm.trans h2.2.1)
  rw [hs, Finset.sum_union hd1, Finset.sum_biUnion hdk]
  have hsum1 : ∑ J ∈ H.edgeFinset.powerset.filter (fun J ↦ J.card = 1), p ^ (m - J.card) *
      (let F := SimpleGraph.fromEdgeSet (J : Set (Sym2 V))
       let _ : DecidableRel F.Adj := Classical.decRel _
       ∑ v : V, rootedOneDensity μ F K v x) =
      (m : ℝ) * p ^ (m - 1) * (2 * a x + ((r : ℝ) - 2) * ∫ y, a y ∂μ) := by
    rw [show H.edgeFinset.powerset.filter (fun J ↦ J.card = 1) =
        H.edgeFinset.image fun e ↦ ({e} : Finset (Sym2 V)) by
        ext J; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
        exact ⟨fun ⟨hsub, h1⟩ ↦ by
            rcases Finset.card_eq_one.mp h1 with ⟨e, hJe⟩
            subst hJe; exact ⟨e, hsub (Finset.mem_singleton_self e), rfl⟩,
          fun ⟨e, he, hJe⟩ ↦ by
            subst hJe; exact ⟨Finset.singleton_subset_iff.mpr he, Finset.card_singleton e⟩⟩,
      Finset.sum_image (fun _ _ _ _ h ↦ Finset.singleton_injective h)]
    have hc1 : ∑ e ∈ H.edgeFinset, p ^ (m - ({e} : Finset (Sym2 V)).card) *
        (let F := SimpleGraph.fromEdgeSet (({e} : Finset (Sym2 V)) : Set (Sym2 V))
         let _ : DecidableRel F.Adj := Classical.decRel _
         ∑ v : V, rootedOneDensity μ F K v x) =
        ∑ _e ∈ H.edgeFinset, p ^ (m - 1) *
          (2 * a x + ((r : ℝ) - 2) * ∫ y, a y ∂μ) :=
      Finset.sum_congr rfl fun e he ↦ by
        have h1 := rootedOne_singleEdge_sum μ K (fun x y ↦ by simp [K, hWs x y]) he x
        dsimp only [r, a] at h1 ⊢
        rw [Finset.card_singleton, h1]
    rw [hc1, Finset.sum_const, nsmul_eq_mul]
    dsimp only [m]; ring
  have hsumk : ∀ k ∈ Finset.Icc 2 m,
      ∑ J ∈ H.edgeFinset.powerset.filter (fun J ↦ J.card = k ∧ isStarEdges J), p ^ (m - J.card) *
        (let F := SimpleGraph.fromEdgeSet (J : Set (Sym2 V))
         let _ : DecidableRel F.Adj := Classical.decRel _
         ∑ v : V, rootedOneDensity μ F K v x) =
      (starCount H k : ℝ) * p ^ (m - k) *
        (a x ^ k + (k : ℝ) * kernelOp μ K (fun y ↦ a y ^ (k - 1)) x +
          ((r : ℝ) - k - 1) * ∫ y, a y ^ k ∂μ) := fun k hk ↦ by
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [filter_star_ge2 H hk2, Finset.sum_biUnion (disj_incEdges_powersetCard H hk2)]
    have hin : ∀ c : V, ∑ J ∈ (incEdges H c).powersetCard k, p ^ (m - J.card) *
        (let F := SimpleGraph.fromEdgeSet (J : Set (Sym2 V))
         let _ : DecidableRel F.Adj := Classical.decRel _
         ∑ v : V, rootedOneDensity μ F K v x) =
        ((H.degree c).choose k : ℝ) * p ^ (m - k) *
          (a x ^ k + (k : ℝ) * kernelOp μ K (fun y ↦ a y ^ (k - 1)) x +
            ((r : ℝ) - k - 1) * ∫ y, a y ^ k ∂μ) := fun c ↦ by
      have hck : ∑ J ∈ (incEdges H c).powersetCard k, p ^ (m - J.card) *
          (let F := SimpleGraph.fromEdgeSet (J : Set (Sym2 V))
           let _ : DecidableRel F.Adj := Classical.decRel _
           ∑ v : V, rootedOneDensity μ F K v x) =
          ∑ _J ∈ (incEdges H c).powersetCard k, p ^ (m - k) *
            (a x ^ k + (k : ℝ) * kernelOp μ K (fun y ↦ a y ^ (k - 1)) x +
              ((r : ℝ) - k - 1) * ∫ y, a y ^ k ∂μ) :=
        Finset.sum_congr rfl fun J hJ ↦ by
          have hst := rootedOne_star_sum μ K (fun x y ↦ by simp [K, hWs x y]) hJ x
          dsimp only [r, a] at hst ⊢
          rw [(Finset.mem_powersetCard.mp hJ).2, hst]
      rw [hck, Finset.sum_const, Finset.card_powersetCard, card_incEdges, nsmul_eq_mul, mul_assoc]
    simp_rw [hin, ← Finset.sum_mul, starCount_def, Nat.cast_sum]
  rw [hsum1, Finset.sum_congr rfl hsumk, starDegreePoly_def]
  dsimp only [m, r, a]
  simp_rw [mul_add, Finset.sum_add_distrib]; ring

/-- Exact two-root star expansion identity and cut-norm bound on the remainder
`r (r - 1) M_H - 2 m p^{m-1} (U + κ U^2)`. -/
theorem star_two_root_identity {Ω V : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Fintype V] [DecidableEq V] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (H : SimpleGraph V) [DecidableRel H.Adj] (hH : H.edgeFinset.Nonempty)
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (W : Ω → Ω → ℝ) (hWs : ∀ x y, W x y = W y x)
    (hW01 : ∀ x y, W x y ∈ Set.Icc (0 : ℝ) 1) {B : ℝ} (hB0 : 0 ≤ B)
    (hns : ∀ (F : SimpleGraph V) [DecidableRel F.Adj], F ≤ H → F.edgeFinset.Nonempty →
      ¬ IsStarWithIsolated F → ∀ v w : V, v ≠ w →
        kernelCutNorm μ (rootedTwoDensity μ F (fun x y ↦ W x y - p) v w) ≤ B) :
    let K := fun x y ↦ W x y - p; let m := H.edgeFinset.card; let r := Fintype.card V
    let R₂ : Ω → Ω → ℝ := fun x y ↦ ((r * (r - 1) : ℕ) : ℝ) * avgRootedTwoDensity μ H W p x y -
      2 * (m : ℝ) * p ^ (m - 1) * (K x y + twoStarRatio H p * kernelComp μ K K x y)
    kernelCutNorm μ R₂ ≤
      ((r * (r - 1) : ℕ) : ℝ) * (2 ^ m : ℕ) * (B + ∫ x, |kernelOp μ K (fun _ ↦ 1) x| ∂μ) := by
  classical
  intro K m r R₂
  have hr2 : 2 ≤ r := two_le_card_of_edgeFinset_nonempty hH
  have hm1 : 1 ≤ m := Finset.card_pos.mpr hH
  have hKs : ∀ x y, K x y = K y x := fun x y ↦ by simp [K, hWs x y]
  have hKb : ∀ x y, |K x y| ≤ 1 := fun x y ↦
    abs_le.2 ⟨by linarith [(hW01 x y).1, hp.2], by linarith [(hW01 x y).2, hp.1]⟩
  let a := kernelOp μ K (fun _ ↦ 1)
  let pairs : Finset (V × V) := Finset.univ.filter fun q ↦ q.1 ≠ q.2
  have hpairs : pairs.card = r * (r - 1) := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    have hr : ∀ v : V, (∑ w : V, if v ≠ w then 1 else 0) = r - 1 := fun v ↦ by
      rw [← Finset.sum_filter,
        show Finset.univ.filter (fun w : V ↦ v ≠ w) = Finset.univ.erase v by ext w; simp [ne_comm],
        Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ v),
        Finset.card_univ]
    simp_rw [hr, Finset.sum_const, Finset.card_univ, smul_eq_mul]; rfl
  let S := pairs ×ˢ (H.edgeFinset.powerset.filter Finset.Nonempty)
  let P₁ := S.filter fun t ↦ t.2 = {s(t.1.1, t.1.2)}
  let P₂ := S.filter fun t ↦ ∃ c : V, t.2 = {s(c, t.1.1), s(c, t.1.2)}
  have hP₁c : P₁.card = 2 * m := by
    have heq : P₁ = H.edgeFinset.biUnion fun e ↦
        (pairs.filter fun q ↦ s(q.1, q.2) = e).image
          fun q ↦ (q, ({e} : Finset (Sym2 V))) := by
      ext ⟨⟨v, w⟩, J⟩
      simp only [P₁, S, pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
        Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_image]
      exact ⟨fun ⟨⟨hvw, hsub, _⟩, hJe⟩ ↦ by
          subst hJe
          exact ⟨s(v, w), hsub (Finset.mem_singleton_self _), ⟨(v, w), ⟨hvw, rfl⟩, rfl⟩⟩,
        fun ⟨e, he, ⟨⟨v', w'⟩, ⟨hvw, hse⟩, hp'⟩⟩ ↦ by
          rcases Prod.mk.inj hp' with ⟨h1, rfl⟩; rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; subst hse
          exact ⟨⟨hvw, Finset.singleton_subset_iff.mpr he, Finset.singleton_nonempty _⟩, rfl⟩⟩
    rw [heq, Finset.card_biUnion (fun e₁ _ e₂ _ hne ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩; rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩
      exact hne (Finset.singleton_injective (Prod.mk.inj h).2.symm))]
    have ht : ∀ e ∈ H.edgeFinset,
        ((pairs.filter fun q ↦ s(q.1, q.2) = e).image
          fun q ↦ (q, ({e} : Finset (Sym2 V)))).card = 2 := fun e he ↦ by
      rcases e with ⟨u₁, u₂⟩; have hu : u₁ ≠ u₂ := H.ne_of_adj (SimpleGraph.mem_edgeFinset.mp he)
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
        show pairs.filter (fun q ↦ s(q.1, q.2) = s(u₁, u₂)) = {(u₁, u₂), (u₂, u₁)} by
          ext ⟨x₁, x₂⟩
          simp only [Finset.mem_filter, pairs, Finset.mem_univ, true_and, Sym2.eq_iff,
            Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
          exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ by
            rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hu, hu.symm]⟩,
        Finset.card_pair (by intro h; exact hu (Prod.mk.inj h).1)]
    rw [Finset.sum_congr rfl ht, Finset.sum_const, smul_eq_mul, mul_comm]
  have hP₂c : P₂.card = 2 * starCount H 2 := by
    have heq : P₂ = (Finset.univ.biUnion fun c : V ↦ (incEdges H c).powersetCard 2).biUnion
        fun J ↦ (pairs.filter fun q ↦ ∃ c : V, J = {s(c, q.1), s(c, q.2)}).image
          fun q ↦ (q, J) := by
      ext ⟨⟨v, w⟩, J⟩
      simp only [P₂, S, pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
        Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_image, Finset.mem_powersetCard]
      constructor
      · rintro ⟨⟨hvw, hsub, _⟩, c, hJe⟩
        subst hJe
        have hcv : s(c, v) ∈ H.edgeFinset := hsub (Finset.mem_insert_self _ _)
        have hcw : s(c, w) ∈ H.edgeFinset :=
          hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        have hne : s(c, v) ≠ s(c, w) := fun h ↦ by
          rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
          exacts [hvw h2, H.ne_of_adj (SimpleGraph.mem_edgeFinset.mp hcw) h1]
        refine ⟨{s(c, v), s(c, w)}, ⟨c, fun e he ↦ ?_, Finset.card_pair hne⟩,
          (v, w), ⟨hvw, c, rfl⟩, rfl⟩
        rcases Finset.mem_insert.mp he with rfl | he'
        · exact mem_incEdges.mpr ⟨hcv, by simp⟩
        · rw [Finset.mem_singleton.mp he']; exact mem_incEdges.mpr ⟨hcw, by simp⟩
      · rintro ⟨J', ⟨c, hJi, hJ2⟩, ⟨v', w'⟩, ⟨hvw, c', hJe⟩, hp'⟩
        rcases Prod.mk.inj hp' with ⟨h1, rfl⟩; rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
        exact ⟨⟨hvw, fun e he ↦ (mem_incEdges.mp (hJi he)).1, Finset.card_pos.mp (by omega)⟩,
          c', hJe⟩
    rw [heq, Finset.card_biUnion (fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩; rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩
      exact hne (Prod.mk.inj h).2.symm)]
    have ht : ∀ J ∈ Finset.univ.biUnion (fun c : V ↦ (incEdges H c).powersetCard 2),
        ((pairs.filter fun q ↦ ∃ c : V, J = {s(c, q.1), s(c, q.2)}).image fun q ↦ (q, J)).card =
          2 := fun J hJ ↦ by
      rcases Finset.mem_biUnion.mp hJ with ⟨c, _, hJc⟩
      rcases Finset.mem_powersetCard.mp hJc with ⟨hJi, hJ2⟩
      rcases Finset.card_eq_two.mp hJ2 with ⟨e₁, e₂, he12, rfl⟩
      have h1 := mem_incEdges.mp (hJi (Finset.mem_insert_self _ _))
      have h2 := mem_incEdges.mp (hJi (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      rcases Sym2.mem_iff_exists.mp h1.2 with ⟨l₁, rfl⟩
      rcases Sym2.mem_iff_exists.mp h2.2 with ⟨l₂, rfl⟩
      have hl12 : l₁ ≠ l₂ := fun h ↦ he12 (by rw [h])
      have hcl1 : c ≠ l₁ := H.ne_of_adj (SimpleGraph.mem_edgeFinset.mp h1.1)
      have hcl2 : c ≠ l₂ := H.ne_of_adj (SimpleGraph.mem_edgeFinset.mp h2.1)
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1)]
      have hf : pairs.filter (fun q ↦ ∃ c' : V,
          ({s(c, l₁), s(c, l₂)} : Finset (Sym2 V)) = {s(c', q.1), s(c', q.2)}) =
          {(l₁, l₂), (l₂, l₁)} := by
        ext ⟨x₁, x₂⟩
        simp only [Finset.mem_filter, pairs, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨hab, c', hce⟩
          have hc' : c' = c := star_center_uniq (by rw [Finset.card_pair he12])
            (fun e he ↦ by
              rw [hce] at he
              rcases Finset.mem_insert.mp he with rfl | he'
              · simp
              · rw [Finset.mem_singleton.mp he']; simp)
            (fun e he ↦ by
              rcases Finset.mem_insert.mp he with rfl | he'
              · simp
              · rw [Finset.mem_singleton.mp he']; simp)
          subst hc'
          have hmem : ∀ z, s(c', z) ∈ ({s(c', l₁), s(c', l₂)} : Finset (Sym2 V)) →
              z = l₁ ∨ z = l₂ := fun z hz ↦ by
            rcases Finset.mem_insert.mp hz with h | h
            · rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
              exacts [Or.inl h2, absurd h1 hcl1]
            · rcases Sym2.eq_iff.mp (Finset.mem_singleton.mp h) with ⟨_, h2⟩ | ⟨h1, _⟩
              exacts [Or.inr h2, absurd h1 hcl2]
          rcases hmem x₁ (hce ▸ Finset.mem_insert_self _ _) with rfl | rfl <;>
            rcases hmem x₂ (hce ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) with
              rfl | rfl
          · exact absurd rfl hab
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact absurd rfl hab
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          exacts [⟨hl12, c, rfl⟩, ⟨hl12.symm, c, Finset.pair_comm _ _⟩]
      rw [hf, Finset.card_pair (by intro h; exact hl12 (Prod.mk.inj h).1)]
    rw [Finset.sum_congr rfl ht, Finset.sum_const, smul_eq_mul, mul_comm,
      Finset.card_biUnion (disj_incEdges_powersetCard H le_rfl)]
    congr 1; simp_rw [Finset.card_powersetCard, card_incEdges, starCount_def]
  have hP12 : Disjoint P₁ P₂ := Finset.disjoint_left.mpr fun t h1 h2 ↦ by
    rcases t with ⟨⟨v, w⟩, J⟩
    have h1' : J = {s(v, w)} := (Finset.mem_filter.mp h1).2
    rcases (Finset.mem_filter.mp h2).2 with ⟨c, h2'⟩
    dsimp only at h2'
    have hS := (Finset.mem_filter.mp h2).1
    have hvw : v ≠ w := (Finset.mem_filter.mp (Finset.mem_product.mp hS).1).2
    have hsub : J ⊆ H.edgeFinset :=
      Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_product.mp hS).2).1
    have hcw : s(c, w) ∈ H.edgeFinset :=
      hsub (h2'.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hne : s(c, v) ≠ s(c, w) := fun h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hvw h2
      · exact H.ne_of_adj (SimpleGraph.mem_edgeFinset.mp hcw) h1
    have hc2 : J.card = 2 := by rw [h2', Finset.card_pair hne]
    rw [h1', Finset.card_singleton] at hc2; omega
  let Prem := S \ (P₁ ∪ P₂)
  have hR₂eq : R₂ = fun x y ↦ ∑ t ∈ Prem, p ^ (m - t.2.card) *
      let F := SimpleGraph.fromEdgeSet (t.2 : Set (Sym2 V))
      let _ : DecidableRel F.Adj := Classical.decRel _
      rootedTwoDensity μ F K t.1.1 t.1.2 x y := funext fun x ↦ funext fun y ↦ by
    have hrr : ((r * (r - 1) : ℕ) : ℝ) ≠ 0 := by
      have : 0 < r * (r - 1) := Nat.mul_pos (by omega) (by omega); positivity
    have hL : ((r * (r - 1) : ℕ) : ℝ) * avgRootedTwoDensity μ H W p x y =
        ∑ t ∈ S, p ^ (m - t.2.card) * let F := SimpleGraph.fromEdgeSet (t.2 : Set (Sym2 V))
          let _ : DecidableRel F.Adj := Classical.decRel _
          rootedTwoDensity μ F K t.1.1 t.1.2 x y := by
      rw [avgRootedTwoDensity_def, mul_sub, ← mul_assoc, mul_inv_cancel₀ hrr, one_mul,
        show (∑ v : V, ∑ w : V, if v = w then 0 else rootedTwoDensity μ H W v w x y) =
          ∑ q ∈ pairs, rootedTwoDensity μ H W q.1 q.2 x y by
          rw [Finset.sum_filter, Fintype.sum_prod_type]
          exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w _ ↦ by
            by_cases h : v = w <;> simp [h],
        show ((r * (r - 1) : ℕ) : ℝ) * p ^ H.edgeFinset.card =
          ∑ _q ∈ pairs, p ^ H.edgeFinset.card by
          rw [Finset.sum_const, hpairs, nsmul_eq_mul], ← Finset.sum_sub_distrib]
      simp_rw [rootedTwo_expand μ H W hWs p _ _ x y]; rw [Finset.sum_product]
    dsimp only [R₂]
    have hsub12 : P₁ ∪ P₂ ⊆ S := Finset.union_subset
      (fun _ ht ↦ (Finset.mem_filter.mp ht).1) (fun _ ht ↦ (Finset.mem_filter.mp ht).1)
    rw [hL, ← Finset.sum_sdiff hsub12, Finset.sum_union hP12]
    have hP1s : (∑ t ∈ P₁, p ^ (m - t.2.card) *
        let F := SimpleGraph.fromEdgeSet (t.2 : Set (Sym2 V))
        let _ : DecidableRel F.Adj := Classical.decRel _
        rootedTwoDensity μ F K t.1.1 t.1.2 x y) = 2 * (m : ℝ) * p ^ (m - 1) * K x y := by
      have ht1 : ∀ t ∈ P₁, p ^ (m - t.2.card) *
          (let F := SimpleGraph.fromEdgeSet (t.2 : Set (Sym2 V))
           let _ : DecidableRel F.Adj := Classical.decRel _
           rootedTwoDensity μ F K t.1.1 t.1.2 x y) = p ^ (m - 1) * K x y := fun t ht ↦ by
        rcases t with ⟨⟨v, w⟩, J⟩
        have hS := (Finset.mem_filter.mp ht).1
        have hJe : J = {s(v, w)} := (Finset.mem_filter.mp ht).2
        subst hJe
        have hvw : v ≠ w := (Finset.mem_filter.mp (Finset.mem_product.mp hS).1).2
        have he : s(v, w) ∈ H.edgeFinset :=
          Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_product.mp hS).2).1
            (Finset.mem_singleton_self _)
        have h1 := rootedTwo_singleEdge μ K hKs hvw he x y
        dsimp only at h1 ⊢
        rw [Finset.card_singleton, h1]
      rw [Finset.sum_congr rfl ht1, Finset.sum_const, hP₁c, nsmul_eq_mul]; push_cast; ring
    have hP2s : (∑ t ∈ P₂, p ^ (m - t.2.card) *
        let F := SimpleGraph.fromEdgeSet (t.2 : Set (Sym2 V))
        let _ : DecidableRel F.Adj := Classical.decRel _
        rootedTwoDensity μ F K t.1.1 t.1.2 x y) =
        2 * (m : ℝ) * p ^ (m - 1) * (twoStarRatio H p * kernelComp μ K K x y) := by
      by_cases hm_eq : m = 1
      · have hs0 := starCount_two_zero_of_card_eq_one H hm_eq
        have hP2e : P₂ = ∅ := Finset.card_eq_zero.mp (by rw [hP₂c, hs0])
        rw [hP2e, Finset.sum_empty, twoStarRatio_def, hs0]; simp
      · have ht : ∀ t ∈ P₂, p ^ (m - t.2.card) *
            (let F := SimpleGraph.fromEdgeSet (t.2 : Set (Sym2 V))
             let _ : DecidableRel F.Adj := Classical.decRel _
             rootedTwoDensity μ F K t.1.1 t.1.2 x y) =
            p ^ (m - 2) * kernelComp μ K K x y := fun t ht ↦ by
          rcases t with ⟨⟨v, w⟩, J⟩
          have hS := (Finset.mem_filter.mp ht).1
          rcases (Finset.mem_filter.mp ht).2 with ⟨c, hJe⟩
          dsimp only at hJe; subst hJe
          have hvw : v ≠ w := (Finset.mem_filter.mp (Finset.mem_product.mp hS).1).2
          have hsub : ({s(c, v), s(c, w)} : Finset (Sym2 V)) ⊆ H.edgeFinset :=
            Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_product.mp hS).2).1
          have hcv := hsub (Finset.mem_insert_self _ _)
          have hcw := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          have hne : s(c, v) ≠ s(c, w) := fun h ↦ by
            rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
            exacts [hvw h2, H.ne_of_adj (SimpleGraph.mem_edgeFinset.mp hcw) h1]
          have h2 := rootedTwo_starLeaves μ K hKs hvw hcv hcw x y
          dsimp only at h2 ⊢
          rw [Finset.card_pair hne, h2]
        rw [Finset.sum_congr rfl ht, Finset.sum_const, hP₂c, nsmul_eq_mul, twoStarRatio_def,
          show p ^ (m - 1) = p ^ (m - 2) * p by
            conv_lhs => rw [show m - 1 = (m - 2) + 1 by omega, pow_succ]]
        have hm_ne : (m : ℝ) ≠ 0 := by positivity
        have hp_ne : p ≠ 0 := hp.1.ne'
        dsimp only [m] at hm_ne ⊢
        push_cast; field_simp [hm_ne, hp_ne]
    rw [hP1s, hP2s]; ring
  rw [hR₂eq]
  have hcard : Prem.card ≤ r * (r - 1) * 2 ^ m :=
    (Finset.card_le_card Finset.sdiff_subset).trans ((Finset.card_product _ _).trans_le (by
      rw [hpairs]; exact Nat.mul_le_mul_left _
        ((Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_powerset _))))
  have ht : ∀ t ∈ Prem, kernelCutNorm μ (fun x y ↦ p ^ (m - t.2.card) *
      let F := SimpleGraph.fromEdgeSet (t.2 : Set (Sym2 V))
      let _ : DecidableRel F.Adj := Classical.decRel _
      rootedTwoDensity μ F K t.1.1 t.1.2 x y) ≤ B + ∫ x, |a x| ∂μ := fun t ht ↦ by
    rcases t with ⟨⟨v, w⟩, J⟩; dsimp only
    rcases Finset.mem_sdiff.mp ht with ⟨hS, hnot⟩
    have hvw : v ≠ w := (Finset.mem_filter.mp (Finset.mem_product.mp hS).1).2
    have hJne : J.Nonempty := (Finset.mem_filter.mp (Finset.mem_product.mp hS).2).2
    have hJs : J ⊆ H.edgeFinset :=
      Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_product.mp hS).2).1
    rw [kernelCutNorm_smul, abs_of_nonneg (pow_nonneg hp.1.le _)]
    refine (mul_le_of_le_one_left (kernelCutNorm_nonneg _ _) (pow_le_one₀ hp.1.le hp.2.le)).trans ?_
    have ha0' : 0 ≤ ∫ x, |a x| ∂μ := integral_nonneg fun _ ↦ abs_nonneg _
    by_cases hst : isStarEdges J
    · have h1 := cutNorm_rootedTwo_star_other μ hKs hKb hJs hst hvw
        (fun h ↦ hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hS, h⟩)))
        (fun h ↦ hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hS, h⟩)))
      dsimp only at h1
      linarith
    · let F := SimpleGraph.fromEdgeSet (J : Set (Sym2 V))
      let _ : DecidableRel F.Adj := Classical.decRel _
      have h1 := hns F (fromEdgeSet_le_of_subset hJs)
        (by dsimp only [F]; rw [edgeFinset_fromEdgeSet_subset hJs]; exact hJne)
        ((isStarEdges_iff_isStarWithIsolated hJs hJne).not.mp hst) v w hvw
      linarith
  calc kernelCutNorm μ (fun x y ↦ ∑ t ∈ Prem, p ^ (m - t.2.card) *
          let F := SimpleGraph.fromEdgeSet (t.2 : Set (Sym2 V))
          let _ : DecidableRel F.Adj := Classical.decRel _
          rootedTwoDensity μ F K t.1.1 t.1.2 x y)
      ≤ ∑ t ∈ Prem, kernelCutNorm μ (fun x y ↦ p ^ (m - t.2.card) *
          let F := SimpleGraph.fromEdgeSet (t.2 : Set (Sym2 V))
          let _ : DecidableRel F.Adj := Classical.decRel _
          rootedTwoDensity μ F K t.1.1 t.1.2 x y) := cutNorm_sum_le μ Prem _
    _ ≤ (Prem.card : ℝ) * (B + ∫ x, |a x| ∂μ) :=
        (Finset.sum_le_sum ht).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    _ ≤ ((r * (r - 1) : ℕ) : ℝ) * (2 ^ m : ℕ) * (B + ∫ x, |a x| ∂μ) := by
        refine mul_le_mul_of_nonneg_right ?_
          (add_nonneg hB0 (integral_nonneg fun _ ↦ abs_nonneg _))
        exact_mod_cast hcard

end StarHelpers

end Papers.arxiv_2610_39317

end

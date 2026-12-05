module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Jleli, Bessem Samet, "A capacitary
   approach to Lyapunov-type inequalities for elliptic problems on weighted graphs",
   arXiv:2607.08405, https://arxiv.org/abs/2607.08405. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.WeightedGraph.Metric
public import Papers.arxiv_2607_08405.CapacitaryLyapunov

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Radial Path Weighted Graphs, Capacitary Scales, and Lyapunov Inequalities

Weighted radial path graph on $\mathbb{N}$ of effective dimension $D > 1$, metric ball and volume
growth bounds, radial outer radius $\tau_\Omega$, capacitary-radius estimates in the supercritical
($p > D$), critical ($p = D$), and subcritical ($1 < p < D$, $s > D / p$) regimes, and the
resulting radial Lyapunov-type inequalities (`arXiv:2607.08405`), proved under standard Lean
axioms.

## Main declarations

- **Radial path weighted graph, metric balls, and outer radius**: `radialMeasure`,
  `radialMeasure_pos`, `radialWeight`, `isEdgeWeight_radialWeight`, `radialWeight_step`,
  `natRayGraph_dist_eq`, `natRayGraph_ball_zero_eq`, `radialMeasure_ball_zero_bounds`,
  `radialOuterRadius`, `radialOuterRadius_le_iff_subset_ball`, `pEnergy_natRayGraph_eq`,
  `sum_range_le_pEnergy_natRayGraph`, `sum_range_inv_le_log`.
- **Capacitary-radius upper bounds**: `prop_radial_path_cap_supercrit`,
  `prop_radial_path_cap_crit`, `prop_radial_path_cap_subcrit`, `prop_radial_path_cap_scales`.
- **Radial Lyapunov-type inequalities**: `thm_radial_path_lyap_supercrit`,
  `thm_radial_path_lyap_crit`, `thm_radial_path_lyap_subcrit`, `thm_radial_path_lyap`.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2607.08405`):
- Section 3.3: `radialMeasure`, `radialWeight`,
  `isEdgeWeight_radialWeight`, `natRayGraph_dist_eq`, `natRayGraph_ball_zero_eq`,
  `radialMeasure_ball_zero_bounds`, `radialOuterRadius`, `radialOuterRadius_le_iff_subset_ball`,
  `pEnergy_natRayGraph_eq`.
- Section 3.3 and Section 5.3: `prop_radial_path_cap_supercrit`,
  `prop_radial_path_cap_crit`, `prop_radial_path_cap_subcrit`, `prop_radial_path_cap_scales`.
- Section 3.3: `thm_radial_path_lyap_supercrit`,
  `thm_radial_path_lyap_crit`, `thm_radial_path_lyap_subcrit`, `thm_radial_path_lyap`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_08405

/-! ### Radial Path Weighted Graph Setup, Metric Balls, and Outer Radius -/

section RadialPathSetup

/-- Vertex measure `μ(n) = (n + 1) ^ (D - 1)` on the radial path graph of effective dimension
`D`. -/
noncomputable def radialMeasure (D : ℝ) (n : ℕ) : ℝ := (n + 1 : ℝ) ^ (D - 1)

lemma radialMeasure_def (D : ℝ) : radialMeasure D = fun n : ℕ ↦ (n + 1 : ℝ) ^ (D - 1) := by rfl

@[simp, grind =]
lemma radialMeasure_apply (D : ℝ) (n : ℕ) : radialMeasure D n = (n + 1 : ℝ) ^ (D - 1) := by rfl

/-- The vertex measure `radialMeasure D n` is strictly positive for every `D : ℝ` and `n : ℕ`. -/
theorem radialMeasure_pos (D : ℝ) (n : ℕ) : 0 < radialMeasure D n := by
  rw [radialMeasure_apply]; exact Real.rpow_pos_of_pos (by positivity) (D - 1)

/-- Symmetric edge weight `ω_{m, n}` on `SimpleGraph.natRayGraph` given by `(min m n + 1) ^ (D - 1)`
on edges `m ~ n` and `0` otherwise. -/
noncomputable def radialWeight (D : ℝ) (m n : ℕ) : ℝ :=
  if SimpleGraph.natRayGraph.Adj m n then ((min m n + 1 : ℕ) : ℝ) ^ (D - 1) else 0

lemma radialWeight_def (D : ℝ) (m n : ℕ) :
    radialWeight D m n =
      if SimpleGraph.natRayGraph.Adj m n then ((min m n + 1 : ℕ) : ℝ) ^ (D - 1) else 0 := by rfl

/-- `radialWeight D` is a compatible symmetric edge weight on `SimpleGraph.natRayGraph`. -/
theorem isEdgeWeight_radialWeight (D : ℝ) :
    IsEdgeWeight SimpleGraph.natRayGraph (radialWeight D) := by
  rw [isEdgeWeight_iff]
  refine ⟨fun m n ↦ ?_, fun m n ↦ ?_, fun m n ↦ ?_⟩
  · rw [radialWeight_def]; split_ifs <;> [exact Real.rpow_nonneg (by positivity) _; exact le_rfl]
  · simp only [radialWeight_def, SimpleGraph.natRayGraph.adj_comm, min_comm]
  · rw [radialWeight_def]
    split_ifs with h
    · exact iff_of_true h (Real.rpow_pos_of_pos (by positivity) (D - 1))
    · exact iff_of_false h (lt_irrefl 0)

/-- Value of `radialWeight D` along an upward edge `n ~ n + 1`. -/
@[simp, grind =]
lemma radialWeight_step (D : ℝ) (n : ℕ) :
    radialWeight D n (n + 1) = (n + 1 : ℝ) ^ (D - 1) := by
  rw [radialWeight_def]
  have hadj : SimpleGraph.natRayGraph.Adj n (n + 1) := Or.inl rfl
  simp only [hadj, ↓reduceIte, Nat.min_eq_left (Nat.le_succ n)]; push_cast; rfl

private def natRayAddWalk (m : ℕ) : ∀ k : ℕ, SimpleGraph.natRayGraph.Walk m (m + k)
  | 0 => .nil
  | k + 1 => (natRayAddWalk m k).concat
      (show SimpleGraph.natRayGraph.Adj (m + k) (m + k + 1) from Or.inl rfl)

private lemma natRayAddWalk_length (m k : ℕ) : (natRayAddWalk m k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [natRayAddWalk, SimpleGraph.Walk.length_concat, ih]

private lemma natRayGraph_dist_le_sub {m n : ℕ} (h : m ≤ n) :
    SimpleGraph.natRayGraph.dist m n ≤ n - m :=
  (SimpleGraph.dist_le ((natRayAddWalk m (n - m)).copy rfl (Nat.add_sub_of_le h))).trans_eq
    (by rw [SimpleGraph.Walk.length_copy, natRayAddWalk_length])

private lemma natAbs_sub_le_length :
    ∀ {m n : ℕ} (p : SimpleGraph.natRayGraph.Walk m n),
      ((m : ℤ) - (n : ℤ)).natAbs ≤ p.length
  | _, _, .nil => by simp
  | m, n, .cons (v := v) hadj q => by
    have hv := (SimpleGraph.natRayGraph_adj m v).mp hadj
    have hq := natAbs_sub_le_length q
    rw [SimpleGraph.Walk.length_cons]; rcases hv with rfl | rfl <;> omega

/-- The combinatorial distance on `SimpleGraph.natRayGraph` is `d(m, n) = |m - n|`. -/
theorem natRayGraph_dist_eq (m n : ℕ) :
    SimpleGraph.natRayGraph.dist m n = ((m : ℤ) - (n : ℤ)).natAbs := by
  refine le_antisymm ?_ ?_
  · rcases le_total m n with h | h
    · have hle := natRayGraph_dist_le_sub h; omega
    · rw [SimpleGraph.dist_comm]; have hle := natRayGraph_dist_le_sub h; omega
  · obtain ⟨p, hp⟩ := SimpleGraph.natRayGraph_connected.exists_walk_length_eq_dist m n
    exact hp ▸ natAbs_sub_le_length p

/-- The closed ball of radius `R ≥ 0` centered at `0` in `SimpleGraph.natRayGraph` is
`{0, 1, ..., ⌊R⌋}`. -/
theorem natRayGraph_ball_zero_eq (R : ℝ) (hR : 0 ≤ R) :
    graphBall SimpleGraph.natRayGraph 0 R = Finset.range (Nat.floor R + 1) := by
  ext n
  rw [mem_graphBall_iff SimpleGraph.natRayGraph_connected hR, natRayGraph_dist_eq]
  simp [Nat.le_floor_iff hR]

/-- Two-sided volume growth estimate `μ(B(0, R)) asymp R ^ D` on the radial path graph for
`D > 1` and `R ≥ 1`. -/
theorem radialMeasure_ball_zero_bounds {D : ℝ} (hD : 1 < D) :
    ∃ C₁ ≥ 1, ∀ R : ℝ, 1 ≤ R →
      C₁⁻¹ * R ^ D ≤ measureSet (radialMeasure D) (graphBall SimpleGraph.natRayGraph 0 R) ∧
      measureSet (radialMeasure D) (graphBall SimpleGraph.natRayGraph 0 R) ≤ C₁ * R ^ D := by
  have hD_pos : 0 < D := zero_lt_one.trans hD
  have hD1 : 0 ≤ D - 1 := sub_nonneg.mpr hD.le
  let C₁ : ℝ := max (2 ^ D) D
  refine ⟨C₁, hD.le.trans (le_max_right _ _), fun R hR ↦ ?_⟩
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  let N : ℕ := Nat.floor R
  rw [natRayGraph_ball_zero_eq R hR0, measureSet_def]
  have hN_gt : R < (N : ℝ) + 1 := Nat.lt_floor_add_one R
  have hN_le : (N : ℝ) + 1 ≤ 2 * R := by linarith [Nat.floor_le hR0]
  have hlo_step : ∀ n : ℕ, (((n + 1 : ℕ) : ℝ) ^ D - (n : ℝ) ^ D) / D ≤ radialMeasure D n :=
    fun n ↦ by
      have hcont : ContinuousOn (fun t : ℝ ↦ t ^ D) (Set.Icc (n : ℝ) ((n : ℝ) + 1)) :=
        (Real.continuous_rpow_const hD_pos.le).continuousOn
      have hderiv : ∀ t ∈ Set.Ioo (n : ℝ) ((n : ℝ) + 1),
          HasDerivAt (fun t : ℝ ↦ t ^ D) (D * t ^ (D - 1)) t := fun t ht ↦
        Real.hasDerivAt_rpow_const (Or.inl (lt_of_le_of_lt (Nat.cast_nonneg n) ht.1).ne')
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ D)
        (fun t ↦ D * t ^ (D - 1)) (by linarith) hcont hderiv
      rw [add_sub_cancel_left, div_one] at hslope
      rw [radialMeasure_apply, div_le_iff₀' hD_pos, Nat.cast_add, Nat.cast_one, ← hslope]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (lt_of_le_of_lt (Nat.cast_nonneg n) hc.1).le hc.2.le hD1) hD_pos.le
  constructor
  · have htele : ((N : ℝ) + 1) ^ D / D ≤ ∑ n ∈ Finset.range (N + 1), radialMeasure D n := by
      calc ((N : ℝ) + 1) ^ D / D
          = (((N + 1 : ℕ) : ℝ) ^ D - ((0 : ℕ) : ℝ) ^ D) / D := by
            push_cast; rw [Real.zero_rpow hD_pos.ne', sub_zero]
        _ = ∑ n ∈ Finset.range (N + 1), ((((n + 1 : ℕ) : ℝ) ^ D - (n : ℝ) ^ D) / D) := by
            rw [← Finset.sum_range_sub (fun k : ℕ ↦ (k : ℝ) ^ D) (N + 1)]
            simp_rw [div_eq_mul_inv, Finset.sum_mul]
        _ ≤ ∑ n ∈ Finset.range (N + 1), radialMeasure D n := Finset.sum_le_sum fun n _ ↦ hlo_step n
    calc C₁⁻¹ * R ^ D
        ≤ D⁻¹ * R ^ D := mul_le_mul_of_nonneg_right
          (inv_anti₀ hD_pos (le_max_right _ _)) (Real.rpow_nonneg hR0 D)
      _ ≤ D⁻¹ * ((N : ℝ) + 1) ^ D := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hR0 hN_gt.le hD_pos.le) (inv_nonneg.mpr hD_pos.le)
      _ = ((N : ℝ) + 1) ^ D / D := by ring
      _ ≤ ∑ n ∈ Finset.range (N + 1), radialMeasure D n := htele
  · calc ∑ n ∈ Finset.range (N + 1), radialMeasure D n
        ≤ ∑ _n ∈ Finset.range (N + 1), ((N : ℝ) + 1) ^ (D - 1) := Finset.sum_le_sum fun n hn ↦ by
          rw [radialMeasure_apply]
          have hnN : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
          exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.add_le_add_right hnN 1) hD1
      _ = ((N : ℝ) + 1) ^ D := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
            mul_comm, ← Real.rpow_add_one (by positivity), sub_add_cancel]
      _ ≤ (2 * R) ^ D := Real.rpow_le_rpow (by positivity) hN_le hD_pos.le
      _ = 2 ^ D * R ^ D := Real.mul_rpow (by norm_num) hR0
      _ ≤ C₁ * R ^ D := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hR0 D)

/-- The radial outer radius `τ_Ω = max {n | n ∈ Ω}` of a finite subset `Ω ⊆ ℕ`. -/
def radialOuterRadius (Ω : Finset ℕ) : ℕ := Ω.sup id

lemma radialOuterRadius_def (Ω : Finset ℕ) : radialOuterRadius Ω = Ω.sup id := by rfl

/-- Every element `n ∈ Ω` satisfies `n ≤ radialOuterRadius Ω`. -/
lemma le_radialOuterRadius {Ω : Finset ℕ} {n : ℕ} (hn : n ∈ Ω) : n ≤ radialOuterRadius Ω := by
  rw [radialOuterRadius_def]; exact Finset.le_sup (f := id) hn

/-- For a nonempty finite set `Ω ⊆ ℕ`, `radialOuterRadius Ω` belongs to `Ω`. -/
lemma mem_radialOuterRadius {Ω : Finset ℕ} (hΩ : Ω.Nonempty) : radialOuterRadius Ω ∈ Ω := by
  rw [radialOuterRadius_def]
  obtain ⟨m, hm, hsup⟩ := Finset.exists_mem_eq_sup Ω hΩ id
  change Ω.sup id = m at hsup; rwa [hsup]

/-- `radialOuterRadius Ω + 1` lies outside `Ω`. -/
lemma succ_radialOuterRadius_notMem (Ω : Finset ℕ) : radialOuterRadius Ω + 1 ∉ Ω := fun h ↦ by
  have hle := le_radialOuterRadius h; omega

/-- Characterization of `radialOuterRadius Ω` as the smallest `k : ℕ` with `Ω ⊆ B(0, k)`. -/
@[simp]
theorem radialOuterRadius_le_iff_subset_ball {Ω : Finset ℕ} {k : ℕ} :
    radialOuterRadius Ω ≤ k ↔ Ω ⊆ graphBall SimpleGraph.natRayGraph 0 (k : ℝ) := by
  rw [radialOuterRadius_def, Finset.sup_le_iff,
    natRayGraph_ball_zero_eq (k : ℝ) (Nat.cast_nonneg k), Nat.floor_natCast, Finset.subset_iff]
  exact forall₂_congr fun n _ ↦ by simp

/-- Radial outer radius of the discrete interval `{0, ..., R}`. -/
lemma radialOuterRadius_range (R : ℕ) : radialOuterRadius (Finset.range (R + 1)) = R := by
  refine le_antisymm ?_ (le_radialOuterRadius (Finset.mem_range.mpr (Nat.lt_succ_self R)))
  rw [radialOuterRadius_def]
  exact Finset.sup_le fun n hn ↦ Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)

private lemma notMem_of_radialOuterRadius_lt {Ω : Finset ℕ} {n : ℕ}
    (hn : radialOuterRadius Ω < n) : n ∉ Ω := fun h ↦ by
  have hle := le_radialOuterRadius h; omega

private lemma sum_range_natRayNeighbors (f : ℕ → ℕ → ℝ) (hf : ∀ m n, f m n = f n m) (T : ℕ) :
    ∑ x ∈ Finset.range (T + 2), ∑ y ∈ SimpleGraph.natRayGraph.neighborFinset x, f x y =
      2 * ∑ n ∈ Finset.range (T + 1), f n (n + 1) + f (T + 1) (T + 2) := by
  induction T with
  | zero =>
    rw [Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_one,
      SimpleGraph.natRayGraph_neighborFinset_zero, SimpleGraph.natRayGraph_neighborFinset_succ,
      Finset.sum_singleton, Finset.sum_pair (by omega : (0 : ℕ) ≠ 2), hf 1 0]; ring
  | succ T ih =>
    rw [Finset.sum_range_succ, ih, SimpleGraph.natRayGraph_neighborFinset_succ,
      Finset.sum_pair (by omega : T + 1 ≠ T + 3), hf (T + 2) (T + 1),
      Finset.sum_range_succ (n := T + 1)]; ring

/-- Exact $p$-energy formula on `SimpleGraph.natRayGraph` for `u ∈ dirichletSpace ℕ Ω` and
`0 < p`. -/
theorem pEnergy_natRayGraph_eq {D p : ℝ} (hp : 0 < p) {Ω : Finset ℕ} {u : ℕ → ℝ}
    (hu : u ∈ dirichletSpace ℕ Ω) :
    pEnergy (radialWeight D) p u =
      ∑ n ∈ Finset.range (radialOuterRadius Ω + 1),
        radialWeight D n (n + 1) * |u (n + 1) - u n| ^ p := by
  let T : ℕ := radialOuterRadius Ω
  let S₀ : Finset ℕ := Ω ∪ Ω.biUnion (fun v ↦ SimpleGraph.natRayGraph.neighborFinset v)
  let f : ℕ → ℕ → ℝ := fun x y ↦ radialWeight D x y * |u y - u x| ^ p
  have hf_symm : ∀ m n, f m n = f n m := fun m n ↦ by
    dsimp only [f]; rw [(isEdgeWeight_radialWeight D).symm m n, abs_sub_comm]
  have hS₀_sub : S₀ ⊆ Finset.range (T + 2) := fun x hx ↦ by
    rw [Finset.mem_range]
    rcases Finset.mem_union.mp hx with hxΩ | hxnb
    · exact Nat.lt_of_le_of_lt (le_radialOuterRadius hxΩ) (by omega)
    · rcases Finset.mem_biUnion.mp hxnb with ⟨v, hvΩ, hvx⟩
      rw [SimpleGraph.mem_neighborFinset, SimpleGraph.natRayGraph_adj] at hvx
      have hvle : v ≤ T := le_radialOuterRadius hvΩ; omega
  have hzero_out : ∀ x ∈ Finset.range (T + 2), x ∉ S₀ →
      ∑ y ∈ SimpleGraph.natRayGraph.neighborFinset x, f x y = 0 := fun x _ hxS₀ ↦ by
    have hxΩ : x ∉ Ω := fun h ↦ hxS₀ (Finset.mem_union_left _ h)
    refine Finset.sum_eq_zero fun y hy ↦ ?_
    have hyΩ : y ∉ Ω := fun h ↦ hxS₀ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨y, h,
      (SimpleGraph.natRayGraph.mem_neighborFinset y x).mpr
        ((SimpleGraph.natRayGraph.mem_neighborFinset x y).mp hy).symm⟩))
    dsimp only [f]; rw [hu y hyΩ, hu x hxΩ, sub_zero, abs_zero, Real.zero_rpow hp.ne', mul_zero]
  have htail : f (T + 1) (T + 2) = 0 := by
    dsimp only [f]
    rw [hu (T + 2) (notMem_of_radialOuterRadius_lt (by omega)),
      hu (T + 1) (notMem_of_radialOuterRadius_lt (by omega)),
      sub_zero, abs_zero, Real.zero_rpow hp.ne', mul_zero]
  rw [pEnergy_eq_sum_finset (isEdgeWeight_radialWeight D) hp hu]
  change (1 / 2 : ℝ) * ∑ x ∈ S₀, ∑ y ∈ SimpleGraph.natRayGraph.neighborFinset x, f x y =
    ∑ n ∈ Finset.range (T + 1), f n (n + 1)
  rw [Finset.sum_subset hS₀_sub hzero_out, sum_range_natRayNeighbors f hf_symm T, htail]; ring

/-- The partial sum of radial edge energies up to `radialOuterRadius Ω` is bounded above by
`pEnergy (radialWeight D) p u` for `u ∈ dirichletSpace ℕ Ω` and `0 < p`. -/
theorem sum_range_le_pEnergy_natRayGraph {D p : ℝ} (hp : 0 < p) {Ω : Finset ℕ} {u : ℕ → ℝ}
    (hu : u ∈ dirichletSpace ℕ Ω) :
    ∑ n ∈ Finset.range (radialOuterRadius Ω + 1),
        radialWeight D n (n + 1) * |u (n + 1) - u n| ^ p ≤
      pEnergy (radialWeight D) p u :=
  (pEnergy_natRayGraph_eq hp hu).ge

end RadialPathSetup

/-! ### Elementary Sum-Power and Harmonic Comparison Estimates -/

section SumBounds

private lemma rpow_sub_rpow_ge_mul_mvt {a b γ : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1) :
    γ * b ^ (γ - 1) ≤ (b ^ γ - a ^ γ) / (b - a) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ γ) (Set.Icc a b) :=
    (Real.continuous_rpow_const hγ_pos.le).continuousOn
  have hderiv : ∀ t ∈ Set.Ioo a b, HasDerivAt (fun t : ℝ ↦ t ^ γ) (γ * t ^ (γ - 1)) t :=
    fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (lt_of_le_of_lt ha ht.1).ne')
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ γ)
    (fun t ↦ γ * t ^ (γ - 1)) hab hcont hderiv
  rw [← hslope]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (lt_of_le_of_lt ha hc.1) hc.2.le (sub_nonpos.mpr hγ_le)) hγ_pos.le

private lemma sum_range_rpow_le_of_nonpos {r : ℝ} (hr0 : -1 < r) (hr1 : r ≤ 0) (N : ℕ) :
    ∑ n ∈ Finset.range N, (n + 1 : ℝ) ^ r ≤ (N : ℝ) ^ (r + 1) / (r + 1) := by
  have hγ_pos : 0 < r + 1 := by linarith
  have hγ_le : r + 1 ≤ 1 := by linarith
  have hterm : ∀ n : ℕ, (n + 1 : ℝ) ^ r ≤
      ((n + 1 : ℝ) ^ (r + 1) - (n : ℝ) ^ (r + 1)) / (r + 1) := fun n ↦ by
    have hmvt := rpow_sub_rpow_ge_mul_mvt (Nat.cast_nonneg n)
      (by linarith : (n : ℝ) < (n : ℝ) + 1) hγ_pos hγ_le
    rw [add_sub_cancel_left, div_one, add_sub_cancel_right] at hmvt
    exact (le_div_iff₀' hγ_pos).mpr hmvt
  calc ∑ n ∈ Finset.range N, (n + 1 : ℝ) ^ r
      ≤ ∑ n ∈ Finset.range N, (((n + 1 : ℝ) ^ (r + 1) - (n : ℝ) ^ (r + 1)) / (r + 1)) :=
        Finset.sum_le_sum fun n _ ↦ hterm n
    _ = (∑ n ∈ Finset.range N, (((n + 1 : ℕ) : ℝ) ^ (r + 1) - (n : ℝ) ^ (r + 1))) / (r + 1) := by
        simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
        congr 1; exact Finset.sum_congr rfl fun n _ ↦ by push_cast; rfl
    _ = ((N : ℝ) ^ (r + 1) - (0 : ℝ) ^ (r + 1)) / (r + 1) := by
        rw [Finset.sum_range_sub (fun k : ℕ ↦ (k : ℝ) ^ (r + 1)) N, Nat.cast_zero]
    _ = (N : ℝ) ^ (r + 1) / (r + 1) := by rw [Real.zero_rpow hγ_pos.ne', sub_zero]

private lemma sum_range_rpow_le {r : ℝ} (hr : -1 < r) :
    ∃ C > 0, ∀ T : ℕ, 2 ≤ T →
      ∑ n ∈ Finset.range (T + 1), (n + 1 : ℝ) ^ r ≤ C * (T : ℝ) ^ (r + 1) := by
  have hγ : 0 < r + 1 := by linarith
  by_cases hr0 : r ≤ 0
  · refine ⟨2 ^ (r + 1) / (r + 1), by positivity, fun T hT ↦ ?_⟩
    have h1 := sum_range_rpow_le_of_nonpos hr hr0 (T + 1)
    have hT_pos : (0 : ℝ) < T := by positivity
    have hT2 : (T : ℝ) + 1 ≤ 2 * (T : ℝ) := by linarith [show (2 : ℝ) ≤ T by exact_mod_cast hT]
    have hpow : ((T : ℝ) + 1) ^ (r + 1) ≤ (2 * (T : ℝ)) ^ (r + 1) :=
      Real.rpow_le_rpow (by positivity) hT2 hγ.le
    rw [Real.mul_rpow (by norm_num) hT_pos.le] at hpow; push_cast at h1
    calc ∑ n ∈ Finset.range (T + 1), (n + 1 : ℝ) ^ r
        ≤ ((T : ℝ) + 1) ^ (r + 1) / (r + 1) := h1
      _ ≤ (2 ^ (r + 1) * (T : ℝ) ^ (r + 1)) / (r + 1) := div_le_div_of_nonneg_right hpow hγ.le
      _ = (2 ^ (r + 1) / (r + 1)) * (T : ℝ) ^ (r + 1) := by ring
  · push Not at hr0
    refine ⟨2 ^ (r + 1), by positivity, fun T hT ↦ ?_⟩
    have hT_pos : (0 : ℝ) < T := by positivity
    have hT2 : (T : ℝ) + 1 ≤ 2 * (T : ℝ) := by linarith [show (2 : ℝ) ≤ T by exact_mod_cast hT]
    have hsum : ∑ n ∈ Finset.range (T + 1), (n + 1 : ℝ) ^ r ≤
        ∑ _n ∈ Finset.range (T + 1), ((T : ℝ) + 1) ^ r := Finset.sum_le_sum fun n hn ↦ by
      have hnT : n ≤ T := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.add_le_add_right hnT 1) hr0.le
    have hmul : ∑ _n ∈ Finset.range (T + 1), ((T : ℝ) + 1) ^ r = ((T : ℝ) + 1) ^ (r + 1) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast
      rw [Real.rpow_add_one (by positivity), mul_comm]
    have hpow : ((T : ℝ) + 1) ^ (r + 1) ≤ (2 * (T : ℝ)) ^ (r + 1) :=
      Real.rpow_le_rpow (by positivity) hT2 hγ.le
    rw [Real.mul_rpow (by norm_num) hT_pos.le] at hpow
    exact (hsum.trans_eq hmul).trans hpow

/-- Logarithmic upper bound on the harmonic partial sum `∑_{n = 0}^T (n + 1)⁻¹` for `T ≥ 2`. -/
theorem sum_range_inv_le_log {T : ℕ} (hT : 2 ≤ T) :
    ∑ n ∈ Finset.range (T + 1), (n + 1 : ℝ)⁻¹ ≤
      (1 / Real.log 2 + 2) * Real.log (T : ℝ) := by
  have hstep : ∀ n ∈ Finset.Ico 1 (T + 1),
      (n + 1 : ℝ)⁻¹ ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := fun n hn ↦ by
    have hn1 : 1 ≤ n := (Finset.mem_Ico.mp hn).1
    have hn_pos : (0 : ℝ) < n := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos hn_pos (by positivity : (0 : ℝ) < n + 1))
    rw [Real.log_div hn_pos.ne' (by positivity)] at hlog
    have hsub : (n : ℝ) / ((n : ℝ) + 1) - 1 = -(n + 1 : ℝ)⁻¹ := by
      field_simp [(by positivity : (n : ℝ) + 1 ≠ 0)]; ring
    rw [hsub] at hlog; push_cast; linarith
  have hsum_Ico : ∑ n ∈ Finset.Ico 1 (T + 1), (n + 1 : ℝ)⁻¹ ≤ Real.log ((T : ℝ) + 1) := by
    calc ∑ n ∈ Finset.Ico 1 (T + 1), (n + 1 : ℝ)⁻¹
        ≤ ∑ n ∈ Finset.Ico 1 (T + 1), (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) :=
          Finset.sum_le_sum hstep
      _ = Real.log ((T + 1 : ℕ) : ℝ) - Real.log ((1 : ℕ) : ℝ) :=
          Finset.sum_Ico_sub (fun k : ℕ ↦ Real.log (k : ℝ)) (by omega : 1 ≤ T + 1)
      _ = Real.log ((T : ℝ) + 1) := by simp
  have hsplit : ∑ n ∈ Finset.range (T + 1), (n + 1 : ℝ)⁻¹ =
      1 + ∑ n ∈ Finset.Ico 1 (T + 1), (n + 1 : ℝ)⁻¹ := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < T + 1)]; norm_num
  have hT_real : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le : Real.log 2 ≤ Real.log (T : ℝ) := Real.log_le_log (by norm_num) hT_real
  have hone_le : 1 ≤ (1 / Real.log 2) * Real.log (T : ℝ) := by
    calc (1 : ℝ) = (1 / Real.log 2) * Real.log 2 := by field_simp [hlog2_pos.ne']
      _ ≤ (1 / Real.log 2) * Real.log (T : ℝ) :=
          mul_le_mul_of_nonneg_left hlog2_le (by positivity)
  have hlog_le : Real.log ((T : ℝ) + 1) ≤ 2 * Real.log (T : ℝ) := by
    calc Real.log ((T : ℝ) + 1) ≤ Real.log ((T : ℝ) ^ 2) :=
          Real.log_le_log (by positivity) (by nlinarith)
      _ = 2 * Real.log (T : ℝ) := by rw [Real.log_pow]; norm_num
  linarith

private lemma sum_Ico_rpow_le_of_lt_neg_one {q : ℝ} (hq : 1 < q) {n T : ℕ} (hnT : n ≤ T) :
    ∑ k ∈ Finset.Ico n (T + 1), (k + 1 : ℝ) ^ (-q) ≤
      (1 + 1 / (q - 1)) * (n + 1 : ℝ) ^ (-(q - 1)) := by
  let β : ℝ := q - 1
  have hβ : 0 < β := sub_pos.mpr hq
  have hsplit : Finset.Ico n (T + 1) = insert n (Finset.Ico (n + 1) (T + 1)) := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  have hn_notMem : n ∉ Finset.Ico (n + 1) (T + 1) := by simp
  have hfirst : (n + 1 : ℝ) ^ (-q) ≤ (n + 1 : ℝ) ^ (-β) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ (n : ℝ) + 1) (by linarith [hβ])
  have hstep : ∀ k ∈ Finset.Ico (n + 1) (T + 1),
      (k + 1 : ℝ) ^ (-q) ≤ ((k : ℝ) ^ (-β) - (k + 1 : ℝ) ^ (-β)) / β := fun k hk ↦ by
    have hk1 : 1 ≤ k := by have := (Finset.mem_Ico.mp hk).1; omega
    have hk_pos : (0 : ℝ) < k := by positivity
    have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (-β)) (Set.Icc (k : ℝ) ((k : ℝ) + 1)) :=
      continuousOn_id.rpow_const fun t ht ↦ Or.inl (lt_of_lt_of_le hk_pos ht.1).ne'
    have hderiv : ∀ t ∈ Set.Ioo (k : ℝ) ((k : ℝ) + 1),
        HasDerivAt (fun t : ℝ ↦ t ^ (-β)) (-β * t ^ (-β - 1)) t :=
      fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (lt_trans hk_pos ht.1).ne')
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (-β))
      (fun t ↦ -β * t ^ (-β - 1)) (by linarith : (k : ℝ) < (k : ℝ) + 1) hcont hderiv
    rw [add_sub_cancel_left, div_one] at hslope
    have hce : c ^ (-q) ≤ ((k : ℝ) ^ (-β) - (k + 1 : ℝ) ^ (-β)) / β := by
      have hsub : (k : ℝ) ^ (-β) - ((k : ℝ) + 1) ^ (-β) = β * c ^ (-q) := by
        rw [show -q = -β - 1 by dsimp only [β]; ring]; linarith
      rw [hsub, mul_div_cancel_left₀ _ hβ.ne']
    exact (Real.rpow_le_rpow_of_nonpos (lt_trans hk_pos hc.1) hc.2.le (by linarith)).trans hce
  have htail : ∑ k ∈ Finset.Ico (n + 1) (T + 1), (k + 1 : ℝ) ^ (-q) ≤
      (n + 1 : ℝ) ^ (-β) / β := by
    calc ∑ k ∈ Finset.Ico (n + 1) (T + 1), (k + 1 : ℝ) ^ (-q)
        ≤ ∑ k ∈ Finset.Ico (n + 1) (T + 1), (((k : ℝ) ^ (-β) - (k + 1 : ℝ) ^ (-β)) / β) :=
          Finset.sum_le_sum hstep
      _ = (∑ k ∈ Finset.Ico (n + 1) (T + 1),
            ((k : ℝ) ^ (-β) - ((k + 1 : ℕ) : ℝ) ^ (-β))) / β := by
          simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
          congr 1; exact Finset.sum_congr rfl fun k _ ↦ by push_cast; rfl
      _ = -((∑ k ∈ Finset.Ico (n + 1) (T + 1),
            (((k + 1 : ℕ) : ℝ) ^ (-β) - (k : ℝ) ^ (-β))) / β) := by
          rw [← neg_div, ← Finset.sum_neg_distrib]
          congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = (((n + 1 : ℕ) : ℝ) ^ (-β) - ((T + 1 : ℕ) : ℝ) ^ (-β)) / β := by
          rw [Finset.sum_Ico_sub (fun k : ℕ ↦ (k : ℝ) ^ (-β)) (by omega : n + 1 ≤ T + 1)]; ring
      _ ≤ ((n + 1 : ℝ) ^ (-β)) / β := by
          push_cast; exact div_le_div_of_nonneg_right
            (sub_le_self _ (Real.rpow_nonneg (by positivity) _)) hβ.le
  rw [hsplit, Finset.sum_insert hn_notMem]
  exact (add_le_add hfirst htail).trans_eq (by ring)

end SumBounds

/-! ### Capacitary-Radius Estimates on the Radial Path Graph -/

section CapacitaryScales

private lemma conjExponent_gt_one {s : ℝ} (hs : 1 < s) : 1 < s.conjExponent :=
  (Real.HolderConjugate.conjExponent hs).symm.lt

private lemma conjExponent_eq_div {s : ℝ} (hs : 1 < s) : s.conjExponent = s / (s - 1) :=
  (Real.holderConjugate_iff_eq_conjExponent hs).mp (Real.HolderConjugate.conjExponent hs)

private lemma telescoping_holder_lower_bound {D p : ℝ} (hp : 1 < p) {Ω : Finset ℕ}
    {u : ℕ → ℝ} (hu : u ∈ dirichletSpace ℕ Ω) {x : ℕ} (hx : x ∈ Ω) :
    |u x| ^ p ≤ pEnergy (radialWeight D) p u *
      (∑ n ∈ Finset.Ico x (radialOuterRadius Ω + 1),
        (n + 1 : ℝ) ^ (-(D - 1) / (p - 1))) ^ (p - 1) := by
  let T : ℕ := radialOuterRadius Ω
  have hxT : x ≤ T := le_radialOuterRadius hx
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hT1 : u (T + 1) = 0 := hu (T + 1) (succ_radialOuterRadius_notMem Ω)
  have htele : |u x| ≤ ∑ n ∈ Finset.Ico x (T + 1), |u (n + 1) - u n| := by
    have hsum := Finset.sum_Ico_sub u (by omega : x ≤ T + 1)
    exact (by rw [hsum, hT1, zero_sub, abs_neg] : |u x| = _).trans_le
      (Finset.abs_sum_le_sum_abs _ _)
  let A : Finset ℕ := Finset.Ico x (T + 1)
  let f : ℕ → ℝ := fun n ↦ (n + 1 : ℝ) ^ ((D - 1) / p) * |u (n + 1) - u n|
  let g : ℕ → ℝ := fun n ↦ (n + 1 : ℝ) ^ (-(D - 1) / p)
  have hholder := sum_mul_le_lpNorm_mul (μ := fun _ ↦ (1 : ℝ)) (A := A) hp (fun _ ↦ zero_le_one)
    (f := f) (g := g) (fun n _ ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _) (abs_nonneg _))
    (fun n _ ↦ Real.rpow_nonneg (by positivity) _)
  have hprod : ∑ n ∈ A, (1 : ℝ) * f n * g n = ∑ n ∈ A, |u (n + 1) - u n| :=
    Finset.sum_congr rfl fun n _ ↦ by
      dsimp only [f, g]; rw [one_mul, mul_right_comm, ← Real.rpow_add (by positivity),
        show (D - 1) / p + -(D - 1) / p = 0 by ring, Real.rpow_zero, one_mul]
  have hLp_pow : (lpNorm (fun _ ↦ (1 : ℝ)) A p f) ^ p ≤ pEnergy (radialWeight D) p u := by
    rw [lpNorm_rpow hp0 (fun _ _ ↦ zero_le_one) f]
    have hsub : A ⊆ Finset.range (T + 1) := fun n hn ↦
      Finset.mem_range.mpr (Finset.mem_Ico.mp hn).2
    have hterms : ∑ n ∈ A, (1 : ℝ) * |f n| ^ p =
        ∑ n ∈ A, radialWeight D n (n + 1) * |u (n + 1) - u n| ^ p :=
      Finset.sum_congr rfl fun n _ ↦ by
        dsimp only [f]; have hn_nn : 0 ≤ (n : ℝ) + 1 := by positivity
        rw [one_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hn_nn _), abs_abs,
          Real.mul_rpow (Real.rpow_nonneg hn_nn _) (abs_nonneg _), ← Real.rpow_mul hn_nn,
          div_mul_cancel₀ _ hp0.ne', radialWeight_step]
    rw [hterms]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ ↦
      mul_nonneg ((isEdgeWeight_radialWeight D).nonneg n (n + 1))
        (Real.rpow_nonneg (abs_nonneg _) _)).trans (sum_range_le_pEnergy_natRayGraph hp0 hu)
  have hLq_pow : (lpNorm (fun _ ↦ (1 : ℝ)) A p.conjExponent g) ^ p =
      (∑ n ∈ A, (n + 1 : ℝ) ^ (-(D - 1) / (p - 1))) ^ (p - 1) := by
    have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
    have hsum_nn : 0 ≤ ∑ n ∈ A, (1 : ℝ) * |g n| ^ p.conjExponent :=
      Finset.sum_nonneg fun n _ ↦ mul_nonneg zero_le_one (Real.rpow_nonneg (abs_nonneg _) _)
    rw [lpNorm_def, ← Real.rpow_mul hsum_nn, show (1 / p.conjExponent) * p = p - 1 by
      rw [conjExponent_eq_div hp]; field_simp [hp0.ne', hp1]]
    congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_
    dsimp only [g]; have hn_nn : 0 ≤ (n : ℝ) + 1 := by positivity
    rw [one_mul, abs_of_nonneg (Real.rpow_nonneg hn_nn _), ← Real.rpow_mul hn_nn,
      conjExponent_eq_div hp]
    congr 1; field_simp [hp0.ne', hp1]
  rw [hprod] at hholder
  have hpow := Real.rpow_le_rpow (abs_nonneg _) (htele.trans hholder) hp0.le
  rw [Real.mul_rpow (lpNorm_nonneg (fun _ _ ↦ zero_le_one) p f)
    (lpNorm_nonneg (fun _ _ ↦ zero_le_one) p.conjExponent g), hLq_pow] at hpow
  exact hpow.trans (mul_le_mul_of_nonneg_right hLp_pow
    (Real.rpow_nonneg (Finset.sum_nonneg fun n _ ↦ Real.rpow_nonneg (by positivity) _) _))

private lemma capRadius_le_of_sum_rpow_le {D p : ℝ} (hp : 1 < p) {Ω : Finset ℕ} (hΩ : Ω.Nonempty)
    {M : ℝ} (hM_pos : 0 < M)
    (hM : ∑ n ∈ Finset.range (radialOuterRadius Ω + 1),
      (n + 1 : ℝ) ^ (-(D - 1) / (p - 1)) ≤ M) :
    capRadius (radialWeight D) p Ω ≤ M ^ (p - 1) := by
  have hMpow_pos : 0 < M ^ (p - 1) := Real.rpow_pos_of_pos hM_pos _
  have hinv : capRadius (radialWeight D) p Ω ≤ (M ^ (-(p - 1)))⁻¹ := by
    refine capRadius_le_inv_of_forall hΩ (radialWeight D) p
      (Real.rpow_pos_of_pos hM_pos _) fun x hx ↦ le_pointCap_of_forall hx fun φ hφ hφx ↦ ?_
    have hlow := telescoping_holder_lower_bound (D := D) hp hφ hx
    rw [hφx, abs_one, Real.one_rpow] at hlow
    have hsub : Finset.Ico x (radialOuterRadius Ω + 1) ⊆
        Finset.range (radialOuterRadius Ω + 1) := fun n hn ↦
      Finset.mem_range.mpr (Finset.mem_Ico.mp hn).2
    have hsum_le := (Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ ↦
      Real.rpow_nonneg (by positivity) _).trans hM
    have hpow_le := Real.rpow_le_rpow
      (Finset.sum_nonneg fun n _ ↦ Real.rpow_nonneg (by positivity) _) hsum_le (sub_pos.mpr hp).le
    have h1 := hlow.trans (mul_le_mul_of_nonneg_left hpow_le
      (pEnergy_nonneg (isEdgeWeight_radialWeight D).nonneg p φ))
    calc M ^ (-(p - 1)) = (M ^ (p - 1))⁻¹ := Real.rpow_neg hM_pos.le _
      _ ≤ pEnergy (radialWeight D) p φ := (inv_le_iff_one_le_mul₀ hMpow_pos).mpr (by linarith)
  simpa [Real.rpow_neg hM_pos.le] using hinv.trans_eq (by rw [← Real.rpow_neg hM_pos.le, neg_neg])

/-- Supercritical capacitary-radius bound on the radial path graph (`p > D > 1`):
`ℛ_p(Ω) ≤ C * τ_Ω ^ (p - D)` for all nonempty `Ω ⊆ ℕ` with `τ_Ω ≥ 2`. -/
theorem prop_radial_path_cap_supercrit {D : ℝ} (hD : 1 < D) {p : ℝ} (hp : D < p) :
    ∃ C > 0, ∀ Ω : Finset ℕ, Ω.Nonempty → 2 ≤ radialOuterRadius Ω →
      capRadius (radialWeight D) p Ω ≤ C * (radialOuterRadius Ω : ℝ) ^ (p - D) := by
  have hp1 : 1 < p := hD.trans hp
  have hr : -1 < -(D - 1) / (p - 1) := by
    rw [neg_div, neg_lt_iff_pos_add']
    have hden : 0 < p - 1 := sub_pos.mpr hp1
    have hpos : 0 < (p - D) / (p - 1) := div_pos (sub_pos.mpr hp) hden
    have heq : (p - D) / (p - 1) = 1 + -((D - 1) / (p - 1)) := by field_simp [hden.ne']; ring
    linarith
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := sum_range_rpow_le hr
  refine ⟨C₀ ^ (p - 1), Real.rpow_pos_of_pos hC₀_pos _, fun Ω hΩ hT ↦ ?_⟩
  have hT_pos : (0 : ℝ) < (radialOuterRadius Ω : ℝ) := by positivity
  have hM_pos : 0 < C₀ * (radialOuterRadius Ω : ℝ) ^ (-(D - 1) / (p - 1) + 1) :=
    mul_pos hC₀_pos (Real.rpow_pos_of_pos hT_pos _)
  refine (capRadius_le_of_sum_rpow_le hp1 hΩ hM_pos (hC₀ _ hT)).trans_eq ?_
  rw [Real.mul_rpow hC₀_pos.le (Real.rpow_nonneg hT_pos.le _), ← Real.rpow_mul hT_pos.le]
  congr 2; have hp1_ne : p - 1 ≠ 0 := (sub_pos.mpr hp1).ne'; field_simp [hp1_ne]; ring

/-- Critical capacitary-radius bound on the radial path graph (`p = D > 1`):
`ℛ_D(Ω) ≤ C * (log τ_Ω) ^ (D - 1)` for all nonempty `Ω ⊆ ℕ` with `τ_Ω ≥ 2`. -/
theorem prop_radial_path_cap_crit {D : ℝ} (hD : 1 < D) :
    ∃ C > 0, ∀ Ω : Finset ℕ, Ω.Nonempty → 2 ≤ radialOuterRadius Ω →
      capRadius (radialWeight D) D Ω ≤ C * (Real.log (radialOuterRadius Ω : ℝ)) ^ (D - 1) := by
  let C₀ : ℝ := 1 / Real.log 2 + 2
  have hC₀_pos : 0 < C₀ := by have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
  refine ⟨C₀ ^ (D - 1), Real.rpow_pos_of_pos hC₀_pos _, fun Ω hΩ hT ↦ ?_⟩
  have hT_real : (2 : ℝ) ≤ (radialOuterRadius Ω : ℝ) := by exact_mod_cast hT
  have hlog_pos : 0 < Real.log (radialOuterRadius Ω : ℝ) := Real.log_pos (by linarith)
  have hsum : ∑ n ∈ Finset.range (radialOuterRadius Ω + 1),
      (n + 1 : ℝ) ^ (-(D - 1) / (D - 1)) ≤ C₀ * Real.log (radialOuterRadius Ω : ℝ) := by
    have hexp : -(D - 1) / (D - 1) = -1 := by
      have hD1 : D - 1 ≠ 0 := (sub_pos.mpr hD).ne'; field_simp [hD1]
    simp_rw [hexp, Real.rpow_neg_one]; exact sum_range_inv_le_log hT
  refine (capRadius_le_of_sum_rpow_le hD hΩ (mul_pos hC₀_pos hlog_pos) hsum).trans_eq ?_
  rw [Real.mul_rpow hC₀_pos.le hlog_pos.le]

/-- Subcritical capacitary-radius bound on the radial path graph (`1 < p < D`, `s > D / p`):
`ℛ_{p,s}(Ω) ≤ C * τ_Ω ^ (p - D / s)` for all nonempty `Ω ⊆ ℕ` with `τ_Ω ≥ 2`. -/
theorem prop_radial_path_cap_subcrit {D : ℝ} (hD : 1 < D) {p s : ℝ} (hp : 1 < p) (hpD : p < D)
    (hs : D / p < s) :
    ∃ C > 0, ∀ Ω : Finset ℕ, Ω.Nonempty → 2 ≤ radialOuterRadius Ω →
      capRadiusS (radialWeight D) (radialMeasure D) p s Ω ≤
        C * (radialOuterRadius Ω : ℝ) ^ (p - D / s) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hs0 : 0 < s := (div_pos (zero_lt_one.trans hD) hp0).trans hs
  have hs1 : 1 < s := lt_trans ((one_lt_div hp0).mpr hpD) hs
  have hs'_pos : 0 < s.conjExponent := zero_lt_one.trans (conjExponent_gt_one hs1)
  have hq : 1 < (D - 1) / (p - 1) := (one_lt_div (sub_pos.mpr hp)).mpr (sub_lt_sub_right hpD 1)
  let β : ℝ := (D - 1) / (p - 1) - 1
  have hβ_pos : 0 < β := sub_pos.mpr hq
  let C₁ : ℝ := 1 + 1 / β
  have hC₁_pos : 0 < C₁ := by positivity
  let r : ℝ := D - 1 + (p - D) * s.conjExponent
  have hr_eq : r + 1 = s.conjExponent * (p - D / s) := by
    have hs1_ne : s - 1 ≠ 0 := (sub_pos.mpr hs1).ne'
    dsimp only [r]; rw [conjExponent_eq_div hs1]; field_simp [hp0.ne', hs1_ne]; ring
  have hpDs : 0 < p - D / s := by
    rw [sub_pos, div_lt_iff₀ hs0]; rw [div_lt_iff₀ hp0] at hs; linarith
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := sum_range_rpow_le (show -1 < r by linarith [mul_pos hs'_pos hpDs])
  refine ⟨C₁ ^ (p - 1) * C₂ ^ (1 / s.conjExponent), by positivity, fun Ω _ hT ↦ ?_⟩
  let T : ℕ := radialOuterRadius Ω
  have hT_pos : (0 : ℝ) < (T : ℝ) := by positivity
  refine capRadiusS_le_of_forall (isEdgeWeight_radialWeight D).nonneg (radialMeasure D) p s Ω
    (by positivity) fun u hu _ ↦ ?_
  have hpt : ∀ n ∈ Ω, |u n| ^ p ≤
      C₁ ^ (p - 1) * pEnergy (radialWeight D) p u * (n + 1 : ℝ) ^ (p - D) := fun n hn ↦ by
    have hlow := telescoping_holder_lower_bound (D := D) hp hu hn
    have hsum' : ∑ k ∈ Finset.Ico n (T + 1), (k + 1 : ℝ) ^ (-(D - 1) / (p - 1)) ≤
        C₁ * (n + 1 : ℝ) ^ (-β) := by
      simpa only [neg_div, C₁, β] using sum_Ico_rpow_le_of_lt_neg_one hq (le_radialOuterRadius hn)
    have hpow := Real.rpow_le_rpow
      (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (by positivity) _) hsum' (sub_pos.mpr hp).le
    have hexp : -β * (p - 1) = p - D := by
      dsimp only [β]; have hp1 : p - 1 ≠ 0 := (sub_pos.mpr hp).ne'; field_simp [hp1]; ring
    rw [Real.mul_rpow hC₁_pos.le (Real.rpow_nonneg (by positivity) _),
      ← Real.rpow_mul (by positivity), hexp] at hpow
    exact (hlow.trans (mul_le_mul_of_nonneg_left hpow
      (pEnergy_nonneg (isEdgeWeight_radialWeight D).nonneg p u))).trans_eq (by ring)
  let M : ℝ := C₁ ^ (p - 1) * pEnergy (radialWeight D) p u
  have hM_nn : 0 ≤ M := mul_nonneg (Real.rpow_nonneg hC₁_pos.le _)
    (pEnergy_nonneg (isEdgeWeight_radialWeight D).nonneg p u)
  have hsum_le : ∑ n ∈ Ω, radialMeasure D n * |u n| ^ (p * s.conjExponent) ≤
      M ^ s.conjExponent * (C₂ * (T : ℝ) ^ (r + 1)) := by
    have hterm_le : ∀ n ∈ Ω, radialMeasure D n * |u n| ^ (p * s.conjExponent) ≤
        M ^ s.conjExponent * (n + 1 : ℝ) ^ r := fun n hn ↦ by
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hpow_s' := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) (hpt n hn) hs'_pos.le
      rw [← Real.rpow_mul (abs_nonneg _), Real.mul_rpow hM_nn (Real.rpow_nonneg hn_pos.le _),
        ← Real.rpow_mul hn_pos.le] at hpow_s'
      calc radialMeasure D n * |u n| ^ (p * s.conjExponent)
          ≤ (n + 1 : ℝ) ^ (D - 1) *
              (M ^ s.conjExponent * (n + 1 : ℝ) ^ ((p - D) * s.conjExponent)) := by
            rw [radialMeasure_apply]
            exact mul_le_mul_of_nonneg_left hpow_s' (Real.rpow_nonneg hn_pos.le _)
        _ = M ^ s.conjExponent *
              ((n + 1 : ℝ) ^ (D - 1) * (n + 1 : ℝ) ^ ((p - D) * s.conjExponent)) := by ring
        _ = M ^ s.conjExponent * (n + 1 : ℝ) ^ r := by rw [← Real.rpow_add hn_pos]
    have hsub : Ω ⊆ Finset.range (T + 1) := fun n hn ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (le_radialOuterRadius hn))
    calc ∑ n ∈ Ω, radialMeasure D n * |u n| ^ (p * s.conjExponent)
        ≤ ∑ n ∈ Ω, M ^ s.conjExponent * (n + 1 : ℝ) ^ r := Finset.sum_le_sum hterm_le
      _ ≤ ∑ n ∈ Finset.range (T + 1), M ^ s.conjExponent * (n + 1 : ℝ) ^ r :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
            mul_nonneg (Real.rpow_nonneg hM_nn _) (Real.rpow_nonneg (by positivity) _)
      _ = M ^ s.conjExponent * ∑ n ∈ Finset.range (T + 1), (n + 1 : ℝ) ^ r :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ M ^ s.conjExponent * (C₂ * (T : ℝ) ^ (r + 1)) :=
          mul_le_mul_of_nonneg_left (hC₂ T hT) (Real.rpow_nonneg hM_nn _)
  have hsum_nn : 0 ≤ ∑ n ∈ Ω, radialMeasure D n * |u n| ^ (p * s.conjExponent) :=
    Finset.sum_nonneg fun n _ ↦ mul_nonneg (radialMeasure_pos D n).le
      (Real.rpow_nonneg (abs_nonneg _) _)
  have hnorm_eq : (lpNorm (radialMeasure D) Ω (p * s.conjExponent) u) ^ p =
      (∑ n ∈ Ω, radialMeasure D n * |u n| ^ (p * s.conjExponent)) ^ (1 / s.conjExponent) := by
    rw [lpNorm_def, ← Real.rpow_mul hsum_nn]; congr 1; field_simp [hp0.ne', hs'_pos.ne']
  have hrpow := Real.rpow_le_rpow hsum_nn hsum_le (one_div_nonneg.mpr hs'_pos.le)
  rw [← hnorm_eq, Real.mul_rpow (Real.rpow_nonneg hM_nn _)
      (mul_nonneg hC₂_pos.le (Real.rpow_nonneg hT_pos.le _)),
    ← Real.rpow_mul hM_nn, mul_one_div_cancel hs'_pos.ne', Real.rpow_one,
    Real.mul_rpow hC₂_pos.le (Real.rpow_nonneg hT_pos.le _),
    ← Real.rpow_mul hT_pos.le, hr_eq,
    show s.conjExponent * (p - D / s) * (1 / s.conjExponent) = p - D / s by
      field_simp [hs'_pos.ne']] at hrpow
  exact hrpow.trans_eq (by dsimp only [M]; ring)

/-- Combined capacitary-radius estimates on the radial path graph across the supercritical
(`p > D`), critical (`p = D`), and subcritical (`1 < p < D`, `s > D / p`) regimes. -/
theorem prop_radial_path_cap_scales {D : ℝ} (hD : 1 < D) :
    (∀ {p : ℝ}, D < p → ∃ C > 0, ∀ Ω : Finset ℕ, Ω.Nonempty → 2 ≤ radialOuterRadius Ω →
      capRadius (radialWeight D) p Ω ≤ C * (radialOuterRadius Ω : ℝ) ^ (p - D)) ∧
    (∃ C > 0, ∀ {p : ℝ}, p = D → ∀ Ω : Finset ℕ, Ω.Nonempty → 2 ≤ radialOuterRadius Ω →
      capRadius (radialWeight D) p Ω ≤ C * (Real.log (radialOuterRadius Ω : ℝ)) ^ (p - 1)) ∧
    (∀ {p s : ℝ}, 1 < p → p < D → D / p < s → ∃ C > 0, ∀ Ω : Finset ℕ, Ω.Nonempty →
      2 ≤ radialOuterRadius Ω →
      capRadiusS (radialWeight D) (radialMeasure D) p s Ω ≤
        C * (radialOuterRadius Ω : ℝ) ^ (p - D / s)) :=
  ⟨fun hp ↦ prop_radial_path_cap_supercrit hD hp,
    let ⟨C, hC_pos, hC⟩ := prop_radial_path_cap_crit hD
    ⟨C, hC_pos, by rintro _ rfl; exact hC⟩,
    fun hp hpD hs ↦ prop_radial_path_cap_subcrit hD hp hpD hs⟩

end CapacitaryScales

/-! ### Radial Lyapunov-Type Inequalities -/

section LyapunovInequalities

private lemma inv_mul_rpow_neg_le_inv {C A R e : ℝ} (hA : 0 ≤ A) (hR : 0 < R)
    (hle : R ≤ C * A ^ e) : C⁻¹ * A ^ (-e) ≤ R⁻¹ := by
  calc C⁻¹ * A ^ (-e) = (C * A ^ e)⁻¹ := by rw [Real.rpow_neg hA, mul_inv]
    _ ≤ R⁻¹ := inv_anti₀ hR hle

/-- Supercritical radial Lyapunov-type inequality (`p > D > 1`):
`c * τ_Ω ^ (-(p - D)) ≤ ‖w₊‖_{ℓ^1(Ω, μ)}` for any nontrivial Dirichlet solution on `Ω` with
`τ_Ω ≥ 2`. -/
theorem thm_radial_path_lyap_supercrit {D : ℝ} (hD : 1 < D) {p : ℝ} (hp : D < p) :
    ∃ c > 0, ∀ Ω : Finset ℕ, Ω.Nonempty → 2 ≤ radialOuterRadius Ω → ∀ w u : ℕ → ℝ,
      IsDirichletSol SimpleGraph.natRayGraph (radialWeight D) (radialMeasure D) p Ω w u →
      u ≠ 0 →
      c * (radialOuterRadius Ω : ℝ) ^ (-(p - D)) ≤
        lpNorm (radialMeasure D) Ω 1 (fun x ↦ posPart (w x)) := by
  obtain ⟨C, hC_pos, hC⟩ := prop_radial_path_cap_supercrit hD hp
  refine ⟨C⁻¹, inv_pos.mpr hC_pos, fun Ω hΩ hT w u hsol hu_ne ↦ ?_⟩
  exact (inv_mul_rpow_neg_le_inv (Nat.cast_nonneg _)
    (capRadius_pos SimpleGraph.natRayGraph_connected (isEdgeWeight_radialWeight D)
      (hD.trans hp) hΩ) (hC Ω hΩ hT)).trans
    (lyapunov_capRadius SimpleGraph.natRayGraph_connected (isEdgeWeight_radialWeight D)
      (radialMeasure_pos D) (hD.trans hp) hΩ hsol hu_ne)

/-- Critical radial Lyapunov-type inequality (`p = D > 1`):
`c * (log τ_Ω) ^ (1 - D) ≤ ‖w₊‖_{ℓ^1(Ω, μ)}` for any nontrivial Dirichlet solution on `Ω` with
`τ_Ω ≥ 2`. -/
theorem thm_radial_path_lyap_crit {D : ℝ} (hD : 1 < D) :
    ∃ c > 0, ∀ Ω : Finset ℕ, Ω.Nonempty → 2 ≤ radialOuterRadius Ω → ∀ w u : ℕ → ℝ,
      IsDirichletSol SimpleGraph.natRayGraph (radialWeight D) (radialMeasure D) D Ω w u →
      u ≠ 0 →
      c * (Real.log (radialOuterRadius Ω : ℝ)) ^ (1 - D) ≤
        lpNorm (radialMeasure D) Ω 1 (fun x ↦ posPart (w x)) := by
  obtain ⟨C, hC_pos, hC⟩ := prop_radial_path_cap_crit hD
  refine ⟨C⁻¹, inv_pos.mpr hC_pos, fun Ω hΩ hT w u hsol hu_ne ↦ ?_⟩
  have hT_real : (2 : ℝ) ≤ (radialOuterRadius Ω : ℝ) := by exact_mod_cast hT
  have hlog_nn : 0 ≤ Real.log (radialOuterRadius Ω : ℝ) := (Real.log_pos (by linarith)).le
  rw [show 1 - D = -(D - 1) by ring]
  exact (inv_mul_rpow_neg_le_inv hlog_nn
    (capRadius_pos SimpleGraph.natRayGraph_connected (isEdgeWeight_radialWeight D) hD hΩ)
    (hC Ω hΩ hT)).trans (lyapunov_capRadius SimpleGraph.natRayGraph_connected
      (isEdgeWeight_radialWeight D) (radialMeasure_pos D) hD hΩ hsol hu_ne)

/-- Subcritical radial Lyapunov-type inequality (`1 < p < D`, `s > D / p`):
`c * τ_Ω ^ (-(p - D / s)) ≤ ‖w₊‖_{ℓ^s(Ω, μ)}` for any nontrivial Dirichlet solution on `Ω` with
`τ_Ω ≥ 2`. -/
theorem thm_radial_path_lyap_subcrit {D : ℝ} (hD : 1 < D) {p s : ℝ} (hp : 1 < p) (hpD : p < D)
    (hs : D / p < s) :
    ∃ c > 0, ∀ Ω : Finset ℕ, Ω.Nonempty → 2 ≤ radialOuterRadius Ω → ∀ w u : ℕ → ℝ,
      IsDirichletSol SimpleGraph.natRayGraph (radialWeight D) (radialMeasure D) p Ω w u →
      u ≠ 0 →
      c * (radialOuterRadius Ω : ℝ) ^ (-(p - D / s)) ≤
        lpNorm (radialMeasure D) Ω s (fun x ↦ posPart (w x)) := by
  obtain ⟨C, hC_pos, hC⟩ := prop_radial_path_cap_subcrit hD hp hpD hs
  have hs1 : 1 < s := lt_trans ((one_lt_div (zero_lt_one.trans hp)).mpr hpD) hs
  refine ⟨C⁻¹, inv_pos.mpr hC_pos, fun Ω hΩ hT w u hsol hu_ne ↦ ?_⟩
  exact (inv_mul_rpow_neg_le_inv (Nat.cast_nonneg _)
    (capRadiusS_pos SimpleGraph.natRayGraph_connected (isEdgeWeight_radialWeight D)
      (radialMeasure_pos D) hp hs1 hΩ) (hC Ω hΩ hT)).trans
    (lyapunov_capRadiusS SimpleGraph.natRayGraph_connected (isEdgeWeight_radialWeight D)
      (radialMeasure_pos D) hp hs1 hsol hu_ne)

/-- Combined radial Lyapunov-type inequalities across the supercritical (`p > D`), critical
(`p = D`), and subcritical (`1 < p < D`, `s > D / p`) regimes. -/
theorem thm_radial_path_lyap {D : ℝ} (hD : 1 < D) :
    (∀ {p : ℝ}, D < p → ∃ c > 0, ∀ Ω : Finset ℕ, Ω.Nonempty → 2 ≤ radialOuterRadius Ω →
      ∀ w u : ℕ → ℝ,
        IsDirichletSol SimpleGraph.natRayGraph (radialWeight D) (radialMeasure D) p Ω w u →
        u ≠ 0 →
        c * (radialOuterRadius Ω : ℝ) ^ (-(p - D)) ≤
          lpNorm (radialMeasure D) Ω 1 (fun x ↦ posPart (w x))) ∧
    (∃ c > 0, ∀ {p : ℝ}, p = D → ∀ Ω : Finset ℕ, Ω.Nonempty → 2 ≤ radialOuterRadius Ω →
      ∀ w u : ℕ → ℝ,
        IsDirichletSol SimpleGraph.natRayGraph (radialWeight D) (radialMeasure D) p Ω w u →
        u ≠ 0 →
        c * (Real.log (radialOuterRadius Ω : ℝ)) ^ (1 - p) ≤
          lpNorm (radialMeasure D) Ω 1 (fun x ↦ posPart (w x))) ∧
    (∀ {p s : ℝ}, 1 < p → p < D → D / p < s → ∃ c > 0, ∀ Ω : Finset ℕ, Ω.Nonempty →
      2 ≤ radialOuterRadius Ω → ∀ w u : ℕ → ℝ,
        IsDirichletSol SimpleGraph.natRayGraph (radialWeight D) (radialMeasure D) p Ω w u →
        u ≠ 0 →
        c * (radialOuterRadius Ω : ℝ) ^ (-(p - D / s)) ≤
          lpNorm (radialMeasure D) Ω s (fun x ↦ posPart (w x))) :=
  ⟨fun hp ↦ thm_radial_path_lyap_supercrit hD hp,
    let ⟨c, hc_pos, hc⟩ := thm_radial_path_lyap_crit hD
    ⟨c, hc_pos, by rintro _ rfl; exact hc⟩,
    fun hp hpD hs ↦ thm_radial_path_lyap_subcrit hD hp hpD hs⟩

end LyapunovInequalities

end Papers.arxiv_2607_08405

module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ernesto G. Birgin, Alberto De Marchi,
and Patrick Mehlitz, "Elastically safeguarded augmented Lagrangian methods",
arXiv:2607.02697 (submitted 2026-07-02, updated 2026-07-07), https://arxiv.org/abs/2607.02697.
Original paper copyright (c) 2026 Ernesto G. Birgin, Alberto De Marchi, and Patrick Mehlitz,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Data.Nat.Nth
public import Papers.arxiv_2607_02697.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Basic Identities, Calculus, and Elastic Safeguarding Laws

Basic Euclidean inequalities, subsequential limit tools, Lagrangian and augmented Lagrangian
gradient formulas, multiplier-update identities (Remark 2.1),
Algorithm 2 penalty/safeguard closed forms, safeguarding decay properties
(Eqs. (2.6) and (2.7)), and bridges to
`Optimization.NonlinearProgram`.

## Main declarations

- **Euclidean and extent helpers**: `norm_ofLp_le_norm`, `norm_coordMax_zero_sub_le`,
  `norm_adjoint_le`, `setExtent_nonneg`, `norm_le_setExtent`,
  `norm_le_abs_mul_setExtent_of_mem_smul`.
- **Subsequential convergence helpers**: `tendsto_atTop_principal_iff_nth`,
  `exists_subseq_tendsto_of_bounded`, `exists_subseq_tendsto_top_of_unbounded`,
  `mapClusterPt_iff_exists_infinite_tendsto`.
- **Calculus and gradient rules**: `NLP.hasGradientAt_lagrangian`, `NLP.gradient_lagrangian`,
  `NLP.hasGradientAt_feasMeas`, `NLP.gradient_feasMeas`, `NLP.hasGradientAt_pertFeasMeas`,
  `NLP.gradient_pertFeasMeas`, `NLP.hasGradientAt_augLag`,
  `NLP.gradient_augLag_eq_pertFeasMeas`, `NLP.gradient_augLag`.
- **Multiplier-update identities**: `ElasticALM.g_sub_z_eq_coordMax`,
  `ElasticALM.residual_eq_max_norm_coordMax`, `ElasticALM.mu_eq_coordMax`,
  `ElasticALM.mu_nonneg`, `ElasticALM.upsilon_smul_mu_eq`, `ElasticALM.upsilon_smul_lam_eq`,
  `ElasticALM.gradient_lagrangian_eq_gradient_augLag`.
- **Algorithm 2 dynamics and safeguarding**: `ElasticALM.updateCount`,
  `ElasticALM.IsElasticALM.upsilon_pos`, `ElasticALM.IsElasticALM.rho_pos`,
  `ElasticALM.IsElasticALM.upsilon_antitone`, `ElasticALM.IsElasticALM.upsilon_eq_pow_mul`,
  `ElasticALM.IsElasticALM.rho_eq_pow_mul`, `ElasticALM.IsElasticALM.upsilon_mul_rho_eq`,
  `ElasticALM.IsElasticALM.upsilon_mul_rho_sq_eq`, `ElasticALM.IsElasticALM.upsilon_ge_pow_mul`,
  `ElasticALM.IsElasticALM.norm_muHat_le`, `ElasticALM.IsElasticALM.norm_lamHat_le`,
  `ElasticALM.IsElasticALM.upsilon_bounded_below_or_tendsto_zero`,
  `ElasticALM.IsElasticALM.residual_tendsto_zero_of_bounded_below`,
  `ElasticALM.IsElasticALM.tendsto_upsilon_smul_muHat_zero`,
  `ElasticALM.IsElasticALM.tendsto_upsilon_smul_lamHat_zero`,
  `ElasticALM.IsElasticALM.tendsto_upsilon_mul_sq_zero`.
- **Bridges to `NonlinearProgram`**: `NLP.isFeasible_iff_toNonlinearProgram`,
  `NLP.lagrangian_eq_toNonlinearProgram`, `NLP.isStationary_iff_exists_isKKTPoint`,
  `NLP.hasMFCQ_iff_primal`.
-/

@[expose] public section

open Filter Set
open scoped Topology BigOperators Gradient InnerProductSpace Pointwise

namespace Papers.arxiv_2607_02697

/-! ### 1. Euclidean Norms, `coordMax`/`coordMin`, Adjoints, and `setExtent` -/

section EuclideanHelpers

/-- The infinity norm `‖WithLp.ofLp x‖` is bounded by the Euclidean norm `‖x‖`. -/
theorem norm_ofLp_le_norm {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : ‖WithLp.ofLp x‖ ≤ ‖x‖ := by
  rw [Pi.norm_def, ← coe_nnNorm x, NNReal.coe_le_coe]
  refine Finset.sup_le fun i _ ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm]
  exact PiLp.norm_apply_le x i

/-- Nonexpansiveness of `u ↦ coordMax 0 u` in the Euclidean norm. -/
theorem norm_coordMax_zero_sub_le {m : ℕ} (u v : EuclideanSpace ℝ (Fin m)) :
    ‖coordMax 0 u - coordMax 0 v‖ ≤ ‖u - v‖ := by
  have hsq : ‖coordMax 0 u - coordMax 0 v‖ ^ 2 ≤ ‖u - v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [PiLp.sub_apply, coordMax_apply, PiLp.zero_apply, Real.norm_eq_abs, sq_abs]
    have habs := abs_max_sub_max_le_abs (u i) (v i) 0
    rw [max_comm (u i) 0, max_comm (v i) 0] at habs
    exact sq_le_sq.2 habs
  simpa [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hsq

/-- Operator norm bound for the Hilbert-space adjoint `(A : E →L[ℝ] F).adjoint`. -/
theorem norm_adjoint_le {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (A : E →L[ℝ] F) (y : F) : ‖A.adjoint y‖ ≤ ‖A‖ * ‖y‖ := by
  have hnorm : ‖A.adjoint‖ = ‖A‖ := (ContinuousLinearMap.adjoint (𝕜 := ℝ)).norm_map A
  calc ‖A.adjoint y‖ ≤ ‖A.adjoint‖ * ‖y‖ := A.adjoint.le_opNorm y
    _ = ‖A‖ * ‖y‖ := by rw [hnorm]

/-- Nonnegativity of `setExtent B` for any nonempty compact set `B`. -/
theorem setExtent_nonneg {d : ℕ} {B : Set (EuclideanSpace ℝ (Fin d))}
    (hne : B.Nonempty) (hcomp : IsCompact B) : 0 ≤ setExtent B := by
  rcases hne with ⟨x, hx⟩
  have hbdd : BddAbove (norm '' B) := (hcomp.image continuous_norm).bddAbove
  exact (norm_nonneg x).trans (le_csSup hbdd ⟨x, hx, rfl⟩)

/-- Every point of a compact set `B` satisfies `‖x‖ ≤ setExtent B`. -/
theorem norm_le_setExtent {d : ℕ} {B : Set (EuclideanSpace ℝ (Fin d))}
    (hcomp : IsCompact B) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ B) : ‖x‖ ≤ setExtent B := by
  have hbdd : BddAbove (norm '' B) := (hcomp.image continuous_norm).bddAbove
  exact le_csSup hbdd ⟨x, hx, rfl⟩

/-- Scaling bound `‖x‖ ≤ |r| * setExtent B` whenever `x ∈ r • B` and `B` is compact. -/
theorem norm_le_abs_mul_setExtent_of_mem_smul {d : ℕ} {B : Set (EuclideanSpace ℝ (Fin d))}
    (hcomp : IsCompact B) {r : ℝ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ r • B) :
    ‖x‖ ≤ |r| * setExtent B := by
  rcases hx with ⟨y, hy, rfl⟩
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm_le_setExtent hcomp hy) (abs_nonneg r)

end EuclideanHelpers

/-! ### 2. Subsequential Limits and Cluster Points -/

section Subsequences

private lemma map_nth_atTop_eq {K : Set ℕ} (hK : K.Infinite) :
    Filter.map (Nat.nth (· ∈ K)) atTop = atTop ⊓ 𝓟 K := by
  classical
  let φ := Nat.nth (· ∈ K)
  have hmono : StrictMono φ := Nat.nth_strictMono hK
  refine le_antisymm (tendsto_inf.2 ⟨hmono.tendsto_atTop,
    tendsto_principal.2 (Eventually.of_forall fun m ↦ Nat.nth_mem_of_infinite hK m)⟩) ?_
  intro s hs
  obtain ⟨M, hM⟩ := eventually_atTop.1 (mem_map.1 hs)
  rw [mem_inf_principal]
  change ∀ᶠ k in atTop, k ∈ K → k ∈ s
  rw [eventually_atTop]
  refine ⟨φ M, fun k hk hkK ↦ ?_⟩
  have hc : M ≤ Nat.count (· ∈ K) k := by
    by_contra hlt
    have hlt_val := hmono (lt_of_not_ge hlt)
    change Nat.nth (· ∈ K) (Nat.count (· ∈ K) k) < φ M at hlt_val
    rw [Nat.nth_count hkK] at hlt_val
    exact absurd hlt_val (not_lt.2 hk)
  simpa [φ, Nat.nth_count hkK] using hM (Nat.count (· ∈ K) k) hc

private lemma exists_infinite_tendsto_of_subseq {α : Type*} [TopologicalSpace α] {K : Set ℕ}
    (hK : K.Infinite) {u : ℕ → α} {a : α} {ψ : ℕ → ℕ} (hψ_mono : StrictMono ψ)
    (hψ_tend : Tendsto (fun m ↦ u (Nat.nth (· ∈ K) (ψ m))) atTop (𝓝 a)) :
    ∃ L ⊆ K, L.Infinite ∧ Tendsto u (atTop ⊓ 𝓟 L) (𝓝 a) := by
  classical
  let φ := Nat.nth (· ∈ K)
  let L : Set ℕ := Set.range (φ ∘ ψ)
  have hL_sub : L ⊆ K := by
    rintro k ⟨m, rfl⟩
    exact Nat.nth_mem_of_infinite hK (ψ m)
  have hφψ_inj : Function.Injective (φ ∘ ψ) :=
    (Nat.nth_strictMono hK).injective.comp hψ_mono.injective
  have hL_inf : L.Infinite := Set.infinite_range_of_injective hφψ_inj
  refine ⟨L, hL_sub, hL_inf, fun s hs ↦ ?_⟩
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hψ_tend hs)
  rw [mem_map, mem_inf_principal]
  change ∀ᶠ k in atTop, k ∈ L → u k ∈ s
  rw [eventually_atTop]
  refine ⟨φ (ψ M), fun k hk hkL ↦ ?_⟩
  rcases hkL with ⟨m, rfl⟩
  have hm : M ≤ m := by
    by_contra hlt
    exact absurd ((Nat.nth_strictMono hK).comp hψ_mono (lt_of_not_ge hlt)) (not_lt.2 hk)
  exact hM m hm

/-- Along an infinite index set `K ⊆ ℕ`, convergence on `atTop ⊓ 𝓟 K` is equivalent to
convergence along the increasing enumeration `Nat.nth (· ∈ K)`. -/
theorem tendsto_atTop_principal_iff_nth {α : Type*} {K : Set ℕ} (hK : K.Infinite)
    {u : ℕ → α} {l : Filter α} :
    Tendsto (u ∘ Nat.nth (· ∈ K)) atTop l ↔ Tendsto u (atTop ⊓ 𝓟 K) l := by
  change Tendsto u (Filter.map (Nat.nth (· ∈ K)) atTop) l ↔ _
  rw [map_nth_atTop_eq hK]

/-- Every bounded subsequence `{u k}_{k ∈ K}` in `EuclideanSpace ℝ (Fin d)` admits an infinite
subset `L ⊆ K` along which `u` converges. -/
theorem exists_subseq_tendsto_of_bounded {d : ℕ} {u : ℕ → EuclideanSpace ℝ (Fin d)}
    {K : Set ℕ} (hK : K.Infinite) {R : ℝ} (hbnd : ∀ k ∈ K, ‖u k‖ ≤ R) :
    ∃ L ⊆ K, L.Infinite ∧ ∃ a, Tendsto u (atTop ⊓ 𝓟 L) (𝓝 a) := by
  let φ := Nat.nth (· ∈ K)
  have hcomp : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) :=
    isCompact_closedBall 0 R
  have hmem : ∀ m, u (φ m) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R := fun m ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hbnd (φ m) (Nat.nth_mem_of_infinite hK m)
  obtain ⟨a, -, ψ, hψ_mono, hψ_tend⟩ := hcomp.tendsto_subseq hmem
  obtain ⟨L, hL_sub, hL_inf, hL_tend⟩ :=
    exists_infinite_tendsto_of_subseq hK hψ_mono hψ_tend
  exact ⟨L, hL_sub, hL_inf, a, hL_tend⟩

/-- Every unbounded subsequence `{u k}_{k ∈ K}` in a normed space admits an infinite subset
`L ⊆ K` with `‖u k‖ →_L +∞`. -/
theorem exists_subseq_tendsto_top_of_unbounded {E : Type*} [NormedAddCommGroup E]
    {u : ℕ → E} {K : Set ℕ} (hunb : ¬ ∃ R : ℝ, ∀ k ∈ K, ‖u k‖ ≤ R) :
    ∃ L ⊆ K, L.Infinite ∧ Tendsto (fun k ↦ ‖u k‖) (atTop ⊓ 𝓟 L) atTop := by
  classical
  have hstep : ∀ (N : ℕ) (B : ℝ), ∃ k ∈ K, N < k ∧ B ≤ ‖u k‖ := by
    intro N B
    let S : Finset ℕ := (Finset.range (N + 1)).filter (· ∈ K)
    let R0 : ℝ := ∑ k ∈ S, ‖u k‖
    by_contra hnone
    push Not at hnone
    refine hunb ⟨max R0 B, fun k hk ↦ ?_⟩
    by_cases hkN : k ≤ N
    · have hkS : k ∈ S := Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hkN), hk⟩
      exact (Finset.single_le_sum (fun j _ ↦ norm_nonneg (u j)) hkS).trans (le_max_left _ _)
    · exact (hnone k hk (lt_of_not_ge hkN)).le.trans (le_max_right _ _)
  choose next hnextK hnextGt hnextNorm using hstep
  let seq : ℕ → ℕ := Nat.rec (next 0 0) (fun m prev ↦ next prev (m + 1))
  have hseqK : ∀ m, seq m ∈ K := fun m ↦ by cases m <;> exact hnextK _ _
  have hseqMono : StrictMono seq := strictMono_nat_of_lt_succ fun m ↦ hnextGt (seq m) (m + 1)
  have hseqNorm : ∀ m : ℕ, (m : ℝ) ≤ ‖u (seq m)‖ := fun m ↦ by
    cases m with
    | zero => simp [norm_nonneg]
    | succ k => simpa [Nat.cast_add, Nat.cast_one] using hnextNorm (seq k) (k + 1)
  let L : Set ℕ := Set.range seq
  refine ⟨L, Set.range_subset_iff.2 hseqK, Set.infinite_range_of_injective hseqMono.injective, ?_⟩
  rw [tendsto_atTop]
  intro b
  obtain ⟨M, hM⟩ := exists_nat_ge b
  rw [eventually_inf_principal, eventually_atTop]
  refine ⟨seq M, fun k hk hkL ↦ ?_⟩
  rcases hkL with ⟨m, rfl⟩
  have hm : M ≤ m := by
    by_contra hlt
    exact absurd (hseqMono (lt_of_not_ge hlt)) (not_lt.2 hk)
  exact hM.trans ((Nat.cast_le.2 hm).trans (hseqNorm m))

/-- A point `a` is a cluster point of `u` along `atTop ⊓ 𝓟 K` (`K.Infinite`) iff `u` converges to
`a` along some infinite subset `L ⊆ K`. -/
theorem mapClusterPt_iff_exists_infinite_tendsto {α : Type*} [TopologicalSpace α]
    [FirstCountableTopology α] {u : ℕ → α} {K : Set ℕ} (hK : K.Infinite) {a : α} :
    MapClusterPt a (atTop ⊓ 𝓟 K) u ↔
      ∃ L ⊆ K, L.Infinite ∧ Tendsto u (atTop ⊓ 𝓟 L) (𝓝 a) := by
  let φ := Nat.nth (· ∈ K)
  constructor
  · intro hcl
    have hcl_atTop : MapClusterPt a atTop (u ∘ φ) := by
      rw [MapClusterPt, ← Filter.map_map, map_nth_atTop_eq hK]
      exact hcl
    obtain ⟨ψ, hψ_mono, hψ_tend⟩ := hcl_atTop.tendsto_subseq
    exact exists_infinite_tendsto_of_subseq hK hψ_mono hψ_tend
  · rintro ⟨L, hL_sub, hL_inf, hL_tend⟩
    have hL_ne : (atTop ⊓ 𝓟 L).NeBot := Filter.neBot_iff.2 fun hbot ↦ by
      have hmem : (∅ : Set ℕ) ∈ atTop ⊓ 𝓟 L := hbot ▸ Filter.mem_bot
      rw [mem_inf_principal] at hmem
      change ∀ᶠ k in atTop, k ∈ L → k ∈ (∅ : Set ℕ) at hmem
      obtain ⟨N, hN⟩ := eventually_atTop.1 hmem
      obtain ⟨k, hkL, hkN⟩ := hL_inf.exists_gt N
      exact hN k hkN.le hkL
    exact (hL_tend.mapClusterPt).mono (inf_le_inf_left atTop (principal_mono.2 hL_sub))

end Subsequences

/-! ### 3. Calculus Rules and Gradient Identities -/

section Calculus

private lemma hasGradientAt_inner_const {n d : ℕ} (v : EuclideanSpace ℝ (Fin d))
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    {x : EuclideanSpace ℝ (Fin n)} (hψ : DifferentiableAt ℝ ψ x) :
    HasGradientAt (fun y ↦ ⟪v, ψ y⟫_ℝ) ((fderiv ℝ ψ x).adjoint v) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hL : HasFDerivAt (fun y ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) v) (ψ y))
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) v).comp (fderiv ℝ ψ x)) x :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) v).hasFDerivAt.comp x hψ.hasFDerivAt
  refine hL.congr_fderiv (by ext w; simp [InnerProductSpace.toDual_apply_apply,
    ContinuousLinearMap.adjoint_inner_left])

private lemma hasDerivAt_half_max_sq (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * (max 0 s) ^ 2) (max 0 t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : (fun s : ℝ ↦ (1 / 2 : ℝ) * (max 0 s) ^ 2) =ᶠ[𝓝 t] fun _ ↦ 0 := by
      filter_upwards [Iio_mem_nhds ht] with s (hs : s < 0)
      simp [max_eq_left hs.le]
    simpa [max_eq_left ht.le] using (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [hasDerivAt_iff_isLittleO]
    simp only [max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      sub_zero, smul_eq_mul]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (mul_pos zero_lt_two hc)] with s hs
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      abs_pow, Real.norm_eq_abs]
    have hmax : |max (0 : ℝ) s| ≤ |s| := by
      rcases le_total 0 s with h | h <;> simp [h]
    calc (1 / 2 : ℝ) * |max (0 : ℝ) s| ^ 2
        ≤ (1 / 2 : ℝ) * |s| ^ 2 := by gcongr
      _ = ((1 / 2 : ℝ) * |s|) * |s| := by ring
      _ ≤ c * |s| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg s)
  · have hev : (fun s : ℝ ↦ (1 / 2 : ℝ) * (max 0 s) ^ 2) =ᶠ[𝓝 t] fun s ↦ (1 / 2 : ℝ) * s ^ 2 := by
      filter_upwards [Ioi_mem_nhds ht] with s (hs : 0 < s)
      rw [max_eq_right hs.le]
    have hd := HasDerivAt.const_mul (1 / 2 : ℝ) (hasDerivAt_pow 2 t)
    have hd' : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2) t t := by
      convert hd using 1; ring
    simpa [max_eq_right ht.le] using hd'.congr_of_eventuallyEq hev

private lemma hasGradientAt_half_norm_sq_coordMax {n m : ℕ}
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    {x : EuclideanSpace ℝ (Fin n)} (hψ : DifferentiableAt ℝ ψ x) :
    HasGradientAt (fun y ↦ (1 / 2 : ℝ) * ‖coordMax 0 (ψ y)‖ ^ 2)
      ((fderiv ℝ ψ x).adjoint (coordMax 0 (ψ x))) x := by
  have heq : (fun y ↦ (1 / 2 : ℝ) * ‖coordMax 0 (ψ y)‖ ^ 2) =
      fun y ↦ ∑ i : Fin m, (1 / 2 : ℝ) * (max 0 (ψ y i)) ^ 2 := by
    funext y
    rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Real.norm_eq_abs, sq_abs]
  rw [heq, hasGradientAt_iff_hasFDerivAt]
  have hsum : HasFDerivAt (fun y ↦ ∑ i : Fin m, (1 / 2 : ℝ) * (max 0 (ψ y i)) ^ 2)
      (∑ i : Fin m, max 0 (ψ x i) •
        ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ ψ x))) x := by
    refine HasFDerivAt.fun_sum fun i _ ↦ ?_
    have hi : HasFDerivAt (fun y ↦ ψ y i)
        ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ ψ x)) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hψ.hasFDerivAt
    exact HasDerivAt.comp_hasFDerivAt (h₂ := fun s : ℝ ↦ (1 / 2 : ℝ) * (max 0 s) ^ 2)
      x (hasDerivAt_half_max_sq (ψ x i)) hi
  refine hsum.congr_fderiv (by
    ext w
    simp only [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.adjoint_inner_left,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial, FunLike.coe_sum,
      Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.comp_apply, EuclideanSpace.proj, smul_eq_mul, PiLp.proj_apply,
      coordMax_apply, PiLp.zero_apply]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _)

private lemma hasGradientAt_half_norm_sq {n d : ℕ}
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    {x : EuclideanSpace ℝ (Fin n)} (hψ : DifferentiableAt ℝ ψ x) :
    HasGradientAt (fun y ↦ (1 / 2 : ℝ) * ‖ψ y‖ ^ 2) ((fderiv ℝ ψ x).adjoint (ψ x)) x := by
  have heq : (fun y ↦ (1 / 2 : ℝ) * ‖ψ y‖ ^ 2) =
      fun y ↦ ∑ i : Fin d, (1 / 2 : ℝ) * (ψ y i) ^ 2 := by
    funext y
    rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Real.norm_eq_abs, sq_abs]
  rw [heq, hasGradientAt_iff_hasFDerivAt]
  have hsum : HasFDerivAt (fun y ↦ ∑ i : Fin d, (1 / 2 : ℝ) * (ψ y i) ^ 2)
      (∑ i : Fin d, (ψ x i) • ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ ψ x))) x := by
    refine HasFDerivAt.fun_sum fun i _ ↦ ?_
    have hi : HasFDerivAt (fun y ↦ ψ y i)
        ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ ψ x)) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hψ.hasFDerivAt
    have hd : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2) (ψ x i) (ψ x i) := by
      have h1 := HasDerivAt.const_mul (1 / 2 : ℝ) (hasDerivAt_pow 2 (ψ x i))
      convert h1 using 1; ring
    exact HasDerivAt.comp_hasFDerivAt (h₂ := fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2) x hd hi
  refine hsum.congr_fderiv (by
    ext w
    simp only [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.adjoint_inner_left,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial, FunLike.coe_sum,
      Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.comp_apply, EuclideanSpace.proj, smul_eq_mul, PiLp.proj_apply]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _)

namespace NLP
variable {n m l : ℕ}

/-- Gradient rule for `fun y ↦ P.lagrangian y μ lam` at `x`. -/
theorem hasGradientAt_lagrangian (P : NLP n m l) {x : EuclideanSpace ℝ (Fin n)}
    (μ : EuclideanSpace ℝ (Fin m)) (lam : EuclideanSpace ℝ (Fin l))
    (hf : DifferentiableAt ℝ P.f x) (hg : DifferentiableAt ℝ P.g x)
    (hh : DifferentiableAt ℝ P.h x) :
    HasGradientAt (fun y ↦ P.lagrangian y μ lam)
      (gradient P.f x + (fderiv ℝ P.g x).adjoint μ + (fderiv ℝ P.h x).adjoint lam) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add, map_add]
  exact (hf.hasGradientAt.add (hasGradientAt_inner_const μ P.g hg)).add
    (hasGradientAt_inner_const lam P.h hh)

/-- Formula for `gradient (fun y ↦ P.lagrangian y μ lam) x`. -/
theorem gradient_lagrangian (P : NLP n m l) {x : EuclideanSpace ℝ (Fin n)}
    (μ : EuclideanSpace ℝ (Fin m)) (lam : EuclideanSpace ℝ (Fin l))
    (hf : DifferentiableAt ℝ P.f x) (hg : DifferentiableAt ℝ P.g x)
    (hh : DifferentiableAt ℝ P.h x) :
    gradient (fun y ↦ P.lagrangian y μ lam) x =
      gradient P.f x + (fderiv ℝ P.g x).adjoint μ + (fderiv ℝ P.h x).adjoint lam :=
  (P.hasGradientAt_lagrangian μ lam hf hg hh).gradient

/-- Gradient rule for the feasibility measure `P.feasMeas` at `x`. -/
theorem hasGradientAt_feasMeas (P : NLP n m l) {x : EuclideanSpace ℝ (Fin n)}
    (hg : DifferentiableAt ℝ P.g x) (hh : DifferentiableAt ℝ P.h x) :
    HasGradientAt P.feasMeas
      ((fderiv ℝ P.g x).adjoint (coordMax 0 (P.g x)) + (fderiv ℝ P.h x).adjoint (P.h x)) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add]
  exact (hasGradientAt_half_norm_sq_coordMax P.g hg).add (hasGradientAt_half_norm_sq P.h hh)

/-- Formula for `gradient P.feasMeas x`. -/
theorem gradient_feasMeas (P : NLP n m l) {x : EuclideanSpace ℝ (Fin n)}
    (hg : DifferentiableAt ℝ P.g x) (hh : DifferentiableAt ℝ P.h x) :
    gradient P.feasMeas x =
      (fderiv ℝ P.g x).adjoint (coordMax 0 (P.g x)) + (fderiv ℝ P.h x).adjoint (P.h x) :=
  (P.hasGradientAt_feasMeas hg hh).gradient

/-- Gradient rule for the perturbed feasibility measure `P.pertFeasMeas υ μ lam` at `x`. -/
theorem hasGradientAt_pertFeasMeas (P : NLP n m l) (upsilon : ℝ)
    (μ : EuclideanSpace ℝ (Fin m)) (lam : EuclideanSpace ℝ (Fin l))
    {x : EuclideanSpace ℝ (Fin n)} (hg : DifferentiableAt ℝ P.g x)
    (hh : DifferentiableAt ℝ P.h x) :
    HasGradientAt (P.pertFeasMeas upsilon μ lam)
      ((fderiv ℝ P.g x).adjoint (coordMax 0 (P.g x + upsilon • μ)) +
        (fderiv ℝ P.h x).adjoint (P.h x + upsilon • lam)) x := by
  have hg' : DifferentiableAt ℝ (fun y ↦ P.g y + upsilon • μ) x := hg.add_const (upsilon • μ)
  have hh' : DifferentiableAt ℝ (fun y ↦ P.h y + upsilon • lam) x := hh.add_const (upsilon • lam)
  have hfg : fderiv ℝ (fun y ↦ P.g y + upsilon • μ) x = fderiv ℝ P.g x :=
    (hg.hasFDerivAt.add_const (upsilon • μ)).fderiv
  have hfh : fderiv ℝ (fun y ↦ P.h y + upsilon • lam) x = fderiv ℝ P.h x :=
    (hh.hasFDerivAt.add_const (upsilon • lam)).fderiv
  have h1 := hasGradientAt_half_norm_sq_coordMax (fun y ↦ P.g y + upsilon • μ) hg'
  have h2 := hasGradientAt_half_norm_sq (fun y ↦ P.h y + upsilon • lam) hh'
  rw [hfg] at h1
  rw [hfh] at h2
  rw [hasGradientAt_iff_hasFDerivAt, map_add]
  exact h1.add h2

/-- Formula for `gradient (P.pertFeasMeas upsilon μ lam) x`. -/
theorem gradient_pertFeasMeas (P : NLP n m l) (upsilon : ℝ)
    (μ : EuclideanSpace ℝ (Fin m)) (lam : EuclideanSpace ℝ (Fin l))
    {x : EuclideanSpace ℝ (Fin n)} (hg : DifferentiableAt ℝ P.g x)
    (hh : DifferentiableAt ℝ P.h x) :
    gradient (P.pertFeasMeas upsilon μ lam) x =
      (fderiv ℝ P.g x).adjoint (coordMax 0 (P.g x + upsilon • μ)) +
        (fderiv ℝ P.h x).adjoint (P.h x + upsilon • lam) :=
  (P.hasGradientAt_pertFeasMeas upsilon μ lam hg hh).gradient

/-- Gradient rule for `fun y ↦ P.augLag υ y μ lam` at `x`. -/
theorem hasGradientAt_augLag (P : NLP n m l) (upsilon : ℝ)
    (μ : EuclideanSpace ℝ (Fin m)) (lam : EuclideanSpace ℝ (Fin l))
    {x : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ P.f x)
    (hg : DifferentiableAt ℝ P.g x) (hh : DifferentiableAt ℝ P.h x) :
    HasGradientAt (fun y ↦ P.augLag upsilon y μ lam)
      (gradient P.f x + upsilon⁻¹ • gradient (P.pertFeasMeas upsilon μ lam) x) x := by
  have heq : (fun y ↦ P.augLag upsilon y μ lam) =
      fun y ↦ P.f y + upsilon⁻¹ * P.pertFeasMeas upsilon μ lam y := by
    funext y
    simp only [NLP.augLag_apply, NLP.pertFeasMeas_apply]
    ring
  rw [heq, hasGradientAt_iff_hasFDerivAt, map_add, map_smul]
  have hp := HasFDerivAt.const_mul (P.hasGradientAt_pertFeasMeas upsilon μ lam hg hh) upsilon⁻¹
  rw [P.gradient_pertFeasMeas upsilon μ lam hg hh]
  exact hf.hasGradientAt.add hp

/-- Formula for `gradient (fun y ↦ P.augLag υ y μ lam) x` via `gradient P.pertFeasMeas`. -/
theorem gradient_augLag_eq_pertFeasMeas (P : NLP n m l) (upsilon : ℝ)
    (μ : EuclideanSpace ℝ (Fin m)) (lam : EuclideanSpace ℝ (Fin l))
    {x : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ P.f x)
    (hg : DifferentiableAt ℝ P.g x) (hh : DifferentiableAt ℝ P.h x) :
    gradient (fun y ↦ P.augLag upsilon y μ lam) x =
      gradient P.f x + upsilon⁻¹ • gradient (P.pertFeasMeas upsilon μ lam) x :=
  (P.hasGradientAt_augLag upsilon μ lam hf hg hh).gradient

/-- Formula for `gradient (fun y ↦ P.augLag υ y μ lam) x` with explicit multiplier updates. -/
theorem gradient_augLag (P : NLP n m l) {upsilon : ℝ} (hu : 0 < upsilon)
    (μ : EuclideanSpace ℝ (Fin m)) (lam : EuclideanSpace ℝ (Fin l))
    {x : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ P.f x)
    (hg : DifferentiableAt ℝ P.g x) (hh : DifferentiableAt ℝ P.h x) :
    gradient (fun y ↦ P.augLag upsilon y μ lam) x =
      gradient P.f x +
        (fderiv ℝ P.g x).adjoint (coordMax 0 (μ + upsilon⁻¹ • P.g x)) +
        (fderiv ℝ P.h x).adjoint (lam + upsilon⁻¹ • P.h x) := by
  rw [P.gradient_augLag_eq_pertFeasMeas upsilon μ lam hf hg hh,
    P.gradient_pertFeasMeas upsilon μ lam hg hh, smul_add,
    ← ContinuousLinearMap.map_smul, ← ContinuousLinearMap.map_smul]
  have h1 : upsilon⁻¹ • coordMax 0 (P.g x + upsilon • μ) =
      coordMax 0 (μ + upsilon⁻¹ • P.g x) := by
    ext i
    simp only [PiLp.smul_apply, smul_eq_mul, coordMax_apply, PiLp.zero_apply, PiLp.add_apply]
    rw [mul_max_of_nonneg _ _ (inv_nonneg.2 hu.le), mul_zero, mul_add,
      ← mul_assoc, inv_mul_cancel₀ hu.ne', one_mul, add_comm]
  have h2 : upsilon⁻¹ • (P.h x + upsilon • lam) = lam + upsilon⁻¹ • P.h x := by
    ext i
    simp only [PiLp.smul_apply, smul_eq_mul, PiLp.add_apply]
    rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hu.ne', one_mul, add_comm]
  rw [h1, h2, add_assoc]

end NLP

end Calculus

/-! ### 4. Multiplier-Update Identities and Gradient Correspondence -/

namespace ElasticALM
section UpdateIdentities
variable {n m l : ℕ}

/-- `g(x^k) - z^k = max{g(x^k), -υ_k μ̂^k}` componentwise. -/
theorem g_sub_z_eq_coordMax (alg : ElasticALM n m l) (k : ℕ) :
    alg.prob.g (alg.x k) - alg.z k =
      coordMax (alg.prob.g (alg.x k)) (-(alg.upsilon k • alg.muHat k)) := by
  ext i
  simp only [PiLp.sub_apply, ElasticALM.z_def, coordMin_apply, PiLp.zero_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, coordMax_apply, PiLp.neg_apply]
  rcases le_total 0 (alg.prob.g (alg.x k) i + alg.upsilon k * alg.muHat k i) with hle | hle
  · rw [min_eq_left hle, max_eq_left (by linarith)]
    ring
  · rw [min_eq_right hle, max_eq_right (by linarith)]
    ring

/-- Alternative form `V_k = max{‖max{g(x^k), -υ_k μ̂^k}‖, ‖h(x^k)‖}` of the violation `V_k`. -/
theorem residual_eq_max_norm_coordMax (alg : ElasticALM n m l) (k : ℕ) :
    alg.residual k =
      max ‖coordMax (alg.prob.g (alg.x k)) (-(alg.upsilon k • alg.muHat k))‖
        ‖alg.prob.h (alg.x k)‖ := by
  rw [ElasticALM.residual_def, alg.g_sub_z_eq_coordMax k]

/-- Classical componentwise projection identity `μ^k = max{0, μ̂^k + g(x^k)/υ_k}` when
`0 < υ_k`. -/
theorem mu_eq_coordMax (alg : ElasticALM n m l) {k : ℕ} (hu : 0 < alg.upsilon k) :
    alg.mu k = coordMax 0 (alg.muHat k + (alg.upsilon k)⁻¹ • alg.prob.g (alg.x k)) := by
  ext i
  simp only [ElasticALM.mu_def, alg.g_sub_z_eq_coordMax k, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, coordMax_apply, PiLp.neg_apply, PiLp.zero_apply]
  rw [mul_max_of_nonneg _ _ (inv_nonneg.2 hu.le),
    mul_neg, ← mul_assoc, inv_mul_cancel₀ hu.ne', one_mul,
    add_max, add_neg_cancel, max_comm, add_comm]

/-- Nonnegativity of `μ^k` whenever `0 < υ_k`. -/
theorem mu_nonneg (alg : ElasticALM n m l) {k : ℕ} (hu : 0 < alg.upsilon k) (i : Fin m) :
    0 ≤ alg.mu k i := by
  rw [alg.mu_eq_coordMax hu, coordMax_apply]
  exact le_max_left 0 _

/-- Scaled identity `υ_k μ^k = max{0, υ_k μ̂^k + g(x^k)}`. -/
theorem upsilon_smul_mu_eq (alg : ElasticALM n m l) {k : ℕ} (hu : 0 < alg.upsilon k) :
    alg.upsilon k • alg.mu k = coordMax 0 (alg.prob.g (alg.x k) + alg.upsilon k • alg.muHat k) := by
  ext i
  simp only [PiLp.smul_apply, smul_eq_mul, alg.mu_eq_coordMax hu, coordMax_apply, PiLp.zero_apply,
    PiLp.add_apply]
  rw [mul_max_of_nonneg _ _ hu.le, mul_zero, mul_add,
    ← mul_assoc, mul_inv_cancel₀ hu.ne', one_mul, add_comm]

/-- Scaled identity `υ_k λ^k = υ_k λ̂^k + h(x^k)`. -/
theorem upsilon_smul_lam_eq (alg : ElasticALM n m l) {k : ℕ} (hu : 0 < alg.upsilon k) :
    alg.upsilon k • alg.lam k = alg.prob.h (alg.x k) + alg.upsilon k • alg.lamHat k := by
  ext i
  simp only [PiLp.smul_apply, smul_eq_mul, ElasticALM.lam_def, PiLp.add_apply]
  rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hu.ne', one_mul, add_comm]

/-- Gradient identity `∇_x L(x^k, μ^k, λ^k) = ∇_x L^a_{υ_k}(x^k, μ̂^k, λ̂^k)` when
`0 < υ_k` and `f, g, h` are differentiable at `x^k`. -/
theorem gradient_lagrangian_eq_gradient_augLag (alg : ElasticALM n m l) {k : ℕ}
    (hu : 0 < alg.upsilon k) (hf : DifferentiableAt ℝ alg.prob.f (alg.x k))
    (hg : DifferentiableAt ℝ alg.prob.g (alg.x k))
    (hh : DifferentiableAt ℝ alg.prob.h (alg.x k)) :
    gradient (fun y ↦ alg.prob.lagrangian y (alg.mu k) (alg.lam k)) (alg.x k) =
      gradient (fun y ↦ alg.prob.augLag (alg.upsilon k) y (alg.muHat k) (alg.lamHat k))
        (alg.x k) := by
  rw [alg.prob.gradient_lagrangian (alg.mu k) (alg.lam k) hf hg hh,
    alg.prob.gradient_augLag hu (alg.muHat k) (alg.lamHat k) hf hg hh,
    alg.mu_eq_coordMax hu, ElasticALM.lam_def]

end UpdateIdentities

/-! ### 5. Update Counter, Closed Forms, and Elastic Safeguarding Laws -/

section Dynamics

/-- Number of penalty decreases `u(k)` performed strictly before iteration `k`. -/
noncomputable def updateCount {n m l : ℕ} (alg : ElasticALM n m l) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    @ite _ (k = 0 ∨ alg.residual k ≤ alg.tau * alg.residual (k - 1))
      (Classical.propDecidable _) (updateCount alg k) (updateCount alg k + 1)

/-- Penalty-decrease counter evaluates to `0` at iteration `0`. -/
@[simp, grind =] theorem updateCount_zero {n m l : ℕ} (alg : ElasticALM n m l) :
    alg.updateCount 0 = 0 := rfl

/-- Step identity when no penalty decrease occurs at iteration `k`. -/
theorem updateCount_succ_of_le {n m l : ℕ} (alg : ElasticALM n m l) {k : ℕ}
    (hk : k = 0 ∨ alg.residual k ≤ alg.tau * alg.residual (k - 1)) :
    alg.updateCount (k + 1) = alg.updateCount k := by
  change @ite _ (k = 0 ∨ alg.residual k ≤ alg.tau * alg.residual (k - 1))
    (Classical.propDecidable _) (alg.updateCount k) (alg.updateCount k + 1) = _
  rw [ite_eq_left hk]

/-- Step identity when a penalty decrease occurs after iteration `k`. -/
theorem updateCount_succ_of_gt {n m l : ℕ} (alg : ElasticALM n m l) {k : ℕ}
    (hk : ¬ (k = 0 ∨ alg.residual k ≤ alg.tau * alg.residual (k - 1))) :
    alg.updateCount (k + 1) = alg.updateCount k + 1 := by
  change @ite _ (k = 0 ∨ alg.residual k ≤ alg.tau * alg.residual (k - 1))
    (Classical.propDecidable _) (alg.updateCount k) (alg.updateCount k + 1) = _
  rw [ite_eq_right hk]

/-- Monotonicity of the penalty-decrease counter `alg.updateCount`. -/
theorem updateCount_monotone {n m l : ℕ} (alg : ElasticALM n m l) :
    Monotone alg.updateCount := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  by_cases hk : k = 0 ∨ alg.residual k ≤ alg.tau * alg.residual (k - 1)
  · rw [alg.updateCount_succ_of_le hk]
  · rw [alg.updateCount_succ_of_gt hk]; omega

/-- Upper bound `alg.updateCount k ≤ k` for every iteration `k`. -/
theorem updateCount_le {n m l : ℕ} (alg : ElasticALM n m l) (k : ℕ) :
    alg.updateCount k ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hk : k = 0 ∨ alg.residual k ≤ alg.tau * alg.residual (k - 1)
    · rw [alg.updateCount_succ_of_le hk]; omega
    · rw [alg.updateCount_succ_of_gt hk]; omega

namespace IsElasticALM
variable {n m l : ℕ} {alg : ElasticALM n m l}

/-- Strict positivity `0 < alg.eta` from `0 < alg.gamma < alg.eta`. -/
theorem eta_pos (h : alg.IsElasticALM) : 0 < alg.eta :=
  h.2.2.2.2.2.2.1.1.trans h.2.2.2.2.2.2.2.1.1

/-- Strict bound `alg.eta < 1` from `alg.eta < √alg.gamma` and `alg.gamma < 1`. -/
theorem eta_lt_one (h : alg.IsElasticALM) : alg.eta < 1 := by
  have hγ : alg.gamma < 1 := h.2.2.2.2.2.2.1.2
  have hsq : Real.sqrt alg.gamma < 1 := by
    rw [Real.sqrt_lt' one_pos]; simpa using hγ
  exact h.2.2.2.2.2.2.2.1.2.trans hsq

/-- Contraction factor `alg.eta ^ 2 / alg.gamma < 1` from `alg.eta < √alg.gamma`. -/
theorem eta_sq_div_gamma_lt_one (h : alg.IsElasticALM) :
    alg.eta ^ 2 / alg.gamma < 1 := by
  have hγ_pos : 0 < alg.gamma := h.2.2.2.2.2.2.1.1
  rw [div_lt_one hγ_pos]
  have hη : alg.eta < Real.sqrt alg.gamma := h.2.2.2.2.2.2.2.1.2
  have hη_nn : 0 ≤ alg.eta := h.eta_pos.le
  calc alg.eta ^ 2 < (Real.sqrt alg.gamma) ^ 2 := sq_lt_sq' (by linarith) hη
    _ = alg.gamma := Real.sq_sqrt hγ_pos.le

/-- Nonnegativity `0 ≤ alg.eta ^ 2 / alg.gamma`. -/
theorem eta_sq_div_gamma_nonneg (h : alg.IsElasticALM) :
    0 ≤ alg.eta ^ 2 / alg.gamma :=
  div_nonneg (sq_nonneg _) h.2.2.2.2.2.2.1.1.le

/-- Exact closed forms `υ_k = γ^{u(k)} υ₀` and `ϱ_k = (η / γ)^{u(k)} ϱ₀`. -/
theorem upsilon_and_rho_eq_pow_mul (h : alg.IsElasticALM) (k : ℕ) :
    alg.upsilon k = alg.gamma ^ alg.updateCount k * alg.upsilon0 ∧
      alg.rho k = (alg.eta / alg.gamma) ^ alg.updateCount k * alg.rho 0 := by
  induction k with
  | zero =>
    simp [h.2.2.2.2.2.2.2.2.1]
  | succ k ih =>
    have hstep := h.2.2.2.2.2.2.2.2.2.2.2 k
    by_cases hc : k = 0 ∨ alg.residual k ≤ alg.tau * alg.residual (k - 1)
    · rw [ite_eq_left hc] at hstep
      rw [alg.updateCount_succ_of_le hc]
      exact ⟨hstep.1.trans ih.1, hstep.2.trans ih.2⟩
    · rw [ite_eq_right hc] at hstep
      rw [alg.updateCount_succ_of_gt hc]
      refine ⟨?_, ?_⟩
      · rw [hstep.1, ih.1, pow_succ']; ring
      · rw [hstep.2, ih.2, pow_succ']; ring

/-- Exact closed form `υ_k = γ^{u(k)} υ₀` for the penalty parameter. -/
theorem upsilon_eq_pow_mul (h : alg.IsElasticALM) (k : ℕ) :
    alg.upsilon k = alg.gamma ^ alg.updateCount k * alg.upsilon0 :=
  (h.upsilon_and_rho_eq_pow_mul k).1

/-- Exact closed form `ϱ_k = (η / γ)^{u(k)} ϱ₀` for the safeguard scaling factor. -/
theorem rho_eq_pow_mul (h : alg.IsElasticALM) (k : ℕ) :
    alg.rho k = (alg.eta / alg.gamma) ^ alg.updateCount k * alg.rho 0 :=
  (h.upsilon_and_rho_eq_pow_mul k).2

/-- Closed form `υ_k ϱ_k = η^{u(k)} υ₀ ϱ₀` for the safeguarding product. -/
theorem upsilon_mul_rho_eq (h : alg.IsElasticALM) (k : ℕ) :
    alg.upsilon k * alg.rho k = alg.eta ^ alg.updateCount k * alg.upsilon0 * alg.rho 0 := by
  have hγ_ne : alg.gamma ≠ 0 := h.2.2.2.2.2.2.1.1.ne'
  rw [h.upsilon_eq_pow_mul k, h.rho_eq_pow_mul k]
  have hpow : alg.gamma ^ alg.updateCount k * (alg.eta / alg.gamma) ^ alg.updateCount k =
      alg.eta ^ alg.updateCount k := by
    rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero _ hγ_ne)]
  calc (alg.gamma ^ alg.updateCount k * alg.upsilon0) *
        ((alg.eta / alg.gamma) ^ alg.updateCount k * alg.rho 0)
      = (alg.gamma ^ alg.updateCount k * (alg.eta / alg.gamma) ^ alg.updateCount k) *
          alg.upsilon0 * alg.rho 0 := by ring
    _ = alg.eta ^ alg.updateCount k * alg.upsilon0 * alg.rho 0 := by rw [hpow]

/-- Closed form `υ_k ϱ_k^2 = (η^2 / γ)^{u(k)} υ₀ ϱ₀^2`. -/
theorem upsilon_mul_rho_sq_eq (h : alg.IsElasticALM) (k : ℕ) :
    alg.upsilon k * (alg.rho k) ^ 2 =
      (alg.eta ^ 2 / alg.gamma) ^ alg.updateCount k * alg.upsilon0 * (alg.rho 0) ^ 2 := by
  have hγ_ne : alg.gamma ≠ 0 := h.2.2.2.2.2.2.1.1.ne'
  rw [h.upsilon_eq_pow_mul k, h.rho_eq_pow_mul k]
  have hpow : alg.gamma ^ alg.updateCount k * ((alg.eta / alg.gamma) ^ alg.updateCount k) ^ 2 =
      (alg.eta ^ 2 / alg.gamma) ^ alg.updateCount k := by
    rw [div_pow, div_pow, div_pow, ← pow_mul, ← pow_mul, ← pow_mul,
      mul_comm 2 (alg.updateCount k), mul_two]
    field_simp [hγ_ne]
    rw [pow_add]
    ring
  calc (alg.gamma ^ alg.updateCount k * alg.upsilon0) *
        ((alg.eta / alg.gamma) ^ alg.updateCount k * alg.rho 0) ^ 2
      = (alg.gamma ^ alg.updateCount k * ((alg.eta / alg.gamma) ^ alg.updateCount k) ^ 2) *
          alg.upsilon0 * (alg.rho 0) ^ 2 := by ring
    _ = (alg.eta ^ 2 / alg.gamma) ^ alg.updateCount k * alg.upsilon0 * (alg.rho 0) ^ 2 := by
      rw [hpow]

/-- Strict positivity `0 < υ_k` of the penalty parameter at every iteration `k`. -/
theorem upsilon_pos (h : alg.IsElasticALM) (k : ℕ) : 0 < alg.upsilon k := by
  rw [h.upsilon_eq_pow_mul k]
  exact mul_pos (pow_pos h.2.2.2.2.2.2.1.1 _) h.1

/-- Strict positivity `0 < ϱ_k` of the safeguard scaling factor at every iteration `k`. -/
theorem rho_pos (h : alg.IsElasticALM) (k : ℕ) : 0 < alg.rho k := by
  rw [h.rho_eq_pow_mul k, h.2.2.2.2.2.2.2.2.2.1, mul_one]
  exact pow_pos (div_pos h.eta_pos h.2.2.2.2.2.2.1.1) _

/-- Monotonicity (non-increasing) of the penalty sequence `alg.upsilon`. -/
theorem upsilon_antitone (h : alg.IsElasticALM) : Antitone alg.upsilon := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have hstep := h.2.2.2.2.2.2.2.2.2.2.2 k
  by_cases hc : k = 0 ∨ alg.residual k ≤ alg.tau * alg.residual (k - 1)
  · rw [ite_eq_left hc] at hstep; exact hstep.1.le
  · rw [ite_eq_right hc] at hstep; rw [hstep.1]
    exact mul_le_of_le_one_left (h.upsilon_pos k).le h.2.2.2.2.2.2.1.2.le

/-- Lower bound `υ₀ γ^k ≤ υ_k` for every iteration `k`. -/
theorem upsilon_ge_pow_mul (h : alg.IsElasticALM) (k : ℕ) :
    alg.upsilon0 * alg.gamma ^ k ≤ alg.upsilon k := by
  rw [h.upsilon_eq_pow_mul k, mul_comm alg.upsilon0]
  refine mul_le_mul_of_nonneg_right ?_ h.1.le
  exact pow_le_pow_of_le_one h.2.2.2.2.2.2.1.1.le h.2.2.2.2.2.2.1.2.le (alg.updateCount_le k)

/-- Norm bound `‖μ̂^k‖ ≤ ϱ_k ext(safeG)` for the safeguarded inequality multipliers. -/
theorem norm_muHat_le (h : alg.IsElasticALM) (k : ℕ) :
    ‖alg.muHat k‖ ≤ alg.rho k * setExtent alg.safeG := by
  have hle := norm_le_abs_mul_setExtent_of_mem_smul h.2.2.1
    (h.2.2.2.2.2.2.2.2.2.2.1 k).1
  rwa [abs_of_pos (h.rho_pos k)] at hle

/-- Norm bound `‖λ̂^k‖ ≤ ϱ_k ext(safeH)` for the safeguarded equality multipliers. -/
theorem norm_lamHat_le (h : alg.IsElasticALM) (k : ℕ) :
    ‖alg.lamHat k‖ ≤ alg.rho k * setExtent alg.safeH := by
  have hle := norm_le_abs_mul_setExtent_of_mem_smul h.2.2.2.2.1
    (h.2.2.2.2.2.2.2.2.2.2.1 k).2
  rwa [abs_of_pos (h.rho_pos k)] at hle

/-- If `1 ≤ k` and no penalty update occurs between `k` and `k + m + 1`, then
`V_{k + m} ≤ τ^m V_k`. -/
theorem residual_add_le_pow_mul_of_eq (h : alg.IsElasticALM) {k₀ : ℕ} (hk₀ : 1 ≤ k₀) :
    ∀ m : ℕ, alg.updateCount (k₀ + m + 1) = alg.updateCount k₀ →
      alg.residual (k₀ + m) ≤ alg.tau ^ m * alg.residual k₀ := by
  intro m hsame
  induction m with
  | zero => simp
  | succ m ih =>
    have hm1 : alg.updateCount (k₀ + m + 1) = alg.updateCount k₀ := by
      have h1 := alg.updateCount_monotone (by omega : k₀ ≤ k₀ + m + 1)
      have h2 := alg.updateCount_monotone (by omega : k₀ + m + 1 ≤ k₀ + (m + 1) + 1)
      omega
    have hstep_eq : alg.updateCount (k₀ + m + 1 + 1) = alg.updateCount (k₀ + m + 1) := by
      rw [show k₀ + m + 1 + 1 = k₀ + (m + 1) + 1 by omega, hsame, hm1]
    have hle_step : alg.residual (k₀ + m + 1) ≤ alg.tau * alg.residual (k₀ + m) := by
      by_cases hc : k₀ + m + 1 = 0 ∨
          alg.residual (k₀ + m + 1) ≤ alg.tau * alg.residual (k₀ + m + 1 - 1)
      · rcases hc with h0 | hle
        · omega
        · simpa [Nat.add_sub_cancel] using hle
      · rw [alg.updateCount_succ_of_gt hc] at hstep_eq
        omega
    calc alg.residual (k₀ + (m + 1))
        = alg.residual (k₀ + m + 1) := by ring_nf
      _ ≤ alg.tau * alg.residual (k₀ + m) := hle_step
      _ ≤ alg.tau * (alg.tau ^ m * alg.residual k₀) :=
          mul_le_mul_of_nonneg_left (ih hm1) h.2.2.2.2.2.1.1.le
      _ = alg.tau ^ (m + 1) * alg.residual k₀ := by rw [pow_succ']; ring

/-- Either `{υ_k}` is bounded away from zero (eventually constant), or `υ_k → 0`. -/
theorem upsilon_bounded_below_or_tendsto_zero (h : alg.IsElasticALM) :
    (∃ c > 0, ∀ k, c ≤ alg.upsilon k) ∨ Tendsto alg.upsilon atTop (𝓝 0) := by
  by_cases hbdd : ∃ M : ℕ, ∀ k, alg.updateCount k ≤ M
  · left
    rcases hbdd with ⟨M, hM⟩
    refine ⟨alg.gamma ^ M * alg.upsilon0, mul_pos (pow_pos h.2.2.2.2.2.2.1.1 _) h.1, fun k ↦ ?_⟩
    rw [h.upsilon_eq_pow_mul k]
    refine mul_le_mul_of_nonneg_right ?_ h.1.le
    exact pow_le_pow_of_le_one h.2.2.2.2.2.2.1.1.le h.2.2.2.2.2.2.1.2.le (hM k)
  · right
    push Not at hbdd
    have hcnt : Tendsto alg.updateCount atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      obtain ⟨N, hN⟩ := hbdd b
      exact ⟨N, fun k hk ↦ hN.le.trans (alg.updateCount_monotone hk)⟩
    have hpow : Tendsto (fun k ↦ alg.gamma ^ alg.updateCount k * alg.upsilon0) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one h.2.2.2.2.2.2.1.1.le
        h.2.2.2.2.2.2.1.2).comp hcnt).mul_const alg.upsilon0
    exact hpow.congr fun k ↦ (h.upsilon_eq_pow_mul k).symm

/-- If `{υ_k}` is bounded away from zero, then penalty updates eventually stop, `{ϱ_k}` stays
bounded, and `V_k → 0`. -/
theorem residual_tendsto_zero_of_bounded_below (h : alg.IsElasticALM)
    (hbdd : ∃ c > 0, ∀ k, c ≤ alg.upsilon k) :
    Tendsto alg.residual atTop (𝓝 0) ∧ ∃ R : ℝ, ∀ k, alg.rho k ≤ R := by
  rcases hbdd with ⟨c, hc, hle⟩
  have hcnt_bdd : ∃ M : ℕ, ∀ k, alg.updateCount k ≤ M := by
    have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one h.2.2.2.2.2.2.1.1.le
      h.2.2.2.2.2.2.1.2
    have hlim' : Tendsto (fun m : ℕ ↦ alg.gamma ^ m * alg.upsilon0) atTop (𝓝 0) := by
      simpa using hlim.mul_const alg.upsilon0
    obtain ⟨M, hM⟩ := eventually_atTop.1 (hlim'.eventually (Iio_mem_nhds hc))
    refine ⟨M, fun k ↦ ?_⟩
    by_contra hgt
    have hlt := hM (alg.updateCount k) (lt_of_not_ge hgt).le
    rw [← h.upsilon_eq_pow_mul k] at hlt
    exact absurd (hle k) (not_le.2 hlt)
  rcases hcnt_bdd with ⟨M, hM⟩
  have hrho_bdd : ∃ R : ℝ, ∀ k, alg.rho k ≤ R := by
    refine ⟨(alg.eta / alg.gamma) ^ M * alg.rho 0, fun k ↦ ?_⟩
    rw [h.rho_eq_pow_mul k]
    refine mul_le_mul_of_nonneg_right ?_ (h.2.2.2.2.2.2.2.2.2.1.symm ▸ zero_le_one)
    have hge1 : 1 ≤ alg.eta / alg.gamma := (one_le_div h.2.2.2.2.2.2.1.1).2
      h.2.2.2.2.2.2.2.1.1.le
    exact pow_le_pow_right₀ hge1 (hM k)
  have hstab : ∃ K0 : ℕ, 1 ≤ K0 ∧ ∀ k ≥ K0, alg.updateCount k = alg.updateCount K0 := by
    let S : Set ℕ := Set.range alg.updateCount
    have hSne : S.Nonempty := ⟨0, 0, rfl⟩
    have hSbdd : BddAbove S := ⟨M, by rintro _ ⟨k, rfl⟩; exact hM k⟩
    let m := sSup S
    have hm : m ∈ S := Nat.sSup_mem hSne hSbdd
    rcases hm with ⟨k0, hk0⟩
    refine ⟨max 1 k0, le_max_left 1 k0, fun k hk ↦ ?_⟩
    have h1 : alg.updateCount k0 ≤ alg.updateCount (max 1 k0) :=
      alg.updateCount_monotone (le_max_right 1 k0)
    have h2 : alg.updateCount (max 1 k0) ≤ alg.updateCount k :=
      alg.updateCount_monotone hk
    have h3 : alg.updateCount k ≤ m := le_csSup hSbdd ⟨k, rfl⟩
    omega
  rcases hstab with ⟨K0, hK0_ge, hstab_eq⟩
  have hdec : ∀ m : ℕ, alg.residual (K0 + m) ≤ alg.tau ^ m * alg.residual K0 :=
    fun m ↦ h.residual_add_le_pow_mul_of_eq hK0_ge m (hstab_eq (K0 + m + 1) (by omega))
  have hres0 : ∀ k, 0 ≤ alg.residual k := fun k ↦ le_max_of_le_right (norm_nonneg _)
  have hlim_pow : Tendsto (fun m : ℕ ↦ alg.tau ^ m * alg.residual K0) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h.2.2.2.2.2.1.1.le
      h.2.2.2.2.2.1.2).mul_const (alg.residual K0)
  have hlim_shift : Tendsto (fun m : ℕ ↦ alg.residual (m + K0)) atTop (𝓝 0) := by
    have h1 := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_pow
      (fun m ↦ hres0 (K0 + m)) hdec
    simpa [Nat.add_comm] using h1
  rw [← tendsto_add_atTop_iff_nat K0]
  exact ⟨hlim_shift, hrho_bdd⟩

/-- When `υ_k → 0`, the penalty-update counter `updateCount` diverges to `+∞`. -/
theorem tendsto_updateCount_of_tendsto_zero (h : alg.IsElasticALM)
    (hu : Tendsto alg.upsilon atTop (𝓝 0)) : Tendsto alg.updateCount atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro M
  have hpos : 0 < alg.gamma ^ M * alg.upsilon0 :=
    mul_pos (pow_pos h.2.2.2.2.2.2.1.1 _) h.1
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hu.eventually (Iio_mem_nhds hpos))
  refine ⟨N, fun k hk ↦ ?_⟩
  by_contra hlt
  have hlt' : alg.updateCount k < M := lt_of_not_ge hlt
  have hle : alg.gamma ^ M * alg.upsilon0 ≤ alg.gamma ^ alg.updateCount k * alg.upsilon0 := by
    refine mul_le_mul_of_nonneg_right ?_ h.1.le
    exact pow_le_pow_of_le_one h.2.2.2.2.2.2.1.1.le h.2.2.2.2.2.2.1.2.le hlt'.le
  rw [← h.upsilon_eq_pow_mul k] at hle
  exact absurd (hN k hk) (not_lt.2 hle)

/-- Standard elastic safeguarding decay `υ_k μ̂^k → 0` when `υ_k → 0`. -/
theorem tendsto_upsilon_smul_muHat_zero (h : alg.IsElasticALM)
    (hu : Tendsto alg.upsilon atTop (𝓝 0)) :
    Tendsto (fun k ↦ alg.upsilon k • alg.muHat k) atTop (𝓝 0) := by
  have hcnt := h.tendsto_updateCount_of_tendsto_zero hu
  have hlim : Tendsto (fun k ↦ alg.eta ^ alg.updateCount k * alg.upsilon0 * alg.rho 0 *
      setExtent alg.safeG) atTop (𝓝 0) := by
    have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one h.eta_pos.le h.eta_lt_one).comp hcnt
    simpa using ((hp.mul_const alg.upsilon0).mul_const (alg.rho 0)).mul_const
      (setExtent alg.safeG)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun k ↦ norm_nonneg _) (fun k ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (h.upsilon_pos k)]
  calc alg.upsilon k * ‖alg.muHat k‖
      ≤ alg.upsilon k * (alg.rho k * setExtent alg.safeG) :=
        mul_le_mul_of_nonneg_left (h.norm_muHat_le k) (h.upsilon_pos k).le
    _ = alg.eta ^ alg.updateCount k * alg.upsilon0 * alg.rho 0 * setExtent alg.safeG := by
        rw [← mul_assoc, h.upsilon_mul_rho_eq k]

/-- Standard elastic safeguarding decay `υ_k λ̂^k → 0` when `υ_k → 0`. -/
theorem tendsto_upsilon_smul_lamHat_zero (h : alg.IsElasticALM)
    (hu : Tendsto alg.upsilon atTop (𝓝 0)) :
    Tendsto (fun k ↦ alg.upsilon k • alg.lamHat k) atTop (𝓝 0) := by
  have hcnt := h.tendsto_updateCount_of_tendsto_zero hu
  have hlim : Tendsto (fun k ↦ alg.eta ^ alg.updateCount k * alg.upsilon0 * alg.rho 0 *
      setExtent alg.safeH) atTop (𝓝 0) := by
    have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one h.eta_pos.le h.eta_lt_one).comp hcnt
    simpa using ((hp.mul_const alg.upsilon0).mul_const (alg.rho 0)).mul_const
      (setExtent alg.safeH)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun k ↦ norm_nonneg _) (fun k ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (h.upsilon_pos k)]
  calc alg.upsilon k * ‖alg.lamHat k‖
      ≤ alg.upsilon k * (alg.rho k * setExtent alg.safeH) :=
        mul_le_mul_of_nonneg_left (h.norm_lamHat_le k) (h.upsilon_pos k).le
    _ = alg.eta ^ alg.updateCount k * alg.upsilon0 * alg.rho 0 * setExtent alg.safeH := by
        rw [← mul_assoc, h.upsilon_mul_rho_eq k]

/-- Enhanced elastic safeguarding decay `υ_k (‖μ̂^k‖² + ‖λ̂^k‖²) → 0` when `υ_k → 0`. -/
theorem tendsto_upsilon_mul_sq_zero (h : alg.IsElasticALM)
    (hu : Tendsto alg.upsilon atTop (𝓝 0)) :
    Tendsto (fun k ↦ alg.upsilon k * (‖alg.muHat k‖ ^ 2 + ‖alg.lamHat k‖ ^ 2))
      atTop (𝓝 0) := by
  have hcnt := h.tendsto_updateCount_of_tendsto_zero hu
  let C : ℝ := (setExtent alg.safeG) ^ 2 + (setExtent alg.safeH) ^ 2
  have hlim : Tendsto (fun k ↦ (alg.eta ^ 2 / alg.gamma) ^ alg.updateCount k *
      alg.upsilon0 * (alg.rho 0) ^ 2 * C) atTop (𝓝 0) := by
    have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one h.eta_sq_div_gamma_nonneg
      h.eta_sq_div_gamma_lt_one).comp hcnt
    simpa using ((hp.mul_const alg.upsilon0).mul_const ((alg.rho 0) ^ 2)).mul_const C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun k ↦ mul_nonneg (h.upsilon_pos k).le (add_nonneg (sq_nonneg _) (sq_nonneg _)))
    (fun k ↦ ?_)
  have hsq : ‖alg.muHat k‖ ^ 2 + ‖alg.lamHat k‖ ^ 2 ≤ (alg.rho k) ^ 2 * C := by
    have hg_nn : 0 ≤ alg.rho k * setExtent alg.safeG :=
      mul_nonneg (h.rho_pos k).le (setExtent_nonneg h.2.1 h.2.2.1)
    have hh_nn : 0 ≤ alg.rho k * setExtent alg.safeH :=
      mul_nonneg (h.rho_pos k).le (setExtent_nonneg h.2.2.2.1 h.2.2.2.2.1)
    have h1 := (sq_le_sq₀ (norm_nonneg _) hg_nn).2 (h.norm_muHat_le k)
    have h2 := (sq_le_sq₀ (norm_nonneg _) hh_nn).2 (h.norm_lamHat_le k)
    calc ‖alg.muHat k‖ ^ 2 + ‖alg.lamHat k‖ ^ 2
        ≤ (alg.rho k * setExtent alg.safeG) ^ 2 + (alg.rho k * setExtent alg.safeH) ^ 2 :=
          add_le_add h1 h2
      _ = (alg.rho k) ^ 2 * C := by simp only [C]; ring
  calc alg.upsilon k * (‖alg.muHat k‖ ^ 2 + ‖alg.lamHat k‖ ^ 2)
      ≤ alg.upsilon k * ((alg.rho k) ^ 2 * C) :=
        mul_le_mul_of_nonneg_left hsq (h.upsilon_pos k).le
    _ = (alg.eta ^ 2 / alg.gamma) ^ alg.updateCount k * alg.upsilon0 * (alg.rho 0) ^ 2 * C := by
        rw [← mul_assoc, h.upsilon_mul_rho_sq_eq k]

end IsElasticALM

end Dynamics

end ElasticALM

/-! ### 6. Bridges to `Optimization.NonlinearProgram` -/

namespace NLP
section Bridges
variable {n m l : ℕ}

private lemma coord_inner_eq_zero_of_nonneg_of_nonpos {m : ℕ}
    {μ v : EuclideanSpace ℝ (Fin m)} (hμ : ∀ i, 0 ≤ μ i) (hv : ∀ i, v i ≤ 0)
    (hcomp : ⟪μ, v⟫_ℝ = 0) (j : Fin m) : μ j * v j = 0 := by
  have hle : ∀ i : Fin m, 0 ≤ -(μ i * v i) := fun i ↦
    neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos (hμ i) (hv i))
  have hsum0 : ∑ i : Fin m, -(μ i * v i) = 0 := by
    rw [Finset.sum_neg_distrib, neg_eq_zero]
    simpa [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm] using hcomp
  have hj := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hle i).1 hsum0 j (Finset.mem_univ j)
  linarith

private lemma adjoint_apply_eq_sum_gradient {n d : ℕ}
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    {x : EuclideanSpace ℝ (Fin n)} (hψ : DifferentiableAt ℝ ψ x)
    (v : EuclideanSpace ℝ (Fin d)) :
    (fderiv ℝ ψ x).adjoint v =
      ∑ i : Fin d, v i • gradient (fun y ↦ ψ y i) x := by
  apply ext_inner_right ℝ; intro w
  rw [ContinuousLinearMap.adjoint_inner_left, sum_inner]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : HasGradientAt (fun y ↦ ψ y i) (gradient (fun y ↦ ψ y i) x) x :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hψ).hasGradientAt
  have hfd := (hasGradientAt_iff_hasFDerivAt.1 hi).fderiv
  have happly : fderiv ℝ (fun y ↦ ψ y i) x w = (fderiv ℝ ψ x w) i := by
    have hcomp : fderiv ℝ (⇑(EuclideanSpace.proj (𝕜 := ℝ) i) ∘ ψ) x =
        (EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ ψ x) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hψ.hasFDerivAt).fderiv
    exact congr_arg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ L w) hcomp
  rw [← happly, hfd, InnerProductSpace.toDual_apply_apply]
  change ⟪gradient (fun y ↦ ψ y i) x, w⟫_ℝ * v i = ⟪v i • gradient (fun y ↦ ψ y i) x, w⟫_ℝ
  rw [real_inner_smul_left, mul_comm]

/-- Primal feasibility of `P : NLP n m l` coincides with `P.toNonlinearProgram.IsFeasible`. -/
theorem isFeasible_iff_toNonlinearProgram (P : NLP n m l) (x : EuclideanSpace ℝ (Fin n)) :
    P.IsFeasible x ↔ P.toNonlinearProgram.IsFeasible x := by
  rw [NLP.isFeasible_iff, Optimization.NonlinearProgram.isFeasible_iff]
  constructor
  · rintro ⟨hg, hh⟩
    exact ⟨fun i ↦ by simp [hh], fun j ↦ neg_nonneg.2 (hg j)⟩
  · rintro ⟨hh, hg⟩
    refine ⟨fun j ↦ neg_nonneg.1 (hg j), ?_⟩
    ext i; exact hh i

/-- Lagrangian sign correspondence between `NLP` and `Optimization.NonlinearProgram`. -/
theorem lagrangian_eq_toNonlinearProgram (P : NLP n m l) (x : EuclideanSpace ℝ (Fin n))
    (μ : EuclideanSpace ℝ (Fin m)) (lam : EuclideanSpace ℝ (Fin l)) :
    P.lagrangian x μ lam = P.toNonlinearProgram.lagrangian x (-lam) μ := by
  simp only [NLP.lagrangian_apply, Optimization.NonlinearProgram.lagrangian_apply,
    NLP.toNonlinearProgram_obj, NLP.toNonlinearProgram_eqCon, NLP.toNonlinearProgram_ineqCon,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  have h1 : (∑ i : Fin m, P.g x i * μ i) = ∑ i : Fin m, μ i * P.g x i :=
    Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have h2 : (∑ i : Fin m, μ i * -P.g x i) = -(∑ i : Fin m, μ i * P.g x i) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ mul_neg _ _
  have h3 : (∑ i : Fin l, P.h x i * lam i) = ∑ i : Fin l, lam i * P.h x i :=
    Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have h4 : (∑ i : Fin l, (-WithLp.ofLp lam) i * P.h x i) = -(∑ i : Fin l, lam i * P.h x i) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [neg_mul]
  rw [h1, h2, h3, h4]; ring

/-- Under differentiability at `x`, `P.IsStationary x` holds iff `(x, -λ, μ)` is a KKT point of
`P.toNonlinearProgram`. -/
theorem isStationary_iff_exists_isKKTPoint (P : NLP n m l) {x : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ P.f x) (hg : DifferentiableAt ℝ P.g x)
    (hh : DifferentiableAt ℝ P.h x) :
    P.IsStationary x ↔ ∃ (μ : Fin m → ℝ) (lam : Fin l → ℝ),
      P.toNonlinearProgram.IsKKTPoint x lam μ := by
  have heq : ∀ i : Fin l, DifferentiableAt ℝ (P.toNonlinearProgram.eqCon i) x := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hh
  have hineq : ∀ j : Fin m, DifferentiableAt ℝ (P.toNonlinearProgram.ineqCon j) x := fun j ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp x hg).neg
  rw [NLP.isStationary_iff]
  constructor
  · rintro ⟨hx, μ, lam, hgrad, hμ, hcomp⟩
    refine ⟨μ, -lam, (P.isFeasible_iff_toNonlinearProgram x).1 hx, hμ, fun j ↦ ?_, ?_⟩
    · have hterm := coord_inner_eq_zero_of_nonneg_of_nonpos hμ hx.1 hcomp j
      simpa [NLP.toNonlinearProgram_ineqCon, mul_neg, neg_eq_zero] using hterm
    · have hstat' : fderiv ℝ (fun y ↦ P.toNonlinearProgram.lagrangian y (-lam) μ) x = 0 := by
        have hlag : (fun y ↦ P.toNonlinearProgram.lagrangian y (-lam) μ) =
            fun y ↦ P.lagrangian y μ lam := by
          funext y
          simpa [neg_neg] using (P.lagrangian_eq_toNonlinearProgram y μ lam).symm
        rw [hlag, (P.hasGradientAt_lagrangian μ lam hf hg hh).hasFDerivAt.fderiv,
          ← P.gradient_lagrangian μ lam hf hg hh, hgrad, map_zero]
      rw [Optimization.NonlinearProgram.fderiv_lagrangian _ _ μ hf heq hineq] at hstat'
      exact hstat'
  · rintro ⟨μ, lam, hx, hμ, hcomp, hstat⟩
    let μ' : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 μ
    let lam' : EuclideanSpace ℝ (Fin l) := WithLp.toLp 2 (-lam)
    refine ⟨(P.isFeasible_iff_toNonlinearProgram x).2 hx, μ', lam', ?_, hμ, ?_⟩
    · have hlag : (fun y ↦ P.lagrangian y μ' lam') =
          fun y ↦ P.toNonlinearProgram.lagrangian y lam μ := by
        funext y
        simpa [μ', lam', neg_neg] using P.lagrangian_eq_toNonlinearProgram y μ' lam'
      rw [gradient, hlag,
        Optimization.NonlinearProgram.fderiv_lagrangian _ lam μ hf heq hineq, hstat, map_zero]
    · simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hj : μ j * -P.g x j = 0 := hcomp j
      change P.g x j * μ j = 0
      linarith

/-- Equivalence between dual MFCQ (`NLP.HasMFCQ`) and primal Mangasarian–Fromovitz conditions
at a differentiable feasible point `x`. -/
theorem hasMFCQ_iff_primal (P : NLP n m l) {x : EuclideanSpace ℝ (Fin n)}
    (hx : P.IsFeasible x) (hg : DifferentiableAt ℝ P.g x) (hh : DifferentiableAt ℝ P.h x) :
    P.HasMFCQ x ↔ LinearIndependent ℝ (fun j : Fin l ↦ gradient (fun y ↦ P.h y j) x) ∧
      ∃ d : EuclideanSpace ℝ (Fin n),
        (∀ j : Fin l, ⟪gradient (fun y ↦ P.h y j) x, d⟫_ℝ = 0) ∧
        (∀ i : Fin m, P.g x i = 0 → ⟪gradient (fun y ↦ P.g y i) x, d⟫_ℝ < 0) := by
  classical
  let grG : Fin m → EuclideanSpace ℝ (Fin n) := fun i ↦ gradient (fun y ↦ P.g y i) x
  let grH : Fin l → EuclideanSpace ℝ (Fin n) := fun j ↦ gradient (fun y ↦ P.h y j) x
  have hadjG : ∀ μ : EuclideanSpace ℝ (Fin m),
      (fderiv ℝ P.g x).adjoint μ = ∑ i : Fin m, μ i • grG i :=
    adjoint_apply_eq_sum_gradient P.g hg
  have hadjH : ∀ lam : EuclideanSpace ℝ (Fin l),
      (fderiv ℝ P.h x).adjoint lam = ∑ j : Fin l, lam j • grH j :=
    adjoint_apply_eq_sum_gradient P.h hh
  constructor
  · intro hmfcq
    refine ⟨Fintype.linearIndependent_iff.2 fun c hc ↦ ?_, ?_⟩
    · have h0 := hmfcq 0 (WithLp.toLp 2 c) (by
        rw [hadjG, hadjH]
        simpa [grH] using hc) (fun _ ↦ le_rfl) (by simp)
      exact fun j ↦ congr_fun (congr_arg WithLp.ofLp h0.2) j
    · by_contra hnod
      push Not at hnod
      let A := {i : Fin m // P.g x i = 0}
      let E := EuclideanSpace ℝ (Fin n)
      let Φ : (Fin l ⊕ Fin l) ⊕ A → StrongDual ℝ (E × ℝ) := Sum.elim
        (Sum.elim
          (fun j ↦ (InnerProductSpace.toDual ℝ E (grH j)).comp (ContinuousLinearMap.fst ℝ E ℝ))
          (fun j ↦ (InnerProductSpace.toDual ℝ E (-grH j)).comp (ContinuousLinearMap.fst ℝ E ℝ)))
        (fun i ↦ (InnerProductSpace.toDual ℝ E (-grG i.1)).comp (ContinuousLinearMap.fst ℝ E ℝ) -
          ContinuousLinearMap.snd ℝ E ℝ)
      let target : StrongDual ℝ (E × ℝ) := -(ContinuousLinearMap.snd ℝ E ℝ)
      have hfar : ∀ p : E × ℝ, (∀ k, 0 ≤ Φ k p) → 0 ≤ target p := by
        intro p hp
        by_contra ht
        have ht_pos : 0 < p.2 := by
          have : target p < 0 := lt_of_not_ge ht
          simpa [target] using this
        have hH : ∀ j : Fin l, ⟪grH j, p.1⟫_ℝ = 0 := fun j ↦ by
          have h1 : 0 ≤ ⟪grH j, p.1⟫_ℝ := by
            simpa [Φ, InnerProductSpace.toDual_apply_apply] using hp (Sum.inl (Sum.inl j))
          have h2 : 0 ≤ ⟪-grH j, p.1⟫_ℝ := by
            simpa [Φ, InnerProductSpace.toDual_apply_apply] using hp (Sum.inl (Sum.inr j))
          rw [inner_neg_left] at h2
          linarith
        obtain ⟨i, hi_eq, hi_ge⟩ := hnod p.1 hH
        have h3 : 0 ≤ ⟪-grG i, p.1⟫_ℝ - p.2 := by
          simpa [Φ, InnerProductSpace.toDual_apply_apply] using hp (Sum.inr ⟨i, hi_eq⟩)
        rw [inner_neg_left] at h3
        linarith
      obtain ⟨c, hc_nn, hcsum⟩ :=
        Optimization.exists_nonneg_sum_smul_eq_of_forall_nonneg Φ target hfar
      let μ : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun i ↦
        if hi : P.g x i = 0 then c (Sum.inr ⟨i, hi⟩) else 0
      let lam : EuclideanSpace ℝ (Fin l) := WithLp.toLp 2 fun j ↦
        c (Sum.inl (Sum.inr j)) - c (Sum.inl (Sum.inl j))
      have hcomp_prod : (fderiv ℝ P.g x).adjoint μ + (fderiv ℝ P.h x).adjoint lam = 0 := by
        rw [hadjG, hadjH]
        apply ext_inner_right ℝ; intro w
        rw [inner_zero_left]
        have hev := congr_arg (fun L : StrongDual ℝ (E × ℝ) ↦ L (w, 0)) hcsum
        dsimp only [Φ, target] at hev
        simp only [map_neg, ContinuousLinearMap.neg_comp, Fintype.sum_sum_type, Sum.elim_inl,
          Sum.elim_inr, smul_neg, Finset.sum_neg_distrib, add_apply, sum_apply, smul_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
          InnerProductSpace.toDual_apply_apply, smul_eq_mul, neg_apply, sub_apply,
          ContinuousLinearMap.coe_snd', sub_zero, mul_neg] at hev
        rw [inner_add_left, sum_inner, sum_inner]
        have hμsum : (∑ i : Fin m, ⟪μ i • grG i, w⟫_ℝ) =
            ∑ i : A, c (Sum.inr i) * ⟪grG i.1, w⟫_ℝ := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m ↦ P.g x i = 0)]
          have hinact : ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ ¬ P.g x i = 0),
              ⟪μ i • grG i, w⟫_ℝ = 0 := Finset.sum_eq_zero fun i hi ↦ by
            simp [μ, (Finset.mem_filter.1 hi).2]
          rw [hinact, add_zero]
          refine Finset.sum_bij (fun i hi ↦ (⟨i, (Finset.mem_filter.1 hi).2⟩ : A))
            (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congr_arg Subtype.val h)
            (fun i _ ↦ ⟨i.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, i.2⟩, rfl⟩)
            (fun i hi ↦ by simp [μ, (Finset.mem_filter.1 hi).2, real_inner_smul_left])
        have hlamsum : (∑ j : Fin l, ⟪lam j • grH j, w⟫_ℝ) =
            (∑ j : Fin l, c (Sum.inl (Sum.inr j)) * ⟪grH j, w⟫_ℝ) -
            (∑ j : Fin l, c (Sum.inl (Sum.inl j)) * ⟪grH j, w⟫_ℝ) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [lam, real_inner_smul_left]
          ring
        rw [hμsum, hlamsum]
        linarith
      have hμ_nn : ∀ i, 0 ≤ μ i := fun i ↦ by
        dsimp [μ]; split_ifs with hi
        · exact hc_nn _
        · exact le_rfl
      have hμ_comp : ⟪μ, P.g x⟫_ℝ = 0 := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        dsimp [μ]; split_ifs with hi <;> simp [hi]
      have h0 := hmfcq μ lam hcomp_prod hμ_nn hμ_comp
      have hev2 := congr_arg (fun L : StrongDual ℝ (E × ℝ) ↦ L (0, 1)) hcsum
      dsimp only [Φ, target] at hev2
      simp only [map_neg, ContinuousLinearMap.neg_comp, Fintype.sum_sum_type, Sum.elim_inl,
        Sum.elim_inr, smul_neg, Finset.sum_neg_distrib, add_apply, sum_apply, smul_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
        InnerProductSpace.toDual_apply_apply, inner_zero_right, smul_eq_mul, mul_zero,
        Finset.sum_const_zero, neg_apply, neg_zero, add_zero, sub_apply,
        ContinuousLinearMap.coe_snd', zero_sub, mul_neg, mul_one, zero_add, neg_inj] at hev2
      have hμ0 : ∀ i : A, c (Sum.inr i) = 0 := fun i ↦ by
        have := congr_fun (congr_arg WithLp.ofLp h0.1) i.1
        simpa [μ, i.2] using this
      simp [hμ0] at hev2
  · rintro ⟨hindep, d, hdH, hdG⟩ μ lam hsum hμ_nn hμ_comp
    have hsum' : (∑ i : Fin m, μ i • grG i) + (∑ j : Fin l, lam j • grH j) = 0 := by
      rwa [hadjG, hadjH] at hsum
    have hdot := congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ ⟪v, d⟫_ℝ) hsum'
    rw [inner_zero_left, inner_add_left, sum_inner, sum_inner] at hdot
    have hH0 : ∑ j : Fin l, ⟪lam j • grH j, d⟫_ℝ = 0 := Finset.sum_eq_zero fun j _ ↦ by
      rw [real_inner_smul_left, hdH j, mul_zero]
    rw [hH0, add_zero] at hdot
    have hnonpos : ∀ i : Fin m, μ i * ⟪grG i, d⟫_ℝ ≤ 0 := fun i ↦ by
      by_cases hi : P.g x i = 0
      · exact mul_nonpos_of_nonneg_of_nonpos (hμ_nn i) (hdG i hi).le
      · have hterm := coord_inner_eq_zero_of_nonneg_of_nonpos hμ_nn hx.1 hμ_comp i
        have hμi : μ i = 0 := (mul_eq_zero.1 hterm).resolve_right hi
        simp [hμi]
    have hμ0 : μ = 0 := by
      ext i
      have hterm0 : -(μ i * ⟪grG i, d⟫_ℝ) = 0 := by
        have hsum_neg : ∑ k : Fin m, -(μ k * ⟪grG k, d⟫_ℝ) = 0 := by
          rw [Finset.sum_neg_distrib, neg_eq_zero]
          simpa [real_inner_smul_left] using hdot
        exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ neg_nonneg.2 (hnonpos k)).1
          hsum_neg i (Finset.mem_univ i)
      by_cases hi : P.g x i = 0
      · exact (mul_eq_zero.1 (neg_eq_zero.1 hterm0)).resolve_right (hdG i hi).ne
      · have hterm := coord_inner_eq_zero_of_nonneg_of_nonpos hμ_nn hx.1 hμ_comp i
        exact (mul_eq_zero.1 hterm).resolve_right hi
    rw [hμ0] at hsum'
    simp only [PiLp.zero_apply, zero_smul, Finset.sum_const_zero, zero_add] at hsum'
    have hlam0 : lam = 0 := by
      ext j
      exact Fintype.linearIndependent_iff.1 hindep lam hsum' j
    exact ⟨hμ0, hlam0⟩

end Bridges
end NLP

end Papers.arxiv_2607_02697

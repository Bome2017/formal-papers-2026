module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Yongxin Lan, "Improved Bounds
   for Unavoidable Claws in Tournaments", arXiv:2608.06073, https://arxiv.org/abs/2608.06073.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_06073.WeightedTemplate
public import Papers.arxiv_2608_06073.UpperBound
public import Papers.arxiv_2608_06073.Unavoidability
public import PaperLib.Order.Filter.LiminfLimsup
import Papers.arxiv_2608_06073.MaxRootClaw
import Papers.arxiv_2608_06073.ShallowClaw
import Papers.arxiv_2608_06073.PartitionDominance
import Papers.arxiv_2608_06073.ClawDominance
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Two Bottleneck Parameters and Asymptotic Bounds (`arXiv:2608.06073`)

Formalizes Section 5 (, lines 303–369) of Jiangdong Ai and Yongxin Lan,
*Improved Bounds for Unavoidable Claws in Tournaments*
(`final3__2_.tex`, `arXiv:2608.06073`): the shallow-claw
parameter $\tau(T)$ (`minLengthThreeBranches`), $\theta$ (`thetaParam`), $\sigma$ (`sigmaParam`),
, , , , and
the conditional limit $\sigma = \theta \implies \lim_{n \to \infty} u(n)/n = (1 - \theta)/2$.

## Main declarations

- **Parameter $\tau(T)$ and $\theta$**: `minLengthThreeBranches`,
  `exists_shallow_claw_eq_minLengthThreeBranches`, `minLengthThreeBranches_le_of_copy`,
  `three_mul_minLengthThreeBranches_le`, `minLengthThreeBranches_eq_of_iso`,
  `maxMinLengthThreeBranches`, `minLengthThreeBranches_le_maxMinLengthThreeBranches`,
  `exists_isTournament_minLengthThreeBranches_eq_max`, `three_mul_maxMinLengthThreeBranches_le`,
  `maxMinLengthThreeBranches_le_div_five`, `thetaParam`, `thetaParam_nonneg`,
  `thetaParam_le_one_third`, `thetaParam_le_one_fifth`.
- **Bottleneck propositions**: `one_div_two_sub_thetaParam_div_two_le_liminf`,
  `one_div_two_sub_thetaParam_div_two_le_clawConstant`,
  `clawConstant_le_of_weightedHallCertificate`, `sigmaParam`, `one_div_twentyone_le_sigmaParam`,
  `sigmaParam_le_one`, `clawConstant_le_one_div_two_sub_sigmaParam_div_two`,
  `le_minLengthThreeBranches_blowup_of_weightedHallCertificate`, `sigmaParam_le_thetaParam`.
- **Combined bounds and conditional limit**: `bottleneck_interval`,
  `clawConstant_bottleneck_chain`, `clawConstant_interval`,
  `tendsto_clawThreshold_div_of_sigmaParam_eq_thetaParam`.

## Source correspondence

- `final3__2_.tex` (, lines 303–369):
  - Lines 305–308: `minLengthThreeBranches`, `maxMinLengthThreeBranches`, `thetaParam`.
  -  (lines 310–327): `one_div_two_sub_thetaParam_div_two_le_liminf`,
    `one_div_two_sub_thetaParam_div_two_le_clawConstant`.
  -  (lines 329–343): `clawConstant_le_of_weightedHallCertificate`.
  -  (lines 345–357): `sigmaParam`,
    `le_minLengthThreeBranches_blowup_of_weightedHallCertificate`, `sigmaParam_le_thetaParam`.
  -  (lines 359–367): `bottleneck_interval`,
    `clawConstant_bottleneck_chain`, `clawConstant_interval`,
    `tendsto_clawThreshold_div_of_sigmaParam_eq_thetaParam`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_06073

open Finset

/-! ### 1. Shallow-Claw Parameter `τ(T)` and Extremal Limit `θ` -/

section ThetaParam

private lemma containsCopy_clawDigraph_iff_of_parts_eq {m₁ m₂ : ℕ} {μ₁ : Nat.Partition m₁}
    {μ₂ : Nat.Partition m₂} (hparts : μ₁.parts = μ₂.parts) {V : Type*} {T : Digraph V} :
    (clawDigraph μ₁).ContainsCopy T ↔ (clawDigraph μ₂).ContainsCopy T := by
  rw [clawDigraph_def, hparts, ← clawDigraph_def]

private lemma three_mul_count_three_le_sum (s : Multiset ℕ) : 3 * s.count 3 ≤ s.sum := by
  obtain ⟨r, hr⟩ := Multiset.le_iff_exists_add.mp
    (Multiset.le_count_iff_replicate_le.mp (le_refl (s.count 3)))
  have hs := congrArg Multiset.sum hr
  simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at hs
  omega

private lemma sum_le_two_mul_card_add_count_three (s : Multiset ℕ) (hs : ∀ a ∈ s, a ≤ 3) :
    s.sum ≤ 2 * s.card + s.count 3 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have ha := hs a (Multiset.mem_cons_self a t)
    have ih' := ih fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx)
    by_cases ha3 : a = 3
    · subst ha3
      simp only [Multiset.sum_cons, Multiset.card_cons, Multiset.count_cons_self]
      omega
    · simp only [Multiset.sum_cons, Multiset.card_cons, Multiset.count_cons_of_ne (Ne.symm ha3)]
      omega

private lemma card_parts_le_sum {n : ℕ} (μ : Nat.Partition n) : μ.parts.card ≤ n := by
  calc μ.parts.card = μ.parts.card • 1 := by rw [smul_eq_mul, mul_one]
    _ ≤ μ.parts.sum := Multiset.card_nsmul_le_sum fun x hx ↦ μ.parts_pos hx
    _ = n := μ.parts_sum

/-- Minimum number `τ(T)` of length-`3` branches in a spanning claw of `T` whose branch lengths
belong to `{1, 2, 3}`. -/
noncomputable def minLengthThreeBranches {V : Type*} [Fintype V] (T : Digraph V) : ℕ :=
  sInf {t : ℕ | ∃ μ : Nat.Partition (Fintype.card V - 1),
    (∀ a ∈ μ.parts, a ≤ 3) ∧ μ.parts.count 3 = t ∧ (clawDigraph μ).ContainsCopy T}

/-- Definitional unfolding of `minLengthThreeBranches`. -/
lemma minLengthThreeBranches_def {V : Type*} [Fintype V] (T : Digraph V) :
    minLengthThreeBranches T =
      sInf {t : ℕ | ∃ μ : Nat.Partition (Fintype.card V - 1),
        (∀ a ∈ μ.parts, a ≤ 3) ∧ μ.parts.count 3 = t ∧ (clawDigraph μ).ContainsCopy T} := by
  rfl

/-- Every tournament `T` on at least `2` vertices contains a spanning shallow claw achieving
`minLengthThreeBranches T` branches of length `3`. -/
theorem exists_shallow_claw_eq_minLengthThreeBranches {V : Type*} [Fintype V] {T : Digraph V}
    (hT : T.IsTournament) (hcard : 2 ≤ Fintype.card V) :
    ∃ μ : Nat.Partition (Fintype.card V - 1),
      (∀ a ∈ μ.parts, a ≤ 3) ∧
      μ.parts.count 3 = minLengthThreeBranches T ∧
      (clawDigraph μ).ContainsCopy T := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v, hv⟩ := exists_maxOutDegree T
  obtain ⟨μ₀, g₀, -, hle3₀, -, -⟩ :=
    exists_spanning_shallow_claw_at_maxOutDegree hT (N := Fintype.card V - 1) (by omega) hv
  have hne : {t : ℕ | ∃ μ : Nat.Partition (Fintype.card V - 1),
      (∀ a ∈ μ.parts, a ≤ 3) ∧ μ.parts.count 3 = t ∧ (clawDigraph μ).ContainsCopy T}.Nonempty :=
    ⟨μ₀.parts.count 3, μ₀, hle3₀, rfl, (Digraph.containsCopy_iff).mpr ⟨g₀⟩⟩
  rw [minLengthThreeBranches_def]
  exact Nat.sInf_mem hne

/-- Upper bound on `minLengthThreeBranches T` from any shallow spanning claw copy in `T`. -/
theorem minLengthThreeBranches_le_of_copy {V : Type*} [Fintype V] {T : Digraph V}
    {μ : Nat.Partition (Fintype.card V - 1)} (hle3 : ∀ a ∈ μ.parts, a ≤ 3)
    (hcopy : (clawDigraph μ).ContainsCopy T) :
    minLengthThreeBranches T ≤ μ.parts.count 3 := by
  rw [minLengthThreeBranches_def]
  exact Nat.sInf_le ⟨μ, hle3, rfl, hcopy⟩

/-- In a tournament `T` on at least `2` vertices, `3 * τ(T) ≤ |V| - 1`. -/
theorem three_mul_minLengthThreeBranches_le {V : Type*} [Fintype V] {T : Digraph V}
    (hT : T.IsTournament) (hcard : 2 ≤ Fintype.card V) :
    3 * minLengthThreeBranches T ≤ Fintype.card V - 1 := by
  obtain ⟨μ, -, hcnt, -⟩ := exists_shallow_claw_eq_minLengthThreeBranches hT hcard
  rw [← hcnt]
  exact (three_mul_count_three_le_sum μ.parts).trans_eq μ.parts_sum

/-- Digraph isomorphisms preserve `minLengthThreeBranches`. -/
theorem minLengthThreeBranches_eq_of_iso {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {T₁ : Digraph V₁} {T₂ : Digraph V₂} (φ : T₁.Iso T₂) :
    minLengthThreeBranches T₁ = minLengthThreeBranches T₂ := by
  have hcard : Fintype.card V₁ - 1 = Fintype.card V₂ - 1 :=
    congrArg (· - 1) (Fintype.card_congr φ.toEquiv)
  rw [minLengthThreeBranches_def, minLengthThreeBranches_def]
  congr 1; ext t; constructor
  · rintro ⟨μ₁, hle3, hcnt, hcopy⟩
    let μ₂ : Nat.Partition (Fintype.card V₂ - 1) := Equiv.cast (congrArg Nat.Partition hcard) μ₁
    have hparts : μ₂.parts = μ₁.parts := TauCeti.parts_equivCast hcard μ₁
    refine ⟨μ₂, by simpa [hparts] using hle3, by simpa [hparts] using hcnt, ?_⟩
    rw [containsCopy_clawDigraph_iff_of_parts_eq hparts]
    exact φ.containsCopy_iff_right.mp hcopy
  · rintro ⟨μ₂, hle3, hcnt, hcopy⟩
    let μ₁ : Nat.Partition (Fintype.card V₁ - 1) :=
      Equiv.cast (congrArg Nat.Partition hcard.symm) μ₂
    have hparts : μ₁.parts = μ₂.parts := TauCeti.parts_equivCast hcard.symm μ₂
    refine ⟨μ₁, by simpa [hparts] using hle3, by simpa [hparts] using hcnt, ?_⟩
    rw [containsCopy_clawDigraph_iff_of_parts_eq hparts]
    exact φ.containsCopy_iff_right.mpr hcopy

/-- Maximum value `max_{|T| = N + 1} τ(T)` over all tournaments on `Fin (N + 1)`. -/
noncomputable def maxMinLengthThreeBranches (N : ℕ) : ℕ :=
  sSup {t : ℕ | ∃ T : Digraph (Fin (N + 1)), T.IsTournament ∧ minLengthThreeBranches T = t}

/-- Definitional unfolding of `maxMinLengthThreeBranches`. -/
lemma maxMinLengthThreeBranches_def (N : ℕ) :
    maxMinLengthThreeBranches N =
      sSup {t : ℕ | ∃ T : Digraph (Fin (N + 1)), T.IsTournament ∧ minLengthThreeBranches T = t} :=
  by rfl

private lemma bddAbove_minLengthThreeBranches (N : ℕ) : BddAbove
    {t : ℕ | ∃ T : Digraph (Fin (N + 1)), T.IsTournament ∧ minLengthThreeBranches T = t} := by
  refine ⟨N, ?_⟩
  rintro t ⟨T, hT, rfl⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · let μ : Nat.Partition (Fintype.card (Fin 1) - 1) := ⟨0, fun ha ↦ by simp at ha, by simp⟩
    have hparts : μ.parts = (([] : List ℕ) : Multiset ℕ) := rfl
    have hcopy : (clawDigraph μ).ContainsCopy T :=
      ⟨clawDigraphCopyOfPerm hparts (clawOfListCopyOfBranches (0 : Fin 1)
        (fun i _ ↦ Fin.elim0 i) (fun i _ ↦ Fin.elim0 i) (fun p _ _ ↦ Fin.elim0 p.1)
        (fun i _ ↦ Fin.elim0 i) (fun i _ _ ↦ Fin.elim0 i))⟩
    have hle := minLengthThreeBranches_le_of_copy (μ := μ)
      (fun a ha ↦ by simp [hparts] at ha) hcopy
    simpa [hparts] using hle
  · have h3 := three_mul_minLengthThreeBranches_le hT (by rw [Fintype.card_fin]; omega)
    rw [Fintype.card_fin] at h3; omega

/-- Every `(N + 1)`-vertex tournament `T` (`1 ≤ N`) satisfies
`minLengthThreeBranches T ≤ maxMinLengthThreeBranches N`. -/
theorem minLengthThreeBranches_le_maxMinLengthThreeBranches {V : Type*} [Fintype V]
    {T : Digraph V} (hT : T.IsTournament) {N : ℕ} (hN : 1 ≤ N) (hcard : Fintype.card V = N + 1) :
    minLengthThreeBranches T ≤ maxMinLengthThreeBranches N := by
  let e : V ≃ Fin (N + 1) := Fintype.equivFinOfCardEq hcard
  let T' : Digraph (Fin (N + 1)) := ⟨fun i j ↦ T.Adj (e.symm i) (e.symm j)⟩
  let φ : T.Iso T' := ⟨e, by intro a b; simp [T']⟩
  have hmem : minLengthThreeBranches T' ∈
      {t : ℕ | ∃ T₀ : Digraph (Fin (N + 1)), T₀.IsTournament ∧ minLengthThreeBranches T₀ = t} :=
    ⟨T', φ.isTournament_iff.mp hT, rfl⟩
  have hbdd : BddAbove {t : ℕ | ∃ T₀ : Digraph (Fin (N + 1)),
      T₀.IsTournament ∧ minLengthThreeBranches T₀ = t} := by
    refine ⟨N, ?_⟩
    rintro t ⟨T₀, hT₀, rfl⟩
    have h3 := three_mul_minLengthThreeBranches_le hT₀ (by rw [Fintype.card_fin]; omega)
    rw [Fintype.card_fin] at h3
    omega
  rw [minLengthThreeBranches_eq_of_iso φ, maxMinLengthThreeBranches_def]
  exact le_csSup hbdd hmem

/-- There exists an extremal `(N + 1)`-vertex tournament attaining
`maxMinLengthThreeBranches N`. -/
theorem exists_isTournament_minLengthThreeBranches_eq_max (N : ℕ) :
    ∃ T : Digraph (Fin (N + 1)), T.IsTournament ∧
      minLengthThreeBranches T = maxMinLengthThreeBranches N := by
  let T₀ : Digraph (Fin (N + 1)) := Digraph.ofLinearOrder inferInstance
  have hne : {t : ℕ | ∃ T : Digraph (Fin (N + 1)),
      T.IsTournament ∧ minLengthThreeBranches T = t}.Nonempty :=
    ⟨minLengthThreeBranches T₀, T₀, Digraph.isTournament_ofLinearOrder _, rfl⟩
  rw [maxMinLengthThreeBranches_def]
  exact Nat.sSup_mem hne (bddAbove_minLengthThreeBranches N)

/-- For `1 ≤ N`, `3 * maxMinLengthThreeBranches N ≤ N`. -/
theorem three_mul_maxMinLengthThreeBranches_le {N : ℕ} (hN : 1 ≤ N) :
    3 * maxMinLengthThreeBranches N ≤ N := by
  obtain ⟨T, hT, heq⟩ := exists_isTournament_minLengthThreeBranches_eq_max N
  have hle := three_mul_minLengthThreeBranches_le hT (by rw [Fintype.card_fin]; omega)
  rw [Fintype.card_fin, heq] at hle; omega

/-- By , `maxMinLengthThreeBranches N ≤ N / 5` for every `1 ≤ N`. -/
theorem maxMinLengthThreeBranches_le_div_five {N : ℕ} (hN : 1 ≤ N) :
    maxMinLengthThreeBranches N ≤ N / 5 := by
  obtain ⟨T, hT, heq⟩ := exists_isTournament_minLengthThreeBranches_eq_max N
  obtain ⟨μ, hle3, hcnt, -, hcopy⟩ := exists_spanning_shallow_claw_two_fifths_fin hN hT
  let μ' : Nat.Partition (Fintype.card (Fin (N + 1)) - 1) :=
    Equiv.cast (congrArg Nat.Partition (by rw [Fintype.card_fin]; omega)) μ
  have hparts : μ'.parts = μ.parts :=
    TauCeti.parts_equivCast (by rw [Fintype.card_fin]; omega) μ
  have hle := minLengthThreeBranches_le_of_copy (by simpa [hparts] using hle3)
    ((containsCopy_clawDigraph_iff_of_parts_eq hparts).mpr hcopy)
  rw [heq, hparts] at hle
  exact hle.trans hcnt

/-- The asymptotic extremal shallow-claw bottleneck parameter
`θ = limsup_{N → ∞} (1 / N) * max_{|T| = N + 1} τ(T)`. -/
noncomputable def thetaParam : ℝ :=
  Filter.limsup (fun N : ℕ ↦ (maxMinLengthThreeBranches N : ℝ) / (N : ℝ)) Filter.atTop

/-- Definitional unfolding of `thetaParam`. -/
lemma thetaParam_def :
    thetaParam =
      Filter.limsup (fun N : ℕ ↦ (maxMinLengthThreeBranches N : ℝ) / (N : ℝ)) Filter.atTop := by
  rfl

private lemma maxMinLengthThreeBranches_div_mem_Icc_one_third {N : ℕ} (hN : 1 ≤ N) :
    (maxMinLengthThreeBranches N : ℝ) / (N : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 3) := by
  refine ⟨by positivity, (div_le_iff₀ (by exact_mod_cast hN : (0 : ℝ) < N)).mpr ?_⟩
  have hreal : (3 : ℝ) * (maxMinLengthThreeBranches N : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast three_mul_maxMinLengthThreeBranches_le hN
  linarith

private lemma maxMinLengthThreeBranches_div_mem_Icc_one_fifth {N : ℕ} (hN : 1 ≤ N) :
    (maxMinLengthThreeBranches N : ℝ) / (N : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 5) := by
  refine ⟨by positivity, (div_le_iff₀ (by exact_mod_cast hN : (0 : ℝ) < N)).mpr ?_⟩
  have hreal : (5 : ℝ) * (maxMinLengthThreeBranches N : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (by have := maxMinLengthThreeBranches_le_div_five hN; omega :
      5 * maxMinLengthThreeBranches N ≤ N)
  linarith

private lemma eventually_maxMinLengthThreeBranches_div_mem_Icc_one_fifth :
    ∀ᶠ N : ℕ in Filter.atTop,
      (maxMinLengthThreeBranches N : ℝ) / (N : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 5) :=
  Filter.eventually_atTop.mpr ⟨1, fun _ hN ↦ maxMinLengthThreeBranches_div_mem_Icc_one_fifth hN⟩

/-- `0 ≤ θ`. -/
theorem thetaParam_nonneg : 0 ≤ thetaParam := by
  rw [thetaParam_def]
  exact (Filter.le_liminf_of_eventually_mem_Icc
    eventually_maxMinLengthThreeBranches_div_mem_Icc_one_fifth).trans
    (Filter.liminf_le_limsup_of_eventually_mem_Icc
      eventually_maxMinLengthThreeBranches_div_mem_Icc_one_fifth)

/-- `θ ≤ 1 / 3`. -/
theorem thetaParam_le_one_third : thetaParam ≤ (1 : ℝ) / 3 := by
  rw [thetaParam_def]
  exact Filter.limsup_le_of_eventually_mem_Icc (Filter.eventually_atTop.mpr
    ⟨1, fun _ hN ↦ maxMinLengthThreeBranches_div_mem_Icc_one_third hN⟩)

/-- `θ ≤ 1 / 5`. -/
theorem thetaParam_le_one_fifth : thetaParam ≤ (1 : ℝ) / 5 := by
  rw [thetaParam_def]
  exact Filter.limsup_le_of_eventually_mem_Icc
    eventually_maxMinLengthThreeBranches_div_mem_Icc_one_fifth

end ThetaParam

/-! ### 2. Lower-Bound Bottleneck Inequality -/

section PropTheta

/-- **Proposition**:
`1 / 2 - θ / 2 ≤ liminf_{n → ∞} u(n) / n`. -/
theorem one_div_two_sub_thetaParam_div_two_le_liminf :
    (1 : ℝ) / 2 - thetaParam / 2 ≤
      Filter.liminf (fun n : ℕ ↦ (clawThreshold n : ℝ) / (n : ℝ)) Filter.atTop := by
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hlt_one : 0 < 1 - thetaParam := by linarith [thetaParam_le_one_third]
  let ε : ℝ := min δ ((1 - thetaParam) / 2)
  have hε_pos : 0 < ε := lt_min hδ (by linarith)
  have hε_le_δ : ε ≤ δ := min_le_left _ _
  have hε_lt : ε < 1 - thetaParam := (min_le_right _ _).trans_lt (by linarith)
  have hlimsup_lt :
      Filter.limsup (fun N : ℕ ↦ (maxMinLengthThreeBranches N : ℝ) / (N : ℝ)) Filter.atTop <
        thetaParam + ε := by rw [← thetaParam_def]; linarith
  have hev_lt : ∀ᶠ N : ℕ in Filter.atTop,
      (maxMinLengthThreeBranches N : ℝ) / (N : ℝ) < thetaParam + ε :=
    Filter.eventually_lt_of_limsup_lt hlimsup_lt
      (Filter.isBoundedUnder_le_of_eventually_mem_Icc
        eventually_maxMinLengthThreeBranches_div_mem_Icc_one_fifth)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev_lt
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (3 / δ)
  have hfloor_bound : ∀ N : ℕ, max N₀ 2 ≤ N →
      ⌊(1 - thetaParam - ε) * (N : ℝ) / 2⌋₊ ≤ clawThreshold (N + 1) := by
    intro N hN
    have hN₀' : N₀ ≤ N := (le_max_left N₀ 2).trans hN
    have hN2 : 2 ≤ N := (le_max_right N₀ 2).trans hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    rw [le_clawThreshold_iff (by omega : 3 ≤ N + 1)]
    intro lam hlam
    have hN_sub : N + 1 - 1 = N := by omega
    let lam' : Nat.Partition N := Equiv.cast (congrArg Nat.Partition hN_sub) lam
    have hlam'_parts : lam'.parts = lam.parts := TauCeti.parts_equivCast hN_sub lam
    let k : ℕ := lam'.parts.card
    have hk1 : 1 ≤ k := by
      by_contra hk0
      have h0 : lam'.parts = 0 := Multiset.card_eq_zero.mp (by omega)
      have hs := lam'.parts_sum
      rw [h0, Multiset.sum_zero] at hs; omega
    have hkN : k ≤ N := card_parts_le_sum lam'
    have hk_real : (k : ℝ) ≤ (1 - thetaParam - ε) * (N : ℝ) / 2 :=
      (Nat.cast_le.mpr (by rw [← hlam'_parts] at hlam; exact hlam)).trans
        (Nat.floor_le (by positivity))
    have hmax_mul_lt : (maxMinLengthThreeBranches N : ℝ) < (thetaParam + ε) * (N : ℝ) :=
      (div_lt_iff₀ hN_pos).mp (hN₀ N hN₀')
    rw [isUnavoidable_def]
    intro V _ T hcard hT
    have hcardV : Fintype.card V = N + 1 := by rw [hcard, card_clawVertex_partition]; omega
    obtain ⟨μ₀, hle3₀, hcnt₀, hcopy₀⟩ :=
      exists_shallow_claw_eq_minLengthThreeBranches hT (by omega : 2 ≤ Fintype.card V)
    let μ : Nat.Partition N :=
      Equiv.cast (congrArg Nat.Partition (by omega : Fintype.card V - 1 = N)) μ₀
    have hμ_parts : μ.parts = μ₀.parts :=
      TauCeti.parts_equivCast (by omega : Fintype.card V - 1 = N) μ₀
    have hle3 : ∀ a ∈ μ.parts, a ≤ 3 := by simpa [hμ_parts] using hle3₀
    have ht_le : μ.parts.count 3 ≤ maxMinLengthThreeBranches N := by
      simpa [hμ_parts, hcnt₀] using
        minLengthThreeBranches_le_maxMinLengthThreeBranches hT (by omega : 1 ≤ N) hcardV
    have ht_real : (μ.parts.count 3 : ℝ) < (thetaParam + ε) * (N : ℝ) :=
      (Nat.cast_le.mpr ht_le).trans_lt hmax_mul_lt
    have h2kt : 2 * k + μ.parts.count 3 < N := by
      exact_mod_cast (by linarith : 2 * (k : ℝ) + (μ.parts.count 3 : ℝ) < (N : ℝ))
    have hsum_μ : N ≤ 2 * μ.parts.card + μ.parts.count 3 := by
      simpa [μ.parts_sum] using sum_le_two_mul_card_add_count_three μ.parts hle3
    have hdom_lam' : lam'.Dominates μ :=
      (dominates_balancedPartition hk1 hkN lam' rfl).trans
        (balancedPartition_dominates_of_parts_le_three hk1 hkN hle3 (by omega)
          (.inr ⟨by omega, by omega⟩))
    exact (containsCopy_clawDigraph_iff_of_parts_eq hlam'_parts).mp
      (containsCopy_clawDigraph_of_dominates hT hdom_lam'
        ((containsCopy_clawDigraph_iff_of_parts_eq hμ_parts).mpr hcopy₀))
  have hev_lb : ∀ᶠ n : ℕ in Filter.atTop,
      1 / 2 - thetaParam / 2 - δ ≤ (clawThreshold n : ℝ) / (n : ℝ) := by
    refine Filter.eventually_atTop.mpr ⟨max (max N₀ 2) N₁ + 1, fun n hn ↦ ?_⟩
    let N : ℕ := n - 1
    have hn_eq : N + 1 = n := by omega
    have hfl : ⌊(1 - thetaParam - ε) * (N : ℝ) / 2⌋₊ ≤ clawThreshold n := by
      rw [← hn_eq]; exact hfloor_bound N (by omega)
    have h3_lt : 3 < δ * (N : ℝ) := by
      rw [mul_comm]
      exact (div_lt_iff₀ hδ).mp (hN₁.trans_le (by exact_mod_cast (by omega : N₁ ≤ N)))
    have hfl_lt : (1 - thetaParam - ε) * (N : ℝ) / 2 - 1 < (clawThreshold n : ℝ) := by
      have h1 := Nat.lt_floor_add_one ((1 - thetaParam - ε) * (N : ℝ) / 2)
      have h2 : (⌊(1 - thetaParam - ε) * (N : ℝ) / 2⌋₊ : ℝ) ≤ (clawThreshold n : ℝ) := by
        exact_mod_cast hfl
      linarith
    have h_theta_nonneg : 0 ≤ thetaParam := thetaParam_nonneg
    have h_num : (1 - thetaParam - ε - δ) * ((N : ℝ) + 1) ≤
        (1 - thetaParam - ε) * (N : ℝ) - 2 := by
      have : 1 - thetaParam - ε ≤ 1 := by linarith
      nlinarith
    have h_real : (1 - thetaParam - ε - δ) / 2 ≤ (clawThreshold n : ℝ) / (n : ℝ) := by
      have hn_cast : (n : ℝ) = (N : ℝ) + 1 := by exact_mod_cast hn_eq.symm
      rw [hn_cast, le_div_iff₀ (by linarith : (0 : ℝ) < (N : ℝ) + 1)]
      linarith
    linarith
  have hev_mem : ∀ᶠ n : ℕ in Filter.atTop,
      (clawThreshold n : ℝ) / (n : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    Filter.Eventually.of_forall fun n ↦ ⟨clawThreshold_div_nonneg n, clawThreshold_div_le_one n⟩
  linarith [Filter.le_liminf_of_le
    (Filter.isCoboundedUnder_ge_of_eventually_mem_Icc hev_mem) hev_lb]

/-- Corollary of : `1 / 2 - θ / 2 ≤ c_claw`. -/
theorem one_div_two_sub_thetaParam_div_two_le_clawConstant :
    (1 : ℝ) / 2 - thetaParam / 2 ≤ clawConstant := by
  rw [clawConstant_def]
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      (clawThreshold n : ℝ) / (n : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    Filter.Eventually.of_forall fun n ↦ ⟨clawThreshold_div_nonneg n, clawThreshold_div_le_one n⟩
  exact one_div_two_sub_thetaParam_div_two_le_liminf.trans
    (Filter.liminf_le_limsup_of_eventually_mem_Icc hev)

end PropTheta

/-! ### 3. General Weighted Certificate Upper Bound -/

section PropRatio

private lemma ratio_real_bound_of_nat_ineq {W ρ n u : ℕ} (hW_pos : 0 < W) (hρ_le : ρ ≤ W - 1)
    (hn_pos : 0 < n) (hdm : W * (n / W) + n % W = n) (hℓ_lt : n % W < W)
    (h2u : 2 * u + ρ * (n / W) ≤ n + n % W) :
    (u : ℝ) / (n : ℝ) ≤ (1 : ℝ) / 2 - (ρ : ℝ) / (2 * (W : ℝ)) + (W : ℝ) / (n : ℝ) := by
  let m := n / W
  let ℓ := n % W
  have h1 : W * (2 * u + ρ * m) ≤ W * (n + ℓ) := Nat.mul_le_mul_left W h2u
  have h2 : ρ * n = ρ * (W * m) + ρ * ℓ := by rw [← hdm, Nat.mul_add]
  have h3 : (W + ρ) * ℓ ≤ 2 * W * W :=
    (Nat.mul_le_mul (by omega : W + ρ ≤ 2 * W) hℓ_lt.le).trans_eq (by ring)
  have h_nat : 2 * W * u + ρ * n ≤ W * n + 2 * W * W := by
    dsimp only [m, ℓ] at h1 h2 h3
    linarith
  have h_real : (2 : ℝ) * (W : ℝ) * (u : ℝ) ≤
      ((W : ℝ) - (ρ : ℝ)) * (n : ℝ) + 2 * (W : ℝ) * (W : ℝ) := by
    have h_cast : ((2 * W * u + ρ * n : ℕ) : ℝ) ≤ ((W * n + 2 * W * W : ℕ) : ℝ) := by
      exact_mod_cast h_nat
    push_cast at h_cast; linarith
  have hn_real : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hW_real : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW_pos
  rw [div_le_iff₀ hn_real]
  have hmul : ((1 : ℝ) / 2 - (ρ : ℝ) / (2 * (W : ℝ)) + (W : ℝ) / (n : ℝ)) * (n : ℝ) =
      (((W : ℝ) - (ρ : ℝ)) * (n : ℝ) + 2 * (W : ℝ) * (W : ℝ)) / (2 * (W : ℝ)) := by
    have hn0 : (n : ℝ) ≠ 0 := hn_real.ne'
    have hW0 : (W : ℝ) ≠ 0 := hW_real.ne'
    field_simp
  rw [hmul]
  exact (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (W : ℝ))).mpr (by linarith)

private lemma clawThreshold_div_le_of_weightedHallCertificate (c : WeightedHallCertificate)
    {W ρ : ℕ} (hW_eq : c.totalWeight = W) (hρ_eq : c.surplus = ρ)
    {n : ℕ} (hn : W * (W + 3) ≤ n) :
    (clawThreshold n : ℝ) / (n : ℝ) ≤
      (1 : ℝ) / 2 - (ρ : ℝ) / (2 * (W : ℝ)) + (W : ℝ) / (n : ℝ) := by
  have hW_pos : 0 < W := hW_eq ▸ c.totalWeight_pos
  have hρ_pos : 0 < ρ := hρ_eq ▸ c.zero_lt_surplus
  have hρ_le : ρ ≤ W - 1 := hW_eq ▸ hρ_eq ▸ c.surplus_le_totalWeight_sub_one
  have hW_ge2 : 2 ≤ W := by omega
  let m : ℕ := n / W
  let ℓ : ℕ := n % W
  have hdm : W * m + ℓ = n := Nat.div_add_mod n W
  have hℓ_lt : ℓ < W := Nat.mod_lt n hW_pos
  have hm_ge : W + 3 ≤ m := (Nat.le_div_iff_mul_le hW_pos).mpr (by linarith)
  let D : ℕ := ρ * m - ℓ
  have hℓD : ℓ + 4 ≤ ρ * m := by nlinarith
  have hρm_le : ρ * m ≤ (W - 1) * m := Nat.mul_le_mul_right m hρ_le
  have hWm_sub : (W - 1) * m + m = W * m := by
    calc (W - 1) * m + m = (W - 1) * m + 1 * m := by rw [one_mul]
      _ = (W - 1 + 1) * m := (Nat.add_mul (W - 1) 1 m).symm
      _ = W * m := by rw [Nat.sub_add_cancel (by omega)]
  have hD_le : D ≤ n - 5 := by omega
  let R : ℕ := if (n - 1 - (D - 1)) % 2 = 0 then D - 1 else D - 2
  have hR_lt_D : R < D := by dsimp [R]; split_ifs <;> omega
  have hR_ge : D - 2 ≤ R := by dsimp [R]; split_ifs <;> omega
  have hR_le : R ≤ D - 1 := by dsimp [R]; split_ifs <;> omega
  have hmod2 : (n - 1 - R) % 2 = 0 := by dsimp [R]; split_ifs with h0 <;> omega
  let k : ℕ := (n - 1 - R) / 2
  have hk_eq : 2 * k = n - 1 - R := by omega
  have hk1 : 1 ≤ k := by omega
  have hsum : R + 2 * k = n - 1 := by omega
  have hT_avoid : ∃ T : Digraph (Fin n), T.IsTournament ∧
      ¬ (clawDigraph (hookTwoPartition R k hk1)).ContainsCopy T := by
    let e : Fin c.q → ℕ := fun i ↦ if i = ⟨0, c.q_pos⟩ then ℓ else 0
    have he_sum : ∑ i : Fin c.q, e i = ℓ := by simp [e]
    let sizes : Fin c.q → ℕ := fun i ↦ c.weight i * m + e i
    have hsizes_sum : ∑ i : Fin c.q, sizes i = n := by
      calc ∑ i : Fin c.q, sizes i
          = (∑ i : Fin c.q, c.weight i) * m + ∑ i : Fin c.q, e i := by
            simp only [sizes, Finset.sum_add_distrib, ← Finset.sum_mul]
        _ = W * m + ℓ := by rw [← WeightedHallCertificate.totalWeight_def, hW_eq, he_sum]
        _ = n := hdm
    obtain ⟨Tfib, -, hTblow, hcard_eq⟩ := exists_blowup_tournament_of_card c.isTournament_H sizes
    let Tblow : Digraph (Σ i : Fin c.q, Fin (sizes i)) := blowup c.H Tfib
    have hcard_fin : Fintype.card (Σ i : Fin c.q, Fin (sizes i)) = n := hcard_eq.trans hsizes_sum
    let equiv : (Σ i : Fin c.q, Fin (sizes i)) ≃ Fin n := Fintype.equivFinOfCardEq hcard_fin
    let T : Digraph (Fin n) := ⟨fun a b ↦ Tblow.Adj (equiv.symm a) (equiv.symm b)⟩
    let φ : Tblow.Iso T := ⟨equiv, by intro a b; simp [T]⟩
    refine ⟨T, φ.isTournament_iff.mp hTblow, fun hcopy ↦ ?_⟩
    obtain ⟨f⟩ := φ.containsCopy_iff_right.mpr hcopy
    have hlow : (ρ : ℤ) * m - (ℓ : ℤ) ≤ (rootDeficiency Tblow (f none) : ℤ) := by
      have h := c.le_rootDeficiency_blowup Tfib m e
        (fun i ↦ Fintype.card_fin (sizes i)) (f none)
      rw [hρ_eq, he_sum] at h; exact h
    have hup : rootDeficiency Tblow (f none) ≤ partitionExcess (hookTwoPartition R k hk1) :=
      rootDeficiency_le_excess_of_copy hTblow
        (by rw [hcard_fin]; omega : Fintype.card (Σ i : Fin c.q, Fin (sizes i)) = R + 2 * k + 1) f
    rw [partitionExcess_hookTwoPartition] at hup
    have hlow_nat : ρ * m ≤ rootDeficiency Tblow (f none) + ℓ := by
      have hcast : ((ρ * m : ℕ) : ℤ) - (ℓ : ℤ) ≤ (rootDeficiency Tblow (f none) : ℤ) := by
        push_cast; exact hlow
      omega
    omega
  obtain ⟨T, hT, hnot⟩ := hT_avoid
  let μ : Nat.Partition (n - 1) :=
    Equiv.cast (congrArg Nat.Partition hsum) (hookTwoPartition R k hk1)
  have hparts : μ.parts = (hookTwoPartition R k hk1).parts :=
    TauCeti.parts_equivCast hsum (hookTwoPartition R k hk1)
  have hcard_parts : μ.parts.card = k := by rw [hparts, card_parts_hookTwoPartition]
  have hnot_unav : ¬ IsUnavoidable (clawDigraph μ) := by
    intro hunav
    have hcardV : Fintype.card (Fin n) =
        Fintype.card (ClawVertex (μ.parts.sort (· ≥ ·))) := by
      rw [Fintype.card_fin, card_clawVertex_partition]; omega
    obtain ⟨f⟩ := hunav.containsCopy hcardV hT
    exact hnot ((containsCopy_clawDigraph_iff_of_parts_eq hparts).mp ⟨f⟩)
  have hthresh_le : clawThreshold n ≤ k - 1 := by
    by_contra hlt
    exact hnot_unav ((le_clawThreshold_iff (by omega : 3 ≤ n)).mp (by omega) μ hcard_parts.le)
  have h2u_le : 2 * clawThreshold n + ρ * m ≤ n + ℓ := by omega
  dsimp only [m, ℓ] at h2u_le
  exact ratio_real_bound_of_nat_ineq hW_pos hρ_le (by omega) hdm hℓ_lt h2u_le

/-- **Proposition**: Every weighted Hall certificate `c` of total weight
`W = c.totalWeight` and positive surplus `ρ = c.surplus` yields
`c_claw ≤ 1 / 2 - ρ / (2 * W)`. -/
theorem clawConstant_le_of_weightedHallCertificate (c : WeightedHallCertificate) :
    clawConstant ≤ (1 : ℝ) / 2 - (c.surplus : ℝ) / (2 * (c.totalWeight : ℝ)) := by
  let W : ℕ := c.totalWeight
  have hW_ge2 : 2 ≤ W := by
    have := c.zero_lt_surplus; have := c.surplus_le_totalWeight_sub_one; omega
  have hW3 : 10 ≤ W * (W + 3) := by nlinarith
  rw [clawConstant_def]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((W : ℝ) / ε)
  refine Filter.limsup_le_of_le
    (Filter.isCoboundedUnder_le_of_le Filter.atTop clawThreshold_div_nonneg) ?_
  refine Filter.eventually_atTop.mpr ⟨max (W * (W + 3)) N₀, fun n hn ↦ ?_⟩
  have hnW : W * (W + 3) ≤ n := (le_max_left _ _).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h1 := clawThreshold_div_le_of_weightedHallCertificate c rfl rfl hnW
  have hN₀_lt : (W : ℝ) / ε < (n : ℝ) :=
    hN₀.trans_le (by exact_mod_cast (le_max_right (W * (W + 3)) N₀).trans hn)
  have hdiv_lt : (W : ℝ) / (n : ℝ) < ε := by
    rw [div_lt_iff₀ hn_pos]; rw [div_lt_iff₀ hε] at hN₀_lt; linarith
  linarith

end PropRatio

/-! ### 4. Certificate Supremum `σ` and Duality -/

section PropDuality

/-- The supremum `σ = sup_c (c.surplus / c.totalWeight)` over all weighted Hall certificates. -/
noncomputable def sigmaParam : ℝ :=
  sSup {(c.surplus : ℝ) / (c.totalWeight : ℝ) | c : WeightedHallCertificate}

/-- Definitional unfolding of `sigmaParam`. -/
lemma sigmaParam_def :
    sigmaParam = sSup {(c.surplus : ℝ) / (c.totalWeight : ℝ) | c : WeightedHallCertificate} := by
  rfl

private lemma weightedHallRatio_le_one (c : WeightedHallCertificate) :
    (c.surplus : ℝ) / (c.totalWeight : ℝ) ≤ 1 := by
  rw [div_le_one (by exact_mod_cast c.totalWeight_pos : (0 : ℝ) < c.totalWeight)]
  exact_mod_cast c.surplus_le_totalWeight_sub_one.trans (Nat.sub_le _ _)

private lemma weightedHallRatioSet_nonempty :
    {(c.surplus : ℝ) / (c.totalWeight : ℝ) | c : WeightedHallCertificate}.Nonempty :=
  ⟨_, templateCertificate, rfl⟩

private lemma weightedHallRatioSet_bddAbove :
    BddAbove {(c.surplus : ℝ) / (c.totalWeight : ℝ) | c : WeightedHallCertificate} := by
  refine ⟨1, ?_⟩
  rintro x ⟨c, rfl⟩
  exact weightedHallRatio_le_one c

/-- The twelve-vertex template certificate witnesses `1 / 21 ≤ σ`. -/
theorem one_div_twentyone_le_sigmaParam : (1 : ℝ) / 21 ≤ sigmaParam := by
  have hmem : (1 : ℝ) / 21 ∈
      {(c.surplus : ℝ) / (c.totalWeight : ℝ) | c : WeightedHallCertificate} := by
    refine ⟨templateCertificate, ?_⟩
    rw [templateCertificate_surplus, templateCertificate_totalWeight]
    norm_num
  rw [sigmaParam_def]
  exact le_csSup weightedHallRatioSet_bddAbove hmem

/-- Every weighted Hall certificate ratio is at most `1`, hence `σ ≤ 1`. -/
theorem sigmaParam_le_one : sigmaParam ≤ 1 := by
  rw [sigmaParam_def]
  refine csSup_le weightedHallRatioSet_nonempty ?_
  rintro _ ⟨c, rfl⟩
  exact weightedHallRatio_le_one c

/-- Taking the supremum in  gives `c_claw ≤ 1 / 2 - σ / 2`. -/
theorem clawConstant_le_one_div_two_sub_sigmaParam_div_two :
    clawConstant ≤ (1 : ℝ) / 2 - sigmaParam / 2 := by
  have h_sup : sigmaParam ≤ 1 - 2 * clawConstant := by
    rw [sigmaParam_def]
    refine csSup_le weightedHallRatioSet_nonempty ?_
    rintro _ ⟨c, rfl⟩
    have h := clawConstant_le_of_weightedHallCertificate c
    have hmul : (c.surplus : ℝ) / (2 * (c.totalWeight : ℝ)) =
        ((c.surplus : ℝ) / (c.totalWeight : ℝ)) / 2 := by ring
    rw [hmul] at h; linarith
  linarith

private lemma partitionExcess_eq_count_three_of_forall_le_three {n : ℕ} {μ : Nat.Partition n}
    (hle3 : ∀ a ∈ μ.parts, a ≤ 3) :
    partitionExcess μ = μ.parts.count 3 := by
  rw [partitionExcess_def]
  have hgen : ∀ s : Multiset ℕ, (∀ a ∈ s, a ≤ 3) → (s.map (· - 2)).sum = s.count 3 := by
    intro s hs
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a t ih =>
      have ha := hs a (Multiset.mem_cons_self a t)
      have ih' := ih fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx)
      by_cases ha3 : a = 3
      · subst ha3
        simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.count_cons_self]
        omega
      · simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.count_cons_of_ne (Ne.symm ha3)]
        have : a - 2 = 0 := by omega
        rw [this, zero_add, ih']
  exact hgen μ.parts hle3

/-- **Proposition (, finite blow-up)**: Taking the equal blow-up of a
weighted Hall certificate `c` with fiber size multiplier `m ≥ 1` gives a tournament `T` on
`c.totalWeight * m` vertices with `c.surplus * m ≤ minLengthThreeBranches T`. -/
theorem le_minLengthThreeBranches_blowup_of_weightedHallCertificate
    (c : WeightedHallCertificate) {m : ℕ} (hm : 1 ≤ m) :
    ∃ T : Digraph (Fin (c.totalWeight * m)), T.IsTournament ∧
      c.surplus * m ≤ minLengthThreeBranches T := by
  let sizes : Fin c.q → ℕ := fun i ↦ c.weight i * m
  have hsizes_sum : ∑ i : Fin c.q, sizes i = c.totalWeight * m := by
    simp only [sizes, ← Finset.sum_mul, ← WeightedHallCertificate.totalWeight_def]
  obtain ⟨Tfib, -, hTblow, hcard_eq⟩ := exists_blowup_tournament_of_card c.isTournament_H sizes
  let Tblow : Digraph (Σ i : Fin c.q, Fin (sizes i)) := blowup c.H Tfib
  have hcard_fin : Fintype.card (Σ i : Fin c.q, Fin (sizes i)) = c.totalWeight * m :=
    hcard_eq.trans hsizes_sum
  let equiv : (Σ i : Fin c.q, Fin (sizes i)) ≃ Fin (c.totalWeight * m) :=
    Fintype.equivFinOfCardEq hcard_fin
  let T : Digraph (Fin (c.totalWeight * m)) := ⟨fun a b ↦ Tblow.Adj (equiv.symm a) (equiv.symm b)⟩
  let φ : Tblow.Iso T := ⟨equiv, by intro a b; simp [T]⟩
  have hT : T.IsTournament := φ.isTournament_iff.mp hTblow
  have hW_ge2 : 2 ≤ c.totalWeight := by
    have := c.zero_lt_surplus; have := c.surplus_le_totalWeight_sub_one; omega
  have hWm_ge2 : 2 ≤ c.totalWeight * m := by nlinarith
  refine ⟨T, hT, ?_⟩
  obtain ⟨μ, hle3, hcnt, hcopy⟩ :=
    exists_shallow_claw_eq_minLengthThreeBranches hT (by rw [Fintype.card_fin]; exact hWm_ge2)
  obtain ⟨f⟩ := φ.containsCopy_iff_right.mpr hcopy
  have hlow := c.le_rootDeficiency_blowup Tfib m (fun _ ↦ 0) (fun i ↦ by simp [sizes]) (f none)
  simp only [Finset.sum_const_zero, CharP.cast_eq_zero, sub_zero] at hlow
  have hcard_blow : Fintype.card (Σ i : Fin c.q, Fin (sizes i)) =
      (Fintype.card (Fin (c.totalWeight * m)) - 1) + 1 := by
    rw [hcard_fin, Fintype.card_fin]; omega
  have hup := rootDeficiency_le_excess_of_copy hTblow hcard_blow f
  rw [(partitionExcess_eq_count_three_of_forall_le_three hle3).trans hcnt] at hup
  have hlow_nat : c.surplus * m ≤ rootDeficiency Tblow (f none) := by
    exact_mod_cast (by push_cast; exact hlow :
      ((c.surplus * m : ℕ) : ℤ) ≤ (rootDeficiency Tblow (f none) : ℤ))
  exact hlow_nat.trans hup

/-- **Proposition**: `σ ≤ θ`. -/
theorem sigmaParam_le_thetaParam : sigmaParam ≤ thetaParam := by
  rw [sigmaParam_def]
  refine csSup_le weightedHallRatioSet_nonempty ?_
  rintro _ ⟨c, rfl⟩
  let W : ℕ := c.totalWeight
  let ρ : ℕ := c.surplus
  have hW_pos : 0 < W := c.totalWeight_pos
  have hρ_le : ρ ≤ W - 1 := c.surplus_le_totalWeight_sub_one
  have hW_ge2 : 2 ≤ W := by have := c.zero_lt_surplus; omega
  have hfreq : ∃ᶠ N : ℕ in Filter.atTop,
      (ρ : ℝ) / (W : ℝ) ≤ (maxMinLengthThreeBranches N : ℝ) / (N : ℝ) := by
    rw [Filter.frequently_atTop]
    intro N₀
    let m : ℕ := N₀ + 1
    let N : ℕ := W * m - 1
    have hWm_ge : 2 * m ≤ W * m := Nat.mul_le_mul_right m hW_ge2
    have hN_ge : N₀ ≤ N := by omega
    have hN1 : 1 ≤ N := by omega
    obtain ⟨T, hT, hτ⟩ :=
      le_minLengthThreeBranches_blowup_of_weightedHallCertificate c (m := m) (by omega)
    have hcardT : Fintype.card (Fin (c.totalWeight * m)) = N + 1 := by
      rw [Fintype.card_fin]; change W * m = W * m - 1 + 1; omega
    have hρm_le : ρ * m ≤ maxMinLengthThreeBranches N :=
      hτ.trans (minLengthThreeBranches_le_maxMinLengthThreeBranches hT hN1 hcardT)
    have h_nat : ρ * N ≤ maxMinLengthThreeBranches N * W := by
      calc ρ * N ≤ ρ * (W * m) := Nat.mul_le_mul_left ρ (Nat.sub_le _ _)
        _ = (ρ * m) * W := by ring
        _ ≤ maxMinLengthThreeBranches N * W := Nat.mul_le_mul_right W hρm_le
    refine ⟨N, hN_ge, (div_le_div_iff₀ (by exact_mod_cast hW_pos)
      (by exact_mod_cast hN1)).mpr (by exact_mod_cast h_nat)⟩
  rw [thetaParam_def]
  exact Filter.le_limsup_of_frequently_le hfreq
    (Filter.isBoundedUnder_le_of_eventually_mem_Icc
      eventually_maxMinLengthThreeBranches_div_mem_Icc_one_fifth)

end PropDuality

/-! ### 5. Bottleneck Chain, Interval, and Conditional Limit -/

section BottleneckConclusions

/-- Combined parameter interval `1 / 21 ≤ σ ≤ θ ≤ 1 / 5`. -/
theorem bottleneck_interval :
    (1 : ℝ) / 21 ≤ sigmaParam ∧ sigmaParam ≤ thetaParam ∧ thetaParam ≤ (1 : ℝ) / 5 :=
  ⟨one_div_twentyone_le_sigmaParam, sigmaParam_le_thetaParam, thetaParam_le_one_fifth⟩

/-- The full bottleneck inequality chain:
`1 / 2 - θ / 2 ≤ liminf u(n)/n ≤ c_claw ≤ 1 / 2 - σ / 2`. -/
theorem clawConstant_bottleneck_chain :
    (1 : ℝ) / 2 - thetaParam / 2 ≤
        Filter.liminf (fun n : ℕ ↦ (clawThreshold n : ℝ) / (n : ℝ)) Filter.atTop ∧
      Filter.liminf (fun n : ℕ ↦ (clawThreshold n : ℝ) / (n : ℝ)) Filter.atTop ≤ clawConstant ∧
      clawConstant ≤ (1 : ℝ) / 2 - sigmaParam / 2 := by
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      (clawThreshold n : ℝ) / (n : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    Filter.Eventually.of_forall fun n ↦ ⟨clawThreshold_div_nonneg n, clawThreshold_div_le_one n⟩
  refine ⟨one_div_two_sub_thetaParam_div_two_le_liminf, ?_,
    clawConstant_le_one_div_two_sub_sigmaParam_div_two⟩
  rw [clawConstant_def]
  exact Filter.liminf_le_limsup_of_eventually_mem_Icc hev

/-- **Corollary**: `2 / 5 ≤ c_claw ≤ 10 / 21`. -/
theorem clawConstant_interval : (2 : ℝ) / 5 ≤ clawConstant ∧ clawConstant ≤ (10 : ℝ) / 21 := by
  have h1 := one_div_two_sub_thetaParam_div_two_le_clawConstant
  have h2 := thetaParam_le_one_fifth
  exact ⟨by linarith, clawConstant_le_ten_div_twentyone⟩

/-- If `σ = θ`, then `u(n) / n` converges to `1 / 2 - θ / 2` as `n → ∞`. -/
theorem tendsto_clawThreshold_div_of_sigmaParam_eq_thetaParam (h : sigmaParam = thetaParam) :
    Filter.Tendsto (fun n : ℕ ↦ (clawThreshold n : ℝ) / (n : ℝ)) Filter.atTop
      (nhds ((1 : ℝ) / 2 - thetaParam / 2)) := by
  obtain ⟨hlo, hmid, hhi⟩ := clawConstant_bottleneck_chain
  rw [h] at hhi
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      (clawThreshold n : ℝ) / (n : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    Filter.Eventually.of_forall fun n ↦ ⟨clawThreshold_div_nonneg n, clawThreshold_div_le_one n⟩
  have hliminf_eq :
      Filter.liminf (fun n : ℕ ↦ (clawThreshold n : ℝ) / (n : ℝ)) Filter.atTop =
        (1 : ℝ) / 2 - thetaParam / 2 :=
    le_antisymm (hmid.trans hhi) hlo
  have hlimsup_eq :
      Filter.limsup (fun n : ℕ ↦ (clawThreshold n : ℝ) / (n : ℝ)) Filter.atTop =
        (1 : ℝ) / 2 - thetaParam / 2 := by
    rw [← clawConstant_def]
    exact le_antisymm hhi (hlo.trans hmid)
  exact tendsto_of_liminf_eq_limsup hliminf_eq hlimsup_eq
    (Filter.isBoundedUnder_le_of_eventually_mem_Icc hev)
    (Filter.isBoundedUnder_ge_of_eventually_mem_Icc hev)

end BottleneckConclusions

end Papers.arxiv_2608_06073

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Kazakova, "On uniqueness sets and
   coefficients of multiple Walsh series converging over cubes", arXiv:2603.00747,
   https://arxiv.org/abs/2603.00747. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_00747.StepIntegral

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-!
# Quasimeasure Support, Lemmas 4 and 5, and $U$-Set Invariance

Support vanishing, Plotnikov's support containment theorem (`Subsub:F-Tau-05`), Lemmas 4–5
(`lem-4`, `lem-5`) with the Lemma 5 strict-inequality counterexample, and invariance properties of
`IsCubeUniquenessSet` for Anna Kazakova's `arXiv:2603.00747`, proved under standard Lean axioms.

## Source correspondence

* `Kazakova.tex`, Section 2.2 (`Subsub:F-Tau-05`), Section 2.3
  (`lem-4`, `eq-lem-4`, `lem-5`), and Section 3.3 (`no-important`).
-/

public section

open Filter Finset MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2603_00747

/-! ### Quasimeasure support and Plotnikov's support containment theorem (`Subsub:F-Tau-05`) -/

theorem Quasimeasure.onCube_eq_zero_of_disjoint_supp {d : ℕ} {τ : Quasimeasure d}
    {k : ℕ} {m : Fin d → Fin (2 ^ k)} (hdisj : Disjoint (dyadicCube k m) (quasimeasureSupp τ)) :
    τ.onCube k m = 0 := by
  classical
  let ι := Σ r : ℕ, {m' : Fin d → Fin (2 ^ r) //
    ∀ r' m'', dyadicCube r' m'' ⊆ dyadicCube r m' → τ.onCube r' m'' = 0}
  have hcov : dyadicCube k m ⊆ ⋃ p : ι, dyadicCube p.1 p.2.1 := fun x hx ↦ by
    have hxc := Set.disjoint_left.mp hdisj hx
    rw [quasimeasureSupp_def, Set.mem_compl_iff, not_not] at hxc
    simp only [Set.mem_iUnion] at hxc ⊢
    obtain ⟨r, m', hr, hxrm⟩ := hxc
    exact ⟨⟨r, ⟨m', hr⟩⟩, hxrm⟩
  obtain ⟨t, ht⟩ := (dyadicCube_isClosed k m).isCompact.elim_finite_subcover
    (fun p : ι ↦ dyadicCube p.1 p.2.1) (fun p ↦ dyadicCube_isOpen p.1 p.2.1) hcov
  let K := max k (t.sup fun p ↦ p.1)
  rw [Quasimeasure.onCube_def,
    Quasimeasure.toBox_eq_sum_subcubes τ (K := K) (fun _ ↦ le_max_left _ _) m]
  refine Finset.sum_eq_zero fun m'' _ ↦ ?_
  have hm''_mem : (fun l ↦ CantorDyadicGroup.dyadicEnumRep K (m''.1 l)) ∈ dyadicCube k m := by
    rw [dyadicCube_def]
    exact m''.2 (mem_dyadicCube.mpr fun l ↦ dyadicEnumRep_mem_dyadicEnumCoset K _)
  have hx_cov := ht hm''_mem
  simp only [Set.mem_iUnion, exists_prop] at hx_cov
  obtain ⟨p, hp_mem, hx_p⟩ := hx_cov
  have hpK : p.1 ≤ K := le_trans (Finset.le_sup hp_mem) (le_max_right _ _)
  have hsub_box : dyadicCube K m''.1 ⊆ dyadicBox (fun _ ↦ p.1) p.2.1 :=
    dyadicCube_subset_dyadicBox_iff.mpr fun l ↦ ⟨hpK, by
      have hl := (mem_dyadicCube.mp hx_p) l
      rw [CantorDyadicGroup.dyadicEnumCoset_eq_dyadicCoset] at hl
      have hcoset : CantorDyadicGroup.dyadicEnumCoset K (m''.1 l) ⊆
          CantorDyadicGroup.dyadicEnumCoset p.1 (p.2.1 l) := fun y hy ↦ by
        rw [CantorDyadicGroup.dyadicEnumCoset_eq_dyadicCoset] at hy ⊢
        have h1 := CantorDyadicGroup.dyadicCoset_antitone
          (CantorDyadicGroup.dyadicEnumRep K (m''.1 l)) hpK hy
        dsimp only at h1
        rwa [← CantorDyadicGroup.dyadicCoset_eq_iff.mpr hl] at h1
      exact (dyadicEnumCoset_subset_iff.mp hcoset).2⟩
  exact p.2.2 K m''.1 (by rw [dyadicCube_def p.1 p.2.1]; exact hsub_box)

theorem Quasimeasure.toBox_eq_zero_of_disjoint_supp {d : ℕ} {τ : Quasimeasure d}
    {k : Fin d → ℕ} {m : ∀ l : Fin d, Fin (2 ^ (k l))}
    (hdisj : Disjoint (dyadicBox k m) (quasimeasureSupp τ)) : τ.toBox k m = 0 := by
  classical
  rw [Quasimeasure.toBox_eq_sum_subcubes τ (fun l ↦ Finset.le_sup (Finset.mem_univ l)) m]
  exact Finset.sum_eq_zero fun m' _ ↦
    Quasimeasure.onCube_eq_zero_of_disjoint_supp (Set.disjoint_of_subset_left m'.2 hdisj)

theorem Quasimeasure.eq_zero_of_quasimeasureSupp_eq_empty {d : ℕ} {τ : Quasimeasure d}
    (hs : quasimeasureSupp τ = ∅) : τ = 0 := by
  ext k m; exact Quasimeasure.toBox_eq_zero_of_disjoint_supp (hs ▸ disjoint_empty _)

theorem exists_dyadicCube_onCube_ne_zero {d : ℕ} {τ : Quasimeasure d} (hτ : τ ≠ 0) :
    ∃ (k : ℕ) (m : Fin d → Fin (2 ^ k)), τ.onCube k m ≠ 0 := by
  classical
  by_contra h; push Not at h; apply hτ; ext k m
  rw [Quasimeasure.toBox_eq_sum_subcubes τ (fun l ↦ Finset.le_sup (Finset.mem_univ l)) m]
  exact Finset.sum_eq_zero fun m' _ ↦ h _ _

theorem exists_dyadicCube_subset_onCube_ne_zero {d : ℕ} {τ : Quasimeasure d}
    {x : DyadicVec d} (hx : x ∈ quasimeasureSupp τ) {k : ℕ} {m : Fin d → Fin (2 ^ k)}
    (hxm : x ∈ dyadicCube k m) : ∃ k' ≥ k, ∃ m' : Fin d → Fin (2 ^ k'),
      dyadicCube k' m' ⊆ dyadicCube k m ∧ τ.onCube k' m' ≠ 0 := by
  classical
  rw [quasimeasureSupp_def, Set.mem_compl_iff] at hx
  simp only [Set.mem_iUnion, exists_prop, not_exists, not_and] at hx
  have hex : ∃ (r : ℕ) (m₁ : Fin d → Fin (2 ^ r)),
      dyadicCube r m₁ ⊆ dyadicCube k m ∧ τ.onCube r m₁ ≠ 0 := by
    by_contra hall; push Not at hall; exact hx k m hall hxm
  obtain ⟨r, m₁, hr_sub, hr_ne⟩ := hex
  let k' := max r k
  have hsum : τ.onCube r m₁ =
      ∑ m' : {m' : Fin d → Fin (2 ^ k') // dyadicCube k' m' ⊆ dyadicBox (fun _ ↦ r) m₁},
        τ.onCube k' m'.1 := by
    rw [Quasimeasure.onCube_def, Quasimeasure.toBox_eq_sum_subcubes τ (fun _ ↦ le_max_left r k) m₁]
  rw [hsum] at hr_ne
  obtain ⟨m', _, hm'_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hr_ne
  have hm'_sub : dyadicCube k' m'.1 ⊆ dyadicCube r m₁ := by
    rw [dyadicCube_def r m₁]; exact m'.2
  exact ⟨k', le_max_right r k, m'.1, hm'_sub.trans hr_sub, hm'_ne⟩

theorem exists_dyadicCubeAround_subset_of_isOpen {d : ℕ} {U : Set (DyadicVec d)}
    (hU : IsOpen U) {x : DyadicVec d} (hx : x ∈ U) : ∃ r : ℕ, dyadicCubeAround r x ⊆ U := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hx
  obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2 : ℝ)⁻¹ < 1)
  refine ⟨r + 1, fun y hy ↦ hball ?_⟩
  rw [Metric.mem_ball, dist_pi_lt_iff hε]; intro l
  have hlt : (2 : ℝ)⁻¹ ^ (r + 1) < (2 : ℝ)⁻¹ ^ r := by
    rw [pow_succ]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹) r]
  rw [dist_comm]
  exact lt_of_le_of_lt
    (CantorDyadicGroup.dist_le_of_mem_dyadicCoset ((mem_dyadicCubeAround.mp hy) l))
    (lt_trans hlt hr)

theorem continuous_cubicPartialSum {d : ℕ} (c : WalshSeries d) (N : ℕ) :
    Continuous (cubicPartialSum c N) := by
  classical
  have heq : cubicPartialSum c N =
      fun g ↦ ∑ n ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range N), c n * walshVec n g := by
    ext g; rw [cubicPartialSum_def, partialSum_def]
  rw [heq]
  have hfin : ∀ s : Finset (Fin d → ℕ),
      Continuous (fun g : DyadicVec d ↦ ∑ n ∈ s, c n * walshVec n g) := by
    intro s
    induction s using Finset.induction with
    | empty => simp [continuous_const]
    | @insert a s has ih =>
      simp only [Finset.sum_insert has]
      exact (continuous_const.mul (continuous_walshVec a)).add ih
  exact hfin _

private theorem exists_subcube_norm_cubicPartialSum_le_one {d : ℕ} {F : Set (DyadicVec d)}
    (hF : IsClosed F) {c : WalshSeries d} (hc : ∀ g ∉ F, ConvergesOverCubesTo c g 0)
    {x : DyadicVec d} (hx_supp : x ∈ quasimeasureSupp (generatedQuasimeasure c))
    (hx_nF : x ∉ F) :
    ∃ (r₀ : ℕ) (m₀ : Fin d → Fin (2 ^ r₀)) (M s₀ : ℕ) (m₁ : Fin d → Fin (2 ^ s₀))
      (y : DyadicVec d),
      dyadicCube r₀ m₀ ⊆ Fᶜ ∧ dyadicCube s₀ m₁ ⊆ dyadicCube r₀ m₀ ∧
        y ∈ dyadicCube s₀ m₁ ∩ quasimeasureSupp (generatedQuasimeasure c) ∧
        ∀ g ∈ dyadicCube s₀ m₁ ∩ quasimeasureSupp (generatedQuasimeasure c),
          ∀ k ≥ M, ‖cubicPartialSum c (2 ^ k) g‖ ≤ 1 := by
  classical
  obtain ⟨r₀, hr₀⟩ := exists_dyadicCubeAround_subset_of_isOpen hF.isOpen_compl hx_nF
  let m₀ : Fin d → Fin (2 ^ r₀) := fun l ↦ dyadicCosetIdx r₀ (x l)
  have hΔ'_sub : dyadicCube r₀ m₀ ⊆ Fᶜ := by
    simpa [m₀, ← dyadicCubeAround_eq_dyadicCube] using hr₀
  have hx_Δ' : x ∈ dyadicCube r₀ m₀ := by
    rw [← dyadicCubeAround_eq_dyadicCube, mem_dyadicCubeAround]
    exact fun l ↦ CantorDyadicGroup.self_mem_dyadicCoset r₀ (x l)
  let X_set : Set (DyadicVec d) := quasimeasureSupp (generatedQuasimeasure c) ∩ dyadicCube r₀ m₀
  have : CompleteSpace ↥X_set :=
    ((quasimeasureSupp_isClosed _).inter (dyadicCube_isClosed r₀ m₀)).completeSpace_coe
  let E : ℕ → Set ↥X_set := fun M ↦ {g : ↥X_set | ∀ k ≥ M, ‖cubicPartialSum c (2 ^ k) g.1‖ ≤ 1}
  have hE_closed : ∀ M : ℕ, IsClosed (E M) := fun M ↦ by
    have heq : E M = ⋂ (k : ℕ) (_ : M ≤ k),
        {g : ↥X_set | ‖cubicPartialSum c (2 ^ k) g.1‖ ≤ 1} := by ext g; simp [E]
    rw [heq]; exact isClosed_iInter fun k ↦ isClosed_iInter fun _ ↦
      isClosed_le ((continuous_cubicPartialSum c _).comp continuous_subtype_val).norm
        continuous_const
  have hE_univ : (⋃ M : ℕ, E M) = Set.univ := by
    ext g; simp only [Set.mem_iUnion, Set.mem_univ, iff_true, E, Set.mem_ofPred_eq]
    have hsub := (convergesOverCubesTo_iff.mp (hc g.1 (hΔ'_sub g.2.2))).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1 : ℕ) < 2))
    obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hsub) 1 zero_lt_one
    exact ⟨M, fun k hk ↦ by simpa using (hM k hk).le⟩
  have : Nonempty ↥X_set := ⟨⟨x, hx_supp, hx_Δ'⟩⟩
  obtain ⟨y, hy_mem⟩ := (dense_iUnion_interior_of_closed hE_closed hE_univ).nonempty
  obtain ⟨M, hy_int⟩ := Set.mem_iUnion.mp hy_mem
  rw [mem_interior_iff_mem_nhds, nhds_subtype, Filter.mem_comap] at hy_int
  obtain ⟨U, hU_nhds, hU_sub⟩ := hy_int
  obtain ⟨V, hUV, hV_open, hy_V⟩ := mem_nhds_iff.mp hU_nhds
  obtain ⟨s₀', hs₀'⟩ := exists_dyadicCubeAround_subset_of_isOpen hV_open hy_V
  let s₀ := max s₀' r₀
  let m₁ : Fin d → Fin (2 ^ s₀) := fun l ↦ dyadicCosetIdx s₀ (y.1 l)
  have hΔ₀_around : dyadicCube s₀ m₁ = dyadicCubeAround s₀ y.1 :=
    (dyadicCubeAround_eq_dyadicCube s₀ y.1).symm
  have hΔ₀_sub_Δ' : dyadicCube s₀ m₁ ⊆ dyadicCube r₀ m₀ := fun z hz ↦ by
    rw [hΔ₀_around] at hz
    have h_ant := mem_dyadicCubeAround.mpr fun l ↦
      CantorDyadicGroup.dyadicCoset_antitone (y.1 l) (le_max_right s₀' r₀)
        ((mem_dyadicCubeAround.mp hz) l)
    rwa [← dyadicCubeAround_eq_dyadicCube_of_mem y.2.2]
  refine ⟨r₀, m₀, M, s₀, m₁, y.1, hΔ'_sub, hΔ₀_sub_Δ', ⟨?_, y.2.1⟩, ?_⟩
  · rw [hΔ₀_around, mem_dyadicCubeAround]; exact fun l ↦ CantorDyadicGroup.self_mem_dyadicCoset _ _
  · rintro g ⟨hg_Δ₀, hg_supp⟩ k hk
    have hg_V : g ∈ V := hs₀' (mem_dyadicCubeAround.mpr fun l ↦
      CantorDyadicGroup.dyadicCoset_antitone (y.1 l) (le_max_left s₀' r₀)
        (mem_dyadicCubeAround.mp (hΔ₀_around ▸ hg_Δ₀) l))
    have hg_sub : (⟨g, hg_supp, hΔ₀_sub_Δ' hg_Δ₀⟩ : ↥X_set) ∈ E M := hU_sub (hUV hg_V)
    exact hg_sub k hk

private theorem truncatedPartialSum_aestronglyMeasurable {d : ℕ} (c : WalshSeries d)
    (s₁ K : ℕ) (m₂ : Fin d → Fin (2 ^ s₁)) :
    AEStronglyMeasurable ((dyadicCube s₁ m₂ ∩ {g : DyadicVec d |
      (dyadicCubeAround K g ∩ quasimeasureSupp (generatedQuasimeasure c)).Nonempty}).indicator
        (cubicPartialSum c (2 ^ K))) (dyadicVecHaar d) := by
  let S_supp : Set (DyadicVec d) :=
    ⋃ (m' : Fin d → Fin (2 ^ K))
      (_ : (dyadicCube K m' ∩ quasimeasureSupp (generatedQuasimeasure c)).Nonempty),
      dyadicCube K m'
  have hS_eq : {g : DyadicVec d |
      (dyadicCubeAround K g ∩ quasimeasureSupp (generatedQuasimeasure c)).Nonempty} = S_supp := by
    ext g; simp only [Set.mem_ofPred_eq, S_supp, Set.mem_iUnion, exists_prop]
    refine ⟨fun hne ↦ ⟨fun l ↦ dyadicCosetIdx K (g l), ?_, ?_⟩,
      fun ⟨m', hm'_ne, hg_m'⟩ ↦ by rwa [dyadicCubeAround_eq_dyadicCube_of_mem hg_m']⟩
    · rwa [← dyadicCubeAround_eq_dyadicCube]
    · rw [← dyadicCubeAround_eq_dyadicCube, mem_dyadicCubeAround]
      exact fun l ↦ CantorDyadicGroup.self_mem_dyadicCoset _ _
  have hS_meas : MeasurableSet S_supp :=
    MeasurableSet.iUnion fun m' ↦ MeasurableSet.iUnion fun _ ↦ dyadicCube_measurableSet K m'
  rw [hS_eq]
  exact ((continuous_cubicPartialSum c _).measurable.indicator
    ((dyadicCube_measurableSet s₁ m₂).inter hS_meas)).aestronglyMeasurable

private theorem integral_truncatedPartialSum_eq_onCube {d : ℕ} (c : WalshSeries d)
    {s₁ K : ℕ} (hs₁K : s₁ ≤ K) (m₂ : Fin d → Fin (2 ^ s₁))
    (hint : Integrable ((dyadicCube s₁ m₂ ∩ {g : DyadicVec d |
      (dyadicCubeAround K g ∩ quasimeasureSupp (generatedQuasimeasure c)).Nonempty}).indicator
        (cubicPartialSum c (2 ^ K))) (dyadicVecHaar d)) :
    ∫ g, (dyadicCube s₁ m₂ ∩ {g : DyadicVec d |
        (dyadicCubeAround K g ∩ quasimeasureSupp (generatedQuasimeasure c)).Nonempty}).indicator
          (cubicPartialSum c (2 ^ K)) g ∂(dyadicVecHaar d) =
      (generatedQuasimeasure c).onCube s₁ m₂ := by
  classical
  let T : Set (DyadicVec d) := dyadicCube s₁ m₂ ∩ {g : DyadicVec d |
    (dyadicCubeAround K g ∩ quasimeasureSupp (generatedQuasimeasure c)).Nonempty}
  change ∫ g, T.indicator (cubicPartialSum c (2 ^ K)) g ∂(dyadicVecHaar d) = _
  have hunion :
      ∫ g, T.indicator (cubicPartialSum c (2 ^ K)) g ∂(dyadicVecHaar d) =
        ∑ m' : Fin d → Fin (2 ^ K), ∫ g in dyadicCube K m',
          T.indicator (cubicPartialSum c (2 ^ K)) g ∂(dyadicVecHaar d) := by
    rw [← MeasureTheory.integral_iUnion_fintype]
    · have hfull : (⋃ m' : Fin d → Fin (2 ^ K), dyadicCube K m') = Set.univ := by
        ext g; simp only [Set.mem_iUnion, mem_dyadicCube, Set.mem_univ, iff_true]
        exact ⟨fun l ↦ dyadicCosetIdx K (g l), fun l ↦ mem_dyadicEnumCoset_dyadicCosetIdx K (g l)⟩
      rw [hfull, MeasureTheory.setIntegral_univ]
    · exact fun m' ↦ dyadicCube_measurableSet K m'
    · intro m'₁ m'₂ hne
      obtain ⟨l, hl⟩ : ∃ l : Fin d, m'₁ l ≠ m'₂ l := by
        by_contra h; push Not at h; exact hne (funext h)
      rw [Function.onFun, Set.disjoint_left]
      exact fun g hg₁ hg₂ ↦ (CantorDyadicGroup.pairwise_disjoint_dyadicEnumCoset K hl).le_bot
        ⟨(mem_dyadicCube.mp hg₁) l, (mem_dyadicCube.mp hg₂) l⟩
    · exact fun _ ↦ hint.integrableOn
  rw [hunion, Quasimeasure.onCube_def,
    Quasimeasure.toBox_eq_sum_ite_subcubes (generatedQuasimeasure c) (fun _ ↦ hs₁K) m₂]
  refine Finset.sum_congr rfl fun m' _ ↦ ?_
  by_cases hsub : dyadicCube K m' ⊆ dyadicBox (fun _ ↦ s₁) m₂
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hsub h]
    by_cases hdisj : Disjoint (dyadicCube K m') (quasimeasureSupp (generatedQuasimeasure c))
    · rw [Quasimeasure.onCube_eq_zero_of_disjoint_supp hdisj]
      have hzero : ∀ g ∈ dyadicCube K m',
          T.indicator (cubicPartialSum c (2 ^ K)) g = 0 := fun g hg ↦ by
        refine Set.indicator_of_notMem ?_ _
        rintro ⟨_, z, hz_around, hz_supp⟩
        exact Set.disjoint_left.mp hdisj ((dyadicCubeAround_eq_dyadicCube_of_mem hg) ▸ hz_around)
          hz_supp
      rw [MeasureTheory.setIntegral_congr_fun (dyadicCube_measurableSet K m') hzero]; simp
    · obtain ⟨z, hz_cube, hz_supp⟩ := Set.not_disjoint_iff.mp hdisj
      have hval : ∀ g ∈ dyadicCube K m',
          T.indicator (cubicPartialSum c (2 ^ K)) g =
            cubicPartialSum c (2 ^ K)
              (fun l ↦ CantorDyadicGroup.dyadicEnumRep K (m' l)) := fun g hg ↦ by
        have hmem : g ∈ T := ⟨dyadicCube_def s₁ m₂ ▸ hsub hg,
          z, (dyadicCubeAround_eq_dyadicCube_of_mem hg).symm ▸ hz_cube, hz_supp⟩
        rw [Set.indicator_of_mem hmem]
        simp only [cubicPartialSum_def, partialSum_def]
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        rw [walshVec_const_on_dyadicCube
          (fun l ↦ Finset.mem_range.mp (Fintype.mem_piFinset.mp hn l)) m' hg]
      rw [MeasureTheory.setIntegral_congr_fun (dyadicCube_measurableSet K m') hval,
        MeasureTheory.setIntegral_const, dyadicVecHaar_real_dyadicCube, Complex.real_smul]
      push_cast
      rw [generatedQuasimeasure_onCube_eq_cubicPartialSum c K m'
        (mem_dyadicCube.mpr fun l ↦ dyadicEnumRep_mem_dyadicEnumCoset K (m' l))]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsub]
    have hzero : ∀ g ∈ dyadicCube K m',
        T.indicator (cubicPartialSum c (2 ^ K)) g = 0 := fun g hg ↦ by
      refine Set.indicator_of_notMem ?_ _
      rintro ⟨hg_Δ₁, _⟩
      exact hsub fun w hw ↦ by
        have hw_s₁ : w ∈ dyadicCubeAround s₁ g := mem_dyadicCubeAround.mpr fun l ↦
          CantorDyadicGroup.dyadicCoset_antitone (g l) hs₁K
            ((mem_dyadicCubeAround.mp ((dyadicCubeAround_eq_dyadicCube_of_mem hg).symm ▸ hw)) l)
        rwa [dyadicCubeAround_eq_dyadicCube_of_mem hg_Δ₁, dyadicCube_def] at hw_s₁
    rw [MeasureTheory.setIntegral_congr_fun (dyadicCube_measurableSet K m') hzero]; simp

/-- `Subsub:F-Tau-05` (Plotnikov 2007, Lemma 1): if `F` is closed and the Walsh series `c`
converges over cubes to `0` on `Fᶜ`, then `quasimeasureSupp (generatedQuasimeasure c) ⊆ F`. -/
theorem quasimeasureSupp_subset_of_isClosed {d : ℕ} {F : Set (DyadicVec d)} (hF : IsClosed F)
    {c : WalshSeries d} (hc : ∀ g ∉ F, ConvergesOverCubesTo c g 0) :
    quasimeasureSupp (generatedQuasimeasure c) ⊆ F := by
  classical
  by_contra hnot
  rw [Set.not_subset] at hnot
  obtain ⟨x, hx_supp, hx_nF⟩ := hnot
  obtain ⟨r₀, m₀, M, s₀, m₁, y, hΔ'_sub, hΔ₀_sub_Δ', ⟨hy_Δ₀, hy_supp⟩, hbound_Δ₀⟩ :=
    exists_subcube_norm_cubicPartialSum_le_one hF hc hx_supp hx_nF
  obtain ⟨s₁, _, m₂, hΔ₁_sub, hΔ₁_ne⟩ := exists_dyadicCube_subset_onCube_ne_zero hy_supp hy_Δ₀
  let K₀ := max M s₁
  let f : ℕ → DyadicVec d → ℂ := fun k ↦
    (dyadicCube s₁ m₂ ∩ {g : DyadicVec d |
      (dyadicCubeAround (k + K₀) g ∩
        quasimeasureSupp (generatedQuasimeasure c)).Nonempty}).indicator
      (cubicPartialSum c (2 ^ (k + K₀)))
  have hf_meas : ∀ k, AEStronglyMeasurable (f k) (dyadicVecHaar d) :=
    fun k ↦ truncatedPartialSum_aestronglyMeasurable c s₁ (k + K₀) m₂
  have hf_bound : ∀ k, ∀ᵐ g ∂(dyadicVecHaar d), ‖f k g‖ ≤ (1 : ℝ) := fun k ↦
    Filter.Eventually.of_forall fun g ↦ by
      dsimp only [f]
      by_cases hcond : g ∈ dyadicCube s₁ m₂ ∧
          (dyadicCubeAround (k + K₀) g ∩ quasimeasureSupp (generatedQuasimeasure c)).Nonempty
      · rw [Set.indicator_of_mem hcond]
        rcases hcond with ⟨hg_Δ₁, ⟨z, hz_around, hz_supp⟩⟩
        have hs₁K : s₁ ≤ k + K₀ := le_trans (le_max_right M s₁) (Nat.le_add_left K₀ k)
        have hz_Δ₁ : z ∈ dyadicCube s₁ m₂ := by
          have hz_s₁ : z ∈ dyadicCubeAround s₁ g := mem_dyadicCubeAround.mpr fun l ↦
            CantorDyadicGroup.dyadicCoset_antitone (g l) hs₁K
              ((mem_dyadicCubeAround.mp hz_around) l)
          rwa [dyadicCubeAround_eq_dyadicCube_of_mem hg_Δ₁] at hz_s₁
        have hS_eq : cubicPartialSum c (2 ^ (k + K₀)) g =
            cubicPartialSum c (2 ^ (k + K₀)) z := by
          simp only [cubicPartialSum_def, partialSum_def]
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          have hz_g : g ∈ dyadicCubeAround (k + K₀) z := mem_dyadicCubeAround.mpr fun l ↦ by
            rw [mem_dyadicCubeAround] at hz_around
            rw [CantorDyadicGroup.mem_dyadicCoset_iff]
            have hzl := CantorDyadicGroup.mem_dyadicCoset_iff.mp (hz_around l)
            exact fun i hi ↦ (hzl i hi).symm
          rw [walshVec_const_on_coset
            (fun l ↦ Finset.mem_range.mp (Fintype.mem_piFinset.mp hn l)) hz_g]
        rw [hS_eq]
        exact hbound_Δ₀ z ⟨hΔ₁_sub hz_Δ₁, hz_supp⟩ (k + K₀)
          (le_trans (le_max_left M s₁) (Nat.le_add_left K₀ k))
      · rw [Set.indicator_of_notMem hcond]; simp
  have hf_lim : ∀ g, Tendsto (fun k ↦ f k g) atTop (𝓝 (0 : ℂ)) := fun g ↦ by
    by_cases hg_Δ₁ : g ∈ dyadicCube s₁ m₂
    · by_cases hg_supp : g ∈ quasimeasureSupp (generatedQuasimeasure c)
      · have hsub := (convergesOverCubesTo_iff.mp
            (hc g (hΔ'_sub (hΔ₀_sub_Δ' (hΔ₁_sub hg_Δ₁))))).comp
          ((tendsto_pow_atTop_atTop_of_one_lt (by decide : (1 : ℕ) < 2)).comp
            (tendsto_add_atTop_nat K₀))
        have hev : ∀ k, f k g = cubicPartialSum c (2 ^ (k + K₀)) g := fun k ↦ by
          refine Set.indicator_of_mem ?_ _
          exact ⟨hg_Δ₁, ⟨g, mem_dyadicCubeAround.mpr fun l ↦
            CantorDyadicGroup.self_mem_dyadicCoset _ _, hg_supp⟩⟩
        simp_rw [hev]; exact hsub
      · obtain ⟨K₁, hK₁⟩ := exists_dyadicCubeAround_subset_of_isOpen
          (quasimeasureSupp_isClosed _).isOpen_compl hg_supp
        have hev : ∀ᶠ k in atTop, f k g = 0 := Filter.eventually_atTop.mpr ⟨K₁, fun k hk ↦ by
          refine Set.indicator_of_notMem ?_ _
          rintro ⟨_, ⟨z, hz_around, hz_supp⟩⟩
          exact hK₁ (mem_dyadicCubeAround.mpr fun l ↦ CantorDyadicGroup.dyadicCoset_antitone (g l)
            (by omega) ((mem_dyadicCubeAround.mp hz_around) l)) hz_supp⟩
        exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
    · have hzero : ∀ k, f k g = 0 := fun k ↦ by
        refine Set.indicator_of_notMem ?_ _
        exact fun h ↦ hg_Δ₁ h.1
      simp_rw [hzero]; exact tendsto_const_nhds
  have hf_int : ∀ k, ∫ g, f k g ∂(dyadicVecHaar d) = (generatedQuasimeasure c).onCube s₁ m₂ :=
    fun k ↦ integral_truncatedPartialSum_eq_onCube c
      (le_trans (le_max_right M s₁) (Nat.le_add_left K₀ k)) m₂
      (Integrable.of_bound (hf_meas k) 1 (hf_bound k))
  have hlim_int : Tendsto (fun k : ℕ ↦ ∫ g, f k g ∂(dyadicVecHaar d)) atTop (𝓝 (0 : ℂ)) := by
    have h0 : ∫ _ : DyadicVec d, (0 : ℂ) ∂(dyadicVecHaar d) = 0 := by simp
    rw [← h0]
    exact MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      hf_meas (integrable_const (1 : ℝ)) hf_bound (Filter.Eventually.of_forall hf_lim)
  simp_rw [hf_int] at hlim_int
  exact hΔ₁_ne (tendsto_const_nhds_iff.mp hlim_int)

/-! ### Lemma 4 (`lem-4`, `eq-lem-4`) and Lemma 5 (`lem-5`) -/

/-- General form of Lemma 4 (`lem-4`, `eq-lem-4`): if `f` is constant on rank-`K` dyadic cubes
and equals `1` on `supp τ ∩ dyadicBox k m`, then
`quasimeasureStepIntegral τ K ((dyadicBox k m).indicator f) = τ.toBox k m`. -/
theorem lem_4_of_const {d : ℕ} (τ : Quasimeasure d) {k : Fin d → ℕ} {K : ℕ} (hk : ∀ l, k l ≤ K)
    (m : ∀ l : Fin d, Fin (2 ^ (k l))) (f : DyadicVec d → ℂ)
    (hf_const : ∀ (m' : Fin d → Fin (2 ^ K)) {g : DyadicVec d}, g ∈ dyadicCube K m' →
      f g = f (fun l ↦ CantorDyadicGroup.dyadicEnumRep K (m' l)))
    (hf_one : ∀ g ∈ quasimeasureSupp τ ∩ dyadicBox k m, f g = 1) :
    quasimeasureStepIntegral τ K ((dyadicBox k m).indicator f) = τ.toBox k m := by
  classical
  rw [quasimeasureStepIntegral_def, Quasimeasure.toBox_eq_sum_ite_subcubes τ hk m]
  refine Finset.sum_congr rfl fun m' _ ↦ ?_
  rw [Set.indicator_apply, mem_dyadicBox_rep_iff_subset hk]
  split_ifs with hsub
  · by_cases hdisj : Disjoint (dyadicCube K m') (quasimeasureSupp τ)
    · rw [Quasimeasure.onCube_eq_zero_of_disjoint_supp hdisj, mul_zero]
    · obtain ⟨g, hg_cube, hg_supp⟩ := Set.not_disjoint_iff.mp hdisj
      rw [← hf_const m' hg_cube, hf_one g ⟨hg_supp, hsub hg_cube⟩, one_mul]
  · rw [zero_mul]

/-- Lemma 4 (`lem-4`, `eq-lem-4`) for multidimensional Walsh characters `walshVec N` on boxes. -/
theorem lem_4 {d : ℕ} (τ : Quasimeasure d) {k : Fin d → ℕ} {K : ℕ} (hk : ∀ l, k l ≤ K)
    (m : ∀ l : Fin d, Fin (2 ^ (k l))) {N : Fin d → ℕ} (hN : ∀ l : Fin d, N l < 2 ^ K)
    (hW : ∀ g ∈ quasimeasureSupp τ ∩ dyadicBox k m, walshVec N g = 1) :
    quasimeasureStepIntegral τ K ((dyadicBox k m).indicator (walshVec N)) = τ.toBox k m :=
  lem_4_of_const τ hk m (walshVec N) (fun m' _ hg ↦ walshVec_const_on_dyadicCube hN m' hg) hW

/-- Lemma 4 (`lem-4`, `eq-lem-4`) specialized to uniform rank-`k` dyadic cubes. -/
theorem lem_4_cube {d : ℕ} (τ : Quasimeasure d) {k K : ℕ} (hk : k ≤ K)
    (m : Fin d → Fin (2 ^ k)) {N : Fin d → ℕ} (hN : ∀ l : Fin d, N l < 2 ^ K)
    (hW : ∀ g ∈ quasimeasureSupp τ ∩ dyadicCube k m, walshVec N g = 1) :
    quasimeasureStepIntegral τ K ((dyadicCube k m).indicator (walshVec N)) = τ.onCube k m := by
  rw [dyadicCube_def, Quasimeasure.onCube_def]
  exact lem_4 τ (fun _ ↦ hk) m hN (by simpa [dyadicCube_def] using hW)

/-- Coordinate ranks of the split parallelepiped `Δ^* × Δ^{(k)}(ξ)` in Lemma 5 (`lem-5`). -/
def splitBoxRank {d m : ℕ} (e : Fin d ≃ Fin (d - m) ⊕ Fin m) (k₀ k : ℕ) (l : Fin d) : ℕ :=
  Sum.elim (fun _ : Fin (d - m) ↦ k₀) (fun _ : Fin m ↦ k) (e l)

theorem splitBoxRank_def {d m : ℕ} (e : Fin d ≃ Fin (d - m) ⊕ Fin m) (k₀ k : ℕ) (l : Fin d) :
    splitBoxRank e k₀ k l =
      Sum.elim (fun _ : Fin (d - m) ↦ k₀) (fun _ : Fin m ↦ k) (e l) := by
  unfold splitBoxRank; rfl

theorem splitBoxRank_of_inl {d m : ℕ} (e : Fin d ≃ Fin (d - m) ⊕ Fin m) {k₀ k : ℕ}
    {l : Fin d} {a : Fin (d - m)} (h : e l = .inl a) : splitBoxRank e k₀ k l = k₀ := by
  rw [splitBoxRank_def, h, Sum.elim_inl]

theorem splitBoxRank_of_inr {d m : ℕ} (e : Fin d ≃ Fin (d - m) ⊕ Fin m) {k₀ k : ℕ}
    {l : Fin d} {b : Fin m} (h : e l = .inr b) : splitBoxRank e k₀ k l = k := by
  rw [splitBoxRank_def, h, Sum.elim_inr]

private def splitBoxIdxFin {d m : ℕ} (e : Fin d ≃ Fin (d - m) ⊕ Fin m) {k₀ : ℕ}
    (m₀ : Fin d → Fin (2 ^ k₀)) (k : ℕ) (η : Fin m → Fin (2 ^ k)) (l : Fin d) :
    Fin (2 ^ (splitBoxRank e k₀ k l)) :=
  match h : e l with
  | .inl _ => ⟨(m₀ l).val, by rw [splitBoxRank_of_inl e h]; exact (m₀ l).isLt⟩
  | .inr b => ⟨(η b).val, by rw [splitBoxRank_of_inr e h]; exact (η b).isLt⟩

private theorem splitBoxIdxFin_val_inl {d m : ℕ} (e : Fin d ≃ Fin (d - m) ⊕ Fin m) {k₀ : ℕ}
    (m₀ : Fin d → Fin (2 ^ k₀)) (k : ℕ) (η : Fin m → Fin (2 ^ k)) {l : Fin d}
    {a : Fin (d - m)} (h : e l = .inl a) : (splitBoxIdxFin e m₀ k η l).val = (m₀ l).val := by
  dsimp only [splitBoxIdxFin]; split <;> simp_all

private theorem splitBoxIdxFin_val_inr {d m : ℕ} (e : Fin d ≃ Fin (d - m) ⊕ Fin m) {k₀ : ℕ}
    (m₀ : Fin d → Fin (2 ^ k₀)) (k : ℕ) (η : Fin m → Fin (2 ^ k)) {l : Fin d}
    {b : Fin m} (h : e l = .inr b) : (splitBoxIdxFin e m₀ k η l).val = (η b).val := by
  dsimp only [splitBoxIdxFin]; split <;> simp_all

/-- Coordinate indices of the split parallelepiped `Δ^* × Δ^{(k)}(ξ)` matching `m₀` on
`.inl` coordinates and the rank-`k` dyadic coset index of `ξ b` on `.inr b` coordinates. -/
noncomputable def splitBoxIdx {d m : ℕ} (e : Fin d ≃ Fin (d - m) ⊕ Fin m) {k₀ : ℕ}
    (m₀ : Fin d → Fin (2 ^ k₀)) (k : ℕ) (ξ : Fin m → CantorDyadicGroup) (l : Fin d) :
    Fin (2 ^ (splitBoxRank e k₀ k l)) :=
  splitBoxIdxFin e m₀ k (fun b ↦ dyadicCosetIdx k (ξ b)) l

theorem splitBoxIdx_def {d m : ℕ} (e : Fin d ≃ Fin (d - m) ⊕ Fin m) {k₀ : ℕ}
    (m₀ : Fin d → Fin (2 ^ k₀)) (k : ℕ) (ξ : Fin m → CantorDyadicGroup) (l : Fin d) :
    (splitBoxIdx e m₀ k ξ l).val =
      match e l with
      | .inl _ => (m₀ l).val
      | .inr b => (dyadicCosetIdx k (ξ b)).val := by
  dsimp only [splitBoxIdx]
  cases h : e l with
  | inl a => exact splitBoxIdxFin_val_inl e m₀ k _ h
  | inr b => exact splitBoxIdxFin_val_inr e m₀ k _ h

private theorem toBox_split_inr_succ {d m : ℕ} (τ : Quasimeasure d)
    (e : Fin d ≃ Fin (d - m) ⊕ Fin m) {k₀ : ℕ} (m₀ : Fin d → Fin (2 ^ k₀)) (r : ℕ)
    (η : Fin m → Fin (2 ^ (k₀ + r))) :
    τ.toBox (splitBoxRank e k₀ (k₀ + r)) (splitBoxIdxFin e m₀ (k₀ + r) η) =
      ∑ β : Fin m → Fin 2,
        τ.toBox (splitBoxRank e k₀ (k₀ + r + 1))
          (splitBoxIdxFin e m₀ (k₀ + r + 1) (fun b ↦ ⟨2 * (η b).val + (β b).val, by
            rw [pow_succ']; have hη := (η b).isLt; have hβ := (β b).isLt; omega⟩)) := by
  classical
  let K := k₀ + r + 1
  have hk_le : ∀ l, splitBoxRank e k₀ (k₀ + r) l ≤ K := fun l ↦ by
    cases h : e l with
    | inl a => rw [splitBoxRank_of_inl e h]; dsimp only [K]; omega
    | inr b => rw [splitBoxRank_of_inr e h]; dsimp only [K]; omega
  have hk1_le : ∀ l, splitBoxRank e k₀ (k₀ + r + 1) l ≤ K := fun l ↦ by
    cases h : e l with
    | inl a => rw [splitBoxRank_of_inl e h]; dsimp only [K]; omega
    | inr b => rw [splitBoxRank_of_inr e h]
  rw [Quasimeasure.toBox_eq_sum_ite_subcubes τ hk_le]
  simp_rw [Quasimeasure.toBox_eq_sum_ite_subcubes τ hk1_le]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m' _ ↦ ?_
  by_cases hm' : dyadicCube K m' ⊆
      dyadicBox (splitBoxRank e k₀ (k₀ + r)) (splitBoxIdxFin e m₀ (k₀ + r) η)
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hm' h]
    let β₀ : Fin m → Fin 2 := fun b ↦ ⟨(m' (e.symm (.inr b))).val % 2, Nat.mod_lt _ (by decide)⟩
    rw [Finset.sum_eq_single β₀]
    · symm; rw [ite_eq_left_iff]; intro hno; exfalso; apply hno
      rw [dyadicCube_subset_dyadicBox_iff] at hm' ⊢
      refine fun l ↦ ⟨hk1_le l, ?_⟩
      have hl := (hm' l).2
      cases h : e l with
      | inl a =>
        rw [splitBoxIdxFin_val_inl e m₀ _ _ h, splitBoxRank_of_inl e h] at hl ⊢; exact hl
      | inr b =>
        rw [splitBoxIdxFin_val_inr e m₀ _ _ h, splitBoxRank_of_inr e h] at hl
        rw [splitBoxIdxFin_val_inr e m₀ _ _ h, splitBoxRank_of_inr e h]
        have hl_eq : l = e.symm (.inr b) := e.eq_symm_apply.mpr h
        rw [Nat.sub_self, pow_zero, Nat.div_one]
        rw [show K - (k₀ + r) = 1 by dsimp only [K]; omega, pow_one] at hl
        dsimp only [β₀]; rw [← hl_eq]; omega
    · intro β _ hβ
      rw [ite_eq_right_iff]; intro hsub; exfalso; apply hβ
      ext b
      have hb := (dyadicCube_subset_dyadicBox_iff.mp hsub (e.symm (.inr b))).2
      rw [splitBoxIdxFin_val_inr e m₀ _ _ (e.apply_symm_apply (.inr b)),
        splitBoxRank_of_inr e (e.apply_symm_apply (.inr b)),
        Nat.sub_self, pow_zero, Nat.div_one] at hb
      simp only [β₀, hb, Nat.mul_add_mod_self_left]
      exact (Nat.mod_eq_of_lt (β b).isLt).symm
    · intro h; exact absurd (Finset.mem_univ β₀) h
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm']
    refine (Finset.sum_eq_zero fun β _ ↦ ite_eq_right_iff.mpr fun hsub ↦ absurd ?_ hm').symm
    rw [dyadicCube_subset_dyadicBox_iff] at hsub ⊢
    refine fun l ↦ ⟨hk_le l, ?_⟩
    have hl := (hsub l).2
    cases h : e l with
    | inl a =>
      rw [splitBoxIdxFin_val_inl e m₀ _ _ h, splitBoxRank_of_inl e h] at hl ⊢; exact hl
    | inr b =>
      rw [splitBoxIdxFin_val_inr e m₀ _ _ h, splitBoxRank_of_inr e h] at hl
      rw [splitBoxIdxFin_val_inr e m₀ _ _ h, splitBoxRank_of_inr e h]
      rw [Nat.sub_self, pow_zero, Nat.div_one] at hl
      rw [show K - (k₀ + r) = 1 by dsimp only [K]; omega, pow_one, hl]
      have hβ := (β b).isLt; dsimp; omega

/-- Lemma 5 (`lem-5`, weak inequality): for any `τ : Quasimeasure d`, rank `k₀`, and cube `m₀`,
there exists `ξ : Fin m → CantorDyadicGroup` such that for all `k ≥ k₀`,
`(τ.onCube k₀ m₀).re / 2^{m(k - k₀)} ≤ (τ.toBox kBox mBox).re ≤ ‖τ.toBox kBox mBox‖`. -/
theorem lem_5 {d m : ℕ} (e : Fin d ≃ Fin (d - m) ⊕ Fin m) (τ : Quasimeasure d)
    (k₀ : ℕ) (m₀ : Fin d → Fin (2 ^ k₀)) :
    ∃ ξ : Fin m → CantorDyadicGroup, ∀ k ≥ k₀,
      (τ.onCube k₀ m₀).re / (2 : ℝ) ^ (m * (k - k₀)) ≤
        (τ.toBox (splitBoxRank e k₀ k) (splitBoxIdx e m₀ k ξ)).re ∧
      (τ.onCube k₀ m₀).re / (2 : ℝ) ^ (m * (k - k₀)) ≤
        ‖τ.toBox (splitBoxRank e k₀ k) (splitBoxIdx e m₀ k ξ)‖ := by
  let C := (τ.onCube k₀ m₀).re
  let State (r : ℕ) := {η : Fin m → Fin (2 ^ (k₀ + r)) //
    C / (2 : ℝ) ^ (m * r) ≤
      (τ.toBox (splitBoxRank e k₀ (k₀ + r)) (splitBoxIdxFin e m₀ (k₀ + r) η)).re}
  let base : State 0 := ⟨fun b ↦ m₀ (e.symm (.inr b)), by
    have hrank : splitBoxRank e k₀ (k₀ + 0) = fun _ ↦ k₀ := by
      ext l; rw [splitBoxRank_def]; cases e l <;> simp
    rw [toBox_eq_onCube_of_rank_eq τ hrank _ m₀ fun l ↦ by
      cases h : e l with
      | inl a => exact splitBoxIdxFin_val_inl e m₀ _ _ h
      | inr b => rw [splitBoxIdxFin_val_inr e m₀ _ _ h, (e.eq_symm_apply.mpr h).symm]]
    simp [C]⟩
  let step : ∀ r (s : State r), {s' : State (r + 1) //
      ∀ b : Fin m, (s'.1 b).val / 2 = (s.1 b).val} := fun r s ↦ by
    have hsum :
        (τ.toBox (splitBoxRank e k₀ (k₀ + r)) (splitBoxIdxFin e m₀ (k₀ + r) s.1)).re =
          ∑ β : Fin m → Fin 2,
            (τ.toBox (splitBoxRank e k₀ (k₀ + r + 1))
              (splitBoxIdxFin e m₀ (k₀ + r + 1) (fun b ↦ ⟨2 * (s.1 b).val + (β b).val, by
                rw [pow_succ']; have hη := (s.1 b).isLt; have hβ := (β b).isLt; omega⟩))).re := by
      rw [toBox_split_inr_succ τ e m₀ r s.1, Complex.re_sum]
    have hex : ∃ β : Fin m → Fin 2, C / (2 : ℝ) ^ (m * (r + 1)) ≤
        (τ.toBox (splitBoxRank e k₀ (k₀ + r + 1))
          (splitBoxIdxFin e m₀ (k₀ + r + 1) (fun b ↦ ⟨2 * (s.1 b).val + (β b).val, by
            rw [pow_succ']; have hη := (s.1 b).isLt; have hβ := (β b).isLt; omega⟩))).re := by
      by_contra hno; push Not at hno
      have hsum_lt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun β _ ↦ hno β
      rw [← hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fun, nsmul_eq_mul] at hsum_lt
      simp only [Fintype.card_fin] at hsum_lt
      have hcast : ((2 ^ m : ℕ) : ℝ) = (2 : ℝ) ^ m := by push_cast; rfl
      have hcalc : (2 : ℝ) ^ m * (C / (2 : ℝ) ^ (m * (r + 1))) = C / (2 : ℝ) ^ (m * r) := by
        rw [mul_add, mul_one, pow_add]; field_simp
      rw [hcast, hcalc] at hsum_lt
      exact not_lt_of_ge s.2 hsum_lt
    let β := Classical.choose hex
    refine ⟨⟨fun b ↦ ⟨2 * (s.1 b).val + (β b).val, by
      rw [← add_assoc, pow_succ']; have hη := (s.1 b).isLt; have hβb := (β b).isLt; omega⟩,
      Classical.choose_spec hex⟩, fun b ↦ ?_⟩
    have hβb := (β b).isLt; dsimp; omega
  let seq : ∀ r : ℕ, State r := Nat.rec base fun r s ↦ (step r s).1
  have hη_div : ∀ r : ℕ, ∀ b : Fin m, ((seq (r + 1)).1 b).val / 2 = ((seq r).1 b).val :=
    fun r b ↦ (step r (seq r)).2 b
  have hξ_ex : ∀ b : Fin m, ∃ x : CantorDyadicGroup,
      ∀ r : ℕ, x ∈ CantorDyadicGroup.dyadicEnumCoset (k₀ + r) ((seq r).1 b) := fun b ↦ by
    have hne := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun r ↦ CantorDyadicGroup.dyadicEnumCoset (k₀ + r) ((seq r).1 b))
      (fun r ↦ dyadicEnumCoset_subset_iff.mpr ⟨Nat.le_succ _, by
        rw [show k₀ + (r + 1) - (k₀ + r) = 1 by omega, pow_one]; exact hη_div r b⟩)
      (fun r ↦ ⟨_, dyadicEnumRep_mem_dyadicEnumCoset _ _⟩)
      (by rw [CantorDyadicGroup.dyadicEnumCoset_eq_dyadicCoset]
          exact (CantorDyadicGroup.isClosed_dyadicCoset _ _).isCompact)
      (fun r ↦ by rw [CantorDyadicGroup.dyadicEnumCoset_eq_dyadicCoset]
                  exact CantorDyadicGroup.isClosed_dyadicCoset _ _)
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, fun r ↦ Set.mem_iInter.mp hx r⟩
  let ξ : Fin m → CantorDyadicGroup := fun b ↦ Classical.choose (hξ_ex b)
  refine ⟨ξ, fun k hk ↦ ?_⟩
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hcoset_eq : ∀ b : Fin m, dyadicCosetIdx (k₀ + r) (ξ b) = (seq r).1 b := fun b ↦ by
    rw [dyadicCosetIdx_eq_iff]
    exact Classical.choose_spec (hξ_ex b) r
  have hbox_eq :
      τ.toBox (splitBoxRank e k₀ (k₀ + r)) (splitBoxIdx e m₀ (k₀ + r) ξ) =
        τ.toBox (splitBoxRank e k₀ (k₀ + r)) (splitBoxIdxFin e m₀ (k₀ + r) (seq r).1) := by
    congr 1; ext l
    cases h : e l with
    | inl a => rw [splitBoxIdx_def, h, splitBoxIdxFin_val_inl e m₀ _ _ h]
    | inr b =>
      rw [splitBoxIdx_def, h, splitBoxIdxFin_val_inr e m₀ _ _ h]
      dsimp only
      rw [hcoset_eq b]
  have hre : C / (2 : ℝ) ^ (m * (k₀ + r - k₀)) ≤
      (τ.toBox (splitBoxRank e k₀ (k₀ + r)) (splitBoxIdx e m₀ (k₀ + r) ξ)).re := by
    rw [Nat.add_sub_cancel_left, hbox_eq]; exact (seq r).2
  exact ⟨hre, hre.trans (Complex.re_le_norm _)⟩

/-- Counterexample showing strict inequality `>` in Lemma 5 (`lem-5`) fails for the Haar
quasimeasure `c₀ = 1`, `cₙ = 0` (`n ≠ 0`) when `d = 2, m = 1, k₀ = 0`. -/
theorem lem_5_strict_counterexample :
    let d := 2
    let m := 1
    let e : Fin d ≃ Fin (d - m) ⊕ Fin m :=
      { toFun := fun i ↦ if i.val = 0 then .inl ⟨0, by decide⟩ else .inr ⟨0, by decide⟩
        invFun := fun s ↦ match s with | .inl _ => ⟨0, by decide⟩ | .inr _ => ⟨1, by decide⟩
        left_inv := fun i ↦ by fin_cases i <;> rfl
        right_inv := fun s ↦ by rcases s with a | b <;> [fin_cases a; fin_cases b] <;> rfl }
    let c : WalshSeries d := fun n ↦ if n = 0 then 1 else 0
    let τ := generatedQuasimeasure c
    let m₀ : Fin d → Fin (2 ^ 0) := fun _ ↦ 0
    (0 : ℝ) < (τ.onCube 0 m₀).re ∧
      ∀ (ξ : Fin m → CantorDyadicGroup) (k : ℕ), 1 ≤ k →
        (τ.toBox (splitBoxRank e 0 k) (splitBoxIdx e m₀ k ξ)).re = (2 : ℝ)⁻¹ ^ k ∧
          ¬ ((τ.onCube 0 m₀).re / (2 : ℝ) ^ (m * (k - 0)) <
            (τ.toBox (splitBoxRank e 0 k) (splitBoxIdx e m₀ k ξ)).re) := by
  intro d m e c τ m₀
  have h0 : τ.onCube 0 m₀ = 1 := by
    rw [generatedQuasimeasure_onCube]
    have hzero_mem : (0 : Fin 2 → ℕ) ∈ Fintype.piFinset (fun _ : Fin 2 ↦ Finset.range (2 ^ 0)) :=
      Fintype.mem_piFinset.mpr fun _ ↦ Finset.mem_range.mpr Nat.zero_lt_one
    rw [Finset.sum_eq_single (0 : Fin 2 → ℕ) (fun n _ hn ↦ by simp [c, hn])
      (fun h ↦ absurd hzero_mem h)]
    simp [c, walshVec_def]
  have h0_re : (τ.onCube 0 m₀).re = 1 := by rw [h0]; simp
  refine ⟨by rw [h0_re]; norm_num, fun ξ k _ ↦ ?_⟩
  have hk_box : τ.toBox (splitBoxRank e 0 k) (splitBoxIdx e m₀ k ξ) = (2 : ℂ)⁻¹ ^ k := by
    rw [generatedQuasimeasure_toBox]
    have hprod : (∏ l : Fin 2, (2 : ℂ)⁻¹ ^ splitBoxRank e 0 k l) = (2 : ℂ)⁻¹ ^ k := by
      rw [Fin.prod_univ_two,
        splitBoxRank_of_inl e (show e 0 = .inl ⟨0, by decide⟩ from rfl),
        splitBoxRank_of_inr e (show e 1 = .inr ⟨0, by decide⟩ from rfl)]
      simp
    have hzero_mem : (0 : Fin 2 → ℕ) ∈
        Fintype.piFinset (fun l ↦ Finset.range (2 ^ splitBoxRank e 0 k l)) :=
      Fintype.mem_piFinset.mpr fun _ ↦ Finset.mem_range.mpr (pow_pos (by decide) _)
    rw [Finset.sum_eq_single (0 : Fin 2 → ℕ) (fun n _ hn ↦ by simp [c, hn])
      (fun h ↦ absurd hzero_mem h), hprod]
    simp [c, walshVec_def]
  have h2 : ((2 : ℝ) : ℂ) = 2 := by norm_num
  have hre : (τ.toBox (splitBoxRank e 0 k) (splitBoxIdx e m₀ k ξ)).re = (2 : ℝ)⁻¹ ^ k := by
    rw [hk_box, ← h2, ← Complex.ofReal_inv, ← Complex.ofReal_pow, Complex.ofReal_re]
  refine ⟨hre, ?_⟩
  rw [hre, h0_re, Nat.sub_zero, one_mul, one_div, inv_pow, not_lt]

/-! ### Uniqueness set invariance lemmas -/

theorem IsCubeUniquenessSet.subset {d : ℕ} {E₁ E₂ : Set (DyadicVec d)} (hsub : E₁ ⊆ E₂)
    (hE₂ : IsCubeUniquenessSet E₂) : IsCubeUniquenessSet E₁ := by
  rw [isCubeUniquenessSet_iff] at hE₂ ⊢
  exact fun c hc ↦ hE₂ c fun g hg ↦ hc g fun hg₁ ↦ hg (hsub hg₁)

theorem IsCubeUniquenessSet.dyadicSetCoset {d : ℕ} {E : Set (DyadicVec d)}
    (hE : IsCubeUniquenessSet E) (x : DyadicVec d) :
    IsCubeUniquenessSet (Papers.arxiv_2603_00747.dyadicSetCoset E x) := by
  rw [isCubeUniquenessSet_iff] at hE ⊢
  intro c hc n
  let c' : WalshSeries d := fun m ↦ c m * walshVec m x
  have hconv : ∀ g ∉ E, ConvergesOverCubesTo c' g 0 := fun g hg ↦ by
    rw [convergesOverCubesTo_iff]
    have hsum : ∀ N : ℕ, cubicPartialSum c' N g = cubicPartialSum c N (g + x) := fun N ↦ by
      simp only [cubicPartialSum_def, partialSum_def]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      dsimp only [c']; rw [mul_assoc, ← walshVec_add, add_comm x g]
    simp_rw [hsum]
    have hgx : g + x ∉ Papers.arxiv_2603_00747.dyadicSetCoset E x := by
      rwa [mem_dyadicSetCoset, add_assoc, dyadicVec_add_self, add_zero]
    exact convergesOverCubesTo_iff.mp (hc (g + x) hgx)
  have h0 : c' n = 0 := hE c' hconv n
  have hmul : (c n * walshVec n x) * walshVec n x = 0 := by
    change c' n * walshVec n x = 0; rw [h0, zero_mul]
  rwa [mul_assoc, walshVec_mul_self, mul_one] at hmul

theorem IsCubeUniquenessSet.comp_equiv {d : ℕ} (σ : Fin d ≃ Fin d) {E : Set (DyadicVec d)}
    (hE : IsCubeUniquenessSet E) :
    IsCubeUniquenessSet ((fun g l ↦ g (σ l)) ⁻¹' E) := by
  rw [isCubeUniquenessSet_iff] at hE ⊢
  intro c hc n
  let c' : WalshSeries d := fun m ↦ c (fun l ↦ m (σ.symm l))
  have hconv : ∀ y ∉ E, ConvergesOverCubesTo c' y 0 := fun y hy ↦ by
    rw [convergesOverCubesTo_iff]
    let g : DyadicVec d := fun l ↦ y (σ.symm l)
    have hsum : ∀ N : ℕ, cubicPartialSum c' N y = cubicPartialSum c N g := fun N ↦ by
      simp only [cubicPartialSum_def, partialSum_def]
      refine Finset.sum_bij (fun m _ l ↦ m (σ.symm l))
        (fun m hm ↦ Fintype.mem_piFinset.mpr fun l ↦ Fintype.mem_piFinset.mp hm (σ.symm l))
        (fun m₁ _ m₂ _ hmeq ↦ funext fun l ↦ by simpa using congrArg (fun φ ↦ φ (σ l)) hmeq)
        (fun m' hm' ↦ ⟨fun l ↦ m' (σ l),
          Fintype.mem_piFinset.mpr fun l ↦ Fintype.mem_piFinset.mp hm' (σ l),
          funext fun l ↦ by simp⟩)
        (fun m _ ↦ by
          dsimp only [c', g]; congr 1; simp only [walshVec_def]
          exact (Fintype.prod_equiv σ.symm _ _ fun _ ↦ rfl).symm)
    simp_rw [hsum]
    exact convergesOverCubesTo_iff.mp (hc g (by simpa [g] using hy))
  simpa [c'] using hE c' hconv (fun l ↦ n (σ l))

end Papers.arxiv_2603_00747

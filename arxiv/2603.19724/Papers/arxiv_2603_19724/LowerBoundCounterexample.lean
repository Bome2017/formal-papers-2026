module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengyuan Deng, Jie Gao, Kevin Lu, Feng
   Luo, Cheng Xin, "Locality Sensitive Hashing in Hyperbolic Space", arXiv:2603.19724v1,
   https://arxiv.org/abs/2603.19724v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_19724.Defs
public import Papers.arxiv_2603_19724.DimReduction
public import Papers.arxiv_2603_19724.Hyperbolic2D
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Order.Zorn
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Papers.arxiv_2603_19724.HalfSpaceGeom
import Papers.arxiv_2603_19724.HyperbolicHighDim
import Papers.arxiv_2603_19724.LowerBound

/-!
# Tiny-`p₂` Counterexample for Theorem `thm:lsh-lb` and Non-Vacuity Witnesses

Demonstrates that Theorem `thm:lsh-lb` (`main.tex:397`) requires a non-tiny-`p₂` lower bound (from
O'Donnell–Wu–Zhou 2014 Theorem 5.2): without it, for every dimension `d ≥ 1`, approximation factor
`c > 1`, radius `r > 0`, and target `ε > 0`, there exists a valid `(r, c * r, p₁, p₂)`-sensitive
LSH family on ALL of `HyperbolicHalfSpace (d - 1)` (`ℍ^d`) achieving `ρ(p₁, p₂) < ε`. Also provides
concrete intended-domain non-vacuity witnesses for all headline theorems of the paper.

## Main results

* `Papers.arxiv_2603_19724.exists_global_lsh_with_p2`: global finite-seed LSH family on all of
  `HyperbolicHalfSpace m` parameterized by any `η ∈ (0, 1)`, achieving `p₂ = η` and
  `p₁ = η + (1 - η) / (M + 2)`.
* `Papers.arxiv_2603_19724.lsh_lower_bound_counterexample_tiny_p2`: counterexample disproving the
  unguarded statement of Theorem `thm:lsh-lb` (`main.tex:397`), achieving `lshRho p₁ p₂ < ε` for
  arbitrary `ε > 0` on all of `ℍ^d`.
* Concrete ground non-vacuity witnesses (`witness_poincareDisk2_near_and_far`,
  `witness_anns_on_hyperbolic_2d`, `witness_anns_of_lsh`, `witness_lsh_ub_general_d`,
  `witness_hyperbolic_dim_reduction`, `witness_johnson_lindenstrauss_hyperbolic`,
  `witness_lsh_lower_bound_nonvacuous`, `witness_lsh_lower_bound_hyperbolic_tendsto`).
-/

public section

namespace Papers.arxiv_2603_19724

open MeasureTheory Real Set Metric Finset
open scoped BigOperators ENNReal

/-! ### Uniform Packing, Maximal Separated Net, and Greedy Coloring on `ℍ^{m+1}` -/

/-- Uniform packing bound on `HyperbolicHalfSpace m`: every `δ`-separated finite subset of any
closed hyperbolic ball of radius `R` has cardinality at most a constant `M` independent of the
ball center (by transitivity of the similarity isometries and compactness of balls around
`basepoint m`). -/
private theorem exists_uniform_packing_bound {m : ℕ} {δ R : ℝ} (hδ : 0 < δ) :
    ∃ M : ℕ, ∀ (x : HyperbolicHalfSpace m) (S : Finset (HyperbolicHalfSpace m)),
      (∀ a ∈ S, a ∈ closedBall x R) →
      (∀ a ∈ S, ∀ b ∈ S, a ≠ b → δ ≤ dist a b) → S.card ≤ M := by
  classical
  obtain ⟨T, -, hTfin, hTcov⟩ := Metric.finite_approx_of_totallyBounded
    (isCompact_closedBall_basepoint (m := m) R).totallyBounded (δ / 2) (half_pos hδ)
  refine ⟨hTfin.toFinset.card, fun x S hSB hSsep => ?_⟩
  obtain ⟨g, hg⟩ := HyperbolicHalfSpace.exists_isometry_to_basepoint x
  have hcov_pt (a : HyperbolicHalfSpace m) (ha : a ∈ S) :
      ∃ t ∈ hTfin.toFinset, dist (g a) t < δ / 2 := by
    have hga : g a ∈ closedBall (HyperbolicHalfSpace.basepoint m) R := by
      rw [mem_closedBall, ← hg, g.dist_eq]
      exact mem_closedBall.mp (hSB a ha)
    have hmem := hTcov hga
    simp only [Set.mem_iUnion, exists_prop] at hmem
    obtain ⟨t, htT, hgt⟩ := hmem
    exact ⟨t, hTfin.mem_toFinset.mpr htT, mem_ball.mp hgt⟩
  let f : HyperbolicHalfSpace m → HyperbolicHalfSpace m := fun a =>
    if ha : a ∈ S then (hcov_pt a ha).choose else HyperbolicHalfSpace.basepoint m
  refine Finset.card_le_card_of_injOn f (fun a ha => ?_) (fun a ha b hb hab => ?_)
  · have ha' : a ∈ S := Finset.mem_coe.mp ha
    simp only [f, ha', ↓reduceDIte, Finset.mem_coe]
    exact (hcov_pt a ha').choose_spec.1
  · by_contra hne
    have ha' : a ∈ S := Finset.mem_coe.mp ha
    have hb' : b ∈ S := Finset.mem_coe.mp hb
    have hda : dist (g a) (f a) < δ / 2 := by
      simp only [f, ha', ↓reduceDIte]
      exact (hcov_pt a ha').choose_spec.2
    have hdb : dist (g b) (f b) < δ / 2 := by
      simp only [f, hb', ↓reduceDIte]
      exact (hcov_pt b hb').choose_spec.2
    rw [← hab] at hdb
    have htri := dist_triangle (g a) (f a) (g b)
    rw [g.dist_eq, dist_comm (f a) (g b)] at htri
    have hsep := hSsep a ha' b hb' hne
    linarith

/-- Existence of a maximal `δ`-separated net `C ⊆ HyperbolicHalfSpace m` (Zorn's lemma). -/
private theorem exists_maximal_separated_net {m : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : Set (HyperbolicHalfSpace m),
      (∀ a ∈ C, ∀ b ∈ C, a ≠ b → δ ≤ dist a b) ∧
      (∀ x : HyperbolicHalfSpace m, ∃ a ∈ C, dist x a < δ) := by
  let 𝒮 : Set (Set (HyperbolicHalfSpace m)) :=
    {S | ∀ a ∈ S, ∀ b ∈ S, a ≠ b → δ ≤ dist a b}
  have hchain : ∀ c ⊆ 𝒮, IsChain (· ⊆ ·) c → ∃ ub ∈ 𝒮, ∀ s ∈ c, s ⊆ ub := by
    intro c hcS hc_chain
    refine ⟨⋃₀ c, ?_, fun s hs => Set.subset_sUnion_of_mem hs⟩
    intro a ha b hb hne
    obtain ⟨S₁, hS₁c, ha₁⟩ := Set.mem_sUnion.mp ha
    obtain ⟨S₂, hS₂c, hb₂⟩ := Set.mem_sUnion.mp hb
    rcases hc_chain.total hS₁c hS₂c with h12 | h21
    · exact hcS hS₂c a (h12 ha₁) b hb₂ hne
    · exact hcS hS₁c a ha₁ b (h21 hb₂) hne
  obtain ⟨C, hC_mem, hC_max⟩ := zorn_subset 𝒮 hchain
  refine ⟨C, hC_mem, fun x => ?_⟩
  by_contra hno
  push Not at hno
  have hins : insert x C ∈ 𝒮 := by
    intro a ha b hb hne
    rcases Set.mem_insert_iff.mp ha with rfl | haC <;>
      rcases Set.mem_insert_iff.mp hb with rfl | hbC
    · exact absurd rfl hne
    · exact hno b hbC
    · rw [dist_comm]; exact hno a haC
    · exact hC_mem a haC b hbC hne
  have hsub : insert x C ⊆ C := hC_max hins (Set.subset_insert x C)
  have hxC : x ∈ C := hsub (Set.mem_insert x C)
  have h0 := hno x hxC
  rw [dist_self] at h0
  linarith

/-- Every `δ`-separated subset of `HyperbolicHalfSpace m` (`δ > 0`) is countable (countable union
of finite intersections with closed balls `closedBall (basepoint m) n`). -/
private theorem countable_of_separated {m : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {C : Set (HyperbolicHalfSpace m)} (hsep : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → δ ≤ dist a b) :
    C.Countable := by
  classical
  have hcov : C ⊆ ⋃ n : ℕ, (C ∩ closedBall (HyperbolicHalfSpace.basepoint m) (n : ℝ)) := by
    intro a ha
    refine Set.mem_iUnion.mpr ⟨⌈dist a (HyperbolicHalfSpace.basepoint m)⌉₊, ha, ?_⟩
    exact mem_closedBall.mpr (Nat.le_ceil _)
  refine (Set.countable_iUnion fun n => ?_).mono hcov
  obtain ⟨T, -, hTfin, hTcov⟩ := Metric.finite_approx_of_totallyBounded
    (isCompact_closedBall_basepoint (m := m) (n : ℝ)).totallyBounded (δ / 2) (half_pos hδ)
  have hcov_pt (a : ↥(C ∩ closedBall (HyperbolicHalfSpace.basepoint m) (n : ℝ))) :
      ∃ t : ↥T, dist a.1 t.1 < δ / 2 := by
    have hmem := hTcov a.2.2
    simp only [Set.mem_iUnion, exists_prop] at hmem
    obtain ⟨t, htT, hat⟩ := hmem
    exact ⟨⟨t, htT⟩, mem_ball.mp hat⟩
  let f : ↥(C ∩ closedBall (HyperbolicHalfSpace.basepoint m) (n : ℝ)) → ↥T :=
    fun a => (hcov_pt a).choose
  have hfinj : Function.Injective f := by
    intro a b hab
    by_contra hne
    have hval_ne : a.1 ≠ b.1 := fun h => hne (Subtype.ext h)
    have hda : dist a.1 (f a).1 < δ / 2 := (hcov_pt a).choose_spec
    have hdb : dist b.1 (f b).1 < δ / 2 := (hcov_pt b).choose_spec
    rw [← hab] at hdb
    have htri := dist_triangle a.1 (f a).1 b.1
    rw [dist_comm (f a).1 b.1] at htri
    linarith [hsep a.1 a.2.1 b.1 b.2.1 hval_ne]
  have : Finite ↥T := hTfin.to_subtype
  have : Finite ↥(C ∩ closedBall (HyperbolicHalfSpace.basepoint m) (n : ℝ)) :=
    Finite.of_injective f hfinj
  exact Set.toFinite _ |>.countable

/-- Greedy `(M + 2)`-coloring of any `δ`-separated net `C ⊆ HyperbolicHalfSpace m` for distance
threshold `R_adj`: distinct net points within distance `≤ R_adj` receive distinct colors in
`Fin (M + 2)`. -/
private theorem exists_proper_coloring_net {m : ℕ} {δ R_adj : ℝ} (hδ : 0 < δ)
    {C : Set (HyperbolicHalfSpace m)} (hsep : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → δ ≤ dist a b) :
    ∃ (M : ℕ) (idx : ↥C → ℕ) (color : ↥C → Fin (M + 2)),
      Function.Injective idx ∧
      ∀ a b : ↥C, a ≠ b → dist a.1 b.1 ≤ R_adj → color a ≠ color b := by
  classical
  obtain ⟨M, hM⟩ := exists_uniform_packing_bound (m := m) (R := R_adj) hδ
  have hC_cnt : Countable ↥C := (countable_of_separated hδ hsep).to_subtype
  obtain ⟨idx, hidx⟩ := Countable.exists_injective_nat ↥C
  let step : ∀ (k : ℕ), (∀ j < k, Fin (M + 2)) → Fin (M + 2) := fun k rec =>
    if hk : ∃ a : ↥C, idx a = k then
      let a := hk.choose
      let nbrs : Finset ℕ := (Finset.range k).filter
        (fun j => ∃ b : ↥C, idx b = j ∧ b ≠ a ∧ dist a.1 b.1 ≤ R_adj)
      let used : Finset (Fin (M + 2)) :=
        nbrs.attach.image (fun j => rec j.1 (Finset.mem_range.mp (Finset.mem_filter.mp j.2).1))
      if hne : (Finset.univ \ used).Nonempty then hne.choose else 0
    else 0
  let colNat : ℕ → Fin (M + 2) := Nat.lt_wfRel.wf.fix step
  have hcol_eq (k : ℕ) : colNat k = step k (fun j _ => colNat j) :=
    WellFounded.fix_eq Nat.lt_wfRel.wf step k
  refine ⟨M, idx, fun a => colNat (idx a), hidx, fun a b hab hdist => ?_⟩
  have hne_idx : idx a ≠ idx b := fun h => hab (hidx h)
  -- If `idx u < idx v`, `u ≠ v`, and `dist u.1 v.1 ≤ R_adj`, then `colNat (idx u) ≠ colNat (idx v)`
  have hord (u v : ↥C) (huv : u ≠ v) (hduv : dist u.1 v.1 ≤ R_adj) (hlt : idx u < idx v) :
      colNat (idx u) ≠ colNat (idx v) := by
    have hk : ∃ x : ↥C, idx x = idx v := ⟨v, rfl⟩
    have hch : hk.choose = v := hidx hk.choose_spec
    let nbrs : Finset ℕ := (Finset.range (idx v)).filter
      (fun j => ∃ w : ↥C, idx w = j ∧ w ≠ hk.choose ∧ dist hk.choose.1 w.1 ≤ R_adj)
    let used : Finset (Fin (M + 2)) :=
      nbrs.attach.image (fun j => colNat j.1)
    have hnbrs_le : nbrs.card ≤ M := by
      let pt : ℕ → HyperbolicHalfSpace m := fun j =>
        if hj : ∃ w : ↥C, idx w = j ∧ w ≠ hk.choose ∧ dist hk.choose.1 w.1 ≤ R_adj then
          hj.choose.1
        else HyperbolicHalfSpace.basepoint m
      let S : Finset (HyperbolicHalfSpace m) := nbrs.image pt
      have hinj : Set.InjOn pt (nbrs : Set ℕ) := by
        intro j₁ hj₁ j₂ hj₂ hpeq
        have h1 := (Finset.mem_filter.mp hj₁).2
        have h2 := (Finset.mem_filter.mp hj₂).2
        simp only [pt, h1, h2, ↓reduceDIte] at hpeq
        have hsub : h1.choose = h2.choose := Subtype.ext hpeq
        rw [← h1.choose_spec.1, ← h2.choose_spec.1, hsub]
      have hcard_eq : S.card = nbrs.card := Finset.card_image_of_injOn hinj
      have hSB : ∀ y ∈ S, y ∈ closedBall hk.choose.1 R_adj := by
        intro y hy
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
        have h1 := (Finset.mem_filter.mp hj).2
        simp only [pt, h1, ↓reduceDIte, mem_closedBall]
        rw [dist_comm]
        exact h1.choose_spec.2.2
      have hSsep : ∀ y₁ ∈ S, ∀ y₂ ∈ S, y₁ ≠ y₂ → δ ≤ dist y₁ y₂ := by
        intro y₁ hy₁ y₂ hy₂ hne12
        obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_image.mp hy₁
        obtain ⟨j₂, hj₂, rfl⟩ := Finset.mem_image.mp hy₂
        have h1 := (Finset.mem_filter.mp hj₁).2
        have h2 := (Finset.mem_filter.mp hj₂).2
        simp only [pt, h1, h2, ↓reduceDIte] at hne12 ⊢
        exact hsep _ h1.choose.2 _ h2.choose.2 hne12
      rw [← hcard_eq]
      exact hM hk.choose.1 S hSB hSsep
    have hused_lt : used.card < (Finset.univ : Finset (Fin (M + 2))).card := by
      have h1 : used.card ≤ nbrs.attach.card := Finset.card_image_le
      rw [Finset.card_attach] at h1
      rw [Finset.card_univ, Fintype.card_fin]
      omega
    have hne_sdiff : (Finset.univ \ used).Nonempty := by
      rw [← Finset.card_pos]
      have hsub : used ⊆ Finset.univ := Finset.subset_univ _
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
      omega
    have hcol_v : colNat (idx v) = hne_sdiff.choose := by
      rw [hcol_eq]
      dsimp only [step]
      simp only [hk, ↓reduceDIte]
      split_ifs with hne
      · rfl
      · exact absurd hne_sdiff hne
    have hnot_mem : colNat (idx v) ∉ used := by
      rw [hcol_v]
      exact (Finset.mem_sdiff.mp hne_sdiff.choose_spec).2
    have hu_nbr : idx u ∈ nbrs := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, ⟨u, rfl, ?_, ?_⟩⟩
      · rwa [hch]
      · rw [hch, dist_comm]; exact hduv
    have hu_used : colNat (idx u) ∈ used :=
      Finset.mem_image.mpr ⟨⟨idx u, hu_nbr⟩, Finset.mem_attach _ _, rfl⟩
    intro heq
    exact hnot_mem (heq ▸ hu_used)
  rcases lt_or_gt_of_ne hne_idx with hlt | hgt
  · exact hord a b hab hdist hlt
  · exact (hord b a hab.symm (by rwa [dist_comm]) hgt).symm

/-! ### Global LSH Family with Arbitrary `p₂ = η ∈ (0, 1)` & Tiny-`p₂` Counterexample -/

/-- **Global finite-seed LSH family on all of `HyperbolicHalfSpace m` (`ℍ^{m+1}`)**:
For every dimension parameter `m : ℕ`, radius `r > 0`, and approximation factor `c > 1`, there
exists `M : ℕ` such that for EVERY `η ∈ (0, 1)`, there is an `(r, c * r, η + (1 - η)/(M + 2), η)`-
sensitive LSH family on ALL of `HyperbolicHalfSpace m` with finite seed space and countable
codomain. -/
theorem exists_global_lsh_with_p2 {m : ℕ} {r c : ℝ} (hr : 0 < r) (hc : 1 < c) :
    ∃ M : ℕ, ∀ {η : ℝ}, 0 < η → η < 1 →
      ∃ (ι : Type) (_ : MeasurableSpace ι) (seed : Measure ι) (Y : Type)
        (hash : ι → HyperbolicHalfSpace m → Y),
        IsMetricLSH seed hash r c (η + (1 - η) / (M + 2 : ℝ)) η := by
  classical
  set δ : ℝ := (c - 1) * r / 4
  have hδ : 0 < δ := by positivity
  set R_ball : ℝ := r / 2 + δ
  set R_adj : ℝ := 2 * R_ball
  obtain ⟨C, hCsep, hCcov⟩ := exists_maximal_separated_net (m := m) hδ
  obtain ⟨M, idx, color, hidx, hproper⟩ :=
    exists_proper_coloring_net (m := m) (R_adj := R_adj) hδ hCsep
  refine ⟨M, fun {η} hη0 hη1 => ?_⟩
  let _ : MeasurableSpace (Option (Fin (M + 2))) := ⊤
  have hM2_pos : (0 : ℝ) < (M + 2 : ℝ) := by positivity
  let seedPMF : PMF (Option (Fin (M + 2))) :=
    PMF.ofFintype (fun s => match s with
      | none => ENNReal.ofReal η
      | some _ => ENNReal.ofReal ((1 - η) / (M + 2 : ℝ))) (by
      rw [Fintype.sum_option, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hnat : ((M + 2 : ℕ) : ℝ≥0∞) = ENNReal.ofReal (M + 2 : ℝ) := by
        rw [ENNReal.ofReal_add (Nat.cast_nonneg M) (by norm_num),
          ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat, Nat.cast_add, Nat.cast_ofNat]
      rw [hnat, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add hη0.le (by positivity)]
      have hsum1 : η + (M + 2 : ℝ) * ((1 - η) / (M + 2 : ℝ)) = 1 := by
        field_simp [hM2_pos.ne']; ring
      rw [hsum1, ENNReal.ofReal_one])
  let nearestNet : HyperbolicHalfSpace m → ↥C := fun x =>
    ⟨(hCcov x).choose, (hCcov x).choose_spec.1⟩
  have hnearest (x : HyperbolicHalfSpace m) : dist x (nearestNet x).1 < δ :=
    (hCcov x).choose_spec.2
  let hash : Option (Fin (M + 2)) → HyperbolicHalfSpace m → Option (ℕ × Bool) := fun s x =>
    match s with
    | none => none
    | some k =>
      if h : ∃ a : ↥C, color a = k ∧ dist x a.1 < R_ball then
        some (idx h.choose, true)
      else
        some (idx (nearestNet x), false)
  let p₁ : ℝ := η + (1 - η) / (M + 2 : ℝ)
  have hp₂_lt_p₁ : η < p₁ := by
    dsimp only [p₁]
    have : 0 < (1 - η) / (M + 2 : ℝ) := div_pos (by linarith) hM2_pos
    linarith
  have hp₁_lt_one : p₁ < 1 := by
    dsimp only [p₁]
    have hdiv : (1 - η) / (M + 2 : ℝ) < 1 - η := by
      rw [div_lt_iff₀ hM2_pos]
      have hM2_ge : (2 : ℝ) ≤ (M + 2 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) M]
      nlinarith
    linarith
  refine ⟨Option (Fin (M + 2)), ⊤, seedPMF.toMeasure, Option (ℕ × Bool), hash, {
    isProb := PMF.toMeasure.isProbabilityMeasure seedPMF
    countable_codomain := inferInstance
    measurable_collision := fun _ _ => MeasurableSet.of_discrete
    r_pos := hr
    one_lt_c := hc
    p₂_pos := hη0
    p₂_lt_p₁ := hp₂_lt_p₁
    p₁_lt_one := hp₁_lt_one
    sensitive := {
      le_of_near := fun x y hnear => by
        obtain ⟨mid, hxm, hym⟩ := exists_midpoint x y
        obtain ⟨a0, ha0C, hma0⟩ := hCcov mid
        let a : ↥C := ⟨a0, ha0C⟩
        have hxa : dist x a.1 < R_ball := by
          have := dist_triangle x mid a.1
          have hd : dist x y ≤ r := hnear
          dsimp only [R_ball, a]; linarith
        have hya : dist y a.1 < R_ball := by
          have := dist_triangle y mid a.1
          rw [dist_comm y mid] at this
          have hd : dist x y ≤ r := hnear
          dsimp only [R_ball, a]; linarith
        have huniq (z : HyperbolicHalfSpace m) (hza : dist z a.1 < R_ball)
            (b : ↥C) (hcol : color b = color a) (hzb : dist z b.1 < R_ball) : b = a := by
          by_contra hne
          have htri := dist_triangle b.1 z a.1
          rw [dist_comm b.1 z] at htri
          have hle : dist b.1 a.1 ≤ R_adj := by dsimp only [R_adj]; linarith
          exact hproper b a hne hle hcol
        have hsub : ({none, some (color a)} : Set (Option (Fin (M + 2)))) ⊆
            {s | hash s x = hash s y} := by
          rintro s (rfl | rfl)
          · rfl
          · simp only [Set.mem_ofPred_eq, hash]
            have hx_ex : ∃ b : ↥C, color b = color a ∧ dist x b.1 < R_ball := ⟨a, rfl, hxa⟩
            have hy_ex : ∃ b : ↥C, color b = color a ∧ dist y b.1 < R_ball := ⟨a, rfl, hya⟩
            simp only [hx_ex, hy_ex, ↓reduceDIte]
            have hx_eq : hx_ex.choose = a :=
              huniq x hxa hx_ex.choose hx_ex.choose_spec.1 hx_ex.choose_spec.2
            have hy_eq : hy_ex.choose = a :=
              huniq y hya hy_ex.choose hy_ex.choose_spec.1 hy_ex.choose_spec.2
            rw [hx_eq, hy_eq]
        rw [Cslib.Probability.measureCollisionProb, measureReal_def]
        have hmeas : ENNReal.ofReal p₁ ≤ seedPMF.toMeasure {s | hash s x = hash s y} := by
          refine le_trans ?_ (measure_mono hsub)
          rw [PMF.toMeasure_apply_eq_toOuterMeasure_apply _ MeasurableSet.of_discrete,
            PMF.toOuterMeasure_apply]
          have hpair : ∑' s : Option (Fin (M + 2)),
              ({none, some (color a)} : Set (Option (Fin (M + 2)))).indicator seedPMF s =
              seedPMF none + seedPMF (some (color a)) := by
            rw [tsum_eq_sum (s := ({none, some (color a)} : Finset (Option (Fin (M + 2)))))]
            · rw [Finset.sum_pair (by simp)]
              simp [Set.indicator]
            · intro s hs
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
              simp [Set.indicator, hs.1, hs.2]
          rw [hpair]
          simp only [seedPMF, PMF.ofFintype_apply, p₁]
          rw [ENNReal.ofReal_add hη0.le (by positivity)]
        exact (ENNReal.toReal_ofReal (by positivity)).symm.trans_le
          (ENNReal.toReal_mono (measure_ne_top _ _) hmeas)
      le_of_far := fun x y hfar => by
        have hsub : {s : Option (Fin (M + 2)) | hash s x = hash s y} ⊆ {none} := by
          intro s hs
          cases s with
          | none => rfl
          | some k =>
            exfalso
            simp only [Set.mem_ofPred_eq, hash] at hs
            have hcr : c * r ≤ dist x y := hfar
            split_ifs at hs with hx hy hy
            · have heq_a : hx.choose = hy.choose := by
                have hi : idx hx.choose = idx hy.choose := by simpa using hs
                exact hidx hi
              have htri := dist_triangle x hx.choose.1 y
              rw [heq_a, dist_comm hy.choose.1 y] at htri
              have h1 := hx.choose_spec.2
              rw [heq_a] at h1
              have h2 := hy.choose_spec.2
              dsimp only [R_ball, δ] at h1 h2
              nlinarith
            · simp at hs
            · simp at hs
            · have heq_n : nearestNet x = nearestNet y := by
                have hi : idx (nearestNet x) = idx (nearestNet y) := by simpa using hs
                exact hidx hi
              have htri := dist_triangle x (nearestNet x).1 y
              rw [heq_n, dist_comm (nearestNet y).1 y] at htri
              have h1 := hnearest x
              rw [heq_n] at h1
              have h2 := hnearest y
              dsimp only [δ] at h1 h2
              nlinarith
        rw [Cslib.Probability.measureCollisionProb, measureReal_def]
        have hmeas : seedPMF.toMeasure {s | hash s x = hash s y} ≤ ENNReal.ofReal η := by
          refine (measure_mono hsub).trans ?_
          rw [PMF.toMeasure_apply_singleton _ _ MeasurableSet.of_discrete]
          simp [seedPMF, PMF.ofFintype_apply]
        exact ENNReal.toReal_le_of_le_ofReal hη0.le hmeas
    }
  }⟩

/-- **Disproof of the Unguarded Statement of Theorem `thm:lsh-lb` (`main.tex:397`)**:
Without a lower bound ruling out arbitrarily small `p₂` (which O'Donnell–Wu–Zhou 2014 Theorem 5.2
requires), NO positive lower bound on `ρ(p₁, p₂)` holds in hyperbolic space: for EVERY dimension
`d : ℕ`, EVERY approximation factor `c > 1`, EVERY radius `r > 0`, and EVERY target `ε > 0`,
there exists a valid `(r, c * r, p₁, p₂)`-sensitive LSH family on ALL of
`HyperbolicHalfSpace (d - 1)` (`ℍ^d`) with `lshRho p₁ p₂ < ε`. -/
theorem lsh_lower_bound_counterexample_tiny_p2 (d : ℕ) {c r ε : ℝ}
    (hc : 1 < c) (hr : 0 < r) (hε : 0 < ε) :
    ∃ (ι : Type) (_ : MeasurableSpace ι) (seed : Measure ι) (Y : Type)
      (hash : ι → HyperbolicHalfSpace (d - 1) → Y) (p₁ p₂ : ℝ),
      IsMetricLSH seed hash r c p₁ p₂ ∧ lshRho p₁ p₂ < ε := by
  obtain ⟨M, hM⟩ := exists_global_lsh_with_p2 (m := d - 1) hr hc
  have hM2_ge : (4 : ℝ) ≤ 2 * (M + 2 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) M]
  set B : ℝ := Real.log (2 * (M + 2 : ℝ))
  have hB_pos : 0 < B := Real.log_pos (by linarith)
  set η : ℝ := min (1 / 2 : ℝ) (Real.exp (-(B / ε + 1)))
  have hη0 : 0 < η := lt_min (by norm_num) (Real.exp_pos _)
  have hη_half : η ≤ 1 / 2 := min_le_left _ _
  have hη1 : η < 1 := by linarith
  obtain ⟨ι, mι, seed, Y, hash, hlsh⟩ := hM hη0 hη1
  set p₁ : ℝ := η + (1 - η) / (M + 2 : ℝ)
  refine ⟨ι, mι, seed, Y, hash, p₁, η, hlsh, ?_⟩
  have hp₁_ge : (2 * (M + 2 : ℝ))⁻¹ ≤ p₁ := by
    dsimp only [p₁]
    have hM2_pos : (0 : ℝ) < (M + 2 : ℝ) := by linarith
    have h1 : (2 * (M + 2 : ℝ))⁻¹ = (1 / 2 : ℝ) / (M + 2 : ℝ) := by
      field_simp [hM2_pos.ne']
    have h2 : (1 / 2 : ℝ) / (M + 2 : ℝ) ≤ (1 - η) / (M + 2 : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hM2_pos.le
    linarith
  have hlog_p1 : -Real.log p₁ ≤ B := by
    have h1 : Real.log (2 * (M + 2 : ℝ))⁻¹ ≤ Real.log p₁ :=
      Real.log_le_log (inv_pos.mpr (by linarith)) hp₁_ge
    rw [Real.log_inv] at h1
    dsimp only [B]
    linarith
  have hlog_p2 : B / ε + 1 ≤ -Real.log η := by
    have h1 : Real.log η ≤ Real.log (Real.exp (-(B / ε + 1))) :=
      Real.log_le_log hη0 (min_le_right _ _)
    rw [Real.log_exp] at h1
    linarith
  have hlog_p2_pos : 0 < -Real.log η := by
    have : 0 < B / ε := div_pos hB_pos hε
    linarith
  have hrho_eq : lshRho p₁ η = (-Real.log p₁) / (-Real.log η) := by
    change Cslib.DataStructure.NearNeighbor.rho p₁ η = _
    simp only [Cslib.DataStructure.NearNeighbor.rho, one_div, Real.log_inv]
  rw [hrho_eq, div_lt_iff₀ hlog_p2_pos]
  have hmul : B < ε * (B / ε + 1) := by
    rw [mul_add, mul_div_cancel₀ _ hε.ne', mul_one]
    linarith
  have hmul2 : ε * (B / ε + 1) ≤ ε * (-Real.log η) :=
    mul_le_mul_of_nonneg_left hlog_p2 hε.le
  linarith

/-! ### Intended-Domain Non-Vacuity Witnesses -/

/-- Intended-domain witness for `PoincareDisk2` and `lsh_ub_2d`: inside
`closedBall PoincareDisk2.origin 2`, there exist distinct points `x ≠ y` at distance `≤ 1` and
distinct points `u ≠ v` at distance `≥ 2`, witnessing that `lsh_ub_2d` operates on a genuinely
non-degenerate hyperbolic disk containing both near and far pairs. -/
theorem witness_poincareDisk2_near_and_far :
    ∃ x y u v : closedBall PoincareDisk2.origin 2,
      x ≠ y ∧ dist x y ≤ 1 ∧ u ≠ v ∧ 2 ≤ dist u v := by
  let x₀ : HyperbolicHalfSpace 1 := HyperbolicHalfSpace.basepoint 1
  let y₀ : HyperbolicHalfSpace 1 := ⟨Real.exp (1 / 2), 0, Real.exp_pos _⟩
  let u₀ : HyperbolicHalfSpace 1 := ⟨Real.exp (-1), 0, Real.exp_pos _⟩
  let v₀ : HyperbolicHalfSpace 1 := ⟨Real.exp 1, 0, Real.exp_pos _⟩
  have hdist_vert (a b : ℝ) :
      dist (⟨Real.exp a, 0, Real.exp_pos _⟩ : HyperbolicHalfSpace 1)
           ⟨Real.exp b, 0, Real.exp_pos _⟩ = |a - b| := by
    rw [HyperbolicHalfSpace.dist_eq_arcosh]
    have heq : 1 + (‖(0 : EuclideanSpace ℝ (Fin 1)) - 0‖ ^ 2 + (Real.exp a - Real.exp b) ^ 2) /
        (2 * Real.exp a * Real.exp b) = Real.cosh |a - b| := by
      rw [Real.cosh_abs, Real.cosh_eq, sub_self, norm_zero, zero_pow two_ne_zero, zero_add,
        Real.exp_sub, Real.exp_neg, Real.exp_sub]
      have ha := (Real.exp_pos a).ne'
      have hb := (Real.exp_pos b).ne'
      field_simp
      ring
    rw [heq, Real.arcosh_cosh (abs_nonneg _)]
  have hx0_eq : x₀ = ⟨Real.exp 0, 0, Real.exp_pos _⟩ := by
    apply HyperbolicHalfSpace.ext <;> simp [x₀, HyperbolicHalfSpace.height_basepoint,
      HyperbolicHalfSpace.horiz_basepoint]
  have hdx0 (a : ℝ) (ha : |a| ≤ 2) :
      halfSpaceOneIsoPoincareDisk2 ⟨Real.exp a, 0, Real.exp_pos _⟩ ∈
        closedBall PoincareDisk2.origin 2 := by
    rw [mem_closedBall, ← halfSpaceOneIsoPoincareDisk2_basepoint,
      halfSpaceOneIsoPoincareDisk2.dist_eq, show HyperbolicHalfSpace.basepoint 1 = x₀ from rfl,
      hx0_eq, hdist_vert, sub_zero]
    exact ha
  refine ⟨⟨halfSpaceOneIsoPoincareDisk2 x₀, by rw [hx0_eq]; exact hdx0 0 (by norm_num)⟩,
    ⟨halfSpaceOneIsoPoincareDisk2 y₀, hdx0 (1 / 2) (by norm_num)⟩,
    ⟨halfSpaceOneIsoPoincareDisk2 u₀, hdx0 (-1) (by norm_num)⟩,
    ⟨halfSpaceOneIsoPoincareDisk2 v₀, hdx0 1 (by norm_num)⟩, ?_, ?_, ?_, ?_⟩
  · intro heq
    have h0 := congrArg Subtype.val heq
    have h1 : x₀ = y₀ := halfSpaceOneIsoPoincareDisk2.injective h0
    have h2 : dist x₀ y₀ = 0 := by rw [h1, dist_self]
    rw [hx0_eq] at h2
    have h3 := hdist_vert 0 (1 / 2)
    change dist _ y₀ = _ at h3
    rw [h3] at h2
    norm_num at h2
  · change dist (halfSpaceOneIsoPoincareDisk2 x₀) (halfSpaceOneIsoPoincareDisk2 y₀) ≤ 1
    rw [halfSpaceOneIsoPoincareDisk2.dist_eq, hx0_eq]
    have h3 := hdist_vert 0 (1 / 2)
    change dist _ y₀ = _ at h3
    rw [h3]; norm_num
  · intro heq
    have h0 := congrArg Subtype.val heq
    have h1 : u₀ = v₀ := halfSpaceOneIsoPoincareDisk2.injective h0
    have h2 : dist u₀ v₀ = 0 := by rw [h1, dist_self]
    have h3 := hdist_vert (-1) 1
    change dist u₀ v₀ = _ at h3
    rw [h3] at h2
    norm_num at h2
  · change (2 : ℝ) ≤ dist (halfSpaceOneIsoPoincareDisk2 u₀) (halfSpaceOneIsoPoincareDisk2 v₀)
    rw [halfSpaceOneIsoPoincareDisk2.dist_eq]
    have h3 := hdist_vert (-1) 1
    change dist u₀ v₀ = _ at h3
    rw [h3]; norm_num

/-- Joint non-vacuity witness for Proposition 1.1 (`anns_of_lsh`) instantiated on Theorem 1
(`lsh_ub_2d`) with a concrete 2-point hyperbolic dataset containing both a near and a far point. -/
theorem witness_anns_on_hyperbolic_2d :
    ∃ (P : List (closedBall PoincareDisk2.origin 2)) (q x₀ : closedBall PoincareDisk2.origin 2),
      P.length = 2 ∧ x₀ ∈ P ∧ dist x₀ q ≤ 1 ∧
      IsMetricLSH (kinematicProbMeasure (max 2 (2 * 1)))
        (fun v (x : closedBall PoincareDisk2.origin 2) => geodesicHash v x.1) 1 2
        (1 - 1 / (Real.pi * Real.sinh (max 2 (2 * 1))))
        (1 - 2 * 1 / (Real.pi * Real.sinh (max 2 (2 * 1)))) ∧
      lshRho (1 - 1 / (Real.pi * Real.sinh (max 2 (2 * 1))))
        (1 - 2 * 1 / (Real.pi * Real.sinh (max 2 (2 * 1)))) ≤ 1 / 2 ∧
        let k := Cslib.DataStructure.NearNeighbor.numHashes P.length
          (1 - 2 * 1 / (Real.pi * Real.sinh (max 2 (2 * 1))))
        let L := Cslib.DataStructure.NearNeighbor.numTables P.length
          (1 - 1 / (Real.pi * Real.sinh (max 2 (2 * 1))))
          (1 - 2 * 1 / (Real.pi * Real.sinh (max 2 (2 * 1))))
        ∀ [DecidableRel (fun a b : closedBall PoincareDisk2.origin 2 => 2 * 1 < dist a b)],
          (Measure.pi fun _ : Fin L => Measure.pi fun _ : Fin k =>
            kinematicProbMeasure (max 2 (2 * 1))).real
              {s | Cslib.DataStructure.NearNeighbor.query
                (Cslib.Probability.andHash
                  (fun v (x : closedBall PoincareDisk2.origin 2) => geodesicHash v x.1) k)
                (fun a b => 2 * 1 < dist a b) s (3 * L) P q = none} ≤ Real.exp (-1) + 1 / 3 := by
  obtain ⟨x, y, -, -, -, hxy, -, -⟩ := witness_poincareDisk2_near_and_far
  obtain ⟨hlsh, hrho⟩ := lsh_ub_2d (R := 2) (r := 1) (c := 2) (by norm_num) one_pos one_lt_two
  refine ⟨[x, y], y, x, rfl, by simp, hxy, hlsh, hrho, ?_⟩
  intro _
  exact (anns_of_lsh hlsh [x, y] y).2.1 x (by simp) hxy

/-- Joint non-vacuity witness for Theorem `thm:lsh-lb` (`lsh_lower_bound_hyperbolic_tendsto`):
for every `c > 1` and every `d ≥ 2`, there exists a genuine global LSH family on `ℍ^d`
satisfying ALL hypotheses of `lsh_lower_bound_hyperbolic_tendsto` (including
`exp (-d ^ (1 / 3)) ≤ p₂`), and consequently satisfying `1 / c² - e d ≤ lshRho p₁ p₂`. -/
theorem witness_lsh_lower_bound_nonvacuous {c : ℝ} (hc : 1 < c) :
    ∃ (τ e : ℕ → ℝ), (∀ d, 2 ≤ d → 0 < τ d ∧ τ d < 1) ∧
      Filter.Tendsto e Filter.atTop (nhds 0) ∧
      ∀ d, 2 ≤ d →
        ∃ (ι : Type) (_ : MeasurableSpace ι) (seed : Measure ι) (Y : Type)
          (hash : ι → HyperbolicHalfSpace (d - 1) → Y) (p₁ p₂ : ℝ),
          IsMetricLSH seed hash (τ d * d) c p₁ p₂ ∧
          Real.exp (-((d : ℝ) ^ (1 / 3 : ℝ))) ≤ p₂ ∧
          1 / c ^ 2 - e d ≤ lshRho p₁ p₂ := by
  obtain ⟨τ, e, hτ, he, hlb⟩ := lsh_lower_bound_hyperbolic_tendsto hc
  refine ⟨τ, e, hτ, he, fun d hd => ?_⟩
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have htau_pos : 0 < τ d * d := mul_pos (hτ d hd).1 hd_pos
  obtain ⟨M, hM⟩ := exists_global_lsh_with_p2 (m := d - 1) htau_pos hc
  obtain ⟨ι, mι, seed, Y, hash, hlsh⟩ := hM (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  have hexp_le_half : Real.exp (-((d : ℝ) ^ (1 / 3 : ℝ))) ≤ 1 / 2 := by
    have h1 : (1 : ℝ) ≤ (d : ℝ) ^ (1 / 3 : ℝ) :=
      Real.one_le_rpow (Nat.one_le_cast.mpr (by omega)) (by norm_num)
    have h2 : Real.exp (-((d : ℝ) ^ (1 / 3 : ℝ))) ≤ Real.exp (-1) :=
      Real.exp_le_exp.mpr (by linarith)
    have h3 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, one_div]
      refine inv_anti₀ two_pos ?_
      linarith [Real.add_one_le_exp (1 : ℝ)]
    exact h2.trans h3
  exact ⟨ι, mι, seed, Y, hash, 1 / 2 + (1 - 1 / 2) / (M + 2 : ℝ), 1 / 2, hlsh, hexp_le_half,
    hlb hd hlsh hexp_le_half⟩

/-- Concrete ground witness for Theorem `thm:lsh-ub-general-d` (`lsh_ub_general_d`) at
dimension `d = 3`, radius `R₀ = 2`, threshold `r = 1`, and approximation factors `c = 2`
(Gaussian-projection regime) and `c = 5 / 4` (small-`c` midpoint-net regime). -/
theorem witness_lsh_ub_general_d :
    (∃ (ι : Type) (_ : MeasurableSpace ι) (seed : Measure ι) (Y : Type)
      (hash : ι → closedBall (HyperbolicHalfSpace.basepoint (3 - 1)) 2 → Y) (p₁ p₂ : ℝ),
      IsMetricLSH seed hash 1 2 p₁ p₂ ∧ lshRho p₁ p₂ ≤ (159 / 100 : ℝ) / 2) ∧
    (∃ (ι : Type) (_ : MeasurableSpace ι) (seed : Measure ι) (Y : Type)
      (hash : ι → closedBall (HyperbolicHalfSpace.basepoint (3 - 1)) 2 → Y) (p₁ p₂ : ℝ),
      IsMetricLSH seed hash 1 (5 / 4) p₁ p₂ ∧ lshRho p₁ p₂ ≤ (159 / 100 : ℝ) / (5 / 4)) :=
  ⟨lsh_ub_general_d (d := 3) (R₀ := 2) (r := 1) (c := 2) (by norm_num) one_pos one_lt_two,
   lsh_ub_general_d (d := 3) (R₀ := 2) (r := 1) (c := 5 / 4) (by norm_num) one_pos (by norm_num)⟩

/-- Concrete ground witness for Theorem `thm:JLproof` (`hyperbolic_dim_reduction`): projecting a
non-degenerate 2-point set in `ℍ³` (`HyperbolicHalfSpace 2`) onto its first horizontal coordinate
in `ℍ²` (`HyperbolicHalfSpace 1`) preserves hyperbolic distances within stretch bounds
`(3 / 5, 1)`. -/
theorem witness_hyperbolic_dim_reduction :
    let P : Fin 2 → HyperbolicHalfSpace 2 := fun i =>
      if i = 0 then HyperbolicHalfSpace.basepoint 2
      else ⟨2, WithLp.toLp 2 (fun j : Fin 2 => if j = 0 then (3 : ℝ) else 4), two_pos⟩
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) :=
      fun x => WithLp.toLp 2 (fun _ : Fin 1 => x 0)
    P 0 ≠ P 1 ∧
    ∀ i j : Fin 2,
      (3 / 5 : ℝ) * dist (P i) (P j) ≤ dist (liftHorizMap f (P i)) (liftHorizMap f (P j)) ∧
      dist (liftHorizMap f (P i)) (liftHorizMap f (P j)) ≤ 1 * dist (P i) (P j) := by
  intro P f
  refine ⟨?_, hyperbolic_dim_reduction P f (by norm_num) (by norm_num) le_rfl ?_⟩
  · intro heq
    have h := congrArg HyperbolicHalfSpace.height heq
    simp [P] at h
  · have hP0 : (P 0).horiz = 0 := by simp [P]
    have hf0 : f 0 = 0 := by
      ext k
      simp [f]
    have hnormP : ‖(P 1).horiz‖ = 5 := by
      have hsq : ‖(P 1).horiz‖ ^ 2 = 25 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        simp [P]
        norm_num
      nlinarith [norm_nonneg (P 1).horiz]
    have hnormf : ‖f (P 1).horiz‖ = 3 := by
      have hsq : ‖f (P 1).horiz‖ ^ 2 = 9 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
        simp [f, P]
        norm_num
      nlinarith [norm_nonneg (f (P 1).horiz)]
    rw [Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · rw [Fin.forall_fin_two]
      refine ⟨by simp, ?_⟩
      rw [hP0, hf0, zero_sub, zero_sub, norm_neg, norm_neg, hnormP, hnormf]
      norm_num
    · rw [Fin.forall_fin_two]
      refine ⟨?_, by simp⟩
      rw [hP0, hf0, sub_zero, sub_zero, hnormP, hnormf]
      norm_num

/-- Concrete ground witness for Corollary 3.2 (`johnson_lindenstrauss_hyperbolic`): a non-degenerate
2-point set in `ℍ¹¹` (`HyperbolicHalfSpace 10`) admits a height-preserving linear projection into
`ℍ¹⁰¹` (`HyperbolicHalfSpace 100`) with `(1 ± 1/2)` hyperbolic distance stretch bounds. -/
theorem witness_johnson_lindenstrauss_hyperbolic :
    let P : Fin 2 → HyperbolicHalfSpace 10 := fun i =>
      if i = 0 then HyperbolicHalfSpace.basepoint 10
      else ⟨2, WithLp.toLp 2 (fun _ : Fin 10 => (1 : ℝ)), two_pos⟩
    P 0 ≠ P 1 ∧
    ∃ f : EuclideanSpace ℝ (Fin 10) →ₗ[ℝ] EuclideanSpace ℝ (Fin 100),
      ∀ i j : Fin 2,
        (1 - (1 / 2 : ℝ)) * dist (P i) (P j) ≤
          dist (liftHorizMap f (P i)) (liftHorizMap f (P j)) ∧
        dist (liftHorizMap f (P i)) (liftHorizMap f (P j)) ≤
          (1 + (1 / 2 : ℝ)) * dist (P i) (P j) := by
  intro P
  refine ⟨?_, johnson_lindenstrauss_hyperbolic P (ε := 1 / 2) (by norm_num) (by norm_num) ?_⟩
  · intro heq
    have h := congrArg HyperbolicHalfSpace.height heq
    simp [P] at h
  · have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
    norm_num
    linarith

/-- Concrete ground witness exercising all five guarantees of Proposition 1.1 (`anns_of_lsh`)
instantiated on Theorem 1 (`lsh_ub_2d`) with a 2-point dataset in
`closedBall PoincareDisk2.origin 2`. -/
theorem witness_anns_of_lsh :
    let R' := max (2 : ℝ) (2 * 1)
    let p₁ := 1 - 1 / (Real.pi * Real.sinh R')
    let p₂ := 1 - 2 * 1 / (Real.pi * Real.sinh R')
    let hash : (ℝ × ℝ × ℝ) → closedBall PoincareDisk2.origin 2 → Bool :=
      fun v x => geodesicHash v x.1
    ∃ (P : List (closedBall PoincareDisk2.origin 2)) (q x₀ : closedBall PoincareDisk2.origin 2),
      P.length = 2 ∧ x₀ ∈ P ∧ dist x₀ q ≤ 1 ∧
      let k := Cslib.DataStructure.NearNeighbor.numHashes P.length p₂
      let L := Cslib.DataStructure.NearNeighbor.numTables P.length p₁ p₂
      let far : closedBall PoincareDisk2.origin 2 → closedBall PoincareDisk2.origin 2 → Prop :=
        fun a b => 2 * 1 < dist a b
      (∀ [DecidableRel far] (s : Fin L → Fin k → ℝ × ℝ × ℝ)
        (y' : closedBall PoincareDisk2.origin 2),
        Cslib.DataStructure.NearNeighbor.query (Cslib.Probability.andHash hash k) far s (3 * L) P q
          = some y' → IsApproxNearestNeighbor {a | a ∈ P} 2 1 q y') ∧
      (∀ [DecidableRel far],
        (Measure.pi fun _ : Fin L => Measure.pi fun _ : Fin k => kinematicProbMeasure R').real
            {s | Cslib.DataStructure.NearNeighbor.query (Cslib.Probability.andHash hash k) far s
              (3 * L) P q = none} ≤ Real.exp (-1) + 1 / 3) ∧
      ((k : ℝ) < Real.log P.length / Real.log (1 / p₂) + 1) ∧
      ((L : ℝ) < (P.length : ℝ) ^ lshRho p₁ p₂ / p₁ + 1) ∧
      (∀ s : Fin L → Fin k → ℝ × ℝ × ℝ,
        (Cslib.DataStructure.NearNeighbor.candidates
          (Cslib.Probability.andHash hash k) s P q).length ≤ L * P.length) := by
  obtain ⟨x, y, -, -, -, hxy, -, -⟩ := witness_poincareDisk2_near_and_far
  obtain ⟨hlsh, -⟩ := lsh_ub_2d (R := 2) (r := 1) (c := 2) (by norm_num) one_pos one_lt_two
  obtain ⟨hcorr, hfail, hk, hL, hcand⟩ := anns_of_lsh hlsh [x, y] y
  refine ⟨[x, y], y, x, rfl, by simp, hxy, hcorr, ?_, hk, hL, hcand⟩
  intro _
  exact hfail x (by simp) hxy

/-- Concrete ground witness for Theorem `thm:lsh-lb` (`lsh_lower_bound_hyperbolic_tendsto`) at
approximation factor `c = 2` and dimension `d = 2`. -/
theorem witness_lsh_lower_bound_hyperbolic_tendsto :
    ∃ (τ e : ℕ → ℝ), (∀ d, 2 ≤ d → 0 < τ d ∧ τ d < 1) ∧
      Filter.Tendsto e Filter.atTop (nhds 0) ∧
      ∃ (ι : Type) (_ : MeasurableSpace ι) (seed : Measure ι) (Y : Type)
        (hash : ι → HyperbolicHalfSpace (2 - 1) → Y) (p₁ p₂ : ℝ),
        IsMetricLSH seed hash (τ 2 * 2) 2 p₁ p₂ ∧
        Real.exp (-((2 : ℝ) ^ (1 / 3 : ℝ))) ≤ p₂ ∧
        1 / (2 : ℝ) ^ 2 - e 2 ≤ lshRho p₁ p₂ := by
  obtain ⟨τ, e, hτ, he, hw⟩ := witness_lsh_lower_bound_nonvacuous one_lt_two
  refine ⟨τ, e, hτ, he, ?_⟩
  simpa only [Nat.cast_ofNat] using hw 2 le_rfl

end Papers.arxiv_2603_19724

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

public import Papers.arxiv_2608_07352.Defs

import Mathlib.Topology.Order.Compact

/-!
# Tangent-Ball Covering and Voronoi Cell-Covering Upper Bound

This module formalizes Section 2.1 (`sec:kissing-UB`) and Section 2.1.1 (`sec:tangent-cover`) of
arXiv:2608.07352:

* `tangent_ball_covering` (Lemma `lem:tangent-cover`, Eq. `eq:tangent-cover`): for any nonempty
  compact set `V` in a finite-dimensional real normed space with kissing number `κ` and any
  `x ∈ V`, there exists `Q ⊆ V \ {x}` of size `|Q| ≤ κ` whose tangent open balls
  `B(q, ‖q - x‖)` cover `V \ {x}`.
* `voronoiCoveringAlg` (Algorithm `alg:Voronoi`): the adaptive deterministic Voronoi
  cell-covering algorithm (without knowing `n = |H|` beforehand).
* `voronoiCoveringAlg_terminates` and `characterization_upper_bound` (first bullet of Theorem
  `thm:characterization`): for any nonempty compact `K` and any `n`-point hidden set `H ⊆ K`
  (`n ≥ 2`), `voronoiCoveringAlg` recovers `H` within `2n` rounds and at most `2nκ` queries.
* `voronoiCoveringFromInitAlg` and `voronoiCoveringFromInitAlg_terminates`: the seeded variant
  initialized with an already-discovered nonempty subset `X₀ ⊆ H` (used by Corollary
  `cor:sphere-alg` after dimension reduction).
-/

public section

open Metric Set

namespace Papers.arxiv_2608_07352

/-! ### Lemma `lem:tangent-cover` (Tangent-Ball Covering) -/

section TangentCover

variable {E : Type*} [NormedAddCommGroup E]

/-- Uncovered region `R` of `V` after removing the open tangent balls centered at points of `L`. -/
private def uncoveredRegion (V : Set E) (x : E) (L : List E) : Set E :=
  V \ ⋃ q ∈ L, Metric.ball q ‖q - x‖

private theorem isCompact_uncoveredRegion {V : Set E} (hV : IsCompact V) (x : E) (L : List E) :
    IsCompact (uncoveredRegion V x L) := by
  have hopen : IsOpen (⋃ q ∈ L, Metric.ball q ‖q - x‖) :=
    isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ Metric.isOpen_ball
  exact hV.diff hopen

/-- Helper choosing a maximizer of `‖· - x‖` on `uncoveredRegion V x L` when another point
exists. -/
private noncomputable def greedyNextPoint (V : Set E) (hV : IsCompact V) (x : E) (L : List E)
    (h : ∃ y ∈ uncoveredRegion V x L, y ≠ x) : E :=
  ((isCompact_uncoveredRegion hV x L).exists_isMaxOn (f := fun y : E ↦ ‖y - x‖)
    ⟨h.choose, h.choose_spec.1⟩ (continuous_id.sub continuous_const).norm.continuousOn).choose

private theorem greedyNextPoint_spec {V : Set E} (hV : IsCompact V) {x : E} {L : List E}
    (h : ∃ y ∈ uncoveredRegion V x L, y ≠ x) :
    greedyNextPoint V hV x L h ∈ uncoveredRegion V x L ∧
      ∀ y ∈ uncoveredRegion V x L, ‖y - x‖ ≤ ‖greedyNextPoint V hV x L h - x‖ :=
  ((isCompact_uncoveredRegion hV x L).exists_isMaxOn (f := fun y : E ↦ ‖y - x‖)
    ⟨h.choose, h.choose_spec.1⟩ (continuous_id.sub continuous_const).norm.continuousOn).choose_spec

/-- One greedy extension step for the proof of `lem:tangent-cover`: if `uncoveredRegion V x L`
contains a point other than `x`, append `greedyNextPoint V hV x L h`. -/
private noncomputable def greedyStep (V : Set E) (hV : IsCompact V) (x : E) (L : List E) :
    List E :=
  @dite _ (∃ y ∈ uncoveredRegion V x L, y ≠ x) (Classical.propDecidable _)
    (fun h ↦ L ++ [greedyNextPoint V hV x L h]) (fun _ ↦ L)

/-- Iterate `greedyStep` `m` times starting from `[]`. -/
private noncomputable def greedyList (V : Set E) (hV : IsCompact V) (x : E) : ℕ → List E
  | 0 => []
  | m + 1 => greedyStep V hV x (greedyList V hV x m)

/-- Structural invariant satisfied by `greedyList V hV x m`. -/
private def GreedyInv (V : Set E) (x : E) (L : List E) : Prop :=
  (∀ i : Fin L.length, L[i] ∈ V ∧ L[i] ≠ x) ∧
  (∀ i j : Fin L.length, i < j → ‖L[j] - x‖ ≤ ‖L[i] - x‖ ∧ ‖L[i] - x‖ ≤ ‖L[i] - L[j]‖) ∧
  (∀ i : Fin L.length, ∀ y ∈ uncoveredRegion V x L, ‖y - x‖ ≤ ‖L[i] - x‖)

private theorem greedyStep_preserves_inv {V : Set E} (hV : IsCompact V) {x : E} {L : List E}
    (hinv : GreedyInv V x L) : GreedyInv V x (greedyStep V hV x L) := by
  classical
  unfold greedyStep
  split_ifs with h
  · set q := greedyNextPoint V hV x L h with hq_def
    obtain ⟨hq_mem, hq_max⟩ := greedyNextPoint_spec hV h
    rw [← hq_def] at hq_mem hq_max
    have hq_ne : q ≠ x := by
      intro hqx
      have hy_pos : 0 < ‖h.choose - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h.choose_spec.2)
      have hle := hq_max h.choose h.choose_spec.1
      rw [hqx, sub_self, norm_zero] at hle
      linarith
    have hsub_unc : uncoveredRegion V x (L ++ [q]) ⊆ uncoveredRegion V x L := by
      intro y hy
      refine ⟨hy.1, fun hcov ↦ hy.2 ?_⟩
      simp only [mem_iUnion, List.mem_append, List.mem_singleton] at hcov ⊢
      obtain ⟨p, hpL, hball⟩ := hcov
      exact ⟨p, Or.inl hpL, hball⟩
    have hlen : (L ++ [q]).length = L.length + 1 := by simp
    refine ⟨?_, ?_, ?_⟩
    · intro i
      by_cases hi : i.val < L.length
      · have heq : (L ++ [q])[i] = L[i.val]'hi := List.getElem_append_left hi
        rw [heq]
        exact hinv.1 ⟨i.val, hi⟩
      · have hieq : i.val = L.length := by omega
        have heq : (L ++ [q])[i] = q := by
          change (L ++ [q])[i.val]'(i.isLt) = q
          simp [hieq]
        rw [heq]
        exact ⟨hq_mem.1, hq_ne⟩
    · intro i j hij
      by_cases hj : j.val < L.length
      · have hi : i.val < L.length := lt_trans hij hj
        have hei : (L ++ [q])[i] = L[i.val]'hi := List.getElem_append_left hi
        have hej : (L ++ [q])[j] = L[j.val]'hj := List.getElem_append_left hj
        rw [hei, hej]
        exact hinv.2.1 ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij
      · have hjeq : j.val = L.length := by omega
        have hi : i.val < L.length := by omega
        have hei : (L ++ [q])[i] = L[i.val]'hi := List.getElem_append_left hi
        have hej : (L ++ [q])[j] = q := by
          change (L ++ [q])[j.val]'(j.isLt) = q
          simp [hjeq]
        rw [hei, hej]
        refine ⟨hinv.2.2 ⟨i.val, hi⟩ q hq_mem, ?_⟩
        have hnotball : q ∉ Metric.ball (L[i.val]'hi) ‖(L[i.val]'hi) - x‖ := by
          intro hb
          apply hq_mem.2
          simp only [mem_iUnion]
          exact ⟨L[i.val]'hi, List.getElem_mem hi, hb⟩
        rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev, not_lt] at hnotball
        exact hnotball
    · intro i y hy
      have hyL : y ∈ uncoveredRegion V x L := hsub_unc hy
      by_cases hi : i.val < L.length
      · have hei : (L ++ [q])[i] = L[i.val]'hi := List.getElem_append_left hi
        rw [hei]
        exact hinv.2.2 ⟨i.val, hi⟩ y hyL
      · have hieq : i.val = L.length := by omega
        have hei : (L ++ [q])[i] = q := by
          change (L ++ [q])[i.val]'(i.isLt) = q
          simp [hieq]
        rw [hei]
        exact hq_max y hyL
  · exact hinv

private theorem greedyList_inv {V : Set E} (hV : IsCompact V) (x : E) (m : ℕ) :
    GreedyInv V x (greedyList V hV x m) := by
  induction m with
  | zero =>
    refine ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | succ k ih => exact greedyStep_preserves_inv hV ih

variable [NormedSpace ℝ E]

/-- Key geometric inequality (`eq:code-bound1`): if `‖q₁ - x‖ ≥ ‖q₂ - x‖ > 0` and
`‖q₁ - x‖ ≤ ‖q₁ - q₂‖`, then the normalized directions `u₁, u₂` satisfy `1 ≤ ‖u₁ - u₂‖`. -/
private theorem one_le_norm_sub_unitDir {x q₁ q₂ : E} (hr₂ : 0 < ‖q₂ - x‖)
    (hmono : ‖q₂ - x‖ ≤ ‖q₁ - x‖) (hsep : ‖q₁ - x‖ ≤ ‖q₁ - q₂‖) :
    (1 : ℝ) ≤ ‖‖q₁ - x‖⁻¹ • (q₁ - x) - ‖q₂ - x‖⁻¹ • (q₂ - x)‖ := by
  set r₁ : ℝ := ‖q₁ - x‖ with hr₁_def
  set r₂ : ℝ := ‖q₂ - x‖ with hr₂_def
  set u₁ : E := r₁⁻¹ • (q₁ - x)
  set u₂ : E := r₂⁻¹ • (q₂ - x)
  have hr₁ : 0 < r₁ := lt_of_lt_of_le hr₂ hmono
  have hu₁ : ‖u₁‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr₁.le), ← hr₁_def,
      inv_mul_cancel₀ hr₁.ne']
  have hq₁ : r₁ • u₁ = q₁ - x := by
    simp [u₁, smul_smul, mul_inv_cancel₀ hr₁.ne']
  have hq₂ : r₂ • u₂ = q₂ - x := by
    simp [u₂, smul_smul, mul_inv_cancel₀ hr₂.ne']
  have hdecomp : q₁ - q₂ = (r₁ - r₂) • u₁ + r₂ • (u₁ - u₂) := by
    calc
      q₁ - q₂ = (q₁ - x) - (q₂ - x) := by abel
      _ = r₁ • u₁ - r₂ • u₂ := by rw [hq₁, hq₂]
      _ = (r₁ - r₂) • u₁ + r₂ • (u₁ - u₂) := by rw [sub_smul, smul_sub]; abel
  have hnorm1 : ‖(r₁ - r₂) • u₁‖ = r₁ - r₂ := by
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hmono), hu₁, mul_one]
  have hnorm2 : ‖r₂ • (u₁ - u₂)‖ = r₂ * ‖u₁ - u₂‖ := by
    rw [norm_smul, Real.norm_of_nonneg hr₂.le]
  have htri : r₁ ≤ r₁ - r₂ + r₂ * ‖u₁ - u₂‖ := calc
    r₁ ≤ ‖q₁ - q₂‖ := hsep
    _ = ‖(r₁ - r₂) • u₁ + r₂ • (u₁ - u₂)‖ := by rw [hdecomp]
    _ ≤ ‖(r₁ - r₂) • u₁‖ + ‖r₂ • (u₁ - u₂)‖ := norm_add_le _ _
    _ = r₁ - r₂ + r₂ * ‖u₁ - u₂‖ := by rw [hnorm1, hnorm2]
  have hr₂le : r₂ ≤ r₂ * ‖u₁ - u₂‖ := by linarith
  have hmul : r₂ * 1 ≤ r₂ * ‖u₁ - u₂‖ := by simpa using hr₂le
  exact le_of_mul_le_mul_left hmul hr₂

variable [FiniteDimensional ℝ E]

private theorem greedyList_length_le_kissingNumber {V : Set E} (hV : IsCompact V) (x : E)
    (m : ℕ) : (greedyList V hV x m).length ≤ kissingNumber E := by
  classical
  set L := greedyList V hV x m
  have hinv : GreedyInv V x L := greedyList_inv hV x m
  let u : Fin L.length → E := fun i ↦ ‖L[i] - x‖⁻¹ • (L[i] - x)
  have hu_norm : ∀ i : Fin L.length, ‖u i‖ = 1 := fun i ↦ by
    have hpos : 0 < ‖L[i] - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hinv.1 i).2)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
  have hu_sep : ∀ i j : Fin L.length, i ≠ j → (1 : ℝ) ≤ ‖u i - u j‖ := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hpos : 0 < ‖L[j] - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hinv.1 j).2)
      exact one_le_norm_sub_unitDir hpos (hinv.2.1 i j hlt).1 (hinv.2.1 i j hlt).2
    · rw [norm_sub_rev]
      have hpos : 0 < ‖L[i] - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hinv.1 i).2)
      exact one_le_norm_sub_unitDir hpos (hinv.2.1 j i hgt).1 (hinv.2.1 j i hgt).2
  have hu_inj : Function.Injective u := by
    intro i j heq
    by_contra hne
    have h1 := hu_sep i j hne
    rw [heq, sub_self, norm_zero] at h1
    linarith
  let U : Finset E := Finset.univ.image u
  have hU_cfg : IsKissingConfig (U : Set E) := by
    rw [isKissingConfig_iff]
    refine ⟨?_, ?_⟩
    · intro w hw
      simp only [U, Finset.coe_image, Finset.coe_univ, image_univ, mem_range] at hw
      obtain ⟨i, rfl⟩ := hw
      exact hu_norm i
    · intro w₁ hw₁ w₂ hw₂ hne
      simp only [U, Finset.coe_image, Finset.coe_univ, image_univ, mem_range] at hw₁ hw₂
      obtain ⟨i, rfl⟩ := hw₁
      obtain ⟨j, rfl⟩ := hw₂
      exact hu_sep i j (fun hij ↦ hne (congrArg u hij))
  have hcard : U.card = L.length := by
    rw [Finset.card_image_of_injective _ hu_inj, Finset.card_fin]
  simpa [hcard] using card_le_kissingNumber hU_cfg

/-- **Lemma `lem:tangent-cover` (Tangent-ball covering)**: Let `V ⊆ E` be a compact set in a
finite-dimensional real normed space with kissing number `κ`, and let `x : E` (in particular, any
`x ∈ V` for nonempty compact `V`). There exists a finite set `Q ⊆ V \ {x}` of size `|Q| ≤ κ` whose
open tangent balls `B(q, ‖q - x‖)` cover `V \ {x}` (`eq:tangent-cover`). -/
theorem tangent_ball_covering {V : Set E} (hV : IsCompact V) (x : E) :
    ∃ Q : Finset E, (Q : Set E) ⊆ V \ {x} ∧ Q.card ≤ kissingNumber E ∧
      V \ {x} ⊆ ⋃ q ∈ Q, Metric.ball q ‖q - x‖ := by
  classical
  let κ := kissingNumber E
  have hstop : ∃ m ≤ κ, ¬ ∃ y ∈ uncoveredRegion V x (greedyList V hV x m), y ≠ x := by
    by_contra hall
    push Not at hall
    have hlen : ∀ m ≤ κ + 1, (greedyList V hV x m).length = m := by
      intro m hm
      induction m with
      | zero => rfl
      | succ k ih =>
        have hk : k ≤ κ := Nat.lt_succ_iff.mp hm
        have hne : ∃ y ∈ uncoveredRegion V x (greedyList V hV x k), y ≠ x := hall k hk
        change (greedyStep V hV x (greedyList V hV x k)).length = k + 1
        unfold greedyStep
        rw [dite_eq_left_of_eq_true (eq_true hne), List.length_append, List.length_singleton,
          ih (Nat.le_succ_of_le hk)]
    have h1 := hlen (κ + 1) le_rfl
    have h2 := greedyList_length_le_kissingNumber hV x (κ + 1)
    omega
  obtain ⟨m, _, hcov⟩ := hstop
  set L := greedyList V hV x m
  have hinv := greedyList_inv hV x m
  refine ⟨L.toFinset, ?_, ?_, ?_⟩
  · intro q hq
    rw [Finset.mem_coe, List.mem_toFinset] at hq
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
    exact hinv.1 ⟨i, hi⟩
  · exact (List.toFinset_card_le L).trans (greedyList_length_le_kissingNumber hV x m)
  · intro y ⟨hyV, hyx⟩
    by_contra hnot
    apply hcov
    refine ⟨y, ⟨hyV, fun hmem ↦ hnot ?_⟩, hyx⟩
    simp only [mem_iUnion, List.mem_toFinset] at hmem ⊢
    exact hmem

end TangentCover

/-! ### Algorithm `alg:Voronoi` and Upper Bound of Theorem `thm:characterization` -/

section VoronoiAlgorithm

variable {E : Type*}

/-- Answers observed so far in a transcript, union an optional initial seed set `X₀`. -/
private noncomputable def discoveredSet {K : Set E} (X₀ : Finset E)
    (hist : FinSeq (K × E)) : Finset E := by
  classical
  exact X₀ ∪ Finset.univ.image fun i : Fin hist.1 ↦ (hist.2 i).2

private theorem mem_discoveredSet_iff {K : Set E} {X₀ : Finset E} {hist : FinSeq (K × E)}
    {y : E} : y ∈ discoveredSet X₀ hist ↔ y ∈ X₀ ∨ ∃ i : Fin hist.1, (hist.2 i).2 = y := by
  classical
  simp [discoveredSet]

private theorem discoveredSet_subset_append {K : Set E} (X₀ : Finset E)
    (hist tail : FinSeq (K × E)) :
    discoveredSet X₀ hist ⊆ discoveredSet X₀ (FinSeq.append hist tail) := by
  intro x hx
  rw [mem_discoveredSet_iff] at hx ⊢
  rcases hx with hx0 | ⟨i, rfl⟩
  · exact Or.inl hx0
  · right
    refine ⟨Fin.castAdd tail.1 i, ?_⟩
    rw [FinSeq.append_snd_castAdd]

/-- Lift a finite set of points `Q ⊆ K` to a `FinSeq K` of cardinality `Q.card`. -/
private noncomputable def liftToDomain {K : Set E} (Q : Finset E) (hQ : (Q : Set E) ⊆ K) :
    FinSeq K :=
  let l : List K := Q.attach.toList.map fun x ↦ ⟨x.1, hQ x.2⟩
  FinSeq.ofList l

private theorem liftToDomain_fst {K : Set E} (Q : Finset E) (hQ : (Q : Set E) ⊆ K) :
    (liftToDomain Q hQ).1 = Q.card := by
  simp [liftToDomain]

private theorem mem_liftToDomain_iff {K : Set E} {Q : Finset E} (hQ : (Q : Set E) ⊆ K) {q : K} :
    q ∈ (liftToDomain Q hQ).toSet ↔ (q : E) ∈ Q := by
  simp only [liftToDomain, FinSeq.toSet_ofList, mem_ofPred_eq, List.mem_map, Finset.mem_toList,
    Finset.mem_attach, true_and]
  constructor
  · rintro ⟨⟨x, hx⟩, hqx⟩
    have : x = (q : E) := congrArg Subtype.val hqx
    exact this ▸ hx
  · intro hqQ
    exact ⟨⟨(q : E), hqQ⟩, Subtype.ext rfl⟩

variable [NormedAddCommGroup E]

/-- A discovered point `x` is certified by `hist` (with seed `X₀`) if every point of
`V_X(x) \ {x}` is already covered by the empty open balls `B(q, dist q a)` witnessed by
`(q, a)` pairs in `hist`. -/
private def IsCertified (K : Set E) (X₀ : Finset E) (hist : FinSeq (K × E)) (x : E) : Prop :=
  voronoiCell K (discoveredSet X₀ hist : Set E) x \ {x} ⊆
    ⋃ i : Fin hist.1, Metric.ball ((hist.2 i).1 : E) (dist ((hist.2 i).1 : E) (hist.2 i).2)

/-- The finite set of certified points among `discoveredSet X₀ hist`. -/
private noncomputable def certifiedSet (K : Set E) (X₀ : Finset E)
    (hist : FinSeq (K × E)) : Finset E := by
  classical
  exact (discoveredSet X₀ hist).filter fun x ↦ IsCertified K X₀ hist x

private theorem mem_certifiedSet_iff {K : Set E} {X₀ : Finset E} {hist : FinSeq (K × E)}
    {x : E} : x ∈ certifiedSet K X₀ hist ↔ x ∈ discoveredSet X₀ hist ∧ IsCertified K X₀ hist x := by
  classical
  simp [certifiedSet]

private theorem isCertified_mono_append {K : Set E} (X₀ : Finset E)
    (hist tail : FinSeq (K × E)) {x : E} (hcert : IsCertified K X₀ hist x) :
    IsCertified K X₀ (FinSeq.append hist tail) x := by
  intro z ⟨hzV, hzx⟩
  have hzV' : z ∈ voronoiCell K (discoveredSet X₀ hist : Set E) x :=
    mem_voronoiCell_iff.mpr ⟨(mem_voronoiCell_iff.mp hzV).1,
      fun x' hx' ↦ (mem_voronoiCell_iff.mp hzV).2 x' (discoveredSet_subset_append X₀ hist tail hx')⟩
  have hcov := hcert ⟨hzV', hzx⟩
  simp only [mem_iUnion] at hcov ⊢
  obtain ⟨i, hi⟩ := hcov
  refine ⟨Fin.castAdd tail.1 i, ?_⟩
  rw [FinSeq.append_snd_castAdd]
  exact hi

private theorem certifiedSet_subset_append {K : Set E} (X₀ : Finset E)
    (hist tail : FinSeq (K × E)) :
    certifiedSet K X₀ hist ⊆ certifiedSet K X₀ (FinSeq.append hist tail) := by
  intro x hx
  rw [mem_certifiedSet_iff] at hx ⊢
  exact ⟨discoveredSet_subset_append X₀ hist tail hx.1,
    isCertified_mono_append X₀ hist tail hx.2⟩

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Seeded Voronoi cell-covering algorithm** (generalizing Algorithm `alg:Voronoi` to an optional
initial seed set `X₀` of already-discovered points). When `X₀ = ∅`, Round 1 issues a single
initial query `q₀ ∈ K` to discover the first hidden point; thereafter each round picks an
uncertified point `x ∈ X \ C` and queries a tangent-ball cover `Q_x ⊆ V_X(x) \ {x}` of size at
most `kissingNumber E`. If any observed answer falls outside `K`, it halts immediately. -/
noncomputable def voronoiCoveringFromInitAlg (K : Set E) (hKcomp : IsCompact K)
    (hKne : K.Nonempty) (X₀ : Finset E) : AdaptiveQueryAlg K E (FinSeq E) where
  step hist := by
    classical
    let X := discoveredSet X₀ hist
    exact if hXne : X.Nonempty then
      if hXK : (X : Set E) ⊆ K then
        let uncert := X.filter fun x ↦ ¬ IsCertified K X₀ hist x
        if hU : uncert.Nonempty then
          let x := hU.choose
          have hVcomp : IsCompact (voronoiCell K (X : Set E) x) := isCompact_voronoiCell hKcomp
          let hcov := tangent_ball_covering hVcomp x
          let Q := hcov.choose
          have hQsub : (Q : Set E) ⊆ K :=
            hcov.choose_spec.1.trans (sdiff_subset.trans (voronoiCell_subset K (X : Set E) x))
          Sum.inr (liftToDomain Q hQsub)
        else
          Sum.inl (FinSeq.ofFinset X)
      else
        Sum.inl (FinSeq.ofFinset X)
    else
      Sum.inr (FinSeq.singleton ⟨hKne.some, hKne.some_mem⟩)

/-- **Algorithm `alg:Voronoi` (Voronoi cell-covering algorithm)**: the standalone deterministic
adaptive learner initialized with `X₀ = ∅`. Does not require knowing `n = |H|` beforehand. -/
noncomputable def voronoiCoveringAlg (K : Set E) (hKcomp : IsCompact K) (hKne : K.Nonempty) :
    AdaptiveQueryAlg K E (FinSeq E) :=
  voronoiCoveringFromInitAlg K hKcomp hKne ∅

/-- Progress invariant for one non-halting round of `voronoiCoveringFromInitAlg` when `X` is
already nonempty and contained in `H ⊆ K`: the batch size is at most `kissingNumber E`, and the
potential `|X| + |C|` increases by at least `1`. -/
private theorem voronoiStep_progress {K : Set E} (hKcomp : IsCompact K) (hKne : K.Nonempty)
    {X₀ H : Finset E} (hX₀H : X₀ ⊆ H) (hHK : (H : Set E) ⊆ K)
    {f : K → E} (hf : IsNearestNeighborMap K (H : Set E) f)
    {hist : FinSeq (K × E)} (hsound : ∀ p ∈ hist.toSet, p.2 = f p.1)
    (hXne : (discoveredSet X₀ hist).Nonempty)
    {batch : FinSeq K}
    (hstep : (voronoiCoveringFromInitAlg K hKcomp hKne X₀).step hist = Sum.inr batch) :
    batch.1 ≤ kissingNumber E ∧
      let hist' := FinSeq.append hist (batch.map fun q ↦ (q, f q))
      (discoveredSet X₀ hist).card + (certifiedSet K X₀ hist).card + 1 ≤
        (discoveredSet X₀ hist').card + (certifiedSet K X₀ hist').card := by
  classical
  have hXH : discoveredSet X₀ hist ⊆ H := by
    intro y hy
    rw [mem_discoveredSet_iff] at hy
    rcases hy with hy0 | ⟨i, rfl⟩
    · exact hX₀H hy0
    · have heq := hsound (hist.2 i) (FinSeq.mem_toSet_self hist i)
      exact heq ▸ hf.mem_hidden (hist.2 i).1
  have hXK : (discoveredSet X₀ hist : Set E) ⊆ K :=
    (Finset.coe_subset.mpr hXH).trans hHK
  set X := discoveredSet X₀ hist
  set uncert := X.filter fun x ↦ ¬ IsCertified K X₀ hist x
  have hU : uncert.Nonempty := by
    by_contra hUemp
    simp only [voronoiCoveringFromInitAlg] at hstep
    rw [dite_eq_left_of_eq_true (eq_true hXne), dite_eq_left_of_eq_true (eq_true hXK),
      dite_eq_right_of_eq_false (eq_false hUemp)] at hstep
    cases hstep
  set x := hU.choose
  have hxU : x ∈ uncert := hU.choose_spec
  have hxX : x ∈ X := (Finset.mem_filter.mp hxU).1
  have hxNotCert : ¬ IsCertified K X₀ hist x := (Finset.mem_filter.mp hxU).2
  have hVcomp : IsCompact (voronoiCell K (X : Set E) x) := isCompact_voronoiCell hKcomp
  set hcov := tangent_ball_covering hVcomp x
  set Q := hcov.choose
  have hQsubV : (Q : Set E) ⊆ voronoiCell K (X : Set E) x \ {x} := hcov.choose_spec.1
  have hQcard : Q.card ≤ kissingNumber E := hcov.choose_spec.2.1
  have hQcover : voronoiCell K (X : Set E) x \ {x} ⊆ ⋃ q ∈ Q, Metric.ball q ‖q - x‖ :=
    hcov.choose_spec.2.2
  have hQsubK : (Q : Set E) ⊆ K :=
    hQsubV.trans (sdiff_subset.trans (voronoiCell_subset K (X : Set E) x))
  have hbatch_eq : batch = liftToDomain Q hQsubK := by
    simp only [voronoiCoveringFromInitAlg] at hstep
    rw [dite_eq_left_of_eq_true (eq_true hXne), dite_eq_left_of_eq_true (eq_true hXK),
      dite_eq_left_of_eq_true (eq_true hU)] at hstep
    exact Sum.inr.inj hstep.symm
  refine ⟨by rw [hbatch_eq, liftToDomain_fst]; exact hQcard, ?_⟩
  set tail := batch.map fun q ↦ (q, f q)
  set hist' := FinSeq.append hist tail
  have hXsub : X ⊆ discoveredSet X₀ hist' := discoveredSet_subset_append X₀ hist tail
  have hCsub : certifiedSet K X₀ hist ⊆ certifiedSet K X₀ hist' :=
    certifiedSet_subset_append X₀ hist tail
  by_cases hgrow : ∃ q ∈ batch.toSet, f q ∉ X
  · obtain ⟨q, hqbatch, hfq⟩ := hgrow
    have hfq_mem : f q ∈ discoveredSet X₀ hist' := by
      rw [FinSeq.mem_toSet_iff] at hqbatch
      obtain ⟨i, hi⟩ := hqbatch
      rw [mem_discoveredSet_iff]
      right
      refine ⟨Fin.natAdd hist.1 i, ?_⟩
      have hpair : hist'.2 (Fin.natAdd hist.1 i) = (q, f q) :=
        (FinSeq.append_snd_natAdd hist tail i).trans
          (by dsimp only [tail]; rw [FinSeq.map_snd, hi])
      exact congrArg Prod.snd hpair
    have hss : X ⊂ discoveredSet X₀ hist' :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hXsub, fun heq ↦ hfq (heq ▸ hfq_mem)⟩
    have hXlt : X.card < (discoveredSet X₀ hist').card := Finset.card_lt_card hss
    have hCle : (certifiedSet K X₀ hist).card ≤ (certifiedSet K X₀ hist').card :=
      Finset.card_le_card hCsub
    omega
  · push Not at hgrow
    have hcert' : IsCertified K X₀ hist' x := by
      intro z ⟨hzV', hzx⟩
      have hzV : z ∈ voronoiCell K (X : Set E) x :=
        mem_voronoiCell_iff.mpr ⟨(mem_voronoiCell_iff.mp hzV').1,
          fun x' hx' ↦ (mem_voronoiCell_iff.mp hzV').2 x' (hXsub hx')⟩
      have hball := hQcover ⟨hzV, hzx⟩
      simp only [mem_iUnion] at hball ⊢
      obtain ⟨qE, hqQ, hzball⟩ := hball
      let q : K := ⟨qE, hQsubK hqQ⟩
      have hqbatch : q ∈ batch.toSet := by
        rw [hbatch_eq, mem_liftToDomain_iff]
        exact hqQ
      rw [FinSeq.mem_toSet_iff] at hqbatch
      obtain ⟨i, hi⟩ := hqbatch
      have hqV : (q : E) ∈ voronoiCell K (X : Set E) x := (hQsubV hqQ).1
      have hobs := voronoiCell_query_observation (Finset.coe_subset.mpr hXH) hxX hf hqV
      have hfqX : f q ∈ X := hgrow q (FinSeq.mem_toSet_iff.mpr ⟨i, hi⟩)
      have hdist_eq : dist (q : E) (f q) = dist (q : E) x := by
        rcases hobs with hnew | ⟨_, heq, _⟩
        · exact (hnew.2 hfqX).elim
        · exact heq
      refine ⟨Fin.natAdd hist.1 i, ?_⟩
      have hpair : hist'.2 (Fin.natAdd hist.1 i) = (q, f q) :=
        (FinSeq.append_snd_natAdd hist tail i).trans
          (by dsimp only [tail]; rw [FinSeq.map_snd, hi])
      rw [hpair, hdist_eq, dist_eq_norm]
      exact hzball
    have hxC' : x ∈ certifiedSet K X₀ hist' :=
      mem_certifiedSet_iff.mpr ⟨hXsub hxX, hcert'⟩
    have hxNotC : x ∉ certifiedSet K X₀ hist := fun hxC ↦
      hxNotCert (mem_certifiedSet_iff.mp hxC).2
    have hCss : certifiedSet K X₀ hist ⊂ certifiedSet K X₀ hist' :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hCsub, fun heq ↦ hxNotC (heq ▸ hxC')⟩
    have hClt : (certifiedSet K X₀ hist).card < (certifiedSet K X₀ hist').card :=
      Finset.card_lt_card hCss
    have hXle : X.card ≤ (discoveredSet X₀ hist').card := Finset.card_le_card hXsub
    omega

/-- When `voronoiCoveringFromInitAlg` halts on a valid nearest-neighbor oracle for `H ⊆ K` with
nonempty `discoveredSet X₀ hist`, its output equals `H` (as sets). -/
private theorem voronoiStep_correct_on_halt {K : Set E} (hKcomp : IsCompact K) (hKne : K.Nonempty)
    {X₀ H : Finset E} (hX₀H : X₀ ⊆ H) (hHK : (H : Set E) ⊆ K)
    {f : K → E} (hf : IsNearestNeighborMap K (H : Set E) f)
    {hist : FinSeq (K × E)} (hsound : ∀ p ∈ hist.toSet, p.2 = f p.1)
    (hXne : (discoveredSet X₀ hist).Nonempty)
    {out : FinSeq E}
    (hhalt : (voronoiCoveringFromInitAlg K hKcomp hKne X₀).step hist = Sum.inl out) :
    out.toSet = (H : Set E) := by
  classical
  have hXH : discoveredSet X₀ hist ⊆ H := by
    intro y hy
    rw [mem_discoveredSet_iff] at hy
    rcases hy with hy0 | ⟨i, rfl⟩
    · exact hX₀H hy0
    · exact (hsound (hist.2 i) (FinSeq.mem_toSet_self hist i)) ▸ hf.mem_hidden (hist.2 i).1
  have hXK : (discoveredSet X₀ hist : Set E) ⊆ K :=
    (Finset.coe_subset.mpr hXH).trans hHK
  set X := discoveredSet X₀ hist
  set uncert := X.filter fun x ↦ ¬ IsCertified K X₀ hist x
  have hUemp : ¬ uncert.Nonempty := by
    intro hU
    simp only [voronoiCoveringFromInitAlg] at hhalt
    rw [dite_eq_left_of_eq_true (eq_true hXne), dite_eq_left_of_eq_true (eq_true hXK),
      dite_eq_left_of_eq_true (eq_true hU)] at hhalt
    cases hhalt
  have hout_eq : out = FinSeq.ofFinset X := by
    simp only [voronoiCoveringFromInitAlg] at hhalt
    rw [dite_eq_left_of_eq_true (eq_true hXne), dite_eq_left_of_eq_true (eq_true hXK),
      dite_eq_right_of_eq_false (eq_false hUemp)] at hhalt
    exact Sum.inl.inj hhalt.symm
  rw [hout_eq, FinSeq.toSet_ofFinset]
  refine Subset.antisymm (Finset.coe_subset.mpr hXH) ?_
  intro h hhH
  have hhK : h ∈ K := hHK hhH
  obtain ⟨x, hxX, hhV⟩ := voronoiCell_cover X.finite_toSet hXne hhK
  by_cases hhx : h = x
  · exact hhx ▸ hxX
  · have hxCert : IsCertified K X₀ hist x := by
      by_contra hnc
      exact hUemp ⟨x, Finset.mem_filter.mpr ⟨hxX, hnc⟩⟩
    have hball := hxCert ⟨hhV, hhx⟩
    simp only [mem_iUnion, Metric.mem_ball] at hball
    obtain ⟨i, hi⟩ := hball
    have hfi : (hist.2 i).2 = f (hist.2 i).1 := hsound (hist.2 i) (FinSeq.mem_toSet_self hist i)
    rw [hfi, dist_comm] at hi
    have hmin : dist ((hist.2 i).1 : E) (f (hist.2 i).1) ≤ dist ((hist.2 i).1 : E) h :=
      hf.dist_le (hist.2 i).1 hhH
    linarith

/-- Termination, correctness, round bound, and query bound for the seeded Voronoi cell-covering
algorithm `voronoiCoveringFromInitAlg` starting from a nonempty discovered set `X₀ ⊆ H`. -/
theorem voronoiCoveringFromInitAlg_terminates {K : Set E} (hKcomp : IsCompact K)
    (hKne : K.Nonempty) {X₀ H : Finset E} (hX₀ne : X₀.Nonempty) (hX₀H : X₀ ⊆ H)
    (hHK : (H : Set E) ⊆ K) {f : K → E} (hf : IsNearestNeighborMap K (H : Set E) f) :
    ∃ out : FinSeq E, out.toSet = (H : Set E) ∧
      (voronoiCoveringFromInitAlg K hKcomp hKne X₀).TerminatesWith f
        (2 * H.card - X₀.card) ((2 * H.card - X₀.card) * kissingNumber E) out := by
  classical
  let alg := voronoiCoveringFromInitAlg K hKcomp hKne X₀
  have hX₀sub : ∀ hist : FinSeq (K × E), X₀ ⊆ discoveredSet X₀ hist := fun hist x hx ↦
    mem_discoveredSet_iff.mpr (Or.inl hx)
  have hXne_all : ∀ t, (discoveredSet X₀ (alg.run f t).1).Nonempty := fun t ↦
    hX₀ne.mono (hX₀sub _)
  have hpot_le : ∀ t,
      (discoveredSet X₀ (alg.run f t).1).card + (certifiedSet K X₀ (alg.run f t).1).card ≤
        2 * H.card := by
    intro t
    have hXH : discoveredSet X₀ (alg.run f t).1 ⊆ H := by
      intro y hy
      rw [mem_discoveredSet_iff] at hy
      rcases hy with hy0 | ⟨i, rfl⟩
      · exact hX₀H hy0
      · exact (alg.run_transcript_sound f t _ (FinSeq.mem_toSet_self _ i)) ▸
          hf.mem_hidden ((alg.run f t).1.2 i).1
    have hCsub : certifiedSet K X₀ (alg.run f t).1 ⊆ discoveredSet X₀ (alg.run f t).1 :=
      fun _ hx ↦ (mem_certifiedSet_iff.mp hx).1
    have h1 := Finset.card_le_card hXH
    have h2 := Finset.card_le_card (hCsub.trans hXH)
    omega
  have hgrowth : ∀ t,
      ((alg.run f t).2.2 = none →
        X₀.card + t ≤ (discoveredSet X₀ (alg.run f t).1).card +
          (certifiedSet K X₀ (alg.run f t).1).card) ∧
      (alg.run f t).1.1 ≤ t * kissingNumber E := by
    intro t
    induction t with
    | zero =>
      constructor
      · intro _
        have := Finset.card_le_card (hX₀sub (alg.run f 0).1)
        omega
      · rw [AdaptiveQueryAlg.run_zero]
        cases alg.step FinSeq.empty <;> simp
    | succ k ih =>
      obtain ⟨ih_pot, ih_q⟩ := ih
      rw [AdaptiveQueryAlg.run_succ]
      rcases hrun : alg.run f k with ⟨hist, r, res⟩
      rw [hrun] at ih_pot ih_q
      cases res with
      | some out =>
        refine ⟨fun h ↦ by simp at h, ih_q.trans (Nat.mul_le_mul_right _ (Nat.le_succ k))⟩
      | none =>
        dsimp only
        cases hstep : alg.step hist with
        | inl out =>
          refine ⟨fun h ↦ by simp at h, ih_q.trans (Nat.mul_le_mul_right _ (Nat.le_succ k))⟩
        | inr batch =>
          have hsound : ∀ p ∈ hist.toSet, p.2 = f p.1 := by
            simpa [hrun] using alg.run_transcript_sound f k
          have hXne_k : (discoveredSet X₀ hist).Nonempty := by
            simpa [hrun] using hXne_all k
          obtain ⟨hb_le, hpot_inc⟩ :=
            voronoiStep_progress hKcomp hKne hX₀H hHK hf hsound hXne_k hstep
          have hq_next : (FinSeq.append hist (batch.map fun q ↦ (q, f q))).1 ≤
              (k + 1) * kissingNumber E := by
            simp only [FinSeq.append_fst, FinSeq.map_fst]
            calc
              hist.1 + batch.1 ≤ k * kissingNumber E + kissingNumber E := Nat.add_le_add ih_q hb_le
              _ = (k + 1) * kissingNumber E := by ring
          have hpot_k : X₀.card + k ≤
              (discoveredSet X₀ hist).card + (certifiedSet K X₀ hist).card :=
            ih_pot rfl
          dsimp only
          cases alg.step (FinSeq.append hist (batch.map fun q ↦ (q, f q))) with
          | inl out => exact ⟨fun h ↦ by simp at h, hq_next⟩
          | inr _ =>
            refine ⟨fun _ ↦ ?_, hq_next⟩
            dsimp only
            omega
  set R := 2 * H.card - X₀.card
  have hX₀le : X₀.card ≤ 2 * H.card := by
    have := Finset.card_le_card hX₀H
    omega
  have hhalted : (alg.run f R).2.2.isSome := by
    by_contra hnone_b
    have hnone : (alg.run f R).2.2 = none := by
      cases h : (alg.run f R).2.2 with
      | none => rfl
      | some _ => simp [h] at hnone_b
    obtain ⟨batch, hbatch⟩ := alg.step_isRight_of_run_none f hnone
    have hsound : ∀ p ∈ (alg.run f R).1.toSet, p.2 = f p.1 := alg.run_transcript_sound f R
    obtain ⟨_, hinc⟩ :=
      voronoiStep_progress hKcomp hKne hX₀H hHK hf hsound (hXne_all R) hbatch
    have hR1_hist : (alg.run f (R + 1)).1 =
        FinSeq.append (alg.run f R).1 (batch.map fun q ↦ (q, f q)) := by
      rw [AdaptiveQueryAlg.run_succ]
      rcases hrun : alg.run f R with ⟨hist, r, res⟩
      rw [hrun] at hnone hbatch
      simp only at hnone hbatch
      subst hnone
      dsimp only
      simp only [hbatch]
      cases alg.step (FinSeq.append hist (batch.map fun q ↦ (q, f q))) <;> rfl
    have h1 := (hgrowth R).1 hnone
    have h2 := hpot_le (R + 1)
    rw [hR1_hist] at h2
    omega
  obtain ⟨out, hout⟩ := Option.isSome_iff_exists.mp hhalted
  have hout_eq : out.toSet = (H : Set E) :=
    voronoiStep_correct_on_halt hKcomp hKne hX₀H hHK hf (alg.run_transcript_sound f R)
      (hXne_all R) (alg.step_eq_inl_of_run_eq_some hout)
  refine ⟨out, hout_eq, AdaptiveQueryAlg.terminatesWith_iff.mpr
    ⟨R, hout, alg.run_rounds_le f R, (hgrowth R).2⟩⟩

/-- **Correctness and query/round complexity of Algorithm `alg:Voronoi`**: starting from `X₀ = ∅`
(without knowing `n = |H|` beforehand), `voronoiCoveringAlg` recovers any nonempty finite hidden
set `H ⊆ K` using at most `2 * H.card` rounds and at most `1 + (2 * H.card - 1) * kissingNumber E`
queries. -/
theorem voronoiCoveringAlg_terminates {K : Set E} (hKcomp : IsCompact K) (hKne : K.Nonempty)
    {H : Finset E} (hHne : H.Nonempty) (hHK : (H : Set E) ⊆ K)
    {f : K → E} (hf : IsNearestNeighborMap K (H : Set E) f) :
    ∃ out : FinSeq E, out.toSet = (H : Set E) ∧
      (voronoiCoveringAlg K hKcomp hKne).TerminatesWith f
        (2 * H.card) (1 + (2 * H.card - 1) * kissingNumber E) out := by
  classical
  let alg := voronoiCoveringAlg K hKcomp hKne
  -- Round 1 queries `q₀ = hKne.some` and discovers `x₀ = f q₀ ∈ H`.
  have hstep0 : alg.step FinSeq.empty = Sum.inr (FinSeq.singleton ⟨hKne.some, hKne.some_mem⟩) := by
    have hemp : ¬ (discoveredSet (∅ : Finset E) (FinSeq.empty : FinSeq (K × E))).Nonempty := by
      rintro ⟨y, hy⟩
      rw [mem_discoveredSet_iff] at hy
      rcases hy with hy0 | ⟨i, _⟩
      · exact Finset.notMem_empty y hy0
      · exact Fin.elim0 (Fin.cast FinSeq.empty_fst i)
    simp only [alg, voronoiCoveringAlg, voronoiCoveringFromInitAlg]
    rw [dite_eq_right_of_eq_false (eq_false hemp)]
  set q₀ : K := ⟨hKne.some, hKne.some_mem⟩
  set hist₁ : FinSeq (K × E) :=
    FinSeq.append FinSeq.empty ((FinSeq.singleton q₀).map fun q ↦ (q, f q))
  have hhist₁_len : hist₁.1 = 1 := by simp [hist₁]
  have hX₁_ne : (discoveredSet (∅ : Finset E) hist₁).Nonempty := by
    refine ⟨f q₀, mem_discoveredSet_iff.mpr (Or.inr ?_)⟩
    refine ⟨Fin.natAdd FinSeq.empty.1 ⟨0, by simp⟩, ?_⟩
    rw [FinSeq.append_snd_natAdd]
    rfl
  have hrun1_hist : (alg.run f 1).1 = hist₁ := by
    rw [AdaptiveQueryAlg.run_succ, AdaptiveQueryAlg.run_zero]
    simp only [hstep0]
    cases alg.step hist₁ <;> rfl
  have hpot_le : ∀ t,
      (discoveredSet (∅ : Finset E) (alg.run f t).1).card +
        (certifiedSet K (∅ : Finset E) (alg.run f t).1).card ≤ 2 * H.card := by
    intro t
    have hXH : discoveredSet (∅ : Finset E) (alg.run f t).1 ⊆ H := by
      intro y hy
      rw [mem_discoveredSet_iff] at hy
      rcases hy with hy0 | ⟨i, rfl⟩
      · exact (Finset.notMem_empty y hy0).elim
      · exact (alg.run_transcript_sound f t _ (FinSeq.mem_toSet_self _ i)) ▸
          hf.mem_hidden ((alg.run f t).1.2 i).1
    have hCsub : certifiedSet K ∅ (alg.run f t).1 ⊆ discoveredSet ∅ (alg.run f t).1 :=
      fun _ hx ↦ (mem_certifiedSet_iff.mp hx).1
    have h1 := Finset.card_le_card hXH
    have h2 := Finset.card_le_card (hCsub.trans hXH)
    omega
  have hXne_succ : ∀ k, (discoveredSet (∅ : Finset E) (alg.run f (k + 1)).1).Nonempty := by
    intro k
    induction k with
    | zero => rwa [hrun1_hist]
    | succ j ih =>
      rw [AdaptiveQueryAlg.run_succ]
      rcases hrun : alg.run f (j + 1) with ⟨hist, r, res⟩
      rw [hrun] at ih
      cases res with
      | some _ => exact ih
      | none =>
        dsimp only
        cases alg.step hist with
        | inl _ => exact ih
        | inr batch =>
          dsimp only
          have hsub := discoveredSet_subset_append (∅ : Finset E) hist
            (batch.map fun q ↦ (q, f q))
          cases alg.step (FinSeq.append hist (batch.map fun q ↦ (q, f q))) <;>
            exact ih.mono hsub
  have hgrowth : ∀ k,
      ((alg.run f (k + 1)).2.2 = none →
        1 + k ≤ (discoveredSet (∅ : Finset E) (alg.run f (k + 1)).1).card +
          (certifiedSet K (∅ : Finset E) (alg.run f (k + 1)).1).card) ∧
      (alg.run f (k + 1)).1.1 ≤ 1 + k * kissingNumber E := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun _ ↦ ?_, by rw [hrun1_hist, hhist₁_len]; simp⟩
      have hpos : 0 < (discoveredSet (∅ : Finset E) (alg.run f 1).1).card :=
        Finset.card_pos.mpr (hXne_succ 0)
      change 1 + 0 ≤ (discoveredSet (∅ : Finset E) (alg.run f 1).1).card +
        (certifiedSet K (∅ : Finset E) (alg.run f 1).1).card
      omega
    | succ j ih =>
      obtain ⟨ih_pot, ih_q⟩ := ih
      rw [AdaptiveQueryAlg.run_succ]
      rcases hrun : alg.run f (j + 1) with ⟨hist, r, res⟩
      rw [hrun] at ih_pot ih_q
      cases res with
      | some _ =>
        refine ⟨fun h ↦ by simp at h, ih_q.trans (Nat.add_le_add_left
          (Nat.mul_le_mul_right _ (Nat.le_succ j)) 1)⟩
      | none =>
        dsimp only
        cases hstep : alg.step hist with
        | inl _ =>
          refine ⟨fun h ↦ by simp at h, ih_q.trans (Nat.add_le_add_left
            (Nat.mul_le_mul_right _ (Nat.le_succ j)) 1)⟩
        | inr batch =>
          have hsound : ∀ p ∈ hist.toSet, p.2 = f p.1 := by
            simpa [hrun] using alg.run_transcript_sound f (j + 1)
          have hXne_j : (discoveredSet (∅ : Finset E) hist).Nonempty := by
            simpa [hrun] using hXne_succ j
          obtain ⟨hb_le, hpot_inc⟩ :=
            voronoiStep_progress hKcomp hKne (Finset.empty_subset H) hHK hf hsound hXne_j hstep
          have hq_next : (FinSeq.append hist (batch.map fun q ↦ (q, f q))).1 ≤
              1 + (j + 1) * kissingNumber E := by
            simp only [FinSeq.append_fst, FinSeq.map_fst]
            calc
              hist.1 + batch.1 ≤ (1 + j * kissingNumber E) + kissingNumber E :=
                Nat.add_le_add ih_q hb_le
              _ = 1 + (j + 1) * kissingNumber E := by ring
          have hpot_j : 1 + j ≤
              (discoveredSet (∅ : Finset E) hist).card + (certifiedSet K ∅ hist).card :=
            ih_pot rfl
          dsimp only
          cases alg.step (FinSeq.append hist (batch.map fun q ↦ (q, f q))) with
          | inl _ => exact ⟨fun h ↦ by simp at h, hq_next⟩
          | inr _ =>
            refine ⟨fun _ ↦ ?_, hq_next⟩
            dsimp only
            omega
  have hHpos : 1 ≤ H.card := Finset.card_pos.mpr hHne
  set k0 := 2 * H.card - 1
  have hk0_add : k0 + 1 = 2 * H.card := by omega
  have hhalted : (alg.run f (k0 + 1)).2.2.isSome := by
    by_contra hnone_b
    have hnone : (alg.run f (k0 + 1)).2.2 = none := by
      cases h : (alg.run f (k0 + 1)).2.2 with
      | none => rfl
      | some _ => simp [h] at hnone_b
    obtain ⟨batch, hbatch⟩ := alg.step_isRight_of_run_none f hnone
    have hsound := alg.run_transcript_sound f (k0 + 1)
    obtain ⟨_, hinc⟩ :=
      voronoiStep_progress hKcomp hKne (Finset.empty_subset H) hHK hf hsound
        (hXne_succ k0) hbatch
    have hR1_hist : (alg.run f (k0 + 2)).1 =
        FinSeq.append (alg.run f (k0 + 1)).1 (batch.map fun q ↦ (q, f q)) := by
      rw [AdaptiveQueryAlg.run_succ]
      rcases hrun : alg.run f (k0 + 1) with ⟨hist, r, res⟩
      rw [hrun] at hnone hbatch
      simp only at hnone hbatch
      subst hnone
      dsimp only
      simp only [hbatch]
      cases alg.step (FinSeq.append hist (batch.map fun q ↦ (q, f q))) <;> rfl
    have h1 := (hgrowth k0).1 hnone
    have h2 := hpot_le (k0 + 2)
    rw [hR1_hist] at h2
    omega
  obtain ⟨out, hout⟩ := Option.isSome_iff_exists.mp hhalted
  have hout_eq : out.toSet = (H : Set E) :=
    voronoiStep_correct_on_halt hKcomp hKne (Finset.empty_subset H) hHK hf
      (alg.run_transcript_sound f (k0 + 1)) (hXne_succ k0) (alg.step_eq_inl_of_run_eq_some hout)
  refine ⟨out, hout_eq, AdaptiveQueryAlg.terminatesWith_iff.mpr
    ⟨k0 + 1, hout, by simpa [hk0_add] using alg.run_rounds_le f (k0 + 1), (hgrowth k0).2⟩⟩

/-- **Upper bound of Theorem `thm:characterization` (A minimax-optimal learner)**: for any
nonempty compact domain `K` in a finite-dimensional real normed space `E` with kissing number `κ`,
there exists a single deterministic adaptive algorithm (independent of `n`) that recovers any
hidden set `H ⊆ K` of size `n ≥ 2` within `2n` rounds and at most `2nκ` nearest-neighbor
queries. -/
theorem characterization_upper_bound (K : Set E) (hKcomp : IsCompact K) (hKne : K.Nonempty) :
    ∃ alg : AdaptiveQueryAlg K E (FinSeq E),
      ∀ (n : ℕ), 2 ≤ n → ∀ (H : Finset E), H.card = n → (H : Set E) ⊆ K →
        ∀ (f : K → E), IsNearestNeighborMap K (H : Set E) f →
          ∃ out : FinSeq E, out.toSet = (H : Set E) ∧
            alg.TerminatesWith f (2 * n) (2 * n * kissingNumber E) out := by
  refine ⟨voronoiCoveringAlg K hKcomp hKne, fun n hn H hHcard hHK f hf ↦ ?_⟩
  have hHne : H.Nonempty := Finset.card_pos.mp (by omega)
  have hNontriv : Nontrivial E := by
    have h2 : 1 < H.card := by omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h2
    exact ⟨⟨a, b, hab⟩⟩
  have hκ : 1 ≤ kissingNumber E := le_trans (by norm_num) (two_le_kissingNumber (E := E))
  obtain ⟨out, hout_eq, hterm⟩ := voronoiCoveringAlg_terminates hKcomp hKne hHne hHK hf
  obtain ⟨t, ht_out, ht_r, ht_q⟩ := AdaptiveQueryAlg.terminatesWith_iff.mp hterm
  refine ⟨out, hout_eq, AdaptiveQueryAlg.terminatesWith_iff.mpr
    ⟨t, ht_out, by rwa [hHcard] at ht_r, ?_⟩⟩
  rw [hHcard] at ht_q
  have hbound : 1 + (2 * n - 1) * kissingNumber E ≤ 2 * n * kissingNumber E := by
    have hmul : (2 * n - 1) * kissingNumber E + kissingNumber E = 2 * n * kissingNumber E := by
      have : 2 * n = (2 * n - 1) + 1 := by omega
      conv_rhs => rw [this, add_mul, one_mul]
    omega
  exact ht_q.trans hbound

end VoronoiAlgorithm

end Papers.arxiv_2608_07352

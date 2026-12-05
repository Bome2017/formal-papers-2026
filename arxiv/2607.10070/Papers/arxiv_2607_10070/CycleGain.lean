module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar Chacón-Rivera, "Characterization of
   bichromatic maximum-sum matchings of points and matching equilibrium", arXiv:2607.10070,
   https://arxiv.org/abs/2607.10070. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_10070.Defs

import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.Topology.Order.IntermediateValue

/-!
# Cycle-Gain and Distance-Difference Characterizations of Max-Sum Matchings

Formalization of the algebraic cycle-gain characterization of bichromatic max-sum matchings,
the cyclic $H$-set intersection sufficient condition, the five-intersection characterization for
$n = 3$, and the local triangular $H$-set intersection property for arbitrary $n \ge 3$.

## Main declarations

- `isMaxSumMatching_iff_forall_cycleGain_le_zero`: a matching is max-sum if and only if every
  directed red cycle of length at least $2$ has nonpositive gain.
- `isMaxSumMatching_of_forall_cycle_HSet_inter_nonempty`: nonempty cyclic intersections of
  $H$-sets across all directed red cycles imply max-sum optimality.
- `isMaxSumMatching_three_iff_five_intersections_of_continuous` and
  `isMaxSumMatching_three_iff_five_intersections`: five-intersection characterization of $3$-point
  max-sum matchings under continuity and path-connected distance-difference level sets.
- `nonempty_three_HSet_inter_of_isMaxSumMatching_of_continuous` and
  `nonempty_three_HSet_inter_of_isMaxSumMatching`: any three distinct pairs of a max-sum matching
  have a nonempty triangular intersection $H(a_i, a_j) \cap H(a_j, a_k) \cap H(a_k, a_i)$.

## Source correspondence

- `main.tex`: Section "Bichromatic max-sum matchings",
  Subsection "Characterization of bichromatic max-sum matchings of $n$ red points and $n$ blue
  points" (the three-point characterization, local triangular $H$-set intersection, algebraic
  cycle-gain characterization, and cyclic $H$-set intersection sufficient condition).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_10070

/-! ### Algebraic Cycle-Gain Characterization and Cyclic `H`-Set Criterion -/

private lemma matchingWeight_mul_sub_of_disjoint {α β : Type*} {n : ℕ} (d : α → β → ℝ)
    (a : Fin n → α) (b : Fin n → β) {σ τ : Equiv.Perm (Fin n)} (hdisp : Equiv.Perm.Disjoint σ τ) :
    matchingWeight d a b (σ * τ) - matchingWeight d a b 1 =
      (matchingWeight d a b σ - matchingWeight d a b 1) +
        (matchingWeight d a b τ - matchingWeight d a b 1) := by
  simp only [matchingWeight_def, Equiv.Perm.one_apply, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hτi : τ i = i
  · rw [Equiv.Perm.mul_apply, hτi, sub_self, add_zero]
  · have hσi : σ i = i :=
      (Equiv.Perm.disjoint_iff_eq_or_eq.mp hdisp i).resolve_right hτi
    have hστi : σ (τ i) = τ i :=
      (Equiv.Perm.disjoint_iff_eq_or_eq.mp hdisp (τ i)).resolve_right (τ.injective.ne hτi)
    rw [Equiv.Perm.mul_apply, hστi, hσi, sub_self, zero_add]

/-- A bichromatic matching `i ↦ (a i, b i)` is max-sum if and only if every directed red cycle of
length at least `2` has nonpositive cycle gain. -/
theorem isMaxSumMatching_iff_forall_cycleGain_le_zero {α β : Type*} {n : ℕ}
    (d : α → β → ℝ) (a : Fin n → α) (b : Fin n → β) :
    IsMaxSumMatching d a b ↔
      ∀ (m : ℕ), 2 ≤ m → ∀ (c : Fin m → Fin n), Function.Injective c → cycleGain d a b c ≤ 0 := by
  constructor
  · intro hM m _ c hc
    have hle := (isMaxSumMatching_iff.mp hM) (cyclePerm c hc)
    rw [← matchingWeight_cyclePerm_sub d a b c hc]
    linarith
  · intro hcycle
    rw [isMaxSumMatching_iff]
    intro σ
    suffices hsub : matchingWeight d a b σ - matchingWeight d a b 1 ≤ 0 by linarith
    refine Equiv.Perm.cycle_induction_on
      (P := fun τ : Equiv.Perm (Fin n) ↦ matchingWeight d a b τ - matchingWeight d a b 1 ≤ 0)
      σ ?_ ?_ ?_
    · rw [sub_self]
    · intro τ hτ
      obtain ⟨x, hx, hsame⟩ := hτ
      let l : List (Fin n) := τ.toList x
      have hl_len : 2 ≤ l.length :=
        Equiv.Perm.two_le_length_toList_iff_mem_support.mpr (Equiv.Perm.mem_support.mpr hx)
      let c : Fin l.length → Fin n := fun j ↦ l[j]
      have hc : Function.Injective c :=
        List.nodup_iff_injective_getElem.mp (Equiv.Perm.nodup_toList τ x)
      have hτ_eq : τ = cyclePerm c hc := by
        refine Equiv.Perm.ext fun i ↦ ?_
        by_cases hi : i ∈ Set.range c
        · obtain ⟨j, rfl⟩ := hi
          rw [cyclePerm_apply_cycle c hc j]
          have hcj : c j = (τ ^ j.1) x := Equiv.Perm.getElem_toList τ x j.1 j.isLt
          have hcn : c (cycleNext j) = (τ ^ (cycleNext j).1) x :=
            Equiv.Perm.getElem_toList τ x (cycleNext j).1 (cycleNext j).isLt
          have hmod : (cycleNext j).1 = (j.1 + 1) % (τ.cycleOf x).support.card :=
            (congrArg Fin.val (cycleNext_def j)).trans
              (congrArg (fun k ↦ (j.1 + 1) % k) (Equiv.Perm.length_toList τ x))
          rw [hcj, hcn, hmod, Equiv.Perm.pow_mod_card_support_cycleOf_self_apply, pow_succ',
            Equiv.Perm.mul_apply]
        · rw [cyclePerm_apply_of_notMem_range c hc hi]
          by_contra hτi
          have hi_mem : i ∈ l := Equiv.Perm.mem_toList_iff.mpr
            ⟨hsame hτi, Equiv.Perm.mem_support.mpr hx⟩
          obtain ⟨k, hk, hki⟩ := List.getElem_of_mem hi_mem
          exact hi ⟨⟨k, hk⟩, hki⟩
      rw [hτ_eq, matchingWeight_cyclePerm_sub]
      exact hcycle l.length hl_len c hc
    · intro τ₁ τ₂ hdisp _ h₁ h₂
      rw [matchingWeight_mul_sub_of_disjoint d a b hdisp]
      linarith

/-- If every directed red cycle `c` of length at least `2` admits a common point in the cyclic
intersection `⋂ j, HSet d a b (c j) (c (cycleNext j))`, then the matching is max-sum. -/
theorem isMaxSumMatching_of_forall_cycle_HSet_inter_nonempty {X : Type*} {n : ℕ}
    {d : X → X → ℝ} {a b : Fin n → X}
    (hH : ∀ (m : ℕ), 2 ≤ m → ∀ (c : Fin m → Fin n), Function.Injective c →
      (⋂ j : Fin m, HSet d a b (c j) (c (cycleNext j))).Nonempty) :
    IsMaxSumMatching d a b := by
  rw [isMaxSumMatching_iff_forall_cycleGain_le_zero]
  intro m hm c hc
  obtain ⟨x, hx⟩ := hH m hm c hc
  rw [cycleGain_eq_sum_sub_next]
  have hsum_le :
      ∑ j : Fin m,
        (d (a (c j)) (b (c (cycleNext j))) - d (a (c (cycleNext j))) (b (c (cycleNext j)))) ≤
        ∑ j : Fin m, (d (a (c j)) x - d (a (c (cycleNext j))) x) := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    exact mem_HSet_iff.mp (Set.mem_iInter.mp hx j)
  have htele : ∑ j : Fin m, (d (a (c j)) x - d (a (c (cycleNext j))) x) = 0 := by
    rw [Finset.sum_sub_distrib, sum_comp_cycleNext (fun j ↦ d (a (c j)) x), sub_self]
  linarith

/-! ### Three-Point Five-Intersection Characterization and Local Triangle Intersection -/

private lemma cycleNext_fin2_zero : cycleNext (0 : Fin 2) = 1 :=
  Fin.ext (by rw [cycleNext_def]; rfl)

private lemma cycleNext_fin2_one : cycleNext (1 : Fin 2) = 0 :=
  Fin.ext (by rw [cycleNext_def]; rfl)

private lemma cycleNext_fin3_zero : cycleNext (0 : Fin 3) = 1 :=
  Fin.ext (by rw [cycleNext_def]; rfl)

private lemma cycleNext_fin3_one : cycleNext (1 : Fin 3) = 2 :=
  Fin.ext (by rw [cycleNext_def]; rfl)

private lemma cycleNext_fin3_two : cycleNext (2 : Fin 3) = 0 :=
  Fin.ext (by rw [cycleNext_def]; rfl)

private lemma isMaxSumMatching_comp_perm {α β : Type*} {n : ℕ} {d : α → β → ℝ}
    {a : Fin n → α} {b : Fin n → β} (hM : IsMaxSumMatching d a b) (τ : Equiv.Perm (Fin n)) :
    IsMaxSumMatching d (a ∘ τ) (b ∘ τ) := by
  rw [isMaxSumMatching_iff] at hM ⊢
  intro σ
  rw [matchingWeight_def, matchingWeight_one]
  change ∑ i : Fin n, d (a (τ i)) (b (τ (σ i))) ≤ ∑ i : Fin n, d (a (τ i)) (b (τ i))
  have hL : ∑ i : Fin n, d (a (τ i)) (b (τ (σ i))) =
      ∑ j : Fin n, d (a j) (b ((τ * σ * τ⁻¹) j)) := by
    refine Fintype.sum_bijective τ τ.bijective _ _ fun i ↦ ?_
    simp [Equiv.Perm.mul_apply]
  have hR : ∑ i : Fin n, d (a (τ i)) (b (τ i)) = ∑ j : Fin n, d (a j) (b j) :=
    Fintype.sum_bijective τ τ.bijective _ _ fun _ ↦ rfl
  rw [hL, hR]
  simpa [matchingWeight_def, matchingWeight_one] using hM (τ * σ * τ⁻¹)

private lemma nonempty_three_HSet_inter_of_isMaxSumMatching_three
    {d : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hd_cont : Continuous (Function.uncurry d)) (hd_conn : HasPathConnectedLevelSets d)
    (a b : Fin 3 → EuclideanSpace ℝ (Fin 2)) (hM : IsMaxSumMatching d a b) :
    (HSet d a b 0 1 ∩ HSet d a b 1 2 ∩ HSet d a b 2 0).Nonempty := by
  let f12 : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ d (a 0) x - d (a 1) x
  let f23 : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ d (a 1) x - d (a 2) x
  let f31 : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ d (a 2) x - d (a 0) x
  let c12 : ℝ := f12 (b 1)
  let c23 : ℝ := f23 (b 2)
  let c31 : ℝ := f31 (b 0)
  let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ f12 x - c12
  let v : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ f23 x - c23
  let w : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ f31 x - c31
  have hmem : ∀ x, x ∈ HSet d a b 0 1 ∩ HSet d a b 1 2 ∩ HSet d a b 2 0 ↔
      0 ≤ u x ∧ 0 ≤ v x ∧ 0 ≤ w x := by
    intro x
    simp only [Set.mem_inter_iff, mem_HSet_iff, u, v, w, f12, f23, f31, c12, c23, c31, sub_nonneg]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, h3⟩⟩
  have h2loc := isTwoLocalMaxSum_iff.mp hM.isTwoLocalMaxSum
  have hu0 : 0 ≤ u (b 0) := by
    have h01 := h2loc 0 1
    change f12 (b 0) - c12 ≥ 0
    dsimp only [f12, c12]
    linarith
  have hv1 : 0 ≤ v (b 1) := by
    have h12 := h2loc 1 2
    change f23 (b 1) - c23 ≥ 0
    dsimp only [f23, c23]
    linarith
  have hw2 : 0 ≤ w (b 2) := by
    have h20 := h2loc 2 0
    change f31 (b 2) - c31 ≥ 0
    dsimp only [f31, c31]
    linarith
  have hu1 : u (b 1) = 0 := sub_self _
  have hv2 : v (b 2) = 0 := sub_self _
  have hw0 : w (b 0) = 0 := sub_self _
  by_cases ha01 : a 0 = a 1
  · refine ⟨b 0, (hmem (b 0)).mpr ⟨hu0, ?_, hw0.ge⟩⟩
    have h02 := h2loc 0 2
    rw [ha01] at h02
    change f23 (b 0) - c23 ≥ 0
    dsimp only [f23, c23]
    linarith
  by_cases ha12 : a 1 = a 2
  · refine ⟨b 1, (hmem (b 1)).mpr ⟨hu1.ge, hv1, ?_⟩⟩
    have h01 := h2loc 0 1
    rw [ha12] at h01
    change f31 (b 1) - c31 ≥ 0
    dsimp only [f31, c31]
    linarith
  have hsum_nonneg : ∀ x, 0 ≤ u x + v x + w x := by
    have hcg := (isMaxSumMatching_iff_forall_cycleGain_le_zero d a b).mp hM 3 (by decide)
      (![0, 1, 2]) (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all)
    rw [cycleGain_def, Fin.sum_univ_three, cycleNext_fin3_zero, cycleNext_fin3_one,
      cycleNext_fin3_two] at hcg
    intro x
    change 0 ≤ (f12 x - c12) + (f23 x - c23) + (f31 x - c31)
    dsimp only [f12, f23, f31, c12, c23, c31]
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hcg
    linarith
  have hd_left : ∀ p, Continuous (fun x ↦ d p x) := fun p ↦
    hd_cont.comp (continuous_const.prodMk continuous_id)
  have hu_cont : Continuous u := ((hd_left (a 0)).sub (hd_left (a 1))).sub continuous_const
  have hv_cont : Continuous v := ((hd_left (a 1)).sub (hd_left (a 2))).sub continuous_const
  by_contra h_empty
  have hnone : ∀ x, ¬ (0 ≤ u x ∧ 0 ≤ v x ∧ 0 ≤ w x) := fun x hx ↦
    h_empty ⟨x, (hmem x).mpr hx⟩
  have hL12 : ∀ x, u x = 0 → 0 ≤ v x ∧ w x < 0 := by
    intro x hux
    have hvx : 0 ≤ v x := by
      by_contra! hv_neg
      have hx_mem : x ∈ {z | d (a 0) z - d (a 1) z = c12} := by
        change f12 x = c12
        change f12 x - c12 = 0 at hux
        linarith
      have hb1_mem : b 1 ∈ {z | d (a 0) z - d (a 1) z = c12} := rfl
      obtain ⟨γ, hγ⟩ := hd_conn.joinedIn ha01 hx_mem hb1_mem
      have hγ_cont : Continuous (fun t : ℝ ↦ v (γ.extend t)) :=
        hv_cont.comp γ.continuous_extend
      have h0 : v (γ.extend 0) ≤ 0 := by simpa [Path.extend_zero] using hv_neg.le
      have h1 : 0 ≤ v (γ.extend 1) := by simpa [Path.extend_one] using hv1
      obtain ⟨t, ht, hvt⟩ :=
        intermediate_value_Icc zero_le_one hγ_cont.continuousOn ⟨h0, h1⟩
      have hut : u (γ.extend t) = 0 := by
        have hmem_t : γ ⟨t, ht⟩ ∈ {z | d (a 0) z - d (a 1) z = c12} := hγ ⟨t, ht⟩
        rw [← Path.extend_apply γ ht] at hmem_t
        change f12 (γ.extend t) = c12 at hmem_t
        change f12 (γ.extend t) - c12 = 0
        linarith
      have hwt : 0 ≤ w (γ.extend t) := by
        have hs := hsum_nonneg (γ.extend t)
        linarith
      exact hnone (γ.extend t) ⟨hut.ge, hvt.ge, hwt⟩
    have hwx : w x < 0 := by
      by_contra! hw_nonneg
      exact hnone x ⟨hux.ge, hvx, hw_nonneg⟩
    exact ⟨hvx, hwx⟩
  have hL23 : ∀ x, v x = 0 → 0 ≤ w x ∧ u x < 0 := by
    intro x hvx
    have hwx : 0 ≤ w x := by
      by_contra! hw_neg
      have hx_mem : x ∈ {z | d (a 1) z - d (a 2) z = c23} := by
        change f23 x = c23
        change f23 x - c23 = 0 at hvx
        linarith
      have hb2_mem : b 2 ∈ {z | d (a 1) z - d (a 2) z = c23} := rfl
      obtain ⟨γ, hγ⟩ := hd_conn.joinedIn ha12 hx_mem hb2_mem
      have hw_cont : Continuous w := ((hd_left (a 2)).sub (hd_left (a 0))).sub continuous_const
      have hγ_cont : Continuous (fun t : ℝ ↦ w (γ.extend t)) :=
        hw_cont.comp γ.continuous_extend
      have h0 : w (γ.extend 0) ≤ 0 := by simpa [Path.extend_zero] using hw_neg.le
      have h1 : 0 ≤ w (γ.extend 1) := by simpa [Path.extend_one] using hw2
      obtain ⟨t, ht, hwt⟩ :=
        intermediate_value_Icc zero_le_one hγ_cont.continuousOn ⟨h0, h1⟩
      have hvt : v (γ.extend t) = 0 := by
        have hmem_t : γ ⟨t, ht⟩ ∈ {z | d (a 1) z - d (a 2) z = c23} := hγ ⟨t, ht⟩
        rw [← Path.extend_apply γ ht] at hmem_t
        change f23 (γ.extend t) = c23 at hmem_t
        change f23 (γ.extend t) - c23 = 0
        linarith
      have hut : 0 ≤ u (γ.extend t) := by
        have hs := hsum_nonneg (γ.extend t)
        linarith
      exact hnone (γ.extend t) ⟨hut, hvt.ge, hwt.ge⟩
    have hux : u x < 0 := by
      by_contra! hu_nonneg
      exact hnone x ⟨hu_nonneg, hvx.ge, hwx⟩
    exact ⟨hwx, hux⟩
  have hv0_neg : v (b 0) < 0 := by
    by_contra! hv0_nonneg
    exact hnone (b 0) ⟨hu0, hv0_nonneg, hw0.ge⟩
  have hu0_pos : 0 < u (b 0) := by
    refine lt_of_le_of_ne hu0 (fun h ↦ ?_)
    exact (hv0_neg.not_ge (hL12 (b 0) h.symm).1)
  let seg : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (1 - t) • b 0 + t • b 1
  have hseg_cont : Continuous seg :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hu_seg : Continuous (fun t ↦ u (seg t)) := hu_cont.comp hseg_cont
  have hv_seg : Continuous (fun t ↦ v (seg t)) := hv_cont.comp hseg_cont
  let S : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | u (seg t) ≤ 0 ∨ 0 ≤ v (seg t)}
  have hS_closed : IsClosed S :=
    isClosed_Icc.inter ((isClosed_le hu_seg continuous_const).union
      (isClosed_le continuous_const hv_seg))
  have h1_mem : (1 : ℝ) ∈ S := by
    refine ⟨Set.right_mem_Icc.mpr zero_le_one, Or.inl ?_⟩
    have hseg1 : seg 1 = b 1 := by simp [seg]
    rw [hseg1, hu1]
  have hS_ne : S.Nonempty := ⟨1, h1_mem⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1.1⟩
  let t0 : ℝ := sInf S
  have ht0_mem : t0 ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have ht0_pos : 0 < t0 := by
    refine lt_of_le_of_ne ht0_mem.1.1 (fun h0 ↦ ?_)
    have h0_mem : (0 : ℝ) ∈ S := h0 ▸ ht0_mem
    have hseg0 : seg 0 = b 0 := by simp [seg]
    rcases h0_mem.2 with hu0_le | hv0_ge
    · rw [hseg0] at hu0_le
      exact hu0_pos.not_ge hu0_le
    · rw [hseg0] at hv0_ge
      exact hv0_neg.not_ge hv0_ge
  have hIco_u : Set.Ico (0 : ℝ) t0 ⊆ {t | 0 ≤ u (seg t)} := by
    intro t ht
    have ht_not_mem : t ∉ S := fun hmem ↦ ht.2.not_ge (csInf_le hS_bdd hmem)
    have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le.trans ht0_mem.1.2⟩
    have hnot : ¬ (u (seg t) ≤ 0 ∨ 0 ≤ v (seg t)) := fun h ↦ ht_not_mem ⟨ht_Icc, h⟩
    exact (not_le.mp fun h ↦ hnot (Or.inl h)).le
  have hIco_v : Set.Ico (0 : ℝ) t0 ⊆ {t | v (seg t) ≤ 0} := by
    intro t ht
    have ht_not_mem : t ∉ S := fun hmem ↦ ht.2.not_ge (csInf_le hS_bdd hmem)
    have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le.trans ht0_mem.1.2⟩
    have hnot : ¬ (u (seg t) ≤ 0 ∨ 0 ≤ v (seg t)) := fun h ↦ ht_not_mem ⟨ht_Icc, h⟩
    exact (not_le.mp fun h ↦ hnot (Or.inr h)).le
  have ht0_clos : t0 ∈ closure (Set.Ico (0 : ℝ) t0) := by
    rw [closure_Ico ht0_pos.ne]
    exact Set.right_mem_Icc.mpr ht0_pos.le
  have hu_t0_ge : 0 ≤ u (seg t0) :=
    (isClosed_le continuous_const hu_seg).closure_subset_iff.mpr hIco_u ht0_clos
  have hv_t0_le : v (seg t0) ≤ 0 :=
    (isClosed_le hv_seg continuous_const).closure_subset_iff.mpr hIco_v ht0_clos
  rcases ht0_mem.2 with hu_t0_le | hv_t0_ge
  · have hu_t0 : u (seg t0) = 0 := le_antisymm hu_t0_le hu_t0_ge
    obtain ⟨hv_t0_ge, hw_t0_lt⟩ := hL12 (seg t0) hu_t0
    have hv_t0 : v (seg t0) = 0 := le_antisymm hv_t0_le hv_t0_ge
    have hw_t0_ge := (hL23 (seg t0) hv_t0).1
    exact hw_t0_lt.not_ge hw_t0_ge
  · have hv_t0 : v (seg t0) = 0 := le_antisymm hv_t0_le hv_t0_ge
    have hu_t0_lt := (hL23 (seg t0) hv_t0).2
    exact hu_t0_lt.not_ge hu_t0_ge

private lemma fin2_eq_zero_or_one (j : Fin 2) : j = 0 ∨ j = 1 := by
  fin_cases j <;> decide

private lemma fin3_eq_zero_or_one_or_two (j : Fin 3) : j = 0 ∨ j = 1 ∨ j = 2 := by
  fin_cases j <;> decide

private lemma fin3_pair_SSet_nonempty {X : Type*} {d : X → X → ℝ} {a b : Fin 3 → X}
    (h01 : (HSet d a b 0 1 ∩ hSet d a b 0 1).Nonempty)
    (h12 : (HSet d a b 1 2 ∩ hSet d a b 1 2).Nonempty)
    (h20 : (HSet d a b 2 0 ∩ hSet d a b 2 0).Nonempty)
    {i j : Fin 3} (hij : i ≠ j) :
    (HSet d a b i j ∩ HSet d a b j i).Nonempty := by
  rcases fin3_eq_zero_or_one_or_two i with rfl | rfl | rfl <;>
    rcases fin3_eq_zero_or_one_or_two j with rfl | rfl | rfl
  · exact (hij rfl).elim
  · simpa only [hSet_eq_HSet_swap] using h01
  · obtain ⟨x, hx1, hx2⟩ := h20
    rw [hSet_eq_HSet_swap] at hx2
    exact ⟨x, hx2, hx1⟩
  · obtain ⟨x, hx1, hx2⟩ := h01
    rw [hSet_eq_HSet_swap] at hx2
    exact ⟨x, hx2, hx1⟩
  · exact (hij rfl).elim
  · simpa only [hSet_eq_HSet_swap] using h12
  · simpa only [hSet_eq_HSet_swap] using h20
  · obtain ⟨x, hx1, hx2⟩ := h12
    rw [hSet_eq_HSet_swap] at hx2
    exact ⟨x, hx2, hx1⟩
  · exact (hij rfl).elim

private lemma fin3_triple_HSet_inter_nonempty {X : Type*} {d : X → X → ℝ} {a b : Fin 3 → X}
    (hH : (HSet d a b 0 1 ∩ HSet d a b 1 2 ∩ HSet d a b 2 0).Nonempty)
    (hh : (hSet d a b 0 1 ∩ hSet d a b 1 2 ∩ hSet d a b 2 0).Nonempty)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (HSet d a b i j ∩ HSet d a b j k ∩ HSet d a b k i).Nonempty := by
  rcases fin3_eq_zero_or_one_or_two i with rfl | rfl | rfl <;>
    rcases fin3_eq_zero_or_one_or_two j with rfl | rfl | rfl <;>
    rcases fin3_eq_zero_or_one_or_two k with rfl | rfl | rfl
  all_goals first
    | exact (hij rfl).elim
    | exact (hik rfl).elim
    | exact (hjk rfl).elim
    | (obtain ⟨x, ⟨hx1, hx2⟩, hx3⟩ := hH; exact ⟨x, ⟨by assumption, by assumption⟩, by assumption⟩)
    | (obtain ⟨x, ⟨hx1, hx2⟩, hx3⟩ := hh
       rw [hSet_eq_HSet_swap] at hx1 hx2 hx3
       exact ⟨x, ⟨by assumption, by assumption⟩, by assumption⟩)

/-- A $3$-point bichromatic matching is max-sum under a continuous weight function with
path-connected distance-difference level sets if and only if the five specified cyclic and
pairwise intersections of $H$-sets and $h$-sets are nonempty. -/
theorem isMaxSumMatching_three_iff_five_intersections_of_continuous
    {d : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hd_cont : Continuous (Function.uncurry d)) (hd_conn : HasPathConnectedLevelSets d)
    (a b : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    IsMaxSumMatching d a b ↔
      (HSet d a b 0 1 ∩ HSet d a b 1 2 ∩ HSet d a b 2 0).Nonempty ∧
      (hSet d a b 0 1 ∩ hSet d a b 1 2 ∩ hSet d a b 2 0).Nonempty ∧
      (HSet d a b 0 1 ∩ hSet d a b 0 1).Nonempty ∧
      (HSet d a b 1 2 ∩ hSet d a b 1 2).Nonempty ∧
      (HSet d a b 2 0 ∩ hSet d a b 2 0).Nonempty := by
  constructor
  · intro hM
    refine ⟨nonempty_three_HSet_inter_of_isMaxSumMatching_three hd_cont hd_conn a b hM,
      ?_, ?_, ?_, ?_⟩
    · let τ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
      have hτ0 : τ 0 = 0 := by decide
      have hτ1 : τ 1 = 2 := by decide
      have hτ2 : τ 2 = 1 := by decide
      have hM' := isMaxSumMatching_comp_perm hM τ
      obtain ⟨x, ⟨hx01, hx12⟩, hx20⟩ :=
        nonempty_three_HSet_inter_of_isMaxSumMatching_three hd_cont hd_conn (a ∘ τ) (b ∘ τ) hM'
      have hx0 : x ∈ hSet d a b 0 1 := by
        rw [mem_HSet_iff, Function.comp_apply, Function.comp_apply, hτ2, hτ0] at hx20
        rw [hSet_eq_HSet_swap, mem_HSet_iff]
        exact hx20
      have hx1 : x ∈ hSet d a b 1 2 := by
        rw [mem_HSet_iff, Function.comp_apply, Function.comp_apply, hτ1, hτ2] at hx12
        rw [hSet_eq_HSet_swap, mem_HSet_iff]
        exact hx12
      have hx2 : x ∈ hSet d a b 2 0 := by
        rw [mem_HSet_iff, Function.comp_apply, Function.comp_apply, hτ0, hτ1] at hx01
        rw [hSet_eq_HSet_swap, mem_HSet_iff]
        exact hx01
      exact ⟨x, ⟨hx0, hx1⟩, hx2⟩
    · simpa only [← SSet_def] using nonempty_SSet_of_isTwoLocalMaxSum hM.isTwoLocalMaxSum 0 1
    · simpa only [← SSet_def] using nonempty_SSet_of_isTwoLocalMaxSum hM.isTwoLocalMaxSum 1 2
    · simpa only [← SSet_def] using nonempty_SSet_of_isTwoLocalMaxSum hM.isTwoLocalMaxSum 2 0
  · rintro ⟨hH, hh, h01, h12, h20⟩
    refine isMaxSumMatching_of_forall_cycle_HSet_inter_nonempty fun m hm c hc ↦ ?_
    have hm_le : m ≤ 3 := by
      simpa using Fintype.card_le_of_injective c hc
    interval_cases m
    · have hc01 : c 0 ≠ c 1 := hc.ne (by decide)
      obtain ⟨x, hx0, hx1⟩ := fin3_pair_SSet_nonempty h01 h12 h20 hc01
      refine ⟨x, Set.mem_iInter.mpr fun j ↦ ?_⟩
      rcases fin2_eq_zero_or_one j with rfl | rfl
      · rwa [cycleNext_fin2_zero]
      · rwa [cycleNext_fin2_one]
    · have hc01 : c 0 ≠ c 1 := hc.ne (by decide)
      have hc02 : c 0 ≠ c 2 := hc.ne (by decide)
      have hc12 : c 1 ≠ c 2 := hc.ne (by decide)
      obtain ⟨x, ⟨hx0, hx1⟩, hx2⟩ := fin3_triple_HSet_inter_nonempty hH hh hc01 hc02 hc12
      refine ⟨x, Set.mem_iInter.mpr fun j ↦ ?_⟩
      rcases fin3_eq_zero_or_one_or_two j with rfl | rfl | rfl
      · rwa [cycleNext_fin3_zero]
      · rwa [cycleNext_fin3_one]
      · rwa [cycleNext_fin3_two]

/-- A $3$-point bichromatic matching is max-sum under an admissible planar semimetric if and only
if the five specified cyclic and pairwise intersections of $H$-sets and $h$-sets are nonempty. -/
theorem isMaxSumMatching_three_iff_five_intersections
    {d : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hd : IsAdmissiblePlaneSemimetric d) (a b : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    IsMaxSumMatching d a b ↔
      (HSet d a b 0 1 ∩ HSet d a b 1 2 ∩ HSet d a b 2 0).Nonempty ∧
      (hSet d a b 0 1 ∩ hSet d a b 1 2 ∩ hSet d a b 2 0).Nonempty ∧
      (HSet d a b 0 1 ∩ hSet d a b 0 1).Nonempty ∧
      (HSet d a b 1 2 ∩ hSet d a b 1 2).Nonempty ∧
      (HSet d a b 2 0 ∩ hSet d a b 2 0).Nonempty :=
  isMaxSumMatching_three_iff_five_intersections_of_continuous
    hd.continuous hd.hasPathConnectedLevelSets a b

/-- Under a continuous weight function with path-connected distance-difference level sets, any
three distinct pairs of a max-sum matching have nonempty triangular intersection
`HSet d a b i j ∩ HSet d a b j k ∩ HSet d a b k i`. -/
theorem nonempty_three_HSet_inter_of_isMaxSumMatching_of_continuous {n : ℕ}
    {d : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hd_cont : Continuous (Function.uncurry d)) (hd_conn : HasPathConnectedLevelSets d)
    {a b : Fin n → EuclideanSpace ℝ (Fin 2)} (hM : IsMaxSumMatching d a b)
    {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (HSet d a b i j ∩ HSet d a b j k ∩ HSet d a b k i).Nonempty := by
  let idx : Fin 3 → Fin n := ![i, j, k]
  have hidx : Function.Injective idx := by
    intro p q hpq
    fin_cases p <;> fin_cases q <;>
      first | rfl | exact (hij hpq).elim | exact (hij hpq.symm).elim |
        exact (hik hpq).elim | exact (hik hpq.symm).elim |
        exact (hjk hpq).elim | exact (hjk hpq.symm).elim
  have hM' : IsMaxSumMatching d (a ∘ idx) (b ∘ idx) := by
    rw [isMaxSumMatching_iff_forall_cycleGain_le_zero]
    intro m hm c hc
    have hcg := (isMaxSumMatching_iff_forall_cycleGain_le_zero d a b).mp hM
      m hm (idx ∘ c) (hidx.comp hc)
    simpa only [cycleGain_def, Function.comp_apply] using hcg
  obtain ⟨x, ⟨hx01, hx12⟩, hx20⟩ :=
    ((isMaxSumMatching_three_iff_five_intersections_of_continuous hd_cont hd_conn
      (a ∘ idx) (b ∘ idx)).mp hM').1
  have hidx0 : idx 0 = i := rfl
  have hidx1 : idx 1 = j := rfl
  have hidx2 : idx 2 = k := rfl
  refine ⟨x, ⟨?_, ?_⟩, ?_⟩
  · simpa only [mem_HSet_iff, Function.comp_apply, hidx0, hidx1] using hx01
  · simpa only [mem_HSet_iff, Function.comp_apply, hidx1, hidx2] using hx12
  · simpa only [mem_HSet_iff, Function.comp_apply, hidx2, hidx0] using hx20

/-- Under an admissible planar semimetric, any three distinct pairs of a max-sum matching have
nonempty triangular intersection `HSet d a b i j ∩ HSet d a b j k ∩ HSet d a b k i`. -/
theorem nonempty_three_HSet_inter_of_isMaxSumMatching {n : ℕ}
    {d : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hd : IsAdmissiblePlaneSemimetric d)
    {a b : Fin n → EuclideanSpace ℝ (Fin 2)} (hM : IsMaxSumMatching d a b)
    {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (HSet d a b i j ∩ HSet d a b j k ∩ HSet d a b k i).Nonempty :=
  nonempty_three_HSet_inter_of_isMaxSumMatching_of_continuous
    hd.continuous hd.hasPathConnectedLevelSets hM hij hik hjk

end Papers.arxiv_2607_10070

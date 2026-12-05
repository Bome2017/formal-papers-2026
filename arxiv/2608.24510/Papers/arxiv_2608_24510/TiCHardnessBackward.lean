module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leon Kullmann, Phuoc Lucky Trinh, Leon
   Kellerhals, Mitja Krebs, André Nichterlein, Stefan Schmid, "Designing Caterpillars for
   Graphs: Approximation and Hardness", arXiv:2608.24510, https://arxiv.org/abs/2608.24510.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_24510.TiCHardnessClaimB
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith

/-!
# Tree-in-Caterpillar Hardness Backward Direction

This module completes **Lemma `lm:Tree-into-Caterpillar_<=`** (`main.tex:1606-1732`, Claims
(c)–(f)) together with Remark 1 (`main.tex:1733-1740`), building on Claims (a)–(b) in
`TiCHardnessClaimB.lean`: any `(ticDelta n B + 2)`-degree caterpillar `C` achieving
`graphCost (ticTree hn a B) C ≤ ticTargetW n B` under the scaled 3-Partition assumptions yields a
valid 3-partition of `a` into `n` triples of sum `B`. Since every `ticDelta n B`-legged
caterpillar is `(ticDelta n B + 2)`-degree, this simultaneously proves the backward direction for
`TiCLegged`, `TiC`, and `TiCFixedHost`.

## Main results

* `Papers.arxiv_2608_24510.tic_backward_degree_core`: backward direction for any
  `(ticDelta n B + 2)`-degree caterpillar (Claims (a)–(f) + Remark 1).
* `Papers.arxiv_2608_24510.tic_backward_legged_core` (**Lemma `lm:Tree-into-Caterpillar_<=`**):
  backward direction for any `ticDelta n B`-legged caterpillar.
-/

public section

namespace Papers.arxiv_2608_24510

/-! ### Main backward core: Claims (c)–(f), Remark 1, and Lemma `lm:Tree-into-Caterpillar_<=` -/

/-- Helper encapsulating Claims (c)–(e) (`main.tex:1666-1714`) on an optimal layout `L` satisfying
Claims (a)–(b). -/
private theorem tic_backward_claims_cde {n : ℕ} (hn : 1 ≤ n) {a : Fin (3 * n) → ℕ} {B : ℕ}
    (hB : 3 * n + 1 ≤ B) (hsum : ∑ i : Fin (3 * n), a i = n * B)
    (ha_lb : ∀ i, ticLambda n + 3 * n + 5 ≤ a i)
    (ha_4 : ∀ i, B + 4 * ticLambda n + 4 ≤ 4 * a i)
    {L : CaterpillarLayout (TiCV a B)}
    (hopt : IsOptimalFor (degreeCaterpillars (TiCV a B) (ticDelta n B + 2))
      (ticTree hn a B) L.toSimpleGraph)
    (hcost : graphCost (ticTree hn a B) L.toSimpleGraph ≤ ticTargetW n B)
    (hsp_b : ∀ j : Fin n, L.IsSpine (.beta j))
    (hsp_bs : ∀ k : Fin (ticK1 n B), L.IsSpine (.betaStar k))
    (hbl_seg : ∀ j r, L.segIdx (.betaLeaf j r) = L.segIdx (.beta j))
    (hbsl_seg : ∀ k r, L.segIdx (.betaStarLeaf k r) = L.segIdx (.betaStar k)) :
    (∀ i : Fin (3 * n), L.IsLeg (.alpha i)) ∧
    (∀ i r, 2 ≤ L.toSimpleGraph.dist (.alpha i) (.alphaLeaf i r)) ∧
    ∃ f : Fin (3 * n) → Fin n,
      (∀ i : Fin (3 * n), L.segIdx (.alpha i) = L.segIdx (.beta (f i))) ∧
      (∀ j : Fin n, (Finset.univ.filter fun i : Fin (3 * n) ↦ f i = j).card = 3) := by
  classical
  have ha_pos : ∀ i, 1 ≤ a i := fun i ↦ by have := ha_lb i; omega
  have hK1_eq := ticK1_eq n B
  have hK2_eq := ticK2_eq n B
  have hB3 : 3 * n + 1 ≤ ticK2 n B + B := by omega
  have h3n_lt_K0 : 3 * n < ticK0 n B := by
    rw [ticK0_eq]; nlinarith
  have hK1_ge5 : 5 ≤ ticK1 n B := by omega
  have hE := ticNumEdges_decomp hn ha_pos hsum hB3
  have hdegL : L.HasMaxDegree (ticDelta n B + 2) :=
    hasMaxDegree_of_isDegreeCaterpillar (mem_degreeCaterpillars.mp (isOptimalFor_iff.mp hopt).1)
  have hnot_leg_b : ∀ j, ¬L.IsLeg (.beta j) := fun j h ↦
    (L.isLeg_iff_not_isSpine _).mp h (hsp_b j)
  have hnot_leg_bs : ∀ k, ¬L.IsLeg (.betaStar k) := fun k h ↦
    (L.isLeg_iff_not_isSpine _).mp h (hsp_bs k)
  -- Injectivity of `segIdx` on `ℬ`
  let posB : Fin n ⊕ Fin (ticK1 n B) → ℕ
    | Sum.inl j => (L.segIdx (.beta j)).val
    | Sum.inr k => (L.segIdx (.betaStar k)).val
  have hposB_inj : Function.Injective posB := by
    intro x y h
    have hseg : L.segIdx (match x with | Sum.inl j => .beta j | Sum.inr k => .betaStar k) =
        L.segIdx (match y with | Sum.inl j => .beta j | Sum.inr k => .betaStar k) :=
      Fin.ext (by cases x <;> cases y <;> simpa [posB] using h)
    have hsp := congrArg L.spineVert hseg
    cases x <;> cases y <;> simp only at hsp
    · rw [(L.isSpine_iff _).mp (hsp_b _), (L.isSpine_iff _).mp (hsp_b _)] at hsp
      cases hsp; rfl
    · rw [(L.isSpine_iff _).mp (hsp_b _), (L.isSpine_iff _).mp (hsp_bs _)] at hsp; cases hsp
    · rw [(L.isSpine_iff _).mp (hsp_bs _), (L.isSpine_iff _).mp (hsp_b _)] at hsp; cases hsp
    · rw [(L.isSpine_iff _).mp (hsp_bs _), (L.isSpine_iff _).mp (hsp_bs _)] at hsp
      cases hsp; rfl
  have hlen_ge : n + ticK1 n B ≤ L.spine.length := by
    have hinj : Function.Injective (fun x : Fin n ⊕ Fin (ticK1 n B) ↦
        match x with
        | Sum.inl j => L.segIdx (.beta j)
        | Sum.inr k => L.segIdx (.betaStar k)) := fun x y h ↦
      hposB_inj (by cases x <;> cases y <;> simpa [posB] using congrArg Fin.val h)
    have hc := Fintype.card_le_of_injective _ hinj
    simpa [Fintype.card_sum] using hc
  -- Exact sums for `betaLeaf` and `betaStarLeaf` (from Claim (b))
  have hT_bl : (∑ j : Fin n, ∑ r : Fin (ticK2 n B),
      L.toSimpleGraph.dist (.beta j) (.betaLeaf j r)) = n * ticK2 n B := by
    have h1 : ∀ j r, L.toSimpleGraph.dist (.beta j) (.betaLeaf j r) = 1 := fun j r ↦ by
      have hleg_bl : L.IsLeg (.betaLeaf j r) := (L.isLeg_iff_not_isSpine _).mpr fun hsp ↦ by
        have := (L.isSpine_iff _).mp hsp
        rw [hbl_seg j r, (L.isSpine_iff _).mp (hsp_b j)] at this; cases this
      rw [L.dist_toSimpleGraph (by simp), hbl_seg j r]
      simp [hnot_leg_b j, hleg_bl]
    simp [h1]
  have hT_bsl : (∑ k : Fin (ticK1 n B), ∑ r : Fin (ticK2 n B + B - 3 * n - 1),
      L.toSimpleGraph.dist (.betaStar k) (.betaStarLeaf k r)) =
      ticK1 n B * (ticK2 n B + B - 3 * n - 1) := by
    have h1 : ∀ k r, L.toSimpleGraph.dist (.betaStar k) (.betaStarLeaf k r) = 1 := fun k r ↦ by
      have hleg_bsl : L.IsLeg (.betaStarLeaf k r) := (L.isLeg_iff_not_isSpine _).mpr fun hsp ↦ by
        have := (L.isSpine_iff _).mp hsp
        rw [hbsl_seg k r, (L.isSpine_iff _).mp (hsp_bs k)] at this; cases this
      rw [L.dist_toSimpleGraph (by simp), hbsl_seg k r]
      simp [hnot_leg_bs k, hleg_bsl]
    simp [h1]
  -- Exact sum of `a i - 1`
  have hsum_am1 : ∑ i : Fin (3 * n), (a i - 1) = ticK0 n B - 3 * n := by
    have h1 : (∑ i : Fin (3 * n), (a i - 1)) + 3 * n = ∑ i : Fin (3 * n), a i := by
      calc (∑ i : Fin (3 * n), (a i - 1)) + 3 * n
          = (∑ i : Fin (3 * n), (a i - 1)) + ∑ _i : Fin (3 * n), (1 : ℕ) := by simp
        _ = ∑ i : Fin (3 * n), ((a i - 1) + 1) := (Finset.sum_add_distrib).symm
        _ = ∑ i : Fin (3 * n), a i :=
            Finset.sum_congr rfl fun i _ ↦ by have := ha_pos i; omega
    rw [ticK0_eq]; omega
  -- Rewrite `hcost` via `graphCost_ticTree`
  rw [graphCost_ticTree, hT_bl, hT_bsl, ticTargetW_eq, hE] at hcost
  -- Spine distances of `beta_0` to all `beta_j` and `betaStar_k`
  have hdist_b : ∀ j : Fin n,
      (if j.val ≠ 0 then L.toSimpleGraph.dist (.beta ⟨0, hn⟩) (.beta j) else 0) =
      Int.natAbs (((L.segIdx (.beta ⟨0, hn⟩)).val : ℤ) - ((L.segIdx (.beta j)).val : ℤ)) := by
    intro j
    by_cases hj : j.val = 0
    · have hjeq : j = ⟨0, hn⟩ := Fin.ext hj; subst hjeq; simp
    · simp only [hj, ne_eq, not_false_eq_true, ↓reduceIte]
      rw [L.dist_toSimpleGraph (fun h ↦ hj (congrArg Fin.val (TiCV.beta.inj h)).symm)]
      simp [hnot_leg_b]
  have hdist_bs : ∀ k : Fin (ticK1 n B),
      L.toSimpleGraph.dist (.beta ⟨0, hn⟩) (.betaStar k) =
      Int.natAbs (((L.segIdx (.beta ⟨0, hn⟩)).val : ℤ) - ((L.segIdx (.betaStar k)).val : ℤ)) := by
    intro k
    rw [L.dist_toSimpleGraph (by simp)]
    simp [hnot_leg_b, hnot_leg_bs]
  -- **Claim (c)** (`main.tex:1666-1682`): no `alpha i` lies on the spine
  have halpha_leg : ∀ i : Fin (3 * n), L.IsLeg (.alpha i) := by
    intro i₀
    by_contra hnot
    have hsp_a : L.IsSpine (.alpha i₀) := by
      by_contra hns; exact hnot ((L.isLeg_iff_not_isSpine _).mpr hns)
    -- `n + ticK1 n B + 1` distinct spine positions: `ℬ ∪ {alpha i₀}`
    let eM : Fin (n + ticK1 n B + 1) ≃ (Fin n ⊕ Fin (ticK1 n B)) ⊕ Unit :=
      (finCongr (by omega)).trans
        ((finSumFinEquiv.symm).trans
          (Equiv.sumCongr finSumFinEquiv.symm
            { toFun := fun _ ↦ (), invFun := fun _ ↦ ⟨0, Nat.zero_lt_one⟩,
              left_inv := fun x ↦ Fin.ext (by omega), right_inv := fun _ ↦ rfl }))
    let fM : Fin (n + ticK1 n B + 1) → ℕ := fun t ↦
      match eM t with
      | Sum.inl x => posB x
      | Sum.inr () => (L.segIdx (.alpha i₀)).val
    have hfM_inj : Function.Injective fM := by
      intro t₁ t₂ h
      apply eM.injective
      cases h1 : eM t₁ with
      | inl x₁ =>
        cases h2 : eM t₂ with
        | inl x₂ =>
          simp only [fM, h1, h2] at h; exact congrArg Sum.inl (hposB_inj h)
        | inr u₂ =>
          simp only [fM, h1, h2] at h
          have hsp_eq : L.spineVert (L.segIdx (.alpha i₀)) =
              L.spineVert (match x₁ with
                | Sum.inl j => L.segIdx (.beta j)
                | Sum.inr k => L.segIdx (.betaStar k)) :=
            congrArg L.spineVert (Fin.ext (by cases x₁ <;> simpa [posB] using h.symm))
          rw [(L.isSpine_iff _).mp hsp_a] at hsp_eq
          cases x₁ with
          | inl j => rw [(L.isSpine_iff _).mp (hsp_b j)] at hsp_eq; cases hsp_eq
          | inr k => rw [(L.isSpine_iff _).mp (hsp_bs k)] at hsp_eq; cases hsp_eq
      | inr u₁ =>
        cases h2 : eM t₂ with
        | inl x₂ =>
          simp only [fM, h1, h2] at h
          have hsp_eq : L.spineVert (L.segIdx (.alpha i₀)) =
              L.spineVert (match x₂ with
                | Sum.inl j => L.segIdx (.beta j)
                | Sum.inr k => L.segIdx (.betaStar k)) :=
            congrArg L.spineVert (Fin.ext (by cases x₂ <;> simpa [posB] using h))
          rw [(L.isSpine_iff _).mp hsp_a] at hsp_eq
          cases x₂ with
          | inl j => rw [(L.isSpine_iff _).mp (hsp_b j)] at hsp_eq; cases hsp_eq
          | inr k => rw [(L.isSpine_iff _).mp (hsp_bs k)] at hsp_eq; cases hsp_eq
        | inr u₂ => rfl
    let c₀ : Fin (n + ticK1 n B + 1) := eM.symm (Sum.inl (Sum.inl ⟨0, hn⟩))
    have hc₀_val : fM c₀ = (L.segIdx (.beta ⟨0, hn⟩)).val := by simp [fM, c₀, posB]
    have hstar_ge := (sum_dist_injective_ge_and_eq fM hfM_inj c₀).1
    have hsum_fM : (∑ t : Fin (n + ticK1 n B + 1), Int.natAbs ((fM c₀ : ℤ) - (fM t : ℤ))) =
        (∑ j : Fin n, if j.val ≠ 0 then L.toSimpleGraph.dist (.beta ⟨0, hn⟩) (.beta j) else 0) +
        (∑ k : Fin (ticK1 n B), L.toSimpleGraph.dist (.beta ⟨0, hn⟩) (.betaStar k)) +
        L.toSimpleGraph.dist (.beta ⟨0, hn⟩) (.alpha i₀) := by
      rw [Fintype.sum_equiv eM _ (fun z ↦ Int.natAbs ((fM c₀ : ℤ) -
        ((match z with | Sum.inl x => posB x | Sum.inr () => (L.segIdx (.alpha i₀)).val : ℕ) : ℤ)))
        (fun _ ↦ rfl)]
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, hc₀_val, posB]
      rw [Finset.sum_congr rfl fun j _ ↦ (hdist_b j).symm,
        Finset.sum_congr rfl fun k _ ↦ (hdist_bs k).symm]
      congr 1
      rw [L.dist_toSimpleGraph (by simp)]
      simp [hnot_leg_b, hnot]
    have hge_other_a : 3 * n - 1 ≤
        ∑ i ∈ Finset.univ.erase i₀, L.toSimpleGraph.dist (.beta ⟨0, hn⟩) (.alpha i) := by
      calc 3 * n - 1 = ∑ _i ∈ Finset.univ.erase i₀, (1 : ℕ) := by simp
        _ ≤ _ := Finset.sum_le_sum fun i _ ↦ dist_ge_one_of_ne L (by simp)
    have hge_al1 : ticK0 n B - 3 * n ≤
        ∑ i : Fin (3 * n), ∑ r : Fin (a i - 1),
          L.toSimpleGraph.dist (.alpha i) (.alphaLeaf i r) := by
      rw [← hsum_am1]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      calc a i - 1 = ∑ _r : Fin (a i - 1), (1 : ℕ) := by simp
        _ ≤ _ := Finset.sum_le_sum fun r _ ↦ dist_ge_one_of_ne L (by simp)
    have hsig_step := sigma_succ (n + ticK1 n B) (by omega)
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)] at hcost
    omega
  -- Every `alphaLeaf i r` has `dist(alpha i, alphaLeaf i r) ≥ 2`
  have hal_dist_ge2 : ∀ i r, 2 ≤ L.toSimpleGraph.dist (.alpha i) (.alphaLeaf i r) := by
    intro i r
    have hdeg_s := (spine_degree_lemma_degree hopt (L.segIdx (.alpha i))).1 (.alpha i)
      ((L.mem_segVerts _ _).mpr rfl)
    have hdeg_a := ticTree_degree_alpha hn a B i (ha_pos i)
    refine dist_ge_two_of_isLeg_ne_spineVert L (halpha_leg i) (by simp) fun heq ↦ ?_
    have hdl := ticTree_degree_alphaLeaf hn a B i r
    have := ha_lb i
    rw [heq] at hdl; omega
  -- Baseline `ℬ`-spine lower bound via `sum_dist_injective_ge_and_eq`
  let eB : Fin (n + ticK1 n B) ≃ Fin n ⊕ Fin (ticK1 n B) := finSumFinEquiv.symm
  let fB : Fin (n + ticK1 n B) → ℕ := fun t ↦ posB (eB t)
  have hfB_inj : Function.Injective fB := hposB_inj.comp eB.injective
  let cB : Fin (n + ticK1 n B) := eB.symm (Sum.inl ⟨0, hn⟩)
  have hcB_val : fB cB = (L.segIdx (.beta ⟨0, hn⟩)).val := by simp [fB, cB, posB]
  have hB_star := sum_dist_injective_ge_and_eq fB hfB_inj cB
  have hsum_fB : (∑ t : Fin (n + ticK1 n B), Int.natAbs ((fB cB : ℤ) - (fB t : ℤ))) =
      (∑ j : Fin n, if j.val ≠ 0 then L.toSimpleGraph.dist (.beta ⟨0, hn⟩) (.beta j) else 0) +
      (∑ k : Fin (ticK1 n B), L.toSimpleGraph.dist (.beta ⟨0, hn⟩) (.betaStar k)) := by
    rw [Fintype.sum_equiv eB _ (fun x ↦ Int.natAbs ((fB cB : ℤ) - (posB x : ℤ))) (fun _ ↦ rfl)]
    rw [Fintype.sum_sum_type]
    simp only [hcB_val, posB]
    rw [Finset.sum_congr rfl fun j _ ↦ (hdist_b j).symm,
      Finset.sum_congr rfl fun k _ ↦ (hdist_bs k).symm]
  have hB_spine_ge : (n + ticK1 n B - 1) + sigma (n + ticK1 n B) ≤
      (∑ j : Fin n, if j.val ≠ 0 then L.toSimpleGraph.dist (.beta ⟨0, hn⟩) (.beta j) else 0) +
      (∑ k : Fin (ticK1 n B), L.toSimpleGraph.dist (.beta ⟨0, hn⟩) (.betaStar k)) := by
    rw [← hsum_fB]; exact hB_star.1
  -- Excess budget for `alphaLeaf` edges: total `∑ (dist - 2) ≤ ticLambda n`
  have hal_excess_le : (∑ i : Fin (3 * n), ∑ r : Fin (a i - 1),
      (L.toSimpleGraph.dist (.alpha i) (.alphaLeaf i r) - 2)) ≤ ticLambda n := by
    have hge_a : 3 * n ≤ ∑ i : Fin (3 * n), L.toSimpleGraph.dist (.beta ⟨0, hn⟩) (.alpha i) := by
      calc 3 * n = ∑ _i : Fin (3 * n), (1 : ℕ) := by simp
        _ ≤ _ := Finset.sum_le_sum fun i _ ↦ dist_ge_one_of_ne L (by simp)
    have hsplit_al : (∑ i : Fin (3 * n), ∑ r : Fin (a i - 1),
        L.toSimpleGraph.dist (.alpha i) (.alphaLeaf i r)) =
        2 * (ticK0 n B - 3 * n) +
        ∑ i : Fin (3 * n), ∑ r : Fin (a i - 1),
          (L.toSimpleGraph.dist (.alpha i) (.alphaLeaf i r) - 2) := by
      have h1 : ∀ i : Fin (3 * n),
          (∑ r : Fin (a i - 1), L.toSimpleGraph.dist (.alpha i) (.alphaLeaf i r)) =
          2 * (a i - 1) +
          ∑ r : Fin (a i - 1), (L.toSimpleGraph.dist (.alpha i) (.alphaLeaf i r) - 2) := fun i ↦ by
        have h2 : (∑ _r : Fin (a i - 1), (2 : ℕ)) = 2 * (a i - 1) := by simp [Nat.mul_comm]
        rw [← h2, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun r _ ↦ by have := hal_dist_ge2 i r; omega
      rw [Finset.sum_congr rfl fun i _ ↦ h1 i, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_am1]
    omega
  -- Helper: for any subset `S : Finset (Fin (3 * n))` of alphas in segment `p`, at most 2 of their
  -- `alphaLeaf`s outside `L.legs p` can have `dist = 2` (only spine vertices at `p ± 1`)
  have houtside_excess : ∀ (p : Fin L.spine.length) (S : Finset (Fin (3 * n))),
      (∀ i ∈ S, L.segIdx (.alpha i) = p) →
      let outCount := ∑ i ∈ S, (Finset.univ.filter fun r : Fin (a i - 1) ↦
        .alphaLeaf i r ∉ L.legs p).card
      outCount - 2 ≤ ∑ i : Fin (3 * n), ∑ r : Fin (a i - 1),
        (L.toSimpleGraph.dist (.alpha i) (.alphaLeaf i r) - 2) := by
    intro p S hSp
    dsimp only
    let Uout : Finset (TiCV a B) :=
      S.biUnion fun i ↦
        (Finset.univ.filter fun r : Fin (a i - 1) ↦ .alphaLeaf i r ∉ L.legs p).image (.alphaLeaf i)
    have hUout_card : Uout.card =
        ∑ i ∈ S, (Finset.univ.filter fun r : Fin (a i - 1) ↦ .alphaLeaf i r ∉ L.legs p).card := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun i _ ↦
          Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl)
      · intro i₁ _ i₂ _ hne; change Disjoint _ _
        rw [Finset.disjoint_left]; intro v h1 h2
        rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; cases h; exact hne rfl
    let adjSp : Finset (TiCV a B) :=
      (Finset.univ.filter fun q : Fin L.spine.length ↦
        q.val + 1 = p.val ∨ p.val + 1 = q.val).image L.spineVert
    have hadjSp_card : adjSp.card ≤ 2 := by
      have hcard_f : (Finset.univ.filter fun q : Fin L.spine.length ↦
          q.val + 1 = p.val ∨ p.val + 1 = q.val).card ≤ 2 := by
        have hsub : (Finset.univ.filter fun q : Fin L.spine.length ↦
            q.val + 1 = p.val ∨ p.val + 1 = q.val) ⊆
            (Finset.univ.filter fun q : Fin L.spine.length ↦ q.val + 1 = p.val) ∪
            (Finset.univ.filter fun q : Fin L.spine.length ↦ p.val + 1 = q.val) := by
          intro q hq; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ,
            true_and] at hq ⊢; exact hq
        have hc1 : (Finset.univ.filter fun q : Fin L.spine.length ↦ q.val + 1 = p.val).card ≤ 1 :=
          Finset.card_le_one.mpr fun q₁ h1 q₂ h2 ↦ Fin.ext (by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega)
        have hc2 : (Finset.univ.filter fun q : Fin L.spine.length ↦ p.val + 1 = q.val).card ≤ 1 :=
          Finset.card_le_one.mpr fun q₁ h1 q₂ h2 ↦ Fin.ext (by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega)
        exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
      exact (Finset.card_image_le).trans hcard_f
    have hge3 : ∀ i ∈ S, ∀ r : Fin (a i - 1),
        .alphaLeaf i r ∉ L.legs p → .alphaLeaf i r ∉ adjSp →
        1 ≤ L.toSimpleGraph.dist (.alpha i) (.alphaLeaf i r) - 2 := by
      intro i hiS r hnotLeg hnotAdj
      have hseg_a := hSp i hiS
      have hdist := L.dist_toSimpleGraph (show TiCV.alpha i ≠ .alphaLeaf i r by simp)
      rw [hseg_a] at hdist
      simp only [halpha_leg i, ↓reduceIte] at hdist
      by_cases hll : L.IsLeg (.alphaLeaf i r)
      · have hseg_ne : L.segIdx (.alphaLeaf i r) ≠ p := fun h ↦
          hnotLeg ((L.mem_legs_iff_isLeg p _).mpr ⟨h, hll⟩)
        have hval_ne : p.val ≠ (L.segIdx (.alphaLeaf i r)).val := fun h ↦ hseg_ne (Fin.ext h.symm)
        simp only [hll, ↓reduceIte] at hdist; omega
      · have hsp_l : L.IsSpine (.alphaLeaf i r) := by
          by_contra hns; exact hll ((L.isLeg_iff_not_isSpine _).mpr hns)
        have hq_ne_p : L.segIdx (.alphaLeaf i r) ≠ p := fun h ↦ by
          have h1 := hal_dist_ge2 i r
          rw [hdist, h] at h1; simp [hll] at h1
        have hq_not_adj : ¬((L.segIdx (.alphaLeaf i r)).val + 1 = p.val ∨
            p.val + 1 = (L.segIdx (.alphaLeaf i r)).val) := fun h ↦
          hnotAdj (Finset.mem_image.mpr ⟨L.segIdx (.alphaLeaf i r),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, (L.isSpine_iff _).mp hsp_l⟩)
        have hval_ne : (L.segIdx (.alphaLeaf i r)).val ≠ p.val := fun h ↦ hq_ne_p (Fin.ext h)
        simp only [hll, ↓reduceIte] at hdist; omega
    have hfar_card : Uout.card - 2 ≤ (Uout \ adjSp).card := by
      have h1 := Finset.card_sdiff_add_card_inter Uout adjSp
      have h2 : (Uout ∩ adjSp).card ≤ adjSp.card := Finset.card_le_card Finset.inter_subset_right
      omega
    have hfar_eq : (Uout \ adjSp).card = ∑ i ∈ S,
        (Finset.univ.filter fun r : Fin (a i - 1) ↦
          .alphaLeaf i r ∉ L.legs p ∧ .alphaLeaf i r ∉ adjSp).card := by
      have hset : Uout \ adjSp = S.biUnion fun i ↦
          (Finset.univ.filter fun r : Fin (a i - 1) ↦
            .alphaLeaf i r ∉ L.legs p ∧ .alphaLeaf i r ∉ adjSp).image (.alphaLeaf i) := by
        ext v; simp only [Uout, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_image,
          Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨i, hiS, r, hnl, rfl⟩, hna⟩; exact ⟨i, hiS, r, ⟨hnl, hna⟩, rfl⟩
        · rintro ⟨i, hiS, r, ⟨hnl, hna⟩, rfl⟩; exact ⟨⟨i, hiS, r, hnl, rfl⟩, hna⟩
      rw [hset, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun i _ ↦
          Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl)
      · intro i₁ _ i₂ _ hne; change Disjoint _ _
        rw [Finset.disjoint_left]; intro v h1 h2
        rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; cases h; exact hne rfl
    calc (∑ i ∈ S, (Finset.univ.filter fun r : Fin (a i - 1) ↦ .alphaLeaf i r ∉ L.legs p).card) - 2
        = Uout.card - 2 := by rw [hUout_card]
      _ ≤ (Uout \ adjSp).card := hfar_card
      _ = ∑ i ∈ S, (Finset.univ.filter fun r : Fin (a i - 1) ↦
            .alphaLeaf i r ∉ L.legs p ∧ .alphaLeaf i r ∉ adjSp).card := hfar_eq
      _ ≤ ∑ i ∈ S, ∑ r : Fin (a i - 1),
            (L.toSimpleGraph.dist (.alpha i) (.alphaLeaf i r) - 2) := by
          refine Finset.sum_le_sum fun i hiS ↦ ?_
          calc (Finset.univ.filter fun r : Fin (a i - 1) ↦
                .alphaLeaf i r ∉ L.legs p ∧ .alphaLeaf i r ∉ adjSp).card
              = ∑ _r ∈ Finset.univ.filter (fun r : Fin (a i - 1) ↦
                  .alphaLeaf i r ∉ L.legs p ∧ .alphaLeaf i r ∉ adjSp), (1 : ℕ) := by simp
            _ ≤ ∑ r ∈ Finset.univ.filter (fun r : Fin (a i - 1) ↦
                  .alphaLeaf i r ∉ L.legs p ∧ .alphaLeaf i r ∉ adjSp),
                  (L.toSimpleGraph.dist (.alpha i) (.alphaLeaf i r) - 2) :=
                Finset.sum_le_sum fun r hr ↦ by
                  have h := (Finset.mem_filter.mp hr).2; exact hge3 i hiS r h.1 h.2
            _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ S)
  -- Since `L.spine.length ≥ 2`, every spine segment has at least 1 spine neighbor, so
  -- `(L.legs p).card ≤ ticDelta n B + 1`
  have hlegs_le_succ : ∀ p : Fin L.spine.length, (L.legs p).card ≤ ticDelta n B + 1 := by
    intro p
    have hdp := (L.hasMaxDegree_iff (ticDelta n B + 2)).mp hdegL p
    have hsp_nb : 1 ≤
        (if 0 < p.val then 1 else 0) + (if p.val + 1 < L.spine.length then 1 else 0) := by
      have := p.isLt; split_ifs <;> omega
    omega
  -- **Claim (d)** (`main.tex:1684-1697`): every `alpha i` lies in some `beta j`'s segment
  have halpha_under_beta : ∀ i : Fin (3 * n),
      ∃ j : Fin n, L.segIdx (.alpha i) = L.segIdx (.beta j) := by
    intro i
    let p := L.segIdx (.alpha i)
    have hdeg_s := (spine_degree_lemma_degree hopt p).1 (.alpha i) ((L.mem_segVerts _ _).mpr rfl)
    have hdeg_a := ticTree_degree_alpha hn a B i (ha_pos i)
    have ha_ge2 : 2 ≤ a i := by have := ha_lb i; omega
    cases hs : L.spineVert p with
    | beta j =>
      exact ⟨j, by rw [← hs, L.segIdx_spineVert p]⟩
    | alpha i' =>
      exact absurd (by rw [← hs]; exact L.isSpine_spineVert p)
        ((L.isLeg_iff_not_isSpine _).mp (halpha_leg i'))
    | alphaLeaf i' r =>
      have := ticTree_degree_alphaLeaf hn a B i' r; rw [hs] at hdeg_s; omega
    | betaLeaf j r =>
      have := ticTree_degree_betaLeaf hn a B j r; rw [hs] at hdeg_s; omega
    | betaStarLeaf k r =>
      have := ticTree_degree_betaStarLeaf hn a B k r; rw [hs] at hdeg_s; omega
    | betaStar k =>
      exfalso
      have hp_eq : p = L.segIdx (.betaStar k) := by rw [← hs, L.segIdx_spineVert p]
      -- Inside `L.legs p`: `betaStarLeaf k`, `alpha i` (1), and in-legs `alphaLeaf i`
      let S_bsl : Finset (TiCV a B) :=
        (Finset.univ : Finset (Fin (ticK2 n B + B - 3 * n - 1))).image (.betaStarLeaf k)
      let S_in : Finset (TiCV a B) :=
        (Finset.univ.filter fun r : Fin (a i - 1) ↦ .alphaLeaf i r ∈ L.legs p).image (.alphaLeaf i)
      have hsub_all : insert (.alpha i) (S_bsl ∪ S_in) ⊆ L.legs p := by
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_union, S_bsl, S_in, Finset.mem_image,
          Finset.mem_univ, true_and, Finset.mem_filter] at hv
        rcases hv with rfl | ⟨r, rfl⟩ | ⟨r, hr, rfl⟩
        · exact (L.mem_legs_iff_isLeg p _).mpr ⟨rfl, halpha_leg i⟩
        · exact (L.mem_legs p _).mpr ⟨(hbsl_seg k r).trans hp_eq.symm, by rw [hs]; simp⟩
        · exact hr
      have hnot_in : TiCV.alpha i ∉ S_bsl ∪ S_in := by
        simp [S_bsl, S_in]
      have hdisj : Disjoint S_bsl S_in := by
        rw [Finset.disjoint_left]; intro v h1 h2
        rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; cases h
      have hcard_in : (Finset.univ.filter fun r : Fin (a i - 1) ↦ .alphaLeaf i r ∈ L.legs p).card ≤
          3 * n + 1 := by
        have hc := Finset.card_le_card hsub_all
        rw [Finset.card_insert_of_notMem hnot_in, Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
          Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
          Finset.card_univ, Fintype.card_fin] at hc
        have hlp := hlegs_le_succ p
        rw [ticDelta_eq] at hlp; omega
      have hcard_out : ticLambda n + 3 ≤
          (Finset.univ.filter fun r : Fin (a i - 1) ↦ .alphaLeaf i r ∉ L.legs p).card := by
        have htot : (Finset.univ.filter fun r : Fin (a i - 1) ↦ .alphaLeaf i r ∈ L.legs p).card +
            (Finset.univ.filter fun r : Fin (a i - 1) ↦ .alphaLeaf i r ∉ L.legs p).card =
            a i - 1 := by
          rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1)]
          have hun : (Finset.univ.filter fun r : Fin (a i - 1) ↦ .alphaLeaf i r ∈ L.legs p) ∪
              (Finset.univ.filter fun r : Fin (a i - 1) ↦ .alphaLeaf i r ∉ L.legs p) =
              Finset.univ := by ext r; simp [em]
          rw [hun, Finset.card_univ, Fintype.card_fin]
        have := ha_lb i; omega
      have hex := houtside_excess p {i} (fun i' hi' ↦ by rw [Finset.mem_singleton.mp hi'])
      simp only [Finset.sum_singleton] at hex
      omega
  -- Define `f : Fin (3 * n) → Fin n` assigning each `alpha i` to its `beta j`
  let f : Fin (3 * n) → Fin n := fun i ↦ (halpha_under_beta i).choose
  have hf_seg : ∀ i : Fin (3 * n), L.segIdx (.alpha i) = L.segIdx (.beta (f i)) :=
    fun i ↦ (halpha_under_beta i).choose_spec
  -- **Claim (e)** (`main.tex:1699-1714`): at most 3 `alpha i` per `beta j` (hence exactly 3!)
  have hf_card_le3 : ∀ j : Fin n, (Finset.univ.filter fun i : Fin (3 * n) ↦ f i = j).card ≤ 3 := by
    intro j
    by_contra hgt
    have hge4 : 4 ≤ (Finset.univ.filter fun i : Fin (3 * n) ↦ f i = j).card := by omega
    obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hge4
    let p := L.segIdx (.beta j)
    have hSp : ∀ i ∈ S, L.segIdx (.alpha i) = p := fun i hi ↦ by
      have hfij : f i = j := (Finset.mem_filter.mp (hS_sub hi)).2
      rw [hf_seg i, hfij]
    -- Count disjoint elements of `L.legs p`: `betaLeaf j`, `alpha i`, and in-leg `alphaLeaf`
    let S_bl : Finset (TiCV a B) := (Finset.univ : Finset (Fin (ticK2 n B))).image (.betaLeaf j)
    let S_a : Finset (TiCV a B) := S.image TiCV.alpha
    let S_in : Finset (TiCV a B) := S.biUnion fun i ↦
      (Finset.univ.filter fun r : Fin (a i - 1) ↦ .alphaLeaf i r ∈ L.legs p).image (.alphaLeaf i)
    have hsub_p : S_bl ∪ (S_a ∪ S_in) ⊆ L.legs p := by
      intro v hv
      simp only [Finset.mem_union, S_bl, S_a, S_in, Finset.mem_image, Finset.mem_biUnion,
        Finset.mem_univ, true_and, Finset.mem_filter] at hv
      rcases hv with ⟨r, rfl⟩ | ⟨i, hiS, rfl⟩ | ⟨i, _, r, hr, rfl⟩
      · exact (L.mem_legs p _).mpr ⟨hbl_seg j r, by rw [(L.isSpine_iff _).mp (hsp_b j)]; simp⟩
      · exact (L.mem_legs_iff_isLeg p _).mpr ⟨hSp i hiS, halpha_leg i⟩
      · exact hr
    have hd1 : Disjoint S_bl (S_a ∪ S_in) := by
      rw [Finset.disjoint_left]; intro v h1 h2
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      simp only [Finset.mem_union, S_a, S_in, Finset.mem_image, Finset.mem_biUnion] at h2
      rcases h2 with ⟨_, _, h⟩ | ⟨_, _, _, _, h⟩ <;> cases h
    have hd2 : Disjoint S_a S_in := by
      rw [Finset.disjoint_left]; intro v h1 h2
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      simp only [S_in, Finset.mem_biUnion, Finset.mem_image] at h2
      rcases h2 with ⟨_, _, _, _, h⟩; cases h
    have hc_in : S_in.card =
        ∑ i ∈ S, (Finset.univ.filter fun r : Fin (a i - 1) ↦ .alphaLeaf i r ∈ L.legs p).card := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun i _ ↦
          Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl)
      · intro i₁ _ i₂ _ hne; change Disjoint _ _
        rw [Finset.disjoint_left]; intro v h1 h2
        rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; cases h; exact hne rfl
    have hin_le : (∑ i ∈ S, (Finset.univ.filter fun r : Fin (a i - 1) ↦
        .alphaLeaf i r ∈ L.legs p).card) + 3 ≤ B := by
      have hc := Finset.card_le_card hsub_p
      rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2,
        Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
        Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
        Finset.card_univ, Fintype.card_fin, hS_card, hc_in] at hc
      have hlp := hlegs_le_succ p; rw [ticDelta_eq] at hlp; omega
    have hsum_S : B + 4 * ticLambda n + 4 ≤ ∑ i ∈ S, a i := by
      have h4 : 4 * (B + 4 * ticLambda n + 4) ≤ ∑ i ∈ S, (4 * a i) := by
        calc 4 * (B + 4 * ticLambda n + 4) = ∑ _i ∈ S, (B + 4 * ticLambda n + 4) := by
              rw [Finset.sum_const, hS_card, smul_eq_mul]
          _ ≤ ∑ i ∈ S, (4 * a i) := Finset.sum_le_sum fun i _ ↦ ha_4 i
      rw [← Finset.mul_sum] at h4; omega
    have hout_ge : 4 * ticLambda n + 3 ≤
        ∑ i ∈ S, (Finset.univ.filter fun r : Fin (a i - 1) ↦ .alphaLeaf i r ∉ L.legs p).card := by
      have htot : (∑ i ∈ S, (Finset.univ.filter fun r : Fin (a i - 1) ↦
            .alphaLeaf i r ∈ L.legs p).card) +
          (∑ i ∈ S, (Finset.univ.filter fun r : Fin (a i - 1) ↦
            .alphaLeaf i r ∉ L.legs p).card) = ∑ i ∈ S, (a i - 1) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1)]
        have hun : (Finset.univ.filter fun r : Fin (a i - 1) ↦ .alphaLeaf i r ∈ L.legs p) ∪
            (Finset.univ.filter fun r : Fin (a i - 1) ↦ .alphaLeaf i r ∉ L.legs p) =
            Finset.univ := by ext r; simp [em]
        rw [hun, Finset.card_univ, Fintype.card_fin]
      have hsub4 : (∑ i ∈ S, (a i - 1)) + 4 = ∑ i ∈ S, a i := by
        have h1 : (∑ _i ∈ S, (1 : ℕ)) = 4 := by simp [hS_card]
        rw [← h1, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by have := ha_pos i; omega
      omega
    have hex := houtside_excess p S hSp
    omega
  have hf_card : ∀ j : Fin n, (Finset.univ.filter fun i : Fin (3 * n) ↦ f i = j).card = 3 := by
    have hsum_cards : (∑ j : Fin n, (Finset.univ.filter fun i : Fin (3 * n) ↦ f i = j).card) =
        ∑ _j : Fin n, (3 : ℕ) := by
      have hpart : (Finset.univ : Finset (Fin (3 * n))).card =
          ∑ j : Fin n, (Finset.univ.filter fun i : Fin (3 * n) ↦ f i = j).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext i; simp
        · intro j₁ _ j₂ _ hne; change Disjoint _ _
          rw [Finset.disjoint_left]; intro i h1 h2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          exact hne (h1.symm.trans h2)
      simp only [Finset.card_univ, Fintype.card_fin, Finset.sum_const, smul_eq_mul] at hpart ⊢
      omega
    intro j
    by_contra hne
    have hlt : (Finset.univ.filter fun i : Fin (3 * n) ↦ f i = j).card < 3 :=
      lt_of_le_of_ne (hf_card_le3 j) hne
    have hstrict := Finset.sum_lt_sum (fun j' _ ↦ hf_card_le3 j') ⟨j, Finset.mem_univ j, hlt⟩
    omega
  exact ⟨halpha_leg, hal_dist_ge2, f, hf_seg, hf_card⟩

private theorem tic_interval_strict_sub {n K1 baseB baseβ c : ℕ} (hK1 : 5 ≤ K1)
    (hB : (Odd (n + K1) ∧ c = baseB + (n + K1) / 2) ∨
      (Even (n + K1) ∧ (c = baseB + ((n + K1) / 2 - 1) ∨ c = baseB + (n + K1) / 2)))
    (hβ : (Odd n ∧ c = baseβ + n / 2) ∨
      (Even n ∧ (c = baseβ + (n / 2 - 1) ∨ c = baseβ + n / 2))) :
    baseB + 1 ≤ baseβ ∧ baseβ + n ≤ baseB + n + K1 - 1 := by
  rcases hB with ⟨_, h1⟩ | ⟨_, h1 | h1⟩ <;>
  rcases hβ with ⟨_, h2⟩ | ⟨_, h2 | h2⟩ <;> omega

/-- **Backward core for `(ticDelta n B + 2)`-degree caterpillars** (Claims (a)–(f) + Remark 1,
`main.tex:1606-1740`): if `ticTree hn a B` embeds into some `(ticDelta n B + 2)`-degree
caterpillar with cost at most `ticTargetW n B` under the scaled 3-Partition assumptions, then `a`
admits a 3-partition into `n` triples each summing to `B`. -/
theorem tic_backward_degree_core {n : ℕ} (hn : 1 ≤ n) {a : Fin (3 * n) → ℕ} {B : ℕ}
    (hB : 3 * n + 1 ≤ B) (hsum : ∑ i : Fin (3 * n), a i = n * B)
    (ha_lb : ∀ i, ticLambda n + 3 * n + 5 ≤ a i)
    (ha_4 : ∀ i, B + 4 * ticLambda n + 4 ≤ 4 * a i)
    {C₀ : SimpleGraph (TiCV a B)}
    (hC₀_deg : IsDegreeCaterpillar (ticDelta n B + 2) C₀)
    (hC₀_cost : graphCost (ticTree hn a B) C₀ ≤ ticTargetW n B) :
    ∃ f : Fin (3 * n) → Fin n,
      (∀ j : Fin n, (Finset.univ.filter fun i : Fin (3 * n) ↦ f i = j).card = 3) ∧
      (∀ j : Fin n, (∑ i ∈ Finset.univ.filter fun i : Fin (3 * n) ↦ f i = j, a i) = B) := by
  classical
  have ha_pos : ∀ i, 1 ≤ a i := fun i ↦ by have := ha_lb i; omega
  have hK1_eq := ticK1_eq n B
  have hK2_eq := ticK2_eq n B
  have hB3 : 3 * n + 1 ≤ ticK2 n B + B := by omega
  have hK1_ge5 : 5 ≤ ticK1 n B := by
    have h3n_lt_K0 : 3 * n < ticK0 n B := by rw [ticK0_eq]; nlinarith
    omega
  have hE := ticNumEdges_decomp hn ha_pos hsum hB3
  obtain ⟨L, hopt, hcost, hsp_b, hsp_bs, hbl_seg, hbsl_seg⟩ :=
    exists_opt_layout_B_leaves_together hn hB hsum ha_pos hC₀_deg hC₀_cost
  obtain ⟨halpha_leg, hal_dist_ge2, f, hf_seg, hf_card⟩ :=
    tic_backward_claims_cde hn hB hsum ha_lb ha_4 hopt hcost hsp_b hsp_bs hbl_seg hbsl_seg
  have hdegL : L.HasMaxDegree (ticDelta n B + 2) :=
    hasMaxDegree_of_isDegreeCaterpillar (mem_degreeCaterpillars.mp (isOptimalFor_iff.mp hopt).1)
  have hnot_leg_b : ∀ j, ¬L.IsLeg (.beta j) := fun j h ↦
    (L.isLeg_iff_not_isSpine _).mp h (hsp_b j)
  have hnot_leg_bs : ∀ k, ¬L.IsLeg (.betaStar k) := fun k h ↦
    (L.isLeg_iff_not_isSpine _).mp h (hsp_bs k)
  let posB : Fin n ⊕ Fin (ticK1 n B) → ℕ
    | Sum.inl j => (L.segIdx (.beta j)).val
    | Sum.inr k => (L.segIdx (.betaStar k)).val
  have hposB_inj : Function.Injective posB := by
    intro x y h
    have hseg : L.segIdx (match x with | Sum.inl j => .beta j | Sum.inr k => .betaStar k) =
        L.segIdx (match y with | Sum.inl j => .beta j | Sum.inr k => .betaStar k) :=
      Fin.ext (by cases x <;> cases y <;> simpa [posB] using h)
    have hsp := congrArg L.spineVert hseg
    cases x <;> cases y <;> simp only at hsp
    · rw [(L.isSpine_iff _).mp (hsp_b _), (L.isSpine_iff _).mp (hsp_b _)] at hsp; cases hsp; rfl
    · rw [(L.isSpine_iff _).mp (hsp_b _), (L.isSpine_iff _).mp (hsp_bs _)] at hsp; cases hsp
    · rw [(L.isSpine_iff _).mp (hsp_bs _), (L.isSpine_iff _).mp (hsp_b _)] at hsp; cases hsp
    · rw [(L.isSpine_iff _).mp (hsp_bs _), (L.isSpine_iff _).mp (hsp_bs _)] at hsp; cases hsp; rfl
  have hT_bl : (∑ j : Fin n, ∑ r : Fin (ticK2 n B),
      L.toSimpleGraph.dist (.beta j) (.betaLeaf j r)) = n * ticK2 n B := by
    have h1 : ∀ j r, L.toSimpleGraph.dist (.beta j) (.betaLeaf j r) = 1 := fun j r ↦ by
      have hleg_bl : L.IsLeg (.betaLeaf j r) := (L.isLeg_iff_not_isSpine _).mpr fun hsp ↦ by
        have := (L.isSpine_iff _).mp hsp
        rw [hbl_seg j r, (L.isSpine_iff _).mp (hsp_b j)] at this; cases this
      rw [L.dist_toSimpleGraph (by simp), hbl_seg j r]; simp [hnot_leg_b j, hleg_bl]
    simp [h1]
  have hT_bsl : (∑ k : Fin (ticK1 n B), ∑ r : Fin (ticK2 n B + B - 3 * n - 1),
      L.toSimpleGraph.dist (.betaStar k) (.betaStarLeaf k r)) =
      ticK1 n B * (ticK2 n B + B - 3 * n - 1) := by
    have h1 : ∀ k r, L.toSimpleGraph.dist (.betaStar k) (.betaStarLeaf k r) = 1 := fun k r ↦ by
      have hleg_bsl : L.IsLeg (.betaStarLeaf k r) := (L.isLeg_iff_not_isSpine _).mpr fun hsp ↦ by
        have := (L.isSpine_iff _).mp hsp
        rw [hbsl_seg k r, (L.isSpine_iff _).mp (hsp_bs k)] at this; cases this
      rw [L.dist_toSimpleGraph (by simp), hbsl_seg k r]; simp [hnot_leg_bs k, hleg_bsl]
    simp [h1]
  have hsum_am1 : ∑ i : Fin (3 * n), (a i - 1) = ticK0 n B - 3 * n := by
    have h1 : (∑ i : Fin (3 * n), (a i - 1)) + 3 * n = ∑ i : Fin (3 * n), a i := by
      calc (∑ i : Fin (3 * n), (a i - 1)) + 3 * n
          = (∑ i : Fin (3 * n), (a i - 1)) + ∑ _i : Fin (3 * n), (1 : ℕ) := by simp
        _ = ∑ i : Fin (3 * n), ((a i - 1) + 1) := (Finset.sum_add_distrib).symm
        _ = ∑ i : Fin (3 * n), a i := Finset.sum_congr rfl fun i _ ↦ by have := ha_pos i; omega
    rw [ticK0_eq]; omega
  rw [graphCost_ticTree, hT_bl, hT_bsl, ticTargetW_eq, hE] at hcost
  have hdist_b : ∀ j : Fin n,
      (if j.val ≠ 0 then L.toSimpleGraph.dist (.beta ⟨0, hn⟩) (.beta j) else 0) =
      Int.natAbs (((L.segIdx (.beta ⟨0, hn⟩)).val : ℤ) - ((L.segIdx (.beta j)).val : ℤ)) := by
    intro j
    by_cases hj : j.val = 0
    · have hjeq : j = ⟨0, hn⟩ := Fin.ext hj; subst hjeq; simp
    · simp only [hj, ne_eq, not_false_eq_true, ↓reduceIte]
      rw [L.dist_toSimpleGraph (fun h ↦ hj (congrArg Fin.val (TiCV.beta.inj h)).symm)]
      simp [hnot_leg_b]
  have hdist_bs : ∀ k : Fin (ticK1 n B),
      L.toSimpleGraph.dist (.beta ⟨0, hn⟩) (.betaStar k) =
      Int.natAbs (((L.segIdx (.beta ⟨0, hn⟩)).val : ℤ) - ((L.segIdx (.betaStar k)).val : ℤ)) := by
    intro k; rw [L.dist_toSimpleGraph (by simp)]; simp [hnot_leg_b, hnot_leg_bs]
  let eB : Fin (n + ticK1 n B) ≃ Fin n ⊕ Fin (ticK1 n B) := finSumFinEquiv.symm
  let fB : Fin (n + ticK1 n B) → ℕ := fun t ↦ posB (eB t)
  have hfB_inj : Function.Injective fB := hposB_inj.comp eB.injective
  let cB : Fin (n + ticK1 n B) := eB.symm (Sum.inl ⟨0, hn⟩)
  have hcB_val : fB cB = (L.segIdx (.beta ⟨0, hn⟩)).val := by simp [fB, cB, posB]
  have hB_star := sum_dist_injective_ge_and_eq fB hfB_inj cB
  have hsum_fB : (∑ t : Fin (n + ticK1 n B), Int.natAbs ((fB cB : ℤ) - (fB t : ℤ))) =
      (∑ j : Fin n, if j.val ≠ 0 then L.toSimpleGraph.dist (.beta ⟨0, hn⟩) (.beta j) else 0) +
      (∑ k : Fin (ticK1 n B), L.toSimpleGraph.dist (.beta ⟨0, hn⟩) (.betaStar k)) := by
    rw [Fintype.sum_equiv eB _ (fun x ↦ Int.natAbs ((fB cB : ℤ) - (posB x : ℤ))) (fun _ ↦ rfl)]
    rw [Fintype.sum_sum_type]; simp only [hcB_val, posB]
    rw [Finset.sum_congr rfl fun j _ ↦ (hdist_b j).symm,
      Finset.sum_congr rfl fun k _ ↦ (hdist_bs k).symm]
  have hB_spine_ge : (n + ticK1 n B - 1) + sigma (n + ticK1 n B) ≤
      (∑ j : Fin n, if j.val ≠ 0 then L.toSimpleGraph.dist (.beta ⟨0, hn⟩) (.beta j) else 0) +
      (∑ k : Fin (ticK1 n B), L.toSimpleGraph.dist (.beta ⟨0, hn⟩) (.betaStar k)) := by
    rw [← hsum_fB]; exact hB_star.1
  -- **Tightness on `beta_0 - alpha_i`, `ℬ`-spine, and `alphaLeaf` sums**
  let fBeta : Fin n → ℕ := fun j ↦ (L.segIdx (.beta j)).val
  have hfBeta_inj : Function.Injective fBeta := fun j₁ j₂ h ↦ by
    have := @hposB_inj (Sum.inl j₁) (Sum.inl j₂) h; cases this; rfl
  have hBeta_star := sum_dist_injective_ge_and_eq fBeta hfBeta_inj ⟨0, hn⟩
  have hT_a_eq : (∑ i : Fin (3 * n), L.toSimpleGraph.dist (.beta ⟨0, hn⟩) (.alpha i)) =
      3 * n + 3 * ∑ j : Fin n, Int.natAbs ((fBeta ⟨0, hn⟩ : ℤ) - (fBeta j : ℤ)) := by
    have hdist_a : ∀ i : Fin (3 * n),
        L.toSimpleGraph.dist (.beta ⟨0, hn⟩) (.alpha i) =
        1 + Int.natAbs ((fBeta ⟨0, hn⟩ : ℤ) - (fBeta (f i) : ℤ)) := fun i ↦ by
      rw [L.dist_toSimpleGraph (by simp), hf_seg i]
      simp only [hnot_leg_b, halpha_leg i, ↓reduceIte, fBeta]; omega
    rw [Finset.sum_congr rfl fun i _ ↦ hdist_a i, Finset.sum_add_distrib]
    have h3n : (∑ _i : Fin (3 * n), (1 : ℕ)) = 3 * n := by simp
    rw [h3n]
    congr 1
    have hpart : (∑ i : Fin (3 * n), Int.natAbs ((fBeta ⟨0, hn⟩ : ℤ) - (fBeta (f i) : ℤ))) =
        ∑ j : Fin n, ∑ i ∈ Finset.univ.filter fun i : Fin (3 * n) ↦ f i = j,
          Int.natAbs ((fBeta ⟨0, hn⟩ : ℤ) - (fBeta (f i) : ℤ)) := by
      rw [← Finset.sum_biUnion]
      · congr 1; ext i; simp
      · intro j₁ _ j₂ _ hne; change Disjoint _ _
        rw [Finset.disjoint_left]; intro i h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact hne (h1.symm.trans h2)
    rw [hpart, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hc : (∑ i ∈ Finset.univ.filter fun i : Fin (3 * n) ↦ f i = j,
        Int.natAbs ((fBeta ⟨0, hn⟩ : ℤ) - (fBeta (f i) : ℤ))) =
        ∑ _i ∈ Finset.univ.filter fun i : Fin (3 * n) ↦ f i = j,
          Int.natAbs ((fBeta ⟨0, hn⟩ : ℤ) - (fBeta j : ℤ)) :=
      Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
    rw [hc, Finset.sum_const, hf_card j, smul_eq_mul]
  have hal_sum_ge : 2 * (ticK0 n B - 3 * n) ≤
      ∑ i : Fin (3 * n), ∑ r : Fin (a i - 1), L.toSimpleGraph.dist (.alpha i) (.alphaLeaf i r) := by
    rw [← hsum_am1, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    calc 2 * (a i - 1) = ∑ _r : Fin (a i - 1), (2 : ℕ) := by simp [Nat.mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun r _ ↦ hal_dist_ge2 i r
  have hBeta_sum_ge : ticLambda n ≤
      3 * ∑ j : Fin n, Int.natAbs ((fBeta ⟨0, hn⟩ : ℤ) - (fBeta j : ℤ)) := by
    rw [ticLambda_eq]; have := hBeta_star.1; omega
  -- All three inequalities are tight!
  have hB_spine_eq : (∑ t : Fin (n + ticK1 n B), Int.natAbs ((fB cB : ℤ) - (fB t : ℤ))) =
      (n + ticK1 n B - 1) + sigma (n + ticK1 n B) := by
    have := hB_star.1; rw [hT_a_eq] at hcost; omega
  have hBeta_eq : (∑ j : Fin n, Int.natAbs ((fBeta ⟨0, hn⟩ : ℤ) - (fBeta j : ℤ))) =
      (n - 1) + sigma n := by
    have := hBeta_star.1; rw [ticLambda_eq] at hBeta_sum_ge hcost; rw [hT_a_eq] at hcost; omega
  have hal_sum_eq : (∑ i : Fin (3 * n), ∑ r : Fin (a i - 1),
      L.toSimpleGraph.dist (.alpha i) (.alphaLeaf i r)) = 2 * (ticK0 n B - 3 * n) := by
    rw [hT_a_eq] at hcost; omega
  -- Extract contiguous intervals for `ℬ` and `{beta j}` from `sum_dist_injective_ge_and_eq`
  obtain ⟨baseB, hbaseB_rng, hbaseB_mid⟩ := hB_star.2 hB_spine_eq
  obtain ⟨baseβ, hbaseβ_rng, hbaseβ_mid⟩ := hBeta_star.2 hBeta_eq
  rw [hcB_val] at hbaseB_mid
  obtain ⟨hbase_le, hbase_hi⟩ := tic_interval_strict_sub hK1_ge5 hbaseB_mid hbaseβ_mid
  -- Every spine position in `[baseB, baseB + n + ticK1 n B)` is occupied by a `ℬ`-vertex
  have hB_surj : ∀ m : ℕ, baseB ≤ m → m < baseB + n + ticK1 n B →
      ∃ t : Fin (n + ticK1 n B), fB t = m := by
    let imgB : Finset ℕ := Finset.univ.image fB
    have hsub_ico : imgB ⊆ Finset.Ico baseB (baseB + n + ticK1 n B) := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨t, _, rfl⟩
      have := hbaseB_rng t; exact Finset.mem_Ico.mpr ⟨this.1, by omega⟩
    have hcard_eq : imgB.card = (Finset.Ico baseB (baseB + n + ticK1 n B)).card := by
      rw [Finset.card_image_of_injective _ hfB_inj, Finset.card_univ, Fintype.card_fin,
        Nat.card_Ico]; omega
    have himg_eq : imgB = Finset.Ico baseB (baseB + n + ticK1 n B) :=
      Finset.eq_of_subset_of_card_le hsub_ico (le_of_eq hcard_eq.symm)
    intro m hm1 hm2
    have hm_mem : m ∈ imgB := himg_eq ▸ Finset.mem_Ico.mpr ⟨hm1, hm2⟩
    rcases Finset.mem_image.mp hm_mem with ⟨t, _, ht⟩
    exact ⟨t, ht⟩
  have hmaxB_lt : baseB + n + ticK1 n B ≤ L.spine.length := by
    have hpos_sum : 0 < n + ticK1 n B := Nat.add_pos_left hn _
    obtain ⟨t, ht⟩ := hB_surj (baseB + n + ticK1 n B - 1)
      (Nat.le_sub_of_add_le (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hpos_sum baseB))
      (Nat.sub_lt (by rw [Nat.add_assoc]; exact Nat.add_pos_right baseB hpos_sum) Nat.zero_lt_one)
    have hlt : fB t < L.spine.length := by
      dsimp only [fB]; cases eB t with
      | inl j => exact (L.segIdx (.beta j)).isLt
      | inr k => exact (L.segIdx (.betaStar k)).isLt
    omega
  -- Every `beta j` is strictly interior on the spine (`0 < segIdx < len - 1`), so `legs ≤ Δ`
  have hbeta_legs_le : ∀ j : Fin n, (L.legs (L.segIdx (.beta j))).card ≤ ticDelta n B := by
    intro j
    have hr := hbaseβ_rng j
    have hpos : 0 < (L.segIdx (.beta j)).val := by dsimp only [fBeta] at hr; omega
    have hlt : (L.segIdx (.beta j)).val + 1 < L.spine.length := by dsimp only [fBeta] at hr; omega
    have hdp := (L.hasMaxDegree_iff (ticDelta n B + 2)).mp hdegL (L.segIdx (.beta j))
    simp only [hpos, hlt, ↓reduceIte] at hdp
    omega
  -- Every `alphaLeaf i r` has exact distance `2` to `alpha i`
  have hal_dist_eq2 : ∀ i r, L.toSimpleGraph.dist (.alpha i) (.alphaLeaf i r) = 2 := by
    intro i r
    by_contra hne
    have hgt : 2 < L.toSimpleGraph.dist (.alpha i) (.alphaLeaf i r) :=
      lt_of_le_of_ne (hal_dist_ge2 i r) (Ne.symm hne)
    have hinner_lt : 2 * (a i - 1) <
        ∑ r' : Fin (a i - 1), L.toSimpleGraph.dist (.alpha i) (.alphaLeaf i r') := by
      calc 2 * (a i - 1) = ∑ _r' : Fin (a i - 1), (2 : ℕ) := by simp [Nat.mul_comm]
        _ < _ := Finset.sum_lt_sum (fun r' _ ↦ hal_dist_ge2 i r') ⟨r, Finset.mem_univ r, hgt⟩
    have houter_lt : 2 * (ticK0 n B - 3 * n) <
        ∑ i' : Fin (3 * n), ∑ r' : Fin (a i' - 1),
          L.toSimpleGraph.dist (.alpha i') (.alphaLeaf i' r') := by
      rw [← hsum_am1, Finset.mul_sum]
      exact Finset.sum_lt_sum (fun i' _ ↦ by
        calc 2 * (a i' - 1) = ∑ _r' : Fin (a i' - 1), (2 : ℕ) := by simp [Nat.mul_comm]
          _ ≤ _ := Finset.sum_le_sum fun r' _ ↦ hal_dist_ge2 i' r')
        ⟨i, Finset.mem_univ i, hinner_lt⟩
    omega
  -- **Claim (f)** (`main.tex:1716-1731`): every `alphaLeaf i r` lies in `L.legs` of `beta (f i)`
  have hal_in_legs : ∀ i r, .alphaLeaf i r ∈ L.legs (L.segIdx (.beta (f i))) := by
    intro i r
    have hdist2 := hal_dist_eq2 i r
    rw [L.dist_toSimpleGraph (by simp), hf_seg i] at hdist2
    simp only [halpha_leg i, ↓reduceIte] at hdist2
    by_cases hll : L.IsLeg (.alphaLeaf i r)
    · simp only [hll, ↓reduceIte] at hdist2
      have hseg_eq : L.segIdx (.alphaLeaf i r) = L.segIdx (.beta (f i)) := Fin.ext (by omega)
      exact (L.mem_legs_iff_isLeg _ _).mpr ⟨hseg_eq, hll⟩
    · exfalso
      simp only [hll, ↓reduceIte] at hdist2
      have hsp_l : L.IsSpine (.alphaLeaf i r) := by
        by_contra hns; exact hll ((L.isLeg_iff_not_isSpine _).mpr hns)
      have hr := hbaseβ_rng (f i)
      have hq_in : baseB ≤ (L.segIdx (.alphaLeaf i r)).val ∧
          (L.segIdx (.alphaLeaf i r)).val < baseB + n + ticK1 n B := by
        dsimp only [fBeta] at hr; omega
      obtain ⟨t, ht⟩ := hB_surj (L.segIdx (.alphaLeaf i r)).val hq_in.1 hq_in.2
      cases heB : eB t with
      | inl j =>
        have hseg_eq : L.segIdx (.alphaLeaf i r) = L.segIdx (.beta j) :=
          Fin.ext (by dsimp only [fB] at ht; rw [heB] at ht; exact ht.symm)
        have hsp_eq := congrArg L.spineVert hseg_eq
        rw [(L.isSpine_iff _).mp hsp_l, (L.isSpine_iff _).mp (hsp_b j)] at hsp_eq; cases hsp_eq
      | inr k =>
        have hseg_eq : L.segIdx (.alphaLeaf i r) = L.segIdx (.betaStar k) :=
          Fin.ext (by dsimp only [fB] at ht; rw [heB] at ht; exact ht.symm)
        have hsp_eq := congrArg L.spineVert hseg_eq
        rw [(L.isSpine_iff _).mp hsp_l, (L.isSpine_iff _).mp (hsp_bs k)] at hsp_eq; cases hsp_eq
  -- Finally, count legs at each `beta j`: `∑_{f i = j} a i ≤ B`, hence `= B` for all `j`!
  have hf_sum_le : ∀ j : Fin n,
      (∑ i ∈ Finset.univ.filter fun i : Fin (3 * n) ↦ f i = j, a i) ≤ B := by
    intro j
    let p := L.segIdx (.beta j)
    let F := Finset.univ.filter fun i : Fin (3 * n) ↦ f i = j
    let S_bl : Finset (TiCV a B) := (Finset.univ : Finset (Fin (ticK2 n B))).image (.betaLeaf j)
    let S_a : Finset (TiCV a B) := F.image TiCV.alpha
    let S_al : Finset (TiCV a B) := F.biUnion fun i ↦
      (Finset.univ : Finset (Fin (a i - 1))).image (.alphaLeaf i)
    have hsub : S_bl ∪ (S_a ∪ S_al) ⊆ L.legs p := by
      intro v hv
      simp only [Finset.mem_union, S_bl, S_a, S_al, Finset.mem_image, Finset.mem_biUnion,
        Finset.mem_univ, true_and] at hv
      rcases hv with ⟨r, rfl⟩ | ⟨i, hiF, rfl⟩ | ⟨i, hiF, r, rfl⟩
      · exact (L.mem_legs p _).mpr ⟨hbl_seg j r, by rw [(L.isSpine_iff _).mp (hsp_b j)]; simp⟩
      · have hfij : f i = j := (Finset.mem_filter.mp hiF).2
        exact (L.mem_legs_iff_isLeg p _).mpr ⟨by rw [hf_seg i, hfij], halpha_leg i⟩
      · have hfij : f i = j := (Finset.mem_filter.mp hiF).2
        simpa [p, hfij] using hal_in_legs i r
    have hd1 : Disjoint S_bl (S_a ∪ S_al) := by
      rw [Finset.disjoint_left]; intro v h1 h2
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      simp only [Finset.mem_union, S_a, S_al, Finset.mem_image, Finset.mem_biUnion] at h2
      rcases h2 with ⟨_, _, h⟩ | ⟨_, _, _, _, h⟩ <;> cases h
    have hd2 : Disjoint S_a S_al := by
      rw [Finset.disjoint_left]; intro v h1 h2
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      simp only [S_al, Finset.mem_biUnion, Finset.mem_image] at h2
      rcases h2 with ⟨_, _, _, _, h⟩; cases h
    have hc_al : S_al.card = ∑ i ∈ F, (a i - 1) := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun i _ ↦ by
          rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
            Finset.card_univ, Fintype.card_fin]
      · intro i₁ _ i₂ _ hne; change Disjoint _ _
        rw [Finset.disjoint_left]; intro v h1 h2
        rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; cases h; exact hne rfl
    have hc_a_al : S_a.card + S_al.card = ∑ i ∈ F, a i := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl), hc_al]
      have h1 : F.card = ∑ _i ∈ F, (1 : ℕ) := by simp
      rw [h1, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by have := ha_pos i; omega
    have hc := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2,
      Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
      Finset.card_univ, Fintype.card_fin, hc_a_al] at hc
    have hlp := hbeta_legs_le j; rw [ticDelta_eq] at hlp
    dsimp only [p, F] at hc; omega
  refine ⟨f, hf_card, fun j ↦ ?_⟩
  have hsum_all : (∑ j' : Fin n, ∑ i ∈ Finset.univ.filter fun i : Fin (3 * n) ↦ f i = j', a i) =
      ∑ _j' : Fin n, B := by
    have hpart : (∑ i : Fin (3 * n), a i) =
        ∑ j' : Fin n, ∑ i ∈ Finset.univ.filter fun i : Fin (3 * n) ↦ f i = j', a i := by
      rw [← Finset.sum_biUnion]
      · congr 1; ext i; simp
      · intro j₁ _ j₂ _ hne; change Disjoint _ _
        rw [Finset.disjoint_left]; intro i h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact hne (h1.symm.trans h2)
    rw [← hpart, hsum]; simp
  by_contra hne
  have hlt : (∑ i ∈ Finset.univ.filter fun i : Fin (3 * n) ↦ f i = j, a i) < B :=
    lt_of_le_of_ne (hf_sum_le j) hne
  have hstrict := Finset.sum_lt_sum (fun j' _ ↦ hf_sum_le j') ⟨j, Finset.mem_univ j, hlt⟩
  omega

/-- **Lemma `lm:Tree-into-Caterpillar_<=`** (`main.tex:1606-1732`): if `ticTree hn a B` embeds
into some `ticDelta n B`-legged caterpillar with cost at most `ticTargetW n B` under the scaled
3-Partition assumptions, then `a` admits a 3-partition into `n` triples each summing to `B`. -/
theorem tic_backward_legged_core {n : ℕ} (hn : 1 ≤ n) {a : Fin (3 * n) → ℕ} {B : ℕ}
    (hB : 3 * n + 1 ≤ B) (hsum : ∑ i : Fin (3 * n), a i = n * B)
    (ha_lb : ∀ i, ticLambda n + 3 * n + 5 ≤ a i)
    (ha_4 : ∀ i, B + 4 * ticLambda n + 4 ≤ 4 * a i)
    {C₀ : SimpleGraph (TiCV a B)}
    (hC₀_leg : IsLeggedCaterpillar (ticDelta n B) C₀)
    (hC₀_cost : graphCost (ticTree hn a B) C₀ ≤ ticTargetW n B) :
    ∃ f : Fin (3 * n) → Fin n,
      (∀ j : Fin n, (Finset.univ.filter fun i : Fin (3 * n) ↦ f i = j).card = 3) ∧
      (∀ j : Fin n, (∑ i ∈ Finset.univ.filter fun i : Fin (3 * n) ↦ f i = j, a i) = B) :=
  tic_backward_degree_core hn hB hsum ha_lb ha_4
    (isDegreeCaterpillar_add_two_of_isLeggedCaterpillar hC₀_leg) hC₀_cost

end Papers.arxiv_2608_24510

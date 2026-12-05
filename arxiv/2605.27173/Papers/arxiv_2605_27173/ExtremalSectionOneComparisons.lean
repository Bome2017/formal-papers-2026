module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaxu Zhong, Yong Lu, "Sufficient
   conditions for fractional $k$-factor-critical graphs with minimum degree to be
   $k$-factor-critical", arXiv:2605.27173, https://arxiv.org/abs/2605.27173. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2605_27173/README.md.
-/

public import Papers.arxiv_2605_27173.JoinCliqueSpectrum

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Section 1 Extremal Spectral Radius Comparisons

This module formalizes the two Section 1 spectral radius comparison inequalities of Zhong and Lu
(`arXiv:2605.27173`, Section 1):

- `adjSpectralRadius_extremalCriticalGraph_lt_fanLin` (Section 1, `\label{th:1.5.}` remark):
  for $\delta \ge k + 1$, $k \ge 1$, and $n \ge 2\delta - k + 6$,
  $$\rho(K_\delta \vee (K_{n - 2\delta + k - 3} \cup K_3 \cup (\delta - k) K_1))
    < \rho(K_\delta \vee (K_{n - 2\delta + k - 1} \cup (\delta - k + 1) K_1)).$$
- `adjSpectralRadius_extremalCriticalGraph_lt_connected` (Section 1, `\label{th:1.4.}` remark,
  sharpened boundary): for $\delta \ge k + 1$, $k \ge 1$, and $n \ge 2\delta - k + 6$,
  $$\rho(K_\delta \vee (K_{n - 2\delta + k - 3} \cup K_3 \cup (\delta - k) K_1))
    < \rho(K_k \vee (K_{n - k - 3} \cup K_3))$$
  whenever $n \ge 2\delta - k + 7$, $k = 1$, or $\delta \ge k + 2$.
- `not_adjSpectralRadius_extremalCriticalGraph_lt_connected_ten`: explicit counterexample at
  $(n, \delta, k) = (10, 3, 2)$ showing the unguarded boundary case $k \ge 2$, $\delta = k + 1$,
  $n = k + 8$ fails the stated strict inequality.

## Main declarations

- `adjSpectralRadius_extremalCriticalGraph_lt_fanLin`
- `adjSpectralRadius_extremalCriticalGraph_lt_connected`
- `not_adjSpectralRadius_extremalCriticalGraph_lt_connected_ten`

## Source correspondence

Corresponds to `fractional.tex` (`arXiv:2605.27173`):
- Section 1 (`\label{th:1.4.}`, `\label{th:1.5.}` remarks):
  `adjSpectralRadius_extremalCriticalGraph_lt_connected`,
  `adjSpectralRadius_extremalCriticalGraph_lt_fanLin`.

## Formalization Notes

Line 124 of `fractional.tex` (`arXiv:2605.27173`) states
`ρ(extremalCriticalGraph n δ k) < ρ(extremalConnectedCriticalGraph n k)` for all `δ ≥ k + 1`
and `n ≥ 2δ - k + 6`. This fails whenever `k ≥ 2`, `δ = k + 1`, and `n = k + 8`, as witnessed by
`not_adjSpectralRadius_extremalCriticalGraph_lt_connected_ten` at `(n, δ, k) = (10, 3, 2)`
(`ρ(G_δ) > 6.48 > ρ(K_2 ∨ (K_5 ∪ K_3))`). Adding the sharp side condition
`2 * δ + 7 ≤ n + k ∨ k = 1 ∨ k + 2 ≤ δ` repairs the inequality. See
`README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2605_27173

open SimpleGraph Matrix

/-! ### Section 1 Remark 2: Comparing `extremalCriticalGraph` with `extremalFanLinGraph` -/

section Section1FanLin

private lemma card_fin3_ge_one {m : ℕ} (hm : m = 3) :
    (Finset.univ.filter fun b : Fin m ↦ 1 ≤ b.val).card = 2 := by
  subst hm
  decide

/-- **Section 1 Remark Inequality 2**: for `δ ≥ k + 1`, `k ≥ 1`, and `n ≥ 2 * δ - k + 6`,
`ρ(K_δ ∨ (K_{n - 2δ + k - 3} ∪ K_3 ∪ (δ - k) K_1)) < ρ(extremalFanLinGraph n δ k)`. -/
theorem adjSpectralRadius_extremalCriticalGraph_lt_fanLin {n δ k : ℕ}
    (hδ : k + 1 ≤ δ) (hn : 2 * δ + 6 ≤ n + k) :
    (extremalCriticalGraph n δ k).adjSpectralRadius <
      (extremalFanLinGraph n δ k).adjSpectralRadius := by
  let ns : Fin (δ - k + 2) → ℕ := triangleProfile (n + k - 2 * δ - 3) (δ - k) 1
  let V := Fin δ ⊕ Σ i : Fin (δ - k + 2), Fin (ns i)
  let G := joinCliqueUnion δ ns
  let part : V → Option (Fin (δ - k + 2)) := fun v ↦
    match v with
    | .inl _ => none
    | .inr ⟨⟨0, _⟩, _⟩ => some 0
    | .inr ⟨⟨1, _⟩, y⟩ => if y.val < 1 then some 1 else some 0
    | .inr ⟨⟨j + 2, hj⟩, _⟩ => some ⟨j + 2, hj⟩
  let G' : SimpleGraph V :=
    { Adj := fun a b ↦ a ≠ b ∧ (part a = none ∨ part b = none ∨ part a = part b)
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by tauto⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  let _ : DecidableRel G'.Adj := fun a b ↦
    inferInstanceAs (Decidable (a ≠ b ∧ (part a = none ∨ part b = none ∨ part a = part b)))
  have hns0 : ns 0 = n + k - 2 * δ - 3 := rfl
  have hns1 : ns 1 = 3 := rfl
  have hnsj : ∀ j : Fin (δ - k), ns j.succ.succ = 1 := fun _ ↦ rfl
  have hcard_none : Fintype.card {v : V // part v = none} = δ := by
    rw [Fintype.card_subtype]
    have hfil : (Finset.univ.filter fun v : V ↦ part v = none) =
        Finset.univ.image (Sum.inl : Fin δ → V) := by
      ext (u | ⟨i, y⟩)
      · dsimp only [part]; simp
      · rcases i with ⟨_ | _ | j, hj⟩
        · dsimp only [part]
          simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_image,
            reduceCtorEq, and_false, exists_false]
        · dsimp only [part]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          refine ⟨fun h ↦ by split_ifs at h, fun ⟨_, h⟩ ↦ by cases h⟩
        · dsimp only [part]
          simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_image,
            reduceCtorEq, and_false, exists_false]
    rw [hfil, Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ,
      Fintype.card_fin]
  have hcard_some : ∀ i : Fin (δ - k + 2),
      Fintype.card {v : V // part v = some i} =
        Fin.cases (n + k - 2 * δ - 1) (fun _ : Fin (δ - k + 1) ↦ 1) i := by
    intro i
    rw [Fintype.card_subtype]
    rcases i with ⟨_ | _ | m, hm⟩
    · rw [show (⟨0, hm⟩ : Fin (δ - k + 2)) = 0 from rfl, Fin.cases_zero]
      let emb : Fin (n + k - 2 * δ - 3) ⊕ Fin 2 ↪ V :=
        ⟨fun z ↦ match z with
          | .inl x => .inr ⟨0, x⟩
          | .inr b => .inr ⟨1, ⟨b.val + 1, by rw [hns1]; omega⟩⟩,
         fun z₁ z₂ h ↦ by
          rcases z₁ with x₁ | b₁ <;> rcases z₂ with x₂ | b₂
          · exact congrArg Sum.inl (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)
          · have h0 := congrArg Fin.val (Sigma.mk.inj (Sum.inr.inj h)).1
            simp at h0
          · have h0 := congrArg Fin.val (Sigma.mk.inj (Sum.inr.inj h)).1
            simp at h0
          · have heq := Fin.mk.inj (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)
            exact congrArg Sum.inr (Fin.ext (by omega))⟩
      have hfil : (Finset.univ.filter fun v : V ↦ part v = some 0) = Finset.univ.image emb := by
        ext (u | ⟨i', y⟩)
        · dsimp only [part]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, emb,
            reduceCtorEq, false_iff, not_exists]
          intro z hz
          rcases z with x | b <;> cases hz
        · rcases i' with ⟨_ | _ | j, hj⟩
          · dsimp only [part]
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, emb]
            refine ⟨fun _ ↦ ⟨.inl ⟨y.val, y.isLt⟩, rfl⟩, fun _ ↦ trivial⟩
          · dsimp only [part]
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, emb]
            split_ifs with hy1
            · simp only [Option.some.injEq]
              refine ⟨fun h ↦ by have hv := congrArg Fin.val h; simp at hv, ?_⟩
              rintro ⟨x | b, hz⟩
              · have h0 := congrArg Fin.val (Sigma.mk.inj (Sum.inr.inj hz)).1
                simp at h0
              · have hyval := Fin.mk.inj (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj hz)).2)
                omega
            · have hylt : y.val < 3 := Nat.lt_of_lt_of_eq y.isLt (by rfl)
              refine ⟨fun _ ↦ ⟨.inr ⟨y.val - 1, by omega⟩, ?_⟩, fun _ ↦ rfl⟩
              exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext (by simp; omega))))
          · dsimp only [part]
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, emb,
              Option.some.injEq]
            refine ⟨fun h ↦ by have hv := congrArg Fin.val h; simp at hv, ?_⟩
            rintro ⟨x | b, hz⟩
            · have h0 := congrArg Fin.val (Sigma.mk.inj (Sum.inr.inj hz)).1
              simp at h0
            · have h0 := congrArg Fin.val (Sigma.mk.inj (Sum.inr.inj hz)).1
              simp at h0
      rw [hfil, Finset.card_image_of_injective _ emb.injective, Finset.card_univ, Fintype.card_sum,
        Fintype.card_fin, Fintype.card_fin]
      omega
    · rw [show (⟨1, hm⟩ : Fin (δ - k + 2)) = (0 : Fin (δ - k + 1)).succ from rfl, Fin.cases_succ]
      have hfil : (Finset.univ.filter fun v : V ↦
          part v = some (0 : Fin (δ - k + 1)).succ) =
          {.inr ⟨1, ⟨0, by rw [hns1]; omega⟩⟩} := by
        ext (u | ⟨i', y⟩)
        · dsimp only [part]; simp
        · rcases i' with ⟨_ | _ | j, hj⟩
          · dsimp only [part]
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              Option.some.injEq]
            refine ⟨fun h ↦ by have hv := congrArg Fin.val h; simp at hv, fun h ↦ ?_⟩
            have h0 := congrArg Fin.val (Sigma.mk.inj (Sum.inr.inj h)).1
            simp at h0
          · dsimp only [part]
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            split_ifs with hy1
            · refine ⟨fun _ ↦ ?_, fun _ ↦ rfl⟩
              have h0_lt : 0 < ns 1 := by rw [hns1]; omega
              have hyeq : y = ⟨0, h0_lt⟩ := Fin.ext (by dsimp; omega)
              exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq hyeq))
            · simp only [Option.some.injEq]
              refine ⟨fun h ↦ by have hv := congrArg Fin.val h; simp at hv, fun h ↦ ?_⟩
              have hyval := Fin.mk.inj (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)
              omega
          · dsimp only [part]
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              Option.some.injEq]
            refine ⟨fun h ↦ by have hv := congrArg Fin.val h; simp at hv, fun h ↦ ?_⟩
            have h0 := congrArg Fin.val (Sigma.mk.inj (Sum.inr.inj h)).1
            simp at h0
      rw [hfil, Finset.card_singleton]
    · rw [show (⟨m + 2, hm⟩ : Fin (δ - k + 2)) = (⟨m + 1, by omega⟩ : Fin (δ - k + 1)).succ
        from rfl, Fin.cases_succ]
      have hlt_ns : 0 < ns ⟨m + 2, hm⟩ := by
        change 0 < ns (⟨m, by omega⟩ : Fin (δ - k)).succ.succ
        rw [hnsj]; omega
      have hfil : (Finset.univ.filter fun v : V ↦
          part v = some (⟨m + 1, by omega⟩ : Fin (δ - k + 1)).succ) =
          {.inr ⟨⟨m + 2, hm⟩, ⟨0, hlt_ns⟩⟩} := by
        ext (u | ⟨i', y⟩)
        · dsimp only [part]; simp
        · rcases i' with ⟨_ | _ | j, hj⟩
          · dsimp only [part]
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              Option.some.injEq]
            refine ⟨fun h ↦ by have hv := congrArg Fin.val h; simp at hv, fun h ↦ ?_⟩
            have h0 := congrArg Fin.val (Sigma.mk.inj (Sum.inr.inj h)).1
            simp at h0
          · dsimp only [part]
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            split_ifs
            · simp only [Option.some.injEq]
              refine ⟨fun h ↦ by have hv := congrArg Fin.val h; simp at hv, fun h ↦ ?_⟩
              have h0 := congrArg Fin.val (Sigma.mk.inj (Sum.inr.inj h)).1
              simp at h0
            · simp only [Option.some.injEq]
              refine ⟨fun h ↦ by have hv := congrArg Fin.val h; simp at hv, fun h ↦ ?_⟩
              have h0 := congrArg Fin.val (Sigma.mk.inj (Sum.inr.inj h)).1
              simp at h0
          · dsimp only [part]
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Option.some.injEq,
              Finset.mem_singleton]
            constructor
            · intro hjm
              have hv := congrArg Fin.val hjm
              simp only [Fin.val_succ] at hv
              have hjm' : j = m := by omega
              subst hjm'
              have hns_j : ns ⟨j + 2, hj⟩ = 1 := by
                change ns (⟨j, by omega⟩ : Fin (δ - k)).succ.succ = 1
                exact hnsj ⟨j, by omega⟩
              have hy0 : y = ⟨0, hlt_ns⟩ := Fin.ext (by
                have hylt : y.val < 1 := Nat.lt_of_lt_of_eq y.isLt (by exact hns_j)
                dsimp; omega)
              subst hy0
              rfl
            · intro h
              have hv := congrArg Fin.val (Sigma.mk.inj (Sum.inr.inj h)).1
              simp only at hv
              exact Fin.ext (by simp; omega)
      rw [hfil, Finset.card_singleton]
  have hiso : G' ≃g extremalFanLinGraph n δ k :=
    (isoJoinCliqueUnionOfPart G' δ
      (Fin.cases (n + k - 2 * δ - 1) (fun _ : Fin (δ - k + 1) ↦ 1)) part
      (fun _ _ ↦ Iff.rfl) hcard_none hcard_some).trans
      (joinCliqueUnionIsoExtremalJoinClique Fin.cases_zero Fin.cases_succ)
  change G.adjSpectralRadius < (extremalFanLinGraph n δ k).adjSpectralRadius
  rw [← hiso.adjSpectralRadius_eq]
  have : Nontrivial V := by
    rw [← Fintype.one_lt_card_iff_nontrivial, Fintype.card_sum, Fintype.card_fin,
      card_cliqueUnion_verts, sum_triangleProfile]
    omega
  have hirr := (connected_joinCliqueUnion (by omega : 1 ≤ δ) ns).isIrreducible_adjMatrix
  let w : V → ℝ := Matrix.perronVec (G.adjMatrix ℝ)
  have hw_norm : w ⬝ᵥ w = 1 := Matrix.perronVec_dotProduct_self hirr
  have hw_eig : G.adjMatrix ℝ *ᵥ w = G.adjSpectralRadius • w := by
    rw [← perronRoot_adjMatrix_eq]
    exact Matrix.mulVec_perronVec hirr
  have hG_ray : w ⬝ᵥ (G.adjMatrix ℝ *ᵥ w) = G.adjSpectralRadius := by
    rw [hw_eig, dotProduct_smul, smul_eq_mul, hw_norm, mul_one]
  have hG'_ray : w ⬝ᵥ (G'.adjMatrix ℝ *ᵥ w) ≤ G'.adjSpectralRadius := by
    simpa [hw_norm] using G'.adjSpectralRadius_dotProduct_mulVec_le w
  let x : ℝ := perronRightVal δ ns 0
  let z : ℝ := perronRightVal δ ns 1
  have hz_pos : 0 < z := perronRightVal_pos (by omega) (by rw [hns1]; omega)
  have hz_le_x : z ≤ x :=
    perronRightVal_le_of_le (by omega) (by rw [hns1]; omega) (by rw [hns1, hns0]; omega)
  let diff : V → V → ℝ := fun u v ↦ w u * (G'.adjMatrix ℝ u v - G.adjMatrix ℝ u v) * w v
  have hquad_diff : w ⬝ᵥ (G'.adjMatrix ℝ *ᵥ w) - w ⬝ᵥ (G.adjMatrix ℝ *ᵥ w) =
      ∑ u : V, ∑ v : V, diff u v := by
    simp only [dotProduct, Matrix.mulVec, diff, Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    ring
  have hw_0 : ∀ a : Fin (ns 0), w (.inr ⟨0, a⟩) = x :=
    perronVec_joinCliqueUnion_inr (by omega) ns 0
  have hw_1 : ∀ y : Fin (ns 1), w (.inr ⟨1, y⟩) = z :=
    perronVec_joinCliqueUnion_inr (by omega) ns 1
  have hdiff_inl : ∀ (u : Fin δ) (v : V), diff (.inl u) v = 0 := by
    intro u v
    simp only [diff, adjMatrix_apply]
    by_cases huv : (Sum.inl u : V) = v
    · subst huv; simp
    · have hadj' : G'.Adj (.inl u) v := ⟨huv, Or.inl rfl⟩
      have hadj : G.Adj (.inl u) v := by
        rcases v with u' | ⟨i, y⟩
        · exact joinCliqueUnion_adj_inl.mpr fun h ↦ huv (congrArg Sum.inl h)
        · exact joinCliqueUnion_adj_inl_inr u ⟨i, y⟩
      simp [hadj', hadj]
  have hdiff_v_inl : ∀ (u : V) (v : Fin δ), diff u (.inl v) = 0 := by
    intro u v
    simp only [diff, adjMatrix_apply]
    by_cases huv : u = (.inl v : V)
    · subst huv; simp
    · have hadj' : G'.Adj u (.inl v) := ⟨huv, Or.inr (Or.inl rfl)⟩
      have hadj : G.Adj u (.inl v) := by
        rcases u with u' | ⟨i, y⟩
        · exact joinCliqueUnion_adj_inl.mpr fun h ↦ huv (congrArg Sum.inl h)
        · exact joinCliqueUnion_adj_inr_inl ⟨i, y⟩ v
      simp [hadj', hadj]
  have hdiff_tail_l : ∀ (j : Fin (δ - k)) (y : Fin (ns j.succ.succ)) (v : V),
      diff (.inr ⟨j.succ.succ, y⟩) v = 0 := by
    intro j y v
    simp only [diff, adjMatrix_apply]
    rcases v with u | ⟨i', b⟩
    · have hadj' : G'.Adj (.inr ⟨j.succ.succ, y⟩) (.inl u) :=
        ⟨(by intro h; cases h), Or.inr (Or.inl rfl)⟩
      have hadj : G.Adj (.inr ⟨j.succ.succ, y⟩) (.inl u) := joinCliqueUnion_adj_inr_inl _ _
      simp [hadj', hadj]
    · rcases i' with ⟨_ | _ | m, hm⟩
      · have hadj' : ¬ G'.Adj (.inr ⟨j.succ.succ, y⟩) (.inr ⟨0, b⟩) := by
          intro h
          dsimp only [G'] at h
          rcases h.2 with h1 | h2 | h3
          · dsimp only [part] at h1; cases h1
          · dsimp only [part] at h2; cases h2
          · dsimp only [part] at h3; cases h3
        have hadj : ¬ G.Adj (.inr ⟨j.succ.succ, y⟩) (.inr ⟨0, b⟩) := by simp [G]
        simp [hadj', hadj]
      · have hadj' : ¬ G'.Adj (.inr ⟨j.succ.succ, y⟩) (.inr ⟨1, b⟩) := by
          intro h
          dsimp only [G'] at h
          rcases h.2 with h1 | h2 | h3
          · dsimp only [part] at h1; cases h1
          · change (if b.val < 1 then some 1 else some 0) = none at h2
            split_ifs at h2
          · change (some ⟨j.val + 2, by omega⟩ : Option (Fin (δ - k + 2))) =
              (if b.val < 1 then some 1 else some 0) at h3
            split_ifs at h3
            · have hv := congrArg Fin.val (Option.some.inj h3); simp at hv
            · have hv := congrArg Fin.val (Option.some.inj h3); simp at hv
        have hadj : ¬ G.Adj (.inr ⟨j.succ.succ, y⟩) (.inr ⟨1, b⟩) := by
          intro h
          have hv := congrArg Fin.val h.2
          simp at hv
        simp [hadj', hadj]
      · by_cases hjm : j.val = m
        · subst hjm
          have hns_j : ns j.succ.succ = 1 := hnsj j
          have hns_m : ns ⟨j.val + 2, hm⟩ = 1 := hnsj j
          have hsame_idx : (⟨j.val + 2, hm⟩ : Fin (δ - k + 2)) = j.succ.succ := by
            ext; simp [Fin.val_succ]
          have hy0 : y.val = 0 := by
            have hylt : y.val < 1 := Nat.lt_of_lt_of_eq y.isLt hns_j
            omega
          have hb0 : b.val = 0 := by
            have hblt : b.val < 1 := Nat.lt_of_lt_of_eq b.isLt hns_m
            omega
          have hsame_sigma : (⟨j.succ.succ, y⟩ : Σ i, Fin (ns i)) = ⟨⟨j.val + 2, hm⟩, b⟩ := by
            have hgen : ∀ (i₁ i₂ : Fin (δ - k + 2)) (hi : i₁ = i₂)
                (x₁ : Fin (ns i₁)) (x₂ : Fin (ns i₂)), x₁.val = x₂.val →
                (⟨i₁, x₁⟩ : Σ i, Fin (ns i)) = ⟨i₂, x₂⟩ := by
              rintro i₁ _ rfl x₁ x₂ hx
              exact Sigma.ext rfl (heq_of_eq (Fin.ext hx))
            exact hgen _ _ hsame_idx.symm y b (by omega)
          have hsame_v : (Sum.inr ⟨j.succ.succ, y⟩ : V) = .inr ⟨⟨j.val + 2, hm⟩, b⟩ :=
            congrArg Sum.inr hsame_sigma
          rw [hsame_v]
          simp
        · have hadj' : ¬ G'.Adj (.inr ⟨j.succ.succ, y⟩) (.inr ⟨⟨m + 2, hm⟩, b⟩) := by
            intro h
            dsimp only [G'] at h
            rcases h.2 with h1 | h2 | h3
            · dsimp only [part] at h1; cases h1
            · dsimp only [part] at h2; cases h2
            · simp only [part] at h3
              have hv := congrArg Fin.val (Option.some.inj h3)
              simp at hv
              omega
          have hadj : ¬ G.Adj (.inr ⟨j.succ.succ, y⟩) (.inr ⟨⟨m + 2, hm⟩, b⟩) := by
            intro h
            have hv := congrArg Fin.val h.2
            simp [Fin.val_succ] at hv
            omega
          simp [hadj', hadj]
  have hdiff_symm : ∀ u v : V, diff u v = diff v u := fun u v ↦ by
    simp only [diff, adjMatrix_apply, G'.symm.iff, G.symm.iff]
    ring
  have hdiff_tail_r : ∀ (u : V) (j : Fin (δ - k)) (y : Fin (ns j.succ.succ)),
      diff u (.inr ⟨j.succ.succ, y⟩) = 0 := fun u j y ↦
    (hdiff_symm u (.inr ⟨j.succ.succ, y⟩)).trans (hdiff_tail_l j y u)
  have hsum_diff : ∑ u : V, ∑ v : V, diff u v =
      4 * z * (((n + k - 2 * δ - 3 : ℕ) : ℝ) * x - z) := by
    rw [Fintype.sum_sum_type]
    have hl0 : ∑ u : Fin δ, ∑ v : V, diff (.inl u) v = 0 :=
      Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ hdiff_inl u v
    rw [hl0, zero_add, Fintype.sum_sigma, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.succ_zero_eq_one]
    have htail_rows : ∑ j : Fin (δ - k), ∑ y : Fin (ns j.succ.succ), ∑ v : V,
        diff (.inr ⟨j.succ.succ, y⟩) v = 0 :=
      Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun v _ ↦
        hdiff_tail_l j y v
    rw [htail_rows, add_zero]
    have hrow0 : ∑ a : Fin (ns 0), ∑ v : V, diff (.inr ⟨0, a⟩) v =
        ((n + k - 2 * δ - 3 : ℕ) : ℝ) * (2 * (x * z)) := by
      have ha : ∀ a : Fin (ns 0), ∑ v : V, diff (.inr ⟨0, a⟩) v = 2 * (x * z) := by
        intro a
        rw [Fintype.sum_sum_type]
        have hl : ∑ u : Fin δ, diff (.inr ⟨0, a⟩) (.inl u) = 0 :=
          Finset.sum_eq_zero fun u _ ↦ hdiff_v_inl _ u
        rw [hl, zero_add, Fintype.sum_sigma, Fin.sum_univ_succ, Fin.sum_univ_succ,
          Fin.succ_zero_eq_one]
        have ht : ∑ j : Fin (δ - k), ∑ y : Fin (ns j.succ.succ),
            diff (.inr ⟨0, a⟩) (.inr ⟨j.succ.succ, y⟩) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun y _ ↦ hdiff_tail_r _ j y
        have hs0 : ∑ b : Fin (ns 0), diff (.inr ⟨0, a⟩) (.inr ⟨0, b⟩) = 0 := by
          refine Finset.sum_eq_zero fun b _ ↦ ?_
          simp only [diff, adjMatrix_apply]
          by_cases hab : a = b
          · subst hab; simp
          · have hadj' : G'.Adj (.inr ⟨0, a⟩) (.inr ⟨0, b⟩) :=
              ⟨fun h ↦ hab (Fin.ext (Fin.mk.inj
                (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2))), Or.inr (Or.inr rfl)⟩
            have hadj : G.Adj (.inr ⟨0, a⟩) (.inr ⟨0, b⟩) := by simp [G, hab]
            simp [hadj', hadj]
        have hs1 : ∑ b : Fin (ns 1), diff (.inr ⟨0, a⟩) (.inr ⟨1, b⟩) = 2 * (x * z) := by
          have hb : ∀ b : Fin (ns 1), diff (.inr ⟨0, a⟩) (.inr ⟨1, b⟩) =
              if 1 ≤ b.val then x * z else 0 := by
            intro b
            have hpart_a : part (.inr ⟨0, a⟩) = some 0 := rfl
            by_cases hb1 : 1 ≤ b.val
            · have hpart_b : part (.inr ⟨1, b⟩) = some 0 := by
                change (if b.val < 1 then some 1 else some 0) = some 0
                exact ite_eq_right_iff.mpr fun h ↦ by omega
              have hadj' : G'.Adj (.inr ⟨0, a⟩) (.inr ⟨1, b⟩) :=
                ⟨(by intro h; cases h), Or.inr (Or.inr (hpart_a.trans hpart_b.symm))⟩
              have hadj : ¬ G.Adj (.inr ⟨0, a⟩) (.inr ⟨1, b⟩) := by simp [G]
              simp only [diff, adjMatrix_apply,
                ite_eq_left_iff.mpr (fun h ↦ absurd hadj' h),
                ite_eq_right_iff.mpr (fun h ↦ absurd h hadj),
                hw_0, hw_1, hb1, ↓reduceIte]
              ring
            · have hpart_b : part (.inr ⟨1, b⟩) = some 1 := by
                change (if b.val < 1 then some 1 else some 0) = some 1
                exact ite_eq_left_iff.mpr fun h ↦ absurd (by omega : b.val < 1) h
              have hadj' : ¬ G'.Adj (.inr ⟨0, a⟩) (.inr ⟨1, b⟩) := by
                intro h
                dsimp only [G'] at h
                rcases h.2 with h1 | h2 | h3
                · rw [hpart_a] at h1; cases h1
                · rw [hpart_b] at h2; cases h2
                · rw [hpart_a, hpart_b] at h3; cases Option.some.inj h3
              have hadj : ¬ G.Adj (.inr ⟨0, a⟩) (.inr ⟨1, b⟩) := by simp [G]
              simp [diff, adjMatrix_apply, hadj', hadj, hb1]
          simp_rw [hb, ← Finset.sum_filter]
          have hcard : (Finset.univ.filter fun b : Fin (ns 1) ↦ 1 ≤ b.val).card = 2 :=
            card_fin3_ge_one hns1
          rw [Finset.sum_const, hcard, nsmul_eq_mul]
          norm_num
        rw [hs0, hs1, ht, zero_add, add_zero]
      simp only [ha, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hns0, nsmul_eq_mul]
    have hrow1 : ∑ a : Fin (ns 1), ∑ v : V, diff (.inr ⟨1, a⟩) v =
        2 * ((n + k - 2 * δ - 3 : ℕ) : ℝ) * (x * z) - 4 * (z * z) := by
      have ha : ∀ a : Fin (ns 1), ∑ v : V, diff (.inr ⟨1, a⟩) v =
          if 1 ≤ a.val then ((n + k - 2 * δ - 3 : ℕ) : ℝ) * (x * z) - z * z
          else -2 * (z * z) := by
        intro a
        rw [Fintype.sum_sum_type]
        have hl : ∑ u : Fin δ, diff (.inr ⟨1, a⟩) (.inl u) = 0 :=
          Finset.sum_eq_zero fun u _ ↦ hdiff_v_inl _ u
        rw [hl, zero_add, Fintype.sum_sigma, Fin.sum_univ_succ, Fin.sum_univ_succ,
          Fin.succ_zero_eq_one]
        have ht : ∑ j : Fin (δ - k), ∑ y : Fin (ns j.succ.succ),
            diff (.inr ⟨1, a⟩) (.inr ⟨j.succ.succ, y⟩) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun y _ ↦ hdiff_tail_r _ j y
        by_cases ha1 : 1 ≤ a.val
        · have hpart_a : part (.inr ⟨1, a⟩) = some 0 := by
            change (if a.val < 1 then some 1 else some 0) = some 0
            exact ite_eq_right_iff.mpr fun h ↦ by omega
          have hs0 : ∑ b : Fin (ns 0), diff (.inr ⟨1, a⟩) (.inr ⟨0, b⟩) =
              ((n + k - 2 * δ - 3 : ℕ) : ℝ) * (x * z) := by
            have hb : ∀ b : Fin (ns 0), diff (.inr ⟨1, a⟩) (.inr ⟨0, b⟩) = x * z := by
              intro b
              have hadj' : G'.Adj (.inr ⟨1, a⟩) (.inr ⟨0, b⟩) :=
                ⟨(by intro h; cases h), Or.inr (Or.inr hpart_a)⟩
              have hadj : ¬ G.Adj (.inr ⟨1, a⟩) (.inr ⟨0, b⟩) := by simp [G]
              simp only [diff, adjMatrix_apply,
                ite_eq_left_iff.mpr (fun h ↦ absurd hadj' h),
                ite_eq_right_iff.mpr (fun h ↦ absurd h hadj), hw_1, hw_0]
              ring
            simp only [hb, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hns0, nsmul_eq_mul]
          have hs1 : ∑ b : Fin (ns 1), diff (.inr ⟨1, a⟩) (.inr ⟨1, b⟩) = -(z * z) := by
            have hb : ∀ b : Fin (ns 1), diff (.inr ⟨1, a⟩) (.inr ⟨1, b⟩) =
                if b.val < 1 then -(z * z) else 0 := by
              intro b
              by_cases hb0 : b.val < 1
              · have hpart_b : part (.inr ⟨1, b⟩) = some 1 := by
                  change (if b.val < 1 then some 1 else some 0) = some 1
                  exact ite_eq_left_iff.mpr fun h ↦ absurd hb0 h
                have hne : a ≠ b := fun h ↦ by subst h; omega
                have hadj' : ¬ G'.Adj (.inr ⟨1, a⟩) (.inr ⟨1, b⟩) := by
                  intro h
                  dsimp only [G'] at h
                  rcases h.2 with h1 | h2 | h3
                  · rw [hpart_a] at h1; cases h1
                  · rw [hpart_b] at h2; cases h2
                  · rw [hpart_a, hpart_b] at h3; cases Option.some.inj h3
                have hadj : G.Adj (.inr ⟨1, a⟩) (.inr ⟨1, b⟩) := by simp [G, hne]
                simp only [diff, adjMatrix_apply,
                  ite_eq_right_iff.mpr (fun h ↦ absurd h hadj'),
                  ite_eq_left_iff.mpr (fun h ↦ absurd hadj h), hw_1, hb0, ↓reduceIte]
                ring
              · by_cases hab : a = b
                · subst hab; simp [diff, hb0]
                · have hpart_b : part (.inr ⟨1, b⟩) = some 0 := by
                    change (if b.val < 1 then some 1 else some 0) = some 0
                    exact ite_eq_right_iff.mpr fun h ↦ absurd h hb0
                  have hadj' : G'.Adj (.inr ⟨1, a⟩) (.inr ⟨1, b⟩) :=
                    ⟨fun h ↦ hab (Fin.ext (Fin.mk.inj
                      (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2))),
                     Or.inr (Or.inr (hpart_a.trans hpart_b.symm))⟩
                  have hadj : G.Adj (.inr ⟨1, a⟩) (.inr ⟨1, b⟩) := by simp [G, hab]
                  simp [diff, adjMatrix_apply, hadj', hadj, hb0]
            simp_rw [hb, ← Finset.sum_filter]
            have hcard : (Finset.univ.filter fun b : Fin (ns 1) ↦ b.val < 1).card = 1 := by
              let z0 : Fin (ns 1) := ⟨0, by rw [hns1]; omega⟩
              have hfil : (Finset.univ.filter fun b : Fin (ns 1) ↦ b.val < 1) = {z0} := by
                ext b
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
                exact ⟨fun hb ↦ Fin.ext (by dsimp [z0]; omega), fun hb ↦ by subst hb; simp [z0]⟩
              rw [hfil, Finset.card_singleton]
            rw [Finset.sum_const, hcard, one_nsmul]
          rw [hs0, hs1, ht, add_zero, ite_eq_left_iff.mpr fun h ↦ absurd ha1 h]
          ring
        · have hpart_a : part (.inr ⟨1, a⟩) = some 1 := by
            change (if a.val < 1 then some 1 else some 0) = some 1
            exact ite_eq_left_iff.mpr fun h ↦ absurd (by omega : a.val < 1) h
          have hs0 : ∑ b : Fin (ns 0), diff (.inr ⟨1, a⟩) (.inr ⟨0, b⟩) = 0 := by
            refine Finset.sum_eq_zero fun b _ ↦ ?_
            have hadj' : ¬ G'.Adj (.inr ⟨1, a⟩) (.inr ⟨0, b⟩) := by
              intro h
              dsimp only [G'] at h
              rcases h.2 with h1 | h2 | h3
              · rw [hpart_a] at h1; cases h1
              · dsimp only [part] at h2; cases h2
              · rw [hpart_a] at h3; dsimp only [part] at h3; cases Option.some.inj h3
            have hadj : ¬ G.Adj (.inr ⟨1, a⟩) (.inr ⟨0, b⟩) := by simp [G]
            simp [diff, adjMatrix_apply, hadj', hadj]
          have hs1 : ∑ b : Fin (ns 1), diff (.inr ⟨1, a⟩) (.inr ⟨1, b⟩) = -2 * (z * z) := by
            have hb : ∀ b : Fin (ns 1), diff (.inr ⟨1, a⟩) (.inr ⟨1, b⟩) =
                if 1 ≤ b.val then -(z * z) else 0 := by
              intro b
              by_cases hb1 : 1 ≤ b.val
              · have hpart_b : part (.inr ⟨1, b⟩) = some 0 := by
                  change (if b.val < 1 then some 1 else some 0) = some 0
                  exact ite_eq_right_iff.mpr fun h ↦ by omega
                have hne : a ≠ b := fun h ↦ by subst h; omega
                have hadj' : ¬ G'.Adj (.inr ⟨1, a⟩) (.inr ⟨1, b⟩) := by
                  intro h
                  dsimp only [G'] at h
                  rcases h.2 with h1 | h2 | h3
                  · rw [hpart_a] at h1; cases h1
                  · rw [hpart_b] at h2; cases h2
                  · rw [hpart_a, hpart_b] at h3; cases Option.some.inj h3
                have hadj : G.Adj (.inr ⟨1, a⟩) (.inr ⟨1, b⟩) := by simp [G, hne]
                simp only [diff, adjMatrix_apply,
                  ite_eq_right_iff.mpr (fun h ↦ absurd h hadj'),
                  ite_eq_left_iff.mpr (fun h ↦ absurd hadj h), hw_1, hb1, ↓reduceIte]
                ring
              · have hab : a = b := Fin.ext (by omega)
                subst hab
                simp [diff, hb1]
            simp_rw [hb, ← Finset.sum_filter]
            have hcard : (Finset.univ.filter fun b : Fin (ns 1) ↦ 1 ≤ b.val).card = 2 :=
              card_fin3_ge_one hns1
            rw [Finset.sum_const, hcard, nsmul_eq_mul]
            norm_num
          rw [hs0, hs1, ht, zero_add, add_zero, ite_eq_right_iff.mpr fun h ↦ absurd h ha1]
      simp_rw [ha]
      have hsplit1 : ∑ a : Fin (ns 1),
          (if 1 ≤ a.val then ((n + k - 2 * δ - 3 : ℕ) : ℝ) * (x * z) - z * z else -2 * (z * z)) =
          (∑ a ∈ Finset.univ.filter (fun a : Fin (ns 1) ↦ 1 ≤ a.val),
            (((n + k - 2 * δ - 3 : ℕ) : ℝ) * (x * z) - z * z)) +
          (∑ a ∈ Finset.univ.filter (fun a : Fin (ns 1) ↦ ¬ 1 ≤ a.val), (-2 * (z * z))) := by
        rw [Finset.sum_ite]
      have hc1 : (Finset.univ.filter fun a : Fin (ns 1) ↦ 1 ≤ a.val).card = 2 :=
        card_fin3_ge_one hns1
      have hc0 : (Finset.univ.filter fun a : Fin (ns 1) ↦ ¬ 1 ≤ a.val).card = 1 := by
        let z0 : Fin (ns 1) := ⟨0, by rw [hns1]; omega⟩
        have hfil : (Finset.univ.filter fun a : Fin (ns 1) ↦ ¬ 1 ≤ a.val) = {z0} := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun ha ↦ Fin.ext (by dsimp [z0]; omega), fun ha ↦ by subst ha; simp [z0]⟩
        rw [hfil, Finset.card_singleton]
      rw [hsplit1, Finset.sum_const, Finset.sum_const, hc1, hc0, nsmul_eq_mul, one_nsmul]
      norm_num
      ring
    rw [hrow0, hrow1]
    ring
  have hpos_diff : 0 < 4 * z * (((n + k - 2 * δ - 3 : ℕ) : ℝ) * x - z) := by
    have h3 : (3 : ℝ) ≤ ((n + k - 2 * δ - 3 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 3 ≤ n + k - 2 * δ - 3)
    have hdiff_pos : 0 < ((n + k - 2 * δ - 3 : ℕ) : ℝ) * x - z := by nlinarith
    exact mul_pos (mul_pos (by norm_num) hz_pos) hdiff_pos
  linarith

end Section1FanLin

/-! ### Section 1 Remark 1: Comparing `extremalCriticalGraph` with `extremalConnectedCriticalGraph`
-/

section Section1Connected

private lemma coeff_d2_pos {a b k : ℝ} (ha : 3 ≤ a) (hb : 1 ≤ b) (hk : 1 ≤ k)
    (hcase : 4 ≤ a ∨ 2 ≤ b) :
    0 < a * b + 2 * a * k + 3 * a + b * k - 7 * k - 6 := by
  rcases hcase with ha4 | hb2
  · have : 0 ≤ (a - 4) * (b - 1) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  · have : 0 ≤ (a - 3) * (b - 2) := mul_nonneg (by linarith) (by linarith)
    nlinarith

private lemma coeff_d1_pos {a b k : ℝ} (ha : 3 ≤ a) (hb : 1 ≤ b) (hk : 1 ≤ k)
    (hcase : 4 ≤ a ∨ 2 ≤ b) :
    0 < a ^ 2 * b + 3 * a ^ 2 * k + 3 * a ^ 2 + 2 * a * b ^ 2 + 10 * a * b * k + 3 * a * b +
      4 * a * k ^ 2 - 11 * a * k - 9 * a + 4 * b ^ 2 * k + 2 * b * k ^ 2 - 28 * b * k -
      12 * b - 14 * k ^ 2 - 6 * k := by
  rcases hcase with ha4 | hb2
  · have hsum_pos :
        0 < (a - 4) ^ 2 * b + 3 * (a - 4) ^ 2 * k + 3 * (a - 4) ^ 2 + 2 * (a - 4) * (b - 1) ^ 2 +
          10 * (a - 4) * (b - 1) * (k - 1) + 25 * (a - 4) * (b - 1) + 4 * (a - 4) * (k - 1) ^ 2 +
          31 * (a - 4) * (k - 1) + 55 * (a - 4) + 4 * (b - 1) ^ 2 * (k - 1) + 12 * (b - 1) ^ 2 +
          2 * (b - 1) * (k - 1) ^ 2 + 24 * (b - 1) * (k - 1) + 54 * (b - 1) +
          4 * (k - 1) ^ 2 + 22 * (k - 1) + 54 := by positivity
    linarith
  · have hsum_pos :
        0 < (a - 3) ^ 2 * (b - 2) + 3 * (a - 3) ^ 2 * (k - 1) + 8 * (a - 3) ^ 2 +
          2 * (a - 3) * (b - 2) ^ 2 + 10 * (a - 3) * (b - 2) * (k - 1) +
          27 * (a - 3) * (b - 2) + 4 * (a - 3) * (k - 1) ^ 2 + 35 * (a - 3) * (k - 1) +
          66 * (a - 3) + 4 * (b - 2) ^ 2 * (k - 1) + 10 * (b - 2) ^ 2 +
          2 * (b - 2) * (k - 1) ^ 2 + 22 * (b - 2) * (k - 1) + 50 * (b - 2) +
          2 * (k - 1) ^ 2 + 12 * (k - 1) + 46 := by positivity
    linarith

private lemma coeff_d0_pos {a b k : ℝ} (ha : 3 ≤ a) (hb : 1 ≤ b) (hk : 1 ≤ k)
    (hcase : 4 ≤ a ∨ 2 ≤ b) :
    0 < a ^ 3 * k + 6 * a ^ 2 * b * k + 3 * a ^ 2 * k ^ 2 - 4 * a ^ 2 * k + 10 * a * b ^ 2 * k +
      9 * a * b * k ^ 2 - 22 * a * b * k + 2 * a * k ^ 3 - 14 * a * k ^ 2 + 3 * a * k +
      4 * b ^ 3 * k + 4 * b ^ 2 * k ^ 2 - 22 * b ^ 2 * k + b * k ^ 3 - 28 * b * k ^ 2 +
      12 * b * k - 7 * k ^ 3 := by
  rcases hcase with ha4 | hb2
  · have hsum_pos :
        0 < ((a - 4) ^ 3 * (k - 1) + (a - 4) ^ 3 + 6 * (a - 4) ^ 2 * (b - 1) * (k - 1) +
          6 * (a - 4) ^ 2 * (b - 1) + 3 * (a - 4) ^ 2 * (k - 1) ^ 2 +
          20 * (a - 4) ^ 2 * (k - 1) + 17 * (a - 4) ^ 2 + 10 * (a - 4) * (b - 1) ^ 2 * (k - 1) +
          10 * (a - 4) * (b - 1) ^ 2 + 9 * (a - 4) * (b - 1) * (k - 1) ^ 2 +
          64 * (a - 4) * (b - 1) * (k - 1) + 55 * (a - 4) * (b - 1) +
          2 * (a - 4) * (k - 1) ^ 3 + 25 * (a - 4) * (k - 1) ^ 2 + 99 * (a - 4) * (k - 1) +
          76 * (a - 4) + 4 * (b - 1) ^ 3 * (k - 1) + 4 * (b - 1) ^ 3 +
          4 * (b - 1) ^ 2 * (k - 1) ^ 2 + 38 * (b - 1) ^ 2 * (k - 1) + 34 * (b - 1) ^ 2 +
          (b - 1) * (k - 1) ^ 3 + 19 * (b - 1) * (k - 1) ^ 2 + 103 * (b - 1) * (k - 1) +
          85 * (b - 1) + 2 * (k - 1) ^ 3 + 10 * (k - 1) ^ 2 + 68 * (k - 1) + 60) := by positivity
    linarith
  · have hsum_pos :
        0 < ((a - 3) ^ 3 * (k - 1) + (a - 3) ^ 3 + 6 * (a - 3) ^ 2 * (b - 2) * (k - 1) +
          6 * (a - 3) ^ 2 * (b - 2) + 3 * (a - 3) ^ 2 * (k - 1) ^ 2 +
          23 * (a - 3) ^ 2 * (k - 1) + 20 * (a - 3) ^ 2 + 10 * (a - 3) * (b - 2) ^ 2 * (k - 1) +
          10 * (a - 3) * (b - 2) ^ 2 + 9 * (a - 3) * (b - 2) * (k - 1) ^ 2 +
          72 * (a - 3) * (b - 2) * (k - 1) + 63 * (a - 3) * (b - 2) +
          2 * (a - 3) * (k - 1) ^ 3 + 28 * (a - 3) * (k - 1) ^ 2 + 124 * (a - 3) * (k - 1) +
          98 * (a - 3) + 4 * (b - 2) ^ 3 * (k - 1) + 4 * (b - 2) ^ 3 +
          4 * (b - 2) ^ 2 * (k - 1) ^ 2 + 40 * (b - 2) ^ 2 * (k - 1) + 36 * (b - 2) ^ 2 +
          (b - 2) * (k - 1) ^ 3 + 18 * (b - 2) * (k - 1) ^ 2 + 113 * (b - 2) * (k - 1) +
          96 * (b - 2) + (k - 1) ^ 3 + 2 * (k - 1) ^ 2 + 65 * (k - 1) + 64) := by positivity
    linarith

private lemma section1_connected_alg {D k a b P : ℝ} (hk : 1 ≤ k) (ha : 3 ≤ a) (hb : 1 ≤ b)
    (hsharp : 4 ≤ a ∨ 2 ≤ b ∨ (k = 1 ∧ a = 3 ∧ b = 1)) (hDk : k < D)
    (hP : P = D + a + 2 * b - 1)
    (hEq : D * (D + a + 2 * b - k) * (D + a + 2 * b - 3) =
      (a + 2 * b) * k * (D + a + 2 * b - 3) + 3 * k * D) :
    b + a * (k + b) / (D + 2 * b) + 3 * (k + b) / (P - 2) + b * (k + b) / P <
      (a + 2 * b) * k / D + 3 * k / (P - 2) := by
  have hD_pos : 0 < D := by linarith
  have hD2b_pos : 0 < D + 2 * b := by linarith
  have hP2_pos : 0 < P - 2 := by linarith
  have hP_pos : 0 < P := by linarith
  set d : ℝ := D - k
  have hd_pos : 0 < d := by dsimp [d]; linarith
  have hD_sub : D = k + d := by dsimp [d]; ring
  have hP_sub : P = d + k + a + 2 * b - 1 := by rw [hP, hD_sub]; ring
  rw [← sub_pos]
  have hfrac :
      ((a + 2 * b) * k / D + 3 * k / (P - 2)) -
        (b + a * (k + b) / (D + 2 * b) + 3 * (k + b) / (P - 2) + b * (k + b) / P) =
      ((-b * (a + 3 * b + d + k + 2)) *
          (D * (D + a + 2 * b - k) * (D + a + 2 * b - 3) -
            ((a + 2 * b) * k * (D + a + 2 * b - 3) + 3 * k * D)) +
        b * (d ^ 2 * (a * b + 2 * a * k + 3 * a + b * k - 7 * k - 6) +
          d * (a ^ 2 * b + 3 * a ^ 2 * k + 3 * a ^ 2 + 2 * a * b ^ 2 + 10 * a * b * k +
            3 * a * b + 4 * a * k ^ 2 - 11 * a * k - 9 * a + 4 * b ^ 2 * k + 2 * b * k ^ 2 -
            28 * b * k - 12 * b - 14 * k ^ 2 - 6 * k) +
          (a ^ 3 * k + 6 * a ^ 2 * b * k + 3 * a ^ 2 * k ^ 2 - 4 * a ^ 2 * k +
            10 * a * b ^ 2 * k + 9 * a * b * k ^ 2 - 22 * a * b * k + 2 * a * k ^ 3 -
            14 * a * k ^ 2 + 3 * a * k + 4 * b ^ 3 * k + 4 * b ^ 2 * k ^ 2 - 22 * b ^ 2 * k +
            b * k ^ 3 - 28 * b * k ^ 2 + 12 * b * k - 7 * k ^ 3))) /
        (D * (D + 2 * b) * (P - 2) * P) := by
    rw [hD_sub, hP_sub]
    have hne1 : k + d ≠ 0 := by linarith
    have hne2 : k + d + 2 * b ≠ 0 := by linarith
    have hne3 : d + k + a + 2 * b - 1 - 2 ≠ 0 := by linarith
    have hne4 : d + k + a + 2 * b - 1 ≠ 0 := by linarith
    field_simp [hne1, hne2, hne3, hne4]
    ring
  rw [hfrac, hEq, sub_self, mul_zero, zero_add]
  refine div_pos (mul_pos (by linarith) ?_)
    (mul_pos (mul_pos (mul_pos hD_pos hD2b_pos) hP2_pos) hP_pos)
  rcases hsharp with ha4 | hb2 | ⟨rfl, rfl, rfl⟩
  · have hc2 := coeff_d2_pos ha hb hk (Or.inl ha4)
    have hc1 := coeff_d1_pos ha hb hk (Or.inl ha4)
    have hc0 := coeff_d0_pos ha hb hk (Or.inl ha4)
    positivity
  · have hc2 := coeff_d2_pos ha hb hk (Or.inr hb2)
    have hc1 := coeff_d1_pos ha hb hk (Or.inr hb2)
    have hc0 := coeff_d0_pos ha hb hk (Or.inr hb2)
    positivity
  · nlinarith

private def isoJoinCliqueUnionCongr {m₁ m₂ s₁ s₂ : ℕ} {ns₁ : Fin m₁ → ℕ} {ns₂ : Fin m₂ → ℕ}
    (hs : s₁ = s₂) (hm : m₁ = m₂) (hns : ∀ i : Fin m₁, ns₁ i = ns₂ (finCongr hm i)) :
    joinCliqueUnion s₁ ns₁ ≃g joinCliqueUnion s₂ ns₂ := by
  subst hs
  subst hm
  have hns' : ns₁ = ns₂ := funext hns
  subst hns'
  exact SimpleGraph.Iso.refl

/-- **Section 1 Remark Inequality 1 (sharpened repair)**: for `δ ≥ k + 1`, `k ≥ 1`, and
`n ≥ 2 * δ - k + 6`, assuming the sharp side condition `2 * δ + 7 ≤ n + k ∨ k = 1 ∨ k + 2 ≤ δ`,
`ρ(K_δ ∨ (K_{n - 2δ + k - 3} ∪ K_3 ∪ (δ - k) K_1)) < ρ(K_k ∨ (K_{n - k - 3} ∪ K_3))`. -/
theorem adjSpectralRadius_extremalCriticalGraph_lt_connected {n δ k : ℕ} (hk : 1 ≤ k)
    (hδ : k + 1 ≤ δ) (hn : 2 * δ + 6 ≤ n + k)
    (hsharp : 2 * δ + 7 ≤ n + k ∨ k = 1 ∨ k + 2 ≤ δ) :
    (extremalCriticalGraph n δ k).adjSpectralRadius <
      (extremalConnectedCriticalGraph n k).adjSpectralRadius := by
  obtain ⟨b, hb_def⟩ : ∃ b, b = δ - k := ⟨_, rfl⟩
  have hδ_eq : δ = k + b := by omega
  subst hδ_eq
  obtain ⟨a, ha_def⟩ : ∃ a, a = n + k - 2 * (k + b) - 3 := ⟨_, rfl⟩
  have ha3 : 3 ≤ a := by omega
  have hb1 : 1 ≤ b := by omega
  have hsharp' : 4 ≤ a ∨ 2 ≤ b ∨ (k = 1 ∧ a = 3 ∧ b = 1) := by omega
  have hn_eq : n - k - 3 = a + 2 * b := by omega
  let nsδ : Fin (b + 2) → ℕ := triangleProfile a b 1
  let nsc : Fin 2 → ℕ := triangleProfile (a + 2 * b) 0 1
  let Gδ := joinCliqueUnion (k + b) nsδ
  let Gc := joinCliqueUnion k nsc
  have hGδ_iso : extremalCriticalGraph n (k + b) k ≃g Gδ := by
    rw [extremalCriticalGraph_def, joinCliqueWithTriangle_def]
    refine isoJoinCliqueUnionCongr rfl (by omega : k + b - k + 2 = b + 2) fun i ↦ ?_
    induction i using Fin.cases with
    | zero =>
      have h0 : finCongr (by omega : k + b - k + 2 = b + 2) 0 = 0 := rfl
      rw [h0, triangleProfile_zero]
      exact ha_def.symm
    | succ i' =>
      induction i' using Fin.cases with
      | zero =>
        have h1 : finCongr (by omega : k + b - k + 2 = b + 2) (Fin.succ 0) = Fin.succ 0 := rfl
        rw [h1]
        rfl
      | succ j =>
        have hj : finCongr (by omega : k + b - k + 2 = b + 2) j.succ.succ =
            (finCongr (by omega : k + b - k = b) j).succ.succ := rfl
        rw [hj, triangleProfile_succ_succ]
        rfl
  have hGc_iso : extremalConnectedCriticalGraph n k ≃g Gc := by
    rw [extremalConnectedCriticalGraph_def, joinCliqueWithTriangle_def, hn_eq]
  rw [hGδ_iso.adjSpectralRadius_eq, hGc_iso.adjSpectralRadius_eq]
  let ρ : ℝ := Gδ.adjSpectralRadius
  let ρ' : ℝ := Gc.adjSpectralRadius
  have hρ'_gt : (((k + (a + 2 * b) : ℕ) : ℝ) - 1) < ρ' := by
    have hnsc0 : 1 ≤ nsc 0 := by change 1 ≤ a + 2 * b; omega
    have hnsc1 : 1 ≤ nsc 1 := by change 1 ≤ 3; omega
    have hlt := lt_adjSpectralRadius_joinCliqueUnion_of_clique (s := k) (ns := nsc)
      hk (i := 0) hnsc0 ⟨1, by decide, hnsc1⟩
    change ((k + (a + 2 * b) : ℕ) : ℝ) - 1 < ρ' at hlt
    exact hlt
  let D : ℝ := ρ' - ((a : ℝ) + 2 * (b : ℝ) - 1)
  have hDk : (k : ℝ) < D := by
    dsimp [D]
    have hcast : ((k + (a + 2 * b) : ℕ) : ℝ) = (k : ℝ) + (a : ℝ) + 2 * (b : ℝ) := by
      push_cast; ring
    rw [hcast] at hρ'_gt
    linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb1
  have hD_pos : 0 < D := by linarith
  have hρ'_eq : ρ' = D + (a : ℝ) + 2 * (b : ℝ) - 1 := by dsimp [D]; ring
  have hρ'2_pos : 0 < ρ' - 2 := by
    have ha_r : (3 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha3
    have hb_r : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb1
    have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hρ'_pos : 0 < ρ' := by linarith
  have hD2b_pos : 0 < D + 2 * (b : ℝ) := by linarith
  have hsum_c : 1 ≤ ∑ i : Fin 2, nsc i := by
    rw [Fin.sum_univ_two]
    have : nsc 0 = a + 2 * b := rfl
    omega
  have hyc_pos : 0 < perronLeftVal k nsc := perronLeftVal_pos hk hsum_c
  have heqc_l := perron_joinCliqueUnion_eq_left hk hsum_c
  have heqc_0 := perron_joinCliqueUnion_eq_right (s := k) (ns := nsc) hk (i := 0)
    (show 1 ≤ a + 2 * b by omega)
  have heqc_1 := perron_joinCliqueUnion_eq_right (s := k) (ns := nsc) hk (i := 1)
    (show 1 ≤ 3 by omega)
  rw [Fin.sum_univ_two] at heqc_l
  have hnsc0 : (nsc 0 : ℝ) = (a : ℝ) + 2 * (b : ℝ) := by
    change ((a + 2 * b : ℕ) : ℝ) = _; push_cast; ring
  have hnsc1 : (nsc 1 : ℝ) = 3 := by change ((3 : ℕ) : ℝ) = 3; norm_num
  rw [hnsc0, hnsc1] at heqc_l
  rw [hnsc0] at heqc_0
  rw [hnsc1] at heqc_1
  have hxc0_eq : perronRightVal k nsc 0 = (k : ℝ) * perronLeftVal k nsc / D := by
    rw [eq_div_iff (ne_of_gt hD_pos)]
    dsimp [D, ρ']
    linarith
  have hxc1_eq : perronRightVal k nsc 1 = (k : ℝ) * perronLeftVal k nsc / (ρ' - 2) := by
    rw [eq_div_iff (ne_of_gt hρ'2_pos)]
    dsimp [ρ']
    linarith
  have hGc_bal : ρ' - (k : ℝ) + 1 =
      ((a : ℝ) + 2 * (b : ℝ)) * (k : ℝ) / D + 3 * (k : ℝ) / (ρ' - 2) := by
    have hmul : (ρ' - (k : ℝ) + 1) * perronLeftVal k nsc =
        (((a : ℝ) + 2 * (b : ℝ)) * (k : ℝ) / D + 3 * (k : ℝ) / (ρ' - 2)) *
          perronLeftVal k nsc := by
      have hd1 : ((a : ℝ) + 2 * (b : ℝ)) * ((k : ℝ) * perronLeftVal k nsc / D) =
          (((a : ℝ) + 2 * (b : ℝ)) * (k : ℝ) / D) * perronLeftVal k nsc := by ring
      have hd2 : 3 * ((k : ℝ) * perronLeftVal k nsc / (ρ' - 2)) =
          (3 * (k : ℝ) / (ρ' - 2)) * perronLeftVal k nsc := by ring
      dsimp [ρ'] at heqc_l ⊢
      rw [hxc0_eq, hxc1_eq, hd1, hd2] at heqc_l
      linarith
    exact mul_right_cancel₀ (ne_of_gt hyc_pos) hmul
  have hEq_alg : D * (D + (a : ℝ) + 2 * (b : ℝ) - (k : ℝ)) *
      (D + (a : ℝ) + 2 * (b : ℝ) - 3) =
      ((a : ℝ) + 2 * (b : ℝ)) * (k : ℝ) * (D + (a : ℝ) + 2 * (b : ℝ) - 3) + 3 * (k : ℝ) * D := by
    have h1 : ρ' - (k : ℝ) + 1 = D + (a : ℝ) + 2 * (b : ℝ) - (k : ℝ) := by linarith
    have h2 : ρ' - 2 = D + (a : ℝ) + 2 * (b : ℝ) - 3 := by linarith
    rw [h1, h2] at hGc_bal
    have hne1 : D ≠ 0 := ne_of_gt hD_pos
    have hne2 : D + (a : ℝ) + 2 * (b : ℝ) - 3 ≠ 0 := by linarith
    field_simp [hne1, hne2] at hGc_bal
    linarith
  by_contra hle
  push Not at hle
  have hsum_δ : 1 ≤ ∑ i : Fin (b + 2), nsδ i := by
    dsimp [nsδ]; rw [sum_triangleProfile]; omega
  have hyδ_pos : 0 < perronLeftVal (k + b) nsδ := perronLeftVal_pos (by omega) hsum_δ
  have heqδ_l := perron_joinCliqueUnion_eq_left (by omega : 1 ≤ k + b) hsum_δ
  have heqδ_0 := perron_joinCliqueUnion_eq_right (s := k + b) (ns := nsδ) (by omega) (i := 0)
    (show 1 ≤ a by omega)
  have heqδ_1 := perron_joinCliqueUnion_eq_right (s := k + b) (ns := nsδ) (by omega) (i := 1)
    (show 1 ≤ 3 by omega)
  have hρ_a1_ge : D + 2 * (b : ℝ) ≤ ρ - ((a : ℝ) - 1) := by linarith
  have hρ_2_ge : ρ' - 2 ≤ ρ - 2 := by linarith
  have hρ_ge : ρ' ≤ ρ := hle
  have hxδ0_le : perronRightVal (k + b) nsδ 0 ≤
      ((k : ℝ) + (b : ℝ)) * perronLeftVal (k + b) nsδ / (D + 2 * (b : ℝ)) := by
    have hns0 : (nsδ 0 : ℝ) = (a : ℝ) := rfl
    rw [hns0] at heqδ_0
    have hcast : ((k + b : ℕ) : ℝ) = (k : ℝ) + (b : ℝ) := by push_cast; ring
    rw [hcast] at heqδ_0
    have hx0_pos : 0 < perronRightVal (k + b) nsδ 0 :=
      perronRightVal_pos (by omega) (show 1 ≤ a by omega)
    rw [le_div_iff₀ hD2b_pos]
    have hmul : perronRightVal (k + b) nsδ 0 * (D + 2 * (b : ℝ)) ≤
        perronRightVal (k + b) nsδ 0 * (ρ - ((a : ℝ) - 1)) :=
      mul_le_mul_of_nonneg_left hρ_a1_ge hx0_pos.le
    dsimp [ρ] at heqδ_0 hmul
    linarith
  have hxδ1_le : perronRightVal (k + b) nsδ 1 ≤
      ((k : ℝ) + (b : ℝ)) * perronLeftVal (k + b) nsδ / (ρ' - 2) := by
    have hns1 : (nsδ 1 : ℝ) = 3 := by change ((3 : ℕ) : ℝ) = 3; norm_num
    rw [hns1] at heqδ_1
    have hcast : ((k + b : ℕ) : ℝ) = (k : ℝ) + (b : ℝ) := by push_cast; ring
    rw [hcast] at heqδ_1
    have hx1_pos : 0 < perronRightVal (k + b) nsδ 1 :=
      perronRightVal_pos (by omega) (show 1 ≤ 3 by omega)
    rw [le_div_iff₀ hρ'2_pos]
    have hmul : perronRightVal (k + b) nsδ 1 * (ρ' - 2) ≤
        perronRightVal (k + b) nsδ 1 * (ρ - 2) :=
      mul_le_mul_of_nonneg_left hρ_2_ge hx1_pos.le
    dsimp [ρ] at heqδ_1 hmul
    linarith
  have hxδj_le : ∀ j : Fin b, perronRightVal (k + b) nsδ j.succ.succ ≤
      ((k : ℝ) + (b : ℝ)) * perronLeftVal (k + b) nsδ / ρ' := by
    intro j
    have hnsj_nat : nsδ j.succ.succ = 1 := rfl
    have heqδ_j := perron_joinCliqueUnion_eq_right (s := k + b) (ns := nsδ) (by omega)
      (i := j.succ.succ) (by rw [hnsj_nat])
    have hnsj : (nsδ j.succ.succ : ℝ) = 1 := by rw [hnsj_nat, Nat.cast_one]
    rw [hnsj] at heqδ_j
    have hcast : ((k + b : ℕ) : ℝ) = (k : ℝ) + (b : ℝ) := by push_cast; ring
    rw [hcast] at heqδ_j
    have hxj_pos : 0 < perronRightVal (k + b) nsδ j.succ.succ :=
      perronRightVal_pos (by omega) (by rw [hnsj_nat])
    rw [le_div_iff₀ hρ'_pos]
    have hmul : perronRightVal (k + b) nsδ j.succ.succ * ρ' ≤
        perronRightVal (k + b) nsδ j.succ.succ * ρ :=
      mul_le_mul_of_nonneg_left hρ_ge hxj_pos.le
    dsimp [ρ] at heqδ_j hmul
    linarith
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at heqδ_l
  simp only [Fin.succ_zero_eq_one] at heqδ_l
  have hnsδ0 : (nsδ 0 : ℝ) = (a : ℝ) := rfl
  have hnsδ1 : (nsδ 1 : ℝ) = 3 := by change ((3 : ℕ) : ℝ) = 3; norm_num
  have hnsδj : ∀ j : Fin b, (nsδ j.succ.succ : ℝ) = 1 := fun j ↦ by
    change ((1 : ℕ) : ℝ) = 1; norm_num
  simp_rw [hnsδ0, hnsδ1, hnsδj, one_mul] at heqδ_l
  have htail_sum_le : ∑ j : Fin b, perronRightVal (k + b) nsδ j.succ.succ ≤
      (b : ℝ) * (((k : ℝ) + (b : ℝ)) * perronLeftVal (k + b) nsδ / ρ') := by
    calc ∑ j : Fin b, perronRightVal (k + b) nsδ j.succ.succ
        ≤ ∑ _ : Fin b, (((k : ℝ) + (b : ℝ)) * perronLeftVal (k + b) nsδ / ρ') :=
          Finset.sum_le_sum fun j _ ↦ hxδj_le j
      _ = (b : ℝ) * (((k : ℝ) + (b : ℝ)) * perronLeftVal (k + b) nsδ / ρ') := by simp
  have hcast_kb : ((k + b : ℕ) : ℝ) = (k : ℝ) + (b : ℝ) := by push_cast; ring
  rw [hcast_kb] at heqδ_l
  have hGδ_ub : (ρ - (k : ℝ) + 1) * perronLeftVal (k + b) nsδ ≤
      ((b : ℝ) + (a : ℝ) * ((k : ℝ) + (b : ℝ)) / (D + 2 * (b : ℝ)) +
        3 * ((k : ℝ) + (b : ℝ)) / (ρ' - 2) + (b : ℝ) * ((k : ℝ) + (b : ℝ)) / ρ') *
        perronLeftVal (k + b) nsδ := by
    have h1 : (a : ℝ) * perronRightVal (k + b) nsδ 0 ≤
        (a : ℝ) * (((k : ℝ) + (b : ℝ)) * perronLeftVal (k + b) nsδ / (D + 2 * (b : ℝ))) :=
      mul_le_mul_of_nonneg_left hxδ0_le (le_of_lt ha_pos)
    have h2 : 3 * perronRightVal (k + b) nsδ 1 ≤
        3 * (((k : ℝ) + (b : ℝ)) * perronLeftVal (k + b) nsδ / (ρ' - 2)) := by linarith
    dsimp [ρ] at heqδ_l ⊢
    calc
      (Gδ.adjSpectralRadius - (k : ℝ) + 1) * perronLeftVal (k + b) nsδ
        = ((k : ℝ) + (b : ℝ)) * perronLeftVal (k + b) nsδ - (k : ℝ) * perronLeftVal (k + b) nsδ +
            (a : ℝ) * perronRightVal (k + b) nsδ 0 + 3 * perronRightVal (k + b) nsδ 1 +
            ∑ j : Fin b, perronRightVal (k + b) nsδ j.succ.succ := by linarith
      _ ≤ ((k : ℝ) + (b : ℝ)) * perronLeftVal (k + b) nsδ - (k : ℝ) * perronLeftVal (k + b) nsδ +
            (a : ℝ) * (((k : ℝ) + (b : ℝ)) * perronLeftVal (k + b) nsδ / (D + 2 * (b : ℝ))) +
            3 * (((k : ℝ) + (b : ℝ)) * perronLeftVal (k + b) nsδ / (ρ' - 2)) +
            (b : ℝ) * (((k : ℝ) + (b : ℝ)) * perronLeftVal (k + b) nsδ / ρ') := by linarith
      _ = ((b : ℝ) + (a : ℝ) * ((k : ℝ) + (b : ℝ)) / (D + 2 * (b : ℝ)) +
            3 * ((k : ℝ) + (b : ℝ)) / (ρ' - 2) + (b : ℝ) * ((k : ℝ) + (b : ℝ)) / ρ') *
            perronLeftVal (k + b) nsδ := by ring
  have hGδ_ub' : ρ - (k : ℝ) + 1 ≤
      (b : ℝ) + (a : ℝ) * ((k : ℝ) + (b : ℝ)) / (D + 2 * (b : ℝ)) +
        3 * ((k : ℝ) + (b : ℝ)) / (ρ' - 2) + (b : ℝ) * ((k : ℝ) + (b : ℝ)) / ρ' :=
    le_of_mul_le_mul_right hGδ_ub hyδ_pos
  have halg := section1_connected_alg (show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk)
    (show (3 : ℝ) ≤ (a : ℝ) by exact_mod_cast ha3)
    (show (1 : ℝ) ≤ (b : ℝ) by exact_mod_cast hb1)
    (by rcases hsharp' with ha4 | hb2 | ⟨hk1, ha3', hb1'⟩
        · exact Or.inl (by exact_mod_cast ha4)
        · exact Or.inr (Or.inl (by exact_mod_cast hb2))
        · exact Or.inr (Or.inr ⟨by exact_mod_cast hk1, by exact_mod_cast ha3',
            by exact_mod_cast hb1'⟩))
    hDk hρ'_eq hEq_alg
  linarith

/-- Explicit counterexample to the unguarded Section 1 Remark 1 claim (`fractional.tex:124`) at
`(n, δ, k) = (10, 3, 2)`: `extremalCriticalGraph 10 3 2` is `3`-connected, fractional
`2`-factor-critical, and has even order `10 - 2 = 8`, yet
`ρ(K_2 ∨ (K_5 ∪ K_3)) < ρ(K_3 ∨ (K_3 ∪ K_3 ∪ K_1))` (`6.4432... < 6.4804...`). -/
theorem not_adjSpectralRadius_extremalCriticalGraph_lt_connected_ten :
    let Gδ := extremalCriticalGraph 10 3 2
    let Gc := extremalConnectedCriticalGraph 10 2
    Gδ.IsVertexConnected 3 ∧
    Gδ.IsFractionalKFactorCritical 2 ∧
    Even (10 - 2) ∧
    Gc.adjSpectralRadius < Gδ.adjSpectralRadius := by
  dsimp only
  refine ⟨isVertexConnected_extremalCriticalGraph (by omega) (by omega),
    isFractionalKFactorCritical_extremalCriticalGraph (by omega) (by omega), ⟨4, by omega⟩, ?_⟩
  let nsδ : Fin 3 → ℕ := triangleProfile (10 + 2 - 2 * 3 - 3) (3 - 2) 1
  let Vδ := Fin 3 ⊕ Σ i : Fin 3, Fin (nsδ i)
  let wδ : Vδ → ℝ := fun v ↦
    match v with
    | .inl _ => 1
    | .inr ⟨⟨0, _⟩, _⟩ => (300 : ℝ) / 448
    | .inr ⟨⟨1, _⟩, _⟩ => (300 : ℝ) / 448
    | .inr ⟨⟨2, _⟩, _⟩ => (300 : ℝ) / 648
  have hwδ_pos : ∀ v : Vδ, 0 < wδ v := by
    rintro (u | ⟨⟨_ | _ | j, hj⟩, _⟩) <;> dsimp [wδ] <;> norm_num
    have : (j : ℕ) = 0 := by omega
    subst this
    norm_num
  have hGδ_gt : (162 : ℝ) / 25 < (extremalCriticalGraph 10 3 2).adjSpectralRadius := by
    change (162 : ℝ) / 25 < (joinCliqueUnion 3 nsδ).adjSpectralRadius
    have hmul_inl : ∀ u : Fin 3, ((joinCliqueUnion 3 nsδ).adjMatrix ℝ *ᵥ wδ) (.inl u) =
        2 + (3 * (300 / 448) + 3 * (300 / 448) + 1 * (300 / 648)) := by
      intro u
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, adjMatrix_apply,
        joinCliqueUnion_adj_inl, joinCliqueUnion_adj_inl_inr, ↓reduceIte, one_mul, mul_one, wδ]
      have hl : ∑ u' : Fin 3, (if u ≠ u' then (1 : ℝ) else 0) = 2 := by
        fin_cases u <;> norm_num [Fin.sum_univ_three]
      rw [hl, Fintype.sum_sigma, Fin.sum_univ_three]
      have hs0 : ∑ _ : Fin (nsδ 0), (300 : ℝ) / 448 = 3 * (300 / 448) := by
        have h0 : nsδ 0 = 3 := rfl
        simp [h0]
      have hs1 : ∑ _ : Fin (nsδ 1), (300 : ℝ) / 448 = 3 * (300 / 448) := by
        have h1 : nsδ 1 = 3 := rfl
        simp [h1]
      have hs2 : ∑ _ : Fin (nsδ 2), (300 : ℝ) / 648 = 1 * (300 / 648) := by
        have h2 : nsδ 2 = 1 := rfl
        simp [h2]
      rw [hs0, hs1, hs2]
      norm_num
    have hmul_ge : ∀ v : Vδ, ((162 : ℝ) / 25) * wδ v ≤
        ((joinCliqueUnion 3 nsδ).adjMatrix ℝ *ᵥ wδ) v := by
      rintro (u | ⟨⟨_ | _ | j, hj⟩, y⟩)
      · rw [hmul_inl u]
        dsimp [wδ]
        norm_num
      · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, adjMatrix_apply,
          joinCliqueUnion_adj_inr_inl, ↓reduceIte, one_mul, wδ]
        have hl : ∑ _ : Fin 3, (1 : ℝ) = 3 := by simp
        have hr : ∑ p : Σ i : Fin 3, Fin (nsδ i),
            (if (joinCliqueUnion 3 nsδ).Adj (.inr ⟨⟨0, hj⟩, y⟩) (.inr p) then (1 : ℝ) else 0) *
              wδ (.inr p) = 2 * (300 / 448) := by
          rw [Fintype.sum_sigma, Fin.sum_univ_three]
          dsimp only [wδ]
          have h0 : ∑ x : Fin (nsδ 0),
              (if (joinCliqueUnion 3 nsδ).Adj (.inr ⟨⟨0, hj⟩, y⟩) (.inr ⟨0, x⟩) then (1 : ℝ)
                else 0) * (300 / 448) = 2 * (300 / 448) := by
            have h0eq : nsδ ⟨0, hj⟩ = 3 := rfl
            have hne_sum : ∑ x : Fin (nsδ 0),
                (if y ≠ x then (1 : ℝ) else 0) = 2 := by
              rw [Finset.sum_boole]
              have hfil : (Finset.univ.filter fun x : Fin (nsδ 0) ↦ y ≠ x) =
                  Finset.univ.erase y := by
                ext x; simp [ne_comm]
              rw [hfil, Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ,
                Fintype.card_fin, h0eq]
              norm_num
            have heq_sub : ∀ x : Fin (nsδ 0),
                (joinCliqueUnion 3 nsδ).Adj (.inr ⟨⟨0, hj⟩, y⟩) (.inr ⟨0, x⟩) ↔ y ≠ x := fun x ↦
              ⟨fun ⟨hne, _⟩ hyx ↦ hne (congrArg (fun t ↦ (⟨0, t⟩ : Σ i, Fin (nsδ i))) hyx),
               fun hyx ↦ ⟨fun h ↦ hyx (eq_of_heq (Sigma.mk.inj_iff.mp h).2), rfl⟩⟩
            simp_rw [heq_sub, ← Finset.sum_mul, hne_sum]
          have h1 : ∑ x : Fin (nsδ 1),
              (if (joinCliqueUnion 3 nsδ).Adj (.inr ⟨⟨0, hj⟩, y⟩) (.inr ⟨1, x⟩) then (1 : ℝ)
                else 0) * (300 / 448) = 0 := by
            refine Finset.sum_eq_zero fun x _ ↦ ?_
            simp
          have h2 : ∑ x : Fin (nsδ 2),
              (if (joinCliqueUnion 3 nsδ).Adj (.inr ⟨⟨0, hj⟩, y⟩) (.inr ⟨2, x⟩) then (1 : ℝ)
                else 0) * (300 / 648) = 0 := by
            refine Finset.sum_eq_zero fun x _ ↦ ?_
            simp
          rw [h0, h1, h2]
          ring
        rw [hl, hr]
        norm_num
      · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, adjMatrix_apply,
          joinCliqueUnion_adj_inr_inl, ↓reduceIte, one_mul, wδ]
        have hl : ∑ _ : Fin 3, (1 : ℝ) = 3 := by simp
        have hr : ∑ p : Σ i : Fin 3, Fin (nsδ i),
            (if (joinCliqueUnion 3 nsδ).Adj (.inr ⟨⟨1, hj⟩, y⟩) (.inr p) then (1 : ℝ) else 0) *
              wδ (.inr p) = 2 * (300 / 448) := by
          rw [Fintype.sum_sigma, Fin.sum_univ_three]
          dsimp only [wδ]
          have h0 : ∑ x : Fin (nsδ 0),
              (if (joinCliqueUnion 3 nsδ).Adj (.inr ⟨⟨1, hj⟩, y⟩) (.inr ⟨0, x⟩) then (1 : ℝ)
                else 0) * (300 / 448) = 0 := by
            refine Finset.sum_eq_zero fun x _ ↦ ?_
            simp
          have h1 : ∑ x : Fin (nsδ 1),
              (if (joinCliqueUnion 3 nsδ).Adj (.inr ⟨⟨1, hj⟩, y⟩) (.inr ⟨1, x⟩) then (1 : ℝ)
                else 0) * (300 / 448) = 2 * (300 / 448) := by
            have h1eq : nsδ ⟨1, hj⟩ = 3 := rfl
            have hne_sum : ∑ x : Fin (nsδ 1),
                (if y ≠ x then (1 : ℝ) else 0) = 2 := by
              rw [Finset.sum_boole]
              have hfil : (Finset.univ.filter fun x : Fin (nsδ 1) ↦ y ≠ x) =
                  Finset.univ.erase y := by
                ext x; simp [ne_comm]
              rw [hfil, Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ,
                Fintype.card_fin, h1eq]
              norm_num
            have heq_sub : ∀ x : Fin (nsδ 1),
                (joinCliqueUnion 3 nsδ).Adj (.inr ⟨⟨1, hj⟩, y⟩) (.inr ⟨1, x⟩) ↔ y ≠ x := fun x ↦
              ⟨fun ⟨hne, _⟩ hyx ↦ hne (congrArg (fun t ↦ (⟨1, t⟩ : Σ i, Fin (nsδ i))) hyx),
               fun hyx ↦ ⟨fun h ↦ hyx (eq_of_heq (Sigma.mk.inj_iff.mp h).2), rfl⟩⟩
            simp_rw [heq_sub, ← Finset.sum_mul, hne_sum]
          have h2 : ∑ x : Fin (nsδ 2),
              (if (joinCliqueUnion 3 nsδ).Adj (.inr ⟨⟨1, hj⟩, y⟩) (.inr ⟨2, x⟩) then (1 : ℝ)
                else 0) * (300 / 648) = 0 := by
            refine Finset.sum_eq_zero fun x _ ↦ ?_
            simp
          rw [h0, h1, h2]
          ring
        rw [hl, hr]
        norm_num
      · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, adjMatrix_apply,
          joinCliqueUnion_adj_inr_inl, ↓reduceIte, one_mul, wδ]
        have hj0 : j = 0 := by omega
        subst hj0
        have hl : ∑ _ : Fin 3, (1 : ℝ) = 3 := by simp
        have hr : ∑ p : Σ i : Fin 3, Fin (nsδ i),
            (if (joinCliqueUnion 3 nsδ).Adj (.inr ⟨⟨2, hj⟩, y⟩) (.inr p) then (1 : ℝ) else 0) *
              wδ (.inr p) = 0 := by
          refine Finset.sum_eq_zero fun ⟨i', x⟩ _ ↦ ?_
          rcases i' with ⟨_ | _ | r, hr⟩
          · simp
          · simp
          · have hr0 : r = 0 := by omega
            subst hr0
            have hns2 : nsδ ⟨2, hj⟩ = 1 := rfl
            have hyx : y = x := Fin.ext (by
              have hylt : y.val < 1 := Nat.lt_of_lt_of_eq y.isLt hns2
              have hxlt : x.val < 1 := Nat.lt_of_lt_of_eq x.isLt hns2
              omega)
            subst hyx
            simp
        rw [hl, hr, add_zero]
        norm_num
    have hnorm : 0 < wδ ⬝ᵥ wδ := by
      let u₀ : Vδ := .inl 0
      have hpos0 : 0 < wδ u₀ * wδ u₀ := mul_pos (hwδ_pos u₀) (hwδ_pos u₀)
      have hle_s : wδ u₀ * wδ u₀ ≤ ∑ v : Vδ, wδ v * wδ v :=
        Finset.single_le_sum (f := fun v ↦ wδ v * wδ v)
          (fun v _ ↦ mul_nonneg (hwδ_pos v).le (hwδ_pos v).le) (Finset.mem_univ u₀)
      exact lt_of_lt_of_le hpos0 hle_s
    have hquad_strict : ((162 : ℝ) / 25) * (wδ ⬝ᵥ wδ) <
        wδ ⬝ᵥ ((joinCliqueUnion 3 nsδ).adjMatrix ℝ *ᵥ wδ) := by
      simp only [dotProduct, Finset.mul_sum]
      refine Finset.sum_lt_sum (fun v _ ↦ by
        have := mul_le_mul_of_nonneg_left (hmul_ge v) (hwδ_pos v).le
        linarith) ⟨.inl 0, Finset.mem_univ _, ?_⟩
      rw [hmul_inl 0]
      dsimp [wδ]
      norm_num
    have hray := (joinCliqueUnion 3 nsδ).adjSpectralRadius_dotProduct_mulVec_le wδ
    nlinarith
  have hGc_lt : (extremalConnectedCriticalGraph 10 2).adjSpectralRadius < (162 : ℝ) / 25 := by
    let nsc : Fin 2 → ℕ := triangleProfile (10 - 2 - 3) 0 1
    change (joinCliqueUnion 2 nsc).adjSpectralRadius < (162 : ℝ) / 25
    let Vc := Fin 2 ⊕ Σ i : Fin 2, Fin (nsc i)
    have : Nontrivial Vc := by
      rw [← Fintype.one_lt_card_iff_nontrivial, Fintype.card_sum, Fintype.card_fin,
        card_cliqueUnion_verts, sum_triangleProfile]
      omega
    have hirr := (connected_joinCliqueUnion (by omega : 1 ≤ 2) nsc).isIrreducible_adjMatrix
    let vc : Vc → ℝ := Matrix.perronVec ((joinCliqueUnion 2 nsc).adjMatrix ℝ)
    let y : ℝ := perronLeftVal 2 nsc
    let x0 : ℝ := perronRightVal 2 nsc 0
    let x1 : ℝ := perronRightVal 2 nsc 1
    have hy_pos : 0 < y := perronLeftVal_pos (by omega) (by rw [Fin.sum_univ_two]; simp [nsc])
    have heqc_l := perron_joinCliqueUnion_eq_left (s := 2) (ns := nsc) (by omega)
      (by rw [Fin.sum_univ_two]; simp [nsc])
    have heqc_0 := perron_joinCliqueUnion_eq_right (s := 2) (ns := nsc) (by omega) (i := 0)
      (by simp [nsc])
    have heqc_1 := perron_joinCliqueUnion_eq_right (s := 2) (ns := nsc) (by omega) (i := 1)
      (by simp [nsc])
    rw [Fin.sum_univ_two] at heqc_l
    have hnsc0 : (nsc 0 : ℝ) = 5 := by simp [nsc, triangleProfile_zero]
    have hnsc1 : (nsc 1 : ℝ) = 3 := by simp [nsc, triangleProfile_one]
    rw [hnsc0, hnsc1] at heqc_l
    rw [hnsc0] at heqc_0
    rw [hnsc1] at heqc_1
    set ρc := (joinCliqueUnion 2 nsc).adjSpectralRadius
    have heqc_l' : ρc * y = (2 - 1) * y + (5 * x0 + 3 * x1) := by
      simpa only [Nat.cast_ofNat] using heqc_l
    have heqc_0' : ρc * x0 = 2 * y + (5 - 1) * x0 := by
      simpa only [Nat.cast_ofNat] using heqc_0
    have heqc_1' : ρc * x1 = 2 * y + (3 - 1) * x1 := by
      simpa only [Nat.cast_ofNat] using heqc_1
    by_contra hge
    push Not at hge
    have hρc_ge : (162 : ℝ) / 25 ≤ ρc := hge
    have hx0_pos : 0 < x0 := perronRightVal_pos (by omega) (by simp [nsc])
    have hx1_pos : 0 < x1 := perronRightVal_pos (by omega) (by simp [nsc])
    have h0_mul : x0 * (162 / 25 - 4) ≤ 2 * y := by
      have : x0 * (162 / 25 - 4) ≤ x0 * (ρc - 4) :=
        mul_le_mul_of_nonneg_left (by linarith) hx0_pos.le
      linarith
    have h1_mul : x1 * (162 / 25 - 2) ≤ 2 * y := by
      have : x1 * (162 / 25 - 2) ≤ x1 * (ρc - 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hx1_pos.le
      linarith
    have h_ub : ρc * y ≤ (1 + 5 * (2 / (162 / 25 - 4)) + 3 * (2 / (162 / 25 - 2))) * y := by
      have hx0_le : x0 ≤ 2 * y / (162 / 25 - 4) := (le_div_iff₀ (by norm_num)).mpr h0_mul
      have hx1_le : x1 ≤ 2 * y / (162 / 25 - 2) := (le_div_iff₀ (by norm_num)).mpr h1_mul
      nlinarith
    have h_ub' : ρc ≤ 1 + 5 * (2 / (162 / 25 - 4)) + 3 * (2 / (162 / 25 - 2)) :=
      le_of_mul_le_mul_right h_ub hy_pos
    norm_num at h_ub'
    linarith
  exact hGc_lt.trans hGδ_gt

end Section1Connected

end Papers.arxiv_2605_27173

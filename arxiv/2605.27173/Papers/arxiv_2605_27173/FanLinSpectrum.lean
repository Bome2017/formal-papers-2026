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

public import Papers.arxiv_2605_27173.SpectralCaseOneAlgebra

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Fan–Lin Spectral Extremal Shift and `s = k` Spectral Radius Comparison

This module formalizes the 2-block clique-join Perron shift bounds and the `s = k` spectral
comparison supporting Theorem 1.5 of Fan and Lin (2026), as cited in
Zhong and Lu (`arXiv:2605.27173`, Section 1):

- `fanLinProfile`, `joinCliqueUnionFanLinIso`, and `adjSpectralRadius_joinCliqueUnion_fanLin_eq`:
  the clique-size profile `(a, p, ..., p)` on `Fin (b + 1)` and its graph isomorphism with
  `SimpleGraph.extremalJoinClique s a b p`.
- `adjSpectralRadius_joinCliqueUnion_lt_fanLin`, `adjSpectralRadius_joinCliqueUnion_le_fanLin`,
  and `adjSpectralRadius_joinCliqueUnion_eq_fanLin_iff`: 2-block Perron shift inequalities showing
  that among `K_s ∨ (K_{n_0} ∪ ... ∪ K_{n_b})` with `n_0 ≥ ... ≥ n_b ≥ p ≥ 1`, the spectral
  radius is uniquely maximized by `K_s ∨ (K_{n - s - b p} ∪ b K_p)`.
- `adjSpectralRadius_fanLin_k_lt`: strict spectral radius inequality
  `ρ(K_k ∨ (K_{n - δ - 1} ∪ K_{δ - k + 1})) < ρ(extremalFanLinGraph n δ k)` for `1 ≤ k`,
  `k + 1 ≤ δ`, and `2 * δ + 3 ≤ n + k`.

## Main declarations

- `fanLinProfile`, `fanLinProfile_zero`, `fanLinProfile_succ`, `sum_fanLinProfile`.
- `joinCliqueUnionFanLinIso`, `adjSpectralRadius_joinCliqueUnion_fanLin_eq`.
- `adjSpectralRadius_joinCliqueUnion_lt_fanLin`, `adjSpectralRadius_joinCliqueUnion_le_fanLin`,
  `adjSpectralRadius_joinCliqueUnion_eq_fanLin_iff`.
- `adjSpectralRadius_fanLin_k_lt`.

## Source correspondence

Corresponds to `fractional.tex` (`arXiv:2605.27173`):
- Section 1 (`\label{th:1.5.}`, Fan and Lin [BY]): extremal graph `extremalFanLinGraph` and the
  `s = k` and general 2-block clique-join spectral comparisons.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_27173

open SimpleGraph Matrix

/-! ### Fan–Lin Clique-Join Profile and Canonical Isomorphism -/

section FanLinProfile

/-- Component-size profile `(a, p, ..., p)` on `Fin (b + 1)` representing $K_a \cup b K_p$. -/
@[expose] def fanLinProfile (a b p : ℕ) : Fin (b + 1) → ℕ :=
  Fin.cases a (fun _ : Fin b ↦ p)

/-- Definitional unfolding of `fanLinProfile`. -/
theorem fanLinProfile_def (a b p : ℕ) :
    fanLinProfile a b p = Fin.cases a (fun _ : Fin b ↦ p) := rfl

@[simp]
theorem fanLinProfile_zero (a b p : ℕ) : fanLinProfile a b p 0 = a := rfl

@[simp]
theorem fanLinProfile_succ (a b p : ℕ) (j : Fin b) : fanLinProfile a b p j.succ = p := rfl

/-- Sum of component sizes in `fanLinProfile a b p`. -/
theorem sum_fanLinProfile (a b p : ℕ) :
    ∑ i : Fin (b + 1), fanLinProfile a b p i = a + b * p := by
  rw [Fin.sum_univ_succ]
  simp only [fanLinProfile_zero, fanLinProfile_succ, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

/-- Canonical graph isomorphism identifying `joinCliqueUnion s (fanLinProfile a b p)` with
`extremalJoinClique s a b p`. -/
def joinCliqueUnionFanLinIso (s a b p : ℕ) :
    joinCliqueUnion s (fanLinProfile a b p) ≃g extremalJoinClique s a b p :=
  joinCliqueUnionIsoExtremalJoinClique rfl fun _ ↦ rfl

/-- Equality of adjacency spectral radii between `joinCliqueUnion s (fanLinProfile a b p)` and
`extremalJoinClique s a b p`. -/
theorem adjSpectralRadius_joinCliqueUnion_fanLin_eq (s a b p : ℕ) :
    (joinCliqueUnion s (fanLinProfile a b p)).adjSpectralRadius =
      (extremalJoinClique s a b p).adjSpectralRadius :=
  (joinCliqueUnionFanLinIso s a b p).adjSpectralRadius_eq

end FanLinProfile

/-! ### Internal Helpers -/

section Helpers

private lemma card_filter_val_lt {m r : ℕ} (hr : r ≤ m) :
    (Finset.univ.filter fun a : Fin m ↦ a.val < r).card = r := by
  let emb : Fin r ↪ Fin m :=
    ⟨fun z ↦ ⟨z.val, lt_of_lt_of_le z.isLt hr⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
  have hfil : (Finset.univ.filter fun a : Fin m ↦ a.val < r) = Finset.univ.image emb := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, emb]
    exact ⟨fun ha ↦ ⟨⟨a.val, ha⟩, Fin.ext rfl⟩, fun ⟨z, hz⟩ ↦ hz ▸ z.isLt⟩
  rw [hfil, Finset.card_image_of_injective _ emb.injective, Finset.card_univ, Fintype.card_fin]

private lemma card_part_sum {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]
    (part : V → Option ι) :
    Fintype.card {v : V // part v = none} +
      ∑ i : ι, Fintype.card {v : V // part v = some i} = Fintype.card V := by
  classical
  simp_rw [Fintype.card_subtype]
  have hbi : (Finset.univ.filter fun v : V ↦ part v = none) ∪
      Finset.univ.biUnion (fun i : ι ↦ Finset.univ.filter fun v : V ↦ part v = some i) =
      Finset.univ := by
    ext v
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion, iff_true]
    cases part v with
    | none => exact Or.inl rfl
    | some i => exact Or.inr ⟨i, rfl⟩
  have hdisj1 : Disjoint (Finset.univ.filter fun v : V ↦ part v = none)
      (Finset.univ.biUnion fun i : ι ↦ Finset.univ.filter fun v : V ↦ part v = some i) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [Finset.mem_filter, Finset.mem_biUnion] at hv1 hv2
    rcases hv2 with ⟨i, _, _, hi⟩
    rw [hv1.2] at hi
    cases hi
  have hdisj2 : Pairwise fun i₁ i₂ : ι ↦
      Disjoint (Finset.univ.filter fun v : V ↦ part v = some i₁)
        (Finset.univ.filter fun v : V ↦ part v = some i₂) := by
    intro i₁ i₂ hne
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [Finset.mem_filter] at hv1 hv2
    rw [hv1.2] at hv2
    exact hne (Option.some.inj hv2.2)
  rw [← Finset.card_biUnion fun i₁ _ i₂ _ hne ↦ hdisj2 hne,
    ← Finset.card_union_of_disjoint hdisj1, hbi, Finset.card_univ]

private lemma adjSpectralRadius_lt_of_perronVec_sum_pos {V : Type*} [Fintype V] [Nontrivial V]
    (G G' : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel G'.Adj] (hG : G.Connected)
    (hpos : 0 < ∑ u : V, ∑ v : V,
      Matrix.perronVec (G.adjMatrix ℝ) u * (G'.adjMatrix ℝ u v - G.adjMatrix ℝ u v) *
        Matrix.perronVec (G.adjMatrix ℝ) v) :
    G.adjSpectralRadius < G'.adjSpectralRadius := by
  have hirr := hG.isIrreducible_adjMatrix
  let w : V → ℝ := Matrix.perronVec (G.adjMatrix ℝ)
  have hw_norm : w ⬝ᵥ w = 1 := Matrix.perronVec_dotProduct_self hirr
  have hw_eig : G.adjMatrix ℝ *ᵥ w = G.adjSpectralRadius • w := by
    rw [← perronRoot_adjMatrix_eq]
    exact Matrix.mulVec_perronVec hirr
  have hG_ray : w ⬝ᵥ (G.adjMatrix ℝ *ᵥ w) = G.adjSpectralRadius := by
    rw [hw_eig, dotProduct_smul, smul_eq_mul, hw_norm, mul_one]
  have hG'_ray : w ⬝ᵥ (G'.adjMatrix ℝ *ᵥ w) ≤ G'.adjSpectralRadius := by
    simpa [hw_norm] using G'.adjSpectralRadius_dotProduct_mulVec_le w
  have hquad : w ⬝ᵥ (G'.adjMatrix ℝ *ᵥ w) - w ⬝ᵥ (G.adjMatrix ℝ *ᵥ w) =
      ∑ u : V, ∑ v : V, w u * (G'.adjMatrix ℝ u v - G.adjMatrix ℝ u v) * w v := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    ring
  linarith

private lemma sum_diff_pos_of_partition {V : Type*} [Fintype V] (excess : V → Bool)
    (diff : V → V → ℝ) (hdiff_symm : ∀ u v, diff u v = diff v u)
    (hdiff_ff : ∀ u v, excess u = false → excess v = false → diff u v = 0)
    (hdiff_tt : ∀ u v, excess u = true → excess v = true → 0 ≤ diff u v)
    (hT_ne : (Finset.univ.filter fun v : V ↦ excess v = true).Nonempty)
    (hrow_pos : ∀ u ∈ Finset.univ.filter (fun v : V ↦ excess v = true),
      0 < ∑ v ∈ Finset.univ.filter (fun v : V ↦ excess v = false), diff u v) :
    0 < ∑ u : V, ∑ v : V, diff u v := by
  let F := Finset.univ.filter (fun v : V ↦ excess v = false)
  let T := Finset.univ.filter (fun v : V ↦ excess v = true)
  have hsplit_u : ∑ u : V, ∑ v : V, diff u v =
      (∑ u ∈ T, ∑ v : V, diff u v) + (∑ u ∈ F, ∑ v : V, diff u v) := by
    simpa [T, F] using (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun u : V ↦ excess u = true) (fun u : V ↦ ∑ v : V, diff u v)).symm
  have hsplit_T : ∑ u ∈ T, ∑ v : V, diff u v =
      (∑ u ∈ T, ∑ v ∈ T, diff u v) + (∑ u ∈ T, ∑ v ∈ F, diff u v) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simpa [T, F] using (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun v : V ↦ excess v = true) (fun v : V ↦ diff u v)).symm
  have hsplit_F : ∑ u ∈ F, ∑ v : V, diff u v =
      (∑ u ∈ F, ∑ v ∈ T, diff u v) + (∑ u ∈ F, ∑ v ∈ F, diff u v) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simpa [T, F] using (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun v : V ↦ excess v = true) (fun v : V ↦ diff u v)).symm
  have hFF0 : ∑ u ∈ F, ∑ v ∈ F, diff u v = 0 :=
    Finset.sum_eq_zero fun u hu ↦ Finset.sum_eq_zero fun v hv ↦
      hdiff_ff u v (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2
  have hFT_eq : ∑ u ∈ F, ∑ v ∈ T, diff u v = ∑ u ∈ T, ∑ v ∈ F, diff u v := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ hdiff_symm v u
  have hTT_nn : 0 ≤ ∑ u ∈ T, ∑ v ∈ T, diff u v :=
    Finset.sum_nonneg fun u hu ↦ Finset.sum_nonneg fun v hv ↦
      hdiff_tt u v (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2
  have hTF_pos : 0 < ∑ u ∈ T, ∑ v ∈ F, diff u v := Finset.sum_pos hrow_pos hT_ne
  linarith

private lemma diff_part_inl_eq_zero {ι ι' : Type*} {s : ℕ} {ns : ι → ℕ}
    (part : (Fin s ⊕ Σ i : ι, Fin (ns i)) → Option ι')
    (hpart_inl : ∀ u : Fin s, part (.inl u) = none)
    (G' : SimpleGraph (Fin s ⊕ Σ i : ι, Fin (ns i)))
    [DecidableRel G'.Adj] [DecidableRel (joinCliqueUnion s ns).Adj]
    (hG'_adj : ∀ a b, G'.Adj a b ↔ a ≠ b ∧ (part a = none ∨ part b = none ∨ part a = part b))
    (w : (Fin s ⊕ Σ i : ι, Fin (ns i)) → ℝ) (u : Fin s) (v : Fin s ⊕ Σ i : ι, Fin (ns i)) :
    w (.inl u) * (G'.adjMatrix ℝ (.inl u) v - (joinCliqueUnion s ns).adjMatrix ℝ (.inl u) v) *
      w v = 0 := by
  simp only [adjMatrix_apply]
  by_cases huv : (Sum.inl u : Fin s ⊕ Σ i : ι, Fin (ns i)) = v
  · subst huv; simp
  · have hadj' : G'.Adj (.inl u) v := (hG'_adj _ _).mpr ⟨huv, Or.inl (hpart_inl u)⟩
    have hadj : (joinCliqueUnion s ns).Adj (.inl u) v := by
      rcases v with u' | ⟨i, y⟩
      · exact joinCliqueUnion_adj_inl.mpr fun h ↦ huv (congrArg Sum.inl h)
      · exact joinCliqueUnion_adj_inl_inr u ⟨i, y⟩
    simp [hadj', hadj]

private lemma diff_part_v_inl_eq_zero {ι ι' : Type*} {s : ℕ} {ns : ι → ℕ}
    (part : (Fin s ⊕ Σ i : ι, Fin (ns i)) → Option ι')
    (hpart_inl : ∀ u : Fin s, part (.inl u) = none)
    (G' : SimpleGraph (Fin s ⊕ Σ i : ι, Fin (ns i)))
    [DecidableRel G'.Adj] [DecidableRel (joinCliqueUnion s ns).Adj]
    (hG'_adj : ∀ a b, G'.Adj a b ↔ a ≠ b ∧ (part a = none ∨ part b = none ∨ part a = part b))
    (w : (Fin s ⊕ Σ i : ι, Fin (ns i)) → ℝ) (u : Fin s ⊕ Σ i : ι, Fin (ns i)) (v : Fin s) :
    w u * (G'.adjMatrix ℝ u (.inl v) - (joinCliqueUnion s ns).adjMatrix ℝ u (.inl v)) *
      w (.inl v) = 0 := by
  simp only [adjMatrix_apply]
  by_cases huv : u = (.inl v : Fin s ⊕ Σ i : ι, Fin (ns i))
  · subst huv; simp
  · have hadj' : G'.Adj u (.inl v) := (hG'_adj _ _).mpr ⟨huv, Or.inr (Or.inl (hpart_inl v))⟩
    have hadj : (joinCliqueUnion s ns).Adj u (.inl v) := by
      rcases u with u' | ⟨i, y⟩
      · exact joinCliqueUnion_adj_inl.mpr fun h ↦ huv (congrArg Sum.inl h)
      · exact joinCliqueUnion_adj_inr_inl ⟨i, y⟩ v
    simp [hadj', hadj]

private lemma ns_zero_le_of_sum {b s n p : ℕ} {ns : Fin (b + 1) → ℕ}
    (hsum : ∑ i : Fin (b + 1), ns i + s = n) (hp : ∀ i : Fin (b + 1), p ≤ ns i) :
    ns 0 ≤ n - s - b * p := by
  have hsum_split := Fin.sum_univ_succ ns
  have htail_ge : b * p ≤ ∑ j : Fin b, ns j.succ := by
    calc b * p = ∑ _ : Fin b, p := by simp
      _ ≤ ∑ j : Fin b, ns j.succ := Finset.sum_le_sum fun j _ ↦ hp _
  omega

private lemma fanLinProfile_eq_of_ns_zero_eq {b s n p : ℕ} {ns : Fin (b + 1) → ℕ}
    (hsum : ∑ i : Fin (b + 1), ns i + s = n) (hp : ∀ i : Fin (b + 1), p ≤ ns i)
    (heq0 : ns 0 = n - s - b * p) :
    ns = fanLinProfile (n - s - b * p) b p := by
  have hsum_split := Fin.sum_univ_succ ns
  have htail_eq : ∀ j : Fin b, ns j.succ = p := by
    intro j
    by_contra hj_ne
    have hj_gt : p < ns j.succ := lt_of_le_of_ne (hp _) (Ne.symm hj_ne)
    have htail_gt : b * p < ∑ r : Fin b, ns r.succ := by
      calc b * p = ∑ _ : Fin b, p := by simp
        _ < ∑ r : Fin b, ns r.succ :=
          Finset.sum_lt_sum (fun r _ ↦ hp _) ⟨j, Finset.mem_univ j, hj_gt⟩
    omega
  ext i
  induction i using Fin.cases with
  | zero => exact heq0
  | succ j => exact htail_eq j

end Helpers

/-! ### 2-Block Clique-Join Perron Shift Lemmas -/

section PerronShiftFanLin

/-- Strict 2-block clique-join Perron shift bound: for an antitone sequence
`ns : Fin (b + 1) → ℕ` with `ns i ≥ p ≥ 1`, `∑ i, ns i + s = n`, `s ≥ 1`, `b ≥ 1`, and
`ns 0 < n - s - b * p`,
`ρ(K_s ∨ (K_{n_0} ∪ ... ∪ K_{n_b})) < ρ(K_s ∨ (K_{n - s - b p} ∪ b K_p))`. -/
theorem adjSpectralRadius_joinCliqueUnion_lt_fanLin {b s n p : ℕ}
    (hs : 1 ≤ s) (hb : 1 ≤ b) (hp1 : 1 ≤ p) {ns : Fin (b + 1) → ℕ}
    (hsum : ∑ i : Fin (b + 1), ns i + s = n) (hanti : Antitone ns)
    (hp : ∀ i : Fin (b + 1), p ≤ ns i) (hlt : ns 0 < n - s - b * p) :
    (joinCliqueUnion s ns).adjSpectralRadius <
      (joinCliqueUnion s (fanLinProfile (n - s - b * p) b p)).adjSpectralRadius := by
  let V := Fin s ⊕ Σ i : Fin (b + 1), Fin (ns i)
  let G := joinCliqueUnion s ns
  let part : V → Option (Fin (b + 1)) := fun v ↦
    match v with
    | .inl _ => none
    | .inr ⟨⟨0, _⟩, _⟩ => some 0
    | .inr ⟨⟨j + 1, hj⟩, a⟩ => if a.val < p then some ⟨j + 1, hj⟩ else some 0
  let G' : SimpleGraph V :=
    { Adj := fun a b ↦ a ≠ b ∧ (part a = none ∨ part b = none ∨ part a = part b)
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by tauto⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  let _ : DecidableRel G'.Adj := fun a b ↦
    inferInstanceAs (Decidable (a ≠ b ∧ (part a = none ∨ part b = none ∨ part a = part b)))
  have hpart_inl : ∀ u : Fin s, part (.inl u) = none := fun _ ↦ rfl
  have hpart_zero : ∀ a : Fin (ns 0), part (.inr ⟨0, a⟩) = some 0 := fun _ ↦ rfl
  have hpart_succ : ∀ (j : Fin b) (a : Fin (ns j.succ)),
      part (.inr ⟨j.succ, a⟩) = if a.val < p then some j.succ else some 0 := fun _ _ ↦ rfl
  have hcard_none : Fintype.card {v : V // part v = none} = s := by
    rw [Fintype.card_subtype]
    have hfil : (Finset.univ.filter fun v : V ↦ part v = none) =
        Finset.univ.image (Sum.inl : Fin s → V) := by
      ext (u | ⟨i, a⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hpart_inl, Finset.mem_image]
        exact ⟨fun _ ↦ ⟨u, rfl⟩, fun _ ↦ trivial⟩
      · induction i using Fin.cases with
        | zero => simp [hpart_zero]
        | succ j =>
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hpart_succ, Finset.mem_image,
            reduceCtorEq, and_false, exists_false, iff_false]
          split_ifs <;> simp
    rw [hfil, Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ,
      Fintype.card_fin]
  have hcard_succ : ∀ j : Fin b, Fintype.card {v : V // part v = some j.succ} = p := by
    intro j
    rw [Fintype.card_subtype]
    have hpj : p ≤ ns j.succ := hp j.succ
    let emb : Fin p ↪ V :=
      ⟨fun z ↦ .inr ⟨j.succ, ⟨z.val, lt_of_lt_of_le z.isLt hpj⟩⟩, fun z₁ z₂ h ↦ by
        have heq := eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2
        exact Fin.ext (Fin.mk.inj heq)⟩
    have hfil : (Finset.univ.filter fun v : V ↦ part v = some j.succ) =
        Finset.univ.image emb := by
      ext (u | ⟨i, a⟩)
      · simp [hpart_inl, emb]
      · induction i using Fin.cases with
        | zero =>
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hpart_zero, Finset.mem_image,
            emb, Option.some.injEq]
          refine ⟨fun h ↦ absurd h.symm (Fin.succ_ne_zero j), ?_⟩
          rintro ⟨z, hz⟩
          have h0 := congrArg Fin.val (Sigma.mk.inj (Sum.inr.inj hz)).1
          simp at h0
        | succ r =>
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hpart_succ, Finset.mem_image,
            emb]
          split_ifs with ha
          · simp only [Option.some.injEq, Fin.succ_inj]
            constructor
            · rintro rfl
              exact ⟨⟨a.val, ha⟩, congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext rfl)))⟩
            · rintro ⟨z, hz⟩
              exact Fin.succ_inj.mp (Sigma.mk.inj (Sum.inr.inj hz)).1.symm
          · simp only [Option.some.injEq]
            refine ⟨fun h ↦ absurd h.symm (Fin.succ_ne_zero j), ?_⟩
            rintro ⟨z, hz⟩
            have hrj := Fin.succ_inj.mp (Sigma.mk.inj (Sum.inr.inj hz)).1.symm
            subst hrj
            have ha_lt := Fin.mk.inj (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj hz)).2)
            exact absurd (ha_lt ▸ z.isLt) ha
    rw [hfil, Finset.card_image_of_injective _ emb.injective, Finset.card_univ, Fintype.card_fin]
  have hcard_some : ∀ i : Fin (b + 1),
      Fintype.card {v : V // part v = some i} = fanLinProfile (n - s - b * p) b p i := by
    intro i
    induction i using Fin.cases with
    | zero =>
      rw [fanLinProfile_zero]
      have hpart_sum := card_part_sum part
      have hV_c : Fintype.card V = n := by
        rw [Fintype.card_sum, Fintype.card_fin, card_cliqueUnion_verts]
        omega
      rw [hcard_none, hV_c, Fin.sum_univ_succ] at hpart_sum
      have htail : ∑ j : Fin b, Fintype.card {v : V // part v = some j.succ} = b * p := by
        simp [hcard_succ]
      rw [htail] at hpart_sum
      omega
    | succ j =>
      rw [fanLinProfile_succ]
      exact hcard_succ j
  have hiso : G' ≃g joinCliqueUnion s (fanLinProfile (n - s - b * p) b p) :=
    isoJoinCliqueUnionOfPart G' s (fanLinProfile (n - s - b * p) b p) part (fun _ _ ↦ Iff.rfl)
      hcard_none hcard_some
  rw [← hiso.adjSpectralRadius_eq]
  have : Nontrivial V := by
    have h1 : 1 ≤ ns (⟨0, hb⟩ : Fin b).succ := hp1.trans (hp _)
    have h0 : 1 ≤ ns 0 := hp1.trans (hp 0)
    rw [← Fintype.one_lt_card_iff_nontrivial, Fintype.card_sum, Fintype.card_fin,
      card_cliqueUnion_verts, Fin.sum_univ_succ]
    have hle : ns (⟨0, hb⟩ : Fin b).succ ≤ ∑ j : Fin b, ns j.succ :=
      Finset.single_le_sum (f := fun j : Fin b ↦ ns j.succ) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ (⟨0, hb⟩ : Fin b))
    omega
  have hirr := (connected_joinCliqueUnion hs ns).isIrreducible_adjMatrix
  let w : V → ℝ := Matrix.perronVec (G.adjMatrix ℝ)
  have hw_pos : ∀ v : V, 0 < w v := Matrix.perronVec_pos hirr
  let x : Fin (b + 1) → ℝ := fun i ↦ perronRightVal s ns i
  have hx_pos : ∀ i : Fin (b + 1), 0 < x i := fun i ↦
    perronRightVal_pos hs (hp1.trans (hp i))
  have hx0_ge : ∀ i : Fin (b + 1), x i ≤ x 0 := fun i ↦
    perronRightVal_le_of_le hs (hp1.trans (hp i)) (hanti (Fin.zero_le i))
  let excess : V → Bool := fun v ↦
    match v with
    | .inl _ => false
    | .inr ⟨⟨0, _⟩, _⟩ => false
    | .inr ⟨⟨_ + 1, _⟩, y⟩ => decide (p ≤ y.val)
  have hex_inl : ∀ u : Fin s, excess (.inl u) = false := fun _ ↦ rfl
  have hex_zero : ∀ a : Fin (ns 0), excess (.inr ⟨0, a⟩) = false := fun _ ↦ rfl
  have hex_succ : ∀ (j : Fin b) (a : Fin (ns j.succ)),
      excess (.inr ⟨j.succ, a⟩) = decide (p ≤ a.val) := fun _ _ ↦ rfl
  let diff : V → V → ℝ := fun u v ↦ w u * (G'.adjMatrix ℝ u v - G.adjMatrix ℝ u v) * w v
  have hdiff_symm : ∀ u v : V, diff u v = diff v u := fun u v ↦ by
    simp only [diff, adjMatrix_apply, G'.symm.iff, G.symm.iff]
    ring
  have hpart_false : ∀ z : V, excess z = false →
      part z = match z with | .inl _ => none | .inr ⟨i, _⟩ => some i := by
    rintro (u | ⟨i, a⟩) hz
    · rfl
    · induction i using Fin.cases with
      | zero => rfl
      | succ j =>
        rw [hex_succ, decide_eq_false_iff_not, not_le] at hz
        rw [hpart_succ, ite_eq_left_iff.mpr fun h ↦ absurd hz h]
  have hpart_true : ∀ z : V, excess z = true → part z = some 0 := by
    rintro (u | ⟨i, a⟩) hz
    · cases hz
    · induction i using Fin.cases with
      | zero => cases hz
      | succ j =>
        rw [hex_succ, decide_eq_true_eq] at hz
        rw [hpart_succ, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hz)]
  have hdiff_ff : ∀ u v : V, excess u = false → excess v = false → diff u v = 0 := by
    intro u v hu hv
    simp only [diff, adjMatrix_apply]
    by_cases huv : u = v
    · subst huv; simp
    · have hiff : G'.Adj u v ↔ G.Adj u v := by
        rcases u with a | ⟨i, a⟩ <;> rcases v with c | ⟨j, c⟩
        · simp only [G, G', hpart_false (.inl a) hu, hpart_false (.inl c) hv,
            joinCliqueUnion_adj_inl, ne_eq, or_true, and_true]
          exact ⟨fun h h' ↦ h (congrArg Sum.inl h'), fun h h' ↦ h (Sum.inl.inj h')⟩
        · simp [G, G', hpart_false (.inl a) hu, hpart_false (.inr ⟨j, c⟩) hv]
        · simp [G, G', hpart_false (.inr ⟨i, a⟩) hu, hpart_false (.inl c) hv]
        · simp only [G, G', hpart_false (.inr ⟨i, a⟩) hu, hpart_false (.inr ⟨j, c⟩) hv,
            joinCliqueUnion_adj_inr, ne_eq, Option.some.injEq, reduceCtorEq, false_or]
          exact ⟨fun ⟨hne, hij⟩ ↦ ⟨fun h ↦ hne (congrArg Sum.inr h), hij⟩,
            fun ⟨hne, hij⟩ ↦ ⟨fun h ↦ hne (Sum.inr.inj h), hij⟩⟩
      by_cases hG : G.Adj u v
      · have hG' : G'.Adj u v := hiff.mpr hG
        simp [hG, hG']
      · have hG' : ¬ G'.Adj u v := fun h ↦ hG (hiff.mp h)
        simp [hG, hG']
  have hdiff_tt : ∀ u v : V, excess u = true → excess v = true → 0 ≤ diff u v := by
    intro u v hu hv
    simp only [diff, adjMatrix_apply]
    by_cases huv : u = v
    · subst huv; simp
    · have hG' : G'.Adj u v :=
        ⟨huv, Or.inr (Or.inr ((hpart_true u hu).trans (hpart_true v hv).symm))⟩
      simp only [hG', ↓reduceIte]
      split_ifs <;> nlinarith [(hw_pos u).le, (hw_pos v).le]
  let F := Finset.univ.filter (fun v : V ↦ excess v = false)
  let T := Finset.univ.filter (fun v : V ↦ excess v = true)
  have hrow_pos : ∀ u ∈ T, 0 < ∑ v ∈ F, diff u v := by
    intro u huT
    have hu : excess u = true := (Finset.mem_filter.mp huT).2
    rcases u with a | ⟨i, a⟩
    · exact Bool.noConfusion hu
    · induction i using Fin.cases with
      | zero => exact Bool.noConfusion hu
      | succ j =>
        rw [hex_succ, decide_eq_true_eq] at hu
        have hnsj_gt : p < ns j.succ := lt_of_le_of_lt hu a.isLt
        have hns0_gt : p < ns 0 := lt_of_lt_of_le hnsj_gt (hanti (Fin.zero_le j.succ))
        have hwu : w (.inr ⟨j.succ, a⟩) = x j.succ :=
          perronVec_joinCliqueUnion_inr hs ns j.succ a
        have hpart_u : part (.inr ⟨j.succ, a⟩) = some 0 := by
          rw [hpart_succ]
          exact ite_eq_right_iff.mpr fun h ↦ by omega
        have hsum_row : ∑ v ∈ F, diff (.inr ⟨j.succ, a⟩) v =
            x j.succ * ((ns 0 : ℝ) * x 0 - (p : ℝ) * x j.succ) := by
          simp only [F, Finset.sum_filter]
          rw [Fintype.sum_sum_type, Fintype.sum_sigma]
          have hleft0 : ∑ c : Fin s,
              (if excess (.inl c) = false then diff (.inr ⟨j.succ, a⟩) (.inl c) else 0) = 0 :=
            Finset.sum_eq_zero fun c _ ↦ by
              simp only [hex_inl, ↓reduceIte]
              exact diff_part_v_inl_eq_zero part hpart_inl G' (fun _ _ ↦ Iff.rfl) w _ c
          rw [hleft0, zero_add, Fin.sum_univ_succ]
          have hr0 : ∑ c : Fin (ns 0),
              (if excess (.inr ⟨0, c⟩) = false then
                diff (.inr ⟨j.succ, a⟩) (.inr ⟨0, c⟩) else 0) =
                (ns 0 : ℝ) * (x j.succ * x 0) := by
            have hterm : ∀ c : Fin (ns 0),
                (if excess (.inr ⟨0, c⟩) = false then
                  diff (.inr ⟨j.succ, a⟩) (.inr ⟨0, c⟩) else 0) = x j.succ * x 0 := by
              intro c
              have hwc : w (.inr ⟨0, c⟩) = x 0 := perronVec_joinCliqueUnion_inr hs ns 0 c
              have hadj' : G'.Adj (.inr ⟨j.succ, a⟩) (.inr ⟨0, c⟩) :=
                ⟨fun h ↦ Fin.succ_ne_zero j (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).1,
                 Or.inr (Or.inr (hpart_u.trans (hpart_zero c).symm))⟩
              have hadj : ¬ G.Adj (.inr ⟨j.succ, a⟩) (.inr ⟨0, c⟩) := by
                simp [G, Fin.succ_ne_zero j]
              simp only [hex_zero, ↓reduceIte, diff, adjMatrix_apply, hadj', hadj, hwu, hwc]
              ring
            simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hrtail : ∑ r : Fin b, ∑ c : Fin (ns r.succ),
              (if excess (.inr ⟨r.succ, c⟩) = false then
                diff (.inr ⟨j.succ, a⟩) (.inr ⟨r.succ, c⟩) else 0) =
                (p : ℝ) * -(x j.succ * x j.succ) := by
            rw [Finset.sum_eq_single j]
            · have hterm : ∀ c : Fin (ns j.succ),
                  (if excess (.inr ⟨j.succ, c⟩) = false then
                    diff (.inr ⟨j.succ, a⟩) (.inr ⟨j.succ, c⟩) else 0) =
                    if c.val < p then -(x j.succ * x j.succ) else 0 := by
                intro c
                rw [hex_succ]
                by_cases hcp : c.val < p
                · have hwc : w (.inr ⟨j.succ, c⟩) = x j.succ :=
                    perronVec_joinCliqueUnion_inr hs ns j.succ c
                  have hne_v : (⟨j.succ, a⟩ : Σ i : Fin (b + 1), Fin (ns i)) ≠ ⟨j.succ, c⟩ := by
                    intro h
                    have hval := congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
                    omega
                  have hadj' : ¬ G'.Adj (.inr ⟨j.succ, a⟩) (.inr ⟨j.succ, c⟩) := by
                    intro h
                    rcases h.2 with h1 | h2 | h3
                    · rw [hpart_u] at h1; cases h1
                    · rw [hpart_succ] at h2; split_ifs at h2
                    · rw [hpart_u, hpart_succ] at h3
                      split_ifs at h3
                      exact Fin.succ_ne_zero j (Option.some.inj h3).symm
                  have hadj : G.Adj (.inr ⟨j.succ, a⟩) (.inr ⟨j.succ, c⟩) :=
                    joinCliqueUnion_adj_inr.mpr ⟨hne_v, rfl⟩
                  have hdec : decide (p ≤ c.val) = false := decide_eq_false (by omega)
                  simp only [hdec, ↓reduceIte, hcp, diff, adjMatrix_apply, hadj', hadj, hwu, hwc]
                  ring
                · have hdec : decide (p ≤ c.val) = true := decide_eq_true (by omega)
                  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcp, hdec]
                  rfl
              simp_rw [hterm, ← Finset.sum_filter]
              rw [Finset.sum_const, card_filter_val_lt (hp j.succ), nsmul_eq_mul]
            · intro r _ hrne
              refine Finset.sum_eq_zero fun c _ ↦ ?_
              rw [hex_succ]
              by_cases hcp : c.val < p
              · have hadj' : ¬ G'.Adj (.inr ⟨j.succ, a⟩) (.inr ⟨r.succ, c⟩) := by
                  intro h
                  rcases h.2 with h1 | h2 | h3
                  · rw [hpart_u] at h1; cases h1
                  · rw [hpart_succ] at h2; split_ifs at h2
                  · rw [hpart_u, hpart_succ] at h3
                    split_ifs at h3
                    exact Fin.succ_ne_zero r (Option.some.inj h3).symm
                have hij : j.succ ≠ r.succ := fun h ↦ hrne (Fin.succ_inj.mp h).symm
                have hadj : ¬ G.Adj (.inr ⟨j.succ, a⟩) (.inr ⟨r.succ, c⟩) := by simp [G, hij]
                have hdec : decide (p ≤ c.val) = false := decide_eq_false (by omega)
                simp only [hdec, ↓reduceIte, diff, adjMatrix_apply, hadj', hadj]
                ring
              · have hdec : decide (p ≤ c.val) = true := decide_eq_true (by omega)
                simp only [hdec, Bool.true_eq_false, ↓reduceIte]
            · intro hj_mem
              exact absurd (Finset.mem_univ j) hj_mem
          rw [hr0, hrtail]
          ring
        rw [hsum_row]
        have hxj_pos : 0 < x j.succ := hx_pos j.succ
        have hxj0 : x j.succ ≤ x 0 := hx0_ge j.succ
        have hp_lt : (p : ℝ) < (ns 0 : ℝ) := by exact_mod_cast hns0_gt
        have hmulp : (p : ℝ) * x j.succ < (ns 0 : ℝ) * x 0 :=
          mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hp_lt hxj0 (Nat.cast_nonneg p) (hx_pos 0)
        nlinarith
  have hT_ne : T.Nonempty := by
    by_contra hT_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hT_empty
    have htail_lep : ∀ j : Fin b, ns j.succ ≤ p := by
      intro j
      by_contra hj_gtp
      have hmem : (Sum.inr ⟨j.succ, ⟨p, by omega⟩⟩ : V) ∈ T :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hex_succ]; exact decide_eq_true le_rfl⟩
      rw [hT_empty] at hmem
      exact Finset.notMem_empty _ hmem
    have hsum_split : ∑ i : Fin (b + 1), ns i = ns 0 + ∑ j : Fin b, ns j.succ :=
      Fin.sum_univ_succ ns
    have htail_sum : ∑ j : Fin b, ns j.succ ≤ b * p := by
      calc ∑ j : Fin b, ns j.succ ≤ ∑ _ : Fin b, p :=
            Finset.sum_le_sum fun j _ ↦ htail_lep j
        _ = b * p := by simp
    omega
  exact adjSpectralRadius_lt_of_perronVec_sum_pos G G' (connected_joinCliqueUnion hs ns)
    (sum_diff_pos_of_partition excess diff hdiff_symm hdiff_ff hdiff_tt hT_ne hrow_pos)

/-- Non-strict 2-block clique-join Perron shift bound: for an antitone sequence
`ns : Fin (b + 1) → ℕ` with `ns i ≥ p ≥ 1`, `∑ i, ns i + s = n`, `s ≥ 1`, and `b ≥ 1`,
`ρ(K_s ∨ (K_{n_0} ∪ ... ∪ K_{n_b})) ≤ ρ(K_s ∨ (K_{n - s - b p} ∪ b K_p))`. -/
theorem adjSpectralRadius_joinCliqueUnion_le_fanLin {b s n p : ℕ}
    (hs : 1 ≤ s) (hb : 1 ≤ b) (hp1 : 1 ≤ p) {ns : Fin (b + 1) → ℕ}
    (hsum : ∑ i : Fin (b + 1), ns i + s = n) (hanti : Antitone ns)
    (hp : ∀ i : Fin (b + 1), p ≤ ns i) :
    (joinCliqueUnion s ns).adjSpectralRadius ≤
      (joinCliqueUnion s (fanLinProfile (n - s - b * p) b p)).adjSpectralRadius := by
  rcases lt_or_eq_of_le (ns_zero_le_of_sum hsum hp) with hlt | heq0
  · exact (adjSpectralRadius_joinCliqueUnion_lt_fanLin hs hb hp1 hsum hanti hp hlt).le
  · have hns_eq := fanLinProfile_eq_of_ns_zero_eq hsum hp heq0
    subst hns_eq
    exact le_rfl

/-- Equality characterization in the 2-block clique-join Perron shift bound:
`ρ(K_s ∨ (K_{n_0} ∪ ... ∪ K_{n_b})) = ρ(K_s ∨ (K_{n - s - b p} ∪ b K_p))` if and only if
`ns = fanLinProfile (n - s - b * p) b p`. -/
theorem adjSpectralRadius_joinCliqueUnion_eq_fanLin_iff {b s n p : ℕ}
    (hs : 1 ≤ s) (hb : 1 ≤ b) (hp1 : 1 ≤ p) {ns : Fin (b + 1) → ℕ}
    (hsum : ∑ i : Fin (b + 1), ns i + s = n) (hanti : Antitone ns)
    (hp : ∀ i : Fin (b + 1), p ≤ ns i) :
    (joinCliqueUnion s ns).adjSpectralRadius =
        (joinCliqueUnion s (fanLinProfile (n - s - b * p) b p)).adjSpectralRadius ↔
      ns = fanLinProfile (n - s - b * p) b p := by
  constructor
  · intro heq
    have heq0 : ns 0 = n - s - b * p := by
      rcases lt_or_eq_of_le (ns_zero_le_of_sum hsum hp) with hlt | h0eq
      · exact absurd heq
          (ne_of_lt (adjSpectralRadius_joinCliqueUnion_lt_fanLin hs hb hp1 hsum hanti hp hlt))
      · exact h0eq
    exact fanLinProfile_eq_of_ns_zero_eq hsum hp heq0
  · rintro rfl
    rfl

end PerronShiftFanLin

/-! ### Subcase `s = k` of Theorem 1.5 -/

section FanLinSubcaseK

/-- Strict spectral inequality for the `s = k` subcase of Theorem 1.5 (Fan and Lin [BY]):
for `1 ≤ k`, `k + 1 ≤ δ`, and `2 * δ + 3 ≤ n + k`,
`ρ(K_k ∨ (K_{n - δ - 1} ∪ K_{δ - k + 1})) < ρ(extremalFanLinGraph n δ k)`. -/
theorem adjSpectralRadius_fanLin_k_lt {n δ k : ℕ} (hk : 1 ≤ k) (hδ : k + 1 ≤ δ)
    (hn : 2 * δ + 3 ≤ n + k) :
    (extremalJoinClique k (n - δ - 1) 1 (δ - k + 1)).adjSpectralRadius <
      (extremalFanLinGraph n δ k).adjSpectralRadius := by
  let ns : Fin 2 → ℕ := fanLinProfile (n - δ - 1) 1 (δ - k + 1)
  let V := Fin k ⊕ Σ i : Fin 2, Fin (ns i)
  let G := joinCliqueUnion k ns
  have hns0 : ns 0 = n - δ - 1 := rfl
  have hns1 : ns 1 = δ - k + 1 := rfl
  let part : V → Option (Fin (δ - k + 2)) := fun v ↦
    match v with
    | .inl _ => none
    | .inr ⟨⟨0, _⟩, a⟩ => if a.val < δ - k then none else some 0
    | .inr ⟨⟨1, _⟩, w⟩ => some w.succ
  let G' : SimpleGraph V :=
    { Adj := fun a b ↦ a ≠ b ∧ (part a = none ∨ part b = none ∨ part a = part b)
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by tauto⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  let _ : DecidableRel G'.Adj := fun a b ↦
    inferInstanceAs (Decidable (a ≠ b ∧ (part a = none ∨ part b = none ∨ part a = part b)))
  have hpart_inl : ∀ u : Fin k, part (.inl u) = none := fun _ ↦ rfl
  have hpart_0 : ∀ a : Fin (ns 0),
      part (.inr ⟨0, a⟩) = if a.val < δ - k then none else some 0 := fun _ ↦ rfl
  have hpart_succ0 : ∀ w : Fin (ns (Fin.succ 0)),
      part (.inr ⟨Fin.succ 0, w⟩) = some w.succ := fun _ ↦ rfl
  have hpart_1 : ∀ w : Fin (ns 1), part (.inr ⟨1, w⟩) = some w.succ := fun _ ↦ rfl
  have hcard_none : Fintype.card {v : V // part v = none} = δ := by
    rw [Fintype.card_subtype]
    let emb : Fin k ⊕ Fin (δ - k) ↪ V :=
      ⟨fun z ↦ match z with
        | .inl u => .inl u
        | .inr y => .inr ⟨0, ⟨y.val, by omega⟩⟩,
       fun z₁ z₂ h ↦ by
        rcases z₁ with u₁ | y₁ <;> rcases z₂ with u₂ | y₂
        · exact congrArg Sum.inl (Sum.inl.inj h)
        · cases h
        · cases h
        · have heq := Fin.mk.inj (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)
          exact congrArg Sum.inr (Fin.ext heq)⟩
    have hfil : (Finset.univ.filter fun v : V ↦ part v = none) = Finset.univ.image emb := by
      ext (u | ⟨i, a⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hpart_inl, Finset.mem_image, emb]
        exact ⟨fun _ ↦ ⟨.inl u, rfl⟩, fun _ ↦ trivial⟩
      · induction i using Fin.cases with
        | zero =>
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hpart_0, Finset.mem_image, emb]
          split_ifs with ha
          · exact ⟨fun _ ↦ ⟨.inr ⟨a.val, ha⟩,
              congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext rfl)))⟩, fun _ ↦ rfl⟩
          · refine ⟨fun h ↦ (by cases h), ?_⟩
            rintro ⟨u' | y, hz⟩
            · cases hz
            · have haval := Fin.mk.inj (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj hz)).2)
              omega
        | succ j =>
          obtain rfl : j = 0 := Subsingleton.elim j 0
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hpart_succ0,
            Finset.mem_image, emb]
          refine ⟨fun h ↦ (by cases h), ?_⟩
          rintro ⟨u' | y, hz⟩
          · cases hz
          · have h0 := congrArg Fin.val (Sigma.mk.inj (Sum.inr.inj hz)).1
            simp at h0
    rw [hfil, Finset.card_image_of_injective _ emb.injective, Finset.card_univ, Fintype.card_sum,
      Fintype.card_fin, Fintype.card_fin]
    omega
  have hcard_succ : ∀ m : Fin (δ - k + 1),
      Fintype.card {v : V // part v = some m.succ} = 1 := by
    intro m
    rw [Fintype.card_subtype]
    have hfil : (Finset.univ.filter fun v : V ↦ part v = some m.succ) = {.inr ⟨1, m⟩} := by
      ext (u | ⟨i, a⟩)
      · simp [hpart_inl]
      · induction i using Fin.cases with
        | zero =>
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hpart_0, Finset.mem_singleton]
          split_ifs
          · constructor <;> intro h <;> cases h
          · simp only [Option.some.injEq]
            exact ⟨fun h ↦ absurd h (Fin.succ_ne_zero m).symm, fun h ↦ by cases h⟩
        | succ j =>
          obtain rfl : j = 0 := Subsingleton.elim j 0
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hpart_succ0,
            Finset.mem_singleton]
          constructor
          · intro h
            have ham := Fin.succ_inj.mp (Option.some.inj h)
            exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq ham))
          · intro h
            have heq := eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2
            exact congrArg (fun z ↦ some z.succ) heq
    rw [hfil, Finset.card_singleton]
  have hcard_some : ∀ i : Fin (δ - k + 2),
      Fintype.card {v : V // part v = some i} =
        fanLinProfile (n + k - 2 * δ - 1) (δ - k + 1) 1 i := by
    intro i
    induction i using Fin.cases with
    | zero =>
      rw [fanLinProfile_zero]
      have hpart_sum := card_part_sum part
      have hV_c : Fintype.card V = n := by
        rw [Fintype.card_sum, Fintype.card_fin, card_cliqueUnion_verts, sum_fanLinProfile]
        omega
      rw [hcard_none, hV_c, Fin.sum_univ_succ] at hpart_sum
      have htail : ∑ m : Fin (δ - k + 1), Fintype.card {v : V // part v = some m.succ} =
          δ - k + 1 := by
        simp [hcard_succ]
      rw [htail] at hpart_sum
      omega
    | succ m =>
      rw [fanLinProfile_succ]
      exact hcard_succ m
  have hiso : G' ≃g joinCliqueUnion δ (fanLinProfile (n + k - 2 * δ - 1) (δ - k + 1) 1) :=
    isoJoinCliqueUnionOfPart G' δ (fanLinProfile (n + k - 2 * δ - 1) (δ - k + 1) 1) part
      (fun _ _ ↦ Iff.rfl) hcard_none hcard_some
  have hlhs : G.adjSpectralRadius =
      (extremalJoinClique k (n - δ - 1) 1 (δ - k + 1)).adjSpectralRadius :=
    adjSpectralRadius_joinCliqueUnion_fanLin_eq k (n - δ - 1) 1 (δ - k + 1)
  have hrhs : G'.adjSpectralRadius = (extremalFanLinGraph n δ k).adjSpectralRadius :=
    hiso.adjSpectralRadius_eq.trans
      (adjSpectralRadius_joinCliqueUnion_fanLin_eq δ (n + k - 2 * δ - 1) (δ - k + 1) 1)
  rw [← hlhs, ← hrhs]
  have : Nontrivial V := by
    rw [← Fintype.one_lt_card_iff_nontrivial, Fintype.card_sum, Fintype.card_fin,
      card_cliqueUnion_verts, sum_fanLinProfile]
    omega
  let w : V → ℝ := Matrix.perronVec (G.adjMatrix ℝ)
  let x₁ : ℝ := perronLeftVal k ns
  let x₂ : ℝ := perronRightVal k ns 0
  let x₃ : ℝ := perronRightVal k ns 1
  have hx₂_pos : 0 < x₂ := perronRightVal_pos hk (by omega)
  have hx₃_pos : 0 < x₃ := perronRightVal_pos hk (by omega)
  have hρ_gt : ((δ - k : ℕ) : ℝ) < G.adjSpectralRadius := by
    have hlt := lt_adjSpectralRadius_joinCliqueUnion_of_clique (s := k) (ns := ns) hk
      (i := 0) (by omega) ⟨1, by decide, by omega⟩
    have hle : ((δ - k : ℕ) : ℝ) + 1 ≤ ((k + ns 0 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : δ - k + 1 ≤ k + (n - δ - 1))
    linarith
  have hx₃_lt_x₂ : x₃ < x₂ := by
    have heq0 := perron_joinCliqueUnion_eq_right (s := k) (ns := ns) hk (i := 0) (by omega)
    have heq1 := perron_joinCliqueUnion_eq_right (s := k) (ns := ns) hk (i := 1) (by omega)
    change G.adjSpectralRadius * x₂ = (k : ℝ) * x₁ + ((ns 0 : ℝ) - 1) * x₂ at heq0
    change G.adjSpectralRadius * x₃ = (k : ℝ) * x₁ + ((ns 1 : ℝ) - 1) * x₃ at heq1
    have hcast1 : (ns 1 : ℝ) - 1 = ((δ - k : ℕ) : ℝ) := by
      rw [hns1, Nat.cast_add, Nat.cast_one]
      ring
    have hcast_diff : (ns 0 : ℝ) - 1 - ((δ - k : ℕ) : ℝ) = ((n + k - 2 * δ - 2 : ℕ) : ℝ) := by
      rw [hns0]
      have h1 : ((n - δ - 1 : ℕ) : ℝ) = (n : ℝ) - (δ : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n - δ), Nat.cast_sub (by omega : δ ≤ n), Nat.cast_one]
      have h2 : ((δ - k : ℕ) : ℝ) = (δ : ℝ) - (k : ℝ) := by
        rw [Nat.cast_sub (by omega : k ≤ δ)]
      have h3 : ((n + k - 2 * δ - 2 : ℕ) : ℝ) = (n : ℝ) + (k : ℝ) - 2 * (δ : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ n + k - 2 * δ),
          Nat.cast_sub (by omega : 2 * δ ≤ n + k), Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      rw [h1, h2, h3]
      ring
    rw [hcast1] at heq1
    have hdiff_eq :
        (G.adjSpectralRadius - ((δ - k : ℕ) : ℝ)) * (x₂ - x₃) =
          ((n + k - 2 * δ - 2 : ℕ) : ℝ) * x₂ := by
      calc (G.adjSpectralRadius - ((δ - k : ℕ) : ℝ)) * (x₂ - x₃)
          = (G.adjSpectralRadius * x₂ - ((δ - k : ℕ) : ℝ) * x₂) -
              (G.adjSpectralRadius * x₃ - ((δ - k : ℕ) : ℝ) * x₃) := by ring
        _ = ((ns 0 : ℝ) - 1 - ((δ - k : ℕ) : ℝ)) * x₂ := by
              rw [heq0, heq1]; ring
        _ = ((n + k - 2 * δ - 2 : ℕ) : ℝ) * x₂ := by rw [hcast_diff]
    have hpos1 : 0 < G.adjSpectralRadius - ((δ - k : ℕ) : ℝ) := by linarith
    have hpos2 : 0 < ((n + k - 2 * δ - 2 : ℕ) : ℝ) * x₂ := by
      have hposn : (0 : ℝ) < ((n + k - 2 * δ - 2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < n + k - 2 * δ - 2)
      exact mul_pos hposn hx₂_pos
    nlinarith
  let diff : V → V → ℝ := fun u v ↦ w u * (G'.adjMatrix ℝ u v - G.adjMatrix ℝ u v) * w v
  have hw_0 : ∀ a : Fin (ns 0), w (.inr ⟨0, a⟩) = x₂ :=
    perronVec_joinCliqueUnion_inr hk ns 0
  have hw_1 : ∀ a : Fin (ns 1), w (.inr ⟨1, a⟩) = x₃ :=
    perronVec_joinCliqueUnion_inr hk ns 1
  have hsum_diff : ∑ u : V, ∑ v : V, diff u v =
      ((δ - k : ℕ) : ℝ) * ((δ - k + 1 : ℕ) : ℝ) * x₃ * (2 * x₂ - x₃) := by
    rw [Fintype.sum_sum_type]
    have hleft0 : ∑ u : Fin k, ∑ v : V, diff (.inl u) v = 0 :=
      Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦
        diff_part_inl_eq_zero part hpart_inl G' (fun _ _ ↦ Iff.rfl) w u v
    rw [hleft0, zero_add, Fintype.sum_sigma, Fin.sum_univ_two]
    have hdiff_01 : ∀ (a : Fin (ns 0)) (b : Fin (ns 1)),
        diff (.inr ⟨0, a⟩) (.inr ⟨1, b⟩) = if a.val < δ - k then x₂ * x₃ else 0 := by
      intro a b
      by_cases ha : a.val < δ - k
      · have hpa : part (.inr ⟨0, a⟩) = none := by
          rw [hpart_0]; exact ite_eq_left_iff.mpr fun h ↦ absurd ha h
        have hadj' : G'.Adj (.inr ⟨0, a⟩) (.inr ⟨1, b⟩) :=
          ⟨(by intro h; cases h), Or.inl hpa⟩
        have hadj : ¬ G.Adj (.inr ⟨0, a⟩) (.inr ⟨1, b⟩) := by simp [G]
        simp only [diff, adjMatrix_apply,
          ite_eq_left_iff.mpr (fun h ↦ absurd hadj' h),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hadj),
          hw_0, hw_1, ite_eq_left_iff.mpr (fun h ↦ absurd ha h)]
        ring
      · have hpa : part (.inr ⟨0, a⟩) = some 0 := by
          rw [hpart_0]; exact ite_eq_right_iff.mpr fun h ↦ absurd h ha
        have hadj' : ¬ G'.Adj (.inr ⟨0, a⟩) (.inr ⟨1, b⟩) := by
          intro h
          rcases h.2 with h1 | h2 | h3
          · rw [hpa] at h1; cases h1
          · rw [hpart_1] at h2; cases h2
          · rw [hpa, hpart_1] at h3
            exact Fin.succ_ne_zero b (Option.some.inj h3).symm
        have hadj : ¬ G.Adj (.inr ⟨0, a⟩) (.inr ⟨1, b⟩) := by simp [G]
        simp [diff, adjMatrix_apply, hadj', hadj, ha]
    have hrow0 : ∑ a : Fin (ns 0), ∑ v : V, diff (.inr ⟨0, a⟩) v =
        ((δ - k : ℕ) : ℝ) * (((δ - k + 1 : ℕ) : ℝ) * (x₂ * x₃)) := by
      have hterm : ∀ a : Fin (ns 0), ∑ v : V, diff (.inr ⟨0, a⟩) v =
          if a.val < δ - k then ((δ - k + 1 : ℕ) : ℝ) * (x₂ * x₃) else 0 := by
        intro a
        rw [Fintype.sum_sum_type]
        have hl : ∑ u : Fin k, diff (.inr ⟨0, a⟩) (.inl u) = 0 :=
          Finset.sum_eq_zero fun u _ ↦
            diff_part_v_inl_eq_zero part hpart_inl G' (fun _ _ ↦ Iff.rfl) w _ u
        rw [hl, zero_add, Fintype.sum_sigma, Fin.sum_univ_two]
        have hs0 : ∑ b : Fin (ns 0), diff (.inr ⟨0, a⟩) (.inr ⟨0, b⟩) = 0 := by
          refine Finset.sum_eq_zero fun b _ ↦ ?_
          simp only [diff, adjMatrix_apply]
          by_cases hab : a = b
          · subst hab; simp
          · have hadj : G.Adj (.inr ⟨0, a⟩) (.inr ⟨0, b⟩) := by simp [G, hab]
            have hadj' : G'.Adj (.inr ⟨0, a⟩) (.inr ⟨0, b⟩) := by
              refine ⟨fun h ↦ hab (Fin.ext (Fin.mk.inj
                (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2))), ?_⟩
              by_cases ha : a.val < δ - k
              · left; rw [hpart_0]; exact ite_eq_left_iff.mpr fun h ↦ absurd ha h
              · by_cases hb : b.val < δ - k
                · right; left; rw [hpart_0]; exact ite_eq_left_iff.mpr fun h ↦ absurd hb h
                · right; right
                  rw [hpart_0, hpart_0, ite_eq_right_iff.mpr fun h ↦ absurd h ha,
                    ite_eq_right_iff.mpr fun h ↦ absurd h hb]
            simp [hadj', hadj]
        have hs1 : ∑ b : Fin (ns 1), diff (.inr ⟨0, a⟩) (.inr ⟨1, b⟩) =
            if a.val < δ - k then ((δ - k + 1 : ℕ) : ℝ) * (x₂ * x₃) else 0 := by
          simp_rw [hdiff_01]
          split_ifs with ha
          · simp [hns1]
          · simp
        rw [hs0, zero_add, hs1]
      simp_rw [hterm, ← Finset.sum_filter]
      rw [Finset.sum_const, card_filter_val_lt (by omega : δ - k ≤ ns 0), nsmul_eq_mul]
    have hrow1 : ∑ a : Fin (ns 1), ∑ v : V, diff (.inr ⟨1, a⟩) v =
        ((δ - k + 1 : ℕ) : ℝ) *
          (((δ - k : ℕ) : ℝ) * (x₂ * x₃) - ((δ - k : ℕ) : ℝ) * (x₃ * x₃)) := by
      have hterm : ∀ a : Fin (ns 1), ∑ v : V, diff (.inr ⟨1, a⟩) v =
          ((δ - k : ℕ) : ℝ) * (x₂ * x₃) - ((δ - k : ℕ) : ℝ) * (x₃ * x₃) := by
        intro a
        rw [Fintype.sum_sum_type]
        have hl : ∑ u : Fin k, diff (.inr ⟨1, a⟩) (.inl u) = 0 :=
          Finset.sum_eq_zero fun u _ ↦
            diff_part_v_inl_eq_zero part hpart_inl G' (fun _ _ ↦ Iff.rfl) w _ u
        rw [hl, zero_add, Fintype.sum_sigma, Fin.sum_univ_two]
        have hs0 : ∑ b : Fin (ns 0), diff (.inr ⟨1, a⟩) (.inr ⟨0, b⟩) =
            ((δ - k : ℕ) : ℝ) * (x₂ * x₃) := by
          have hb : ∀ b : Fin (ns 0), diff (.inr ⟨1, a⟩) (.inr ⟨0, b⟩) =
              if b.val < δ - k then x₂ * x₃ else 0 := by
            intro b
            have hsym : diff (.inr ⟨1, a⟩) (.inr ⟨0, b⟩) = diff (.inr ⟨0, b⟩) (.inr ⟨1, a⟩) := by
              simp only [diff, adjMatrix_apply, G'.symm.iff, G.symm.iff]
              ring
            rw [hsym, hdiff_01]
          simp_rw [hb, ← Finset.sum_filter]
          rw [Finset.sum_const, card_filter_val_lt (by omega : δ - k ≤ ns 0), nsmul_eq_mul]
        have hs1 : ∑ b : Fin (ns 1), diff (.inr ⟨1, a⟩) (.inr ⟨1, b⟩) =
            -((δ - k : ℕ) : ℝ) * (x₃ * x₃) := by
          have hb : ∀ b : Fin (ns 1), diff (.inr ⟨1, a⟩) (.inr ⟨1, b⟩) =
              if a ≠ b then -(x₃ * x₃) else 0 := by
            intro b
            by_cases hab : a = b
            · subst hab; simp [diff]
            · have hadj' : ¬ G'.Adj (.inr ⟨1, a⟩) (.inr ⟨1, b⟩) := by
                intro h
                rcases h.2 with h1 | h2 | h3
                · rw [hpart_1] at h1; cases h1
                · rw [hpart_1] at h2; cases h2
                · rw [hpart_1, hpart_1] at h3
                  exact hab (Fin.succ_inj.mp (Option.some.inj h3))
              have hadj : G.Adj (.inr ⟨1, a⟩) (.inr ⟨1, b⟩) := by simp [G, hab]
              simp only [diff, adjMatrix_apply,
                ite_eq_right_iff.mpr (fun h ↦ absurd h hadj'),
                ite_eq_left_iff.mpr (fun h ↦ absurd hadj h), hw_1, hab, ne_eq,
                not_false_eq_true, ↓reduceIte]
              ring
          simp_rw [hb, ← Finset.sum_filter]
          have hcard : (Finset.univ.filter fun b : Fin (ns 1) ↦ a ≠ b).card = δ - k := by
            have hfil :
                (Finset.univ.filter fun b : Fin (ns 1) ↦ a ≠ b) = Finset.univ.erase a := by
              ext b; simp [ne_comm]
            rw [hfil, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
              Fintype.card_fin, hns1]
            omega
          rw [Finset.sum_const, hcard, nsmul_eq_mul]
          ring
        rw [hs0, hs1]
        ring
      simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hns1, nsmul_eq_mul]
    rw [hrow0, hrow1]
    ring
  have hpos_diff : 0 < ((δ - k : ℕ) : ℝ) * ((δ - k + 1 : ℕ) : ℝ) * x₃ * (2 * x₂ - x₃) := by
    have h1 : (0 : ℝ) < ((δ - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < δ - k)
    have h2 : (0 : ℝ) < ((δ - k + 1 : ℕ) : ℝ) := by positivity
    exact mul_pos (mul_pos (mul_pos h1 h2) hx₃_pos) (by linarith)
  exact adjSpectralRadius_lt_of_perronVec_sum_pos G G' (connected_joinCliqueUnion hk ns)
    (hsum_diff ▸ hpos_diff)

end FanLinSubcaseK

end Papers.arxiv_2605_27173

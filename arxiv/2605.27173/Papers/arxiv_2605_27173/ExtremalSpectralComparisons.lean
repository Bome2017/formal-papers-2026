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
# Spectral Radius Comparison for the `s = k + 1` Extremal Graph (Lemma 2.5)

This module proves Lemma 2.5 of Zhong and Lu (`arXiv:2605.27173`, Section 2):

- `adjSpectralRadius_kPlusOne_lt_extremalCriticalGraph` (**Lemma 2.5**):
  for $n \ge 8\delta - 5k + 20$, $k \ge 1$, and $\delta \ge k + 2$,
  $$\rho(K_{k+1} \vee (K_{n - \delta - 4} \cup K_3 \cup K_{\delta - k}))
    < \rho(K_\delta \vee (K_{n - 2\delta + k - 3} \cup K_3 \cup (\delta - k) K_1)).$$

## Main declarations

- `adjSpectralRadius_kPlusOne_lt_extremalCriticalGraph` (Lemma 2.5)

## Source correspondence

Corresponds to `fractional.tex` (`arXiv:2605.27173`):
- `\label{le:2.5.}`: `adjSpectralRadius_kPlusOne_lt_extremalCriticalGraph`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_27173

open SimpleGraph Matrix

/-! ### Lemma 2.5: Comparing $s = k + 1$ with $s = \delta$ -/

section Lemma25

/-- **Lemma 2.5**: for `n ≥ 8 * δ - 5 * k + 20`, `k ≥ 1`, and `δ ≥ k + 2`,
`ρ(K_{k+1} ∨ (K_{n - δ - 4} ∪ K_3 ∪ K_{δ - k})) < ρ(extremalCriticalGraph n δ k)`. -/
theorem adjSpectralRadius_kPlusOne_lt_extremalCriticalGraph {n δ k : ℕ} (hk : 1 ≤ k)
    (hδ : k + 2 ≤ δ) (hn : 8 * δ + 20 ≤ n + 5 * k) :
    (joinCliqueWithTriangle (k + 1) (n - δ - 4) 1 (δ - k)).adjSpectralRadius <
      (extremalCriticalGraph n δ k).adjSpectralRadius := by
  let ns : Fin 3 → ℕ := triangleProfile (n - δ - 4) 1 (δ - k)
  let V := Fin (k + 1) ⊕ Σ i : Fin 3, Fin (ns i)
  let G := joinCliqueUnion (k + 1) ns
  let part : V → Option (Fin (δ - k + 2)) := fun v ↦
    match v with
    | .inl _ => none
    | .inr ⟨⟨0, _⟩, x⟩ => if x.val < δ - k - 1 then none else some 0
    | .inr ⟨⟨1, _⟩, _⟩ => some 1
    | .inr ⟨⟨2, _⟩, x⟩ => some (x.succ.succ)
  let G' : SimpleGraph V :=
    { Adj := fun a b ↦ a ≠ b ∧ (part a = none ∨ part b = none ∨ part a = part b)
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by tauto⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  let _ : DecidableRel G'.Adj := fun a b ↦
    inferInstanceAs (Decidable (a ≠ b ∧ (part a = none ∨ part b = none ∨ part a = part b)))
  have hns0 : ns 0 = n - δ - 4 := rfl
  have hns1 : ns 1 = 3 := rfl
  have hns2 : ns 2 = δ - k := rfl
  have hpart_0 : ∀ x : Fin (ns 0),
      part (.inr ⟨0, x⟩) = if x.val < δ - k - 1 then none else some 0 := fun _ ↦ rfl
  have hpart_1 : ∀ x : Fin (ns 1), part (.inr ⟨1, x⟩) = some 1 := fun _ ↦ rfl
  have hpart_2 : ∀ x : Fin (ns 2), part (.inr ⟨2, x⟩) = some x.succ.succ := fun _ ↦ rfl
  have hpart_succ0 : ∀ x : Fin (ns (Fin.succ 0)),
      part (.inr ⟨Fin.succ 0, x⟩) = some 1 := fun _ ↦ rfl
  have hpart_succ1 : ∀ x : Fin (ns (Fin.succ 0).succ),
      part (.inr ⟨(Fin.succ 0).succ, x⟩) = some x.succ.succ := fun _ ↦ rfl
  have hcard_none : Fintype.card {v : V // part v = none} = δ := by
    rw [Fintype.card_subtype]
    let emb : Fin (k + 1) ⊕ Fin (δ - k - 1) ↪ V :=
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
      ext (u | ⟨i', x⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, part, Finset.mem_image, emb]
        exact ⟨fun _ ↦ ⟨.inl u, rfl⟩, fun _ ↦ trivial⟩
      · induction i' using Fin.cases with
        | zero =>
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hpart_0, Finset.mem_image, emb]
          split_ifs with hx
          · refine ⟨fun _ ↦ ⟨.inr ⟨x.val, hx⟩, ?_⟩, fun _ ↦ rfl⟩
            exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext rfl)))
          · constructor
            · intro h; cases h
            · rintro ⟨u' | y, hz⟩
              · cases hz
              · have hxval := Fin.mk.inj (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj hz)).2)
                omega
        | succ i'' =>
          induction i'' using Fin.cases with
          | zero =>
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, hpart_succ0, Finset.mem_image,
              emb, reduceCtorEq, false_iff, not_exists]
            rintro (u' | y) hz
            · cases hz
            · have h0 := congrArg Fin.val (Sigma.mk.inj (Sum.inr.inj hz)).1
              simp at h0
          | succ j =>
            have hj0 : j = 0 := Fin.ext (by omega)
            subst hj0
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, hpart_succ1, Finset.mem_image,
              emb]
            constructor
            · intro h; cases h
            · rintro ⟨u' | y, hz⟩
              · cases hz
              · have h0 := congrArg Fin.val (Sigma.mk.inj (Sum.inr.inj hz)).1
                simp at h0
    rw [hfil, Finset.card_image_of_injective _ emb.injective, Finset.card_univ, Fintype.card_sum,
      Fintype.card_fin, Fintype.card_fin]
    omega
  have hcard_some : ∀ i : Fin (δ - k + 2),
      Fintype.card {v : V // part v = some i} =
        triangleProfile (n + k - 2 * δ - 3) (δ - k) 1 i := by
    intro i
    rw [Fintype.card_subtype]
    induction i using Fin.cases with
    | zero =>
      rw [triangleProfile_zero]
      let emb : Fin (n + k - 2 * δ - 3) ↪ V :=
        ⟨fun z ↦ .inr ⟨0, ⟨z.val + (δ - k - 1), by omega⟩⟩, fun z₁ z₂ h ↦ by
          have heq := Fin.mk.inj (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)
          exact Fin.ext (by omega)⟩
      have hfil : (Finset.univ.filter fun v : V ↦ part v = some 0) = Finset.univ.image emb := by
        ext (u | ⟨i', x⟩)
        · dsimp only [part]
          simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_image, emb,
            reduceCtorEq, and_false, exists_false]
        · induction i' using Fin.cases with
          | zero =>
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, hpart_0, Finset.mem_image,
              emb]
            split_ifs with hx
            · constructor
              · intro h; cases h
              · rintro ⟨z, hz⟩
                have hxval := Fin.mk.inj (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj hz)).2)
                omega
            · refine ⟨fun _ ↦ ⟨⟨x.val - (δ - k - 1), by
                have hxlt : x.val < n - δ - 4 := x.isLt; omega⟩, ?_⟩,
                fun _ ↦ rfl⟩
              exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext (by simp; omega))))
          | succ i'' =>
            induction i'' using Fin.cases with
            | zero =>
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, hpart_succ0,
                Finset.mem_image, emb, Option.some.injEq]
              refine ⟨fun h ↦ by have hv := congrArg Fin.val h; simp at hv, ?_⟩
              rintro ⟨z, hz⟩
              have h0 := congrArg Fin.val (Sigma.mk.inj (Sum.inr.inj hz)).1
              simp at h0
            | succ j =>
              have hj0 : j = 0 := Fin.ext (by omega)
              subst hj0
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, hpart_succ1,
                Finset.mem_image, emb]
              constructor
              · intro h
                have hv := congrArg Fin.val (Option.some.inj h)
                simp at hv
              · rintro ⟨z, hz⟩
                have h0 := congrArg Fin.val (Sigma.mk.inj (Sum.inr.inj hz)).1
                simp at h0
      rw [hfil, Finset.card_image_of_injective _ emb.injective, Finset.card_univ, Fintype.card_fin]
    | succ i' =>
      induction i' using Fin.cases with
      | zero =>
        rw [Fin.succ_zero_eq_one, triangleProfile_one]
        let emb : Fin 3 ↪ V :=
          ⟨fun z ↦ .inr ⟨1, z⟩, fun z₁ z₂ h ↦
            eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2⟩
        have hfil : (Finset.univ.filter fun v : V ↦ part v = some 1) =
            Finset.univ.image emb := by
          ext (u | ⟨i'', x⟩)
          · dsimp only [part]
            simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_image, emb,
              reduceCtorEq, and_false, exists_false]
          · induction i'' using Fin.cases with
            | zero =>
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, hpart_0, Finset.mem_image,
                emb]
              split_ifs with hx
              · simp only [false_iff, not_exists]
                intro z hz
                have h0 := congrArg Fin.val (Sigma.mk.inj (Sum.inr.inj hz)).1
                simp at h0
              · simp only [Option.some.injEq]
                refine ⟨fun h ↦ by have hv := congrArg Fin.val h; simp at hv, ?_⟩
                rintro ⟨z, hz⟩
                have h0 := congrArg Fin.val (Sigma.mk.inj (Sum.inr.inj hz)).1
                simp at h0
            | succ i''' =>
              induction i''' using Fin.cases with
              | zero =>
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, hpart_succ0,
                  Finset.mem_image, emb]
                exact ⟨fun _ ↦ ⟨⟨x.val, x.isLt⟩,
                  congrArg Sum.inr (Sigma.ext Fin.succ_zero_eq_one.symm (heq_of_eq (Fin.ext rfl)))⟩,
                  fun _ ↦ trivial⟩
              | succ j =>
                have hj0 : j = 0 := Fin.ext (by omega)
                subst hj0
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, hpart_succ1,
                  Finset.mem_image, emb]
                constructor
                · intro h
                  have hv := congrArg Fin.val (Option.some.inj h)
                  simp at hv
                · rintro ⟨z, hz⟩
                  have h0 := congrArg Fin.val (Sigma.mk.inj (Sum.inr.inj hz)).1
                  simp at h0
        rw [hfil, Finset.card_image_of_injective _ emb.injective, Finset.card_univ,
          Fintype.card_fin]
      | succ m =>
        rw [triangleProfile_succ_succ]
        have hfil : (Finset.univ.filter fun v : V ↦ part v = some m.succ.succ) =
            {.inr ⟨2, ⟨m.val, by omega⟩⟩} := by
          ext (u | ⟨i'', x⟩)
          · dsimp only [part]; simp
          · induction i'' using Fin.cases with
            | zero =>
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, hpart_0,
                Finset.mem_singleton]
              split_ifs
              · constructor <;> intro h <;> cases h
              · simp only [Option.some.injEq]
                constructor
                · intro h; have hv := congrArg Fin.val h; simp at hv
                · intro h; cases h
            | succ i''' =>
              induction i''' using Fin.cases with
              | zero =>
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, hpart_succ0,
                  Option.some.injEq, Finset.mem_singleton]
                constructor
                · intro h; have hv := congrArg Fin.val h; simp at hv
                · intro h; cases h
              | succ j =>
                have hj0 : j = 0 := Fin.ext (by omega)
                subst hj0
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, hpart_succ1,
                  Finset.mem_singleton]
                constructor
                · intro hxm
                  have hv := Fin.succ_inj.mp (Fin.succ_inj.mp (Option.some.inj hxm))
                  exact congrArg Sum.inr
                    (Sigma.ext rfl (heq_of_eq (Fin.ext (congrArg Fin.val hv))))
                · intro h
                  have heq := eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2
                  exact congrArg (fun z ↦ some z.succ.succ) (Fin.ext (congrArg Fin.val heq))
        rw [hfil, Finset.card_singleton]
  have hiso : G' ≃g extremalCriticalGraph n δ k :=
    isoJoinCliqueUnionOfPart G' δ (triangleProfile (n + k - 2 * δ - 3) (δ - k) 1) part
      (fun _ _ ↦ Iff.rfl) hcard_none hcard_some
  change G.adjSpectralRadius < (extremalCriticalGraph n δ k).adjSpectralRadius
  rw [← hiso.adjSpectralRadius_eq]
  have : Nontrivial V := by
    rw [← Fintype.one_lt_card_iff_nontrivial, Fintype.card_sum, Fintype.card_fin,
      card_cliqueUnion_verts, sum_triangleProfile]
    omega
  have hirr := (connected_joinCliqueUnion (by omega : 1 ≤ k + 1) ns).isIrreducible_adjMatrix
  let w : V → ℝ := Matrix.perronVec (G.adjMatrix ℝ)
  have hw_pos : ∀ v : V, 0 < w v := Matrix.perronVec_pos hirr
  have hw_norm : w ⬝ᵥ w = 1 := Matrix.perronVec_dotProduct_self hirr
  have hw_eig : G.adjMatrix ℝ *ᵥ w = G.adjSpectralRadius • w := by
    rw [← perronRoot_adjMatrix_eq]
    exact Matrix.mulVec_perronVec hirr
  have hG_ray : w ⬝ᵥ (G.adjMatrix ℝ *ᵥ w) = G.adjSpectralRadius := by
    rw [hw_eig, dotProduct_smul, smul_eq_mul, hw_norm, mul_one]
  have hG'_ray : w ⬝ᵥ (G'.adjMatrix ℝ *ᵥ w) ≤ G'.adjSpectralRadius := by
    simpa [hw_norm] using G'.adjSpectralRadius_dotProduct_mulVec_le w
  let x₁ : ℝ := perronLeftVal (k + 1) ns
  let x₂ : ℝ := perronRightVal (k + 1) ns 0
  let x₃ : ℝ := perronRightVal (k + 1) ns 1
  let x₄ : ℝ := perronRightVal (k + 1) ns 2
  have hx₂_pos : 0 < x₂ := perronRightVal_pos (by omega) (by omega)
  have hx₃_pos : 0 < x₃ := perronRightVal_pos (by omega) (by omega)
  have hx₄_pos : 0 < x₄ := perronRightVal_pos (by omega) (by omega)
  have heq2 := perron_joinCliqueUnion_eq_right (s := k + 1) (ns := ns) (by omega)
    (i := 0) (by omega)
  have heq4 := perron_joinCliqueUnion_eq_right (s := k + 1) (ns := ns) (by omega)
    (i := 2) (by omega)
  have hρ_gt : ((n - δ - 4 : ℕ) : ℝ) < G.adjSpectralRadius := by
    have hlt := lt_adjSpectralRadius_joinCliqueUnion_of_clique (s := k + 1) (ns := ns)
      (by omega) (i := 0) (by omega) ⟨1, by decide, by omega⟩
    have hcast : (((k + 1 + ns 0 : ℕ) : ℝ) - 1) = ((n + k - δ - 4 : ℕ) : ℝ) := by
      have hsum_k : k + 1 + ns 0 = (n + k - δ - 4) + 1 := by omega
      rw [hsum_k, Nat.cast_add, Nat.cast_one]
      ring
    have hle_c : ((n - δ - 4 : ℕ) : ℝ) ≤ ((n + k - δ - 4 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : n - δ - 4 ≤ n + k - δ - 4)
    linarith
  have hx₄_lt_x₂ : x₄ < x₂ := by
    have hdiff_eq :
        (G.adjSpectralRadius - ((δ - k - 1 : ℕ) : ℝ)) * (x₂ - x₄) =
          ((n - 2 * δ + k - 4 : ℕ) : ℝ) * x₂ := by
      have hcast2 : ((ns 0 : ℝ) - 1) = ((n - δ - 4 : ℕ) : ℝ) - 1 := by
        rw [hns0]
      have hcast4 : ((ns 2 : ℝ) - 1) = ((δ - k - 1 : ℕ) : ℝ) := by
        rw [hns2, Nat.cast_sub (by omega : 1 ≤ δ - k), Nat.cast_one]
      have hcastn : ((n - δ - 4 : ℕ) : ℝ) - 1 - ((δ - k - 1 : ℕ) : ℝ) =
          ((n - 2 * δ + k - 4 : ℕ) : ℝ) := by
        have hcast_eq : ((n - 2 * δ + k - 4 : ℕ) : ℝ) =
            (n : ℝ) - 2 * (δ : ℝ) + (k : ℝ) - 4 := by
          rw [Nat.cast_sub (by omega : 4 ≤ n - 2 * δ + k),
            Nat.cast_add, Nat.cast_sub (by omega : 2 * δ ≤ n),
            Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat]
        have h1 : ((n - δ - 4 : ℕ) : ℝ) = (n : ℝ) - (δ : ℝ) - 4 := by
          rw [Nat.cast_sub (by omega : 4 ≤ n - δ),
            Nat.cast_sub (by omega : δ ≤ n), Nat.cast_ofNat]
        have h2 : ((δ - k - 1 : ℕ) : ℝ) = (δ : ℝ) - (k : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ δ - k),
            Nat.cast_sub (by omega : k ≤ δ), Nat.cast_one]
        rw [hcast_eq, h1, h2]
        ring
      change G.adjSpectralRadius * x₂ = _ at heq2
      change G.adjSpectralRadius * x₄ = _ at heq4
      rw [hcast2] at heq2
      rw [hcast4] at heq4
      calc
        (G.adjSpectralRadius - ((δ - k - 1 : ℕ) : ℝ)) * (x₂ - x₄)
          = (G.adjSpectralRadius * x₂ - ((δ - k - 1 : ℕ) : ℝ) * x₂) -
              (G.adjSpectralRadius * x₄ - ((δ - k - 1 : ℕ) : ℝ) * x₄) := by ring
        _ = (((n - δ - 4 : ℕ) : ℝ) - 1 - ((δ - k - 1 : ℕ) : ℝ)) * x₂ := by
              rw [heq2, heq4]; ring
        _ = ((n - 2 * δ + k - 4 : ℕ) : ℝ) * x₂ := by rw [hcastn]
    have hpos1 : 0 < G.adjSpectralRadius - ((δ - k - 1 : ℕ) : ℝ) := by
      have hlt_c : ((δ - k - 1 : ℕ) : ℝ) < ((n - δ - 4 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : δ - k - 1 < n - δ - 4)
      linarith
    have hpos2 : 0 < ((n - 2 * δ + k - 4 : ℕ) : ℝ) * x₂ := by
      have hposn : (0 : ℝ) < ((n - 2 * δ + k - 4 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < n - 2 * δ + k - 4)
      exact mul_pos hposn hx₂_pos
    nlinarith
  let diff : V → V → ℝ := fun u v ↦ w u * (G'.adjMatrix ℝ u v - G.adjMatrix ℝ u v) * w v
  have hquad_diff : w ⬝ᵥ (G'.adjMatrix ℝ *ᵥ w) - w ⬝ᵥ (G.adjMatrix ℝ *ᵥ w) =
      ∑ u : V, ∑ v : V, diff u v := by
    simp only [dotProduct, Matrix.mulVec, diff, Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    ring
  have hsum_diff : ∑ u : V, ∑ v : V, diff u v =
      ((δ - k - 1 : ℕ) : ℝ) * (((δ - k : ℕ) : ℝ) * x₄ * (2 * x₂ - x₄) + 6 * x₂ * x₃) := by
    have hw_inl : ∀ u : Fin (k + 1), w (.inl u) = x₁ :=
      perronVec_joinCliqueUnion_inl (by omega) ns
    have hw_0 : ∀ x : Fin (ns 0), w (.inr ⟨0, x⟩) = x₂ :=
      perronVec_joinCliqueUnion_inr (by omega) ns 0
    have hw_1 : ∀ x : Fin (ns 1), w (.inr ⟨1, x⟩) = x₃ :=
      perronVec_joinCliqueUnion_inr (by omega) ns 1
    have hw_2 : ∀ x : Fin (ns 2), w (.inr ⟨2, x⟩) = x₄ :=
      perronVec_joinCliqueUnion_inr (by omega) ns 2
    have hdiff_inl : ∀ (u : Fin (k + 1)) (v : V), diff (.inl u) v = 0 := by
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
    have hdiff_v_inl : ∀ (u : V) (v : Fin (k + 1)), diff u (.inl v) = 0 := by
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
    rw [Fintype.sum_sum_type]
    have hleft0 : ∑ u : Fin (k + 1), ∑ v : V, diff (.inl u) v = 0 :=
      Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ hdiff_inl u v
    rw [hleft0, zero_add, Fintype.sum_sigma, Fin.sum_univ_three]
    have hrow0 : ∑ a : Fin (ns 0), ∑ v : V, diff (.inr ⟨0, a⟩) v =
        ((δ - k - 1 : ℕ) : ℝ) * (3 * (x₂ * x₃) + ((δ - k : ℕ) : ℝ) * (x₂ * x₄)) := by
      have hterm : ∀ a : Fin (ns 0), ∑ v : V, diff (.inr ⟨0, a⟩) v =
          if a.val < δ - k - 1 then
            3 * (x₂ * x₃) + ((δ - k : ℕ) : ℝ) * (x₂ * x₄)
          else 0 := by
        intro a
        rw [Fintype.sum_sum_type]
        have hl : ∑ u : Fin (k + 1), diff (.inr ⟨0, a⟩) (.inl u) = 0 :=
          Finset.sum_eq_zero fun u _ ↦ hdiff_v_inl _ u
        rw [hl, zero_add, Fintype.sum_sigma, Fin.sum_univ_three]
        by_cases ha : a.val < δ - k - 1
        · have hpart_a : part (.inr ⟨0, a⟩) = none := by
            change (if a.val < δ - k - 1 then none else some 0) = none
            exact ite_eq_left_iff.mpr fun h ↦ absurd ha h
          have hs0 : ∑ b : Fin (ns 0), diff (.inr ⟨0, a⟩) (.inr ⟨0, b⟩) = 0 := by
            refine Finset.sum_eq_zero fun b _ ↦ ?_
            simp only [diff, adjMatrix_apply]
            by_cases hab : a = b
            · subst hab; simp
            · have hadj' : G'.Adj (.inr ⟨0, a⟩) (.inr ⟨0, b⟩) :=
                ⟨fun h ↦ hab (Fin.ext (Fin.mk.inj
                  (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2))), Or.inl hpart_a⟩
              have hadj : G.Adj (.inr ⟨0, a⟩) (.inr ⟨0, b⟩) := by
                simp [G, hab]
              simp [hadj', hadj]
          have hs1 : ∑ b : Fin (ns 1), diff (.inr ⟨0, a⟩) (.inr ⟨1, b⟩) =
              3 * (x₂ * x₃) := by
            have h1 : ∀ b : Fin (ns 1), diff (.inr ⟨0, a⟩) (.inr ⟨1, b⟩) = x₂ * x₃ := by
              intro b
              have hadj' : G'.Adj (.inr ⟨0, a⟩) (.inr ⟨1, b⟩) :=
                ⟨(by intro h; cases h), Or.inl hpart_a⟩
              have hadj : ¬ G.Adj (.inr ⟨0, a⟩) (.inr ⟨1, b⟩) := by simp [G]
              simp only [diff, adjMatrix_apply,
                ite_eq_left_iff.mpr (fun h ↦ absurd hadj' h),
                ite_eq_right_iff.mpr (fun h ↦ absurd h hadj), hw_0, hw_1]
              ring
            simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hns1,
              nsmul_eq_mul]; norm_num
          have hs2 : ∑ b : Fin (ns 2), diff (.inr ⟨0, a⟩) (.inr ⟨2, b⟩) =
              ((δ - k : ℕ) : ℝ) * (x₂ * x₄) := by
            have h2 : ∀ b : Fin (ns 2), diff (.inr ⟨0, a⟩) (.inr ⟨2, b⟩) = x₂ * x₄ := by
              intro b
              have hadj' : G'.Adj (.inr ⟨0, a⟩) (.inr ⟨2, b⟩) :=
                ⟨(by intro h; cases h), Or.inl hpart_a⟩
              have hadj : ¬ G.Adj (.inr ⟨0, a⟩) (.inr ⟨2, b⟩) := by simp [G]
              simp only [diff, adjMatrix_apply,
                ite_eq_left_iff.mpr (fun h ↦ absurd hadj' h),
                ite_eq_right_iff.mpr (fun h ↦ absurd h hadj), hw_0, hw_2]
              ring
            simp only [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hns2, nsmul_eq_mul]
          rw [hs0, hs1, hs2, zero_add, ite_eq_left_iff.mpr fun h ↦ absurd ha h]
        · have hpart_a : part (.inr ⟨0, a⟩) = some 0 := by
            change (if a.val < δ - k - 1 then none else some 0) = some 0
            exact ite_eq_right_iff.mpr fun h ↦ absurd h ha
          have hs0 : ∑ b : Fin (ns 0), diff (.inr ⟨0, a⟩) (.inr ⟨0, b⟩) = 0 := by
            refine Finset.sum_eq_zero fun b _ ↦ ?_
            simp only [diff, adjMatrix_apply]
            by_cases hab : a = b
            · subst hab; simp
            · have hadj : G.Adj (.inr ⟨0, a⟩) (.inr ⟨0, b⟩) := by simp [G, hab]
              have hadj' : G'.Adj (.inr ⟨0, a⟩) (.inr ⟨0, b⟩) := by
                refine ⟨fun h ↦ hab (Fin.ext (Fin.mk.inj
                  (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2))), ?_⟩
                by_cases hb : b.val < δ - k - 1
                · right; left
                  change (if b.val < δ - k - 1 then none else some 0) = none
                  exact ite_eq_left_iff.mpr fun h ↦ absurd hb h
                · right; right
                  rw [hpart_a]
                  symm
                  change (if b.val < δ - k - 1 then none else some 0) = some 0
                  exact ite_eq_right_iff.mpr fun h ↦ absurd h hb
              simp [hadj', hadj]
          have hs1 : ∑ b : Fin (ns 1), diff (.inr ⟨0, a⟩) (.inr ⟨1, b⟩) = 0 := by
            refine Finset.sum_eq_zero fun b _ ↦ ?_
            have hadj' : ¬ G'.Adj (.inr ⟨0, a⟩) (.inr ⟨1, b⟩) := by
              intro h
              rcases h.2 with h1 | h2 | h3
              · rw [hpart_a] at h1; cases h1
              · dsimp only [part] at h2; cases h2
              · rw [hpart_a] at h3; dsimp only [part] at h3; cases Option.some.inj h3
            have hadj : ¬ G.Adj (.inr ⟨0, a⟩) (.inr ⟨1, b⟩) := by simp [G]
            simp [diff, adjMatrix_apply, hadj', hadj]
          have hs2 : ∑ b : Fin (ns 2), diff (.inr ⟨0, a⟩) (.inr ⟨2, b⟩) = 0 := by
            refine Finset.sum_eq_zero fun b _ ↦ ?_
            have hadj' : ¬ G'.Adj (.inr ⟨0, a⟩) (.inr ⟨2, b⟩) := by
              intro h
              rcases h.2 with h1 | h2 | h3
              · rw [hpart_a] at h1; cases h1
              · dsimp only [part] at h2; cases h2
              · rw [hpart_a] at h3; dsimp only [part] at h3; cases Option.some.inj h3
            have hadj : ¬ G.Adj (.inr ⟨0, a⟩) (.inr ⟨2, b⟩) := by simp [G]
            simp [diff, adjMatrix_apply, hadj', hadj]
          rw [hs0, hs1, hs2, add_zero, add_zero, ite_eq_right_iff.mpr fun h ↦ absurd h ha]
      simp_rw [hterm, ← Finset.sum_filter]
      have hcard : (Finset.univ.filter fun a : Fin (ns 0) ↦ a.val < δ - k - 1).card =
          δ - k - 1 := by
        let emb : Fin (δ - k - 1) ↪ Fin (ns 0) :=
          ⟨fun z ↦ ⟨z.val, by omega⟩, fun z₁ z₂ h ↦ Fin.ext (Fin.mk.inj h)⟩
        have hfil : (Finset.univ.filter fun a : Fin (ns 0) ↦ a.val < δ - k - 1) =
            Finset.univ.image emb := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, emb]
          exact ⟨fun ha ↦ ⟨⟨a.val, ha⟩, Fin.ext rfl⟩, fun ⟨z, hz⟩ ↦ hz ▸ z.isLt⟩
        rw [hfil, Finset.card_image_of_injective _ emb.injective, Finset.card_univ,
          Fintype.card_fin]
      rw [Finset.sum_const, hcard, nsmul_eq_mul]
    have hrow1 : ∑ a : Fin (ns 1), ∑ v : V, diff (.inr ⟨1, a⟩) v =
        ((δ - k - 1 : ℕ) : ℝ) * (3 * (x₂ * x₃)) := by
      have hterm : ∀ a : Fin (ns 1), ∑ v : V, diff (.inr ⟨1, a⟩) v =
          ((δ - k - 1 : ℕ) : ℝ) * (x₂ * x₃) := by
        intro a
        rw [Fintype.sum_sum_type]
        have hl : ∑ u : Fin (k + 1), diff (.inr ⟨1, a⟩) (.inl u) = 0 :=
          Finset.sum_eq_zero fun u _ ↦ hdiff_v_inl _ u
        rw [hl, zero_add, Fintype.sum_sigma, Fin.sum_univ_three]
        have hs0 : ∑ b : Fin (ns 0), diff (.inr ⟨1, a⟩) (.inr ⟨0, b⟩) =
            ((δ - k - 1 : ℕ) : ℝ) * (x₂ * x₃) := by
          have hb : ∀ b : Fin (ns 0), diff (.inr ⟨1, a⟩) (.inr ⟨0, b⟩) =
              if b.val < δ - k - 1 then x₂ * x₃ else 0 := by
            intro b
            by_cases hb_lt : b.val < δ - k - 1
            · have hpart_b : part (.inr ⟨0, b⟩) = none := by
                change (if b.val < δ - k - 1 then none else some 0) = none
                exact ite_eq_left_iff.mpr fun h ↦ absurd hb_lt h
              have hadj' : G'.Adj (.inr ⟨1, a⟩) (.inr ⟨0, b⟩) :=
                ⟨(by intro h; cases h), Or.inr (Or.inl hpart_b)⟩
              have hadj : ¬ G.Adj (.inr ⟨1, a⟩) (.inr ⟨0, b⟩) := by simp [G]
              simp only [diff, adjMatrix_apply,
                ite_eq_left_iff.mpr (fun h ↦ absurd hadj' h),
                ite_eq_right_iff.mpr (fun h ↦ absurd h hadj), hw_1, hw_0,
                ite_eq_left_iff.mpr fun h ↦ absurd hb_lt h]
              ring
            · have hpart_b : part (.inr ⟨0, b⟩) = some 0 := by
                change (if b.val < δ - k - 1 then none else some 0) = some 0
                exact ite_eq_right_iff.mpr fun h ↦ absurd h hb_lt
              have hadj' : ¬ G'.Adj (.inr ⟨1, a⟩) (.inr ⟨0, b⟩) := by
                intro h
                rcases h.2 with h1 | h2 | h3
                · dsimp only [part] at h1; cases h1
                · rw [hpart_b] at h2; cases h2
                · rw [hpart_b] at h3; dsimp only [part] at h3; cases Option.some.inj h3
              have hadj : ¬ G.Adj (.inr ⟨1, a⟩) (.inr ⟨0, b⟩) := by simp [G]
              simp [diff, adjMatrix_apply, hadj', hadj, hb_lt]
          simp_rw [hb, ← Finset.sum_filter]
          have hcard : (Finset.univ.filter fun b : Fin (ns 0) ↦ b.val < δ - k - 1).card =
              δ - k - 1 := by
            let emb : Fin (δ - k - 1) ↪ Fin (ns 0) :=
              ⟨fun z ↦ ⟨z.val, by omega⟩, fun z₁ z₂ h ↦ Fin.ext (Fin.mk.inj h)⟩
            have hfil : (Finset.univ.filter fun b : Fin (ns 0) ↦ b.val < δ - k - 1) =
                Finset.univ.image emb := by
              ext b
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, emb]
              exact ⟨fun hb ↦ ⟨⟨b.val, hb⟩, Fin.ext rfl⟩, fun ⟨z, hz⟩ ↦ hz ▸ z.isLt⟩
            rw [hfil, Finset.card_image_of_injective _ emb.injective, Finset.card_univ,
              Fintype.card_fin]
          rw [Finset.sum_const, hcard, nsmul_eq_mul]
        have hs1 : ∑ b : Fin (ns 1), diff (.inr ⟨1, a⟩) (.inr ⟨1, b⟩) = 0 := by
          refine Finset.sum_eq_zero fun b _ ↦ ?_
          simp only [diff, adjMatrix_apply]
          by_cases hab : a = b
          · subst hab; simp
          · have hadj' : G'.Adj (.inr ⟨1, a⟩) (.inr ⟨1, b⟩) :=
              ⟨fun h ↦ hab (Fin.ext (Fin.mk.inj
                (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2))), Or.inr (Or.inr rfl)⟩
            have hadj : G.Adj (.inr ⟨1, a⟩) (.inr ⟨1, b⟩) := by simp [G, hab]
            simp [hadj', hadj]
        have hs2 : ∑ b : Fin (ns 2), diff (.inr ⟨1, a⟩) (.inr ⟨2, b⟩) = 0 := by
          refine Finset.sum_eq_zero fun b _ ↦ ?_
          have hadj' : ¬ G'.Adj (.inr ⟨1, a⟩) (.inr ⟨2, b⟩) := by
            intro h
            rcases h.2 with h1 | h2 | h3
            · dsimp only [part] at h1; cases h1
            · dsimp only [part] at h2; cases h2
            · dsimp only [part] at h3; cases Option.some.inj h3
          have hadj : ¬ G.Adj (.inr ⟨1, a⟩) (.inr ⟨2, b⟩) := by simp [G]
          simp [diff, adjMatrix_apply, hadj', hadj]
        rw [hs0, hs1, hs2, add_zero, add_zero]
      simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hns1, nsmul_eq_mul]
      norm_num
      ring
    have hrow2 : ∑ a : Fin (ns 2), ∑ v : V, diff (.inr ⟨2, a⟩) v =
        ((δ - k : ℕ) : ℝ) * (((δ - k - 1 : ℕ) : ℝ) * (x₂ * x₄) -
          ((δ - k - 1 : ℕ) : ℝ) * (x₄ * x₄)) := by
      have hterm : ∀ a : Fin (ns 2), ∑ v : V, diff (.inr ⟨2, a⟩) v =
          ((δ - k - 1 : ℕ) : ℝ) * (x₂ * x₄) - ((δ - k - 1 : ℕ) : ℝ) * (x₄ * x₄) := by
        intro a
        rw [Fintype.sum_sum_type]
        have hl : ∑ u : Fin (k + 1), diff (.inr ⟨2, a⟩) (.inl u) = 0 :=
          Finset.sum_eq_zero fun u _ ↦ hdiff_v_inl _ u
        rw [hl, zero_add, Fintype.sum_sigma, Fin.sum_univ_three]
        have hs0 : ∑ b : Fin (ns 0), diff (.inr ⟨2, a⟩) (.inr ⟨0, b⟩) =
            ((δ - k - 1 : ℕ) : ℝ) * (x₂ * x₄) := by
          have hb : ∀ b : Fin (ns 0), diff (.inr ⟨2, a⟩) (.inr ⟨0, b⟩) =
              if b.val < δ - k - 1 then x₂ * x₄ else 0 := by
            intro b
            by_cases hb_lt : b.val < δ - k - 1
            · have hpart_b : part (.inr ⟨0, b⟩) = none := by
                change (if b.val < δ - k - 1 then none else some 0) = none
                exact ite_eq_left_iff.mpr fun h ↦ absurd hb_lt h
              have hadj' : G'.Adj (.inr ⟨2, a⟩) (.inr ⟨0, b⟩) :=
                ⟨(by intro h; cases h), Or.inr (Or.inl hpart_b)⟩
              have hadj : ¬ G.Adj (.inr ⟨2, a⟩) (.inr ⟨0, b⟩) := by simp [G]
              simp only [diff, adjMatrix_apply,
                ite_eq_left_iff.mpr (fun h ↦ absurd hadj' h),
                ite_eq_right_iff.mpr (fun h ↦ absurd h hadj), hw_2, hw_0,
                ite_eq_left_iff.mpr fun h ↦ absurd hb_lt h]
              ring
            · have hpart_b : part (.inr ⟨0, b⟩) = some 0 := by
                change (if b.val < δ - k - 1 then none else some 0) = some 0
                exact ite_eq_right_iff.mpr fun h ↦ absurd h hb_lt
              have hadj' : ¬ G'.Adj (.inr ⟨2, a⟩) (.inr ⟨0, b⟩) := by
                intro h
                rcases h.2 with h1 | h2 | h3
                · dsimp only [part] at h1; cases h1
                · rw [hpart_b] at h2; cases h2
                · rw [hpart_b] at h3; dsimp only [part] at h3; cases Option.some.inj h3
              have hadj : ¬ G.Adj (.inr ⟨2, a⟩) (.inr ⟨0, b⟩) := by simp [G]
              simp [diff, adjMatrix_apply, hadj', hadj, hb_lt]
          simp_rw [hb, ← Finset.sum_filter]
          have hcard : (Finset.univ.filter fun b : Fin (ns 0) ↦ b.val < δ - k - 1).card =
              δ - k - 1 := by
            let emb : Fin (δ - k - 1) ↪ Fin (ns 0) :=
              ⟨fun z ↦ ⟨z.val, by omega⟩, fun z₁ z₂ h ↦ Fin.ext (Fin.mk.inj h)⟩
            have hfil : (Finset.univ.filter fun b : Fin (ns 0) ↦ b.val < δ - k - 1) =
                Finset.univ.image emb := by
              ext b
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, emb]
              exact ⟨fun hb ↦ ⟨⟨b.val, hb⟩, Fin.ext rfl⟩, fun ⟨z, hz⟩ ↦ hz ▸ z.isLt⟩
            rw [hfil, Finset.card_image_of_injective _ emb.injective, Finset.card_univ,
              Fintype.card_fin]
          rw [Finset.sum_const, hcard, nsmul_eq_mul]
        have hs1 : ∑ b : Fin (ns 1), diff (.inr ⟨2, a⟩) (.inr ⟨1, b⟩) = 0 := by
          refine Finset.sum_eq_zero fun b _ ↦ ?_
          have hadj' : ¬ G'.Adj (.inr ⟨2, a⟩) (.inr ⟨1, b⟩) := by
            intro h
            rcases h.2 with h1 | h2 | h3
            · dsimp only [part] at h1; cases h1
            · dsimp only [part] at h2; cases h2
            · dsimp only [part] at h3; cases Option.some.inj h3
          have hadj : ¬ G.Adj (.inr ⟨2, a⟩) (.inr ⟨1, b⟩) := by simp [G]
          simp [diff, adjMatrix_apply, hadj', hadj]
        have hs2 : ∑ b : Fin (ns 2), diff (.inr ⟨2, a⟩) (.inr ⟨2, b⟩) =
            -((δ - k - 1 : ℕ) : ℝ) * (x₄ * x₄) := by
          have hb : ∀ b : Fin (ns 2), diff (.inr ⟨2, a⟩) (.inr ⟨2, b⟩) =
              if a ≠ b then -(x₄ * x₄) else 0 := by
            intro b
            by_cases hab : a = b
            · subst hab; simp [diff]
            · have hadj' : ¬ G'.Adj (.inr ⟨2, a⟩) (.inr ⟨2, b⟩) := by
                intro h
                rcases h.2 with h1 | h2 | h3
                · dsimp only [part] at h1; cases h1
                · dsimp only [part] at h2; cases h2
                · dsimp only [part] at h3
                  exact hab (Fin.succ_inj.mp (Fin.succ_inj.mp (Option.some.inj h3)))
              have hadj : G.Adj (.inr ⟨2, a⟩) (.inr ⟨2, b⟩) := by simp [G, hab]
              simp only [diff, adjMatrix_apply,
                ite_eq_right_iff.mpr (fun h ↦ absurd h hadj'),
                ite_eq_left_iff.mpr (fun h ↦ absurd hadj h), hw_2, hab, ne_eq,
                not_false_eq_true, ↓reduceIte]
              ring
          simp_rw [hb, ← Finset.sum_filter]
          have hcard : (Finset.univ.filter fun b : Fin (ns 2) ↦ a ≠ b).card = δ - k - 1 := by
            have hfil : (Finset.univ.filter fun b : Fin (ns 2) ↦ a ≠ b) = Finset.univ.erase a := by
              ext b; simp [ne_comm]
            rw [hfil, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
              Fintype.card_fin, hns2]
          rw [Finset.sum_const, hcard, nsmul_eq_mul]
          ring
        rw [hs0, hs1, hs2]
        ring
      simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hns2, nsmul_eq_mul]
    rw [hrow0, hrow1, hrow2]
    ring
  have hpos_diff : 0 < ((δ - k - 1 : ℕ) : ℝ) *
      (((δ - k : ℕ) : ℝ) * x₄ * (2 * x₂ - x₄) + 6 * x₂ * x₃) := by
    have h1 : (0 : ℝ) < ((δ - k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < δ - k - 1)
    have h2 : (0 : ℝ) < ((δ - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < δ - k)
    nlinarith [mul_pos (mul_pos h2 hx₄_pos) (by linarith : 0 < 2 * x₂ - x₄),
      mul_pos hx₂_pos hx₃_pos]
  linarith

end Lemma25

end Papers.arxiv_2605_27173

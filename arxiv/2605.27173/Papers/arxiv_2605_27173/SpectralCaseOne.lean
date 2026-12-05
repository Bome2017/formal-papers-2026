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

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Case 1 (`s ≥ δ + 1`) Spectral Radius Bound for Theorem 1.4

This module formalizes the Case 1 (`s ≥ δ + 1`) spectral radius bound in Section 4 of Zhong and
Lu (`arXiv:2605.27173`):

- `adjSpectralRadius_joinCliqueWithTriangle_lt_extremalCriticalGraph_of_gt` (**Case 1**,
  `s ≥ δ + 1`): when $n \ge \max\{2s - k + 6,\, 8\delta - 5k + 20\}$ and $s \ge \delta + 1$,
  $$\rho(K_s \vee (K_{n - 2s + k - 3} \cup K_3 \cup (s - k) K_1))
    < \rho(K_\delta \vee (K_{n - 2\delta + k - 3} \cup K_3 \cup (\delta - k) K_1)).$$

## Main declarations

- `adjSpectralRadius_joinCliqueWithTriangle_lt_extremalCriticalGraph_of_gt`

## Source correspondence

Corresponds to `fractional.tex` (`arXiv:2605.27173`):
- Section 4 (`\label{th:1.4.}`, Case 1):
  `adjSpectralRadius_joinCliqueWithTriangle_lt_extremalCriticalGraph_of_gt`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_27173

open SimpleGraph Matrix

/-! ### Case 1 (`s ≥ δ + 1`) Modified Graph and Spectral Radius Bound -/

section SpectralCase1

private lemma nat_cast_sub_real {a b : ℕ} (h : b ≤ a) :
    ((a - b : ℕ) : ℝ) = (a : ℝ) - (b : ℝ) :=
  Nat.cast_sub h

private lemma card_filter_ge_fin {n d : ℕ} (hd : d ≤ n) :
    (Finset.univ.filter fun u : Fin n ↦ d ≤ u.val).card = n - d := by
  let emb : Fin (n - d) ↪ Fin n :=
    ⟨fun r ↦ ⟨r.val + d, Nat.add_lt_of_lt_sub r.isLt⟩,
     fun _ _ h ↦ Fin.ext (Nat.add_right_cancel (Fin.mk.inj h))⟩
  have hfil : (Finset.univ.filter fun u : Fin n ↦ d ≤ u.val) = Finset.univ.image emb := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, emb]
    refine ⟨fun hu ↦ ⟨⟨u.val - d, by omega⟩, Fin.ext (Nat.sub_add_cancel hu)⟩, fun ⟨r, hr⟩ ↦ ?_⟩
    rw [← hr]
    exact Nat.le_add_left _ _
  rw [hfil, Finset.card_image_of_injective _ emb.injective, Finset.card_univ, Fintype.card_fin]

private lemma card_filter_lt_fin {n d : ℕ} (hd : d ≤ n) :
    (Finset.univ.filter fun j : Fin n ↦ j.val < d).card = d := by
  let emb : Fin d ↪ Fin n :=
    ⟨fun r ↦ ⟨r.val, lt_of_lt_of_le r.isLt hd⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
  have hfil : (Finset.univ.filter fun j : Fin n ↦ j.val < d) = Finset.univ.image emb := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, emb]
    exact ⟨fun hj ↦ ⟨⟨j.val, hj⟩, Fin.ext rfl⟩, fun ⟨r, hr⟩ ↦ hr ▸ r.isLt⟩
  rw [hfil, Finset.card_image_of_injective _ emb.injective, Finset.card_univ, Fintype.card_fin]

private abbrev case1Profile (n k s : ℕ) : Fin (s - k + 2) → ℕ :=
  triangleProfile (n + k - 2 * s - 3) (s - k) 1

/-- Vertex type of the `s ≥ δ + 1` clique-join graph in Case 1. -/
private abbrev case1Vertex (n k s : ℕ) :=
  Fin s ⊕ Σ i : Fin (s - k + 2), Fin (case1Profile n k s i)

/-- Partition of `case1Vertex n k s` into the `δ`-clique (`none`) and `δ - k + 2`
clique parts (`some i`). -/
private def case1Part (δ k s : ℕ) {n : ℕ} : case1Vertex n k s → Option (Fin (δ - k + 2))
  | .inl u => if u.val < δ then none else some 0
  | .inr ⟨⟨0, _⟩, _⟩ => some 0
  | .inr ⟨⟨1, _⟩, _⟩ => some 1
  | .inr ⟨⟨j + 2, _⟩, _⟩ =>
      if h : j < δ - k then some (⟨j, h⟩ : Fin (δ - k)).succ.succ else some 0

private lemma case1Part_inl {δ k s n : ℕ} (u : Fin s) :
    case1Part δ k s (n := n) (.inl u) = if u.val < δ then none else some 0 := rfl

private lemma case1Part_zero {δ k s n : ℕ} (x : Fin (case1Profile n k s 0)) :
    case1Part δ k s (n := n) (.inr ⟨0, x⟩) = some 0 := rfl

private lemma case1Part_one {δ k s n : ℕ} (x : Fin (case1Profile n k s 1)) :
    case1Part δ k s (n := n) (.inr ⟨1, x⟩) = some 1 := rfl

private lemma case1Part_succ_succ {δ k s n : ℕ} (j : Fin (s - k))
    (x : Fin (case1Profile n k s j.succ.succ)) :
    case1Part δ k s (n := n) (.inr ⟨j.succ.succ, x⟩) =
      if h : j.val < δ - k then some (⟨j.val, h⟩ : Fin (δ - k)).succ.succ else some 0 := rfl

/-- Modified clique-join graph on `case1Vertex n k s` isomorphic to
`extremalCriticalGraph n δ k`. -/
private def case1Graph (n δ k s : ℕ) : SimpleGraph (case1Vertex n k s) where
  Adj a b := a ≠ b ∧ (case1Part δ k s a = none ∨ case1Part δ k s b = none ∨
    case1Part δ k s a = case1Part δ k s b)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidable adjacency for `case1Graph n δ k s`. -/
private instance instDecidableRelCase1Graph (n δ k s : ℕ) :
    DecidableRel (case1Graph n δ k s).Adj := fun a b ↦
  inferInstanceAs (Decidable (a ≠ b ∧ (case1Part δ k s a = none ∨ case1Part δ k s b = none ∨
    case1Part δ k s a = case1Part δ k s b)))

/-- Cardinality of the `none` fiber of `case1Part δ k s` equals `δ`. -/
private lemma case1_card_none {n δ k s : ℕ} (hs : δ + 1 ≤ s) :
    Fintype.card {v : case1Vertex n k s // case1Part δ k s v = none} = δ := by
  rw [Fintype.card_subtype]
  let emb : Fin δ ↪ case1Vertex n k s :=
    ⟨fun z ↦ .inl ⟨z.val, by omega⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj (Sum.inl.inj h))⟩
  have hfil : (Finset.univ.filter fun v : case1Vertex n k s ↦ case1Part δ k s v = none) =
      Finset.univ.image emb := by
    ext (u | ⟨i', x⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, emb,
        case1Part_inl]
      split_ifs with hu
      · exact ⟨fun _ ↦ ⟨⟨u.val, hu⟩, rfl⟩, fun _ ↦ rfl⟩
      · constructor
        · intro h; cases h
        · rintro ⟨z, hz⟩
          have huval := Fin.mk.inj (Sum.inl.inj hz)
          omega
    · induction i' using Fin.cases with
      | zero =>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, emb,
          case1Part_zero, reduceCtorEq, false_iff, not_exists]
        rintro z hz; cases hz
      | succ i'' =>
        induction i'' using Fin.cases with
        | zero =>
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, emb,
            Fin.succ_zero_eq_one]
          constructor
          · intro h; cases h
          · rintro ⟨z, hz⟩; cases hz
        | succ j =>
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, emb,
            case1Part_succ_succ]
          split_ifs
          · constructor
            · intro h; cases h
            · rintro ⟨z, hz⟩; cases hz
          · constructor
            · intro h; cases h
            · rintro ⟨z, hz⟩; cases hz
  rw [hfil, Finset.card_image_of_injective _ emb.injective, Finset.card_univ, Fintype.card_fin]

/-- Cardinality of the `some i` fiber of `case1Part δ k s` equals
`triangleProfile (n + k - 2 * δ - 3) (δ - k) 1 i`. -/
private lemma case1_card_some {n δ k s : ℕ} (_hk : 1 ≤ k) (hδ : k + 1 ≤ δ) (hs : δ + 1 ≤ s)
    (hn_s : 2 * s + 6 ≤ n + k) (i : Fin (δ - k + 2)) :
    Fintype.card {v : case1Vertex n k s // case1Part δ k s v = some i} =
      triangleProfile (n + k - 2 * δ - 3) (δ - k) 1 i := by
  rw [Fintype.card_subtype]
  induction i using Fin.cases with
  | zero =>
    rw [triangleProfile_zero]
    let emb : Fin (s - δ) ⊕ Fin (n + k - 2 * s - 3) ⊕ Fin (s - δ) ↪ case1Vertex n k s :=
      ⟨fun z ↦ match z with
        | .inl r => .inl ⟨r.val + δ, by omega⟩
        | .inr (.inl x) => .inr ⟨0, x⟩
        | .inr (.inr r) =>
            .inr ⟨⟨r.val + (δ - k) + 2, by omega⟩, ⟨0, Nat.zero_lt_one⟩⟩,
       fun z₁ z₂ h ↦ by
        rcases z₁ with r₁ | x₁ | r₁ <;> rcases z₂ with r₂ | x₂ | r₂
        · exact congrArg Sum.inl (Fin.ext (by have := Fin.mk.inj (Sum.inl.inj h); omega))
        · cases h
        · cases h
        · cases h
        · exact congrArg (Sum.inr ∘ Sum.inl)
            (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)
        · have h0 := congrArg Fin.val (Sigma.mk.inj (Sum.inr.inj h)).1; simp at h0
        · cases h
        · have h0 := congrArg Fin.val (Sigma.mk.inj (Sum.inr.inj h)).1; simp at h0
        · have h0 := congrArg Fin.val (Sigma.mk.inj (Sum.inr.inj h)).1; simp at h0
          exact congrArg (Sum.inr ∘ Sum.inr) (Fin.ext (by omega))⟩
    have hfil : (Finset.univ.filter fun v : case1Vertex n k s ↦ case1Part δ k s v = some 0) =
        Finset.univ.image emb := by
      ext (u | ⟨i', x⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, emb,
          case1Part_inl]
        split_ifs with hu
        · constructor
          · intro h; cases h
          · rintro ⟨r | (y | r), hz⟩
            · have huval := Fin.mk.inj (Sum.inl.inj hz); omega
            · cases hz
            · cases hz
        · refine ⟨fun _ ↦ ⟨.inl ⟨u.val - δ, by omega⟩, ?_⟩, fun _ ↦ rfl⟩
          exact congrArg Sum.inl (Fin.ext (by simp; omega))
      · induction i' using Fin.cases with
        | zero =>
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, emb,
            case1Part_zero]
          exact ⟨fun _ ↦ ⟨.inr (.inl x), rfl⟩, fun _ ↦ trivial⟩
        | succ i'' =>
          induction i'' using Fin.cases with
          | zero =>
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, emb,
              Fin.succ_zero_eq_one]
            refine ⟨fun h ↦ (by cases h), ?_⟩
            rintro ⟨r | (y | r), hz⟩
            · cases hz
            · have h0 := congrArg Fin.val (Sigma.mk.inj (Sum.inr.inj hz)).1; simp at h0
            · have h0 := congrArg Fin.val (Sigma.mk.inj (Sum.inr.inj hz)).1; simp at h0
          | succ j =>
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, emb,
              case1Part_succ_succ]
            split_ifs with hj_lt
            · simp only [Option.some.injEq]
              refine ⟨fun h ↦ by have hv := congrArg Fin.val h; simp at hv, ?_⟩
              rintro ⟨r | (y | r), hz⟩
              · cases hz
              · have h0 := congrArg Fin.val (Sigma.mk.inj (Sum.inr.inj hz)).1; simp at h0
              · have h0 := congrArg Fin.val (Sigma.mk.inj (Sum.inr.inj hz)).1; simp at h0; omega
            · refine ⟨fun _ ↦ ⟨.inr (.inr ⟨j.val - (δ - k), by omega⟩), ?_⟩, fun _ ↦ rfl⟩
              have hprof : case1Profile n k s j.succ.succ = 1 := rfl
              have hx0 : x = ⟨0, Nat.zero_lt_one⟩ := by
                apply Fin.ext
                have hxlt : x.val < 1 := Nat.lt_of_lt_of_eq x.isLt hprof
                omega
              subst hx0
              exact congrArg Sum.inr (Sigma.ext (Fin.ext (by simp; omega)) (heq_of_eq rfl))
    rw [hfil, Finset.card_image_of_injective _ emb.injective, Finset.card_univ, Fintype.card_sum,
      Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    omega
  | succ i' =>
    induction i' using Fin.cases with
    | zero =>
      rw [Fin.succ_zero_eq_one, triangleProfile_one]
      let emb : Fin 3 ↪ case1Vertex n k s :=
        ⟨fun z ↦ .inr ⟨1, z⟩, fun _ _ h ↦
          eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2⟩
      have hfil : (Finset.univ.filter fun v : case1Vertex n k s ↦ case1Part δ k s v = some 1) =
          Finset.univ.image emb := by
        ext (u | ⟨i'', x⟩)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, emb,
            case1Part_inl]
          split_ifs
          · constructor
            · intro h; cases h
            · rintro ⟨z, hz⟩; cases hz
          · simp only [Option.some.injEq]
            refine ⟨fun h ↦ by have hv := congrArg Fin.val h; simp at hv, ?_⟩
            rintro ⟨z, hz⟩; cases hz
        · induction i'' using Fin.cases with
          | zero =>
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, emb,
              case1Part_zero, Option.some.injEq]
            refine ⟨fun h ↦ by have hv := congrArg Fin.val h; simp at hv, ?_⟩
            rintro ⟨z, hz⟩
            have h0 := congrArg Fin.val (Sigma.mk.inj (Sum.inr.inj hz)).1; simp at h0
          | succ i''' =>
            induction i''' using Fin.cases with
            | zero =>
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, emb,
                Fin.succ_zero_eq_one]
              exact ⟨fun _ ↦ ⟨⟨x.val, x.isLt⟩,
                congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext rfl)))⟩,
                fun _ ↦ rfl⟩
            | succ j =>
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, emb,
                case1Part_succ_succ]
              split_ifs with hj_lt
              · simp only [Option.some.injEq]
                refine ⟨fun h ↦ by have hv := congrArg Fin.val h; simp at hv, ?_⟩
                rintro ⟨z, hz⟩
                have h0 := congrArg Fin.val (Sigma.mk.inj (Sum.inr.inj hz)).1; simp at h0
              · simp only [Option.some.injEq]
                refine ⟨fun h ↦ by have hv := congrArg Fin.val h; simp at hv, ?_⟩
                rintro ⟨z, hz⟩
                have h0 := congrArg Fin.val (Sigma.mk.inj (Sum.inr.inj hz)).1; simp at h0
      rw [hfil, Finset.card_image_of_injective _ emb.injective, Finset.card_univ, Fintype.card_fin]
    | succ m =>
      rw [triangleProfile_succ_succ]
      have hfil : (Finset.univ.filter fun v : case1Vertex n k s ↦
          case1Part δ k s v = some m.succ.succ) =
          {.inr ⟨⟨m.val + 2, by omega⟩, ⟨0, Nat.zero_lt_one⟩⟩} := by
        ext (u | ⟨i'', x⟩)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            case1Part_inl]
          split_ifs
          · simp
          · simp only [Option.some.injEq]
            refine ⟨fun h ↦ by have hv := congrArg Fin.val h; simp at hv, fun h ↦ by cases h⟩
        · induction i'' using Fin.cases with
          | zero =>
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              case1Part_zero, Option.some.injEq]
            refine ⟨fun h ↦ by have hv := congrArg Fin.val h; simp at hv, fun h ↦ by cases h⟩
          | succ i''' =>
            induction i''' using Fin.cases with
            | zero =>
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                Fin.succ_zero_eq_one]
              refine ⟨fun h ↦ (by cases h), fun h ↦ ?_⟩
              have hv := congrArg Fin.val (Sigma.mk.inj (Sum.inr.inj h)).1
              rw [← Fin.succ_zero_eq_one, Fin.val_succ, Fin.val_zero] at hv
              have hv' : 1 = m.val + 2 := hv
              omega
            | succ j =>
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                case1Part_succ_succ]
              split_ifs with hj_lt
              · simp only [Option.some.injEq, Fin.succ_inj]
                constructor
                · intro hjm
                  have hjm' : j.val = m.val := congrArg Fin.val hjm
                  have hj_eq : j.succ.succ = ⟨m.val + 2, by omega⟩ := Fin.ext (by simp [hjm'])
                  have hprof : case1Profile n k s j.succ.succ = 1 := rfl
                  have hx0 : x.val = 0 := by
                    have hxlt : x.val < 1 := Nat.lt_of_lt_of_eq x.isLt hprof
                    omega
                  exact congrArg Sum.inr (Sigma.ext hj_eq (heq_of_eq (Fin.ext (by simp [hx0]))))
                · intro h
                  have hv := congrArg Fin.val (Sigma.mk.inj (Sum.inr.inj h)).1
                  simp only [Fin.val_succ] at hv
                  exact Fin.ext (by dsimp; omega)
              · simp only [Option.some.injEq]
                refine ⟨fun h ↦ by have hv := congrArg Fin.val h; simp at hv, fun h ↦ ?_⟩
                have hv := congrArg Fin.val (Sigma.mk.inj (Sum.inr.inj h)).1
                simp only [Fin.val_succ] at hv
                omega
      rw [hfil, Finset.card_singleton]

/-- Degree formula for vertices of `case1Graph n δ k s` according to their `case1Part` fiber. -/
private lemma case1_deg_eq {n δ k s : ℕ} (hk : 1 ≤ k) (hδ : k + 1 ≤ δ) (hs : δ + 1 ≤ s)
    (hn_s : 2 * s + 6 ≤ n + k) (v : case1Vertex n k s) :
    (case1Graph n δ k s).degree v = match case1Part δ k s v with
      | none => n - 1
      | some ⟨0, _⟩ => n + k - δ - 4
      | some ⟨1, _⟩ => δ + 2
      | some ⟨_ + 2, _⟩ => δ := by
  have hn_lb : 2 * δ + 4 ≤ n + k := by omega
  have hV : Fintype.card (case1Vertex n k s) = n := by
    rw [Fintype.card_sum, Fintype.card_fin, card_cliqueUnion_verts, sum_triangleProfile]
    omega
  cases hpv : case1Part δ k s v with
  | none =>
    have hnbr_eq : (case1Graph n δ k s).neighborFinset v = Finset.univ.erase v := by
      ext w
      simp only [mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
      change (v ≠ w ∧ (case1Part δ k s v = none ∨ case1Part δ k s w = none ∨
        case1Part δ k s v = case1Part δ k s w)) ↔ w ≠ v
      rw [hpv]
      exact ⟨fun h ↦ h.1.symm, fun h ↦ ⟨h.symm, Or.inl rfl⟩⟩
    rw [← card_neighborFinset_eq_degree, hnbr_eq,
      Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hV]
  | some i =>
    have hnbr_eq : (case1Graph n δ k s).neighborFinset v =
        (Finset.univ.filter fun w : case1Vertex n k s ↦
          case1Part δ k s w = none ∨ case1Part δ k s w = some i).erase v := by
      ext w
      simp only [mem_neighborFinset, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
        true_and]
      change (v ≠ w ∧ (case1Part δ k s v = none ∨ case1Part δ k s w = none ∨
        case1Part δ k s v = case1Part δ k s w)) ↔ _
      rw [hpv]
      constructor
      · rintro ⟨hne, h1 | h2 | h3⟩
        · cases h1
        · exact ⟨hne.symm, Or.inl h2⟩
        · exact ⟨hne.symm, Or.inr h3.symm⟩
      · rintro ⟨hne, h1 | h2⟩
        · exact ⟨hne.symm, Or.inr (Or.inl h1)⟩
        · exact ⟨hne.symm, Or.inr (Or.inr h2.symm)⟩
    rw [← card_neighborFinset_eq_degree, hnbr_eq,
      Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ v, Or.inr hpv⟩)]
    have hdisj : Disjoint (Finset.univ.filter fun w : case1Vertex n k s ↦ case1Part δ k s w = none)
        (Finset.univ.filter fun w : case1Vertex n k s ↦ case1Part δ k s w = some i) := by
      rw [Finset.disjoint_left]
      intro w h1 h2
      simp only [Finset.mem_filter] at h1 h2
      rw [h1.2] at h2
      cases h2.2
    have hunion : (Finset.univ.filter fun w : case1Vertex n k s ↦
        case1Part δ k s w = none ∨ case1Part δ k s w = some i) =
        (Finset.univ.filter fun w : case1Vertex n k s ↦ case1Part δ k s w = none) ∪
          (Finset.univ.filter fun w : case1Vertex n k s ↦ case1Part δ k s w = some i) := by
      ext w; simp [Finset.mem_union]
    rw [hunion, Finset.card_union_of_disjoint hdisj, ← Fintype.card_subtype,
      ← Fintype.card_subtype, case1_card_none hs, case1_card_some hk hδ hs hn_s]
    rcases i with ⟨_ | _ | m, hm⟩
    · rw [show (⟨0, hm⟩ : Fin (δ - k + 2)) = 0 from rfl, triangleProfile_zero]
      change δ + (n + k - 2 * δ - 3) - 1 = n + k - δ - 4
      omega
    · rw [show (⟨1, hm⟩ : Fin (δ - k + 2)) = 1 from rfl, triangleProfile_one]
      change δ + 3 - 1 = δ + 2
      omega
    · rw [show (⟨m + 2, hm⟩ : Fin (δ - k + 2)) = (⟨m, by omega⟩ : Fin (δ - k)).succ.succ
        from rfl, triangleProfile_succ_succ]
      change δ + 1 - 1 = δ
      omega


private lemma case1_sum_diff {n δ k s : ℕ} (hδ : k + 1 ≤ δ) (hs : δ + 1 ≤ s)
    (x y : case1Vertex n k s → ℝ) (x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ : ℝ)
    (hx_inl : ∀ u : Fin s, x (.inl u) = x₁)
    (hx_0 : ∀ a : Fin (case1Profile n k s 0), x (.inr ⟨0, a⟩) = x₃)
    (hx_1 : ∀ a : Fin (case1Profile n k s 1), x (.inr ⟨1, a⟩) = x₄)
    (hx_tail : ∀ (j : Fin (s - k)) (a : Fin (case1Profile n k s j.succ.succ)),
      x (.inr ⟨j.succ.succ, a⟩) = x₂)
    (hy_val : ∀ v : case1Vertex n k s, y v = match case1Part δ k s v with
      | none => y₁
      | some ⟨0, _⟩ => y₃
      | some ⟨1, _⟩ => y₄
      | some ⟨_ + 2, _⟩ => y₂) :
    ∑ u : case1Vertex n k s, ∑ v : case1Vertex n k s,
      y u * ((case1Graph n δ k s).adjMatrix ℝ u v -
        (joinCliqueUnion s (case1Profile n k s)).adjMatrix ℝ u v) * x v =
      ((s - δ : ℕ) : ℝ) *
        (((n + k - 2 * s - 3 : ℕ) : ℝ) * (x₂ * y₃ + x₃ * y₃) +
          ((s - δ - 1 : ℕ) : ℝ) * (x₂ * y₃) -
          ((δ - k : ℕ) : ℝ) * (x₁ * y₂ + x₂ * y₃) -
          3 * (x₁ * y₄ + x₄ * y₃)) := by
  let G := joinCliqueUnion s (case1Profile n k s)
  let G' := case1Graph n δ k s
  let diff : case1Vertex n k s → case1Vertex n k s → ℝ :=
    fun u v ↦ y u * (G'.adjMatrix ℝ u v - G.adjMatrix ℝ u v) * x v
  have hns_0 : case1Profile n k s 0 = n + k - 2 * s - 3 := rfl
  have hns_1 : case1Profile n k s 1 = 3 := rfl
  have hns_tail : ∀ j : Fin (s - k), case1Profile n k s j.succ.succ = 1 := fun _ ↦ rfl
  have hdiff_inl_lt : ∀ (u : Fin s) (hu : u.val < δ) (v : case1Vertex n k s),
      diff (.inl u) v = 0 := by
    intro u hu v
    simp only [diff, adjMatrix_apply]
    by_cases huv : (Sum.inl u : case1Vertex n k s) = v
    · subst huv; simp
    · have hpart_u : case1Part δ k s (n := n) (.inl u) = none := by
        change (if u.val < δ then none else some 0) = none
        exact ite_eq_left_iff.mpr fun h ↦ absurd hu h
      have hadj' : G'.Adj (.inl u) v := ⟨huv, Or.inl hpart_u⟩
      have hadj : G.Adj (.inl u) v := by
        rcases v with u' | p
        · exact joinCliqueUnion_adj_inl.mpr fun h ↦ huv (congrArg Sum.inl h)
        · exact joinCliqueUnion_adj_inl_inr u p
      simp [hadj', hadj]
  have hdiff_inl_ge : ∀ (u : Fin s) (hu : δ ≤ u.val),
      ∑ v : case1Vertex n k s, diff (.inl u) v =
        -((δ - k : ℕ) : ℝ) * (y₃ * x₂) - 3 * (y₃ * x₄) := by
    intro u hu
    have hpart_u : case1Part δ k s (n := n) (.inl u) = some 0 := by
      change (if u.val < δ then none else some 0) = some 0
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hu)
    have hyu : y (.inl u) = y₃ := by rw [hy_val, hpart_u]; rfl
    rw [Fintype.sum_sum_type]
    have hl : ∑ b : Fin s, diff (.inl u) (.inl b) = 0 := by
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      simp only [diff, adjMatrix_apply]
      by_cases hub : u = b
      · subst hub; simp
      · have hadj' : G'.Adj (.inl u) (.inl b) := by
          refine ⟨fun h ↦ hub (Sum.inl.inj h), ?_⟩
          by_cases hb : b.val < δ
          · right; left
            change (if b.val < δ then none else some 0) = none
            exact ite_eq_left_iff.mpr fun h ↦ absurd hb h
          · right; right
            rw [hpart_u]; symm
            change (if b.val < δ then none else some 0) = some 0
            exact ite_eq_right_iff.mpr fun h ↦ absurd h hb
        have hadj : G.Adj (.inl u) (.inl b) := joinCliqueUnion_adj_inl.mpr hub
        simp [hadj', hadj]
    rw [hl, zero_add, Fintype.sum_sigma, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.succ_zero_eq_one]
    have hs0 : ∑ b : Fin (case1Profile n k s 0), diff (.inl u) (.inr ⟨0, b⟩) = 0 := by
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      have hadj' : G'.Adj (.inl u) (.inr ⟨0, b⟩) :=
        ⟨(by intro h; cases h), Or.inr (Or.inr hpart_u)⟩
      have hadj : G.Adj (.inl u) (.inr ⟨0, b⟩) := joinCliqueUnion_adj_inl_inr u ⟨0, b⟩
      simp [diff, adjMatrix_apply, hadj', hadj]
    have hs1 : ∑ b : Fin (case1Profile n k s 1), diff (.inl u) (.inr ⟨1, b⟩) =
        -3 * (y₃ * x₄) := by
      have hb : ∀ b : Fin (case1Profile n k s 1),
          diff (.inl u) (.inr ⟨1, b⟩) = -(y₃ * x₄) := by
        intro b
        have hadj' : ¬ G'.Adj (.inl u) (.inr ⟨1, b⟩) := by
          intro h
          dsimp only [G', case1Graph] at h
          rcases h.2 with h1 | h2 | h3
          · rw [hpart_u] at h1; cases h1
          · dsimp only [case1Part] at h2; cases h2
          · rw [hpart_u] at h3; dsimp only [case1Part] at h3; cases Option.some.inj h3
        have hadj : G.Adj (.inl u) (.inr ⟨1, b⟩) := joinCliqueUnion_adj_inl_inr u ⟨1, b⟩
        simp only [diff, adjMatrix_apply, hadj', hadj, hyu, hx_1, ↓reduceIte]
        ring
      simp only [hb, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hns_1, nsmul_eq_mul]
      norm_num
    have hst : ∑ j : Fin (s - k), ∑ b : Fin (case1Profile n k s j.succ.succ),
        diff (.inl u) (.inr ⟨j.succ.succ, b⟩) = -((δ - k : ℕ) : ℝ) * (y₃ * x₂) := by
      have hj_term : ∀ j : Fin (s - k), ∑ b : Fin (case1Profile n k s j.succ.succ),
          diff (.inl u) (.inr ⟨j.succ.succ, b⟩) =
          if j.val < δ - k then -(y₃ * x₂) else 0 := by
        intro j
        have h1 : ∀ b : Fin (case1Profile n k s j.succ.succ),
            diff (.inl u) (.inr ⟨j.succ.succ, b⟩) =
            if j.val < δ - k then -(y₃ * x₂) else 0 := by
          intro b
          by_cases hjlt : j.val < δ - k
          · have hadj' : ¬ G'.Adj (.inl u) (.inr ⟨j.succ.succ, b⟩) := by
              intro h
              dsimp only [G', case1Graph] at h
              rcases h.2 with h1 | h2 | h3
              · rw [hpart_u] at h1; cases h1
              · change (if h : j.val < δ - k then some (⟨j.val, h⟩ : Fin (δ - k)).succ.succ
                  else some 0) = none at h2
                rw [dite_eq_left hjlt] at h2
                cases h2
              · rw [hpart_u] at h3
                change some 0 = (if h : j.val < δ - k then
                  some (⟨j.val, h⟩ : Fin (δ - k)).succ.succ else some 0) at h3
                rw [dite_eq_left hjlt] at h3
                exact Fin.succ_ne_zero _ (Option.some.inj h3).symm
            have hadj : G.Adj (.inl u) (.inr ⟨j.succ.succ, b⟩) :=
              joinCliqueUnion_adj_inl_inr u ⟨j.succ.succ, b⟩
            simp only [diff, adjMatrix_apply, hadj', hadj, hyu, hx_tail, hjlt, ↓reduceIte]
            ring
          · have hadj' : G'.Adj (.inl u) (.inr ⟨j.succ.succ, b⟩) := by
              refine ⟨(by intro h; cases h), Or.inr (Or.inr ?_)⟩
              rw [hpart_u]; symm
              change (if h : j.val < δ - k then some (⟨j.val, h⟩ : Fin (δ - k)).succ.succ
                else some 0) = some 0
              exact dite_eq_right (fun h ↦ absurd h hjlt)
            have hadj : G.Adj (.inl u) (.inr ⟨j.succ.succ, b⟩) :=
              joinCliqueUnion_adj_inl_inr u ⟨j.succ.succ, b⟩
            simp [diff, adjMatrix_apply, hadj', hadj, hjlt]
        simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hns_tail, one_nsmul]
      simp_rw [hj_term, ← Finset.sum_filter]
      have hcard : (Finset.univ.filter fun j : Fin (s - k) ↦ j.val < δ - k).card = δ - k :=
        card_filter_lt_fin (by omega)
      rw [Finset.sum_const, hcard, nsmul_eq_mul]
      ring
    rw [hs0, hs1, hst]
    ring
  have hrow_inl : ∑ u : Fin s, ∑ v : case1Vertex n k s, diff (.inl u) v =
      ((s - δ : ℕ) : ℝ) * (-((δ - k : ℕ) : ℝ) * (y₃ * x₂) - 3 * (y₃ * x₄)) := by
    have hu : ∀ u : Fin s, ∑ v : case1Vertex n k s, diff (.inl u) v =
        if δ ≤ u.val then -((δ - k : ℕ) : ℝ) * (y₃ * x₂) - 3 * (y₃ * x₄) else 0 := by
      intro u
      by_cases hδu : δ ≤ u.val
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hδu h]
        exact hdiff_inl_ge u hδu
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hδu]
        exact Finset.sum_eq_zero fun v _ ↦ hdiff_inl_lt u (by omega) v
    simp_rw [hu, ← Finset.sum_filter]
    have hcard : (Finset.univ.filter fun u : Fin s ↦ δ ≤ u.val).card = s - δ :=
      card_filter_ge_fin (by omega)
    rw [Finset.sum_const, hcard, nsmul_eq_mul]
  have hrow_0 : ∑ a : Fin (case1Profile n k s 0), ∑ v : case1Vertex n k s,
      diff (.inr ⟨0, a⟩) v =
      ((n + k - 2 * s - 3 : ℕ) : ℝ) * (((s - δ : ℕ) : ℝ) * (y₃ * x₂)) := by
    have ha : ∀ a : Fin (case1Profile n k s 0), ∑ v : case1Vertex n k s, diff (.inr ⟨0, a⟩) v =
        ((s - δ : ℕ) : ℝ) * (y₃ * x₂) := by
      intro a
      have hya : y (.inr ⟨0, a⟩) = y₃ := hy_val _
      rw [Fintype.sum_sum_type]
      have hl : ∑ u : Fin s, diff (.inr ⟨0, a⟩) (.inl u) = 0 := by
        refine Finset.sum_eq_zero fun u _ ↦ ?_
        have hadj' : G'.Adj (.inr ⟨0, a⟩) (.inl u) := by
          refine ⟨(by intro h; cases h), ?_⟩
          by_cases hu : u.val < δ
          · right; left
            change (if u.val < δ then none else some 0) = none
            exact ite_eq_left_iff.mpr fun h ↦ absurd hu h
          · right; right
            change some 0 = (if u.val < δ then none else some 0)
            symm
            exact ite_eq_right_iff.mpr fun h ↦ absurd h hu
        have hadj : G.Adj (.inr ⟨0, a⟩) (.inl u) := joinCliqueUnion_adj_inr_inl ⟨0, a⟩ u
        simp [diff, adjMatrix_apply, hadj', hadj]
      rw [hl, zero_add, Fintype.sum_sigma, Fin.sum_univ_succ, Fin.sum_univ_succ,
        Fin.succ_zero_eq_one]
      have hs0 : ∑ b : Fin (case1Profile n k s 0), diff (.inr ⟨0, a⟩) (.inr ⟨0, b⟩) = 0 := by
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        simp only [diff, adjMatrix_apply]
        by_cases hab : a = b
        · subst hab; simp
        · have hadj' : G'.Adj (.inr ⟨0, a⟩) (.inr ⟨0, b⟩) :=
            ⟨fun h ↦ hab (Fin.ext (Fin.mk.inj
              (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2))), Or.inr (Or.inr rfl)⟩
          have hadj : G.Adj (.inr ⟨0, a⟩) (.inr ⟨0, b⟩) :=
            joinCliqueUnion_adj_inr.mpr ⟨fun h ↦ hab (eq_of_heq (Sigma.mk.inj_iff.mp h).2), rfl⟩
          simp [hadj', hadj]
      have hs1 : ∑ b : Fin (case1Profile n k s 1), diff (.inr ⟨0, a⟩) (.inr ⟨1, b⟩) = 0 := by
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        have hadj' : ¬ G'.Adj (.inr ⟨0, a⟩) (.inr ⟨1, b⟩) := by
          intro h
          dsimp only [G', case1Graph] at h
          rcases h.2 with h1 | h2 | h3
          · dsimp only [case1Part] at h1; cases h1
          · dsimp only [case1Part] at h2; cases h2
          · dsimp only [case1Part] at h3; cases Option.some.inj h3
        have hadj : ¬ G.Adj (.inr ⟨0, a⟩) (.inr ⟨1, b⟩) := by simp [G]
        simp [diff, adjMatrix_apply, hadj', hadj]
      have hst : ∑ j : Fin (s - k), ∑ b : Fin (case1Profile n k s j.succ.succ),
          diff (.inr ⟨0, a⟩) (.inr ⟨j.succ.succ, b⟩) = ((s - δ : ℕ) : ℝ) * (y₃ * x₂) := by
        have hj_term : ∀ j : Fin (s - k), ∑ b : Fin (case1Profile n k s j.succ.succ),
            diff (.inr ⟨0, a⟩) (.inr ⟨j.succ.succ, b⟩) =
            if δ - k ≤ j.val then y₃ * x₂ else 0 := by
          intro j
          have h1 : ∀ b : Fin (case1Profile n k s j.succ.succ),
              diff (.inr ⟨0, a⟩) (.inr ⟨j.succ.succ, b⟩) =
              if δ - k ≤ j.val then y₃ * x₂ else 0 := by
            intro b
            by_cases hjge : δ - k ≤ j.val
            · have hadj' : G'.Adj (.inr ⟨0, a⟩) (.inr ⟨j.succ.succ, b⟩) := by
                refine ⟨(by intro h; cases h), Or.inr (Or.inr ?_)⟩
                change some 0 = (if h : j.val < δ - k then
                  some (⟨j.val, h⟩ : Fin (δ - k)).succ.succ else some 0)
                symm
                exact dite_eq_right (fun h ↦ absurd h (not_lt.mpr hjge))
              have hadj : ¬ G.Adj (.inr ⟨0, a⟩) (.inr ⟨j.succ.succ, b⟩) := by
                intro h
                have hv := congrArg Fin.val h.2
                simp at hv
              simp only [diff, adjMatrix_apply, hadj', hadj, hya, hx_tail, hjge, ↓reduceIte]
              ring
            · have hjlt : j.val < δ - k := by omega
              have hadj' : ¬ G'.Adj (.inr ⟨0, a⟩) (.inr ⟨j.succ.succ, b⟩) := by
                intro h
                dsimp only [G', case1Graph] at h
                rcases h.2 with h1 | h2 | h3
                · dsimp only [case1Part] at h1; cases h1
                · change (if h : j.val < δ - k then some (⟨j.val, h⟩ : Fin (δ - k)).succ.succ
                    else some 0) = none at h2
                  rw [dite_eq_left hjlt] at h2
                  cases h2
                · change some 0 = (if h : j.val < δ - k then
                    some (⟨j.val, h⟩ : Fin (δ - k)).succ.succ else some 0) at h3
                  rw [dite_eq_left hjlt] at h3
                  exact Fin.succ_ne_zero _ (Option.some.inj h3).symm
              have hadj : ¬ G.Adj (.inr ⟨0, a⟩) (.inr ⟨j.succ.succ, b⟩) := by
                intro h
                have hv := congrArg Fin.val h.2
                simp at hv
              simp [diff, adjMatrix_apply, hadj', hadj, hjge]
          simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hns_tail, one_nsmul]
        simp_rw [hj_term, ← Finset.sum_filter]
        have hcard : (Finset.univ.filter fun j : Fin (s - k) ↦ δ - k ≤ j.val).card = s - δ := by
          rw [card_filter_ge_fin (by omega : δ - k ≤ s - k)]
          omega
        rw [Finset.sum_const, hcard, nsmul_eq_mul]
      rw [hs0, hs1, hst, zero_add, zero_add]
    simp only [ha, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hns_0, nsmul_eq_mul]
  have hrow_1 : ∑ a : Fin (case1Profile n k s 1), ∑ v : case1Vertex n k s,
      diff (.inr ⟨1, a⟩) v =
      3 * (-((s - δ : ℕ) : ℝ) * (y₄ * x₁)) := by
    have ha : ∀ a : Fin (case1Profile n k s 1), ∑ v : case1Vertex n k s, diff (.inr ⟨1, a⟩) v =
        -((s - δ : ℕ) : ℝ) * (y₄ * x₁) := by
      intro a
      have hya : y (.inr ⟨1, a⟩) = y₄ := hy_val _
      rw [Fintype.sum_sum_type]
      have hl : ∑ u : Fin s, diff (.inr ⟨1, a⟩) (.inl u) = -((s - δ : ℕ) : ℝ) * (y₄ * x₁) := by
        have hu : ∀ u : Fin s, diff (.inr ⟨1, a⟩) (.inl u) =
            if δ ≤ u.val then -(y₄ * x₁) else 0 := by
          intro u
          by_cases hδu : δ ≤ u.val
          · have hadj' : ¬ G'.Adj (.inr ⟨1, a⟩) (.inl u) := by
              intro h
              dsimp only [G', case1Graph] at h
              rcases h.2 with h1 | h2 | h3
              · dsimp only [case1Part] at h1; cases h1
              · change (if u.val < δ then none else some 0) = none at h2
                rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hδu)] at h2
                cases h2
              · change some 1 = (if u.val < δ then none else some 0) at h3
                rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hδu)] at h3
                cases Option.some.inj h3
            have hadj : G.Adj (.inr ⟨1, a⟩) (.inl u) := joinCliqueUnion_adj_inr_inl ⟨1, a⟩ u
            simp only [diff, adjMatrix_apply, hadj', hadj, hya, hx_inl, hδu, ↓reduceIte]
            ring
          · have hadj' : G'.Adj (.inr ⟨1, a⟩) (.inl u) := by
              refine ⟨(by intro h; cases h), Or.inr (Or.inl ?_)⟩
              change (if u.val < δ then none else some 0) = none
              exact ite_eq_left_iff.mpr fun h ↦ absurd (by omega : u.val < δ) h
            have hadj : G.Adj (.inr ⟨1, a⟩) (.inl u) := joinCliqueUnion_adj_inr_inl ⟨1, a⟩ u
            simp [diff, adjMatrix_apply, hadj', hadj, hδu]
        simp_rw [hu, ← Finset.sum_filter]
        have hcard : (Finset.univ.filter fun u : Fin s ↦ δ ≤ u.val).card = s - δ :=
          card_filter_ge_fin (by omega)
        rw [Finset.sum_const, hcard, nsmul_eq_mul]
        ring
      rw [hl, Fintype.sum_sigma, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.succ_zero_eq_one]
      have hs0 : ∑ b : Fin (case1Profile n k s 0), diff (.inr ⟨1, a⟩) (.inr ⟨0, b⟩) = 0 := by
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        have hadj' : ¬ G'.Adj (.inr ⟨1, a⟩) (.inr ⟨0, b⟩) := by
          intro h
          dsimp only [G', case1Graph] at h
          rcases h.2 with h1 | h2 | h3
          · dsimp only [case1Part] at h1; cases h1
          · dsimp only [case1Part] at h2; cases h2
          · dsimp only [case1Part] at h3; cases Option.some.inj h3
        have hadj : ¬ G.Adj (.inr ⟨1, a⟩) (.inr ⟨0, b⟩) := by simp [G]
        simp [diff, adjMatrix_apply, hadj', hadj]
      have hs1 : ∑ b : Fin (case1Profile n k s 1), diff (.inr ⟨1, a⟩) (.inr ⟨1, b⟩) = 0 := by
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        simp only [diff, adjMatrix_apply]
        by_cases hab : a = b
        · subst hab; simp
        · have hadj' : G'.Adj (.inr ⟨1, a⟩) (.inr ⟨1, b⟩) :=
            ⟨fun h ↦ hab (Fin.ext (Fin.mk.inj
              (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2))), Or.inr (Or.inr rfl)⟩
          have hadj : G.Adj (.inr ⟨1, a⟩) (.inr ⟨1, b⟩) :=
            joinCliqueUnion_adj_inr.mpr ⟨fun h ↦ hab (eq_of_heq (Sigma.mk.inj_iff.mp h).2), rfl⟩
          simp [hadj', hadj]
      have hst : ∑ j : Fin (s - k), ∑ b : Fin (case1Profile n k s j.succ.succ),
          diff (.inr ⟨1, a⟩) (.inr ⟨j.succ.succ, b⟩) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
        have hadj' : ¬ G'.Adj (.inr ⟨1, a⟩) (.inr ⟨j.succ.succ, b⟩) := by
          intro h
          dsimp only [G', case1Graph] at h
          rcases h.2 with h1 | h2 | h3
          · dsimp only [case1Part] at h1; cases h1
          · change (if h : j.val < δ - k then some (⟨j.val, h⟩ : Fin (δ - k)).succ.succ
              else some 0) = none at h2
            by_cases hjlt : j.val < δ - k
            · rw [dite_eq_left hjlt] at h2; cases h2
            · rw [dite_eq_right hjlt] at h2; cases h2
          · change some 1 = (if h : j.val < δ - k then
              some (⟨j.val, h⟩ : Fin (δ - k)).succ.succ else some 0) at h3
            by_cases hjlt : j.val < δ - k
            · rw [dite_eq_left hjlt] at h3
              have hv := congrArg Fin.val (Option.some.inj h3)
              rw [← Fin.succ_zero_eq_one, Fin.val_succ, Fin.val_succ, Fin.val_succ,
                Fin.val_zero] at hv
              omega
            · rw [dite_eq_right hjlt] at h3
              cases Option.some.inj h3
        have hadj : ¬ G.Adj (.inr ⟨1, a⟩) (.inr ⟨j.succ.succ, b⟩) := by
          intro h
          have hv := congrArg Fin.val h.2
          simp at hv
        simp [diff, adjMatrix_apply, hadj', hadj]
      rw [hs0, hs1, hst, add_zero, add_zero, add_zero]
    simp only [ha, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hns_1, nsmul_eq_mul]
    norm_num
  have hrow_tail : ∑ j : Fin (s - k), ∑ a : Fin (case1Profile n k s j.succ.succ),
      ∑ v : case1Vertex n k s, diff (.inr ⟨j.succ.succ, a⟩) v =
      ((δ - k : ℕ) : ℝ) * (-((s - δ : ℕ) : ℝ) * (y₂ * x₁)) +
      ((s - δ : ℕ) : ℝ) * (((n + k - 2 * s - 3 : ℕ) : ℝ) * (y₃ * x₃) +
        ((s - δ - 1 : ℕ) : ℝ) * (y₃ * x₂)) := by
    have hj_row : ∀ j : Fin (s - k), ∑ a : Fin (case1Profile n k s j.succ.succ),
        ∑ v : case1Vertex n k s, diff (.inr ⟨j.succ.succ, a⟩) v =
        if j.val < δ - k then -((s - δ : ℕ) : ℝ) * (y₂ * x₁)
        else ((n + k - 2 * s - 3 : ℕ) : ℝ) * (y₃ * x₃) +
          ((s - δ - 1 : ℕ) : ℝ) * (y₃ * x₂) := by
      intro j
      have h1 : ∀ a : Fin (case1Profile n k s j.succ.succ),
          ∑ v : case1Vertex n k s, diff (.inr ⟨j.succ.succ, a⟩) v =
          if j.val < δ - k then -((s - δ : ℕ) : ℝ) * (y₂ * x₁)
          else ((n + k - 2 * s - 3 : ℕ) : ℝ) * (y₃ * x₃) +
            ((s - δ - 1 : ℕ) : ℝ) * (y₃ * x₂) := by
        intro a
        by_cases hjlt : j.val < δ - k
        · have hp : case1Part δ k s (n := n) (.inr ⟨j.succ.succ, a⟩) =
              some (⟨j.val, hjlt⟩ : Fin (δ - k)).succ.succ := by
            rw [case1Part_succ_succ, dite_eq_left hjlt]
          have hya : y (.inr ⟨j.succ.succ, a⟩) = y₂ := by rw [hy_val, hp]; rfl
          rw [Fintype.sum_sum_type]
          have hl : ∑ u : Fin s, diff (.inr ⟨j.succ.succ, a⟩) (.inl u) =
              -((s - δ : ℕ) : ℝ) * (y₂ * x₁) := by
            have hu : ∀ u : Fin s, diff (.inr ⟨j.succ.succ, a⟩) (.inl u) =
                if δ ≤ u.val then -(y₂ * x₁) else 0 := by
              intro u
              by_cases hδu : δ ≤ u.val
              · have hadj' : ¬ G'.Adj (.inr ⟨j.succ.succ, a⟩) (.inl u) := by
                  intro h
                  dsimp only [G', case1Graph] at h
                  rcases h.2 with h1 | h2 | h3
                  · rw [hp] at h1; cases h1
                  · change (if u.val < δ then none else some 0) = none at h2
                    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hδu)] at h2
                    cases h2
                  · rw [hp] at h3
                    change some (⟨j.val, hjlt⟩ : Fin (δ - k)).succ.succ =
                      (if u.val < δ then none else some 0) at h3
                    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hδu)] at h3
                    exact Fin.succ_ne_zero _ (Option.some.inj h3)
                have hadj : G.Adj (.inr ⟨j.succ.succ, a⟩) (.inl u) :=
                  joinCliqueUnion_adj_inr_inl _ u
                simp only [diff, adjMatrix_apply, hadj', hadj, hya, hx_inl, hδu, ↓reduceIte]
                ring
              · have hadj' : G'.Adj (.inr ⟨j.succ.succ, a⟩) (.inl u) := by
                  refine ⟨(by intro h; cases h), Or.inr (Or.inl ?_)⟩
                  change (if u.val < δ then none else some 0) = none
                  exact ite_eq_left_iff.mpr fun h ↦ absurd (by omega : u.val < δ) h
                have hadj : G.Adj (.inr ⟨j.succ.succ, a⟩) (.inl u) :=
                  joinCliqueUnion_adj_inr_inl _ u
                simp [diff, adjMatrix_apply, hadj', hadj, hδu]
            simp_rw [hu, ← Finset.sum_filter]
            have hcard : (Finset.univ.filter fun u : Fin s ↦ δ ≤ u.val).card = s - δ :=
              card_filter_ge_fin (by omega)
            rw [Finset.sum_const, hcard, nsmul_eq_mul]
            ring
          rw [hl, Fintype.sum_sigma, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.succ_zero_eq_one]
          have hs0 : ∑ b : Fin (case1Profile n k s 0),
              diff (.inr ⟨j.succ.succ, a⟩) (.inr ⟨0, b⟩) = 0 := by
            refine Finset.sum_eq_zero fun b _ ↦ ?_
            have hadj' : ¬ G'.Adj (.inr ⟨j.succ.succ, a⟩) (.inr ⟨0, b⟩) := by
              intro h
              dsimp only [G', case1Graph] at h
              rcases h.2 with h1 | h2 | h3
              · rw [hp] at h1; cases h1
              · dsimp only [case1Part] at h2; cases h2
              · rw [hp] at h3; dsimp only [case1Part] at h3
                exact Fin.succ_ne_zero _ (Option.some.inj h3)
            have hadj : ¬ G.Adj (.inr ⟨j.succ.succ, a⟩) (.inr ⟨0, b⟩) := by
              intro h; have hv := congrArg Fin.val h.2; simp at hv
            simp [diff, adjMatrix_apply, hadj', hadj]
          have hs1 : ∑ b : Fin (case1Profile n k s 1),
              diff (.inr ⟨j.succ.succ, a⟩) (.inr ⟨1, b⟩) = 0 := by
            refine Finset.sum_eq_zero fun b _ ↦ ?_
            have hadj' : ¬ G'.Adj (.inr ⟨j.succ.succ, a⟩) (.inr ⟨1, b⟩) := by
              intro h
              dsimp only [G', case1Graph] at h
              rcases h.2 with h1 | h2 | h3
              · rw [hp] at h1; cases h1
              · dsimp only [case1Part] at h2; cases h2
              · rw [hp] at h3; rw [case1Part_one] at h3
                exact Fin.succ_ne_zero _ (Fin.succ_inj.mp (Option.some.inj h3))
            have hadj : ¬ G.Adj (.inr ⟨j.succ.succ, a⟩) (.inr ⟨1, b⟩) := by
              intro h; have hv := congrArg Fin.val h.2; simp at hv
            simp [diff, adjMatrix_apply, hadj', hadj]
          have hst : ∑ j' : Fin (s - k), ∑ b : Fin (case1Profile n k s j'.succ.succ),
              diff (.inr ⟨j.succ.succ, a⟩) (.inr ⟨j'.succ.succ, b⟩) = 0 := by
            refine Finset.sum_eq_zero fun j' _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
            by_cases hjj : j = j'
            · subst hjj
              have hsub : Subsingleton (Fin (case1Profile n k s j.succ.succ)) := by
                rw [hns_tail]; infer_instance
              have hab : a = b := Subsingleton.elim a b
              subst hab
              simp [diff]
            · have hadj' : ¬ G'.Adj (.inr ⟨j.succ.succ, a⟩) (.inr ⟨j'.succ.succ, b⟩) := by
                intro h
                dsimp only [G', case1Graph] at h
                rcases h.2 with h1 | h2 | h3
                · rw [hp] at h1; cases h1
                · change (if h : j'.val < δ - k then
                    some (⟨j'.val, h⟩ : Fin (δ - k)).succ.succ else some 0) = none at h2
                  by_cases hj'lt : j'.val < δ - k
                  · rw [dite_eq_left hj'lt] at h2; cases h2
                  · rw [dite_eq_right hj'lt] at h2; cases h2
                · rw [hp] at h3
                  change some (⟨j.val, hjlt⟩ : Fin (δ - k)).succ.succ =
                    (if h : j'.val < δ - k then
                      some (⟨j'.val, h⟩ : Fin (δ - k)).succ.succ else some 0) at h3
                  by_cases hj'lt : j'.val < δ - k
                  · rw [dite_eq_left hj'lt] at h3
                    have hv := congrArg Fin.val (Option.some.inj h3)
                    simp only [Fin.val_succ] at hv
                    exact hjj (Fin.ext (by omega))
                  · rw [dite_eq_right hj'lt] at h3
                    exact Fin.succ_ne_zero _ (Option.some.inj h3)
              have hadj : ¬ G.Adj (.inr ⟨j.succ.succ, a⟩) (.inr ⟨j'.succ.succ, b⟩) := by
                simp [G, hjj]
              simp [diff, adjMatrix_apply, hadj', hadj]
          rw [hs0, hs1, hst, add_zero, add_zero, add_zero,
            ite_eq_left_iff.mpr fun h ↦ absurd hjlt h]
        · have hpart_a : case1Part δ k s (n := n) (.inr ⟨j.succ.succ, a⟩) = some 0 := by
            rw [case1Part_succ_succ, dite_eq_right hjlt]
          have hya : y (.inr ⟨j.succ.succ, a⟩) = y₃ := by rw [hy_val, hpart_a]; rfl
          rw [Fintype.sum_sum_type]
          have hl : ∑ u : Fin s, diff (.inr ⟨j.succ.succ, a⟩) (.inl u) = 0 := by
            refine Finset.sum_eq_zero fun u _ ↦ ?_
            have hadj' : G'.Adj (.inr ⟨j.succ.succ, a⟩) (.inl u) := by
              refine ⟨(by intro h; cases h), ?_⟩
              by_cases hu : u.val < δ
              · right; left
                change (if u.val < δ then none else some 0) = none
                exact ite_eq_left_iff.mpr fun h ↦ absurd hu h
              · right; right
                rw [hpart_a]; symm
                change (if u.val < δ then none else some 0) = some 0
                exact ite_eq_right_iff.mpr fun h ↦ absurd h hu
            have hadj : G.Adj (.inr ⟨j.succ.succ, a⟩) (.inl u) :=
              joinCliqueUnion_adj_inr_inl _ u
            simp [diff, adjMatrix_apply, hadj', hadj]
          rw [hl, zero_add, Fintype.sum_sigma, Fin.sum_univ_succ, Fin.sum_univ_succ,
            Fin.succ_zero_eq_one]
          have hs0 : ∑ b : Fin (case1Profile n k s 0),
              diff (.inr ⟨j.succ.succ, a⟩) (.inr ⟨0, b⟩) =
              ((n + k - 2 * s - 3 : ℕ) : ℝ) * (y₃ * x₃) := by
            have hb : ∀ b : Fin (case1Profile n k s 0),
                diff (.inr ⟨j.succ.succ, a⟩) (.inr ⟨0, b⟩) = y₃ * x₃ := by
              intro b
              have hadj' : G'.Adj (.inr ⟨j.succ.succ, a⟩) (.inr ⟨0, b⟩) :=
                ⟨(by intro h; cases h), Or.inr (Or.inr hpart_a)⟩
              have hadj : ¬ G.Adj (.inr ⟨j.succ.succ, a⟩) (.inr ⟨0, b⟩) := by
                intro h; have hv := congrArg Fin.val h.2; simp at hv
              simp only [diff, adjMatrix_apply, hadj', hadj, hya, hx_0, ↓reduceIte]
              ring
            simp only [hb, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hns_0,
              nsmul_eq_mul]
          have hs1 : ∑ b : Fin (case1Profile n k s 1),
              diff (.inr ⟨j.succ.succ, a⟩) (.inr ⟨1, b⟩) = 0 := by
            refine Finset.sum_eq_zero fun b _ ↦ ?_
            have hadj' : ¬ G'.Adj (.inr ⟨j.succ.succ, a⟩) (.inr ⟨1, b⟩) := by
              intro h
              dsimp only [G', case1Graph] at h
              rcases h.2 with h1 | h2 | h3
              · rw [hpart_a] at h1; cases h1
              · dsimp only [case1Part] at h2; cases h2
              · rw [hpart_a] at h3; rw [case1Part_one] at h3; cases Option.some.inj h3
            have hadj : ¬ G.Adj (.inr ⟨j.succ.succ, a⟩) (.inr ⟨1, b⟩) := by
              intro h; have hv := congrArg Fin.val h.2; simp at hv
            simp [diff, adjMatrix_apply, hadj', hadj]
          have hst : ∑ j' : Fin (s - k), ∑ b : Fin (case1Profile n k s j'.succ.succ),
              diff (.inr ⟨j.succ.succ, a⟩) (.inr ⟨j'.succ.succ, b⟩) =
              ((s - δ - 1 : ℕ) : ℝ) * (y₃ * x₂) := by
            have hj'_term : ∀ j' : Fin (s - k), ∑ b : Fin (case1Profile n k s j'.succ.succ),
                diff (.inr ⟨j.succ.succ, a⟩) (.inr ⟨j'.succ.succ, b⟩) =
                if δ - k ≤ j'.val ∧ j' ≠ j then y₃ * x₂ else 0 := by
              intro j'
              have h2 : ∀ b : Fin (case1Profile n k s j'.succ.succ),
                  diff (.inr ⟨j.succ.succ, a⟩) (.inr ⟨j'.succ.succ, b⟩) =
                  if δ - k ≤ j'.val ∧ j' ≠ j then y₃ * x₂ else 0 := by
                intro b
                by_cases hcond : δ - k ≤ j'.val ∧ j' ≠ j
                · have hadj' : G'.Adj (.inr ⟨j.succ.succ, a⟩) (.inr ⟨j'.succ.succ, b⟩) := by
                    refine ⟨fun h ↦ hcond.2 (Fin.succ_inj.mp (Fin.succ_inj.mp
                      (Sigma.mk.inj (Sum.inr.inj h)).1)).symm, Or.inr (Or.inr ?_)⟩
                    rw [hpart_a]; symm
                    change (if h : j'.val < δ - k then
                      some (⟨j'.val, h⟩ : Fin (δ - k)).succ.succ else some 0) = some 0
                    exact dite_eq_right (fun h ↦ absurd h (not_lt.mpr hcond.1))
                  have hadj : ¬ G.Adj (.inr ⟨j.succ.succ, a⟩) (.inr ⟨j'.succ.succ, b⟩) := by
                    simp [G, hcond.2.symm]
                  simp only [diff, adjMatrix_apply,
                    ite_eq_left_iff.mpr (fun h ↦ absurd hadj' h),
                    ite_eq_right_iff.mpr (fun h ↦ absurd h hadj),
                    hya, hx_tail,
                    ite_eq_left_iff.mpr (fun h ↦ absurd hcond h)]
                  ring
                · by_cases hjj : j' = j
                  · subst hjj
                    have hsub : Subsingleton (Fin (case1Profile n k s j'.succ.succ)) := by
                      rw [hns_tail]; infer_instance
                    have hab : a = b := Subsingleton.elim a b
                    subst hab
                    simp [diff]
                  · have hj'lt : j'.val < δ - k := by omega
                    have hadj' : ¬ G'.Adj (.inr ⟨j.succ.succ, a⟩) (.inr ⟨j'.succ.succ, b⟩) := by
                      intro h
                      dsimp only [G', case1Graph] at h
                      rcases h.2 with h1 | h2 | h3
                      · rw [hpart_a] at h1; cases h1
                      · change (if h : j'.val < δ - k then
                          some (⟨j'.val, h⟩ : Fin (δ - k)).succ.succ else some 0) = none at h2
                        rw [dite_eq_left hj'lt] at h2
                        cases h2
                      · rw [hpart_a] at h3
                        change some 0 = (if h : j'.val < δ - k then
                          some (⟨j'.val, h⟩ : Fin (δ - k)).succ.succ else some 0) at h3
                        rw [dite_eq_left hj'lt] at h3
                        exact Fin.succ_ne_zero _ (Option.some.inj h3).symm
                    have hadj : ¬ G.Adj (.inr ⟨j.succ.succ, a⟩) (.inr ⟨j'.succ.succ, b⟩) := by
                      simp [G, Ne.symm hjj]
                    simp only [diff, adjMatrix_apply,
                      ite_eq_right_iff.mpr (fun h ↦ absurd h hadj'),
                      ite_eq_right_iff.mpr (fun h ↦ absurd h hadj),
                      ite_eq_right_iff.mpr (fun h ↦ absurd h hcond),
                      sub_self, mul_zero, zero_mul]
              simp only [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hns_tail,
                one_nsmul]
            simp_rw [hj'_term, ← Finset.sum_filter]
            have hcard : (Finset.univ.filter fun j' : Fin (s - k) ↦
                δ - k ≤ j'.val ∧ j' ≠ j).card = s - δ - 1 := by
              have hsub : (Finset.univ.filter fun j' : Fin (s - k) ↦
                  δ - k ≤ j'.val ∧ j' ≠ j) =
                  (Finset.univ.filter fun j' : Fin (s - k) ↦ δ - k ≤ j'.val).erase j := by
                ext j'
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
                tauto
              have hj_mem : j ∈ Finset.univ.filter fun j' : Fin (s - k) ↦ δ - k ≤ j'.val := by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
              have hcard0 : (Finset.univ.filter fun j' : Fin (s - k) ↦ δ - k ≤ j'.val).card =
                  s - δ := by
                rw [card_filter_ge_fin (by omega : δ - k ≤ s - k)]
                omega
              rw [hsub, Finset.card_erase_of_mem hj_mem, hcard0]
            rw [Finset.sum_const, hcard, nsmul_eq_mul]
          rw [hs0, hs1, hst, zero_add, ite_eq_right_iff.mpr fun h ↦ absurd h hjlt]
      simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hns_tail, one_nsmul]
    simp_rw [hj_row]
    have hsplit : ∑ j : Fin (s - k),
        (if j.val < δ - k then -((s - δ : ℕ) : ℝ) * (y₂ * x₁)
         else ((n + k - 2 * s - 3 : ℕ) : ℝ) * (y₃ * x₃) +
           ((s - δ - 1 : ℕ) : ℝ) * (y₃ * x₂)) =
        (∑ _ ∈ Finset.univ.filter (fun j : Fin (s - k) ↦ j.val < δ - k),
          (-((s - δ : ℕ) : ℝ) * (y₂ * x₁))) +
        (∑ _ ∈ Finset.univ.filter (fun j : Fin (s - k) ↦ ¬ j.val < δ - k),
          (((n + k - 2 * s - 3 : ℕ) : ℝ) * (y₃ * x₃) +
            ((s - δ - 1 : ℕ) : ℝ) * (y₃ * x₂))) := by
      rw [Finset.sum_ite]
    have hc1 : (Finset.univ.filter fun j : Fin (s - k) ↦ j.val < δ - k).card = δ - k :=
      card_filter_lt_fin (by omega : δ - k ≤ s - k)
    have hc2 : (Finset.univ.filter fun j : Fin (s - k) ↦ ¬ j.val < δ - k).card = s - δ := by
      have hfil : (Finset.univ.filter fun j : Fin (s - k) ↦ ¬ j.val < δ - k) =
          Finset.univ.filter fun j : Fin (s - k) ↦ δ - k ≤ j.val := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
      rw [hfil, card_filter_ge_fin (by omega : δ - k ≤ s - k)]
      omega
    rw [hsplit, Finset.sum_const, Finset.sum_const, hc1, hc2, nsmul_eq_mul, nsmul_eq_mul]
  rw [Fintype.sum_sum_type, hrow_inl, Fintype.sum_sigma, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.succ_zero_eq_one, hrow_0, hrow_1, hrow_tail]
  ring

private abbrev extremalProfile (n δ k : ℕ) : Fin (δ - k + 2) → ℕ :=
  triangleProfile (n + k - 2 * δ - 3) (δ - k) 1

private noncomputable def case1Iso {n δ k s : ℕ} (hk : 1 ≤ k) (hδ : k + 1 ≤ δ) (hs : δ + 1 ≤ s)
    (hn_s : 2 * s + 6 ≤ n + k) :
    case1Graph n δ k s ≃g extremalCriticalGraph n δ k :=
  isoJoinCliqueUnionOfPart (case1Graph n δ k s) δ (extremalProfile n δ k) (case1Part δ k s)
    (fun _ _ ↦ Iff.rfl) (case1_card_none hs) (case1_card_some hk hδ hs hn_s)

private lemma perronRightVal_triangleProfile_succ_succ {s a b : ℕ} (hs : 1 ≤ s)
    (hρ : 0 < (joinCliqueUnion s (triangleProfile a b 1)).adjSpectralRadius) (m₀ m : Fin b) :
    perronRightVal s (triangleProfile a b 1) m.succ.succ =
      perronRightVal s (triangleProfile a b 1) m₀.succ.succ := by
  let ns := triangleProfile a b 1
  have hm := perron_joinCliqueUnion_eq_right (s := s) (ns := ns) hs (i := m.succ.succ)
    (by simp [ns])
  have hm₀ := perron_joinCliqueUnion_eq_right (s := s) (ns := ns) hs (i := m₀.succ.succ)
    (by simp [ns])
  have hnsm : (ns m.succ.succ : ℝ) = 1 := by simp [ns]
  have hnsm₀ : (ns m₀.succ.succ : ℝ) = 1 := by simp [ns]
  rw [hnsm] at hm
  rw [hnsm₀] at hm₀
  have hmul : (joinCliqueUnion s ns).adjSpectralRadius * perronRightVal s ns m.succ.succ =
      (joinCliqueUnion s ns).adjSpectralRadius * perronRightVal s ns m₀.succ.succ := by
    linarith
  exact mul_left_cancel₀ hρ.ne' hmul

private lemma case1_perron_y_val {n δ k s : ℕ} (hk : 1 ≤ k) (hδ : k + 1 ≤ δ) (hs : δ + 1 ≤ s)
    (hn_s : 2 * s + 6 ≤ n + k) (v : case1Vertex n k s) :
    let m₀ : Fin (δ - k) := ⟨0, by omega⟩
    let nsδ := extremalProfile n δ k
    Matrix.perronVec ((case1Graph n δ k s).adjMatrix ℝ) v =
      match case1Part δ k s v with
      | none => perronLeftVal δ nsδ
      | some ⟨0, _⟩ => perronRightVal δ nsδ 0
      | some ⟨1, _⟩ => perronRightVal δ nsδ 1
      | some ⟨_ + 2, _⟩ => perronRightVal δ nsδ m₀.succ.succ := by
  intro m₀ nsδ
  let hiso := case1Iso hk hδ hs hn_s
  have hnt : Nontrivial (case1Vertex n k s) := by
    rw [← Fintype.one_lt_card_iff_nontrivial, Fintype.card_sum, Fintype.card_fin,
      card_cliqueUnion_verts, sum_triangleProfile]
    omega
  have hconn_δ : (extremalCriticalGraph n δ k).Connected :=
    connected_joinCliqueUnion (by omega : 1 ≤ δ) nsδ
  have hconn_G' : (case1Graph n δ k s).Connected := hiso.symm.connected_iff.mp hconn_δ
  have hy_eq : Matrix.perronVec ((case1Graph n δ k s).adjMatrix ℝ) v =
      Matrix.perronVec ((joinCliqueUnion δ nsδ).adjMatrix ℝ) (hiso v) :=
    (perronVec_adjMatrix_eq_comp_iso hconn_G' hiso v).symm
  have hdeg_eq : (case1Graph n δ k s).degree v = (joinCliqueUnion δ nsδ).degree (hiso v) :=
    (hiso.degree_eq v).symm
  rw [case1_deg_eq hk hδ hs hn_s v] at hdeg_eq
  rw [hy_eq]
  have hρ_pos : 0 < (joinCliqueUnion δ nsδ).adjSpectralRadius := by
    have hlt := sub_lt_adjSpectralRadius_extremalCriticalGraph hδ (by omega : 2 * δ + 4 ≤ n + k)
    have hpos : (0 : ℝ) ≤ ((n + k - δ - 4 : ℕ) : ℝ) := Nat.cast_nonneg _
    exact hpos.trans_lt hlt
  have hdeg_inl : δ + ∑ i : Fin (δ - k + 2), nsδ i - 1 = n - 1 := by
    dsimp only [nsδ, extremalProfile]
    rw [sum_triangleProfile, mul_one]
    omega
  rcases hw : hiso v with u | ⟨⟨_ | _ | r, hr⟩, z⟩
  · rw [hw, degree_joinCliqueUnion_inl, hdeg_inl] at hdeg_eq
    rw [perronVec_joinCliqueUnion_inl (by omega) nsδ u]
    cases hpv : case1Part δ k s v with
    | none => rfl
    | some i =>
      rw [hpv] at hdeg_eq
      rcases i with ⟨_ | _ | m, hm⟩
      · have h1 : n + k - δ - 4 = n - 1 := hdeg_eq
        clear hdeg_eq; omega
      · have h1 : δ + 2 = n - 1 := hdeg_eq
        clear hdeg_eq; omega
      · have h1 : δ = n - 1 := hdeg_eq
        clear hdeg_eq; omega
  · have hdeg_0 : δ + nsδ ⟨0, hr⟩ - 1 = n + k - δ - 4 := by
      change δ + (n + k - 2 * δ - 3) - 1 = _
      omega
    rw [hw, degree_joinCliqueUnion_inr, hdeg_0] at hdeg_eq
    rw [perronVec_joinCliqueUnion_inr (by omega) nsδ ⟨0, hr⟩ z]
    cases hpv : case1Part δ k s v with
    | none =>
      rw [hpv] at hdeg_eq
      have h1 : n - 1 = n + k - δ - 4 := hdeg_eq
      clear hdeg_eq; omega
    | some i =>
      rw [hpv] at hdeg_eq
      rcases i with ⟨_ | _ | m, hm⟩
      · rfl
      · have h1 : δ + 2 = n + k - δ - 4 := hdeg_eq
        clear hdeg_eq; omega
      · have h1 : δ = n + k - δ - 4 := hdeg_eq
        clear hdeg_eq; omega
  · have hdeg_1 : δ + nsδ ⟨1, hr⟩ - 1 = δ + 2 := by
      change δ + 3 - 1 = _
      omega
    rw [hw, degree_joinCliqueUnion_inr, hdeg_1] at hdeg_eq
    rw [perronVec_joinCliqueUnion_inr (by omega) nsδ ⟨1, hr⟩ z]
    cases hpv : case1Part δ k s v with
    | none =>
      rw [hpv] at hdeg_eq
      have h1 : n - 1 = δ + 2 := hdeg_eq
      clear hdeg_eq; omega
    | some i =>
      rw [hpv] at hdeg_eq
      rcases i with ⟨_ | _ | m, hm⟩
      · have h1 : n + k - δ - 4 = δ + 2 := hdeg_eq
        clear hdeg_eq; omega
      · rfl
      · have h1 : δ = δ + 2 := hdeg_eq
        clear hdeg_eq; omega
  · have hnsr : nsδ ⟨r + 2, hr⟩ = 1 := by
      change triangleProfile (n + k - 2 * δ - 3) (δ - k) 1
        (⟨r, by omega⟩ : Fin (δ - k)).succ.succ = 1
      rw [triangleProfile_succ_succ]
    have hdeg_r : δ + nsδ ⟨r + 2, hr⟩ - 1 = δ := by rw [hnsr]; omega
    rw [hw, degree_joinCliqueUnion_inr, hdeg_r] at hdeg_eq
    rw [perronVec_joinCliqueUnion_inr (by omega) nsδ ⟨r + 2, hr⟩ z]
    have heq_y2 : perronRightVal δ nsδ ⟨r + 2, hr⟩ = perronRightVal δ nsδ m₀.succ.succ :=
      perronRightVal_triangleProfile_succ_succ (by omega : 1 ≤ δ) hρ_pos m₀ ⟨r, by omega⟩
    rw [heq_y2]
    cases hpv : case1Part δ k s v with
    | none =>
      rw [hpv] at hdeg_eq
      have h1 : n - 1 = δ := hdeg_eq
      clear hdeg_eq; omega
    | some i =>
      rw [hpv] at hdeg_eq
      rcases i with ⟨_ | _ | m, hm⟩
      · have h1 : n + k - δ - 4 = δ := hdeg_eq
        clear hdeg_eq; omega
      · have h1 : δ + 2 = δ := hdeg_eq
        clear hdeg_eq; omega
      · rfl

private lemma case1_rayleigh_diff {V : Type*} [Fintype V]
    {G G' : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel G'.Adj]
    (hG : G.Connected) (hG' : G'.Connected) (hnt : Nontrivial V) :
    let x := Matrix.perronVec (G.adjMatrix ℝ)
    let y := Matrix.perronVec (G'.adjMatrix ℝ)
    (G'.adjSpectralRadius - G.adjSpectralRadius) * (y ⬝ᵥ x) =
      ∑ u : V, ∑ v : V, y u * (G'.adjMatrix ℝ u v - G.adjMatrix ℝ u v) * x v := by
  intro x y
  have hirr_G := hG.isIrreducible_adjMatrix
  have hirr_G' := hG'.isIrreducible_adjMatrix
  have hy_eig : G'.adjMatrix ℝ *ᵥ y = G'.adjSpectralRadius • y := by
    dsimp [y]; rw [← perronRoot_adjMatrix_eq]; exact Matrix.mulVec_perronVec hirr_G'
  have hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x := by
    dsimp [x]; rw [← perronRoot_adjMatrix_eq]; exact Matrix.mulVec_perronVec hirr_G
  have h1 : y ⬝ᵥ (G'.adjMatrix ℝ *ᵥ x) = G'.adjSpectralRadius * (y ⬝ᵥ x) := by
    have hsym : (G'.adjMatrix ℝ *ᵥ y) ⬝ᵥ x = y ⬝ᵥ (G'.adjMatrix ℝ *ᵥ x) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        (G'.isSymm_adjMatrix (α := ℝ)).eq, dotProduct_comm]
    rw [← hsym, hy_eig, smul_dotProduct, smul_eq_mul]
  have h2 : y ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = G.adjSpectralRadius * (y ⬝ᵥ x) := by
    rw [hx_eig, dotProduct_smul, smul_eq_mul]
  have h3 : y ⬝ᵥ (G'.adjMatrix ℝ *ᵥ x) - y ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) =
      ∑ u : V, ∑ v : V, y u * (G'.adjMatrix ℝ u v - G.adjMatrix ℝ u v) * x v := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    ring
  linarith

/-- **Theorem 1.4 Case 1 (`s ≥ δ + 1`, Section 4)**: when `n ≥ 2 * s - k + 6`,
`n ≥ 8 * δ - 5 * k + 20`, and `s ≥ δ + 1`,
`ρ(K_s ∨ (K_{n - 2s + k - 3} ∪ K_3 ∪ (s - k)K_1)) < ρ(extremalCriticalGraph n δ k)`. -/
theorem adjSpectralRadius_joinCliqueWithTriangle_lt_extremalCriticalGraph_of_gt
    {n δ k s : ℕ} (hk : 1 ≤ k) (hδ : k + 1 ≤ δ) (hs : δ + 1 ≤ s)
    (hn_s : 2 * s + 6 ≤ n + k) (hn_δ : 8 * δ + 20 ≤ n + 5 * k) :
    (joinCliqueWithTriangle s (n + k - 2 * s - 3) (s - k) 1).adjSpectralRadius <
      (extremalCriticalGraph n δ k).adjSpectralRadius := by
  let ns := case1Profile n k s
  let G := joinCliqueUnion s ns
  let G' := case1Graph n δ k s
  let nsδ := extremalProfile n δ k
  have hiso : G' ≃g extremalCriticalGraph n δ k := case1Iso hk hδ hs hn_s
  change G.adjSpectralRadius < (extremalCriticalGraph n δ k).adjSpectralRadius
  rw [← hiso.adjSpectralRadius_eq]
  have hV_card : Fintype.card (case1Vertex n k s) = n := by
    rw [Fintype.card_sum, Fintype.card_fin, card_cliqueUnion_verts, sum_triangleProfile]
    omega
  have hnt : Nontrivial (case1Vertex n k s) := by
    rw [← Fintype.one_lt_card_iff_nontrivial, hV_card]
    omega
  have hconn_G : G.Connected := connected_joinCliqueUnion (by omega : 1 ≤ s) ns
  have hconn_G' : G'.Connected :=
    hiso.symm.connected_iff.mp (connected_joinCliqueUnion (by omega : 1 ≤ δ) nsδ)
  have hirr_G := hconn_G.isIrreducible_adjMatrix
  have hirr_G' := hconn_G'.isIrreducible_adjMatrix
  obtain ⟨x, hx_def⟩ : ∃ x : case1Vertex n k s → ℝ, x = Matrix.perronVec (G.adjMatrix ℝ) :=
    ⟨_, rfl⟩
  obtain ⟨y, hy_def⟩ : ∃ y : case1Vertex n k s → ℝ, y = Matrix.perronVec (G'.adjMatrix ℝ) :=
    ⟨_, rfl⟩
  obtain ⟨ρ, hρ_def⟩ : ∃ ρ, ρ = G.adjSpectralRadius := ⟨_, rfl⟩
  obtain ⟨ρ', hρ'_def⟩ : ∃ ρ', ρ' = G'.adjSpectralRadius := ⟨_, rfl⟩
  have hρ'_iso : ρ' = (joinCliqueUnion δ nsδ).adjSpectralRadius :=
    hρ'_def.trans hiso.adjSpectralRadius_eq
  rw [← hρ_def, ← hρ'_def]
  have hx_pos : ∀ v, 0 < x v := fun v ↦ hx_def ▸ Matrix.perronVec_pos hirr_G v
  have hy_pos : ∀ v, 0 < y v := fun v ↦ hy_def ▸ Matrix.perronVec_pos hirr_G' v
  have hyx_pos : 0 < y ⬝ᵥ x := by
    have hterm : 0 < y (.inl ⟨0, by omega⟩) * x (.inl ⟨0, by omega⟩) :=
      mul_pos (hy_pos _) (hx_pos _)
    have hle : y (.inl ⟨0, by omega⟩) * x (.inl ⟨0, by omega⟩) ≤ y ⬝ᵥ x :=
      Finset.single_le_sum (fun v _ ↦ mul_nonneg (hy_pos v).le (hx_pos v).le) (Finset.mem_univ _)
    exact lt_of_lt_of_le hterm hle
  have hρ_gt : (n : ℝ) - (s : ℝ) + (k : ℝ) - 4 < ρ := by
    have hne10 : (1 : Fin (s - k + 2)) ≠ 0 := by
      intro h; have hv := congrArg Fin.val h; simp at hv
    have hlt := lt_adjSpectralRadius_joinCliqueUnion_of_clique (s := s) (ns := ns)
      (by omega) (i := 0) (by change 1 ≤ n + k - 2 * s - 3; omega)
      ⟨1, hne10, by change 1 ≤ 3; omega⟩
    change ((s + (n + k - 2 * s - 3) : ℕ) : ℝ) - 1 < G.adjSpectralRadius at hlt
    rw [← hρ_def] at hlt
    have hcast : ((s + (n + k - 2 * s - 3) : ℕ) : ℝ) - 1 = (n : ℝ) - (s : ℝ) + (k : ℝ) - 4 := by
      rw [Nat.cast_add, nat_cast_sub_real (by omega : 3 ≤ n + k - 2 * s),
        nat_cast_sub_real (by omega : 2 * s ≤ n + k)]
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      ring
    rwa [hcast] at hlt
  have hρ'_gt : (n : ℝ) - (δ : ℝ) + (k : ℝ) - 4 < ρ' := by
    rw [hρ'_def, hiso.adjSpectralRadius_eq]
    have hlt := sub_lt_adjSpectralRadius_extremalCriticalGraph hδ (by omega : 2 * δ + 4 ≤ n + k)
    have hcast : ((n + k - δ - 4 : ℕ) : ℝ) = (n : ℝ) - (δ : ℝ) + (k : ℝ) - 4 := by
      rw [nat_cast_sub_real (by omega : 4 ≤ n + k - δ), nat_cast_sub_real (by omega : δ ≤ n + k)]
      simp only [Nat.cast_add, Nat.cast_ofNat]
      ring
    rwa [hcast] at hlt
  have hρ_gt_2 : 2 < ρ := by
    have hcast : (6 : ℝ) ≤ (n : ℝ) - (s : ℝ) + (k : ℝ) := by
      have : (6 : ℝ) ≤ ((n + k - s : ℕ) : ℝ) := by exact_mod_cast (by omega : 6 ≤ n + k - s)
      rw [nat_cast_sub_real (by omega : s ≤ n + k), Nat.cast_add] at this
      linarith only [this]
    linarith only [hρ_gt, hcast]
  have hρ_lt : ρ < (n : ℝ) - 1 := by
    rw [hρ_def]
    have hlt := adjSpectralRadius_lt_sub_one_of_not_adj hconn_G
      (u := .inr ⟨0, ⟨0, by change 0 < n + k - 2 * s - 3; omega⟩⟩)
      (v := .inr ⟨1, ⟨0, by change 0 < 3; omega⟩⟩)
      (by intro h; cases h) (fun h ↦ by have hv := congrArg Fin.val h.2; simp at hv)
    rwa [hV_card] at hlt
  have hρ'_gt_2 : 2 < ρ' := by
    have hcast : (6 : ℝ) ≤ (n : ℝ) - (δ : ℝ) + (k : ℝ) := by
      have : (6 : ℝ) ≤ ((n + k - δ : ℕ) : ℝ) := by exact_mod_cast (by omega : 6 ≤ n + k - δ)
      rw [nat_cast_sub_real (by omega : δ ≤ n + k), Nat.cast_add] at this
      linarith only [this]
    linarith only [hρ'_gt, hcast]
  by_contra hle
  push Not at hle
  let j₀ : Fin (s - k) := ⟨0, by omega⟩
  let m₀ : Fin (δ - k) := ⟨0, by omega⟩
  obtain ⟨x₁, hx₁_def⟩ : ∃ x₁, x₁ = perronLeftVal s ns := ⟨_, rfl⟩
  obtain ⟨x₂, hx₂_def⟩ : ∃ x₂, x₂ = perronRightVal s ns j₀.succ.succ := ⟨_, rfl⟩
  obtain ⟨x₃, hx₃_def⟩ : ∃ x₃, x₃ = perronRightVal s ns 0 := ⟨_, rfl⟩
  obtain ⟨x₄, hx₄_def⟩ : ∃ x₄, x₄ = perronRightVal s ns 1 := ⟨_, rfl⟩
  obtain ⟨y₁, hy₁_def⟩ : ∃ y₁, y₁ = perronLeftVal δ nsδ := ⟨_, rfl⟩
  obtain ⟨y₂, hy₂_def⟩ : ∃ y₂, y₂ = perronRightVal δ nsδ m₀.succ.succ := ⟨_, rfl⟩
  obtain ⟨y₃, hy₃_def⟩ : ∃ y₃, y₃ = perronRightVal δ nsδ 0 := ⟨_, rfl⟩
  obtain ⟨y₄, hy₄_def⟩ : ∃ y₄, y₄ = perronRightVal δ nsδ 1 := ⟨_, rfl⟩
  have hx₁_pos : 0 < x₁ := by
    rw [hx₁_def]
    exact perronLeftVal_pos (by omega)
      (by dsimp [ns, case1Profile]; rw [sum_triangleProfile]; omega)
  have hy₁_pos : 0 < y₁ := by
    rw [hy₁_def]
    exact perronLeftVal_pos (by omega)
      (by dsimp [nsδ, extremalProfile]; rw [sum_triangleProfile]; omega)
  have hx₂_eq : x₂ = (s : ℝ) * x₁ / ρ := by
    have heq := perron_joinCliqueUnion_eq_right (s := s) (ns := ns) (by omega)
      (i := j₀.succ.succ) (by change 1 ≤ 1; omega)
    have hnsj : (ns j₀.succ.succ : ℝ) = 1 := by change ((1 : ℕ) : ℝ) = 1; norm_num
    rw [hnsj, ← hρ_def, ← hx₁_def, ← hx₂_def] at heq
    rw [eq_div_iff (by linarith only [hρ_gt_2] : ρ ≠ 0)]
    linarith only [heq]
  have hx₃_eq : x₃ = (s : ℝ) * x₁ / (ρ - ((n : ℝ) - 2 * (s : ℝ) + (k : ℝ) - 4)) := by
    have heq := perron_joinCliqueUnion_eq_right (s := s) (ns := ns) (by omega) (i := 0)
      (by change 1 ≤ n + k - 2 * s - 3; omega)
    have hns0r : (ns 0 : ℝ) - 1 = (n : ℝ) - 2 * (s : ℝ) + (k : ℝ) - 4 := by
      have h1 : ((n + k - 2 * s - 3 : ℕ) : ℝ) = (n : ℝ) - 2 * (s : ℝ) + (k : ℝ) - 3 := by
        rw [nat_cast_sub_real (by omega : 3 ≤ n + k - 2 * s),
          nat_cast_sub_real (by omega : 2 * s ≤ n + k)]
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
        ring
      change ((n + k - 2 * s - 3 : ℕ) : ℝ) - 1 = _
      linarith only [h1]
    rw [hns0r, ← hρ_def, ← hx₁_def, ← hx₃_def] at heq
    have hden : ρ - ((n : ℝ) - 2 * (s : ℝ) + (k : ℝ) - 4) ≠ 0 := by
      have hs_r : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg _
      linarith only [hρ_gt, hs_r]
    rw [eq_div_iff hden]
    linarith only [heq]
  have hx₄_eq : x₄ = (s : ℝ) * x₁ / (ρ - 2) := by
    have heq := perron_joinCliqueUnion_eq_right (s := s) (ns := ns) (by omega) (i := 1)
      (by change 1 ≤ 3; omega)
    have hns1r : (ns 1 : ℝ) - 1 = 2 := by change ((3 : ℕ) : ℝ) - 1 = 2; norm_num
    rw [hns1r, ← hρ_def, ← hx₁_def, ← hx₄_def] at heq
    rw [eq_div_iff (by linarith only [hρ_gt_2] : ρ - 2 ≠ 0)]
    linarith only [heq]
  have hy₂_eq : y₂ = (δ : ℝ) * y₁ / ρ' := by
    have heq := perron_joinCliqueUnion_eq_right (s := δ) (ns := nsδ) (by omega)
      (i := m₀.succ.succ) (by change 1 ≤ 1; omega)
    have hnsm : (nsδ m₀.succ.succ : ℝ) = 1 := by change ((1 : ℕ) : ℝ) = 1; norm_num
    rw [hnsm, ← hρ'_iso, ← hy₁_def, ← hy₂_def] at heq
    rw [eq_div_iff (by linarith only [hρ'_gt_2] : ρ' ≠ 0)]
    linarith only [heq]
  have hy₃_eq : y₃ = (δ : ℝ) * y₁ / (ρ' - ((n : ℝ) - 2 * (δ : ℝ) + (k : ℝ) - 4)) := by
    have heq := perron_joinCliqueUnion_eq_right (s := δ) (ns := nsδ) (by omega) (i := 0)
      (by change 1 ≤ n + k - 2 * δ - 3; omega)
    have hns0r : (nsδ 0 : ℝ) - 1 = (n : ℝ) - 2 * (δ : ℝ) + (k : ℝ) - 4 := by
      have h1 : ((n + k - 2 * δ - 3 : ℕ) : ℝ) = (n : ℝ) - 2 * (δ : ℝ) + (k : ℝ) - 3 := by
        rw [nat_cast_sub_real (by omega : 3 ≤ n + k - 2 * δ),
          nat_cast_sub_real (by omega : 2 * δ ≤ n + k)]
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
        ring
      change ((n + k - 2 * δ - 3 : ℕ) : ℝ) - 1 = _
      linarith only [h1]
    rw [hns0r, ← hρ'_iso, ← hy₁_def, ← hy₃_def] at heq
    have hden : ρ' - ((n : ℝ) - 2 * (δ : ℝ) + (k : ℝ) - 4) ≠ 0 := by
      have hδ_r : (0 : ℝ) ≤ (δ : ℝ) := Nat.cast_nonneg _
      linarith only [hρ'_gt, hδ_r]
    rw [eq_div_iff hden]
    linarith only [heq]
  have hy₄_eq : y₄ = (δ : ℝ) * y₁ / (ρ' - 2) := by
    have heq := perron_joinCliqueUnion_eq_right (s := δ) (ns := nsδ) (by omega) (i := 1)
      (by change 1 ≤ 3; omega)
    have hns1r : (nsδ 1 : ℝ) - 1 = 2 := by change ((3 : ℕ) : ℝ) - 1 = 2; norm_num
    rw [hns1r, ← hρ'_iso, ← hy₁_def, ← hy₄_def] at heq
    rw [eq_div_iff (by linarith only [hρ'_gt_2] : ρ' - 2 ≠ 0)]
    linarith only [heq]
  have hray_diff : (ρ' - ρ) * (y ⬝ᵥ x) =
      ∑ u, ∑ v, y u * (G'.adjMatrix ℝ u v - G.adjMatrix ℝ u v) * x v := by
    have h := case1_rayleigh_diff hconn_G hconn_G' hnt
    dsimp only at h
    rw [← hx_def, ← hy_def, ← hρ_def, ← hρ'_def] at h
    exact h
  have hy_val : ∀ v, y v = match case1Part δ k s v with
      | none => y₁
      | some ⟨0, _⟩ => y₃
      | some ⟨1, _⟩ => y₄
      | some ⟨_ + 2, _⟩ => y₂ := fun v ↦ by
    rw [hy_def, hy₁_def, hy₂_def, hy₃_def, hy₄_def]
    exact case1_perron_y_val hk hδ hs hn_s v
  have hx_inl : ∀ u : Fin s, x (.inl u) = x₁ := fun u ↦ by
    rw [hx_def, hx₁_def]; exact perronVec_joinCliqueUnion_inl (by omega) ns u
  have hx_0 : ∀ a : Fin (ns 0), x (.inr ⟨0, a⟩) = x₃ := fun a ↦ by
    rw [hx_def, hx₃_def]; exact perronVec_joinCliqueUnion_inr (by omega) ns 0 a
  have hx_1 : ∀ a : Fin (ns 1), x (.inr ⟨1, a⟩) = x₄ := fun a ↦ by
    rw [hx_def, hx₄_def]; exact perronVec_joinCliqueUnion_inr (by omega) ns 1 a
  have hx_tail : ∀ (j : Fin (s - k)) (a : Fin (ns j.succ.succ)),
      x (.inr ⟨j.succ.succ, a⟩) = x₂ := fun j a ↦ by
    rw [hx_def, perronVec_joinCliqueUnion_inr (by omega) ns j.succ.succ a,
      perronRightVal_triangleProfile_succ_succ (by omega : 1 ≤ s)
        (by linarith only [hρ_def, hρ_gt_2] : 0 < G.adjSpectralRadius) j₀ j, ← hx₂_def]
  have hsum_diff := case1_sum_diff hδ hs x y x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄
    hx_inl hx_0 hx_1 hx_tail hy_val
  have halg := case1_spectral_alg
    (show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk)
    (show (k : ℝ) + 1 ≤ (δ : ℝ) by exact_mod_cast hδ)
    (show (δ : ℝ) + 1 ≤ (s : ℝ) by exact_mod_cast hs)
    (show 2 * (s : ℝ) + 6 ≤ (n : ℝ) + (k : ℝ) by exact_mod_cast hn_s)
    (show 8 * (δ : ℝ) + 20 ≤ (n : ℝ) + 5 * (k : ℝ) by exact_mod_cast hn_δ)
    hρ_lt hρ'_gt hle
  have hcast_sδ : ((s - δ : ℕ) : ℝ) = (s : ℝ) - (δ : ℝ) := nat_cast_sub_real (by omega)
  have hcast_a : ((n + k - 2 * s - 3 : ℕ) : ℝ) = (n : ℝ) - 2 * (s : ℝ) + (k : ℝ) - 3 := by
    rw [nat_cast_sub_real (by omega : 3 ≤ n + k - 2 * s),
      nat_cast_sub_real (by omega : 2 * s ≤ n + k)]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hcast_sδ1 : ((s - δ - 1 : ℕ) : ℝ) = (s : ℝ) - (δ : ℝ) - 1 := by
    rw [nat_cast_sub_real (by omega : 1 ≤ s - δ), nat_cast_sub_real (by omega : δ ≤ s)]
    simp only [Nat.cast_one]
  have hcast_δk : ((δ - k : ℕ) : ℝ) = (δ : ℝ) - (k : ℝ) := nat_cast_sub_real (by omega)
  rw [hcast_sδ, hcast_a, hcast_sδ1, hcast_δk, hx₂_eq, hx₃_eq, hx₄_eq, hy₂_eq, hy₃_eq, hy₄_eq]
    at hsum_diff
  have hfac : (ρ' - ρ) * (y ⬝ᵥ x) =
      (x₁ * y₁) *
        (((s : ℝ) - (δ : ℝ)) *
          (((n : ℝ) - 2 * (s : ℝ) + (k : ℝ) - 3) *
              ((s : ℝ) / ρ + (s : ℝ) / (ρ - ((n : ℝ) - 2 * (s : ℝ) + (k : ℝ) - 4))) *
              ((δ : ℝ) / (ρ' - ((n : ℝ) - 2 * (δ : ℝ) + (k : ℝ) - 4))) +
            ((s : ℝ) - (δ : ℝ) - 1) * ((s : ℝ) / ρ) *
              ((δ : ℝ) / (ρ' - ((n : ℝ) - 2 * (δ : ℝ) + (k : ℝ) - 4))) -
            ((δ : ℝ) - (k : ℝ)) *
              ((δ : ℝ) / ρ' + ((s : ℝ) / ρ) *
                ((δ : ℝ) / (ρ' - ((n : ℝ) - 2 * (δ : ℝ) + (k : ℝ) - 4)))) -
            3 * ((δ : ℝ) / (ρ' - 2) + ((s : ℝ) / (ρ - 2)) *
              ((δ : ℝ) / (ρ' - ((n : ℝ) - 2 * (δ : ℝ) + (k : ℝ) - 4)))))) := by
    rw [hray_diff, hsum_diff]
    ring
  have hprod_pos : 0 < (ρ' - ρ) * (y ⬝ᵥ x) := by
    rw [hfac]
    exact mul_pos (mul_pos hx₁_pos hy₁_pos) halg
  exact absurd (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) hyx_pos.le)
    (not_le_of_gt hprod_pos)

end SpectralCase1

end Papers.arxiv_2605_27173

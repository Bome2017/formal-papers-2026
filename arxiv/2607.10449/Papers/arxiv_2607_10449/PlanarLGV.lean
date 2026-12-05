module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcus Schönfelder, "The 1/3-phenomenon of
   placement probabilities of tilings in the semiregular hexagon", arXiv:2607.10449 (v2),
   https://arxiv.org/abs/2607.10449v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Papers.arxiv_2607_10449.HolonomicRecurrence
public import Papers.arxiv_2607_10449.PlacementSymmetry

import PaperLib.Combinatorics.Enumerative.CylindricPartition.LatticePath
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Planar Lindström--Gessel--Viennot Correlation Formula for Hexagon Lozenge Tilings

Establishes the planar LGV determinant and single-edge East-step adjugate correlation formula for
horizontal lozenge placement probabilities in the semiregular hexagon $H_{a,b,c}$ under standard
Lean axioms:

1. Sign-reversing tail-swapping involution on vertex-intersecting tuples of East--North lattice
   paths with arbitrary swap-additive step weights.
2. Canonical bijection between `BoxPlanePartition a b c` and pairwise vertex-disjoint path tuples
   from $A_k = (k + 1, -c - k)$ to $E_k = (b + k + 1, -k)$, mapping horizontal lozenges at $(x, y)$
   to East steps $(x, -y) \to (x + 1, -y)$.
3. Adjugate bilinear formula `hexHorizProb_eq_adjugate_bilinear` expressing
   `hexHorizProb a b c x y` inside the band $1 - c \le x - y \le b$ via the binomial path matrix
   `hexLGVMatrix a b c`.

## Main declarations

- `Papers.arxiv_2607_10449.hexLGVMatrix`: the $a \times a$ binomial path-count matrix
  $M^0_{k, l} = \binom{b + c}{b + l - k}$.
- `Papers.arxiv_2607_10449.det_hexLGVMatrix`: $\det M^0 = |\mathcal{T}(H_{a,b,c})|$.
- `Papers.arxiv_2607_10449.det_hexLGVMatrix_ne_zero`: $\det M^0 \ne 0$.
- `Papers.arxiv_2607_10449.hexHorizProb_eq_adjugate_bilinear`: one-edge LGV correlation formula
  for `hexHorizProb a b c x y`.

## Source correspondence

Source file: `main.tex` (`arXiv:2607.10449v2`), Theorem 3.2
(`\label{fischer}`, lines 323--330, lattice-path determinant and adjugate correlation layer).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2607_10449

open PaperLib.CylindricPartition Finset Matrix

/-! ### Unweighted Lattice Path Enumeration and Single-Edge East-Step Correlation -/

private theorem card_latticePath_eq_choose {A E : ℤ × ℤ} (hx : A.1 ≤ E.1) (hy : A.2 ≤ E.2) :
    (Fintype.card (LatticePath A E) : ℚ) =
      (Nat.choose ((E.1 - A.1 + (E.2 - A.2)).toNat) (E.1 - A.1).toNat : ℚ) := by
  have h := LatticePath.sum_zpow_eastHeightSum_eq_qBinom (K := ℚ) (q := 1) one_ne_zero hx hy
  simpa [QAnalogue.qBinom_one_left] using h

private theorem card_latticePath_eq_intBinom_of_sum_nonneg {A E : ℤ × ℤ}
    (hsum : 0 ≤ E.1 - A.1 + (E.2 - A.2)) :
    (Fintype.card (LatticePath A E) : ℚ) = intBinom (E.1 - A.1 + (E.2 - A.2)) (E.1 - A.1) := by
  by_cases hx : A.1 ≤ E.1
  · by_cases hy : A.2 ≤ E.2
    · rw [card_latticePath_eq_choose hx hy, ← intBinom_natCast]
      congr 1 <;> omega
    · have : IsEmpty (LatticePath A E) := LatticePath.isEmpty_of_not_le fun h ↦ hy h.2
      rw [Fintype.card_eq_zero, Nat.cast_zero, intBinom_eq_zero_of_nonneg_of_lt hsum (by omega)]
  · have : IsEmpty (LatticePath A E) := LatticePath.isEmpty_of_not_le fun h ↦ hx h.1
    rw [Fintype.card_eq_zero, Nat.cast_zero, intBinom_of_neg (by omega)]

/-- Count of East (`false`) steps starting at `(x₀, y₀)` along step sequence `s` from `A`. -/
private def eastStepCount (x₀ y₀ : ℤ) : ℤ × ℤ → List Bool → ℕ
  | _, [] => 0
  | A, false :: s => (if A = (x₀, y₀) then 1 else 0) + eastStepCount x₀ y₀ (A.1 + 1, A.2) s
  | A, true :: s => eastStepCount x₀ y₀ (A.1, A.2 + 1) s

private theorem eastStepCount_append (x₀ y₀ : ℤ) (A : ℤ × ℤ) (s₁ s₂ : List Bool) :
    eastStepCount x₀ y₀ A (s₁ ++ s₂) =
      eastStepCount x₀ y₀ A s₁ + eastStepCount x₀ y₀ (endPoint A s₁) s₂ := by
  induction s₁ generalizing A with
  | nil => simp [eastStepCount]
  | cons b s₁ ih => cases b <;> simp [eastStepCount, ih, Nat.add_assoc]

private theorem eastStepCount_eq_zero_of_lt {x₀ y₀ : ℤ} {A : ℤ × ℤ} (h : x₀ < A.1)
    (s : List Bool) : eastStepCount x₀ y₀ A s = 0 := by
  induction s generalizing A with
  | nil => rfl
  | cons b s ih =>
    cases b
    · have hne : A ≠ (x₀, y₀) := fun heq ↦ by rw [heq] at h; exact lt_irrefl _ h
      simp [eastStepCount, hne, ih (A := (A.1 + 1, A.2)) (by omega)]
    · exact ih h

/-- Predicate that step list `s` from `A` takes its `(x₀ - A.1)`-th East step at height `y₀`. -/
private def HasEastAt (x₀ y₀ : ℤ) (A : ℤ × ℤ) (s : List Bool) : Prop :=
  ∃ h : A.1 ≤ x₀ ∧ x₀ < A.1 + (s.count false : ℤ),
    (eastHeights A.2 s)[(x₀ - A.1).toNat]'(by rw [eastHeights_length]; omega) = y₀

private noncomputable instance decidableHasEastAt (x₀ y₀ : ℤ) (A : ℤ × ℤ) (s : List Bool) :
    Decidable (HasEastAt x₀ y₀ A s) :=
  Classical.propDecidable _

private theorem eastStepCount_eq_ite_hasEastAt (x₀ y₀ : ℤ) (A : ℤ × ℤ) (s : List Bool) :
    eastStepCount x₀ y₀ A s = if HasEastAt x₀ y₀ A s then 1 else 0 := by
  induction s generalizing A with
  | nil =>
    have hnot : ¬ HasEastAt x₀ y₀ A [] := fun ⟨h, _⟩ ↦ by simp at h; omega
    rw [ite_eq_right hnot, eastStepCount]
  | cons b s ih =>
    cases b
    · rcases lt_trichotomy x₀ A.1 with hlt | rfl | hgt
      · have hne : A ≠ (x₀, y₀) := fun heq ↦ by rw [heq] at hlt; exact lt_irrefl _ hlt
        have hnot : ¬ HasEastAt x₀ y₀ A (false :: s) := fun ⟨h, _⟩ ↦ by omega
        rw [ite_eq_right hnot, eastStepCount, ite_eq_right hne,
          eastStepCount_eq_zero_of_lt (A := (A.1 + 1, A.2)) (by omega)]
      · rw [eastStepCount, eastStepCount_eq_zero_of_lt (A := (A.1 + 1, A.2)) (by omega),
          Nat.add_zero]
        have hiff : HasEastAt A.1 y₀ A (false :: s) ↔ A = (A.1, y₀) := by
          unfold HasEastAt
          simp only [List.count_cons_self, eastHeights_cons_false, sub_self, Int.toNat_zero,
            List.getElem_cons_zero]
          exact ⟨fun ⟨_, hy⟩ ↦ Prod.ext rfl hy,
            fun heq ↦ ⟨⟨le_rfl, by omega⟩, congrArg Prod.snd heq⟩⟩
        by_cases hA : A = (A.1, y₀)
        · rw [ite_eq_left hA, ite_eq_left (hiff.mpr hA)]
        · rw [ite_eq_right hA, ite_eq_right (mt hiff.mp hA)]
      · have hne : A ≠ (x₀, y₀) := fun heq ↦ by rw [heq] at hgt; exact lt_irrefl _ hgt
        rw [eastStepCount, ite_eq_right hne, Nat.zero_add, ih (A.1 + 1, A.2)]
        have hiff : HasEastAt x₀ y₀ (A.1 + 1, A.2) s ↔ HasEastAt x₀ y₀ A (false :: s) := by
          unfold HasEastAt
          simp only [List.count_cons_self, eastHeights_cons_false]
          refine ⟨fun ⟨h, hy⟩ ↦ ⟨⟨by omega, by omega⟩, ?_⟩,
            fun ⟨h, hy⟩ ↦ ⟨⟨by omega, by omega⟩, ?_⟩⟩
          · have hidx : (x₀ - A.1).toNat = (x₀ - (A.1 + 1)).toNat + 1 := by omega
            simpa [hidx] using hy
          · have hidx : (x₀ - A.1).toNat = (x₀ - (A.1 + 1)).toNat + 1 := by omega
            simpa [hidx] using hy
        by_cases hE : HasEastAt x₀ y₀ (A.1 + 1, A.2) s
        · rw [ite_eq_left hE, ite_eq_left (hiff.mp hE)]
        · rw [ite_eq_right hE, ite_eq_right (mt hiff.mpr hE)]
    · rw [eastStepCount, ih (A.1, A.2 + 1)]
      have hiff : HasEastAt x₀ y₀ (A.1, A.2 + 1) s ↔ HasEastAt x₀ y₀ A (true :: s) := by
        unfold HasEastAt
        simp [List.count_cons_of_ne (by decide : true ≠ false)]
      by_cases hE : HasEastAt x₀ y₀ (A.1, A.2 + 1) s
      · rw [ite_eq_left hE, ite_eq_left (hiff.mp hE)]
      · rw [ite_eq_right hE, ite_eq_right (mt hiff.mpr hE)]

private theorem hasEastAt_path_iff {A E : ℤ × ℤ} (P : LatticePath A E) (x₀ y₀ : ℤ) :
    HasEastAt x₀ y₀ A P.steps ↔
      ∃ h : A.1 ≤ x₀ ∧ x₀ < E.1, P.eastHeight ⟨(x₀ - A.1).toNat, by omega⟩ = y₀ := by
  unfold HasEastAt
  have hcf := P.count_false
  exact ⟨fun ⟨h, hy⟩ ↦ ⟨⟨h.1, by omega⟩, hy⟩, fun ⟨h, hy⟩ ↦ ⟨⟨h.1, by omega⟩, hy⟩⟩

private def splitMonoEquiv (d₁ d₂ : ℕ) (yA y₀ yE : ℤ) (hy1 : yA ≤ y₀) (hy2 : y₀ ≤ yE) :
    {f : {f : Fin (d₁ + 1 + d₂) → ℤ // Monotone f ∧ ∀ t, yA ≤ f t ∧ f t ≤ yE} //
      f.1 ⟨d₁, by omega⟩ = y₀} ≃
    {f₁ : Fin d₁ → ℤ // Monotone f₁ ∧ ∀ t, yA ≤ f₁ t ∧ f₁ t ≤ y₀} ×
      {f₂ : Fin d₂ → ℤ // Monotone f₂ ∧ ∀ t, y₀ ≤ f₂ t ∧ f₂ t ≤ yE} where
  toFun := fun ⟨f, hf₀⟩ ↦
    (⟨fun t ↦ f.1 ⟨t.val, by omega⟩,
      fun a b hab ↦ f.2.1 (by simp only [Fin.mk_le_mk]; exact hab),
      fun t ↦ ⟨(f.2.2 _).1, (f.2.1 (by simp only [Fin.mk_le_mk]; omega)).trans_eq hf₀⟩⟩,
     ⟨fun t ↦ f.1 ⟨d₁ + 1 + t.val, by omega⟩,
      fun a b hab ↦ f.2.1 (by simp only [Fin.mk_le_mk]; omega),
      fun t ↦ ⟨hf₀.symm.trans_le (f.2.1 (by simp only [Fin.mk_le_mk]; omega)), (f.2.2 _).2⟩⟩)
  invFun := fun ⟨f₁, f₂⟩ ↦
    let g : Fin (d₁ + 1 + d₂) → ℤ := fun t ↦
      if ht : t.val < d₁ then f₁.1 ⟨t.val, ht⟩
      else if ht2 : t.val = d₁ then y₀
      else f₂.1 ⟨t.val - d₁ - 1, by have := t.isLt; omega⟩
    ⟨⟨g, fun a b hab ↦ by
        change a.val ≤ b.val at hab; dsimp only [g]
        split_ifs with ha1 ha2 hb1 hb2 hb3 hb4
        · exact f₁.2.1 (by simp only [Fin.mk_le_mk]; exact hab)
        · exact (f₁.2.2 _).2
        · exact le_trans (f₁.2.2 _).2 (f₂.2.2 _).1
        · omega
        · exact le_rfl
        · exact (f₂.2.2 _).1
        · omega
        · omega
        · exact f₂.2.1 (by simp only [Fin.mk_le_mk]; omega),
      fun t ↦ by
        dsimp only [g]; split_ifs with h1 h2
        · exact ⟨(f₁.2.2 _).1, le_trans (f₁.2.2 _).2 hy2⟩
        · exact ⟨hy1, hy2⟩
        · exact ⟨le_trans hy1 (f₂.2.2 _).1, (f₂.2.2 _).2⟩⟩,
      by dsimp only [g]; simp⟩
  left_inv := fun ⟨f, hf₀⟩ ↦ by
    apply Subtype.ext; apply Subtype.ext; funext t; dsimp only
    split_ifs with h1 h2
    · rfl
    · exact hf₀.symm.trans (congrArg f.1 (Fin.ext (by dsimp only; exact h2.symm)))
    · exact congrArg f.1 (Fin.ext (by dsimp only; omega))
  right_inv := fun ⟨f₁, f₂⟩ ↦ by
    apply Prod.ext <;> apply Subtype.ext <;> funext t <;> dsimp only
    · rw [dite_eq_left t.isLt]
    · rw [dite_eq_right (by omega), dite_eq_right (by omega)]
      exact congrArg f₂.1 (Fin.ext (by dsimp only; omega))

private theorem sum_eastStepCount_eq_mul_card (A E : ℤ × ℤ) (x₀ y₀ : ℤ) :
    ∑ P : LatticePath A E, (eastStepCount x₀ y₀ A P.steps : ℚ) =
      (Fintype.card (LatticePath A (x₀, y₀)) : ℚ) *
        (Fintype.card (LatticePath (x₀ + 1, y₀) E) : ℚ) := by
  classical
  by_cases hdom : A.1 ≤ x₀ ∧ x₀ < E.1 ∧ A.2 ≤ y₀ ∧ y₀ ≤ E.2
  · rcases hdom with ⟨hx1, hx2, hy1, hy2⟩
    have hsum : ∑ P : LatticePath A E, (eastStepCount x₀ y₀ A P.steps : ℚ) =
        (Fintype.card {P : LatticePath A E // HasEastAt x₀ y₀ A P.steps} : ℚ) := by
      simp_rw [eastStepCount_eq_ite_hasEastAt, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      rw [sum_boole, Fintype.card_subtype]
    rw [hsum, ← Nat.cast_mul, ← Fintype.card_prod]
    congr 1; apply Fintype.card_congr
    let d₁ := (x₀ - A.1).toNat
    let d₂ := (E.1 - (x₀ + 1)).toNat
    have hd_eq : (E.1 - A.1).toNat = d₁ + 1 + d₂ := by dsimp [d₁, d₂]; omega
    let eAE := LatticePath.equivMonotone (A := A) (E := E) (by omega) (by omega)
    let e1 := LatticePath.equivMonotone (A := A) (E := (x₀, y₀)) hx1 hy1
    let e2 := LatticePath.equivMonotone (A := (x₀ + 1, y₀)) (E := E) (by omega) hy2
    let eSub : {P : LatticePath A E // HasEastAt x₀ y₀ A P.steps} ≃
        {f : {f : Fin (d₁ + 1 + d₂) → ℤ // Monotone f ∧ ∀ t, A.2 ≤ f t ∧ f t ≤ E.2} //
          f.1 ⟨d₁, by omega⟩ = y₀} :=
      { toFun := fun ⟨P, hP⟩ ↦
          ⟨⟨fun t ↦ (eAE P).1 (Fin.cast hd_eq.symm t),
            fun a b hab ↦ (eAE P).2.1 (by simpa using hab),
            fun t ↦ (eAE P).2.2 _⟩, by
            obtain ⟨_, hy⟩ := (hasEastAt_path_iff P x₀ y₀).mp hP
            exact hy⟩
        invFun := fun ⟨f, hf₀⟩ ↦
          ⟨eAE.symm ⟨fun t ↦ f.1 (Fin.cast hd_eq t),
            fun a b hab ↦ f.2.1 (by simpa using hab),
            fun t ↦ f.2.2 _⟩,
            (hasEastAt_path_iff _ x₀ y₀).mpr ⟨⟨hx1, hx2⟩, by
              change (eAE (eAE.symm _)).1 _ = y₀
              rw [eAE.apply_symm_apply]; exact hf₀⟩⟩
        left_inv := fun ⟨P, _⟩ ↦ by
          apply Subtype.ext; apply eAE.injective; rw [eAE.apply_symm_apply]
          apply Subtype.ext; funext t; rfl
        right_inv := fun ⟨f, _⟩ ↦ by
          apply Subtype.ext; apply Subtype.ext; dsimp only
          rw [eAE.apply_symm_apply]; rfl }
    exact eSub.trans
      ((splitMonoEquiv d₁ d₂ A.2 y₀ E.2 hy1 hy2).trans (Equiv.prodCongr e1.symm e2.symm))
  · have lhs0 : ∑ P : LatticePath A E, (eastStepCount x₀ y₀ A P.steps : ℚ) = 0 :=
      sum_eq_zero fun P _ ↦ by
        rw [eastStepCount_eq_ite_hasEastAt, ite_eq_right, Nat.cast_zero]
        intro hP
        obtain ⟨⟨hx1, hx2⟩, hy⟩ := (hasEastAt_path_iff P x₀ y₀).mp hP
        have hb := P.eastHeight_bounds ⟨(x₀ - A.1).toNat, by omega⟩
        rw [hy] at hb; exact hdom ⟨hx1, hx2, hb.1, hb.2⟩
    have rhs0 : (Fintype.card (LatticePath A (x₀, y₀)) : ℚ) *
        (Fintype.card (LatticePath (x₀ + 1, y₀) E) : ℚ) = 0 := by
      by_cases h1 : A.1 ≤ x₀ ∧ A.2 ≤ y₀
      · have h2 : ¬ (x₀ + 1 ≤ E.1 ∧ y₀ ≤ E.2) := fun ⟨ge1, ge2⟩ ↦
          hdom ⟨h1.1, by omega, h1.2, ge2⟩
        have : IsEmpty (LatticePath (x₀ + 1, y₀) E) := LatticePath.isEmpty_of_not_le h2
        simp
      · have : IsEmpty (LatticePath A (x₀, y₀)) := LatticePath.isEmpty_of_not_le h1
        simp
    rw [lhs0, rhs0]

/-! ### Planar LGV Sign-Reversing Tail-Swap Involution -/

private abbrev PlanarConfig {a : ℕ} (A E : Fin a → ℤ × ℤ) :=
  (σ : Equiv.Perm (Fin a)) × (∀ i : Fin a, LatticePath (A i) (E (σ i)))

private def collisionVerts {a : ℕ} {A E : Fin a → ℤ × ℤ} (cfg : PlanarConfig A E) :
    Finset (ℤ × ℤ) :=
  (univ.biUnion fun i ↦ (cfg.2 i).vertices).filter fun p ↦
    2 ≤ (univ.filter fun i : Fin a ↦ p ∈ (cfg.2 i).vertices).card

private def PairwiseDisjointVerts {a : ℕ} {A E : Fin a → ℤ × ℤ}
    (P : ∀ i : Fin a, LatticePath (A i) (E i)) : Prop :=
  ∀ i j : Fin a, i ≠ j → ∀ p ∈ (P i).vertices, p ∉ (P j).vertices

private noncomputable instance decidablePairwiseDisjointVerts {a : ℕ} {A E : Fin a → ℤ × ℤ}
    (P : ∀ i : Fin a, LatticePath (A i) (E i)) : Decidable (PairwiseDisjointVerts P) :=
  Classical.propDecidable _

private theorem collisionVerts_eq_empty_iff {a : ℕ} {A E : Fin a → ℤ × ℤ}
    (cfg : PlanarConfig A E) :
    collisionVerts cfg = ∅ ↔
      ∀ i j : Fin a, i ≠ j → ∀ p ∈ (cfg.2 i).vertices, p ∉ (cfg.2 j).vertices := by
  simp only [collisionVerts, eq_empty_iff_forall_notMem, mem_filter, mem_biUnion, mem_univ,
    true_and, not_and, not_le]
  refine ⟨fun h i j hij p hpi hpj ↦ ?_, fun h p ⟨i, hi⟩ ↦ ?_⟩
  · have hlt := h p ⟨i, hpi⟩
    have hle := card_le_card (s := ({i, j} : Finset (Fin a)))
      (t := univ.filter fun r : Fin a ↦ p ∈ (cfg.2 r).vertices) fun r hr ↦ by
        simp only [mem_insert, mem_singleton] at hr
        simp only [mem_filter, mem_univ, true_and]
        rcases hr with rfl | rfl <;> assumption
    rw [card_pair hij] at hle; omega
  · by_contra hge; push Not at hge
    obtain ⟨r₁, hr₁, r₂, hr₂, hne⟩ := one_lt_card.mp (by omega :
      1 < (univ.filter fun r : Fin a ↦ p ∈ (cfg.2 r).vertices).card)
    simp only [mem_filter, mem_univ, true_and] at hr₁ hr₂
    exact h r₁ r₂ hne p hr₁ hr₂

private def toLexKey (p : ℤ × ℤ) : ℤ ×ₗ ℤ := toLex (p.1 + p.2, p.1)
private def ofLexKey (k : ℤ ×ₗ ℤ) : ℤ × ℤ := ((ofLex k).2, (ofLex k).1 - (ofLex k).2)

private theorem ofLexKey_toLexKey (p : ℤ × ℤ) : ofLexKey (toLexKey p) = p := by
  ext <;> simp [toLexKey, ofLexKey]

private theorem toLexKey_ofLexKey (k : ℤ ×ₗ ℤ) : toLexKey (ofLexKey k) = k := by
  change toLex ((ofLex k).2 + ((ofLex k).1 - (ofLex k).2), (ofLex k).2) = k
  have h : ((ofLex k).2 + ((ofLex k).1 - (ofLex k).2), (ofLex k).2) = ofLex k :=
    Prod.ext (by omega) rfl
  rw [h, toLex_ofLex]

private theorem vertex_at_sum {A₀ E₀ : ℤ × ℤ} (P : LatticePath A₀ E₀) {p : ℤ × ℤ}
    (hp : p ∈ P.vertices) :
    let t := (p.1 + p.2 - (A₀.1 + A₀.2)).toNat
    t ≤ P.steps.length ∧ P.vertex t = p := by
  obtain ⟨t₀, ht₀, rfl⟩ := P.mem_vertices.mp hp
  have hsum := P.vertex_fst_add_snd ht₀
  have heq : ((P.vertex t₀).1 + (P.vertex t₀).2 - (A₀.1 + A₀.2)).toNat = t₀ := by omega
  dsimp only; rw [heq]; exact ⟨ht₀, rfl⟩

private def minColVert {a : ℕ} {A E : Fin a → ℤ × ℤ} (cfg : PlanarConfig A E)
    (hne : (collisionVerts cfg).Nonempty) : ℤ × ℤ :=
  ofLexKey (((collisionVerts cfg).image toLexKey).min' (hne.image toLexKey))

private theorem minColVert_mem {a : ℕ} {A E : Fin a → ℤ × ℤ} (cfg : PlanarConfig A E)
    (hne : (collisionVerts cfg).Nonempty) : minColVert cfg hne ∈ collisionVerts cfg := by
  obtain ⟨q, hq, hqk⟩ := mem_image.mp (min'_mem ((collisionVerts cfg).image toLexKey) _)
  have hp : minColVert cfg hne = q := by rw [minColVert, ← hqk, ofLexKey_toLexKey]
  rwa [hp]

private theorem minColVert_le {a : ℕ} {A E : Fin a → ℤ × ℤ} (cfg : PlanarConfig A E)
    (hne : (collisionVerts cfg).Nonempty) {q : ℤ × ℤ} (hq : q ∈ collisionVerts cfg) :
    toLexKey (minColVert cfg hne) ≤ toLexKey q := by
  rw [minColVert, toLexKey_ofLexKey]
  exact min'_le _ _ (mem_image_of_mem toLexKey hq)

private def colIndices {a : ℕ} {A E : Fin a → ℤ × ℤ} (cfg : PlanarConfig A E) (p : ℤ × ℤ) :
    Finset (Fin a) :=
  univ.filter fun i : Fin a ↦ p ∈ (cfg.2 i).vertices

private theorem two_le_card_colIndices {a : ℕ} {A E : Fin a → ℤ × ℤ} (cfg : PlanarConfig A E)
    (hne : (collisionVerts cfg).Nonempty) :
    2 ≤ (colIndices cfg (minColVert cfg hne)).card :=
  (mem_filter.mp (minColVert_mem cfg hne)).2

private def swapIdx1 {a : ℕ} {A E : Fin a → ℤ × ℤ} (cfg : PlanarConfig A E)
    (hne : (collisionVerts cfg).Nonempty) : Fin a :=
  (colIndices cfg (minColVert cfg hne)).min'
    (card_pos.mp (by have := two_le_card_colIndices cfg hne; omega))

private def swapIdx2 {a : ℕ} {A E : Fin a → ℤ × ℤ} (cfg : PlanarConfig A E)
    (hne : (collisionVerts cfg).Nonempty) : Fin a :=
  ((colIndices cfg (minColVert cfg hne)).erase (swapIdx1 cfg hne)).min' (by
    dsimp only [swapIdx1]
    rw [← card_pos, card_erase_of_mem (min'_mem _ _)]
    have := two_le_card_colIndices cfg hne; omega)

private theorem swapIdx1_mem_vertices {a : ℕ} {A E : Fin a → ℤ × ℤ} (cfg : PlanarConfig A E)
    (hne : (collisionVerts cfg).Nonempty) :
    minColVert cfg hne ∈ (cfg.2 (swapIdx1 cfg hne)).vertices :=
  (mem_filter.mp (min'_mem (colIndices cfg (minColVert cfg hne)) _)).2

private theorem swapIdx2_mem_vertices {a : ℕ} {A E : Fin a → ℤ × ℤ} (cfg : PlanarConfig A E)
    (hne : (collisionVerts cfg).Nonempty) :
    minColVert cfg hne ∈ (cfg.2 (swapIdx2 cfg hne)).vertices := by
  have hmem : swapIdx2 cfg hne ∈ colIndices cfg (minColVert cfg hne) :=
    mem_of_mem_erase (min'_mem _ _)
  exact (mem_filter.mp hmem).2

private theorem swapIdx1_ne_swapIdx2 {a : ℕ} {A E : Fin a → ℤ × ℤ} (cfg : PlanarConfig A E)
    (hne : (collisionVerts cfg).Nonempty) :
    swapIdx1 cfg hne ≠ swapIdx2 cfg hne :=
  (mem_erase.mp (min'_mem _ _)).1.symm

private noncomputable def swapPlanarCfg {a : ℕ} {A E : Fin a → ℤ × ℤ}
    (cfg : PlanarConfig A E) : PlanarConfig A E :=
  if hne : (collisionVerts cfg).Nonempty then
    let p₀ := minColVert cfg hne
    let i₁ := swapIdx1 cfg hne
    let i₂ := swapIdx2 cfg hne
    let t₁ := (p₀.1 + p₀.2 - ((A i₁).1 + (A i₁).2)).toNat
    let t₂ := (p₀.1 + p₀.2 - ((A i₂).1 + (A i₂).2)).toNat
    have hv₁ := vertex_at_sum (cfg.2 i₁) (swapIdx1_mem_vertices cfg hne)
    have hv₂ := vertex_at_sum (cfg.2 i₂) (swapIdx2_mem_vertices cfg hne)
    ⟨cfg.1 * Equiv.swap i₁ i₂, fun i ↦
      if h1 : i = i₁ then
        ⟨(cfg.2 i₁).steps.take t₁ ++ (cfg.2 i₂).steps.drop t₂, by
          rw [h1, endPoint_append, ← LatticePath.vertex_def, hv₁.2, ← hv₂.2,
            LatticePath.vertex_def, ← endPoint_append, List.take_append_drop,
            (cfg.2 i₂).endPoint_eq, Equiv.Perm.mul_apply, Equiv.swap_apply_left]⟩
      else if h2 : i = i₂ then
        ⟨(cfg.2 i₂).steps.take t₂ ++ (cfg.2 i₁).steps.drop t₁, by
          rw [h2, endPoint_append, ← LatticePath.vertex_def, hv₂.2, ← hv₁.2,
            LatticePath.vertex_def, ← endPoint_append, List.take_append_drop,
            (cfg.2 i₁).endPoint_eq, Equiv.Perm.mul_apply, Equiv.swap_apply_right]⟩
      else
        ⟨(cfg.2 i).steps, by
          rw [(cfg.2 i).endPoint_eq, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]⟩⟩
  else cfg

private theorem swapPlanarCfg_fst {a : ℕ} {A E : Fin a → ℤ × ℤ} (cfg : PlanarConfig A E)
    (hne : (collisionVerts cfg).Nonempty) :
    (swapPlanarCfg cfg).1 = cfg.1 * Equiv.swap (swapIdx1 cfg hne) (swapIdx2 cfg hne) := by
  unfold swapPlanarCfg; rw [dite_eq_left hne]

private theorem swapPlanarCfg_steps {a : ℕ} {A E : Fin a → ℤ × ℤ} (cfg : PlanarConfig A E)
    (hne : (collisionVerts cfg).Nonempty) (i : Fin a) :
    let p₀ := minColVert cfg hne
    let i₁ := swapIdx1 cfg hne
    let i₂ := swapIdx2 cfg hne
    let t₁ := (p₀.1 + p₀.2 - ((A i₁).1 + (A i₁).2)).toNat
    let t₂ := (p₀.1 + p₀.2 - ((A i₂).1 + (A i₂).2)).toNat
    ((swapPlanarCfg cfg).2 i).steps =
      if i = i₁ then (cfg.2 i₁).steps.take t₁ ++ (cfg.2 i₂).steps.drop t₂
      else if i = i₂ then (cfg.2 i₂).steps.take t₂ ++ (cfg.2 i₁).steps.drop t₁
      else (cfg.2 i).steps := by
  dsimp only
  unfold swapPlanarCfg; rw [dite_eq_left hne]; dsimp only
  by_cases h1 : i = swapIdx1 cfg hne
  · rw [dite_eq_left h1, ite_eq_left h1]
  · rw [dite_eq_right h1, ite_eq_right h1]
    by_cases h2 : i = swapIdx2 cfg hne
    · rw [dite_eq_left h2, ite_eq_left h2]
    · rw [dite_eq_right h2, ite_eq_right h2]

private theorem swap_Steps_mem_le {A₁ E₁ A₂ E₂ E₂' : ℤ × ℤ} (P₁ : LatticePath A₁ E₁)
    (P₂ : LatticePath A₂ E₂) {t₁ t₂ : ℕ} {p₀ : ℤ × ℤ}
    (ht₁ : t₁ ≤ P₁.steps.length) (hv₁ : P₁.vertex t₁ = p₀)
    (ht₂ : t₂ ≤ P₂.steps.length) (hv₂ : P₂.vertex t₂ = p₀)
    (Q : LatticePath A₁ E₂') (hQ : Q.steps = P₁.steps.take t₁ ++ P₂.steps.drop t₂)
    {q : ℤ × ℤ} (hq : toLexKey q ≤ toLexKey p₀) :
    q ∈ Q.vertices ↔ q ∈ P₁.vertices := by
  have hE : E₂' = E₂ := by
    rw [← Q.endPoint_eq, hQ, endPoint_append, ← LatticePath.vertex_def, hv₁, ← hv₂,
      LatticePath.vertex_def, ← endPoint_append, List.take_append_drop, P₂.endPoint_eq]
  subst E₂'
  have hQ_eq : Q = (P₁.head t₁).append ⟨P₂.steps.drop t₂, by
      rw [hv₁, ← hv₂]; exact (P₂.tail t₂).endPoint_eq⟩ := LatticePath.ext hQ
  rw [hQ_eq, LatticePath.mem_vertices_append]
  have hsum_le : q.1 + q.2 ≤ p₀.1 + p₀.2 := by
    rcases lt_or_eq_of_le hq with hlt | heq
    · rcases Prod.lex_def.mp hlt with h1 | ⟨h1, _⟩
      · change q.1 + q.2 < p₀.1 + p₀.2 at h1; omega
      · change q.1 + q.2 = p₀.1 + p₀.2 at h1; omega
    · have h1 : (ofLex (toLexKey q)).1 = (ofLex (toLexKey p₀)).1 :=
        congrArg (fun k ↦ (ofLex k).1) heq
      change q.1 + q.2 = p₀.1 + p₀.2 at h1; omega
  let tailPath : LatticePath (P₁.vertex t₁) E₂ := ⟨P₂.steps.drop t₂, by
    rw [hv₁, ← hv₂]; exact (P₂.tail t₂).endPoint_eq⟩
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inl ?_⟩
  · rcases h with hhead | htail
    · obtain ⟨m, hm, rfl⟩ := (P₁.head t₁).mem_vertices.mp hhead
      rw [P₁.head_length ht₁] at hm
      exact P₁.mem_vertices.mpr ⟨m, le_trans hm ht₁, (P₁.vertex_head hm).symm⟩
    · obtain ⟨m, hm, rfl⟩ := tailPath.mem_vertices.mp htail
      have hvt : tailPath.vertex m = P₂.vertex (t₂ + m) := by
        change endPoint (P₁.vertex t₁) (List.take m (List.drop t₂ P₂.steps)) = P₂.vertex (t₂ + m)
        rw [hv₁, ← hv₂]
        exact P₂.vertex_tail t₂ m
      rw [hvt] at hsum_le ⊢
      have hm_le : t₂ + m ≤ P₂.steps.length := by
        simp only [tailPath, List.length_drop] at hm; omega
      have hs2 := P₂.vertex_fst_add_snd hm_le
      have hs0 := P₂.vertex_fst_add_snd ht₂
      rw [hv₂] at hs0
      have hm0 : m = 0 := by omega
      rw [hm0, Nat.add_zero, hv₂, ← hv₁]
      exact P₁.mem_vertices.mpr ⟨t₁, ht₁, rfl⟩
  · obtain ⟨m, hm, rfl⟩ := P₁.mem_vertices.mp h
    have hs1 := P₁.vertex_fst_add_snd hm
    have hs0 := P₁.vertex_fst_add_snd ht₁
    rw [hv₁] at hs0
    have hmt : m ≤ t₁ := by omega
    exact (P₁.head t₁).mem_vertices.mpr ⟨m, by rwa [P₁.head_length ht₁], P₁.vertex_head hmt⟩

private theorem swapPlanarCfg_spec {a : ℕ} {A E : Fin a → ℤ × ℤ} (cfg : PlanarConfig A E)
    (hne : (collisionVerts cfg).Nonempty) :
    swapPlanarCfg cfg ≠ cfg ∧
      swapPlanarCfg (swapPlanarCfg cfg) = cfg ∧
      Equiv.Perm.sign (swapPlanarCfg cfg).1 = -Equiv.Perm.sign cfg.1 := by
  let p₀ := minColVert cfg hne
  let i₁ := swapIdx1 cfg hne
  let i₂ := swapIdx2 cfg hne
  have hi12 : i₁ ≠ i₂ := swapIdx1_ne_swapIdx2 cfg hne
  let t₁ := (p₀.1 + p₀.2 - ((A i₁).1 + (A i₁).2)).toNat
  let t₂ := (p₀.1 + p₀.2 - ((A i₂).1 + (A i₂).2)).toNat
  have hv₁ := vertex_at_sum (cfg.2 i₁) (swapIdx1_mem_vertices cfg hne)
  have hv₂ := vertex_at_sum (cfg.2 i₂) (swapIdx2_mem_vertices cfg hne)
  set cfg' := swapPlanarCfg cfg
  have hcfg'_perm : cfg'.1 = cfg.1 * Equiv.swap i₁ i₂ := swapPlanarCfg_fst cfg hne
  have hcfg'_steps : ∀ i : Fin a, (cfg'.2 i).steps =
      if i = i₁ then (cfg.2 i₁).steps.take t₁ ++ (cfg.2 i₂).steps.drop t₂
      else if i = i₂ then (cfg.2 i₂).steps.take t₂ ++ (cfg.2 i₁).steps.drop t₁
      else (cfg.2 i).steps := swapPlanarCfg_steps cfg hne
  have hmem_eq : ∀ {q : ℤ × ℤ}, toLexKey q ≤ toLexKey p₀ →
      ∀ i : Fin a, q ∈ (cfg'.2 i).vertices ↔ q ∈ (cfg.2 i).vertices := fun {q} hq i ↦ by
    by_cases h1 : i = i₁
    · subst h1
      exact swap_Steps_mem_le (cfg.2 i₁) (cfg.2 i₂) hv₁.1 hv₁.2 hv₂.1 hv₂.2 (cfg'.2 i₁)
        (by rw [hcfg'_steps i₁, ite_eq_left rfl]) hq
    · by_cases h2 : i = i₂
      · subst h2
        exact swap_Steps_mem_le (cfg.2 i₂) (cfg.2 i₁) hv₂.1 hv₂.2 hv₁.1 hv₁.2 (cfg'.2 i₂)
          (by rw [hcfg'_steps i₂, ite_eq_right hi12.symm, ite_eq_left rfl]) hq
      · have hs : (cfg'.2 i).steps = (cfg.2 i).steps := by
          rw [hcfg'_steps i, ite_eq_right h1, ite_eq_right h2]
        simp only [LatticePath.mem_vertices, LatticePath.vertex_def, hs]
  have hcol_le : ∀ {q : ℤ × ℤ}, toLexKey q ≤ toLexKey p₀ →
      (q ∈ collisionVerts cfg' ↔ q ∈ collisionVerts cfg) := fun {q} hq ↦ by
    have hflt : (univ.filter fun i : Fin a ↦ q ∈ (cfg'.2 i).vertices) =
        (univ.filter fun i : Fin a ↦ q ∈ (cfg.2 i).vertices) :=
      filter_congr fun i _ ↦ hmem_eq hq i
    simp only [collisionVerts, mem_filter, mem_biUnion, mem_univ, true_and, hflt]
    exact ⟨fun ⟨⟨i, hi⟩, hc⟩ ↦ ⟨⟨i, (hmem_eq hq i).mp hi⟩, hc⟩,
      fun ⟨⟨i, hi⟩, hc⟩ ↦ ⟨⟨i, (hmem_eq hq i).mpr hi⟩, hc⟩⟩
  have hp₀_mem : p₀ ∈ collisionVerts cfg := minColVert_mem cfg hne
  have hp₀_mem' : p₀ ∈ collisionVerts cfg' := (hcol_le le_rfl).mpr hp₀_mem
  have hne' : (collisionVerts cfg').Nonempty := ⟨p₀, hp₀_mem'⟩
  have hp0_eq : minColVert cfg' hne' = p₀ := by
    have hle : toLexKey (minColVert cfg' hne') = toLexKey p₀ := by
      apply le_antisymm
      · exact minColVert_le cfg' hne' hp₀_mem'
      · by_contra hlt; push Not at hlt
        have hq_in : minColVert cfg' hne' ∈ collisionVerts cfg :=
          (hcol_le (le_of_lt hlt)).mp (minColVert_mem cfg' hne')
        exact not_lt_of_ge (minColVert_le cfg hne hq_in) hlt
    simpa [ofLexKey_toLexKey] using congrArg ofLexKey hle
  have hC_eq : colIndices cfg' (minColVert cfg' hne') = colIndices cfg p₀ := by
    rw [hp0_eq]; exact filter_congr fun i _ ↦ hmem_eq le_rfl i
  have hi1_eq : swapIdx1 cfg' hne' = i₁ := by
    dsimp only [swapIdx1, i₁]; simp_rw [hC_eq]; rfl
  have hi2_eq : swapIdx2 cfg' hne' = i₂ := by
    dsimp only [swapIdx2, i₂]; simp_rw [hC_eq, hi1_eq]; rfl
  have hsign : Equiv.Perm.sign cfg'.1 = -Equiv.Perm.sign cfg.1 := by
    rw [hcfg'_perm, map_mul, Equiv.Perm.sign_swap hi12]; simp
  have hne_cfg : cfg' ≠ cfg := fun heq ↦ by
    rw [heq] at hsign
    have hunit : (Equiv.Perm.sign cfg.1 : ℤ) = -(Equiv.Perm.sign cfg.1 : ℤ) := by
      exact_mod_cast hsign
    rcases Int.units_eq_one_or (Equiv.Perm.sign cfg.1) with h0 | h0 <;> rw [h0] at hunit <;>
      norm_num at hunit
  refine ⟨hne_cfg, ?_, hsign⟩
  have hperm_eq : (swapPlanarCfg cfg').1 = cfg.1 := by
    rw [swapPlanarCfg_fst cfg' hne', hi1_eq, hi2_eq, hcfg'_perm, mul_assoc, Equiv.swap_mul_self,
      mul_one]
  have hsteps_inv : ∀ i : Fin a, ((swapPlanarCfg cfg').2 i).steps = (cfg.2 i).steps := fun i ↦ by
    have hst := swapPlanarCfg_steps cfg' hne' i
    dsimp only at hst
    rw [hp0_eq, hi1_eq, hi2_eq] at hst
    change ((swapPlanarCfg cfg').2 i).steps =
      if i = i₁ then ((cfg'.2 i₁).steps.take t₁ ++ (cfg'.2 i₂).steps.drop t₂)
      else if i = i₂ then ((cfg'.2 i₂).steps.take t₂ ++ (cfg'.2 i₁).steps.drop t₁)
      else (cfg'.2 i).steps at hst
    rw [hst]
    have hlen1 : ((cfg.2 i₁).steps.take t₁).length = t₁ := List.length_take_of_le hv₁.1
    have hlen2 : ((cfg.2 i₂).steps.take t₂).length = t₂ := List.length_take_of_le hv₂.1
    by_cases h1 : i = i₁
    · rw [ite_eq_left h1, hcfg'_steps i₁, ite_eq_left rfl, hcfg'_steps i₂,
        ite_eq_right hi12.symm, ite_eq_left rfl, List.take_append_of_le_length (by omega),
        List.take_take, Nat.min_self, List.drop_append_of_le_length (by omega),
        List.drop_eq_nil_of_le (by omega), List.nil_append, ← h1, List.take_append_drop]
    · rw [ite_eq_right h1]
      by_cases h2 : i = i₂
      · rw [ite_eq_left h2, hcfg'_steps i₂, ite_eq_right hi12.symm, ite_eq_left rfl,
          hcfg'_steps i₁, ite_eq_left rfl, List.take_append_of_le_length (by omega),
          List.take_take, Nat.min_self, List.drop_append_of_le_length (by omega),
          List.drop_eq_nil_of_le (by omega), List.nil_append, ← h2, List.take_append_drop]
      · rw [ite_eq_right h2, hcfg'_steps i, ite_eq_right h1, ite_eq_right h2]
  rcases hsw : swapPlanarCfg cfg' with ⟨σ'', P''⟩
  rw [hsw] at hperm_eq hsteps_inv
  rcases cfg with ⟨σ₀, P₀⟩
  dsimp only at hperm_eq hsteps_inv
  subst hperm_eq
  congr 1; funext i; exact LatticePath.ext (hsteps_inv i)

private theorem perm_eq_one_of_disjoint {a : ℕ} {A E : Fin a → ℤ × ℤ}
    (hA : ∀ i j : Fin a, i < j → (A i).1 < (A j).1 ∧ (A j).2 < (A i).2)
    (hE : ∀ i j : Fin a, i < j → (E i).1 < (E j).1 ∧ (E j).2 < (E i).2)
    (cfg : PlanarConfig A E) (hdisj : collisionVerts cfg = ∅) : cfg.1 = 1 := by
  have hmono : StrictMono cfg.1 := fun i j hij ↦ by
    rcases lt_trichotomy (cfg.1 i) (cfg.1 j) with hlt | heq | hgt
    · exact hlt
    · exact absurd (cfg.1.injective heq) hij.ne
    · obtain ⟨p, hp1, hp2⟩ := LatticePath.exists_shared_vertex_of_cross (cfg.2 i) (cfg.2 j)
        (hA i j hij).1 (hA i j hij).2 (hE _ _ hgt).1 (hE _ _ hgt).2
      exact False.elim ((collisionVerts_eq_empty_iff cfg).mp hdisj i j hij.ne p hp1 hp2)
  have hid_le : ∀ (τ : Fin a → Fin a), StrictMono τ → ∀ m : ℕ, (hm : m < a) →
      m ≤ (τ ⟨m, hm⟩).val := by
    intro τ hτ m
    induction m with
    | zero => intro _; exact Nat.zero_le _
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      have h2 : (τ ⟨m, by omega⟩).val < (τ ⟨m + 1, hm⟩).val := hτ (by simp [Fin.lt_def])
      omega
  have hinv_mono : StrictMono cfg.1.symm := fun i j hij ↦ by
    rcases lt_trichotomy (cfg.1.symm i) (cfg.1.symm j) with hlt | heq | hgt
    · exact hlt
    · exact absurd (cfg.1.symm.injective heq) hij.ne
    · have := hmono hgt; simp at this; omega
  ext i
  have h1 := hid_le cfg.1 hmono i.val i.isLt
  have h2 := hid_le cfg.1.symm hinv_mono (cfg.1 i).val (cfg.1 i).isLt
  simp only [Fin.eta, Equiv.symm_apply_apply] at h1 h2
  exact le_antisymm h2 h1

/-- Master planar LGV identity for swap-additive weights on `List Bool`: all intersecting
configurations cancel via `swapPlanarCfg`, leaving only identity-permutation non-intersecting path
tuples. -/
private theorem planar_lgv_weighted {a : ℕ} {A E : Fin a → ℤ × ℤ}
    (hA : ∀ i j : Fin a, i < j → (A i).1 < (A j).1 ∧ (A j).2 < (A i).2)
    (hE : ∀ i j : Fin a, i < j → (E i).1 < (E j).1 ∧ (E j).2 < (E i).2)
    (Φ : PlanarConfig A E → ℚ)
    (hΦ : ∀ cfg, (collisionVerts cfg).Nonempty → Φ (swapPlanarCfg cfg) = Φ cfg) :
    ∑ cfg : PlanarConfig A E, ((Equiv.Perm.sign cfg.1 : ℤ) : ℚ) * Φ cfg =
      ∑ P : {P : ∀ i : Fin a, LatticePath (A i) (E i) // PairwiseDisjointVerts P},
        Φ ⟨1, P.1⟩ := by
  classical
  set S_disj := (univ : Finset (PlanarConfig A E)).filter fun cfg ↦ collisionVerts cfg = ∅
  set S_col := (univ : Finset (PlanarConfig A E)).filter fun cfg ↦ (collisionVerts cfg).Nonempty
  have hsplit : ∑ cfg : PlanarConfig A E, ((Equiv.Perm.sign cfg.1 : ℤ) : ℚ) * Φ cfg =
      (∑ cfg ∈ S_disj, ((Equiv.Perm.sign cfg.1 : ℤ) : ℚ) * Φ cfg) +
      (∑ cfg ∈ S_col, ((Equiv.Perm.sign cfg.1 : ℤ) : ℚ) * Φ cfg) := by
    rw [← sum_filter_add_sum_filter_not univ (fun cfg : PlanarConfig A E ↦ collisionVerts cfg = ∅)]
    congr 2; ext cfg; simp [S_col, nonempty_iff_ne_empty]
  have hcol_zero : ∑ cfg ∈ S_col, ((Equiv.Perm.sign cfg.1 : ℤ) : ℚ) * Φ cfg = 0 := by
    have hbij : ∑ cfg ∈ S_col, ((Equiv.Perm.sign cfg.1 : ℤ) : ℚ) * Φ cfg =
        ∑ cfg ∈ S_col, -(((Equiv.Perm.sign cfg.1 : ℤ) : ℚ) * Φ cfg) := by
      refine sum_bij (fun cfg _ ↦ swapPlanarCfg cfg) ?_ ?_ ?_ ?_
      · intro cfg hcfg
        have hne : (collisionVerts cfg).Nonempty := (mem_filter.mp hcfg).2
        obtain ⟨hne_c, hinv, _⟩ := swapPlanarCfg_spec cfg hne
        rw [mem_filter]
        refine ⟨mem_univ _, ?_⟩
        by_contra hnot
        have hfix : swapPlanarCfg (swapPlanarCfg cfg) = swapPlanarCfg cfg := by
          unfold swapPlanarCfg; exact dite_eq_right hnot
        rw [hinv] at hfix; exact hne_c hfix.symm
      · intro c₁ hc₁ c₂ hc₂ heq
        have h1 := (swapPlanarCfg_spec c₁ (mem_filter.mp hc₁).2).2.1
        have h2 := (swapPlanarCfg_spec c₂ (mem_filter.mp hc₂).2).2.1
        rw [← h1, ← h2, heq]
      · intro cfg hcfg
        have hne : (collisionVerts cfg).Nonempty := (mem_filter.mp hcfg).2
        obtain ⟨hne_c, hinv, _⟩ := swapPlanarCfg_spec cfg hne
        refine ⟨swapPlanarCfg cfg, ?_, hinv⟩
        rw [mem_filter]; refine ⟨mem_univ _, ?_⟩
        by_contra hnot
        have hfix : swapPlanarCfg (swapPlanarCfg cfg) = swapPlanarCfg cfg := by
          unfold swapPlanarCfg; exact dite_eq_right hnot
        rw [hinv] at hfix; exact hne_c hfix.symm
      · intro cfg hcfg
        have hne : (collisionVerts cfg).Nonempty := (mem_filter.mp hcfg).2
        obtain ⟨_, _, hsign⟩ := swapPlanarCfg_spec cfg hne
        rw [hΦ cfg hne, hsign]; simp
    rw [sum_neg_distrib] at hbij; linarith
  rw [hsplit, hcol_zero, add_zero]
  refine sum_bij (fun cfg hcfg ↦
      ⟨fun i ↦ ⟨(cfg.2 i).steps, by
          rw [(cfg.2 i).endPoint_eq, perm_eq_one_of_disjoint hA hE cfg (mem_filter.mp hcfg).2]
          rfl⟩,
      by
        have h1 := perm_eq_one_of_disjoint hA hE cfg (mem_filter.mp hcfg).2
        rcases cfg with ⟨σ, P⟩; dsimp only at h1; subst h1
        exact (collisionVerts_eq_empty_iff ⟨1, P⟩).mp (mem_filter.mp hcfg).2⟩)
    (fun _ _ ↦ mem_univ _) ?_ ?_ ?_
  · intro c₁ hc₁ c₂ hc₂ heq
    have h1 := perm_eq_one_of_disjoint hA hE c₁ (mem_filter.mp hc₁).2
    have h2 := perm_eq_one_of_disjoint hA hE c₂ (mem_filter.mp hc₂).2
    rcases c₁ with ⟨σ₁, P₁⟩; rcases c₂ with ⟨σ₂, P₂⟩
    dsimp only at h1 h2; subst h1; subst h2
    have hval := congrArg Subtype.val heq; dsimp only at hval
    have hp : P₁ = P₂ :=
      funext fun i ↦ LatticePath.ext (congrArg LatticePath.steps (congrFun hval i))
    rw [hp]
  · intro ⟨P, hP⟩ _
    refine ⟨⟨1, P⟩, mem_filter.mpr ⟨mem_univ _, (collisionVerts_eq_empty_iff ⟨1, P⟩).mpr hP⟩, ?_⟩
    apply Subtype.ext; funext i; exact LatticePath.ext rfl
  · intro cfg hcfg
    have h1 := perm_eq_one_of_disjoint hA hE cfg (mem_filter.mp hcfg).2
    rcases cfg with ⟨σ, P⟩; dsimp only at h1; subst h1
    simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul]
    congr 1

/-- Unweighted LGV lemma: the cardinality of pairwise vertex-disjoint path tuples equals
$\det_{i, j} |\{\text{paths } A_i \to E_j\}|$. -/
private theorem card_disjointPaths_eq_det {a : ℕ} {A E : Fin a → ℤ × ℤ}
    (hA : ∀ i j : Fin a, i < j → (A i).1 < (A j).1 ∧ (A j).2 < (A i).2)
    (hE : ∀ i j : Fin a, i < j → (E i).1 < (E j).1 ∧ (E j).2 < (E i).2) :
    (Fintype.card {P : ∀ i : Fin a, LatticePath (A i) (E i) // PairwiseDisjointVerts P} : ℚ) =
      (Matrix.of fun i j : Fin a ↦ (Fintype.card (LatticePath (A i) (E j)) : ℚ)).det := by
  have hlgv := planar_lgv_weighted hA hE (fun _ ↦ 1) (fun _ _ ↦ rfl)
  simp only [mul_one, sum_const, card_univ, nsmul_eq_mul] at hlgv
  rw [← hlgv]
  let M : Matrix (Fin a) (Fin a) ℚ :=
    Matrix.of fun i j ↦ (Fintype.card (LatticePath (A i) (E j)) : ℚ)
  rw [← Matrix.det_transpose M, Matrix.det_apply']
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun σ _ ↦ ?_
  dsimp only
  have hcard : (Fintype.card (∀ i : Fin a, LatticePath (A i) (E (σ i))) : ℚ) =
      ∏ i : Fin a, Mᵀ (σ i) i := by
    rw [Fintype.card_pi, Nat.cast_prod]; rfl
  rw [sum_const, card_univ, nsmul_eq_mul, mul_comm, hcard]

/-- One-edge East-step LGV correlation formula: summing total East-step visits to `(x₀, y₀)` over
all non-intersecting path tuples yields $\sum_{r, l} M^{\mathrm{adj}}_{l, r} N_{r, l}$. -/
private theorem sum_disjointPaths_eastStepCount_eq_adjugate {a : ℕ} {A E : Fin a → ℤ × ℤ}
    (hA : ∀ i j : Fin a, i < j → (A i).1 < (A j).1 ∧ (A j).2 < (A i).2)
    (hE : ∀ i j : Fin a, i < j → (E i).1 < (E j).1 ∧ (E j).2 < (E i).2)
    (x₀ y₀ : ℤ) :
    let M : Matrix (Fin a) (Fin a) ℚ :=
      Matrix.of fun i j ↦ (Fintype.card (LatticePath (A i) (E j)) : ℚ)
    ∑ P : {P : ∀ i : Fin a, LatticePath (A i) (E i) // PairwiseDisjointVerts P},
        (∑ r : Fin a, (eastStepCount x₀ y₀ (A r) (P.1 r).steps : ℚ)) =
      ∑ r : Fin a, ∑ l : Fin a, M.adjugate l r *
        ((Fintype.card (LatticePath (A r) (x₀, y₀)) : ℚ) *
          (Fintype.card (LatticePath (x₀ + 1, y₀) (E l)) : ℚ)) := by
  classical
  intro M
  let Φ (cfg : PlanarConfig A E) : ℚ :=
    ∑ r : Fin a, (eastStepCount x₀ y₀ (A r) (cfg.2 r).steps : ℚ)
  have hΦ : ∀ cfg, (collisionVerts cfg).Nonempty → Φ (swapPlanarCfg cfg) = Φ cfg := by
    intro cfg hne
    let p₀ := minColVert cfg hne
    let i₁ := swapIdx1 cfg hne
    let i₂ := swapIdx2 cfg hne
    have hi12 : i₁ ≠ i₂ := swapIdx1_ne_swapIdx2 cfg hne
    let t₁ := (p₀.1 + p₀.2 - ((A i₁).1 + (A i₁).2)).toNat
    let t₂ := (p₀.1 + p₀.2 - ((A i₂).1 + (A i₂).2)).toNat
    have hv₁ := vertex_at_sum (cfg.2 i₁) (swapIdx1_mem_vertices cfg hne)
    have hv₂ := vertex_at_sum (cfg.2 i₂) (swapIdx2_mem_vertices cfg hne)
    have hsteps := swapPlanarCfg_steps cfg hne
    dsimp only [Φ]
    have hrest : ∀ i : Fin a, i ≠ i₁ → i ≠ i₂ →
        (eastStepCount x₀ y₀ (A i) ((swapPlanarCfg cfg).2 i).steps : ℚ) =
          (eastStepCount x₀ y₀ (A i) (cfg.2 i).steps : ℚ) := fun i h1 h2 ↦ by
      have hs := hsteps i; dsimp only at hs
      rw [hs, ite_eq_right h1, ite_eq_right h2]
    have hpair : (eastStepCount x₀ y₀ (A i₁) ((swapPlanarCfg cfg).2 i₁).steps : ℚ) +
        (eastStepCount x₀ y₀ (A i₂) ((swapPlanarCfg cfg).2 i₂).steps : ℚ) =
        (eastStepCount x₀ y₀ (A i₁) (cfg.2 i₁).steps : ℚ) +
        (eastStepCount x₀ y₀ (A i₂) (cfg.2 i₂).steps : ℚ) := by
      have e1 : eastStepCount x₀ y₀ (A i₁) (cfg.2 i₁).steps =
          eastStepCount x₀ y₀ (A i₁) ((cfg.2 i₁).steps.take t₁) +
          eastStepCount x₀ y₀ p₀ ((cfg.2 i₁).steps.drop t₁) := by
        conv_lhs => rw [← List.take_append_drop t₁ (cfg.2 i₁).steps]
        rw [eastStepCount_append, ← LatticePath.vertex_def, hv₁.2]
      have e2 : eastStepCount x₀ y₀ (A i₂) (cfg.2 i₂).steps =
          eastStepCount x₀ y₀ (A i₂) ((cfg.2 i₂).steps.take t₂) +
          eastStepCount x₀ y₀ p₀ ((cfg.2 i₂).steps.drop t₂) := by
        conv_lhs => rw [← List.take_append_drop t₂ (cfg.2 i₂).steps]
        rw [eastStepCount_append, ← LatticePath.vertex_def, hv₂.2]
      have hs1 := hsteps i₁; dsimp only at hs1
      have hs2 := hsteps i₂; dsimp only at hs2
      rw [hs1, ite_eq_left rfl, hs2, ite_eq_right hi12.symm, ite_eq_left rfl,
        eastStepCount_append, eastStepCount_append, ← LatticePath.vertex_def, hv₁.2,
        ← LatticePath.vertex_def, hv₂.2, e1, e2]
      push_cast; ring
    have hb' := mem_erase.mpr ⟨hi12.symm, mem_univ i₂⟩
    have s1 := add_sum_erase univ
      (fun i : Fin a ↦ (eastStepCount x₀ y₀ (A i) ((swapPlanarCfg cfg).2 i).steps : ℚ))
      (mem_univ i₁)
    have s2 := add_sum_erase (univ.erase i₁)
      (fun i : Fin a ↦ (eastStepCount x₀ y₀ (A i) ((swapPlanarCfg cfg).2 i).steps : ℚ)) hb'
    have t1' := add_sum_erase univ
      (fun i : Fin a ↦ (eastStepCount x₀ y₀ (A i) (cfg.2 i).steps : ℚ)) (mem_univ i₁)
    have t2' := add_sum_erase (univ.erase i₁)
      (fun i : Fin a ↦ (eastStepCount x₀ y₀ (A i) (cfg.2 i).steps : ℚ)) hb'
    have seq := sum_congr (s₁ := (univ.erase i₁).erase i₂) rfl fun i hi ↦
      hrest i (mem_erase.mp (mem_erase.mp hi).2).1 (mem_erase.mp hi).1
    linarith
  rw [← planar_lgv_weighted hA hE Φ hΦ]
  dsimp only [Φ]
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun r _ ↦ ?_
  let bvec : Fin a → ℚ := fun l ↦
    (Fintype.card (LatticePath (A r) (x₀, y₀)) : ℚ) *
      (Fintype.card (LatticePath (x₀ + 1, y₀) (E l)) : ℚ)
  have hadj : ∑ l : Fin a, M.adjugate l r * bvec l = (M.updateRow r bvec).det := by
    have hc : (M.updateRow r bvec).det = cramer Mᵀ bvec r :=
      (cramer_transpose_apply M bvec r).symm
    rw [hc, cramer_eq_adjugate_mulVec, mulVec, dotProduct]
    exact sum_congr rfl fun l _ ↦ by
      have ht : Mᵀ.adjugate r l = M.adjugate l r := by rw [← adjugate_transpose]; rfl
      rw [ht]
  rw [hadj, ← det_transpose (M.updateRow r bvec), det_apply', Fintype.sum_sigma]
  refine sum_congr rfl fun σ _ ↦ ?_
  dsimp only
  rw [← mul_sum]
  congr 1
  have hprod_sum : ∑ P : (∀ i : Fin a, LatticePath (A i) (E (σ i))),
      (eastStepCount x₀ y₀ (A r) (P r).steps : ℚ) =
      ∏ i : Fin a, ∑ p : LatticePath (A i) (E (σ i)),
        (if i = r then (eastStepCount x₀ y₀ (A i) p.steps : ℚ) else 1) := by
    rw [Fintype.prod_sum]
    exact sum_congr rfl fun P _ ↦ by simp [prod_ite_eq']
  rw [hprod_sum]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [transpose_apply]
  by_cases hir : i = r
  · subst hir
    rw [updateRow_self]
    simp only [↓reduceIte]
    exact sum_eastStepCount_eq_mul_card (A i) (E (σ i)) x₀ y₀
  · rw [updateRow_ne hir]
    simp [hir, M]

/-! ### Bijection Between `BoxPlanePartition a b c` and Hexagon Non-Intersecting Path Tuples -/

private def hexStart {a : ℕ} (c : ℕ) (k : Fin a) : ℤ × ℤ :=
  ((k.val : ℤ) + 1, -(c : ℤ) - (k.val : ℤ))

private def hexEnd {a : ℕ} (b : ℕ) (l : Fin a) : ℤ × ℤ :=
  ((b : ℤ) + (l.val : ℤ) + 1, -(l.val : ℤ))

private theorem hexStart_le_hexEnd {a : ℕ} (b c : ℕ) (k : Fin a) :
    (hexStart c k).1 ≤ (hexEnd b k).1 ∧ (hexStart c k).2 ≤ (hexEnd b k).2 := by
  simp only [hexStart, hexEnd]; omega

private theorem hexStart_strict_SE {a : ℕ} (c : ℕ) :
    ∀ i j : Fin a, i < j → (hexStart c i).1 < (hexStart c j).1 ∧
      (hexStart c j).2 < (hexStart c i).2 :=
  fun i j hij ↦ by change i.val < j.val at hij; simp only [hexStart]; omega

private theorem hexEnd_strict_SE {a : ℕ} (b : ℕ) :
    ∀ i j : Fin a, i < j → (hexEnd b i).1 < (hexEnd b j).1 ∧
      (hexEnd b j).2 < (hexEnd b i).2 :=
  fun i j hij ↦ by change i.val < j.val at hij; simp only [hexEnd]; omega

private noncomputable def boxPPPath (a b c : ℕ) (π : BoxPlanePartition a b c) (k : Fin a) :
    LatticePath (hexStart c k) (hexEnd b k) :=
  (LatticePath.equivMonotone (hexStart_le_hexEnd b c k).1 (hexStart_le_hexEnd b c k).2).symm
    ⟨fun t ↦ -(k.val : ℤ) - (π.1 (a - 1 - k.val) t.val : ℤ),
     fun t₁ t₂ ht ↦ by
       dsimp only
       have hanti := π.1.antitone (i₁ := a - 1 - k.val) (i₂ := a - 1 - k.val) le_rfl
         (show t₁.val ≤ t₂.val from ht)
       rw [PlanePartition.entry_eq_coe] at hanti
       omega,
     fun t ↦ by
       dsimp only
       have := (PlanePartition.fitsInBox_iff.mp π.2).1 (a - 1 - k.val) t.val
       simp only [hexStart, hexEnd]; omega⟩

private theorem boxPPPath_eastHeight (a b c : ℕ) (π : BoxPlanePartition a b c) (k : Fin a)
    (t : Fin ((hexEnd b k).1 - (hexStart c k).1).toNat) :
    (boxPPPath a b c π k).eastHeight t = -(k.val : ℤ) - (π.1 (a - 1 - k.val) t.val : ℤ) := by
  let e := LatticePath.equivMonotone (hexStart_le_hexEnd b c k).1 (hexStart_le_hexEnd b c k).2
  change (e (boxPPPath a b c π k)).1 t = _
  dsimp only [boxPPPath, e]
  rw [e.apply_symm_apply]

private noncomputable def boxPPToDisjointPaths (a b c : ℕ) :
    BoxPlanePartition a b c ≃
      {P : ∀ k : Fin a, LatticePath (hexStart c k) (hexEnd b k) // PairwiseDisjointVerts P} where
  toFun π :=
    ⟨fun k ↦ boxPPPath a b c π k, by
      have hlt_disj : ∀ {k₁ k₂ : Fin a}, k₁ < k₂ → ∀ p,
          p ∈ (boxPPPath a b c π k₁).vertices →
          p ∈ (boxPPPath a b c π k₂).vertices → False := fun {k₁ k₂} hk12 p hp1 hp2 ↦ by
        change k₁.val < k₂.val at hk12
        rw [LatticePath.mem_vertices_iff] at hp1 hp2
        have hx1 : (hexStart c k₁).1 < p.1 ∧ p.1 ≤ (hexEnd b k₁).1 := by
          simp only [hexStart, hexEnd] at hp1 hp2 ⊢; omega
        have hx2 : (hexStart c k₂).1 ≤ p.1 ∧ p.1 < (hexEnd b k₂).1 := by
          simp only [hexStart, hexEnd] at hp1 hp2 ⊢; omega
        have hy1 : -(k₁.val : ℤ) -
            (π.1 (a - 1 - k₁.val) (p.1 - (hexStart c k₁).1 - 1).toNat : ℤ) ≤ p.2 := by
          have := hp1.2.2.1
          rw [LatticePath.yMin_def, dite_eq_left hx1, boxPPPath_eastHeight] at this
          exact this
        have hy2 : p.2 ≤ -(k₂.val : ℤ) -
            (π.1 (a - 1 - k₂.val) (p.1 - (hexStart c k₂).1).toNat : ℤ) := by
          have := hp2.2.2.2
          rw [LatticePath.yMax_def, dite_eq_left hx2, boxPPPath_eastHeight] at this
          exact this
        have hanti := π.1.antitone (show a - 1 - k₂.val ≤ a - 1 - k₁.val by omega)
          (show (p.1 - (hexStart c k₂).1).toNat ≤ (p.1 - (hexStart c k₁).1 - 1).toNat by
            simp only [hexStart] at hx1 hx2 ⊢; omega)
        rw [PlanePartition.entry_eq_coe] at hanti
        omega
      intro i j hij p hpi hpj
      rcases lt_trichotomy i j with h | rfl | h
      · exact hlt_disj h p hpi hpj
      · exact hij rfl
      · exact hlt_disj h p hpj hpi⟩
  invFun P :=
    let entry (u v : ℕ) : ℕ :=
      if h : u < a ∧ v < b then
        (-((a - 1 - u : ℕ) : ℤ) -
          (P.1 ⟨a - 1 - u, by omega⟩).eastHeight ⟨v, by simp [hexStart, hexEnd]; omega⟩).toNat
      else 0
    have hentry_int {u v : ℕ} (hu : u < a) (hv : v < b) :
        (entry u v : ℤ) = -((a - 1 - u : ℕ) : ℤ) -
          (P.1 ⟨a - 1 - u, by omega⟩).eastHeight ⟨v, by simp [hexStart, hexEnd]; omega⟩ := by
      dsimp only [entry]; rw [dite_eq_left ⟨hu, hv⟩]
      set hval := (P.1 ⟨a - 1 - u, by omega⟩).eastHeight ⟨v, by simp [hexStart, hexEnd]; omega⟩
      have hb := (P.1 ⟨a - 1 - u, by omega⟩).eastHeight_bounds
        ⟨v, by simp [hexStart, hexEnd]; omega⟩
      change (hexStart c ⟨a - 1 - u, _⟩).2 ≤ hval ∧ hval ≤ (hexEnd b ⟨a - 1 - u, _⟩).2 at hb
      simp only [hexStart, hexEnd] at hb; omega
    have hstep_u : ∀ {u v : ℕ} (hu : u + 1 < a) (hv : v < b),
        entry (u + 1) v ≤ entry u v := fun {u v} hu hv ↦ by
      rw [← Int.ofNat_le, hentry_int hu hv, hentry_int (by omega) hv]
      let k₁ : Fin a := ⟨a - 1 - (u + 1), by omega⟩
      let k₂ : Fin a := ⟨a - 1 - u, by omega⟩
      have hk12 : k₂.val = k₁.val + 1 := by dsimp [k₁, k₂]; omega
      by_contra hlt; push Not at hlt
      have heh_le : (P.1 k₁).eastHeight ⟨v, by simp [hexStart, hexEnd]; omega⟩ ≤
          (P.1 k₂).eastHeight ⟨v, by simp [hexStart, hexEnd]; omega⟩ := by
        change -((a - 1 - u : ℕ) : ℤ) - (P.1 k₂).eastHeight _ <
          -((a - 1 - (u + 1) : ℕ) : ℤ) - (P.1 k₁).eastHeight _ at hlt
        omega
      have hex : ∃ m ≤ v,
          (P.1 k₁).yMin ((hexStart c k₂).1 + (m : ℤ)) ≤
            (P.1 k₂).yMax ((hexStart c k₂).1 + (m : ℤ)) := by
        refine ⟨v, le_rfl, ?_⟩
        have hx1 : (hexStart c k₁).1 < (hexStart c k₂).1 + (v : ℤ) ∧
            (hexStart c k₂).1 + (v : ℤ) ≤ (hexEnd b k₁).1 := by
          simp only [hexStart, hexEnd]; omega
        have hx2 : (hexStart c k₂).1 ≤ (hexStart c k₂).1 + (v : ℤ) ∧
            (hexStart c k₂).1 + (v : ℤ) < (hexEnd b k₂).1 := by
          simp only [hexStart, hexEnd]; omega
        rw [LatticePath.yMin_def, dite_eq_left hx1, LatticePath.yMax_def, dite_eq_left hx2]
        have hf1 : (P.1 k₁).eastHeight
            ⟨((hexStart c k₂).1 + (v : ℤ) - (hexStart c k₁).1 - 1).toNat, by omega⟩ =
            (P.1 k₁).eastHeight ⟨v, by simp only [hexStart, hexEnd]; omega⟩ :=
          congrArg (P.1 k₁).eastHeight (Fin.ext (by simp only [hexStart]; omega))
        have hf2 : (P.1 k₂).eastHeight
            ⟨((hexStart c k₂).1 + (v : ℤ) - (hexStart c k₂).1).toNat, by omega⟩ =
            (P.1 k₂).eastHeight ⟨v, by simp only [hexStart, hexEnd]; omega⟩ :=
          congrArg (P.1 k₂).eastHeight (Fin.ext (by simp only [hexStart]; omega))
        rw [hf1, hf2]; exact heh_le
      classical
      let m₀ := Nat.find hex
      have hm₀ := Nat.find_spec hex
      set x₀ := (hexStart c k₂).1 + (m₀ : ℤ)
      have hstart : (P.1 k₂).yMin (hexStart c k₂).1 < (P.1 k₁).yMin (hexStart c k₂).1 := by
        have hm := (P.1 k₁).yMin_mono (x₁ := (hexStart c k₁).1) (x₂ := (hexStart c k₂).1)
          (by simp only [hexStart]; omega) (by simp only [hexStart, hexEnd]; omega)
        rw [(P.1 k₁).yMin_start] at hm; rw [(P.1 k₂).yMin_start]
        simp only [hexStart] at hm ⊢; omega
      have hover : (P.1 k₂).yMin x₀ ≤ (P.1 k₁).yMax x₀ := by
        by_cases hm0 : m₀ = 0
        · have hxEq : x₀ = (hexStart c k₂).1 := by dsimp [x₀]; omega
          rw [hxEq]; exact le_trans (le_of_lt hstart) ((P.1 k₁).yMin_le_yMax _)
        · have hprev_not := Nat.find_min hex (show m₀ - 1 < m₀ by omega); push Not at hprev_not
          have hprev : (P.1 k₂).yMax (x₀ - 1) < (P.1 k₁).yMin (x₀ - 1) := by
            simpa [x₀, show (hexStart c k₂).1 + ((m₀ - 1 : ℕ) : ℤ) =
              (hexStart c k₂).1 + (m₀ : ℤ) - 1 by omega] using hprev_not (by omega)
          have h2 := (P.1 k₂).yMin_succ_eq_yMax (x := x₀ - 1)
            (by simp only [x₀, hexStart]; omega) (by simp only [x₀, hexStart, hexEnd]; omega)
          rw [sub_add_cancel] at h2
          have := (P.1 k₁).yMin_le_yMax (x₀ - 1)
          have := (P.1 k₁).yMax_mono (x₁ := x₀ - 1) (x₂ := x₀)
            (by simp only [x₀, hexStart]; omega) (by omega)
            (by simp only [x₀, hexStart, hexEnd]; omega)
          omega
      let p₀ : ℤ × ℤ := (x₀, max ((P.1 k₁).yMin x₀) ((P.1 k₂).yMin x₀))
      have hp1 : p₀ ∈ (P.1 k₁).vertices := (P.1 k₁).mem_vertices_iff p₀ |>.mpr
        ⟨by simp only [p₀, x₀, hexStart]; omega,
         by simp only [p₀, x₀, hexStart, hexEnd]; omega,
         le_max_left _ _, max_le ((P.1 k₁).yMin_le_yMax _) hover⟩
      have hp2 : p₀ ∈ (P.1 k₂).vertices := (P.1 k₂).mem_vertices_iff p₀ |>.mpr
        ⟨by simp only [p₀, x₀, hexStart]; omega,
         by simp only [p₀, x₀, hexStart, hexEnd]; omega,
         le_max_right _ _, max_le hm₀.2 ((P.1 k₂).yMin_le_yMax _)⟩
      exact P.2 k₁ k₂ (by intro heq; have := congrArg Fin.val heq; omega) p₀ hp1 hp2
    ⟨{ entry := entry
       antitone := fun u₁ u₂ v₁ v₂ hu hv ↦ by
         by_cases h2 : u₂ < a ∧ v₂ < b
         · have h1 : u₁ < a ∧ v₁ < b := ⟨by omega, by omega⟩
           have hv_le : entry u₁ v₂ ≤ entry u₁ v₁ := by
             rw [← Int.ofNat_le, hentry_int h1.1 h2.2, hentry_int h1.1 h1.2]
             have hm := (P.1 ⟨a - 1 - u₁, by omega⟩).eastHeight_mono
               (a := ⟨v₁, by simp [hexStart, hexEnd]; omega⟩)
               (b := ⟨v₂, by simp [hexStart, hexEnd]; omega⟩) hv
             omega
           have hu_walk : ∀ d : ℕ, (hd : u₁ + d < a) → entry (u₁ + d) v₂ ≤ entry u₁ v₂ := by
             intro d; induction d with
             | zero => intro _; exact le_rfl
             | succ d ih =>
               intro hd; exact le_trans (hstep_u hd h2.2) (ih (by omega))
           have hu_le := hu_walk (u₂ - u₁) (by omega)
           rw [show u₁ + (u₂ - u₁) = u₂ by omega] at hu_le
           exact le_trans hu_le hv_le
         · dsimp only [entry]; rw [dite_eq_right h2]; exact Nat.zero_le _
       finite_support := ((range a ×ˢ range b).finite_toSet).subset fun ⟨u, v⟩ huv ↦ by
         simp only [Set.mem_ofPred_eq] at huv
         rw [mem_coe, mem_product, mem_range, mem_range]
         by_contra hnot; exact huv (by dsimp only [entry]; rw [dite_eq_right hnot]) },
     PlanePartition.fitsInBox_iff.mpr ⟨fun u v ↦ by
       rw [PlanePartition.mk_apply]
       by_cases huv : u < a ∧ v < b
       · rw [← Int.ofNat_le, hentry_int huv.1 huv.2]
         set hval := (P.1 ⟨a - 1 - u, by omega⟩).eastHeight ⟨v, by simp [hexStart, hexEnd]; omega⟩
         have hb := (P.1 ⟨a - 1 - u, by omega⟩).eastHeight_bounds
           ⟨v, by simp [hexStart, hexEnd]; omega⟩
         change (hexStart c ⟨a - 1 - u, _⟩).2 ≤ hval ∧ hval ≤ (hexEnd b ⟨a - 1 - u, _⟩).2 at hb
         simp only [hexStart, hexEnd] at hb; omega
       · change (if h : u < a ∧ v < b then _ else 0) ≤ c
         rw [dite_eq_right huv]; exact Nat.zero_le c,
     fun u v huv ↦ by
       rw [PlanePartition.mk_apply]
       change (if h : u < a ∧ v < b then _ else 0) = 0
       rw [dite_eq_right (by rcases huv with ha | hb <;> omega)]⟩⟩
  left_inv π := by
    apply Subtype.ext; apply PlanePartition.ext_iff_apply.mpr; intro u v
    by_cases huv : u < a ∧ v < b
    · change (if h : u < a ∧ v < b then _ else 0) = π.1 u v
      rw [dite_eq_left huv, boxPPPath_eastHeight]
      dsimp only
      rw [show a - 1 - (a - 1 - u) = u by omega]; omega
    · change (if h : u < a ∧ v < b then _ else 0) = π.1 u v
      rw [dite_eq_right huv]
      exact ((PlanePartition.fitsInBox_iff.mp π.2).2 u v (by omega)).symm
  right_inv P := by
    apply Subtype.ext; funext k
    let e := LatticePath.equivMonotone (hexStart_le_hexEnd b c k).1 (hexStart_le_hexEnd b c k).2
    apply e.injective
    dsimp only [boxPPPath]
    rw [e.apply_symm_apply]; apply Subtype.ext; funext t
    have hk_lt := k.isLt
    have hu : a - 1 - k.val < a := by omega
    have hv : t.val < b := by have := t.isLt; simp only [hexStart, hexEnd] at this; omega
    change -(k.val : ℤ) - ((if h : a - 1 - k.val < a ∧ t.val < b then _ else 0 : ℕ) : ℤ) =
      (P.1 k).eastHeight t
    rw [dite_eq_left ⟨hu, hv⟩]
    have hcast : ∀ (k' : Fin a), k' = k →
        (P.1 k').eastHeight ⟨t.val, by simp only [hexStart, hexEnd]; omega⟩ =
          (P.1 k).eastHeight t := by
      rintro _ rfl; rfl
    rw [hcast ⟨a - 1 - (a - 1 - k.val), by omega⟩ (Fin.ext (by dsimp only; omega)),
      show a - 1 - (a - 1 - k.val) = k.val by omega]
    set eh := (P.1 k).eastHeight t
    have hb := (P.1 k).eastHeight_bounds t
    change (hexStart c k).2 ≤ eh ∧ eh ≤ (hexEnd b k).2 at hb
    simp only [hexStart, hexEnd] at hb
    change -(k.val : ℤ) - ((-(k.val : ℤ) - eh).toNat : ℤ) = eh
    have hnn : 0 ≤ -(k.val : ℤ) - eh := by omega
    rw [Int.toNat_of_nonneg hnn]; omega

private theorem hasHorizAt_eq_sum_eastStepCount {a b c : ℕ} (π : BoxPlanePartition a b c)
    (x y : ℤ) :
    (if ((lozengeTilingEquivBoxPlanePartition a b c).symm π).HasHorizAt x y then (1 : ℚ) else 0) =
      ∑ k : Fin a,
        (eastStepCount x (-y) (hexStart c k) ((boxPPToDisjointPaths a b c π).1 k).steps : ℚ) := by
  classical
  have hiff : ∀ k : Fin a,
      HasEastAt x (-y) (hexStart c k) ((boxPPToDisjointPaths a b c π).1 k).steps ↔
        ∃ v < b, (a : ℤ) - (a - 1 - k.val : ℕ) + v = x ∧
          (a : ℤ) - 1 - (a - 1 - k.val : ℕ) + (π.1 (a - 1 - k.val) v : ℤ) = y := fun k ↦ by
    rw [hasEastAt_path_iff]
    have heh : ∀ t : Fin ((hexEnd b k).1 - (hexStart c k).1).toNat,
        ((boxPPToDisjointPaths a b c π).1 k).eastHeight t =
          -(k.val : ℤ) - (π.1 (a - 1 - k.val) t.val : ℤ) :=
      boxPPPath_eastHeight a b c π k
    simp only [heh]
    refine ⟨fun ⟨h, hy⟩ ↦ ?_, fun ⟨v, hv, hx, hy⟩ ↦ ?_⟩
    · simp only [hexStart, hexEnd] at h
      refine ⟨(x - ((k.val : ℤ) + 1)).toNat, by omega, ?_, ?_⟩
      · have := k.isLt; omega
      · have hk := k.isLt
        have h1 : (x - (hexStart c k).1).toNat = (x - ((k.val : ℤ) + 1)).toNat := rfl
        rw [h1] at hy; omega
    · have hk := k.isLt
      refine ⟨⟨by simp [hexStart]; omega, by simp [hexEnd]; omega⟩, ?_⟩
      have hv_eq : (x - (hexStart c k).1).toNat = v := by simp [hexStart]; omega
      rw [hv_eq]; omega
  simp_rw [eastStepCount_eq_ite_hasEastAt]
  by_cases hH : ((lozengeTilingEquivBoxPlanePartition a b c).symm π).HasHorizAt x y
  · rw [ite_eq_left hH]
    obtain ⟨u, hu, v, hv, hx, hy⟩ :=
      (hasHorizAt_lozengeTilingEquivBoxPlanePartition_symm π x y).mp hH
    let k₀ : Fin a := ⟨a - 1 - u, by omega⟩
    have hk₀ : HasEastAt x (-y) (hexStart c k₀) ((boxPPToDisjointPaths a b c π).1 k₀).steps := by
      rw [hiff k₀]; refine ⟨v, hv, ?_, ?_⟩
      · dsimp [k₀]; rw [show a - 1 - (a - 1 - u) = u by omega]; exact hx
      · dsimp [k₀]; rw [show a - 1 - (a - 1 - u) = u by omega]; exact hy
    have huniq : ∀ k : Fin a,
        HasEastAt x (-y) (hexStart c k) ((boxPPToDisjointPaths a b c π).1 k).steps → k = k₀ := by
      intro k hk
      by_contra hne
      have hp_mem : ∀ r : Fin a,
          HasEastAt x (-y) (hexStart c r) ((boxPPToDisjointPaths a b c π).1 r).steps →
          (x, -y) ∈ ((boxPPToDisjointPaths a b c π).1 r).vertices := fun r hr ↦ by
        obtain ⟨hdom, heq⟩ := (hasEastAt_path_iff _ x (-y)).mp hr
        rw [LatticePath.mem_vertices_iff]
        have hym : ((boxPPToDisjointPaths a b c π).1 r).yMax x = -y := by
          rw [LatticePath.yMax_def, dite_eq_left hdom, heq]
        refine ⟨hdom.1, le_of_lt hdom.2, ?_, le_of_eq hym.symm⟩
        rw [← hym]; exact ((boxPPToDisjointPaths a b c π).1 r).yMin_le_yMax x
      exact (boxPPToDisjointPaths a b c π).2 k k₀ hne (x, -y) (hp_mem k hk) (hp_mem k₀ hk₀)
    have hsum_eq : ∑ k : Fin a,
        ((if HasEastAt x (-y) (hexStart c k) ((boxPPToDisjointPaths a b c π).1 k).steps
          then 1 else 0 : ℕ) : ℚ) =
        ∑ k : Fin a, if k = k₀ then 1 else 0 :=
      sum_congr rfl fun k _ ↦ by
        by_cases hk : HasEastAt x (-y) (hexStart c k) ((boxPPToDisjointPaths a b c π).1 k).steps
        · rw [ite_eq_left hk, ite_eq_left (huniq k hk)]; rfl
        · rw [ite_eq_right hk, ite_eq_right (fun heq : k = k₀ ↦ hk (heq ▸ hk₀))]; rfl
    rw [hsum_eq, sum_ite_eq', ite_eq_left (mem_univ k₀)]
  · rw [ite_eq_right hH]
    symm; refine sum_eq_zero fun k _ ↦ ?_
    rw [ite_eq_right, Nat.cast_zero]
    intro hk
    obtain ⟨v, hv, hx, hy⟩ := (hiff k).mp hk
    exact hH ((hasHorizAt_lozengeTilingEquivBoxPlanePartition_symm π x y).mpr
      ⟨a - 1 - k.val, by omega, v, hv, hx, hy⟩)

/-! ### Exported Hexagon LGV Matrix and One-Edge Adjugate Correlation Formula -/

/-- The $a \times a$ LGV binomial path-count matrix $M^0_{k, l} = \binom{b + c}{b + l - k}$ for
non-intersecting lattice paths in $H_{a,b,c}$. -/
noncomputable def hexLGVMatrix (a b c : ℕ) : Matrix (Fin a) (Fin a) ℚ :=
  Matrix.of fun k l ↦ intBinom ((b : ℤ) + c) ((b : ℤ) + l.val - k.val)

/-- Definitional unfolding of `hexLGVMatrix`. -/
theorem hexLGVMatrix_apply (a b c : ℕ) (k l : Fin a) :
    hexLGVMatrix a b c k l = intBinom ((b : ℤ) + c) ((b : ℤ) + l.val - k.val) := by rfl

private theorem card_path_matrix_eq_hexLGVMatrix (a b c : ℕ) :
    (Matrix.of fun k l : Fin a ↦
      (Fintype.card (LatticePath (hexStart c k) (hexEnd b l)) : ℚ)) = hexLGVMatrix a b c := by
  ext k l; simp only [of_apply, hexLGVMatrix_apply]
  rw [card_latticePath_eq_intBinom_of_sum_nonneg (by simp only [hexStart, hexEnd]; omega)]
  congr 1 <;> simp only [hexStart, hexEnd] <;> ring

/-- Determinant of `hexLGVMatrix a b c` equals the number of lozenge tilings of $H_{a,b,c}$. -/
theorem det_hexLGVMatrix (a b c : ℕ) :
    (hexLGVMatrix a b c).det = (Fintype.card (LozengeTiling a b c) : ℚ) := by
  rw [← card_path_matrix_eq_hexLGVMatrix,
    ← card_disjointPaths_eq_det (hexStart_strict_SE c) (hexEnd_strict_SE b),
    ← Fintype.card_congr (boxPPToDisjointPaths a b c),
    ← Fintype.card_congr (lozengeTilingEquivBoxPlanePartition a b c)]

/-- `hexLGVMatrix a b c` has nonzero determinant for all $a, b, c \in \mathbb{N}$. -/
theorem det_hexLGVMatrix_ne_zero (a b c : ℕ) : (hexLGVMatrix a b c).det ≠ 0 := by
  rw [det_hexLGVMatrix]; exact Nat.cast_ne_zero.mpr (card_lozengeTiling_pos a b c).ne'

/-- Within the diagonal band $1 - c \le x - y \le b$, `hexHorizProb a b c x y` is given by the
adjugate bilinear form of `hexLGVMatrix a b c` against the split binomial path-count vectors. -/
theorem hexHorizProb_eq_adjugate_bilinear {a b c : ℕ} {x y : ℤ}
    (hcy : 1 - (c : ℤ) ≤ x - y) (hbx : x - y ≤ (b : ℤ)) :
    hexHorizProb a b c x y =
      (∑ r : Fin a, ∑ l : Fin a, (hexLGVMatrix a b c).adjugate l r *
        (intBinom ((c : ℤ) + x - y - 1) (x - 1 - r.val) *
          intBinom ((b : ℤ) - x + y) ((b : ℤ) + l.val - x))) /
        (hexLGVMatrix a b c).det := by
  classical
  rw [hexHorizProb_def, ← det_hexLGVMatrix]
  congr 1
  have hnum : (((univ : Finset (LozengeTiling a b c)).filter
      fun T ↦ T.HasHorizAt x y).card : ℚ) =
      ∑ P : {P : ∀ k : Fin a, LatticePath (hexStart c k) (hexEnd b k) //
        PairwiseDisjointVerts P},
        ∑ k : Fin a, (eastStepCount x (-y) (hexStart c k) (P.1 k).steps : ℚ) := by
    rw [card_filter, Nat.cast_sum]
    simp_rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    have e1 := Fintype.sum_equiv (lozengeTilingEquivBoxPlanePartition a b c)
      (fun T ↦ if T.HasHorizAt x y then (1 : ℚ) else 0)
      (fun π ↦ if ((lozengeTilingEquivBoxPlanePartition a b c).symm π).HasHorizAt x y
        then (1 : ℚ) else 0)
      (fun T ↦ by rw [Equiv.symm_apply_apply])
    rw [e1]
    simp_rw [hasHorizAt_eq_sum_eastStepCount]
    exact Fintype.sum_equiv (boxPPToDisjointPaths a b c) _ _ (fun _ ↦ rfl)
  rw [hnum]
  have hcorr := sum_disjointPaths_eastStepCount_eq_adjugate
    (hexStart_strict_SE (a := a) c) (hexEnd_strict_SE (a := a) b) x (-y)
  dsimp only at hcorr
  rw [hcorr, card_path_matrix_eq_hexLGVMatrix]
  refine sum_congr rfl fun r _ ↦ sum_congr rfl fun l _ ↦ ?_
  congr 1
  have hvp : (Fintype.card (LatticePath (hexStart c r) (x, -y)) : ℚ) =
      intBinom ((c : ℤ) + x - y - 1) (x - 1 - r.val) := by
    rw [card_latticePath_eq_intBinom_of_sum_nonneg (by simp only [hexStart]; omega)]
    congr 1 <;> simp only [hexStart] <;> ring
  have hwp : (Fintype.card (LatticePath (x + 1, -y) (hexEnd b l)) : ℚ) =
      intBinom ((b : ℤ) - x + y) ((b : ℤ) + l.val - x) := by
    rw [card_latticePath_eq_intBinom_of_sum_nonneg (by simp only [hexEnd]; omega)]
    congr 1 <;> simp only [hexEnd] <;> ring
  rw [hvp, hwp]

end Papers.arxiv_2607_10449

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aidan Dunkelberg, "One and Seven-Eighths
   Divisibility Problems of Propp", arXiv:2609.38493, https://arxiv.org/abs/2609.38493. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.WeightedMatching.Basic
public import PaperLib.Combinatorics.WeightedMatching.ReflectiveSymmetry
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Papers.arxiv_2609_38493.Defs

import PaperLib.Combinatorics.WeightedMatching.ReflectiveFactorization
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Problem 30: Power-of-Two Divisibility for $T_n$

This module formalizes the power-of-two divisibility theorem for the isosceles right triangle
graph with extra edges $T_n$ from Section 2 of Dunkelberg's *One and Seven-Eighths Divisibility
Problems of Propp* (`arXiv:2609.38493`), covering both congruence cases $n \equiv 0 \pmod 4$ and
$n \equiv 3 \pmod 4$ as well as the small concrete witnesses at $n = 4$ and $n = 3$.

## Main declarations

1. **Case $n \equiv 0 \pmod 4$ via Ciucu's reflective factorization**:
   - `IsoscelesPosVertex`, `isoscelesSplitEquiv`, `isoscelesSplitWeight`: decomposition of $T_{4k}$
     into upper-half vertices, `2 * k` symmetry-axis vertices, and reflected lower-half vertices.
   - `isoscelesSplitWeight_isReflectiveSymmetric`,
     `isoscelesSplitWeight_hasUpperHalfPlaneEmbedding`: reflective symmetry and straight-line
     upper-half-plane embedding of $T_{4k}$.
   - `isoscelesReducedGraph`, `isoscelesReducedGraph_perfectMatchingCount_eq`,
     `isoscelesTriangleGraph_perfectMatchingCount_eq_two_pow_mul_reduced`,
     `isoscelesTriangleGraph_two_pow_dvd`: equinumerosity of the $2^k$ reduced subgraphs, the
     factorization $\mathrm{M}(T_{4k}) = 2^k \mathrm{M}(R)$, and $2^{n/4} \mid \mathrm{M}(T_n)$.
   - `isoscelesReducedGraph_one_perfectMatchingCount`, `isoscelesReducedGraph_one_odd`,
     `isoscelesTriangleGraph_four_perfectMatchingCount`: concrete $n = 4$ witness showing
     $\mathrm{M}(T_4) = 6 = 2^1 \cdot 3$ with an odd reduced subgraph count.
2. **Case $n \equiv 3 \pmod 4$ via symmetric matching involution**:
   - `ValidIsoscelesMatching`, `card_validIsoscelesMatching`, `reflectValidMatching`,
     `reflectValidMatching_involutive`: the valid perfect matchings of $T_n$ and the reflection
     involution induced by `isoscelesReflect n`.
   - `symmIsoscelesMatching`, `reflectValidMatching_symmIsoscelesMatching`,
     `eq_symmIsoscelesMatching_of_reflectValidMatching_eq`: explicit construction and uniqueness
     of the fixed point of `reflectValidMatching` on $T_{4k+3}$.
   - `isoscelesTriangleGraph_odd_of_mod_four_eq_three`, `isoscelesTriangleGraph_not_two_dvd`:
     oddness of $\mathrm{M}(T_{4k+3})$ and non-divisibility $2 \nmid \mathrm{M}(T_n)$ for
     $n \equiv 3 \pmod 4$.
3. **Combined Theorem and $n = 3$ concrete check**:
   - `problem30_power_of_two`, `isoscelesTriangleGraph_three_perfectMatchingCount`.

## Source correspondence

- `arXiv:2609.38493`, Section 2 (`oneandseveneights.tex`, lines 134–167):
  - Lemma `\label{reduced}` applied to $T_{4k}$: `isoscelesReducedGraph_perfectMatchingCount_eq`.
  - Equation `\label{teven}`:
    `isoscelesTriangleGraph_perfectMatchingCount_eq_two_pow_mul_reduced`.
  - Theorem `\label{two}` (`n ≡ 0 mod 4`, `n ≡ 3 mod 4`, combined):
    `isoscelesTriangleGraph_two_pow_dvd`, `isoscelesTriangleGraph_not_two_dvd`,
    `problem30_power_of_two`.
  - Remark 1 (`n = 4` witness) and `n = 3` concrete check:
    `isoscelesReducedGraph_one_perfectMatchingCount`, `isoscelesReducedGraph_one_odd`,
    `isoscelesTriangleGraph_four_perfectMatchingCount`,
    `isoscelesTriangleGraph_three_perfectMatchingCount`.

## Formalization Notes

None.
-/

public section

open Finset

namespace Papers.arxiv_2609_38493

/-! ### 1. Case $n \equiv 0 \pmod 4$ via Ciucu's Reflective Factorization -/

section ModFourZero

/-- Upper-half-plane vertices of $T_{4k}$: vertices `(x, y)` satisfying `x + y + 1 < 4 * k`. -/
abbrev IsoscelesPosVertex (k : ℕ) : Type :=
  {v : IsoscelesVertex (4 * k) // v.1.1.1 + v.1.2.1 + 1 < 4 * k}

/-- Decomposition of `IsoscelesVertex (4 * k)` into upper-half vertices `IsoscelesPosVertex k`,
symmetry-axis vertices `Fin (2 * k)` ordered by `x`-coordinate, and reflected lower-half vertices.
-/
@[expose] def isoscelesSplitEquiv (k : ℕ) :
    IsoscelesVertex (4 * k) ≃ IsoscelesPosVertex k ⊕ Fin (2 * k) ⊕ IsoscelesPosVertex k where
  toFun v :=
    if h1 : v.1.1.1 + v.1.2.1 + 1 < 4 * k then Sum.inl ⟨v, h1⟩
    else if h2 : v.1.1.1 + v.1.2.1 + 1 = 4 * k then
      Sum.inr (Sum.inl ⟨v.1.1.1, by have hle : v.1.1.1 ≤ v.1.2.1 := v.2; omega⟩)
    else Sum.inr (Sum.inr ⟨isoscelesReflect (4 * k) v, by
      have hle : v.1.1.1 ≤ v.1.2.1 := v.2; have hlt : v.1.2.1 < 4 * k := v.1.2.isLt
      simp only [isoscelesReflect_apply_fst, isoscelesReflect_apply_snd]; omega⟩)
  invFun
    | Sum.inl u => u.1
    | Sum.inr (Sum.inl m) =>
      ⟨(⟨m.1, by have hm := m.isLt; omega⟩, ⟨4 * k - 1 - m.1, by have hm := m.isLt; omega⟩),
        Fin.mk_le_mk.mpr (by have hm := m.isLt; omega)⟩
    | Sum.inr (Sum.inr u) => isoscelesReflect (4 * k) u.1
  left_inv v := by
    dsimp only; split_ifs with h1 h2
    · rfl
    · exact Subtype.ext (Prod.ext rfl (Fin.ext (by change 4 * k - 1 - v.1.1.1 = v.1.2.1; omega)))
    · exact isoscelesReflect_involutive (4 * k) v
  right_inv z := by
    rcases z with u | (m | u)
    · dsimp only; rw [dite_eq_left u.2]
    · have hm := m.isLt; dsimp only; rw [dite_eq_right (by omega), dite_eq_left (by omega)]
    · have hu1 := u.2; have hu2 := u.1.1.2.isLt; have hu_le := u.1.2; dsimp only
      rw [dite_eq_right
          (by simp only [isoscelesReflect_apply_fst, isoscelesReflect_apply_snd]; omega),
        dite_eq_right
          (by simp only [isoscelesReflect_apply_fst, isoscelesReflect_apply_snd]; omega)]
      exact congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext (isoscelesReflect_involutive (4 * k) u.1))

@[simp]
theorem isoscelesSplitEquiv_symm_inl (k : ℕ) (u : IsoscelesPosVertex k) :
    (isoscelesSplitEquiv k).symm (Sum.inl u) = u.1 := rfl

@[simp]
theorem isoscelesSplitEquiv_symm_inr (k : ℕ) (u : IsoscelesPosVertex k) :
    (isoscelesSplitEquiv k).symm (Sum.inr (Sum.inr u)) = isoscelesReflect (4 * k) u.1 := rfl

@[simp]
theorem isoscelesSplitEquiv_symm_axis_fst (k : ℕ) (m : Fin (2 * k)) :
    ((isoscelesSplitEquiv k).symm (Sum.inr (Sum.inl m))).1.1.1 = m.1 := rfl

@[simp]
theorem isoscelesSplitEquiv_symm_axis_snd (k : ℕ) (m : Fin (2 * k)) :
    ((isoscelesSplitEquiv k).symm (Sum.inr (Sum.inl m))).1.2.1 = 4 * k - 1 - m.1 := rfl

private lemma isoscelesSplitEquiv_symm_reflectSymm (k : ℕ)
    (x : IsoscelesPosVertex k ⊕ Fin (2 * k) ⊕ IsoscelesPosVertex k) :
    (isoscelesSplitEquiv k).symm (WeightedGraph.reflectSymm x) =
      isoscelesReflect (4 * k) ((isoscelesSplitEquiv k).symm x) := by
  rcases x with u | (m | u)
  · rfl
  · rw [WeightedGraph.reflectSymm_axis]
    refine ((isoscelesReflect_eq_self_iff (4 * k) _).mpr ?_).symm
    have hm : m.1 < 2 * k := m.isLt
    simp only [isoscelesSplitEquiv_symm_axis_fst, isoscelesSplitEquiv_symm_axis_snd]; omega
  · exact (isoscelesReflect_involutive (4 * k) u.1).symm

/-- Edge weight of $T_{4k}$ pulled back along `(isoscelesSplitEquiv k).symm`. -/
@[expose] noncomputable def isoscelesSplitWeight (k : ℕ) :
    WeightedGraph.EdgeWeight (IsoscelesPosVertex k ⊕ Fin (2 * k) ⊕ IsoscelesPosVertex k) ℤ :=
  ((isoscelesTriangleGraph (4 * k)).toEdgeWeight ℤ).comap (isoscelesSplitEquiv k).symm

theorem isoscelesSplitWeight_def (k : ℕ) :
    isoscelesSplitWeight k =
      ((isoscelesTriangleGraph (4 * k)).toEdgeWeight ℤ).comap (isoscelesSplitEquiv k).symm :=
  rfl

@[simp]
theorem isoscelesSplitWeight_weight (k : ℕ)
    (u v : IsoscelesPosVertex k ⊕ Fin (2 * k) ⊕ IsoscelesPosVertex k) :
    (isoscelesSplitWeight k).weight u v =
      if (isoscelesTriangleGraph (4 * k)).Adj
          ((isoscelesSplitEquiv k).symm u) ((isoscelesSplitEquiv k).symm v) then 1 else 0 := by
  rw [isoscelesSplitWeight_def, WeightedGraph.EdgeWeight.comap_weight,
    SimpleGraph.toEdgeWeight_weight]

/-- `isoscelesSplitWeight k` satisfies reflective symmetry across `Fin (2 * k)`. -/
theorem isoscelesSplitWeight_isReflectiveSymmetric (k : ℕ) :
    WeightedGraph.IsReflectiveSymmetric (isoscelesSplitWeight k) where
  symm_weight u v := by
    simp only [isoscelesSplitWeight_weight, isoscelesSplitEquiv_symm_reflectSymm,
      isoscelesReflect_adj]
  axis_zero m₁ m₂ := by
    rw [isoscelesSplitWeight_weight]
    split_ifs with hadj
    · exfalso; rw [isoscelesTriangleGraph_adj] at hadj
      rcases hadj with ⟨hne, hx, hy, hdiag⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff,
        isoscelesSplitEquiv_symm_axis_fst, isoscelesSplitEquiv_symm_axis_snd] at hx hy
      have hm₁ : m₁.1 < 2 * k := m₁.isLt; have hm₂ : m₂.1 < 2 * k := m₂.isLt
      rcases hdiag with hfx | hfy | heven
      · have hfx' := congrArg Fin.val hfx; simp only [isoscelesSplitEquiv_symm_axis_fst] at hfx'
        exact hne (Subtype.ext (Prod.ext hfx (Fin.ext (by
          simp only [isoscelesSplitEquiv_symm_axis_snd]; omega))))
      · have hfy' := congrArg Fin.val hfy; simp only [isoscelesSplitEquiv_symm_axis_snd] at hfy'
        exact hne (Subtype.ext (Prod.ext (Fin.ext (by
          simp only [isoscelesSplitEquiv_symm_axis_fst]; omega)) hfy))
      · rw [Nat.even_iff] at heven
        simp only [isoscelesSplitEquiv_symm_axis_fst, isoscelesSplitEquiv_symm_axis_snd] at heven
        omega
    · rfl
  cross_zero u v huv := by
    rw [isoscelesSplitWeight_weight]
    split_ifs with hadj
    · exfalso; apply huv; rw [isoscelesTriangleGraph_adj] at hadj
      rcases hadj with ⟨_, hx, hy, _⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, isoscelesSplitEquiv_symm_inl,
        isoscelesSplitEquiv_symm_inr, isoscelesReflect_apply_fst,
        isoscelesReflect_apply_snd] at hx hy
      have hu := u.2; have hv := v.2; have hv2 := v.1.1.2.isLt; have hu2 := u.1.1.2.isLt
      have hv_le := v.1.2; have hu_le := u.1.2
      exact Subtype.ext (Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))))
    · rfl

private noncomputable def isoPos (k : ℕ) (v : IsoscelesVertex (4 * k)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(v.1.1.1 : ℝ) - (v.1.2.1 : ℝ),
    ((4 * (k : ℤ) - 1 - v.1.1.1 - v.1.2.1 : ℤ) : ℝ)]

private lemma isoPos_ofLp_zero (k : ℕ) (v : IsoscelesVertex (4 * k)) :
    (isoPos k v).ofLp 0 = (v.1.1.1 : ℝ) - (v.1.2.1 : ℝ) := rfl

private lemma isoPos_ofLp_one (k : ℕ) (v : IsoscelesVertex (4 * k)) :
    (isoPos k v).ofLp 1 = 4 * (k : ℝ) - 1 - (v.1.1.1 : ℝ) - (v.1.2.1 : ℝ) := by
  dsimp [isoPos]; push_cast; ring

private noncomputable def isoPullbackX (k : ℕ) (q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (q.ofLp 0 - q.ofLp 1 + (4 * (k : ℝ) - 1)) / 2

private noncomputable def isoPullbackY (k : ℕ) (q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ((4 * (k : ℝ) - 1) - q.ofLp 0 - q.ofLp 1) / 2

private lemma isoPullbackX_isoPos (k : ℕ) (v : IsoscelesVertex (4 * k)) :
    isoPullbackX k (isoPos k v) = (v.1.1.1 : ℝ) := by
  dsimp only [isoPullbackX]; rw [isoPos_ofLp_zero, isoPos_ofLp_one]; ring

private lemma isoPullbackY_isoPos (k : ℕ) (v : IsoscelesVertex (4 * k)) :
    isoPullbackY k (isoPos k v) = (v.1.2.1 : ℝ) := by
  dsimp only [isoPullbackY]; rw [isoPos_ofLp_zero, isoPos_ofLp_one]; ring

private noncomputable def isoSegParam (p q : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  (1 - t) • p + t • q

private lemma isoSegParam_zero (p q : EuclideanSpace ℝ (Fin 2)) :
    isoSegParam p q 0 = p := by simp [isoSegParam]

private lemma isoSegParam_one (p q : EuclideanSpace ℝ (Fin 2)) :
    isoSegParam p q 1 = q := by simp [isoSegParam]

private lemma isoSegParam_mem_segment {p q : EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : isoSegParam p q t ∈ segment ℝ p q :=
  ⟨1 - t, t, by linarith, ht0, by ring, rfl⟩

private lemma mem_segment_iff_isoSegParam {p q z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ segment ℝ p q ↔ ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ isoSegParam p q t = z := by
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨b, hb, by linarith, ?_⟩
    simp [isoSegParam, show 1 - b = a by linarith]
  · rintro ⟨t, ht0, ht1, rfl⟩
    exact isoSegParam_mem_segment ht0 ht1

private lemma isoPullbackX_segParam (k : ℕ) (p q : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    isoPullbackX k (isoSegParam p q t) =
      (1 - t) * isoPullbackX k p + t * isoPullbackX k q := by
  dsimp only [isoPullbackX, isoSegParam]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

private lemma isoPullbackY_segParam (k : ℕ) (p q : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    isoPullbackY k (isoSegParam p q t) =
      (1 - t) * isoPullbackY k p + t * isoPullbackY k q := by
  dsimp only [isoPullbackY, isoSegParam]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

private lemma isoPos_injective (k : ℕ) : Function.Injective (isoPos k) := by
  intro u v huv
  have hx : (u.1.1.1 : ℝ) = (v.1.1.1 : ℝ) := by
    simpa only [isoPullbackX_isoPos] using congrArg (isoPullbackX k) huv
  have hy : (u.1.2.1 : ℝ) = (v.1.2.1 : ℝ) := by
    simpa only [isoPullbackY_isoPos] using congrArg (isoPullbackY k) huv
  exact Subtype.ext (Prod.ext (Fin.ext (Nat.cast_injective hx)) (Fin.ext (Nat.cast_injective hy)))

private lemma isosceles_adj_coord_diff {n : ℕ} {u v : IsoscelesVertex n}
    (h : (isoscelesTriangleGraph n).Adj u v) :
    (u.1.1.1 = v.1.1.1 ∨ v.1.1.1 = u.1.1.1 + 1 ∨ u.1.1.1 = v.1.1.1 + 1) ∧
    (u.1.2.1 = v.1.2.1 ∨ v.1.2.1 = u.1.2.1 + 1 ∨ u.1.2.1 = v.1.2.1 + 1) := by
  rw [isoscelesTriangleGraph_adj] at h
  rcases h with ⟨_, hx, hy, _⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy; constructor <;> omega

private lemma unit_interval_nat_eq {a b c : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hb : b = a + 1 ∨ a = b + 1) (hc : (c : ℝ) = (1 - t) * a + t * b) : t = 0 ∨ t = 1 := by
  rcases hb with rfl | rfl
  · have h' : (c : ℝ) = (a : ℝ) + t := by rw [hc]; push_cast; ring
    have hc1 : a ≤ c := by exact_mod_cast (by linarith : (a : ℝ) ≤ c)
    have hc2 : c ≤ a + 1 := by exact_mod_cast (by push_cast; linarith : (c : ℝ) ≤ ↑(a + 1))
    rcases Nat.le_or_eq_of_le_succ hc2 with h1 | h1
    · left; have hzc : (c : ℝ) = a := Nat.cast_inj.mpr (by omega); linarith
    · right; have hzc : (c : ℝ) = a + 1 := by exact_mod_cast (by omega : c = a + 1)
      linarith
  · have h' : (c : ℝ) = (b : ℝ) + (1 - t) := by rw [hc]; push_cast; ring
    have hc1 : b ≤ c := by exact_mod_cast (by linarith : (b : ℝ) ≤ c)
    have hc2 : c ≤ b + 1 := by exact_mod_cast (by push_cast; linarith : (c : ℝ) ≤ ↑(b + 1))
    rcases Nat.le_or_eq_of_le_succ hc2 with h1 | h1
    · right; have hzc : (c : ℝ) = b := Nat.cast_inj.mpr (by omega); linarith
    · left; have hzc : (c : ℝ) = b + 1 := by exact_mod_cast (by omega : c = b + 1)
      linarith

private lemma isoPos_not_mem_segment {k : ℕ} {u v z : IsoscelesVertex (4 * k)}
    (hadj : (isoscelesTriangleGraph (4 * k)).Adj u v) (hzu : z ≠ u) (hzv : z ≠ v) :
    isoPos k z ∉ segment ℝ (isoPos k u) (isoPos k v) := by
  intro hmem
  obtain ⟨t, ht0, ht1, ht⟩ := mem_segment_iff_isoSegParam.mp hmem
  have hx := congrArg (isoPullbackX k) ht; have hy := congrArg (isoPullbackY k) ht
  simp only [isoPullbackX_segParam, isoPullbackX_isoPos,
    isoPullbackY_segParam, isoPullbackY_isoPos] at hx hy
  obtain ⟨hdx, hdy⟩ := isosceles_adj_coord_diff hadj
  have ht01 : t = 0 ∨ t = 1 := by
    by_cases hux : u.1.1.1 = v.1.1.1
    · have huy : u.1.2.1 ≠ v.1.2.1 := fun heq ↦
        hadj.ne (Subtype.ext (Prod.ext (Fin.ext hux) (Fin.ext heq)))
      exact unit_interval_nat_eq ht0 ht1 (hdy.resolve_left huy) hy.symm
    · exact unit_interval_nat_eq ht0 ht1 (hdx.resolve_left hux) hx.symm
  rcases ht01 with rfl | rfl
  · rw [isoSegParam_zero] at ht; exact hzu (isoPos_injective k ht.symm)
  · rw [isoSegParam_one] at ht; exact hzv (isoPos_injective k ht.symm)

private lemma open_unit_interval_bounds {p q : ℕ} {u Y : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (hpq : q = p + 1 ∨ p = q + 1) (hY : Y = (1 - u) * p + u * q) :
    ((min p q : ℕ) : ℝ) < Y ∧ Y < ((min p q : ℕ) : ℝ) + 1 := by
  rcases hpq with rfl | rfl
  · rw [min_eq_left (Nat.le_succ p)]
    have h' : Y = (p : ℝ) + u := by rw [hY]; push_cast; ring
    exact ⟨by linarith, by linarith⟩
  · rw [min_eq_right (Nat.le_succ q)]
    have h' : Y = (q : ℝ) + (1 - u) := by rw [hY]; push_cast; ring
    exact ⟨by linarith, by linarith⟩

private lemma open_unit_interval_match {a b c d : ℕ} {s t X : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (ht0 : 0 < t) (ht1 : t < 1)
    (hab : b = a + 1 ∨ a = b + 1) (hcd : d = c + 1 ∨ c = d + 1)
    (hX1 : X = (1 - s) * a + s * b) (hX2 : X = (1 - t) * c + t * d) : min a b = min c d := by
  have hb1 := open_unit_interval_bounds hs0 hs1 hab hX1
  have hb2 := open_unit_interval_bounds ht0 ht1 hcd hX2
  have hlt1 : min a b < min c d + 1 := by exact_mod_cast hb1.1.trans hb2.2
  have hlt2 : min c d < min a b + 1 := by exact_mod_cast hb2.1.trans hb1.2
  omega

private lemma open_unit_interval_ne_nat {a b c : ℕ} {s X : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hab : b = a + 1 ∨ a = b + 1)
    (hX1 : X = (1 - s) * a + s * b) (hX2 : X = (c : ℝ)) : False := by
  have hb1 := open_unit_interval_bounds hs0 hs1 hab hX1
  rw [hX2] at hb1; have hnat : min a b < c ∧ c < min a b + 1 := by exact_mod_cast hb1
  omega

private lemma isosceles_segment_disjoint {k : ℕ} {u₁ v₁ u₂ v₂ : IsoscelesVertex (4 * k)}
    (h1 : (isoscelesTriangleGraph (4 * k)).Adj u₁ v₁)
    (h2 : (isoscelesTriangleGraph (4 * k)).Adj u₂ v₂)
    (h11 : u₁ ≠ u₂) (h12 : u₁ ≠ v₂) (h21 : v₁ ≠ u₂) (h22 : v₁ ≠ v₂) :
    Disjoint (segment ℝ (isoPos k u₁) (isoPos k v₁))
      (segment ℝ (isoPos k u₂) (isoPos k v₂)) := by
  rw [Set.disjoint_left]; intro q hq1 hq2
  obtain ⟨s, hs0', hs1', rfl⟩ := mem_segment_iff_isoSegParam.mp hq1
  obtain ⟨t, ht0', ht1', ht⟩ := mem_segment_iff_isoSegParam.mp hq2
  have hs0 : (0 : ℝ) < s := lt_of_le_of_ne hs0' fun h ↦ by
    rw [h.symm, isoSegParam_zero] at ht
    exact isoPos_not_mem_segment h2 h11 h12 (ht ▸ isoSegParam_mem_segment ht0' ht1')
  have hs1 : s < 1 := lt_of_le_of_ne hs1' fun h ↦ by
    rw [h, isoSegParam_one] at ht
    exact isoPos_not_mem_segment h2 h21 h22 (ht ▸ isoSegParam_mem_segment ht0' ht1')
  have ht0 : (0 : ℝ) < t := lt_of_le_of_ne ht0' fun h ↦ by
    rw [h.symm, isoSegParam_zero] at ht
    exact isoPos_not_mem_segment h1 h11.symm h21.symm
      (ht.symm ▸ isoSegParam_mem_segment hs0' hs1')
  have ht1 : t < 1 := lt_of_le_of_ne ht1' fun h ↦ by
    rw [h, isoSegParam_one] at ht
    exact isoPos_not_mem_segment h1 h12.symm h22.symm
      (ht.symm ▸ isoSegParam_mem_segment hs0' hs1')
  have hX := congrArg (isoPullbackX k) ht; have hY := congrArg (isoPullbackY k) ht
  simp only [isoPullbackX_segParam, isoPullbackX_isoPos,
    isoPullbackY_segParam, isoPullbackY_isoPos] at hX hY
  obtain ⟨hdx1, hdy1⟩ := isosceles_adj_coord_diff h1
  obtain ⟨hdx2, hdy2⟩ := isosceles_adj_coord_diff h2
  have hsq_eq {a₁ b₁ a₂ b₂ : ℕ} (ha₁ : b₁ = a₁ + 1 ∨ a₁ = b₁ + 1)
      (ha₂ : b₂ = a₂ + 1 ∨ a₂ = b₂ + 1) (hmin : min a₁ b₁ = min a₂ b₂) :
      (a₁ = a₂ ∧ b₁ = b₂) ∨ (a₁ = b₂ ∧ b₁ = a₂) := by omega
  by_cases hx1 : u₁.1.1.1 = v₁.1.1.1 <;> by_cases hx2 : u₂.1.1.1 = v₂.1.1.1
  · have hx_eq : u₁.1.1.1 = u₂.1.1.1 := by
      have hs_eq : (1 - (s : ℝ)) * u₁.1.1.1 + s * v₁.1.1.1 = u₁.1.1.1 := by rw [hx1]; ring
      have ht_eq : (1 - (t : ℝ)) * u₂.1.1.1 + t * v₂.1.1.1 = u₂.1.1.1 := by rw [hx2]; ring
      exact Nat.cast_injective (hs_eq.symm.trans (hX.symm.trans ht_eq))
    have hy1 : u₁.1.2.1 ≠ v₁.1.2.1 := fun heq ↦
      h1.ne (Subtype.ext (Prod.ext (Fin.ext hx1) (Fin.ext heq)))
    have hy2 : u₂.1.2.1 ≠ v₂.1.2.1 := fun heq ↦
      h2.ne (Subtype.ext (Prod.ext (Fin.ext hx2) (Fin.ext heq)))
    have hmin := open_unit_interval_match hs0 hs1 ht0 ht1
      (hdy1.resolve_left hy1) (hdy2.resolve_left hy2) rfl hY.symm
    rcases hsq_eq (hdy1.resolve_left hy1) (hdy2.resolve_left hy2) hmin with
      ⟨hy_u, _⟩ | ⟨hy_u, _⟩
    · exact h11 (Subtype.ext (Prod.ext (Fin.ext hx_eq) (Fin.ext hy_u)))
    · exact h12 (Subtype.ext (Prod.ext (Fin.ext (hx_eq.trans hx2)) (Fin.ext hy_u)))
  · have hs_eq : (1 - (s : ℝ)) * u₁.1.1.1 + s * v₁.1.1.1 = u₁.1.1.1 := by rw [hx1]; ring
    exact open_unit_interval_ne_nat ht0 ht1 (hdx2.resolve_left hx2) rfl
      (by rw [hX, hs_eq]) (c := u₁.1.1.1)
  · have ht_eq : (1 - (t : ℝ)) * u₂.1.1.1 + t * v₂.1.1.1 = u₂.1.1.1 := by rw [hx2]; ring
    exact open_unit_interval_ne_nat hs0 hs1 (hdx1.resolve_left hx1) rfl
      (by rw [← hX, ht_eq]) (c := u₂.1.1.1)
  · have hminX := open_unit_interval_match hs0 hs1 ht0 ht1
      (hdx1.resolve_left hx1) (hdx2.resolve_left hx2) rfl hX.symm
    by_cases hy1 : u₁.1.2.1 = v₁.1.2.1 <;> by_cases hy2 : u₂.1.2.1 = v₂.1.2.1
    · have hy_eq : u₁.1.2.1 = u₂.1.2.1 := by
        have hs_eq : (1 - (s : ℝ)) * u₁.1.2.1 + s * v₁.1.2.1 = u₁.1.2.1 := by rw [hy1]; ring
        have ht_eq : (1 - (t : ℝ)) * u₂.1.2.1 + t * v₂.1.2.1 = u₂.1.2.1 := by rw [hy2]; ring
        exact Nat.cast_injective (hs_eq.symm.trans (hY.symm.trans ht_eq))
      rcases hsq_eq (hdx1.resolve_left hx1) (hdx2.resolve_left hx2) hminX with
        ⟨hx_u, _⟩ | ⟨hx_u, _⟩
      · exact h11 (Subtype.ext (Prod.ext (Fin.ext hx_u) (Fin.ext hy_eq)))
      · exact h12 (Subtype.ext (Prod.ext (Fin.ext hx_u) (Fin.ext (hy_eq.trans hy2))))
    · have hs_eq : (1 - (s : ℝ)) * u₁.1.2.1 + s * v₁.1.2.1 = u₁.1.2.1 := by rw [hy1]; ring
      exact open_unit_interval_ne_nat ht0 ht1 (hdy2.resolve_left hy2) rfl
        (by rw [hY, hs_eq]) (c := u₁.1.2.1)
    · have ht_eq : (1 - (t : ℝ)) * u₂.1.2.1 + t * v₂.1.2.1 = u₂.1.2.1 := by rw [hy2]; ring
      exact open_unit_interval_ne_nat hs0 hs1 (hdy1.resolve_left hy1) rfl
        (by rw [← hY, ht_eq]) (c := u₂.1.2.1)
    · have hminY := open_unit_interval_match hs0 hs1 ht0 ht1
        (hdy1.resolve_left hy1) (hdy2.resolve_left hy2) rfl hY.symm
      have hev (u v : IsoscelesVertex (4 * k)) (hx : u.1.1.1 ≠ v.1.1.1)
          (hy : u.1.2.1 ≠ v.1.2.1) (h : (isoscelesTriangleGraph (4 * k)).Adj u v) :
          (u.1.1.1 + u.1.2.1) % 2 = 0 := by
        rw [isoscelesTriangleGraph_adj] at h
        rcases h.2.2.2 with heq | heq | heven
        · exact absurd (congrArg Fin.val heq) hx
        · exact absurd (congrArg Fin.val heq) hy
        · exact Nat.even_iff.mp heven
      have hev1 := hev u₁ v₁ hx1 hy1 h1; have hev2 := hev u₂ v₂ hx2 hy2 h2
      have hmem {a b : ℕ} (ha : a = min u₁.1.1.1 v₁.1.1.1 ∨ a = min u₁.1.1.1 v₁.1.1.1 + 1)
          (hb : b = min u₁.1.2.1 v₁.1.2.1 ∨ b = min u₁.1.2.1 v₁.1.2.1 + 1)
          (hev' : (a + b) % 2 = 0) :
          (a = u₁.1.1.1 ∧ b = u₁.1.2.1) ∨ (a = v₁.1.1.1 ∧ b = v₁.1.2.1) := by
        rcases hdx1.resolve_left hx1 with hpx | hpx <;>
          rcases hdy1.resolve_left hy1 with hpy | hpy <;> omega
      rcases hmem (by omega) (by omega) hev2 with ⟨hx_u, hy_u⟩ | ⟨hx_v, hy_v⟩
      · exact h11 (Subtype.ext (Prod.ext (Fin.ext hx_u.symm) (Fin.ext hy_u.symm)))
      · exact h21 (Subtype.ext (Prod.ext (Fin.ext hx_v.symm) (Fin.ext hy_v.symm)))

/-- Straight-line upper-half-plane planar embedding of `isoscelesSplitWeight k`. -/
theorem isoscelesSplitWeight_hasUpperHalfPlaneEmbedding (k : ℕ) :
    WeightedGraph.HasUpperHalfPlaneEmbedding (isoscelesSplitWeight k) := by
  let pos : IsoscelesPosVertex k ⊕ Fin (2 * k) ↪ EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun z ↦ isoPos k ((isoscelesSplitEquiv k).symm (WeightedGraph.upperEmbed z))
      inj' := fun z₁ z₂ hz ↦
        WeightedGraph.upperEmbed.injective
          ((isoscelesSplitEquiv k).symm.injective (isoPos_injective k hz)) }
  have pos_apply (z : IsoscelesPosVertex k ⊕ Fin (2 * k)) :
      pos z = isoPos k ((isoscelesSplitEquiv k).symm (WeightedGraph.upperEmbed z)) := rfl
  have hinj : Function.Injective (fun z : IsoscelesPosVertex k ⊕ Fin (2 * k) ↦
      (isoscelesSplitEquiv k).symm (WeightedGraph.upperEmbed z)) :=
    (isoscelesSplitEquiv k).symm.injective.comp WeightedGraph.upperEmbed.injective
  have hadj_of (u v : IsoscelesPosVertex k ⊕ Fin (2 * k))
      (huv : (isoscelesSplitWeight k).weight (WeightedGraph.upperEmbed u)
        (WeightedGraph.upperEmbed v) ≠ 0) :
      (isoscelesTriangleGraph (4 * k)).Adj
        ((isoscelesSplitEquiv k).symm (WeightedGraph.upperEmbed u))
        ((isoscelesSplitEquiv k).symm (WeightedGraph.upperEmbed v)) := by
    rw [isoscelesSplitWeight_weight] at huv
    by_cases h : (isoscelesTriangleGraph (4 * k)).Adj
        ((isoscelesSplitEquiv k).symm (WeightedGraph.upperEmbed u))
        ((isoscelesSplitEquiv k).symm (WeightedGraph.upperEmbed v))
    · exact h
    · rw [ite_eq_right h] at huv; exact absurd rfl huv
  refine WeightedGraph.hasUpperHalfPlaneEmbedding_of_segments (isoscelesSplitWeight k)
    (isoscelesSplitWeight_isReflectiveSymmetric k).axis_zero pos
    (fun m ↦ by
      rw [pos_apply, WeightedGraph.upperEmbed_inr, isoPos_ofLp_one,
        isoscelesSplitEquiv_symm_axis_fst, isoscelesSplitEquiv_symm_axis_snd]
      have hm := m.isLt
      have hcast : ((4 * k - 1 - m.1 : ℕ) : ℝ) = 4 * (k : ℝ) - 1 - (m.1 : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega : 1 ≤ 4 * k)]; push_cast; ring
      rw [hcast]; ring)
    (fun m₁ m₂ hm ↦ by
      dsimp only; rw [pos_apply, pos_apply, WeightedGraph.upperEmbed_inr,
        WeightedGraph.upperEmbed_inr, isoPos_ofLp_zero, isoPos_ofLp_zero,
        isoscelesSplitEquiv_symm_axis_fst, isoscelesSplitEquiv_symm_axis_snd,
        isoscelesSplitEquiv_symm_axis_fst, isoscelesSplitEquiv_symm_axis_snd]
      have hm1 := m₁.isLt; have hm2 := m₂.isLt
      have h1 : (m₁.1 : ℝ) < (m₂.1 : ℝ) := by exact_mod_cast (hm : m₁.1 < m₂.1)
      have h2 : ((4 * k - 1 - m₂.1 : ℕ) : ℝ) < ((4 * k - 1 - m₁.1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 4 * k - 1 - m₂.1 < 4 * k - 1 - m₁.1)
      linarith)
    (fun v ↦ by
      rw [pos_apply, WeightedGraph.upperEmbed_inl, isoPos_ofLp_one, isoscelesSplitEquiv_symm_inl]
      have hv := v.2
      have hnat : ((v.1.1.1.1 + v.1.1.2.1 + 2 : ℕ) : ℝ) ≤ ((4 * k : ℕ) : ℝ) :=
        Nat.cast_le.mpr (by omega)
      push_cast at hnat; linarith)
    (fun u v z huv hzu hzv ↦
      isoPos_not_mem_segment (hadj_of u v huv) (hinj.ne hzu) (hinj.ne hzv))
    (fun u₁ v₁ u₂ v₂ h1 h2 h11 h12 h21 h22 ↦
      isosceles_segment_disjoint (hadj_of u₁ v₁ h1) (hadj_of u₂ v₂ h2)
        (hinj.ne h11) (hinj.ne h12) (hinj.ne h21) (hinj.ne h22))

/-- The reduced subgraph of $T_{4k}$ determined by the axis-cut choice `ε : Fin k → Bool`. -/
@[expose] def isoscelesReducedGraph (k : ℕ) (ε : Fin k → Bool) :
    SimpleGraph (IsoscelesPosVertex k ⊕ Fin (2 * k) ⊕ IsoscelesPosVertex k) where
  Adj u v :=
    (isoscelesTriangleGraph (4 * k)).Adj
        ((isoscelesSplitEquiv k).symm u) ((isoscelesSplitEquiv k).symm v) ∧
      WeightedGraph.keepReducedEdge ε u v = true
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [WeightedGraph.keepReducedEdge_symm, h.2]⟩⟩
  loopless := ⟨fun _ h ↦ (isoscelesTriangleGraph (4 * k)).loopless.irrefl _ h.1⟩

/-- Adjacency characterization for `isoscelesReducedGraph`. -/
@[simp, grind =]
theorem isoscelesReducedGraph_adj (k : ℕ) (ε : Fin k → Bool)
    (u v : IsoscelesPosVertex k ⊕ Fin (2 * k) ⊕ IsoscelesPosVertex k) :
    (isoscelesReducedGraph k ε).Adj u v ↔
      (isoscelesTriangleGraph (4 * k)).Adj
          ((isoscelesSplitEquiv k).symm u) ((isoscelesSplitEquiv k).symm v) ∧
        WeightedGraph.keepReducedEdge ε u v = true :=
  Iff.rfl

/-- Decidable adjacency instance for `isoscelesReducedGraph`. -/
instance instDecidableRelIsoscelesReducedGraphAdj (k : ℕ) (ε : Fin k → Bool) :
    DecidableRel (isoscelesReducedGraph k ε).Adj :=
  fun u v ↦ decidable_of_iff
    ((isoscelesTriangleGraph (4 * k)).Adj
        ((isoscelesSplitEquiv k).symm u) ((isoscelesSplitEquiv k).symm v) ∧
      WeightedGraph.keepReducedEdge ε u v = true)
    (isoscelesReducedGraph_adj k ε u v).symm

private lemma isoscelesReducedGraph_toEdgeWeight (k : ℕ) (ε : Fin k → Bool) :
    (isoscelesReducedGraph k ε).toEdgeWeight ℤ =
      WeightedGraph.reducedEdgeWeight (isoscelesSplitWeight k) ε := by
  ext u v
  simp only [SimpleGraph.toEdgeWeight_weight, WeightedGraph.reducedEdgeWeight_weight,
    isoscelesSplitWeight_weight, isoscelesReducedGraph_adj]
  cases WeightedGraph.keepReducedEdge ε u v <;>
    by_cases h : (isoscelesTriangleGraph (4 * k)).Adj
      ((isoscelesSplitEquiv k).symm u) ((isoscelesSplitEquiv k).symm v) <;>
    simp

/-- Application of Ciucu's factorization lemma: all `2 ^ k` reduced subgraphs
of $T_{4k}$ have the same number of perfect matchings. -/
theorem isoscelesReducedGraph_perfectMatchingCount_eq (k : ℕ) (ε₁ ε₂ : Fin k → Bool) :
    (isoscelesReducedGraph k ε₁).perfectMatchingCount =
      (isoscelesReducedGraph k ε₂).perfectMatchingCount := by
  have hgen := WeightedGraph.matchingGenFun_reducedSubgraph_eq (isoscelesSplitWeight k)
    (isoscelesSplitWeight_isReflectiveSymmetric k)
    (isoscelesSplitWeight_hasUpperHalfPlaneEmbedding k) ε₁ ε₂
  rw [← isoscelesReducedGraph_toEdgeWeight k ε₁, ← isoscelesReducedGraph_toEdgeWeight k ε₂,
    SimpleGraph.matchingGenFun_toEdgeWeight_eq_perfectMatchingCount,
    SimpleGraph.matchingGenFun_toEdgeWeight_eq_perfectMatchingCount] at hgen
  exact Int.natCast_inj.mp hgen

/-- Equation `\label{teven}`: for any `ε : Fin k → Bool`,
`(isoscelesTriangleGraph (4 * k)).perfectMatchingCount =
  2 ^ k * (isoscelesReducedGraph k ε).perfectMatchingCount`. -/
theorem isoscelesTriangleGraph_perfectMatchingCount_eq_two_pow_mul_reduced (k : ℕ)
    (ε : Fin k → Bool) :
    (isoscelesTriangleGraph (4 * k)).perfectMatchingCount =
      2 ^ k * (isoscelesReducedGraph k ε).perfectMatchingCount := by
  have hcongr : (isoscelesSplitWeight k).matchingGenFun =
      ((isoscelesTriangleGraph (4 * k)).perfectMatchingCount : ℤ) := by
    rw [isoscelesSplitWeight_def, WeightedGraph.matchingGenFun_congr (isoscelesSplitEquiv k),
      SimpleGraph.matchingGenFun_toEdgeWeight_eq_perfectMatchingCount]
  have hfact := WeightedGraph.matchingGenFun_eq_two_pow_mul_reducedSubgraph
    (isoscelesSplitWeight k) (isoscelesSplitWeight_isReflectiveSymmetric k)
    (isoscelesSplitWeight_hasUpperHalfPlaneEmbedding k) ε
  rw [hcongr, ← isoscelesReducedGraph_toEdgeWeight k ε,
    SimpleGraph.matchingGenFun_toEdgeWeight_eq_perfectMatchingCount] at hfact
  exact_mod_cast hfact

/-- When `n ≡ 0 mod 4`, `2 ^ (n / 4)` divides `(isoscelesTriangleGraph n).perfectMatchingCount`. -/
theorem isoscelesTriangleGraph_two_pow_dvd (n : ℕ) (hn : n % 4 = 0) :
    2 ^ (n / 4) ∣ (isoscelesTriangleGraph n).perfectMatchingCount := by
  have hn_eq : n = 4 * (n / 4) := by omega
  rw [hn_eq, Nat.mul_div_right _ (by decide),
    isoscelesTriangleGraph_perfectMatchingCount_eq_two_pow_mul_reduced (n / 4) (fun _ ↦ true)]
  exact dvd_mul_right _ _

end ModFourZero

/-! ### 2. Valid Matchings, Reflection Involution, and Case $n \equiv 3 \pmod 4$ -/

section ModFourThree

/-- Valid perfect matchings of `isoscelesTriangleGraph n`: fixed-point-free involutions pairing
only adjacent vertices. -/
abbrev ValidIsoscelesMatching (n : ℕ) : Type :=
  {μ : TauCeti.PerfectMatching (IsoscelesVertex n) //
    ∀ v, (isoscelesTriangleGraph n).Adj v (μ.val v)}

private lemma card_valid_eq_perfectMatchingCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Fintype.card {μ : TauCeti.PerfectMatching V // ∀ v, G.Adj v (μ.val v)} =
      G.perfectMatchingCount := by
  have hgen := SimpleGraph.matchingGenFun_toEdgeWeight_eq_perfectMatchingCount G (R := ℕ)
  rw [Nat.cast_id] at hgen; rw [← hgen, WeightedGraph.EdgeWeight.matchingGenFun_def]
  have hwt (μ : TauCeti.PerfectMatching V) :
      (G.toEdgeWeight ℕ).matchingWeight μ = if ∀ v, G.Adj v (μ.val v) then 1 else 0 := by
    classical
    rw [WeightedGraph.EdgeWeight.matchingWeight_def]
    split_ifs with h
    · refine Finset.prod_eq_one fun e he ↦ ?_
      obtain ⟨v, rfl⟩ := (μ.mem_edgeFinset_iff e).mp he
      simp [h v]
    · push Not at h; obtain ⟨v, hv⟩ := h
      exact Finset.prod_eq_zero (μ.self_mem_edgeFinset v) (by simp [hv])
  simp_rw [hwt]; rw [Finset.sum_boole, Nat.cast_id]
  convert Fintype.card_subtype (fun μ : TauCeti.PerfectMatching V ↦ ∀ v, G.Adj v (μ.val v))

/-- The cardinality of `ValidIsoscelesMatching n` equals
`(isoscelesTriangleGraph n).perfectMatchingCount`. -/
theorem card_validIsoscelesMatching (n : ℕ) :
    Fintype.card (ValidIsoscelesMatching n) = (isoscelesTriangleGraph n).perfectMatchingCount :=
  card_valid_eq_perfectMatchingCount (isoscelesTriangleGraph n)

/-- Reflection involution on `ValidIsoscelesMatching n` induced by `isoscelesReflect n`. -/
@[expose] def reflectValidMatching {n : ℕ} (μ : ValidIsoscelesMatching n) :
    ValidIsoscelesMatching n :=
  ⟨μ.1.congr (isoscelesReflect n), fun v ↦ by
    rw [TauCeti.PerfectMatching.congr_val_apply, isoscelesReflect_symm]
    have h := (isoscelesReflect_adj n (isoscelesReflect n v)
      (μ.1.val (isoscelesReflect n v))).mpr (μ.2 (isoscelesReflect n v))
    rwa [isoscelesReflect_involutive n v] at h⟩

@[simp]
theorem reflectValidMatching_val {n : ℕ} (μ : ValidIsoscelesMatching n) (v : IsoscelesVertex n) :
    (reflectValidMatching μ).1.val v = isoscelesReflect n (μ.1.val (isoscelesReflect n v)) := by
  dsimp [reflectValidMatching]; rw [TauCeti.PerfectMatching.congr_val_apply, isoscelesReflect_symm]

/-- `reflectValidMatching` is an involution on `ValidIsoscelesMatching n`. -/
theorem reflectValidMatching_involutive (n : ℕ) :
    Function.Involutive (reflectValidMatching (n := n)) := fun μ ↦ by
  refine Subtype.ext (Subtype.ext (Equiv.ext fun v ↦ ?_))
  rw [reflectValidMatching_val, reflectValidMatching_val,
    isoscelesReflect_involutive n, isoscelesReflect_involutive n]

private def mkIsoVertex {n : ℕ} (x y : ℕ) (hx : x < n) (hy : y < n) (hxy : x ≤ y) :
    IsoscelesVertex n :=
  ⟨(⟨x, hx⟩, ⟨y, hy⟩), Fin.mk_le_mk.mpr hxy⟩

private def symmIsoMap (k : ℕ) (v : IsoscelesVertex (4 * k + 3)) :
    IsoscelesVertex (4 * k + 3) :=
  let x := v.1.1.1; let y := v.1.2.1
  have hle : x ≤ y := v.2; have hy : y < 4 * k + 3 := v.1.2.isLt
  if h1 : x + y + 1 < 4 * k + 3 then
    if he : Even (x + y) then
      mkIsoVertex x (y + 1) (by omega) (by rw [Nat.even_iff] at he; omega) (by omega)
    else mkIsoVertex x (y - 1) (by omega) (by omega) (by rw [Nat.even_iff] at he; omega)
  else if h2 : x + y + 1 = 4 * k + 3 then
    if he : Even (2 * k + 1 - x) then
      mkIsoVertex (x - 1) (y + 1) (by omega) (by rw [Nat.even_iff] at he; omega) (by omega)
    else mkIsoVertex (x + 1) (y - 1) (by rw [Nat.even_iff] at he; omega) (by omega)
      (by rw [Nat.even_iff] at he; omega)
  else
    if he : Even (x + y) then mkIsoVertex (x - 1) y (by omega) (by omega) (by omega)
    else mkIsoVertex (x + 1) y (by rw [Nat.even_iff] at he; omega) (by omega)
      (by rw [Nat.even_iff] at he; omega)

private lemma symmIsoMap_pos_even {k : ℕ} {v : IsoscelesVertex (4 * k + 3)}
    (h1 : v.1.1.1 + v.1.2.1 + 1 < 4 * k + 3) (he : Even (v.1.1.1 + v.1.2.1)) :
    (symmIsoMap k v).1.1.1 = v.1.1.1 ∧ (symmIsoMap k v).1.2.1 = v.1.2.1 + 1 := by
  dsimp only [symmIsoMap]; rw [dite_eq_left h1, dite_eq_left he]; exact ⟨rfl, rfl⟩

private lemma symmIsoMap_pos_odd {k : ℕ} {v : IsoscelesVertex (4 * k + 3)}
    (h1 : v.1.1.1 + v.1.2.1 + 1 < 4 * k + 3) (he : ¬ Even (v.1.1.1 + v.1.2.1)) :
    (symmIsoMap k v).1.1.1 = v.1.1.1 ∧ (symmIsoMap k v).1.2.1 = v.1.2.1 - 1 := by
  dsimp only [symmIsoMap]; rw [dite_eq_left h1, dite_eq_right he]; exact ⟨rfl, rfl⟩

private lemma symmIsoMap_axis_even {k : ℕ} {v : IsoscelesVertex (4 * k + 3)}
    (h2 : v.1.1.1 + v.1.2.1 + 1 = 4 * k + 3) (he : Even (2 * k + 1 - v.1.1.1)) :
    (symmIsoMap k v).1.1.1 = v.1.1.1 - 1 ∧ (symmIsoMap k v).1.2.1 = v.1.2.1 + 1 := by
  dsimp only [symmIsoMap]; rw [dite_eq_right (by omega), dite_eq_left h2, dite_eq_left he]
  exact ⟨rfl, rfl⟩

private lemma symmIsoMap_axis_odd {k : ℕ} {v : IsoscelesVertex (4 * k + 3)}
    (h2 : v.1.1.1 + v.1.2.1 + 1 = 4 * k + 3) (he : ¬ Even (2 * k + 1 - v.1.1.1)) :
    (symmIsoMap k v).1.1.1 = v.1.1.1 + 1 ∧ (symmIsoMap k v).1.2.1 = v.1.2.1 - 1 := by
  dsimp only [symmIsoMap]; rw [dite_eq_right (by omega), dite_eq_left h2, dite_eq_right he]
  exact ⟨rfl, rfl⟩

private lemma symmIsoMap_coords (k : ℕ) (v : IsoscelesVertex (4 * k + 3)) :
    ((symmIsoMap k v).1.1.1, (symmIsoMap k v).1.2.1) =
      if v.1.1.1 + v.1.2.1 + 1 < 4 * k + 3 then
        if Even (v.1.1.1 + v.1.2.1) then (v.1.1.1, v.1.2.1 + 1) else (v.1.1.1, v.1.2.1 - 1)
      else if v.1.1.1 + v.1.2.1 + 1 = 4 * k + 3 then
        if Even (2 * k + 1 - v.1.1.1) then (v.1.1.1 - 1, v.1.2.1 + 1)
        else (v.1.1.1 + 1, v.1.2.1 - 1)
      else
        if Even (v.1.1.1 + v.1.2.1) then (v.1.1.1 - 1, v.1.2.1) else (v.1.1.1 + 1, v.1.2.1) := by
  dsimp only [symmIsoMap]; split_ifs <;> rfl

private lemma symmIsoMap_involutive (k : ℕ) : Function.Involutive (symmIsoMap k) := by
  intro v
  have hle : v.1.1.1 ≤ v.1.2.1 := v.2; have hy : v.1.2.1 < 4 * k + 3 := v.1.2.isLt
  have hc1 := symmIsoMap_coords k v; have hc2 := symmIsoMap_coords k (symmIsoMap k v)
  simp only [Nat.even_iff] at hc1 hc2
  split_ifs at hc1 with h1 he1 h2 he2 he3 <;> simp only [Prod.mk.injEq] at hc1 <;>
    rcases hc1 with ⟨hx, hy'⟩ <;> rw [hx, hy'] at hc2 <;>
    split_ifs at hc2 <;> simp only [Prod.mk.injEq] at hc2 <;>
    exact Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))

private lemma symmIsoMap_ne (k : ℕ) (v : IsoscelesVertex (4 * k + 3)) :
    symmIsoMap k v ≠ v := by
  have hle : v.1.1.1 ≤ v.1.2.1 := v.2; have hy : v.1.2.1 < 4 * k + 3 := v.1.2.isLt
  dsimp only [symmIsoMap]
  split_ifs with h1 he1 h2 he2 he3 <;> intro heq <;>
    have hfx := congrArg (fun u : IsoscelesVertex (4 * k + 3) ↦ u.1.1.1) heq <;>
    have hfy := congrArg (fun u : IsoscelesVertex (4 * k + 3) ↦ u.1.2.1) heq <;>
    dsimp [mkIsoVertex] at hfx hfy
  · omega
  · rw [Nat.even_iff] at he1; omega
  · rw [Nat.even_iff] at he2; omega
  · rw [Nat.even_iff] at he2; omega
  · omega
  · rw [Nat.even_iff] at he3; omega

private lemma symmIsoMap_adj (k : ℕ) (v : IsoscelesVertex (4 * k + 3)) :
    (isoscelesTriangleGraph (4 * k + 3)).Adj v (symmIsoMap k v) := by
  have hle : v.1.1.1 ≤ v.1.2.1 := v.2; have hy : v.1.2.1 < 4 * k + 3 := v.1.2.isLt
  rw [isoscelesTriangleGraph_adj]; refine ⟨(symmIsoMap_ne k v).symm, ?_⟩
  dsimp only [symmIsoMap, mkIsoVertex]
  split_ifs with h1 he1 h2 he2 he3 <;>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  · refine ⟨by omega, by omega, Or.inl trivial⟩
  · rw [Nat.even_iff] at he1; refine ⟨by omega, by omega, Or.inl trivial⟩
  · rw [Nat.even_iff] at he2
    refine ⟨by omega, by omega, Or.inr (Or.inr (Nat.even_iff.mpr (by omega)))⟩
  · rw [Nat.even_iff] at he2
    refine ⟨by omega, by omega, Or.inr (Or.inr (Nat.even_iff.mpr (by omega)))⟩
  · refine ⟨by omega, by omega, Or.inr (Or.inl trivial)⟩
  · rw [Nat.even_iff] at he3; refine ⟨by omega, by omega, Or.inr (Or.inl trivial)⟩

/-- The unique reflection-symmetric valid perfect matching of $T_{4k+3}$. -/
def symmIsoscelesMatching (k : ℕ) : ValidIsoscelesMatching (4 * k + 3) :=
  ⟨TauCeti.PerfectMatching.ofInvolutive (symmIsoMap_involutive k) (symmIsoMap_ne k),
    fun v ↦ by rw [TauCeti.PerfectMatching.ofInvolutive_apply]; exact symmIsoMap_adj k v⟩

private lemma symmIsoscelesMatching_val (k : ℕ) (v : IsoscelesVertex (4 * k + 3)) :
    (symmIsoscelesMatching k).1.val v = symmIsoMap k v := by
  dsimp [symmIsoscelesMatching]; exact TauCeti.PerfectMatching.ofInvolutive_apply _ _ v

/-- `symmIsoscelesMatching k` is fixed by `reflectValidMatching`. -/
theorem reflectValidMatching_symmIsoscelesMatching (k : ℕ) :
    reflectValidMatching (symmIsoscelesMatching k) = symmIsoscelesMatching k := by
  refine Subtype.ext (Subtype.ext (Equiv.ext fun v ↦ ?_))
  rw [reflectValidMatching_val, symmIsoscelesMatching_val, symmIsoscelesMatching_val]
  have hle : v.1.1.1 ≤ v.1.2.1 := v.2; have hy : v.1.2.1 < 4 * k + 3 := v.1.2.isLt
  have hcv := symmIsoMap_coords k v
  have hcr := symmIsoMap_coords k (isoscelesReflect (4 * k + 3) v)
  simp only [isoscelesReflect_apply_fst, isoscelesReflect_apply_snd, Nat.even_iff] at hcv hcr
  split_ifs at hcv <;> simp only [Prod.mk.injEq] at hcv <;> rcases hcv with ⟨hvx, hvy⟩ <;>
    split_ifs at hcr <;> simp only [Prod.mk.injEq] at hcr <;> rcases hcr with ⟨hrx, hry⟩ <;>
    refine Subtype.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) <;>
    simp only [isoscelesReflect_apply_fst, isoscelesReflect_apply_snd] <;> omega

private lemma no_cross_edge_four_mul_add_three {k : ℕ} {u v : IsoscelesVertex (4 * k + 3)}
    (hu : u.1.1.1 + u.1.2.1 + 1 < 4 * k + 3) (hv : 4 * k + 3 < v.1.1.1 + v.1.2.1 + 1) :
    ¬ (isoscelesTriangleGraph (4 * k + 3)).Adj u v := by
  rw [isoscelesTriangleGraph_adj]; rintro ⟨_, hx, hy, hdiag⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hdiag with h | h | heven
  · have := congrArg Fin.val h; omega
  · have := congrArg Fin.val h; omega
  · rw [Nat.even_iff] at heven; omega

private lemma reflect_fixed_preserves_axis {k : ℕ} {μ : ValidIsoscelesMatching (4 * k + 3)}
    (hμ : reflectValidMatching μ = μ) {u : IsoscelesVertex (4 * k + 3)}
    (hu : u.1.1.1 + u.1.2.1 + 1 = 4 * k + 3) :
    (μ.1.val u).1.1.1 + (μ.1.val u).1.2.1 + 1 = 4 * k + 3 := by
  have heq := congrArg (fun ν : ValidIsoscelesMatching (4 * k + 3) ↦ ν.1.val u) hμ
  rw [reflectValidMatching_val, (isoscelesReflect_eq_self_iff (4 * k + 3) u).mpr hu] at heq
  exact (isoscelesReflect_eq_self_iff (4 * k + 3) (μ.1.val u)).mp heq

private lemma reflect_fixed_preserves_pos {k : ℕ} {μ : ValidIsoscelesMatching (4 * k + 3)}
    (hμ : reflectValidMatching μ = μ) {u : IsoscelesVertex (4 * k + 3)}
    (hu : u.1.1.1 + u.1.2.1 + 1 < 4 * k + 3) :
    (μ.1.val u).1.1.1 + (μ.1.val u).1.2.1 + 1 < 4 * k + 3 := by
  by_contra hnot
  rcases eq_or_lt_of_le (not_lt.mp hnot) with hax | hneg
  · have hback := reflect_fixed_preserves_axis hμ hax.symm; rw [μ.1.apply_apply] at hback; omega
  · exact no_cross_edge_four_mul_add_three hu hneg (μ.2 u)

private lemma reflect_fixed_on_axis {k : ℕ} {μ : ValidIsoscelesMatching (4 * k + 3)}
    (hμ : reflectValidMatching μ = μ) :
    ∀ (x : ℕ) (u : IsoscelesVertex (4 * k + 3)),
      u.1.1.1 = x → u.1.1.1 + u.1.2.1 + 1 = 4 * k + 3 →
      μ.1.val u = (symmIsoscelesMatching k).1.val u := by
  intro x; induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro u hux huax
    have hle : u.1.1.1 ≤ u.1.2.1 := u.2; set v := μ.1.val u
    have hvax : v.1.1.1 + v.1.2.1 + 1 = 4 * k + 3 := reflect_fixed_preserves_axis hμ huax
    have hadj := μ.2 u; rw [isoscelesTriangleGraph_adj] at hadj
    rcases hadj with ⟨hne, hx, hy, _⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    have hv_ne_x : v.1.1.1 ≠ u.1.1.1 := fun h ↦
      hne (Subtype.ext (Prod.ext (Fin.ext h.symm)
        (Fin.ext (by change u.1.2.1 = v.1.2.1; omega))))
    have hv_cases : v.1.1.1 = x + 1 ∨ (0 < x ∧ v.1.1.1 = x - 1) := by
      change (u.1.1.1 : ℤ) - v.1.1.1 = -1 ∨ (u.1.1.1 : ℤ) - v.1.1.1 = 0 ∨
        (u.1.1.1 : ℤ) - v.1.1.1 = 1 at hx; omega
    rw [symmIsoscelesMatching_val]
    rcases Nat.even_or_odd' x with ⟨j, rfl | rfl⟩
    · have hodd : ¬ Even (2 * k + 1 - u.1.1.1) := by rw [Nat.even_iff]; omega
      have hmap := symmIsoMap_axis_odd huax hodd
      rcases hv_cases with hv1 | ⟨hxpos, hv1⟩
      · exact Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
      · let prev : IsoscelesVertex (4 * k + 3) :=
          mkIsoVertex (2 * j - 1) (u.1.2.1 + 1) (by omega) (by omega) (by omega)
        have hprev := ih (2 * j - 1) (by omega) prev rfl (by dsimp [prev, mkIsoVertex]; omega)
        rw [symmIsoscelesMatching_val] at hprev
        have hp_ev : Even (2 * k + 1 - prev.1.1.1) := by
          rw [Nat.even_iff]; dsimp [prev, mkIsoVertex]; omega
        have hpmap := symmIsoMap_axis_even (by dsimp [prev, mkIsoVertex]; omega) hp_ev
        have hback := μ.1.apply_eq_of_apply_eq
          (Subtype.ext (Prod.ext (Fin.ext (by dsimp [prev, mkIsoVertex]; omega))
            (Fin.ext (by dsimp [prev, mkIsoVertex]; omega))) : v = prev)
        rw [hback] at hprev
        have hfx := congrArg (fun w : IsoscelesVertex (4 * k + 3) ↦ w.1.1.1) hprev
        dsimp [prev, mkIsoVertex] at hpmap hfx; omega
    · have hev : Even (2 * k + 1 - u.1.1.1) := by rw [Nat.even_iff]; omega
      have hmap := symmIsoMap_axis_even huax hev
      let prev : IsoscelesVertex (4 * k + 3) :=
        mkIsoVertex (2 * j) (u.1.2.1 + 1) (by omega) (by omega) (by omega)
      have hprev := ih (2 * j) (by omega) prev rfl (by dsimp [prev, mkIsoVertex]; omega)
      rw [symmIsoscelesMatching_val] at hprev
      have hp_odd : ¬ Even (2 * k + 1 - prev.1.1.1) := by
        rw [Nat.even_iff]; dsimp [prev, mkIsoVertex]; omega
      have hpmap := symmIsoMap_axis_odd (by dsimp [prev, mkIsoVertex]; omega) hp_odd
      have hprev_eq : symmIsoMap k prev = u := Subtype.ext (Prod.ext
        (Fin.ext (by dsimp [prev, mkIsoVertex] at hpmap ⊢; omega))
        (Fin.ext (by dsimp [prev, mkIsoVertex] at hpmap ⊢; omega)))
      rw [hprev_eq] at hprev
      have hmu := μ.1.apply_eq_of_apply_eq hprev
      exact hmu.trans (Subtype.ext (Prod.ext
        (Fin.ext (by dsimp [prev, mkIsoVertex]; omega))
        (Fin.ext (by dsimp [prev, mkIsoVertex]; omega))))

private lemma reflect_fixed_on_pos_odd {k : ℕ} {μ : ValidIsoscelesMatching (4 * k + 3)}
    (hμ : reflectValidMatching μ = μ) :
    ∀ (m : ℕ) (u : IsoscelesVertex (4 * k + 3)),
      u.1.1.1 + u.1.2.1 + 1 < 4 * k + 3 → ¬ Even (u.1.1.1 + u.1.2.1) →
      (4 * k + 1 - (u.1.1.1 + u.1.2.1)) * (4 * k + 3) + u.1.1.1 = m →
      (μ.1.val u).1.1.1 = u.1.1.1 ∧ (μ.1.val u).1.2.1 = u.1.2.1 - 1 := by
  intro m; induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro u hu hodd hm
    have hle : u.1.1.1 ≤ u.1.2.1 := u.2; have hy : u.1.2.1 < 4 * k + 3 := u.1.2.isLt
    rw [Nat.even_iff] at hodd
    have v_pos : (μ.1.val u).1.1.1 + (μ.1.val u).1.2.1 + 1 < 4 * k + 3 :=
      reflect_fixed_preserves_pos hμ hu
    have hadj := μ.2 u; rw [isoscelesTriangleGraph_adj] at hadj
    rcases hadj with ⟨hne, hx, hy', hdiag⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy'
    have hcases : ((μ.1.val u).1.1.1 = u.1.1.1 ∧ (μ.1.val u).1.2.1 = u.1.2.1 - 1) ∨
        ((μ.1.val u).1.1.1 = u.1.1.1 ∧ (μ.1.val u).1.2.1 = u.1.2.1 + 1) ∨
        ((μ.1.val u).1.1.1 = u.1.1.1 + 1 ∧ (μ.1.val u).1.2.1 = u.1.2.1) ∨
        (0 < u.1.1.1 ∧ (μ.1.val u).1.1.1 = u.1.1.1 - 1 ∧
          (μ.1.val u).1.2.1 = u.1.2.1) := by
      rcases hdiag with h | h | h
      · have hx_eq := congrArg Fin.val h
        have hy_ne : (μ.1.val u).1.2.1 ≠ u.1.2.1 := fun h' ↦
          hne (Subtype.ext (Prod.ext (Fin.ext hx_eq) (Fin.ext h'.symm)))
        omega
      · have hy_eq := congrArg Fin.val h
        have hx_ne : (μ.1.val u).1.1.1 ≠ u.1.1.1 := fun h' ↦
          hne (Subtype.ext (Prod.ext (Fin.ext h'.symm) (Fin.ext hy_eq)))
        omega
      · rw [Nat.even_iff] at h; exact absurd h hodd
    have step_contra (w : IsoscelesVertex (4 * k + 3))
        (hw_lt : (4 * k + 1 - (w.1.1.1 + w.1.2.1)) * (4 * k + 3) + w.1.1.1 < m)
        (hw_sum : w.1.1.1 + w.1.2.1 + 1 < 4 * k + 3)
        (hw_odd : ¬ Even (w.1.1.1 + w.1.2.1))
        (heq1 : w.1.1.1 = (μ.1.val u).1.1.1)
        (heq2 : w.1.2.1 - 1 = (μ.1.val u).1.2.1) (hwne : w.1.2.1 ≠ u.1.2.1) : False := by
      have hw := ih _ hw_lt w hw_sum hw_odd rfl
      have hwu := μ.1.val.injective (Subtype.ext (Prod.ext
        (Fin.ext (hw.1.trans heq1)) (Fin.ext (hw.2.trans heq2))))
      exact hwne (congrArg (fun z : IsoscelesVertex (4 * k + 3) ↦ z.1.2.1) hwu)
    have hsub_lt {a b : ℕ} (hab : a + b = u.1.1.1 + u.1.2.1 + 2)
        (hsum : u.1.1.1 + u.1.2.1 < 4 * k + 1) :
        (4 * k + 1 - (a + b)) * (4 * k + 3) + a < m := by
      have hsub : 4 * k + 1 - (u.1.1.1 + u.1.2.1) = (4 * k + 1 - (a + b)) + 2 := by omega
      have hmul : (4 * k + 1 - (a + b) + 2) * (4 * k + 3) =
          (4 * k + 1 - (a + b)) * (4 * k + 3) + 2 * (4 * k + 3) := by ring
      rw [← hm, hsub, hmul]; omega
    rcases hcases with htarget | ⟨hx_eq, hy_eq⟩ | ⟨hx_eq, hy_eq⟩ | ⟨hxpos, hx_eq, hy_eq⟩
    · exact htarget
    · have hsum : u.1.1.1 + u.1.2.1 < 4 * k + 1 := by omega
      exact False.elim (step_contra
        (mkIsoVertex u.1.1.1 (u.1.2.1 + 2) (by omega) (by omega) (by omega))
        (hsub_lt (by dsimp [mkIsoVertex]; omega) hsum) (by dsimp [mkIsoVertex]; omega)
        (by rw [Nat.even_iff]; dsimp [mkIsoVertex]; omega)
        (by dsimp [mkIsoVertex]; omega) (by dsimp [mkIsoVertex]; omega)
        (by dsimp [mkIsoVertex]; omega))
    · have hsum : u.1.1.1 + u.1.2.1 < 4 * k + 1 := by omega
      exact False.elim (step_contra
        (mkIsoVertex (u.1.1.1 + 1) (u.1.2.1 + 1) (by omega) (by omega) (by omega))
        (hsub_lt (by dsimp [mkIsoVertex]; omega) hsum) (by dsimp [mkIsoVertex]; omega)
        (by rw [Nat.even_iff]; dsimp [mkIsoVertex]; omega)
        (by dsimp [mkIsoVertex]; omega) (by dsimp [mkIsoVertex]; omega)
        (by dsimp [mkIsoVertex]; omega))
    · exact False.elim (step_contra
        (mkIsoVertex (u.1.1.1 - 1) (u.1.2.1 + 1) (by omega) (by omega) (by omega))
        (by dsimp [mkIsoVertex]
            rw [show u.1.1.1 - 1 + (u.1.2.1 + 1) = u.1.1.1 + u.1.2.1 by omega, ← hm]; omega)
        (by dsimp [mkIsoVertex]; omega) (by rw [Nat.even_iff]; dsimp [mkIsoVertex]; omega)
        (by dsimp [mkIsoVertex]; omega) (by dsimp [mkIsoVertex]; omega)
        (by dsimp [mkIsoVertex]; omega))

private lemma reflect_fixed_on_pos {k : ℕ} {μ : ValidIsoscelesMatching (4 * k + 3)}
    (hμ : reflectValidMatching μ = μ) (u : IsoscelesVertex (4 * k + 3))
    (hu : u.1.1.1 + u.1.2.1 + 1 < 4 * k + 3) :
    μ.1.val u = (symmIsoscelesMatching k).1.val u := by
  have hle : u.1.1.1 ≤ u.1.2.1 := u.2
  rw [symmIsoscelesMatching_val]
  by_cases he : Even (u.1.1.1 + u.1.2.1)
  · have hmap := symmIsoMap_pos_even hu he; rw [Nat.even_iff] at he
    let w : IsoscelesVertex (4 * k + 3) :=
      mkIsoVertex u.1.1.1 (u.1.2.1 + 1) (by omega) (by omega) (by omega)
    have hw1 : w.1.1.1 = u.1.1.1 := rfl; have hw2 : w.1.2.1 = u.1.2.1 + 1 := rfl
    have hw := reflect_fixed_on_pos_odd hμ _ w (by omega) (by rw [Nat.even_iff]; omega) rfl
    have hmu := μ.1.apply_eq_of_apply_eq
      (Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))) : μ.1.val w = u)
    rw [hmu]; exact Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  · have hmap := symmIsoMap_pos_odd hu he
    have hodd := reflect_fixed_on_pos_odd hμ _ u hu he rfl
    exact Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))

/-- Every reflection-fixed valid matching of $T_{4k+3}$ equals `symmIsoscelesMatching k`. -/
theorem eq_symmIsoscelesMatching_of_reflectValidMatching_eq (k : ℕ)
    {μ : ValidIsoscelesMatching (4 * k + 3)} (hμ : reflectValidMatching μ = μ) :
    μ = symmIsoscelesMatching k := by
  refine Subtype.ext (Subtype.ext (Equiv.ext fun u ↦ ?_))
  by_cases h1 : u.1.1.1 + u.1.2.1 + 1 < 4 * k + 3
  · exact reflect_fixed_on_pos hμ u h1
  · by_cases h2 : u.1.1.1 + u.1.2.1 + 1 = 4 * k + 3
    · exact reflect_fixed_on_axis hμ u.1.1.1 u rfl h2
    · have hu_le : u.1.1.1 ≤ u.1.2.1 := u.2; have hu2 : u.1.2.1 < 4 * k + 3 := u.1.2.isLt
      have hr : (isoscelesReflect (4 * k + 3) u).1.1.1 +
          (isoscelesReflect (4 * k + 3) u).1.2.1 + 1 < 4 * k + 3 := by
        simp only [isoscelesReflect_apply_fst, isoscelesReflect_apply_snd]; omega
      have hpos := reflect_fixed_on_pos hμ (isoscelesReflect (4 * k + 3) u) hr
      have hsymm1 := congrArg (fun ν : ValidIsoscelesMatching (4 * k + 3) ↦ ν.1.val u) hμ
      have hsymm2 := congrArg (fun ν : ValidIsoscelesMatching (4 * k + 3) ↦ ν.1.val u)
        (reflectValidMatching_symmIsoscelesMatching k)
      rw [reflectValidMatching_val] at hsymm1 hsymm2
      rw [← hsymm1, ← hsymm2, hpos]

private lemma odd_card_of_involutive_unique_fixed {α : Type*} [Fintype α]
    {f : α → α} (hf : Function.Involutive f) {x₀ : α} (hfix : ∀ x, f x = x ↔ x = x₀) :
    Odd (Fintype.card α) := by
  classical
  have hsum := Fintype.card_subtype_compl (fun x : α ↦ f x = x)
  have hcard1 : Fintype.card {x : α // f x = x} = 1 :=
    (Fintype.card_congr
      { toFun := fun (_ : {x : α // f x = x}) ↦ (), invFun := fun _ ↦ ⟨x₀, (hfix x₀).mpr rfl⟩,
        left_inv := fun x ↦ Subtype.ext ((hfix x.1).mp x.2).symm,
        right_inv := fun _ ↦ rfl }).trans Fintype.card_unit
  let S := {x : α // f x ≠ x}
  obtain ⟨r, hr⟩ := TauCeti.even_card_of_nonempty_perfectMatching S
    ⟨TauCeti.PerfectMatching.ofInvolutive
      (f := fun x : S ↦ ⟨f x.1, fun h ↦ x.2 (by rw [← h, hf x.1])⟩)
      (fun x ↦ Subtype.ext (hf x.1)) (fun x h ↦ x.2 (congrArg Subtype.val h))⟩
  have hpos : 1 ≤ Fintype.card α := Fintype.card_pos_iff.mpr ⟨x₀⟩
  rw [hcard1] at hsum; change Fintype.card S = Fintype.card α - 1 at hsum
  rw [hr] at hsum; exact ⟨r, by omega⟩

/-- For every `k : ℕ`, `(isoscelesTriangleGraph (4 * k + 3)).perfectMatchingCount` is odd. -/
theorem isoscelesTriangleGraph_odd_of_mod_four_eq_three (k : ℕ) :
    Odd (isoscelesTriangleGraph (4 * k + 3)).perfectMatchingCount := by
  rw [← card_validIsoscelesMatching]
  exact odd_card_of_involutive_unique_fixed (reflectValidMatching_involutive (4 * k + 3))
    (fun μ ↦ ⟨eq_symmIsoscelesMatching_of_reflectValidMatching_eq k,
      fun h ↦ h ▸ reflectValidMatching_symmIsoscelesMatching k⟩)

/-- When `n ≡ 3 mod 4`, `2` does not divide `(isoscelesTriangleGraph n).perfectMatchingCount`. -/
theorem isoscelesTriangleGraph_not_two_dvd (n : ℕ) (hn : n % 4 = 3) :
    ¬ 2 ∣ (isoscelesTriangleGraph n).perfectMatchingCount := by
  have hn_eq : n = 4 * (n / 4) + 3 := by omega
  rw [hn_eq]; have hodd := isoscelesTriangleGraph_odd_of_mod_four_eq_three (n / 4)
  exact fun hdvd ↦ Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr hdvd)

end ModFourThree

/-! ### 3. Combined Theorem `\label{two}` and Concrete Small Witnesses -/

section CombinedAndWitnesses

/-- **Theorem `\label{two}` (`arXiv:2609.38493`)**:
for every `n : ℕ`, `2 ^ (n / 4)` divides `(isoscelesTriangleGraph n).perfectMatchingCount` when
`n % 4 = 0`, and `2` does not divide `(isoscelesTriangleGraph n).perfectMatchingCount` when
`n % 4 = 3`. -/
theorem problem30_power_of_two (n : ℕ) :
    (n % 4 = 0 → 2 ^ (n / 4) ∣ (isoscelesTriangleGraph n).perfectMatchingCount) ∧
      (n % 4 = 3 → ¬ 2 ∣ (isoscelesTriangleGraph n).perfectMatchingCount) :=
  ⟨isoscelesTriangleGraph_two_pow_dvd n, isoscelesTriangleGraph_not_two_dvd n⟩

private abbrev SplitVert1 := IsoscelesPosVertex 1 ⊕ Fin (2 * 1) ⊕ IsoscelesPosVertex 1

private def mkSplitPos1 (x y : ℕ) (hx : x < 4 := by omega) (hy : y < 4 := by omega)
    (hxy : x ≤ y := by omega) (hs : x + y + 1 < 4 := by omega) : IsoscelesPosVertex 1 :=
  ⟨⟨(⟨x, hx⟩, ⟨y, hy⟩), Fin.mk_le_mk.mpr hxy⟩, hs⟩

private def svOfIdx : Fin 10 → SplitVert1
  | 0 => .inl (mkSplitPos1 0 0) | 1 => .inl (mkSplitPos1 0 1)
  | 2 => .inl (mkSplitPos1 0 2) | 3 => .inl (mkSplitPos1 1 1)
  | 4 => .inr (.inl 0) | 5 => .inr (.inl 1)
  | 6 => .inr (.inr (mkSplitPos1 0 0)) | 7 => .inr (.inr (mkSplitPos1 0 1))
  | 8 => .inr (.inr (mkSplitPos1 0 2)) | 9 => .inr (.inr (mkSplitPos1 1 1))

private def svIdx : SplitVert1 → Fin 10
  | .inl u => if u.1.1.1.1 = 0 then (if u.1.1.2.1 = 0 then 0 else if u.1.1.2.1 = 1 then 1 else 2)
      else 3
  | .inr (.inl 0) => 4 | .inr (.inl 1) => 5
  | .inr (.inr u) => if u.1.1.1.1 = 0 then
      (if u.1.1.2.1 = 0 then 6 else if u.1.1.2.1 = 1 then 7 else 8)
    else 9

private lemma svOfIdx_svIdx (v : SplitVert1) : svOfIdx (svIdx v) = v := by
  rcases v with ⟨⟨⟨x, y⟩, hxy⟩, hs⟩ | ⟨_ | _ | _, hm⟩ | ⟨⟨⟨x, y⟩, hxy⟩, hs⟩
  · have h1 : x.1 ≤ y.1 := hxy; have h2 : x.1 + y.1 + 1 < 4 := hs
    dsimp only [svIdx]; split_ifs <;>
      refine congrArg Sum.inl (Subtype.ext (Subtype.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_)))) <;>
      dsimp [svOfIdx, mkSplitPos1] <;> omega
  · rfl
  · rfl
  · omega
  · have h1 : x.1 ≤ y.1 := hxy; have h2 : x.1 + y.1 + 1 < 4 := hs
    dsimp only [svIdx]; split_ifs <;>
      refine congrArg (Sum.inr ∘ Sum.inr)
        (Subtype.ext (Subtype.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_)))) <;>
      dsimp [svOfIdx, mkSplitPos1] <;> omega

private lemma svIdx_svOfIdx (i : Fin 10) : svIdx (svOfIdx i) = i := by fin_cases i <;> rfl

private lemma svOfIdx_injective : Function.Injective svOfIdx :=
  fun _ _ h ↦ by simpa [svIdx_svOfIdx] using congrArg svIdx h

private def svX : Fin 10 → ℕ
  | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 1 | 4 => 0 | 5 => 1 | 6 => 3 | 7 => 2 | 8 => 1 | 9 => 2

private def svY : Fin 10 → ℕ
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 3 | 5 => 2 | 6 => 3 | 7 => 3 | 8 => 3 | 9 => 2

private lemma svOfIdx_fst (i : Fin 10) :
    ((isoscelesSplitEquiv 1).symm (svOfIdx i)).1.1.1 = svX i := by fin_cases i <;> rfl

private lemma svOfIdx_snd (i : Fin 10) :
    ((isoscelesSplitEquiv 1).symm (svOfIdx i)).1.2.1 = svY i := by fin_cases i <;> rfl

private def r1Edge (i j : Fin 10) : Bool :=
  decide (i ≠ j ∧
    ((svX i : ℤ) - svX j = -1 ∨ (svX i : ℤ) - svX j = 0 ∨ (svX i : ℤ) - svX j = 1) ∧
    ((svY i : ℤ) - svY j = -1 ∨ (svY i : ℤ) - svY j = 0 ∨ (svY i : ℤ) - svY j = 1) ∧
    (svX i = svX j ∨ svY i = svY j ∨ (svX i + svY i) % 2 = 0) ∧
    ¬ (i = 4 ∧ j = 8) ∧ ¬ (i = 8 ∧ j = 4))

private lemma r1Edge_not_bad :
    ∀ i j : Fin 10, r1Edge i j = true → ¬ (i = 4 ∧ 6 ≤ j.1) ∧ ¬ (j = 4 ∧ 6 ≤ i.1) := by decide

private lemma r1_adj_iff_r1Edge (i j : Fin 10) :
    (isoscelesReducedGraph 1 (fun _ ↦ true)).Adj (svOfIdx i) (svOfIdx j) ↔
      r1Edge i j = true := by
  rw [isoscelesReducedGraph_adj, isoscelesTriangleGraph_adj, r1Edge, decide_eq_true_eq]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Nat.even_iff]
  have hfst := svOfIdx_fst; have hsnd := svOfIdx_snd
  have hne_iff : ((isoscelesSplitEquiv 1).symm (svOfIdx i) ≠
      (isoscelesSplitEquiv 1).symm (svOfIdx j)) ↔ i ≠ j :=
    not_congr ((isoscelesSplitEquiv 1).symm.injective.eq_iff.trans svOfIdx_injective.eq_iff)
  have hkeep48 : WeightedGraph.keepReducedEdge (fun _ : Fin 1 ↦ true)
      (svOfIdx 4) (svOfIdx 8) = false :=
    WeightedGraph.keepReducedEdge_even_inr (V_pos := IsoscelesPosVertex 1)
      (fun _ ↦ true) (0 : Fin 1) _
  constructor
  · rintro ⟨⟨hne, hx, hy, hdiag⟩, hkeep⟩
    refine ⟨hne_iff.mp hne, by simpa only [hfst] using hx,
      by simpa only [hsnd] using hy, ?_, ?_, ?_⟩
    · rcases hdiag with h | h | h
      · exact Or.inl (by simpa only [hfst] using congrArg Fin.val h)
      · exact Or.inr (Or.inl (by simpa only [hsnd] using congrArg Fin.val h))
      · exact Or.inr (Or.inr (by simpa only [hfst, hsnd] using h))
    · rintro ⟨rfl, rfl⟩; rw [hkeep48] at hkeep; exact Bool.false_ne_true hkeep
    · rintro ⟨rfl, rfl⟩; rw [WeightedGraph.keepReducedEdge_symm, hkeep48] at hkeep
      exact Bool.false_ne_true hkeep
  · rintro ⟨hne, hx, hy, hdiag, h48, h84⟩
    refine ⟨⟨hne_iff.mpr hne, by simpa only [hfst] using hx,
      by simpa only [hsnd] using hy, ?_⟩, ?_⟩
    · rcases hdiag with h | h | h
      · exact Or.inl (Fin.ext (by simpa only [hfst] using h))
      · exact Or.inr (Or.inl (Fin.ext (by simpa only [hsnd] using h)))
      · exact Or.inr (Or.inr (by simpa only [hfst, hsnd] using h))
    · have hnot : ¬ (i = 4 ∧ 6 ≤ j.1) ∧ ¬ (j = 4 ∧ 6 ≤ i.1) :=
        r1Edge_not_bad i j (by rw [r1Edge, decide_eq_true_eq]; exact ⟨hne, hx, hy, hdiag, h48, h84⟩)
      rcases hi : svOfIdx i with u | (m | u) <;> rcases hj : svOfIdx j with v | (n | v)
      · rfl
      · rcases n with ⟨_ | _ | _, hn⟩ <;> [rfl; rfl; omega]
      · rfl
      · rcases m with ⟨_ | _ | _, hm⟩ <;> [rfl; rfl; omega]
      · rfl
      · rcases m with ⟨_ | _ | _, hm⟩
        · exfalso; apply hnot.1; refine ⟨?_, ?_⟩
          · have hi' := congrArg svIdx hi; rwa [svIdx_svOfIdx] at hi'
          · have hj' := congrArg svIdx hj; rw [svIdx_svOfIdx] at hj'
            dsimp [svIdx] at hj'; split_ifs at hj' <;> subst hj' <;> decide
        · exact WeightedGraph.keepReducedEdge_odd_inr (V_pos := IsoscelesPosVertex 1)
            (fun _ ↦ true) (0 : Fin 1) v
        · omega
      · rfl
      · rcases n with ⟨_ | _ | _, hn⟩
        · exfalso; apply hnot.2; refine ⟨?_, ?_⟩
          · have hj' := congrArg svIdx hj; rwa [svIdx_svOfIdx] at hj'
          · have hi' := congrArg svIdx hi; rw [svIdx_svOfIdx] at hi'
            dsimp [svIdx] at hi'; split_ifs at hi' <;> subst hi' <;> decide
        · rw [WeightedGraph.keepReducedEdge_symm]
          exact WeightedGraph.keepReducedEdge_odd_inr (V_pos := IsoscelesPosVertex 1)
            (fun _ ↦ true) (0 : Fin 1) u
        · omega
      · rfl

private def r1Perm0 : Fin 10 → Fin 10
  | 0 => 1 | 1 => 0 | 2 => 4 | 3 => 5 | 4 => 2 | 5 => 3 | 6 => 7 | 7 => 6 | 8 => 9 | 9 => 8
private def r1Perm1 : Fin 10 → Fin 10
  | 0 => 1 | 1 => 0 | 2 => 4 | 3 => 5 | 4 => 2 | 5 => 3 | 6 => 9 | 7 => 8 | 8 => 7 | 9 => 6
private def r1Perm2 : Fin 10 → Fin 10
  | 0 => 1 | 1 => 0 | 2 => 4 | 3 => 9 | 4 => 2 | 5 => 8 | 6 => 7 | 7 => 6 | 8 => 5 | 9 => 3

private abbrev R1Valid : Type :=
  {μ : TauCeti.PerfectMatching SplitVert1 //
    ∀ v, (isoscelesReducedGraph 1 (fun _ ↦ true)).Adj v (μ.val v)}

private lemma perfectMatchingCount_eq_three_of_three_valid {V : Type*} [Fintype V]
    (G : SimpleGraph V)
    (a b c : {μ : TauCeti.PerfectMatching V // ∀ v, G.Adj v (μ.val v)})
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hall : ∀ x : {μ : TauCeti.PerfectMatching V // ∀ v, G.Adj v (μ.val v)},
      x = a ∨ x = b ∨ x = c) :
    G.perfectMatchingCount = 3 := by
  classical
  rw [← card_valid_eq_perfectMatchingCount G]
  have huniv :
      (Finset.univ : Finset {μ : TauCeti.PerfectMatching V // ∀ v, G.Adj v (μ.val v)}) =
        {a, b, c} := Finset.ext fun x ↦
    ⟨fun _ ↦ by rcases hall x with rfl | rfl | rfl <;> simp, fun _ ↦ Finset.mem_univ x⟩
  rw [← Finset.card_univ, huniv, Finset.card_insert_of_notMem (by simp [hab, hac]),
    Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]

private def mkValidOfIdx {V : Type*} (G : SimpleGraph V) {m : ℕ}
    (ofIdx : Fin m → V) (idx : V → Fin m)
    (hLR : ∀ v, ofIdx (idx v) = v) (hRL : ∀ i, idx (ofIdx i) = i)
    (σ : Fin m → Fin m) (hinv : Function.Involutive σ) (hne : ∀ i, σ i ≠ i)
    (hadj : ∀ i, G.Adj (ofIdx i) (ofIdx (σ i))) :
    {μ : TauCeti.PerfectMatching V // ∀ v, G.Adj v (μ.val v)} :=
  let hinv' : Function.Involutive (fun v ↦ ofIdx (σ (idx v))) := fun v ↦ by
    dsimp only; rw [hRL, hinv, hLR]
  let hne' : ∀ v, ofIdx (σ (idx v)) ≠ v := fun v h ↦
    hne (idx v) (by have := congrArg idx h; rwa [hRL] at this)
  ⟨TauCeti.PerfectMatching.ofInvolutive hinv' hne', fun v ↦ by
    have h1 : (TauCeti.PerfectMatching.ofInvolutive hinv' hne').val v = ofIdx (σ (idx v)) :=
      TauCeti.PerfectMatching.ofInvolutive_apply hinv' hne' v
    rw [h1]; have h2 := hadj (idx v); rwa [hLR v] at h2⟩

private lemma mkValidOfIdx_apply {V : Type*} (G : SimpleGraph V) {m : ℕ}
    (ofIdx : Fin m → V) (idx : V → Fin m)
    (hLR : ∀ v, ofIdx (idx v) = v) (hRL : ∀ i, idx (ofIdx i) = i)
    (σ : Fin m → Fin m) (hinv : Function.Involutive σ) (hne : ∀ i, σ i ≠ i)
    (hadj : ∀ i, G.Adj (ofIdx i) (ofIdx (σ i))) (i : Fin m) :
    (mkValidOfIdx G ofIdx idx hLR hRL σ hinv hne hadj).1.val (ofIdx i) = ofIdx (σ i) := by
  have h1 : (mkValidOfIdx G ofIdx idx hLR hRL σ hinv hne hadj).1.val (ofIdx i) =
      ofIdx (σ (idx (ofIdx i))) :=
    TauCeti.PerfectMatching.ofInvolutive_apply _ _ (ofIdx i)
  rw [h1, hRL]

private abbrev r1_mkValid :=
  mkValidOfIdx (isoscelesReducedGraph 1 (fun _ ↦ true)) svOfIdx svIdx svOfIdx_svIdx svIdx_svOfIdx

private lemma r1_mkValid_apply (σ : Fin 10 → Fin 10) (hinv : Function.Involutive σ)
    (hne : ∀ i, σ i ≠ i)
    (hadj : ∀ i, (isoscelesReducedGraph 1 (fun _ ↦ true)).Adj (svOfIdx i) (svOfIdx (σ i)))
    (i : Fin 10) :
    (r1_mkValid σ hinv hne hadj).1.val (svOfIdx i) = svOfIdx (σ i) :=
  mkValidOfIdx_apply _ svOfIdx svIdx svOfIdx_svIdx svIdx_svOfIdx σ hinv hne hadj i

/-- Concrete witness for Remark 1 (`n = 4`): the reduced subgraph of $T_4$ has exactly `3`
perfect matchings. -/
theorem isoscelesReducedGraph_one_perfectMatchingCount :
    (isoscelesReducedGraph 1 (fun _ ↦ true)).perfectMatchingCount = 3 := by
  let N0 : R1Valid := r1_mkValid r1Perm0 (fun i ↦ by fin_cases i <;> rfl) (by decide)
    (fun i ↦ (r1_adj_iff_r1Edge i _).mpr (by fin_cases i <;> rfl))
  have hN0 (i : Fin 10) : N0.1.val (svOfIdx i) = svOfIdx (r1Perm0 i) := r1_mkValid_apply _ _ _ _ i
  let N1 : R1Valid := r1_mkValid r1Perm1 (fun i ↦ by fin_cases i <;> rfl) (by decide)
    (fun i ↦ (r1_adj_iff_r1Edge i _).mpr (by fin_cases i <;> rfl))
  have hN1 (i : Fin 10) : N1.1.val (svOfIdx i) = svOfIdx (r1Perm1 i) := r1_mkValid_apply _ _ _ _ i
  let N2 : R1Valid := r1_mkValid r1Perm2 (fun i ↦ by fin_cases i <;> rfl) (by decide)
    (fun i ↦ (r1_adj_iff_r1Edge i _).mpr (by fin_cases i <;> rfl))
  have hN2 (i : Fin 10) : N2.1.val (svOfIdx i) = svOfIdx (r1Perm2 i) := r1_mkValid_apply _ _ _ _ i
  have huniq (μ : R1Valid) : μ = N0 ∨ μ = N1 ∨ μ = N2 := by
    let τ : Fin 10 → Fin 10 := fun i ↦ svIdx (μ.1.val (svOfIdx i))
    have hτ_edge (i : Fin 10) : r1Edge i (τ i) = true := by
      apply (r1_adj_iff_r1Edge i (τ i)).mp
      dsimp [τ]; rw [svOfIdx_svIdx]; exact μ.2 (svOfIdx i)
    have hτ_inv (i : Fin 10) : τ (τ i) = i := by
      dsimp [τ]; rw [svOfIdx_svIdx, μ.1.apply_apply, svIdx_svOfIdx]
    have hcontra {a b c : Fin 10} (ha : τ a = b) (hb : τ b = c) (hne : c ≠ a) : False :=
      hne (by have := hτ_inv a; rw [ha, hb] at this; exact this)
    have h4 : τ 4 = 2 := (by decide : ∀ j, r1Edge 4 j = true → j = 2) _ (hτ_edge 4)
    have h2 : τ 2 = 4 := by rw [← h4, hτ_inv]
    have h0 : τ 0 = 1 ∨ τ 0 = 3 :=
      (by decide : ∀ j, r1Edge 0 j = true → j = 1 ∨ j = 3) _ (hτ_edge 0)
    have h1_adj : τ 1 = 0 ∨ τ 1 = 2 ∨ τ 1 = 3 :=
      (by decide : ∀ j, r1Edge 1 j = true → j = 0 ∨ j = 2 ∨ j = 3) _ (hτ_edge 1)
    have h0_eq : τ 0 = 1 := h0.resolve_right fun h ↦ by
      rcases h1_adj with h1 | h1 | h1
      · exact hcontra h1 h (by decide)
      · exact hcontra h1 h2 (by decide)
      · exact hcontra h1 (by rw [← h, hτ_inv]) (by decide)
    have h1_eq : τ 1 = 0 := by rw [← h0_eq, hτ_inv]
    have h3_adj : τ 3 = 0 ∨ τ 3 = 1 ∨ τ 3 = 2 ∨ τ 3 = 5 ∨ τ 3 = 9 :=
      (by decide : ∀ j, r1Edge 3 j = true → j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 5 ∨ j = 9) _ (hτ_edge 3)
    have h3 : τ 3 = 5 ∨ τ 3 = 9 := by
      rcases h3_adj with h3' | h3' | h3' | h3' | h3'
      · exact absurd h3' (fun h ↦ hcontra h h0_eq (by decide))
      · exact absurd h3' (fun h ↦ hcontra h h1_eq (by decide))
      · exact absurd h3' (fun h ↦ hcontra h h2 (by decide))
      · exact Or.inl h3'
      · exact Or.inr h3'
    have h6_adj : τ 6 = 7 ∨ τ 6 = 9 :=
      (by decide : ∀ j, r1Edge 6 j = true → j = 7 ∨ j = 9) _ (hτ_edge 6)
    have h8_adj : τ 8 = 2 ∨ τ 8 = 5 ∨ τ 8 = 7 ∨ τ 8 = 9 :=
      (by decide : ∀ j, r1Edge 8 j = true → j = 2 ∨ j = 5 ∨ j = 7 ∨ j = 9) _ (hτ_edge 8)
    have h7_adj : τ 7 = 6 ∨ τ 7 = 8 ∨ τ 7 = 9 :=
      (by decide : ∀ j, r1Edge 7 j = true → j = 6 ∨ j = 8 ∨ j = 9) _ (hτ_edge 7)
    have h5_adj : τ 5 = 2 ∨ τ 5 = 3 ∨ τ 5 = 8 ∨ τ 5 = 9 :=
      (by decide : ∀ j, r1Edge 5 j = true → j = 2 ∨ j = 3 ∨ j = 8 ∨ j = 9) _ (hτ_edge 5)
    have finish (σ : Fin 10 → Fin 10) (N : R1Valid)
        (hN : ∀ i : Fin 10, N.1.val (svOfIdx i) = svOfIdx (σ i))
        (hτ : ∀ i : Fin 10, τ i = σ i) : μ = N := by
      refine Subtype.ext (Subtype.ext (Equiv.ext fun v ↦ ?_))
      have hv : v = svOfIdx (svIdx v) := (svOfIdx_svIdx v).symm
      calc μ.1.val v = svOfIdx (τ (svIdx v)) := (svOfIdx_svIdx (μ.1.val v)).symm.trans
            (congrArg (fun z ↦ svOfIdx (svIdx (μ.1.val z))) hv)
        _ = svOfIdx (σ (svIdx v)) := by rw [hτ]
        _ = N.1.val (svOfIdx (svIdx v)) := (hN _).symm
        _ = N.1.val v := congrArg _ hv.symm
    rcases h3 with h3_5 | h3_9
    · have h5_3 : τ 5 = 3 := by rw [← h3_5, hτ_inv]
      rcases h6_adj with h6_7 | h6_9
      · have h7_6 : τ 7 = 6 := by rw [← h6_7, hτ_inv]
        have h8_9 : τ 8 = 9 := by
          rcases h8_adj with h8' | h8' | h8' | h8'
          · exact absurd h8' (fun h ↦ hcontra h h2 (by decide))
          · exact absurd h8' (fun h ↦ hcontra h h5_3 (by decide))
          · exact absurd h8' (fun h ↦ hcontra h h7_6 (by decide))
          · exact h8'
        have h9_8 : τ 9 = 8 := by rw [← h8_9, hτ_inv]
        exact Or.inl (finish r1Perm0 N0 hN0 fun i ↦ by
          fin_cases i <;> dsimp only <;> assumption)
      · have h9_6 : τ 9 = 6 := by rw [← h6_9, hτ_inv]
        have h7_8 : τ 7 = 8 := by
          rcases h7_adj with h7' | h7' | h7'
          · exact absurd h7' (fun h ↦ hcontra h h6_9 (by decide))
          · exact h7'
          · exact absurd h7' (fun h ↦ hcontra h h9_6 (by decide))
        have h8_7 : τ 8 = 7 := by rw [← h7_8, hτ_inv]
        exact Or.inr (Or.inl (finish r1Perm1 N1 hN1 fun i ↦ by
          fin_cases i <;> dsimp only <;> assumption))
    · have h9_3 : τ 9 = 3 := by rw [← h3_9, hτ_inv]
      have h6_7 : τ 6 = 7 := h6_adj.resolve_right fun h ↦ hcontra h h9_3 (by decide)
      have h7_6 : τ 7 = 6 := by rw [← h6_7, hτ_inv]
      have h5_8 : τ 5 = 8 := by
        rcases h5_adj with h5' | h5' | h5' | h5'
        · exact absurd h5' (fun h ↦ hcontra h h2 (by decide))
        · exact absurd h5' (fun h ↦ hcontra h h3_9 (by decide))
        · exact h5'
        · exact absurd h5' (fun h ↦ hcontra h h9_3 (by decide))
      have h8_5 : τ 8 = 5 := by rw [← h5_8, hτ_inv]
      exact Or.inr (Or.inr (finish r1Perm2 N2 hN2 fun i ↦ by
        fin_cases i <;> dsimp only <;> assumption))
  have hne01 : N0 ≠ N1 := fun h ↦ absurd (congrArg svIdx
    ((hN0 6).symm.trans ((congrArg (fun ν : R1Valid ↦ ν.1.val (svOfIdx 6)) h).trans (hN1 6))))
    (by decide)
  have hne02 : N0 ≠ N2 := fun h ↦ absurd (congrArg svIdx
    ((hN0 5).symm.trans ((congrArg (fun ν : R1Valid ↦ ν.1.val (svOfIdx 5)) h).trans (hN2 5))))
    (by decide)
  have hne12 : N1 ≠ N2 := fun h ↦ absurd (congrArg svIdx
    ((hN1 5).symm.trans ((congrArg (fun ν : R1Valid ↦ ν.1.val (svOfIdx 5)) h).trans (hN2 5))))
    (by decide)
  exact perfectMatchingCount_eq_three_of_three_valid
    (isoscelesReducedGraph 1 (fun _ ↦ true)) N0 N1 N2 hne01 hne02 hne12 huniq

/-- Concrete witness for Remark 1 (`n = 4`): the reduced subgraph of $T_4$ has an odd number of
perfect matchings. -/
theorem isoscelesReducedGraph_one_odd :
    Odd (isoscelesReducedGraph 1 (fun _ ↦ true)).perfectMatchingCount := by
  rw [isoscelesReducedGraph_one_perfectMatchingCount]; exact ⟨1, rfl⟩

/-- Concrete witness for Remark 1 (`n = 4`): `(isoscelesTriangleGraph 4).perfectMatchingCount = 6`.
-/
theorem isoscelesTriangleGraph_four_perfectMatchingCount :
    (isoscelesTriangleGraph 4).perfectMatchingCount = 6 := by
  rw [show (4 : ℕ) = 4 * 1 from rfl,
    isoscelesTriangleGraph_perfectMatchingCount_eq_two_pow_mul_reduced 1 (fun _ ↦ true),
    isoscelesReducedGraph_one_perfectMatchingCount]
  rfl

private def t3OfIdx : Fin 6 → IsoscelesVertex 3
  | 0 => mkIsoVertex 0 0 (by omega) (by omega) (by omega)
  | 1 => mkIsoVertex 0 1 (by omega) (by omega) (by omega)
  | 2 => mkIsoVertex 0 2 (by omega) (by omega) (by omega)
  | 3 => mkIsoVertex 1 1 (by omega) (by omega) (by omega)
  | 4 => mkIsoVertex 1 2 (by omega) (by omega) (by omega)
  | 5 => mkIsoVertex 2 2 (by omega) (by omega) (by omega)

private def t3Idx (v : IsoscelesVertex 3) : Fin 6 :=
  if v.1.1.1 = 0 then (if v.1.2.1 = 0 then 0 else if v.1.2.1 = 1 then 1 else 2)
  else if v.1.1.1 = 1 then (if v.1.2.1 = 1 then 3 else 4)
  else 5

private lemma t3OfIdx_t3Idx (v : IsoscelesVertex 3) : t3OfIdx (t3Idx v) = v := by
  have h1 : v.1.1.1 ≤ v.1.2.1 := v.2; have h2 : v.1.2.1 < 3 := v.1.2.isLt
  dsimp only [t3Idx]; split_ifs <;>
    refine Subtype.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) <;>
    dsimp [t3OfIdx, mkIsoVertex] <;> omega

private lemma t3Idx_t3OfIdx (i : Fin 6) : t3Idx (t3OfIdx i) = i := by fin_cases i <;> rfl

private lemma t3OfIdx_injective : Function.Injective t3OfIdx :=
  fun _ _ h ↦ by simpa [t3Idx_t3OfIdx] using congrArg t3Idx h

private def t3X : Fin 6 → ℕ | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 1 | 4 => 1 | 5 => 2
private def t3Y : Fin 6 → ℕ | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 2 | 5 => 2

private lemma t3OfIdx_fst (i : Fin 6) : (t3OfIdx i).1.1.1 = t3X i := by fin_cases i <;> rfl
private lemma t3OfIdx_snd (i : Fin 6) : (t3OfIdx i).1.2.1 = t3Y i := by fin_cases i <;> rfl

private def t3Edge (i j : Fin 6) : Bool :=
  decide (i ≠ j ∧
    ((t3X i : ℤ) - t3X j = -1 ∨ (t3X i : ℤ) - t3X j = 0 ∨ (t3X i : ℤ) - t3X j = 1) ∧
    ((t3Y i : ℤ) - t3Y j = -1 ∨ (t3Y i : ℤ) - t3Y j = 0 ∨ (t3Y i : ℤ) - t3Y j = 1) ∧
    (t3X i = t3X j ∨ t3Y i = t3Y j ∨ (t3X i + t3Y i) % 2 = 0))

private lemma t3_adj_iff_t3Edge (i j : Fin 6) :
    (isoscelesTriangleGraph 3).Adj (t3OfIdx i) (t3OfIdx j) ↔ t3Edge i j = true := by
  rw [isoscelesTriangleGraph_adj, t3Edge, decide_eq_true_eq]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Nat.even_iff, ne_eq,
    t3OfIdx_injective.eq_iff, Fin.ext_iff, t3OfIdx_fst, t3OfIdx_snd]

private def t3Perm1 : Fin 6 → Fin 6 | 0 => 1 | 1 => 0 | 2 => 4 | 3 => 5 | 4 => 2 | 5 => 3
private def t3Perm2 : Fin 6 → Fin 6 | 0 => 3 | 1 => 2 | 2 => 1 | 3 => 0 | 4 => 5 | 5 => 4

private abbrev t3_mkValid :=
  mkValidOfIdx (isoscelesTriangleGraph 3) t3OfIdx t3Idx t3OfIdx_t3Idx t3Idx_t3OfIdx

private lemma t3_mkValid_apply (σ : Fin 6 → Fin 6) (hinv : Function.Involutive σ)
    (hne : ∀ i, σ i ≠ i)
    (hadj : ∀ i, (isoscelesTriangleGraph 3).Adj (t3OfIdx i) (t3OfIdx (σ i))) (i : Fin 6) :
    (t3_mkValid σ hinv hne hadj).1.val (t3OfIdx i) = t3OfIdx (σ i) :=
  mkValidOfIdx_apply _ t3OfIdx t3Idx t3OfIdx_t3Idx t3Idx_t3OfIdx σ hinv hne hadj i

/-- Concrete check at `n = 3`: `(isoscelesTriangleGraph 3).perfectMatchingCount = 3`. -/
theorem isoscelesTriangleGraph_three_perfectMatchingCount :
    (isoscelesTriangleGraph 3).perfectMatchingCount = 3 := by
  let M0 : ValidIsoscelesMatching 3 := symmIsoscelesMatching 0
  have hM0 (i : Fin 6) : M0.1.val (t3OfIdx i) = t3OfIdx (![1, 0, 3, 2, 5, 4] i) := by
    dsimp [M0]; rw [symmIsoscelesMatching_val]; fin_cases i <;> dsimp only <;> rfl
  let M1 : ValidIsoscelesMatching 3 := t3_mkValid t3Perm1 (fun i ↦ by fin_cases i <;> rfl)
    (by decide) (fun i ↦ (t3_adj_iff_t3Edge i _).mpr (by fin_cases i <;> rfl))
  have hM1 (i : Fin 6) : M1.1.val (t3OfIdx i) = t3OfIdx (t3Perm1 i) := t3_mkValid_apply _ _ _ _ i
  let M2 : ValidIsoscelesMatching 3 := t3_mkValid t3Perm2 (fun i ↦ by fin_cases i <;> rfl)
    (by decide) (fun i ↦ (t3_adj_iff_t3Edge i _).mpr (by fin_cases i <;> rfl))
  have hM2 (i : Fin 6) : M2.1.val (t3OfIdx i) = t3OfIdx (t3Perm2 i) := t3_mkValid_apply _ _ _ _ i
  have huniq (μ : ValidIsoscelesMatching 3) : μ = M0 ∨ μ = M1 ∨ μ = M2 := by
    let τ : Fin 6 → Fin 6 := fun i ↦ t3Idx (μ.1.val (t3OfIdx i))
    have hτ_edge (i : Fin 6) : t3Edge i (τ i) = true := by
      apply (t3_adj_iff_t3Edge i (τ i)).mp
      dsimp [τ]; rw [t3OfIdx_t3Idx]; exact μ.2 (t3OfIdx i)
    have hτ_inv (i : Fin 6) : τ (τ i) = i := by
      dsimp [τ]; rw [t3OfIdx_t3Idx, μ.1.apply_apply, t3Idx_t3OfIdx]
    have hcontra {a b c : Fin 6} (ha : τ a = b) (hb : τ b = c) (hne : c ≠ a) : False :=
      hne (by have := hτ_inv a; rw [ha, hb] at this; exact this)
    have h0 : τ 0 = 1 ∨ τ 0 = 3 :=
      (by decide : ∀ j, t3Edge 0 j = true → j = 1 ∨ j = 3) _ (hτ_edge 0)
    have h5 : τ 5 = 3 ∨ τ 5 = 4 :=
      (by decide : ∀ j, t3Edge 5 j = true → j = 3 ∨ j = 4) _ (hτ_edge 5)
    have h2_adj : τ 2 = 1 ∨ τ 2 = 3 ∨ τ 2 = 4 :=
      (by decide : ∀ j, t3Edge 2 j = true → j = 1 ∨ j = 3 ∨ j = 4) _ (hτ_edge 2)
    have h1_adj : τ 1 = 0 ∨ τ 1 = 2 ∨ τ 1 = 3 :=
      (by decide : ∀ j, t3Edge 1 j = true → j = 0 ∨ j = 2 ∨ j = 3) _ (hτ_edge 1)
    have h4_adj : τ 4 = 2 ∨ τ 4 = 3 ∨ τ 4 = 5 :=
      (by decide : ∀ j, t3Edge 4 j = true → j = 2 ∨ j = 3 ∨ j = 5) _ (hτ_edge 4)
    have finish (σ : Fin 6 → Fin 6) (N : ValidIsoscelesMatching 3)
        (hN : ∀ i : Fin 6, N.1.val (t3OfIdx i) = t3OfIdx (σ i))
        (hτ : ∀ i : Fin 6, τ i = σ i) : μ = N := by
      refine Subtype.ext (Subtype.ext (Equiv.ext fun v ↦ ?_))
      have hv : v = t3OfIdx (t3Idx v) := (t3OfIdx_t3Idx v).symm
      calc μ.1.val v = t3OfIdx (τ (t3Idx v)) := (t3OfIdx_t3Idx (μ.1.val v)).symm.trans
            (congrArg (fun z ↦ t3OfIdx (t3Idx (μ.1.val z))) hv)
        _ = t3OfIdx (σ (t3Idx v)) := by rw [hτ]
        _ = N.1.val (t3OfIdx (t3Idx v)) := (hN _).symm
        _ = N.1.val v := congrArg _ hv.symm
    rcases h0 with h0_1 | h0_3
    · have h1_0 : τ 1 = 0 := by rw [← h0_1, hτ_inv]
      rcases h5 with h5_3 | h5_4
      · have h3_5 : τ 3 = 5 := by rw [← h5_3, hτ_inv]
        have h2_4 : τ 2 = 4 := by
          rcases h2_adj with h2' | h2' | h2'
          · exact absurd h2' (fun h ↦ hcontra h h1_0 (by decide))
          · exact absurd h2' (fun h ↦ hcontra h h3_5 (by decide))
          · exact h2'
        have h4_2 : τ 4 = 2 := by rw [← h2_4, hτ_inv]
        exact Or.inr (Or.inl (finish t3Perm1 M1 hM1 fun i ↦ by
          fin_cases i <;> dsimp only <;> assumption))
      · have h4_5 : τ 4 = 5 := by rw [← h5_4, hτ_inv]
        have h2_3 : τ 2 = 3 := by
          rcases h2_adj with h2' | h2' | h2'
          · exact absurd h2' (fun h ↦ hcontra h h1_0 (by decide))
          · exact h2'
          · exact absurd h2' (fun h ↦ hcontra h h4_5 (by decide))
        have h3_2 : τ 3 = 2 := by rw [← h2_3, hτ_inv]
        exact Or.inl (finish (![1, 0, 3, 2, 5, 4]) M0 hM0 fun i ↦ by
          fin_cases i <;> dsimp only <;> assumption)
    · have h3_0 : τ 3 = 0 := by rw [← h0_3, hτ_inv]
      have h1_2 : τ 1 = 2 := by
        rcases h1_adj with h1' | h1' | h1'
        · exact absurd h1' (fun h ↦ hcontra h h0_3 (by decide))
        · exact h1'
        · exact absurd h1' (fun h ↦ hcontra h h3_0 (by decide))
      have h2_1 : τ 2 = 1 := by rw [← h1_2, hτ_inv]
      have h4_5 : τ 4 = 5 := by
        rcases h4_adj with h4' | h4' | h4'
        · exact absurd h4' (fun h ↦ hcontra h h2_1 (by decide))
        · exact absurd h4' (fun h ↦ hcontra h h3_0 (by decide))
        · exact h4'
      have h5_4 : τ 5 = 4 := by rw [← h4_5, hτ_inv]
      exact Or.inr (Or.inr (finish t3Perm2 M2 hM2 fun i ↦ by
        fin_cases i <;> dsimp only <;> assumption))
  have hne01 : M0 ≠ M1 := fun h ↦ absurd (congrArg t3Idx
    ((hM0 2).symm.trans ((congrArg (fun ν : ValidIsoscelesMatching 3 ↦ ν.1.val _) h).trans
      (hM1 2)))) (by decide)
  have hne02 : M0 ≠ M2 := fun h ↦ absurd (congrArg t3Idx
    ((hM0 0).symm.trans ((congrArg (fun ν : ValidIsoscelesMatching 3 ↦ ν.1.val _) h).trans
      (hM2 0)))) (by decide)
  have hne12 : M1 ≠ M2 := fun h ↦ absurd (congrArg t3Idx
    ((hM1 0).symm.trans ((congrArg (fun ν : ValidIsoscelesMatching 3 ↦ ν.1.val _) h).trans
      (hM2 0)))) (by decide)
  exact perfectMatchingCount_eq_three_of_three_valid
    (isoscelesTriangleGraph 3) M0 M1 M2 hne01 hne02 hne12 huniq

end CombinedAndWitnesses

end Papers.arxiv_2609_38493

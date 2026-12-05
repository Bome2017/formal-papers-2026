/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalPapers Contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pratik Shastri, "Lower Bounds for
   Noncommutative Circuits with Low Syntactic Degree", lipics-itcs-2026-115, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2026.115. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.Palindrome
public import Papers.lipics_itcs_2026_115.SyntacticDegree
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# The Two-Alphabet Palindrome Polynomial and `X, Y`-Separated Decomposition

Defines the separated palindrome polynomial `Pal_{n, d}(X, Y) ∈ F⟨X, Y⟩` over disjoint
variable sets `X` and `Y` (`palXY`), together with the five-part word decomposition
`f = f_1 + f_X + f_Y + f_{XY} + f_other` and `Y`-coefficient extraction `coeffY` used in
Pratik Shastri, *Lower Bounds for Noncommutative Circuits with Low Syntactic Degree*
(`lipics-itcs-2026-115`, Sections 2–4).

## Main definitions

* `Papers.«lipics-itcs-2026-115».palXY`: the separated palindrome polynomial `Pal_{n, d}(X, Y)`
  in `FreeAlgebra K (Fin n ⊕ Fin n)`.
* `Papers.«lipics-itcs-2026-115».IsOneWord`, `IsPureXWord`, `IsPureYWord`, `IsXYWord`: word
  predicates on `FreeMonoid (X ⊕ Y)`.
* `Papers.«lipics-itcs-2026-115».partConst`, `partX`, `partY`, `partXY`: linear projections onto
  the constant, pure-`X`, pure-`Y`, and separated `XY` components.
* `Papers.«lipics-itcs-2026-115».coeffY`: coefficient of a `Y`-monomial `m` as an element of
  `FreeAlgebra K X`.
* `Papers.«lipics-itcs-2026-115».projX`: projection of pure-`X` polynomials into `FreeAlgebra K X`.

## Main results

* `Papers.«lipics-itcs-2026-115».coeff_palXY`: explicit monomial coefficients of `Pal_{n, d}(X, Y)`.
* `Papers.«lipics-itcs-2026-115».partConst_mul`, `partX_mul`, `partY_mul`, `partXY_mul`:
  multiplicative decomposition rules for the four parts.
* `Papers.«lipics-itcs-2026-115».coeffY_partXY_mul`: coefficient-extraction formulas for the
  product of separated polynomials.
* `Papers.«lipics-itcs-2026-115».card_le_of_monomials_subset_span`: dimension bound showing any
  finite spanning set for all degree-`d` `X`-monomials has size at least `n ^ d`.
-/

public section

namespace Papers.lipics_itcs_2026_115

open Cslib.Circuits FreeAlgebra

private theorem algHom_lift_ι {K A B : Type*} [CommSemiring K]
    (φ : FreeAlgebra K A →ₐ[K] FreeAlgebra K B) (g : A → FreeAlgebra K B)
    (hg : ∀ a, φ (ι K a) = g a) (w : FreeMonoid A) :
    φ (FreeMonoid.lift (ι K) w) = FreeMonoid.lift g w := by
  suffices ∀ l : List A,
      φ (FreeMonoid.lift (ι K) (FreeMonoid.ofList l)) =
        FreeMonoid.lift g (FreeMonoid.ofList l) from
    this w.toList
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    change φ (FreeMonoid.lift (ι K) (FreeMonoid.of a * FreeMonoid.ofList l)) =
      FreeMonoid.lift g (FreeMonoid.of a * FreeMonoid.ofList l)
    simp only [map_mul, FreeMonoid.lift_eval_of, hg, ih]

section PalindromeXY

variable (K : Type*) [CommSemiring K]

/-- The separated palindrome polynomial `Pal_{n, d}(X, Y) = ∑_{u ∈ [n]^d} x_u y_{u^R}` over
disjoint variable alphabets `Fin n ⊕ Fin n`. -/
noncomputable def palXY (n d : ℕ) : FreeAlgebra K (Fin n ⊕ Fin n) :=
  ∑ u : Fin d → Fin n,
    FreeMonoid.lift (ι K) (FreeMonoid.ofFn (Sum.inl ∘ u)) *
      FreeMonoid.lift (ι K) (FreeMonoid.ofFn (Sum.inr ∘ u ∘ Fin.rev))

theorem palXY_eq_sum_lift (n d : ℕ) :
    palXY K n d = ∑ u : Fin d → Fin n,
      FreeMonoid.lift (ι K)
        (FreeMonoid.ofFn (Sum.inl ∘ u) * FreeMonoid.ofFn (Sum.inr ∘ u ∘ Fin.rev)) := by
  simp only [palXY, map_mul]

/-- The coefficient of `x_a y_b` in `Pal_{n, d}(X, Y)` is `1` if `b` is the reverse of `a` and
`0` otherwise. -/
theorem coeff_palXY {n d : ℕ} (a b : Fin d → Fin n) :
    coeff (FreeMonoid.ofFn (Sum.inl ∘ a) * FreeMonoid.ofFn (Sum.inr ∘ b)) (palXY K n d) =
      if a ∘ Fin.rev = b then 1 else 0 := by
  classical
  rw [palXY_eq_sum_lift, map_sum, Finset.sum_eq_single a]
  · rw [coeff_lift_ι]
    split_ifs with h
    · have h' : FreeMonoid.ofFn (Sum.inl ∘ a) * FreeMonoid.ofFn (Sum.inr ∘ a ∘ Fin.rev) =
          FreeMonoid.ofFn (Sum.inl ∘ a) * FreeMonoid.ofFn (Sum.inr ∘ b) := by
        rw [h]
      simp [h']
    · refine Finsupp.single_eq_of_ne' fun h' => h ?_
      have hinj := (FreeMonoid.ofFn_mul_ofFn_injective h').2
      funext i
      exact Sum.inr.inj (congrFun hinj i)
  · intro u _ hu
    rw [coeff_lift_ι]
    refine Finsupp.single_eq_of_ne' fun h' => hu ?_
    have hinj := (FreeMonoid.ofFn_mul_ofFn_injective h').1
    funext i
    exact Sum.inl.inj (congrFun hinj i)
  · simp

/-- `Pal_{n, d}(X, Y)` is homogeneous of degree `2d`. -/
theorem isHomogeneous_palXY {n d : ℕ} : (palXY K n d).IsHomogeneous (d + d) := by
  rw [palXY_eq_sum_lift]
  refine IsHomogeneous.sum _ _ fun u _ => ?_
  have hdeg :
      (FreeMonoid.ofFn (Sum.inl ∘ u) *
        FreeMonoid.ofFn (Sum.inr ∘ u ∘ Fin.rev)).toList.length = d + d := by
    simp [FreeMonoid.length_ofFn]
  rw [← hdeg]
  exact isHomogeneous_lift_ι _

/-- Over a nontrivial ring with `n ≥ 1`, `Pal_{n, d}(X, Y)` has no degree bound `< 2d`. -/
theorem not_hasDegreeLE_palXY [Nontrivial K] {n d : ℕ} (hn : 1 ≤ n)
    {m : ℕ} (hm : m < d + d) : ¬ HasDegreeLE (palXY K n d) m := by
  intro h
  let i₀ : Fin n := ⟨0, hn⟩
  let a : Fin d → Fin n := fun _ => i₀
  let w := FreeMonoid.ofFn (Sum.inl ∘ a) * FreeMonoid.ofFn (Sum.inr ∘ (a ∘ Fin.rev))
  have hw : coeff w (palXY K n d) ≠ 0 := by
    dsimp [w]
    rw [coeff_palXY (K := K) a (a ∘ Fin.rev)]
    simp
  have hlen : w.toList.length ≤ m := h w hw
  simp only [w, FreeMonoid.toList_mul, List.length_append, FreeMonoid.length_ofFn] at hlen
  omega

/-- Identifying `X` and `Y` reduces `Pal_{n, d}(X, Y)` to `Cslib.Circuits.Arithmetic.palindrome`. -/
theorem lift_sum_elim_palXY (n d : ℕ) :
    FreeAlgebra.lift K (Sum.elim (ι K) (ι K)) (palXY K n d) =
      Cslib.Circuits.Arithmetic.palindrome K (Fin n) d := by
  have hLR : ∀ (s : Fin n → Fin n ⊕ Fin n)
      (hs : ∀ i, Sum.elim (ι K) (ι K) (s i) = ι K i) {k : ℕ} (u : Fin k → Fin n),
      FreeAlgebra.lift K (Sum.elim (ι K) (ι K))
        (FreeMonoid.lift (ι K) (FreeMonoid.ofFn (s ∘ u))) =
        FreeMonoid.lift (ι K) (FreeMonoid.ofFn u) := by
    intro s hs k u
    rw [algHom_lift_ι _ (Sum.elim (ι K) (ι K)) (fun x => by simp)]
    have hmap : ∀ l : List (Fin n),
        FreeMonoid.lift (Sum.elim (ι K) (ι K)) (FreeMonoid.ofList (l.map s)) =
          FreeMonoid.lift (ι K) (FreeMonoid.ofList l) := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih =>
        change FreeMonoid.lift (Sum.elim (ι K) (ι K))
          (FreeMonoid.of (s a) * FreeMonoid.ofList (l.map s)) =
          FreeMonoid.lift (ι K) (FreeMonoid.of a * FreeMonoid.ofList l)
        simp only [map_mul, FreeMonoid.lift_eval_of, hs, ih]
    simpa [FreeMonoid.ofFn, List.map_ofFn, Function.comp_def] using hmap (List.ofFn u)
  have hsum : FreeAlgebra.lift K (Sum.elim (ι K) (ι K)) (palXY K n d) =
      ∑ u : Fin d → Fin n, FreeMonoid.lift (ι K)
        (FreeMonoid.ofFn u * FreeMonoid.ofFn (u ∘ Fin.rev)) := by
    rw [palXY, map_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [map_mul, hLR Sum.inl (fun _ => rfl) u,
      hLR Sum.inr (fun _ => rfl) (u ∘ Fin.rev), map_mul]
  rw [hsum]
  apply ext_coeff
  intro w
  by_cases hlen : w.toList.length = d + d
  · have hlen1 : (FreeMonoid.ofList (w.toList.take d)).toList.length = d := by
      simp [hlen]
    have hlen2 : (FreeMonoid.ofList (w.toList.drop d)).toList.length = d := by
      simp [hlen]
    obtain ⟨a, ha⟩ := FreeMonoid.exists_ofFn_eq _ hlen1
    obtain ⟨b, hb⟩ := FreeMonoid.exists_ofFn_eq _ hlen2
    have hw : w = FreeMonoid.ofFn a * FreeMonoid.ofFn b := by
      rw [ha, hb]
      exact (congrArg FreeMonoid.ofList (List.take_append_drop d w.toList)).symm
    rw [hw, Cslib.Circuits.Arithmetic.coeff_palindrome, map_sum, Finset.sum_eq_single a]
    · rw [coeff_lift_ι]
      split_ifs with hrev
      · simp [hrev]
      · refine Finsupp.single_eq_of_ne' fun h => hrev ?_
        exact (FreeMonoid.ofFn_mul_ofFn_injective h).2
    · intro u _ hu
      rw [coeff_lift_ι]
      refine Finsupp.single_eq_of_ne' fun h => hu ?_
      exact (FreeMonoid.ofFn_mul_ofFn_injective h).1
    · simp
  · have hlhs : (∑ u : Fin d → Fin n, FreeMonoid.lift (ι K)
        (FreeMonoid.ofFn u * FreeMonoid.ofFn (u ∘ Fin.rev))).IsHomogeneous (d + d) := by
      refine IsHomogeneous.sum _ _ fun u _ => ?_
      have hd : (FreeMonoid.ofFn u * FreeMonoid.ofFn (u ∘ Fin.rev)).toList.length = d + d := by
        simp [FreeMonoid.length_ofFn]
      rw [← hd]
      exact isHomogeneous_lift_ι _
    rw [hlhs.coeff_eq_zero hlen,
      Cslib.Circuits.Arithmetic.isHomogeneous_palindrome.coeff_eq_zero hlen]

end PalindromeXY

section WordClasses

variable {X Y : Type*}

/-- The empty word in `FreeMonoid (X ⊕ Y)`. -/
def IsOneWord (w : FreeMonoid (X ⊕ Y)) : Prop := w = 1

/-- A nonempty word consisting solely of `X` variables (`Sum.inl`). -/
def IsPureXWord (w : FreeMonoid (X ⊕ Y)) : Prop :=
  ∃ xs : List X, xs ≠ [] ∧ w = FreeMonoid.ofList (xs.map Sum.inl)

/-- A nonempty word consisting solely of `Y` variables (`Sum.inr`). -/
def IsPureYWord (w : FreeMonoid (X ⊕ Y)) : Prop :=
  ∃ ys : List Y, ys ≠ [] ∧ w = FreeMonoid.ofList (ys.map Sum.inr)

/-- A word containing at least one `X` variable and at least one `Y` variable, with every `X`
preceding every `Y`. -/
def IsXYWord (w : FreeMonoid (X ⊕ Y)) : Prop :=
  ∃ (xs : List X) (ys : List Y), xs ≠ [] ∧ ys ≠ [] ∧
    w = FreeMonoid.ofList (xs.map Sum.inl) * FreeMonoid.ofList (ys.map Sum.inr)

theorem isOneWord_iff_toList {w : FreeMonoid (X ⊕ Y)} :
    IsOneWord w ↔ w.toList = [] :=
  ⟨fun h => by subst h; rfl, fun h => FreeMonoid.ext h⟩

theorem isPureXWord_of_map_inl {u : FreeMonoid X} (hu : u ≠ 1) :
    IsPureXWord (Y := Y) (u.map Sum.inl) :=
  ⟨u.toList, fun h => hu (FreeMonoid.ext h), rfl⟩

theorem isPureYWord_of_map_inr {m : FreeMonoid Y} (hm : m ≠ 1) :
    IsPureYWord (X := X) (m.map Sum.inr) :=
  ⟨m.toList, fun h => hm (FreeMonoid.ext h), rfl⟩

theorem isXYWord_of_map {u : FreeMonoid X} {m : FreeMonoid Y} (hu : u ≠ 1) (hm : m ≠ 1) :
    IsXYWord (u.map Sum.inl * m.map Sum.inr) :=
  ⟨u.toList, m.toList, fun h => hu (FreeMonoid.ext h), fun h => hm (FreeMonoid.ext h), rfl⟩

theorem isOneWord_mul_iff {u v : FreeMonoid (X ⊕ Y)} :
    IsOneWord (u * v) ↔ IsOneWord u ∧ IsOneWord v := by
  simp [isOneWord_iff_toList]

private theorem list_map_inl_inj {l₁ l₂ : List X}
    (h : l₁.map (Sum.inl : X → X ⊕ Y) = l₂.map Sum.inl) : l₁ = l₂ :=
  List.map_injective_iff.mpr Sum.inl_injective h

private theorem list_map_inr_inj {l₁ l₂ : List Y}
    (h : l₁.map (Sum.inr : Y → X ⊕ Y) = l₂.map Sum.inr) : l₁ = l₂ :=
  List.map_injective_iff.mpr Sum.inr_injective h

private theorem not_mem_inr_of_map_inl {xs : List X} {y : Y} :
    Sum.inr y ∉ xs.map (Sum.inl : X → X ⊕ Y) := by
  simp

private theorem map_inl_eq_append_iff {xs : List X} {l₁ l₂ : List (X ⊕ Y)}
    (h : xs.map Sum.inl = l₁ ++ l₂) :
    ∃ xs₁ xs₂ : List X, xs = xs₁ ++ xs₂ ∧ l₁ = xs₁.map Sum.inl ∧ l₂ = xs₂.map Sum.inl := by
  refine ⟨xs.take l₁.length, xs.drop l₁.length, (List.take_append_drop _ _).symm, ?_, ?_⟩
  · have h1 := congrArg (List.take l₁.length) h
    rw [List.take_left, ← List.map_take] at h1
    exact h1.symm
  · have h2 := congrArg (List.drop l₁.length) h
    rw [List.drop_left, ← List.map_drop] at h2
    exact h2.symm

private theorem map_inr_eq_append_iff {ys : List Y} {l₁ l₂ : List (X ⊕ Y)}
    (h : ys.map Sum.inr = l₁ ++ l₂) :
    ∃ ys₁ ys₂ : List Y, ys = ys₁ ++ ys₂ ∧ l₁ = ys₁.map Sum.inr ∧ l₂ = ys₂.map Sum.inr := by
  refine ⟨ys.take l₁.length, ys.drop l₁.length, (List.take_append_drop _ _).symm, ?_, ?_⟩
  · have h1 := congrArg (List.take l₁.length) h
    rw [List.take_left, ← List.map_take] at h1
    exact h1.symm
  · have h2 := congrArg (List.drop l₁.length) h
    rw [List.drop_left, ← List.map_drop] at h2
    exact h2.symm

theorem isPureXWord_mul_iff {u v : FreeMonoid (X ⊕ Y)} :
    IsPureXWord (u * v) ↔
      (IsPureXWord u ∧ IsPureXWord v) ∨
        (IsPureXWord u ∧ IsOneWord v) ∨
        (IsOneWord u ∧ IsPureXWord v) := by
  constructor
  · rintro ⟨xs, hxs, huv⟩
    have hlist := congrArg FreeMonoid.toList huv
    rw [FreeMonoid.toList_mul, FreeMonoid.toList_ofList] at hlist
    obtain ⟨xs₁, xs₂, rfl, hu, hv⟩ := map_inl_eq_append_iff hlist.symm
    by_cases h1 : xs₁ = []
    · right; right
      subst h1
      simp only [List.nil_append, List.map_nil] at hxs hu hv
      exact ⟨FreeMonoid.ext hu, ⟨xs₂, hxs, FreeMonoid.ext hv⟩⟩
    · by_cases h2 : xs₂ = []
      · right; left
        subst h2
        simp only [List.append_nil, List.map_nil] at hxs hu hv
        exact ⟨⟨xs₁, h1, FreeMonoid.ext hu⟩, FreeMonoid.ext hv⟩
      · left
        exact ⟨⟨xs₁, h1, FreeMonoid.ext hu⟩, ⟨xs₂, h2, FreeMonoid.ext hv⟩⟩
  · rintro (⟨⟨xs₁, h1, rfl⟩, ⟨xs₂, h2, rfl⟩⟩ |
        ⟨⟨xs₁, h1, rfl⟩, hv⟩ | ⟨hu, ⟨xs₂, h2, rfl⟩⟩)
    · exact ⟨xs₁ ++ xs₂, List.append_ne_nil_of_left_ne_nil h1 xs₂,
        by simp [← FreeMonoid.ofList_append]⟩
    · rw [isOneWord_iff_toList] at hv
      rw [FreeMonoid.ext hv]
      exact ⟨xs₁, h1, by simp⟩
    · rw [isOneWord_iff_toList] at hu
      rw [FreeMonoid.ext hu]
      exact ⟨xs₂, h2, by simp⟩

theorem isPureYWord_mul_iff {u v : FreeMonoid (X ⊕ Y)} :
    IsPureYWord (u * v) ↔
      (IsPureYWord u ∧ IsPureYWord v) ∨
        (IsPureYWord u ∧ IsOneWord v) ∨
        (IsOneWord u ∧ IsPureYWord v) := by
  constructor
  · rintro ⟨ys, hys, huv⟩
    have hlist := congrArg FreeMonoid.toList huv
    rw [FreeMonoid.toList_mul, FreeMonoid.toList_ofList] at hlist
    obtain ⟨ys₁, ys₂, rfl, hu, hv⟩ := map_inr_eq_append_iff hlist.symm
    by_cases h1 : ys₁ = []
    · right; right
      subst h1
      simp only [List.nil_append, List.map_nil] at hys hu hv
      exact ⟨FreeMonoid.ext hu, ⟨ys₂, hys, FreeMonoid.ext hv⟩⟩
    · by_cases h2 : ys₂ = []
      · right; left
        subst h2
        simp only [List.append_nil, List.map_nil] at hys hu hv
        exact ⟨⟨ys₁, h1, FreeMonoid.ext hu⟩, FreeMonoid.ext hv⟩
      · left
        exact ⟨⟨ys₁, h1, FreeMonoid.ext hu⟩, ⟨ys₂, h2, FreeMonoid.ext hv⟩⟩
  · rintro (⟨⟨ys₁, h1, rfl⟩, ⟨ys₂, h2, rfl⟩⟩ |
        ⟨⟨ys₁, h1, rfl⟩, hv⟩ | ⟨hu, ⟨ys₂, h2, rfl⟩⟩)
    · exact ⟨ys₁ ++ ys₂, List.append_ne_nil_of_left_ne_nil h1 ys₂,
        by simp [← FreeMonoid.ofList_append]⟩
    · rw [isOneWord_iff_toList] at hv
      rw [FreeMonoid.ext hv]
      exact ⟨ys₁, h1, by simp⟩
    · rw [isOneWord_iff_toList] at hu
      rw [FreeMonoid.ext hu]
      exact ⟨ys₂, h2, by simp⟩

theorem isXYWord_mul_iff {u v : FreeMonoid (X ⊕ Y)} :
    IsXYWord (u * v) ↔
      (IsPureXWord u ∧ IsPureYWord v) ∨
        (IsXYWord u ∧ IsPureYWord v) ∨
        (IsPureXWord u ∧ IsXYWord v) ∨
        (IsXYWord u ∧ IsOneWord v) ∨
        (IsOneWord u ∧ IsXYWord v) := by
  constructor
  · rintro ⟨xs, ys, hxs, hys, huv⟩
    have hlist := congrArg FreeMonoid.toList huv
    rw [FreeMonoid.toList_mul, FreeMonoid.toList_mul,
      FreeMonoid.toList_ofList, FreeMonoid.toList_ofList] at hlist
    rcases List.append_eq_append_iff.mp hlist with ⟨c, huc, hcv⟩ | ⟨c, hxc, hcy⟩
    · rw [FreeMonoid.toList_ofList] at huc hcv
      obtain ⟨xs₁, xs₂, hxs_eq, hu, hc⟩ := map_inl_eq_append_iff huc
      subst hxs_eq
      by_cases h1 : xs₁ = []
      · right; right; right; right
        subst h1
        simp only [List.nil_append, List.map_nil] at hxs hu hc
        rw [hc] at hcv
        exact ⟨FreeMonoid.ext hu, ⟨xs₂, ys, hxs, hys, FreeMonoid.ext (by simp [hcv])⟩⟩
      · by_cases h2 : xs₂ = []
        · left
          subst h2
          simp only [List.map_nil] at hu hc
          rw [hc, List.nil_append] at hcv
          exact ⟨⟨xs₁, h1, FreeMonoid.ext hu⟩, ⟨ys, hys, FreeMonoid.ext hcv⟩⟩
        · right; right; left
          exact ⟨⟨xs₁, h1, FreeMonoid.ext hu⟩,
            ⟨xs₂, ys, h2, hys, FreeMonoid.ext (by simp [hcv, hc])⟩⟩
    · rw [FreeMonoid.toList_ofList] at hxc hcy
      obtain ⟨ys₁, ys₂, hys_eq, hc, hv⟩ := map_inr_eq_append_iff hcy
      subst hys_eq
      by_cases h1 : ys₁ = []
      · left
        subst h1
        simp only [List.nil_append] at hys hxc hv
        rw [hc, List.map_nil, List.append_nil] at hxc
        exact ⟨⟨xs, hxs, FreeMonoid.ext hxc⟩, ⟨ys₂, hys, FreeMonoid.ext hv⟩⟩
      · by_cases h2 : ys₂ = []
        · right; right; right; left
          subst h2
          simp only [List.map_nil] at hc hv
          exact ⟨⟨xs, ys₁, hxs, h1, FreeMonoid.ext (by simp [hxc, hc])⟩, FreeMonoid.ext hv⟩
        · right; left
          exact ⟨⟨xs, ys₁, hxs, h1, FreeMonoid.ext (by simp [hxc, hc])⟩,
            ⟨ys₂, h2, FreeMonoid.ext hv⟩⟩
  · rintro (⟨⟨xs, hxs, rfl⟩, ⟨ys, hys, rfl⟩⟩ |
        ⟨⟨xs, ys₁, hxs, h1, rfl⟩, ⟨ys₂, h2, rfl⟩⟩ |
        ⟨⟨xs₁, h1, rfl⟩, ⟨xs₂, ys, h2, hys, rfl⟩⟩ |
        ⟨⟨xs, ys, hxs, hys, rfl⟩, hv⟩ |
        ⟨hu, ⟨xs, ys, hxs, hys, rfl⟩⟩)
    · exact ⟨xs, ys, hxs, hys, rfl⟩
    · exact ⟨xs, ys₁ ++ ys₂, hxs, List.append_ne_nil_of_left_ne_nil h1 ys₂,
        by simp [← FreeMonoid.ofList_append]⟩
    · exact ⟨xs₁ ++ xs₂, ys, List.append_ne_nil_of_left_ne_nil h1 xs₂, hys,
        by simp [← FreeMonoid.ofList_append]⟩
    · rw [isOneWord_iff_toList] at hv
      have hv1 : v = 1 := FreeMonoid.ext hv
      rw [hv1, mul_one]
      exact ⟨xs, ys, hxs, hys, rfl⟩
    · rw [isOneWord_iff_toList] at hu
      have hu1 : u = 1 := FreeMonoid.ext hu
      rw [hu1, one_mul]
      exact ⟨xs, ys, hxs, hys, rfl⟩

theorem not_isOneWord_and_isPureXWord {w : FreeMonoid (X ⊕ Y)} :
    ¬ (IsOneWord w ∧ IsPureXWord w) := by
  rintro ⟨h1, ⟨xs, hxs, h2⟩⟩
  rw [isOneWord_iff_toList] at h1
  have h := congrArg FreeMonoid.toList h2
  rw [h1] at h
  simp only [List.nil_eq, List.map_eq_nil_iff] at h
  exact hxs h

theorem not_isOneWord_and_isPureYWord {w : FreeMonoid (X ⊕ Y)} :
    ¬ (IsOneWord w ∧ IsPureYWord w) := by
  rintro ⟨h1, ⟨ys, hys, h2⟩⟩
  rw [isOneWord_iff_toList] at h1
  have h := congrArg FreeMonoid.toList h2
  rw [h1] at h
  simp only [List.nil_eq, List.map_eq_nil_iff] at h
  exact hys h

theorem not_isPureXWord_and_isPureYWord {w : FreeMonoid (X ⊕ Y)} :
    ¬ (IsPureXWord w ∧ IsPureYWord w) := by
  rintro ⟨⟨xs, hxs, h1⟩, ⟨ys, _, h2⟩⟩
  have h := congrArg FreeMonoid.toList (h1.symm.trans h2)
  dsimp only at h
  cases xs with
  | nil => exact hxs rfl
  | cons x xs =>
    have hmem : (Sum.inl x : X ⊕ Y) ∈ ys.map Sum.inr := by
      rw [← h]
      simp
    simp at hmem

theorem not_isOneWord_and_isXYWord {w : FreeMonoid (X ⊕ Y)} :
    ¬ (IsOneWord w ∧ IsXYWord w) := by
  rintro ⟨h1, ⟨xs, ys, hxs, _, h2⟩⟩
  rw [isOneWord_iff_toList] at h1
  have h := congrArg FreeMonoid.toList h2
  rw [h1] at h
  simp only [FreeMonoid.toList_mul, List.nil_eq,
    List.append_eq_nil_iff, List.map_eq_nil_iff] at h
  exact hxs h.1

theorem not_isPureXWord_and_isXYWord {w : FreeMonoid (X ⊕ Y)} :
    ¬ (IsPureXWord w ∧ IsXYWord w) := by
  rintro ⟨⟨xs₁, _, h1⟩, ⟨xs₂, ys, _, hys, h2⟩⟩
  have h := congrArg FreeMonoid.toList (h1.symm.trans h2)
  simp only [FreeMonoid.toList_mul] at h
  cases ys with
  | nil => exact hys rfl
  | cons y ys =>
    have hmem : (Sum.inr y : X ⊕ Y) ∈ xs₁.map Sum.inl := by
      rw [h]
      simp
    simp at hmem

theorem not_isPureYWord_and_isXYWord {w : FreeMonoid (X ⊕ Y)} :
    ¬ (IsPureYWord w ∧ IsXYWord w) := by
  rintro ⟨⟨ys₁, _, h1⟩, ⟨xs, ys₂, hxs, _, h2⟩⟩
  have h := congrArg FreeMonoid.toList (h1.symm.trans h2)
  simp only [FreeMonoid.toList_mul] at h
  cases xs with
  | nil => exact hxs rfl
  | cons x xs =>
    have hmem : (Sum.inl x : X ⊕ Y) ∈ ys₁.map Sum.inr := by
      rw [h]
      simp
    simp at hmem

end WordClasses

section PartsAndCoeff

variable {K X Y : Type*} [CommSemiring K]

private theorem coeff_eq_repr {R A : Type*} [CommSemiring R] (w : FreeMonoid A)
    (f : FreeAlgebra R A) : coeff w f = (basisFreeMonoid R A).repr f w := by
  rw [coeff_def]
  rfl

/-- Linear operator retaining only the monomials satisfying `P`. -/
noncomputable def filterWords (P : FreeMonoid X → Prop) :
    FreeAlgebra K X →ₗ[K] FreeAlgebra K X where
  toFun f := by
    classical
    exact (basisFreeMonoid K X).repr.symm (((basisFreeMonoid K X).repr f).filter P)
  map_add' f g := by
    classical
    simp only [map_add, Finsupp.filter_add]
  map_smul' r f := by
    classical
    simp only [map_smul, RingHom.id_apply]
    rw [← (basisFreeMonoid K X).repr.symm.map_smul]
    congr 1
    apply Finsupp.ext
    intro w
    simp [Finsupp.filter_apply]

theorem coeff_filterWords (P : FreeMonoid X → Prop) [DecidablePred P]
    (w : FreeMonoid X) (f : FreeAlgebra K X) :
    coeff w (filterWords P f) = if P w then coeff w f else 0 := by
  classical
  rw [coeff_eq_repr, filterWords]
  simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply]
  rw [Finsupp.filter_apply]
  split_ifs <;> simp [coeff_eq_repr]

/-- Constant part `f_1` of a polynomial in `F⟨X, Y⟩`. -/
noncomputable def partConst : FreeAlgebra K (X ⊕ Y) →ₗ[K] FreeAlgebra K (X ⊕ Y) :=
  filterWords IsOneWord

/-- Pure-`X` nonconstant part `f_X` of a polynomial in `F⟨X, Y⟩`. -/
noncomputable def partX : FreeAlgebra K (X ⊕ Y) →ₗ[K] FreeAlgebra K (X ⊕ Y) :=
  filterWords IsPureXWord

/-- Pure-`Y` nonconstant part `f_Y` of a polynomial in `F⟨X, Y⟩`. -/
noncomputable def partY : FreeAlgebra K (X ⊕ Y) →ₗ[K] FreeAlgebra K (X ⊕ Y) :=
  filterWords IsPureYWord

/-- Separated `X, Y`-mixed part `f_{XY}` of a polynomial in `F⟨X, Y⟩`. -/
noncomputable def partXY : FreeAlgebra K (X ⊕ Y) →ₗ[K] FreeAlgebra K (X ⊕ Y) :=
  filterWords IsXYWord

theorem coeff_partConst (w : FreeMonoid (X ⊕ Y))
    [DecidablePred (IsOneWord (X := X) (Y := Y))] (f : FreeAlgebra K (X ⊕ Y)) :
    coeff w (partConst f) = if IsOneWord w then coeff w f else 0 :=
  coeff_filterWords IsOneWord w f

theorem coeff_partX (w : FreeMonoid (X ⊕ Y))
    [DecidablePred (IsPureXWord (X := X) (Y := Y))] (f : FreeAlgebra K (X ⊕ Y)) :
    coeff w (partX f) = if IsPureXWord w then coeff w f else 0 :=
  coeff_filterWords IsPureXWord w f

theorem coeff_partY (w : FreeMonoid (X ⊕ Y))
    [DecidablePred (IsPureYWord (X := X) (Y := Y))] (f : FreeAlgebra K (X ⊕ Y)) :
    coeff w (partY f) = if IsPureYWord w then coeff w f else 0 :=
  coeff_filterWords IsPureYWord w f

theorem coeff_partXY (w : FreeMonoid (X ⊕ Y))
    [DecidablePred (IsXYWord (X := X) (Y := Y))] (f : FreeAlgebra K (X ⊕ Y)) :
    coeff w (partXY f) = if IsXYWord w then coeff w f else 0 :=
  coeff_filterWords IsXYWord w f

theorem partConst_eq_algebraMap (f : FreeAlgebra K (X ⊕ Y)) :
    partConst f = algebraMap K _ (coeff 1 f) := by
  classical
  apply ext_coeff
  intro w
  rw [coeff_partConst, coeff_algebraMap]
  by_cases hw : w = 1
  · subst hw; simp [IsOneWord]
  · simp [IsOneWord, hw, Finsupp.single_eq_of_ne' (Ne.symm hw)]

theorem partConst_algebraMap (r : K) :
    partConst (algebraMap K (FreeAlgebra K (X ⊕ Y)) r) = algebraMap K _ r := by
  rw [partConst_eq_algebraMap, coeff_algebraMap, Finsupp.single_eq_same]

private theorem filterWords_algebraMap_of_not {P : FreeMonoid (X ⊕ Y) → Prop} (hP : ¬ P 1) (r : K) :
    filterWords P (algebraMap K (FreeAlgebra K (X ⊕ Y)) r) = 0 := by
  classical
  apply ext_coeff
  intro w
  rw [coeff_filterWords, map_zero, coeff_algebraMap]
  split_ifs with h
  · exact Finsupp.single_eq_of_ne' (Ne.symm fun h0 => hP (h0 ▸ h))
  · rfl

theorem partX_algebraMap (r : K) :
    partX (algebraMap K (FreeAlgebra K (X ⊕ Y)) r) = 0 :=
  filterWords_algebraMap_of_not (fun h => not_isOneWord_and_isPureXWord ⟨rfl, h⟩) r

theorem partY_algebraMap (r : K) :
    partY (algebraMap K (FreeAlgebra K (X ⊕ Y)) r) = 0 :=
  filterWords_algebraMap_of_not (fun h => not_isOneWord_and_isPureYWord ⟨rfl, h⟩) r

theorem partXY_algebraMap (r : K) :
    partXY (algebraMap K (FreeAlgebra K (X ⊕ Y)) r) = 0 :=
  filterWords_algebraMap_of_not (fun h => not_isOneWord_and_isXYWord ⟨rfl, h⟩) r

theorem partConst_ι_inl (x : X) : partConst (ι K (Sum.inl x : X ⊕ Y)) = 0 := by
  classical
  apply ext_coeff
  intro w
  rw [coeff_partConst, map_zero, coeff_ι]
  split_ifs with h
  · rw [h]
    exact Finsupp.single_eq_of_ne'
      (by intro h0; have := congrArg FreeMonoid.toList h0; simp at this)
  · rfl

theorem partConst_ι_inr (y : Y) : partConst (ι K (Sum.inr y : X ⊕ Y)) = 0 := by
  classical
  apply ext_coeff
  intro w
  rw [coeff_partConst, map_zero, coeff_ι]
  split_ifs with h
  · rw [h]
    exact Finsupp.single_eq_of_ne'
      (by intro h0; have := congrArg FreeMonoid.toList h0; simp at this)
  · rfl

theorem partX_ι_inl (x : X) : partX (ι K (Sum.inl x : X ⊕ Y)) = ι K (Sum.inl x) := by
  classical
  apply ext_coeff
  intro w
  rw [coeff_partX, coeff_ι]
  split_ifs with h
  · rfl
  · symm
    refine Finsupp.single_eq_of_ne' fun h0 => h ?_
    rw [← h0]
    exact ⟨[x], List.cons_ne_nil _ _, rfl⟩

theorem partX_ι_inr (y : Y) : partX (ι K (Sum.inr y : X ⊕ Y)) = 0 := by
  classical
  apply ext_coeff
  intro w
  rw [coeff_partX, map_zero, coeff_ι]
  split_ifs with h
  · refine Finsupp.single_eq_of_ne' fun h0 => ?_
    rw [← h0] at h
    rcases h with ⟨xs, hxs, hlist⟩
    have := congrArg FreeMonoid.toList hlist
    cases xs with
    | nil => exact hxs rfl
    | cons x xs => simp at this
  · rfl

theorem partY_ι_inl (x : X) : partY (ι K (Sum.inl x : X ⊕ Y)) = 0 := by
  classical
  apply ext_coeff
  intro w
  rw [coeff_partY, map_zero, coeff_ι]
  split_ifs with h
  · refine Finsupp.single_eq_of_ne' fun h0 => ?_
    rw [← h0] at h
    rcases h with ⟨ys, hys, hlist⟩
    have := congrArg FreeMonoid.toList hlist
    cases ys with
    | nil => exact hys rfl
    | cons y ys => simp at this
  · rfl

theorem partY_ι_inr (y : Y) : partY (ι K (Sum.inr y : X ⊕ Y)) = ι K (Sum.inr y) := by
  classical
  apply ext_coeff
  intro w
  rw [coeff_partY, coeff_ι]
  split_ifs with h
  · rfl
  · symm
    refine Finsupp.single_eq_of_ne' fun h0 => h ?_
    rw [← h0]
    exact ⟨[y], List.cons_ne_nil _ _, rfl⟩

theorem partXY_ι_inl (x : X) : partXY (ι K (Sum.inl x : X ⊕ Y)) = 0 := by
  classical
  apply ext_coeff
  intro w
  rw [coeff_partXY, map_zero, coeff_ι]
  split_ifs with h
  · refine Finsupp.single_eq_of_ne' fun h0 => ?_
    rw [← h0] at h
    rcases h with ⟨xs, ys, hxs, hys, hlist⟩
    have := congrArg FreeMonoid.toList hlist
    cases xs with
    | nil => exact hxs rfl
    | cons _ _ =>
      cases ys with
      | nil => exact hys rfl
      | cons _ _ => simp at this
  · rfl

theorem partXY_ι_inr (y : Y) : partXY (ι K (Sum.inr y : X ⊕ Y)) = 0 := by
  classical
  apply ext_coeff
  intro w
  rw [coeff_partXY, map_zero, coeff_ι]
  split_ifs with h
  · refine Finsupp.single_eq_of_ne' fun h0 => ?_
    rw [← h0] at h
    rcases h with ⟨xs, ys, hxs, hys, hlist⟩
    have := congrArg FreeMonoid.toList hlist
    cases xs with
    | nil => exact hxs rfl
    | cons _ _ => simp at this
  · rfl

private theorem coeff_mul_split_sum (w : FreeMonoid (X ⊕ Y)) (a b : FreeAlgebra K (X ⊕ Y))
    (P Q : FreeMonoid (X ⊕ Y) → Prop) [DecidablePred P] [DecidablePred Q] :
    coeff w (filterWords P a * filterWords Q b) =
      ∑ i ∈ Finset.range (w.toList.length + 1),
        (if P (FreeMonoid.ofList (w.toList.take i)) ∧ Q (FreeMonoid.ofList (w.toList.drop i)) then
          coeff (FreeMonoid.ofList (w.toList.take i)) a *
            coeff (FreeMonoid.ofList (w.toList.drop i)) b
        else 0) := by
  rw [coeff_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_filterWords, coeff_filterWords]
  split_ifs with h1 h2 h3 <;> simp_all

theorem partConst_mul (a b : FreeAlgebra K (X ⊕ Y)) :
    partConst (a * b) = partConst a * partConst b := by
  classical
  apply ext_coeff
  intro w
  rw [coeff_partConst]
  change _ = coeff w (filterWords IsOneWord a * filterWords IsOneWord b)
  rw [coeff_mul_split_sum]
  split_ifs with hw
  · rw [coeff_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have huv : FreeMonoid.ofList (w.toList.take i) * FreeMonoid.ofList (w.toList.drop i) = w :=
      congrArg FreeMonoid.ofList (List.take_append_drop i w.toList)
    have hw' : IsOneWord (FreeMonoid.ofList (w.toList.take i) *
        FreeMonoid.ofList (w.toList.drop i)) := by rwa [huv]
    have hsplit : IsOneWord (FreeMonoid.ofList (w.toList.take i)) ∧
        IsOneWord (FreeMonoid.ofList (w.toList.drop i)) :=
      isOneWord_mul_iff.mp hw'
    simp [hsplit]
  · symm
    refine Finset.sum_eq_zero fun i _ => ?_
    split_ifs with hsplit
    · exfalso
      have huv : FreeMonoid.ofList (w.toList.take i) * FreeMonoid.ofList (w.toList.drop i) = w :=
        congrArg FreeMonoid.ofList (List.take_append_drop i w.toList)
      exact hw (huv ▸ isOneWord_mul_iff.mpr hsplit)
    · rfl

private theorem filterWords_mul_three (P Q : FreeMonoid (X ⊕ Y) → Prop)
    (hdisj : ∀ w, ¬ (Q w ∧ P w))
    (hmul : ∀ u v, P (u * v) ↔ (P u ∧ P v) ∨ (P u ∧ Q v) ∨ (Q u ∧ P v))
    (a b : FreeAlgebra K (X ⊕ Y)) :
    filterWords P (a * b) =
      filterWords P a * filterWords P b +
        filterWords P a * filterWords Q b +
        filterWords Q a * filterWords P b := by
  classical
  apply ext_coeff
  intro w
  rw [coeff_filterWords, map_add, map_add, coeff_mul_split_sum, coeff_mul_split_sum,
    coeff_mul_split_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  split_ifs with hw
  · rw [coeff_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    set u := FreeMonoid.ofList (w.toList.take i)
    set v := FreeMonoid.ofList (w.toList.drop i)
    have huv : u * v = w := congrArg FreeMonoid.ofList (List.take_append_drop i w.toList)
    rcases (hmul u v).mp (huv ▸ hw) with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
    · have hvq : ¬ Q v := fun h => hdisj v ⟨h, hv⟩
      have huq : ¬ Q u := fun h => hdisj u ⟨h, hu⟩
      simp [hu, hv, huq, hvq]
    · have hvp : ¬ P v := fun h => hdisj v ⟨hv, h⟩
      have huq : ¬ Q u := fun h => hdisj u ⟨h, hu⟩
      simp [hu, hv, huq, hvp]
    · have hup : ¬ P u := fun h => hdisj u ⟨hu, h⟩
      have hvq : ¬ Q v := fun h => hdisj v ⟨h, hv⟩
      simp [hu, hv, hup, hvq]
  · symm
    refine Finset.sum_eq_zero fun i _ => ?_
    set u := FreeMonoid.ofList (w.toList.take i)
    set v := FreeMonoid.ofList (w.toList.drop i)
    have huv : u * v = w := congrArg FreeMonoid.ofList (List.take_append_drop i w.toList)
    have h1 : ¬ (P u ∧ P v) := fun h => hw (huv ▸ (hmul u v).mpr (Or.inl h))
    have h2 : ¬ (P u ∧ Q v) := fun h => hw (huv ▸ (hmul u v).mpr (Or.inr (Or.inl h)))
    have h3 : ¬ (Q u ∧ P v) := fun h => hw (huv ▸ (hmul u v).mpr (Or.inr (Or.inr h)))
    simp [h1, h2, h3]

theorem partX_mul (a b : FreeAlgebra K (X ⊕ Y)) :
    partX (a * b) = partX a * partX b + partX a * partConst b + partConst a * partX b :=
  filterWords_mul_three IsPureXWord IsOneWord
    (fun _ => not_isOneWord_and_isPureXWord) (fun _ _ => isPureXWord_mul_iff) a b

theorem partY_mul (a b : FreeAlgebra K (X ⊕ Y)) :
    partY (a * b) = partY a * partY b + partY a * partConst b + partConst a * partY b :=
  filterWords_mul_three IsPureYWord IsOneWord
    (fun _ => not_isOneWord_and_isPureYWord) (fun _ _ => isPureYWord_mul_iff) a b

theorem partXY_mul (a b : FreeAlgebra K (X ⊕ Y)) :
    partXY (a * b) =
      partX a * partY b + partXY a * partY b + partX a * partXY b +
        partXY a * partConst b + partConst a * partXY b := by
  classical
  apply ext_coeff
  intro w
  rw [coeff_partXY, map_add, map_add, map_add, map_add]
  change _ =
    coeff w (filterWords IsPureXWord a * filterWords IsPureYWord b) +
      coeff w (filterWords IsXYWord a * filterWords IsPureYWord b) +
      coeff w (filterWords IsPureXWord a * filterWords IsXYWord b) +
      coeff w (filterWords IsXYWord a * filterWords IsOneWord b) +
      coeff w (filterWords IsOneWord a * filterWords IsXYWord b)
  rw [coeff_mul_split_sum, coeff_mul_split_sum, coeff_mul_split_sum,
    coeff_mul_split_sum, coeff_mul_split_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  split_ifs with hw
  · rw [coeff_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    set u := FreeMonoid.ofList (w.toList.take i)
    set v := FreeMonoid.ofList (w.toList.drop i)
    have huv : u * v = w := congrArg FreeMonoid.ofList (List.take_append_drop i w.toList)
    rcases isXYWord_mul_iff.mp (huv ▸ hw) with
      ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
    · have hu_xy : ¬ IsXYWord u := fun h => not_isPureXWord_and_isXYWord ⟨hu, h⟩
      have hu_1 : ¬ IsOneWord u := fun h => not_isOneWord_and_isPureXWord ⟨h, hu⟩
      have hv_xy : ¬ IsXYWord v := fun h => not_isPureYWord_and_isXYWord ⟨hv, h⟩
      have hv_1 : ¬ IsOneWord v := fun h => not_isOneWord_and_isPureYWord ⟨h, hv⟩
      simp [hu, hv, hu_xy, hu_1, hv_xy, hv_1]
    · have hu_x : ¬ IsPureXWord u := fun h => not_isPureXWord_and_isXYWord ⟨h, hu⟩
      have hu_1 : ¬ IsOneWord u := fun h => not_isOneWord_and_isXYWord ⟨h, hu⟩
      have hv_xy : ¬ IsXYWord v := fun h => not_isPureYWord_and_isXYWord ⟨hv, h⟩
      have hv_1 : ¬ IsOneWord v := fun h => not_isOneWord_and_isPureYWord ⟨h, hv⟩
      simp [hu, hv, hu_x, hu_1, hv_xy, hv_1]
    · have hu_xy : ¬ IsXYWord u := fun h => not_isPureXWord_and_isXYWord ⟨hu, h⟩
      have hu_1 : ¬ IsOneWord u := fun h => not_isOneWord_and_isPureXWord ⟨h, hu⟩
      have hv_y : ¬ IsPureYWord v := fun h => not_isPureYWord_and_isXYWord ⟨h, hv⟩
      have hv_1 : ¬ IsOneWord v := fun h => not_isOneWord_and_isXYWord ⟨h, hv⟩
      simp [hu, hv, hu_xy, hu_1, hv_y, hv_1]
    · have hu_x : ¬ IsPureXWord u := fun h => not_isPureXWord_and_isXYWord ⟨h, hu⟩
      have hu_1 : ¬ IsOneWord u := fun h => not_isOneWord_and_isXYWord ⟨h, hu⟩
      have hv_y : ¬ IsPureYWord v := fun h => not_isOneWord_and_isPureYWord ⟨hv, h⟩
      have hv_xy : ¬ IsXYWord v := fun h => not_isOneWord_and_isXYWord ⟨hv, h⟩
      simp [hu, hv, hu_x, hu_1, hv_y, hv_xy]
    · have hu_x : ¬ IsPureXWord u := fun h => not_isOneWord_and_isPureXWord ⟨hu, h⟩
      have hu_xy : ¬ IsXYWord u := fun h => not_isOneWord_and_isXYWord ⟨hu, h⟩
      have hv_y : ¬ IsPureYWord v := fun h => not_isPureYWord_and_isXYWord ⟨h, hv⟩
      have hv_1 : ¬ IsOneWord v := fun h => not_isOneWord_and_isXYWord ⟨h, hv⟩
      simp [hu, hv, hu_x, hu_xy, hv_y, hv_1]
  · symm
    refine Finset.sum_eq_zero fun i _ => ?_
    set u := FreeMonoid.ofList (w.toList.take i)
    set v := FreeMonoid.ofList (w.toList.drop i)
    have huv : u * v = w := congrArg FreeMonoid.ofList (List.take_append_drop i w.toList)
    have h1 : ¬ (IsPureXWord u ∧ IsPureYWord v) :=
      fun h => hw (huv ▸ isXYWord_mul_iff.mpr (Or.inl h))
    have h2 : ¬ (IsXYWord u ∧ IsPureYWord v) :=
      fun h => hw (huv ▸ isXYWord_mul_iff.mpr (Or.inr (Or.inl h)))
    have h3 : ¬ (IsPureXWord u ∧ IsXYWord v) :=
      fun h => hw (huv ▸ isXYWord_mul_iff.mpr (Or.inr (Or.inr (Or.inl h))))
    have h4 : ¬ (IsXYWord u ∧ IsOneWord v) :=
      fun h => hw (huv ▸ isXYWord_mul_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    have h5 : ¬ (IsOneWord u ∧ IsXYWord v) :=
      fun h => hw (huv ▸ isXYWord_mul_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
    simp [h1, h2, h3, h4, h5]

private theorem map_inl_mul_map_inr_injective (m : FreeMonoid Y) :
    Function.Injective (fun u : FreeMonoid X => u.map Sum.inl * m.map Sum.inr) := by
  intro u₁ u₂ h
  have hlist := congrArg FreeMonoid.toList h
  simp only [FreeMonoid.toList_mul, FreeMonoid.toList_map] at hlist
  have hlen : u₁.toList.length = u₂.toList.length := by
    have := congrArg List.length hlist
    simp only [List.length_append, List.length_map] at this
    omega
  have h1 := List.append_inj_left hlist (by simp [hlen])
  exact FreeMonoid.ext (list_map_inl_inj h1)

/-- Coefficient of the `Y`-monomial `m` in `f ∈ F⟨X, Y⟩`, returning an element of `F⟨X⟩`. -/
noncomputable def coeffY (m : FreeMonoid Y) :
    FreeAlgebra K (X ⊕ Y) →ₗ[K] FreeAlgebra K X where
  toFun f := by
    classical
    exact ((basisFreeMonoid K (X ⊕ Y)).repr f).sum fun w c =>
      if h : ∃ u : FreeMonoid X, w = u.map Sum.inl * m.map Sum.inr then
        c • FreeMonoid.lift (ι K) h.choose
      else 0
  map_add' f g := by
    classical
    simp only [map_add]
    rw [Finsupp.sum_add_index]
    · intro w _
      split_ifs <;> simp
    · intro w _ c₁ c₂
      split_ifs
      · simp [add_smul]
      · simp
  map_smul' r f := by
    classical
    simp only [map_smul, RingHom.id_apply]
    rw [Finsupp.sum_smul_index, Finsupp.smul_sum]
    · refine Finset.sum_congr rfl fun w _ => ?_
      dsimp only
      split_ifs
      · simp [smul_smul]
      · simp
    · intro w
      split_ifs <;> simp

@[simp] theorem coeff_coeffY (m : FreeMonoid Y) (u : FreeMonoid X)
    (f : FreeAlgebra K (X ⊕ Y)) :
    coeff u (coeffY m f) = coeff (u.map Sum.inl * m.map Sum.inr) f := by
  classical
  change coeff u (((basisFreeMonoid K (X ⊕ Y)).repr f).sum fun w c =>
    if h : ∃ u' : FreeMonoid X, w = u'.map Sum.inl * m.map Sum.inr then
      c • FreeMonoid.lift (ι K) h.choose
    else 0) = _
  rw [map_finsuppSum]
  have hsingle : ∀ w c, coeff u
      (if h : ∃ u' : FreeMonoid X, w = u'.map Sum.inl * m.map Sum.inr then
        c • FreeMonoid.lift (ι K) h.choose
      else (0 : FreeAlgebra K X)) =
      if w = u.map Sum.inl * m.map Sum.inr then c else 0 := by
    intro w c
    by_cases hw : w = u.map Sum.inl * m.map Sum.inr
    · split_ifs with h
      · have heq := map_inl_mul_map_inr_injective m (h.choose_spec.symm.trans hw)
        rw [heq, map_smul, coeff_lift_ι, Finsupp.single_eq_same, smul_eq_mul, mul_one]
      · exact absurd ⟨u, hw⟩ h
    · split_ifs with h
      · have hne : h.choose ≠ u := fun h' => hw (h' ▸ h.choose_spec)
        rw [map_smul, coeff_lift_ι, Finsupp.single_eq_of_ne' hne, smul_eq_mul, mul_zero]
      · simp
  simp_rw [hsingle]
  rw [Finsupp.sum_ite_eq', coeff_eq_repr]
  split_ifs with hmem
  · rfl
  · exact (Finsupp.notMem_support_iff.mp hmem).symm

/-- `projX` maps `F⟨X, Y⟩` to `F⟨X⟩` by keeping `X` variables and sending `Y` variables to `0`. -/
noncomputable def projX : FreeAlgebra K (X ⊕ Y) →ₐ[K] FreeAlgebra K X :=
  FreeAlgebra.lift K (Sum.elim (ι K) 0)

theorem projX_partX (f : FreeAlgebra K (X ⊕ Y)) :
    projX (partX f) = coeffY (1 : FreeMonoid Y) (partX f) := by
  classical
  apply ext_coeff
  intro u
  rw [coeff_coeffY, map_one, mul_one]
  have hbasis : ∀ a : FreeAlgebra K (X ⊕ Y),
      (∀ w, IsPureXWord w ∨ coeff w a = 0) →
      coeff u (projX a) = coeff (u.map Sum.inl) a := by
    intro a ha
    have ha_rep : a = ((basisFreeMonoid K (X ⊕ Y)).repr a).sum fun w c =>
        c • FreeMonoid.lift (ι K) w := by
      have hsum := (basisFreeMonoid K (X ⊕ Y)).linearCombination_repr a
      simpa only [Finsupp.linearCombination_apply, basisFreeMonoid_apply] using hsum.symm
    conv_lhs => rw [ha_rep]
    rw [map_finsuppSum, map_finsuppSum]
    have hterm : ∀ w ∈ ((basisFreeMonoid K (X ⊕ Y)).repr a).support,
        coeff u (projX (((basisFreeMonoid K (X ⊕ Y)).repr a w) •
          FreeMonoid.lift (ι K) w)) =
          if w = u.map Sum.inl then coeff w a else 0 := by
      intro w hw
      have hcw : coeff w a ≠ 0 := by
        rw [coeff_eq_repr]
        exact Finsupp.mem_support_iff.mp hw
      have hpx : IsPureXWord w := (ha w).resolve_right hcw
      rcases hpx with ⟨xs, _, rfl⟩
      have hproj :
          projX (Y := Y) (FreeMonoid.lift (ι K)
            (FreeMonoid.ofList (xs.map (Sum.inl : X → X ⊕ Y)))) =
          FreeMonoid.lift (ι K) (FreeMonoid.ofList xs) := by
        rw [algHom_lift_ι (projX (K := K) (X := X) (Y := Y)) (Sum.elim (ι K) 0)
          (fun x => by simp [projX])]
        suffices ∀ l : List X,
            FreeMonoid.lift (Sum.elim (ι K) (0 : Y → FreeAlgebra K X))
              (FreeMonoid.ofList (l.map Sum.inl)) =
              FreeMonoid.lift (ι K) (FreeMonoid.ofList l) from this xs
        intro l
        induction l with
        | nil => simp
        | cons x l ih =>
          change FreeMonoid.lift (Sum.elim (ι K) (0 : Y → FreeAlgebra K X))
            (FreeMonoid.of (Sum.inl x) * FreeMonoid.ofList (l.map Sum.inl)) =
            FreeMonoid.lift (ι K) (FreeMonoid.of x * FreeMonoid.ofList l)
          simp only [map_mul, FreeMonoid.lift_eval_of, Sum.elim_inl, ih]
      rw [map_smul, map_smul, hproj, coeff_lift_ι]
      split_ifs with hwu
      · have hxs_eq : FreeMonoid.ofList xs = u :=
          FreeMonoid.ext (list_map_inl_inj (by simpa using congrArg FreeMonoid.toList hwu))
        rw [hxs_eq, Finsupp.single_eq_same, smul_eq_mul, mul_one, coeff_eq_repr]
      · have hne : FreeMonoid.ofList xs ≠ u := fun h' => hwu (by rw [← h']; rfl)
        rw [Finsupp.single_eq_of_ne' hne, smul_eq_mul, mul_zero]
    rw [Finsupp.sum, Finset.sum_congr rfl hterm, Finset.sum_ite_eq', coeff_eq_repr]
    split_ifs with hmem
    · rfl
    · exact (Finsupp.notMem_support_iff.mp hmem).symm
  refine hbasis (partX f) fun w => ?_
  rw [coeff_partX]
  by_cases hw : IsPureXWord w
  · exact Or.inl hw
  · exact Or.inr (ite_eq_right_iff.mpr fun h => absurd h hw)

theorem coeffY_partConst (m : FreeMonoid Y) [Decidable (m = 1)] (f : FreeAlgebra K (X ⊕ Y)) :
    coeffY m (partConst f) = if m = 1 then coeff 1 f • (1 : FreeAlgebra K X) else 0 := by
  classical
  apply ext_coeff
  intro u
  rw [coeff_coeffY, coeff_partConst]
  by_cases hm : m = 1
  · simp only [hm, ↓reduceIte]
    subst hm
    simp only [map_one, mul_one, map_smul, smul_eq_mul]
    split_ifs with h1
    · have hu : u = 1 := by
        have := congrArg FreeMonoid.toList h1
        simp only [FreeMonoid.toList_map, FreeMonoid.toList_one, List.map_eq_nil_iff] at this
        exact FreeMonoid.ext this
      subst hu
      simp [coeff_one]
    · by_cases hu : u = 1
      · subst hu; exfalso; exact h1 (by simp [IsOneWord])
      · simp [coeff_one, Finsupp.single_eq_of_ne' (Ne.symm hu)]
  · simp only [hm, ↓reduceIte, map_zero]
    split_ifs with h1
    · exfalso
      have hlist := congrArg FreeMonoid.toList h1
      simp only [FreeMonoid.toList_mul, FreeMonoid.toList_map,
        FreeMonoid.toList_one, List.append_eq_nil_iff, List.map_eq_nil_iff] at hlist
      exact hm (FreeMonoid.ext hlist.2)
    · rfl

theorem coeffY_partX (m : FreeMonoid Y) [Decidable (m = 1)] (f : FreeAlgebra K (X ⊕ Y)) :
    coeffY m (partX f) = if m = 1 then projX (partX f) else 0 := by
  classical
  apply ext_coeff
  intro u
  by_cases hm : m = 1
  · simp only [hm, ↓reduceIte]
    subst hm
    rw [projX_partX]
  · simp only [hm, ↓reduceIte, coeff_coeffY, coeff_partX, map_zero]
    split_ifs with hpx
    · exfalso
      rcases hpx with ⟨xs, _, hxs⟩
      have hlist := congrArg FreeMonoid.toList hxs
      simp only [FreeMonoid.toList_mul, FreeMonoid.toList_map] at hlist
      have h0 : ∀ l : List X,
          List.countP ((fun z : X ⊕ Y => z.isRight) ∘ Sum.inl) l = 0 :=
        fun l => List.countP_eq_zero.mpr (by simp)
      have hlen_m :
          List.countP ((fun z : X ⊕ Y => z.isRight) ∘ Sum.inr) m.toList = m.toList.length :=
        List.countP_eq_length.mpr (by simp)
      have hm_nil : m.toList = [] := by
        have hlen := congrArg (List.countP (fun z : X ⊕ Y => z.isRight)) hlist
        simp only [List.countP_append, List.countP_map, h0, hlen_m, zero_add] at hlen
        exact List.length_eq_zero_iff.mp hlen
      exact hm (FreeMonoid.ext hm_nil)
    · rfl

theorem coeffY_partY (m : FreeMonoid Y) [Decidable (m = 1)] (f : FreeAlgebra K (X ⊕ Y)) :
    coeffY m (partY f) = if m = 1 then 0 else coeff (m.map Sum.inr) f • (1 : FreeAlgebra K X) := by
  classical
  apply ext_coeff
  intro u
  rw [coeff_coeffY, coeff_partY]
  by_cases hm : m = 1
  · simp only [hm, ↓reduceIte]
    subst hm
    simp only [map_one, mul_one, map_zero]
    split_ifs with hpy
    · exfalso
      rcases hpy with ⟨ys, hys, hlist⟩
      have h := congrArg FreeMonoid.toList hlist
      simp only [FreeMonoid.toList_map] at h
      cases ys with
      | nil => exact hys rfl
      | cons y ys =>
        have hmem : (Sum.inr y : X ⊕ Y) ∈ u.toList.map Sum.inl := by
          rw [h]; simp
        simp at hmem
    · rfl
  · simp only [hm, ↓reduceIte, map_smul, smul_eq_mul]
    split_ifs with hpy
    · by_cases hu : u = 1
      · subst hu
        simp [coeff_one]
      · exfalso
        rcases hpy with ⟨ys, _, hlist⟩
        have h := congrArg FreeMonoid.toList hlist
        simp only [FreeMonoid.toList_mul, FreeMonoid.toList_map] at h
        have h0 : ∀ l : List Y,
            List.countP ((fun z : X ⊕ Y => z.isLeft) ∘ Sum.inr) l = 0 :=
          fun l => List.countP_eq_zero.mpr (by simp)
        have hlen_u :
            List.countP ((fun z : X ⊕ Y => z.isLeft) ∘ Sum.inl) u.toList = u.toList.length :=
          List.countP_eq_length.mpr (by simp)
        have hlen := congrArg (List.countP (fun z : X ⊕ Y => z.isLeft)) h
        simp only [List.countP_append, List.countP_map, h0, hlen_u, add_zero] at hlen
        exact hu (FreeMonoid.ext (List.length_eq_zero_iff.mp hlen))
    · by_cases hu : u = 1
      · subst hu
        exfalso
        exact hpy (by simpa using isPureYWord_of_map_inr hm)
      · simp [coeff_one, Finsupp.single_eq_of_ne' (Ne.symm hu)]

theorem coeffY_partX_mul_partY (m : FreeMonoid Y) (a b : FreeAlgebra K (X ⊕ Y)) :
    coeffY m (partX a * partY b) = coeff (m.map Sum.inr) (partY b) • projX (partX a) := by
  classical
  apply ext_coeff
  intro u
  rw [coeff_coeffY, map_smul, smul_eq_mul, projX_partX, coeff_coeffY, map_one, mul_one,
    coeff_mul]
  by_cases hm : m = 1
  · subst hm
    have h0 : coeff ((1 : FreeMonoid Y).map Sum.inr) (partY b) = 0 := by
      rw [coeff_partY]
      split_ifs with h
      · exfalso
        rcases h with ⟨ys, hys, hlist⟩
        have h' := congrArg FreeMonoid.toList hlist
        simp only [map_one, FreeMonoid.toList_one, List.nil_eq, List.map_eq_nil_iff] at h'
        exact hys h'
      · rfl
    rw [h0, zero_mul]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [coeff_partY]
    split_ifs with h
    · exfalso
      rcases h with ⟨ys, hys, hlist⟩
      have h' := congrArg FreeMonoid.toList hlist
      simp only [map_one, mul_one, FreeMonoid.toList_map] at h'
      cases ys with
      | nil => exact hys rfl
      | cons y ys =>
        have hmem : (Sum.inr y : X ⊕ Y) ∈ (u.toList.map Sum.inl).drop i := by
          rw [h']
          simp
        exact absurd (List.mem_of_mem_drop hmem) (by simp)
    · ring
  · rw [Finset.sum_eq_single u.toList.length]
    · have htake :
          FreeMonoid.ofList ((u.map Sum.inl * m.map Sum.inr).toList.take u.toList.length) =
            u.map Sum.inl := by
        apply FreeMonoid.ext
        simp [FreeMonoid.toList_mul,
          List.take_left' (by simp : (u.toList.map Sum.inl).length = u.toList.length)]
      have hdrop :
          FreeMonoid.ofList ((u.map Sum.inl * m.map Sum.inr).toList.drop u.toList.length) =
            m.map Sum.inr := by
        apply FreeMonoid.ext
        simp [FreeMonoid.toList_mul,
          List.drop_left' (by simp : (u.toList.map Sum.inl).length = u.toList.length)]
      rw [htake, hdrop, mul_comm]
    · intro i hi hne
      have hi' : i ≤ (u.map Sum.inl * m.map Sum.inr).toList.length :=
        Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      by_cases hil : i < u.toList.length
      · have hzero : coeff (FreeMonoid.ofList
            ((u.map Sum.inl * m.map Sum.inr).toList.drop i)) (partY b) = 0 := by
          rw [coeff_partY]
          split_ifs with h
          · exfalso
            rcases h with ⟨ys, _, hlist⟩
            have h' := congrArg FreeMonoid.toList hlist
            simp only [FreeMonoid.toList_mul, FreeMonoid.toList_map] at h'
            have hx : Sum.inl (u.toList[i]'(by omega)) ∈
                ((u.toList.map Sum.inl ++ m.toList.map Sum.inr).drop i) := by
              rw [List.drop_append_of_le_length (by simp; omega)]
              refine List.mem_append_left _ ?_
              rw [List.mem_iff_getElem]
              exact ⟨0, by simp; omega, by simp⟩
            rw [h'] at hx
            simp at hx
          · rfl
        rw [hzero, mul_zero]
      · have hil' : u.toList.length < i := by omega
        have hzero : coeff (FreeMonoid.ofList
            ((u.map Sum.inl * m.map Sum.inr).toList.take i)) (partX a) = 0 := by
          rw [coeff_partX]
          split_ifs with h
          · exfalso
            rcases h with ⟨xs, _, hlist⟩
            have h' := congrArg FreeMonoid.toList hlist
            simp only [FreeMonoid.toList_mul, FreeMonoid.toList_map] at h'
            have hy : Sum.inr (m.toList[0]'(Nat.pos_of_ne_zero fun h0 =>
                hm (FreeMonoid.ext (List.eq_nil_of_length_eq_zero h0)))) ∈
                ((u.toList.map Sum.inl ++ m.toList.map Sum.inr).take i) := by
              rw [List.take_append]
              refine List.mem_append_right _ ?_
              rw [List.mem_iff_getElem]
              refine ⟨0, by simp at hi' ⊢; omega, by simp⟩
            rw [h'] at hy
            simp at hy
          · rfl
        rw [hzero, zero_mul]
    · simp [Finset.mem_range]

theorem coeffY_partXY_mul_partY (m : FreeMonoid Y) (a b : FreeAlgebra K (X ⊕ Y)) :
    coeffY m (partXY a * partY b) =
      ∑ i ∈ Finset.range (m.toList.length + 1),
        coeff ((FreeMonoid.ofList (m.toList.drop i)).map Sum.inr) (partY b) •
          coeffY (FreeMonoid.ofList (m.toList.take i)) (partXY a) := by
  classical
  apply ext_coeff
  intro u
  rw [coeff_coeffY, map_sum, coeff_mul]
  have hlen : (u.map Sum.inl * m.map Sum.inr).toList.length + 1 =
      u.toList.length + (m.toList.length + 1) := by
    simp [Nat.add_assoc]
  rw [hlen, Finset.sum_range_add]
  have hlow : ∑ x ∈ Finset.range u.toList.length,
      coeff (FreeMonoid.ofList
          ((u.map Sum.inl * m.map Sum.inr).toList.take x)) (partXY a) *
        coeff (FreeMonoid.ofList
          ((u.map Sum.inl * m.map Sum.inr).toList.drop x)) (partY b) = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.mem_range] at hx
    have hzero : coeff (FreeMonoid.ofList
        ((u.map Sum.inl * m.map Sum.inr).toList.drop x)) (partY b) = 0 := by
      rw [coeff_partY]
      split_ifs with h
      · exfalso
        rcases h with ⟨ys, _, hlist⟩
        have h' := congrArg FreeMonoid.toList hlist
        simp only [FreeMonoid.toList_mul, FreeMonoid.toList_map] at h'
        have hin : Sum.inl (u.toList[x]'hx) ∈
            (u.toList.map Sum.inl ++ m.toList.map Sum.inr).drop x := by
          rw [List.drop_append_of_le_length (by simp; omega)]
          refine List.mem_append_left _ ?_
          rw [List.mem_iff_getElem]
          exact ⟨0, by simp; omega, by simp⟩
        rw [h'] at hin
        simp at hin
      · rfl
    rw [hzero, mul_zero]
  rw [hlow, zero_add]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [map_smul, smul_eq_mul, coeff_coeffY]
  have htake : FreeMonoid.ofList
      ((u.map Sum.inl * m.map Sum.inr).toList.take (u.toList.length + i)) =
      u.map Sum.inl * (FreeMonoid.ofList (m.toList.take i)).map Sum.inr := by
    apply FreeMonoid.ext
    simp only [FreeMonoid.toList_mul, FreeMonoid.toList_map]
    rw [List.take_append]
    simp [List.take_of_length_le, List.map_take]
  have hdrop : FreeMonoid.ofList
      ((u.map Sum.inl * m.map Sum.inr).toList.drop (u.toList.length + i)) =
      (FreeMonoid.ofList (m.toList.drop i)).map Sum.inr := by
    apply FreeMonoid.ext
    simp only [FreeMonoid.toList_mul, FreeMonoid.toList_map]
    rw [List.drop_append]
    simp [List.drop_of_length_le, List.map_drop]
  rw [htake, hdrop, mul_comm]

theorem coeffY_partX_mul_partXY (m : FreeMonoid Y) (a b : FreeAlgebra K (X ⊕ Y)) :
    coeffY m (partX a * partXY b) = projX (partX a) * coeffY m (partXY b) := by
  classical
  apply ext_coeff
  intro u
  rw [coeff_coeffY, coeff_mul, coeff_mul]
  have hlen : (u.map Sum.inl * m.map Sum.inr).toList.length + 1 =
      (u.toList.length + 1) + m.toList.length := by
    simp [Nat.add_right_comm]
  rw [hlen, Finset.sum_range_add]
  have htail : ∑ x ∈ Finset.range m.toList.length,
      coeff (FreeMonoid.ofList
          ((u.map Sum.inl * m.map Sum.inr).toList.take (u.toList.length + 1 + x))) (partX a) *
        coeff (FreeMonoid.ofList
          ((u.map Sum.inl * m.map Sum.inr).toList.drop (u.toList.length + 1 + x))) (partXY b) =
      0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.mem_range] at hx
    have hzero : coeff (FreeMonoid.ofList
        ((u.map Sum.inl * m.map Sum.inr).toList.take (u.toList.length + 1 + x))) (partX a) = 0 := by
      rw [coeff_partX]
      split_ifs with h
      · exfalso
        rcases h with ⟨xs, _, hlist⟩
        have h' := congrArg FreeMonoid.toList hlist
        simp only [FreeMonoid.toList_mul, FreeMonoid.toList_map] at h'
        have hy : Sum.inr (m.toList[0]'(by omega)) ∈
            (u.toList.map Sum.inl ++ m.toList.map Sum.inr).take (u.toList.length + 1 + x) := by
          rw [List.take_append]
          refine List.mem_append_right _ ?_
          rw [List.mem_iff_getElem]
          exact ⟨0, by simp; omega, by simp⟩
        rw [h'] at hy
        simp at hy
      · rfl
    rw [hzero, zero_mul]
  rw [htail, add_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  have htake : FreeMonoid.ofList ((u.map Sum.inl * m.map Sum.inr).toList.take i) =
      (FreeMonoid.ofList (u.toList.take i)).map Sum.inl := by
    apply FreeMonoid.ext
    simp only [FreeMonoid.toList_mul, FreeMonoid.toList_map]
    rw [List.take_append_of_le_length (by simp; omega), List.map_take]
  have hdrop : FreeMonoid.ofList ((u.map Sum.inl * m.map Sum.inr).toList.drop i) =
      (FreeMonoid.ofList (u.toList.drop i)).map Sum.inl * m.map Sum.inr := by
    apply FreeMonoid.ext
    simp only [FreeMonoid.toList_mul, FreeMonoid.toList_map]
    rw [List.drop_append_of_le_length (by simp; omega), List.map_drop]
  rw [htake, hdrop, projX_partX, coeff_coeffY, coeff_coeffY, map_one, mul_one]

theorem coeffY_partXY_mul_partConst (m : FreeMonoid Y) (a b : FreeAlgebra K (X ⊕ Y)) :
    coeffY m (partXY a * partConst b) = coeff 1 b • coeffY m (partXY a) := by
  classical
  apply ext_coeff
  intro u
  rw [coeff_coeffY, map_smul, smul_eq_mul, coeff_coeffY, coeff_mul,
    Finset.sum_eq_single (u.map Sum.inl * m.map Sum.inr).toList.length]
  · have htake : FreeMonoid.ofList
        ((u.map Sum.inl * m.map Sum.inr).toList.take
          (u.map Sum.inl * m.map Sum.inr).toList.length) =
        u.map Sum.inl * m.map Sum.inr := by
      apply FreeMonoid.ext
      simp
    have hdrop : FreeMonoid.ofList
        ((u.map Sum.inl * m.map Sum.inr).toList.drop
          (u.map Sum.inl * m.map Sum.inr).toList.length) = 1 := by
      apply FreeMonoid.ext
      simp
    rw [htake, hdrop, coeff_partConst]
    split_ifs with h
    · rw [mul_comm]
    · exact absurd (rfl : IsOneWord (1 : FreeMonoid (X ⊕ Y))) h
  · intro i hi hne
    have hzero : coeff (FreeMonoid.ofList
        ((u.map Sum.inl * m.map Sum.inr).toList.drop i)) (partConst b) = 0 := by
      rw [coeff_partConst]
      split_ifs with h
      · exfalso
        rw [isOneWord_iff_toList] at h
        simp only [List.drop_eq_nil_iff] at h
        rw [Finset.mem_range] at hi
        omega
      · rfl
    rw [hzero, mul_zero]
  · simp

theorem coeffY_partConst_mul_partXY (m : FreeMonoid Y) (a b : FreeAlgebra K (X ⊕ Y)) :
    coeffY m (partConst a * partXY b) = coeff 1 a • coeffY m (partXY b) := by
  classical
  apply ext_coeff
  intro u
  rw [coeff_coeffY, map_smul, smul_eq_mul, coeff_coeffY, coeff_mul,
    Finset.sum_eq_single 0]
  · have htake : FreeMonoid.ofList ((u.map Sum.inl * m.map Sum.inr).toList.take 0) = 1 := rfl
    have hdrop : FreeMonoid.ofList ((u.map Sum.inl * m.map Sum.inr).toList.drop 0) =
        u.map Sum.inl * m.map Sum.inr := by
      apply FreeMonoid.ext
      simp
    rw [htake, hdrop, coeff_partConst]
    split_ifs with h
    · rfl
    · exact absurd (rfl : IsOneWord (1 : FreeMonoid (X ⊕ Y))) h
  · intro i hi hne
    have hzero : coeff (FreeMonoid.ofList
        ((u.map Sum.inl * m.map Sum.inr).toList.take i)) (partConst a) = 0 := by
      rw [coeff_partConst]
      split_ifs with h
      · exfalso
        rw [isOneWord_iff_toList] at h
        have hlen := congrArg List.length h
        simp only [List.length_take, List.length_nil,
          FreeMonoid.toList_mul, List.length_append, FreeMonoid.toList_map,
          List.length_map] at hlen
        rw [Finset.mem_range] at hi
        simp only [FreeMonoid.toList_mul, List.length_append, FreeMonoid.toList_map,
          List.length_map] at hi
        omega
      · rfl
    rw [hzero, zero_mul]
  · simp

theorem coeffY_palXY (n : ℕ) {d : ℕ} (u : Fin d → Fin n) :
    coeffY (FreeMonoid.ofFn (u ∘ Fin.rev)) (palXY K n d) =
      FreeMonoid.lift (ι K) (FreeMonoid.ofFn u) := by
  apply ext_coeff
  intro v
  rw [coeff_coeffY, coeff_lift_ι]
  have hmap_inr : (FreeMonoid.ofFn (u ∘ Fin.rev)).map (Sum.inr : Fin n → Fin n ⊕ Fin n) =
      FreeMonoid.ofFn (Sum.inr ∘ u ∘ Fin.rev) := by
    apply FreeMonoid.ext
    simp [FreeMonoid.ofFn, List.map_ofFn, Function.comp_def]
  rw [hmap_inr]
  by_cases hlen : v.toList.length = d
  · obtain ⟨a, ha⟩ := FreeMonoid.exists_ofFn_eq v hlen
    have ha_inl : v.map (Sum.inl : Fin n → Fin n ⊕ Fin n) = FreeMonoid.ofFn (Sum.inl ∘ a) := by
      rw [← ha]
      apply FreeMonoid.ext
      simp [FreeMonoid.ofFn, List.map_ofFn, Function.comp_def]
    rw [ha_inl, coeff_palXY]
    have hrev : a ∘ Fin.rev = u ∘ Fin.rev ↔ a = u := by
      constructor
      · intro h
        funext i
        simpa using congrFun h i.rev
      · intro h
        rw [h]
    split_ifs with h
    · rw [← ha, hrev.mp h, Finsupp.single_eq_same]
    · have hne : FreeMonoid.ofFn u ≠ v := fun h' =>
        h (hrev.mpr (List.ofFn_injective
          (show List.ofFn a = List.ofFn u from congrArg FreeMonoid.toList (ha.trans h'.symm))))
      exact (Finsupp.single_eq_of_ne' hne).symm
  · have hne : FreeMonoid.ofFn u ≠ v := fun h' => hlen (by rw [← h', FreeMonoid.length_ofFn])
    rw [Finsupp.single_eq_of_ne' hne]
    rw [palXY_eq_sum_lift, map_sum]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [coeff_lift_ι]
    refine Finsupp.single_eq_of_ne' fun h => hlen ?_
    have h1 := congrArg (fun z : FreeMonoid (Fin n ⊕ Fin n) =>
      z.toList.countP Sum.isLeft) h
    simp [FreeMonoid.ofFn, List.countP_append, List.countP_map,
      List.countP_ofFn, Function.comp_def] at h1
    omega

theorem partXY_palXY (n : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    partXY (palXY K n d) = palXY K n d := by
  classical
  apply ext_coeff
  intro w
  rw [coeff_partXY]
  split_ifs with h
  · rfl
  · symm
    rw [palXY_eq_sum_lift, map_sum]
    refine Finset.sum_eq_zero fun u _ => ?_
    rw [coeff_lift_ι]
    refine Finsupp.single_eq_of_ne' fun h' => h ?_
    rw [← h']
    refine ⟨List.ofFn u, List.ofFn (u ∘ Fin.rev), ?_, ?_, ?_⟩
    · intro h0; have := congrArg List.length h0; simp at this; omega
    · intro h0; have := congrArg List.length h0; simp at this; omega
    · simp [FreeMonoid.ofFn, List.map_ofFn, Function.comp_def]

theorem card_le_of_monomials_subset_span {F : Type*} [Field F] {n d : ℕ}
    (S : Finset (FreeAlgebra F (Fin n)))
    (hS : ∀ u : Fin d → Fin n,
      (FreeMonoid.lift (ι F) (FreeMonoid.ofFn u) : FreeAlgebra F (Fin n)) ∈
        Submodule.span F (S : Set (FreeAlgebra F (Fin n)))) :
    n ^ d ≤ S.card := by
  let f : (Fin d → Fin n) → FreeAlgebra F (Fin n) :=
    fun u => FreeMonoid.lift (ι F) (FreeMonoid.ofFn u)
  have hli : LinearIndependent F f := by
    have hcomp : f = basisFreeMonoid F (Fin n) ∘ FreeMonoid.ofFn := by
      funext u
      simp [f, basisFreeMonoid_apply]
    rw [hcomp]
    refine (basisFreeMonoid F (Fin n)).linearIndependent.comp _ ?_
    intro u₁ u₂ h
    exact List.ofFn_injective (show List.ofFn u₁ = List.ofFn u₂ from congrArg FreeMonoid.toList h)
  have hle : Submodule.span F (Set.range f) ≤ Submodule.span F (S : Set (FreeAlgebra F (Fin n))) :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr hS)
  have hfin : Module.Finite F (Submodule.span F (S : Set (FreeAlgebra F (Fin n)))) :=
    FiniteDimensional.span_of_finite F S.finite_toSet
  calc n ^ d = Fintype.card (Fin d → Fin n) := by simp
    _ = Module.finrank F (Submodule.span F (Set.range f)) := (finrank_span_eq_card hli).symm
    _ ≤ Module.finrank F (Submodule.span F (S : Set (FreeAlgebra F (Fin n)))) :=
        Submodule.finrank_mono hle
    _ ≤ S.card := by
        simpa using finrank_span_le_card (R := F) (S : Set (FreeAlgebra F (Fin n)))

end PartsAndCoeff

end Papers.lipics_itcs_2026_115

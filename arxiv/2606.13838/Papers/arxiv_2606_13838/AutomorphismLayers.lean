module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Alonso, Cristóbal Rivas, "Free product
   of bi-orderable group is bi-orderable: A simple dynamical proof", arXiv:2606.13838,
   https://arxiv.org/abs/2606.13838. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_13838.BlowUpAction
public import Papers.arxiv_2606_13838.PeriodicLifts
public import Papers.arxiv_2606_13838.PingPongAction
public import Papers.arxiv_2606_13838.PingPongGeometry
public import Papers.arxiv_2606_13838.Preliminaries

import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Factor Conjugators, Alternating Words, and Ping-Pong Layers

This file formalizes the building blocks for Section 3.1 (Lemma 3.12) of
Alonso–Rivas (`arXiv:2606.13838`) under standard Lean axioms: `1`-periodic lifted factor
conjugators `widetildeHA`, `widetildeHB`, and `widetildeH0`, reduced alternating words `AltWord` in
`A ∗ B`, component intervals `compInterval`, nested ping-pong layers `layerC`, component
disjointness, `1/3`-contraction bounds, and non-membership preservation across layers.

## Main declarations

- `Papers.arxiv_2606_13838.widetildeHA`, `Papers.arxiv_2606_13838.widetildeHB`,
  `Papers.arxiv_2606_13838.widetildeH0`: `1`-periodic lifted factor conjugators and their
  commuting product `widetildeHB g * widetildeHA f`.
- `Papers.arxiv_2606_13838.widetildeHA_conj`,
  `Papers.arxiv_2606_13838.widetildeHB_conj`: factor conjugacy relations.
- `Papers.arxiv_2606_13838.AltWord`, `Papers.arxiv_2606_13838.AltWord.eval`,
  `Papers.arxiv_2606_13838.AltWord.map`, `Papers.arxiv_2606_13838.AltWord.snocA`,
  `Papers.arxiv_2606_13838.AltWord.snocB`: length-indexed reduced alternating words in `A ∗ B`.
- `Papers.arxiv_2606_13838.baseInterval`, `Papers.arxiv_2606_13838.compInterval`,
  `Papers.arxiv_2606_13838.LevelComp`, `Papers.arxiv_2606_13838.layerC`: ping-pong component
  intervals, nested Cantor-type layers, pairwise disjointness `disjoint_compInterval`, and
  layer escape preservation `widetildeRho_notMem_layerC_add`.

## Source correspondence

Corresponds to `Biorders_V6.tex`,
Section 3.1, proof of Lemma 3.12 (`\label{lem functor}`,
lines 725–745).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_13838

open Filter Function
open scoped Monoid.Coprod Topology

/-! ### Lifted factor conjugators `widetildeHA`, `widetildeHB`, and `widetildeH0` -/

section FactorConjugators

section DefsAndFixed

variable {A B : Type*} [Group A] [Countable A] [LinearOrder A]
  [Group B] [Countable B] [LinearOrder B]

/-- `1`-periodic lift of `blowUpConj f` with periods `[n, n + 1]`, conjugating `widetildeRhoA A`
to `widetildeRhoA A ∘ f`. -/
noncomputable def widetildeHA (f : A ≃*o A) : ℝ ≃o ℝ := periodicLift0 (blowUpConj f)

/-- Definitional unfolding of `widetildeHA`. -/
theorem widetildeHA_def (f : A ≃*o A) :
    widetildeHA f = periodicLift0 (blowUpConj f) := by
  rfl

/-- Pointwise evaluation of `widetildeHA`. -/
theorem widetildeHA_apply (f : A ≃*o A) (x : ℝ) :
    widetildeHA f x = periodicLift0 (blowUpConj f) x := by
  rfl

/-- `1`-periodic lift of `blowUpConj g` with shifted periods `[n + 1/2, n + 3/2]`, conjugating
`widetildeRhoB B` to `widetildeRhoB B ∘ g`. -/
noncomputable def widetildeHB (g : B ≃*o B) : ℝ ≃o ℝ :=
  periodicLiftHalf (blowUpConj g)

/-- Definitional unfolding of `widetildeHB`. -/
theorem widetildeHB_def (g : B ≃*o B) :
    widetildeHB g = periodicLiftHalf (blowUpConj g) := by
  rfl

/-- Pointwise evaluation of `widetildeHB`. -/
theorem widetildeHB_apply (g : B ≃*o B) (x : ℝ) :
    widetildeHB g x = periodicLiftHalf (blowUpConj g) x := by
  rfl

/-- Initial stage conjugator `h₀ = widetildeHB g * widetildeHA f`. -/
noncomputable def widetildeH0 (f : A ≃*o A) (g : B ≃*o B) : ℝ ≃o ℝ :=
  widetildeHB g * widetildeHA f

/-- Definitional unfolding of `widetildeH0`. -/
theorem widetildeH0_def (f : A ≃*o A) (g : B ≃*o B) :
    widetildeH0 f g = widetildeHB g * widetildeHA f := by
  rfl

/-- Pointwise evaluation of `widetildeH0`. -/
@[simp] theorem widetildeH0_apply (f : A ≃*o A) (g : B ≃*o B) (x : ℝ) :
    widetildeH0 f g x = widetildeHB g (widetildeHA f x) := by
  rfl

/-- `widetildeHA f` fixes `[j + 1/5, j + 4/5]` pointwise for every `j : ℤ`. -/
theorem widetildeHA_eq_self_of_mem_Icc_ref (f : A ≃*o A) (j : ℤ) {x : ℝ}
    (hx : x ∈ Set.Icc ((j : ℝ) + 1 / 5) ((j : ℝ) + 4 / 5)) : widetildeHA f x = x := by
  have hp : x ∈ Set.Icc (j : ℝ) ((j : ℝ) + 1) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [widetildeHA_apply]
  exact periodicLift0_eq_self_of_fixed_on_Icc (blowUpConj f) hp
    (blowUpConj_id_on_ref f ⟨sub_nonneg.mpr hp.1, by linarith [hp.2]⟩
      ⟨by linarith [hx.1], by linarith [hx.2]⟩)

/-- `widetildeHA f` fixes `setIA` pointwise. -/
theorem widetildeHA_eq_self_of_mem_setIA (f : A ≃*o A) {x : ℝ} (hx : x ∈ setIA) :
    widetildeHA f x = x := by
  obtain ⟨j, hj⟩ := (mem_setIA_iff x).mp hx
  rw [mem_intervalIA_iff] at hj
  exact widetildeHA_eq_self_of_mem_Icc_ref f j ⟨hj.1.le, hj.2.le⟩

/-- `widetildeHA f` fixes `compCB j` pointwise for every `j : ℤ`. -/
theorem widetildeHA_eq_self_of_mem_compCB (f : A ≃*o A) (j : ℤ) {x : ℝ} (hx : x ∈ compCB j) :
    widetildeHA f x = x :=
  widetildeHA_eq_self_of_mem_setIA f (compCB_subset_intervalIA j hx |> fun h ↦
    (mem_setIA_iff x).mpr ⟨j, h⟩)

/-- `widetildeHA f` fixes `setCB` pointwise. -/
theorem widetildeHA_eq_self_of_mem_setCB (f : A ≃*o A) {x : ℝ} (hx : x ∈ setCB) :
    widetildeHA f x = x := widetildeHA_eq_self_of_mem_setIA f (setCB_subset_setIA hx)

/-- `widetildeHB g` fixes `[j + 7/10, j + 13/10]` pointwise for every `j : ℤ`. -/
theorem widetildeHB_eq_self_of_mem_Icc_ref (g : B ≃*o B) (j : ℤ) {x : ℝ}
    (hx : x ∈ Set.Icc ((j : ℝ) + 7 / 10) ((j : ℝ) + 13 / 10)) : widetildeHB g x = x := by
  have hp : x ∈ Set.Icc ((j : ℝ) + 1 / 2) ((j : ℝ) + 3 / 2) :=
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [widetildeHB_apply]
  exact periodicLiftHalf_eq_self_of_fixed_on_Icc (blowUpConj g) hp
    (blowUpConj_id_on_ref g ⟨sub_nonneg.mpr hp.1, by linarith [hp.2]⟩
      ⟨by linarith [hx.1], by linarith [hx.2]⟩)

/-- `widetildeHB g` fixes `setIB` pointwise. -/
theorem widetildeHB_eq_self_of_mem_setIB (g : B ≃*o B) {x : ℝ} (hx : x ∈ setIB) :
    widetildeHB g x = x := by
  obtain ⟨j, hj⟩ := (mem_setIB_iff x).mp hx
  rw [mem_intervalIB_iff] at hj
  exact widetildeHB_eq_self_of_mem_Icc_ref g j ⟨hj.1.le, hj.2.le⟩

/-- `widetildeHB g` fixes `compCA j` pointwise for every `j : ℤ`. -/
theorem widetildeHB_eq_self_of_mem_compCA (g : B ≃*o B) (j : ℤ) {x : ℝ} (hx : x ∈ compCA j) :
    widetildeHB g x = x :=
  widetildeHB_eq_self_of_mem_setIB g (compCA_subset_intervalIB j hx |> fun h ↦
    (mem_setIB_iff x).mpr ⟨j - 1, h⟩)

/-- `widetildeHB g` fixes `setCA` pointwise. -/
theorem widetildeHB_eq_self_of_mem_setCA (g : B ≃*o B) {x : ℝ} (hx : x ∈ setCA) :
    widetildeHB g x = x := widetildeHB_eq_self_of_mem_setIB g (setCA_subset_setIB hx)

/-- `widetildeH0 f g` fixes `setI` pointwise. -/
theorem widetildeH0_eq_self_of_mem_setI (f : A ≃*o A) (g : B ≃*o B) {x : ℝ} (hx : x ∈ setI) :
    widetildeH0 f g x = x := by
  obtain ⟨hxA, hxB⟩ := (mem_setI_iff x).mp hx
  rw [widetildeH0_apply, widetildeHA_eq_self_of_mem_setIA f hxA,
    widetildeHB_eq_self_of_mem_setIB g hxB]

/-- `widetildeHA f` fixes every integer `j : ℤ`. -/
@[simp] theorem widetildeHA_apply_int (f : A ≃*o A) (j : ℤ) : widetildeHA f j = j := by
  rw [widetildeHA_apply, periodicLift0_apply_int]

/-- `widetildeHA f` fixes `0`. -/
@[simp] theorem widetildeHA_apply_zero (f : A ≃*o A) : widetildeHA f 0 = 0 := by
  rw [widetildeHA_apply, periodicLift0_apply_zero]

/-- `widetildeHA f` fixes every half-integer `j + 1/2`. -/
theorem widetildeHA_apply_int_add_half (f : A ≃*o A) (j : ℤ) :
    widetildeHA f ((j : ℝ) + 1 / 2) = (j : ℝ) + 1 / 2 :=
  widetildeHA_eq_self_of_mem_Icc_ref f j ⟨by linarith, by linarith⟩

/-- `widetildeHA f` fixes `1/2`. -/
theorem widetildeHA_apply_one_half (f : A ≃*o A) : widetildeHA f (1 / 2) = 1 / 2 := by
  simpa using widetildeHA_apply_int_add_half f 0

/-- `widetildeHB g` fixes every integer `j : ℤ`. -/
@[simp] theorem widetildeHB_apply_int (g : B ≃*o B) (j : ℤ) : widetildeHB g j = j := by
  refine widetildeHB_eq_self_of_mem_Icc_ref g (j - 1) ⟨?_, ?_⟩ <;> push_cast <;> linarith

/-- `widetildeHB g` fixes `0`. -/
@[simp] theorem widetildeHB_apply_zero (g : B ≃*o B) : widetildeHB g 0 = 0 := by
  simpa using widetildeHB_apply_int g 0

/-- `widetildeHB g` fixes every half-integer `j + 1/2`. -/
theorem widetildeHB_apply_int_add_half (g : B ≃*o B) (j : ℤ) :
    widetildeHB g ((j : ℝ) + 1 / 2) = (j : ℝ) + 1 / 2 := by
  rw [widetildeHB_apply, periodicLiftHalf_apply_int_add_half]

/-- `widetildeHB g` fixes `1/2`. -/
theorem widetildeHB_apply_one_half (g : B ≃*o B) : widetildeHB g (1 / 2) = 1 / 2 := by
  rw [widetildeHB_apply, periodicLiftHalf_apply_one_half]

/-- Decomposition of a half-integer `(k : ℝ) / 2` into either an integer `j` or `j + 1/2`. -/
theorem half_int_cases (k : ℤ) :
    (∃ j : ℤ, (k : ℝ) / 2 = (j : ℝ)) ∨ (∃ j : ℤ, (k : ℝ) / 2 = (j : ℝ) + 1 / 2) := by
  rcases Int.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · exact Or.inl ⟨j, by push_cast; ring⟩
  · exact Or.inr ⟨j, by push_cast; ring⟩

/-- `widetildeHA f` fixes every half-integer `(k : ℝ) / 2`. -/
theorem widetildeHA_apply_half_int (f : A ≃*o A) (k : ℤ) :
    widetildeHA f ((k : ℝ) / 2) = (k : ℝ) / 2 := by
  rcases half_int_cases k with ⟨j, hj⟩ | ⟨j, hj⟩ <;> rw [hj]
  exacts [widetildeHA_apply_int f j, widetildeHA_apply_int_add_half f j]

/-- `widetildeHB g` fixes every half-integer `(k : ℝ) / 2`. -/
theorem widetildeHB_apply_half_int (g : B ≃*o B) (k : ℤ) :
    widetildeHB g ((k : ℝ) / 2) = (k : ℝ) / 2 := by
  rcases half_int_cases k with ⟨j, hj⟩ | ⟨j, hj⟩ <;> rw [hj]
  exacts [widetildeHB_apply_int g j, widetildeHB_apply_int_add_half g j]

/-- `widetildeH0 f g` fixes every half-integer `(k : ℝ) / 2`. -/
theorem widetildeH0_apply_half_int (f : A ≃*o A) (g : B ≃*o B) (k : ℤ) :
    widetildeH0 f g ((k : ℝ) / 2) = (k : ℝ) / 2 := by
  rw [widetildeH0_apply, widetildeHA_apply_half_int, widetildeHB_apply_half_int]

private lemma orderIso_mem_Icc_iff (e : ℝ ≃o ℝ) {a b : ℝ} (ha : e a = a) (hb : e b = b)
    (x : ℝ) : e x ∈ Set.Icc a b ↔ x ∈ Set.Icc a b := by
  have h1 := e.le_iff_le (x := a) (y := x); rw [ha] at h1
  have h2 := e.le_iff_le (x := x) (y := b); rw [hb] at h2
  simp only [Set.mem_Icc, h1, h2]

/-- `widetildeHA f` preserves membership in `compCA j`. -/
theorem widetildeHA_mem_compCA_iff (f : A ≃*o A) (j : ℤ) (x : ℝ) :
    widetildeHA f x ∈ compCA j ↔ x ∈ compCA j := by
  rw [compCA_def]
  exact orderIso_mem_Icc_iff (widetildeHA f)
    (widetildeHA_eq_self_of_mem_Icc_ref f (j - 1) ⟨by push_cast; linarith, by push_cast; linarith⟩)
    (widetildeHA_eq_self_of_mem_Icc_ref f j ⟨le_rfl, by linarith⟩) x

/-- `widetildeHA f` maps `compCA j` onto `compCA j`. -/
theorem widetildeHA_image_compCA (f : A ≃*o A) (j : ℤ) :
    widetildeHA f '' compCA j = compCA j := by
  ext y
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (widetildeHA_mem_compCA_iff f j x).mpr hx, fun hy ↦
    ⟨(widetildeHA f).symm y, (widetildeHA_mem_compCA_iff f j _).mp
      (by rwa [(widetildeHA f).apply_symm_apply]), (widetildeHA f).apply_symm_apply y⟩⟩

/-- `widetildeHA f` preserves membership in `setCA`. -/
theorem widetildeHA_mem_setCA_iff (f : A ≃*o A) (x : ℝ) :
    widetildeHA f x ∈ setCA ↔ x ∈ setCA := by
  simp only [mem_setCA_iff, widetildeHA_mem_compCA_iff]

/-- `widetildeHB g` preserves membership in `compCB j`. -/
theorem widetildeHB_mem_compCB_iff (g : B ≃*o B) (j : ℤ) (x : ℝ) :
    widetildeHB g x ∈ compCB j ↔ x ∈ compCB j := by
  rw [compCB_def]
  exact orderIso_mem_Icc_iff (widetildeHB g)
    (widetildeHB_eq_self_of_mem_Icc_ref g (j - 1) ⟨by push_cast; linarith, by push_cast; linarith⟩)
    (widetildeHB_eq_self_of_mem_Icc_ref g j ⟨le_rfl, by linarith⟩) x

/-- `widetildeHB g` maps `compCB j` onto `compCB j`. -/
theorem widetildeHB_image_compCB (g : B ≃*o B) (j : ℤ) :
    widetildeHB g '' compCB j = compCB j := by
  ext y
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (widetildeHB_mem_compCB_iff g j x).mpr hx, fun hy ↦
    ⟨(widetildeHB g).symm y, (widetildeHB_mem_compCB_iff g j _).mp
      (by rwa [(widetildeHB g).apply_symm_apply]), (widetildeHB g).apply_symm_apply y⟩⟩

/-- `widetildeHB g` preserves membership in `setCB`. -/
theorem widetildeHB_mem_setCB_iff (g : B ≃*o B) (x : ℝ) :
    widetildeHB g x ∈ setCB ↔ x ∈ setCB := by
  simp only [mem_setCB_iff, widetildeHB_mem_compCB_iff]

/-- `widetildeHA f` and `widetildeHB g` commute. -/
theorem widetildeHA_comm_widetildeHB (f : A ≃*o A) (g : B ≃*o B) :
    widetildeHA f * widetildeHB g = widetildeHB g * widetildeHA f := by
  ext x
  change widetildeHA f (widetildeHB g x) = widetildeHB g (widetildeHA f x)
  by_cases hxCA : x ∈ setCA
  · rw [widetildeHB_eq_self_of_mem_setCA g hxCA,
      widetildeHB_eq_self_of_mem_setCA g ((widetildeHA_mem_setCA_iff f x).mpr hxCA)]
  · by_cases hxCB : x ∈ setCB
    · rw [widetildeHA_eq_self_of_mem_setCB f hxCB,
        widetildeHA_eq_self_of_mem_setCB f ((widetildeHB_mem_setCB_iff g x).mpr hxCB)]
    · have hxIA : x ∈ setIA := by rw [← compl_setCA_eq_setIA]; exact hxCA
      have hxIB : x ∈ setIB := by rw [← compl_setCB_eq_setIB]; exact hxCB
      rw [widetildeHB_eq_self_of_mem_setIB g hxIB, widetildeHA_eq_self_of_mem_setIA f hxIA,
        widetildeHB_eq_self_of_mem_setIB g hxIB]

end DefsAndFixed

section FactorConjugacy

variable {A B : Type*} [Group A] [Countable A] [LinearOrder A] [MulLeftStrictMono A]
  [Group B] [Countable B] [LinearOrder B] [MulLeftStrictMono B]

/-- Conjugacy of `widetildeRhoA` by `widetildeHA f`:
`widetildeHA f (widetildeRhoA A a ((widetildeHA f).symm x)) = widetildeRhoA A (f a) x`. -/
theorem widetildeHA_conj (f : A ≃*o A) (a : A) (x : ℝ) :
    widetildeHA f (widetildeRhoA A a ((widetildeHA f).symm x)) = widetildeRhoA A (f a) x := by
  have h := congrArg periodicLift0 (RelIso.ext (fun p ↦ blowUpConj_conj f a p) :
    blowUpConj f * blowUpAction A a * (blowUpConj f).symm = blowUpAction A (f a))
  rw [map_mul, map_mul, ← periodicLift0_symm, ← widetildeHA_def] at h
  have hx := DFunLike.congr_fun h x
  simpa only [RelIso.mul_apply, ← widetildeRhoA_apply] using hx

/-- Conjugacy of `widetildeRhoB` by `widetildeHB g`:
`widetildeHB g (widetildeRhoB B b ((widetildeHB g).symm x)) = widetildeRhoB B (g b) x`. -/
theorem widetildeHB_conj (g : B ≃*o B) (b : B) (x : ℝ) :
    widetildeHB g (widetildeRhoB B b ((widetildeHB g).symm x)) = widetildeRhoB B (g b) x := by
  have h := congrArg periodicLiftHalf (RelIso.ext (fun p ↦ blowUpConj_conj g b p) :
    blowUpConj g * blowUpAction B b * (blowUpConj g).symm = blowUpAction B (g b))
  rw [map_mul, map_mul, ← periodicLiftHalf_symm, ← widetildeHB_def] at h
  have hx := DFunLike.congr_fun h x
  simpa only [RelIso.mul_apply, ← widetildeRhoB_apply] using hx

/-- Cancellation form of `widetildeHA_conj`:
`widetildeHA f (widetildeRhoA A a z) = widetildeRhoA A (f a) (widetildeHA f z)`. -/
theorem widetildeHA_conj_cancel (f : A ≃*o A) (a : A) (z : ℝ) :
    widetildeHA f (widetildeRhoA A a z) = widetildeRhoA A (f a) (widetildeHA f z) := by
  have h := widetildeHA_conj f a (widetildeHA f z)
  rwa [OrderIso.symm_apply_apply] at h

/-- Cancellation form of `widetildeHB_conj`:
`widetildeHB g (widetildeRhoB B b z) = widetildeRhoB B (g b) (widetildeHB g z)`. -/
theorem widetildeHB_conj_cancel (g : B ≃*o B) (b : B) (z : ℝ) :
    widetildeHB g (widetildeRhoB B b z) = widetildeRhoB B (g b) (widetildeHB g z) := by
  have h := widetildeHB_conj g b (widetildeHB g z)
  rwa [OrderIso.symm_apply_apply] at h

end FactorConjugacy

end FactorConjugators

/-! ### Alternating reduced words, component intervals, and nested layers -/

section WordsAndLayers

/-- Length-indexed alternating reduced words in `A ∗ B` of reduced length `k + 1`, with leftmost
factor side `l` (`false` for `A`, `true` for `B`) and rightmost factor side `r`. -/
inductive AltWord (A B : Type*) [One A] [One B] : ℕ → Bool → Bool → Type _
  /-- Single nontrivial letter from `A`. -/
  | baseA (a : A) (ha : a ≠ 1) : AltWord A B 0 false false
  /-- Single nontrivial letter from `B`. -/
  | baseB (b : B) (hb : b ≠ 1) : AltWord A B 0 true true
  /-- Left-prepend a nontrivial letter from `A` to a word starting in `B`. -/
  | consA (a : A) (ha : a ≠ 1) {k : ℕ} {r : Bool} :
      AltWord A B k true r → AltWord A B (k + 1) false r
  /-- Left-prepend a nontrivial letter from `B` to a word starting in `A`. -/
  | consB (b : B) (hb : b ≠ 1) {k : ℕ} {r : Bool} :
      AltWord A B k false r → AltWord A B (k + 1) true r

section WordOps

variable {A B : Type*} [Group A] [Group B]

/-- Evaluate an alternating reduced word into `A ∗ B`. -/
def AltWord.eval : {k : ℕ} → {l r : Bool} → AltWord A B k l r → A ∗ B
  | _, _, _, .baseA a _ => Monoid.Coprod.inl a
  | _, _, _, .baseB b _ => Monoid.Coprod.inr b
  | _, _, _, .consA a _ w => Monoid.Coprod.inl a * w.eval
  | _, _, _, .consB b _ w => Monoid.Coprod.inr b * w.eval

/-- Evaluation of `AltWord.baseA`. -/
@[simp] theorem AltWord.eval_baseA (a : A) (ha : a ≠ 1) :
    (AltWord.baseA a ha : AltWord A B 0 false false).eval = Monoid.Coprod.inl a := by rfl

/-- Evaluation of `AltWord.baseB`. -/
@[simp] theorem AltWord.eval_baseB (b : B) (hb : b ≠ 1) :
    (AltWord.baseB b hb : AltWord A B 0 true true).eval = Monoid.Coprod.inr b := by rfl

/-- Evaluation of `AltWord.consA`. -/
@[simp] theorem AltWord.eval_consA (a : A) (ha : a ≠ 1) {k : ℕ} {r : Bool}
    (w : AltWord A B k true r) :
    (AltWord.consA a ha w).eval = Monoid.Coprod.inl a * w.eval := by rfl

/-- Evaluation of `AltWord.consB`. -/
@[simp] theorem AltWord.eval_consB (b : B) (hb : b ≠ 1) {k : ℕ} {r : Bool}
    (w : AltWord A B k false r) :
    (AltWord.consB b hb w).eval = Monoid.Coprod.inr b * w.eval := by rfl

/-- Apply ordered group automorphisms `f : A ≃*o A` and `g : B ≃*o B` letterwise to an
alternating reduced word. -/
def AltWord.map [LinearOrder A] [LinearOrder B] (f : A ≃*o A) (g : B ≃*o B) :
    {k : ℕ} → {l r : Bool} → AltWord A B k l r → AltWord A B k l r
  | _, _, _, .baseA a ha =>
      .baseA (f a) (fun h ↦ ha (f.injective (h.trans (map_one f).symm)))
  | _, _, _, .baseB b hb =>
      .baseB (g b) (fun h ↦ hb (g.injective (h.trans (map_one g).symm)))
  | _, _, _, .consA a ha w =>
      .consA (f a) (fun h ↦ ha (f.injective (h.trans (map_one f).symm))) (w.map f g)
  | _, _, _, .consB b hb w =>
      .consB (g b) (fun h ↦ hb (g.injective (h.trans (map_one g).symm))) (w.map f g)

/-- Letterwise `AltWord.map` on `AltWord.baseA`. -/
@[simp] theorem AltWord.map_baseA [LinearOrder A] [LinearOrder B] (f : A ≃*o A) (g : B ≃*o B)
    (a : A) (ha : a ≠ 1) :
    (AltWord.baseA a ha : AltWord A B 0 false false).map f g =
      .baseA (f a) (fun h ↦ ha (f.injective (h.trans (map_one f).symm))) := by rfl

/-- Letterwise `AltWord.map` on `AltWord.baseB`. -/
@[simp] theorem AltWord.map_baseB [LinearOrder A] [LinearOrder B] (f : A ≃*o A) (g : B ≃*o B)
    (b : B) (hb : b ≠ 1) :
    (AltWord.baseB b hb : AltWord A B 0 true true).map f g =
      .baseB (g b) (fun h ↦ hb (g.injective (h.trans (map_one g).symm))) := by rfl

/-- Letterwise `AltWord.map` on `AltWord.consA`. -/
@[simp] theorem AltWord.map_consA [LinearOrder A] [LinearOrder B] (f : A ≃*o A) (g : B ≃*o B)
    (a : A) (ha : a ≠ 1) {k : ℕ} {r : Bool} (w : AltWord A B k true r) :
    (AltWord.consA a ha w).map f g =
      .consA (f a) (fun h ↦ ha (f.injective (h.trans (map_one f).symm))) (w.map f g) := by rfl

/-- Letterwise `AltWord.map` on `AltWord.consB`. -/
@[simp] theorem AltWord.map_consB [LinearOrder A] [LinearOrder B] (f : A ≃*o A) (g : B ≃*o B)
    (b : B) (hb : b ≠ 1) {k : ℕ} {r : Bool} (w : AltWord A B k false r) :
    (AltWord.consB b hb w).map f g =
      .consB (g b) (fun h ↦ hb (g.injective (h.trans (map_one g).symm))) (w.map f g) := by rfl

/-- Compatibility of `AltWord.eval` and `AltWord.map` with `MulEquiv.coprodCongr`. -/
@[simp] theorem AltWord.eval_map [LinearOrder A] [LinearOrder B] (f : A ≃*o A) (g : B ≃*o B) :
    ∀ {k : ℕ} {l r : Bool} (w : AltWord A B k l r),
      (w.map f g).eval = MulEquiv.coprodCongr (f : A ≃* A) (g : B ≃* B) w.eval
  | _, _, _, .baseA a _ => by simp
  | _, _, _, .baseB b _ => by simp
  | _, _, _, .consA _ _ w => by simp [AltWord.eval_map f g w]
  | _, _, _, .consB _ _ w => by simp [AltWord.eval_map f g w]

/-- Right-append a nontrivial letter from `A` to an alternating word ending in `B`. -/
def AltWord.snocA :
    {k : ℕ} → {l : Bool} → AltWord A B k l true → (a : A) → a ≠ 1 → AltWord A B (k + 1) l false
  | _, _, .baseB b hb, a, ha => .consB b hb (.baseA a ha)
  | _, _, .consA a' ha' w, a, ha => .consA a' ha' (w.snocA a ha)
  | _, _, .consB b hb w, a, ha => .consB b hb (w.snocA a ha)

/-- Right-append a nontrivial letter from `B` to an alternating word ending in `A`. -/
def AltWord.snocB :
    {k : ℕ} → {l : Bool} → AltWord A B k l false → (b : B) → b ≠ 1 → AltWord A B (k + 1) l true
  | _, _, .baseA a ha, b, hb => .consA a ha (.baseB b hb)
  | _, _, .consA a ha w, b, hb => .consA a ha (w.snocB b hb)
  | _, _, .consB b' hb' w, b, hb => .consB b' hb' (w.snocB b hb)

/-- Evaluation of `AltWord.snocA`. -/
@[simp] theorem AltWord.eval_snocA :
    ∀ {k : ℕ} {l : Bool} (w : AltWord A B k l true) (a : A) (ha : a ≠ 1),
      (w.snocA a ha).eval = w.eval * Monoid.Coprod.inl a
  | _, _, .baseB _ _, _, _ => by rfl
  | _, _, .consA _ _ w, a, ha => by simp [AltWord.snocA, AltWord.eval_snocA w, mul_assoc]
  | _, _, .consB _ _ w, a, ha => by simp [AltWord.snocA, AltWord.eval_snocA w, mul_assoc]

/-- Evaluation of `AltWord.snocB`. -/
@[simp] theorem AltWord.eval_snocB :
    ∀ {k : ℕ} {l : Bool} (w : AltWord A B k l false) (b : B) (hb : b ≠ 1),
      (w.snocB b hb).eval = w.eval * Monoid.Coprod.inr b
  | _, _, .baseA _ _, _, _ => by rfl
  | _, _, .consA _ _ w, b, hb => by simp [AltWord.snocB, AltWord.eval_snocB w, mul_assoc]
  | _, _, .consB _ _ w, b, hb => by simp [AltWord.snocB, AltWord.eval_snocB w, mul_assoc]

/-- Compatibility of `AltWord.map` with `AltWord.snocA`. -/
@[simp] theorem AltWord.map_snocA [LinearOrder A] [LinearOrder B] (f : A ≃*o A) (g : B ≃*o B) :
    ∀ {k : ℕ} {l : Bool} (w : AltWord A B k l true) (a : A) (ha : a ≠ 1),
      (w.snocA a ha).map f g =
        (w.map f g).snocA (f a) (fun h ↦ ha (f.injective (h.trans (map_one f).symm)))
  | _, _, .baseB _ _, _, _ => by rfl
  | _, _, .consA _ _ w, a, ha => by simp [AltWord.snocA, AltWord.map_snocA f g w]
  | _, _, .consB _ _ w, a, ha => by simp [AltWord.snocA, AltWord.map_snocA f g w]

/-- Compatibility of `AltWord.map` with `AltWord.snocB`. -/
@[simp] theorem AltWord.map_snocB [LinearOrder A] [LinearOrder B] (f : A ≃*o A) (g : B ≃*o B) :
    ∀ {k : ℕ} {l : Bool} (w : AltWord A B k l false) (b : B) (hb : b ≠ 1),
      (w.snocB b hb).map f g =
        (w.map f g).snocB (g b) (fun h ↦ hb (g.injective (h.trans (map_one g).symm)))
  | _, _, .baseA _ _, _, _ => by rfl
  | _, _, .consA _ _ w, b, hb => by simp [AltWord.snocB, AltWord.map_snocB f g w]
  | _, _, .consB _ _ w, b, hb => by simp [AltWord.snocB, AltWord.map_snocB f g w]

/-- Every word of length `k + 2` ending in `A` decomposes as `w₀.snocA a ha`. -/
theorem altWord_succ_false :
    ∀ {k : ℕ} {l : Bool} (w : AltWord A B (k + 1) l false),
      ∃ (w₀ : AltWord A B k l true) (a : A) (ha : a ≠ 1), w = w₀.snocA a ha
  | 0, _, .consB b hb (.baseA a ha) => ⟨.baseB b hb, a, ha, rfl⟩
  | _ + 1, _, .consA a' ha' w₁ =>
      let ⟨w₀, a, ha, h⟩ := altWord_succ_false w₁
      ⟨.consA a' ha' w₀, a, ha, h ▸ rfl⟩
  | _ + 1, _, .consB b' hb' w₁ =>
      let ⟨w₀, a, ha, h⟩ := altWord_succ_false w₁
      ⟨.consB b' hb' w₀, a, ha, h ▸ rfl⟩

/-- Every word of length `k + 2` ending in `B` decomposes as `w₀.snocB b hb`. -/
theorem altWord_succ_true :
    ∀ {k : ℕ} {l : Bool} (w : AltWord A B (k + 1) l true),
      ∃ (w₀ : AltWord A B k l false) (b : B) (hb : b ≠ 1), w = w₀.snocB b hb
  | 0, _, .consA a ha (.baseB b hb) => ⟨.baseA a ha, b, hb, rfl⟩
  | _ + 1, _, .consA a' ha' w₁ =>
      let ⟨w₀, b, hb, h⟩ := altWord_succ_true w₁
      ⟨.consA a' ha' w₀, b, hb, h ▸ rfl⟩
  | _ + 1, _, .consB b' hb' w₁ =>
      let ⟨w₀, b, hb, h⟩ := altWord_succ_true w₁
      ⟨.consB b' hb' w₀, b, hb, h ▸ rfl⟩

end WordOps

/-- Base complementary interval indexed by rightmost letter side
(`false ↦ compCB`, `true ↦ compCA`). -/
noncomputable def baseInterval (r : Bool) (j : ℤ) : Set ℝ :=
  if r then compCA j else compCB j

/-- Left endpoint of `baseInterval r j`. -/
noncomputable def baseLeft (r : Bool) (j : ℤ) : ℝ :=
  if r then (j : ℝ) - 1 / 5 else (j : ℝ) + 3 / 10

/-- Right endpoint of `baseInterval r j`. -/
noncomputable def baseRight (r : Bool) (j : ℤ) : ℝ :=
  if r then (j : ℝ) + 1 / 5 else (j : ℝ) + 7 / 10

/-- Definitional unfolding of `baseInterval`. -/
theorem baseInterval_def (r : Bool) (j : ℤ) :
    baseInterval r j = if r then compCA j else compCB j := by rfl

/-- Definitional unfolding of `baseLeft`. -/
theorem baseLeft_def (r : Bool) (j : ℤ) :
    baseLeft r j = if r then (j : ℝ) - 1 / 5 else (j : ℝ) + 3 / 10 := by rfl

/-- Definitional unfolding of `baseRight`. -/
theorem baseRight_def (r : Bool) (j : ℤ) :
    baseRight r j = if r then (j : ℝ) + 1 / 5 else (j : ℝ) + 7 / 10 := by rfl

/-- `baseInterval false j` is `compCB j`. -/
@[simp] theorem baseInterval_false (j : ℤ) : baseInterval false j = compCB j := by rfl

/-- `baseInterval true j` is `compCA j`. -/
@[simp] theorem baseInterval_true (j : ℤ) : baseInterval true j = compCA j := by rfl

/-- `baseLeft false j` is `(j : ℝ) + 3 / 10`. -/
@[simp] theorem baseLeft_false (j : ℤ) : baseLeft false j = (j : ℝ) + 3 / 10 := by rfl

/-- `baseLeft true j` is `(j : ℝ) - 1 / 5`. -/
@[simp] theorem baseLeft_true (j : ℤ) : baseLeft true j = (j : ℝ) - 1 / 5 := by rfl

/-- `baseRight false j` is `(j : ℝ) + 7 / 10`. -/
@[simp] theorem baseRight_false (j : ℤ) : baseRight false j = (j : ℝ) + 7 / 10 := by rfl

/-- `baseRight true j` is `(j : ℝ) + 1 / 5`. -/
@[simp] theorem baseRight_true (j : ℤ) : baseRight true j = (j : ℝ) + 1 / 5 := by rfl

/-- Closed-interval characterization of `baseInterval r j`. -/
theorem baseInterval_eq_Icc (r : Bool) (j : ℤ) :
    baseInterval r j = Set.Icc (baseLeft r j) (baseRight r j) := by
  cases r <;> simp [baseInterval_def, baseLeft_def, baseRight_def, compCB_def, compCA_def]

/-- Strict nondegeneracy `baseLeft r j < baseRight r j`. -/
theorem baseLeft_lt_baseRight (r : Bool) (j : ℤ) : baseLeft r j < baseRight r j := by
  cases r <;> simp <;> linarith

/-- Every `baseInterval r j` has length `2 / 5`. -/
theorem baseRight_sub_baseLeft (r : Bool) (j : ℤ) : baseRight r j - baseLeft r j = 2 / 5 := by
  cases r <;> simp <;> ring

section CompIntervals

variable {A B : Type*} [Group A] [Countable A] [LinearOrder A] [MulLeftStrictMono A]
  [Group B] [Countable B] [LinearOrder B] [MulLeftStrictMono B]

/-- Component interval `widetildeRho A B w.eval '' baseInterval r j`. -/
noncomputable def compInterval {k : ℕ} {l r : Bool} (w : AltWord A B k l r) (j : ℤ) : Set ℝ :=
  widetildeRho A B w.eval '' baseInterval r j

/-- Left endpoint of `compInterval w j`. -/
noncomputable def compLeft {k : ℕ} {l r : Bool} (w : AltWord A B k l r) (j : ℤ) : ℝ :=
  widetildeRho A B w.eval (baseLeft r j)

/-- Right endpoint of `compInterval w j`. -/
noncomputable def compRight {k : ℕ} {l r : Bool} (w : AltWord A B k l r) (j : ℤ) : ℝ :=
  widetildeRho A B w.eval (baseRight r j)

/-- Definitional unfolding of `compInterval`. -/
theorem compInterval_def {k : ℕ} {l r : Bool} (w : AltWord A B k l r) (j : ℤ) :
    compInterval w j = widetildeRho A B w.eval '' baseInterval r j := by rfl

/-- Membership characterization of `compInterval`. -/
theorem mem_compInterval_iff {k : ℕ} {l r : Bool} (w : AltWord A B k l r) (j : ℤ) (x : ℝ) :
    x ∈ compInterval w j ↔ ∃ z ∈ baseInterval r j, widetildeRho A B w.eval z = x := by rfl

/-- Definitional unfolding of `compLeft`. -/
theorem compLeft_def {k : ℕ} {l r : Bool} (w : AltWord A B k l r) (j : ℤ) :
    compLeft w j = widetildeRho A B w.eval (baseLeft r j) := by rfl

/-- Definitional unfolding of `compRight`. -/
theorem compRight_def {k : ℕ} {l r : Bool} (w : AltWord A B k l r) (j : ℤ) :
    compRight w j = widetildeRho A B w.eval (baseRight r j) := by rfl

/-- Closed-interval characterization `compInterval w j = Set.Icc (compLeft w j) (compRight w j)`. -/
theorem compInterval_eq_Icc {k : ℕ} {l r : Bool} (w : AltWord A B k l r) (j : ℤ) :
    compInterval w j = Set.Icc (compLeft w j) (compRight w j) := by
  ext y
  rw [compInterval_def, baseInterval_eq_Icc, compLeft_def, compRight_def]
  refine ⟨fun ⟨x, ⟨h1, h2⟩, hxy⟩ ↦ hxy ▸ ⟨(widetildeRho A B w.eval).monotone h1,
      (widetildeRho A B w.eval).monotone h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨(widetildeRho A B w.eval).symm y,
      ⟨(widetildeRho A B w.eval).le_iff_le.mp (by simpa using h1),
       (widetildeRho A B w.eval).le_iff_le.mp (by simpa using h2)⟩,
      (widetildeRho A B w.eval).apply_symm_apply y⟩⟩

/-- Strict nondegeneracy `compLeft w j < compRight w j`. -/
theorem compLeft_lt_compRight {k : ℕ} {l r : Bool} (w : AltWord A B k l r) (j : ℤ) :
    compLeft w j < compRight w j :=
  (widetildeRho A B w.eval).strictMono (baseLeft_lt_baseRight r j)

/-- Left endpoint belongs to `compInterval w j`. -/
theorem compLeft_mem_compInterval {k : ℕ} {l r : Bool} (w : AltWord A B k l r) (j : ℤ) :
    compLeft w j ∈ compInterval w j := by
  rw [compInterval_eq_Icc]; exact ⟨le_rfl, (compLeft_lt_compRight w j).le⟩

/-- Right endpoint belongs to `compInterval w j`. -/
theorem compRight_mem_compInterval {k : ℕ} {l r : Bool} (w : AltWord A B k l r) (j : ℤ) :
    compRight w j ∈ compInterval w j := by
  rw [compInterval_eq_Icc]; exact ⟨(compLeft_lt_compRight w j).le, le_rfl⟩

/-- Image of `compCB j` under nontrivial `widetildeRhoA A a` lies inside a single `compCA k₀`
and avoids all half-integers. -/
theorem widetildeRhoA_image_compCB_subset {a : A} (ha : a ≠ 1) (j : ℤ) :
    ∃ k₀ : ℤ, widetildeRhoA A a '' compCB j ⊆ compCA k₀ ∧
      (∀ x ∈ widetildeRhoA A a '' compCB j, ∀ m : ℤ, x ≠ (m : ℝ) / 2) := by
  have hnotA : ∀ (k₀ : ℤ) {x : ℝ},
      (k₀ : ℝ) - 1 / 5 < x → x < (k₀ : ℝ) + 1 / 5 → x ≠ (k₀ : ℝ) →
      ∀ m : ℤ, x ≠ (m : ℝ) / 2 := by
    intro k₀ x h1 h2 hne m heq
    rcases half_int_cases m with ⟨n, hn⟩ | ⟨n, hn⟩
    · rcases lt_trichotomy n k₀ with h | rfl | h
      · have : (n : ℝ) + 1 ≤ k₀ := by exact_mod_cast Int.add_one_le_iff.mpr h
        linarith
      · exact hne (heq.trans hn)
      · have : (k₀ : ℝ) + 1 ≤ n := by exact_mod_cast Int.add_one_le_iff.mpr h
        linarith
    · rcases lt_or_ge n k₀ with h | h
      · have : (n : ℝ) + 1 ≤ k₀ := by exact_mod_cast Int.add_one_le_iff.mpr h
        linarith
      · have : (k₀ : ℝ) ≤ n := by exact_mod_cast h
        linarith
  rcases lt_or_gt_of_ne ha with hlt | hgt
  · refine ⟨j, fun y hy ↦ ?_, fun x hx m ↦ ?_⟩
    · have hy' := widetildeRhoA_image_intervalIA_subset_of_lt_one hlt j
        (Set.image_mono (compCB_subset_intervalIA j) hy)
      exact (mem_compCA_iff j y).mpr ⟨by linarith [hy'.1], hy'.2.le⟩
    · have hx' := widetildeRhoA_image_intervalIA_subset_of_lt_one hlt j
        (Set.image_mono (compCB_subset_intervalIA j) hx)
      exact hnotA j (by linarith [hx'.1]) hx'.2 (by linarith [hx'.1]) m
  · refine ⟨j + 1, fun y hy ↦ ?_, fun x hx m ↦ ?_⟩
    · have hy' := widetildeRhoA_image_intervalIA_subset_of_one_lt hgt j
        (Set.image_mono (compCB_subset_intervalIA j) hy)
      exact (mem_compCA_iff (j + 1) y).mpr ⟨hy'.1.le, by linarith [hy'.2]⟩
    · have hx' := widetildeRhoA_image_intervalIA_subset_of_one_lt hgt j
        (Set.image_mono (compCB_subset_intervalIA j) hx)
      exact hnotA (j + 1) hx'.1 (by linarith [hx'.2]) hx'.2.ne m

/-- Image of `compCA j` under nontrivial `widetildeRhoB B b` lies inside a single `compCB k₀`
and avoids all half-integers. -/
theorem widetildeRhoB_image_compCA_subset {b : B} (hb : b ≠ 1) (j : ℤ) :
    ∃ k₀ : ℤ, widetildeRhoB B b '' compCA j ⊆ compCB k₀ ∧
      (∀ x ∈ widetildeRhoB B b '' compCA j, ∀ m : ℤ, x ≠ (m : ℝ) / 2) := by
  have hnotB : ∀ (k₀ : ℤ) {x : ℝ},
      (k₀ : ℝ) + 3 / 10 < x → x < (k₀ : ℝ) + 7 / 10 → x ≠ (k₀ : ℝ) + 1 / 2 →
      ∀ m : ℤ, x ≠ (m : ℝ) / 2 := by
    intro k₀ x h1 h2 hne m heq
    rcases half_int_cases m with ⟨n, hn⟩ | ⟨n, hn⟩
    · rcases le_or_gt n k₀ with h | h
      · have : (n : ℝ) ≤ k₀ := by exact_mod_cast h
        linarith
      · have : (k₀ : ℝ) + 1 ≤ n := by exact_mod_cast Int.add_one_le_iff.mpr h
        linarith
    · rcases lt_trichotomy n k₀ with h | rfl | h
      · have : (n : ℝ) + 1 ≤ k₀ := by exact_mod_cast Int.add_one_le_iff.mpr h
        linarith
      · exact hne (heq.trans hn)
      · have : (k₀ : ℝ) + 1 ≤ n := by exact_mod_cast Int.add_one_le_iff.mpr h
        linarith
  rcases lt_or_gt_of_ne hb with hlt | hgt
  · refine ⟨j - 1, fun y hy ↦ ?_, fun x hx m ↦ ?_⟩
    · have hy' := widetildeRhoB_image_intervalIB_subset_of_lt_one hlt (j - 1)
        (Set.image_mono (compCA_subset_intervalIB j) hy)
      exact (mem_compCB_iff (j - 1) y).mpr ⟨by linarith [hy'.1], hy'.2.le⟩
    · have hx' := widetildeRhoB_image_intervalIB_subset_of_lt_one hlt (j - 1)
        (Set.image_mono (compCA_subset_intervalIB j) hx)
      exact hnotB (j - 1) (by linarith [hx'.1]) hx'.2 hx'.1.ne' m
  · refine ⟨j, fun y hy ↦ ?_, fun x hx m ↦ ?_⟩
    · have hy' := widetildeRhoB_image_intervalIB_subset_of_one_lt hgt (j - 1)
        (Set.image_mono (compCA_subset_intervalIB j) hy)
      have hj1 : ((j - 1 + 1 : ℤ) : ℝ) = j := by push_cast; ring
      rw [hj1] at hy'
      exact (mem_compCB_iff j y).mpr ⟨hy'.1.le, by linarith [hy'.2]⟩
    · have hx' := widetildeRhoB_image_intervalIB_subset_of_one_lt hgt (j - 1)
        (Set.image_mono (compCA_subset_intervalIB j) hx)
      have hj1 : ((j - 1 + 1 : ℤ) : ℝ) = j := by push_cast; ring
      rw [hj1] at hx'
      exact hnotB j hx'.1 (by linarith [hx'.2]) hx'.2.ne m

/-- Component containment, half-integer avoidance, and `1/3`-contraction length bound for
`compInterval w j`. -/
theorem compInterval_prop :
    ∀ {k : ℕ} {l r : Bool} (w : AltWord A B k l r) (j : ℤ),
      (∃ k₀ : ℤ, compInterval w j ⊆ (if l then compCB k₀ else compCA k₀) ∧
        (∀ x ∈ compInterval w j, ∀ m : ℤ, x ≠ (m : ℝ) / 2)) ∧
      compRight w j - compLeft w j ≤ (2 / 5 : ℝ) * (1 / 3) ^ (k + 1)
  | 0, _, _, .baseA a ha, j => by
      obtain ⟨k₀, hsub, hnot⟩ := widetildeRhoA_image_compCB_subset (A := A) ha j
      have himg : compInterval (.baseA a ha : AltWord A B 0 false false) j =
          widetildeRhoA A a '' compCB j := by
        simp [compInterval_def]
      refine ⟨⟨k₀, himg ▸ hsub, fun x hx ↦ hnot x (himg ▸ hx)⟩, ?_⟩
      have hL : baseLeft false j ∈ compCB j := by
        rw [mem_compCB_iff]; simp; linarith
      have hR : baseRight false j ∈ compCB j := by
        rw [mem_compCB_iff]; simp; linarith
      have hslope := widetildeRhoA_sub_le_one_third_on_compCB ha j hL hR
        (baseLeft_lt_baseRight false j).le
      have hsub' : compRight (.baseA a ha : AltWord A B 0 false false) j -
          compLeft (.baseA a ha : AltWord A B 0 false false) j =
          widetildeRhoA A a (baseRight false j) - widetildeRhoA A a (baseLeft false j) := by
        simp [compRight_def, compLeft_def]
      rw [hsub']; rw [baseRight_sub_baseLeft] at hslope; linarith [hslope.2]
  | 0, _, _, .baseB b hb, j => by
      obtain ⟨k₀, hsub, hnot⟩ := widetildeRhoB_image_compCA_subset (B := B) hb j
      have himg : compInterval (.baseB b hb : AltWord A B 0 true true) j =
          widetildeRhoB B b '' compCA j := by
        simp [compInterval_def]
      refine ⟨⟨k₀, himg ▸ hsub, fun x hx ↦ hnot x (himg ▸ hx)⟩, ?_⟩
      have hL : baseLeft true j ∈ compCA (j - 1 + 1) := by
        rw [sub_add_cancel, mem_compCA_iff]; simp; linarith
      have hR : baseRight true j ∈ compCA (j - 1 + 1) := by
        rw [sub_add_cancel, mem_compCA_iff]; simp; linarith
      have hslope := widetildeRhoB_sub_le_one_third_on_compCA hb (j - 1) hL hR
        (baseLeft_lt_baseRight true j).le
      have hsub' : compRight (.baseB b hb : AltWord A B 0 true true) j -
          compLeft (.baseB b hb : AltWord A B 0 true true) j =
          widetildeRhoB B b (baseRight true j) - widetildeRhoB B b (baseLeft true j) := by
        simp [compRight_def, compLeft_def]
      rw [hsub']; rw [baseRight_sub_baseLeft] at hslope; linarith [hslope.2]
  | k + 1, _, _, .consA a ha w, j => by
      obtain ⟨⟨j₀, hsub_w, _⟩, hdiam_w⟩ := compInterval_prop w j
      simp only [↓reduceIte] at hsub_w
      have himg : compInterval (.consA a ha w) j = widetildeRhoA A a '' compInterval w j := by
        ext y
        simp only [compInterval_def, AltWord.eval_consA, map_mul, widetildeRho_inl,
          RelIso.mul_apply, Set.mem_image]
        exact ⟨fun ⟨z, hz, hy⟩ ↦ ⟨_, ⟨z, hz, rfl⟩, hy⟩,
          fun ⟨_, ⟨z, hz, rfl⟩, hy⟩ ↦ ⟨z, hz, hy⟩⟩
      obtain ⟨k₀, hsub_k₀, hnot⟩ := widetildeRhoA_image_compCB_subset (A := A) ha j₀
      have hsub_full : compInterval (.consA a ha w) j ⊆ widetildeRhoA A a '' compCB j₀ :=
        himg ▸ Set.image_mono hsub_w
      refine ⟨⟨k₀, hsub_full.trans hsub_k₀, fun x hx ↦ hnot x (hsub_full hx)⟩, ?_⟩
      have hslope := widetildeRhoA_sub_le_one_third_on_compCB ha j₀
        (hsub_w (compLeft_mem_compInterval w j)) (hsub_w (compRight_mem_compInterval w j))
        (compLeft_lt_compRight w j).le
      have hL : compLeft (.consA a ha w) j = widetildeRhoA A a (compLeft w j) := by
        simp [compLeft_def]
      have hR : compRight (.consA a ha w) j = widetildeRhoA A a (compRight w j) := by
        simp [compRight_def]
      rw [hL, hR]
      calc widetildeRhoA A a (compRight w j) - widetildeRhoA A a (compLeft w j)
          ≤ (1 / 3 : ℝ) * (compRight w j - compLeft w j) := hslope.2
        _ ≤ (1 / 3 : ℝ) * ((2 / 5 : ℝ) * (1 / 3) ^ (k + 1)) :=
            mul_le_mul_of_nonneg_left hdiam_w (by norm_num)
        _ = (2 / 5 : ℝ) * (1 / 3) ^ (k + 2) := by ring
  | k + 1, _, _, .consB b hb w, j => by
      obtain ⟨⟨j₀, hsub_w, _⟩, hdiam_w⟩ := compInterval_prop w j
      simp only [Bool.false_eq_true, ↓reduceIte] at hsub_w
      have himg : compInterval (.consB b hb w) j = widetildeRhoB B b '' compInterval w j := by
        ext y
        simp only [compInterval_def, AltWord.eval_consB, map_mul, widetildeRho_inr,
          RelIso.mul_apply, Set.mem_image]
        exact ⟨fun ⟨z, hz, hy⟩ ↦ ⟨_, ⟨z, hz, rfl⟩, hy⟩,
          fun ⟨_, ⟨z, hz, rfl⟩, hy⟩ ↦ ⟨z, hz, hy⟩⟩
      obtain ⟨k₀, hsub_k₀, hnot⟩ := widetildeRhoB_image_compCA_subset (B := B) hb j₀
      have hsub_full : compInterval (.consB b hb w) j ⊆ widetildeRhoB B b '' compCA j₀ :=
        himg ▸ Set.image_mono hsub_w
      refine ⟨⟨k₀, hsub_full.trans hsub_k₀, fun x hx ↦ hnot x (hsub_full hx)⟩, ?_⟩
      have hL_in : compLeft w j ∈ compCA (j₀ - 1 + 1) := by
        rw [sub_add_cancel]; exact hsub_w (compLeft_mem_compInterval w j)
      have hR_in : compRight w j ∈ compCA (j₀ - 1 + 1) := by
        rw [sub_add_cancel]; exact hsub_w (compRight_mem_compInterval w j)
      have hslope := widetildeRhoB_sub_le_one_third_on_compCA hb (j₀ - 1) hL_in hR_in
        (compLeft_lt_compRight w j).le
      have hL : compLeft (.consB b hb w) j = widetildeRhoB B b (compLeft w j) := by
        simp [compLeft_def]
      have hR : compRight (.consB b hb w) j = widetildeRhoB B b (compRight w j) := by
        simp [compRight_def]
      rw [hL, hR]
      calc widetildeRhoB B b (compRight w j) - widetildeRhoB B b (compLeft w j)
          ≤ (1 / 3 : ℝ) * (compRight w j - compLeft w j) := hslope.2
        _ ≤ (1 / 3 : ℝ) * ((2 / 5 : ℝ) * (1 / 3) ^ (k + 1)) :=
            mul_le_mul_of_nonneg_left hdiam_w (by norm_num)
        _ = (2 / 5 : ℝ) * (1 / 3) ^ (k + 2) := by ring

/-- Every `compInterval w j` lies inside a single base component `compCA k₀` or `compCB k₀`. -/
theorem compInterval_subset_single {k : ℕ} {l r : Bool} (w : AltWord A B k l r) (j : ℤ) :
    ∃ k₀ : ℤ, compInterval w j ⊆ (if l then compCB k₀ else compCA k₀) :=
  let ⟨k₀, hsub, _⟩ := (compInterval_prop w j).1
  ⟨k₀, hsub⟩

/-- Every `compInterval w j` lies inside `setCA` (when `l = false`) or `setCB` (`l = true`). -/
theorem compInterval_subset_side {k : ℕ} {l r : Bool} (w : AltWord A B k l r) (j : ℤ) :
    compInterval w j ⊆ (if l then setCB else setCA) := by
  obtain ⟨k₀, hsub⟩ := compInterval_subset_single w j
  cases l
  · exact hsub.trans fun x hx ↦ (mem_setCA_iff x).mpr ⟨k₀, hx⟩
  · exact hsub.trans fun x hx ↦ (mem_setCB_iff x).mpr ⟨k₀, hx⟩

/-- Every `compInterval w j` is disjoint from `(1/2)ℤ`. -/
theorem half_int_notMem_compInterval {k : ℕ} {l r : Bool} (w : AltWord A B k l r) (j m : ℤ) :
    (m : ℝ) / 2 ∉ compInterval w j :=
  fun hx ↦ (compInterval_prop w j).1.choose_spec.2 _ hx m rfl

/-- Length bound `compRight w j - compLeft w j ≤ (2 / 5) * (1 / 3) ^ (k + 1)`. -/
theorem compRight_sub_compLeft_le {k : ℕ} {l r : Bool} (w : AltWord A B k l r) (j : ℤ) :
    compRight w j - compLeft w j ≤ (2 / 5 : ℝ) * (1 / 3) ^ (k + 1) :=
  (compInterval_prop w j).2

end CompIntervals

/-- Indexing data for a connected component of the `(k + 1)`-th layer `layerC A B (k + 1)`. -/
@[ext] structure LevelComp (A B : Type*) [Group A] [Group B] (k : ℕ) where
  /-- Leftmost factor side of `word` (`false` for `A`, `true` for `B`). -/
  l : Bool
  /-- Rightmost factor side of `word` (`false` for `A`, `true` for `B`). -/
  r : Bool
  /-- Alternating reduced word of length `k + 1`. -/
  word : AltWord A B k l r
  /-- Integer shift indexing the base complementary interval. -/
  shift : ℤ

/-- Nested sequence of closed ping-pong layers `layerC A B n ⊆ ℝ`, starting at
`layerC A B 0 = setCA ∪ setCB`. -/
noncomputable def layerC (A B : Type*) [Group A] [Countable A] [LinearOrder A]
    [MulLeftStrictMono A] [Group B] [Countable B] [LinearOrder B] [MulLeftStrictMono B] :
    ℕ → Set ℝ
  | 0 => setCA ∪ setCB
  | k + 1 => ⋃ c : LevelComp A B k, compInterval c.word c.shift

section LayerProperties

variable {A B : Type*} [Group A] [Countable A] [LinearOrder A] [MulLeftStrictMono A]
  [Group B] [Countable B] [LinearOrder B] [MulLeftStrictMono B]

/-- Definitional unfolding of `layerC A B 0`. -/
theorem layerC_zero : layerC A B 0 = setCA ∪ setCB := by rfl

/-- Definitional unfolding of `layerC A B (k + 1)`. -/
theorem layerC_succ (k : ℕ) :
    layerC A B (k + 1) = ⋃ c : LevelComp A B k, compInterval c.word c.shift := by rfl

/-- Membership characterization for `layerC A B 0`. -/
theorem mem_layerC_zero_iff {x : ℝ} : x ∈ layerC A B 0 ↔ x ∈ setCA ∨ x ∈ setCB := by rfl

/-- Membership characterization for `layerC A B (k + 1)`. -/
@[simp] theorem mem_layerC_succ_iff {k : ℕ} {x : ℝ} :
    x ∈ layerC A B (k + 1) ↔ ∃ c : LevelComp A B k, x ∈ compInterval c.word c.shift := by
  simp [layerC_succ]

/-- Inclusion `layerC A B 1 ⊆ layerC A B 0`. -/
theorem layerC_one_subset_zero : layerC A B 1 ⊆ layerC A B 0 := fun x hx ↦ by
  obtain ⟨c, hc⟩ := mem_layerC_succ_iff.mp hx
  have hsub := compInterval_subset_side c.word c.shift hc
  rw [layerC_zero]
  cases hc_l : c.l <;> simp only [hc_l, Bool.false_eq_true, ↓reduceIte] at hsub
  · exact Or.inl hsub
  · exact Or.inr hsub

/-- Step inclusion `layerC A B (n + 1) ⊆ layerC A B n`. -/
theorem layerC_succ_subset : ∀ n : ℕ, layerC A B (n + 1) ⊆ layerC A B n
  | 0 => layerC_one_subset_zero
  | k + 1 => fun x hx ↦ by
      obtain ⟨⟨l, r, w, j⟩, hc⟩ := mem_layerC_succ_iff.mp hx
      cases r
      · obtain ⟨w₀, a, ha, rfl⟩ := altWord_succ_false w
        rw [mem_compInterval_iff] at hc
        obtain ⟨z, hz, rfl⟩ := hc
        rw [AltWord.eval_snocA, map_mul, RelIso.mul_apply, widetildeRho_inl]
        obtain ⟨j₀, hj₀, _⟩ := widetildeRhoA_image_compCB_subset (A := A) ha j
        exact mem_layerC_succ_iff.mpr ⟨⟨l, true, w₀, j₀⟩,
          ⟨widetildeRhoA A a z, by simpa [baseInterval_def] using hj₀ ⟨z, hz, rfl⟩, rfl⟩⟩
      · obtain ⟨w₀, b, hb, rfl⟩ := altWord_succ_true w
        rw [mem_compInterval_iff] at hc
        obtain ⟨z, hz, rfl⟩ := hc
        rw [AltWord.eval_snocB, map_mul, RelIso.mul_apply, widetildeRho_inr]
        obtain ⟨j₀, hj₀, _⟩ := widetildeRhoB_image_compCA_subset (B := B) hb j
        exact mem_layerC_succ_iff.mpr ⟨⟨l, false, w₀, j₀⟩,
          ⟨widetildeRhoB B b z, by simpa [baseInterval_def] using hj₀ ⟨z, hz, rfl⟩, rfl⟩⟩

/-- Antitonicity `layerC A B n ⊆ layerC A B m` for `m ≤ n`. -/
theorem layerC_antitone {m n : ℕ} (hmn : m ≤ n) : layerC A B n ⊆ layerC A B m := by
  induction hmn with
  | refl => exact Set.Subset.rfl
  | step _ ih => exact (layerC_succ_subset _).trans ih

/-- Every half-integer `(m : ℝ) / 2` avoids `layerC A B (n + 1)`. -/
theorem half_int_notMem_layerC_succ (n : ℕ) (m : ℤ) :
    (m : ℝ) / 2 ∉ layerC A B (n + 1) := by
  intro hx
  obtain ⟨c, hc⟩ := mem_layerC_succ_iff.mp hx
  exact half_int_notMem_compInterval c.word c.shift m hc

/-- Uniqueness of factor element and shift from an equality
`widetildeRhoA A a₁ y₁ = widetildeRhoA A a₂ y₂` on `intervalIA`. -/
theorem eq_of_widetildeRhoA_eq_on_intervalIA {a₁ a₂ : A} {j₁ j₂ : ℤ} {y₁ y₂ : ℝ}
    (hy₁ : y₁ ∈ intervalIA j₁) (hy₂ : y₂ ∈ intervalIA j₂)
    (heq : widetildeRhoA A a₁ y₁ = widetildeRhoA A a₂ y₂) : a₁ = a₂ ∧ j₁ = j₂ := by
  have hx₁ : widetildeRhoA A a₁ y₁ ∈
      Set.Ioo ((j₁ : ℝ) + blowUpLeft A a₁) ((j₁ : ℝ) + blowUpRight A a₁) := by
    rw [← widetildeRhoA_image_intervalIA]; exact ⟨y₁, hy₁, rfl⟩
  have hx₂ : widetildeRhoA A a₂ y₂ ∈
      Set.Ioo ((j₂ : ℝ) + blowUpLeft A a₂) ((j₂ : ℝ) + blowUpRight A a₂) := by
    rw [← widetildeRhoA_image_intervalIA]; exact ⟨y₂, hy₂, rfl⟩
  rw [← heq] at hx₂
  have hj12 : j₁ = j₂ := by
    have _ := blowUpLeft_pos A a₁
    have _ := blowUpRight_lt_one A a₁
    have _ := blowUpLeft_pos A a₂
    have _ := blowUpRight_lt_one A a₂
    exact le_antisymm
      (Int.lt_add_one_iff.mp (by exact_mod_cast (by linarith [hx₁.1, hx₂.2] : (j₁ : ℝ) < j₂ + 1)))
      (Int.lt_add_one_iff.mp (by exact_mod_cast (by linarith [hx₂.1, hx₁.2] : (j₂ : ℝ) < j₁ + 1)))
  subst hj12
  refine ⟨?_, rfl⟩
  by_contra hne
  have hx₁' : widetildeRhoA A a₁ y₁ - j₁ ∈ Set.Ioo (blowUpLeft A a₁) (blowUpRight A a₁) :=
    ⟨by linarith [hx₁.1], by linarith [hx₁.2]⟩
  have hx₂' : widetildeRhoA A a₁ y₁ - j₁ ∈ Set.Ioo (blowUpLeft A a₂) (blowUpRight A a₂) :=
    ⟨by linarith [hx₂.1], by linarith [hx₂.2]⟩
  exact Set.disjoint_left.mp (disjoint_Ioo_blowUp (A := A) hne) hx₁' hx₂'

/-- Uniqueness of factor element and shift from an equality
`widetildeRhoB B b₁ y₁ = widetildeRhoB B b₂ y₂` on `intervalIB`. -/
theorem eq_of_widetildeRhoB_eq_on_intervalIB {b₁ b₂ : B} {j₁ j₂ : ℤ} {y₁ y₂ : ℝ}
    (hy₁ : y₁ ∈ intervalIB j₁) (hy₂ : y₂ ∈ intervalIB j₂)
    (heq : widetildeRhoB B b₁ y₁ = widetildeRhoB B b₂ y₂) : b₁ = b₂ ∧ j₁ = j₂ := by
  have hshift := congrArg (fun t ↦ t - 1 / 2) heq
  rw [widetildeRhoB_eq_widetildeRhoA_shift, widetildeRhoB_eq_widetildeRhoA_shift,
    add_sub_cancel_right, add_sub_cancel_right] at hshift
  exact eq_of_widetildeRhoA_eq_on_intervalIA ((mem_intervalIB_iff_sub_half j₁ y₁).mp hy₁)
    ((mem_intervalIB_iff_sub_half j₂ y₂).mp hy₂) hshift

/-- Overlapping component intervals of level `k` must share the exact same `LevelComp` index. -/
theorem eq_of_compInterval_mem :
    ∀ {k : ℕ} {c₁ c₂ : LevelComp A B k} {x : ℝ},
      x ∈ compInterval c₁.word c₁.shift → x ∈ compInterval c₂.word c₂.shift → c₁ = c₂
  | 0, ⟨l₁, r₁, w₁, j₁⟩, ⟨l₂, r₂, w₂, j₂⟩, x, hx₁, hx₂ => by
      have hl : l₁ = l₂ := by
        by_contra hne
        have hs₁ := compInterval_subset_side w₁ j₁ hx₁
        have hs₂ := compInterval_subset_side w₂ j₂ hx₂
        cases l₁ <;> cases l₂
        · exact absurd rfl hne
        · exact Set.disjoint_left.mp disjoint_setCA_setCB hs₁ hs₂
        · exact Set.disjoint_right.mp disjoint_setCA_setCB hs₁ hs₂
        · exact absurd rfl hne
      subst hl
      cases w₁ with
      | baseA a₁ _ => cases w₂ with | baseA a₂ _ =>
        rw [mem_compInterval_iff] at hx₁ hx₂
        obtain ⟨y₁, hy₁, rfl⟩ := hx₁
        obtain ⟨y₂, hy₂, hy_eq⟩ := hx₂
        simp only [AltWord.eval_baseA, widetildeRho_inl] at hy_eq
        obtain ⟨ha, hj⟩ := eq_of_widetildeRhoA_eq_on_intervalIA
          (compCB_subset_intervalIA j₁ hy₁) (compCB_subset_intervalIA j₂ hy₂) hy_eq.symm
        subst ha; subst hj; rfl
      | baseB b₁ _ => cases w₂ with | baseB b₂ _ =>
        rw [mem_compInterval_iff] at hx₁ hx₂
        obtain ⟨y₁, hy₁, rfl⟩ := hx₁
        obtain ⟨y₂, hy₂, hy_eq⟩ := hx₂
        simp only [AltWord.eval_baseB, widetildeRho_inr] at hy_eq
        obtain ⟨hb, hj⟩ := eq_of_widetildeRhoB_eq_on_intervalIB
          (compCA_subset_intervalIB j₁ hy₁) (compCA_subset_intervalIB j₂ hy₂) hy_eq.symm
        subst hb
        have : j₁ = j₂ := by omega
        subst this; rfl
  | k + 1, ⟨l₁, r₁, w₁, j₁⟩, ⟨l₂, r₂, w₂, j₂⟩, x, hx₁, hx₂ => by
      have hl : l₁ = l₂ := by
        by_contra hne
        have hs₁ := compInterval_subset_side w₁ j₁ hx₁
        have hs₂ := compInterval_subset_side w₂ j₂ hx₂
        cases l₁ <;> cases l₂
        · exact absurd rfl hne
        · exact Set.disjoint_left.mp disjoint_setCA_setCB hs₁ hs₂
        · exact Set.disjoint_right.mp disjoint_setCA_setCB hs₁ hs₂
        · exact absurd rfl hne
      subst hl
      cases w₁ with
      | consA a₁ _ w₁' => cases w₂ with | consA a₂ _ w₂' =>
        rw [mem_compInterval_iff] at hx₁ hx₂
        obtain ⟨z₁, hz₁, rfl⟩ := hx₁
        obtain ⟨z₂, hz₂, hz_eq⟩ := hx₂
        simp only [AltWord.eval_consA, map_mul, widetildeRho_inl, RelIso.mul_apply] at hz_eq
        obtain ⟨k₁, hk₁⟩ := compInterval_subset_single w₁' j₁
        obtain ⟨k₂, hk₂⟩ := compInterval_subset_single w₂' j₂
        obtain ⟨ha, _⟩ := eq_of_widetildeRhoA_eq_on_intervalIA
          (compCB_subset_intervalIA k₁ (hk₁ ⟨z₁, hz₁, rfl⟩))
          (compCB_subset_intervalIA k₂ (hk₂ ⟨z₂, hz₂, rfl⟩)) hz_eq.symm
        subst ha
        have hc := eq_of_compInterval_mem (c₁ := ⟨true, r₁, w₁', j₁⟩)
          (c₂ := ⟨true, r₂, w₂', j₂⟩) ⟨z₁, hz₁, rfl⟩
          ⟨z₂, hz₂, (widetildeRhoA A a₁).injective hz_eq⟩
        cases hc; rfl
      | consB b₁ _ w₁' => cases w₂ with | consB b₂ _ w₂' =>
        rw [mem_compInterval_iff] at hx₁ hx₂
        obtain ⟨z₁, hz₁, rfl⟩ := hx₁
        obtain ⟨z₂, hz₂, hz_eq⟩ := hx₂
        simp only [AltWord.eval_consB, map_mul, widetildeRho_inr, RelIso.mul_apply] at hz_eq
        obtain ⟨k₁, hk₁⟩ := compInterval_subset_single w₁' j₁
        obtain ⟨k₂, hk₂⟩ := compInterval_subset_single w₂' j₂
        obtain ⟨hb, _⟩ := eq_of_widetildeRhoB_eq_on_intervalIB
          (compCA_subset_intervalIB k₁ (hk₁ ⟨z₁, hz₁, rfl⟩))
          (compCA_subset_intervalIB k₂ (hk₂ ⟨z₂, hz₂, rfl⟩)) hz_eq.symm
        subst hb
        have hc := eq_of_compInterval_mem (c₁ := ⟨false, r₁, w₁', j₁⟩)
          (c₂ := ⟨false, r₂, w₂', j₂⟩) ⟨z₁, hz₁, rfl⟩
          ⟨z₂, hz₂, (widetildeRhoB B b₁).injective hz_eq⟩
        cases hc; rfl

/-- Distinct level-`k` component intervals are pairwise disjoint. -/
theorem disjoint_compInterval (k : ℕ) :
    Pairwise fun c₁ c₂ : LevelComp A B k ↦
      Disjoint (compInterval c₁.word c₁.shift) (compInterval c₂.word c₂.shift) := by
  intro c₁ c₂ hne
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  exact hne (eq_of_compInterval_mem hx₁ hx₂)

/-- Non-membership in `layerC A B m` pushes to non-membership in `layerC A B (m + 1)` under
`Monoid.Coprod.inl a`. -/
theorem widetildeRho_inl_notMem_layerC_succ (m : ℕ) (a : A) {x : ℝ}
    (hx : x ∉ layerC A B m) :
    widetildeRho A B (Monoid.Coprod.inl a) x ∉ layerC A B (m + 1) := by
  by_cases ha : a = 1
  · subst ha; simpa using fun h ↦ hx (layerC_succ_subset m h)
  intro hy
  obtain ⟨⟨l', r', w', j'⟩, hc'⟩ := mem_layerC_succ_iff.mp hy
  rw [mem_compInterval_iff] at hc'
  obtain ⟨z, hz, hz_eq⟩ := hc'
  rw [widetildeRho_inl] at hz_eq
  have hx_eq : x = widetildeRhoA A a⁻¹ (widetildeRhoA A a x) := by
    change x = (widetildeRhoA A a⁻¹ * widetildeRhoA A a) x
    rw [← map_mul, inv_mul_cancel, map_one]; rfl
  cases l'
  · cases m with
    | zero => cases w' with | baseA a' _ =>
      have hx_z : x = widetildeRhoA A (a⁻¹ * a') z := by
        rw [hx_eq, ← hz_eq, AltWord.eval_baseA, widetildeRho_inl]
        change (widetildeRhoA A a⁻¹ * widetildeRhoA A a') z = _
        rw [← map_mul]
      by_cases haa' : a⁻¹ * a' = 1
      · rw [haa', map_one, RelIso.one_apply] at hx_z
        exact hx (mem_layerC_zero_iff.mpr (Or.inr ((mem_setCB_iff x).mpr ⟨j', hx_z ▸ hz⟩)))
      · exact hx (layerC_one_subset_zero (mem_layerC_succ_iff.mpr
          ⟨⟨false, false, .baseA (a⁻¹ * a') haa', j'⟩,
            (mem_compInterval_iff _ _ _).mpr ⟨z, hz, by simp [hx_z]⟩⟩))
    | succ k => cases w' with | consA a' _ w₀ =>
      have hx_z : x = widetildeRhoA A (a⁻¹ * a') (widetildeRho A B w₀.eval z) := by
        rw [hx_eq, ← hz_eq]
        simp only [AltWord.eval_consA, map_mul, widetildeRho_inl, RelIso.mul_apply]
      by_cases haa' : a⁻¹ * a' = 1
      · rw [haa', map_one, RelIso.one_apply] at hx_z
        exact hx (mem_layerC_succ_iff.mpr ⟨⟨true, r', w₀, j'⟩,
          (mem_compInterval_iff _ _ _).mpr ⟨z, hz, hx_z.symm⟩⟩)
      · exact hx (layerC_succ_subset (k + 1) (mem_layerC_succ_iff.mpr
          ⟨⟨false, r', .consA (a⁻¹ * a') haa' w₀, j'⟩,
            (mem_compInterval_iff _ _ _).mpr ⟨z, hz, by simp [hx_z]⟩⟩))
  · have hx_mem : x ∈ compInterval (AltWord.consA a⁻¹ (inv_ne_one.mpr ha) w') j' := by
      rw [mem_compInterval_iff]
      exact ⟨z, hz, by
        calc widetildeRho A B (AltWord.consA a⁻¹ (inv_ne_one.mpr ha) w').eval z
            = widetildeRhoA A a⁻¹ (widetildeRho A B w'.eval z) := by simp
          _ = widetildeRhoA A a⁻¹ (widetildeRhoA A a x) := by rw [hz_eq]
          _ = x := hx_eq.symm⟩
    exact hx (layerC_antitone (Nat.le_add_right m 2)
      (mem_layerC_succ_iff.mpr
        ⟨⟨false, r', AltWord.consA a⁻¹ (inv_ne_one.mpr ha) w', j'⟩, hx_mem⟩))

/-- Non-membership in `layerC A B m` pushes to non-membership in `layerC A B (m + 1)` under
`Monoid.Coprod.inr b`. -/
theorem widetildeRho_inr_notMem_layerC_succ (m : ℕ) (b : B) {x : ℝ}
    (hx : x ∉ layerC A B m) :
    widetildeRho A B (Monoid.Coprod.inr b) x ∉ layerC A B (m + 1) := by
  by_cases hb : b = 1
  · subst hb; simpa using fun h ↦ hx (layerC_succ_subset m h)
  intro hy
  obtain ⟨⟨l', r', w', j'⟩, hc'⟩ := mem_layerC_succ_iff.mp hy
  rw [mem_compInterval_iff] at hc'
  obtain ⟨z, hz, hz_eq⟩ := hc'
  rw [widetildeRho_inr] at hz_eq
  have hx_eq : x = widetildeRhoB B b⁻¹ (widetildeRhoB B b x) := by
    change x = (widetildeRhoB B b⁻¹ * widetildeRhoB B b) x
    rw [← map_mul, inv_mul_cancel, map_one]; rfl
  cases l'
  · have hx_mem : x ∈ compInterval (AltWord.consB b⁻¹ (inv_ne_one.mpr hb) w') j' := by
      rw [mem_compInterval_iff]
      exact ⟨z, hz, by
        calc widetildeRho A B (AltWord.consB b⁻¹ (inv_ne_one.mpr hb) w').eval z
            = widetildeRhoB B b⁻¹ (widetildeRho A B w'.eval z) := by simp
          _ = widetildeRhoB B b⁻¹ (widetildeRhoB B b x) := by rw [hz_eq]
          _ = x := hx_eq.symm⟩
    exact hx (layerC_antitone (Nat.le_add_right m 2)
      (mem_layerC_succ_iff.mpr
        ⟨⟨true, r', AltWord.consB b⁻¹ (inv_ne_one.mpr hb) w', j'⟩, hx_mem⟩))
  · cases m with
    | zero => cases w' with | baseB b' _ =>
      have hx_z : x = widetildeRhoB B (b⁻¹ * b') z := by
        rw [hx_eq, ← hz_eq, AltWord.eval_baseB, widetildeRho_inr]
        change (widetildeRhoB B b⁻¹ * widetildeRhoB B b') z = _
        rw [← map_mul]
      by_cases hbb' : b⁻¹ * b' = 1
      · rw [hbb', map_one, RelIso.one_apply] at hx_z
        exact hx (mem_layerC_zero_iff.mpr (Or.inl ((mem_setCA_iff x).mpr ⟨j', hx_z ▸ hz⟩)))
      · exact hx (layerC_one_subset_zero (mem_layerC_succ_iff.mpr
          ⟨⟨true, true, .baseB (b⁻¹ * b') hbb', j'⟩,
            (mem_compInterval_iff _ _ _).mpr ⟨z, hz, by simp [hx_z]⟩⟩))
    | succ k => cases w' with | consB b' _ w₀ =>
      have hx_z : x = widetildeRhoB B (b⁻¹ * b') (widetildeRho A B w₀.eval z) := by
        rw [hx_eq, ← hz_eq]
        simp only [AltWord.eval_consB, map_mul, widetildeRho_inr, RelIso.mul_apply]
      by_cases hbb' : b⁻¹ * b' = 1
      · rw [hbb', map_one, RelIso.one_apply] at hx_z
        exact hx (mem_layerC_succ_iff.mpr ⟨⟨false, r', w₀, j'⟩,
          (mem_compInterval_iff _ _ _).mpr ⟨z, hz, hx_z.symm⟩⟩)
      · exact hx (layerC_succ_subset (k + 1) (mem_layerC_succ_iff.mpr
          ⟨⟨true, r', .consB (b⁻¹ * b') hbb' w₀, j'⟩,
            (mem_compInterval_iff _ _ _).mpr ⟨z, hz, by simp [hx_z]⟩⟩))

/-- Non-membership in `layerC A B m` pushes to non-membership in `layerC A B (m + (k + 1))`
under `w.eval` for any `w : AltWord A B k l r`. -/
theorem widetildeRho_notMem_layerC_add :
    ∀ {k : ℕ} {l r : Bool} (w : AltWord A B k l r) {m : ℕ} {x : ℝ},
      x ∉ layerC A B m → widetildeRho A B w.eval x ∉ layerC A B (m + (k + 1))
  | 0, _, _, .baseA a _, m, x, hx => by
      simpa using widetildeRho_inl_notMem_layerC_succ m a hx
  | 0, _, _, .baseB b _, m, x, hx => by
      simpa using widetildeRho_inr_notMem_layerC_succ m b hx
  | k + 1, _, _, .consA a _ w, m, x, hx => by
      rw [AltWord.eval_consA, map_mul, RelIso.mul_apply, ← Nat.add_assoc]
      exact widetildeRho_inl_notMem_layerC_succ (m + (k + 1)) a
        (widetildeRho_notMem_layerC_add w hx)
  | k + 1, _, _, .consB b _ w, m, x, hx => by
      rw [AltWord.eval_consB, map_mul, RelIso.mul_apply, ← Nat.add_assoc]
      exact widetildeRho_inr_notMem_layerC_succ (m + (k + 1)) b
        (widetildeRho_notMem_layerC_add w hx)

end LayerProperties

end WordsAndLayers

end Papers.arxiv_2606_13838

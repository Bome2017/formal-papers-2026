module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Alderson, "On the Maximality of
   Additive Codes", arXiv:2607.22297 (v1), https://arxiv.org/abs/2607.22297. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.LinearSet.Basic
public import PaperLib.LinearAlgebra.Projectivization.Subspace
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2607_22297.BinaryDirectionPlanes

import PaperLib.LinearAlgebra.LinearSet.BlockingSet
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import TauCeti.Algebra.CharP.Two

/-!
# Six-Dimensional Binary Direction-Set Reduction ($\mathrm{AG}(6, 2)$)

This module formalizes Steps 1–3 of Theorem `thm:dir16` from Section 5 of Alderson
(`arXiv:2607.22297v1`), under standard Lean axioms:

1. **Step 1** (`exists_plane_subset_of_ncard_sixteen`,
   `exists_subspace_subset_translate_of_ncard_sixteen`): any $16$-element subset of
   `Fin 6 → ZMod 2` contains an affine $2$-flat `v₀ + W`, so translating gives `W ⊆ T'`.
2. **Step 2** (`IsCovered`, Claims 1–3, and Consequences (a)–(c)): modulo `W`, a covered projective
   line pulls back to a solid in `affineDirectionSet (ZMod 2) T` (`exists_solid_of_covered_line`);
   otherwise `cosetDirectionSet T W` is a cap of size `6 ≤ s ≤ 8` (`cap_ncard_le_eight`,
   `six_le_s_le_eight`) and every nonzero coset meets `T` in at most $2$ points
   (`coset_ncard_le_two`).
3. **Step 3** (`exists_common_direction_of_no_covered_line`,
   `exists_quotient_BE_of_no_covered_line`): all $2$-point nonzero cosets share a direction
   `p ∈ W \ {0}`, and quotienting by `ZMod 2 ∙ p` yields `B ⊆ E` in `Fin 5 → ZMod 2` with
   `6 ≤ B.ncard ≤ 8` and `B.ncard + E.ncard = 16`.

## Main declarations

* `projectivization_subset_affineDirectionSet_of_submodule_subset`,
  `exists_plane_subset_of_ncard_sixteen`, `exists_subspace_subset_translate_of_ncard_sixteen`
* `IsCovered`, `isCovered_def`, `isCovered_iff`, `isCovered_mk_iff`
* `exists_solid_of_covered_line`, `isCovered_of_coset_nonempty`,
  `ncard_coset_add_le_four_of_no_covered_line`
* `cosetDirectionSet`, `cosetDirectionSet_def`, `mem_cosetDirectionSet_iff`,
  `mk_mem_cosetDirectionSet_iff`, `cap_ncard_le_eight`, `coset_ncard_le_two`, `six_le_s_le_eight`
* `exists_common_direction_of_no_covered_line`, `exists_quotient_BE_of_no_covered_line`

## Source correspondence

Citing `Additive-Extensions-Arxiv.tex` (`arXiv:2607.22297v1`),
Theorem `\label{thm:dir16}`: Step 1 (`exists_plane_subset_of_ncard_sixteen`), Step 2 (`IsCovered`,
Claims 1–3, and (a)–(c)), and Step 3 (`exists_common_direction_of_no_covered_line`,
`exists_quotient_BE_of_no_covered_line`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2607_22297

open scoped LinearAlgebra.Projectivization

section ZModTwoHelpers

private lemma add_self_zmod_two {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (v : V) :
    v + v = 0 :=
  TauCeti.add_self_eq_zero_of_charTwo (ZMod 2) v

private lemma add_eq_zero_iff_eq_zmod_two {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {u v : V} : u + v = 0 ↔ u = v :=
  TauCeti.add_eq_zero_iff_eq_of_charTwo (ZMod 2)

private lemma mkQ_eq_zero_iff {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (W : Submodule (ZMod 2) V) (v : V) : W.mkQ v = 0 ↔ v ∈ W := by
  rw [← LinearMap.mem_ker, Submodule.ker_mkQ]

private lemma mem_span_singleton_zmod_two_iff {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (p x : V) : x ∈ (ZMod 2 ∙ p) ↔ x = 0 ∨ x = p := by
  rw [Submodule.mem_span_singleton]
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, ?_⟩
  · rcases zmod_two_eq_zero_or_one c with rfl | rfl <;> simp [← hc]
  · rintro (rfl | rfl); exacts [⟨0, zero_smul _ _⟩, ⟨1, one_smul _ _⟩]

private lemma mem_span_pair_zmod_two_iff {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (u v x : V) :
    x ∈ Submodule.span (ZMod 2) {u, v} ↔ x = 0 ∨ x = u ∨ x = v ∨ x = u + v := by
  rw [Submodule.mem_span_pair]
  refine ⟨fun ⟨a, b, hab⟩ ↦ ?_, ?_⟩
  · rcases zmod_two_eq_zero_or_one a with rfl | rfl <;>
      rcases zmod_two_eq_zero_or_one b with rfl | rfl <;> simp [← hab]
  · rintro (rfl | rfl | rfl | rfl)
    exacts [⟨0, 0, by simp⟩, ⟨1, 0, by simp⟩, ⟨0, 1, by simp⟩, ⟨1, 1, by simp⟩]

private lemma finrank_span_pair_zmod_two {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {u v : V} (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {u, v}) = 2 := by
  have hsup : Submodule.span (ZMod 2) {u, v} = (ZMod 2 ∙ u) ⊔ (ZMod 2 ∙ v) := by
    rw [← Set.singleton_union, Submodule.span_union]
  have hinf : (ZMod 2 ∙ u) ⊓ (ZMod 2 ∙ v) = ⊥ := eq_bot_iff.mpr fun x ⟨hxu, hxv⟩ ↦ by
    rcases (mem_span_singleton_zmod_two_iff u x).mp hxu with rfl | hxu'
    · rfl
    · rw [hxu'] at hxv
      rcases (mem_span_singleton_zmod_two_iff v u).mp hxv with h0 | h
      · exact absurd h0 hu
      · exact absurd h huv
  have hr := Submodule.finrank_sup_add_finrank_inf_eq (ZMod 2 ∙ u) (ZMod 2 ∙ v)
  rw [← hsup, hinf, finrank_bot, add_zero, finrank_span_singleton hu,
    finrank_span_singleton hv] at hr
  exact hr

private lemma mem_joinLine_zmod_two {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {X Y : V} (hX : X ≠ 0) (hY : Y ≠ 0) (hXY : X ≠ Y) {p : ℙ (ZMod 2) V}
    (hp : p ∈ Projectivization.joinLine (Projectivization.mk (ZMod 2) X hX)
      (Projectivization.mk (ZMod 2) Y hY)) :
    p = Projectivization.mk (ZMod 2) X hX ∨ p = Projectivization.mk (ZMod 2) Y hY ∨
      p = Projectivization.mk (ZMod 2) (X + Y) (add_ne_zero_zmod_two hXY) := by
  induction p using Projectivization.ind with | h Z hZ =>
  have hZL := (Projectivization.Subspace.mem_submodule_iff _ hZ).mpr hp
  rw [Projectivization.submodule_joinLine, Projectivization.submodule_mk,
    Projectivization.submodule_mk, ← Submodule.span_union, Set.singleton_union] at hZL
  rcases (mem_span_pair_zmod_two_iff X Y Z).mp hZL with rfl | rfl | rfl | rfl
  exacts [absurd rfl hZ, Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]

private lemma ncard_mkQ_preimage_eq_four {W : Submodule (ZMod 2) (Fin 6 → ZMod 2)}
    (hW : Module.finrank (ZMod 2) W = 2) (X : (Fin 6 → ZMod 2) ⧸ W) :
    (W.mkQ ⁻¹' {X}).ncard = 4 := by
  obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective W X
  have himg : (fun w : W ↦ v + (w : Fin 6 → ZMod 2)) '' Set.univ = W.mkQ ⁻¹' {W.mkQ v} := by
    ext u
    simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_preimage, Set.mem_singleton_iff,
      Subtype.exists]
    exact ⟨fun ⟨w, hwW, hw⟩ ↦ by rw [← hw, map_add, (mkQ_eq_zero_iff W w).mpr hwW, add_zero],
      fun hu ↦ ⟨v + u, (mkQ_eq_zero_iff W _).mp (by rw [map_add, hu, add_self_zmod_two]),
        by rw [← add_assoc, add_self_zmod_two, zero_add]⟩⟩
  have _ : Finite W := Module.finite_of_finite (ZMod 2)
  rw [← himg, Set.ncard_image_of_injective _ (fun _ _ h ↦ Subtype.ext (add_left_cancel h)),
    Set.ncard_univ, Module.natCard_eq_pow_finrank (K := ZMod 2) (V := W), Nat.card_zmod, hW]
  norm_num

private lemma exists_pair_of_ncard_eq_two {α : Type*} {s : Set α} (hs : s.ncard = 2) :
    ∃ a b, a ≠ b ∧ a ∈ s ∧ b ∈ s ∧ ∀ z ∈ s, z = a ∨ z = b := by
  classical
  have hs_fin : s.Finite := Set.finite_of_ncard_ne_zero (by omega)
  obtain ⟨a, b, hab, hFeq⟩ := Finset.card_eq_two.mp
    ((Set.ncard_eq_toFinset_card s hs_fin).symm.trans hs)
  have hmem : ∀ z, z ∈ s ↔ z = a ∨ z = b := fun z ↦ by
    rw [← hs_fin.mem_toFinset, hFeq, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨a, b, hab, (hmem a).mpr (Or.inl rfl), (hmem b).mpr (Or.inr rfl), fun z hz ↦ (hmem z).mp hz⟩

end ZModTwoHelpers

/-! ### 1. Step 1: Finding a $2$-Flat in $T$ -/

section StepOne

/-- If a `ZMod 2`-submodule `W` is contained in `T`, then `W.projectivization` lies in
`Projectivization.affineDirectionSet (ZMod 2) T`. -/
theorem projectivization_subset_affineDirectionSet_of_submodule_subset
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {W : Submodule (ZMod 2) V} {T : Set V} (hWT : (W : Set V) ⊆ T) :
    (W.projectivization : Set (ℙ (ZMod 2) V)) ⊆ Projectivization.affineDirectionSet (ZMod 2) T := by
  intro P hP
  induction P using Projectivization.ind with | h w hw =>
  exact (mk_mem_affineDirectionSet_zmod_two_iff hw).mpr
    ⟨w, hWT ((Submodule.mk_mem_projectivization_iff W hw).mp hP), 0, hWT W.zero_mem, add_zero w⟩

/-- **Theorem `thm:dir16`, Step 1**: every $16$-element subset `T ⊆ Fin 6 → ZMod 2` contains a
$4$-element affine $2$-flat `{v₀ + w | w ∈ W}` for some `v₀` and $2$-dimensional subspace `W`. -/
theorem exists_plane_subset_of_ncard_sixteen {T : Set (Fin 6 → ZMod 2)} (hT : T.ncard = 16) :
    ∃ (v₀ : Fin 6 → ZMod 2) (W : Submodule (ZMod 2) (Fin 6 → ZMod 2)),
      Module.finrank (ZMod 2) W = 2 ∧ {v₀ + w | w ∈ W} ⊆ T := by
  classical
  let P2 := T.toFinset.powersetCard 2
  have hP2card : P2.card = 120 := by
    rw [Finset.card_powersetCard, ← Set.ncard_eq_toFinset_card' T, hT]; decide
  have _ : Finite (ℙ (ZMod 2) (Fin 6 → ZMod 2)) := inferInstance
  let _ : Fintype (ℙ (ZMod 2) (Fin 6 → ZMod 2)) := Fintype.ofFinite _
  have hPGcard : (Finset.univ : Finset (ℙ (ZMod 2) (Fin 6 → ZMod 2))).card = 63 := by
    have hc := Projectivization.ncard_univ_eq_qSum (K := ZMod 2) (V := Fin 6 → ZMod 2)
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, ← Finset.card_univ, Nat.card_zmod,
      Module.finrank_fin_fun (ZMod 2)] at hc
    rw [hc]; decide
  let p₀ : ℙ (ZMod 2) (Fin 6 → ZMod 2) :=
    Projectivization.mk (ZMod 2) (Pi.single 0 1) (fun h ↦ by simpa using congrFun h 0)
  let dir : Finset (Fin 6 → ZMod 2) → ℙ (ZMod 2) (Fin 6 → ZMod 2) := fun p ↦
    if h : ∑ x ∈ p, x ≠ 0 then Projectivization.mk (ZMod 2) (∑ x ∈ p, x) h else p₀
  obtain ⟨p, hp, q, hq, hpq, hdir_eq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (f := dir) (by omega : Finset.univ.card < P2.card) (fun _ _ ↦ Finset.mem_univ _)
  obtain ⟨hpT, hp2⟩ := Finset.mem_powersetCard.mp hp
  obtain ⟨hqT, hq2⟩ := Finset.mem_powersetCard.mp hq
  obtain ⟨a₁, b₁, hab₁, rfl⟩ := Finset.card_eq_two.mp hp2
  obtain ⟨a₂, b₂, hab₂, rfl⟩ := Finset.card_eq_two.mp hq2
  have hd : ∀ {a b : Fin 6 → ZMod 2} (hab : a ≠ b),
      dir {a, b} = Projectivization.mk (ZMod 2) (a + b) (add_ne_zero_zmod_two hab) := fun hab ↦ by
    dsimp only [dir]; rw [Finset.sum_pair hab]
    split_ifs with h <;> [rfl; exact absurd (add_ne_zero_zmod_two hab) h]
  rw [hd hab₁, hd hab₂, mk_eq_mk_iff_zmod_two] at hdir_eq
  have ha12 : a₁ ≠ a₂ := by
    rintro rfl; have hb := add_left_cancel hdir_eq; subst hb; exact hpq rfl
  have ha1b2 : a₁ ≠ b₂ := by
    rintro rfl; have hb := add_left_cancel (hdir_eq.trans (add_comm a₂ a₁))
    subst hb; exact hpq (Finset.pair_comm a₁ b₁)
  have hb1a2 : b₁ ≠ a₂ := fun h ↦ ha1b2 (add_left_cancel (a := a₂)
    (by rw [← add_comm b₁ a₁, h] at hdir_eq; exact hdir_eq))
  refine ⟨a₁, Submodule.span (ZMod 2) {b₁ + a₁, a₂ + a₁}, finrank_span_pair_zmod_two
    (add_ne_zero_zmod_two hab₁.symm) (add_ne_zero_zmod_two ha12.symm)
    (fun h ↦ hb1a2 (add_right_cancel h)), ?_⟩
  rintro x ⟨w, hwW, rfl⟩
  have hmem1 : ∀ y ∈ ({a₁, b₁} : Finset _), y ∈ T := fun y hy ↦ Set.mem_toFinset.mp (hpT hy)
  have hmem2 : ∀ y ∈ ({a₂, b₂} : Finset _), y ∈ T := fun y hy ↦ Set.mem_toFinset.mp (hqT hy)
  rcases (mem_span_pair_zmod_two_iff (b₁ + a₁) (a₂ + a₁) w).mp hwW with rfl | rfl | rfl | rfl
  · simpa using hmem1 a₁ (by simp)
  · simpa [add_comm b₁ a₁, ← add_assoc, add_self_zmod_two] using hmem1 b₁ (by simp)
  · simpa [add_comm a₂ a₁, ← add_assoc, add_self_zmod_two] using hmem2 a₂ (by simp)
  · have h : a₁ + ((b₁ + a₁) + (a₂ + a₁)) = b₂ := by
      calc a₁ + ((b₁ + a₁) + (a₂ + a₁)) = (a₁ + a₁) + (a₁ + b₁) + a₂ := by abel
        _ = (a₂ + b₂) + a₂ := by rw [add_self_zmod_two, zero_add, hdir_eq]
        _ = (a₂ + a₂) + b₂ := by abel
        _ = b₂ := by rw [add_self_zmod_two, zero_add]
    rw [h]; exact hmem2 b₂ (by simp)

/-- Translated form of Step 1: translating `T` by `v₀` gives `T'` of size `16` containing `W`
and with `W.projectivization ⊆ affineDirectionSet (ZMod 2) T'`. -/
theorem exists_subspace_subset_translate_of_ncard_sixteen {T : Set (Fin 6 → ZMod 2)}
    (hT : T.ncard = 16) :
    ∃ (v₀ : Fin 6 → ZMod 2) (W : Submodule (ZMod 2) (Fin 6 → ZMod 2)),
      Module.finrank (ZMod 2) W = 2 ∧
      (W : Set (Fin 6 → ZMod 2)) ⊆ (fun x ↦ v₀ + x) '' T ∧
      ((fun x ↦ v₀ + x) '' T).ncard = 16 ∧
      (W.projectivization : Set (ℙ (ZMod 2) (Fin 6 → ZMod 2))) ⊆
        Projectivization.affineDirectionSet (ZMod 2) ((fun x ↦ v₀ + x) '' T) := by
  obtain ⟨v₀, W, hW, hsub⟩ := exists_plane_subset_of_ncard_sixteen hT
  have hWT : (W : Set (Fin 6 → ZMod 2)) ⊆ (fun x ↦ v₀ + x) '' T := fun w hwW ↦
    ⟨v₀ + w, hsub ⟨w, hwW, rfl⟩, by dsimp only; rw [← add_assoc, add_self_zmod_two, zero_add]⟩
  exact ⟨v₀, W, hW, hWT, by rw [Set.ncard_image_of_injective T (add_right_injective v₀), hT],
    projectivization_subset_affineDirectionSet_of_submodule_subset hWT⟩

end StepOne

/-! ### 2. Step 2: Quotient Modulo $W$, Covered Points, and Cap Bounds -/

section StepTwo

/-- A point `x` of `ℙ (ZMod 2) ((Fin 6 → ZMod 2) ⧸ W)` is *covered* by `T` modulo `W` if every
vector `v` with `[W.mkQ v] = x` gives a direction `[v] ∈ affineDirectionSet (ZMod 2) T`. -/
def IsCovered (T : Set (Fin 6 → ZMod 2)) (W : Submodule (ZMod 2) (Fin 6 → ZMod 2))
    (x : ℙ (ZMod 2) ((Fin 6 → ZMod 2) ⧸ W)) : Prop :=
  ∀ (v : Fin 6 → ZMod 2) (hvq : W.mkQ v ≠ 0),
    Projectivization.mk (ZMod 2) (W.mkQ v) hvq = x →
    Projectivization.mk (ZMod 2) v (fun hv0 ↦ hvq (hv0 ▸ map_zero W.mkQ)) ∈
      Projectivization.affineDirectionSet (ZMod 2) T

/-- Definitional unfolding of `IsCovered`. -/
theorem isCovered_def (T : Set (Fin 6 → ZMod 2)) (W : Submodule (ZMod 2) (Fin 6 → ZMod 2))
    (x : ℙ (ZMod 2) ((Fin 6 → ZMod 2) ⧸ W)) :
    IsCovered T W x =
      (∀ (v : Fin 6 → ZMod 2) (hvq : W.mkQ v ≠ 0),
        Projectivization.mk (ZMod 2) (W.mkQ v) hvq = x →
        Projectivization.mk (ZMod 2) v (fun hv0 ↦ hvq (hv0 ▸ map_zero W.mkQ)) ∈
          Projectivization.affineDirectionSet (ZMod 2) T) := by
  rfl

/-- Characterization of `IsCovered`. -/
@[simp, grind =]
theorem isCovered_iff {T : Set (Fin 6 → ZMod 2)} {W : Submodule (ZMod 2) (Fin 6 → ZMod 2)}
    {x : ℙ (ZMod 2) ((Fin 6 → ZMod 2) ⧸ W)} :
    IsCovered T W x ↔
      ∀ (v : Fin 6 → ZMod 2) (hvq : W.mkQ v ≠ 0),
        Projectivization.mk (ZMod 2) (W.mkQ v) hvq = x →
        Projectivization.mk (ZMod 2) v (fun hv0 ↦ hvq (hv0 ▸ map_zero W.mkQ)) ∈
          Projectivization.affineDirectionSet (ZMod 2) T := by
  rfl

/-- Covered criterion at a representative `[X]` in terms of lifts `W.mkQ v = X`. -/
theorem isCovered_mk_iff {T : Set (Fin 6 → ZMod 2)} {W : Submodule (ZMod 2) (Fin 6 → ZMod 2)}
    {X : (Fin 6 → ZMod 2) ⧸ W} (hX : X ≠ 0) :
    IsCovered T W (Projectivization.mk (ZMod 2) X hX) ↔
      ∀ (v : Fin 6 → ZMod 2) (hv : W.mkQ v = X),
        Projectivization.mk (ZMod 2) v (fun hv0 ↦ hX (by rw [← hv, hv0, map_zero])) ∈
          Projectivization.affineDirectionSet (ZMod 2) T := by
  rw [isCovered_iff]
  refine ⟨fun h v hv ↦ ?_, fun h v hvq hmk ↦ h v ((mk_eq_mk_iff_zmod_two hvq hX).mp hmk)⟩
  have hvq : W.mkQ v ≠ 0 := hv ▸ hX
  exact h v hvq ((mk_eq_mk_iff_zmod_two hvq hX).mpr hv)

/-- **Claim 1**: if every point of a projective line `Lbar` in
`ℙ (ZMod 2) ((Fin 6 → ZMod 2) ⧸ W)` is covered, then its preimage solid in
`ℙ (ZMod 2) (Fin 6 → ZMod 2)` lies inside `Projectivization.affineDirectionSet (ZMod 2) T`. -/
theorem exists_solid_of_covered_line (W : Submodule (ZMod 2) (Fin 6 → ZMod 2))
    (hW : Module.finrank (ZMod 2) W = 2) {T : Set (Fin 6 → ZMod 2)}
    (hWT : (W : Set (Fin 6 → ZMod 2)) ⊆ T)
    {Lbar : Projectivization.Subspace (ZMod 2) ((Fin 6 → ZMod 2) ⧸ W)}
    (hLbar : Module.finrank (ZMod 2) Lbar.submodule = 2)
    (hcov : ∀ x ∈ Lbar, IsCovered T W x) :
    ∃ U : Projectivization.Subspace (ZMod 2) (Fin 6 → ZMod 2),
      Module.finrank (ZMod 2) U.submodule = 4 ∧
      (U : Set (ℙ (ZMod 2) (Fin 6 → ZMod 2))) ⊆ Projectivization.affineDirectionSet (ZMod 2) T := by
  let U₀ : Submodule (ZMod 2) (Fin 6 → ZMod 2) := Lbar.submodule.comap W.mkQ
  let f : U₀ →ₗ[ZMod 2] Lbar.submodule :=
    (W.mkQ.domRestrict U₀).codRestrict Lbar.submodule (fun ⟨_, hu⟩ ↦ hu)
  have hf_surj : Function.Surjective f := fun ⟨y, hy⟩ ↦ by
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective W y; exact ⟨⟨v, hy⟩, rfl⟩
  have hker : W ≃ₗ[ZMod 2] LinearMap.ker f :=
    { toFun := fun ⟨w, hw⟩ ↦ ⟨⟨w, show W.mkQ w ∈ Lbar.submodule by
        rw [(mkQ_eq_zero_iff W w).mpr hw]; exact Lbar.submodule.zero_mem⟩,
        by rw [LinearMap.mem_ker]; ext; exact (mkQ_eq_zero_iff W w).mpr hw⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun ⟨⟨w, _⟩, hw⟩ ↦
        ⟨w, (mkQ_eq_zero_iff W w).mp (congrArg Subtype.val (LinearMap.mem_ker.mp hw))⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hrank := LinearMap.finrank_range_add_finrank_ker f
  have hdimU0 : Module.finrank (ZMod 2) U₀ = 4 := by
    rw [LinearMap.range_eq_top.mpr hf_surj, finrank_top, hLbar, ← hker.finrank_eq, hW] at hrank
    omega
  refine ⟨U₀.projectivization, by rwa [Projectivization.Subspace.submodule.apply_symm_apply], ?_⟩
  intro P hP
  induction P using Projectivization.ind with | h v hv =>
  have hvU : W.mkQ v ∈ Lbar.submodule := (Submodule.mk_mem_projectivization_iff U₀ hv).mp hP
  by_cases hvq : W.mkQ v = 0
  · exact projectivization_subset_affineDirectionSet_of_submodule_subset hWT
      ((Submodule.mk_mem_projectivization_iff W hv).mpr ((mkQ_eq_zero_iff W v).mp hvq))
  · exact hcov _ ((Projectivization.Subspace.mem_submodule_iff Lbar hvq).mp hvU) v hvq rfl

/-- **Claim 2**: every nonzero coset `X` meeting `T` yields a covered point `[X]`. -/
theorem isCovered_of_coset_nonempty {W : Submodule (ZMod 2) (Fin 6 → ZMod 2)}
    {T : Set (Fin 6 → ZMod 2)} (hWT : (W : Set (Fin 6 → ZMod 2)) ⊆ T)
    {X : (Fin 6 → ZMod 2) ⧸ W} (hX : X ≠ 0) (hXT : (T ∩ W.mkQ ⁻¹' {X}).Nonempty) :
    IsCovered T W (Projectivization.mk (ZMod 2) X hX) := by
  rw [isCovered_mk_iff hX]
  obtain ⟨lam, hlamT, hlamX⟩ := hXT
  intro v hv
  have hvW : lam + v ∈ W := by
    rw [← mkQ_eq_zero_iff W, map_add, show W.mkQ lam = X from hlamX, hv, add_self_zmod_two]
  refine (mk_mem_affineDirectionSet_zmod_two_iff _).mpr ⟨lam, hlamT, lam + v, hWT hvW, ?_⟩
  rw [← add_assoc, add_self_zmod_two, zero_add]

/-- **Claim 3**: if no line of `ℙ (ZMod 2) ((Fin 6 → ZMod 2) ⧸ W)` is fully covered, then any two
distinct nonempty nonzero cosets contain at most `4` points of `T` in total. -/
theorem ncard_coset_add_le_four_of_no_covered_line
    (W : Submodule (ZMod 2) (Fin 6 → ZMod 2)) (hW : Module.finrank (ZMod 2) W = 2)
    {T : Set (Fin 6 → ZMod 2)} (hWT : (W : Set (Fin 6 → ZMod 2)) ⊆ T)
    (hno : ¬ ∃ Lbar : Projectivization.Subspace (ZMod 2) ((Fin 6 → ZMod 2) ⧸ W),
      Module.finrank (ZMod 2) Lbar.submodule = 2 ∧ ∀ x ∈ Lbar, IsCovered T W x)
    {X Y : (Fin 6 → ZMod 2) ⧸ W} (hX : X ≠ 0) (hY : Y ≠ 0) (hXY : X ≠ Y)
    (hXT : (T ∩ W.mkQ ⁻¹' {X}).Nonempty) (hYT : (T ∩ W.mkQ ⁻¹' {Y}).Nonempty) :
    (T ∩ W.mkQ ⁻¹' {X}).ncard + (T ∩ W.mkQ ⁻¹' {Y}).ncard ≤ 4 := by
  by_contra! hgt
  have hXY0 : X + Y ≠ 0 := add_ne_zero_zmod_two hXY
  have hxy : Projectivization.mk (ZMod 2) X hX ≠ Projectivization.mk (ZMod 2) Y hY :=
    fun h ↦ hXY ((mk_eq_mk_iff_zmod_two hX hY).mp h)
  have hcov_z : IsCovered T W (Projectivization.mk (ZMod 2) (X + Y) hXY0) := by
    rw [isCovered_mk_iff hXY0]
    intro u hu
    let S₁ : Set (Fin 6 → ZMod 2) := (fun v ↦ v + u) '' (T ∩ W.mkQ ⁻¹' {X})
    have hS₁_sub : S₁ ⊆ W.mkQ ⁻¹' {Y} := by
      rintro _ ⟨v, ⟨_, hvX⟩, rfl⟩
      change W.mkQ (v + u) = Y
      rw [map_add, show W.mkQ v = X from hvX, hu, ← add_assoc, add_self_zmod_two, zero_add]
    have hnot_disj : ¬ Disjoint S₁ (T ∩ W.mkQ ⁻¹' {Y}) := fun hdisj ↦ by
      have hcard := Set.ncard_le_ncard
        (Set.union_subset hS₁_sub (Set.inter_subset_right : T ∩ W.mkQ ⁻¹' {Y} ⊆ _))
        (Set.toFinite _)
      rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
        Set.ncard_image_of_injective _ (add_left_injective u),
        ncard_mkQ_preimage_eq_four hW Y] at hcard
      omega
    obtain ⟨_, ⟨lam, ⟨hlamT, _⟩, rfl⟩, hmuT, _⟩ := Set.not_disjoint_iff.mp hnot_disj
    refine (mk_mem_affineDirectionSet_zmod_two_iff _).mpr ⟨lam, hlamT, lam + u, hmuT, ?_⟩
    rw [← add_assoc, add_self_zmod_two, zero_add]
  refine hno ⟨Projectivization.joinLine _ _,
    Projectivization.finrank_submodule_joinLine_eq_two_iff.mpr hxy, fun p hp ↦ ?_⟩
  rcases mem_joinLine_zmod_two hX hY hXY hp with rfl | rfl | rfl
  exacts [isCovered_of_coset_nonempty hWT hX hXT,
    isCovered_of_coset_nonempty hWT hY hYT, hcov_z]

/-- The set of projective directions `[X]` in `ℙ (ZMod 2) ((Fin 6 → ZMod 2) ⧸ W)` coming from
nonzero cosets of `W` that meet `T`. -/
def cosetDirectionSet (T : Set (Fin 6 → ZMod 2)) (W : Submodule (ZMod 2) (Fin 6 → ZMod 2)) :
    Set (ℙ (ZMod 2) ((Fin 6 → ZMod 2) ⧸ W)) :=
  {x | ∃ (X : (Fin 6 → ZMod 2) ⧸ W) (hX : X ≠ 0),
    Projectivization.mk (ZMod 2) X hX = x ∧ (T ∩ W.mkQ ⁻¹' {X}).Nonempty}

/-- Definitional unfolding of `cosetDirectionSet`. -/
theorem cosetDirectionSet_def (T : Set (Fin 6 → ZMod 2))
    (W : Submodule (ZMod 2) (Fin 6 → ZMod 2)) :
    cosetDirectionSet T W =
      {x | ∃ (X : (Fin 6 → ZMod 2) ⧸ W) (hX : X ≠ 0),
        Projectivization.mk (ZMod 2) X hX = x ∧ (T ∩ W.mkQ ⁻¹' {X}).Nonempty} := by
  rfl

/-- Membership criterion for `cosetDirectionSet`. -/
@[simp, grind =]
theorem mem_cosetDirectionSet_iff {T : Set (Fin 6 → ZMod 2)}
    {W : Submodule (ZMod 2) (Fin 6 → ZMod 2)}
    {x : ℙ (ZMod 2) ((Fin 6 → ZMod 2) ⧸ W)} :
    x ∈ cosetDirectionSet T W ↔
      ∃ (X : (Fin 6 → ZMod 2) ⧸ W) (hX : X ≠ 0),
        Projectivization.mk (ZMod 2) X hX = x ∧ (T ∩ W.mkQ ⁻¹' {X}).Nonempty := by
  rfl

/-- Representative membership criterion for `cosetDirectionSet`. -/
theorem mk_mem_cosetDirectionSet_iff {T : Set (Fin 6 → ZMod 2)}
    {W : Submodule (ZMod 2) (Fin 6 → ZMod 2)} {X : (Fin 6 → ZMod 2) ⧸ W} (hX : X ≠ 0) :
    Projectivization.mk (ZMod 2) X hX ∈ cosetDirectionSet T W ↔
      (T ∩ W.mkQ ⁻¹' {X}).Nonempty := by
  rw [mem_cosetDirectionSet_iff]
  refine ⟨fun ⟨Y, hY, hmk, hYT⟩ ↦ ?_, fun hXT ↦ ⟨X, hX, rfl, hXT⟩⟩
  rwa [(mk_eq_mk_iff_zmod_two hY hX).mp hmk] at hYT

/-- **Consequence (a)**: under no covered line, `cosetDirectionSet T W` is a cap in
`ℙ (ZMod 2) ((Fin 6 → ZMod 2) ⧸ W)` of size at most `8`. -/
theorem cap_ncard_le_eight (W : Submodule (ZMod 2) (Fin 6 → ZMod 2))
    (hW : Module.finrank (ZMod 2) W = 2) {T : Set (Fin 6 → ZMod 2)}
    (hWT : (W : Set (Fin 6 → ZMod 2)) ⊆ T)
    (hno : ¬ ∃ Lbar : Projectivization.Subspace (ZMod 2) ((Fin 6 → ZMod 2) ⧸ W),
      Module.finrank (ZMod 2) Lbar.submodule = 2 ∧ ∀ x ∈ Lbar, IsCovered T W x) :
    (cosetDirectionSet T W).ncard ≤ 8 := by
  classical
  let V4 := (Fin 6 → ZMod 2) ⧸ W
  by_cases hS : (cosetDirectionSet T W).Nonempty
  · obtain ⟨p, hpS⟩ := hS
    have _ : Finite V4 := Module.finite_of_finite (ZMod 2)
    have _ : Finite (ℙ (ZMod 2) V4) := inferInstance
    have hV4_dim : Module.finrank (ZMod 2) V4 = 4 := by
      have h := Submodule.finrank_quotient_add_finrank W
      rw [Module.finrank_fin_fun (ZMod 2), hW] at h
      change Module.finrank (ZMod 2) V4 + 2 = 6 at h; omega
    have _ : Finite (Projectivization.Subspace (ZMod 2) V4) :=
      Finite.of_injective
        (fun L : Projectivization.Subspace (ZMod 2) V4 ↦ (L : Set (ℙ (ZMod 2) V4)))
        SetLike.coe_injective
    let pen := (Set.toFinite (Projectivization.linePencil p)).toFinset
    have hpen_card : pen.card = 7 := by
      have hcard := Projectivization.ncard_linePencil p
      rw [Nat.card_zmod, hV4_dim, Set.ncard_eq_toFinset_card _ (Set.toFinite _)] at hcard
      rw [hcard]; decide
    let Sfin := (Set.toFinite (cosetDirectionSet T W \ {p})).toFinset
    let f : Projectivization.Subspace (ZMod 2) V4 → Finset (ℙ (ZMod 2) V4) :=
      fun L ↦ Sfin.filter (fun q ↦ q ∈ L)
    have hdisj : (pen : Set (Projectivization.Subspace (ZMod 2) V4)).PairwiseDisjoint f := by
      intro L₁ hL₁ L₂ hL₂ hne
      change Disjoint (f L₁) (f L₂); rw [Finset.disjoint_left]; intro q hq₁ hq₂
      rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hq₁ hq₂
      exact Set.disjoint_left.mp (Projectivization.linePencil_pairwiseDisjoint p
        ((Set.Finite.mem_toFinset _).mp hL₁) ((Set.Finite.mem_toFinset _).mp hL₂) hne)
        ⟨hq₁.2, hq₁.1.2⟩ ⟨hq₂.2, hq₂.1.2⟩
    have hbiUnion : pen.biUnion f = Sfin := by
      ext q; simp only [Finset.mem_biUnion, Finset.mem_filter, Set.Finite.mem_toFinset, pen, f,
        Sfin]
      refine ⟨fun ⟨_, _, hqS, _⟩ ↦ hqS, fun ⟨hqS, hqp⟩ ↦ ?_⟩
      have hmem : q ∈ Set.univ \ {p} := ⟨Set.mem_univ q, hqp⟩
      rw [← Projectivization.biUnion_linePencil_diff_singleton p, Set.mem_iUnion₂] at hmem
      obtain ⟨L, hLp, hqL, _⟩ := hmem
      exact ⟨L, hLp, ⟨hqS, hqp⟩, hqL⟩
    have heach : ∀ L ∈ pen, (f L).card ≤ 1 := fun L hL ↦ by
      have hLp : L ∈ Projectivization.linePencil p := (Set.Finite.mem_toFinset _).mp hL
      by_contra! htwo
      obtain ⟨q₁, hq₁, q₂, hq₂, hq12⟩ := Finset.one_lt_card.mp htwo
      rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hq₁ hq₂
      have hL3 : (L : Set (ℙ (ZMod 2) V4)).ncard = 3 := by
        rw [Projectivization.ncard_subspace_eq_qSum, Nat.card_zmod, hLp.2]; decide
      have hsub : ({p, q₁, q₂} : Set (ℙ (ZMod 2) V4)) ⊆ L := by
        rintro q (rfl | rfl | rfl); exacts [hLp.1, hq₁.2, hq₂.2]
      have hnotmem : p ∉ ({q₁, q₂} : Set (ℙ (ZMod 2) V4)) := by
        rintro (rfl | rfl); exacts [hq₁.1.2 rfl, hq₂.1.2 rfl]
      have h3 : ({p, q₁, q₂} : Set (ℙ (ZMod 2) V4)).ncard = 3 := by
        rw [Set.ncard_insert_of_notMem hnotmem, Set.ncard_pair hq12]
      have hLeq : (L : Set (ℙ (ZMod 2) V4)) = {p, q₁, q₂} :=
        (Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.toFinite _)).symm
      refine hno ⟨L, hLp.2, fun q hqL ↦ ?_⟩
      have hqS : q ∈ cosetDirectionSet T W := by
        rw [← SetLike.mem_coe, hLeq] at hqL
        rcases hqL with rfl | rfl | rfl; exacts [hpS, hq₁.1.1, hq₂.1.1]
      obtain ⟨X, hX, rfl, hXT⟩ := mem_cosetDirectionSet_iff.mp hqS
      exact isCovered_of_coset_nonempty hWT hX hXT
    have hdiff_le : Sfin.card ≤ 7 := by
      rw [← hbiUnion, Finset.card_biUnion hdisj]
      calc ∑ L ∈ pen, (f L).card ≤ ∑ _L ∈ pen, 1 := Finset.sum_le_sum heach
        _ = 7 := by simp [hpen_card]
    have hS_eq : (cosetDirectionSet T W).ncard = Sfin.card + 1 := by
      rw [← Set.ncard_eq_toFinset_card _ (Set.toFinite _),
        Set.ncard_sdiff (Set.singleton_subset_iff.mpr hpS), Set.ncard_singleton]
      have hpos : 0 < (cosetDirectionSet T W).ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨p, hpS⟩
      omega
    omega
  · rw [Set.not_nonempty_iff_eq_empty.mp hS, Set.ncard_empty]; omega

private lemma activeCosets_summary (W : Submodule (ZMod 2) (Fin 6 → ZMod 2))
    (hW : Module.finrank (ZMod 2) W = 2) {T : Set (Fin 6 → ZMod 2)}
    (hWT : (W : Set (Fin 6 → ZMod 2)) ⊆ T) (hT : T.ncard = 16) :
    let _ : Fintype ((Fin 6 → ZMod 2) ⧸ W) := Fintype.ofFinite _
    ∃ A : Finset ((Fin 6 → ZMod 2) ⧸ W),
      (∀ Y, Y ∈ A ↔ Y ≠ 0 ∧ (T ∩ W.mkQ ⁻¹' {Y}).Nonempty) ∧
      A.card = (cosetDirectionSet T W).ncard ∧
      ∑ Y ∈ A, (T ∩ W.mkQ ⁻¹' {Y}).ncard = 12 := by
  classical
  let V4 := (Fin 6 → ZMod 2) ⧸ W
  have _ : Finite V4 := Module.finite_of_finite (ZMod 2)
  let _ : Fintype V4 := Fintype.ofFinite V4
  let nX : V4 → ℕ := fun Y ↦ (T ∩ W.mkQ ⁻¹' {Y}).ncard
  let A : Finset V4 := (Finset.univ.erase (0 : V4)).filter (fun Y ↦ 0 < nX Y)
  have hA_mem : ∀ Y, Y ∈ A ↔ Y ≠ 0 ∧ (T ∩ W.mkQ ⁻¹' {Y}).Nonempty := fun Y ↦ by
    simp only [A, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, ne_eq]
    exact and_congr_right fun _ ↦ Set.ncard_pos (Set.toFinite _)
  have hA_card : A.card = (cosetDirectionSet T W).ncard := by
    rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
    refine Finset.card_bij (fun Y hY ↦ Projectivization.mk (ZMod 2) Y ((hA_mem Y).mp hY).1)
      (fun Y hY ↦ (Set.Finite.mem_toFinset _).mpr
        ((mk_mem_cosetDirectionSet_iff _).mpr ((hA_mem Y).mp hY).2))
      (fun _ _ _ _ hmk ↦ (mk_eq_mk_iff_zmod_two _ _).mp hmk) (fun x hx ↦ ?_)
    obtain ⟨Y, hY, rfl, hYT⟩ := mem_cosetDirectionSet_iff.mp ((Set.Finite.mem_toFinset _).mp hx)
    exact ⟨Y, (hA_mem Y).mpr ⟨hY, hYT⟩, rfl⟩
  have hfib : (T.toFinset).card = ∑ X : V4, (T.toFinset.filter (fun v ↦ W.mkQ v = X)).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ ↦ Finset.mem_univ _)
  have hcard_eq : ∀ X : V4, (T.toFinset.filter (fun v ↦ W.mkQ v = X)).card = nX X := fun X ↦ by
    dsimp only [nX]; rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
    congr 1; ext v
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_inter_iff,
      Set.mem_preimage, Set.mem_singleton_iff, Set.mem_toFinset]
  have hzero : nX 0 = 4 := by
    have heq : T ∩ W.mkQ ⁻¹' {(0 : V4)} = W.mkQ ⁻¹' {(0 : V4)} :=
      Set.inter_eq_right.mpr fun v hv ↦ hWT ((mkQ_eq_zero_iff W v).mp hv)
    dsimp only [nX]; rw [heq, ncard_mkQ_preimage_eq_four hW 0]
  have hrest : ∑ Y ∈ (Finset.univ.erase (0 : V4)) \ A, nX Y = 0 :=
    Finset.sum_eq_zero fun Y hY ↦ by
      simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true, A,
        Finset.mem_filter, not_and, not_lt, Nat.le_zero] at hY
      exact hY.2 hY.1
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset V4) nX (Finset.mem_univ (0 : V4))
  have hsdiff := Finset.sum_sdiff (s₁ := A) (Finset.filter_subset _ _) (f := nX)
  rw [hrest, zero_add] at hsdiff
  simp_rw [hcard_eq] at hfib
  rw [← Set.ncard_eq_toFinset_card' T, hT, ← hsplit, ← hsdiff, hzero] at hfib
  have h12 : ∑ Y ∈ A, nX Y = 12 := by omega
  exact ⟨A, hA_mem, hA_card, h12⟩

/-- **Consequence (b)**: under no covered line, every nonzero coset of `W` meets `T` in at most
`2` points. -/
theorem coset_ncard_le_two (W : Submodule (ZMod 2) (Fin 6 → ZMod 2))
    (hW : Module.finrank (ZMod 2) W = 2) {T : Set (Fin 6 → ZMod 2)}
    (hWT : (W : Set (Fin 6 → ZMod 2)) ⊆ T) (hT : T.ncard = 16)
    (hno : ¬ ∃ Lbar : Projectivization.Subspace (ZMod 2) ((Fin 6 → ZMod 2) ⧸ W),
      Module.finrank (ZMod 2) Lbar.submodule = 2 ∧ ∀ x ∈ Lbar, IsCovered T W x)
    {X : (Fin 6 → ZMod 2) ⧸ W} (hX : X ≠ 0) :
    (T ∩ W.mkQ ⁻¹' {X}).ncard ≤ 2 := by
  classical
  let V4 := (Fin 6 → ZMod 2) ⧸ W
  have _ : Finite V4 := Module.finite_of_finite (ZMod 2)
  let _ : Fintype V4 := Fintype.ofFinite V4
  let nX : V4 → ℕ := fun Y ↦ (T ∩ W.mkQ ⁻¹' {Y}).ncard
  have hle4 : ∀ Y : V4, nX Y ≤ 4 := fun Y ↦
    (Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _)).trans
      (ncard_mkQ_preimage_eq_four hW Y).le
  obtain ⟨A, hA_mem, hA_card, hsum12⟩ := activeCosets_summary W hW hWT hT
  have hA_le8 : A.card ≤ 8 := hA_card ▸ cap_ncard_le_eight W hW hWT hno
  have hA_ge3 : 3 ≤ A.card := by
    have hle : ∑ Y ∈ A, nX Y ≤ ∑ _Y ∈ A, 4 := Finset.sum_le_sum fun Y _ ↦ hle4 Y
    rw [Finset.sum_const, smul_eq_mul] at hle; dsimp only [nX] at hle; omega
  by_contra! hgt
  change 2 < nX X at hgt
  have hXA : X ∈ A := (hA_mem X).mpr ⟨hX, (Set.ncard_pos (Set.toFinite _)).mp (by
    dsimp only [nX] at hgt; omega)⟩
  have hpair : ∀ Y ∈ A.erase X, 0 < nX Y ∧ nX X + nX Y ≤ 4 := fun Y hY ↦ by
    obtain ⟨hYX, hYA⟩ := Finset.mem_erase.mp hY
    obtain ⟨hY0, hYT⟩ := (hA_mem Y).mp hYA
    exact ⟨(Set.ncard_pos (Set.toFinite _)).mpr hYT,
      ncard_coset_add_le_four_of_no_covered_line W hW hWT hno hX hY0 hYX.symm
        ((hA_mem X).mp hXA).2 hYT⟩
  obtain ⟨Y₀, hY₀⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hXA]; omega :
    0 < (A.erase X).card)
  have hY₀_pair := hpair Y₀ hY₀
  have hsum1 : ∑ Y ∈ A.erase X, nX Y = (A.erase X).card := by
    calc ∑ Y ∈ A.erase X, nX Y = ∑ _Y ∈ A.erase X, 1 :=
          Finset.sum_congr rfl fun Y hY ↦ by have h := hpair Y hY; dsimp only [nX] at *; omega
      _ = (A.erase X).card := by simp
  have hsum_erase := Finset.add_sum_erase A nX hXA
  have herase_card : (A.erase X).card = A.card - 1 := Finset.card_erase_of_mem hXA
  dsimp only [nX] at *; omega

/-- **Consequence (c)**: under no covered line, `s := (cosetDirectionSet T W).ncard` satisfies
`6 ≤ s ≤ 8`, and the number `κ` of `2`-point nonzero cosets equals `12 - s`. -/
theorem six_le_s_le_eight (W : Submodule (ZMod 2) (Fin 6 → ZMod 2))
    (hW : Module.finrank (ZMod 2) W = 2) {T : Set (Fin 6 → ZMod 2)}
    (hWT : (W : Set (Fin 6 → ZMod 2)) ⊆ T) (hT : T.ncard = 16)
    (hno : ¬ ∃ Lbar : Projectivization.Subspace (ZMod 2) ((Fin 6 → ZMod 2) ⧸ W),
      Module.finrank (ZMod 2) Lbar.submodule = 2 ∧ ∀ x ∈ Lbar, IsCovered T W x) :
    6 ≤ (cosetDirectionSet T W).ncard ∧ (cosetDirectionSet T W).ncard ≤ 8 ∧
      {X : (Fin 6 → ZMod 2) ⧸ W | X ≠ 0 ∧ (T ∩ W.mkQ ⁻¹' {X}).ncard = 2}.ncard =
        12 - (cosetDirectionSet T W).ncard := by
  classical
  let V4 := (Fin 6 → ZMod 2) ⧸ W
  have _ : Finite V4 := Module.finite_of_finite (ZMod 2)
  let _ : Fintype V4 := Fintype.ofFinite V4
  let nX : V4 → ℕ := fun Y ↦ (T ∩ W.mkQ ⁻¹' {Y}).ncard
  obtain ⟨A, hA_mem, hA_card, hsum12⟩ := activeCosets_summary W hW hWT hT
  let A₂ : Finset V4 := A.filter (fun Y ↦ nX Y = 2)
  let A₁ : Finset V4 := A.filter (fun Y ↦ nX Y = 1)
  have hdisj : Disjoint A₂ A₁ := Finset.disjoint_left.mpr fun Y h2 h1 ↦ by
    have e2 := (Finset.mem_filter.mp h2).2; have e1 := (Finset.mem_filter.mp h1).2; omega
  have hunion : A₂ ∪ A₁ = A := by
    ext Y; simp only [Finset.mem_union, Finset.mem_filter, A₂, A₁]
    refine ⟨by rintro (⟨hY, _⟩ | ⟨hY, _⟩) <;> exact hY, fun hY ↦ ?_⟩
    obtain ⟨hY0, hYT⟩ := (hA_mem Y).mp hY
    have hpos : 0 < nX Y := (Set.ncard_pos (Set.toFinite _)).mpr hYT
    have hle2 : nX Y ≤ 2 := coset_ncard_le_two W hW hWT hT hno hY0
    rcases (by dsimp only [nX] at hpos hle2 ⊢; omega : nX Y = 2 ∨ nX Y = 1) with h2 | h1
    exacts [Or.inl ⟨hY, h2⟩, Or.inr ⟨hY, h1⟩]
  have hcard_union : A₂.card + A₁.card = A.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hsum_split : ∑ Y ∈ A, nX Y = 2 * A₂.card + A₁.card := by
    rw [← hunion, Finset.sum_union hdisj,
      Finset.sum_congr rfl fun Y hY ↦ (Finset.mem_filter.mp hY).2,
      Finset.sum_congr rfl fun Y hY ↦ (Finset.mem_filter.mp hY).2,
      Finset.sum_const, smul_eq_mul, mul_comm, Finset.sum_const, smul_eq_mul, mul_one]
  have hA2_eq : A₂.card = {X : V4 | X ≠ 0 ∧ (T ∩ W.mkQ ⁻¹' {X}).ncard = 2}.ncard := by
    rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
    congr 1; ext Y
    simp only [A₂, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, hA_mem]
    exact ⟨fun ⟨⟨hY0, _⟩, hY2⟩ ↦ ⟨hY0, hY2⟩,
      fun ⟨hY0, hY2⟩ ↦ ⟨⟨hY0, (Set.ncard_pos (Set.toFinite _)).mp (by omega)⟩, hY2⟩⟩
  have hs_le8 : (cosetDirectionSet T W).ncard ≤ 8 := cap_ncard_le_eight W hW hWT hno
  dsimp only [nX] at hsum_split
  exact ⟨by omega, hs_le8, by rw [← hA2_eq, ← hA_card]; omega⟩

end StepTwo

/-! ### 3. Step 3: Common Direction on $\ell$ and Quotient to $\mathrm{AG}(5, 2)$ -/

section StepThree

private lemma card_crossSums_eq_four {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [DecidableEq V] {a₁ a₂ b₁ b₂ : V}
    (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂) (hneq : b₁ + b₂ ≠ a₁ + a₂) :
    ({a₁ + b₁, a₁ + b₂, a₂ + b₁, a₂ + b₂} : Finset V).card = 4 := by
  have hc1 : a₁ + b₁ ≠ a₂ + b₂ := fun h ↦ hneq <| add_eq_zero_iff_eq_zmod_two.mp
    (by rw [show (b₁ + b₂) + (a₁ + a₂) = (a₁ + b₁) + (a₂ + b₂) by abel,
      add_eq_zero_iff_eq_zmod_two.mpr h])
  have hc2 : a₁ + b₂ ≠ a₂ + b₁ := fun h ↦ hneq <| add_eq_zero_iff_eq_zmod_two.mp
    (by rw [show (b₁ + b₂) + (a₁ + a₂) = (a₁ + b₂) + (a₂ + b₁) by abel,
      add_eq_zero_iff_eq_zmod_two.mpr h])
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_singleton]
  · simp only [Finset.mem_singleton]; exact fun h ↦ hb (add_left_cancel h)
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hc2, fun h ↦ ha (add_right_cancel h)⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h ↦ hb (add_left_cancel h), fun h ↦ ha (add_right_cancel h), hc1⟩

/-- **Theorem `thm:dir16`, Step 3a (common direction)**: under no covered line, there is a nonzero
`p ∈ W` such that every `2`-point nonzero coset `{λ₁, λ₂}` satisfies `λ₁ + λ₂ = p`. -/
theorem exists_common_direction_of_no_covered_line
    (W : Submodule (ZMod 2) (Fin 6 → ZMod 2)) (hW : Module.finrank (ZMod 2) W = 2)
    {T : Set (Fin 6 → ZMod 2)} (hWT : (W : Set (Fin 6 → ZMod 2)) ⊆ T) (hT : T.ncard = 16)
    (hno : ¬ ∃ Lbar : Projectivization.Subspace (ZMod 2) ((Fin 6 → ZMod 2) ⧸ W),
      Module.finrank (ZMod 2) Lbar.submodule = 2 ∧ ∀ x ∈ Lbar, IsCovered T W x) :
    ∃ p ∈ W, p ≠ 0 ∧
      ∀ X : (Fin 6 → ZMod 2) ⧸ W, X ≠ 0 → (T ∩ W.mkQ ⁻¹' {X}).ncard = 2 →
        ∀ lam₁ ∈ T ∩ W.mkQ ⁻¹' {X}, ∀ lam₂ ∈ T ∩ W.mkQ ⁻¹' {X}, lam₁ ≠ lam₂ →
          lam₁ + lam₂ = p := by
  classical
  let V4 := (Fin 6 → ZMod 2) ⧸ W
  obtain ⟨hs6, hs8, hκ⟩ := six_le_s_le_eight W hW hWT hT hno
  let Kset : Set V4 := {X : V4 | X ≠ 0 ∧ (T ∩ W.mkQ ⁻¹' {X}).ncard = 2}
  have hKpos : 0 < Kset.ncard := by change Kset.ncard = _ at hκ; omega
  obtain ⟨X₀, hX₀, hX₀2⟩ := (Set.ncard_pos (Set.toFinite Kset)).mp hKpos
  obtain ⟨a₁, a₂, ha12, ha₁_mem, ha₂_mem, hmemX₀⟩ := exists_pair_of_ncard_eq_two hX₀2
  let p : Fin 6 → ZMod 2 := a₁ + a₂
  have hpW : p ∈ W := by
    rw [← mkQ_eq_zero_iff W, map_add, show W.mkQ a₁ = X₀ from ha₁_mem.2,
      show W.mkQ a₂ = X₀ from ha₂_mem.2, add_self_zmod_two]
  refine ⟨p, hpW, add_ne_zero_zmod_two ha12, fun X hX hX2 b₁ hb₁ b₂ hb₂ hb12 ↦ ?_⟩
  by_cases hXX₀ : X = X₀
  · subst hXX₀
    rcases hmemX₀ b₁ hb₁ with hb1 | hb1 <;> rcases hmemX₀ b₂ hb₂ with hb2 | hb2
    · exact absurd (hb1.trans hb2.symm) hb12
    · rw [hb1, hb2]
    · rw [hb1, hb2, add_comm]
    · exact absurd (hb1.trans hb2.symm) hb12
  · by_contra hneq
    have hX0X : X₀ + X ≠ 0 := add_ne_zero_zmod_two (Ne.symm hXX₀)
    have hx0x : Projectivization.mk (ZMod 2) X₀ hX₀ ≠ Projectivization.mk (ZMod 2) X hX :=
      fun h ↦ hXX₀ ((mk_eq_mk_iff_zmod_two hX₀ hX).mp h).symm
    have hcov_z : IsCovered T W (Projectivization.mk (ZMod 2) (X₀ + X) hX0X) := by
      rw [isCovered_mk_iff hX0X]
      intro u hu
      let S₄ : Finset (Fin 6 → ZMod 2) := {a₁ + b₁, a₁ + b₂, a₂ + b₁, a₂ + b₂}
      have hS₄_card : S₄.card = 4 := card_crossSums_eq_four ha12 hb12 hneq
      let Cfin : Finset (Fin 6 → ZMod 2) := (Set.toFinite (W.mkQ ⁻¹' {X₀ + X})).toFinset
      have hCfin_card : Cfin.card = 4 := by
        rw [← Set.ncard_eq_toFinset_card _ (Set.toFinite _)]; exact ncard_mkQ_preimage_eq_four hW _
      have hS₄_sub : S₄ ⊆ Cfin := fun w hw ↦ by
        rw [Set.Finite.mem_toFinset]; change W.mkQ w = X₀ + X
        simp only [S₄, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl | rfl <;>
          simp only [map_add, show W.mkQ a₁ = X₀ from ha₁_mem.2,
            show W.mkQ a₂ = X₀ from ha₂_mem.2, show W.mkQ b₁ = X from hb₁.2,
            show W.mkQ b₂ = X from hb₂.2]
      have huS₄ : u ∈ S₄ :=
        (Finset.eq_of_subset_of_card_le hS₄_sub (by omega)) ▸ (Set.Finite.mem_toFinset _).mpr hu
      simp only [S₄, Finset.mem_insert, Finset.mem_singleton] at huS₄
      rcases huS₄ with rfl | rfl | rfl | rfl
      exacts [(mk_mem_affineDirectionSet_zmod_two_iff _).mpr ⟨a₁, ha₁_mem.1, b₁, hb₁.1, rfl⟩,
        (mk_mem_affineDirectionSet_zmod_two_iff _).mpr ⟨a₁, ha₁_mem.1, b₂, hb₂.1, rfl⟩,
        (mk_mem_affineDirectionSet_zmod_two_iff _).mpr ⟨a₂, ha₂_mem.1, b₁, hb₁.1, rfl⟩,
        (mk_mem_affineDirectionSet_zmod_two_iff _).mpr ⟨a₂, ha₂_mem.1, b₂, hb₂.1, rfl⟩]
    refine hno ⟨Projectivization.joinLine _ _,
      Projectivization.finrank_submodule_joinLine_eq_two_iff.mpr hx0x, fun q hq ↦ ?_⟩
    rcases mem_joinLine_zmod_two hX₀ hX (Ne.symm hXX₀) hq with rfl | rfl | rfl
    exacts [isCovered_of_coset_nonempty hWT hX₀ ⟨a₁, ha₁_mem⟩,
      isCovered_of_coset_nonempty hWT hX ⟨b₁, hb₁⟩, hcov_z]

/-- **Theorem `thm:dir16`, Step 3b (quotient to $\mathrm{AG}(5, 2)$)**: under no covered line,
quotienting by the common direction `p ∈ W` gives `π : (Fin 6 → ZMod 2) →ₗ[ZMod 2] (Fin 5 → ZMod 2)`
and sets `B ⊆ E` with `6 ≤ B.ncard ≤ 8` and `B.ncard + E.ncard = 16`. -/
theorem exists_quotient_BE_of_no_covered_line
    (W : Submodule (ZMod 2) (Fin 6 → ZMod 2)) (hW : Module.finrank (ZMod 2) W = 2)
    {T : Set (Fin 6 → ZMod 2)} (hWT : (W : Set (Fin 6 → ZMod 2)) ⊆ T) (hT : T.ncard = 16)
    (hno : ¬ ∃ Lbar : Projectivization.Subspace (ZMod 2) ((Fin 6 → ZMod 2) ⧸ W),
      Module.finrank (ZMod 2) Lbar.submodule = 2 ∧ ∀ x ∈ Lbar, IsCovered T W x) :
    ∃ (p : Fin 6 → ZMod 2) (π : (Fin 6 → ZMod 2) →ₗ[ZMod 2] (Fin 5 → ZMod 2))
      (B E : Set (Fin 5 → ZMod 2)),
      p ∈ W ∧ p ≠ 0 ∧ LinearMap.ker π = ZMod 2 ∙ p ∧ Function.Surjective π ∧
      B = {y | ∃ x, π x = y ∧ x ∈ T ∧ x + p ∈ T} ∧
      E = {y | ∃ x ∈ T, π x = y} ∧
      B ⊆ E ∧ 6 ≤ B.ncard ∧ B.ncard ≤ 8 ∧ B.ncard + E.ncard = 16 := by
  classical
  obtain ⟨p, hpW, hp0, hp_common⟩ :=
    exists_common_direction_of_no_covered_line W hW hWT hT hno
  let P : Submodule (ZMod 2) (Fin 6 → ZMod 2) := ZMod 2 ∙ p
  have hPdim : Module.finrank (ZMod 2) P = 1 := finrank_span_singleton hp0
  let Q5 := (Fin 6 → ZMod 2) ⧸ P
  have hQ5dim : Module.finrank (ZMod 2) Q5 = 5 := by
    have h := Submodule.finrank_quotient_add_finrank P
    rw [Module.finrank_fin_fun (ZMod 2), hPdim] at h
    change Module.finrank (ZMod 2) Q5 + 1 = 6 at h; omega
  let b : Module.Basis (Fin 5) (ZMod 2) Q5 :=
    (Module.finBasis (ZMod 2) Q5).reindex (finCongr hQ5dim)
  let π : (Fin 6 → ZMod 2) →ₗ[ZMod 2] (Fin 5 → ZMod 2) := b.equivFun.toLinearMap.comp P.mkQ
  have hsurj : Function.Surjective π := b.equivFun.surjective.comp (Submodule.mkQ_surjective P)
  have hker : LinearMap.ker π = P := by
    rw [LinearMap.ker_comp, LinearEquiv.ker, Submodule.comap_bot, Submodule.ker_mkQ]
  have hπp : π p = 0 := LinearMap.mem_ker.mp (hker ▸ Submodule.mem_span_singleton_self p)
  let B : Set (Fin 5 → ZMod 2) := {y | ∃ x, π x = y ∧ x ∈ T ∧ x + p ∈ T}
  let E : Set (Fin 5 → ZMod 2) := {y | ∃ x ∈ T, π x = y}
  have hBE : B ⊆ E := fun _ ⟨x, hxy, hxT, _⟩ ↦ ⟨x, hxT, hxy⟩
  have hker_iff : ∀ x₁ x₂, π x₁ = π x₂ ↔ x₁ = x₂ ∨ x₁ = x₂ + p := fun x₁ x₂ ↦ by
    have hmem : π x₁ = π x₂ ↔ x₁ + x₂ ∈ P := by
      rw [← hker, LinearMap.mem_ker, map_add, add_eq_zero_iff_eq_zmod_two]
    rw [hmem, mem_span_singleton_zmod_two_iff, add_eq_zero_iff_eq_zmod_two]
    refine ⟨?_, ?_⟩
    · rintro (rfl | h); exacts [Or.inl rfl,
        Or.inr (by rw [← h, add_comm x₁ x₂, ← add_assoc, add_self_zmod_two, zero_add])]
    · rintro (rfl | rfl); exacts [Or.inl rfl,
        Or.inr (by rw [add_comm (x₂ + p) x₂, ← add_assoc, add_self_zmod_two, zero_add])]
  have hsum16 : B.ncard + E.ncard = 16 := by
    let T₀ := T.toFinset
    let Efin := T₀.image π
    let Bfin := (Set.toFinite B).toFinset
    have hE_eq : Efin = (Set.toFinite E).toFinset := by
      ext y; simp [Efin, T₀, E, Set.mem_toFinset]
    have hfib : T₀.card = ∑ y ∈ Efin, (T₀.filter (fun x ↦ π x = y)).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ hx ↦ Finset.mem_image_of_mem π hx)
    have hfiber : ∀ y ∈ Efin, (T₀.filter (fun x ↦ π x = y)).card =
        1 + if y ∈ Bfin then 1 else 0 := fun y hy ↦ by
      obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.mp hy
      have hx₀T : x₀ ∈ T := Set.mem_toFinset.mp hx₀
      have hxp_ne : x₀ ≠ x₀ + p := fun h ↦ hp0 (add_eq_left.mp h.symm)
      by_cases hB : π x₀ ∈ Bfin
      · have hx₀pT : x₀ + p ∈ T := by
          obtain ⟨x₁, hx₁, hx₁T, hx₁pT⟩ := (Set.Finite.mem_toFinset _).mp hB
          rcases (hker_iff x₁ x₀).mp hx₁ with rfl | rfl
          · exact hx₁pT
          · simpa [add_assoc, add_self_zmod_two] using hx₁T
        have heq : T₀.filter (fun x ↦ π x = π x₀) = {x₀, x₀ + p} := by
          ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, T₀,
            Set.mem_toFinset]
          exact ⟨fun ⟨_, hz⟩ ↦ (hker_iff z x₀).mp hz, by
            rintro (rfl | rfl); exacts [⟨hx₀T, rfl⟩, ⟨hx₀pT, by rw [map_add, hπp, add_zero]⟩]⟩
        rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hB hn), heq, Finset.card_pair hxp_ne]
      · have hx₀pT : x₀ + p ∉ T := fun h ↦ hB ((Set.Finite.mem_toFinset _).mpr ⟨x₀, rfl, hx₀T, h⟩)
        have heq : T₀.filter (fun x ↦ π x = π x₀) = {x₀} := by
          ext z; simp only [Finset.mem_filter, Finset.mem_singleton, T₀, Set.mem_toFinset]
          refine ⟨fun ⟨hzT, hz⟩ ↦ ?_, by rintro rfl; exact ⟨hx₀T, rfl⟩⟩
          rcases (hker_iff z x₀).mp hz with rfl | rfl
          · rfl
          · exact absurd hzT hx₀pT
        rw [ite_eq_right_iff.mpr (fun hy ↦ absurd hy hB), heq, Finset.card_singleton]
    have hsum_all : T₀.card = Efin.card + (Efin ∩ Bfin).card := by
      rw [hfib, Finset.sum_congr rfl hfiber, Finset.sum_add_distrib, Finset.sum_const,
        smul_eq_mul, mul_one, Finset.sum_ite_mem, Finset.sum_const, smul_eq_mul, mul_one]
    have hBsub : Bfin ⊆ Efin := fun y hy ↦ by
      rw [hE_eq, Set.Finite.mem_toFinset]; exact hBE ((Set.Finite.mem_toFinset _).mp hy)
    rw [Finset.inter_eq_right.mpr hBsub, hE_eq, ← Set.ncard_eq_toFinset_card E (Set.toFinite E),
      ← Set.ncard_eq_toFinset_card B (Set.toFinite B), ← Set.ncard_eq_toFinset_card' T, hT]
      at hsum_all
    omega
  let BW : Set (Fin 5 → ZMod 2) := π '' (W : Set (Fin 6 → ZMod 2))
  have hBW_sub : BW ⊆ B := by
    rintro y ⟨w, hwW, rfl⟩; exact ⟨w, rfl, hWT hwW, hWT (W.add_mem hwW hpW)⟩
  have hBW_card : BW.ncard = 2 := by
    let g : W →ₗ[ZMod 2] (Fin 5 → ZMod 2) := π.comp W.subtype
    let pW : W := ⟨p, hpW⟩
    have hpW0 : pW ≠ 0 := fun h ↦ hp0 (congrArg Subtype.val h)
    have hker_g : LinearMap.ker g = ZMod 2 ∙ pW := by
      ext ⟨w, hw⟩
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype, ← LinearMap.mem_ker,
        hker, mem_span_singleton_zmod_two_iff, mem_span_singleton_zmod_two_iff]
      simp [pW, Subtype.ext_iff]
    have hrg_dim : Module.finrank (ZMod 2) (LinearMap.range g) = 1 := by
      have hr := LinearMap.finrank_range_add_finrank_ker g
      rw [hker_g, finrank_span_singleton hpW0, hW] at hr; omega
    have _ : Finite (LinearMap.range g) := Module.finite_of_finite (ZMod 2)
    have hBW_rg : BW = (LinearMap.range g : Set (Fin 5 → ZMod 2)) := by
      ext y; simp [BW, g]
    rw [hBW_rg, ← Nat.card_coe_set_eq]; change Nat.card (LinearMap.range g) = 2
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2) (V := LinearMap.range g), Nat.card_zmod,
      hrg_dim, pow_one]
  have hpair_eq : ∀ x, x ∈ T → x + p ∈ T → W.mkQ x ≠ 0 →
      T ∩ W.mkQ ⁻¹' {W.mkQ x} = {x, x + p} := fun x hxT hxpT hx0 ↦ by
    have hxp_ne : x ≠ x + p := fun h ↦ hp0 (add_eq_left.mp h.symm)
    have hsub : {x, x + p} ⊆ T ∩ W.mkQ ⁻¹' {W.mkQ x} := by
      rintro z (rfl | rfl)
      exacts [⟨hxT, rfl⟩, ⟨hxpT, by rw [Set.mem_preimage, Set.mem_singleton_iff, map_add,
        (mkQ_eq_zero_iff W p).mpr hpW, add_zero]⟩]
    exact (Set.eq_of_subset_of_ncard_le hsub
      (by rw [Set.ncard_pair hxp_ne]; exact coset_ncard_le_two W hW hWT hT hno hx0)
      (Set.toFinite _)).symm
  let V4 := (Fin 6 → ZMod 2) ⧸ W
  let Kset : Set V4 := {X : V4 | X ≠ 0 ∧ (T ∩ W.mkQ ⁻¹' {X}).ncard = 2}
  let q5 : Q5 →ₗ[ZMod 2] V4 :=
    P.liftQ W.mkQ (by rw [Submodule.ker_mkQ, Submodule.span_singleton_le_iff_mem]; exact hpW)
  let Φ : (Fin 5 → ZMod 2) → V4 := fun y ↦ q5 (b.equivFun.symm y)
  have hΦ_mkQ : ∀ x, Φ (π x) = W.mkQ x := fun x ↦ by
    dsimp only [Φ, π, q5]
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, b.equivFun.symm_apply_apply]
    rfl
  have hΦ_img : Φ '' (B \ BW) = Kset := by
    ext X; simp only [Set.mem_image, Set.mem_sdiff, Set.mem_ofPred_eq, Kset]
    refine ⟨?_, fun ⟨hX0, hX2⟩ ↦ ?_⟩
    · rintro ⟨y, ⟨⟨x, rfl, hxT, hxpT⟩, hyBW⟩, rfl⟩
      have hx0 : W.mkQ x ≠ 0 := fun h ↦ hyBW ⟨x, (mkQ_eq_zero_iff W x).mp h, rfl⟩
      have hxp_ne : x ≠ x + p := fun h ↦ hp0 (add_eq_left.mp h.symm)
      rw [hΦ_mkQ x, hpair_eq x hxT hxpT hx0, Set.ncard_pair hxp_ne]
      exact ⟨hx0, rfl⟩
    · obtain ⟨μ₁, μ₂, hμ12, hμ₁, hμ₂, _⟩ := exists_pair_of_ncard_eq_two hX2
      have hμ2_eq : μ₂ = μ₁ + p := by
        rw [← hp_common X hX0 hX2 μ₁ hμ₁ μ₂ hμ₂ hμ12, ← add_assoc, add_self_zmod_two, zero_add]
      refine ⟨π μ₁, ⟨⟨μ₁, rfl, hμ₁.1, hμ2_eq ▸ hμ₂.1⟩, ?_⟩, (hΦ_mkQ μ₁).trans hμ₁.2⟩
      rintro ⟨w, hwW, hwπ⟩
      rcases (hker_iff w μ₁).mp hwπ with hw | hw
      · rw [hw] at hwW; exact hX0 (hμ₁.2.symm.trans ((mkQ_eq_zero_iff W μ₁).mpr hwW))
      · have hμ1W : μ₁ ∈ W := by
          have := W.add_mem hwW hpW
          rw [hw, add_assoc, add_self_zmod_two, add_zero] at this; exact this
        exact hX0 (hμ₁.2.symm.trans ((mkQ_eq_zero_iff W μ₁).mpr hμ1W))
  have hΦ_inj : Set.InjOn Φ (B \ BW) := by
    rintro y₁ ⟨⟨x₁, rfl, hx₁T, hx₁pT⟩, hy₁BW⟩ y₂ ⟨⟨x₂, rfl, hx₂T, hx₂pT⟩, _⟩ hΦeq
    rw [hΦ_mkQ x₁, hΦ_mkQ x₂] at hΦeq
    have hx₁0 : W.mkQ x₁ ≠ 0 := fun h ↦ hy₁BW ⟨x₁, (mkQ_eq_zero_iff W x₁).mp h, rfl⟩
    have hx₂_mem : x₂ ∈ T ∩ W.mkQ ⁻¹' {W.mkQ x₁} := ⟨hx₂T, hΦeq.symm⟩
    rw [hpair_eq x₁ hx₁T hx₁pT hx₁0, Set.mem_insert_iff, Set.mem_singleton_iff] at hx₂_mem
    rcases hx₂_mem with rfl | rfl
    · rfl
    · rw [map_add, hπp, add_zero]
  have hB_diff : (B \ BW).ncard = Kset.ncard := by rw [← hΦ_img, hΦ_inj.ncard_image]
  have hB_eq : B.ncard = Kset.ncard + 2 := by
    have hs := Set.ncard_sdiff hBW_sub (Set.toFinite BW)
    have hle : BW.ncard ≤ B.ncard := Set.ncard_le_ncard hBW_sub (Set.toFinite B)
    omega
  obtain ⟨hs6, hs8, hκ⟩ := six_le_s_le_eight W hW hWT hT hno
  change Kset.ncard = 12 - (cosetDirectionSet T W).ncard at hκ
  exact ⟨p, π, B, E, hpW, hp0, hker, hsurj, rfl, rfl, hBE, by omega, by omega, hsum16⟩

end StepThree

end Papers.arxiv_2607_22297

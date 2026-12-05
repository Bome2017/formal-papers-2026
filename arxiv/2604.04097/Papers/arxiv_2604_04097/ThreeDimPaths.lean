module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandro M. Roch, "Signotopes Induce Unique
   Sink Orientations on Grids", arXiv:2604.04097 (v1), https://arxiv.org/abs/2604.04097v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_04097.ThreeDimSlices
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

/-!
# Three Internally Disjoint Directed Paths in 3D Forbidden-Free USOs

This module formalizes the core and fiber directed path construction proving `HasHoltKleePaths`
for 3-dimensional unique sink orientations avoiding $\mathrm{DT}$, $\mathrm{NAC}_1$, and
$\mathrm{NAC}_2$ (`hasHoltKleePaths_dim_three`) from Section 3.1 (Theorem 5) of Sandro M. Roch,
*Signotopes Induce Unique
Sink Orientations on Grids* (`arXiv:2604.04097v1`).

## Main declarations

* `Papers.arxiv_2604_04097.hasHoltKleePaths_dim_three`: any 3D USO avoiding $\mathrm{DT}$,
  $\mathrm{NAC}_1$, and $\mathrm{NAC}_2$ satisfies the Holt–Klee path condition.

## Source correspondence

* Section 3.1, lines 351–353.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_04097

open Finset

private def mkPathLen1 {r : ℕ} {O : GridOrientation r} {S : Subgrid r} {s t : Fin r → ℕ}
    (hs : IsSourceIn O S s) (ht : IsSinkIn O S t) (h1 : O.arc s t) : DirPath O S s t where
  support := [s, t]
  nodup := by
    simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
      List.nodup_nil, and_true]
    exact fun (h : s = t) ↦ O.arc_asymm h1 (h ▸ h1)
  head? := rfl
  getLast? := rfl
  subset_verts v hv := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl; exacts [hs.1, ht.1]
  isChain := by simpa using h1

private def mkPathLen2 {r : ℕ} {O : GridOrientation r} {S : Subgrid r} {s v₁ t : Fin r → ℕ}
    (hs : IsSourceIn O S s) (ht : IsSinkIn O S t) (hv₁ : v₁ ∈ S.verts)
    (h1 : O.arc s v₁) (h2 : O.arc v₁ t) : DirPath O S s t where
  support := [s, v₁, t]
  nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨fun (h : s = v₁) ↦ O.arc_asymm h1 (h ▸ h1),
        fun (h : s = t) ↦ O.arc_asymm h1 (h ▸ h2)⟩,
      fun (h : v₁ = t) ↦ O.arc_asymm h2 (h ▸ h2)⟩
  head? := rfl
  getLast? := rfl
  subset_verts v hv := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl; exacts [hs.1, hv₁, ht.1]
  isChain := by simp [h1, h2]

private def mkPathLen3 {r : ℕ} {O : GridOrientation r} {S : Subgrid r} {s v₁ v₂ t : Fin r → ℕ}
    (hs : IsSourceIn O S s) (ht : IsSinkIn O S t) (hv₁ : v₁ ∈ S.verts) (hv₂ : v₂ ∈ S.verts)
    (h1 : O.arc s v₁) (h2 : O.arc v₁ v₂) (h3 : O.arc v₂ t) : DirPath O S s t where
  support := [s, v₁, v₂, t]
  nodup := by
    have hs_not := (isSourceIn_iff_forall_not_arc.mp hs).2
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨fun (h : s = v₁) ↦ hs_not s hs.1 (h ▸ h1),
        fun (h : s = v₂) ↦ hs_not v₁ hv₁ (h ▸ h2),
        fun (h : s = t) ↦ hs_not v₂ hv₂ (h ▸ h3)⟩,
      ⟨fun (h : v₁ = v₂) ↦ O.arc_asymm h2 (h ▸ h2),
        fun (h : v₁ = t) ↦ O.arc_asymm h2 (h ▸ h3)⟩,
      fun (h : v₂ = t) ↦ O.arc_asymm h3 (h ▸ h3)⟩
  head? := rfl
  getLast? := rfl
  subset_verts v hv := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl; exacts [hs.1, hv₁, hv₂, ht.1]
  isChain := by simp [h1, h2, h3]

private def mkPathLen4 {r : ℕ} {O : GridOrientation r} {S : Subgrid r} {s v₁ v₂ v₃ t : Fin r → ℕ}
    (hs : IsSourceIn O S s) (ht : IsSinkIn O S t)
    (hv₁ : v₁ ∈ S.verts) (hv₂ : v₂ ∈ S.verts) (hv₃ : v₃ ∈ S.verts)
    (h1 : O.arc s v₁) (h2 : O.arc v₁ v₂) (h3 : O.arc v₂ v₃) (h4 : O.arc v₃ t) :
    DirPath O S s t where
  support := [s, v₁, v₂, v₃, t]
  nodup := by
    have hs_not := (isSourceIn_iff_forall_not_arc.mp hs).2
    have ht_not := (isSinkIn_iff_forall_not_arc.mp ht).2
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨fun (h : s = v₁) ↦ hs_not s hs.1 (h ▸ h1),
        fun (h : s = v₂) ↦ hs_not v₁ hv₁ (h ▸ h2),
        fun (h : s = v₃) ↦ hs_not v₂ hv₂ (h ▸ h3),
        fun (h : s = t) ↦ hs_not v₃ hv₃ (h ▸ h4)⟩,
      ⟨fun (h : v₁ = v₂) ↦ O.arc_asymm h2 (h ▸ h2),
        fun (h : v₁ = v₃) ↦ O.arc_asymm h2 (h ▸ h3),
        fun (h : v₁ = t) ↦ ht_not v₂ hv₂ (h ▸ h2)⟩,
      ⟨fun (h : v₂ = v₃) ↦ O.arc_asymm h3 (h ▸ h3),
        fun (h : v₂ = t) ↦ ht_not v₃ hv₃ (h ▸ h3)⟩,
      fun (h : v₃ = t) ↦ O.arc_asymm h4 (h ▸ h4)⟩
  head? := rfl
  getLast? := rfl
  subset_verts v hv := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl; exacts [hs.1, hv₁, hv₂, hv₃, ht.1]
  isChain := by simp [h1, h2, h3, h4]

private lemma arc_fiber_step_b2 {O : GridOrientation 3} {S : Subgrid 3}
    (hUSO : IsUSO O S) (hAvoid : AvoidsThreeDimForbidden O S)
    {s t : Fin 3 → ℕ} (hs : IsSourceIn O S s) (ht : IsSinkIn O S t)
    {c : ℕ} (hc : c ∈ S.blocks 0) (hcs : c ≠ s 0) (h1 : s 1 = t 1) (h2 : s 2 ≠ t 2) :
    O.arc ![c, s 1, s 2] ![c, s 1, t 2] := by
  have hs_mem := Subgrid.mem_verts.mp hs.1; have ht_mem := Subgrid.mem_verts.mp ht.1
  let e := gridIsoSlice1 O S (s 1)
  have hle : slice1FullSubgrid S (s 1) ≤ S := slice1FullSubgrid_le (hs_mem 1)
  have hs_full : s ∈ (slice1FullSubgrid S (s 1)).verts := by
    rw [Subgrid.mem_verts]; intro i; fin_cases i
    exacts [hs_mem 0, by simp [slice1FullSubgrid_blocks_one], hs_mem 2]
  have ht_full : t ∈ (slice1FullSubgrid S (s 1)).verts := by
    rw [Subgrid.mem_verts]; intro i; fin_cases i
    exacts [ht_mem 0, by simp [slice1FullSubgrid_blocks_one, h1.symm], ht_mem 2]
  have hs2 : IsSourceIn (slice1Orientation O (s 1)) (slice1Subgrid S) ![s 0, s 2] :=
    (e.symm.isSourceIn_iff ⟨s, hs_full⟩).mp (hs.of_le hle hs_full)
  have ht2 : IsSinkIn (slice1Orientation O (s 1)) (slice1Subgrid S) ![t 0, t 2] :=
    (e.symm.isSinkIn_iff ⟨t, ht_full⟩).mp (ht.of_le hle ht_full)
  exact arc_row_of_not_containsOrientation_doubleTwist (isUSO_slice1 hUSO (hs_mem 1))
    (not_contains_dt_slice1 hAvoid (hs_mem 1)) le_rfl hs2 ht2 h2 hc hcs

private lemma exists_fiberDirPath_zero {O : GridOrientation 3} {S : Subgrid 3}
    (hUSO : IsUSO O S) (hAvoid : AvoidsThreeDimForbidden O S)
    {s t : Fin 3 → ℕ} (hs : IsSourceIn O S s) (ht : IsSinkIn O S t)
    {c : ℕ} (hc : c ∈ S.blocks 0) (hcs : c ≠ s 0) (hct : c ≠ t 0) :
    ∃ p : DirPath O S s t,
      p.support[1]? = some (Function.update s 0 c) ∧
      ∀ v ∈ p.support, v = s ∨ v = t ∨
        (v 0 = c ∧ ∀ j : Fin 3, j ≠ 0 → v j = s j ∨ v j = t j) := by
  have hs_mem := Subgrid.mem_verts.mp hs.1; have ht_mem := Subgrid.mem_verts.mp ht.1
  have hs_eq := vec3_eq s; have ht_eq := vec3_eq t
  have hup_eq : Function.update s 0 c = ![c, s 1, s 2] := by
    ext i; fin_cases i <;> simp [Function.update]
  have hv00 : (![c, s 1, s 2] : Fin 3 → ℕ) ∈ S.verts := by
    rw [Subgrid.mem_verts]; intro i; fin_cases i; exacts [hc, hs_mem 1, hs_mem 2]
  have hv10 : (![c, t 1, s 2] : Fin 3 → ℕ) ∈ S.verts := by
    rw [Subgrid.mem_verts]; intro i; fin_cases i; exacts [hc, ht_mem 1, hs_mem 2]
  have hv01 : (![c, s 1, t 2] : Fin 3 → ℕ) ∈ S.verts := by
    rw [Subgrid.mem_verts]; intro i; fin_cases i; exacts [hc, hs_mem 1, ht_mem 2]
  have hv11 : (![c, t 1, t 2] : Fin 3 → ℕ) ∈ S.verts := by
    rw [Subgrid.mem_verts]; intro i; fin_cases i; exacts [hc, ht_mem 1, ht_mem 2]
  have h_sv00 : O.arc s ![c, s 1, s 2] := hs.2 ![c, s 1, s 2] hv00
    (hs_eq.symm ▸ adj3_0 hcs.symm (s 1) (s 2))
  have h_v11t : O.arc ![c, t 1, t 2] t := ht.2 ![c, t 1, t 2] hv11
    (ht_eq.symm ▸ adj3_0 hct.symm (t 1) (t 2))
  have hint : ∀ v : Fin 3 → ℕ, v = ![c, s 1, s 2] ∨ v = ![c, t 1, s 2] ∨
      v = ![c, s 1, t 2] ∨ v = ![c, t 1, t 2] →
      v 0 = c ∧ ∀ j : Fin 3, j ≠ 0 → v j = s j ∨ v j = t j := by
    rintro v (rfl | rfl | rfl | rfl) <;>
      refine ⟨rfl, fun j hj ↦ ?_⟩ <;> (fin_cases j <;> first | exact False.elim (hj rfl) | simp)
  by_cases h1 : s 1 = t 1 <;> by_cases h2 : s 2 = t 2
  · have hv_eq : (![c, s 1, s 2] : Fin 3 → ℕ) = ![c, t 1, t 2] := by rw [h1, h2]
    refine ⟨mkPathLen2 hs ht hv00 h_sv00 (hv_eq ▸ h_v11t), by simp [mkPathLen2, hup_eq], ?_⟩
    intro v hv; simp only [mkPathLen2, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    exacts [Or.inl rfl, Or.inr (Or.inr (hint _ (Or.inl rfl))), Or.inr (Or.inl rfl)]
  · have harc := arc_fiber_step_b2 hUSO hAvoid hs ht hc hcs h1 h2
    have hv_eq : (![c, s 1, t 2] : Fin 3 → ℕ) = ![c, t 1, t 2] := by rw [h1]
    refine ⟨mkPathLen3 hs ht hv00 hv01 h_sv00 harc (hv_eq ▸ h_v11t),
      by simp [mkPathLen3, hup_eq], ?_⟩
    intro v hv; simp only [mkPathLen3, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    exacts [Or.inl rfl, Or.inr (Or.inr (hint _ (Or.inl rfl))),
      Or.inr (Or.inr (hint _ (Or.inr (Or.inr (Or.inl rfl))))), Or.inr (Or.inl rfl)]
  · let σ := Equiv.swap (1 : Fin 3) 2; let e := GridIso.perm σ O S
    have hs' : IsSourceIn (O.perm σ) (S.perm σ) (s ∘ σ) := (e.isSourceIn_iff ⟨s, hs.1⟩).mp hs
    have ht' : IsSinkIn (O.perm σ) (S.perm σ) (t ∘ σ) := (e.isSinkIn_iff ⟨t, ht.1⟩).mp ht
    have harc' := arc_fiber_step_b2 (e.isUSO_iff.mp hUSO) (e.avoidsThreeDimForbidden_iff.mp hAvoid)
      hs' ht' hc hcs h2 h1
    have harc : O.arc ![c, s 1, s 2] ![c, t 1, s 2] := by
      dsimp [σ] at harc'; rw [GridOrientation.perm_arc, perm_swap12_vec, perm_swap12_vec] at harc'
      exact harc'
    have hv_eq : (![c, t 1, s 2] : Fin 3 → ℕ) = ![c, t 1, t 2] := by rw [h2]
    refine ⟨mkPathLen3 hs ht hv00 hv10 h_sv00 harc (hv_eq ▸ h_v11t),
      by simp [mkPathLen3, hup_eq], ?_⟩
    intro v hv; simp only [mkPathLen3, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    exacts [Or.inl rfl, Or.inr (Or.inr (hint _ (Or.inl rfl))),
      Or.inr (Or.inr (hint _ (Or.inr (Or.inl rfl)))), Or.inr (Or.inl rfl)]
  · rcases fiber_square_arc_zero hUSO hAvoid hs ht hc hcs hct h1 h2 with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · refine ⟨mkPathLen4 hs ht hv00 hv10 hv11 h_sv00 ha hb h_v11t,
        by simp [mkPathLen4, hup_eq], ?_⟩
      intro v hv; simp only [mkPathLen4, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl
      exacts [Or.inl rfl, Or.inr (Or.inr (hint _ (Or.inl rfl))),
        Or.inr (Or.inr (hint _ (Or.inr (Or.inl rfl)))),
        Or.inr (Or.inr (hint _ (Or.inr (Or.inr (Or.inr rfl))))), Or.inr (Or.inl rfl)]
    · refine ⟨mkPathLen4 hs ht hv00 hv01 hv11 h_sv00 ha hb h_v11t,
        by simp [mkPathLen4, hup_eq], ?_⟩
      intro v hv; simp only [mkPathLen4, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl
      exacts [Or.inl rfl, Or.inr (Or.inr (hint _ (Or.inl rfl))),
        Or.inr (Or.inr (hint _ (Or.inr (Or.inr (Or.inl rfl))))),
        Or.inr (Or.inr (hint _ (Or.inr (Or.inr (Or.inr rfl))))), Or.inr (Or.inl rfl)]

private lemma exists_fiberDirPath {O : GridOrientation 3} {S : Subgrid 3}
    (hUSO : IsUSO O S) (hAvoid : AvoidsThreeDimForbidden O S)
    {s t : Fin 3 → ℕ} (hs : IsSourceIn O S s) (ht : IsSinkIn O S t)
    (i : Fin 3) {c : ℕ} (hc : c ∈ S.blocks i) (hcs : c ≠ s i) (hct : c ≠ t i) :
    ∃ p : DirPath O S s t,
      p.support[1]? = some (Function.update s i c) ∧
      ∀ v ∈ p.support, v = s ∨ v = t ∨
        (v i = c ∧ ∀ j : Fin 3, j ≠ i → v j = s j ∨ v j = t j) := by
  let σ := Equiv.swap (0 : Fin 3) i
  let e := GridIso.perm σ O S
  have hs' : IsSourceIn (O.perm σ) (S.perm σ) (s ∘ σ) := (e.isSourceIn_iff ⟨s, hs.1⟩).mp hs
  have ht' : IsSinkIn (O.perm σ) (S.perm σ) (t ∘ σ) := (e.isSinkIn_iff ⟨t, ht.1⟩).mp ht
  have hc' : c ∈ (S.perm σ).blocks 0 := by simpa [Subgrid.perm_blocks, σ] using hc
  have hcs' : c ≠ (s ∘ σ) 0 := by simpa [σ] using hcs
  have hct' : c ≠ (t ∘ σ) 0 := by simpa [σ] using hct
  rcases exists_fiberDirPath_zero (e.isUSO_iff.mp hUSO) (e.avoidsThreeDimForbidden_iff.mp hAvoid)
    hs' ht' hc' hcs' hct' with ⟨p', hp1, hp_int⟩
  have hs_symm : (e.symm.toEquiv ⟨s ∘ σ, hs'.1⟩).1 = s :=
    congrArg Subtype.val (e.toEquiv.symm_apply_apply ⟨s, hs.1⟩)
  have ht_symm : (e.symm.toEquiv ⟨t ∘ σ, ht'.1⟩).1 = t :=
    congrArg Subtype.val (e.toEquiv.symm_apply_apply ⟨t, ht.1⟩)
  let p : DirPath O S s t := (e.symm.mapDirPath p').congrEndpoints hs_symm ht_symm
  have hmap : ∀ w ∈ (S.perm σ).verts, e.symm.mapVert w = w ∘ σ.symm :=
    fun w hw ↦ e.symm.mapVert_of_mem hw
  have hup_mem : Function.update (s ∘ σ) 0 c ∈ (S.perm σ).verts := by
    rw [Subgrid.mem_verts]; intro k
    obtain rfl | hk0 := eq_or_ne k 0
    · simpa using hc'
    · simpa [hk0] using Subgrid.mem_verts.mp hs'.1 k
  have hup_eq : (Function.update (s ∘ σ) 0 c) ∘ σ.symm = Function.update s i c := by
    ext k; simp only [Function.comp_apply]
    obtain rfl | hki := eq_or_ne k i
    · simp [σ]
    · have hk0 : σ k ≠ 0 := fun h ↦ hki (by simpa [σ] using congrArg σ h)
      simp [hk0, hki, σ]
  refine ⟨p, ?_, ?_⟩
  · change (p'.support.map e.symm.mapVert)[1]? = some (Function.update s i c)
    rw [List.getElem?_map, hp1, Option.map_some, hmap _ hup_mem, hup_eq]
  · intro v hv
    change v ∈ p'.support.map e.symm.mapVert at hv
    rcases List.mem_map.mp hv with ⟨w, hw, rfl⟩
    rw [hmap w (p'.subset_verts w hw)]
    rcases hp_int w hw with rfl | rfl | ⟨hw0, hw_other⟩
    · exact Or.inl (funext fun k ↦ by simp)
    · exact Or.inr (Or.inl (funext fun k ↦ by simp))
    · refine Or.inr (Or.inr ⟨by simpa [σ] using hw0, fun j hji ↦ ?_⟩)
      have hj0 : σ.symm j ≠ 0 := fun h ↦ hji (by simpa [σ] using congrArg σ h)
      simpa using hw_other (σ.symm j) hj0

private lemma matching_of_six_faces {P01 P02 P10 P12 P20 P21 : Prop}
    (h1 : P10 ∨ P20) (h2 : P01 ∨ P21) (h3 : P02 ∨ P12)
    (h4 : P01 ∨ P02) (h5 : P10 ∨ P12) (h6 : P20 ∨ P21)
    (hn1 : ¬(¬P01 ∧ ¬P10)) (hn2 : ¬(¬P12 ∧ ¬P21)) (hn3 : ¬(¬P20 ∧ ¬P02)) :
    (P01 ∧ P12 ∧ P20) ∨ (P02 ∧ P10 ∧ P21) := by tauto

private lemma perm_swap02_vec (a b c : ℕ) :
    (![c, b, a] : Fin 3 → ℕ) ∘ (Equiv.swap (0 : Fin 3) 2).symm = ![a, b, c] := by
  ext i; fin_cases i <;> rfl

private lemma exists_other_fin3 (i j : Fin 3) : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
  revert i j; decide

private lemma eq_of_not_all_ne {s t : Fin 3 → ℕ}
    (hall : ¬(s 0 ≠ t 0 ∧ s 1 ≠ t 1 ∧ s 2 ≠ t 2))
    {i j k : Fin 3} (hji : j ≠ i) (hkj : k ≠ j) (hki : k ≠ i)
    (hi : s i ≠ t i) (hj : s j ≠ t j) : s k = t k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> try contradiction
  all_goals (by_contra hk; exact hall ⟨by assumption, by assumption, by assumption⟩)

private lemma exists_coreDirPaths {O : GridOrientation 3} {S : Subgrid 3}
    (hUSO : IsUSO O S) (hAvoid : AvoidsThreeDimForbidden O S)
    {s t : Fin 3 → ℕ} (hs : IsSourceIn O S s) (ht : IsSinkIn O S t) :
    ∃ core : ∀ (i : Fin 3), s i ≠ t i → DirPath O S s t,
      (∀ (i : Fin 3) (hi : s i ≠ t i),
        (core i hi).support[1]? = some (Function.update s i (t i))) ∧
      (∀ (i : Fin 3) (hi : s i ≠ t i) (v : Fin 3 → ℕ),
        v ∈ (core i hi).support → ∀ k : Fin 3, v k = s k ∨ v k = t k) ∧
      (∀ (i₁ i₂ : Fin 3) (hi₁ : s i₁ ≠ t i₁) (hi₂ : s i₂ ≠ t i₂),
        i₁ ≠ i₂ → (core i₁ hi₁).InternallyDisjoint (core i₂ hi₂)) := by
  have hs_mem := Subgrid.mem_verts.mp hs.1; have ht_mem := Subgrid.mem_verts.mp ht.1
  let u (i : Fin 3) : Fin 3 → ℕ := Function.update s i (t i)
  have hu_mem (i : Fin 3) : u i ∈ S.verts := Subgrid.mem_verts.mpr fun k ↦ by
    dsimp [u]; obtain rfl | hki := eq_or_ne k i
    · simpa using ht_mem k
    · simpa [hki] using hs_mem k
  have hu_in (i : Fin 3) (k : Fin 3) : u i k = s k ∨ u i k = t k := by
    dsimp [u]; obtain rfl | hki := eq_or_ne k i <;> simp [*]
  have h_su (i : Fin 3) (hi : s i ≠ t i) : O.arc s (u i) :=
    hs.2 (u i) (hu_mem i) (adjInDim_update_right hi).gridAdj
  have hu_inj {i₁ i₂ : Fin 3} (hi₁ : s i₁ ≠ t i₁) (hEq : u i₁ = u i₂) : i₁ = i₂ := by
    by_contra hne
    have h := congrFun hEq i₁
    simp only [u, Function.update_self, Function.update_of_ne hne] at h
    exact hi₁ h.symm
  by_cases hall : s 0 ≠ t 0 ∧ s 1 ≠ t 1 ∧ s 2 ≠ t 2
  · rcases hall with ⟨h0, h1, h2⟩
    let v (j : Fin 3) : Fin 3 → ℕ := Function.update t j (s j)
    have hv_mem (j : Fin 3) : v j ∈ S.verts := Subgrid.mem_verts.mpr fun k ↦ by
      dsimp [v]; obtain rfl | hkj := eq_or_ne k j
      · simpa using hs_mem k
      · simpa [hkj] using ht_mem k
    have hv_in (j : Fin 3) (k : Fin 3) : v j k = s k ∨ v j k = t k := by
      dsimp [v]; obtain rfl | hkj := eq_or_ne k j <;> simp [*]
    have hj_ne (j : Fin 3) : s j ≠ t j := by fin_cases j; exacts [h0, h1, h2]
    have h_vt (j : Fin 3) : O.arc (v j) t :=
      ht.2 (v j) (hv_mem j) (adjInDim_update_right (hj_ne j).symm).gridAdj
    have hv_inj {j₁ j₂ : Fin 3} (hEq : v j₁ = v j₂) : j₁ = j₂ := by
      by_contra hne
      have h := congrFun hEq j₁
      simp only [v, Function.update_self, Function.update_of_ne hne] at h
      exact hj_ne j₁ h
    have huv_ne (i j : Fin 3) : u i ≠ v j := by
      intro hEq
      rcases exists_other_fin3 i j with ⟨k, hki, hkj⟩
      have hk := congrFun hEq k
      simp only [u, v, Function.update_of_ne hki, Function.update_of_ne hkj] at hk
      exact hj_ne k hk
    have hu0 : u 0 = ![t 0, s 1, s 2] := by ext k; fin_cases k <;> rfl
    have hu1 : u 1 = ![s 0, t 1, s 2] := by ext k; fin_cases k <;> rfl
    have hu2 : u 2 = ![s 0, s 1, t 2] := by ext k; fin_cases k <;> rfl
    have hv0 : v 0 = ![s 0, t 1, t 2] := by ext k; fin_cases k <;> rfl
    have hv1 : v 1 = ![t 0, s 1, t 2] := by ext k; fin_cases k <;> rfl
    have hv2 : v 2 = ![t 0, t 1, s 2] := by ext k; fin_cases k <;> rfl
    have hs_eq := vec3_eq s; have ht_eq := vec3_eq t
    have hadj01 : GridAdj (u 0) (v 1) := hu0 ▸ hv1 ▸ adj3_2 (t 0) (s 1) h2
    have hadj02 : GridAdj (u 0) (v 2) := hu0 ▸ hv2 ▸ adj3_1 (t 0) h1 (s 2)
    have hadj10 : GridAdj (u 1) (v 0) := hu1 ▸ hv0 ▸ adj3_2 (s 0) (t 1) h2
    have hadj12 : GridAdj (u 1) (v 2) := hu1 ▸ hv2 ▸ adj3_0 h0 (t 1) (s 2)
    have hadj20 : GridAdj (u 2) (v 0) := hu2 ▸ hv0 ▸ adj3_1 (s 0) h1 (t 2)
    have hadj21 : GridAdj (u 2) (v 1) := hu2 ▸ hv1 ▸ adj3_0 h0 (s 1) (t 2)
    have hsq_s0 := square_slice0 hUSO (hs_mem 0) (hs_mem 1) (ht_mem 1) (hs_mem 2) (ht_mem 2) h1 h2
    have hsq_s1 := square_slice1 hUSO (hs_mem 0) (ht_mem 0) (hs_mem 1) (hs_mem 2) (ht_mem 2) h0 h2
    have hsq_s2 := square_slice2 hUSO (hs_mem 0) (ht_mem 0) (hs_mem 1) (ht_mem 1) (hs_mem 2) h0 h1
    have hsq_t0 := square_slice0 hUSO (ht_mem 0) (hs_mem 1) (ht_mem 1) (hs_mem 2) (ht_mem 2) h1 h2
    have hsq_t1 := square_slice1 hUSO (hs_mem 0) (ht_mem 0) (ht_mem 1) (hs_mem 2) (ht_mem 2) h0 h2
    have hsq_t2 := square_slice2 hUSO (hs_mem 0) (ht_mem 0) (hs_mem 1) (ht_mem 1) (ht_mem 2) h0 h1
    have hf1 : O.arc (u 1) (v 0) ∨ O.arc (u 2) (v 0) := by
      rw [hu1, hu2, hv0]
      exact hsq_s0.elim (fun h ↦ Or.inr (h.mp (hs_eq ▸ hu1 ▸ h_su 1 h1)))
        (fun h ↦ Or.inl (h.mp (hs_eq ▸ hu2 ▸ h_su 2 h2)))
    have hf2 : O.arc (u 0) (v 1) ∨ O.arc (u 2) (v 1) := by
      rw [hu0, hu2, hv1]
      exact hsq_s1.elim (fun h ↦ Or.inr (h.mp (hs_eq ▸ hu0 ▸ h_su 0 h0)))
        (fun h ↦ Or.inl (h.mp (hs_eq ▸ hu2 ▸ h_su 2 h2)))
    have hf3 : O.arc (u 0) (v 2) ∨ O.arc (u 1) (v 2) := by
      rw [hu0, hu1, hv2]
      exact hsq_s2.elim (fun h ↦ Or.inr (h.mp (hs_eq ▸ hu0 ▸ h_su 0 h0)))
        (fun h ↦ Or.inl (h.mp (hs_eq ▸ hu1 ▸ h_su 1 h1)))
    have hf4 : O.arc (u 0) (v 1) ∨ O.arc (u 0) (v 2) := by
      rw [hu0, hv1, hv2]
      exact hsq_t0.elim (fun h ↦ Or.inr (h.mpr (ht_eq ▸ hv1 ▸ h_vt 1)))
        (fun h ↦ Or.inl (h.mpr (ht_eq ▸ hv2 ▸ h_vt 2)))
    have hf5 : O.arc (u 1) (v 0) ∨ O.arc (u 1) (v 2) := by
      rw [hu1, hv0, hv2]
      exact hsq_t1.elim (fun h ↦ Or.inr (h.mpr (ht_eq ▸ hv0 ▸ h_vt 0)))
        (fun h ↦ Or.inl (h.mpr (ht_eq ▸ hv2 ▸ h_vt 2)))
    have hf6 : O.arc (u 2) (v 0) ∨ O.arc (u 2) (v 1) := by
      rw [hu2, hv0, hv1]
      exact hsq_t2.elim (fun h ↦ Or.inr (h.mpr (ht_eq ▸ hv0 ▸ h_vt 0)))
        (fun h ↦ Or.inl (h.mpr (ht_eq ▸ hv1 ▸ h_vt 1)))
    have hn1 : ¬(¬O.arc (u 0) (v 1) ∧ ¬O.arc (u 1) (v 0)) := fun ⟨ha, hb⟩ ↦
      not_nac2_of_cube hUSO hAvoid hs ht h0 h1 h2
        (hu0 ▸ hv1 ▸ (O.not_arc_iff_arc hadj01).mp ha)
        (hu1 ▸ hv0 ▸ (O.not_arc_iff_arc hadj10).mp hb)
    have hn2 : ¬(¬O.arc (u 1) (v 2) ∧ ¬O.arc (u 2) (v 1)) := by
      rintro ⟨ha, hb⟩
      let σ := Equiv.swap (0 : Fin 3) 2; let e := GridIso.perm σ O S
      have ha' := hu1 ▸ hv2 ▸ (O.not_arc_iff_arc hadj12).mp ha
      have hb' := hu2 ▸ hv1 ▸ (O.not_arc_iff_arc hadj21).mp hb
      have hb'' : (O.perm σ).arc ![(t ∘ σ) 0, (s ∘ σ) 1, (t ∘ σ) 2]
          ![(t ∘ σ) 0, (s ∘ σ) 1, (s ∘ σ) 2] := by
        dsimp [σ]; rw [GridOrientation.perm_arc, perm_swap02_vec, perm_swap02_vec]; exact hb'
      have ha'' : (O.perm σ).arc ![(s ∘ σ) 0, (t ∘ σ) 1, (t ∘ σ) 2]
          ![(s ∘ σ) 0, (t ∘ σ) 1, (s ∘ σ) 2] := by
        dsimp [σ]; rw [GridOrientation.perm_arc, perm_swap02_vec, perm_swap02_vec]; exact ha'
      exact not_nac2_of_cube (e.isUSO_iff.mp hUSO) (e.avoidsThreeDimForbidden_iff.mp hAvoid)
        ((e.isSourceIn_iff ⟨s, hs.1⟩).mp hs) ((e.isSinkIn_iff ⟨t, ht.1⟩).mp ht) h2 h1 h0 hb'' ha''
    have hn3 : ¬(¬O.arc (u 2) (v 0) ∧ ¬O.arc (u 0) (v 2)) := by
      rintro ⟨ha, hb⟩
      let σ := Equiv.swap (1 : Fin 3) 2; let e := GridIso.perm σ O S
      have ha' := hu2 ▸ hv0 ▸ (O.not_arc_iff_arc hadj20).mp ha
      have hb' := hu0 ▸ hv2 ▸ (O.not_arc_iff_arc hadj02).mp hb
      have hb'' : (O.perm σ).arc ![(t ∘ σ) 0, (s ∘ σ) 1, (t ∘ σ) 2]
          ![(t ∘ σ) 0, (s ∘ σ) 1, (s ∘ σ) 2] := by
        dsimp [σ]; rw [GridOrientation.perm_arc, perm_swap12_vec, perm_swap12_vec]; exact hb'
      have ha'' : (O.perm σ).arc ![(s ∘ σ) 0, (t ∘ σ) 1, (t ∘ σ) 2]
          ![(s ∘ σ) 0, (t ∘ σ) 1, (s ∘ σ) 2] := by
        dsimp [σ]; rw [GridOrientation.perm_arc, perm_swap12_vec, perm_swap12_vec]; exact ha'
      exact not_nac2_of_cube (e.isUSO_iff.mp hUSO) (e.avoidsThreeDimForbidden_iff.mp hAvoid)
        ((e.isSourceIn_iff ⟨s, hs.1⟩).mp hs) ((e.isSinkIn_iff ⟨t, ht.1⟩).mp ht) h0 h2 h1 hb'' ha''
    have hmatch : ∃ π : Fin 3 → Fin 3,
        Function.Injective π ∧ ∀ i : Fin 3, O.arc (u i) (v (π i)) := by
      rcases matching_of_six_faces hf1 hf2 hf3 hf4 hf5 hf6 hn1 hn2 hn3 with
        ⟨h01, h12, h20⟩ | ⟨h02, h10, h21⟩
      · refine ⟨![1, 2, 0], by decide, fun i ↦ ?_⟩; fin_cases i; exacts [h01, h12, h20]
      · refine ⟨![2, 0, 1], by decide, fun i ↦ ?_⟩; fin_cases i; exacts [h02, h10, h21]
    rcases hmatch with ⟨π, hπ_inj, hπ_arc⟩
    let core (i : Fin 3) (hi : s i ≠ t i) : DirPath O S s t :=
      mkPathLen3 hs ht (hu_mem i) (hv_mem (π i)) (h_su i hi) (hπ_arc i) (h_vt (π i))
    refine ⟨core, fun _ _ ↦ rfl, fun i hi w hw k ↦ ?_, fun i₁ i₂ hi₁ hi₂ hne w hw₁ hw₂ ↦ ?_⟩
    · simp only [core, mkPathLen3, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl
      exacts [Or.inl rfl, hu_in i k, hv_in (π i) k, Or.inr rfl]
    · simp only [core, mkPathLen3, List.mem_cons, List.not_mem_nil, or_false] at hw₁ hw₂
      rcases hw₁ with rfl | hu₁ | hv₁ | rfl
      · exact Or.inl rfl
      · rcases hw₂ with rfl | hu₂ | hv₂ | rfl
        · exact Or.inl rfl
        · exact False.elim (hne (hu_inj hi₁ (hu₁.symm.trans hu₂)))
        · exact False.elim (huv_ne i₁ (π i₂) (hu₁.symm.trans hv₂))
        · exact Or.inr rfl
      · rcases hw₂ with rfl | hu₂ | hv₂ | rfl
        · exact Or.inl rfl
        · exact False.elim (huv_ne i₂ (π i₁) (hu₂.symm.trans hv₁))
        · exact False.elim (hne (hπ_inj (hv_inj (hv₁.symm.trans hv₂))))
        · exact Or.inr rfl
      · exact Or.inr rfl
  · have hut_adj : ∀ (i : Fin 3) (hi : s i ≠ t i), u i ≠ t → GridAdj (u i) t := by
      intro i hi hne
      have hex : ∃ j : Fin 3, u i j ≠ t j := by
        by_contra! h; exact hne (funext h)
      rcases hex with ⟨j, hj⟩
      have hji : j ≠ i := fun hEq ↦ hj (by subst hEq; simp [u])
      refine ⟨j, hj, fun k hkj ↦ ?_⟩
      obtain rfl | hki := eq_or_ne k i
      · simp [u]
      · dsimp [u]; rw [Function.update_of_ne hki]
        have hjs : s j ≠ t j := by simpa [u, hji] using hj
        exact eq_of_not_all_ne hall hji hkj hki hi hjs
    let core (i : Fin 3) (hi : s i ≠ t i) : DirPath O S s t :=
      if hEq : u i = t then mkPathLen1 hs ht (hEq ▸ h_su i hi)
      else mkPathLen2 hs ht (hu_mem i) (h_su i hi) (ht.2 (u i) (hu_mem i) (hut_adj i hi hEq).symm)
    refine ⟨core, fun i hi ↦ ?_, fun i hi w hw k ↦ ?_, fun i₁ i₂ hi₁ hi₂ hne w hw₁ hw₂ ↦ ?_⟩
    · dsimp [core]; split_ifs with hEq
      · simp only [mkPathLen1, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq]
        exact hEq.symm
      · rfl
    · dsimp [core] at hw; split_ifs at hw with hEq
      · simp only [mkPathLen1, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl; exacts [Or.inl rfl, Or.inr rfl]
      · simp only [mkPathLen2, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl; exacts [Or.inl rfl, hu_in i k, Or.inr rfl]
    · dsimp [core] at hw₁ hw₂; split_ifs at hw₁ with hEq₁ <;> split_ifs at hw₂ with hEq₂
      · simp only [mkPathLen1, List.mem_cons, List.not_mem_nil, or_false] at hw₁
        exact hw₁
      · simp only [mkPathLen1, List.mem_cons, List.not_mem_nil, or_false] at hw₁
        exact hw₁
      · simp only [mkPathLen1, List.mem_cons, List.not_mem_nil, or_false] at hw₂
        exact hw₂
      · simp only [mkPathLen2, List.mem_cons, List.not_mem_nil, or_false] at hw₁ hw₂
        rcases hw₁ with rfl | hu₁ | rfl
        · exact Or.inl rfl
        · rcases hw₂ with rfl | hu₂ | rfl
          · exact Or.inl rfl
          · exact False.elim (hne (hu_inj hi₁ (hu₁.symm.trans hu₂)))
          · exact Or.inr rfl
        · exact Or.inr rfl

/-- In a 3-dimensional grid orientation $(O, S)$ that is a unique sink orientation and avoids
$\mathrm{DT}$, $\mathrm{NAC}_1$, and $\mathrm{NAC}_2$, there exist $\dim(S)$ internally
vertex-disjoint directed paths from the source to the sink of $S$
(Section 3.1, Theorem 5, lines 351–353). -/
theorem hasHoltKleePaths_dim_three {O : GridOrientation 3} {S : Subgrid 3}
    (hUSO : IsUSO O S) (hAvoid : AvoidsThreeDimForbidden O S) :
    HasHoltKleePaths O S := by
  rcases hUSO.existsUnique_isSourceIn le_rfl with ⟨s, hs, _⟩
  rcases hUSO S le_rfl with ⟨t, ht, _⟩
  have hs_mem := Subgrid.mem_verts.mp hs.1
  rcases exists_coreDirPaths hUSO hAvoid hs ht with ⟨core, hcore1, hcore_in, hcore_disj⟩
  let idxFinset : Finset (Σ _ : Fin 3, ℕ) :=
    (Finset.univ : Finset (Fin 3)).sigma fun i ↦ (S.blocks i).erase (s i)
  have hmem_idx (p : ↥idxFinset) : p.1.2 ∈ (S.blocks p.1.1).erase (s p.1.1) :=
    (Finset.mem_sigma.mp p.2).2
  let mkPath (p : ↥idxFinset) : DirPath O S s t :=
    if hct : p.1.2 = t p.1.1 then
      core p.1.1 (fun hEq ↦ (Finset.mem_erase.mp (hmem_idx p)).1 (hct.trans hEq.symm))
    else
      (exists_fiberDirPath hUSO hAvoid hs ht p.1.1
        (Finset.mem_erase.mp (hmem_idx p)).2 (Finset.mem_erase.mp (hmem_idx p)).1 hct).choose
  have hmk1 (p : ↥idxFinset) : (mkPath p).support[1]? = some (Function.update s p.1.1 p.1.2) := by
    dsimp [mkPath]; split_ifs with hct
    · rw [hcore1, hct]
    · exact (exists_fiberDirPath hUSO hAvoid hs ht p.1.1
        (Finset.mem_erase.mp (hmem_idx p)).2
        (Finset.mem_erase.mp (hmem_idx p)).1 hct).choose_spec.1
  have hmk_inj {p₁ p₂ : ↥idxFinset} (hEq : mkPath p₁ = mkPath p₂) : p₁ = p₂ := by
    have h1 : Function.update s p₁.1.1 p₁.1.2 = Function.update s p₂.1.1 p₂.1.2 :=
      Option.some.inj
        ((hmk1 p₁).symm.trans ((congrArg (fun q ↦ q.support[1]?) hEq).trans (hmk1 p₂)))
    have hp₁ := hmem_idx p₁
    rcases p₁ with ⟨⟨i₁, c₁⟩, h₁_mem⟩; rcases p₂ with ⟨⟨i₂, c₂⟩, h₂_mem⟩
    dsimp at h1 hp₁
    have hi : i₁ = i₂ := by
      by_contra hne
      have h := congrFun h1 i₁
      simp only [Function.update_self, Function.update_of_ne hne] at h
      exact (Finset.mem_erase.mp hp₁).1 h
    subst hi
    have hc : c₁ = c₂ := by simpa using congrFun h1 i₁
    subst hc; rfl
  have hmk_in (p : ↥idxFinset) {v : Fin 3 → ℕ} (hv : v ∈ (mkPath p).support)
      (hvs : v ≠ s) (hvt : v ≠ t) {j : Fin 3} (hj : j ≠ p.1.1) : v j = s j ∨ v j = t j := by
    dsimp [mkPath] at hv; split_ifs at hv with hct
    · exact hcore_in p.1.1 _ v hv j
    · have hspec := (exists_fiberDirPath hUSO hAvoid hs ht p.1.1
        (Finset.mem_erase.mp (hmem_idx p)).2
        (Finset.mem_erase.mp (hmem_idx p)).1 hct).choose_spec.2 v hv
      exact ((hspec.resolve_left hvs).resolve_left hvt).2 j hj
  have hmk_disj {p₁ p₂ : ↥idxFinset} (hne : p₁ ≠ p₂) :
      (mkPath p₁).InternallyDisjoint (mkPath p₂) := by
    intro v hv₁ hv₂
    by_contra! hnot
    rcases hnot with ⟨hvs, hvt⟩
    have hfib : ∀ (p q : ↥idxFinset), p ≠ q → ∀ (hct : p.1.2 ≠ t p.1.1),
        v ∈ (mkPath p).support → v ∈ (mkPath q).support → False := by
      intro p q hpq hct hvp hvq
      have hvp' : v ∈ (exists_fiberDirPath hUSO hAvoid hs ht p.1.1
          (Finset.mem_erase.mp (hmem_idx p)).2
          (Finset.mem_erase.mp (hmem_idx p)).1 hct).choose.support := by
        simpa [mkPath, hct] using hvp
      have hspec := (exists_fiberDirPath hUSO hAvoid hs ht p.1.1
        (Finset.mem_erase.mp (hmem_idx p)).2
        (Finset.mem_erase.mp (hmem_idx p)).1 hct).choose_spec.2 v hvp'
      have hvp_eq : v p.1.1 = p.1.2 := ((hspec.resolve_left hvs).resolve_left hvt).1
      have hnot_st : ¬(v p.1.1 = s p.1.1 ∨ v p.1.1 = t p.1.1) := by
        rw [hvp_eq]; rintro (h | h)
        · exact (Finset.mem_erase.mp (hmem_idx p)).1 h
        · exact hct h
      by_cases hpq1 : p.1.1 = q.1.1
      · by_cases hctq : q.1.2 = t q.1.1
        · dsimp [mkPath] at hvq; simp only [hctq, ↓reduceDIte] at hvq
          exact hnot_st (hcore_in q.1.1 _ v hvq p.1.1)
        · have hvq' : v ∈ (exists_fiberDirPath hUSO hAvoid hs ht q.1.1
              (Finset.mem_erase.mp (hmem_idx q)).2
              (Finset.mem_erase.mp (hmem_idx q)).1 hctq).choose.support := by
            simpa [mkPath, hctq] using hvq
          have hspecq := (exists_fiberDirPath hUSO hAvoid hs ht q.1.1
            (Finset.mem_erase.mp (hmem_idx q)).2
            (Finset.mem_erase.mp (hmem_idx q)).1 hctq).choose_spec.2 v hvq'
          have hvq_eq : v q.1.1 = q.1.2 := ((hspecq.resolve_left hvs).resolve_left hvt).1
          rcases p with ⟨⟨ip, cp⟩, hcp⟩; rcases q with ⟨⟨iq, cq⟩, hcq⟩
          dsimp at hpq1 hvp_eq hvq_eq; subst hpq1
          have hcq_eq : cp = cq := hvp_eq.symm.trans hvq_eq
          subst hcq_eq; exact hpq rfl
      · exact hnot_st (hmk_in q hvq hvs hvt hpq1)
    by_cases hct₁ : p₁.1.2 = t p₁.1.1
    · by_cases hct₂ : p₂.1.2 = t p₂.1.1
      · have hi_ne : p₁.1.1 ≠ p₂.1.1 := by
          rcases p₁ with ⟨⟨i₁, c₁⟩, hc₁⟩; rcases p₂ with ⟨⟨i₂, c₂⟩, hc₂⟩
          dsimp at hct₁ hct₂ ⊢; rintro rfl
          have hc_eq : c₁ = c₂ := hct₁.trans hct₂.symm
          subst hc_eq; exact hne rfl
        dsimp [mkPath] at hv₁ hv₂
        simp only [hct₁, ↓reduceDIte] at hv₁; simp only [hct₂, ↓reduceDIte] at hv₂
        rcases hcore_disj p₁.1.1 p₂.1.1 _ _ hi_ne v hv₁ hv₂ with rfl | rfl
        exacts [hvs rfl, hvt rfl]
      · exact hfib p₂ p₁ hne.symm hct₂ hv₂ hv₁
    · exact hfib p₁ p₂ hne hct₁ hv₁ hv₂
  have hcard : Fintype.card ↥idxFinset = S.polytopeDim := by
    rw [Fintype.card_coe, Finset.card_sigma, Subgrid.polytopeDim_def]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.card_erase_of_mem (hs_mem i)
  let eIdx : Fin S.polytopeDim ≃ ↥idxFinset := (Fintype.equivFinOfCardEq hcard).symm
  exact ⟨s, t, hs, ht, fun k ↦ mkPath (eIdx k),
    fun a b hab ↦ eIdx.injective (hmk_inj hab),
    fun {a b} hab ↦ hmk_disj (fun h ↦ hab (eIdx.injective h))⟩

end Papers.arxiv_2604_04097

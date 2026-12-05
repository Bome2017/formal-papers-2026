module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: SangHyun Park, "Hamilton decompositions of
   the directed 3-torus: a return-map and odometer view", arXiv:2603.24708,
   https://arxiv.org/abs/2603.24708. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_24708.RouteEFormulas
public import Papers.arxiv_2603_24708.RouteESplice
public import Papers.arxiv_2603_24708.RouteEColor2
public import Papers.arxiv_2603_24708.RouteEBulkNormalForm

/-!
# Primary Route E Obstruction, Boundary No-Go, and the `m = 10` Repair Example

Formalizes Subsection `\label{sec:primary-obstruction}` (*Primary geometry, obstruction, and the
Route E repair*) of SangHyun Park, *"Hamilton decompositions of the directed 3-torus: a return-map
and odometer view"* (`arXiv:2603.24708`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2603_24708.firstReturnLaneTime`, `firstReturnLaneMap`, `routeEWorkingCoord`,
  `routeEWorkingReturnMap`, `routeEInducedLaneTime`, `routeEInducedLaneMap`
- `Papers.arxiv_2603_24708.bijective_of_firstReturn_lane`, `orbitCount_of_firstReturn_lane`,
  `routeER1CaseI_bijective_mod4`, `routeEPrimary_isColoring`, `routeEPrimaryColoring`,
  `routeEPrimary_obstruction`
- `Papers.arxiv_2603_24708.routeEBoundaryNoGo_not_isColoring`, `routeEBoundaryNoGo_obstruction`
- `Papers.arxiv_2603_24708.routeE_m10_color1_example`

## Source correspondence

- `d3torus_complete_m_ge_3_odometer_revision_v8_rewrite.tex`
  (Subsection `\label{sec:primary-obstruction}`, lines 1324–1474):
  - Definition `\label{def:routeE-primary}`: `routeEPrimary_isColoring`, `routeEPrimaryColoring`.
  - Proposition `\label{prop:primary-geometry-obstruction}`: `routeEPrimary_inducedLaneMap_two`,
    `routeEPrimary_inducedLaneMap_zero`, `routeEPrimary_inducedLaneMap_one`,
    `routeEPrimary_obstruction`.
  - Proposition `\label{prop:boundary-no-go}`: `routeEBoundaryNoGo_inducedLaneMap_one_one`,
    `routeEBoundaryNoGo_inducedLaneMap_one_neg_one`, `routeEBoundaryNoGo_inducedLaneMap_zero_one`,
    `routeEBoundaryNoGo_inducedLaneMap_zero_two`, `routeEBoundaryNoGo_not_isColoring`,
    `routeEBoundaryNoGo_obstruction`.
  - Example `\label{ex:m10-color1}`: `routeE_m10_color1_primary_cycles`,
    `routeE_m10_color1_repaired_cycle`, `routeE_m10_color1_lane3_orbit`,
    `routeE_m10_color1_example`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_24708

/-! ### 1. Canonical Induced Lane Maps -/

section InducedLaneMaps

/-- Canonical first-return time of `(u, 0)` to `L_lane m` under `F`, or `0` if none exists. -/
noncomputable def firstReturnLaneTime {m : ℕ}
    (F : ZMod m × ZMod m → ZMod m × ZMod m) (u : ZMod m) : ℕ := by
  classical
  exact if h : ∃ n : ℕ, 0 < n ∧ (F^[n]) (u, 0) ∈ L_lane m then Nat.find h else 0

/-- Definitional unfolding of `firstReturnLaneTime`. -/
lemma firstReturnLaneTime_def {m : ℕ} (F : ZMod m × ZMod m → ZMod m × ZMod m) (u : ZMod m)
    [Decidable (∃ n : ℕ, 0 < n ∧ (F^[n]) (u, 0) ∈ L_lane m)]
    [DecidablePred fun n : ℕ ↦ 0 < n ∧ (F^[n]) (u, 0) ∈ L_lane m] :
    firstReturnLaneTime F u =
      if h : ∃ n : ℕ, 0 < n ∧ (F^[n]) (u, 0) ∈ L_lane m then Nat.find h else 0 := by
  unfold firstReturnLaneTime; split_ifs with h
  · congr 1
  · rfl

/-- Canonical first-return lane map on `ZMod m` induced by `F` on `L_lane m`. -/
noncomputable def firstReturnLaneMap {m : ℕ}
    (F : ZMod m × ZMod m → ZMod m × ZMod m) (u : ZMod m) : ZMod m :=
  ((F^[firstReturnLaneTime F u]) (u, 0)).1

/-- Definitional unfolding of `firstReturnLaneMap`. -/
lemma firstReturnLaneMap_def {m : ℕ} (F : ZMod m × ZMod m → ZMod m × ZMod m) (u : ZMod m) :
    firstReturnLaneMap F u = ((F^[firstReturnLaneTime F u]) (u, 0)).1 := by rfl

/-- Any witness `r` for `IsFirstReturnTime F (L_lane m) (u, 0) r` equals `firstReturnLaneTime F u`.
-/
theorem firstReturnLaneTime_eq_of_isFirstReturnTime {m : ℕ}
    {F : ZMod m × ZMod m → ZMod m × ZMod m} {u : ZMod m} {r : ℕ}
    (hr : IsFirstReturnTime F (L_lane m) (u, 0) r) : firstReturnLaneTime F u = r := by
  classical
  have hex : ∃ n : ℕ, 0 < n ∧ (F^[n]) (u, 0) ∈ L_lane m := ⟨r, hr.pos, hr.iterate_mem⟩
  have hfind : IsFirstReturnTime F (L_lane m) (u, 0) (Nat.find hex) :=
    ⟨(Nat.find_spec hex).1, (Nat.find_spec hex).2,
      fun k hk₀ hk hmem ↦ Nat.find_min hex hk ⟨hk₀, hmem⟩⟩
  unfold firstReturnLaneTime; simp only [hex, ↓reduceDIte]; exact hfind.unique hr

/-- First-return endpoint `(F^[r]) (u, 0) = (v, 0)` determines `firstReturnLaneMap F u = v`. -/
theorem firstReturnLaneMap_eq_of_isFirstReturnTime {m : ℕ}
    {F : ZMod m × ZMod m → ZMod m × ZMod m} {u v : ZMod m} {r : ℕ}
    (hr : IsFirstReturnTime F (L_lane m) (u, 0) r) (hret : (F^[r]) (u, 0) = (v, 0)) :
    firstReturnLaneMap F u = v := by
  rw [firstReturnLaneMap_def, firstReturnLaneTime_eq_of_isFirstReturnTime hr, hret]

private lemma iterate_conj_apply {α β : Type*} (e : α ≃ β) (F : α → α) (n : ℕ) (z : β) :
    ((e ∘ F ∘ e.symm)^[n]) z = e ((F^[n]) (e.symm z)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, Function.comp_apply, Function.comp_apply,
      Equiv.symm_apply_apply, Function.iterate_succ_apply']

/-- Conjugating `F` by `Φ` preserving `.2` and fixing `(u, 0)` preserves `IsFirstReturnTime` on
`L_lane m`. -/
theorem isFirstReturnTime_conj_lane_iff {m : ℕ} (Φ : (ZMod m × ZMod m) ≃ (ZMod m × ZMod m))
    (hsnd : ∀ z, (Φ z).2 = z.2) (hlane : ∀ u, Φ (u, 0) = (u, 0))
    (F : ZMod m × ZMod m → ZMod m × ZMod m) (u : ZMod m) (r : ℕ) :
    IsFirstReturnTime (Φ ∘ F ∘ Φ.symm) (L_lane m) (u, 0) r ↔
      IsFirstReturnTime F (L_lane m) (u, 0) r := by
  have hsymm : Φ.symm (u, 0) = (u, 0) := Φ.symm_apply_eq.mpr (hlane u).symm
  have hmem : ∀ n : ℕ, ((Φ ∘ F ∘ Φ.symm)^[n]) (u, 0) ∈ L_lane m ↔ (F^[n]) (u, 0) ∈ L_lane m :=
    fun n ↦ by rw [iterate_conj_apply, hsymm, mem_L_lane_iff, mem_L_lane_iff, hsnd]
  simp only [isFirstReturnTime_iff, hmem]

/-- Conjugating `F` by `Φ` fixing every `(u, 0)` preserves return endpoints `(v, 0)`. -/
theorem iterate_conj_lane_eq_iff {m : ℕ} (Φ : (ZMod m × ZMod m) ≃ (ZMod m × ZMod m))
    (hlane : ∀ u, Φ (u, 0) = (u, 0)) (F : ZMod m × ZMod m → ZMod m × ZMod m) (u v : ZMod m)
    (r : ℕ) : ((Φ ∘ F ∘ Φ.symm)^[r]) (u, 0) = (v, 0) ↔ (F^[r]) (u, 0) = (v, 0) := by
  rw [iterate_conj_apply, Φ.symm_apply_eq.mpr (hlane u).symm]
  exact ⟨fun h ↦ Φ.injective (h.trans (hlane v).symm), fun h ↦ by rw [h, hlane v]⟩

/-- Route E working-coordinate equivalence (`routeEPhi0`, `routeEPhi1`, `routeER2XYCoord`). -/
def routeEWorkingCoord (c : Fin 3) (m : ℕ) : (ZMod m × ZMod m) ≃ (ZMod m × ZMod m) :=
  match c.val with | 0 => routeEPhi0 m | 1 => routeEPhi1 m | _ => routeER2XYCoord m
/-- Definitional unfolding of `routeEWorkingCoord`. -/
lemma routeEWorkingCoord_def (c : Fin 3) (m : ℕ) : routeEWorkingCoord c m =
    match c.val with | 0 => routeEPhi0 m | 1 => routeEPhi1 m | _ => routeER2XYCoord m := by rfl
/-- Working coordinates for color `0` are `routeEPhi0 m`. -/
@[simp] theorem routeEWorkingCoord_zero (m : ℕ) : routeEWorkingCoord 0 m = routeEPhi0 m := by rfl
/-- Working coordinates for color `1` are `routeEPhi1 m`. -/
@[simp] theorem routeEWorkingCoord_one (m : ℕ) : routeEWorkingCoord 1 m = routeEPhi1 m := by rfl
/-- Working coordinates for color `2` are `routeER2XYCoord m`. -/
@[simp] theorem routeEWorkingCoord_two (m : ℕ) : routeEWorkingCoord 2 m = routeER2XYCoord m := by
  rfl

/-- Color-`c` layer-`0` return map of `δ` conjugated into `routeEWorkingCoord c m`. -/
def routeEWorkingReturnMap {m : ℕ} (δ : DirectionAssignment m) (c : Fin 3) :
    ZMod m × ZMod m → ZMod m × ZMod m :=
  routeEWorkingCoord c m ∘ returnMap (δ.colorMap c) (layerS_colorMap δ c) ∘
    (routeEWorkingCoord c m).symm
/-- Definitional unfolding of `routeEWorkingReturnMap`. -/
lemma routeEWorkingReturnMap_def {m : ℕ} (δ : DirectionAssignment m) (c : Fin 3) :
    routeEWorkingReturnMap δ c =
      routeEWorkingCoord c m ∘ returnMap (δ.colorMap c) (layerS_colorMap δ c) ∘
        (routeEWorkingCoord c m).symm := by rfl
/-- Pointwise evaluation of `routeEWorkingReturnMap`. -/
theorem routeEWorkingReturnMap_apply {m : ℕ} (δ : DirectionAssignment m) (c : Fin 3)
    (z : ZMod m × ZMod m) : routeEWorkingReturnMap δ c z =
      routeEWorkingCoord c m
        (returnMap (δ.colorMap c) (layerS_colorMap δ c) ((routeEWorkingCoord c m).symm z)) := by
  rfl

/-- Canonical induced first-return time on `L_lane m` for color `c` of `δ`. -/
noncomputable def routeEInducedLaneTime {m : ℕ} (δ : DirectionAssignment m) (c : Fin 3) :
    ZMod m → ℕ := firstReturnLaneTime (routeEWorkingReturnMap δ c)
/-- Definitional unfolding of `routeEInducedLaneTime`. -/
lemma routeEInducedLaneTime_def {m : ℕ} (δ : DirectionAssignment m) (c : Fin 3) :
    routeEInducedLaneTime δ c = firstReturnLaneTime (routeEWorkingReturnMap δ c) := by rfl

/-- Canonical induced first-return lane map on `ZMod m` for color `c` of `δ`. -/
noncomputable def routeEInducedLaneMap {m : ℕ} (δ : DirectionAssignment m) (c : Fin 3) :
    ZMod m → ZMod m := firstReturnLaneMap (routeEWorkingReturnMap δ c)
/-- Definitional unfolding of `routeEInducedLaneMap`. -/
lemma routeEInducedLaneMap_def {m : ℕ} (δ : DirectionAssignment m) (c : Fin 3) :
    routeEInducedLaneMap δ c = firstReturnLaneMap (routeEWorkingReturnMap δ c) := by rfl

/-- Working-coordinate color-`1` return map of `routeEDir m` in Case II (`6 ≤ m`, `m % 6 = 4`). -/
theorem routeEDir_workingReturnMap_one_caseII {m : ℕ} (hm : 6 ≤ m) (hmod : m % 6 = 4) :
    routeEWorkingReturnMap (routeEDir m) 1 = routeER1HatCaseII m := by
  ext z : 1; rw [routeEWorkingReturnMap_apply, routeEWorkingCoord_one,
    routeEDir_returnMap_one_caseII hm hmod, routeER1HatCaseII_def]

private lemma induced_pair_eq {m : ℕ} {δ : DirectionAssignment m} {c : Fin 3}
    {F : ZMod m × ZMod m → ZMod m × ZMod m} (hF : routeEWorkingReturnMap δ c = F)
    {ρ : ZMod m → ℕ} {T : ZMod m → ZMod m}
    (hfr : ∀ u, IsFirstReturnTime F (L_lane m) (u, 0) (ρ u) ∧ (F^[ρ u]) (u, 0) = (T u, 0)) :
    routeEInducedLaneTime δ c = ρ ∧ routeEInducedLaneMap δ c = T :=
  ⟨funext fun u ↦ by rw [routeEInducedLaneTime_def, hF]
                     exact firstReturnLaneTime_eq_of_isFirstReturnTime (hfr u).1,
   funext fun u ↦ by rw [routeEInducedLaneMap_def, hF]
                     exact firstReturnLaneMap_eq_of_isFirstReturnTime (hfr u).1 (hfr u).2⟩

private lemma r1HatCaseI_fr {m : ℕ} (hm : 6 ≤ m) (heven : Even m) (u : ZMod m) :
    IsFirstReturnTime (routeER1HatCaseI m) (L_lane m) (u, 0) (routeERho1CaseI m u) ∧
      ((routeER1HatCaseI m)^[routeERho1CaseI m u]) (u, 0) = (routeET1CaseI m u, 0) := by
  have hfr := routeER1CaseI_firstReturn hm heven u
  rw [show routeER1HatCaseI m = routeEPhi1 m ∘ routeER1CaseI m ∘ (routeEPhi1 m).symm from
    funext (routeER1HatCaseI_def m)]
  exact ⟨(isFirstReturnTime_conj_lane_iff (routeEPhi1 m) (fun z ↦ by simp)
      (fun x ↦ by ext <;> simp) _ u _).mpr hfr.1,
    (iterate_conj_lane_eq_iff (routeEPhi1 m) (fun x ↦ by ext <;> simp) _ u _ _).mpr hfr.2⟩

private lemma r1HatCaseII_fr {m : ℕ} (hm : 10 ≤ m) (heven : Even m) (u : ZMod m) :
    IsFirstReturnTime (routeER1HatCaseII m) (L_lane m) (u, 0) (routeERho1CaseII m u) ∧
      ((routeER1HatCaseII m)^[routeERho1CaseII m u]) (u, 0) = (routeET1CaseII m u, 0) := by
  have hfr := routeER1CaseII_firstReturn hm heven u
  rw [show routeER1HatCaseII m = routeEPhi1 m ∘ routeER1CaseII m ∘ (routeEPhi1 m).symm from
    funext (routeER1HatCaseII_def m)]
  exact ⟨(isFirstReturnTime_conj_lane_iff (routeEPhi1 m) (fun z ↦ by simp)
      (fun x ↦ by ext <;> simp) _ u _).mpr hfr.1,
    (iterate_conj_lane_eq_iff (routeEPhi1 m) (fun x ↦ by ext <;> simp) _ u _ _).mpr hfr.2⟩

/-- Induced color-`2` first-return time of `routeEPrimaryDir m` (`6 ≤ m`, `Even m`). -/
theorem routeEPrimary_inducedLaneTime_two {m : ℕ} (hm : 6 ≤ m) (heven : Even m) :
    routeEInducedLaneTime (routeEPrimaryDir m) 2 = routeERho2 m :=
  (induced_pair_eq (by rw [routeEWorkingReturnMap_def, routeEWorkingCoord_two,
    routeEPrimary_returnMap_two hm, ← routeER2XY_eq_conj]) (routeER2XY_firstReturn hm heven)).1
/-- Induced color-`2` lane map of `routeEPrimaryDir m` (`6 ≤ m`, `Even m`). -/
theorem routeEPrimary_inducedLaneMap_two {m : ℕ} (hm : 6 ≤ m) (heven : Even m) :
    routeEInducedLaneMap (routeEPrimaryDir m) 2 = routeET2 m :=
  (induced_pair_eq (by rw [routeEWorkingReturnMap_def, routeEWorkingCoord_two,
    routeEPrimary_returnMap_two hm, ← routeER2XY_eq_conj]) (routeER2XY_firstReturn hm heven)).2
/-- Induced color-`0` first-return time of `routeEPrimaryDir m` (`6 ≤ m`). -/
theorem routeEPrimary_inducedLaneTime_zero {m : ℕ} (hm : 6 ≤ m) :
    routeEInducedLaneTime (routeEPrimaryDir m) 0 = routeERho0CaseI m :=
  (induced_pair_eq (funext fun z ↦ by rw [routeEWorkingReturnMap_apply, routeEWorkingCoord_zero,
    routeEPrimary_returnMap_zero hm, routeER0CaseIXY_conj hm]) (routeER0CaseIXY_firstReturn hm)).1
/-- Induced color-`0` lane map of `routeEPrimaryDir m` (`6 ≤ m`). -/
theorem routeEPrimary_inducedLaneMap_zero {m : ℕ} (hm : 6 ≤ m) :
    routeEInducedLaneMap (routeEPrimaryDir m) 0 = routeET0CaseI m :=
  (induced_pair_eq (funext fun z ↦ by rw [routeEWorkingReturnMap_apply, routeEWorkingCoord_zero,
    routeEPrimary_returnMap_zero hm, routeER0CaseIXY_conj hm]) (routeER0CaseIXY_firstReturn hm)).2
/-- Induced color-`1` first-return time of `routeEPrimaryDir m` (`6 ≤ m`, `Even m`). -/
theorem routeEPrimary_inducedLaneTime_one {m : ℕ} (hm : 6 ≤ m) (heven : Even m) :
    routeEInducedLaneTime (routeEPrimaryDir m) 1 = routeERho1CaseI m :=
  (induced_pair_eq (funext fun z ↦ by rw [routeEWorkingReturnMap_apply, routeEWorkingCoord_one,
    routeEPrimary_returnMap_one hm, routeER1HatCaseI_def]) (r1HatCaseI_fr hm heven)).1
/-- Induced color-`1` lane map of `routeEPrimaryDir m` (`6 ≤ m`, `Even m`). -/
theorem routeEPrimary_inducedLaneMap_one {m : ℕ} (hm : 6 ≤ m) (heven : Even m) :
    routeEInducedLaneMap (routeEPrimaryDir m) 1 = routeET1CaseI m :=
  (induced_pair_eq (funext fun z ↦ by rw [routeEWorkingReturnMap_apply, routeEWorkingCoord_one,
    routeEPrimary_returnMap_one hm, routeER1HatCaseI_def]) (r1HatCaseI_fr hm heven)).2
/-- Induced color-`2` first-return time of `routeEDir m` (`6 ≤ m`, `Even m`). -/
theorem routeEDir_inducedLaneTime_two {m : ℕ} (hm : 6 ≤ m) (heven : Even m) :
    routeEInducedLaneTime (routeEDir m) 2 = routeERho2 m :=
  (induced_pair_eq (by rw [routeEWorkingReturnMap_def, routeEWorkingCoord_two,
    routeEDir_returnMap_two hm, ← routeER2XY_eq_conj]) (routeER2XY_firstReturn hm heven)).1
/-- Induced color-`2` lane map of `routeEDir m` (`6 ≤ m`, `Even m`). -/
theorem routeEDir_inducedLaneMap_two {m : ℕ} (hm : 6 ≤ m) (heven : Even m) :
    routeEInducedLaneMap (routeEDir m) 2 = routeET2 m :=
  (induced_pair_eq (by rw [routeEWorkingReturnMap_def, routeEWorkingCoord_two,
    routeEDir_returnMap_two hm, ← routeER2XY_eq_conj]) (routeER2XY_firstReturn hm heven)).2
/-- Induced color-`1` first-return time of `routeEDir m` in Case I (`6 ≤ m`, `Even m`, `m % 6 ≠ 4`).
-/
theorem routeEDir_inducedLaneTime_one_caseI {m : ℕ} (hm : 6 ≤ m) (heven : Even m)
    (hmod : m % 6 ≠ 4) : routeEInducedLaneTime (routeEDir m) 1 = routeERho1CaseI m :=
  (induced_pair_eq (funext fun z ↦ by rw [routeEWorkingReturnMap_apply, routeEWorkingCoord_one,
    routeEDir_returnMap_one_caseI hm hmod, routeER1HatCaseI_def]) (r1HatCaseI_fr hm heven)).1
/-- Induced color-`1` lane map of `routeEDir m` in Case I (`6 ≤ m`, `Even m`, `m % 6 ≠ 4`). -/
theorem routeEDir_inducedLaneMap_one_caseI {m : ℕ} (hm : 6 ≤ m) (heven : Even m)
    (hmod : m % 6 ≠ 4) : routeEInducedLaneMap (routeEDir m) 1 = routeET1CaseI m :=
  (induced_pair_eq (funext fun z ↦ by rw [routeEWorkingReturnMap_apply, routeEWorkingCoord_one,
    routeEDir_returnMap_one_caseI hm hmod, routeER1HatCaseI_def]) (r1HatCaseI_fr hm heven)).2
/-- Induced color-`1` first-return time of `routeEDir m` in Case II (`6 ≤ m`, `m % 6 = 4`). -/
theorem routeEDir_inducedLaneTime_one_caseII {m : ℕ} (hm : 6 ≤ m) (hmod : m % 6 = 4) :
    routeEInducedLaneTime (routeEDir m) 1 = routeERho1CaseII m :=
  (induced_pair_eq (routeEDir_workingReturnMap_one_caseII hm hmod)
    (r1HatCaseII_fr (by omega) ⟨3 * (m / 6) + 2, by omega⟩)).1
/-- Induced color-`1` lane map of `routeEDir m` in Case II (`6 ≤ m`, `m % 6 = 4`). -/
theorem routeEDir_inducedLaneMap_one_caseII {m : ℕ} (hm : 6 ≤ m) (hmod : m % 6 = 4) :
    routeEInducedLaneMap (routeEDir m) 1 = routeET1CaseII m :=
  (induced_pair_eq (routeEDir_workingReturnMap_one_caseII hm hmod)
    (r1HatCaseII_fr (by omega) ⟨3 * (m / 6) + 2, by omega⟩)).2
/-- Induced color-`0` first-return time of `routeEDir m` in Case I (`6 ≤ m`, `m % 6 ≠ 4`). -/
theorem routeEDir_inducedLaneTime_zero_caseI {m : ℕ} (hm : 6 ≤ m) (hmod : m % 6 ≠ 4) :
    routeEInducedLaneTime (routeEDir m) 0 = routeERho0CaseI m :=
  (induced_pair_eq (funext fun z ↦ by rw [routeEWorkingReturnMap_apply, routeEWorkingCoord_zero,
    routeEDir_returnMap_zero_caseI hm hmod, routeER0CaseIXY_conj hm])
    (routeER0CaseIXY_firstReturn hm)).1
/-- Induced color-`0` lane map of `routeEDir m` in Case I (`6 ≤ m`, `m % 6 ≠ 4`). -/
theorem routeEDir_inducedLaneMap_zero_caseI {m : ℕ} (hm : 6 ≤ m) (hmod : m % 6 ≠ 4) :
    routeEInducedLaneMap (routeEDir m) 0 = routeET0CaseI m :=
  (induced_pair_eq (funext fun z ↦ by rw [routeEWorkingReturnMap_apply, routeEWorkingCoord_zero,
    routeEDir_returnMap_zero_caseI hm hmod, routeER0CaseIXY_conj hm])
    (routeER0CaseIXY_firstReturn hm)).2
/-- Induced color-`0` first-return time of `routeEDir m` in Case II (`6 ≤ m`, `m % 6 = 4`). -/
theorem routeEDir_inducedLaneTime_zero_caseII {m : ℕ} (hm : 6 ≤ m) (hmod : m % 6 = 4) :
    routeEInducedLaneTime (routeEDir m) 0 = routeERho0CaseII m :=
  (induced_pair_eq (funext fun z ↦ by rw [routeEWorkingReturnMap_apply, routeEWorkingCoord_zero,
    routeEDir_returnMap_zero_caseII hm hmod, routeER0CaseIIXY_conj hm])
    (routeER0CaseIIXY_firstReturn (by omega) ⟨3 * (m / 6) + 2, by omega⟩)).1
/-- Induced color-`0` lane map of `routeEDir m` in Case II (`6 ≤ m`, `m % 6 = 4`). -/
theorem routeEDir_inducedLaneMap_zero_caseII {m : ℕ} (hm : 6 ≤ m) (hmod : m % 6 = 4) :
    routeEInducedLaneMap (routeEDir m) 0 = routeET0CaseII m :=
  (induced_pair_eq (funext fun z ↦ by rw [routeEWorkingReturnMap_apply, routeEWorkingCoord_zero,
    routeEDir_returnMap_zero_caseII hm hmod, routeER0CaseIIXY_conj hm])
    (routeER0CaseIIXY_firstReturn (by omega) ⟨3 * (m / 6) + 2, by omega⟩)).2

end InducedLaneMaps

/-! ### 2. Primary Geometry and the First Obstruction -/

section PrimaryObstruction

private lemma remaining_firstReturn_lane {m : ℕ}
    {F : ZMod m × ZMod m → ZMod m × ZMod m} {ρ : ZMod m → ℕ}
    (hρ : ∀ u : ZMod m, IsFirstReturnTime F (L_lane m) (u, 0) (ρ u))
    {T : ZMod m → ZMod m} (hT : ∀ u : ZMod m, (F^[ρ u]) (u, 0) = (T u, 0))
    (u : ZMod m) {j : ℕ} (hj : j < ρ u) :
    IsFirstReturnTime F (L_lane m) ((F^[j]) (u, 0)) (ρ u - j) ∧
      (F^[ρ u - j]) ((F^[j]) (u, 0)) = (T u, 0) := by
  have hstep : ∀ k, (F^[k]) ((F^[j]) (u, 0)) = (F^[k + j]) (u, 0) :=
    fun k ↦ (Function.iterate_add_apply F k j (u, 0)).symm
  refine ⟨⟨by omega, ?_, fun k hk₀ hk ↦ ?_⟩, ?_⟩
  · rw [hstep, Nat.sub_add_cancel hj.le, hT u, mem_L_lane_iff]
  · rw [hstep]; exact (hρ u).not_mem_of_lt (k := k + j) (by omega) (by omega)
  · rw [hstep, Nat.sub_add_cancel hj.le, hT u]

private lemma lane_excursion_bijective {m : ℕ} [NeZero m]
    {F : ZMod m × ZMod m → ZMod m × ZMod m} {ρ : ZMod m → ℕ}
    (hρ : ∀ u : ZMod m, IsFirstReturnTime F (L_lane m) (u, 0) (ρ u))
    {T : ZMod m → ZMod m} (hT : ∀ u : ZMod m, (F^[ρ u]) (u, 0) = (T u, 0))
    (hTbij : Function.Bijective T) (hsum : ∑ u : ZMod m, ρ u = m ^ 2) :
    Function.Bijective (fun p : Σ u : ZMod m, Fin (ρ u) ↦ (F^[p.2.1]) (p.1, 0)) := by
  set g : (Σ u : ZMod m, Fin (ρ u)) → ZMod m × ZMod m := fun p ↦ (F^[p.2.1]) (p.1, 0)
  have hinj : Function.Injective g := by
    rintro ⟨u₁, j₁⟩ ⟨u₂, j₂⟩ hEq
    obtain ⟨hr₁, he₁⟩ := remaining_firstReturn_lane hρ hT u₁ j₁.isLt
    obtain ⟨hr₂, he₂⟩ := remaining_firstReturn_lane hρ hT u₂ j₂.isLt
    change (F^[j₁.1]) (u₁, 0) = (F^[j₂.1]) (u₂, 0) at hEq; rw [hEq] at hr₁ he₁
    have hrem : ρ u₁ - j₁.1 = ρ u₂ - j₂.1 := hr₁.unique hr₂
    have hu : u₁ = u₂ := hTbij.injective (congrArg Prod.fst (he₁.symm.trans (hrem ▸ he₂)))
    subst hu
    have hj : j₁.1 = j₂.1 := by have := j₁.isLt; have := j₂.isLt; omega
    exact Sigma.ext rfl (heq_of_eq (Fin.ext hj))
  refine (Fintype.bijective_iff_injective_and_card g).mpr ⟨hinj, ?_⟩
  rw [Fintype.card_sigma, Fintype.card_prod, ZMod.card, ← sq]; simpa using hsum

/-- If `F : ZMod m × ZMod m → ZMod m × ZMod m` (`[NeZero m]`) has first-return times `ρ` and
bijective induced lane map `T` on `L_lane m` with `∑ u, ρ u = m ^ 2`, then `F` is bijective. -/
theorem bijective_of_firstReturn_lane {m : ℕ} [NeZero m]
    {F : ZMod m × ZMod m → ZMod m × ZMod m}
    (ρ : ZMod m → ℕ) (hρ : ∀ u : ZMod m, IsFirstReturnTime F (L_lane m) (u, 0) (ρ u))
    (T : ZMod m → ZMod m) (hT : ∀ u : ZMod m, (F^[ρ u]) (u, 0) = (T u, 0))
    (hTbij : Function.Bijective T) (hsum : ∑ u : ZMod m, ρ u = m ^ 2) :
    Function.Bijective F := by
  have hg := lane_excursion_bijective hρ hT hTbij hsum
  have hsurj : Function.Surjective F := fun z ↦ by
    obtain ⟨⟨u, ⟨j, _⟩⟩, rfl⟩ := hg.surjective z
    cases j with
    | zero =>
      obtain ⟨u₀, rfl⟩ := hTbij.surjective u
      refine ⟨(F^[ρ u₀ - 1]) (u₀, 0), ?_⟩
      rw [← Function.iterate_succ_apply' F (ρ u₀ - 1),
        show (ρ u₀ - 1).succ = ρ u₀ by have := (hρ u₀).pos; omega, hT u₀]; rfl
    | succ k => exact ⟨(F^[k]) (u, 0), (Function.iterate_succ_apply' F k (u, 0)).symm⟩
  exact ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩

/-- Under the hypotheses of `bijective_of_firstReturn_lane`, `F` and `T` have the same cycle orbit
count. -/
theorem orbitCount_of_firstReturn_lane {m : ℕ} [NeZero m]
    {F : ZMod m × ZMod m → ZMod m × ZMod m}
    (ρ : ZMod m → ℕ) (hρ : ∀ u : ZMod m, IsFirstReturnTime F (L_lane m) (u, 0) (ρ u))
    (T : ZMod m → ZMod m) (hT : ∀ u : ZMod m, (F^[ρ u]) (u, 0) = (T u, 0))
    (hTbij : Function.Bijective T) (hsum : ∑ u : ZMod m, ρ u = m ^ 2) :
    TauCeti.orbitCount
        (Equiv.ofBijective F (bijective_of_firstReturn_lane ρ hρ T hT hTbij hsum)) =
      TauCeti.orbitCount (Equiv.ofBijective T hTbij) := by
  classical
  have hFbij := bijective_of_firstReturn_lane ρ hρ T hT hTbij hsum
  let σ : Equiv.Perm (ZMod m × ZMod m) := Equiv.ofBijective F hFbij
  let σT : Equiv.Perm (ZMod m) := Equiv.ofBijective T hTbij
  have hg := lane_excursion_bijective hρ hT hTbij hsum
  have hmeet : ∀ O ∈ σ.orbitsFinset, ∃ a ∈ O, a ∈ L_lane m := fun O hO ↦ by
    obtain ⟨z, rfl⟩ := Equiv.Perm.mem_orbitsFinset.mp hO
    obtain ⟨⟨u, ⟨j, _⟩⟩, hz⟩ := hg.surjective z
    exact ⟨(u, 0), Equiv.Perm.mem_permOrbit.mpr
      (Equiv.Perm.SameCycle.symm ⟨(j : ℤ), by rw [zpow_natCast, Equiv.Perm.coe_pow]; exact hz⟩),
      rfl⟩
  have hz_eq : ∀ x : L_lane m, (x.1.1, (0 : ZMod m)) = x.1 := fun x ↦ Prod.ext rfl x.2.symm
  have hfr := firstReturn_bijective_and_eq hFbij (L := L_lane m)
    (ρ := fun x : L_lane m ↦ ρ x.1.1) (fun x ↦ hz_eq x ▸ hρ x.1.1)
    (T := laneEquiv m ∘ T ∘ (laneEquiv m).symm) (fun x ↦ (hz_eq x ▸ hT x.1.1).symm)
  have hperm : σ.firstReturn (· ∈ L_lane m) = (laneEquiv m).permCongr σT :=
    Equiv.ext fun x ↦ (hfr.2 x).1.symm
  rw [← Equiv.Perm.card_orbitsFinset σ, ← Finset.filter_eq_self.mpr hmeet,
    ← Equiv.Perm.card_orbitsFinset_firstReturn σ (· ∈ L_lane m),
    Equiv.Perm.card_orbitsFinset, hperm, Equiv.orbitCount_permCongr]

/-- When `6 ≤ m` and `m % 6 = 4`, the Color-`1` Case I return map `routeER1CaseI m` is bijective. -/
theorem routeER1CaseI_bijective_mod4 {m : ℕ} (hm : 6 ≤ m) (hmod : m % 6 = 4) :
    Function.Bijective (routeER1CaseI m) := by
  have : NeZero m := ⟨by omega⟩
  have heven : Even m := ⟨3 * (m / 6) + 2, by omega⟩
  exact bijective_of_firstReturn_lane (routeERho1CaseI m)
    (fun u ↦ (routeER1CaseI_firstReturn hm heven u).1) (routeET1CaseI m)
    (fun u ↦ (routeER1CaseI_firstReturn hm heven u).2)
    (routeET1CaseI_bijective_mod4 hm hmod) (sum_routeERho1CaseI hm)

/-- When `6 ≤ m` and `m % 6 = 4`, `routeER1CaseI m` has `3` cycle orbits. -/
theorem routeER1CaseI_orbitCount_mod4 {m : ℕ} (hm : 6 ≤ m) (hmod : m % 6 = 4) :
    TauCeti.orbitCount
        (Equiv.ofBijective (routeER1CaseI m) (routeER1CaseI_bijective_mod4 hm hmod)) = 3 := by
  have : NeZero m := ⟨by omega⟩
  have heven : Even m := ⟨3 * (m / 6) + 2, by omega⟩
  exact (orbitCount_of_firstReturn_lane (routeERho1CaseI m)
    (fun u ↦ (routeER1CaseI_firstReturn hm heven u).1) (routeET1CaseI m)
    (fun u ↦ (routeER1CaseI_firstReturn hm heven u).2)
    (routeET1CaseI_bijective_mod4 hm hmod) (sum_routeERho1CaseI hm)).trans
      (routeET1CaseI_orbitCount_mod4 hm hmod)

/-- For every even `m ≥ 6`, `routeEPrimaryDir m` is a valid arc-coloring direction assignment. -/
theorem routeEPrimary_isColoring {m : ℕ} (hm : 6 ≤ m) (heven : Even m) :
    (routeEPrimaryDir m).IsColoring := by
  refine (routeEPrimaryDir m).isColoring_of_returnMap_bijective (by omega) fun c ↦ ?_
  rcases (by fin_cases c <;> simp : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl
  · rw [routeEPrimary_returnMap_zero hm]; exact (routeER0CaseI_isSingleCycle hm heven).bijective
  · rw [routeEPrimary_returnMap_one hm]
    exact if hmod : m % 6 = 4 then routeER1CaseI_bijective_mod4 hm hmod
      else (routeER1CaseI_isSingleCycle hm heven hmod).bijective
  · rw [routeEPrimary_returnMap_two hm]; exact (routeER2Formula_isSingleCycle hm heven).bijective

/-- The arc-coloring of `d3Torus m` induced by `routeEPrimaryDir m` for even `m ≥ 6`. -/
noncomputable def routeEPrimaryColoring {m : ℕ} (hm : 6 ≤ m) (heven : Even m) : Coloring m :=
  (routeEPrimaryDir m).toColoring (routeEPrimary_isColoring hm heven)
/-- Definitional unfolding of `routeEPrimaryColoring`. -/
lemma routeEPrimaryColoring_def {m : ℕ} (hm : 6 ≤ m) (heven : Even m) :
    routeEPrimaryColoring hm heven =
      (routeEPrimaryDir m).toColoring (routeEPrimary_isColoring hm heven) := by rfl
/-- Evaluating color `c` of `routeEPrimaryColoring` gives `(routeEPrimaryDir m).colorMap c`. -/
@[simp] theorem routeEPrimaryColoring_perm_apply {m : ℕ} (hm : 6 ≤ m) (heven : Even m)
    (c : Fin 3) (v : Vertex m) :
    (routeEPrimaryColoring hm heven).perm c v = (routeEPrimaryDir m).colorMap c v := by rfl

private lemma returnMap_primaryColoring_eq {m : ℕ} (hm : 6 ≤ m) (heven : Even m) (c : Fin 3) :
    returnMap ((routeEPrimaryColoring hm heven).perm c)
        (layerS_coloring_perm (routeEPrimaryColoring hm heven) c) =
      returnMap ((routeEPrimaryDir m).colorMap c) (layerS_colorMap (routeEPrimaryDir m) c) := by
  rfl

/-- For every even `m ≥ 6`, color `2` of `routeEPrimaryDir m` is a single Hamilton cycle. -/
theorem routeEPrimary_colorMap_two_isSingleCycle {m : ℕ} (hm : 6 ≤ m) (heven : Even m) :
    IsSingleCycle ((routeEPrimaryDir m).colorMap 2) := by
  have : NeZero m := ⟨by omega⟩
  exact (returnMap_isSingleCycle_iff (routeEPrimaryColoring hm heven) 2).mpr
    (by rw [returnMap_primaryColoring_eq, routeEPrimary_returnMap_two hm]
        exact routeER2Formula_isSingleCycle hm heven)

/-- For every even `m ≥ 6`, color `0` of `routeEPrimaryDir m` is a single Hamilton cycle. -/
theorem routeEPrimary_colorMap_zero_isSingleCycle {m : ℕ} (hm : 6 ≤ m) (heven : Even m) :
    IsSingleCycle ((routeEPrimaryDir m).colorMap 0) := by
  have : NeZero m := ⟨by omega⟩
  exact (returnMap_isSingleCycle_iff (routeEPrimaryColoring hm heven) 0).mpr
    (by rw [returnMap_primaryColoring_eq, routeEPrimary_returnMap_zero hm]
        exact routeER0CaseI_isSingleCycle hm heven)

/-- When `6 ≤ m` and `m % 6 = 4`, color `1` of `routeEPrimaryColoring` decomposes into `3` cycles.
-/
theorem routeEPrimaryColoring_orbitCount_one_mod4 {m : ℕ} (hm : 6 ≤ m) (hmod : m % 6 = 4) :
    TauCeti.orbitCount
        ((routeEPrimaryColoring (m := m) hm ⟨3 * (m / 6) + 2, by omega⟩).perm 1) = 3 := by
  have : NeZero m := ⟨by omega⟩
  let heven : Even m := ⟨3 * (m / 6) + 2, by omega⟩
  have hret : returnPerm (routeEPrimaryColoring hm heven) 1 =
      Equiv.ofBijective (routeER1CaseI m) (routeER1CaseI_bijective_mod4 hm hmod) := by
    ext z : 1; rw [returnPerm_apply, returnMap_primaryColoring_eq, routeEPrimary_returnMap_one hm,
      Equiv.ofBijective_apply]
  rw [return_orbitCount_eq, hret, routeER1CaseI_orbitCount_mod4 hm hmod]

/-- When `6 ≤ m` and `m % 6 = 4`, color `1` of `routeEPrimaryDir m` is not a single cycle. -/
theorem routeEPrimary_colorMap_one_not_isSingleCycle_mod4 {m : ℕ} (hm : 6 ≤ m) (hmod : m % 6 = 4) :
    ¬ IsSingleCycle ((routeEPrimaryDir m).colorMap 1) := by
  have : NeZero m := ⟨by omega⟩
  let heven : Even m := ⟨3 * (m / 6) + 2, by omega⟩
  intro hsc; have hH : (routeEPrimaryColoring hm heven).IsHamilton 1 := hsc
  rw [returnMap_isSingleCycle_iff, returnMap_primaryColoring_eq,
    routeEPrimary_returnMap_one hm] at hH
  exact routeER1CaseI_not_isSingleCycle_mod4 hm hmod hH

/-- Primary Route E geometry behavior and first obstruction when `10 ≤ m` and `m % 6 = 4`:
color `2` and color `0` remain Hamiltonian, while color `1` induces `routeET1CaseI m` and splits
into the three closed residue-`3` cycles `spliceBlocksT1PriMod4 m`. -/
theorem routeEPrimary_obstruction {m : ℕ} (hm : 10 ≤ m) (hmod : m % 6 = 4) :
    ((routeEPrimaryDir m).colorMap 2 = (routeEDir m).colorMap 2 ∧
        routeEInducedLaneMap (routeEPrimaryDir m) 2 = routeET2 m ∧
        IsSingleCycle ((routeEPrimaryDir m).colorMap 2)) ∧
      (routeEInducedLaneMap (routeEPrimaryDir m) 0 = routeET0CaseI m ∧
        SpliceDecomposition (spliceBlocksT0CaseI m)
          (routeEInducedLaneMap (routeEPrimaryDir m) 0) cycle4 ∧
        IsSingleCycle ((routeEPrimaryDir m).colorMap 0)) ∧
      (routeEInducedLaneMap (routeEPrimaryDir m) 1 = routeET1CaseI m ∧
        SpliceDecomposition (spliceBlocksT1PriMod4 m)
          (routeEInducedLaneMap (routeEPrimaryDir m) 1) 1 ∧
        (∀ j : Fin 3,
          (⟨fun x y ↦ y = routeEInducedLaneMap (routeEPrimaryDir m) 1 x⟩ :
            Digraph (ZMod m)).IsDirectedCycle (spliceBlocksT1PriMod4 m j)) ∧
        TauCeti.orbitCount
          ((routeEPrimaryColoring (m := m) (by omega) ⟨3 * (m / 6) + 2, by omega⟩).perm 1) = 3 ∧
        ¬ IsSingleCycle ((routeEPrimaryDir m).colorMap 1)) := by
  have hm6 : 6 ≤ m := by omega
  have heven : Even m := ⟨3 * (m / 6) + 2, by omega⟩
  have hT0 := routeEPrimary_inducedLaneMap_zero hm6
  have hT1 := routeEPrimary_inducedLaneMap_one hm6 heven
  exact ⟨⟨(routeEDir_colorMap_two_eq_primary hm6).symm,
      routeEPrimary_inducedLaneMap_two hm6 heven,
      routeEPrimary_colorMap_two_isSingleCycle hm6 heven⟩,
    ⟨hT0, hT0 ▸ routeET0CaseI_splice hm6 heven,
      routeEPrimary_colorMap_zero_isSingleCycle hm6 heven⟩,
    ⟨hT1, hT1 ▸ routeET1CaseI_splice_mod4 hm6 hmod,
      fun j ↦ hT1 ▸ routeET1CaseI_isDirectedCycle_mod4 hm6 hmod j,
      routeEPrimaryColoring_orbitCount_one_mod4 hm6 hmod,
      routeEPrimary_colorMap_one_not_isSingleCycle_mod4 hm6 hmod⟩⟩

end PrimaryObstruction

/-! ### 3. Boundary No-Go Without the Case II Repair Family -/

section BoundaryNoGo

private noncomputable abbrev bngMap1 (m : ℕ) := routeEWorkingReturnMap (routeEBoundaryNoGoDir m) 1
private noncomputable abbrev bngMap0 (m : ℕ) := routeEWorkingReturnMap (routeEBoundaryNoGoDir m) 0
private lemma vnat {m a : ℕ} (ha : a < m) : ((a : ℕ) : ZMod m).val = a := by
  have : NeZero m := ⟨by omega⟩; exact ZMod.val_natCast_of_lt ha
private lemma natCast_ne_zero {m : ℕ} (k : ℕ) (hk0 : 0 < k) (hkm : k < m) :
    ((k : ℕ) : ZMod m) ≠ 0 := fun h ↦ by
  have hv := congrArg ZMod.val h; rw [vnat hkm, ZMod.val_zero] at hv; omega
private lemma false_of_zmod_eq {m : ℕ} {a b : ZMod m} (h : a = b) (k : ℕ)
    (hk0 : 0 < k) (hkm : k < m) (hsub : a - b = ((k : ℕ) : ZMod m) := by push_cast; ring) :
    False := natCast_ne_zero k hk0 hkm (by rw [← hsub, h, sub_self])
private lemma zne_of {m : ℕ} (a b : ZMod m) (k : ℕ) (hk0 : 0 < k) (hkm : k < m)
    (hsub : a - b = ((k : ℕ) : ZMod m) := by push_cast; ring) : a ≠ b :=
  fun h ↦ false_of_zmod_eq h k hk0 hkm hsub

private lemma add_self_ne_neg_one {m : ℕ} (hm : 2 ≤ m) (heven : Even m) (x : ZMod m) :
    x + x ≠ -1 := fun hs ↦ by
  obtain ⟨q, rfl⟩ := heven; have : NeZero (q + q) := ⟨by omega⟩
  have hdvd : q + q ∣ x.val + x.val + 1 := by
    rw [← ZMod.natCast_eq_zero_iff]; push_cast; rw [ZMod.natCast_zmod_val, hs]; ring
  obtain ⟨c, hc⟩ : 2 ∣ x.val + x.val + 1 := dvd_trans ⟨q, by omega⟩ hdvd; omega

private lemma notMem_add_zero {m : ℕ} (hm : 6 ≤ m) (i : ZMod m) :
    (p0Param m (i, 0)).1 ∉ routeEY210Add m := by
  rw [p0Param_mem_routeEY210Add_iff hm]; rintro (⟨_, hk1, _⟩ | h | h)
  · rw [ZMod.val_zero] at hk1; omega
  · exact false_of_zmod_eq (Prod.mk.inj h).2 2 (by omega) (by omega)
  · exact false_of_zmod_eq (Prod.mk.inj h).2 1 (by omega) (by omega)

private lemma notMem_add_of_fst_ne {m : ℕ} (hm : 6 ≤ m) {i k : ZMod m}
    (h1 : i ≠ 1) (h2 : i ≠ 2) : (p0Param m (i, k)).1 ∉ routeEY210Add m := by
  rw [p0Param_mem_routeEY210Add_iff hm]; rintro (⟨hi, _, _⟩ | h | h)
  exacts [h1 hi, h2 (Prod.mk.inj h).1, h2 (Prod.mk.inj h).1]

private lemma seg_step_lane {m : ℕ} {F : ZMod m × ZMod m → ZMod m × ZMod m}
    {z w : ZMod m × ZMod m} (hz : z.2 ≠ 0) (hF : F z = w) :
    (F^[1]) z = w ∧ ∀ j < 1, (F^[j]) z ∉ L_lane m :=
  ⟨by simpa using hF, fun j hj ↦ by
    obtain rfl : j = 0 := by omega
    rw [Function.iterate_zero_apply, mem_L_lane_iff]; exact hz⟩

private lemma seg_comp_lane {X : Type*} {F : X → X} {L : Set X} {z w u : X} {n₁ n₂ : ℕ}
    (h1 : (F^[n₁]) z = w ∧ ∀ j < n₁, (F^[j]) z ∉ L)
    (h2 : (F^[n₂]) w = u ∧ ∀ j < n₂, (F^[j]) w ∉ L) :
    (F^[n₁ + n₂]) z = u ∧ ∀ j < n₁ + n₂, (F^[j]) z ∉ L := by
  refine ⟨by rw [add_comm n₁ n₂, Function.iterate_add_apply, h1.1, h2.1], fun j hj ↦ ?_⟩
  by_cases hlt : j < n₁
  · exact h1.2 j hlt
  · rw [show j = (j - n₁) + n₁ by omega, Function.iterate_add_apply, h1.1]
    exact h2.2 (j - n₁) (by omega)

private lemma climb_seg {m : ℕ} {F : ZMod m × ZMod m → ZMod m × ZMod m} (u : ZMod m)
    (a k : ℕ) (ha : 0 < a) (hak : a + k ≤ m)
    (hstep : ∀ j < k, F (u, ((a + j : ℕ) : ZMod m)) = (u, ((a + j + 1 : ℕ) : ZMod m))) :
    (F^[k]) (u, ((a : ℕ) : ZMod m)) = (u, ((a + k : ℕ) : ZMod m)) ∧
      ∀ j < k, (F^[j]) (u, ((a : ℕ) : ZMod m)) ∉ L_lane m := by
  have hrun : ∀ j ≤ k, (F^[j]) (u, ((a : ℕ) : ZMod m)) = (u, ((a + j : ℕ) : ZMod m)) := by
    intro j; induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj; rw [Function.iterate_succ_apply', ih (by omega), hstep j (by omega)]
      simp only [add_assoc]
  exact ⟨hrun k le_rfl, fun j hj ↦ by
    rw [hrun j hj.le, mem_L_lane_iff]; exact natCast_ne_zero (a + j) (by omega) (by omega)⟩

private lemma firstReturn_of_first_and_seg {m : ℕ} {F : ZMod m × ZMod m → ZMod m × ZMod m}
    {z₀ z₁ : ZMod m × ZMod m} {v : ZMod m} {n r : ℕ}
    (h0 : F z₀ = z₁) (hseg : (F^[n]) z₁ = (v, 0) ∧ ∀ j < n, (F^[j]) z₁ ∉ L_lane m)
    (hr : r = n + 1) : IsFirstReturnTime F (L_lane m) z₀ r ∧ (F^[r]) z₀ = (v, 0) := by
  subst hr; have hret : (F^[n + 1]) z₀ = (v, 0) := by rw [Function.iterate_succ_apply, h0, hseg.1]
  refine ⟨⟨Nat.succ_pos n, by rw [hret, mem_L_lane_iff], fun k hk₀ hk ↦ ?_⟩, hret⟩
  rw [show k = (k - 1) + 1 by omega, Function.iterate_succ_apply, h0]
  exact hseg.2 (k - 1) (by omega)

private lemma not_injective_of_firstReturn_collision {m : ℕ}
    {F : ZMod m × ZMod m → ZMod m × ZMod m} {u₁ u₂ v : ZMod m} {r₁ r₂ : ℕ} (hne : u₁ ≠ u₂)
    (hr₁ : IsFirstReturnTime F (L_lane m) (u₁, 0) r₁) (he₁ : (F^[r₁]) (u₁, 0) = (v, 0))
    (hr₂ : IsFirstReturnTime F (L_lane m) (u₂, 0) r₂) (he₂ : (F^[r₂]) (u₂, 0) = (v, 0)) :
    ¬ Function.Injective F := fun hinj ↦ by
  have hp₁ := hr₁.pos; have hp₂ := hr₂.pos
  rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
  · have hpt := (hinj.iterate r₁) (by
      rw [he₁, ← Function.iterate_add_apply, Nat.add_sub_of_le hlt.le, he₂] :
        (F^[r₁]) (u₁, 0) = (F^[r₁]) ((F^[r₂ - r₁]) (u₂, 0)))
    exact hr₂.not_mem_of_lt (k := r₂ - r₁) (by omega) (by omega) (by rw [← hpt, mem_L_lane_iff])
  · exact hne (congrArg Prod.fst ((hinj.iterate r₁) (he₁.trans he₂.symm)))
  · have hpt := (hinj.iterate r₂) (by
      rw [he₂, ← Function.iterate_add_apply, Nat.add_sub_of_le hgt.le, he₁] :
        (F^[r₂]) (u₂, 0) = (F^[r₂]) ((F^[r₁ - r₂]) (u₁, 0)))
    exact hr₁.not_mem_of_lt (k := r₁ - r₂) (by omega) (by omega) (by rw [← hpt, mem_L_lane_iff])

private lemma bng_working_one_of_notMem {m : ℕ} (hm : 6 ≤ m) {u t : ZMod m}
    (hnot : (p0Param m (u + t, t)).1 ∉ routeEY210Add m) :
    bngMap1 m (u, t) = routeER1HatCaseII m (u, t) := by
  unfold bngMap1; rw [routeEWorkingReturnMap_apply, routeEWorkingCoord_one, routeER1HatCaseII_def,
    routeEPhi1_symm_apply, routeEBoundaryNoGo_returnMap_one_of_notMem_add hm hnot]

private lemma bng_working_one_of_mem {m : ℕ} (hm : 6 ≤ m) {u t : ZMod m}
    (hmem : (p0Param m (u + t, t)).1 ∈ routeEY210Add m) : bngMap1 m (u, t) = (u, t + 1) := by
  unfold bngMap1; rw [routeEWorkingReturnMap_apply, routeEWorkingCoord_one, routeEPhi1_symm_apply,
    routeEBoundaryNoGo_returnMap_one_of_mem_add hm hmem, routeEPhi1_apply]; ext <;> ring

private lemma bng_one_lane_one_firstReturn {m : ℕ} (hm : 6 ≤ m) :
    IsFirstReturnTime (bngMap1 m) (L_lane m) (1, 0) 1 ∧ ((bngMap1 m)^[1]) (1, 0) = (3, 0) := by
  have hstep : bngMap1 m (1, 0) = (3, 0) := by
    rw [bng_working_one_of_notMem hm (by rw [add_zero]; exact notMem_add_zero hm 1),
      routeER1HatCaseII_def, routeEPhi1_symm_apply, add_zero, routeER1CaseII_apply_one_zero,
      routeEPhi1_apply]; ext <;> ring
  exact ⟨⟨Nat.zero_lt_one, by simpa [mem_L_lane_iff] using congrArg Prod.snd hstep,
    fun _ _ hk ↦ by omega⟩, hstep⟩

private lemma bng_one_zero_climb_step {m : ℕ} (hm : 10 ≤ m) (heven : Even m) {t : ℕ}
    (ht1 : 1 ≤ t) (ht2 : t ≤ m - 2) :
    bngMap1 m (0, ((t : ℕ) : ZMod m)) = (0, ((t + 1 : ℕ) : ZMod m)) := by
  have hm6 : 6 ≤ m := by omega
  by_cases hmem : (p0Param m ((0 : ZMod m) + (t : ZMod m), (t : ZMod m))).1 ∈ routeEY210Add m
  · rw [bng_working_one_of_mem hm6 hmem]; push_cast; rfl
  · have ht_ne1 : t ≠ 1 := fun h1 ↦ hmem <| by
      subst h1; rw [zero_add, Nat.cast_one, p0Param_mem_routeEY210Add_iff hm6]
      exact .inl ⟨rfl, by rw [zmod_val_one (m := m) (by omega)],
        by rw [zmod_val_one (m := m) (by omega)]; omega⟩
    have hvalt : ((t : ℕ) : ZMod m).val = t := vnat (by omega)
    rw [bng_working_one_of_notMem hm6 hmem, routeER1HatCaseII_outside_defect]
    · push_cast; rfl
    · intro hd
      rcases routeEDefect1CaseII_subset m hd with ((h0 | hsum) | h1) | hiso
      · exact natCast_ne_zero (m := m) t (by omega) (by omega) (by simpa using h0)
      · exact add_self_ne_neg_one (by omega) heven (t : ZMod m) (by simpa [two_mul] using hsum)
      · have hv := congrArg ZMod.val (show ((t : ℕ) : ZMod m) = 1 by simpa using h1)
        rw [hvalt, zmod_val_one (m := m) (by omega)] at hv; omega
      · rw [Finset.mem_coe, mem_routeEIso1CaseII_iff] at hiso
        rcases hiso with h | h | h | h | h | h | h
        exacts [natCast_ne_zero (m := m) t (by omega) (by omega) (Prod.mk.inj h).2,
          false_of_zmod_eq (Prod.mk.inj h).1.symm 1 (by omega) (by omega),
          false_of_zmod_eq (Prod.mk.inj h).1 2 (by omega) (by omega),
          by have hv := congrArg ZMod.val (Prod.mk.inj h).2
             rw [hvalt, zmod_val_neg_one (m := m) (by omega)] at hv; omega,
          false_of_zmod_eq (Prod.mk.inj h).1.symm 4 (by omega) (by omega),
          false_of_zmod_eq (Prod.mk.inj h).1.symm 3 (by omega) (by omega),
          false_of_zmod_eq (Prod.mk.inj h).1 3 (by omega) (by omega)]

private lemma bng_one_lane_neg_one_firstReturn {m : ℕ} (hm : 10 ≤ m) (heven : Even m) :
    IsFirstReturnTime (bngMap1 m) (L_lane m) (-1, 0) (m + 3) ∧
      ((bngMap1 m)^[m + 3]) (-1, 0) = (3, 0) := by
  have hm6 : 6 ≤ m := by omega
  have hyn1 : (-1 : ZMod m) ≠ 0 := (zne_of 0 (-1) 1 (by omega) (by omega)).symm
  have hs0 : bngMap1 m (-1, 0) = (-1, 1) := by
    rw [bng_working_one_of_notMem hm6 (by rw [add_zero]; exact notMem_add_zero hm6 (-1)),
      routeER1HatCaseII_outside_defect, zero_add]
    intro hd; simp only [mem_routeEDefect1CaseII_iff, routeEPhi1_symm_apply, add_zero] at hd
    rcases hd with (⟨_, _, hi2⟩ | h | h | h | h) | (⟨h0, _, _⟩ | ⟨h1, _, _⟩ | h | h | h)
    exacts [by rw [zmod_val_neg_one (m := m) (by omega)] at hi2; omega, hyn1 (Prod.mk.inj h).1,
      false_of_zmod_eq (Prod.mk.inj h).1.symm 2 (by omega) (by omega),
      false_of_zmod_eq (Prod.mk.inj h).1 1 (by omega) (by omega), hyn1.symm (Prod.mk.inj h).2,
      hyn1 h0, false_of_zmod_eq h1.symm 2 (by omega) (by omega),
      false_of_zmod_eq (Prod.mk.inj h).1.symm 3 (by omega) (by omega),
      false_of_zmod_eq (Prod.mk.inj h).1.symm 3 (by omega) (by omega),
      false_of_zmod_eq (Prod.mk.inj h).1 1 (by omega) (by omega)]
  have hs1 : ((bngMap1 m)^[1]) (-1, 1) = (0, ((1 : ℕ) : ZMod m)) ∧
      ∀ j < 1, ((bngMap1 m)^[j]) (-1, 1) ∉ L_lane m := by
    refine seg_step_lane (zne_of 1 0 1 (by omega) (by omega)) ?_
    have hnot : (p0Param m ((-1 : ZMod m) + 1, 1)).1 ∉ routeEY210Add m := by
      rw [neg_add_cancel]; exact notMem_add_of_fst_ne hm6 (zne_of 1 0 1 (by omega) (by omega)).symm
        (zne_of 2 0 2 (by omega) (by omega)).symm
    rw [bng_working_one_of_notMem hm6 hnot, routeER1HatCaseII_def, routeEPhi1_symm_apply,
      neg_add_cancel, routeER1CaseII_apply_branch2 hm6 (.inl ⟨rfl,
        by rw [zmod_val_one (m := m) (by omega)],
        by rw [zmod_val_one (m := m) (by omega)]; omega⟩), routeEPhi1_apply]; ext <;> simp
  have hc0 := climb_seg (F := bngMap1 m) 0 1 (m - 2) (by omega) (by omega)
    fun j hj ↦ bng_one_zero_climb_step hm heven (t := 1 + j) (by omega) (by omega)
  rw [show 1 + (m - 2) = m - 1 by omega, zmod_natCast_sub_one (by omega)] at hc0
  have hs2 : ((bngMap1 m)^[1]) (0, -1) = (2, -1) ∧
      ∀ j < 1, ((bngMap1 m)^[j]) (0, -1) ∉ L_lane m := by
    refine seg_step_lane hyn1 ?_
    have hnot : (p0Param m ((0 : ZMod m) + -1, -1)).1 ∉ routeEY210Add m := by
      rw [zero_add]; exact notMem_add_of_fst_ne hm6 (zne_of 1 (-1) 2 (by omega) (by omega)).symm
        (zne_of 2 (-1) 3 (by omega) (by omega)).symm
    rw [bng_working_one_of_notMem hm6 hnot, routeER1HatCaseII_def, routeEPhi1_symm_apply,
      zero_add, routeER1CaseII_apply_neg_one_neg_one, routeEPhi1_apply]; ext <;> ring
  have hs3 : ((bngMap1 m)^[1]) (2, -1) = (3, -1) ∧
      ∀ j < 1, ((bngMap1 m)^[j]) (2, -1) ∉ L_lane m := by
    refine seg_step_lane hyn1 ?_
    have h2n1 : (2 : ZMod m) + -1 = 1 := by ring
    have hnot : (p0Param m ((2 : ZMod m) + -1, -1)).1 ∉ routeEY210Add m := by
      rw [h2n1, p0Param_mem_routeEY210Add_iff hm6]; rintro (⟨_, _, hk3⟩ | h | h)
      · rw [zmod_val_neg_one (m := m) (by omega)] at hk3; omega
      all_goals exact false_of_zmod_eq (Prod.mk.inj h).1.symm 1 (by omega) (by omega)
    rw [bng_working_one_of_notMem hm6 hnot, routeER1HatCaseII_def, routeEPhi1_symm_apply,
      h2n1, routeER1CaseII_apply_i_one hm6 rfl hyn1, routeEPhi1_apply]; ext <;> ring
  have hs4 : ((bngMap1 m)^[1]) (3, -1) = (3, 0) ∧
      ∀ j < 1, ((bngMap1 m)^[j]) (3, -1) ∉ L_lane m := by
    refine seg_step_lane hyn1 ?_
    have hmem : (p0Param m ((3 : ZMod m) + -1, -1)).1 ∈ routeEY210Add m := by
      rw [show (3 : ZMod m) + -1 = 2 by ring, p0Param_mem_routeEY210Add_iff hm6]
      exact .inr (.inr rfl)
    rw [bng_working_one_of_mem hm6 hmem]; ext <;> ring
  exact firstReturn_of_first_and_seg hs0
    (seg_comp_lane hs1 (seg_comp_lane hc0 (seg_comp_lane hs2 (seg_comp_lane hs3 hs4)))) (by omega)

/-- For `6 ≤ m`, lane `1` of color `1` in `routeEBoundaryNoGoDir m` returns in `1` step. -/
theorem routeEBoundaryNoGo_inducedLaneTime_one_one {m : ℕ} (hm : 6 ≤ m) :
    routeEInducedLaneTime (routeEBoundaryNoGoDir m) 1 1 = 1 :=
  firstReturnLaneTime_eq_of_isFirstReturnTime (bng_one_lane_one_firstReturn hm).1
/-- For `6 ≤ m`, lane `1` of color `1` in `routeEBoundaryNoGoDir m` maps to `3`. -/
theorem routeEBoundaryNoGo_inducedLaneMap_one_one {m : ℕ} (hm : 6 ≤ m) :
    routeEInducedLaneMap (routeEBoundaryNoGoDir m) 1 1 = 3 :=
  firstReturnLaneMap_eq_of_isFirstReturnTime
    (bng_one_lane_one_firstReturn hm).1 (bng_one_lane_one_firstReturn hm).2
/-- For even `10 ≤ m`, lane `-1` of color `1` in `routeEBoundaryNoGoDir m` returns in `m + 3`
steps. -/
theorem routeEBoundaryNoGo_inducedLaneTime_one_neg_one {m : ℕ} (hm : 10 ≤ m) (heven : Even m) :
    routeEInducedLaneTime (routeEBoundaryNoGoDir m) 1 (-1) = m + 3 :=
  firstReturnLaneTime_eq_of_isFirstReturnTime (bng_one_lane_neg_one_firstReturn hm heven).1
/-- For even `10 ≤ m`, lane `-1` of color `1` in `routeEBoundaryNoGoDir m` maps to `3`. -/
theorem routeEBoundaryNoGo_inducedLaneMap_one_neg_one {m : ℕ} (hm : 10 ≤ m) (heven : Even m) :
    routeEInducedLaneMap (routeEBoundaryNoGoDir m) 1 (-1) = 3 :=
  firstReturnLaneMap_eq_of_isFirstReturnTime
    (bng_one_lane_neg_one_firstReturn hm heven).1 (bng_one_lane_neg_one_firstReturn hm heven).2

/-- For even `10 ≤ m`, the color-`1` induced lane map of `routeEBoundaryNoGoDir m` is not
injective. -/
theorem routeEBoundaryNoGo_inducedLaneMap_one_not_injective {m : ℕ} (hm : 10 ≤ m)
    (heven : Even m) : ¬ Function.Injective (routeEInducedLaneMap (routeEBoundaryNoGoDir m) 1) :=
  fun hinj ↦ false_of_zmod_eq
    (hinj ((routeEBoundaryNoGo_inducedLaneMap_one_one (by omega)).trans
      (routeEBoundaryNoGo_inducedLaneMap_one_neg_one hm heven).symm)) 2 (by omega) (by omega)

/-- For even `10 ≤ m`, the color-`1` return map of `routeEBoundaryNoGoDir m` is not bijective. -/
theorem routeEBoundaryNoGo_returnMap_one_not_bijective {m : ℕ} (hm : 10 ≤ m) (heven : Even m) :
    ¬ Function.Bijective (returnMap ((routeEBoundaryNoGoDir m).colorMap 1)
      (layerS_colorMap (routeEBoundaryNoGoDir m) 1)) := fun hbij ↦
  not_injective_of_firstReturn_collision (zne_of 1 (-1) 2 (by omega) (by omega))
    (bng_one_lane_one_firstReturn (by omega)).1 (bng_one_lane_one_firstReturn (by omega)).2
    (bng_one_lane_neg_one_firstReturn hm heven).1 (bng_one_lane_neg_one_firstReturn hm heven).2
    ((routeEWorkingCoord 1 m).bijective.comp
      (hbij.comp (routeEWorkingCoord 1 m).symm.bijective)).injective

private lemma bng_working_zero_of_notMem {m : ℕ} (hm : 6 ≤ m) {u t : ZMod m}
    (hnot : (p0Param m (u - 2 * t, t)).1 ∉ routeEY210Add m) :
    bngMap0 m (u, t) = routeER0CaseIIXY m (u, t) := by
  unfold bngMap0; rw [routeEWorkingReturnMap_apply, routeEWorkingCoord_zero,
    ← routeER0CaseIIXY_conj hm (u, t), routeEPhi0_symm_apply,
    routeEBoundaryNoGo_returnMap_zero_of_notMem_add hm hnot]

private lemma bng_working_zero_hat_of_notMem {m : ℕ} (hm : 6 ≤ m) {u t : ZMod m}
    (hnot : (p0Param m (u - 2 * t, t)).1 ∉ routeEY210Add m) :
    bngMap0 m (u, t) = routeER0HatCaseII m (u, t) := by
  unfold bngMap0; rw [routeEWorkingReturnMap_apply, routeEWorkingCoord_zero, routeER0HatCaseII_def,
    routeEPhi0_symm_apply, routeEBoundaryNoGo_returnMap_zero_of_notMem_add hm hnot]

private lemma bng_working_zero_of_mem {m : ℕ} (hm : 6 ≤ m) {u t : ZMod m}
    (hmem : (p0Param m (u - 2 * t, t)).1 ∈ routeEY210Add m) (hne : (u - 2 * t, t) ≠ (2, -1)) :
    bngMap0 m (u, t) = (u, t + 1) := by
  unfold bngMap0; rw [routeEWorkingReturnMap_apply, routeEWorkingCoord_zero, routeEPhi0_symm_apply,
    routeEBoundaryNoGo_returnMap_zero_of_mem_add hm hmem,
    ite_eq_right_iff.mpr fun h ↦ absurd h hne, routeEPhi0_apply]; ext <;> ring

private lemma bng_zero_four_climb_step {m : ℕ} (hm : 10 ≤ m) {t : ℕ}
    (ht4 : 4 ≤ t) (ht1 : t ≤ m - 1) :
    bngMap0 m (4, ((t : ℕ) : ZMod m)) = (4, ((t + 1 : ℕ) : ZMod m)) := by
  have hm6 : 6 ≤ m := by omega
  have hvalt : ((t : ℕ) : ZMod m).val = t := vnat (by omega)
  by_cases hmem : (p0Param m ((4 : ZMod m) - 2 * (t : ZMod m), (t : ZMod m))).1 ∈ routeEY210Add m
  · rw [bng_working_zero_of_mem hm6 hmem]; · push_cast; rfl
    · intro h; rcases Prod.mk.inj h with ⟨h1, h2⟩
      exact false_of_zmod_eq (calc
        (4 : ZMod m) = (4 - 2 * (t : ZMod m)) + 2 * (t : ZMod m) := by ring
        _ = 2 + 2 * (-1) := by rw [h1, h2]
        _ = 0 := by ring) 4 (by omega) (by omega)
  · rw [bng_working_zero_hat_of_notMem hm6 hmem, routeER0HatCaseII_outside_defect]
    · push_cast; rfl
    · intro hd
      rcases routeEDefect0CaseII_subset m hd with ((ht0 | ht3) | hline) | hiso
      · exact natCast_ne_zero t (by omega) (by omega) ht0
      · have hv := congrArg ZMod.val (show ((t : ℕ) : ZMod m) = ((3 : ℕ) : ZMod m) by
          calc ((t : ℕ) : ZMod m) = ((t : ℕ) : ZMod m) + 1 - 1 := by ring
            _ = 4 - 1 := by rw [← ht3]
            _ = ((3 : ℕ) : ZMod m) := by norm_num)
        rw [hvalt, vnat (by omega)] at hv; omega
      · change (4 : ZMod m) = 1 + 2 * ((t : ℕ) : ZMod m) at hline
        have htm1 : t ≠ m - 1 := fun e ↦ by
          subst e; rw [zmod_natCast_sub_one (by omega)] at hline
          exact false_of_zmod_eq hline 5 (by omega) (by omega)
        have htm2 : t ≠ m - 2 := fun e ↦ by
          subst e; rw [zmod_natCast_sub_two (by omega)] at hline
          exact false_of_zmod_eq hline 7 (by omega) (by omega)
        exact hmem ((p0Param_mem_routeEY210Add_iff hm6 _ _).mpr
          (.inl ⟨by rw [hline]; ring, by rw [hvalt]; omega, by rw [hvalt]; omega⟩))
      · rw [Finset.mem_coe, mem_routeEIso0CaseII_iff] at hiso
        rcases hiso with h | h | h | h | h | h | h | h | h
        exacts [false_of_zmod_eq (Prod.mk.inj h).1 4 (by omega) (by omega),
          false_of_zmod_eq (Prod.mk.inj h).1 3 (by omega) (by omega),
          false_of_zmod_eq (Prod.mk.inj h).1 5 (by omega) (by omega),
          false_of_zmod_eq (Prod.mk.inj h).1 6 (by omega) (by omega),
          false_of_zmod_eq (Prod.mk.inj h).1 4 (by omega) (by omega),
          false_of_zmod_eq (Prod.mk.inj h).1 6 (by omega) (by omega),
          false_of_zmod_eq (Prod.mk.inj h).1 6 (by omega) (by omega),
          false_of_zmod_eq (Prod.mk.inj h).1 7 (by omega) (by omega),
          false_of_zmod_eq (Prod.mk.inj h).1 4 (by omega) (by omega)]

private lemma bng_zero_tail_from_three_two {m : ℕ} (hm : 10 ≤ m) :
    ((bngMap0 m)^[m - 3]) (3, 2) = (4, 0) ∧
      ∀ j < m - 3, ((bngMap0 m)^[j]) (3, 2) ∉ L_lane m := by
  have hm6 : 6 ≤ m := by omega
  have hs0 : ((bngMap0 m)^[1]) (3, 2) = (4, ((4 : ℕ) : ZMod m)) ∧
      ∀ j < 1, ((bngMap0 m)^[j]) (3, 2) ∉ L_lane m := by
    refine seg_step_lane (zne_of 2 0 2 (by omega) (by omega)) ?_
    have hnot : (p0Param m ((3 : ZMod m) - 2 * 2, 2)).1 ∉ routeEY210Add m := by
      rw [show (3 : ZMod m) - 2 * 2 = -1 by ring]
      exact notMem_add_of_fst_ne hm6 (zne_of 1 (-1) 2 (by omega) (by omega)).symm
        (zne_of 2 (-1) 3 (by omega) (by omega)).symm
    rw [bng_working_zero_of_notMem hm6 hnot,
      routeER0CaseIIXY_apply_branchA hm6 (z := (3, 2)) (by ring)
        (fun h ↦ false_of_zmod_eq (Prod.mk.inj h).2 2 (by omega) (by omega))
        (fun h ↦ false_of_zmod_eq (Prod.mk.inj h).2 3 (by omega) (by omega))]; ext <;> norm_num
  have hc0 := climb_seg (F := bngMap0 m) 4 4 (m - 4) (by omega) (by omega)
    fun j hj ↦ bng_zero_four_climb_step hm (t := 4 + j) (by omega) (by omega)
  rw [show 4 + (m - 4) = m by omega, ZMod.natCast_self] at hc0
  have htot := seg_comp_lane hs0 hc0; rwa [show 1 + (m - 4) = m - 3 by omega] at htot

private lemma bng_zero_lane_one_firstReturn {m : ℕ} (hm : 10 ≤ m) :
    IsFirstReturnTime (bngMap0 m) (L_lane m) (1, 0) (m - 2) ∧
      ((bngMap0 m)^[m - 2]) (1, 0) = (4, 0) := by
  have hm6 : 6 ≤ m := by omega
  have hs0 : bngMap0 m (1, 0) = (3, 2) := by
    rw [bng_working_zero_of_notMem hm6 (by rw [mul_zero, sub_zero]; exact notMem_add_zero hm6 1),
      routeER0CaseIIXY_apply_branchR hm6 (.inl ⟨by ring, by rw [ZMod.val_zero]; omega⟩)]
    ext <;> ring
  exact firstReturn_of_first_and_seg hs0 (bng_zero_tail_from_three_two hm) (by omega)

private lemma bng_zero_lane_two_firstReturn {m : ℕ} (hm : 10 ≤ m) :
    IsFirstReturnTime (bngMap0 m) (L_lane m) (2, 0) (m - 1) ∧
      ((bngMap0 m)^[m - 1]) (2, 0) = (4, 0) := by
  have hm6 : 6 ≤ m := by omega
  have hs0 : bngMap0 m (2, 0) = (3, 1) := by
    rw [bng_working_zero_of_notMem hm6 (by rw [mul_zero, sub_zero]; exact notMem_add_zero hm6 2),
      routeER0CaseIIXY_apply_branchB hm6 (.inl ⟨rfl, by rw [zmod_val_two (m := m) (by omega)],
        by rw [zmod_val_two (m := m) (by omega)]; omega⟩)]; ext <;> ring
  have hs1 : ((bngMap0 m)^[1]) (3, 1) = (3, 2) ∧
      ∀ j < 1, ((bngMap0 m)^[j]) (3, 1) ∉ L_lane m := by
    refine seg_step_lane (zne_of 1 0 1 (by omega) (by omega)) ?_
    have h3m2 : (3 : ZMod m) - 2 * 1 = 1 := by ring
    have hmem : (p0Param m ((3 : ZMod m) - 2 * 1, 1)).1 ∈ routeEY210Add m := by
      rw [h3m2, p0Param_mem_routeEY210Add_iff hm6]
      exact .inl ⟨rfl, by rw [zmod_val_one (m := m) (by omega)],
        by rw [zmod_val_one (m := m) (by omega)]; omega⟩
    rw [bng_working_zero_of_mem hm6 hmem
      (fun h ↦ false_of_zmod_eq (Prod.mk.inj h).1.symm 1 (by omega) (by omega))]; ext <;> norm_num
  exact firstReturn_of_first_and_seg hs0
    (seg_comp_lane hs1 (bng_zero_tail_from_three_two hm)) (by omega)

/-- For `10 ≤ m`, lane `1` of color `0` in `routeEBoundaryNoGoDir m` returns in `m - 2` steps. -/
theorem routeEBoundaryNoGo_inducedLaneTime_zero_one {m : ℕ} (hm : 10 ≤ m) :
    routeEInducedLaneTime (routeEBoundaryNoGoDir m) 0 1 = m - 2 :=
  firstReturnLaneTime_eq_of_isFirstReturnTime (bng_zero_lane_one_firstReturn hm).1
/-- For `10 ≤ m`, lane `1` of color `0` in `routeEBoundaryNoGoDir m` maps to `4`. -/
theorem routeEBoundaryNoGo_inducedLaneMap_zero_one {m : ℕ} (hm : 10 ≤ m) :
    routeEInducedLaneMap (routeEBoundaryNoGoDir m) 0 1 = 4 :=
  firstReturnLaneMap_eq_of_isFirstReturnTime
    (bng_zero_lane_one_firstReturn hm).1 (bng_zero_lane_one_firstReturn hm).2
/-- For `10 ≤ m`, lane `2` of color `0` in `routeEBoundaryNoGoDir m` returns in `m - 1` steps. -/
theorem routeEBoundaryNoGo_inducedLaneTime_zero_two {m : ℕ} (hm : 10 ≤ m) :
    routeEInducedLaneTime (routeEBoundaryNoGoDir m) 0 2 = m - 1 :=
  firstReturnLaneTime_eq_of_isFirstReturnTime (bng_zero_lane_two_firstReturn hm).1
/-- For `10 ≤ m`, lane `2` of color `0` in `routeEBoundaryNoGoDir m` maps to `4`. -/
theorem routeEBoundaryNoGo_inducedLaneMap_zero_two {m : ℕ} (hm : 10 ≤ m) :
    routeEInducedLaneMap (routeEBoundaryNoGoDir m) 0 2 = 4 :=
  firstReturnLaneMap_eq_of_isFirstReturnTime
    (bng_zero_lane_two_firstReturn hm).1 (bng_zero_lane_two_firstReturn hm).2

/-- For `10 ≤ m`, the color-`0` induced lane map of `routeEBoundaryNoGoDir m` is not injective. -/
theorem routeEBoundaryNoGo_inducedLaneMap_zero_not_injective {m : ℕ} (hm : 10 ≤ m) :
    ¬ Function.Injective (routeEInducedLaneMap (routeEBoundaryNoGoDir m) 0) :=
  fun hinj ↦ false_of_zmod_eq
    (hinj ((routeEBoundaryNoGo_inducedLaneMap_zero_one hm).trans
      (routeEBoundaryNoGo_inducedLaneMap_zero_two hm).symm)).symm 1 (by omega) (by omega)

/-- For `10 ≤ m`, the color-`0` return map of `routeEBoundaryNoGoDir m` is not bijective. -/
theorem routeEBoundaryNoGo_returnMap_zero_not_bijective {m : ℕ} (hm : 10 ≤ m) :
    ¬ Function.Bijective (returnMap ((routeEBoundaryNoGoDir m).colorMap 0)
      (layerS_colorMap (routeEBoundaryNoGoDir m) 0)) := fun hbij ↦
  not_injective_of_firstReturn_collision (zne_of 2 1 1 (by omega) (by omega)).symm
    (bng_zero_lane_one_firstReturn hm).1 (bng_zero_lane_one_firstReturn hm).2
    (bng_zero_lane_two_firstReturn hm).1 (bng_zero_lane_two_firstReturn hm).2
    ((routeEWorkingCoord 0 m).bijective.comp
      (hbij.comp (routeEWorkingCoord 0 m).symm.bijective)).injective

/-- For `10 ≤ m`, deleting `routeEY210Add m` breaks coloring validity (`¬ IsColoring`). -/
theorem routeEBoundaryNoGo_not_isColoring {m : ℕ} (hm : 10 ≤ m) :
    ¬ (routeEBoundaryNoGoDir m).IsColoring := by
  have : NeZero m := ⟨by omega⟩
  intro hcol
  have hinj0 : Function.Injective ((routeEBoundaryNoGoDir m).colorMap 0) := (hcol 0).injective
  have hret_inj : Function.Injective (returnMap ((routeEBoundaryNoGoDir m).colorMap 0)
      (layerS_colorMap (routeEBoundaryNoGoDir m) 0)) := fun z₁ z₂ hEq ↦ by
    have hp := congrArg (fun z ↦ (p0Param m z).1) hEq
    rw [p0Param_returnMap, p0Param_returnMap] at hp
    exact (p0Param m).injective (Subtype.ext ((hinj0.iterate m) hp))
  exact routeEBoundaryNoGo_returnMap_zero_not_bijective hm
    (Finite.injective_iff_bijective.mp hret_inj)

/-- Boundary no-go theorem for `10 ≤ m` and `m % 6 = 4`: deleting `routeEY210Add m` from the
Case II rule makes `T̃₁(1) = T̃₁(-1) = 3` and `T̃₀(1) = T̃₀(2) = 4`, so both `T̃₁` and `T̃₀` fail
to be injective and `routeEBoundaryNoGoDir m` is not a valid coloring. -/
theorem routeEBoundaryNoGo_obstruction {m : ℕ} (hm : 10 ≤ m) (hmod : m % 6 = 4) :
    routeEInducedLaneMap (routeEBoundaryNoGoDir m) 1 1 = 3 ∧
      routeEInducedLaneMap (routeEBoundaryNoGoDir m) 1 (-1) = 3 ∧
      ¬ Function.Injective (routeEInducedLaneMap (routeEBoundaryNoGoDir m) 1) ∧
      routeEInducedLaneMap (routeEBoundaryNoGoDir m) 0 1 = 4 ∧
      routeEInducedLaneMap (routeEBoundaryNoGoDir m) 0 2 = 4 ∧
      ¬ Function.Injective (routeEInducedLaneMap (routeEBoundaryNoGoDir m) 0) ∧
      ¬ (routeEBoundaryNoGoDir m).IsColoring := by
  have heven : Even m := ⟨3 * (m / 6) + 2, by omega⟩
  exact ⟨routeEBoundaryNoGo_inducedLaneMap_one_one (by omega),
    routeEBoundaryNoGo_inducedLaneMap_one_neg_one hm heven,
    routeEBoundaryNoGo_inducedLaneMap_one_not_injective hm heven,
    routeEBoundaryNoGo_inducedLaneMap_zero_one hm,
    routeEBoundaryNoGo_inducedLaneMap_zero_two hm,
    routeEBoundaryNoGo_inducedLaneMap_zero_not_injective hm,
    routeEBoundaryNoGo_not_isColoring hm⟩

end BoundaryNoGo

/-! ### 4. Worked Example: Case II Repair at `m = 10` -/

section ExampleM10

/-- At `m = 10`, the primary Color-`1` induced lane map splits into the three residue-`3` directed
cycles `[0, 2, 5, 8]`, `[1, 4, 7]`, and `[3, 6, 9]`. -/
theorem routeE_m10_color1_primary_cycles :
    spliceBlocksT1PriMod4 10 0 = [0, 2, 5, 8] ∧
      spliceBlocksT1PriMod4 10 1 = [1, 4, 7] ∧
      spliceBlocksT1PriMod4 10 2 = [3, 6, 9] ∧
      ∀ j : Fin 3,
        (⟨fun x y ↦ y = routeEInducedLaneMap (routeEPrimaryDir 10) 1 x⟩ :
          Digraph (ZMod 10)).IsDirectedCycle (spliceBlocksT1PriMod4 10 j) := by
  refine ⟨by rw [spliceBlocksT1PriMod4_zero, arithBlock_def]; decide,
    by rw [spliceBlocksT1PriMod4_one, arithBlock_def]; decide,
    by rw [spliceBlocksT1PriMod4_two, arithBlock_def]; decide, fun j ↦ ?_⟩
  rw [routeEPrimary_inducedLaneMap_one (by decide) (by decide)]
  exact routeET1CaseI_isDirectedCycle_mod4 (by decide) (by decide) j

/-- At `m = 10`, the actual Route E Color-`1` induced lane map traverses the single directed
`10`-cycle `[0, 2, 5, 1, 3, 9, 7, 4, 6, 8]`. -/
theorem routeE_m10_color1_repaired_cycle :
    (⟨fun x y ↦ y = routeEInducedLaneMap (routeEDir 10) 1 x⟩ :
        Digraph (ZMod 10)).IsDirectedCycle [0, 2, 5, 1, 3, 9, 7, 4, 6, 8] ∧
      IsSingleCycle (routeEInducedLaneMap (routeEDir 10) 1) := by
  rw [routeEDir_inducedLaneMap_one_caseII (by decide) (by decide)]
  have hflat : (([0, 1, 2] : List (Fin 3)).map (spliceBlocksT1CaseII 10)).flatten =
      [0, 2, 5, 1, 3, 9, 7, 4, 6, 8] := by
    simp only [List.map, spliceBlocksT1CaseII_zero, spliceBlocksT1CaseII_one,
      spliceBlocksT1CaseII_two, arithBlock_def]; decide
  exact ⟨hflat ▸ (routeET1CaseII_splice (m := 10) (by decide) (by decide)).isDirectedCycle_cycle3,
    routeET1CaseII_isSingleCycle (m := 10) (by decide) (by decide)⟩

/-- Explicit lane-`3` orbit milestones `[0, 3, 4, 6, 7, 8, 9, 10, 14]` of `routeER1HatCaseII 10`.
-/
theorem routeE_m10_color1_lane3_orbit :
    routeEWorkingReturnMap (routeEDir 10) 1 = routeER1HatCaseII 10 ∧
      ([0, 3, 4, 6, 7, 8, 9, 10, 14] : List ℕ).map
          (fun k ↦ ((routeER1HatCaseII 10)^[k]) (3, 0)) =
        [(3, 0), (3, 3), (5, 3), (5, 5), (6, 5), (7, 5), (7, 6), (9, 6), (9, 0)] ∧
      routeEInducedLaneMap (routeEDir 10) 1 3 = 9 ∧
      routeEInducedLaneTime (routeEDir 10) 1 3 = 14 := by
  have hf10 : routeER1HatCaseII 10 = fun z ↦
      let p : ZMod 10 × ZMod 10 := (z.1 + z.2, z.2)
      let q : ZMod 10 × ZMod 10 :=
        if (p.1 + p.2 = -1 ∧ 2 ≤ p.1.val ∧ p.1.val ≤ 7) ∨
            p = (0, 0) ∨ p = (1, 0) ∨ p = (-2, 0) ∨ p = (-1, -1) then (p.1 + 2, p.2)
        else if (p.1 = 0 ∧ 1 ≤ p.2.val ∧ p.2.val ≤ 8) ∨
            (p.1 = 1 ∧ 1 ≤ p.2.val ∧ p.2.val ≤ 9) ∨
            p = (2, -2) ∨ p = (2, -1) ∨ p = (-2, 1) then (p.1 + 1, p.2)
        else (p.1 + 1, p.2 + 1)
      (q.1 - q.2, q.2) := by
    ext z : 1
    rw [routeER1HatCaseII_def, routeER1CaseII_def, routeEPhi1_symm_apply, routeEPhi1_apply]
  refine ⟨routeEDir_workingReturnMap_one_caseII (by decide) (by decide),
    by rw [hf10]; decide, ?_, ?_⟩
  · rw [routeEDir_inducedLaneMap_one_caseII (by decide) (by decide), routeET1CaseII_def]; decide
  · rw [routeEDir_inducedLaneTime_one_caseII (by decide) (by decide), routeERho1CaseII_def]; decide

/-- Bundled `m = 10` Color-`1` comparison between the three-cycle primary geometry and the
single-cycle Case II repair, including the `14`-step excursion from lane `3` to lane `9`. -/
theorem routeE_m10_color1_example :
    (∀ j : Fin 3,
        (⟨fun x y ↦ y = routeEInducedLaneMap (routeEPrimaryDir 10) 1 x⟩ :
          Digraph (ZMod 10)).IsDirectedCycle (spliceBlocksT1PriMod4 10 j)) ∧
      (⟨fun x y ↦ y = routeEInducedLaneMap (routeEDir 10) 1 x⟩ :
        Digraph (ZMod 10)).IsDirectedCycle [0, 2, 5, 1, 3, 9, 7, 4, 6, 8] ∧
      ([0, 3, 4, 6, 7, 8, 9, 10, 14] : List ℕ).map
          (fun k ↦ ((routeEWorkingReturnMap (routeEDir 10) 1)^[k]) (3, 0)) =
        [(3, 0), (3, 3), (5, 3), (5, 5), (6, 5), (7, 5), (7, 6), (9, 6), (9, 0)] ∧
      routeEInducedLaneMap (routeEDir 10) 1 3 = 9 ∧
      routeEInducedLaneTime (routeEDir 10) 1 3 = 14 := by
  refine ⟨routeE_m10_color1_primary_cycles.2.2.2, routeE_m10_color1_repaired_cycle.1, ?_,
    routeE_m10_color1_lane3_orbit.2.2.1, routeE_m10_color1_lane3_orbit.2.2.2⟩
  rw [routeE_m10_color1_lane3_orbit.1]; exact routeE_m10_color1_lane3_orbit.2.1

end ExampleM10

end Papers.arxiv_2603_24708

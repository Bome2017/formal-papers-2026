module

public import Papers.arxiv_2609_11576.Defs
public import Mathlib.Order.Hom.Basic

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pawel Pawlowski, "Medvedev Logic is Not
   Decidable. It is π01 -complete. Who Would Have Guessed?", arXiv:2609.11576 (v1),
   https://arxiv.org/abs/2609.11576v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_11576/README.md.
-/

/-!
# Response Test, Axis Symmetry, and Forced Response-Role Table

Formalizes the realization lemmas, response test, axis-exchange symmetry, and forced
response-role table `(M1)–(M12)` from Section 2 and Appendix A of
Pawel Pawlowski, *Medvedev Logic is Not Decidable. It is $\Pi^0_1$-complete. Who Would Have
Guessed?* (`arXiv:2609.11576v1`).

## Main declarations

- `WMRealization.part_subset_union` and consequences.
- `WMRealization.role_singleton_of_role_max`, `WMRealization.hasMax_of_mem_of_role_mid`,
  `WMRealization.exists_mem_of_hasMax`, `WMRealization.part_nonempty_iff_hasMax`,
  `WMRealization.not_subset_of_not_le`.
- `WMRealization.exists_role`, `WMRealization.role_unique`.
- `WMDemand.exists_omitted_step_key`, `WMRealization.response_test`.
- `WMGen.axisSwap`, `WMMax.axisSwap`, `WMMid.axisSwap`, `WMRole.axisSwap`, `hasMax_axisSwap`:
  axis-exchange involution `σ`.
- `IsAdmissible`, `isAdmissible_M1`–`isAdmissible_M12`, and
  `WMRealization.respRole_M1_eq_colSep`–`WMRealization.respRole_M12_or`.

## Source correspondence

`The_one.tex`: `\label{fact:parts-union}` (`part_subset_*`),
`\label{lem:basic-concrete}` (`role_singleton_of_role_max`–`not_subset_of_mid_ne`),
`\label{cor:roles}` (`exists_role`, `role_unique`), `\label{lem:response-test}`
(`exists_omitted_step_key`, `response_test`, `response_test_resp`), `\label{prop:forced-table}` /
`\label{app:opening-proofs}` (`axisSwap`, `IsAdmissible`, `isAdmissible_M*`, `respRole_M*`).
-/

public section

namespace Papers.arxiv_2609_11576

universe u v

/-! ### Parts of a Union (`fact:parts-union`) -/

section PartsUnion

variable {T : Type u} {D : WangSystem T} {K : Type v} [Finite K] [Nonempty K]

/-- If `Z ⊆ X ∪ Y`, then the `x`-part of `Z` lies in the union of the `x`-parts of `X` and `Y`
(`fact:parts-union`). -/
theorem WMRealization.part_subset_union (R : WMRealization D K) {X Y Z : Set K} {x : WMMax T}
    (hZ : Z ⊆ X ∪ Y) : R.part Z x ⊆ R.part X x ∪ R.part Y x := by
  intro k hk
  rw [WMRealization.mem_part_iff] at hk
  rcases hZ hk.1 with hkX | hkY
  · exact Or.inl ((WMRealization.mem_part_iff R).mpr ⟨hkX, hk.2⟩)
  · exact Or.inr ((WMRealization.mem_part_iff R).mpr ⟨hkY, hk.2⟩)

/-- If `Z ⊆ X ∪ Y` and `R.part Y x = ∅`, then `R.part Z x ⊆ R.part X x` (`fact:parts-union`). -/
theorem WMRealization.part_subset_left_of_empty (R : WMRealization D K) {X Y Z : Set K}
    {x : WMMax T} (hZ : Z ⊆ X ∪ Y) (hY : R.part Y x = ∅) :
    R.part Z x ⊆ R.part X x := by
  intro k hk
  rcases R.part_subset_union hZ hk with hkX | hkY
  · exact hkX
  · rw [hY] at hkY; exact hkY.elim

/-- If `Z ⊆ X ∪ Y` and `R.part X x = ∅`, then `R.part Z x ⊆ R.part Y x` (`fact:parts-union`). -/
theorem WMRealization.part_subset_right_of_empty (R : WMRealization D K) {X Y Z : Set K}
    {x : WMMax T} (hZ : Z ⊆ X ∪ Y) (hX : R.part X x = ∅) :
    R.part Z x ⊆ R.part Y x := by
  intro k hk
  rcases R.part_subset_union hZ hk with hkX | hkY
  · rw [hX] at hkX; exact hkX.elim
  · exact hkY

/-- If `Z ⊆ X ∪ Y`, `R.part Y x = ∅`, and `R.part Z x = Z`, then `Z ⊆ X` (`fact:parts-union`). -/
theorem WMRealization.subset_left_of_part_eq (R : WMRealization D K) {X Y Z : Set K}
    {x : WMMax T} (hZ : Z ⊆ X ∪ Y) (hY : R.part Y x = ∅) (hZeq : R.part Z x = Z) :
    Z ⊆ X := by
  intro k hk; rw [← hZeq] at hk
  exact R.part_subset X x (R.part_subset_left_of_empty hZ hY hk)

/-- If `Z ⊆ X ∪ Y`, `R.part X x = ∅`, and `R.part Z x = Z`, then `Z ⊆ Y` (`fact:parts-union`). -/
theorem WMRealization.subset_right_of_part_eq (R : WMRealization D K) {X Y Z : Set K}
    {x : WMMax T} (hZ : Z ⊆ X ∪ Y) (hX : R.part X x = ∅) (hZeq : R.part Z x = Z) :
    Z ⊆ Y := by
  intro k hk; rw [← hZeq] at hk
  exact R.part_subset Y x (R.part_subset_right_of_empty hZ hX hk)

end PartsUnion

/-! ### Properties of Realizations (`lem:basic-concrete`, `cor:roles`) -/

section BasicConcrete

variable {T : Type u} {D : WangSystem T} {K : Type v} [Finite K] [Nonempty K]

/-- Every element of a set carrying Max-role `x` has singleton role `x`
(`lem:basic-concrete`(a)). -/
theorem WMRealization.role_singleton_of_role_max (R : WMRealization D K)
    {C : {X : Set K // X.Nonempty}} {x : WMMax T} (hC : R.role C = some (.max x))
    {k : K} (hk : k ∈ C.1) :
    R.role ⟨{k}, Set.singleton_nonempty k⟩ = some (.max x) := by
  obtain ⟨y, hy⟩ := R.h0_singleton k
  obtain rfl : x = y := WMRole.max_le_max_iff.mp <|
    R.h1b C ⟨{k}, Set.singleton_nonempty k⟩ (.max x) (.max y) hC hy
      (Set.singleton_subset_iff.mpr hk)
  exact hy

/-- A set carrying Max-role `x` coincides with its `x`-part (`lem:basic-concrete`(a)). -/
theorem WMRealization.part_eq_self_of_role_max (R : WMRealization D K)
    {C : {X : Set K // X.Nonempty}} {x : WMMax T} (hC : R.role C = some (.max x)) :
    R.part C.1 x = C.1 := by
  ext k; simp only [WMRealization.mem_part_iff, and_iff_left_iff_imp]
  exact fun hk ↦ R.role_singleton_of_role_max hC hk

/-- Every element of a set carrying Mid-role `lam` has singleton role in the support of `lam`
(`lem:basic-concrete`(b)). -/
theorem WMRealization.hasMax_of_mem_of_role_mid (R : WMRealization D K)
    {A : {X : Set K // X.Nonempty}} {lam : WMMid T} (hA : R.role A = some (.mid lam))
    {k : K} (hk : k ∈ A.1) :
    lam.HasMax (R.singletonRole k) :=
  WMRole.mid_le_max_iff.mp <|
    R.h1b A ⟨{k}, Set.singleton_nonempty k⟩ (.mid lam) (.max (R.singletonRole k))
      hA (R.role_singleton_eq k) (Set.singleton_subset_iff.mpr hk)

/-- Variant of `WMRealization.hasMax_of_mem_of_role_mid` exposing the singleton role witness
(`lem:basic-concrete`(b)). -/
theorem WMRealization.exists_hasMax_role_singleton_of_role_mid (R : WMRealization D K)
    {A : {X : Set K // X.Nonempty}} {lam : WMMid T} (hA : R.role A = some (.mid lam))
    {k : K} (hk : k ∈ A.1) :
    ∃ x : WMMax T, lam.HasMax x ∧ R.role ⟨{k}, Set.singleton_nonempty k⟩ = some (.max x) :=
  ⟨R.singletonRole k, R.hasMax_of_mem_of_role_mid hA hk, R.role_singleton_eq k⟩

/-- If `k ∈ A` with `R.role A = some (.mid lam)` and `R.role {k} = some (.max x)`, then
`lam.HasMax x` (`lem:basic-concrete`(b)). -/
theorem WMRealization.hasMax_of_mem_of_role_singleton (R : WMRealization D K)
    {A : {X : Set K // X.Nonempty}} {lam : WMMid T} (hA : R.role A = some (.mid lam))
    {k : K} (hk : k ∈ A.1) {x : WMMax T}
    (hkx : R.role ⟨{k}, Set.singleton_nonempty k⟩ = some (.max x)) :
    lam.HasMax x := by
  rw [← R.singletonRole_eq_of_eq hkx]
  exact R.hasMax_of_mem_of_role_mid hA hk

/-- Every Max-role in the support of `lam` occurs as a singleton role inside any set carrying
Mid-role `lam` (`lem:basic-concrete`(b)). -/
theorem WMRealization.exists_mem_of_hasMax (R : WMRealization D K)
    {A : {X : Set K // X.Nonempty}} {lam : WMMid T} (hA : R.role A = some (.mid lam))
    {x : WMMax T} (hx : lam.HasMax x) :
    ∃ k ∈ A.1, R.role ⟨{k}, Set.singleton_nonempty k⟩ = some (.max x) := by
  obtain ⟨C, ⟨k, hk⟩, hCA, hCrole⟩ :=
    R.h1a A (.mid lam) (.max x) hA (WMRole.mid_le_max_iff.mpr hx)
  exact ⟨k, hCA hk, R.role_singleton_of_role_max hCrole hk⟩

/-- The `x`-part of a Mid-role set `A` is nonempty iff `x` lies in the support of its role
(`lem:basic-concrete`(b)). -/
theorem WMRealization.part_nonempty_iff_hasMax (R : WMRealization D K)
    {A : {X : Set K // X.Nonempty}} {lam : WMMid T} (hA : R.role A = some (.mid lam))
    (x : WMMax T) :
    (R.part A.1 x).Nonempty ↔ lam.HasMax x := by
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun hx ↦ ?_⟩
  · rw [WMRealization.mem_part_iff] at hk
    exact R.hasMax_of_mem_of_role_singleton hA hk.1 hk.2
  · obtain ⟨k, hkA, hkx⟩ := R.exists_mem_of_hasMax hA hx
    exact ⟨k, (WMRealization.mem_part_iff R).mpr ⟨hkA, hkx⟩⟩

/-- If `x` is not in the support of `lam`, then `R.part A.1 x = ∅` (`lem:basic-concrete`(b)). -/
theorem WMRealization.part_eq_empty_of_not_hasMax (R : WMRealization D K)
    {A : {X : Set K // X.Nonempty}} {lam : WMMid T} (hA : R.role A = some (.mid lam))
    {x : WMMax T} (hx : ¬ lam.HasMax x) :
    R.part A.1 x = ∅ :=
  Set.not_nonempty_iff_eq_empty.mp fun hne ↦ hx ((R.part_nonempty_iff_hasMax hA x).mp hne)

/-- If `x` is the unique Max-role in the support of `lam`, then `R.part A.1 x = A.1`
(`lem:basic-concrete`(b)). -/
theorem WMRealization.part_eq_self_of_hasMax_unique (R : WMRealization D K)
    {A : {X : Set K // X.Nonempty}} {lam : WMMid T} (hA : R.role A = some (.mid lam))
    {x : WMMax T} (huniq : ∀ y : WMMax T, lam.HasMax y → y = x) :
    R.part A.1 x = A.1 := by
  ext k; simp only [WMRealization.mem_part_iff, and_iff_left_iff_imp]
  intro hk; rw [← huniq _ (R.hasMax_of_mem_of_role_mid hA hk)]
  exact R.role_singleton_eq k

/-- Non-comparability `¬ (lam ≤ gam)` prevents inclusion `B ⊆ A` (`lem:basic-concrete`(c)). -/
theorem WMRealization.not_subset_of_not_le (R : WMRealization D K)
    {A B : {X : Set K // X.Nonempty}} {lam gam : WMRole T}
    (hA : R.role A = some lam) (hB : R.role B = some gam) (hnot : ¬ (lam ≤ gam)) :
    ¬ (B.1 ⊆ A.1) :=
  fun hBA ↦ hnot (R.h1b A B lam gam hA hB hBA)

/-- Distinct Mid-roles cannot have one representative subset contained in the other
(`lem:basic-concrete`(c)). -/
theorem WMRealization.not_subset_of_mid_ne (R : WMRealization D K)
    {A B : {X : Set K // X.Nonempty}} {lam gam : WMMid T}
    (hA : R.role A = some (.mid lam)) (hB : R.role B = some (.mid gam)) (hne : lam ≠ gam) :
    ¬ (B.1 ⊆ A.1) :=
  R.not_subset_of_not_le hA hB fun hle ↦ hne (WMRole.mid_le_mid_iff.mp hle)

/-- Every role `r ∈ P_D` has a nonempty representative in `R` (`cor:roles`). -/
theorem WMRealization.exists_role (R : WMRealization D K) (r : WMRole T) :
    ∃ A : {X : Set K // X.Nonempty}, R.role A = some r := by
  obtain ⟨C, hC, _, hCrole⟩ :=
    R.h1a ⟨Set.univ, Set.univ_nonempty⟩ .root r R.h0_univ (WMRole.root_le r)
  exact ⟨⟨C, hC⟩, hCrole⟩

/-- Every role-bearing subset has at most one role (`cor:roles`). -/
theorem WMRealization.role_unique (R : WMRealization D K) {A : {X : Set K // X.Nonempty}}
    {r₁ r₂ : WMRole T} (h₁ : R.role A = some r₁) (h₂ : R.role A = some r₂) : r₁ = r₂ :=
  Option.some.inj (h₁.symm.trans h₂)

end BasicConcrete

/-! ### Response Test (`lem:response-test`) -/

section ResponseTest

variable {T : Type u} {D : WangSystem T} {K : Type v} [Finite K] [Nonempty K]

/-- Every demanded pair of Mid-roles omits at least one of the two step keys `.colStep` or
`.rowStep` from both supports (`lem:response-test`). -/
theorem WMDemand.exists_omitted_step_key {lam gam : WMMid T} (hd : WMDemand D s(lam, gam)) :
    ∃ k ∈ ([WMGen.colStep, WMGen.rowStep] : List (WMGen T)),
      ¬ lam.HasMax (.key k) ∧ ¬ gam.HasMax (.key k) := by
  suffices ∀ d : Sym2 (WMMid T), WMDemand D d → ∀ a b : WMMid T, d = s(a, b) →
      ∃ k ∈ ([WMGen.colStep, WMGen.rowStep] : List (WMGen T)),
        ¬ a.HasMax (.key k) ∧ ¬ b.HasMax (.key k) from
    this s(lam, gam) hd lam gam rfl
  rintro d hd a b hdab
  rcases hd with _ | _ | _ | _ | _ | t | t | t | t | _ | _ | t | t | hh | hv <;>
  · rw [Sym2.eq_iff] at hdab
    rcases hdab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    · solve
      | (refine ⟨.colStep, ?_, ?_, ?_⟩ <;> simp)
      | (refine ⟨.rowStep, ?_, ?_, ?_⟩ <;> simp)

/-- Response test (`lem:response-test`): any legal response `Z` to a demanded pair `(X, Y)`
carries a Mid-role `d` whose support is contained in the union of the input supports and meets
both input supports. -/
theorem WMRealization.response_test (R : WMRealization D K) {lam gam : WMMid T}
    (hd : WMDemand D s(lam, gam)) {X Y : {A : Set K // A.Nonempty}}
    (hX : R.role X = some (.mid lam)) (hY : R.role Y = some (.mid gam))
    {Z : {A : Set K // A.Nonempty}} {delta : WMRole T}
    (hZsub : Z.1 ⊆ X.1 ∪ Y.1) (hZ : R.role Z = some delta)
    (hnl : ¬ (WMRole.mid lam ≤ delta)) (hnr : ¬ (WMRole.mid gam ≤ delta)) :
    (∃ d : WMMid T, delta = .mid d) ∧
      (∀ d : WMMid T, delta = .mid d →
        ∀ x : WMMax T, d.HasMax x → lam.HasMax x ∨ gam.HasMax x) ∧
      (∀ d : WMMid T, delta = .mid d →
        (∃ x : WMMax T, d.HasMax x ∧ lam.HasMax x) ∧
        (∃ x : WMMax T, d.HasMax x ∧ gam.HasMax x)) := by
  have hmem : ∀ k ∈ Z.1, lam.HasMax (R.singletonRole k) ∨ gam.HasMax (R.singletonRole k) :=
    fun k hkZ ↦ (hZsub hkZ).elim (fun h ↦ Or.inl (R.hasMax_of_mem_of_role_mid hX h))
      (fun h ↦ Or.inr (R.hasMax_of_mem_of_role_mid hY h))
  have hpartA : ∃ d : WMMid T, delta = .mid d := by
    cases delta with
    | root =>
      obtain ⟨g, _, hlam, hgam⟩ := hd.exists_omitted_step_key
      obtain ⟨C, ⟨k, hkC⟩, hCZ, hCrole⟩ :=
        R.h1a Z .root (.max (.key g)) hZ (WMRole.root_le (.max (.key g)))
      have hkkey := R.singletonRole_eq_of_eq (R.role_singleton_of_role_max hCrole hkC)
      rcases hmem k (hCZ hkC) with hl | hr
      · rw [hkkey] at hl; exact (hlam hl).elim
      · rw [hkkey] at hr; exact (hgam hr).elim
    | mid d => exact ⟨d, rfl⟩
    | max x =>
      obtain ⟨k, hkZ⟩ := Z.2
      have hkx := R.singletonRole_eq_of_eq (R.role_singleton_of_role_max hZ hkZ)
      rcases hmem k hkZ with hl | hr
      · rw [hkx] at hl; exact (hnl (WMRole.mid_le_max_iff.mpr hl)).elim
      · rw [hkx] at hr; exact (hnr (WMRole.mid_le_max_iff.mpr hr)).elim
  have hpartB : ∀ d : WMMid T, delta = .mid d →
      ∀ x : WMMax T, d.HasMax x → lam.HasMax x ∨ gam.HasMax x := by
    rintro d rfl x hx
    obtain ⟨k, hkZ, hkrole⟩ := R.exists_mem_of_hasMax hZ hx
    rw [← R.singletonRole_eq_of_eq hkrole]; exact hmem k hkZ
  have hpartC : ∀ d : WMMid T, delta = .mid d →
      (∃ x : WMMax T, d.HasMax x ∧ lam.HasMax x) ∧
      (∃ x : WMMax T, d.HasMax x ∧ gam.HasMax x) := by
    rintro d rfl
    refine ⟨?_, ?_⟩
    · by_contra hdisj
      refine hnr (R.h1b Y Z (.mid gam) (.mid d) hY hZ fun k hkZ ↦ ?_)
      rcases hZsub hkZ with hkX | hkY
      · exact False.elim <| hdisj ⟨R.singletonRole k,
          R.hasMax_of_mem_of_role_mid hZ hkZ, R.hasMax_of_mem_of_role_mid hX hkX⟩
      · exact hkY
    · by_contra hdisj
      refine hnl (R.h1b X Z (.mid lam) (.mid d) hX hZ fun k hkZ ↦ ?_)
      rcases hZsub hkZ with hkX | hkY
      · exact hkX
      · exact False.elim <| hdisj ⟨R.singletonRole k,
          R.hasMax_of_mem_of_role_mid hZ hkZ, R.hasMax_of_mem_of_role_mid hY hkY⟩
  exact ⟨hpartA, hpartB, hpartC⟩

/-- Direct application of `WMRealization.response_test` to the chosen response `R.resp hd hX hY`
and its role `R.respRole hd hX hY`. -/
theorem WMRealization.response_test_resp (R : WMRealization D K) {lam gam : WMMid T}
    (hd : WMDemand D s(lam, gam)) {X Y : {A : Set K // A.Nonempty}}
    (hX : R.role X = some (.mid lam)) (hY : R.role Y = some (.mid gam)) :
    (∃ d : WMMid T, R.respRole hd hX hY = .mid d) ∧
      (∀ d : WMMid T, R.respRole hd hX hY = .mid d →
        ∀ x : WMMax T, d.HasMax x → lam.HasMax x ∨ gam.HasMax x) ∧
      (∀ d : WMMid T, R.respRole hd hX hY = .mid d →
        (∃ x : WMMax T, d.HasMax x ∧ lam.HasMax x) ∧
        (∃ x : WMMax T, d.HasMax x ∧ gam.HasMax x)) :=
  R.response_test hd hX hY (R.resp_subset_union hd hX hY) (R.resp_role_eq hd hX hY)
    (R.respRole_not_ge_left hd hX hY) (R.respRole_not_ge_right hd hX hY)

end ResponseTest

/-! ### Axis-Swap Symmetry `σ` -/

section AxisSwap

variable {T : Type u}

private def wmGenAxisSwapFun {T : Type u} : WMGen T → WMGen T
  | .colStep => .rowStep
  | .rowStep => .colStep
  | .hSource t => .vSource t
  | .hCandidate t => .vCandidate t
  | .vSource t => .hSource t
  | .vCandidate t => .hCandidate t

private lemma wmGenAxisSwapFun_involutive {T : Type u} (g : WMGen T) :
    wmGenAxisSwapFun (wmGenAxisSwapFun g) = g := by
  cases g <;> rfl

/-- Axis-exchange involution on auxiliary generators `𝒢`. -/
def WMGen.axisSwap (T : Type u) : WMGen T ≃ WMGen T where
  toFun := wmGenAxisSwapFun
  invFun := wmGenAxisSwapFun
  left_inv := wmGenAxisSwapFun_involutive
  right_inv := wmGenAxisSwapFun_involutive

@[simp] theorem WMGen.axisSwap_colStep : (WMGen.axisSwap T) .colStep = .rowStep := by rfl
@[simp] theorem WMGen.axisSwap_rowStep : (WMGen.axisSwap T) .rowStep = .colStep := by rfl
@[simp] theorem WMGen.axisSwap_hSource (t : T) :
    (WMGen.axisSwap T) (.hSource t) = .vSource t := by rfl
@[simp] theorem WMGen.axisSwap_hCandidate (t : T) :
    (WMGen.axisSwap T) (.hCandidate t) = .vCandidate t := by rfl
@[simp] theorem WMGen.axisSwap_vSource (t : T) :
    (WMGen.axisSwap T) (.vSource t) = .hSource t := by rfl
@[simp] theorem WMGen.axisSwap_vCandidate (t : T) :
    (WMGen.axisSwap T) (.vCandidate t) = .hCandidate t := by rfl
@[simp] theorem WMGen.axisSwap_symm : (WMGen.axisSwap T).symm = WMGen.axisSwap T := by rfl

theorem WMGen.axisSwap_involutive (g : WMGen T) :
    (WMGen.axisSwap T) ((WMGen.axisSwap T) g) = g :=
  (WMGen.axisSwap T).left_inv g

private def wmMaxAxisSwapFun {T : Type u} : WMMax T → WMMax T
  | .sameCol => .sameRow
  | .nextCol => .nextRow
  | .tagCol => .tagRow
  | .sameRow => .sameCol
  | .nextRow => .nextCol
  | .tagRow => .tagCol
  | .key g => .key ((WMGen.axisSwap T) g)

private lemma wmMaxAxisSwapFun_involutive {T : Type u} (x : WMMax T) :
    wmMaxAxisSwapFun (wmMaxAxisSwapFun x) = x := by
  cases x with
  | key g => simp [wmMaxAxisSwapFun, WMGen.axisSwap_involutive]
  | _ => rfl

/-- Axis-exchange involution on Max-roles `Max_D`. -/
def WMMax.axisSwap (T : Type u) : WMMax T ≃ WMMax T where
  toFun := wmMaxAxisSwapFun
  invFun := wmMaxAxisSwapFun
  left_inv := wmMaxAxisSwapFun_involutive
  right_inv := wmMaxAxisSwapFun_involutive

@[simp] theorem WMMax.axisSwap_sameCol : (WMMax.axisSwap T) .sameCol = .sameRow := by rfl
@[simp] theorem WMMax.axisSwap_nextCol : (WMMax.axisSwap T) .nextCol = .nextRow := by rfl
@[simp] theorem WMMax.axisSwap_tagCol : (WMMax.axisSwap T) .tagCol = .tagRow := by rfl
@[simp] theorem WMMax.axisSwap_sameRow : (WMMax.axisSwap T) .sameRow = .sameCol := by rfl
@[simp] theorem WMMax.axisSwap_nextRow : (WMMax.axisSwap T) .nextRow = .nextCol := by rfl
@[simp] theorem WMMax.axisSwap_tagRow : (WMMax.axisSwap T) .tagRow = .tagCol := by rfl
@[simp] theorem WMMax.axisSwap_key (g : WMGen T) :
    (WMMax.axisSwap T) (.key g) = .key ((WMGen.axisSwap T) g) := by rfl
@[simp] theorem WMMax.axisSwap_symm : (WMMax.axisSwap T).symm = WMMax.axisSwap T := by rfl

theorem WMMax.axisSwap_involutive (x : WMMax T) :
    (WMMax.axisSwap T) ((WMMax.axisSwap T) x) = x :=
  (WMMax.axisSwap T).left_inv x

private def wmMidAxisSwapFun {T : Type u} : WMMid T → WMMid T
  | .col => .row
  | .colSep => .rowSep
  | .notNextCol => .notNextRow
  | .notSameCol => .notSameRow
  | .row => .col
  | .rowSep => .colSep
  | .notNextRow => .notNextCol
  | .notSameRow => .notSameCol
  | .cell t => .cell t
  | .hExpected t => .vExpected t
  | .vExpected t => .hExpected t
  | .gen g => .gen ((WMGen.axisSwap T) g)
  | .provider g => .provider ((WMGen.axisSwap T) g)

private lemma wmMidAxisSwapFun_involutive {T : Type u} (m : WMMid T) :
    wmMidAxisSwapFun (wmMidAxisSwapFun m) = m := by
  cases m with
  | gen g => simp [wmMidAxisSwapFun, WMGen.axisSwap_involutive]
  | provider g => simp [wmMidAxisSwapFun, WMGen.axisSwap_involutive]
  | _ => rfl

/-- Axis-exchange involution on Mid-roles `Mid_D`. -/
def WMMid.axisSwap (T : Type u) : WMMid T ≃ WMMid T where
  toFun := wmMidAxisSwapFun
  invFun := wmMidAxisSwapFun
  left_inv := wmMidAxisSwapFun_involutive
  right_inv := wmMidAxisSwapFun_involutive

@[simp] theorem WMMid.axisSwap_col : (WMMid.axisSwap T) .col = .row := by rfl
@[simp] theorem WMMid.axisSwap_colSep : (WMMid.axisSwap T) .colSep = .rowSep := by rfl
@[simp] theorem WMMid.axisSwap_notNextCol : (WMMid.axisSwap T) .notNextCol = .notNextRow := by rfl
@[simp] theorem WMMid.axisSwap_notSameCol : (WMMid.axisSwap T) .notSameCol = .notSameRow := by rfl
@[simp] theorem WMMid.axisSwap_row : (WMMid.axisSwap T) .row = .col := by rfl
@[simp] theorem WMMid.axisSwap_rowSep : (WMMid.axisSwap T) .rowSep = .colSep := by rfl
@[simp] theorem WMMid.axisSwap_notNextRow : (WMMid.axisSwap T) .notNextRow = .notNextCol := by rfl
@[simp] theorem WMMid.axisSwap_notSameRow : (WMMid.axisSwap T) .notSameRow = .notSameCol := by rfl
@[simp] theorem WMMid.axisSwap_cell (t : T) : (WMMid.axisSwap T) (.cell t) = .cell t := by rfl
@[simp] theorem WMMid.axisSwap_hExpected (t : T) :
    (WMMid.axisSwap T) (.hExpected t) = .vExpected t := by rfl
@[simp] theorem WMMid.axisSwap_vExpected (t : T) :
    (WMMid.axisSwap T) (.vExpected t) = .hExpected t := by rfl
@[simp] theorem WMMid.axisSwap_gen (g : WMGen T) :
    (WMMid.axisSwap T) (.gen g) = .gen ((WMGen.axisSwap T) g) := by rfl
@[simp] theorem WMMid.axisSwap_provider (g : WMGen T) :
    (WMMid.axisSwap T) (.provider g) = .provider ((WMGen.axisSwap T) g) := by rfl
@[simp] theorem WMMid.axisSwap_symm : (WMMid.axisSwap T).symm = WMMid.axisSwap T := by rfl

theorem WMMid.axisSwap_involutive (m : WMMid T) :
    (WMMid.axisSwap T) ((WMMid.axisSwap T) m) = m :=
  (WMMid.axisSwap T).left_inv m

/-- Support compatibility for the axis-exchange involution `σ`. -/
@[simp] theorem hasMax_axisSwap (m : WMMid T) (x : WMMax T) :
    ((WMMid.axisSwap T) m).HasMax ((WMMax.axisSwap T) x) ↔ m.HasMax x := by
  cases m with
  | gen g | provider g => cases g <;> cases x with | key g' => cases g' <;> simp | _ => simp
  | _ => cases x with | key g' => cases g' <;> simp | _ => simp

private lemma hasMax_axisSwap_right (m : WMMid T) (x : WMMax T) :
    ((WMMid.axisSwap T) m).HasMax x ↔ m.HasMax ((WMMax.axisSwap T) x) := by
  conv_lhs => rw [← WMMax.axisSwap_involutive x]
  exact hasMax_axisSwap m ((WMMax.axisSwap T) x)

private def wmRoleAxisSwapFun {T : Type u} : WMRole T → WMRole T
  | .root => .root
  | .mid m => .mid ((WMMid.axisSwap T) m)
  | .max x => .max ((WMMax.axisSwap T) x)

private lemma wmRoleAxisSwapFun_involutive {T : Type u} (r : WMRole T) :
    wmRoleAxisSwapFun (wmRoleAxisSwapFun r) = r := by
  cases r with
  | root => rfl
  | mid m => simp [wmRoleAxisSwapFun, WMMid.axisSwap_involutive]
  | max x => simp [wmRoleAxisSwapFun, WMMax.axisSwap_involutive]

/-- Axis-exchange order automorphism `σ : P_D ≃o P_D` of the role poset (`sec:wmpair`). -/
def WMRole.axisSwap (T : Type u) : WMRole T ≃o WMRole T where
  toFun := wmRoleAxisSwapFun
  invFun := wmRoleAxisSwapFun
  left_inv := wmRoleAxisSwapFun_involutive
  right_inv := wmRoleAxisSwapFun_involutive
  map_rel_iff' {a b} := by cases a <;> cases b <;> simp [wmRoleAxisSwapFun]

@[simp] theorem WMRole.axisSwap_root : (WMRole.axisSwap T) .root = .root := by rfl
@[simp] theorem WMRole.axisSwap_mid (m : WMMid T) :
    (WMRole.axisSwap T) (.mid m) = .mid ((WMMid.axisSwap T) m) := by rfl
@[simp] theorem WMRole.axisSwap_max (x : WMMax T) :
    (WMRole.axisSwap T) (.max x) = .max ((WMMax.axisSwap T) x) := by rfl
@[simp] theorem WMRole.axisSwap_symm : (WMRole.axisSwap T).symm = WMRole.axisSwap T := by rfl

theorem WMRole.axisSwap_involutive (r : WMRole T) :
    (WMRole.axisSwap T) ((WMRole.axisSwap T) r) = r :=
  (WMRole.axisSwap T).left_inv r

end AxisSwap

/-! ### Admissibility and Forced Response-Role Table (`prop:forced-table`) -/

section Admissibility

variable {T : Type u}

/-- A Mid-role `delta` is admissible for `{lam, gam}` if it differs from both inputs, its
support lies in `Max(lam) ∪ Max(gam)`, and its support meets both `Max(lam)` and `Max(gam)`
(`sec:wmpair`, `prop:forced-table`). -/
def IsAdmissible (lam gam delta : WMMid T) : Prop :=
  delta ≠ lam ∧ delta ≠ gam ∧
    (∀ x : WMMax T, delta.HasMax x → lam.HasMax x ∨ gam.HasMax x) ∧
    (∃ x : WMMax T, delta.HasMax x ∧ lam.HasMax x) ∧
    (∃ x : WMMax T, delta.HasMax x ∧ gam.HasMax x)

/-- Definitional unfolding of `IsAdmissible`. -/
lemma isAdmissible_def (lam gam delta : WMMid T) :
    IsAdmissible lam gam delta =
      (delta ≠ lam ∧ delta ≠ gam ∧
        (∀ x : WMMax T, delta.HasMax x → lam.HasMax x ∨ gam.HasMax x) ∧
        (∃ x : WMMax T, delta.HasMax x ∧ lam.HasMax x) ∧
        (∃ x : WMMax T, delta.HasMax x ∧ gam.HasMax x)) := by
  rfl

/-- Characterization of `IsAdmissible`. -/
@[simp, grind =]
lemma isAdmissible_iff {lam gam delta : WMMid T} :
    IsAdmissible lam gam delta ↔
      delta ≠ lam ∧ delta ≠ gam ∧
        (∀ x : WMMax T, delta.HasMax x → lam.HasMax x ∨ gam.HasMax x) ∧
        (∃ x : WMMax T, delta.HasMax x ∧ lam.HasMax x) ∧
        (∃ x : WMMax T, delta.HasMax x ∧ gam.HasMax x) := by
  rfl

/-- Admissibility is symmetric in the two input roles. -/
theorem isAdmissible_symm {lam gam delta : WMMid T} :
    IsAdmissible lam gam delta ↔ IsAdmissible gam lam delta := by
  simp only [isAdmissible_iff]
  exact ⟨fun ⟨h1, h2, hsub, hl, hr⟩ ↦ ⟨h2, h1, fun x hx ↦ (hsub x hx).symm, hr, hl⟩,
    fun ⟨h1, h2, hsub, hr, hl⟩ ↦ ⟨h2, h1, fun x hx ↦ (hsub x hx).symm, hl, hr⟩⟩

private lemma isAdmissible_axisSwap_mp {lam gam delta : WMMid T}
    (h : IsAdmissible ((WMMid.axisSwap T) lam) ((WMMid.axisSwap T) gam)
      ((WMMid.axisSwap T) delta)) : IsAdmissible lam gam delta := by
  rcases h with ⟨h1, h2, hsub, ⟨xl, hdl, hll⟩, ⟨xr, hdr, hgr⟩⟩
  refine ⟨fun e ↦ h1 (congrArg _ e), fun e ↦ h2 (congrArg _ e), fun x hx ↦ ?_,
    ⟨(WMMax.axisSwap T) xl, (hasMax_axisSwap_right delta xl).mp hdl,
      (hasMax_axisSwap_right lam xl).mp hll⟩,
    ⟨(WMMax.axisSwap T) xr, (hasMax_axisSwap_right delta xr).mp hdr,
      (hasMax_axisSwap_right gam xr).mp hgr⟩⟩
  have hx' := hsub ((WMMax.axisSwap T) x) ((hasMax_axisSwap delta x).mpr hx)
  rwa [hasMax_axisSwap, hasMax_axisSwap] at hx'

/-- Axis exchange `σ` preserves admissibility. -/
theorem isAdmissible_axisSwap {lam gam delta : WMMid T} :
    IsAdmissible ((WMMid.axisSwap T) lam) ((WMMid.axisSwap T) gam)
      ((WMMid.axisSwap T) delta) ↔ IsAdmissible lam gam delta := by
  refine ⟨isAdmissible_axisSwap_mp, fun h ↦ isAdmissible_axisSwap_mp ?_⟩
  rw [WMMid.axisSwap_involutive, WMMid.axisSwap_involutive, WMMid.axisSwap_involutive]
  exact h

private lemma isAdmissible_axisSwap_right {lam gam delta : WMMid T} :
    IsAdmissible ((WMMid.axisSwap T) lam) ((WMMid.axisSwap T) gam) delta ↔
      IsAdmissible lam gam ((WMMid.axisSwap T) delta) := by
  conv_lhs => rw [← WMMid.axisSwap_involutive delta]
  exact isAdmissible_axisSwap

section RealizationAdmissible

variable {D : WangSystem T} {K : Type v} [Finite K] [Nonempty K]

/-- Every legal response with Mid-role `d` has admissible role for `(lam, gam)`
(`lem:response-test`). -/
theorem WMRealization.isAdmissible_of_response (R : WMRealization D K) {lam gam : WMMid T}
    (hd : WMDemand D s(lam, gam)) {X Y : {A : Set K // A.Nonempty}}
    (hX : R.role X = some (.mid lam)) (hY : R.role Y = some (.mid gam))
    {Z : {A : Set K // A.Nonempty}} {d : WMMid T}
    (hZsub : Z.1 ⊆ X.1 ∪ Y.1) (hZ : R.role Z = some (.mid d))
    (hnl : ¬ (WMRole.mid lam ≤ .mid d)) (hnr : ¬ (WMRole.mid gam ≤ .mid d)) :
    IsAdmissible lam gam d := by
  have hrt := R.response_test hd hX hY hZsub hZ hnl hnr
  refine ⟨fun heq ↦ hnl (WMRole.mid_le_mid_iff.mpr heq.symm),
    fun heq ↦ hnr (WMRole.mid_le_mid_iff.mpr heq.symm),
    hrt.2.1 d rfl, hrt.2.2 d rfl⟩

/-- Any legal response `(Z, delta)` to a demanded pair carries an admissible Mid-role
(`lem:response-test`). -/
theorem WMRealization.exists_mid_isAdmissible_of_response (R : WMRealization D K)
    {lam gam : WMMid T} (hd : WMDemand D s(lam, gam)) {X Y : {A : Set K // A.Nonempty}}
    (hX : R.role X = some (.mid lam)) (hY : R.role Y = some (.mid gam))
    {Z : {A : Set K // A.Nonempty}} {delta : WMRole T}
    (hZsub : Z.1 ⊆ X.1 ∪ Y.1) (hZ : R.role Z = some delta)
    (hnl : ¬ (WMRole.mid lam ≤ delta)) (hnr : ¬ (WMRole.mid gam ≤ delta)) :
    ∃ d : WMMid T, delta = .mid d ∧ IsAdmissible lam gam d := by
  obtain ⟨d, rfl⟩ := (R.response_test hd hX hY hZsub hZ hnl hnr).1
  exact ⟨d, rfl, R.isAdmissible_of_response hd hX hY hZsub hZ hnl hnr⟩

/-- The chosen response role `R.respRole hd hX hY` is an admissible Mid-role for `(lam, gam)`
(`lem:response-test`). -/
theorem WMRealization.exists_mid_isAdmissible_respRole (R : WMRealization D K)
    {lam gam : WMMid T} (hd : WMDemand D s(lam, gam)) {X Y : {A : Set K // A.Nonempty}}
    (hX : R.role X = some (.mid lam)) (hY : R.role Y = some (.mid gam)) :
    ∃ d : WMMid T, R.respRole hd hX hY = .mid d ∧ IsAdmissible lam gam d :=
  R.exists_mid_isAdmissible_of_response hd hX hY (R.resp_subset_union hd hX hY)
    (R.resp_role_eq hd hX hY) (R.respRole_not_ge_left hd hX hY)
    (R.respRole_not_ge_right hd hX hY)

end RealizationAdmissible

/-! #### Forced Response-Role Table `(M1)–(M12)` (`prop:forced-table`) -/

private lemma gen_hasMax_key_iff {g g' : WMGen T} :
    (WMMid.gen g').HasMax (.key g) ↔ g' = g := by
  cases g' <;> simp [eq_comm]

/-- `(M1)`: admissible roles for `{.col, .notNextCol}` are `{.colSep}`. -/
theorem isAdmissible_M1 {delta : WMMid T} :
    IsAdmissible .col .notNextCol delta ↔ delta = .colSep := by
  refine ⟨?_, ?_⟩
  · rintro ⟨hne1, hne2, hsub, _, ⟨x, hdx, hrx⟩⟩
    rw [WMMid.hasMax_notNextCol] at hrx; subst hrx
    cases delta with
    | col => exact (hne1 rfl).elim
    | colSep => rfl
    | notNextCol => exact (hne2 rfl).elim
    | cell t | hExpected t => have h := hsub .sameRow (by simp); simp at h
    | gen g =>
      cases g with
      | colStep => have h := hsub (.key .colStep) (by simp); simp at h
      | hCandidate t => have h := hsub .sameRow (by simp); simp at h
      | _ => simp at hdx
    | provider g => cases g <;> simp at hdx
    | _ => simp at hdx
  · rintro rfl
    refine ⟨by simp, by simp, ?_, ⟨.sameCol, by simp⟩, ⟨.nextCol, by simp⟩⟩
    intro x hx; rw [WMMid.hasMax_colSep] at hx; rcases hx with rfl | rfl | rfl <;> simp

/-- `(M2)`: admissible roles for `{.colSep, .notSameCol}` are `{.col}`. -/
theorem isAdmissible_M2 {delta : WMMid T} :
    IsAdmissible .colSep .notSameCol delta ↔ delta = .col := by
  refine ⟨?_, ?_⟩
  · rintro ⟨hne1, hne2, hsub, _, ⟨x, hdx, hrx⟩⟩
    rw [WMMid.hasMax_notSameCol] at hrx; subst hrx
    cases delta with
    | col => rfl
    | colSep => exact (hne1 rfl).elim
    | notSameCol => exact (hne2 rfl).elim
    | cell t => have h := hsub .sameRow (by simp); simp at h
    | vExpected t => have h := hsub .nextRow (by simp); simp at h
    | gen g =>
      cases g with
      | colStep => have h := hsub (.key .colStep) (by simp); simp at h
      | hSource t | vSource t => have h := hsub .sameRow (by simp); simp at h
      | vCandidate t => have h := hsub .nextRow (by simp); simp at h
      | _ => simp at hdx
    | provider g => cases g <;> simp at hdx
    | _ => simp at hdx
  · rintro rfl
    refine ⟨by simp, by simp, ?_, ⟨.sameCol, by simp⟩, ⟨.sameCol, by simp⟩⟩
    intro x hx; rw [WMMid.hasMax_col] at hx; rcases hx with rfl | rfl | rfl <;> simp

/-- `(M3)`: admissible roles for `{.row, .notNextRow}` are `{.rowSep}` (by axis swap from
`(M1)`). -/
theorem isAdmissible_M3 {delta : WMMid T} :
    IsAdmissible .row .notNextRow delta ↔ delta = .rowSep := by
  change IsAdmissible ((WMMid.axisSwap T) .col) ((WMMid.axisSwap T) .notNextCol) delta ↔
    delta = .rowSep
  rw [isAdmissible_axisSwap_right, isAdmissible_M1, ← Equiv.eq_symm_apply]; simp

/-- `(M4)`: admissible roles for `{.rowSep, .notSameRow}` are `{.row}` (by axis swap from
`(M2)`). -/
theorem isAdmissible_M4 {delta : WMMid T} :
    IsAdmissible .rowSep .notSameRow delta ↔ delta = .row := by
  change IsAdmissible ((WMMid.axisSwap T) .colSep) ((WMMid.axisSwap T) .notSameCol) delta ↔
    delta = .row
  rw [isAdmissible_axisSwap_right, isAdmissible_M2, ← Equiv.eq_symm_apply]; simp

/-- `(M5)`: admissible roles for `{.col, .row}` are `{.cell t : t : T}`. -/
theorem isAdmissible_M5 {delta : WMMid T} :
    IsAdmissible .col .row delta ↔ ∃ t : T, delta = .cell t := by
  refine ⟨?_, ?_⟩
  · rintro ⟨_, _, hsub, ⟨xl, hdxl, hl⟩, ⟨xr, hdxr, hr⟩⟩
    cases delta with
    | col | colSep | notNextCol | notSameCol => cases xr <;> simp_all
    | row | rowSep | notNextRow | notSameRow => cases xl <;> simp_all
    | cell t => exact ⟨t, rfl⟩
    | hExpected t => have h := hsub (.key .colStep) (by simp); simp at h
    | vExpected t => have h := hsub (.key .rowStep) (by simp); simp at h
    | gen g => have h := hsub (.key g) (by cases g <;> simp); cases g <;> simp at h
    | provider g => have h := hsub (.key g) (by simp); simp at h
  · rintro ⟨t, rfl⟩
    refine ⟨by simp, by simp, ?_, ⟨.sameCol, by simp⟩, ⟨.sameRow, by simp⟩⟩
    intro x hx; rw [WMMid.hasMax_cell] at hx; rcases hx with rfl | rfl | rfl | rfl <;> simp

/-- `(M6)`: admissible roles for `{.cell t, .provider g}` are `{.gen g}` (used in `(D3)` for
`g ∈ {.hSource t, .hCandidate t, .vSource t, .vCandidate t}`). -/
theorem isAdmissible_M6 {t : T} {g : WMGen T} {delta : WMMid T} :
    IsAdmissible (.cell t) (.provider g) delta ↔ delta = .gen g := by
  refine ⟨?_, ?_⟩
  · rintro ⟨_, hne2, hsub, _, ⟨x, hdx, hrx⟩⟩
    rw [WMMid.hasMax_provider] at hrx; subst hrx
    cases delta with
    | gen g' => rw [gen_hasMax_key_iff] at hdx; subst hdx; rfl
    | provider g' =>
      rw [WMMid.hasMax_provider, WMMax.key.injEq] at hdx; subst hdx; exact (hne2 rfl).elim
    | hExpected s =>
      have h1 : WMGen.hSource s = g := by simpa using hsub (.key (.hSource s)) (by simp)
      have h2 : WMGen.colStep = g := by simpa using hsub (.key .colStep) (by simp)
      cases h1.trans h2.symm
    | vExpected s =>
      have h1 : WMGen.vSource s = g := by simpa using hsub (.key (.vSource s)) (by simp)
      have h2 : WMGen.rowStep = g := by simpa using hsub (.key .rowStep) (by simp)
      cases h1.trans h2.symm
    | _ => simp at hdx
  · rintro rfl
    refine ⟨by simp, by simp, ?_, ?_, ⟨.key g, by cases g <;> simp, by simp⟩⟩
    · intro x hx
      cases g <;> cases x <;> simp_all
    · cases g with
      | colStep | hSource _ => exact ⟨.sameCol, by simp, by simp⟩
      | rowStep | vSource _ => exact ⟨.sameRow, by simp, by simp⟩
      | hCandidate _ => exact ⟨.nextCol, by simp, by simp⟩
      | vCandidate _ => exact ⟨.nextRow, by simp, by simp⟩

/-- `(M7)`: admissible roles for `{.colSep, .provider .colStep}` are `{.gen .colStep}`. -/
theorem isAdmissible_M7 {delta : WMMid T} :
    IsAdmissible .colSep (.provider .colStep) delta ↔ delta = .gen .colStep := by
  refine ⟨?_, ?_⟩
  · rintro ⟨_, hne2, hsub, _, ⟨x, hdx, hrx⟩⟩
    rw [WMMid.hasMax_provider] at hrx; subst hrx
    cases delta with
    | gen g => cases g with | colStep => rfl | _ => simp at hdx
    | provider g => cases g with | colStep => exact (hne2 rfl).elim | _ => simp at hdx
    | hExpected s => have h := hsub (.key (.hSource s)) (by simp); simp at h
    | _ => simp at hdx
  · rintro rfl
    refine ⟨by simp, by simp, ?_, ⟨.sameCol, by simp⟩, ⟨.key .colStep, by simp⟩⟩
    intro x hx; rw [WMMid.hasMax_gen_colStep] at hx; rcases hx with rfl | rfl | rfl <;> simp

/-- `(M8)`: admissible roles for `{.rowSep, .provider .rowStep}` are `{.gen .rowStep}` (by axis
swap from `(M7)`). -/
theorem isAdmissible_M8 {delta : WMMid T} :
    IsAdmissible .rowSep (.provider .rowStep) delta ↔ delta = .gen .rowStep := by
  change IsAdmissible ((WMMid.axisSwap T) .colSep)
      ((WMMid.axisSwap T) (.provider .colStep)) delta ↔ delta = .gen .rowStep
  rw [isAdmissible_axisSwap_right, isAdmissible_M7, ← Equiv.eq_symm_apply]; simp

/-- `(M9)`: admissible roles for `{.gen (.hSource t), .gen .colStep}` are
`{.notSameCol, .hExpected t}`. -/
theorem isAdmissible_M9 {t : T} {delta : WMMid T} :
    IsAdmissible (.gen (.hSource t)) (.gen .colStep) delta ↔
      delta = .notSameCol ∨ delta = .hExpected t := by
  refine ⟨?_, ?_⟩
  · rintro ⟨hne1, hne2, hsub, ⟨xl, hdxl, hl⟩, ⟨xr, hdxr, hr⟩⟩
    cases delta with
    | col | colSep => have h := hsub .tagCol (by simp); simp at h
    | notNextCol => rw [WMMid.hasMax_notNextCol] at hdxl; subst hdxl; simp at hl
    | notSameCol => exact Or.inl rfl
    | row | rowSep => have h := hsub .tagRow (by simp); simp at h
    | notNextRow | cell _ | vExpected _ => have h := hsub .nextRow (by simp); simp at h
    | notSameRow => rw [WMMid.hasMax_notSameRow] at hdxr; subst hdxr; simp at hr
    | hExpected s =>
      have h : s = t := by simpa using hsub (.key (.hSource s)) (by simp)
      subst h; exact Or.inr rfl
    | gen g =>
      cases g with
      | colStep => exact (hne2 rfl).elim
      | hSource s =>
        have h : s = t := by simpa using hsub (.key (.hSource s)) (by simp)
        subst h; exact (hne1 rfl).elim
      | rowStep | vCandidate _ => have h := hsub .nextRow (by simp); simp at h
      | hCandidate s => have h := hsub (.key (.hCandidate s)) (by simp); simp at h
      | vSource s => have h := hsub (.key (.vSource s)) (by simp); simp at h
    | provider g =>
      rw [WMMid.hasMax_provider] at hdxl hdxr; subst hdxl hdxr
      have hl' : g = .hSource t := by simpa using hl
      have hr' : g = .colStep := by simpa using hr
      cases hl'.symm.trans hr'
  · rintro (rfl | rfl)
    · refine ⟨by simp, by simp, ?_, ⟨.sameCol, by simp⟩, ⟨.sameCol, by simp⟩⟩
      intro x hx; rw [WMMid.hasMax_notSameCol] at hx; subst hx; simp
    · refine ⟨by simp, by simp, ?_, ⟨.sameRow, by simp⟩, ⟨.nextCol, by simp⟩⟩
      intro x hx; rw [WMMid.hasMax_hExpected] at hx; rcases hx with rfl | rfl | rfl | rfl <;> simp

/-- `(M10)`: admissible roles for `{.gen (.vSource t), .gen .rowStep}` are
`{.notSameRow, .vExpected t}` (by axis swap from `(M9)`). -/
theorem isAdmissible_M10 {t : T} {delta : WMMid T} :
    IsAdmissible (.gen (.vSource t)) (.gen .rowStep) delta ↔
      delta = .notSameRow ∨ delta = .vExpected t := by
  change IsAdmissible ((WMMid.axisSwap T) (.gen (.hSource t)))
      ((WMMid.axisSwap T) (.gen .colStep)) delta ↔ delta = .notSameRow ∨ delta = .vExpected t
  rw [isAdmissible_axisSwap_right, isAdmissible_M9, ← Equiv.eq_symm_apply, ← Equiv.eq_symm_apply]
  simp

/-- `(M11)`: admissible roles for `{.hExpected t, .gen (.hCandidate u)}` are
`{.notNextCol, .notSameRow}`. -/
theorem isAdmissible_M11 {t u : T} {delta : WMMid T} :
    IsAdmissible (.hExpected t) (.gen (.hCandidate u)) delta ↔
      delta = .notNextCol ∨ delta = .notSameRow := by
  refine ⟨?_, ?_⟩
  · rintro ⟨hne1, hne2, hsub, ⟨xl, hdxl, hl⟩, ⟨xr, hdxr, hr⟩⟩
    cases delta with
    | col | colSep => have h := hsub .tagCol (by simp); simp at h
    | notNextCol => exact Or.inl rfl
    | notSameCol | cell _ => have h := hsub .sameCol (by simp); simp at h
    | row | rowSep => have h := hsub .tagRow (by simp); simp at h
    | notNextRow | vExpected _ => have h := hsub .nextRow (by simp); simp at h
    | notSameRow => exact Or.inr rfl
    | hExpected s =>
      have h : s = t := by simpa using hsub (.key (.hSource s)) (by simp)
      subst h; exact (hne1 rfl).elim
    | gen g =>
      cases g with
      | colStep | hSource _ | vSource _ => have h := hsub .sameCol (by simp); simp at h
      | rowStep | vCandidate _ => have h := hsub .nextRow (by simp); simp at h
      | hCandidate s =>
        have h : s = u := by simpa using hsub (.key (.hCandidate s)) (by simp)
        subst h; exact (hne2 rfl).elim
    | provider g =>
      rw [WMMid.hasMax_provider] at hdxl hdxr; subst hdxl hdxr
      have hl' : g = .hSource t ∨ g = .colStep := by simpa using hl
      have hr' : g = .hCandidate u := by simpa using hr
      rcases hl' with rfl | rfl <;> cases hr'
  · rintro (rfl | rfl)
    · refine ⟨by simp, by simp, ?_, ⟨.nextCol, by simp⟩, ⟨.nextCol, by simp⟩⟩
      intro x hx; rw [WMMid.hasMax_notNextCol] at hx; subst hx; simp
    · refine ⟨by simp, by simp, ?_, ⟨.sameRow, by simp⟩, ⟨.sameRow, by simp⟩⟩
      intro x hx; rw [WMMid.hasMax_notSameRow] at hx; subst hx; simp

/-- `(M12)`: admissible roles for `{.vExpected t, .gen (.vCandidate u)}` are
`{.notNextRow, .notSameCol}` (by axis swap from `(M11)`). -/
theorem isAdmissible_M12 {t u : T} {delta : WMMid T} :
    IsAdmissible (.vExpected t) (.gen (.vCandidate u)) delta ↔
      delta = .notNextRow ∨ delta = .notSameCol := by
  change IsAdmissible ((WMMid.axisSwap T) (.hExpected t))
      ((WMMid.axisSwap T) (.gen (.hCandidate u))) delta ↔
    delta = .notNextRow ∨ delta = .notSameCol
  rw [isAdmissible_axisSwap_right, isAdmissible_M11, ← Equiv.eq_symm_apply, ← Equiv.eq_symm_apply]
  simp

/-! #### Concrete Realization Response-Role Consequences -/

section RespRoleConsequences

variable {D : WangSystem T} {K : Type v} [Finite K] [Nonempty K]

/-- Row `(M1)`: any response to `.col` and `.notNextCol` carries `.mid .colSep`. -/
theorem WMRealization.respRole_M1_eq_colSep (R : WMRealization D K)
    (hd : WMDemand D s(.col, .notNextCol)) {X Y : {A : Set K // A.Nonempty}}
    (hX : R.role X = some (.mid .col)) (hY : R.role Y = some (.mid .notNextCol)) :
    R.respRole hd hX hY = .mid .colSep := by
  obtain ⟨d, hd_eq, hadm⟩ := R.exists_mid_isAdmissible_respRole hd hX hY
  rw [hd_eq, isAdmissible_M1.mp hadm]

/-- Row `(M2)`: any response to `.colSep` and `.notSameCol` carries `.mid .col`. -/
theorem WMRealization.respRole_M2_eq_col (R : WMRealization D K)
    (hd : WMDemand D s(.colSep, .notSameCol)) {X Y : {A : Set K // A.Nonempty}}
    (hX : R.role X = some (.mid .colSep)) (hY : R.role Y = some (.mid .notSameCol)) :
    R.respRole hd hX hY = .mid .col := by
  obtain ⟨d, hd_eq, hadm⟩ := R.exists_mid_isAdmissible_respRole hd hX hY
  rw [hd_eq, isAdmissible_M2.mp hadm]

/-- Row `(M3)`: any response to `.row` and `.notNextRow` carries `.mid .rowSep`. -/
theorem WMRealization.respRole_M3_eq_rowSep (R : WMRealization D K)
    (hd : WMDemand D s(.row, .notNextRow)) {X Y : {A : Set K // A.Nonempty}}
    (hX : R.role X = some (.mid .row)) (hY : R.role Y = some (.mid .notNextRow)) :
    R.respRole hd hX hY = .mid .rowSep := by
  obtain ⟨d, hd_eq, hadm⟩ := R.exists_mid_isAdmissible_respRole hd hX hY
  rw [hd_eq, isAdmissible_M3.mp hadm]

/-- Row `(M4)`: any response to `.rowSep` and `.notSameRow` carries `.mid .row`. -/
theorem WMRealization.respRole_M4_eq_row (R : WMRealization D K)
    (hd : WMDemand D s(.rowSep, .notSameRow)) {X Y : {A : Set K // A.Nonempty}}
    (hX : R.role X = some (.mid .rowSep)) (hY : R.role Y = some (.mid .notSameRow)) :
    R.respRole hd hX hY = .mid .row := by
  obtain ⟨d, hd_eq, hadm⟩ := R.exists_mid_isAdmissible_respRole hd hX hY
  rw [hd_eq, isAdmissible_M4.mp hadm]

/-- Row `(M5)`: any response to `.col` and `.row` carries `.mid (.cell t)` for some `t : T`. -/
theorem WMRealization.respRole_M5_exists_cell (R : WMRealization D K)
    (hd : WMDemand D s(.col, .row)) {X Y : {A : Set K // A.Nonempty}}
    (hX : R.role X = some (.mid .col)) (hY : R.role Y = some (.mid .row)) :
    ∃ t : T, R.respRole hd hX hY = .mid (.cell t) := by
  obtain ⟨d, hd_eq, hadm⟩ := R.exists_mid_isAdmissible_respRole hd hX hY
  obtain ⟨t, rfl⟩ := isAdmissible_M5.mp hadm
  exact ⟨t, hd_eq⟩

/-- Row `(M6)`: any response to `.cell t` and `.provider g` carries `.mid (.gen g)`. -/
theorem WMRealization.respRole_M6_eq_gen (R : WMRealization D K) {t : T} {g : WMGen T}
    (hd : WMDemand D s(.cell t, .provider g)) {X Y : {A : Set K // A.Nonempty}}
    (hX : R.role X = some (.mid (.cell t))) (hY : R.role Y = some (.mid (.provider g))) :
    R.respRole hd hX hY = .mid (.gen g) := by
  obtain ⟨d, hd_eq, hadm⟩ := R.exists_mid_isAdmissible_respRole hd hX hY
  rw [hd_eq, isAdmissible_M6.mp hadm]

/-- Row `(M7)`: any response to `.colSep` and `.provider .colStep` carries `.mid (.gen .colStep)`.
-/
theorem WMRealization.respRole_M7_eq_colStep (R : WMRealization D K)
    (hd : WMDemand D s(.colSep, .provider .colStep)) {X Y : {A : Set K // A.Nonempty}}
    (hX : R.role X = some (.mid .colSep)) (hY : R.role Y = some (.mid (.provider .colStep))) :
    R.respRole hd hX hY = .mid (.gen .colStep) := by
  obtain ⟨d, hd_eq, hadm⟩ := R.exists_mid_isAdmissible_respRole hd hX hY
  rw [hd_eq, isAdmissible_M7.mp hadm]

/-- Row `(M8)`: any response to `.rowSep` and `.provider .rowStep` carries `.mid (.gen .rowStep)`.
-/
theorem WMRealization.respRole_M8_eq_rowStep (R : WMRealization D K)
    (hd : WMDemand D s(.rowSep, .provider .rowStep)) {X Y : {A : Set K // A.Nonempty}}
    (hX : R.role X = some (.mid .rowSep)) (hY : R.role Y = some (.mid (.provider .rowStep))) :
    R.respRole hd hX hY = .mid (.gen .rowStep) := by
  obtain ⟨d, hd_eq, hadm⟩ := R.exists_mid_isAdmissible_respRole hd hX hY
  rw [hd_eq, isAdmissible_M8.mp hadm]

/-- Row `(M9)`: any response to `.gen (.hSource t)` and `.gen .colStep` carries
`.mid .notSameCol` or `.mid (.hExpected t)`. -/
theorem WMRealization.respRole_M9_or (R : WMRealization D K) {t : T}
    (hd : WMDemand D s(.gen (.hSource t), .gen .colStep)) {X Y : {A : Set K // A.Nonempty}}
    (hX : R.role X = some (.mid (.gen (.hSource t))))
    (hY : R.role Y = some (.mid (.gen .colStep))) :
    R.respRole hd hX hY = .mid .notSameCol ∨ R.respRole hd hX hY = .mid (.hExpected t) := by
  obtain ⟨d, hd_eq, hadm⟩ := R.exists_mid_isAdmissible_respRole hd hX hY
  rcases isAdmissible_M9.mp hadm with rfl | rfl
  · exact Or.inl hd_eq
  · exact Or.inr hd_eq

/-- Row `(M10)`: any response to `.gen (.vSource t)` and `.gen .rowStep` carries
`.mid .notSameRow` or `.mid (.vExpected t)`. -/
theorem WMRealization.respRole_M10_or (R : WMRealization D K) {t : T}
    (hd : WMDemand D s(.gen (.vSource t), .gen .rowStep)) {X Y : {A : Set K // A.Nonempty}}
    (hX : R.role X = some (.mid (.gen (.vSource t))))
    (hY : R.role Y = some (.mid (.gen .rowStep))) :
    R.respRole hd hX hY = .mid .notSameRow ∨ R.respRole hd hX hY = .mid (.vExpected t) := by
  obtain ⟨d, hd_eq, hadm⟩ := R.exists_mid_isAdmissible_respRole hd hX hY
  rcases isAdmissible_M10.mp hadm with rfl | rfl
  · exact Or.inl hd_eq
  · exact Or.inr hd_eq

/-- Row `(M11)`: any response to `.hExpected t` and `.gen (.hCandidate u)` carries
`.mid .notNextCol` or `.mid .notSameRow`. -/
theorem WMRealization.respRole_M11_or (R : WMRealization D K) {t u : T}
    (hd : WMDemand D s(.hExpected t, .gen (.hCandidate u))) {X Y : {A : Set K // A.Nonempty}}
    (hX : R.role X = some (.mid (.hExpected t)))
    (hY : R.role Y = some (.mid (.gen (.hCandidate u)))) :
    R.respRole hd hX hY = .mid .notNextCol ∨ R.respRole hd hX hY = .mid .notSameRow := by
  obtain ⟨d, hd_eq, hadm⟩ := R.exists_mid_isAdmissible_respRole hd hX hY
  rcases isAdmissible_M11.mp hadm with rfl | rfl
  · exact Or.inl hd_eq
  · exact Or.inr hd_eq

/-- Row `(M12)`: any response to `.vExpected t` and `.gen (.vCandidate u)` carries
`.mid .notNextRow` or `.mid .notSameCol`. -/
theorem WMRealization.respRole_M12_or (R : WMRealization D K) {t u : T}
    (hd : WMDemand D s(.vExpected t, .gen (.vCandidate u))) {X Y : {A : Set K // A.Nonempty}}
    (hX : R.role X = some (.mid (.vExpected t)))
    (hY : R.role Y = some (.mid (.gen (.vCandidate u)))) :
    R.respRole hd hX hY = .mid .notNextRow ∨ R.respRole hd hX hY = .mid .notSameCol := by
  obtain ⟨d, hd_eq, hadm⟩ := R.exists_mid_isAdmissible_respRole hd hX hY
  rcases isAdmissible_M12.mp hadm with rfl | rfl
  · exact Or.inl hd_eq
  · exact Or.inr hd_eq

end RespRoleConsequences

end Admissibility

end Papers.arxiv_2609_11576

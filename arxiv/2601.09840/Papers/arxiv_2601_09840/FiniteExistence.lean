module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Domínguez Corella, Trí Minh Lê,
   "A note on absolutely minimal extensions in finite metric spaces", arXiv:2601.09840,
   https://arxiv.org/abs/2601.09840. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_09840.Basic

/-!
# Existence of Relative AMLEs on Small Finite Metric Spaces

This module formalizes the finite-dimensional compactness argument and positive existence results
for absolutely minimal Lipschitz extensions relative to `𝒫 Aᶜ` from Alberto Domínguez Corella and
Trí Minh Lê, *"A note on absolutely minimal extensions in finite metric spaces"*
(`CL_2026_Discrete_AMLE.tex`, arXiv:2601.09840v1):

1. Compactness of the set `{g : X → ℝ | IsMinimalLipschitzExt f g}` of minimal Lipschitz
   extensions on a finite metric space `X` (`isCompact_setOf_isMinimalLipschitzExt`), via the
   pointwise McShane–Whitney bounds and closedness of the Lipschitz-seminorm constraint.
2. Continuity of the restricted Lipschitz seminorm `g ↦ Metric.lipschitzSeminorm (U.domRestrict g)`
   on `X → ℝ` for any subset `U ⊆ X` of a finite metric space
   (`continuous_lipschitzSeminorm_domRestrict`), and attainment of its minimum over
   `{g : X → ℝ | IsMinimalLipschitzExt f g}` (`exists_minimalLipschitzExt_min_lipschitzSeminorm`).
3. Existence of an AMLE relative to `𝒫 Aᶜ` whenever `Aᶜ` has at most two points in a finite
   metric space (`exists_isRelativeAMLE_of_encard_compl_le_two`,
   `exists_isRelativeAMLE_of_card_sub_two`), and for every function on a nonempty subset of a
   metric space with at most four points (`exists_isRelativeAMLE_of_card_le_four`,
   `exists_isRelativeAMLE_four_point`).

## Main declarations

* `isCompact_setOf_isMinimalLipschitzExt`: compactness of the set of minimal Lipschitz
  extensions of `f : A → ℝ` on a finite metric space `X`.
* `continuous_lipschitzSeminorm_domRestrict`: continuity of
  `g ↦ lipschitzSeminorm (U.domRestrict g)` on `X → ℝ` for any `U : Set X` in a finite metric space.
* `exists_minimalLipschitzExt_min_lipschitzSeminorm`: existence of a minimal Lipschitz extension
  minimizing `lipschitzSeminorm (U.domRestrict g)`.
* `exists_isRelativeAMLE_of_encard_compl_le_two`: existence of a relative AMLE when `Aᶜ.encard ≤ 2`.
* `exists_isRelativeAMLE_of_card_sub_two`: existence of a relative AMLE when `Fintype.card X = n`
  and `A.ncard + 2 = n`.
* `exists_isRelativeAMLE_of_card_le_four`, `exists_isRelativeAMLE_four_point`: existence of a
  relative AMLE for any function on a nonempty subset of a metric space with at most four points
  (in particular, four points).

## Source correspondence

* Section 2.1, `\eqref{minseq}` and compactness via McShane–Whitney bounds:
  `isCompact_setOf_isMinimalLipschitzExt`, `continuous_lipschitzSeminorm_domRestrict`,
  `exists_minimalLipschitzExt_min_lipschitzSeminorm`.
* Remark 2.1: `exists_isRelativeAMLE_of_encard_compl_le_two`,
  `exists_isRelativeAMLE_of_card_sub_two`.
* Proposition 1.2: `exists_isRelativeAMLE_of_card_le_four`,
  `exists_isRelativeAMLE_four_point`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_09840

open Set Metric

section CompactnessAndMinimization

private lemma continuous_finset_sup' {α ι : Type*} [TopologicalSpace α]
    {s : Finset ι} (hs : s.Nonempty) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun a ↦ s.sup' hs (fun i ↦ f i a) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i =>
    simpa using hf i (Finset.mem_singleton_self i)
  | cons i t hi ht ih =>
    have hcons :
        (fun a ↦ (Finset.cons i t hi).sup' (Finset.cons_nonempty hi) (fun j ↦ f j a)) =
          fun a ↦ max (f i a) (t.sup' ht (fun j ↦ f j a)) := by
      ext a
      exact Finset.sup'_cons ht (fun j ↦ f j a)
    rw [hcons]
    exact (hf i (Finset.mem_cons_self i t)).max
      (ih fun j hj ↦ hf j (Finset.mem_cons_of_mem hj))

/-- On a metric space `X`, the set of minimal Lipschitz extensions of any function
`f : A → ℝ` on a nonempty subset `A ⊆ X` is compact in the product topology on `X → ℝ`. -/
theorem isCompact_setOf_isMinimalLipschitzExt {X : Type*} [MetricSpace X]
    {A : Set X} (hA : A.Nonempty) (f : A → ℝ) :
    IsCompact {g : X → ℝ | IsMinimalLipschitzExt f g} := by
  let K : Set (X → ℝ) :=
    Set.pi Set.univ fun x ↦ Set.Icc (mcShaneExt f x) (whitneyExt f x)
  have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub : {g : X → ℝ | IsMinimalLipschitzExt f g} ⊆ K := by
    intro g hg x _
    exact ⟨hg.mcShaneExt_le hA x, hg.le_whitneyExt hA x⟩
  have heq :
      {g : X → ℝ | IsMinimalLipschitzExt f g} =
        (⋂ y : A, {g : X → ℝ | g y = f y}) ∩
          (⋂ x : X, ⋂ y : X, {g : X → ℝ | |g x - g y| ≤ lipschitzSeminorm f * dist x y}) := by
    ext g
    simp only [mem_ofPred_eq, isMinimalLipschitzExt_iff_dist_le, mem_inter_iff, mem_iInter]
    refine and_congr_left' ⟨fun h y ↦ congrFun h y, fun h ↦ funext h⟩
  have hclosed : IsClosed {g : X → ℝ | IsMinimalLipschitzExt f g} := by
    rw [heq]
    refine IsClosed.inter
      (isClosed_iInter fun y ↦ isClosed_eq (continuous_apply (y : X)) continuous_const)
      (isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
        isClosed_le ((continuous_apply x).sub (continuous_apply y)).abs continuous_const)
  exact hK.of_isClosed_subset hclosed hsub

/-- On a finite metric space `X`, the restricted Lipschitz seminorm
`g ↦ lipschitzSeminorm (U.domRestrict g)` is continuous on `X → ℝ` for every subset `U ⊆ X`. -/
theorem continuous_lipschitzSeminorm_domRestrict {X : Type*} [MetricSpace X] [Finite X]
    (U : Set X) :
    Continuous fun g : X → ℝ ↦ lipschitzSeminorm (U.domRestrict g) := by
  by_cases hU : U.Subsingleton
  · have hconst :
        (fun g : X → ℝ ↦ lipschitzSeminorm (U.domRestrict g)) = fun _ ↦ 0 :=
      funext fun g ↦ lipschitzSeminorm_restrict_subsingleton hU g
    rw [hconst]
    exact continuous_const
  · obtain ⟨a, ha, b, hb, hab⟩ := Set.not_subsingleton_iff.mp hU
    let P : Set (X × X) := {p : X × X | p.1 ∈ U ∧ p.2 ∈ U ∧ p.1 ≠ p.2}
    have hP_fin : P.Finite := Set.toFinite P
    let S : Finset (X × X) := hP_fin.toFinset
    have hSne : S.Nonempty := ⟨(a, b), hP_fin.mem_toFinset.mpr ⟨ha, hb, hab⟩⟩
    have hformula :
        (fun g : X → ℝ ↦ lipschitzSeminorm (U.domRestrict g)) =
          fun g ↦ S.sup' hSne fun p ↦ dist (g p.1) (g p.2) / dist p.1 p.2 := by
      ext g
      rw [lipschitzSeminorm_restrict_eq_sSup (isLipschitz_of_finite (U.domRestrict g))]
      refine le_antisymm ?_ ?_
      · refine csSup_le ⟨dist (g a) (g b) / dist a b, a, ha, b, hb, hab, rfl⟩ ?_
        rintro _ ⟨x, hx, y, hy, hxy, rfl⟩
        exact Finset.le_sup' (fun p : X × X ↦ dist (g p.1) (g p.2) / dist p.1 p.2)
          (hP_fin.mem_toFinset.mpr (show (x, y) ∈ P from ⟨hx, hy, hxy⟩))
      · refine Finset.sup'_le hSne _ fun p hp ↦ ?_
        obtain ⟨hx, hy, hxy⟩ := hP_fin.mem_toFinset.mp hp
        refine le_csSup ?_ ⟨p.1, hx, p.2, hy, hxy, rfl⟩
        refine ⟨S.sup' hSne (fun q ↦ dist (g q.1) (g q.2) / dist q.1 q.2), ?_⟩
        rintro _ ⟨x, hx', y, hy', hxy', rfl⟩
        exact Finset.le_sup' (fun q : X × X ↦ dist (g q.1) (g q.2) / dist q.1 q.2)
          (hP_fin.mem_toFinset.mpr (show (x, y) ∈ P from ⟨hx', hy', hxy'⟩))
    rw [hformula]
    refine continuous_finset_sup' hSne fun p _ ↦ ?_
    exact ((continuous_apply p.1).dist (continuous_apply p.2)).div_const (dist p.1 p.2)

/-- On a finite metric space `X`, for any nonempty `A ⊆ X`, `f : A → ℝ`, and `U ⊆ X`, there exists a
minimal Lipschitz extension `h` of `f` minimizing `g ↦ lipschitzSeminorm (U.domRestrict g)` among
all minimal Lipschitz extensions of `f`. -/
theorem exists_minimalLipschitzExt_min_lipschitzSeminorm {X : Type*} [MetricSpace X] [Finite X]
    {A : Set X} (hA : A.Nonempty) (f : A → ℝ) (U : Set X) :
    ∃ h : X → ℝ, IsMinimalLipschitzExt f h ∧
      ∀ g : X → ℝ, IsMinimalLipschitzExt f g →
        lipschitzSeminorm (U.domRestrict h) ≤ lipschitzSeminorm (U.domRestrict g) := by
  let M : Set (X → ℝ) := {g : X → ℝ | IsMinimalLipschitzExt f g}
  have hM_ne : M.Nonempty := exists_isMinimalLipschitzExt (isLipschitz_of_finite f)
  have hM_comp : IsCompact M := isCompact_setOf_isMinimalLipschitzExt hA f
  obtain ⟨h, hhM, hhmin⟩ :=
    hM_comp.exists_isMinOn hM_ne (continuous_lipschitzSeminorm_domRestrict U).continuousOn
  exact ⟨h, hhM, fun g hg ↦ hhmin hg⟩

end CompactnessAndMinimization

section FiniteExistence

private lemma subsingleton_of_ncard_le_one {α : Type*} {S : Set α}
    (hfin : S.Finite) (hle : S.ncard ≤ 1) : S.Subsingleton := by
  by_contra hsub
  obtain ⟨a, ha, b, hb, hab⟩ := Set.not_subsingleton_iff.mp hsub
  have hpair : ({a, b} : Set α) ⊆ S := Set.pair_subset ha hb
  have htwo : ({a, b} : Set α).ncard = 2 := Set.ncard_pair hab
  have hle2 : ({a, b} : Set α).ncard ≤ S.ncard := Set.ncard_le_ncard hpair hfin
  omega

/-- In a finite metric space `X`, if the complement `Aᶜ` has at most two elements, then every
Lipschitz function `f : A → ℝ` admits an AMLE relative to `𝒫 Aᶜ`. -/
theorem exists_isRelativeAMLE_of_encard_compl_le_two {X : Type*} [MetricSpace X] [Finite X]
    {A : Set X} (hAc : Aᶜ.encard ≤ 2) {f : A → ℝ} (hf : IsLipschitz f) :
    ∃ h : X → ℝ, IsRelativeAMLE (𝒫 Aᶜ) f h := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · obtain ⟨h, hh⟩ := exists_isRelativeAMLE_univ_of_subsingleton Set.subsingleton_empty f
    exact ⟨h, hh.of_univ⟩
  · by_cases hsub : Aᶜ.Subsingleton
    · obtain ⟨h, hh⟩ := exists_isMinimalLipschitzExt hf
      exact ⟨h, hh.isRelativeAMLE_powerset_compl_of_subsingleton hsub⟩
    · have hAc_fin : Aᶜ.Finite := Set.toFinite Aᶜ
      have hAc_ncard : Aᶜ.ncard = 2 := by
        have hgt : 1 < Aᶜ.ncard := by
          by_contra hle
          exact hsub (subsingleton_of_ncard_le_one hAc_fin (Nat.not_lt.mp hle))
        have hle2 : Aᶜ.ncard ≤ 2 := by
          have hcoe : (Aᶜ.ncard : ℕ∞) ≤ 2 := by
            simpa only [hAc_fin.cast_ncard_eq] using hAc
          exact Nat.cast_le.mp hcoe
        omega
      obtain ⟨h, hh, hmin⟩ := exists_minimalLipschitzExt_min_lipschitzSeminorm hA f Aᶜ
      refine ⟨h, hh, fun U hU g hg _ ↦ ?_⟩
      have hU_le : U.ncard ≤ 2 := hAc_ncard ▸ Set.ncard_le_ncard hU hAc_fin
      rcases Nat.lt_or_eq_of_le hU_le with hlt | heq
      · have hU_sub : U.Subsingleton :=
          subsingleton_of_ncard_le_one (Set.toFinite U) (Nat.lt_succ_iff.mp hlt)
        rw [lipschitzSeminorm_restrict_subsingleton hU_sub h]
        exact lipschitzSeminorm_nonneg _
      · have hU_eq : U = Aᶜ :=
          Set.eq_of_subset_of_ncard_le hU (by omega) hAc_fin
        rw [hU_eq]
        exact hmin g hg

/-- In an `n`-point metric space `X`, if `A ⊆ X` has `n - 2` elements (`A.ncard + 2 = n`), then
every Lipschitz function `f : A → ℝ` admits an AMLE relative to `𝒫 Aᶜ`. -/
theorem exists_isRelativeAMLE_of_card_sub_two {X : Type*} [MetricSpace X] [Fintype X]
    {n : ℕ} (hn : Fintype.card X = n) {A : Set X} (hA : A.ncard + 2 = n)
    {f : A → ℝ} (hf : IsLipschitz f) :
    ∃ h : X → ℝ, IsRelativeAMLE (𝒫 Aᶜ) f h := by
  have hcompl : Aᶜ.ncard = 2 := by
    have hsum : A.ncard + Aᶜ.ncard = Fintype.card X :=
      (Set.ncard_add_ncard_compl A).trans Nat.card_eq_fintype_card
    omega
  have hAc : Aᶜ.encard ≤ 2 := by
    rw [← (Set.toFinite Aᶜ).cast_ncard_eq, hcompl]
    exact le_rfl
  exact exists_isRelativeAMLE_of_encard_compl_le_two hAc hf

/-- On a finite metric space `X` with at most four points, every real-valued function on a nonempty
subset `A ⊆ X` admits an AMLE relative to `𝒫 Aᶜ`. -/
theorem exists_isRelativeAMLE_of_card_le_four {X : Type*} [MetricSpace X] [Fintype X]
    (hcard : Fintype.card X ≤ 4) {A : Set X} (hA : A.Nonempty) (f : A → ℝ) :
    ∃ h : X → ℝ, IsRelativeAMLE (𝒫 Aᶜ) f h := by
  obtain ⟨a₀, ha₀⟩ := hA
  have hA_pos : 1 ≤ A.ncard := by
    have hle : ({a₀} : Set X).ncard ≤ A.ncard :=
      Set.ncard_le_ncard (Set.singleton_subset_iff.mpr ha₀) (Set.toFinite A)
    simpa only [Set.ncard_singleton] using hle
  by_cases hA_one : A.ncard = 1
  · obtain ⟨h, hh⟩ :=
      exists_isRelativeAMLE_univ_of_subsingleton
        (subsingleton_of_ncard_le_one (Set.toFinite A) hA_one.le) f
    exact ⟨h, hh.of_univ⟩
  · have hcompl : Aᶜ.ncard ≤ 2 := by
      have hsum : A.ncard + Aᶜ.ncard = Fintype.card X :=
        (Set.ncard_add_ncard_compl A).trans Nat.card_eq_fintype_card
      omega
    have hAc : Aᶜ.encard ≤ 2 := by
      rw [← (Set.toFinite Aᶜ).cast_ncard_eq]
      exact Nat.cast_le.mpr hcompl
    exact exists_isRelativeAMLE_of_encard_compl_le_two hAc (isLipschitz_of_finite f)

/-- On a four-point metric space `X`, every real-valued function on a nonempty subset `A ⊆ X`
admits an AMLE relative to `𝒫 Aᶜ`. -/
theorem exists_isRelativeAMLE_four_point {X : Type*} [MetricSpace X] [Fintype X]
    (hcard : Fintype.card X = 4) {A : Set X} (hA : A.Nonempty) (f : A → ℝ) :
    ∃ h : X → ℝ, IsRelativeAMLE (𝒫 Aᶜ) f h :=
  exists_isRelativeAMLE_of_card_le_four hcard.le hA f

end FiniteExistence

end Papers.arxiv_2601_09840

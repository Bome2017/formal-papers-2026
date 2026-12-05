module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simone Costa, Stefano Della Fiore, "New
   bounds for (weak) sequenceability in $\mathbb{Z}_k$", arXiv:2602.19989,
   https://arxiv.org/abs/2602.19989v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SubsetSequencing.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.UniformOn

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.UniformSampling

/-!
# Combinatorial and Discrete Product-Measure Utilities for the One-Shot Model

Provides finite permutation anti-concentration, binomial bounds, modular residue-class
uniformity, and finite product-of-`uniformOn` probability reduction lemmas used in the one-shot
splitting and ordering construction (`arXiv:2602.19989v1`):

1. **Permutation subset and fiber anti-concentration (`card_perm_subset_sum_eq_le`,
   `card_perm_fiber_subset_sum_eq_le`)**: generalizes `card_perm_prefix_sum_eq_le` from prefixes
   to arbitrary subsets `S : Finset (Fin m)` and to conditional fibers fixing `π` outside `I`.
2. **Binomial bounds (`choose_le_choose_of_le_sub`, `choose_quarter_le_choose_mul`,
   `choose_ge_div_pow`, `four_pow_le_choose_four_mul`)**: monotonicity and elementary exponential
   lower bounds for `Nat.choose q K` and `Nat.choose (4 * q) q`.
3. **Finite discrete product-measure utilities (`card_mod_filter_eq`,
   `measureReal_pi_uniformOn_eq_card_div`, `uniformOn_subset_toReal_le`)**: exact cardinality
   bridge for `Measure.pi` of `uniformOn` distributions, exact uniform pushforward modulo a divisor
   `c ∣ M`, and conditional-to-unconditional probability comparison on finite sets.

## Main declarations

* `Papers.arxiv_2602_19989.card_perm_subset_sum_eq_le`: subset-sum anti-concentration over
  `Equiv.Perm (Fin m)`.
* `Papers.arxiv_2602_19989.card_perm_fiber_subset_sum_eq_le`: conditional subset-sum
  anti-concentration on `I` when `π` outside `I` is fixed and the target depends on the outside
  restriction.
* `Papers.arxiv_2602_19989.choose_le_choose_of_le_sub`,
  `Papers.arxiv_2602_19989.choose_quarter_le_choose_mul`,
  `Papers.arxiv_2602_19989.choose_ge_div_pow`,
  `Papers.arxiv_2602_19989.four_pow_le_choose_four_mul`: binomial bounds for Type I and Type II
  estimates.
* `Papers.arxiv_2602_19989.card_mod_filter_eq`,
  `Papers.arxiv_2602_19989.measureReal_pi_uniformOn_eq_card_div`,
  `Papers.arxiv_2602_19989.uniformOn_subset_toReal_le`: discrete probability counting identities.

## Source correspondence

* Section 2.3 of `new.tex`.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2602_19989

/-! ### 1. Permutation Subset and Fiber Anti-Concentration -/

private def restrictPermSub {m : ℕ} (I S₀ : Finset (Fin m))
    (π : Equiv.Perm (Fin m)) (hπ : I.image π = S₀) : I ≃ S₀ where
  toFun x := ⟨π x.1, by rw [← hπ]; exact Finset.mem_image_of_mem π x.2⟩
  invFun y := ⟨π.symm y.1, by
    have hy : y.1 ∈ I.image π := by rw [hπ]; exact y.2
    rcases Finset.mem_image.mp hy with ⟨x, hx, hxy⟩
    simpa [← hxy] using hx⟩
  left_inv x := Subtype.ext (π.symm_apply_apply x.1)
  right_inv y := Subtype.ext (π.apply_symm_apply y.1)

private def restrictPermCompl {m : ℕ} (I S₀ : Finset (Fin m))
    (π : Equiv.Perm (Fin m)) (hπ : I.image π = S₀) :
    (Iᶜ : Finset (Fin m)) ≃ (S₀ᶜ : Finset (Fin m)) where
  toFun x := ⟨π x.1, Finset.mem_compl.mpr fun hmem ↦ by
    have hx : x.1 ∈ I := by
      have hmem' : π x.1 ∈ I.image π := by rw [hπ]; exact hmem
      rcases Finset.mem_image.mp hmem' with ⟨z, hz, hzx⟩
      exact (π.injective hzx) ▸ hz
    exact (Finset.mem_compl.mp x.2) hx⟩
  invFun y := ⟨π.symm y.1, Finset.mem_compl.mpr fun hmem ↦ by
    have hy : y.1 ∈ I.image π :=
      Finset.mem_image.mpr ⟨π.symm y.1, hmem, π.apply_symm_apply y.1⟩
    rw [hπ] at hy
    exact (Finset.mem_compl.mp y.2) hy⟩
  left_inv x := Subtype.ext (π.symm_apply_apply x.1)
  right_inv y := Subtype.ext (π.apply_symm_apply y.1)

private lemma card_perm_image_eq_le' {m : ℕ} (I S₀ : Finset (Fin m)) :
    #(Finset.univ.filter (fun π : Equiv.Perm (Fin m) ↦ I.image π = S₀)) ≤
      Nat.factorial #I * Nat.factorial #(Iᶜ) := by
  let F := Finset.univ.filter (fun π : Equiv.Perm (Fin m) ↦ I.image π = S₀)
  by_cases hne : F.Nonempty
  · obtain ⟨π₀, hπ₀_mem⟩ := hne
    have hπ₀ : I.image π₀ = S₀ := (Finset.mem_filter.mp hπ₀_mem).2
    let eL := restrictPermSub I S₀ π₀ hπ₀
    let eR := restrictPermCompl I S₀ π₀ hπ₀
    let φ : Equiv.Perm (Fin m) →
        (I ≃ S₀) × ((Iᶜ : Finset (Fin m)) ≃ (S₀ᶜ : Finset (Fin m))) :=
      fun π ↦ if h : I.image π = S₀ then
        (restrictPermSub I S₀ π h, restrictPermCompl I S₀ π h) else (eL, eR)
    have hinj : Set.InjOn φ F := by
      intro π₁ h₁ π₂ h₂ hEq
      have hp₁ : I.image π₁ = S₀ := (Finset.mem_filter.mp h₁).2
      have hp₂ : I.image π₂ = S₀ := (Finset.mem_filter.mp h₂).2
      simp only [φ, hp₁, ↓reduceDIte, hp₂, Prod.mk.injEq] at hEq
      refine Equiv.ext fun j ↦ ?_
      by_cases hj : j ∈ I
      · exact congrArg Subtype.val (DFunLike.congr_fun hEq.1 ⟨j, hj⟩)
      · have hj' : j ∈ Iᶜ := Finset.mem_compl.mpr hj
        exact congrArg Subtype.val (DFunLike.congr_fun hEq.2 ⟨j, hj'⟩)
    have hle : #F ≤ #(Finset.univ :
        Finset ((I ≃ S₀) × ((Iᶜ : Finset (Fin m)) ≃ (S₀ᶜ : Finset (Fin m))))) :=
      Finset.card_le_card_of_injOn φ (fun _ _ ↦ Finset.mem_univ _) hinj
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_equiv eL, Fintype.card_equiv eR,
      Fintype.card_coe, Fintype.card_coe] at hle
    exact hle
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    change #F ≤ _
    rw [hne, Finset.card_empty]
    exact Nat.zero_le _

/-- For an additively dissociated set `D : Finset G` with `e : Fin m ≃ D`, any subset
`S : Finset (Fin m)`, and any `x : G`, the number of permutations `π : Equiv.Perm (Fin m)` whose
`S`-sum `∑ j ∈ S, (e (π j)).1` equals `x` satisfies `#filter * Nat.choose m #S ≤ m!`. -/
theorem card_perm_subset_sum_eq_le {G : Type*} [AddCommGroup G] [DecidableEq G] {m : ℕ}
    {D : Finset G} (hD : AddDissociated (D : Set G)) (e : Fin m ≃ D) (S : Finset (Fin m))
    (x : G) :
    #(Finset.univ.filter (fun π : Equiv.Perm (Fin m) ↦ ∑ j ∈ S, (e (π j)).1 = x)) *
        Nat.choose m #S ≤ Nat.factorial m := by
  let F := Finset.univ.filter (fun π : Equiv.Perm (Fin m) ↦ ∑ j ∈ S, (e (π j)).1 = x)
  by_cases hne : F.Nonempty
  · obtain ⟨π₀, hπ₀_mem⟩ := hne
    let S₀ : Finset (Fin m) := S.image π₀
    have hsum₀ : ∑ j ∈ S₀, (e j).1 = x := by
      have h1 := (Finset.mem_filter.mp hπ₀_mem).2
      rw [Finset.sum_image (fun j₁ _ j₂ _ h ↦ π₀.injective h)]
      exact h1
    have hinj_e : Function.Injective (fun j : Fin m ↦ (e j).1) :=
      Subtype.coe_injective.comp e.injective
    have hF_sub : F ⊆ Finset.univ.filter (fun π : Equiv.Perm (Fin m) ↦ S.image π = S₀) := by
      intro π hπ
      have hsum : ∑ j ∈ S.image π, (e j).1 = ∑ j ∈ S₀, (e j).1 := by
        have h1 := (Finset.mem_filter.mp hπ).2
        rw [Finset.sum_image (fun j₁ _ j₂ _ h ↦ π.injective h)]
        exact h1.trans hsum₀.symm
      have himg_eq : (S.image π).image (fun j ↦ (e j).1) = S₀.image (fun j ↦ (e j).1) := by
        refine hD (fun y hy ↦ ?_) (fun y hy ↦ ?_) ?_
        · rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
          exact (e j).2
        · rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
          exact (e j).2
        · dsimp only
          rw [Finset.sum_image (fun j₁ _ j₂ _ h ↦ hinj_e h),
            Finset.sum_image (fun j₁ _ j₂ _ h ↦ hinj_e h), hsum]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ π, Finset.image_injective hinj_e himg_eq⟩
    have hS_le : #S ≤ m := (Finset.card_le_univ S).trans_eq (Fintype.card_fin m)
    have hcard_le : #F ≤ Nat.factorial #S * Nat.factorial (m - #S) := by
      have h1 := (Finset.card_le_card hF_sub).trans (card_perm_image_eq_le' S S₀)
      have hcompl : #(Sᶜ) = m - #S := by rw [Finset.card_compl, Fintype.card_fin]
      rwa [hcompl] at h1
    calc
      #F * Nat.choose m #S
        ≤ Nat.factorial #S * Nat.factorial (m - #S) * Nat.choose m #S :=
          Nat.mul_le_mul_right _ hcard_le
      _ = Nat.choose m #S * Nat.factorial #S * Nat.factorial (m - #S) := by ring
      _ = Nat.factorial m := Nat.choose_mul_factorial_mul_factorial hS_le
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    change #F * _ ≤ _
    rw [hne, Finset.card_empty, zero_mul]
    exact Nat.zero_le _

private def extendPermOn {m : ℕ} (I : Finset (Fin m)) (τ : Equiv.Perm I) :
    Equiv.Perm (Fin m) where
  toFun j := if hj : j ∈ I then (τ ⟨j, hj⟩).1 else j
  invFun j := if hj : j ∈ I then (τ.symm ⟨j, hj⟩).1 else j
  left_inv j := by
    by_cases hj : j ∈ I
    · have hmem : (τ ⟨j, hj⟩).1 ∈ I := (τ ⟨j, hj⟩).2
      simp only [hj, ↓reduceDIte, hmem, Subtype.coe_eta, Equiv.symm_apply_apply]
    · simp only [hj, ↓reduceDIte]
  right_inv j := by
    by_cases hj : j ∈ I
    · have hmem : (τ.symm ⟨j, hj⟩).1 ∈ I := (τ.symm ⟨j, hj⟩).2
      simp only [hj, ↓reduceDIte, hmem, Subtype.coe_eta, Equiv.apply_symm_apply]
    · simp only [hj, ↓reduceDIte]

private lemma extendPermOn_injective {m : ℕ} (I : Finset (Fin m)) :
    Function.Injective (extendPermOn I) := by
  intro τ₁ τ₂ h
  refine Equiv.ext fun x ↦ Subtype.ext ?_
  have h1 := congrArg (fun σ : Equiv.Perm (Fin m) ↦ σ x.1) h
  simpa [extendPermOn, x.2] using h1

private lemma extendPermOn_mem {m : ℕ} (I : Finset (Fin m)) (τ : Equiv.Perm I) {j : Fin m}
    (hj : j ∈ I) : extendPermOn I τ j = (τ ⟨j, hj⟩).1 := by
  change (if h : j ∈ I then (τ ⟨j, h⟩).1 else j) = (τ ⟨j, hj⟩).1
  split_ifs
  rfl

private lemma extendPermOn_notMem {m : ℕ} (I : Finset (Fin m)) (τ : Equiv.Perm I) {j : Fin m}
    (hj : j ∉ I) : extendPermOn I τ j = j := by
  change (if h : j ∈ I then (τ ⟨j, h⟩).1 else j) = j
  split_ifs
  rfl

private lemma card_perm_subtype_eq_factorial {m : ℕ} (I : Finset (Fin m)) :
    #(Finset.univ : Finset (Equiv.Perm I)) = Nat.factorial #I := by
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_coe]

/-- Conditional subset-sum anti-concentration on a block `I : Finset (Fin m)`: when `rest π`
records the values of `π` outside `I` and `target (rest π)` is any `rest π`-measurable target
element, any subset `S ⊆ I` satisfies
`#{π | ∑ j ∈ S, (e (π j)).1 = target (rest π)} * Nat.choose #I #S ≤ m!`. -/
theorem card_perm_fiber_subset_sum_eq_le {G : Type*} [AddCommGroup G] [DecidableEq G] {m : ℕ}
    {D : Finset G} (hD : AddDissociated (D : Set G)) (e : Fin m ≃ D) (I S : Finset (Fin m))
    (hSI : S ⊆ I) (target : ({j : Fin m // j ∉ I} → Fin m) → G) :
    #(Finset.univ.filter (fun π : Equiv.Perm (Fin m) ↦
        ∑ j ∈ S, (e (π j)).1 = target (fun j ↦ π j.1))) * Nat.choose #I #S ≤
      Nat.factorial m := by
  classical
  let rest : Equiv.Perm (Fin m) → ({j : Fin m // j ∉ I} → Fin m) := fun π j ↦ π j.1
  let Bad := Finset.univ.filter (fun π : Equiv.Perm (Fin m) ↦
    ∑ j ∈ S, (e (π j)).1 = target (rest π))
  let W := (Finset.univ : Finset (Equiv.Perm (Fin m))).image rest
  let Fiber : ({j : Fin m // j ∉ I} → Fin m) → Finset (Equiv.Perm (Fin m)) := fun w ↦
    Finset.univ.filter (fun π : Equiv.Perm (Fin m) ↦ rest π = w)
  have hpart : Nat.factorial m = ∑ w ∈ W, #(Fiber w) := by
    have hcard := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Equiv.Perm (Fin m)))) (t := W) (f := rest)
      (fun π _ ↦ Finset.mem_image_of_mem rest (Finset.mem_univ π))
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hcard
    exact hcard
  have hBad_part : #Bad = ∑ w ∈ W, #(Bad.filter fun π ↦ rest π = w) :=
    Finset.card_eq_sum_card_fiberwise (s := Bad) (t := W) (f := rest)
      (fun π _ ↦ Finset.mem_image_of_mem rest (Finset.mem_univ π))
  have hfiber_bound : ∀ w ∈ W,
      #(Bad.filter fun π ↦ rest π = w) * Nat.choose #I #S ≤ #(Fiber w) := by
    intro w hw
    obtain ⟨π₀, _, rfl⟩ := Finset.mem_image.mp hw
    let φ : Equiv.Perm I → Equiv.Perm (Fin m) := fun τ ↦ (extendPermOn I τ).trans π₀
    have hφ_inj : Function.Injective φ := fun τ₁ τ₂ h ↦
      extendPermOn_injective I (Equiv.ext fun x ↦ by
        exact π₀.injective (DFunLike.congr_fun h x))
    have hφ_mem : ∀ τ : Equiv.Perm I, φ τ ∈ Fiber (rest π₀) := by
      intro τ
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun j ↦ ?_⟩
      change π₀ (extendPermOn I τ j.1) = π₀ j.1
      rw [extendPermOn_notMem I τ j.2]
    have hφ_surj : ∀ π ∈ Fiber (rest π₀), ∃ τ : Equiv.Perm I, φ τ = π := by
      intro π hπ
      have hrest : rest π = rest π₀ := (Finset.mem_filter.mp hπ).2
      let σ : Equiv.Perm (Fin m) := π.trans π₀.symm
      have hσ_mem : ∀ j : Fin m, j ∈ I ↔ σ j ∈ I := by
        have hnot : ∀ j : Fin m, j ∉ I → σ j = j := fun j hj ↦ by
          have := congrFun hrest ⟨j, hj⟩
          change π j = π₀ j at this
          dsimp only [σ, Equiv.coe_trans, Function.comp_apply]
          rw [this, π₀.symm_apply_apply]
        intro j
        constructor
        · intro hj
          by_contra hnot_mem
          have hfix : σ (σ j) = σ j := hnot (σ j) hnot_mem
          have hjj : σ j = j := σ.injective hfix
          exact hnot_mem (hjj.symm ▸ hj)
        · intro hσj
          by_contra hnot_mem
          exact hnot_mem ((hnot j hnot_mem) ▸ hσj)
      let τ : Equiv.Perm I :=
        { toFun := fun x ↦ ⟨σ x.1, (hσ_mem x.1).mp x.2⟩
          invFun := fun y ↦ ⟨σ.symm y.1, by
            by_contra hnot_mem
            have h1 : σ (σ.symm y.1) ∈ I := by simp
            exact (hσ_mem (σ.symm y.1)).mpr h1 |> fun h ↦ hnot_mem h⟩
          left_inv := fun x ↦ Subtype.ext (σ.symm_apply_apply x.1)
          right_inv := fun y ↦ Subtype.ext (σ.apply_symm_apply y.1) }
      refine ⟨τ, Equiv.ext fun j ↦ ?_⟩
      by_cases hj : j ∈ I
      · change π₀ (extendPermOn I τ j) = π j
        rw [extendPermOn_mem I τ hj]
        change π₀ (π₀.symm (π j)) = π j
        exact π₀.apply_symm_apply (π j)
      · change π₀ (extendPermOn I τ j) = π j
        rw [extendPermOn_notMem I τ hj]
        exact (congrFun hrest ⟨j, hj⟩).symm
    have hFiber_card : #(Fiber (rest π₀)) = Nat.factorial #I := by
      rw [← card_perm_subtype_eq_factorial I]
      symm
      refine Finset.card_bij (fun τ _ ↦ φ τ) (fun τ _ ↦ hφ_mem τ) (fun _ _ _ _ h ↦ hφ_inj h)
        (fun π hπ ↦ let ⟨τ, hτ⟩ := hφ_surj π hπ; ⟨τ, Finset.mem_univ _, hτ⟩)
    let D_I : Finset G := I.image (fun j ↦ (e (π₀ j)).1)
    have hinj_eπ : Function.Injective (fun j : Fin m ↦ (e (π₀ j)).1) :=
      Subtype.coe_injective.comp (e.injective.comp π₀.injective)
    have hD_I_sub : D_I ⊆ D := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
      exact (e (π₀ j)).2
    have hD_I_diss : AddDissociated (D_I : Set G) := hD.subset (Finset.coe_subset.mpr hD_I_sub)
    have hD_I_card : #D_I = #I := Finset.card_image_of_injective I hinj_eπ
    let eI0 : Fin #I ≃ I := I.equivFin.symm
    let eI : Fin #I ≃ D_I :=
      { toFun := fun r ↦ ⟨(e (π₀ (eI0 r).1)).1,
          Finset.mem_image_of_mem (fun j : Fin m ↦ (e (π₀ j)).1) (eI0 r).2⟩
        invFun := fun y ↦
          let x : Fin m := Classical.choose (Finset.mem_image.mp y.2)
          have hxI : x ∈ I := (Classical.choose_spec (Finset.mem_image.mp y.2)).1
          eI0.symm ⟨x, hxI⟩
        left_inv := fun r ↦ by
          dsimp only
          rw [Equiv.symm_apply_eq]
          refine Subtype.ext ?_
          have hmem : (e (π₀ (eI0 r).1)).1 ∈ I.image (fun j : Fin m ↦ (e (π₀ j)).1) :=
            Finset.mem_image_of_mem (fun j : Fin m ↦ (e (π₀ j)).1) (eI0 r).2
          have hspec := Classical.choose_spec (Finset.mem_image.mp hmem)
          exact hinj_eπ hspec.2
        right_inv := fun y ↦ by
          dsimp only
          ext
          have hspec := Classical.choose_spec (Finset.mem_image.mp y.2)
          simp only [Equiv.apply_symm_apply]
          exact hspec.2 }
    let eI_perm : Equiv.Perm (Fin #I) ≃ Equiv.Perm I := Equiv.permCongr eI0
    let φ_S : S → Fin #I := fun j ↦ eI0.symm ⟨j.1, hSI j.2⟩
    have hφ_S_inj : Function.Injective φ_S := fun j₁ j₂ h ↦
      Subtype.ext (congrArg (Subtype.val : I → Fin m) (eI0.symm.injective h))
    let S_fin : Finset (Fin #I) := S.attach.image φ_S
    have hS_fin_card : #S_fin = #S := by
      rw [Finset.card_image_of_injective _ hφ_S_inj, Finset.card_attach]
    let BadI := Finset.univ.filter (fun σ : Equiv.Perm (Fin #I) ↦
      ∑ r ∈ S_fin, (eI (σ r)).1 = target (rest π₀))
    let ψ : Equiv.Perm (Fin m) → Equiv.Perm (Fin #I) := fun π ↦
      if hfib : π ∈ Fiber (rest π₀) then eI_perm.symm (Classical.choose (hφ_surj π hfib)) else 1
    have hBad_le : #(Bad.filter fun π ↦ rest π = rest π₀) ≤ #BadI := by
      refine Finset.card_le_card_of_injOn ψ ?_ ?_
      · intro π hπ
        have hπ_mem : π ∈ Bad ∧ rest π = rest π₀ := Finset.mem_filter.mp hπ
        have hfib : π ∈ Fiber (rest π₀) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hπ_mem.2⟩
        dsimp only [ψ]
        rw [dite_eq_left hfib]
        let τ := Classical.choose (hφ_surj π hfib)
        have hτ : φ τ = π := Classical.choose_spec (hφ_surj π hfib)
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hsum_eq : ∑ r ∈ S_fin, (eI ((eI_perm.symm τ) r)).1 = ∑ j ∈ S, (e (π j)).1 := by
          rw [Finset.sum_image (fun j₁ _ j₂ _ h ↦ hφ_S_inj h)]
          rw [← Finset.sum_attach S (fun j ↦ (e (π j)).1)]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          change (e (π₀ (eI0 (eI0.symm (τ (eI0 (eI0.symm ⟨j.1, hSI j.2⟩))))).1)).1 =
            (e (π j.1)).1
          simp only [Equiv.apply_symm_apply]
          rw [← hτ]
          change (e (π₀ (τ ⟨j.1, hSI j.2⟩).1)).1 = (e (π₀ (extendPermOn I τ j.1))).1
          rw [extendPermOn_mem I τ (hSI j.2)]
        have hbad : ∑ j ∈ S, (e (π j)).1 = target (rest π) := (Finset.mem_filter.mp hπ_mem.1).2
        rw [hsum_eq, hbad, hπ_mem.2]
      · intro π₁ h₁ π₂ h₂ hEq
        have hfib₁ : π₁ ∈ Fiber (rest π₀) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h₁).2⟩
        have hfib₂ : π₂ ∈ Fiber (rest π₀) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h₂).2⟩
        dsimp only [ψ] at hEq
        rw [dite_eq_left hfib₁, dite_eq_left hfib₂] at hEq
        have hτ_eq := eI_perm.symm.injective hEq
        have hφ_eq := congrArg φ hτ_eq
        rwa [Classical.choose_spec (hφ_surj π₁ hfib₁),
          Classical.choose_spec (hφ_surj π₂ hfib₂)] at hφ_eq
    have hBadI_le := card_perm_subset_sum_eq_le hD_I_diss eI S_fin (target (rest π₀))
    rw [hS_fin_card] at hBadI_le
    rw [hFiber_card]
    exact (Nat.mul_le_mul_right _ hBad_le).trans hBadI_le
  rw [hBad_part, Finset.sum_mul, hpart]
  exact Finset.sum_le_sum hfiber_bound

/-! ### 2. Binomial Monotonicity and Exponential Lower Bounds -/

/-- If `K ≤ r` and `r ≤ n - K`, then `Nat.choose n K ≤ Nat.choose n r`. -/
theorem choose_le_choose_of_le_sub {n K r : ℕ} (hKr : K ≤ r) (hrn : r ≤ n - K) :
    Nat.choose n K ≤ Nat.choose n r := by
  have hmono : ∀ a b : ℕ, a ≤ b → b ≤ n / 2 → Nat.choose n a ≤ Nat.choose n b := by
    intro a b hab hb
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction d with
    | zero => simp
    | succ u ih =>
      have h1 : Nat.choose n a ≤ Nat.choose n (a + u) := ih (by omega) (by omega)
      have h2 : Nat.choose n (a + u) ≤ Nat.choose n (a + u + 1) :=
        Nat.choose_le_succ_of_lt_half_left (by omega)
      exact h1.trans (by simpa [Nat.add_assoc] using h2)
  have hKn : K ≤ n := by omega
  by_cases hr_half : r ≤ n / 2
  · exact hmono K r hKr hr_half
  · have hsym := Nat.choose_symm (show r ≤ n by omega)
    rw [← hsym]
    exact hmono K (n - r) (by omega) (by omega)

/-- For `1 ≤ k ≤ 3`, `Nat.choose (4 * q) q ≤ Nat.choose (4 * q) (q * k)`. -/
theorem choose_quarter_le_choose_mul {q k : ℕ} (hk1 : 1 ≤ k) (hk3 : k ≤ 3) :
    Nat.choose (4 * q) q ≤ Nat.choose (4 * q) (q * k) :=
  choose_le_choose_of_le_sub (Nat.le_mul_of_pos_right q hk1) (by
    rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl <;> omega)

/-- When `1 ≤ K` and `4 * K ≤ q`, `((q : ℝ) / (2 * (K : ℝ))) ^ K ≤ (Nat.choose q K : ℝ)`. -/
theorem choose_ge_div_pow {q K : ℕ} (hK1 : 1 ≤ K) (hKq : 4 * K ≤ q) :
    ((q : ℝ) / (2 * (K : ℝ))) ^ K ≤ (Nat.choose q K : ℝ) := by
  have hdesc : q ^ K ≤ 2 ^ K * q.descFactorial K := by
    have hprod : ∏ _i ∈ Finset.range K, q ≤ ∏ i ∈ Finset.range K, (2 * (q - i)) := by
      refine Finset.prod_le_prod fun i hi ↦ ?_
      have hiK : i < K := Finset.mem_range.mp hi
      omega
    rw [Finset.prod_const, Finset.card_range, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_range, ← Nat.descFactorial_eq_prod_range] at hprod
    exact hprod
  have hfac_le : Nat.factorial K ≤ K ^ K := Nat.factorial_le_pow K
  have hnat : q ^ K ≤ (2 * K) ^ K * Nat.choose q K := by
    calc
      q ^ K ≤ 2 ^ K * q.descFactorial K := hdesc
      _ = 2 ^ K * (Nat.factorial K * Nat.choose q K) := by
          rw [Nat.descFactorial_eq_factorial_mul_choose]
      _ = (2 ^ K * Nat.factorial K) * Nat.choose q K := by ring
      _ ≤ (2 ^ K * K ^ K) * Nat.choose q K :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hfac_le)
      _ = (2 * K) ^ K * Nat.choose q K := by rw [← mul_pow]
  have hreal : (q : ℝ) ^ K ≤ (2 * (K : ℝ)) ^ K * (Nat.choose q K : ℝ) := by
    exact_mod_cast hnat
  have h2K_pos : (0 : ℝ) < (2 * (K : ℝ)) ^ K := by
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
    positivity
  rw [div_pow, div_le_iff₀ h2K_pos]
  linarith

/-- `(4 : ℕ) ^ q ≤ Nat.choose (4 * q) q` for all `q : ℕ`. -/
theorem four_pow_le_choose_four_mul (q : ℕ) :
    4 ^ q ≤ Nat.choose (4 * q) q := by
  have hprod : ∏ i ∈ Finset.range q, (4 * (q - i)) ≤ ∏ i ∈ Finset.range q, (4 * q - i) := by
    refine Finset.prod_le_prod fun i hi ↦ ?_
    have hiq : i < q := Finset.mem_range.mp hi
    omega
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
    ← Nat.descFactorial_eq_prod_range, ← Nat.descFactorial_eq_prod_range,
    Nat.descFactorial_eq_factorial_mul_choose (4 * q) q, Nat.descFactorial_self,
    mul_comm (4 ^ q)] at hprod
  exact Nat.le_of_mul_le_mul_left hprod (Nat.factorial_pos q)

/-! ### 3. Discrete Product-Measure and Uniform Residue Utilities -/

/-- When `1 ≤ c` and `c ∣ M`, reducing `u : Fin M` modulo `c` pushes the uniform count forward
exactly to `Fin c`, scaling by `M / c`. -/
theorem card_mod_filter_eq {α : Type*} {M c : ℕ} (hc : 1 ≤ c) (hdvd : c ∣ M)
    (g : Fin c → α) (P : α → Prop) [DecidablePred P] :
    #(Finset.univ.filter (fun u : Fin M ↦ P (g ⟨u.1 % c, Nat.mod_lt u.1 hc⟩))) =
      (M / c) * #(Finset.univ.filter (fun i : Fin c ↦ P (g i))) := by
  obtain ⟨k, hk⟩ := hdvd
  have hMc : M / c = k := by
    rw [hk, mul_comm, Nat.mul_div_left _ hc]
  rw [hMc, ← Fintype.card_fin k, ← Finset.card_univ, ← Finset.card_product]
  refine Finset.card_bij
    (fun u _ ↦ ((⟨u.1 / c, Nat.div_lt_of_lt_mul (hk ▸ u.2)⟩ : Fin k),
      ⟨u.1 % c, Nat.mod_lt u.1 hc⟩))
    (fun u hu ↦ Finset.mem_product.mpr ⟨Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩⟩)
    (fun u₁ _ u₂ _ hEq ↦ by
      have hdiv : u₁.1 / c = u₂.1 / c := Fin.ext_iff.mp (congrArg Prod.fst hEq)
      have hmod : u₁.1 % c = u₂.1 % c := Fin.ext_iff.mp (congrArg Prod.snd hEq)
      exact Fin.ext (by
        rw [← Nat.div_add_mod u₁.1 c, ← Nat.div_add_mod u₂.1 c, hdiv, hmod]))
    (fun p hp ↦ ?_)
  have hp_flt := (Finset.mem_product.mp hp).2
  have hp_pred : P (g p.2) := (Finset.mem_filter.mp hp_flt).2
  have hlt : p.1.1 * c + p.2.1 < M := by
    rw [hk]
    have h1 : p.1.1 + 1 ≤ k := p.1.2
    have h2 : p.2.1 < c := p.2.2
    nlinarith
  let u : Fin M := ⟨p.1.1 * c + p.2.1, hlt⟩
  have hdiv_u : u.1 / c = p.1.1 := by
    dsimp only [u]
    rw [mul_comm, Nat.mul_add_div hc, Nat.div_eq_of_lt p.2.2, add_zero]
  have hmod_u : u.1 % c = p.2.1 := by
    dsimp only [u]
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.2]
  refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
  · have hidx : (⟨u.1 % c, Nat.mod_lt u.1 hc⟩ : Fin c) = p.2 := Fin.ext hmod_u
    rwa [hidx]
  · exact Prod.ext (Fin.ext hdiv_u) (Fin.ext hmod_u)

/-- Real measure of a decidable event under a finite product of `uniformOn` measures equals the
filtered cardinality over `Fintype.piFinset S` divided by `∏ v, #(S v)`. -/
theorem measureReal_pi_uniformOn_eq_card_div {V : Type*} [Fintype V] [DecidableEq V]
    {β : V → Type*} [∀ v, Finite (β v)]
    [∀ v, MeasurableSpace (β v)] [∀ v, MeasurableSingletonClass (β v)]
    (S : ∀ v, Finset (β v)) (hS : ∀ v, (S v).Nonempty)
    (P : (∀ v, β v) → Prop) [DecidablePred P] :
    (MeasureTheory.Measure.pi
        (fun v ↦ ProbabilityTheory.uniformOn (S v : Set (β v)))).real {ω | P ω} =
      (((Fintype.piFinset S).filter P).card : ℝ) / (∏ v : V, (#(S v) : ℝ)) := by
  classical
  let _instFin : ∀ v, Fintype (β v) := fun v ↦ Fintype.ofFinite (β v)
  let _instDec : ∀ v, DecidableEq (β v) := fun v ↦ Classical.decEq (β v)
  let μ : ∀ v, MeasureTheory.Measure (β v) := fun v ↦ ProbabilityTheory.uniformOn (S v : Set (β v))
  have : ∀ v, MeasureTheory.IsProbabilityMeasure (μ v) := fun v ↦
    ProbabilityTheory.isProbabilityMeasure_uniformOn (S v).finite_toSet (hS v)
  let piμ : MeasureTheory.Measure (∀ v, β v) := MeasureTheory.Measure.pi μ
  have hset : ({ω : ∀ v, β v | P ω} : Set (∀ v, β v)) =
      ↑(Finset.univ.filter (fun ω : ∀ v, β v ↦ P ω)) := by
    ext ω
    simp
  have hsum_enn : piμ {ω | P ω} =
      ∑ ω ∈ Finset.univ.filter (fun ω : ∀ v, β v ↦ P ω), piμ {ω} := by
    rw [hset, ← MeasureTheory.sum_measure_singleton]
  have hreal_sum : piμ.real {ω | P ω} =
      ∑ ω ∈ Finset.univ.filter (fun ω : ∀ v, β v ↦ P ω), (piμ {ω}).toReal := by
    rw [MeasureTheory.measureReal_def, hsum_enn,
      ENNReal.toReal_sum (fun ω _ ↦ MeasureTheory.measure_ne_top piμ {ω})]
  have hsing_toReal : ∀ ω : ∀ v, β v,
      (piμ {ω}).toReal = if ω ∈ Fintype.piFinset S then (∏ v : V, (#(S v) : ℝ))⁻¹ else 0 := by
    intro ω
    rw [MeasureTheory.Measure.pi_singleton, ENNReal.toReal_prod]
    have hfactor : ∀ v : V, ((μ v) {ω v}).toReal =
        if ω v ∈ S v then (#(S v) : ℝ)⁻¹ else 0 := by
      intro v
      dsimp only [μ]
      rw [TauCeti.Probability.uniformOn_toReal]
      have hden : Nat.card {x : β v // x ∈ (S v : Set (β v))} = #(S v) := by
        rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
      rw [hden]
      by_cases hv : ω v ∈ S v
      · simp only [hv, ↓reduceIte]
        have hinter : (S v : Set (β v)) ∩ {ω v} = ({ω v} : Set (β v)) := by
          ext x
          simp only [Set.mem_inter_iff, Finset.mem_coe, Set.mem_singleton_iff]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hv, h⟩⟩
        rw [hinter, Nat.card_eq_fintype_card, Fintype.card_unique, Nat.cast_one, one_div]
      · simp only [hv, ↓reduceIte]
        have hinter : (S v : Set (β v)) ∩ {ω v} = (∅ : Set (β v)) := by
          ext x
          simp only [Set.mem_inter_iff, Finset.mem_coe, Set.mem_singleton_iff,
            Set.mem_empty_iff_false, iff_false, not_and]
          intro hx hxeq
          exact hv (hxeq ▸ hx)
        rw [hinter, Nat.card_eq_fintype_card, Fintype.card_of_isEmpty, Nat.cast_zero, zero_div]
    simp_rw [hfactor]
    by_cases hmem : ω ∈ Fintype.piFinset S
    · simp only [hmem, ↓reduceIte]
      have hall : ∀ v : V, ω v ∈ S v := fun v ↦ (Fintype.mem_piFinset.mp hmem) v
      rw [Finset.prod_congr rfl fun v _ ↦ ite_eq_left (hall v), Finset.prod_inv_distrib]
    · simp only [hmem, ↓reduceIte]
      have hex : ∃ v : V, ω v ∉ S v := by
        by_contra hnot
        push Not at hnot
        exact hmem (Fintype.mem_piFinset.mpr hnot)
      obtain ⟨v₀, hv₀⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ v₀) (ite_eq_right hv₀)
  rw [hreal_sum]
  simp_rw [hsing_toReal]
  have hfilter_sum :
      (∑ ω ∈ Finset.univ.filter (fun ω : ∀ v, β v ↦ P ω),
        if ω ∈ Fintype.piFinset S then (∏ v : V, (#(S v) : ℝ))⁻¹ else 0) =
      ∑ _ω ∈ (Fintype.piFinset S).filter P, (∏ v : V, (#(S v) : ℝ))⁻¹ := by
    rw [← Finset.sum_filter (p := fun ω ↦ ω ∈ Fintype.piFinset S)]
    refine Finset.sum_congr (Finset.ext fun ω ↦ ?_) fun _ _ ↦ rfl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_comm]
  rw [hfilter_sum, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- Conditional-to-unconditional probability bound on a finite space: if `A ⊆ B` with
`#(B) ≤ c * #(A)` and `A.Nonempty`, then `(uniformOn A E).toReal ≤ c * (uniformOn B E).toReal`. -/
theorem uniformOn_subset_toReal_le {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {A B : Finset Ω} (hAB : A ⊆ B) (hA : A.Nonempty) (c : ℝ)
    (hc : (#B : ℝ) ≤ c * (#A : ℝ)) (E : Set Ω) :
    (ProbabilityTheory.uniformOn (A : Set Ω) E).toReal ≤
      c * (ProbabilityTheory.uniformOn (B : Set Ω) E).toReal := by
  classical
  let _instFin : Fintype Ω := Fintype.ofFinite Ω
  rw [TauCeti.Probability.uniformOn_toReal, TauCeti.Probability.uniformOn_toReal]
  let FA := A.filter fun ω ↦ ω ∈ E
  let FB := B.filter fun ω ↦ ω ∈ E
  have hFA_sub : FA ⊆ FB := fun ω hω ↦ by
    rcases Finset.mem_filter.mp hω with ⟨hωA, hωE⟩
    exact Finset.mem_filter.mpr ⟨hAB hωA, hωE⟩
  have hnumA : Nat.card {x : Ω // x ∈ (A : Set Ω) ∩ E} = #FA := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine congrArg Finset.card (Finset.ext fun x ↦ ?_)
    simp [FA]
  have hnumB : Nat.card {x : Ω // x ∈ (B : Set Ω) ∩ E} = #FB := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine congrArg Finset.card (Finset.ext fun x ↦ ?_)
    simp [FB]
  have hdenA : Nat.card {x : Ω // x ∈ (A : Set Ω)} = #A := by
    rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
  have hdenB : Nat.card {x : Ω // x ∈ (B : Set Ω)} = #B := by
    rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
  rw [hnumA, hnumB, hdenA, hdenB]
  have hA_pos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hB_pos : (0 : ℝ) < (#B : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨hA.choose, hAB hA.choose_spec⟩)
  have hnum_le : (#FA : ℝ) ≤ (#FB : ℝ) := by exact_mod_cast Finset.card_le_card hFA_sub
  rw [div_le_iff₀ hA_pos]
  calc
    (#FA : ℝ) ≤ (#FB : ℝ) := hnum_le
    _ = ((#FB : ℝ) / (#B : ℝ)) * (#B : ℝ) := by field_simp
    _ ≤ ((#FB : ℝ) / (#B : ℝ)) * (c * (#A : ℝ)) :=
        mul_le_mul_of_nonneg_left hc (div_nonneg (Nat.cast_nonneg _) hB_pos.le)
    _ = c * ((#FB : ℝ) / (#B : ℝ)) * (#A : ℝ) := by ring

end Papers.arxiv_2602_19989

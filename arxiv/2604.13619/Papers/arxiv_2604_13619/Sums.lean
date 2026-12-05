module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darij Grinberg, "Compositions of
   $n$-homomorphisms", arXiv:2604.13619 (v1), https://arxiv.org/abs/2604.13619. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2604.13619/README.md.
-/

public import Papers.arxiv_2604_13619.RecursionSymmetry

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Logic.Equiv.Sum
import Mathlib.Algebra.Group.End

/-!
# Sums of $n$-Homomorphisms (`arXiv:2604.13619v1`)

Formalizes the additive expansion formula for $n$-Frobenius maps (`\label{lem.0}`) and the
additivity theorem for Frobenius $n$-homomorphisms (`\label{thm.1}`), together with its finite-sum
and sum-of-ring-homomorphisms corollaries, from Darij Grinberg, *Compositions of
$n$-homomorphisms* (`arXiv:2604.13619v1`, dated 14 April 2026;
`nfrobe.tex`), verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2604.13619».frobeniusMapOn_add`,
  `Papers.«arxiv-2604.13619».frobeniusMap_add`,
  `Papers.«arxiv-2604.13619».frobeniusMap_add_bipartition`,
  `Papers.«arxiv-2604.13619».frobeniusMapFinset_add`: Lemma `\label{lem.0}` (the bipartition
  formula for the $p$-Frobenius map of a sum $f + g$ of two central maps).
- `Papers.«arxiv-2604.13619».IsFrobeniusHom.add`: Theorem `\label{thm.1}` (the sum of an
  $n$-homomorphism and an $m$-homomorphism is an $(n + m)$-homomorphism).
- `Papers.«arxiv-2604.13619».IsFrobeniusHom.sum`,
  `Papers.«arxiv-2604.13619».isFrobeniusHom_sum_nonUnitalRingHom`: finite-sum consequences and
  the Remark 1 observation that a sum of $n$ non-unital ring homomorphisms is an $n$-homomorphism.

## Source correspondence

All references are to `nfrobe.tex`:
- `\label{lem.0}` (lines 833–1118): `frobeniusMapOn_add`, `frobeniusMap_add`,
  `frobeniusMap_add_bipartition`, `frobeniusMapFinset_add`.
- `\label{thm.1}` (lines 348–353, proof lines 1120–1177): `IsFrobeniusHom.add`,
  `IsFrobeniusHom.sum`.
- Remark 1 (lines 383–388): `isFrobeniusHom_sum_nonUnitalRingHom`.
-/

public section

namespace Papers.arxiv_2604_13619

section SumExpansion

variable {A B : Type*} [Ring A] [CommRing B]

private def cyclesIn {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α)
    (U : Finset α) : Finset (Cycle α) :=
  σ.allCycles.filter fun c ↦ ∀ x ∈ c, x ∈ U

private lemma mem_of_sameCycle_of_invariant {α : Type*} [Finite α] {σ : Equiv.Perm α}
    {U : Finset α} (hU : ∀ x ∈ U, σ x ∈ U) {x y : α} (hxy : σ.SameCycle x y) (hx : x ∈ U) :
    y ∈ U := by
  obtain ⟨k, rfl⟩ := hxy.exists_nat_pow_eq
  clear hxy
  induction k with
  | zero => exact hx
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact hU _ ih

private lemma mem_invariant_iff_apply_mem {α : Type*} {σ : Equiv.Perm α}
    {U : Finset α} (hU : ∀ x ∈ U, σ x ∈ U) (x : α) :
    σ x ∈ U ↔ x ∈ U := by
  classical
  have himg : U.image σ = U := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro y hy
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
      exact hU z hz
    · rw [Finset.card_image_of_injective U σ.injective]
  refine ⟨fun hx ↦ ?_, hU x⟩
  rw [← himg] at hx
  obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hx
  rwa [← σ.injective hyx]

private lemma mem_invariant_symm {α : Type*} {σ : Equiv.Perm α}
    {U : Finset α} (hU : ∀ x ∈ U, σ x ∈ U) {x : α} (hx : x ∈ U) :
    σ⁻¹ x ∈ U := by
  rw [← mem_invariant_iff_apply_mem hU]
  simpa using hx

private lemma mem_compl_invariant {α : Type*} [Fintype α] [DecidableEq α] {σ : Equiv.Perm α}
    {U : Finset α} (hU : ∀ x ∈ U, σ x ∈ U) {x : α} (hx : x ∈ Uᶜ) :
    σ x ∈ Uᶜ := by
  rw [Finset.mem_compl] at hx ⊢
  exact fun h ↦ hx ((mem_invariant_iff_apply_mem hU x).mp h)

private lemma mem_compl_invariant_symm {α : Type*} [Fintype α] [DecidableEq α]
    {σ : Equiv.Perm α} {U : Finset α} (hU : ∀ x ∈ U, σ x ∈ U) {x : α} (hx : x ∈ Uᶜ) :
    σ⁻¹ x ∈ Uᶜ := by
  rw [Finset.mem_compl] at hx ⊢
  exact fun h ↦ hx (by simpa using hU _ h)

private lemma permCycleProd_add_eq_sum_invariant (f g : A →+ B) (hf : IsCentral f)
    (hg : IsCentral g) {α : Type*} [Fintype α] [DecidableEq α] (a : α → A)
    (σ : Equiv.Perm α) :
    permCycleProd (f + g) (hf.add hg) a σ =
      ∑ U ∈ Finset.univ.filter (fun U : Finset α ↦ ∀ x ∈ U, σ x ∈ U),
        (∏ c ∈ cyclesIn σ U, evalCycle f hf a c) *
          (∏ c ∈ σ.allCycles \ cyclesIn σ U, evalCycle g hg a c) := by
  rw [permCycleProd_def,
    Finset.prod_congr rfl (fun c _ ↦ evalCycle_add hf hg a c),
    Finset.prod_add]
  refine Finset.sum_nbij'
    (fun t ↦ Finset.univ.filter (fun x : α ↦ σ.fullCycleOf x ∈ t))
    (fun U ↦ cyclesIn σ U) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro x hx
    simpa [Equiv.Perm.fullCycleOf_apply] using hx
  · intro U _
    exact Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  · intro t ht
    have htsub : t ⊆ σ.allCycles := Finset.mem_powerset.mp ht
    ext c
    simp only [cyclesIn, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hc, hmem⟩ ↦ ?_, fun hc ↦ ⟨htsub hc, fun y hy ↦ ?_⟩⟩
    · obtain ⟨x, rfl⟩ := Equiv.Perm.mem_allCycles_iff.mp hc
      exact hmem x (Equiv.Perm.mem_fullCycleOf_iff.mpr Equiv.Perm.SameCycle.rfl)
    · obtain ⟨x, rfl⟩ := Equiv.Perm.mem_allCycles_iff.mp (htsub hc)
      have hsc : σ.SameCycle x y := Equiv.Perm.mem_fullCycleOf_iff.mp hy
      rwa [Equiv.Perm.fullCycleOf_eq_iff.mpr hsc.symm]
  · intro U hU
    have hinv : ∀ x ∈ U, σ x ∈ U := (Finset.mem_filter.mp hU).2
    ext x
    simp only [cyclesIn, Finset.mem_filter, Finset.mem_univ, true_and,
      σ.fullCycleOf_mem_allCycles x]
    refine ⟨fun h ↦ h x (Equiv.Perm.mem_fullCycleOf_iff.mpr Equiv.Perm.SameCycle.rfl),
      fun hx y hy ↦ ?_⟩
    exact mem_of_sameCycle_of_invariant hinv (Equiv.Perm.mem_fullCycleOf_iff.mp hy) hx
  · intro t ht
    have htsub : t ⊆ σ.allCycles := Finset.mem_powerset.mp ht
    have hback : cyclesIn σ (Finset.univ.filter (fun x : α ↦ σ.fullCycleOf x ∈ t)) = t := by
      ext c
      simp only [cyclesIn, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨hc, hmem⟩ ↦ ?_, fun hc ↦ ⟨htsub hc, fun y hy ↦ ?_⟩⟩
      · obtain ⟨x, rfl⟩ := Equiv.Perm.mem_allCycles_iff.mp hc
        exact hmem x (Equiv.Perm.mem_fullCycleOf_iff.mpr Equiv.Perm.SameCycle.rfl)
      · obtain ⟨x, rfl⟩ := Equiv.Perm.mem_allCycles_iff.mp (htsub hc)
        have hsc : σ.SameCycle x y := Equiv.Perm.mem_fullCycleOf_iff.mp hy
        rwa [Equiv.Perm.fullCycleOf_eq_iff.mpr hsc.symm]
    rw [hback]

private def sumComplFinsetEquiv {α : Type*} [Fintype α] [DecidableEq α] (U : Finset α) :
    ↥U ⊕ ↥Uᶜ ≃ α where
  toFun
    | Sum.inl x => x.1
    | Sum.inr y => y.1
  invFun x :=
    if hx : x ∈ U then Sum.inl ⟨x, hx⟩ else Sum.inr ⟨x, Finset.mem_compl.mpr hx⟩
  left_inv
    | Sum.inl x => by simp [x.2]
    | Sum.inr y => by
      have hy : y.1 ∉ U := Finset.mem_compl.mp y.2
      simp [hy]
  right_inv x := by
    by_cases hx : x ∈ U <;> simp [hx]

private lemma sumComplFinsetEquiv_inl {α : Type*} [Fintype α] [DecidableEq α]
    (U : Finset α) (x : ↥U) :
    sumComplFinsetEquiv U (Sum.inl x) = x.1 :=
  rfl

private lemma sumComplFinsetEquiv_inr {α : Type*} [Fintype α] [DecidableEq α]
    (U : Finset α) (y : ↥Uᶜ) :
    sumComplFinsetEquiv U (Sum.inr y) = y.1 :=
  rfl

private def permSplitEquiv {α : Type*} [Fintype α] [DecidableEq α] (U : Finset α) :
    Equiv.Perm ↥U × Equiv.Perm ↥Uᶜ ≃ { σ : Equiv.Perm α // ∀ x ∈ U, σ x ∈ U } where
  toFun p :=
    ⟨(sumComplFinsetEquiv U).permCongr (Equiv.sumCongr p.1 p.2), fun x hx ↦ by
      simp [Equiv.permCongr_apply, sumComplFinsetEquiv, hx]⟩
  invFun σ :=
    ( { toFun := fun x ↦ ⟨σ.1 x.1, σ.2 x.1 x.2⟩
        invFun := fun x ↦ ⟨σ.1⁻¹ x.1, mem_invariant_symm σ.2 x.2⟩
        left_inv := fun x ↦ Subtype.ext (σ.1.symm_apply_apply x.1)
        right_inv := fun x ↦ Subtype.ext (σ.1.apply_symm_apply x.1) },
      { toFun := fun y ↦ ⟨σ.1 y.1, mem_compl_invariant σ.2 y.2⟩
        invFun := fun y ↦ ⟨σ.1⁻¹ y.1, mem_compl_invariant_symm σ.2 y.2⟩
        left_inv := fun y ↦ Subtype.ext (σ.1.symm_apply_apply y.1)
        right_inv := fun y ↦ Subtype.ext (σ.1.apply_symm_apply y.1) } )
  left_inv p := by
    ext x
    · simp [Equiv.permCongr_apply, sumComplFinsetEquiv]
    · have hx : x.1 ∉ U := Finset.mem_compl.mp x.2
      simp [Equiv.permCongr_apply, sumComplFinsetEquiv, hx]
  right_inv σ := by
    ext x
    by_cases hx : x ∈ U <;> simp [Equiv.permCongr_apply, sumComplFinsetEquiv, hx]

private lemma cyclesIn_permSplitEquiv {α : Type*} [Fintype α] [DecidableEq α]
    (U : Finset α) (τ₁ : Equiv.Perm ↥U) (τ₂ : Equiv.Perm ↥Uᶜ) :
    let σ := (permSplitEquiv U (τ₁, τ₂)).1
    cyclesIn σ U = τ₁.allCycles.image (Cycle.map (fun x : ↥U ↦ x.1)) ∧
      σ.allCycles \ cyclesIn σ U = τ₂.allCycles.image (Cycle.map (fun y : ↥Uᶜ ↦ y.1)) := by
  intro σ
  set e := sumComplFinsetEquiv U
  set S₁ := τ₁.allCycles.image (Cycle.map (fun x : ↥U ↦ x.1))
  set S₂ := τ₂.allCycles.image (Cycle.map (fun y : ↥Uᶜ ↦ y.1))
  have hall : σ.allCycles = S₁ ∪ S₂ := by
    change ((e.permCongr (Equiv.sumCongr τ₁ τ₂)).allCycles) = S₁ ∪ S₂
    rw [Equiv.Perm.allCycles_permCongr, Equiv.Perm.allCycles_sumCongr, Finset.image_union,
      Finset.image_image, Finset.image_image]
    congr 1
    · exact Finset.image_congr fun c _ ↦ by
        simp [Function.comp_def, Cycle.map_comp, e, sumComplFinsetEquiv_inl]
    · exact Finset.image_congr fun c _ ↦ by
        simp [Function.comp_def, Cycle.map_comp, e, sumComplFinsetEquiv_inr]
  have hS₁ : ∀ c ∈ S₁, ∀ x ∈ c, x ∈ U := by
    intro c hc x hx
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨y, _, rfl⟩ := Cycle.mem_map.mp hx
    exact y.2
  have hS₂ : ∀ c ∈ S₂, ¬ ∀ x ∈ c, x ∈ U := by
    intro c hc hmem
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨y, rfl⟩ := Equiv.Perm.mem_allCycles_iff.mp hd
    have hyc : y ∈ τ₂.fullCycleOf y :=
      Equiv.Perm.mem_fullCycleOf_iff.mpr Equiv.Perm.SameCycle.rfl
    have hyU : y.1 ∈ U := hmem y.1 (Cycle.mem_map.mpr ⟨y, hyc, rfl⟩)
    exact Finset.mem_compl.mp y.2 hyU
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun c hc₁ hc₂ ↦ hS₂ c hc₂ (hS₁ c hc₁)
  have hcin : cyclesIn σ U = S₁ := by
    ext c
    simp only [cyclesIn, Finset.mem_filter, hall, Finset.mem_union]
    refine ⟨?_, fun hc ↦ ⟨Or.inl hc, hS₁ c hc⟩⟩
    rintro ⟨hc₁ | hc₂, hmem⟩
    · exact hc₁
    · exact absurd hmem (hS₂ c hc₂)
  refine ⟨hcin, ?_⟩
  rw [hall, hcin, Finset.union_sdiff_cancel_left hdisj]

private lemma sum_invariant_eq_mul (f g : A →+ B) (hf : IsCentral f) (hg : IsCentral g)
    {α : Type*} [Fintype α] [DecidableEq α] (U : Finset α) (a : α → A) :
    ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm α ↦ ∀ x ∈ U, σ x ∈ U),
      ((Equiv.Perm.sign σ : ℤ) : B) *
        ((∏ c ∈ cyclesIn σ U, evalCycle f hf a c) *
          (∏ c ∈ σ.allCycles \ cyclesIn σ U, evalCycle g hg a c)) =
      frobeniusMapFinset f hf U a * frobeniusMapFinset g hg Uᶜ a := by
  have hbij :
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm α ↦ ∀ x ∈ U, σ x ∈ U),
        ((Equiv.Perm.sign σ : ℤ) : B) *
          ((∏ c ∈ cyclesIn σ U, evalCycle f hf a c) *
            (∏ c ∈ σ.allCycles \ cyclesIn σ U, evalCycle g hg a c)) =
        ∑ p : Equiv.Perm ↥U × Equiv.Perm ↥Uᶜ,
          ((Equiv.Perm.sign (permSplitEquiv U p).1 : ℤ) : B) *
            ((∏ c ∈ cyclesIn (permSplitEquiv U p).1 U, evalCycle f hf a c) *
              (∏ c ∈ (permSplitEquiv U p).1.allCycles \ cyclesIn (permSplitEquiv U p).1 U,
                evalCycle g hg a c)) := by
    refine (Finset.sum_bij (fun p _ ↦ (permSplitEquiv U p).1)
      (fun p _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (permSplitEquiv U p).2⟩)
      (fun p₁ _ p₂ _ h ↦ (permSplitEquiv U).injective (Subtype.ext h))
      (fun σ hσ ↦ ⟨(permSplitEquiv U).symm ⟨σ, (Finset.mem_filter.mp hσ).2⟩, Finset.mem_univ _,
        congrArg Subtype.val ((permSplitEquiv U).apply_symm_apply _)⟩)
      (fun _ _ ↦ rfl)).symm
  rw [hbij, Fintype.sum_prod_type, frobeniusMapFinset_apply, frobeniusMapFinset_apply,
    frobeniusMapOn_def, frobeniusMapOn_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun τ₁ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ₂ _ ↦ ?_
  obtain ⟨hcin, hsdiff⟩ := cyclesIn_permSplitEquiv U τ₁ τ₂
  have hsign : Equiv.Perm.sign (permSplitEquiv U (τ₁, τ₂)).1 =
      Equiv.Perm.sign τ₁ * Equiv.Perm.sign τ₂ := by
    change Equiv.Perm.sign ((sumComplFinsetEquiv U).permCongr (Equiv.sumCongr τ₁ τ₂)) = _
    rw [Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr]
  have hprod₁ : ∏ c ∈ cyclesIn (permSplitEquiv U (τ₁, τ₂)).1 U, evalCycle f hf a c =
      permCycleProd f hf (fun x : ↥U ↦ a x.1) τ₁ := by
    rw [hcin, Finset.prod_image (fun _ _ _ _ h ↦ Cycle.map_injective Subtype.val_injective h),
      permCycleProd_def]
    exact Finset.prod_congr rfl fun c _ ↦ evalCycle_map f hf (fun x : ↥U ↦ x.1) a c
  have hprod₂ :
      ∏ c ∈ (permSplitEquiv U (τ₁, τ₂)).1.allCycles \
          cyclesIn (permSplitEquiv U (τ₁, τ₂)).1 U,
        evalCycle g hg a c =
      permCycleProd g hg (fun y : ↥Uᶜ ↦ a y.1) τ₂ := by
    rw [hsdiff, Finset.prod_image (fun _ _ _ _ h ↦ Cycle.map_injective Subtype.val_injective h),
      permCycleProd_def]
    exact Finset.prod_congr rfl fun c _ ↦ evalCycle_map g hg (fun y : ↥Uᶜ ↦ y.1) a c
  rw [hsign, Units.val_mul, Int.cast_mul, hprod₁, hprod₂]
  ring

/-- Additive expansion formula for `frobeniusMapOn`: for two central maps `f, g : A →+ B` and a
family `a : α → A` on a finite type `α`, the Frobenius map of `f + g` equals the sum over all
subsets `U : Finset α` of `f_U(a) * g_{Uᶜ}(a)`. -/
theorem frobeniusMapOn_add (f g : A →+ B) (hf : IsCentral f) (hg : IsCentral g)
    {α : Type*} [Fintype α] [DecidableEq α] (a : α → A) :
    frobeniusMapOn (f + g) (hf.add hg) a =
      ∑ U : Finset α, frobeniusMapFinset f hf U a * frobeniusMapFinset g hg Uᶜ a := by
  rw [frobeniusMapOn_def]
  have hstep :
      ∑ σ : Equiv.Perm α, ((Equiv.Perm.sign σ : ℤ) : B) * permCycleProd (f + g) (hf.add hg) a σ =
        ∑ σ : Equiv.Perm α,
          ∑ U ∈ Finset.univ.filter (fun U : Finset α ↦ ∀ x ∈ U, σ x ∈ U),
            ((Equiv.Perm.sign σ : ℤ) : B) *
              ((∏ c ∈ cyclesIn σ U, evalCycle f hf a c) *
                (∏ c ∈ σ.allCycles \ cyclesIn σ U, evalCycle g hg a c)) := by
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [permCycleProd_add_eq_sum_invariant f g hf hg a σ, Finset.mul_sum]
  rw [hstep]
  have hswap :
      ∑ σ : Equiv.Perm α,
        ∑ U ∈ Finset.univ.filter (fun U : Finset α ↦ ∀ x ∈ U, σ x ∈ U),
          ((Equiv.Perm.sign σ : ℤ) : B) *
            ((∏ c ∈ cyclesIn σ U, evalCycle f hf a c) *
              (∏ c ∈ σ.allCycles \ cyclesIn σ U, evalCycle g hg a c)) =
        ∑ U : Finset α,
          ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm α ↦ ∀ x ∈ U, σ x ∈ U),
            ((Equiv.Perm.sign σ : ℤ) : B) *
              ((∏ c ∈ cyclesIn σ U, evalCycle f hf a c) *
                (∏ c ∈ σ.allCycles \ cyclesIn σ U, evalCycle g hg a c)) := by
    simp only [Finset.sum_filter]
    exact Finset.sum_comm
  rw [hswap]
  exact Finset.sum_congr rfl fun U _ ↦ sum_invariant_eq_mul f g hf hg U a

/-- Additive expansion formula for the $n$-Frobenius map of a sum `f + g` of two central maps:
$(f + g)_n(a) = \sum_{U \subseteq [n]} f_U(a) \cdot g_{U^c}(a)$. -/
theorem frobeniusMap_add (f g : A →+ B) (hf : IsCentral f) (hg : IsCentral g)
    (n : ℕ) (a : Fin n → A) :
    frobeniusMap (f + g) (hf.add hg) n a =
      ∑ U : Finset (Fin n), frobeniusMapFinset f hf U a * frobeniusMapFinset g hg Uᶜ a := by
  rw [frobeniusMap_eq_frobeniusMapOn]
  exact frobeniusMapOn_add f g hf hg a

/-- Disjoint-bipartition additive expansion formula: for two central maps `f, g : A →+ B` and a
tuple `a : Fin n → A`, $(f + g)_n(a) = \sum_{U \sqcup V = [n]} f_U(a) \cdot g_V(a)$. -/
theorem frobeniusMap_add_bipartition (f g : A →+ B) (hf : IsCentral f) (hg : IsCentral g)
    (n : ℕ) (a : Fin n → A) :
    frobeniusMap (f + g) (hf.add hg) n a =
      ∑ p : { p : Finset (Fin n) × Finset (Fin n) //
          Disjoint p.1 p.2 ∧ p.1 ∪ p.2 = Finset.univ },
        frobeniusMapFinset f hf p.1.1 a * frobeniusMapFinset g hg p.1.2 a := by
  rw [frobeniusMap_add f g hf hg n a]
  let e : Finset (Fin n) ≃
      { p : Finset (Fin n) × Finset (Fin n) // Disjoint p.1 p.2 ∧ p.1 ∪ p.2 = Finset.univ } :=
    { toFun := fun U ↦ ⟨(U, Uᶜ), disjoint_compl_right, Finset.union_compl U⟩
      invFun := fun p ↦ p.1.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨U, V⟩, hdisj, hunion⟩ ↦ by
        apply Subtype.ext
        dsimp only
        refine Prod.ext rfl ?_
        ext x
        rw [Finset.mem_compl]
        refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
        · have hxUV : x ∈ U ∪ V := by rw [hunion]; exact Finset.mem_univ x
          exact (Finset.mem_union.mp hxUV).resolve_left hx
        · exact Finset.disjoint_right.mp hdisj hx }
  exact Fintype.sum_equiv e _ _ fun _ ↦ rfl

private lemma frobeniusMapFinset_subtype_image (f : A →+ B) (hf : IsCentral f) {α : Type*}
    [DecidableEq α] (P : Finset α) (V : Finset ↥P) (a : α → A) :
    frobeniusMapFinset f hf V (fun x : ↥P ↦ a x.1) =
      frobeniusMapFinset f hf (V.image Subtype.val) a := by
  let e : ↥V ≃ ↥(V.image Subtype.val) :=
    { toFun := fun x ↦ ⟨x.1.1, Finset.mem_image_of_mem Subtype.val x.2⟩
      invFun := fun y ↦
        ⟨⟨y.1, by
            obtain ⟨z, _, hz⟩ := Finset.mem_image.mp y.2
            exact hz ▸ z.2⟩,
          by
            obtain ⟨z, hz, hzy⟩ := Finset.mem_image.mp y.2
            have : z = ⟨y.1, hzy ▸ z.2⟩ := Subtype.ext hzy
            exact this ▸ hz⟩
      left_inv := fun x ↦ by ext; rfl
      right_inv := fun y ↦ by ext; rfl }
  rw [frobeniusMapFinset_apply, frobeniusMapFinset_apply]
  exact frobeniusMapOn_equiv f hf e (fun y : ↥(V.image Subtype.val) ↦ a y.1)

/-- Finite-subset additive expansion formula: for any finset `P : Finset α`,
$(f + g)_P(a) = \sum_{U \subseteq P} f_U(a) \cdot g_{P \setminus U}(a)$. -/
theorem frobeniusMapFinset_add (f g : A →+ B) (hf : IsCentral f) (hg : IsCentral g)
    {α : Type*} [DecidableEq α] (P : Finset α) (a : α → A) :
    frobeniusMapFinset (f + g) (hf.add hg) P a =
      ∑ U ∈ P.powerset, frobeniusMapFinset f hf U a * frobeniusMapFinset g hg (P \ U) a := by
  rw [frobeniusMapFinset_apply, frobeniusMapOn_add f g hf hg (fun x : ↥P ↦ a x.1)]
  refine Finset.sum_nbij'
    (fun V : Finset ↥P ↦ V.image Subtype.val)
    (fun U : Finset α ↦ Finset.univ.filter fun x : ↥P ↦ x.1 ∈ U) ?_ ?_ ?_ ?_ ?_
  · intro V _
    rw [Finset.mem_powerset]
    intro x hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
    exact y.2
  · intro _ _
    exact Finset.mem_univ _
  · intro V _
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ Subtype.ext hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
  · intro U hU
    have hUP : U ⊆ P := Finset.mem_powerset.mp hU
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨⟨x, hUP hx⟩, hx, rfl⟩⟩
  · intro V _
    have hcompl : Vᶜ.image Subtype.val = P \ V.image Subtype.val := by
      ext x
      simp only [Finset.mem_image, Finset.mem_compl, Finset.mem_sdiff]
      refine ⟨?_, ?_⟩
      · rintro ⟨y, hy, rfl⟩
        refine ⟨y.2, fun h ↦ hy ?_⟩
        obtain ⟨z, hz, hzy⟩ := h
        exact Subtype.ext hzy ▸ hz
      · rintro ⟨hxP, hxV⟩
        exact ⟨⟨x, hxP⟩, fun h ↦ hxV ⟨⟨x, hxP⟩, h, rfl⟩, rfl⟩
    rw [frobeniusMapFinset_subtype_image f hf P V a,
      frobeniusMapFinset_subtype_image g hg P Vᶜ a, hcompl]

end SumExpansion

section SumOfFrobeniusHoms

variable {A B : Type*} [Ring A] [CommRing B]

/-- The sum of a Frobenius $n$-homomorphism and a Frobenius $m$-homomorphism is a Frobenius
$(n + m)$-homomorphism. -/
theorem IsFrobeniusHom.add {f g : A →+ B} {n m : ℕ}
    (hf : IsFrobeniusHom f n) (hg : IsFrobeniusHom g m) :
    IsFrobeniusHom (f + g) (n + m) := by
  refine isFrobeniusHom_of_isCentral (hf.isCentral.add hg.isCentral) fun a ↦ ?_
  rw [frobeniusMap_add f g hf.isCentral hg.isCentral (n + m + 1) a]
  refine Finset.sum_eq_zero fun U _ ↦ ?_
  have hcard : U.card + Uᶜ.card = n + m + 1 := by
    rw [Finset.card_add_card_compl, Fintype.card_fin]
  by_cases hU : n + 1 ≤ U.card
  · rw [frobeniusMapFinset_eq_zero_of_le f hf.isCentral hf.frobeniusMap_succ_eq_zero hU a,
      zero_mul]
  · have hUc : m + 1 ≤ Uᶜ.card := by omega
    rw [frobeniusMapFinset_eq_zero_of_le g hg.isCentral hg.frobeniusMap_succ_eq_zero hUc a,
      mul_zero]

/-- A finite sum of Frobenius $d_i$-homomorphisms is a Frobenius $(\sum_i d_i)$-homomorphism. -/
theorem IsFrobeniusHom.sum {ι : Type*} (s : Finset ι) {φ : ι → A →+ B} {d : ι → ℕ}
    (h : ∀ i ∈ s, IsFrobeniusHom (φ i) (d i)) :
    IsFrobeniusHom (∑ i ∈ s, φ i) (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (isFrobeniusHom_zero_iff (0 : A →+ B)).mpr rfl
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- Every finite sum of `s.card` non-unital ring homomorphisms into a commutative ring is a
Frobenius `s.card`-homomorphism. -/
theorem isFrobeniusHom_sum_nonUnitalRingHom {ι : Type*} (s : Finset ι) (φ : ι → A →ₙ+* B) :
    IsFrobeniusHom (∑ i ∈ s, (φ i).toAddMonoidHom) s.card := by
  have h := IsFrobeniusHom.sum s (φ := fun i ↦ (φ i).toAddMonoidHom) (d := fun _ ↦ 1)
    fun i _ ↦ isFrobeniusHom_one_of_nonUnitalRingHom (φ i)
  simpa using h

end SumOfFrobeniusHoms

end Papers.arxiv_2604_13619

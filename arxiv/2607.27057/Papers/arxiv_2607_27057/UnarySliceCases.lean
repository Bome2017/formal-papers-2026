module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Filmus, "Triviality of promise
   polymorphisms", arXiv:2607.27057, https://arxiv.org/abs/2607.27057v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_27057.Defs

/-!
# Obstruction Necessity and Pure Slice Cases for Unary Reduction

This module establishes the foundational cardinality helpers, the necessity of avoiding the unit
witness and generalized upset obstructions for binary $\Phi$-box-triviality, and the two pure
row-restriction cases (all-dictator and all-box) in the reduction of promise $\Phi$-box-triviality
from binary to unary arity. All proofs rely only on standard Lean axioms.

## Main declarations

- `Papers.arxiv_2607_27057.three_le_enatCard_iff_exists_three_ne`: characterization of
  `3 ≤ ENat.card α` via three pairwise distinct elements.
- `Papers.arxiv_2607_27057.const_of_not_bijective_of_enatCard_eq_two`: every non-bijective
  self-map on a two-element type is constant.
- `Papers.arxiv_2607_27057.not_isBoxTrivialFor_two_of_unitWitness`: necessity of avoiding the
  unit witness obstruction for binary $\Phi$-box-triviality.
- `Papers.arxiv_2607_27057.not_isBoxTrivialFor_two_of_genUpset`: necessity of avoiding the
  generalized upset obstruction for binary $\Phi$-box-triviality.
- `Papers.arxiv_2607_27057.hasGenUpsetObstruction_of_all_dictator`: when all first-row and
  second-row restrictions of a binary polymorphism lie in `Φ`, a generalized upset obstruction
  holds.
- `Papers.arxiv_2607_27057.isBoxTrivial_or_unitWitness_of_all_box_restFirst`: when all first-row
  restrictions of a binary polymorphism are of box type, either the polymorphism is
  $\Phi$-box-trivial or a unit witness obstruction holds.
- `Papers.arxiv_2607_27057.isBoxTrivial_or_unitWitness_of_all_box_restSecond`: symmetric
  second-row box-restriction case.

## Source correspondence

Corresponds to `arXiv:2607.27057v1`:
- `\label{sec:reduction-to-unary}`: necessity of avoiding the unit witness obstruction
  (`Papers.arxiv_2607_27057.not_isBoxTrivialFor_two_of_unitWitness`) and generalized upset
  obstruction (`Papers.arxiv_2607_27057.not_isBoxTrivialFor_two_of_genUpset`).
- `\label{lem:all-dictator}` ->
  `Papers.arxiv_2607_27057.hasGenUpsetObstruction_of_all_dictator`.
- `\label{lem:all-box}` ->
  `Papers.arxiv_2607_27057.isBoxTrivial_or_unitWitness_of_all_box_restFirst` and
  `Papers.arxiv_2607_27057.isBoxTrivial_or_unitWitness_of_all_box_restSecond`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_27057

section UnarySliceCases

/-! ### 1. Cardinality, Slice, and Transposition Helpers -/

/-- A type `α` satisfies `3 ≤ ENat.card α` if and only if it contains three pairwise distinct
elements. -/
theorem three_le_enatCard_iff_exists_three_ne {α : Type*} :
    3 ≤ ENat.card α ↔ ∃ a b c : α, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  classical
  refine ⟨fun h3 ↦ ?_, fun ⟨a, b, c, hab, hac, hbc⟩ ↦ ?_⟩
  · have hnt : Nontrivial α := two_le_enatCard_iff_nontrivial.mp (le_trans (by decide) h3)
    obtain ⟨a, b, hab⟩ := @exists_pair_ne α hnt
    by_contra hnot
    have hexh : ∀ x : α, x ≠ a → x = b := fun x hxa ↦ by
      by_contra hxb
      exact hnot ⟨a, b, x, hab, Ne.symm hxa, Ne.symm hxb⟩
    have hinj : Function.Injective (fun x : α ↦ decide (x = a)) := by
      intro x y hxy
      by_cases hxa : x = a
      · have hya : y = a := of_decide_eq_true (by simpa [hxa] using hxy.symm)
        exact hxa.trans hya.symm
      · have hya : y ≠ a := of_decide_eq_false (by simpa [hxa] using hxy.symm)
        exact (hexh x hxa).trans (hexh y hya).symm
    have hle : ENat.card α ≤ ENat.card Bool := ENat.card_le_card_of_injective hinj
    rw [ENat.card_eq_coe_fintype_card (α := Bool), Fintype.card_bool] at hle
    exact absurd (le_trans h3 hle) (by decide)
  · let f : Fin 3 → α := fun k ↦ if k = 0 then a else if k = 1 then b else c
    have hinj : Function.Injective f := by
      intro i j hij
      rcases i with ⟨i, hi⟩
      rcases j with ⟨j, hj⟩
      ext
      simp only
      rcases i with _ | _ | i <;> rcases j with _ | _ | j
      · rfl
      · exact absurd hij hab
      · obtain rfl : j = 0 := by omega
        exact absurd hij hac
      · exact absurd hij hab.symm
      · rfl
      · obtain rfl : j = 0 := by omega
        exact absurd hij hbc
      · obtain rfl : i = 0 := by omega
        exact absurd hij hac.symm
      · obtain rfl : i = 0 := by omega
        exact absurd hij hbc.symm
      · omega
    have hle : ENat.card (Fin 3) ≤ ENat.card α := ENat.card_le_card_of_injective hinj
    rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin] at hle
    exact hle

private theorem not_bijective_of_eq_of_ne {α β : Type*} {g : α → β} {a b : α}
    (hab : a ≠ b) (hg : g a = g b) : ¬ Function.Bijective g :=
  fun hbij ↦ hab (hbij.injective hg)

private theorem three_le_enatCard_of_two_le_of_ne_two {α : Type*}
    (h2 : 2 ≤ ENat.card α) (hne : ENat.card α ≠ 2) : 3 ≤ ENat.card α := by
  cases hc : ENat.card α with
  | top => simp
  | coe n =>
    rw [hc] at h2 hne
    norm_cast at h2 hne ⊢
    omega

/-- Every non-bijective self-map on a two-element type (`ENat.card α = 2`) is constant. -/
theorem const_of_not_bijective_of_enatCard_eq_two {α : Type*} (h : ENat.card α = 2)
    {g : α → α} (hnot : ¬ Function.Bijective g) (a b : α) : g a = g b := by
  by_contra hne
  have hab : a ≠ b := fun hEq ↦ hne (congrArg g hEq)
  have hfin : Finite α := ENat.card_lt_top.mp (by rw [h]; exact ENat.natCast_lt_top 2)
  have hb : b = otherElem h a := (eq_otherElem_iff_ne h).mpr hab.symm
  have hinj : Function.Injective g := fun x y hxy ↦ by
    rcases eq_or_eq_otherElem h x a with hx | hx <;>
      rcases eq_or_eq_otherElem h y a with hy | hy
    · exact hx.trans hy.symm
    · rw [hx, hy, ← hb] at hxy
      exact absurd hxy hne
    · rw [hx, hy, ← hb] at hxy
      exact absurd hxy.symm hne
    · exact hx.trans hy.symm
  exact hnot ((@Finite.injective_iff_bijective α hfin g).mp hinj)

private def sliceFirst {ι : Type*} {S D : ι → Type*}
    (f : ∀ i, (Fin 2 → S i) → D i) (i : ι) (a : S i) (b : S i) : D i :=
  f i ![a, b]

private theorem restFirst_eq_sliceFirst {ι : Type*} {S D : ι → Type*}
    (f : ∀ i, (Fin 2 → S i) → D i) (σ : ∀ i, S i) (i : ι) :
    restFirst f σ i = sliceFirst f i (σ i) := by
  ext b
  exact restFirst_apply f σ i b

private theorem restSecond_eq_sliceFirst {ι : Type*} {S D : ι → Type*}
    (f : ∀ i, (Fin 2 → S i) → D i) (σ : ∀ i, S i) (i : ι) (a : S i) :
    restSecond f σ i a = sliceFirst f i a (σ i) :=
  restSecond_apply f σ i a

private noncomputable def swapTrans {α : Type*} (u v : α) (x : α) : α := by
  classical
  exact if x = u then v else if x = v then u else x

private theorem swapTrans_left {α : Type*} (u v : α) : swapTrans u v u = v := by
  classical
  simp [swapTrans]

private theorem swapTrans_right {α : Type*} (u v : α) : swapTrans u v v = u := by
  classical
  by_cases huv : v = u <;> simp [swapTrans, huv]

private theorem swapTrans_of_ne {α : Type*} {u v x : α} (hxu : x ≠ u) (hxv : x ≠ v) :
    swapTrans u v x = x := by
  classical
  simp [swapTrans, hxu, hxv]

private theorem swapTrans_swapTrans {α : Type*} (u v x : α) :
    swapTrans u v (swapTrans u v x) = x := by
  classical
  by_cases hxu : x = u
  · subst hxu
    rw [swapTrans_left, swapTrans_right]
  · by_cases hxv : x = v
    · subst hxv
      rw [swapTrans_right, swapTrans_left]
    · rw [swapTrans_of_ne hxu hxv, swapTrans_of_ne hxu hxv]

private theorem swapTrans_bijective {α : Type*} (u v : α) :
    Function.Bijective (swapTrans u v) :=
  Function.Involutive.bijective (swapTrans_swapTrans u v)

private theorem mem_of_surjective_isUnaryPolymorphism {ι : Type*} {S : ι → Type*}
    {Φ : Set (∀ i, S i → S i)} {P Q : Set (∀ i, S i)}
    (hQ : Q ≠ Set.univ) (h1 : IsBoxTrivialFor Φ P Q 1)
    {ψ : ∀ i, S i → S i} (hψPoly : IsUnaryPolymorphism P Q ψ)
    (hψSurj : ∀ i, Function.Surjective (ψ i)) : ψ ∈ Φ := by
  rcases isBoxTrivialFor_one_iff.mp h1 ψ hψPoly with h | hBox
  · exact h
  · exfalso
    exact hQ (Set.eq_univ_iff_forall.mpr fun y ↦
      (isUnaryBoxType_iff.mp hBox) y fun i ↦ hψSurj i (y i))

private noncomputable def swapCoordFam {ι : Type*} {S : ι → Type*} (i₀ : ι) (a b : S i₀) :
    ∀ i, S i → S i := by
  classical
  exact fun i x ↦ if hi : i = i₀ then hi.symm ▸ swapTrans a b (hi ▸ x) else x

private theorem swapCoordFam_self {ι : Type*} {S : ι → Type*} (i₀ : ι) (a b x : S i₀) :
    swapCoordFam i₀ a b i₀ x = swapTrans a b x := by
  simp [swapCoordFam]

private theorem swapCoordFam_of_ne {ι : Type*} {S : ι → Type*} {i₀ j : ι} (hj : j ≠ i₀)
    (a b : S i₀) (x : S j) : swapCoordFam i₀ a b j x = x := by
  simp [swapCoordFam, hj]

private theorem swapCoordFam_surjective {ι : Type*} {S : ι → Type*} (i₀ : ι) (a b : S i₀)
    (i : ι) : Function.Surjective (swapCoordFam i₀ a b i) := fun y ↦ by
  classical
  by_cases hi : i = i₀
  · subst hi
    obtain ⟨x, hx⟩ := (swapTrans_bijective a b).surjective y
    exact ⟨x, (swapCoordFam_self i a b x).trans hx⟩
  · exact ⟨y, swapCoordFam_of_ne hi a b y⟩

/-! ### 2. Necessity of Avoiding the Boolean Obstructions -/

/-- If `Q ≠ Set.univ` contains `P` and `Φ` consists of coordinatewise bijections, then a unit
witness obstruction yields a binary polymorphism that is not `Φ`-box-trivial. -/
theorem not_isBoxTrivialFor_two_of_unitWitness {ι : Type*} {S : ι → Type*}
    {Φ : Set (∀ i, S i → S i)} {P Q : Set (∀ i, S i)}
    (hPQ : P ⊆ Q) (hQ : Q ≠ Set.univ)
    (hΦPerm : ∀ φ ∈ Φ, ∀ i, Function.Bijective (φ i))
    (hObs : HasUnitWitnessObstruction Q) :
    ¬ IsBoxTrivialFor Φ P Q 2 := by
  classical
  obtain ⟨i₀, b, hcard, hWitness⟩ := hasUnitWitnessObstruction_iff.mp hObs
  let bBar : S i₀ := otherElem hcard b
  have hbBarNe : b ≠ bBar := (otherElem_ne hcard b).symm
  let χ : ∀ j, (Fin 2 → S j) → S j := fun j u ↦
    if hj : j = i₀ then
      if hj ▸ u 0 = bBar ∧ hj ▸ u 1 = bBar then hj.symm ▸ bBar else hj.symm ▸ b
    else u 0
  have hχPoly : IsPolymorphism P Q χ := by
    rw [isPolymorphism_iff]
    intro x hx
    by_cases hBoth : x 0 i₀ = bBar ∧ x 1 i₀ = bBar
    · have heq : (fun j ↦ χ j (fun s ↦ x s j)) = x 0 := by
        ext j
        by_cases hj : j = i₀
        · subst hj
          simp [χ, hBoth.1, hBoth.2]
        · simp [χ, hj]
      exact heq ▸ hPQ (hx 0)
    · exact hWitness _ (by simp [χ, hBoth])
  intro h2
  rcases isBoxTrivial_iff.mp ((isBoxTrivialFor_iff.mp h2) χ hχPoly) with hdict | hbox
  · obtain ⟨s, φ, hφ, hs⟩ := isDictatorType_iff.mp hdict
    have hbb : χ i₀ ![b, b] = b := by simp [χ, hbBarNe]
    cases s using Fin.cases with
    | zero =>
      have hbBar : χ i₀ ![bBar, b] = b := by simp [χ, hbBarNe]
      have h0 : φ i₀ b = b := (hs i₀ ![b, b]).symm.trans hbb
      have h1 : φ i₀ bBar = b := (hs i₀ ![bBar, b]).symm.trans hbBar
      exact otherElem_ne hcard b ((hΦPerm φ hφ i₀).injective (h1.trans h0.symm))
    | succ s' =>
      rw [Fin.fin_one_eq_zero s'] at hs
      have hbBar : χ i₀ ![b, bBar] = b := by simp [χ, hbBarNe]
      have h0 : φ i₀ b = b := (hs i₀ ![b, b]).symm.trans hbb
      have h1 : φ i₀ bBar = b := (hs i₀ ![b, bBar]).symm.trans hbBar
      exact otherElem_ne hcard b ((hΦPerm φ hφ i₀).injective (h1.trans h0.symm))
  · refine hQ (Set.eq_univ_iff_forall.mpr fun y ↦ (isBoxType_iff.mp hbox) y fun j ↦ ?_)
    by_cases hj : j = i₀
    · subst hj
      rcases eq_or_eq_otherElem hcard (y j) b with hyb | hybBar
      · exact ⟨![b, b], by simp [χ, hbBarNe, hyb]⟩
      · exact ⟨![bBar, bBar], by simp [χ, bBar, hybBar]⟩
    · exact ⟨![y j, y j], by simp [χ, hj]⟩

/-- If `P ⊆ Q` and `Q ≠ Set.univ`, then a generalized upset obstruction yields a binary
polymorphism that is not `Φ`-box-trivial. -/
theorem not_isBoxTrivialFor_two_of_genUpset {ι : Type*} {S : ι → Type*}
    {Φ : Set (∀ i, S i → S i)} {P Q : Set (∀ i, S i)}
    (hPQ : P ⊆ Q) (hQ : Q ≠ Set.univ)
    (hObs : HasGenUpsetObstruction P Q) :
    ¬ IsBoxTrivialFor Φ P Q 2 := by
  classical
  obtain ⟨hcard, y, hyP, hUpset⟩ := hasGenUpsetObstruction_iff.mp hObs
  have hNonempty : Nonempty ι := by
    by_contra hEmpty
    rw [not_nonempty_iff] at hEmpty
    exact hQ (Set.eq_univ_iff_forall.mpr fun z ↦
      (funext fun i ↦ IsEmpty.elim hEmpty i : z = y) ▸ hPQ hyP)
  let χ : ∀ i, (Fin 2 → S i) → S i := fun i u ↦
    if u 0 = y i ∧ u 1 = y i then y i else otherElem (hcard i) (y i)
  have hχPoly : IsPolymorphism P Q χ := by
    rw [isPolymorphism_iff]
    intro x hx
    by_cases hx0 : x 0 = y
    · have heq : (fun i ↦ χ i (fun s ↦ x s i)) = x 1 := by
        ext i
        have hx0i : x 0 i = y i := congrFun hx0 i
        by_cases hx1i : x 1 i = y i
        · simp [χ, hx0i, hx1i]
        · simp only [χ, hx0i, hx1i, and_false, ↓reduceIte]
          exact ((eq_otherElem_iff_ne (hcard i)).mpr hx1i).symm
      exact heq ▸ hPQ (hx 1)
    · refine hUpset (x 0) (hPQ (hx 0)) hx0 _ fun i ↦ ?_
      by_cases hBoth : x 0 i = y i ∧ x 1 i = y i
      · exact Or.inl (by simp [χ, hBoth.1, hBoth.2])
      · exact Or.inr (by simp [χ, hBoth, otherElem_ne (hcard i) (y i)])
  intro h2
  rcases isBoxTrivial_iff.mp ((isBoxTrivialFor_iff.mp h2) χ hχPoly) with hdict | hbox
  · obtain ⟨s, φ, _, hs⟩ := isDictatorType_iff.mp hdict
    obtain ⟨i₀⟩ := hNonempty
    let y₀ := y i₀
    let y₁ := otherElem (hcard i₀) y₀
    have hyne : y₁ ≠ y₀ := otherElem_ne (hcard i₀) y₀
    cases s using Fin.cases with
    | zero =>
      have h00 : χ i₀ ![y₀, y₀] = φ i₀ y₀ := hs i₀ ![y₀, y₀]
      have h01 : χ i₀ ![y₀, y₁] = φ i₀ y₀ := hs i₀ ![y₀, y₁]
      simp only [χ, y₀, y₁, Matrix.cons_val_zero, Matrix.cons_val_one,
        and_self, ↓reduceIte, hyne, and_false] at h00 h01
      exact hyne (h01.trans h00.symm)
    | succ s' =>
      rw [Fin.fin_one_eq_zero s'] at hs
      have h00 : χ i₀ ![y₀, y₀] = φ i₀ y₀ := hs i₀ ![y₀, y₀]
      have h10 : χ i₀ ![y₁, y₀] = φ i₀ y₀ := hs i₀ ![y₁, y₀]
      simp only [χ, y₀, y₁, Matrix.cons_val_zero, Matrix.cons_val_one,
        and_self, ↓reduceIte, hyne, false_and] at h00 h10
      exact hyne (h10.trans h00.symm)
  · refine hQ (Set.eq_univ_iff_forall.mpr fun z ↦ (isBoxType_iff.mp hbox) z fun i ↦ ?_)
    rcases eq_or_eq_otherElem (hcard i) (z i) (y i) with hzy | hzyBar
    · exact ⟨![y i, y i], by simp [χ, hzy]⟩
    · exact ⟨![otherElem (hcard i) (y i), otherElem (hcard i) (y i)],
        by simp [χ, otherElem_ne (hcard i) (y i), hzyBar]⟩

/-! ### 3. All-Dictator Slice Case -/

private theorem not_exists_eq_coord_of_all_dictator {ι : Type*} {S : ι → Type*}
    {Φ : Set (∀ i, S i → S i)} {P : Set (∀ i, S i)}
    (hΦPerm : ∀ φ ∈ Φ, ∀ i, Function.Bijective (φ i))
    (hSync : IsSynchronous Φ)
    {f : ∀ i, (Fin 2 → S i) → S i}
    (hFirst : ∀ σ ∈ P, restFirst f σ ∈ Φ)
    (hSecond : ∀ σ ∈ P, restSecond f σ ∈ Φ)
    {z w : ∀ i, S i} (hz : z ∈ P) (hw : w ∈ P) (hzw : z ≠ w) {i : ι} (hzi : z i = w i) :
    False := by
  have hne : ∃ j, z j ≠ w j := by
    by_contra hAll
    push Not at hAll
    exact hzw (funext hAll)
  obtain ⟨j, hzj⟩ := hne
  have hEqSlice : restFirst f z i = restFirst f w i := by
    ext τ
    simp only [restFirst_apply, hzi]
  have hEqFun : restFirst f z = restFirst f w :=
    (isSynchronous_iff.mp hSync) _ (hFirst z hz) _ (hFirst w hw) i hEqSlice
  have hfj : restSecond f z j (z j) = restSecond f z j (w j) := by
    simpa only [restFirst_apply, restSecond_apply] using congrFun (congrFun hEqFun j) (z j)
  exact hzj ((hΦPerm _ (hSecond z hz) j).injective hfj)

private theorem all_dictator_non_boolean_false {ι : Type*} {S : ι → Type*}
    {Φ : Set (∀ i, S i → S i)} {P Q : Set (∀ i, S i)}
    (hPQ : P ⊆ Q) (hQ : Q ≠ Set.univ)
    (hΦPerm : ∀ φ ∈ Φ, ∀ i, Function.Bijective (φ i))
    (hSync : IsSynchronous Φ) (h1 : IsBoxTrivialFor Φ P Q 1)
    {i₀ i₁ : ι} (hi01 : i₀ ≠ i₁) (h3 : 3 ≤ ENat.card (S i₀))
    {x : S i₀ → ∀ j, S j} (hxP : ∀ a, x a ∈ P) (hxi₀ : ∀ a, x a i₀ = a)
    (hxUnique : ∀ z ∈ P, z = x (z i₀))
    (hπInj : ∀ j, Function.Injective (fun a ↦ x a j)) :
    False := by
  classical
  obtain ⟨σ₀, σ₁, σ₂, h01, h02, h12⟩ := three_le_enatCard_iff_exists_three_ne.mp h3
  let g : ∀ j, S j → S j := fun j b ↦ if b = x σ₀ j then x σ₁ j else b
  have hgPoly : IsUnaryPolymorphism P Q g := by
    rw [isUnaryPolymorphism_iff]
    intro z hz
    rw [hxUnique z hz]
    by_cases hza : z i₀ = σ₀
    · have heq : (fun j ↦ g j (x (z i₀) j)) = x σ₁ := by ext j; simp [g, hza]
      rw [heq]
      exact hPQ (hxP σ₁)
    · have heq : (fun j ↦ g j (x (z i₀) j)) = x (z i₀) := by
        ext j
        have hne : x (z i₀) j ≠ x σ₀ j := fun hEq ↦ hza ((hπInj j) hEq)
        simp [g, hne]
      rw [heq]
      exact hPQ (hxP (z i₀))
  have hAvoidQ : ∀ u : ∀ j, S j, (∀ j, u j ≠ x σ₀ j) → u ∈ Q := by
    rcases isBoxTrivialFor_one_iff.mp h1 g hgPoly with hgPhi | hgBox
    · exfalso
      have hne0 : x σ₀ i₀ ≠ x σ₁ i₀ := by simpa [hxi₀] using h01
      exact not_bijective_of_eq_of_ne hne0 (by simp [g]) (hΦPerm g hgPhi i₀)
    · exact fun u hu ↦ (isUnaryBoxType_iff.mp hgBox) u fun j ↦ ⟨u j, by simp [g, hu j]⟩
  let idFam : ∀ j, S j → S j := fun _ b ↦ b
  have hidPhi : idFam ∈ Φ := mem_of_surjective_isUnaryPolymorphism hQ h1
    (isUnaryPolymorphism_iff.mpr fun z hz ↦ hPQ hz) fun _ b ↦ ⟨b, rfl⟩
  have hswapPoly : IsUnaryPolymorphism P Q (swapCoordFam i₀ σ₁ σ₂) := by
    rw [isUnaryPolymorphism_iff]
    intro z hz
    rw [hxUnique z hz]
    by_cases hza : z i₀ = σ₀
    · have heq : (fun j ↦ swapCoordFam i₀ σ₁ σ₂ j (x (z i₀) j)) = x σ₀ := by
        ext j
        by_cases hj : j = i₀
        · subst hj
          simp [swapCoordFam_self, hza, hxi₀, swapTrans_of_ne h01 h02]
        · simp [swapCoordFam_of_ne hj, hza]
      rw [heq]
      exact hPQ (hxP σ₀)
    · refine hAvoidQ _ fun j ↦ ?_
      have hne : x (z i₀) j ≠ x σ₀ j := fun hEq ↦ hza ((hπInj j) hEq)
      by_cases hj : j = i₀
      · subst hj
        rw [hxi₀, hxi₀] at hne ⊢
        rw [swapCoordFam_self]
        intro hEq
        have hEq' := congrArg (swapTrans σ₁ σ₂) hEq
        rw [swapTrans_swapTrans, swapTrans_of_ne h01 h02] at hEq'
        exact hza hEq'
      · simpa only [swapCoordFam_of_ne hj] using hne
  have hswapPhi : swapCoordFam i₀ σ₁ σ₂ ∈ Φ :=
    mem_of_surjective_isUnaryPolymorphism hQ h1 hswapPoly (swapCoordFam_surjective i₀ σ₁ σ₂)
  have hEqAt1 : idFam i₁ = swapCoordFam i₀ σ₁ σ₂ i₁ := funext fun b ↦
    (swapCoordFam_of_ne hi01.symm σ₁ σ₂ b).symm
  have hEqAll : idFam = swapCoordFam i₀ σ₁ σ₂ :=
    (isSynchronous_iff.mp hSync) idFam hidPhi _ hswapPhi i₁ hEqAt1
  have hAt0 : σ₁ = σ₂ := by
    simpa [idFam, swapCoordFam_self, swapTrans_left] using
      congrFun (congrFun hEqAll i₀) σ₁
  exact h12 hAt0

/-- If every first-row and second-row restriction of a binary polymorphism `f` belongs to `Φ`,
then `(P, Q)` has a generalized upset obstruction. -/
theorem hasGenUpsetObstruction_of_all_dictator {ι : Type*} {S : ι → Type*}
    {Φ : Set (∀ i, S i → S i)} {P Q : Set (∀ i, S i)} [Nonempty ι]
    (hPQ : P ⊆ Q) (hQ : Q ≠ Set.univ)
    (hΦPerm : ∀ φ ∈ Φ, ∀ i, Function.Bijective (φ i))
    (hS : ∀ i, 2 ≤ ENat.card (S i)) (hP : HasFullProjections P)
    (hSync : IsSynchronous Φ) (h1 : IsBoxTrivialFor Φ P Q 1)
    {f : ∀ i, (Fin 2 → S i) → S i}
    (hFirst : ∀ σ ∈ P, restFirst f σ ∈ Φ)
    (hSecond : ∀ σ ∈ P, restSecond f σ ∈ Φ) :
    HasGenUpsetObstruction P Q := by
  classical
  have hDiffAll : ∀ z ∈ P, ∀ w ∈ P, z ≠ w → ∀ i, z i ≠ w i := fun z hz w hw hzw i hzi ↦
    not_exists_eq_coord_of_all_dictator hΦPerm hSync hFirst hSecond hz hw hzw hzi
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hNontriv : Nontrivial ι := nontrivial_index_of_proper_superset hP hPQ hQ
  obtain ⟨i₁, hi01⟩ := exists_ne i₀
  let x : S i₀ → ∀ j, S j := fun a ↦ Classical.choose ((hasFullProjections_iff.mp hP) i₀ a)
  have hxP : ∀ a, x a ∈ P :=
    fun a ↦ (Classical.choose_spec ((hasFullProjections_iff.mp hP) i₀ a)).1
  have hxi₀ : ∀ a, x a i₀ = a :=
    fun a ↦ (Classical.choose_spec ((hasFullProjections_iff.mp hP) i₀ a)).2
  have hxUnique : ∀ z ∈ P, z = x (z i₀) := fun z hz ↦ by
    by_contra hne
    exact hDiffAll z hz (x (z i₀)) (hxP (z i₀)) hne i₀ (hxi₀ (z i₀)).symm
  have hπBij : ∀ j, Function.Bijective (fun a ↦ x a j) := fun j ↦
    ⟨fun a b hab ↦ by
      by_contra hne
      have hxne : x a ≠ x b :=
        fun hEq ↦ hne ((hxi₀ a).symm.trans ((congrFun hEq i₀).trans (hxi₀ b)))
      exact hDiffAll (x a) (hxP a) (x b) (hxP b) hxne j hab,
    fun c ↦ by
      obtain ⟨z, hzP, hzj⟩ := (hasFullProjections_iff.mp hP) j c
      exact ⟨z i₀, (congrFun (hxUnique z hzP) j).symm.trans hzj⟩⟩
  by_cases hcard0 : ENat.card (S i₀) = 2
  · have hcard : ∀ j, ENat.card (S j) = 2 := fun j ↦
      (ENat.card_congr (Equiv.ofBijective _ (hπBij j))).symm.trans hcard0
    obtain ⟨a₀, _, _⟩ := @exists_pair_ne _ (two_le_enatCard_iff_nontrivial.mp (hS i₀))
    let y : ∀ j, S j := x a₀
    let yBar : ∀ j, S j := fun j ↦ otherElem (hcard j) (y j)
    refine hasGenUpsetObstruction_iff_compl.mpr ⟨hcard, y, hxP a₀, yBar,
      fun j ↦ otherElem_ne (hcard j) (y j), fun u huQ huy I w hwI hwnI ↦ ?_⟩
    obtain ⟨j₀, hj₀⟩ : ∃ j, u j ≠ y j := by
      by_contra hAll
      push Not at hAll
      exact huy (funext hAll)
    have huj₀ : u j₀ = yBar j₀ := (eq_otherElem_iff_ne (hcard j₀)).mpr hj₀
    let η : ∀ j, S j → S j := fun j b ↦ if b = y j then yBar j else u j
    have hηPoly : IsUnaryPolymorphism P Q η := by
      rw [isUnaryPolymorphism_iff]
      intro z hz
      rw [hxUnique z hz]
      by_cases hza : z i₀ = a₀
      · have heq : (fun j ↦ η j (x (z i₀) j)) = x (otherElem hcard0 a₀) := by
          ext j
          have h1 : x (z i₀) j = y j := by simp [y, hza]
          have h2 : x (otherElem hcard0 a₀) j ≠ y j := fun hEq ↦
            otherElem_ne hcard0 a₀ ((hπBij j).injective hEq)
          simp [η, h1, yBar, ((eq_otherElem_iff_ne (hcard j)).mpr h2).symm]
        rw [heq]
        exact hPQ (hxP (otherElem hcard0 a₀))
      · have heq : (fun j ↦ η j (x (z i₀) j)) = u := by
          ext j
          have hne : x (z i₀) j ≠ y j := fun hEq ↦ hza ((hπBij j).injective hEq)
          simp [η, hne]
        rw [heq]
        exact huQ
    rcases isBoxTrivialFor_one_iff.mp h1 η hηPoly with hηPhi | hηBox
    · exfalso
      have hne : y j₀ ≠ yBar j₀ := (otherElem_ne (hcard j₀) (y j₀)).symm
      have hge : η j₀ (y j₀) = η j₀ (yBar j₀) := by
        simp [η, yBar, otherElem_ne (hcard j₀) (y j₀), huj₀]
      exact not_bijective_of_eq_of_ne hne hge (hΦPerm η hηPhi j₀)
    · refine (isUnaryBoxType_iff.mp hηBox) w fun j ↦ ?_
      by_cases hj : j ∈ I
      · exact ⟨y j, by simp [η, hwI j hj]⟩
      · exact ⟨yBar j, by simp [η, yBar, otherElem_ne (hcard j) (y j), hwnI j hj]⟩
  · exfalso
    exact all_dictator_non_boolean_false hPQ hQ hΦPerm hSync h1 hi01.symm
      (three_le_enatCard_of_two_le_of_ne_two (hS i₀) hcard0)
      hxP hxi₀ hxUnique fun j ↦ (hπBij j).injective

/-! ### 4. All-Box Slice Case -/

private theorem unitWitness_of_slice_nonconst {ι : Type*} {S : ι → Type*}
    {Φ : Set (∀ i, S i → S i)} {P Q : Set (∀ i, S i)} [Nonempty ι]
    (hPQ : P ⊆ Q) (hQ : Q ≠ Set.univ)
    (hΦPerm : ∀ φ ∈ Φ, ∀ i, Function.Bijective (φ i))
    (hS : ∀ i, 2 ≤ ENat.card (S i)) (hP : HasFullProjections P)
    (hSync : IsSynchronous Φ) (h1 : IsBoxTrivialFor Φ P Q 1)
    {ω : ∀ i, S i} {g₀ : ∀ i, S i → S i} (hg₀Phi : g₀ ∈ Φ)
    {i₀ : ι} (α₀ : S i₀) {c : S i₀} (hα₀ : g₀ i₀ α₀ = ω i₀) (hcω : c ≠ ω i₀)
    (hPoly : ∀ g : ∀ i, S i → S i,
      (∀ i, i ≠ i₀ → g i = g₀ i) → (∀ a, a ≠ α₀ → g i₀ a = g₀ i₀ a) →
      g i₀ α₀ = c → IsUnaryPolymorphism P Q g) :
    HasUnitWitnessObstruction Q := by
  classical
  have hNontriv : Nontrivial ι := nontrivial_index_of_proper_superset hP hPQ hQ
  obtain ⟨i₁, hi01⟩ := exists_ne i₀
  let g' : ∀ i, S i → S i := Function.update g₀ i₀ (Function.update (g₀ i₀) α₀ c)
  have hg'Poly : IsUnaryPolymorphism P Q g' :=
    hPoly g' (fun i hi ↦ Function.update_of_ne hi _ _)
      (fun a ha ↦ by simp [g', ha]) (by simp [g'])
  have hAvoidQ : ∀ y : ∀ i, S i, y i₀ ≠ ω i₀ → y ∈ Q := by
    rcases isBoxTrivialFor_one_iff.mp h1 g' hg'Poly with hg'Phi | hg'Box
    · exfalso
      obtain ⟨a, ha⟩ := (hΦPerm g' hg'Phi i₀).surjective (ω i₀)
      by_cases haα : a = α₀
      · rw [haα] at ha
        simp only [g', Function.update_self] at ha
        exact hcω ha
      · simp only [g', Function.update_self, Function.update_of_ne haα] at ha
        exact haα ((hΦPerm g₀ hg₀Phi i₀).injective (ha.trans hα₀.symm))
    · intro y hy
      refine (isUnaryBoxType_iff.mp hg'Box) y fun i ↦ ?_
      by_cases hi : i = i₀
      · subst hi
        obtain ⟨a, ha⟩ := (hΦPerm g₀ hg₀Phi i).surjective (y i)
        have haα : a ≠ α₀ := fun hEq ↦ hy (ha.symm.trans (hEq ▸ hα₀))
        exact ⟨a, by simp [g', haα, ha]⟩
      · obtain ⟨a, ha⟩ := (hΦPerm g₀ hg₀Phi i).surjective (y i)
        exact ⟨a, by simp [g', hi, ha]⟩
  by_cases hcard : ENat.card (S i₀) = 2
  · exact hasUnitWitnessObstruction_iff.mpr
      ⟨i₀, otherElem hcard (ω i₀), hcard,
        fun y hy ↦ hAvoidQ y ((eq_otherElem_iff_ne hcard).mp hy)⟩
  · exfalso
    obtain ⟨u, v, w, huv, huw, hvw⟩ := three_le_enatCard_iff_exists_three_ne.mp
      (three_le_enatCard_of_two_le_of_ne_two (hS i₀) hcard)
    obtain ⟨a, b, hab, haω, hbω⟩ : ∃ a b : S i₀, a ≠ b ∧ a ≠ ω i₀ ∧ b ≠ ω i₀ := by
      by_cases hu : u = ω i₀
      · exact ⟨v, w, hvw, hu ▸ huv.symm, hu ▸ huw.symm⟩
      · by_cases hv : v = ω i₀
        · exact ⟨u, w, huw, hu, hv ▸ hvw.symm⟩
        · exact ⟨u, v, huv, hu, hv⟩
    let idFam : ∀ i, S i → S i := fun _ x ↦ x
    have hidPhi : idFam ∈ Φ := mem_of_surjective_isUnaryPolymorphism hQ h1
      (isUnaryPolymorphism_iff.mpr fun z hz ↦ hPQ hz) fun _ x ↦ ⟨x, rfl⟩
    have hswapPoly : IsUnaryPolymorphism P Q (swapCoordFam i₀ a b) := by
      rw [isUnaryPolymorphism_iff]
      intro z hz
      by_cases hzω : z i₀ = ω i₀
      · have heq : (fun i ↦ swapCoordFam i₀ a b i (z i)) = z := by
          ext i
          by_cases hi : i = i₀
          · subst hi
            simp [swapCoordFam_self, hzω, swapTrans_of_ne haω.symm hbω.symm]
          · simp [swapCoordFam_of_ne hi]
        rw [heq]
        exact hPQ hz
      · refine hAvoidQ _ ?_
        rw [swapCoordFam_self]
        intro hEq
        have hEq' := congrArg (swapTrans a b) hEq
        rw [swapTrans_swapTrans, swapTrans_of_ne haω.symm hbω.symm] at hEq'
        exact hzω hEq'
    have hswapPhi : swapCoordFam i₀ a b ∈ Φ :=
      mem_of_surjective_isUnaryPolymorphism hQ h1 hswapPoly (swapCoordFam_surjective i₀ a b)
    have hEq1 : idFam i₁ = swapCoordFam i₀ a b i₁ :=
      funext fun x ↦ (swapCoordFam_of_ne hi01 a b x).symm
    have hEqAll : idFam = swapCoordFam i₀ a b :=
      (isSynchronous_iff.mp hSync) idFam hidPhi _ hswapPhi i₁ hEq1
    have habEq : a = b := by
      simpa [idFam, swapCoordFam_self, swapTrans_left] using
        congrFun (congrFun hEqAll i₀) a
    exact hab habEq

/-- If every first-row restriction of a binary polymorphism `f` is of box type, then either `f` is
`Φ`-box-trivial or `Q` has a unit witness obstruction. -/
theorem isBoxTrivial_or_unitWitness_of_all_box_restFirst {ι : Type*} {S : ι → Type*}
    {Φ : Set (∀ i, S i → S i)} {P Q : Set (∀ i, S i)}
    (hPQ : P ⊆ Q) (hQ : Q ≠ Set.univ)
    (hΦPerm : ∀ φ ∈ Φ, ∀ i, Function.Bijective (φ i))
    (hS : ∀ i, 2 ≤ ENat.card (S i)) (hP : HasFullProjections P)
    (hSync : IsSynchronous Φ) (h1 : IsBoxTrivialFor Φ P Q 1)
    {f : ∀ i, (Fin 2 → S i) → S i} (hf : IsPolymorphism P Q f)
    (hAllBox : ∀ σ ∈ P, IsUnaryBoxType Q (restFirst f σ)) :
    IsBoxTrivial Φ Q f ∨ HasUnitWitnessObstruction Q := by
  classical
  by_cases hι : Nonempty ι
  · by_cases hbox : IsBoxType Q f
    · exact Or.inl (isBoxTrivial_iff.mpr (Or.inr hbox))
    · rw [isBoxType_iff] at hbox
      push Not at hbox
      obtain ⟨ω, hωRange, hωQ⟩ := hbox
      have hNontriv : Nontrivial ι := nontrivial_index_of_proper_superset hP hPQ hQ
      let α : ∀ i, S i := fun i ↦ (Classical.choose (hωRange i)) 0
      have hα : ∀ i, ω i ∈ Set.range (sliceFirst f i (α i)) := fun i ↦
        ⟨(Classical.choose (hωRange i)) 1, by
          have hEq : ![α i, (Classical.choose (hωRange i)) 1] = Classical.choose (hωRange i) :=
            funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
          simpa only [sliceFirst, hEq] using Classical.choose_spec (hωRange i)⟩
      have hPolyOfRange : ∀ g : ∀ i, S i → S i,
          (∀ i a, g i a ∈ Set.range (sliceFirst f i a)) → IsUnaryPolymorphism P Q g := by
        intro g hg
        rw [isUnaryPolymorphism_iff]
        intro σ hσ
        refine (isUnaryBoxType_iff.mp (hAllBox σ hσ)) _ fun i ↦ ?_
        rw [restFirst_eq_sliceFirst]
        exact hg i (σ i)
      have hPhiOfAlpha : ∀ g : ∀ i, S i → S i,
          (∀ i a, g i a ∈ Set.range (sliceFirst f i a)) → (∀ i, g i (α i) = ω i) → g ∈ Φ := by
        intro g hg hgα
        rcases isBoxTrivialFor_one_iff.mp h1 g (hPolyOfRange g hg) with h | hBox
        · exact h
        · exfalso
          exact hωQ ((isUnaryBoxType_iff.mp hBox) ω fun i ↦ ⟨α i, hgα i⟩)
      let g₀ : ∀ i, S i → S i := fun i a ↦ if a = α i then ω i else sliceFirst f i a a
      have hg₀Range : ∀ i a, g₀ i a ∈ Set.range (sliceFirst f i a) := fun i a ↦ by
        by_cases ha : a = α i
        · subst ha
          simpa [g₀] using hα i
        · exact ⟨a, by simp [g₀, ha]⟩
      have hg₀Phi : g₀ ∈ Φ := hPhiOfAlpha g₀ hg₀Range fun i ↦ by simp [g₀]
      have hConstOff : ∀ i (a : S i), a ≠ α i → ∀ b₁ b₂ : S i,
          sliceFirst f i a b₁ = sliceFirst f i a b₂ := by
        intro i a ha b₁ b₂
        obtain ⟨j, hij⟩ := exists_ne i
        have hUpdPhi : ∀ b : S i,
            Function.update g₀ i (Function.update (g₀ i) a (sliceFirst f i a b)) ∈ Φ := fun b ↦
          hPhiOfAlpha _
            (fun k c ↦ by
              by_cases hk : k = i
              · subst hk
                by_cases hc : c = a
                · exact ⟨b, by simp [hc]⟩
                · simpa [hc] using hg₀Range k c
              · simpa [hk] using hg₀Range k c)
            (fun k ↦ by
              by_cases hk : k = i
              · subst hk
                simp [g₀, ha.symm]
              · simp [g₀, hk])
        let g₁ := Function.update g₀ i (Function.update (g₀ i) a (sliceFirst f i a b₁))
        let g₂ := Function.update g₀ i (Function.update (g₀ i) a (sliceFirst f i a b₂))
        have hEqj : g₁ j = g₂ j := by simp [g₁, g₂, hij]
        have hEqAll : g₁ = g₂ :=
          (isSynchronous_iff.mp hSync) g₁ (hUpdPhi b₁) g₂ (hUpdPhi b₂) j hEqj
        simpa [g₁, g₂] using congrFun (congrFun hEqAll i) a
      by_cases hConstAlpha : ∀ i, ∀ b₁ b₂ : S i,
          sliceFirst f i (α i) b₁ = sliceFirst f i (α i) b₂
      · left
        obtain ⟨i₀⟩ := hι
        obtain ⟨a₀, _, _⟩ := @exists_pair_ne _ (two_le_enatCard_iff_nontrivial.mp (hS i₀))
        obtain ⟨σ, hσP, _⟩ := (hasFullProjections_iff.mp hP) i₀ a₀
        have hRest2 : restSecond f σ ∈ Φ := by
          rcases isBoxTrivialFor_one_iff.mp h1 (restSecond f σ) (hf.restSecond hσP) with h | hBox
          · exact h
          · exfalso
            refine hωQ ((isUnaryBoxType_iff.mp hBox) ω fun i ↦ ⟨α i, ?_⟩)
            obtain ⟨b, hb⟩ := hα i
            rw [restSecond_eq_sliceFirst, hConstAlpha i (σ i) b, hb]
        refine isBoxTrivial_iff.mpr
          (Or.inl (isDictatorType_iff.mpr ⟨0, restSecond f σ, hRest2, fun i u ↦ ?_⟩))
        have hu : ![u 0, u 1] = u := funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
        by_cases hu0 : u 0 = α i
        · calc
            f i u = sliceFirst f i (u 0) (u 1) := by simp only [sliceFirst, hu]
            _ = sliceFirst f i (u 0) (σ i) := by rw [hu0]; exact hConstAlpha i (u 1) (σ i)
            _ = restSecond f σ i (u 0) := (restSecond_eq_sliceFirst f σ i (u 0)).symm
        · calc
            f i u = sliceFirst f i (u 0) (u 1) := by simp only [sliceFirst, hu]
            _ = sliceFirst f i (u 0) (σ i) := hConstOff i (u 0) hu0 (u 1) (σ i)
            _ = restSecond f σ i (u 0) := (restSecond_eq_sliceFirst f σ i (u 0)).symm
      · right
        push Not at hConstAlpha
        obtain ⟨i₀, b₁, b₂, hb12⟩ := hConstAlpha
        obtain ⟨c, hcRange, hcω⟩ : ∃ c ∈ Set.range (sliceFirst f i₀ (α i₀)), c ≠ ω i₀ := by
          by_cases h1ω : sliceFirst f i₀ (α i₀) b₁ = ω i₀
          · exact ⟨sliceFirst f i₀ (α i₀) b₂, ⟨b₂, rfl⟩, fun h2ω ↦ hb12 (h1ω.trans h2ω.symm)⟩
          · exact ⟨sliceFirst f i₀ (α i₀) b₁, ⟨b₁, rfl⟩, h1ω⟩
        refine unitWitness_of_slice_nonconst hPQ hQ hΦPerm hS hP hSync h1 hg₀Phi
          (α i₀) (by simp [g₀]) hcω fun g hgNe hgEq hgc ↦ hPolyOfRange g fun k a ↦ ?_
        by_cases hk : k = i₀
        · subst hk
          by_cases ha : a = α k
          · subst ha
            simpa only [hgc] using hcRange
          · rw [hgEq a ha]
            exact hg₀Range k a
        · rw [hgNe k hk]
          exact hg₀Range k a
  · rw [not_nonempty_iff] at hι
    left
    let idFam : ∀ i, S i → S i := fun _ x ↦ x
    have hidPoly : IsUnaryPolymorphism P Q idFam :=
      isUnaryPolymorphism_iff.mpr fun z hz ↦ hPQ hz
    rcases isBoxTrivialFor_one_iff.mp h1 idFam hidPoly with hidPhi | hidBox
    · exact isBoxTrivial_iff.mpr (Or.inl (isDictatorType_iff.mpr
        ⟨0, idFam, hidPhi, fun i ↦ IsEmpty.elim hι i⟩))
    · exact isBoxTrivial_iff.mpr (Or.inr (isBoxType_iff.mpr fun y _ ↦
        (isUnaryBoxType_iff.mp hidBox) y fun i ↦ IsEmpty.elim hι i))

/-- If every second-row restriction of a binary polymorphism `f` is of box type, then either `f`
is `Φ`-box-trivial or `Q` has a unit witness obstruction. -/
theorem isBoxTrivial_or_unitWitness_of_all_box_restSecond {ι : Type*} {S : ι → Type*}
    {Φ : Set (∀ i, S i → S i)} {P Q : Set (∀ i, S i)}
    (hPQ : P ⊆ Q) (hQ : Q ≠ Set.univ)
    (hΦPerm : ∀ φ ∈ Φ, ∀ i, Function.Bijective (φ i))
    (hS : ∀ i, 2 ≤ ENat.card (S i)) (hP : HasFullProjections P)
    (hSync : IsSynchronous Φ) (h1 : IsBoxTrivialFor Φ P Q 1)
    {f : ∀ i, (Fin 2 → S i) → S i} (hf : IsPolymorphism P Q f)
    (hAllBox : ∀ σ ∈ P, IsUnaryBoxType Q (restSecond f σ)) :
    IsBoxTrivial Φ Q f ∨ HasUnitWitnessObstruction Q := by
  have h1' := isBoxTrivial_or_unitWitness_of_all_box_restFirst hPQ hQ hΦPerm hS hP hSync h1
    (isPolymorphism_swapBinary_iff.mpr hf)
    (fun σ hσ ↦ by simpa only [restFirst_swapBinary] using hAllBox σ hσ)
  simpa only [isBoxTrivial_swapBinary_iff] using h1'

end UnarySliceCases

end Papers.arxiv_2607_27057

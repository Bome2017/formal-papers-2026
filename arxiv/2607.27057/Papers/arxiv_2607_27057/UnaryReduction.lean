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

public import Papers.arxiv_2607_27057.BinaryReduction
public import Papers.arxiv_2607_27057.UnarySliceCases

/-!
# Reduction of Promise Box-Triviality to Unary Arity

This module completes the unary reduction theorem for promise polymorphisms (`P ⊆ Q ⊊ Set.univ`,
`Φ` consisting of synchronous coordinatewise permutations, full projections on `P`, and
`2 ≤ ENat.card (S i)` for all `i`), resolving the mixed dictator/box row-restriction cases (both
when some alphabet has cardinality `≥ 3` and when all alphabets are Boolean) and characterizing
$\Phi$-box-triviality for all arities `n` in terms of arity `1` together with the absence of the
unit witness and generalized upset obstructions. All proofs rely only on standard Lean axioms.

## Main declarations

- `Papers.arxiv_2607_27057.isBoxType_or_unitWitness_of_some_non_boolean`: mixed dictator/box
  row-restriction case when at least one coordinate alphabet has cardinality `≥ 3`.
- `Papers.arxiv_2607_27057.isBoxTrivial_or_obstruction_of_all_boolean`: mixed dictator/box
  row-restriction case when every coordinate alphabet has cardinality `2`.
- `Papers.arxiv_2607_27057.isBoxTrivialFor_forall_iff_one_and_no_obstruction`: full unary
  reduction theorem for promise polymorphisms.
- `Papers.arxiv_2607_27057.isBoxTrivialFor_forall_iff_one_of_three_le`: obstruction-free unary
  reduction when every coordinate alphabet has cardinality `≥ 3`.

## Source correspondence

Corresponds to `arXiv:2607.27057v1`:
- `\label{sec:reduction-to-unary}`: reduction from binary to unary arity in the promise setting.
- `\label{lem:some-non-boolean}` ->
  `Papers.arxiv_2607_27057.isBoxType_or_unitWitness_of_some_non_boolean`.
- `\label{lem:all-boolean}` ->
  `Papers.arxiv_2607_27057.isBoxTrivial_or_obstruction_of_all_boolean`.
- `\label{thm:main-unary}` ->
  `Papers.arxiv_2607_27057.isBoxTrivialFor_forall_iff_one_and_no_obstruction` and
  `Papers.arxiv_2607_27057.isBoxTrivialFor_forall_iff_one_of_three_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_27057

section UnaryReduction

private theorem not_bijective_of_eq_of_ne {α β : Type*} {g : α → β} {a b : α}
    (hab : a ≠ b) (hg : g a = g b) : ¬ Function.Bijective g :=
  fun hbij ↦ hab (hbij.injective hg)

private def sliceFirst {ι : Type*} {S D : ι → Type*}
    (f : ∀ i, (Fin 2 → S i) → D i) (i : ι) (a : S i) (b : S i) : D i :=
  f i ![a, b]

private theorem restFirst_eq_sliceFirst {ι : Type*} {S D : ι → Type*}
    (f : ∀ i, (Fin 2 → S i) → D i) (σ : ∀ i, S i) (i : ι) :
    restFirst f σ i = sliceFirst f i (σ i) := by
  ext b
  exact restFirst_apply f σ i b

private theorem range_eq_univ_of_bijective {α β : Type*} {g : α → β} (hg : Function.Bijective g) :
    Set.range g = Set.univ :=
  Set.range_eq_univ.mpr hg.surjective

/-! ### 1. Mixed Slice Case with a Non-Boolean Alphabet -/

private noncomputable def nonBoolAuxH {ι : Type*} {S : ι → Type*}
    (f : ∀ i, (Fin 2 → S i) → S i) (i : ι) (u : Fin 2 → S i) : S i := by
  classical
  exact if Function.Bijective (sliceFirst f i (u 0)) then u 1 else f i u

private theorem nonBoolAuxH_isPolymorphism {ι : Type*} {S : ι → Type*}
    {Φ : Set (∀ i, S i → S i)} {P Q : Set (∀ i, S i)}
    (hPQ : P ⊆ Q) (hΦPerm : ∀ φ ∈ Φ, ∀ i, Function.Bijective (φ i))
    (h1 : IsBoxTrivialFor Φ P Q 1)
    {f : ∀ i, (Fin 2 → S i) → S i} (hf : IsPolymorphism P Q f) :
    IsPolymorphism P Q (nonBoolAuxH f) := by
  classical
  rw [isPolymorphism_iff]
  intro y hy
  rcases isBoxTrivialFor_one_iff.mp h1 (restFirst f (y 0)) (hf.restFirst (hy 0)) with hPhi | hBox
  · have heq : (fun i ↦ nonBoolAuxH f i (fun s ↦ y s i)) = y 1 := by
      ext i
      have hbij : Function.Bijective (sliceFirst f i (y 0 i)) :=
        restFirst_eq_sliceFirst f (y 0) i ▸ hΦPerm _ hPhi i
      simp [nonBoolAuxH, hbij]
    rw [heq]
    exact hPQ (hy 1)
  · refine (isUnaryBoxType_iff.mp hBox) _ fun i ↦ ?_
    by_cases hbij : Function.Bijective (sliceFirst f i (y 0 i))
    · obtain ⟨a, ha⟩ := hbij.surjective (y 1 i)
      exact ⟨a, by simpa [nonBoolAuxH, restFirst_apply, sliceFirst, hbij] using ha⟩
    · refine ⟨y 1 i, ?_⟩
      have hu : ![y 0 i, y 1 i] = fun s ↦ y s i :=
        funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
      simp [nonBoolAuxH, restFirst_apply, hbij, hu]

private theorem nonBoolAuxH_not_isBoxTrivial {ι : Type*} {S : ι → Type*}
    {Φ : Set (∀ i, S i → S i)} {Q : Set (∀ i, S i)}
    (hQ : Q ≠ Set.univ) (hΦPerm : ∀ φ ∈ Φ, ∀ i, Function.Bijective (φ i))
    {f : ∀ i, (Fin 2 → S i) → S i} {σ τ : ∀ i, S i}
    (hσBox : IsUnaryBoxType Q (restFirst f σ)) (hτPhi : restFirst f τ ∈ Φ)
    {i₀ : ι} (h3 : 3 ≤ ENat.card (S i₀)) :
    ¬ IsBoxTrivial Φ Q (nonBoolAuxH f) := by
  classical
  have hτRow : ∀ i b, nonBoolAuxH f i ![τ i, b] = b := fun i b ↦ by
    have hbij : Function.Bijective (sliceFirst f i (τ i)) :=
      restFirst_eq_sliceFirst f τ i ▸ hΦPerm _ hτPhi i
    simp [nonBoolAuxH, hbij]
  intro hTriv
  rcases isBoxTrivial_iff.mp hTriv with hdict | hbox
  · obtain ⟨s, ψ, _, hs⟩ := isDictatorType_iff.mp hdict
    cases s using Fin.cases with
    | zero =>
      obtain ⟨b₀, b₁, _, hb01, _, _⟩ := three_le_enatCard_iff_exists_three_ne.mp h3
      have h0 : ψ i₀ (τ i₀) = b₀ := (hs i₀ ![τ i₀, b₀]).symm.trans (hτRow i₀ b₀)
      have h1 : ψ i₀ (τ i₀) = b₁ := (hs i₀ ![τ i₀, b₁]).symm.trans (hτRow i₀ b₁)
      exact hb01 (h0.symm.trans h1)
    | succ s' =>
      rw [Fin.fin_one_eq_zero s'] at hs
      have hNotAllSurj : ∃ i, Set.range (restFirst f σ i) ≠ Set.univ := by
        by_contra hAll
        push Not at hAll
        exact hQ (Set.eq_univ_iff_forall.mpr fun y ↦
          (isUnaryBoxType_iff.mp hσBox) y fun i ↦ by rw [hAll i]; exact Set.mem_univ _)
      obtain ⟨i₁, hi₁⟩ := hNotAllSurj
      rw [Set.ne_univ_iff_exists_notMem] at hi₁
      obtain ⟨κ, hκ⟩ := hi₁
      have hNotBij : ¬ Function.Bijective (sliceFirst f i₁ (σ i₁)) := fun hbij ↦
        hκ (by
          rw [restFirst_eq_sliceFirst, range_eq_univ_of_bijective hbij]
          exact Set.mem_univ κ)
      have hσVal : nonBoolAuxH f i₁ ![σ i₁, κ] = sliceFirst f i₁ (σ i₁) κ := by
        simp [nonBoolAuxH, sliceFirst, hNotBij]
      have hEq : sliceFirst f i₁ (σ i₁) κ = κ :=
        hσVal.symm.trans ((hs i₁ ![σ i₁, κ]).trans ((hs i₁ ![τ i₁, κ]).symm.trans (hτRow i₁ κ)))
      exact hκ (by rw [restFirst_eq_sliceFirst]; exact ⟨κ, hEq⟩)
  · exact hQ (Set.eq_univ_iff_forall.mpr fun y ↦
      (isBoxType_iff.mp hbox) y fun i ↦ ⟨![τ i, y i], hτRow i (y i)⟩)

private theorem nonBoolAuxH_closure {ι : Type*} {S : ι → Type*}
    {Φ : Set (∀ i, S i → S i)} {P Q : Set (∀ i, S i)}
    (hPQ : P ⊆ Q) (hΦPerm : ∀ φ ∈ Φ, ∀ i, Function.Bijective (φ i))
    (h1 : IsBoxTrivialFor Φ P Q 1)
    {f : ∀ i, (Fin 2 → S i) → S i} (hf : IsPolymorphism P Q f) {τ : ∀ i, S i}
    (hτPhi : restFirst f τ ∈ Φ) {y : ∀ i, S i}
    (hRestY : restSecond (nonBoolAuxH f) y ∈ Φ)
    {z : ∀ i, S i} (hzP : z ∈ P) (hzy : z ≠ y)
    {w : ∀ i, S i} (hw : ∀ i, z i ≠ y i → w i ≠ y i) :
    w ∈ Q := by
  classical
  have hτRow : ∀ i b, nonBoolAuxH f i ![τ i, b] = b := fun i b ↦ by
    have hbij : Function.Bijective (sliceFirst f i (τ i)) :=
      restFirst_eq_sliceFirst f τ i ▸ hΦPerm _ hτPhi i
    simp [nonBoolAuxH, hbij]
  have hBijImp : ∀ i a, Function.Bijective (sliceFirst f i a) → a = τ i := by
    intro i a hbij
    have hEq : restSecond (nonBoolAuxH f) y i a = restSecond (nonBoolAuxH f) y i (τ i) := by
      rw [restSecond_apply, restSecond_apply, hτRow i (y i)]
      simp [nonBoolAuxH, hbij]
    exact (hΦPerm _ hRestY i).injective hEq
  let η : ∀ i, S i → S i := fun i a ↦ if a = τ i then z i else restSecond (nonBoolAuxH f) y i a
  have hηPoly : IsUnaryPolymorphism P Q η := by
    rw [isUnaryPolymorphism_iff]
    intro x hx
    by_cases hxτ : x = τ
    · have heq : (fun i ↦ η i (x i)) = z := by
        ext i
        simp [η, congrFun hxτ i]
      rw [heq]
      exact hPQ hzP
    · have hxNotPhi : restFirst f x ∉ Φ := fun hxPhi ↦
        hxτ (funext fun i ↦ hBijImp i (x i) (restFirst_eq_sliceFirst f x i ▸ hΦPerm _ hxPhi i))
      have hxBox : IsUnaryBoxType Q (restFirst f x) :=
        (isBoxTrivialFor_one_iff.mp h1 (restFirst f x) (hf.restFirst hx)).resolve_left hxNotPhi
      refine (isUnaryBoxType_iff.mp hxBox) _ fun i ↦ ?_
      by_cases hxi : x i = τ i
      · rw [restFirst_eq_sliceFirst, hxi,
          range_eq_univ_of_bijective (restFirst_eq_sliceFirst f τ i ▸ hΦPerm _ hτPhi i)]
        exact Set.mem_univ _
      · have hNotBij : ¬ Function.Bijective (sliceFirst f i (x i)) :=
          fun hbij ↦ hxi (hBijImp i (x i) hbij)
        exact ⟨y i, by simp [η, hxi, restSecond_apply, restFirst_apply, nonBoolAuxH, hNotBij]⟩
  rcases isBoxTrivialFor_one_iff.mp h1 η hηPoly with hηPhi | hηBox
  · exfalso
    obtain ⟨j, hzj⟩ : ∃ j, z j ≠ y j := by
      by_contra hAll
      push Not at hAll
      exact hzy (funext hAll)
    let rBij := Equiv.ofBijective (restSecond (nonBoolAuxH f) y j) (hΦPerm _ hRestY j)
    let a' : S j := rBij.symm (z j)
    have ha'τ : a' ≠ τ j := by
      intro hEq
      have h1' : rBij a' = z j := rBij.apply_symm_apply (z j)
      rw [hEq] at h1'
      have h2' : rBij (τ j) = y j := by
        simpa only [rBij, Equiv.ofBijective_apply, restSecond_apply] using hτRow j (y j)
      exact hzj (h1'.symm.trans h2')
    have hEqVal : η j (τ j) = η j a' := by
      have h1' : η j (τ j) = z j := by simp [η]
      have h2' : η j a' = z j := by
        simp only [η, ha'τ, ↓reduceIte]
        exact rBij.apply_symm_apply (z j)
      exact h1'.trans h2'.symm
    exact not_bijective_of_eq_of_ne ha'τ.symm hEqVal (hΦPerm η hηPhi j)
  · refine (isUnaryBoxType_iff.mp hηBox) w fun i ↦ ?_
    let rBij := Equiv.ofBijective (restSecond (nonBoolAuxH f) y i) (hΦPerm _ hRestY i)
    by_cases hzi : z i = y i
    · obtain ⟨a, ha⟩ := rBij.surjective (w i)
      by_cases haτ : a = τ i
      · refine ⟨τ i, ?_⟩
        have hwy : w i = y i := by
          rw [← ha, haτ]
          simpa only [rBij, Equiv.ofBijective_apply, restSecond_apply] using hτRow i (y i)
        simp [η, hzi, hwy]
      · exact ⟨a, by simp only [η, haτ, ↓reduceIte]; exact ha⟩
    · have hwy : w i ≠ y i := hw i hzi
      obtain ⟨a, ha⟩ := rBij.surjective (w i)
      have haτ : a ≠ τ i := by
        intro hEq
        rw [← ha, hEq] at hwy
        exact hwy (by
          simpa only [rBij, Equiv.ofBijective_apply, restSecond_apply] using hτRow i (y i))
      exact ⟨a, by simp only [η, haτ, ↓reduceIte]; exact ha⟩

/-- Mixed dictator/box row case when at least one coordinate alphabet has cardinality `≥ 3`: if
`f` is a binary polymorphism such that `restFirst f σ` is of box type and `restFirst f τ ∈ Φ` for
some `σ` and `τ`, then either `f` is of box type or `Q` has a unit witness obstruction. -/
theorem isBoxType_or_unitWitness_of_some_non_boolean {ι : Type*} {S : ι → Type*}
    {Φ : Set (∀ i, S i → S i)} {P Q : Set (∀ i, S i)}
    (hPQ : P ⊆ Q) (hQ : Q ≠ Set.univ)
    (hΦPerm : ∀ φ ∈ Φ, ∀ i, Function.Bijective (φ i))
    (hS : ∀ i, 2 ≤ ENat.card (S i)) (hP : HasFullProjections P)
    (hSync : IsSynchronous Φ) (h1 : IsBoxTrivialFor Φ P Q 1)
    {f : ∀ i, (Fin 2 → S i) → S i} (hf : IsPolymorphism P Q f)
    {σ τ : ∀ i, S i}
    (hσBox : IsUnaryBoxType Q (restFirst f σ)) (hτPhi : restFirst f τ ∈ Φ)
    {i₀ : ι} (h3 : 3 ≤ ENat.card (S i₀)) :
    IsBoxType Q f ∨ HasUnitWitnessObstruction Q := by
  classical
  by_cases hbox : IsBoxType Q f
  · exact Or.inl hbox
  · by_cases hUnit : HasUnitWitnessObstruction Q
    · exact Or.inr hUnit
    · exfalso
      rw [isBoxType_iff] at hbox
      push Not at hbox
      obtain ⟨ω, _, hωQ⟩ := hbox
      have hhPoly := nonBoolAuxH_isPolymorphism hPQ hΦPerm h1 hf
      have hhNotTriv := nonBoolAuxH_not_isBoxTrivial hQ hΦPerm hσBox hτPhi h3
      have hNotAllBox : ¬ ∀ y ∈ P, IsUnaryBoxType Q (restSecond (nonBoolAuxH f) y) := by
        intro hAll
        rcases isBoxTrivial_or_unitWitness_of_all_box_restSecond
          hPQ hQ hΦPerm hS hP hSync h1 hhPoly hAll with hTriv | hObs
        · exact hhNotTriv hTriv
        · exact hUnit hObs
      push Not at hNotAllBox
      obtain ⟨y, hyP, hyNotBox⟩ := hNotAllBox
      have hRestY : restSecond (nonBoolAuxH f) y ∈ Φ :=
        (isBoxTrivialFor_one_iff.mp h1 _ (hhPoly.restSecond hyP)).resolve_right hyNotBox
      let κ : ∀ i, S i := fun i ↦
        (@exists_pair_ne _ (two_le_enatCard_iff_nontrivial.mp (hS i))).choose
      let κ' : ∀ i, S i := fun i ↦
        (@exists_pair_ne _ (two_le_enatCard_iff_nontrivial.mp (hS i))).choose_spec.choose
      have hκNe : ∀ i, κ i ≠ κ' i := fun i ↦
        (@exists_pair_ne _ (two_le_enatCard_iff_nontrivial.mp (hS i))).choose_spec.choose_spec
      let otherVal : ∀ i, S i := fun i ↦ if κ i = ω i then κ' i else κ i
      have hotherValNe : ∀ i, otherVal i ≠ ω i := fun i ↦ by
        dsimp only [otherVal]
        split_ifs with h
        · exact h ▸ (hκNe i).symm
        · exact h
      let χ : ∀ i, S i → S i := fun i a ↦
        if a = y i then y i else if y i ≠ ω i then ω i else otherVal i
      have hχPoly : IsUnaryPolymorphism P Q χ := by
        rw [isUnaryPolymorphism_iff]
        intro z hz
        by_cases hzy : z = y
        · have heq : (fun i ↦ χ i (z i)) = y := by
            ext i
            simp [χ, congrFun hzy i]
          rw [heq]
          exact hPQ hyP
        · refine nonBoolAuxH_closure hPQ hΦPerm h1 hf hτPhi hRestY hz hzy fun i hzi ↦ ?_
          simp only [χ, hzi, ↓reduceIte]
          split_ifs with hyω
          · exact hyω.symm
          · rw [not_not] at hyω
            rw [hyω]
            exact hotherValNe i
      rcases isBoxTrivialFor_one_iff.mp h1 χ hχPoly with hχPhi | hχBox
      · obtain ⟨a, b, c, hab, hac, hbc⟩ := three_le_enatCard_iff_exists_three_ne.mp h3
        obtain ⟨u, v, huv, huy, hvy⟩ : ∃ u v : S i₀, u ≠ v ∧ u ≠ y i₀ ∧ v ≠ y i₀ := by
          by_cases ha : a = y i₀
          · exact ⟨b, c, hbc, ha ▸ hab.symm, ha ▸ hac.symm⟩
          · by_cases hb : b = y i₀
            · exact ⟨a, c, hac, ha, hb ▸ hbc.symm⟩
            · exact ⟨a, b, hab, ha, hb⟩
        have hEq : χ i₀ u = χ i₀ v := by simp [χ, huy, hvy]
        exact not_bijective_of_eq_of_ne huv hEq (hΦPerm χ hχPhi i₀)
      · refine hωQ ((isUnaryBoxType_iff.mp hχBox) ω fun i ↦ ?_)
        by_cases hyω : y i = ω i
        · exact ⟨y i, by simp [χ, hyω]⟩
        · exact ⟨ω i, by simp [χ, Ne.symm hyω, hyω]⟩

/-! ### 2. Mixed Slice Case with All Boolean Alphabets -/

private def boolAuxH {ι : Type*} {S : ι → Type*}
    (f : ∀ i, (Fin 2 → S i) → S i) (i : ι) (u : Fin 2 → S i) : S i :=
  f i ![u 0, f i u]

private theorem boolAuxH_isPolymorphism {ι : Type*} {S : ι → Type*}
    {Φ : Set (∀ i, S i → S i)} {P Q : Set (∀ i, S i)}
    (hPQ : P ⊆ Q) (hΦPerm : ∀ φ ∈ Φ, ∀ i, Function.Bijective (φ i))
    (hBool : ∀ i, ENat.card (S i) = 2) (h1 : IsBoxTrivialFor Φ P Q 1)
    {f : ∀ i, (Fin 2 → S i) → S i} (hf : IsPolymorphism P Q f) :
    IsPolymorphism P Q (boolAuxH f) := by
  rw [isPolymorphism_iff]
  intro y hy
  rcases isBoxTrivialFor_one_iff.mp h1 (restFirst f (y 0)) (hf.restFirst (hy 0)) with hPhi | hBox
  · have heq : (fun i ↦ boolAuxH f i (fun s ↦ y s i)) = y 1 := by
      ext i
      have hbij : Function.Bijective (restFirst f (y 0) i) := hΦPerm _ hPhi i
      have hu : ![y 0 i, y 1 i] = fun s ↦ y s i :=
        funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
      have hinv := bijective_comp_self_of_enatCard_eq_two (hBool i) hbij (y 1 i)
      simpa only [boolAuxH, restFirst_apply, hu] using hinv
    rw [heq]
    exact hPQ (hy 1)
  · refine (isUnaryBoxType_iff.mp hBox) _ fun i ↦ ?_
    exact ⟨f i (fun s ↦ y s i), by simp [boolAuxH, restFirst_apply]⟩

private theorem boolAuxH_not_isBoxTrivial {ι : Type*} {S : ι → Type*}
    {Φ : Set (∀ i, S i → S i)} {Q : Set (∀ i, S i)}
    (hQ : Q ≠ Set.univ) (hΦPerm : ∀ φ ∈ Φ, ∀ i, Function.Bijective (φ i))
    (hBool : ∀ i, ENat.card (S i) = 2)
    {f : ∀ i, (Fin 2 → S i) → S i} (hfNotBox : ¬ IsBoxType Q f)
    {σ τ : ∀ i, S i} (hσBox : IsUnaryBoxType Q (restFirst f σ)) (hτPhi : restFirst f τ ∈ Φ) :
    ¬ IsBoxTrivial Φ Q (boolAuxH f) := by
  intro hTriv
  rcases isBoxTrivial_iff.mp hTriv with hdict | hbox
  · obtain ⟨s, ψ, _, hs⟩ := isDictatorType_iff.mp hdict
    have hτRow : ∀ i b, boolAuxH f i ![τ i, b] = b := fun i b ↦ by
      have hbij : Function.Bijective (restFirst f τ i) := hΦPerm _ hτPhi i
      have hinv := bijective_comp_self_of_enatCard_eq_two (hBool i) hbij b
      simpa only [boolAuxH, restFirst_apply, Matrix.cons_val_zero] using hinv
    cases s using Fin.cases with
    | zero =>
      have hNonempty : Nonempty ι := by
        by_contra hEmpty
        rw [not_nonempty_iff] at hEmpty
        exact hQ (Set.eq_univ_iff_forall.mpr fun y ↦
          (isUnaryBoxType_iff.mp hσBox) y fun i ↦ IsEmpty.elim hEmpty i)
      obtain ⟨i₀⟩ := hNonempty
      obtain ⟨a₀, _, _⟩ := @exists_pair_ne _
        (two_le_enatCard_iff_nontrivial.mp (by rw [hBool i₀]))
      let a₁ : S i₀ := otherElem (hBool i₀) a₀
      have h0 : ψ i₀ (τ i₀) = a₀ := (hs i₀ ![τ i₀, a₀]).symm.trans (hτRow i₀ a₀)
      have h1 : ψ i₀ (τ i₀) = a₁ := (hs i₀ ![τ i₀, a₁]).symm.trans (hτRow i₀ a₁)
      exact otherElem_ne (hBool i₀) a₀ (h1.symm.trans h0)
    | succ s' =>
      rw [Fin.fin_one_eq_zero s'] at hs
      have hNotAllSurj : ∃ i, Set.range (restFirst f σ i) ≠ Set.univ := by
        by_contra hAll
        push Not at hAll
        exact hQ (Set.eq_univ_iff_forall.mpr fun y ↦
          (isUnaryBoxType_iff.mp hσBox) y fun i ↦ by rw [hAll i]; exact Set.mem_univ _)
      obtain ⟨i₁, hi₁⟩ := hNotAllSurj
      rw [Set.ne_univ_iff_exists_notMem] at hi₁
      obtain ⟨κ, hκ⟩ := hi₁
      have hNotBij : ¬ Function.Bijective (restFirst f σ i₁) := fun hbij ↦
        hκ (by rw [range_eq_univ_of_bijective hbij]; exact Set.mem_univ κ)
      let c : S i₁ := restFirst f σ i₁ κ
      let cBar : S i₁ := otherElem (hBool i₁) c
      have hσcBar : restFirst f σ i₁ cBar = c :=
        const_of_not_bijective_of_enatCard_eq_two (hBool i₁) hNotBij cBar κ
      have hVal1 : boolAuxH f i₁ ![σ i₁, cBar] = c := by
        have h1' : f i₁ ![σ i₁, cBar] = c := by simpa only [restFirst_apply] using hσcBar
        have h2' : f i₁ ![σ i₁, c] = c := by
          simpa only [c, restFirst_apply] using
            const_of_not_bijective_of_enatCard_eq_two (hBool i₁) hNotBij c κ
        simpa [boolAuxH, h1'] using h2'
      have hVal2 : boolAuxH f i₁ ![σ i₁, cBar] = cBar :=
        (hs i₁ ![σ i₁, cBar]).trans ((hs i₁ ![τ i₁, cBar]).symm.trans (hτRow i₁ cBar))
      exact otherElem_ne (hBool i₁) c (hVal2.symm.trans hVal1)
  · apply hfNotBox
    rw [isBoxType_iff]
    intro y hy
    refine (isBoxType_iff.mp hbox) y fun i ↦ ?_
    obtain ⟨u, hu⟩ := hy i
    by_cases hbij : Function.Bijective (sliceFirst f i (u 0))
    · have hinv := bijective_comp_self_of_enatCard_eq_two (hBool i) hbij (y i)
      exact ⟨![u 0, y i], by simpa [boolAuxH, sliceFirst] using hinv⟩
    · refine ⟨![u 0, u 0], ?_⟩
      have hu' : sliceFirst f i (u 0) (u 1) = y i := by
        have hEq : ![u 0, u 1] = u := funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
        simpa only [sliceFirst, hEq] using hu
      have h1' : f i ![u 0, u 0] = y i :=
        (const_of_not_bijective_of_enatCard_eq_two (hBool i) hbij (u 0) (u 1)).trans hu'
      have h2' : f i ![u 0, y i] = y i :=
        (const_of_not_bijective_of_enatCard_eq_two (hBool i) hbij (y i) (u 1)).trans hu'
      simpa [boolAuxH, h1'] using h2'

/-- Mixed dictator/box row case when every coordinate alphabet has cardinality `2`: if `f` is a
binary polymorphism such that `restFirst f σ` is of box type and `restFirst f τ ∈ Φ` for some `σ`
and `τ`, then either `f` is `Φ`-box-trivial, or `Q` has a unit witness obstruction, or `(P, Q)`
has a generalized upset obstruction. -/
theorem isBoxTrivial_or_obstruction_of_all_boolean {ι : Type*} {S : ι → Type*}
    {Φ : Set (∀ i, S i → S i)} {P Q : Set (∀ i, S i)}
    (hPQ : P ⊆ Q) (hQ : Q ≠ Set.univ)
    (hΦPerm : ∀ φ ∈ Φ, ∀ i, Function.Bijective (φ i))
    (hBool : ∀ i, ENat.card (S i) = 2) (hP : HasFullProjections P)
    (hSync : IsSynchronous Φ) (h1 : IsBoxTrivialFor Φ P Q 1)
    {f : ∀ i, (Fin 2 → S i) → S i} (hf : IsPolymorphism P Q f)
    {σ τ : ∀ i, S i}
    (hσBox : IsUnaryBoxType Q (restFirst f σ)) (hτPhi : restFirst f τ ∈ Φ) :
    IsBoxTrivial Φ Q f ∨ HasUnitWitnessObstruction Q ∨ HasGenUpsetObstruction P Q := by
  classical
  by_cases hTriv : IsBoxTrivial Φ Q f
  · exact Or.inl hTriv
  · by_cases hUnit : HasUnitWitnessObstruction Q
    · exact Or.inr (Or.inl hUnit)
    · right
      right
      have hfNotBox : ¬ IsBoxType Q f := fun hBox ↦ hTriv (isBoxTrivial_iff.mpr (Or.inr hBox))
      have hS : ∀ i, 2 ≤ ENat.card (S i) := fun i ↦ by rw [hBool i]
      have hhPoly := boolAuxH_isPolymorphism hPQ hΦPerm hBool h1 hf
      have hhNotTriv := boolAuxH_not_isBoxTrivial hQ hΦPerm hBool hfNotBox hσBox hτPhi
      have hNotAllBox : ¬ ∀ y ∈ P, IsUnaryBoxType Q (restSecond (boolAuxH f) y) := by
        intro hAll
        rcases isBoxTrivial_or_unitWitness_of_all_box_restSecond
          hPQ hQ hΦPerm hS hP hSync h1 hhPoly hAll with hT | hObs
        · exact hhNotTriv hT
        · exact hUnit hObs
      push Not at hNotAllBox
      obtain ⟨y, hyP, hyNotBox⟩ := hNotAllBox
      have hRestY : restSecond (boolAuxH f) y ∈ Φ :=
        (isBoxTrivialFor_one_iff.mp h1 _ (hhPoly.restSecond hyP)).resolve_right hyNotBox
      have hτRow : ∀ i b, boolAuxH f i ![τ i, b] = b := fun i b ↦ by
        have hbij : Function.Bijective (restFirst f τ i) := hΦPerm _ hτPhi i
        have hinv := bijective_comp_self_of_enatCard_eq_two (hBool i) hbij b
        simpa only [boolAuxH, restFirst_apply, Matrix.cons_val_zero] using hinv
      have hBijImp : ∀ i a, Function.Bijective (sliceFirst (boolAuxH f) i a) → a = τ i := by
        intro i a hbij
        by_cases hfa : Function.Bijective (sliceFirst f i a)
        · have hEq : restSecond (boolAuxH f) y i a = restSecond (boolAuxH f) y i (τ i) := by
            rw [restSecond_apply, restSecond_apply, hτRow i (y i)]
            simpa only [boolAuxH, sliceFirst, Matrix.cons_val_zero] using
              bijective_comp_self_of_enatCard_eq_two (hBool i) hfa (y i)
          exact (hΦPerm _ hRestY i).injective hEq
        · exfalso
          have h1' := const_of_not_bijective_of_enatCard_eq_two (hBool i) hfa
            (sliceFirst f i a (y i)) (sliceFirst f i a (otherElem (hBool i) (y i)))
          have hEq : sliceFirst (boolAuxH f) i a (y i) =
              sliceFirst (boolAuxH f) i a (otherElem (hBool i) (y i)) := by
            simpa only [sliceFirst, boolAuxH, Matrix.cons_val_zero] using h1'
          exact otherElem_ne (hBool i) (y i) (hbij.injective hEq.symm)
      have hComplVal : ∀ i, boolAuxH f i ![otherElem (hBool i) (τ i), y i] =
          otherElem (hBool i) (y i) := by
        intro i
        refine (eq_otherElem_iff_ne (hBool i)).mpr fun hEq ↦ ?_
        have hEq' : restSecond (boolAuxH f) y i (otherElem (hBool i) (τ i)) =
            restSecond (boolAuxH f) y i (τ i) := by
          simp [restSecond_apply, hEq, hτRow i (y i)]
        exact otherElem_ne (hBool i) (τ i) ((hΦPerm _ hRestY i).injective hEq')
      have hOtherConst : ∀ i b, boolAuxH f i ![otherElem (hBool i) (τ i), b] =
          otherElem (hBool i) (y i) := by
        intro i b
        have hNotBij :
            ¬ Function.Bijective (sliceFirst (boolAuxH f) i (otherElem (hBool i) (τ i))) :=
          fun hbij ↦ otherElem_ne (hBool i) (τ i) (hBijImp i _ hbij)
        exact (const_of_not_bijective_of_enatCard_eq_two (hBool i) hNotBij b (y i)).trans
          (hComplVal i)
      let yBar : ∀ i, S i := fun i ↦ otherElem (hBool i) (y i)
      refine hasGenUpsetObstruction_iff_compl.mpr ⟨hBool, y, hyP, yBar,
        fun i ↦ otherElem_ne (hBool i) (y i), fun x hxQ hxy I w hwI hwnI ↦ ?_⟩
      obtain ⟨i₀, hi₀⟩ : ∃ i, x i ≠ y i := by
        by_contra hAll
        push Not at hAll
        exact hxy (funext hAll)
      have hxi₀ : x i₀ = yBar i₀ := (eq_otherElem_iff_ne (hBool i₀)).mpr hi₀
      let η : ∀ i, S i → S i := fun i a ↦ if a = τ i then x i else yBar i
      have hηPoly : IsUnaryPolymorphism P Q η := by
        rw [isUnaryPolymorphism_iff]
        intro z hz
        by_cases hzτ : z = τ
        · have heq : (fun i ↦ η i (z i)) = x := by
            ext i
            simp [η, congrFun hzτ i]
          rw [heq]
          exact hxQ
        · have hzNotPhi : restFirst (boolAuxH f) z ∉ Φ := fun hzPhi ↦
            hzτ (funext fun i ↦
              hBijImp i (z i) (restFirst_eq_sliceFirst (boolAuxH f) z i ▸ hΦPerm _ hzPhi i))
          have hzBox : IsUnaryBoxType Q (restFirst (boolAuxH f) z) :=
            (isBoxTrivialFor_one_iff.mp h1 _ (hhPoly.restFirst hz)).resolve_left hzNotPhi
          refine (isUnaryBoxType_iff.mp hzBox) _ fun i ↦ ?_
          by_cases hzi : z i = τ i
          · rw [restFirst_eq_sliceFirst, hzi]
            exact ⟨x i, by simpa [η, hzi, sliceFirst] using hτRow i (x i)⟩
          · have hziBar : z i = otherElem (hBool i) (τ i) :=
              (eq_otherElem_iff_ne (hBool i)).mpr hzi
            exact ⟨y i, by simp [η, restFirst_apply, hziBar, hOtherConst i (y i), yBar]⟩
      rcases isBoxTrivialFor_one_iff.mp h1 η hηPoly with hηPhi | hηBox
      · exfalso
        have hne : τ i₀ ≠ otherElem (hBool i₀) (τ i₀) := (otherElem_ne (hBool i₀) (τ i₀)).symm
        have hEq : η i₀ (τ i₀) = η i₀ (otherElem (hBool i₀) (τ i₀)) := by
          simp [η, hxi₀, otherElem_ne (hBool i₀) (τ i₀)]
        exact not_bijective_of_eq_of_ne hne hEq (hΦPerm η hηPhi i₀)
      · refine (isUnaryBoxType_iff.mp hηBox) w fun i ↦ ?_
        by_cases hi : i ∈ I
        · exact ⟨otherElem (hBool i) (τ i),
            by simp [η, otherElem_ne (hBool i) (τ i), hwI i hi, yBar]⟩
        · exact ⟨τ i, by simp [η, hwnI i hi]⟩

/-! ### 3. Main Unary Reduction Theorem -/

/-- For a promise relation pair `P ⊆ Q` with `Q ≠ Set.univ`, `2 ≤ ENat.card (S i)` for all `i`,
full projections on `P`, and a synchronous family `Φ` of coordinatewise permutations, `(P, Q)` is
`Φ`-box-trivial for all arities `n` if and only if it is `Φ`-box-trivial for arity `1` and has
neither a unit witness obstruction nor a generalized upset obstruction. -/
theorem isBoxTrivialFor_forall_iff_one_and_no_obstruction {ι : Type*} {S : ι → Type*}
    {Φ : Set (∀ i, S i → S i)} {P Q : Set (∀ i, S i)}
    (hPQ : P ⊆ Q) (hQ : Q ≠ Set.univ)
    (hΦPerm : ∀ φ ∈ Φ, ∀ i, Function.Bijective (φ i))
    (hS : ∀ i, 2 ≤ ENat.card (S i)) (hP : HasFullProjections P)
    (hSync : IsSynchronous Φ) :
    (∀ n, IsBoxTrivialFor Φ P Q n) ↔
      IsBoxTrivialFor Φ P Q 1 ∧ ¬ HasUnitWitnessObstruction Q ∧ ¬ HasGenUpsetObstruction P Q := by
  refine ⟨fun hAll ↦ ⟨hAll 1,
      fun hUnit ↦ not_isBoxTrivialFor_two_of_unitWitness hPQ hQ hΦPerm hUnit (hAll 2),
      fun hUpset ↦ not_isBoxTrivialFor_two_of_genUpset hPQ hQ hUpset (hAll 2)⟩, ?_⟩
  rintro ⟨h1, hNoUnit, hNoUpset⟩
  rw [isBoxTrivialFor_forall_iff_two hS hP, isBoxTrivialFor_iff]
  intro f hf
  by_cases hAllFirstBox : ∀ σ ∈ P, IsUnaryBoxType Q (restFirst f σ)
  · exact (isBoxTrivial_or_unitWitness_of_all_box_restFirst
      hPQ hQ hΦPerm hS hP hSync h1 hf hAllFirstBox).resolve_right hNoUnit
  · by_cases hAllSecondBox : ∀ σ ∈ P, IsUnaryBoxType Q (restSecond f σ)
    · exact (isBoxTrivial_or_unitWitness_of_all_box_restSecond
        hPQ hQ hΦPerm hS hP hSync h1 hf hAllSecondBox).resolve_right hNoUnit
    · push Not at hAllFirstBox hAllSecondBox
      obtain ⟨σ, hσP, hσNotBox⟩ := hAllFirstBox
      obtain ⟨τ, hτP, hτNotBox⟩ := hAllSecondBox
      have hNonempty : Nonempty ι := by
        by_contra hEmpty
        rw [not_nonempty_iff] at hEmpty
        exact hQ (Set.eq_univ_iff_forall.mpr fun z ↦
          (funext fun i ↦ IsEmpty.elim hEmpty i : z = σ) ▸ hPQ hσP)
      have hσPhi : restFirst f σ ∈ Φ :=
        (isBoxTrivialFor_one_iff.mp h1 _ (hf.restFirst hσP)).resolve_right hσNotBox
      have hτPhi : restSecond f τ ∈ Φ :=
        (isBoxTrivialFor_one_iff.mp h1 _ (hf.restSecond hτP)).resolve_right hτNotBox
      by_cases hAllFirstDict : ∀ x ∈ P, restFirst f x ∈ Φ
      · by_cases hAllSecondDict : ∀ x ∈ P, restSecond f x ∈ Φ
        · exact absurd (@hasGenUpsetObstruction_of_all_dictator ι S Φ P Q hNonempty
            hPQ hQ hΦPerm hS hP hSync h1 f hAllFirstDict hAllSecondDict) hNoUpset
        · push Not at hAllSecondDict
          obtain ⟨u, huP, huNotPhi⟩ := hAllSecondDict
          have huBox : IsUnaryBoxType Q (restSecond f u) :=
            (isBoxTrivialFor_one_iff.mp h1 _ (hf.restSecond huP)).resolve_left huNotPhi
          have hf' : IsPolymorphism P Q (swapBinary f) := isPolymorphism_swapBinary_iff.mpr hf
          have huBox' : IsUnaryBoxType Q (restFirst (swapBinary f) u) := by
            simpa only [restFirst_swapBinary] using huBox
          have hτPhi' : restFirst (swapBinary f) τ ∈ Φ := by
            simpa only [restFirst_swapBinary] using hτPhi
          by_cases hSome3 : ∃ i₀, 3 ≤ ENat.card (S i₀)
          · obtain ⟨i₀, hi₀⟩ := hSome3
            have hBox' := (isBoxType_or_unitWitness_of_some_non_boolean
              hPQ hQ hΦPerm hS hP hSync h1 hf' huBox' hτPhi' hi₀).resolve_right hNoUnit
            exact isBoxTrivial_swapBinary_iff.mp (isBoxTrivial_iff.mpr (Or.inr hBox'))
          · push Not at hSome3
            have hBool : ∀ i, ENat.card (S i) = 2 := fun i ↦ by
              have h2 := hS i
              have hlt := hSome3 i
              cases hc : ENat.card (S i) with
              | top => rw [hc] at hlt; simp at hlt
              | coe n => rw [hc] at h2 hlt; norm_cast at h2 hlt ⊢; omega
            have hTriv' := (isBoxTrivial_or_obstruction_of_all_boolean
              hPQ hQ hΦPerm hBool hP hSync h1 hf' huBox' hτPhi').resolve_right
              (fun hObs ↦ hObs.elim hNoUnit hNoUpset)
            exact isBoxTrivial_swapBinary_iff.mp hTriv'
      · push Not at hAllFirstDict
        obtain ⟨u, huP, huNotPhi⟩ := hAllFirstDict
        have huBox : IsUnaryBoxType Q (restFirst f u) :=
          (isBoxTrivialFor_one_iff.mp h1 _ (hf.restFirst huP)).resolve_left huNotPhi
        by_cases hSome3 : ∃ i₀, 3 ≤ ENat.card (S i₀)
        · obtain ⟨i₀, hi₀⟩ := hSome3
          have hBox := (isBoxType_or_unitWitness_of_some_non_boolean
            hPQ hQ hΦPerm hS hP hSync h1 hf huBox hσPhi hi₀).resolve_right hNoUnit
          exact isBoxTrivial_iff.mpr (Or.inr hBox)
        · push Not at hSome3
          have hBool : ∀ i, ENat.card (S i) = 2 := fun i ↦ by
            have h2 := hS i
            have hlt := hSome3 i
            cases hc : ENat.card (S i) with
            | top => rw [hc] at hlt; simp at hlt
            | coe n => rw [hc] at h2 hlt; norm_cast at h2 hlt ⊢; omega
          exact (isBoxTrivial_or_obstruction_of_all_boolean
            hPQ hQ hΦPerm hBool hP hSync h1 hf huBox hσPhi).resolve_right
            (fun hObs ↦ hObs.elim hNoUnit hNoUpset)

/-- Obstruction-free specialization of `isBoxTrivialFor_forall_iff_one_and_no_obstruction`: if
every coordinate alphabet has cardinality `≥ 3`, then `(P, Q)` is `Φ`-box-trivial for all arities
`n` if and only if it is `Φ`-box-trivial for arity `1`. -/
theorem isBoxTrivialFor_forall_iff_one_of_three_le {ι : Type*} {S : ι → Type*}
    {Φ : Set (∀ i, S i → S i)} {P Q : Set (∀ i, S i)}
    (hPQ : P ⊆ Q) (hQ : Q ≠ Set.univ)
    (hΦPerm : ∀ φ ∈ Φ, ∀ i, Function.Bijective (φ i))
    (hS : ∀ i, 3 ≤ ENat.card (S i)) (hP : HasFullProjections P)
    (hSync : IsSynchronous Φ) :
    (∀ n, IsBoxTrivialFor Φ P Q n) ↔ IsBoxTrivialFor Φ P Q 1 := by
  have hS2 : ∀ i, 2 ≤ ENat.card (S i) := fun i ↦ le_trans (by decide) (hS i)
  rw [isBoxTrivialFor_forall_iff_one_and_no_obstruction hPQ hQ hΦPerm hS2 hP hSync]
  refine ⟨fun h ↦ h.1, fun h1 ↦ ⟨h1, ?_, ?_⟩⟩
  · rw [hasUnitWitnessObstruction_iff]
    rintro ⟨i, _, hcard, _⟩
    have h3 := hS i
    rw [hcard] at h3
    exact absurd h3 (by decide)
  · rw [hasGenUpsetObstruction_iff]
    rintro ⟨hcard, y, hyP, _⟩
    have hNonempty : Nonempty ι := by
      by_contra hEmpty
      rw [not_nonempty_iff] at hEmpty
      exact hQ (Set.eq_univ_iff_forall.mpr fun z ↦
        (funext fun i ↦ IsEmpty.elim hEmpty i : z = y) ▸ hPQ hyP)
    obtain ⟨i₀⟩ := hNonempty
    have h3 := hS i₀
    rw [hcard i₀] at h3
    exact absurd h3 (by decide)

end UnaryReduction

end Papers.arxiv_2607_27057

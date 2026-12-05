module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Italo J. Dejter, "List and total colorings
   of multiset permutation graphs", arXiv:2602.09965, https://arxiv.org/abs/2602.09965. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import Papers.arxiv_2602_09965.TotalColoring

/-!
# Unconditioned $k = 3$ Toroidal Cutout Theorem and $k = 4$ Three-Symbol Obstruction

Formalizes the exact boundary behavior of Corollary 14 (`\label{cutout}`, lines 277–288) of
Italo J. Dejter, *"List and total colorings of multiset permutation graphs"* (`arXiv:2602.09965v1`,
`te021026.tex`):

- **Unconditioned `k = 3` Corollary 14**: For $k = 3$ (`MultisetPerm 3 2`), any six pairwise
  distinct positions `z, d₁, c₁, c₂, c₃, d : Fin 6` with `v z = v c₁`, `v c₂ = v c₃`, and
  `v z ≠ v c₂` automatically satisfy `v d = v d₁`, `v d₁ ≠ v z`, and `v d₁ ≠ v c₂`
  (`three_symbol_of_fin_six_multisetPerm_three_two`), yielding the unconditioned toroidal cutout
  theorems `toroidalCutoutGraph_three_two_unconditioned` and
  `toroidalCutoutGraph_disjoint_adjacent_three_two_unconditioned` without extra symbol hypotheses.
- **Concrete `k = 4` necessity witness**: For $k \ge 4$, Corollary 14 requires `v` to restrict to
  three symbols on `{0, d₁, d₂, d₃, d₄, d₅}` (`v d = v d₁`). On `wordFourTwo 0 2 0 1 1 3 2 3`
  in $ST_4^2$, the Type-1 `6`-cycle `C(2, 3, 4)` lies in `toroidalCutoutGraph _ ⟨5, _⟩ {1,2,3,4}`,
  yet none of its color-`1` external neighbors belongs to `Σ_5^4` and stepping across color `5`
  does not yield `C'(1, 3, 4)` (`not_toroidalCutoutGraph_contains_typeOneCycle_four_two`).

## Main declarations

- `three_symbol_of_fin_six_multisetPerm_three_two`
- `toroidalCutoutGraph_three_two_unconditioned`
- `toroidalCutoutGraph_disjoint_adjacent_three_two_unconditioned`
- `wordFourTwo`
- `not_toroidalCutoutGraph_contains_typeOneCycle_four_two`
-/

public section

namespace Papers.arxiv_2602_09965

open SimpleGraph

/-! ### 1. Automatic Three-Symbol Property and Unconditioned Corollary 14 for $k = 3$ -/

section ToroidalCutoutThree

private lemma filter_eq_pair_of_ne {k ℓ : ℕ} (v : MultisetPerm k ℓ) (hℓ : ℓ = 2)
    {p q : Fin (k * ℓ)} (hpq : p ≠ q) {a : Fin k} (hp : v p = a) (hq : v q = a) :
    (Finset.univ.filter fun j : Fin (k * ℓ) ↦ v j = a) = {p, q} := by
  refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption⟩
  · rw [Finset.card_pair hpq, v.card_filter_coe_eq a, hℓ]

/-- In `MultisetPerm 3 2`, any six pairwise distinct positions `z, d₁, c₁, c₂, c₃, d : Fin 6`
satisfying `v z = v c₁`, `v c₂ = v c₃`, and `v z ≠ v c₂` automatically satisfy
`v d = v d₁ ∧ v d₁ ≠ v z ∧ v d₁ ≠ v c₂`. -/
theorem three_symbol_of_fin_six_multisetPerm_three_two (v : MultisetPerm 3 2)
    {z d₁ c₁ c₂ c₃ d : Fin (3 * 2)}
    (hzd₁ : z ≠ d₁) (hzc₁ : z ≠ c₁) (hzc₂ : z ≠ c₂) (hzc₃ : z ≠ c₃) (hzd : z ≠ d)
    (hd₁c₁ : d₁ ≠ c₁) (hd₁c₂ : d₁ ≠ c₂) (hd₁c₃ : d₁ ≠ c₃)
    (hc₁c₂ : c₁ ≠ c₂) (hc₁c₃ : c₁ ≠ c₃) (hc₁d : c₁ ≠ d)
    (hc₂c₃ : c₂ ≠ c₃) (hc₂d : c₂ ≠ d) (hc₃d : c₃ ≠ d)
    (hvzc₁ : v z = v c₁) (hvc₂₃ : v c₂ = v c₃) (hab : v z ≠ v c₂) :
    v d = v d₁ ∧ v d₁ ≠ v z ∧ v d₁ ≠ v c₂ := by
  have ha_set := filter_eq_pair_of_ne v rfl hzc₁ rfl hvzc₁.symm
  have hb_set := filter_eq_pair_of_ne v rfl hc₂c₃ rfl hvc₂₃.symm
  have hmem_a : ∀ x : Fin (3 * 2), v x = v z ↔ x = z ∨ x = c₁ := fun x ↦ by
    have h := Finset.ext_iff.mp ha_set x
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] using h
  have hmem_b : ∀ x : Fin (3 * 2), v x = v c₂ ↔ x = c₂ ∨ x = c₃ := fun x ↦ by
    have h := Finset.ext_iff.mp hb_set x
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] using h
  have hd₁a : v d₁ ≠ v z := fun h ↦ by
    rcases (hmem_a d₁).mp h with rfl | rfl <;> contradiction
  have hda : v d ≠ v z := fun h ↦ by
    rcases (hmem_a d).mp h with rfl | rfl <;> contradiction
  have hd₁b : v d₁ ≠ v c₂ := fun h ↦ by
    rcases (hmem_b d₁).mp h with rfl | rfl <;> contradiction
  have hdb : v d ≠ v c₂ := fun h ↦ by
    rcases (hmem_b d).mp h with rfl | rfl <;> contradiction
  have hfin3 : ∀ x y a b : Fin 3, a ≠ b → x ≠ a → x ≠ b → y ≠ a → y ≠ b → y = x := by
    intro x y a b hab hxa hxb hya hyb
    fin_cases a <;> fin_cases b <;> fin_cases x <;> fin_cases y <;> simp_all
  exact ⟨hfin3 (v d₁) (v d) (v z) (v c₂) hab hd₁a hd₁b hda hdb, hd₁a, hd₁b⟩

/-- Unconditioned Corollary 14 (`\label{cutout}`) for `k = 3`: every Type-1 `6`-cycle
$C(c_1, c_2, c_3)$ in $ST_3^2$ with `{c₁, c₂, c₃} ⊆ D` and leftover `d ∈ D \ {c₁, c₂, c₃}`
lies inside `toroidalCutoutGraph _ d₁ D`, sends six color-`d₁` edges inside
`toroidalCutoutGraph _ d₁ D`, and sends six color-`d` edges into `Σ_{d₁}^3`. -/
theorem toroidalCutoutGraph_three_two_unconditioned (v : MultisetPerm 3 2)
    {d₁ c₁ c₂ c₃ d : Fin (3 * 2)} {D : Finset (Fin (3 * 2))}
    (hd₁z : d₁ ≠ MultisetPerm.zeroFin (by decide) two_pos)
    (hc₁z : c₁ ≠ MultisetPerm.zeroFin (by decide) two_pos)
    (hc₂z : c₂ ≠ MultisetPerm.zeroFin (by decide) two_pos)
    (hc₃z : c₃ ≠ MultisetPerm.zeroFin (by decide) two_pos)
    (hdz : d ≠ MultisetPerm.zeroFin (by decide) two_pos)
    (hc₁₂ : c₁ ≠ c₂) (hc₁₃ : c₁ ≠ c₃) (hc₂₃ : c₂ ≠ c₃)
    (hd₁c₁ : d₁ ≠ c₁) (hd₁c₂ : d₁ ≠ c₂) (hd₁c₃ : d₁ ≠ c₃) (hd₁d : d₁ ≠ d)
    (hdc₁ : d ≠ c₁) (hdc₂ : d ≠ c₂) (hdc₃ : d ≠ c₃)
    (hc₁D : c₁ ∈ D) (hc₂D : c₂ ∈ D) (hc₃D : c₃ ∈ D)
    (hzc₁ : v (MultisetPerm.zeroFin (by decide) two_pos) = v c₁)
    (hc₂₃eq : v c₂ = v c₃)
    (hab : v (MultisetPerm.zeroFin (by decide) two_pos) ≠ v c₂) :
    let C := typeOneCycleEmb (by decide : 0 < 3) v hc₁z hc₂z hc₃z hc₁₂ hc₁₃ hc₂₃ hzc₁ hc₂₃eq hab
    (∀ r₁ r₂ : Fin 6, (cycleGraph 6).Adj r₁ r₂ →
      (toroidalCutoutGraph (by decide : 0 < 3) d₁ D).Adj (C r₁) (C r₂)) ∧
    (∀ r : Fin 6,
      (toroidalCutoutGraph (by decide : 0 < 3) d₁ D).Adj
        (C r) ((C r).swapZero (by decide) two_pos d₁)) ∧
    (∀ r : Fin 6,
      (starTranspositionGraph 3 2).Adj (C r) ((C r).swapZero (by decide) two_pos d) ∧
        (C r).swapZero (by decide) two_pos d ∈
          MultisetPerm.sigmaSet 3 (by decide) (d₁.cast (Nat.mul_comm 3 2))) := by
  obtain ⟨hvdd₁, hd₁a, hd₁b⟩ := three_symbol_of_fin_six_multisetPerm_three_two v
    hd₁z.symm hc₁z.symm hc₂z.symm hc₃z.symm hdz.symm
    hd₁c₁ hd₁c₂ hd₁c₃ hc₁₂ hc₁₃ hdc₁.symm hc₂₃ hdc₂.symm hdc₃.symm hzc₁ hc₂₃eq hab
  exact toroidalCutoutGraph_contains_typeOneCycle (by decide : 0 < 3) v
    hd₁z hc₁z hc₂z hc₃z hdz hc₁₂ hc₁₃ hc₂₃ hd₁c₁ hd₁c₂ hd₁c₃ hd₁d hdc₁ hdc₂ hdc₃
    hc₁D hc₂D hc₃D hzc₁ hc₂₃eq hab hvdd₁ hd₁a hd₁b

/-- Unconditioned Corollary 14 (`\label{cutout}`) adjacent-cycle disjointness for `k = 3`:
stepping across color `d₁` from `v` on `C(c₁, c₂, c₃)` reaches a vertex-disjoint Type-1 `6`-cycle
`C'(d, c₂, c₃)` inside `toroidalCutoutGraph _ d₁ D` at graph distance `1`. -/
theorem toroidalCutoutGraph_disjoint_adjacent_three_two_unconditioned (v : MultisetPerm 3 2)
    {d₁ c₁ c₂ c₃ d : Fin (3 * 2)} {D : Finset (Fin (3 * 2))}
    (hd₁z : d₁ ≠ MultisetPerm.zeroFin (by decide) two_pos)
    (hc₁z : c₁ ≠ MultisetPerm.zeroFin (by decide) two_pos)
    (hc₂z : c₂ ≠ MultisetPerm.zeroFin (by decide) two_pos)
    (hc₃z : c₃ ≠ MultisetPerm.zeroFin (by decide) two_pos)
    (hdz : d ≠ MultisetPerm.zeroFin (by decide) two_pos)
    (hc₁₂ : c₁ ≠ c₂) (hc₁₃ : c₁ ≠ c₃) (hc₂₃ : c₂ ≠ c₃)
    (hd₁c₁ : d₁ ≠ c₁) (hd₁c₂ : d₁ ≠ c₂) (hd₁c₃ : d₁ ≠ c₃) (hd₁d : d₁ ≠ d)
    (hdc₁ : d ≠ c₁) (hdc₂ : d ≠ c₂) (hdc₃ : d ≠ c₃)
    (hc₁D : c₁ ∈ D) (hc₂D : c₂ ∈ D) (hc₃D : c₃ ∈ D) (hdD : d ∈ D)
    (hzc₁ : v (MultisetPerm.zeroFin (by decide) two_pos) = v c₁)
    (hc₂₃eq : v c₂ = v c₃)
    (hab : v (MultisetPerm.zeroFin (by decide) two_pos) ≠ v c₂) :
    let hk : 0 < 3 := by decide
    let h3 := three_symbol_of_fin_six_multisetPerm_three_two v
      hd₁z.symm hc₁z.symm hc₂z.symm hc₃z.symm hdz.symm
      hd₁c₁ hd₁c₂ hd₁c₃ hc₁₂ hc₁₃ hdc₁.symm hc₂₃ hdc₂.symm hdc₃.symm hzc₁ hc₂₃eq hab
    let v' := v.swapZero hk two_pos d₁
    have hzd : v' (MultisetPerm.zeroFin hk two_pos) = v' d := by
      rw [MultisetPerm.swapZero_apply_zeroFin,
        MultisetPerm.swapZero_apply_of_ne hk two_pos v hdz hd₁d.symm, h3.1]
    have hc₂₃eq' : v' c₂ = v' c₃ := by
      rw [MultisetPerm.swapZero_apply_of_ne hk two_pos v hc₂z hd₁c₂.symm,
        MultisetPerm.swapZero_apply_of_ne hk two_pos v hc₃z hd₁c₃.symm, hc₂₃eq]
    have hab' : v' (MultisetPerm.zeroFin hk two_pos) ≠ v' c₂ := by
      rw [MultisetPerm.swapZero_apply_zeroFin,
        MultisetPerm.swapZero_apply_of_ne hk two_pos v hc₂z hd₁c₂.symm]
      exact h3.2.2
    let C := typeOneCycleEmb hk v hc₁z hc₂z hc₃z hc₁₂ hc₁₃ hc₂₃ hzc₁ hc₂₃eq hab
    let C' := typeOneCycleEmb hk v' hdz hc₂z hc₃z hdc₂ hdc₃ hc₂₃ hzd hc₂₃eq' hab'
    Disjoint (Set.range C) (Set.range C') ∧
      (∀ r₁ r₂ : Fin 6, (cycleGraph 6).Adj r₁ r₂ →
        (toroidalCutoutGraph hk d₁ D).Adj (C' r₁) (C' r₂)) ∧
      (toroidalCutoutGraph hk d₁ D).Adj (C 0) (C' 0) ∧
      (starTranspositionGraph 3 2).edist (C 0) (C' 0) = 1 := by
  intro hk h3
  exact toroidalCutoutGraph_disjoint_adjacent_typeOneCycles hk v
    hd₁z hc₁z hc₂z hc₃z hdz hc₁₂ hc₁₃ hc₂₃ hd₁c₁ hd₁c₂ hd₁c₃ hd₁d hdc₁ hdc₂ hdc₃
    hc₁D hc₂D hc₃D hdD hzc₁ hc₂₃eq hab h3.1 h3.2.1 h3.2.2

end ToroidalCutoutThree

/-! ### 2. Concrete $k = 4$ Necessity Witness for Three-Symbol Restriction -/

section ToroidalCutoutFourObstruction

/-- Construct a `2`-set permutation on `Fin 4` from eight explicit coordinates satisfying exact
count `2` per symbol. -/
@[expose] def wordFourTwo (a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ : Fin 4)
    (h : (Finset.univ.filter fun j : Fin (4 * 2) ↦
          ![a₀, a₁, a₂, a₃, a₄, a₅, a₆, a₇] j = 0).card = 2 ∧
        (Finset.univ.filter fun j : Fin (4 * 2) ↦
          ![a₀, a₁, a₂, a₃, a₄, a₅, a₆, a₇] j = 1).card = 2 ∧
        (Finset.univ.filter fun j : Fin (4 * 2) ↦
          ![a₀, a₁, a₂, a₃, a₄, a₅, a₆, a₇] j = 2).card = 2 ∧
        (Finset.univ.filter fun j : Fin (4 * 2) ↦
          ![a₀, a₁, a₂, a₃, a₄, a₅, a₆, a₇] j = 3).card = 2) :
    MultisetPerm 4 2 where
  toFun := ![a₀, a₁, a₂, a₃, a₄, a₅, a₆, a₇]
  card_filter_eq i := by
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2

/-- Concrete `k = 4` witness (`v = 02011323 : MultisetPerm 4 2`) showing why Corollary 14
(`\label{cutout}`) requires `v` to restrict to three symbols across `{0, d₁, d₂, d₃, d₄, d₅}`:
the Type-1 `6`-cycle `C = C(2, 3, 4)` lies inside `toroidalCutoutGraph _ ⟨5, _⟩ {1, 2, 3, 4}`,
yet `v 1 = 2 ≠ 3 = v 5`, so none of the six color-`1` external neighbors `(C r).swapZero 1` belongs
to `Σ_5^4` and stepping across color `5` does not yield a Type-1 cycle `C'(1, 3, 4)`. -/
theorem not_toroidalCutoutGraph_contains_typeOneCycle_four_two :
    let hk : 0 < 4 := by decide
    let v : MultisetPerm 4 2 :=
      wordFourTwo 0 2 0 1 1 3 2 3 ⟨by decide, by decide, by decide, by decide⟩
    let d₁ : Fin (4 * 2) := ⟨5, by decide⟩
    let c₁ : Fin (4 * 2) := ⟨2, by decide⟩
    let c₂ : Fin (4 * 2) := ⟨3, by decide⟩
    let c₃ : Fin (4 * 2) := ⟨4, by decide⟩
    let d : Fin (4 * 2) := ⟨1, by decide⟩
    let D : Finset (Fin (4 * 2)) :=
      {⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩}
    let C := typeOneCycleEmb hk v (c₁ := c₁) (c₂ := c₂) (c₃ := c₃)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    (∀ r₁ r₂ : Fin 6, (cycleGraph 6).Adj r₁ r₂ →
      (toroidalCutoutGraph hk d₁ D).Adj (C r₁) (C r₂)) ∧
    (∀ r : Fin 6,
      (C r).swapZero hk two_pos d ∉
        MultisetPerm.sigmaSet 4 hk (d₁.cast (Nat.mul_comm 4 2))) ∧
    (v.swapZero hk two_pos d₁) (MultisetPerm.zeroFin hk two_pos) ≠
      (v.swapZero hk two_pos d₁) d := by
  intro hk v d₁ c₁ c₂ c₃ d D C
  have hmem_swap : ∀ (u : MultisetPerm 4 2) (c' : Fin (4 * 2))
      (hc'z : c' ≠ MultisetPerm.zeroFin hk two_pos) (hd₁c' : d₁ ≠ c') (hc'D : c' ∈ D)
      (huz1 : u (MultisetPerm.zeroFin hk two_pos) ≠ u d₁)
      (huz2 : u (MultisetPerm.zeroFin hk two_pos) ≠ u c')
      (hu12 : u d₁ ≠ u c'),
      (toroidalCutoutGraph hk d₁ D).Adj u (u.swapZero hk two_pos c') := by
    intro u c' hc'z hd₁c' hc'D huz1 huz2 hu12
    let w := u.swapZero hk two_pos d₁
    have hwz : w (MultisetPerm.zeroFin hk two_pos) ≠ w d₁ := by
      rw [MultisetPerm.swapZero_apply_zeroFin, MultisetPerm.swapZero_apply_self]
      exact huz1.symm
    have hwc' : w (MultisetPerm.zeroFin hk two_pos) ≠ w c' := by
      rw [MultisetPerm.swapZero_apply_zeroFin,
        MultisetPerm.swapZero_apply_of_ne hk two_pos u hc'z hd₁c'.symm]
      exact hu12
    have hwd1c' : w d₁ ≠ w c' := by
      rw [MultisetPerm.swapZero_apply_self,
        MultisetPerm.swapZero_apply_of_ne hk two_pos u hc'z hd₁c'.symm]
      exact huz2
    have hw1 : typeTwoCycleEmb hk w (by decide) hc'z hd₁c' hwz hwc' hwd1c' 1 = u := by
      rw [typeTwoCycleEmb_apply, typeTwoCycleVertex_one]
      exact MultisetPerm.swapZero_swapZero hk two_pos u d₁
    have hw2 : typeTwoCycleEmb hk w (by decide) hc'z hd₁c' hwz hwc' hwd1c' 2 =
        u.swapZero hk two_pos c' := by
      rw [typeTwoCycleEmb_apply, typeTwoCycleVertex_two, typeTwoCycleVertex_one]
      change (w.swapZero hk two_pos d₁).swapZero hk two_pos c' = u.swapZero hk two_pos c'
      rw [MultisetPerm.swapZero_swapZero]
    exact ⟨w, c', by decide, hc'z, hd₁c', hwz, hwc', hwd1c', hc'D, 1, 2, by decide, hw1.symm,
      hw2.symm⟩
  let f := typeOneCycleVertex hk v c₁ c₂ c₃
  have hf0 : f 0 = v := typeOneCycleVertex_zero hk v c₁ c₂ c₃
  have hf1 : f 1 = v.swapZero hk two_pos c₃ := typeOneCycleVertex_one hk v c₁ c₂ c₃
  have hf2 : f 2 = (v.swapZero hk two_pos c₃).swapZero hk two_pos c₁ :=
    (typeOneCycleVertex_two hk v c₁ c₂ c₃).trans (congrArg (·.swapZero hk two_pos c₁) hf1)
  have hf3 : f 3 = ((v.swapZero hk two_pos c₃).swapZero hk two_pos c₁).swapZero hk two_pos c₂ :=
    (typeOneCycleVertex_three hk v c₁ c₂ c₃).trans (congrArg (·.swapZero hk two_pos c₂) hf2)
  have hf4 : f 4 =
      (((v.swapZero hk two_pos c₃).swapZero hk two_pos c₁).swapZero hk two_pos c₂).swapZero
        hk two_pos c₃ :=
    (typeOneCycleVertex_four hk v c₁ c₂ c₃).trans (congrArg (·.swapZero hk two_pos c₃) hf3)
  have hf5 : f 5 =
      ((((v.swapZero hk two_pos c₃).swapZero hk two_pos c₁).swapZero hk two_pos c₂).swapZero
        hk two_pos c₃).swapZero hk two_pos c₁ :=
    (typeOneCycleVertex_five hk v c₁ c₂ c₃).trans (congrArg (·.swapZero hk two_pos c₁) hf4)
  have hp0 := hmem_swap (f 0) c₃ (by decide) (by decide) (by decide)
    (by rw [hf0]; decide) (by rw [hf0]; decide) (by rw [hf0]; decide)
  have hp1 := hmem_swap (f 1) c₁ (by decide) (by decide) (by decide)
    (by rw [hf1]; decide) (by rw [hf1]; decide) (by rw [hf1]; decide)
  have hp2 := hmem_swap (f 2) c₂ (by decide) (by decide) (by decide)
    (by rw [hf2]; decide) (by rw [hf2]; decide) (by rw [hf2]; decide)
  have hp3 := hmem_swap (f 3) c₃ (by decide) (by decide) (by decide)
    (by rw [hf3]; decide) (by rw [hf3]; decide) (by rw [hf3]; decide)
  have hp4 := hmem_swap (f 4) c₁ (by decide) (by decide) (by decide)
    (by rw [hf4]; decide) (by rw [hf4]; decide) (by rw [hf4]; decide)
  have hp5 := hmem_swap (f 5) c₂ (by decide) (by decide) (by decide)
    (by rw [hf5]; decide) (by rw [hf5]; decide) (by rw [hf5]; decide)
  have h01 : (f 0).swapZero hk two_pos c₃ = f 1 := by rw [hf0, hf1]
  have he01 : (toroidalCutoutGraph hk d₁ D).Adj (f 0) (f 1) := by rwa [h01] at hp0
  have h12 : (f 1).swapZero hk two_pos c₁ = f 2 := by rw [hf1, hf2]
  have he12 : (toroidalCutoutGraph hk d₁ D).Adj (f 1) (f 2) := by rwa [h12] at hp1
  have h23 : (f 2).swapZero hk two_pos c₂ = f 3 := by rw [hf2, hf3]
  have he23 : (toroidalCutoutGraph hk d₁ D).Adj (f 2) (f 3) := by rwa [h23] at hp2
  have h34 : (f 3).swapZero hk two_pos c₃ = f 4 := by rw [hf3, hf4]
  have he34 : (toroidalCutoutGraph hk d₁ D).Adj (f 3) (f 4) := by rwa [h34] at hp3
  have h45 : (f 4).swapZero hk two_pos c₁ = f 5 := by rw [hf4, hf5]
  have he45 : (toroidalCutoutGraph hk d₁ D).Adj (f 4) (f 5) := by rwa [h45] at hp4
  have hwrap : (f 5).swapZero hk two_pos c₂ = f 0 := by rw [hf5, hf0]; decide
  have he50 : (toroidalCutoutGraph hk d₁ D).Adj (f 5) (f 0) := by rwa [hwrap] at hp5
  refine ⟨?_, ?_, ?_⟩
  · intro r₁ r₂ hradj
    rw [typeOneCycleEmb_apply, typeOneCycleEmb_apply]
    rcases (by decide +revert :
        r₁ = 0 ∨ r₁ = 1 ∨ r₁ = 2 ∨ r₁ = 3 ∨ r₁ = 4 ∨ r₁ = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases (by decide +revert :
        r₂ = 0 ∨ r₂ = 1 ∨ r₂ = 2 ∨ r₂ = 3 ∨ r₂ = 4 ∨ r₂ = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
      | exact absurd hradj (by decide)
      | exact he01 | exact he01.symm
      | exact he12 | exact he12.symm
      | exact he23 | exact he23.symm
      | exact he34 | exact he34.symm
      | exact he45 | exact he45.symm
      | exact he50 | exact he50.symm
  · intro r
    rw [typeOneCycleEmb_apply, MultisetPerm.mem_sigmaSet_iff]
    change ((f r).swapZero hk two_pos d) (MultisetPerm.zeroFin hk two_pos) ≠
      ((f r).swapZero hk two_pos d) d₁
    rcases (by decide +revert :
        r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hf0]; decide
    · rw [hf1]; decide
    · rw [hf2]; decide
    · rw [hf3]; decide
    · rw [hf4]; decide
    · rw [hf5]; decide
  · decide

end ToroidalCutoutFourObstruction

end Papers.arxiv_2602_09965

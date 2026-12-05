module

public import PaperLib.Algebra.Semiring.LimitVariety
public import Papers.arxiv_2610_23478.ZeroExtension

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruijing Wang, Mengya Yue, "Subvariety
   intervals and limit varieties of zero extensions of mirror-word semirings", arXiv:2610.23478,
   https://arxiv.org/abs/2610.23478. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Cyclic Separating Semirings `E_m ∈ V(R_3)` (§4.3)
Constructs finite additively idempotent semirings `CyclicSep m` (`E_m`, `m ≥ 2`) in `variety
R3Semiring` separating `cyclicAbsorbFinEq p hp` by `¬ m ∣ p`, proving `shaoGaoCyclic_exists`.
-/

public section

namespace Papers.arxiv_2610_23478

open FirstOrder FirstOrder.Language AddIdempSemiring CategoryTheory

/-! ### Word-Uniform Elements of `R3Semiring` -/

section R3Elements

private inductive WordTag : Type | a | b | c | ab | bc | abc deriving DecidableEq

private def WordTag.toWord : WordTag → FreeSemigroup (Fin 3)
  | .a => FreeSemigroup.of 0 | .b => FreeSemigroup.of 1 | .c => FreeSemigroup.of 2
  | .ab => FreeSemigroup.of 0 * FreeSemigroup.of 1
  | .bc => FreeSemigroup.of 1 * FreeSemigroup.of 2 | .abc => linearWord3
private lemma linearWord3_toList_eq : linearWord3.toList = ([0, 1, 2] : List (Fin 3)) := by
  rw [linearWord3_def]; rfl
private def WordTag.toList : WordTag → List (Fin 3)
  | .a => [0] | .b => [1] | .c => [2]
  | .ab => [0, 1] | .bc => [1, 2] | .abc => [0, 1, 2]
private lemma WordTag.toWord_toList (t : WordTag) : t.toWord.toList = t.toList := by
  cases t <;> first | exact linearWord3_toList_eq | rfl
private lemma WordTag.toWord_mem (t : WordTag) :
    t.toWord ∈ wordSubwords ({linearWord3} : Set (FreeSemigroup (Fin 3))) := by
  refine ⟨linearWord3, Set.mem_singleton _, ?_⟩
  rw [FreeSemigroup.isSubword_iff, linearWord3_toList_eq, t.toWord_toList]; cases t <;> decide
private lemma WordTag.toWord_injective : Function.Injective WordTag.toWord := fun t₁ t₂ h ↦ by
  have hl := congrArg FreeSemigroup.toList h; rw [t₁.toWord_toList, t₂.toWord_toList] at hl
  cases t₁ <;> cases t₂ <;> first | rfl | exact absurd hl (by decide)
private noncomputable def WordTag.toFlat (t : WordTag) : FlatLinear3 :=
  FlatWordSemiring.word t.toWord t.toWord_mem
private lemma WordTag.toFlat_ne_zero (t : WordTag) : t.toFlat ≠ 0 :=
  FlatWordSemiring.word_ne_zero t.toWord t.toWord_mem
private lemma WordTag.toFlat_injective : Function.Injective WordTag.toFlat := fun _ _ h ↦
  WordTag.toWord_injective (FlatWordSemiring.word_inj.mp h)
private def WordTag.mulTag : WordTag → WordTag → Option WordTag
  | .a, .b => some .ab | .a, .bc => some .abc | .b, .c => some .bc | .ab, .c => some .abc
  | _, _ => none
private lemma WordTag.toFlat_mul_toFlat (t₁ t₂ : WordTag) :
    t₁.toFlat * t₂.toFlat = match t₁.mulTag t₂ with | some t => t.toFlat | none => 0 := by
  cases hm : t₁.mulTag t₂ with
  | none =>
    refine FlatWordSemiring.mul_word_word_of_notMem _ _ fun ⟨w, hw, hsub⟩ ↦ ?_
    rw [Set.mem_singleton_iff] at hw; subst hw
    rw [FreeSemigroup.isSubword_iff, FreeSemigroup.toList_mul, linearWord3_toList_eq,
      t₁.toWord_toList, t₂.toWord_toList] at hsub
    cases t₁ <;> cases t₂ <;> simp only [WordTag.mulTag] at hm <;>
      first | exact absurd hm (by decide) | exact absurd hsub (by decide)
  | some t =>
    have hweq : t₁.toWord * t₂.toWord = t.toWord := FreeSemigroup.toList_injective (by
      cases t₁ <;> cases t₂ <;> simp only [WordTag.mulTag] at hm <;> cases hm <;>
        simp [WordTag.toWord_toList, WordTag.toList])
    exact (FlatWordSemiring.mul_word_word_of_mem _ _ (hweq ▸ t.toWord_mem)).trans
      (FlatWordSemiring.word_inj.mpr hweq)

private noncomputable abbrev r3QuotHom :
    @Hom addIdempSemiring (FlatLinear3 × D2) R3Semiring
      (@toStructure (FlatLinear3 × D2) instProd)
      (@Congruence.instStructureQuotient _ _ (@toStructure (FlatLinear3 × D2) instProd)
        (idealCongruence isIdealFilter_r3IdealSet)) :=
  @Congruence.quotMk _ _ (@toStructure (FlatLinear3 × D2) instProd)
    (idealCongruence isIdealFilter_r3IdealSet)
private noncomputable abbrev r3Mk (p : FlatLinear3 × D2) : R3Semiring := r3QuotHom p
private lemma r3Mk_eq_iff {a b : FlatLinear3 × D2} :
    r3Mk a = r3Mk b ↔ a = b ∨ (a.1 = 0 ∧ b.1 = 0) := by
  have h := @Congruence.quotMk_eq_iff _ _ (@toStructure (FlatLinear3 × D2) instProd)
    (idealCongruence isIdealFilter_r3IdealSet) (x := a) (y := b)
  simpa only [idealCongruence_rel, idealRel_iff, mem_r3IdealSet_iff] using h
private lemma r3Mk_surjective : Function.Surjective r3Mk :=
  @Congruence.quotMk_surjective _ _ (@toStructure (FlatLinear3 × D2) instProd)
    (idealCongruence isIdealFilter_r3IdealSet)
private lemma r3Mk_add (a b : FlatLinear3 × D2) : r3Mk (a + b) = r3Mk a + r3Mk b := by
  have h := HomClass.map_fun r3QuotHom addIdempAddFunc ![a, b]
  simpa only [CompatibleAddIdempSemiring.funMap_add, Function.comp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one] using h
private lemma r3Mk_mul (a b : FlatLinear3 × D2) : r3Mk (a * b) = r3Mk a * r3Mk b := by
  have h := HomClass.map_fun r3QuotHom addIdempMulFunc ![a, b]
  simpa only [CompatibleAddIdempSemiring.funMap_mul, Function.comp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one] using h
private noncomputable def r3Top : R3Semiring := r3Mk (0, D2.zero)
private noncomputable def r3El (t : WordTag) (d : D2) : R3Semiring := r3Mk (t.toFlat, d)
private lemma r3Mk_zero_eq (d : D2) : r3Mk (0, d) = r3Top := r3Mk_eq_iff.mpr (Or.inr ⟨rfl, rfl⟩)
private lemma r3El_ne_r3Top (t : WordTag) (d : D2) : r3El t d ≠ r3Top := fun h ↦
  (r3Mk_eq_iff.mp h).elim (fun h1 ↦ t.toFlat_ne_zero (congrArg Prod.fst h1))
    fun h1 ↦ t.toFlat_ne_zero h1.1
private lemma r3El_eq_iff {t₁ t₂ : WordTag} {d₁ d₂ : D2} :
    r3El t₁ d₁ = r3El t₂ d₂ ↔ t₁ = t₂ ∧ d₁ = d₂ := ⟨fun h ↦ (r3Mk_eq_iff.mp h).elim
  (fun h1 ↦ ⟨WordTag.toFlat_injective (congrArg Prod.fst h1), congrArg Prod.snd h1⟩)
  fun h1 ↦ (t₁.toFlat_ne_zero h1.1).elim, fun ⟨h1, h2⟩ ↦ by subst h1; subst h2; rfl⟩
private lemma r3Top_add (x : R3Semiring) : r3Top + x = r3Top := by
  obtain ⟨p, rfl⟩ := r3Mk_surjective x; rw [r3Top, ← r3Mk_add]
  refine r3Mk_eq_iff.mpr (Or.inr ⟨?_, rfl⟩); change (0 : FlatLinear3) + p.1 = 0
  rw [← FlatWordSemiring.flatZero_eq (Set.singleton_nonempty linearWord3), flatZero_add]
private lemma r3Top_mul (x : R3Semiring) : r3Top * x = r3Top := by
  obtain ⟨p, rfl⟩ := r3Mk_surjective x; rw [r3Top, ← r3Mk_mul]
  exact r3Mk_eq_iff.mpr (Or.inr ⟨zero_mul p.1, rfl⟩)
private lemma mul_r3Top (x : R3Semiring) : x * r3Top = r3Top := by
  obtain ⟨p, rfl⟩ := r3Mk_surjective x; rw [r3Top, ← r3Mk_mul]
  exact r3Mk_eq_iff.mpr (Or.inr ⟨mul_zero p.1, rfl⟩)
private lemma r3El_add_same (t : WordTag) (d₁ d₂ : D2) : r3El t d₁ + r3El t d₂ = r3El t (d₁ + d₂) :=
  by rw [r3El, r3El, ← r3Mk_add, Prod.mk_add_mk, add_self]; rfl
private lemma r3El_add_of_ne {t₁ t₂ : WordTag} (h : t₁ ≠ t₂) (d₁ d₂ : D2) :
    r3El t₁ d₁ + r3El t₂ d₂ = r3Top := by
  rw [r3El, r3El, ← r3Mk_add, Prod.mk_add_mk,
    FlatWordSemiring.add_eq_of_ne fun heq ↦ h (WordTag.toFlat_injective heq), r3Mk_zero_eq]
private lemma r3El_mul (t₁ t₂ : WordTag) (d₁ d₂ : D2) : r3El t₁ d₁ * r3El t₂ d₂ =
    match t₁.mulTag t₂ with | some t => r3El t (d₁ * d₂) | none => r3Top := by
  rw [r3El, r3El, ← r3Mk_mul, Prod.mk_mul_mk, WordTag.toFlat_mul_toFlat]
  cases h : t₁.mulTag t₂ <;> [exact r3Mk_zero_eq _; rfl]

end R3Elements

/-! ### Cyclic Subsemiring `CyclicSub m` and Quotient `CyclicSep m` -/

section CyclicConstruction

private def IsCyclicCoord (m : ℕ) (k : Fin m × Fin m × Fin 2) : Prop :=
  ¬ ((k.2.2 = 0 ∧ k.2.1 = k.1) ∨ (k.2.2 = 1 ∧ k.2.1.1 = (k.1.1 + 1) % m))
private abbrev CyclicCoord (m : ℕ) : Type := { k : Fin m × Fin m × Fin 2 // IsCyclicCoord m k }
private noncomputable def topFn (m : ℕ) : CyclicCoord m → R3Semiring := fun _ ↦ r3Top
private noncomputable def tagFn {m : ℕ} (t : WordTag) (p : CyclicCoord m → Prop) :
    CyclicCoord m → R3Semiring := by
  classical exact fun k ↦ r3El t (if p k then D2.one else D2.zero)
private lemma tagFn_pos {m : ℕ} {t : WordTag} {p : CyclicCoord m → Prop} {k : CyclicCoord m}
    (hp : p k) : tagFn t p k = r3El t D2.one := by
  dsimp only [tagFn]; split_ifs; rfl
private lemma tagFn_neg {m : ℕ} {t : WordTag} {p : CyclicCoord m → Prop} {k : CyclicCoord m}
    (hp : ¬ p k) : tagFn t p k = r3El t D2.zero := by
  dsimp only [tagFn]; split_ifs; rfl
private lemma tagFn_add_of_ne {m : ℕ} {t₁ t₂ : WordTag} (h : t₁ ≠ t₂)
    (p₁ p₂ : CyclicCoord m → Prop) : tagFn t₁ p₁ + tagFn t₂ p₂ = topFn m :=
  funext fun _ ↦ r3El_add_of_ne h _ _
private lemma tagFn_add_same {m : ℕ} (t : WordTag) (p₁ p₂ : CyclicCoord m → Prop) :
    tagFn t p₁ + tagFn t p₂ = tagFn t (fun k ↦ p₁ k ∨ p₂ k) := by
  classical
  funext k
  change r3El t _ + r3El t _ = r3El t _
  rw [r3El_add_same]
  congr 1
  by_cases h₁ : p₁ k <;> by_cases h₂ : p₂ k <;>
    simp only [h₁, h₂, ↓reduceIte, or_true, true_or, or_self] <;> decide
private lemma tagFn_mul {m : ℕ} (t₁ t₂ : WordTag) (p₁ p₂ : CyclicCoord m → Prop) :
    tagFn t₁ p₁ * tagFn t₂ p₂ = match t₁.mulTag t₂ with
      | some t => tagFn t (fun k ↦ p₁ k ∧ p₂ k) | none => topFn m := by
  classical
  cases hm : t₁.mulTag t₂ with
  | none => funext k; change r3El t₁ _ * r3El t₂ _ = r3Top; rw [r3El_mul, hm]
  | some t =>
    funext k; change r3El t₁ _ * r3El t₂ _ = r3El t _; rw [r3El_mul, hm]; dsimp only; congr 1
    by_cases h₁ : p₁ k <;> by_cases h₂ : p₂ k <;>
      simp only [h₁, h₂, ↓reduceIte, and_true, true_and, and_self] <;> decide
private lemma tagFn_triple_eq_top {m : ℕ} {t₁ t₂ t₃ : WordTag}
    (h : ¬ (t₁ = .a ∧ t₂ = .b ∧ t₃ = .c)) (p₁ p₂ p₃ : CyclicCoord m → Prop) :
    tagFn t₁ p₁ * tagFn t₂ p₂ * tagFn t₃ p₃ = topFn m := by
  rw [tagFn_mul]; cases hm : t₁.mulTag t₂ with
  | none => exact funext fun _ ↦ r3Top_mul _
  | some t =>
    have h3 : t.mulTag t₃ = none := by
      cases t₁ <;> cases t₂ <;> simp only [WordTag.mulTag] at hm <;> cases hm <;>
        cases t₃ <;> first | exact absurd ⟨rfl, rfl, rfl⟩ h | rfl
    rw [tagFn_mul, h3]

private def mapAB_C {m : ℕ} (P : Finset (Fin m × Fin m)) (U : Finset (Fin 2)) :
    Finset (Fin m × Fin m × Fin 2) := (P ×ˢ U).image fun x ↦ (x.1.1, x.1.2, x.2)
private def ValidTag (m : ℕ) : WordTag → (CyclicCoord m → Prop) → Prop
  | .a, p => ∃ S : Finset (Fin m), S.Nonempty ∧ p = (·.1.1 ∈ S)
  | .b, p => ∃ T : Finset (Fin m), T.Nonempty ∧ p = (·.1.2.1 ∈ T)
  | .c, p => ∃ U : Finset (Fin 2), U.Nonempty ∧ p = (·.1.2.2 ∈ U)
  | .ab, p => ∃ P : Finset (Fin m × Fin m), P.Nonempty ∧ p = fun k ↦ (k.1.1, k.1.2.1) ∈ P
  | .bc, p => ∃ Q : Finset (Fin m × Fin 2), Q.Nonempty ∧ p = (·.1.2 ∈ Q)
  | .abc, p => ∃ R : Finset (Fin m × Fin m × Fin 2), R.Nonempty ∧ p = (·.1 ∈ R)
private lemma validTag_union {m : ℕ} {t : WordTag} {p₁ p₂ : CyclicCoord m → Prop}
    (h₁ : ValidTag m t p₁) (h₂ : ValidTag m t p₂) : ValidTag m t (fun k ↦ p₁ k ∨ p₂ k) := by
  cases t <;> rcases h₁ with ⟨A, hA, rfl⟩ <;> rcases h₂ with ⟨B, hB, rfl⟩ <;>
    exact ⟨A ∪ B, hA.mono Finset.subset_union_left, funext fun _ ↦ propext Finset.mem_union.symm⟩
private lemma validTag_mul {m : ℕ} {t₁ t₂ t : WordTag} (hm : t₁.mulTag t₂ = some t)
    {p₁ p₂ : CyclicCoord m → Prop} (h₁ : ValidTag m t₁ p₁) (h₂ : ValidTag m t₂ p₂) :
    ValidTag m t (fun k ↦ p₁ k ∧ p₂ k) := by
  cases t₁ <;> cases t₂ <;> simp only [WordTag.mulTag] at hm <;> cases hm <;>
    rcases h₁ with ⟨A, hA, rfl⟩ <;> rcases h₂ with ⟨B, hB, rfl⟩
  · exact ⟨A ×ˢ B, hA.product hB, funext fun _ ↦ propext (by simp only [Finset.mem_product])⟩
  · exact ⟨A ×ˢ B, hA.product hB, funext fun _ ↦ propext (by simp only [Finset.mem_product])⟩
  · exact ⟨A ×ˢ B, hA.product hB, funext fun _ ↦ propext (by simp only [Finset.mem_product])⟩
  · refine ⟨mapAB_C A B, (hA.product hB).image _, funext fun k ↦ propext ?_⟩
    refine ⟨fun ⟨h1, h2⟩ ↦ Finset.mem_image.mpr ⟨((k.1.1, k.1.2.1), k.1.2.2),
      Finset.mem_product.mpr ⟨h1, h2⟩, rfl⟩, fun h ↦ ?_⟩
    rcases Finset.mem_image.mp h with ⟨⟨⟨r, s⟩, u⟩, hp, hq⟩
    rw [Finset.mem_product] at hp
    rcases Prod.mk.inj hq with ⟨hr, hq2⟩
    rcases Prod.mk.inj hq2 with ⟨hs, hu⟩
    dsimp only at hr hs hu
    dsimp only
    rw [← hr, ← hs, ← hu]
    exact hp

private def InCyclicSub (m : ℕ) (x : CyclicCoord m → R3Semiring) : Prop :=
  x = topFn m ∨ ∃ t p, ValidTag m t p ∧ x = tagFn t p
private lemma topFn_add {m : ℕ} (f : CyclicCoord m → R3Semiring) : topFn m + f = topFn m :=
  funext fun _ ↦ r3Top_add _
private lemma add_topFn {m : ℕ} (f : CyclicCoord m → R3Semiring) : f + topFn m = topFn m :=
  funext fun _ ↦ (add_comm _ _).trans (r3Top_add _)
private lemma topFn_mul {m : ℕ} (f : CyclicCoord m → R3Semiring) : topFn m * f = topFn m :=
  funext fun _ ↦ r3Top_mul _
private lemma mul_topFn {m : ℕ} (f : CyclicCoord m → R3Semiring) : f * topFn m = topFn m :=
  funext fun _ ↦ mul_r3Top _
private lemma inCyclicSub_add {m : ℕ} {x y : CyclicCoord m → R3Semiring}
    (hx : InCyclicSub m x) (hy : InCyclicSub m y) : InCyclicSub m (x + y) := by
  rcases hx with rfl | ⟨t₁, p₁, h₁, rfl⟩
  · exact Or.inl (topFn_add y)
  rcases hy with rfl | ⟨t₂, p₂, h₂, rfl⟩
  · exact Or.inl (add_topFn _)
  by_cases hne : t₁ = t₂
  · subst hne; exact Or.inr ⟨t₁, _, validTag_union h₁ h₂, tagFn_add_same t₁ p₁ p₂⟩
  · exact Or.inl (tagFn_add_of_ne hne p₁ p₂)
private lemma inCyclicSub_mul {m : ℕ} {x y : CyclicCoord m → R3Semiring}
    (hx : InCyclicSub m x) (hy : InCyclicSub m y) : InCyclicSub m (x * y) := by
  rcases hx with rfl | ⟨t₁, p₁, h₁, rfl⟩
  · exact Or.inl (topFn_mul y)
  rcases hy with rfl | ⟨t₂, p₂, h₂, rfl⟩
  · exact Or.inl (mul_topFn _)
  cases hm : t₁.mulTag t₂ with
  | none => exact Or.inl (by rw [tagFn_mul, hm])
  | some t => exact Or.inr ⟨t, _, validTag_mul hm h₁ h₂, by rw [tagFn_mul, hm]⟩

private abbrev CyclicSub (m : ℕ) : Type := { v : CyclicCoord m → R3Semiring // InCyclicSub m v }
private noncomputable instance instAddIdempSemiringCyclicSub (m : ℕ)
    : AddIdempSemiring (CyclicSub m) where
  add a b := ⟨a.1 + b.1, inCyclicSub_add a.2 b.2⟩
  mul a b := ⟨a.1 * b.1, inCyclicSub_mul a.2 b.2⟩
  add_assoc a b c := Subtype.ext (add_assoc a.1 b.1 c.1)
  add_comm a b := Subtype.ext (add_comm a.1 b.1)
  add_self a := Subtype.ext (add_self a.1)
  mul_assoc a b c := Subtype.ext (mul_assoc a.1 b.1 c.1)
  left_distrib a b c := Subtype.ext (left_distrib a.1 b.1 c.1)
  right_distrib a b c := Subtype.ext (right_distrib a.1 b.1 c.1)
private lemma cyclicSub_add {m : ℕ} (a b : CyclicSub m) : (a + b).1 = a.1 + b.1 := rfl
private lemma cyclicSub_mul {m : ℕ} (a b : CyclicSub m) : (a * b).1 = a.1 * b.1 := rfl
private noncomputable def subTop (m : ℕ) : CyclicSub m := ⟨topFn m, Or.inl rfl⟩
private noncomputable def subA {m : ℕ} (S : Finset (Fin m)) (hS : S.Nonempty) : CyclicSub m :=
  ⟨tagFn .a (·.1.1 ∈ S), Or.inr ⟨.a, _, ⟨S, hS, rfl⟩, rfl⟩⟩
private noncomputable def subB {m : ℕ} (T : Finset (Fin m)) (hT : T.Nonempty) : CyclicSub m :=
  ⟨tagFn .b (·.1.2.1 ∈ T), Or.inr ⟨.b, _, ⟨T, hT, rfl⟩, rfl⟩⟩
private noncomputable def subC {m : ℕ} (U : Finset (Fin 2)) (hU : U.Nonempty) : CyclicSub m :=
  ⟨tagFn .c (·.1.2.2 ∈ U), Or.inr ⟨.c, _, ⟨U, hU, rfl⟩, rfl⟩⟩
private noncomputable def subABC {m : ℕ} (R : Finset (Fin m × Fin m × Fin 2))
    (hR : R.Nonempty) : CyclicSub m := ⟨tagFn .abc (·.1 ∈ R), Or.inr ⟨.abc, _, ⟨R, hR, rfl⟩, rfl⟩⟩
private def cyclicIdeal (m : ℕ) : Set (CyclicSub m) :=
  { v | ∃ k : CyclicCoord m, v.1 k = r3El .abc D2.one }
private def IsABC {m : ℕ} (v : CyclicSub m) : Prop :=
  ∃ p, ValidTag m .abc p ∧ v.1 = tagFn .abc p

private lemma isABC_of_mem_cyclicIdeal {m : ℕ} {v : CyclicSub m} (hv : v ∈ cyclicIdeal m) :
    IsABC v := by
  obtain ⟨k, hk⟩ := hv; rcases v.2 with htop | ⟨t, p, hp, hv⟩
  · exact absurd (htop ▸ hk) (r3El_ne_r3Top _ _).symm
  · have ht : t = .abc := (r3El_eq_iff.mp (congrFun hv.symm k |>.trans hk)).1
    subst ht; exact ⟨p, hp, hv⟩
private lemma isABC_add {m : ℕ} {a b : CyclicSub m} (ha : IsABC a) (hb : IsABC b) :
    IsABC (a + b) := by
  obtain ⟨_, hp₁, ha'⟩ := ha; obtain ⟨_, hp₂, hb'⟩ := hb
  exact ⟨_, validTag_union hp₁ hp₂, by rw [cyclicSub_add, ha', hb', tagFn_add_same]⟩
private lemma isABC_mul_eq_top {m : ℕ} {a : CyclicSub m} (ha : IsABC a) (b : CyclicSub m) :
    a * b = subTop m := by
  obtain ⟨_, _, haR⟩ := ha; apply Subtype.ext; rw [cyclicSub_mul, haR]
  rcases b.2 with htop | ⟨t, _, _, hb⟩
  · rw [htop]; exact mul_topFn _
  · rw [hb, tagFn_mul]; cases t <;> rfl
private lemma mul_isABC_eq_top {m : ℕ} (a : CyclicSub m) {b : CyclicSub m} (hb : IsABC b) :
    a * b = subTop m := by
  obtain ⟨_, _, hbR⟩ := hb; apply Subtype.ext; rw [cyclicSub_mul, hbR]
  rcases a.2 with htop | ⟨t, _, _, ha⟩
  · rw [htop]; exact topFn_mul _
  · rw [ha, tagFn_mul]; cases t <;> rfl
private lemma cyclicIdeal_add_left {m : ℕ} {a : CyclicSub m} (ha : a ∈ cyclicIdeal m)
    {b : CyclicSub m} (hb : IsABC b) : a + b ∈ cyclicIdeal m := by
  obtain ⟨k, hk⟩ := ha; obtain ⟨_, _, hbR⟩ := hb
  refine ⟨k, ?_⟩; rw [cyclicSub_add, Pi.add_apply, hk, hbR]; dsimp only [tagFn]
  rw [r3El_add_same, D2.one_add]
private lemma cyclicIdeal_add_not_isABC {m : ℕ} {a : CyclicSub m} (ha : a ∈ cyclicIdeal m)
    {b : CyclicSub m} (hb : ¬ IsABC b) : a + b = subTop m := by
  obtain ⟨_, _, haR⟩ := isABC_of_mem_cyclicIdeal ha; apply Subtype.ext; rw [cyclicSub_add, haR]
  rcases b.2 with htop | ⟨t, q, hq, hb'⟩
  · rw [htop]; exact add_topFn _
  · by_cases ht : t = .abc
    · subst ht; exact absurd ⟨q, hq, hb'⟩ hb
    · rw [hb']; exact tagFn_add_of_ne (Ne.symm ht) _ _
private lemma cyclicIdeal_add_congr {m : ℕ} {a b c d : CyclicSub m}
    (h : a = b ∨ (a ∈ cyclicIdeal m ∧ b ∈ cyclicIdeal m))
    (hc : c ∈ cyclicIdeal m) (hd : d ∈ cyclicIdeal m) :
    idealRel (cyclicIdeal m) (a + c) (b + d) := by
  rcases h with rfl | ⟨ha, hb⟩
  · by_cases hA : IsABC a
    · exact Or.inr ⟨add_comm c a ▸ cyclicIdeal_add_left hc hA,
        add_comm d a ▸ cyclicIdeal_add_left hd hA⟩
    · exact Or.inl (by rw [add_comm a c, cyclicIdeal_add_not_isABC hc hA,
        add_comm a d, cyclicIdeal_add_not_isABC hd hA])
  · exact Or.inr ⟨cyclicIdeal_add_left ha (isABC_of_mem_cyclicIdeal hc),
      cyclicIdeal_add_left hb (isABC_of_mem_cyclicIdeal hd)⟩

private noncomputable def cyclicCongr (m : ℕ) : addIdempSemiring.Congruence (CyclicSub m) where
  r := idealRel (cyclicIdeal m)
  iseqv := ⟨fun _ ↦ Or.inl rfl,
    fun h ↦ h.elim (fun h ↦ Or.inl h.symm) (fun ⟨a, b⟩ ↦ Or.inr ⟨b, a⟩),
    fun h₁ h₂ ↦ h₁.elim (fun h ↦ h ▸ h₂)
      (fun ⟨a, b⟩ ↦ h₂.elim (fun h ↦ h ▸ Or.inr ⟨a, b⟩) fun ⟨_, c⟩ ↦ Or.inr ⟨a, c⟩)⟩
  fun_equiv' := fun {_} f xs ys hxy ↦ by
    cases f
    · rw [CompatibleAddIdempSemiring.funMap_add, CompatibleAddIdempSemiring.funMap_add]
      rcases hxy 1 with h1 | ⟨hx1, hy1⟩
      · rcases hxy 0 with h0 | ⟨hx0, hy0⟩; · exact Or.inl (by rw [h0, h1])
        · rw [add_comm (xs 0), add_comm (ys 0)]; exact cyclicIdeal_add_congr (Or.inl h1) hx0 hy0
      · exact cyclicIdeal_add_congr (hxy 0) hx1 hy1
    · rw [CompatibleAddIdempSemiring.funMap_mul, CompatibleAddIdempSemiring.funMap_mul]
      rcases hxy 0 with h0 | ⟨hx0, hy0⟩
      · rcases hxy 1 with h1 | ⟨hx1, hy1⟩; · exact Or.inl (by rw [h0, h1])
        · exact Or.inl ((mul_isABC_eq_top _ (isABC_of_mem_cyclicIdeal hx1)).trans
            (mul_isABC_eq_top _ (isABC_of_mem_cyclicIdeal hy1)).symm)
      · exact Or.inl ((isABC_mul_eq_top (isABC_of_mem_cyclicIdeal hx0) _).trans
          (isABC_mul_eq_top (isABC_of_mem_cyclicIdeal hy0) _).symm)

private def CyclicSep (m : ℕ) : Type := (cyclicCongr m).Quotient
private noncomputable instance instAddIdempSemiringCyclicSep (m : ℕ)
    : AddIdempSemiring (CyclicSep m) :=
  addIdempSemiringOfCongruence (cyclicCongr m)
private noncomputable def mkSep {m : ℕ} (a : CyclicSub m) : CyclicSep m := (cyclicCongr m).quotMk a
private lemma mkSep_surjective (m : ℕ) : Function.Surjective (@mkSep m) :=
  (cyclicCongr m).quotMk_surjective
private instance instFiniteCyclicSep (m : ℕ) : Finite (CyclicSep m) :=
  let _ : Finite (CyclicCoord m) := Subtype.finite
  let _ : Finite (CyclicSub m) := Subtype.finite
  Finite.of_surjective _ (mkSep_surjective m)
private lemma mkSep_eq_iff {m : ℕ} {a b : CyclicSub m} :
    mkSep a = mkSep b ↔ a = b ∨ (a ∈ cyclicIdeal m ∧ b ∈ cyclicIdeal m) :=
  (cyclicCongr m).quotMk_eq_iff
private lemma mkSep_add {m : ℕ} (a b : CyclicSub m) : mkSep (a + b) = mkSep a + mkSep b := by
  have h := (cyclicCongr m).funMap_quotMk addIdempAddFunc ![a, b]
  have hf : (fun i ↦ (cyclicCongr m).quotMk (![a, b] i)) =
      ![(cyclicCongr m).quotMk a, (cyclicCongr m).quotMk b] := by
    funext i; fin_cases i <;> rfl
  have h1 : Structure.funMap (self := @toStructure (CyclicSub m) (instAddIdempSemiringCyclicSub m))
      addIdempAddFunc ![a, b] = a + b := rfl
  have h2 : Structure.funMap (self := (cyclicCongr m).instStructureQuotient) addIdempAddFunc
      ![(cyclicCongr m).quotMk a, (cyclicCongr m).quotMk b] = mkSep a + mkSep b := rfl
  rw [hf, h1] at h
  exact h.symm.trans h2
private lemma mkSep_mul {m : ℕ} (a b : CyclicSub m) : mkSep (a * b) = mkSep a * mkSep b := by
  have h := (cyclicCongr m).funMap_quotMk addIdempMulFunc ![a, b]
  have hf : (fun i ↦ (cyclicCongr m).quotMk (![a, b] i)) =
      ![(cyclicCongr m).quotMk a, (cyclicCongr m).quotMk b] := by
    funext i; fin_cases i <;> rfl
  have h1 : Structure.funMap (self := @toStructure (CyclicSub m) (instAddIdempSemiringCyclicSub m))
      addIdempMulFunc ![a, b] = a * b := rfl
  have h2 : Structure.funMap (self := (cyclicCongr m).instStructureQuotient) addIdempMulFunc
      ![(cyclicCongr m).quotMk a, (cyclicCongr m).quotMk b] = mkSep a * mkSep b := rfl
  rw [hf, h1] at h
  exact h.symm.trans h2

private theorem cyclicSep_mem_variety_r3Semiring (m : ℕ) :
    bundled (CyclicSep m) ∈ variety R3Semiring := by
  have hcl := isEquationalVariety_iff_closed.mp (isEquationalVariety_variety R3Semiring)
  have hpi : Bundled.of (c := addIdempSemiring.Structure)
      (∀ _ : CyclicCoord m, bundled R3Semiring) ∈ variety R3Semiring :=
    hcl.2.2 (pi_mem_classP fun _ ↦ subset_classHSP _ (Set.mem_singleton _))
  have hsub0 : Bundled.of (c := addIdempSemiring.Structure) (CyclicSub m) ∈ variety R3Semiring :=
    hcl.2.1 ⟨Bundled.of (c := addIdempSemiring.Structure)
        (∀ _ : CyclicCoord m, bundled R3Semiring), hpi,
      ⟨{ toFun := Subtype.val, inj' := Subtype.val_injective,
         map_fun' := fun {_} f xs ↦ by funext k; cases f <;> rfl,
         map_rel' := fun {_} r _ ↦ Empty.elim r }⟩⟩
  have hsub : bundled (CyclicSub m) ∈ variety R3Semiring := by
    rw [bundled_def]; exact hsub0
  exact hcl.1 ⟨bundled (CyclicSub m), hsub,
    mkHom (S := CyclicSub m) (T := CyclicSep m) mkSep mkSep_add mkSep_mul,
    mkSep_surjective m⟩

end CyclicConstruction

/-! ### Separation of `cyclicAbsorbFinEq p hp` by Divisibility `m ∣ p` -/

section CyclicSeparation

private lemma sumABC_eq_omega0 {m : ℕ} (R : Finset (Fin m × Fin m × Fin 2))
    (hno : ∀ k : CyclicCoord m, k.1 ∉ R) :
    tagFn .abc (·.1 ∈ R) = fun _ ↦ r3El .abc D2.zero := funext fun k ↦ tagFn_neg (hno k)
private noncomputable def subOmega0 (m : ℕ) (hm : 2 ≤ m) : CyclicSub m :=
  let t₀ : Fin m × Fin m × Fin 2 := (⟨0, by omega⟩, ⟨0, by omega⟩, 0)
  ⟨fun _ ↦ r3El .abc D2.zero, Or.inr ⟨.abc, _, ⟨{t₀}, Finset.singleton_nonempty _, rfl⟩,
    (sumABC_eq_omega0 {t₀} fun k hk ↦ by
      have h := Finset.mem_singleton.mp hk; apply k.2; left
      exact ⟨congrArg (·.2.2) h, (congrArg (·.2.1) h).trans (congrArg (·.1) h).symm⟩).symm⟩⟩
private lemma listSum_const {S : Type*} [AddIdempSemiring S] (a : S) :
    ∀ (l : List S) (hl : l ≠ []), (∀ x ∈ l, x = a) → listSum l hl = a
  | [x], _, hx => hx x List.mem_cons_self
  | x :: y :: t, _, hx => by
    rw [listSum_cons_cons, hx x List.mem_cons_self, listSum_const a (y :: t)
      (List.cons_ne_nil y t) (fun z hz ↦ hx z (List.mem_cons_of_mem x hz)), add_self]
private lemma listSum_map_mkSep {m : ℕ} : ∀ (l : List (CyclicSub m)) (hl : l ≠ []),
    listSum (l.map mkSep) (by simpa using hl) = mkSep (listSum l hl)
  | [], hl => (hl rfl).elim
  | [_], _ => rfl
  | a :: b :: t, _ => by
    change mkSep a + listSum ((b :: t).map mkSep) _ = mkSep (a + listSum (b :: t) _)
    rw [listSum_map_mkSep (b :: t) (List.cons_ne_nil b t), mkSep_add]
private lemma subA_mul_subB_mul_subC {m : ℕ} (S T : Finset (Fin m)) (hS : S.Nonempty)
    (hT : T.Nonempty) (U : Finset (Fin 2)) (hU : U.Nonempty) :
    subA S hS * subB T hT * subC U hU = subABC (S ×ˢ (T ×ˢ U)) (hS.product (hT.product hU)) := by
  apply Subtype.ext; rw [cyclicSub_mul, cyclicSub_mul, mul_assoc]
  dsimp only [subA, subB, subC]
  rw [tagFn_mul]; dsimp only [WordTag.mulTag]
  rw [tagFn_mul]; dsimp only [WordTag.mulTag]
  exact congrArg (tagFn .abc) (funext fun _ ↦ propext (by simp only [Finset.mem_product]))

private lemma cyclicSep_not_satisfies_of_dvd {m p : ℕ} (hm : 2 ≤ m) (hp : 2 ≤ p) (hdvd : m ∣ p) :
    ¬ SatisfiesEquation (CyclicSep m)
        (cyclicAbsorbFinEq p hp).2.1 (cyclicAbsorbFinEq p hp).2.2 := by
  rw [satisfies_cyclicAbsorbFinEq_iff]; intro hsat
  let X (i : Fin p) := subA {⟨i.1 % m, Nat.mod_lt _ (by omega)⟩} (Finset.singleton_nonempty _)
  let Y (i : Fin p) := subB {⟨i.1 % m, Nat.mod_lt _ (by omega)⟩} (Finset.singleton_nonempty _)
  let Z₀ : CyclicSub m := subC ({0} : Finset (Fin 2)) (Finset.singleton_nonempty _)
  let Z₁ : CyclicSub m := subC ({1} : Finset (Fin 2)) (Finset.singleton_nonempty _)
  have hx_i (i : Fin p) : mkSep (X i) * mkSep (Y i) * mkSep Z₀ = mkSep (subOmega0 m hm) := by
    rw [← mkSep_mul, ← mkSep_mul, subA_mul_subB_mul_subC]
    exact congrArg mkSep (Subtype.ext (sumABC_eq_omega0 _ fun k hk ↦ by
      simp only [Finset.mem_product, Finset.mem_singleton] at hk; apply k.2; left
      exact ⟨hk.2.2, hk.2.1.trans hk.1.symm⟩))
  have hy_i (i : Fin p) : mkSep (X i) * mkSep (Y ⟨(i.1 + 1) % p, Nat.mod_lt _ (by omega)⟩) *
      mkSep Z₁ = mkSep (subOmega0 m hm) := by
    rw [← mkSep_mul, ← mkSep_mul, subA_mul_subB_mul_subC]
    refine congrArg mkSep (Subtype.ext (sumABC_eq_omega0 _ fun k hk ↦ ?_))
    simp only [Finset.mem_product, Finset.mem_singleton] at hk; apply k.2; right
    refine ⟨hk.2.2, ?_⟩; have h1 := congrArg Fin.val hk.1; have h2 := congrArg Fin.val hk.2.1
    dsimp only at h1 h2; rw [h1, h2, Nat.mod_mod_of_dvd _ hdvd, Nat.mod_add_mod]
  have hsum_eq : listSum ((List.finRange p).map fun i : Fin p ↦
        mkSep (X i) * mkSep (Y i) * mkSep Z₀ +
          mkSep (X i) * mkSep (Y ⟨(i.1 + 1) % p, Nat.mod_lt _ (by omega)⟩) * mkSep Z₁)
      (by intro h; have := congrArg List.length h; simp at this; omega) =
      mkSep (subOmega0 m hm) := listSum_const _ _ _ fun w hw ↦ by
    rcases List.mem_map.mp hw with ⟨i, _, rfl⟩; rw [hx_i, hy_i, add_self]
  let k₀ : CyclicCoord m := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩, 1), by
    rintro (⟨h, _⟩ | ⟨_, h⟩)
    · simp at h
    · dsimp only at h; rw [Nat.mod_eq_of_lt (by omega)] at h; omega⟩
  have h01 : (X ⟨0, by omega⟩ * Y ⟨0, by omega⟩ * Z₁).1 k₀ = r3El .abc D2.one := by
    rw [subA_mul_subB_mul_subC]; dsimp only [subABC]
    exact tagFn_pos (Finset.mem_product.mpr
      ⟨Finset.mem_singleton.mpr (Fin.ext (Nat.zero_mod m).symm), Finset.mem_product.mpr
        ⟨Finset.mem_singleton.mpr (Fin.ext (Nat.zero_mod m).symm), Finset.mem_singleton.mpr rfl⟩⟩)
  have heq := hsat (fun i ↦ mkSep (X i)) (fun i ↦ mkSep (Y i)) (mkSep Z₀) (mkSep Z₁)
  dsimp only at heq; rw [hsum_eq, ← mkSep_mul, ← mkSep_mul, ← mkSep_add, mkSep_eq_iff] at heq
  rcases heq with h1 | ⟨⟨_, hk⟩, _⟩
  · have hk := congrArg (fun v : CyclicSub m ↦ v.1 k₀) h1
    rw [cyclicSub_add, Pi.add_apply, show (subOmega0 m hm).1 k₀ = r3El .abc D2.zero from rfl,
      h01, r3El_add_same, D2.zero_add, r3El_eq_iff] at hk; exact absurd hk.2 (by decide)
  · exact absurd (r3El_eq_iff.mp (show r3El .abc D2.zero = r3El .abc D2.one from hk)).2 (by decide)

private lemma triple_mul_ne_subTop {m : ℕ} {A B C : CyclicSub m} (hne : A * B * C ≠ subTop m) :
    (∃ S hS, A = subA S hS) ∧ (∃ T hT, B = subB T hT) ∧ (∃ U hU, C = subC U hU) := by
  have hne' : A.1 * B.1 * C.1 ≠ topFn m :=
    fun h ↦ hne (Subtype.ext (by rw [cyclicSub_mul, cyclicSub_mul]; exact h))
  have getTag (v : CyclicSub m) (hv : v.1 ≠ topFn m) : ∃ t p, ValidTag m t p ∧ v.1 = tagFn t p :=
    v.2.elim (fun h ↦ (hv h).elim) id
  obtain ⟨t₁, p₁, hp₁, ha⟩ := getTag A fun h ↦ hne' (by rw [h, topFn_mul, topFn_mul])
  obtain ⟨t₂, p₂, hp₂, hb⟩ := getTag B fun h ↦ hne' (by rw [h, mul_topFn, topFn_mul])
  obtain ⟨t₃, p₃, hp₃, hc⟩ := getTag C fun h ↦ hne' (by rw [h, mul_topFn])
  have htags : t₁ = .a ∧ t₂ = .b ∧ t₃ = .c := by
    by_contra h; exact hne' (by rw [ha, hb, hc]; exact tagFn_triple_eq_top h p₁ p₂ p₃)
  rcases htags with ⟨rfl, rfl, rfl⟩
  rcases hp₁ with ⟨S, hS, rfl⟩; rcases hp₂ with ⟨T, hT, rfl⟩; rcases hp₃ with ⟨U, hU, rfl⟩
  exact ⟨⟨S, hS, Subtype.ext ha⟩, ⟨T, hT, Subtype.ext hb⟩, ⟨U, hU, Subtype.ext hc⟩⟩
private lemma isABC_listSum {m : ℕ} :
    ∀ (l : List (CyclicSub m)) (hl : l ≠ []), (∀ x ∈ l, IsABC x) → IsABC (listSum l hl)
  | [x], _, hx => hx x List.mem_cons_self
  | x :: y :: t, _, hx => by
    rw [listSum_cons_cons]
    exact isABC_add (hx x List.mem_cons_self)
      (isABC_listSum (y :: t) (List.cons_ne_nil y t) fun z hz ↦ hx z (List.mem_cons_of_mem x hz))
private lemma cyclicIdeal_of_natLE {m : ℕ} {a b : CyclicSub m} (ha : a ∈ cyclicIdeal m)
    (hb : IsABC b) (hle : natLE a b) : b ∈ cyclicIdeal m := by
  obtain ⟨k, hk⟩ := ha; obtain ⟨_, _, hbR⟩ := hb
  have h1 := congrArg (fun v : CyclicSub m ↦ v.1 k) (natLE_iff.mp hle)
  rw [cyclicSub_add, Pi.add_apply, hk, hbR] at h1; dsimp only [tagFn] at h1
  rw [r3El_add_same, D2.one_add] at h1; exact ⟨k, hbR ▸ h1.symm⟩
private lemma fin2_eq_singleton {m : ℕ} (hm : 2 ≤ m) (r s : Fin m) {U : Finset (Fin 2)}
    {δ : Fin 2} (hδ : δ ∈ U) (hrel : ∀ t ∈ U, (t = 0 ∧ s = r) ∨ (t = 1 ∧ s.1 = (r.1 + 1) % m)) :
    U = {δ} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hδ, fun t ht ↦ by
  have hnb : ¬ ((s = r) ∧ s.1 = (r.1 + 1) % m) := fun ⟨hsr, h⟩ ↦ by
    have hr := r.2; rw [hsr] at h; by_cases hlt : r.1 + 1 < m
    · rw [Nat.mod_eq_of_lt hlt] at h; omega
    · rw [show r.1 + 1 = m by omega, Nat.mod_self] at h; omega
  rcases hrel t ht with ⟨rfl, ht0⟩ | ⟨rfl, ht0⟩ <;> rcases hrel δ hδ with ⟨rfl, hd0⟩ |
    ⟨rfl, hd0⟩ <;> first | rfl | exact (hnb ⟨ht0, hd0⟩).elim | exact (hnb ⟨hd0, ht0⟩).elim⟩
private lemma prod_not_mem_ideal {m : ℕ} {A B C : CyclicSub m} {S T : Finset (Fin m)}
    {U : Finset (Fin 2)} {hS : S.Nonempty} {hT : T.Nonempty} {hU : U.Nonempty} (hA : A = subA S hS)
    (hB : B = subB T hT) (hC : C = subC U hU) (hnot : A * B * C ∉ cyclicIdeal m) {r : Fin m}
    (hr : r ∈ S) {s : Fin m} (hs : s ∈ T) {t : Fin 2} (ht : t ∈ U) :
    (t = 0 ∧ s = r) ∨ (t = 1 ∧ s.1 = (r.1 + 1) % m) := by
  by_contra hc; apply hnot; rw [hA, hB, hC, subA_mul_subB_mul_subC]; dsimp only [subABC]
  exact ⟨⟨(r, s, t), hc⟩, show tagFn .abc (·.1 ∈ S ×ˢ (T ×ˢ U)) ⟨(r, s, t), hc⟩ =
    r3El .abc D2.one from tagFn_pos (Finset.mem_product.mpr
      ⟨hr, Finset.mem_product.mpr ⟨hs, ht⟩⟩)⟩
private lemma dvd_of_cyclic_step {m p : ℕ} (hp : 2 ≤ p) (r₀ : Fin p → Fin m)
    (hstep : (∀ i : Fin p, (r₀ ⟨(i.1 + 1) % p, Nat.mod_lt _ (by omega)⟩).1 = ((r₀ i).1 + 1) % m) ∨
      (∀ i : Fin p, ((r₀ ⟨(i.1 + 1) % p, Nat.mod_lt _ (by omega)⟩).1 + 1) % m = (r₀ i).1)) :
    m ∣ p := by
  have finMod (a : ℕ) (h : (a + p) % m = a) : m ∣ p := by
    have hdiv := Nat.div_add_mod (a + p) m; rw [h] at hdiv; exact ⟨(a + p) / m, by omega⟩
  have hidx (k : ℕ) : (⟨(k % p + 1) % p, Nat.mod_lt _ (by omega)⟩ : Fin p) =
      ⟨(k + 1) % p, Nat.mod_lt _ (by omega)⟩ := Fin.ext (Nat.mod_add_mod k p 1)
  have hp0 : (⟨p % p, Nat.mod_lt _ (by omega)⟩ : Fin p) = ⟨0, by omega⟩ := Fin.ext (Nat.mod_self p)
  rcases hstep with hf | hb
  · have hwalk : ∀ k : ℕ, (r₀ ⟨k % p, Nat.mod_lt _ (by omega)⟩).1 =
        ((r₀ ⟨0, by omega⟩).1 + k) % m := by
      intro k; induction k with
      | zero => exact (Nat.mod_eq_of_lt (r₀ ⟨0, by omega⟩).2).symm
      | succ k ih =>
        have hs := hf ⟨k % p, Nat.mod_lt _ (by omega)⟩; rw [hidx k] at hs
        rw [hs, ih, Nat.mod_add_mod, add_assoc]
    exact finMod _ (hp0 ▸ hwalk p).symm
  · have hwalk : ∀ k : ℕ, ((r₀ ⟨k % p, Nat.mod_lt _ (by omega)⟩).1 + k) % m =
        (r₀ ⟨0, by omega⟩).1 := by
      intro k; induction k with
      | zero => exact Nat.mod_eq_of_lt (r₀ ⟨0, by omega⟩).2
      | succ k ih =>
        have hs := hb ⟨k % p, Nat.mod_lt _ (by omega)⟩; rw [hidx k] at hs
        rw [show (r₀ ⟨(k + 1) % p, Nat.mod_lt _ (by omega)⟩).1 + (k + 1) =
            ((r₀ ⟨(k + 1) % p, Nat.mod_lt _ (by omega)⟩).1 + 1) + k from by omega,
          ← Nat.mod_add_mod, hs, ih]
    exact finMod _ (hp0 ▸ hwalk p)

private lemma cyclicSep_satisfies_of_not_dvd {m p : ℕ} (hm : 2 ≤ m) (hp : 2 ≤ p)
    (hndvd : ¬ m ∣ p) :
    SatisfiesEquation (CyclicSep m)
      (cyclicAbsorbFinEq p hp).2.1 (cyclicAbsorbFinEq p hp).2.2 := by
  rw [satisfies_cyclicAbsorbFinEq_iff]; intro x y z₀ z₁
  choose X hX using fun i ↦ mkSep_surjective m (x i)
  choose Y hY using fun i ↦ mkSep_surjective m (y i)
  obtain ⟨Z₀, hZ₀⟩ := mkSep_surjective m z₀; obtain ⟨Z₁, hZ₁⟩ := mkSep_surjective m z₁
  have hx' (i) : x i = mkSep (X i) := (hX i).symm; have hy' (i) : y i = mkSep (Y i) := (hY i).symm
  let z : Fin p := ⟨0, by omega⟩
  let nxt : Fin p → Fin p := fun i ↦ ⟨(i.1 + 1) % p, Nat.mod_lt _ (by omega)⟩
  let f : Fin p → CyclicSub m := fun i ↦ X i * Y i * Z₀ + X i * Y (nxt i) * Z₁
  have hne : ((List.finRange p).map f) ≠ [] :=
    fun h ↦ by have := congrArg List.length h; simp at this; omega
  let C : CyclicSub m := listSum ((List.finRange p).map f) hne
  have hc_eq : listSum ((List.finRange p).map fun i : Fin p ↦ x i * y i * z₀ + x i * y (nxt i) * z₁)
      (by intro h; have := congrArg List.length h; simp at this; omega) = mkSep C := by
    refine (listSum_eq_of_eq ?_ _ _).trans (listSum_map_mkSep _ hne)
    rw [List.map_map]; exact List.map_congr_left fun i _ ↦ by
      simp only [Function.comp_apply, f, hx', hy', ← hZ₀, ← hZ₁, mkSep_add, mkSep_mul]
  have hq_eq : x z * y z * z₁ = mkSep (X z * Y z * Z₁) := by simp only [hx', hy', ← hZ₁, mkSep_mul]
  dsimp only; rw [hc_eq, hq_eq, ← mkSep_add]
  by_cases htop : ∃ i : Fin p, X i * Y i * Z₀ = subTop m ∨ X i * Y (nxt i) * Z₁ = subTop m
  · obtain ⟨i, hi⟩ := htop
    have hfi_top : f i = subTop m := hi.elim
      (fun h1 ↦ Subtype.ext (by dsimp only [f]; rw [cyclicSub_add, h1]; exact topFn_add _))
      (fun h2 ↦ Subtype.ext (by dsimp only [f]; rw [cyclicSub_add, h2]; exact add_topFn _))
    have hC_top : C = subTop m := by
      have hle : natLE (subTop m) C := hfi_top ▸
        natLE_listSum_of_mem hne (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
      exact (natLE_iff.mp hle).symm.trans
        (Subtype.ext ((cyclicSub_add (subTop m) C).trans (topFn_add C.1)))
    have htop_add : subTop m + X z * Y z * Z₁ = subTop m :=
      Subtype.ext ((cyclicSub_add (subTop m) _).trans (topFn_add _))
    rw [hC_top, htop_add]
  · push Not at htop
    choose S hS_ne hS_eq using fun i : Fin p ↦ (triple_mul_ne_subTop (htop i).1).1
    choose T hT_ne hT_eq using fun i : Fin p ↦ (triple_mul_ne_subTop (htop i).1).2.1
    obtain ⟨U₀, hU₀_ne, hU₀_eq⟩ := (triple_mul_ne_subTop (htop z).1).2.2
    obtain ⟨U₁, hU₁_ne, hU₁_eq⟩ := (triple_mul_ne_subTop (htop z).2).2.2
    have h_abc {A B D : CyclicSub m} {SA TB : Finset (Fin m)} {UD : Finset (Fin 2)}
        {hSA : SA.Nonempty} {hTB : TB.Nonempty} {hUD : UD.Nonempty} (hA : A = subA SA hSA)
        (hB : B = subB TB hTB) (hD : D = subC UD hUD) : IsABC (A * B * D) :=
      ⟨_, ⟨_, hSA.product (hTB.product hUD), rfl⟩, by rw [hA, hB, hD, subA_mul_subB_mul_subC]; rfl⟩
    have hC_isABC : IsABC C := isABC_listSum _ hne fun w hw ↦ by
      rcases List.mem_map.mp hw with ⟨i, _, rfl⟩
      exact isABC_add (h_abc (hS_eq i) (hT_eq i) hU₀_eq) (h_abc (hS_eq i) (hT_eq (nxt i)) hU₁_eq)
    by_cases hJ : ∃ i : Fin p, X i * Y i * Z₀ ∈ cyclicIdeal m ∨ X i * Y (nxt i) * Z₁ ∈ cyclicIdeal m
    · obtain ⟨i, hi⟩ := hJ
      have hfi_mem : f i ∈ cyclicIdeal m := hi.elim
        (fun h1 ↦ cyclicIdeal_add_left h1 (h_abc (hS_eq i) (hT_eq (nxt i)) hU₁_eq))
        (fun h2 ↦ by
          dsimp only [f]; rw [add_comm (X i * Y i * Z₀)]
          exact cyclicIdeal_add_left h2 (h_abc (hS_eq i) (hT_eq i) hU₀_eq))
      have hC_mem : C ∈ cyclicIdeal m := cyclicIdeal_of_natLE hfi_mem hC_isABC
        (show natLE (f i) C from
          natLE_listSum_of_mem hne (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))
      exact mkSep_eq_iff.mpr (Or.inr ⟨hC_mem, cyclicIdeal_add_left hC_mem
        (h_abc (hS_eq z) (hT_eq z) hU₁_eq)⟩)
    · push Not at hJ
      have hrel0 (i : Fin p) {r : Fin m} (hr : r ∈ S i) {s : Fin m} (hs : s ∈ T i)
          {t : Fin 2} (ht : t ∈ U₀) :=
        prod_not_mem_ideal (hS_eq i) (hT_eq i) hU₀_eq (hJ i).1 hr hs ht
      have hrel1 (i : Fin p) {r : Fin m} (hr : r ∈ S i) {s : Fin m} (hs : s ∈ T (nxt i))
          {t : Fin 2} (ht : t ∈ U₁) :=
        prod_not_mem_ideal (hS_eq i) (hT_eq (nxt i)) hU₁_eq (hJ i).2 hr hs ht
      choose r₀ hr₀ using fun i ↦ hS_ne i; choose s₀ hs₀ using fun i ↦ hT_ne i
      obtain ⟨δ₀, hδ₀⟩ := hU₀_ne; obtain ⟨δ₁, hδ₁⟩ := hU₁_ne
      by_cases hδ : δ₀ = δ₁
      · have hU_eq : U₀ = U₁ := by
          rw [fin2_eq_singleton hm (r₀ z) (s₀ z) hδ₀ (fun _ ht ↦ hrel0 z (hr₀ _) (hs₀ _) ht),
            fin2_eq_singleton hm (r₀ z) (s₀ (nxt z)) hδ₁ (fun _ ht ↦ hrel1 z (hr₀ _) (hs₀ _) ht),
            hδ]
        have hZ_eq : Z₀ = Z₁ := by rw [hU₀_eq, hU₁_eq]; subst hU_eq; rfl
        have hle : natLE (X z * Y z * Z₁) C := by
          rw [← hZ_eq]
          exact natLE_trans (natLE_add_left _ _)
            (show natLE (f z) C from
              natLE_listSum_of_mem hne (List.mem_map.mpr ⟨z, List.mem_finRange _, rfl⟩))
        rw [add_comm C (X z * Y z * Z₁), natLE_iff.mp hle]
      · exfalso
        fin_cases δ₀ <;> fin_cases δ₁
        · exact hδ rfl
        · have hs (j : Fin p) : s₀ j = r₀ j :=
            (hrel0 j (hr₀ j) (hs₀ j) hδ₀).elim (·.2) fun h ↦ absurd h.1 (by decide)
          exact hndvd (dvd_of_cyclic_step hp r₀ (Or.inl fun i ↦ (hrel1 i (hr₀ i) (hs₀ _) hδ₁).elim
            (fun h ↦ absurd h.1 (by decide)) fun ⟨_, h2⟩ ↦ by rwa [hs (nxt i)] at h2))
        · have h1 (j : Fin p) : (s₀ j).1 = ((r₀ j).1 + 1) % m :=
            (hrel0 j (hr₀ j) (hs₀ j) hδ₀).elim (fun h ↦ absurd h.1 (by decide)) (·.2)
          exact hndvd (dvd_of_cyclic_step hp r₀ (Or.inr fun i ↦ by
            have h2 : s₀ (nxt i) = r₀ i :=
              (hrel1 i (hr₀ i) (hs₀ _) hδ₁).elim (·.2) fun h ↦ absurd h.1 (by decide)
            rw [← h1 (nxt i), h2]))
        · exact hδ rfl

private theorem cyclicSep_satisfies_cyclicAbsorbFinEq_iff {m p : ℕ} (hm : 2 ≤ m) (hp : 2 ≤ p) :
    SatisfiesEquation (CyclicSep m)
        (cyclicAbsorbFinEq p hp).2.1 (cyclicAbsorbFinEq p hp).2.2 ↔ ¬ m ∣ p :=
  ⟨fun hsat hdvd ↦ cyclicSep_not_satisfies_of_dvd hm hp hdvd hsat,
   fun hndvd ↦ cyclicSep_satisfies_of_not_dvd hm hp hndvd⟩

/-- Unconditional existence of the cyclic separating family `E_m ∈ V(R_3)` via `CyclicSep`. -/
theorem shaoGaoCyclic_exists : ∃ (E : ℕ → Type) (_ : ∀ m, AddIdempSemiring (E m))
    (_ : ∀ m, Finite (E m)), (∀ m, 2 ≤ m → bundled (E m) ∈ variety R3Semiring) ∧
      (∀ m p (_ : 2 ≤ m) (hp : 2 ≤ p),
        SatisfiesEquation (E m) (cyclicAbsorbFinEq p hp).2.1 (cyclicAbsorbFinEq p hp).2.2 ↔
          ¬ m ∣ p) :=
  ⟨CyclicSep, instAddIdempSemiringCyclicSep, instFiniteCyclicSep,
    fun m _ ↦ cyclicSep_mem_variety_r3Semiring m,
    fun _ _ hm hp ↦ cyclicSep_satisfies_cyclicAbsorbFinEq_iff hm hp⟩

end CyclicSeparation

end Papers.arxiv_2610_23478

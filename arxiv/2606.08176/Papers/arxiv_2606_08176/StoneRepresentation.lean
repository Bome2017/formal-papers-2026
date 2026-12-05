module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Misselbeck-Wessel, Iosif Petrakis,
   "Constructive Stone representations for separated swap and Boolean algebras",
   arXiv:2606.08176, https://arxiv.org/abs/2606.08176. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Papers.arxiv_2606_08176.BooleanInequality
public import Papers.arxiv_2606_08176.SwapCharacters

/-!
# The Stone Representation Theorem for Swap Algebras of Type (II)

Section 9 of Daniel Misselbeck-Wessel and Iosif Petrakis, *Constructive Stone representations
for separated swap and Boolean algebras* (`arXiv:2606.08176`), formalized under standard Lean
axioms.

## Main declarations

- `stonePos`, `stoneNeg`, `stoneComplSet`, `stoneBMap`: positive and negative Stone subsets
  `Stone¹(a)` and `Stone⁰(a)` of swap characters `Â`, the Stone complemented subset
  `𝐒𝐭𝐨𝐧𝐞(a) = (Stone¹(a), Stone⁰(a)) ∈ ℰ^)( (Â)`, and the bundled Bishop map `A → ℰ^)( (Â)`.
- `stoneComplSet_one`, `stoneComplSet_zero`, `stoneComplSet_compl`, `stoneComplSet_sup`,
  `stoneComplSet_inf`, `stoneComplSet_oneOf`, `stoneComplSet_zeroOf`,
  `stoneComplSet_isTotal_of_isTotalElem`, `stoneComplSet_isTotal_boolean`: unconditional
  preservation of `1`, `0`, `-`, `∨`, `∧`, `1_-`, `0_-`, and totality by `𝐒𝐭𝐨𝐧𝐞`.
- `stoneHom`, `stoneHom_isEmbedding`, `stone_representation`: total swap homomorphism
  `A → ℰ^)( (Â)` and the Stone representation theorem for separated swap algebras of type `(II)`.
- `stonePos_sup_subset_union`, `exists_stonePos_union_not_subset_sup`: one-way inclusion
  `Stone¹(a ∨ b) ⊆ Stone¹(a) ∪ Stone¹(b)` and explicit failure of type-`(I)` join preservation
  `𝐒𝐭𝐨𝐧𝐞(a) ∪ 𝐒𝐭𝐨𝐧𝐞(b) = 𝐒𝐭𝐨𝐧𝐞(a ∨ b)` due to partiality of swap characters.
- `strongEmpty_subset_stoneNeg_one_min`, `MinSwapAlgebraII`, `unitMinSwapAlgebraII`,
  `MinPartSwapHom`, `MinSwapChar`, `MinSwapChar.one_mem_and_apply_one_eqv_zero_of_self_ineq`:
  minimal-logic proof of `⦰_{Â} ⊆ Stone⁰(1_A)` without `False.elim` when `≠_A` is a Boolean
  inequality, together with its genuine `MinBoolIneqSet`-level formalization (without `Ineq1`)
  and non-vacuous instantiation over `unitMinBoolIneqSet`.

## Source correspondence

- Section 9: `\label{thm: stone}`, inline remark on failure of type-`(I)`
  join preservation (`\pmb{\Stone}(a \vee b) = \pmb{\Stone}(a) \cup \pmb{\Stone}(b)`), and
  `\label{prp: min}`.

## Formalization Notes

In the proof of `\label{prp: min}` (`arXiv:2606.08176`), deducing `0_A =_A 1_A` from `a ≠_A a`
(together with `a =_A a`) invokes condition `(bool_2)` of `\label{def: Booleineq}` rather than
`(bool_1)`.
-/

@[expose] public section
namespace Papers.arxiv_2606_08176
universe u v

/-! ### Stone complemented subsets of swap characters -/

/-- Positive ("prover") Stone subset `Stone¹(a) := {𝒇 ∈ Â | a ∈ dom(𝒇) ∧ f(a) =_{𝔻2} 1}`
associated to an element `a` of a swap algebra `A` of type `(II)`. -/
def stonePos (A : SwapAlgebraII.{u}) (a : A) : ExtSet (swapCharSetExtIneq A).toBSet where
  pred f := ∃ ha : a ∈ f.dom, f.apply a ha = twoOne
  ext_prop' _ g hfg := fun ⟨ha, hfa⟩ ↦
    have ha' : a ∈ g.dom := hfg.1.1 ha
    ⟨ha', ((twoSet_eqv_eq _ _).mp (hfg.1.2 a ha ha')).symm.trans hfa⟩

/-- Membership criterion for `stonePos A a`. -/
@[simp] theorem mem_stonePos {A : SwapAlgebraII.{u}} (a : A) (f : SwapChar A) :
    f ∈ stonePos A a ↔ ∃ ha : a ∈ f.dom, f.apply a ha = twoOne := Iff.rfl

/-- Negative ("refuter") Stone subset `Stone⁰(a) := {𝒈 ∈ Â | a ∈ dom(𝒈) ∧ g(a) =_{𝔻2} 0}`
associated to an element `a` of a swap algebra `A` of type `(II)`. -/
def stoneNeg (A : SwapAlgebraII.{u}) (a : A) : ExtSet (swapCharSetExtIneq A).toBSet where
  pred g := ∃ ha : a ∈ g.dom, g.apply a ha = twoZero
  ext_prop' _ g hfg := fun ⟨ha, hfa⟩ ↦
    have ha' : a ∈ g.dom := hfg.1.1 ha
    ⟨ha', ((twoSet_eqv_eq _ _).mp (hfg.1.2 a ha ha')).symm.trans hfa⟩

/-- Membership criterion for `stoneNeg A a`. -/
@[simp] theorem mem_stoneNeg {A : SwapAlgebraII.{u}} (a : A) (g : SwapChar A) :
    g ∈ stoneNeg A a ↔ ∃ ha : a ∈ g.dom, g.apply a ha = twoZero := Iff.rfl

/-- For any `𝒇 ∈ Stone¹(a)` and `𝒈 ∈ Stone⁰(a)`, the element `a` witnesses `𝒇 ≠_{Â} 𝒈`. -/
theorem stonePos_witnessesIneq_stoneNeg {A : SwapAlgebraII.{u}} {a : A}
    {f g : SwapChar A} (hf : f ∈ stonePos A a) (hg : g ∈ stoneNeg A a) :
    PartialBoolDual.WitnessesIneq a f.toPartialMap g.toPartialMap := by
  rcases hf with ⟨haf, hfa⟩
  rcases hg with ⟨hag, hga⟩
  refine Or.inr (Or.inr ⟨haf, hag, ?_⟩)
  change twoSet.ineq (f.apply a haf) (g.apply a hag)
  rw [hfa, hga]
  decide

/-- Strong disjointness `Stone¹(a) )( Stone⁰(a)` in `Â`. -/
theorem stonePos_strDisjoint_stoneNeg (A : SwapAlgebraII.{u}) (a : A) :
    StrDisjoint (swapCharSetExtIneq A).toSetIneq (stonePos A a) (stoneNeg A a) :=
  fun _ hf _ hg ↦ ⟨a, stonePos_witnessesIneq_stoneNeg hf hg⟩

/-- Stone complemented subset `𝐒𝐭𝐨𝐧𝐞(a) := (Stone¹(a), Stone⁰(a)) ∈ ℰ^)( (Â)`. -/
def stoneComplSet (A : SwapAlgebraII.{u}) (a : A) :
    ComplSet (swapCharSetExtIneq A).toSetIneq where
  pos := stonePos A a
  neg := stoneNeg A a
  disj' := stonePos_strDisjoint_stoneNeg A a

/-- Positive component of `stoneComplSet A a`. -/
@[simp] theorem pos_stoneComplSet (A : SwapAlgebraII.{u}) (a : A) :
    (stoneComplSet A a).pos = stonePos A a := rfl

/-- Negative component of `stoneComplSet A a`. -/
@[simp] theorem neg_stoneComplSet (A : SwapAlgebraII.{u}) (a : A) :
    (stoneComplSet A a).neg = stoneNeg A a := rfl

/-- A swap character `𝒇` belongs to `dom(𝐒𝐭𝐨𝐧𝐞(a))` if and only if `a ∈ dom(𝒇)`. -/
@[simp] theorem mem_dom_stoneComplSet {A : SwapAlgebraII.{u}} (a : A) (f : SwapChar A) :
    f ∈ (stoneComplSet A a).dom ↔ a ∈ f.dom := by
  refine ⟨?_, fun ha ↦ ?_⟩
  · rintro (⟨ha, _⟩ | ⟨ha, _⟩) <;> exact ha
  · rcases twoElem_dichotomy (f.apply a ha) with h0 | h1
    · exact Or.inr ⟨ha, h0⟩
    · exact Or.inl ⟨ha, h1⟩

/-- Setoid congruence of `stonePos A` with respect to `=_A`. -/
theorem stonePos_congr {A : SwapAlgebraII.{u}} {a b : A} (hab : A.eqv a b) :
    stonePos A a = stonePos A b := by
  ext f
  refine ⟨fun ⟨ha, hfa⟩ ↦ ?_, fun ⟨hb, hfb⟩ ↦ ?_⟩
  · have hb : b ∈ f.dom := f.dom.mem_of_eqv hab ha
    exact ⟨hb, ((twoSet_eqv_eq _ _).mp (f.apply_eqv ha hb hab)).symm.trans hfa⟩
  · have ha : a ∈ f.dom := f.dom.mem_of_eqv (A.eqv_symm hab) hb
    exact ⟨ha, ((twoSet_eqv_eq _ _).mp (f.apply_eqv ha hb hab)).trans hfb⟩

/-- Setoid congruence of `stoneNeg A` with respect to `=_A`. -/
theorem stoneNeg_congr {A : SwapAlgebraII.{u}} {a b : A} (hab : A.eqv a b) :
    stoneNeg A a = stoneNeg A b := by
  ext g
  refine ⟨fun ⟨ha, hga⟩ ↦ ?_, fun ⟨hb, hgb⟩ ↦ ?_⟩
  · have hb : b ∈ g.dom := g.dom.mem_of_eqv hab ha
    exact ⟨hb, ((twoSet_eqv_eq _ _).mp (g.apply_eqv ha hb hab)).symm.trans hga⟩
  · have ha : a ∈ g.dom := g.dom.mem_of_eqv (A.eqv_symm hab) hb
    exact ⟨ha, ((twoSet_eqv_eq _ _).mp (g.apply_eqv ha hb hab)).trans hgb⟩

/-- Setoid congruence of `stoneComplSet A` with respect to `=_A`. -/
theorem stoneComplSet_congr {A : SwapAlgebraII.{u}} {a b : A} (hab : A.eqv a b) :
    stoneComplSet A a = stoneComplSet A b :=
  ComplSet.ext (fun _ ↦ by rw [pos_stoneComplSet, pos_stoneComplSet, stonePos_congr hab])
    (fun _ ↦ by rw [neg_stoneComplSet, neg_stoneComplSet, stoneNeg_congr hab])

/-- Assignment routine `𝐒𝐭𝐨𝐧𝐞 : A → ℰ^)( (Â)` bundled as a Bishop map. -/
def stoneBMap (A : SwapAlgebraII.{u}) :
    BMap A.toBSet (ComplSet.bset (swapCharSetExtIneq A).toSetIneq) where
  toFun := stoneComplSet A
  map_eqv' _ _ hab := ComplSet.ext_iff_eqv.mp (stoneComplSet_congr hab)

/-- Evaluation of `stoneBMap A` at `a ∈ A`. -/
@[simp] theorem stoneBMap_apply (A : SwapAlgebraII.{u}) (a : A) :
    stoneBMap A a = stoneComplSet A a := rfl

/-! ### Algebraic preservation laws of the Stone map -/

/-- Every swap character maps `1_A` to `1`, so `Stone¹(1_A) = Â`. -/
@[simp] theorem stonePos_one (A : SwapAlgebraII.{u}) :
    stonePos A A.one = ExtSet.univ (swapCharSetExtIneq A).toBSet :=
  ExtSet.ext fun f ↦
    ⟨fun _ ↦ PartSwapHom.eqv_refl f,
     fun _ ↦ ⟨f.dom_isField.one_mem, SwapChar.apply_one f f.dom_isField.one_mem⟩⟩

/-- Minimal-logic inclusion `Stone⁰(1_A) ⊆ ⦰_{Â}` proved via witness `1_A : 𝒈 ≠_{Â} 𝒈` and
extensionality of `≠_{𝔻2}` without `False.elim`. -/
theorem stoneNeg_one_subset_strongEmpty (A : SwapAlgebraII.{u}) :
    stoneNeg A A.one ⊆ strongEmpty (swapCharSetExtIneq A) := by
  rintro g ⟨h1, hg0⟩
  refine ⟨A.one, Or.inr (Or.inr ⟨h1, h1, ?_⟩)⟩
  change twoSet.ineq (g.apply A.one h1) (g.apply A.one h1)
  exact twoSet.ineq_congr (twoSet.eqv_symm ((twoSet_eqv_eq _ _).mpr hg0))
    (twoSet.eqv_symm (g.map_one h1)) twoBoolIneq.zero_ineq_one

/-- Intuitionistic equality `Stone⁰(1_A) = ⦰_{Â}`. -/
@[simp] theorem stoneNeg_one (A : SwapAlgebraII.{u}) :
    stoneNeg A A.one = strongEmpty (swapCharSetExtIneq A) :=
  ExtSet.ext_iff_eqv.mpr
    ⟨stoneNeg_one_subset_strongEmpty A, strongEmpty_subset (swapCharSetExtIneq A) _⟩

/-- Preservation of the global unit: `𝐒𝐭𝐨𝐧𝐞(1_A) = (Â, ⦰_{Â})`. -/
@[simp] theorem stoneComplSet_one (A : SwapAlgebraII.{u}) :
    stoneComplSet A A.one = ComplSet.oneX (swapCharSetExtIneq A) :=
  ComplSet.ext (fun _ ↦ by rw [pos_stoneComplSet, stonePos_one, ComplSet.pos_oneX])
    (fun _ ↦ by rw [neg_stoneComplSet, stoneNeg_one, ComplSet.neg_oneX])

/-- Swap complement interchanges positive and negative Stone subsets: `Stone¹(-a) = Stone⁰(a)`. -/
@[simp] theorem stonePos_compl (A : SwapAlgebraII.{u}) (a : A) :
    stonePos A (A.compl a) = stoneNeg A a := by
  ext f
  refine ⟨fun ⟨hca, hf1⟩ ↦ ?_, fun ⟨ha, hf0⟩ ↦ ?_⟩
  · have ha : a ∈ f.dom := f.dom_isField.compl_mem_iff.mp hca
    rw [SwapChar.apply_compl f a hca] at hf1
    exact ⟨ha, (twoSwap_swap (f.apply a ha)).symm.trans
      ((congrArg twoSwap hf1).trans twoSwap_one)⟩
  · have hca : A.compl a ∈ f.dom := f.dom_isField.compl_mem ha
    exact ⟨hca, (SwapChar.apply_compl f a hca).trans ((congrArg twoSwap hf0).trans twoSwap_zero)⟩

/-- Swap complement interchanges negative and positive Stone subsets: `Stone⁰(-a) = Stone¹(a)`. -/
@[simp] theorem stoneNeg_compl (A : SwapAlgebraII.{u}) (a : A) :
    stoneNeg A (A.compl a) = stonePos A a := by
  rw [← stonePos_congr (A.compl_compl a), stonePos_compl]

/-- Preservation of swap complement: `𝐒𝐭𝐨𝐧𝐞(-a) = -𝐒𝐭𝐨𝐧𝐞(a)`. -/
@[simp] theorem stoneComplSet_compl (A : SwapAlgebraII.{u}) (a : A) :
    stoneComplSet A (A.compl a) = -(stoneComplSet A a) :=
  ComplSet.ext (fun _ ↦ by rw [pos_stoneComplSet, stonePos_compl, ComplSet.pos_compl,
      neg_stoneComplSet])
    (fun _ ↦ by rw [neg_stoneComplSet, stoneNeg_compl, ComplSet.neg_compl, pos_stoneComplSet])

/-- Positive Stone subset of `0_A` equals `⦰_{Â}`. -/
@[simp] theorem stonePos_zero (A : SwapAlgebraII.{u}) :
    stonePos A A.zero = strongEmpty (swapCharSetExtIneq A) := by
  rw [← stonePos_congr A.compl_one, stonePos_compl, stoneNeg_one]

/-- Negative Stone subset of `0_A` equals `Â`. -/
@[simp] theorem stoneNeg_zero (A : SwapAlgebraII.{u}) :
    stoneNeg A A.zero = ExtSet.univ (swapCharSetExtIneq A).toBSet := by
  rw [← stoneNeg_congr A.compl_one, stoneNeg_compl, stonePos_one]

/-- Preservation of the global zero: `𝐒𝐭𝐨𝐧𝐞(0_A) = (⦰_{Â}, Â)`. -/
@[simp] theorem stoneComplSet_zero (A : SwapAlgebraII.{u}) :
    stoneComplSet A A.zero = ComplSet.zeroX (swapCharSetExtIneq A) := by
  rw [← stoneComplSet_congr A.compl_one, stoneComplSet_compl, stoneComplSet_one]
  rfl

/-- Positive Stone subset of a binary join `a ∨ b` in a swap algebra of type `(II)`. -/
theorem stonePos_sup (A : SwapAlgebraII.{u}) (a b : A) :
    stonePos A (A.sup a b) =
      (stonePos A a ∩ stonePos A b) ∪ (stonePos A a ∩ stoneNeg A b) ∪
        (stoneNeg A a ∩ stonePos A b) := by
  ext f
  constructor
  · rintro ⟨hab, hfab⟩
    obtain ⟨ha, hb⟩ := f.dom_isField.sup_mem_iff.mp hab
    rcases (twoSup_eq_one_iff _ _).mp ((SwapChar.apply_sup f a b hab).symm.trans hfab) with
      ha1 | hb1
    · rcases twoElem_dichotomy (f.apply b hb) with hb0 | hb1
      · exact Or.inl (Or.inr ⟨⟨ha, ha1⟩, ⟨hb, hb0⟩⟩)
      · exact Or.inl (Or.inl ⟨⟨ha, ha1⟩, ⟨hb, hb1⟩⟩)
    · rcases twoElem_dichotomy (f.apply a ha) with ha0 | ha1
      · exact Or.inr ⟨⟨ha, ha0⟩, ⟨hb, hb1⟩⟩
      · exact Or.inl (Or.inl ⟨⟨ha, ha1⟩, ⟨hb, hb1⟩⟩)
  · rintro ((⟨⟨ha, ha1⟩, ⟨hb, _⟩⟩ | ⟨⟨ha, ha1⟩, ⟨hb, _⟩⟩) | ⟨⟨ha, _⟩, ⟨hb, hb1⟩⟩)
    · exact ⟨f.dom_isField.sup_mem ha hb,
        (SwapChar.apply_sup f a b _).trans ((twoSup_eq_one_iff _ _).mpr (Or.inl ha1))⟩
    · exact ⟨f.dom_isField.sup_mem ha hb,
        (SwapChar.apply_sup f a b _).trans ((twoSup_eq_one_iff _ _).mpr (Or.inl ha1))⟩
    · exact ⟨f.dom_isField.sup_mem ha hb,
        (SwapChar.apply_sup f a b _).trans ((twoSup_eq_one_iff _ _).mpr (Or.inr hb1))⟩

/-- Negative Stone subset of a binary join: `Stone⁰(a ∨ b) = Stone⁰(a) ∩ Stone⁰(b)`. -/
theorem stoneNeg_sup (A : SwapAlgebraII.{u}) (a b : A) :
    stoneNeg A (A.sup a b) = stoneNeg A a ∩ stoneNeg A b := by
  ext f
  constructor
  · rintro ⟨hab, hfab⟩
    obtain ⟨ha, hb⟩ := f.dom_isField.sup_mem_iff.mp hab
    obtain ⟨ha0, hb0⟩ :=
      (twoSup_eq_zero_iff _ _).mp ((SwapChar.apply_sup f a b hab).symm.trans hfab)
    exact ⟨⟨ha, ha0⟩, ⟨hb, hb0⟩⟩
  · rintro ⟨⟨ha, ha0⟩, ⟨hb, hb0⟩⟩
    exact ⟨f.dom_isField.sup_mem ha hb,
      (SwapChar.apply_sup f a b _).trans ((twoSup_eq_zero_iff _ _).mpr ⟨ha0, hb0⟩)⟩

/-- Preservation of binary join: `𝐒𝐭𝐨𝐧𝐞(a ∨ b) = 𝐒𝐭𝐨𝐧𝐞(a) ⊔ 𝐒𝐭𝐨𝐧𝐞(b)`. -/
@[simp] theorem stoneComplSet_sup (A : SwapAlgebraII.{u}) (a b : A) :
    stoneComplSet A (A.sup a b) = stoneComplSet A a ⊔ stoneComplSet A b :=
  ComplSet.ext (fun _ ↦ by rw [pos_stoneComplSet, stonePos_sup, ComplSet.pos_sup,
      pos_stoneComplSet, neg_stoneComplSet, pos_stoneComplSet, neg_stoneComplSet])
    (fun _ ↦ by rw [neg_stoneComplSet, stoneNeg_sup, ComplSet.neg_sup,
      neg_stoneComplSet, neg_stoneComplSet])

/-- Preservation of binary meet: `𝐒𝐭𝐨𝐧𝐞(a ∧ b) = 𝐒𝐭𝐨𝐧𝐞(a) ⊓ 𝐒𝐭𝐨𝐧𝐞(b)`. -/
@[simp] theorem stoneComplSet_inf (A : SwapAlgebraII.{u}) (a b : A) :
    stoneComplSet A (A.inf a b) = stoneComplSet A a ⊓ stoneComplSet A b := by
  have heq : A.eqv (A.inf a b) (A.compl (A.sup (A.compl a) (A.compl b))) :=
    A.eqv_trans (A.eqv_symm (A.compl_compl (A.inf a b))) (A.compl_congr (A.compl_inf a b))
  rw [stoneComplSet_congr heq, stoneComplSet_compl, stoneComplSet_sup, stoneComplSet_compl,
    stoneComplSet_compl]
  refine ComplSet.ext (fun f ↦ ?_) (fun f ↦ ?_)
  · simp only [ComplSet.pos_compl, ComplSet.neg_sup, ComplSet.neg_compl, ComplSet.pos_inf]
  · simp only [ComplSet.neg_compl, ComplSet.pos_sup, ComplSet.pos_compl, ComplSet.neg_inf]
    change (_ ∧ _ ∨ _ ∧ _) ∨ _ ∧ _ ↔ (_ ∧ _ ∨ _ ∧ _) ∨ _ ∧ _
    tauto

/-- Preservation of local units: `𝐒𝐭𝐨𝐧𝐞(1_a) = 1_{𝐒𝐭𝐨𝐧𝐞(a)}`. -/
@[simp] theorem stoneComplSet_oneOf (A : SwapAlgebraII.{u}) (a : A) :
    stoneComplSet A (A.oneOf a) = ComplSet.oneOf (stoneComplSet A a) := by
  rw [← stoneComplSet_congr (A.sup_compl_self a), stoneComplSet_sup, stoneComplSet_compl,
    (ComplSet.sup_and_inf_compl_self (stoneComplSet A a)).1]

/-- Preservation of local zeros: `𝐒𝐭𝐨𝐧𝐞(0_a) = 0_{𝐒𝐭𝐨𝐧𝐞(a)}`. -/
@[simp] theorem stoneComplSet_zeroOf (A : SwapAlgebraII.{u}) (a : A) :
    stoneComplSet A (A.zeroOf a) = ComplSet.zeroOf (stoneComplSet A a) := by
  rw [← stoneComplSet_congr (A.inf_compl_self a), stoneComplSet_inf, stoneComplSet_compl,
    (ComplSet.sup_and_inf_compl_self (stoneComplSet A a)).2]

/-- In `ℰ^)( (X)`, swap-algebra totality `IsTotalElem` coincides with `ComplSet.IsTotal`. -/
@[simp] theorem complSetSwapAlgebraII_isTotalElem_iff (X : SetExtIneq.{u}) [Nonempty X]
    (C : ComplSet X.toSetIneq) :
    (complSetSwapAlgebraII X).IsTotalElem C ↔ C.IsTotal := by
  change ComplSet.Eqv (ComplSet.oneOf C) (ComplSet.oneX X) ↔ C.IsTotal
  rw [← ComplSet.ext_iff_eqv, ComplSet.isTotal_iff_oneOf_eq_oneX]

/-- Every total element `a ∈ T(A)` maps to a total complemented subset `𝐒𝐭𝐨𝐧𝐞(a)`. -/
theorem stoneComplSet_isTotal_of_isTotalElem {A : SwapAlgebraII.{u}} {a : A}
    (ha : A.IsTotalElem a) : (stoneComplSet A a).IsTotal := by
  rw [ComplSet.isTotal_iff_oneOf_eq_oneX, ← stoneComplSet_oneOf, stoneComplSet_congr ha,
    stoneComplSet_one]

/-- Every element of a setoid Boolean algebra `B` maps to a total complemented subset under
`stoneComplSet B.toSwapAlgebraII`. -/
theorem stoneComplSet_isTotal_boolean (B : SetoidBooleanAlgebra.{u}) (a : B) :
    (stoneComplSet B.toSwapAlgebraII a).IsTotal :=
  stoneComplSet_isTotal_of_isTotalElem (B.eqv_refl B.one)

/-! ### The Stone representation theorem -/

/-- Total swap homomorphism `𝐒𝐭𝐨𝐧𝐞 : A → ℰ^)( (Â)` when `A` admits at least one swap character. -/
def stoneHom (A : SwapAlgebraII.{u}) [Nonempty (SwapChar A)] :
    TotalSwapHom A (complSetSwapAlgebraII (swapCharSetExtIneq A)) where
  toBMap := stoneBMap A
  map_one' := ComplSet.ext_iff_eqv.mp (stoneComplSet_one A)
  map_compl' a := ComplSet.ext_iff_eqv.mp (stoneComplSet_compl A a)
  map_sup' a b := ComplSet.ext_iff_eqv.mp (stoneComplSet_sup A a b)

/-- Evaluation of `stoneHom A` at `a ∈ A`. -/
@[simp] theorem stoneHom_apply (A : SwapAlgebraII.{u}) [Nonempty (SwapChar A)] (a : A) :
    stoneHom A a = stoneComplSet A a := rfl

/-- Whenever `A` is separated, `stoneBMap A` is a Bishop embedding. -/
theorem stoneBMap_isEmbedding {A : SwapAlgebraII.{u}} (hsep : A.IsSeparated) :
    (stoneBMap A).IsEmbedding := by
  intro a b hab
  have hEq : stoneComplSet A a = stoneComplSet A b := ComplSet.ext_iff_eqv.mpr hab
  have hpos := ExtSet.ext_iff_eqv.mp (congrArg ComplSet.pos hEq)
  have hneg := ExtSet.ext_iff_eqv.mp (congrArg ComplSet.neg hEq)
  refine hsep fun f ↦ ⟨fun ha ↦ ?_, fun hb ↦ ?_, fun ha _ ↦ ?_⟩
  · rcases twoElem_dichotomy (f.apply a ha) with h0 | h1
    · exact (hneg.1 ⟨ha, h0⟩).1
    · exact (hpos.1 ⟨ha, h1⟩).1
  · rcases twoElem_dichotomy (f.apply b hb) with h0 | h1
    · exact (hneg.2 ⟨hb, h0⟩).1
    · exact (hpos.2 ⟨hb, h1⟩).1
  · rcases twoElem_dichotomy (f.apply a ha) with h0 | h1
    · obtain ⟨_, hfb⟩ : f ∈ stoneNeg A b := hneg.1 ⟨ha, h0⟩
      exact (twoSet_eqv_eq _ _).mpr (h0.trans hfb.symm)
    · obtain ⟨_, hfb⟩ : f ∈ stonePos A b := hpos.1 ⟨ha, h1⟩
      exact (twoSet_eqv_eq _ _).mpr (h1.trans hfb.symm)

/-- When `A` is separated, `stoneHom A` is a total swap embedding. -/
theorem stoneHom_isEmbedding {A : SwapAlgebraII.{u}} [Nonempty (SwapChar A)]
    (hsep : A.IsSeparated) : (stoneHom A).IsEmbedding :=
  stoneBMap_isEmbedding hsep

/-- In a separated swap algebra `A` of type `(II)`, `𝐒𝐭𝐨𝐧𝐞(a)` is total if and only if `a` is a
total element of `A`. -/
theorem stoneComplSet_isTotal_iff_of_isSeparated {A : SwapAlgebraII.{u}}
    (hsep : A.IsSeparated) (a : A) :
    (stoneComplSet A a).IsTotal ↔ A.IsTotalElem a :=
  ⟨fun htot ↦ stoneBMap_isEmbedding hsep <| ComplSet.ext_iff_eqv.mp <| by
    rw [stoneBMap_apply, stoneBMap_apply, stoneComplSet_oneOf, stoneComplSet_one,
      ← ComplSet.isTotal_iff_oneOf_eq_oneX]; exact htot,
   stoneComplSet_isTotal_of_isTotalElem⟩

/-- Stone representation theorem for separated swap algebras of type `(II)`: for every separated
swap algebra `A` of type `(II)`, `ℰ^)( (Â)` is a separated swap algebra of type `(II)` and
`stoneHom A` is a total swap embedding mapping `a ↦ 𝐒𝐭𝐨𝐧𝐞(a)`. -/
theorem stone_representation {A : SwapAlgebraII.{u}} (hsep : A.IsSeparated) :
    (@complSetSwapAlgebraII (swapCharSetExtIneq A) hsep.nonempty_swapChar).IsSeparated ∧
      (@stoneHom A hsep.nonempty_swapChar).IsEmbedding ∧
      ∀ a : A, @stoneHom A hsep.nonempty_swapChar a = stoneComplSet A a := by
  have := hsep.nonempty_swapChar
  exact ⟨complSetSwapAlgebraII_isSeparated (swapCharSetExtIneq A),
    stoneHom_isEmbedding hsep, fun _ ↦ rfl⟩

/-! ### Failure of type-`(I)` join preservation -/

/-- One-way inclusion `Stone¹(a ∨ b) ⊆ Stone¹(a) ∪ Stone¹(b)` for any swap algebra `A` of type
`(II)`. -/
theorem stonePos_sup_subset_union (A : SwapAlgebraII.{u}) (a b : A) :
    stonePos A (A.sup a b) ⊆ stonePos A a ∪ stonePos A b := by
  rw [stonePos_sup]
  rintro f ((⟨ha, _⟩ | ⟨ha, _⟩) | ⟨_, hb⟩)
  · exact Or.inl ha
  · exact Or.inl ha
  · exact Or.inr hb

/-- Inclusion `𝐒𝐭𝐨𝐧𝐞(a ∨ b) ≤ 𝐒𝐭𝐨𝐧𝐞(a) ∪₁ 𝐒𝐭𝐨𝐧𝐞(b)` with respect to the type-`(I)` join `union1`
of complemented subsets. -/
theorem stoneComplSet_sup_le_union1 (A : SwapAlgebraII.{u}) (a b : A) :
    stoneComplSet A (A.sup a b) ≤ (stoneComplSet A a).union1 (stoneComplSet A b) :=
  ⟨stonePos_sup_subset_union A a b, (ExtSet.ext_iff_eqv.mp (stoneNeg_sup A a b)).2⟩

/-- Explicit counterexample on `A = ℰ^)( (Bool)` showing that `Stone¹(a) ∪ Stone¹(b)` is not
contained in `Stone¹(a ∨ b)` and `𝐒𝐭𝐨𝐧𝐞(a) ∪₁ 𝐒𝐭𝐨𝐧𝐞(b) ≠ 𝐒𝐭𝐨𝐧𝐞(a ∨ b)`, because swap characters
are genuinely partial. -/
theorem exists_stonePos_union_not_subset_sup :
    let A := complSetSwapAlgebraII (SetExtIneq.ofType Bool)
    ∃ a b : A,
      ¬ (stonePos A a ∪ stonePos A b ⊆ stonePos A (A.sup a b)) ∧
        (stoneComplSet A a).union1 (stoneComplSet A b) ≠ stoneComplSet A (A.sup a b) := by
  let X := SetExtIneq.ofType Bool
  let A := complSetSwapAlgebraII X
  let a : ComplSet X.toSetIneq := pointSepComplSet X true
  let b : ComplSet X.toSetIneq :=
    ⟨ExtSet.singleton X.toBSet false, strongEmpty X,
      fun _ _ y hy ↦ False.elim (X.not_ineq_self y hy)⟩
  let f : SwapChar A := pointedSwapChar X true
  have hfa : f ∈ stonePos A a :=
    ⟨Or.inl rfl, pointedSwapChar_apply_of_mem_pos X true a (Or.inl rfl) rfl⟩
  have hfb_not_dom : b ∉ f.dom := by
    rintro (hpos | hneg)
    · exact Bool.noConfusion hpos
    · exact hneg rfl
  have hnot_sub : ¬ (stonePos A a ∪ stonePos A b ⊆ stonePos A (A.sup a b)) := by
    intro hsub
    obtain ⟨hab, _⟩ := hsub (Or.inl hfa)
    exact hfb_not_dom (f.dom_isField.sup_mem_iff.mp hab).2
  refine ⟨a, b, hnot_sub, fun heq ↦ hnot_sub ?_⟩
  have hpos_eq : stonePos A a ∪ stonePos A b = stonePos A (A.sup a b) :=
    congrArg ComplSet.pos heq
  exact hpos_eq ▸ fun _ hf ↦ hf

/-! ### Minimal-logic refinement for Boolean inequalities -/

/-- Minimal-logic proof of `⦰_{Â} ⊆ Stone⁰(1_A)` using the Boolean inequality laws on `A` and
`𝔻2` without `False.elim`: `a ≠_A a` yields `0_A =_A 1_A` via `BoolIneqSet.bool2` so
`0 =_{𝔻2} g(0_A) =_{𝔻2} g(1_A) =_{𝔻2} 1`, while `g(a) ≠_{𝔻2} g(a)` yields `1 =_{𝔻2} 0` by
dichotomy on `𝔻2` and minimal-logic disjunctive syllogism. -/
theorem strongEmpty_subset_stoneNeg_one_min (A : SwapAlgebraII.{u}) :
    strongEmpty (swapCharSetExtIneq A) ⊆ stoneNeg A A.one := by
  intro g hg
  have h1A : A.one ∈ g.dom := g.dom_isField.one_mem
  have h0A : A.zero ∈ g.dom := g.dom_isField.zero_mem
  have hbot2 : twoSet.eqv twoOne twoZero := by
    rcases hg with ⟨a, ⟨ha, hcompl⟩ | ⟨ha, hcompl⟩ | ⟨ha₁, ha₂, hne⟩⟩
    · have hbotA : A.eqv A.zero A.one := A.toBoolIneqSet.bool2 (A.eqv_refl a) (hcompl ha)
      exact twoSet.eqv_trans (twoSet.eqv_symm (g.map_one h1A))
        (twoSet.eqv_trans (g.apply_eqv h1A h0A (A.eqv_symm hbotA)) (g.map_zero h0A))
    · have hbotA : A.eqv A.zero A.one := A.toBoolIneqSet.bool2 (A.eqv_refl a) (hcompl ha)
      exact twoSet.eqv_trans (twoSet.eqv_symm (g.map_one h1A))
        (twoSet.eqv_trans (g.apply_eqv h1A h0A (A.eqv_symm hbotA)) (g.map_zero h0A))
    · have hne' : twoSet.ineq (g.apply a ha₁) (g.apply a ha₁) := hne
      rcases twoElem_dichotomy (g.apply a ha₁) with hg0 | hg1
      · have hg0_eqv : twoSet.eqv (g.apply a ha₁) twoZero := (twoSet_eqv_eq _ _).mpr hg0
        have hne0 : twoBoolIneq.ineq (g.apply a ha₁) twoZero :=
          twoSet.ineq_congr (twoSet.eqv_refl _) hg0_eqv hne'
        have hg1_eqv : twoSet.eqv (g.apply a ha₁) twoOne :=
          twoBoolIneq.toMinBoolIneqSet.or_resolve_left_of_botX_imp
            (fun hbot ↦ twoSet.eqv_trans hg0_eqv hbot)
            ⟨Or.inl hg0_eqv, fun hp ↦ twoBoolIneq.bool2 hp hne0⟩
        exact twoSet.eqv_trans (twoSet.eqv_symm hg1_eqv) hg0_eqv
      · have hg1_eqv : twoSet.eqv (g.apply a ha₁) twoOne := (twoSet_eqv_eq _ _).mpr hg1
        have hne1 : twoBoolIneq.ineq (g.apply a ha₁) twoOne :=
          twoSet.ineq_congr (twoSet.eqv_refl _) hg1_eqv hne'
        have hg0_eqv : twoSet.eqv (g.apply a ha₁) twoZero :=
          twoBoolIneq.toMinBoolIneqSet.or_resolve_left_of_botX_imp
            (fun hbot ↦ twoSet.eqv_trans hg1_eqv (twoSet.eqv_symm hbot))
            ⟨Or.inl hg1_eqv, fun hp ↦ twoBoolIneq.bool2 hp hne1⟩
        exact twoSet.eqv_trans (twoSet.eqv_symm hg1_eqv) hg0_eqv
  exact ⟨h1A, (twoSet_eqv_eq _ _).mp (twoSet.eqv_trans (g.map_one h1A) hbot2)⟩

/-- Minimal-logic swap algebra of type `(II)` over a `MinBoolIneqSet`, omitting `Ineq1` so that
implications from `0_A =_A 1_A` hold genuinely without `False.elim`. -/
structure MinSwapAlgebraII : Type (u + 1) extends MinBoolIneqSet.{u} where
  /-- Join operation `a ∨ b`. -/
  sup : carrier → carrier → carrier
  /-- Meet operation `a ∧ b`. -/
  inf : carrier → carrier → carrier
  /-- Swap complement `-a`. -/
  compl : carrier → carrier
  /-- Local zero `0_a`. -/
  zeroOf : carrier → carrier
  /-- Local unit `1_a`. -/
  oneOf : carrier → carrier
  /-- Setoid congruence of `sup`. -/
  sup_congr : ∀ ⦃a a' b b' : carrier⦄, toBSet.eqv a a' → toBSet.eqv b b' →
    toBSet.eqv (sup a b) (sup a' b')
  /-- Setoid congruence of `inf`. -/
  inf_congr : ∀ ⦃a a' b b' : carrier⦄, toBSet.eqv a a' → toBSet.eqv b b' →
    toBSet.eqv (inf a b) (inf a' b')
  /-- Setoid congruence of `compl`. -/
  compl_congr : ∀ ⦃a a' : carrier⦄, toBSet.eqv a a' → toBSet.eqv (compl a) (compl a')
  /-- Setoid congruence of `zeroOf`. -/
  zeroOf_congr : ∀ ⦃a a' : carrier⦄, toBSet.eqv a a' → toBSet.eqv (zeroOf a) (zeroOf a')
  /-- Setoid congruence of `oneOf`. -/
  oneOf_congr : ∀ ⦃a a' : carrier⦄, toBSet.eqv a a' → toBSet.eqv (oneOf a) (oneOf a')
  /-- Idempotence `a ∨ a =_A a`. -/
  sup_idem : ∀ a : carrier, toBSet.eqv (sup a a) a
  /-- Commutativity `a ∨ b =_A b ∨ a`. -/
  sup_comm : ∀ a b : carrier, toBSet.eqv (sup a b) (sup b a)
  /-- Associativity `a ∨ (b ∨ c) =_A (a ∨ b) ∨ c`. -/
  sup_assoc : ∀ a b c : carrier, toBSet.eqv (sup a (sup b c)) (sup (sup a b) c)
  /-- Left distributivity `a ∨ (b ∧ c) =_A (a ∨ b) ∧ (a ∨ c)`. -/
  sup_inf_left : ∀ a b c : carrier, toBSet.eqv (sup a (inf b c)) (inf (sup a b) (sup a c))
  /-- Complement of zero `-0 =_A 1`. -/
  compl_zero : toBSet.eqv (compl zero) one
  /-- Involution `-(-a) =_A a`. -/
  compl_compl : ∀ a : carrier, toBSet.eqv (compl (compl a)) a
  /-- De Morgan law `-(a ∨ b) =_A (-a) ∧ (-b)`. -/
  compl_sup : ∀ a b : carrier, toBSet.eqv (compl (sup a b)) (inf (compl a) (compl b))
  /-- Local excluded middle `a ∨ (-a) =_A 1_a`. -/
  sup_compl_self : ∀ a : carrier, toBSet.eqv (sup a (compl a)) (oneOf a)
  /-- Local non-contradiction `a ∧ (-a) =_A 0_a`. -/
  inf_compl_self : ∀ a : carrier, toBSet.eqv (inf a (compl a)) (zeroOf a)
  /-- Global zero neutrality `0 ∨ a =_A a`. -/
  zero_sup : ∀ a : carrier, toBSet.eqv (sup zero a) a
  /-- Local zero neutrality `0_a ∨ a =_A a`. -/
  zeroOf_sup : ∀ a : carrier, toBSet.eqv (sup (zeroOf a) a) a
  /-- Type-`(II)` compatibility `0_a ∨ b =_A 1_a ∧ b`. -/
  zeroOf_sup_eq_oneOf_inf : ∀ a b : carrier, toBSet.eqv (sup (zeroOf a) b) (inf (oneOf a) b)

/-- Coercion from `MinSwapAlgebraII` to its underlying carrier type. -/
instance instCoeSortMinSwapAlgebraII : CoeSort MinSwapAlgebraII.{u} (Type u) :=
  ⟨fun A ↦ A.carrier⟩

/-- Complement of unit `-1 =_A 0` in a minimal-logic swap algebra of type `(II)`. -/
theorem MinSwapAlgebraII.compl_one (A : MinSwapAlgebraII.{u}) : A.eqv (A.compl A.one) A.zero :=
  A.eqv_trans (A.compl_congr (A.eqv_symm A.compl_zero)) (A.compl_compl A.zero)

/-- Forgetful projection from an intuitionistic `SwapAlgebraII` to `MinSwapAlgebraII`. -/
abbrev SwapAlgebraII.toMinSwapAlgebraII (A : SwapAlgebraII.{u}) : MinSwapAlgebraII.{u} where
  toMinBoolIneqSet := A.toBoolIneqSet.toMinBoolIneqSet
  sup := A.sup
  inf := A.inf
  compl := A.compl
  zeroOf := A.zeroOf
  oneOf := A.oneOf
  sup_congr := A.sup_congr
  inf_congr := A.inf_congr
  compl_congr := A.compl_congr
  zeroOf_congr := A.zeroOf_congr
  oneOf_congr := A.oneOf_congr
  sup_idem := A.sup_idem
  sup_comm := A.sup_comm
  sup_assoc := A.sup_assoc
  sup_inf_left := A.sup_inf_left
  compl_zero := A.compl_zero
  compl_compl := A.compl_compl
  compl_sup := A.compl_sup
  sup_compl_self := A.sup_compl_self
  inf_compl_self := A.inf_compl_self
  zero_sup := A.zero_sup
  zeroOf_sup := A.zeroOf_sup
  zeroOf_sup_eq_oneOf_inf := A.zeroOf_sup_eq_oneOf_inf

/-- Non-vacuous `MinSwapAlgebraII` over `unitMinBoolIneqSet`, satisfying `botX` while omitting
`Ineq1`. -/
def unitMinSwapAlgebraII : MinSwapAlgebraII.{u} where
  toMinBoolIneqSet := unitMinBoolIneqSet.{u}
  sup _ _ := PUnit.unit
  inf _ _ := PUnit.unit
  compl _ := PUnit.unit
  zeroOf _ := PUnit.unit
  oneOf _ := PUnit.unit
  sup_congr _ _ _ _ _ _ := trivial
  inf_congr _ _ _ _ _ _ := trivial
  compl_congr _ _ _ := trivial
  zeroOf_congr _ _ _ := trivial
  oneOf_congr _ _ _ := trivial
  sup_idem _ := trivial
  sup_comm _ _ := trivial
  sup_assoc _ _ _ := trivial
  sup_inf_left _ _ _ := trivial
  compl_zero := trivial
  compl_compl _ := trivial
  compl_sup _ _ := trivial
  sup_compl_self _ := trivial
  inf_compl_self _ := trivial
  zero_sup _ := trivial
  zeroOf_sup _ := trivial
  zeroOf_sup_eq_oneOf_inf _ _ := trivial

/-- In `unitMinSwapAlgebraII`, the local bottom `botX` holds while `Ineq1` fails. -/
theorem unitMinSwapAlgebraII_botX_and_not_ineq1 :
    unitMinSwapAlgebraII.{u}.botX ∧
      ¬ Ineq1 unitMinSwapAlgebraII.{u}.toBSet unitMinSwapAlgebraII.{u}.ineq :=
  ⟨unitMinBoolIneqSet_botX, fun h1 ↦ h1 (x := PUnit.unit) (y := PUnit.unit) trivial trivial⟩

/-- Field of elements in a minimal-logic swap algebra `A : MinSwapAlgebraII`. -/
def MinIsFieldOfElems (A : MinSwapAlgebraII.{u}) (F : ExtSet A.toBSet) : Prop :=
  A.one ∈ F ∧ (∀ ⦃a : A⦄, a ∈ F → A.compl a ∈ F) ∧ (∀ ⦃a b : A⦄, A.sup a b ∈ F ↔ a ∈ F ∧ b ∈ F)

/-- Every minimal-logic field of elements contains `0_A` (proved without `False.elim`). -/
theorem MinIsFieldOfElems.zero_mem {A : MinSwapAlgebraII.{u}} {F : ExtSet A.toBSet}
    (hF : MinIsFieldOfElems A F) : A.zero ∈ F :=
  F.mem_of_eqv A.compl_one (hF.2.1 hF.1)

/-- Strongly extensional partial swap homomorphism between minimal-logic swap algebras of type
`(II)`. -/
structure MinPartSwapHom (A : MinSwapAlgebraII.{u}) (C : MinSwapAlgebraII.{v}) :
    Type (max u v) extends PartialMap A.toBSet C.toBSet where
  /-- Strong extensionality of `toPartialMap` with respect to `≠_C` and `≠_A`. -/
  str_ext' : ∀ ⦃a b : A⦄ (ha : a ∈ dom) (hb : b ∈ dom),
    C.ineq (toPartialMap.apply a ha) (toPartialMap.apply b hb) → A.ineq a b
  /-- The domain `dom` is a field of elements in `A`. -/
  dom_isField : MinIsFieldOfElems A dom
  /-- Preservation of `1`. -/
  map_one' : ∀ h1 : A.one ∈ dom, C.eqv (toPartialMap.apply A.one h1) C.one
  /-- Preservation of `-`. -/
  map_compl' : ∀ (a : A) (ha : a ∈ dom) (hca : A.compl a ∈ dom),
    C.eqv (toPartialMap.apply (A.compl a) hca) (C.compl (toPartialMap.apply a ha))
  /-- Preservation of `∨`. -/
  map_sup' : ∀ (a b : A) (ha : a ∈ dom) (hb : b ∈ dom) (hab : A.sup a b ∈ dom),
    C.eqv (toPartialMap.apply (A.sup a b) hab)
      (C.sup (toPartialMap.apply a ha) (toPartialMap.apply b hb))

/-- Evaluation of a `MinPartSwapHom` at an element `a ∈ dom(g)`. -/
def MinPartSwapHom.apply {A : MinSwapAlgebraII.{u}} {C : MinSwapAlgebraII.{v}}
    (g : MinPartSwapHom A C) (a : A) (ha : a ∈ g.dom) : C :=
  g.toPartialMap.apply a ha

/-- Preservation of `0` by a `MinPartSwapHom` (proved without `False.elim`). -/
theorem MinPartSwapHom.map_zero {A : MinSwapAlgebraII.{u}} {C : MinSwapAlgebraII.{v}}
    (g : MinPartSwapHom A C) (h0 : A.zero ∈ g.dom) :
    C.eqv (g.apply A.zero h0) C.zero := by
  have h1 : A.one ∈ g.dom := g.dom_isField.1
  have hc1 : A.compl A.one ∈ g.dom := g.dom_isField.2.1 h1
  exact C.eqv_trans (g.toPartialMap.apply_eqv h0 hc1 (A.eqv_symm A.compl_one))
    (C.eqv_trans (g.map_compl' A.one h1 hc1)
      (C.eqv_trans (C.compl_congr (g.map_one' h1)) C.compl_one))

/-- Identity minimal-logic partial swap homomorphism on `A : MinSwapAlgebraII`. -/
def MinPartSwapHom.id (A : MinSwapAlgebraII.{u}) : MinPartSwapHom A A where
  toPartialMap := PartialMap.id A.toBSet
  str_ext' _ _ _ _ h := h
  dom_isField := ⟨A.eqv_refl A.one, fun a _ ↦ A.eqv_refl (A.compl a),
    fun a b ↦ ⟨fun _ ↦ ⟨A.eqv_refl a, A.eqv_refl b⟩, fun _ ↦ A.eqv_refl (A.sup a b)⟩⟩
  map_one' _ := A.eqv_refl A.one
  map_compl' a _ _ := A.eqv_refl (A.compl a)
  map_sup' a b _ _ _ := A.eqv_refl (A.sup a b)

/-- Minimal-logic swap character on `A : MinSwapAlgebraII` valued in `𝔻2`. -/
abbrev MinSwapChar (A : MinSwapAlgebraII.{u}) : Type u :=
  MinPartSwapHom A twoSwapAlgebraII.toMinSwapAlgebraII

/-- Forgetful conversion from `SwapChar A` to `MinSwapChar A.toMinSwapAlgebraII`. -/
def SwapChar.toMinSwapChar {A : SwapAlgebraII.{u}} (f : SwapChar A) :
    MinSwapChar A.toMinSwapAlgebraII where
  toPartialMap := f.toPartialMap
  str_ext' _ _ ha hb h := f.str_ext ha hb h
  dom_isField := f.dom_isField
  map_one' := f.map_one'
  map_compl' := f.map_compl'
  map_sup' := f.map_sup'

/-- Genuine minimal-logic proof (over `MinSwapAlgebraII` without `Ineq1` and without `False.elim`)
that self-inequality of `g : MinPartSwapHom A C` implies `1_A ∈ dom(g)` and `g(1_A) =_C 0_C`. -/
theorem MinPartSwapHom.one_mem_and_apply_one_eqv_zero_of_self_ineq
    {A : MinSwapAlgebraII.{u}} {C : MinSwapAlgebraII.{v}} (g : MinPartSwapHom A C)
    (hg : ∃ a : A, ∃ ha : a ∈ g.dom,
      (∀ ⦃b : A⦄, b ∈ g.dom → A.ineq a b) ∨ C.ineq (g.apply a ha) (g.apply a ha)) :
    A.one ∈ g.dom ∧ ∀ h1 : A.one ∈ g.dom, C.eqv (g.apply A.one h1) C.zero := by
  have h1 : A.one ∈ g.dom := g.dom_isField.1
  have h0 : A.zero ∈ g.dom := g.dom_isField.zero_mem
  rcases hg with ⟨a, ha, hdom | hval⟩
  · have hbot : A.eqv A.zero A.one := A.bool2 (A.eqv_refl a) (hdom ha)
    exact ⟨h1, fun h1' ↦ C.eqv_trans
      (g.toPartialMap.apply_eqv h1' h0 (A.eqv_symm hbot)) (g.map_zero h0)⟩
  · have hbot : A.eqv A.zero A.one := A.bool2 (A.eqv_refl a) (g.str_ext' ha ha hval)
    exact ⟨h1, fun h1' ↦ C.eqv_trans
      (g.toPartialMap.apply_eqv h1' h0 (A.eqv_symm hbot)) (g.map_zero h0)⟩

/-- Genuine `MinBoolIneqSet`-level minimal-logic theorem (without `Ineq1` and without
`False.elim`): for any `A : MinSwapAlgebraII` and `g : MinSwapChar A`, self-inequality `g ≠ g`
implies `1_A ∈ dom(g)` and `twoSet.eqv (g(1_A)) twoZero`. -/
theorem MinSwapChar.one_mem_and_apply_one_eqv_zero_of_self_ineq
    {A : MinSwapAlgebraII.{u}} (g : MinSwapChar A)
    (hg : ∃ a : A, ∃ ha : a ∈ g.dom,
      (∀ ⦃b : A⦄, b ∈ g.dom → A.ineq a b) ∨ twoSet.ineq (g.apply a ha) (g.apply a ha)) :
    A.one ∈ g.dom ∧ ∀ h1 : A.one ∈ g.dom, twoSet.eqv (g.apply A.one h1) twoZero :=
  MinPartSwapHom.one_mem_and_apply_one_eqv_zero_of_self_ineq g hg

/-- Non-vacuity witness on `unitMinSwapAlgebraII`: `botX` holds, `MinPartSwapHom.id` satisfies
self-inequality `g ≠ g`, and `one_mem_and_apply_one_eqv_zero_of_self_ineq` applies non-vacuously
with zero `False.elim`. -/
theorem unitMinSwapAlgebraII_self_ineq_witness :
    let A := unitMinSwapAlgebraII.{u}
    let g := MinPartSwapHom.id A
    A.botX ∧
      (∃ a : A, ∃ ha : a ∈ g.dom,
        (∀ ⦃b : A⦄, b ∈ g.dom → A.ineq a b) ∨ A.ineq (g.apply a ha) (g.apply a ha)) ∧
      (A.one ∈ g.dom ∧ ∀ h1 : A.one ∈ g.dom, A.eqv (g.apply A.one h1) A.zero) := by
  let A := unitMinSwapAlgebraII.{u}
  let g := MinPartSwapHom.id A
  have hg : ∃ a : A, ∃ ha : a ∈ g.dom,
      (∀ ⦃b : A⦄, b ∈ g.dom → A.ineq a b) ∨ A.ineq (g.apply a ha) (g.apply a ha) :=
    ⟨PUnit.unit, trivial, Or.inl fun _ _ ↦ trivial⟩
  exact ⟨unitMinBoolIneqSet_botX, hg,
    MinPartSwapHom.one_mem_and_apply_one_eqv_zero_of_self_ineq g hg⟩

end Papers.arxiv_2606_08176

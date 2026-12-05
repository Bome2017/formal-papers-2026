module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan P. Aguilera, Nick Bezhanishvili, Tenyo
   Takahashi, "The Cardinalities of Intervals of Equational Theories and Logics",
   arXiv:2603.27203v2, https://arxiv.org/abs/2603.27203v2, DOI:
   https://doi.org/10.1017/s1755020326101269. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Order.CompactlyGenerated.Basic
public import Mathlib.Order.UpperLower.CompleteLattice
public import Papers.arxiv_2603_27203.EquationalIntervals

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Independent Systems and the Algebraic Chain of Downsets of `ℚ ∩ [0, 1]` (Remark 3.5)

Formalizes the order-theoretic and general-equational ingredients of Remark 3.5 of Aguilera,
Bezhanishvili, and Takahashi (*The Cardinalities of
Intervals of Equational Theories and Logics*, `arXiv:2603.27203v2`):

- **Equational closure and independent systems** (`IsIndependentSystem`): an infinite set `Ψ` of
  equations whose subsets `Ψ' ⊆ Ψ` induce pairwise distinct equational closures
  `EqTheory.closure ((T : Set L.FinEquation) ∪ Ψ')`, implying `2 ^ ℵ₀` many extensions
  `EqTheoryExt T` in any countable language (`IsIndependentSystem.card_extensions_eq_continuum`),
  jointly witnessed non-degenerately by `exists_nondegenerate_isIndependentSystem`.
- **Complete algebraic chain of downsets of `ℚ ∩ [0, 1]`** (`RatUnit`, `LowerSet RatUnit`):
  `LowerSet RatUnit` is totally ordered by inclusion (`lowerSet_ratUnit_le_total`), a completely
  distributive algebraic lattice with compact principal downsets (`isCompactElement_Iic_ratUnit`)
  and compact top (`isCompactElement_top_lowerSet_ratUnit`), of cardinality `2 ^ ℵ₀`
  (`mk_lowerSet_ratUnit_eq_continuum`), order-isomorphic to `UpperSet RatUnit` via complementation
  `U ↦ {q | q ∉ U}` (`upperSetRatUnitOrderIsoLowerSet`).
-/

public section

open FirstOrder FirstOrder.Language Cardinal

namespace Papers.arxiv_2603_27203

universe u v

/-! ### Equational Closure and Independent Systems -/

section IndependentSystems

variable {L : FirstOrder.Language.{u, v}}

/-- Join with an equational closure equals the equational closure of the union. -/
theorem sup_closure_eq_closure_union (T : EqTheory L) (Φ : Set L.FinEquation) :
    T ⊔ EqTheory.closure Φ = EqTheory.closure ((T : Set L.FinEquation) ∪ Φ) := by
  refine le_antisymm (sup_le ?_ (EqTheory.closure_mono Set.subset_union_right)) ?_
  · intro e he
    exact EqTheory.subset_closure _ (Or.inl he)
  · rw [EqTheory.closure_le]
    exact Set.union_subset (SetLike.coe_subset_coe.mpr le_sup_left)
      ((EqTheory.subset_closure Φ).trans (SetLike.coe_subset_coe.mpr le_sup_right))

/-- **Remark 3.5**: an *independent system* extending an equational
theory `T` is an infinite set `Ψ` of equations such that every subset `Ψ' ⊆ Ψ` induces a distinct
equational theory `EqTheory.closure ((T : Set L.FinEquation) ∪ Ψ')`. -/
@[expose] def IsIndependentSystem (T : EqTheory L) (Ψ : Set L.FinEquation) : Prop :=
  Ψ.Infinite ∧
    ∀ ⦃Ψ₁ Ψ₂ : Set L.FinEquation⦄, Ψ₁ ⊆ Ψ → Ψ₂ ⊆ Ψ →
      EqTheory.closure ((T : Set L.FinEquation) ∪ Ψ₁) =
        EqTheory.closure ((T : Set L.FinEquation) ∪ Ψ₂) → Ψ₁ = Ψ₂

theorem isIndependentSystem_def (T : EqTheory L) (Ψ : Set L.FinEquation) :
    IsIndependentSystem T Ψ ↔
      Ψ.Infinite ∧
        ∀ ⦃Ψ₁ Ψ₂ : Set L.FinEquation⦄, Ψ₁ ⊆ Ψ → Ψ₂ ⊆ Ψ →
          EqTheory.closure ((T : Set L.FinEquation) ∪ Ψ₁) =
            EqTheory.closure ((T : Set L.FinEquation) ∪ Ψ₂) → Ψ₁ = Ψ₂ :=
  Iff.rfl

/-- If an equational theory `T` in a countable language admits an independent system `Ψ`, then `T`
has `2 ^ ℵ₀` many extensions. -/
theorem IsIndependentSystem.card_extensions_eq_continuum [Countable (Σ k, L.Functions k)]
    {T : EqTheory L} {Ψ : Set L.FinEquation} (hind : IsIndependentSystem T Ψ) :
    #(EqTheoryExt T) = 2 ^ ℵ₀ := by
  classical
  let eSig : Encodable (Σ k, L.Functions k) := Encodable.ofCountable _
  have : Countable L.FinEquation := (encodeFinEq_injective eSig).countable
  have hΨ_card : #Ψ = ℵ₀ :=
    le_antisymm Cardinal.mk_le_aleph0 (Cardinal.infinite_iff.mp hind.1.to_subtype)
  have hlower : (2 : Cardinal.{u}) ^ ℵ₀ ≤ #(EqTheoryExt T) := by
    let mapSub : Set Ψ → EqTheoryExt T := fun S ↦
      ⟨T ⊔ EqTheory.closure (Subtype.val '' S), le_sup_left⟩
    have hinj : Function.Injective mapSub := by
      intro S₁ S₂ h
      have heq := congrArg EqTheoryExt.val h
      simp only [mapSub, sup_closure_eq_closure_union] at heq
      have hsub := hind.2 (Subtype.coe_image_subset Ψ S₁) (Subtype.coe_image_subset Ψ S₂) heq
      exact Set.image_injective.mpr Subtype.val_injective hsub
    calc (2 : Cardinal.{u}) ^ ℵ₀ = #(Set Ψ) := by rw [Cardinal.mk_set, hΨ_card]
      _ ≤ #(EqTheoryExt T) := Cardinal.mk_le_of_injective hinj
  have hupper : #(EqTheoryExt T) ≤ (2 : Cardinal.{u}) ^ ℵ₀ := by
    have hinj : Function.Injective (fun Θ : EqTheoryExt T ↦ encodeEqTheory eSig Θ.val) :=
      fun Θ₁ Θ₂ h ↦ EqTheoryExt.ext (encodeEqTheory_injective eSig h)
    have hle : Cardinal.lift.{0, u} #(EqTheoryExt T) ≤ Cardinal.lift.{u, 0} #(ℕ → Bool) :=
      Cardinal.lift_mk_le'.mpr ⟨⟨_, hinj⟩⟩
    have hle' : Cardinal.lift.{0, u} #(EqTheoryExt T) ≤ Cardinal.lift.{0, u} (2 ^ ℵ₀) := by
      calc Cardinal.lift.{0, u} #(EqTheoryExt T)
          ≤ Cardinal.lift.{u, 0} #(ℕ → Bool) := hle
        _ = Cardinal.lift.{u, 0} (2 ^ ℵ₀) := by simp
        _ = Cardinal.lift.{0, u} (2 ^ ℵ₀) := by
          simp only [Cardinal.lift_power, Cardinal.lift_ofNat, Cardinal.lift_aleph0]
    exact Cardinal.lift_le.mp hle'
  exact le_antisymm hupper hlower

private abbrev indepWitnessLang : FirstOrder.Language.{0, 0} where
  Functions
    | 1 => Option ℕ
    | _ => Empty
  Relations _ := Empty

private lemma indepWitnessLang_countable :
    Countable (Σ k, indepWitnessLang.Functions k) := by
  let embed : (Σ k, indepWitnessLang.Functions k) → Option ℕ
    | ⟨0, f⟩ => Empty.elim f
    | ⟨1, f⟩ => f
    | ⟨_ + 2, f⟩ => Empty.elim f
  refine Function.Injective.countable (f := embed) ?_
  intro ⟨ka, fa⟩ ⟨kb, fb⟩ h
  rcases ka with _ | _ | ka
  · cases fa
  · rcases kb with _ | _ | kb
    · cases fb
    · dsimp [embed] at h
      subst h
      rfl
    · cases fb
  · cases fa

private abbrev indepWitnessBaseEq : indepWitnessLang.FinEquation :=
  ⟨1, Term.func (l := 1) Option.none ![Term.var 0], Term.var 0⟩

private abbrev indepWitnessEq (n : ℕ) : indepWitnessLang.FinEquation :=
  ⟨1, Term.func (l := 1) (Option.some n) ![Term.var 0], Term.var 0⟩

@[instance_reducible]
private noncomputable def indepWitnessStruct (s : ℕ → Bool) :
    indepWitnessLang.Structure Bool where
  funMap := fun {n} f xs ↦
    match n, f with
    | 1, none => xs 0
    | 1, some k => s k && xs 0
    | 0, f => Empty.elim f
    | _ + 2, f => Empty.elim f
  RelMap r _ := nomatch r

@[instance_reducible]
private noncomputable def indepWitnessNegStruct : indepWitnessLang.Structure Bool where
  funMap := fun {n} f xs ↦
    match n, f with
    | 1, _ => !(xs 0)
    | 0, f => Empty.elim f
    | _ + 2, f => Empty.elim f
  RelMap r _ := nomatch r

private lemma indepWitnessStruct_satisfies_iff (s : ℕ → Bool) (k : ℕ) :
    @SatisfiesEquation indepWitnessLang Bool (indepWitnessStruct s)
      (Fin (indepWitnessEq k).1) (indepWitnessEq k).2.1 (indepWitnessEq k).2.2 ↔
      s k = true := by
  let _ : indepWitnessLang.Structure Bool := indepWitnessStruct s
  rw [satisfiesEquation_iff]
  constructor
  · intro h
    have htrue : (s k && true) = true := h (fun _ ↦ true)
    simpa using htrue
  · intro hsk v
    change (s k && v 0) = v 0
    rw [hsk, Bool.true_and]

private lemma indepWitnessEq_injective : Function.Injective indepWitnessEq := by
  intro m n h
  have hm := (indepWitnessStruct_satisfies_iff (fun k ↦ k == m) m).mpr (beq_self_eq_true m)
  rw [h] at hm
  exact (beq_iff_eq.mp ((indepWitnessStruct_satisfies_iff (fun k ↦ k == m) n).mp hm)).symm

/-- Unconditional non-degenerate witness showing that countable languages admit non-trivial,
consistent equational theories with an independent system and `2 ^ ℵ₀` extensions. -/
theorem exists_nondegenerate_isIndependentSystem :
    ∃ (L : FirstOrder.Language.{0, 0}) (_ : Countable (Σ k, L.Functions k))
      (T : EqTheory L) (Ψ : Set L.FinEquation),
      T ≠ ⊥ ∧ T ≠ ⊤ ∧
      (∃ (M : Type) (s : L.Structure M), Nontrivial M ∧
        ∀ e ∈ T, @SatisfiesEquation L M s (Fin e.1) e.2.1 e.2.2) ∧
      IsIndependentSystem T Ψ ∧ #(EqTheoryExt T) = 2 ^ ℵ₀ := by
  classical
  let _ : Countable (Σ k, indepWitnessLang.Functions k) := indepWitnessLang_countable
  let T : EqTheory indepWitnessLang := EqTheory.closure {indepWitnessBaseEq}
  let Ψ : Set indepWitnessLang.FinEquation := Set.range indepWitnessEq
  have hbase_mem : indepWitnessBaseEq ∈ T := EqTheory.subset_closure _ (Set.mem_singleton _)
  have hstruct_models : ∀ (s : ℕ → Bool) (e : indepWitnessLang.FinEquation),
      e ∈ T → @SatisfiesEquation _ Bool (indepWitnessStruct s) (Fin e.1) e.2.1 e.2.2 := by
    intro s e he
    let _ : indepWitnessLang.Structure Bool := indepWitnessStruct s
    have hd : Derives {indepWitnessBaseEq} e.2.1 e.2.2 :=
      EqTheory.mem_closure_iff.mp he
    refine Derives.sound (E := {indepWitnessBaseEq}) (M := Bool) ?_ hd
    intro e₀ he₀
    rcases Set.mem_singleton_iff.mp he₀ with rfl
    rw [satisfiesEquation_iff]
    intro v
    rfl
  have hT_bot : T ≠ ⊥ := by
    intro hbot
    let _ : indepWitnessLang.Structure Bool := indepWitnessNegStruct
    have hd : Derives (∅ : Set indepWitnessLang.FinEquation)
        indepWitnessBaseEq.2.1 indepWitnessBaseEq.2.2 := by
      have hmem : indepWitnessBaseEq ∈ (⊥ : EqTheory indepWitnessLang) := hbot ▸ hbase_mem
      rwa [EqTheory.bot_eq_closure_empty, EqTheory.mem_closure_iff] at hmem
    have hsat : SatisfiesEquation Bool indepWitnessBaseEq.2.1 indepWitnessBaseEq.2.2 :=
      Derives.sound (E := ∅) (fun _ h ↦ False.elim h) hd
    have htrue := satisfiesEquation_iff.mp hsat (fun _ ↦ true)
    change false = true at htrue
    exact Bool.false_ne_true htrue
  have hT_top : T ≠ ⊤ := by
    intro htop
    let _ : indepWitnessLang.Structure Bool := indepWitnessStruct (fun _ ↦ false)
    have hcol : EqTheory.collapseEquation indepWitnessLang ∈ T :=
      htop ▸ EqTheory.mem_top _
    have hsat := hstruct_models (fun _ ↦ false) _ hcol
    rw [EqTheory.collapseEquation_def, satisfiesEquation_iff] at hsat
    have hne := hsat ![true, false]
    simp [Term.realize] at hne
  have hind : IsIndependentSystem T Ψ := by
    refine ⟨Set.infinite_range_of_injective indepWitnessEq_injective, ?_⟩
    have hsub : ∀ {Ψ₁ Ψ₂ : Set indepWitnessLang.FinEquation},
        Ψ₁ ⊆ Ψ → Ψ₂ ⊆ Ψ →
        EqTheory.closure ((T : Set indepWitnessLang.FinEquation) ∪ Ψ₁) =
          EqTheory.closure ((T : Set indepWitnessLang.FinEquation) ∪ Ψ₂) →
        Ψ₁ ⊆ Ψ₂ := by
      intro Ψ₁ Ψ₂ hΨ₁ hΨ₂ heq e he₁
      rcases hΨ₁ he₁ with ⟨n, rfl⟩
      let s₂ : ℕ → Bool := fun m ↦ decide (indepWitnessEq m ∈ Ψ₂)
      let _ : indepWitnessLang.Structure Bool := indepWitnessStruct s₂
      have hsat_union : ∀ e₀ ∈ (T : Set indepWitnessLang.FinEquation) ∪ Ψ₂,
          SatisfiesEquation Bool e₀.2.1 e₀.2.2 := by
        rintro e₀ (heT | he₂)
        · exact hstruct_models s₂ e₀ heT
        · rcases hΨ₂ he₂ with ⟨m, rfl⟩
          exact (indepWitnessStruct_satisfies_iff s₂ m).mpr (decide_eq_true he₂)
      have hd : Derives ((T : Set indepWitnessLang.FinEquation) ∪ Ψ₂)
          (indepWitnessEq n).2.1 (indepWitnessEq n).2.2 := by
        have hmem : indepWitnessEq n ∈
            EqTheory.closure ((T : Set indepWitnessLang.FinEquation) ∪ Ψ₂) := by
          rw [← heq]
          exact EqTheory.subset_closure _ (Or.inr he₁)
        exact EqTheory.mem_closure_iff.mp hmem
      have hsat : SatisfiesEquation Bool (indepWitnessEq n).2.1 (indepWitnessEq n).2.2 :=
        Derives.sound hsat_union hd
      exact of_decide_eq_true ((indepWitnessStruct_satisfies_iff s₂ n).mp hsat)
    exact fun _ _ hΨ₁ hΨ₂ heq ↦ Set.Subset.antisymm (hsub hΨ₁ hΨ₂ heq) (hsub hΨ₂ hΨ₁ heq.symm)
  refine ⟨indepWitnessLang, indepWitnessLang_countable, T, Ψ, hT_bot, hT_top,
    ⟨Bool, indepWitnessStruct (fun _ ↦ false), inferInstance, hstruct_models (fun _ ↦ false)⟩,
    hind, hind.card_extensions_eq_continuum⟩

end IndependentSystems

/-! ### Complete Algebraic Chain of Downsets of `ℚ ∩ [0, 1]` -/

section DownsetChain

/-- The rational unit interval `S = ℚ ∩ [0, 1]`. -/
abbrev RatUnit : Type := {q : ℚ // 0 ≤ q ∧ q ≤ 1}

/-- The lattice `LowerSet RatUnit` of all downsets in `ℚ ∩ [0, 1]` is totally ordered by
inclusion. -/
theorem lowerSet_ratUnit_le_total (D₁ D₂ : LowerSet RatUnit) : D₁ ≤ D₂ ∨ D₂ ≤ D₁ := by
  classical
  by_cases h : D₁ ≤ D₂
  · exact Or.inl h
  · right
    rw [← LowerSet.coe_subset_coe, Set.not_subset] at h
    obtain ⟨q, hq1, hq2⟩ := h
    intro r hr2
    have hrlt : r < q := by
      by_contra hge
      exact hq2 (D₂.lower (not_lt.mp hge) hr2)
    exact D₁.lower (le_of_lt hrlt) hq1

/-- Every principal downset `LowerSet.Iic q` (`q : RatUnit`) satisfies finite-cover compactness in
`LowerSet RatUnit`. -/
theorem iic_ratUnit_le_finset_sup_of_le_sSup (q : RatUnit) {s : Set (LowerSet RatUnit)}
    (hs : LowerSet.Iic q ≤ sSup s) :
    ∃ t : Finset (LowerSet RatUnit), ↑t ⊆ s ∧ LowerSet.Iic q ≤ Finset.sup t id := by
  have hq : q ∈ (sSup s : LowerSet RatUnit) := hs (LowerSet.mem_Iic_iff.mpr le_rfl)
  change q ∈ ((sSup s : LowerSet RatUnit) : Set RatUnit) at hq
  rw [LowerSet.coe_sSup, Set.mem_iUnion₂] at hq
  obtain ⟨D, hDs, hqD⟩ := hq
  refine ⟨{D}, by simpa using hDs, ?_⟩
  simp only [Finset.sup_singleton, id_eq]
  intro r hr
  exact D.lower (LowerSet.mem_Iic_iff.mp hr) hqD

/-- Every principal downset `LowerSet.Iic q` (`q : RatUnit`) is a compact element of
`LowerSet RatUnit`. -/
theorem isCompactElement_Iic_ratUnit (q : RatUnit) :
    IsCompactElement (LowerSet.Iic q) := by
  intro s u _ _ hlub hle
  rw [← hlub.sSup_eq] at hle
  have hq : q ∈ (sSup s : LowerSet RatUnit) := hle (LowerSet.mem_Iic_iff.mpr le_rfl)
  change q ∈ ((sSup s : LowerSet RatUnit) : Set RatUnit) at hq
  rw [LowerSet.coe_sSup, Set.mem_iUnion₂] at hq
  obtain ⟨D, hDs, hqD⟩ := hq
  refine ⟨D, hDs, fun r hr ↦ D.lower (LowerSet.mem_Iic_iff.mp hr) hqD⟩

/-- The top element `⊤ = LowerSet.Iic ⟨1, _⟩` of `LowerSet RatUnit` is compact. -/
theorem isCompactElement_top_lowerSet_ratUnit :
    IsCompactElement (⊤ : LowerSet RatUnit) := by
  have htop : (⊤ : LowerSet RatUnit) = LowerSet.Iic ⟨1, zero_le_one, le_rfl⟩ := by
    ext q
    exact iff_of_true trivial (LowerSet.mem_Iic_iff.mpr (Subtype.mk_le_mk.mpr q.2.2))
  rw [htop]
  exact isCompactElement_Iic_ratUnit _

/-- Every downset `D : LowerSet RatUnit` is the supremum of the principal downsets below `D`, so
`LowerSet RatUnit` is an algebraic lattice. -/
theorem eq_iSup_Iic_ratUnit (D : LowerSet RatUnit) :
    D = ⨆ (q : RatUnit) (_ : q ∈ D), LowerSet.Iic q := by
  apply le_antisymm
  · intro q hq
    change q ∈ ((⨆ (q : RatUnit) (_ : q ∈ D), LowerSet.Iic q : LowerSet RatUnit) : Set RatUnit)
    rw [LowerSet.coe_iSup, Set.mem_iUnion]
    refine ⟨q, ?_⟩
    rw [LowerSet.coe_iSup, Set.mem_iUnion]
    exact ⟨hq, LowerSet.mem_Iic_iff.mpr le_rfl⟩
  · refine iSup₂_le fun q hq r hr ↦ ?_
    exact D.lower (LowerSet.mem_Iic_iff.mp hr) hq

/-- Cantor ternary cut in `LowerSet RatUnit` associated with `x : ℕ → Bool`. -/
noncomputable def cantorCutDownset (x : ℕ → Bool) : LowerSet RatUnit where
  carrier := {q : RatUnit |
    (q.1 : ℝ) < ∑' n : ℕ, (if x n then (1 : ℝ) else 0) / 3 ^ (n + 1)}
  lower' := by
    intro a b hab hb
    simp only [Set.mem_ofPred_eq] at hb ⊢
    exact lt_of_le_of_lt (by exact_mod_cast hab) hb

private lemma summable_cantor_term (x : ℕ → Bool) :
    Summable fun n : ℕ ↦ (if x n then (1 : ℝ) else 0) / 3 ^ (n + 1) := by
  refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 3 : ℝ) < 1)).mul_left (1 / 3))
  · split_ifs <;> positivity
  · split_ifs
    · simp only [one_div, pow_succ', mul_inv, inv_pow]
      linarith [inv_pos.mpr (by positivity : (0 : ℝ) < 3 ^ n)]
    · simp only [zero_div]
      positivity

private lemma cantor_sum_nonneg (x : ℕ → Bool) :
    0 ≤ ∑' n : ℕ, (if x n then (1 : ℝ) else 0) / 3 ^ (n + 1) :=
  tsum_nonneg fun n ↦ by split_ifs <;> positivity

private lemma cantor_sum_le_half (x : ℕ → Bool) :
    (∑' n : ℕ, (if x n then (1 : ℝ) else 0) / 3 ^ (n + 1)) ≤ 1 / 2 := by
  have hle : (∑' n : ℕ, (if x n then (1 : ℝ) else 0) / 3 ^ (n + 1)) ≤
      ∑' n : ℕ, (1 / 3 : ℝ) * (1 / 3 : ℝ) ^ n := by
    refine (summable_cantor_term x).tsum_le_tsum (fun n ↦ ?_)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
    split_ifs
    · simp [pow_succ', mul_comm]
    · simp only [zero_div]; positivity
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hle
  linarith

theorem cantorCutDownset_injective : Function.Injective cantorCutDownset := by
  classical
  intro x y hxy
  by_contra hne
  have hex : ∃ n : ℕ, x n ≠ y n := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  let m := Nat.find hex
  have hm_ne : x m ≠ y m := Nat.find_spec hex
  have hm_lt : ∀ k < m, x k = y k := fun k hk ↦ by
    by_contra hkne
    exact Nat.find_min hex hk hkne
  suffices hstrict : ∀ (a b : ℕ → Bool), (∀ k < m, a k = b k) → a m = false → b m = true →
      cantorCutDownset a ≠ cantorCutDownset b by
    cases hxm : x m with
    | false =>
      have hym : y m = true := by cases hym' : y m <;> simp_all
      exact hstrict x y hm_lt hxm hym hxy
    | true =>
      have hym : y m = false := by cases hym' : y m <;> simp_all
      exact hstrict y x (fun k hk ↦ (hm_lt k hk).symm) hym hxm hxy.symm
  intro a b hagree ha0 hb1 heq
  let fa : ℕ → ℝ := fun n ↦ (if a n then (1 : ℝ) else 0) / 3 ^ (n + 1)
  let fb : ℕ → ℝ := fun n ↦ (if b n then (1 : ℝ) else 0) / 3 ^ (n + 1)
  have hsum_a := summable_cantor_term a
  have hsum_b := summable_cantor_term b
  have hsplit_a : ∑ i ∈ Finset.range (m + 1), fa i + ∑' k : ℕ, fa (k + (m + 1)) =
      ∑' n : ℕ, fa n := hsum_a.sum_add_tsum_nat_add (m + 1)
  have hsplit_b : ∑ i ∈ Finset.range (m + 1), fb i + ∑' k : ℕ, fb (k + (m + 1)) =
      ∑' n : ℕ, fb n := hsum_b.sum_add_tsum_nat_add (m + 1)
  have hpref : ∑ i ∈ Finset.range (m + 1), fb i =
      (∑ i ∈ Finset.range (m + 1), fa i) + 1 / 3 ^ (m + 1) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hsum_eq : ∑ i ∈ Finset.range m, fb i = ∑ i ∈ Finset.range m, fa i := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp [fa, fb, hagree i (Finset.mem_range.mp hi)]
    simp [fa, fb, ha0, hb1, hsum_eq]
  have htail_a : (∑' k : ℕ, fa (k + (m + 1))) ≤ (1 / 2 : ℝ) / 3 ^ (m + 1) := by
    have hle : (∑' k : ℕ, fa (k + (m + 1))) ≤
        ∑' k : ℕ, ((1 / 3 : ℝ) ^ (m + 2)) * (1 / 3 : ℝ) ^ k := by
      refine (hsum_a.comp_injective (add_left_injective (m + 1))).tsum_le_tsum (fun k ↦ ?_)
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
      dsimp only [fa]
      split_ifs
      · have hpow : (3 : ℝ) ^ (k + (m + 1) + 1) = 3 ^ (m + 2) * 3 ^ k := by
          rw [← pow_add]; congr 1; omega
        rw [hpow]
        simp [one_div, inv_pow, mul_comm]
      · simp only [zero_div]; positivity
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hle
    have hpow : (1 / 3 : ℝ) ^ (m + 2) * (1 - 1 / 3)⁻¹ = (1 / 2 : ℝ) / 3 ^ (m + 1) := by
      rw [pow_succ']
      simp only [one_div, inv_pow]
      ring
    linarith
  have htail_b_nonneg : 0 ≤ ∑' k : ℕ, fb (k + (m + 1)) :=
    tsum_nonneg fun k ↦ by dsimp only [fb]; split_ifs <;> positivity
  have hhalf : (1 / 2 : ℝ) / 3 ^ (m + 1) + (1 / 2 : ℝ) / 3 ^ (m + 1) = 1 / 3 ^ (m + 1) := by ring
  have hgap : (∑' n : ℕ, fa n) + (1 / 2 : ℝ) / 3 ^ (m + 1) ≤ ∑' n : ℕ, fb n := by
    linarith
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) / 3 ^ (m + 1) := by positivity
  obtain ⟨q, hq_lt1, hq_lt2⟩ := exists_rat_btwn (by linarith : ∑' n : ℕ, fa n < ∑' n : ℕ, fb n)
  have hq0 : (0 : ℚ) ≤ q := by
    exact_mod_cast le_trans (cantor_sum_nonneg a) (le_of_lt hq_lt1)
  have hq1 : q ≤ 1 := by
    have hr : (q : ℝ) ≤ 1 :=
      le_trans (le_of_lt hq_lt2) (le_trans (cantor_sum_le_half b) (by norm_num))
    exact_mod_cast hr
  let qu : RatUnit := ⟨q, hq0, hq1⟩
  have hmem_b : qu ∈ cantorCutDownset b := hq_lt2
  have hnmem_a : qu ∉ cantorCutDownset a := not_lt.mpr (le_of_lt hq_lt1)
  rw [← heq] at hmem_b
  exact hnmem_a hmem_b

/-- The chain `LowerSet RatUnit` has cardinality `2 ^ ℵ₀`. -/
theorem mk_lowerSet_ratUnit_eq_continuum : #(LowerSet RatUnit) = 2 ^ ℵ₀ := by
  have hlower : (2 : Cardinal) ^ ℵ₀ ≤ #(LowerSet RatUnit) := by
    calc (2 : Cardinal) ^ ℵ₀ = #(ℕ → Bool) := by simp
      _ ≤ #(LowerSet RatUnit) := Cardinal.mk_le_of_injective cantorCutDownset_injective
  have hupper : #(LowerSet RatUnit) ≤ 2 ^ ℵ₀ := by
    have hinj : Function.Injective (fun D : LowerSet RatUnit ↦ (D : Set RatUnit)) :=
      SetLike.coe_injective
    calc #(LowerSet RatUnit) ≤ #(Set RatUnit) := Cardinal.mk_le_of_injective hinj
      _ = 2 ^ #RatUnit := Cardinal.mk_set
      _ = 2 ^ ℵ₀ := by
        have hrat : #RatUnit = ℵ₀ := by
          refine le_antisymm Cardinal.mk_le_aleph0 ?_
          have hinjN : Function.Injective (fun n : ℕ ↦
              (⟨1 / ((n : ℚ) + 1), by positivity, by
                rw [div_le_one (by positivity)]; linarith⟩ : RatUnit)) := by
            intro m n h
            have hq : (1 : ℚ) / ((m : ℚ) + 1) = 1 / ((n : ℚ) + 1) := congrArg Subtype.val h
            have hmn : (m : ℚ) + 1 = (n : ℚ) + 1 := by
              field_simp at hq
              linarith
            exact_mod_cast add_right_cancel hmn
          simpa using Cardinal.mk_le_of_injective hinjN
        rw [hrat]
  exact le_antisymm hupper hlower

/-- Map an upper set `U` of `ℚ ∩ [0, 1]` to its complement lower set `{q | q ∉ U}`. -/
def upperSetToLowerSet (U : UpperSet RatUnit) : LowerSet RatUnit where
  carrier := {q : RatUnit | q ∉ U}
  lower' := fun _ _ hab hb ha ↦ hb (U.upper hab ha)

/-- Map a lower set `D` of `ℚ ∩ [0, 1]` to its complement upper set `{q | q ∉ D}`. -/
def lowerSetToUpperSet (D : LowerSet RatUnit) : UpperSet RatUnit where
  carrier := {q : RatUnit | q ∉ D}
  upper' := fun _ _ hab ha hb ↦ ha (D.lower hab hb)

/-- Membership in `upperSetToLowerSet U`. -/
@[simp]
theorem mem_upperSetToLowerSet (U : UpperSet RatUnit) (q : RatUnit) :
    q ∈ upperSetToLowerSet U ↔ q ∉ U := Iff.rfl

/-- Membership in `lowerSetToUpperSet D`. -/
@[simp]
theorem mem_lowerSetToUpperSet (D : LowerSet RatUnit) (q : RatUnit) :
    q ∈ lowerSetToUpperSet D ↔ q ∉ D := Iff.rfl

/-- Bijection `UpperSet RatUnit ≃ LowerSet RatUnit` via complement. -/
def upperSetRatUnitEquivLowerSet : UpperSet RatUnit ≃ LowerSet RatUnit where
  toFun := upperSetToLowerSet
  invFun := lowerSetToUpperSet
  left_inv U := by
    apply UpperSet.ext
    ext1 q
    simp
  right_inv D := by
    apply LowerSet.ext
    ext1 q
    simp

/-- Order isomorphism `UpperSet RatUnit ≃o LowerSet RatUnit` via complement. -/
def upperSetRatUnitOrderIsoLowerSet : UpperSet RatUnit ≃o LowerSet RatUnit where
  toEquiv := upperSetRatUnitEquivLowerSet
  map_rel_iff' {U₁ U₂} := by
    constructor
    · intro h q hq2
      by_contra hq1
      exact h hq1 hq2
    · intro h q hq1 hq2
      exact hq1 (h hq2)

end DownsetChain

end Papers.arxiv_2603_27203

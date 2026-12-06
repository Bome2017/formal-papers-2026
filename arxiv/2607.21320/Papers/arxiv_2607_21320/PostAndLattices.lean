module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuliano Rosella, Yale Weiss, "Post
   Completeness in Conditional Logic", arXiv:2607.21320, https://arxiv.org/abs/2607.21320v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Atoms
public import Mathlib.SetTheory.Cardinal.Continuum
public import Papers.arxiv_2607_21320.Syntax
import Mathlib.Order.Zorn

/-!
# Post Completeness, Extension Lattices, and Segerberg–Tarski Criteria

This module formalizes Post completeness, the Post number `ρ(L)`, cardinal bounds, Lindenbaum's
theorem (both unrestricted and rule-preserving), the five complete coatomic lattices of
conditional logic extensions, the Segerberg–Tarski characterization of `ρ(L) = 1`, and
Segerberg's continuum lower bound from countably infinite independent sets of closed formulas
for `arXiv:2607.21320v1` (*Post Completeness in Conditional Logic* by Giuliano Rosella and Yale
Weiss).

## Source correspondence

- Section 3 preamble (`main.tex:259–288`):
  - Definition 7 (`main.tex:264–267`) → `IsPostComplete`, `isPostComplete_iff_ssubset_univ`
  - Definition 8 (`main.tex:269–272`) → `postNumber`
  - Lemma 1 (`main.tex:276–279`) → `postNumber_le_two_pow_aleph0`
  - Lemma 2 (`main.tex:284–287`) → `exists_postComplete_extension`, `one_le_postNumber`
- Section 3.1 (`main.tex:291–301`, including Footnote 8):
  - Complete coatomic extension lattices `Ext`, `rExt`, `nExt`, `RExt`, and `NExt`
  - Coatom characterizations `Ext.isCoatom_iff_isPostComplete`, `postNumber_eq_card_coatoms_ext`,
    `rExt.isCoatom_iff`, `nExt.isCoatom_iff`, `RExt.isCoatom_iff`, and `NExt.isCoatom_iff`
  - Rule-preserving Lindenbaum lemmas `exists_maximal_semiregular`,
    `exists_maximal_seminormal`, `exists_maximal_regular`, and `exists_maximal_normal`
- Section 3.2 opening (`main.tex:305–310`):
  - Lemma 3 (Segerberg/Tarski, `main.tex:307–310`) → `postNumber_eq_one_iff` and
    `eq_of_postComplete_of_complete_on_fmBot`
- Section 3.3 (`main.tex:674–686`):
  - Definition 11 (`main.tex:674–676`) → `IsIndependent`
  - Lemma 9 (`main.tex:683–685`) → `two_pow_aleph0_le_postNumber_of_independent` and
    `postNumber_eq_two_pow_aleph0_of_independent`

## Axioms and Formalization Notes

All declarations in this module depend only on standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2607_21320

universe u

/-! ### Countability and cardinality of formulas -/

private def encodeTokens {V : Type u} : CondFormula V → List (Fin 4 ⊕ V)
  | .var p => [Sum.inr p]
  | .bot => [Sum.inl 0]
  | .neg φ => Sum.inl 1 :: encodeTokens φ
  | .or φ ψ => Sum.inl 2 :: (encodeTokens φ ++ encodeTokens ψ)
  | .boxright φ ψ => Sum.inl 3 :: (encodeTokens φ ++ encodeTokens ψ)

private theorem encodeTokens_append_inj {V : Type u} :
    ∀ (φ₁ φ₂ : CondFormula V) (r₁ r₂ : List (Fin 4 ⊕ V)),
      encodeTokens φ₁ ++ r₁ = encodeTokens φ₂ ++ r₂ → φ₁ = φ₂ ∧ r₁ = r₂
  | .var p₁, .var p₂, r₁, r₂, h => by
    simp only [encodeTokens, List.singleton_append, List.cons.injEq, Sum.inr.injEq] at h
    exact ⟨congrArg CondFormula.var h.1, h.2⟩
  | .var _, .bot, _, _, h => by simp [encodeTokens] at h
  | .var _, .neg _, _, _, h => by simp [encodeTokens] at h
  | .var _, .or _ _, _, _, h => by simp [encodeTokens] at h
  | .var _, .boxright _ _, _, _, h => by simp [encodeTokens] at h
  | .bot, .var _, _, _, h => by simp [encodeTokens] at h
  | .bot, .bot, r₁, r₂, h => by
    simp only [encodeTokens, List.singleton_append, List.cons.injEq, true_and] at h
    exact ⟨rfl, h⟩
  | .bot, .neg _, _, _, h => by simp [encodeTokens] at h
  | .bot, .or _ _, _, _, h => by simp [encodeTokens] at h
  | .bot, .boxright _ _, _, _, h => by simp [encodeTokens] at h
  | .neg _, .var _, _, _, h => by simp [encodeTokens] at h
  | .neg _, .bot, _, _, h => by simp [encodeTokens] at h
  | .neg φ₁, .neg φ₂, r₁, r₂, h => by
    simp only [encodeTokens, List.cons_append, List.cons.injEq, true_and] at h
    obtain ⟨rfl, hr⟩ := encodeTokens_append_inj φ₁ φ₂ r₁ r₂ h
    exact ⟨rfl, hr⟩
  | .neg _, .or _ _, _, _, h => by simp [encodeTokens] at h
  | .neg _, .boxright _ _, _, _, h => by simp [encodeTokens] at h
  | .or _ _, .var _, _, _, h => by simp [encodeTokens] at h
  | .or _ _, .bot, _, _, h => by simp [encodeTokens] at h
  | .or _ _, .neg _, _, _, h => by simp [encodeTokens] at h
  | .or φ₁ ψ₁, .or φ₂ ψ₂, r₁, r₂, h => by
    simp only [encodeTokens, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
    obtain ⟨rfl, h'⟩ := encodeTokens_append_inj φ₁ φ₂ _ _ h
    obtain ⟨rfl, hr⟩ := encodeTokens_append_inj ψ₁ ψ₂ r₁ r₂ h'
    exact ⟨rfl, hr⟩
  | .or _ _, .boxright _ _, _, _, h => by simp [encodeTokens] at h
  | .boxright _ _, .var _, _, _, h => by simp [encodeTokens] at h
  | .boxright _ _, .bot, _, _, h => by simp [encodeTokens] at h
  | .boxright _ _, .neg _, _, _, h => by simp [encodeTokens] at h
  | .boxright _ _, .or _ _, _, _, h => by simp [encodeTokens] at h
  | .boxright φ₁ ψ₁, .boxright φ₂ ψ₂, r₁, r₂, h => by
    simp only [encodeTokens, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
    obtain ⟨rfl, h'⟩ := encodeTokens_append_inj φ₁ φ₂ _ _ h
    obtain ⟨rfl, hr⟩ := encodeTokens_append_inj ψ₁ ψ₂ r₁ r₂ h'
    exact ⟨rfl, hr⟩

/-- Conditional formulas over a countable variable alphabet form a countable type. -/
instance instCountableCondFormula {V : Type u} [Countable V] : Countable (CondFormula V) :=
  Function.Injective.countable (f := encodeTokens) fun φ₁ φ₂ h ↦
    (encodeTokens_append_inj φ₁ φ₂ [] [] (by simpa using h)).1

/-- The type `Fm` of conditional formulas over `ℕ` is countably infinite. -/
instance instInfiniteFm : Infinite Fm :=
  Infinite.of_injective CondFormula.var fun _ _ h ↦ by cases h; rfl

/-- The cardinality of `Fm` is `ℵ₀`. -/
theorem cardinal_mk_fm : Cardinal.mk Fm = Cardinal.aleph0 :=
  le_antisymm Cardinal.mk_le_aleph0 (Cardinal.aleph0_le_mk_iff.mpr inferInstance)

/-- The power set `Set Fm` has continuum cardinality `2 ^ ℵ₀`. -/
theorem cardinal_mk_set_fm : Cardinal.mk (Set Fm) = 2 ^ Cardinal.aleph0 := by
  rw [Cardinal.mk_set, cardinal_mk_fm]

/-- The set `fmBot` of closed conditional formulas is countable. -/
theorem countable_fmBot : fmBot.Countable := Set.to_countable fmBot

private def iterNegBot : ℕ → Fm
  | 0 => .bot
  | n + 1 => .neg (iterNegBot n)

private theorem isClosed_iterNegBot (n : ℕ) : (iterNegBot n).IsClosed := by
  induction n with
  | zero => exact CondFormula.isClosed_bot
  | succ n ih => exact CondFormula.isClosed_neg _ |>.mpr ih

private theorem size_iterNegBot (n : ℕ) : (iterNegBot n).size = n + 1 := by
  induction n with
  | zero => simp [iterNegBot]
  | succ n ih =>
    simp only [iterNegBot, CondFormula.size_neg, ih]
    omega

/-- The set `fmBot` of closed conditional formulas is infinite. -/
theorem infinite_fmBot : fmBot.Infinite := by
  have hinj : Function.Injective iterNegBot := fun m n h ↦ by
    have hs : (iterNegBot m).size = (iterNegBot n).size := congrArg CondFormula.size h
    rw [size_iterNegBot, size_iterNegBot] at hs
    omega
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro _ ⟨n, rfl⟩
  exact mem_fmBot_iff.mpr (isClosed_iterNegBot n)

/-! ### Post completeness, Post number, and Lindenbaum's theorem -/

/-- A conditional logic `L` is Post complete if it is consistent and has no consistent proper
conditional logic extensions. -/
def IsPostComplete (L : Set Fm) : Prop :=
  IsCondLogic L ∧ IsConsistentLogic L ∧
    ∀ K : Set Fm, IsCondLogic K → L ⊂ K → ¬ IsConsistentLogic K

theorem isPostComplete_def (L : Set Fm) :
    IsPostComplete L =
      (IsCondLogic L ∧ IsConsistentLogic L ∧
        ∀ K : Set Fm, IsCondLogic K → L ⊂ K → ¬ IsConsistentLogic K) := by rfl

theorem isPostComplete_iff {L : Set Fm} :
    IsPostComplete L ↔
      IsCondLogic L ∧ IsConsistentLogic L ∧
        ∀ K : Set Fm, IsCondLogic K → L ⊂ K → ¬ IsConsistentLogic K := Iff.rfl

theorem IsPostComplete.isCondLogic {L : Set Fm} (hL : IsPostComplete L) : IsCondLogic L := hL.1
theorem IsPostComplete.isConsistentLogic {L : Set Fm} (hL : IsPostComplete L) :
    IsConsistentLogic L := hL.2.1

/-- Any consistent conditional logic extending a Post complete logic coincides with it. -/
theorem IsPostComplete.eq_of_isConsistentLogic {L K : Set Fm} (hL : IsPostComplete L)
    (hK : IsCondLogic K) (hKCons : IsConsistentLogic K) (hSub : L ⊆ K) : L = K := by
  by_contra hne
  exact hL.2.2 K hK (lt_of_le_of_ne hSub hne) hKCons

/-- Equivalent characterization: `L` is Post complete iff `L` is a conditional logic distinct
from `Set.univ` whose only proper conditional logic extension is `Set.univ`. -/
theorem isPostComplete_iff_ssubset_univ {L : Set Fm} :
    IsPostComplete L ↔
      IsCondLogic L ∧ L ≠ Set.univ ∧
        ∀ K : Set Fm, IsCondLogic K → L ⊂ K → K = Set.univ := by
  rw [isPostComplete_iff]
  refine ⟨fun ⟨hL, hCons, hMax⟩ ↦ ⟨hL, hL.isConsistentLogic_iff_ne_univ.mp hCons,
    fun K hK hLK ↦ not_not.mp (hK.isConsistentLogic_iff_ne_univ.not.mp (hMax K hK hLK))⟩,
    fun ⟨hL, hne, hMax⟩ ↦ ⟨hL, hL.isConsistentLogic_iff_ne_univ.mpr hne,
      fun K hK hLK hKCons ↦ (hK.isConsistentLogic_iff_ne_univ.mp hKCons) (hMax K hK hLK)⟩⟩

/-- The Post number `ρ(L)` of a logic `L`: the cardinality of its Post complete extensions. -/
def postNumber (L : Set Fm) : Cardinal.{0} :=
  Cardinal.mk {K : Set Fm // L ⊆ K ∧ IsPostComplete K}

theorem postNumber_def (L : Set Fm) :
    postNumber L = Cardinal.mk {K : Set Fm // L ⊆ K ∧ IsPostComplete K} := by rfl

/-- Upper bound `ρ(L) ≤ 2 ^ ℵ₀` for every set of formulas `L`. -/
theorem postNumber_le_two_pow_aleph0 (L : Set Fm) : postNumber L ≤ 2 ^ Cardinal.aleph0 := by
  rw [postNumber_def, ← cardinal_mk_set_fm]
  exact Cardinal.mk_le_of_injective Subtype.val_injective

/-- General Zorn maximization helper for rule-closed families of consistent conditional logics. -/
private theorem exists_maximal_in_family {P : Set Fm → Prop} {L : Set Fm}
    (hChain : ∀ (c : Set (Set Fm)), (∀ K ∈ c, P K) → IsChain (· ⊆ ·) c → c.Nonempty → P (⋃₀ c))
    (hLP : P L) (hCons : IsConsistentLogic L) :
    ∃ M : Set Fm, L ⊆ M ∧ P M ∧ IsConsistentLogic M ∧
      ∀ K : Set Fm, P K → M ⊂ K → ¬ IsConsistentLogic K := by
  let S : Set (Set Fm) := {K : Set Fm | P K ∧ L ⊆ K ∧ IsConsistentLogic K}
  have hZorn : ∃ M, L ⊆ M ∧ Maximal (· ∈ S) M := by
    refine zorn_subset_nonempty S ?_ L ⟨hLP, Set.Subset.rfl, hCons⟩
    rintro c hcS hcChain ⟨K₀, hK₀⟩
    refine ⟨⋃₀ c, ⟨hChain c (fun K hK ↦ (hcS hK).1) hcChain ⟨K₀, hK₀⟩,
      (hcS hK₀).2.1.trans (Set.subset_sUnion_of_mem hK₀), ?_⟩,
      fun _ ↦ Set.subset_sUnion_of_mem⟩
    rw [isConsistentLogic_iff]
    rintro ⟨K, hKc, hbot⟩
    exact isConsistentLogic_iff.mp (hcS hKc).2.2 hbot
  obtain ⟨M, hLM, hM⟩ := hZorn
  refine ⟨M, hLM, hM.prop.1, hM.prop.2.2, fun K hKP hMK hKCons ↦ hMK.ne ?_⟩
  exact Set.Subset.antisymm hMK.le (hM.2 ⟨hKP, hLM.trans hMK.le, hKCons⟩ hMK.le)

private theorem isCondLogic_sUnion_chain {c : Set (Set Fm)}
    (hc : ∀ K ∈ c, IsCondLogic K) (hChain : IsChain (· ⊆ ·) c) (hne : c.Nonempty) :
    IsCondLogic (⋃₀ c) := by
  obtain ⟨K₀, hK₀⟩ := hne
  rw [isCondLogic_iff]
  refine ⟨fun φ hφ ↦ ⟨K₀, hK₀, (hc K₀ hK₀).tautology hφ⟩, ?_, ?_⟩
  · rintro φ ψ ⟨K₁, hK₁, hφ⟩ ⟨K₂, hK₂, himp⟩
    rcases hChain.total hK₁ hK₂ with h₁₂ | h₂₁
    · exact ⟨K₂, hK₂, (hc K₂ hK₂).mp (h₁₂ hφ) himp⟩
    · exact ⟨K₁, hK₁, (hc K₁ hK₁).mp hφ (h₂₁ himp)⟩
  · rintro φ σ ⟨K₁, hK₁, hφ⟩
    exact ⟨K₁, hK₁, (hc K₁ hK₁).subst σ hφ⟩

/-- Lindenbaum's theorem: every consistent conditional logic has a Post complete extension. -/
theorem exists_postComplete_extension {L : Set Fm} (hL : IsCondLogic L)
    (hCons : IsConsistentLogic L) : ∃ K : Set Fm, L ⊆ K ∧ IsPostComplete K := by
  obtain ⟨M, hLM, hMCond, hMCons, hMMax⟩ :=
    exists_maximal_in_family (P := IsCondLogic)
      (fun _ hc hch hne ↦ isCondLogic_sUnion_chain hc hch hne) hL hCons
  exact ⟨M, hLM, isPostComplete_iff.mpr ⟨hMCond, hMCons, hMMax⟩⟩

/-- Lindenbaum lower bound: `1 ≤ ρ(L)` for every consistent conditional logic `L`. -/
theorem one_le_postNumber {L : Set Fm} (hL : IsCondLogic L) (hCons : IsConsistentLogic L) :
    1 ≤ postNumber L := by
  obtain ⟨K, hLK, hK⟩ := exists_postComplete_extension hL hCons
  rw [postNumber_def, Cardinal.one_le_iff_ne_zero]
  have : Nonempty {M : Set Fm // L ⊆ M ∧ IsPostComplete M} := ⟨⟨K, hLK, hK⟩⟩
  exact Cardinal.mk_ne_zero _

/-- An inconsistent set of formulas has Post number `0`. -/
theorem postNumber_eq_zero_of_not_isConsistentLogic {L : Set Fm} (hInc : ¬ IsConsistentLogic L) :
    postNumber L = 0 := by
  rw [postNumber_def]
  have hbot : CondFormula.bot ∈ L := not_not.mp (isConsistentLogic_iff.not.mp hInc)
  have : IsEmpty {K : Set Fm // L ⊆ K ∧ IsPostComplete K} :=
    ⟨fun ⟨K, hLK, hK⟩ ↦ isConsistentLogic_iff.mp hK.isConsistentLogic (hLK hbot)⟩
  exact Cardinal.mk_eq_zero _

/-- Every Post complete conditional logic has Post number `1`. -/
theorem IsPostComplete.postNumber_eq_one {L : Set Fm} (hL : IsPostComplete L) :
    postNumber L = 1 := by
  rw [postNumber_def, Cardinal.eq_one_iff_unique]
  refine ⟨⟨fun ⟨K₁, h₁, hK₁⟩ ⟨K₂, h₂, hK₂⟩ ↦ Subtype.ext ?_⟩, ⟨⟨L, Set.Subset.rfl, hL⟩⟩⟩
  have e₁ := hL.eq_of_isConsistentLogic hK₁.isCondLogic hK₁.isConsistentLogic h₁
  have e₂ := hL.eq_of_isConsistentLogic hK₂.isCondLogic hK₂.isConsistentLogic h₂
  exact e₁.symm.trans e₂

private theorem isSemiregular_sUnion_chain {c : Set (Set Fm)}
    (hc : ∀ K ∈ c, IsSemiregular K) (hChain : IsChain (· ⊆ ·) c) (hne : c.Nonempty) :
    IsSemiregular (⋃₀ c) := by
  obtain ⟨K₀, hK₀⟩ := hne
  rw [isSemiregular_iff]
  refine ⟨isCondLogic_sUnion_chain (fun K hK ↦ (hc K hK).isCondLogic) hChain ⟨K₀, hK₀⟩,
    fun φ ψ θ ↦ ⟨K₀, hK₀, (hc K₀ hK₀).cm φ ψ θ⟩,
    fun φ ψ θ ↦ ⟨K₀, hK₀, (hc K₀ hK₀).cc φ ψ θ⟩, ?_⟩
  rw [closedRCEC_iff]
  rintro φ ψ θ ⟨K₁, hK₁, hiff⟩
  exact ⟨K₁, hK₁, (hc K₁ hK₁).rcec θ hiff⟩

private theorem isRegular_sUnion_chain {c : Set (Set Fm)}
    (hc : ∀ K ∈ c, IsRegular K) (hChain : IsChain (· ⊆ ·) c) (hne : c.Nonempty) :
    IsRegular (⋃₀ c) := by
  rw [isRegular_iff]
  refine ⟨isSemiregular_sUnion_chain (fun K hK ↦ (hc K hK).isSemiregular) hChain hne, ?_⟩
  rw [closedRCEA_iff]
  rintro φ ψ θ ⟨K₁, hK₁, hiff⟩
  exact ⟨K₁, hK₁, (hc K₁ hK₁).rcea θ hiff⟩

/-- Rule-preserving Lindenbaum lemma for semiregular conditional logics. -/
theorem exists_maximal_semiregular {L : Set Fm} (hL : IsSemiregular L)
    (hCons : IsConsistentLogic L) :
    ∃ K : Set Fm, L ⊆ K ∧ IsSemiregular K ∧ IsConsistentLogic K ∧
      ∀ K' : Set Fm, IsSemiregular K' → K ⊂ K' → ¬ IsConsistentLogic K' :=
  exists_maximal_in_family
    (fun _ hc hch hne ↦ isSemiregular_sUnion_chain hc hch hne) hL hCons

/-- Rule-preserving Lindenbaum lemma for seminormal conditional logics. -/
theorem exists_maximal_seminormal {L : Set Fm} (hL : IsSeminormal L)
    (hCons : IsConsistentLogic L) :
    ∃ K : Set Fm, L ⊆ K ∧ IsSeminormal K ∧ IsConsistentLogic K ∧
      ∀ K' : Set Fm, IsSeminormal K' → K ⊂ K' → ¬ IsConsistentLogic K' := by
  refine exists_maximal_in_family (fun c hc hch hne ↦ ?_) hL hCons
  obtain ⟨K₀, hK₀⟩ := hne
  exact isSeminormal_iff.mpr
    ⟨isSemiregular_sUnion_chain (fun K hK ↦ (hc K hK).isSemiregular) hch ⟨K₀, hK₀⟩,
      fun φ ↦ ⟨K₀, hK₀, (hc K₀ hK₀).cn φ⟩⟩

/-- Rule-preserving Lindenbaum lemma for regular conditional logics. -/
theorem exists_maximal_regular {L : Set Fm} (hL : IsRegular L) (hCons : IsConsistentLogic L) :
    ∃ K : Set Fm, L ⊆ K ∧ IsRegular K ∧ IsConsistentLogic K ∧
      ∀ K' : Set Fm, IsRegular K' → K ⊂ K' → ¬ IsConsistentLogic K' :=
  exists_maximal_in_family
    (fun _ hc hch hne ↦ isRegular_sUnion_chain hc hch hne) hL hCons

/-- Rule-preserving Lindenbaum lemma for normal conditional logics. -/
theorem exists_maximal_normal {L : Set Fm} (hL : IsNormal L) (hCons : IsConsistentLogic L) :
    ∃ K : Set Fm, L ⊆ K ∧ IsNormal K ∧ IsConsistentLogic K ∧
      ∀ K' : Set Fm, IsNormal K' → K ⊂ K' → ¬ IsConsistentLogic K' := by
  refine exists_maximal_in_family (fun c hc hch hne ↦ ?_) hL hCons
  obtain ⟨K₀, hK₀⟩ := hne
  exact isNormal_iff.mpr
    ⟨isRegular_sUnion_chain (fun K hK ↦ (hc K hK).isRegular) hch ⟨K₀, hK₀⟩,
      fun φ ↦ ⟨K₀, hK₀, (hc K₀ hK₀).cn φ⟩⟩

/-! ### Closure of logic families under intersections and `Set.univ` -/

/-- Binary intersection of conditional logics is a conditional logic. -/
theorem isCondLogic_inter {K₁ K₂ : Set Fm} (h₁ : IsCondLogic K₁) (h₂ : IsCondLogic K₂) :
    IsCondLogic (K₁ ∩ K₂) :=
  isCondLogic_iff.mpr
    ⟨fun _ hφ ↦ ⟨h₁.tautology hφ, h₂.tautology hφ⟩,
     fun hφ himp ↦ ⟨h₁.mp hφ.1 himp.1, h₂.mp hφ.2 himp.2⟩,
     fun σ hφ ↦ ⟨h₁.subst σ hφ.1, h₂.subst σ hφ.2⟩⟩

/-- Arbitrary indexed intersection of conditional logics is a conditional logic. -/
theorem isCondLogic_biInter {ι : Type*} {S : Set ι} {F : ι → Set Fm}
    (hF : ∀ i ∈ S, IsCondLogic (F i)) : IsCondLogic (⋂ i ∈ S, F i) :=
  isCondLogic_iff.mpr
    ⟨fun _ hφ ↦ Set.mem_iInter₂.mpr fun i hi ↦ (hF i hi).tautology hφ,
     fun hφ himp ↦ Set.mem_iInter₂.mpr fun i hi ↦
       (hF i hi).mp (Set.mem_iInter₂.mp hφ i hi) (Set.mem_iInter₂.mp himp i hi),
     fun σ hφ ↦ Set.mem_iInter₂.mpr fun i hi ↦
       (hF i hi).subst σ (Set.mem_iInter₂.mp hφ i hi)⟩

theorem isSemiregular_univ : IsSemiregular (Set.univ : Set Fm) :=
  isSemiregular_iff.mpr ⟨isCondLogic_univ, fun _ _ _ ↦ trivial, fun _ _ _ ↦ trivial,
    closedRCEC_iff.mpr fun _ _ ↦ trivial⟩

theorem isSeminormal_univ : IsSeminormal (Set.univ : Set Fm) :=
  isSeminormal_iff.mpr ⟨isSemiregular_univ, fun _ ↦ trivial⟩

theorem isRegular_univ : IsRegular (Set.univ : Set Fm) :=
  isRegular_iff.mpr ⟨isSemiregular_univ, closedRCEA_iff.mpr fun _ _ ↦ trivial⟩

theorem isNormal_univ : IsNormal (Set.univ : Set Fm) :=
  isNormal_iff.mpr ⟨isRegular_univ, fun _ ↦ trivial⟩

theorem isSemiregular_inter {K₁ K₂ : Set Fm} (h₁ : IsSemiregular K₁) (h₂ : IsSemiregular K₂) :
    IsSemiregular (K₁ ∩ K₂) :=
  isSemiregular_iff.mpr
    ⟨isCondLogic_inter h₁.isCondLogic h₂.isCondLogic,
     fun φ ψ θ ↦ ⟨h₁.cm φ ψ θ, h₂.cm φ ψ θ⟩,
     fun φ ψ θ ↦ ⟨h₁.cc φ ψ θ, h₂.cc φ ψ θ⟩,
     closedRCEC_iff.mpr fun θ hiff ↦ ⟨h₁.rcec θ hiff.1, h₂.rcec θ hiff.2⟩⟩

theorem isSemiregular_biInter {ι : Type*} {S : Set ι} {F : ι → Set Fm}
    (hF : ∀ i ∈ S, IsSemiregular (F i)) : IsSemiregular (⋂ i ∈ S, F i) :=
  isSemiregular_iff.mpr
    ⟨isCondLogic_biInter fun i hi ↦ (hF i hi).isCondLogic,
     fun φ ψ θ ↦ Set.mem_iInter₂.mpr fun i hi ↦ (hF i hi).cm φ ψ θ,
     fun φ ψ θ ↦ Set.mem_iInter₂.mpr fun i hi ↦ (hF i hi).cc φ ψ θ,
     closedRCEC_iff.mpr fun θ hiff ↦
       Set.mem_iInter₂.mpr fun i hi ↦ (hF i hi).rcec θ (Set.mem_iInter₂.mp hiff i hi)⟩

theorem isSeminormal_inter {K₁ K₂ : Set Fm} (h₁ : IsSeminormal K₁) (h₂ : IsSeminormal K₂) :
    IsSeminormal (K₁ ∩ K₂) :=
  isSeminormal_iff.mpr ⟨isSemiregular_inter h₁.isSemiregular h₂.isSemiregular,
    fun φ ↦ ⟨h₁.cn φ, h₂.cn φ⟩⟩

theorem isSeminormal_biInter {ι : Type*} {S : Set ι} {F : ι → Set Fm}
    (hF : ∀ i ∈ S, IsSeminormal (F i)) : IsSeminormal (⋂ i ∈ S, F i) :=
  isSeminormal_iff.mpr
    ⟨isSemiregular_biInter fun i hi ↦ (hF i hi).isSemiregular,
     fun φ ↦ Set.mem_iInter₂.mpr fun i hi ↦ (hF i hi).cn φ⟩

theorem isRegular_inter {K₁ K₂ : Set Fm} (h₁ : IsRegular K₁) (h₂ : IsRegular K₂) :
    IsRegular (K₁ ∩ K₂) :=
  isRegular_iff.mpr ⟨isSemiregular_inter h₁.isSemiregular h₂.isSemiregular,
    closedRCEA_iff.mpr fun θ hiff ↦ ⟨h₁.rcea θ hiff.1, h₂.rcea θ hiff.2⟩⟩

theorem isRegular_biInter {ι : Type*} {S : Set ι} {F : ι → Set Fm}
    (hF : ∀ i ∈ S, IsRegular (F i)) : IsRegular (⋂ i ∈ S, F i) :=
  isRegular_iff.mpr
    ⟨isSemiregular_biInter fun i hi ↦ (hF i hi).isSemiregular,
     closedRCEA_iff.mpr fun θ hiff ↦
       Set.mem_iInter₂.mpr fun i hi ↦ (hF i hi).rcea θ (Set.mem_iInter₂.mp hiff i hi)⟩

theorem isNormal_inter {K₁ K₂ : Set Fm} (h₁ : IsNormal K₁) (h₂ : IsNormal K₂) :
    IsNormal (K₁ ∩ K₂) :=
  isNormal_iff.mpr ⟨isRegular_inter h₁.isRegular h₂.isRegular, fun φ ↦ ⟨h₁.cn φ, h₂.cn φ⟩⟩

theorem isNormal_biInter {ι : Type*} {S : Set ι} {F : ι → Set Fm}
    (hF : ∀ i ∈ S, IsNormal (F i)) : IsNormal (⋂ i ∈ S, F i) :=
  isNormal_iff.mpr
    ⟨isRegular_biInter fun i hi ↦ (hF i hi).isRegular,
     fun φ ↦ Set.mem_iInter₂.mpr fun i hi ↦ (hF i hi).cn φ⟩

/-! ### Complete coatomic lattices of conditional logic extensions -/

/-- The lattice `Ext(L)` of all conditional logic extensions of `L`. -/
@[ext]
structure Ext (L : Set Fm) : Type where
  /-- Underlying set of formulas. -/
  carrier : Set Fm
  /-- Conditional logic closure of `carrier`. -/
  isCondLogic : IsCondLogic carrier
  /-- Inclusion `L ⊆ carrier`. -/
  le_carrier : L ⊆ carrier

instance instPartialOrderExt (L : Set Fm) : PartialOrder (Ext L) where
  le K₁ K₂ := K₁.carrier ⊆ K₂.carrier
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂
  le_antisymm _ _ h₁ h₂ := Ext.ext (Set.Subset.antisymm h₁ h₂)

@[simp] theorem Ext.le_iff {L : Set Fm} {K₁ K₂ : Ext L} : K₁ ≤ K₂ ↔ K₁.carrier ⊆ K₂.carrier :=
  Iff.rfl
theorem Ext.lt_iff {L : Set Fm} {K₁ K₂ : Ext L} : K₁ < K₂ ↔ K₁.carrier ⊂ K₂.carrier := Iff.rfl

instance instCompleteLatticeExt (L : Set Fm) : CompleteLattice (Ext L) where
  top := ⟨Set.univ, isCondLogic_univ, Set.subset_univ L⟩
  le_top K := Set.subset_univ K.carrier
  bot := ⟨condClosure L, isCondLogic_condClosure L, subset_condClosure L⟩
  bot_le K := condClosure_minimal K.isCondLogic K.le_carrier
  inf K₁ K₂ := ⟨K₁.carrier ∩ K₂.carrier, isCondLogic_inter K₁.isCondLogic K₂.isCondLogic,
    Set.subset_inter K₁.le_carrier K₂.le_carrier⟩
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ h₁ h₂ := Set.subset_inter h₁ h₂
  sup K₁ K₂ := ⟨extJoin K₁.carrier K₂.carrier, isCondLogic_extJoin _ _,
    K₁.le_carrier.trans (subset_extJoin_left _ _)⟩
  le_sup_left K₁ K₂ := subset_extJoin_left K₁.carrier K₂.carrier
  le_sup_right K₁ K₂ := subset_extJoin_right K₁.carrier K₂.carrier
  sup_le _ _ K₃ h₁ h₂ := extJoin_minimal K₃.isCondLogic h₁ h₂
  sInf S := ⟨⋂ K ∈ S, K.carrier, isCondLogic_biInter fun K _ ↦ K.isCondLogic,
    fun _ hφ ↦ Set.mem_iInter₂.mpr fun K _ ↦ K.le_carrier hφ⟩
  isGLB_sInf _ :=
    ⟨fun K hK _ hφ ↦ Set.mem_iInter₂.mp hφ K hK,
     fun _ hB _ hφ ↦ Set.mem_iInter₂.mpr fun _ hK ↦ hB hK hφ⟩
  sSup S := ⟨condClosure (L ∪ ⋃ K ∈ S, K.carrier), isCondLogic_condClosure _,
    Set.subset_union_left.trans (subset_condClosure _)⟩
  isLUB_sSup _ :=
    ⟨fun _ hK ↦ (Set.subset_biUnion_of_mem (u := Ext.carrier) hK).trans
      (Set.subset_union_right.trans (subset_condClosure _)),
     fun B hB ↦ condClosure_minimal B.isCondLogic
      (Set.union_subset B.le_carrier (Set.iUnion₂_subset hB))⟩

@[simp] theorem Ext.top_carrier (L : Set Fm) : (⊤ : Ext L).carrier = Set.univ := by rfl
@[simp] theorem Ext.bot_carrier (L : Set Fm) : (⊥ : Ext L).carrier = condClosure L := by rfl
theorem Ext.bot_carrier_of_isCondLogic {L : Set Fm} (hL : IsCondLogic L) :
    (⊥ : Ext L).carrier = L := condClosure_eq_self hL
@[simp] theorem Ext.inf_carrier {L : Set Fm} (K₁ K₂ : Ext L) :
    (K₁ ⊓ K₂).carrier = K₁.carrier ∩ K₂.carrier := by rfl
@[simp] theorem Ext.sup_carrier {L : Set Fm} (K₁ K₂ : Ext L) :
    (K₁ ⊔ K₂).carrier = extJoin K₁.carrier K₂.carrier := by rfl
@[simp] theorem Ext.sInf_carrier {L : Set Fm} (S : Set (Ext L)) :
    (sInf S).carrier = ⋂ K ∈ S, K.carrier := by rfl
@[simp] theorem Ext.sSup_carrier {L : Set Fm} (S : Set (Ext L)) :
    (sSup S).carrier = condClosure (L ∪ ⋃ K ∈ S, K.carrier) := by rfl

/-- The coatoms of `Ext(L)` are precisely the Post complete extensions of `L`. -/
theorem Ext.isCoatom_iff_isPostComplete {L : Set Fm} (K : Ext L) :
    IsCoatom K ↔ IsPostComplete K.carrier := by
  rw [isPostComplete_iff_ssubset_univ]
  constructor
  · rintro ⟨hne, hmax⟩
    refine ⟨K.isCondLogic, fun h ↦ hne (Ext.ext h), fun M hM hKM ↦ ?_⟩
    exact congrArg Ext.carrier (hmax ⟨M, hM, K.le_carrier.trans hKM.le⟩ hKM)
  · rintro ⟨-, hne, hmax⟩
    exact ⟨fun h ↦ hne (congrArg Ext.carrier h),
      fun K' hKK' ↦ Ext.ext (hmax K'.carrier K'.isCondLogic hKK')⟩

/-- The Post number `ρ(L)` equals the cardinality of coatoms of `Ext(L)`. -/
theorem postNumber_eq_card_coatoms_ext (L : Set Fm) :
    postNumber L = Cardinal.mk {K : Ext L // IsCoatom K} := by
  rw [postNumber_def]
  refine Cardinal.mk_congr
    { toFun := fun ⟨M, hLM, hM⟩ ↦
        ⟨⟨M, hM.isCondLogic, hLM⟩, (Ext.isCoatom_iff_isPostComplete _).mpr hM⟩
      invFun := fun ⟨K, hK⟩ ↦
        ⟨K.carrier, K.le_carrier, (Ext.isCoatom_iff_isPostComplete K).mp hK⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl }

/-- For any `L`, the extension lattice `Ext(L)` is coatomic. -/
instance instIsCoatomicExt (L : Set Fm) : IsCoatomic (Ext L) where
  eq_top_or_exists_le_coatom K := by
    by_cases htop : K = ⊤
    · exact Or.inl htop
    · have hne : K.carrier ≠ Set.univ := fun h ↦ htop (Ext.ext h)
      have hCons : IsConsistentLogic K.carrier :=
        K.isCondLogic.isConsistentLogic_iff_ne_univ.mpr hne
      obtain ⟨M, hKM, hM⟩ := exists_postComplete_extension K.isCondLogic hCons
      exact Or.inr ⟨⟨M, hM.isCondLogic, K.le_carrier.trans hKM⟩,
        (Ext.isCoatom_iff_isPostComplete _).mpr hM, hKM⟩

/-- The lattice `rExt(L)` of semiregular conditional logic extensions of `L`. -/
@[ext]
structure rExt (L : Set Fm) : Type where
  /-- Underlying set of formulas. -/
  carrier : Set Fm
  /-- Semiregularity of `carrier`. -/
  isSemiregular : IsSemiregular carrier
  /-- Inclusion `L ⊆ carrier`. -/
  le_carrier : L ⊆ carrier

instance instPartialOrderSemiregExt (L : Set Fm) : PartialOrder (rExt L) where
  le K₁ K₂ := K₁.carrier ⊆ K₂.carrier
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂
  le_antisymm _ _ h₁ h₂ := rExt.ext (Set.Subset.antisymm h₁ h₂)

@[simp] theorem rExt.le_iff {L : Set Fm} {K₁ K₂ : rExt L} : K₁ ≤ K₂ ↔ K₁.carrier ⊆ K₂.carrier :=
  Iff.rfl
theorem rExt.lt_iff {L : Set Fm} {K₁ K₂ : rExt L} : K₁ < K₂ ↔ K₁.carrier ⊂ K₂.carrier := Iff.rfl

instance instCompleteLatticeSemiregExt (L : Set Fm) : CompleteLattice (rExt L) where
  top := ⟨Set.univ, isSemiregular_univ, Set.subset_univ L⟩
  le_top K := Set.subset_univ K.carrier
  bot := ⟨semiregClosure L, isSemiregular_semiregClosure L, subset_semiregClosure L⟩
  bot_le K := semiregClosure_minimal K.isSemiregular K.le_carrier
  inf K₁ K₂ := ⟨K₁.carrier ∩ K₂.carrier, isSemiregular_inter K₁.isSemiregular K₂.isSemiregular,
    Set.subset_inter K₁.le_carrier K₂.le_carrier⟩
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ h₁ h₂ := Set.subset_inter h₁ h₂
  sup K₁ K₂ := ⟨semiregJoin K₁.carrier K₂.carrier, isSemiregular_semiregJoin _ _,
    K₁.le_carrier.trans (subset_semiregJoin_left _ _)⟩
  le_sup_left K₁ K₂ := subset_semiregJoin_left K₁.carrier K₂.carrier
  le_sup_right K₁ K₂ := subset_semiregJoin_right K₁.carrier K₂.carrier
  sup_le _ _ K₃ h₁ h₂ := semiregJoin_minimal K₃.isSemiregular h₁ h₂
  sInf S := ⟨⋂ K ∈ S, K.carrier, isSemiregular_biInter fun K _ ↦ K.isSemiregular,
    fun _ hφ ↦ Set.mem_iInter₂.mpr fun K _ ↦ K.le_carrier hφ⟩
  isGLB_sInf _ :=
    ⟨fun K hK _ hφ ↦ Set.mem_iInter₂.mp hφ K hK,
     fun _ hB _ hφ ↦ Set.mem_iInter₂.mpr fun _ hK ↦ hB hK hφ⟩
  sSup S := ⟨semiregClosure (L ∪ ⋃ K ∈ S, K.carrier), isSemiregular_semiregClosure _,
    Set.subset_union_left.trans (subset_semiregClosure _)⟩
  isLUB_sSup _ :=
    ⟨fun _ hK ↦ (Set.subset_biUnion_of_mem (u := rExt.carrier) hK).trans
      (Set.subset_union_right.trans (subset_semiregClosure _)),
     fun B hB ↦ semiregClosure_minimal B.isSemiregular
      (Set.union_subset B.le_carrier (Set.iUnion₂_subset hB))⟩

@[simp] theorem rExt.top_carrier (L : Set Fm) : (⊤ : rExt L).carrier = Set.univ := by rfl
@[simp] theorem rExt.bot_carrier (L : Set Fm) : (⊥ : rExt L).carrier = semiregClosure L := by rfl
theorem rExt.bot_carrier_of_isSemiregular {L : Set Fm} (hL : IsSemiregular L) :
    (⊥ : rExt L).carrier = L := semiregClosure_eq_self hL
@[simp] theorem rExt.inf_carrier {L : Set Fm} (K₁ K₂ : rExt L) :
    (K₁ ⊓ K₂).carrier = K₁.carrier ∩ K₂.carrier := by rfl
@[simp] theorem rExt.sup_carrier {L : Set Fm} (K₁ K₂ : rExt L) :
    (K₁ ⊔ K₂).carrier = semiregJoin K₁.carrier K₂.carrier := by rfl

/-- Characterization of coatoms in `rExt(L)`. -/
theorem rExt.isCoatom_iff {L : Set Fm} (K : rExt L) :
    IsCoatom K ↔ IsConsistentLogic K.carrier ∧
      ∀ K' : Set Fm, IsSemiregular K' → K.carrier ⊂ K' → ¬ IsConsistentLogic K' := by
  constructor
  · rintro ⟨hne, hmax⟩
    refine ⟨K.isSemiregular.isCondLogic.isConsistentLogic_iff_ne_univ.mpr
      (fun h ↦ hne (rExt.ext h)), fun M hM hKM hCons ↦ ?_⟩
    have heq := congrArg rExt.carrier (hmax ⟨M, hM, K.le_carrier.trans hKM.le⟩ hKM)
    exact (hM.isCondLogic.isConsistentLogic_iff_ne_univ.mp hCons) heq
  · rintro ⟨hCons, hmax⟩
    refine ⟨fun h ↦ (K.isSemiregular.isCondLogic.isConsistentLogic_iff_ne_univ.mp hCons)
      (congrArg rExt.carrier h), fun K' hKK' ↦ rExt.ext ?_⟩
    exact not_not.mp (K'.isSemiregular.isCondLogic.isConsistentLogic_iff_ne_univ.not.mp
      (hmax K'.carrier K'.isSemiregular hKK'))

instance instIsCoatomicSemiregExt (L : Set Fm) : IsCoatomic (rExt L) where
  eq_top_or_exists_le_coatom K := by
    by_cases htop : K = ⊤
    · exact Or.inl htop
    · have hCons : IsConsistentLogic K.carrier :=
        K.isSemiregular.isCondLogic.isConsistentLogic_iff_ne_univ.mpr
          fun h ↦ htop (rExt.ext h)
      obtain ⟨M, hKM, hMSr, hMCons, hMMax⟩ := exists_maximal_semiregular K.isSemiregular hCons
      exact Or.inr ⟨⟨M, hMSr, K.le_carrier.trans hKM⟩,
        (rExt.isCoatom_iff _).mpr ⟨hMCons, hMMax⟩, hKM⟩

/-- The lattice `nExt(L)` of seminormal conditional logic extensions of `L`. -/
@[ext]
structure nExt (L : Set Fm) : Type where
  /-- Underlying set of formulas. -/
  carrier : Set Fm
  /-- Seminormality of `carrier`. -/
  isSeminormal : IsSeminormal carrier
  /-- Inclusion `L ⊆ carrier`. -/
  le_carrier : L ⊆ carrier

instance instPartialOrderSeminormExt (L : Set Fm) : PartialOrder (nExt L) where
  le K₁ K₂ := K₁.carrier ⊆ K₂.carrier
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂
  le_antisymm _ _ h₁ h₂ := nExt.ext (Set.Subset.antisymm h₁ h₂)

@[simp] theorem nExt.le_iff {L : Set Fm} {K₁ K₂ : nExt L} : K₁ ≤ K₂ ↔ K₁.carrier ⊆ K₂.carrier :=
  Iff.rfl
theorem nExt.lt_iff {L : Set Fm} {K₁ K₂ : nExt L} : K₁ < K₂ ↔ K₁.carrier ⊂ K₂.carrier := Iff.rfl

instance instCompleteLatticeSeminormExt (L : Set Fm) : CompleteLattice (nExt L) where
  top := ⟨Set.univ, isSeminormal_univ, Set.subset_univ L⟩
  le_top K := Set.subset_univ K.carrier
  bot := ⟨semiregClosure (L ∪ {φ | ∃ α, φ = axiomCN α}),
    isSeminormal_iff.mpr ⟨isSemiregular_semiregClosure _,
      fun α ↦ subset_semiregClosure _ (Or.inr ⟨α, rfl⟩)⟩,
    Set.subset_union_left.trans (subset_semiregClosure _)⟩
  bot_le K := semiregClosure_minimal K.isSeminormal.isSemiregular
    (Set.union_subset K.le_carrier fun _ ⟨α, hα⟩ ↦ hα ▸ K.isSeminormal.cn α)
  inf K₁ K₂ := ⟨K₁.carrier ∩ K₂.carrier, isSeminormal_inter K₁.isSeminormal K₂.isSeminormal,
    Set.subset_inter K₁.le_carrier K₂.le_carrier⟩
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ h₁ h₂ := Set.subset_inter h₁ h₂
  sup K₁ K₂ := ⟨semiregJoin K₁.carrier K₂.carrier,
    isSeminormal_semiregJoin K₁.isSeminormal K₂.carrier,
    K₁.le_carrier.trans (subset_semiregJoin_left _ _)⟩
  le_sup_left K₁ K₂ := subset_semiregJoin_left K₁.carrier K₂.carrier
  le_sup_right K₁ K₂ := subset_semiregJoin_right K₁.carrier K₂.carrier
  sup_le _ _ K₃ h₁ h₂ := semiregJoin_minimal K₃.isSeminormal.isSemiregular h₁ h₂
  sInf S := ⟨⋂ K ∈ S, K.carrier, isSeminormal_biInter fun K _ ↦ K.isSeminormal,
    fun _ hφ ↦ Set.mem_iInter₂.mpr fun K _ ↦ K.le_carrier hφ⟩
  isGLB_sInf _ :=
    ⟨fun K hK _ hφ ↦ Set.mem_iInter₂.mp hφ K hK,
     fun _ hB _ hφ ↦ Set.mem_iInter₂.mpr fun _ hK ↦ hB hK hφ⟩
  sSup S := ⟨semiregClosure ((L ∪ {φ | ∃ α, φ = axiomCN α}) ∪ ⋃ K ∈ S, K.carrier),
    isSeminormal_iff.mpr ⟨isSemiregular_semiregClosure _,
      fun α ↦ subset_semiregClosure _ (Or.inl (Or.inr ⟨α, rfl⟩))⟩,
    (Set.subset_union_left.trans Set.subset_union_left).trans (subset_semiregClosure _)⟩
  isLUB_sSup _ :=
    ⟨fun _ hK ↦ (Set.subset_biUnion_of_mem (u := nExt.carrier) hK).trans
      (Set.subset_union_right.trans (subset_semiregClosure _)),
     fun B hB ↦ semiregClosure_minimal B.isSeminormal.isSemiregular
      (Set.union_subset
        (Set.union_subset B.le_carrier fun _ ⟨α, hα⟩ ↦ hα ▸ B.isSeminormal.cn α)
        (Set.iUnion₂_subset hB))⟩

@[simp] theorem nExt.top_carrier (L : Set Fm) : (⊤ : nExt L).carrier = Set.univ := by rfl
@[simp] theorem nExt.bot_carrier (L : Set Fm) :
    (⊥ : nExt L).carrier = semiregClosure (L ∪ {φ | ∃ α, φ = axiomCN α}) := by rfl
theorem nExt.bot_carrier_of_isSeminormal {L : Set Fm} (hL : IsSeminormal L) :
    (⊥ : nExt L).carrier = L :=
  Set.Subset.antisymm
    (semiregClosure_minimal hL.isSemiregular
      (Set.union_subset Set.Subset.rfl fun _ ⟨α, hα⟩ ↦ hα ▸ hL.cn α))
    (Set.subset_union_left.trans (subset_semiregClosure _))
@[simp] theorem nExt.inf_carrier {L : Set Fm} (K₁ K₂ : nExt L) :
    (K₁ ⊓ K₂).carrier = K₁.carrier ∩ K₂.carrier := by rfl
@[simp] theorem nExt.sup_carrier {L : Set Fm} (K₁ K₂ : nExt L) :
    (K₁ ⊔ K₂).carrier = semiregJoin K₁.carrier K₂.carrier := by rfl

/-- Characterization of coatoms in `nExt(L)`. -/
theorem nExt.isCoatom_iff {L : Set Fm} (K : nExt L) :
    IsCoatom K ↔ IsConsistentLogic K.carrier ∧
      ∀ K' : Set Fm, IsSeminormal K' → K.carrier ⊂ K' → ¬ IsConsistentLogic K' := by
  constructor
  · rintro ⟨hne, hmax⟩
    refine ⟨K.isSeminormal.isCondLogic.isConsistentLogic_iff_ne_univ.mpr
      (fun h ↦ hne (nExt.ext h)), fun M hM hKM hCons ↦ ?_⟩
    have heq := congrArg nExt.carrier (hmax ⟨M, hM, K.le_carrier.trans hKM.le⟩ hKM)
    exact (hM.isCondLogic.isConsistentLogic_iff_ne_univ.mp hCons) heq
  · rintro ⟨hCons, hmax⟩
    refine ⟨fun h ↦ (K.isSeminormal.isCondLogic.isConsistentLogic_iff_ne_univ.mp hCons)
      (congrArg nExt.carrier h), fun K' hKK' ↦ nExt.ext ?_⟩
    exact not_not.mp (K'.isSeminormal.isCondLogic.isConsistentLogic_iff_ne_univ.not.mp
      (hmax K'.carrier K'.isSeminormal hKK'))

instance instIsCoatomicSeminormExt (L : Set Fm) : IsCoatomic (nExt L) where
  eq_top_or_exists_le_coatom K := by
    by_cases htop : K = ⊤
    · exact Or.inl htop
    · have hCons : IsConsistentLogic K.carrier :=
        K.isSeminormal.isCondLogic.isConsistentLogic_iff_ne_univ.mpr
          fun h ↦ htop (nExt.ext h)
      obtain ⟨M, hKM, hMSn, hMCons, hMMax⟩ := exists_maximal_seminormal K.isSeminormal hCons
      exact Or.inr ⟨⟨M, hMSn, K.le_carrier.trans hKM⟩,
        (nExt.isCoatom_iff _).mpr ⟨hMCons, hMMax⟩, hKM⟩

/-- The lattice `RExt(L)` of regular conditional logic extensions of `L`. -/
@[ext]
structure RExt (L : Set Fm) : Type where
  /-- Underlying set of formulas. -/
  carrier : Set Fm
  /-- Regularity of `carrier`. -/
  isRegular : IsRegular carrier
  /-- Inclusion `L ⊆ carrier`. -/
  le_carrier : L ⊆ carrier

instance instPartialOrderRExt (L : Set Fm) : PartialOrder (RExt L) where
  le K₁ K₂ := K₁.carrier ⊆ K₂.carrier
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂
  le_antisymm _ _ h₁ h₂ := RExt.ext (Set.Subset.antisymm h₁ h₂)

@[simp] theorem RExt.le_iff {L : Set Fm} {K₁ K₂ : RExt L} : K₁ ≤ K₂ ↔ K₁.carrier ⊆ K₂.carrier :=
  Iff.rfl
theorem RExt.lt_iff {L : Set Fm} {K₁ K₂ : RExt L} : K₁ < K₂ ↔ K₁.carrier ⊂ K₂.carrier := Iff.rfl

instance instCompleteLatticeRExt (L : Set Fm) : CompleteLattice (RExt L) where
  top := ⟨Set.univ, isRegular_univ, Set.subset_univ L⟩
  le_top K := Set.subset_univ K.carrier
  bot := ⟨regClosure L, isRegular_regClosure L, subset_regClosure L⟩
  bot_le K := regClosure_minimal K.isRegular K.le_carrier
  inf K₁ K₂ := ⟨K₁.carrier ∩ K₂.carrier, isRegular_inter K₁.isRegular K₂.isRegular,
    Set.subset_inter K₁.le_carrier K₂.le_carrier⟩
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ h₁ h₂ := Set.subset_inter h₁ h₂
  sup K₁ K₂ := ⟨regJoin K₁.carrier K₂.carrier, isRegular_regJoin _ _,
    K₁.le_carrier.trans (subset_regJoin_left _ _)⟩
  le_sup_left K₁ K₂ := subset_regJoin_left K₁.carrier K₂.carrier
  le_sup_right K₁ K₂ := subset_regJoin_right K₁.carrier K₂.carrier
  sup_le _ _ K₃ h₁ h₂ := regJoin_minimal K₃.isRegular h₁ h₂
  sInf S := ⟨⋂ K ∈ S, K.carrier, isRegular_biInter fun K _ ↦ K.isRegular,
    fun _ hφ ↦ Set.mem_iInter₂.mpr fun K _ ↦ K.le_carrier hφ⟩
  isGLB_sInf _ :=
    ⟨fun K hK _ hφ ↦ Set.mem_iInter₂.mp hφ K hK,
     fun _ hB _ hφ ↦ Set.mem_iInter₂.mpr fun _ hK ↦ hB hK hφ⟩
  sSup S := ⟨regClosure (L ∪ ⋃ K ∈ S, K.carrier), isRegular_regClosure _,
    Set.subset_union_left.trans (subset_regClosure _)⟩
  isLUB_sSup _ :=
    ⟨fun _ hK ↦ (Set.subset_biUnion_of_mem (u := RExt.carrier) hK).trans
      (Set.subset_union_right.trans (subset_regClosure _)),
     fun B hB ↦ regClosure_minimal B.isRegular
      (Set.union_subset B.le_carrier (Set.iUnion₂_subset hB))⟩

@[simp] theorem RExt.top_carrier (L : Set Fm) : (⊤ : RExt L).carrier = Set.univ := by rfl
@[simp] theorem RExt.bot_carrier (L : Set Fm) : (⊥ : RExt L).carrier = regClosure L := by rfl
theorem RExt.bot_carrier_of_isRegular {L : Set Fm} (hL : IsRegular L) :
    (⊥ : RExt L).carrier = L := regClosure_eq_self hL
@[simp] theorem RExt.inf_carrier {L : Set Fm} (K₁ K₂ : RExt L) :
    (K₁ ⊓ K₂).carrier = K₁.carrier ∩ K₂.carrier := by rfl
@[simp] theorem RExt.sup_carrier {L : Set Fm} (K₁ K₂ : RExt L) :
    (K₁ ⊔ K₂).carrier = regJoin K₁.carrier K₂.carrier := by rfl

/-- Characterization of coatoms in `RExt(L)`. -/
theorem RExt.isCoatom_iff {L : Set Fm} (K : RExt L) :
    IsCoatom K ↔ IsConsistentLogic K.carrier ∧
      ∀ K' : Set Fm, IsRegular K' → K.carrier ⊂ K' → ¬ IsConsistentLogic K' := by
  constructor
  · rintro ⟨hne, hmax⟩
    refine ⟨K.isRegular.isCondLogic.isConsistentLogic_iff_ne_univ.mpr
      (fun h ↦ hne (RExt.ext h)), fun M hM hKM hCons ↦ ?_⟩
    have heq := congrArg RExt.carrier (hmax ⟨M, hM, K.le_carrier.trans hKM.le⟩ hKM)
    exact (hM.isCondLogic.isConsistentLogic_iff_ne_univ.mp hCons) heq
  · rintro ⟨hCons, hmax⟩
    refine ⟨fun h ↦ (K.isRegular.isCondLogic.isConsistentLogic_iff_ne_univ.mp hCons)
      (congrArg RExt.carrier h), fun K' hKK' ↦ RExt.ext ?_⟩
    exact not_not.mp (K'.isRegular.isCondLogic.isConsistentLogic_iff_ne_univ.not.mp
      (hmax K'.carrier K'.isRegular hKK'))

instance instIsCoatomicRExt (L : Set Fm) : IsCoatomic (RExt L) where
  eq_top_or_exists_le_coatom K := by
    by_cases htop : K = ⊤
    · exact Or.inl htop
    · have hCons : IsConsistentLogic K.carrier :=
        K.isRegular.isCondLogic.isConsistentLogic_iff_ne_univ.mpr
          fun h ↦ htop (RExt.ext h)
      obtain ⟨M, hKM, hMR, hMCons, hMMax⟩ := exists_maximal_regular K.isRegular hCons
      exact Or.inr ⟨⟨M, hMR, K.le_carrier.trans hKM⟩,
        (RExt.isCoatom_iff _).mpr ⟨hMCons, hMMax⟩, hKM⟩

/-- The lattice `NExt(L)` of normal conditional logic extensions of `L`. -/
@[ext]
structure NExt (L : Set Fm) : Type where
  /-- Underlying set of formulas. -/
  carrier : Set Fm
  /-- Normality of `carrier`. -/
  isNormal : IsNormal carrier
  /-- Inclusion `L ⊆ carrier`. -/
  le_carrier : L ⊆ carrier

instance instPartialOrderNExt (L : Set Fm) : PartialOrder (NExt L) where
  le K₁ K₂ := K₁.carrier ⊆ K₂.carrier
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂
  le_antisymm _ _ h₁ h₂ := NExt.ext (Set.Subset.antisymm h₁ h₂)

@[simp] theorem NExt.le_iff {L : Set Fm} {K₁ K₂ : NExt L} : K₁ ≤ K₂ ↔ K₁.carrier ⊆ K₂.carrier :=
  Iff.rfl
theorem NExt.lt_iff {L : Set Fm} {K₁ K₂ : NExt L} : K₁ < K₂ ↔ K₁.carrier ⊂ K₂.carrier := Iff.rfl

instance instCompleteLatticeNExt (L : Set Fm) : CompleteLattice (NExt L) where
  top := ⟨Set.univ, isNormal_univ, Set.subset_univ L⟩
  le_top K := Set.subset_univ K.carrier
  bot := ⟨regClosure (L ∪ {φ | ∃ α, φ = axiomCN α}),
    isNormal_iff.mpr ⟨isRegular_regClosure _,
      fun α ↦ subset_regClosure _ (Or.inr ⟨α, rfl⟩)⟩,
    Set.subset_union_left.trans (subset_regClosure _)⟩
  bot_le K := regClosure_minimal K.isNormal.isRegular
    (Set.union_subset K.le_carrier fun _ ⟨α, hα⟩ ↦ hα ▸ K.isNormal.cn α)
  inf K₁ K₂ := ⟨K₁.carrier ∩ K₂.carrier, isNormal_inter K₁.isNormal K₂.isNormal,
    Set.subset_inter K₁.le_carrier K₂.le_carrier⟩
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ h₁ h₂ := Set.subset_inter h₁ h₂
  sup K₁ K₂ := ⟨regJoin K₁.carrier K₂.carrier, isNormal_regJoin K₁.isNormal K₂.carrier,
    K₁.le_carrier.trans (subset_regJoin_left _ _)⟩
  le_sup_left K₁ K₂ := subset_regJoin_left K₁.carrier K₂.carrier
  le_sup_right K₁ K₂ := subset_regJoin_right K₁.carrier K₂.carrier
  sup_le _ _ K₃ h₁ h₂ := regJoin_minimal K₃.isNormal.isRegular h₁ h₂
  sInf S := ⟨⋂ K ∈ S, K.carrier, isNormal_biInter fun K _ ↦ K.isNormal,
    fun _ hφ ↦ Set.mem_iInter₂.mpr fun K _ ↦ K.le_carrier hφ⟩
  isGLB_sInf _ :=
    ⟨fun K hK _ hφ ↦ Set.mem_iInter₂.mp hφ K hK,
     fun _ hB _ hφ ↦ Set.mem_iInter₂.mpr fun _ hK ↦ hB hK hφ⟩
  sSup S := ⟨regClosure ((L ∪ {φ | ∃ α, φ = axiomCN α}) ∪ ⋃ K ∈ S, K.carrier),
    isNormal_iff.mpr ⟨isRegular_regClosure _,
      fun α ↦ subset_regClosure _ (Or.inl (Or.inr ⟨α, rfl⟩))⟩,
    (Set.subset_union_left.trans Set.subset_union_left).trans (subset_regClosure _)⟩
  isLUB_sSup _ :=
    ⟨fun _ hK ↦ (Set.subset_biUnion_of_mem (u := NExt.carrier) hK).trans
      (Set.subset_union_right.trans (subset_regClosure _)),
     fun B hB ↦ regClosure_minimal B.isNormal.isRegular
      (Set.union_subset
        (Set.union_subset B.le_carrier fun _ ⟨α, hα⟩ ↦ hα ▸ B.isNormal.cn α)
        (Set.iUnion₂_subset hB))⟩

@[simp] theorem NExt.top_carrier (L : Set Fm) : (⊤ : NExt L).carrier = Set.univ := by rfl
@[simp] theorem NExt.bot_carrier (L : Set Fm) :
    (⊥ : NExt L).carrier = regClosure (L ∪ {φ | ∃ α, φ = axiomCN α}) := by rfl
theorem NExt.bot_carrier_of_isNormal {L : Set Fm} (hL : IsNormal L) :
    (⊥ : NExt L).carrier = L :=
  Set.Subset.antisymm
    (regClosure_minimal hL.isRegular
      (Set.union_subset Set.Subset.rfl fun _ ⟨α, hα⟩ ↦ hα ▸ hL.cn α))
    (Set.subset_union_left.trans (subset_regClosure _))
@[simp] theorem NExt.inf_carrier {L : Set Fm} (K₁ K₂ : NExt L) :
    (K₁ ⊓ K₂).carrier = K₁.carrier ∩ K₂.carrier := by rfl
@[simp] theorem NExt.sup_carrier {L : Set Fm} (K₁ K₂ : NExt L) :
    (K₁ ⊔ K₂).carrier = regJoin K₁.carrier K₂.carrier := by rfl

/-- Characterization of coatoms in `NExt(L)`. -/
theorem NExt.isCoatom_iff {L : Set Fm} (K : NExt L) :
    IsCoatom K ↔ IsConsistentLogic K.carrier ∧
      ∀ K' : Set Fm, IsNormal K' → K.carrier ⊂ K' → ¬ IsConsistentLogic K' := by
  constructor
  · rintro ⟨hne, hmax⟩
    refine ⟨K.isNormal.isCondLogic.isConsistentLogic_iff_ne_univ.mpr
      (fun h ↦ hne (NExt.ext h)), fun M hM hKM hCons ↦ ?_⟩
    have heq := congrArg NExt.carrier (hmax ⟨M, hM, K.le_carrier.trans hKM.le⟩ hKM)
    exact (hM.isCondLogic.isConsistentLogic_iff_ne_univ.mp hCons) heq
  · rintro ⟨hCons, hmax⟩
    refine ⟨fun h ↦ (K.isNormal.isCondLogic.isConsistentLogic_iff_ne_univ.mp hCons)
      (congrArg NExt.carrier h), fun K' hKK' ↦ NExt.ext ?_⟩
    exact not_not.mp (K'.isNormal.isCondLogic.isConsistentLogic_iff_ne_univ.not.mp
      (hmax K'.carrier K'.isNormal hKK'))

instance instIsCoatomicNExt (L : Set Fm) : IsCoatomic (NExt L) where
  eq_top_or_exists_le_coatom K := by
    by_cases htop : K = ⊤
    · exact Or.inl htop
    · have hCons : IsConsistentLogic K.carrier :=
        K.isNormal.isCondLogic.isConsistentLogic_iff_ne_univ.mpr
          fun h ↦ htop (NExt.ext h)
      obtain ⟨M, hKM, hMN, hMCons, hMMax⟩ := exists_maximal_normal K.isNormal hCons
      exact Or.inr ⟨⟨M, hMN, K.le_carrier.trans hKM⟩,
        (NExt.isCoatom_iff _).mpr ⟨hMCons, hMMax⟩, hKM⟩

/-! ### Segerberg–Tarski characterization of `ρ(L) = 1` -/

private theorem bot_mem_of_mem_and_neg_mem {K : Set Fm} (hK : IsCondLogic K) {φ : Fm}
    (hφ : φ ∈ K) (hneg : φ.neg ∈ K) : CondFormula.bot ∈ K := by
  refine hK.mem_of_tautology_imp₂ (CondFormula.isTautology_iff.mpr fun v c ↦ ?_) hφ hneg
  simp only [CondFormula.boolEval_imp, CondFormula.boolEval_neg, CondFormula.boolEval_bot]
  cases φ.boolEval v c <;> rfl

private theorem imp_bot_mem_iff_neg_mem {L : Set Fm} (hL : IsCondLogic L) (φ : Fm) :
    φ.imp .bot ∈ L ↔ φ.neg ∈ L := by
  constructor
  · refine hL.mem_of_tautology_imp₁ (CondFormula.isTautology_iff.mpr fun v c ↦ ?_)
    simp only [CondFormula.boolEval_imp, CondFormula.boolEval_neg, CondFormula.boolEval_bot]
    cases φ.boolEval v c <;> rfl
  · refine hL.mem_of_tautology_imp₁ (CondFormula.isTautology_iff.mpr fun v c ↦ ?_)
    simp only [CondFormula.boolEval_imp, CondFormula.boolEval_neg, CondFormula.boolEval_bot]
    cases φ.boolEval v c <;> rfl

/-- Segerberg–Tarski lemma: for any consistent conditional logic `L`, `ρ(L) = 1` if and only if
`L` is negation-complete on the closed fragment `fmBot`. -/
theorem postNumber_eq_one_iff {L : Set Fm} (hL : IsCondLogic L) (hCons : IsConsistentLogic L) :
    postNumber L = 1 ↔ ∀ φ ∈ fmBot, φ ∈ L ∨ φ.neg ∈ L := by
  constructor
  · intro h1 φ hφBot
    by_contra! hneither
    rcases hneither with ⟨hφNot, hnegNot⟩
    have hφCl : φ.IsClosed := mem_fmBot_iff.mp hφBot
    have hCons₁ : IsConsistentLogic (extJoin L {φ}) := by
      rw [isConsistentLogic_iff, mem_extJoin_singleton_iff_imp_mem_of_isClosed hL hφCl,
        imp_bot_mem_iff_neg_mem hL]
      exact hnegNot
    have hCons₂ : IsConsistentLogic (extJoin L {φ.neg}) := by
      rw [isConsistentLogic_iff,
        mem_extJoin_singleton_iff_imp_mem_of_isClosed hL (CondFormula.isClosed_neg φ |>.mpr hφCl)]
      exact fun himp ↦ hφNot (hL.by_contradiction himp)
    obtain ⟨K₁, hSub₁, hK₁⟩ := exists_postComplete_extension (isCondLogic_extJoin L {φ}) hCons₁
    obtain ⟨K₂, hSub₂, hK₂⟩ :=
      exists_postComplete_extension (isCondLogic_extJoin L {φ.neg}) hCons₂
    have hLK₁ : L ⊆ K₁ := (subset_extJoin_left L {φ}).trans hSub₁
    have hLK₂ : L ⊆ K₂ := (subset_extJoin_left L {φ.neg}).trans hSub₂
    have hφK₁ : φ ∈ K₁ := hSub₁ (subset_extJoin_right L {φ} (Set.mem_singleton φ))
    have hnegK₂ : φ.neg ∈ K₂ := hSub₂ (subset_extJoin_right L {φ.neg} (Set.mem_singleton φ.neg))
    have hne : (⟨K₂, hLK₂, hK₂⟩ : {K : Set Fm // L ⊆ K ∧ IsPostComplete K}) ≠
        ⟨K₁, hLK₁, hK₁⟩ := by
      intro heq
      have hEqSet : K₂ = K₁ := congrArg Subtype.val heq
      exact isConsistentLogic_iff.mp hK₁.isConsistentLogic
        (bot_mem_of_mem_and_neg_mem hK₁.isCondLogic hφK₁ (hEqSet ▸ hnegK₂))
    have h2le : (2 : Cardinal) ≤ postNumber L := by
      rw [postNumber_def, Cardinal.two_le_iff' ⟨K₁, hLK₁, hK₁⟩]
      exact ⟨⟨K₂, hLK₂, hK₂⟩, hne⟩
    rw [h1] at h2le
    exact not_lt_of_ge h2le Cardinal.one_lt_two
  · intro hComp
    let M : Set Fm := {ψ : Fm | ∀ σ : PropVar → Fm, (∀ p, (σ p).IsClosed) → ψ.subst σ ∈ L}
    have hMCond : IsCondLogic M := by
      rw [isCondLogic_iff]
      refine ⟨fun ψ hψ σ _ ↦ hL.tautology (hψ.subst σ),
        fun h₁ h₂ σ hσ ↦ hL.mp (h₁ σ hσ) (by simpa using h₂ σ hσ),
        fun {ψ} τ hψ σ hσ ↦ ?_⟩
      rw [CondFormula.subst_comp]
      exact hψ (fun p ↦ (τ p).subst σ) (fun p ↦ CondFormula.isClosed_subst_of_forall hσ)
    have hLM : L ⊆ M := fun ψ hψ σ _ ↦ hL.subst σ hψ
    have hMCons : IsConsistentLogic M := by
      rw [isConsistentLogic_iff]
      intro hbotM
      have hbotL := hbotM (fun _ ↦ .bot) (fun _ ↦ CondFormula.isClosed_bot)
      simp only [CondFormula.subst_bot] at hbotL
      exact isConsistentLogic_iff.mp hCons hbotL
    have hSubM : ∀ K : Set Fm, IsCondLogic K → IsConsistentLogic K → L ⊆ K → K ⊆ M := by
      intro K hK hKCons hLK ψ hψK σ hσ
      have hSubK : ψ.subst σ ∈ K := hK.subst σ hψK
      have hSubBot : ψ.subst σ ∈ fmBot :=
        mem_fmBot_iff.mpr (CondFormula.isClosed_subst_of_forall hσ)
      rcases hComp (ψ.subst σ) hSubBot with hInL | hNegInL
      · exact hInL
      · exact False.elim (isConsistentLogic_iff.mp hKCons
          (bot_mem_of_mem_and_neg_mem hK hSubK (hLK hNegInL)))
    have hMPost : IsPostComplete M := isPostComplete_iff.mpr
      ⟨hMCond, hMCons, fun K hK hMK hKCons ↦
        hMK.ne (Set.Subset.antisymm hMK.le (hSubM K hK hKCons (hLM.trans hMK.le)))⟩
    rw [postNumber_def, Cardinal.eq_one_iff_unique]
    refine ⟨⟨fun ⟨K₁, h₁, hK₁⟩ ⟨K₂, h₂, hK₂⟩ ↦ Subtype.ext ?_⟩, ⟨⟨M, hLM, hMPost⟩⟩⟩
    have e₁ := hK₁.eq_of_isConsistentLogic hMCond hMCons
      (hSubM K₁ hK₁.isCondLogic hK₁.isConsistentLogic h₁)
    have e₂ := hK₂.eq_of_isConsistentLogic hMCond hMCons
      (hSubM K₂ hK₂.isCondLogic hK₂.isConsistentLogic h₂)
    exact e₁.trans e₂.symm

/-- Uniqueness of Post complete extensions over a logic complete on `fmBot`. -/
theorem eq_of_postComplete_of_complete_on_fmBot {L K₁ K₂ : Set Fm} (hL : IsCondLogic L)
    (hComp : ∀ φ ∈ fmBot, φ ∈ L ∨ φ.neg ∈ L)
    (hK₁ : IsPostComplete K₁) (hSub₁ : L ⊆ K₁)
    (hK₂ : IsPostComplete K₂) (hSub₂ : L ⊆ K₂) : K₁ = K₂ := by
  have hCons : IsConsistentLogic L :=
    isConsistentLogic_iff.mpr fun hbot ↦
      isConsistentLogic_iff.mp hK₁.isConsistentLogic (hSub₁ hbot)
  have h1 := (postNumber_eq_one_iff hL hCons).mpr hComp
  rw [postNumber_def, Cardinal.eq_one_iff_unique] at h1
  exact congrArg Subtype.val (h1.1.elim ⟨K₁, hSub₁, hK₁⟩ ⟨K₂, hSub₂, hK₂⟩)

/-! ### `L`-independent sets and Segerberg's uncountable extensions theorem -/

/-- A set of formulas `Γ` is `L`-independent if no nonempty finite conjunction from `Γ` implies
in `L` a nonempty finite disjunction from `Γ` unless the two lists share a formula. -/
def IsIndependent (L Γ : Set Fm) : Prop :=
  ∀ (l₁ l₂ : List Fm), l₁ ≠ [] → l₂ ≠ [] →
    (∀ φ ∈ l₁, φ ∈ Γ) → (∀ ψ ∈ l₂, ψ ∈ Γ) →
    (CondFormula.conjList l₁).imp (CondFormula.disjList l₂) ∈ L →
    ∃ χ ∈ l₁, χ ∈ l₂

theorem isIndependent_def (L Γ : Set Fm) :
    IsIndependent L Γ =
      ∀ (l₁ l₂ : List Fm), l₁ ≠ [] → l₂ ≠ [] →
        (∀ φ ∈ l₁, φ ∈ Γ) → (∀ ψ ∈ l₂, ψ ∈ Γ) →
        (CondFormula.conjList l₁).imp (CondFormula.disjList l₂) ∈ L →
        ∃ χ ∈ l₁, χ ∈ l₂ := by rfl

theorem isIndependent_iff {L Γ : Set Fm} :
    IsIndependent L Γ ↔
      ∀ (l₁ l₂ : List Fm), l₁ ≠ [] → l₂ ≠ [] →
        (∀ φ ∈ l₁, φ ∈ Γ) → (∀ ψ ∈ l₂, ψ ∈ Γ) →
        (CondFormula.conjList l₁).imp (CondFormula.disjList l₂) ∈ L →
        ∃ χ ∈ l₁, χ ∈ l₂ := Iff.rfl

private theorem finite_setOf_mem_list (l : List Fm) : {x : Fm | x ∈ l}.Finite := by
  induction l with
  | nil =>
    have heq : {x : Fm | x ∈ ([] : List Fm)} = ∅ := by ext; simp
    rw [heq]
    exact Set.finite_empty
  | cons a l ih =>
    have heq : {x : Fm | x ∈ a :: l} = insert a {x : Fm | x ∈ l} := by ext; simp
    rw [heq]
    exact ih.insert a

private theorem exists_mem_not_mem_list {Γ : Set Fm} (hInf : Γ.Infinite) (l : List Fm) :
    ∃ x ∈ Γ, x ∉ l := by
  by_contra! hsub
  exact hInf ((finite_setOf_mem_list l).subset hsub)

/-- Over a consistent conditional logic `L`, an infinite set `Γ` is `L`-independent iff the
non-overlap implication fails for all (possibly empty) finite lists `l₁, l₂` in `Γ`. -/
theorem isIndependent_iff_forall_list_of_infinite {L Γ : Set Fm}
    (hL : IsCondLogic L) (hCons : IsConsistentLogic L) (hInf : Γ.Infinite) :
    IsIndependent L Γ ↔
      ∀ (l₁ l₂ : List Fm), (∀ φ ∈ l₁, φ ∈ Γ) → (∀ ψ ∈ l₂, ψ ∈ Γ) →
        (CondFormula.conjList l₁).imp (CondFormula.disjList l₂) ∈ L →
        ∃ χ ∈ l₁, χ ∈ l₂ := by
  rw [isIndependent_iff]
  refine ⟨fun hInd l₁ l₂ hl₁ hl₂ himp ↦ ?_,
    fun hAll l₁ l₂ _ _ hl₁ hl₂ himp ↦ hAll l₁ l₂ hl₁ hl₂ himp⟩
  by_cases h₁ : l₁ = []
  · subst h₁
    by_cases h₂ : l₂ = []
    · subst h₂
      simp only [CondFormula.conjList_nil, CondFormula.disjList_nil] at himp
      exact False.elim (isConsistentLogic_iff.mp hCons (hL.mp hL.top_mem himp))
    · obtain ⟨α, hαΓ, hαNot⟩ := exists_mem_not_mem_list hInf l₂
      have himp' : (CondFormula.conjList [α]).imp (CondFormula.disjList l₂) ∈ L := by
        refine hL.mem_of_tautology_imp₁ (CondFormula.isTautology_iff.mpr fun v c ↦ ?_) himp
        simp only [CondFormula.conjList_nil, CondFormula.conjList_cons,
          CondFormula.boolEval_imp, CondFormula.boolEval_and, CondFormula.boolEval_top]
        cases α.boolEval v c <;> cases (CondFormula.disjList l₂).boolEval v c <;> rfl
      obtain ⟨χ, hχ₁, hχ₂⟩ :=
        hInd [α] l₂ (by simp) h₂ (fun _ h ↦ List.mem_singleton.mp h ▸ hαΓ) hl₂ himp'
      exact False.elim (hαNot (List.mem_singleton.mp hχ₁ ▸ hχ₂))
  · by_cases h₂ : l₂ = []
    · subst h₂
      obtain ⟨β, hβΓ, hβNot⟩ := exists_mem_not_mem_list hInf l₁
      have himp' : (CondFormula.conjList l₁).imp (CondFormula.disjList [β]) ∈ L := by
        refine hL.mem_of_tautology_imp₁ (CondFormula.isTautology_iff.mpr fun v c ↦ ?_) himp
        simp only [CondFormula.disjList_nil, CondFormula.disjList_cons,
          CondFormula.boolEval_imp, CondFormula.boolEval_or, CondFormula.boolEval_bot]
        cases (CondFormula.conjList l₁).boolEval v c <;> cases β.boolEval v c <;> rfl
      obtain ⟨χ, hχ₁, hχ₂⟩ :=
        hInd l₁ [β] h₁ (by simp) hl₁ (fun _ h ↦ List.mem_singleton.mp h ▸ hβΓ) himp'
      exact False.elim (hβNot (List.mem_singleton.mp hχ₂ ▸ hχ₁))
    · exact hInd l₁ l₂ h₁ h₂ hl₁ hl₂ himp

private def indAssignSet {Γ : Set Fm} (Δ : Set Γ) : Set Fm :=
  {φ : Fm | ∃ x : Γ, (x ∉ Δ ∧ φ = x.1) ∨ (x ∈ Δ ∧ φ = x.1.neg)}

private theorem indAssignSet_subset_fmBot {Γ : Set Fm} (hClosed : Γ ⊆ fmBot) (Δ : Set Γ) :
    indAssignSet Δ ⊆ fmBot := by
  rintro _ ⟨x, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩
  · exact hClosed x.2
  · exact mem_fmBot_iff.mpr (CondFormula.isClosed_neg x.1 |>.mpr (mem_fmBot_iff.mp (hClosed x.2)))

private theorem split_indAssign_list {Γ : Set Fm} (Δ : Set Γ) (l : List Fm)
    (hl : ∀ γ ∈ l, γ ∈ indAssignSet Δ) :
    ∃ (l₁ l₂ : List Fm),
      (∀ φ ∈ l₁, ∃ hφ : φ ∈ Γ, (⟨φ, hφ⟩ : Γ) ∉ Δ) ∧
      (∀ ψ ∈ l₂, ∃ hψ : ψ ∈ Γ, (⟨ψ, hψ⟩ : Γ) ∈ Δ) ∧
      ∀ v c, (∀ φ ∈ l₁, φ.boolEval v c = true) → (∀ ψ ∈ l₂, ψ.boolEval v c = false) →
        (CondFormula.conjList l).boolEval v c = true := by
  induction l with
  | nil => exact ⟨[], [], fun _ h ↦ False.elim (List.not_mem_nil h),
      fun _ h ↦ False.elim (List.not_mem_nil h), fun _ _ _ _ ↦ by simp⟩
  | cons γ l ih =>
    obtain ⟨l₁, l₂, hl₁, hl₂, heval⟩ := ih (fun δ hδ ↦ hl δ (List.mem_cons_of_mem _ hδ))
    rcases hl γ List.mem_cons_self with ⟨x, ⟨hxNot, rfl⟩ | ⟨hxMem, rfl⟩⟩
    · refine ⟨x.1 :: l₁, l₂, ?_, hl₂, fun v c h₁ h₂ ↦ ?_⟩
      · intro φ hφ
        rcases List.mem_cons.mp hφ with rfl | hφ'
        · exact ⟨x.2, hxNot⟩
        · exact hl₁ φ hφ'
      · simp only [CondFormula.conjList_cons, CondFormula.boolEval_and, Bool.and_eq_true]
        exact ⟨h₁ x.1 List.mem_cons_self,
          heval v c (fun φ hφ ↦ h₁ φ (List.mem_cons_of_mem _ hφ)) h₂⟩
    · refine ⟨l₁, x.1 :: l₂, hl₁, ?_, fun v c h₁ h₂ ↦ ?_⟩
      · intro ψ hψ
        rcases List.mem_cons.mp hψ with rfl | hψ'
        · exact ⟨x.2, hxMem⟩
        · exact hl₂ ψ hψ'
      · simp only [CondFormula.conjList_cons, CondFormula.boolEval_and,
          CondFormula.boolEval_neg, Bool.and_eq_true]
        refine ⟨by simp [h₂ x.1 List.mem_cons_self],
          heval v c h₁ (fun ψ hψ ↦ h₂ ψ (List.mem_cons_of_mem _ hψ))⟩

/-- Segerberg's independent-set theorem: if a consistent conditional logic `L` admits a
countably infinite `L`-independent subset `Γ ⊆ fmBot`, then `2 ^ ℵ₀ ≤ ρ(L)`. -/
theorem two_pow_aleph0_le_postNumber_of_independent {L Γ : Set Fm}
    (hL : IsCondLogic L) (hCons : IsConsistentLogic L) (hClosed : Γ ⊆ fmBot)
    (hCount : Γ.Countable) (hInf : Γ.Infinite) (hInd : IsIndependent L Γ) :
    2 ^ Cardinal.aleph0 ≤ postNumber L := by
  have hIndAll := (isIndependent_iff_forall_list_of_infinite hL hCons hInf).mp hInd
  have hConsAssign : ∀ Δ : Set Γ, IsConsistentLogic (extJoin L (indAssignSet Δ)) := by
    intro Δ
    rw [isConsistentLogic_extJoin_iff_isConsistentSet_of_closed hL
      (indAssignSet_subset_fmBot hClosed Δ), isConsistentSet_iff, derives_iff]
    rintro ⟨l, hl, himp⟩
    obtain ⟨l₁, l₂, hl₁, hl₂, heval⟩ := split_indAssign_list Δ l hl
    have himp' : (CondFormula.conjList l₁).imp (CondFormula.disjList l₂) ∈ L := by
      refine hL.mem_of_tautology_imp₁ (CondFormula.isTautology_iff.mpr fun v c ↦ ?_) himp
      simp only [CondFormula.boolEval_imp, CondFormula.boolEval_bot]
      cases hcl : (CondFormula.conjList l).boolEval v c with
      | true => rfl
      | false =>
        cases h₁ : (CondFormula.conjList l₁).boolEval v c with
        | false => rfl
        | true =>
          cases h₂ : (CondFormula.disjList l₂).boolEval v c with
          | true => rfl
          | false =>
            simp only [CondFormula.boolEval_conjList, List.all_eq_true] at h₁
            simp only [CondFormula.boolEval_disjList, List.any_eq_false] at h₂
            have htrue := heval v c h₁ (fun ψ hψ ↦ Bool.eq_false_iff.mpr (h₂ ψ hψ))
            rw [hcl] at htrue
            cases htrue
    obtain ⟨χ, hχ₁, hχ₂⟩ :=
      hIndAll l₁ l₂ (fun φ hφ ↦ (hl₁ φ hφ).1) (fun ψ hψ ↦ (hl₂ ψ hψ).1) himp'
    obtain ⟨hχΓ₁, hNotΔ⟩ := hl₁ χ hχ₁
    obtain ⟨_, hInΔ⟩ := hl₂ χ hχ₂
    exact hNotΔ hInΔ
  let extOf (Δ : Set Γ) : {K : Set Fm // L ⊆ K ∧ IsPostComplete K} :=
    let hEx := exists_postComplete_extension (isCondLogic_extJoin L (indAssignSet Δ))
      (hConsAssign Δ)
    ⟨Classical.choose hEx,
      (subset_extJoin_left L (indAssignSet Δ)).trans (Classical.choose_spec hEx).1,
      (Classical.choose_spec hEx).2⟩
  have hInj : Function.Injective extOf := by
    intro Δ₁ Δ₂ hEq
    have hSetEq : (extOf Δ₁).1 = (extOf Δ₂).1 := congrArg Subtype.val hEq
    ext x
    constructor
    · intro hx₁
      by_contra hx₂
      have hneg : x.1.neg ∈ (extOf Δ₂).1 :=
        hSetEq ▸ (Classical.choose_spec (exists_postComplete_extension
          (isCondLogic_extJoin L (indAssignSet Δ₁)) (hConsAssign Δ₁))).1
          (subset_extJoin_right L _ ⟨x, Or.inr ⟨hx₁, rfl⟩⟩)
      have hpos : x.1 ∈ (extOf Δ₂).1 :=
        (Classical.choose_spec (exists_postComplete_extension
          (isCondLogic_extJoin L (indAssignSet Δ₂)) (hConsAssign Δ₂))).1
          (subset_extJoin_right L _ ⟨x, Or.inl ⟨hx₂, rfl⟩⟩)
      exact isConsistentLogic_iff.mp (extOf Δ₂).2.2.isConsistentLogic
        (bot_mem_of_mem_and_neg_mem (extOf Δ₂).2.2.isCondLogic hpos hneg)
    · intro hx₂
      by_contra hx₁
      have hpos : x.1 ∈ (extOf Δ₂).1 :=
        hSetEq ▸ (Classical.choose_spec (exists_postComplete_extension
          (isCondLogic_extJoin L (indAssignSet Δ₁)) (hConsAssign Δ₁))).1
          (subset_extJoin_right L _ ⟨x, Or.inl ⟨hx₁, rfl⟩⟩)
      have hneg : x.1.neg ∈ (extOf Δ₂).1 :=
        (Classical.choose_spec (exists_postComplete_extension
          (isCondLogic_extJoin L (indAssignSet Δ₂)) (hConsAssign Δ₂))).1
          (subset_extJoin_right L _ ⟨x, Or.inr ⟨hx₂, rfl⟩⟩)
      exact isConsistentLogic_iff.mp (extOf Δ₂).2.2.isConsistentLogic
        (bot_mem_of_mem_and_neg_mem (extOf Δ₂).2.2.isCondLogic hpos hneg)
  have hCardΓ : Cardinal.mk Γ = Cardinal.aleph0 :=
    le_antisymm (Cardinal.le_aleph0_iff_set_countable.mpr hCount)
      (Cardinal.aleph0_le_mk_set.mpr hInf)
  rw [postNumber_def, ← hCardΓ, ← Cardinal.mk_set]
  exact Cardinal.mk_le_of_injective hInj

/-- Tight continuum Post number `ρ(L) = 2 ^ ℵ₀` whenever `L` has a countably infinite
`L`-independent subset of `fmBot`. -/
theorem postNumber_eq_two_pow_aleph0_of_independent {L Γ : Set Fm}
    (hL : IsCondLogic L) (hCons : IsConsistentLogic L) (hClosed : Γ ⊆ fmBot)
    (hCount : Γ.Countable) (hInf : Γ.Infinite) (hInd : IsIndependent L Γ) :
    postNumber L = 2 ^ Cardinal.aleph0 :=
  le_antisymm (postNumber_le_two_pow_aleph0 L)
    (two_pow_aleph0_le_postNumber_of_independent hL hCons hClosed hCount hInf hInd)

end Papers.arxiv_2607_21320

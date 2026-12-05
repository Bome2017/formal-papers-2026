module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sucharita Biswas,
"Families of Shape-Wilf-Equivalent Claw-Shaped Partially Ordered Patterns",
arXiv:2604.27683 (2026-04-30), https://arxiv.org/abs/2604.27683.
Original paper copyright (c) 2026 Sucharita Biswas, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Combinatorics.PermutationPattern.FerrersWilf
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Partially Ordered Patterns, Ferrers-Board Avoidance, and Claw Families

This module formalizes partially ordered patterns (POPs) on `Fin m`, containment and avoidance
in permutations (`Equiv.Perm.ContainsPOP`, `Equiv.Perm.AvoidsPOP`, `Equiv.Perm.AvoidsPOPSet`),
equivalence with avoiding linear extensions, Ferrers-board transversal containment and avoidance
(`Equiv.Perm.ContainsBoardPOP`, `Equiv.Perm.AvoidsBoardPOPSet`, `IsBoardTransversalAvoidingPOPSet`)
built on `IsFerrersBoard` and `IsBoardTransversal`, shape-Wilf-equivalence (`IsShapeWilfEquivalent`)
and its implication for classical Wilf-equivalence (`IsPOPWilfEquivalent` and
`PatternPerm.IsWilfEquivalent`), bottom-to-top row lengths of French Ferrers boards (`rowLength`,
`boardOfRowLengths`), claw-shaped POPs (`clawPOP`, `permClawPOP`), and the parametric claw
families `clawFamily` ($P^a_{(m,k,d)}$).

## Main declarations

- `PartiallyOrderedPattern`, `PartiallyOrderedPattern.lt`, `PartiallyOrderedPattern.toPartialOrder`,
  `PartiallyOrderedPattern.chain`, `PartiallyOrderedPattern.IsLinearExtension`,
  `PartiallyOrderedPattern.linearExtensions`: finite POPs, classical chains, and linear extensions.
- `Equiv.Perm.ContainsPOP`, `Equiv.Perm.AvoidsPOP`, `Equiv.Perm.AvoidsPOPSet`,
  `Equiv.Perm.containsPOP_chain_iff`, `Equiv.Perm.containsPOP_iff_exists_linearExtension`:
  POP containment and avoidance and equivalence with linear extensions.
- `introExamplePOP`, `linearExtensions_introExamplePOP_eq`,
  `perm45213_contains_introExamplePOP`, `card_introExamplePOP_occurrences_45213`:
  the introductory 4-element POP example and its two occurrences in `45213`.
- `BoardTransversal`, `boardEquivOfPerm`, `boardTransversalEquivIsBoardTransversal`,
  `Equiv.Perm.ContainsBoardPOP`, `Equiv.Perm.AvoidsBoardPOP`, `Equiv.Perm.AvoidsBoardPOPSet`,
  `IsBoardTransversalAvoidingPOPSet`, `boardTransversalAvoidingEquiv`,
  `IsPOPWilfEquivalent`, `IsShapeWilfEquivalent`,
  `IsShapeWilfEquivalent.isPOPWilfEquivalent`, `isShapeWilfEquivalent_implies_isWilfEquivalent`:
  Ferrers-board pattern avoidance and shape-Wilf-equivalence.
- `rowCols`, `rowLength`, `mem_rowCols_iff_lt_rowLength`, `antitone_rowLength`,
  `boardOfRowLengths`: bottom-to-top row-length characterization of Ferrers boards.
- `clawPOP`, `permClawPOP`, `permClawPOP_eq_clawPOP`, `clawFamily`, `mem_clawFamily_iff`,
  `clawFamily_zero_eq`, `Equiv.Perm.avoidsBoardPOPSet_clawFamily_iff`: claw-shaped POPs and
  families $P^a_{(m,k,d)}$.

## Source correspondence

Corresponds to Section 1 of `arXiv:2604.27683`:
- POP definition, linear-extension correspondence, and introductory example (`45213`):
  `PartiallyOrderedPattern`, `Equiv.Perm.ContainsPOP`,
  `Equiv.Perm.avoidsPOP_iff_forall_avoidsPattern_linearExtensions`, `introExamplePOP`,
  `linearExtensions_introExamplePOP_eq`, `card_introExamplePOP_occurrences_45213`.
- Ferrers boards, transversals $S_\lambda$, board avoidance $S_\lambda(P)$, Wilf-equivalence,
  and shape-Wilf-equivalence ($\sim_s$ implies $\sim$): `BoardTransversal`,
  `Equiv.Perm.AvoidsBoardPOPSet`, `IsShapeWilfEquivalent`,
  `IsShapeWilfEquivalent.isPOPWilfEquivalent`, `isShapeWilfEquivalent_implies_isWilfEquivalent`.
- Claw-shaped POPs (Figure 1) and families $P^a_{(m,k,d)}$: `clawPOP`, `permClawPOP`,
  `permClawPOP_eq_clawPOP`, `clawFamily`, `clawFamily_zero_eq`.
- Note on Ferrers indexing: Section 1 mentions top-to-bottom row indexing in prose while its
  matrix formula and all worked examples index rows bottom-to-top; we use the consistent
  bottom-to-top French Ferrers convention matching `IsFerrersBoard` and the paper's worked
  transversals.
-/

@[expose] public section

namespace Papers.arxiv_2604_27683

/-! ### 1. Partially ordered patterns and linear extensions -/

/-- A partially ordered pattern (POP) of size `m`, represented by a partial order `le` on
`Fin m`. -/
@[ext]
structure PartiallyOrderedPattern (m : ℕ) where
  /-- The partial order relation `i ≤_P j` on positions `Fin m`. -/
  le : Fin m → Fin m → Prop
  /-- Reflexivity of `le`. -/
  le_refl : ∀ x, le x x
  /-- Transitivity of `le`. -/
  le_trans : ∀ x y z, le x y → le y z → le x z
  /-- Antisymmetry of `le`. -/
  le_antisymm : ∀ x y, le x y → le y x → x = y

namespace PartiallyOrderedPattern

section Core

variable {m : ℕ}

/-- The strict partial order `i <_P j` associated with a POP `p`. -/
def lt (p : PartiallyOrderedPattern m) (i j : Fin m) : Prop :=
  p.le i j ∧ i ≠ j

theorem lt_def (p : PartiallyOrderedPattern m) (i j : Fin m) :
    p.lt i j ↔ p.le i j ∧ i ≠ j := Iff.rfl

@[grind =]
theorem lt_iff (p : PartiallyOrderedPattern m) (i j : Fin m) :
    p.lt i j ↔ p.le i j ∧ i ≠ j := Iff.rfl

/-- Computable decidability of `p.lt` whenever `p.le` is decidable. -/
instance instDecidableRelLt (p : PartiallyOrderedPattern m) [DecidableRel p.le] :
    DecidableRel p.lt :=
  fun i j ↦ inferInstanceAs (Decidable (p.le i j ∧ i ≠ j))

/-- Irreflexivity of `p.lt`. -/
theorem lt_irrefl (p : PartiallyOrderedPattern m) (i : Fin m) : ¬ p.lt i i :=
  fun h ↦ h.2 rfl

/-- Asymmetry of `p.lt`. -/
theorem lt_asymm (p : PartiallyOrderedPattern m) {i j : Fin m} (h : p.lt i j) : ¬ p.lt j i :=
  fun hji ↦ h.2 (p.le_antisymm i j h.1 hji.1)

/-- Transitivity of `p.lt`. -/
theorem lt_trans (p : PartiallyOrderedPattern m) {i j k : Fin m}
    (hij : p.lt i j) (hjk : p.lt j k) : p.lt i k :=
  ⟨p.le_trans i j k hij.1 hjk.1, fun hik ↦ hij.2 (p.le_antisymm i j hij.1 (hik ▸ hjk.1))⟩

/-- Bundled `PartialOrder (Fin m)` determined by a POP `p` (kept as a `def` to avoid instance
conflict with `Fin.partialOrder`). -/
@[instance_reducible]
def toPartialOrder (p : PartiallyOrderedPattern m) : PartialOrder (Fin m) where
  le := p.le
  lt := p.lt
  le_refl := p.le_refl
  le_trans := p.le_trans
  le_antisymm := p.le_antisymm
  lt_iff_le_not_ge a b := by
    refine ⟨fun ⟨hab, hne⟩ ↦ ⟨hab, fun hba ↦ hne (p.le_antisymm a b hab hba)⟩,
      fun ⟨hab, hn⟩ ↦ ⟨hab, fun heq ↦ hn (heq ▸ p.le_refl a)⟩⟩

/-- Every classical permutation pattern `σ : PatternPerm` defines a chain POP on `Fin σ.size`. -/
def chain (σ : PatternPerm) : PartiallyOrderedPattern σ.size where
  le i j := σ.perm i ≤ σ.perm j
  le_refl _ := le_rfl
  le_trans _ _ _ h1 h2 := _root_.le_trans h1 h2
  le_antisymm _ _ h1 h2 := σ.perm.injective (_root_.le_antisymm h1 h2)

@[simp, grind =]
theorem chain_le_iff (σ : PatternPerm) (i j : Fin σ.size) :
    (chain σ).le i j ↔ σ.perm i ≤ σ.perm j := Iff.rfl

@[simp, grind =]
theorem chain_lt_iff (σ : PatternPerm) (i j : Fin σ.size) :
    (chain σ).lt i j ↔ σ.perm i < σ.perm j := by
  rw [lt_iff, chain_le_iff, lt_iff_le_and_ne]
  exact and_congr_right fun _ ↦
    ⟨fun h heq ↦ h (σ.perm.injective heq), fun h heq ↦ h (heq ▸ rfl)⟩

/-- Computable decidability of `(chain σ).le`. -/
instance instDecidableRelChainLe (σ : PatternPerm) : DecidableRel (chain σ).le :=
  fun i j ↦ inferInstanceAs (Decidable (σ.perm i ≤ σ.perm j))

/-- A function `σ : Fin m → Fin m` is a linear extension of `p` when it preserves all strict
inequalities of `p`. -/
def IsLinearExtension (p : PartiallyOrderedPattern m) (σ : Fin m → Fin m) : Prop :=
  ∀ i j : Fin m, p.lt i j → σ i < σ j

theorem isLinearExtension_def (p : PartiallyOrderedPattern m) (σ : Fin m → Fin m) :
    p.IsLinearExtension σ ↔ ∀ i j : Fin m, p.lt i j → σ i < σ j := Iff.rfl

@[simp, grind =]
theorem isLinearExtension_iff (p : PartiallyOrderedPattern m) (σ : Fin m → Fin m) :
    p.IsLinearExtension σ ↔ ∀ i j : Fin m, p.lt i j → σ i < σ j := Iff.rfl

/-- Computable decidability of `IsLinearExtension`. -/
instance instDecidableIsLinearExtension (p : PartiallyOrderedPattern m) [DecidableRel p.le]
    (σ : Fin m → Fin m) : Decidable (p.IsLinearExtension σ) :=
  inferInstanceAs (Decidable (∀ i j : Fin m, p.lt i j → σ i < σ j))

/-- The finite set of all classical `PatternPerm` linear extensions of a nonempty POP `p`. -/
def linearExtensions (hm : 0 < m) (p : PartiallyOrderedPattern m) [DecidableRel p.le] :
    Finset PatternPerm :=
  (Finset.univ.filter (fun σ : Equiv.Perm (Fin m) ↦ p.IsLinearExtension σ)).map
    ⟨PatternPerm.ofPerm hm, PatternPerm.ofPerm_injective hm⟩

@[simp, grind =]
theorem mem_linearExtensions (hm : 0 < m) (p : PartiallyOrderedPattern m) [DecidableRel p.le]
    {σ : PatternPerm} :
    σ ∈ p.linearExtensions hm ↔
      ∃ h : σ.size = m, p.IsLinearExtension (fun i ↦ (σ.perm (i.cast h.symm)).cast h) := by
  simp only [linearExtensions, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    exact ⟨rfl, fun i j hij ↦ hτ i j hij⟩
  · rintro ⟨h, hτ⟩
    cases σ with
    | mk sz hsz q =>
      dsimp only at h
      subst h
      exact ⟨q, fun i j hij ↦ hτ i j hij, rfl⟩

end Core

end PartiallyOrderedPattern

/-! ### 2. POP containment and avoidance in permutations -/

namespace Equiv.Perm

section POPContainment

/-- A permutation `ω : Equiv.Perm (Fin n)` contains the POP `p : PartiallyOrderedPattern m` if
there is a strictly increasing position embedding `e : Fin m ↪o Fin n` preserving `p.lt`. -/
def ContainsPOP {n m : ℕ} (ω : _root_.Equiv.Perm (Fin n)) (p : PartiallyOrderedPattern m) : Prop :=
  ∃ e : Fin m ↪o Fin n, ∀ i j : Fin m, p.lt i j → ω (e i) < ω (e j)

/-- A permutation `ω : Equiv.Perm (Fin n)` avoids the POP `p`. -/
def AvoidsPOP {n m : ℕ} (ω : _root_.Equiv.Perm (Fin n)) (p : PartiallyOrderedPattern m) : Prop :=
  ¬ ContainsPOP ω p

/-- A permutation `ω : Equiv.Perm (Fin n)` avoids every POP in a finite set `P`. -/
def AvoidsPOPSet {n m : ℕ} (ω : _root_.Equiv.Perm (Fin n))
    (P : Finset (PartiallyOrderedPattern m)) : Prop :=
  ∀ p ∈ P, AvoidsPOP ω p

theorem containsPOP_def {n m : ℕ} (ω : _root_.Equiv.Perm (Fin n))
    (p : PartiallyOrderedPattern m) :
    ContainsPOP ω p ↔ ∃ e : Fin m ↪o Fin n, ∀ i j : Fin m, p.lt i j → ω (e i) < ω (e j) :=
  Iff.rfl

theorem avoidsPOP_def {n m : ℕ} (ω : _root_.Equiv.Perm (Fin n)) (p : PartiallyOrderedPattern m) :
    AvoidsPOP ω p ↔ ¬ ContainsPOP ω p := Iff.rfl

@[simp, grind =]
theorem avoidsPOP_iff {n m : ℕ} (ω : _root_.Equiv.Perm (Fin n)) (p : PartiallyOrderedPattern m) :
    AvoidsPOP ω p ↔ ¬ ContainsPOP ω p := Iff.rfl

theorem avoidsPOPSet_def {n m : ℕ} (ω : _root_.Equiv.Perm (Fin n))
    (P : Finset (PartiallyOrderedPattern m)) :
    AvoidsPOPSet ω P ↔ ∀ p ∈ P, AvoidsPOP ω p := Iff.rfl

@[simp, grind =]
theorem avoidsPOPSet_iff {n m : ℕ} (ω : _root_.Equiv.Perm (Fin n))
    (P : Finset (PartiallyOrderedPattern m)) :
    AvoidsPOPSet ω P ↔ ∀ p ∈ P, AvoidsPOP ω p := Iff.rfl

private theorem orderEmb_eq_cast_enumFinset {m n : ℕ} (e : Fin m ↪o Fin n) :
    ∃ (S : Finset (Fin n)) (hS : S.card = m),
      S ∈ (Finset.univ : Finset (Fin n)).powersetCard m ∧
        ∀ i : Fin m, e i = PatternPerm.enumFinset S (i.cast hS.symm) := by
  let S : Finset (Fin n) := Finset.univ.map e.toEmbedding
  have hS : S.card = m := by simp [S]
  have hS_mem : S ∈ (Finset.univ : Finset (Fin n)).powersetCard m :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS⟩
  refine ⟨S, hS, hS_mem, fun i ↦ ?_⟩
  let g : Fin m ↪o Fin n :=
    (Fin.castOrderIso hS.symm).toOrderEmbedding.trans (PatternPerm.enumFinset S)
  have he_mem : ∀ x : Fin m, e x ∈ S := fun x ↦
    Finset.mem_map.mpr ⟨x, Finset.mem_univ _, rfl⟩
  have hg_mem : ∀ x : Fin m, g x ∈ S := fun x ↦
    PatternPerm.enumFinset_mem S (x.cast hS.symm)
  have h1 : e = S.orderEmbOfFin hS := Finset.orderEmbOfFin_unique' hS he_mem
  have h2 : g = S.orderEmbOfFin hS := Finset.orderEmbOfFin_unique' hS hg_mem
  exact congrArg (fun f : Fin m ↪o Fin n ↦ f i) (h1.trans h2.symm)

/-- Subset-enumeration characterization of `Equiv.Perm.ContainsPOP`. -/
theorem containsPOP_iff_exists_attach {n m : ℕ} (ω : _root_.Equiv.Perm (Fin n))
    (p : PartiallyOrderedPattern m) :
    ContainsPOP ω p ↔
      ∃ S ∈ ((Finset.univ : Finset (Fin n)).powersetCard m).attach,
        ∀ i j : Fin m, p.lt i j →
          ω (PatternPerm.enumFinset S.1 (i.cast (Finset.mem_powersetCard.mp S.2).2.symm)) <
            ω (PatternPerm.enumFinset S.1 (j.cast (Finset.mem_powersetCard.mp S.2).2.symm)) := by
  constructor
  · rintro ⟨e, he⟩
    obtain ⟨S, hS, hS_mem, hcast⟩ := orderEmb_eq_cast_enumFinset e
    refine ⟨⟨S, hS_mem⟩, Finset.mem_attach _ _, fun i j hij ↦ ?_⟩
    simpa only [← hcast i, ← hcast j] using he i j hij
  · rintro ⟨⟨S, hS_mem⟩, _, hlt⟩
    have hS : S.card = m := (Finset.mem_powersetCard.mp hS_mem).2
    refine ⟨(Fin.castOrderIso hS.symm).toOrderEmbedding.trans (PatternPerm.enumFinset S),
      fun i j hij ↦ hlt i j hij⟩

/-- Computable decidability of `Equiv.Perm.ContainsPOP`. -/
instance instDecidableContainsPOP {n m : ℕ} (ω : _root_.Equiv.Perm (Fin n))
    (p : PartiallyOrderedPattern m) [DecidableRel p.le] :
    Decidable (ContainsPOP ω p) :=
  decidable_of_iff _ (containsPOP_iff_exists_attach ω p).symm

/-- Computable decidability of `Equiv.Perm.AvoidsPOP`. -/
instance instDecidableAvoidsPOP {n m : ℕ} (ω : _root_.Equiv.Perm (Fin n))
    (p : PartiallyOrderedPattern m) [DecidableRel p.le] :
    Decidable (AvoidsPOP ω p) :=
  inferInstanceAs (Decidable (¬ ContainsPOP ω p))

/-- Containment of a chain POP coincides with classical pattern containment. -/
theorem containsPOP_chain_iff {n : ℕ} (ω : _root_.Equiv.Perm (Fin n)) (σ : PatternPerm) :
    ContainsPOP ω (PartiallyOrderedPattern.chain σ) ↔ ω.ContainsPattern σ := by
  rw [containsPOP_def, _root_.Equiv.Perm.containsPattern_iff_exists_orderEmbedding]
  refine exists_congr fun e ↦ ⟨fun h i j ↦ ?_, fun h i j hij ↦ ?_⟩
  · constructor
    · intro hlt
      by_contra hle
      rw [not_lt] at hle
      rcases eq_or_lt_of_le hle with heq | hlt'
      · exact hlt.ne (congrArg (fun k ↦ ω (e k)) (σ.perm.injective heq.symm))
      · have hlt2 := h j i ((PartiallyOrderedPattern.chain_lt_iff σ j i).mpr hlt')
        exact hlt.asymm hlt2
    · intro hlt
      exact h i j ((PartiallyOrderedPattern.chain_lt_iff σ i j).mpr hlt)
  · exact (h i j).mpr ((PartiallyOrderedPattern.chain_lt_iff σ i j).mp hij)

/-- Avoidance of a chain POP coincides with classical pattern avoidance. -/
theorem avoidsPOP_chain_iff {n : ℕ} (ω : _root_.Equiv.Perm (Fin n)) (σ : PatternPerm) :
    AvoidsPOP ω (PartiallyOrderedPattern.chain σ) ↔ ω.AvoidsPattern σ := by
  rw [avoidsPOP_iff, _root_.Equiv.Perm.avoidsPattern_iff, containsPOP_chain_iff]

/-- A permutation contains a nonempty POP `p` iff it contains one of its classical linear
extensions. -/
theorem containsPOP_iff_exists_linearExtension {n m : ℕ} (hm : 0 < m)
    (ω : _root_.Equiv.Perm (Fin n)) (p : PartiallyOrderedPattern m) [DecidableRel p.le] :
    ContainsPOP ω p ↔ ∃ σ ∈ p.linearExtensions hm, ω.ContainsPattern σ := by
  constructor
  · rintro ⟨e, he⟩
    let τ : PatternPerm :=
      PatternPerm.ofTuple hm (fun i ↦ ω (e i)) (ω.injective.comp e.injective)
    have hτ_mem : τ ∈ p.linearExtensions hm := by
      rw [PartiallyOrderedPattern.mem_linearExtensions]
      refine ⟨rfl, fun i j hij ↦ ?_⟩
      exact (PatternPerm.isOrderIsomorphic_ofTuple hm (fun k ↦ ω (e k))
        (ω.injective.comp e.injective) i j).mpr (he i j hij)
    refine ⟨τ, hτ_mem, ?_⟩
    rw [_root_.Equiv.Perm.containsPattern_iff_exists_orderEmbedding]
    exact ⟨e, (PatternPerm.isOrderIsomorphic_ofTuple hm (fun k ↦ ω (e k))
      (ω.injective.comp e.injective)).symm⟩
  · rintro ⟨σ, hσ_mem, hcont⟩
    rw [PartiallyOrderedPattern.mem_linearExtensions] at hσ_mem
    rcases hσ_mem with ⟨hsz, hlin⟩
    rw [_root_.Equiv.Perm.containsPattern_iff_exists_orderEmbedding] at hcont
    rcases hcont with ⟨e, he⟩
    refine ⟨(Fin.castOrderIso hsz.symm).toOrderEmbedding.trans e, fun i j hij ↦ ?_⟩
    exact (he (i.cast hsz.symm) (j.cast hsz.symm)).mpr (hlin i j hij)

/-- A permutation avoids a nonempty POP `p` iff it avoids every classical linear extension of `p`.
-/
theorem avoidsPOP_iff_forall_avoidsPattern_linearExtensions {n m : ℕ} (hm : 0 < m)
    (ω : _root_.Equiv.Perm (Fin n)) (p : PartiallyOrderedPattern m) [DecidableRel p.le] :
    AvoidsPOP ω p ↔ ∀ σ ∈ p.linearExtensions hm, ω.AvoidsPattern σ := by
  rw [avoidsPOP_iff, containsPOP_iff_exists_linearExtension hm ω p, not_exists]
  exact forall_congr' fun σ ↦ by simp [_root_.Equiv.Perm.avoidsPattern_iff]

end POPContainment

end Equiv.Perm

/-! ### 3. Introductory POP example (`main.tex`, Section 1) -/

section IntroExample

/-- The 4-element POP with `1 > 2` and `1 > 4`, `3` unconstrained, and `2, 4` incomparable,
indexed on `Fin 4` as `1 < 0` and `3 < 0`. -/
def introExamplePOP : PartiallyOrderedPattern 4 where
  le i j := i = j ∨ (j = 0 ∧ (i = 1 ∨ i = 3))
  le_refl _ := Or.inl rfl
  le_trans x y z hxy hyz := by
    rcases hxy with rfl | ⟨rfl, hx⟩
    · exact hyz
    · rcases hyz with rfl | ⟨rfl, hy⟩
      · exact Or.inr ⟨rfl, hx⟩
      · rcases hy with h | h <;> exact absurd h (by decide)
  le_antisymm x y hxy hyx := by
    rcases hxy with rfl | ⟨rfl, hx⟩
    · rfl
    · rcases hyx with rfl | ⟨h0, _⟩
      · rfl
      · rcases hx with rfl | rfl <;> exact absurd h0 (by decide)

/-- Computable decidability of `introExamplePOP.le`. -/
instance instDecidableRelIntroExamplePOPLe : DecidableRel introExamplePOP.le :=
  fun i j ↦ inferInstanceAs (Decidable (i = j ∨ (j = 0 ∧ (i = 1 ∨ i = 3))))

/-- The linear extensions of `introExamplePOP` are exactly `{3142, 3241, 4123, 4132, 4213, 4231,
4312, 4321}`. -/
theorem linearExtensions_introExamplePOP_eq :
    introExamplePOP.linearExtensions (by decide) =
      { PatternPerm.ofList [3, 1, 4, 2] (by decide) (by decide) (by decide),
        PatternPerm.ofList [3, 2, 4, 1] (by decide) (by decide) (by decide),
        PatternPerm.ofList [4, 1, 2, 3] (by decide) (by decide) (by decide),
        PatternPerm.ofList [4, 1, 3, 2] (by decide) (by decide) (by decide),
        PatternPerm.ofList [4, 2, 1, 3] (by decide) (by decide) (by decide),
        PatternPerm.ofList [4, 2, 3, 1] (by decide) (by decide) (by decide),
        PatternPerm.ofList [4, 3, 1, 2] (by decide) (by decide) (by decide),
        PatternPerm.ofList [4, 3, 2, 1] (by decide) (by decide) (by decide) } := by
  decide

/-- The permutation `45213` contains `introExamplePOP`. -/
theorem perm45213_contains_introExamplePOP :
    Equiv.Perm.ContainsPOP
      (PatternPerm.ofList [4, 5, 2, 1, 3] (by decide) (by decide) (by decide)).perm
      introExamplePOP := by
  decide

/-- In `45213`, there are exactly `2` position subsets realizing `introExamplePOP` (namely the
subsequences `4213` and `5213`). -/
theorem card_introExamplePOP_occurrences_45213 :
    (((Finset.univ : Finset (Fin 5)).powersetCard 4).attach.filter fun S ↦
      ∀ i j : Fin 4, introExamplePOP.lt i j →
        (PatternPerm.ofList [4, 5, 2, 1, 3] (by decide) (by decide) (by decide)).perm
            (PatternPerm.enumFinset S.1 (i.cast (Finset.mem_powersetCard.mp S.2).2.symm)) <
          (PatternPerm.ofList [4, 5, 2, 1, 3] (by decide) (by decide) (by decide)).perm
            (PatternPerm.enumFinset S.1 (j.cast (Finset.mem_powersetCard.mp S.2).2.symm))).card =
      2 := by
  decide

end IntroExample

/-! ### 4. Ferrers-board transversals and shape-Wilf-equivalence -/

section FerrersBoardsAndShapeWilf

/-- A transversal of an `n × n` board `F : Fin n → Fin n → Prop` is a permutation
`ω : Equiv.Perm (Fin n)` all of whose entries `(c, ω c)` lie in `F`. -/
abbrev BoardTransversal {n : ℕ} (F : Fin n → Fin n → Prop) : Type :=
  {ω : Equiv.Perm (Fin n) // ∀ c : Fin n, F c (ω c)}

/-- View `ω : Equiv.Perm (Fin n)` as a bijection `(Finset.univ : Finset (Fin n)) ≃ Finset.univ`. -/
def boardEquivOfPerm {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    (Finset.univ : Finset (Fin n)) ≃ (Finset.univ : Finset (Fin n)) where
  toFun c := ⟨ω c.1, Finset.mem_univ _⟩
  invFun r := ⟨ω.symm r.1, Finset.mem_univ _⟩
  left_inv c := Subtype.ext (ω.symm_apply_apply c.1)
  right_inv r := Subtype.ext (ω.apply_symm_apply r.1)

@[simp, grind =]
theorem boardEquivOfPerm_apply {n : ℕ} (ω : Equiv.Perm (Fin n))
    (c : (Finset.univ : Finset (Fin n))) :
    (boardEquivOfPerm ω c).1 = ω c.1 := rfl

@[simp, grind =]
theorem boardEquivOfPerm_symm_apply {n : ℕ} (ω : Equiv.Perm (Fin n))
    (r : (Finset.univ : Finset (Fin n))) :
    ((boardEquivOfPerm ω).symm r).1 = ω.symm r.1 := rfl

/-- Canonical equivalence between `BoardTransversal F` and `IsBoardTransversal F` on
`(Finset.univ : Finset (Fin n)) ≃ Finset.univ`. -/
def boardTransversalEquivIsBoardTransversal {n : ℕ} (F : Fin n → Fin n → Prop) :
    BoardTransversal F ≃
      {f : (Finset.univ : Finset (Fin n)) ≃ (Finset.univ : Finset (Fin n)) //
        IsBoardTransversal F f} where
  toFun ω := ⟨boardEquivOfPerm ω.1, fun c ↦ ω.2 c.1⟩
  invFun f :=
    ⟨{ toFun := fun c ↦ (f.1 ⟨c, Finset.mem_univ _⟩).1
       invFun := fun r ↦ (f.1.symm ⟨r, Finset.mem_univ _⟩).1
       left_inv := fun c ↦ congrArg Subtype.val (f.1.symm_apply_apply ⟨c, Finset.mem_univ _⟩)
       right_inv := fun r ↦ congrArg Subtype.val (f.1.apply_symm_apply ⟨r, Finset.mem_univ _⟩) },
      fun c ↦ f.2 ⟨c, Finset.mem_univ _⟩⟩
  left_inv _ := Subtype.ext (Equiv.ext fun _ ↦ rfl)
  right_inv _ := Subtype.ext (Equiv.ext fun _ ↦ Subtype.ext rfl)

end FerrersBoardsAndShapeWilf

namespace Equiv.Perm

section BoardPOPContainment

/-- A permutation `ω : Equiv.Perm (Fin n)` contains the POP `p` inside a board `F` if there
exists a strictly increasing map `e : Fin m ↪o Fin n` such that every cell `(e i, ω (e j))` of
the induced `m × m` submatrix lies in `F`, and `ω ∘ e` preserves `p.lt`. -/
def ContainsBoardPOP {n m : ℕ} (F : Fin n → Fin n → Prop) (ω : _root_.Equiv.Perm (Fin n))
    (p : PartiallyOrderedPattern m) : Prop :=
  ∃ e : Fin m ↪o Fin n, (∀ i j : Fin m, F (e i) (ω (e j))) ∧
    (∀ i j : Fin m, p.lt i j → ω (e i) < ω (e j))

/-- A permutation `ω : Equiv.Perm (Fin n)` avoids the POP `p` inside the board `F`. -/
def AvoidsBoardPOP {n m : ℕ} (F : Fin n → Fin n → Prop) (ω : _root_.Equiv.Perm (Fin n))
    (p : PartiallyOrderedPattern m) : Prop :=
  ¬ ContainsBoardPOP F ω p

/-- A permutation `ω : Equiv.Perm (Fin n)` avoids every POP in `P` inside the board `F`. -/
def AvoidsBoardPOPSet {n m : ℕ} (F : Fin n → Fin n → Prop) (ω : _root_.Equiv.Perm (Fin n))
    (P : Finset (PartiallyOrderedPattern m)) : Prop :=
  ∀ p ∈ P, AvoidsBoardPOP F ω p

theorem containsBoardPOP_def {n m : ℕ} (F : Fin n → Fin n → Prop)
    (ω : _root_.Equiv.Perm (Fin n)) (p : PartiallyOrderedPattern m) :
    ContainsBoardPOP F ω p ↔
      ∃ e : Fin m ↪o Fin n, (∀ i j : Fin m, F (e i) (ω (e j))) ∧
        (∀ i j : Fin m, p.lt i j → ω (e i) < ω (e j)) :=
  Iff.rfl

theorem avoidsBoardPOP_def {n m : ℕ} (F : Fin n → Fin n → Prop)
    (ω : _root_.Equiv.Perm (Fin n)) (p : PartiallyOrderedPattern m) :
    AvoidsBoardPOP F ω p ↔ ¬ ContainsBoardPOP F ω p := Iff.rfl

@[simp, grind =]
theorem avoidsBoardPOP_iff {n m : ℕ} (F : Fin n → Fin n → Prop)
    (ω : _root_.Equiv.Perm (Fin n)) (p : PartiallyOrderedPattern m) :
    AvoidsBoardPOP F ω p ↔ ¬ ContainsBoardPOP F ω p := Iff.rfl

theorem avoidsBoardPOPSet_def {n m : ℕ} (F : Fin n → Fin n → Prop)
    (ω : _root_.Equiv.Perm (Fin n)) (P : Finset (PartiallyOrderedPattern m)) :
    AvoidsBoardPOPSet F ω P ↔ ∀ p ∈ P, AvoidsBoardPOP F ω p := Iff.rfl

@[simp, grind =]
theorem avoidsBoardPOPSet_iff {n m : ℕ} (F : Fin n → Fin n → Prop)
    (ω : _root_.Equiv.Perm (Fin n)) (P : Finset (PartiallyOrderedPattern m)) :
    AvoidsBoardPOPSet F ω P ↔ ∀ p ∈ P, AvoidsBoardPOP F ω p := Iff.rfl

/-- On the full `n × n` square board `fun _ _ ↦ True`, board POP containment coincides with
ordinary POP containment. -/
@[simp, grind =]
theorem containsBoardPOP_top_iff {n m : ℕ} (ω : _root_.Equiv.Perm (Fin n))
    (p : PartiallyOrderedPattern m) :
    ContainsBoardPOP (fun _ _ ↦ True) ω p ↔ ContainsPOP ω p := by
  simp only [containsBoardPOP_def, containsPOP_def, implies_true, true_and]

/-- On the full `n × n` square board, board POP avoidance coincides with ordinary POP avoidance. -/
theorem avoidsBoardPOP_top_iff {n m : ℕ} (ω : _root_.Equiv.Perm (Fin n))
    (p : PartiallyOrderedPattern m) :
    AvoidsBoardPOP (fun _ _ ↦ True) ω p ↔ AvoidsPOP ω p := by
  rw [avoidsBoardPOP_iff, avoidsPOP_iff, containsBoardPOP_top_iff]

/-- On the full `n × n` square board, board POP-set avoidance coincides with ordinary POP-set
avoidance. -/
theorem avoidsBoardPOPSet_top_iff {n m : ℕ} (ω : _root_.Equiv.Perm (Fin n))
    (P : Finset (PartiallyOrderedPattern m)) :
    AvoidsBoardPOPSet (fun _ _ ↦ True) ω P ↔ AvoidsPOPSet ω P := by
  simp only [avoidsBoardPOPSet_iff, avoidsBoardPOP_top_iff, avoidsPOPSet_iff]

/-- Subset-enumeration characterization of `Equiv.Perm.ContainsBoardPOP`. -/
theorem containsBoardPOP_iff_exists_attach {n m : ℕ} (F : Fin n → Fin n → Prop)
    (ω : _root_.Equiv.Perm (Fin n)) (p : PartiallyOrderedPattern m) :
    ContainsBoardPOP F ω p ↔
      ∃ S ∈ ((Finset.univ : Finset (Fin n)).powersetCard m).attach,
        (∀ i j : Fin m,
          F (PatternPerm.enumFinset S.1 (i.cast (Finset.mem_powersetCard.mp S.2).2.symm))
            (ω (PatternPerm.enumFinset S.1 (j.cast (Finset.mem_powersetCard.mp S.2).2.symm)))) ∧
          ∀ i j : Fin m, p.lt i j →
            ω (PatternPerm.enumFinset S.1 (i.cast (Finset.mem_powersetCard.mp S.2).2.symm)) <
              ω (PatternPerm.enumFinset S.1 (j.cast (Finset.mem_powersetCard.mp S.2).2.symm)) := by
  constructor
  · rintro ⟨e, hF, he⟩
    obtain ⟨S, hS, hS_mem, hcast⟩ := orderEmb_eq_cast_enumFinset e
    refine ⟨⟨S, hS_mem⟩, Finset.mem_attach _ _, fun i j ↦ ?_, fun i j hij ↦ ?_⟩
    · simpa only [← hcast i, ← hcast j] using hF i j
    · simpa only [← hcast i, ← hcast j] using he i j hij
  · rintro ⟨⟨S, hS_mem⟩, _, hF, hlt⟩
    have hS : S.card = m := (Finset.mem_powersetCard.mp hS_mem).2
    refine ⟨(Fin.castOrderIso hS.symm).toOrderEmbedding.trans (PatternPerm.enumFinset S),
      fun i j ↦ hF i j, fun i j hij ↦ hlt i j hij⟩

/-- Computable decidability of `Equiv.Perm.ContainsBoardPOP`. -/
instance instDecidableContainsBoardPOP {n m : ℕ} (F : Fin n → Fin n → Prop) [DecidableRel F]
    (ω : _root_.Equiv.Perm (Fin n)) (p : PartiallyOrderedPattern m) [DecidableRel p.le] :
    Decidable (ContainsBoardPOP F ω p) :=
  decidable_of_iff _ (containsBoardPOP_iff_exists_attach F ω p).symm

/-- Computable decidability of `Equiv.Perm.AvoidsBoardPOP`. -/
instance instDecidableAvoidsBoardPOP {n m : ℕ} (F : Fin n → Fin n → Prop) [DecidableRel F]
    (ω : _root_.Equiv.Perm (Fin n)) (p : PartiallyOrderedPattern m) [DecidableRel p.le] :
    Decidable (AvoidsBoardPOP F ω p) :=
  inferInstanceAs (Decidable (¬ ContainsBoardPOP F ω p))

end BoardPOPContainment

end Equiv.Perm

section GeneralBoardTransport

/-- General board-transversal avoidance of a POP set `P` for any finite transversal `f : s ≃ t`
between linearly ordered types `α` and `β`. -/
def IsBoardTransversalAvoidingPOPSet {α β : Type*} [LinearOrder α] [LinearOrder β]
    (F : α → β → Prop) {s : Finset α} {t : Finset β} (f : s ≃ t) {m : ℕ}
    (P : Finset (PartiallyOrderedPattern m)) : Prop :=
  IsBoardTransversal F f ∧
    ∀ p ∈ P, ¬ ∃ e : Fin m ↪o s,
      (∀ i j : Fin m, F (e i).1 (f (e j)).1) ∧
        (∀ i j : Fin m, p.lt i j → (f (e i)).1 < (f (e j)).1)

/-- Transport a board `F : α → β → Prop` along canonical order embeddings of equal-sized finite
subsets `s` and `t` to `Fin n → Fin n → Prop`. -/
def restrictFerrersBoard {n : ℕ} {α β : Type*} [LinearOrder α] [LinearOrder β]
    {s : Finset α} {t : Finset β} (hs : s.card = n) (ht : t.card = n)
    (F : α → β → Prop) : Fin n → Fin n → Prop :=
  fun c r ↦ F (s.orderEmbOfFin hs c) (t.orderEmbOfFin ht r)

/-- Restricting a Ferrers board `F` to finite subsets `s` and `t` produces a Ferrers board on
`Fin n`. -/
theorem isFerrersBoard_restrictFerrersBoard {n : ℕ} {α β : Type*} [LinearOrder α] [LinearOrder β]
    {s : Finset α} {t : Finset β} (hs : s.card = n) (ht : t.card = n)
    {F : α → β → Prop} (hF : IsFerrersBoard F) :
    IsFerrersBoard (restrictFerrersBoard hs ht F) := fun _ _ _ _ hc hr h ↦
  hF ((s.orderEmbOfFin hs).monotone hc) ((t.orderEmbOfFin ht).monotone hr) h

/-- Canonical bijection transporting general Ferrers-board transversals avoiding `P` to
`Fin n`-board transversals avoiding `P`. -/
def boardTransversalAvoidingEquiv {n m : ℕ} {α β : Type*} [LinearOrder α] [LinearOrder β]
    {s : Finset α} {t : Finset β} (hs : s.card = n) (ht : t.card = n)
    (F : α → β → Prop) (P : Finset (PartiallyOrderedPattern m)) :
    {f : s ≃ t // IsBoardTransversalAvoidingPOPSet F f P} ≃
      {ω : Equiv.Perm (Fin n) //
        (∀ c : Fin n, restrictFerrersBoard hs ht F c (ω c)) ∧
          Equiv.Perm.AvoidsBoardPOPSet (restrictFerrersBoard hs ht F) ω P} where
  toFun f :=
    let eS := s.orderIsoOfFin hs
    let eT := t.orderIsoOfFin ht
    let ω : Equiv.Perm (Fin n) := (eS.toEquiv.trans f.1).trans eT.symm.toEquiv
    have hval : ∀ c : Fin n, t.orderEmbOfFin ht (ω c) = (f.1 (eS c)).1 := fun c ↦ by
      rw [← Finset.coe_orderIsoOfFin_apply]
      change (eT (eT.symm (f.1 (eS c)))).1 = (f.1 (eS c)).1
      rw [eT.apply_symm_apply]
    have hxS : ∀ i : Fin n, (eS i).1 = s.orderEmbOfFin hs i := fun i ↦
      Finset.coe_orderIsoOfFin_apply s hs i
    ⟨ω, by
      refine ⟨fun c ↦ ?_, fun p hp ⟨e, hFe, hpe⟩ ↦ f.2.2 p hp ?_⟩
      · dsimp only [restrictFerrersBoard]
        rw [← hxS c, hval c]
        exact f.2.1 (eS c)
      · refine ⟨e.trans eS.toOrderEmbedding, fun i j ↦ ?_, fun i j hij ↦ ?_⟩
        · have hFij := hFe i j
          dsimp only [restrictFerrersBoard] at hFij
          change F (eS (e i)).1 (f.1 (eS (e j))).1
          rw [hxS (e i), ← hval (e j)]
          exact hFij
        · change (f.1 (eS (e i))).1 < (f.1 (eS (e j))).1
          rw [← hval (e i), ← hval (e j)]
          exact (t.orderEmbOfFin ht).lt_iff_lt.mpr (hpe i j hij)⟩
  invFun ω :=
    let eS := s.orderIsoOfFin hs
    let eT := t.orderIsoOfFin ht
    let f : s ≃ t := (eS.symm.toEquiv.trans ω.1).trans eT.toEquiv
    have hx : ∀ x : s, s.orderEmbOfFin hs (eS.symm x) = x.1 := fun x ↦ by
      rw [← Finset.coe_orderIsoOfFin_apply]
      exact congrArg Subtype.val (eS.apply_symm_apply x)
    have hy : ∀ x : s, t.orderEmbOfFin ht (ω.1 (eS.symm x)) = (f x).1 := fun x ↦ by
      rw [← Finset.coe_orderIsoOfFin_apply]
      rfl
    ⟨f, by
      refine ⟨fun x ↦ ?_, fun p hp ⟨e, hFe, hpe⟩ ↦ ω.2.2 p hp ?_⟩
      · have h1 := ω.2.1 (eS.symm x)
        dsimp only [restrictFerrersBoard] at h1
        rwa [hx x, hy x] at h1
      · refine ⟨e.trans eS.symm.toOrderEmbedding, fun i j ↦ ?_, fun i j hij ↦ ?_⟩
        · dsimp only [restrictFerrersBoard]
          change F (s.orderEmbOfFin hs (eS.symm (e i)))
            (t.orderEmbOfFin ht (ω.1 (eS.symm (e j))))
          rw [hx (e i), hy (e j)]
          exact hFe i j
        · refine (t.orderEmbOfFin ht).lt_iff_lt.mp ?_
          change (t.orderEmbOfFin ht) (ω.1 (eS.symm (e i))) <
            (t.orderEmbOfFin ht) (ω.1 (eS.symm (e j)))
          rw [hy (e i), hy (e j)]
          exact hpe i j hij⟩
  left_inv f := Subtype.ext <| Equiv.ext fun x ↦ by
    simp only [Equiv.trans_apply, OrderIso.toEquiv_symm, RelIso.coe_fn_toEquiv]
    change (t.orderIsoOfFin ht ((t.orderIsoOfFin ht).symm
      (f.1 (s.orderIsoOfFin hs ((s.orderIsoOfFin hs).symm x))))) = f.1 x
    rw [(s.orderIsoOfFin hs).apply_symm_apply, (t.orderIsoOfFin ht).apply_symm_apply]
  right_inv ω := Subtype.ext <| Equiv.ext fun c ↦ by
    simp only [Equiv.trans_apply, OrderIso.toEquiv_symm, RelIso.coe_fn_toEquiv]
    change (t.orderIsoOfFin ht).symm (t.orderIsoOfFin ht
      (ω.1 ((s.orderIsoOfFin hs).symm (s.orderIsoOfFin hs c)))) = ω.1 c
    rw [(s.orderIsoOfFin hs).symm_apply_apply, (t.orderIsoOfFin ht).symm_apply_apply]

end GeneralBoardTransport

section ShapeWilf

/-- Two sets of POPs `P₁` and `P₂` are Wilf-equivalent if for every `n : ℕ`, the number of
length-`n` permutations avoiding `P₁` equals the number avoiding `P₂`. -/
def IsPOPWilfEquivalent {m₁ m₂ : ℕ} (P₁ : Finset (PartiallyOrderedPattern m₁))
    (P₂ : Finset (PartiallyOrderedPattern m₂)) : Prop :=
  ∀ n : ℕ,
    Nat.card {ω : Equiv.Perm (Fin n) // Equiv.Perm.AvoidsPOPSet ω P₁} =
      Nat.card {ω : Equiv.Perm (Fin n) // Equiv.Perm.AvoidsPOPSet ω P₂}

/-- Two sets of POPs `P₁` and `P₂` are shape-Wilf-equivalent (`P₁ ~_s P₂`) if for every `n : ℕ`
and every Ferrers board `F : Fin n → Fin n → Prop`, `S_F(P₁)` and `S_F(P₂)` have equal
cardinality. -/
def IsShapeWilfEquivalent {m₁ m₂ : ℕ} (P₁ : Finset (PartiallyOrderedPattern m₁))
    (P₂ : Finset (PartiallyOrderedPattern m₂)) : Prop :=
  ∀ (n : ℕ) (F : Fin n → Fin n → Prop), IsFerrersBoard F →
    Nat.card {ω : Equiv.Perm (Fin n) //
      (∀ c : Fin n, F c (ω c)) ∧ Equiv.Perm.AvoidsBoardPOPSet F ω P₁} =
      Nat.card {ω : Equiv.Perm (Fin n) //
        (∀ c : Fin n, F c (ω c)) ∧ Equiv.Perm.AvoidsBoardPOPSet F ω P₂}

theorem isPOPWilfEquivalent_def {m₁ m₂ : ℕ} (P₁ : Finset (PartiallyOrderedPattern m₁))
    (P₂ : Finset (PartiallyOrderedPattern m₂)) :
    IsPOPWilfEquivalent P₁ P₂ ↔
      ∀ n : ℕ,
        Nat.card {ω : Equiv.Perm (Fin n) // Equiv.Perm.AvoidsPOPSet ω P₁} =
          Nat.card {ω : Equiv.Perm (Fin n) // Equiv.Perm.AvoidsPOPSet ω P₂} :=
  Iff.rfl

theorem isShapeWilfEquivalent_def {m₁ m₂ : ℕ} (P₁ : Finset (PartiallyOrderedPattern m₁))
    (P₂ : Finset (PartiallyOrderedPattern m₂)) :
    IsShapeWilfEquivalent P₁ P₂ ↔
      ∀ (n : ℕ) (F : Fin n → Fin n → Prop), IsFerrersBoard F →
        Nat.card {ω : Equiv.Perm (Fin n) //
          (∀ c : Fin n, F c (ω c)) ∧ Equiv.Perm.AvoidsBoardPOPSet F ω P₁} =
        Nat.card {ω : Equiv.Perm (Fin n) //
          (∀ c : Fin n, F c (ω c)) ∧ Equiv.Perm.AvoidsBoardPOPSet F ω P₂} :=
  Iff.rfl

/-- Characterization of `IsPOPWilfEquivalent` using `Fintype.card` when decidable. -/
theorem isPOPWilfEquivalent_iff_card {m₁ m₂ : ℕ}
    (P₁ : Finset (PartiallyOrderedPattern m₁)) (P₂ : Finset (PartiallyOrderedPattern m₂))
    [∀ n, Fintype {ω : Equiv.Perm (Fin n) // Equiv.Perm.AvoidsPOPSet ω P₁}]
    [∀ n, Fintype {ω : Equiv.Perm (Fin n) // Equiv.Perm.AvoidsPOPSet ω P₂}] :
    IsPOPWilfEquivalent P₁ P₂ ↔
      ∀ n : ℕ,
        Fintype.card {ω : Equiv.Perm (Fin n) // Equiv.Perm.AvoidsPOPSet ω P₁} =
          Fintype.card {ω : Equiv.Perm (Fin n) // Equiv.Perm.AvoidsPOPSet ω P₂} := by
  simp only [isPOPWilfEquivalent_def, Nat.card_eq_fintype_card]

@[refl]
theorem IsShapeWilfEquivalent.refl {m : ℕ} (P : Finset (PartiallyOrderedPattern m)) :
    IsShapeWilfEquivalent P P := fun _ _ _ ↦ rfl

@[symm]
theorem IsShapeWilfEquivalent.symm {m₁ m₂ : ℕ}
    {P₁ : Finset (PartiallyOrderedPattern m₁)} {P₂ : Finset (PartiallyOrderedPattern m₂)}
    (h : IsShapeWilfEquivalent P₁ P₂) : IsShapeWilfEquivalent P₂ P₁ :=
  fun n F hF ↦ (h n F hF).symm

@[trans]
theorem IsShapeWilfEquivalent.trans {m₁ m₂ m₃ : ℕ}
    {P₁ : Finset (PartiallyOrderedPattern m₁)} {P₂ : Finset (PartiallyOrderedPattern m₂)}
    {P₃ : Finset (PartiallyOrderedPattern m₃)}
    (h₁₂ : IsShapeWilfEquivalent P₁ P₂) (h₂₃ : IsShapeWilfEquivalent P₂ P₃) :
    IsShapeWilfEquivalent P₁ P₃ :=
  fun n F hF ↦ (h₁₂ n F hF).trans (h₂₃ n F hF)

/-- Constructing shape-Wilf-equivalence from explicit Ferrers-board bijections. -/
theorem isShapeWilfEquivalent_of_equiv {m₁ m₂ : ℕ}
    {P₁ : Finset (PartiallyOrderedPattern m₁)} {P₂ : Finset (PartiallyOrderedPattern m₂)}
    (e : ∀ (n : ℕ) (F : Fin n → Fin n → Prop), IsFerrersBoard F →
      {ω : Equiv.Perm (Fin n) //
        (∀ c : Fin n, F c (ω c)) ∧ Equiv.Perm.AvoidsBoardPOPSet F ω P₁} ≃
        {ω : Equiv.Perm (Fin n) //
          (∀ c : Fin n, F c (ω c)) ∧ Equiv.Perm.AvoidsBoardPOPSet F ω P₂}) :
    IsShapeWilfEquivalent P₁ P₂ :=
  fun n F hF ↦ Nat.card_congr (e n F hF)

/-- Shape-Wilf-equivalence implies standard Wilf-equivalence for POPs (by taking the full square
Ferrers board). -/
theorem IsShapeWilfEquivalent.isPOPWilfEquivalent {m₁ m₂ : ℕ}
    {P₁ : Finset (PartiallyOrderedPattern m₁)} {P₂ : Finset (PartiallyOrderedPattern m₂)}
    (h : IsShapeWilfEquivalent P₁ P₂) : IsPOPWilfEquivalent P₁ P₂ := fun n ↦ by
  have hsq : IsFerrersBoard (fun _ _ : Fin n ↦ True) := fun _ _ _ _ _ _ _ ↦ trivial
  have hcard := h n (fun _ _ : Fin n ↦ True) hsq
  have e₁ :
      {ω : Equiv.Perm (Fin n) //
        (∀ _ : Fin n, True) ∧ Equiv.Perm.AvoidsBoardPOPSet (fun _ _ ↦ True) ω P₁} ≃
        {ω : Equiv.Perm (Fin n) // Equiv.Perm.AvoidsPOPSet ω P₁} :=
    { toFun := fun ⟨ω, _, hω⟩ ↦ ⟨ω, (Equiv.Perm.avoidsBoardPOPSet_top_iff ω P₁).mp hω⟩
      invFun := fun ⟨ω, hω⟩ ↦
        ⟨ω, fun _ ↦ trivial, (Equiv.Perm.avoidsBoardPOPSet_top_iff ω P₁).mpr hω⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  have e₂ :
      {ω : Equiv.Perm (Fin n) //
        (∀ _ : Fin n, True) ∧ Equiv.Perm.AvoidsBoardPOPSet (fun _ _ ↦ True) ω P₂} ≃
        {ω : Equiv.Perm (Fin n) // Equiv.Perm.AvoidsPOPSet ω P₂} :=
    { toFun := fun ⟨ω, _, hω⟩ ↦ ⟨ω, (Equiv.Perm.avoidsBoardPOPSet_top_iff ω P₂).mp hω⟩
      invFun := fun ⟨ω, hω⟩ ↦
        ⟨ω, fun _ ↦ trivial, (Equiv.Perm.avoidsBoardPOPSet_top_iff ω P₂).mpr hω⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  rw [← Nat.card_congr e₁, ← Nat.card_congr e₂]
  exact hcard

/-- Shape-Wilf-equivalence for singleton chain POPs implies `PatternPerm.IsWilfEquivalent`. -/
theorem isShapeWilfEquivalent_implies_isWilfEquivalent {σ τ : PatternPerm}
    (h : IsShapeWilfEquivalent ({PartiallyOrderedPattern.chain σ})
      ({PartiallyOrderedPattern.chain τ})) :
    PatternPerm.IsWilfEquivalent σ τ := fun n ↦ by
  have hw := h.isPOPWilfEquivalent n
  have e₁ :
      {ω : Equiv.Perm (Fin n) // Equiv.Perm.AvoidsPOPSet ω {PartiallyOrderedPattern.chain σ}} ≃
      {ω : Equiv.Perm (Fin n) // ω.AvoidsPattern σ} :=
    { toFun := fun ⟨ω, hω⟩ ↦
        ⟨ω, (Equiv.Perm.avoidsPOP_chain_iff ω σ).mp (hω _ (Finset.mem_singleton_self _))⟩
      invFun := fun ⟨ω, hω⟩ ↦
        ⟨ω, fun p hp ↦ (Finset.mem_singleton.mp hp) ▸ (Equiv.Perm.avoidsPOP_chain_iff ω σ).mpr hω⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  have e₂ :
      {ω : Equiv.Perm (Fin n) // Equiv.Perm.AvoidsPOPSet ω {PartiallyOrderedPattern.chain τ}} ≃
      {ω : Equiv.Perm (Fin n) // ω.AvoidsPattern τ} :=
    { toFun := fun ⟨ω, hω⟩ ↦
        ⟨ω, (Equiv.Perm.avoidsPOP_chain_iff ω τ).mp (hω _ (Finset.mem_singleton_self _))⟩
      invFun := fun ⟨ω, hω⟩ ↦
        ⟨ω, fun p hp ↦ (Finset.mem_singleton.mp hp) ▸ (Equiv.Perm.avoidsPOP_chain_iff ω τ).mpr hω⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  rw [← Fintype.card_subtype, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
    ← Nat.card_eq_fintype_card, ← Nat.card_congr e₁, ← Nat.card_congr e₂]
  exact hw

/-- Shape-Wilf-equivalence implies equality of avoiding transversal counts on any Ferrers board
`F : α → β → Prop` between finite subsets `s : Finset α` and `t : Finset β`. -/
theorem IsShapeWilfEquivalent.card_boardTransversal_eq {m₁ m₂ : ℕ}
    {P₁ : Finset (PartiallyOrderedPattern m₁)} {P₂ : Finset (PartiallyOrderedPattern m₂)}
    (h : IsShapeWilfEquivalent P₁ P₂) {α β : Type*} [LinearOrder α] [LinearOrder β]
    {F : α → β → Prop} (hF : IsFerrersBoard F) (s : Finset α) (t : Finset β) :
    Nat.card {f : s ≃ t // IsBoardTransversalAvoidingPOPSet F f P₁} =
      Nat.card {f : s ≃ t // IsBoardTransversalAvoidingPOPSet F f P₂} := by
  by_cases hcard : s.card = t.card
  · have e₁ := boardTransversalAvoidingEquiv rfl hcard.symm F P₁
    have e₂ := boardTransversalAvoidingEquiv rfl hcard.symm F P₂
    rw [Nat.card_congr e₁, Nat.card_congr e₂]
    exact h s.card (restrictFerrersBoard rfl hcard.symm F)
      (isFerrersBoard_restrictFerrersBoard rfl hcard.symm hF)
  · have hemp₁ : IsEmpty {f : s ≃ t // IsBoardTransversalAvoidingPOPSet F f P₁} :=
      ⟨fun ⟨f, _⟩ ↦ hcard (by simpa only [Fintype.card_coe] using Fintype.card_congr f)⟩
    have hemp₂ : IsEmpty {f : s ≃ t // IsBoardTransversalAvoidingPOPSet F f P₂} :=
      ⟨fun ⟨f, _⟩ ↦ hcard (by simpa only [Fintype.card_coe] using Fintype.card_congr f)⟩
    simp only [Nat.card_of_isEmpty]

end ShapeWilf

section RowLengths

/-- The finset of columns belonging to row `r` (indexed bottom-to-top) of a board `F`. -/
def rowCols {n : ℕ} (F : Fin n → Fin n → Prop) [DecidableRel F] (r : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun c ↦ F c r

/-- The number of cells in row `r` of a board `F`. -/
def rowLength {n : ℕ} (F : Fin n → Fin n → Prop) [DecidableRel F] (r : Fin n) : ℕ :=
  (rowCols F r).card

theorem rowCols_def {n : ℕ} (F : Fin n → Fin n → Prop) [DecidableRel F] (r : Fin n) :
    rowCols F r = Finset.univ.filter fun c ↦ F c r := rfl

theorem rowLength_def {n : ℕ} (F : Fin n → Fin n → Prop) [DecidableRel F] (r : Fin n) :
    rowLength F r = (rowCols F r).card := rfl

@[simp, grind =]
theorem mem_rowCols_iff {n : ℕ} (F : Fin n → Fin n → Prop) [DecidableRel F] (r c : Fin n) :
    c ∈ rowCols F r ↔ F c r := by
  simp [rowCols_def]

/-- In a Ferrers board `F`, row `r` consists precisely of the initial segment of columns
`c.val < rowLength F r`. -/
theorem mem_rowCols_iff_lt_rowLength {n : ℕ} {F : Fin n → Fin n → Prop} [DecidableRel F]
    (hF : IsFerrersBoard F) (r c : Fin n) :
    F c r ↔ c.val < rowLength F r := by
  have hsub : ∀ x : Fin n, F x r →
      Finset.filter (fun y : Fin n ↦ y ≤ x) Finset.univ ⊆ rowCols F r :=
    fun x hx y hy ↦ (mem_rowCols_iff F r y).mpr (hF (Finset.mem_filter.mp hy).2 le_rfl hx)
  have hcard_le : ∀ x : Fin n, F x r → x.val + 1 ≤ rowLength F r := fun x hx ↦ by
    have hle := Finset.card_le_card (hsub x hx)
    have himg : (Finset.filter (fun y : Fin n ↦ y ≤ x) Finset.univ).image Fin.val =
        Finset.range (x.val + 1) := by
      ext k
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range, Fin.le_def]
      exact ⟨fun ⟨y, hy, hyk⟩ ↦ hyk ▸ Nat.lt_succ_of_le hy,
        fun hk ↦ ⟨⟨k, Nat.lt_of_lt_of_le hk x.isLt⟩, Nat.le_of_lt_succ hk, rfl⟩⟩
    have hfilt : (Finset.filter (fun y : Fin n ↦ y ≤ x) Finset.univ).card = x.val + 1 := by
      rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]
    exact hfilt ▸ hle
  constructor
  · intro h
    exact Nat.lt_of_succ_le (hcard_le c h)
  · intro hlt
    by_contra hnot
    have hsub' : rowCols F r ⊆ Finset.filter (fun y : Fin n ↦ y.val < c.val) Finset.univ := by
      intro y hy
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra hge
      rw [not_lt] at hge
      exact hnot (hF (Fin.le_def.mpr hge) le_rfl ((mem_rowCols_iff F r y).mp hy))
    have hle := Finset.card_le_card hsub'
    have himg : (Finset.filter (fun y : Fin n ↦ y.val < c.val) Finset.univ).image Fin.val =
        Finset.range c.val := by
      ext k
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
      exact ⟨fun ⟨y, hy, hyk⟩ ↦ hyk ▸ hy,
        fun hk ↦ ⟨⟨k, Nat.lt_trans hk c.isLt⟩, hk, rfl⟩⟩
    have hfilt : (Finset.filter (fun y : Fin n ↦ y.val < c.val) Finset.univ).card = c.val := by
      rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]
    rw [rowLength_def] at hlt
    omega

/-- In a Ferrers board `F`, bottom-to-top row lengths are antitone (row lengths increase from top
to bottom). -/
theorem antitone_rowLength {n : ℕ} {F : Fin n → Fin n → Prop} [DecidableRel F]
    (hF : IsFerrersBoard F) : Antitone (rowLength F) := by
  intro r₁ r₂ hr
  exact Finset.card_le_card fun c hc ↦
    (mem_rowCols_iff F r₁ c).mpr (hF le_rfl hr ((mem_rowCols_iff F r₂ c).mp hc))

/-- French Ferrers board determined by bottom-to-top row lengths `lam : Fin n → ℕ`. -/
def boardOfRowLengths {n : ℕ} (lam : Fin n → ℕ) : Fin n → Fin n → Prop :=
  fun c r ↦ c.val < lam r

theorem boardOfRowLengths_def {n : ℕ} (lam : Fin n → ℕ) (c r : Fin n) :
    boardOfRowLengths lam c r ↔ c.val < lam r := Iff.rfl

@[simp, grind =]
theorem boardOfRowLengths_iff {n : ℕ} (lam : Fin n → ℕ) (c r : Fin n) :
    boardOfRowLengths lam c r ↔ c.val < lam r := Iff.rfl

/-- Computable decidability of `boardOfRowLengths`. -/
instance instDecidableRelBoardOfRowLengths {n : ℕ} (lam : Fin n → ℕ) :
    DecidableRel (boardOfRowLengths lam) :=
  fun c r ↦ inferInstanceAs (Decidable (c.val < lam r))

/-- An antitone row-length sequence defines a Ferrers board under `boardOfRowLengths`. -/
theorem isFerrersBoard_boardOfRowLengths {n : ℕ} {lam : Fin n → ℕ} (hlam : Antitone lam) :
    IsFerrersBoard (boardOfRowLengths lam) := fun _ _ _ _ hc hr h ↦
  Nat.lt_of_le_of_lt hc (Nat.lt_of_lt_of_le h (hlam hr))

/-- The row lengths of `boardOfRowLengths lam` recover `lam` when `∀ r, lam r ≤ n`. -/
theorem rowLength_boardOfRowLengths {n : ℕ} {lam : Fin n → ℕ} (hle : ∀ r, lam r ≤ n)
    (r : Fin n) :
    rowLength (boardOfRowLengths lam) r = lam r := by
  rw [rowLength_def, rowCols_def]
  have himg : (Finset.univ.filter fun c : Fin n ↦ boardOfRowLengths lam c r).image Fin.val =
      Finset.range (lam r) := by
    ext k
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      boardOfRowLengths_iff, Finset.mem_range]
    exact ⟨fun ⟨c, hc, hck⟩ ↦ hck ▸ hc,
      fun hk ↦ ⟨⟨k, Nat.lt_of_lt_of_le hk (hle r)⟩, hk, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]

end RowLengths

/-! ### 5. Claw-shaped POPs and families $P^a_{(m,k,d)}$ -/

section ClawFamilies

/-- The claw-shaped POP on `Fin m` with unique maximal root `r` and all other elements incomparable
below `r`. -/
def clawPOP (m : ℕ) (r : Fin m) : PartiallyOrderedPattern m where
  le i j := i = j ∨ j = r
  le_refl _ := Or.inl rfl
  le_trans x y z hxy hyz := by
    rcases hxy with rfl | rfl
    · exact hyz
    · rcases hyz with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inr rfl
  le_antisymm x y hxy hyx := by
    rcases hxy with rfl | rfl
    · rfl
    · rcases hyx with rfl | rfl <;> rfl

@[simp, grind =]
theorem clawPOP_le_iff (m : ℕ) (r i j : Fin m) :
    (clawPOP m r).le i j ↔ i = j ∨ j = r := Iff.rfl

@[simp, grind =]
theorem clawPOP_lt_iff (m : ℕ) (r i j : Fin m) :
    (clawPOP m r).lt i j ↔ i ≠ r ∧ j = r := by
  rw [PartiallyOrderedPattern.lt_iff, clawPOP_le_iff]
  constructor
  · rintro ⟨rfl | rfl, hne⟩
    · exact absurd rfl hne
    · exact ⟨hne, rfl⟩
  · rintro ⟨hne, rfl⟩
    exact ⟨Or.inr rfl, hne⟩

/-- Computable decidability of `(clawPOP m r).le`. -/
instance instDecidableRelClawPOPLe (m : ℕ) (r : Fin m) : DecidableRel (clawPOP m r).le :=
  fun i j ↦ inferInstanceAs (Decidable (i = j ∨ j = r))

/-- Distinct roots define distinct claw POPs. -/
theorem clawPOP_injective (m : ℕ) : Function.Injective (clawPOP m) := by
  intro r₁ r₂ h
  by_cases hm : m ≤ 1
  · have h1 : r₁.val < m := r₁.isLt
    have h2 : r₂.val < m := r₂.isLt
    exact Fin.ext (by omega)
  · have hlt : ∃ i : Fin m, i ≠ r₁ := by
      have hm1 : 1 < m := Nat.lt_of_not_ge hm
      by_cases hr : r₁.val = 0
      · exact ⟨⟨1, hm1⟩, fun heq ↦ by
          have hval : (1 : ℕ) = r₁.val := congrArg Fin.val heq
          omega⟩
      · exact ⟨⟨0, Nat.zero_lt_of_lt hm1⟩, fun heq ↦ hr (congrArg Fin.val heq).symm⟩
    rcases hlt with ⟨i, hi⟩
    have h1 : (clawPOP m r₁).lt i r₁ := (clawPOP_lt_iff m r₁ i r₁).mpr ⟨hi, rfl⟩
    have h2 : (clawPOP m r₂).lt i r₁ := h ▸ h1
    exact ((clawPOP_lt_iff m r₂ i r₁).mp h2).2

/-- Claw POP labeled by a permutation `x : Equiv.Perm (Fin m)` (`0 < m`), where `x 0` is the root
and `x i` (`i ≠ 0`) are the incomparable leaves. -/
def permClawPOP {m : ℕ} (hm : 0 < m) (x : Equiv.Perm (Fin m)) : PartiallyOrderedPattern m where
  le u v := u = v ∨ ∃ i : Fin m, i ≠ ⟨0, hm⟩ ∧ u = x i ∧ v = x ⟨0, hm⟩
  le_refl _ := Or.inl rfl
  le_trans a b c hab hbc := by
    rcases hab with rfl | ⟨i, hi, rfl, rfl⟩
    · exact hbc
    · rcases hbc with rfl | ⟨j, hj, hxj, rfl⟩
      · exact Or.inr ⟨i, hi, rfl, rfl⟩
      · exact absurd (x.injective hxj).symm hj
  le_antisymm a b hab hba := by
    rcases hab with rfl | ⟨i, hi, rfl, rfl⟩
    · rfl
    · rcases hba with heq | ⟨j, hj, hx0, _⟩
      · exact heq.symm
      · exact absurd (x.injective hx0) hj.symm

/-- `permClawPOP hm x` coincides with `clawPOP m (x ⟨0, hm⟩)`. -/
theorem permClawPOP_eq_clawPOP {m : ℕ} (hm : 0 < m) (x : Equiv.Perm (Fin m)) :
    permClawPOP hm x = clawPOP m (x ⟨0, hm⟩) := by
  ext u v
  change (u = v ∨ ∃ i : Fin m, i ≠ ⟨0, hm⟩ ∧ u = x i ∧ v = x ⟨0, hm⟩) ↔ u = v ∨ v = x ⟨0, hm⟩
  constructor
  · rintro (rfl | ⟨_, _, rfl, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · by_cases hu : u = x ⟨0, hm⟩
      · exact Or.inl hu
      · refine Or.inr ⟨x.symm u, fun h ↦ hu ?_, (x.apply_symm_apply u).symm, rfl⟩
        rw [← x.apply_symm_apply u, h]

/-- Containment of `clawPOP m r` in a board transversal `ω` on `F`. -/
theorem Equiv.Perm.containsBoardPOP_clawPOP_iff {n m : ℕ} (F : Fin n → Fin n → Prop)
    (ω : Equiv.Perm (Fin n)) (r : Fin m) :
    Equiv.Perm.ContainsBoardPOP F ω (clawPOP m r) ↔
      ∃ e : Fin m ↪o Fin n, (∀ i j : Fin m, F (e i) (ω (e j))) ∧
        ∀ i : Fin m, i ≠ r → ω (e i) < ω (e r) := by
  rw [Equiv.Perm.containsBoardPOP_def]
  refine exists_congr fun e ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h i hi
    exact h i r ((clawPOP_lt_iff m r i r).mpr ⟨hi, rfl⟩)
  · intro h i j hij
    rcases (clawPOP_lt_iff m r i j).mp hij with ⟨hi, rfl⟩
    exact h i hi

/-- The parametric family of claw-shaped POPs
$P^a_{(m,k,d)} = \{\mathrm{claw}(m, a + j d) : 0 \le j \le k\}$ (converted from 1-indexed
`a ∈ {1, ..., m}` to 0-indexed `Fin m` via `a - 1 + j * d`). -/
noncomputable def clawFamily (a m k d : ℕ) (ha : 1 ≤ a) (hkd : a + k * d ≤ m) :
    Finset (PartiallyOrderedPattern m) := by
  classical
  exact (Finset.univ : Finset (Fin (k + 1))).image fun j ↦
    clawPOP m ⟨a - 1 + j.val * d, by
      have hj : j.val ≤ k := Nat.lt_succ_iff.mp j.isLt
      have hmul : j.val * d ≤ k * d := Nat.mul_le_mul_right d hj
      omega⟩

theorem clawFamily_def (a m k d : ℕ) (ha : 1 ≤ a) (hkd : a + k * d ≤ m) :
    clawFamily a m k d ha hkd = by
      classical
      exact (Finset.univ : Finset (Fin (k + 1))).image fun j ↦
        clawPOP m ⟨a - 1 + j.val * d, by
          have hj : j.val ≤ k := Nat.lt_succ_iff.mp j.isLt
          have hmul : j.val * d ≤ k * d := Nat.mul_le_mul_right d hj
          omega⟩ := rfl

@[simp, grind =]
theorem mem_clawFamily_iff (a m k d : ℕ) (ha : 1 ≤ a) (hkd : a + k * d ≤ m)
    {p : PartiallyOrderedPattern m} :
    p ∈ clawFamily a m k d ha hkd ↔
      ∃ j : Fin (k + 1), ∃ hlt : a - 1 + j.val * d < m,
        p = clawPOP m ⟨a - 1 + j.val * d, hlt⟩ := by
  classical
  rw [clawFamily_def]
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨j, _, rfl⟩
  · rintro ⟨j, hlt, rfl⟩
    exact ⟨j, rfl⟩

/-- Avoidance of `clawFamily a m k d ha hkd` on a board `F` expressed as a computable finite
conjunction over `j : Fin (k + 1)`. -/
theorem Equiv.Perm.avoidsBoardPOPSet_clawFamily_iff {n a m k d : ℕ}
    (ha : 1 ≤ a) (hkd : a + k * d ≤ m) (F : Fin n → Fin n → Prop) (ω : Equiv.Perm (Fin n)) :
    Equiv.Perm.AvoidsBoardPOPSet F ω (clawFamily a m k d ha hkd) ↔
      ∀ j : Fin (k + 1), ∀ hlt : a - 1 + j.val * d < m,
        Equiv.Perm.AvoidsBoardPOP F ω (clawPOP m ⟨a - 1 + j.val * d, hlt⟩) := by
  simp only [Equiv.Perm.avoidsBoardPOPSet_iff, mem_clawFamily_iff]
  exact ⟨fun h j hlt ↦ h _ ⟨j, hlt, rfl⟩, fun h _ ⟨j, hlt, hp⟩ ↦ hp ▸ h j hlt⟩

/-- When `k = 0`, `clawFamily a m 0 d ha hkd` is the singleton claw POP with root `a - 1`. -/
@[simp, grind =]
theorem clawFamily_zero_eq (a m d : ℕ) (ha : 1 ≤ a) (hkd : a + 0 * d ≤ m) :
    clawFamily a m 0 d ha hkd =
      {clawPOP m ⟨a - 1, by rw [Nat.zero_mul, Nat.add_zero] at hkd; omega⟩} := by
  ext p
  simp only [mem_clawFamily_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨j, _, rfl⟩
    have hj : j = 0 := Fin.ext (Fin.val_eq_zero j)
    subst hj
    congr 1
    exact Fin.ext (by simp)
  · rintro rfl
    exact ⟨0, by simp only [Fin.val_zero, Nat.zero_mul, Nat.add_zero] at hkd ⊢; omega,
      by congr 1; exact Fin.ext (by simp)⟩

end ClawFamilies

end Papers.arxiv_2604_27683

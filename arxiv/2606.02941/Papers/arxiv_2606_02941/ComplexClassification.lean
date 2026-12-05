module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Agnew, "On Local Finiteness of
   Modal K4 Algebras", arXiv:2606.02941, https://arxiv.org/abs/2606.02941. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.BooleanAlgebra.SigmaComplete
public import Papers.arxiv_2606_02941.DiamondTower

/-!
# Complex $K4$ Modal Algebras, Finite–Cofinite Counterexample, and $\Diamond$-Tower Classification

This module formalizes Remark 3.5, Proposition 3.6 (both the counterexample without transitivity and
the repaired theorem for transitive Kripke frames / $\sigma$-complete $K4$ modal algebras), and
Corollary 3.7 of Gabriel Agnew, *On Local Finiteness of Modal K4 Algebras* (`arXiv:2606.02941`):

1. **Remark 3.5 counterexample to the general converse**
   (`finiteCofiniteRevNat`,
   `isK4_and_hasInfiniteDiamondTower_and_isLocallyFinite_finiteCofiniteRevNat`):
   the general frame $(\omega, \le^{-1}, V)$ of finite and cofinite subsets of $\mathbb{N}$ under
   reverse order is a locally finite $K4$ modal algebra that nonetheless contains the singleton
   infinite descending $\Diamond$-tower $n \mapsto \{n\}$.
2. **Proposition 3.6 discrepancy counterexample (`README.md#formalization-notes`)**
   (`skipPredRel`, `counterexample_prop_3_6_nonTransitive`): on the non-transitive Kripke frame
   $(\mathbb{N}, R)$ with $R(x, y) \iff x + 1 \ne y$, the singletons $T_n = \{n\}$ form an infinite
   descending $\Diamond$-tower in `ComplexAlgebra skipPredRel`, yet $(\mathbb{N}, R)$ is tunable
   and its complex modal algebra is locally finite.
3. **Repaired Proposition 3.6 and Corollary 3.7**
   (`not_isLocallyFinite_of_isK4_of_hasInfiniteDiamondTower_of_isSigmaComplete`,
   `not_isLocallyFinite_complexAlgebra_of_hasInfiniteDiamondTower`,
   `isLocallyFinite_complexAlgebra_iff_not_hasInfiniteDiamondTower`): every $\sigma$-complete
   (hence every complex) $K4$ modal algebra with an infinite descending $\Diamond$-tower is not
   locally finite via the odd/even peeling sequences $\mathcal{O}_k, \mathcal{E}_k$, yielding the
   exact characterization of locally finite complex $K4$ modal algebras.

## Main declarations

- `Papers.arxiv_2606_02941.revNatRel`, `Papers.arxiv_2606_02941.finiteCofiniteRevNat`,
  `Papers.arxiv_2606_02941.skipPredRel`, `Papers.arxiv_2606_02941.not_isTrans_skipPredRel`,
  `Papers.arxiv_2606_02941.counterexample_prop_3_6_nonTransitive`: counterexamples to the
  general converse (Remark 3.5) and to Proposition 3.6 without transitivity.
- `isK4_and_hasInfiniteDiamondTower_and_isLocallyFinite_finiteCofiniteRevNat`:
  separates locally finite $K4$ modal algebras with a tower from complex ones.
- `Papers.arxiv_2606_02941.not_isLocallyFinite_complexAlgebra_of_hasInfiniteDiamondTower`,
  `Papers.arxiv_2606_02941.not_isLocallyFinite_complexAlgebra_of_hasInfiniteDiamondTower_of_isK4`
  via `not_isLocallyFinite_of_isK4_of_hasInfiniteDiamondTower_of_isSigmaComplete`:
  repaired Proposition 3.6 for $\sigma$-complete $K4$ modal algebras and transitive Kripke frames.
- `Papers.arxiv_2606_02941.isLocallyFinite_complexAlgebra_iff_not_hasInfiniteDiamondTower`,
  `isLocallyFinite_complexAlgebra_iff_not_hasInfiniteDiamondTower_of_isK4`:
  Corollary 3.7 classifying locally finite complex $K4$ modal algebras.

## Source correspondence

Corresponds to `main__3_.tex` (`arXiv:2606.02941`):

- Remark 3.5 (lines 330–338): `finiteCofiniteRevNat`,
  `isK4_and_hasInfiniteDiamondTower_and_isLocallyFinite_finiteCofiniteRevNat`.
- Proposition 3.6 (lines 341–367):
  `counterexample_prop_3_6_nonTransitive`,
  `not_isLocallyFinite_complexAlgebra_of_hasInfiniteDiamondTower`,
  `not_isLocallyFinite_of_isK4_of_hasInfiniteDiamondTower_of_isSigmaComplete`.
- Corollary 3.7 (lines 371–373):
  `isLocallyFinite_complexAlgebra_iff_not_hasInfiniteDiamondTower`,
  `isLocallyFinite_complexAlgebra_iff_not_hasInfiniteDiamondTower_of_isK4`.
-/

@[expose] public section

namespace Papers.arxiv_2606_02941

open KripkeFrame ModalAlgebra BooleanAlgebra
open scoped Function

/-! ### Finite–cofinite general frame on $(\mathbb{N}, (\ge))$ -/

section Remark35

/-- Reverse ordering $(\ge)$ on $\mathbb{N}$: `revNatRel x y ↔ y ≤ x`. -/
def revNatRel (x y : ℕ) : Prop := y ≤ x

lemma revNatRel_def (x y : ℕ) : revNatRel x y = (y ≤ x) := rfl

@[simp, grind =] lemma revNatRel_iff {x y : ℕ} : revNatRel x y ↔ y ≤ x := Iff.rfl

/-- `revNatRel` is transitive on `ℕ`. -/
instance instIsTransRevNatRel : IsTrans ℕ revNatRel where
  trans _ _ _ hxy hyz := le_trans hyz hxy

/-- On `(ℕ, revNatRel)`, `diamondRel revNatRel A` equals `{x : ℕ | sInf A ≤ x}` for any nonempty
`A : Set ℕ`. -/
theorem diamondRel_revNatRel_eq {A : Set ℕ} (hA : A.Nonempty) :
    diamondRel revNatRel A = {x : ℕ | sInf A ≤ x} := by
  ext x
  simp only [mem_diamondRel_iff, revNatRel_iff, Set.mem_ofPred_eq]
  exact ⟨fun ⟨y, hyA, hyx⟩ ↦ le_trans (Nat.sInf_le hyA) hyx,
    fun hx ↦ ⟨sInf A, Nat.sInf_mem hA, hx⟩⟩

/-- For every subset `A : Set ℕ`, `diamondRel revNatRel A` is either finite or cofinite. -/
theorem finite_or_compl_finite_diamondRel_revNatRel (A : Set ℕ) :
    (diamondRel revNatRel A).Finite ∨ (diamondRel revNatRel A)ᶜ.Finite := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  · refine Or.inr ?_
    rw [diamondRel_revNatRel_eq hA]
    refine (Set.finite_lt_nat (sInf A)).subset fun x hx ↦ ?_
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hx
    exact hx

/-- The general frame $(\omega, \le^{-1}, V)$ whose admissible propositions are all finite and
cofinite subsets of $\mathbb{N}$. -/
def finiteCofiniteRevNat : GeneralFrame revNatRel where
  carrier := {X : ComplexAlgebra revNatRel |
    (ComplexAlgebra.ofSet.symm X).Finite ∨ (ComplexAlgebra.ofSet.symm X)ᶜ.Finite}
  bot_mem' := Or.inl Set.finite_empty
  compl_mem' := fun {X} hX ↦ by
    change (ComplexAlgebra.ofSet.symm X)ᶜ.Finite ∨ (ComplexAlgebra.ofSet.symm X)ᶜᶜ.Finite
    rw [compl_compl]; exact hX.symm
  supClosed' := fun X hX Y hY ↦ by
    change (ComplexAlgebra.ofSet.symm X ∪ ComplexAlgebra.ofSet.symm Y).Finite ∨
      (ComplexAlgebra.ofSet.symm X ∪ ComplexAlgebra.ofSet.symm Y)ᶜ.Finite
    rcases hX with hXf | hXc
    · rcases hY with hYf | hYc
      · exact Or.inl (hXf.union hYf)
      · exact Or.inr (by rw [Set.compl_union]; exact hYc.subset Set.inter_subset_right)
    · exact Or.inr (by rw [Set.compl_union]; exact hXc.subset Set.inter_subset_left)
  infClosed' := fun X hX Y hY ↦ by
    change (ComplexAlgebra.ofSet.symm X ∩ ComplexAlgebra.ofSet.symm Y).Finite ∨
      (ComplexAlgebra.ofSet.symm X ∩ ComplexAlgebra.ofSet.symm Y)ᶜ.Finite
    rcases hX with hXf | hXc
    · exact Or.inl (hXf.subset Set.inter_subset_left)
    · rcases hY with hYf | hYc
      · exact Or.inl (hYf.subset Set.inter_subset_right)
      · exact Or.inr (by rw [Set.compl_inter]; exact hXc.union hYc)
  box_mem' := fun {X} _ ↦ by
    change (boxRel revNatRel (ComplexAlgebra.ofSet.symm X)).Finite ∨
      (boxRel revNatRel (ComplexAlgebra.ofSet.symm X))ᶜ.Finite
    have h := (finite_or_compl_finite_diamondRel_revNatRel (ComplexAlgebra.ofSet.symm X)ᶜ).symm
    rwa [← compl_boxRel, compl_compl] at h

/-- Order isomorphism identifying the underlying Boolean algebra of `finiteCofiniteRevNat` with
`BooleanAlgebra.FiniteCofiniteNat`. -/
def finiteCofiniteRevNatOrderIso :
    finiteCofiniteRevNat ≃o BooleanAlgebra.FiniteCofiniteNat where
  toFun X := ⟨ComplexAlgebra.ofSet.symm X.1, X.2⟩
  invFun A := ⟨ComplexAlgebra.ofSet A.1, A.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- The dual modal algebra of the finite–cofinite general frame `finiteCofiniteRevNat` on
$(\mathbb{N}, (\ge))$ is an infinite $K4$ modal algebra that contains an infinite descending
$\Diamond$-tower (given by the singletons $n \mapsto \{n\}$) yet is tunable and hence locally
finite. -/
theorem isK4_and_hasInfiniteDiamondTower_and_isLocallyFinite_finiteCofiniteRevNat :
    IsK4 finiteCofiniteRevNat ∧
      Infinite finiteCofiniteRevNat ∧
      HasInfiniteDiamondTower finiteCofiniteRevNat ∧
      finiteCofiniteRevNat.IsTunable ∧
      IsLocallyFinite finiteCofiniteRevNat := by
  have hInf : Infinite finiteCofiniteRevNat :=
    (Equiv.infinite_iff finiteCofiniteRevNatOrderIso.toEquiv).mpr inferInstance
  have hTower : HasInfiniteDiamondTower finiteCofiniteRevNat := by
    let T : ℕ → finiteCofiniteRevNat := fun n ↦
      ⟨ComplexAlgebra.ofSet {n}, Or.inl (Set.finite_singleton n)⟩
    refine ⟨T, ?_⟩
    refine
      { ne_bot := fun n h ↦
          Set.singleton_ne_empty n (ComplexAlgebra.ofSet.injective (congrArg Subtype.val h))
        pairwise_disjoint := fun m n hmn ↦ by
          rw [Function.onFun, disjoint_iff]; apply Subtype.ext
          change ComplexAlgebra.ofSet ({m} ∩ {n}) = ComplexAlgebra.ofSet ∅
          congr 1; ext x; simp [hmn]
        succ_le_diamond := fun n ↦ by
          rw [← Subtype.coe_le_coe, ModalAlgebra.Subalgebra.coe_diamond]
          change ComplexAlgebra.ofSet (R := revNatRel) {n + 1} ≤
            ModalAlgebra.diamond (ComplexAlgebra.ofSet {n})
          rw [ComplexAlgebra.diamond_ofSet, ComplexAlgebra.ofSet_le_ofSet]
          intro x hx; rw [Set.mem_singleton_iff.mp hx]
          exact ⟨n, rfl, Nat.le_succ n⟩
        disjoint_diamond_succ := fun n ↦ by
          rw [disjoint_iff, Subtype.ext_iff, ModalAlgebra.Subalgebra.coe_inf,
            ModalAlgebra.Subalgebra.coe_bot, ModalAlgebra.Subalgebra.coe_diamond]
          change ComplexAlgebra.ofSet (R := revNatRel) {n} ⊓
            ModalAlgebra.diamond (ComplexAlgebra.ofSet (R := revNatRel) {n + 1}) = ⊥
          rw [ComplexAlgebra.diamond_ofSet, ← ComplexAlgebra.ofSet_inter,
            ← ComplexAlgebra.ofSet_bot]
          congr 1; ext x
          simp only [Set.mem_inter_iff, Set.mem_singleton_iff, mem_diamondRel_iff,
            revNatRel_iff, Set.mem_empty_iff_false, iff_false, not_and]
          rintro rfl ⟨y, rfl, hle⟩; omega }
  have hTun : finiteCofiniteRevNat.IsTunable := by
    classical
    intro P hPfin hPpart hPV
    let exc : Set ℕ := ⋃ A ∈ P, if A.Finite then A else Aᶜ
    have hexc_fin : exc.Finite := by
      refine hPfin.biUnion fun A hA ↦ ?_
      split_ifs with hAf
      · exact hAf
      · exact (hPV A hA).resolve_left hAf
    let N : ℕ := sSup ((Nat.succ '' exc) ∪ {0})
    have hBdd : BddAbove ((Nat.succ '' exc) ∪ {0}) :=
      ((hexc_fin.image Nat.succ).union (Set.finite_singleton 0)).bddAbove
    have hlt_N : ∀ x ∈ exc, x < N := fun x hx ↦ by
      have hle : x + 1 ≤ N := le_csSup hBdd (Or.inl ⟨x, hx, rfl⟩); omega
    obtain ⟨A_inf, hA_inf_P, hN_mem⟩ := hPpart.exists_mem_of_mem (Set.mem_univ N)
    have hA_inf_not_fin : ¬ A_inf.Finite := fun hfin ↦
      Nat.lt_irrefl N (hlt_N N (Set.mem_biUnion hA_inf_P (by simp [hfin, hN_mem])))
    have hge_N_sub : {x : ℕ | N ≤ x} ⊆ A_inf := fun x hx ↦ by
      by_contra hx_not
      have := hlt_N x (Set.mem_biUnion hA_inf_P (by simp [hA_inf_not_fin, hx_not]))
      change N ≤ x at hx; omega
    let tail : Set ℕ := {x : ℕ | N ≤ x}
    have hN_tail : N ∈ tail := (le_rfl : N ≤ N)
    let Q : Set (Set ℕ) := ({S : Set ℕ | ∃ k < N, S = {k}}) ∪ {tail}
    have hQfin : Q.Finite := by
      refine (((Set.finite_lt_nat N).image fun k ↦ ({k} : Set ℕ)).union
        (Set.finite_singleton tail)).subset ?_
      rintro S (⟨k, hk, rfl⟩ | rfl)
      · exact Or.inl ⟨k, hk, rfl⟩
      · exact Or.inr rfl
    have hQpart : IsSetPartition Q Set.univ := by
      refine ⟨?_, ?_, ?_⟩
      · rintro S (⟨k, _, rfl⟩ | rfl)
        · exact ⟨k, rfl⟩
        · exact ⟨N, hN_tail⟩
      · rintro S₁ h₁ S₂ h₂ hne
        dsimp only [Function.onFun, id_eq]
        rcases h₁ with ⟨k₁, hk₁, rfl⟩ | rfl <;> rcases h₂ with ⟨k₂, hk₂, rfl⟩ | rfl
        · have hk : k₁ ≠ k₂ := fun h ↦ hne (by subst h; rfl)
          rw [Set.disjoint_left]; rintro x rfl rfl; exact hk rfl
        · rw [Set.disjoint_left]; rintro x rfl hx; change N ≤ x at hx; omega
        · rw [Set.disjoint_left]; rintro x hx rfl; change N ≤ x at hx; omega
        · exact False.elim (hne rfl)
      · ext x; simp only [Set.mem_sUnion, Set.mem_univ, iff_true, Q, Set.mem_union,
          Set.mem_ofPred_eq, Set.mem_singleton_iff]
        by_cases hx : x < N
        · exact ⟨{x}, Or.inl ⟨x, hx, rfl⟩, rfl⟩
        · exact ⟨tail, Or.inr rfl, Nat.le_of_not_lt hx⟩
    have hQV : ∀ B ∈ Q, finiteCofiniteRevNat.MemSet B := by
      rintro B (⟨k, _, rfl⟩ | rfl)
      · exact Or.inl (Set.finite_singleton k)
      · refine Or.inr ((Set.finite_lt_nat N).subset fun x hx ↦ ?_)
        change ¬ N ≤ x at hx
        exact Nat.lt_of_not_le hx
    have hQref : IsPartitionRefinement Q P := by
      rw [isPartitionRefinement_iff_forall_subset hQpart hPpart]
      rintro B (⟨k, _, rfl⟩ | rfl)
      · obtain ⟨A, hAP, hkA⟩ := hPpart.exists_mem_of_mem (Set.mem_univ k)
        exact ⟨A, hAP, Set.singleton_subset_iff.mpr hkA⟩
      · exact ⟨A_inf, hA_inf_P, hge_N_sub⟩
    have hQtuned : IsRTuned revNatRel Q := by
      intro B₁ h₁ B₂ h₂ ⟨a, haB₁, b, hbB₂, hab⟩ c hcB₁
      rw [revNatRel_iff] at hab
      rcases h₁ with ⟨k₁, _, rfl⟩ | rfl
      · rw [Set.mem_singleton_iff] at haB₁ hcB₁; rw [haB₁] at hab; rw [hcB₁]
        exact ⟨b, hbB₂, hab⟩
      · rcases h₂ with ⟨k₂, hk₂, rfl⟩ | rfl
        · exact ⟨k₂, rfl, le_trans (le_of_lt hk₂) hcB₁⟩
        · exact ⟨N, hN_tail, hcB₁⟩
    exact ⟨Q, hQfin, hQpart, hQV, hQref, hQtuned⟩
  exact ⟨inferInstance, hInf, hTower, hTun,
    (GeneralFrame.isLocallyFinite_iff_isTunable finiteCofiniteRevNat).mpr hTun⟩

end Remark35

/-! ### Non-transitive counterexample and repaired classification for complex $K4$ algebras -/

section CounterexampleProp36

/-- Non-transitive accessibility relation $R(x, y) :\iff x + 1 \ne y$ on $\mathbb{N}$. -/
def skipPredRel (x y : ℕ) : Prop := x + 1 ≠ y

lemma skipPredRel_def (x y : ℕ) : skipPredRel x y = (x + 1 ≠ y) := rfl

@[simp, grind =] lemma skipPredRel_iff {x y : ℕ} : skipPredRel x y ↔ x + 1 ≠ y := Iff.rfl

/-- `skipPredRel` is not transitive on `ℕ` (`skipPredRel 0 2` and `skipPredRel 2 1`, whereas
`¬ skipPredRel 0 1`). -/
theorem not_isTrans_skipPredRel : ¬ IsTrans ℕ skipPredRel := by
  intro h
  have h02 : skipPredRel 0 2 := by rw [skipPredRel_iff]; decide
  have h21 : skipPredRel 2 1 := by rw [skipPredRel_iff]; decide
  exact (_root_.trans h02 h21) rfl

private lemma diamondRel_skipPredRel_of_two_mem {B : Set ℕ} {y₁ y₂ : ℕ}
    (hy₁ : y₁ ∈ B) (hy₂ : y₂ ∈ B) (hne : y₁ ≠ y₂) :
    diamondRel skipPredRel B = Set.univ := by
  ext x
  simp only [mem_diamondRel_iff, skipPredRel_iff, Set.mem_univ, iff_true]
  by_cases hx : x + 1 = y₁
  · exact ⟨y₂, hy₂, fun h ↦ hne (hx.symm.trans h)⟩
  · exact ⟨y₁, hy₁, hx⟩

/-- On the non-transitive Kripke frame $(\mathbb{N}, \mathrm{skipPredRel})$ where
$R(x, y) \iff x + 1 \ne y$, the singletons $T_n = \{n\}$ form an infinite descending
$\Diamond$-tower in `ComplexAlgebra skipPredRel`, yet `(ℕ, skipPredRel)` is tunable and hence its
complex modal algebra is locally finite. -/
theorem counterexample_prop_3_6_nonTransitive :
    HasInfiniteDiamondTower (ComplexAlgebra skipPredRel) ∧
      IsTunable skipPredRel ∧
      IsLocallyFinite (ComplexAlgebra skipPredRel) := by
  have hTower : HasInfiniteDiamondTower (ComplexAlgebra skipPredRel) := by
    refine ⟨fun n ↦ ComplexAlgebra.ofSet {n}, ?_⟩
    refine
      { ne_bot := fun n h ↦ Set.singleton_ne_empty n (ComplexAlgebra.ofSet.injective h)
        pairwise_disjoint := fun m n hmn ↦ by
          rw [Function.onFun, disjoint_iff, ← ComplexAlgebra.ofSet_inter,
            ← ComplexAlgebra.ofSet_bot]
          congr 1; ext x; simp [hmn]
        succ_le_diamond := fun n ↦ by
          rw [ComplexAlgebra.diamond_ofSet, ComplexAlgebra.ofSet_le_ofSet]
          intro x hx; rw [Set.mem_singleton_iff.mp hx]
          exact ⟨n, rfl, by rw [skipPredRel_iff]; omega⟩
        disjoint_diamond_succ := fun n ↦ by
          rw [ComplexAlgebra.diamond_ofSet, disjoint_iff, ← ComplexAlgebra.ofSet_inter,
            ← ComplexAlgebra.ofSet_bot]
          congr 1; ext x
          simp only [Set.mem_inter_iff, Set.mem_singleton_iff, mem_diamondRel_iff,
            skipPredRel_iff, Set.mem_empty_iff_false, iff_false, not_and]
          rintro rfl ⟨y, rfl, hne⟩; exact hne rfl }
  have hTun : IsTunable skipPredRel := by
    classical
    intro P hPfin hPpart
    let finUnion : Set ℕ := ⋃ A ∈ P, if A.Finite then A else ∅
    have hfinU : finUnion.Finite := hPfin.biUnion fun _ _ ↦ by
      split_ifs with hAf
      · exact hAf
      · exact Set.finite_empty
    let N : ℕ := sSup ((Nat.succ '' finUnion) ∪ {0})
    have hBdd : BddAbove ((Nat.succ '' finUnion) ∪ {0}) :=
      ((hfinU.image Nat.succ).union (Set.finite_singleton 0)).bddAbove
    have hfin_le_N : ∀ A ∈ P, A.Finite → ∀ x ∈ A, x ≤ N := fun A hAP hAf x hxA ↦ by
      have hmem : x ∈ finUnion := Set.mem_biUnion hAP (by simp [hAf, hxA])
      have hle : x + 1 ≤ N := le_csSup hBdd (Or.inl ⟨x, hmem, rfl⟩)
      omega
    let Q : Set (Set ℕ) :=
      {S : Set ℕ | ∃ k ≤ N, S = {k}} ∪
        {S : Set ℕ | ∃ A ∈ P, A.Infinite ∧ S = A ∩ {x : ℕ | N < x}}
    have hQfin : Q.Finite := by
      refine (((Set.finite_le_nat N).image fun k ↦ ({k} : Set ℕ)).union
        (hPfin.image fun A ↦ A ∩ {x : ℕ | N < x})).subset ?_
      rintro S (⟨k, hk, rfl⟩ | ⟨A, hAP, _, rfl⟩)
      · exact Or.inl ⟨k, hk, rfl⟩
      · exact Or.inr ⟨A, hAP, rfl⟩
    have htail_inf : ∀ {A : Set ℕ}, A.Infinite → (A ∩ {x : ℕ | N < x}).Infinite := fun hAinf ↦
      (hAinf.sdiff (Set.finite_le_nat N)).mono fun x hx ↦ by
        rw [Set.mem_sdiff, Set.mem_ofPred_eq] at hx
        exact ⟨hx.1, Nat.lt_of_not_le hx.2⟩
    have hQpart : IsSetPartition Q Set.univ := by
      refine ⟨?_, ?_, ?_⟩
      · rintro S (⟨k, _, rfl⟩ | ⟨A, _, hAinf, rfl⟩)
        · exact ⟨k, rfl⟩
        · exact (htail_inf hAinf).nonempty
      · rintro S₁ h₁ S₂ h₂ hne
        dsimp only [Function.onFun, id_eq]
        rcases h₁ with ⟨k₁, _, rfl⟩ | ⟨A₁, hA₁P, _, rfl⟩ <;>
          rcases h₂ with ⟨k₂, _, rfl⟩ | ⟨A₂, hA₂P, _, rfl⟩
        · have hk : k₁ ≠ k₂ := fun h ↦ hne (by subst h; rfl)
          rw [Set.disjoint_left]; rintro x rfl rfl; exact hk rfl
        · rw [Set.disjoint_left]; rintro x rfl ⟨_, hxgt⟩; change N < x at hxgt; omega
        · rw [Set.disjoint_left]; rintro x ⟨_, hxgt⟩ rfl; change N < x at hxgt; omega
        · exact (hPpart.pairwiseDisjoint hA₁P hA₂P fun h ↦ hne (by subst h; rfl)).mono
            Set.inter_subset_left Set.inter_subset_left
      · ext x; simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
        by_cases hx : x ≤ N
        · exact ⟨{x}, Or.inl ⟨x, hx, rfl⟩, rfl⟩
        · obtain ⟨A, hAP, hxA⟩ := hPpart.exists_mem_of_mem (Set.mem_univ x)
          have hAinf : A.Infinite := fun hAf ↦ hx (hfin_le_N A hAP hAf x hxA)
          exact ⟨A ∩ {y : ℕ | N < y}, Or.inr ⟨A, hAP, hAinf, rfl⟩, hxA, Nat.lt_of_not_le hx⟩
    have hQref : IsPartitionRefinement Q P := by
      rw [isPartitionRefinement_iff_forall_subset hQpart hPpart]
      rintro B (⟨k, _, rfl⟩ | ⟨A, hAP, _, rfl⟩)
      · obtain ⟨A, hAP, hkA⟩ := hPpart.exists_mem_of_mem (Set.mem_univ k)
        exact ⟨A, hAP, Set.singleton_subset_iff.mpr hkA⟩
      · exact ⟨A, hAP, Set.inter_subset_left⟩
    have hQtuned : IsRTuned skipPredRel Q := by
      intro B₁ h₁ B₂ h₂ ⟨a, haB₁, b, hbB₂, hab⟩ c hcB₁
      rcases h₂ with ⟨k₂, hk₂, rfl⟩ | ⟨A₂, _, hA₂inf, rfl⟩
      · rw [Set.mem_singleton_iff] at hbB₂; rw [hbB₂] at hab
        cases k₂ with
        | zero => exact ⟨0, rfl, Nat.succ_ne_zero c⟩
        | succ m =>
          rcases h₁ with ⟨k₁, _, rfl⟩ | ⟨A₁, _, _, rfl⟩
          · rw [Set.mem_singleton_iff] at haB₁ hcB₁; rw [haB₁] at hab; rw [hcB₁]
            exact ⟨m + 1, rfl, hab⟩
          · have hc_gt : N < c := hcB₁.2
            exact ⟨m + 1, rfl, by rw [skipPredRel_iff]; omega⟩
      · obtain ⟨y₁, hy₁, y₂, hy₂, hy_ne⟩ := (htail_inf hA₂inf).nontrivial
        have hc_diam : c ∈ diamondRel skipPredRel (A₂ ∩ {x : ℕ | N < x}) := by
          rw [diamondRel_skipPredRel_of_two_mem hy₁ hy₂ hy_ne]; trivial
        exact hc_diam
    exact ⟨Q, hQfin, hQpart, hQref, hQtuned⟩
  exact ⟨hTower, hTun, isLocallyFinite_complexAlgebra_iff_isTunable.mpr hTun⟩

end CounterexampleProp36

section SigmaCompleteTowerPeel

/-- Any $\sigma$-complete $K4$ modal algebra (in particular, any complex $K4$ modal algebra) with
an infinite descending $\Diamond$-tower is not locally finite, witnessed by the 2-generated
subalgebra on the odd and even tower joins $\mathcal{O}_1, \mathcal{E}_1$. -/
theorem not_isLocallyFinite_of_isK4_of_hasInfiniteDiamondTower_of_isSigmaComplete
    (α : Type*) [ModalAlgebra α] [IsK4 α] [IsSigmaComplete α]
    (hTower : HasInfiniteDiamondTower α) : ¬ IsLocallyFinite α := by
  obtain ⟨T, hT⟩ := hTower
  intro _
  let O : ℕ → α := fun n ↦ cSup (fun m : ℕ ↦ T (2 * (n + m)))
  let E : ℕ → α := fun n ↦ cSup (fun m : ℕ ↦ T (2 * (n + m) + 1))
  have hpeel_O : ∀ n : ℕ, diamond (E n) ⊓ O n = O (n + 1) := by
    intro n; refine le_antisymm ?_ ?_
    · rw [inf_comm, cSup_inf_eq_cSup_inf]
      refine cSup_le fun m ↦ ?_
      cases m with
      | zero =>
        have hE_le : E n ≤ T (2 * n + 1) ⊔ diamond (T (2 * n + 1)) := by
          refine cSup_le fun r ↦ ?_
          cases r with
          | zero => simp only [add_zero]; exact le_sup_left
          | succ r' =>
            exact (hT.le_diamond_of_lt (by omega : 2 * n + 1 < 2 * (n + (r' + 1)) + 1)).trans
              le_sup_right
        have hdE_le : diamond (E n) ≤ diamond (T (2 * n + 1)) :=
          (diamond_mono hE_le).trans <| by
            rw [diamond_sup]; exact sup_le le_rfl (diamond_diamond_le_of_isK4 _)
        have hdisj : Disjoint (T (2 * n)) (diamond (E n)) :=
          (hT.disjoint_diamond_succ (2 * n)).mono_right hdE_le
        simp only [add_zero, hdisj.eq_bot, _root_.bot_le]
      | succ m' =>
        have heq : 2 * (n + (m' + 1)) = 2 * ((n + 1) + m') := by omega
        exact inf_le_left.trans (heq ▸ le_cSup (fun r ↦ T (2 * ((n + 1) + r))) m')
    · refine le_inf (cSup_le fun m ↦ ?_) (cSup_le fun m ↦ ?_)
      · calc
          T (2 * (n + 1 + m)) ≤ diamond (T (2 * (n + m) + 1)) := by
            have hidx : 2 * (n + 1 + m) = (2 * (n + m) + 1) + 1 := by omega
            rw [hidx]; exact hT.succ_le_diamond _
          _ ≤ diamond (E n) := diamond_mono (le_cSup (fun r ↦ T (2 * (n + r) + 1)) m)
      · have heq : 2 * (n + 1 + m) = 2 * (n + (m + 1)) := by omega
        exact heq ▸ le_cSup (fun r ↦ T (2 * (n + r))) (m + 1)
  have hpeel_E : ∀ n : ℕ, diamond (O (n + 1)) ⊓ E n = E (n + 1) := by
    intro n; refine le_antisymm ?_ ?_
    · rw [inf_comm, cSup_inf_eq_cSup_inf]
      refine cSup_le fun m ↦ ?_
      cases m with
      | zero =>
        have hO_le : O (n + 1) ≤ T (2 * n + 2) ⊔ diamond (T (2 * n + 2)) := by
          refine cSup_le fun r ↦ ?_
          cases r with
          | zero =>
            have heq : 2 * (n + 1 + 0) = 2 * n + 2 := by omega
            rw [heq]; exact le_sup_left
          | succ r' =>
            exact (hT.le_diamond_of_lt (by omega : 2 * n + 2 < 2 * (n + 1 + (r' + 1)))).trans
              le_sup_right
        have hdO_le : diamond (O (n + 1)) ≤ diamond (T (2 * n + 2)) :=
          (diamond_mono hO_le).trans <| by
            rw [diamond_sup]; exact sup_le le_rfl (diamond_diamond_le_of_isK4 _)
        have hdisj : Disjoint (T (2 * n + 1)) (diamond (O (n + 1))) :=
          (hT.disjoint_diamond_succ (2 * n + 1)).mono_right hdO_le
        simp only [add_zero, hdisj.eq_bot, _root_.bot_le]
      | succ m' =>
        have heq : 2 * (n + (m' + 1)) + 1 = 2 * ((n + 1) + m') + 1 := by omega
        exact inf_le_left.trans (heq ▸ le_cSup (fun r ↦ T (2 * ((n + 1) + r) + 1)) m')
    · refine le_inf (cSup_le fun m ↦ ?_) (cSup_le fun m ↦ ?_)
      · calc
          T (2 * (n + 1 + m) + 1) ≤ diamond (T (2 * (n + 1 + m))) :=
            hT.succ_le_diamond (2 * (n + 1 + m))
          _ ≤ diamond (O (n + 1)) := diamond_mono (le_cSup (fun r ↦ T (2 * (n + 1 + r))) m)
      · have heq : 2 * (n + 1 + m) + 1 = 2 * (n + (m + 1)) + 1 := by omega
        exact heq ▸ le_cSup (fun r ↦ T (2 * (n + r) + 1)) (m + 1)
  let S := ModalAlgebra.Subalgebra.closure ({O 0, E 0} : Set α)
  have hmem_OE : ∀ n : ℕ, O n ∈ S ∧ E n ∈ S := fun n ↦ by
    induction n with
    | zero =>
      exact ⟨ModalAlgebra.Subalgebra.subset_closure (Or.inl rfl),
        ModalAlgebra.Subalgebra.subset_closure (Or.inr rfl)⟩
    | succ k ih =>
      have hOk1 : O (k + 1) ∈ S := hpeel_O k ▸ S.inf_mem (S.diamond_mem ih.2) ih.1
      have hEk1 : E (k + 1) ∈ S := hpeel_E k ▸ S.inf_mem (S.diamond_mem hOk1) ih.2
      exact ⟨hOk1, hEk1⟩
  have hO_inj : Function.Injective O := by
    intro k l hkl; by_contra hne
    have hwlog : ∀ {a b : ℕ}, a < b → O a ≠ O b := fun {a b} hab hEq ↦ by
      have hle_Oa : T (2 * a) ≤ O a := by
        simpa using le_cSup (fun m ↦ T (2 * (a + m))) 0
      have hdisj_Ob : Disjoint (T (2 * a)) (O b) := by
        rw [disjoint_iff, inf_cSup_eq_cSup_inf]
        refine le_antisymm (cSup_le fun m ↦ ?_) _root_.bot_le
        exact (hT.pairwise_disjoint (by omega : 2 * a ≠ 2 * (b + m))).eq_bot.le
      rw [hEq] at hle_Oa
      exact hT.ne_bot (2 * a) (hdisj_Ob.eq_bot_of_le hle_Oa)
    rcases lt_trichotomy k l with hlt | rfl | hgt
    · exact hwlog hlt hkl
    · exact hne rfl
    · exact hwlog hgt hkl.symm
  have hS_fin : (S : Set α).Finite :=
    IsLocallyFinite.finite_closure ({O 0, E 0} : Set α)
      ((Set.finite_singleton (E 0)).insert (O 0))
  exact (Set.infinite_of_injective_forall_mem hO_inj fun n ↦ (hmem_OE n).1) hS_fin

end SigmaCompleteTowerPeel

section ComplexClassification

/-- The complex modal algebra of a transitive Kripke frame with an infinite descending
$\Diamond$-tower is not locally finite. -/
theorem not_isLocallyFinite_complexAlgebra_of_hasInfiniteDiamondTower {X : Type*}
    {R : X → X → Prop} [IsTrans X R]
    (h : HasInfiniteDiamondTower (ComplexAlgebra R)) :
    ¬ IsLocallyFinite (ComplexAlgebra R) :=
  @not_isLocallyFinite_of_isK4_of_hasInfiniteDiamondTower_of_isSigmaComplete (ComplexAlgebra R) _ _
    (@CompleteBooleanAlgebra.toIsSigmaComplete (ComplexAlgebra R)
      (inferInstanceAs (CompleteBooleanAlgebra (Set X)))) h

/-- For any transitive Kripke frame `(X, R)`, `ComplexAlgebra R` is locally finite if and only if
it does not contain an infinite descending $\Diamond$-tower. -/
theorem isLocallyFinite_complexAlgebra_iff_not_hasInfiniteDiamondTower {X : Type*}
    {R : X → X → Prop} [IsTrans X R] :
    IsLocallyFinite (ComplexAlgebra R) ↔
      ¬ HasInfiniteDiamondTower (ComplexAlgebra R) :=
  ⟨fun hLF hTower ↦ not_isLocallyFinite_complexAlgebra_of_hasInfiniteDiamondTower hTower hLF,
    isLocallyFinite_of_not_hasInfiniteDiamondTower (ComplexAlgebra R)⟩

/-- Repaired Proposition 3.6 formulated directly under the algebraic hypothesis
`[ModalAlgebra.IsK4 (ComplexAlgebra R)]`: if a Kripke frame `(X, R)` has a $K4$ complex modal
algebra admitting an infinite descending $\Diamond$-tower, then `ComplexAlgebra R` is not locally
finite. -/
theorem not_isLocallyFinite_complexAlgebra_of_hasInfiniteDiamondTower_of_isK4 {X : Type*}
    {R : X → X → Prop} [IsK4 (ComplexAlgebra R)]
    (h : HasInfiniteDiamondTower (ComplexAlgebra R)) :
    ¬ IsLocallyFinite (ComplexAlgebra R) :=
  @not_isLocallyFinite_of_isK4_of_hasInfiniteDiamondTower_of_isSigmaComplete (ComplexAlgebra R) _ _
    (@CompleteBooleanAlgebra.toIsSigmaComplete (ComplexAlgebra R)
      (inferInstanceAs (CompleteBooleanAlgebra (Set X)))) h

/-- Equivalent formulation directly under the algebraic hypothesis
`[ModalAlgebra.IsK4 (ComplexAlgebra R)]`: a complex modal $K4$ algebra is locally finite if and
only if it does not contain an infinite descending $\Diamond$-tower. -/
theorem isLocallyFinite_complexAlgebra_iff_not_hasInfiniteDiamondTower_of_isK4 {X : Type*}
    {R : X → X → Prop} [IsK4 (ComplexAlgebra R)] :
    IsLocallyFinite (ComplexAlgebra R) ↔
      ¬ HasInfiniteDiamondTower (ComplexAlgebra R) :=
  ⟨fun hLF hTower ↦
      not_isLocallyFinite_complexAlgebra_of_hasInfiniteDiamondTower_of_isK4 hTower hLF,
    isLocallyFinite_of_not_hasInfiniteDiamondTower (ComplexAlgebra R)⟩

end ComplexClassification

end Papers.arxiv_2606_02941

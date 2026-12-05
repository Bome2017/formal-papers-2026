module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Alderson, "On the Maximality of
   Additive Codes", arXiv:2607.22297 (v1), https://arxiv.org/abs/2607.22297. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.LinearSet.Basic
public import Papers.arxiv_2607_22297.Basic

import PaperLib.LinearAlgebra.LinearSet.AffineDirectionLine
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# Transversals and Combinatorial Partitions

This module formalizes the first part of Section 3 (`\label{sec:ext}`) of Alderson
(`arXiv:2607.22297v1`) under standard Lean axioms:

1. Fat points `fatPoints` (the $(n - d)$-fold points of a dual system) and transversals
   `IsTransversal` in affine space (`defn:transversal`), including subset closure, translation
   invariance, and the pigeonhole cardinality bound when `[E : F] = 1` (`m = 1`).
2. Combinatorial partition characterization of extendability (`isExtendable_iff_exists_partition`,
   `lem:partition`) and the ABS transversal-partition characterization
   (`isExtendable_iff_exists_transversal_partition`, `lem:transpartition`) together with the
   large-transversal pigeonhole extraction (`exists_transversal_ncard_ge`,
   `IsExtendable.exists_transversal_ncard_eq`) and equal class sizes when `[E : F] = 1`.

## Main declarations

* `fatPoints`, `fatPoints_def`, `mem_fatPoints_iff`, `fatPoints_nonempty`
* `IsTransversal`, `isTransversal_def`, `isTransversal_iff`, `IsTransversal.subset`,
  `isTransversal_image_add_left_iff`, `IsTransversal.image_add_left`,
  `IsTransversal.ncard_le_of_nonempty`
* `isExtendable_iff_exists_partition`, `isExtendable_iff_exists_transversal_partition`,
  `exists_transversal_ncard_ge`, `IsExtendable.exists_transversal_ncard_eq`,
  `ncard_eq_of_transversal_partition_finrank_eq_one`

## Source correspondence

Citing `Additive-Extensions-Arxiv.tex` (`arXiv:2607.22297v1`):

* Section `\label{sec:ext}`, Definition `\label{defn:transversal}`: `fatPoints`,
  `fatPoints_nonempty`, `IsTransversal`, `IsTransversal.subset`,
  `isTransversal_image_add_left_iff`, `IsTransversal.image_add_left`,
  `IsTransversal.ncard_le_of_nonempty`.
* Lemma `\label{lem:partition}`: `isExtendable_iff_exists_partition`.
* Lemma `\label{lem:transpartition}`: `isExtendable_iff_exists_transversal_partition`,
  `exists_transversal_ncard_ge`, `IsExtendable.exists_transversal_ncard_eq`,
  `ncard_eq_of_transversal_partition_finrank_eq_one`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2607_22297

open scoped LinearAlgebra.Projectivization

/-! ### 1. Fat Points and Transversals -/

section FatPointsAndTransversals

/-- The set of $(n - d)$-fold ("fat") points of a family `Γ` of projective flats. -/
noncomputable def fatPoints {F V : Type*} [Field F] [AddCommGroup V] [Module F V] {n : ℕ}
    (Γ : Fin n → Projectivization.Subspace F V) (d : ℕ) : Set (ℙ F V) :=
  {P | foldNumber Γ P = n - d}

/-- Definitional unfolding of `fatPoints`. -/
theorem fatPoints_def {F V : Type*} [Field F] [AddCommGroup V] [Module F V] {n : ℕ}
    (Γ : Fin n → Projectivization.Subspace F V) (d : ℕ) :
    fatPoints Γ d = {P | foldNumber Γ P = n - d} := by rfl

/-- Membership criterion for `fatPoints`. -/
@[simp, grind =]
theorem mem_fatPoints_iff {F V : Type*} [Field F] [AddCommGroup V] [Module F V] {n : ℕ}
    {Γ : Fin n → Projectivization.Subspace F V} {d : ℕ} {P : ℙ F V} :
    P ∈ fatPoints Γ d ↔ foldNumber Γ P = n - d := by rfl

/-- For any additive $(n, k, d)_{q^m/q}$-code, the fat-point set of its dual system is
nonempty. -/
theorem fatPoints_nonempty {F E : Type*} [Field F] [Field E] [Algebra F E] [DecidableEq E]
    {n k d r : ℕ} {C : Submodule F (Fin n → E)} (hC : IsAdditiveCode F E n k d C)
    (ε : (Fin r → F) ≃ₗ[F] C) :
    (fatPoints (dualSystem ε) d).Nonempty := by
  obtain ⟨P, hP⟩ := exists_foldNumber_eq_sub_dist hC ε
  exact ⟨P, mem_fatPoints_iff.mpr hP⟩

/-- A point set `S : Set V` is a transversal of `B : Set (ℙ F V)` if the affine directions
determined by `S` are disjoint from `B` (`defn:transversal`). -/
def IsTransversal {F V : Type*} [Field F] [AddCommGroup V] [Module F V] (S : Set V)
    (B : Set (ℙ F V)) : Prop :=
  Disjoint (Projectivization.affineDirectionSet F S) B

/-- Definitional unfolding of `IsTransversal`. -/
theorem isTransversal_def {F V : Type*} [Field F] [AddCommGroup V] [Module F V] (S : Set V)
    (B : Set (ℙ F V)) :
    IsTransversal S B = Disjoint (Projectivization.affineDirectionSet F S) B := by rfl

/-- Characterization of `IsTransversal`. -/
@[simp, grind =]
theorem isTransversal_iff {F V : Type*} [Field F] [AddCommGroup V] [Module F V] {S : Set V}
    {B : Set (ℙ F V)} :
    IsTransversal S B ↔ Disjoint (Projectivization.affineDirectionSet F S) B := by rfl

/-- Every subset of a transversal is again a transversal. -/
theorem IsTransversal.subset {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {S T : Set V} {B : Set (ℙ F V)} (hST : S ⊆ T) (hT : IsTransversal T B) :
    IsTransversal S B := by
  rw [isTransversal_iff] at hT ⊢
  refine hT.mono_left ?_
  rintro P ⟨u, hu, v, hv, huv, rfl⟩
  exact ⟨u, hST hu, v, hST hv, huv, rfl⟩

/-- Translation invariance of `IsTransversal`. -/
theorem isTransversal_image_add_left_iff {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (v₀ : V) (S : Set V) (B : Set (ℙ F V)) :
    IsTransversal ((fun x ↦ v₀ + x) '' S) B ↔ IsTransversal S B := by
  rw [isTransversal_iff, isTransversal_iff, Projectivization.affineDirectionSet_image_add_left]

/-- Translates of a transversal remain transversals. -/
theorem IsTransversal.image_add_left {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {S : Set V} {B : Set (ℙ F V)} (v₀ : V) (hS : IsTransversal S B) :
    IsTransversal ((fun x ↦ v₀ + x) '' S) B :=
  (isTransversal_image_add_left_iff v₀ S B).mpr hS

/-- Pigeonhole upper bound for transversals of a nonempty set of directions: in a
finite-dimensional space `V` over a finite field `F`, any transversal of a nonempty set
`B ⊆ ℙ F V` has cardinality at most `|F|^(dim V - 1)` (the `m = 1` bound in Section `sec:ext`). -/
theorem IsTransversal.ncard_le_of_nonempty {F V : Type*} [Field F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {S : Set V} {B : Set (ℙ F V)}
    (hB : B.Nonempty) (hS : IsTransversal S B) :
    S.ncard ≤ Nat.card F ^ (Module.finrank F V - 1) := by
  classical
  obtain ⟨P, hPB⟩ := hB
  let W : Submodule F V := P.submodule
  have _ : Finite V := Module.finite_of_finite F
  have _ : Finite (V ⧸ W) := Module.finite_of_finite F
  let _ : Fintype S := Fintype.ofFinite S
  let _ : Fintype (V ⧸ W) := Fintype.ofFinite (V ⧸ W)
  have hsum : Module.finrank F (V ⧸ W) + Module.finrank F W = Module.finrank F V :=
    Submodule.finrank_quotient_add_finrank W
  have hW : Module.finrank F W = 1 := P.finrank_submodule
  have hdimQ : Module.finrank F (V ⧸ W) = Module.finrank F V - 1 := by omega
  have hcardQ : Fintype.card (V ⧸ W) = Nat.card F ^ (Module.finrank F V - 1) := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := F) (V := V ⧸ W), hdimQ]
  have hinj : Function.Injective (fun x : S ↦ W.mkQ x.1) := by
    intro x y hxy
    by_contra hne
    have hxyV : x.1 ≠ y.1 := fun h ↦ hne (Subtype.ext h)
    have hsub : x.1 - y.1 ∈ W := by
      dsimp only at hxy; rw [← Submodule.ker_mkQ W, LinearMap.mem_ker, map_sub, hxy, sub_self]
    have hmk : Projectivization.mk F (x.1 - y.1) (sub_ne_zero.mpr hxyV) = P :=
      Projectivization.submodule_injective (by
        rw [Projectivization.submodule_mk]
        exact Submodule.eq_of_le_of_finrank_eq
          ((Submodule.span_singleton_le_iff_mem _ _).mpr hsub)
          (by rw [finrank_span_singleton (sub_ne_zero.mpr hxyV), hW]))
    have hdir : P ∈ Projectivization.affineDirectionSet F S :=
      ⟨x.1, x.2, y.1, y.2, sub_ne_zero.mpr hxyV, hmk⟩
    exact (isTransversal_iff.mp hS).le_bot ⟨hdir, hPB⟩
  calc
    S.ncard = Nat.card S := (Nat.card_coe_set_eq S).symm
    _ = Fintype.card S := Nat.card_eq_fintype_card
    _ ≤ Fintype.card (V ⧸ W) := Fintype.card_le_of_injective _ hinj
    _ = Nat.card F ^ (Module.finrank F V - 1) := hcardQ

end FatPointsAndTransversals

/-! ### 2. Combinatorial and Transversal Partitions (`lem:partition`, `lem:transpartition`) -/

section Partitions

private theorem hammingDist_succAbove_add {n : ℕ} {α : Type*} [DecidableEq α]
    (j : Fin (n + 1)) (x y : Fin (n + 1) → α) :
    hammingDist x y =
      (if x j ≠ y j then 1 else 0) +
        hammingDist (fun i : Fin n ↦ x (j.succAbove i))
          (fun i : Fin n ↦ y (j.succAbove i)) := by
  unfold hammingDist
  simp only [Finset.card_filter]
  exact Fin.sum_univ_succAbove (fun r : Fin (n + 1) ↦ if x r ≠ y r then 1 else 0) j

/-- Combinatorial characterization of code extendability (`lem:partition`): an $(n, k, d)_q$-code
`C` is extendable if and only if `C` can be partitioned into `q` (possibly empty) classes in
which distinct codewords have Hamming distance at least `d + 1`. -/
theorem isExtendable_iff_exists_partition {q n k d : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {C : Set (Fin n → α)} (hC : IsGeneralCode q n k d C) :
    IsExtendable q n k d C ↔
      ∃ cls : Fin q → Set (Fin n → α),
        (∀ i j, i ≠ j → Disjoint (cls i) (cls j)) ∧
        (⋃ i, cls i) = C ∧
        ∀ i, ∀ x ∈ cls i, ∀ y ∈ cls i, x ≠ y → d + 1 ≤ hammingDist x y := by
  classical
  have hC_unfold := isGeneralCode_iff.mp hC
  have hbounds := hC.bounds
  let e : α ≃ Fin q := Fintype.equivFinOfCardEq hC_unfold.1
  rw [isExtendable_iff]
  constructor
  · rintro ⟨C', hC', hext⟩
    rw [isExtensionOf_iff] at hext
    obtain ⟨j, hj⟩ := hext
    have hpunc_inj : ∀ w₁ ∈ C', ∀ w₂ ∈ C',
        (fun i : Fin n ↦ w₁ (j.succAbove i)) = (fun i : Fin n ↦ w₂ (j.succAbove i)) →
          w₁ = w₂ := by
      intro w₁ hw₁ w₂ hw₂ hEq
      by_contra hne
      have hd1 : d + 1 ≤ hammingDist w₁ w₂ := by
        rw [← (isGeneralCode_iff.mp hC').2.2.2.2]
        exact Set.hammingMinDist_le hw₁ hw₂ hne
      have hd_le : hammingDist w₁ w₂ ≤ 1 := by
        rw [hammingDist_succAbove_add j w₁ w₂, hEq, hammingDist_self, add_zero]
        split_ifs <;> omega
      omega
    let cls : Fin q → Set (Fin n → α) := fun a ↦
      {y | ∃ w ∈ C', (fun i : Fin n ↦ w (j.succAbove i)) = y ∧ e (w j) = a}
    refine ⟨cls, ?_, ?_, ?_⟩
    · intro a b hab
      rw [Set.disjoint_left]
      rintro y ⟨w₁, hw₁, hy₁, ha⟩ ⟨w₂, hw₂, hy₂, hb⟩
      have hw : w₁ = w₂ := hpunc_inj w₁ hw₁ w₂ hw₂ (hy₁.trans hy₂.symm)
      subst hw
      exact hab (ha.symm.trans hb)
    · ext y
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨a, w, hwC', hy, _⟩
        rw [← hj, mem_punctureAtCoord_iff]; exact ⟨w, hwC', congrFun hy⟩
      · intro hyC
        rw [← hj, mem_punctureAtCoord_iff] at hyC; obtain ⟨w, hwC', hy⟩ := hyC
        exact ⟨e (w j), w, hwC', funext hy, rfl⟩
    · rintro a x ⟨w₁, hw₁, rfl, ha⟩ y ⟨w₂, hw₂, rfl, hb⟩ hxy
      have hwne : w₁ ≠ w₂ := fun h ↦ hxy (by subst h; rfl)
      have hj_eq : w₁ j = w₂ j := e.injective (ha.trans hb.symm)
      have hdist : hammingDist w₁ w₂ =
          hammingDist (fun i ↦ w₁ (j.succAbove i)) (fun i ↦ w₂ (j.succAbove i)) := by
        rw [hammingDist_succAbove_add j w₁ w₂, hj_eq]
        simp
      rw [← hdist, ← (isGeneralCode_iff.mp hC').2.2.2.2]
      exact Set.hammingMinDist_le hw₁ hw₂ hwne
  · rintro ⟨cls, hdisj, huni, hdist⟩
    have hmem_uni : ∀ y ∈ C, ∃ i : Fin q, y ∈ cls i := fun y hy ↦ by
      rw [← huni] at hy
      exact Set.mem_iUnion.mp hy
    let C' : Set (Fin (n + 1) → α) :=
      {w | ∃ i : Fin q, ∃ y ∈ cls i, w = Fin.snoc y (e.symm i)}
    have hext : IsExtensionOf C' C := by
      rw [isExtensionOf_iff]
      refine ⟨Fin.last n, ?_⟩
      ext y
      simp only [mem_punctureAtCoord_iff, Fin.succAbove_last]
      constructor
      · rintro ⟨w, ⟨i, y₀, hy₀, rfl⟩, hy⟩
        have hy_eq : y₀ = y := funext fun r ↦ by simpa [Fin.snoc_castSucc] using hy r
        subst hy_eq
        rw [← huni]
        exact Set.mem_iUnion.mpr ⟨i, hy₀⟩
      · intro hyC
        obtain ⟨i, hyi⟩ := hmem_uni y hyC
        exact ⟨Fin.snoc y (e.symm i), ⟨i, y, hyi, rfl⟩, fun r ↦ Fin.snoc_castSucc _ _ _⟩
    let liftWord : (Fin n → α) → Fin (n + 1) → α := fun y ↦
      if hy : y ∈ C then Fin.snoc y (e.symm (Classical.choose (hmem_uni y hy)))
      else Fin.snoc y (e.symm ⟨0, by omega⟩)
    have hlift_inj : Function.Injective liftWord := by
      intro y₁ y₂ hy
      ext r
      have hr := congrFun hy r.castSucc
      dsimp only [liftWord] at hr
      split_ifs at hr <;> simpa [Fin.snoc_castSucc] using hr
    have himg : liftWord '' C = C' := by
      ext w
      constructor
      · rintro ⟨y, hyC, rfl⟩
        have hspec := Classical.choose_spec (hmem_uni y hyC)
        refine ⟨Classical.choose (hmem_uni y hyC), y, hspec, ?_⟩
        simp [liftWord, hyC]
      · rintro ⟨i, y, hyi, rfl⟩
        have hyC : y ∈ C := by rw [← huni]; exact Set.mem_iUnion.mpr ⟨i, hyi⟩
        have hi_eq : Classical.choose (hmem_uni y hyC) = i := by
          by_contra hne
          exact (Set.disjoint_left.mp (hdisj _ _ hne)) (Classical.choose_spec (hmem_uni y hyC)) hyi
        exact ⟨y, hyC, by simp [liftWord, hyC, hi_eq]⟩
    have hcardC' : C'.ncard = q ^ k := by
      rw [← himg, Set.ncard_image_of_injective C hlift_inj, hC_unfold.2.2.1]
    have hntC' : C'.Nontrivial := by
      rw [← himg]
      exact hC_unfold.2.2.2.1.image hlift_inj
    have hd_ge : d + 1 ≤ Set.hammingMinDist C' := by
      rw [Set.le_hammingMinDist_iff hntC']
      rintro w₁ ⟨i₁, y₁, hy₁, rfl⟩ w₂ ⟨i₂, y₂, hy₂, rfl⟩ hwne
      have hyne : y₁ ≠ y₂ := fun heq ↦ by
        subst heq
        have hi : i₁ = i₂ := by
          by_contra hne
          exact (Set.disjoint_left.mp (hdisj _ _ hne)) hy₁ hy₂
        subst hi
        exact hwne rfl
      have hsplit := hammingDist_succAbove_add (Fin.last n)
        (Fin.snoc y₁ (e.symm i₁)) (Fin.snoc y₂ (e.symm i₂))
      simp only [Fin.snoc_last, Fin.succAbove_last, Fin.snoc_castSucc] at hsplit
      change hammingDist (Fin.snoc y₁ (e.symm i₁) : Fin (n + 1) → α)
          (Fin.snoc y₂ (e.symm i₂) : Fin (n + 1) → α) =
        (if e.symm i₁ ≠ e.symm i₂ then 1 else 0) + hammingDist y₁ y₂ at hsplit
      rw [hsplit]
      by_cases hi : i₁ = i₂
      · subst hi
        simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
        exact hdist i₁ y₁ hy₁ y₂ hy₂ hyne
      · have hne_last : e.symm i₁ ≠ e.symm i₂ := fun h ↦ hi (e.symm.injective h)
        have h1 : d ≤ hammingDist y₁ y₂ := by
          rw [← hC_unfold.2.2.2.2]
          exact Set.hammingMinDist_le (huni ▸ Set.mem_iUnion.mpr ⟨i₁, hy₁⟩)
            (huni ▸ Set.mem_iUnion.mpr ⟨i₂, hy₂⟩) hyne
        simp only [ne_eq, hne_last, not_false_eq_true, ↓reduceIte]
        omega
    have hd_le : Set.hammingMinDist C' ≤ d + 1 := by
      obtain ⟨x, hxC, y, hyC, hxy, hxy_dist⟩ :=
        Set.exists_hammingDist_eq_hammingMinDist hC_unfold.2.2.2.1
      rw [hC_unfold.2.2.2.2] at hxy_dist
      obtain ⟨i₁, hxi₁⟩ := hmem_uni x hxC
      obtain ⟨i₂, hyi₂⟩ := hmem_uni y hyC
      have hine : i₁ ≠ i₂ := fun heq ↦ by
        subst heq
        have := hdist i₁ x hxi₁ y hyi₂ hxy
        omega
      let wx : Fin (n + 1) → α := Fin.snoc x (e.symm i₁)
      let wy : Fin (n + 1) → α := Fin.snoc y (e.symm i₂)
      have hwx : wx ∈ C' := ⟨i₁, x, hxi₁, rfl⟩
      have hwy : wy ∈ C' := ⟨i₂, y, hyi₂, rfl⟩
      have hwne : wx ≠ wy := fun h ↦ hine (e.symm.injective (by
        have hlast := congrFun h (Fin.last n)
        simpa [wx, wy, Fin.snoc_last] using hlast))
      have hsplit := hammingDist_succAbove_add (Fin.last n) wx wy
      simp only [wx, wy, Fin.snoc_last, Fin.succAbove_last, Fin.snoc_castSucc] at hsplit
      have hne_last : e.symm i₁ ≠ e.symm i₂ := fun h ↦ hine (e.symm.injective h)
      have hle := Set.hammingMinDist_le hwx hwy hwne
      rw [hsplit, ite_eq_left_iff.mpr (fun h ↦ absurd hne_last h), hxy_dist] at hle
      omega
    refine ⟨C', ?_, hext⟩
    rw [isGeneralCode_iff]
    exact ⟨hC_unfold.1, Nat.le_succ_of_le hC_unfold.2.1, hcardC', hntC', le_antisymm hd_le hd_ge⟩

/-- Transversal-partition characterization of extendability (`lem:transpartition`): an additive
$(n, k, d)_{q^m/q}$-code `C` is extendable if and only if $\mathrm{AG}(km, q)$ can be partitioned
into `|E|` transversals of `fatPoints (dualSystem ε) d`. -/
theorem isExtendable_iff_exists_transversal_partition {F E : Type*} [Field F] [Field E]
    [Fintype E] [Algebra F E] [DecidableEq E] {n k d : ℕ} {C : Submodule F (Fin n → E)}
    (hC : IsAdditiveCode F E n k d C)
    (ε : (Fin (k * Module.finrank F E) → F) ≃ₗ[F] C) :
    IsExtendable (Fintype.card E) n k d (C : Set (Fin n → E)) ↔
      ∃ S : Fin (Fintype.card E) → Set (Fin (k * Module.finrank F E) → F),
        (∀ i j, i ≠ j → Disjoint (S i) (S j)) ∧
        (⋃ i, S i) = Set.univ ∧
        ∀ i, IsTransversal (S i) (fatPoints (dualSystem ε) d) := by
  have hgen := hC.isGeneralCode
  have hbounds := hgen.bounds
  rw [isExtendable_iff_exists_partition hgen]
  let enc : (Fin (k * Module.finrank F E) → F) ≃ (C : Set (Fin n → E)) :=
    { toFun := fun v ↦ ⟨(ε v : Fin n → E), (ε v).2⟩
      invFun := fun c ↦ ε.symm ⟨c.1, c.2⟩
      left_inv := fun v ↦ by simp
      right_inv := fun c ↦ by simp }
  have henc_inj : Function.Injective (fun v : Fin (k * Module.finrank F E) → F ↦
      (ε v : Fin n → E)) := fun u v huv ↦ ε.injective (Subtype.ext huv)
  have hdist_iff : ∀ u v : Fin (k * Module.finrank F E) → F, ∀ hne : u ≠ v,
      d + 1 ≤ hammingDist (ε u : Fin n → E) (ε v : Fin n → E) ↔
        Projectivization.mk F (u - v) (sub_ne_zero.mpr hne) ∉ fatPoints (dualSystem ε) d := by
    intro u v hne
    have hadd := hammingDist_encode_add_foldNumber ε hne
    have hle := foldNumber_le_sub_dist hC ε (Projectivization.mk F (u - v) (sub_ne_zero.mpr hne))
    rw [mem_fatPoints_iff]
    omega
  constructor
  · rintro ⟨cls, hdisj, huni, hdist⟩
    refine ⟨fun i ↦ {v | (ε v : Fin n → E) ∈ cls i}, ?_, ?_, ?_⟩
    · intro i j hij
      rw [Set.disjoint_left]
      intro v hvi hvj
      exact (Set.disjoint_left.mp (hdisj i j hij)) hvi hvj
    · ext v
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      have hvC : (ε v : Fin n → E) ∈ (C : Set (Fin n → E)) := (ε v).2
      rw [← huni] at hvC
      exact Set.mem_iUnion.mp hvC
    · intro i
      rw [isTransversal_iff, Set.disjoint_left]
      rintro P ⟨u, hu, v, hv, huv, rfl⟩ hP
      have hne : u ≠ v := sub_ne_zero.mp huv
      exact (hdist_iff u v hne).mp (hdist i _ hu _ hv (henc_inj.ne hne)) hP
  · rintro ⟨S, hdisj, huni, htrans⟩
    let cls : Fin (Fintype.card E) → Set (Fin n → E) :=
      fun i ↦ (fun v ↦ (ε v : Fin n → E)) '' S i
    refine ⟨cls, ?_, ?_, ?_⟩
    · intro i j hij
      rw [Set.disjoint_left]
      rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, heq⟩
      have huv := henc_inj heq
      subst huv
      exact (Set.disjoint_left.mp (hdisj i j hij)) hu hv
    · ext w
      simp only [Set.mem_iUnion, Set.mem_image, SetLike.mem_coe, cls]
      constructor
      · rintro ⟨i, v, _, rfl⟩
        exact (ε v).2
      · intro hwC
        let v := ε.symm ⟨w, hwC⟩
        have hvU : v ∈ (Set.univ : Set (Fin (k * Module.finrank F E) → F)) := Set.mem_univ v
        rw [← huni] at hvU
        obtain ⟨i, hvi⟩ := Set.mem_iUnion.mp hvU
        exact ⟨i, v, hvi, congrArg Subtype.val (ε.apply_symm_apply ⟨w, hwC⟩)⟩
    · rintro i _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hne
      have huv : u ≠ v := fun h ↦ hne (by rw [h])
      rw [hdist_iff u v huv]
      intro hfat
      exact (Set.disjoint_left.mp (isTransversal_iff.mp (htrans i)))
        ⟨u, hu, v, hv, sub_ne_zero.mpr huv, rfl⟩ hfat

/-- Pigeonhole lower bound for a cover of `Fin (k * [E : F]) → F` by `|E|` sets: some class
contains at least `|F|^(k * [E : F] - [E : F])` points (`lem:transpartition`). -/
theorem exists_transversal_ncard_ge {F E : Type*} [Field F] [Field E] [Fintype E]
    [Algebra F E] [DecidableEq E] {n k d : ℕ} {C : Submodule F (Fin n → E)}
    (hC : IsAdditiveCode F E n k d C)
    {S : Fin (Fintype.card E) → Set (Fin (k * Module.finrank F E) → F)}
    (huni : (⋃ i, S i) = Set.univ) :
    ∃ i : Fin (Fintype.card E),
      Nat.card F ^ (k * Module.finrank F E - Module.finrank F E) ≤ (S i).ncard := by
  classical
  have _ : Finite F := hC.finite_left
  let _ : Fintype F := Fintype.ofFinite F
  let m := Module.finrank F E
  have hk_pos : 1 ≤ k := hC.one_le_k
  have hm_le : m ≤ k * m := Nat.le_mul_of_pos_left m hk_pos
  have hcardE : Fintype.card E = Nat.card F ^ m := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := F) (V := E)]
  have hcard_univ : Fintype.card (Fin (k * m) → F) =
      Fintype.card E * Nat.card F ^ (k * m - m) := by
    rw [Fintype.card_fun, Fintype.card_fin, ← Nat.card_eq_fintype_card, hcardE, ← pow_add,
      Nat.add_sub_of_le hm_le]
  have hsum_le : Fintype.card (Fin (k * m) → F) ≤ ∑ i : Fin (Fintype.card E), (S i).ncard := by
    have hcov : (Finset.univ : Finset (Fin (k * m) → F)) =
        Finset.univ.biUnion fun i ↦ (S i).toFinset := by
      ext v
      simp only [Finset.mem_univ, Finset.mem_biUnion, Set.mem_toFinset, true_and, true_iff]
      have hv : v ∈ (⋃ i, S i) := by rw [huni]; exact Set.mem_univ v
      exact Set.mem_iUnion.mp hv
    calc
      Fintype.card (Fin (k * m) → F) = (Finset.univ : Finset (Fin (k * m) → F)).card := rfl
      _ = (Finset.univ.biUnion fun i : Fin (Fintype.card E) ↦ (S i).toFinset).card := by rw [hcov]
      _ ≤ ∑ i : Fin (Fintype.card E), (S i).toFinset.card := Finset.card_biUnion_le
      _ = ∑ i : Fin (Fintype.card E), (S i).ncard := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Set.ncard_eq_toFinset_card']
  have hne : (Finset.univ : Finset (Fin (Fintype.card E))).Nonempty :=
    ⟨⟨0, Fintype.card_pos⟩, Finset.mem_univ _⟩
  have hsum_const : ∑ _i ∈ (Finset.univ : Finset (Fin (Fintype.card E))),
      Nat.card F ^ (k * m - m) ≤ ∑ i ∈ Finset.univ, (S i).ncard := by
    simpa [Finset.sum_const, Finset.card_fin, smul_eq_mul, hcard_univ] using hsum_le
  obtain ⟨i, _, hi⟩ := Finset.exists_le_of_sum_le hne hsum_const
  exact ⟨i, hi⟩

/-- Any extendable additive $(n, k, d)_{q^m/q}$-code yields a transversal of `fatPoints` of
exact cardinality `|F|^(k * [E : F] - [E : F])`. -/
theorem IsExtendable.exists_transversal_ncard_eq {F E : Type*} [Field F] [Field E] [Fintype E]
    [Algebra F E] [DecidableEq E] {n k d : ℕ} {C : Submodule F (Fin n → E)}
    (hC : IsAdditiveCode F E n k d C)
    (ε : (Fin (k * Module.finrank F E) → F) ≃ₗ[F] C)
    (hex : IsExtendable (Fintype.card E) n k d (C : Set (Fin n → E))) :
    ∃ T : Set (Fin (k * Module.finrank F E) → F),
      T.ncard = Nat.card F ^ (k * Module.finrank F E - Module.finrank F E) ∧
        IsTransversal T (fatPoints (dualSystem ε) d) := by
  obtain ⟨S, _, huni, htrans⟩ := (isExtendable_iff_exists_transversal_partition hC ε).mp hex
  obtain ⟨i, hi⟩ := exists_transversal_ncard_ge hC huni
  obtain ⟨T, hTS, hTcard⟩ := Set.exists_subset_card_eq hi
  exact ⟨T, hTcard, (htrans i).subset hTS⟩

/-- When `[E : F] = 1` (`m = 1`), every class of a transversal partition of `fatPoints` has
cardinality exactly `|F|^(k - 1)` (the remark after `lem:transpartition`). -/
theorem ncard_eq_of_transversal_partition_finrank_eq_one {F E : Type*} [Field F] [Field E]
    [Fintype E] [Algebra F E] [DecidableEq E] {n k d : ℕ} {C : Submodule F (Fin n → E)}
    (hC : IsAdditiveCode F E n k d C)
    (hm : Module.finrank F E = 1)
    (ε : (Fin (k * Module.finrank F E) → F) ≃ₗ[F] C)
    {S : Fin (Fintype.card E) → Set (Fin (k * Module.finrank F E) → F)}
    (hdisj : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (huni : (⋃ i, S i) = Set.univ)
    (htrans : ∀ i, IsTransversal (S i) (fatPoints (dualSystem ε) d))
    (i : Fin (Fintype.card E)) :
    (S i).ncard = Nat.card F ^ (k - 1) := by
  classical
  have _ : Finite F := hC.finite_left
  let _ : Fintype F := Fintype.ofFinite F
  have hle : ∀ j, (S j).ncard ≤ Nat.card F ^ (k - 1) := by
    intro j
    have hb := (htrans j).ncard_le_of_nonempty (fatPoints_nonempty hC ε)
    simpa [Module.finrank_pi, hm] using hb
  have hcardE : Fintype.card E = Nat.card F := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := F) (V := E), hm, pow_one]
  have hcard_univ : ∑ j : Fin (Fintype.card E), (S j).ncard =
      ∑ _j : Fin (Fintype.card E), Nat.card F ^ (k - 1) := by
    have hdisjFin : (↑(Finset.univ : Finset (Fin (Fintype.card E))) :
        Set (Fin (Fintype.card E))).PairwiseDisjoint fun j ↦ (S j).toFinset := by
      intro a _ b _ hab
      change Disjoint (S a).toFinset (S b).toFinset
      rw [Finset.disjoint_left]; intro x hxa hxb; rw [Set.mem_toFinset] at hxa hxb
      exact (Set.disjoint_left.mp (hdisj a b hab)) hxa hxb
    have hcov : (Finset.univ : Finset (Fin (k * Module.finrank F E) → F)) =
        Finset.univ.biUnion fun j ↦ (S j).toFinset := by
      ext v
      simp only [Finset.mem_univ, Finset.mem_biUnion, Set.mem_toFinset, true_and, true_iff]
      exact Set.mem_iUnion.mp (by rw [huni]; exact Set.mem_univ v)
    calc
      ∑ j : Fin (Fintype.card E), (S j).ncard
          = ∑ j : Fin (Fintype.card E), (S j).toFinset.card :=
            Finset.sum_congr rfl fun j _ ↦ Set.ncard_eq_toFinset_card' _
      _ = (Finset.univ.biUnion fun j : Fin (Fintype.card E) ↦ (S j).toFinset).card :=
            (Finset.card_biUnion hdisjFin).symm
      _ = Fintype.card (Fin (k * Module.finrank F E) → F) := by
            rw [← hcov]; rfl
      _ = Nat.card F ^ (k * 1) := by
            rw [Fintype.card_fun, Fintype.card_fin, ← Nat.card_eq_fintype_card, hm]
      _ = Nat.card F * Nat.card F ^ (k - 1) := by
            have hk : 1 ≤ k := hC.one_le_k
            rw [mul_one, ← pow_succ', Nat.sub_add_cancel hk]
      _ = ∑ _j : Fin (Fintype.card E), Nat.card F ^ (k - 1) := by
            simp [Finset.sum_const, smul_eq_mul, hcardE]
  have hsum_diff : ∑ j : Fin (Fintype.card E), (Nat.card F ^ (k - 1) - (S j).ncard) = 0 := by
    have := Finset.sum_tsub_distrib (s := Finset.univ)
      (f := fun _ : Fin (Fintype.card E) ↦ Nat.card F ^ (k - 1))
      (g := fun j ↦ (S j).ncard) (fun j _ ↦ hle j)
    omega
  have hzero := Finset.sum_eq_zero_iff.mp hsum_diff i (Finset.mem_univ i)
  have hlei := hle i
  omega

end Partitions

end Papers.arxiv_2607_22297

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

public import Papers.arxiv_2606_02941.TransitiveClassification
public import Mathlib.Order.Antichain
public import Mathlib.SetTheory.Ordinal.Basic
public import Mathlib.Order.WellQuasiOrder

/-!
# Applications of the Tunable Transitive Frame Classification

This module formalizes Proposition 3.9, Corollary 3.17, Shapirovsky's direct-product
counterexample, and Proposition 3.18 of Gabriel Agnew, *On Local Finiteness of Modal K4 Algebras*
(`arXiv:2606.02941`, lines 392–396 and 547–578):

1. **No infinite antichains and Corollary 3.17**: `isDFree_of_forall_finite_isAntichain`,
   `wellQuasiOrdered_iff_isFrameWellFounded_and_no_infinite_antichain`,
   `fmp_of_class_isFrameWellFounded_isTrans_no_infinite_antichain`, and
   `fmp_of_class_wellQuasiOrdered`, establishing the finite model property for the logic of any
   class of well-founded transitive frames without infinite antichains (in particular, any class
   of well-quasi-orderings).
2. **Finite-height characterization (Proposition 3.9)**: `maximalLayer` and
   `hasFiniteHeight_iff_isFrameWellFounded_and_isFrameNoetherian_and_isDFree`, showing that a
   transitive frame has finite height iff it is well-founded, Noetherian, and $D$-free.
3. **Direct products and Shapirovsky's counterexample**: `ProdRel`, `isDFree_eq`, `isTunable_eq`,
   `isLocallyFinite_complexAlgebra_eq`, `prodRel_eq_relIso_disjointUnionRel`,
   `not_isDFree_disjointUnionRel_le_nat_of_infinite`, `not_isDFree_prodRel_eq_nat_le`,
   `not_isTunable_prodRel_eq_nat_le`, and `not_isLocallyFinite_complexAlgebra_prodRel_eq_nat_le`,
   showing that the direct product of tunable frames $(A, =)$ and $(\mathbb{N}, \le)$ need not be
   tunable when $A$ is infinite.
4. **Finite products of ordinals (Proposition 3.18)**: `PiRel`,
   `isLocallyFinite_complexAlgebra_piRel_ordinal_le`, and
   `isLocallyFinite_complexAlgebra_piRel_ordinal_lt`, proving via Dickson's lemma that finite
   direct products $\prod_{i \in I} (\alpha_i, \le)$ and $\prod_{i \in I} (\alpha_i, <)$ of
   ordinals have locally finite complex algebras, with concrete witnesses for $\omega^2$.

## Main declarations

- `isDFree_of_forall_finite_isAntichain`,
  `wellQuasiOrdered_iff_isFrameWellFounded_and_no_infinite_antichain`,
  `fmp_of_class_isFrameWellFounded_isTrans_no_infinite_antichain`,
  `fmp_of_class_wellQuasiOrdered`.
- `maximalLayer`, `hasFiniteHeight_iff_isFrameWellFounded_and_isFrameNoetherian_and_isDFree`.
- `ProdRel`, `not_isTunable_prodRel_eq_nat_le`, `shapirovsky_prodRel_counterexample_nat`.
- `PiRel`, `isLocallyFinite_complexAlgebra_piRel_ordinal_le`,
  `isLocallyFinite_complexAlgebra_piRel_ordinal_lt`,
  `isLocallyFinite_complexAlgebra_piRel_finTwo_omega0`.

## Source correspondence

Corresponds to `main__3_.tex` (`arXiv:2606.02941`):

- Proposition 3.9 (lines 394–396, proof lines 555–563): `maximalLayer`,
  `hasFiniteHeight_iff_isFrameWellFounded_and_isFrameNoetherian_and_isDFree`.
- Corollary 3.17 (lines 547–553): `isDFree_of_forall_finite_isAntichain`,
  `wellQuasiOrdered_iff_isFrameWellFounded_and_no_infinite_antichain`,
  `fmp_of_class_isFrameWellFounded_isTrans_no_infinite_antichain`,
  `fmp_of_class_wellQuasiOrdered`.
- Shapirovsky's direct-product counterexample (lines 565–570): `ProdRel`,
  `prodRel_eq_relIso_disjointUnionRel`, `not_isTunable_prodRel_eq_nat_le`,
  `not_isLocallyFinite_complexAlgebra_prodRel_eq_nat_le`.
- Proposition 3.18 (lines 572–578): `PiRel`, `isLocallyFinite_complexAlgebra_piRel_ordinal_le`,
  `isLocallyFinite_complexAlgebra_piRel_ordinal_lt`.
-/

public section

namespace Papers.arxiv_2606_02941

open KripkeFrame ModalAlgebra
open scoped Function

/-! ### No infinite antichains and Corollary 3.17 -/

section Corollary317

/-- A Kripke frame `(X, R)` with no infinite `R`-antichains is $D$-free. -/
theorem isDFree_of_forall_finite_isAntichain {X : Type*} {R : X → X → Prop}
    (h : ∀ S : Set X, IsAntichain R S → S.Finite) : IsDFree R := by
  rw [isDFree_iff]
  rintro ⟨e⟩
  let f : ℕ → X := fun n ↦ e ⟨n + 1, 0⟩
  have hinj : Function.Injective f := fun m n hmn ↦ by
    have heq := e.injective hmn
    exact Nat.succ.inj (congrArg Sigma.fst heq)
  have hAnti : IsAntichain R (Set.range f) := by
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ hne hR
    have hmn : m ≠ n := fun hEq ↦ hne (congrArg f hEq)
    have hD : frameDRel ⟨m + 1, 0⟩ ⟨n + 1, 0⟩ :=
      e.map_rel_iff.mp (Relation.ReflGen.single hR)
    exact hmn (Nat.succ.inj (frameDRel_iff.mp hD).1)
  exact (Set.infinite_range_of_injective hinj) (h (Set.range f) hAnti)

/-- A preorder `(X, R)` is well-quasi-ordered if and only if it is well-founded and has no
infinite `R`-antichains. -/
theorem wellQuasiOrdered_iff_isFrameWellFounded_and_no_infinite_antichain
    {X : Type*} {R : X → X → Prop} [IsPreorder X R] :
    WellQuasiOrdered R ↔
      IsFrameWellFounded R ∧ ∀ S : Set X, IsAntichain R S → S.Finite := by
  let _ : Preorder X := { le := R, le_refl := refl_of R, le_trans := fun _ _ _ ↦ trans_of R }
  change WellQuasiOrdered (fun x y : X ↦ x ≤ y) ↔ _
  rw [← @wellQuasiOrderedLE_def X _, @wellQuasiOrderedLE_iff X _, isFrameWellFounded_def]
  have hlt : strictRel R = (· < ·) :=
    funext fun _ ↦ funext fun _ ↦ propext strictRel_le_iff_lt
  rw [hlt]
  exact Iff.rfl

section UniverseFMP

universe u v w

/-- **Corollary 3.17 (well-founded transitive frames without infinite antichains)**: the logic of
any class `𝒞` of well-founded transitive frames with no infinite antichains has the finite model
property. -/
theorem fmp_of_class_isFrameWellFounded_isTrans_no_infinite_antichain
    {𝒞 : (Σ W : Type u, W → W → Prop) → Prop}
    (h𝒞 : ∀ F, 𝒞 F →
      IsTrans F.1 F.2 ∧ IsFrameWellFounded F.2 ∧ ∀ S : Set F.1, IsAntichain F.2 S → S.Finite)
    {P : Type v} {φ : UnimodalFormula P}
    (hrefute : ∃ F, 𝒞 F ∧ ¬ UnimodalFormula.FrameValid F.2 φ) :
    ∃ (Q : Type u) (RQ : Q → Q → Prop),
      Finite Q ∧ IsTrans Q RQ ∧
        (∀ {P' : Type w} (ψ : UnimodalFormula P'),
          (∀ G, 𝒞 G → UnimodalFormula.FrameValid G.2 ψ) →
          UnimodalFormula.FrameValid RQ ψ) ∧
        ¬ UnimodalFormula.FrameValid RQ φ := by
  obtain ⟨⟨W, R⟩, hF, hnot⟩ := hrefute
  obtain ⟨hTrans, hWF, hAnti⟩ := h𝒞 ⟨W, R⟩ hF
  have hDFree : IsDFree R := isDFree_of_forall_finite_isAntichain hAnti
  have hTun : IsTunable R := isTunable_iff_isFrameWellFounded_and_isDFree.mpr ⟨hWF, hDFree⟩
  obtain ⟨Q, hQfin, hQpart, hQtuned, hQnot⟩ :=
    exists_finite_quotient_refuting_of_isTunable hTun hnot
  refine ⟨Q, IsRTuned.quotientRel R Q, hQfin.to_subtype,
    IsRTuned.quotientRel_trans hQtuned, ?_, hQnot⟩
  intro P' ψ hvalid
  exact IsRTuned.frameValid_quotientRel hQpart hQtuned (hvalid ⟨W, R⟩ hF)

/-- **Corollary 3.17 (well-quasi-orderings)**: the logic of any class `𝒞` of well-quasi-orderings
has the finite model property, witnessed by a finite well-quasi-ordering. -/
theorem fmp_of_class_wellQuasiOrdered
    {𝒞 : (Σ W : Type u, W → W → Prop) → Prop}
    (h𝒞 : ∀ F, 𝒞 F → IsPreorder F.1 F.2 ∧ WellQuasiOrdered F.2)
    {P : Type v} {φ : UnimodalFormula P}
    (hrefute : ∃ F, 𝒞 F ∧ ¬ UnimodalFormula.FrameValid F.2 φ) :
    ∃ (Q : Type u) (RQ : Q → Q → Prop),
      Finite Q ∧ IsPreorder Q RQ ∧ WellQuasiOrdered RQ ∧
        (∀ {P' : Type w} (ψ : UnimodalFormula P'),
          (∀ G, 𝒞 G → UnimodalFormula.FrameValid G.2 ψ) →
          UnimodalFormula.FrameValid RQ ψ) ∧
        ¬ UnimodalFormula.FrameValid RQ φ := by
  obtain ⟨⟨W, R⟩, hF, hnot⟩ := hrefute
  obtain ⟨hPre, hWQO⟩ := h𝒞 ⟨W, R⟩ hF
  have hTrans : IsTrans W R := hPre.toIsTrans
  have hRefl : Std.Refl R := hPre.toRefl
  obtain ⟨hWF, hAnti⟩ :=
    wellQuasiOrdered_iff_isFrameWellFounded_and_no_infinite_antichain.mp hWQO
  have hDFree : IsDFree R := isDFree_of_forall_finite_isAntichain hAnti
  have hTun : IsTunable R := isTunable_iff_isFrameWellFounded_and_isDFree.mpr ⟨hWF, hDFree⟩
  obtain ⟨Q, hQfin, hQpart, hQtuned, hQnot⟩ :=
    exists_finite_quotient_refuting_of_isTunable hTun hnot
  have _ : Finite Q := hQfin.to_subtype
  have hQtrans : IsTrans Q (IsRTuned.quotientRel R Q) := IsRTuned.quotientRel_trans hQtuned
  have hQrefl : Std.Refl (IsRTuned.quotientRel R Q) := IsRTuned.quotientRel_refl hQpart
  have hQpre : IsPreorder Q (IsRTuned.quotientRel R Q) := ⟨⟩
  have hQwqo : WellQuasiOrdered (IsRTuned.quotientRel R Q) :=
    Finite.wellQuasiOrdered (IsRTuned.quotientRel R Q)
  refine ⟨Q, IsRTuned.quotientRel R Q, inferInstance, hQpre, hQwqo, ?_, hQnot⟩
  intro P' ψ hvalid
  exact IsRTuned.frameValid_quotientRel hQpart hQtuned (hvalid ⟨W, R⟩ hF)

/-- Equivalent specialization of Corollary 3.17 formulated with explicit well-foundedness and no
infinite antichains on quasi-orderings. -/
theorem fmp_of_class_isPreorder_isFrameWellFounded_no_infinite_antichain
    {𝒞 : (Σ W : Type u, W → W → Prop) → Prop}
    (h𝒞 : ∀ F, 𝒞 F →
      IsPreorder F.1 F.2 ∧ IsFrameWellFounded F.2 ∧ ∀ S : Set F.1, IsAntichain F.2 S → S.Finite)
    {P : Type v} {φ : UnimodalFormula P}
    (hrefute : ∃ F, 𝒞 F ∧ ¬ UnimodalFormula.FrameValid F.2 φ) :
    ∃ (Q : Type u) (RQ : Q → Q → Prop),
      Finite Q ∧ IsPreorder Q RQ ∧ WellQuasiOrdered RQ ∧
        (∀ {P' : Type w} (ψ : UnimodalFormula P'),
          (∀ G, 𝒞 G → UnimodalFormula.FrameValid G.2 ψ) →
          UnimodalFormula.FrameValid RQ ψ) ∧
        ¬ UnimodalFormula.FrameValid RQ φ :=
  fmp_of_class_wellQuasiOrdered (fun F hF ↦
    let ⟨hPre, hWF, hAnti⟩ := h𝒞 F hF
    ⟨hPre, wellQuasiOrdered_iff_isFrameWellFounded_and_no_infinite_antichain.mpr
      ⟨hWF, hAnti⟩⟩) hrefute

end UniverseFMP

end Corollary317

/-! ### Finite-height characterization (Proposition 3.9) -/

section Proposition39

/-- Maximal-element layers $N_{k+1}$ of a Kripke frame `(X, R)`: `maximalLayer R 0` consists of
the `strictRel R`-maximal elements of `X`, and `maximalLayer R (k + 1)` consists of the
`strictRel R`-maximal elements of `X \ ⋃ j ≤ k, maximalLayer R j`. -/
def maximalLayer {X : Type*} (R : X → X → Prop) (k : ℕ) : Set X :=
  posetLayer (fun a b ↦ strictRel R b a) k

lemma maximalLayer_def {X : Type*} (R : X → X → Prop) (k : ℕ) :
    maximalLayer R k = posetLayer (fun a b ↦ strictRel R b a) k := by rfl

lemma maximalLayer_zero {X : Type*} (R : X → X → Prop) :
    maximalLayer R 0 = {x | ∀ y, ¬ strictRel R x y} := by rfl

lemma maximalLayer_succ {X : Type*} (R : X → X → Prop) (k : ℕ) :
    maximalLayer R (k + 1) =
      {x | (∀ j ≤ k, x ∉ maximalLayer R j) ∧
        ∀ y, strictRel R x y → ∃ j ≤ k, y ∈ maximalLayer R j} :=
  posetLayer_succ _ k

@[simp, grind =] lemma mem_maximalLayer_zero_iff {X : Type*} {R : X → X → Prop} {x : X} :
    x ∈ maximalLayer R 0 ↔ ∀ y, ¬ strictRel R x y := by rfl

@[simp, grind =] lemma mem_maximalLayer_succ_iff {X : Type*} {R : X → X → Prop} {k : ℕ} {x : X} :
    x ∈ maximalLayer R (k + 1) ↔
      (∀ j ≤ k, x ∉ maximalLayer R j) ∧
        ∀ y, strictRel R x y → ∃ j ≤ k, y ∈ maximalLayer R j :=
  mem_posetLayer_succ_iff

/-- Distinct maximal-element layers `maximalLayer R k` are pairwise disjoint. -/
theorem pairwise_disjoint_maximalLayer {X : Type*} (R : X → X → Prop) :
    Pairwise (Disjoint on maximalLayer R) :=
  pairwise_disjoint_posetLayer (fun a b ↦ strictRel R b a)

private lemma maximalLayer_index_lt_of_strictRel {X : Type*} {R : X → X → Prop}
    {a b : X} {i j : ℕ} (hab : strictRel R a b)
    (ha : a ∈ maximalLayer R i) (hb : b ∈ maximalLayer R j) : j < i := by
  cases i with
  | zero => exact False.elim ((mem_maximalLayer_zero_iff.mp ha) b hab)
  | succ i' =>
    obtain ⟨l, hl, hbl⟩ := (mem_maximalLayer_succ_iff.mp ha).2 b hab
    have hjl : j = l := by
      by_contra hne
      exact Set.disjoint_left.mp (pairwise_disjoint_maximalLayer R hne) hb hbl
    exact hjl ▸ Nat.lt_succ_of_le hl

private lemma mem_maximalLayer_iff_of_strictRel_equiv {X : Type*} {R : X → X → Prop}
    {x y : X} (heqv : ∀ z : X, strictRel R x z ↔ strictRel R y z) (k : ℕ) :
    x ∈ maximalLayer R k ↔ y ∈ maximalLayer R k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero =>
      simp only [mem_maximalLayer_zero_iff]
      exact forall_congr' fun z ↦ not_congr (heqv z)
    | succ m =>
      simp only [mem_maximalLayer_succ_iff]
      refine and_congr ?_ ?_
      · exact forall₂_congr fun j hj ↦ not_congr (ih j (Nat.lt_succ_of_le hj))
      · exact forall_congr' fun z ↦ imp_congr_left (heqv z)

private lemma maximalLayer_nonempty_of_not_hasFiniteHeight {X : Type*} {R : X → X → Prop}
    (hinf : ¬ HasFiniteHeight R) (hnoeth : IsFrameNoetherian R) (k : ℕ) :
    (maximalLayer R k).Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  let Y : Set X := {x | ∀ j < k, x ∉ maximalLayer R j}
  have hY_emp : Y = ∅ := by
    by_contra hYne
    obtain ⟨m, hmY, hmmax⟩ :=
      WellFounded.has_min (isFrameNoetherian_iff.mp hnoeth) Y (Set.nonempty_iff_ne_empty.mpr hYne)
    have hm_layer : m ∈ maximalLayer R k := by
      cases k with
      | zero =>
        rw [mem_maximalLayer_zero_iff]
        exact fun y hmy ↦ hmmax y (fun j hj ↦ absurd hj (Nat.not_lt_zero j)) hmy
      | succ n =>
        rw [mem_maximalLayer_succ_iff]
        refine ⟨fun j hj ↦ hmY j (Nat.lt_succ_of_le hj), fun y hmy ↦ ?_⟩
        by_contra hnone; push Not at hnone
        exact hmmax y (fun j hj ↦ hnone j (Nat.lt_succ_iff.mp hj)) hmy
    have : m ∈ (∅ : Set X) := hemp ▸ hm_layer
    exact this
  have hcov : ∀ x : X, ∃ j < k, x ∈ maximalLayer R j := by
    intro x
    by_contra hnone; push Not at hnone
    have : x ∈ (∅ : Set X) := hY_emp ▸ hnone
    exact this
  apply hinf
  refine ⟨k + 1, fun f hf ↦ ?_⟩
  let idx : Fin (k + 1) → ℕ := fun i ↦ Classical.choose (hcov (f i))
  have hidx_lt : ∀ i : Fin (k + 1), idx i < k := fun i ↦
    (Classical.choose_spec (hcov (f i))).1
  have hidx_mem : ∀ i : Fin (k + 1), f i ∈ maximalLayer R (idx i) := fun i ↦
    (Classical.choose_spec (hcov (f i))).2
  have hdesc : ∀ m : ℕ, (hm : m ≤ k) → idx ⟨m, Nat.lt_succ_of_le hm⟩ + m ≤ idx ⟨0, by omega⟩ := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hm' : m ≤ k := Nat.le_of_succ_le hm
      have hlt : Fin.mk m (Nat.lt_succ_of_le hm') < Fin.mk (m + 1) (Nat.lt_succ_of_le hm) :=
        Nat.lt_succ_self m
      have hstep : idx ⟨m + 1, Nat.lt_succ_of_le hm⟩ < idx ⟨m, Nat.lt_succ_of_le hm'⟩ :=
        maximalLayer_index_lt_of_strictRel (hf _ _ hlt) (hidx_mem _) (hidx_mem _)
      have := ih hm'
      omega
  have hbot := hdesc k le_rfl
  have h0 := hidx_lt ⟨0, by omega⟩
  omega

private lemma isDiamondTower_maximalLayer {X : Type*} {R : X → X → Prop} [IsTrans X R]
    (hinf : ¬ HasFiniteHeight R) (hnoeth : IsFrameNoetherian R) :
    IsDiamondTower (fun k ↦ ComplexAlgebra.ofSet (R := R) (maximalLayer R k)) where
  ne_bot k hbot := by
    obtain ⟨x, hx⟩ := maximalLayer_nonempty_of_not_hasFiniteHeight hinf hnoeth k
    have hmem : x ∈ (⊥ : ComplexAlgebra R) :=
      hbot ▸ (ComplexAlgebra.mem_ofSet_iff (R := R)).mpr hx
    exact ComplexAlgebra.mem_bot_iff.mp hmem
  pairwise_disjoint i j hij := by
    rw [Function.onFun, disjoint_iff]
    apply ComplexAlgebra.ext
    intro x
    rw [ComplexAlgebra.mem_inf_iff, ComplexAlgebra.mem_bot_iff,
      ComplexAlgebra.mem_ofSet_iff, ComplexAlgebra.mem_ofSet_iff]
    exact ⟨fun ⟨hi, hj⟩ ↦ Set.disjoint_left.mp (pairwise_disjoint_maximalLayer R hij) hi hj,
      False.elim⟩
  succ_le_diamond k := by
    rw [ComplexAlgebra.le_iff_subset]
    intro x hx
    rw [ComplexAlgebra.mem_ofSet_iff] at hx
    obtain ⟨y, hyx, hy⟩ :=
      exists_lt_mem_posetLayer_of_mem_posetLayer_succ (fun a b ↦ strictRel R b a) hx
    exact (ComplexAlgebra.mem_diamond_iff (R := R)).mpr
      ⟨y, (ComplexAlgebra.mem_ofSet_iff (R := R)).mpr hy, hyx.1⟩
  disjoint_diamond_succ k := by
    rw [disjoint_iff]
    apply ComplexAlgebra.ext
    intro x
    rw [ComplexAlgebra.mem_inf_iff, ComplexAlgebra.mem_bot_iff,
      ComplexAlgebra.mem_ofSet_iff, ComplexAlgebra.mem_diamond_iff]
    refine ⟨fun ⟨hxk, y, hyk1, hxy⟩ ↦ ?_, False.elim⟩
    rw [ComplexAlgebra.mem_ofSet_iff] at hyk1
    have hnyx : ¬ R y x := by
      intro hyx
      have heqv : ∀ z : X, strictRel R x z ↔ strictRel R y z := fun z ↦
        ⟨fun ⟨hxz, hnzx⟩ ↦ ⟨Trans.trans hyx hxz, fun hzy ↦ hnzx (Trans.trans hzy hyx)⟩,
         fun ⟨hyz, hnzy⟩ ↦ ⟨Trans.trans hxy hyz, fun hzx ↦ hnzy (Trans.trans hzx hxy)⟩⟩
      have hxk1 : y ∈ maximalLayer R k := (mem_maximalLayer_iff_of_strictRel_equiv heqv k).mp hxk
      exact Set.disjoint_left.mp
        (pairwise_disjoint_maximalLayer R (Nat.ne_of_lt (Nat.lt_succ_self k))) hxk1 hyk1
    have hlt := maximalLayer_index_lt_of_strictRel (strictRel_iff.mpr ⟨hxy, hnyx⟩) hxk hyk1
    omega

/-- **Proposition 3.9**: A transitive Kripke frame `(X, R)` has
finite height if and only if it is well-founded, Noetherian, and $D$-free. -/
theorem hasFiniteHeight_iff_isFrameWellFounded_and_isFrameNoetherian_and_isDFree
    {X : Type*} {R : X → X → Prop} [IsTrans X R] :
    HasFiniteHeight R ↔ IsFrameWellFounded R ∧ IsFrameNoetherian R ∧ IsDFree R := by
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨?_, ?_, ?_⟩
    · by_contra hwf
      rw [isFrameWellFounded_def, wellFounded_iff_isEmpty_descending_chain,
        not_isEmpty_iff] at hwf
      obtain ⟨g, hg⟩ := hwf
      have hstrict : ∀ {m n : ℕ}, m < n → strictRel R (g n) (g m) := by
        intro m n hmn
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hmn
        clear hmn
        induction k with
        | zero => simpa using hg m
        | succ k ih => exact Trans.trans (hg (m + k + 1)) ih
      refine hN (fun i ↦ g (N - 1 - i.1)) fun i j hij ↦ hstrict ?_
      have hi : i.1 < N := i.isLt
      have hj : j.1 < N := j.isLt
      have hij' : i.1 < j.1 := hij
      omega
    · by_contra hnoeth
      rw [isFrameNoetherian_def, wellFounded_iff_isEmpty_descending_chain,
        not_isEmpty_iff] at hnoeth
      obtain ⟨g, hg⟩ := hnoeth
      have hstrict : ∀ {m n : ℕ}, m < n → strictRel R (g m) (g n) := by
        intro m n hmn
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hmn
        clear hmn
        induction k with
        | zero => simpa using hg m
        | succ k ih => exact Trans.trans ih (hg (m + k + 1))
      exact hN (fun i ↦ g i.1) fun i j hij ↦ hstrict hij
    · rw [isDFree_iff]
      rintro ⟨e⟩
      refine hN (fun i ↦ e ⟨N, i⟩) fun i j hij ↦ ?_
      have hrel : Relation.ReflGen R (e ⟨N, i⟩) (e ⟨N, j⟩) :=
        e.map_rel_iff.mpr (frameDRel_mk_iff.mpr hij.le)
      have hnrel : ¬ Relation.ReflGen R (e ⟨N, j⟩) (e ⟨N, i⟩) := fun h ↦
        (not_le_of_gt hij) (frameDRel_mk_iff.mp (e.map_rel_iff.mp h))
      exact strictRel_reflGen_iff.mp (strictRel_iff.mpr ⟨hrel, hnrel⟩)
  · rintro ⟨hwf, hnoeth, hDFree⟩
    by_contra hinf
    have hTower : HasInfiniteDiamondTower (ComplexAlgebra R) :=
      ⟨_, isDiamondTower_maximalLayer hinf hnoeth⟩
    exact not_isLocallyFinite_complexAlgebra_of_hasInfiniteDiamondTower hTower
      (isLocallyFinite_complexAlgebra_iff_isFrameWellFounded_and_isDFree.mpr ⟨hwf, hDFree⟩)

end Proposition39

/-! ### Direct product relations and Shapirovsky's counterexample -/

section ShapirovskyCounterexample

/-- Accessibility relation on the direct product `(X × Y)` of two Kripke frames `(X, R₁)` and
`(Y, R₂)`: `(x₁, y₁)` relates to `(x₂, y₂)` iff `R₁ x₁ x₂ ∧ R₂ y₁ y₂`. -/
def ProdRel {X Y : Type*} (R₁ : X → X → Prop) (R₂ : Y → Y → Prop) (p q : X × Y) : Prop :=
  R₁ p.1 q.1 ∧ R₂ p.2 q.2

lemma prodRel_def {X Y : Type*} (R₁ : X → X → Prop) (R₂ : Y → Y → Prop) (p q : X × Y) :
    ProdRel R₁ R₂ p q = (R₁ p.1 q.1 ∧ R₂ p.2 q.2) := by rfl

@[simp, grind =] lemma prodRel_iff {X Y : Type*} {R₁ : X → X → Prop} {R₂ : Y → Y → Prop}
    {p q : X × Y} : ProdRel R₁ R₂ p q ↔ R₁ p.1 q.1 ∧ R₂ p.2 q.2 := by rfl

/-- Direct product of transitive relations is transitive. -/
instance instIsTransProdRel {X Y : Type*} (R₁ : X → X → Prop) (R₂ : Y → Y → Prop)
    [IsTrans X R₁] [IsTrans Y R₂] : IsTrans (X × Y) (ProdRel R₁ R₂) where
  trans _ _ _ h₁ h₂ := ⟨Trans.trans h₁.1 h₂.1, Trans.trans h₁.2 h₂.2⟩

/-- Direct product of reflexive relations is reflexive. -/
instance instReflProdRel {X Y : Type*} (R₁ : X → X → Prop) (R₂ : Y → Y → Prop)
    [Std.Refl R₁] [Std.Refl R₂] : Std.Refl (ProdRel R₁ R₂) where
  refl p := ⟨Std.Refl.refl p.1, Std.Refl.refl p.2⟩

/-- The discrete diagonal frame `(A, Eq)` is well-founded. -/
theorem isFrameWellFounded_eq (A : Type*) : IsFrameWellFounded (Eq : A → A → Prop) :=
  WellFounded.intro fun x ↦ Acc.intro x fun _ h ↦ False.elim (h.2 h.1.symm)

/-- The discrete diagonal frame `(A, Eq)` is $D$-free. -/
theorem isDFree_eq (A : Type*) : IsDFree (Eq : A → A → Prop) := by
  rw [isDFree_iff]
  rintro ⟨e⟩
  have hrel : Relation.ReflGen (Eq : A → A → Prop) (e ⟨2, 0⟩) (e ⟨2, 1⟩) :=
    e.map_rel_iff.mpr (frameDRel_mk_iff.mpr (by decide : (0 : Fin 2) ≤ 1))
  have heq : e ⟨2, 0⟩ = e ⟨2, 1⟩ := by
    rw [Relation.reflGen_iff] at hrel
    rcases hrel with h | h
    · exact h.symm
    · exact h
  have hfin : (⟨2, 0⟩ : FrameDPoint) = ⟨2, 1⟩ := e.injective heq
  exact Fin.zero_ne_one (eq_of_heq (Sigma.mk.inj hfin).2)

/-- The discrete diagonal frame `(A, Eq)` is tunable. -/
theorem isTunable_eq (A : Type*) : IsTunable (Eq : A → A → Prop) :=
  let _ : IsTrans A Eq := ⟨fun _ _ _ h₁ h₂ ↦ h₁.trans h₂⟩
  isTunable_iff_isFrameWellFounded_and_isDFree.mpr ⟨isFrameWellFounded_eq A, isDFree_eq A⟩

/-- The complex modal algebra of `(A, Eq)` is locally finite. -/
theorem isLocallyFinite_complexAlgebra_eq (A : Type*) :
    IsLocallyFinite (ComplexAlgebra (Eq : A → A → Prop)) :=
  isLocallyFinite_complexAlgebra_iff_isTunable.mpr (isTunable_eq A)

/-- Relational isomorphism identifying `ProdRel (Eq : A → A → Prop) R` with the disjoint union
`DisjointUnionRel (fun _ : A ↦ R)` of `A`-many copies of `(Y, R)`. -/
def prodRel_eq_relIso_disjointUnionRel {A Y : Type*} (R : Y → Y → Prop) :
    ProdRel (Eq : A → A → Prop) R ≃r DisjointUnionRel (fun _ : A ↦ R) where
  toFun p := ⟨p.1, p.2⟩
  invFun p := (p.1, p.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by
    rintro ⟨a₁, y₁⟩ ⟨a₂, y₂⟩
    change DisjointUnionRel (fun _ : A ↦ R) ⟨a₁, y₁⟩ ⟨a₂, y₂⟩ ↔
      ProdRel (Eq : A → A → Prop) R (a₁, y₁) (a₂, y₂)
    rw [disjointUnionRel_iff, prodRel_iff]
    constructor <;> rintro ⟨h, hr⟩ <;> dsimp only at h hr <;> subst h <;> exact ⟨rfl, hr⟩

@[simp, grind =] lemma prodRel_eq_relIso_disjointUnionRel_apply {A Y : Type*}
    (R : Y → Y → Prop) (p : A × Y) :
    prodRel_eq_relIso_disjointUnionRel R p = ⟨p.1, p.2⟩ := by rfl

@[simp, grind =] lemma prodRel_eq_relIso_disjointUnionRel_symm_apply {A Y : Type*}
    (R : Y → Y → Prop) (p : Σ _ : A, Y) :
    (prodRel_eq_relIso_disjointUnionRel R).symm p = (p.1, p.2) := by rfl

/-- The disjoint union of infinitely many copies of `(ℕ, ≤)` is not $D$-free. -/
theorem not_isDFree_disjointUnionRel_le_nat_of_infinite {A : Type*} [Infinite A] :
    ¬ IsDFree (DisjointUnionRel (fun _ : A ↦ (· ≤ · : ℕ → ℕ → Prop))) := by
  let ι : ℕ ↪ A := Infinite.natEmbedding A
  let f : FrameDPoint → Σ _ : A, ℕ := fun p ↦ ⟨ι p.1, p.2.1⟩
  have hinj : Function.Injective f := by
    rintro ⟨n₁, k₁⟩ ⟨n₂, k₂⟩ h
    have hn : n₁ = n₂ := ι.injective (congrArg Sigma.fst h)
    subst hn
    exact congrArg (Sigma.mk n₁) (Fin.ext (by
      have := congrArg Sigma.snd h
      simpa [f] using this))
  let e : frameDRel ↪r DisjointUnionRel (fun _ : A ↦ (· ≤ · : ℕ → ℕ → Prop)) :=
    { toFun := f
      inj' := hinj
      map_rel_iff' := fun {p q} ↦ by
        rcases p with ⟨n₁, k₁⟩; rcases q with ⟨n₂, k₂⟩
        simp only [Function.Embedding.coeFn_mk, disjointUnionRel_iff, frameDRel_iff, f]
        constructor
        · rintro ⟨h, hle⟩
          exact ⟨ι.injective h, by simpa using hle⟩
        · rintro ⟨rfl, hle⟩
          exact ⟨rfl, hle⟩ }
  rw [isDFree_iff, not_not, @Relation.reflGen_eq_self _ _
    (instReflDisjointUnionRel (fun _ : A ↦ (· ≤ · : ℕ → ℕ → Prop)))]
  exact ⟨e⟩

/-- For any infinite type `A`, the direct product `ProdRel (Eq : A → A → Prop) (· ≤ ·)` is not
$D$-free. -/
theorem not_isDFree_prodRel_eq_nat_le {A : Type*} [Infinite A] :
    ¬ IsDFree (ProdRel (Eq : A → A → Prop) (· ≤ · : ℕ → ℕ → Prop)) := by
  intro hDFree
  apply not_isDFree_disjointUnionRel_le_nat_of_infinite (A := A)
  rw [isDFree_iff] at hDFree ⊢
  rintro ⟨e⟩
  have hRefl_du : Std.Refl (DisjointUnionRel (fun _ : A ↦ (· ≤ · : ℕ → ℕ → Prop))) :=
    instReflDisjointUnionRel _
  have hRefl_pr : Std.Refl (ProdRel (Eq : A → A → Prop) (· ≤ · : ℕ → ℕ → Prop)) :=
    instReflProdRel _ _
  rw [@Relation.reflGen_eq_self _ _ hRefl_du] at e
  apply hDFree
  rw [@Relation.reflGen_eq_self _ _ hRefl_pr]
  exact ⟨e.trans
    (prodRel_eq_relIso_disjointUnionRel (A := A) (· ≤ · : ℕ → ℕ → Prop)).symm.toRelEmbedding⟩

/-- For any infinite type `A`, the direct product `ProdRel (Eq : A → A → Prop) (· ≤ ·)` is not
tunable, answering Shapirovsky's product question in the negative even though both factors are
tunable. -/
theorem not_isTunable_prodRel_eq_nat_le {A : Type*} [Infinite A] :
    ¬ IsTunable (ProdRel (Eq : A → A → Prop) (· ≤ · : ℕ → ℕ → Prop)) := by
  have _ : IsTrans A Eq := ⟨fun _ _ _ h₁ h₂ ↦ h₁.trans h₂⟩
  rw [isTunable_iff_isFrameWellFounded_and_isDFree]
  exact fun h ↦ not_isDFree_prodRel_eq_nat_le h.2

/-- For any infinite type `A`, `ComplexAlgebra (ProdRel (Eq : A → A → Prop) (· ≤ ·))` is not
locally finite. -/
theorem not_isLocallyFinite_complexAlgebra_prodRel_eq_nat_le {A : Type*} [Infinite A] :
    ¬ IsLocallyFinite (ComplexAlgebra (ProdRel (Eq : A → A → Prop) (· ≤ · : ℕ → ℕ → Prop))) := by
  rw [isLocallyFinite_complexAlgebra_iff_isTunable]
  exact not_isTunable_prodRel_eq_nat_le

/-- Concrete Shapirovsky counterexample for `A = ℕ`: `(ℕ, =)` and `(ℕ, ≤)` are tunable, yet
their direct product is neither $D$-free nor tunable, and its complex algebra is not locally
finite. -/
theorem shapirovsky_prodRel_counterexample_nat :
    IsTunable (Eq : ℕ → ℕ → Prop) ∧
      IsTunable (fun m n : ℕ ↦ m ≤ n) ∧
      ¬ IsTunable (ProdRel (Eq : ℕ → ℕ → Prop) (· ≤ · : ℕ → ℕ → Prop)) ∧
      ¬ IsLocallyFinite (ComplexAlgebra (ProdRel (Eq : ℕ → ℕ → Prop) (· ≤ · : ℕ → ℕ → Prop))) :=
  ⟨isTunable_eq ℕ,
    isTunable_iff_isFrameWellFounded_and_isDFree.mpr ⟨isFrameWellFounded_nat_le, isDFree_nat_le⟩,
    not_isTunable_prodRel_eq_nat_le,
    not_isLocallyFinite_complexAlgebra_prodRel_eq_nat_le⟩

end ShapirovskyCounterexample

/-! ### Finite direct products of ordinals (Proposition 3.18) -/

section Proposition318

/-- Direct product accessibility relation on `∀ i : I, X i` for a family of frames
`(X i, R i)`: `PiRel R f g ↔ ∀ i, R i (f i) (g i)`. -/
def PiRel {I : Type*} {X : I → Type*} (R : ∀ i, X i → X i → Prop) (f g : ∀ i, X i) : Prop :=
  ∀ i, R i (f i) (g i)

lemma piRel_def {I : Type*} {X : I → Type*} (R : ∀ i, X i → X i → Prop) (f g : ∀ i, X i) :
    PiRel R f g = (∀ i, R i (f i) (g i)) := by rfl

@[simp, grind =] lemma piRel_iff {I : Type*} {X : I → Type*} {R : ∀ i, X i → X i → Prop}
    {f g : ∀ i, X i} : PiRel R f g ↔ ∀ i, R i (f i) (g i) := by rfl

/-- Product of transitive relations is transitive. -/
instance instIsTransPiRel {I : Type*} {X : I → Type*} (R : ∀ i, X i → X i → Prop)
    [∀ i, IsTrans (X i) (R i)] : IsTrans (∀ i, X i) (PiRel R) where
  trans _ _ _ h₁ h₂ i := Trans.trans (h₁ i) (h₂ i)

/-- Product of reflexive relations is reflexive. -/
instance instReflPiRel {I : Type*} {X : I → Type*} (R : ∀ i, X i → X i → Prop)
    [∀ i, Std.Refl (R i)] : Std.Refl (PiRel R) where
  refl f i := Std.Refl.refl (f i)

section Ordinals

universe v

private lemma wellQuasiOrdered_piRel_ordinal_le {I : Type*} [Finite I] (α : I → Ordinal.{v}) :
    WellQuasiOrdered (PiRel fun i : I ↦ (· ≤ · : (α i).ToType → (α i).ToType → Prop)) := by
  intro seq
  obtain ⟨m, n, hmn, hle⟩ :=
    (wellQuasiOrdered_le : WellQuasiOrdered (fun f g : ∀ i : I, (α i).ToType ↦ f ≤ g)) seq
  exact ⟨m, n, hmn, piRel_iff.mpr hle⟩

/-- The finite direct product $\prod_{i \in I} (\alpha_i, \le)$ of non-strict ordinals is
well-founded. -/
theorem isFrameWellFounded_piRel_ordinal_le {I : Type*} [Finite I] (α : I → Ordinal.{v}) :
    IsFrameWellFounded (PiRel fun i : I ↦ (· ≤ · : (α i).ToType → (α i).ToType → Prop)) := by
  have _ : IsPreorder (∀ i : I, (α i).ToType)
      (PiRel fun i : I ↦ (· ≤ · : (α i).ToType → (α i).ToType → Prop)) := ⟨⟩
  exact (wellQuasiOrdered_iff_isFrameWellFounded_and_no_infinite_antichain.mp
    (wellQuasiOrdered_piRel_ordinal_le α)).1

/-- The finite direct product $\prod_{i \in I} (\alpha_i, \le)$ of non-strict ordinals is
$D$-free by Dickson's lemma. -/
theorem isDFree_piRel_ordinal_le {I : Type*} [Finite I] (α : I → Ordinal.{v}) :
    IsDFree (PiRel fun i : I ↦ (· ≤ · : (α i).ToType → (α i).ToType → Prop)) := by
  have _ : IsPreorder (∀ i : I, (α i).ToType)
      (PiRel fun i : I ↦ (· ≤ · : (α i).ToType → (α i).ToType → Prop)) := ⟨⟩
  exact isDFree_of_forall_finite_isAntichain
    (wellQuasiOrdered_iff_isFrameWellFounded_and_no_infinite_antichain.mp
      (wellQuasiOrdered_piRel_ordinal_le α)).2

/-- **Proposition 3.18 (non-strict ordinals)**: for any finite family `(α i)_{i ∈ I}` of
ordinals, the complex modal algebra of the direct product $\prod_{i \in I} (\alpha_i, \le)$ is
locally finite. -/
theorem isLocallyFinite_complexAlgebra_piRel_ordinal_le {I : Type*} [Finite I]
    (α : I → Ordinal.{v}) :
    IsLocallyFinite
      (ComplexAlgebra (PiRel fun i : I ↦ (· ≤ · : (α i).ToType → (α i).ToType → Prop))) := by
  rw [isLocallyFinite_complexAlgebra_iff_isFrameWellFounded_and_isDFree]
  exact ⟨isFrameWellFounded_piRel_ordinal_le α, isDFree_piRel_ordinal_le α⟩

/-- Any direct product $\prod_{i \in I} (\alpha_i, <)$ of strict ordinals is well-founded. -/
theorem isFrameWellFounded_piRel_ordinal_lt {I : Type*} (α : I → Ordinal.{v}) :
    IsFrameWellFounded (PiRel fun i : I ↦ (· < · : (α i).ToType → (α i).ToType → Prop)) := by
  rw [isFrameWellFounded_def]
  rcases isEmpty_or_nonempty I with hEmpty | hNonempty
  · refine WellFounded.intro fun f ↦ Acc.intro f fun g h ↦ False.elim ?_
    exact h.2 (piRel_iff.mpr fun i ↦ isEmptyElim i)
  · obtain ⟨i₀⟩ := hNonempty
    refine Subrelation.wf (fun {f g} h ↦ ?_)
      (InvImage.wf (fun f : ∀ i : I, (α i).ToType ↦ f i₀) wellFounded_lt)
    exact (piRel_iff.mp h.1) i₀

/-- The finite direct product $\prod_{i \in I} (\alpha_i, <)$ of strict ordinals is $D$-free. -/
theorem isDFree_piRel_ordinal_lt {I : Type*} [Finite I] (α : I → Ordinal.{v}) :
    IsDFree (PiRel fun i : I ↦ (· < · : (α i).ToType → (α i).ToType → Prop)) := by
  rw [isDFree_iff]
  rintro ⟨e⟩
  let Rlt := PiRel fun i : I ↦ (· < · : (α i).ToType → (α i).ToType → Prop)
  obtain ⟨m, n, hmn, hle⟩ :=
    (wellQuasiOrdered_le : WellQuasiOrdered (fun f g : ∀ i : I, (α i).ToType ↦ f ≤ g))
      (fun k : ℕ ↦ e ⟨k + 2, 0⟩)
  have hne : e ⟨n + 2, 0⟩ ≠ e ⟨n + 2, 1⟩ := fun heq ↦ by
    have hfin : (⟨n + 2, 0⟩ : FrameDPoint) = ⟨n + 2, 1⟩ := e.injective heq
    exact Fin.zero_ne_one (eq_of_heq (Sigma.mk.inj hfin).2)
  have hD_n : frameDRel ⟨n + 2, 0⟩ ⟨n + 2, 1⟩ :=
    frameDRel_mk_iff.mpr (Fin.zero_le 1)
  have hRefl_n : Relation.ReflGen Rlt (e ⟨n + 2, 0⟩) (e ⟨n + 2, 1⟩) :=
    e.map_rel_iff.mpr hD_n
  have hR_n : Rlt (e ⟨n + 2, 0⟩) (e ⟨n + 2, 1⟩) := by
    rw [Relation.reflGen_iff] at hRefl_n
    rcases hRefl_n with heq | h
    · exact False.elim (hne heq.symm)
    · exact h
  have hR_mn : Rlt (e ⟨m + 2, 0⟩) (e ⟨n + 2, 1⟩) := by
    dsimp only [Rlt] at hR_n ⊢
    rw [piRel_iff] at hR_n ⊢
    exact fun i ↦ lt_of_le_of_lt (hle i) (hR_n i)
  have hD_mn : frameDRel ⟨m + 2, 0⟩ ⟨n + 2, 1⟩ :=
    e.map_rel_iff.mp (Relation.ReflGen.single hR_mn)
  have heq_mn : m + 2 = n + 2 := (frameDRel_iff.mp hD_mn).1
  omega

/-- **Proposition 3.18 (strict ordinals)**: for any finite family `(α i)_{i ∈ I}` of ordinals, the
complex modal algebra of the direct product $\prod_{i \in I} (\alpha_i, <)$ is locally finite. -/
theorem isLocallyFinite_complexAlgebra_piRel_ordinal_lt {I : Type*} [Finite I]
    (α : I → Ordinal.{v}) :
    IsLocallyFinite
      (ComplexAlgebra (PiRel fun i : I ↦ (· < · : (α i).ToType → (α i).ToType → Prop))) := by
  rw [isLocallyFinite_complexAlgebra_iff_isFrameWellFounded_and_isDFree]
  exact ⟨isFrameWellFounded_piRel_ordinal_lt α, isDFree_piRel_ordinal_lt α⟩

/-- Concrete witness for Proposition 3.18: both $(\omega, \le)^2$ and $(\omega, <)^2$ have
locally finite complex modal algebras. -/
theorem isLocallyFinite_complexAlgebra_piRel_finTwo_omega0 :
    IsLocallyFinite
      (ComplexAlgebra (PiRel fun _ : Fin 2 ↦
        (· ≤ · : Ordinal.omega0.ToType → Ordinal.omega0.ToType → Prop))) ∧
    IsLocallyFinite
      (ComplexAlgebra (PiRel fun _ : Fin 2 ↦
        (· < · : Ordinal.omega0.ToType → Ordinal.omega0.ToType → Prop))) :=
  ⟨isLocallyFinite_complexAlgebra_piRel_ordinal_le (fun _ : Fin 2 ↦ Ordinal.omega0),
    isLocallyFinite_complexAlgebra_piRel_ordinal_lt (fun _ : Fin 2 ↦ Ordinal.omega0)⟩

end Ordinals

end Proposition318

end Papers.arxiv_2606_02941

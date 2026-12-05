module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pragnya Das, "Piecewise Linear Functions and
   Neural Network Expressivity via Discriminantal Arrangements", arXiv:2604.02480,
   https://arxiv.org/abs/2604.02480. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2604_02480.ArrangementCounterexamples
public import Papers.arxiv_2604_02480.NeuralNetworkCore

import PaperLib.Topology.PL.Lattice

/-!
# Conforming Neural Network Counterexamples on `A(4, 2)` and `A(3, 2)`

Formalization of concrete discriminantal arrangement and conforming neural network counterexamples
for Sections 6.1, 6.4, and 6.6 (`lines 701–759`, `791–831`) of Pragnya Das, *Piecewise Linear
Functions and Neural Network Expressivity via Discriminantal Arrangements* (`arXiv:2604.02480`),
establishing:

1. `topIndicatorFinFour` refutes verbatim Lemma 6.2 (`lines 701–709`): it lies in
   `circuitSpace (discriminantalMatroid 4 2)`, yet its Möbius transform is `1 ≠ 0` on `Finset.univ`.
2. `fourTwoCounterArr` is a central discriminantal arrangement `A(4, 2)` in `ℝ⁴` admitting a
   2-hidden-layer `fourTwoCounterArr`-conforming ReLU network `netFourTwo` whose set function takes
   value `3` on `{0, 1, 2}` and `0` on every other subset of `Fin 4`, refuting verbatim
   `\label{thm:EL}` (`lines 710–720`) and verbatim Section 6.4 (`lines 795–797`).
3. On `braidThreeArr` (`A(3, 2)`), explicit conforming ReLU (`netBraidRelu`) and maxout
   (`netBraidMaxout`) networks compute `maxCoordThree - x 2` and `maxCoordThree`, witnessing
   higher-order interactions (`α_{univ}(F) = 1`) for conforming networks.

## Main declarations

- **Lemma 6.2 counterexample (`lines 701–709`)**:
  - `Papers.arxiv_2604_02480.not_forall_mem_circuitSpace_mobiusTransform_dep_zero`.
- **Conforming ReLU network counterexample on `A(4, 2)` (`fourTwoCounterArr`, `netFourTwo`)**:
  - `Papers.arxiv_2604_02480.fourTwoCounterArr`,
    `Papers.arxiv_2604_02480.isDiscriminantalArrangement_fourTwoCounterArr`,
    `Papers.arxiv_2604_02480.netFourTwo`,
    `Papers.arxiv_2604_02480.netFourTwo_eval`,
    `Papers.arxiv_2604_02480.isConformingReLUNetwork_netFourTwo`,
    `Papers.arxiv_2604_02480.setFunOf_netFourTwo_eq`,
    `Papers.arxiv_2604_02480.setFunOf_netFourTwo_notMem_unifCircuitSpace`,
    `Papers.arxiv_2604_02480.netFourTwo_not_determined_by_card_le_two`.
- **Conforming ReLU and maxout networks on `braidThreeArr` (`netBraidRelu`, `netBraidMaxout`)**:
  - `Papers.arxiv_2604_02480.braidThreeArr_eval_zero_fst`,
    `Papers.arxiv_2604_02480.braidThreeArr_eval_one_fst`,
    `Papers.arxiv_2604_02480.braidThreeArr_eval_two_fst`,
    `Papers.arxiv_2604_02480.isArrangementCompatible_posPart_braidThreeArr`,
    `Papers.arxiv_2604_02480.netBraidRelu`,
    `Papers.arxiv_2604_02480.netBraidRelu_eval`,
    `Papers.arxiv_2604_02480.isConformingReLUNetwork_netBraidRelu`,
    `Papers.arxiv_2604_02480.netBraidMaxout`,
    `Papers.arxiv_2604_02480.netBraidMaxout_eval`,
    `Papers.arxiv_2604_02480.isConformingMaxoutNetwork_netBraidMaxout`.

## Source correspondence

In `main.tex`:

- Section 6.1 (`lines 701–709`): `not_forall_mem_circuitSpace_mobiusTransform_dep_zero`.
- Section 6.1 (`lines 710–720`): `fourTwoCounterArr`,
  `isDiscriminantalArrangement_fourTwoCounterArr`, `netFourTwo`,
  `isConformingReLUNetwork_netFourTwo`, `setFunOf_netFourTwo_notMem_unifCircuitSpace`.
- Section 6.4 (`lines 795–797`): `netFourTwo_not_determined_by_card_le_two`.
- Section 6.6 (`lines 823–831`): `netBraidRelu`, `isConformingReLUNetwork_netBraidRelu`,
  `netBraidMaxout`, `isConformingMaxoutNetwork_netBraidMaxout`.

## Formalization Notes

- **Arrangement conformance versus circuit/independent-support constraints (`lines 701–720`,
  `795–831`)**: `fourTwoCounterArr` is a central discriminantal arrangement `A(4, 2)` admitting a
  2-hidden-layer `fourTwoCounterArr`-conforming ReLU network `netFourTwo` whose set function takes
  value `3` on `{0, 1, 2}` and `0` everywhere else, violating `\label{thm:EL}` (even on
  `unifCircuitSpace 4 2`), Lemma 6.2, and Section 6.4 (`k = 2`); likewise `braidThreeArr` admits
  conforming ReLU and maxout networks (`netBraidRelu`, `netBraidMaxout`) with nonzero third-order
  interaction `α_{univ}(F) = 1`.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2604_02480

/-! ### 1. Lemma 6.2 Counterexample and `A(4, 2)` Conforming ReLU Counterexample -/

section FourTwoCounterexample

/-- Counterexample refuting verbatim Lemma 6.2 (`lines 701–709`): `topIndicatorFinFour` lies in
`circuitSpace (discriminantalMatroid 4 2)` (`unifCircuitSpace 4 2`), yet its Möbius transform takes
value `1 ≠ 0` on the dependent set `Finset.univ`. -/
theorem not_forall_mem_circuitSpace_mobiusTransform_dep_zero :
    ∃ F : Finset (Fin 4) → ℝ,
      F ∈ circuitSpace (discriminantalMatroid 4 2) ∧
      (discriminantalMatroid 4 2).Dep ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)) ∧
      mobiusTransform F Finset.univ ≠ 0 := by
  refine ⟨topIndicatorFinFour, topIndicatorFinFour_mem_unifCircuitSpace,
    dep_univ_discriminantalMatroid_four_two, ?_⟩
  rw [mobiusTransform_topIndicatorFinFour_univ]
  norm_num

private def uFormFour : (Fin 4 → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0 +
    LinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1 +
    LinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 2 -
    (100 : ℝ) • LinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 3

private def wFormFour : (Fin 4 → ℝ) →ₗ[ℝ] ℝ :=
  (3 : ℝ) • LinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0 -
    (3 : ℝ) • LinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1 +
    LinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 2

/-- Central hyperplane arrangement in `ℝ⁴` indexed by `Fin 4` with linear forms `L₀ = -u + 6 w`,
`L₁ = 2 u - 3 w`, `L₂ = L₀ + 10 L₁`, and `L₃ = 4 u + w`, realizing `U_{2,4}`. -/
def fourTwoCounterArr : Fin 4 → ((Fin 4 → ℝ) →ₗ[ℝ] ℝ) × ℝ :=
  let p : Fin 4 → (Fin 4 → ℝ) →ₗ[ℝ] ℝ :=
    fun i ↦ LinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i
  let u := p 0 + p 1 + p 2 - (100 : ℝ) • p 3
  let w := (3 : ℝ) • p 0 - (3 : ℝ) • p 1 + p 2
  ![ (-u + (6 : ℝ) • w, 0),
     ((2 : ℝ) • u - (3 : ℝ) • w, 0),
     ((-u + (6 : ℝ) • w) + (10 : ℝ) • ((2 : ℝ) • u - (3 : ℝ) • w), 0),
     ((4 : ℝ) • u + w, 0) ]

private lemma fourTwoCounterArr_eq_forms (i : Fin 4) :
    (fourTwoCounterArr i).1 ∈
      Submodule.span ℝ ({uFormFour, wFormFour} : Set ((Fin 4 → ℝ) →ₗ[ℝ] ℝ)) := by
  have hu : uFormFour ∈ Submodule.span ℝ ({uFormFour, wFormFour} : Set ((Fin 4 → ℝ) →ₗ[ℝ] ℝ)) :=
    Submodule.subset_span (by simp)
  have hw : wFormFour ∈ Submodule.span ℝ ({uFormFour, wFormFour} : Set ((Fin 4 → ℝ) →ₗ[ℝ] ℝ)) :=
    Submodule.subset_span (by simp)
  fin_cases i
  · exact Submodule.add_mem _ (Submodule.neg_mem _ hu) (Submodule.smul_mem _ _ hw)
  · exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hu) (Submodule.smul_mem _ _ hw)
  · exact Submodule.add_mem _
      (Submodule.add_mem _ (Submodule.neg_mem _ hu) (Submodule.smul_mem _ _ hw))
      (Submodule.smul_mem _ _ (Submodule.sub_mem _
        (Submodule.smul_mem _ _ hu) (Submodule.smul_mem _ _ hw)))
  · exact Submodule.add_mem _ (Submodule.smul_mem _ _ hu) hw

private lemma linearIndependent_pair_finFour
    (A : Fin 4 → ((Fin 4 → ℝ) →ₗ[ℝ] ℝ) × ℝ) {a b : Fin 4} (hab : a ≠ b)
    (v₁ v₂ : Fin 4 → ℝ)
    (hdet : (A a).1 v₁ * (A b).1 v₂ - (A a).1 v₂ * (A b).1 v₁ ≠ 0) :
    LinearIndependent ℝ (fun i : ({a, b} : Set (Fin 4)) ↦ (A i).1) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hmem : ∀ i : ({a, b} : Set (Fin 4)), i = ⟨a, by simp⟩ ∨ i = ⟨b, by simp⟩ := by
    rintro ⟨x, rfl | rfl⟩ <;> [exact Or.inl rfl; exact Or.inr rfl]
  have heval : ∀ v : Fin 4 → ℝ,
      c ⟨a, by simp⟩ * (A a).1 v + c ⟨b, by simp⟩ * (A b).1 v = 0 := fun v ↦ by
    have hv := LinearMap.congr_fun hc v
    simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      LinearMap.zero_apply] at hv
    have huniv : (Finset.univ : Finset ({a, b} : Set (Fin 4))) =
        {⟨a, by simp⟩, ⟨b, by simp⟩} := by
      ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact hmem i
    have hne : (⟨a, by simp⟩ : ({a, b} : Set (Fin 4))) ≠ ⟨b, by simp⟩ :=
      fun h ↦ hab (congrArg Subtype.val h)
    rwa [huniv, Finset.sum_pair hne] at hv
  have hv1 := heval v₁; have hv2 := heval v₂
  have hca : c ⟨a, by simp⟩ * ((A a).1 v₁ * (A b).1 v₂ - (A a).1 v₂ * (A b).1 v₁) = 0 := by
    linear_combination (A b).1 v₂ * hv1 - (A b).1 v₁ * hv2
  have hcb : c ⟨b, by simp⟩ * ((A a).1 v₁ * (A b).1 v₂ - (A a).1 v₂ * (A b).1 v₁) = 0 := by
    linear_combination (A a).1 v₁ * hv2 - (A a).1 v₂ * hv1
  have ha0 : c ⟨a, by simp⟩ = 0 := (mul_eq_zero.mp hca).resolve_right hdet
  have hb0 : c ⟨b, by simp⟩ = 0 := (mul_eq_zero.mp hcb).resolve_right hdet
  intro i; rcases hmem i with rfl | rfl <;> assumption

/-- `fourTwoCounterArr` is a discriminantal arrangement `A(4, 2)`. -/
theorem isDiscriminantalArrangement_fourTwoCounterArr :
    IsDiscriminantalArrangement 4 2 fourTwoCounterArr := by
  classical
  refine ⟨fun i ↦ by fin_cases i <;> rfl, ?_⟩
  refine Matroid.ext_indep rfl fun I _ ↦ ?_
  rw [arrangementMatroid_indep_iff, discriminantalMatroid_indep_iff]
  constructor
  · intro hli
    have hsub : Submodule.span ℝ (Set.range (fun i : I ↦ (fourTwoCounterArr i).1)) ≤
        Submodule.span ℝ ({uFormFour, wFormFour} : Set ((Fin 4 → ℝ) →ₗ[ℝ] ℝ)) :=
      Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦ hi ▸ fourTwoCounterArr_eq_forms i.1
    have hrk : Module.finrank ℝ
        (Submodule.span ℝ ({uFormFour, wFormFour} : Set ((Fin 4 → ℝ) →ₗ[ℝ] ℝ))) ≤ 2 := by
      have hcard : ({uFormFour, wFormFour} : Finset ((Fin 4 → ℝ) →ₗ[ℝ] ℝ)).card ≤ 2 :=
        Finset.card_le_two
      exact (finrank_span_le_card ({uFormFour, wFormFour} : Set _)).trans (by simpa using hcard)
    have hcardI : Fintype.card I ≤ 2 := by
      have hle := Submodule.finrank_mono hsub
      rw [finrank_span_eq_card hli] at hle
      exact hle.trans hrk
    rw [Set.encard_eq_coe_toFinset_card, ENat.natCast_le_natCast]
    have hto : I.toFinset.card = Fintype.card I := by rw [← Set.toFinset_card]
    simpa [hto] using hcardI
  · intro hle
    have hpairs : ∀ {a b : Fin 4}, a ≠ b →
        LinearIndependent ℝ (fun i : ({a, b} : Set (Fin 4)) ↦ (fourTwoCounterArr i).1) := by
      intro a b hab
      refine linearIndependent_pair_finFour fourTwoCounterArr hab ![1, 1, -2, 0] ![0, 0, 0, 1] ?_
      fin_cases a <;> fin_cases b <;> try exact absurd rfl hab
      all_goals norm_num [fourTwoCounterArr]
    let s : Finset (Fin 4) := I.toFinset
    have hscard : s.card ≤ 2 := by
      have : (s.card : ℕ∞) ≤ 2 := by simpa [s, Set.encard_eq_coe_toFinset_card] using hle
      exact_mod_cast this
    have hs_pair : ∃ a b : Fin 4, a ≠ b ∧ I ⊆ ({a, b} : Set (Fin 4)) := by
      rcases Nat.lt_or_eq_of_le hscard with hlt | h2
      · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with h0 | h1
        · have hs0 : s = ∅ := Finset.card_eq_zero.mp (Nat.lt_one_iff.mp h0)
          exact ⟨0, 1, by decide, fun x hx ↦
            absurd (hs0 ▸ Set.mem_toFinset.mpr hx) (Finset.notMem_empty x)⟩
        · obtain ⟨a, hs⟩ := Finset.card_eq_one.mp h1
          exact ⟨a, if a = 0 then 1 else 0, by fin_cases a <;> decide, fun x hx ↦ by
            have hx' : x ∈ s := Set.mem_toFinset.mpr hx
            rw [hs, Finset.mem_singleton] at hx'
            simp [hx']⟩
      · obtain ⟨a, b, hab, hs⟩ := Finset.card_eq_two.mp h2
        exact ⟨a, b, hab, fun x hx ↦ by
          have hx' : x ∈ s := Set.mem_toFinset.mpr hx
          rw [hs, Finset.mem_insert, Finset.mem_singleton] at hx'
          exact hx'⟩
    obtain ⟨a, b, hab, hsub⟩ := hs_pair
    exact (hpairs hab).comp (Set.inclusion hsub) (Set.inclusion_injective hsub)

/-- Two-hidden-layer `fourTwoCounterArr`-conforming ReLU network computing
`x ↦ max 0 (max 0 (L₀ x) - 10 * max 0 (-L₁ x))`. -/
noncomputable def netFourTwo : ReLUNetwork 4 1 :=
  let q : Fin 2 → (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
    fun i ↦ LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i
  let layer0 : ReLUNetwork 4 2 :=
    ReLUNetwork.affine
      ((LinearMap.pi ![(fourTwoCounterArr 0).1, -(fourTwoCounterArr 1).1]).toContinuousLinearMap
        |>.toContinuousAffineMap)
  let layer1 : ReLUNetwork 4 1 :=
    .compReLU layer0
      (LinearMap.pi ![q 0 - (10 : ℝ) • q 1]).toContinuousLinearMap.toContinuousAffineMap
  .compReLU layer1 (ContinuousLinearMap.id ℝ (Fin 1 → ℝ)).toContinuousAffineMap

@[simp]
lemma netFourTwo_eval (x : Fin 4 → ℝ) :
    netFourTwo.eval x 0 =
      max 0 (max 0 ((fourTwoCounterArr 0).1 x) - 10 * max 0 (-(fourTwoCounterArr 1).1 x)) :=
  rfl

private lemma eval_nonneg_of_mem_face_four {F : HyperplaneArrangement.FaceOfDim fourTwoCounterArr 4}
    {x₀ x : Fin 4 → ℝ} (hx₀ : x₀ ∈ F.1.1) (hx : x ∈ F.1.1) (k : Fin 4)
    (hk : 0 ≤ (fourTwoCounterArr k).1 x₀) :
    0 ≤ (fourTwoCounterArr k).1 x := by
  have hc : IsCentralArrangement fourTwoCounterArr := fun i ↦ by fin_cases i <;> rfl
  have hAi : HyperplaneArrangement.eval (fourTwoCounterArr k) = (fourTwoCounterArr k).1 := by
    ext y; rw [HyperplaneArrangement.eval_def, (isCentralArrangement_iff fourTwoCounterArr).mp hc k,
      sub_zero]
  have hs : SignType.sign (HyperplaneArrangement.eval (fourTwoCounterArr k) x) =
      SignType.sign (HyperplaneArrangement.eval (fourTwoCounterArr k) x₀) := by
    have hE := (HyperplaneArrangement.signOfFace_eq_signVector hx).symm.trans
      (HyperplaneArrangement.signOfFace_eq_signVector hx₀)
    simpa [HyperplaneArrangement.signVector_apply] using congrFun hE k
  rw [hAi] at hs
  rcases lt_or_eq_of_le hk with hpos | heq
  · rw [sign_eq_one_iff.mpr hpos, sign_eq_one_iff] at hs; exact hs.le
  · rw [sign_eq_zero_iff.mpr heq.symm, sign_eq_zero_iff] at hs; exact hs.symm.le

private lemma eval_nonpos_of_mem_face_four {F : HyperplaneArrangement.FaceOfDim fourTwoCounterArr 4}
    {x₀ x : Fin 4 → ℝ} (hx₀ : x₀ ∈ F.1.1) (hx : x ∈ F.1.1) (k : Fin 4)
    (hk : (fourTwoCounterArr k).1 x₀ ≤ 0) :
    (fourTwoCounterArr k).1 x ≤ 0 := by
  have hc : IsCentralArrangement fourTwoCounterArr := fun i ↦ by fin_cases i <;> rfl
  have hAi : HyperplaneArrangement.eval (fourTwoCounterArr k) = (fourTwoCounterArr k).1 := by
    ext y; rw [HyperplaneArrangement.eval_def, (isCentralArrangement_iff fourTwoCounterArr).mp hc k,
      sub_zero]
  have hs : SignType.sign (HyperplaneArrangement.eval (fourTwoCounterArr k) x) =
      SignType.sign (HyperplaneArrangement.eval (fourTwoCounterArr k) x₀) := by
    have hE := (HyperplaneArrangement.signOfFace_eq_signVector hx).symm.trans
      (HyperplaneArrangement.signOfFace_eq_signVector hx₀)
    simpa [HyperplaneArrangement.signVector_apply] using congrFun hE k
  rw [hAi] at hs
  rcases lt_or_eq_of_le hk with hneg | heq
  · rw [sign_eq_neg_one_iff.mpr hneg, sign_eq_neg_one_iff] at hs; exact hs.le
  · rw [sign_eq_zero_iff.mpr heq, sign_eq_zero_iff] at hs; exact hs.le

/-- `netFourTwo` is `fourTwoCounterArr`-conforming. -/
theorem isConformingReLUNetwork_netFourTwo :
    IsConformingReLUNetwork fourTwoCounterArr netFourTwo := by
  have hc : IsCentralArrangement fourTwoCounterArr := fun i ↦ by fin_cases i <;> rfl
  let L₀ : (Fin 4 → ℝ) →ᴬ[ℝ] (Fin 2 → ℝ) :=
    (LinearMap.pi ![(fourTwoCounterArr 0).1, -(fourTwoCounterArr 1).1]).toContinuousLinearMap
      |>.toContinuousAffineMap
  have hact0 : ∀ i : Fin 2, IsArrangementCompatible fourTwoCounterArr
      (fun x ↦ max 0 ((ReLUNetwork.affine L₀).eval x i)) := fun i ↦ by
    fin_cases i
    · simpa [L₀] using
        isArrangementCompatible_posPart_hyperplane fourTwoCounterArr hc 0 1 (Or.inl rfl)
    · simpa [L₀] using
        isArrangementCompatible_posPart_hyperplane fourTwoCounterArr hc 1 (-1) (Or.inr rfl)
  let q : Fin 2 → (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
    fun i ↦ LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i
  let L₁ : (Fin 2 → ℝ) →ᴬ[ℝ] (Fin 1 → ℝ) :=
    (LinearMap.pi ![q 0 - (10 : ℝ) • q 1]).toContinuousLinearMap.toContinuousAffineMap
  have h1 := isConformingReLUNetwork_of_hidden (prev := .affine L₀)
    (fun j ↦ IsArrangementCompatible.continuousAffineMap fourTwoCounterArr
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j).toContinuousAffineMap.comp
        L₀))
    hact0 L₁
  refine isConformingReLUNetwork_of_hidden (prev := .compReLU (.affine L₀) L₁) h1 (fun i ↦ ?_) _
  fin_cases i
  let f : (Fin 4 → ℝ) → ℝ := fun x ↦
    max 0 (max 0 ((fourTwoCounterArr 0).1 x) - 10 * max 0 (-(fourTwoCounterArr 1).1 x))
  have hpa : TauCeti.IsPiecewiseAffineOn f Set.univ := by
    have h0 : TauCeti.IsPiecewiseAffineOn (fun x ↦ (fourTwoCounterArr 0).1 x) Set.univ :=
      TauCeti.isPiecewiseAffineOn_continuousAffineMap
        ((fourTwoCounterArr 0).1).toContinuousLinearMap.toContinuousAffineMap Set.univ
    have h1n : TauCeti.IsPiecewiseAffineOn (fun x ↦ -(fourTwoCounterArr 1).1 x) Set.univ :=
      TauCeti.isPiecewiseAffineOn_continuousAffineMap
        (-(fourTwoCounterArr 1).1).toContinuousLinearMap.toContinuousAffineMap Set.univ
    have hm0 := (h0.posPart).congr fun x _ ↦ max_comm 0 ((fourTwoCounterArr 0).1 x)
    have hm1 := (h1n.posPart).congr fun x _ ↦ max_comm 0 (-(fourTwoCounterArr 1).1 x)
    exact ((hm0.sub (hm1.const_smul 10)).posPart).congr fun x _ ↦ max_comm 0 _
  rw [isArrangementCompatible_iff fourTwoCounterArr _]
  refine ⟨hpa, fun F ↦ ?_⟩
  obtain ⟨x₀, hx₀⟩ := F.1.2.1
  change ∃ g : (Fin 4 → ℝ) →ᴬ[ℝ] ℝ, Set.EqOn f g F.1.1
  by_cases h0 : (fourTwoCounterArr 0).1 x₀ ≤ 0
  · refine ⟨0, fun x hx ↦ ?_⟩
    have hx0 := eval_nonpos_of_mem_face_four hx₀ hx 0 h0
    have hmp : 0 ≤ max 0 (-(fourTwoCounterArr 1).1 x) := le_max_left 0 _
    dsimp only [f]; rw [max_eq_left hx0]; exact max_eq_left (by linarith)
  · have h0ge : 0 ≤ (fourTwoCounterArr 0).1 x₀ := (lt_of_not_ge h0).le
    by_cases h1ge : 0 ≤ (fourTwoCounterArr 1).1 x₀
    · refine ⟨((fourTwoCounterArr 0).1).toContinuousLinearMap.toContinuousAffineMap,
        fun x hx ↦ ?_⟩
      have hx0 := eval_nonneg_of_mem_face_four hx₀ hx 0 h0ge
      have hx1 := eval_nonneg_of_mem_face_four hx₀ hx 1 h1ge
      dsimp only [f]
      rw [max_eq_right hx0, max_eq_left (neg_nonpos.mpr hx1), mul_zero, sub_zero, max_eq_right hx0]
      rfl
    · have h1le : (fourTwoCounterArr 1).1 x₀ ≤ 0 := (lt_of_not_ge h1ge).le
      have h2eq : ∀ x : Fin 4 → ℝ, (fourTwoCounterArr 0).1 x - 10 * (-(fourTwoCounterArr 1).1 x) =
          (fourTwoCounterArr 2).1 x := fun x ↦ by simp [fourTwoCounterArr]; ring
      by_cases h2ge : 0 ≤ (fourTwoCounterArr 2).1 x₀
      · refine ⟨((fourTwoCounterArr 2).1).toContinuousLinearMap.toContinuousAffineMap,
          fun x hx ↦ ?_⟩
        dsimp only [f]
        rw [max_eq_right (eval_nonneg_of_mem_face_four hx₀ hx 0 h0ge),
          max_eq_right (neg_nonneg.mpr (eval_nonpos_of_mem_face_four hx₀ hx 1 h1le)), h2eq x,
          max_eq_right (eval_nonneg_of_mem_face_four hx₀ hx 2 h2ge)]
        rfl
      · refine ⟨0, fun x hx ↦ ?_⟩
        dsimp only [f]
        rw [max_eq_right (eval_nonneg_of_mem_face_four hx₀ hx 0 h0ge),
          max_eq_right (neg_nonneg.mpr (eval_nonpos_of_mem_face_four hx₀ hx 1 h1le)), h2eq x,
          max_eq_left (eval_nonpos_of_mem_face_four hx₀ hx 2 (lt_of_not_ge h2ge).le)]
        rfl

/-- Exact evaluation of `setFunOf (fun x ↦ netFourTwo.eval x 0)` on all `S : Finset (Fin 4)`:
it equals `3` at `S = {0, 1, 2}` and `0` on every other subset. -/
theorem setFunOf_netFourTwo_eq (S : Finset (Fin 4)) :
    setFunOf (fun x ↦ netFourTwo.eval x 0) S = if S = {0, 1, 2} then 3 else 0 := by
  rw [setFunOf_apply, netFourTwo_eval]
  by_cases h3 : (3 : Fin 4) ∈ S
  · have hne : S ≠ {0, 1, 2} := fun h ↦ by rw [h] at h3; revert h3; decide
    rw [ite_eq_right hne]
    have hw_bd : -(4 : ℝ) ≤ 3 * (if (0 : Fin 4) ∈ S then (1 : ℝ) else 0) -
        3 * (if (1 : Fin 4) ∈ S then 1 else 0) + (if (2 : Fin 4) ∈ S then 1 else 0) ∧
        3 * (if (0 : Fin 4) ∈ S then (1 : ℝ) else 0) -
        3 * (if (1 : Fin 4) ∈ S then 1 else 0) + (if (2 : Fin 4) ∈ S then 1 else 0) ≤ 4 := by
      split_ifs <;> norm_num
    have hsum_le : (if (0 : Fin 4) ∈ S then (1 : ℝ) else 0) +
        (if (1 : Fin 4) ∈ S then 1 else 0) + (if (2 : Fin 4) ∈ S then 1 else 0) ≤ 3 := by
      split_ifs <;> norm_num
    have h0pos : 0 ≤ (fourTwoCounterArr 0).1 (indicatorVec S) := by
      simp only [fourTwoCounterArr, Matrix.cons_val_zero, LinearMap.add_apply, LinearMap.neg_apply,
        LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.proj_apply,
        indicatorVec_apply, h3, ↓reduceIte] at hw_bd hsum_le ⊢
      linarith
    have h1neg : (fourTwoCounterArr 1).1 (indicatorVec S) ≤ 0 := by
      simp only [fourTwoCounterArr, Matrix.cons_val_one, Matrix.cons_val_zero, LinearMap.sub_apply,
        LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.proj_apply,
        indicatorVec_apply, h3, ↓reduceIte] at hw_bd hsum_le ⊢
      linarith
    rw [max_eq_right h0pos, max_eq_right (neg_nonneg.mpr h1neg)]
    have h2neg : (fourTwoCounterArr 0).1 (indicatorVec S) -
        10 * -(fourTwoCounterArr 1).1 (indicatorVec S) ≤ 0 := by
      simp only [fourTwoCounterArr, Matrix.cons_val_zero, Matrix.cons_val_one, LinearMap.add_apply,
        LinearMap.neg_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        LinearMap.proj_apply, indicatorVec_apply, h3, ↓reduceIte] at hw_bd hsum_le ⊢
      linarith
    exact max_eq_left h2neg
  · have hsub : S ⊆ ({0, 1, 2} : Finset (Fin 4)) := fun x hx ↦ by
      fin_cases x
      · simp only [Fin.zero_eta, Finset.mem_insert, Fin.reduceEq, Finset.mem_singleton, true_or]
      · simp only [Fin.mk_one, Finset.mem_insert, Fin.reduceEq, Finset.mem_singleton, true_or,
          or_true]
      · simp only [Fin.reduceFinMk, Finset.mem_insert, Fin.reduceEq, Finset.mem_singleton, or_true]
      · exact absurd hx h3
    have hmemP : S ∈ ({0, 1, 2} : Finset (Fin 4)).powerset := Finset.mem_powerset.mpr hsub
    have hpow : ({0, 1, 2} : Finset (Fin 4)).powerset =
        {∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} := by decide
    rw [hpow] at hmemP
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmemP
    rcases hmemP with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [fourTwoCounterArr, show (∅ : Finset (Fin 4)) ≠ {0, 1, 2} by decide]
    · simp [fourTwoCounterArr, indicatorVec_apply,
        show ({0} : Finset (Fin 4)) ≠ {0, 1, 2} by decide]; norm_num
    · simp [fourTwoCounterArr, indicatorVec_apply,
        show ({1} : Finset (Fin 4)) ≠ {0, 1, 2} by decide]; norm_num
    · simp [fourTwoCounterArr, indicatorVec_apply,
        show ({2} : Finset (Fin 4)) ≠ {0, 1, 2} by decide]; norm_num
    · simp [fourTwoCounterArr, indicatorVec_apply,
        show ({0, 1} : Finset (Fin 4)) ≠ {0, 1, 2} by decide]
    · simp [fourTwoCounterArr, indicatorVec_apply,
        show ({0, 2} : Finset (Fin 4)) ≠ {0, 1, 2} by decide]; norm_num
    · simp [fourTwoCounterArr, indicatorVec_apply,
        show ({1, 2} : Finset (Fin 4)) ≠ {0, 1, 2} by decide]; norm_num
    · simp [fourTwoCounterArr, indicatorVec_apply]; norm_num

/-- Counterexample refuting verbatim `\label{thm:EL}` (`lines 710–720`): `netFourTwo` is
`fourTwoCounterArr`-conforming (`IsDiscriminantalArrangement 4 2 fourTwoCounterArr`), yet its
set function has `mobiusTransform` equal to `3 ≠ 0` on the circuit `{0, 1, 2}`, so it lies in
neither `unifCircuitSpace 4 2` nor `indepSupportSpace (discriminantalMatroid 4 2)`. -/
theorem setFunOf_netFourTwo_notMem_unifCircuitSpace :
    setFunOf (fun x ↦ netFourTwo.eval x 0) ∉ unifCircuitSpace 4 2 ∧
      mobiusTransform (setFunOf (fun x ↦ netFourTwo.eval x 0))
        ({0, 1, 2} : Finset (Fin 4)) = 3 := by
  have hmob : mobiusTransform (setFunOf (fun x ↦ netFourTwo.eval x 0))
      ({0, 1, 2} : Finset (Fin 4)) = 3 := by
    rw [mobiusTransform_apply, Finset.sum_eq_single ({0, 1, 2} : Finset (Fin 4))]
    · rw [setFunOf_netFourTwo_eq, ite_eq_left rfl]; simp
    · intro T _ hT; rw [setFunOf_netFourTwo_eq, ite_eq_right hT, mul_zero]
    · intro hmem; exact absurd (Finset.mem_powerset.mpr Finset.Subset.rfl) hmem
  refine ⟨fun hmem ↦ ?_, hmob⟩
  have hzero := (mem_unifCircuitSpace_iff 4 2 _).mp hmem {0, 1, 2} (by decide)
  rw [alphaOp_eq_mobiusTransform, hmob] at hzero
  norm_num at hzero

/-- Counterexample refuting verbatim Section 6.4 (`lines 795–797`) for `k = 2`: `netFourTwo` and
the zero network are both `fourTwoCounterArr`-conforming (`A(4, 2)`) and agree on all subsets of
cardinality at most `2`, yet differ on `{0, 1, 2}`. -/
theorem netFourTwo_not_determined_by_card_le_two :
    (∀ T : Finset (Fin 4), #T ≤ 2 →
      setFunOf (fun x ↦ netFourTwo.eval x 0) T =
        setFunOf (fun _ ↦ (0 : ℝ)) T) ∧
      setFunOf (fun x ↦ netFourTwo.eval x 0) ({0, 1, 2} : Finset (Fin 4)) ≠
        setFunOf (fun _ ↦ (0 : ℝ)) ({0, 1, 2} : Finset (Fin 4)) := by
  refine ⟨fun T hT ↦ ?_, ?_⟩
  · have hne : T ≠ {0, 1, 2} := fun h ↦ by rw [h] at hT; revert hT; decide
    rw [setFunOf_netFourTwo_eq, ite_eq_right hne, setFunOf_apply]
  · rw [setFunOf_netFourTwo_eq, ite_eq_left rfl, setFunOf_apply]; norm_num

end FourTwoCounterexample

/-! ### 2. Conforming ReLU and Maxout Networks on `braidThreeArr` -/

section BraidNetworks

/-- Linear form of hyperplane `0` of `braidThreeArr`: `x ↦ x 0 - x 1`. -/
lemma braidThreeArr_eval_zero_fst (x : Fin 3 → ℝ) :
    (braidThreeArr 0).1 x = x 0 - x 1 := by
  have h := (isCentralArrangement_iff braidThreeArr).mp
    isDiscriminantalArrangement_braidThreeArr.1 0
  have he := eval_braidThreeArr_zero x
  rwa [HyperplaneArrangement.eval_def, h, sub_zero] at he

/-- Linear form of hyperplane `1` of `braidThreeArr`: `x ↦ x 0 - x 2`. -/
lemma braidThreeArr_eval_one_fst (x : Fin 3 → ℝ) :
    (braidThreeArr 1).1 x = x 0 - x 2 := by
  have h := (isCentralArrangement_iff braidThreeArr).mp
    isDiscriminantalArrangement_braidThreeArr.1 1
  have he := eval_braidThreeArr_one x
  rwa [HyperplaneArrangement.eval_def, h, sub_zero] at he

/-- Linear form of hyperplane `2` of `braidThreeArr`: `x ↦ x 1 - x 2`. -/
lemma braidThreeArr_eval_two_fst (x : Fin 3 → ℝ) :
    (braidThreeArr 2).1 x = x 1 - x 2 := by
  have h := (isCentralArrangement_iff braidThreeArr).mp
    isDiscriminantalArrangement_braidThreeArr.1 2
  have he := eval_braidThreeArr_two x
  rwa [HyperplaneArrangement.eval_def, h, sub_zero] at he

/-- Each positive-part hyperplane neuron `x ↦ max 0 ((braidThreeArr i).1 x)` is
`braidThreeArr`-compatible. -/
lemma isArrangementCompatible_posPart_braidThreeArr (i : Fin 3) :
    IsArrangementCompatible braidThreeArr (fun x ↦ max 0 ((braidThreeArr i).1 x)) := by
  simpa using isArrangementCompatible_posPart_hyperplane braidThreeArr
    isDiscriminantalArrangement_braidThreeArr.1 i 1 (Or.inl rfl)

/-- Two-hidden-layer `braidThreeArr`-conforming ReLU network computing
`x ↦ max (max 0 (x 0 - x 2)) (max 0 (x 1 - x 2))` (`maxCoordThree x - x 2`). -/
noncomputable def netBraidRelu : ReLUNetwork 3 1 :=
  let p : Fin 3 → (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
    fun i ↦ LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i
  let q : Fin 2 → (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
    fun i ↦ LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i
  let layer0 : ReLUNetwork 3 2 :=
    .affine (LinearMap.pi ![p 0 - p 2, p 1 - p 2]).toContinuousLinearMap.toContinuousAffineMap
  let layer1 : ReLUNetwork 3 2 :=
    .compReLU layer0 (LinearMap.pi ![q 1, q 0 - q 1]).toContinuousLinearMap.toContinuousAffineMap
  .compReLU layer1 (LinearMap.pi ![q 0 + q 1]).toContinuousLinearMap.toContinuousAffineMap

@[simp]
lemma netBraidRelu_eval (x : Fin 3 → ℝ) :
    netBraidRelu.eval x 0 = max (max 0 (x 0 - x 2)) (max 0 (x 1 - x 2)) := by
  have hev : netBraidRelu.eval x 0 =
      max 0 (max 0 (x 1 - x 2)) + max 0 (max 0 (x 0 - x 2) - max 0 (x 1 - x 2)) := rfl
  rw [hev, max_eq_right (le_max_left 0 _)]
  rcases le_total (max 0 (x 0 - x 2)) (max 0 (x 1 - x 2)) with h | h
  · rw [max_eq_left (sub_nonpos.mpr h), add_zero, max_eq_right h]
  · rw [max_eq_right (sub_nonneg.mpr h), max_eq_left h]; ring

/-- `netBraidRelu` is `braidThreeArr`-conforming. -/
theorem isConformingReLUNetwork_netBraidRelu :
    IsConformingReLUNetwork braidThreeArr netBraidRelu := by
  let p : Fin 3 → (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
    fun i ↦ LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i
  let L₀ : (Fin 3 → ℝ) →ᴬ[ℝ] (Fin 2 → ℝ) :=
    (LinearMap.pi ![p 0 - p 2, p 1 - p 2]).toContinuousLinearMap.toContinuousAffineMap
  have hact0 : ∀ i : Fin 2, IsArrangementCompatible braidThreeArr
      (fun x ↦ max 0 ((ReLUNetwork.affine L₀).eval x i)) := fun i ↦ by
    fin_cases i
    · simpa [L₀, p, braidThreeArr_eval_one_fst] using
        isArrangementCompatible_posPart_braidThreeArr 1
    · simpa [L₀, p, braidThreeArr_eval_two_fst] using
        isArrangementCompatible_posPart_braidThreeArr 2
  let q : Fin 2 → (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
    fun i ↦ LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i
  let L₁ : (Fin 2 → ℝ) →ᴬ[ℝ] (Fin 2 → ℝ) :=
    (LinearMap.pi ![q 1, q 0 - q 1]).toContinuousLinearMap.toContinuousAffineMap
  have h1 := isConformingReLUNetwork_of_hidden (prev := .affine L₀)
    (fun j ↦ IsArrangementCompatible.continuousAffineMap braidThreeArr
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j).toContinuousAffineMap.comp
        L₀))
    hact0 L₁
  refine isConformingReLUNetwork_of_hidden (prev := .compReLU (.affine L₀) L₁) h1 (fun i ↦ ?_) _
  fin_cases i
  · simpa [L₀, L₁, p, q, max_eq_right (le_max_left (0 : ℝ) _), braidThreeArr_eval_two_fst] using
      isArrangementCompatible_posPart_braidThreeArr 2
  · simp only [ReLUNetwork.eval_compReLU, ReLUNetwork.eval_affine]
    have hmax_eq : (fun x : Fin 3 → ℝ ↦ max 0 (L₁ (fun k ↦ max 0 (L₀ x k)) 1)) =
        (fun x ↦ maxCoordThree x - x 2 - max 0 (x 1 - x 2)) := by
      ext x
      have hl : L₁ (fun k ↦ max 0 (L₀ x k)) 1 = max 0 (x 0 - x 2) - max 0 (x 1 - x 2) := rfl
      rw [hl]
      have hcoord : max (max 0 (x 0 - x 2)) (max 0 (x 1 - x 2)) = maxCoordThree x - x 2 := by
        rw [maxCoordThree_apply]
        simp only [max_def]
        split_ifs <;> linarith
      rw [← hcoord]
      rcases le_total (max 0 (x 0 - x 2)) (max 0 (x 1 - x 2)) with h | h
      · rw [max_eq_left (sub_nonpos.mpr h), max_eq_right h, sub_self]
      · rw [max_eq_right (sub_nonneg.mpr h), max_eq_left h]
    change IsArrangementCompatible braidThreeArr (fun x ↦ max 0 (L₁ (fun k ↦ max 0 (L₀ x k)) 1))
    rw [hmax_eq]
    have h2 : (fun x : Fin 3 → ℝ ↦ x 2) ∈ arrangementCPWLSubmodule braidThreeArr :=
      (mem_arrangementCPWLSubmodule_iff braidThreeArr _).mpr
        (IsArrangementCompatible.continuousAffineMap braidThreeArr
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).toContinuousAffineMap)
    have h12 : (fun x : Fin 3 → ℝ ↦ max 0 (x 1 - x 2)) ∈
        arrangementCPWLSubmodule braidThreeArr :=
      (mem_arrangementCPWLSubmodule_iff braidThreeArr _).mpr
        (by simpa [braidThreeArr_eval_two_fst] using
          isArrangementCompatible_posPart_braidThreeArr 2)
    exact (mem_arrangementCPWLSubmodule_iff braidThreeArr _).mp
      ((arrangementCPWLSubmodule braidThreeArr).sub_mem
        ((arrangementCPWLSubmodule braidThreeArr).sub_mem
          maxCoordThree_mem_arrangementCPWLSubmodule h2) h12)

/-- One-hidden-layer `braidThreeArr`-conforming maxout network computing `maxCoordThree`. -/
def netBraidMaxout : MaxoutNetwork 3 1 :=
  .compMaxout (.affine (ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).toContinuousAffineMap)
    fun _ r ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) r).toContinuousAffineMap

@[simp]
lemma netBraidMaxout_eval (x : Fin 3 → ℝ) :
    netBraidMaxout.eval x 0 = maxCoordThree x := by
  change (Finset.univ : Finset (Fin 3)).sup' Finset.univ_nonempty (fun r ↦ x r) = maxCoordThree x
  rw [maxCoordThree_apply]
  refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun r _ ↦ ?_) ?_
  · fin_cases r
    · exact le_max_left _ _
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
  · refine max_le (Finset.le_sup' (fun r ↦ x r) (Finset.mem_univ 0))
      (max_le (Finset.le_sup' (fun r ↦ x r) (Finset.mem_univ 1))
        (Finset.le_sup' (fun r ↦ x r) (Finset.mem_univ 2)))

/-- `netBraidMaxout` is `braidThreeArr`-conforming. -/
theorem isConformingMaxoutNetwork_netBraidMaxout :
    IsConformingMaxoutNetwork braidThreeArr netBraidMaxout := by
  refine ⟨fun j ↦ IsArrangementCompatible.continuousAffineMap braidThreeArr
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).toContinuousAffineMap,
    fun j ↦ ?_⟩
  fin_cases j
  have hfun : (fun x ↦ netBraidMaxout.eval x 0) = maxCoordThree := funext netBraidMaxout_eval
  have hmem := (mem_arrangementCPWLSubmodule_iff braidThreeArr maxCoordThree).mp
    maxCoordThree_mem_arrangementCPWLSubmodule
  simpa only [← hfun, netBraidMaxout, MaxoutNetwork.eval_compMaxout] using hmem

end BraidNetworks

end Papers.arxiv_2604_02480

end

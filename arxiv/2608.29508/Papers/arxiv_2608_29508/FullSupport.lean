module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eliseo Sarmiento-Rosales, José Alberto
   Guzmán-Vega, Juan Carlos Jiménez-Cervantes, "Generalized Hamming Weights of AJ-Gorenstein
   One-Point Codes", arXiv:2608.29508 (v1), https://arxiv.org/abs/2608.29508v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_29508.InjectiveDiagram

import TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula

/-!
# Full Supports, Product-Gonality Saturation, and Closure Properties

Formalization of Section 4.4 of `arXiv:2608.29508v1`: full extremizers, the full-support family
`G_X` and full-level set `Φ_X`, characterization of full nongaps via `M_{j, 1} = λ_j` and
`d_1(C_j) = |ι| - λ_j`, product subspaces `<S T>`, product-gonality saturation, and closure of full
supports under complementation, disjoint unions, and pairwise disjoint subset sums.

## Main declarations

* `Papers.arxiv_2608_29508.IsFullExtremizer`, `Papers.arxiv_2608_29508.fullSupportFamily`,
  `Papers.arxiv_2608_29508.fullLevelSet`: full extremizers `div(f) = D_U - |U| Q`, full-support
  sets `G_X`, and full levels `Φ_X`.
* `Papers.arxiv_2608_29508.fullExtremizer_mem_riemannRochSpace_and_zeroSet`,
  `Papers.arxiv_2608_29508.fullLevelSet_subset_weierstrassSemigroup`,
  `Papers.arxiv_2608_29508.mem_fullLevelSet_iff_zeroRowEntry_one`,
  `Papers.arxiv_2608_29508.mem_fullLevelSet_iff_generalizedHammingWeight_one`: basic properties
  of full extremizers, `Φ_X ⊆ H(Q)`, and the equivalences `λ_j ∈ Φ_X ↔ M_{j, 1} = λ_j ↔
  d_1(C_j) = |ι| - λ_j`.
* `Papers.arxiv_2608_29508.productRiemannRochSubspace`,
  `Papers.arxiv_2608_29508.vanishingSet_productRiemannRochSubspace`,
  `Papers.arxiv_2608_29508.finrank_sub_one_le_finrank_productRiemannRochSubspace`,
  `Papers.arxiv_2608_29508.product_gonality_saturation`,
  `Papers.arxiv_2608_29508.full_level_product_lower`,
  `Papers.arxiv_2608_29508.full_level_product_eq`: product Riemann–Roch subspaces and
  product-gonality saturation.
* `Papers.arxiv_2608_29508.empty_mem_fullSupportFamily`,
  `Papers.arxiv_2608_29508.fullSupportFamily_compl`,
  `Papers.arxiv_2608_29508.fullSupportFamily_union_of_disjoint`,
  `Papers.arxiv_2608_29508.sum_mem_fullLevelSet_of_pairwiseDisjoint`,
  `Papers.arxiv_2608_29508.card_sub_sum_mem_fullLevelSet_of_pairwiseDisjoint`: closure of full
  supports and subset sums.

## Source correspondence

* `gHwAJG1pc.tex` (`arXiv:2608.29508v1`, Section 4.4):
  `\label{def:full-support-system}`, `\eqref{eq:product-gonality-lower}`,
  `\eqref{eq:product-gonality-equality}`, `\eqref{eq:full-level-consequence}`,
  `\label{thm:full-support-closure}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_29508

open TauCeti TauCeti.AlgebraicGeometry FunctionField InformationTheory

private lemma linearIndependent_of_comp_subtype {R M ι : Type*} [Semiring R] [AddCommGroup M]
    [Module R M] (p : Submodule R M) {v : ι → p}
    (h : LinearIndependent R (fun i ↦ (v i : M))) : LinearIndependent R v := h.of_comp p.subtype

section FullSupports

variable {k F ι : Type*} [Field k] [Field F] [Algebra k F]

/-- A function `f : F` is a **full extremizer** for `U : Finset ι` if `f ≠ 0` and
`div(f) = D_U - |U| Q`. -/
def IsFullExtremizer (hF : IsFunctionField k F) (Q : Place k F) (P : ι → Place k F)
    (U : Finset ι) (f : F) : Prop := ∃ hf : f ≠ 0,
  Divisor.principal hF (Units.mk0 f hf) = evalSubdivisor P U - (U.card : ℤ) • WeilDivisor.ofPoint Q

/-- Definitional formula for `IsFullExtremizer`. -/
theorem isFullExtremizer_def (hF : IsFunctionField k F) (Q : Place k F) (P : ι → Place k F)
    (U : Finset ι) (f : F) : IsFullExtremizer hF Q P U f = ∃ hf : f ≠ 0,
      Divisor.principal hF (Units.mk0 f hf) =
        evalSubdivisor P U - (U.card : ℤ) • WeilDivisor.ofPoint Q := rfl

/-- The full-support family `G_X = {U : Finset ι | ∃ f : F, IsFullExtremizer hF Q P U f}`. -/
def fullSupportFamily (hF : IsFunctionField k F) (Q : Place k F) (P : ι → Place k F) :
    Set (Finset ι) := {U : Finset ι | ∃ f : F, IsFullExtremizer hF Q P U f}

/-- Definitional formula for `fullSupportFamily`. -/
theorem fullSupportFamily_def (hF : IsFunctionField k F) (Q : Place k F) (P : ι → Place k F) :
    fullSupportFamily hF Q P = {U : Finset ι | ∃ f : F, IsFullExtremizer hF Q P U f} := rfl

/-- Membership characterization for `fullSupportFamily`. -/
@[simp, grind =]
theorem mem_fullSupportFamily_iff (hF : IsFunctionField k F) (Q : Place k F) (P : ι → Place k F)
    (U : Finset ι) :
    U ∈ fullSupportFamily hF Q P ↔ ∃ f : F, IsFullExtremizer hF Q P U f := Iff.rfl

/-- The set of full levels `Φ_X = {|U| | U ∈ G_X} : Set ℕ`. -/
def fullLevelSet (hF : IsFunctionField k F) (Q : Place k F) (P : ι → Place k F) : Set ℕ :=
  Finset.card '' fullSupportFamily hF Q P

/-- Definitional formula for `fullLevelSet`. -/
theorem fullLevelSet_def (hF : IsFunctionField k F) (Q : Place k F) (P : ι → Place k F) :
    fullLevelSet hF Q P = Finset.card '' fullSupportFamily hF Q P := rfl

/-- Membership characterization for `fullLevelSet`. -/
@[simp, grind =]
theorem mem_fullLevelSet_iff (hF : IsFunctionField k F) (Q : Place k F) (P : ι → Place k F)
    (m : ℕ) :
    m ∈ fullLevelSet hF Q P ↔ ∃ U ∈ fullSupportFamily hF Q P, U.card = m := Iff.rfl

private lemma isFullExtremizer_ord_eq {hF : IsFunctionField k F} {Q : Place k F}
    {P : ι → Place k F} {U : Finset ι} {f : F} (hf : IsFullExtremizer hF Q P U f)
    (R : Place k F) :
    R.ord f = (evalSubdivisor P U).coeff R - (U.card : ℤ) * (WeilDivisor.ofPoint Q).coeff R := by
  obtain ⟨hf0, hdiv⟩ := hf
  have hcoeff := congrArg (fun D : Divisor k F ↦ D.coeff R) hdiv
  rwa [Divisor.coeff_principal, Units.val_mk0, WeilDivisor.coeff_sub,
    WeilDivisor.coeff_zsmul] at hcoeff

/-- A full extremizer `f` for `U` belongs to `L(|U| Q)`. -/
theorem IsFullExtremizer.mem_riemannRochSpace {hF : IsFunctionField k F} {Q : Place k F}
    {P : ι → Place k F} {U : Finset ι} {f : F} (hf : IsFullExtremizer hF Q P U f) :
    f ∈ riemannRochSpace (onePointDivisor Q U.card) := by
  rw [mem_riemannRochSpace_iff_neg_le_ord hf.1]; intro R
  have hord := isFullExtremizer_ord_eq hf R
  have heff := WeilDivisor.coeff_nonneg (evalSubdivisor_nonneg P U) R
  rw [onePointDivisor_def, WeilDivisor.coeff_zsmul]; omega

private lemma isFullExtremizer_ord_point {hF : IsFunctionField k F} {Q : Place k F}
    {P : ι → Place k F} (hPQ : ∀ i, P i ≠ Q) {U : Finset ι} {f : F}
    (hf : IsFullExtremizer hF Q P U f) : Q.ord f = -(U.card : ℤ) := by
  rw [isFullExtremizer_ord_eq hf Q, coeff_evalSubdivisor_of_notMem fun i _ ↦ (hPQ i).symm,
    WeilDivisor.coeff_ofPoint_self]; omega

private lemma isFullExtremizer_card_mem_weierstrassSemigroup {hF : IsFunctionField k F}
    {Q : Place k F} {P : ι → Place k F} (hPQ : ∀ i, P i ≠ Q) {U : Finset ι} {f : F}
    (hf : IsFullExtremizer hF Q P U f) : U.card ∈ Q.weierstrassSemigroup := by
  rw [Place.mem_weierstrassSemigroup_iff, Place.isPoleNumber_iff]
  refine ⟨f, hf.1, isFullExtremizer_ord_point hPQ hf, fun R hRQ ↦ ?_⟩
  rw [isFullExtremizer_ord_eq hf R, WeilDivisor.coeff_ofPoint_of_ne hRQ, mul_zero, sub_zero]
  exact WeilDivisor.coeff_nonneg (evalSubdivisor_nonneg P U) R

private lemma isFullExtremizer_zeroSet_eq {hF : IsFunctionField k F} {Q : Place k F}
    {P : ι → Place k F} (hP : ∀ i, (P i).degree = 1) (hPinj : Function.Injective P)
    (hPQ : ∀ i, P i ≠ Q) {U : Finset ι} {f : F} (hf : IsFullExtremizer hF Q P U f) :
    {i : ι | onePointEvalLinearMap Q P hP hPQ U.card ⟨f, hf.mem_riemannRochSpace⟩ i = 0} =
      (U : Set ι) := by
  ext i
  rw [Set.mem_ofPred_eq, Finset.mem_coe, onePointEvalLinearMap_apply,
    (P i).evalAtRational_eq_zero_iff_valuation_lt_one (hP i),
    (P i).valuation_lt_one_iff_ord_pos hf.1, isFullExtremizer_ord_eq hf (P i),
    WeilDivisor.coeff_ofPoint_of_ne (hPQ i), mul_zero, sub_zero]
  by_cases hi : i ∈ U
  · rw [coeff_evalSubdivisor_of_mem hPinj hi]; exact iff_of_true zero_lt_one hi
  · rw [coeff_evalSubdivisor_of_notMem fun j hj h ↦ hi (by rw [← hPinj h.symm]; exact hj)]
    exact iff_of_false (lt_irrefl 0) hi

private lemma exists_line_of_fullExtremizer {hF : IsFunctionField k F}
    {Q : Place k F} {P : ι → Place k F} {hP : ∀ i, (P i).degree = 1}
    (hPinj : Function.Injective P) {hPQ : ∀ i, P i ≠ Q} {U : Finset ι} {f : F}
    (hf : IsFullExtremizer hF Q P U f) {m : ℕ} (hUm : U.card = m) :
    ∃ S : Submodule k (riemannRochSpace (onePointDivisor Q m)),
      Module.finrank k S = 1 ∧ S ≠ ⊥ ∧ vanishingSet Q P hP hPQ S = (U : Set ι) := by
  have _ := finiteDimensional_riemannRochSpace hF (onePointDivisor Q m)
  let u : riemannRochSpace (onePointDivisor Q m) :=
    ⟨f, by simpa [hUm] using hf.mem_riemannRochSpace⟩
  have hu0 : u ≠ 0 := fun h ↦ hf.1 (congrArg Subtype.val h)
  let S := Submodule.span k (Set.range fun _ : Unit ↦ u)
  have hSdim : Module.finrank k S = 1 := by
    rw [show S = Submodule.span k ({u} : Set _) by simp [S, Set.range_const],
      finrank_span_singleton hu0]
  refine ⟨S, hSdim, fun hbot ↦ by rw [hbot, finrank_bot] at hSdim; omega, ?_⟩
  rw [vanishingSet_span_range]; ext i; simp only [Set.mem_ofPred_eq, forall_const]
  rw [← isFullExtremizer_zeroSet_eq hP hPinj hPQ hf]
  simp only [Set.mem_ofPred_eq, onePointEvalLinearMap_apply]; rfl

/-- Basic properties of a full extremizer `f` for a nonempty subset `U`:
`f ∈ L(|U| Q) \ L((|U| - 1) Q)`, its zero set on `ι` is `U`, and `|U| ∈ H(Q)`. -/
theorem fullExtremizer_mem_riemannRochSpace_and_zeroSet (hF : IsFunctionField k F)
    (Q : Place k F) (P : ι → Place k F) (hP : ∀ i, (P i).degree = 1)
    (hPinj : Function.Injective P) (hPQ : ∀ i, P i ≠ Q) {U : Finset ι}
    (hU : U.Nonempty) {f : F} (hf : IsFullExtremizer hF Q P U f) :
    f ∈ riemannRochSpace (onePointDivisor Q U.card) ∧
      f ∉ riemannRochSpace (onePointDivisor Q ((U.card - 1 : ℕ) : ℤ)) ∧
      {i : ι | onePointEvalLinearMap Q P hP hPQ U.card ⟨f, hf.mem_riemannRochSpace⟩ i = 0} =
        (U : Set ι) ∧ U.card ∈ Q.weierstrassSemigroup := by
  refine ⟨hf.mem_riemannRochSpace, fun hmem ↦ ?_, isFullExtremizer_zeroSet_eq hP hPinj hPQ hf,
    isFullExtremizer_card_mem_weierstrassSemigroup hPQ hf⟩
  have hord := (mem_riemannRochSpace_iff_neg_le_ord hf.1).mp hmem Q
  rw [onePointDivisor_def, WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self,
    mul_one, isFullExtremizer_ord_point hPQ hf] at hord
  have hUpos := hU.card_pos; omega

/-- Every full level belongs to the Weierstrass semigroup `H(Q)`. -/
theorem fullLevelSet_subset_weierstrassSemigroup [Fintype ι] {Q : Place k F} {P : ι → Place k F}
    (hAJ : IsAJGorenstein k F Q P) :
    fullLevelSet hAJ.isFunctionField Q P ⊆ Q.weierstrassSemigroup := by
  rintro m ⟨U, ⟨f, hf⟩, rfl⟩; exact isFullExtremizer_card_mem_weierstrassSemigroup hAJ.ne_point hf

/-- Full-level criterion in terms of the first zero-row entry: for `λ_j < |ι|`,
`λ_j ∈ Φ_X ↔ M_{j, 1} = λ_j`. -/
theorem mem_fullLevelSet_iff_zeroRowEntry_one [Fintype ι] {Q : Place k F} {P : ι → Place k F}
    (hAJ : IsAJGorenstein k F Q P) {j : ℕ} (hj : Q.weierstrassNongap j < Fintype.card ι) :
    Q.weierstrassNongap j ∈ fullLevelSet hAJ.isFunctionField Q P ↔
      zeroRowEntry Q P hAJ.degree_eval hAJ.ne_point j 1 = Q.weierstrassNongap j := by
  classical
  have hF := hAJ.isFunctionField
  have _ := finiteDimensional_riemannRochSpace hF (onePointDivisor Q (Q.weierstrassNongap j))
  have hex : ∃ (U : Finset ι) (g : F), ∃ hg : g ≠ 0,
      U.card = zeroRowEntry Q P hAJ.degree_eval hAJ.ne_point j 1 ∧
        g ∈ riemannRochSpace (onePointDivisor Q (Q.weierstrassNongap j) - evalSubdivisor P U) := by
    obtain ⟨T, hTdim, hTvan⟩ := exists_subspace_ncard_vanishingSet_eq_zeroRowEntry hAJ hj
      (by omega : 1 ≤ j + 1)
    obtain ⟨g, hg0⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (by omega : 0 < Module.finrank k T)
    exact ⟨(vanishingSet Q P hAJ.degree_eval hAJ.ne_point T).toFinset, g.1.1,
      fun h ↦ hg0 (Subtype.ext (Subtype.ext h)), by rw [← Set.ncard_eq_toFinset_card' _, hTvan],
      mem_riemannRochSpace_sub_evalSubdivisor_of_vanishingSet hAJ.injective_eval
        (fun i hiU ↦ Set.mem_toFinset.mp hiU) g.2⟩
  constructor
  · rintro ⟨U, ⟨f, hf⟩, hUcard⟩; apply le_antisymm
    · obtain ⟨Z, g, hg1, hZcard, hgD⟩ := hex
      have hD_nonneg : 0 ≤ Divisor.degree
          (onePointDivisor Q (Q.weierstrassNongap j) - evalSubdivisor P Z) := by
        by_contra hneg; push Not at hneg
        exact hg1 (by simpa [riemannRochSpace_eq_bot_of_degree_neg hF hneg] using hgD)
      rw [Divisor.degree_sub, degree_onePointDivisor hAJ.degree_point,
        degree_evalSubdivisor hAJ.degree_eval] at hD_nonneg; omega
    · obtain ⟨S, hSdim, _, hSvan⟩ := exists_line_of_fullExtremizer hAJ.injective_eval hf hUcard
      have hle := ncard_vanishingSet_le_zeroRowEntry hAJ hj S
      rwa [hSdim, hSvan, Set.ncard_coe_finset, hUcard] at hle
  · intro hM; obtain ⟨U, g, hg1, hUcard, hgD⟩ := hex; rw [hM] at hUcard
    let D := onePointDivisor Q (Q.weierstrassNongap j) - evalSubdivisor P U
    have hE_nonneg : 0 ≤ Divisor.principal hF (Units.mk0 g hg1) + D :=
      WeilDivisor.le_iff.mpr fun R ↦ by
        rw [WeilDivisor.coeff_zero, WeilDivisor.coeff_add, Divisor.coeff_principal, Units.val_mk0]
        have hord := (mem_riemannRochSpace_iff_neg_le_ord hg1).mp hgD R
        change -D.coeff R ≤ R.ord g at hord; omega
    have hE_deg : Divisor.degree (Divisor.principal hF (Units.mk0 g hg1) + D) = 0 := by
      rw [Divisor.degree_add, Divisor.degree_principal hF, Divisor.degree_sub,
        degree_onePointDivisor hAJ.degree_point, degree_evalSubdivisor hAJ.degree_eval, hUcard]
      omega
    refine ⟨U, ⟨g, hg1, ?_⟩, hUcard⟩
    rw [eq_neg_of_add_eq_zero_left ((Divisor.degree_eq_zero_iff hF hE_nonneg).mp hE_deg), hUcard]
    simp only [D, onePointDivisor_def, neg_sub]

/-- Full-level criterion in terms of the minimum Hamming distance of `C_j`: for `λ_j < |ι|`,
`λ_j ∈ Φ_X ↔ d_1(C_j) = |ι| - λ_j`. -/
theorem mem_fullLevelSet_iff_generalizedHammingWeight_one [Fintype ι]
    {Q : Place k F} {P : ι → Place k F} (hAJ : IsAJGorenstein k F Q P) {j : ℕ}
    (hj : Q.weierstrassNongap j < Fintype.card ι) :
    Q.weierstrassNongap j ∈ fullLevelSet hAJ.isFunctionField Q P ↔
      generalizedHammingWeight (nongapCode Q P hAJ.degree_eval hAJ.ne_point j) 1 =
        Fintype.card ι - Q.weierstrassNongap j := by
  rw [mem_fullLevelSet_iff_zeroRowEntry_one hAJ hj]
  have hdim : Module.finrank k (nongapCode Q P hAJ.degree_eval hAJ.ne_point j) = j + 1 :=
    finrank_nongapCode_of_lt_card hAJ hj
  have hd := generalizedHammingWeight_nongapCode_eq_card_sub Q P hAJ.degree_eval hAJ.ne_point j 1
    (by omega)
  have hstep := generalizedCoweight_succ_add_one_le
    (nongapCode Q P hAJ.degree_eval hAJ.ne_point j) (s := 0) (by omega)
  rw [generalizedCoweight_zero, zero_add, ← zeroRowEntry_def] at hstep; omega

/-- Product of sections in `L(a Q)` and `L(b Q)` belongs to `L((a + b) Q)`. -/
theorem mul_mem_riemannRochSpace_onePointDivisor_add (Q : Place k F) {a b : ℤ} {f g : F}
    (hf : f ∈ riemannRochSpace (onePointDivisor Q a))
    (hg : g ∈ riemannRochSpace (onePointDivisor Q b)) :
    f * g ∈ riemannRochSpace (onePointDivisor Q (a + b)) := by
  rw [show onePointDivisor Q (a + b) = onePointDivisor Q a + onePointDivisor Q b by
    simp only [onePointDivisor_def, add_smul]]
  exact mul_mem_riemannRochSpace_add hf hg

/-- Multiplicativity of `onePointEvalLinearMap` on products of Riemann–Roch sections. -/
theorem onePointEvalLinearMap_mul (Q : Place k F) (P : ι → Place k F)
    (hP : ∀ i, (P i).degree = 1) (hPQ : ∀ i, P i ≠ Q) {a b : ℤ}
    (f : riemannRochSpace (onePointDivisor Q a))
    (g : riemannRochSpace (onePointDivisor Q b)) (i : ι) :
    onePointEvalLinearMap Q P hP hPQ (a + b)
        ⟨f.1 * g.1, mul_mem_riemannRochSpace_onePointDivisor_add Q f.2 g.2⟩ i =
      onePointEvalLinearMap Q P hP hPQ a f i * onePointEvalLinearMap Q P hP hPQ b g i := by
  rw [onePointEvalLinearMap_apply, onePointEvalLinearMap_apply, onePointEvalLinearMap_apply,
    ← map_mul]; congr 1

/-- The product subspace `<S T> = Span_k {f * g | f ∈ S, g ∈ T}` inside `L((a + b) Q)`. -/
noncomputable def productRiemannRochSubspace (Q : Place k F) {a b : ℤ}
    (S : Submodule k (riemannRochSpace (onePointDivisor Q a)))
    (T : Submodule k (riemannRochSpace (onePointDivisor Q b))) :
    Submodule k (riemannRochSpace (onePointDivisor Q (a + b))) := Submodule.span k
  {h : riemannRochSpace (onePointDivisor Q (a + b)) | ∃ f ∈ S, ∃ g ∈ T, h.1 = f.1 * g.1}

/-- Definitional formula for `productRiemannRochSubspace`. -/
theorem productRiemannRochSubspace_def (Q : Place k F) {a b : ℤ}
    (S : Submodule k (riemannRochSpace (onePointDivisor Q a)))
    (T : Submodule k (riemannRochSpace (onePointDivisor Q b))) :
    productRiemannRochSubspace Q S T = Submodule.span k
      {h : riemannRochSpace (onePointDivisor Q (a + b)) | ∃ f ∈ S, ∃ g ∈ T, h.1 = f.1 * g.1} := rfl

/-- Products of elements `f ∈ S` and `g ∈ T` belong to `productRiemannRochSubspace Q S T`. -/
theorem mul_mem_productRiemannRochSubspace (Q : Place k F) {a b : ℤ}
    {S : Submodule k (riemannRochSpace (onePointDivisor Q a))}
    {T : Submodule k (riemannRochSpace (onePointDivisor Q b))}
    {f : riemannRochSpace (onePointDivisor Q a)} (hf : f ∈ S)
    {g : riemannRochSpace (onePointDivisor Q b)} (hg : g ∈ T) :
    (⟨f.1 * g.1, mul_mem_riemannRochSpace_onePointDivisor_add Q f.2 g.2⟩ :
      riemannRochSpace (onePointDivisor Q (a + b))) ∈ productRiemannRochSubspace Q S T :=
  Submodule.subset_span ⟨f, hf, g, hg, rfl⟩

/-- Vanishing set of a product subspace: `van(<S T>) = van(S) ∪ van(T)`. -/
theorem vanishingSet_productRiemannRochSubspace (Q : Place k F) (P : ι → Place k F)
    (hP : ∀ i, (P i).degree = 1) (hPQ : ∀ i, P i ≠ Q) {a b : ℤ}
    (S : Submodule k (riemannRochSpace (onePointDivisor Q a)))
    (T : Submodule k (riemannRochSpace (onePointDivisor Q b))) :
    vanishingSet Q P hP hPQ (productRiemannRochSubspace Q S T) =
      vanishingSet Q P hP hPQ S ∪ vanishingSet Q P hP hPQ T := by
  ext i; simp only [mem_vanishingSet_iff, Set.mem_union]
  constructor
  · intro hi; by_cases hS : ∀ f ∈ S, onePointEvalLinearMap Q P hP hPQ a f i = 0
    · exact Or.inl hS
    · push Not at hS; obtain ⟨f, hfS, hfne⟩ := hS
      refine Or.inr fun g hgT ↦ ?_
      have hprod := hi _ (mul_mem_productRiemannRochSubspace Q hfS hgT)
      rw [onePointEvalLinearMap_mul] at hprod; exact (mul_eq_zero.mp hprod).resolve_left hfne
  · have hvan : ∀ (f₀ : riemannRochSpace (onePointDivisor Q a))
        (g₀ : riemannRochSpace (onePointDivisor Q b)),
        (onePointEvalLinearMap Q P hP hPQ a f₀ i = 0 ∨
          onePointEvalLinearMap Q P hP hPQ b g₀ i = 0) →
        ∀ u : riemannRochSpace (onePointDivisor Q (a + b)), u.1 = f₀.1 * g₀.1 →
          onePointEvalLinearMap Q P hP hPQ (a + b) u i = 0 := fun f₀ g₀ hfg u hu ↦ by
      have hu_eq : u = ⟨f₀.1 * g₀.1, mul_mem_riemannRochSpace_onePointDivisor_add Q f₀.2 g₀.2⟩ :=
        Subtype.ext hu
      rw [hu_eq, onePointEvalLinearMap_mul]
      rcases hfg with hf | hg
      · rw [hf, zero_mul]
      · rw [hg, mul_zero]
    rintro (hS | hT) h hh
    · exact (Submodule.span_le.mpr (by
        rintro u ⟨f, hfS, g, _, hu⟩; exact hvan f g (Or.inl (hS f hfS)) u hu) :
        productRiemannRochSubspace Q S T ≤
          LinearMap.ker ((LinearMap.proj i).comp (onePointEvalLinearMap Q P hP hPQ (a + b)))) hh
    · exact (Submodule.span_le.mpr (by
        rintro u ⟨f, _, g, hgT, hu⟩; exact hvan f g (Or.inr (hT g hgT)) u hu) :
        productRiemannRochSubspace Q S T ≤
          LinearMap.ker ((LinearMap.proj i).comp (onePointEvalLinearMap Q P hP hPQ (a + b)))) hh

private lemma exists_strictMono_ord_basis_aux (hF : IsFunctionField k F) {Q : Place k F}
    (hQ : Q.degree = 1) {π : F} (hπ0 : π ≠ 0) (hπ : Q.ord π = 1) :
    ∀ (n : ℕ) (c : ℤ) (U : Submodule k F),
      (∀ x ∈ U, x ∈ riemannRochSpace (onePointDivisor Q c)) → Module.finrank k U = n →
      ∃ u : Fin n → F, (∀ r, u r ∈ U) ∧ (∀ r, u r ≠ 0) ∧ StrictMono (fun r ↦ Q.ord (u r))
  | 0, _, _, _, _ => ⟨Fin.elim0, fun r ↦ Fin.elim0 r, fun r ↦ Fin.elim0 r, fun r ↦ Fin.elim0 r⟩
  | n + 1, c, U, hcU, hn => by
    classical
    have _ := finiteDimensional_riemannRochSpace hF (onePointDivisor Q c)
    have _ : FiniteDimensional k U := FiniteDimensional.of_injective (Submodule.inclusion hcU)
      (Submodule.inclusion_injective hcU)
    obtain ⟨x₀, hx₀0⟩ :=
      Module.finrank_pos_iff_exists_ne_zero.mp (by omega : 0 < Module.finrank k U)
    have hx₀_val : (x₀ : F) ≠ 0 := fun h ↦ hx₀0 (Subtype.ext h)
    have hex : ∃ d : ℕ, ∃ x ∈ U, x ≠ 0 ∧ Q.ord x = -c + (d : ℤ) := by
      have hx₀_ord := ((mem_riemannRochSpace_zsmul_ofPoint_iff hx₀_val).mp (hcU x₀ x₀.2)).1
      exact ⟨(Q.ord x₀ + c).toNat, x₀, x₀.2, hx₀_val, by omega⟩
    let d_min := Nat.find hex
    obtain ⟨u₀, hu₀U, hu₀0, hu₀_ord⟩ := Nat.find_spec hex
    let c' : ℤ := c - (d_min : ℤ)
    have hc'_ord : ∀ x ∈ U, x ≠ 0 → -c' ≤ Q.ord x := fun x hxU hx0 ↦ by
      have hx_le := ((mem_riemannRochSpace_zsmul_ofPoint_iff hx0).mp (hcU x hxU)).1
      have hd_ge : d_min ≤ (Q.ord x + c).toNat := by
        by_contra hlt; push Not at hlt; exact Nat.find_min hex hlt ⟨x, hxU, hx0, by omega⟩
      omega
    have hint_c' : ∀ x : U, π ^ c' * x.1 ∈ Q.integers := fun x ↦
      (Q.mul_mem_integers_iff (zpow_ne_zero c' hπ0) (by rw [Q.ord_zpow, hπ, mul_one])).mpr (by
        rcases eq_or_ne x.1 0 with h | h
        · simp [h]
        · rw [Q.valuation_eq_exp_neg_ord h, WithZero.exp_le_exp]
          have hord := hc'_ord x.1 x.2 h; omega)
    have hlead_zero : ∀ x : U,
        Q.evalAtRational hQ ⟨π ^ c' * x.1, hint_c' x⟩ = 0 ↔
          x.1 ∈ riemannRochSpace (onePointDivisor Q (c' - 1)) := fun x ↦ by
      rw [Q.evalAtRational_eq_zero_iff_valuation_lt_one hQ]
      rcases eq_or_ne x.1 0 with hx0 | hx0
      · simp [hx0]
      · rw [Q.valuation_lt_one_iff_ord_pos (mul_ne_zero (zpow_ne_zero c' hπ0) hx0),
          Q.ord_mul (zpow_ne_zero c' hπ0) hx0, Q.ord_zpow, hπ, mul_one,
          onePointDivisor_def (h := c' - 1), mem_riemannRochSpace_zsmul_ofPoint_iff hx0]
        have hx_other := ((mem_riemannRochSpace_zsmul_ofPoint_iff hx0).mp (hcU x.1 x.2)).2
        exact ⟨fun h ↦ ⟨by omega, hx_other⟩, fun ⟨h1, _⟩ ↦ by omega⟩
    let φ : U →ₗ[k] k :=
      { toFun := fun x ↦ Q.evalAtRational hQ ⟨π ^ c' * x.1, hint_c' x⟩
        map_add' := fun x y ↦ by
          convert map_add (Q.evalAtRational hQ) ⟨π ^ c' * x.1, hint_c' x⟩
            ⟨π ^ c' * y.1, hint_c' y⟩ using 2; exact Subtype.ext (mul_add _ _ _)
        map_smul' := fun r x ↦ by
          convert AlgHom.map_smul_of_tower (Q.evalAtRational hQ) r
            ⟨π ^ c' * x.1, hint_c' x⟩ using 2
          exact Subtype.ext (by simp [Algebra.smul_def, mul_left_comm]) }
    have hφ_ne : φ ⟨u₀, hu₀U⟩ ≠ 0 := fun h0 ↦ by
      have hord := ((mem_riemannRochSpace_zsmul_ofPoint_iff hu₀0).mp
        ((hlead_zero ⟨u₀, hu₀U⟩).mp h0)).1; omega
    have hker_dim : Module.finrank k (LinearMap.ker φ) = n := by
      have hrn := φ.finrank_range_add_finrank_ker
      have htop : LinearMap.range φ = ⊤ := Submodule.eq_top_iff'.mpr fun a ↦
        ⟨(a / φ ⟨u₀, hu₀U⟩) • ⟨u₀, hu₀U⟩, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hφ_ne]⟩
      rw [htop, finrank_top, Module.finrank_self, hn] at hrn; omega
    let U' : Submodule k F := (LinearMap.ker φ).map U.subtype
    have hcU' : ∀ x ∈ U', x ∈ riemannRochSpace (onePointDivisor Q (c' - 1)) := by
      rintro _ ⟨z, hz, rfl⟩; exact (hlead_zero z).mp (LinearMap.mem_ker.mp hz)
    obtain ⟨u', hu'_mem, hu'_ne, hu'_mono⟩ := exists_strictMono_ord_basis_aux hF hQ hπ0 hπ n
      (c' - 1) U' hcU' ((Submodule.equivMapOfInjective U.subtype
        Subtype.val_injective _).finrank_eq.symm.trans hker_dim)
    have hu'_memU : ∀ r, u' r ∈ U := fun r ↦ by obtain ⟨z, _, hz⟩ := hu'_mem r; exact hz ▸ z.2
    let u : Fin (n + 1) → F := Fin.cons u₀ u'
    have hu_mono : StrictMono (fun r ↦ Q.ord (u r)) := fun i₁ i₂ ↦ by
      refine Fin.cases ?_ (fun r₁ ↦ ?_) i₁
      · refine Fin.cases (fun hlt ↦ absurd hlt (Fin.not_lt_zero _)) (fun r₂ _ ↦ ?_) i₂
        have hr₂_ord := ((mem_riemannRochSpace_zsmul_ofPoint_iff (hu'_ne r₂)).mp
          (hcU' _ (hu'_mem r₂))).1
        simp only [u, Fin.cons_zero, Fin.cons_succ]; omega
      · refine Fin.cases (fun hlt ↦ absurd hlt (Fin.not_lt_zero _)) (fun r₂ hlt ↦ ?_) i₂
        exact hu'_mono (Fin.succ_lt_succ_iff.mp hlt)
    exact ⟨u, Fin.cases hu₀U hu'_memU, Fin.cases hu₀0 hu'_ne, hu_mono⟩

/-- Lower bound on the dimension of a product subspace: for `Q.degree = 1` and nonzero
subspaces `S ≤ L(a Q)`, `T ≤ L(b Q)`, `dim S + dim T - 1 ≤ dim <S T>`. -/
theorem finrank_sub_one_le_finrank_productRiemannRochSubspace (hF : IsFunctionField k F)
    {Q : Place k F} (hQ : Q.degree = 1)
    {a b : ℤ} {S : Submodule k (riemannRochSpace (onePointDivisor Q a))} (hS : S ≠ ⊥)
    {T : Submodule k (riemannRochSpace (onePointDivisor Q b))} (hT : T ≠ ⊥) :
    Module.finrank k S + Module.finrank k T - 1 ≤
      Module.finrank k (productRiemannRochSubspace Q S T) := by
  have _ := finiteDimensional_riemannRochSpace hF (onePointDivisor Q a)
  have _ := finiteDimensional_riemannRochSpace hF (onePointDivisor Q b)
  have _ := finiteDimensional_riemannRochSpace hF (onePointDivisor Q (a + b))
  obtain ⟨π, hπ⟩ := Q.ord_surjective 1
  have hπ0 : π ≠ 0 := fun h ↦ by simp [h] at hπ
  obtain ⟨s', hs'⟩ := Nat.exists_eq_succ_of_ne_zero (Module.finrank_pos_iff (R := k).mpr
    (Submodule.nontrivial_iff_ne_bot.mpr hS)).ne'
  obtain ⟨t', ht'⟩ := Nat.exists_eq_succ_of_ne_zero (Module.finrank_pos_iff (R := k).mpr
    (Submodule.nontrivial_iff_ne_bot.mpr hT)).ne'
  let inclA := (riemannRochSpace (onePointDivisor Q a)).subtype
  let inclB := (riemannRochSpace (onePointDivisor Q b)).subtype
  obtain ⟨f, hf_mem, hf_ne, hf_mono⟩ := exists_strictMono_ord_basis_aux hF hQ hπ0 hπ
    (s' + 1) a (S.map inclA) (by rintro _ ⟨u, _, rfl⟩; exact u.2)
    (by rw [(Submodule.equivMapOfInjective inclA Subtype.val_injective S).finrank_eq.symm, hs'])
  obtain ⟨g, hg_mem, hg_ne, hg_mono⟩ := exists_strictMono_ord_basis_aux hF hQ hπ0 hπ
    (t' + 1) b (T.map inclB) (by rintro _ ⟨v, _, rfl⟩; exact v.2)
    (by rw [(Submodule.equivMapOfInjective inclB Subtype.val_injective T).finrank_eq.symm, ht'])
  let f' : Fin (s' + 1) → S := fun i ↦ ⟨(hf_mem i).choose, (hf_mem i).choose_spec.1⟩
  let g' : Fin (t' + 1) → T := fun l ↦ ⟨(hg_mem l).choose, (hg_mem l).choose_spec.1⟩
  have hf'_val : ∀ i, (f' i).1.1 = f i := fun i ↦ (hf_mem i).choose_spec.2
  have hg'_val : ∀ l, (g' l).1.1 = g l := fun l ↦ (hg_mem l).choose_spec.2
  let mkP : Fin (s' + 1) → Fin (t' + 1) → productRiemannRochSubspace Q S T := fun i l ↦
    ⟨⟨(f' i).1.1 * (g' l).1.1,
      mul_mem_riemannRochSpace_onePointDivisor_add Q (f' i).1.2 (g' l).1.2⟩,
      mul_mem_productRiemannRochSubspace Q (f' i).2 (g' l).2⟩
  let p : Fin s' ⊕ Fin (t' + 1) → productRiemannRochSubspace Q S T :=
    Sum.elim (fun i ↦ mkP ⟨i.1, Nat.lt_succ_of_lt i.2⟩ 0) (mkP ⟨s', Nat.lt_succ_self s'⟩)
  have hmkP_ne : ∀ i l, (mkP i l).1.1 ≠ 0 := fun i l ↦ by
    dsimp only [mkP]; rw [hf'_val, hg'_val]; exact mul_ne_zero (hf_ne i) (hg_ne l)
  have hmkP_ord : ∀ i l, Q.ord (mkP i l).1.1 = Q.ord (f i) + Q.ord (g l) := fun i l ↦ by
    dsimp only [mkP]; rw [hf'_val, hg'_val]; exact Q.ord_mul (hf_ne i) (hg_ne l)
  have hcross : ∀ (i : Fin s') (l : Fin (t' + 1)),
      Q.ord (p (Sum.inl i)).1.1 ≠ Q.ord (p (Sum.inr l)).1.1 := fun i l heq ↦ by
    dsimp only [p, Sum.elim_inl, Sum.elim_inr] at heq; rw [hmkP_ord, hmkP_ord] at heq
    have hltf : Q.ord (f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) < Q.ord (f ⟨s', Nat.lt_succ_self s'⟩) :=
      hf_mono (by simp [Fin.lt_def])
    have hleg := hg_mono.monotone (Fin.zero_le l); omega
  have hp_inj : Function.Injective (fun x ↦ Q.ord (p x).1.1) := by
    intro x₁ x₂ heq; dsimp only at heq; cases x₁ with
    | inl i₁ => cases x₂ with
      | inl i₂ => dsimp only [p, Sum.elim_inl] at heq; rw [hmkP_ord, hmkP_ord] at heq
                  exact congrArg Sum.inl (Fin.ext (Fin.mk.inj (hf_mono.injective (by omega))))
      | inr l₂ => exact absurd heq (hcross i₁ l₂)
    | inr l₁ => cases x₂ with
      | inl i₂ => exact absurd heq.symm (hcross i₂ l₁)
      | inr l₂ => dsimp only [p, Sum.elim_inr] at heq; rw [hmkP_ord, hmkP_ord] at heq
                  exact congrArg Sum.inr (hg_mono.injective (by omega))
  have hp_li : LinearIndependent k p := linearIndependent_of_comp_subtype _
    (linearIndependent_of_comp_subtype _ (Q.linearIndependent_of_injective_ord
      (Sum.rec (fun i ↦ hmkP_ne _ 0) (hmkP_ne _)) hp_inj))
  have hcard := hp_li.fintype_card_le_finrank
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hcard; omega

/-- **Product-gonality saturation**: for nonzero subspaces `S ≤ L(a Q)` and `T ≤ L(b Q)` with
`a + b = λ_J < |ι|`, `dim <S T> ≥ dim S + dim T - 1`, `van(<S T>) = van(S) ∪ van(T)`,
`|van(S) ∪ van(T)| ≤ M_{J, dim S + dim T - 1}`, and equality holds when
`γ_{dim S + dim T - 2}(F / k) = a + b - |van(S) ∪ van(T)|`. -/
theorem product_gonality_saturation [Fintype ι] {Q : Place k F} {P : ι → Place k F}
    (hAJ : IsAJGorenstein k F Q P) {a b : ℤ}
    {S : Submodule k (riemannRochSpace (onePointDivisor Q a))} (hS : S ≠ ⊥)
    {T : Submodule k (riemannRochSpace (onePointDivisor Q b))} (hT : T ≠ ⊥)
    {J : ℕ} (hab : a + b = Q.weierstrassNongap J) (hJ : Q.weierstrassNongap J < Fintype.card ι) :
    Module.finrank k S + Module.finrank k T - 1 ≤
        Module.finrank k (productRiemannRochSubspace Q S T) ∧
      vanishingSet Q P hAJ.degree_eval hAJ.ne_point (productRiemannRochSubspace Q S T) =
        vanishingSet Q P hAJ.degree_eval hAJ.ne_point S ∪
          vanishingSet Q P hAJ.degree_eval hAJ.ne_point T ∧
      (vanishingSet Q P hAJ.degree_eval hAJ.ne_point S ∪
          vanishingSet Q P hAJ.degree_eval hAJ.ne_point T).ncard ≤
        zeroRowEntry Q P hAJ.degree_eval hAJ.ne_point J
          (Module.finrank k S + Module.finrank k T - 1) ∧
      ((higherGonality k F (Module.finrank k S + Module.finrank k T - 2) : ℤ) =
          a + b - ((vanishingSet Q P hAJ.degree_eval hAJ.ne_point S ∪
            vanishingSet Q P hAJ.degree_eval hAJ.ne_point T).ncard : ℤ) →
        (vanishingSet Q P hAJ.degree_eval hAJ.ne_point S ∪
            vanishingSet Q P hAJ.degree_eval hAJ.ne_point T).ncard =
          zeroRowEntry Q P hAJ.degree_eval hAJ.ne_point J
            (Module.finrank k S + Module.finrank k T - 1)) := by
  have _ := finiteDimensional_riemannRochSpace hAJ.isFunctionField (onePointDivisor Q a)
  have _ := finiteDimensional_riemannRochSpace hAJ.isFunctionField (onePointDivisor Q b)
  have _ := finiteDimensional_riemannRochSpace hAJ.isFunctionField (onePointDivisor Q (a + b))
  have hdim_le := finrank_sub_one_le_finrank_productRiemannRochSubspace
    hAJ.isFunctionField hAJ.degree_point hS hT
  have hvan_eq := vanishingSet_productRiemannRochSubspace Q P hAJ.degree_eval hAJ.ne_point S T
  let ev := onePointEvalLinearMap Q P hAJ.degree_eval hAJ.ne_point (a + b)
  have hinj := onePointEvalLinearMap_injective_of_lt_card hAJ (h := a + b) (by omega)
  let C_prod : LinearCode k ι := (productRiemannRochSubspace Q S T).map ev
  have hC_le : C_prod ≤ nongapCode Q P hAJ.degree_eval hAJ.ne_point J := by
    refine (LinearMap.map_le_range).trans (le_of_eq ?_)
    dsimp only [ev]; rw [hab, range_onePointEvalLinearMap_nongap]
  have hC_dim : Module.finrank k S + Module.finrank k T - 1 ≤ Module.finrank k C_prod := by
    rw [← (Submodule.equivMapOfInjective ev hinj (productRiemannRochSubspace Q S T)).finrank_eq]
    exact hdim_le
  obtain ⟨D, hDC, hDdim⟩ := exists_subcode_finrank_eq C_prod hC_dim
  have hlower : (vanishingSet Q P hAJ.degree_eval hAJ.ne_point S ∪
      vanishingSet Q P hAJ.degree_eval hAJ.ne_point T).ncard ≤
      zeroRowEntry Q P hAJ.degree_eval hAJ.ne_point J
        (Module.finrank k S + Module.finrank k T - 1) := by
    rw [← hvan_eq, vanishingSet_eq_subcodeCosupport_map, zeroRowEntry_def]
    exact (Set.ncard_le_ncard (subcodeCosupport_anti hDC)).trans
      (ncard_subcodeCosupport_le_generalizedCoweight (hDC.trans hC_le) hDdim)
  refine ⟨hdim_le, hvan_eq, hlower, fun hgon ↦ ?_⟩
  have hs_pos : 1 ≤ Module.finrank k S :=
    (Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hS)).nat_succ_le
  have ht_pos : 1 ≤ Module.finrank k T :=
    (Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hT)).nat_succ_le
  have hrJ : Module.finrank k S + Module.finrank k T - 1 ≤ J + 1 := by
    have hD_le_J := Submodule.finrank_mono (hDC.trans hC_le)
    rwa [finrank_nongapCode_of_lt_card hAJ hJ, hDdim] at hD_le_J
  have hupper := higherGonality_sub_one_add_zeroRowEntry_le hAJ hJ (by omega) hrJ
  rw [show Module.finrank k S + Module.finrank k T - 1 - 1 =
    Module.finrank k S + Module.finrank k T - 2 by omega] at hupper; omega

/-- Full-level product lower bound: if `λ_j ∈ Φ_X` and `λ_J = λ_j + λ_k < |ι|`, then
`λ_j ≤ M_{J, k + 1}`. -/
theorem full_level_product_lower [Fintype ι] {Q : Place k F} {P : ι → Place k F}
    (hAJ : IsAJGorenstein k F Q P) {j k_idx J : ℕ}
    (hj : Q.weierstrassNongap j ∈ fullLevelSet hAJ.isFunctionField Q P)
    (hJ_eq : Q.weierstrassNongap J = Q.weierstrassNongap j + Q.weierstrassNongap k_idx)
    (hJ : Q.weierstrassNongap J < Fintype.card ι) :
    Q.weierstrassNongap j ≤ zeroRowEntry Q P hAJ.degree_eval hAJ.ne_point J (k_idx + 1) := by
  have _ := finiteDimensional_riemannRochSpace hAJ.isFunctionField
    (onePointDivisor Q (Q.weierstrassNongap k_idx))
  obtain ⟨U, ⟨f, hf⟩, hUcard⟩ := hj
  obtain ⟨S, hSdim, hSne, hSvan⟩ := exists_line_of_fullExtremizer hAJ.injective_eval hf hUcard
  let T : Submodule k (riemannRochSpace (onePointDivisor Q (Q.weierstrassNongap k_idx))) := ⊤
  have hTdim : Module.finrank k T = k_idx + 1 := by
    rw [finrank_top, ← Divisor.dim_def, onePointDivisor_def]
    exact Q.dim_weierstrassNongap hAJ.isFunctionField hAJ.degree_point k_idx
  have hTne : T ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hTdim; omega
  have hsat := (product_gonality_saturation hAJ hSne hTne
    (by exact_mod_cast hJ_eq.symm : (Q.weierstrassNongap j : ℤ) +
      (Q.weierstrassNongap k_idx : ℤ) = (Q.weierstrassNongap J : ℤ)) hJ).2.2.1
  rw [show Module.finrank k S + Module.finrank k T - 1 = k_idx + 1 by omega] at hsat
  calc
    Q.weierstrassNongap j = (vanishingSet Q P hAJ.degree_eval hAJ.ne_point S).ncard := by
      rw [hSvan, Set.ncard_coe_finset, hUcard]
    _ ≤ _ := (Set.ncard_le_ncard Set.subset_union_left).trans hsat

/-- Full-level product equality: if `λ_j ∈ Φ_X`, `λ_J = λ_j + λ_k < |ι|`, and
`γ_k(F / k) = λ_k`, then `M_{J, k + 1} = λ_j`. -/
theorem full_level_product_eq [Fintype ι] {Q : Place k F} {P : ι → Place k F}
    (hAJ : IsAJGorenstein k F Q P) {j k_idx J : ℕ}
    (hj : Q.weierstrassNongap j ∈ fullLevelSet hAJ.isFunctionField Q P)
    (hJ_eq : Q.weierstrassNongap J = Q.weierstrassNongap j + Q.weierstrassNongap k_idx)
    (hJ : Q.weierstrassNongap J < Fintype.card ι)
    (hgon : higherGonality k F k_idx = Q.weierstrassNongap k_idx) :
    zeroRowEntry Q P hAJ.degree_eval hAJ.ne_point J (k_idx + 1) = Q.weierstrassNongap j := by
  have hlo := full_level_product_lower hAJ hj hJ_eq hJ
  have hk_le_J : k_idx ≤ J :=
    (Q.weierstrassNongap_le_weierstrassNongap_iff hAJ.isFunctionField).mp (by omega)
  have hhi := zeroRowEntry_le_sub_higherGonality hAJ hJ (by omega : 1 ≤ k_idx + 1)
    (by omega : k_idx + 1 ≤ J + 1)
  simp only [Nat.add_sub_cancel, hgon] at hhi; omega

/-- The empty set belongs to `fullSupportFamily`. -/
theorem empty_mem_fullSupportFamily (hF : IsFunctionField k F) (Q : Place k F)
    (P : ι → Place k F) : ∅ ∈ fullSupportFamily hF Q P := by
  refine ⟨1, one_ne_zero, ?_⟩
  rw [show Units.mk0 (1 : F) one_ne_zero = 1 from Units.ext rfl, Divisor.principal_one,
    evalSubdivisor_def, Finset.sum_empty, Finset.card_empty]; simp

/-- Complement closure of `fullSupportFamily`: in an AJ-Gorenstein triple, `U ∈ G_X` implies
`univ \ U ∈ G_X`. -/
theorem fullSupportFamily_compl [Fintype ι] [DecidableEq ι] {Q : Place k F} {P : ι → Place k F}
    (hAJ : IsAJGorenstein k F Q P) {U : Finset ι}
    (hU : U ∈ fullSupportFamily hAJ.isFunctionField Q P) :
    Finset.univ \ U ∈ fullSupportFamily hAJ.isFunctionField Q P := by
  obtain ⟨f_U, hf_U, hdiv_U⟩ := hU; obtain ⟨f_P, hf_P⟩ := hAJ.exists_principal_eq
  refine ⟨(f_P / Units.mk0 f_U hf_U : Fˣ), Units.ne_zero _, ?_⟩
  rw [Units.mk0_val, Divisor.principal_div, hf_P, hdiv_U,
    show ((Finset.univ \ U).card : ℤ) = (Fintype.card ι : ℤ) - (U.card : ℤ) by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
        Nat.cast_sub (Finset.card_le_univ U)],
    sub_smul, ← evalSubdivisor_add_compl P U]; abel

/-- Disjoint-union closure of `fullSupportFamily`: if `U, V ∈ G_X` are disjoint, then
`U ∪ V ∈ G_X`. -/
theorem fullSupportFamily_union_of_disjoint [DecidableEq ι] {hF : IsFunctionField k F}
    {Q : Place k F} {P : ι → Place k F} {U V : Finset ι}
    (hU : U ∈ fullSupportFamily hF Q P) (hV : V ∈ fullSupportFamily hF Q P)
    (hdisj : Disjoint U V) : U ∪ V ∈ fullSupportFamily hF Q P := by
  obtain ⟨f_U, hf_U, hdiv_U⟩ := hU; obtain ⟨f_V, hf_V, hdiv_V⟩ := hV
  refine ⟨(Units.mk0 f_U hf_U * Units.mk0 f_V hf_V : Fˣ), Units.ne_zero _, ?_⟩
  rw [Units.mk0_val, Divisor.principal_mul, hdiv_U, hdiv_V, evalSubdivisor_def,
    evalSubdivisor_def, evalSubdivisor_def, Finset.sum_union hdisj,
    Finset.card_union_of_disjoint hdisj, Nat.cast_add, add_smul]; abel

private lemma biUnion_mem_fullSupportFamily_of_pairwiseDisjoint [DecidableEq ι]
    {hF : IsFunctionField k F} {Q : Place k F} {P : ι → Place k F} {r : ℕ}
    {U : Fin r → Finset ι} (hU : ∀ ν : Fin r, U ν ∈ fullSupportFamily hF Q P)
    (hdisj : Pairwise fun ν₁ ν₂ ↦ Disjoint (U ν₁) (U ν₂)) (I : Finset (Fin r)) :
    I.biUnion U ∈ fullSupportFamily hF Q P := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using empty_mem_fullSupportFamily hF Q P
  | @insert a I ha ih =>
    rw [Finset.biUnion_insert]; refine fullSupportFamily_union_of_disjoint (hU a) ih ?_
    rw [Finset.disjoint_biUnion_right]; exact fun b hb ↦ hdisj (fun h ↦ ha (h ▸ hb))

/-- Subset-sum closure of `fullLevelSet`: for pairwise disjoint `U_0, ..., U_{r - 1} ∈ G_X` and
any `I ⊆ Fin r`, `∑ ν ∈ I, |U_ν| ∈ Φ_X`. -/
theorem sum_mem_fullLevelSet_of_pairwiseDisjoint [Fintype ι] {Q : Place k F}
    {P : ι → Place k F} (hAJ : IsAJGorenstein k F Q P) {r : ℕ} {U : Fin r → Finset ι}
    (hU : ∀ ν : Fin r, U ν ∈ fullSupportFamily hAJ.isFunctionField Q P)
    (hdisj : Pairwise fun ν₁ ν₂ ↦ Disjoint (U ν₁) (U ν₂)) (I : Finset (Fin r)) :
    ∑ ν ∈ I, (U ν).card ∈ fullLevelSet hAJ.isFunctionField Q P := by
  classical
  exact ⟨I.biUnion U, biUnion_mem_fullSupportFamily_of_pairwiseDisjoint hU hdisj I,
    Finset.card_biUnion fun a _ b _ hab ↦ hdisj hab⟩

/-- Complementary subset-sum closure of `fullLevelSet`: for pairwise disjoint
`U_0, ..., U_{r - 1} ∈ G_X` and any `I ⊆ Fin r`, `|ι| - ∑ ν ∈ I, |U_ν| ∈ Φ_X`. -/
theorem card_sub_sum_mem_fullLevelSet_of_pairwiseDisjoint [Fintype ι]
    {Q : Place k F} {P : ι → Place k F} (hAJ : IsAJGorenstein k F Q P) {r : ℕ}
    {U : Fin r → Finset ι} (hU : ∀ ν : Fin r, U ν ∈ fullSupportFamily hAJ.isFunctionField Q P)
    (hdisj : Pairwise fun ν₁ ν₂ ↦ Disjoint (U ν₁) (U ν₂)) (I : Finset (Fin r)) :
    Fintype.card ι - ∑ ν ∈ I, (U ν).card ∈ fullLevelSet hAJ.isFunctionField Q P := by
  classical
  refine ⟨Finset.univ \ I.biUnion U,
    fullSupportFamily_compl hAJ (biUnion_mem_fullSupportFamily_of_pairwiseDisjoint hU hdisj I), ?_⟩
  rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
    Finset.card_biUnion fun a _ b _ hab ↦ hdisj hab]

end FullSupports

end Papers.arxiv_2608_29508

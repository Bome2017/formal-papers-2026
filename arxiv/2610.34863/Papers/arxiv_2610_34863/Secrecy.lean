module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manasa Suresh B P, Vinayak Ramkumar, Myna
   Vajha, "Constructions of Secure Convertible Codes", arXiv:2610.34863 (v1),
   https://arxiv.org/abs/2610.34863v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_34863.Defs

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Necessary and Sufficient Conditions for Secrecy (Section 2)

This module proves the secrecy characterizations and nested-matrix results of Section 2 of
*Constructions of Secure Convertible Codes* (`arXiv:2610.34863v1`):

* `mutualInfoRV_encodeProj_eq_zero_iff_rank_eq` and
  `condEntropyRVReal_encodeProj_eq_shannon_iff_rank_eq`: exact linear-algebraic characterization
  of zero mutual information and full conditional entropy for linear code encodings
  $C_{\mathcal{B}} = S G_s(:, \mathcal{B}) + K G_\kappa(:, \mathcal{B})$.
* **Lemma 1** (`lem_secrecycondition` / `isSecureGeneratorSplit_iff_rank_eq`,
  `ITW_full_version.tex:337-355`): an $[n, k]$ linear code with generator matrix
  $G = [G_s^\top ~ G_\kappa^\top]^\top$ is $(\ell, \hat{k})$-secure iff
  $\mathrm{rank}(G_\kappa(:, \mathcal{B})) = |\mathcal{B}|$ for every $\mathcal{B} \subseteq [n]$
  with $|\mathcal{B}| \le \ell$ and $\mathrm{rank}(G(:, \mathcal{B})) = |\mathcal{B}|$.
* **Corollary 1** (`cor_nestedcode` / `isSecureLinearCode_iff_exists_isNestedMatrix`,
  `ITW_full_version.tex:366-371`): an $[n, k]$ MDS code $\mathcal{C}$ is $(\ell, k - \ell)$-secure
  iff it admits an $[n, k]$ $\ell$-nested generator matrix.
* **Example 1** (`example1_precoder_isNestedMatrix`, `example1_baseCode_isMDS`,
  `example1_codeword_eq`, `example1_not_secure`, `ITW_full_version.tex:454-468`): a $[2, 2]$
  $1$-nested precoder composed with a $[3, 2]$ MDS generator over $\mathbb{F}_2$ yields
  $[s + \kappa, \kappa, s]$ and fails $1$-secrecy.
-/

public section

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory InformationTheory

namespace Papers.arxiv_2610_34863

/-! ### 1. Probability-to-Rank Bridge for Linear Encodings -/

section SecrecyBridge

variable {F ι : Type*} [Field F] [Fintype F] [MeasurableSpace F] [DiscreteMeasurableSpace F]

private lemma indepFun_iff_singleton_of_discrete {Ω α β : Type*} [MeasurableSpace Ω]
    [Finite α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [Finite β] [MeasurableSpace β] [DiscreteMeasurableSpace β]
    {P : Measure Ω} {U : Ω → α} {V : Ω → β}
    (hU : Measurable U) (hV : Measurable V) :
    U ⟂ᵢ[P] V ↔ ∀ (a : α) (b : β),
      P (U ⁻¹' {a} ∩ V ⁻¹' {b}) = P (U ⁻¹' {a}) * P (V ⁻¹' {b}) := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  constructor
  · intro h a b
    exact h {a} {b} (measurableSet_singleton a) (measurableSet_singleton b)
  · intro h s t _ _
    let fs : Finset α := (Set.toFinite s).toFinset
    let ft : Finset β := (Set.toFinite t).toFinset
    have hpre_s : U ⁻¹' s = ⋃ a ∈ fs, U ⁻¹' {a} := by
      ext ω; simp [fs]
    have hpre_t : V ⁻¹' t = ⋃ b ∈ ft, V ⁻¹' {b} := by
      ext ω; simp [ft]
    have hdisj_s : Set.PairwiseDisjoint (fs : Set α) (fun a ↦ U ⁻¹' {a}) :=
      fun a₁ _ a₂ _ hne ↦ Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne (h₁.symm.trans h₂)
    have hdisj_t : Set.PairwiseDisjoint (ft : Set β) (fun b ↦ V ⁻¹' {b}) :=
      fun b₁ _ b₂ _ hne ↦ Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne (h₁.symm.trans h₂)
    have hPs : P (U ⁻¹' s) = ∑ a ∈ fs, P (U ⁻¹' {a}) := by
      rw [hpre_s, measure_biUnion_finset hdisj_s fun a _ ↦ hU (measurableSet_singleton a)]
    have hPt : P (V ⁻¹' t) = ∑ b ∈ ft, P (V ⁻¹' {b}) := by
      rw [hpre_t, measure_biUnion_finset hdisj_t fun b _ ↦ hV (measurableSet_singleton b)]
    have hPint : P (U ⁻¹' s ∩ V ⁻¹' t) =
        ∑ a ∈ fs, ∑ b ∈ ft, P (U ⁻¹' {a} ∩ V ⁻¹' {b}) := by
      rw [hpre_s, hpre_t, Set.iUnion₂_inter]
      rw [measure_biUnion_finset]
      · refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Set.inter_iUnion₂, measure_biUnion_finset]
        · exact fun b₁ _ b₂ _ hne ↦
            Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne (h₁.2.symm.trans h₂.2)
        · exact fun b _ ↦ (hU (measurableSet_singleton a)).inter (hV (measurableSet_singleton b))
      · exact fun a₁ _ a₂ _ hne ↦
          Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne (h₁.1.symm.trans h₂.1)
      · exact fun a _ ↦ (hU (measurableSet_singleton a)).inter
          (hpre_t ▸ hV MeasurableSet.of_discrete)
    rw [hPint, hPs, hPt, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ h a b

private lemma measure_uniformMsgKeyMeasure_eq_card_div {kS kK : ℕ}
    (E : Set ((Fin kS → F) × (Fin kK → F))) :
    uniformMsgKeyMeasure F kS kK E =
      ((Set.toFinite E).toFinset.card : ENNReal) *
        (Fintype.card ((Fin kS → F) × (Fin kK → F)) : ENNReal)⁻¹ := by
  have hE : E = ⋃ ω ∈ (Set.toFinite E).toFinset, ({ω} : Set _) := by
    ext ω; simp
  conv_lhs => rw [hE]
  rw [measure_biUnion_finset
    (fun a _ b _ hne ↦ Set.disjoint_singleton.mpr hne)
    (fun a _ ↦ measurableSet_singleton a)]
  simp [Finset.sum_const, nsmul_eq_mul]

omit [MeasurableSpace F] [DiscreteMeasurableSpace F] in
private lemma card_fiber_linearMap_of_mem_range {kK : ℕ} {β : Type*} [Fintype β]
    [DecidableEq F] (φ : (Fin kK → F) →ₗ[F] (β → F)) {y : β → F} (hy : y ∈ LinearMap.range φ) :
    (Finset.univ.filter fun κ : Fin kK → F ↦ φ κ = y).card =
      Nat.card (LinearMap.ker φ) := by
  classical
  rcases hy with ⟨κ₀, rfl⟩
  let e : (LinearMap.ker φ) ≃ {κ : Fin kK → F // φ κ = φ κ₀} :=
    { toFun := fun z ↦ ⟨κ₀ + z.1, by simp [map_add]⟩
      invFun := fun κ ↦ ⟨κ.1 - κ₀, by simp [map_sub, κ.2]⟩
      left_inv := fun z ↦ by ext i; simp
      right_inv := fun κ ↦ by ext i; simp }
  rw [Nat.card_eq_fintype_card, Fintype.card_congr e, ← Fintype.card_coe]
  refine Fintype.card_congr
    { toFun := fun κ ↦ ⟨κ.1, (Finset.mem_filter.mp κ.2).2⟩
      invFun := fun κ ↦ ⟨κ.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, κ.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Exact subspace characterization of zero mutual information for a projected linear encoding:
`I(S; C_B) = 0` iff the row space of `G_s(:, B)` is contained in the row space of `G_κ(:, B)`. -/
theorem mutualInfoRV_encodeProj_eq_zero_iff_generatedBy_le {kS kK : ℕ}
    (G_s : Matrix (Fin kS) ι F) (G_κ : Matrix (Fin kK) ι F) (B : Finset ι) :
    mutualInfoRV Prod.fst (encodeProj G_s G_κ B) (uniformMsgKeyMeasure F kS kK) = 0 ↔
      (G_s.submatrix id (Subtype.val : B → ι)).generatedBy ≤
        (G_κ.submatrix id (Subtype.val : B → ι)).generatedBy := by
  classical
  let P := uniformMsgKeyMeasure F kS kK
  let G_sB : Matrix (Fin kS) B F := G_s.submatrix id (Subtype.val : B → ι)
  let G_κB : Matrix (Fin kK) B F := G_κ.submatrix id (Subtype.val : B → ι)
  let φ : (Fin kK → F) →ₗ[F] (B → F) := G_κB.vecMulLinear
  have hproj : ∀ ω : (Fin kS → F) × (Fin kK → F),
      encodeProj G_s G_κ B ω = ω.1 ᵥ* G_sB + φ ω.2 := fun ω ↦ by
    ext j
    simp [encodeProj_apply, encodeVec_apply, G_sB, G_κB, φ, Matrix.vecMul, dotProduct]
  rw [mutualInfoRV_eq_zero_iff_indepFun measurable_fst.aemeasurable
    Measurable.of_discrete.aemeasurable,
    indepFun_iff_singleton_of_discrete measurable_fst Measurable.of_discrete]
  have hS_ne : (Fintype.card (Fin kS → F) : ENNReal) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hK_ne : (Fintype.card (Fin kK → F) : ENNReal) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hcard_prod : Fintype.card ((Fin kS → F) × (Fin kK → F)) =
      Fintype.card (Fin kS → F) * Fintype.card (Fin kK → F) := Fintype.card_prod _ _
  have hP_fst : ∀ s : Fin kS → F,
      P (Prod.fst ⁻¹' {s}) = (Fintype.card (Fin kS → F) : ENNReal)⁻¹ := fun s ↦ by
    rw [measure_uniformMsgKeyMeasure_eq_card_div]
    have hcard : (Set.toFinite (Prod.fst ⁻¹' ({s} : Set (Fin kS → F)) :
        Set ((Fin kS → F) × (Fin kK → F)))).toFinset.card = Fintype.card (Fin kK → F) := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun x ↦ x.1.2
          invFun := fun κ ↦ ⟨(s, κ), by simp⟩
          left_inv := fun ⟨⟨s', κ⟩, hx⟩ ↦ by
            have hs' : s' = s := by simpa using hx
            subst hs'; rfl
          right_inv := fun _ ↦ rfl }
    rw [hcard, hcard_prod, Nat.cast_mul, ENNReal.mul_inv (Or.inl hS_ne) (Or.inl (by simp)),
      mul_comm ((Fintype.card (Fin kS → F) : ENNReal)⁻¹), ← mul_assoc,
      ENNReal.mul_inv_cancel hK_ne (by simp), one_mul]
  constructor
  · intro hindep
    rw [Matrix.generatedBy_def, LinearMap.range_le_iff_comap, eq_top_iff]
    intro s _
    have h0_pos : 0 < P (Prod.fst ⁻¹' {0} ∩ encodeProj G_s G_κ B ⁻¹' {0}) := by
      have hmem : ((0 : Fin kS → F), (0 : Fin kK → F)) ∈
          Prod.fst ⁻¹' {0} ∩ encodeProj G_s G_κ B ⁻¹' {0} := by
        simp [hproj]
      have hsing : P {((0 : Fin kS → F), (0 : Fin kK → F))} ≤
          P (Prod.fst ⁻¹' {0} ∩ encodeProj G_s G_κ B ⁻¹' {0}) :=
        measure_mono (Set.singleton_subset_iff.mpr hmem)
      have hpos_sing : (0 : ENNReal) < P {((0 : Fin kS → F), (0 : Fin kK → F))} := by
        rw [uniformMsgKeyMeasure_singleton]
        exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
      exact hpos_sing.trans_le hsing
    have hV0_pos : 0 < P (encodeProj G_s G_κ B ⁻¹' {0}) := by
      have hle : P (Prod.fst ⁻¹' {0} ∩ encodeProj G_s G_κ B ⁻¹' {0}) ≤
          P (encodeProj G_s G_κ B ⁻¹' {0}) := measure_mono Set.inter_subset_right
      exact h0_pos.trans_le hle
    have hPs_pos : 0 < P (Prod.fst ⁻¹' {s}) := by
      rw [hP_fst s]
      exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
    have h_inter_pos : 0 < P (Prod.fst ⁻¹' {s} ∩ encodeProj G_s G_κ B ⁻¹' {0}) := by
      rw [hindep s 0]
      exact ENNReal.mul_pos hPs_pos.ne' hV0_pos.ne'
    have h_nonempty : (Prod.fst ⁻¹' {s} ∩ encodeProj G_s G_κ B ⁻¹' {0}).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, measure_empty] at h_inter_pos
      exact lt_irrefl 0 h_inter_pos
    rcases h_nonempty with ⟨⟨s', κ⟩, hs', hcode⟩
    have hs_eq : s' = s := by simpa using hs'
    rcases hs_eq with rfl
    have hsum0 : s' ᵥ* G_sB + φ κ = 0 := by simpa [hproj] using hcode
    change s' ᵥ* G_sB ∈ G_κB.generatedBy
    rw [Matrix.generatedBy_def]
    refine ⟨-κ, ?_⟩
    change φ (-κ) = s' ᵥ* G_sB
    rw [map_neg]
    exact neg_eq_iff_add_eq_zero.mpr (add_comm (s' ᵥ* G_sB) (φ κ) ▸ hsum0)
  · intro hle s u
    have hfib : ∀ s' : Fin kS → F,
        P (Prod.fst ⁻¹' {s'} ∩ encodeProj G_s G_κ B ⁻¹' {u}) =
          if u ∈ LinearMap.range φ then
            (Nat.card (LinearMap.ker φ) : ENNReal) *
              (Fintype.card ((Fin kS → F) × (Fin kK → F)) : ENNReal)⁻¹
          else 0 := fun s' ↦ by
      have hs'_mem : s' ᵥ* G_sB ∈ LinearMap.range φ := by
        rw [← Matrix.generatedBy_def]
        exact hle (Matrix.mem_generatedBy_iff.mpr ⟨s', rfl⟩)
      have hsub_iff : u - s' ᵥ* G_sB ∈ LinearMap.range φ ↔ u ∈ LinearMap.range φ :=
        ⟨fun h ↦ by simpa using (LinearMap.range φ).add_mem h hs'_mem,
          fun h ↦ (LinearMap.range φ).sub_mem h hs'_mem⟩
      rw [measure_uniformMsgKeyMeasure_eq_card_div]
      by_cases hu : u ∈ LinearMap.range φ
      · simp only [hu, ite_true]
        congr 1
        have hcard :
            (Set.toFinite (Prod.fst ⁻¹' ({s'} : Set _) ∩
              encodeProj G_s G_κ B ⁻¹' ({u} : Set _))).toFinset.card =
              (Finset.univ.filter fun κ : Fin kK → F ↦ φ κ = u - s' ᵥ* G_sB).card := by
          rw [← Fintype.card_coe, ← Fintype.card_coe]
          refine Fintype.card_congr
            { toFun := fun x ↦ ⟨x.1.2, by
                have hx := (Set.Finite.mem_toFinset _).mp x.2
                have hs1 : x.1.1 = s' := hx.1
                have hu1 : s' ᵥ* G_sB + φ x.1.2 = u := by
                  simpa [hproj, hs1] using hx.2
                exact Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, eq_sub_of_add_eq' hu1⟩⟩
              invFun := fun κ ↦ ⟨(s', κ.1), by
                rw [Set.Finite.mem_toFinset]
                refine ⟨rfl, ?_⟩
                have hκ := (Finset.mem_filter.mp κ.2).2
                change encodeProj G_s G_κ B (s', κ.1) = u
                rw [hproj, hκ, add_sub_cancel]⟩
              left_inv := fun ⟨⟨s'', κ⟩, hx⟩ ↦ by
                have hs1 : s'' = s' := ((Set.Finite.mem_toFinset _).mp hx).1
                subst hs1; rfl
              right_inv := fun _ ↦ rfl }
        rw [hcard, card_fiber_linearMap_of_mem_range φ (hsub_iff.mpr hu)]
      · simp only [hu, ite_false]
        have hempty : (Set.toFinite (Prod.fst ⁻¹' ({s'} : Set _) ∩
            encodeProj G_s G_κ B ⁻¹' ({u} : Set _))).toFinset = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          rintro ⟨s'', κ⟩ hx
          have hx' := (Set.Finite.mem_toFinset _).mp hx
          have hs1 : s'' = s' := hx'.1
          have hu1 : s' ᵥ* G_sB + φ κ = u := by simpa [hproj, hs1] using hx'.2
          exact hu (hsub_iff.mp ⟨κ, eq_sub_of_add_eq' hu1⟩)
        rw [hempty, Finset.card_empty]
        simp
    have hP_snd : P (encodeProj G_s G_κ B ⁻¹' {u}) =
        (Fintype.card (Fin kS → F) : ENNReal) *
          P (Prod.fst ⁻¹' {s} ∩ encodeProj G_s G_κ B ⁻¹' {u}) := by
      have hunion : encodeProj G_s G_κ B ⁻¹' ({u} : Set (B → F)) =
          ⋃ s' ∈ (Finset.univ : Finset (Fin kS → F)),
            (Prod.fst ⁻¹' {s'} ∩ encodeProj G_s G_κ B ⁻¹' {u}) := by
        ext ω; simp
      have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin kS → F)) : Set (Fin kS → F))
          (fun s' ↦ Prod.fst ⁻¹' ({s'} : Set (Fin kS → F)) ∩
            encodeProj G_s G_κ B ⁻¹' {u}) := fun a _ b _ hne ↦
        Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne (h₁.1.symm.trans h₂.1)
      conv_lhs => rw [hunion]
      rw [measure_biUnion_finset hdisj
        (fun a _ ↦ (measurable_fst (measurableSet_singleton a)).inter
          (Measurable.of_discrete (measurableSet_singleton u)))]
      have hconst : ∀ s' ∈ (Finset.univ : Finset (Fin kS → F)),
          P (Prod.fst ⁻¹' {s'} ∩ encodeProj G_s G_κ B ⁻¹' {u}) =
            P (Prod.fst ⁻¹' {s} ∩ encodeProj G_s G_κ B ⁻¹' {u}) := fun s' _ ↦ by
        rw [hfib s', hfib s]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hP_fst s, hP_snd, ← mul_assoc, ENNReal.inv_mul_cancel hS_ne (by simp), one_mul]

end SecrecyBridge

section LinearAlgebraHelpers

variable {F ι : Type*} [Field F]

/-- Subspace inclusion `G_s(:, B).generatedBy ≤ G_κ(:, B).generatedBy` is equivalent to equality
of matrix ranks `rank(G(:, B)) = rank(G_κ(:, B))`. -/
theorem generatedBy_submatrix_le_iff_rank_eq {kS kK : ℕ}
    (G_s : Matrix (Fin kS) ι F) (G_κ : Matrix (Fin kK) ι F) (B : Finset ι) :
    (G_s.submatrix id (Subtype.val : B → ι)).generatedBy ≤
        (G_κ.submatrix id (Subtype.val : B → ι)).generatedBy ↔
      ((Matrix.fromRows G_s G_κ).submatrix id (Subtype.val : B → ι)).rank =
        (G_κ.submatrix id (Subtype.val : B → ι)).rank := by
  let G_sB : Matrix (Fin kS) B F := G_s.submatrix id (Subtype.val : B → ι)
  let G_κB : Matrix (Fin kK) B F := G_κ.submatrix id (Subtype.val : B → ι)
  let G_B : Matrix (Fin kS ⊕ Fin kK) B F :=
    (Matrix.fromRows G_s G_κ).submatrix id (Subtype.val : B → ι)
  have hsup : G_B.generatedBy = G_sB.generatedBy ⊔ G_κB.generatedBy := by
    apply le_antisymm
    · rw [Matrix.generatedBy_le_iff]
      rintro (i | j)
      · exact Submodule.mem_sup_left (Matrix.row_mem_generatedBy G_sB i)
      · exact Submodule.mem_sup_right (Matrix.row_mem_generatedBy G_κB j)
    · refine sup_le ?_ ?_
      · rw [Matrix.generatedBy_le_iff]
        intro i
        exact Matrix.row_mem_generatedBy G_B (Sum.inl i)
      · rw [Matrix.generatedBy_le_iff]
        intro j
        exact Matrix.row_mem_generatedBy G_B (Sum.inr j)
  have hκ_le : G_κB.generatedBy ≤ G_B.generatedBy := by
    rw [hsup]; exact le_sup_right
  have hrank_G : Module.finrank F G_B.generatedBy = G_B.rank := Matrix.finrank_generatedBy G_B
  have hrank_κ : Module.finrank F G_κB.generatedBy = G_κB.rank := Matrix.finrank_generatedBy G_κB
  constructor
  · intro hle
    have heq : G_B.generatedBy = G_κB.generatedBy := by
      rw [hsup, sup_eq_right.mpr hle]
    rw [← hrank_G, ← hrank_κ, heq]
  · intro hrank
    have heq : G_κB.generatedBy = G_B.generatedBy :=
      Submodule.eq_of_le_of_finrank_eq hκ_le (by rw [hrank_κ, hrank_G, hrank])
    change G_sB.generatedBy ≤ G_κB.generatedBy
    rw [heq, hsup]
    exact le_sup_left

private lemma exists_subset_full_rank_eq {α : Type*} [Finite α]
    (G : Matrix α ι F) (B : Finset ι) :
    ∃ B' : Finset ι, B' ⊆ B ∧
      B'.card = (G.submatrix id (Subtype.val : B → ι)).rank ∧
      (G.submatrix id (Subtype.val : B' → ι)).rank = B'.card := by
  classical
  have := Fintype.ofFinite α
  let GB : Matrix α B F := G.submatrix id (Subtype.val : B → ι)
  let V : Submodule F (α → F) := Submodule.span F (Set.range GB.col)
  have hdimV : Module.finrank F V = GB.rank := by
    rw [Matrix.rank_eq_finrank_span_cols]
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent F (Set.range GB.col)
  have hfin_s : s.Finite := (Set.finite_range GB.col).subset hs_sub
  have hchoose : ∀ v ∈ s, ∃ j : B, GB.col j = v := fun v hv ↦ hs_sub hv
  choose f hf using fun v : hfin_s.toFinset ↦ hchoose v.1 (hfin_s.mem_toFinset.mp v.2)
  let B' : Finset ι := Finset.univ.image (fun v : hfin_s.toFinset ↦ (f v).1)
  have hB'_sub : B' ⊆ B := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨v, -, rfl⟩
    exact (f v).2
  have hf_inj : Function.Injective (fun v : hfin_s.toFinset ↦ (f v).1) := by
    intro v₁ v₂ h12
    have hfv : f v₁ = f v₂ := Subtype.ext h12
    have hv : (v₁ : α → F) = (v₂ : α → F) := by
      rw [← hf v₁, ← hf v₂, hfv]
    exact Subtype.ext hv
  have hcard_B' : B'.card = hfin_s.toFinset.card := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_coe]
  have hcard_s : hfin_s.toFinset.card = GB.rank := by
    let _ : Fintype s := hfin_s.fintype
    have hspan_V : Submodule.span F s = V := hs_span
    have h1 := finrank_span_eq_card hs_li
    rw [Subtype.range_coe, hspan_V, hdimV] at h1
    rw [← Fintype.card_coe]
    have heq : Fintype.card hfin_s.toFinset = Fintype.card s :=
      Fintype.card_congr
        { toFun := fun v ↦ ⟨v.1, hfin_s.mem_toFinset.mp v.2⟩
          invFun := fun v ↦ ⟨v.1, hfin_s.mem_toFinset.mpr v.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [heq]
    exact h1.symm
  have hB'_card_eq : B'.card = GB.rank := hcard_B'.trans hcard_s
  let GB' : Matrix α B' F := G.submatrix id (Subtype.val : B' → ι)
  have hrange_eq : Set.range GB'.col = s := by
    ext w
    constructor
    · rintro ⟨⟨x, hx⟩, rfl⟩
      rcases Finset.mem_image.mp hx with ⟨v, -, rfl⟩
      have hcol : GB'.col ⟨(f v).1, hx⟩ = GB.col (f v) := rfl
      rw [hcol, hf v]
      exact hfin_s.mem_toFinset.mp v.2
    · intro hw
      let v : hfin_s.toFinset := ⟨w, hfin_s.mem_toFinset.mpr hw⟩
      have hmem : (f v).1 ∈ B' := Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩
      refine ⟨⟨(f v).1, hmem⟩, ?_⟩
      change GB.col (f v) = w
      exact hf v
  have hrank_B' : GB'.rank = B'.card := by
    rw [Matrix.rank_eq_finrank_span_cols, hrange_eq, hs_span, hdimV, hB'_card_eq]
  exact ⟨B', hB'_sub, hB'_card_eq, hrank_B'⟩

private lemma rank_submatrix_mono {α : Type*} [Finite α] (G : Matrix α ι F)
    {B₁ B₂ : Finset ι} (h : B₁ ⊆ B₂) :
    (G.submatrix id (Subtype.val : B₁ → ι)).rank ≤
      (G.submatrix id (Subtype.val : B₂ → ι)).rank := by
  have := Fintype.ofFinite α
  rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols]
  refine Submodule.finrank_mono (Submodule.span_mono ?_)
  rintro _ ⟨⟨x, hx⟩, rfl⟩
  exact ⟨⟨x, h hx⟩, rfl⟩

private lemma rank_submatrix_fromRows_ge {α β : Type*} [Finite α] [Finite β]
    (G_s : Matrix α ι F) (G_κ : Matrix β ι F) (B : Finset ι) :
    (G_κ.submatrix id (Subtype.val : B → ι)).rank ≤
      ((Matrix.fromRows G_s G_κ).submatrix id (Subtype.val : B → ι)).rank := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  rw [← Matrix.finrank_generatedBy, ← Matrix.finrank_generatedBy]
  refine Submodule.finrank_mono ?_
  rw [Matrix.generatedBy_le_iff]
  intro j
  exact Matrix.row_mem_generatedBy
    ((Matrix.fromRows G_s G_κ).submatrix id (Subtype.val : B → ι)) (Sum.inr j)

private lemma rank_submatrix_eq_card_iff_linearIndependent {α : Type*} [Finite α]
    (G : Matrix α ι F) (B : Finset ι) :
    (G.submatrix id (Subtype.val : B → ι)).rank = B.card ↔
      LinearIndependent F (fun j : B ↦ G.col j.1) := by
  have := Fintype.ofFinite α
  rw [Matrix.rank_eq_finrank_span_cols, linearIndependent_iff_card_eq_finrank_span,
    Fintype.card_coe, eq_comm]
  rfl

private lemma isMDS_generatedBy_iff_forall_col_rank [DecidableEq F] [Fintype ι] {k : ℕ}
    (G : Matrix (Fin k) ι F) (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card ι) :
    (TauCeti.IsMDS G.generatedBy ∧ LinearIndependent F G.row) ↔
      ∀ B : Finset ι, B.card ≤ k → (G.submatrix id (Subtype.val : B → ι)).rank = B.card := by
  classical
  constructor
  · rintro ⟨hMDS, hli⟩ B hB
    have hdim : Module.finrank F G.generatedBy = k := by
      have := TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
        (Matrix.isGeneratorMatrix_generatedBy G) hli
      simpa [Fintype.card_fin] using this.symm
    have hne : G.generatedBy ≠ ⊥ := ((TauCeti.isMDS_def _).mp hMDS).1
    have hcols := (TauCeti.LinearCode.isMDS_iff_linearIndepOn_col_of_isGeneratorMatrix
      hne (Matrix.isGeneratorMatrix_generatedBy G) hli).mp hMDS
    obtain ⟨B', hBB', hB'_card⟩ := Finset.exists_superset_card_eq hB hkn
    have hliB' : LinearIndepOn F G.col (B' : Set ι) :=
      hcols (B' : Set ι) (by rw [Set.ncard_coe_finset, hB'_card, hdim])
    have hliB : LinearIndepOn F G.col (B : Set ι) := hliB'.mono (Finset.coe_subset.mpr hBB')
    exact (rank_submatrix_eq_card_iff_linearIndependent G B).mpr hliB
  · intro hrank
    have hle_univ : k ≤ (Finset.univ : Finset ι).card := by simpa using hkn
    obtain ⟨B₀, -, hB₀_card⟩ := Finset.exists_subset_card_eq hle_univ
    have hrank_B₀ : (G.submatrix id (Subtype.val : B₀ → ι)).rank = k := by
      rw [hrank B₀ hB₀_card.le, hB₀_card]
    have hrank_G_ge : k ≤ G.rank := by
      let U : Finset ι := Finset.univ
      have h1 := rank_submatrix_mono G (show B₀ ⊆ U from Finset.subset_univ B₀)
      have hrange : Set.range (G.submatrix id (Subtype.val : U → ι)).col = Set.range G.col := by
        ext v
        constructor
        · rintro ⟨j, rfl⟩; exact ⟨j.1, rfl⟩
        · rintro ⟨j, rfl⟩; exact ⟨⟨j, Finset.mem_univ j⟩, rfl⟩
      have heq : (G.submatrix id (Subtype.val : U → ι)).rank = G.rank := by
        rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols, hrange]
      exact hrank_B₀.symm.trans_le (h1.trans_eq heq)
    have hrank_G_le : G.rank ≤ k := by
      rw [← Matrix.finrank_generatedBy, Matrix.generatedBy_def]
      exact (LinearMap.finrank_range_le _).trans (by simp)
    have hrank_G : G.rank = k := le_antisymm hrank_G_le hrank_G_ge
    have hdim : Module.finrank F G.generatedBy = k := by
      rw [Matrix.finrank_generatedBy, hrank_G]
    have hli : LinearIndependent F G.row := by
      rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]
      change k = Module.finrank F (Submodule.span F (Set.range G.row))
      rw [← Matrix.generatedBy_eq_span_rows, hdim]
    have hne : G.generatedBy ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hdim
      omega
    refine ⟨?_, hli⟩
    rw [TauCeti.LinearCode.isMDS_iff_linearIndepOn_col_of_isGeneratorMatrix
      hne (Matrix.isGeneratorMatrix_generatedBy G) hli]
    intro s hs
    let B : Finset ι := (Set.toFinite s).toFinset
    have hB_coe : (B : Set ι) = s := Set.Finite.coe_toFinset _
    have hB_card : B.card = k := by
      rw [← Set.ncard_coe_finset, hB_coe, hs, hdim]
    have hliB : LinearIndependent F (fun j : B ↦ G.col j.1) :=
      (rank_submatrix_eq_card_iff_linearIndependent G B).mp (hrank B hB_card.le)
    rw [← hB_coe]
    exact hliB

end LinearAlgebraHelpers

section SecrecyRankCharacterization

variable {F ι : Type*} [Field F] [Fintype F] [MeasurableSpace F] [DiscreteMeasurableSpace F]

/-- Rank characterization of zero mutual information for a projected linear encoding. -/
theorem mutualInfoRV_encodeProj_eq_zero_iff_rank_eq {kS kK : ℕ}
    (G_s : Matrix (Fin kS) ι F) (G_κ : Matrix (Fin kK) ι F) (B : Finset ι) :
    mutualInfoRV Prod.fst (encodeProj G_s G_κ B) (uniformMsgKeyMeasure F kS kK) = 0 ↔
      ((Matrix.fromRows G_s G_κ).submatrix id (Subtype.val : B → ι)).rank =
        (G_κ.submatrix id (Subtype.val : B → ι)).rank :=
  (mutualInfoRV_encodeProj_eq_zero_iff_generatedBy_le G_s G_κ B).trans
    (generatedBy_submatrix_le_iff_rank_eq G_s G_κ B)

/-- Rank characterization of full conditional Shannon entropy `H(S | C_B) = H(S)` for a projected
linear encoding. -/
theorem condEntropyRVReal_encodeProj_eq_shannon_iff_rank_eq [DecidableEq ι] {kS kK : ℕ}
    (G_s : Matrix (Fin kS) ι F) (G_κ : Matrix (Fin kK) ι F) (B : Finset ι) :
    condEntropyRVReal Prod.fst (encodeProj G_s G_κ B) (uniformMsgKeyMeasure F kS kK) =
        shannonEntropyRVReal Prod.fst (uniformMsgKeyMeasure F kS kK) ↔
      ((Matrix.fromRows G_s G_κ).submatrix id (Subtype.val : B → ι)).rank =
        (G_κ.submatrix id (Subtype.val : B → ι)).rank := by
  rw [condEntropyRVReal_eq_shannonEntropyRVReal_iff measurable_fst.aemeasurable
    Measurable.of_discrete.aemeasurable,
    ← mutualInfoRV_eq_zero_iff_indepFun measurable_fst.aemeasurable
    Measurable.of_discrete.aemeasurable]
  exact mutualInfoRV_encodeProj_eq_zero_iff_rank_eq G_s G_κ B

/-- Subset-bounded version of Lemma 1: `I(S; C_B) = 0` for all `|B| ≤ ℓ` iff
`rank(G_κ(:, B)) = |B|` whenever `|B| ≤ ℓ` and `rank(G(:, B)) = |B|`. -/
theorem forall_card_le_mutualInfoRV_encodeProj_eq_zero_iff {kS kK : ℕ}
    (G_s : Matrix (Fin kS) ι F) (G_κ : Matrix (Fin kK) ι F) (ℓ : ℕ) :
    (∀ B : Finset ι, B.card ≤ ℓ →
      mutualInfoRV Prod.fst (encodeProj G_s G_κ B) (uniformMsgKeyMeasure F kS kK) = 0) ↔
    (∀ B : Finset ι, B.card ≤ ℓ →
      ((Matrix.fromRows G_s G_κ).submatrix id (Subtype.val : B → ι)).rank = B.card →
      (G_κ.submatrix id (Subtype.val : B → ι)).rank = B.card) := by
  constructor
  · intro h B hB hrank
    have hEq := (mutualInfoRV_encodeProj_eq_zero_iff_rank_eq G_s G_κ B).mp (h B hB)
    omega
  · intro h B hB
    rw [mutualInfoRV_encodeProj_eq_zero_iff_rank_eq]
    obtain ⟨B', hB'_sub, hB'_card, hB'_rank⟩ :=
      exists_subset_full_rank_eq (Matrix.fromRows G_s G_κ) B
    have hB'_le : B'.card ≤ ℓ := (Finset.card_le_card hB'_sub).trans hB
    have hκ_B' : (G_κ.submatrix id (Subtype.val : B' → ι)).rank = B'.card :=
      h B' hB'_le hB'_rank
    have h1 : B'.card ≤ (G_κ.submatrix id (Subtype.val : B → ι)).rank := by
      rw [← hκ_B']
      exact rank_submatrix_mono G_κ hB'_sub
    have h2 := rank_submatrix_fromRows_ge G_s G_κ B
    omega

/-- **Lemma 1** (`lem:secrecycondition`, `ITW_full_version.tex:337-355`):
for `ℓ ≤ |ι|`, a linear code with split generator matrix `G = [G_sᵀ G_κᵀ]ᵀ` is `ℓ`-secure iff
`rank(G_κ(:, B)) = |B|` for every `B ⊆ ι` with `|B| ≤ ℓ` and `rank(G(:, B)) = |B|`. -/
theorem lem_secrecycondition [Fintype ι] {kS kK : ℕ}
    (G_s : Matrix (Fin kS) ι F) (G_κ : Matrix (Fin kK) ι F) {ℓ : ℕ} (hℓ : ℓ ≤ Fintype.card ι) :
    IsSecureGeneratorSplit G_s G_κ ℓ ↔
      ∀ B : Finset ι, B.card ≤ ℓ →
        ((Matrix.fromRows G_s G_κ).submatrix id (Subtype.val : B → ι)).rank = B.card →
        (G_κ.submatrix id (Subtype.val : B → ι)).rank = B.card := by
  rw [← forall_card_le_mutualInfoRV_encodeProj_eq_zero_iff]
  constructor
  · intro h B hB
    obtain ⟨B', hBB', hB'_card⟩ := Finset.exists_superset_card_eq hB hℓ
    have hzero : mutualInfoRV Prod.fst (encodeProj G_s G_κ B') (uniformMsgKeyMeasure F kS kK) = 0 :=
      (isSecureGeneratorSplit_def _ _ _).mp h B' hB'_card
    let proj : (B' → F) → (B → F) := fun v j ↦ v ⟨j.1, hBB' j.2⟩
    have hcomp : encodeProj G_s G_κ B = proj ∘ encodeProj G_s G_κ B' := by
      funext ω j
      simp [encodeProj_apply, proj]
    have hle := mutualInfoRV_comp_le (X := Prod.fst) (Y := encodeProj G_s G_κ B')
      (P := uniformMsgKeyMeasure F kS kK) (f := id) (g := proj)
      measurable_fst.aemeasurable Measurable.of_discrete.aemeasurable
      measurable_id Measurable.of_discrete
    rw [hzero] at hle
    exact le_antisymm (by simpa [hcomp] using hle) zero_le
  · intro h
    rw [isSecureGeneratorSplit_def]
    intro B hB
    exact h B hB.le

end SecrecyRankCharacterization

/-! ### 2. Corollary 1 (Nested Matrix Characterization for MDS Codes) -/

section NestedCode

variable {F ι : Type*} [Field F] [Fintype F] [DecidableEq F]
  [MeasurableSpace F] [DiscreteMeasurableSpace F] [Fintype ι]

/-- **Corollary 1** (`cor:nestedcode`, `ITW_full_version.tex:366-371`):
an `[n, k]` MDS code `C` (with `1 ≤ ℓ`) is `(ℓ, k - ℓ)`-secure iff there exists a generator
matrix `G = [G_sᵀ G_κᵀ]ᵀ` of `C` that is `[n, k]` `ℓ`-nested. -/
theorem cor_nestedcode {C : TauCeti.LinearCode F ι} (hMDS : TauCeti.IsMDS C)
    {ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) :
    IsSecureLinearCode C ℓ (Module.finrank F C - ℓ) ↔
      ∃ (G_s : Matrix (Fin (Module.finrank F C - ℓ)) ι F) (G_κ : Matrix (Fin ℓ) ι F),
        C.IsGeneratorMatrix (Matrix.fromRows G_s G_κ) ∧ IsNestedMatrix G_s G_κ := by
  classical
  by_cases hℓk : ℓ ≤ Module.finrank F C
  · set k := Module.finrank F C
    have hkn : k ≤ Fintype.card ι := by
      have := Submodule.finrank_le C
      simpa [k, Module.finrank_pi] using this
    have hℓn : ℓ ≤ Fintype.card ι := hℓk.trans hkn
    have hksub : k - (k - ℓ) = ℓ := by omega
    rw [isSecureLinearCode_def]
    constructor
    · rintro ⟨-, G_s, G_κ', hgen, hli, hsec⟩
      let G_κ : Matrix (Fin ℓ) ι F := G_κ'.submatrix (finCongr hksub.symm) id
      have hrow_eq :
          (Matrix.fromRows G_s G_κ).generatedBy = (Matrix.fromRows G_s G_κ').generatedBy := by
        apply le_antisymm <;> rw [Matrix.generatedBy_le_iff]
        · rintro (i | j)
          · exact Matrix.row_mem_generatedBy (Matrix.fromRows G_s G_κ') (Sum.inl i)
          · exact Matrix.row_mem_generatedBy
              (Matrix.fromRows G_s G_κ') (Sum.inr (finCongr hksub.symm j))
        · rintro (i | j)
          · exact Matrix.row_mem_generatedBy (Matrix.fromRows G_s G_κ) (Sum.inl i)
          · have hj : (Matrix.fromRows G_s G_κ').row (Sum.inr j) =
                (Matrix.fromRows G_s G_κ).row (Sum.inr (finCongr hksub j)) := by
              ext c; simp [G_κ]
            rw [hj]
            exact Matrix.row_mem_generatedBy
              (Matrix.fromRows G_s G_κ) (Sum.inr (finCongr hksub j))
      have hgen' : C.IsGeneratorMatrix (Matrix.fromRows G_s G_κ) := by
        rw [TauCeti.LinearCode.isGeneratorMatrix_def] at hgen ⊢
        exact hrow_eq.trans hgen
      have hli' : LinearIndependent F (Matrix.fromRows G_s G_κ).row := by
        have heq : (Matrix.fromRows G_s G_κ).row =
            (Matrix.fromRows G_s G_κ').row ∘ Sum.map id (finCongr hksub.symm) := by
          ext (i | j) c <;> simp [G_κ]
        rw [heq]
        exact hli.comp _
          (Function.Injective.sumMap Function.injective_id (finCongr hksub.symm).injective)
      have hsec_rank := (lem_secrecycondition G_s G_κ' hℓn).mp hsec
      have hcols_C := (TauCeti.LinearCode.isMDS_iff_linearIndepOn_col_of_isGeneratorMatrix
        ((TauCeti.isMDS_def _).mp hMDS).1 hgen hli).mp hMDS
      have hκ_mds : TauCeti.IsMDS G_κ.generatedBy ∧ LinearIndependent F G_κ.row := by
        rw [isMDS_generatedBy_iff_forall_col_rank G_κ hℓ1 hℓn]
        intro B hB
        obtain ⟨B', hBB', hB'_card⟩ := Finset.exists_superset_card_eq (hB.trans hℓk) hkn
        have hliB : LinearIndepOn F (Matrix.fromRows G_s G_κ').col (B : Set ι) :=
          (hcols_C (B' : Set ι) (by rw [Set.ncard_coe_finset, hB'_card])).mono
            (Finset.coe_subset.mpr hBB')
        have hrank_G : ((Matrix.fromRows G_s G_κ').submatrix id (Subtype.val : B → ι)).rank =
            B.card := (rank_submatrix_eq_card_iff_linearIndependent _ B).mpr hliB
        have hrank_κ' := hsec_rank B hB hrank_G
        have hsub_eq : (G_κ.submatrix id (Subtype.val : B → ι)).generatedBy =
            (G_κ'.submatrix id (Subtype.val : B → ι)).generatedBy := by
          apply le_antisymm <;> rw [Matrix.generatedBy_le_iff]
          · intro j
            exact Matrix.row_mem_generatedBy
              (G_κ'.submatrix id (Subtype.val : B → ι)) (finCongr hksub.symm j)
          · intro j
            have hj : (G_κ'.submatrix id (Subtype.val : B → ι)).row j =
                (G_κ.submatrix id (Subtype.val : B → ι)).row (finCongr hksub j) := by
              ext c; simp [G_κ]
            rw [hj]
            exact Matrix.row_mem_generatedBy
              (G_κ.submatrix id (Subtype.val : B → ι)) (finCongr hksub j)
        have hrank_eq : (G_κ.submatrix id (Subtype.val : B → ι)).rank =
            (G_κ'.submatrix id (Subtype.val : B → ι)).rank := by
          rw [← Matrix.finrank_generatedBy, ← Matrix.finrank_generatedBy, hsub_eq]
        exact hrank_eq.trans hrank_κ'
      refine ⟨G_s, G_κ, hgen', (isNestedMatrix_iff G_s G_κ).mpr ⟨?_, hli', hκ_mds.1, hκ_mds.2⟩⟩
      rwa [(TauCeti.LinearCode.isGeneratorMatrix_def C _).mp hgen']
    · rintro ⟨G_s, G_κ, hgen, hnested⟩
      rcases (isNestedMatrix_iff G_s G_κ).mp hnested with ⟨_, hli, hκ_mds, hκ_li⟩
      let G_κ' : Matrix (Fin (k - (k - ℓ))) ι F := G_κ.submatrix (finCongr hksub) id
      have hrow_eq :
          (Matrix.fromRows G_s G_κ').generatedBy = (Matrix.fromRows G_s G_κ).generatedBy := by
        apply le_antisymm <;> rw [Matrix.generatedBy_le_iff]
        · rintro (i | j)
          · exact Matrix.row_mem_generatedBy (Matrix.fromRows G_s G_κ) (Sum.inl i)
          · exact Matrix.row_mem_generatedBy
              (Matrix.fromRows G_s G_κ) (Sum.inr (finCongr hksub j))
        · rintro (i | j)
          · exact Matrix.row_mem_generatedBy (Matrix.fromRows G_s G_κ') (Sum.inl i)
          · have hj : (Matrix.fromRows G_s G_κ).row (Sum.inr j) =
                (Matrix.fromRows G_s G_κ').row (Sum.inr (finCongr hksub.symm j)) := by
              ext c; simp [G_κ']
            rw [hj]
            exact Matrix.row_mem_generatedBy
              (Matrix.fromRows G_s G_κ') (Sum.inr (finCongr hksub.symm j))
      have hgen' : C.IsGeneratorMatrix (Matrix.fromRows G_s G_κ') := by
        rw [TauCeti.LinearCode.isGeneratorMatrix_def] at hgen ⊢
        exact hrow_eq.trans hgen
      have hli' : LinearIndependent F (Matrix.fromRows G_s G_κ').row := by
        have heq : (Matrix.fromRows G_s G_κ').row =
            (Matrix.fromRows G_s G_κ).row ∘ Sum.map id (finCongr hksub) := by
          ext (i | j) c <;> simp [G_κ']
        rw [heq]
        exact hli.comp _
          (Function.Injective.sumMap Function.injective_id (finCongr hksub).injective)
      refine ⟨by omega, G_s, G_κ', hgen', hli', ?_⟩
      rw [lem_secrecycondition G_s G_κ' hℓn]
      intro B hB _
      have hrank_κ : (G_κ.submatrix id (Subtype.val : B → ι)).rank = B.card :=
        ((isMDS_generatedBy_iff_forall_col_rank G_κ hℓ1 hℓn).mp ⟨hκ_mds, hκ_li⟩) B hB
      have hsub_eq : (G_κ'.submatrix id (Subtype.val : B → ι)).generatedBy =
          (G_κ.submatrix id (Subtype.val : B → ι)).generatedBy := by
        apply le_antisymm <;> rw [Matrix.generatedBy_le_iff]
        · intro j
          exact Matrix.row_mem_generatedBy
            (G_κ.submatrix id (Subtype.val : B → ι)) (finCongr hksub j)
        · intro j
          have hj : (G_κ.submatrix id (Subtype.val : B → ι)).row j =
              (G_κ'.submatrix id (Subtype.val : B → ι)).row (finCongr hksub.symm j) := by
            ext c; simp [G_κ']
          rw [hj]
          exact Matrix.row_mem_generatedBy
            (G_κ'.submatrix id (Subtype.val : B → ι)) (finCongr hksub.symm j)
      have hrank_eq : (G_κ'.submatrix id (Subtype.val : B → ι)).rank =
          (G_κ.submatrix id (Subtype.val : B → ι)).rank := by
        rw [← Matrix.finrank_generatedBy, ← Matrix.finrank_generatedBy, hsub_eq]
      exact hrank_eq.trans hrank_κ
  · constructor
    · intro h
      rw [isSecureLinearCode_def] at h
      omega
    · rintro ⟨G_s, G_κ, hgen, hnested⟩
      have hli : LinearIndependent F (Matrix.fromRows G_s G_κ).row :=
        ((isNestedMatrix_iff G_s G_κ).mp hnested).2.1
      have hcard := TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
        hgen hli
      simp only [Fintype.card_sum, Fintype.card_fin] at hcard
      omega

end NestedCode

/-! ### 3. Example 1 (Nested Precoding Fails Under Parity Access) -/

section Example1

/-- Secret row of the precoder `P = [[1, 0], [1, 1]]` in Example 1
(`ITW_full_version.tex:454-468`). -/
def example1Ps : Matrix (Fin 1) (Fin 2) (ZMod 2) := !![1, 0]

/-- Key row of the precoder `P = [[1, 0], [1, 1]]` in Example 1
(`ITW_full_version.tex:454-468`). -/
def example1Pκ : Matrix (Fin 1) (Fin 2) (ZMod 2) := !![1, 1]

/-- Base systematic `[3, 2]` generator matrix `Ĝ^I = [[1, 0, 1], [0, 1, 1]]` in Example 1
(`ITW_full_version.tex:454-468`). -/
def example1GhatI : Matrix (Fin 2) (Fin 3) (ZMod 2) := !![1, 0, 1; 0, 1, 1]

/-- **Example 1(a)**: `P = [[1, 0], [1, 1]]` is a `[2, 2]` `1`-nested matrix over `ZMod 2`. -/
theorem example1_precoder_isNestedMatrix :
    IsNestedMatrix example1Ps example1Pκ := by
  rw [isNestedMatrix_iff]
  have hP_top : (Matrix.fromRows example1Ps example1Pκ).generatedBy = ⊤ := by
    rw [eq_top_iff]
    intro v _
    rw [Matrix.mem_generatedBy_iff]
    refine ⟨Sum.elim (fun _ ↦ v 0 + v 1) (fun _ ↦ v 1), ?_⟩
    ext i
    fin_cases i
    · have hadd : ∀ a b : ZMod 2, a + b + b = a := by decide
      simpa [example1Ps, example1Pκ, Matrix.vecMul, dotProduct, Fintype.sum_sum_type] using
        hadd (v 0) (v 1)
    · simp [example1Ps, example1Pκ, Matrix.vecMul, dotProduct, Fintype.sum_sum_type]
  have hP_li : LinearIndependent (ZMod 2) (Matrix.fromRows example1Ps example1Pκ).row := by
    rw [linearIndependent_iff_card_eq_finrank_span]
    change Fintype.card (Fin 1 ⊕ Fin 1) =
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range _))
    rw [← Matrix.generatedBy_eq_span_rows, hP_top]
    simp
  have hP_mds : TauCeti.IsMDS (Matrix.fromRows example1Ps example1Pκ).generatedBy := by
    rw [TauCeti.isMDS_iff_forall_ncard_support_gt (by rw [hP_top]; exact top_ne_bot)]
    intro x _ hxne
    rw [hP_top]
    simp only [finrank_top, Module.finrank_pi, Fintype.card_fin, Nat.sub_self]
    exact (Set.ncard_pos (Set.toFinite _)).mpr (Function.support_nonempty_iff.mpr hxne)
  have hκ_li : LinearIndependent (ZMod 2) example1Pκ.row := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    fin_cases i
    have h0 := congrFun hg 0
    simpa [example1Pκ] using h0
  have hκ_mds : TauCeti.IsMDS example1Pκ.generatedBy := by
    have hne : example1Pκ.generatedBy ≠ ⊥ := by
      intro hbot
      have hmem : example1Pκ.row 0 ∈ (⊥ : Submodule (ZMod 2) (Fin 2 → ZMod 2)) :=
        hbot ▸ Matrix.row_mem_generatedBy example1Pκ 0
      have hzero : example1Pκ.row 0 = 0 := by simpa using hmem
      have h0 : example1Pκ 0 0 = 0 := congrFun hzero 0
      simp [example1Pκ] at h0
    rw [TauCeti.isMDS_iff_forall_ncard_support_gt hne]
    intro x hx hxne
    have hdim : Module.finrank (ZMod 2) example1Pκ.generatedBy = 1 := by
      have := TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
        (Matrix.isGeneratorMatrix_generatedBy example1Pκ) hκ_li
      simpa [Fintype.card_fin] using this.symm
    rw [hdim, Fintype.card_fin]
    rcases (Matrix.mem_generatedBy_iff).mp hx with ⟨a, rfl⟩
    have ha : a 0 = 1 := by
      have ha0 : a 0 ≠ 0 := by
        intro h0
        apply hxne
        ext j
        simp [Matrix.vecMul, dotProduct, h0]
      have hcases : a 0 = 0 ∨ a 0 = 1 := by
        generalize a 0 = c
        fin_cases c
        · left; rfl
        · right; rfl
      rcases hcases with h0 | h1
      · exact absurd h0 ha0
      · exact h1
    have hsupp : Function.support (a ᵥ* example1Pκ) = Set.univ := by
      ext j
      fin_cases j <;> simp [Function.mem_support, example1Pκ, Matrix.vecHead, ha]
    rw [hsupp, Set.ncard_univ, Nat.card_fin]
    omega
  exact ⟨hP_mds, hP_li, hκ_mds, hκ_li⟩

/-- **Example 1(b)**: `Ĝ^I = [[1, 0, 1], [0, 1, 1]]` generates a `[3, 2]` MDS code over
`ZMod 2`. -/
theorem example1_baseCode_isMDS : TauCeti.IsMDS example1GhatI.generatedBy := by
  have hli : LinearIndependent (ZMod 2) example1GhatI.row := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    fin_cases i
    · have h0 := congrFun hg 0
      simpa [example1GhatI, Fin.sum_univ_two] using h0
    · have h1 := congrFun hg 1
      simpa [example1GhatI, Fin.sum_univ_two] using h1
  have hdim : Module.finrank (ZMod 2) example1GhatI.generatedBy = 2 := by
    have := TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
      (Matrix.isGeneratorMatrix_generatedBy example1GhatI) hli
    simpa [Fintype.card_fin] using this.symm
  have hne : example1GhatI.generatedBy ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hdim
    omega
  rw [TauCeti.isMDS_iff_forall_ncard_support_gt hne]
  intro x hx hxne
  rw [hdim, Fintype.card_fin]
  rcases (Matrix.mem_generatedBy_iff).mp hx with ⟨a, rfl⟩
  have hsupp : 1 < (Function.support (a ᵥ* example1GhatI)).ncard := by
    have ha : a 0 ≠ 0 ∨ a 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hxne
      ext j
      simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, h.1, h.2]
    have hcard : (Finset.univ.filter fun j : Fin 3 ↦ (a ᵥ* example1GhatI) j ≠ 0).card ≥ 2 := by
      have ha0 : a 0 = 0 ∨ a 0 = 1 := by
        generalize a 0 = c; fin_cases c
        · left; rfl
        · right; rfl
      have ha1 : a 1 = 0 ∨ a 1 = 1 := by
        generalize a 1 = c; fin_cases c
        · left; rfl
        · right; rfl
      have h2 : (1 : ZMod 2) + 1 = 0 := by decide
      rcases ha0 with h0 | h0 <;> rcases ha1 with h1 | h1
      · simp [h0, h1] at ha
      · have : (Finset.univ.filter fun j : Fin 3 ↦ (a ᵥ* example1GhatI) j ≠ 0) = {1, 2} := by
          ext j; fin_cases j <;>
            simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, example1GhatI, h0, h1]
        rw [this]; decide
      · have : (Finset.univ.filter fun j : Fin 3 ↦ (a ᵥ* example1GhatI) j ≠ 0) = {0, 2} := by
          ext j; fin_cases j <;>
            simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, example1GhatI, h0, h1]
        rw [this]; decide
      · have : (Finset.univ.filter fun j : Fin 3 ↦ (a ᵥ* example1GhatI) j ≠ 0) = {0, 1} := by
          ext j; fin_cases j <;>
            simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, example1GhatI, h0, h1, h2]
        rw [this]; decide
    have hsupp_eq : Function.support (a ᵥ* example1GhatI) =
        ↑(Finset.univ.filter fun j : Fin 3 ↦ (a ᵥ* example1GhatI) j ≠ 0) := by
      ext j; simp [Function.mem_support]
    rw [hsupp_eq, Set.ncard_coe_finset]
    omega
  exact hsupp

/-- **Example 1(c)** (`ITW_full_version.tex:466`): encoding `[s, κ]` by `P Ĝ^I` produces
`[s + κ, κ, s]`, directly exposing `s` in the third coordinate. -/
theorem example1_codeword_eq (s κ : Fin 1 → ZMod 2) :
    encodeVec (example1Ps * example1GhatI) (example1Pκ * example1GhatI) (s, κ) =
      ![s 0 + κ 0, κ 0, s 0] := by
  ext j
  fin_cases j
  · simp [encodeVec_apply, Matrix.vecMul, dotProduct, example1Ps, example1Pκ, example1GhatI]
  · simp [encodeVec_apply, Matrix.vecMul, dotProduct, example1Ps, example1Pκ, example1GhatI]
  · have h2 : (1 : ZMod 2) + 1 = 0 := by decide
    simp [encodeVec_apply, Matrix.vecMul, dotProduct, example1Ps, example1Pκ, example1GhatI, h2]

/-- **Example 1(d)** (`ITW_full_version.tex:466-468`): `P Ĝ^I` fails `1`-secrecy over `ZMod 2`. -/
theorem example1_not_secure :
    ¬ IsSecureGeneratorSplit (example1Ps * example1GhatI) (example1Pκ * example1GhatI) 1 := by
  intro hsec
  have hrank := (lem_secrecycondition (example1Ps * example1GhatI) (example1Pκ * example1GhatI)
    (by simp : (1 : ℕ) ≤ Fintype.card (Fin 3))).mp hsec
  let B : Finset (Fin 3) := {2}
  have hG_rank : ((Matrix.fromRows (example1Ps * example1GhatI)
      (example1Pκ * example1GhatI)).submatrix id (Subtype.val : B → Fin 3)).rank = B.card := by
    rw [rank_submatrix_eq_card_iff_linearIndependent]
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have hj : j = ⟨2, Finset.mem_singleton_self 2⟩ :=
      Subtype.ext (Finset.mem_singleton.mp j.2)
    subst hj
    have h0 := congrFun hg (Sum.inl 0)
    have hval : (Matrix.fromRows (example1Ps * example1GhatI)
        (example1Pκ * example1GhatI)) (Sum.inl 0) 2 = 1 := by
      simp [example1Ps, example1GhatI]
    have hsum : (∑ x : B, g x • (Matrix.fromRows (example1Ps * example1GhatI)
        (example1Pκ * example1GhatI)).col x.1) (Sum.inl 0) =
        g ⟨2, Finset.mem_singleton_self 2⟩ := by
      rw [Finset.sum_apply, Finset.univ_unique, Finset.sum_singleton]
      change g ⟨2, Finset.mem_singleton_self 2⟩ *
        (Matrix.fromRows (example1Ps * example1GhatI)
          (example1Pκ * example1GhatI)) (Sum.inl 0) 2 = _
      rw [hval, mul_one]
    rw [hsum] at h0
    exact h0
  have hκ_rank := hrank B (by simp [B]) hG_rank
  have hκ_zero : (example1Pκ * example1GhatI).submatrix id (Subtype.val : B → Fin 3) = 0 := by
    ext i j
    have hj : j.1 = 2 := Finset.mem_singleton.mp j.2
    fin_cases i
    simp only [Matrix.submatrix_apply, id_eq, hj, Matrix.zero_apply, Matrix.mul_apply,
      example1Pκ, example1GhatI, Fin.sum_univ_two]
    decide
  rw [hκ_zero, Matrix.rank_zero] at hκ_rank
  simp [B] at hκ_rank

end Example1

end Papers.arxiv_2610_34863

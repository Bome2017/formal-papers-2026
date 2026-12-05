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

public import PaperLib.InformationTheory.Coding.VectorMRD
public import Papers.arxiv_2610_34863.Framework

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Secure Convertible Codes from MRD Codes (Section 4)

This module formalizes Section 4 of *Constructions of Secure Convertible Codes*
(`arXiv:2610.34863v1`):

* `mrdPrecoderSecret`: the top `(k^I - ℓ) × k^I` block `[I_{k^I - ℓ} | 0]` of the MRD precoder.
* `hasTwoSidedInverse_mrdPrecoder`: invertibility of `P = [[I_{k^I - ℓ}, 0], P_κ]` derived
  directly from `RankMetric.IsVectorMRD F P_κ.generatedBy` (every vector MRD code is MDS, so
  the rightmost `ℓ × ℓ` submatrix of `P_κ` is invertible).
* **Theorem 1** (`thm_MRD`, `ITW_full_version.tex:945-972`): for `λ^I ≥ λ^F`, an MRD precoder
  over `E / F` composed with any base-field convertible code `(Ĝ^I, Ĝ^F)` over `F` satisfies
  `ℓ`-secrecy.
* **Remark 2** (`rem:MRDdecod`, `ITW_full_version.tex:975-977`):
  - `thm_MRD_lt`: symmetric `ℓ`-secrecy for `λ^I < λ^F`.
  - `thm_MRD_secureConvertible_merge` and `thm_MRD_secureConvertible_split`: full
    `(ℓ, k_S)`-secure convertible codes (both decoding property and `ℓ`-secrecy) in the merge and
    split regimes whenever `Ĝ^I` and `Ĝ^F` generate MDS codes over `F`.
* `exists_MRD_secureConvertible_witness_zmod_two`: concrete non-vacuity witness with
  `λ^I = 2, k^I = 3, n^I = 4, k^F = 6, n^F = 7, ℓ = 1, k_S = 4` over `E / ZMod 2` (`[E : F_2] = 3`).
-/

public section

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory InformationTheory

namespace Papers.arxiv_2610_34863

/-! ### 1. MRD Precoder Invertibility and Base-Field MDS Lifting -/

/-- Top `(k - ℓ) × k` block `[I_{k - ℓ} | 0]` of the MRD precoding matrix
(`ITW_full_version.tex:938-941`). -/
def mrdPrecoderSecret (E : Type*) [Zero E] [One E] (k ℓ : ℕ) :
    Matrix (Fin (k - ℓ)) (Fin k) E :=
  Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else 0

/-- Entry evaluation for `mrdPrecoderSecret`. -/
@[simp]
lemma mrdPrecoderSecret_apply {E : Type*} [Zero E] [One E] (k ℓ : ℕ)
    (i : Fin (k - ℓ)) (j : Fin k) :
    mrdPrecoderSecret E k ℓ i j = if (i : ℕ) = (j : ℕ) then 1 else 0 := by
  rfl

section MRDHelpers

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- The MRD precoder `P = [[I_{k - ℓ}, 0], P_κ]` is invertible whenever `P_κ` is a full-row-rank
generator matrix of a `[k, ℓ]` vector MRD code over `E / F`. -/
theorem hasTwoSidedInverse_mrdPrecoder {k ℓ : ℕ} (hℓk : ℓ ≤ k)
    {P_κ : Matrix (Fin ℓ) (Fin k) E}
    (hMRD : RankMetric.IsVectorMRD F P_κ.generatedBy)
    (hli : LinearIndependent E P_κ.row) :
    HasTwoSidedInverse (Matrix.fromRows (mrdPrecoderSecret E k ℓ) P_κ) := by
  classical
  have hMDS : TauCeti.IsMDS P_κ.generatedBy := hMRD.isMDS F
  have hdim : Module.finrank E P_κ.generatedBy = ℓ := by
    have := TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
      (Matrix.isGeneratorMatrix_generatedBy P_κ) hli
    simpa [Fintype.card_fin] using this.symm
  have hcols := (TauCeti.LinearCode.isMDS_iff_linearIndepOn_col_of_isGeneratorMatrix
    ((TauCeti.isMDS_def _).mp hMDS).1 (Matrix.isGeneratorMatrix_generatedBy P_κ) hli).mp hMDS
  let eRight : Fin ℓ ↪ Fin k :=
    ⟨fun c ↦ ⟨(k - ℓ) + c.1, by omega⟩, fun a b hab ↦ by
      have hval : (k - ℓ) + a.1 = (k - ℓ) + b.1 := congrArg Fin.val hab
      exact Fin.ext (by omega)⟩
  let S : Finset (Fin k) := Finset.univ.map eRight
  have hS_card : (S : Set (Fin k)).ncard = Module.finrank E P_κ.generatedBy := by
    rw [Set.ncard_coe_finset, Finset.card_map, Finset.card_univ, Fintype.card_fin, hdim]
  have hliS : LinearIndepOn E P_κ.col (S : Set (Fin k)) := hcols (S : Set (Fin k)) hS_card
  let A : Matrix (Fin ℓ) (Fin (k - ℓ)) E := Matrix.of fun r c ↦ P_κ r ⟨c.1, by omega⟩
  let B : Matrix (Fin ℓ) (Fin ℓ) E := Matrix.of fun r c ↦ P_κ r (eRight c)
  have hliB : LinearIndependent E B.col := by
    have hcomp : B.col = (fun j : S ↦ P_κ.col j.1) ∘
        (fun c : Fin ℓ ↦ ⟨eRight c, Finset.mem_map.mpr ⟨c, Finset.mem_univ c, rfl⟩⟩) := by
      ext c r; rfl
    rw [hcomp]
    exact hliS.comp _ fun c₁ c₂ h ↦ eRight.injective (congrArg Subtype.val h)
  have hB_inv : HasTwoSidedInverse B := hasTwoSidedInverse_of_linearIndependent_col hliB
  rcases (hasTwoSidedInverse_def B).mp hB_inv with ⟨Binv, hBBinv, hBinvB⟩
  let Q : Matrix (Fin k) (Fin (k - ℓ) ⊕ Fin ℓ) E :=
    Matrix.of fun u r ↦
      if hu : (u : ℕ) < k - ℓ then
        match r with
        | Sum.inl a => if (u : ℕ) = (a : ℕ) then 1 else 0
        | Sum.inr _ => 0
      else
        let c : Fin ℓ := ⟨u.1 - (k - ℓ), by omega⟩
        match r with
        | Sum.inl a => -(Binv * A) c a
        | Sum.inr b => Binv c b
  have hsum_split : ∀ f : Fin k → E,
      ∑ u : Fin k, f u =
        (∑ a : Fin (k - ℓ), f ⟨a.1, by omega⟩) +
        (∑ c : Fin ℓ, f (eRight c)) := fun f ↦ by
    let eSum : Fin (k - ℓ) ⊕ Fin ℓ ≃ Fin k :=
      finSumFinEquiv.trans (finCongr (by omega))
    rw [← eSum.sum_comp, Fintype.sum_sum_type]
    refine congrArg₂ (· + ·) ?_ ?_
    · exact Finset.sum_congr rfl fun _ _ ↦ rfl
    · exact Finset.sum_congr rfl fun _ _ ↦ rfl
  rw [hasTwoSidedInverse_def]
  refine ⟨Q, ?_, ?_⟩
  · ext (a₁ | b₁) (a₂ | b₂)
    · simp only [Matrix.mul_apply, Matrix.one_apply, Matrix.fromRows_apply_inl,
        mrdPrecoderSecret_apply]
      rw [hsum_split]
      have h1 : (∑ a : Fin (k - ℓ),
          (if (a₁ : ℕ) = a.1 then (1 : E) else 0) * Q ⟨a.1, by omega⟩ (Sum.inl a₂)) =
          if a₁ = a₂ then 1 else 0 := by
        rw [Finset.sum_eq_single a₁]
        · simp [Q, a₁.isLt, Fin.ext_iff]
        · intro a _ ha
          have hne : (a₁ : ℕ) ≠ a.1 := fun h ↦ ha (Fin.ext h.symm)
          simp [hne]
        · simp
      have h2 : (∑ c : Fin ℓ,
          (if (a₁ : ℕ) = (eRight c).1 then (1 : E) else 0) * Q (eRight c) (Sum.inl a₂)) = 0 := by
        refine Finset.sum_eq_zero fun c _ ↦ ?_
        have hne : (a₁ : ℕ) ≠ (eRight c).1 := by
          change (a₁ : ℕ) ≠ (k - ℓ) + c.1
          omega
        simp [hne]
      rw [h1, h2, add_zero]
      simp
    · simp only [Matrix.mul_apply, Matrix.one_apply, Matrix.fromRows_apply_inl,
        mrdPrecoderSecret_apply, Sum.inl_ne_inr, ite_false]
      rw [hsum_split]
      have h1 : (∑ a : Fin (k - ℓ),
          (if (a₁ : ℕ) = a.1 then (1 : E) else 0) * Q ⟨a.1, by omega⟩ (Sum.inr b₂)) = 0 := by
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        simp [Q, a.isLt]
      have h2 : (∑ c : Fin ℓ,
          (if (a₁ : ℕ) = (eRight c).1 then (1 : E) else 0) * Q (eRight c) (Sum.inr b₂)) = 0 := by
        refine Finset.sum_eq_zero fun c _ ↦ ?_
        have hne : (a₁ : ℕ) ≠ (eRight c).1 := by
          change (a₁ : ℕ) ≠ (k - ℓ) + c.1
          omega
        simp [hne]
      rw [h1, h2, add_zero]
    · simp only [Matrix.mul_apply, Matrix.one_apply, Matrix.fromRows_apply_inr,
        Sum.inr_ne_inl, ite_false]
      rw [hsum_split]
      have h1 : (∑ a : Fin (k - ℓ), P_κ b₁ ⟨a.1, by omega⟩ * Q ⟨a.1, by omega⟩ (Sum.inl a₂)) =
          A b₁ a₂ := by
        rw [Finset.sum_eq_single a₂]
        · simp [Q, a₂.isLt, A]
        · intro a _ ha
          have hne : a.1 ≠ a₂.1 := fun h ↦ ha (Fin.ext h)
          simp [Q, a.isLt, hne]
        · simp
      have h2 : (∑ c : Fin ℓ, P_κ b₁ (eRight c) * Q (eRight c) (Sum.inl a₂)) = -A b₁ a₂ := by
        have hterm : ∀ c : Fin ℓ, P_κ b₁ (eRight c) * Q (eRight c) (Sum.inl a₂) =
            -(B b₁ c * (Binv * A) c a₂) := fun c ↦ by
          have hnot : ¬ ((eRight c).1 < k - ℓ) := by
            change ¬ ((k - ℓ) + c.1 < k - ℓ); omega
          have hidx : (⟨(eRight c).1 - (k - ℓ), by omega⟩ : Fin ℓ) = c := by
            ext; change (k - ℓ) + c.1 - (k - ℓ) = c.1; omega
          simp [Q, hnot, hidx, B]
        simp_rw [hterm, Finset.sum_neg_distrib]
        have hmul : ∑ c : Fin ℓ, B b₁ c * (Binv * A) c a₂ = A b₁ a₂ := by
          have h := congrFun (congrFun (show B * (Binv * A) = A by
            rw [← Matrix.mul_assoc, hBBinv, Matrix.one_mul]) b₁) a₂
          simpa [Matrix.mul_apply] using h
        rw [hmul]
      rw [h1, h2, add_neg_cancel]
    · simp only [Matrix.mul_apply, Matrix.one_apply, Matrix.fromRows_apply_inr]
      rw [hsum_split]
      have h1 : (∑ a : Fin (k - ℓ), P_κ b₁ ⟨a.1, by omega⟩ * Q ⟨a.1, by omega⟩ (Sum.inr b₂)) =
          0 := by
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        simp [Q, a.isLt]
      have h2 : (∑ c : Fin ℓ, P_κ b₁ (eRight c) * Q (eRight c) (Sum.inr b₂)) =
          if b₁ = b₂ then 1 else 0 := by
        have hterm : ∀ c : Fin ℓ, P_κ b₁ (eRight c) * Q (eRight c) (Sum.inr b₂) =
            B b₁ c * Binv c b₂ := fun c ↦ by
          have hnot : ¬ ((eRight c).1 < k - ℓ) := by
            change ¬ ((k - ℓ) + c.1 < k - ℓ); omega
          have hidx : (⟨(eRight c).1 - (k - ℓ), by omega⟩ : Fin ℓ) = c := by
            ext; change (k - ℓ) + c.1 - (k - ℓ) = c.1; omega
          simp [Q, hnot, hidx, B]
        simp_rw [hterm]
        have h := congrFun (congrFun hBBinv b₁) b₂
        simpa [Matrix.mul_apply, Matrix.one_apply] using h
      rw [h1, h2, zero_add]
      simp
  · ext u v
    simp only [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sum_type,
      Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, mrdPrecoderSecret_apply]
    by_cases hu : (u : ℕ) < k - ℓ
    · have h1 : (∑ a : Fin (k - ℓ), Q u (Sum.inl a) * (if a.1 = v.1 then (1 : E) else 0)) =
          if u = v then 1 else 0 := by
        rw [Finset.sum_eq_single ⟨u.1, hu⟩]
        · simp [Q, hu, Fin.ext_iff]
        · intro a _ ha
          have hne : u.1 ≠ a.1 := fun h ↦ ha (Fin.ext h.symm)
          simp [Q, hu, hne]
        · simp
      have h2 : (∑ b : Fin ℓ, Q u (Sum.inr b) * P_κ b v) = 0 := by
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        simp [Q, hu]
      rw [h1, h2, add_zero]
    · let c : Fin ℓ := ⟨u.1 - (k - ℓ), by omega⟩
      have hu_eq : u = eRight c := by
        ext; change u.1 = (k - ℓ) + (u.1 - (k - ℓ)); omega
      by_cases hv : (v : ℕ) < k - ℓ
      · have huv : u ≠ v := fun h ↦ hu (h ▸ hv)
        have h1 : (∑ a : Fin (k - ℓ), Q u (Sum.inl a) * (if a.1 = v.1 then (1 : E) else 0)) =
            -(Binv * A) c ⟨v.1, hv⟩ := by
          rw [Finset.sum_eq_single ⟨v.1, hv⟩]
          · simp [Q, hu, c]
          · intro a _ ha
            have hne : a.1 ≠ v.1 := fun h ↦ ha (Fin.ext h)
            simp [hne]
          · simp
        have h2 : (∑ b : Fin ℓ, Q u (Sum.inr b) * P_κ b v) = (Binv * A) c ⟨v.1, hv⟩ := by
          have hterm : ∀ b : Fin ℓ, Q u (Sum.inr b) * P_κ b v = Binv c b * A b ⟨v.1, hv⟩ :=
            fun b ↦ by simp [Q, hu, c, A]
          simp_rw [hterm]
          rfl
        rw [h1, h2, neg_add_cancel]
        simp [huv]
      · let c' : Fin ℓ := ⟨v.1 - (k - ℓ), by omega⟩
        have hv_eq : v = eRight c' := by
          ext; change v.1 = (k - ℓ) + (v.1 - (k - ℓ)); omega
        have h1 : (∑ a : Fin (k - ℓ), Q u (Sum.inl a) * (if a.1 = v.1 then (1 : E) else 0)) =
            0 := by
          refine Finset.sum_eq_zero fun a _ ↦ ?_
          have hne : a.1 ≠ v.1 := by omega
          simp [hne]
        have h2 : (∑ b : Fin ℓ, Q u (Sum.inr b) * P_κ b v) = if c = c' then 1 else 0 := by
          have hterm : ∀ b : Fin ℓ, Q u (Sum.inr b) * P_κ b v = Binv c b * B b c' :=
            fun b ↦ by simp [Q, hu, c, B, hv_eq]
          simp_rw [hterm]
          have h := congrFun (congrFun hBinvB c) c'
          simpa [Matrix.mul_apply, Matrix.one_apply] using h
        rw [h1, h2, zero_add]
        have hcc' : c = c' ↔ u = v := by
          rw [hu_eq, hv_eq]
          exact ⟨fun h ↦ h ▸ rfl, fun h ↦ eRight.injective h⟩
        simp [hcc']

/-- Linear independence of rows of a base-field matrix is preserved under field extension. -/
theorem linearIndependent_row_map_algebraMap {k n : ℕ}
    {G : Matrix (Fin k) (Fin n) F} (hli : LinearIndependent F G.row) :
    LinearIndependent E (G.map (algebraMap F E)).row := by
  classical
  have hle : k ≤ n := by
    have := hli.fintype_card_le_finrank
    simpa [Module.finrank_pi] using this
  have hrank : G.rank = k := by
    rw [← Matrix.finrank_generatedBy, Matrix.generatedBy_eq_span_rows, finrank_span_eq_card hli,
      Fintype.card_fin]
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent F (Set.range G.col)
  have hfin_s : s.Finite := (Set.finite_range G.col).subset hs_sub
  let _ : Fintype s := hfin_s.fintype
  have hcard_s : Fintype.card s = k := by
    have h1 := finrank_span_eq_card hs_li
    rw [Subtype.range_coe, hs_span, ← Matrix.rank_eq_finrank_span_cols, hrank] at h1
    exact h1.symm
  let e : Fin k ≃ s := (Fintype.equivFinOfCardEq hcard_s).symm
  have hchoose : ∀ i : Fin k, ∃ j : Fin n, G.col j = (e i).1 := fun i ↦ hs_sub (e i).2
  choose f hf using hchoose
  let M : Matrix (Fin k) (Fin k) F := G.submatrix id f
  have hM_li : LinearIndependent F M.col := by
    have hcol : M.col = (fun x : s ↦ x.1) ∘ e := by
      ext i r; exact congrFun (hf i) r
    rw [hcol]
    exact hs_li.comp e e.injective
  have hdet_F : M.det ≠ 0 :=
    det_ne_zero_of_hasTwoSidedInverse (hasTwoSidedInverse_of_linearIndependent_col hM_li)
  have hdet_E : (M.map (algebraMap F E)).det ≠ 0 := by
    change ((algebraMap F E).mapMatrix M).det ≠ 0
    rw [← RingHom.map_det]
    exact (map_ne_zero (algebraMap F E)).mpr hdet_F
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hgM : g ᵥ* M.map (algebraMap F E) = 0 := by
    ext j
    have hj := congrFun hg (f j)
    simpa [M, Matrix.vecMul, dotProduct, Finset.sum_apply, mul_comm] using hj
  have hunit : IsUnit (M.map (algebraMap F E)) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet_E)
  have h0 : g = 0 := by
    rcases hunit with ⟨u, hu⟩
    have h1 := congrArg (fun w ↦ w ᵥ* (↑u⁻¹ : Matrix (Fin k) (Fin k) E)) hgM
    rw [Matrix.vecMul_vecMul, ← hu, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.vecMul_one, Matrix.zero_vecMul] at h1
    exact h1
  intro i
  exact congrFun h0 i

/-- An MDS generator matrix over a base field `F` remains an MDS generator matrix over any field
extension `E / F`. -/
theorem isMDS_generatedBy_map_algebraMap [DecidableEq F] [DecidableEq E] {k n : ℕ}
    {G : Matrix (Fin k) (Fin n) F} (hMDS : TauCeti.IsMDS G.generatedBy)
    (hli : LinearIndependent F G.row) :
    TauCeti.IsMDS (G.map (algebraMap F E)).generatedBy := by
  classical
  have hli_E : LinearIndependent E (G.map (algebraMap F E)).row :=
    linearIndependent_row_map_algebraMap hli
  have hdim_F : Module.finrank F G.generatedBy = k := by
    have := TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
      (Matrix.isGeneratorMatrix_generatedBy G) hli
    simpa [Fintype.card_fin] using this.symm
  have hdim_E : Module.finrank E (G.map (algebraMap F E)).generatedBy = k := by
    have := TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
      (Matrix.isGeneratorMatrix_generatedBy (G.map (algebraMap F E))) hli_E
    simpa [Fintype.card_fin] using this.symm
  have hne_E : (G.map (algebraMap F E)).generatedBy ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hdim_E
    have hne_F := ((TauCeti.isMDS_def _).mp hMDS).1
    have hzero : Module.finrank F G.generatedBy = 0 := hdim_F.trans hdim_E.symm
    exact hne_F (Submodule.finrank_eq_zero.mp hzero)
  have hcols_F := (TauCeti.LinearCode.isMDS_iff_linearIndepOn_col_of_isGeneratorMatrix
    ((TauCeti.isMDS_def _).mp hMDS).1 (Matrix.isGeneratorMatrix_generatedBy G) hli).mp hMDS
  rw [TauCeti.LinearCode.isMDS_iff_linearIndepOn_col_of_isGeneratorMatrix
    hne_E (Matrix.isGeneratorMatrix_generatedBy (G.map (algebraMap F E))) hli_E]
  intro s hs
  let e : Fin k ≃ s := (Fintype.equivFinOfCardEq (by
    have h1 : s.ncard = k := hs.trans hdim_E
    have h2 : (Set.toFinite s).toFinset.card = s.ncard := by
      rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    have h3 : Fintype.card s = (Set.toFinite s).toFinset.card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr
        { toFun := fun x ↦ ⟨x.1, (Set.Finite.mem_toFinset _).mpr x.2⟩
          invFun := fun x ↦ ⟨x.1, (Set.Finite.mem_toFinset _).mp x.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    omega)).symm
  have hli_sF : LinearIndepOn F G.col s := hcols_F s (by rw [hs, hdim_E, hdim_F])
  let M : Matrix (Fin k) (Fin k) F := G.submatrix id (fun j ↦ (e j).1)
  have hli_M : LinearIndependent F M.col := hli_sF.comp e e.injective
  have hdet_F : M.det ≠ 0 :=
    det_ne_zero_of_hasTwoSidedInverse (hasTwoSidedInverse_of_linearIndependent_col hli_M)
  have hdet_E : (M.map (algebraMap F E)).det ≠ 0 := by
    change ((algebraMap F E).mapMatrix M).det ≠ 0
    rw [← RingHom.map_det]
    exact (map_ne_zero (algebraMap F E)).mpr hdet_F
  have hli_ME : LinearIndependent E (M.map (algebraMap F E)).col := by
    have hunit : IsUnit (M.map (algebraMap F E)) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet_E)
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hmul : (M.map (algebraMap F E)) *ᵥ g = 0 := by
      ext r
      have hr := congrFun hg r
      simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm] using hr
    rcases hunit with ⟨u, hu⟩
    have h0 := congrArg (fun w ↦ (↑u⁻¹ : Matrix (Fin k) (Fin k) E) *ᵥ w) hmul
    rw [Matrix.mulVec_mulVec, ← hu, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.one_mulVec, Matrix.mulVec_zero] at h0
    exact congrFun h0 i
  have hcomp : (fun x : s ↦ (G.map (algebraMap F E)).col x.1) =
      (M.map (algebraMap F E)).col ∘ e.symm := by
    ext x r; simp [M]
  change LinearIndependent E (fun x : s ↦ (G.map (algebraMap F E)).col x.1)
  rw [hcomp]
  exact hli_ME.comp e.symm e.symm.injective

/-- Core MRD full-column-rank property (`ITW_full_version.tex:953-972`):
for any base-field matrix `Ĝ ∈ F^{(l × k) × ι}` and `[k, ℓ]` MRD generator matrix `P_κ` over
`E / F`, if `Ĝ(:, B)` has full column rank with `|B| ≤ ℓ`, then `P_{κ,D} Ĝ(:, B)` has full column
rank. -/
theorem rank_blockDiag_mrd_mul_map_eq {l k ℓ : ℕ} {ι : Type*}
    {P_κ : Matrix (Fin ℓ) (Fin k) E}
    (hMRD : RankMetric.IsVectorMRD F P_κ.generatedBy)
    (hli : LinearIndependent E P_κ.row)
    (Ghat : Matrix (Fin l × Fin k) ι F)
    {B : Finset ι} (hB : B.card ≤ ℓ)
    (hfull : ((Ghat.map (algebraMap F E)).submatrix id (Subtype.val : B → ι)).rank = B.card) :
    ((blockDiagMat (l := l) P_κ * Ghat.map (algebraMap F E)).submatrix id
      (Subtype.val : B → ι)).rank = B.card := by
  rw [rank_submatrix_eq_card_iff_mulVec_eq_zero] at hfull ⊢
  intro v hv
  by_contra hvne
  let y : Fin l × Fin k → E :=
    ((Ghat.map (algebraMap F E)).submatrix id (Subtype.val : B → ι)) *ᵥ v
  have hyne : y ≠ 0 := fun hy0 ↦ hvne (hfull v hy0)
  obtain ⟨⟨i, u₀⟩, hiu₀⟩ : ∃ p : Fin l × Fin k, y p ≠ 0 := Function.ne_iff.mp hyne
  let yi : Fin k → E := fun u ↦ y (i, u)
  have hyi_ne : yi ≠ 0 := fun h0 ↦ hiu₀ (congrFun h0 u₀)
  have hPκ_yi : P_κ *ᵥ yi = 0 := by
    ext r
    have hmul : ((blockDiagMat (l := l) P_κ * Ghat.map (algebraMap F E)).submatrix id
        (Subtype.val : B → ι)) =
        blockDiagMat (l := l) P_κ *
          (Ghat.map (algebraMap F E)).submatrix id (Subtype.val : B → ι) := by
      ext p b; simp [Matrix.mul_apply]
    have h0 := congrFun hv (i, r)
    rw [hmul, ← Matrix.mulVec_mulVec] at h0
    change (blockDiagMat (l := l) P_κ *ᵥ y) (i, r) = 0 at h0
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, blockDiagMat_apply] at h0 ⊢
    rw [Finset.sum_eq_single i] at h0
    · simpa [yi] using h0
    · intro j _ hj; exact Finset.sum_eq_zero fun u _ ↦ by simp [Ne.symm hj]
    · simp
  have hyi_dual : yi ∈ P_κ.generatedBy.euclideanDual := by
    rw [← Matrix.checkedBy_eq_euclideanDual_generatedBy, Matrix.mem_checkedBy_iff]
    exact hPκ_yi
  have hdim : Module.finrank E P_κ.generatedBy = ℓ := by
    have := TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
      (Matrix.isGeneratorMatrix_generatedBy P_κ) hli
    simpa [Fintype.card_fin] using this.symm
  have hwt_ge : ℓ + 1 ≤ RankMetric.rankWeight F E yi := by
    have := hMRD.le_rankWeight_of_mem_euclideanDual F hyi_dual hyi_ne
    rwa [hdim] at this
  let Mi : Matrix B (Fin k) F := Matrix.of fun b u ↦ Ghat (i, u) b.1
  have hyi_eq : yi = v ᵥ* Mi.map (algebraMap F E) := by
    ext u
    simp [yi, y, Mi, Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm]
  have hwt_le : RankMetric.rankWeight F E yi ≤ ℓ := by
    calc RankMetric.rankWeight F E yi
        = RankMetric.rankWeight F E (v ᵥ* Mi.map (algebraMap F E)) := by rw [hyi_eq]
      _ ≤ RankMetric.rankWeight F E v := RankMetric.rankWeight_vecMul_map_le F v Mi
      _ ≤ Fintype.card B := RankMetric.rankWeight_le_card F E v
      _ = B.card := Fintype.card_coe B
      _ ≤ ℓ := hB
  omega

end MRDHelpers

/-! ### 2. Theorem 1 and Remark 2 (MRD-Based Secure Convertible Codes) -/

section MRDTheorems

variable {F E : Type*} [Field F] [Field E] [Algebra F E]
  [Fintype E] [MeasurableSpace E] [DiscreteMeasurableSpace E]

/-- **Theorem 1** (`thm:MRD`, `ITW_full_version.tex:945-972`):
for `λ^I ≥ λ^F`, let `P = [[I_{k^I - ℓ}, 0], P_κ]` where `P_κ` is a full-row-rank generator matrix
of a `[k^I, ℓ]` vector MRD code over `E / F`, and let `Ĝ^I, Ĝ^F` be base-field generator matrices
over `F`. Then the precoded convertible code satisfies `ℓ`-secrecy. -/
theorem thm_MRD {lI kI nI lF kF nF ℓ : ℕ} (hℓk : ℓ ≤ kI)
    (π : Fin lF × Fin kF ≃ Fin lI × Fin kI)
    {P_κ : Matrix (Fin ℓ) (Fin kI) E}
    (hMRD : RankMetric.IsVectorMRD F P_κ.generatedBy)
    (hli : LinearIndependent E P_κ.row)
    (GhatI : Matrix (Fin kI) (Fin nI) F) (GhatF : Matrix (Fin kF) (Fin nF) F) :
    HasEllSecrecy ℓ Prod.fst
      (initialCodewordsGe π (mrdPrecoderSecret E kI ℓ) P_κ
        (GhatI.map (algebraMap F E)) (GhatF.map (algebraMap F E)))
      (finalCodewordsGe π (mrdPrecoderSecret E kI ℓ) P_κ
        (GhatI.map (algebraMap F E)) (GhatF.map (algebraMap F E)))
      (uniformMsgKeyMeasure E (lI * (kI - ℓ)) (lI * ℓ)) := by
  have hP : HasTwoSidedInverse (Matrix.fromRows (mrdPrecoderSecret E kI ℓ) P_κ) :=
    hasTwoSidedInverse_mrdPrecoder hℓk hMRD hli
  refine lem_Gjointsecrecycondition π hP
    (GhatI.map (algebraMap F E)) (GhatF.map (algebraMap F E)) ?_
  intro B hB hrank
  have hjoint_map :
      jointGenGe π (GhatI.map (algebraMap F E)) (GhatF.map (algebraMap F E)) =
        (jointGenGe π GhatI GhatF).map (algebraMap F E) := by
    ext p (q | q)
    · simp only [jointGenGe_apply_inl, Matrix.map_apply]
      split_ifs <;> simp
    · simp only [jointGenGe_apply_inr, extFinalGen_apply, Matrix.map_apply]
      split_ifs <;> simp
  rw [hjoint_map] at hrank ⊢
  exact rank_blockDiag_mrd_mul_map_eq hMRD hli (jointGenGe π GhatI GhatF) hB hrank

/-- **Remark 2 (Secrecy for `λ^I < λ^F`)** (`rem:MRDdecod`, `ITW_full_version.tex:975-977`):
symmetric `ℓ`-secrecy of the MRD-precoded convertible code when `λ^F ≥ λ^I`. -/
theorem thm_MRD_lt {lI kI nI lF kF nF ℓ : ℕ} (hℓk : ℓ ≤ kF)
    (π : Fin lI × Fin kI ≃ Fin lF × Fin kF)
    {P_κ : Matrix (Fin ℓ) (Fin kF) E}
    (hMRD : RankMetric.IsVectorMRD F P_κ.generatedBy)
    (hli : LinearIndependent E P_κ.row)
    (GhatI : Matrix (Fin kI) (Fin nI) F) (GhatF : Matrix (Fin kF) (Fin nF) F) :
    HasEllSecrecy ℓ Prod.fst
      (initialCodewordsLt π (mrdPrecoderSecret E kF ℓ) P_κ
        (GhatI.map (algebraMap F E)) (GhatF.map (algebraMap F E)))
      (finalCodewordsLt π (mrdPrecoderSecret E kF ℓ) P_κ
        (GhatI.map (algebraMap F E)) (GhatF.map (algebraMap F E)))
      (uniformMsgKeyMeasure E (lF * (kF - ℓ)) (lF * ℓ)) := by
  have hP : HasTwoSidedInverse (Matrix.fromRows (mrdPrecoderSecret E kF ℓ) P_κ) :=
    hasTwoSidedInverse_mrdPrecoder hℓk hMRD hli
  refine lem_Gjointsecrecycondition_general π hP
    (GhatI.map (algebraMap F E)) (GhatF.map (algebraMap F E)) ?_
  intro B hB hrank
  have hjoint_map :
      jointGenLt π (GhatI.map (algebraMap F E)) (GhatF.map (algebraMap F E)) =
        (jointGenLt π GhatI GhatF).map (algebraMap F E) := by
    ext p (q | q)
    · simp only [jointGenLt_apply_inl, extInitialGen_apply, Matrix.map_apply]
      split_ifs <;> simp
    · simp only [jointGenLt_apply_inr, Matrix.map_apply]
      split_ifs <;> simp
  rw [hjoint_map] at hrank ⊢
  exact rank_blockDiag_mrd_mul_map_eq hMRD hli (jointGenLt π GhatI GhatF) hB hrank

/-- **Remark 2 (Merge Regime Full Security)** (`rem:MRDdecod`, `ITW_full_version.tex:975-977`):
in the merge regime (`λ^F = 1`, `k^F = λ^I k^I`), if `Ĝ^I` and `Ĝ^F` generate MDS codes over `F`
and `P_κ` generates a `[k^I, ℓ]` MRD code over `E / F`, then the MRD-precoded code is an
`(ℓ, λ^I (k^I - ℓ))`-secure convertible code (both decoding property and `ℓ`-secrecy). -/
theorem thm_MRD_secureConvertible_merge [DecidableEq F]
    {lI kI nI nF ℓ : ℕ} (hℓk : ℓ ≤ kI)
    {P_κ : Matrix (Fin ℓ) (Fin kI) E}
    (hMRD : RankMetric.IsVectorMRD F P_κ.generatedBy)
    (hli : LinearIndependent E P_κ.row)
    {GhatI : Matrix (Fin kI) (Fin nI) F}
    (hMDS_I : TauCeti.IsMDS GhatI.generatedBy) (hli_I : LinearIndependent F GhatI.row)
    {GhatF : Matrix (Fin (lI * kI)) (Fin nF) F}
    (hMDS_F : TauCeti.IsMDS GhatF.generatedBy) (hli_F : LinearIndependent F GhatF.row) :
    IsSecureConvertibleEncoding kI (lI * kI) ℓ
      Prod.fst
      (fun (i : Fin lI) (ω : (Fin (lI * (kI - ℓ)) → E) × (Fin (lI * ℓ) → E)) (a : Fin (kI - ℓ)) ↦
        ω.1 (finProdFinEquiv (i, a)))
      (fun (_ : Fin 1) (ω : (Fin (lI * (kI - ℓ)) → E) × (Fin (lI * ℓ) → E)) ↦ ω.1)
      (initialCodewordsGe (mergePartitionEquiv lI kI) (mrdPrecoderSecret E kI ℓ) P_κ
        (GhatI.map (algebraMap F E)) (GhatF.map (algebraMap F E)))
      (finalCodewordsGe (mergePartitionEquiv lI kI) (mrdPrecoderSecret E kI ℓ) P_κ
        (GhatI.map (algebraMap F E)) (GhatF.map (algebraMap F E)))
      (uniformMsgKeyMeasure E (lI * (kI - ℓ)) (lI * ℓ)) := by
  classical
  rw [isSecureConvertibleEncoding_iff]
  refine ⟨?_, thm_MRD hℓk (mergePartitionEquiv lI kI) hMRD hli GhatI GhatF⟩
  exact hasDecodingProperty_merge
    (hasTwoSidedInverse_mrdPrecoder hℓk hMRD hli)
    (isMDS_generatedBy_map_algebraMap hMDS_I hli_I)
    (linearIndependent_row_map_algebraMap hli_I)
    (isMDS_generatedBy_map_algebraMap hMDS_F hli_F)
    (linearIndependent_row_map_algebraMap hli_F)

/-- **Remark 2 (Split Regime Full Security)** (`rem:MRDdecod`, `ITW_full_version.tex:975-977`):
in the split regime (`λ^I = 1`, `k^I = λ^F k^F`), if `Ĝ^I` and `Ĝ^F` generate MDS codes over `F`
and `P_κ` generates a `[k^F, ℓ]` MRD code over `E / F`, then the MRD-precoded code is an
`(ℓ, λ^F (k^F - ℓ))`-secure convertible code (both decoding property and `ℓ`-secrecy). -/
theorem thm_MRD_secureConvertible_split [DecidableEq F]
    {lF kF nI nF ℓ : ℕ} (hℓk : ℓ ≤ kF)
    {P_κ : Matrix (Fin ℓ) (Fin kF) E}
    (hMRD : RankMetric.IsVectorMRD F P_κ.generatedBy)
    (hli : LinearIndependent E P_κ.row)
    {GhatI : Matrix (Fin (lF * kF)) (Fin nI) F}
    (hMDS_I : TauCeti.IsMDS GhatI.generatedBy) (hli_I : LinearIndependent F GhatI.row)
    {GhatF : Matrix (Fin kF) (Fin nF) F}
    (hMDS_F : TauCeti.IsMDS GhatF.generatedBy) (hli_F : LinearIndependent F GhatF.row) :
    IsSecureConvertibleEncoding (lF * kF) kF ℓ
      Prod.fst
      (fun (_ : Fin 1) (ω : (Fin (lF * (kF - ℓ)) → E) × (Fin (lF * ℓ) → E)) ↦ ω.1)
      (fun (j : Fin lF) (ω : (Fin (lF * (kF - ℓ)) → E) × (Fin (lF * ℓ) → E)) (a : Fin (kF - ℓ)) ↦
        ω.1 (finProdFinEquiv (j, a)))
      (initialCodewordsLt (splitPartitionEquiv lF kF) (mrdPrecoderSecret E kF ℓ) P_κ
        (GhatI.map (algebraMap F E)) (GhatF.map (algebraMap F E)))
      (finalCodewordsLt (splitPartitionEquiv lF kF) (mrdPrecoderSecret E kF ℓ) P_κ
        (GhatI.map (algebraMap F E)) (GhatF.map (algebraMap F E)))
      (uniformMsgKeyMeasure E (lF * (kF - ℓ)) (lF * ℓ)) := by
  classical
  rw [isSecureConvertibleEncoding_iff]
  refine ⟨?_, thm_MRD_lt hℓk (splitPartitionEquiv lF kF) hMRD hli GhatI GhatF⟩
  exact hasDecodingProperty_split
    (hasTwoSidedInverse_mrdPrecoder hℓk hMRD hli)
    (isMDS_generatedBy_map_algebraMap hMDS_I hli_I)
    (linearIndependent_row_map_algebraMap hli_I)
    (isMDS_generatedBy_map_algebraMap hMDS_F hli_F)
    (linearIndependent_row_map_algebraMap hli_F)

end MRDTheorems

/-! ### 3. Concrete Non-Vacuity Witness Over $\mathbb{F}_8 / \mathbb{F}_2$ -/

section MRDWitness

private lemma isMDS_singleParityCheck (k : ℕ) (hk : 1 ≤ k) :
    let G : Matrix (Fin k) (Fin (k + 1)) (ZMod 2) :=
      Matrix.of fun i j ↦ if j.1 = i.1 ∨ j.1 = k then 1 else 0
    TauCeti.IsMDS G.generatedBy ∧ LinearIndependent (ZMod 2) G.row := by
  intro G
  have hli : LinearIndependent (ZMod 2) G.row := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hi := congrFun hg ⟨i.1, by omega⟩
    have hsum : (∑ x : Fin k, g x * G x ⟨i.1, by omega⟩) = g i := by
      rw [Finset.sum_eq_single i]
      · simp [G]
      · intro x _ hx
        have h1 : i.1 ≠ x.1 := fun h ↦ hx (Fin.ext h.symm)
        have h2 : i.1 ≠ k := by omega
        simp [G, h1, h2]
      · simp
    simpa [Finset.sum_apply, mul_comm, hsum] using hi
  have hdim : Module.finrank (ZMod 2) G.generatedBy = k := by
    have := TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
      (Matrix.isGeneratorMatrix_generatedBy G) hli
    simpa [Fintype.card_fin] using this.symm
  have hne : G.generatedBy ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hdim
    omega
  refine ⟨?_, hli⟩
  rw [TauCeti.isMDS_iff_forall_ncard_support_gt hne]
  intro x hx hxne
  rw [hdim, Fintype.card_fin]
  rcases Matrix.mem_generatedBy_iff.mp hx with ⟨a, rfl⟩
  have hcoord : ∀ i : Fin k, (a ᵥ* G) ⟨i.1, by omega⟩ = a i := fun i ↦ by
    simp only [Matrix.vecMul, dotProduct]
    rw [Finset.sum_eq_single i]
    · simp [G]
    · intro x _ hx
      have h1 : i.1 ≠ x.1 := fun h ↦ hx (Fin.ext h.symm)
      have h2 : i.1 ≠ k := by omega
      simp [G, h1, h2]
    · simp
  have hlast : (a ᵥ* G) ⟨k, by omega⟩ = ∑ i : Fin k, a i := by
    simp [Matrix.vecMul, dotProduct, G]
  have ha_ne : a ≠ 0 := fun h0 ↦ hxne (by rw [h0, Matrix.zero_vecMul])
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin k, a i₀ ≠ 0 := Function.ne_iff.mp ha_ne
  by_cases hother : ∃ i₁ : Fin k, i₁ ≠ i₀ ∧ a i₁ ≠ 0
  · rcases hother with ⟨i₁, hne1, hi₁⟩
    have hsub : ({⟨i₀.1, by omega⟩, ⟨i₁.1, by omega⟩} : Finset (Fin (k + 1))) ⊆
        Finset.univ.filter fun j : Fin (k + 1) ↦ (a ᵥ* G) j ≠ 0 := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hcoord]; exact hi₀⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hcoord]; exact hi₁⟩
    have hcard : 2 ≤ (Finset.univ.filter fun j : Fin (k + 1) ↦ (a ᵥ* G) j ≠ 0).card := by
      have hpair : ({⟨i₀.1, by omega⟩, ⟨i₁.1, by omega⟩} : Finset (Fin (k + 1))).card = 2 :=
        Finset.card_pair (fun h ↦ hne1 (Fin.ext (congrArg Fin.val h).symm))
      have hle := Finset.card_le_card hsub
      omega
    have hsupp_eq : Function.support (a ᵥ* G) =
        ↑(Finset.univ.filter fun j : Fin (k + 1) ↦ (a ᵥ* G) j ≠ 0) := by
      ext j; simp [Function.mem_support]
    rw [hsupp_eq, Set.ncard_coe_finset]
    omega
  · push Not at hother
    have hsum_eq : ∑ i : Fin k, a i = a i₀ := by
      rw [Finset.sum_eq_single i₀]
      · intro i _ hi; exact hother i hi
      · simp
    have hsub : ({⟨i₀.1, by omega⟩, ⟨k, by omega⟩} : Finset (Fin (k + 1))) ⊆
        Finset.univ.filter fun j : Fin (k + 1) ↦ (a ᵥ* G) j ≠ 0 := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hcoord]; exact hi₀⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hlast, hsum_eq]; exact hi₀⟩
    have hcard : 2 ≤ (Finset.univ.filter fun j : Fin (k + 1) ↦ (a ᵥ* G) j ≠ 0).card := by
      have hpair : ({⟨i₀.1, by omega⟩, ⟨k, by omega⟩} : Finset (Fin (k + 1))).card = 2 :=
        Finset.card_pair (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
      have hle := Finset.card_le_card hsub
      omega
    have hsupp_eq : Function.support (a ᵥ* G) =
        ↑(Finset.univ.filter fun j : Fin (k + 1) ↦ (a ᵥ* G) j ≠ 0) := by
      ext j; simp [Function.mem_support]
    rw [hsupp_eq, Set.ncard_coe_finset]
    omega

/-- Concrete non-vacuity witness for Theorem 1 and Remark 2: a `(1, 4)`-secure `[4, 3; 7, 6]`
merge-regime (`λ^I = 2, λ^F = 1`) convertible code over `E / ZMod 2` (`[E : ZMod 2] = 3`) built
from a `[3, 1]` Gabidulin MRD precoder and single-parity-check MDS codes over `ZMod 2`. -/
theorem exists_MRD_secureConvertible_witness_zmod_two :
    ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : DecidableEq E)
      (_ : MeasurableSpace E) (_ : DiscreteMeasurableSpace E) (_ : Algebra (ZMod 2) E)
      (P_κ : Matrix (Fin 1) (Fin 3) E)
      (GhatI : Matrix (Fin 3) (Fin 4) (ZMod 2))
      (GhatF : Matrix (Fin (2 * 3)) (Fin 7) (ZMod 2)),
      Module.finrank (ZMod 2) E = 3 ∧
      RankMetric.IsVectorMRD (ZMod 2) P_κ.generatedBy ∧
      LinearIndependent E P_κ.row ∧
      IsSecureConvertibleEncoding 3 (2 * 3) 1
        Prod.fst
        (fun (i : Fin 2) (ω : (Fin (2 * (3 - 1)) → E) × (Fin (2 * 1) → E)) (a : Fin (3 - 1)) ↦
          ω.1 (finProdFinEquiv (i, a)))
        (fun (_ : Fin 1) (ω : (Fin (2 * (3 - 1)) → E) × (Fin (2 * 1) → E)) ↦ ω.1)
        (initialCodewordsGe (mergePartitionEquiv 2 3) (mrdPrecoderSecret E 3 1) P_κ
          (GhatI.map (algebraMap (ZMod 2) E)) (GhatF.map (algebraMap (ZMod 2) E)))
        (finalCodewordsGe (mergePartitionEquiv 2 3) (mrdPrecoderSecret E 3 1) P_κ
          (GhatI.map (algebraMap (ZMod 2) E)) (GhatF.map (algebraMap (ZMod 2) E)))
        (uniformMsgKeyMeasure E (2 * (3 - 1)) (2 * 1)) := by
  classical
  obtain ⟨E, hField, hFin, hDec, hAlg, C, hfin, hdim, hMRD, -, -, -⟩ :=
    RankMetric.exists_isVectorMRD_and_euclideanDual_zmod_two
  let _ : Field E := hField
  let _ : Fintype E := hFin
  let _ : DecidableEq E := hDec
  let _ : Algebra (ZMod 2) E := hAlg
  let _ : MeasurableSpace E := ⊤
  have _ : DiscreteMeasurableSpace E := ⟨fun _ ↦ trivial⟩
  obtain ⟨P₀, hgen₀, hli₀⟩ := TauCeti.LinearCode.exists_isGeneratorMatrix C
  let P_κ : Matrix (Fin 1) (Fin 3) E := P₀.submatrix (finCongr hdim.symm) id
  have hgen : P_κ.generatedBy = C := by
    rw [← (TauCeti.LinearCode.isGeneratorMatrix_def C P₀).mp hgen₀]
    apply le_antisymm <;> rw [Matrix.generatedBy_le_iff]
    · intro r; exact Matrix.row_mem_generatedBy P₀ (finCongr hdim.symm r)
    · intro r
      have hr : P₀.row r = P_κ.row (finCongr hdim r) := by ext c; simp [P_κ]
      rw [hr]
      exact Matrix.row_mem_generatedBy P_κ (finCongr hdim r)
  have hli : LinearIndependent E P_κ.row := hli₀.comp _ (finCongr hdim.symm).injective
  have hMRD' : RankMetric.IsVectorMRD (ZMod 2) P_κ.generatedBy := hgen ▸ hMRD
  let GhatI : Matrix (Fin 3) (Fin 4) (ZMod 2) :=
    Matrix.of fun i j ↦ if j.1 = i.1 ∨ j.1 = 3 then 1 else 0
  let GhatF : Matrix (Fin (2 * 3)) (Fin 7) (ZMod 2) :=
    Matrix.of fun i j ↦ if j.1 = i.1 ∨ j.1 = 6 then 1 else 0
  have hI := isMDS_singleParityCheck 3 (by omega)
  have hF := isMDS_singleParityCheck 6 (by omega)
  exact ⟨E, hField, hFin, hDec, ⊤, ⟨fun _ ↦ trivial⟩, hAlg, P_κ, GhatI, GhatF,
    hfin, hMRD', hli,
    thm_MRD_secureConvertible_merge (by omega) hMRD' hli hI.1 hI.2 hF.1 hF.2⟩

end MRDWitness

end Papers.arxiv_2610_34863

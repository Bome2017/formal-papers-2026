module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose Marie Antonio Miñoza, "UltraLIF: Fully
   Differentiable Spiking Neural Networks via Ultradiscretization and Max-Plus Algebra",
   arXiv:2602.11206 (v1), https://arxiv.org/abs/2602.11206v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.HyperplaneArrangement.Regions
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Papers.arxiv_2602_11206.Defs
public import Papers.arxiv_2602_11206.GeneralPosition
public import Papers.arxiv_2602_11206.TropicalExpressivity

import PaperLib.Geometry.HyperplaneArrangement.Zuev
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Zonotope Volume, Capacity Lower Bound, and Rank-Deficit Analysis for UltraLIF

Formalizes the zonotope volume and capacity lower bound results
(`\label{thm:app-zonotope-expressivity}`, second part, and `\label{cor:app-capacity-lower-bound}`)
from Appendix C.3.3 of `arXiv:2602.11206v1` under standard Lean axioms:

1. **Zonotope volume and capacity lower bound**: if `n ≤ h` and `Matrix.rank (Matrix.of W) = n`,
then
   `0 < MeasureTheory.volume (weightZonotope W)` and
   `2 ^ n ≤ Fintype.card (FaceOfDim (neuronArrangement W τ₀) n)`.
2. **Rank-deficit characterizations and counterexample**: `volume (weightZonotope W) = 0` holds iff
   `Matrix.rank (Matrix.of W) < n`, forcing `< 2 ^ n` regions when `h = n` or
   `Matrix.rank (Matrix.of W) ≤ 1`, whereas for `n = 3` and `rank = 2` one can have zero volume
   yet `56 ≥ 2 ^ 3` regions (`rankDeficitWitness`).

## Main declarations

- `Papers.arxiv_2602_11206.volume_weightZonotope_pos_of_rank_eq`,
  `Papers.arxiv_2602_11206.two_pow_le_card_faceOfDim_of_rank_eq`,
  `Papers.arxiv_2602_11206.capacity_lower_bound`: positive zonotope volume and `2 ^ n` region
  capacity lower bound under full column rank.
- `Papers.arxiv_2602_11206.volume_weightZonotope_eq_zero_of_rank_lt`,
  `Papers.arxiv_2602_11206.rank_lt_of_volume_weightZonotope_eq_zero`,
  `Papers.arxiv_2602_11206.card_faceOfDim_lt_two_pow_of_volume_zero_of_eq`,
  `Papers.arxiv_2602_11206.card_faceOfDim_le_succ_of_rank_le_one`,
  `Papers.arxiv_2602_11206.rankDeficitWitness`,
  `Papers.arxiv_2602_11206.rankDeficitWitness_properties`: rank-deficit bounds and `Fin 3 → ℝ`
  counterexample witness.

## Source correspondence

Compiled source: `main_arxiv.tex` (`arXiv:2602.11206v1`):
- Appendix C.3.3:
  `volume_weightZonotope_pos_of_rank_eq`, `two_pow_le_card_faceOfDim_of_rank_eq`,
  `capacity_lower_bound`.

## Formalization Notes

- Appendix C.3.3 (`main_arxiv.tex:839`, proof of Theorem `thm:app-zonotope-expressivity`): the
  parenthetical remark states that when `vol_n(Z) = 0`, the arrangement has `R < 2^n` (at most
  linear in `h`). While `vol_n(Z) = 0` holds iff `rank(W) < n` and forces `R < 2^n` when `h = n`
  or `rank(W) ≤ 1` (`R ≤ h + 1`), for `n ≥ 3` and `2 ≤ rank(W) < n` one can have `vol_n(Z) = 0`
  yet `R ≥ 2^n` (witnessed by `rankDeficitWitness` in `ℝ³` with `h = 10`, `rank = 2`,
  `vol_3(Z) = 0`, and `56 ≥ 2^3` regions). See `README.md#formalization-notes`.
-/

public section

open scoped Finset Function

namespace Papers.arxiv_2602_11206

private lemma det_ne_zero_of_linearIndependent_rows {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hli : LinearIndependent ℝ M.row) : M.det ≠ 0 := by
  choose v hv using fun j : Fin n ↦ hli.mulVec_surjective (Pi.single j 1)
  let N : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ v j i
  have hMN : M * N = 1 := by
    ext i j
    have hcongr := congrFun (hv j) i
    simp only [Matrix.mulVec, dotProduct] at hcongr
    simpa [Matrix.mul_apply, Matrix.one_apply, Pi.single_apply, eq_comm, N] using hcongr
  have hdet := congrArg Matrix.det hMN
  rw [Matrix.det_mul, Matrix.det_one] at hdet
  exact left_ne_zero_of_mul_eq_one hdet

private lemma finrank_ker_eq_pred {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {f : V →ₗ[ℝ] ℝ} (hf : f ≠ 0) :
    Module.finrank ℝ (LinearMap.ker f) + 1 = Module.finrank ℝ V := by
  obtain ⟨v, hv⟩ : ∃ v : V, f v ≠ 0 := by
    by_contra h; push Not at h; exact hf (LinearMap.ext h)
  have htop : LinearMap.range f = ⊤ := Submodule.eq_top_iff'.mpr fun r ↦
    ⟨(r / f v) • v, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [htop, finrank_top, Module.finrank_self] at hrn
  omega

private lemma faceDim_eq_finrank_of_isOpen {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {U : Set V} (hne : U.Nonempty) (hopen : IsOpen U) :
    HyperplaneArrangement.faceDim U = Module.finrank ℝ V := by
  obtain ⟨x, hx⟩ := hne
  have htop : vectorSpan ℝ U = ⊤ := by
    rw [eq_top_iff]; intro v _
    have ht : Filter.Tendsto (fun t : ℝ ↦ x + t • v) (nhds 0) (nhds (x + (0 : ℝ) • v)) :=
      tendsto_const_nhds.add (continuous_id.continuousAt.tendsto.smul tendsto_const_nhds)
    rw [zero_smul, add_zero] at ht
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen x hx
    obtain ⟨δ, hδ, hδball⟩ := Metric.tendsto_nhds_nhds.mp ht r hr
    have hmem : x + (δ / 2) • v ∈ U := hball (hδball
      (by simp only [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ), half_lt_self hδ]))
    have htv : (δ / 2) • v ∈ vectorSpan ℝ U := by
      simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ hmem hx
    have hsm := (vectorSpan ℝ U).smul_mem (δ / 2)⁻¹ htv
    rwa [smul_smul, inv_mul_cancel₀ (half_pos hδ).ne', one_smul] at hsm
  rw [HyperplaneArrangement.faceDim_def, htop, finrank_top]

private lemma isOpen_faceAt_of_ne_zero {ι V : Type*} [Finite ι] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (w : V)
    (hne : ∀ i : ι, A i ≠ 0 → HyperplaneArrangement.eval (A i) w ≠ 0) :
    IsOpen (HyperplaneArrangement.faceAt A w).1 := by
  classical
  let I_nz := {i : ι // A i ≠ 0}
  have heq : (HyperplaneArrangement.faceAt A w).1 =
      ⋂ i : I_nz, {v : V | SignType.sign (HyperplaneArrangement.eval (A i.1) v) =
        SignType.sign (HyperplaneArrangement.eval (A i.1) w)} := by
    ext v
    simp only [HyperplaneArrangement.coe_faceAt, HyperplaneArrangement.mem_faceOfPoint_iff,
      funext_iff, HyperplaneArrangement.signVector_apply, Set.mem_iInter, Set.mem_ofPred_eq]
    refine ⟨fun h i ↦ h i.1, fun h i ↦ ?_⟩
    by_cases hi : A i = 0
    · simp [HyperplaneArrangement.eval_def, hi]
    · exact h ⟨i, hi⟩
  rw [heq]
  refine isOpen_iInter_of_finite fun i ↦ ?_
  have hcont : Continuous (fun v : V ↦ HyperplaneArrangement.eval (A i.1) v) := by
    simp_rw [HyperplaneArrangement.eval_def]
    exact (A i.1).1.continuous_of_finiteDimensional.sub continuous_const
  rcases lt_or_gt_of_ne (hne i.1 i.2) with hlt | hgt
  · have hs : {v : V | SignType.sign (HyperplaneArrangement.eval (A i.1) v) =
        SignType.sign (HyperplaneArrangement.eval (A i.1) w)} =
        (fun v : V ↦ HyperplaneArrangement.eval (A i.1) v) ⁻¹' Set.Iio 0 := by
      ext v
      simp [sign_neg hlt, sign_eq_neg_one_iff]
    rw [hs]; exact isOpen_Iio.preimage hcont
  · have hs : {v : V | SignType.sign (HyperplaneArrangement.eval (A i.1) v) =
        SignType.sign (HyperplaneArrangement.eval (A i.1) w)} =
        (fun v : V ↦ HyperplaneArrangement.eval (A i.1) v) ⁻¹' Set.Ioi 0 := by
      ext v
      simp [sign_pos hgt, sign_eq_one_iff]
    rw [hs]; exact isOpen_Ioi.preimage hcont

/-! ### Zonotope positivity, `2^n` capacity lower bound, and rank-deficit analysis -/

/-- **Zonotope Positivity under Full Row Rank** (`thm:app-zonotope-expressivity`): if `n ≤ h` and
`Matrix.rank (Matrix.of W) = n`, then the weight zonotope `weightZonotope W` has strictly positive
`n`-dimensional Lebesgue measure. -/
theorem volume_weightZonotope_pos_of_rank_eq {h n : ℕ} (W : Fin h → Fin n → ℝ)
    (hrank : Matrix.rank (Matrix.of W) = n) :
    0 < MeasureTheory.volume (weightZonotope W) := by
  classical
  obtain ⟨κ, a, ha_inj, hspan, hli⟩ := exists_linearIndependent' ℝ W
  have : Finite κ := Finite.of_injective a ha_inj
  let _ : Fintype κ := Fintype.ofFinite κ
  have hfin_span : Module.finrank ℝ (Submodule.span ℝ (Set.range (W ∘ a))) = n := by
    have hrow : Set.range (Matrix.of W).row = Set.range W := rfl
    rw [hspan, ← hrow, ← Matrix.rank_eq_finrank_span_row (Matrix.of W)]
    exact hrank
  have hcard_κ : Fintype.card κ = n := by
    have hfin_κ := finrank_span_eq_card hli
    rw [hfin_span] at hfin_κ
    exact hfin_κ.symm
  let eκ : Fin n ≃ κ := (Fintype.equivFinOfCardEq hcard_κ).symm
  let e : Fin n ↪ Fin h := ⟨a ∘ eκ, ha_inj.comp eκ.injective⟩
  have hli_e : LinearIndependent ℝ (W ∘ e) := hli.comp eκ eκ.injective
  let b : Module.Basis (Fin n) ℝ (Fin n → ℝ) :=
    basisOfLinearIndependentOfCardEqFinrank' (W ∘ e) hli_e (by simp)
  have hb_coe : (⇑b : Fin n → Fin n → ℝ) = W ∘ e := by
    ext i j
    simp [b, coe_basisOfLinearIndependentOfCardEqFinrank']
  have hsub : _root_.parallelepiped (⇑b) ⊆ weightZonotope W := by
    intro x hx
    rw [mem_parallelepiped_iff] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    rw [mem_weightZonotope_iff]
    refine ⟨Function.extend e t 0, fun i ↦ ?_, ?_⟩
    · by_cases hi : i ∈ Set.range e
      · obtain ⟨k, rfl⟩ := hi
        rw [e.injective.extend_apply]
        exact ⟨ht.1 k, ht.2 k⟩
      · rw [Function.extend_apply' _ _ _ hi]
        exact ⟨le_rfl, zero_le_one⟩
    · have hsum_img : ∑ i ∈ Finset.univ.image e, Function.extend e t 0 i • W i =
          ∑ k : Fin n, Function.extend e t 0 (e k) • W (e k) :=
        Finset.sum_image (fun k₁ _ k₂ _ hk ↦ e.injective hk)
      have hsum : ∑ i : Fin h, Function.extend e t 0 i • W i =
          ∑ k : Fin n, Function.extend e t 0 (e k) • W (e k) := by
        rw [← hsum_img]
        symm
        refine Finset.sum_subset (Finset.subset_univ (Finset.univ.image e)) fun i _ hi ↦ ?_
        have hnot : i ∉ Set.range e := fun ⟨k, hk⟩ ↦
          hi (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hk⟩)
        rw [Function.extend_apply' _ _ _ hnot, Pi.zero_apply, zero_smul]
      rw [hsum]
      simp_rw [e.injective.extend_apply, hb_coe, Function.comp_apply]
  have hvol_eq : (Pi.basisFun ℝ (Fin n)).addHaar = MeasureTheory.volume := by
    rw [Module.Basis.addHaar_def, Module.Basis.parallelepiped_basisFun,
      MeasureTheory.addHaarMeasure_eq_volume_pi]
  have hdet_ne : (Pi.basisFun ℝ (Fin n)).det (⇑b) ≠ 0 := by
    rw [Module.Basis.det_apply, hb_coe]
    have hmat : ((Pi.basisFun ℝ (Fin n)).toMatrix (W ∘ e)) = (Matrix.of (W ∘ e)).transpose := by
      ext i j
      simp [Module.Basis.toMatrix_apply]
    rw [hmat, Matrix.det_transpose]
    exact det_ne_zero_of_linearIndependent_rows (Matrix.of (W ∘ e)) hli_e
  have hpar_pos : 0 < MeasureTheory.volume (_root_.parallelepiped (⇑b)) := by
    rw [← hvol_eq, MeasureTheory.Measure.addHaar_parallelepiped]
    exact ENNReal.ofReal_pos.mpr (abs_pos.mpr hdet_ne)
  exact hpar_pos.trans_le (MeasureTheory.measure_mono hsub)

/-- **Exponential Region Lower Bound under Full Row Rank** (`thm:app-zonotope-expressivity`):
if `Matrix.rank (Matrix.of W) = n`, then the arrangement `{w_jᵀ x = log τ₀}_{j ∈ Fin h}` has at
least `2 ^ n` full-dimensional regions. -/
theorem two_pow_le_card_faceOfDim_of_rank_eq {h n : ℕ} (W : Fin h → Fin n → ℝ) (τ₀ : ℝ)
    (hrank : Matrix.rank (Matrix.of W) = n) :
    2 ^ n ≤ Fintype.card (HyperplaneArrangement.FaceOfDim (neuronArrangement W τ₀) n) := by
  classical
  cases n with
  | zero =>
    have hne : Nonempty (HyperplaneArrangement.FaceOfDim (neuronArrangement W τ₀) 0) :=
      ⟨⟨HyperplaneArrangement.faceAt (neuronArrangement W τ₀) 0,
        le_antisymm (by
          have := HyperplaneArrangement.faceDim_le_finrank
            (HyperplaneArrangement.faceAt (neuronArrangement W τ₀) 0).1
          simpa [Module.finrank_fin_fun] using this) (Nat.zero_le _)⟩⟩
    simpa using Nat.succ_le_of_lt
      (Fintype.card_pos (α := HyperplaneArrangement.FaceOfDim (neuronArrangement W τ₀) 0))
  | succ n' =>
    obtain ⟨κ, a, ha_inj, hspan, hli⟩ := exists_linearIndependent' ℝ W
    have : Finite κ := Finite.of_injective a ha_inj
    let _ : Fintype κ := Fintype.ofFinite κ
    have hfin_span : Module.finrank ℝ (Submodule.span ℝ (Set.range (W ∘ a))) = n' + 1 := by
      have hrow : Set.range (Matrix.of W).row = Set.range W := rfl
      rw [hspan, ← hrow, ← Matrix.rank_eq_finrank_span_row (Matrix.of W)]
      exact hrank
    have hcard_κ : Fintype.card κ = n' + 1 := by
      have hfin_κ := finrank_span_eq_card hli
      rw [hfin_span] at hfin_κ
      exact hfin_κ.symm
    let eκ : Fin (n' + 1) ≃ κ := (Fintype.equivFinOfCardEq hcard_κ).symm
    let e : Fin (n' + 1) ↪ Fin h := ⟨a ∘ eκ, ha_inj.comp eκ.injective⟩
    have hli_e : LinearIndependent ℝ (W ∘ e) := hli.comp eκ eκ.injective
    let A_sub := (neuronArrangement W τ₀) ∘ e
    have hgp_sub : IsGeneralPosition (W ∘ e) (Real.log τ₀) := by
      rw [isGeneralPosition_iff]
      refine ⟨fun m hm e' ↦ hli_e.comp e' e'.injective, fun e' ↦ ?_⟩
      have hcard := Fintype.card_le_of_injective e' e'.injective
      simp only [Fintype.card_fin] at hcard
      omega
    have hcard_sub : Fintype.card (HyperplaneArrangement.FaceOfDim A_sub (n' + 1)) =
        2 ^ (n' + 1) := by
      have hzas := (isGeneralPosition_iff_card_faceOfDim_eq (by omega) (W ∘ e) τ₀).mp hgp_sub
      have hbound : regionCountBound (n' + 1) (n' + 1) = 2 ^ (n' + 1) := by
        simp [regionCountBound_def, Nat.sum_range_choose]
      exact hzas.trans hbound
    let I_lin := {j : Fin h // (neuronArrangement W τ₀ j).1 ≠ 0}
    have hdense := dense_compl_iUnion_hyperplanes
      (fun q : I_lin ↦ (neuronArrangement W τ₀ q.1).1) (fun q ↦ q.2)
      (fun q ↦ (neuronArrangement W τ₀ q.1).2)
    have hsurj : ∃ φ : HyperplaneArrangement.FaceOfDim A_sub (n' + 1) →
        HyperplaneArrangement.FaceOfDim (neuronArrangement W τ₀) (n' + 1),
        Function.Injective φ := by
      have hex : ∀ G : HyperplaneArrangement.FaceOfDim A_sub (n' + 1),
          ∃ F : HyperplaneArrangement.FaceOfDim (neuronArrangement W τ₀) (n' + 1),
            HyperplaneArrangement.coarsenFace (neuronArrangement W τ₀) e F.1 = G.1 := by
        intro G
        have hOpenG : IsOpen G.1.1 :=
          HyperplaneArrangement.isOpen_faceOfDim A_sub
            ⟨G.1, G.2.trans (Module.finrank_fin_fun ℝ).symm⟩
        obtain ⟨x, hxG, hx_av⟩ := hdense.inter_open_nonempty G.1.1 hOpenG G.1.2.1
        have hx_nz : ∀ j : Fin h, neuronArrangement W τ₀ j ≠ 0 →
            HyperplaneArrangement.eval (neuronArrangement W τ₀ j) x ≠ 0 := by
          intro j hj
          by_cases hj1 : (neuronArrangement W τ₀ j).1 = 0
          · have hj2 : (neuronArrangement W τ₀ j).2 ≠ 0 := fun h2 ↦
              hj (Prod.ext hj1 h2)
            rw [HyperplaneArrangement.eval_def, hj1, LinearMap.zero_apply, zero_sub, neg_ne_zero]
            exact hj2
          · rw [HyperplaneArrangement.eval_def, sub_ne_zero]
            exact hx_av ⟨j, hj1⟩
        refine ⟨⟨HyperplaneArrangement.faceAt (neuronArrangement W τ₀) x,
          (faceDim_eq_finrank_of_isOpen
            (HyperplaneArrangement.faceOfPoint_nonempty (neuronArrangement W τ₀) x)
            (isOpen_faceAt_of_ne_zero (neuronArrangement W τ₀) x hx_nz)).trans
            (Module.finrank_fin_fun ℝ)⟩, ?_⟩
        rw [HyperplaneArrangement.coarsenFace_faceAt]
        exact HyperplaneArrangement.faceAt_eq_of_mem hxG
      choose φ hφ using hex
      refine ⟨φ, fun G₁ G₂ heq ↦ HyperplaneArrangement.FaceOfDim.ext ?_⟩
      rw [← hφ G₁, ← hφ G₂, heq]
    obtain ⟨φ, hφ_inj⟩ := hsurj
    calc 2 ^ (n' + 1) = Fintype.card (HyperplaneArrangement.FaceOfDim A_sub (n' + 1)) :=
          hcard_sub.symm
      _ ≤ Fintype.card (HyperplaneArrangement.FaceOfDim (neuronArrangement W τ₀) (n' + 1)) :=
          Fintype.card_le_of_injective φ hφ_inj

/-- **Capacity Lower Bound** (`cor:app-capacity-lower-bound`): if `n ≤ h` and `W` has full column
rank `n` (so `weightZonotope W` has positive `n`-dimensional volume), then the tropical UltraLIF
arrangement achieves at least `2 ^ n` linear regions. -/
theorem capacity_lower_bound {h n : ℕ} (W : Fin h → Fin n → ℝ) (τ₀ : ℝ)
    (_ : n ≤ h) (hrank : Matrix.rank (Matrix.of W) = n) :
    0 < MeasureTheory.volume (weightZonotope W) ∧
      2 ^ n ≤ Fintype.card (HyperplaneArrangement.FaceOfDim (neuronArrangement W τ₀) n) :=
  ⟨volume_weightZonotope_pos_of_rank_eq W hrank,
   two_pow_le_card_faceOfDim_of_rank_eq W τ₀ hrank⟩

/-- If `Matrix.rank (Matrix.of W) < n`, then `weightZonotope W` lies in a proper linear subspace
of `ℝⁿ` and hence has zero Lebesgue volume. -/
theorem volume_weightZonotope_eq_zero_of_rank_lt {h n : ℕ} (W : Fin h → Fin n → ℝ)
    (hrank : Matrix.rank (Matrix.of W) < n) :
    MeasureTheory.volume (weightZonotope W) = 0 := by
  let S : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ (Set.range W)
  have hS_ne_top : S ≠ ⊤ := by
    intro htop
    have hfin : Module.finrank ℝ (Submodule.span ℝ (Set.range (Matrix.of W).row)) =
        Module.finrank ℝ (⊤ : Submodule ℝ (Fin n → ℝ)) :=
      congrArg (fun M : Submodule ℝ (Fin n → ℝ) ↦ Module.finrank ℝ M) htop
    rw [finrank_top, Module.finrank_fin_fun,
      ← Matrix.rank_eq_finrank_span_row (Matrix.of W)] at hfin
    omega
  have hsub : weightZonotope W ⊆ (S : Set (Fin n → ℝ)) := by
    intro x hx
    rw [mem_weightZonotope_iff] at hx
    obtain ⟨c, _, rfl⟩ := hx
    exact Submodule.sum_mem S fun i _ ↦ Submodule.smul_mem S (c i) (Submodule.subset_span ⟨i, rfl⟩)
  exact MeasureTheory.measure_mono_null hsub
    (MeasureTheory.Measure.addHaar_submodule MeasureTheory.volume S hS_ne_top)

/-- Conversely, if `MeasureTheory.volume (weightZonotope W) = 0`, then
`Matrix.rank (Matrix.of W) < n`. -/
theorem rank_lt_of_volume_weightZonotope_eq_zero {h n : ℕ} (W : Fin h → Fin n → ℝ)
    (hvol : MeasureTheory.volume (weightZonotope W) = 0) :
    Matrix.rank (Matrix.of W) < n := by
  by_contra hge
  push Not at hge
  have hle := Matrix.rank_le_width (Matrix.of W)
  have hpos := volume_weightZonotope_pos_of_rank_eq W (le_antisymm hle hge)
  rw [hvol] at hpos
  exact lt_irrefl 0 hpos

/-- When `h = n` and `MeasureTheory.volume (weightZonotope W) = 0`, the arrangement has strictly
fewer than `2 ^ n` full-dimensional regions. -/
theorem card_faceOfDim_lt_two_pow_of_volume_zero_of_eq {n : ℕ} (W : Fin n → Fin n → ℝ) (τ₀ : ℝ)
    (hvol : MeasureTheory.volume (weightZonotope W) = 0) :
    Fintype.card (HyperplaneArrangement.FaceOfDim (neuronArrangement W τ₀) n) < 2 ^ n := by
  have hrank := rank_lt_of_volume_weightZonotope_eq_zero W hvol
  have hn : 1 ≤ n := by omega
  have hnot_gp : ¬ IsGeneralPosition W (Real.log τ₀) := by
    intro hgp
    have hli : LinearIndependent ℝ W := hgp.1 n (by simp) (Function.Embedding.refl (Fin n))
    have hcard := finrank_span_eq_card hli
    have hrow : Set.range (Matrix.of W).row = Set.range W := rfl
    rw [Fintype.card_fin, ← hrow, ← Matrix.rank_eq_finrank_span_row (Matrix.of W)] at hcard
    omega
  have hne : Fintype.card (HyperplaneArrangement.FaceOfDim (neuronArrangement W τ₀) n) ≠
      regionCountBound n n := by
    rw [ne_eq, ← isGeneralPosition_iff_card_faceOfDim_eq hn W τ₀]
    exact hnot_gp
  have hle : Fintype.card (HyperplaneArrangement.FaceOfDim (neuronArrangement W τ₀) n) ≤
      regionCountBound n n := card_faceOfDim_neuronArrangement_le W τ₀
  have hbound : regionCountBound n n = 2 ^ n := by
    simp [regionCountBound_def, Nat.sum_range_choose]
  omega

/-- When `Matrix.rank (Matrix.of W) ≤ 1`, the arrangement factors through a `1`-dimensional line
and hence has at most `h + 1` full-dimensional regions. -/
theorem card_faceOfDim_le_succ_of_rank_le_one {h n : ℕ} (W : Fin h → Fin n → ℝ) (τ₀ : ℝ)
    (hrank : Matrix.rank (Matrix.of W) ≤ 1) :
    Fintype.card (HyperplaneArrangement.FaceOfDim (neuronArrangement W τ₀) n) ≤ h + 1 := by
  classical
  cases n with
  | zero =>
    have hle := card_faceOfDim_neuronArrangement_le W τ₀
    have hbound : regionCountBound h 0 = 1 := by simp [regionCountBound_def]
    omega
  | succ n' =>
    by_cases hzero : ∀ j : Fin h, W j = 0
    · have hcard : Fintype.card (HyperplaneArrangement.FaceOfDim (neuronArrangement W τ₀)
          (n' + 1)) ≤ 1 := by
        rw [Fintype.card_le_one_iff_subsingleton]
        refine ⟨fun F₁ F₂ ↦ ?_⟩
        obtain ⟨x₁, hx₁⟩ := F₁.1.2.1
        obtain ⟨x₂, hx₂⟩ := F₂.1.2.1
        apply HyperplaneArrangement.FaceOfDim.ext
        rw [← HyperplaneArrangement.faceAt_eq_of_mem hx₁,
          ← HyperplaneArrangement.faceAt_eq_of_mem hx₂, HyperplaneArrangement.faceAt_eq_iff]
        funext j
        simp [HyperplaneArrangement.signVector_apply, hzero j]
      omega
    · push Not at hzero
      obtain ⟨j₀, hj₀⟩ := hzero
      have hle1 : ℝ ∙ (W j₀) ≤ Submodule.span ℝ (Set.range W) :=
        Submodule.span_le.mpr fun _ h ↦ h ▸ Submodule.subset_span ⟨j₀, rfl⟩
      have hspan1 : Submodule.span ℝ (Set.range W) = ℝ ∙ (W j₀) := by
        refine (Submodule.eq_of_le_of_finrank_le hle1 ?_).symm
        have hrow : Set.range (Matrix.of W).row = Set.range W := rfl
        rw [← hrow, ← Matrix.rank_eq_finrank_span_row (Matrix.of W)]
        have hfin1 : Module.finrank ℝ (ℝ ∙ W j₀) = 1 := finrank_span_singleton hj₀
        omega
      have hex_coeff : ∀ j : Fin h, ∃ a : ℝ, W j = a • W j₀ := fun j ↦ by
        have hmem : W j ∈ ℝ ∙ (W j₀) := hspan1 ▸ Submodule.subset_span ⟨j, rfl⟩
        obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hmem
        exact ⟨a, ha.symm⟩
      choose a ha using hex_coeff
      let L1 : Fin h → ((Fin 1 → ℝ) →ₗ[ℝ] ℝ) × ℝ := fun j ↦
        (a j • LinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0, Real.log τ₀)
      have hL1_card : Fintype.card (HyperplaneArrangement.FaceOfDim L1 1) ≤ h + 1 := by
        have hbuck := HyperplaneArrangement.card_faceOfDim_top_le L1
        have hc : @Fintype.card (Fin h) (Fintype.ofFinite (Fin h)) = h := by
          rw [Subsingleton.elim (Fintype.ofFinite (Fin h)) inferInstance, Fintype.card_fin]
        dsimp only at hbuck
        rw [Module.finrank_fin_fun, hc] at hbuck
        have hsum_le : ∑ k ∈ Finset.range 2, h.choose k ≤ h + 1 := by
          rw [Finset.sum_range_succ, Finset.sum_range_one, Nat.choose_zero_right,
            Nat.choose_one_right]
          omega
        exact hbuck.trans hsum_le
      obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin (n' + 1), W j₀ k₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact hj₀ (funext hall)
      let proj1 : (Fin (n' + 1) → ℝ) → (Fin 1 → ℝ) := fun x _ ↦
        ∑ k : Fin (n' + 1), W j₀ k * x k
      let lift1 : (Fin 1 → ℝ) → (Fin (n' + 1) → ℝ) := fun y ↦
        (y 0 / W j₀ k₀) • Pi.single k₀ 1
      have hev1 : ∀ (j : Fin h) (x : Fin (n' + 1) → ℝ),
          HyperplaneArrangement.eval (neuronArrangement W τ₀ j) x =
            HyperplaneArrangement.eval (L1 j) (proj1 x) := by
        intro j x
        rw [eval_neuronArrangement, HyperplaneArrangement.eval_def]
        simp only [L1, LinearMap.smul_apply, LinearMap.proj_apply, proj1, smul_eq_mul, ha j,
          Pi.smul_apply, mul_assoc, ← Finset.mul_sum]
      have hproj_lift1 : ∀ y : Fin 1 → ℝ, proj1 (lift1 y) = y := fun y ↦ by
        ext q
        fin_cases q
        simp [proj1, lift1, Pi.single_apply, Finset.sum_ite_eq', mul_div_cancel₀ _ hk₀]
      have hcont_proj1 : Continuous proj1 := by
        refine continuous_pi fun _ ↦ ?_
        dsimp only [proj1]
        simpa [Finset.sum_eq_multiset_sum] using
          continuous_multiset_sum (Finset.univ : Finset (Fin (n' + 1))).val fun k _ ↦
            continuous_const.mul (continuous_apply k)
      have hcont_lift1 : Continuous lift1 :=
        ((continuous_apply 0).div_const _).smul continuous_const
      have hcard_eq : Fintype.card
          (HyperplaneArrangement.FaceOfDim (neuronArrangement W τ₀) (n' + 1)) =
          Fintype.card (HyperplaneArrangement.FaceOfDim L1 1) := by
        refine Fintype.card_congr
          { toFun := fun F ↦ ⟨HyperplaneArrangement.faceAt L1 (proj1 F.1.2.1.choose), ?_⟩
            invFun := fun G ↦ ⟨HyperplaneArrangement.faceAt (neuronArrangement W τ₀)
              (lift1 G.1.2.1.choose), ?_⟩
            left_inv := fun F ↦ by
              apply HyperplaneArrangement.FaceOfDim.ext
              set x := F.1.2.1.choose
              have hxF : x ∈ F.1.1 := F.1.2.1.choose_spec
              set y := (HyperplaneArrangement.faceAt L1 (proj1 x)).2.1.choose
              have hy_mem : y ∈ (HyperplaneArrangement.faceAt L1 (proj1 x)).1 :=
                (HyperplaneArrangement.faceAt L1 (proj1 x)).2.1.choose_spec
              rw [← HyperplaneArrangement.faceAt_eq_of_mem hxF, HyperplaneArrangement.faceAt_eq_iff]
              funext j
              have hsig := congrFun ((HyperplaneArrangement.faceAt_eq_iff _ _ _).mp
                (HyperplaneArrangement.faceAt_eq_of_mem hy_mem)) j
              simp only [HyperplaneArrangement.signVector_apply, hev1, hproj_lift1] at hsig ⊢
              exact hsig
            right_inv := fun G ↦ by
              apply HyperplaneArrangement.FaceOfDim.ext
              set y := G.1.2.1.choose
              have hyG : y ∈ G.1.1 := G.1.2.1.choose_spec
              set x := (HyperplaneArrangement.faceAt (neuronArrangement W τ₀) (lift1 y)).2.1.choose
              have hx_mem : x ∈ (HyperplaneArrangement.faceAt (neuronArrangement W τ₀)
                  (lift1 y)).1 :=
                (HyperplaneArrangement.faceAt (neuronArrangement W τ₀) (lift1 y)).2.1.choose_spec
              rw [← HyperplaneArrangement.faceAt_eq_of_mem hyG, HyperplaneArrangement.faceAt_eq_iff]
              funext j
              have hsig := congrFun ((HyperplaneArrangement.faceAt_eq_iff _ _ _).mp
                (HyperplaneArrangement.faceAt_eq_of_mem hx_mem)) j
              simp only [HyperplaneArrangement.signVector_apply, hev1, hproj_lift1] at hsig ⊢
              exact hsig }
        · have hopenF : IsOpen F.1.1 :=
            HyperplaneArrangement.isOpen_faceOfDim _
              ⟨F.1, F.2.trans (Module.finrank_fin_fun ℝ).symm⟩
          set x := F.1.2.1.choose
          have hxF : x ∈ F.1.1 := F.1.2.1.choose_spec
          have heq : HyperplaneArrangement.faceOfPoint L1 (proj1 x) = lift1 ⁻¹' F.1.1 := by
            ext y
            rw [HyperplaneArrangement.mem_faceOfPoint_iff, Set.mem_preimage, funext_iff]
            refine ⟨fun h ↦ ?_, fun hy j ↦ ?_⟩
            · have hface : F.1 = HyperplaneArrangement.faceAt (neuronArrangement W τ₀) x :=
                (HyperplaneArrangement.faceAt_eq_of_mem hxF).symm
              rw [hface, HyperplaneArrangement.coe_faceAt,
                HyperplaneArrangement.mem_faceOfPoint_iff, funext_iff]
              intro j
              have hj := h j
              simp only [HyperplaneArrangement.signVector_apply, hev1, hproj_lift1] at hj ⊢
              exact hj
            · have hsig := congrFun ((HyperplaneArrangement.signOfFace_eq_signVector hy).symm.trans
                (HyperplaneArrangement.signOfFace_eq_signVector hxF)) j
              simp only [HyperplaneArrangement.signVector_apply, hev1, hproj_lift1] at hsig ⊢
              exact hsig
          exact (faceDim_eq_finrank_of_isOpen (HyperplaneArrangement.faceOfPoint_nonempty _ _)
            (heq ▸ hopenF.preimage hcont_lift1)).trans (Module.finrank_fin_fun ℝ)
        · have hopenG : IsOpen G.1.1 :=
            HyperplaneArrangement.isOpen_faceOfDim _
              ⟨G.1, G.2.trans (Module.finrank_fin_fun ℝ).symm⟩
          set y := G.1.2.1.choose
          have hyG : y ∈ G.1.1 := G.1.2.1.choose_spec
          have heq : HyperplaneArrangement.faceOfPoint (neuronArrangement W τ₀) (lift1 y) =
              proj1 ⁻¹' G.1.1 := by
            ext x
            rw [HyperplaneArrangement.mem_faceOfPoint_iff, Set.mem_preimage, funext_iff]
            refine ⟨fun h ↦ ?_, fun hx j ↦ ?_⟩
            · have hface : G.1 = HyperplaneArrangement.faceAt L1 y :=
                (HyperplaneArrangement.faceAt_eq_of_mem hyG).symm
              rw [hface, HyperplaneArrangement.coe_faceAt,
                HyperplaneArrangement.mem_faceOfPoint_iff, funext_iff]
              intro j
              have hj := h j
              simp only [HyperplaneArrangement.signVector_apply, hev1, hproj_lift1] at hj ⊢
              exact hj
            · have hsig := congrFun ((HyperplaneArrangement.signOfFace_eq_signVector hx).symm.trans
                (HyperplaneArrangement.signOfFace_eq_signVector hyG)) j
              simp only [HyperplaneArrangement.signVector_apply, hev1, hproj_lift1] at hsig ⊢
              exact hsig
          exact (faceDim_eq_finrank_of_isOpen (HyperplaneArrangement.faceOfPoint_nonempty _ _)
            (heq ▸ hopenG.preimage hcont_proj1)).trans (Module.finrank_fin_fun ℝ)
      omega

/-- Concrete rank-`2` counterexample witness in `Fin 3 → ℝ` with `h = 10` neurons, zero
`3`-dimensional zonotope volume, and `56 ≥ 2 ^ 3` full-dimensional regions (refuting the
parenthetical claim in `main_arxiv.tex:839` that `vol_n(Z) = 0` always implies `R < 2 ^ n`). -/
@[expose] def rankDeficitWitness : Fin 10 → Fin 3 → ℝ :=
  fun j ↦ ![(j : ℝ) + 1, ((j : ℝ) + 1) ^ 2, 0]

/-- Properties of `rankDeficitWitness`: `Matrix.rank (Matrix.of rankDeficitWitness) = 2`,
`MeasureTheory.volume (weightZonotope rankDeficitWitness) = 0`, and
`Fintype.card (FaceOfDim (neuronArrangement rankDeficitWitness (Real.exp 1)) 3) = 56 ≥ 2 ^ 3`. -/
theorem rankDeficitWitness_properties :
    Matrix.rank (Matrix.of rankDeficitWitness) = 2 ∧
      MeasureTheory.volume (weightZonotope rankDeficitWitness) = 0 ∧
      Fintype.card
        (HyperplaneArrangement.FaceOfDim
          (neuronArrangement rankDeficitWitness (Real.exp 1)) 3) = 56 := by
  classical
  have hrank : Matrix.rank (Matrix.of rankDeficitWitness) = 2 := by
    rw [Matrix.rank_eq_finrank_span_row]
    apply le_antisymm
    · let S := LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2)
      have hsub : Submodule.span ℝ (Set.range (Matrix.of rankDeficitWitness).row) ≤ S := by
        rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        simp [S, rankDeficitWitness]
      have hS_dim : Module.finrank ℝ S = 2 := by
        have hker := finrank_ker_eq_pred
          (show LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2 ≠ 0 by
            intro h0
            have h1 := LinearMap.congr_fun h0 ![0, 0, 1]
            simp at h1)
        rw [Module.finrank_fin_fun] at hker
        exact Nat.succ_inj.mp hker
      exact (Submodule.finrank_mono hsub).trans_eq hS_dim
    · let e2 : Fin 2 ↪ Fin 10 := ⟨fun r ↦ if r = 0 then 0 else 1, by
        intro a b hab; fin_cases a <;> fin_cases b <;> simp at hab ⊢⟩
      have hli2 : LinearIndependent ℝ ((Matrix.of rankDeficitWitness).row ∘ e2) := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have h0 := congrFun hc 0
        have h1 := congrFun hc 1
        have he2_0 : e2 0 = 0 := rfl
        have he2_1 : e2 1 = 1 := rfl
        simp only [Fin.sum_univ_two, Function.comp_apply, he2_0, he2_1,
          Matrix.row_apply, Matrix.of_apply, rankDeficitWitness,
          Pi.add_apply, Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          smul_eq_mul, Pi.zero_apply] at h0 h1
        norm_num at h0 h1
        have hc0 : c 0 = 0 := by linarith
        have hc1 : c 1 = 0 := by linarith
        intro r; fin_cases r <;> assumption
      have hsub : Submodule.span ℝ (Set.range ((Matrix.of rankDeficitWitness).row ∘ e2)) ≤
          Submodule.span ℝ (Set.range (Matrix.of rankDeficitWitness).row) :=
        Submodule.span_mono (Set.range_comp_subset_range _ _)
      have hcard := finrank_span_eq_card hli2
      rw [Fintype.card_fin] at hcard
      calc 2 = Module.finrank ℝ (Submodule.span ℝ
            (Set.range ((Matrix.of rankDeficitWitness).row ∘ e2))) := hcard.symm
        _ ≤ Module.finrank ℝ (Submodule.span ℝ
            (Set.range (Matrix.of rankDeficitWitness).row)) := Submodule.finrank_mono hsub
  have hvol : MeasureTheory.volume (weightZonotope rankDeficitWitness) = 0 :=
    volume_weightZonotope_eq_zero_of_rank_lt rankDeficitWitness (by omega)
  let W2 : Fin 10 → Fin 2 → ℝ := fun j ↦ ![(j : ℝ) + 1, ((j : ℝ) + 1) ^ 2]
  have hgp2 : IsGeneralPosition W2 (Real.log (Real.exp 1)) := by
    rw [Real.log_exp, isGeneralPosition_iff]
    refine ⟨fun m hm e ↦ ?_, fun e ↦ ?_⟩
    · norm_num at hm
      interval_cases m
      · exact linearIndependent_empty_type
      · rw [Fintype.linearIndependent_iff]
        intro c hc r
        fin_cases r
        have h0 := congrFun hc 0
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
          Function.comp_apply, Pi.smul_apply, W2, Matrix.cons_val_zero, smul_eq_mul,
          Pi.zero_apply, mul_eq_zero] at h0
        have hpos : (0 : ℝ) < (e 0 : ℝ) + 1 := by positivity
        exact h0.resolve_right hpos.ne'
      · rw [Fintype.linearIndependent_iff]
        intro c hc
        have h0 := congrFun hc 0
        have h1 := congrFun hc 1
        simp only [Fin.sum_univ_two, Function.comp_apply, Pi.add_apply, Pi.smul_apply, W2,
          Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, Pi.zero_apply] at h0 h1
        set u : ℝ := (e 0 : ℝ) + 1
        set v : ℝ := (e 1 : ℝ) + 1
        have hu : 0 < u := by positivity
        have hv : 0 < v := by positivity
        have huv : u ≠ v := by
          intro heq
          have : (e 0 : ℕ) = (e 1 : ℕ) := Nat.cast_injective (add_right_cancel heq)
          exact Fin.ne_of_lt (by decide : (0 : Fin 2) < 1) (e.injective (Fin.ext this))
        have hc1 : c 1 = 0 := by
          have hdiff : c 1 * (v * (v - u)) = 0 := by linear_combination h1 - u * h0
          rcases mul_eq_zero.mp hdiff with h | h
          · exact h
          · rcases mul_eq_zero.mp h with hv0 | hvu
            · exact (hv.ne' hv0).elim
            · exact (huv (sub_eq_zero.mp hvu).symm).elim
        have hc0 : c 0 = 0 := by
          rw [hc1, zero_mul, add_zero, mul_eq_zero] at h0
          exact h0.resolve_right hu.ne'
        intro r; fin_cases r <;> assumption
    · rintro ⟨x, hx⟩
      let P : Polynomial ℝ :=
        Polynomial.C (x 1) * Polynomial.X ^ 2 + Polynomial.C (x 0) * Polynomial.X - Polynomial.C 1
      have hP_ne : P ≠ 0 := by
        intro h0
        have hc0 := congrArg (fun q : Polynomial ℝ ↦ q.coeff 0) h0
        simp [P] at hc0
      have hdeg : P.natDegree ≤ 2 := by
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by simp))
        refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
        · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
        · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
      let roots3 : Finset ℝ := Finset.univ.image fun r : Fin 3 ↦ (e r : ℝ) + 1
      have hcard3 : roots3.card = 3 := by
        rw [Finset.card_image_of_injective _ (fun a b hab ↦ ?_), Finset.card_fin]
        have : (e a : ℕ) = (e b : ℕ) := Nat.cast_injective (add_right_cancel hab)
        exact e.injective (Fin.ext this)
      have hsub_roots : roots3.val ≤ P.roots := by
        rw [Multiset.le_iff_subset roots3.nodup]
        intro t ht
        obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_def.mpr ht)
        rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot]
        simp only [P, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
        have hxr := hx r
        simp only [Fin.sum_univ_two, W2, Matrix.cons_val_zero, Matrix.cons_val_one] at hxr
        linarith
      have hle_roots := Polynomial.card_roots' P
      have h3le : 3 ≤ P.roots.card := by
        rw [← hcard3]
        exact Multiset.card_le_card hsub_roots
      omega
  have hcard2 :
      Fintype.card (HyperplaneArrangement.FaceOfDim (neuronArrangement W2 (Real.exp 1)) 2) =
        56 := by
    rw [(isGeneralPosition_iff_card_faceOfDim_eq (by omega) W2 (Real.exp 1)).mp hgp2]
    norm_num [regionCountBound_def, Finset.sum_range_succ, Finset.sum_range_zero]
    decide
  let proj : (Fin 3 → ℝ) → (Fin 2 → ℝ) := fun x ↦ ![x 0, x 1]
  let lift : (Fin 2 → ℝ) → (Fin 3 → ℝ) := fun y ↦ ![y 0, y 1, 0]
  have hev_proj : ∀ (j : Fin 10) (x : Fin 3 → ℝ),
      HyperplaneArrangement.eval (neuronArrangement rankDeficitWitness (Real.exp 1) j) x =
        HyperplaneArrangement.eval (neuronArrangement W2 (Real.exp 1) j) (proj x) := by
    intro j x
    simp [eval_neuronArrangement, Fin.sum_univ_three, Fin.sum_univ_two,
      rankDeficitWitness, W2, proj]
  have hproj_lift : ∀ y : Fin 2 → ℝ, proj (lift y) = y := fun y ↦ by
    ext k; fin_cases k <;> rfl
  have hcard3 : Fintype.card
      (HyperplaneArrangement.FaceOfDim
        (neuronArrangement rankDeficitWitness (Real.exp 1)) 3) =
      Fintype.card
        (HyperplaneArrangement.FaceOfDim (neuronArrangement W2 (Real.exp 1)) 2) := by
    refine Fintype.card_congr
      { toFun := fun F ↦ ⟨HyperplaneArrangement.faceAt (neuronArrangement W2 (Real.exp 1))
          (proj F.1.2.1.choose), ?_⟩
        invFun := fun G ↦ ⟨HyperplaneArrangement.faceAt
          (neuronArrangement rankDeficitWitness (Real.exp 1)) (lift G.1.2.1.choose), ?_⟩
        left_inv := fun F ↦ by
          apply HyperplaneArrangement.FaceOfDim.ext
          set x := F.1.2.1.choose
          have hxF : x ∈ F.1.1 := F.1.2.1.choose_spec
          set y := (HyperplaneArrangement.faceAt
            (neuronArrangement W2 (Real.exp 1)) (proj x)).2.1.choose
          have hy_mem : y ∈
              (HyperplaneArrangement.faceAt (neuronArrangement W2 (Real.exp 1)) (proj x)).1 :=
            (HyperplaneArrangement.faceAt
              (neuronArrangement W2 (Real.exp 1)) (proj x)).2.1.choose_spec
          rw [← HyperplaneArrangement.faceAt_eq_of_mem hxF, HyperplaneArrangement.faceAt_eq_iff]
          funext j
          have hsig := congrFun ((HyperplaneArrangement.faceAt_eq_iff _ _ _).mp
            (HyperplaneArrangement.faceAt_eq_of_mem hy_mem)) j
          simp only [HyperplaneArrangement.signVector_apply, hev_proj, hproj_lift] at hsig ⊢
          exact hsig
        right_inv := fun G ↦ by
          apply HyperplaneArrangement.FaceOfDim.ext
          set y := G.1.2.1.choose
          have hyG : y ∈ G.1.1 := G.1.2.1.choose_spec
          set x := (HyperplaneArrangement.faceAt
            (neuronArrangement rankDeficitWitness (Real.exp 1)) (lift y)).2.1.choose
          have hx_mem : x ∈ (HyperplaneArrangement.faceAt
              (neuronArrangement rankDeficitWitness (Real.exp 1)) (lift y)).1 :=
            (HyperplaneArrangement.faceAt
              (neuronArrangement rankDeficitWitness (Real.exp 1)) (lift y)).2.1.choose_spec
          rw [← HyperplaneArrangement.faceAt_eq_of_mem hyG, HyperplaneArrangement.faceAt_eq_iff]
          funext j
          have hsig := congrFun ((HyperplaneArrangement.faceAt_eq_iff _ _ _).mp
            (HyperplaneArrangement.faceAt_eq_of_mem hx_mem)) j
          simp only [HyperplaneArrangement.signVector_apply, hev_proj, hproj_lift] at hsig ⊢
          exact hsig }
    · have hopenF : IsOpen F.1.1 :=
        HyperplaneArrangement.isOpen_faceOfDim _ ⟨F.1, F.2.trans (Module.finrank_fin_fun ℝ).symm⟩
      set x := F.1.2.1.choose
      have hxF : x ∈ F.1.1 := F.1.2.1.choose_spec
      have heq : (HyperplaneArrangement.faceAt (neuronArrangement W2 (Real.exp 1))
          (proj x)).1 = lift ⁻¹' F.1.1 := by
        ext y
        rw [HyperplaneArrangement.coe_faceAt, HyperplaneArrangement.mem_faceOfPoint_iff,
          Set.mem_preimage, funext_iff]
        refine ⟨fun h ↦ ?_, fun hy j ↦ ?_⟩
        · have hface : F.1 =
              HyperplaneArrangement.faceAt (neuronArrangement rankDeficitWitness (Real.exp 1)) x :=
            (HyperplaneArrangement.faceAt_eq_of_mem hxF).symm
          rw [hface, HyperplaneArrangement.coe_faceAt, HyperplaneArrangement.mem_faceOfPoint_iff,
            funext_iff]
          intro j
          have hj := h j
          simp only [HyperplaneArrangement.signVector_apply, hev_proj, hproj_lift] at hj ⊢
          exact hj
        · have hsig := congrFun ((HyperplaneArrangement.signOfFace_eq_signVector hy).symm.trans
            (HyperplaneArrangement.signOfFace_eq_signVector hxF)) j
          simp only [HyperplaneArrangement.signVector_apply, hev_proj, hproj_lift] at hsig ⊢
          exact hsig
      have hopenG : IsOpen (HyperplaneArrangement.faceAt (neuronArrangement W2 (Real.exp 1))
          (proj x)).1 := by
        rw [heq]
        have hcont_lift : Continuous lift := continuous_pi fun k ↦ by
          fin_cases k
          · exact continuous_apply 0
          · exact continuous_apply 1
          · exact continuous_const
        exact hopenF.preimage hcont_lift
      exact (faceDim_eq_finrank_of_isOpen
        (HyperplaneArrangement.faceOfPoint_nonempty _ _) hopenG).trans (Module.finrank_fin_fun ℝ)
    · have hopenG : IsOpen G.1.1 :=
        HyperplaneArrangement.isOpen_faceOfDim _ ⟨G.1, G.2.trans (Module.finrank_fin_fun ℝ).symm⟩
      set y := G.1.2.1.choose
      have hyG : y ∈ G.1.1 := G.1.2.1.choose_spec
      have heq : (HyperplaneArrangement.faceAt
          (neuronArrangement rankDeficitWitness (Real.exp 1)) (lift y)).1 =
          proj ⁻¹' G.1.1 := by
        ext x
        rw [HyperplaneArrangement.coe_faceAt, HyperplaneArrangement.mem_faceOfPoint_iff,
          Set.mem_preimage, funext_iff]
        refine ⟨fun h ↦ ?_, fun hx j ↦ ?_⟩
        · have hface : G.1 =
              HyperplaneArrangement.faceAt (neuronArrangement W2 (Real.exp 1)) y :=
            (HyperplaneArrangement.faceAt_eq_of_mem hyG).symm
          rw [hface, HyperplaneArrangement.coe_faceAt, HyperplaneArrangement.mem_faceOfPoint_iff,
            funext_iff]
          intro j
          have hj := h j
          simp only [HyperplaneArrangement.signVector_apply, hev_proj, hproj_lift] at hj ⊢
          exact hj
        · have hsig := congrFun ((HyperplaneArrangement.signOfFace_eq_signVector hx).symm.trans
            (HyperplaneArrangement.signOfFace_eq_signVector hyG)) j
          simp only [HyperplaneArrangement.signVector_apply, hev_proj, hproj_lift] at hsig ⊢
          exact hsig
      have hopenF : IsOpen (HyperplaneArrangement.faceAt
          (neuronArrangement rankDeficitWitness (Real.exp 1)) (lift y)).1 := by
        rw [heq]
        have hcont_proj : Continuous proj := continuous_pi fun k ↦ by
          fin_cases k
          · exact continuous_apply 0
          · exact continuous_apply 1
        exact hopenG.preimage hcont_proj
      exact (faceDim_eq_finrank_of_isOpen
        (HyperplaneArrangement.faceOfPoint_nonempty _ _) hopenF).trans (Module.finrank_fin_fun ℝ)
  exact ⟨hrank, hvol, hcard3.trans hcard2⟩

end Papers.arxiv_2602_11206

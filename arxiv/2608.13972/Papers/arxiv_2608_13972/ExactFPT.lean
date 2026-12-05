module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroshi Hirai, "Horospherically convex
   optimization for fractional subspace packing and its applications", arXiv:2608.13972,
   https://arxiv.org/abs/2608.13972. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13972.MainFPTAS
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact FPT Computation of `τ*_{c, 1}` (Lemma 3.6 and Theorem 3.7)

Formalizes the denominator bound **Lemma 3.6** (`main.tex:932-948`) via fixed-flag extreme
optimal solutions, block-triangular elementary row elimination, Hadamard's determinant inequality
(`TauCeti.Analysis.InnerProductSpace.Gram.Hadamard`), and Cramer's rule, together with the
executable `O(c_max² n^{2n+5} m³)` FPT algorithm **Theorem 3.7** (`thm:fpt_c`, `main.tex:949-956`)
using continued-fraction recovery (`cfRecoverProg`) from Hiroshi Hirai, *Horospherically convex
optimization for fractional subspace packing and its applications* (`arXiv:2608.13972`).

## Main definitions

* `Papers.arxiv_2608_13972.exactTauStarProg`: executable FPT algebraic RAM algorithm computing
  the exact rational value of `τ*_{c, 1}`.

## Main results

* `Papers.arxiv_2608_13972.lemma_tauStar_denom_le`: **Lemma 3.6** (`main.tex:932-948`),
  proving `τ*_{c, 1} = (a : ℝ) / (b : ℝ)` for `a b : ℕ` with `1 ≤ b`, `b ^ 2 ≤ n ^ n`, and
  `(b : ℝ) ≤ (n : ℝ) ^ ((n : ℝ) / 2)`.
* `Papers.arxiv_2608_13972.theorem_fpt_exact`: **Theorem 3.7** (`thm:fpt_c`, `main.tex:953-956`),
  proving exact computation of `τ*_{c, 1}` in `O(c_max² n^{2n+5} m³)` algebraic RAM operations.
-/

public section

namespace Papers.arxiv_2608_13972

open Submodule Finset Matrix EuclideanBuilding

/-! ### Finite-dimensional optimal vertex existence and Hadamard determinant bound -/

section Lemma36

/-- For any finite linear inequality system `A *ᵥ z ≤ b` containing nonnegativity constraints
`-z_j ≤ 0`, any optimal point minimizing `obj ⬝ᵥ z` can be replaced by an optimal vertex: a point
where `Fintype.card ι` linearly independent rows of `A` hold with equality. -/
theorem exists_opt_vertex {κ ι : Type*} [Finite κ]
    [Fintype ι] [DecidableEq ι]
    (A : Matrix κ ι ℝ) (b : κ → ℝ) (obj : ι → ℝ) {z0 : ι → ℝ}
    (hneg : ∀ j : ι, ∃ idx : κ, (∀ l, A idx l = if l = j then -1 else 0) ∧ b idx = 0)
    (hz0 : A *ᵥ z0 ≤ b) (hopt : ∀ z, A *ᵥ z ≤ b → obj ⬝ᵥ z0 ≤ obj ⬝ᵥ z) :
    ∃ (z : ι → ℝ) (rows : ι → κ),
      A *ᵥ z ≤ b ∧
      obj ⬝ᵥ z = obj ⬝ᵥ z0 ∧
      (∀ i : ι, (A *ᵥ z) (rows i) = b (rows i)) ∧
      (A.submatrix rows id).det ≠ 0 := by
  classical
  let _ : Fintype κ := Fintype.ofFinite κ
  let d := Fintype.card ι
  let Popt : Set (ι → ℝ) := {z | A *ᵥ z ≤ b ∧ obj ⬝ᵥ z = obj ⬝ᵥ z0}
  let tightSet (z : ι → ℝ) : Finset κ := Finset.univ.filter fun idx => (A *ᵥ z) idx = b idx
  let rk (z : ι → ℝ) : ℕ :=
    Module.finrank ℝ (Submodule.span ℝ ((fun idx => A idx) '' (tightSet z : Set κ)))
  have hrk_le : ∀ z, rk z ≤ d := fun z => by
    simpa [d, Module.finrank_pi] using Submodule.finrank_le
      (Submodule.span ℝ ((fun idx => A idx) '' (tightSet z : Set κ)))
  let rkVals : Finset ℕ := (Finset.range (d + 1)).filter fun k => ∃ z ∈ Popt, rk z = k
  have hrkVals_ne : rkVals.Nonempty :=
    ⟨rk z0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hrk_le z0)),
      ⟨z0, ⟨hz0, rfl⟩, rfl⟩⟩⟩
  let kMax := rkVals.max' hrkVals_ne
  have hkMax_mem : kMax ∈ rkVals := Finset.max'_mem rkVals hrkVals_ne
  obtain ⟨zStar, hzStar_mem, hzStar_rk⟩ := (Finset.mem_filter.mp hkMax_mem).2
  have hkMax_ge : ∀ z ∈ Popt, rk z ≤ kMax := fun z hz =>
    Finset.le_max' rkVals (rk z)
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hrk_le z)), ⟨z, hz, rfl⟩⟩)
  have hfull : rk zStar = d := by
    by_contra hne
    have hlt : rk zStar < d := lt_of_le_of_ne (hrk_le zStar) hne
    let W : Submodule ℝ (ι → ℝ) :=
      Submodule.span ℝ ((fun idx => A idx) '' (tightSet zStar : Set κ))
    let Tmap : (ι → ℝ) →ₗ[ℝ] (tightSet zStar → ℝ) :=
      { toFun := fun v idx => A idx.1 ⬝ᵥ v
        map_add' := fun u v => funext fun idx => dotProduct_add _ u v
        map_smul' := fun c v => funext fun idx => by simp [dotProduct_smul] }
    have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker Tmap) := by
      let evalW : (ι → ℝ) →ₗ[ℝ] Module.Dual ℝ W :=
        { toFun := fun v =>
            { toFun := fun w => w.1 ⬝ᵥ v
              map_add' := fun x y => add_dotProduct x.1 y.1 v
              map_smul' := fun c x => by simp [smul_dotProduct] }
          map_add' := fun u v => by ext w; exact dotProduct_add w.1 u v
          map_smul' := fun c v => by ext w; simp [dotProduct_smul] }
      have hker_le : LinearMap.ker evalW ≤ LinearMap.ker Tmap := by
        intro v hv
        rw [LinearMap.mem_ker] at hv ⊢
        funext idx
        have hmemW : A idx.1 ∈ W := Submodule.subset_span ⟨idx.1, idx.2, rfl⟩
        have h0 := congrArg (fun f => f ⟨A idx.1, hmemW⟩) hv
        simpa [evalW, Tmap] using h0
      have hrk_dual : Module.finrank ℝ (Module.Dual ℝ W) = rk zStar := Subspace.dual_finrank_eq
      have hdim_eval := LinearMap.finrank_range_add_finrank_ker evalW
      rw [Module.finrank_pi] at hdim_eval
      have hrng_le : Module.finrank ℝ (LinearMap.range evalW) ≤ rk zStar := by
        rw [← hrk_dual]; exact Submodule.finrank_le _
      have hker_eval_pos : 0 < Module.finrank ℝ (LinearMap.ker evalW) := by omega
      exact lt_of_lt_of_le hker_eval_pos (Submodule.finrank_mono hker_le)
    obtain ⟨⟨v, hv_ker⟩, hv_ne0⟩ :=
      (Module.finrank_pos_iff_exists_ne_zero (R := ℝ) (M := LinearMap.ker Tmap)).mp hker_pos
    have hv_ne : v ≠ 0 := fun h => hv_ne0 (Subtype.ext h)
    have hv_orth : ∀ idx ∈ tightSet zStar, (A *ᵥ v) idx = 0 := fun idx hidx => by
      have h0 := congrFun (LinearMap.mem_ker.mp hv_ker) ⟨idx, hidx⟩
      simpa [Tmap, Matrix.mulVec] using h0
    have hv_obj : obj ⬝ᵥ v = 0 := by
      let slack (idx : κ) : ℝ := b idx - (A *ᵥ zStar) idx
      have hslack_pos : ∀ idx, idx ∉ tightSet zStar → 0 < slack idx := fun idx hnot => by
        have hle := hzStar_mem.1 idx
        have hne_eq : (A *ᵥ zStar) idx ≠ b idx := by simpa [tightSet] using hnot
        have hlt_eq : (A *ᵥ zStar) idx < b idx := lt_of_le_of_ne hle hne_eq
        dsimp only [slack]; linarith
      let S_nt : Finset κ := Finset.univ.filter fun idx => idx ∉ tightSet zStar
      have hsmall : ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| ≤ δ → A *ᵥ (zStar + t • v) ≤ b := by
        by_cases hS : S_nt.Nonempty
        · let ratio (idx : κ) : ℝ :=
            if (A *ᵥ v) idx = 0 then 1 else slack idx / |(A *ᵥ v) idx|
          have hratio_pos : ∀ idx ∈ S_nt, 0 < ratio idx := fun idx hidx => by
            dsimp only [ratio]
            split_ifs with h0
            · exact zero_lt_one
            · exact div_pos (hslack_pos idx (Finset.mem_filter.mp hidx).2) (abs_pos.mpr h0)
          obtain ⟨idx0, hidx0, hmin⟩ := S_nt.exists_min_image ratio hS
          refine ⟨ratio idx0, hratio_pos idx0 hidx0, fun t ht idx => ?_⟩
          rw [Matrix.mulVec_add, Matrix.mulVec_smul]
          by_cases htgt : idx ∈ tightSet zStar
          · have h1 := hv_orth idx htgt
            have h2 : (A *ᵥ zStar) idx = b idx := (Finset.mem_filter.mp htgt).2
            simp [h1, h2]
          · have hidx_S : idx ∈ S_nt := Finset.mem_filter.mpr ⟨Finset.mem_univ _, htgt⟩
            have hle_r : |t| ≤ ratio idx := ht.trans (hmin idx hidx_S)
            dsimp only [ratio] at hle_r
            by_cases h0 : (A *ᵥ v) idx = 0
            · simp [h0, hzStar_mem.1 idx]
            · simp only [h0, ↓reduceIte] at hle_r
              have hprod : |t| * |(A *ᵥ v) idx| ≤ slack idx :=
                (le_div_iff₀ (abs_pos.mpr h0)).mp hle_r
              have habs : t * (A *ᵥ v) idx ≤ slack idx :=
                (le_abs_self _).trans (by rwa [abs_mul])
              dsimp only [slack] at habs
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              linarith
        · refine ⟨1, zero_lt_one, fun t _ idx => ?_⟩
          have htgt : idx ∈ tightSet zStar := by
            by_contra hnot
            exact hS ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩⟩
          rw [Matrix.mulVec_add, Matrix.mulVec_smul]
          have h1 := hv_orth idx htgt
          have h2 : (A *ᵥ zStar) idx = b idx := (Finset.mem_filter.mp htgt).2
          simp [h1, h2]
      obtain ⟨δ, hδ, hfeas_t⟩ := hsmall
      have hpos_t := hopt (zStar + δ • v) (hfeas_t δ (by rw [abs_of_pos hδ]))
      have hneg_t := hopt (zStar + (-δ) • v) (hfeas_t (-δ) (by rw [abs_neg, abs_of_pos hδ]))
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hzStar_mem.2] at hpos_t hneg_t
      have h1 : 0 ≤ δ * (obj ⬝ᵥ v) := by linarith
      have h2 : 0 ≤ δ * (-(obj ⬝ᵥ v)) := by linarith
      have h3 : 0 ≤ obj ⬝ᵥ v := nonneg_of_mul_nonneg_right h1 hδ
      have h4 : 0 ≤ -(obj ⬝ᵥ v) := nonneg_of_mul_nonneg_right h2 hδ
      linarith
    obtain ⟨j0, hj0⟩ : ∃ j : ι, v j ≠ 0 := by
      by_contra hall; push Not at hall; exact hv_ne (funext hall)
    obtain ⟨w, hw_orth, hw_obj, ⟨idxPos, hidxPos⟩⟩ :
        ∃ w : ι → ℝ, (∀ idx ∈ tightSet zStar, (A *ᵥ w) idx = 0) ∧
          obj ⬝ᵥ w = 0 ∧ ∃ idx : κ, 0 < (A *ᵥ w) idx := by
      obtain ⟨idx0, hrow0, _⟩ := hneg j0
      have hval0 : (A *ᵥ v) idx0 = -v j0 := by
        simp [Matrix.mulVec, dotProduct, hrow0]
      rcases lt_or_gt_of_ne hj0 with hlt0 | hgt0
      · exact ⟨v, hv_orth, hv_obj, ⟨idx0, by linarith⟩⟩
      · refine ⟨-v, fun idx hidx => by simp [Matrix.mulVec_neg, hv_orth idx hidx],
          by simp [dotProduct_neg, hv_obj], ⟨idx0, ?_⟩⟩
        rw [Matrix.mulVec_neg]; simp [hval0]; linarith
    let PosSet : Finset κ := Finset.univ.filter fun idx => 0 < (A *ᵥ w) idx
    have hPos_ne : PosSet.Nonempty := ⟨idxPos, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hidxPos⟩⟩
    let stepRatio (idx : κ) : ℝ := (b idx - (A *ᵥ zStar) idx) / (A *ᵥ w) idx
    obtain ⟨rNew, hrNew_mem, hrNew_min⟩ := PosSet.exists_min_image stepRatio hPos_ne
    have hrNew_pos : 0 < (A *ᵥ w) rNew := (Finset.mem_filter.mp hrNew_mem).2
    set tStar : ℝ := stepRatio rNew
    have htStar_nn : 0 ≤ tStar :=
      div_nonneg (sub_nonneg.mpr (hzStar_mem.1 rNew)) hrNew_pos.le
    let zNext : ι → ℝ := zStar + tStar • w
    have hzNext_feas : A *ᵥ zNext ≤ b := by
      intro idx
      dsimp only [zNext]
      rw [Matrix.mulVec_add, Matrix.mulVec_smul]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hp : 0 < (A *ᵥ w) idx
      · have hle : tStar ≤ stepRatio idx :=
          hrNew_min idx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
        have hmul := (le_div_iff₀ hp).mp hle
        linarith
      · have hle0 : (A *ᵥ w) idx ≤ 0 := le_of_not_gt hp
        have hprod : tStar * (A *ᵥ w) idx ≤ 0 := mul_nonpos_of_nonneg_of_nonpos htStar_nn hle0
        linarith [hzStar_mem.1 idx]
    have hzNext_opt : obj ⬝ᵥ zNext = obj ⬝ᵥ z0 := by
      dsimp only [zNext]
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hw_obj, mul_zero, add_zero, hzStar_mem.2]
    have hzNext_mem : zNext ∈ Popt := ⟨hzNext_feas, hzNext_opt⟩
    have htight_sub : tightSet zStar ⊆ tightSet zNext := by
      intro idx hidx
      rw [Finset.mem_filter] at hidx ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      dsimp only [zNext]
      rw [Matrix.mulVec_add, Matrix.mulVec_smul]
      simp [hw_orth idx (Finset.mem_filter.mpr hidx), hidx.2]
    have hrNew_tight : rNew ∈ tightSet zNext := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      dsimp only [zNext, tStar, stepRatio]
      rw [Matrix.mulVec_add, Matrix.mulVec_smul]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [div_mul_cancel₀ _ hrNew_pos.ne']
      ring
    have hrNew_not_W : A rNew ∉ W := by
      intro hmem
      have horth_W : ∀ u ∈ W, u ⬝ᵥ w = 0 := by
        intro u hu
        refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy => by
          rw [add_dotProduct, hx, hy, add_zero]) (fun a x _ hx => by
          rw [smul_dotProduct, hx, smul_zero]) hu
        rintro _ ⟨idx, hidx, rfl⟩
        exact hw_orth idx hidx
      have h0 := horth_W (A rNew) hmem
      have hpos' : 0 < A rNew ⬝ᵥ w := hrNew_pos
      linarith
    have hW_lt : W < Submodule.span ℝ ((fun idx => A idx) '' (tightSet zNext : Set κ)) := by
      refine lt_of_le_of_ne
        (Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr htight_sub)))
        (fun heq => hrNew_not_W ?_)
      rw [heq]
      exact Submodule.subset_span ⟨rNew, hrNew_tight, rfl⟩
    have hrk_lt : rk zStar < rk zNext := Submodule.finrank_lt_finrank_of_lt hW_lt
    have hle_max := hkMax_ge zNext hzNext_mem
    omega
  let W := Submodule.span ℝ ((fun idx => A idx) '' (tightSet zStar : Set κ))
  have hW_top : W = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_pi]; exact hfull)
  have hspan_top : ⊤ ≤ Submodule.span ℝ (Set.range fun idx : tightSet zStar => A idx.1) := by
    rw [← hW_top]
    refine Submodule.span_mono ?_
    rintro v ⟨idx, hidx, rfl⟩
    exact ⟨⟨idx, hidx⟩, rfl⟩
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent ℝ
    (Set.range fun idx : tightSet zStar => A idx.1)
  have hs_top : Submodule.span ℝ s = ⊤ := top_le_iff.mp (hspan_top.trans (by rw [hs_span]))
  have hs_range : ⊤ ≤ Submodule.span ℝ (Set.range (Subtype.val : s → ι → ℝ)) := by
    rw [Subtype.range_coe, hs_top]
  let bW : Module.Basis s ℝ (ι → ℝ) := Module.Basis.mk hs_li hs_range
  have : Finite s := Module.Finite.finite_basis bW
  let _ : Fintype s := Fintype.ofFinite s
  have hcard_s : Fintype.card s = Fintype.card ι := by
    have := Module.finrank_eq_card_basis bW
    rw [Module.finrank_pi] at this
    exact this.symm
  let e : ι ≃ s := (Fintype.equivOfCardEq hcard_s.symm)
  let rows : ι → κ := fun i => (hs_sub (e i).2).choose.1
  have hrows_tight : ∀ i : ι, rows i ∈ tightSet zStar := fun i => (hs_sub (e i).2).choose.2
  have hrows_eq : ∀ i : ι, A (rows i) = (e i).1 := fun i => (hs_sub (e i).2).choose_spec
  have hrows_li : LinearIndependent ℝ (fun i : ι => A (rows i)) := by
    have hcomp : (fun i : ι => A (rows i)) = (Subtype.val : s → ι → ℝ) ∘ e := by
      funext i; exact hrows_eq i
    rw [hcomp]
    exact hs_li.comp e e.injective
  have hdet_ne : (A.submatrix rows id).det ≠ 0 := by
    intro h0
    have h0T : (A.submatrix rows id)ᵀ.det = 0 := by rw [Matrix.det_transpose, h0]
    obtain ⟨g, hg_ne, hg_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0T
    have hlin : ∑ i : ι, g i • A (rows i) = 0 := by
      funext j
      have hj := congrFun hg_mul j
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.submatrix_apply,
        id_eq, Pi.zero_apply] at hj
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hj
    have hg0 : g = 0 := funext fun i => (Fintype.linearIndependent_iff.mp hrows_li) g hlin i
    exact hg_ne hg0
  exact ⟨zStar, rows, hzStar_mem.1, hzStar_mem.2,
    fun i => (Finset.mem_filter.mp (hrows_tight i)).2, hdet_ne⟩

/-- Hadamard determinant bound for an `n × n` integer matrix with entries in `{-1, 0, 1}`:
`B.det.natAbs ^ 2 ≤ n ^ n`. -/
private theorem int_det_sq_le_pow_of_entries_le_one {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ)
    (hB : ∀ i j, |B i j| ≤ 1) :
    B.det.natAbs ^ 2 ≤ n ^ n := by
  let BR : Matrix (Fin n) (Fin n) ℝ := B.map (Int.cast : ℤ → ℝ)
  have hdet_cast : (B.det : ℝ) = BR.det := by
    simpa [BR] using (Int.castRingHom ℝ).map_det B
  have hhad := Matrix.abs_det_le_prod_norm_toLp BR
  have hrow_le : ∀ i : Fin n, ‖WithLp.toLp 2 (BR i)‖ ≤ Real.sqrt (n : ℝ) := fun i => by
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ?_
    calc ∑ j : Fin n, ‖BR i j‖ ^ 2
        ≤ ∑ _j : Fin n, (1 : ℝ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [Real.norm_eq_abs, sq_abs]
          have h1 : |(B i j : ℝ)| ≤ 1 := by exact_mod_cast hB i j
          have h2 := abs_le.mp h1
          dsimp only [BR, Matrix.map_apply]
          nlinarith
      _ = (n : ℝ) := by simp
  have hprod : ∏ i : Fin n, ‖WithLp.toLp 2 (BR i)‖ ≤ Real.sqrt (n : ℝ) ^ n := by
    calc ∏ i : Fin n, ‖WithLp.toLp 2 (BR i)‖
        ≤ ∏ _i : Fin n, Real.sqrt (n : ℝ) :=
          Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => hrow_le i)
      _ = Real.sqrt (n : ℝ) ^ n := by simp
  have habs_le : |(B.det : ℝ)| ≤ Real.sqrt (n : ℝ) ^ n := by
    rw [hdet_cast]; exact hhad.trans hprod
  have hsq_real : (B.det.natAbs : ℝ) ^ 2 ≤ (n : ℝ) ^ n := by
    have hnat : (B.det.natAbs : ℝ) = |(B.det : ℝ)| := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
    rw [hnat]
    calc |(B.det : ℝ)| ^ 2 ≤ (Real.sqrt (n : ℝ) ^ n) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) habs_le 2
      _ = (Real.sqrt (n : ℝ) ^ 2) ^ n := by rw [← pow_mul, mul_comm, pow_mul]
      _ = (n : ℝ) ^ n := by rw [Real.sq_sqrt (Nat.cast_nonneg n)]
  exact_mod_cast hsq_real

/-- **Lemma 3.6** (`main.tex:932-948`):
for any subspaces `S_1, …, S_m ⊆ K^n` and nonnegative integer weights `c : Fin m → ℕ`, the optimal
value `τ*_{c, 1}` is a nonnegative rational number `a / b` with `1 ≤ b` and `b ^ 2 ≤ n ^ n`
(equivalently `(b : ℝ) ≤ (n : ℝ) ^ ((n : ℝ) / 2)`). -/
theorem lemma_tauStar_denom_le {K : Type*} [Field K] {n m : ℕ}
    (S : Fin m → Submodule K (Fin n → K)) (c : Fin m → ℕ) :
    ∃ a b : ℕ, 1 ≤ b ∧ b ^ 2 ≤ n ^ n ∧ (b : ℝ) ≤ (n : ℝ) ^ ((n : ℝ) / 2) ∧
      tauStar S (fun k => (c k : ℝ)) (fun _ => 1) = (a : ℝ) / (b : ℝ) := by
  classical
  set cR : Fin m → ℝ := fun k => (c k : ℝ)
  set uR : Fin m → ℝ := fun _ => (1 : ℝ)
  have huR : ∀ k, 0 ≤ uR k := fun _ => zero_le_one
  -- Step 1: Obtain a flag-supported optimal dual `(λ, y)` from Lemma 3.1.
  obtain ⟨lam, yOpt, hdOpt, hvalOpt, hchain, hbot⟩ := exists_flag_support_opt_dual S cR uR huR
  obtain ⟨F, hF⟩ := CompleteFlag.exists_of_chain lam.support hchain
  let wOpt : Fin n → ℝ := fun i => lam (F.subspace i.succ)
  have hw0 : ∀ i, 0 ≤ wOpt i := fun i => hdOpt.1 _
  let pOpt : Fin n → ℝ := fun i => ∑ j ∈ Finset.univ.filter (fun j : Fin n => i ≤ j), wOpt j
  have hpOpt_anti : Antitone pOpt := fun i₁ i₂ hle =>
    Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact le_trans hle hj)
      (fun j _ _ => hw0 j)
  have hpOpt_nn : ∀ i, 0 ≤ pOpt i := fun i => Finset.sum_nonneg fun j _ => hw0 j
  have hdelta : ∀ i : Fin n, vecDelta pOpt i = wOpt i := fun i => by
    by_cases h : i.val + 1 < n
    · have hsplit : Finset.univ.filter (fun j : Fin n => i ≤ j) =
          insert i (Finset.univ.filter (fun j : Fin n => (⟨i.val + 1, h⟩ : Fin n) ≤ j)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.le_def, Fin.ext_iff]; omega
      have hni : i ∉ Finset.univ.filter (fun j : Fin n => (⟨i.val + 1, h⟩ : Fin n) ≤ j) := by
        simp [Fin.le_def]
      have h1 := sum_vecDelta_ge pOpt i
      have h2 := sum_vecDelta_ge pOpt ⟨i.val + 1, h⟩
      rw [hsplit, Finset.sum_insert hni, h2] at h1
      have hp1 : pOpt i = wOpt i + pOpt ⟨i.val + 1, h⟩ := by
        dsimp only [pOpt]; rw [hsplit, Finset.sum_insert hni]
      linarith
    · have hsing : Finset.univ.filter (fun j : Fin n => i ≤ j) = {i} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.le_def, Fin.ext_iff]; omega
      have h1 := sum_vecDelta_ge pOpt i
      rw [hsing, Finset.sum_singleton] at h1
      dsimp only [pOpt] at h1
      rw [hsing, Finset.sum_singleton] at h1
      exact h1
  let rOpt : BuildingRep K n := ⟨pOpt, hpOpt_anti, F⟩
  have hlam_eq : lam = dualFinsuppOfRep rOpt := by
    ext X
    by_cases hX : X ∈ lam.support
    · obtain ⟨j, hj⟩ := hF X hX
      cases j using Fin.cases with
      | zero => rw [F.subspace_zero] at hj; exact (hbot (hj ▸ hX)).elim
      | succ i =>
        have hsum := dualFinsuppOfRep_sum rOpt (fun Z => if Z = X then (1 : ℝ) else 0)
        have hLHS : ∑ Z ∈ (dualFinsuppOfRep rOpt).support,
            dualFinsuppOfRep rOpt Z * (if Z = X then (1 : ℝ) else 0) =
            dualFinsuppOfRep rOpt X := by
          by_cases hm : X ∈ (dualFinsuppOfRep rOpt).support
          · rw [Finset.sum_eq_single X]
            · simp
            · intro Z _ hZ; simp [hZ]
            · intro hn; exact (hn hm).elim
          · rw [Finsupp.notMem_support_iff.mp hm]
            refine Finset.sum_eq_zero fun Z hZ => ?_
            have hne : Z ≠ X := fun heq => hm (heq ▸ hZ)
            simp [hne]
        have hRHS : ∑ l : Fin n, vecDelta rOpt.vec l *
            (if rOpt.flag.subspace l.succ = X then (1 : ℝ) else 0) = vecDelta rOpt.vec i := by
          rw [Finset.sum_eq_single i]
          · simp [rOpt, hj]
          · intro l _ hli
            have hne : F.subspace l.succ ≠ X := fun heq => by
              have h1 := F.finrank_eq l.succ
              have h2 := F.finrank_eq i.succ
              rw [heq, ← hj] at h1
              have hv : l.val + 1 = i.val + 1 := by simpa [Fin.val_succ] using h1.symm.trans h2
              exact hli (Fin.ext (by omega))
            simp [rOpt, hne]
          · intro hn; exact (hn (Finset.mem_univ i)).elim
        rw [hLHS, hRHS] at hsum
        rw [hsum]; dsimp only [rOpt]; rw [hdelta i, ← hj]
    · have hlam0 : lam X = 0 := Finsupp.notMem_support_iff.mp hX
      have hdual0 : dualFinsuppOfRep rOpt X = 0 := by
        have hsum := dualFinsuppOfRep_sum rOpt (fun Z => if Z = X then (1 : ℝ) else 0)
        have hLHS : ∑ Z ∈ (dualFinsuppOfRep rOpt).support,
            dualFinsuppOfRep rOpt Z * (if Z = X then (1 : ℝ) else 0) =
            dualFinsuppOfRep rOpt X := by
          by_cases hm : X ∈ (dualFinsuppOfRep rOpt).support
          · rw [Finset.sum_eq_single X]
            · simp
            · intro Z _ hZ; simp [hZ]
            · intro hn; exact (hn hm).elim
          · rw [Finsupp.notMem_support_iff.mp hm]
            refine Finset.sum_eq_zero fun Z hZ => ?_
            have hne : Z ≠ X := fun heq => hm (heq ▸ hZ)
            simp [hne]
        rw [hLHS] at hsum
        rw [hsum]
        refine Finset.sum_eq_zero fun l _ => ?_
        split_ifs with heq
        · dsimp only [rOpt] at heq ⊢
          rw [hdelta l]; dsimp only [wOpt]; rw [heq, hlam0, zero_mul]
        · ring
      rw [hlam0, hdual0]
  -- Step 2: Set up the fixed-flag combinatorial LP `(A_Z, b_Z)` over `Fin n ⊕ Fin m`.
  let dCoeff (k : Fin m) (i : Fin n) : ℤ :=
    (Module.finrank K (S k ⊓ F.subspace i.succ : Submodule K (Fin n → K)) : ℤ) -
    (Module.finrank K (S k ⊓ F.subspace i.castSucc : Submodule K (Fin n → K)) : ℤ)
  have hdCoeff_01 : ∀ k i, dCoeff k i = 0 ∨ dCoeff k i = 1 := fun k i => by
    have hmono : S k ⊓ F.subspace i.castSucc ≤ S k ⊓ F.subspace i.succ :=
      inf_le_inf_left _ (F.strictMono (Fin.castSucc_lt_succ (i := i))).le
    have hle1 : Module.finrank K (S k ⊓ F.subspace i.castSucc : Submodule K (Fin n → K)) ≤
        Module.finrank K (S k ⊓ F.subspace i.succ : Submodule K (Fin n → K)) :=
      Submodule.finrank_mono hmono
    have hle2 : Module.finrank K (S k ⊓ F.subspace i.succ : Submodule K (Fin n → K)) ≤
        Module.finrank K (S k ⊓ F.subspace i.castSucc : Submodule K (Fin n → K)) + 1 := by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq (S k) (F.subspace i.succ)
      have h2 := Submodule.finrank_sup_add_finrank_inf_eq (S k) (F.subspace i.castSucc)
      have hsup : Module.finrank K (S k ⊔ F.subspace i.castSucc : Submodule K (Fin n → K)) ≤
          Module.finrank K (S k ⊔ F.subspace i.succ : Submodule K (Fin n → K)) :=
        Submodule.finrank_mono (sup_le_sup_left (F.strictMono (Fin.castSucc_lt_succ (i := i))).le _)
      have hf1 := F.finrank_eq i.succ
      have hf2 := F.finrank_eq i.castSucc
      simp only [Fin.val_succ, Fin.val_castSucc] at hf1 hf2
      omega
    dsimp only [dCoeff]
    omega
  let Row := Fin n ⊕ Fin n ⊕ Fin m ⊕ Fin m
  let AZ : Matrix Row (Fin n ⊕ Fin m) ℤ := Matrix.of fun row col =>
    match row with
    | Sum.inl i =>
      match col with
      | Sum.inl j => if j = i then -1 else 0
      | Sum.inr _ => 0
    | Sum.inr (Sum.inl i) =>
      if h : i.val + 1 < n then
        match col with
        | Sum.inl j => (if j = ⟨i.val + 1, h⟩ then 1 else 0) - (if j = i then 1 else 0)
        | Sum.inr _ => 0
      else 0
    | Sum.inr (Sum.inr (Sum.inl k)) =>
      match col with
      | Sum.inl _ => 0
      | Sum.inr l => if l = k then -1 else 0
    | Sum.inr (Sum.inr (Sum.inr k)) =>
      match col with
      | Sum.inl j => -dCoeff k j
      | Sum.inr l => if l = k then -1 else 0
  let bZ : Row → ℤ := fun row =>
    match row with
    | Sum.inl _ => 0
    | Sum.inr (Sum.inl _) => 0
    | Sum.inr (Sum.inr (Sum.inl _)) => 0
    | Sum.inr (Sum.inr (Sum.inr k)) => -(c k : ℤ)
  let AR : Matrix Row (Fin n ⊕ Fin m) ℝ := AZ.map (Int.cast : ℤ → ℝ)
  let bR : Row → ℝ := fun row => (bZ row : ℝ)
  let objR : Fin n ⊕ Fin m → ℝ := fun _ => 1
  let z0 : Fin n ⊕ Fin m → ℝ := Sum.elim pOpt yOpt
  -- Check feasibility and optimality of `z0` for `(AR, bR, objR)`.
  have hfeas_iff : ∀ z : Fin n ⊕ Fin m → ℝ, AR *ᵥ z ≤ bR ↔
      (∀ i, 0 ≤ z (Sum.inl i)) ∧
      Antitone (fun i => z (Sum.inl i)) ∧
      (∀ k, 0 ≤ z (Sum.inr k)) ∧
      (∀ k, (c k : ℝ) ≤ (∑ i : Fin n, z (Sum.inl i) * (dCoeff k i : ℝ)) + z (Sum.inr k)) := by
    intro z
    constructor
    · intro hle
      have hp0 : ∀ i, 0 ≤ z (Sum.inl i) := fun i => by
        have h := hle (Sum.inl i)
        simp only [AR, bR, AZ, bZ, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply,
          Fintype.sum_sum_type, Int.cast_zero, zero_mul, Finset.sum_const_zero, add_zero] at h
        have hsum : ∑ j : Fin n, ((if j = i then (-1 : ℤ) else 0 : ℤ) : ℝ) * z (Sum.inl j) =
            -z (Sum.inl i) := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [hji]
          · intro hn; exact (hn (Finset.mem_univ i)).elim
        rw [hsum] at h; linarith
      have hanti : Antitone (fun i : Fin n => z (Sum.inl i)) := by
        have hstep : ∀ (i : Fin n) (hi : i.val + 1 < n),
            z (Sum.inl ⟨i.val + 1, hi⟩) ≤ z (Sum.inl i) := fun i hi => by
          have h := hle (Sum.inr (Sum.inl i))
          simp only [AR, bR, AZ, bZ, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply,
            hi, ↓reduceDIte, Fintype.sum_sum_type, Int.cast_zero, zero_mul, Finset.sum_const_zero,
            add_zero, Int.cast_sub] at h
          have hsum : ∑ j : Fin n, (((if j = ⟨i.val + 1, hi⟩ then (1 : ℤ) else 0 : ℤ) : ℝ) -
              ((if j = i then (1 : ℤ) else 0 : ℤ) : ℝ)) * z (Sum.inl j) =
              z (Sum.inl ⟨i.val + 1, hi⟩) - z (Sum.inl i) := by
            simp_rw [sub_mul, Finset.sum_sub_distrib]
            congr 1
            · rw [Finset.sum_eq_single ⟨i.val + 1, hi⟩]
              · simp
              · intro j _ hj; simp [hj]
              · intro hn; exact (hn (Finset.mem_univ _)).elim
            · rw [Finset.sum_eq_single i]
              · simp
              · intro j _ hj; simp [hj]
              · intro hn; exact (hn (Finset.mem_univ _)).elim
          rw [hsum] at h; linarith
        intro a b hab
        suffices ∀ (k : ℕ) (a b : Fin n), a.val ≤ b.val → b.val - a.val = k →
            z (Sum.inl b) ≤ z (Sum.inl a) from this (b.val - a.val) a b hab rfl
        intro k
        induction k with
        | zero =>
          intro a b hab hdiff
          have : a = b := Fin.ext (by omega)
          rw [this]
        | succ t ih =>
          intro a b hab hdiff
          have ha1 : a.val + 1 < n := by omega
          have hle1 : z (Sum.inl ⟨a.val + 1, ha1⟩) ≤ z (Sum.inl a) := hstep a ha1
          have hle2 : z (Sum.inl b) ≤ z (Sum.inl ⟨a.val + 1, ha1⟩) :=
            ih ⟨a.val + 1, ha1⟩ b (by dsimp; omega) (by dsimp; omega)
          exact hle2.trans hle1
      have hy0 : ∀ k, 0 ≤ z (Sum.inr k) := fun k => by
        have h := hle (Sum.inr (Sum.inr (Sum.inl k)))
        simp only [AR, bR, AZ, bZ, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply,
          Fintype.sum_sum_type, Int.cast_zero, zero_mul, Finset.sum_const_zero, zero_add] at h
        have hsum : ∑ l : Fin m, ((if l = k then (-1 : ℤ) else 0 : ℤ) : ℝ) * z (Sum.inr l) =
            -z (Sum.inr k) := by
          rw [Finset.sum_eq_single k]
          · simp
          · intro l _ hlk; simp [hlk]
          · intro hn; exact (hn (Finset.mem_univ k)).elim
        rw [hsum] at h; linarith
      have hcov : ∀ k, (c k : ℝ) ≤ (∑ i : Fin n, z (Sum.inl i) * (dCoeff k i : ℝ)) +
          z (Sum.inr k) := fun k => by
        have h := hle (Sum.inr (Sum.inr (Sum.inr k)))
        simp only [AR, bR, AZ, bZ, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply,
          Fintype.sum_sum_type, Int.cast_neg, Int.cast_natCast] at h
        have hsum2 : ∑ l : Fin m, ((if l = k then (-1 : ℤ) else 0 : ℤ) : ℝ) * z (Sum.inr l) =
            -z (Sum.inr k) := by
          rw [Finset.sum_eq_single k]
          · simp
          · intro l _ hlk; simp [hlk]
          · intro hn; exact (hn (Finset.mem_univ k)).elim
        have hsum1 : ∑ i : Fin n, -(dCoeff k i : ℝ) * z (Sum.inl i) =
            -(∑ i : Fin n, z (Sum.inl i) * (dCoeff k i : ℝ)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [hsum1, hsum2] at h; linarith
      exact ⟨hp0, hanti, hy0, hcov⟩
    · rintro ⟨hp0, hanti, hy0, hcov⟩ row
      rcases row with i | i | k | k
      · simp only [AR, bR, AZ, bZ, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply,
          Fintype.sum_sum_type, Int.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]
        have hsum : ∑ j : Fin n, ((if j = i then (-1 : ℤ) else 0 : ℤ) : ℝ) * z (Sum.inl j) =
            -z (Sum.inl i) := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [hji]
          · intro hn; exact (hn (Finset.mem_univ i)).elim
        rw [hsum]; linarith [hp0 i]
      · simp only [AR, bR, AZ, bZ, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply]
        split_ifs with hi
        · simp only [Fintype.sum_sum_type, Int.cast_zero, zero_mul, Finset.sum_const_zero,
            add_zero, Int.cast_sub]
          have hsum : ∑ j : Fin n, (((if j = ⟨i.val + 1, hi⟩ then (1 : ℤ) else 0 : ℤ) : ℝ) -
              ((if j = i then (1 : ℤ) else 0 : ℤ) : ℝ)) * z (Sum.inl j) =
              z (Sum.inl ⟨i.val + 1, hi⟩) - z (Sum.inl i) := by
            simp_rw [sub_mul, Finset.sum_sub_distrib]
            congr 1
            · rw [Finset.sum_eq_single ⟨i.val + 1, hi⟩]
              · simp
              · intro j _ hj; simp [hj]
              · intro hn; exact (hn (Finset.mem_univ _)).elim
            · rw [Finset.sum_eq_single i]
              · simp
              · intro j _ hj; simp [hj]
              · intro hn; exact (hn (Finset.mem_univ _)).elim
          rw [hsum]
          have hle_i : z (Sum.inl ⟨i.val + 1, hi⟩) ≤ z (Sum.inl i) :=
            hanti (show i ≤ ⟨i.val + 1, hi⟩ by simp [Fin.le_def])
          linarith
        · simp
      · simp only [AR, bR, AZ, bZ, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply,
          Fintype.sum_sum_type, Int.cast_zero, zero_mul, Finset.sum_const_zero, zero_add]
        have hsum : ∑ l : Fin m, ((if l = k then (-1 : ℤ) else 0 : ℤ) : ℝ) * z (Sum.inr l) =
            -z (Sum.inr k) := by
          rw [Finset.sum_eq_single k]
          · simp
          · intro l _ hlk; simp [hlk]
          · intro hn; exact (hn (Finset.mem_univ k)).elim
        rw [hsum]; linarith [hy0 k]
      · simp only [AR, bR, AZ, bZ, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply,
          Fintype.sum_sum_type, Int.cast_neg, Int.cast_natCast]
        have hsum2 : ∑ l : Fin m, ((if l = k then (-1 : ℤ) else 0 : ℤ) : ℝ) * z (Sum.inr l) =
            -z (Sum.inr k) := by
          rw [Finset.sum_eq_single k]
          · simp
          · intro l _ hlk; simp [hlk]
          · intro hn; exact (hn (Finset.mem_univ k)).elim
        have hsum1 : ∑ i : Fin n, -(dCoeff k i : ℝ) * z (Sum.inl i) =
            -(∑ i : Fin n, z (Sum.inl i) * (dCoeff k i : ℝ)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [hsum1, hsum2]; linarith [hcov k]
  have hz0_feas : AR *ᵥ z0 ≤ bR := (hfeas_iff z0).mpr ⟨hpOpt_nn, hpOpt_anti, hdOpt.2.1, fun k => by
    have hk := hdOpt.2.2 k
    rw [hlam_eq, dualFinsuppOfRep_subspace, subspacePairing_mk,
      repSubspacePairing_eq_sum_diff] at hk
    simpa [z0, rOpt, cR, dCoeff] using hk⟩
  have hz0_val : objR ⬝ᵥ z0 = tauStar S cR uR := by
    have h1 : objR ⬝ᵥ z0 = (∑ i : Fin n, pOpt i) + ∑ k : Fin m, yOpt k := by
      simp [objR, z0, dotProduct, Fintype.sum_sum_type]
    rw [h1, ← dualFinsuppOfRep_hittingObj rOpt, hittingObj_eq_sum]
    rw [dualObj_eq_add] at hvalOpt
    simpa [hlam_eq, uR] using hvalOpt
  have hz0_opt : ∀ z, AR *ᵥ z ≤ bR → objR ⬝ᵥ z0 ≤ objR ⬝ᵥ z := fun z hz => by
    obtain ⟨hp0, hanti, hy0, hcov⟩ := (hfeas_iff z).mp hz
    let rz : BuildingRep K n := ⟨fun i => z (Sum.inl i), hanti, F⟩
    have hd_z : IsDualFeasible S cR (dualFinsuppOfRep rz) (fun k => z (Sum.inr k)) := by
      refine ⟨dualFinsuppOfRep_nonneg hp0, hy0, fun k => ?_⟩
      rw [dualFinsuppOfRep_subspace, subspacePairing_mk, repSubspacePairing_eq_sum_diff]
      simpa [rz, cR, dCoeff] using hcov k
    have hobj_z : dualObj uR (dualFinsuppOfRep rz) (fun k => z (Sum.inr k)) = objR ⬝ᵥ z := by
      change hittingObj (dualFinsuppOfRep rz) + ∑ k : Fin m, uR k * z (Sum.inr k) = objR ⬝ᵥ z
      rw [dualFinsuppOfRep_hittingObj rz]
      simp [objR, rz, uR, dotProduct, Fintype.sum_sum_type]
    rw [hz0_val, ← hobj_z]
    exact tauStar_le_dualObj huR hd_z
  have hneg : ∀ j : Fin n ⊕ Fin m,
      ∃ idx : Row, (∀ l, AR idx l = if l = j then -1 else 0) ∧ bR idx = 0 := fun j => by
    rcases j with i | k
    · refine ⟨Sum.inl i, fun l => ?_, by simp [bR, bZ]⟩
      rcases l with j' | l' <;> simp [AR, AZ]
    · refine ⟨Sum.inr (Sum.inr (Sum.inl k)), fun l => ?_, by simp [bR, bZ]⟩
      rcases l with j' | l' <;> simp [AR, AZ]
  -- Step 3: Apply vertex extraction to obtain an invertible `(n + m) × (n + m)` submatrix.
  obtain ⟨zStar, rows, hzStar_feas, hzStar_val, hzStar_tight, hdetR_ne⟩ :=
    exists_opt_vertex AR bR objR hneg hz0_feas hz0_opt
  let BZ : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℤ := AZ.submatrix rows id
  let rhsZ : Fin n ⊕ Fin m → ℤ := fun i => bZ (rows i)
  have hBR_eq : AR.submatrix rows id = BZ.map (Int.cast : ℤ → ℝ) := by
    ext i j; rfl
  have hdetZ_ne : BZ.det ≠ 0 := by
    intro h0
    apply hdetR_ne
    have hdet_map : (BZ.map (Int.cast : ℤ → ℝ)).det = (BZ.det : ℝ) := by
      simpa using ((Int.castRingHom ℝ).map_det BZ).symm
    rw [hBR_eq, hdet_map, h0, Int.cast_zero]
  -- Step 4: Cramer's rule gives `BZ.det * (objR ⬝ᵥ zStar) = integer`.
  have hmulR : (BZ.map (Int.cast : ℤ → ℝ)) *ᵥ zStar = fun i => (rhsZ i : ℝ) := by
    funext i
    have ht := hzStar_tight i
    simpa [AR, bR, BZ, rhsZ, Matrix.mulVec, dotProduct, Matrix.submatrix_apply] using ht
  have hcramer : (BZ.det : ℝ) • zStar = fun j => ((BZ.adjugate *ᵥ rhsZ) j : ℝ) := by
    have h1 := congrArg ((BZ.adjugate.map (Int.cast : ℤ → ℝ)) *ᵥ ·) hmulR
    rw [Matrix.mulVec_mulVec] at h1
    have hmap : BZ.adjugate.map (Int.cast : ℤ → ℝ) * BZ.map (Int.cast : ℤ → ℝ) =
        (BZ.adjugate * BZ).map (Int.cast : ℤ → ℝ) := by
      simpa using ((Int.castRingHom ℝ).mapMatrix.map_mul BZ.adjugate BZ).symm
    rw [hmap, Matrix.adjugate_mul] at h1
    have hsmul : ((BZ.det • (1 : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℤ)).map
        (Int.cast : ℤ → ℝ)) *ᵥ zStar = (BZ.det : ℝ) • zStar := by
      funext j
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero, Int.cast_ite, Int.cast_zero, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Pi.smul_apply]
    rw [hsmul] at h1
    rw [h1]
    funext j
    simp [Matrix.mulVec, dotProduct]
  set numInt : ℤ := ∑ j : Fin n ⊕ Fin m, (BZ.adjugate *ᵥ rhsZ) j
  have htau_rat : (BZ.det : ℝ) * tauStar S cR uR = (numInt : ℝ) := by
    rw [← hz0_val, ← hzStar_val]
    have hsum : ∑ j : Fin n ⊕ Fin m, (BZ.det : ℝ) * zStar j =
        ∑ j : Fin n ⊕ Fin m, ((BZ.adjugate *ᵥ rhsZ) j : ℝ) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj := congrFun hcramer j
      simpa [Pi.smul_apply, smul_eq_mul] using hj
    have hlhs : (BZ.det : ℝ) * (objR ⬝ᵥ zStar) =
        ∑ j : Fin n ⊕ Fin m, (BZ.det : ℝ) * zStar j := by
      simp only [objR, dotProduct, one_mul, Finset.mul_sum]
    rw [hlhs, hsum]
    simp [numInt]
  -- Step 5: Block-triangular row elimination proves `BZ.det.natAbs ^ 2 ≤ n ^ n`.
  have hdet_bound : BZ.det.natAbs ^ 2 ≤ n ^ n := by
    -- Each column `Sum.inr k` is nonzero, so `range rows` hits `r_nonneg k` or `r_cov k`.
    let rNonneg (k : Fin m) : Row := Sum.inr (Sum.inr (Sum.inl k))
    let rCov (k : Fin m) : Row := Sum.inr (Sum.inr (Sum.inr k))
    have hrows_inj : Function.Injective rows := by
      intro i₁ i₂ heq
      by_contra hne
      apply hdetZ_ne
      exact Matrix.det_zero_of_row_eq hne (by funext j; simp [BZ, heq])
    have hcol_hit : ∀ k : Fin m, ∃ i : Fin n ⊕ Fin m, rows i = rNonneg k ∨ rows i = rCov k := by
      intro k
      by_contra hnone
      push Not at hnone
      apply hdetZ_ne
      apply Matrix.det_eq_zero_of_column_eq_zero (Sum.inr k)
      intro i
      dsimp only [BZ, Matrix.submatrix_apply, id_eq]
      rcases hri : rows i with a | a | l | l
      · simp [AZ]
      · simp only [AZ, Matrix.of_apply]; split_ifs <;> rfl
      · have hne : l ≠ k := fun h => (hnone i).1 (hri.trans (by rw [h]))
        simp [AZ, hne.symm]
      · have hne : l ≠ k := fun h => (hnone i).2 (hri.trans (by rw [h]))
        simp [AZ, hne.symm]
    let chosenRow : Fin m → Fin n ⊕ Fin m := fun k =>
      if h : ∃ i, rows i = rNonneg k then h.choose else (hcol_hit k).choose
    have hchosen_spec : ∀ k : Fin m,
        (rows (chosenRow k) = rNonneg k) ∨
        (rows (chosenRow k) = rCov k ∧ ∀ i, rows i ≠ rNonneg k) := fun k => by
      dsimp only [chosenRow]
      split_ifs with h
      · exact Or.inl h.choose_spec
      · push Not at h
        rcases (hcol_hit k).choose_spec with h1 | h2
        · exact (h _ h1).elim
        · exact Or.inr ⟨h2, h⟩
    have hchosen_inj : Function.Injective chosenRow := by
      intro k₁ k₂ heq
      have h1 := hchosen_spec k₁
      have h2 := hchosen_spec k₂
      rw [heq] at h1
      rcases h1 with h1 | ⟨h1, _⟩ <;> rcases h2 with h2 | ⟨h2, _⟩
      · have heq' := h1.symm.trans h2; dsimp only [rNonneg] at heq'; cases heq'; rfl
      · have heq' := h1.symm.trans h2; dsimp only [rNonneg, rCov] at heq'; cases heq'
      · have heq' := h1.symm.trans h2; dsimp only [rNonneg, rCov] at heq'; cases heq'
      · have heq' := h1.symm.trans h2; dsimp only [rCov] at heq'; cases heq'; rfl
    -- Build permutation `σ : Fin n ⊕ Fin m ≃ Fin n ⊕ Fin m` mapping `Sum.inr k ↦ chosenRow k`.
    let Simg : Finset (Fin n ⊕ Fin m) := Finset.univ.image chosenRow
    have hSimg_card : Simg.card = m := by
      rw [Finset.card_image_of_injective _ hchosen_inj, Finset.card_univ, Fintype.card_fin]
    have hcomp_card : (Finset.univ \ Simg).card = n := by
      have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Simg)
      simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_fin, hSimg_card] at h1
      omega
    let eTop : Fin n ≃ {x : Fin n ⊕ Fin m // x ∈ Finset.univ \ Simg} :=
      Fintype.equivOfCardEq
        (by simp only [Fintype.card_fin, Fintype.card_coe]; exact hcomp_card.symm)
    let σFun : Fin n ⊕ Fin m → Fin n ⊕ Fin m :=
      Sum.elim (fun i => (eTop i).1) chosenRow
    have hσ_inj : Function.Injective σFun := by
      intro a b hab
      rcases a with i₁ | k₁ <;> rcases b with i₂ | k₂
      · simp only [σFun, Sum.elim_inl] at hab
        exact congrArg Sum.inl (eTop.injective (Subtype.ext hab))
      · simp only [σFun, Sum.elim_inl, Sum.elim_inr] at hab
        have hnot : (eTop i₁).1 ∉ Simg := (Finset.mem_sdiff.mp (eTop i₁).2).2
        exact (hnot (hab ▸ Finset.mem_image_of_mem chosenRow (Finset.mem_univ k₂))).elim
      · simp only [σFun, Sum.elim_inl, Sum.elim_inr] at hab
        have hnot : (eTop i₂).1 ∉ Simg := (Finset.mem_sdiff.mp (eTop i₂).2).2
        exact (hnot (hab.symm ▸ Finset.mem_image_of_mem chosenRow (Finset.mem_univ k₁))).elim
      · simp only [σFun, Sum.elim_inr] at hab
        exact congrArg Sum.inr (hchosen_inj hab)
    let σ : Equiv.Perm (Fin n ⊕ Fin m) :=
      Equiv.ofBijective σFun (Finite.injective_iff_bijective.mp hσ_inj)
    let B₁ : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℤ := BZ.submatrix σ id
    have hB₁_det : |B₁.det| = |BZ.det| := by
      have h := Matrix.det_permute σ BZ
      change |(BZ.submatrix σ id).det| = |BZ.det|
      rw [h, abs_mul]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> rw [h1] <;> simp
    -- Block-unitriangular matrix `E = fromBlocks 1 C 0 1` clearing the upper-right block.
    let C : Matrix (Fin n) (Fin m) ℤ := Matrix.of fun i k =>
      if rows (σ (Sum.inl i)) = rCov k then -1 else 0
    let E : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℤ := Matrix.fromBlocks 1 C 0 1
    have hE_det : E.det = 1 := by
      dsimp only [E]
      rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, mul_one]
    have hB₁_botRight : ∀ k l : Fin m, B₁ (Sum.inr k) (Sum.inr l) = if l = k then -1 else 0 := by
      intro k l
      change AZ (rows (chosenRow k)) (Sum.inr l) = _
      rcases hchosen_spec k with h1 | ⟨h1, _⟩ <;> rw [h1] <;> simp [AZ, rNonneg, rCov]
    have hC_implies_nonneg : ∀ (i : Fin n) (k : Fin m),
        rows (σ (Sum.inl i)) = rCov k → rows (chosenRow k) = rNonneg k := by
      intro i k hcov
      rcases hchosen_spec k with h1 | ⟨h2, _⟩
      · exact h1
      · have heq := hrows_inj (hcov.trans h2.symm)
        have hnot : (eTop i).1 ∉ Simg := (Finset.mem_sdiff.mp (eTop i).2).2
        have heq' : (eTop i).1 = chosenRow k := heq
        have hin : (eTop i).1 ∈ Simg :=
          heq' ▸ Finset.mem_image_of_mem chosenRow (Finset.mem_univ k)
        exact (hnot hin).elim
    have hEB₁_topRight : ∀ (i : Fin n) (l : Fin m), (E * B₁) (Sum.inl i) (Sum.inr l) = 0 := by
      intro i l
      rw [Matrix.mul_apply, Fintype.sum_sum_type]
      have h1 : ∑ j : Fin n, E (Sum.inl i) (Sum.inl j) * B₁ (Sum.inl j) (Sum.inr l) =
          B₁ (Sum.inl i) (Sum.inr l) := by
        rw [Finset.sum_eq_single i]
        · simp [E]
        · intro j _ hji; simp [E, hji.symm]
        · intro hn; exact (hn (Finset.mem_univ i)).elim
      have h2 : ∑ k : Fin m, E (Sum.inl i) (Sum.inr k) * B₁ (Sum.inr k) (Sum.inr l) =
          -C i l := by
        rw [Finset.sum_eq_single l]
        · simp [E, hB₁_botRight l l]
        · intro k _ hkl; simp [hB₁_botRight k l, hkl.symm]
        · intro hn; exact (hn (Finset.mem_univ l)).elim
      rw [h1, h2]
      change AZ (rows (σ (Sum.inl i))) (Sum.inr l) +
        -(if rows (σ (Sum.inl i)) = rCov l then -1 else 0) = 0
      rcases hri : rows (σ (Sum.inl i)) with a | a | k | k
      · simp [AZ, rCov]
      · have hne_cov : (Sum.inr (Sum.inl a) : Row) ≠ rCov l := fun h => by
          dsimp only [rCov] at h; cases h
        simp only [AZ, Matrix.of_apply, hne_cov, ↓reduceIte, neg_zero, add_zero]
        split_ifs <;> rfl
      · -- `rows (σ (Sum.inl i))` cannot be `rNonneg k` since `chosenRow k` would have picked it!
        have hnot : (eTop i).1 ∉ Simg := (Finset.mem_sdiff.mp (eTop i).2).2
        rcases hchosen_spec k with hc | ⟨_, hno⟩
        · have heq : (eTop i).1 = chosenRow k := hrows_inj (hri.trans hc.symm)
          exact (hnot (heq ▸ Finset.mem_image_of_mem chosenRow (Finset.mem_univ k))).elim
        · exact (hno _ hri).elim
      · by_cases hkl : k = l
        · subst hkl; simp [AZ, rCov]
        · have hne_cov : rCov k ≠ rCov l := fun h => hkl (by
            dsimp only [rCov] at h; cases h; rfl)
          simp [AZ, rCov, hne_cov, Ne.symm hkl]
    have hEB₁_botRight : ∀ k l : Fin m,
        (E * B₁) (Sum.inr k) (Sum.inr l) = if k = l then -1 else 0 := by
      intro k l
      rw [Matrix.mul_apply, Fintype.sum_sum_type]
      have h1 : ∑ j : Fin n, E (Sum.inr k) (Sum.inl j) * B₁ (Sum.inl j) (Sum.inr l) = 0 :=
        Finset.sum_eq_zero fun j _ => by simp [E]
      have h2 : ∑ r : Fin m, E (Sum.inr k) (Sum.inr r) * B₁ (Sum.inr r) (Sum.inr l) =
          B₁ (Sum.inr k) (Sum.inr l) := by
        rw [Finset.sum_eq_single k]
        · simp [E]
        · intro r _ hrk; simp [E, hrk.symm]
        · intro hn; exact (hn (Finset.mem_univ k)).elim
      rw [h1, zero_add, h2, hB₁_botRight k l]
      by_cases hkl : k = l <;> simp [hkl, eq_comm]
    let Bp : Matrix (Fin n) (Fin n) ℤ := fun i j => (E * B₁) (Sum.inl i) (Sum.inl j)
    let Dbot : Matrix (Fin m) (Fin n) ℤ := fun k j => (E * B₁) (Sum.inr k) (Sum.inl j)
    have hEB₁_blocks : E * B₁ = Matrix.fromBlocks Bp 0 Dbot (-1) := by
      ext r c
      rcases r with i | k <;> rcases c with j | l
      · rfl
      · simpa using hEB₁_topRight i l
      · rfl
      · rw [hEB₁_botRight k l]
        simp only [Matrix.fromBlocks_apply₂₂, Matrix.neg_apply, Matrix.one_apply]
        split_ifs <;> simp
    have hEB₁_det : |(E * B₁).det| = |Bp.det| := by
      rw [hEB₁_blocks, Matrix.det_fromBlocks_zero₁₂, Matrix.det_neg, Matrix.det_one, mul_one,
        Fintype.card_fin, abs_mul]
      have hpm : |((-1 : ℤ) ^ m)| = 1 := by rw [abs_pow]; simp
      rw [hpm, mul_one]
    have hBp_entries : ∀ i j : Fin n, |Bp i j| ≤ 1 := by
      intro i j
      dsimp only [Bp]
      rw [Matrix.mul_apply, Fintype.sum_sum_type]
      have h1 : ∑ r : Fin n, E (Sum.inl i) (Sum.inl r) * B₁ (Sum.inl r) (Sum.inl j) =
          B₁ (Sum.inl i) (Sum.inl j) := by
        rw [Finset.sum_eq_single i]
        · simp [E]
        · intro r _ hri; simp [E, hri.symm]
        · intro hn; exact (hn (Finset.mem_univ i)).elim
      have h2 : ∑ k : Fin m, E (Sum.inl i) (Sum.inr k) * B₁ (Sum.inr k) (Sum.inl j) = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        dsimp only [E, Matrix.fromBlocks_apply₁₂, C, Matrix.of_apply]
        split_ifs with hcov
        · have hnn := hC_implies_nonneg i k hcov
          have hzero : B₁ (Sum.inr k) (Sum.inl j) = 0 := by
            change AZ (rows (chosenRow k)) (Sum.inl j) = 0
            rw [hnn]; simp [AZ, rNonneg]
          rw [hzero, mul_zero]
        · rw [zero_mul]
      rw [h1, h2, add_zero]
      change |AZ (rows (σ (Sum.inl i))) (Sum.inl j)| ≤ 1
      rcases rows (σ (Sum.inl i)) with a | a | k | k
      · simp only [AZ, Matrix.of_apply]; split_ifs <;> norm_num
      · simp only [AZ, Matrix.of_apply]
        split_ifs with ha h1 h2 <;> norm_num
      · simp [AZ]
      · simp only [AZ, Matrix.of_apply, abs_neg]
        rcases hdCoeff_01 k j with h | h <;> rw [h] <;> norm_num
    have hdet_abs_eq : BZ.det.natAbs = Bp.det.natAbs := by
      have h1 : |BZ.det| = |Bp.det| := by
        rw [← hB₁_det, ← hEB₁_det, Matrix.det_mul, hE_det, one_mul]
      have h2 : (BZ.det.natAbs : ℤ) = (Bp.det.natAbs : ℤ) := by
        rw [← Int.abs_eq_natAbs, ← Int.abs_eq_natAbs, h1]
      exact Int.ofNat.inj h2
    rw [hdet_abs_eq]
    exact int_det_sq_le_pow_of_entries_le_one Bp hBp_entries
  -- Step 6: Package `a = numInt.natAbs` and `b = BZ.det.natAbs`.
  have htau_nn : 0 ≤ tauStar S cR uR := tauStar_nonneg huR
  have hb_pos : 1 ≤ BZ.det.natAbs := Int.natAbs_pos.mpr hdetZ_ne
  have hb_real_le : (BZ.det.natAbs : ℝ) ≤ (n : ℝ) ^ ((n : ℝ) / 2) := by
    have hsq : (BZ.det.natAbs : ℝ) ^ 2 ≤ (n : ℝ) ^ n := by exact_mod_cast hdet_bound
    have hsqrt : (BZ.det.natAbs : ℝ) ≤ Real.sqrt ((n : ℝ) ^ n) :=
      Real.le_sqrt_of_sq_le hsq
    refine hsqrt.trans (le_of_eq ?_)
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (n : ℝ) n,
      ← Real.rpow_mul (Nat.cast_nonneg n), mul_one_div]
  refine ⟨numInt.natAbs, BZ.det.natAbs, hb_pos, hdet_bound, hb_real_le, ?_⟩
  have hdetR_ne' : (BZ.det : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hdetZ_ne
  have hb_ne' : (BZ.det.natAbs : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have habs_eq : (BZ.det.natAbs : ℝ) * tauStar S cR uR = (numInt.natAbs : ℝ) := by
    have h := congrArg abs htau_rat
    rw [abs_mul, abs_of_nonneg htau_nn] at h
    have h1 : |(BZ.det : ℝ)| = (BZ.det.natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
    have h2 : |(numInt : ℝ)| = (numInt.natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
    rwa [h1, h2] at h
  exact (eq_div_iff hb_ne').mpr (by linarith)

end Lemma36

/-! ### Theorem 3.7 (`thm:fpt_c`): Exact FPT algorithm via continued fractions -/

section Theorem37

variable {K : Type} [Field K] [DecidableEq K]

/-- **Exact FPT algorithm for `τ*_{c, 1}`** (**Theorem 3.7**, `thm:fpt_c`, `main.tex:949-956`):
runs `incrementalBusemannProg` with accuracy `ε = 1 / (2 n^n + 1)` and recovers the exact
rational optimal value via `cfRecoverProg` with denominator cap `⌊n^{n/2}⌋ = Nat.sqrt (n ^ n)`. -/
def exactTauStarProg {n m : ℕ} {d : Fin m → ℕ}
    (S_mat : (k : Fin m) → Matrix (Fin n) (Fin (d k)) K)
    (c : Fin m → ℕ) (c_max : ℕ) : AlgRAM K ℚ := do
  let ε : ℚ := 1 / (2 * ((n ^ n : ℕ) : ℚ) + 1)
  let N := subgradIters n m (c_max : ℚ) ε
  let res ← incrementalBusemannProg S_mat (fun k => (c k : ℚ)) (fun _ => 1) (c_max : ℚ) N
  cfRecoverProg res.2 (Nat.sqrt (n ^ n))

private theorem bitLength_le_add_one (x : ℕ) : Cslib.RAM.bitLength x ≤ x + 1 := by
  have hlt : x < 2 ^ (x + 1) :=
    lt_trans Nat.lt_two_pow_self (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self x))
  exact (Cslib.RAM.bitLength_le_iff (by omega)).mpr hlt

private theorem rat_den_dvd_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ) {D : ℕ}
    (hf : ∀ i ∈ s, (f i).den ∣ D) : (∑ i ∈ s, f i).den ∣ D := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact rat_den_dvd_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem evalBusemannObj_den_dvd {n m : ℕ} {d : Fin m → ℕ}
    (S_mat : (k : Fin m) → Matrix (Fin n) (Fin (d k)) K)
    (hS_li : ∀ k, LinearIndependent K (fun h : Fin (d k) => fun r : Fin n => S_mat k r h))
    (c : Fin m → ℕ) {V : Matrix (Fin n) (Fin n) K} (hV : IsUnit V.det)
    {p : Fin n → ℚ} (hp : Antitone p) {D : ℕ}
    (hp_dvd : ∀ i : Fin n, (p i).den ∣ D) :
    (evalRAM (evalBusemannObjProg S_mat (fun k => (c k : ℚ)) (fun _ => 1) V p)).den ∣ D := by
  let S : Fin m → Submodule K (Fin n → K) :=
    fun k => Submodule.span K (Set.range fun h : Fin (d k) => fun r : Fin n => S_mat k r h)
  let F := CompleteFlag.ofBasis (basisOfMatrix V hV)
  let dCoeff : Fin m → Fin n → ℕ := fun k i =>
    Module.finrank K (S k ⊓ F.subspace i.succ : Submodule K (Fin n → K)) -
      Module.finrank K (S k ⊓ F.subspace i.castSucc : Submodule K (Fin n → K))
  let qExpr : ℚ := (∑ i : Fin n, p i) +
    ∑ k : Fin m, max 0 ((c k : ℚ) - ∑ i : Fin n, p i * (dCoeff k i : ℚ))
  have hcast : ((evalRAM (evalBusemannObjProg S_mat (fun k => (c k : ℚ))
      (fun _ => 1) V p) : ℚ) : ℝ) = (qExpr : ℝ) := by
    rw [evalRAM_evalBusemannObjProg S_mat hS_li (fun k => (c k : ℚ)) (fun _ => 1) hV hp,
      busemannObj_eq_add, busemannNegTop_eq]
    have hvec : ∑ i : Fin n, (buildingPointOfMatrix V hV p hp).vec i = ∑ i : Fin n, (p i : ℝ) := by
      refine Finset.sum_congr rfl fun i _ => vec_buildingPointOfMatrix V hV p hp i
    rw [hvec]
    have hpt : buildingPointOfMatrix V hV p hp =
        mk ⟨fun i => (p i : ℝ), antitone_ratCast hp, F⟩ := by
      have hanti : Antitone (fun i : Fin n =>
          (WithLp.toLp 2 fun j : Fin n => (p j : ℝ) : EuclideanSpace ℝ (Fin n))
            (Equiv.refl _ i)) := antitone_ratCast hp
      rw [buildingPointOfMatrix_eq_apartmentMap, apartmentMap_eq_of_antitone _ _ hanti, ofPair_eq]
      apply mk_eq_mk_of_rel
      exact ⟨funext fun _ => rfl, fun _ _ _ => by simp [F]⟩
    have hpen : ∀ k : Fin m,
        max 0 (((c k : ℚ) : ℝ) +
          busemannSubspace (S k) (buildingPointOfMatrix V hV p hp)) =
        ((max 0 ((c k : ℚ) - ∑ i : Fin n, p i * (dCoeff k i : ℚ)) : ℚ) : ℝ) := fun k => by
      rw [busemannSubspace_eq, hpt, subspacePairing_mk, repSubspacePairing_eq_sum_diff]
      push_cast
      have hsub : ∑ i : Fin n, (p i : ℝ) *
          ((Module.finrank K (S k ⊓ F.subspace i.succ : Submodule K (Fin n → K)) : ℝ) -
            (Module.finrank K (S k ⊓ F.subspace i.castSucc : Submodule K (Fin n → K)) : ℝ)) =
          ∑ i : Fin n, (p i : ℝ) * (dCoeff k i : ℝ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hmono : Module.finrank K (S k ⊓ F.subspace i.castSucc : Submodule K (Fin n → K)) ≤
            Module.finrank K (S k ⊓ F.subspace i.succ : Submodule K (Fin n → K)) :=
          Submodule.finrank_mono (inf_le_inf_left (S k) (F.mono (Fin.castSucc_le_succ i)))
        dsimp only [dCoeff]
        rw [Nat.cast_sub hmono]
      dsimp only [F] at hsub
      rw [hsub, sub_eq_add_neg]
    simp only [Rat.cast_one, one_mul, qExpr, Rat.cast_add, Rat.cast_sum]
    congr 1
    exact Finset.sum_congr rfl fun k _ => hpen k
  have hEq : evalRAM (evalBusemannObjProg S_mat (fun k => (c k : ℚ)) (fun _ => 1) V p) = qExpr :=
    Rat.cast_injective hcast
  rw [hEq]
  refine rat_den_dvd_add (rat_den_dvd_sum _ _ fun i _ => hp_dvd i)
    (rat_den_dvd_sum _ _ fun k _ => ?_)
  have hs_dvd : (∑ i : Fin n, p i * (dCoeff k i : ℚ)).den ∣ D := by
    refine rat_den_dvd_sum _ _ fun i _ => ?_
    have hmul_dvd : (p i * (dCoeff k i : ℚ)).den ∣ (p i).den * ((dCoeff k i : ℚ)).den :=
      Rat.mul_den_dvd (p i) (dCoeff k i : ℚ)
    rw [Rat.den_natCast, mul_one] at hmul_dvd
    exact dvd_trans hmul_dvd (hp_dvd i)
  by_cases h0 : (c k : ℚ) - ∑ i : Fin n, p i * (dCoeff k i : ℚ) ≤ 0
  · rw [max_eq_left h0]; simp
  · rw [max_eq_right (le_of_not_ge h0)]
    exact rat_den_dvd_sub (by simp) hs_dvd

private theorem incrementalBusemannProg_val_den_dvd {n m : ℕ} {d : Fin m → ℕ}
    (S_mat : (k : Fin m) → Matrix (Fin n) (Fin (d k)) K)
    (hS_li : ∀ k, LinearIndependent K (fun h : Fin (d k) => fun r : Fin n => S_mat k r h))
    (c : Fin m → ℕ) (c_max N : ℕ) :
    (evalRAM (incrementalBusemannProg S_mat (fun k => (c k : ℚ)) (fun _ => 1)
      (c_max : ℚ) N)).2.den ∣
      commonDenom m N (c_max : ℚ) (fun _ => 1) := by
  set D := commonDenom m N (c_max : ℚ) (fun _ => 1)
  rw [evalRAM_incrementalBusemannProg]
  dsimp only
  set init : Matrix (Fin n) (Fin n) K × (Fin n → ℚ) := (1, fun _ => 0)
  set initVal := evalRAM (evalBusemannZeroProg (K := K) (fun k => (c k : ℚ)) (fun _ => 1))
  have hloop : ∀ r ≤ N,
      let stR := (List.range r).foldl
        (fun a i => evalRAM (outerIterProg S_mat (fun k => (c k : ℚ)) (fun _ => 1)
          (c_max : ℚ) a i))
        (init, init, initVal, 1)
      IsUnit stR.1.1.det ∧ Antitone stR.1.2 ∧ (∀ j, (stR.1.2 j).den ∣ D) ∧
        stR.2.2.2 = Nat.sqrt r + 1 ∧ stR.2.2.1.den ∣ D := by
    intro r
    induction r with
    | zero =>
      intro _
      have hinit_dvd : initVal.den ∣ D := by
        dsimp only [initVal]
        rw [evalRAM_evalBusemannZeroProg]
        have hsum_int : ∑ k : Fin m, (1 : ℚ) * max 0 (c k : ℚ) =
            ((∑ k : Fin m, c k : ℕ) : ℚ) := by
          rw [Nat.cast_sum]
          refine Finset.sum_congr rfl fun k _ => by
            rw [one_mul, max_eq_right (Nat.cast_nonneg (c k))]
        rw [hsum_int, Rat.den_natCast]
        exact one_dvd D
      exact ⟨by simp [init], fun _ _ _ => le_rfl, fun _ => by simp [init], rfl, hinit_dvd⟩
    | succ r ih =>
      intro hr
      obtain ⟨hV, hanti, hdvd_cur, hs, hdvd_best⟩ := ih (Nat.le_of_succ_le hr)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set prev := (List.range r).foldl
        (fun a i => evalRAM (outerIterProg S_mat (fun k => (c k : ℚ)) (fun _ => 1)
          (c_max : ℚ) a i))
        (init, init, initVal, 1)
      change let stR := evalRAM (outerIterProg S_mat (fun k => (c k : ℚ)) (fun _ => 1)
        (c_max : ℚ) prev r); _
      rw [evalRAM_outerIterProg]
      dsimp only
      rw [evalRAM_stepZeroProg]
      have ht_eq : (c_max : ℚ) / (((m + 1 : ℕ) : ℚ) * (prev.2.2.2 : ℚ)) =
          stepSizeQ m (c_max : ℚ) r := by rw [hs]; rfl
      have ht_dvd : (stepSizeQ m (c_max : ℚ) r).den ∣ D :=
        stepSizeQ_den_dvd_common (Nat.le_of_succ_le hr) (c_max : ℚ) (fun _ => 1)
      have hp0_anti : Antitone (fun j : Fin n => max 0 (prev.1.2 j - stepSizeQ m (c_max : ℚ) r)) :=
        fun i₁ i₂ hle => max_le_max_left 0 (sub_le_sub_right (hanti hle) _)
      have hp0_dvd : ∀ j : Fin n, (max 0 (prev.1.2 j - stepSizeQ m (c_max : ℚ) r)).den ∣ D := by
        intro j
        by_cases h0 : prev.1.2 j - stepSizeQ m (c_max : ℚ) r ≤ 0
        · rw [max_eq_left h0]; simp
        · rw [max_eq_right (le_of_not_ge h0)]
          exact rat_den_dvd_sub (hdvd_cur j) ht_dvd
      have hfold_pres : ∀ (xs : List (Fin m)) (st : Matrix (Fin n) (Fin n) K × (Fin n → ℚ)),
          IsUnit st.1.det → Antitone st.2 → (∀ j, (st.2 j).den ∣ D) →
          let st' := xs.foldl (fun a k' => evalRAM (innerSubspaceStepProg (S_mat k')
            (c k' : ℚ) 1 (c_max : ℚ) (stepSizeQ m (c_max : ℚ) r) a)) st
          IsUnit st'.1.det ∧ Antitone st'.2 ∧ (∀ j, (st'.2 j).den ∣ D) := by
        intro xs
        induction xs with
        | nil => intro st h1 ha h2; exact ⟨h1, ha, h2⟩
        | cons k' xs ihx =>
          intro st h1 ha h2
          simp only [List.foldl_cons]
          apply ihx
          · rw [evalRAM_innerSubspaceStepProg]; dsimp only
            obtain ⟨hU, _, _, _, _, _⟩ := adaptedBasis_bridge h1 (hS_li k')
            split_ifs
            · exact h1
            · obtain ⟨_, hV', _, _, _, _⟩ := sortBasisPairProg_spec hU _
              exact hV'
          · rw [evalRAM_innerSubspaceStepProg]; dsimp only
            obtain ⟨hU, _, _, _, _, _⟩ := adaptedBasis_bridge h1 (hS_li k')
            split_ifs
            · exact ha
            · obtain ⟨_, _, hp'_anti, _, _, _⟩ := sortBasisPairProg_spec hU _
              exact hp'_anti
          · rw [evalRAM_innerSubspaceStepProg]; dsimp only
            obtain ⟨hU, _, _, _, _, _⟩ := adaptedBasis_bridge h1 (hS_li k')
            split_ifs
            · exact h2
            · obtain ⟨π, _, _, hp'_val, _, _⟩ := sortBasisPairProg_spec hU _
              intro j
              rw [hp'_val j]
              split_ifs
              · simp only [evalRAM_bind, evalRAM_doAddQ, evalRAM_doMinQ]
                by_cases hmin : (c_max : ℚ) ≤ st.2 (π j) + stepSizeQ m (c_max : ℚ) r * 1
                · rw [min_eq_left hmin]; simp
                · rw [min_eq_right (le_of_not_ge hmin), mul_one]
                  exact rat_den_dvd_add (h2 (π j)) ht_dvd
              · simpa [evalRAM_pure] using h2 (π j)
      rw [ht_eq]
      obtain ⟨hV', hanti', hdvd'⟩ := hfold_pres (List.finRange m)
        (prev.1.1, fun j => max 0 (prev.1.2 j - stepSizeQ m (c_max : ℚ) r)) hV hp0_anti hp0_dvd
      have hval_dvd := evalBusemannObj_den_dvd S_mat hS_li c hV' hanti' hdvd'
      have hs'_eq : (if r + 1 = prev.2.2.2 * prev.2.2.2 then prev.2.2.2 + 1 else prev.2.2.2) =
          Nat.sqrt (r + 1) + 1 := by rw [hs, ← sqrt_succ_step r]
      refine ⟨hV', hanti', hdvd', hs'_eq, ?_⟩
      split_ifs
      · exact hval_dvd
      · exact hdvd_best
  exact (hloop N le_rfl).2.2.2.2

private theorem bitLength_factorial_le (k : ℕ) :
    Cslib.RAM.bitLength (Nat.factorial k) ≤ k * (k + 1) + 1 := by
  induction k with
  | zero => simp [Cslib.RAM.bitLength]
  | succ k ih =>
    rw [Nat.factorial_succ]
    have hmul := Cslib.RAM.bitLength_mul_le (k + 1) (Nat.factorial k)
    have hk1 := bitLength_le_add_one (k + 1)
    have hcalc : (k + 1) * (k + 2) = k * (k + 1) + (2 * k + 2) := by ring
    nlinarith

private theorem fpt_per_step_arith {n m : ℕ} (hn1 : 1 ≤ n) (hm1 : 1 ≤ m) :
    28 * m * n ^ 3 + (m * (n * Nat.clog 2 n + 4 * n + 7) + 3 * n + 4) + 8 ≤
      55 * m * n ^ 3 := by
  have hclog : Nat.clog 2 n ≤ n := nat_clog_two_le n
  have h1 : n * Nat.clog 2 n ≤ n * n := Nat.mul_le_mul_left n hclog
  have h2 : n * n ≤ n ^ 3 := by nlinarith
  have h3 : n ≤ n ^ 3 := by nlinarith
  have h4 : 1 ≤ m * n ^ 3 := by nlinarith
  have h5 : m * (n * Nat.clog 2 n + 4 * n + 7) ≤ m * (12 * n ^ 3) :=
    Nat.mul_le_mul_left m (by nlinarith)
  have h6 : 3 * n + 12 ≤ 15 * m * n ^ 3 := by nlinarith
  nlinarith

private theorem fpt_totalOps_arith {n m c_max f1 r1 rcf : ℕ}
    (hn1 : 1 ≤ n) (hm1 : 1 ≤ m) (hc1 : 1 ≤ c_max)
    (N : ℕ)
    (hN_def : N = subgradIters n m (c_max : ℚ) (1 / (2 * ((n ^ n : ℕ) : ℚ) + 1)))
    (hf : f1 ≤ N * (28 * m * n ^ 3))
    (hr : r1 ≤ 3 * m + N * (m * (n * Nat.clog 2 n + 4 * n + 7) + 3 * n + 4))
    (hcf : rcf ≤ 2 * Cslib.RAM.bitLength (commonDenom m N (c_max : ℚ) (fun _ => 1)) + 2) :
    f1 + (r1 + rcf) ≤ 350000 * c_max ^ 2 * n ^ (2 * n + 5) * m ^ 3 := by
  have hnn_pos : 1 ≤ n ^ n := Nat.one_le_pow _ _ (by omega)
  have hbl_c : Cslib.RAM.bitLength (commonDenom m N (c_max : ℚ) (fun _ => 1)) ≤
      Cslib.RAM.bitLength (m + 1) + (Nat.sqrt N + 1) * (Nat.sqrt N + 2) + 1 := by
    rw [commonDenom_eq_mul]
    simp only [Rat.den_natCast, Rat.den_one, Finset.prod_const_one, one_mul, mul_one]
    have hm1' := Cslib.RAM.bitLength_mul_le (m + 1) (Nat.factorial (Nat.sqrt N + 1))
    have hfac : Cslib.RAM.bitLength (Nat.factorial (Nat.sqrt N + 1)) ≤
        (Nat.sqrt N + 1) * (Nat.sqrt N + 2) + 1 := by
      simpa only [add_assoc] using bitLength_factorial_le (Nat.sqrt N + 1)
    omega
  have hsq_N : (Nat.sqrt N + 1) * (Nat.sqrt N + 2) ≤ 4 * N + 2 := by
    have hle : Nat.sqrt N * Nat.sqrt N ≤ N := Nat.sqrt_le N
    have hle2 : Nat.sqrt N ≤ N := Nat.sqrt_le_self N
    nlinarith
  have hbl_m : Cslib.RAM.bitLength (m + 1) ≤ m + 2 := bitLength_le_add_one (m + 1)
  have hcf_le : rcf ≤ 8 * N + 2 * m + 12 := by omega
  have hN_le : N ≤ 5185 * c_max ^ 2 * m ^ 2 * n ^ (2 * n + 2) := by
    set ε : ℚ := 1 / (2 * ((n ^ n : ℕ) : ℚ) + 1)
    set P : ℕ := c_max ^ 2 * m ^ 2 * n ^ (2 * n + 2)
    have harg_le : (12 * ((m + 1 : ℕ) : ℚ) * (c_max : ℚ) * (n : ℚ) / ε) ^ 2 ≤
        ((5184 * P : ℕ) : ℚ) := by
      have hdiv : 12 * ((m + 1 : ℕ) : ℚ) * (c_max : ℚ) * (n : ℚ) / ε =
          12 * ((m + 1 : ℕ) : ℚ) * (c_max : ℚ) * (n : ℚ) * (2 * ((n ^ n : ℕ) : ℚ) + 1) := by
        dsimp only [ε]; rw [one_div, div_inv_eq_mul]
      rw [hdiv]
      have hm2 : ((m + 1 : ℕ) : ℚ) ≤ 2 * (m : ℚ) := by
        have : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm1
        push_cast; linarith
      have hnn3 : 2 * ((n ^ n : ℕ) : ℚ) + 1 ≤ 3 * ((n ^ n : ℕ) : ℚ) := by
        have : (1 : ℚ) ≤ ((n ^ n : ℕ) : ℚ) := by exact_mod_cast hnn_pos
        linarith
      have hlin : 12 * ((m + 1 : ℕ) : ℚ) * (c_max : ℚ) * (n : ℚ) *
          (2 * ((n ^ n : ℕ) : ℚ) + 1) ≤
          72 * (c_max : ℚ) * (m : ℚ) * (n : ℚ) * ((n ^ n : ℕ) : ℚ) := by
        have h1 : 12 * ((m + 1 : ℕ) : ℚ) ≤ 24 * (m : ℚ) := by linarith
        have h2 : 12 * ((m + 1 : ℕ) : ℚ) * (c_max : ℚ) * (n : ℚ) ≤
            24 * (m : ℚ) * (c_max : ℚ) * (n : ℚ) := by
          have hnn : (0 : ℚ) ≤ (c_max : ℚ) * (n : ℚ) := by positivity
          nlinarith
        have h3 := mul_le_mul h2 hnn3 (by positivity) (by positivity)
        linarith
      have hsq := pow_le_pow_left₀ (by positivity) hlin 2
      refine hsq.trans (le_of_eq ?_)
      have hpow : (n : ℚ) ^ (2 * n + 2) = (n : ℚ) ^ 2 * ((n : ℚ) ^ n) ^ 2 := by
        rw [pow_add, ← pow_mul, mul_comm 2 n]; ring
      dsimp only [P]
      push_cast
      rw [hpow]; ring
    have hceil_le : Nat.ceil ((12 * ((m + 1 : ℕ) : ℚ) * (c_max : ℚ) * (n : ℚ) / ε) ^ 2) ≤
        5184 * P := Nat.ceil_le.mpr harg_le
    have hP_ge1 : 1 ≤ P := by
      have h1 : 1 ≤ c_max ^ 2 := by nlinarith
      have h2 : 1 ≤ m ^ 2 := by nlinarith
      have h3 : 1 ≤ n ^ (2 * n + 2) := Nat.one_le_pow _ _ (by omega)
      have h12 : 1 ≤ c_max ^ 2 * m ^ 2 := Nat.mul_le_mul h1 h2
      exact Nat.mul_le_mul h12 h3
    have h5185 : 5185 * c_max ^ 2 * m ^ 2 * n ^ (2 * n + 2) = 5185 * P := by
      dsimp only [P]; ring
    rw [hN_def, h5185, subgradIters_eq_max]
    exact max_le (by omega) (hceil_le.trans (by omega))
  have hper := fpt_per_step_arith hn1 hm1
  have htot1 : f1 + (r1 + rcf) ≤ N * (55 * m * n ^ 3) + 5 * m + 12 := by
    have hsum : N * (28 * m * n ^ 3) +
        N * (m * (n * Nat.clog 2 n + 4 * n + 7) + 3 * n + 4) + 8 * N ≤ N * (55 * m * n ^ 3) := by
      have : N * (28 * m * n ^ 3) +
          N * (m * (n * Nat.clog 2 n + 4 * n + 7) + 3 * n + 4) + 8 * N =
          N * (28 * m * n ^ 3 + (m * (n * Nat.clog 2 n + 4 * n + 7) + 3 * n + 4) + 8) := by ring
      rw [this]
      exact Nat.mul_le_mul_left N hper
    omega
  have hpow_comb : n ^ (2 * n + 2) * n ^ 3 = n ^ (2 * n + 5) := by rw [← pow_add]
  have hmain : N * (55 * m * n ^ 3) ≤ 285175 * c_max ^ 2 * n ^ (2 * n + 5) * m ^ 3 := by
    have h1 := Nat.mul_le_mul_right (55 * m * n ^ 3) hN_le
    have h2 : 5185 * c_max ^ 2 * m ^ 2 * n ^ (2 * n + 2) * (55 * m * n ^ 3) =
        285175 * c_max ^ 2 * (n ^ (2 * n + 2) * n ^ 3) * m ^ 3 := by ring
    rw [h2, hpow_comb] at h1
    exact h1
  have htail : 5 * m + 12 ≤ 17 * c_max ^ 2 * n ^ (2 * n + 5) * m ^ 3 := by
    have h1 : 1 ≤ c_max ^ 2 := Nat.one_le_pow _ _ (by omega)
    have h2 : 1 ≤ n ^ (2 * n + 5) := Nat.one_le_pow _ _ (by omega)
    have h12 : 1 ≤ c_max ^ 2 * n ^ (2 * n + 5) := Nat.mul_le_mul h1 h2
    have h3 : m ≤ m ^ 3 := by
      calc m = m * 1 := (mul_one m).symm
        _ ≤ m * m ^ 2 := Nat.mul_le_mul_left m (Nat.one_le_pow _ _ (by omega))
        _ = m ^ 3 := by ring
    have h4 : 1 ≤ m ^ 3 := Nat.one_le_pow _ _ (by omega)
    have hprod1 : 1 ≤ c_max ^ 2 * n ^ (2 * n + 5) * m ^ 3 := Nat.mul_le_mul h12 h4
    have hprodm : m ≤ c_max ^ 2 * n ^ (2 * n + 5) * m ^ 3 := by
      calc m ≤ 1 * m ^ 3 := by omega
        _ ≤ (c_max ^ 2 * n ^ (2 * n + 5)) * m ^ 3 := Nat.mul_le_mul_right _ h12
    have h17 : 17 * c_max ^ 2 * n ^ (2 * n + 5) * m ^ 3 =
        17 * (c_max ^ 2 * n ^ (2 * n + 5) * m ^ 3) := by ring
    omega
  have h350 : 350000 * c_max ^ 2 * n ^ (2 * n + 5) * m ^ 3 =
      350000 * (c_max ^ 2 * n ^ (2 * n + 5) * m ^ 3) := by ring
  have h285 : 285175 * c_max ^ 2 * n ^ (2 * n + 5) * m ^ 3 =
      285175 * (c_max ^ 2 * n ^ (2 * n + 5) * m ^ 3) := by ring
  have h17' : 17 * c_max ^ 2 * n ^ (2 * n + 5) * m ^ 3 =
      17 * (c_max ^ 2 * n ^ (2 * n + 5) * m ^ 3) := by ring
  omega

/-- **Theorem 3.7** (`thm:fpt_c`, `main.tex:953-956`):
for any subspaces `S_1, …, S_m ⊆ K^n` given by linearly independent column basis matrices and
nonnegative integer weights `c_k ≤ c_max`, `exactTauStarProg S_mat c c_max` computes the exact
rational value of `τ*_{c, 1}` in `O(c_max² n^{2n+5} m³)` algebraic RAM operations. -/
theorem theorem_fpt_exact {n m : ℕ} {d : Fin m → ℕ}
    (S_mat : (k : Fin m) → Matrix (Fin n) (Fin (d k)) K)
    (hS_li : ∀ k, LinearIndependent K (fun h : Fin (d k) => fun r : Fin n => S_mat k r h))
    (c : Fin m → ℕ) (c_max : ℕ) (hc_le : ∀ k, c k ≤ c_max) :
    let S : Fin m → Submodule K (Fin n → K) :=
      fun k => Submodule.span K (Set.range fun h : Fin (d k) => fun r : Fin n => S_mat k r h)
    ((evalRAM (exactTauStarProg S_mat c c_max) : ℚ) : ℝ) =
      tauStar S (fun k => (c k : ℝ)) (fun _ => 1) ∧
    (1 ≤ n → 1 ≤ m → 1 ≤ c_max →
      totalOps (exactTauStarProg S_mat c c_max) ≤
        350000 * c_max ^ 2 * n ^ (2 * n + 5) * m ^ 3) := by
  dsimp only
  set S : Fin m → Submodule K (Fin n → K) :=
    fun k => Submodule.span K (Set.range fun h : Fin (d k) => fun r : Fin n => S_mat k r h)
  have hd : ∀ k, d k ≤ n := fun k => by
    have hcard := (hS_li k).fintype_card_le_finrank
    simpa [Fintype.card_fin, Module.finrank_pi] using hcard
  set ε : ℚ := 1 / (2 * ((n ^ n : ℕ) : ℚ) + 1)
  have hε_pos : 0 < ε := by unfold ε; positivity
  set N := subgradIters n m (c_max : ℚ) ε
  set B := Nat.sqrt (n ^ n)
  have hnn_pos : 1 ≤ n ^ n := by
    cases n with
    | zero => simp
    | succ k => exact Nat.one_le_pow _ _ (Nat.succ_pos k)
  have hB1 : 1 ≤ B := by
    have : 1 * 1 ≤ n ^ n := by omega
    exact Nat.le_sqrt.mpr this
  -- Exactness via Lemma 3.6 + Theorem 3.5 + `evalRAM_cfRecoverProg_eq`.
  obtain ⟨a, b, hb1, hb_sq, _, htau_eq⟩ := lemma_tauStar_denom_le S c
  let rQ : ℚ := (a : ℚ) / (b : ℚ)
  have hrQ_cast : (rQ : ℝ) = tauStar S (fun k => (c k : ℝ)) (fun _ => 1) := by
    dsimp only [rQ]; rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, htau_eq]
  have hrQ_den : rQ.den ≤ B := by
    have hden_le_b : rQ.den ≤ b := by
      have hdvd : rQ.den ∣ b := by
        have hq : rQ * (b : ℚ) = (a : ℚ) := div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))
        have hmul : (rQ.num : ℚ) * (b : ℚ) = (a : ℚ) * (rQ.den : ℚ) := by
          have h2 := Rat.mul_den_eq_num rQ
          linear_combination (b : ℚ) * h2.symm + (rQ.den : ℚ) * hq
        have hmul_int : rQ.num * (b : ℤ) = (a : ℤ) * (rQ.den : ℤ) := by exact_mod_cast hmul
        have hnat : rQ.num.natAbs * b = a * rQ.den := by
          have h := congrArg Int.natAbs hmul_int
          simpa [Int.natAbs_mul] using h
        exact rQ.reduced.symm.dvd_of_dvd_mul_left ⟨a, by linarith⟩
      exact Nat.le_of_dvd (by omega) hdvd
    have hb_le_B : b ≤ B := Nat.le_sqrt.mpr (by simpa [sq] using hb_sq)
    exact hden_le_b.trans hb_le_B
  obtain ⟨hV, hp, hbox, hval_eq, hacc, _⟩ := theorem_incremental_busemann S_mat hS_li
    (fun k => (c k : ℚ)) (fun _ => 1) (Nat.cast_nonneg c_max)
    (fun k => Nat.cast_le.mpr (hc_le k)) (fun _ => zero_le_one) (fun _ => le_rfl) hε_pos
  simp only [Rat.cast_natCast, Rat.cast_one] at hval_eq hacc
  set res := evalRAM (incrementalBusemannProg S_mat (fun k => (c k : ℚ)) (fun _ => 1) (c_max : ℚ) N)
  have hval_ge : (rQ : ℝ) ≤ (res.2 : ℝ) := by
    rw [hrQ_cast, hval_eq]
    exact tauStar_le_busemannObj (fun _ => zero_le_one) (fun i => (hbox i).1)
  have hval_le : (res.2 : ℝ) - (rQ : ℝ) ≤ (ε : ℝ) := by
    rw [hrQ_cast, hval_eq]
    exact hacc
  have hval_nn : 0 ≤ res.2 := by
    have hr0 : (0 : ℝ) ≤ (rQ : ℝ) := by
      rw [hrQ_cast]; exact tauStar_nonneg (fun _ => zero_le_one)
    have hres0 : (0 : ℝ) ≤ (res.2 : ℝ) := hr0.trans hval_ge
    exact_mod_cast hres0
  have hclose : |res.2 - rQ| < 1 / (2 * (B : ℚ) ^ 2) := by
    have hdiff_nn : 0 ≤ res.2 - rQ := by
      have : (0 : ℝ) ≤ ((res.2 - rQ : ℚ) : ℝ) := by rw [Rat.cast_sub]; linarith
      exact_mod_cast this
    have hdiff_le : res.2 - rQ ≤ ε := by
      have : ((res.2 - rQ : ℚ) : ℝ) ≤ (ε : ℝ) := by rw [Rat.cast_sub]; exact hval_le
      exact_mod_cast this
    rw [abs_of_nonneg hdiff_nn]
    refine lt_of_le_of_lt hdiff_le ?_
    unfold ε
    have hBsq : B * B ≤ n ^ n := Nat.sqrt_le (n ^ n)
    have hBsq_q : (B : ℚ) ^ 2 ≤ ((n ^ n : ℕ) : ℚ) := by
      have hcast : ((B * B : ℕ) : ℚ) ≤ ((n ^ n : ℕ) : ℚ) := Nat.cast_le.mpr hBsq
      rw [Nat.cast_mul, ← sq] at hcast
      exact hcast
    have hposB : (0 : ℚ) < 2 * (B : ℚ) ^ 2 := by
      have : (1 : ℚ) ≤ (B : ℚ) := by exact_mod_cast hB1
      positivity
    exact one_div_lt_one_div_of_lt hposB (by linarith)
  constructor
  · unfold exactTauStarProg
    simp only [evalRAM_bind]
    have heq := evalRAM_cfRecoverProg_eq (K := K) hval_nn hB1 hrQ_den hclose
    rw [heq, hrQ_cast]
  · intro hn1 hm1 hc1
    rw [totalOps_eq_fieldOps_add_ratOps]
    unfold exactTauStarProg
    simp only [fieldOps_bind, fieldOps_cfRecoverProg, add_zero, ratOps_bind]
    have hf := fieldOps_incrementalBusemannProg_le hd S_mat (fun k => (c k : ℚ)) (fun _ => 1)
      (c_max : ℚ) N
    have hr := ratOps_incrementalBusemannProg_le S_mat (fun k => (c k : ℚ)) (fun _ => 1)
      (c_max : ℚ) N
    have hdvd := incrementalBusemannProg_val_den_dvd S_mat hS_li c c_max N
    have hden_le : res.2.den ≤ commonDenom m N (c_max : ℚ) (fun _ => 1) :=
      Nat.le_of_dvd (commonDenom_pos m N (c_max : ℚ) (fun _ => 1)) hdvd
    have hcf : ratOps (cfRecoverProg (K := K) res.2 B) ≤
        2 * Cslib.RAM.bitLength (commonDenom m N (c_max : ℚ) (fun _ => 1)) + 2 :=
      (ratOps_cfRecoverProg_le (K := K) res.2 B).trans
        (by have := Cslib.RAM.bitLength_mono hden_le; omega)
    exact fpt_totalOps_arith hn1 hm1 hc1 N rfl hf hr hcf

end Theorem37

end Papers.arxiv_2608_13972

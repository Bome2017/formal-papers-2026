module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julius A. Zeiss, "A counterexample to the
   quantum Hedetniemi conjecture", arXiv:2609.20690, https://arxiv.org/abs/2609.20690v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.FractionalColoring.Basic
public import Papers.arxiv_2609_20690.BaseGraph
public import Papers.arxiv_2609_20690.ProductColoring

import PaperLib.Combinatorics.SimpleGraph.PairStability.ProductCvn
import PaperLib.Combinatorics.SpectralGraph.ShannonCapacity
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Spectrum
import Papers.arxiv_2609_20690.CStarPositivity
import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# Main Counterexample Theorems, Theta Multiplicativity, and Low-Chromatic Cases

Formalizes Sections 1, 3, 6, and 7 of Zeiss (`arXiv:2609.20690`): concrete counterexample bounds on
`mainG` (`card_mainG`) and `mainH`, `thm_general`, `thm_main`, `rem:hypotheses`(iii), GRSS Theorem
4.6 (`lovaszTheta_compl_tensorProd_eq_min`), `rem:theta-one-factor`, and `tensorProd_eq_bot_iff`.
-/

open scoped Finset Matrix Kronecker
public section
namespace Papers.arxiv_2609_20690

universe u

/-- Fiber clique order `t = 512` for the main counterexample. -/
@[expose] def mainT : ℕ := 512

/-- Definitional unfolding of `mainT`. -/
theorem mainT_def : mainT = 512 := rfl

/-- Base-graph vertex count `p = 2 * 512 = 1024` for the main counterexample. -/
@[expose] def mainP : ℕ := 1024

/-- Definitional unfolding of `mainP`. -/
theorem mainP_def : mainP = 1024 := rfl

/-- Target product color bound `c = 3 * 512 + 2 = 1538` for the main counterexample. -/
@[expose] def mainC : ℕ := 1538

/-- Definitional unfolding of `mainC`. -/
theorem mainC_def : mainC = 1538 := rfl

/-- First factor `G = baseGraph[K_512]` on `Fin 1024 × Fin 512` for the main counterexample. -/
@[expose] def mainG : SimpleGraph (Fin 1024 × Fin 512) :=
  baseGraph.lexProd (⊤ : SimpleGraph (Fin 512))

/-- Definitional unfolding of `mainG`. -/
theorem mainG_def : mainG = baseGraph.lexProd (⊤ : SimpleGraph (Fin 512)) := rfl

/-- Second factor `H = H_512` on `GadgetVertex 512` for the main counterexample. -/
@[expose] def mainH : SimpleGraph (GadgetVertex 512) := gadgetGraph 512

/-- Definitional unfolding of `mainH`. -/
theorem mainH_def : mainH = gadgetGraph 512 := rfl

/-- The first factor `mainG` has `524288 = 1024 * 512` vertices. -/
theorem card_mainG : Fintype.card (Fin 1024 × Fin 512) = 524288 := by simp

/-- The second factor `mainH` has `1576451 = 1025 * 1538 + 1` vertices. -/
theorem card_mainH : Fintype.card (GadgetVertex 512) = 1576451 := card_gadgetVertex 512

/-- `mainG` admits no projective `k`-coloring with `k < 1639` in any nonzero unital C⋆-algebra. -/
theorem cor_Gbound_impossibility {k : ℕ} (hk : k < 1639) {A : Type*} [CStarAlgebra A]
    [Nontrivial A] (P : Fin 1024 × Fin 512 → Fin k → A) : ¬ IsCStarColoring mainG k P := by
  have hk_real : (k : ℝ) ≤ 1638 := by exact_mod_cast Nat.lt_succ_iff.mp hk
  have hsum : matrixSum baseMatrix = 32768 := by rw [matrixSum_def, baseMatrix_sum]
  have hgap : (k : ℝ) * baseMatrix.trace < (512 : ℝ) * matrixSum baseMatrix := by
    rw [baseMatrix_trace, hsum]; nlinarith
  exact not_isCStarColoring_lexProd_top_of_lt (by decide : 1 ≤ 512) baseMatrix_posSemidef
    (isSupportedOn_iff.mpr baseMatrix_supported) hgap P

/-- Both `cstarChromaticNumber mainG` and `quantumChromaticNumber mainG` are at least `1639`. -/
theorem cor_Gbound :
    1639 ≤ cstarChromaticNumber mainG ∧ 1639 ≤ quantumChromaticNumber mainG := by
  have hcstar : 1639 ≤ cstarChromaticNumber mainG := by
    change ((1639 : ℕ) : ℕ∞) ≤ cstarChromaticNumber mainG
    rw [natCast_le_cstarChromaticNumber_iff]
    intro k hk; obtain ⟨A, _, _, P, hP⟩ := isCStarColorable_iff.mp hk
    by_contra! hlt; exact cor_Gbound_impossibility hlt P hP
  exact ⟨hcstar, hcstar.trans (cstarChromaticNumber_le_quantumChromaticNumber mainG)⟩

/-- Lower bound on the Lovász $\bar\vartheta$ number of `mainG`: `8192 / 5 ≤ mainGᶜ.lovaszTheta`. -/
theorem eq_thetaG : (8192 / 5 : ℝ) ≤ mainGᶜ.lovaszTheta := by
  let M' : Matrix (Fin 1024 × Fin 512) (Fin 1024 × Fin 512) ℝ :=
    baseMatrix.submatrix Prod.fst Prod.fst
  have hM'_psd : M'.PosSemidef := baseMatrix_posSemidef.submatrix Prod.fst
  have hM'_supp : IsSupportedOn mainG M' := isSupportedOn_iff.mpr ⟨by
      ext x y; exact baseMatrix_supported.1.apply x.1 y.1, fun x y hne hnad ↦ by
      rw [mainG_def, SimpleGraph.lexProd_adj, not_or] at hnad
      exact baseMatrix_supported.2 x.1 y.1
        (fun heq ↦ hnad.2 ⟨heq, fun hsnd ↦ hne (Prod.ext heq hsnd)⟩) hnad.1⟩
  have htr : M'.trace = 512 * 10240 := by
    simp only [M', Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show (∑ x : Fin 1024, baseMatrix x x) = 10240 from baseMatrix_trace]; norm_num
  have hsum : matrixSum M' = 512 * (512 * 32768) := by
    simp only [M', matrixSum_def, Matrix.submatrix_apply]; rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    rw [baseMatrix_sum]; norm_num
  have htr_pos : 0 < M'.trace := by rw [htr]; norm_num
  let B : Matrix (Fin 1024 × Fin 512) (Fin 1024 × Fin 512) ℝ := (M'.trace)⁻¹ • M'
  have hB_mem : B ∈ mainGᶜ.lovaszThetaSet := mem_lovaszThetaSet_compl_iff.mpr
    ⟨hM'_psd.smul (inv_nonneg.mpr htr_pos.le), by simp [B, Matrix.trace_smul, htr_pos.ne'],
      isSupportedOn_iff.mpr ⟨hM'_supp.1.smul _, fun u v huv hnad ↦ by
        simp [B, hM'_supp.2 u v huv hnad]⟩⟩
  have hB_sum : matrixSum B = 8192 / 5 := by rw [matrixSum_smul, htr, hsum]; norm_num
  exact hB_sum ▸ matrixSum_le_lovaszTheta_compl hB_mem

/-- Hoffman's ratio lower bound on `baseGraph` yields `16 / 5 ≤ baseGraphᶜ.lovaszTheta`. -/
theorem baseGraph_hoffman_bound : (16 / 5 : ℝ) ≤ baseGraphᶜ.lovaszTheta := by
  have h := (hoffman_le_lovaszTheta_compl baseGraph_regular (by decide : 1 ≤ 22)).2
  have hμ : (baseGraph.isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀
      ⟨Fintype.card (Fin 1024) - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ = -10 :=
    baseAdjMatrix_least_eigenvalue
  rw [hμ] at h; norm_num at h; exact h

/-- General counterexample theorem (`thm:general`): for `1 ≤ t`, `c = 3 * t + 2`, any `F` on
`Fin (2 * t)` without closed walks of length `3` or `5`, and `M ⪰ 0` supported on `F` with
`c * M.trace < t * matrixSum M`, `G = F[K_t]` and `H = H_t` satisfy `χ(G × H) ≤ c`, neither `G`
nor `H` has a `c`-coloring in any nonzero unital C⋆-algebra, `χ(H) ≤ c + 1`, and every `π` between
`χ_{C*}` and `χ` satisfies `π(G × H) ≤ c < c + 1 = min (π G) (π H)`. -/
theorem thm_general {t : ℕ} (ht : 1 ≤ t) (F : SimpleGraph (Fin (2 * t)))
    (hwalk : ∀ (u : Fin (2 * t)) (w : F.Walk u u), w.length ≠ 3 ∧ w.length ≠ 5)
    {M : Matrix (Fin (2 * t)) (Fin (2 * t)) ℝ} (hM_psd : M.PosSemidef)
    (hM_supp : IsSupportedOn F M)
    (hgap : ((3 * t + 2 : ℕ) : ℝ) * M.trace < (t : ℝ) * matrixSum M) :
    let c := 3 * t + 2
    let G := F.lexProd (⊤ : SimpleGraph (Fin t))
    let H := gadgetGraph t
    ((G.tensorProd H).Colorable c ∧ (G.tensorProd H).chromaticNumber ≤ c) ∧
    ((∀ {A : Type u} [CStarAlgebra A] [Nontrivial A] (P : Fin (2 * t) × Fin t → Fin c → A),
      ¬ IsCStarColoring G c P) ∧ ¬ IsCStarColorable G c) ∧
    ((∀ {A : Type u} [CStarAlgebra A] [Nontrivial A] (P : GadgetVertex t → Fin c → A),
      ¬ IsCStarColoring H c P) ∧ ¬ IsCStarColorable H c ∧
      H.Colorable (c + 1) ∧ H.chromaticNumber ≤ c + 1) ∧
    (∀ (π : ∀ {V : Type}, SimpleGraph V → ℕ∞),
      (∀ {V : Type} (X : SimpleGraph V),
        cstarChromaticNumber X ≤ π X ∧ π X ≤ X.chromaticNumber) →
      π (G.tensorProd H) ≤ c ∧ (c : ℕ∞) < c + 1 ∧ min (π G) (π H) = c + 1) := by
  intro c G H
  have hprod := prop_product F hwalk
  have hG_not := not_isCStarColorable_lexProd_top_of_lt ht hM_psd hM_supp hgap
  obtain ⟨hH_not, hH_col, _, _, hH_chi⟩ := prop_H t
  refine ⟨hprod, ⟨fun P ↦ not_isCStarColoring_lexProd_top_of_lt ht hM_psd hM_supp hgap P, hG_not⟩,
    ⟨fun P ↦ not_isCStarColoring_gadgetGraph t P, hH_not, hH_col, hH_chi.le⟩, fun π hπ ↦ ?_⟩
  have hG_cstar : ((c + 1 : ℕ) : ℕ∞) ≤ cstarChromaticNumber G := by
    rw [natCast_le_cstarChromaticNumber_iff]
    intro k hk; by_contra! hlt; exact hG_not (hk.mono (Nat.lt_succ_iff.mp hlt))
  have hH_cstar : ((c + 1 : ℕ) : ℕ∞) ≤ cstarChromaticNumber H := by
    rw [natCast_le_cstarChromaticNumber_iff]
    intro k hk; by_contra! hlt; exact hH_not (hk.mono (Nat.lt_succ_iff.mp hlt))
  have hc1 : (c : ℕ∞) + 1 = ((c + 1 : ℕ) : ℕ∞) := by norm_cast
  refine ⟨(hπ (G.tensorProd H)).2.trans hprod.2, by exact_mod_cast Nat.lt_succ_self c,
    le_antisymm ?_ ?_⟩
  · rw [hc1]; exact (min_le_right _ _).trans ((hπ H).2.trans hH_chi.le)
  · rw [hc1]; exact le_min (hG_cstar.trans (hπ G).1) (hH_cstar.trans (hπ H).1)

/-- Variant of `thm_general` assuming only that `F` has no closed walk of length `5`. -/
theorem thm_general_of_no_walk_five {t : ℕ} (ht : 1 ≤ t) (F : SimpleGraph (Fin (2 * t)))
    (h5 : ∀ (u : Fin (2 * t)) (w : F.Walk u u), w.length ≠ 5)
    {M : Matrix (Fin (2 * t)) (Fin (2 * t)) ℝ} (hM_psd : M.PosSemidef)
    (hM_supp : IsSupportedOn F M)
    (hgap : ((3 * t + 2 : ℕ) : ℝ) * M.trace < (t : ℝ) * matrixSum M) :
    let c := 3 * t + 2
    let G := F.lexProd (⊤ : SimpleGraph (Fin t))
    let H := gadgetGraph t
    ((G.tensorProd H).Colorable c ∧ (G.tensorProd H).chromaticNumber ≤ c) ∧
    ((∀ {A : Type u} [CStarAlgebra A] [Nontrivial A] (P : Fin (2 * t) × Fin t → Fin c → A),
      ¬ IsCStarColoring G c P) ∧ ¬ IsCStarColorable G c) ∧
    ((∀ {A : Type u} [CStarAlgebra A] [Nontrivial A] (P : GadgetVertex t → Fin c → A),
      ¬ IsCStarColoring H c P) ∧ ¬ IsCStarColorable H c ∧
      H.Colorable (c + 1) ∧ H.chromaticNumber ≤ c + 1) ∧
    (∀ (π : ∀ {V : Type}, SimpleGraph V → ℕ∞),
      (∀ {V : Type} (X : SimpleGraph V),
        cstarChromaticNumber X ≤ π X ∧ π X ≤ X.chromaticNumber) →
      π (G.tensorProd H) ≤ c ∧ (c : ℕ∞) < c + 1 ∧ min (π G) (π H) = c + 1) :=
  thm_general ht F (fun u w ↦ ⟨no_walk_three_of_no_walk_five h5 u w, h5 u w⟩) hM_psd hM_supp hgap

/-- Main counterexample theorem (`thm:main`, `t = 512`): `|V(mainG)| = 524288`,
`|V(mainH)| = 1576451`, `χ(mainG × mainH) ≤ 1538`, neither `mainG` nor `mainH` admits a projective
`1538`-coloring in any nonzero unital C⋆-algebra, `1639 ≤ χ_{C*}(mainG)`,
`χ_{C*}(mainH) = χ_q(mainH) = χ(mainH) = 1539`, and every `π` between `χ_{C*}` and `χ` satisfies
`π(mainG × mainH) ≤ 1538 < 1539 = min (π mainG) (π mainH)`. -/
theorem thm_main :
    Fintype.card (Fin 1024 × Fin 512) = 524288 ∧
    Fintype.card (GadgetVertex 512) = 1576451 ∧
    ((mainG.tensorProd mainH).Colorable 1538 ∧
      (mainG.tensorProd mainH).chromaticNumber ≤ 1538) ∧
    ((∀ {A : Type u} [CStarAlgebra A] [Nontrivial A]
        (P : Fin 1024 × Fin 512 → Fin 1538 → A), ¬ IsCStarColoring mainG 1538 P) ∧
      (∀ {A : Type u} [CStarAlgebra A] [Nontrivial A]
        (P : GadgetVertex 512 → Fin 1538 → A), ¬ IsCStarColoring mainH 1538 P) ∧
      1639 ≤ cstarChromaticNumber mainG ∧
      cstarChromaticNumber mainH = 1539 ∧
      quantumChromaticNumber mainH = 1539 ∧
      mainH.chromaticNumber = 1539) ∧
    (∀ (π : ∀ {V : Type}, SimpleGraph V → ℕ∞),
      (∀ {V : Type} (X : SimpleGraph V),
        cstarChromaticNumber X ≤ π X ∧ π X ≤ X.chromaticNumber) →
      π (mainG.tensorProd mainH) ≤ 1538 ∧ (1538 : ℕ∞) < 1539 ∧
        min (π mainG) (π mainH) = 1539) := by
  have hgap : ((3 * 512 + 2 : ℕ) : ℝ) * baseMatrix.trace < (512 : ℝ) * matrixSum baseMatrix := by
    rw [baseMatrix_trace, matrixSum_def, baseMatrix_sum]; norm_num
  obtain ⟨hprod, ⟨hG_no, _⟩, ⟨hH_no, _, _⟩, hpi⟩ :=
    thm_general.{u} (by decide : 1 ≤ 512) baseGraph baseGraph_no_closed_walk_three_or_five
      baseMatrix_posSemidef (isSupportedOn_iff.mpr baseMatrix_supported) hgap
  obtain ⟨_, _, hH_cstar, hH_q, hH_chi⟩ := prop_H 512
  exact ⟨card_mainG, card_mainH, hprod, ⟨hG_no, hH_no, cor_Gbound.1, hH_cstar, hH_q, hH_chi⟩, hpi⟩

/-- Explicit counterexample to Hedetniemi's conjecture for `cstarChromaticNumber`. -/
theorem hedetniemi_fails_cstarChromaticNumber :
    cstarChromaticNumber (mainG.tensorProd mainH) ≤ 1538 ∧
    min (cstarChromaticNumber mainG) (cstarChromaticNumber mainH) = 1539 ∧
    cstarChromaticNumber (mainG.tensorProd mainH) <
      min (cstarChromaticNumber mainG) (cstarChromaticNumber mainH) := by
  have h := (thm_main.{0}).2.2.2.2 cstarChromaticNumber fun X ↦
    ⟨le_rfl, (cstarChromaticNumber_le_quantumChromaticNumber X).trans
      (quantumChromaticNumber_le_chromaticNumber X)⟩
  exact ⟨h.1, h.2.2, (h.1.trans_lt h.2.1).trans_eq h.2.2.symm⟩

/-- Explicit counterexample to the quantum Hedetniemi conjecture for `quantumChromaticNumber`. -/
theorem hedetniemi_fails_quantumChromaticNumber :
    quantumChromaticNumber (mainG.tensorProd mainH) ≤ 1538 ∧
    min (quantumChromaticNumber mainG) (quantumChromaticNumber mainH) = 1539 ∧
    quantumChromaticNumber (mainG.tensorProd mainH) <
      min (quantumChromaticNumber mainG) (quantumChromaticNumber mainH) := by
  have h := (thm_main.{0}).2.2.2.2 quantumChromaticNumber fun X ↦
    ⟨cstarChromaticNumber_le_quantumChromaticNumber X, quantumChromaticNumber_le_chromaticNumber X⟩
  exact ⟨h.1, h.2.2, (h.1.trans_lt h.2.1).trans_eq h.2.2.symm⟩

private lemma lovaszTheta_eq_zero_of_isEmpty {V : Type*} [Fintype V] [IsEmpty V]
    (G : SimpleGraph V) : G.lovaszTheta = 0 := by
  have hS : G.lovaszThetaSet = ∅ := Set.eq_empty_of_forall_notMem fun B hB ↦ by
    have := hB.2.1; simp [Matrix.trace] at this
  simp [SimpleGraph.lovaszTheta_def, hS]

private lemma lovaszTheta_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) :
    0 ≤ G.lovaszTheta := by
  by_cases hV : Nonempty V
  · exact zero_le_one.trans G.one_le_lovaszTheta
  · have : IsEmpty V := not_nonempty_iff.mp hV
    rw [lovaszTheta_eq_zero_of_isEmpty]

private lemma vertexWeight_eq_sum_indepSets {V : Type*} [Fintype V] [DecidableEq V]
    (X : SimpleGraph V) (γ : Finset V → ℝ) (v : V) :
    X.vertexWeight γ v = ∑ S ∈ X.indepSets, if v ∈ S then γ S else 0 := by
  rw [SimpleGraph.vertexWeight_def, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext S; simp [SimpleGraph.mem_indepSets_iff]

/-- Remark `rem:hypotheses`(iii): for every finite simple graph `X`, the Lovász $\bar\vartheta$
number is bounded above by `X.fractionalChromaticNumber`. -/
theorem rem_hypotheses_iii_theta_le_fractionalChromaticNumber {V : Type*} [Fintype V]
    (X : SimpleGraph V) : Xᶜ.lovaszTheta ≤ X.fractionalChromaticNumber := by
  classical
  by_cases hV : Nonempty V
  · refine X.le_fractionalChromaticNumber_of_forall fun γ hγ ↦ ?_
    rw [lovaszTheta_compl_le_iff]
    intro B hB
    rcases mem_lovaszThetaSet_compl_iff.mp hB with ⟨hB_psd, hB_tr, hB_supp⟩
    let w : V → ℝ := fun v ↦ X.vertexWeight γ v
    have hw_ge : ∀ v : V, 1 ≤ w v := fun v ↦ hγ.one_le_vertexWeight v
    have hw_ne : ∀ v : V, w v ≠ 0 := fun v ↦ (zero_lt_one.trans_le (hw_ge v)).ne'
    let y : Finset V → V → ℝ := fun S u ↦ if u ∈ S then (w u)⁻¹ else 0
    have hy_sum : (∑ S ∈ X.indepSets, γ S • y S) = 1 := by
      ext u; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, y]
      have hterm : ∀ S ∈ X.indepSets, γ S * (if u ∈ S then (w u)⁻¹ else 0) =
          (if u ∈ S then γ S else 0) * (w u)⁻¹ := fun _ _ ↦ by split_ifs <;> ring
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← vertexWeight_eq_sum_indepSets]
      exact mul_inv_cancel₀ (hw_ne u)
    have hdiag_term : ∀ S ∈ X.indepSets,
        y S ⬝ᵥ (B *ᵥ y S) = ∑ u : V, if u ∈ S then B u u * (w u)⁻¹ ^ 2 else 0 := fun S hS ↦ by
      have hSind : X.IsIndepSet (S : Set V) := SimpleGraph.mem_indepSets_iff.mp hS
      simp only [dotProduct, Matrix.mulVec]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      by_cases hu : u ∈ S
      · simp only [hu, ↓reduceIte, y]; rw [Finset.sum_eq_single u]
        · simp only [hu, ↓reduceIte]; ring
        · intro v _ hvu
          by_cases hv : v ∈ S
          · simp [hB_supp.2 u v hvu.symm (fun hadj ↦ hSind hu hv hvu.symm hadj)]
          · simp [hv]
        · intro hu'; exact absurd (Finset.mem_univ u) hu'
      · simp [y, hu]
    have hquad_sum_le : ∑ S ∈ X.indepSets, γ S * (y S ⬝ᵥ (B *ᵥ y S)) ≤ 1 := by
      have hrew : ∑ S ∈ X.indepSets, γ S * (y S ⬝ᵥ (B *ᵥ y S)) = ∑ u : V, B u u * (w u)⁻¹ := by
        calc ∑ S ∈ X.indepSets, γ S * (y S ⬝ᵥ (B *ᵥ y S))
          _ = ∑ S ∈ X.indepSets, ∑ u : V,
                if u ∈ S then γ S * (B u u * (w u)⁻¹ ^ 2) else 0 :=
              Finset.sum_congr rfl fun S hS ↦ by
                rw [hdiag_term S hS, Finset.mul_sum]
                exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
          _ = ∑ u : V, ∑ S ∈ X.indepSets, (if u ∈ S then γ S else 0) * (B u u * (w u)⁻¹ ^ 2) := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
                split_ifs <;> ring
          _ = ∑ u : V, w u * (B u u * (w u)⁻¹ ^ 2) := Finset.sum_congr rfl fun u _ ↦ by
              rw [← Finset.sum_mul, ← vertexWeight_eq_sum_indepSets]
          _ = ∑ u : V, B u u * (w u)⁻¹ := Finset.sum_congr rfl fun u _ ↦ by field_simp [hw_ne u]
      rw [hrew, ← hB_tr]
      refine Finset.sum_le_sum fun u _ ↦ ?_
      simpa using mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ (hw_ge u)) hB_psd.diag_nonneg
    have hconv_nn : 0 ≤ ∑ S ∈ X.indepSets, ∑ S' ∈ X.indepSets,
        γ S * γ S' * ((y S - y S') ⬝ᵥ (B *ᵥ (y S - y S'))) :=
      Finset.sum_nonneg fun S hS ↦ Finset.sum_nonneg fun S' hS' ↦ mul_nonneg
        (mul_nonneg (hγ.nonneg hS) (hγ.nonneg hS'))
        (by simpa using hB_psd.dotProduct_mulVec_nonneg (y S - y S'))
    have hconv_id : ∑ S ∈ X.indepSets, ∑ S' ∈ X.indepSets,
          γ S * γ S' * ((y S - y S') ⬝ᵥ (B *ᵥ (y S - y S'))) =
        2 * (X.totalWeight γ * ∑ S ∈ X.indepSets, γ S * (y S ⬝ᵥ (B *ᵥ y S))) -
          2 * ((∑ S ∈ X.indepSets, γ S • y S) ⬝ᵥ (B *ᵥ (∑ S' ∈ X.indepSets, γ S' • y S'))) := by
      have hexp : ∀ S S' : Finset V, γ S * γ S' * ((y S - y S') ⬝ᵥ (B *ᵥ (y S - y S'))) =
          (γ S * (y S ⬝ᵥ (B *ᵥ y S))) * γ S' + γ S * (γ S' * (y S' ⬝ᵥ (B *ᵥ y S'))) -
            γ S * γ S' * (y S ⬝ᵥ (B *ᵥ y S')) - γ S * γ S' * (y S' ⬝ᵥ (B *ᵥ y S)) := fun _ _ ↦ by
        simp only [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct]; ring
      simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul]
      have hswap : ∑ S ∈ X.indepSets, ∑ S' ∈ X.indepSets, γ S * γ S' * (y S' ⬝ᵥ (B *ᵥ y S)) =
          ∑ S ∈ X.indepSets, ∑ S' ∈ X.indepSets, γ S * γ S' * (y S ⬝ᵥ (B *ᵥ y S')) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      have hbilin : (∑ S ∈ X.indepSets, γ S • y S) ⬝ᵥ (B *ᵥ (∑ S' ∈ X.indepSets, γ S' • y S')) =
          ∑ S ∈ X.indepSets, ∑ S' ∈ X.indepSets, γ S * γ S' * (y S ⬝ᵥ (B *ᵥ y S')) := by
        rw [sum_dotProduct]; refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [Matrix.mulVec_sum, dotProduct_sum]; refine Finset.sum_congr rfl fun S' _ ↦ ?_
        rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring
      rw [hswap, hbilin, SimpleGraph.totalWeight_def]; ring
    rw [hconv_id, hy_sum] at hconv_nn
    have hdot_ones : (1 : V → ℝ) ⬝ᵥ (B *ᵥ 1) = matrixSum B := by
      simp [matrixSum_def, dotProduct, Matrix.mulVec]
    have hmul_le : X.totalWeight γ * ∑ S ∈ X.indepSets, γ S * (y S ⬝ᵥ (B *ᵥ y S)) ≤
        X.totalWeight γ := by
      simpa using mul_le_mul_of_nonneg_left hquad_sum_le hγ.totalWeight_nonneg
    rw [hdot_ones] at hconv_nn; linarith
  · have : IsEmpty V := not_nonempty_iff.mp hV
    rw [lovaszTheta_eq_zero_of_isEmpty, X.fractionalChromaticNumber_of_isEmpty]

/-- Remark `rem:hypotheses`(iii): any graph `F` satisfying `c * M.trace < t * matrixSum M` for
some real PSD matrix `M` supported on `F` satisfies `c / t < F.fractionalChromaticNumber`. -/
theorem rem_hypotheses_iii_fractionalChromaticNumber_gt {V : Type*} [Fintype V]
    (F : SimpleGraph V) {t : ℕ} (ht : 1 ≤ t) (c : ℝ) {M : Matrix V V ℝ} (hM_psd : M.PosSemidef)
    (hM_supp : IsSupportedOn F M) (hgap : c * M.trace < (t : ℝ) * matrixSum M) :
    c / (t : ℝ) < F.fractionalChromaticNumber := by
  have hne : Nonempty V := by
    by_contra! hV
    have htr0 : M.trace = 0 := by simp [Matrix.trace]
    have hsum0 : matrixSum M = 0 := by simp [matrixSum_def]
    rw [htr0, hsum0, mul_zero, mul_zero] at hgap; exact lt_irrefl 0 hgap
  exact ((rem_hypotheses_ii F ht c).mp ⟨M, hM_psd, hM_supp, hgap⟩).trans_le
    (rem_hypotheses_iii_theta_le_fractionalChromaticNumber F)

private lemma lovaszTheta_compl_tensorProd_le_left {V W : Type*} [Fintype V] [Fintype W]
    [Nonempty V] [Nonempty W] (G : SimpleGraph V) (H : SimpleGraph W) :
    (G.tensorProd H)ᶜ.lovaszTheta ≤ Gᶜ.lovaszTheta := by
  obtain ⟨C, _, hC_diag, hC_off, hCJ⟩ := Gᶜ.exists_dual_certificate_eq_lovaszTheta
  refine SimpleGraph.lovaszTheta_le_of_dual_certificate (M := C.submatrix Prod.fst Prod.fst)
    (fun p ↦ (hC_diag p.1).le) (fun p q hpq hnad ↦ ?_) ?_
  · rw [SimpleGraph.compl_adj, not_and, not_not] at hnad
    have hGadj : G.Adj p.1 q.1 := (SimpleGraph.tensorProd_adj.mp (hnad hpq)).1
    exact hC_off p.1 q.1 hGadj.ne (fun hc ↦ hc.2 hGadj)
  · have heq : C.submatrix Prod.fst Prod.fst - Matrix.of (fun _ _ : V × W ↦ (1 : ℝ)) =
        (C - Matrix.of (fun _ _ : V ↦ (1 : ℝ))).submatrix Prod.fst Prod.fst := by ext; rfl
    rw [heq]; exact hCJ.submatrix Prod.fst

private lemma lovaszTheta_compl_tensorProd_le_right {V W : Type*} [Fintype V] [Fintype W]
    [Nonempty V] [Nonempty W] (G : SimpleGraph V) (H : SimpleGraph W) :
    (G.tensorProd H)ᶜ.lovaszTheta ≤ Hᶜ.lovaszTheta := by
  rw [SimpleGraph.lovaszTheta_congr (SimpleGraph.Iso.tensorProdComm (G := G) (H := H)).compl]
  exact lovaszTheta_compl_tensorProd_le_left H G

private lemma norm_matrix_bounds_of_mem_lovaszThetaSet_compl {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {B : Matrix V V ℝ} (hB : B ∈ Gᶜ.lovaszThetaSet)
    {M : ℝ} (hM_pos : 0 < M) (hM_ge : Gᶜ.lovaszTheta - 1 ≤ M) :
    let D_half : Matrix V V ℝ := Matrix.diagonal (fun u ↦ Real.sqrt (B u u))
    let A : Matrix V V ℝ := B - Matrix.diagonal (fun u ↦ B u u)
    let s : V → ℝ := fun u ↦ if B u u = 0 then 0 else (Real.sqrt (B u u))⁻¹
    let E : Matrix V V ℝ := Matrix.diagonal s * A * Matrix.diagonal s
    E.IsHermitian ∧ D_half * E * D_half = A ∧
    ((1 : Matrix V V ℝ) + E).PosSemidef ∧ (M • (1 : Matrix V V ℝ) - E).PosSemidef := by
  classical
  rcases mem_lovaszThetaSet_compl_iff.mp hB with ⟨hB_psd, _, hB_supp⟩
  intro D_half A s E
  have hB_diag_nn : ∀ u : V, 0 ≤ B u u := fun _ ↦ hB_psd.diag_nonneg
  have hA_symm : A.IsSymm := hB_supp.1.sub (Matrix.isSymm_diagonal _)
  have hE_symm : E.IsSymm := by
    ext u v; simp only [E, Matrix.transpose_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
    rw [hA_symm.apply u v]; ring
  have hE_herm : E.IsHermitian := hE_symm.isHermitian
  have hconj_A : D_half * E * D_half = A := by
    ext u v; simp only [D_half, E, Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hu : B u u = 0
    · have hA0 : A u v = 0 := by
        by_cases huv : u = v
        · subst huv; simp [A]
        · simp [A, huv, hB_psd.eq_zero_of_apply_self_eq_zero_left hu]
      simp [s, hu, hA0]
    · by_cases hv : B v v = 0
      · have hA0 : A u v = 0 := by
          by_cases huv : u = v
          · subst huv; simp [A]
          · simp [A, huv, hB_psd.eq_zero_of_apply_self_eq_zero_right hv]
        simp [s, hv, hA0]
      · have hsu : Real.sqrt (B u u) * s u = 1 := by
          dsimp only [s]; simp only [hu, ↓reduceIte]
          exact mul_inv_cancel₀
            (Real.sqrt_pos.mpr (lt_of_le_of_ne (hB_diag_nn u) (Ne.symm hu))).ne'
        have hsv : s v * Real.sqrt (B v v) = 1 := by
          dsimp only [s]; simp only [hv, ↓reduceIte]
          exact inv_mul_cancel₀
            (Real.sqrt_pos.mpr (lt_of_le_of_ne (hB_diag_nn v) (Ne.symm hv))).ne'
        calc Real.sqrt (B u u) * (s u * A u v * s v) * Real.sqrt (B v v)
          _ = (Real.sqrt (B u u) * s u) * A u v * (s v * Real.sqrt (B v v)) := by ring
          _ = A u v := by rw [hsu, hsv, one_mul, mul_one]
  have h1E_psd : ((1 : Matrix V V ℝ) + E).PosSemidef := by
    let Z0 : Matrix V V ℝ := Matrix.diagonal (fun u ↦ if B u u = 0 then (1 : ℝ) else 0)
    have hZ0_psd : Z0.PosSemidef :=
      Matrix.posSemidef_diagonal_iff.mpr fun _ ↦ by split_ifs <;> norm_num
    have hS_psd : (Matrix.diagonal s * B * Matrix.diagonal s).PosSemidef := by
      simpa only [(Matrix.isSymm_diagonal s).isHermitian.eq] using
        hB_psd.conjTranspose_mul_mul_same (Matrix.diagonal s)
    have heq : (1 : Matrix V V ℝ) + E = Z0 + Matrix.diagonal s * B * Matrix.diagonal s := by
      ext u v
      by_cases huv : u = v
      · subst huv
        simp only [Matrix.add_apply, Matrix.one_apply_eq, E, A, Z0, Matrix.mul_diagonal,
          Matrix.diagonal_mul, Matrix.sub_apply, Matrix.diagonal_apply_eq, sub_self, mul_zero]
        by_cases hu : B u u = 0
        · simp [s, hu]
        · have hsq : s u * B u u * s u = 1 := by
            have hne : Real.sqrt (B u u) ≠ 0 :=
              (Real.sqrt_pos.mpr (lt_of_le_of_ne (hB_diag_nn u) (Ne.symm hu))).ne'
            simp only [s, hu, ↓reduceIte]
            field_simp [hne]; exact (Real.sq_sqrt (hB_diag_nn u)).symm
          simp [hu, hsq]
      · simp [E, A, Z0, huv]
    rw [heq]; exact hZ0_psd.add hS_psd
  have hME_psd : (M • (1 : Matrix V V ℝ) - E).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      ((Matrix.isHermitian_one.smul (IsSelfAdjoint.all M)).sub hE_herm) fun x ↦ ?_
    let d : V → ℝ := fun u ↦ s u * x u
    let P : Matrix V V ℝ := Matrix.diagonal d * B * Matrix.diagonal d
    have hP_psd : P.PosSemidef := by
      simpa only [(Matrix.isSymm_diagonal d).isHermitian.eq] using
        hB_psd.conjTranspose_mul_mul_same (Matrix.diagonal d)
    have hP_supp : IsSupportedOn G P :=
      isSupportedOn_iff.mpr ⟨Matrix.isHermitian_iff_isSymm.mp hP_psd.isHermitian,
        fun u v huv hna ↦ by simp [P, hB_supp.2 u v huv hna]⟩
    have hP_tr_eq : P.trace = ∑ u : V, (if B u u = 0 then (0 : ℝ) else 1) * x u ^ 2 := by
      simp only [P, Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      by_cases hu : B u u = 0
      · simp [d, s, hu]
      · have hsq : s u ^ 2 * B u u = 1 := by
          simp only [s, hu, ↓reduceIte, inv_pow, Real.sq_sqrt (hB_diag_nn u)]
          exact inv_mul_cancel₀ hu
        calc d u * B u u * d u = (s u ^ 2 * B u u) * x u ^ 2 := by dsimp [d]; ring
          _ = (if B u u = 0 then (0 : ℝ) else 1) * x u ^ 2 := by rw [hsq]; simp [hu]
    have hP_tr_le : P.trace ≤ x ⬝ᵥ x := by
      rw [hP_tr_eq]; exact Finset.sum_le_sum fun u _ ↦ by split_ifs <;> nlinarith [sq_nonneg (x u)]
    have hP_sum_eq : matrixSum P = P.trace + x ⬝ᵥ (E *ᵥ x) := by
      have h1 : matrixSum P = ∑ u : V, ∑ v : V, (d u * B u v * d v) := by simp [P, matrixSum_def]
      have h2 : P.trace = ∑ u : V, (d u * B u u * d u) := by simp [P, Matrix.trace]
      have h3 : x ⬝ᵥ (E *ᵥ x) = ∑ u : V, ∑ v : V, d u * A u v * d v := by
        simp only [dotProduct, Matrix.mulVec, E, Matrix.mul_diagonal, Matrix.diagonal_mul,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by dsimp [d]; ring
      rw [h1, h2, h3, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hsplit : ∑ v : V, d u * B u v * d v =
          (∑ v ∈ Finset.univ.erase u, d u * B u v * d v) + d u * B u u * d u :=
        (Finset.sum_erase_add _ (fun v ↦ d u * B u v * d v) (Finset.mem_univ u)).symm
      have hsplitA : ∑ v : V, d u * A u v * d v =
          ∑ v ∈ Finset.univ.erase u, d u * B u v * d v := by
        rw [← Finset.sum_erase_add _ (fun v ↦ d u * A u v * d v) (Finset.mem_univ u)]
        simp only [A, Matrix.sub_apply, Matrix.diagonal_apply_eq, sub_self, mul_zero, zero_mul,
          add_zero]
        exact Finset.sum_congr rfl fun v hv ↦ by simp [(Finset.ne_of_mem_erase hv).symm]
      rw [hsplitA, hsplit, add_comm]
    have hxEx_le : x ⬝ᵥ (E *ᵥ x) ≤ M * (x ⬝ᵥ x) := by
      rcases eq_or_lt_of_le hP_psd.trace_nonneg with htr0 | htr_pos
      · have hd0 : ∀ u : V, d u = 0 := fun u ↦ by
          have hterm : (if B u u = 0 then (0 : ℝ) else 1) * x u ^ 2 = 0 :=
            Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ by split_ifs <;> positivity) |>.mp
              (hP_tr_eq.symm.trans htr0.symm) u (Finset.mem_univ u)
          by_cases hu : B u u = 0
          · simp [d, s, hu]
          · simp [hu] at hterm; simp [d, hterm]
        have hxEx0 : x ⬝ᵥ (E *ᵥ x) = 0 := by
          simp only [dotProduct, Matrix.mulVec, E, Matrix.mul_diagonal, Matrix.diagonal_mul,
            Finset.mul_sum]
          refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
          have hdu := hd0 u; dsimp [d] at hdu
          calc x u * (s u * A u v * s v * x v) = (s u * x u) * A u v * (s v * x v) := by ring
            _ = 0 := by rw [hdu, zero_mul, zero_mul]
        rw [hxEx0]; exact mul_nonneg hM_pos.le (Finset.sum_nonneg fun u _ ↦ mul_self_nonneg (x u))
      · let B' : Matrix V V ℝ := (P.trace)⁻¹ • P
        have hB'_mem : B' ∈ Gᶜ.lovaszThetaSet := mem_lovaszThetaSet_compl_iff.mpr
          ⟨hP_psd.smul (inv_nonneg.mpr htr_pos.le), by simp [B', Matrix.trace_smul, htr_pos.ne'],
            isSupportedOn_iff.mpr ⟨hP_supp.1.smul _, fun u v huv hnad ↦ by
              simp [B', hP_supp.2 u v huv hnad]⟩⟩
        have hP_sum_le : matrixSum P ≤ P.trace * Gᶜ.lovaszTheta := by
          have h := matrixSum_le_lovaszTheta_compl hB'_mem
          rw [matrixSum_smul, inv_mul_le_iff₀ htr_pos] at h; linarith
        rw [hP_sum_eq] at hP_sum_le
        have h1 : x ⬝ᵥ (E *ᵥ x) ≤ (Gᶜ.lovaszTheta - 1) * P.trace := by linarith
        have h2 := mul_le_mul_of_nonneg_right hM_ge htr_pos.le
        have h3 := mul_le_mul_of_nonneg_left hP_tr_le hM_pos.le
        linarith
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul]; linarith
  exact ⟨hE_herm, hconj_A, h1E_psd, hME_psd⟩

private lemma matrixSum_kronecker {V W : Type*} [Fintype V] [Fintype W]
    (M : Matrix V V ℝ) (N : Matrix W W ℝ) :
    matrixSum (M ⊗ₖ N) = matrixSum M * matrixSum N := by
  simp only [matrixSum_def, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
  calc ∑ u₁ : V, ∑ u₂ : W, ∑ v₁ : V, ∑ v₂ : W, M u₁ v₁ * N u₂ v₂
    _ = ∑ u₁ : V, ∑ u₂ : W, (∑ v₁ : V, M u₁ v₁) * ∑ v₂ : W, N u₂ v₂ :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        (Finset.sum_mul_sum _ _ _ _).symm
    _ = ∑ u₁ : V, (∑ v₁ : V, M u₁ v₁) * ∑ u₂ : W, ∑ v₂ : W, N u₂ v₂ :=
      Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
    _ = (∑ u₁ : V, ∑ v₁ : V, M u₁ v₁) * ∑ u₂ : W, ∑ v₂ : W, N u₂ v₂ :=
      (Finset.sum_mul _ _ _).symm

private lemma grss_min_le_lovaszTheta_compl {V W : Type*} [Fintype V] [Fintype W]
    [Nonempty V] [Nonempty W] (G : SimpleGraph V) (H : SimpleGraph W) :
    min Gᶜ.lovaszTheta Hᶜ.lovaszTheta ≤ (G.tensorProd H)ᶜ.lovaszTheta := by
  classical
  let θ₁ := Gᶜ.lovaszTheta; let θ₂ := Hᶜ.lovaszTheta
  by_cases h1 : θ₁ ≤ 1 ∨ θ₂ ≤ 1
  · exact (h1.elim (fun h ↦ (min_le_left _ _).trans h) (fun h ↦ (min_le_right _ _).trans h)).trans
      (G.tensorProd H)ᶜ.one_le_lovaszTheta
  · push Not at h1
    let M : ℝ := max (θ₁ - 1) (θ₂ - 1)
    have hM_pos : 0 < M := lt_of_lt_of_le (sub_pos.mpr h1.1) (le_max_left _ _)
    have hM1 : 0 < M + 1 := by linarith
    obtain ⟨B₁, hB₁_mem, hB₁_sum⟩ := exists_mem_lovaszThetaSet_compl_eq_lovaszTheta G
    obtain ⟨B₂, hB₂_mem, hB₂_sum⟩ := exists_mem_lovaszThetaSet_compl_eq_lovaszTheta H
    obtain ⟨hE₁_herm, hconj₁, h1E₁, hME₁⟩ :=
      norm_matrix_bounds_of_mem_lovaszThetaSet_compl hB₁_mem hM_pos (le_max_left _ _)
    obtain ⟨_, hconj₂, h1E₂, hME₂⟩ :=
      norm_matrix_bounds_of_mem_lovaszThetaSet_compl hB₂_mem hM_pos (le_max_right _ _)
    let D₁_half : Matrix V V ℝ := Matrix.diagonal (fun u ↦ Real.sqrt (B₁ u u))
    let D₂_half : Matrix W W ℝ := Matrix.diagonal (fun v ↦ Real.sqrt (B₂ v v))
    let A₁ : Matrix V V ℝ := B₁ - Matrix.diagonal (fun u ↦ B₁ u u)
    let A₂ : Matrix W W ℝ := B₂ - Matrix.diagonal (fun v ↦ B₂ v v)
    let s₁ : V → ℝ := fun u ↦ if B₁ u u = 0 then 0 else (Real.sqrt (B₁ u u))⁻¹
    let s₂ : W → ℝ := fun v ↦ if B₂ v v = 0 then 0 else (Real.sqrt (B₂ v v))⁻¹
    let E₁ : Matrix V V ℝ := Matrix.diagonal s₁ * A₁ * Matrix.diagonal s₁
    let E₂ : Matrix W W ℝ := Matrix.diagonal s₂ * A₂ * Matrix.diagonal s₂
    change E₁.IsHermitian at hE₁_herm; change D₁_half * E₁ * D₁_half = A₁ at hconj₁
    change ((1 : Matrix V V ℝ) + E₁).PosSemidef at h1E₁
    change (M • (1 : Matrix V V ℝ) - E₁).PosSemidef at hME₁
    change D₂_half * E₂ * D₂_half = A₂ at hconj₂
    change ((1 : Matrix W W ℝ) + E₂).PosSemidef at h1E₂
    change (M • (1 : Matrix W W ℝ) - E₂).PosSemidef at hME₂
    let D₁ : Matrix V V ℝ := Matrix.diagonal (fun u ↦ B₁ u u)
    let D₂ : Matrix W W ℝ := Matrix.diagonal (fun v ↦ B₂ v v)
    let P : Matrix (V × W) (V × W) ℝ := D₁ ⊗ₖ D₂ + M⁻¹ • (A₁ ⊗ₖ A₂)
    rcases mem_lovaszThetaSet_compl_iff.mp hB₁_mem with ⟨hB₁_psd, hB₁_tr, hB₁_supp⟩
    rcases mem_lovaszThetaSet_compl_iff.mp hB₂_mem with ⟨hB₂_psd, hB₂_tr, hB₂_supp⟩
    have hI_psd : ((1 : Matrix (V × W) (V × W) ℝ) + M⁻¹ • (E₁ ⊗ₖ E₂)).PosSemidef := by
      let U₁ : Matrix V V ℝ := (hE₁_herm.eigenvectorUnitary : Matrix V V ℝ)
      let lam : V → ℝ := hE₁_herm.eigenvalues
      have hlam_bounds : ∀ i : V, -1 ≤ lam i ∧ lam i ≤ M := fun i ↦ by
        let v : V → ℝ := ⇑(hE₁_herm.eigenvectorBasis i)
        have hv_mul : E₁ *ᵥ v = lam i • v := hE₁_herm.mulVec_eigenvectorBasis i
        have hvv : v ⬝ᵥ v = 1 := by
          have hsq : ‖hE₁_herm.eigenvectorBasis i‖ ^ 2 = 1 := by
            rw [hE₁_herm.eigenvectorBasis.orthonormal.1 i, one_pow]
          rw [PiLp.norm_sq_eq_of_L2] at hsq; simpa [dotProduct, Real.norm_eq_abs, sq, v] using hsq
        have h1_nn : 0 ≤ v ⬝ᵥ ((1 + E₁) *ᵥ v) := by simpa using h1E₁.dotProduct_mulVec_nonneg v
        have hM_nn : 0 ≤ v ⬝ᵥ ((M • 1 - E₁) *ᵥ v) := by simpa using hME₁.dotProduct_mulVec_nonneg v
        simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          hv_mul, dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul, hvv] at h1_nn hM_nn
        exact ⟨by linarith, by linarith⟩
      let K : Matrix (V × W) (V × W) ℝ :=
        (Matrix.diagonal fun i ↦ (1 + lam i) / (M + 1)) ⊗ₖ ((1 : Matrix W W ℝ) + E₂) +
          (Matrix.diagonal fun i ↦ (M - lam i) / (M * (M + 1))) ⊗ₖ
            (M • (1 : Matrix W W ℝ) - E₂)
      have hK_psd : K.PosSemidef := Matrix.PosSemidef.add
        (Matrix.PosSemidef.kronecker (Matrix.posSemidef_diagonal_iff.mpr fun i ↦
          div_nonneg (by linarith [(hlam_bounds i).1]) hM1.le) h1E₂)
        (Matrix.PosSemidef.kronecker (Matrix.posSemidef_diagonal_iff.mpr fun i ↦
          div_nonneg (by linarith [(hlam_bounds i).2]) (mul_pos hM_pos hM1).le) hME₂)
      have hK_eq : K = (1 : Matrix V V ℝ) ⊗ₖ (1 : Matrix W W ℝ) +
          M⁻¹ • ((Matrix.diagonal lam) ⊗ₖ E₂) := by
        ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
        by_cases hi : i₁ = i₂
        · subst hi; simp only [K, Matrix.add_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
            Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Matrix.sub_apply, smul_eq_mul, one_mul]
          field_simp [hM_pos.ne', hM1.ne']; ring
        · simp [K, hi]
      let S : Matrix (V × W) (V × W) ℝ := U₁ ⊗ₖ (1 : Matrix W W ℝ)
      have hS_conj : S * K * Sᴴ = (1 : Matrix (V × W) (V × W) ℝ) + M⁻¹ • (E₁ ⊗ₖ E₂) := by
        have hU₁U₁ : U₁ * U₁ᴴ = 1 := by
          simpa [U₁, Matrix.star_eq_conjTranspose] using
            Unitary.coe_mul_star_self hE₁_herm.eigenvectorUnitary
        have hE₁_eq : U₁ * Matrix.diagonal lam * U₁ᴴ = E₁ := by
          simpa [U₁, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
            Function.comp_def] using hE₁_herm.spectral_theorem.symm
        have hSH : Sᴴ = U₁ᴴ ⊗ₖ (1 : Matrix W W ℝ) := by
          ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; simp [S, Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm]
        have h1_kron : ((1 : Matrix V V ℝ) ⊗ₖ (1 : Matrix W W ℝ)) = 1 := by
          ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;>
            simp [Matrix.one_apply, Prod.ext_iff, ha, hb]
        rw [hK_eq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hSH]
        have ha : S * ((1 : Matrix V V ℝ) ⊗ₖ (1 : Matrix W W ℝ)) * (U₁ᴴ ⊗ₖ 1) = 1 := by
          dsimp only [S]; rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
            Matrix.mul_one, Matrix.mul_one, Matrix.mul_one, hU₁U₁, h1_kron]
        have hb : S * ((Matrix.diagonal lam) ⊗ₖ E₂) * (U₁ᴴ ⊗ₖ 1) = E₁ ⊗ₖ E₂ := by
          dsimp only [S]; rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
            Matrix.one_mul, Matrix.mul_one, hE₁_eq]
        rw [ha, hb]
      rw [← hS_conj]; exact hK_psd.mul_mul_conjTranspose_same S
    have hP_eq : P = (D₁_half ⊗ₖ D₂_half) *
        ((1 : Matrix (V × W) (V × W) ℝ) + M⁻¹ • (E₁ ⊗ₖ E₂)) * (D₁_half ⊗ₖ D₂_half) := by
      let dprod : V × W → ℝ := fun p ↦ Real.sqrt (B₁ p.1 p.1) * Real.sqrt (B₂ p.2 p.2)
      have hkron_diag : D₁_half ⊗ₖ D₂_half = Matrix.diagonal dprod := by
        ext ⟨u₁, u₂⟩ ⟨v₁, v₂⟩; by_cases h1 : u₁ = v₁ <;> by_cases h2 : u₂ = v₂ <;>
          simp [D₁_half, D₂_half, dprod, h1, h2, mul_comm]
      rw [hkron_diag]; ext ⟨u₁, u₂⟩ ⟨v₁, v₂⟩
      simp only [P, Matrix.add_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
        Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.one_apply, Prod.ext_iff, smul_eq_mul,
        dprod]
      have hE₁' : Real.sqrt (B₁ u₁ u₁) * E₁ u₁ v₁ * Real.sqrt (B₁ v₁ v₁) = A₁ u₁ v₁ := by
        simpa [D₁_half, Matrix.mul_diagonal, Matrix.diagonal_mul] using
          congrFun (congrFun hconj₁ u₁) v₁
      have hE₂' : Real.sqrt (B₂ u₂ u₂) * E₂ u₂ v₂ * Real.sqrt (B₂ v₂ v₂) = A₂ u₂ v₂ := by
        simpa [D₂_half, Matrix.mul_diagonal, Matrix.diagonal_mul] using
          congrFun (congrFun hconj₂ u₂) v₂
      have hmula : M⁻¹ * (A₁ u₁ v₁ * A₂ u₂ v₂) = Real.sqrt (B₁ u₁ u₁) * Real.sqrt (B₂ u₂ u₂) *
          (M⁻¹ * (E₁ u₁ v₁ * E₂ u₂ v₂)) * (Real.sqrt (B₁ v₁ v₁) * Real.sqrt (B₂ v₂ v₂)) := by
        rw [← hE₁', ← hE₂']; ring
      have hD_prod : D₁ u₁ v₁ * D₂ u₂ v₂ = Real.sqrt (B₁ u₁ u₁) * Real.sqrt (B₂ u₂ u₂) *
          (if u₁ = v₁ ∧ u₂ = v₂ then 1 else 0) *
          (Real.sqrt (B₁ v₁ v₁) * Real.sqrt (B₂ v₂ v₂)) := by
        by_cases hu : u₁ = v₁ <;> by_cases hv : u₂ = v₂
        · subst hu; subst hv
          have hd1 := Real.mul_self_sqrt (x := B₁ u₁ u₁) hB₁_psd.diag_nonneg
          have hd2 := Real.mul_self_sqrt (x := B₂ u₂ u₂) hB₂_psd.diag_nonneg
          simp only [D₁, D₂, Matrix.diagonal_apply_eq, and_self, ↓reduceIte, mul_one]
          nlinarith [hd1, hd2]
        all_goals simp [D₁, D₂, hu, hv]
      rw [hD_prod, hmula]; ring
    have hP_psd : P.PosSemidef := by
      have hD_conj : (D₁_half ⊗ₖ D₂_half)ᴴ = D₁_half ⊗ₖ D₂_half := by
        ext ⟨u₁, u₂⟩ ⟨v₁, v₂⟩
        by_cases h1 : u₁ = v₁ <;> by_cases h2 : u₂ = v₂ <;> simp [D₁_half, D₂_half, h1, h2, eq_comm]
      rw [hP_eq]; simpa only [hD_conj] using hI_psd.conjTranspose_mul_mul_same (D₁_half ⊗ₖ D₂_half)
    have hP_tr : P.trace = 1 := by
      simp only [P, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Matrix.trace_kronecker]
      have hD₁_tr : D₁.trace = 1 := by simpa [D₁, Matrix.trace] using hB₁_tr
      have hD₂_tr : D₂.trace = 1 := by simpa [D₂, Matrix.trace] using hB₂_tr
      have hA₁_tr : A₁.trace = 0 := by simp [A₁, Matrix.trace]
      rw [hD₁_tr, hD₂_tr, hA₁_tr]; ring
    have hP_supp : IsSupportedOn (G.tensorProd H) P := isSupportedOn_iff.mpr
      ⟨Matrix.isHermitian_iff_isSymm.mp hP_psd.isHermitian, by
        rintro ⟨u₁, u₂⟩ ⟨v₁, v₂⟩ hpq hnad
        rw [SimpleGraph.tensorProd_adj, not_and_or] at hnad
        have hD0 : D₁ u₁ v₁ * D₂ u₂ v₂ = 0 := by
          by_cases h1 : u₁ = v₁
          · simp [D₁, D₂, show u₂ ≠ v₂ from fun h2 ↦ hpq (Prod.ext h1 h2)]
          · simp [D₁, D₂, h1]
        have hA0 : A₁ u₁ v₁ * A₂ u₂ v₂ = 0 := by
          rcases hnad with hna1 | hna2
          · by_cases h1 : u₁ = v₁
            · subst h1; simp [A₁]
            · simp [A₁, h1, hB₁_supp.2 u₁ v₁ h1 hna1]
          · by_cases h2 : u₂ = v₂
            · subst h2; simp [A₂]
            · simp [A₂, h2, hB₂_supp.2 u₂ v₂ h2 hna2]
        simp [P, hD0, hA0]⟩
    have hP_mem : P ∈ (G.tensorProd H)ᶜ.lovaszThetaSet :=
      mem_lovaszThetaSet_compl_iff.mpr ⟨hP_psd, hP_tr, hP_supp⟩
    have hP_sum : matrixSum P = min θ₁ θ₂ := by
      have hD₁_sum : matrixSum D₁ = 1 := by
        simpa [D₁, matrixSum_def, Matrix.diagonal_apply, Matrix.trace] using hB₁_tr
      have hD₂_sum : matrixSum D₂ = 1 := by
        simpa [D₂, matrixSum_def, Matrix.diagonal_apply, Matrix.trace] using hB₂_tr
      have hA₁_sum : matrixSum A₁ = θ₁ - 1 := by
        rw [show A₁ = B₁ - D₁ from rfl, matrixSum_sub, hD₁_sum, hB₁_sum]
      have hA₂_sum : matrixSum A₂ = θ₂ - 1 := by
        rw [show A₂ = B₂ - D₂ from rfl, matrixSum_sub, hD₂_sum, hB₂_sum]
      rw [show P = D₁ ⊗ₖ D₂ + M⁻¹ • (A₁ ⊗ₖ A₂) from rfl, matrixSum_add, matrixSum_smul,
        matrixSum_kronecker, matrixSum_kronecker, hD₁_sum, hD₂_sum, hA₁_sum, hA₂_sum]
      rcases le_total θ₁ θ₂ with hle | hle
      · have hM_eq : M = θ₂ - 1 := max_eq_right (by linarith)
        rw [hM_eq, min_eq_left hle]; field_simp [show θ₂ - 1 ≠ 0 by linarith]; ring
      · have hM_eq : M = θ₁ - 1 := max_eq_left (by linarith)
        rw [hM_eq, min_eq_right hle]; field_simp [show θ₁ - 1 ≠ 0 by linarith]; ring
    exact hP_sum ▸ matrixSum_le_lovaszTheta_compl hP_mem

/-- Theorem 4.6 of Godsil–Roberson–Šámal–Severini: for all finite simple graphs `G` and `H`,
`(G.tensorProd H)ᶜ.lovaszTheta = min Gᶜ.lovaszTheta Hᶜ.lovaszTheta`. -/
theorem lovaszTheta_compl_tensorProd_eq_min {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G.tensorProd H)ᶜ.lovaszTheta = min Gᶜ.lovaszTheta Hᶜ.lovaszTheta := by
  by_cases hV : Nonempty V
  · by_cases hW : Nonempty W
    · exact le_antisymm (le_min (lovaszTheta_compl_tensorProd_le_left G H)
        (lovaszTheta_compl_tensorProd_le_right G H)) (grss_min_le_lovaszTheta_compl G H)
    · have : IsEmpty W := not_nonempty_iff.mp hW
      have : IsEmpty (V × W) := ⟨fun p ↦ IsEmpty.false p.2⟩
      rw [lovaszTheta_eq_zero_of_isEmpty, lovaszTheta_eq_zero_of_isEmpty Hᶜ,
        min_eq_right (lovaszTheta_nonneg Gᶜ)]
  · have : IsEmpty V := not_nonempty_iff.mp hV
    have : IsEmpty (V × W) := ⟨fun p ↦ IsEmpty.false p.1⟩
    rw [lovaszTheta_eq_zero_of_isEmpty, lovaszTheta_eq_zero_of_isEmpty Gᶜ,
      min_eq_left (lovaszTheta_nonneg Hᶜ)]

/-- Remark `rem:theta-one-factor`: because `mainGᶜ.lovaszTheta ≥ 8192 / 5 > 1538` while
`χ(mainG × mainH) ≤ 1538`, the second factor satisfies `mainHᶜ.lovaszTheta ≤ 1538 < 1539 =
cstarChromaticNumber mainH = quantumChromaticNumber mainH`. -/
theorem rem_theta_one_factor :
    mainHᶜ.lovaszTheta ≤ 1538 ∧ (1538 : ℕ∞) < 1539 ∧
      cstarChromaticNumber mainH = 1539 ∧ quantumChromaticNumber mainH = 1539 := by
  have hprod_col : (mainG.tensorProd mainH).Colorable 1538 :=
    (prop_product (t := 512) baseGraph baseGraph_no_closed_walk_three_or_five).1
  obtain ⟨A, _, _, P, hP⟩ := isCStarColorable_iff.mp (IsCStarColorable.of_colorable hprod_col)
  have hprod_theta : (mainG.tensorProd mainH)ᶜ.lovaszTheta ≤ 1538 := by
    simpa using lovaszTheta_compl_le_of_isCStarColoring (by decide : 1 ≤ 1538) hP
  rw [lovaszTheta_compl_tensorProd_eq_min] at hprod_theta
  have hG_gt : (1538 : ℝ) < mainGᶜ.lovaszTheta := by have := eq_thetaG; linarith
  have hH_le : mainHᶜ.lovaszTheta ≤ 1538 := by
    rcases min_cases mainGᶜ.lovaszTheta mainHᶜ.lovaszTheta with ⟨heq, _⟩ | ⟨heq, _⟩ <;> linarith
  obtain ⟨_, _, hHc, hHq, _⟩ := prop_H 512
  exact ⟨hH_le, by decide, hHc, hHq⟩

/-- The categorical product `G.tensorProd H` is edgeless if and only if `G = ⊥` or `H = ⊥`. -/
theorem tensorProd_eq_bot_iff {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) :
    G.tensorProd H = ⊥ ↔ G = ⊥ ∨ H = ⊥ := by
  simp only [SimpleGraph.eq_bot_iff_forall_not_adj, Prod.forall, SimpleGraph.tensorProd_adj,
    not_and_or]
  refine ⟨fun h ↦ ?_, fun h a b c d ↦ h.imp (fun hG ↦ hG a c) (fun hH ↦ hH b d)⟩
  by_contra! hne; obtain ⟨⟨a, c, hac⟩, ⟨b, d, hbd⟩⟩ := hne
  exact (h a b c d).elim (· hac) (· hbd)

private lemma cstar_le_one_iff {U : Type*} (X : SimpleGraph U) :
    cstarChromaticNumber X ≤ 1 ↔ X = ⊥ := by
  simpa using (isCStarColorable_iff_cstarChromaticNumber_le (G := X) (k := 1)).symm.trans
    (isCStarColorable_one_iff_eq_bot X)
private lemma quantum_le_one_iff {U : Type*} (X : SimpleGraph U) :
    quantumChromaticNumber X ≤ 1 ↔ X = ⊥ := by
  simpa using (isQuantumColorable_iff_quantumChromaticNumber_le (G := X) (k := 1)).symm.trans
    (isQuantumColorable_one_iff_eq_bot X)
private lemma cstar_le_two_iff {U : Type*} (X : SimpleGraph U) :
    cstarChromaticNumber X ≤ 2 ↔ X.IsBipartite := by
  simpa using (isCStarColorable_iff_cstarChromaticNumber_le (G := X) (k := 2)).symm.trans
    (isCStarColorable_two_iff_isBipartite X)
private lemma quantum_le_two_iff {U : Type*} (X : SimpleGraph U) :
    quantumChromaticNumber X ≤ 2 ↔ X.IsBipartite := by
  simpa using (isQuantumColorable_iff_quantumChromaticNumber_le (G := X) (k := 2)).symm.trans
    (isQuantumColorable_two_iff_isBipartite X)

/-- Case `c = 1` for `χ_{C*}`: `χ_{C*}(G × H) ≤ 1 ↔ min (χ_{C*} G) (χ_{C*} H) ≤ 1`. -/
theorem cstarChromaticNumber_tensorProd_le_one_iff {V W : Type*} (G : SimpleGraph V)
    (H : SimpleGraph W) : cstarChromaticNumber (G.tensorProd H) ≤ 1 ↔
      min (cstarChromaticNumber G) (cstarChromaticNumber H) ≤ 1 := by
  rw [min_le_iff, cstar_le_one_iff, cstar_le_one_iff, cstar_le_one_iff, tensorProd_eq_bot_iff]

/-- Case `c = 1` for `χ_q`: `χ_q(G × H) ≤ 1 ↔ min (χ_q G) (χ_q H) ≤ 1`. -/
theorem quantumChromaticNumber_tensorProd_le_one_iff {V W : Type*} (G : SimpleGraph V)
    (H : SimpleGraph W) : quantumChromaticNumber (G.tensorProd H) ≤ 1 ↔
      min (quantumChromaticNumber G) (quantumChromaticNumber H) ≤ 1 := by
  rw [min_le_iff, quantum_le_one_iff, quantum_le_one_iff, quantum_le_one_iff, tensorProd_eq_bot_iff]

/-- Case `c = 2` for `χ_{C*}`: `χ_{C*}(G × H) ≤ 2 ↔ min (χ_{C*} G) (χ_{C*} H) ≤ 2`. -/
theorem cstarChromaticNumber_tensorProd_le_two_iff {V W : Type*} (G : SimpleGraph V)
    (H : SimpleGraph W) : cstarChromaticNumber (G.tensorProd H) ≤ 2 ↔
      min (cstarChromaticNumber G) (cstarChromaticNumber H) ≤ 2 := by
  rw [min_le_iff, cstar_le_two_iff, cstar_le_two_iff, cstar_le_two_iff,
    SimpleGraph.tensorProd_isBipartite_iff]

/-- Case `c = 2` for `χ_q`: `χ_q(G × H) ≤ 2 ↔ min (χ_q G) (χ_q H) ≤ 2`. -/
theorem quantumChromaticNumber_tensorProd_le_two_iff {V W : Type*} (G : SimpleGraph V)
    (H : SimpleGraph W) : quantumChromaticNumber (G.tensorProd H) ≤ 2 ↔
      min (quantumChromaticNumber G) (quantumChromaticNumber H) ≤ 2 := by
  rw [min_le_iff, quantum_le_two_iff, quantum_le_two_iff, quantum_le_two_iff,
    SimpleGraph.tensorProd_isBipartite_iff]

end Papers.arxiv_2609_20690

end

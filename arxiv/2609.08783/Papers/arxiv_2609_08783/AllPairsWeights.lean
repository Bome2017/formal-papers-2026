module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edgar Dobriban, Rajarshi Mukherjee, James
   M. Robins, Zixiao Wang, "Improved Variance Estimation in Homoskedastic Nonparametric
   Random-Design Regression via a Two-Scale Approach", arXiv:2609.08783v1,
   https://arxiv.org/abs/2609.08783. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_08783.DyadicPartition
public import Papers.arxiv_2609_08783.ModelAndDesign
public import Papers.arxiv_2609_08783.PolySpace
public import Papers.arxiv_2609_08783.ProjectedPairBias
public import Papers.arxiv_2609_08783.ProjectionMatrices
public import Papers.arxiv_2609_08783.WitnessScreen

/-!
# All-Pairs Retained Sets, Ridge Weights, and Global Ridge Equivalence

Formalizes Appendix B and Appendix B.1 (`eq:stable-pair-screen`, `eq:stable-pair-statistic`,
`eq:pe-weights`, `eq:pe-estimator`, `lem:pe-weights-stability`, and global ridge equivalence,
`m.tex:2220--2276, 2393--2413`) of Dobriban, Mukherjee, Robins, and Wang (`arXiv:2609.08783v1`),
supporting `AllPairsExtension.lean`.

## Main declarations

* `Papers.«arxiv-2609.08783».isStableRetainedCell`,
  `Papers.«arxiv-2609.08783».stableRetainedPairs`,
  `Papers.«arxiv-2609.08783».card_cellStableRetainedPairs_le`,
  `Papers.«arxiv-2609.08783».goodWitnessCells_card_le_stableRetainedPairs_card`: retained cells
  and eligible projected pairs `ℰ_n`.
* `Papers.«arxiv-2609.08783».stablePairContrastGlobal`,
  `Papers.«arxiv-2609.08783».stablePairContrastGlobal_bias_le`,
  `Papers.«arxiv-2609.08783».stablePairStat`,
  `Papers.«arxiv-2609.08783».stablePairDist`: unit contrasts `u_e`, pair statistics `Z_e`,
  and normalized distances `s_e`.
* `Papers.«arxiv-2609.08783».stableWeight`,
  `Papers.«arxiv-2609.08783».stableWeight_sum_eq_one`,
  `Papers.«arxiv-2609.08783».abs_stableWeight_le`,
  `Papers.«arxiv-2609.08783».sum_abs_stableWeight_le`: ridge weights and stability
  (`lem:pe-weights-stability`).
* `Papers.«arxiv-2609.08783».ridgeObj`, `Papers.«arxiv-2609.08783».isMin_ridgeObj_iff`,
  `Papers.«arxiv-2609.08783».allPairsUnclippedEst`,
  `Papers.«arxiv-2609.08783».allPairsClippedEst`,
  `Papers.«arxiv-2609.08783».allPairsUnclippedEst_eq_ridge_intercept`: estimators and global
  ridge-regression equivalence.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2609_08783

/-! ### 1. Retained cells, all-pairs set `ℰ_n`, pair contrasts & distances (`m.tex:2224-2243`) -/

/-- Retained cell predicate `q < N_Q ≤ N_max` and `κ ≤ λ_min(G_Q / N_Q)` (`m.tex:2225--2226`). -/
def isStableRetainedCell {d ℓ q : ℕ} (hd : 0 < d) (r : ℕ)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) (Q : CellIndex d r) {n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (N_max : ℕ) (κ : ℝ) : Prop :=
  q < cellOccupancy hd r Q X ∧ cellOccupancy hd r Q X ≤ N_max ∧
    κ ≤ scaledGramMinEig ψ (cellNormCoords hd r Q X)

lemma isStableRetainedCell_def {d ℓ q : ℕ} (hd : 0 < d) (r : ℕ)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) (Q : CellIndex d r) {n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (N_max : ℕ) (κ : ℝ) :
    isStableRetainedCell hd r ψ Q X N_max κ ↔
      q < cellOccupancy hd r Q X ∧ cellOccupancy hd r Q X ≤ N_max ∧
        κ ≤ scaledGramMinEig ψ (cellNormCoords hd r Q X) := by rfl

/-- All-pairs retained set `ℰ_n` (`m.tex:2232--2251`) represented as triples `(Q, i, j)`. -/
noncomputable def stableRetainedPairs {d ℓ q : ℕ} (hd : 0 < d) (r : ℕ)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) {n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (N_max : ℕ) (κ h v0 : ℝ) :
    Finset (CellIndex d r × Fin n × Fin n) := by
  classical
  exact Finset.univ.filter fun e =>
    isStableRetainedCell hd r ψ e.1 X N_max κ ∧
    ∃ (hi : e.2.1 ∈ cellIndices hd r e.1 X) (hj : e.2.2 ∈ cellIndices hd r e.1 X),
      e.2.1 < e.2.2 ∧
      linfNorm (normCoord e.1 (X e.2.1) - normCoord e.1 (X e.2.2)) ≤ h ∧
      v0 ≤ pairResidNormSq ψ (finsetNormCoords e.1 (cellIndices hd r e.1 X) X)
        (((cellIndices hd r e.1 X).orderIsoOfFin rfl).symm ⟨e.2.1, hi⟩)
        (((cellIndices hd r e.1 X).orderIsoOfFin rfl).symm ⟨e.2.2, hj⟩)

lemma mem_stableRetainedPairs_iff {d ℓ q : ℕ} (hd : 0 < d) (r : ℕ)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) {n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (N_max : ℕ) (κ h v0 : ℝ)
    (e : CellIndex d r × Fin n × Fin n) :
    e ∈ stableRetainedPairs hd r ψ X N_max κ h v0 ↔
      isStableRetainedCell hd r ψ e.1 X N_max κ ∧
      ∃ (hi : e.2.1 ∈ cellIndices hd r e.1 X) (hj : e.2.2 ∈ cellIndices hd r e.1 X),
        e.2.1 < e.2.2 ∧
        linfNorm (normCoord e.1 (X e.2.1) - normCoord e.1 (X e.2.2)) ≤ h ∧
        v0 ≤ pairResidNormSq ψ (finsetNormCoords e.1 (cellIndices hd r e.1 X) X)
          (((cellIndices hd r e.1 X).orderIsoOfFin rfl).symm ⟨e.2.1, hi⟩)
          (((cellIndices hd r e.1 X).orderIsoOfFin rfl).symm ⟨e.2.2, hj⟩) := by
  classical
  simp [stableRetainedPairs]

/-- Within-cell retained pairs `ℰ_n(Q)` (`m.tex:2251`). -/
noncomputable def cellStableRetainedPairs {d ℓ q : ℕ} (hd : 0 < d) (r : ℕ)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) {n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (N_max : ℕ) (κ h v0 : ℝ) (Q : CellIndex d r) :
    Finset (CellIndex d r × Fin n × Fin n) := by
  classical
  exact (stableRetainedPairs hd r ψ X N_max κ h v0).filter fun e => e.1 = Q

lemma mem_cellStableRetainedPairs_iff {d ℓ q : ℕ} (hd : 0 < d) (r : ℕ)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) {n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (N_max : ℕ) (κ h v0 : ℝ) (Q : CellIndex d r)
    (e : CellIndex d r × Fin n × Fin n) :
    e ∈ cellStableRetainedPairs hd r ψ X N_max κ h v0 Q ↔
      e ∈ stableRetainedPairs hd r ψ X N_max κ h v0 ∧ e.1 = Q := by
  classical
  simp [cellStableRetainedPairs]

theorem card_cellStableRetainedPairs_le {d ℓ q : ℕ} (hd : 0 < d) (r : ℕ)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) {n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (N_max : ℕ) (κ h v0 : ℝ) (Q : CellIndex d r) :
    (cellStableRetainedPairs hd r ψ X N_max κ h v0 Q).card ≤ N_max.choose 2 := by
  classical
  rcases (cellStableRetainedPairs hd r ψ X N_max κ h v0 Q).eq_empty_or_nonempty with he | ⟨e₀, he₀⟩
  · rw [he, Finset.card_empty]; exact Nat.zero_le _
  rw [mem_cellStableRetainedPairs_iff, mem_stableRetainedPairs_iff] at he₀
  have hocc_le : (cellIndices hd r Q X).card ≤ N_max := by
    rw [← cellOccupancy_def, ← he₀.2]; exact he₀.1.1.2.1
  refine (Finset.card_le_card_of_injOn (fun e => ({e.2.1, e.2.2} : Finset (Fin n)))
    (fun e he => ?_) (fun e₁ he₁ e₂ he₂ heq => ?_)).trans
    ((Finset.card_powersetCard 2 _).trans_le (Nat.choose_le_choose 2 hocc_le))
  · rw [Finset.mem_coe, mem_cellStableRetainedPairs_iff, mem_stableRetainedPairs_iff] at he
    rcases he with ⟨⟨_, hi, hj, hlt, _, _⟩, rfl⟩
    exact Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr ⟨fun k hk => by
      rcases Finset.mem_insert.mp hk with rfl | hk'
      exacts [hi, (Finset.mem_singleton.mp hk') ▸ hj], Finset.card_pair hlt.ne⟩)
  · dsimp only at heq
    rw [Finset.mem_coe, mem_cellStableRetainedPairs_iff,
      mem_stableRetainedPairs_iff] at he₁ he₂
    rcases he₁ with ⟨⟨_, _, _, hlt₁, _, _⟩, hQ₁⟩
    rcases he₂ with ⟨⟨_, _, _, hlt₂, _, _⟩, hQ₂⟩
    have h1 : e₁.2.1 = e₂.2.1 ∨ e₁.2.1 = e₂.2.2 := by
      have h : e₁.2.1 ∈ ({e₂.2.1, e₂.2.2} : Finset (Fin n)) := heq ▸ by simp
      simpa using h
    have h2 : e₁.2.2 = e₂.2.1 ∨ e₁.2.2 = e₂.2.2 := by
      have h : e₁.2.2 ∈ ({e₂.2.1, e₂.2.2} : Finset (Fin n)) := heq ▸ by simp
      simpa using h
    exact Prod.ext (hQ₁.trans hQ₂.symm) (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))

theorem goodWitnessCells_card_le_stableRetainedPairs_card {d ℓ q : ℕ} (hd : 0 < d) (r : ℕ)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) {n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) {N_max : ℕ} (hN : q + 2 ≤ N_max)
    (κ h v0 : ℝ) :
    (goodWitnessCells hd r ψ X κ h v0).card ≤
      (stableRetainedPairs hd r ψ X N_max κ h v0).card := by
  classical
  refine (Finset.card_le_card (t := (stableRetainedPairs hd r ψ X N_max κ h v0).image Prod.fst)
    fun Q hQ => ?_).trans Finset.card_image_le
  rw [mem_goodWitnessCells_iff, isGoodWitnessCell_def] at hQ
  rcases hQ with ⟨hocc, hscr, hne⟩
  let p := firstEligiblePair ψ (cellNormCoords hd r Q X) h v0 hne
  have hp := (mem_eligiblePairFinset_iff ψ (cellNormCoords hd r Q X) h v0 p).mp
    (firstEligiblePair_mem ψ (cellNormCoords hd r Q X) h v0 hne)
  let i := (cellOrderIso hd r Q X p.1).1; let j := (cellOrderIso hd r Q X p.2).1
  have hi := (cellOrderIso hd r Q X p.1).2; have hj := (cellOrderIso hd r Q X p.2).2
  refine Finset.mem_image.mpr ⟨(Q, i, j),
    (mem_stableRetainedPairs_iff hd r ψ X N_max κ h v0 (Q, i, j)).mpr ?_, rfl⟩
  refine ⟨⟨by dsimp only; omega, by dsimp only; omega, hscr⟩, hi, hj,
    cellOrderIso_strictMono hd r Q X hp.1,
    by simpa [i, j, cellNormCoords_apply] using hp.2.1, ?_⟩
  have hcast : ∀ (k : Fin n) (hk : k ∈ cellIndices hd r Q X) (p₀ : Fin (cellOccupancy hd r Q X)),
      (cellOrderIso hd r Q X p₀).1 = k →
      ((cellIndices hd r Q X).orderIsoOfFin rfl).symm ⟨k, hk⟩ =
        Fin.cast (cellOccupancy_def hd r Q X) p₀ := fun k hk p₀ hp₀ =>
    ((cellIndices hd r Q X).orderIsoOfFin rfl).injective (Subtype.ext (by
      simp only [OrderIso.apply_symm_apply]; rw [← cellOrderIso_val_eq, hp₀]))
  rw [hcast i hi p.1 rfl, hcast j hj p.2 rfl,
    ← pairResidNormSq_comp_cast (cellOccupancy_def hd r Q X),
    finsetNormCoords_cellIndices_comp hd r Q X]
  exact hp.2.2

/-- Global lifted unit contrast `u_e ∈ ℝ^n` for `e = (Q, i, j)` (`m.tex:2429`). -/
noncomputable def stablePairContrastGlobal {d ℓ q : ℕ} (hd : 0 < d) (r : ℕ)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) {n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (e : CellIndex d r × Fin n × Fin n) : Fin n → ℝ :=
  if he : e.2.1 ∈ cellIndices hd r e.1 X ∧ e.2.2 ∈ cellIndices hd r e.1 X then
    let S := cellIndices hd r e.1 X; let U := finsetNormCoords e.1 S X
    let r₀ := (S.orderIsoOfFin rfl).symm ⟨e.2.1, he.1⟩
    let s₀ := (S.orderIsoOfFin rfl).symm ⟨e.2.2, he.2⟩
    finsetLiftVec S ((Real.sqrt (pairResidNormSq ψ U r₀ s₀))⁻¹ •
      (residMatrix ψ U *ᵥ pairContrast r₀ s₀))
  else 0

lemma stablePairContrastGlobal_def {d ℓ q : ℕ} (hd : 0 < d) (r : ℕ)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) {n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (e : CellIndex d r × Fin n × Fin n) :
    stablePairContrastGlobal hd r ψ X e =
      if he : e.2.1 ∈ cellIndices hd r e.1 X ∧ e.2.2 ∈ cellIndices hd r e.1 X then
        let S := cellIndices hd r e.1 X; let U := finsetNormCoords e.1 S X
        let r₀ := (S.orderIsoOfFin rfl).symm ⟨e.2.1, he.1⟩
        let s₀ := (S.orderIsoOfFin rfl).symm ⟨e.2.2, he.2⟩
        finsetLiftVec S ((Real.sqrt (pairResidNormSq ψ U r₀ s₀))⁻¹ •
          (residMatrix ψ U *ᵥ pairContrast r₀ s₀))
      else 0 := by rfl

lemma stablePairContrastGlobal_apply_mem {d ℓ q : ℕ} (hd : 0 < d) (r : ℕ)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) {n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) {e : CellIndex d r × Fin n × Fin n}
    (hi : e.2.1 ∈ cellIndices hd r e.1 X) (hj : e.2.2 ∈ cellIndices hd r e.1 X) :
    let S := cellIndices hd r e.1 X; let U := finsetNormCoords e.1 S X
    let r₀ := (S.orderIsoOfFin rfl).symm ⟨e.2.1, hi⟩
    let s₀ := (S.orderIsoOfFin rfl).symm ⟨e.2.2, hj⟩
    stablePairContrastGlobal hd r ψ X e =
      finsetLiftVec S ((Real.sqrt (pairResidNormSq ψ U r₀ s₀))⁻¹ •
        (residMatrix ψ U *ᵥ pairContrast r₀ s₀)) := by
  dsimp only; rw [stablePairContrastGlobal_def]
  split_ifs with he <;> [rfl; exact absurd ⟨hi, hj⟩ he]

lemma stablePairContrastGlobal_support {d ℓ q : ℕ} (hd : 0 < d) (r : ℕ)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) {n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (e : CellIndex d r × Fin n × Fin n)
    {i : Fin n} (hi : i ∉ cellIndices hd r e.1 X) :
    stablePairContrastGlobal hd r ψ X e i = 0 := by
  rw [stablePairContrastGlobal_def]; split_ifs <;> [exact finsetLiftVec_apply_notMem _ hi; rfl]

lemma stablePairContrastGlobal_unit {d ℓ q : ℕ} (hd : 0 < d) (r : ℕ)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) {n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) {N_max : ℕ} {κ h v0 : ℝ}
    (hκ : 0 < κ) (hv0 : 0 < v0) {e : CellIndex d r × Fin n × Fin n}
    (he : e ∈ stableRetainedPairs hd r ψ X N_max κ h v0) :
    stablePairContrastGlobal hd r ψ X e ⬝ᵥ stablePairContrastGlobal hd r ψ X e = 1 := by
  rcases (mem_stableRetainedPairs_iff hd r ψ X N_max κ h v0 e).mp he with
    ⟨⟨hocc_gt, _, hscr⟩, hi, hj, _, _, hv⟩
  have hq : 0 < q := basis_dim_pos ψ
  have hm_pos : 0 < (cellIndices hd r e.1 X).card := by rw [← cellOccupancy_def]; omega
  have hscr' : κ ≤ scaledGramMinEig ψ (finsetNormCoords e.1 (cellIndices hd r e.1 X) X) := by
    rwa [← finsetNormCoords_cellIndices_comp hd r e.1 X,
      scaledGramMinEig_comp_cast (cellOccupancy_def hd r e.1 X)] at hscr
  have hG := gramMatrix_posDef_of_scaledGramMinEig_pos ψ _ hq hm_pos (lt_of_lt_of_le hκ hscr')
  have hv_pos : 0 < pairResidNormSq ψ (finsetNormCoords e.1 (cellIndices hd r e.1 X) X)
      (((cellIndices hd r e.1 X).orderIsoOfFin rfl).symm ⟨e.2.1, hi⟩)
      (((cellIndices hd r e.1 X).orderIsoOfFin rfl).symm ⟨e.2.2, hj⟩) := lt_of_lt_of_le hv0 hv
  rw [stablePairContrastGlobal_apply_mem hd r ψ X hi hj, finsetLiftVec_dotProduct_self]
  simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul]
  rw [← dotProduct_residMatrix_eq_normSq ψ _ hG, ← pairResidNormSq_def, ← mul_assoc, ← mul_inv,
    Real.mul_self_sqrt hv_pos.le, inv_mul_cancel₀ hv_pos.ne']

lemma stablePairContrastGlobal_disjoint_dot {d ℓ q : ℕ} (hd : 0 < d) (r : ℕ)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) {n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) {e₁ e₂ : CellIndex d r × Fin n × Fin n}
    (hne : e₁.1 ≠ e₂.1) :
    stablePairContrastGlobal hd r ψ X e₁ ⬝ᵥ stablePairContrastGlobal hd r ψ X e₂ = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  have hdisj := pairwise_disjoint_cellIndices hd r X (Set.mem_univ e₁.1) (Set.mem_univ e₂.1) hne
  by_cases hi₁ : i ∈ cellIndices hd r e₁.1 X
  · rw [stablePairContrastGlobal_support hd r ψ X e₂ (Finset.disjoint_left.mp hdisj hi₁), mul_zero]
  · rw [stablePairContrastGlobal_support hd r ψ X e₁ hi₁, zero_mul]

/-- Projected bias bound for every retained pair contrast `u_e` (`lem:pe-bias bound`,
`m.tex:2434`): `(u_eᵀ f)² ≤ C_bias² H^{2 β_b} h²`. -/
theorem stablePairContrastGlobal_bias_le (c : ModelConstants) (hd : 0 < c.d) {q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d (ellSmooth c.β_b)))
    {κ v0 : ℝ} (hκ : 0 < κ) (hv0 : 0 < v0) :
    ∃ C_bias > 0, ∀ (r : ℕ) {n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin c.d)) (N_max : ℕ)
      {h : ℝ}, 0 ≤ h → h ≤ 1 → ∀ {e : CellIndex c.d r × Fin n × Fin n},
      e ∈ stableRetainedPairs hd r ψ X N_max κ h v0 →
      ∀ {θ : RegressionParam c.d}, InTheta c θ →
        (stablePairContrastGlobal hd r ψ X e ⬝ᵥ (fun i => θ.f (X i))) ^ 2 ≤
          C_bias ^ 2 * ((2 ^ r : ℝ) ^ (-(1 : ℝ) / c.d)) ^ (2 * c.β_b) * h ^ 2 := by
  obtain ⟨C, hC_pos, hC⟩ := projected_pair_bias_bound_local c hd ψ hκ hv0
  refine ⟨C, hC_pos, fun r n X N_max h hh0 hh1 e he θ hθ => ?_⟩
  rcases (mem_stableRetainedPairs_iff hd r ψ X N_max κ h v0 e).mp he with
    ⟨⟨hocc_gt, _, hscr⟩, hi, hj, _, hclose, hv⟩
  set S := cellIndices hd r e.1 X
  let X_sub : Fin S.card → EuclideanSpace ℝ (Fin c.d) := fun k => X (S.orderIsoOfFin rfl k).1
  let r₀ := (S.orderIsoOfFin rfl).symm ⟨e.2.1, hi⟩
  let s₀ := (S.orderIsoOfFin rfl).symm ⟨e.2.2, hj⟩
  have hm_pos : 0 < S.card := by
    change 0 < (cellIndices hd r e.1 X).card; rw [← cellOccupancy_def]; omega
  have hX_cell : ∀ k, X_sub k ∈ cellSet hd r e.1 := fun k =>
    (mem_cellIndices_iff hd r e.1 X _).mp (S.orderIsoOfFin rfl k).2
  have hU_eq : finsetNormCoords e.1 S X = normCoord e.1 ∘ X_sub :=
    funext fun k => finsetNormCoords_apply e.1 S X k
  have hscr' : κ ≤ scaledGramMinEig ψ (normCoord e.1 ∘ X_sub) := by
    rw [← finsetNormCoords_cellIndices_comp hd r e.1 X,
      scaledGramMinEig_comp_cast (cellOccupancy_def hd r e.1 X)] at hscr; rwa [← hU_eq]
  have hr₀ : X_sub r₀ = X e.2.1 :=
    congrArg X (congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨e.2.1, hi⟩))
  have hs₀ : X_sub s₀ = X e.2.2 :=
    congrArg X (congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨e.2.2, hj⟩))
  rcases ((InTheta_def c θ).mp hθ).2.1 with ⟨fExt, hfExt, hExt⟩
  have hbound := hC r e.1 hm_pos X_sub hX_cell hscr' (r₀ := r₀) (s₀ := s₀) hh0 hh1
    (by rwa [hr₀, hs₀]) (by rwa [← hU_eq]) fExt hfExt
  dsimp only at hbound
  let U := normCoord e.1 ∘ X_sub; let fExtVec : Fin S.card → ℝ := fun k => fExt (X_sub k)
  have hf_eq : (fun k => θ.f (X_sub k)) = fExtVec :=
    funext fun k => hExt (X_sub k) (cellSet_subset_unitCube hd r e.1 (hX_cell k))
  have hdot : stablePairContrastGlobal hd r ψ X e ⬝ᵥ (fun i => θ.f (X i)) =
      (pairContrast r₀ s₀ ⬝ᵥ (residMatrix ψ U *ᵥ fExtVec)) /
        Real.sqrt (pairResidNormSq ψ U r₀ s₀) := by
    rw [stablePairContrastGlobal_apply_mem hd r ψ X hi hj, finsetLiftVec_dotProduct_fn]
    change ((Real.sqrt (pairResidNormSq ψ (finsetNormCoords e.1 S X) r₀ s₀))⁻¹ •
      (residMatrix ψ (finsetNormCoords e.1 S X) *ᵥ pairContrast r₀ s₀)) ⬝ᵥ
        (fun k => θ.f (X_sub k)) = _
    rw [hU_eq, hf_eq, smul_dotProduct, smul_eq_mul, div_eq_inv_mul]
    congr 1; rw [dotProduct_comm _ fExtVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      (residMatrix_isSymm ψ U).eq, dotProduct_comm]
  let H : ℝ := (2 ^ r : ℝ) ^ (-(1 : ℝ) / c.d)
  rw [hdot, ← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) hbound 2).trans_eq (by
    rw [mul_pow, mul_pow, ← Real.rpow_natCast (H ^ c.β_b) 2,
      ← Real.rpow_mul (by positivity : 0 ≤ H), Nat.cast_ofNat, mul_comm c.β_b 2])

/-- Pair quadratic statistic `Z_e = (u_eᵀ Y)² = (d_eᵀ R_Q Y_Q)² / v_e`
(`eq:stable-pair-statistic`, `m.tex:2240`). -/
noncomputable def stablePairStat {d ℓ q : ℕ} (hd : 0 < d) (r : ℕ)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) {n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
    (e : CellIndex d r × Fin n × Fin n) : ℝ :=
  (stablePairContrastGlobal hd r ψ X e ⬝ᵥ Y) ^ 2

lemma stablePairStat_def {d ℓ q : ℕ} (hd : 0 < d) (r : ℕ)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) {n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
    (e : CellIndex d r × Fin n × Fin n) :
    stablePairStat hd r ψ X Y e = (stablePairContrastGlobal hd r ψ X e ⬝ᵥ Y) ^ 2 := by rfl

lemma stablePairStat_eq_div {d ℓ q : ℕ} (hd : 0 < d) (r : ℕ)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) {n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
    {e : CellIndex d r × Fin n × Fin n}
    (hi : e.2.1 ∈ cellIndices hd r e.1 X) (hj : e.2.2 ∈ cellIndices hd r e.1 X)
    (hv : 0 ≤ pairResidNormSq ψ (finsetNormCoords e.1 (cellIndices hd r e.1 X) X)
      (((cellIndices hd r e.1 X).orderIsoOfFin rfl).symm ⟨e.2.1, hi⟩)
      (((cellIndices hd r e.1 X).orderIsoOfFin rfl).symm ⟨e.2.2, hj⟩)) :
    let S := cellIndices hd r e.1 X; let U := finsetNormCoords e.1 S X
    let r₀ := (S.orderIsoOfFin rfl).symm ⟨e.2.1, hi⟩
    let s₀ := (S.orderIsoOfFin rfl).symm ⟨e.2.2, hj⟩
    stablePairStat hd r ψ X Y e =
      (pairContrast r₀ s₀ ⬝ᵥ (residMatrix ψ U *ᵥ fun k => Y (S.orderIsoOfFin rfl k).1)) ^ 2 /
        pairResidNormSq ψ U r₀ s₀ := by
  dsimp only; set S := cellIndices hd r e.1 X; set U := finsetNormCoords e.1 S X
  set r₀ := (S.orderIsoOfFin rfl).symm ⟨e.2.1, hi⟩
  set s₀ := (S.orderIsoOfFin rfl).symm ⟨e.2.2, hj⟩
  set Y_Q : Fin S.card → ℝ := fun k => Y (S.orderIsoOfFin rfl k).1
  rw [stablePairStat_def, stablePairContrastGlobal_apply_mem hd r ψ X hi hj,
    finsetLiftVec_dotProduct_fn]
  change (((Real.sqrt (pairResidNormSq ψ U r₀ s₀))⁻¹ •
    (residMatrix ψ U *ᵥ pairContrast r₀ s₀)) ⬝ᵥ Y_Q) ^ 2 = _
  rw [smul_dotProduct, smul_eq_mul, mul_pow, inv_pow, ← div_eq_inv_mul,
    dotProduct_comm _ Y_Q, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    (residMatrix_isSymm ψ U).eq, dotProduct_comm, Real.sq_sqrt hv]

/-- Normalized squared feature distance `s_e = ‖U_i - U_j‖₂² / h²`
(`eq:stable-pair-statistic`, `m.tex:2242`). -/
noncomputable def stablePairDist {d : ℕ} (r : ℕ) {n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (h : ℝ) (e : CellIndex d r × Fin n × Fin n) : ℝ :=
  ‖normCoord e.1 (X e.2.1) - normCoord e.1 (X e.2.2)‖ ^ 2 / h ^ 2

lemma stablePairDist_def {d : ℕ} (r : ℕ) {n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (h : ℝ) (e : CellIndex d r × Fin n × Fin n) :
    stablePairDist r X h e =
      ‖normCoord e.1 (X e.2.1) - normCoord e.1 (X e.2.2)‖ ^ 2 / h ^ 2 := by rfl

lemma stablePairDist_nonneg {d : ℕ} (r : ℕ) {n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (h : ℝ) (e : CellIndex d r × Fin n × Fin n) :
    0 ≤ stablePairDist r X h e := by rw [stablePairDist_def]; positivity

lemma stablePairDist_le_dim {d ℓ q : ℕ} (hd : 0 < d) (r : ℕ)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) {n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (N_max : ℕ) (κ : ℝ) {h v0 : ℝ} (hh : 0 < h)
    {e : CellIndex d r × Fin n × Fin n}
    (he : e ∈ stableRetainedPairs hd r ψ X N_max κ h v0) :
    stablePairDist r X h e ≤ (d : ℝ) := by
  rcases (mem_stableRetainedPairs_iff hd r ψ X N_max κ h v0 e).mp he with ⟨_, _, _, _, hclose, _⟩
  rw [stablePairDist_def, div_le_iff₀ (sq_pos_of_pos hh)]
  have hnorm := (norm_le_sqrt_mul_linfNorm _).trans
    (mul_le_mul_of_nonneg_left hclose (Real.sqrt_nonneg _))
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans_eq
    (by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)])

/-! ### 2. Ridge-intercept weights `w_e`, weight stability (`lem:pe-weights-stability`),
and global ridge equivalence (`m.tex:2267--2276, 2393--2413`) -/

/-- Mean normalized squared distance `s̄ = M_n⁻¹ ∑_{e ∈ ℰ_n} s_e` (`m.tex:2251`). -/
noncomputable def stableAvgDist {d ℓ q : ℕ} (hd : 0 < d) (r : ℕ)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) {n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (N_max : ℕ) (κ h v0 : ℝ) : ℝ :=
  let E := stableRetainedPairs hd r ψ X N_max κ h v0
  (E.card : ℝ)⁻¹ * ∑ e ∈ E, stablePairDist r X h e

lemma stableAvgDist_def {d ℓ q : ℕ} (hd : 0 < d) (r : ℕ)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) {n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (N_max : ℕ) (κ h v0 : ℝ) :
    stableAvgDist hd r ψ X N_max κ h v0 =
      ((stableRetainedPairs hd r ψ X N_max κ h v0).card : ℝ)⁻¹ *
        ∑ e ∈ stableRetainedPairs hd r ψ X N_max κ h v0, stablePairDist r X h e := by rfl

/-- Centered distance sum of squares `S_s = ∑_{e ∈ ℰ_n} (s_e - s̄)²` (`m.tex:2251`). -/
noncomputable def stableSumSqDist {d ℓ q : ℕ} (hd : 0 < d) (r : ℕ)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) {n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (N_max : ℕ) (κ h v0 : ℝ) : ℝ :=
  let E := stableRetainedPairs hd r ψ X N_max κ h v0
  ∑ e ∈ E, (stablePairDist r X h e - stableAvgDist hd r ψ X N_max κ h v0) ^ 2

lemma stableSumSqDist_def {d ℓ q : ℕ} (hd : 0 < d) (r : ℕ)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) {n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (N_max : ℕ) (κ h v0 : ℝ) :
    stableSumSqDist hd r ψ X N_max κ h v0 =
      ∑ e ∈ stableRetainedPairs hd r ψ X N_max κ h v0,
        (stablePairDist r X h e - stableAvgDist hd r ψ X N_max κ h v0) ^ 2 := by rfl

/-- Ridge-intercept weights `w_e = M_n⁻¹ - s̄ (s_e - s̄) / (S_s + λ M_n)`
(`eq:pe-weights`, `m.tex:2253`). -/
noncomputable def stableWeight {d ℓ q : ℕ} (hd : 0 < d) (r : ℕ)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) {n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (N_max : ℕ) (κ h v0 lam : ℝ)
    (e : CellIndex d r × Fin n × Fin n) : ℝ :=
  let M : ℝ := (stableRetainedPairs hd r ψ X N_max κ h v0).card
  let sBar := stableAvgDist hd r ψ X N_max κ h v0
  M⁻¹ - sBar * (stablePairDist r X h e - sBar) /
    (stableSumSqDist hd r ψ X N_max κ h v0 + lam * M)

lemma stableWeight_def {d ℓ q : ℕ} (hd : 0 < d) (r : ℕ)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) {n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (N_max : ℕ) (κ h v0 lam : ℝ)
    (e : CellIndex d r × Fin n × Fin n) :
    stableWeight hd r ψ X N_max κ h v0 lam e =
      ((stableRetainedPairs hd r ψ X N_max κ h v0).card : ℝ)⁻¹ -
        stableAvgDist hd r ψ X N_max κ h v0 *
          (stablePairDist r X h e - stableAvgDist hd r ψ X N_max κ h v0) /
          (stableSumSqDist hd r ψ X N_max κ h v0 +
            lam * ((stableRetainedPairs hd r ψ X N_max κ h v0).card : ℝ)) := by rfl

private lemma sum_sub_avg_eq_zero {ι : Type*} (E : Finset ι) (s : ι → ℝ) (hE : 1 ≤ E.card) :
    ∑ e ∈ E, (s e - (E.card : ℝ)⁻¹ * ∑ e' ∈ E, s e') = 0 := by
  have hM_ne : (E.card : ℝ) ≠ 0 := by positivity
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ hM_ne, one_mul, sub_self]

theorem stableWeight_sum_eq_one {d ℓ q : ℕ} (hd : 0 < d) (r : ℕ)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) {n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (N_max : ℕ) (κ h v0 lam : ℝ)
    (hM : 1 ≤ (stableRetainedPairs hd r ψ X N_max κ h v0).card) :
    ∑ e ∈ stableRetainedPairs hd r ψ X N_max κ h v0,
      stableWeight hd r ψ X N_max κ h v0 lam e = 1 := by
  set E := stableRetainedPairs hd r ψ X N_max κ h v0
  set sBar := stableAvgDist hd r ψ X N_max κ h v0
  set S_s := stableSumSqDist hd r ψ X N_max κ h v0
  have hM_ne : (E.card : ℝ) ≠ 0 := by positivity
  have hsub : ∑ e ∈ E, (stablePairDist r X h e - sBar) = 0 :=
    sum_sub_avg_eq_zero E (stablePairDist r X h) hM
  have h2 : ∑ e ∈ E, sBar * (stablePairDist r X h e - sBar) / (S_s + lam * (E.card : ℝ)) =
      (sBar / (S_s + lam * (E.card : ℝ))) * ∑ e ∈ E, (stablePairDist r X h e - sBar) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun e _ => by ring
  simp only [stableWeight_def, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  change (E.card : ℝ) * (E.card : ℝ)⁻¹ - _ = 1
  rw [mul_inv_cancel₀ hM_ne, h2, hsub, mul_zero, sub_zero]

theorem abs_stableWeight_le {d ℓ q : ℕ} (hd : 0 < d) (r : ℕ)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) {n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (N_max : ℕ) {κ h v0 lam : ℝ}
    (hh : 0 < h) (hlam : 0 < lam)
    (hM : 1 ≤ (stableRetainedPairs hd r ψ X N_max κ h v0).card)
    {e : CellIndex d r × Fin n × Fin n}
    (he : e ∈ stableRetainedPairs hd r ψ X N_max κ h v0) :
    |stableWeight hd r ψ X N_max κ h v0 lam e| ≤
      (1 + (d : ℝ) ^ 2 / lam) / ((stableRetainedPairs hd r ψ X N_max κ h v0).card : ℝ) := by
  set E := stableRetainedPairs hd r ψ X N_max κ h v0
  set sBar := stableAvgDist hd r ψ X N_max κ h v0
  set S_s := stableSumSqDist hd r ψ X N_max κ h v0
  have hM_pos : (0 : ℝ) < E.card := by positivity
  have hs : ∀ e' ∈ E, 0 ≤ stablePairDist r X h e' ∧ stablePairDist r X h e' ≤ (d : ℝ) :=
    fun e' he' => ⟨stablePairDist_nonneg r X h e', stablePairDist_le_dim hd r ψ X N_max κ hh he'⟩
  have hsBar_nn : 0 ≤ sBar :=
    mul_nonneg (inv_nonneg.mpr hM_pos.le) (Finset.sum_nonneg fun e' he' => (hs e' he').1)
  have hsBar_le : sBar ≤ (d : ℝ) := by
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e' he' => (hs e' he').2)
      (inv_nonneg.mpr hM_pos.le)).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hM_pos.ne', one_mul]
  have hdiff : |stablePairDist r X h e - sBar| ≤ (d : ℝ) := abs_sub_le_iff.mpr
    ⟨by linarith [(hs e he).2, hsBar_nn], by linarith [(hs e he).1, hsBar_le]⟩
  have hS_nn : 0 ≤ S_s := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hfrac : |sBar * (stablePairDist r X h e - sBar) / (S_s + lam * (E.card : ℝ))| ≤
      (d : ℝ) ^ 2 / (lam * (E.card : ℝ)) := by
    rw [abs_div, abs_of_pos (a := S_s + lam * (E.card : ℝ)) (by positivity), abs_mul,
      abs_of_nonneg hsBar_nn]
    exact div_le_div₀ (by positivity) ((mul_le_mul hsBar_le hdiff (abs_nonneg _)
      (Nat.cast_nonneg d)).trans_eq (sq _).symm) (by positivity) (le_add_of_nonneg_left hS_nn)
  rw [stableWeight_def]
  refine (abs_sub _ _).trans ((add_le_add le_rfl hfrac).trans_eq ?_)
  rw [abs_of_pos (inv_pos.mpr hM_pos)]; field_simp [hM_pos.ne', hlam.ne']

theorem sum_abs_stableWeight_le {d ℓ q : ℕ} (hd : 0 < d) (r : ℕ)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) {n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (N_max : ℕ) {κ h v0 lam : ℝ}
    (hh : 0 < h) (hlam : 0 < lam)
    (hM : 1 ≤ (stableRetainedPairs hd r ψ X N_max κ h v0).card) :
    ∑ e ∈ stableRetainedPairs hd r ψ X N_max κ h v0,
      |stableWeight hd r ψ X N_max κ h v0 lam e| ≤ 1 + (d : ℝ) ^ 2 / lam := by
  set E := stableRetainedPairs hd r ψ X N_max κ h v0
  have hM_ne : (E.card : ℝ) ≠ 0 := by positivity
  exact (Finset.sum_le_sum fun e he => abs_stableWeight_le hd r ψ X N_max hh hlam hM he).trans_eq
    (by rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hM_ne])

lemma stableWeight_sum_dist_eq {d ℓ q : ℕ} (hd : 0 < d) (r : ℕ)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) {n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (N_max : ℕ) {κ h v0 lam : ℝ} (hlam : 0 < lam)
    (hM : 1 ≤ (stableRetainedPairs hd r ψ X N_max κ h v0).card) :
    ∑ e ∈ stableRetainedPairs hd r ψ X N_max κ h v0,
      stableWeight hd r ψ X N_max κ h v0 lam e * stablePairDist r X h e =
      stableAvgDist hd r ψ X N_max κ h v0 * lam *
          ((stableRetainedPairs hd r ψ X N_max κ h v0).card : ℝ) /
        (stableSumSqDist hd r ψ X N_max κ h v0 +
          lam * ((stableRetainedPairs hd r ψ X N_max κ h v0).card : ℝ)) := by
  set E := stableRetainedPairs hd r ψ X N_max κ h v0
  set M : ℝ := (E.card : ℝ)
  set sBar := stableAvgDist hd r ψ X N_max κ h v0
  set S_s := stableSumSqDist hd r ψ X N_max κ h v0
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have hden_pos : 0 < S_s + lam * M :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ => sq_nonneg _) (mul_pos hlam hM_pos)
  have hsub0 : ∑ e ∈ E, (stablePairDist r X h e - sBar) = 0 :=
    sum_sub_avg_eq_zero E (stablePairDist r X h) hM
  have hcross : ∑ e ∈ E, (stablePairDist r X h e - sBar) * stablePairDist r X h e = S_s := by
    have hid : ∑ e ∈ E, (stablePairDist r X h e - sBar) ^ 2 =
        (∑ e ∈ E, (stablePairDist r X h e - sBar) * stablePairDist r X h e) -
          sBar * ∑ e ∈ E, (stablePairDist r X h e - sBar) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hsub0, mul_zero, sub_zero] at hid; exact hid.symm
  have hsum_eq : ∑ e ∈ E, stableWeight hd r ψ X N_max κ h v0 lam e * stablePairDist r X h e =
      M⁻¹ * ∑ e ∈ E, stablePairDist r X h e -
        (sBar / (S_s + lam * M)) *
          ∑ e ∈ E, (stablePairDist r X h e - sBar) * stablePairDist r X h e := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun e _ => by rw [stableWeight_def]; ring
  rw [hsum_eq, ← stableAvgDist_def, hcross]; field_simp [hden_pos.ne']; ring

/-- Global ridge objective `∑_{e ∈ E} (Z_e - a - b (s_e - s̄))² + λ |E| b²` (`m.tex:2268--2275`). -/
noncomputable def ridgeObj {ι : Type*} (E : Finset ι) (Z s : ι → ℝ) (lam : ℝ) (p : ℝ × ℝ) : ℝ :=
  let sBar := (E.card : ℝ)⁻¹ * ∑ e ∈ E, s e
  ∑ e ∈ E, (Z e - p.1 - p.2 * (s e - sBar)) ^ 2 + lam * (E.card : ℝ) * p.2 ^ 2

lemma ridgeObj_def {ι : Type*} (E : Finset ι) (Z s : ι → ℝ) (lam : ℝ) (p : ℝ × ℝ) :
    ridgeObj E Z s lam p =
      ∑ e ∈ E, (Z e - p.1 - p.2 * (s e - (E.card : ℝ)⁻¹ * ∑ e' ∈ E, s e')) ^ 2 +
        lam * (E.card : ℝ) * p.2 ^ 2 := by rfl

theorem ridgeObj_eq_add_sq {ι : Type*} (E : Finset ι) (Z s : ι → ℝ) {lam : ℝ}
    (hE : 1 ≤ E.card) (hlam : 0 < lam) :
    let M : ℝ := E.card
    let sBar := M⁻¹ * ∑ e ∈ E, s e
    let S_s := ∑ e ∈ E, (s e - sBar) ^ 2
    let aHat := M⁻¹ * ∑ e ∈ E, Z e
    let bHat := (∑ e ∈ E, (s e - sBar) * Z e) / (S_s + lam * M)
    ∀ p : ℝ × ℝ,
      ridgeObj E Z s lam p =
        ridgeObj E Z s lam (aHat, bHat) + M * (p.1 - aHat) ^ 2 +
          (S_s + lam * M) * (p.2 - bHat) ^ 2 := by
  intro M sBar S_s aHat bHat ⟨a, b⟩
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have hden_pos : 0 < S_s + lam * M :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ => sq_nonneg _) (mul_pos hlam hM_pos)
  have hsub0 : ∑ e ∈ E, (s e - sBar) = 0 := sum_sub_avg_eq_zero E s hE
  let res : ι → ℝ := fun e => Z e - aHat - bHat * (s e - sBar)
  have hres_sum : ∑ e ∈ E, res e = 0 := by
    simp only [res, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
      hsub0, mul_zero, sub_zero, aHat]
    dsimp only [M]; rw [← mul_assoc, mul_inv_cancel₀ (by positivity : (E.card : ℝ) ≠ 0), one_mul,
      sub_self]
  have hcross_b : ∑ e ∈ E, res e * (s e - sBar) = lam * M * bHat := by
    have hexp : ∑ e ∈ E, res e * (s e - sBar) =
        (∑ e ∈ E, (s e - sBar) * Z e) - aHat * (∑ e ∈ E, (s e - sBar)) -
          bHat * (∑ e ∈ E, (s e - sBar) ^ 2) := by
      simp only [res, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun e _ => by ring
    rw [hexp, hsub0, mul_zero, sub_zero]
    change (∑ e ∈ E, (s e - sBar) * Z e) - bHat * S_s = lam * M * bHat
    dsimp only [bHat]; field_simp [hden_pos.ne']; ring
  have hsq : ∑ e ∈ E, (Z e - a - b * (s e - sBar)) ^ 2 = (∑ e ∈ E, res e ^ 2) -
      2 * (a - aHat) * (∑ e ∈ E, res e) - 2 * (b - bHat) * (∑ e ∈ E, res e * (s e - sBar)) +
      (∑ _e ∈ E, (a - aHat) ^ 2) + 2 * (a - aHat) * (b - bHat) * (∑ e ∈ E, (s e - sBar)) +
      (b - bHat) ^ 2 * (∑ e ∈ E, (s e - sBar) ^ 2) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ => by dsimp only [res]; ring
  rw [ridgeObj_def, ridgeObj_def, hsq, hres_sum, hcross_b, hsub0, Finset.sum_const, nsmul_eq_mul]
  ring

theorem isMin_ridgeObj_iff {ι : Type*} (E : Finset ι) (Z s : ι → ℝ) {lam : ℝ}
    (hE : 1 ≤ E.card) (hlam : 0 < lam) (p : ℝ × ℝ) :
    IsMinOn (ridgeObj E Z s lam) Set.univ p ↔
      p = ((E.card : ℝ)⁻¹ * ∑ e ∈ E, Z e,
        (∑ e ∈ E, (s e - (E.card : ℝ)⁻¹ * ∑ e' ∈ E, s e') * Z e) /
          (∑ e ∈ E, (s e - (E.card : ℝ)⁻¹ * ∑ e' ∈ E, s e') ^ 2 + lam * (E.card : ℝ))) := by
  let M : ℝ := (E.card : ℝ)
  let sBar := M⁻¹ * ∑ e ∈ E, s e
  let S_s := ∑ e ∈ E, (s e - sBar) ^ 2
  let aHat := M⁻¹ * ∑ e ∈ E, Z e
  let bHat := (∑ e ∈ E, (s e - sBar) * Z e) / (S_s + lam * M)
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have hden_pos : 0 < S_s + lam * M :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ => sq_nonneg _) (mul_pos hlam hM_pos)
  have hq := ridgeObj_eq_add_sq E Z s hE hlam
  constructor
  · intro hp
    have hle : ridgeObj E Z s lam (aHat, bHat) + M * (p.1 - aHat) ^ 2 +
        (S_s + lam * M) * (p.2 - bHat) ^ 2 ≤ ridgeObj E Z s lam (aHat, bHat) := by
      have hp' := hp (Set.mem_univ (aHat, bHat)); rwa [hq p] at hp'
    have h1 := mul_nonneg hM_pos.le (sq_nonneg (p.1 - aHat))
    have h2 := mul_nonneg hden_pos.le (sq_nonneg (p.2 - bHat))
    exact Prod.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp (by linarith)).resolve_left
      hM_pos.ne'))) (sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp
      (by linarith)).resolve_left hden_pos.ne')))
  · rintro rfl q _
    change ridgeObj E Z s lam (aHat, bHat) ≤ ridgeObj E Z s lam q
    rw [hq q]; nlinarith [mul_nonneg hM_pos.le (sq_nonneg (q.1 - aHat)),
      mul_nonneg hden_pos.le (sq_nonneg (q.2 - bHat))]

theorem ridge_intercept_eq_weighted_sum {ι : Type*} (E : Finset ι) (Z s : ι → ℝ) {lam : ℝ}
    (hE : 1 ≤ E.card) (hlam : 0 < lam) {p : ℝ × ℝ}
    (hp : IsMinOn (ridgeObj E Z s lam) Set.univ p) :
    let M : ℝ := E.card
    let sBar := M⁻¹ * ∑ e ∈ E, s e
    let S_s := ∑ e ∈ E, (s e - sBar) ^ 2
    p.1 - sBar * p.2 = ∑ e ∈ E, (M⁻¹ - sBar * (s e - sBar) / (S_s + lam * M)) * Z e := by
  intro M sBar S_s
  have hp_eq := (isMin_ridgeObj_iff E Z s hE hlam p).mp hp
  change p = (M⁻¹ * ∑ e ∈ E, Z e, (∑ e ∈ E, (s e - sBar) * Z e) / (S_s + lam * M)) at hp_eq
  rw [hp_eq]; dsimp only
  rw [Finset.mul_sum, mul_div_assoc', Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun e _ => by ring

/-! ### 3. All-pairs estimators (`eq:pe-estimator`), measurability, and integrability -/

/-- Unclipped all-pairs projection-extrapolation estimator `\widetilde\sigma_{n,\mathrm{PE}}^2`
(`eq:pe-estimator`, `m.tex:2257--2262`), taking `(X, Y) : SampleSpace c.d n`. -/
noncomputable def allPairsUnclippedEst (c : ModelConstants) (hd : 0 < c.d) (r : ℕ) {ℓ q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d ℓ)) (N_max : ℕ) (κ h v0 lam : ℝ)
    {n : ℕ} (ω : SampleSpace c.d n) : ℝ :=
  let E := stableRetainedPairs hd r ψ ω.1 N_max κ h v0
  if 0 < E.card then
    ∑ e ∈ E, stableWeight hd r ψ ω.1 N_max κ h v0 lam e * stablePairStat hd r ψ ω.1 ω.2 e
  else c.vMin

lemma allPairsUnclippedEst_def (c : ModelConstants) (hd : 0 < c.d) (r : ℕ) {ℓ q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d ℓ)) (N_max : ℕ) (κ h v0 lam : ℝ)
    {n : ℕ} (ω : SampleSpace c.d n) :
    allPairsUnclippedEst c hd r ψ N_max κ h v0 lam ω =
      if 0 < (stableRetainedPairs hd r ψ ω.1 N_max κ h v0).card then
        ∑ e ∈ stableRetainedPairs hd r ψ ω.1 N_max κ h v0,
          stableWeight hd r ψ ω.1 N_max κ h v0 lam e * stablePairStat hd r ψ ω.1 ω.2 e
      else c.vMin := by rfl

/-- Clipped all-pairs projection-extrapolation estimator `\widehat\sigma_{n,\mathrm{PE}}^2`
(`eq:pe-estimator`, `m.tex:2264--2265`). -/
noncomputable def allPairsClippedEst (c : ModelConstants) (hd : 0 < c.d) (r : ℕ) {ℓ q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d ℓ)) (N_max : ℕ) (κ h v0 lam : ℝ)
    {n : ℕ} (ω : SampleSpace c.d n) : ℝ :=
  clipInterval c.vMin c.vMax (allPairsUnclippedEst c hd r ψ N_max κ h v0 lam ω)

lemma allPairsClippedEst_def (c : ModelConstants) (hd : 0 < c.d) (r : ℕ) {ℓ q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d ℓ)) (N_max : ℕ) (κ h v0 lam : ℝ)
    {n : ℕ} (ω : SampleSpace c.d n) :
    allPairsClippedEst c hd r ψ N_max κ h v0 lam ω =
      clipInterval c.vMin c.vMax (allPairsUnclippedEst c hd r ψ N_max κ h v0 lam ω) := by rfl

/-- Global ridge objective specialized to `(X, Y)` on `ℰ_n` (`m.tex:2268--2275`). -/
noncomputable def stableRidgeObj {d ℓ q : ℕ} (hd : 0 < d) (r : ℕ)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) (N_max : ℕ) (κ h v0 lam : ℝ)
    {n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ) (p : ℝ × ℝ) : ℝ :=
  ridgeObj (stableRetainedPairs hd r ψ X N_max κ h v0)
    (stablePairStat hd r ψ X Y) (stablePairDist r X h) lam p

lemma stableRidgeObj_def {d ℓ q : ℕ} (hd : 0 < d) (r : ℕ)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) (N_max : ℕ) (κ h v0 lam : ℝ)
    {n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ) (p : ℝ × ℝ) :
    stableRidgeObj hd r ψ N_max κ h v0 lam X Y p =
      ridgeObj (stableRetainedPairs hd r ψ X N_max κ h v0)
        (stablePairStat hd r ψ X Y) (stablePairDist r X h) lam p := by rfl

theorem allPairsUnclippedEst_eq_ridge_intercept (c : ModelConstants) (hd : 0 < c.d) (r : ℕ)
    {ℓ q : ℕ} (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d ℓ)) (N_max : ℕ)
    {κ h v0 lam : ℝ} (hlam : 0 < lam) {n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin c.d))
    (Y : Fin n → ℝ) (hM : 1 ≤ (stableRetainedPairs hd r ψ X N_max κ h v0).card) :
    (∃! p : ℝ × ℝ, IsMinOn (stableRidgeObj hd r ψ N_max κ h v0 lam X Y) Set.univ p) ∧
    ∀ p : ℝ × ℝ, IsMinOn (stableRidgeObj hd r ψ N_max κ h v0 lam X Y) Set.univ p →
      allPairsUnclippedEst c hd r ψ N_max κ h v0 lam (X, Y) =
        p.1 - stableAvgDist hd r ψ X N_max κ h v0 * p.2 := by
  set E := stableRetainedPairs hd r ψ X N_max κ h v0
  set Z := stablePairStat hd r ψ X Y
  set s := stablePairDist r X h
  constructor
  · refine ⟨_, (isMin_ridgeObj_iff E Z s hM hlam _).mpr rfl,
      fun q hq => (isMin_ridgeObj_iff E Z s hM hlam q).mp hq⟩
  · intro p hp
    rw [allPairsUnclippedEst_def]
    split_ifs with hE
    · have hridge := ridge_intercept_eq_weighted_sum E Z s hM hlam hp
      dsimp only at hridge
      rw [← stableAvgDist_def, ← stableSumSqDist_def] at hridge
      simpa only [stableWeight_def] using hridge.symm
    · exact absurd (Nat.lt_of_lt_of_le Nat.zero_lt_one hM) hE


end Papers.arxiv_2609_08783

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
public import Papers.arxiv_2609_08783.PolySpace
public import Papers.arxiv_2609_08783.ProjectionMatrices
import Mathlib.Data.Finset.Max
import Mathlib.Order.Prod.Lex.Basic

/-!
# Cell-Indexed Witness Screens, Feasible Contrasts, and Finite-Partition Measurability

Formalizes the cell-indexed eligible close-pair screen `ℰ_Q(h)`, the good witness cell collection
`𝒯_n(h) = 𝒞_n(h)`, the lexicographically first eligible pair `e_Q`, the normalized projected
contrast `ã_Q = R_Q d_{e_Q} / √v_{e_Q}` lifted to `Fin n → ℝ`, and `X`-measurability of all cell
screens and witness contrasts via `cellIndices` finite partitions.

## Main declarations

* `Papers.«arxiv-2609.08783».finsetNormCoords`, `finsetLiftVec`: normalized cell coordinates and
  zero-extended `Fin n → ℝ` contrast vectors on an explicit index finset `S : Finset (Fin n)`.
* `Papers.«arxiv-2609.08783».eligiblePairFinset`, `firstEligiblePair`: ordered eligible pairs
  `ℰ_Q(h)` and lexicographically first eligible pair `e_Q`.
* `Papers.«arxiv-2609.08783».feasibleContrastVec`, `feasibleCellContrastGlobal`: local and lifted
  normalized projected witness contrast `ã_Q`.
* `Papers.«arxiv-2609.08783».isGoodWitnessCell`, `goodWitnessCells`: good `(h, κ)`-witness cell
  predicate and collection `𝒯_n(h) = 𝒞_n(h)`.
* `Papers.«arxiv-2609.08783».measurableSet_isGoodWitnessCell`,
  `Papers.«arxiv-2609.08783».measurable_feasibleCellContrastGlobal`: `X`-measurability of cell
  screens, cell counts, and lifted feasible witness contrasts.

## Source correspondence

* `m.tex`, Section 3.3 (`eq:eligible-cell-pairs`, `eq:feasible-cell-screen`,
  `eq:feasible-witness-contrast`, lines 605--644) and Section 3.4
  (`eq:certificate-cell-definition`, lines 673--682).
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators Matrix

namespace Papers.arxiv_2609_08783

/-! ### 1. Finite-set normalized coordinates, lifted vectors, and invariance -/

/-- Normalized coordinates `(U_{i_1}, …, U_{i_{|S|}})` on an explicit index finset `S`. -/
noncomputable def finsetNormCoords {d r n : ℕ} (Q : CellIndex d r) (S : Finset (Fin n))
    (X : Fin n → EuclideanSpace ℝ (Fin d)) : Fin S.card → EuclideanSpace ℝ (Fin d) :=
  fun k => normCoord Q (X (S.orderIsoOfFin rfl k).1)

/-- Zero-extended global contrast vector `Fin n → ℝ` supported on `S`. -/
def finsetLiftVec {n : ℕ} (S : Finset (Fin n)) (v : Fin S.card → ℝ) : Fin n → ℝ :=
  fun i => if hi : i ∈ S then v ((S.orderIsoOfFin rfl).symm ⟨i, hi⟩) else 0

lemma finsetNormCoords_apply {d r n : ℕ} (Q : CellIndex d r) (S : Finset (Fin n))
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (k : Fin S.card) :
    finsetNormCoords Q S X k = normCoord Q (X (S.orderIsoOfFin rfl k).1) := by rfl

lemma finsetNormCoords_cellIndices_apply {d : ℕ} (hd : 0 < d) (r : ℕ) (Q : CellIndex d r)
    {n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (k : Fin (cellOccupancy hd r Q X)) :
    finsetNormCoords Q (cellIndices hd r Q X) X (Fin.cast (cellOccupancy_def hd r Q X) k) =
      cellNormCoords hd r Q X k := by
  simp only [finsetNormCoords_apply, cellNormCoords_apply, cellOrderIso_val_eq]

lemma finsetNormCoords_cellIndices_comp {d : ℕ} (hd : 0 < d) (r : ℕ) (Q : CellIndex d r)
    {n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    finsetNormCoords Q (cellIndices hd r Q X) X ∘ Fin.cast (cellOccupancy_def hd r Q X) =
      cellNormCoords hd r Q X :=
  funext (finsetNormCoords_cellIndices_apply hd r Q X)

lemma finsetLiftVec_apply_mem {n : ℕ} {S : Finset (Fin n)} (v : Fin S.card → ℝ) {i : Fin n}
    (hi : i ∈ S) :
    finsetLiftVec S v i = v ((S.orderIsoOfFin rfl).symm ⟨i, hi⟩) := by
  simp only [finsetLiftVec, hi, ↓reduceDIte]

lemma finsetLiftVec_apply_notMem {n : ℕ} {S : Finset (Fin n)} (v : Fin S.card → ℝ) {i : Fin n}
    (hi : i ∉ S) : finsetLiftVec S v i = 0 := by
  simp only [finsetLiftVec, hi, ↓reduceDIte]

lemma finsetLiftVec_dotProduct_self {n : ℕ} (S : Finset (Fin n)) (v : Fin S.card → ℝ) :
    finsetLiftVec S v ⬝ᵥ finsetLiftVec S v = v ⬝ᵥ v := by
  classical
  simp only [dotProduct]
  rw [← Finset.sum_sdiff (Finset.subset_univ S)]
  have hzero : ∑ i ∈ Finset.univ \ S, finsetLiftVec S v i * finsetLiftVec S v i = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    simp [finsetLiftVec_apply_notMem v (Finset.mem_sdiff.mp hi).2]
  rw [hzero, zero_add,
    ← Finset.sum_attach S (fun i => finsetLiftVec S v i * finsetLiftVec S v i)]
  refine Finset.sum_bij (fun x _ => (S.orderIsoOfFin rfl).symm x)
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => (S.orderIsoOfFin rfl).symm.injective h)
    (fun k _ => ⟨S.orderIsoOfFin rfl k, Finset.mem_attach _ _, by simp⟩)
    (fun x _ => by rw [finsetLiftVec_apply_mem v x.2])

lemma finsetLiftVec_dotProduct_disjoint {n : ℕ} {S₁ S₂ : Finset (Fin n)} (hdisj : Disjoint S₁ S₂)
    (v₁ : Fin S₁.card → ℝ) (v₂ : Fin S₂.card → ℝ) :
    finsetLiftVec S₁ v₁ ⬝ᵥ finsetLiftVec S₂ v₂ = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases h1 : i ∈ S₁
  · have h2 : i ∉ S₂ := Finset.disjoint_left.mp hdisj h1
    simp [finsetLiftVec_apply_notMem v₂ h2]
  · simp [finsetLiftVec_apply_notMem v₁ h1]

lemma finsetLiftVec_dotProduct_fn {n : ℕ} (S : Finset (Fin n)) (v : Fin S.card → ℝ)
    (g : Fin n → ℝ) :
    finsetLiftVec S v ⬝ᵥ g = ∑ k : Fin S.card, v k * g (S.orderIsoOfFin rfl k).1 := by
  classical
  simp only [dotProduct]
  rw [← Finset.sum_sdiff (Finset.subset_univ S)]
  have hzero : ∑ i ∈ Finset.univ \ S, finsetLiftVec S v i * g i = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    simp [finsetLiftVec_apply_notMem v (Finset.mem_sdiff.mp hi).2]
  rw [hzero, zero_add, ← Finset.sum_attach S (fun i => finsetLiftVec S v i * g i)]
  refine Finset.sum_bij (fun x _ => (S.orderIsoOfFin rfl).symm x)
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => (S.orderIsoOfFin rfl).symm.injective h)
    (fun k _ => ⟨S.orderIsoOfFin rfl k, Finset.mem_attach _ _, by simp⟩)
    (fun x _ => ?_)
  rw [finsetLiftVec_apply_mem v x.2]
  congr 2
  exact congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply x).symm

lemma gramMatrix_comp_equiv {d ℓ m₁ m₂ q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ))
    (U : Fin m₂ → EuclideanSpace ℝ (Fin d)) (e : Fin m₁ ≃ Fin m₂) :
    gramMatrix ψ (U ∘ e) = gramMatrix ψ U := by
  ext i j
  simp only [gramMatrix_def, Matrix.mul_apply, Matrix.transpose_apply, designMatrix_apply,
    Function.comp_apply]
  exact Fintype.sum_equiv e _ (fun k =>
    (ψ i : EuclideanSpace ℝ (Fin d) → ℝ) (U k) * (ψ j : EuclideanSpace ℝ (Fin d) → ℝ) (U k))
    fun _ => rfl

lemma minGramEig_comp_equiv {d ℓ m₁ m₂ q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ))
    (U : Fin m₂ → EuclideanSpace ℝ (Fin d)) (e : Fin m₁ ≃ Fin m₂) :
    minGramEig ψ (U ∘ e) = minGramEig ψ U := by
  by_cases hq : 0 < q
  · have : Nonempty (Fin q) := Fin.pos_iff_nonempty.mp hq
    rw [minGramEig_eq ψ (U ∘ e) hq, minGramEig_eq ψ U hq]
    exact (gramMatrix_isHermitian ψ (U ∘ e)).minEigenvalue_congr
      (gramMatrix_comp_equiv ψ U e) (gramMatrix_isHermitian ψ U)
  · rw [minGramEig_eq_zero ψ (U ∘ e) hq, minGramEig_eq_zero ψ U hq]

lemma scaledGramMinEig_comp_cast {d ℓ m₁ m₂ q : ℕ} (h : m₁ = m₂)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ))
    (U : Fin m₂ → EuclideanSpace ℝ (Fin d)) :
    scaledGramMinEig ψ (U ∘ Fin.cast h) = scaledGramMinEig ψ U := by
  subst h
  rfl

lemma pairResidNormSq_comp_cast {d ℓ m₁ m₂ q : ℕ} (h : m₁ = m₂)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ))
    (U : Fin m₂ → EuclideanSpace ℝ (Fin d)) (r s : Fin m₁) :
    pairResidNormSq ψ (U ∘ Fin.cast h) r s = pairResidNormSq ψ U (Fin.cast h r) (Fin.cast h s) := by
  subst h
  rfl

lemma measurable_finsetNormCoords {d r n : ℕ} (Q : CellIndex d r) (S : Finset (Fin n)) :
    Measurable (fun X : Fin n → EuclideanSpace ℝ (Fin d) => finsetNormCoords Q S X) :=
  measurable_pi_iff.mpr fun k =>
    (measurable_normCoord Q).comp (measurable_pi_apply (S.orderIsoOfFin rfl k).1)

lemma measurable_finsetLiftVec {d n : ℕ} (S : Finset (Fin n))
    {v : (Fin n → EuclideanSpace ℝ (Fin d)) → Fin S.card → ℝ} (hv : Measurable v) :
    Measurable (fun X => finsetLiftVec S (v X)) := by
  refine measurable_pi_iff.mpr fun i => ?_
  by_cases hi : i ∈ S
  · simp only [finsetLiftVec, hi, ↓reduceDIte]
    exact (measurable_pi_apply _).comp hv
  · simp only [finsetLiftVec, hi, ↓reduceDIte]
    exact measurable_const

lemma measurable_of_cellIndices_partition {d n : ℕ} (hd : 0 < d) (r : ℕ) (Q : CellIndex d r)
    {β : Type*} [MeasurableSpace β]
    (F : Finset (Fin n) → (Fin n → EuclideanSpace ℝ (Fin d)) → β)
    (hF : ∀ S : Finset (Fin n), Measurable (F S)) :
    Measurable (fun X => F (cellIndices hd r Q X) X) := by
  intro A hA
  have hpre : (fun X => F (cellIndices hd r Q X) X) ⁻¹' A =
      ⋃ S : Finset (Fin n),
        ((fun X => cellIndices hd r Q X) ⁻¹' {S}) ∩ (F S ⁻¹' A) := by
    ext X
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
    exact ⟨fun h => ⟨cellIndices hd r Q X, rfl, h⟩, fun ⟨S, hS, hFA⟩ => hS ▸ hFA⟩
  rw [hpre]
  refine MeasurableSet.iUnion fun S => ?_
  have hS : MeasurableSet ((fun X => cellIndices hd r Q X) ⁻¹' {S}) :=
    (measurable_cellIndices hd r Q n) (measurableSet_singleton S)
  exact hS.inter ((hF S) hA)

/-! ### 2. Eligible close pairs, good witness cells, and lifted contrasts -/

/-- Eligible close pairs `ℰ_Q(h)` inside `Q` ordered as `(r, s)` with `r < s`
(`eq:eligible-cell-pairs`). -/
noncomputable def eligiblePairFinset {d ℓ m q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ))
    (U : Fin m → EuclideanSpace ℝ (Fin d)) (h v0 : ℝ) : Finset (Fin m × Fin m) := by
  classical
  exact Finset.univ.filter fun p : Fin m × Fin m =>
    p.1 < p.2 ∧ linfNorm (U p.1 - U p.2) ≤ h ∧ v0 ≤ pairResidNormSq ψ U p.1 p.2

lemma mem_eligiblePairFinset_iff {d ℓ m q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ))
    (U : Fin m → EuclideanSpace ℝ (Fin d)) (h v0 : ℝ) (p : Fin m × Fin m) :
    p ∈ eligiblePairFinset ψ U h v0 ↔
      p.1 < p.2 ∧ linfNorm (U p.1 - U p.2) ≤ h ∧ v0 ≤ pairResidNormSq ψ U p.1 p.2 := by
  classical
  simp [eligiblePairFinset]

lemma eligiblePairFinset_nonempty_cast_iff {d ℓ m₁ m₂ q : ℕ} (hm : m₁ = m₂)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ))
    (U : Fin m₂ → EuclideanSpace ℝ (Fin d)) (h v0 : ℝ) :
    (eligiblePairFinset ψ (U ∘ Fin.cast hm) h v0).Nonempty ↔
      (eligiblePairFinset ψ U h v0).Nonempty := by
  subst hm
  rfl

/-- Lexicographically first eligible pair in `ℰ_Q(h)` (`m.tex:625`). -/
noncomputable def firstEligiblePair {d ℓ m q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ))
    (U : Fin m → EuclideanSpace ℝ (Fin d)) (h v0 : ℝ)
    (hne : (eligiblePairFinset ψ U h v0).Nonempty) : Fin m × Fin m :=
  ofLex (((eligiblePairFinset ψ U h v0).image toLex).min' (hne.image toLex))

lemma firstEligiblePair_def {d ℓ m q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ))
    (U : Fin m → EuclideanSpace ℝ (Fin d)) (h v0 : ℝ)
    (hne : (eligiblePairFinset ψ U h v0).Nonempty) :
    firstEligiblePair ψ U h v0 hne =
      ofLex (((eligiblePairFinset ψ U h v0).image toLex).min' (hne.image toLex)) := by rfl

lemma firstEligiblePair_mem {d ℓ m q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ))
    (U : Fin m → EuclideanSpace ℝ (Fin d)) (h v0 : ℝ)
    (hne : (eligiblePairFinset ψ U h v0).Nonempty) :
    firstEligiblePair ψ U h v0 hne ∈ eligiblePairFinset ψ U h v0 := by
  have hmem := Finset.min'_mem ((eligiblePairFinset ψ U h v0).image toLex) (hne.image toLex)
  rcases Finset.mem_image.mp hmem with ⟨e, he, heq⟩
  rw [firstEligiblePair, ← heq, ofLex_toLex]
  exact he

/-- Normalized feasible witness contrast `ã_Q = R_Q d_{e_Q} / √v_{e_Q}`
(`eq:feasible-witness-contrast`) for a configuration `U : Fin m → E^d` (`0` if ineligible). -/
noncomputable def feasibleContrastVec {d ℓ m q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ))
    (U : Fin m → EuclideanSpace ℝ (Fin d)) (κ h v0 : ℝ) : Fin m → ℝ :=
  if hscr : κ ≤ scaledGramMinEig ψ U ∧ (eligiblePairFinset ψ U h v0).Nonempty then
    let e := firstEligiblePair ψ U h v0 hscr.2
    (Real.sqrt (pairResidNormSq ψ U e.1 e.2))⁻¹ • (residMatrix ψ U *ᵥ pairContrast e.1 e.2)
  else 0

lemma feasibleContrastVec_def {d ℓ m q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ))
    (U : Fin m → EuclideanSpace ℝ (Fin d)) (κ h v0 : ℝ) :
    feasibleContrastVec ψ U κ h v0 =
      if hscr : κ ≤ scaledGramMinEig ψ U ∧ (eligiblePairFinset ψ U h v0).Nonempty then
        let e := firstEligiblePair ψ U h v0 hscr.2
        (Real.sqrt (pairResidNormSq ψ U e.1 e.2))⁻¹ • (residMatrix ψ U *ᵥ pairContrast e.1 e.2)
      else 0 := by rfl

lemma feasibleContrastVec_of_eligible {d ℓ m q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ))
    (U : Fin m → EuclideanSpace ℝ (Fin d)) {κ h v0 : ℝ}
    (hscr : κ ≤ scaledGramMinEig ψ U) (hne : (eligiblePairFinset ψ U h v0).Nonempty) :
    let e := firstEligiblePair ψ U h v0 hne
    feasibleContrastVec ψ U κ h v0 =
      (Real.sqrt (pairResidNormSq ψ U e.1 e.2))⁻¹ • (residMatrix ψ U *ᵥ pairContrast e.1 e.2) := by
  rw [feasibleContrastVec_def]
  split_ifs with h0
  · rfl
  · exact False.elim (h0 ⟨hscr, hne⟩)

lemma feasibleContrastVec_unit {d ℓ m q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ))
    (U : Fin m → EuclideanSpace ℝ (Fin d)) (hq : 0 < q) (hm : 0 < m)
    {κ h v0 : ℝ} (hκ : 0 < κ) (hv0 : 0 < v0)
    (hscr : κ ≤ scaledGramMinEig ψ U) (hne : (eligiblePairFinset ψ U h v0).Nonempty) :
    feasibleContrastVec ψ U κ h v0 ⬝ᵥ feasibleContrastVec ψ U κ h v0 = 1 := by
  have hG : (gramMatrix ψ U).PosDef :=
    gramMatrix_posDef_of_scaledGramMinEig_pos ψ U hq hm (lt_of_lt_of_le hκ hscr)
  have he_mem := firstEligiblePair_mem ψ U h v0 hne
  have he_v : v0 ≤ pairResidNormSq ψ U (firstEligiblePair ψ U h v0 hne).1
      (firstEligiblePair ψ U h v0 hne).2 :=
    ((mem_eligiblePairFinset_iff ψ U h v0 _).mp he_mem).2.2
  have hv_pos : 0 < pairResidNormSq ψ U (firstEligiblePair ψ U h v0 hne).1
      (firstEligiblePair ψ U h v0 hne).2 := lt_of_lt_of_le hv0 he_v
  rw [feasibleContrastVec]
  split_ifs with h0
  · simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul]
    rw [← dotProduct_residMatrix_eq_normSq ψ U hG, ← pairResidNormSq_def]
    have hsq : (Real.sqrt (pairResidNormSq ψ U (firstEligiblePair ψ U h v0 hne).1
        (firstEligiblePair ψ U h v0 hne).2))⁻¹ *
        (Real.sqrt (pairResidNormSq ψ U (firstEligiblePair ψ U h v0 hne).1
        (firstEligiblePair ψ U h v0 hne).2))⁻¹ =
        (pairResidNormSq ψ U (firstEligiblePair ψ U h v0 hne).1
        (firstEligiblePair ψ U h v0 hne).2)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt hv_pos.le]
    calc
      (Real.sqrt (pairResidNormSq ψ U (firstEligiblePair ψ U h v0 hne).1
          (firstEligiblePair ψ U h v0 hne).2))⁻¹ *
          ((Real.sqrt (pairResidNormSq ψ U (firstEligiblePair ψ U h v0 hne).1
          (firstEligiblePair ψ U h v0 hne).2))⁻¹ *
          pairResidNormSq ψ U (firstEligiblePair ψ U h v0 hne).1
            (firstEligiblePair ψ U h v0 hne).2)
          = (pairResidNormSq ψ U (firstEligiblePair ψ U h v0 hne).1
              (firstEligiblePair ψ U h v0 hne).2)⁻¹ *
            pairResidNormSq ψ U (firstEligiblePair ψ U h v0 hne).1
              (firstEligiblePair ψ U h v0 hne).2 := by rw [← mul_assoc, hsq]
      _ = 1 := inv_mul_cancel₀ hv_pos.ne'
  · exact False.elim (h0 ⟨hscr, hne⟩)

lemma feasibleContrastVec_annihilates {d ℓ m q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ))
    (U : Fin m → EuclideanSpace ℝ (Fin d)) (hq : 0 < q) (hm : 0 < m)
    {κ h v0 : ℝ} (hκ : 0 < κ) (hscr : κ ≤ scaledGramMinEig ψ U)
    (hne : (eligiblePairFinset ψ U h v0).Nonempty) :
    (designMatrix ψ U)ᵀ *ᵥ feasibleContrastVec ψ U κ h v0 = 0 := by
  have hG : (gramMatrix ψ U).PosDef :=
    gramMatrix_posDef_of_scaledGramMinEig_pos ψ U hq hm (lt_of_lt_of_le hκ hscr)
  rw [feasibleContrastVec]
  split_ifs with h0
  · rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      designMatrix_transpose_mul_residMatrix ψ U hG, Matrix.zero_mulVec, smul_zero]
  · exact False.elim (h0 ⟨hscr, hne⟩)

/-- Good `(h, κ)`-witness cell predicate
(`eq:feasible-cell-screen`, `eq:certificate-cell-definition`). -/
def isGoodWitnessCell {d ℓ q : ℕ} (hd : 0 < d) (r : ℕ)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ))
    (Q : CellIndex d r) {n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (κ h v0 : ℝ) : Prop :=
  cellOccupancy hd r Q X = q + 2 ∧
    κ ≤ scaledGramMinEig ψ (cellNormCoords hd r Q X) ∧
    (eligiblePairFinset ψ (cellNormCoords hd r Q X) h v0).Nonempty

lemma isGoodWitnessCell_def {d ℓ q : ℕ} (hd : 0 < d) (r : ℕ)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ))
    (Q : CellIndex d r) {n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (κ h v0 : ℝ) :
    isGoodWitnessCell hd r ψ Q X κ h v0 ↔
      cellOccupancy hd r Q X = q + 2 ∧
        κ ≤ scaledGramMinEig ψ (cellNormCoords hd r Q X) ∧
        (eligiblePairFinset ψ (cellNormCoords hd r Q X) h v0).Nonempty := by rfl

/-- Collection `𝒯_n(h) = 𝒞_n(h)` of good `(h, κ)`-witness cells (`m.tex:631, 674`). -/
noncomputable def goodWitnessCells {d ℓ q : ℕ} (hd : 0 < d) (r : ℕ)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ))
    {n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (κ h v0 : ℝ) : Finset (CellIndex d r) := by
  classical
  exact Finset.univ.filter fun Q => isGoodWitnessCell hd r ψ Q X κ h v0

lemma mem_goodWitnessCells_iff {d ℓ q : ℕ} (hd : 0 < d) (r : ℕ)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ))
    {n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (κ h v0 : ℝ) (Q : CellIndex d r) :
    Q ∈ goodWitnessCells hd r ψ X κ h v0 ↔ isGoodWitnessCell hd r ψ Q X κ h v0 := by
  classical
  simp [goodWitnessCells]

/-- Normalized feasible witness contrast `ã_Q` lifted to `Fin n → ℝ` on cell `Q`. -/
noncomputable def feasibleCellContrastGlobal {d ℓ q : ℕ} (hd : 0 < d) (r : ℕ)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ))
    (Q : CellIndex d r) {n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (κ h v0 : ℝ) : Fin n → ℝ :=
  finsetLiftVec (cellIndices hd r Q X)
    (feasibleContrastVec ψ (finsetNormCoords Q (cellIndices hd r Q X) X) κ h v0)

lemma feasibleCellContrastGlobal_def {d ℓ q : ℕ} (hd : 0 < d) (r : ℕ)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ))
    (Q : CellIndex d r) {n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (κ h v0 : ℝ) :
    feasibleCellContrastGlobal hd r ψ Q X κ h v0 =
      finsetLiftVec (cellIndices hd r Q X)
        (feasibleContrastVec ψ (finsetNormCoords Q (cellIndices hd r Q X) X) κ h v0) := by rfl

lemma feasibleCellContrastGlobal_unit {d ℓ q : ℕ} (hd : 0 < d) (r : ℕ)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) (hq : 0 < q)
    (Q : CellIndex d r) {n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    {κ h v0 : ℝ} (hκ : 0 < κ) (hv0 : 0 < v0)
    (hgood : isGoodWitnessCell hd r ψ Q X κ h v0) :
    feasibleCellContrastGlobal hd r ψ Q X κ h v0 ⬝ᵥ
      feasibleCellContrastGlobal hd r ψ Q X κ h v0 = 1 := by
  rcases hgood with ⟨hocc, hscr, hne⟩
  have hcard : (cellIndices hd r Q X).card = q + 2 := by rw [← cellOccupancy_def, hocc]
  have hm_pos : 0 < (cellIndices hd r Q X).card := by omega
  have hscr' : κ ≤ scaledGramMinEig ψ (finsetNormCoords Q (cellIndices hd r Q X) X) := by
    rwa [← finsetNormCoords_cellIndices_comp hd r Q X,
      scaledGramMinEig_comp_cast (cellOccupancy_def hd r Q X)] at hscr
  have hne' :
      (eligiblePairFinset ψ (finsetNormCoords Q (cellIndices hd r Q X) X) h v0).Nonempty := by
    rwa [← finsetNormCoords_cellIndices_comp hd r Q X,
      eligiblePairFinset_nonempty_cast_iff (cellOccupancy_def hd r Q X)] at hne
  rw [feasibleCellContrastGlobal_def, finsetLiftVec_dotProduct_self]
  exact feasibleContrastVec_unit ψ _ hq hm_pos hκ hv0 hscr' hne'

lemma feasibleCellContrastGlobal_support {d ℓ q : ℕ} (hd : 0 < d) (r : ℕ)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ))
    (Q : CellIndex d r) {n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (κ h v0 : ℝ) {i : Fin n} (hi : i ∉ cellIndices hd r Q X) :
    feasibleCellContrastGlobal hd r ψ Q X κ h v0 i = 0 := by
  rw [feasibleCellContrastGlobal_def]
  exact finsetLiftVec_apply_notMem _ hi

lemma feasibleCellContrastGlobal_poly_dotProduct_eq_zero {d ℓ q : ℕ} (hd : 0 < d) (r : ℕ)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) (hq : 0 < q)
    (Q : CellIndex d r) {n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    {κ h v0 : ℝ} (hκ : 0 < κ) (hgood : isGoodWitnessCell hd r ψ Q X κ h v0)
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : p ∈ polyDegLeSubmodule d ℓ) :
    feasibleCellContrastGlobal hd r ψ Q X κ h v0 ⬝ᵥ (fun i => p (normCoord Q (X i))) = 0 := by
  rcases hgood with ⟨hocc, hscr, hne⟩
  have hcard : (cellIndices hd r Q X).card = q + 2 := by rw [← cellOccupancy_def, hocc]
  have hm_pos : 0 < (cellIndices hd r Q X).card := by omega
  have hscr' : κ ≤ scaledGramMinEig ψ (finsetNormCoords Q (cellIndices hd r Q X) X) := by
    rwa [← finsetNormCoords_cellIndices_comp hd r Q X,
      scaledGramMinEig_comp_cast (cellOccupancy_def hd r Q X)] at hscr
  have hne' :
      (eligiblePairFinset ψ (finsetNormCoords Q (cellIndices hd r Q X) X) h v0).Nonempty := by
    rwa [← finsetNormCoords_cellIndices_comp hd r Q X,
      eligiblePairFinset_nonempty_cast_iff (cellOccupancy_def hd r Q X)] at hne
  obtain ⟨c, hc⟩ := mem_polyDegLeSubmodule_exists_coord ψ hp
  let U := finsetNormCoords Q (cellIndices hd r Q X) X
  let v := feasibleContrastVec ψ U κ h v0
  have hvec : (fun k => p (normCoord Q (X ((cellIndices hd r Q X).orderIsoOfFin rfl k).1))) =
      designMatrix ψ U *ᵥ c := by
    ext k
    simp [Matrix.mulVec, dotProduct, designMatrix_apply, U, finsetNormCoords_apply,
      hc (normCoord Q (X _)), mul_comm]
  rw [feasibleCellContrastGlobal_def, finsetLiftVec_dotProduct_fn,
    show (∑ k : Fin (cellIndices hd r Q X).card,
      v k * p (normCoord Q (X ((cellIndices hd r Q X).orderIsoOfFin rfl k).1))) =
      v ⬝ᵥ (designMatrix ψ U *ᵥ c) by rw [← hvec]; rfl,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    feasibleContrastVec_annihilates ψ U hq hm_pos hκ hscr' hne', zero_dotProduct]

/-! ### 3. Measurability of screens and lifted witness contrasts -/

lemma measurableSet_eligiblePairFinset_nonempty {d ℓ m q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) (h v0 : ℝ) :
    MeasurableSet
      {U : Fin m → EuclideanSpace ℝ (Fin d) | (eligiblePairFinset ψ U h v0).Nonempty} := by
  have heq : {U : Fin m → EuclideanSpace ℝ (Fin d) | (eligiblePairFinset ψ U h v0).Nonempty} =
      ⋃ p : Fin m × Fin m,
        {U | p.1 < p.2 ∧ linfNorm (U p.1 - U p.2) ≤ h ∧ v0 ≤ pairResidNormSq ψ U p.1 p.2} := by
    ext U
    simp only [Set.mem_ofPred_eq, Finset.Nonempty, mem_eligiblePairFinset_iff, Set.mem_iUnion]
  rw [heq]
  refine MeasurableSet.iUnion fun p => ?_
  by_cases hlt : p.1 < p.2
  · have hlinf :
        MeasurableSet {U : Fin m → EuclideanSpace ℝ (Fin d) | linfNorm (U p.1 - U p.2) ≤ h} :=
      measurableSet_le ((measurable_linfNorm d).comp
        ((measurable_pi_apply p.1).sub (measurable_pi_apply p.2))) measurable_const
    have hv :
        MeasurableSet {U : Fin m → EuclideanSpace ℝ (Fin d) | v0 ≤ pairResidNormSq ψ U p.1 p.2} :=
      measurableSet_le measurable_const (measurable_pairResidNormSq ψ p.1 p.2)
    rw [show {U : Fin m → EuclideanSpace ℝ (Fin d) |
        p.1 < p.2 ∧ linfNorm (U p.1 - U p.2) ≤ h ∧ v0 ≤ pairResidNormSq ψ U p.1 p.2} =
        {U | linfNorm (U p.1 - U p.2) ≤ h} ∩ {U | v0 ≤ pairResidNormSq ψ U p.1 p.2} by
      ext U; simp [hlt]]
    exact hlinf.inter hv
  · simp [hlt]

lemma measurable_feasibleContrastVec {d ℓ m q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) (κ h v0 : ℝ) :
    Measurable (fun U : Fin m → EuclideanSpace ℝ (Fin d) => feasibleContrastVec ψ U κ h v0) := by
  classical
  let okPair (p : Fin m × Fin m) (U : Fin m → EuclideanSpace ℝ (Fin d)) : Prop :=
    p.1 < p.2 ∧ linfNorm (U p.1 - U p.2) ≤ h ∧ v0 ≤ pairResidNormSq ψ U p.1 p.2
  have hok_meas : ∀ p : Fin m × Fin m, MeasurableSet {U | okPair p U} := fun p => by
    by_cases hlt : p.1 < p.2
    · have h1 :
          MeasurableSet {U : Fin m → EuclideanSpace ℝ (Fin d) | linfNorm (U p.1 - U p.2) ≤ h} :=
        measurableSet_le ((measurable_linfNorm d).comp
          ((measurable_pi_apply (a := p.1)).sub (measurable_pi_apply (a := p.2)))) measurable_const
      have h2 :
          MeasurableSet {U : Fin m → EuclideanSpace ℝ (Fin d) | v0 ≤ pairResidNormSq ψ U p.1 p.2} :=
        measurableSet_le measurable_const (measurable_pairResidNormSq ψ p.1 p.2)
      rw [show {U | okPair p U} =
          {U | linfNorm (U p.1 - U p.2) ≤ h} ∩ {U | v0 ≤ pairResidNormSq ψ U p.1 p.2} by
        ext U; simp [okPair, hlt]]
      exact h1.inter h2
    · simp [okPair, hlt]
  have hscr_meas : MeasurableSet
      {U : Fin m → EuclideanSpace ℝ (Fin d) |
        κ ≤ scaledGramMinEig ψ U ∧ (eligiblePairFinset ψ U h v0).Nonempty} :=
    (measurableSet_le measurable_const (continuous_scaledGramMinEig ψ).measurable).inter
      (measurableSet_eligiblePairFinset_nonempty ψ h v0)
  have hterm_meas : ∀ e : Fin m × Fin m,
      Measurable (fun U : Fin m → EuclideanSpace ℝ (Fin d) =>
        (Real.sqrt (pairResidNormSq ψ U e.1 e.2))⁻¹ •
          (residMatrix ψ U *ᵥ pairContrast e.1 e.2)) := fun e => by
    refine Measurable.smul
      ((Real.continuous_sqrt.measurable.comp (measurable_pairResidNormSq ψ e.1 e.2)).inv) ?_
    refine measurable_pi_iff.mpr fun i => ?_
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum Finset.univ fun j _ =>
      ((measurable_residMatrix ψ).eval_matrix (i := i) (j := j)).mul measurable_const
  intro A hA
  have hpre : (fun U : Fin m → EuclideanSpace ℝ (Fin d) =>
      feasibleContrastVec ψ U κ h v0) ⁻¹' A =
      (({U | κ ≤ scaledGramMinEig ψ U ∧ (eligiblePairFinset ψ U h v0).Nonempty}ᶜ) ∩
        ({U : Fin m → EuclideanSpace ℝ (Fin d) | (0 : Fin m → ℝ) ∈ A})) ∪
      ⋃ S : Finset (Fin m × Fin m),
        if hneS : S.Nonempty then
          let e := ofLex ((S.image toLex).min' (hneS.image toLex))
          ({U | κ ≤ scaledGramMinEig ψ U} ∩
            ((⋂ q ∈ S, {U | okPair q U}) ∩ (⋂ q ∈ Sᶜ, {U | ¬ okPair q U})) ∩
            ((fun U => (Real.sqrt (pairResidNormSq ψ U e.1 e.2))⁻¹ •
              (residMatrix ψ U *ᵥ pairContrast e.1 e.2)) ⁻¹' A))
        else ∅ := by
    ext U
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff,
      Set.mem_ofPred_eq, Set.mem_iUnion]
    rw [feasibleContrastVec]
    split_ifs with hscr
    · constructor
      · intro hU
        refine Or.inr ⟨eligiblePairFinset ψ U h v0, ?_⟩
        split_ifs with hneS
        · refine ⟨⟨hscr.1, ?_, ?_⟩, ?_⟩
          · simp only [Set.mem_iInter, Set.mem_ofPred_eq]
            exact fun q hq => (mem_eligiblePairFinset_iff ψ U h v0 q).mp hq
          · simp only [Set.mem_iInter, Set.mem_ofPred_eq, Finset.mem_compl]
            exact fun q hq hok => hq ((mem_eligiblePairFinset_iff ψ U h v0 q).mpr hok)
          · simpa only [firstEligiblePair, Set.mem_preimage] using hU
        · exact False.elim (hneS hscr.2)
      · rintro (⟨hno, _⟩ | ⟨S, hS⟩)
        · exact False.elim (hno hscr)
        · split_ifs at hS with hneS
          · rcases hS with ⟨⟨_, h1, h2⟩, hU⟩
            have hS_eq : eligiblePairFinset ψ U h v0 = S := by
              ext q
              simp only [mem_eligiblePairFinset_iff]
              simp only [Set.mem_iInter, Set.mem_ofPred_eq, Finset.mem_compl] at h1 h2
              exact ⟨fun hq => by_contra fun hn => h2 q hn hq, fun hq => h1 q hq⟩
            simpa only [firstEligiblePair, hS_eq, Set.mem_preimage] using hU
          · exact absurd hS (Set.notMem_empty U)
    · constructor
      · intro h0
        exact Or.inl ⟨hscr, h0⟩
      · rintro (⟨_, h0⟩ | ⟨S, hS⟩)
        · exact h0
        · split_ifs at hS with hneS
          · rcases hS with ⟨⟨hκU, h1, h2⟩, _⟩
            have hS_eq : eligiblePairFinset ψ U h v0 = S := by
              ext q
              simp only [mem_eligiblePairFinset_iff]
              simp only [Set.mem_iInter, Set.mem_ofPred_eq, Finset.mem_compl] at h1 h2
              exact ⟨fun hq => by_contra fun hn => h2 q hn hq, fun hq => h1 q hq⟩
            exact False.elim (hscr ⟨hκU, hS_eq ▸ hneS⟩)
          · exact absurd hS (Set.notMem_empty U)
  rw [hpre]
  refine (hscr_meas.compl.inter ?_).union (MeasurableSet.iUnion fun S => ?_)
  · by_cases h0 : (0 : Fin m → ℝ) ∈ A <;> simp [h0]
  · split_ifs with hneS
    · let e := ofLex ((S.image toLex).min' (hneS.image toLex))
      exact ((measurableSet_le measurable_const (continuous_scaledGramMinEig ψ).measurable).inter
        ((MeasurableSet.biInter S.countable_toSet fun q _ => hok_meas q).inter
         (MeasurableSet.biInter Sᶜ.countable_toSet fun q _ => (hok_meas q).compl))).inter
        ((hterm_meas e) hA)
    · exact MeasurableSet.empty

lemma measurableSet_isGoodWitnessCell {d ℓ q : ℕ} (hd : 0 < d) (r : ℕ)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) (Q : CellIndex d r) (n : ℕ)
    (κ h v0 : ℝ) :
    MeasurableSet
      {X : Fin n → EuclideanSpace ℝ (Fin d) | isGoodWitnessCell hd r ψ Q X κ h v0} := by
  let P (S : Finset (Fin n)) (X : Fin n → EuclideanSpace ℝ (Fin d)) : Bool := by
    classical
    exact decide (S.card = q + 2 ∧ κ ≤ scaledGramMinEig ψ (finsetNormCoords Q S X) ∧
      (eligiblePairFinset ψ (finsetNormCoords Q S X) h v0).Nonempty)
  have hP : ∀ S : Finset (Fin n), Measurable (P S) := fun S => by
    apply measurable_to_countable'
    intro b
    have hpre : (P S) ⁻¹' {true} =
        {X | S.card = q + 2} ∩
          ({X | κ ≤ scaledGramMinEig ψ (finsetNormCoords Q S X)} ∩
           {X | (eligiblePairFinset ψ (finsetNormCoords Q S X) h v0).Nonempty}) := by
      ext X
      simp [P, Set.mem_ofPred_eq]
    have htrue : MeasurableSet ((P S) ⁻¹' {true}) := by
      rw [hpre]
      have h1 : MeasurableSet {X : Fin n → EuclideanSpace ℝ (Fin d) | S.card = q + 2} :=
        MeasurableSet.const _
      have h2 : MeasurableSet {X : Fin n → EuclideanSpace ℝ (Fin d) |
          κ ≤ scaledGramMinEig ψ (finsetNormCoords Q S X)} :=
        measurableSet_le measurable_const
          ((continuous_scaledGramMinEig ψ).measurable.comp (measurable_finsetNormCoords Q S))
      have h3 : MeasurableSet {X : Fin n → EuclideanSpace ℝ (Fin d) |
          (eligiblePairFinset ψ (finsetNormCoords Q S X) h v0).Nonempty} :=
        (measurableSet_eligiblePairFinset_nonempty ψ h v0).preimage
          (measurable_finsetNormCoords Q S)
      exact h1.inter (h2.inter h3)
    cases b
    · have hc : (P S) ⁻¹' {false} = ((P S) ⁻¹' {true})ᶜ := by ext X; simp
      rw [hc]
      exact htrue.compl
    · exact htrue
  have hfun : Measurable (fun X : Fin n → EuclideanSpace ℝ (Fin d) =>
      P (cellIndices hd r Q X) X) :=
    measurable_of_cellIndices_partition hd r Q P hP
  have heq : {X : Fin n → EuclideanSpace ℝ (Fin d) | isGoodWitnessCell hd r ψ Q X κ h v0} =
      (fun X => P (cellIndices hd r Q X) X) ⁻¹' {true} := by
    ext X
    simp only [Set.mem_ofPred_eq, isGoodWitnessCell_def, Set.mem_preimage, Set.mem_singleton_iff,
      P, decide_eq_true_eq, cellOccupancy_def]
    rw [← finsetNormCoords_cellIndices_comp hd r Q X,
      scaledGramMinEig_comp_cast (cellOccupancy_def hd r Q X),
      eligiblePairFinset_nonempty_cast_iff (cellOccupancy_def hd r Q X)]
  rw [heq]
  exact hfun (measurableSet_singleton true)

lemma measurable_goodWitnessCells_card {d ℓ q : ℕ} (hd : 0 < d) (r : ℕ)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) (n : ℕ) (κ h v0 : ℝ) :
    Measurable (fun X : Fin n → EuclideanSpace ℝ (Fin d) =>
      (goodWitnessCells hd r ψ X κ h v0).card) := by
  have heq : (fun X : Fin n → EuclideanSpace ℝ (Fin d) =>
      (goodWitnessCells hd r ψ X κ h v0).card) =
      fun X => ∑ Q : CellIndex d r,
        @ite ℕ (isGoodWitnessCell hd r ψ Q X κ h v0) (Classical.propDecidable _) 1 0 := by
    ext X
    classical
    rw [goodWitnessCells, Finset.card_filter]
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun Q _ =>
    Measurable.ite (measurableSet_isGoodWitnessCell hd r ψ Q n κ h v0)
      measurable_const measurable_const

lemma measurable_feasibleCellContrastGlobal {d ℓ q : ℕ} (hd : 0 < d) (r : ℕ)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) (Q : CellIndex d r) (n : ℕ)
    (κ h v0 : ℝ) :
    Measurable (fun X : Fin n → EuclideanSpace ℝ (Fin d) =>
      feasibleCellContrastGlobal hd r ψ Q X κ h v0) := by
  refine measurable_of_cellIndices_partition hd r Q
    (fun S X => finsetLiftVec S (feasibleContrastVec ψ (finsetNormCoords Q S X) κ h v0))
    fun S => measurable_finsetLiftVec S
      ((measurable_feasibleContrastVec ψ κ h v0).comp (measurable_finsetNormCoords Q S))

end Papers.arxiv_2609_08783

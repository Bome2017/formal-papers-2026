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

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Papers.arxiv_2609_08783.ErrorMoments
public import Papers.arxiv_2609_08783.ProjectedPairBias
import PaperLib.MeasureTheory.Constructions.BergeMaximum
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Semicontinuity.Hemicontinuity

/-!
# Measurable Ideal Contrast Existence and Cell-Average Risk Bound

Constructs a Borel measurable minimizer `idealContrastVec` (`a_Q^\star`) attaining
`idealCellOptVal` via rank-pivot stratification and Berge's measurable maximum theorem
(`lem:existence_aqstar`), lifts it to `Fin n → ℝ` as `idealContrastGlobal`, defines the ideal
good cell collection `idealGoodCells` (`𝒮_n(ε_n, C)`) with measurability guarantees, and proves
the conditional mean-squared-error bound for disjoint cell averages (`lem:cell-average-risk`).

## Main declarations

* `Papers.«arxiv-2609.08783».idealContrastVec`: measurable minimizer `a_Q^\star` on `[0, 1]^d`
  whenever `q + 1 ≤ m`, verified via `measurable_idealContrastVec`, `idealContrastVec_mem`, and
  `idealContrastVec_eq_idealCellOptVal`.
* `Papers.«arxiv-2609.08783».idealContrastGlobal`, `idealGoodCells`: lifted global contrast vector
  and ideal good cell collection `𝒮_n(ε_n, C)` with orthogonality, bias, and measurability APIs.
* `Papers.«arxiv-2609.08783».cell_average_cond_mse_le`: conditional MSE bound
  `B_n^2 + (8 vMax L^2 (q + 2) + 4 M_4) / m_n` (`lem:cell-average-risk`).

## Source correspondence

* `m.tex`, Section 3.2 (`eq:ideal-good-cells`, `lem:existence_aqstar`, lines 535--556) and
  Appendix A.1 (`lem:existence_aqstar` proof, lines 1130--1159).
* `m.tex`, Appendix A.4 (`lem:cell-average-risk`, lines 1508--1542).
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators Matrix NNReal Topology

namespace Papers.arxiv_2609_08783

/-! ### 1. Rank-pivot stratification and Borel measurability -/

private def unitCubeConfig (d m : ℕ) : Set (Fin m → EuclideanSpace ℝ (Fin d)) :=
  {X_sub | ∀ k : Fin m, X_sub k ∈ unitCube d}

private lemma isClosed_unitCubeConfig (d m : ℕ) : IsClosed (unitCubeConfig d m) := by
  have h : unitCubeConfig d m = ⋂ k : Fin m, (fun X : Fin m → EuclideanSpace ℝ (Fin d) => X k) ⁻¹'
      unitCube d := by
    ext X
    simp [unitCubeConfig]
  rw [h]
  exact isClosed_iInter fun k => (isClosed_unitCube d).preimage (continuous_apply k)

private lemma measurableSet_unitCubeConfig (d m : ℕ) : MeasurableSet (unitCubeConfig d m) :=
  (isClosed_unitCubeConfig d m).measurableSet

private noncomputable def designMatT {d ℓ m q r : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) (Q : CellIndex d r)
    (X_sub : Fin m → EuclideanSpace ℝ (Fin d)) : Matrix (Fin q) (Fin m) ℝ :=
  (designMatrix ψ (normCoord Q ∘ X_sub))ᵀ

private lemma continuous_designMatT {d ℓ m q r : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) (Q : CellIndex d r) :
    Continuous (fun X_sub : Fin m → EuclideanSpace ℝ (Fin d) => designMatT ψ Q X_sub) := by
  have hc : Continuous (fun X_sub : Fin m → EuclideanSpace ℝ (Fin d) => normCoord Q ∘ X_sub) :=
    continuous_pi fun k => (continuous_normCoord Q).comp (continuous_apply k)
  exact ((continuous_designMatrix ψ).comp hc).matrix_transpose

private lemma det_ne_zero_injective {k m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {f : Fin k → Fin m} {g : Fin k → Fin n} (hdet : (A.submatrix f g).det ≠ 0) :
    Function.Injective f ∧ Function.Injective g := by
  refine ⟨fun i₁ i₂ hf => ?_, fun j₁ j₂ hg => ?_⟩
  · by_contra hne
    apply hdet
    exact Matrix.det_zero_of_row_eq hne (funext fun j => by simp [hf])
  · by_contra hne
    apply hdet
    exact Matrix.det_zero_of_column_eq hne fun i => by simp [hg]

private lemma le_rank_of_submatrix_det_ne_zero {k m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {f : Fin k → Fin m} {g : Fin k → Fin n} (hdet : (A.submatrix f g).det ≠ 0) :
    k ≤ A.rank := by
  have hr : (A.submatrix f g).rank = k := by
    simpa [Fintype.card_fin] using Matrix.rank_of_det_ne_zero hdet
  exact hr ▸ Matrix.rank_submatrix_le A f g

private lemma exists_submatrix_rows_li_of_le_rank {k m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hk : k ≤ A.rank) :
    ∃ f : Fin k → Fin m, LinearIndependent ℝ (A.submatrix f id).row := by
  obtain ⟨b, hb_sub, hb_span, hb_li⟩ := exists_linearIndependent ℝ (Set.range A.row)
  have hfin_range : (Set.range A.row).Finite := Set.finite_range A.row
  have : Finite b := hfin_range.subset hb_sub
  let : Fintype b := Fintype.ofFinite b
  have hcard : Fintype.card b = A.rank := by
    have hli_card := linearIndependent_iff_card_eq_finrank_span.mp hb_li
    dsimp only [Set.finrank] at hli_card
    rw [Subtype.range_coe, hb_span, ← Matrix.rank_eq_finrank_span_row] at hli_card
    exact hli_card
  let ι : Fin k → b := fun i => (Fintype.equivFin b).symm (Fin.castLE (by omega) i)
  have hι_inj : Function.Injective ι :=
    (Fintype.equivFin b).symm.injective.comp (Fin.castLE_injective _)
  have hrow_mem : ∀ i : Fin k, ∃ r : Fin m, A.row r = (ι i).1 := fun i => hb_sub (ι i).2
  choose f hf using hrow_mem
  refine ⟨f, ?_⟩
  have hrow_eq : (A.submatrix f id).row = Subtype.val ∘ ι := by
    ext i j
    exact congrFun (hf i) j
  rw [hrow_eq]
  exact hb_li.comp ι hι_inj

private lemma exists_submatrix_det_ne_zero_of_le_rank {k m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hk : k ≤ A.rank) :
    ∃ (f : Fin k → Fin m) (g : Fin k → Fin n), (A.submatrix f g).det ≠ 0 := by
  obtain ⟨f, hf_li⟩ := exists_submatrix_rows_li_of_le_rank hk
  have hr1 : (A.submatrix f id).rank = k := by
    simpa [Fintype.card_fin] using hf_li.rank_matrix
  let B : Matrix (Fin n) (Fin k) ℝ := (A.submatrix f id)ᵀ
  have hB_rank : k ≤ B.rank := by
    rw [Matrix.rank_transpose]
    exact hr1.ge
  obtain ⟨g, hg_li⟩ := exists_submatrix_rows_li_of_le_rank hB_rank
  have hr2 : (B.submatrix g id).rank = k := by
    simpa [Fintype.card_fin] using hg_li.rank_matrix
  let M : Matrix (Fin k) (Fin k) ℝ := A.submatrix f g
  have hMT : Mᵀ = B.submatrix g id := by
    ext i j
    rfl
  have hM_rank : M.rank = k := by
    rw [← Matrix.rank_transpose, hMT, hr2]
  refine ⟨f, g, ?_⟩
  intro hdet
  obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have : Nontrivial (LinearMap.ker M.mulVecLin) :=
    ⟨⟨⟨v, LinearMap.mem_ker.mpr hv_mul⟩, 0, by simp [hv_ne]⟩⟩
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker M.mulVecLin) := Module.finrank_pos
  have hnull := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  have hrange : Module.finrank ℝ (LinearMap.range M.mulVecLin) = k := by
    simpa [Matrix.rank] using hM_rank
  have hdom : Module.finrank ℝ (Fin k → ℝ) = k := Module.finrank_fin_fun ℝ
  omega

private lemma le_rank_iff_exists_submatrix_det_ne_zero {k m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    k ≤ A.rank ↔ ∃ (f : Fin k → Fin m) (g : Fin k → Fin n), (A.submatrix f g).det ≠ 0 :=
  ⟨exists_submatrix_det_ne_zero_of_le_rank,
    fun ⟨_, _, hdet⟩ => le_rank_of_submatrix_det_ne_zero hdet⟩

private lemma isOpen_le_rank (k m n : ℕ) :
    IsOpen {A : Matrix (Fin m) (Fin n) ℝ | k ≤ A.rank} := by
  have heq : {A : Matrix (Fin m) (Fin n) ℝ | k ≤ A.rank} =
      ⋃ (f : Fin k → Fin m) (g : Fin k → Fin n), {A | (A.submatrix f g).det ≠ 0} := by
    ext A
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, le_rank_iff_exists_submatrix_det_ne_zero]
  rw [heq]
  refine isOpen_iUnion fun f => isOpen_iUnion fun g => ?_
  have hcont : Continuous (fun A : Matrix (Fin m) (Fin n) ℝ => (A.submatrix f g).det) := by
    refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
    exact (continuous_apply (g j)).comp (continuous_apply (f i))
  exact isOpen_ne.preimage hcont

private lemma measurableSet_rank_eq (k m n : ℕ) :
    MeasurableSet {A : Matrix (Fin m) (Fin n) ℝ | A.rank = k} := by
  have heq : {A : Matrix (Fin m) (Fin n) ℝ | A.rank = k} =
      {A | k ≤ A.rank} \ {A | k + 1 ≤ A.rank} := by
    ext A
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff]
    omega
  rw [heq]
  exact (isOpen_le_rank k m n).measurableSet.diff (isOpen_le_rank (k + 1) m n).measurableSet

private lemma mulVec_eq_zero_of_rank_eq_of_submatrix_det_ne_zero {k q m : ℕ}
    {M : Matrix (Fin q) (Fin m) ℝ} (hrank : M.rank = k)
    {f : Fin k → Fin q} {g : Fin k → Fin m} (hdet : (M.submatrix f g).det ≠ 0)
    {w : Fin m → ℝ} (hw : ∀ i : Fin k, (M *ᵥ w) (f i) = 0) :
    M *ᵥ w = 0 := by
  let R : Matrix (Fin k) (Fin m) ℝ := M.submatrix f id
  have hli : LinearIndependent ℝ R.row := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hmul : (M.submatrix f g)ᵀ *ᵥ c = 0 := by
      ext j
      have hj := congrFun hc (g j)
      simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, R,
        Matrix.row_apply, mul_comm] using hj
    have hdetT : ((M.submatrix f g)ᵀ).det ≠ 0 := by rwa [Matrix.det_transpose]
    exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdetT hmul)
  have hfin_R : Module.finrank ℝ (Submodule.span ℝ (Set.range R.row)) = k := by
    have hli_card := (linearIndependent_iff_card_eq_finrank_span.mp hli).symm
    dsimp only [Set.finrank] at hli_card
    simpa [Fintype.card_fin] using hli_card
  have hsub_span : Submodule.span ℝ (Set.range R.row) ≤ Submodule.span ℝ (Set.range M.row) :=
    Submodule.span_mono fun _ ⟨i, hi⟩ => ⟨f i, hi⟩
  have hfin_M : Module.finrank ℝ (Submodule.span ℝ (Set.range M.row)) = k := by
    rw [← Matrix.rank_eq_finrank_span_row, hrank]
  have hspan_eq : Submodule.span ℝ (Set.range R.row) = Submodule.span ℝ (Set.range M.row) :=
    Submodule.eq_of_le_of_finrank_eq hsub_span (by rw [hfin_R, hfin_M])
  let L : (Fin m → ℝ) →ₗ[ℝ] ℝ := {
    toFun := fun v => v ⬝ᵥ w
    map_add' := fun u v => add_dotProduct u v w
    map_smul' := fun a u => smul_dotProduct a u w
  }
  have hker_R : Submodule.span ℝ (Set.range R.row) ≤ LinearMap.ker L := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hw i
  have hker_M : Submodule.span ℝ (Set.range M.row) ≤ LinearMap.ker L :=
    hspan_eq ▸ hker_R
  ext r
  have hr_mem : M.row r ∈ Submodule.span ℝ (Set.range M.row) :=
    Submodule.subset_span ⟨r, rfl⟩
  exact LinearMap.mem_ker.mp (hker_M hr_mem)

/-! ### 2. Continuous correspondence on each stratum and Berge selection -/

private def PivotStratum {d ℓ m q r : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) (Q : CellIndex d r)
    (k : Fin (q + 1)) (f : Fin k.1 → Fin q) (g : Fin k.1 → Fin m) :
    Set (Fin m → EuclideanSpace ℝ (Fin d)) :=
  {X_sub ∈ unitCubeConfig d m |
    (designMatT ψ Q X_sub).rank = k.1 ∧
    ((designMatT ψ Q X_sub).submatrix f g).det ≠ 0}

private lemma measurableSet_pivotStratum {d ℓ m q r : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) (Q : CellIndex d r)
    (k : Fin (q + 1)) (f : Fin k.1 → Fin q) (g : Fin k.1 → Fin m) :
    MeasurableSet (PivotStratum ψ Q k f g) := by
  have hm_mat : Measurable (designMatT ψ Q (m := m)) := (continuous_designMatT ψ Q).measurable
  have hm_rank : MeasurableSet
      {X_sub : Fin m → EuclideanSpace ℝ (Fin d) | (designMatT ψ Q X_sub).rank = k.1} :=
    (measurableSet_rank_eq k.1 q m).preimage hm_mat
  have hc_det : Continuous fun X_sub : Fin m → EuclideanSpace ℝ (Fin d) =>
      ((designMatT ψ Q X_sub).submatrix f g).det := by
    refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
    exact ((continuous_designMatT ψ Q).matrix_elem (f i) (g j))
  have hm_det : MeasurableSet {X_sub : Fin m → EuclideanSpace ℝ (Fin d) |
      ((designMatT ψ Q X_sub).submatrix f g).det ≠ 0} :=
    (isOpen_ne.preimage hc_det).measurableSet
  exact (measurableSet_unitCubeConfig d m).inter (hm_rank.inter hm_det)

private lemma tendsto_finset_sum_nhds {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {a : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun n => ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
  | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma upperHemicontinuous_idealCellFeasibleSet_stratum {d ℓ m q r : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) (Q : CellIndex d r)
    (k : Fin (q + 1)) (f : Fin k.1 → Fin q) (g : Fin k.1 → Fin m) :
    UpperHemicontinuous (fun x : ↥(PivotStratum ψ Q k f g) => idealCellFeasibleSet ψ Q x.1) := by
  rw [upperHemicontinuous_iff]
  intro x₀
  refine UpperHemicontinuousAt.of_sequences (K := Metric.closedBall (0 : Fin m → ℝ) 1)
    (isCompact_closedBall (0 : Fin m → ℝ) 1).isSeqCompact
    (Filter.Eventually.of_forall fun x => idealCellFeasibleSet_subset_closedBall ψ Q x.1) ?_
  intro x hx y hy_mem y₀ hy
  rw [mem_idealCellFeasibleSet_iff]
  have hx_val : Tendsto (fun n => (x n).1) atTop (𝓝 x₀.1) :=
    (continuous_subtype_val.tendsto x₀).comp hx
  have hM_lim : Tendsto (fun n => designMatT ψ Q (x n).1) atTop (𝓝 (designMatT ψ Q x₀.1)) :=
    ((continuous_designMatT ψ Q).tendsto x₀.1).comp hx_val
  have hdot_lim : Tendsto (fun n => y n ⬝ᵥ y n) atTop (𝓝 (y₀ ⬝ᵥ y₀)) := by
    have hc : Continuous fun a : Fin m → ℝ => a ⬝ᵥ a := by
      simp only [dotProduct]
      fun_prop
    exact (hc.tendsto y₀).comp hy
  have hdot_const : (fun n => y n ⬝ᵥ y n) = fun _ => (1 : ℝ) := by
    ext n
    exact ((mem_idealCellFeasibleSet_iff ψ Q (x n).1 (y n)).mp (hy_mem n)).1
  rw [hdot_const] at hdot_lim
  have hdot_eq : y₀ ⬝ᵥ y₀ = 1 := (tendsto_const_nhds_iff.mp hdot_lim).symm
  have hmul_lim : Tendsto (fun n => designMatT ψ Q (x n).1 *ᵥ y n) atTop
      (𝓝 (designMatT ψ Q x₀.1 *ᵥ y₀)) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    simp only [Matrix.mulVec, dotProduct]
    refine tendsto_finset_sum_nhds Finset.univ fun j _ => ?_
    exact (((continuous_apply j).comp (continuous_apply i)).tendsto _).comp hM_lim |>.mul
      ((continuous_apply j).tendsto y₀ |>.comp hy)
  have hmul_const : (fun n => designMatT ψ Q (x n).1 *ᵥ y n) = fun _ => (0 : Fin q → ℝ) := by
    ext n i
    have h0 := ((mem_idealCellFeasibleSet_iff ψ Q (x n).1 (y n)).mp (hy_mem n)).2
    exact congrFun h0 i
  rw [hmul_const] at hmul_lim
  have hmul_eq : designMatT ψ Q x₀.1 *ᵥ y₀ = 0 := (tendsto_const_nhds_iff.mp hmul_lim).symm
  exact ⟨hdot_eq, hmul_eq⟩

private lemma sum_ite_exists_mul {k m : ℕ} {g : Fin k → Fin m} (hg : Function.Injective g)
    (row : Fin m → ℝ) (c : Fin k → ℝ) :
    (∑ j : Fin m, row j * if h : ∃ i : Fin k, g i = j then c h.choose else 0) =
      ∑ i : Fin k, row (g i) * c i := by
  classical
  have hsplit :
      (∑ j : Fin m, row j * if h : ∃ i : Fin k, g i = j then c h.choose else 0) =
        ∑ j ∈ Finset.univ.image g,
          row j * if h : ∃ i : Fin k, g i = j then c h.choose else 0 := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image g))]
    intro j _ hj_not
    have hnot : ¬ ∃ i : Fin k, g i = j := by
      rintro ⟨i, rfl⟩
      exact hj_not (Finset.mem_image_of_mem g (Finset.mem_univ i))
    simp [hnot]
  rw [hsplit, Finset.sum_image (fun a _ b _ hab => hg hab)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hex : ∃ i' : Fin k, g i' = g i := ⟨i, rfl⟩
  simp only [hex, ↓reduceDIte, hg hex.choose_spec]

private lemma tendsto_matrix_inv_of_det_ne_zero {k : ℕ} {M : ℕ → Matrix (Fin k) (Fin k) ℝ}
    {M₀ : Matrix (Fin k) (Fin k) ℝ} (hM : Tendsto M atTop (𝓝 M₀)) (hdet : M₀.det ≠ 0) :
    Tendsto (fun n => (M n)⁻¹) atTop (𝓝 M₀⁻¹) := by
  have hdet_lim : Tendsto (fun n => (M n).det) atTop (𝓝 M₀.det) :=
    ((continuous_id : Continuous (fun A : Matrix (Fin k) (Fin k) ℝ => A)).matrix_det.tendsto
      M₀).comp hM
  have hadj_lim : Tendsto (fun n => (M n).adjugate) atTop (𝓝 M₀.adjugate) :=
    ((continuous_id : Continuous (fun A : Matrix (Fin k) (Fin k) ℝ => A)).matrix_adjugate.tendsto
      M₀).comp hM
  have hinv_lim : Tendsto (fun n => ((M n).det)⁻¹) atTop (𝓝 (M₀.det)⁻¹) :=
    hdet_lim.inv₀ hdet
  have heq : (fun n => (M n)⁻¹) = fun n => ((M n).det)⁻¹ • (M n).adjugate := by
    ext n i j
    simp [Matrix.inv_def, Ring.inverse_eq_inv]
  have heq0 : M₀⁻¹ = (M₀.det)⁻¹ • M₀.adjugate := by
    simp [Matrix.inv_def, Ring.inverse_eq_inv]
  rw [heq, heq0]
  exact hinv_lim.smul hadj_lim

private lemma lowerHemicontinuous_idealCellFeasibleSet_stratum {d ℓ m q r : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) (Q : CellIndex d r)
    (k : Fin (q + 1)) (f : Fin k.1 → Fin q) (g : Fin k.1 → Fin m) (hm : q + 1 ≤ m) :
    LowerHemicontinuous (fun x : ↥(PivotStratum ψ Q k f g) => idealCellFeasibleSet ψ Q x.1) := by
  classical
  rw [lowerHemicontinuous_iff]
  intro x₀
  refine LowerHemicontinuousAt.of_sequences fun x hx y₀ hy₀ => ?_
  have hx₀_det : ((designMatT ψ Q x₀.1).submatrix f g).det ≠ 0 := x₀.2.2.2
  have hg_inj : Function.Injective g := (det_ne_zero_injective hx₀_det).2
  let M : ℕ → Matrix (Fin q) (Fin m) ℝ := fun n => designMatT ψ Q (x n).1
  let M₀ : Matrix (Fin q) (Fin m) ℝ := designMatT ψ Q x₀.1
  let y_rest : Fin m → ℝ := fun j => if ∃ i : Fin k.1, g i = j then 0 else y₀ j
  let b : ℕ → Fin k.1 → ℝ := fun n i => (M n *ᵥ y_rest) (f i)
  let c : ℕ → Fin k.1 → ℝ := fun n => -(((M n).submatrix f g)⁻¹ *ᵥ b n)
  let w : ℕ → Fin m → ℝ := fun n j =>
    if hj : ∃ i : Fin k.1, g i = j then c n hj.choose else y₀ j
  have hw_mul : ∀ n : ℕ, M n *ᵥ w n = 0 := by
    intro n
    have hw_split : w n = y_rest + fun j =>
        if hj : ∃ i : Fin k.1, g i = j then c n hj.choose else 0 := by
      ext j
      by_cases hj : ∃ i : Fin k.1, g i = j <;> simp [w, y_rest, hj]
    refine mulVec_eq_zero_of_rank_eq_of_submatrix_det_ne_zero (x n).2.2.1 (x n).2.2.2 fun i => ?_
    rw [hw_split, Matrix.mulVec_add, Pi.add_apply]
    have hsub_mul : (M n *ᵥ fun j => if hj : ∃ i : Fin k.1, g i = j then c n hj.choose else 0)
        (f i) = ((M n).submatrix f g *ᵥ c n) i := by
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
      exact sum_ite_exists_mul hg_inj (M n (f i)) (c n)
    rw [hsub_mul]
    have hinv_mul : (M n).submatrix f g * ((M n).submatrix f g)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ (IsUnit.mk0 _ (x n).2.2.2)
    have hcancel : (M n).submatrix f g *ᵥ c n = -b n := by
      simp only [c, Matrix.mulVec_neg, Matrix.mulVec_mulVec, hinv_mul, Matrix.one_mulVec]
    rw [hcancel, Pi.neg_apply]
    change b n i + -b n i = 0
    ring
  have hx_val : Tendsto (fun n => (x n).1) atTop (𝓝 x₀.1) :=
    (continuous_subtype_val.tendsto x₀).comp hx
  have hM_lim : Tendsto M atTop (𝓝 M₀) := ((continuous_designMatT ψ Q).tendsto x₀.1).comp hx_val
  have hsub_lim : Tendsto (fun n => (M n).submatrix f g) atTop (𝓝 (M₀.submatrix f g)) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    exact (((continuous_apply (g j)).comp (continuous_apply (f i))).tendsto _).comp hM_lim
  have hinv_lim : Tendsto (fun n => ((M n).submatrix f g)⁻¹) atTop (𝓝 (M₀.submatrix f g)⁻¹) :=
    tendsto_matrix_inv_of_det_ne_zero hsub_lim hx₀_det
  have hb_lim : Tendsto b atTop (𝓝 (fun i => (M₀ *ᵥ y_rest) (f i))) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    simp only [b, Matrix.mulVec, dotProduct]
    refine tendsto_finset_sum_nhds Finset.univ fun j _ => ?_
    exact ((((continuous_apply j).comp (continuous_apply (f i))).tendsto _).comp hM_lim).mul_const _
  let b₀ : Fin k.1 → ℝ := fun i => (M₀ *ᵥ y_rest) (f i)
  let c₀ : Fin k.1 → ℝ := -((M₀.submatrix f g)⁻¹ *ᵥ b₀)
  have hc_lim : Tendsto c atTop (𝓝 c₀) := by
    refine Tendsto.neg (tendsto_pi_nhds.mpr fun i => ?_)
    simp only [Matrix.mulVec, dotProduct]
    refine tendsto_finset_sum_nhds Finset.univ fun j _ => ?_
    exact ((((continuous_apply j).comp (continuous_apply i)).tendsto _).comp hinv_lim).mul
      ((continuous_apply j).tendsto _ |>.comp hb_lim)
  have hc₀_eq : c₀ = y₀ ∘ g := by
    have hy₀_split : y₀ = y_rest + fun j =>
        if hj : ∃ i : Fin k.1, g i = j then (y₀ ∘ g) hj.choose else 0 := by
      ext j
      by_cases hj : ∃ i : Fin k.1, g i = j
      · simp [y_rest, hj, Function.comp_apply, hj.choose_spec]
      · simp [y_rest, hj]
    have hM₀y₀ : M₀ *ᵥ y₀ = 0 := ((mem_idealCellFeasibleSet_iff ψ Q x₀.1 y₀).mp hy₀).2
    have hsys : M₀.submatrix f g *ᵥ (y₀ ∘ g) = -b₀ := by
      ext i
      have hi := congrFun hM₀y₀ (f i)
      conv_lhs at hi => rw [hy₀_split, Matrix.mulVec_add]
      have hsub_mul : (M₀ *ᵥ fun j =>
          if hj : ∃ i : Fin k.1, g i = j then (y₀ ∘ g) hj.choose else 0) (f i) =
          (M₀.submatrix f g *ᵥ (y₀ ∘ g)) i := by
        simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
        exact sum_ite_exists_mul hg_inj (M₀ (f i)) (y₀ ∘ g)
      rw [Pi.add_apply, hsub_mul] at hi
      change b₀ i + (M₀.submatrix f g *ᵥ (y₀ ∘ g)) i = 0 at hi
      rw [Pi.neg_apply]
      linarith
    have hinv_mul : (M₀.submatrix f g)⁻¹ * M₀.submatrix f g = 1 :=
      Matrix.nonsing_inv_mul _ (IsUnit.mk0 _ hx₀_det)
    calc
      c₀ = -((M₀.submatrix f g)⁻¹ *ᵥ b₀) := rfl
      _ = (M₀.submatrix f g)⁻¹ *ᵥ (-b₀) := by rw [Matrix.mulVec_neg]
      _ = (M₀.submatrix f g)⁻¹ *ᵥ (M₀.submatrix f g *ᵥ (y₀ ∘ g)) := by rw [hsys]
      _ = y₀ ∘ g := by rw [Matrix.mulVec_mulVec, hinv_mul, Matrix.one_mulVec]
  have hw_lim : Tendsto w atTop (𝓝 y₀) := by
    refine tendsto_pi_nhds.mpr fun j => ?_
    by_cases hj : ∃ i : Fin k.1, g i = j
    · simp only [w, hj, ↓reduceDIte]
      have hlim := (continuous_apply hj.choose).tendsto c₀ |>.comp hc_lim
      rwa [hc₀_eq, Function.comp_apply, hj.choose_spec] at hlim
    · simp only [w, hj, ↓reduceDIte]
      exact tendsto_const_nhds
  let y : ℕ → Fin m → ℝ := fun n =>
    if 0 < w n ⬝ᵥ w n then (Real.sqrt (w n ⬝ᵥ w n))⁻¹ • w n
    else (nonempty_idealCellFeasibleSet ψ Q (x n).1 hm).some
  refine ⟨y, fun n => ?_, ?_⟩
  · by_cases hpos : 0 < w n ⬝ᵥ w n
    · simp only [y, hpos, ↓reduceIte, mem_idealCellFeasibleSet_iff]
      refine ⟨?_, ?_⟩
      · rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
          Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
      · rw [Matrix.mulVec_smul]
        change (Real.sqrt (w n ⬝ᵥ w n))⁻¹ • (M n *ᵥ w n) = 0
        rw [hw_mul n, smul_zero]
    · simp only [y, hpos, ↓reduceIte]
      exact (nonempty_idealCellFeasibleSet ψ Q (x n).1 hm).some_mem
  · have hdot_cont : Continuous fun a : Fin m → ℝ => a ⬝ᵥ a := by
      simp only [dotProduct]
      fun_prop
    have hdot_lim : Tendsto (fun n => w n ⬝ᵥ w n) atTop (𝓝 (1 : ℝ)) := by
      have hy₀_dot : y₀ ⬝ᵥ y₀ = 1 := ((mem_idealCellFeasibleSet_iff ψ Q x₀.1 y₀).mp hy₀).1
      rw [← hy₀_dot]
      exact (hdot_cont.tendsto y₀).comp hw_lim
    have hev_pos : ∀ᶠ n in atTop, 0 < w n ⬝ᵥ w n :=
      hdot_lim.eventually (isOpen_Ioi.mem_nhds zero_lt_one)
    have hnorm_lim : Tendsto (fun n => (Real.sqrt (w n ⬝ᵥ w n))⁻¹ • w n) atTop (𝓝 y₀) := by
      have hsqrt_lim : Tendsto (fun n => (Real.sqrt (w n ⬝ᵥ w n))⁻¹) atTop (𝓝 (1 : ℝ)) := by
        simpa using (Real.continuous_sqrt.tendsto 1).comp hdot_lim |>.inv₀ (by norm_num)
      simpa using hsqrt_lim.smul hw_lim
    exact hnorm_lim.congr' (hev_pos.mono fun n hn => by simp [y, hn])

private lemma isContinuousCorrespondence_idealCellFeasibleSet_stratum {d ℓ m q r : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) (Q : CellIndex d r)
    (k : Fin (q + 1)) (f : Fin k.1 → Fin q) (g : Fin k.1 → Fin m) (hm : q + 1 ≤ m) :
    MeasureTheory.IsContinuousCorrespondence
      (fun x : ↥(PivotStratum ψ Q k f g) => idealCellFeasibleSet ψ Q x.1) :=
  ⟨fun x => nonempty_idealCellFeasibleSet ψ Q x.1 hm,
    fun x => isCompact_idealCellFeasibleSet ψ Q x.1,
    upperHemicontinuous_idealCellFeasibleSet_stratum ψ Q k f g,
    lowerHemicontinuous_idealCellFeasibleSet_stratum ψ Q k f g hm⟩

private abbrev StratumIdx (q m : ℕ) : Type :=
  Σ k : Fin (q + 1), (Fin k.1 → Fin q) × (Fin k.1 → Fin m)

private noncomputable abbrev stratumSet {d ℓ m q r : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) (Q : CellIndex d r)
    (idx : Fin (Fintype.card (StratumIdx q m))) :
    Set (Fin m → EuclideanSpace ℝ (Fin d)) :=
  let s := (Fintype.equivFin (StratumIdx q m)).symm idx
  PivotStratum ψ Q s.1 s.2.1 s.2.2

private noncomputable def stratumDisjoint {d ℓ m q r : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) (Q : CellIndex d r)
    (idx : Fin (Fintype.card (StratumIdx q m))) :
    Set (Fin m → EuclideanSpace ℝ (Fin d)) :=
  stratumSet ψ Q idx \ ⋃ j : Fin (Fintype.card (StratumIdx q m)),
    if j < idx then stratumSet ψ Q j else ∅

private lemma measurableSet_stratumSet {d ℓ m q r : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) (Q : CellIndex d r)
    (idx : Fin (Fintype.card (StratumIdx q m))) :
    MeasurableSet (stratumSet ψ Q idx) :=
  measurableSet_pivotStratum ψ Q _ _ _

private lemma measurableSet_stratumDisjoint {d ℓ m q r : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) (Q : CellIndex d r)
    (idx : Fin (Fintype.card (StratumIdx q m))) :
    MeasurableSet (stratumDisjoint ψ Q idx) := by
  refine (measurableSet_stratumSet ψ Q idx).diff (MeasurableSet.iUnion fun j => ?_)
  split_ifs
  · exact measurableSet_stratumSet ψ Q j
  · exact MeasurableSet.empty

private lemma exists_unique_stratumDisjoint_of_mem_unitCubeConfig {d ℓ m q r : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) (Q : CellIndex d r)
    {X_sub : Fin m → EuclideanSpace ℝ (Fin d)} (hX : X_sub ∈ unitCubeConfig d m) :
    ∃! idx : Fin (Fintype.card (StratumIdx q m)), X_sub ∈ stratumDisjoint ψ Q idx := by
  classical
  let A : Matrix (Fin q) (Fin m) ℝ := designMatT ψ Q X_sub
  have hr_le : A.rank ≤ q := Matrix.rank_le_height A
  let k : Fin (q + 1) := ⟨A.rank, Nat.lt_succ_of_le hr_le⟩
  obtain ⟨f, g, hdet⟩ := exists_submatrix_det_ne_zero_of_le_rank (le_refl A.rank)
  let s : StratumIdx q m := ⟨k, f, g⟩
  let idx₀ := Fintype.equivFin (StratumIdx q m) s
  have hs_eq : (Fintype.equivFin (StratumIdx q m)).symm idx₀ = s := Equiv.symm_apply_apply _ _
  have hmem₀ : X_sub ∈ stratumSet ψ Q idx₀ := by
    dsimp only [stratumSet, PivotStratum]
    rw [hs_eq]
    exact ⟨hX, rfl, hdet⟩
  let S : Finset (Fin (Fintype.card (StratumIdx q m))) :=
    Finset.univ.filter fun idx => X_sub ∈ stratumSet ψ Q idx
  have hS : S.Nonempty := ⟨idx₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem₀⟩⟩
  let mIdx := S.min' hS
  have hm_mem : X_sub ∈ stratumSet ψ Q mIdx := (Finset.mem_filter.mp (S.min'_mem hS)).2
  have hm_disj : X_sub ∈ stratumDisjoint ψ Q mIdx := by
    refine ⟨hm_mem, ?_⟩
    simp only [Set.mem_iUnion, not_exists]
    intro j hj
    split_ifs at hj with hlt
    · have hj_mem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
      exact absurd (S.min'_le j hj_mem) (not_le_of_gt hlt)
    · exact hj
  refine ⟨mIdx, hm_disj, fun idx hidx => ?_⟩
  rcases lt_trichotomy idx mIdx with hlt | heq | hgt
  · have hidx_mem : idx ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hidx.1⟩
    exact False.elim ((not_le_of_gt hlt) (S.min'_le idx hidx_mem))
  · exact heq
  · refine False.elim (hidx.2 ?_)
    refine Set.mem_iUnion.mpr ⟨mIdx, ?_⟩
    simp [hgt, hm_mem]

private lemma stratumContCorr {d ℓ m q r : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) (Q : CellIndex d r)
    (hm : q + 1 ≤ m) (idx : Fin (Fintype.card (StratumIdx q m))) :
    MeasureTheory.IsContinuousCorrespondence
      (fun x : ↥(stratumSet ψ Q idx) => idealCellFeasibleSet ψ Q x.1) :=
  isContinuousCorrespondence_idealCellFeasibleSet_stratum ψ Q _ _ _ hm

private lemma stratumContObj (c : ModelConstants) {m q r : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d (ellSmooth c.β_b)))
    (Q : CellIndex c.d r) (idx : Fin (Fintype.card (StratumIdx q m))) :
    ContinuousOn
      (Function.uncurry (fun (x : ↥(stratumSet ψ Q idx)) (a : Fin m → ℝ) =>
        -worstCaseCellBias c x.1 a))
      (SetValuedMap.graph (fun x : ↥(stratumSet ψ Q idx) => idealCellFeasibleSet ψ Q x.1)) := by
  have hpair : Continuous (fun p : ↥(stratumSet ψ Q idx) × (Fin m → ℝ) => (p.1.1, p.2)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hc : Continuous (fun p : ↥(stratumSet ψ Q idx) × (Fin m → ℝ) =>
      worstCaseCellBias c p.1.1 p.2) :=
    (continuousOn_worstCaseCellBias c m).comp_continuous hpair fun p => ⟨p.1.2.1, Set.mem_univ _⟩
  have hc_neg : Continuous (fun p : ↥(stratumSet ψ Q idx) × (Fin m → ℝ) =>
      -worstCaseCellBias c p.1.1 p.2) := hc.neg
  exact hc_neg.continuousOn

private noncomputable def stratumSelector (c : ModelConstants) {m q r : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d (ellSmooth c.β_b)))
    (Q : CellIndex c.d r) (hm : q + 1 ≤ m) (idx : Fin (Fintype.card (StratumIdx q m))) :
    ↥(stratumSet ψ Q idx) → (Fin m → ℝ) :=
  MeasureTheory.measurableArgmaxSelector (stratumContCorr ψ Q hm idx) (stratumContObj c ψ Q idx)

private lemma measurable_stratumSelector (c : ModelConstants) {m q r : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d (ellSmooth c.β_b)))
    (Q : CellIndex c.d r) (hm : q + 1 ≤ m) (idx : Fin (Fintype.card (StratumIdx q m))) :
    Measurable (stratumSelector c ψ Q hm idx) :=
  MeasureTheory.measurable_measurableArgmaxSelector
    (stratumContCorr ψ Q hm idx) (stratumContObj c ψ Q idx)

private lemma stratumSelector_mem (c : ModelConstants) {m q r : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d (ellSmooth c.β_b)))
    (Q : CellIndex c.d r) (hm : q + 1 ≤ m) (idx : Fin (Fintype.card (StratumIdx q m)))
    (x : ↥(stratumSet ψ Q idx)) :
    stratumSelector c ψ Q hm idx x ∈ idealCellFeasibleSet ψ Q x.1 :=
  MeasureTheory.measurableArgmaxSelector_mem
    (stratumContCorr ψ Q hm idx) (stratumContObj c ψ Q idx) x

private lemma stratumSelector_apply_eq (c : ModelConstants) {m q r : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d (ellSmooth c.β_b)))
    (Q : CellIndex c.d r) (hm : q + 1 ≤ m) (idx : Fin (Fintype.card (StratumIdx q m)))
    (x : ↥(stratumSet ψ Q idx)) :
    -worstCaseCellBias c x.1 (stratumSelector c ψ Q hm idx x) =
      MeasureTheory.correspondenceSup
        (fun y : ↥(stratumSet ψ Q idx) => idealCellFeasibleSet ψ Q y.1)
        (fun y a => -worstCaseCellBias c y.1 a) x :=
  MeasureTheory.measurableArgmaxSelector_apply_eq_correspondenceSup
    (stratumContCorr ψ Q hm idx) (stratumContObj c ψ Q idx) x

/-- Borel measurable minimizer `a_Q^\star` attaining `idealCellOptVal` whenever `q + 1 ≤ m` and
`∀ k, X_sub k ∈ [0, 1]^d`, defaulting to `0` otherwise (`lem:existence_aqstar`,
`m.tex:546--556, 1130--1159`). -/
noncomputable def idealContrastVec (c : ModelConstants) {m q r : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d (ellSmooth c.β_b)))
    (Q : CellIndex c.d r) (X_sub : Fin m → EuclideanSpace ℝ (Fin c.d)) : Fin m → ℝ := by
  classical
  exact if hm : q + 1 ≤ m then
    ∑ idx : Fin (Fintype.card (StratumIdx q m)),
      if hx : X_sub ∈ stratumDisjoint ψ Q idx then
        stratumSelector c ψ Q hm idx ⟨X_sub, hx.1⟩
      else 0
  else 0

theorem measurable_idealContrastVec (c : ModelConstants) {m q r : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d (ellSmooth c.β_b)))
    (Q : CellIndex c.d r) :
    Measurable (idealContrastVec c (m := m) ψ Q) := by
  classical
  by_cases hm : q + 1 ≤ m
  · have heq : idealContrastVec c (m := m) ψ Q = fun X_sub =>
        ∑ idx : Fin (Fintype.card (StratumIdx q m)),
          if hx : X_sub ∈ stratumDisjoint ψ Q idx then
            stratumSelector c ψ Q hm idx ⟨X_sub, hx.1⟩
          else 0 := by
      ext X_sub j
      simp [idealContrastVec, hm]
    rw [heq]
    refine measurable_pi_iff.mpr fun j => ?_
    simp_rw [Finset.sum_apply]
    refine Finset.measurable_sum Finset.univ fun idx _ => ?_
    have hterm : Measurable (fun X_sub : Fin m → EuclideanSpace ℝ (Fin c.d) =>
        if hx : X_sub ∈ stratumDisjoint ψ Q idx then
          stratumSelector c ψ Q hm idx ⟨X_sub, hx.1⟩
        else 0) := by
      intro A hA
      have hsel_meas : Measurable (stratumSelector c ψ Q hm idx) :=
        measurable_stratumSelector c ψ Q hm idx
      have hemb : MeasurableEmbedding
          (Subtype.val : ↥(stratumSet ψ Q idx) → Fin m → EuclideanSpace ℝ (Fin c.d)) :=
        MeasurableEmbedding.subtype_coe (measurableSet_stratumSet ψ Q idx)
      have himg : MeasurableSet (Subtype.val '' ((stratumSelector c ψ Q hm idx) ⁻¹' A)) :=
        hemb.measurableSet_image.mpr (hsel_meas hA)
      have hdisj_meas : MeasurableSet (stratumDisjoint ψ Q idx) :=
        measurableSet_stratumDisjoint ψ Q idx
      have hpre : (fun X_sub : Fin m → EuclideanSpace ℝ (Fin c.d) =>
          if hx : X_sub ∈ stratumDisjoint ψ Q idx then
            stratumSelector c ψ Q hm idx ⟨X_sub, hx.1⟩
          else 0) ⁻¹' A =
          (stratumDisjoint ψ Q idx ∩
            (Subtype.val '' ((stratumSelector c ψ Q hm idx) ⁻¹' A))) ∪
            (if (0 : Fin m → ℝ) ∈ A then (stratumDisjoint ψ Q idx)ᶜ else ∅) := by
        ext X_sub
        by_cases hx : X_sub ∈ stratumDisjoint ψ Q idx
        · simp only [Set.mem_preimage, hx, ↓reduceDIte, Set.mem_union, Set.mem_inter_iff,
            Set.mem_image, Subtype.exists, exists_and_right, exists_eq_right]
          split_ifs <;> simp [hx, hx.1]
        · simp only [Set.mem_preimage, hx, ↓reduceDIte, Set.mem_union, Set.mem_inter_iff,
            false_and, false_or]
          split_ifs with h0
          · simp [hx, h0]
          · simp [h0]
      rw [hpre]
      refine (hdisj_meas.inter himg).union ?_
      split_ifs
      · exact hdisj_meas.compl
      · exact MeasurableSet.empty
    exact (measurable_pi_apply j).comp hterm
  · have heq : idealContrastVec c (m := m) ψ Q = fun _ => 0 := by
      ext X_sub j
      simp [idealContrastVec, hm]
    rw [heq]
    exact measurable_const

theorem idealContrastVec_mem (c : ModelConstants) {m q r : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d (ellSmooth c.β_b)))
    (Q : CellIndex c.d r) {X_sub : Fin m → EuclideanSpace ℝ (Fin c.d)}
    (hm : q + 1 ≤ m) (hX : ∀ k : Fin m, X_sub k ∈ unitCube c.d) :
    idealContrastVec c ψ Q X_sub ∈ idealCellFeasibleSet ψ Q X_sub := by
  classical
  obtain ⟨idx₀, hidx₀, huniq⟩ := exists_unique_stratumDisjoint_of_mem_unitCubeConfig ψ Q hX
  have hsum : idealContrastVec c ψ Q X_sub = stratumSelector c ψ Q hm idx₀ ⟨X_sub, hidx₀.1⟩ := by
    rw [idealContrastVec]
    split_ifs
    rw [Finset.sum_eq_single idx₀]
    · simp only [hidx₀, ↓reduceDIte]
    · intro idx _ hne
      have hnot : X_sub ∉ stratumDisjoint ψ Q idx := fun hx => hne (huniq idx hx)
      simp only [hnot, ↓reduceDIte]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ _))
  rw [hsum]
  exact stratumSelector_mem c ψ Q hm idx₀ ⟨X_sub, hidx₀.1⟩

open scoped Pointwise in
theorem idealContrastVec_eq_idealCellOptVal (c : ModelConstants) {m q r : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d (ellSmooth c.β_b)))
    (Q : CellIndex c.d r) {X_sub : Fin m → EuclideanSpace ℝ (Fin c.d)}
    (hm : q + 1 ≤ m) (hX : ∀ k : Fin m, X_sub k ∈ unitCube c.d) :
    worstCaseCellBias c X_sub (idealContrastVec c ψ Q X_sub) = idealCellOptVal c ψ Q X_sub := by
  classical
  obtain ⟨idx₀, hidx₀, huniq⟩ := exists_unique_stratumDisjoint_of_mem_unitCubeConfig ψ Q hX
  have hsum : idealContrastVec c ψ Q X_sub = stratumSelector c ψ Q hm idx₀ ⟨X_sub, hidx₀.1⟩ := by
    rw [idealContrastVec]
    split_ifs
    rw [Finset.sum_eq_single idx₀]
    · simp only [hidx₀, ↓reduceDIte]
    · intro idx _ hne
      have hnot : X_sub ∉ stratumDisjoint ψ Q idx := fun hx => hne (huniq idx hx)
      simp only [hnot, ↓reduceDIte]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ _))
  rw [hsum]
  have heq := stratumSelector_apply_eq c ψ Q hm idx₀ ⟨X_sub, hidx₀.1⟩
  rw [MeasureTheory.correspondenceSup_apply] at heq
  dsimp only at heq
  have hsSup : sSup ((fun a : Fin m → ℝ => -worstCaseCellBias c X_sub a) ''
      idealCellFeasibleSet ψ Q X_sub) = -idealCellOptVal c ψ Q X_sub := by
    rw [idealCellOptVal_def]
    have himg : (fun a : Fin m → ℝ => -worstCaseCellBias c X_sub a) ''
        idealCellFeasibleSet ψ Q X_sub =
        -(worstCaseCellBias c X_sub '' idealCellFeasibleSet ψ Q X_sub) := by
      ext y
      simp only [Set.mem_image, Set.mem_neg]
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ⟨a, ha, by ring⟩
      · rintro ⟨a, ha, ha_eq⟩
        exact ⟨a, ha, by linarith⟩
    rw [himg, Real.sSup_neg]
  rw [hsSup] at heq
  exact neg_inj.mp heq

/-! ### 3. Lifted ideal contrast `a_Q^\star` and ideal good cells `𝒮_n(ε_n, C)` -/

/-- Ideal optimal contrast `a_Q^\star` lifted to `Fin n → ℝ` on cell `Q`. -/
noncomputable def idealContrastGlobal (c : ModelConstants) (hd : 0 < c.d) (r : ℕ) {q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d (ellSmooth c.β_b)))
    (Q : CellIndex c.d r) {n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin c.d)) : Fin n → ℝ :=
  finsetLiftVec (cellIndices hd r Q X)
    (idealContrastVec c ψ Q (fun k => X ((cellIndices hd r Q X).orderIsoOfFin rfl k).1))

lemma idealContrastGlobal_def (c : ModelConstants) (hd : 0 < c.d) (r : ℕ) {q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d (ellSmooth c.β_b)))
    (Q : CellIndex c.d r) {n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin c.d)) :
    idealContrastGlobal c hd r ψ Q X =
      finsetLiftVec (cellIndices hd r Q X)
        (idealContrastVec c ψ Q (fun k => X ((cellIndices hd r Q X).orderIsoOfFin rfl k).1)) := by
  rfl

lemma measurable_idealContrastGlobal (c : ModelConstants) (hd : 0 < c.d) (r : ℕ) {q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d (ellSmooth c.β_b)))
    (Q : CellIndex c.d r) (n : ℕ) :
    Measurable
      (fun X : Fin n → EuclideanSpace ℝ (Fin c.d) => idealContrastGlobal c hd r ψ Q X) := by
  refine measurable_of_cellIndices_partition hd r Q
    (fun S X => finsetLiftVec S
      (idealContrastVec c ψ Q (fun k => X ((S.orderIsoOfFin rfl k).1))))
    fun S => measurable_finsetLiftVec S ((measurable_idealContrastVec c ψ Q).comp
      (measurable_pi_iff.mpr fun k => measurable_pi_apply (S.orderIsoOfFin rfl k).1))

private lemma cellIndices_sub_mem_unitCube {d : ℕ} (hd : 0 < d) (r : ℕ) (Q : CellIndex d r)
    {n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (k : Fin (cellIndices hd r Q X).card) :
    X ((cellIndices hd r Q X).orderIsoOfFin rfl k).1 ∈ unitCube d :=
  cellSet_subset_unitCube hd r Q
    ((mem_cellIndices_iff hd r Q X _).mp ((cellIndices hd r Q X).orderIsoOfFin rfl k).2)

lemma idealContrastGlobal_unit (c : ModelConstants) (hd : 0 < c.d) (r : ℕ) {q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d (ellSmooth c.β_b)))
    (Q : CellIndex c.d r) {n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin c.d))
    (hocc : q + 1 ≤ cellOccupancy hd r Q X) :
    idealContrastGlobal c hd r ψ Q X ⬝ᵥ idealContrastGlobal c hd r ψ Q X = 1 := by
  have hm : q + 1 ≤ (cellIndices hd r Q X).card := by rwa [← cellOccupancy_def]
  have hmem := idealContrastVec_mem c ψ Q hm (cellIndices_sub_mem_unitCube hd r Q X)
  rw [idealContrastGlobal_def, finsetLiftVec_dotProduct_self]
  exact ((mem_idealCellFeasibleSet_iff _ _ _ _).mp hmem).1

lemma idealContrastGlobal_support (c : ModelConstants) (hd : 0 < c.d) (r : ℕ) {q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d (ellSmooth c.β_b)))
    (Q : CellIndex c.d r) {n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin c.d)) {i : Fin n}
    (hi : i ∉ cellIndices hd r Q X) :
    idealContrastGlobal c hd r ψ Q X i = 0 := by
  rw [idealContrastGlobal_def]
  exact finsetLiftVec_apply_notMem _ hi

lemma idealContrastGlobal_poly_dotProduct_eq_zero (c : ModelConstants) (hd : 0 < c.d) (r : ℕ)
    {q : ℕ} (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d (ellSmooth c.β_b)))
    (Q : CellIndex c.d r) {n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin c.d))
    (hocc : q + 1 ≤ cellOccupancy hd r Q X)
    {p : EuclideanSpace ℝ (Fin c.d) → ℝ} (hp : p ∈ polyDegLeSubmodule c.d (ellSmooth c.β_b)) :
    idealContrastGlobal c hd r ψ Q X ⬝ᵥ (fun i => p (normCoord Q (X i))) = 0 := by
  have hm : q + 1 ≤ (cellIndices hd r Q X).card := by rwa [← cellOccupancy_def]
  let X_sub := fun k : Fin (cellIndices hd r Q X).card =>
    X ((cellIndices hd r Q X).orderIsoOfFin rfl k).1
  have hmem := idealContrastVec_mem c ψ Q hm (cellIndices_sub_mem_unitCube hd r Q X)
  have hann := ((mem_idealCellFeasibleSet_iff _ _ _ _).mp hmem).2
  obtain ⟨coord, hcoord⟩ := mem_polyDegLeSubmodule_exists_coord ψ hp
  have hvec : (fun k => p (normCoord Q (X_sub k))) =
      designMatrix ψ (normCoord Q ∘ X_sub) *ᵥ coord := by
    ext k
    simp [Matrix.mulVec, dotProduct, designMatrix_apply, hcoord (normCoord Q (X_sub k)), mul_comm]
  rw [idealContrastGlobal_def, finsetLiftVec_dotProduct_fn,
    show (∑ k : Fin (cellIndices hd r Q X).card,
      idealContrastVec c ψ Q X_sub k * p (normCoord Q (X_sub k))) =
      idealContrastVec c ψ Q X_sub ⬝ᵥ (designMatrix ψ (normCoord Q ∘ X_sub) *ᵥ coord) by
        rw [← hvec]; rfl,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hann, zero_dotProduct]

lemma idealContrastGlobal_bias_le_optVal (c : ModelConstants) (hd : 0 < c.d) (r : ℕ) {q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d (ellSmooth c.β_b)))
    (Q : CellIndex c.d r) {n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin c.d))
    (hocc : q + 1 ≤ cellOccupancy hd r Q X) {θ : RegressionParam c.d} (hθ : InTheta c θ) :
    (idealContrastGlobal c hd r ψ Q X ⬝ᵥ (fun i => θ.f (X i))) ^ 2 ≤
      idealCellOptVal c ψ Q (fun k => X ((cellIndices hd r Q X).orderIsoOfFin rfl k).1) := by
  have hm : q + 1 ≤ (cellIndices hd r Q X).card := by rwa [← cellOccupancy_def]
  let X_sub := fun k : Fin (cellIndices hd r Q X).card =>
    X ((cellIndices hd r Q X).orderIsoOfFin rfl k).1
  have hX_cube := cellIndices_sub_mem_unitCube hd r Q X
  have hdot : idealContrastGlobal c hd r ψ Q X ⬝ᵥ (fun i => θ.f (X i)) =
      idealContrastVec c ψ Q X_sub ⬝ᵥ (fun k => θ.f (X_sub k)) := by
    rw [idealContrastGlobal_def, finsetLiftVec_dotProduct_fn]
    rfl
  rw [hdot]
  exact (theta_dotProduct_sq_le_worstCaseCellBias hθ hX_cube _).trans_eq
    (idealContrastVec_eq_idealCellOptVal c ψ Q hm hX_cube)

/-- Collection `𝒮_n(ε_n, C)` of ideal good cells (`eq:ideal-good-cells`, `m.tex:536--543`). -/
noncomputable def idealGoodCells (c : ModelConstants) (hd : 0 < c.d) (r : ℕ) {q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d (ellSmooth c.β_b)))
    {n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin c.d)) (eps C H : ℝ) : Finset (CellIndex c.d r) := by
  classical
  exact Finset.univ.filter fun Q =>
    cellOccupancy hd r Q X = q + 2 ∧
    idealCellOptVal c ψ Q (fun k => X ((cellIndices hd r Q X).orderIsoOfFin rfl k).1) ≤
      C * H ^ (2 * c.β_b) * eps ^ 2

lemma mem_idealGoodCells_iff (c : ModelConstants) (hd : 0 < c.d) (r : ℕ) {q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d (ellSmooth c.β_b)))
    {n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin c.d)) (eps C H : ℝ) (Q : CellIndex c.d r) :
    Q ∈ idealGoodCells c hd r ψ X eps C H ↔
      cellOccupancy hd r Q X = q + 2 ∧
      idealCellOptVal c ψ Q (fun k => X ((cellIndices hd r Q X).orderIsoOfFin rfl k).1) ≤
        C * H ^ (2 * c.β_b) * eps ^ 2 := by
  classical
  dsimp only [idealGoodCells]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

lemma idealContrastGlobal_bias_le (c : ModelConstants) (hd : 0 < c.d) (r : ℕ) {q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d (ellSmooth c.β_b)))
    {n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin c.d)) {eps C H : ℝ}
    {Q : CellIndex c.d r} (hQ : Q ∈ idealGoodCells c hd r ψ X eps C H)
    {θ : RegressionParam c.d} (hθ : InTheta c θ) :
    (idealContrastGlobal c hd r ψ Q X ⬝ᵥ (fun i => θ.f (X i))) ^ 2 ≤
      C * H ^ (2 * c.β_b) * eps ^ 2 := by
  rcases (mem_idealGoodCells_iff c hd r ψ X eps C H Q).mp hQ with ⟨hocc, hopt⟩
  exact (idealContrastGlobal_bias_le_optVal c hd r ψ Q X (by omega) hθ).trans hopt

private lemma measurableSet_idealCellOptVal_le (c : ModelConstants) {m q r : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d (ellSmooth c.β_b)))
    (Q : CellIndex c.d r) (_hm : q + 1 ≤ m) (B : ℝ) :
    MeasurableSet {X_sub : Fin m → EuclideanSpace ℝ (Fin c.d) |
      X_sub ∈ unitCubeConfig c.d m ∧
        worstCaseCellBias c X_sub (idealContrastVec c ψ Q X_sub) ≤ B} := by
  let K := unitCubeConfig c.d m
  have hK_meas : MeasurableSet K := measurableSet_unitCubeConfig c.d m
  let F : ↥K → ℝ := fun u => worstCaseCellBias c u.1 (idealContrastVec c ψ Q u.1)
  have hF_meas : Measurable F := by
    have hcont : Continuous (fun p : ↥K × (Fin m → ℝ) => worstCaseCellBias c p.1.1 p.2) :=
      (continuousOn_worstCaseCellBias c m).comp_continuous
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
        fun p => ⟨p.1.2, Set.mem_univ _⟩
    have hm_pair : Measurable (fun u : ↥K => (u, idealContrastVec c ψ Q u.1)) :=
      measurable_id.prodMk ((measurable_idealContrastVec c ψ Q).comp measurable_subtype_coe)
    exact hcont.measurable.comp hm_pair
  have heq : {X_sub : Fin m → EuclideanSpace ℝ (Fin c.d) |
      X_sub ∈ K ∧ worstCaseCellBias c X_sub (idealContrastVec c ψ Q X_sub) ≤ B} =
      Subtype.val '' (F ⁻¹' Set.Iic B) := by
    ext X_sub
    simp [K, F, Set.mem_image, Subtype.exists]
    tauto
  rw [heq]
  exact (MeasurableEmbedding.subtype_coe hK_meas).measurableSet_image.mpr
    (hF_meas measurableSet_Iic)

lemma measurableSet_idealGoodCells (c : ModelConstants) (hd : 0 < c.d) (r : ℕ) {q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d (ellSmooth c.β_b)))
    (n : ℕ) (eps C H : ℝ) (Q : CellIndex c.d r) :
    MeasurableSet {X : Fin n → EuclideanSpace ℝ (Fin c.d) |
      Q ∈ idealGoodCells c hd r ψ X eps C H} := by
  let B : ℝ := C * H ^ (2 * c.β_b) * eps ^ 2
  let P (S : Finset (Fin n)) (X : Fin n → EuclideanSpace ℝ (Fin c.d)) : Bool := by
    classical
    exact decide (S.card = q + 2 ∧
      (fun k => X ((S.orderIsoOfFin rfl k).1)) ∈ unitCubeConfig c.d S.card ∧
      worstCaseCellBias c (fun k => X ((S.orderIsoOfFin rfl k).1))
        (idealContrastVec c ψ Q (fun k => X ((S.orderIsoOfFin rfl k).1))) ≤ B)
  have hP : ∀ S : Finset (Fin n), Measurable (P S) := fun S => by
    apply measurable_to_countable'
    intro b
    have htrue : MeasurableSet ((P S) ⁻¹' {true}) := by
      by_cases hcard : S.card = q + 2
      · have hm : q + 1 ≤ S.card := by omega
        let subMap : (Fin n → EuclideanSpace ℝ (Fin c.d)) →
            (Fin S.card → EuclideanSpace ℝ (Fin c.d)) :=
          fun X k => X ((S.orderIsoOfFin rfl k).1)
        have hsub_meas : Measurable subMap :=
          measurable_pi_iff.mpr fun k => measurable_pi_apply (S.orderIsoOfFin rfl k).1
        have hpre : (P S) ⁻¹' {true} =
            subMap ⁻¹' {X_sub | X_sub ∈ unitCubeConfig c.d S.card ∧
              worstCaseCellBias c X_sub (idealContrastVec c ψ Q X_sub) ≤ B} := by
          ext X
          simp only [P, subMap, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq,
            decide_eq_true_eq, hcard, true_and]
        rw [hpre]
        exact (measurableSet_idealCellOptVal_le c ψ Q hm B).preimage hsub_meas
      · have hpre : (P S) ⁻¹' {true} = ∅ := by
          ext X
          simp only [P, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
            decide_eq_true_eq, hcard, false_and]
        rw [hpre]
        exact MeasurableSet.empty
    cases b
    · have hc : (P S) ⁻¹' {false} = ((P S) ⁻¹' {true})ᶜ := by ext X; simp
      rw [hc]
      exact htrue.compl
    · exact htrue
  have hfun : Measurable (fun X : Fin n → EuclideanSpace ℝ (Fin c.d) =>
      P (cellIndices hd r Q X) X) :=
    measurable_of_cellIndices_partition hd r Q P hP
  have heq : {X : Fin n → EuclideanSpace ℝ (Fin c.d) | Q ∈ idealGoodCells c hd r ψ X eps C H} =
      (fun X => P (cellIndices hd r Q X) X) ⁻¹' {true} := by
    ext X
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, P, decide_eq_true_eq]
    rw [mem_idealGoodCells_iff, cellOccupancy_def]
    constructor
    · rintro ⟨hcard, hopt⟩
      have hm : q + 1 ≤ (cellIndices hd r Q X).card := by omega
      have hcube := cellIndices_sub_mem_unitCube hd r Q X
      refine ⟨hcard, hcube, ?_⟩
      rwa [idealContrastVec_eq_idealCellOptVal c ψ Q hm hcube]
    · rintro ⟨hcard, hcube, hopt⟩
      have hm : q + 1 ≤ (cellIndices hd r Q X).card := by omega
      refine ⟨hcard, ?_⟩
      rwa [← idealContrastVec_eq_idealCellOptVal c ψ Q hm hcube]
  rw [heq]
  exact hfun (measurableSet_singleton true)

lemma measurable_idealGoodCells (c : ModelConstants) (hd : 0 < c.d) (r : ℕ) {q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d (ellSmooth c.β_b)))
    (n : ℕ) (eps C H : ℝ) :
    Measurable (fun X : Fin n → EuclideanSpace ℝ (Fin c.d) =>
      idealGoodCells c hd r ψ X eps C H) := by
  refine measurable_to_countable' fun S => ?_
  have hpre : (fun X : Fin n → EuclideanSpace ℝ (Fin c.d) =>
      idealGoodCells c hd r ψ X eps C H) ⁻¹' {S} =
      (⋂ Q ∈ S, {X | Q ∈ idealGoodCells c hd r ψ X eps C H}) ∩
        (⋂ Q ∈ Sᶜ, {X | Q ∉ idealGoodCells c hd r ψ X eps C H}) := by
    ext X
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq, Finset.mem_compl, Finset.ext_iff]
    constructor
    · intro h
      exact ⟨fun Q hQ => (h Q).mpr hQ, fun Q hQ hm => hQ ((h Q).mp hm)⟩
    · rintro ⟨h1, h2⟩ Q
      exact ⟨fun hm => by_contra fun hn => h2 Q hn hm, fun hQ => h1 Q hQ⟩
  rw [hpre]
  refine (MeasurableSet.biInter S.countable_toSet fun Q _ =>
    measurableSet_idealGoodCells c hd r ψ n eps C H Q).inter ?_
  exact MeasurableSet.biInter Sᶜ.countable_toSet fun Q _ =>
    (measurableSet_idealGoodCells c hd r ψ n eps C H Q).compl

lemma measurable_idealGoodCells_card (c : ModelConstants) (hd : 0 < c.d) (r : ℕ) {q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d (ellSmooth c.β_b)))
    (n : ℕ) (eps C H : ℝ) :
    Measurable (fun X : Fin n → EuclideanSpace ℝ (Fin c.d) =>
      (idealGoodCells c hd r ψ X eps C H).card) := by
  have heq : (fun X : Fin n → EuclideanSpace ℝ (Fin c.d) =>
      (idealGoodCells c hd r ψ X eps C H).card) =
      fun X => ∑ Q : CellIndex c.d r,
        @ite ℕ (Q ∈ idealGoodCells c hd r ψ X eps C H) (Classical.propDecidable _) 1 0 := by
    ext X
    classical
    rw [show (idealGoodCells c hd r ψ X eps C H).card =
        (Finset.univ.filter fun Q => Q ∈ idealGoodCells c hd r ψ X eps C H).card by
      congr 1; ext Q; simp]
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun Q _ => ?_
    by_cases hQ : Q ∈ idealGoodCells c hd r ψ X eps C H <;> simp [hQ]
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun Q _ =>
    Measurable.ite (measurableSet_idealGoodCells c hd r ψ n eps C H Q)
      measurable_const measurable_const

/-! ### 4. Conditional MSE bound for disjoint cell averages (`lem:cell-average-risk`) -/

/-- Conditional mean-squared-error bound for the average of disjoint cellwise quadratic contrasts
(`lem:cell-average-risk`, `m.tex:1508--1542`). -/
theorem cell_average_cond_mse_le (c : ModelConstants) (hd : 0 < c.d)
    {θ : RegressionParam c.d} (hθ : InTheta c θ) {n r q : ℕ}
    (𝒟 : (Fin n → EuclideanSpace ℝ (Fin c.d)) → Finset (CellIndex c.d r))
    (a_Q : CellIndex c.d r → (Fin n → EuclideanSpace ℝ (Fin c.d)) → Fin n → ℝ)
    {B_n m_n : ℝ} (_hBn : 0 ≤ B_n) (hm_pos : 0 < m_n)
    (x : Fin n → EuclideanSpace ℝ (Fin c.d))
    (hx_cube : ∀ i : Fin n, x i ∈ unitCube c.d)
    (herr : ∀ i : Fin n, ErrorMomentsAt c.M4 θ.sigmaSq θ.Q (x i))
    (hcard_ge : m_n ≤ ((𝒟 x).card : ℝ))
    (hcells : ∀ Q ∈ 𝒟 x,
      cellOccupancy hd r Q x = q + 2 ∧
      (∀ i ∉ cellIndices hd r Q x, a_Q Q x i = 0) ∧
      a_Q Q x ⬝ᵥ a_Q Q x = 1 ∧
      (a_Q Q x ⬝ᵥ (fun i => θ.f (x i))) ^ 2 ≤ B_n) :
    ∫ ε : Fin n → ℝ,
        ((((𝒟 x).card : ℝ)⁻¹ *
          ∑ Q ∈ 𝒟 x, (a_Q Q x ⬝ᵥ (fun i => θ.f (x i) + ε i)) ^ 2) - θ.sigmaSq) ^ 2
          ∂(errorPiKernel θ.Q n x) ≤
      B_n ^ 2 + (8 * c.vMax * c.L ^ 2 * ((q : ℝ) + 2) + 4 * c.M4) / m_n := by
  have hd_pos : 0 < ((𝒟 x).card : ℝ) := lt_of_lt_of_le hm_pos hcard_ge
  have hd_ne : ((𝒟 x).card : ℝ) ≠ 0 := hd_pos.ne'
  let fVec : Fin n → ℝ := fun i => θ.f (x i)
  let A : Matrix (Fin n) (Fin n) ℝ :=
    ((𝒟 x).card : ℝ)⁻¹ • ∑ Q ∈ 𝒟 x, Matrix.vecMulVec (a_Q Q x) (a_Q Q x)
  have hA_sym : A.IsSymm := by
    ext i j
    simp only [A, Matrix.transpose_apply, Matrix.smul_apply, Matrix.sum_apply,
      Matrix.vecMulVec_apply, smul_eq_mul]
    congr 1
    exact Finset.sum_congr rfl fun Q _ => mul_comm _ _
  have hA_quad : ∀ v : Fin n → ℝ,
      ∑ i, ∑ j, A i j * v i * v j =
        ((𝒟 x).card : ℝ)⁻¹ * ∑ Q ∈ 𝒟 x, (a_Q Q x ⬝ᵥ v) ^ 2 := by
    intro v
    have h1 : ∀ i j : Fin n, A i j * v i * v j =
        ((𝒟 x).card : ℝ)⁻¹ * ∑ Q ∈ 𝒟 x, (a_Q Q x i * v i) * (a_Q Q x j * v j) := fun i j => by
      simp only [A, Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, smul_eq_mul]
      rw [mul_assoc _ (v i) (v j), mul_assoc ((𝒟 x).card : ℝ)⁻¹]
      refine congrArg (((𝒟 x).card : ℝ)⁻¹ * ·) ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun Q _ => by ring
    simp_rw [h1, ← Finset.mul_sum]
    congr 1
    calc
      ∑ i, ∑ j, ∑ Q ∈ 𝒟 x, (a_Q Q x i * v i) * (a_Q Q x j * v j)
          = ∑ i, ∑ Q ∈ 𝒟 x, ∑ j, (a_Q Q x i * v i) * (a_Q Q x j * v j) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ Q ∈ 𝒟 x, ∑ i, ∑ j, (a_Q Q x i * v i) * (a_Q Q x j * v j) := Finset.sum_comm
      _ = ∑ Q ∈ 𝒟 x, (a_Q Q x ⬝ᵥ v) ^ 2 := by
          refine Finset.sum_congr rfl fun Q _ => ?_
          rw [sq, dotProduct, Finset.sum_mul_sum]
  have hA_tr : A.trace = 1 := by
    calc
      A.trace = ∑ i : Fin n, ((𝒟 x).card : ℝ)⁻¹ * ∑ Q ∈ 𝒟 x, a_Q Q x i * a_Q Q x i := by
        simp only [Matrix.trace, Matrix.diag_apply, A, Matrix.smul_apply, Matrix.sum_apply,
          Matrix.vecMulVec_apply, smul_eq_mul]
      _ = ((𝒟 x).card : ℝ)⁻¹ * ∑ Q ∈ 𝒟 x, (a_Q Q x ⬝ᵥ a_Q Q x) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        rfl
      _ = ((𝒟 x).card : ℝ)⁻¹ * ∑ _Q ∈ 𝒟 x, (1 : ℝ) := by
        congr 1
        exact Finset.sum_congr rfl fun Q hQ => (hcells Q hQ).2.2.1
      _ = 1 := by simp [inv_mul_cancel₀ hd_ne]
  have hdisj_dot : ∀ Q₁ ∈ 𝒟 x, ∀ Q₂ ∈ 𝒟 x, Q₁ ≠ Q₂ → a_Q Q₁ x ⬝ᵥ a_Q Q₂ x = 0 := by
    intro Q₁ hQ₁ Q₂ hQ₂ hne
    refine Finset.sum_eq_zero fun i _ => ?_
    have hdisj := pairwise_disjoint_cellIndices hd r x (Set.mem_univ Q₁) (Set.mem_univ Q₂) hne
    by_cases hi₁ : i ∈ cellIndices hd r Q₁ x
    · have hi₂ : i ∉ cellIndices hd r Q₂ x := Finset.disjoint_left.mp hdisj hi₁
      rw [(hcells Q₂ hQ₂).2.1 i hi₂, mul_zero]
    · rw [(hcells Q₁ hQ₁).2.1 i hi₁, zero_mul]
  have hAA_eq : A * A = ((𝒟 x).card : ℝ)⁻¹ • A := by
    ext i j
    simp only [A, Matrix.mul_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
      smul_eq_mul]
    calc
      ∑ k : Fin n, (((𝒟 x).card : ℝ)⁻¹ * ∑ Q₁ ∈ 𝒟 x, a_Q Q₁ x i * a_Q Q₁ x k) *
          (((𝒟 x).card : ℝ)⁻¹ * ∑ Q₂ ∈ 𝒟 x, a_Q Q₂ x k * a_Q Q₂ x j)
          = ((𝒟 x).card : ℝ)⁻¹ * ((𝒟 x).card : ℝ)⁻¹ *
              ∑ Q₁ ∈ 𝒟 x, ∑ Q₂ ∈ 𝒟 x,
                (a_Q Q₁ x ⬝ᵥ a_Q Q₂ x) * (a_Q Q₁ x i * a_Q Q₂ x j) := by
            have hterm : ∀ k : Fin n,
                (((𝒟 x).card : ℝ)⁻¹ * ∑ Q₁ ∈ 𝒟 x, a_Q Q₁ x i * a_Q Q₁ x k) *
                  (((𝒟 x).card : ℝ)⁻¹ * ∑ Q₂ ∈ 𝒟 x, a_Q Q₂ x k * a_Q Q₂ x j) =
                ((𝒟 x).card : ℝ)⁻¹ * ((𝒟 x).card : ℝ)⁻¹ *
                  ∑ Q₁ ∈ 𝒟 x, ∑ Q₂ ∈ 𝒟 x,
                    (a_Q Q₁ x k * a_Q Q₂ x k) * (a_Q Q₁ x i * a_Q Q₂ x j) := fun k => by
              rw [mul_mul_mul_comm, Finset.sum_mul_sum]
              refine congrArg (_ * ·) (Finset.sum_congr rfl fun Q₁ _ =>
                Finset.sum_congr rfl fun Q₂ _ => by ring)
            simp_rw [hterm, ← Finset.mul_sum]
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun Q₁ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun Q₂ _ => ?_
            rw [← Finset.sum_mul, dotProduct]
      _ = ((𝒟 x).card : ℝ)⁻¹ * ((𝒟 x).card : ℝ)⁻¹ * ∑ Q₁ ∈ 𝒟 x, a_Q Q₁ x i * a_Q Q₁ x j := by
            congr 1
            refine Finset.sum_congr rfl fun Q₁ hQ₁ => ?_
            rw [Finset.sum_eq_single Q₁]
            · rw [(hcells Q₁ hQ₁).2.2.1, one_mul]
            · intro Q₂ hQ₂ hne
              rw [hdisj_dot Q₁ hQ₁ Q₂ hQ₂ hne.symm, zero_mul]
            · intro hnot
              exact False.elim (hnot hQ₁)
      _ = ((𝒟 x).card : ℝ)⁻¹ * (((𝒟 x).card : ℝ)⁻¹ * ∑ Q ∈ 𝒟 x, a_Q Q x i * a_Q Q x j) := by
            ring
  have hAA_tr : (A * A).trace = ((𝒟 x).card : ℝ)⁻¹ := by
    rw [hAA_eq, Matrix.trace_smul, hA_tr, smul_eq_mul, mul_one]
  have hB_le : ∑ i, ∑ j, A i j * fVec i * fVec j ≤ B_n := by
    rw [hA_quad fVec]
    calc
      ((𝒟 x).card : ℝ)⁻¹ * ∑ Q ∈ 𝒟 x, (a_Q Q x ⬝ᵥ fVec) ^ 2
          ≤ ((𝒟 x).card : ℝ)⁻¹ * ∑ _Q ∈ 𝒟 x, B_n := by
            gcongr with Q hQ
            exact (hcells Q hQ).2.2.2
      _ = B_n := by simp [inv_mul_cancel_left₀ hd_ne]
  have hB_nn : 0 ≤ ∑ i, ∑ j, A i j * fVec i * fVec j := by
    rw [hA_quad fVec]
    exact mul_nonneg (inv_nonneg.mpr hd_pos.le) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hbias_sq : (∑ i, ∑ j, A i j * fVec i * fVec j) ^ 2 ≤ B_n ^ 2 :=
    pow_le_pow_left₀ hB_nn hB_le 2
  have hQ_norm_le : ∀ Q ∈ 𝒟 x, (a_Q Q x ⬝ᵥ fVec) ^ 2 ≤ c.L ^ 2 * ((q : ℝ) + 2) := by
    intro Q hQ
    have ha_supp : a_Q Q x ⬝ᵥ fVec = ∑ i ∈ cellIndices hd r Q x, a_Q Q x i * fVec i := by
      rw [dotProduct, ← Finset.sum_sdiff (Finset.subset_univ (cellIndices hd r Q x))]
      have hz : ∑ i ∈ Finset.univ \ cellIndices hd r Q x, a_Q Q x i * fVec i = 0 :=
        Finset.sum_eq_zero fun i hi => by
          rw [(hcells Q hQ).2.1 i (Finset.mem_sdiff.mp hi).2, zero_mul]
      rw [hz, zero_add]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (cellIndices hd r Q x) (a_Q Q x) fVec
    have ha_sq : ∑ i ∈ cellIndices hd r Q x, a_Q Q x i ^ 2 ≤ 1 := by
      rw [← (hcells Q hQ).2.2.1, dotProduct]
      calc
        ∑ i ∈ cellIndices hd r Q x, a_Q Q x i ^ 2
            = ∑ i ∈ cellIndices hd r Q x, a_Q Q x i * a_Q Q x i := by
              refine Finset.sum_congr rfl fun i _ => sq _
        _ ≤ ∑ i : Fin n, a_Q Q x i * a_Q Q x i :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
              mul_self_nonneg _
    have hf_sq : ∑ i ∈ cellIndices hd r Q x, fVec i ^ 2 ≤ ((q : ℝ) + 2) * c.L ^ 2 := by
      calc
        ∑ i ∈ cellIndices hd r Q x, fVec i ^ 2 ≤ ∑ _i ∈ cellIndices hd r Q x, c.L ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [← sq_abs (fVec i)]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_f_le_of_inTheta hθ (hx_cube i)) 2
        _ = ((cellIndices hd r Q x).card : ℝ) * c.L ^ 2 := by simp
        _ = ((q : ℝ) + 2) * c.L ^ 2 := by
            have hc : (cellIndices hd r Q x).card = q + 2 := by
              rw [← cellOccupancy_def]
              exact (hcells Q hQ).1
            rw [hc]
            push_cast
            ring
    rw [ha_supp]
    calc
      (∑ i ∈ cellIndices hd r Q x, a_Q Q x i * fVec i) ^ 2
          ≤ (∑ i ∈ cellIndices hd r Q x, a_Q Q x i ^ 2) *
              ∑ i ∈ cellIndices hd r Q x, fVec i ^ 2 := hcs
      _ ≤ 1 * (((q : ℝ) + 2) * c.L ^ 2) :=
          mul_le_mul ha_sq hf_sq (Finset.sum_nonneg fun _ _ => sq_nonneg _) zero_le_one
      _ = c.L ^ 2 * ((q : ℝ) + 2) := by ring
  have hAf_sq : ∑ i, (∑ j, A i j * fVec j) ^ 2 = ∑ r, ∑ s, (A * A) r s * fVec r * fVec s := by
    calc
      ∑ i, (∑ j, A i j * fVec j) ^ 2
          = ∑ i, (∑ r, A i r * fVec r) * (∑ s, A i s * fVec s) :=
            Finset.sum_congr rfl fun i _ => sq _
      _ = ∑ r, ∑ s, (∑ i, A r i * A i s) * fVec r * fVec s := by
            simp only [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => ?_
            rw [hA_sym.apply i r]
            ring
      _ = ∑ r, ∑ s, (A * A) r s * fVec r * fVec s := by
            simp only [Matrix.mul_apply, Finset.sum_mul]
  have hAf_le : ∑ i, (∑ j, A i j * fVec j) ^ 2 ≤ c.L ^ 2 * ((q : ℝ) + 2) / m_n := by
    rw [hAf_sq, hAA_eq]
    have hsm : (∑ r, ∑ s, (((𝒟 x).card : ℝ)⁻¹ • A) r s * fVec r * fVec s) =
        ((𝒟 x).card : ℝ)⁻¹ * ∑ r, ∑ s, A r s * fVec r * fVec s := by
      simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    rw [hsm, hA_quad fVec]
    have havg : ((𝒟 x).card : ℝ)⁻¹ * ∑ Q ∈ 𝒟 x, (a_Q Q x ⬝ᵥ fVec) ^ 2 ≤
        c.L ^ 2 * ((q : ℝ) + 2) := by
      calc
        ((𝒟 x).card : ℝ)⁻¹ * ∑ Q ∈ 𝒟 x, (a_Q Q x ⬝ᵥ fVec) ^ 2
            ≤ ((𝒟 x).card : ℝ)⁻¹ * ∑ _Q ∈ 𝒟 x, c.L ^ 2 * ((q : ℝ) + 2) := by
              gcongr with Q hQ
              exact hQ_norm_le Q hQ
        _ = c.L ^ 2 * ((q : ℝ) + 2) := by simp [inv_mul_cancel_left₀ hd_ne]
    calc
      ((𝒟 x).card : ℝ)⁻¹ * (((𝒟 x).card : ℝ)⁻¹ * ∑ Q ∈ 𝒟 x, (a_Q Q x ⬝ᵥ fVec) ^ 2)
          ≤ ((𝒟 x).card : ℝ)⁻¹ * (c.L ^ 2 * ((q : ℝ) + 2)) := by
            gcongr
      _ ≤ m_n⁻¹ * (c.L ^ 2 * ((q : ℝ) + 2)) := by
            have hinv : ((𝒟 x).card : ℝ)⁻¹ ≤ m_n⁻¹ := inv_anti₀ hm_pos hcard_ge
            exact mul_le_mul_of_nonneg_right hinv (by positivity)
      _ = c.L ^ 2 * ((q : ℝ) + 2) / m_n := by rw [div_eq_mul_inv, mul_comm]
  have h_isProb : ∀ i : Fin n, IsProbabilityMeasure (θ.Q (x i)) := fun i =>
    θ.isMarkovKernel_Q.isProbabilityMeasure (x i)
  have hm0 : ∀ i : Fin n, ∫ u, u ∂(θ.Q (x i)) = 0 := fun i =>
    (ErrorMomentsAt_def c.M4 θ.sigmaSq θ.Q (x i)).mp (herr i) |>.1
  have hm2 : ∀ i : Fin n, ∫ u, u ^ 2 ∂(θ.Q (x i)) = θ.sigmaSq := fun i =>
    (ErrorMomentsAt_def c.M4 θ.sigmaSq θ.Q (x i)).mp (herr i) |>.2.1
  have hm4_int : ∀ i : Fin n, Integrable (fun u : ℝ => u ^ 4) (θ.Q (x i)) := fun i =>
    (ErrorMomentsAt_def c.M4 θ.sigmaSq θ.Q (x i)).mp (herr i) |>.2.2.1
  have hsq4 : ∀ i : Fin n, ∫ u, (u ^ 2 - θ.sigmaSq) ^ 2 ∂(θ.Q (x i)) ≤ c.M4 := fun i =>
    (herr i).integral_sq_sub_sq_le (h_isProb i)
  rw [InTheta_def] at hθ
  have hsig_nn : 0 ≤ θ.sigmaSq := c.zero_lt_vMin.le.trans hθ.2.2.1
  have hsig_le : θ.sigmaSq ≤ c.vMax := hθ.2.2.2.1
  have hsig4 : θ.sigmaSq ^ 2 ≤ c.M4 :=
    (pow_le_pow_left₀ hsig_nn hsig_le 2).trans c.vMax_sq_lt_M4.le
  have hmse := integral_pi_affine_quadForm_mse_le hm0 hm2 hm4_int hsq4 c.zero_lt_M4.le hsig4
    hA_sym hA_tr fVec
  rw [← errorPiKernel_apply θ.Q θ.isMarkovKernel_Q n x] at hmse
  have heq_int : (fun ε : Fin n → ℝ =>
      ((((𝒟 x).card : ℝ)⁻¹ *
        ∑ Q ∈ 𝒟 x, (a_Q Q x ⬝ᵥ (fun i => θ.f (x i) + ε i)) ^ 2) - θ.sigmaSq) ^ 2) =
      fun ε : Fin n → ℝ =>
        ((∑ i, ∑ j, A i j * (fVec i + ε i) * (fVec j + ε j)) - θ.sigmaSq) ^ 2 := by
    ext ε
    rw [hA_quad (fun i => fVec i + ε i)]
  rw [heq_int]
  refine hmse.trans ?_
  have hinv_le : ((𝒟 x).card : ℝ)⁻¹ ≤ m_n⁻¹ := inv_anti₀ hm_pos hcard_ge
  have hvmax_nn : 0 ≤ c.vMax := hsig_nn.trans hsig_le
  calc
    (∑ i, ∑ j, A i j * fVec i * fVec j) ^ 2 +
        8 * θ.sigmaSq * ∑ i, (∑ j, A i j * fVec j) ^ 2 + 4 * c.M4 * (A * A).trace
        ≤ B_n ^ 2 + 8 * c.vMax * (c.L ^ 2 * ((q : ℝ) + 2) / m_n) + 4 * c.M4 * m_n⁻¹ := by
          have h1 : (∑ i, ∑ j, A i j * fVec i * fVec j) ^ 2 ≤ B_n ^ 2 := hbias_sq
          have h2 : 8 * θ.sigmaSq * ∑ i, (∑ j, A i j * fVec j) ^ 2 ≤
              8 * c.vMax * (c.L ^ 2 * ((q : ℝ) + 2) / m_n) := by
            have hsum_nn : 0 ≤ ∑ i, (∑ j, A i j * fVec j) ^ 2 :=
              Finset.sum_nonneg fun _ _ => sq_nonneg _
            exact mul_le_mul (mul_le_mul_of_nonneg_left hsig_le (by norm_num)) hAf_le
              hsum_nn (by positivity)
          have h3 : 4 * c.M4 * (A * A).trace ≤ 4 * c.M4 * m_n⁻¹ := by
            rw [hAA_tr]
            exact mul_le_mul_of_nonneg_left hinv_le (by linarith [c.zero_lt_M4])
          linarith
    _ = B_n ^ 2 + (8 * c.vMax * c.L ^ 2 * ((q : ℝ) + 2) + 4 * c.M4) / m_n := by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          ring

end Papers.arxiv_2609_08783


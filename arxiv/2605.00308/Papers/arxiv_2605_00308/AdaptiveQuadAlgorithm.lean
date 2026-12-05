module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santiago Badia, Kishore Nori, "Adaptive
   anisotropic composite quadratures for residual minimisation in neural PDE approximations",
   arXiv:2605.00308, https://arxiv.org/abs/2605.00308. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_00308.AnisotropicRefinement

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Global Anisotropic Bisection Algorithm and Composite Convergence

Formalization of Section 4.4 (`\label{sec:adaptive-quad-algo}`,
`adaptive-quad.tex:255–321`) of `arXiv:2605.00308`:

* `IsBoxPartition`, `integral_openSet_eq_sum_of_isBoxPartition`, `isBoxPartition_bisect`:
  finite non-overlapping positive hyperrectangle partitions of $K_0$, exact integral additivity,
  and partition preservation with $\lvert \mathcal{T}' \rvert = \lvert \mathcal{T} \rvert + 1$
  under anisotropic coordinate bisection.
* `AdaptiveQuadIter`, `adaptQuadInit`, `markedCell`, `markedAxis`, `adaptQuadRefineStep`,
  `adaptQuadStopCrit`, `adaptQuadRun`, `adaptQuadRun_invariant`, `adaptQuadRun_rel_pert`:
  the bisection-based $h$-adaptive quadrature state and loop,
  maintaining exact running sums $S$ and $E$ via local child updates and delivering global `(A1)`
  upon stopping under `(A1')`.
* `uniformSubCell`, `uniformBoxGrid`, `uniformGaussLegendre_tendsto`, `anisotropicSubCell`,
  `anisotropicAxisGrid`, `anisotropicGaussLegendre_tendsto`,
  `anisotropicGaussLegendre_single_axis_witness`: convergence of composite tensor-product
  Gauss–Legendre quadrature under uniform dyadic refinement ($2^{d m}$ cells, rate
  $\mathcal{O}(2^{-m(p+1)})$) and single-axis anisotropic refinement ($2^m$ cells, rate
  $\mathcal{O}(2^{-m(2k+2)})$).

## Source correspondence

* `adaptive-quad.tex`, Section 4.4
  (`\label{sec:adaptive-quad-algo}`, `lines 255–321`):
  - Algorithm 1 (`\label{alg:h-adapt-quad}`, `lines 261–302`): `IsBoxPartition`,
    `isBoxPartition_bisect`, `AdaptiveQuadIter`, `adaptQuadInit`, `markedCell`, `markedAxis`,
    `adaptQuadRefineStep`, `adaptQuadStopCrit`, `adaptQuadRun`, `adaptQuadRun_invariant`,
    `adaptQuadRun_rel_pert`.
  - Uniform and anisotropic convergence (`lines 314–317`): `uniformBoxGrid`,
    `uniformGaussLegendre_tendsto`, `anisotropicAxisGrid`, `anisotropicGaussLegendre_tendsto`,
    `anisotropicGaussLegendre_single_axis_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_00308

open MeasureTheory

/-! ### Adaptive refinement algorithm (`alg:h-adapt-quad`) -/

section AdaptiveAlgorithm

/-- Non-overlapping finite box partition of `K₀` into positive axis-aligned boxes. -/
def IsBoxPartition {d : ℕ} (K₀ : AxisBox d) (T : Finset (AxisBox d)) : Prop :=
  T.Nonempty ∧ (∀ K ∈ T, K.IsPositive) ∧
    Set.Pairwise (T : Set (AxisBox d)) (Function.onFun Disjoint AxisBox.openSet) ∧
    (⋃ K ∈ T, K.set) = K₀.set
theorem isBoxPartition_def {d : ℕ} (K₀ : AxisBox d) (T : Finset (AxisBox d)) :
    IsBoxPartition K₀ T = (T.Nonempty ∧ (∀ K ∈ T, K.IsPositive) ∧
      Set.Pairwise (T : Set (AxisBox d)) (Function.onFun Disjoint AxisBox.openSet) ∧
      (⋃ K ∈ T, K.set) = K₀.set) := rfl
@[simp, grind =] theorem isBoxPartition_iff {d : ℕ} {K₀ : AxisBox d} {T : Finset (AxisBox d)} :
    IsBoxPartition K₀ T ↔ T.Nonempty ∧ (∀ K ∈ T, K.IsPositive) ∧
      Set.Pairwise (T : Set (AxisBox d)) (Function.onFun Disjoint AxisBox.openSet) ∧
      (⋃ K ∈ T, K.set) = K₀.set := Iff.rfl

theorem set_subset_of_isBoxPartition {d : ℕ} {K₀ : AxisBox d} {T : Finset (AxisBox d)}
    (hT : IsBoxPartition K₀ T) {K : AxisBox d} (hK : K ∈ T) : K.set ⊆ K₀.set :=
  hT.2.2.2 ▸ Set.subset_biUnion_of_mem hK

theorem openSet_subset_of_isBoxPartition {d : ℕ} {K₀ : AxisBox d} {T : Finset (AxisBox d)}
    (hT : IsBoxPartition K₀ T) {K : AxisBox d} (hK : K ∈ T) : K.openSet ⊆ K₀.openSet := by
  intro x hx; have hmem := set_subset_of_isBoxPartition hT hK
  refine AxisBox.mem_openSet_iff.mpr fun i ↦ ?_
  have hxi := (AxisBox.mem_openSet_iff.mp hx) i
  have hlow := (AxisBox.mem_set_iff.mp (hmem ((AxisBox.mem_set_iff (x := WithLp.toLp 2 K.lower)).mpr
    fun m ↦ ⟨le_rfl, K.lower_le m⟩))) i
  have hupp := (AxisBox.mem_set_iff.mp (hmem ((AxisBox.mem_set_iff (x := WithLp.toLp 2 K.upper)).mpr
    fun m ↦ ⟨K.lower_le m, le_rfl⟩))) i
  exact ⟨lt_of_le_of_lt hlow.1 hxi.1, lt_of_lt_of_le hxi.2 hupp.2⟩

theorem isBoxPartition_singleton {d : ℕ} {K₀ : AxisBox d} (hK₀ : K₀.IsPositive) :
    IsBoxPartition K₀ {K₀} :=
  ⟨Finset.singleton_nonempty K₀, fun _ hK ↦ Finset.mem_singleton.mp hK ▸ hK₀, by simp, by simp⟩

/-- Integral additivity over any `IsBoxPartition K₀ T`. -/
theorem integral_openSet_eq_sum_of_isBoxPartition {d : ℕ} {K₀ : AxisBox d}
    {T : Finset (AxisBox d)} (hT : IsBoxPartition K₀ T)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IntegrableOn f K₀.set volume) :
    (∫ x in K₀.openSet, f x) = ∑ K ∈ T, ∫ x in K.openSet, f x := by
  have hae_u : (⋃ K ∈ T, K.openSet) =ᵐ[volume] (⋃ K ∈ T, K.set) := by
    refine measure_symmDiff_eq_zero_iff.mp ?_
    rw [symmDiff_def, Set.sdiff_eq_empty.mpr (Set.iUnion₂_mono fun K _ ↦
      AxisBox.openSet_subset_set K), Set.empty_union]
    refine measure_mono_null (fun x ⟨hxS, hxU⟩ ↦ ?_) (measure_iUnion_null_iff.mpr fun K : T ↦
      measure_mono_null Set.subset_union_right
        (measure_symmDiff_eq_zero_iff.mpr (Quadrature.openBox_ae_eq_closedBox K.1.lower_le)))
    obtain ⟨K, hKT, hxK⟩ := Set.mem_iUnion₂.mp hxS
    exact Set.mem_iUnion.mpr ⟨⟨K, hKT⟩, hxK, fun hxO ↦ hxU (Set.mem_iUnion₂.mpr ⟨K, hKT, hxO⟩)⟩
  rw [AxisBox.openSet_def, setIntegral_congr_set (Quadrature.openBox_ae_eq_closedBox K₀.lower_le),
    ← AxisBox.set_def, ← hT.2.2.2, ← setIntegral_congr_set hae_u]
  exact integral_biUnion_finset T (fun _ _ ↦ (FiniteElement.openBox _ _).isOpen.measurableSet)
    hT.2.2.1 fun K hK ↦
    hf.mono_set ((AxisBox.openSet_subset_set K).trans (set_subset_of_isBoxPartition hT hK))

private lemma disjoint_erase_children {d : ℕ} {K₀ K : AxisBox d} {T : Finset (AxisBox d)}
    (hT : IsBoxPartition K₀ T) (hK : K ∈ T) (j : Fin d) :
    Disjoint (T.erase K) {K.bisectMinus j, K.bisectPlus j} := by
  have hKpos := hT.2.1 K hK; rw [Finset.disjoint_right]; rintro B hB hBer
  have not_mem : ∀ {C : AxisBox d}, C ≠ K → C.IsPositive → C.openSet ⊆ K.openSet → C ∉ T :=
    fun {C} hne hpos hsub hCT ↦ let ⟨x, hx⟩ := C.nonempty_openSet hpos
      Set.notMem_empty x ((Set.disjoint_iff.mp (hT.2.2.1 hCT hK hne)) ⟨hx, hsub hx⟩)
  rcases Finset.mem_insert.mp hB with rfl | hB'
  · exact not_mem
      (fun h ↦ by have hu := congrFun (congrArg AxisBox.upper h) j; simp at hu; linarith [hKpos j])
      (isPositive_bisectMinus hKpos j) (openSet_bisectMinus_subset K j)
      (Finset.mem_of_mem_erase hBer)
  · obtain rfl := Finset.mem_singleton.mp hB'
    exact not_mem
      (fun h ↦ by have hl := congrFun (congrArg AxisBox.lower h) j; simp at hl; linarith [hKpos j])
      (isPositive_bisectPlus hKpos j) (openSet_bisectPlus_subset K j)
      (Finset.mem_of_mem_erase hBer)

/-- Bisecting `K ∈ T` along `j` preserves `IsBoxPartition K₀` and increases cardinality by `1`. -/
theorem isBoxPartition_bisect {d : ℕ} {K₀ K : AxisBox d} {T : Finset (AxisBox d)}
    (hT : IsBoxPartition K₀ T) (hK : K ∈ T) (j : Fin d) :
    let T' := (T.erase K) ∪ {K.bisectMinus j, K.bisectPlus j}
    IsBoxPartition K₀ T' ∧ T'.card = T.card + 1 := by
  intro T'; have hKpos := hT.2.1 K hK
  refine ⟨⟨⟨K.bisectMinus j, by simp [T']⟩, fun B hB ↦ ?_, fun A hA B hB hAB ↦ ?_, ?_⟩, ?_⟩
  · simp only [T', Finset.mem_union, Finset.mem_erase, Finset.mem_insert,
      Finset.mem_singleton] at hB
    rcases hB with ⟨_, hBT⟩ | rfl | rfl
    exacts [hT.2.1 B hBT, isPositive_bisectMinus hKpos j, isPositive_bisectPlus hKpos j]
  · simp only [T', Finset.coe_union, Finset.coe_erase, Finset.coe_insert, Finset.coe_singleton,
      Set.mem_union, Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff,
      Set.mem_insert_iff] at hA hB
    rcases hA with ⟨hAT, hAK⟩ | rfl | rfl <;> rcases hB with ⟨hBT, hBK⟩ | rfl | rfl
    exacts [hT.2.2.1 hAT hBT hAB, (hT.2.2.1 hAT hK hAK).mono_right (openSet_bisectMinus_subset K j),
      (hT.2.2.1 hAT hK hAK).mono_right (openSet_bisectPlus_subset K j),
      (hT.2.2.1 hK hBT (Ne.symm hBK)).mono_left (openSet_bisectMinus_subset K j), absurd rfl hAB,
      openSet_bisectMinus_disjoint_openSet_bisectPlus K j,
      (hT.2.2.1 hK hBT (Ne.symm hBK)).mono_left (openSet_bisectPlus_subset K j),
      (openSet_bisectMinus_disjoint_openSet_bisectPlus K j).symm, absurd rfl hAB]
  · rw [← hT.2.2.2]; ext x; simp only [T', Set.mem_iUnion, Finset.mem_union, Finset.mem_erase,
      Finset.mem_insert, Finset.mem_singleton, exists_prop]
    refine ⟨fun ⟨B, hB, hx⟩ ↦ ?_, fun ⟨B, hBT, hx⟩ ↦ ?_⟩
    · rcases hB with ⟨_, hBT⟩ | rfl | rfl
      exacts [⟨B, hBT, hx⟩, ⟨K, hK, set_bisectMinus_subset K j hx⟩,
        ⟨K, hK, set_bisectPlus_subset K j hx⟩]
    · by_cases hBK : B = K
      · subst hBK; rw [← set_bisectMinus_union_set_bisectPlus B j] at hx
        rcases hx with hm | hp
        exacts [⟨B.bisectMinus j, Or.inr (Or.inl rfl), hm⟩,
          ⟨B.bisectPlus j, Or.inr (Or.inr rfl), hp⟩]
      · exact ⟨B, Or.inl ⟨hBK, hBT⟩, hx⟩
  · dsimp [T']; rw [Finset.card_union_of_disjoint (disjoint_erase_children hT hK j),
      Finset.card_pair (bisectMinus_ne_bisectPlus (hKpos j)), Finset.card_erase_of_mem hK]
    have h1 : 1 ≤ T.card := Finset.card_pos.mpr ⟨K, hK⟩; omega

/-- Iteration record `(T, S, E)` of `alg:h-adapt-quad`. -/
@[ext] structure AdaptiveQuadIter (d : ℕ) where
  /-- Current finite partition `T` of axis-aligned boxes. -/
  partition : Finset (AxisBox d)
  /-- Running composite primal quadrature estimate `S = ∑_{K ∈ T} Q_K`. -/
  integralEst : ℝ
  /-- Running global quadrature error indicator `E = ∑_{K ∈ T} δ_K`. -/
  errorEst : ℝ

/-- Consistency invariant asserting `s.integralEst` and `s.errorEst` equal partition sums. -/
def AdaptiveQuadIter.MatchesQuadSums {d : ℕ} (Q Q' : AxisBox d → ℝ)
    (s : AdaptiveQuadIter d) : Prop :=
  s.integralEst = ∑ K ∈ s.partition, Q K ∧ s.errorEst = globalErrorEst s.partition Q Q'
theorem AdaptiveQuadIter.matchesQuadSums_def {d : ℕ} (Q Q' : AxisBox d → ℝ)
    (s : AdaptiveQuadIter d) : s.MatchesQuadSums Q Q' =
      (s.integralEst = ∑ K ∈ s.partition, Q K ∧ s.errorEst = globalErrorEst s.partition Q Q') := rfl
@[simp, grind =] theorem AdaptiveQuadIter.matchesQuadSums_iff {d : ℕ} {Q Q' : AxisBox d → ℝ}
    {s : AdaptiveQuadIter d} : s.MatchesQuadSums Q Q' ↔
      s.integralEst = ∑ K ∈ s.partition, Q K ∧ s.errorEst = globalErrorEst s.partition Q Q' :=
  Iff.rfl

/-- Initial state of `alg:h-adapt-quad` (`adaptive-quad.tex:270–280`). -/
noncomputable def adaptQuadInit {d : ℕ} (Q Q' : AxisBox d → ℝ) (T₀ : Finset (AxisBox d)) :
    AdaptiveQuadIter d where
  partition := T₀; integralEst := ∑ K ∈ T₀, Q K; errorEst := globalErrorEst T₀ Q Q'
@[simp, grind =] theorem adaptQuadInit_partition {d : ℕ} (Q Q' : AxisBox d → ℝ)
    (T₀ : Finset (AxisBox d)) : (adaptQuadInit Q Q' T₀).partition = T₀ := rfl
theorem adaptQuadInit_matchesQuadSums {d : ℕ} (Q Q' : AxisBox d → ℝ) (T₀ : Finset (AxisBox d)) :
    (adaptQuadInit Q Q' T₀).MatchesQuadSums Q Q' := ⟨rfl, rfl⟩

/-- Marked cell `K* = argmax_{K ∈ T} δ_K` (`adaptive-quad.tex:284`). -/
noncomputable def markedCell {d : ℕ} (Q Q' : AxisBox d → ℝ) (T : Finset (AxisBox d))
    (hT : T.Nonempty) : AxisBox d := (T.exists_max_image (cellErrorEst Q Q') hT).choose
theorem markedCell_mem {d : ℕ} (Q Q' : AxisBox d → ℝ) (T : Finset (AxisBox d)) (hT : T.Nonempty) :
    markedCell Q Q' T hT ∈ T := (T.exists_max_image (cellErrorEst Q Q') hT).choose_spec.1
theorem le_cellErrorEst_markedCell {d : ℕ} (Q Q' : AxisBox d → ℝ) (T : Finset (AxisBox d))
    (hT : T.Nonempty) {K : AxisBox d} (hK : K ∈ T) :
    cellErrorEst Q Q' K ≤ cellErrorEst Q Q' (markedCell Q Q' T hT) :=
  (T.exists_max_image (cellErrorEst Q Q') hT).choose_spec.2 K hK

/-- Dominant anisotropic bisection coordinate `j* = argmax_j ζ_K^j` (`adaptive-quad.tex:289`). -/
noncomputable def markedAxis {d : ℕ} (hd : 0 < d) (zeta : AxisBox d → Fin d → ℝ) (K : AxisBox d) :
    Fin d := (Finset.univ.exists_max_image (zeta K) ⟨⟨0, hd⟩, Finset.mem_univ _⟩).choose
theorem le_markedAxis {d : ℕ} (hd : 0 < d) (zeta : AxisBox d → Fin d → ℝ) (K : AxisBox d)
    (j : Fin d) : zeta K j ≤ zeta K (markedAxis hd zeta K) :=
  (Finset.univ.exists_max_image (zeta K) ⟨⟨0, hd⟩, Finset.mem_univ _⟩).choose_spec.2 j
    (Finset.mem_univ j)

/-- Single refinement iteration of `alg:h-adapt-quad` (`adaptive-quad.tex:284–298`). -/
noncomputable def adaptQuadRefineStep {d : ℕ} (hd : 0 < d) (Q Q' : AxisBox d → ℝ)
    (zeta : AxisBox d → Fin d → ℝ) (s : AdaptiveQuadIter d) : AdaptiveQuadIter d :=
  if hs : s.partition.Nonempty then
    let K := markedCell Q Q' s.partition hs; let j := markedAxis hd zeta K
    { partition := (s.partition.erase K) ∪ {K.bisectMinus j, K.bisectPlus j}
      integralEst := s.integralEst - Q K + (Q (K.bisectMinus j) + Q (K.bisectPlus j))
      errorEst := s.errorEst - cellErrorEst Q Q' K +
        (cellErrorEst Q Q' (K.bisectMinus j) + cellErrorEst Q Q' (K.bisectPlus j)) }
  else s

theorem adaptQuadRefineStep_eq {d : ℕ} (hd : 0 < d) (Q Q' : AxisBox d → ℝ)
    (zeta : AxisBox d → Fin d → ℝ) {s : AdaptiveQuadIter d} (hs : s.partition.Nonempty) :
    let K := markedCell Q Q' s.partition hs; let j := markedAxis hd zeta K
    adaptQuadRefineStep hd Q Q' zeta s =
      { partition := (s.partition.erase K) ∪ {K.bisectMinus j, K.bisectPlus j}
        integralEst := s.integralEst - Q K + (Q (K.bisectMinus j) + Q (K.bisectPlus j))
        errorEst := s.errorEst - cellErrorEst Q Q' K +
          (cellErrorEst Q Q' (K.bisectMinus j) + cellErrorEst Q Q' (K.bisectPlus j)) } := by
  dsimp only [adaptQuadRefineStep]; simp only [hs, ↓reduceDIte]

private lemma sum_bisect_update {d : ℕ} {K₀ K : AxisBox d} {T : Finset (AxisBox d)}
    (hT : IsBoxPartition K₀ T) (hK : K ∈ T) (j : Fin d) (g : AxisBox d → ℝ) :
    ∑ B ∈ (T.erase K) ∪ {K.bisectMinus j, K.bisectPlus j}, g B =
      (∑ B ∈ T, g B) - g K + (g (K.bisectMinus j) + g (K.bisectPlus j)) := by
  rw [Finset.sum_union (disjoint_erase_children hT hK j),
    Finset.sum_pair (bisectMinus_ne_bisectPlus ((hT.2.1 K hK) j)), Finset.sum_erase_eq_sub hK]

theorem adaptQuadRefineStep_spec {d : ℕ} (hd : 0 < d) (Q Q' : AxisBox d → ℝ)
    (zeta : AxisBox d → Fin d → ℝ) {K₀ : AxisBox d} {s : AdaptiveQuadIter d}
    (hpart : IsBoxPartition K₀ s.partition) (hmatch : s.MatchesQuadSums Q Q') :
    let s' := adaptQuadRefineStep hd Q Q' zeta s
    IsBoxPartition K₀ s'.partition ∧ s'.partition.card = s.partition.card + 1 ∧
      s'.MatchesQuadSums Q Q' := by
  intro s'; have hs := hpart.1; let K := markedCell Q Q' s.partition hs
  have hK := markedCell_mem Q Q' s.partition hs; let j := markedAxis hd zeta K
  have hbis := isBoxPartition_bisect hpart hK j
  dsimp only [s']; rw [adaptQuadRefineStep_eq hd Q Q' zeta hs]
  exact ⟨hbis.1, hbis.2, by simpa [hmatch.1] using (sum_bisect_update hpart hK j Q).symm,
    by simpa [hmatch.2, globalErrorEst_def] using (sum_bisect_update hpart hK j _).symm⟩

/-- Combined stopping criterion (`adaptive-quad.tex:163, 282`):
`E ^ (1 / p) ≤ max ρ (ξ * S ^ (1 / p))`. -/
noncomputable def adaptQuadStopCrit {d : ℕ} (p ρ ξ : ℝ) (s : AdaptiveQuadIter d) : Prop :=
  s.errorEst ^ (1 / p) ≤ max ρ (ξ * s.integralEst ^ (1 / p))
theorem adaptQuadStopCrit_def {d : ℕ} (p ρ ξ : ℝ) (s : AdaptiveQuadIter d) :
    adaptQuadStopCrit p ρ ξ s = (s.errorEst ^ (1 / p) ≤ max ρ (ξ * s.integralEst ^ (1 / p))) := rfl
@[simp, grind =] theorem adaptQuadStopCrit_iff {d : ℕ} {p ρ ξ : ℝ} {s : AdaptiveQuadIter d} :
    adaptQuadStopCrit p ρ ξ s ↔ s.errorEst ^ (1 / p) ≤ max ρ (ξ * s.integralEst ^ (1 / p)) :=
  Iff.rfl

/-- Bounded adaptive quadrature loop `alg:h-adapt-quad` (`adaptive-quad.tex:282–301`). -/
noncomputable def adaptQuadRun {d : ℕ} (hd : 0 < d) (Q Q' : AxisBox d → ℝ)
    (zeta : AxisBox d → Fin d → ℝ) (p ρ ξ : ℝ) : ℕ → AdaptiveQuadIter d → AdaptiveQuadIter d
  | 0, s => s
  | n + 1, s => by
    classical
    exact if adaptQuadStopCrit p ρ ξ s then s
      else adaptQuadRun hd Q Q' zeta p ρ ξ n (adaptQuadRefineStep hd Q Q' zeta s)

@[simp] theorem adaptQuadRun_zero {d : ℕ} (hd : 0 < d) (Q Q' : AxisBox d → ℝ)
    (zeta : AxisBox d → Fin d → ℝ) (p ρ ξ : ℝ) (s : AdaptiveQuadIter d) :
    adaptQuadRun hd Q Q' zeta p ρ ξ 0 s = s := rfl
theorem adaptQuadRun_succ_of_stop {d : ℕ} (hd : 0 < d) (Q Q' : AxisBox d → ℝ)
    (zeta : AxisBox d → Fin d → ℝ) (p ρ ξ : ℝ) (n : ℕ) {s : AdaptiveQuadIter d}
    (hstop : adaptQuadStopCrit p ρ ξ s) : adaptQuadRun hd Q Q' zeta p ρ ξ (n + 1) s = s := by
  classical
  dsimp only [adaptQuadRun]; simp only [hstop, ↓reduceIte]
theorem adaptQuadRun_succ_of_not_stop {d : ℕ} (hd : 0 < d) (Q Q' : AxisBox d → ℝ)
    (zeta : AxisBox d → Fin d → ℝ) (p ρ ξ : ℝ) (n : ℕ) {s : AdaptiveQuadIter d}
    (hnstop : ¬ adaptQuadStopCrit p ρ ξ s) : adaptQuadRun hd Q Q' zeta p ρ ξ (n + 1) s =
      adaptQuadRun hd Q Q' zeta p ρ ξ n (adaptQuadRefineStep hd Q Q' zeta s) := by
  classical
  dsimp only [adaptQuadRun]; simp only [hnstop, ↓reduceIte]

theorem adaptQuadRun_invariant {d : ℕ} (hd : 0 < d) (Q Q' : AxisBox d → ℝ)
    (zeta : AxisBox d → Fin d → ℝ) (p ρ ξ : ℝ) (K₀ : AxisBox d) :
    ∀ (n : ℕ) {s : AdaptiveQuadIter d}, IsBoxPartition K₀ s.partition →
      s.MatchesQuadSums Q Q' → let s' := adaptQuadRun hd Q Q' zeta p ρ ξ n s
      IsBoxPartition K₀ s'.partition ∧ s'.MatchesQuadSums Q Q'
  | 0, _, hpart, hmatch => ⟨hpart, hmatch⟩
  | n + 1, s, hpart, hmatch => by
    by_cases hstop : adaptQuadStopCrit p ρ ξ s
    · rw [adaptQuadRun_succ_of_stop hd Q Q' zeta p ρ ξ n hstop]; exact ⟨hpart, hmatch⟩
    · rw [adaptQuadRun_succ_of_not_stop hd Q Q' zeta p ρ ξ n hstop]
      have hstep := adaptQuadRefineStep_spec hd Q Q' zeta hpart hmatch
      exact adaptQuadRun_invariant hd Q Q' zeta p ρ ξ K₀ n hstep.1 hstep.2.2

/-- **End-to-end adaptive loop perturbation guarantee**: if `adaptQuadRun` stops at `s_out`
satisfying `adaptQuadStopCrit p ρ ξ s_out` and `(A1')`, then `s_out.partition` is a box
partition of `K₀` and global `(A1)` follows under `ρ ≤ ξ * compositeQuadLoss` and
`C_rel ^ (1 / p) * ξ < 1`. -/
theorem adaptQuadRun_rel_pert {d : ℕ} (hd : 0 < d) (I Q Q' : AxisBox d → ℝ)
    (zeta : AxisBox d → Fin d → ℝ) {c_eff C_rel p ρ ξ : ℝ} (K₀ : AxisBox d)
    (T₀ : Finset (AxisBox d)) (maxSteps : ℕ) (hT₀ : IsBoxPartition K₀ T₀)
    (hp : 1 ≤ p) (hξ : 0 ≤ ξ)
    (hstop : adaptQuadStopCrit p ρ ξ
      (adaptQuadRun hd Q Q' zeta p ρ ξ maxSteps (adaptQuadInit Q Q' T₀)))
    [IsEfficientReliableQuad
      (adaptQuadRun hd Q Q' zeta p ρ ξ maxSteps (adaptQuadInit Q Q' T₀)).partition
      I Q Q' c_eff C_rel]
    (hI : 0 ≤ ∑ K ∈ (adaptQuadRun hd Q Q' zeta p ρ ξ maxSteps
      (adaptQuadInit Q Q' T₀)).partition, I K)
    (hQ : 0 ≤ ∑ K ∈ (adaptQuadRun hd Q Q' zeta p ρ ξ maxSteps
      (adaptQuadInit Q Q' T₀)).partition, Q K) :
    let s_out := adaptQuadRun hd Q Q' zeta p ρ ξ maxSteps (adaptQuadInit Q Q' T₀)
    IsBoxPartition K₀ s_out.partition ∧
      |compositeExactLoss s_out.partition I p - compositeQuadLoss s_out.partition Q p| ≤
        C_rel ^ (1 / p) * max ρ (ξ * compositeQuadLoss s_out.partition Q p) ∧
      (ρ ≤ ξ * compositeQuadLoss s_out.partition Q p → C_rel ^ (1 / p) * ξ < 1 →
        |compositeExactLoss s_out.partition I p - compositeQuadLoss s_out.partition Q p| ≤
          (C_rel ^ (1 / p) * ξ / (1 - C_rel ^ (1 / p) * ξ)) *
            compositeExactLoss s_out.partition I p) := by
  intro s_out
  have hinv := adaptQuadRun_invariant hd Q Q' zeta p ρ ξ K₀ maxSteps hT₀
    (adaptQuadInit_matchesQuadSums Q Q' T₀)
  rw [adaptQuadStopCrit_iff, hinv.2.1, hinv.2.2] at hstop
  exact ⟨hinv.1, abs_stopping_criterion_of_isEfficientReliableQuad (T := s_out.partition)
    (I := I) (Q := Q) (Q' := Q') (c_eff := c_eff) (C_rel := C_rel) hp hI hQ hξ
    (by simpa [compositeQuadLoss_apply] using hstop)⟩

end AdaptiveAlgorithm

/-! ### Uniform and single-axis anisotropic convergence (`adaptive-quad.tex:314–317`) -/

section UniformAndAnisotropicConvergence

private lemma interval_cell_subset_Icc {a b : ℝ} (hab : a ≤ b) {n : ℕ} (hn : 0 < n) (idx : Fin n) :
    a ≤ a + (idx : ℝ) / (n : ℝ) * (b - a) ∧ a + ((idx : ℝ) + 1) / (n : ℝ) * (b - a) ≤ b := by
  have hlen : 0 ≤ b - a := sub_nonneg.mpr hab
  have hle1 : ((idx : ℝ) + 1) / (n : ℝ) ≤ 1 :=
    (div_le_one (Nat.cast_pos.mpr hn)).mpr (by exact_mod_cast Nat.succ_le_of_lt idx.isLt)
  exact ⟨by linarith [mul_nonneg (by positivity : 0 ≤ (idx : ℝ) / n) hlen],
    by linarith [mul_le_mul_of_nonneg_right hle1 hlen]⟩

private lemma interval_cell_disjoint {a b x : ℝ} (hab : a < b) {n : ℕ} (hn : 0 < n)
    {k₁ k₂ : Fin n} (hne : k₁ ≠ k₂)
    (hx₁ : a + (k₁ : ℝ) / (n : ℝ) * (b - a) < x ∧ x < a + ((k₁ : ℝ) + 1) / (n : ℝ) * (b - a))
    (hx₂ : a + (k₂ : ℝ) / (n : ℝ) * (b - a) < x ∧ x < a + ((k₂ : ℝ) + 1) / (n : ℝ) * (b - a)) :
    False := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn; have hlen : 0 < b - a := sub_pos.mpr hab
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (by exact_mod_cast hlt : ((k₁ : ℕ) : ℝ) + 1 ≤ k₂) hn'.le) hlen.le; linarith [hx₁.2, hx₂.1]
  · have := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (by exact_mod_cast hgt : ((k₂ : ℕ) : ℝ) + 1 ≤ k₁) hn'.le) hlen.le; linarith [hx₁.1, hx₂.2]

private lemma exists_interval_cell_mem {a b x : ℝ} (hab : a < b) (hx : a ≤ x ∧ x ≤ b)
    {n : ℕ} (hn : 0 < n) : ∃ k : Fin n,
    a + (k : ℝ) / (n : ℝ) * (b - a) ≤ x ∧ x ≤ a + ((k : ℝ) + 1) / (n : ℝ) * (b - a) := by
  have hlen := sub_pos.mpr hab; have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let t : ℝ := (x - a) / (b - a)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.1) hlen.le
  have ht1 : t ≤ 1 := (div_le_one hlen).mpr (by linarith [hx.2])
  let k : ℕ := min (Nat.floor (t * (n : ℝ))) (n - 1)
  have hlow_k : (k : ℝ) ≤ t * (n : ℝ) :=
    (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le (mul_nonneg ht0 hn'.le))
  have hupp_k : t * (n : ℝ) ≤ (k : ℝ) + 1 := by
    rcases le_or_gt (Nat.floor (t * (n : ℝ))) (n - 1) with htop | htop
    · simpa [k, min_eq_left htop] using (Nat.lt_floor_add_one _).le
    · rw [show k = n - 1 from min_eq_right htop.le, Nat.cast_sub hn, Nat.cast_one]
      linarith [mul_le_of_le_one_left hn'.le ht1]
  have h1 := mul_le_mul_of_nonneg_right ((div_le_iff₀ hn').mpr hlow_k) hlen.le
  have h2 := mul_le_mul_of_nonneg_right ((le_div_iff₀ hn').mpr hupp_k) hlen.le
  rw [div_mul_cancel₀ _ hlen.ne'] at h1 h2
  exact ⟨⟨k, (min_le_right _ _).trans_lt (Nat.sub_lt hn one_pos)⟩, by linarith, by linarith⟩

/-- Hyperrectangle cell indexed by `idx` in an `n`-per-axis subdivision grid of `K₀`. -/
noncomputable def subdivCell {d : ℕ} (K₀ : AxisBox d) (n : Fin d → ℕ)
    (idx : ∀ i : Fin d, Fin (n i)) : AxisBox d where
  lower i := K₀.lower i + (idx i : ℝ) / (n i : ℝ) * K₀.edgeLength i
  upper i := K₀.lower i + ((idx i : ℝ) + 1) / (n i : ℝ) * K₀.edgeLength i
  lower_le i := by
    have h : (idx i : ℝ) / (n i : ℝ) ≤ ((idx i : ℝ) + 1) / (n i : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    linarith [mul_le_mul_of_nonneg_right h (K₀.edgeLength_nonneg i)]

private lemma subdivCell_edgeLength {d : ℕ} (K₀ : AxisBox d) (n : Fin d → ℕ)
    (idx : ∀ i : Fin d, Fin (n i)) (i : Fin d) :
    (subdivCell K₀ n idx).edgeLength i = K₀.edgeLength i / (n i : ℝ) := by
  rw [AxisBox.edgeLength_apply]; dsimp [subdivCell]; ring

private lemma isPositive_subdivCell {d : ℕ} {K₀ : AxisBox d} (hK₀ : K₀.IsPositive)
    {n : Fin d → ℕ} (hn : ∀ i, 0 < n i) (idx : ∀ i : Fin d, Fin (n i)) :
    (subdivCell K₀ n idx).IsPositive := fun i ↦ by
  have := subdivCell_edgeLength K₀ n idx i; rw [AxisBox.edgeLength_apply] at this
  linarith [div_pos (K₀.edgeLength_pos hK₀ i) (Nat.cast_pos.mpr (hn i))]

private lemma subdivCell_injective {d : ℕ} {K₀ : AxisBox d} (hK₀ : K₀.IsPositive)
    {n : Fin d → ℕ} (hn : ∀ i, 0 < n i) : Function.Injective (subdivCell K₀ n) := fun a b h ↦ by
  ext i; have hlow := congrFun (congrArg AxisBox.lower h) i; dsimp [subdivCell] at hlow
  have hdiv := mul_right_cancel₀ (K₀.edgeLength_pos hK₀ i).ne' (add_left_cancel hlow)
  have hne : (n i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hn i).ne'
  exact Nat.cast_injective (by field_simp [hne] at hdiv; exact hdiv)

private lemma isBoxPartition_subdivGrid {d : ℕ} {K₀ : AxisBox d} (hK₀ : K₀.IsPositive)
    {n : Fin d → ℕ} (hn : ∀ i, 0 < n i) :
    IsBoxPartition K₀ (Finset.univ.image (subdivCell K₀ n)) := by
  refine ⟨⟨subdivCell K₀ n fun i ↦ ⟨0, hn i⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩,
    fun B hB ↦ by
      obtain ⟨idx, -, rfl⟩ := Finset.mem_image.mp hB; exact isPositive_subdivCell hK₀ hn idx,
    fun A hA B hB hAB ↦ ?_, Set.Subset.antisymm (Set.iUnion₂_subset fun B hB x hx ↦ ?_)
      fun x hx ↦ ?_⟩
  · obtain ⟨idx₁, -, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨idx₂, -, rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨i, hi⟩ : ∃ i, idx₁ i ≠ idx₂ i := not_forall.mp fun h ↦ hAB (congrArg _ (funext h))
    dsimp only [Function.onFun]; rw [Set.disjoint_left]; intro x hx₁ hx₂
    exact interval_cell_disjoint (hK₀ i) (hn i) hi
      ((AxisBox.mem_openSet_iff.mp hx₁) i) ((AxisBox.mem_openSet_iff.mp hx₂) i)
  · obtain ⟨idx, -, rfl⟩ := Finset.mem_image.mp hB
    exact AxisBox.mem_set_iff.mpr fun i ↦
      ⟨(interval_cell_subset_Icc (K₀.lower_le i) (hn i) (idx i)).1.trans
          ((AxisBox.mem_set_iff.mp hx) i).1,
        ((AxisBox.mem_set_iff.mp hx) i).2.trans
          (interval_cell_subset_Icc (K₀.lower_le i) (hn i) (idx i)).2⟩
  · choose idx hidx using fun i ↦
      exists_interval_cell_mem (hK₀ i) ((AxisBox.mem_set_iff.mp hx) i) (hn i)
    exact Set.mem_iUnion₂.mpr ⟨subdivCell K₀ n idx,
      Finset.mem_image_of_mem _ (Finset.mem_univ idx), AxisBox.mem_set_iff.mpr hidx⟩

/-- Subcell indexed by `idx : Fin d → Fin (2 ^ m)` in the level-`m` uniform dyadic grid. -/
noncomputable def uniformSubCell {d : ℕ} (K₀ : AxisBox d) (m : ℕ)
    (idx : Fin d → Fin (2 ^ m)) : AxisBox d := subdivCell K₀ (fun _ ↦ 2 ^ m) idx

/-- Level-`m` uniform dyadic partition of `K₀` into `2 ^ (d * m)` sub-boxes. -/
noncomputable def uniformBoxGrid {d : ℕ} (K₀ : AxisBox d) (m : ℕ) : Finset (AxisBox d) :=
  Finset.univ.image (uniformSubCell K₀ m)

theorem edgeLength_uniformSubCell {d : ℕ} (K₀ : AxisBox d) (m : ℕ)
    (idx : Fin d → Fin (2 ^ m)) (i : Fin d) :
    (uniformSubCell K₀ m idx).edgeLength i = K₀.edgeLength i / (2 : ℝ) ^ m := by
  rw [uniformSubCell, subdivCell_edgeLength, Nat.cast_pow, Nat.cast_ofNat]

theorem isPositive_uniformSubCell {d : ℕ} {K₀ : AxisBox d} (hK₀ : K₀.IsPositive) (m : ℕ)
    (idx : Fin d → Fin (2 ^ m)) : (uniformSubCell K₀ m idx).IsPositive :=
  isPositive_subdivCell hK₀ (fun _ ↦ Nat.pow_pos (by decide)) idx

theorem card_uniformBoxGrid {d : ℕ} {K₀ : AxisBox d} (hK₀ : K₀.IsPositive) (m : ℕ) :
    (uniformBoxGrid K₀ m).card = 2 ^ (d * m) := by
  rw [uniformBoxGrid, show uniformSubCell K₀ m = subdivCell K₀ (fun _ ↦ 2 ^ m) from rfl,
    Finset.card_image_of_injective _ (subdivCell_injective hK₀ fun _ ↦ Nat.pow_pos (by decide)),
    Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul, mul_comm]

theorem isBoxPartition_uniformBoxGrid {d : ℕ} {K₀ : AxisBox d} (hK₀ : K₀.IsPositive) (m : ℕ) :
    IsBoxPartition K₀ (uniformBoxGrid K₀ m) :=
  isBoxPartition_subdivGrid hK₀ (n := fun _ ↦ 2 ^ m) fun _ ↦ Nat.pow_pos (by decide)

private lemma aniso_shape_pos {d : ℕ} (j₀ : Fin d) (m : ℕ) (i : Fin d) :
    0 < if i = j₀ then 2 ^ m else 1 := by
  split_ifs <;> [exact Nat.pow_pos (by decide); exact one_pos]

/-- Subcell indexed by `idx : Fin (2 ^ m)` obtained by subdividing `K₀` ONLY along axis `j₀`. -/
noncomputable def anisotropicSubCell {d : ℕ} (K₀ : AxisBox d) (j₀ : Fin d) (m : ℕ)
    (idx : Fin (2 ^ m)) : AxisBox d :=
  subdivCell K₀ (fun i ↦ if i = j₀ then 2 ^ m else 1)
    fun i ↦ if hij : i = j₀ then idx.cast (by simp [hij]) else ⟨0, by simp [hij]⟩

/-- Level-`m` single-axis anisotropic partition of `K₀` along `j₀` into `2 ^ m` sub-boxes. -/
noncomputable def anisotropicAxisGrid {d : ℕ} (K₀ : AxisBox d) (j₀ : Fin d) (m : ℕ) :
    Finset (AxisBox d) := Finset.univ.image (anisotropicSubCell K₀ j₀ m)

theorem edgeLength_anisotropicSubCell {d : ℕ} (K₀ : AxisBox d) (j₀ : Fin d) (m : ℕ)
    (idx : Fin (2 ^ m)) (i : Fin d) : (anisotropicSubCell K₀ j₀ m idx).edgeLength i =
      if i = j₀ then K₀.edgeLength j₀ / (2 : ℝ) ^ m else K₀.edgeLength i := by
  rw [anisotropicSubCell, subdivCell_edgeLength]; split_ifs with hij <;> simp [hij]

private lemma anisotropicAxisGrid_eq_subdivGrid {d : ℕ} (K₀ : AxisBox d) (j₀ : Fin d) (m : ℕ) :
    anisotropicAxisGrid K₀ j₀ m =
      Finset.univ.image (subdivCell K₀ (fun i ↦ if i = j₀ then 2 ^ m else 1)) := by
  ext B; simp only [anisotropicAxisGrid, anisotropicSubCell, Finset.mem_image, Finset.mem_univ,
    true_and]
  refine ⟨fun ⟨idx, h⟩ ↦ ⟨_, h⟩, fun ⟨idx, h⟩ ↦ ⟨(idx j₀).cast (by simp), ?_⟩⟩
  rw [← h]; congr 1; ext i; split_ifs with hij
  · subst hij; simp
  · exact (Nat.lt_one_iff.mp (by simpa [hij] using (idx i).isLt)).symm

theorem card_anisotropicAxisGrid {d : ℕ} {K₀ : AxisBox d} (hK₀ : K₀.IsPositive)
    (j₀ : Fin d) (m : ℕ) : (anisotropicAxisGrid K₀ j₀ m).card = 2 ^ m := by
  have hinj : Function.Injective (anisotropicSubCell K₀ j₀ m) := fun a b h ↦ by
    dsimp only [anisotropicSubCell] at h
    have heq := congrArg Fin.val (congrFun (subdivCell_injective hK₀ (aniso_shape_pos j₀ m) h) j₀)
    simp only [↓reduceDIte, Fin.val_cast] at heq; exact Fin.ext heq
  rw [anisotropicAxisGrid, Finset.card_image_of_injective _ hinj,
    Finset.card_univ, Fintype.card_fin]

theorem isBoxPartition_anisotropicAxisGrid {d : ℕ} {K₀ : AxisBox d} (hK₀ : K₀.IsPositive)
    (j₀ : Fin d) (m : ℕ) : IsBoxPartition K₀ (anisotropicAxisGrid K₀ j₀ m) := by
  rw [anisotropicAxisGrid_eq_subdivGrid]; exact isBoxPartition_subdivGrid hK₀ (aniso_shape_pos j₀ m)

private lemma composite_gl_tendsto_of_bound (d p k : ℕ) (hk : p ≤ 2 * k + 1)
    {K₀ : AxisBox d} {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_cont : ContinuousOn f K₀.set)
    (hf_cd : ContDiffOn ℝ (p + 1) f K₀.openSet)
    (hf_bdd : ∀ α ∈ Finset.piAntidiag Finset.univ (p + 1),
      BddAbove ((fun y ↦ |Quadrature.coordDeriv f α y|) '' K₀.openSet))
    (grid : ℕ → Finset (AxisBox d)) (q S₀ : ℝ) (hq : 0 < q) (hS₀ : 0 ≤ S₀)
    (hpart : ∀ m : ℕ, IsBoxPartition K₀ (grid m))
    (hsum_bd : ∀ m : ℕ, ∑ B ∈ grid m, ∑ α ∈ Finset.piAntidiag Finset.univ (p + 1),
        (∏ i : Fin d, B.edgeLength i ^ (α i + 1)) *
          sSup ((fun y ↦ |Quadrature.coordDeriv f α y|) '' B.openSet) ≤
        (2 : ℝ) ^ (-(m : ℝ) * q) * S₀) :
    ∃ C_out ≥ 0, (∀ m : ℕ, |(∫ x in K₀.openSet, f x) -
          ∑ B ∈ grid m, Quadrature.boxGaussLegendreEval d k B.lower B.upper f| ≤
        C_out * (2 : ℝ) ^ (-(m : ℝ) * q)) ∧
      Filter.Tendsto (fun m : ℕ ↦ |(∫ x in K₀.openSet, f x) -
        ∑ B ∈ grid m, Quadrature.boxGaussLegendreEval d k B.lower B.upper f|)
        Filter.atTop (nhds 0) := by
  obtain ⟨C, hC_pos, hC⟩ := anisotropic_box_quad_error_gaussLegendre_paper d p
  have hf_int := hf_cont.integrableOn_compact (μ := volume)
    (Quadrature.isCompact_closedBox K₀.lower K₀.upper)
  have hbound : ∀ m : ℕ, |(∫ x in K₀.openSet, f x) -
        ∑ B ∈ grid m, Quadrature.boxGaussLegendreEval d k B.lower B.upper f| ≤
      (C * S₀) * (2 : ℝ) ^ (-(m : ℝ) * q) := fun m ↦ by
    rw [integral_openSet_eq_sum_of_isBoxPartition (hpart m) hf_int, ← Finset.sum_sub_distrib]
    refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun B hB ↦ ?_)).trans
      (by rw [← Finset.mul_sum]
          exact (mul_le_mul_of_nonneg_left (hsum_bd m) hC_pos.le).trans_eq (by ring))
    have hsum_eq : B.lower + B.edgeLength = B.upper := by ext i; simp [AxisBox.edgeLength_apply]
    have hstep := hC k hk B.lower B.edgeLength (fun i ↦ B.edgeLength_pos ((hpart m).2.1 B hB) i) f
      (by rw [hsum_eq, ← AxisBox.set_def]
          exact hf_cont.mono (set_subset_of_isBoxPartition (hpart m) hB))
      (by rw [hsum_eq, ← AxisBox.openSet_def]
          exact hf_cd.mono (openSet_subset_of_isBoxPartition (hpart m) hB))
      (fun α hα ↦ by
        rw [hsum_eq, ← AxisBox.openSet_def]
        exact (hf_bdd α hα).mono (Set.image_mono (openSet_subset_of_isBoxPartition (hpart m) hB)))
    rwa [hsum_eq, ← Quadrature.integral_openBox_eq_integral_closedBox B.lower_le,
      ← AxisBox.openSet_def] at hstep
  refine ⟨C * S₀, mul_nonneg hC_pos.le hS₀, hbound, squeeze_zero (fun _ ↦ abs_nonneg _) hbound ?_⟩
  simpa using tendsto_const_nhds.mul ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (neg_lt_zero.mpr hq))).congr
      fun m ↦ by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (-q)) m, ← Real.rpow_mul (by norm_num)]; congr 1; ring)

/-- **Uniform composite Gauss–Legendre convergence (`adaptive-quad.tex:314–317`)**: on
`uniformBoxGrid K₀ m` (`2 ^ (d * m)` cells), error decays as `O(2 ^ (-m * (p + 1)))`. -/
theorem uniformGaussLegendre_tendsto {d : ℕ} (K₀ : AxisBox d) (hK₀ : K₀.IsPositive) (p k : ℕ)
    (hk : p ≤ 2 * k + 1) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_cont : ContinuousOn f K₀.set)
    (hf_cd : ContDiffOn ℝ (p + 1) f K₀.openSet)
    (hf_bdd : ∀ α ∈ Finset.piAntidiag Finset.univ (p + 1),
      BddAbove ((fun y ↦ |Quadrature.coordDeriv f α y|) '' K₀.openSet)) :
    ∃ C_unif ≥ 0, (∀ m : ℕ, |(∫ x in K₀.openSet, f x) -
          ∑ B ∈ uniformBoxGrid K₀ m, Quadrature.boxGaussLegendreEval d k B.lower B.upper f| ≤
        C_unif * (2 : ℝ) ^ (-(m : ℝ) * ((p : ℝ) + 1))) ∧
      Filter.Tendsto (fun m : ℕ ↦ |(∫ x in K₀.openSet, f x) -
        ∑ B ∈ uniformBoxGrid K₀ m, Quadrature.boxGaussLegendreEval d k B.lower B.upper f|)
        Filter.atTop (nhds 0) := by
  let S₀ : ℝ := ∑ α ∈ Finset.piAntidiag Finset.univ (p + 1),
    (∏ i : Fin d, K₀.edgeLength i ^ (α i + 1)) *
      sSup ((fun y ↦ |Quadrature.coordDeriv f α y|) '' K₀.openSet)
  have hS₀ : 0 ≤ S₀ := Finset.sum_nonneg fun α _ ↦ mul_nonneg
    (Finset.prod_nonneg fun i _ ↦ pow_nonneg (K₀.edgeLength_nonneg i) _)
    (Real.sSup_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ abs_nonneg _)
  refine composite_gl_tendsto_of_bound d p k hk hf_cont hf_cd hf_bdd (uniformBoxGrid K₀)
    ((p : ℝ) + 1) S₀ (by positivity) hS₀ (isBoxPartition_uniformBoxGrid hK₀) fun m ↦ ?_
  have hpart := isBoxPartition_uniformBoxGrid hK₀ m
  refine (Finset.sum_le_sum (g := fun _ ↦ (((2 : ℝ) ^ m)⁻¹) ^ ((p + 1) + d) * S₀)
    fun B hB ↦ ?_).trans_eq ?_
  · obtain ⟨idx, -, rfl⟩ := Finset.mem_image.mp hB
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun α hα ↦ ?_
    have hsup := csSup_le_csSup (hf_bdd α hα) ((uniformSubCell K₀ m idx).nonempty_openSet
      (isPositive_uniformSubCell hK₀ m idx) |>.image _)
      (Set.image_mono (openSet_subset_of_isBoxPartition hpart hB))
    have hfac : ∀ i : Fin d, (uniformSubCell K₀ m idx).edgeLength i ^ (α i + 1) =
        (((2 : ℝ) ^ m)⁻¹) ^ (α i + 1) * K₀.edgeLength i ^ (α i + 1) := fun i ↦ by
      rw [edgeLength_uniformSubCell, div_eq_mul_inv, mul_pow, mul_comm]
    simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
      (Finset.mem_piAntidiag.mp hα).1, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsup
      (Finset.prod_nonneg fun i _ ↦ pow_nonneg (K₀.edgeLength_nonneg i) _)) (by positivity)
  · have h2ne : (2 : ℝ) ^ m ≠ 0 := by positivity
    rw [Finset.sum_const, card_uniformBoxGrid hK₀ m, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
      ← mul_assoc, pow_mul', inv_pow, pow_add, mul_inv_rev, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero d h2ne), one_mul, ← pow_mul, ← Real.rpow_natCast,
      ← Real.rpow_neg (by norm_num), Nat.cast_mul, Nat.cast_add, Nat.cast_one, neg_mul]

/-- **Anisotropic single-axis convergence (`adaptive-quad.tex:314–317`)**: on the `2 ^ m`-cell
partition `anisotropicAxisGrid K₀ j₀ m`, error decays as `O(2 ^ (-m * (2 * k + 2)))`. -/
theorem anisotropicGaussLegendre_tendsto {d : ℕ} (K₀ : AxisBox d) (hK₀ : K₀.IsPositive)
    (j₀ : Fin d) (k : ℕ) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_cont : ContinuousOn f K₀.set)
    (hf_cd : ContDiffOn ℝ ((2 * k + 1) + 1) f K₀.openSet)
    (hf_bdd : ∀ α ∈ Finset.piAntidiag Finset.univ ((2 * k + 1) + 1),
      BddAbove ((fun y ↦ |Quadrature.coordDeriv f α y|) '' K₀.openSet))
    (hf_aniso : ∀ α ∈ Finset.piAntidiag Finset.univ ((2 * k + 1) + 1),
      α ≠ Pi.single j₀ (2 * k + 2) → ∀ y ∈ K₀.openSet, Quadrature.coordDeriv f α y = 0) :
    ∃ C_aniso ≥ 0, (∀ m : ℕ, |(∫ x in K₀.openSet, f x) -
          ∑ B ∈ anisotropicAxisGrid K₀ j₀ m,
            Quadrature.boxGaussLegendreEval d k B.lower B.upper f| ≤
        C_aniso * (2 : ℝ) ^ (-(m : ℝ) * (2 * (k : ℝ) + 2))) ∧
      Filter.Tendsto (fun m : ℕ ↦ |(∫ x in K₀.openSet, f x) -
        ∑ B ∈ anisotropicAxisGrid K₀ j₀ m,
          Quadrature.boxGaussLegendreEval d k B.lower B.upper f|)
        Filter.atTop (nhds 0) := by
  let α₀ : Fin d → ℕ := Pi.single j₀ (2 * k + 2)
  have hα₀_mem : α₀ ∈ Finset.piAntidiag Finset.univ ((2 * k + 1) + 1) :=
    Finset.mem_piAntidiag.mpr ⟨by simp [α₀], fun _ _ ↦ Finset.mem_univ _⟩
  let S₀ : ℝ := (∏ i : Fin d, K₀.edgeLength i ^ (α₀ i + 1)) *
    sSup ((fun y ↦ |Quadrature.coordDeriv f α₀ y|) '' K₀.openSet)
  have hS₀ : 0 ≤ S₀ := mul_nonneg
    (Finset.prod_nonneg fun i _ ↦ pow_nonneg (K₀.edgeLength_nonneg i) _)
    (Real.sSup_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ abs_nonneg _)
  refine composite_gl_tendsto_of_bound d (2 * k + 1) k le_rfl hf_cont hf_cd hf_bdd
    (anisotropicAxisGrid K₀ j₀) (2 * (k : ℝ) + 2) S₀ (by positivity) hS₀
    (isBoxPartition_anisotropicAxisGrid hK₀ j₀) fun m ↦ ?_
  have hpart := isBoxPartition_anisotropicAxisGrid hK₀ j₀ m
  refine (Finset.sum_le_sum (g := fun _ ↦ (((2 : ℝ) ^ m)⁻¹) ^ (2 * k + 3) * S₀)
    fun B hB ↦ ?_).trans_eq ?_
  · have hB_pos := hpart.2.1 B hB; obtain ⟨idx, -, rfl⟩ := Finset.mem_image.mp hB
    let C := anisotropicSubCell K₀ j₀ m idx
    have hsum_single : ∑ α ∈ Finset.piAntidiag Finset.univ ((2 * k + 1) + 1),
        (∏ i : Fin d, C.edgeLength i ^ (α i + 1)) *
          sSup ((fun y ↦ |Quadrature.coordDeriv f α y|) '' C.openSet) =
        (∏ i : Fin d, C.edgeLength i ^ (α₀ i + 1)) *
          sSup ((fun y ↦ |Quadrature.coordDeriv f α₀ y|) '' C.openSet) :=
      Finset.sum_eq_single α₀ (fun α hα hne ↦ by
        rw [le_antisymm (csSup_le ((C.nonempty_openSet hB_pos).image _) fun _ ⟨y, hy, hy_eq⟩ ↦ by
            dsimp only at hy_eq; rw [← hy_eq,
              hf_aniso α hα hne y (openSet_subset_of_isBoxPartition hpart hB hy), abs_zero])
          (Real.sSup_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ abs_nonneg _), mul_zero])
        (fun hnot ↦ absurd hα₀_mem hnot)
    have hsup := csSup_le_csSup (hf_bdd α₀ hα₀_mem) ((C.nonempty_openSet hB_pos).image _)
      (Set.image_mono (openSet_subset_of_isBoxPartition hpart hB))
    have hfac : ∀ i : Fin d, C.edgeLength i ^ (α₀ i + 1) =
        (if i = j₀ then (((2 : ℝ) ^ m)⁻¹) ^ (2 * k + 3) else 1) *
          K₀.edgeLength i ^ (α₀ i + 1) := fun i ↦ by
      dsimp only [C, α₀]; rw [edgeLength_anisotropicSubCell]
      by_cases hij : i = j₀
      · subst hij; simp [div_eq_mul_inv, mul_pow]; ring
      · simp [hij]
    rw [hsum_single]; simp_rw [hfac, Finset.prod_mul_distrib]
    simp only [Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsup
      (Finset.prod_nonneg fun i _ ↦ pow_nonneg (K₀.edgeLength_nonneg i) _)) (by positivity)
  · have h2ne : (2 : ℝ) ^ m ≠ 0 := by positivity
    rw [Finset.sum_const, card_anisotropicAxisGrid hK₀ j₀ m, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat, ← mul_assoc, show 2 * k + 3 = (2 * k + 2) + 1 by omega, inv_pow, pow_add,
      pow_one, mul_inv_rev]
    congr 1; rw [mul_inv_cancel_left₀ h2ne, ← pow_mul, ← Real.rpow_natCast,
      ← Real.rpow_neg (by norm_num)]; congr 1; push_cast; ring

/-- Concrete single-axis anisotropic convergence corollary on `f(x) = (x j₀ - K₀.lower j₀) ^
(2 * k + 2)` over `anisotropicAxisGrid K₀ j₀ m` (`2 ^ m` cells). -/
theorem anisotropicGaussLegendre_single_axis_witness {d : ℕ} (K₀ : AxisBox d)
    (hK₀ : K₀.IsPositive) (j₀ : Fin d) (k : ℕ) :
    let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (x j₀ - K₀.lower j₀) ^ (2 * k + 2)
    ∃ C_aniso ≥ 0, (∀ m : ℕ, |(∫ x in K₀.openSet, f x) -
          ∑ B ∈ anisotropicAxisGrid K₀ j₀ m,
            Quadrature.boxGaussLegendreEval d k B.lower B.upper f| ≤
        C_aniso * (2 : ℝ) ^ (-(m : ℝ) * (2 * (k : ℝ) + 2))) ∧
      Filter.Tendsto (fun m : ℕ ↦ |(∫ x in K₀.openSet, f x) -
        ∑ B ∈ anisotropicAxisGrid K₀ j₀ m,
          Quadrature.boxGaussLegendreEval d k B.lower B.upper f|)
        Filter.atTop (nhds 0) := by
  intro f; let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj j₀
  let g : ℝ → ℝ := fun t ↦ (t - K₀.lower j₀) ^ (2 * k + 2)
  have hg_cd : ContDiff ℝ ⊤ g := (contDiff_id.sub contDiff_const).pow (2 * k + 2)
  have hf_cd_all : ContDiff ℝ ⊤ f := hg_cd.comp L.contDiff
  have hf_aniso : ∀ α ∈ Finset.piAntidiag Finset.univ ((2 * k + 1) + 1),
      α ≠ Pi.single j₀ (2 * k + 2) → ∀ y, Quadrature.coordDeriv f α y = 0 := by
    intro α hα hne y; have hsum : ∑ i : Fin d, α i = 2 * k + 2 := (Finset.mem_piAntidiag.mp hα).1
    obtain ⟨i₀, hi₀_ne, hi₀_pos⟩ : ∃ i₀ : Fin d, i₀ ≠ j₀ ∧ 0 < α i₀ := by
      by_contra hall; push Not at hall; refine hne (funext fun i ↦ ?_)
      rcases eq_or_ne i j₀ with rfl | hij
      · rw [Pi.single_eq_same, ← hsum, ← Finset.add_sum_erase _ α (Finset.mem_univ i),
          Finset.sum_eq_zero fun l hl ↦ Nat.eq_zero_of_le_zero (hall l (Finset.mem_erase.mp hl).1),
          add_zero]
      · simp [hij, Nat.eq_zero_of_le_zero (hall i hij)]
    rw [Quadrature.coordDeriv_apply, show f = g ∘ L from rfl,
      L.iteratedFDeriv_comp_right hg_cd y (by simp),
      ContinuousMultilinearMap.compContinuousLinearMap_apply]
    refine (iteratedFDeriv ℝ (∑ i : Fin d, α i) g (L y)).map_coord_zero
      (finSigmaFinEquiv ⟨i₀, ⟨0, hi₀_pos⟩⟩) ?_
    change (EuclideanSpace.basisFun (Fin d) ℝ _) j₀ = 0
    simp [Quadrature.coordBasisTuple_apply, EuclideanSpace.basisFun_apply, hi₀_ne.symm]
  have hf_bdd : ∀ α ∈ Finset.piAntidiag Finset.univ ((2 * k + 1) + 1),
      BddAbove ((fun y ↦ |Quadrature.coordDeriv f α y|) '' K₀.openSet) := fun α _ ↦ by
    let v : Fin (∑ i : Fin d, α i) → EuclideanSpace ℝ (Fin d) :=
      fun j ↦ EuclideanSpace.basisFun (Fin d) ℝ (Quadrature.coordBasisTuple α j)
    obtain ⟨M, hM⟩ := (Quadrature.isCompact_closedBox K₀.lower K₀.upper).bddAbove_image
      ((hf_cd_all.continuous_iteratedFDeriv le_top).norm.mul continuous_const :
        Continuous fun y ↦ ‖iteratedFDeriv ℝ (∑ i : Fin d, α i) f y‖ * ∏ j, ‖v j‖).continuousOn
    exact ⟨M, fun _ ⟨y, hy, hy_eq⟩ ↦ hy_eq ▸ by
      dsimp only; rw [Quadrature.coordDeriv_apply, ← Real.norm_eq_abs]
      exact ((iteratedFDeriv ℝ (∑ i : Fin d, α i) f y).le_opNorm v).trans
        (hM ⟨y, AxisBox.openSet_subset_set K₀ hy, rfl⟩)⟩
  exact anisotropicGaussLegendre_tendsto K₀ hK₀ j₀ k hf_cd_all.continuous.continuousOn
    (hf_cd_all.of_le le_top).contDiffOn hf_bdd fun α hα hne y _ ↦ hf_aniso α hα hne y

end UniformAndAnisotropicConvergence

end Papers.arxiv_2605_00308

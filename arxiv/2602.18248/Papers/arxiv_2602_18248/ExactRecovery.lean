module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pietro Sittoni, Emanuele Zangrando, Angelo
   A. Casulli, Nicola Guglielmi, Francesco Tudisco, "Neural-HSS: Hierarchical Semi-Separable
   Neural PDE Solver", arXiv:2602.18248 (v1), https://arxiv.org/abs/2602.18248. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2602_18248.HSSStructure

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Maps.Proper.Basic
import TauCeti.Probability.Distributions.Gaussian.Pi

/-!
# Global Minimizers, Gaussian Exact Recovery, and Sample-Complexity Bounds (`arXiv:2602.18248v1`)

Exact representability of Hierarchical Semi-Separable (HSS) inverse operators by Neural-HSS
networks, structural characterization of regularized empirical-risk global minimizers, almost-sure
exact operator recovery under standard-Gaussian data when `d ≤ N`, and deterministic plus
probability-one standard-Gaussian counterexamples in the underdetermined regime `N < d` for
*Neural-HSS: Hierarchical Semi-Separable Neural PDE Solver* (`arXiv:2602.18248v1`), verified under
standard Lean axioms.

## Main declarations

- **Standard Gaussian distributions**: `gaussianVecMeasure`,
  `isProbabilityMeasure_gaussianVecMeasure`, `gaussianDatasetMeasure`, and
  `isProbabilityMeasure_gaussianDatasetMeasure`.
- **Global-minimizer structure**: `exists_zero_empiricalLoss_of_isHSS`,
  `IsGlobalMinimizer.structure_of_isHSS`, and `IsGlobalMinimizer.exact_recovery_of_span_eq_top`.
- **Gaussian exact recovery (`d ≤ N`)**: `gaussianVecMeasure_submodule_eq_zero`,
  `ae_span_range_eq_top_gaussianDatasetMeasure`, `thm_global_minima_exact_recovery_ae`,
  `thm_global_minima_exact_recovery_ae_of_isHSS_op`,
  `thm_global_minima_exact_recovery_ae_of_gaussian_sol`,
  `gaussianDatasetMeasure_exact_recovery_eq_one`, and `exists_exact_recovery_nontrivial_witness`.
- **Underdetermined (`N < d`) counterexamples**: `exists_globalMinimizer_ne_of_lt_dim`,
  `exists_globalMinimizer_unbounded_err_of_lt_dim`,
  `gaussianDatasetMeasure_not_exact_recovery_eq_one_of_lt_dim`,
  `not_exists_dim_free_exact_recovery`, and `not_exists_dim_free_exact_recovery_lInf`.

## Source correspondence

From `arxiv_preprint.tex`:
- `\label{thm:global_minima}`: `gaussianVecMeasure`, `gaussianDatasetMeasure`,
  `thm_global_minima_exact_recovery_ae`, `thm_global_minima_exact_recovery_ae_of_gaussian_sol`,
  `gaussianDatasetMeasure_exact_recovery_eq_one`, `exists_exact_recovery_nontrivial_witness`,
  `not_exists_dim_free_exact_recovery_lInf`.
- `\label{proof:global_minima}`: `exists_zero_empiricalLoss_of_isHSS`,
  `IsGlobalMinimizer.structure_of_isHSS`, `IsGlobalMinimizer.exact_recovery_of_span_eq_top`,
  `gaussianVecMeasure_submodule_eq_zero`, `ae_span_range_eq_top_gaussianDatasetMeasure`.
-/

public section

namespace Papers.arxiv_2602_18248

open MeasureTheory
open scoped Matrix ENNReal

/-! ### 1. Standard Gaussian Sample and Dataset Distributions -/

section GaussianMeasures

/-- Standard isotropic Gaussian distribution `N(0, I_d)` on `Fin d → ℝ`, defined as the product
measure of `d` independent `gaussianReal 0 1` coordinates. -/
noncomputable def gaussianVecMeasure (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi fun _ : Fin d ↦ ProbabilityTheory.gaussianReal 0 1

/-- Unfolded definition of `gaussianVecMeasure`. -/
theorem gaussianVecMeasure_def (d : ℕ) :
    gaussianVecMeasure d = Measure.pi fun _ : Fin d ↦ ProbabilityTheory.gaussianReal 0 1 := by rfl

/-- `gaussianVecMeasure d` is a probability measure on `Fin d → ℝ`. -/
instance isProbabilityMeasure_gaussianVecMeasure (d : ℕ) :
    IsProbabilityMeasure (gaussianVecMeasure d) := by rw [gaussianVecMeasure_def]; infer_instance

/-- Law of `N` independent standard-Gaussian vectors `(b_1, ..., b_N)` in `Fin d → ℝ`. -/
noncomputable def gaussianDatasetMeasure (N d : ℕ) : Measure (Fin N → Fin d → ℝ) :=
  Measure.pi fun _ : Fin N ↦ gaussianVecMeasure d

/-- Unfolded definition of `gaussianDatasetMeasure`. -/
theorem gaussianDatasetMeasure_def (N d : ℕ) :
    gaussianDatasetMeasure N d = Measure.pi fun _ : Fin N ↦ gaussianVecMeasure d := by rfl

/-- `gaussianDatasetMeasure N d` is a probability measure on `Fin N → Fin d → ℝ`. -/
instance isProbabilityMeasure_gaussianDatasetMeasure (N d : ℕ) :
    IsProbabilityMeasure (gaussianDatasetMeasure N d) := by
  rw [gaussianDatasetMeasure_def]; infer_instance

private theorem measure_eq_one_of_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p : Ω → Prop} (hp : ∀ᵐ x ∂μ, p x) : μ {x | p x} = 1 := by
  refine le_antisymm ((measure_mono (Set.subset_univ _)).trans_eq measure_univ) ?_
  have hc : μ {x | p x}ᶜ = 0 := ae_iff.mp hp
  calc
    (1 : ℝ≥0∞) = μ Set.univ := measure_univ.symm
    _ = μ ({x | p x} ∪ {x | p x}ᶜ) := by rw [Set.union_compl_self]
    _ ≤ μ {x | p x} + μ {x | p x}ᶜ := measure_union_le _ _
    _ = μ {x | p x} := by rw [hc, add_zero]

end GaussianMeasures

/-! ### 2. Exact Representability and Global-Minimizer Structure -/

section GlobalMinimizerStructure

private theorem listOfFn_reverse_prod_ones {d : ℕ} :
    ∀ ℓ : ℕ, (List.ofFn fun _ : Fin ℓ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)).reverse.prod = 1
  | 0 => by simp
  | ℓ + 1 => by
    rw [List.ofFn_succ, List.reverse_cons, List.prod_append, List.prod_singleton, mul_one]
    exact listOfFn_reverse_prod_ones ℓ

private theorem listOfFn_reverse_prod_ite {d : ℕ} :
    ∀ {ℓ : ℕ} (i₀ : Fin ℓ) (A : Matrix (Fin d) (Fin d) ℝ),
      (List.ofFn fun i : Fin ℓ ↦ if i = i₀ then A else 1).reverse.prod = A
  | 0, i₀, _ => i₀.elim0
  | ℓ + 1, i₀, A => by
    rw [List.ofFn_succ, List.reverse_cons, List.prod_append, List.prod_singleton]
    refine Fin.cases ?_ ?_ i₀
    · have htail :
          (fun i : Fin ℓ ↦
              if i.succ = (0 : Fin (ℓ + 1)) then A else (1 : Matrix (Fin d) (Fin d) ℝ)) =
            fun _ ↦ 1 := by ext j; simp [Fin.succ_ne_zero]
      rw [htail, listOfFn_reverse_prod_ones, one_mul]; simp
    · intro j₀
      have htail :
          (fun i : Fin ℓ ↦ if i.succ = j₀.succ then A else (1 : Matrix (Fin d) (Fin d) ℝ)) =
            fun j ↦ if j = j₀ then A else 1 := by ext j; simp [Fin.succ_inj]
      have h0 : (if (0 : Fin (ℓ + 1)) = j₀.succ then A else 1) = 1 := by
        simp [(Fin.succ_ne_zero j₀).symm]
      rw [htail, listOfFn_reverse_prod_ite j₀ A, h0, mul_one]

private theorem inv_mulVec_of_mulVec_eq {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ}
    (hUnit : IsUnit G) {u b : Fin d → ℝ} (h : G *ᵥ u = b) : u = G⁻¹ *ᵥ b := by
  have hdet : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hUnit
  rw [← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul G hdet, Matrix.one_mulVec]

private theorem mulVec_inv_mulVec {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ}
    (hUnit : IsUnit G) (b : Fin d → ℝ) : G *ᵥ (G⁻¹ *ᵥ b) = b := by
  have hdet : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hUnit
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv G hdet, Matrix.one_mulVec]

private theorem bddAbove_norm_toLp_sub_of_eq {d : ℕ} {f g : (Fin d → ℝ) → (Fin d → ℝ)}
    (hfg : ∀ x : Fin d → ℝ, f x = g x) :
    BddAbove (Set.range fun x : Fin d → ℝ ↦ ‖WithLp.toLp 2 (f x - g x)‖) :=
  ⟨0, by rintro _ ⟨x, rfl⟩; simp [hfg x]⟩

private theorem iSup_norm_toLp_sub_eq_zero {d : ℕ} {f g : (Fin d → ℝ) → (Fin d → ℝ)}
    (hfg : ∀ x : Fin d → ℝ, f x = g x) :
    (⨆ x : Fin d → ℝ, ‖WithLp.toLp 2 (f x - g x)‖) = 0 := by
  have hzero : (fun x : Fin d → ℝ ↦ ‖WithLp.toLp 2 (f x - g x)‖) = fun _ ↦ (0 : ℝ) := by
    ext x; simp [hfg x]
  rw [hzero, ciSup_const]

/-- **Exact Neural-HSS representability of HSS inverses**: if `G⁻¹` has HSS rank `r₀` on `t` and
some layer `i₀` satisfies `r₀ ≤ r i₀`, placing `G⁻¹` at layer `i₀`, identity matrices at all other
layers, and unit activation slopes `α = 1` yields a feasible Neural-HSS parameter tuple that agrees
identically with `x ↦ G⁻¹ *ᵥ x` and achieves zero regularized empirical loss (hence is a global
minimizer whenever `0 ≤ lam`). -/
theorem exists_zero_empiricalLoss_of_isHSS {r₀ L d N ℓ : ℕ} {t : ClusterTree L d}
    {G : Matrix (Fin d) (Fin d) ℝ} {r : Fin ℓ → ℕ} {lam : ℝ} {b u : Fin N → Fin d → ℝ}
    (hlam : 0 ≤ lam) (hG : IsHSS r₀ t G⁻¹) (hr : ∃ i₀ : Fin ℓ, r₀ ≤ r i₀)
    (hu : ∀ j : Fin N, u j = G⁻¹ *ᵥ b j) :
    ∃ (W : Fin ℓ → Matrix (Fin d) (Fin d) ℝ) (α : Fin ℓ → ℝ),
      (∀ i : Fin ℓ, IsHSS (r i) t (W i)) ∧ (∀ x : Fin d → ℝ, hssNetEval W α x = G⁻¹ *ᵥ x) ∧
      BddAbove (Set.range fun x : Fin d → ℝ ↦
        ‖WithLp.toLp 2 (hssNetEval W α x - G⁻¹ *ᵥ x)‖) ∧
      (⨆ x : Fin d → ℝ, ‖WithLp.toLp 2 (hssNetEval W α x - G⁻¹ *ᵥ x)‖ = 0) ∧
      empiricalLoss lam b u W α = 0 ∧ IsGlobalMinimizer t r lam b u W α := by
  obtain ⟨i₀, hi₀⟩ := hr
  let W : Fin ℓ → Matrix (Fin d) (Fin d) ℝ := fun i ↦ if i = i₀ then G⁻¹ else 1
  let α : Fin ℓ → ℝ := fun _ ↦ 1
  have hW : ∀ i : Fin ℓ, IsHSS (r i) t (W i) := fun i ↦ by
    dsimp [W]; split_ifs with h
    · subst h; exact hG.mono hi₀
    · exact one_isHSS (r i) t
  have heval : ∀ x : Fin d → ℝ, hssNetEval W α x = G⁻¹ *ᵥ x := fun x ↦ by
    rw [hssNetEval_eq_prod_of_slopes_one W x, listOfFn_reverse_prod_ite i₀ G⁻¹]
  have hloss : empiricalLoss lam b u W α = 0 := by rw [empiricalLoss_def]; simp [α, heval, hu]
  exact ⟨W, α, hW, heval, bddAbove_norm_toLp_sub_of_eq heval, iSup_norm_toLp_sub_eq_zero heval,
    hloss, (isGlobalMinimizer_iff t r lam b u W α).mpr
      ⟨hW, fun W' α' _ ↦ hloss.symm ▸ empiricalLoss_nonneg hlam b u W' α'⟩⟩

/-- **Structural characterization of global minimizers**: for `0 < lam`, invertible `G` with
`IsHSS r₀ t G⁻¹`, `∃ i₀, r₀ ≤ r i₀`, and noiseless training pairs `G *ᵥ u j = b j`, every global
minimizer `(W, α)` has zero empirical loss, unit LeakyReLU slopes `α k = 1`, linear forward map
`x ↦ (List.ofFn W).reverse.prod *ᵥ x` whose product matrix has HSS rank `∑ k, r k`, and exact
interpolation `(List.ofFn W).reverse.prod *ᵥ b j = G⁻¹ *ᵥ b j` on all training inputs. -/
theorem IsGlobalMinimizer.structure_of_isHSS {r₀ L d N ℓ : ℕ} {t : ClusterTree L d}
    {G : Matrix (Fin d) (Fin d) ℝ} {r : Fin ℓ → ℕ} {lam : ℝ} {b u : Fin N → Fin d → ℝ}
    {W : Fin ℓ → Matrix (Fin d) (Fin d) ℝ} {α : Fin ℓ → ℝ}
    (hlam : 0 < lam) (hUnit : IsUnit G) (hG : IsHSS r₀ t G⁻¹)
    (hr : ∃ i₀ : Fin ℓ, r₀ ≤ r i₀) (hub : ∀ j : Fin N, G *ᵥ u j = b j)
    (hmin : IsGlobalMinimizer t r lam b u W α) :
    empiricalLoss lam b u W α = 0 ∧ (∀ k : Fin ℓ, α k = 1) ∧
      (∀ x : Fin d → ℝ, hssNetEval W α x = (List.ofFn W).reverse.prod *ᵥ x) ∧
      IsHSS (∑ k : Fin ℓ, r k) t (List.ofFn W).reverse.prod ∧
      (∀ j : Fin N, (List.ofFn W).reverse.prod *ᵥ b j = G⁻¹ *ᵥ b j) := by
  have hu : ∀ j : Fin N, u j = G⁻¹ *ᵥ b j := fun j ↦ inv_mulVec_of_mulVec_eq hUnit (hub j)
  obtain ⟨W₀, α₀, hW₀, _, _, _, hloss₀, _⟩ := exists_zero_empiricalLoss_of_isHSS hlam.le hG hr hu
  rw [isGlobalMinimizer_iff] at hmin
  have hloss : empiricalLoss lam b u W α = 0 :=
    le_antisymm ((hmin.2 W₀ α₀ hW₀).trans_eq hloss₀) (empiricalLoss_nonneg hlam.le b u W α)
  have hsplit := hloss; rw [empiricalLoss_def] at hsplit
  have hdata_nonneg : 0 ≤ ∑ j : Fin N, ∑ p : Fin d, (hssNetEval W α (b j) p - u j p) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hreg_nonneg : 0 ≤ (lam / 2) * ∑ k : Fin ℓ, (α k - 1) ^ 2 :=
    mul_nonneg (div_nonneg hlam.le (by norm_num)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  obtain ⟨hdata_zero, hreg_zero⟩ :=
    (add_eq_zero_iff_of_nonneg hdata_nonneg hreg_nonneg).mp hsplit
  have hα : ∀ k : Fin ℓ, α k = 1 := fun k ↦ by
    have hsum_α : ∑ i : Fin ℓ, (α i - 1) ^ 2 = 0 :=
      (mul_eq_zero.mp hreg_zero).resolve_left (div_ne_zero hlam.ne' two_ne_zero)
    have hk_sq : (α k - 1) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum_α k (Finset.mem_univ k)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hk_sq)
  have heval : ∀ x : Fin d → ℝ, hssNetEval W α x = (List.ofFn W).reverse.prod *ᵥ x := fun x ↦ by
    rw [funext hα, hssNetEval_eq_prod_of_slopes_one]
  have hinterp : ∀ j : Fin N, (List.ofFn W).reverse.prod *ᵥ b j = G⁻¹ *ᵥ b j := fun j ↦ by
    have hj_sum : ∑ p : Fin d, (hssNetEval W α (b j) p - u j p) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp hdata_zero j (Finset.mem_univ j)
    ext p
    have hp_sq : (hssNetEval W α (b j) p - u j p) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hj_sum p (Finset.mem_univ p)
    rw [← heval (b j), sub_eq_zero.mp (sq_eq_zero_iff.mp hp_sq), hu j]
  exact ⟨hloss, hα, heval, isHSS_listProd t r W hmin.1, hinterp⟩

/-- **Deterministic exact operator recovery under spanning inputs**: when the training vectors
`b_1, ..., b_N` span `Fin d → ℝ`, every global minimizer `(W, α)` has unit slopes `α k = 1`,
matrix product `(List.ofFn W).reverse.prod = G⁻¹`, and zero uniform operator error over all inputs
`x : Fin d → ℝ`. -/
theorem IsGlobalMinimizer.exact_recovery_of_span_eq_top {r₀ L d N ℓ : ℕ} {t : ClusterTree L d}
    {G : Matrix (Fin d) (Fin d) ℝ} {r : Fin ℓ → ℕ} {lam : ℝ} {b u : Fin N → Fin d → ℝ}
    {W : Fin ℓ → Matrix (Fin d) (Fin d) ℝ} {α : Fin ℓ → ℝ}
    (hlam : 0 < lam) (hUnit : IsUnit G) (hG : IsHSS r₀ t G⁻¹) (hr : ∃ i₀ : Fin ℓ, r₀ ≤ r i₀)
    (hub : ∀ j : Fin N, G *ᵥ u j = b j) (hspan : Submodule.span ℝ (Set.range b) = ⊤)
    (hmin : IsGlobalMinimizer t r lam b u W α) :
    (∀ k : Fin ℓ, α k = 1) ∧ (List.ofFn W).reverse.prod = G⁻¹ ∧
      (∀ x : Fin d → ℝ, hssNetEval W α x = G⁻¹ *ᵥ x) ∧
      BddAbove (Set.range fun x : Fin d → ℝ ↦
        ‖WithLp.toLp 2 (hssNetEval W α x - G⁻¹ *ᵥ x)‖) ∧
      (⨆ x : Fin d → ℝ, ‖WithLp.toLp 2 (hssNetEval W α x - G⁻¹ *ᵥ x)‖ = 0) := by
  obtain ⟨_, hα, heval, _, hinterp⟩ := hmin.structure_of_isHSS hlam hUnit hG hr hub
  let M : Matrix (Fin d) (Fin d) ℝ := (List.ofFn W).reverse.prod
  have hle : Submodule.span ℝ (Set.range b) ≤ LinearMap.eqLocus M.mulVecLin G⁻¹.mulVecLin := by
    rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; exact hinterp j
  rw [hspan, top_le_iff] at hle
  have hmul_all : ∀ x : Fin d → ℝ, M *ᵥ x = G⁻¹ *ᵥ x := fun x ↦
    LinearMap.mem_eqLocus.mp (hle ▸ Submodule.mem_top)
  have hM_eq : M = G⁻¹ := by
    ext p q; simpa [Matrix.mulVec_single_one] using congrFun (hmul_all (Pi.single q 1)) p
  have heval_inv : ∀ x : Fin d → ℝ, hssNetEval W α x = G⁻¹ *ᵥ x := fun x ↦ by
    rw [heval x, show (List.ofFn W).reverse.prod = M from rfl, hM_eq]
  exact ⟨hα, hM_eq, heval_inv, bddAbove_norm_toLp_sub_of_eq heval_inv,
    iSup_norm_toLp_sub_eq_zero heval_inv⟩

end GlobalMinimizerStructure

/-! ### 3. Gaussian Full-Rank Spanning and Almost-Sure Exact Recovery (`d ≤ N`) -/

section GaussianExactRecovery

/-- Every proper linear subspace `V ≠ ⊤` of `Fin d → ℝ` has `gaussianVecMeasure` zero. -/
theorem gaussianVecMeasure_submodule_eq_zero {d : ℕ} (V : Submodule ℝ (Fin d → ℝ))
    (hV : V ≠ ⊤) : gaussianVecMeasure d (V : Set (Fin d → ℝ)) = 0 := by
  let μvol : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)
  rw [gaussianVecMeasure_def, TauCeti.Probability.pi_gaussianReal_eq_withDensity]
  exact withDensity_absolutelyContinuous μvol _ (Measure.addHaar_submodule μvol V hV)

private theorem measurableSet_mem_span_range {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {k d : ℕ}
    {u : X → Fin k → Fin d → ℝ} {y : X → Fin d → ℝ} (hu : Continuous u) (hy : Continuous y) :
    MeasurableSet {x : X | y x ∈ Submodule.span ℝ (Set.range (u x))} := by
  let B : ℕ → Set (Fin k → ℝ) := fun n ↦ Metric.closedBall 0 n
  let F : ∀ n : ℕ, Set (X × B n) :=
    fun n ↦ {p : X × B n | ∑ i : Fin k, p.2.1 i • u p.1 i = y p.1}
  have h_eq : {x : X | y x ∈ Submodule.span ℝ (Set.range (u x))} = ⋃ n : ℕ, Prod.fst '' F n := by
    ext x; rw [Set.mem_ofPred_eq, Submodule.mem_span_range_iff_exists_fun, Set.mem_iUnion]
    refine ⟨fun ⟨c, hc⟩ ↦ ⟨⌈‖c‖⌉₊, (x, ⟨c, ?_⟩), hc, rfl⟩, fun ⟨_, ⟨_, ⟨c, _⟩⟩, hc, rfl⟩ ↦ ⟨c, hc⟩⟩
    rw [Metric.mem_closedBall, dist_zero_right]; exact Nat.le_ceil ‖c‖
  rw [h_eq]; refine MeasurableSet.iUnion fun n ↦ ?_
  have : CompactSpace (B n) := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 n)
  refine (isClosedMap_fst_of_compactSpace _ (isClosed_eq ?_ (hy.comp continuous_fst))).measurableSet
  suffices ∀ s : Finset (Fin k), Continuous fun p : X × B n ↦ ∑ i ∈ s, p.2.1 i • u p.1 i from
    this Finset.univ
  intro s; induction s using Finset.cons_induction with
  | empty => simpa using continuous_const
  | cons a _ _ ih =>
    simp only [Finset.sum_cons]
    exact (((continuous_apply a).comp (continuous_subtype_val.comp continuous_snd)).smul
      ((continuous_apply a).comp (hu.comp continuous_fst))).add ih

private theorem finrank_span_insert_of_notMem {d : ℕ} {s : Set (Fin d → ℝ)} {x : Fin d → ℝ}
    (hx : x ∉ Submodule.span ℝ s) :
    Module.finrank ℝ (Submodule.span ℝ (insert x s)) =
      Module.finrank ℝ (Submodule.span ℝ s) + 1 := by
  let V : Submodule ℝ (Fin d → ℝ) := Submodule.span ℝ s
  rw [Submodule.span_insert]
  have hx0 : x ≠ 0 := fun h ↦ hx (h ▸ V.zero_mem)
  have hinf : (ℝ ∙ x) ⊓ V = ⊥ := by
    rw [eq_bot_iff]; rintro y ⟨hy1, hy2⟩
    rcases Submodule.mem_span_singleton.mp hy1 with ⟨c, rfl⟩
    by_cases hc : c = 0
    · simp [hc]
    · exact False.elim (hx (by simpa [hc] using V.smul_mem c⁻¹ hy2))
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq (ℝ ∙ x) V
  rw [hinf, finrank_bot, add_zero, finrank_span_singleton hx0] at hsup
  dsimp only [V] at hsup; omega

private theorem ae_finrank_span_prefix_gaussianDatasetMeasure {N d : ℕ} (hdN : d ≤ N) :
    ∀ k : ℕ, k ≤ d →
      ∀ᵐ b ∂gaussianDatasetMeasure N d,
        Module.finrank ℝ (Submodule.span ℝ (b '' {j : Fin N | j.1 < k})) = k
  | 0, _ => Filter.Eventually.of_forall fun b ↦ by
      rw [show {j : Fin N | j.1 < 0} = ∅ by ext j; simp, Set.image_empty, Submodule.span_empty,
        finrank_bot]
  | k + 1, hk1 => by
      have hkN : k < N := lt_of_lt_of_le hk1 hdN
      let j₀ : Fin N := ⟨k, hkN⟩
      let P : Fin N → Prop := fun j ↦ j ≠ j₀
      let X₁ := {j : Fin N // P j} → Fin d → ℝ
      let X₂ := {j : Fin N // ¬ P j} → Fin d → ℝ
      let μ₁ : Measure X₁ := Measure.pi fun _ ↦ gaussianVecMeasure d
      let μ₂ : Measure X₂ := Measure.pi fun _ ↦ gaussianVecMeasure d
      let subIdx : Fin k → {j : Fin N // P j} := fun i ↦
        ⟨⟨i.1, i.2.trans hkN⟩, fun h ↦ i.2.ne (congrArg Fin.val h)⟩
      let u : X₁ → Fin k → Fin d → ℝ := fun z₁ i ↦ z₁ (subIdx i)
      let idx₀ : {j : Fin N // ¬ P j} := ⟨j₀, not_not.mpr rfl⟩
      have hu_cont : Continuous (fun z : X₁ × X₂ ↦ u z.1) :=
        continuous_pi fun i ↦ (continuous_apply (subIdx i)).comp continuous_fst
      have hy_cont : Continuous (fun z : X₁ × X₂ ↦ z.2 idx₀) :=
        (continuous_apply idx₀).comp continuous_snd
      have hmeas_notMem :
          MeasurableSet {z : X₁ × X₂ | z.2 idx₀ ∉ Submodule.span ℝ (Set.range (u z.1))} :=
        (measurableSet_mem_span_range hu_cont hy_cont).compl
      have hae_prod : ∀ᵐ z ∂μ₁.prod μ₂, z.2 idx₀ ∉ Submodule.span ℝ (Set.range (u z.1)) := by
        rw [Measure.ae_prod_iff_ae_ae hmeas_notMem]
        refine Filter.Eventually.of_forall fun z₁ ↦ ?_
        let W : Submodule ℝ (Fin d → ℝ) := Submodule.span ℝ (Set.range (u z₁))
        have hW_ne : W ≠ ⊤ := fun htop ↦ by
          have hle : Module.finrank ℝ W ≤ k := by
            classical
            refine (finrank_span_le_card (Set.range (u z₁))).trans ?_
            rw [Set.toFinset_range]; exact Finset.card_image_le.trans (by simp)
          have htop_rk : Module.finrank ℝ W = d := by
            rw [htop, finrank_top, Module.finrank_pi (R := ℝ), Fintype.card_fin]
          omega
        rw [ae_iff]
        convert Measure.pi_eval_preimage_null (μ := fun _ ↦ gaussianVecMeasure d) (i := idx₀)
          (gaussianVecMeasure_submodule_eq_zero W hW_ne) using 2
        ext a; simp [W]
      have hmp : MeasurePreserving
          (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N ↦ Fin d → ℝ) P)
          (gaussianDatasetMeasure N d) (μ₁.prod μ₂) := by
        rw [gaussianDatasetMeasure_def]
        exact measurePreserving_piEquivPiSubtypeProd (fun _ ↦ gaussianVecMeasure d) P
      have hae_pull :
          ∀ᵐ b ∂gaussianDatasetMeasure N d,
            b j₀ ∉ Submodule.span ℝ (b '' {j : Fin N | j.1 < k}) := by
        filter_upwards [hmp.quasiMeasurePreserving.ae hae_prod] with b hb
        have hrange : Set.range (u fun x ↦ b x.1) = b '' {j : Fin N | j.1 < k} := by
          ext v
          exact ⟨fun ⟨i, hv⟩ ↦ ⟨⟨i.1, i.2.trans hkN⟩, i.2, hv⟩,
            fun ⟨j, hj, hv⟩ ↦ ⟨⟨j.1, hj⟩, hv⟩⟩
        dsimp only [idx₀, MeasurableEquiv.piEquivPiSubtypeProd] at hb; simpa [hrange] using hb
      filter_upwards [ae_finrank_span_prefix_gaussianDatasetMeasure hdN k (Nat.le_of_lt hk1),
        hae_pull] with b hih hnotMem
      have hset : {j : Fin N | j.1 < k + 1} = insert j₀ {j : Fin N | j.1 < k} := by
        ext j; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Fin.ext_iff, j₀]; omega
      rw [hset, Set.image_insert_eq, finrank_span_insert_of_notMem hnotMem, hih]

/-- **Almost-sure spanning of standard-Gaussian datasets (`d ≤ N`)**: when the number of samples
`N` is at least the ambient dimension `d`, `N` independent standard-Gaussian vectors in `Fin d → ℝ`
span `Fin d → ℝ` almost surely. -/
theorem ae_span_range_eq_top_gaussianDatasetMeasure {N d : ℕ} (hdN : d ≤ N) :
    ∀ᵐ b ∂gaussianDatasetMeasure N d, Submodule.span ℝ (Set.range b) = ⊤ := by
  filter_upwards [ae_finrank_span_prefix_gaussianDatasetMeasure hdN d le_rfl] with b hfin
  have htop_rk : Module.finrank ℝ (Fin d → ℝ) = d := by
    rw [Module.finrank_pi (R := ℝ), Fintype.card_fin]
  exact top_unique (Submodule.eq_top_of_finrank_eq (hfin.trans htop_rk.symm) ▸
    Submodule.span_mono (Set.image_subset_range b _))

/-- **Almost-sure exact operator recovery (`d ≤ N`)**: for `0 < lam`, invertible `G` with
`IsHSS r₀ t G⁻¹`, `∃ i₀, r₀ ≤ r i₀`, and `d ≤ N`, almost every standard-Gaussian dataset `b` has
at least one global minimizer `(W, α)` for `u j = G⁻¹ *ᵥ b j` and every global minimizer recovers
`G⁻¹` identically with unit activation slopes and zero `L^∞` operator norm error. -/
theorem thm_global_minima_exact_recovery_ae {r₀ L d N ℓ : ℕ} {t : ClusterTree L d}
    {G : Matrix (Fin d) (Fin d) ℝ} {r : Fin ℓ → ℕ} {lam : ℝ}
    (hlam : 0 < lam) (hUnit : IsUnit G) (hG : IsHSS r₀ t G⁻¹)
    (hr : ∃ i₀ : Fin ℓ, r₀ ≤ r i₀) (hdN : d ≤ N) :
    ∀ᵐ b ∂gaussianDatasetMeasure N d,
      (∃ (W : Fin ℓ → Matrix (Fin d) (Fin d) ℝ) (α : Fin ℓ → ℝ),
        IsGlobalMinimizer t r lam b (fun j ↦ G⁻¹ *ᵥ b j) W α) ∧
      ∀ (W : Fin ℓ → Matrix (Fin d) (Fin d) ℝ) (α : Fin ℓ → ℝ),
        IsGlobalMinimizer t r lam b (fun j ↦ G⁻¹ *ᵥ b j) W α →
          (∀ k : Fin ℓ, α k = 1) ∧ (List.ofFn W).reverse.prod = G⁻¹ ∧
            (∀ x : Fin d → ℝ, hssNetEval W α x = G⁻¹ *ᵥ x) ∧
            BddAbove (Set.range fun x : Fin d → ℝ ↦
              ‖WithLp.toLp 2 (hssNetEval W α x - G⁻¹ *ᵥ x)‖) ∧
            (⨆ x : Fin d → ℝ, ‖WithLp.toLp 2 (hssNetEval W α x - G⁻¹ *ᵥ x)‖ = 0) := by
  filter_upwards [ae_span_range_eq_top_gaussianDatasetMeasure hdN] with b hspan
  obtain ⟨W₀, α₀, _, _, _, _, _, hmin₀⟩ :=
    exists_zero_empiricalLoss_of_isHSS hlam.le hG hr fun _ ↦ rfl
  exact ⟨⟨W₀, α₀, hmin₀⟩, fun W α hmin ↦ hmin.exact_recovery_of_span_eq_top hlam hUnit hG hr
    (fun j ↦ mulVec_inv_mulVec hUnit (b j)) hspan⟩

/-- **Almost-sure exact operator recovery from forward HSS structure (`IsHSS r₀ t G`)**: when the
forward PDE operator `G` is invertible and satisfies `IsHSS r₀ t G`, exact inversion closure
`IsHSS.inv` implies `IsHSS r₀ t G⁻¹`, so almost-sure exact recovery holds for `d ≤ N`. -/
theorem thm_global_minima_exact_recovery_ae_of_isHSS_op {r₀ L d N ℓ : ℕ} {t : ClusterTree L d}
    {G : Matrix (Fin d) (Fin d) ℝ} {r : Fin ℓ → ℕ} {lam : ℝ}
    (hlam : 0 < lam) (hUnit : IsUnit G) (hG : IsHSS r₀ t G)
    (hr : ∃ i₀ : Fin ℓ, r₀ ≤ r i₀) (hdN : d ≤ N) :
    ∀ᵐ b ∂gaussianDatasetMeasure N d,
      (∃ (W : Fin ℓ → Matrix (Fin d) (Fin d) ℝ) (α : Fin ℓ → ℝ),
        IsGlobalMinimizer t r lam b (fun j ↦ G⁻¹ *ᵥ b j) W α) ∧
      ∀ (W : Fin ℓ → Matrix (Fin d) (Fin d) ℝ) (α : Fin ℓ → ℝ),
        IsGlobalMinimizer t r lam b (fun j ↦ G⁻¹ *ᵥ b j) W α →
          (∀ k : Fin ℓ, α k = 1) ∧ (List.ofFn W).reverse.prod = G⁻¹ ∧
            (∀ x : Fin d → ℝ, hssNetEval W α x = G⁻¹ *ᵥ x) ∧
            BddAbove (Set.range fun x : Fin d → ℝ ↦
              ‖WithLp.toLp 2 (hssNetEval W α x - G⁻¹ *ᵥ x)‖) ∧
            (⨆ x : Fin d → ℝ, ‖WithLp.toLp 2 (hssNetEval W α x - G⁻¹ *ᵥ x)‖ = 0) :=
  thm_global_minima_exact_recovery_ae hlam hUnit (hG.inv hUnit) hr hdN

/-- **Almost-sure exact operator recovery under i.i.d. standard-Gaussian solutions (`d ≤ N`)**:
under the dual reading where the PDE solutions `u j` are i.i.d. standard Gaussian and the training
right-hand sides are `b j = G *ᵥ u j`, almost every sample yields global minimizers and every
global minimizer recovers `G⁻¹` identically with unit activation slopes and zero `L^∞` error. -/
theorem thm_global_minima_exact_recovery_ae_of_gaussian_sol {r₀ L d N ℓ : ℕ} {t : ClusterTree L d}
    {G : Matrix (Fin d) (Fin d) ℝ} {r : Fin ℓ → ℕ} {lam : ℝ}
    (hlam : 0 < lam) (hUnit : IsUnit G) (hG : IsHSS r₀ t G⁻¹)
    (hr : ∃ i₀ : Fin ℓ, r₀ ≤ r i₀) (hdN : d ≤ N) :
    ∀ᵐ u ∂gaussianDatasetMeasure N d,
      (∃ (W : Fin ℓ → Matrix (Fin d) (Fin d) ℝ) (α : Fin ℓ → ℝ),
        IsGlobalMinimizer t r lam (fun j ↦ G *ᵥ u j) u W α) ∧
      ∀ (W : Fin ℓ → Matrix (Fin d) (Fin d) ℝ) (α : Fin ℓ → ℝ),
        IsGlobalMinimizer t r lam (fun j ↦ G *ᵥ u j) u W α →
          (∀ k : Fin ℓ, α k = 1) ∧ (List.ofFn W).reverse.prod = G⁻¹ ∧
            (∀ x : Fin d → ℝ, hssNetEval W α x = G⁻¹ *ᵥ x) ∧
            BddAbove (Set.range fun x : Fin d → ℝ ↦
              ‖WithLp.toLp 2 (hssNetEval W α x - G⁻¹ *ᵥ x)‖) ∧
            (⨆ x : Fin d → ℝ, ‖WithLp.toLp 2 (hssNetEval W α x - G⁻¹ *ᵥ x)‖ = 0) := by
  filter_upwards [ae_span_range_eq_top_gaussianDatasetMeasure hdN] with u hspan
  have hu : ∀ j : Fin N, u j = G⁻¹ *ᵥ (G *ᵥ u j) := fun j ↦ inv_mulVec_of_mulVec_eq hUnit rfl
  obtain ⟨W₀, α₀, _, _, _, _, _, hmin₀⟩ := exists_zero_empiricalLoss_of_isHSS hlam.le hG hr hu
  have hspan_b : Submodule.span ℝ (Set.range fun j ↦ G *ᵥ u j) = ⊤ := by
    have hrange : Set.range (fun j ↦ G *ᵥ u j) = G.mulVecLin '' Set.range u := by
      ext y; simp
    rw [hrange, ← Submodule.map_span, hspan, Submodule.map_top, eq_top_iff]
    intro y _
    exact ⟨G⁻¹ *ᵥ y, mulVec_inv_mulVec hUnit y⟩
  exact ⟨⟨W₀, α₀, hmin₀⟩, fun W α hmin ↦
    hmin.exact_recovery_of_span_eq_top hlam hUnit hG hr (fun _ ↦ rfl) hspan_b⟩

/-- **Probability-one exact operator recovery (`d ≤ N`)**: under `gaussianDatasetMeasure N d` with
`d ≤ N`, the exact-recovery event has probability `1`. -/
theorem gaussianDatasetMeasure_exact_recovery_eq_one {r₀ L d N ℓ : ℕ} {t : ClusterTree L d}
    {G : Matrix (Fin d) (Fin d) ℝ} {r : Fin ℓ → ℕ} {lam : ℝ}
    (hlam : 0 < lam) (hUnit : IsUnit G) (hG : IsHSS r₀ t G⁻¹)
    (hr : ∃ i₀ : Fin ℓ, r₀ ≤ r i₀) (hdN : d ≤ N) :
    gaussianDatasetMeasure N d
      {b | (∃ (W : Fin ℓ → Matrix (Fin d) (Fin d) ℝ) (α : Fin ℓ → ℝ),
              IsGlobalMinimizer t r lam b (fun j ↦ G⁻¹ *ᵥ b j) W α) ∧
            ∀ (W : Fin ℓ → Matrix (Fin d) (Fin d) ℝ) (α : Fin ℓ → ℝ),
              IsGlobalMinimizer t r lam b (fun j ↦ G⁻¹ *ᵥ b j) W α →
                (∀ k : Fin ℓ, α k = 1) ∧ (List.ofFn W).reverse.prod = G⁻¹ ∧
                  (∀ x : Fin d → ℝ, hssNetEval W α x = G⁻¹ *ᵥ x) ∧
                  BddAbove (Set.range fun x : Fin d → ℝ ↦
                    ‖WithLp.toLp 2 (hssNetEval W α x - G⁻¹ *ᵥ x)‖) ∧
                  (⨆ x : Fin d → ℝ, ‖WithLp.toLp 2 (hssNetEval W α x - G⁻¹ *ᵥ x)‖ = 0)} = 1 :=
  measure_eq_one_of_ae (thm_global_minima_exact_recovery_ae hlam hUnit hG hr hdN)

/-! ### 4. Sherman-Morrison Rank-One HSS Operators and Nontrivial Witness -/

private noncomputable def onesMatrix (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.vecMulVec (fun _ : Fin d ↦ (1 : ℝ)) (fun _ : Fin d ↦ (1 : ℝ))

private theorem onesMatrix_apply (d : ℕ) (p q : Fin d) : onesMatrix d p q = 1 := by
  simp [onesMatrix, Matrix.vecMulVec_apply]

private theorem onesMatrix_mul_self (d : ℕ) :
    onesMatrix d * onesMatrix d = (d : ℝ) • onesMatrix d := by
  ext p q
  simp [Matrix.mul_apply, onesMatrix_apply]

private noncomputable def shermanMorrisonInv (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  1 + (1 / 2 : ℝ) • onesMatrix d

private noncomputable def shermanMorrisonOp (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  1 - (1 / (2 + (d : ℝ))) • onesMatrix d

private theorem onesMatrix_transpose (d : ℕ) : (onesMatrix d)ᵀ = onesMatrix d := by
  ext p q; simp [onesMatrix_apply]

private theorem shermanMorrisonInv_transpose (d : ℕ) :
    (shermanMorrisonInv d)ᵀ = shermanMorrisonInv d := by
  simp [shermanMorrisonInv, Matrix.transpose_add, Matrix.transpose_smul, onesMatrix_transpose]

private theorem shermanMorrisonOp_transpose (d : ℕ) :
    (shermanMorrisonOp d)ᵀ = shermanMorrisonOp d := by
  simp [shermanMorrisonOp, Matrix.transpose_sub, Matrix.transpose_smul, onesMatrix_transpose]

private theorem shermanMorrisonOp_mul_inv (d : ℕ) :
    shermanMorrisonOp d * shermanMorrisonInv d = 1 := by
  have hd_ne : (2 : ℝ) + (d : ℝ) ≠ 0 := by positivity
  dsimp [shermanMorrisonOp, shermanMorrisonInv]
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, Matrix.smul_mul,
    Matrix.mul_smul, onesMatrix_mul_self, smul_smul, smul_smul]; ext p q
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    onesMatrix_apply, mul_one]; field_simp; ring

private theorem shermanMorrisonInv_mul_op (d : ℕ) :
    shermanMorrisonInv d * shermanMorrisonOp d = 1 := by
  have htr : (shermanMorrisonOp d * shermanMorrisonInv d)ᵀ = 1 := by
    rw [shermanMorrisonOp_mul_inv, Matrix.transpose_one]
  rwa [Matrix.transpose_mul, shermanMorrisonInv_transpose, shermanMorrisonOp_transpose] at htr

private theorem isUnit_shermanMorrisonOp (d : ℕ) : IsUnit (shermanMorrisonOp d) :=
  ⟨⟨shermanMorrisonOp d, shermanMorrisonInv d,
    shermanMorrisonOp_mul_inv d, shermanMorrisonInv_mul_op d⟩, rfl⟩

private theorem shermanMorrisonOp_inv_eq (d : ℕ) : (shermanMorrisonOp d)⁻¹ = shermanMorrisonInv d :=
  Matrix.inv_eq_right_inv (shermanMorrisonOp_mul_inv d)

private theorem shermanMorrisonInv_decomp {L d : ℕ} (t : ClusterTree L d) :
    shermanMorrisonInv d = t.blkDiagSquare (fun _ ↦ 1) +
      Matrix.vecMulVec (fun _ : Fin d ↦ (1 / 2 : ℝ)) (fun _ : Fin d ↦ (1 : ℝ)) := by
  rw [t.blkDiagSquare_one]; ext p q
  simp [shermanMorrisonInv, onesMatrix_apply, Matrix.vecMulVec_apply]

private theorem isHSS_shermanMorrisonInv {L d : ℕ} (t : ClusterTree L d) :
    IsHSS 1 t (shermanMorrisonInv d) := by
  simpa [shermanMorrisonInv_decomp t] using (blkDiagSquare_isHSS 0 t fun _ ↦ 1).add
    (isHSS_vecMulVec (r := 1) t (fun _ : Fin d ↦ (1 / 2 : ℝ)) (fun _ : Fin d ↦ (1 : ℝ)) le_rfl)

private theorem isHSS_shermanMorrisonOp {L d : ℕ} (t : ClusterTree L d) :
    IsHSS 1 t (shermanMorrisonOp d) :=
  (isHSS_inv_iff 1 t (isUnit_shermanMorrisonOp d)).mp
    ((shermanMorrisonOp_inv_eq d).symm ▸ isHSS_shermanMorrisonInv t)

/-- **Concrete non-degenerate exact-recovery witness on `ClusterTree.balanced 1 2` (`d = N = 4`)**:
exhibits a symmetric invertible `4 × 4` operator `G` whose inverse `G⁻¹` is genuinely non-diagonal
(`G⁻¹ 0 2 = 1 / 2 ≠ 0` across distinct clusters) and has rank-`1` HSS structure on
`ClusterTree.balanced 1 2`, such that two-layer rank-`1` Neural-HSS training with `N = 4`
standard-Gaussian samples achieves exact operator recovery with probability `1`. -/
theorem exists_exact_recovery_nontrivial_witness :
    ∃ G : Matrix (Fin (2 ^ 1 * 2)) (Fin (2 ^ 1 * 2)) ℝ,
      Gᵀ = G ∧ IsUnit G ∧ IsHSS 1 (ClusterTree.balanced 1 2) G ∧
      IsHSS 1 (ClusterTree.balanced 1 2) G⁻¹ ∧ G⁻¹ 0 2 ≠ 0 ∧
      gaussianDatasetMeasure 4 (2 ^ 1 * 2)
        {b | (∃ (W : Fin 2 → Matrix (Fin (2 ^ 1 * 2)) (Fin (2 ^ 1 * 2)) ℝ) (α : Fin 2 → ℝ),
                IsGlobalMinimizer (ClusterTree.balanced 1 2) (fun _ ↦ 1) 1 b
                  (fun j ↦ G⁻¹ *ᵥ b j) W α) ∧
              ∀ (W : Fin 2 → Matrix (Fin (2 ^ 1 * 2)) (Fin (2 ^ 1 * 2)) ℝ) (α : Fin 2 → ℝ),
                IsGlobalMinimizer (ClusterTree.balanced 1 2) (fun _ ↦ 1) 1 b
                  (fun j ↦ G⁻¹ *ᵥ b j) W α →
                  (∀ k : Fin 2, α k = 1) ∧ (List.ofFn W).reverse.prod = G⁻¹ ∧
                    (∀ x : Fin (2 ^ 1 * 2) → ℝ, hssNetEval W α x = G⁻¹ *ᵥ x) ∧
                    BddAbove (Set.range fun x : Fin (2 ^ 1 * 2) → ℝ ↦
                      ‖WithLp.toLp 2 (hssNetEval W α x - G⁻¹ *ᵥ x)‖) ∧
                    (⨆ x : Fin (2 ^ 1 * 2) → ℝ,
                      ‖WithLp.toLp 2 (hssNetEval W α x - G⁻¹ *ᵥ x)‖ = 0)} = 1 := by
  let d := 2 ^ 1 * 2
  let G : Matrix (Fin d) (Fin d) ℝ := shermanMorrisonOp d
  have hUnit : IsUnit G := isUnit_shermanMorrisonOp d
  have hGinv : IsHSS 1 (ClusterTree.balanced 1 2) G⁻¹ :=
    (shermanMorrisonOp_inv_eq d).symm ▸ isHSS_shermanMorrisonInv (ClusterTree.balanced 1 2)
  have h02 : G⁻¹ 0 2 ≠ 0 := by
    rw [show G⁻¹ = shermanMorrisonInv d from shermanMorrisonOp_inv_eq d]
    simp [shermanMorrisonInv, onesMatrix_apply, (by decide : (0 : Fin d) ≠ 2)]
  exact ⟨G, shermanMorrisonOp_transpose d, hUnit,
    isHSS_shermanMorrisonOp (ClusterTree.balanced 1 2), hGinv, h02,
    gaussianDatasetMeasure_exact_recovery_eq_one zero_lt_one hUnit hGinv ⟨0, le_rfl⟩
      (by decide : 2 ^ 1 * 2 ≤ 4)⟩

end GaussianExactRecovery

/-! ### 5. Underdetermined (`N < d`) Deterministic and Gaussian Counterexamples -/

section UnderdeterminedCounterexample

private theorem exists_spurious_linear_minimizer_of_lt_dim {L d N ℓ : ℕ} {t : ClusterTree L d}
    {r : Fin ℓ → ℕ} {lam : ℝ}
    {D : ∀ i : Fin (2 ^ L), Matrix (Fin (t.leafSize i)) (Fin (t.leafSize i)) ℝ}
    {w z : Fin d → ℝ} {G : Matrix (Fin d) (Fin d) ℝ} {b u : Fin N → Fin d → ℝ}
    (hNd : N < d) (hr : ∃ i₀ : Fin ℓ, 1 ≤ r i₀) (hlam : 0 ≤ lam) (hw : w ≠ 0)
    (hUnit : IsUnit G) (hGinv : G⁻¹ = t.blkDiagSquare D + Matrix.vecMulVec w z)
    (hub : ∀ j : Fin N, G *ᵥ u j = b j) :
    IsHSS 1 t G ∧ IsHSS 1 t G⁻¹ ∧
      ∃ (W : Fin ℓ → Matrix (Fin d) (Fin d) ℝ) (α : Fin ℓ → ℝ) (W₀ : Matrix (Fin d) (Fin d) ℝ),
        IsGlobalMinimizer t r lam b u W α ∧ empiricalLoss lam b u W α = 0 ∧
        (∀ x : Fin d → ℝ, hssNetEval W α x = W₀ *ᵥ x) ∧
        ∃ v : Fin d → ℝ, v ≠ 0 ∧ W₀ *ᵥ v ≠ G⁻¹ *ᵥ v := by
  have hGinv_hss : IsHSS 1 t G⁻¹ := by
    simpa [hGinv] using (blkDiagSquare_isHSS 0 t D).add (isHSS_vecMulVec (r := 1) t w z le_rfl)
  let B : Matrix (Fin N) (Fin d) ℝ := Matrix.of fun j k ↦ b j k
  have hker_ne : LinearMap.ker B.mulVecLin ≠ ⊥ := fun hbot ↦ by
    have hrn := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
    have hdom : Module.finrank ℝ (Fin d → ℝ) = d := by rw [Module.finrank_pi, Fintype.card_fin]
    have hcod : Module.finrank ℝ (LinearMap.range B.mulVecLin) ≤ N :=
      (Submodule.finrank_le _).trans (by rw [Module.finrank_pi (R := ℝ), Fintype.card_fin])
    rw [hbot, finrank_bot] at hrn; omega
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hv_orth : ∀ j : Fin N, v ⬝ᵥ b j = 0 := fun j ↦ by
    simpa [B, Matrix.mulVec, dotProduct_comm] using congrFun (LinearMap.mem_ker.mp hv_mem) j
  obtain ⟨i₀, hi₀⟩ := hr
  let W₀ : Matrix (Fin d) (Fin d) ℝ := t.blkDiagSquare D + Matrix.vecMulVec w (z + v)
  let W : Fin ℓ → Matrix (Fin d) (Fin d) ℝ := fun i ↦ if i = i₀ then W₀ else 1
  let α : Fin ℓ → ℝ := fun _ ↦ 1
  have hW₀_eq : W₀ = G⁻¹ + Matrix.vecMulVec w v := by
    rw [hGinv]; ext p q; simp [W₀, Matrix.vecMulVec_apply, mul_add, add_assoc]
  have hW_hss : ∀ i : Fin ℓ, IsHSS (r i) t (W i) := fun i ↦ by
    dsimp [W]; split_ifs with h
    · subst h; simpa [W₀] using (blkDiagSquare_isHSS 0 t D).add (isHSS_vecMulVec t w (z + v) hi₀)
    · exact one_isHSS (r i) t
  have heval : ∀ x : Fin d → ℝ, hssNetEval W α x = W₀ *ᵥ x := fun x ↦ by
    rw [hssNetEval_eq_prod_of_slopes_one W x, listOfFn_reverse_prod_ite i₀ W₀]
  have houter_mulVec : ∀ x : Fin d → ℝ, Matrix.vecMulVec w v *ᵥ x = (v ⬝ᵥ x) • w := fun x ↦ by
    ext p; simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have heval_train : ∀ j : Fin N, hssNetEval W α (b j) = u j := fun j ↦ by
    rw [heval (b j), hW₀_eq, Matrix.add_mulVec, houter_mulVec (b j), hv_orth j, zero_smul,
      add_zero, inv_mulVec_of_mulVec_eq hUnit (hub j)]
  have hloss : empiricalLoss lam b u W α = 0 := by rw [empiricalLoss_def]; simp [α, heval_train]
  have hvv_pos : 0 < v ⬝ᵥ v := by
    obtain ⟨q₀, hq₀⟩ := Function.ne_iff.mp hv_ne
    exact lt_of_lt_of_le (mul_self_pos.mpr hq₀)
      (Finset.single_le_sum (fun q _ ↦ mul_self_nonneg (v q)) (Finset.mem_univ q₀))
  have hv_disagree : W₀ *ᵥ v ≠ G⁻¹ *ᵥ v := by
    rw [hW₀_eq, Matrix.add_mulVec, houter_mulVec v]; intro heq
    exact (smul_ne_zero hvv_pos.ne' hw) (add_left_cancel (heq.trans (add_zero _).symm))
  exact ⟨(isHSS_inv_iff 1 t hUnit).mp hGinv_hss, hGinv_hss, W, α, W₀,
    (isGlobalMinimizer_iff t r lam b u W α).mpr
      ⟨hW_hss, fun W' α' _ ↦ hloss.symm ▸ empiricalLoss_nonneg hlam b u W' α'⟩,
    hloss, heval, v, hv_ne, hv_disagree⟩

/-- **Deterministic failure of unique global-minimizer recovery when `N < d` and `1 ≤ r i₀`**:
for every invertible operator `G` whose inverse has the rank-one HSS form
`G⁻¹ = t.blkDiagSquare D + Matrix.vecMulVec w z` with `w ≠ 0` and **every** dataset `b, u` of size
`N < d` satisfying `G *ᵥ u j = b j`, there exists a nonzero vector `v` orthogonal to all training
inputs `b j` and a feasible Neural-HSS global minimizer `(W, α)` achieving zero regularized
empirical loss yet satisfying `hssNetEval W α v ≠ G⁻¹ *ᵥ v`. -/
theorem exists_globalMinimizer_ne_of_lt_dim {L d N ℓ : ℕ} {t : ClusterTree L d} {r : Fin ℓ → ℕ}
    {lam : ℝ} {D : ∀ i : Fin (2 ^ L), Matrix (Fin (t.leafSize i)) (Fin (t.leafSize i)) ℝ}
    {w z : Fin d → ℝ} {G : Matrix (Fin d) (Fin d) ℝ} {b u : Fin N → Fin d → ℝ}
    (hNd : N < d) (hr : ∃ i₀ : Fin ℓ, 1 ≤ r i₀) (hlam : 0 ≤ lam) (hw : w ≠ 0)
    (hUnit : IsUnit G) (hGinv : G⁻¹ = t.blkDiagSquare D + Matrix.vecMulVec w z)
    (hub : ∀ j : Fin N, G *ᵥ u j = b j) :
    IsHSS 1 t G ∧ IsHSS 1 t G⁻¹ ∧
      ∃ (W : Fin ℓ → Matrix (Fin d) (Fin d) ℝ) (α : Fin ℓ → ℝ),
        IsGlobalMinimizer t r lam b u W α ∧ empiricalLoss lam b u W α = 0 ∧
        ∃ v : Fin d → ℝ, v ≠ 0 ∧ hssNetEval W α v ≠ G⁻¹ *ᵥ v := by
  obtain ⟨hG, hGinv_hss, W, α, W₀, hmin, hloss, heval, v, hv_ne, hv_dis⟩ :=
    exists_spurious_linear_minimizer_of_lt_dim hNd hr hlam hw hUnit hGinv hub
  exact ⟨hG, hGinv_hss, W, α, hmin, hloss, v, hv_ne, by rwa [heval v]⟩

/-- **Deterministic unbounded `L^∞` operator error of spurious global minimizers (`N < d`)**:
under the exact hypotheses of `exists_globalMinimizer_ne_of_lt_dim`, the spurious linear global
minimizer `(W, α)` incurs strictly positive Euclidean error on a unit vector and arbitrarily large
(unbounded) Euclidean error across `Fin d → ℝ`. -/
theorem exists_globalMinimizer_unbounded_err_of_lt_dim {L d N ℓ : ℕ} {t : ClusterTree L d}
    {r : Fin ℓ → ℕ} {lam : ℝ}
    {D : ∀ i : Fin (2 ^ L), Matrix (Fin (t.leafSize i)) (Fin (t.leafSize i)) ℝ}
    {w z : Fin d → ℝ} {G : Matrix (Fin d) (Fin d) ℝ} {b u : Fin N → Fin d → ℝ}
    (hNd : N < d) (hr : ∃ i₀ : Fin ℓ, 1 ≤ r i₀) (hlam : 0 ≤ lam) (hw : w ≠ 0)
    (hUnit : IsUnit G) (hGinv : G⁻¹ = t.blkDiagSquare D + Matrix.vecMulVec w z)
    (hub : ∀ j : Fin N, G *ᵥ u j = b j) :
    IsHSS 1 t G ∧ IsHSS 1 t G⁻¹ ∧
      ∃ (W : Fin ℓ → Matrix (Fin d) (Fin d) ℝ) (α : Fin ℓ → ℝ),
        IsGlobalMinimizer t r lam b u W α ∧ empiricalLoss lam b u W α = 0 ∧
        (∃ x : Fin d → ℝ, ‖WithLp.toLp 2 x‖ = 1 ∧
          0 < ‖WithLp.toLp 2 (hssNetEval W α x - G⁻¹ *ᵥ x)‖) ∧
        (∀ M : ℝ, ∃ x : Fin d → ℝ, M < ‖WithLp.toLp 2 (hssNetEval W α x - G⁻¹ *ᵥ x)‖) ∧
        ¬ BddAbove (Set.range fun x : Fin d → ℝ ↦
          ‖WithLp.toLp 2 (hssNetEval W α x - G⁻¹ *ᵥ x)‖) := by
  obtain ⟨hG, hGinv_hss, W, α, W₀, hmin, hloss, heval, v, hv_ne, hv_dis⟩ :=
    exists_spurious_linear_minimizer_of_lt_dim hNd hr hlam hw hUnit hGinv hub
  let e : Fin d → ℝ := W₀ *ᵥ v - G⁻¹ *ᵥ v
  have hv_pos : 0 < ‖WithLp.toLp 2 v‖ := norm_pos_iff.mpr fun h ↦
    hv_ne (by simpa using congrArg WithLp.ofLp h)
  have he_pos : 0 < ‖WithLp.toLp 2 e‖ := norm_pos_iff.mpr fun h ↦
    hv_dis (sub_eq_zero.mp (by simpa [e] using congrArg WithLp.ofLp h))
  have hscale : ∀ c : ℝ,
      ‖WithLp.toLp 2 (hssNetEval W α (c • v) - G⁻¹ *ᵥ (c • v))‖ =
        |c| * ‖WithLp.toLp 2 e‖ := fun c ↦ by
    have hsub : hssNetEval W α (c • v) - G⁻¹ *ᵥ (c • v) = c • e := by
      rw [heval (c • v), Matrix.mulVec_smul, Matrix.mulVec_smul, ← smul_sub]
    rw [hsub, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]
  have hunit_wit : ∃ x : Fin d → ℝ, ‖WithLp.toLp 2 x‖ = 1 ∧
      0 < ‖WithLp.toLp 2 (hssNetEval W α x - G⁻¹ *ᵥ x)‖ := by
    refine ⟨‖WithLp.toLp 2 v‖⁻¹ • v, ?_, ?_⟩
    · rw [WithLp.toLp_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_pos),
        inv_mul_cancel₀ hv_pos.ne']
    · rw [hscale, abs_of_pos (inv_pos.mpr hv_pos)]
      exact mul_pos (inv_pos.mpr hv_pos) he_pos
  have hunb : ∀ M : ℝ, ∃ x : Fin d → ℝ, M < ‖WithLp.toLp 2 (hssNetEval W α x - G⁻¹ *ᵥ x)‖ := by
    intro M
    let c : ℝ := (max M 0 + 1) / ‖WithLp.toLp 2 e‖
    have hc_pos : 0 < c := div_pos (by linarith [le_max_right M 0]) he_pos
    refine ⟨c • v, ?_⟩
    rw [hscale, abs_of_pos hc_pos, div_mul_cancel₀ _ he_pos.ne']
    linarith [le_max_left M 0]
  have hnot_bdd : ¬ BddAbove (Set.range fun x : Fin d → ℝ ↦
      ‖WithLp.toLp 2 (hssNetEval W α x - G⁻¹ *ᵥ x)‖) := by
    rintro ⟨M, hM⟩
    obtain ⟨x, hx⟩ := hunb M
    exact not_lt_of_ge (hM ⟨x, rfl⟩) hx
  exact ⟨hG, hGinv_hss, W, α, hmin, hloss, hunit_wit, hunb, hnot_bdd⟩

private theorem shermanMorrison_spurious_minimizer {L d N : ℕ} (t : ClusterTree L d)
    {lam : ℝ} (hNd : N < d) (hlam : 0 ≤ lam) (b : Fin N → Fin d → ℝ) :
    ∃ (W : Fin 1 → Matrix (Fin d) (Fin d) ℝ) (α : Fin 1 → ℝ),
      IsGlobalMinimizer t (fun _ ↦ 1) lam b (fun j ↦ (shermanMorrisonOp d)⁻¹ *ᵥ b j) W α ∧
      ∃ x : Fin d → ℝ, hssNetEval W α x ≠ (shermanMorrisonOp d)⁻¹ *ᵥ x := by
  have hw_ne : (fun _ : Fin d ↦ (1 / 2 : ℝ)) ≠ 0 := fun h ↦ by
    have h0 := congrFun h ⟨0, Nat.zero_lt_of_lt hNd⟩; norm_num at h0
  have hUnit := isUnit_shermanMorrisonOp d
  obtain ⟨_, _, W, α, hmin, _, v, _, hv_ne⟩ :=
    exists_globalMinimizer_ne_of_lt_dim (t := t) (r := fun _ : Fin 1 ↦ 1) hNd ⟨0, le_rfl⟩ hlam
      hw_ne hUnit ((shermanMorrisonOp_inv_eq d).trans (shermanMorrisonInv_decomp t))
      (fun j ↦ mulVec_inv_mulVec hUnit (b j))
  exact ⟨W, α, hmin, v, hv_ne⟩

/-- **Probability-one failure of exact recovery under `gaussianDatasetMeasure` when `N < d`**:
on every balanced cluster tree `ClusterTree.balanced L k` (`1 ≤ L`, `1 ≤ k`, `d = 2 ^ L * k`) and
for every sample count `N < d` and regularization weight `0 < lam`, the explicit symmetric
invertible rank-`1` HSS operator `G = (1 + (1 / 2) • 1 1ᵀ)⁻¹` has non-diagonal inverse `G⁻¹`
with `G⁻¹ p q ≠ 0` for all `p ≠ q`, yet with probability `1` under `gaussianDatasetMeasure N d`
there exists a rank-`1` Neural-HSS global minimizer `(W, α)` that fails to recover `G⁻¹`. -/
theorem gaussianDatasetMeasure_not_exact_recovery_eq_one_of_lt_dim {L k N : ℕ} {lam : ℝ}
    (hL : 1 ≤ L) (hk : 1 ≤ k) (hNd : N < 2 ^ L * k) (hlam : 0 < lam) :
    ∃ G : Matrix (Fin (2 ^ L * k)) (Fin (2 ^ L * k)) ℝ,
      Gᵀ = G ∧ IsUnit G ∧ IsHSS 1 (ClusterTree.balanced L k) G ∧
      IsHSS 1 (ClusterTree.balanced L k) G⁻¹ ∧
      (∃ p q : Fin (2 ^ L * k), p ≠ q ∧ G⁻¹ p q ≠ 0) ∧
      (∀ p q : Fin (2 ^ L * k), p ≠ q → G⁻¹ p q ≠ 0) ∧
      gaussianDatasetMeasure N (2 ^ L * k)
        {b | ∃ (W : Fin 1 → Matrix (Fin (2 ^ L * k)) (Fin (2 ^ L * k)) ℝ) (α : Fin 1 → ℝ),
          IsGlobalMinimizer (ClusterTree.balanced L k) (fun _ ↦ 1) lam b
            (fun j ↦ G⁻¹ *ᵥ b j) W α ∧
          ∃ x : Fin (2 ^ L * k) → ℝ, hssNetEval W α x ≠ G⁻¹ *ᵥ x} = 1 := by
  let d := 2 ^ L * k
  let t := ClusterTree.balanced L k
  let G : Matrix (Fin d) (Fin d) ℝ := shermanMorrisonOp d
  have hd2 : 2 ≤ d := (show 2 = 2 ^ 1 * 1 by norm_num).trans_le
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hL) hk)
  have hGinv_eq : G⁻¹ = shermanMorrisonInv d := shermanMorrisonOp_inv_eq d
  have hoff : ∀ p q : Fin d, p ≠ q → G⁻¹ p q ≠ 0 := fun p q hpq ↦ by
    rw [hGinv_eq]; simp [shermanMorrisonInv, onesMatrix_apply, hpq]
  let p₀ : Fin d := ⟨0, by omega⟩
  let p₁ : Fin d := ⟨1, by omega⟩
  have hp01 : p₀ ≠ p₁ := fun h ↦ by cases Fin.ext_iff.mp h
  refine ⟨G, shermanMorrisonOp_transpose d, isUnit_shermanMorrisonOp d, isHSS_shermanMorrisonOp t,
    hGinv_eq ▸ isHSS_shermanMorrisonInv t, ⟨p₀, p₁, hp01, hoff p₀ p₁ hp01⟩, hoff,
    measure_eq_one_of_ae
      (Filter.Eventually.of_forall (shermanMorrison_spurious_minimizer t hNd hlam.le))⟩

/-- **Refutation of dimension-free sample complexity `N ≥ C * ∑ r_i` across balanced trees**:
for every putative dimension-independent constant `C > 0` and regularization weight `0 < lam`,
there exist a balanced cluster tree `ClusterTree.balanced L 2` (`1 ≤ L`), a positive sample size
`1 ≤ N` satisfying `(N : ℝ) ≥ C * (∑ _ : Fin 1, (1 : ℝ))`, and a symmetric invertible rank-`1` HSS
operator `G` (with `IsHSS 1 t G⁻¹` and non-diagonal `G⁻¹`) for which the exact-recovery event has
`gaussianDatasetMeasure` equal to `0`. -/
theorem not_exists_dim_free_exact_recovery {C lam : ℝ} (hC : 0 < C) (hlam : 0 < lam) :
    ∃ (L N : ℕ) (G : Matrix (Fin (2 ^ L * 2)) (Fin (2 ^ L * 2)) ℝ),
      1 ≤ L ∧ 1 ≤ N ∧ C * (∑ _ : Fin 1, (1 : ℝ)) ≤ (N : ℝ) ∧
      IsUnit G ∧ IsHSS 1 (ClusterTree.balanced L 2) G ∧
      IsHSS 1 (ClusterTree.balanced L 2) G⁻¹ ∧
      (∃ p q : Fin (2 ^ L * 2), p ≠ q ∧ G⁻¹ p q ≠ 0) ∧
      gaussianDatasetMeasure N (2 ^ L * 2)
        {b | ∀ (W : Fin 1 → Matrix (Fin (2 ^ L * 2)) (Fin (2 ^ L * 2)) ℝ) (α : Fin 1 → ℝ),
          IsGlobalMinimizer (ClusterTree.balanced L 2) (fun _ ↦ 1) lam b
            (fun j ↦ G⁻¹ *ᵥ b j) W α →
          ∀ x : Fin (2 ^ L * 2) → ℝ, hssNetEval W α x = G⁻¹ *ᵥ x} = 0 := by
  let N : ℕ := ⌈C⌉₊; let L : ℕ := N + 1; let d := 2 ^ L * 2
  let t := ClusterTree.balanced L 2; let G : Matrix (Fin d) (Fin d) ℝ := shermanMorrisonOp d
  have hNd : N < d := lt_of_lt_of_le ((Nat.lt_succ_self N).trans Nat.lt_two_pow_self)
    (Nat.le_mul_of_pos_right _ (by norm_num))
  have hGinv_eq : G⁻¹ = shermanMorrisonInv d := shermanMorrisonOp_inv_eq d
  let p₀ : Fin d := ⟨0, by omega⟩; let p₁ : Fin d := ⟨1, by omega⟩
  have hp01 : p₀ ≠ p₁ := fun h ↦ by cases Fin.ext_iff.mp h
  have hoff01 : G⁻¹ p₀ p₁ ≠ 0 := by rw [hGinv_eq]; simp [shermanMorrisonInv, onesMatrix_apply, hp01]
  have hemp :
      {b : Fin N → Fin d → ℝ | ∀ (W : Fin 1 → Matrix (Fin d) (Fin d) ℝ) (α : Fin 1 → ℝ),
        IsGlobalMinimizer t (fun _ ↦ 1) lam b (fun j ↦ G⁻¹ *ᵥ b j) W α →
          ∀ x : Fin d → ℝ, hssNetEval W α x = G⁻¹ *ᵥ x} = ∅ := by
    ext b; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall]
    obtain ⟨W, α, hmin, v, hv⟩ := shermanMorrison_spurious_minimizer t hNd hlam.le b
    exact ⟨W, α, hmin, v, hv⟩
  refine ⟨L, N, G, Nat.succ_le_succ (Nat.zero_le N), Nat.ceil_pos.mpr hC,
    by simpa using Nat.le_ceil C, isUnit_shermanMorrisonOp d, isHSS_shermanMorrisonOp t,
    hGinv_eq ▸ isHSS_shermanMorrisonInv t, ⟨p₀, p₁, hp01, hoff01⟩, ?_⟩
  rw [hemp, measure_empty]

/-- **Direct `L^∞` refutation of dimension-free exact recovery**: for every putative constant
`C > 0` and regularization weight `0 < lam`, there exist `1 ≤ L`, `1 ≤ N` with
`C * (∑ _ : Fin 1, (1 : ℝ)) ≤ N`, and a symmetric invertible rank-`1` HSS operator `G` with
non-diagonal rank-`1` HSS inverse `G⁻¹` such that with probability `1` under
`gaussianDatasetMeasure N (2 ^ L * 2)` there exists a global minimizer `(W, α)` with strictly
positive Euclidean error on a unit vector and unbounded `L^∞` error over `Fin (2 ^ L * 2) → ℝ`. -/
theorem not_exists_dim_free_exact_recovery_lInf {C lam : ℝ} (hC : 0 < C) (hlam : 0 < lam) :
    ∃ (L N : ℕ) (G : Matrix (Fin (2 ^ L * 2)) (Fin (2 ^ L * 2)) ℝ),
      1 ≤ L ∧ 1 ≤ N ∧ C * (∑ _ : Fin 1, (1 : ℝ)) ≤ (N : ℝ) ∧
      Gᵀ = G ∧ IsUnit G ∧ IsHSS 1 (ClusterTree.balanced L 2) G ∧
      IsHSS 1 (ClusterTree.balanced L 2) G⁻¹ ∧
      (∃ p q : Fin (2 ^ L * 2), p ≠ q ∧ G⁻¹ p q ≠ 0) ∧
      gaussianDatasetMeasure N (2 ^ L * 2)
        {b | ∃ (W : Fin 1 → Matrix (Fin (2 ^ L * 2)) (Fin (2 ^ L * 2)) ℝ) (α : Fin 1 → ℝ),
          IsGlobalMinimizer (ClusterTree.balanced L 2) (fun _ ↦ 1) lam b
            (fun j ↦ G⁻¹ *ᵥ b j) W α ∧
          (∃ x : Fin (2 ^ L * 2) → ℝ, ‖WithLp.toLp 2 x‖ = 1 ∧
            0 < ‖WithLp.toLp 2 (hssNetEval W α x - G⁻¹ *ᵥ x)‖) ∧
          ¬ BddAbove (Set.range fun x : Fin (2 ^ L * 2) → ℝ ↦
            ‖WithLp.toLp 2 (hssNetEval W α x - G⁻¹ *ᵥ x)‖)} = 1 := by
  let N : ℕ := ⌈C⌉₊; let L : ℕ := N + 1; let d := 2 ^ L * 2
  let t := ClusterTree.balanced L 2; let G : Matrix (Fin d) (Fin d) ℝ := shermanMorrisonOp d
  have hNd : N < d := lt_of_lt_of_le ((Nat.lt_succ_self N).trans Nat.lt_two_pow_self)
    (Nat.le_mul_of_pos_right _ (by norm_num))
  have hGinv_eq : G⁻¹ = shermanMorrisonInv d := shermanMorrisonOp_inv_eq d
  have hUnit : IsUnit G := isUnit_shermanMorrisonOp d
  have hw_ne : (fun _ : Fin d ↦ (1 / 2 : ℝ)) ≠ 0 := fun h ↦ by
    have h0 := congrFun h ⟨0, Nat.zero_lt_of_lt hNd⟩; norm_num at h0
  let p₀ : Fin d := ⟨0, by omega⟩; let p₁ : Fin d := ⟨1, by omega⟩
  have hp01 : p₀ ≠ p₁ := fun h ↦ by cases Fin.ext_iff.mp h
  have hoff01 : G⁻¹ p₀ p₁ ≠ 0 := by rw [hGinv_eq]; simp [shermanMorrisonInv, onesMatrix_apply, hp01]
  refine ⟨L, N, G, Nat.succ_le_succ (Nat.zero_le N), Nat.ceil_pos.mpr hC,
    by simpa using Nat.le_ceil C, shermanMorrisonOp_transpose d, hUnit,
    isHSS_shermanMorrisonOp t, hGinv_eq ▸ isHSS_shermanMorrisonInv t,
    ⟨p₀, p₁, hp01, hoff01⟩, measure_eq_one_of_ae (Filter.Eventually.of_forall fun b ↦ ?_)⟩
  obtain ⟨_, _, W, α, hmin, _, hunit_wit, _, hnot_bdd⟩ :=
    exists_globalMinimizer_unbounded_err_of_lt_dim (t := t) (r := fun _ : Fin 1 ↦ 1) hNd
      ⟨0, le_rfl⟩ hlam.le hw_ne hUnit (hGinv_eq.trans (shermanMorrisonInv_decomp t))
      (fun j ↦ mulVec_inv_mulVec hUnit (b j))
  exact ⟨W, α, hmin, hunit_wit, hnot_bdd⟩

end UnderdeterminedCounterexample

end Papers.arxiv_2602_18248

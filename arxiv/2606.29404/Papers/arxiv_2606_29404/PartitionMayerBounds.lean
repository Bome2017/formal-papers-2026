module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Philipp Neumann, "A Multi-Body
   Dobrushin-Sokal Criterion -- Part II", arXiv:2606.29404 (v1),
   https://arxiv.org/abs/2606.29404. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_29404.CorrelationHierarchy
public import Papers.arxiv_2606_29404.WeightProducts
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Partition Function and Mayer Series Bounds on Weight-Finite Volumes

This module formalizes the finite-volume inductive bounds, exhaustion to arbitrary $r$-finite
reference volumes, exponential identity $Z_\Lambda(z) = \exp(M_\Lambda(z)) \ne 0$, and absolute
convergence bounds for the grand partition function and Mayer series from `arXiv:2606.29404v1` under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2606.29404».poissonEvalENNReal_restrictActivity_eq_tsum`,
  `poissonEval_restrictActivity_eq_tsum`, `volMayerSeries_eq_tsum`,
  `absCorrSeries_compl_singleton_eq_mul_tsum`, `absCorrSeries_compl_singleton_eq_tsum`,
  `absCorrSeries_mono`, `absCorrSeries_le_compl_singleton`, `absCorrSeries_sdiff_singleton_le`,
  `norm_effectiveActivity_le_of_le`: restricted-volume series representations, monotonicity in the
  reference volume, and effective activity norm bounds.
* `IsSimplePotential.poissonEvalENNReal_boltzmannFactor_eq_tsum_finsetPow`,
  `IsSimplePotential.volPartitionFun_eq_tsum_finsetPow`: simple-subset expansions of the grand
  partition function and its majorant.
* `Papers.«arxiv-2606.29404».poissonEvalENNReal_boltzmannFactor_finset_le`,
  `volPartitionFun_finset_bounds`, `poissonEvalENNReal_ursellFun_insert_eq`,
  `poissonEvalENNReal_ursellFun_finset_le`: finite-volume inductive bounds on $Z_F(z)$,
  $\pi^{|z| \mathbf 1_F}[|\kappa|]$, and $\pi^{|z| \mathbf 1_F}[|\varphi|]$.
* `Papers.«arxiv-2606.29404».poissonEvalENNReal_restrictActivity_le_of_finset`,
  `poissonEvalENNReal_ursellFun_le_tsum_neg_log`,
  `poissonEvalENNReal_boltzmannFactor_le_tprod_one_add`, `volPartitionFun_eq_exp_volMayerSeries`,
  `tprod_one_sub_le_norm_volPartitionFun`, `volPartitionFun_mayerSeries_bounds`:
  exhaustion to arbitrary $r$-finite volumes and the full partition-function and Mayer-series
  bounds.

## Source correspondence

* `arXiv:2606.29404v1`, Subsection 2.4 (`\label{cor:Z-M-r-bounds}`, `\label{eq:zhat-leq-r}`) and
  Subsection 5.3 (`\label{eq:zhat-xi-r-1}`).
-/

public section

namespace Papers.arxiv_2606_29404

open scoped ENNReal NNReal

/-! ### 1. Restricted-Volume Series, Monotonicity, and Effective-Activity Estimates -/

private lemma enorm_restrictActivity {X : Type*} (Λ : Set X) (z : X → ℂ) :
    (fun y ↦ ‖restrictActivity Λ z y‖ₑ) = restrictActivity Λ fun y ↦ ‖z y‖ₑ := by
  ext y; by_cases hy : y ∈ Λ <;> simp [hy]

private lemma enorm_configPow {X : Type*} (z : X → ℂ) (n : X →₀ ℕ) :
    ‖configPow z n‖ₑ = configPow (fun x ↦ ‖z x‖ₑ) n := by
  classical
  rw [configPow_def, configPow_def, Finsupp.prod, Finsupp.prod]
  induction n.support using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, eNorm_mul, eNorm_pow, ih]

private lemma ofReal_configPow_norm {X : Type*} (z : X → ℂ) (n : X →₀ ℕ) :
    ENNReal.ofReal (configPow (fun x ↦ ‖z x‖) n) = configPow (fun x ↦ ‖z x‖ₑ) n := by
  classical
  rw [configPow_def, configPow_def, Finsupp.prod, Finsupp.prod,
    ENNReal.ofReal_prod_of_nonneg fun x _ ↦ pow_nonneg (norm_nonneg _) _]
  exact Finset.prod_congr rfl fun x _ ↦ by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private lemma finsetPow_norm_nonneg {X : Type*} (z : X → ℂ) (S : Finset X) :
    0 ≤ finsetPow (fun x ↦ ‖z x‖) S := by
  rw [finsetPow_def]; exact Finset.prod_nonneg fun _ _ ↦ norm_nonneg _

private lemma configPow_norm_nonneg {X : Type*} (z : X → ℂ) (n : X →₀ ℕ) :
    0 ≤ configPow (fun x ↦ ‖z x‖) n := by
  rw [configPow_def, Finsupp.prod]; exact Finset.prod_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _

private lemma ofReal_finsetPow_norm {X : Type*} (z : X → ℂ) (S : Finset X) :
    ENNReal.ofReal (finsetPow (fun x ↦ ‖z x‖) S) = finsetPow (fun x ↦ ‖z x‖ₑ) S := by
  rw [finsetPow_def, finsetPow_def,
    ENNReal.ofReal_prod_of_nonneg fun x _ ↦ norm_nonneg _]
  exact Finset.prod_congr rfl fun x _ ↦ ofReal_norm (z x)

private lemma configPow_mono {X : Type*} {w₁ w₂ : X → ℝ≥0∞} (hw : ∀ x, w₁ x ≤ w₂ x)
    (n : X →₀ ℕ) : configPow w₁ n ≤ configPow w₂ n := by
  classical
  rw [configPow_def, configPow_def, Finsupp.prod, Finsupp.prod]
  exact Finset.prod_le_prod fun x _ ↦ pow_le_pow_left' (hw x) _

private lemma isSupportedOn_mono {X : Type*} {Λ₁ Λ₂ : Set X} (hΛ : Λ₁ ⊆ Λ₂) {n : X →₀ ℕ}
    (hn : IsSupportedOn n Λ₁) : IsSupportedOn n Λ₂ :=
  isSupportedOn_iff.mpr fun x hnx ↦ hΛ (isSupportedOn_iff.mp hn x hnx)

private lemma configPow_restrictActivity_eq_of_isSupportedOn {X M : Type*} [CommMonoidWithZero M]
    {Λ : Set X} {n : X →₀ ℕ} (hn : IsSupportedOn n Λ) (w : X → M) :
    configPow (restrictActivity Λ w) n = configPow w n := by
  rw [configPow_def, configPow_def, Finsupp.prod, Finsupp.prod]
  exact Finset.prod_congr rfl fun y hy ↦ by
    rw [restrictActivity_of_mem w (isSupportedOn_iff.mp hn y (Finsupp.mem_support_iff.mp hy))]

private lemma configPow_restrictActivity_eq_zero_of_not_isSupportedOn {X M : Type*}
    [CommMonoidWithZero M] {Λ : Set X} {n : X →₀ ℕ} (hn : ¬ IsSupportedOn n Λ) (w : X → M) :
    configPow (restrictActivity Λ w) n = 0 := by
  rw [isSupportedOn_iff] at hn; push Not at hn; rcases hn with ⟨y, hny, hyΛ⟩
  rw [configPow_def, Finsupp.prod]
  exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hny)
    (by rw [restrictActivity_of_notMem w hyΛ, zero_pow hny])

private lemma finsetConfig_injective {X : Type*} :
    Function.Injective (finsetConfig : Finset X → X →₀ ℕ) := fun S₁ S₂ h ↦
  Finset.ext fun y ↦ by
    have hy := congrArg (fun f : X →₀ ℕ ↦ f y) h
    rw [finsetConfig_apply, finsetConfig_apply] at hy
    by_cases h1 : y ∈ S₁ <;> by_cases h2 : y ∈ S₂ <;> simp_all

private lemma isSupportedOn_finsetConfig {X : Type*} {Λ : Set X} {S : Finset X}
    (hS : (S : Set X) ⊆ Λ) : IsSupportedOn (finsetConfig S) Λ :=
  isSupportedOn_iff.mpr fun y hy ↦ by
    rw [finsetConfig_apply] at hy
    split_ifs at hy with hyS
    · exact hS hyS
    · exact absurd rfl hy

private lemma finsetConfig_support_of_isSimpleConfig {X : Type*} {n : X →₀ ℕ}
    (hn : IsSimpleConfig n) : finsetConfig n.support = n := by
  ext y; rw [finsetConfig_apply]
  have hle := isSimpleConfig_iff.mp hn y
  by_cases hy : y ∈ n.support
  · have hny : n y ≠ 0 := Finsupp.mem_support_iff.mp hy; simp [hy]; lia
  · simp [hy, Finsupp.notMem_support_iff.mp hy]

private lemma tsum_subtype_ofReal_eq {ι : Type*} {f : ι → ℝ≥0∞} {g : ι → ℝ}
    (hg0 : ∀ i, 0 ≤ g i) (hfg : ∀ i, f i = ENNReal.ofReal (g i)) (hfin : (∑' i, f i) < ⊤) :
    Summable g ∧ (∑' i, f i).toReal = ∑' i, g i := by
  have hsum : Summable g :=
    (ENNReal.summable_toReal hfin.ne).congr fun i ↦ by rw [hfg i, ENNReal.toReal_ofReal (hg0 i)]
  refine ⟨hsum, ?_⟩
  have hof : ∑' i, f i = ENNReal.ofReal (∑' i, g i) := by
    rw [ENNReal.ofReal_tsum_of_nonneg hg0 hsum]; exact tsum_congr hfg
  rw [hof, ENNReal.toReal_ofReal (tsum_nonneg hg0)]

/-- Restricted-volume $\overline{\mathbb R}_+$-valued Poisson evaluation as a subtype sum over
$\mathbf N(\Lambda)$. -/
theorem poissonEvalENNReal_restrictActivity_eq_tsum {X : Type*} (Λ : Set X) (w : X → ℝ≥0∞)
    (g : (X →₀ ℕ) → ℝ≥0∞) :
    poissonEvalENNReal (restrictActivity Λ w) g =
      ∑' n : {n : X →₀ ℕ // IsSupportedOn n Λ},
        configPow w n.1 / (configFactorial n.1 : ℝ≥0∞) * g n.1 := by
  rw [poissonEvalENNReal_def]
  refine tsum_eq_tsum_of_ne_zero_bij (fun n ↦ n.1.1)
    (fun _ _ h ↦ Subtype.ext (Subtype.ext h)) ?_ fun n ↦ by
      rw [configPow_restrictActivity_eq_of_isSupportedOn n.1.2]
  intro n hn; simp only [Function.mem_support] at hn
  have hsup : IsSupportedOn n Λ := by
    by_contra hns; apply hn
    rw [configPow_restrictActivity_eq_zero_of_not_isSupportedOn hns, ENNReal.zero_div, zero_mul]
  refine ⟨⟨⟨n, hsup⟩, ?_⟩, rfl⟩
  simpa only [Function.mem_support, configPow_restrictActivity_eq_of_isSupportedOn hsup] using hn

/-- Restricted-volume complex Poisson evaluation as a subtype sum over $\mathbf N(\Lambda)$. -/
theorem poissonEval_restrictActivity_eq_tsum {X : Type*} (Λ : Set X) (z : X → ℂ)
    (g : (X →₀ ℕ) → ℂ) :
    poissonEval (restrictActivity Λ z) g =
      ∑' n : {n : X →₀ ℕ // IsSupportedOn n Λ},
        configPow z n.1 / (configFactorial n.1 : ℂ) * g n.1 := by
  rw [poissonEval_def]
  refine tsum_eq_tsum_of_ne_zero_bij (fun n ↦ n.1.1)
    (fun _ _ h ↦ Subtype.ext (Subtype.ext h)) ?_ fun n ↦ by
      rw [configPow_restrictActivity_eq_of_isSupportedOn n.1.2]
  intro n hn; simp only [Function.mem_support] at hn
  have hsup : IsSupportedOn n Λ := by
    by_contra hns; apply hn
    rw [configPow_restrictActivity_eq_zero_of_not_isSupportedOn hns, zero_div, zero_mul]
  refine ⟨⟨⟨n, hsup⟩, ?_⟩, rfl⟩
  simpa only [Function.mem_support, configPow_restrictActivity_eq_of_isSupportedOn hsup] using hn

/-- Representation of the volume-restricted Mayer series $M_\Lambda(z)$ as a sum over
$\mathbf N(\Lambda)$. -/
theorem volMayerSeries_eq_tsum {X : Type*} (V : Potential X) (z : X → ℂ) (Λ : Set X) :
    volMayerSeries V z Λ =
      ∑' n : {n : X →₀ ℕ // IsSupportedOn n Λ},
        configPow z n.1 / (configFactorial n.1 : ℂ) * ursellFun V n.1 := by
  rw [volMayerSeries_def, mayerSeries_def]; exact poissonEval_restrictActivity_eq_tsum Λ z _

/-- Factorization of $\xi_{\{x\}^c}(\delta_x \mid 0)$ isolating $|z(x)|$. -/
theorem absCorrSeries_compl_singleton_eq_mul_tsum {X : Type*} (V : Potential X) (z : X → ℂ)
    (x : X) :
    absCorrSeries V z {x}ᶜ (diracConfig x) 0 =
      ‖z x‖ₑ * ∑' n : {n : X →₀ ℕ // IsSupportedOn n {x}ᶜ},
        configPow (fun y ↦ ‖z y‖ₑ) n.1 / (configFactorial n.1 : ℝ≥0∞) *
          ‖ursellFun V (diracConfig x + n.1)‖ₑ := by
  rw [absCorrSeries_def, configPow_diracConfig,
    poissonEvalENNReal_restrictActivity_eq_tsum {x}ᶜ]
  congr 1; refine tsum_congr fun n ↦ ?_
  rw [convBoltzmann_diracConfig_zero, shiftDeriv_apply]

/-- Series identity identifying $\xi_{\{x\}^c}(\delta_x \mid 0)$ with
$\sum_{\mathbf n \in \mathbf N(\mathbb X \setminus \{x\})}
\frac{|z|^{\delta_x + \mathbf n}}{\mathbf n!} |\varphi(\delta_x + \mathbf n)|$. -/
theorem absCorrSeries_compl_singleton_eq_tsum {X : Type*} (V : Potential X) (z : X → ℂ) (x : X) :
    absCorrSeries V z {x}ᶜ (diracConfig x) 0 =
      ∑' n : {n : X →₀ ℕ // IsSupportedOn n {x}ᶜ},
        configPow (fun y ↦ ‖z y‖ₑ) (diracConfig x + n.1) / (configFactorial n.1 : ℝ≥0∞) *
          ‖ursellFun V (diracConfig x + n.1)‖ₑ := by
  rw [absCorrSeries_compl_singleton_eq_mul_tsum, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [← mul_assoc, mul_div_assoc', ← configPow_diracConfig (fun y ↦ ‖z y‖ₑ) x, ← configPow_add]

/-- Monotonicity of $\xi_\Lambda(\mathbf m \mid \mathbf b)$ in the reference volume $\Lambda$. -/
theorem absCorrSeries_mono {X : Type*} (V : Potential X) (z : X → ℂ) {Λ₁ Λ₂ : Set X}
    (hΛ : Λ₁ ⊆ Λ₂) (m b : X →₀ ℕ) :
    absCorrSeries V z Λ₁ m b ≤ absCorrSeries V z Λ₂ m b := by
  rw [absCorrSeries_def, absCorrSeries_def, poissonEvalENNReal_def, poissonEvalENNReal_def]
  refine mul_le_mul_right (tsum_le_tsum fun n ↦ mul_le_mul_left ?_ _) _
  refine ENNReal.div_le_div_right (configPow_mono (fun y ↦ ?_) n) _
  by_cases hy : y ∈ Λ₁
  · rw [restrictActivity_of_mem _ hy, restrictActivity_of_mem _ (hΛ hy)]
  · rw [restrictActivity_of_notMem _ hy]; exact zero_le

/-- Domination $\xi_\Lambda(\mathbf m \mid \mathbf b) \le \xi_{\{x\}^c}(\mathbf m \mid \mathbf b)$
when $x \notin \Lambda$. -/
theorem absCorrSeries_le_compl_singleton {X : Type*} (V : Potential X) (z : X → ℂ) {Λ : Set X}
    {x : X} (hx : x ∉ Λ) (m b : X →₀ ℕ) :
    absCorrSeries V z Λ m b ≤ absCorrSeries V z {x}ᶜ m b :=
  absCorrSeries_mono V z (Set.subset_compl_singleton_iff.mpr hx) m b

/-- Domination $\xi_{\Lambda \setminus \{x\}}(\mathbf m \mid \mathbf b) \le
\xi_{\{x\}^c}(\mathbf m \mid \mathbf b)$ for any volume $\Lambda$. -/
theorem absCorrSeries_sdiff_singleton_le {X : Type*} (V : Potential X) (z : X → ℂ) (Λ : Set X)
    (x : X) (m b : X →₀ ℕ) :
    absCorrSeries V z (Λ \ {x}) m b ≤ absCorrSeries V z {x}ᶜ m b :=
  absCorrSeries_le_compl_singleton V z (Set.notMem_sdiff_of_mem (Set.mem_singleton x)) m b

private lemma enorm_effectiveActivity_le_absCorrSeries {X : Type*} (V : Potential X) (z : X → ℂ)
    (Λ : Set X) (x : X) :
    ‖effectiveActivity V z Λ x‖ₑ ≤ absCorrSeries V z Λ (diracConfig x) 0 := by
  rw [effectiveActivity_def, eNorm_mul, absCorrSeries_def, configPow_diracConfig,
    volCorrelation_def, correlation_def]
  refine mul_le_mul_right ((norm_poissonEval_le _ _).trans_eq ?_) _
  rw [enorm_restrictActivity]
  congr 1; ext k; rw [convBoltzmann_diracConfig_zero]

/-- Real-norm effective-activity bound $|\widehat z_\Lambda(x, z)| \le C$ from
$\xi_\Lambda(\delta_x \mid 0) \le C$. -/
theorem norm_effectiveActivity_le_of_le {X : Type*} {V : Potential X} {z : X → ℂ} {Λ : Set X}
    {x : X} {C : ℝ} (hC : 0 ≤ C) (hξ : absCorrSeries V z Λ (diracConfig x) 0 ≤ ENNReal.ofReal C) :
    ‖effectiveActivity V z Λ x‖ ≤ C := by
  have hle := (enorm_effectiveActivity_le_absCorrSeries V z Λ x).trans hξ
  rw [← ofReal_norm] at hle
  simpa only [ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_ofReal hC] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hle

/-- Under a simple potential, $\pi^{|z| \mathbf 1_\Lambda}[|\kappa|]$ equals the finite-subset
series $\sum_{S \Subset \Lambda} |z|^S |\kappa(S)|$ in $\overline{\mathbb R}_+$. -/
theorem IsSimplePotential.poissonEvalENNReal_boltzmannFactor_eq_tsum_finsetPow {X : Type*}
    {V : Potential X} (hV : IsSimplePotential V) (z : X → ℂ) (Λ : Set X) :
    poissonEvalENNReal (restrictActivity Λ fun y ↦ ‖z y‖ₑ) (fun n ↦ ‖boltzmannFactor V n‖ₑ) =
      ∑' S : {S : Finset X // (S : Set X) ⊆ Λ},
        finsetPow (fun x ↦ ‖z x‖ₑ) S.1 * ‖boltzmannFactor V (finsetConfig S.1)‖ₑ := by
  rw [poissonEvalENNReal_def]
  refine tsum_eq_tsum_of_ne_zero_bij (fun S ↦ finsetConfig S.1.1)
    (fun _ _ h ↦ Subtype.ext (Subtype.ext (finsetConfig_injective h))) ?_ fun S ↦ by
      rw [configPow_restrictActivity_eq_of_isSupportedOn (isSupportedOn_finsetConfig S.1.2),
        configFactorial_eq_one_of_isSimpleConfig (isSimpleConfig_finsetConfig S.1.1),
        Nat.cast_one, div_one, configPow_finsetConfig]
  intro n hn; simp only [Function.mem_support] at hn
  have hsimp : IsSimpleConfig n := by
    by_contra hns; apply hn
    rw [hV.boltzmannFactor_eq_zero_of_not_isSimpleConfig hns, eNorm_zero, mul_zero]
  have hsup : IsSupportedOn n Λ := by
    by_contra hns; apply hn
    rw [configPow_restrictActivity_eq_zero_of_not_isSupportedOn hns, ENNReal.zero_div, zero_mul]
  have hneq : finsetConfig n.support = n := finsetConfig_support_of_isSimpleConfig hsimp
  refine ⟨⟨⟨n.support, isSupportedOn_def n Λ ▸ hsup⟩, ?_⟩, hneq⟩
  simp only [Function.mem_support]
  rw [← configPow_finsetConfig, hneq]
  rwa [configPow_restrictActivity_eq_of_isSupportedOn hsup,
    configFactorial_eq_one_of_isSimpleConfig hsimp, Nat.cast_one, div_one] at hn

/-- Under a simple potential, the volume-restricted partition function $Z_\Lambda(z)$ equals the
subset sum $\sum_{S \Subset \Lambda} z^S \kappa(S)$. -/
theorem IsSimplePotential.volPartitionFun_eq_tsum_finsetPow {X : Type*} {V : Potential X}
    (hV : IsSimplePotential V) (z : X → ℂ) (Λ : Set X) :
    volPartitionFun V z Λ =
      ∑' S : {S : Finset X // (S : Set X) ⊆ Λ},
        finsetPow z S.1 * boltzmannFactor V (finsetConfig S.1) := by
  rw [volPartitionFun_def, partitionFun_def, poissonEval_def]
  refine tsum_eq_tsum_of_ne_zero_bij (fun S ↦ finsetConfig S.1.1)
    (fun _ _ h ↦ Subtype.ext (Subtype.ext (finsetConfig_injective h))) ?_ fun S ↦ by
      rw [configPow_restrictActivity_eq_of_isSupportedOn (isSupportedOn_finsetConfig S.1.2),
        configFactorial_eq_one_of_isSimpleConfig (isSimpleConfig_finsetConfig S.1.1),
        Nat.cast_one, div_one, configPow_finsetConfig]
  intro n hn; simp only [Function.mem_support] at hn
  have hsimp : IsSimpleConfig n := by
    by_contra hns; apply hn
    rw [hV.boltzmannFactor_eq_zero_of_not_isSimpleConfig hns, mul_zero]
  have hsup : IsSupportedOn n Λ := by
    by_contra hns; apply hn
    rw [configPow_restrictActivity_eq_zero_of_not_isSupportedOn hns, zero_div, zero_mul]
  have hneq : finsetConfig n.support = n := finsetConfig_support_of_isSimpleConfig hsimp
  refine ⟨⟨⟨n.support, isSupportedOn_def n Λ ▸ hsup⟩, ?_⟩, hneq⟩
  simp only [Function.mem_support]
  rw [← configPow_finsetConfig, hneq]
  rwa [configPow_restrictActivity_eq_of_isSupportedOn hsup,
    configFactorial_eq_one_of_isSimpleConfig hsimp, Nat.cast_one, div_one] at hn

/-! ### 2. Finite-Volume Inductive Bounds -/

/-- Empty-volume normalization $\pi^0[|\kappa|] = 1$. -/
theorem poissonEvalENNReal_boltzmannFactor_empty {X : Type*} (V : Potential X) (z : X → ℂ) :
    poissonEvalENNReal (restrictActivity (∅ : Set X) fun y ↦ ‖z y‖ₑ)
      (fun n ↦ ‖boltzmannFactor V n‖ₑ) = 1 := by
  rw [poissonEvalENNReal_def, tsum_eq_single (0 : X →₀ ℕ)]
  · simp
  · intro n hn
    rw [configPow_restrictActivity_eq_zero_of_not_isSupportedOn
      (fun h ↦ hn (Finsupp.support_eq_empty.mp (Finset.coe_eq_empty.mp
        (Set.subset_empty_iff.mp (isSupportedOn_def n ∅ ▸ h))))), ENNReal.zero_div, zero_mul]

/-- Empty-volume normalization $Z_\varnothing(z) = 1$. -/
theorem volPartitionFun_empty {X : Type*} (V : Potential X) (z : X → ℂ) :
    volPartitionFun V z (∅ : Set X) = 1 := by
  rw [volPartitionFun_def, partitionFun_def, poissonEval_def, tsum_eq_single (0 : X →₀ ℕ)]
  · simp
  · intro n hn
    rw [configPow_restrictActivity_eq_zero_of_not_isSupportedOn
      (fun h ↦ hn (Finsupp.support_eq_empty.mp (Finset.coe_eq_empty.mp
        (Set.subset_empty_iff.mp (isSupportedOn_def n ∅ ▸ h))))), zero_div, zero_mul]

/-- Empty-volume normalization $\pi^0[|\varphi|] = 0$. -/
theorem poissonEvalENNReal_ursellFun_empty {X : Type*} (V : Potential X) (z : X → ℂ) :
    poissonEvalENNReal (restrictActivity (∅ : Set X) fun y ↦ ‖z y‖ₑ)
      (fun n ↦ ‖ursellFun V n‖ₑ) = 0 := by
  rw [poissonEvalENNReal_def]
  refine (tsum_congr fun n ↦ ?_).trans tsum_zero
  rcases eq_or_ne n 0 with rfl | hn
  · simp [ursellFun_zero]
  · rw [configPow_restrictActivity_eq_zero_of_not_isSupportedOn
      (fun h ↦ hn (Finsupp.support_eq_empty.mp (Finset.coe_eq_empty.mp
        (Set.subset_empty_iff.mp (isSupportedOn_def n ∅ ▸ h))))), ENNReal.zero_div, zero_mul]

/-- Finite-volume Boltzmann majorant bound $\pi^{|z| \mathbf 1_F}[|\kappa|] \le
\prod_{x \in F} (1 + r(x))$ in $\overline{\mathbb R}_+$. -/
theorem poissonEvalENNReal_boltzmannFactor_finset_le {X : Type*} {V : Potential X}
    (hV : IsSimplePotential V) (z : X → ℂ) {r : X → ℝ} (F : Finset X)
    (hz : ∀ x ∈ F, absCorrSeries V z {x}ᶜ (diracConfig x) 0 ≤ ENNReal.ofReal (r x)) :
    poissonEvalENNReal (restrictActivity (F : Set X) fun y ↦ ‖z y‖ₑ)
        (fun n ↦ ‖boltzmannFactor V n‖ₑ) ≤
      ∏ x ∈ F, (1 + ENNReal.ofReal (r x)) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty, poissonEvalENNReal_boltzmannFactor_empty, Finset.prod_empty]
  | insert a s ha ih =>
    rw [Finset.coe_insert, Finset.prod_insert ha]
    have ha_le : absCorrSeries V z (s : Set X) (diracConfig a) 0 ≤ ENNReal.ofReal (r a) :=
      (absCorrSeries_le_compl_singleton V z ha _ _).trans (hz a (Finset.mem_insert_self a s))
    have ih' := ih fun x hx ↦ hz x (Finset.mem_insert_of_mem hx)
    refine (poissonEvalENNReal_boltzmannFactor_insert_le hV z ha).trans ?_
    rw [mul_comm (1 + ENNReal.ofReal (r a))]
    exact mul_le_mul' ih' (add_le_add_right ha_le 1)

/-- Finiteness of $\pi^{|z| \mathbf 1_F}[|\kappa|]$ on every finite volume $F \Subset \mathbb X$. -/
theorem poissonEvalENNReal_boltzmannFactor_finset_lt_top {X : Type*} {V : Potential X}
    (hV : IsSimplePotential V) (z : X → ℂ) {r : X → ℝ} (F : Finset X)
    (hz : ∀ x ∈ F, absCorrSeries V z {x}ᶜ (diracConfig x) 0 ≤ ENNReal.ofReal (r x)) :
    poissonEvalENNReal (restrictActivity (F : Set X) fun y ↦ ‖z y‖ₑ)
      (fun n ↦ ‖boltzmannFactor V n‖ₑ) < ⊤ :=
  (poissonEvalENNReal_boltzmannFactor_finset_le hV z F hz).trans_lt <|
    ENNReal.prod_lt_top fun _ _ ↦ ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, ENNReal.ofReal_lt_top⟩

/-- Finite-volume partition function bounds
$0 < \prod_{x \in F} (1 - r(x)) \le |Z_F(z)| \le \prod_{x \in F} (1 + r(x))$. -/
theorem volPartitionFun_finset_bounds {X : Type*} {V : Potential X} (hV : IsSimplePotential V)
    (z : X → ℂ) {r : X → ℝ} (F : Finset X) (hr0 : ∀ x ∈ F, 0 ≤ r x) (hr1 : ∀ x ∈ F, r x < 1)
    (hz : ∀ x ∈ F, absCorrSeries V z {x}ᶜ (diracConfig x) 0 ≤ ENNReal.ofReal (r x)) :
    0 < ∏ x ∈ F, (1 - r x) ∧
      ∏ x ∈ F, (1 - r x) ≤ ‖volPartitionFun V z (F : Set X)‖ ∧
        ‖volPartitionFun V z (F : Set X)‖ ≤ ∏ x ∈ F, (1 + r x) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [volPartitionFun_empty]
  | insert a s ha ih =>
    have hrs0 : ∀ x ∈ s, 0 ≤ r x := fun x hx ↦ hr0 x (Finset.mem_insert_of_mem hx)
    have hrs1 : ∀ x ∈ s, r x < 1 := fun x hx ↦ hr1 x (Finset.mem_insert_of_mem hx)
    have hzs : ∀ x ∈ s, absCorrSeries V z {x}ᶜ (diracConfig x) 0 ≤ ENNReal.ofReal (r x) :=
      fun x hx ↦ hz x (Finset.mem_insert_of_mem hx)
    rcases ih hrs0 hrs1 hzs with ⟨hpos, hlo, hhi⟩
    have ha0 : 0 ≤ r a := hr0 a (Finset.mem_insert_self a s)
    have ha1 : r a < 1 := hr1 a (Finset.mem_insert_self a s)
    have hξa : absCorrSeries V z (s : Set X) (diracConfig a) 0 ≤ ENNReal.ofReal (r a) :=
      (absCorrSeries_le_compl_singleton V z ha _ _).trans (hz a (Finset.mem_insert_self a s))
    have hZfin : poissonEvalENNReal (restrictActivity (s : Set X) fun y ↦ ‖z y‖ₑ)
        (fun n ↦ ‖boltzmannFactor V n‖ₑ) < ⊤ :=
      poissonEvalENNReal_boltzmannFactor_finset_lt_top hV z s hzs
    have hξfin : absCorrSeries V z (s : Set X) (diracConfig a) 0 < ⊤ :=
      hξa.trans_lt ENNReal.ofReal_lt_top
    have heff : ‖effectiveActivity V z (s : Set X) a‖ ≤ r a :=
      norm_effectiveActivity_le_of_le ha0 hξa
    have h1a_pos : 0 < 1 - r a := sub_pos.mpr ha1
    have hfactor_lo : 1 - r a ≤ ‖1 + effectiveActivity V z (s : Set X) a‖ := by
      have hrev : ‖(1 : ℂ)‖ - ‖effectiveActivity V z (s : Set X) a‖ ≤
          ‖1 + effectiveActivity V z (s : Set X) a‖ := by
        simpa [sub_neg_eq_add] using norm_sub_norm_le (1 : ℂ) (-effectiveActivity V z (s : Set X) a)
      linarith [show ‖(1 : ℂ)‖ = 1 by simp]
    have hfactor_hi : ‖1 + effectiveActivity V z (s : Set X) a‖ ≤ 1 + r a :=
      (norm_add_le _ _).trans (by simpa using add_le_add_left heff 1)
    rw [Finset.coe_insert, volPartitionFun_insert hV ha hZfin hξfin, norm_mul,
      Finset.prod_insert ha, Finset.prod_insert ha]
    refine ⟨mul_pos h1a_pos hpos, ?_, ?_⟩
    · rw [mul_comm (1 - r a)]
      exact mul_le_mul hlo hfactor_lo h1a_pos.le (norm_nonneg _)
    · rw [mul_comm (1 + r a)]
      exact mul_le_mul hhi hfactor_hi (norm_nonneg _) (by linarith [hlo, hpos])

/-- Exact single-site decomposition of the $\overline{\mathbb R}_+$-valued Ursell majorant under
site insertion. -/
theorem poissonEvalENNReal_ursellFun_insert_eq {X : Type*} (V : Potential X) (z : X → ℂ)
    (Λ : Set X) (x : X) :
    poissonEvalENNReal (restrictActivity (insert x Λ) fun y ↦ ‖z y‖ₑ)
        (fun n ↦ ‖ursellFun V n‖ₑ) =
      poissonEvalENNReal (restrictActivity Λ fun y ↦ ‖z y‖ₑ) (fun n ↦ ‖ursellFun V n‖ₑ) +
        poissonEvalENNReal (fun y ↦ ‖z y‖ₑ)
          (fun n ↦ @ite _ (IsSupportedOn n (insert x Λ) ∧ ¬ IsSupportedOn n Λ)
            (Classical.propDecidable _) ‖ursellFun V n‖ₑ 0) := by
  rw [poissonEvalENNReal_def, poissonEvalENNReal_def, poissonEvalENNReal_def, ← tsum_add]
  refine tsum_congr fun n ↦ ?_
  by_cases hΛ : IsSupportedOn n Λ
  · have hins : IsSupportedOn n (insert x Λ) :=
      isSupportedOn_mono (Set.subset_insert x Λ) hΛ
    rw [configPow_restrictActivity_eq_of_isSupportedOn hins,
      configPow_restrictActivity_eq_of_isSupportedOn hΛ]
    simp [hΛ]
  · by_cases hins : IsSupportedOn n (insert x Λ)
    · rw [configPow_restrictActivity_eq_of_isSupportedOn hins,
        configPow_restrictActivity_eq_zero_of_not_isSupportedOn hΛ, ENNReal.zero_div, zero_mul,
        zero_add]
      simp [hins, hΛ]
    · rw [configPow_restrictActivity_eq_zero_of_not_isSupportedOn hins,
        configPow_restrictActivity_eq_zero_of_not_isSupportedOn hΛ, ENNReal.zero_div, zero_mul,
        zero_add]
      simp [hins]

private lemma tsum_ofReal_pow_div_eq_ofReal_neg_log {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    (∑' m : ℕ, if m = 0 then (0 : ℝ≥0∞) else (ENNReal.ofReal u) ^ m / (m : ℝ≥0∞)) =
      ENNReal.ofReal (-Real.log (1 - u)) := by
  have hlog_sum : HasSum (fun k : ℕ ↦ u ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) (-Real.log (1 - u)) := by
    simpa [Nat.cast_add, Nat.cast_one] using
      Real.hasSum_pow_div_log_of_abs_lt_one (by rwa [abs_of_nonneg hu0])
  rw [tsum_eq_zero_add' CompleteLattice.summable]; simp only [↓reduceIte, zero_add]
  rw [show (∑' k : ℕ, if k + 1 = 0 then (0 : ℝ≥0∞) else
        (ENNReal.ofReal u) ^ (k + 1) / ((k + 1 : ℕ) : ℝ≥0∞)) =
      ∑' k : ℕ, ENNReal.ofReal (u ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) from tsum_congr fun k ↦ by
        simp only [Nat.add_one_ne_zero, ↓reduceIte]
        rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr (Nat.succ_pos k)), ENNReal.ofReal_pow hu0,
          ENNReal.ofReal_natCast],
    ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hlog_sum.summable, hlog_sum.tsum_eq]

/-- Finite-volume Ursell majorant bound $\pi^{|z| \mathbf 1_F}[|\varphi|] \le
\sum_{x \in F} -\log(1 - r(x))$ in $\overline{\mathbb R}_+$. -/
theorem poissonEvalENNReal_ursellFun_finset_le {X : Type*} {V : Potential X}
    (hV : IsSimplePotential V) (z : X → ℂ) {r : X → ℝ} (F : Finset X)
    (hr0 : ∀ x ∈ F, 0 ≤ r x) (hr1 : ∀ x ∈ F, r x < 1)
    (hz : ∀ x ∈ F, absCorrSeries V z {x}ᶜ (diracConfig x) 0 ≤ ENNReal.ofReal (r x)) :
    poissonEvalENNReal (restrictActivity (F : Set X) fun y ↦ ‖z y‖ₑ)
        (fun n ↦ ‖ursellFun V n‖ₑ) ≤
      ∑ x ∈ F, ENNReal.ofReal (-Real.log (1 - r x)) := by
  classical
  induction F using Finset.induction_on with
  | empty => rw [Finset.coe_empty, poissonEvalENNReal_ursellFun_empty, Finset.sum_empty]
  | insert a s ha ih =>
    have ha0 : 0 ≤ r a := hr0 a (Finset.mem_insert_self a s)
    have ha1 : r a < 1 := hr1 a (Finset.mem_insert_self a s)
    have hξa : absCorrSeries V z (s : Set X) (diracConfig a) 0 ≤ ENNReal.ofReal (r a) :=
      (absCorrSeries_le_compl_singleton V z ha _ _).trans (hz a (Finset.mem_insert_self a s))
    have ih' := ih (fun x hx ↦ hr0 x (Finset.mem_insert_of_mem hx))
      (fun x hx ↦ hr1 x (Finset.mem_insert_of_mem hx))
      (fun x hx ↦ hz x (Finset.mem_insert_of_mem hx))
    have hdiff : poissonEvalENNReal (fun y ↦ ‖z y‖ₑ)
          (fun n ↦ @ite _ (IsSupportedOn n (insert a (s : Set X)) ∧ ¬ IsSupportedOn n (s : Set X))
            (Classical.propDecidable _) ‖ursellFun V n‖ₑ 0) ≤
        ENNReal.ofReal (-Real.log (1 - r a)) := by
      refine (poissonEvalENNReal_ursellFun_insert_diff_le hV z ha).trans ?_
      rw [← tsum_ofReal_pow_div_eq_ofReal_neg_log ha0 ha1]
      refine tsum_le_tsum fun m ↦ ?_
      by_cases hm : m = 0
      · simp [hm]
      · simp only [hm, ↓reduceIte]
        exact ENNReal.div_le_div_right (pow_le_pow_left' hξa m) _
    rw [Finset.coe_insert, poissonEvalENNReal_ursellFun_insert_eq V z (s : Set X) a,
      Finset.sum_insert ha, add_comm (ENNReal.ofReal (-Real.log (1 - r a)))]
    exact add_le_add ih' hdiff

/-! ### 3. Exhaustion to Weight-Finite Volumes and Corollary 2.2 -/

/-- Exhaustion principle: a uniform bound on all finite subvolumes $F \subseteq \Lambda$ implies
the same bound on $\pi^{w \mathbf 1_\Lambda}[g]$ in $\overline{\mathbb R}_+$. -/
theorem poissonEvalENNReal_restrictActivity_le_of_finset {X : Type*} {Λ : Set X} {w : X → ℝ≥0∞}
    {g : (X →₀ ℕ) → ℝ≥0∞} {B : ℝ≥0∞}
    (hfin : ∀ F : Finset X, (F : Set X) ⊆ Λ →
      poissonEvalENNReal (restrictActivity (F : Set X) w) g ≤ B) :
    poissonEvalENNReal (restrictActivity Λ w) g ≤ B := by
  classical
  rw [poissonEvalENNReal_def, tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  let F : Finset X := (s.biUnion Finsupp.support).filter (· ∈ Λ)
  have hF : (F : Set X) ⊆ Λ := fun x hx ↦ (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
  have hterm : ∀ n ∈ s,
      configPow (restrictActivity Λ w) n / (configFactorial n : ℝ≥0∞) * g n ≤
        configPow (restrictActivity (F : Set X) w) n / (configFactorial n : ℝ≥0∞) * g n := by
    intro n hn
    by_cases hsup : IsSupportedOn n Λ
    · have hsupF : IsSupportedOn n (F : Set X) := isSupportedOn_iff.mpr fun x hnx ↦
        Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_biUnion.mpr ⟨n, hn, Finsupp.mem_support_iff.mpr hnx⟩,
            isSupportedOn_iff.mp hsup x hnx⟩)
      rw [configPow_restrictActivity_eq_of_isSupportedOn hsup,
        configPow_restrictActivity_eq_of_isSupportedOn hsupF]
    · rw [configPow_restrictActivity_eq_zero_of_not_isSupportedOn hsup, ENNReal.zero_div, zero_mul]
      exact zero_le
  exact (Finset.sum_le_sum hterm).trans
    ((sum_le_tsum s).trans (by rw [← poissonEvalENNReal_def]; exact hfin F hF))

/-- Volume-restricted Ursell majorant bound
$\pi^{|z| \mathbf 1_\Lambda}[|\varphi|] \le -\log(1 - r)[\Lambda]$ in $\overline{\mathbb R}_+$
on any $r$-finite reference volume $\Lambda$. -/
theorem poissonEvalENNReal_ursellFun_le_tsum_neg_log {X : Type*} {V : Potential X}
    (hV : IsSimplePotential V) (z : X → ℂ) {r : X → ℝ} {Λ : Set X} (hΛ : IsWeightFinite r Λ)
    (hr1 : ∀ x ∈ Λ, r x < 1)
    (hz : ∀ x ∈ Λ, absCorrSeries V z {x}ᶜ (diracConfig x) 0 ≤ ENNReal.ofReal (r x)) :
    poissonEvalENNReal (restrictActivity Λ fun y ↦ ‖z y‖ₑ) (fun n ↦ ‖ursellFun V n‖ₑ) ≤
      ∑' x : Λ, ENNReal.ofReal (-Real.log (1 - r x.1)) := by
  classical
  refine poissonEvalENNReal_restrictActivity_le_of_finset fun F hF ↦ ?_
  have hle := poissonEvalENNReal_ursellFun_finset_le hV z F
    (fun x hx ↦ hΛ.nonneg (hF hx)) (fun x hx ↦ hr1 x (hF hx)) (fun x hx ↦ hz x (hF hx))
  refine hle.trans ?_
  let T : Finset Λ := F.attach.map ⟨fun x ↦ ⟨x.1, hF x.2⟩,
    fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  rw [show (∑ x ∈ F, ENNReal.ofReal (-Real.log (1 - r x))) =
      ∑ y ∈ T, ENNReal.ofReal (-Real.log (1 - r y.1)) by
    rw [Finset.sum_map]; exact (Finset.sum_attach _ _).symm]
  exact sum_le_tsum T

/-- Volume-restricted Boltzmann majorant bound
$\pi^{|z| \mathbf 1_\Lambda}[|\kappa|] \le (1 + r)^\Lambda$ in $\overline{\mathbb R}_+$ on
any $r$-finite reference volume $\Lambda$. -/
theorem poissonEvalENNReal_boltzmannFactor_le_tprod_one_add {X : Type*} {V : Potential X}
    (hV : IsSimplePotential V) (z : X → ℂ) {r : X → ℝ} {Λ : Set X} (hΛ : IsWeightFinite r Λ)
    (hz : ∀ x ∈ Λ, absCorrSeries V z {x}ᶜ (diracConfig x) 0 ≤ ENNReal.ofReal (r x)) :
    poissonEvalENNReal (restrictActivity Λ fun y ↦ ‖z y‖ₑ) (fun n ↦ ‖boltzmannFactor V n‖ₑ) ≤
      ENNReal.ofReal (∏' x : Λ, (1 + r x.1)) := by
  rw [hΛ.ofReal_tprod_one_add]
  refine poissonEvalENNReal_restrictActivity_le_of_finset fun F hF ↦ ?_
  exact (poissonEvalENNReal_boltzmannFactor_finset_le hV z F
    (fun x hx ↦ hz x (hF hx))).trans (prod_one_add_ofReal_le_tprod r hF)

/-- Exponential identity $Z_\Lambda(z) = \exp(M_\Lambda(z)) \ne 0$ on every $r$-finite
reference volume $\Lambda$. -/
theorem volPartitionFun_eq_exp_volMayerSeries {X : Type*} {V : Potential X}
    (hV : IsSimplePotential V) (z : X → ℂ) {r : X → ℝ} {Λ : Set X} (hΛ : IsWeightFinite r Λ)
    (hr1 : ∀ x ∈ Λ, r x < 1)
    (hz : ∀ x ∈ Λ, absCorrSeries V z {x}ᶜ (diracConfig x) 0 ≤ ENNReal.ofReal (r x)) :
    volPartitionFun V z Λ = Complex.exp (volMayerSeries V z Λ) ∧ volPartitionFun V z Λ ≠ 0 := by
  have hM_lt : poissonEvalENNReal (fun x ↦ ‖restrictActivity Λ z x‖ₑ)
      (fun n ↦ ‖ursellFun V n‖ₑ) < ⊤ := by
    rw [enorm_restrictActivity]
    exact (poissonEvalENNReal_ursellFun_le_tsum_neg_log hV z hΛ hr1 hz).trans_lt
      hΛ.summable_neg_log_one_sub.tsum_ofReal_lt_top
  obtain ⟨_, _, hexp⟩ := poissonEval_convExp (ursellFun_zero V) hM_lt
  rw [← boltzmannFactor_eq_convExp_ursellFun V, ← partitionFun_def, ← volPartitionFun_def,
    ← mayerSeries_def, ← volMayerSeries_def] at hexp
  exact ⟨hexp, hexp ▸ Complex.exp_ne_zero _⟩

/-- Lower bound $(1 - r)^\Lambda \le |Z_\Lambda(z)|$ on every $r$-finite reference volume
$\Lambda$. -/
theorem tprod_one_sub_le_norm_volPartitionFun {X : Type*} {V : Potential X}
    (hV : IsSimplePotential V) (z : X → ℂ) {r : X → ℝ} {Λ : Set X} (hΛ : IsWeightFinite r Λ)
    (hr1 : ∀ x ∈ Λ, r x < 1)
    (hz : ∀ x ∈ Λ, absCorrSeries V z {x}ᶜ (diracConfig x) 0 ≤ ENNReal.ofReal (r x)) :
    ∏' x : Λ, (1 - r x.1) ≤ ‖volPartitionFun V z Λ‖ := by
  have hM_enn : poissonEvalENNReal (restrictActivity Λ fun y ↦ ‖z y‖ₑ)
      (fun n ↦ ‖ursellFun V n‖ₑ) ≤ ENNReal.ofReal (∑' x : Λ, (-Real.log (1 - r x.1))) := by
    refine (poissonEvalENNReal_ursellFun_le_tsum_neg_log hV z hΛ hr1 hz).trans_eq ?_
    symm
    exact ENNReal.ofReal_tsum_of_nonneg (fun x ↦ neg_nonneg.mpr <|
        Real.log_nonpos (sub_pos.mpr (hr1 x.1 x.2)).le (sub_le_self 1 (hΛ.nonneg x.2)))
      hΛ.summable_neg_log_one_sub
  have hM_norm : ‖volMayerSeries V z Λ‖ ≤ ∑' x : Λ, (-Real.log (1 - r x.1)) := by
    have hle : ‖volMayerSeries V z Λ‖ₑ ≤ ENNReal.ofReal (∑' x : Λ, (-Real.log (1 - r x.1))) := by
      rw [volMayerSeries_def, mayerSeries_def]
      refine (norm_poissonEval_le (restrictActivity Λ z) (ursellFun V)).trans ?_
      rwa [enorm_restrictActivity]
    have hlog_nonneg : 0 ≤ ∑' x : Λ, (-Real.log (1 - r x.1)) :=
      tsum_nonneg fun x ↦ neg_nonneg.mpr <|
        Real.log_nonpos (sub_pos.mpr (hr1 x.1 x.2)).le (sub_le_self 1 (hΛ.nonneg x.2))
    rw [← ofReal_norm] at hle
    simpa only [ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_ofReal hlog_nonneg] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  have hre : ∑' x : Λ, Real.log (1 - r x.1) ≤ (volMayerSeries V z Λ).re := by
    rw [tsum_neg] at hM_norm
    have habs : |(volMayerSeries V z Λ).re| ≤ ‖volMayerSeries V z Λ‖ :=
      Complex.abs_re_le_norm _
    linarith [neg_abs_le (volMayerSeries V z Λ).re]
  rw [hΛ.tprod_one_sub_eq_exp_tsum_log hr1,
    (volPartitionFun_eq_exp_volMayerSeries hV z hΛ hr1 hz).1, Complex.norm_exp]
  exact Real.exp_le_exp.mpr hre

/-- Partition function and Mayer series bounds on $r$-finite volumes: under the standing
effective-activity bound $\xi_{\{x\}^c}(\delta_x \mid 0) \le r(x)$ with $r(x) < 1$ on $\mathbb X$
and $r$-finiteness of $\Lambda$, the subset partition sum and restricted Mayer series converge
absolutely and satisfy
$0 < (1 - r)^\Lambda \le |Z_\Lambda(z)| \le \sum_{X \Subset \Lambda} |z|^X |\kappa(X)| \le
(1 + r)^\Lambda < \infty$,
$|M_\Lambda(z)| \le \sum_{\mathbf n \in \mathbf N(\Lambda)} \frac{|z|^{\mathbf n}}{\mathbf n!}
|\varphi(\mathbf n)| \le -\log(1 - r)[\Lambda] < \infty$,
and $Z_\Lambda(z) = \exp(M_\Lambda(z)) \ne 0$. -/
theorem volPartitionFun_mayerSeries_bounds {X : Type*} {V : Potential X}
    (hV : IsSimplePotential V) (z : X → ℂ) {r : X → ℝ} (hr1 : ∀ x : X, r x < 1)
    (hz : ∀ x : X, absCorrSeries V z {x}ᶜ (diracConfig x) 0 ≤ ENNReal.ofReal (r x))
    {Λ : Set X} (hΛ : IsWeightFinite r Λ) :
    0 < ∏' x : Λ, (1 - r x.1) ∧
      ∏' x : Λ, (1 - r x.1) ≤ ‖volPartitionFun V z Λ‖ ∧
      ‖volPartitionFun V z Λ‖ ≤
        ∑' S : {S : Finset X // (S : Set X) ⊆ Λ},
          finsetPow (fun x ↦ ‖z x‖) S.1 * ‖boltzmannFactor V (finsetConfig S.1)‖ ∧
      ∑' S : {S : Finset X // (S : Set X) ⊆ Λ},
          finsetPow (fun x ↦ ‖z x‖) S.1 * ‖boltzmannFactor V (finsetConfig S.1)‖ ≤
        ∏' x : Λ, (1 + r x.1) ∧
      Summable (fun S : {S : Finset X // (S : Set X) ⊆ Λ} ↦
        finsetPow (fun x ↦ ‖z x‖) S.1 * ‖boltzmannFactor V (finsetConfig S.1)‖) ∧
      Multipliable (fun x : Λ ↦ 1 + r x.1) ∧
      ‖volMayerSeries V z Λ‖ ≤
        ∑' n : {n : X →₀ ℕ // IsSupportedOn n Λ},
          configPow (fun x ↦ ‖z x‖) n.1 / (configFactorial n.1 : ℝ) * ‖ursellFun V n.1‖ ∧
      ∑' n : {n : X →₀ ℕ // IsSupportedOn n Λ},
          configPow (fun x ↦ ‖z x‖) n.1 / (configFactorial n.1 : ℝ) * ‖ursellFun V n.1‖ ≤
        ∑' x : Λ, (-Real.log (1 - r x.1)) ∧
      Summable (fun n : {n : X →₀ ℕ // IsSupportedOn n Λ} ↦
        configPow (fun x ↦ ‖z x‖) n.1 / (configFactorial n.1 : ℝ) * ‖ursellFun V n.1‖) ∧
      Summable (fun x : Λ ↦ -Real.log (1 - r x.1)) ∧
      volPartitionFun V z Λ = Complex.exp (volMayerSeries V z Λ) ∧
      volPartitionFun V z Λ ≠ 0 := by
  have hr1' : ∀ x ∈ Λ, r x < 1 := fun x _ ↦ hr1 x
  have hz' : ∀ x ∈ Λ, absCorrSeries V z {x}ᶜ (diracConfig x) 0 ≤ ENNReal.ofReal (r x) :=
    fun x _ ↦ hz x
  have hZ_enn : poissonEvalENNReal (restrictActivity Λ fun y ↦ ‖z y‖ₑ)
      (fun n ↦ ‖boltzmannFactor V n‖ₑ) ≤ ENNReal.ofReal (∏' x : Λ, (1 + r x.1)) :=
    poissonEvalENNReal_boltzmannFactor_le_tprod_one_add hV z hΛ hz'
  rw [hV.poissonEvalENNReal_boltzmannFactor_eq_tsum_finsetPow z Λ] at hZ_enn
  obtain ⟨hZ_sum, hZ_toReal⟩ := tsum_subtype_ofReal_eq
    (g := fun S : {S : Finset X // (S : Set X) ⊆ Λ} ↦
      finsetPow (fun x ↦ ‖z x‖) S.1 * ‖boltzmannFactor V (finsetConfig S.1)‖)
    (fun S ↦ mul_nonneg (finsetPow_norm_nonneg z S.1) (norm_nonneg _))
    (fun S ↦ by rw [ENNReal.ofReal_mul (finsetPow_norm_nonneg z S.1),
      ofReal_finsetPow_norm, ofReal_norm])
    (hZ_enn.trans_lt ENNReal.ofReal_lt_top)
  have hZ_norm : ‖volPartitionFun V z Λ‖ ≤
      ∑' S : {S : Finset X // (S : Set X) ⊆ Λ},
        finsetPow (fun x ↦ ‖z x‖) S.1 * ‖boltzmannFactor V (finsetConfig S.1)‖ := by
    have hle : ‖volPartitionFun V z Λ‖ₑ ≤
        ∑' S : {S : Finset X // (S : Set X) ⊆ Λ},
          finsetPow (fun x ↦ ‖z x‖ₑ) S.1 * ‖boltzmannFactor V (finsetConfig S.1)‖ₑ := by
      rw [volPartitionFun_def, partitionFun_def,
        ← hV.poissonEvalENNReal_boltzmannFactor_eq_tsum_finsetPow z Λ]
      refine (norm_poissonEval_le (restrictActivity Λ z) (boltzmannFactor V)).trans_eq ?_
      rw [enorm_restrictActivity]
    rw [← ofReal_norm] at hle
    rw [← hZ_toReal]
    simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using
      ENNReal.toReal_mono (hZ_enn.trans_lt ENNReal.ofReal_lt_top).ne hle
  have hZ_tprod : ∑' S : {S : Finset X // (S : Set X) ⊆ Λ},
        finsetPow (fun x ↦ ‖z x‖) S.1 * ‖boltzmannFactor V (finsetConfig S.1)‖ ≤
      ∏' x : Λ, (1 + r x.1) := by
    rw [← hZ_toReal]
    have hpos : 0 ≤ ∏' x : Λ, (1 + r x.1) :=
      tprod_nonneg fun x ↦ by linarith [hΛ.nonneg x.2]
    simpa only [ENNReal.toReal_ofReal hpos] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hZ_enn
  have hM_enn : poissonEvalENNReal (restrictActivity Λ fun y ↦ ‖z y‖ₑ)
      (fun n ↦ ‖ursellFun V n‖ₑ) ≤ ∑' x : Λ, ENNReal.ofReal (-Real.log (1 - r x.1)) :=
    poissonEvalENNReal_ursellFun_le_tsum_neg_log hV z hΛ hr1' hz'
  have hM_eq := poissonEvalENNReal_restrictActivity_eq_tsum Λ (fun y ↦ ‖z y‖ₑ)
    (fun n ↦ ‖ursellFun V n‖ₑ)
  have hM_lt : (∑' n : {n : X →₀ ℕ // IsSupportedOn n Λ},
      configPow (fun y ↦ ‖z y‖ₑ) n.1 / (configFactorial n.1 : ℝ≥0∞) *
        ‖ursellFun V n.1‖ₑ) < ⊤ := by
    rw [← hM_eq]
    exact hM_enn.trans_lt hΛ.summable_neg_log_one_sub.tsum_ofReal_lt_top
  obtain ⟨hM_sum, hM_toReal⟩ := tsum_subtype_ofReal_eq
    (g := fun n : {n : X →₀ ℕ // IsSupportedOn n Λ} ↦
      configPow (fun x ↦ ‖z x‖) n.1 / (configFactorial n.1 : ℝ) * ‖ursellFun V n.1‖)
    (fun n ↦ mul_nonneg (div_nonneg (configPow_norm_nonneg z n.1) (Nat.cast_nonneg _))
      (norm_nonneg _))
    (fun n ↦ by
      rw [ENNReal.ofReal_mul (div_nonneg (configPow_norm_nonneg z n.1) (Nat.cast_nonneg _)),
        ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr (configFactorial_pos n.1)),
        ofReal_configPow_norm, ENNReal.ofReal_natCast, ofReal_norm])
    hM_lt
  have hM_norm : ‖volMayerSeries V z Λ‖ ≤
      ∑' n : {n : X →₀ ℕ // IsSupportedOn n Λ},
        configPow (fun x ↦ ‖z x‖) n.1 / (configFactorial n.1 : ℝ) * ‖ursellFun V n.1‖ := by
    have hle : ‖volMayerSeries V z Λ‖ₑ ≤
        ∑' n : {n : X →₀ ℕ // IsSupportedOn n Λ},
          configPow (fun x ↦ ‖z x‖ₑ) n.1 / (configFactorial n.1 : ℝ≥0∞) * ‖ursellFun V n.1‖ₑ := by
      rw [volMayerSeries_def, mayerSeries_def, ← hM_eq]
      refine (norm_poissonEval_le (restrictActivity Λ z) (ursellFun V)).trans_eq ?_
      rw [enorm_restrictActivity]
    rw [← ofReal_norm] at hle
    rw [← hM_toReal]
    simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using
      ENNReal.toReal_mono hM_lt.ne hle
  have hM_log : ∑' n : {n : X →₀ ℕ // IsSupportedOn n Λ},
        configPow (fun x ↦ ‖z x‖) n.1 / (configFactorial n.1 : ℝ) * ‖ursellFun V n.1‖ ≤
      ∑' x : Λ, (-Real.log (1 - r x.1)) := by
    rw [← hM_toReal]
    rw [hM_eq] at hM_enn
    have hlog_nonneg : ∀ x : Λ, 0 ≤ -Real.log (1 - r x.1) := fun x ↦
      neg_nonneg.mpr <| Real.log_nonpos (sub_pos.mpr (hr1 x.1)).le (sub_le_self 1 (hΛ.nonneg x.2))
    have hlog_eq : ∑' x : Λ, ENNReal.ofReal (-Real.log (1 - r x.1)) =
        ENNReal.ofReal (∑' x : Λ, (-Real.log (1 - r x.1))) :=
      (ENNReal.ofReal_tsum_of_nonneg hlog_nonneg hΛ.summable_neg_log_one_sub).symm
    have hle := hM_enn.trans_eq hlog_eq
    simpa only [ENNReal.toReal_ofReal (tsum_nonneg hlog_nonneg)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  obtain ⟨hexp, hne⟩ := volPartitionFun_eq_exp_volMayerSeries hV z hΛ hr1' hz'
  exact ⟨hΛ.tprod_one_sub_pos hr1', tprod_one_sub_le_norm_volPartitionFun hV z hΛ hr1' hz',
    hZ_norm, hZ_tprod, hZ_sum, hΛ.multipliable_one_add, hM_norm, hM_log, hM_sum,
    hΛ.summable_neg_log_one_sub, hexp, hne⟩

end Papers.arxiv_2606_29404

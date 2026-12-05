module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chinonso Onah, Stuart Hadfield, Kristel
   Michielsen, "Separating Geometry From Interference in Constrained Quantum Optimization",
   arXiv:2607.13630 (v4), https://arxiv.org/abs/2607.13630. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.SpherePacking
public import PaperLib.Probability.Distributions.PoissonBinomialCoupling
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import Papers.arxiv_2607_13630.ShellTransfer

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Measure-Theoretic Shell Reduction, Radial Pushforward, and Two-Species Poisson–Binomial Law

Formalizes the product-measure shell reduction, finite Fubini principle, normalized shell-count
recursion, shell-independent normalization, radial pushforward, column-stochasticity, and
two-species Poisson–Binomial shell law from Appendix B (`app:measure-shell-reduction`) of Onah,
Hadfield, and Michielsen, *Separating Geometry From Interference in Constrained Quantum
Optimization* (`arXiv:2607.13630v4`), on canonical `TauCeti.hammingSphere` shells and
`TauCeti.Probability.poissonBinomialMeasure` under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2607.13630».localTransferWeight`, `Papers.«arxiv-2607.13630».oneSiteProbKernel`,
  `Papers.«arxiv-2607.13630».oneSiteProbPMF`, `Papers.«arxiv-2607.13630».productProbKernel`,
  `Papers.«arxiv-2607.13630».productProbPMF`, `Papers.«arxiv-2607.13630».productProbMeasure_eq_pi`,
  `Papers.«arxiv-2607.13630».radialMapFin`, `Papers.«arxiv-2607.13630».normalizedShellKernel`,
  `Papers.«arxiv-2607.13630».normalizedShellMatrix`.
- `Papers.«arxiv-2607.13630».fubini_radial_shell`,
  `Papers.«arxiv-2607.13630».fubini_radial_shell_indicator`,
  `Papers.«arxiv-2607.13630».normalizedShellWeight`,
  `Papers.«arxiv-2607.13630».normalized_shell_count_recursion`,
  `Papers.«arxiv-2607.13630».uniformInitialShellLaw`, `Papers.«arxiv-2607.13630».radialShellLaw`,
  `Papers.«arxiv-2607.13630».normalizedShellWeight_eq_card_mul_radialShellLaw`.
- `Papers.«arxiv-2607.13630».shell_transfer_product_pushforward`,
  `Papers.«arxiv-2607.13630».radial_pgf_eq`, `Papers.«arxiv-2607.13630».radial_pgf_unnormalized_eq`,
  `Papers.«arxiv-2607.13630».normalizedShellKernel_generating_eval`,
  `Papers.«arxiv-2607.13630».shell_independent_normalization`,
  `Papers.«arxiv-2607.13630».isStochasticMatrix_normalizedShellMatrix`,
  `Papers.«arxiv-2607.13630».pPlus`, `Papers.«arxiv-2607.13630».pMinus`,
  `Papers.«arxiv-2607.13630».two_species_poisson_binomial_pmf`,
  `Papers.«arxiv-2607.13630».two_species_poisson_binomial_pmf_sorted`,
  `Papers.«arxiv-2607.13630».map_radialDist_productProbMeasure_eq_poissonBinomialMeasure`,
  `Papers.«arxiv-2607.13630».normalizedShellKernel_eq_binom_conv`,
  `Papers.«arxiv-2607.13630».iIndepFun_radial_indicators`.

## Source correspondence

Formalizes `app:measure-shell-reduction`, `lem:fubini-radial-shell`, `eq:fubini-radial-shell`,
`cor:normalized-shell-count-recursion`, `eq:normalized-v-recursion-general`,
`cor:shell-independent-normalization`, `eq:shell-transfer-total-mass`,
`eq:normalized-shell-transfer-gf`, `prop:shell-transfer-product-pushforward`,
`eq:radial-pushforward-T-general`, `eq:radial-pgf-general`, `eq:radial-pgf-unnormalized-general`,
`cor:normalized-shell-kernel-stochastic`, and `cor:two-species-poisson-binomial` from
`app.tex` (`arXiv:2607.13630v4`).
-/

public section

namespace Papers.arxiv_2607_13630

open scoped BigOperators ENNReal InnerProductSpace
open MeasureTheory ProbabilityTheory QuantumInformation

/-! ### 1. Normalized Kernels, Product Measure, and Radial Map -/

section NormalizedKernels

/-- One-site transition weight $k_\beta(a; b)$: $|a_0(\beta)|$ if $a = b$, else $|a_1(\beta)|$. -/
noncomputable def localTransferWeight (n : ℕ) (β : ℝ) (a b : Fin n) : ℝ :=
  if a = b then ‖completeXYDiagAmp n β‖ else ‖completeXYOffDiagAmp n β‖
lemma localTransferWeight_def (n : ℕ) (β : ℝ) (a b : Fin n) :
    localTransferWeight n β a b =
      if a = b then ‖completeXYDiagAmp n β‖ else ‖completeXYOffDiagAmp n β‖ := by rfl
@[simp] lemma localTransferWeight_self (n : ℕ) (β : ℝ) (a : Fin n) :
    localTransferWeight n β a a = ‖completeXYDiagAmp n β‖ := by simp [localTransferWeight_def]
@[simp] lemma localTransferWeight_of_ne (n : ℕ) (β : ℝ) {a b : Fin n} (hab : a ≠ b) :
    localTransferWeight n β a b = ‖completeXYOffDiagAmp n β‖ := by
  simp [localTransferWeight_def, hab]
/-- Identification of `localTransferWeight` with `twoClassSymbolKernel`. -/
lemma localTransferWeight_eq_twoClassSymbolKernel (n : ℕ) (β : ℝ) (a b : Fin n) :
    localTransferWeight n β a b =
      twoClassSymbolKernel ‖completeXYDiagAmp n β‖ ‖completeXYOffDiagAmp n β‖ a b := by
  rw [localTransferWeight_def, twoClassSymbolKernel_def]
/-- Nonnegativity of `localTransferWeight`. -/
lemma localTransferWeight_nonneg (n : ℕ) (β : ℝ) (a b : Fin n) :
    0 ≤ localTransferWeight n β a b := by
  rw [localTransferWeight_def]; split_ifs <;> exact norm_nonneg _
/-- Column sum $\sum_{a \in [n]} k_\beta(a; b) = q_n(\beta)$. -/
lemma sum_localTransferWeight {n : ℕ} (hn : 1 ≤ n) (β : ℝ) (b : Fin n) :
    ∑ a : Fin n, localTransferWeight n β a b = oneLayerTransferWeight n β := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b), localTransferWeight_self]
  have hsum : ∑ a ∈ Finset.univ.erase b, localTransferWeight n β a b =
      ((n : ℝ) - 1) * ‖completeXYOffDiagAmp n β‖ := by
    rw [Finset.sum_congr rfl fun a ha ↦ localTransferWeight_of_ne n β (Finset.ne_of_mem_erase ha),
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hn, Nat.cast_one]
  rw [hsum, oneLayerTransferWeight_def]
/-- Positivity of $q_n(\beta)$ for $n \ge 2$. -/
lemma oneLayerTransferWeight_pos {n : ℕ} (hn : 2 ≤ n) (β : ℝ) :
    0 < oneLayerTransferWeight n β :=
  lt_of_lt_of_le zero_lt_one (one_le_oneLayerTransferWeight hn β)

/-- Normalized one-site probability kernel $p_\beta(a \mid b) = k_\beta(a; b) / q_n(\beta)$. -/
noncomputable def oneSiteProbKernel (n : ℕ) (β : ℝ) (a b : Fin n) : ℝ :=
  localTransferWeight n β a b / oneLayerTransferWeight n β
lemma oneSiteProbKernel_def (n : ℕ) (β : ℝ) (a b : Fin n) :
    oneSiteProbKernel n β a b = localTransferWeight n β a b / oneLayerTransferWeight n β := by rfl
/-- Nonnegativity of `oneSiteProbKernel` for $n \ge 2$. -/
lemma oneSiteProbKernel_nonneg {n : ℕ} (hn : 2 ≤ n) (β : ℝ) (a b : Fin n) :
    0 ≤ oneSiteProbKernel n β a b :=
  div_nonneg (localTransferWeight_nonneg n β a b) (le_of_lt (oneLayerTransferWeight_pos hn β))
/-- Unit column sum $\sum_{a \in [n]} p_\beta(a \mid b) = 1$ for $n \ge 2$. -/
lemma sum_oneSiteProbKernel {n : ℕ} (hn : 2 ≤ n) (β : ℝ) (b : Fin n) :
    ∑ a : Fin n, oneSiteProbKernel n β a b = 1 := by
  simp_rw [oneSiteProbKernel_def]
  rw [← Finset.sum_div, sum_localTransferWeight (by omega) β b,
    div_self (ne_of_gt (oneLayerTransferWeight_pos hn β))]
/-- For $n \ge 2$, $p_\beta(\cdot \mid b)$ is a probability distribution on $\mathrm{Fin}\,n$. -/
lemma isProbDist_oneSiteProbKernel {n : ℕ} (hn : 2 ≤ n) (β : ℝ) (b : Fin n) :
    IsProbDist (fun a : Fin n ↦ oneSiteProbKernel n β a b) :=
  isProbDist_iff.mpr ⟨fun a ↦ oneSiteProbKernel_nonneg hn β a b, sum_oneSiteProbKernel hn β b⟩

/-- One-site probability mass function $\mu_{x, v}^\beta$ on $\mathrm{Fin}\,n$. -/
noncomputable def oneSiteProbPMF {n : ℕ} (hn : 2 ≤ n) (β : ℝ) (b : Fin n) : PMF (Fin n) :=
  (isProbDist_oneSiteProbKernel hn β b).toPMF
lemma oneSiteProbPMF_def {n : ℕ} (hn : 2 ≤ n) (β : ℝ) (b : Fin n) :
    oneSiteProbPMF hn β b = (isProbDist_oneSiteProbKernel hn β b).toPMF := by rfl
@[simp] lemma oneSiteProbPMF_apply {n : ℕ} (hn : 2 ≤ n) (β : ℝ) (b a : Fin n) :
    oneSiteProbPMF hn β b a = ENNReal.ofReal (oneSiteProbKernel n β a b) := by rfl
/-- Real-valued pointwise evaluation of `oneSiteProbPMF`. -/
lemma toReal_oneSiteProbPMF_apply {n : ℕ} (hn : 2 ≤ n) (β : ℝ) (b a : Fin n) :
    (oneSiteProbPMF hn β b a).toReal = oneSiteProbKernel n β a b :=
  (isProbDist_oneSiteProbKernel hn β b).toReal_toPMF_apply a

/-- Product probability kernel $p_\beta(z \mid x) = \prod_{v=1}^m p_\beta(z_v \mid x_v)$. -/
noncomputable def productProbKernel (m n : ℕ) (β : ℝ) (z x : Fin m → Fin n) : ℝ :=
  ∏ v : Fin m, oneSiteProbKernel n β (z v) (x v)
lemma productProbKernel_def (m n : ℕ) (β : ℝ) (z x : Fin m → Fin n) :
    productProbKernel m n β z x = ∏ v : Fin m, oneSiteProbKernel n β (z v) (x v) := by rfl
/-- Exact identification $p_\beta(z \mid x) = |\langle z \mid U_M(\beta) \mid x \rangle| /
q_n(\beta)^m$ for $n \ge 2$. -/
theorem productProbKernel_eq_norm_div {m n : ℕ} (hn : 2 ≤ n) (β : ℝ) (z x : Fin m → Fin n) :
    productProbKernel m n β z x =
      ‖⟪productOneHotKet z, completeXYProductMixer m n β (productOneHotKet x)⟫_ℂ‖ /
        oneLayerTransferWeight n β ^ m := by
  rw [productProbKernel_def, norm_product_mixer_amplitude hn β z x,
    ← twoClassProductKernel_eq_pow, twoClassProductKernel_def]
  simp_rw [oneSiteProbKernel_def, localTransferWeight_eq_twoClassSymbolKernel]
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
/-- Nonnegativity of `productProbKernel` for $n \ge 2$. -/
lemma productProbKernel_nonneg {m n : ℕ} (hn : 2 ≤ n) (β : ℝ) (z x : Fin m → Fin n) :
    0 ≤ productProbKernel m n β z x :=
  Finset.prod_nonneg fun v _ ↦ oneSiteProbKernel_nonneg hn β (z v) (x v)
/-- Unit total mass $\sum_{z \in [n]^m} p_\beta(z \mid x) = 1$ for $n \ge 2$. -/
lemma sum_productProbKernel {m n : ℕ} (hn : 2 ≤ n) (β : ℝ) (x : Fin m → Fin n) :
    ∑ z : Fin m → Fin n, productProbKernel m n β z x = 1 := by
  simp_rw [productProbKernel_def]
  rw [← Fintype.prod_sum (fun v a ↦ oneSiteProbKernel n β a (x v))]
  exact Finset.prod_eq_one fun v _ ↦ sum_oneSiteProbKernel hn β (x v)
/-- For $n \ge 2$, $p_\beta(\cdot \mid x)$ is a finite probability distribution on $[n]^m$. -/
lemma isProbDist_productProbKernel {m n : ℕ} (hn : 2 ≤ n) (β : ℝ) (x : Fin m → Fin n) :
    IsProbDist (fun z : Fin m → Fin n ↦ productProbKernel m n β z x) :=
  isProbDist_iff.mpr ⟨fun z ↦ productProbKernel_nonneg hn β z x, sum_productProbKernel hn β x⟩

/-- Product probability mass function $\mu_x^\beta$ on $[n]^m$. -/
noncomputable def productProbPMF {m n : ℕ} (hn : 2 ≤ n) (β : ℝ) (x : Fin m → Fin n) :
    PMF (Fin m → Fin n) :=
  (isProbDist_productProbKernel hn β x).toPMF
lemma productProbPMF_def {m n : ℕ} (hn : 2 ≤ n) (β : ℝ) (x : Fin m → Fin n) :
    productProbPMF hn β x = (isProbDist_productProbKernel hn β x).toPMF := by rfl
@[simp] lemma productProbPMF_apply {m n : ℕ} (hn : 2 ≤ n) (β : ℝ) (x z : Fin m → Fin n) :
    productProbPMF hn β x z = ENNReal.ofReal (productProbKernel m n β z x) := by rfl
/-- Real-valued pointwise evaluation of `productProbPMF`. -/
lemma toReal_productProbPMF_apply {m n : ℕ} (hn : 2 ≤ n) (β : ℝ) (x z : Fin m → Fin n) :
    (productProbPMF hn β x z).toReal = productProbKernel m n β z x :=
  (isProbDist_productProbKernel hn β x).toReal_toPMF_apply z

/-- Product-measure identification $\mu_x^\beta = \bigotimes_{v=1}^m \mu_{x, v}^\beta$ under
discrete $\sigma$-algebras on $\mathrm{Fin}\,n$. -/
theorem productProbMeasure_eq_pi {m n : ℕ} [MeasurableSpace (Fin n)]
    [DiscreteMeasurableSpace (Fin n)] (hn : 2 ≤ n) (β : ℝ) (x : Fin m → Fin n) :
    (productProbPMF hn β x).toMeasure =
      Measure.pi (fun v : Fin m ↦ (oneSiteProbPMF hn β (x v)).toMeasure) := by
  refine Measure.ext_of_singleton fun z ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton z), Measure.pi_singleton]
  simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    productProbPMF_apply, oneSiteProbPMF_apply, productProbKernel_def]
  exact ENNReal.ofReal_prod_of_nonneg fun v _ ↦ oneSiteProbKernel_nonneg hn β (z v) (x v)

/-- The radial distance map $R_y : [n]^m \to \{0, \dots, m\}$, $R_y(z) = d(z, y)$. -/
def radialMapFin {m n : ℕ} (y z : Fin m → Fin n) : Fin (m + 1) :=
  ⟨hammingDist z y, Nat.lt_succ_of_le (hammingDist_le_card_fintype.trans_eq (Fintype.card_fin m))⟩
lemma radialMapFin_def {m n : ℕ} (y z : Fin m → Fin n) :
    radialMapFin y z =
      ⟨hammingDist z y,
        Nat.lt_succ_of_le (hammingDist_le_card_fintype.trans_eq (Fintype.card_fin m))⟩ := by rfl
@[simp] lemma radialMapFin_val {m n : ℕ} (y z : Fin m → Fin n) :
    (radialMapFin y z).1 = hammingDist z y := by rfl

/-- Normalized shell kernel $P_{r, t}^{(\beta)} = T_{r, t}(\beta) / q_n(\beta)^m$. -/
noncomputable def normalizedShellKernel (m n : ℕ) (β : ℝ) (r t : ℕ) : ℝ :=
  shellTransfer m n r t β / oneLayerTransferWeight n β ^ m
lemma normalizedShellKernel_def (m n : ℕ) (β : ℝ) (r t : ℕ) :
    normalizedShellKernel m n β r t =
      shellTransfer m n r t β / oneLayerTransferWeight n β ^ m := by rfl

/-- Row-stochastic transpose $(P_{r, t}^{(\beta)})_{t, r = 0}^m$ on $\mathrm{Fin}(m + 1)$. -/
noncomputable def normalizedShellMatrix (m n : ℕ) (β : ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  fun t r ↦ normalizedShellKernel m n β r.1 t.1
lemma normalizedShellMatrix_def (m n : ℕ) (β : ℝ) :
    normalizedShellMatrix m n β = fun t r ↦ normalizedShellKernel m n β r.1 t.1 := by rfl
@[simp] lemma normalizedShellMatrix_apply (m n : ℕ) (β : ℝ) (t r : Fin (m + 1)) :
    normalizedShellMatrix m n β t r = normalizedShellKernel m n β r.1 t.1 := by rfl

end NormalizedKernels

/-! ### 2. Finite Fubini Principle (`lem:fubini-radial-shell`) -/

section FubiniRadialShell

/-- Partitioning a weighted path sum over $[n]^{m(\ell + 1)}$ by the terminal Hamming sphere
`TauCeti.hammingSphere y r` (`lem:fubini-radial-shell`, `eq:fubini-radial-shell`). -/
theorem fubini_radial_shell {m n : ℕ} (f : ℕ → ℝ) (y : Fin m → Fin n) (β : ℕ → ℝ) (ℓ : ℕ) :
    ∑ path : Fin (ℓ + 1) → Fin m → Fin n,
        f (hammingDist (path (Fin.last ℓ)) y) * mixerPathWeight m n β ℓ path =
      ∑ r ∈ Finset.range (m + 1),
        f r *
          ∑ path ∈ Finset.univ.filter
              (fun p : Fin (ℓ + 1) → Fin m → Fin n ↦
                p (Fin.last ℓ) ∈ TauCeti.hammingSphere y r),
            mixerPathWeight m n β ℓ path := by
  simpa only [TauCeti.mem_hammingSphere, hammingDist_comm y] using sum_f_comp_eq_sum_fiber
    (m := m) (fun p : Fin (ℓ + 1) → Fin m → Fin n ↦ hammingDist (p (Fin.last ℓ)) y)
    (fun p ↦ hammingDist_le_card_fintype.trans_eq (Fintype.card_fin m))
    f (mixerPathWeight m n β ℓ)

/-- Indicator specialization of `fubini_radial_shell`: choosing $f = \mathbf{1}_{\{r\}}$ recovers
$v_r^{(\ell)}$ (`lem:fubini-radial-shell`). -/
theorem fubini_radial_shell_indicator {m n : ℕ} (hn : 2 ≤ n) (y : Fin m → Fin n) (β : ℕ → ℝ)
    (ℓ r : ℕ) (hr : r ≤ m) :
    ∑ path : Fin (ℓ + 1) → Fin m → Fin n,
        (if hammingDist (path (Fin.last ℓ)) y = r then (1 : ℝ) else 0) *
          mixerPathWeight m n β ℓ path =
      shellWeightVector m n β ℓ r := by
  rw [fubini_radial_shell (fun k ↦ if k = r then (1 : ℝ) else 0) y β ℓ, Finset.sum_eq_single r]
  · simp only [↓reduceIte, one_mul]
    exact (shellWeightVector_eq_sum_paths hn y β ℓ r hr).symm
  · intro k _ hkr; simp [hkr]
  · intro hr'; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hr)) hr'

end FubiniRadialShell

/-! ### 3. Normalized Shell-Count Recursion (`cor:normalized-shell-count-recursion`) -/

section NormalizedShellRecursion

/-- Normalized shell weight
$\widehat{v}_r^{(\ell)} = \bigl(\prod_{j=0}^{\ell - 1} q_n(\beta_j)^{-m}\bigr) v_r^{(\ell)}$. -/
noncomputable def normalizedShellWeight (m n : ℕ) (β : ℕ → ℝ) (ℓ r : ℕ) : ℝ :=
  (∏ j ∈ Finset.range ℓ, (oneLayerTransferWeight n (β j) ^ m)⁻¹) *
    shellWeightVector m n β ℓ r
lemma normalizedShellWeight_def (m n : ℕ) (β : ℕ → ℝ) (ℓ r : ℕ) :
    normalizedShellWeight m n β ℓ r =
      (∏ j ∈ Finset.range ℓ, (oneLayerTransferWeight n (β j) ^ m)⁻¹) *
        shellWeightVector m n β ℓ r := by rfl
@[simp] lemma normalizedShellWeight_zero (m n : ℕ) (β : ℕ → ℝ) (r : ℕ) :
    normalizedShellWeight m n β 0 r = shellWeightVector m n β 0 r := by
  simp [normalizedShellWeight_def]

/-- Normalized shell-count recursion
$\widehat{v}_r^{(\ell + 1)} = \sum_{t=0}^m P_{r, t}^{(\beta_\ell)} \widehat{v}_t^{(\ell)}$
(`cor:normalized-shell-count-recursion`, `eq:normalized-v-recursion-general`). -/
theorem normalized_shell_count_recursion (m n : ℕ) (β : ℕ → ℝ) (ℓ r : ℕ) (hr : r ≤ m) :
    normalizedShellWeight m n β (ℓ + 1) r =
      ∑ t ∈ Finset.range (m + 1),
        normalizedShellKernel m n (β ℓ) r t * normalizedShellWeight m n β ℓ t := by
  rw [normalizedShellWeight_def, Finset.prod_range_succ,
    exact_shell_transfer_recursion m n β ℓ r hr, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [normalizedShellKernel_def, normalizedShellWeight_def, div_eq_mul_inv]; ring

/-- Uniform initial Hamming-shell law $\rho_t^{(0)} = |S_t(y)| / n^m$. -/
noncomputable def uniformInitialShellLaw (m n t : ℕ) : ℝ :=
  initialShellCount m n t / (n : ℝ) ^ m
lemma uniformInitialShellLaw_def (m n t : ℕ) :
    uniformInitialShellLaw m n t = initialShellCount m n t / (n : ℝ) ^ m := by rfl

/-- Time-inhomogeneous radial shell law $\rho_r^{(\ell)}$ evolved by `normalizedShellKernel`. -/
noncomputable def radialShellLaw (m n : ℕ) (β : ℕ → ℝ) (ρ₀ : ℕ → ℝ) : ℕ → ℕ → ℝ :=
  shellWeightVec m ρ₀ (fun j r t ↦ normalizedShellKernel m n (β j) r t)
lemma radialShellLaw_def (m n : ℕ) (β : ℕ → ℝ) (ρ₀ : ℕ → ℝ) :
    radialShellLaw m n β ρ₀ =
      shellWeightVec m ρ₀ (fun j r t ↦ normalizedShellKernel m n (β j) r t) := by rfl
@[simp] lemma radialShellLaw_zero (m n : ℕ) (β : ℕ → ℝ) (ρ₀ : ℕ → ℝ) (r : ℕ) :
    radialShellLaw m n β ρ₀ 0 r = if r ≤ m then ρ₀ r else 0 :=
  shellWeightVec_zero m ρ₀ _ r
/-- Recursive step of `radialShellLaw` for $r \le m$. -/
lemma radialShellLaw_succ (m n : ℕ) (β : ℕ → ℝ) (ρ₀ : ℕ → ℝ) (ℓ r : ℕ) (hr : r ≤ m) :
    radialShellLaw m n β ρ₀ (ℓ + 1) r =
      ∑ t ∈ Finset.range (m + 1),
        normalizedShellKernel m n (β ℓ) r t * radialShellLaw m n β ρ₀ ℓ t := by
  rw [radialShellLaw_def, shellWeightVec_succ]; simp only [hr, ↓reduceIte]

/-- Uniform shell-law comparison $\widehat{v}_r^{(\ell)} = n^m \rho_r^{(\ell)}$ for $n \ge 2$ and
$r \le m$ (`cor:normalized-shell-count-recursion`). -/
theorem normalizedShellWeight_eq_card_mul_radialShellLaw {m n : ℕ} (hn : 2 ≤ n) (β : ℕ → ℝ)
    (ℓ : ℕ) :
    ∀ r ≤ m,
      normalizedShellWeight m n β ℓ r =
        (n : ℝ) ^ m * radialShellLaw m n β (uniformInitialShellLaw m n) ℓ r := by
  induction ℓ with
  | zero =>
    intro r hr
    have hnm : (n : ℝ) ^ m ≠ 0 := pow_ne_zero m (by positivity)
    simp only [normalizedShellWeight_zero, shellWeightVector_zero_depth, radialShellLaw_zero,
      hr, ↓reduceIte, uniformInitialShellLaw_def]
    field_simp [hnm]
  | succ ℓ ih =>
    intro r hr
    rw [normalized_shell_count_recursion m n β ℓ r hr, radialShellLaw_succ m n β _ ℓ r hr,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [ih t (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))]; ring

end NormalizedShellRecursion

/-! ### 4. Shell-Independent Normalization, Radial Pushforward, and Stochasticity
(`cor:shell-independent-normalization`, `prop:shell-transfer-product-pushforward`,
`cor:normalized-shell-kernel-stochastic`) -/

section RadialPushforward

/-- Sphere sum of `productProbKernel` over `TauCeti.hammingSphere y r` equals
`normalizedShellKernel`. -/
lemma sum_hammingSphere_productProbKernel {m n : ℕ} (hn : 2 ≤ n) (β : ℝ) (y x : Fin m → Fin n)
    (r : ℕ) :
    ∑ z ∈ TauCeti.hammingSphere y r, productProbKernel m n β z x =
      normalizedShellKernel m n β r (hammingDist x y) := by
  rw [Finset.sum_congr rfl fun z _ ↦ productProbKernel_eq_norm_div hn β z x, ← Finset.sum_div,
    ← oneLayerShellTransfer_def, oneLayerShellTransfer_eq_shellTransfer hn y x r β,
    normalizedShellKernel_def]
/-- Pushforward of $\mu_x^\beta$ under $R_y$ equals $P_{r, d(x, y)}^{(\beta)}$
(`prop:shell-transfer-product-pushforward`, `eq:radial-pushforward-T-general`). -/
theorem shell_transfer_product_pushforward {m n : ℕ} (hn : 2 ≤ n) (β : ℝ) (x y : Fin m → Fin n)
    (r : Fin (m + 1)) :
    ((productProbPMF hn β x).map (radialMapFin y) r).toReal =
      normalizedShellKernel m n β r.1 (hammingDist x y) := by
  rw [PMF.map_apply, tsum_fintype]
  trans (ENNReal.ofReal (∑ z ∈ TauCeti.hammingSphere y r.1, productProbKernel m n β z x)).toReal
  · congr 1
    rw [ENNReal.ofReal_sum_of_nonneg fun z _ ↦ productProbKernel_nonneg hn β z x,
      TauCeti.hammingSphere_def, Finset.sum_filter]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    split_ifs with h₁ h₂ h₃
    · exact productProbPMF_apply hn β x z
    · exact absurd ((hammingDist_comm y z).trans (congrArg Fin.val h₁).symm) h₂
    · exact absurd (Fin.ext ((hammingDist_comm z y).trans h₃).symm) h₁
    · rfl
  · rw [ENNReal.toReal_ofReal (Finset.sum_nonneg fun z _ ↦ productProbKernel_nonneg hn β z x),
      sum_hammingSphere_productProbKernel hn β y x r.1]
/-- Radial invariance: $(R_y)_\# \mu_x^\beta$ depends on $(x, y)$ only through $d(x, y)$
(`prop:shell-transfer-product-pushforward`). -/
theorem shell_transfer_product_pushforward_eq_of_hammingDist_eq {m n : ℕ} (hn : 2 ≤ n) (β : ℝ)
    {x₁ y₁ x₂ y₂ : Fin m → Fin n} (hdist : hammingDist x₁ y₁ = hammingDist x₂ y₂) :
    (productProbPMF hn β x₁).map (radialMapFin y₁) =
      (productProbPMF hn β x₂).map (radialMapFin y₂) := by
  ext r
  rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ r) (PMF.apply_ne_top _ r),
    shell_transfer_product_pushforward hn β x₁ y₁ r,
    shell_transfer_product_pushforward hn β x₂ y₂ r, hdist]
/-- Probability generating function of $(R_y)_\# \mu_x^\beta$ at any $\zeta \in \mathbb{R}$
(`prop:shell-transfer-product-pushforward`, `eq:radial-pgf-general`). -/
theorem radial_pgf_eq {m n : ℕ} (hn : 2 ≤ n) (β ζ : ℝ) (x y : Fin m → Fin n) :
    ∑ r : Fin (m + 1),
        ((productProbPMF hn β x).map (radialMapFin y) r).toReal * ζ ^ r.1 =
      ((‖completeXYOffDiagAmp n β‖ +
          (‖completeXYDiagAmp n β‖ + ((n : ℝ) - 2) * ‖completeXYOffDiagAmp n β‖) * ζ) /
          oneLayerTransferWeight n β) ^ hammingDist x y *
        ((‖completeXYDiagAmp n β‖ + ((n : ℝ) - 1) * ‖completeXYOffDiagAmp n β‖ * ζ) /
          oneLayerTransferWeight n β) ^ (m - hammingDist x y) := by
  have ht : hammingDist x y ≤ m := hammingDist_le_card_fintype.trans_eq (Fintype.card_fin m)
  simp_rw [shell_transfer_product_pushforward hn β x y, normalizedShellKernel_def]
  rw [Fin.sum_univ_eq_sum_range (fun r ↦ shellTransfer m n r (hammingDist x y) β /
    oneLayerTransferWeight n β ^ m * ζ ^ r)]
  have hdiv : (∑ r ∈ Finset.range (m + 1),
      shellTransfer m n r (hammingDist x y) β / oneLayerTransferWeight n β ^ m * ζ ^ r) =
      (∑ r ∈ Finset.range (m + 1), shellTransfer m n r (hammingDist x y) β * ζ ^ r) /
        oneLayerTransferWeight n β ^ m := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun r _ ↦ by ring
  rw [hdiv, shell_transfer_generating_eval m n (hammingDist x y) ht β ζ, div_pow, div_pow,
    div_mul_div_comm, ← pow_add, Nat.add_sub_of_le ht]
/-- Multiplying the radial PGF by $q_n(\beta)^m$ recovers the unnormalized shell-transfer
generating function (`prop:shell-transfer-product-pushforward`,
`eq:radial-pgf-unnormalized-general`). -/
theorem radial_pgf_unnormalized_eq {m n : ℕ} (hn : 2 ≤ n) (β ζ : ℝ) (x y : Fin m → Fin n) :
    oneLayerTransferWeight n β ^ m *
        (∑ r : Fin (m + 1),
          ((productProbPMF hn β x).map (radialMapFin y) r).toReal * ζ ^ r.1) =
      (‖completeXYOffDiagAmp n β‖ +
          (‖completeXYDiagAmp n β‖ + ((n : ℝ) - 2) * ‖completeXYOffDiagAmp n β‖) * ζ) ^
            hammingDist x y *
        (‖completeXYDiagAmp n β‖ + ((n : ℝ) - 1) * ‖completeXYOffDiagAmp n β‖ * ζ) ^
          (m - hammingDist x y) := by
  have ht : hammingDist x y ≤ m := hammingDist_le_card_fintype.trans_eq (Fintype.card_fin m)
  rw [radial_pgf_eq hn β ζ x y, div_pow, div_pow, div_mul_div_comm, ← pow_add,
    Nat.add_sub_of_le ht,
    mul_div_cancel₀ _ (pow_ne_zero m (ne_of_gt (oneLayerTransferWeight_pos hn β)))]
/-- Nonnegativity of `normalizedShellKernel` (`cor:normalized-shell-kernel-stochastic`). -/
theorem normalizedShellKernel_nonneg {m n r t : ℕ} (hn : 2 ≤ n) (ht : t ≤ m) (β : ℝ) :
    0 ≤ normalizedShellKernel m n β r t :=
  div_nonneg (shellTransfer_nonneg hn ht β)
    (pow_nonneg (le_of_lt (oneLayerTransferWeight_pos hn β)) m)
/-- Unit column sum $\sum_{r=0}^m P_{r, t}^{(\beta)} = 1$
(`cor:normalized-shell-kernel-stochastic`). -/
theorem sum_normalizedShellKernel_eq_one {m n t : ℕ} (hn : 2 ≤ n) (ht : t ≤ m) (β : ℝ) :
    ∑ r ∈ Finset.range (m + 1), normalizedShellKernel m n β r t = 1 := by
  simp_rw [normalizedShellKernel_def]
  rw [← Finset.sum_div, sum_shellTransfer_eq m n t ht β,
    div_self (pow_ne_zero m (ne_of_gt (oneLayerTransferWeight_pos hn β)))]
/-- Generating function of the normalized shell kernel $P_{r, t}^{(\beta)}$ at any
$\zeta \in \mathbb{R}$ (`cor:shell-independent-normalization`,
`eq:normalized-shell-transfer-gf`). -/
theorem normalizedShellKernel_generating_eval {m n t : ℕ} (hn : 2 ≤ n) (ht : t ≤ m) (β ζ : ℝ) :
    ∑ r ∈ Finset.range (m + 1), normalizedShellKernel m n β r t * ζ ^ r =
      ((‖completeXYOffDiagAmp n β‖ +
          (‖completeXYDiagAmp n β‖ + ((n : ℝ) - 2) * ‖completeXYOffDiagAmp n β‖) * ζ) /
          oneLayerTransferWeight n β) ^ t *
        ((‖completeXYDiagAmp n β‖ + ((n : ℝ) - 1) * ‖completeXYOffDiagAmp n β‖ * ζ) /
          oneLayerTransferWeight n β) ^ (m - t) := by
  have hq : oneLayerTransferWeight n β ^ m ≠ 0 :=
    pow_ne_zero m (ne_of_gt (oneLayerTransferWeight_pos hn β))
  simp_rw [normalizedShellKernel_def]
  have hdiv : (∑ r ∈ Finset.range (m + 1),
      shellTransfer m n r t β / oneLayerTransferWeight n β ^ m * ζ ^ r) =
      (∑ r ∈ Finset.range (m + 1), shellTransfer m n r t β * ζ ^ r) /
        oneLayerTransferWeight n β ^ m := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun r _ ↦ by ring
  rw [hdiv, div_eq_iff hq, shell_transfer_generating_eval m n t ht β ζ, div_pow, div_pow,
    div_mul_div_comm, ← pow_add, Nat.add_sub_of_le ht, div_mul_cancel₀ _ hq]
/-- Shell-independent normalization (`cor:shell-independent-normalization`): the total outgoing
shell-transfer mass $\sum_{r=0}^m T_{r, t}(\beta) = q_n(\beta)^m$ is independent of the
incoming shell $t$ (`eq:shell-transfer-total-mass`), the normalized kernel $P_{r, t}^{(\beta)}$
is normalized over $r$, and its generating function satisfies
`eq:normalized-shell-transfer-gf`. -/
theorem shell_independent_normalization {m n t : ℕ} (hn : 2 ≤ n) (ht : t ≤ m) (β : ℝ) :
    (∑ r ∈ Finset.range (m + 1), shellTransfer m n r t β = oneLayerTransferWeight n β ^ m) ∧
      (∑ r ∈ Finset.range (m + 1), normalizedShellKernel m n β r t = 1) ∧
      (∀ ζ : ℝ,
        ∑ r ∈ Finset.range (m + 1), normalizedShellKernel m n β r t * ζ ^ r =
          ((‖completeXYOffDiagAmp n β‖ +
              (‖completeXYDiagAmp n β‖ + ((n : ℝ) - 2) * ‖completeXYOffDiagAmp n β‖) * ζ) /
              oneLayerTransferWeight n β) ^ t *
            ((‖completeXYDiagAmp n β‖ + ((n : ℝ) - 1) * ‖completeXYOffDiagAmp n β‖ * ζ) /
              oneLayerTransferWeight n β) ^ (m - t)) :=
  ⟨sum_shellTransfer_eq m n t ht β, sum_normalizedShellKernel_eq_one hn ht β,
    fun ζ ↦ normalizedShellKernel_generating_eval hn ht β ζ⟩
/-- `normalizedShellMatrix m n β` satisfies `ProbabilityTheory.IsStochasticMatrix`
(`cor:normalized-shell-kernel-stochastic`). -/
theorem isStochasticMatrix_normalizedShellMatrix {m n : ℕ} (hn : 2 ≤ n) (β : ℝ) :
    IsStochasticMatrix (normalizedShellMatrix m n β) := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun t r ↦ normalizedShellKernel_nonneg hn (Nat.lt_succ_iff.mp t.2) β, fun t ↦ ?_⟩
  simp_rw [normalizedShellMatrix_apply]
  rw [Fin.sum_univ_eq_sum_range (fun r ↦ normalizedShellKernel m n β r t.1)]
  exact sum_normalizedShellKernel_eq_one hn (Nat.lt_succ_iff.mp t.2) β

end RadialPushforward

/-! ### 5. Two-Species Poisson–Binomial Law (`cor:two-species-poisson-binomial`) -/

section TwoSpeciesPoissonBinomial

/-- One-coordinate outward flip probability $p_+(\beta) = (n - 1)|a_1(\beta)| / q_n(\beta)$. -/
noncomputable def pPlus (n : ℕ) (β : ℝ) : ℝ :=
  ((n : ℝ) - 1) * ‖completeXYOffDiagAmp n β‖ / oneLayerTransferWeight n β
lemma pPlus_def (n : ℕ) (β : ℝ) :
    pPlus n β = ((n : ℝ) - 1) * ‖completeXYOffDiagAmp n β‖ / oneLayerTransferWeight n β := by rfl
/-- One-coordinate inward return probability $p_-(\beta) = |a_1(\beta)| / q_n(\beta)$. -/
noncomputable def pMinus (n : ℕ) (β : ℝ) : ℝ :=
  ‖completeXYOffDiagAmp n β‖ / oneLayerTransferWeight n β
lemma pMinus_def (n : ℕ) (β : ℝ) :
    pMinus n β = ‖completeXYOffDiagAmp n β‖ / oneLayerTransferWeight n β := by rfl
/-- Complementary probability $1 - p_+(\beta) = |a_0(\beta)| / q_n(\beta)$. -/
lemma one_sub_pPlus_eq {n : ℕ} (hn : 2 ≤ n) (β : ℝ) :
    1 - pPlus n β = ‖completeXYDiagAmp n β‖ / oneLayerTransferWeight n β := by
  have hq : oneLayerTransferWeight n β ≠ 0 := ne_of_gt (oneLayerTransferWeight_pos hn β)
  rw [pPlus_def]; field_simp [hq]; rw [oneLayerTransferWeight_def]; ring
/-- Complementary probability $1 - p_-(\beta) = (|a_0(\beta)| + (n - 2)|a_1(\beta)|) /
q_n(\beta)$. -/
lemma one_sub_pMinus_eq {n : ℕ} (hn : 2 ≤ n) (β : ℝ) :
    1 - pMinus n β =
      (‖completeXYDiagAmp n β‖ + ((n : ℝ) - 2) * ‖completeXYOffDiagAmp n β‖) /
        oneLayerTransferWeight n β := by
  have hq : oneLayerTransferWeight n β ≠ 0 := ne_of_gt (oneLayerTransferWeight_pos hn β)
  rw [pMinus_def]; field_simp [hq]; rw [oneLayerTransferWeight_def]; ring
/-- $p_+(\beta) \in [0, 1]$ for $n \ge 2$. -/
lemma pPlus_mem_Icc {n : ℕ} (hn : 2 ≤ n) (β : ℝ) : pPlus n β ∈ Set.Icc 0 1 := by
  have hq : 0 < oneLayerTransferWeight n β := oneLayerTransferWeight_pos hn β
  have h2 : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn
  refine ⟨div_nonneg (mul_nonneg (by linarith) (norm_nonneg _)) (le_of_lt hq), ?_⟩
  rw [pPlus_def, div_le_one hq, oneLayerTransferWeight_def]
  linarith [norm_nonneg (completeXYDiagAmp n β)]
/-- $p_-(\beta) \in [0, 1]$ for $n \ge 2$. -/
lemma pMinus_mem_Icc {n : ℕ} (hn : 2 ≤ n) (β : ℝ) : pMinus n β ∈ Set.Icc 0 1 := by
  have hq : 0 < oneLayerTransferWeight n β := oneLayerTransferWeight_pos hn β
  have h2 : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn
  refine ⟨div_nonneg (norm_nonneg _) (le_of_lt hq), ?_⟩
  rw [pMinus_def, div_le_one hq, oneLayerTransferWeight_def]
  nlinarith [norm_nonneg (completeXYOffDiagAmp n β), norm_nonneg (completeXYDiagAmp n β)]
/-- $1 - p_-(\beta) \in [0, 1]$ for $n \ge 2$. -/
lemma one_sub_pMinus_mem_Icc {n : ℕ} (hn : 2 ≤ n) (β : ℝ) : 1 - pMinus n β ∈ Set.Icc 0 1 := by
  rcases pMinus_mem_Icc hn β with ⟨h0, h1⟩; exact ⟨by linarith, by linarith⟩

/-- Coordinatewise mismatch Bernoulli parameter induced by $(x, y)$. -/
noncomputable def radialBernoulliParam {m n : ℕ} (β : ℝ) (x y : Fin m → Fin n) (v : Fin m) : ℝ :=
  if x v = y v then pPlus n β else 1 - pMinus n β
lemma radialBernoulliParam_def {m n : ℕ} (β : ℝ) (x y : Fin m → Fin n) (v : Fin m) :
    radialBernoulliParam β x y v = if x v = y v then pPlus n β else 1 - pMinus n β := by rfl
/-- Every entry of `radialBernoulliParam` lies in $[0, 1]$. -/
lemma radialBernoulliParam_mem_Icc {m n : ℕ} (hn : 2 ≤ n) (β : ℝ) (x y : Fin m → Fin n)
    (v : Fin m) : radialBernoulliParam β x y v ∈ Set.Icc 0 1 := by
  rw [radialBernoulliParam_def]; split_ifs
  · exact pPlus_mem_Icc hn β
  · exact one_sub_pMinus_mem_Icc hn β
/-- Canonical sorted two-species parameter vector: $m - t$ coordinates of $p_+(\beta)$ followed
by $t$ coordinates of $1 - p_-(\beta)$. -/
noncomputable def twoSpeciesParam (m n t : ℕ) (β : ℝ) (v : Fin m) : ℝ :=
  if v.1 < m - t then pPlus n β else 1 - pMinus n β
lemma twoSpeciesParam_def (m n t : ℕ) (β : ℝ) (v : Fin m) :
    twoSpeciesParam m n t β v = if v.1 < m - t then pPlus n β else 1 - pMinus n β := by rfl
/-- Every entry of `twoSpeciesParam` lies in $[0, 1]$. -/
lemma twoSpeciesParam_mem_Icc {m n t : ℕ} (hn : 2 ≤ n) (β : ℝ) (v : Fin m) :
    twoSpeciesParam m n t β v ∈ Set.Icc 0 1 := by
  rw [twoSpeciesParam_def]; split_ifs
  · exact pPlus_mem_Icc hn β
  · exact one_sub_pMinus_mem_Icc hn β

private lemma sum_oneSiteProbKernel_decide_ne {n : ℕ} (hn : 2 ≤ n) (β : ℝ) (a₀ y₀ : Fin n)
    (u : Bool) :
    ∑ a ∈ Finset.univ.filter (fun a : Fin n ↦ decide (a ≠ y₀) = u),
        oneSiteProbKernel n β a a₀ =
      if u then (if a₀ = y₀ then pPlus n β else 1 - pMinus n β)
      else 1 - (if a₀ = y₀ then pPlus n β else 1 - pMinus n β) := by
  have hy_val :
      oneSiteProbKernel n β y₀ a₀ = 1 - (if a₀ = y₀ then pPlus n β else 1 - pMinus n β) := by
    by_cases h : a₀ = y₀
    · subst h
      simp only [↓reduceIte, one_sub_pPlus_eq hn β, oneSiteProbKernel_def,
        localTransferWeight_self]
    · simp only [h, ↓reduceIte, sub_sub_cancel, oneSiteProbKernel_def,
        localTransferWeight_of_ne n β (Ne.symm h), pMinus_def]
  cases u with
  | false =>
    have hfilt : (Finset.univ.filter fun a : Fin n ↦ decide (a ≠ y₀) = false) = {y₀} := by
      ext a; simp
    rw [hfilt, Finset.sum_singleton]; simpa using hy_val
  | true =>
    have hfilt : (Finset.univ.filter fun a : Fin n ↦ decide (a ≠ y₀) = true) =
        Finset.univ.erase y₀ := by ext a; simp [Finset.mem_erase]
    rw [hfilt]
    have htot := sum_oneSiteProbKernel hn β a₀
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ y₀)] at htot
    simp only [↓reduceIte]; linarith [hy_val]

private lemma sum_hammingSphere_productProbKernel_eq_poissonBinomialVec {m n : ℕ} (hn : 2 ≤ n)
    (β : ℝ) (x y : Fin m → Fin n) (r : Fin (m + 1)) :
    ∑ z ∈ TauCeti.hammingSphere y r.1, productProbKernel m n β z x =
      poissonBinomialVec (radialBernoulliParam β x y) r := by
  let ind : (Fin m → Fin n) → (Fin m → Bool) := fun z v ↦ decide (z v ≠ y v)
  let S : Finset (Fin m → Bool) :=
    Finset.univ.filter fun u : Fin m → Bool ↦ (Finset.univ.filter fun v ↦ u v = true).card = r.1
  have hbi : TauCeti.hammingSphere y r.1 =
      S.biUnion (fun u ↦ Finset.univ.filter fun z : Fin m → Fin n ↦ ind z = u) := by
    ext z
    simp only [TauCeti.mem_hammingSphere, hammingDist_comm y z, Finset.mem_biUnion,
      Finset.mem_filter, Finset.mem_univ, true_and, S]
    exact ⟨fun hz ↦ ⟨ind z, by simpa [ind, hammingDist] using hz, rfl⟩,
      fun ⟨u, hu, hzu⟩ ↦ by subst hzu; simpa [ind, hammingDist] using hu⟩
  have hdisj : (S : Set (Fin m → Bool)).PairwiseDisjoint
      (fun u ↦ Finset.univ.filter fun z : Fin m → Fin n ↦ ind z = u) := fun _ _ _ _ hne ↦
    Finset.disjoint_left.mpr fun _ hz₁ hz₂ ↦
      hne ((Finset.mem_filter.mp hz₁).2.symm.trans (Finset.mem_filter.mp hz₂).2)
  rw [hbi, Finset.sum_biUnion hdisj, Finset.sum_filter, poissonBinomialVec_apply]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  split_ifs with hu
  · have hpi : (Finset.univ.filter fun z : Fin m → Fin n ↦ ind z = u) =
        Fintype.piFinset (fun v : Fin m ↦
          Finset.univ.filter fun a : Fin n ↦ decide (a ≠ y v) = u v) := by
      ext z; simp [ind, funext_iff]
    rw [hpi]; simp_rw [productProbKernel_def]
    rw [← Finset.prod_univ_sum (f := fun v a ↦ oneSiteProbKernel n β a (x v))]
    exact Finset.prod_congr rfl fun v _ ↦ by
      simpa [radialBernoulliParam_def] using sum_oneSiteProbKernel_decide_ne hn β (x v) (y v) (u v)
  · rfl

/-- Identification of $P_{r, t}^{(\beta)}$ with `poissonBinomialVec (twoSpeciesParam m n t β)`. -/
theorem normalizedShellKernel_eq_poissonBinomialVec {m n t : ℕ} (hn : 2 ≤ n) (ht : t ≤ m)
    (β : ℝ) (r : Fin (m + 1)) :
    normalizedShellKernel m n β r.1 t = poissonBinomialVec (twoSpeciesParam m n t β) r := by
  let a₀ : Fin n := ⟨0, by omega⟩
  let a₁ : Fin n := ⟨1, by omega⟩
  have hne : a₁ ≠ a₀ := fun h ↦ by have hval := congrArg Fin.val h; simp [a₀, a₁] at hval
  let y₀ : Fin m → Fin n := fun _ ↦ a₀
  let x₀ : Fin m → Fin n := fun v ↦ if v.1 < m - t then a₀ else a₁
  have hdist : hammingDist x₀ y₀ = t := by
    rw [hammingDist]
    have hfilt : (Finset.univ.filter fun v : Fin m ↦ x₀ v ≠ y₀ v) =
        Finset.univ.filter fun v : Fin m ↦ m - t ≤ v.1 := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, x₀, y₀]
      split_ifs with hv <;> simp [hne, hv, not_le.mpr, not_lt.mp]
    rw [hfilt]
    have hcard : (Finset.univ.filter fun v : Fin m ↦ m - t ≤ v.1).card =
        (Finset.range t).card := Finset.card_bij (fun v _ ↦ v.1 - (m - t))
      (fun v hv ↦ Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hv).2; omega))
      (fun v₁ hv₁ v₂ hv₂ h ↦ Fin.ext (by
        have := (Finset.mem_filter.mp hv₁).2; have := (Finset.mem_filter.mp hv₂).2; omega))
      (fun k hk ↦ ⟨⟨m - t + k, by have := Finset.mem_range.mp hk; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩)
    rw [hcard, Finset.card_range]
  have hparam : radialBernoulliParam β x₀ y₀ = twoSpeciesParam m n t β := by
    ext v; by_cases hv : v.1 < m - t <;>
      simp [radialBernoulliParam_def, twoSpeciesParam_def, x₀, y₀, hv, hne]
  conv_lhs => rw [← hdist]
  rw [← sum_hammingSphere_productProbKernel hn β y₀ x₀ r.1,
    sum_hammingSphere_productProbKernel_eq_poissonBinomialVec hn β x₀ y₀ r, hparam]

/-- Coordinatewise Poisson–Binomial PMF form of $(R_y)_\# \mu_x^\beta$
(`cor:two-species-poisson-binomial`). -/
theorem two_species_poisson_binomial_pmf {m n : ℕ} (hn : 2 ≤ n) (β : ℝ) (x y : Fin m → Fin n) :
    (productProbPMF hn β x).map (radialMapFin y) =
      poissonBinomialPMF (radialBernoulliParam β x y)
        (radialBernoulliParam_mem_Icc hn β x y) := by
  ext r
  rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ r) (PMF.apply_ne_top _ r),
    shell_transfer_product_pushforward hn β x y r,
    ← sum_hammingSphere_productProbKernel hn β y x r.1,
    sum_hammingSphere_productProbKernel_eq_poissonBinomialVec hn β x y r,
    toReal_poissonBinomialPMF_apply]

/-- Canonical sorted two-species Poisson–Binomial PMF form of $(R_y)_\# \mu_x^\beta$ with
$m - d(x, y)$ coordinates of $p_+(\beta)$ and $d(x, y)$ coordinates of $1 - p_-(\beta)$
(`cor:two-species-poisson-binomial`). -/
theorem two_species_poisson_binomial_pmf_sorted {m n : ℕ} (hn : 2 ≤ n) (β : ℝ)
    (x y : Fin m → Fin n) :
    (productProbPMF hn β x).map (radialMapFin y) =
      poissonBinomialPMF (twoSpeciesParam m n (hammingDist x y) β)
        (twoSpeciesParam_mem_Icc hn β) := by
  have ht : hammingDist x y ≤ m := hammingDist_le_card_fintype.trans_eq (Fintype.card_fin m)
  ext r
  rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ r) (PMF.apply_ne_top _ r),
    shell_transfer_product_pushforward hn β x y r,
    normalizedShellKernel_eq_poissonBinomialVec hn ht β r, toReal_poissonBinomialPMF_apply]

/-- Measure-level radial pushforward on $\mathbb{N}$: pushing `(productProbPMF hn β x).toMeasure`
forward along `z ↦ hammingDist z y` yields `TauCeti.Probability.poissonBinomialMeasure`
(`prop:shell-transfer-product-pushforward`, `cor:two-species-poisson-binomial`). -/
theorem map_radialDist_productProbMeasure_eq_poissonBinomialMeasure {m n : ℕ}
    [MeasurableSpace (Fin n)] [DiscreteMeasurableSpace (Fin n)] (hn : 2 ≤ n) (β : ℝ)
    (x y : Fin m → Fin n) :
    ((productProbPMF hn β x).toMeasure).map (fun z ↦ hammingDist z y) =
      TauCeti.Probability.poissonBinomialMeasure
        (fun v ↦ ⟨radialBernoulliParam β x y v, radialBernoulliParam_mem_Icc hn β x y v⟩) := by
  have hcomp : (fun z : Fin m → Fin n ↦ hammingDist z y) = Fin.val ∘ radialMapFin y := rfl
  rw [hcomp, ← Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
    PMF.toMeasure_map (productProbPMF hn β x) (f := radialMapFin y) (measurable_of_countable _),
    two_species_poisson_binomial_pmf hn β x y]
  exact map_val_toMeasure_poissonBinomialPMF
    (fun v ↦ ⟨radialBernoulliParam β x y v, radialBernoulliParam_mem_Icc hn β x y v⟩)

/-- Discrete binomial convolution representation of $P_{r, t}^{(\beta)}$ as
$\mathrm{Bin}(m - t, p_+(\beta)) * \mathrm{Bin}(t, 1 - p_-(\beta))$
(`cor:two-species-poisson-binomial`). -/
theorem normalizedShellKernel_eq_binom_conv {m n r t : ℕ} (hn : 2 ≤ n) (ht : t ≤ m) (β : ℝ) :
    normalizedShellKernel m n β r t =
      ∑ j ∈ Finset.range (r + 1),
        ((Nat.choose (m - t) (r - j) : ℝ) * pPlus n β ^ (r - j) *
            (1 - pPlus n β) ^ (m - t - (r - j))) *
          ((Nat.choose t j : ℝ) * (1 - pMinus n β) ^ j * pMinus n β ^ (t - j)) := by
  have hq : oneLayerTransferWeight n β ≠ 0 := ne_of_gt (oneLayerTransferWeight_pos hn β)
  have hsub : Finset.range (min t r + 1) ⊆ Finset.range (r + 1) :=
    Finset.range_mono (Nat.succ_le_succ (min_le_right t r))
  rw [normalizedShellKernel_def, shell_transfer_explicit, Finset.sum_div,
    ← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjlt : j < min t r + 1 := Finset.mem_range.mp hj
    by_cases hrm : r - j ≤ m - t
    · rw [one_sub_pPlus_eq hn β, one_sub_pMinus_eq hn β, pPlus_def, pMinus_def]
      simp_rw [div_pow]
      have hden : oneLayerTransferWeight n β ^ (r - j) *
          oneLayerTransferWeight n β ^ (m - t - (r - j)) *
          (oneLayerTransferWeight n β ^ j * oneLayerTransferWeight n β ^ (t - j)) =
          oneLayerTransferWeight n β ^ m := by
        rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
      field_simp [hq]; rw [← hden]; ring
    · simp [Nat.choose_eq_zero_of_lt (show m - t < r - j by omega)]
  · intro j hj hnot
    have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp only [Finset.mem_range] at hnot
    simp [Nat.choose_eq_zero_of_lt (show t < j by omega)]

/-- Coordinatewise mismatch indicator $\mathbf{1}_{\{z_v \ne y_v\}} \in \{0, 1\}$. -/
def radialCoordIndicator {m n : ℕ} (y : Fin m → Fin n) (v : Fin m) (z : Fin m → Fin n) : ℕ :=
  if z v ≠ y v then 1 else 0
lemma radialCoordIndicator_def {m n : ℕ} (y : Fin m → Fin n) (v : Fin m) (z : Fin m → Fin n) :
    radialCoordIndicator y v z = if z v ≠ y v then 1 else 0 := by rfl
/-- The sum of the coordinate mismatch indicators equals $R_y(z) = d(z, y)$. -/
theorem sum_radialCoordIndicator {m n : ℕ} (y z : Fin m → Fin n) :
    ∑ v : Fin m, radialCoordIndicator y v z = (radialMapFin y z).1 := by
  simp_rw [radialCoordIndicator_def]
  rw [Finset.sum_boole, Nat.cast_id, radialMapFin_val, hammingDist]
/-- Under $\mu_x^\beta$, the coordinate mismatch indicators $(\mathbf{1}_{\{Z_v \ne y_v\}})_{v=1}^m$
are mutually independent (`cor:two-species-poisson-binomial`). -/
theorem iIndepFun_radial_indicators {m n : ℕ} [MeasurableSpace (Fin n)]
    [DiscreteMeasurableSpace (Fin n)] (hn : 2 ≤ n) (β : ℝ) (x y : Fin m → Fin n) :
    iIndepFun (radialCoordIndicator y) (productProbPMF hn β x).toMeasure := by
  rw [productProbMeasure_eq_pi hn β x]
  exact iIndepFun_pi (X := fun v a ↦ if a ≠ y v then (1 : ℕ) else 0)
    fun v ↦ (measurable_of_countable _).aemeasurable

/-- Marginal mismatch probability $\Pr_{\mu_x^\beta}(\mathbf{1}_{\{Z_v \ne y_v\}} = 1)$ at
coordinate $v$: $p_+(\beta)$ when $x_v = y_v$, and $1 - p_-(\beta)$ when $x_v \ne y_v$. -/
theorem radialCoordIndicator_prob_eq_one {m n : ℕ} [MeasurableSpace (Fin n)]
    [DiscreteMeasurableSpace (Fin n)] (hn : 2 ≤ n) (β : ℝ) (x y : Fin m → Fin n) (v : Fin m) :
    ((productProbPMF hn β x).toMeasure {z | radialCoordIndicator y v z = 1}).toReal =
      if x v = y v then pPlus n β else 1 - pMinus n β := by
  rw [productProbMeasure_eq_pi hn β x]
  have hset : {z : Fin m → Fin n | radialCoordIndicator y v z = 1} =
      Set.univ.pi (fun w : Fin m ↦ if w = v then {a : Fin n | a ≠ y v} else Set.univ) := by
    ext z
    simp only [Set.mem_ofPred_eq, radialCoordIndicator_def, Set.mem_univ_pi]
    refine ⟨fun hz w ↦ ?_, fun hz ↦ ?_⟩
    · split_ifs with hw
      · subst hw; simpa using hz
      · trivial
    · have hv := hz v; simp only [↓reduceIte, Set.mem_ofPred_eq] at hv; simp [hv]
  rw [hset, Measure.pi_pi, Finset.prod_eq_single v]
  · simp only [↓reduceIte]
    rw [PMF.toMeasure_apply_fintype]
    have hsum :
        (∑ a : Fin n, Set.indicator {a : Fin n | a ≠ y v} (oneSiteProbPMF hn β (x v)) a) =
          ENNReal.ofReal (∑ a ∈ Finset.univ.filter (fun a : Fin n ↦ decide (a ≠ y v) = true),
            oneSiteProbKernel n β a (x v)) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun a _ ↦ oneSiteProbKernel_nonneg hn β a (x v),
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases ha : a ≠ y v <;> simp [Set.indicator, ha]
    rw [hsum, ENNReal.toReal_ofReal (Finset.sum_nonneg fun a _ ↦
      oneSiteProbKernel_nonneg hn β a (x v))]
    simpa using sum_oneSiteProbKernel_decide_ne hn β (x v) (y v) true
  · intro w _ hwv; simp [hwv, measure_univ]
  · intro hv; exact absurd (Finset.mem_univ v) hv
/-- Marginal probability $\Pr(\xi_v = 1) = p_+(\beta)$ when $x_v = y_v$. -/
theorem radialCoordIndicator_prob_eq_one_of_eq {m n : ℕ} [MeasurableSpace (Fin n)]
    [DiscreteMeasurableSpace (Fin n)] (hn : 2 ≤ n) (β : ℝ) (x y : Fin m → Fin n) (v : Fin m)
    (hv : x v = y v) :
    ((productProbPMF hn β x).toMeasure {z | radialCoordIndicator y v z = 1}).toReal =
      pPlus n β := by
  rw [radialCoordIndicator_prob_eq_one hn β x y v]; simp [hv]
/-- Marginal probability $\Pr(\eta_v = 1) = 1 - p_-(\beta)$ when $x_v \ne y_v$. -/
theorem radialCoordIndicator_prob_eq_one_of_ne {m n : ℕ} [MeasurableSpace (Fin n)]
    [DiscreteMeasurableSpace (Fin n)] (hn : 2 ≤ n) (β : ℝ) (x y : Fin m → Fin n) (v : Fin m)
    (hv : x v ≠ y v) :
    ((productProbPMF hn β x).toMeasure {z | radialCoordIndicator y v z = 1}).toReal =
      1 - pMinus n β := by
  rw [radialCoordIndicator_prob_eq_one hn β x y v]; simp [hv]

/-- Marginal match probability $\Pr_{\mu_x^\beta}(\mathbf{1}_{\{Z_v \ne y_v\}} = 0)$ at
coordinate $v$: $1 - p_+(\beta)$ when $x_v = y_v$, and $p_-(\beta)$ when $x_v \ne y_v$. -/
theorem radialCoordIndicator_prob_eq_zero {m n : ℕ} [MeasurableSpace (Fin n)]
    [DiscreteMeasurableSpace (Fin n)] (hn : 2 ≤ n) (β : ℝ) (x y : Fin m → Fin n) (v : Fin m) :
    ((productProbPMF hn β x).toMeasure {z | radialCoordIndicator y v z = 0}).toReal =
      if x v = y v then 1 - pPlus n β else pMinus n β := by
  have hcompl : {z : Fin m → Fin n | radialCoordIndicator y v z = 0} =
      {z : Fin m → Fin n | radialCoordIndicator y v z = 1}ᶜ := by
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, radialCoordIndicator_def]
    split_ifs <;> simp
  rw [hcompl, measure_compl MeasurableSet.of_discrete (measure_ne_top _ _), measure_univ,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one,
    radialCoordIndicator_prob_eq_one hn β x y v]
  split_ifs <;> ring
/-- Marginal probability $\Pr(\xi_v = 0) = |a_0(\beta)| / q_n(\beta)$ when $x_v = y_v$. -/
theorem radialCoordIndicator_prob_eq_zero_of_eq {m n : ℕ} [MeasurableSpace (Fin n)]
    [DiscreteMeasurableSpace (Fin n)] (hn : 2 ≤ n) (β : ℝ) (x y : Fin m → Fin n) (v : Fin m)
    (hv : x v = y v) :
    ((productProbPMF hn β x).toMeasure {z | radialCoordIndicator y v z = 0}).toReal =
      ‖completeXYDiagAmp n β‖ / oneLayerTransferWeight n β := by
  rw [radialCoordIndicator_prob_eq_zero hn β x y v, ← one_sub_pPlus_eq hn β]; simp [hv]
/-- Marginal probability $\Pr(\eta_v = 0) = |a_1(\beta)| / q_n(\beta)$ when $x_v \ne y_v$. -/
theorem radialCoordIndicator_prob_eq_zero_of_ne {m n : ℕ} [MeasurableSpace (Fin n)]
    [DiscreteMeasurableSpace (Fin n)] (hn : 2 ≤ n) (β : ℝ) (x y : Fin m → Fin n) (v : Fin m)
    (hv : x v ≠ y v) :
    ((productProbPMF hn β x).toMeasure {z | radialCoordIndicator y v z = 0}).toReal =
      ‖completeXYOffDiagAmp n β‖ / oneLayerTransferWeight n β := by
  rw [radialCoordIndicator_prob_eq_zero hn β x y v, ← pMinus_def]; simp [hv]

end TwoSpeciesPoissonBinomial

end Papers.arxiv_2607_13630

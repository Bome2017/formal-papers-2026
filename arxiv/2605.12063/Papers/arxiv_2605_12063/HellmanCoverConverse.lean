module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malhar A. Managoli, Vinod M. Prabhakaran,
   "Memory Constrained Adversarial Hypothesis Testing", arXiv:2605.12063 (v2),
   https://arxiv.org/abs/2605.12063. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2605_12063/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2605_12063.LikelihoodRatios
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Finite-Memory Hellman-Cover Converse Lower Bounds

This module formalizes the finite-memory Hellman-Cover converse lower bound for randomized
$S$-state finite-state-machine (FSM) detectors on a finite alphabet $\mathcal{X}$, covering all
probability distributions $p \in \mathcal{P}_0$, $q \in \mathcal{P}_1$ (including boundary
distributions with zero-probability symbols where $\gamma_{\mathrm{HC}}(p, q) = \infty$) and all
memory sizes $S \ge 1$, under standard Lean axioms.

## Main declarations
* `inv_one_add_rpow_toReal_eq_rpow`, `inv_one_add_rpow_toReal_eq_sqrt`: algebraic bridges relating
  the `[0, ∞]`-valued formula `((1 + g ^ (((S - 1 : ℕ) : ℝ) / 2))⁻¹).toReal` to real expressions
  `1 / (1 + g.toReal ^ (((S - 1 : ℕ) : ℝ) / 2))` and `1 / (1 + √(g.toReal ^ (S - 1)))` when
  `g ≠ ⊤`.
* `hellmanCover_converse_detector`, `hellmanCover_converse_detector_real`: simple-vs-simple
  Hellman-Cover lower bound `((1 + (gammaHC p q) ^ (((S - 1 : ℕ) : ℝ) / 2))⁻¹).toReal` on the
  asymptotic Cesàro error probability of any $S$-state detector against memoryless strategies
  `(constAdvStrategy S p hp_mem, constAdvStrategy S q hq_mem)`.
* `hellmanCover_converse_detectorRisk`: lower bound on the worst-case adversarial risk
  `detectorRisk D P0 P1` of a fixed detector `D`.
* `hellmanCover_converse_minimaxRisk`, `hellmanCover_converse_minimaxRisk_real`: Lemma 1, proving
  $P_e^*(S) \ge (1 + \bar{\gamma}^{(S-1)/2})^{-1}$ for arbitrary hypothesis sets
  $\mathcal{P}_0, \mathcal{P}_1 \subseteq \Delta(\mathcal{X})$.

## Source correspondence
* `journal_version.tex` (`arXiv:2605.12063v2`):
  - Section II-A (`\label{sec:hellman-cover}`, lines 140–163):
    `hellmanCover_converse_detector`, `hellmanCover_converse_detector_real`.
  - Section V (`\label{sec:converse}`, Lemma 1 `\label{lm:Hellman_converse}`, lines 471–481):
    `hellmanCover_converse_detectorRisk`,
    `hellmanCover_converse_minimaxRisk`, `hellmanCover_converse_minimaxRisk_real`.

## Formalization notes
None.
-/

public section

namespace Papers.arxiv_2605_12063

open Finset Filter ProbabilityTheory Topology
open scoped ENNReal NNReal

/-! ### Section 1: Extended-Real to Real Power Bridges and Finite-Likelihood Bounds -/

/-- When `g : ℝ≥0∞` is finite, `((1 + g ^ r)⁻¹).toReal = 1 / (1 + g.toReal ^ r)` for `0 ≤ r`. -/
theorem inv_one_add_rpow_toReal_eq_rpow {g : ℝ≥0∞} (hg : g ≠ ⊤) {r : ℝ} (hr : 0 ≤ r) :
    ((1 + g ^ r)⁻¹).toReal = 1 / (1 + g.toReal ^ r) := by
  have h_eq : g = ENNReal.ofReal g.toReal := (ENNReal.ofReal_toReal hg).symm
  have hrpow_nn : 0 ≤ g.toReal ^ r := Real.rpow_nonneg ENNReal.toReal_nonneg r
  have hden_pos : 0 < 1 + g.toReal ^ r := by linarith
  conv_lhs => rw [h_eq]
  rw [ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hr, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add zero_le_one hrpow_nn, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hden_pos.le, one_div]

/-- For `x ≥ 0` and `k : ℕ`, `Real.sqrt (x ^ k) = x ^ ((k : ℝ) / 2)`. -/
theorem sqrt_pow_eq_rpow_div_two {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    Real.sqrt (x ^ k) = x ^ ((k : ℝ) / 2) := by
  have hexp : (k : ℝ) * (1 / 2 : ℝ) = (k : ℝ) / 2 := by ring
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx, hexp]

/-- When `g : ℝ≥0∞` is finite, `((1 + g ^ (((S - 1 : ℕ) : ℝ) / 2))⁻¹).toReal` equals
`1 / (1 + Real.sqrt (g.toReal ^ (S - 1)))`. -/
theorem inv_one_add_rpow_toReal_eq_sqrt {g : ℝ≥0∞} (hg : g ≠ ⊤) (S : ℕ) :
    ((1 + g ^ (((S - 1 : ℕ) : ℝ) / 2))⁻¹).toReal =
      1 / (1 + Real.sqrt (g.toReal ^ (S - 1))) := by
  rw [inv_one_add_rpow_toReal_eq_rpow hg (by positivity),
    sqrt_pow_eq_rpow_div_two ENNReal.toReal_nonneg (S - 1)]

private theorem finite_likelihood_bounds_of_gammaHC_ne_top {X : Type*} [Fintype X] {p q : X → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) (hfin : gammaHC p q ≠ ⊤) :
    ∃ l₁ l₂ : ℝ, 1 ≤ l₁ ∧ 1 ≤ l₂ ∧ (gammaHC p q).toReal = l₁ * l₂ ∧
      (∀ x : X, q x ≤ l₁ * p x) ∧ (∀ x : X, p x ≤ l₂ * q x) := by
  let L₁ : ℝ≥0∞ := ⨆ x : X, extLikelihoodRatio p q x
  let L₂ : ℝ≥0∞ := ⨆ x : X, extLikelihoodRatio q p x
  have h1_L₁ : 1 ≤ L₁ := one_le_iSup_extLikelihoodRatio hp hq
  have h1_L₂ : 1 ≤ L₂ := one_le_iSup_extLikelihoodRatio hq hp
  have hL₁_ne0 : L₁ ≠ 0 := (lt_of_lt_of_le zero_lt_one h1_L₁).ne'
  have hL₂_ne0 : L₂ ≠ 0 := (lt_of_lt_of_le zero_lt_one h1_L₂).ne'
  have hL₁_top : L₁ ≠ ⊤ := fun htop ↦ hfin (by
    rw [gammaHC_def]; change L₁ * L₂ = ⊤; rw [htop, ENNReal.top_mul hL₂_ne0])
  have hL₂_top : L₂ ≠ ⊤ := fun htop ↦ hfin (by
    rw [gammaHC_def]; change L₁ * L₂ = ⊤; rw [htop, ENNReal.mul_top hL₁_ne0])
  have hl₁_ge1 : 1 ≤ L₁.toReal := ENNReal.toReal_one ▸ ENNReal.toReal_mono hL₁_top h1_L₁
  have hl₂_ge1 : 1 ≤ L₂.toReal := ENNReal.toReal_one ▸ ENNReal.toReal_mono hL₂_top h1_L₂
  have h_pt : ∀ (u v : X → ℝ) (hu : IsProbDist u) (hv : IsProbDist v)
      (L : ℝ≥0∞), L = (⨆ x : X, extLikelihoodRatio u v x) → L ≠ ⊤ →
      ∀ x : X, v x ≤ L.toReal * u x := fun u v hu hv L hL_eq hL_ne_top x ↦ by
    have hx_le : extLikelihoodRatio u v x ≤ L := hL_eq ▸ le_iSup _ x
    by_cases hu0 : u x = 0
    · by_cases hv0 : v x = 0
      · rw [hu0, hv0, mul_zero]
      · have hv_pos : 0 < ENNReal.ofReal (v x) :=
          ENNReal.ofReal_pos.mpr (lt_of_le_of_ne (hv.nonneg x) (Ne.symm hv0))
        rw [extLikelihoodRatio_def, hu0, ENNReal.ofReal_zero, ENNReal.div_zero hv_pos.ne'] at hx_le
        exact False.elim (hL_ne_top (top_unique hx_le))
    · have hu_pos : 0 < u x := lt_of_le_of_ne (hu.nonneg x) (Ne.symm hu0)
      rw [extLikelihoodRatio_eq_ofReal_div hu_pos] at hx_le
      exact (div_le_iff₀ hu_pos).mp ((ENNReal.ofReal_le_iff_le_toReal hL_ne_top).mp hx_le)
  exact ⟨L₁.toReal, L₂.toReal, hl₁_ge1, hl₂_ge1, gammaHC_def p q ▸ ENNReal.toReal_mul,
    h_pt p q hp hq L₁ rfl hL₁_top, h_pt q p hq hp L₂ rfl hL₂_top⟩

/-! ### Section 2: Perturbed Markov Kernel and Abel Stationary Distribution -/

/-- State transition matrix `P_p(s, t) = ∑_x p(x) π(t | s, x)` under distribution `p`. -/
private def transMat {S : ℕ} {X : Type*} [Fintype X] (D : Detector S X) (p : X → ℝ)
    (s t : Fin S) : ℝ :=
  ∑ x : X, p x * D.trans s x t

private theorem transMat_nonneg {S : ℕ} {X : Type*} [Fintype X] (D : Detector S X)
    {p : X → ℝ} (hp : IsProbDist p) (s t : Fin S) : 0 ≤ transMat D p s t :=
  sum_nonneg fun x _ ↦ mul_nonneg (hp.nonneg x) (D.trans_nonneg s x t)

private theorem sum_transMat_eq_one {S : ℕ} {X : Type*} [Fintype X] (D : Detector S X)
    {p : X → ℝ} (hp : IsProbDist p) (s : Fin S) : ∑ t : Fin S, transMat D p s t = 1 := by
  unfold transMat; rw [sum_comm]
  simp only [← mul_sum, D.trans_sum_eq_one, mul_one, hp.sum_eq_one]

private theorem transMat_le_mul {S : ℕ} {X : Type*} [Fintype X] (D : Detector S X)
    {p q : X → ℝ} {l : ℝ} (hpq : ∀ x : X, q x ≤ l * p x) (s t : Fin S) :
    transMat D q s t ≤ l * transMat D p s t := by
  unfold transMat; rw [mul_sum]
  refine sum_le_sum fun x _ ↦ ?_
  calc
    q x * D.trans s x t ≤ (l * p x) * D.trans s x t :=
      mul_le_mul_of_nonneg_right (hpq x) (D.trans_nonneg s x t)
    _ = l * (p x * D.trans s x t) := by ring

/-- Perturbed Markov kernel resetting to `D.init` with probability `ε`. -/
private def pertTransMat {S : ℕ} {X : Type*} [Fintype X] (D : Detector S X) (p : X → ℝ)
    (ε : ℝ) (s t : Fin S) : ℝ :=
  (1 - ε) * transMat D p s t + ε * (if t = D.init then 1 else 0)

private theorem pertTransMat_nonneg {S : ℕ} {X : Type*} [Fintype X] (D : Detector S X)
    {p : X → ℝ} (hp : IsProbDist p) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (s t : Fin S) :
    0 ≤ pertTransMat D p ε s t := by
  unfold pertTransMat
  refine add_nonneg (mul_nonneg (by linarith) (transMat_nonneg D hp s t)) ?_
  split_ifs <;> linarith

private theorem sum_pertTransMat_eq_one {S : ℕ} {X : Type*} [Fintype X] (D : Detector S X)
    {p : X → ℝ} (hp : IsProbDist p) (ε : ℝ) (s : Fin S) :
    ∑ t : Fin S, pertTransMat D p ε s t = 1 := by
  unfold pertTransMat
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_transMat_eq_one D hp s]; simp

private theorem eps_le_pertTransMat_init {S : ℕ} {X : Type*} [Fintype X] (D : Detector S X)
    {p : X → ℝ} (hp : IsProbDist p) {ε : ℝ} (hε1 : ε < 1) (s : Fin S) :
    ε ≤ pertTransMat D p ε s D.init := by
  unfold pertTransMat; simp only [↓reduceIte, mul_one]
  linarith [mul_nonneg (by linarith : 0 ≤ 1 - ε) (transMat_nonneg D hp s D.init)]

private theorem pertTransMat_le_mul {S : ℕ} {X : Type*} [Fintype X] (D : Detector S X)
    {p q : X → ℝ} {l : ℝ} (hl : 1 ≤ l) (hpq : ∀ x : X, q x ≤ l * p x)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (s t : Fin S) :
    pertTransMat D q ε s t ≤ l * pertTransMat D p ε s t := by
  unfold pertTransMat
  have h1 : (1 - ε) * transMat D q s t ≤ l * ((1 - ε) * transMat D p s t) := by
    calc
      (1 - ε) * transMat D q s t ≤ (1 - ε) * (l * transMat D p s t) :=
        mul_le_mul_of_nonneg_left (transMat_le_mul D hpq s t) (by linarith)
      _ = l * ((1 - ε) * transMat D p s t) := by ring
  have h_if : 0 ≤ ε * (if t = D.init then (1 : ℝ) else 0) := by split_ifs <;> linarith
  linarith [le_mul_of_one_le_left h_if hl]

/-- Abel-discounted state occupation distribution `ε ∑_{k=0}^∞ (1 - ε)^k ℙ[R_k = s]`. -/
private noncomputable def abelStateProb {S : ℕ} {X : Type*} [Fintype X] (D : Detector S X)
    {P : Set (X → ℝ)} (A : AdvStrategy S X P) (ε : ℝ) (s : Fin S) : ℝ :=
  ε * ∑' k : ℕ, (1 - ε) ^ k * stateProb D A k s

private theorem summable_abelStateProb_term {S : ℕ} {X : Type*} [Fintype X] (D : Detector S X)
    {P : Set (X → ℝ)} (hP : P ⊆ probSimplex X) (A : AdvStrategy S X P)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (s : Fin S) :
    Summable fun k : ℕ ↦ (1 - ε) ^ k * stateProb D A k s :=
  Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (pow_nonneg (by linarith) k) (stateProb_nonneg D hP A k s))
    (fun k ↦ mul_le_of_le_one_right (pow_nonneg (by linarith) k) (stateProb_le_one D hP A k s))
    (summable_geometric_of_lt_one (by linarith) (by linarith))

private theorem abelStateProb_nonneg {S : ℕ} {X : Type*} [Fintype X] (D : Detector S X)
    {P : Set (X → ℝ)} (hP : P ⊆ probSimplex X) (A : AdvStrategy S X P)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (s : Fin S) :
    0 ≤ abelStateProb D A ε s :=
  mul_nonneg hε0.le (tsum_nonneg fun k ↦
    mul_nonneg (pow_nonneg (by linarith) k) (stateProb_nonneg D hP A k s))

private theorem sum_abelStateProb_eq_one {S : ℕ} {X : Type*} [Fintype X] (D : Detector S X)
    {P : Set (X → ℝ)} (hP : P ⊆ probSimplex X) (A : AdvStrategy S X P)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∑ s : Fin S, abelStateProb D A ε s = 1 := by
  unfold abelStateProb
  rw [← mul_sum, ← Summable.tsum_finsetSum (fun s _ ↦
    summable_abelStateProb_term D hP A hε0 hε1 s)]
  have h_term : (fun k : ℕ ↦ ∑ s : Fin S, (1 - ε) ^ k * stateProb D A k s) =
      fun k : ℕ ↦ (1 - ε) ^ k := by
    ext k; rw [← mul_sum, sum_stateProb_eq_one D hP A k, mul_one]
  rw [h_term, tsum_geometric_of_lt_one (by linarith) (by linarith)]
  ring_nf; exact mul_inv_cancel₀ hε0.ne'

private theorem abelStateProb_stationary {S : ℕ} {X : Type*} [Fintype X] (D : Detector S X)
    {P : Set (X → ℝ)} (hP : P ⊆ probSimplex X) (p : X → ℝ) (hp : p ∈ P)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (t : Fin S) :
    ∑ s : Fin S, abelStateProb D (constAdvStrategy S p hp) ε s * pertTransMat D p ε s t =
      abelStateProb D (constAdvStrategy S p hp) ε t := by
  let A := constAdvStrategy S p hp
  have hsum_t := summable_abelStateProb_term D hP A hε0 hε1 t
  have h_tsum : (∑' k : ℕ, (1 - ε) ^ k * stateProb D A k t) =
      (if t = D.init then 1 else 0) +
        (1 - ε) * ∑ s : Fin S, (∑' k : ℕ, (1 - ε) ^ k * stateProb D A k s) * transMat D p s t := by
    rw [hsum_t.tsum_eq_zero_add]
    simp only [pow_zero, one_mul, stateProb_zero, pow_succ']; congr 1
    have h_inner : (fun k : ℕ ↦ (1 - ε) * (1 - ε) ^ k * stateProb D A (k + 1) t) =
        fun k : ℕ ↦ (1 - ε) * ∑ s : Fin S,
          ((1 - ε) ^ k * stateProb D A k s) * transMat D p s t := by
      ext k; rw [stateProb_constAdvStrategy_succ, mul_sum, mul_sum]
      exact sum_congr rfl fun s _ ↦ by unfold transMat; ring
    rw [h_inner, tsum_mul_left]; congr 1
    rw [Summable.tsum_finsetSum (fun s _ ↦
      (summable_abelStateProb_term D hP A hε0 hε1 s).mul_right (transMat D p s t))]
    exact sum_congr rfl fun s _ ↦ tsum_mul_right
  calc
    ∑ s : Fin S, abelStateProb D A ε s * pertTransMat D p ε s t
      = (1 - ε) * (∑ s : Fin S, abelStateProb D A ε s * transMat D p s t) +
          (∑ s : Fin S, abelStateProb D A ε s) * (ε * if t = D.init then 1 else 0) := by
        unfold pertTransMat; simp only [mul_add, sum_add_distrib, ← sum_mul]
        congr 1; rw [mul_sum]; exact sum_congr rfl fun s _ ↦ by ring
    _ = ε * (if t = D.init then 1 else 0) +
          ε * ((1 - ε) * ∑ s : Fin S,
            (∑' k : ℕ, (1 - ε) ^ k * stateProb D A k s) * transMat D p s t) := by
        rw [sum_abelStateProb_eq_one D hP A hε0 hε1, one_mul]; unfold abelStateProb
        have h_pull : (∑ s : Fin S, (ε * ∑' k : ℕ, (1 - ε) ^ k * stateProb D A k s) *
            transMat D p s t) =
            ε * ∑ s : Fin S, (∑' k : ℕ, (1 - ε) ^ k * stateProb D A k s) * transMat D p s t := by
          rw [mul_sum]; exact sum_congr rfl fun s _ ↦ by ring
        rw [h_pull]; ring
    _ = abelStateProb D A ε t := by unfold abelStateProb; rw [h_tsum, mul_add]

/-! ### Section 3: Cut-Flux Stationary Ratio Bound and Pairwise Error Inequality -/

private theorem stationary_init_pos {S : ℕ} {mu : Fin S → ℝ} {P : Fin S → Fin S → ℝ}
    {init : Fin S} {ε : ℝ} (hε : 0 < ε) (hmu_nonneg : ∀ s, 0 ≤ mu s)
    (hmu_sum : ∑ s, mu s = 1) (hstat : ∀ t, ∑ s, mu s * P s t = mu t)
    (hP_init : ∀ s, ε ≤ P s init) : 0 < mu init := by
  have hle : ε ≤ mu init := by
    calc
      ε = (∑ s, mu s) * ε := by rw [hmu_sum, one_mul]
      _ = ∑ s, mu s * ε := sum_mul univ mu ε
      _ ≤ ∑ s, mu s * P s init :=
        sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hP_init s) (hmu_nonneg s)
      _ = mu init := hstat init
  exact lt_of_lt_of_le hε hle

private theorem stationary_support_trans_eq_zero {S : ℕ} {mu : Fin S → ℝ} {P : Fin S → Fin S → ℝ}
    (hmu_nonneg : ∀ s, 0 ≤ mu s) (hP_nonneg : ∀ s t, 0 ≤ P s t)
    (hstat : ∀ t, ∑ s, mu s * P s t = mu t) {s t : Fin S}
    (hs : 0 < mu s) (ht : mu t = 0) : P s t = 0 := by
  have hsum : ∑ s', mu s' * P s' t = 0 := by rw [hstat t, ht]
  have hterm : mu s * P s t = 0 :=
    le_antisymm
      ((single_le_sum (fun s' _ ↦ mul_nonneg (hmu_nonneg s') (hP_nonneg s' t))
        (mem_univ s)).trans hsum.le)
      (mul_nonneg (hmu_nonneg s) (hP_nonneg s t))
  exact (mul_eq_zero.mp hterm).resolve_left hs.ne'

private theorem stationary_zero_imp_zero {S : ℕ} {mu0 mu1 : Fin S → ℝ}
    {P0 P1 : Fin S → Fin S → ℝ} {init : Fin S} {ε lMax : ℝ}
    (hε : 0 < ε) (hmu0_nonneg : ∀ s, 0 ≤ mu0 s) (hmu0_sum : ∑ s, mu0 s = 1)
    (hstat0 : ∀ t, ∑ s, mu0 s * P0 s t = mu0 t)
    (hP0_nonneg : ∀ s t, 0 ≤ P0 s t) (hP0_init : ∀ s, ε ≤ P0 s init)
    (hmu1_nonneg : ∀ s, 0 ≤ mu1 s) (hstat1 : ∀ t, ∑ s, mu1 s * P1 s t = mu1 t)
    (hP1_nonneg : ∀ s t, 0 ≤ P1 s t) (hP1_sum : ∀ s, ∑ t, P1 s t = 1)
    (hP1_init : ∀ s, ε ≤ P1 s init) (hP1_le : ∀ s t, P1 s t ≤ lMax * P0 s t) :
    ∀ s, mu0 s = 0 → mu1 s = 0 := by
  let R0 : Finset (Fin S) := univ.filter fun s ↦ 0 < mu0 s
  have hinit_R0 : init ∈ R0 := mem_filter.mpr ⟨mem_univ init,
    stationary_init_pos hε hmu0_nonneg hmu0_sum hstat0 hP0_init⟩
  have hP1_zero : ∀ s ∈ R0, ∀ t ∈ R0ᶜ, P1 s t = 0 := by
    intro s hs t ht
    have hmu0_t : mu0 t = 0 := by
      have hnot : ¬ (0 < mu0 t) := fun hpos ↦
        (mem_compl.mp ht) (mem_filter.mpr ⟨mem_univ t, hpos⟩)
      linarith [hmu0_nonneg t]
    have hP0_st : P0 s t = 0 :=
      stationary_support_trans_eq_zero hmu0_nonneg hP0_nonneg hstat0 (mem_filter.mp hs).2 hmu0_t
    exact le_antisymm ((hP1_le s t).trans (by rw [hP0_st, mul_zero])) (hP1_nonneg s t)
  have hP1_compl_le : ∀ s : Fin S, ∑ t ∈ R0ᶜ, P1 s t ≤ 1 - ε := by
    intro s
    have hsplit : ∑ t ∈ R0, P1 s t + ∑ t ∈ R0ᶜ, P1 s t = 1 := by
      rw [sum_add_sum_compl R0 fun t ↦ P1 s t, hP1_sum s]
    have hinit_le : ε ≤ ∑ t ∈ R0, P1 s t :=
      (hP1_init s).trans (single_le_sum (fun t _ ↦ hP1_nonneg s t) hinit_R0)
    linarith
  have hsum_compl : ∑ t ∈ R0ᶜ, mu1 t ≤ (1 - ε) * ∑ s ∈ R0ᶜ, mu1 s := by
    calc
      ∑ t ∈ R0ᶜ, mu1 t = ∑ t ∈ R0ᶜ, ∑ s : Fin S, mu1 s * P1 s t :=
        sum_congr rfl fun t _ ↦ (hstat1 t).symm
      _ = ∑ t ∈ R0ᶜ, (∑ s ∈ R0, mu1 s * P1 s t + ∑ s ∈ R0ᶜ, mu1 s * P1 s t) :=
        sum_congr rfl fun t _ ↦ by rw [← sum_add_sum_compl R0]
      _ = (∑ t ∈ R0ᶜ, ∑ s ∈ R0, mu1 s * P1 s t) + ∑ t ∈ R0ᶜ, ∑ s ∈ R0ᶜ, mu1 s * P1 s t :=
        sum_add_distrib
      _ = 0 + ∑ s ∈ R0ᶜ, mu1 s * (∑ t ∈ R0ᶜ, P1 s t) := by
        congr 1
        · exact sum_eq_zero fun t ht ↦ sum_eq_zero fun s hs ↦ by
            rw [hP1_zero s hs t ht, mul_zero]
        · rw [sum_comm]
          exact sum_congr rfl fun s _ ↦ (mul_sum _ _ _).symm
      _ ≤ ∑ s ∈ R0ᶜ, mu1 s * (1 - ε) := by
        rw [zero_add]
        exact sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hP1_compl_le s) (hmu1_nonneg s)
      _ = (1 - ε) * ∑ s ∈ R0ᶜ, mu1 s := by rw [← sum_mul, mul_comm]
  have hsum_nonneg : 0 ≤ ∑ s ∈ R0ᶜ, mu1 s := sum_nonneg fun s _ ↦ hmu1_nonneg s
  have hsum_zero : ∑ s ∈ R0ᶜ, mu1 s = 0 := by nlinarith
  intro s hs0
  have hs_compl : s ∈ R0ᶜ := by
    rw [mem_compl, mem_filter, not_and_or]
    exact Or.inr (by linarith)
  exact le_antisymm
    ((single_le_sum (fun s' _ ↦ hmu1_nonneg s') hs_compl).trans hsum_zero.le)
    (hmu1_nonneg s)

private theorem stationary_cut_flux_balance {S : ℕ} {mu : Fin S → ℝ} {P : Fin S → Fin S → ℝ}
    (hmu_nonneg : ∀ s, 0 ≤ mu s) (hP_nonneg : ∀ s t, 0 ≤ P s t)
    (hP_sum : ∀ s, ∑ t, P s t = 1) (hstat : ∀ t, ∑ s, mu s * P s t = mu t)
    {R0 A : Finset (Fin S)} (hR0 : ∀ s ∉ R0, mu s = 0) (hA : A ⊆ R0) :
    ∑ s ∈ A, ∑ t ∈ R0 \ A, mu s * P s t = ∑ s ∈ R0 \ A, ∑ t ∈ A, mu s * P s t := by
  have h_row : ∀ s ∈ R0, ∑ t ∈ R0, mu s * P s t = mu s := by
    intro s _
    have hcompl : ∑ t ∈ R0ᶜ, mu s * P s t = 0 := by
      refine sum_eq_zero fun t ht ↦ ?_
      by_cases hs_pos : 0 < mu s
      · rw [stationary_support_trans_eq_zero hmu_nonneg hP_nonneg hstat hs_pos
          (hR0 t (mem_compl.mp ht)), mul_zero]
      · rw [le_antisymm (not_lt.mp hs_pos) (hmu_nonneg s), zero_mul]
    calc
      ∑ t ∈ R0, mu s * P s t
        = ∑ t ∈ R0, mu s * P s t + ∑ t ∈ R0ᶜ, mu s * P s t := by rw [hcompl, add_zero]
      _ = ∑ t : Fin S, mu s * P s t := sum_add_sum_compl R0 _
      _ = mu s * ∑ t : Fin S, P s t := (mul_sum _ _ _).symm
      _ = mu s := by rw [hP_sum s, mul_one]
  have h_col : ∀ t ∈ R0, ∑ s ∈ R0, mu s * P s t = mu t := by
    intro t _
    have hcompl : ∑ s ∈ R0ᶜ, mu s * P s t = 0 :=
      sum_eq_zero fun s hs ↦ by rw [hR0 s (mem_compl.mp hs), zero_mul]
    calc
      ∑ s ∈ R0, mu s * P s t
        = ∑ s ∈ R0, mu s * P s t + ∑ s ∈ R0ᶜ, mu s * P s t := by rw [hcompl, add_zero]
      _ = ∑ s : Fin S, mu s * P s t := sum_add_sum_compl R0 _
      _ = mu t := hstat t
  have hunion : A ∪ (R0 \ A) = R0 := union_sdiff_of_subset hA
  have hdisj : Disjoint A (R0 \ A) := disjoint_sdiff
  have h1 : ∑ s ∈ A, mu s =
      (∑ s ∈ A, ∑ t ∈ A, mu s * P s t) + ∑ s ∈ A, ∑ t ∈ R0 \ A, mu s * P s t := by
    calc
      ∑ s ∈ A, mu s
        = ∑ s ∈ A, ∑ t ∈ R0, mu s * P s t := sum_congr rfl fun s hs ↦ (h_row s (hA hs)).symm
      _ = ∑ s ∈ A, (∑ t ∈ A, mu s * P s t + ∑ t ∈ R0 \ A, mu s * P s t) :=
        sum_congr rfl fun s _ ↦ by rw [← sum_union hdisj, hunion]
      _ = (∑ s ∈ A, ∑ t ∈ A, mu s * P s t) + ∑ s ∈ A, ∑ t ∈ R0 \ A, mu s * P s t :=
        sum_add_distrib
  have h2 : ∑ t ∈ A, mu t =
      (∑ s ∈ A, ∑ t ∈ A, mu s * P s t) + ∑ s ∈ R0 \ A, ∑ t ∈ A, mu s * P s t := by
    calc
      ∑ t ∈ A, mu t
        = ∑ t ∈ A, ∑ s ∈ R0, mu s * P s t := sum_congr rfl fun t ht ↦ (h_col t (hA ht)).symm
      _ = ∑ s ∈ R0, ∑ t ∈ A, mu s * P s t := sum_comm
      _ = (∑ s ∈ A, ∑ t ∈ A, mu s * P s t) + ∑ s ∈ R0 \ A, ∑ t ∈ A, mu s * P s t := by
        rw [← sum_union hdisj, hunion]
  linarith

private theorem stationary_cut_flux_pos {S : ℕ} {mu : Fin S → ℝ} {P : Fin S → Fin S → ℝ}
    {init : Fin S} {ε : ℝ} (hε : 0 < ε) (hmu_nonneg : ∀ s, 0 ≤ mu s)
    (hP_nonneg : ∀ s t, 0 ≤ P s t) (hP_sum : ∀ s, ∑ t, P s t = 1)
    (hstat : ∀ t, ∑ s, mu s * P s t = mu t) (hP_init : ∀ s, ε ≤ P s init)
    {R0 A : Finset (Fin S)} (hR0_pos : ∀ s ∈ R0, 0 < mu s) (hR0_zero : ∀ s ∉ R0, mu s = 0)
    (hinit : init ∈ R0) (hA_sub : A ⊆ R0) (hA_ne : A.Nonempty) (hB_ne : (R0 \ A).Nonempty) :
    0 < ∑ s ∈ A, ∑ t ∈ R0 \ A, mu s * P s t := by
  by_cases hinit_A : init ∈ A
  · rw [stationary_cut_flux_balance hmu_nonneg hP_nonneg hP_sum hstat hR0_zero hA_sub]
    rcases hB_ne with ⟨s₀, hs₀⟩
    have hterm_pos : 0 < mu s₀ * P s₀ init :=
      mul_pos (hR0_pos s₀ (sdiff_subset hs₀)) (lt_of_lt_of_le hε (hP_init s₀))
    have hle1 : mu s₀ * P s₀ init ≤ ∑ t ∈ A, mu s₀ * P s₀ t :=
      single_le_sum (fun t _ ↦ mul_nonneg (hmu_nonneg s₀) (hP_nonneg s₀ t)) hinit_A
    have hle2 : ∑ t ∈ A, mu s₀ * P s₀ t ≤ ∑ s ∈ R0 \ A, ∑ t ∈ A, mu s * P s t :=
      single_le_sum (fun s _ ↦ sum_nonneg fun t _ ↦ mul_nonneg (hmu_nonneg s) (hP_nonneg s t)) hs₀
    exact lt_of_lt_of_le hterm_pos (hle1.trans hle2)
  · have hinit_B : init ∈ R0 \ A := mem_sdiff.mpr ⟨hinit, hinit_A⟩
    rcases hA_ne with ⟨s₀, hs₀⟩
    have hterm_pos : 0 < mu s₀ * P s₀ init :=
      mul_pos (hR0_pos s₀ (hA_sub hs₀)) (lt_of_lt_of_le hε (hP_init s₀))
    have hle1 : mu s₀ * P s₀ init ≤ ∑ t ∈ R0 \ A, mu s₀ * P s₀ t :=
      single_le_sum (fun t _ ↦ mul_nonneg (hmu_nonneg s₀) (hP_nonneg s₀ t)) hinit_B
    have hle2 : ∑ t ∈ R0 \ A, mu s₀ * P s₀ t ≤ ∑ s ∈ A, ∑ t ∈ R0 \ A, mu s * P s t :=
      single_le_sum (fun s _ ↦ sum_nonneg fun t _ ↦ mul_nonneg (hmu_nonneg s) (hP_nonneg s t)) hs₀
    exact lt_of_lt_of_le hterm_pos (hle1.trans hle2)

private theorem stationary_pairwise_ratio_bound {S : ℕ} {mu0 mu1 : Fin S → ℝ}
    {P0 P1 : Fin S → Fin S → ℝ} {init : Fin S} {ε lMax lMinInv : ℝ}
    (hε : 0 < ε) (hlMax : 1 ≤ lMax) (hlMinInv : 1 ≤ lMinInv)
    (hmu0_nonneg : ∀ s, 0 ≤ mu0 s) (hmu0_sum : ∑ s, mu0 s = 1)
    (hstat0 : ∀ t, ∑ s, mu0 s * P0 s t = mu0 t)
    (hP0_nonneg : ∀ s t, 0 ≤ P0 s t) (hP0_sum : ∀ s, ∑ t, P0 s t = 1)
    (hP0_init : ∀ s, ε ≤ P0 s init)
    (hmu1_nonneg : ∀ s, 0 ≤ mu1 s)
    (hstat1 : ∀ t, ∑ s, mu1 s * P1 s t = mu1 t)
    (hP1_nonneg : ∀ s t, 0 ≤ P1 s t) (hP1_sum : ∀ s, ∑ t, P1 s t = 1)
    (hP1_init : ∀ s, ε ≤ P1 s init)
    (hP1_le : ∀ s t, P1 s t ≤ lMax * P0 s t)
    (hP0_le : ∀ s t, P0 s t ≤ lMinInv * P1 s t) :
    ∀ s s₀ : Fin S, mu1 s * mu0 s₀ ≤ (lMax * lMinInv) ^ (S - 1) * mu0 s * mu1 s₀ := by
  let R0 : Finset (Fin S) := univ.filter fun s ↦ 0 < mu0 s
  have hR0_pos0 : ∀ s ∈ R0, 0 < mu0 s := fun s hs ↦ (mem_filter.mp hs).2
  have hR0_zero0 : ∀ s ∉ R0, mu0 s = 0 := fun s hs ↦ by
    have hnot : ¬ (0 < mu0 s) := fun h ↦ hs (mem_filter.mpr ⟨mem_univ s, h⟩)
    linarith [hmu0_nonneg s]
  have hR0_zero1 : ∀ s ∉ R0, mu1 s = 0 := fun s hs ↦
    stationary_zero_imp_zero hε hmu0_nonneg hmu0_sum hstat0 hP0_nonneg hP0_init
      hmu1_nonneg hstat1 hP1_nonneg hP1_sum hP1_init hP1_le s (hR0_zero0 s hs)
  have hinit_R0 : init ∈ R0 := mem_filter.mpr ⟨mem_univ init,
    stationary_init_pos hε hmu0_nonneg hmu0_sum hstat0 hP0_init⟩
  let γ : ℝ := lMax * lMinInv
  have hγ_ge_one : 1 ≤ γ := by dsimp [γ]; nlinarith
  intro s s₀
  by_cases hs₀ : s₀ ∈ R0
  · by_cases hs : s ∈ R0
    · let r : Fin S → ℝ := fun t ↦ mu1 t / mu0 t
      have hr_nonneg : ∀ t, 0 ≤ r t := fun t ↦ div_nonneg (hmu1_nonneg t) (hmu0_nonneg t)
      have hmu1_eq : ∀ t ∈ R0, mu1 t = r t * mu0 t := fun t ht ↦
        (div_mul_cancel₀ (mu1 t) (hR0_pos0 t ht).ne').symm
      let A : ℕ → Finset (Fin S) := fun k ↦ R0.filter fun t ↦ r t ≤ γ ^ k * r s₀
      have hA_sub : ∀ k, A k ⊆ R0 := fun k ↦ filter_subset _ R0
      have hs₀_A0 : s₀ ∈ A 0 := by
        simp only [A, mem_filter, hs₀, pow_zero, one_mul, le_rfl, and_self]
      have hA_mono : ∀ k, A k ⊆ A (k + 1) := fun k t ht ↦ by
        rcases mem_filter.mp ht with ⟨htR, hrt⟩
        exact mem_filter.mpr ⟨htR, hrt.trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ hγ_ge_one (Nat.le_succ k)) (hr_nonneg s₀))⟩
      have hA_ne : ∀ k, (A k).Nonempty := fun k ↦ by
        induction k with
        | zero => exact ⟨s₀, hs₀_A0⟩
        | succ k ih => exact ih.mono (hA_mono k)
      have hA_step : ∀ k, (R0 \ A k).Nonempty → (A k).card + 1 ≤ (A (k + 1)).card := by
        intro k hB_ne
        obtain ⟨tStar, htStar_B, htStar_min⟩ := exists_min_image (R0 \ A k) r hB_ne
        have htStar_R0 : tStar ∈ R0 := (mem_sdiff.mp htStar_B).1
        have htStar_not_Ak : tStar ∉ A k := (mem_sdiff.mp htStar_B).2
        let F0 : ℝ := ∑ u ∈ A k, ∑ v ∈ R0 \ A k, mu0 u * P0 u v
        let F1 : ℝ := ∑ u ∈ A k, ∑ v ∈ R0 \ A k, mu1 u * P1 u v
        have hF0_pos : 0 < F0 :=
          stationary_cut_flux_pos hε hmu0_nonneg hP0_nonneg hP0_sum hstat0 hP0_init
            hR0_pos0 hR0_zero0 hinit_R0 (hA_sub k) (hA_ne k) hB_ne
        have hF1_upper : F1 ≤ (γ ^ k * r s₀ * lMax) * F0 := by
          dsimp [F1, F0]
          rw [mul_sum]
          refine sum_le_sum fun u hu ↦ ?_
          rw [mul_sum]
          refine sum_le_sum fun v _ ↦ ?_
          have h1 : mu1 u ≤ (γ ^ k * r s₀) * mu0 u := by
            rw [hmu1_eq u (hA_sub k hu)]
            exact mul_le_mul_of_nonneg_right (mem_filter.mp hu).2 (hmu0_nonneg u)
          calc
            mu1 u * P1 u v ≤ ((γ ^ k * r s₀) * mu0 u) * (lMax * P0 u v) :=
              mul_le_mul h1 (hP1_le u v) (hP1_nonneg u v)
                (mul_nonneg (mul_nonneg (pow_nonneg (by linarith) k) (hr_nonneg s₀))
                  (hmu0_nonneg u))
            _ = (γ ^ k * r s₀ * lMax) * (mu0 u * P0 u v) := by ring
        have hF1_lower : r tStar * F0 ≤ lMinInv * F1 := by
          have hbal0 : F0 = ∑ v ∈ R0 \ A k, ∑ u ∈ A k, mu0 v * P0 v u :=
            stationary_cut_flux_balance hmu0_nonneg hP0_nonneg hP0_sum hstat0 hR0_zero0 (hA_sub k)
          have hbal1 : F1 = ∑ v ∈ R0 \ A k, ∑ u ∈ A k, mu1 v * P1 v u :=
            stationary_cut_flux_balance hmu1_nonneg hP1_nonneg hP1_sum hstat1 hR0_zero1 (hA_sub k)
          rw [hbal0, hbal1, mul_sum, mul_sum]
          refine sum_le_sum fun v hv ↦ ?_
          rw [mul_sum, mul_sum]
          refine sum_le_sum fun u _ ↦ ?_
          have h1 : r tStar * mu0 v ≤ mu1 v := by
            rw [hmu1_eq v (mem_sdiff.mp hv).1]
            exact mul_le_mul_of_nonneg_right (htStar_min v hv) (hmu0_nonneg v)
          calc
            r tStar * (mu0 v * P0 v u) = (r tStar * mu0 v) * P0 v u := by ring
            _ ≤ mu1 v * (lMinInv * P1 v u) :=
              mul_le_mul h1 (hP0_le v u) (hP0_nonneg v u) (hmu1_nonneg v)
            _ = lMinInv * (mu1 v * P1 v u) := by ring
        have h_comb : r tStar * F0 ≤ (γ ^ (k + 1) * r s₀) * F0 := by
          calc
            r tStar * F0 ≤ lMinInv * F1 := hF1_lower
            _ ≤ lMinInv * ((γ ^ k * r s₀ * lMax) * F0) :=
              mul_le_mul_of_nonneg_left hF1_upper (by linarith)
            _ = (γ ^ (k + 1) * r s₀) * F0 := by dsimp [γ]; ring
        have htStar_succ : tStar ∈ A (k + 1) :=
          mem_filter.mpr ⟨htStar_R0, le_of_mul_le_mul_right h_comb hF0_pos⟩
        rw [← card_insert_of_notMem htStar_not_Ak]
        exact card_le_card (insert_subset_iff.mpr ⟨htStar_succ, hA_mono k⟩)
      have hcard_ind : ∀ k, min R0.card (k + 1) ≤ (A k).card := fun k ↦ by
        induction k with
        | zero => exact (min_le_right R0.card 1).trans (card_pos.mpr (hA_ne 0))
        | succ k ih =>
          by_cases hB : (R0 \ A k).Nonempty
          · have := hA_step k hB
            omega
          · rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hB
            have heq : A k = R0 := Subset.antisymm (hA_sub k) hB
            have hle : (A k).card ≤ (A (k + 1)).card := card_le_card (hA_mono k)
            rw [heq] at hle
            exact (min_le_left R0.card (k + 2)).trans hle
      have hS_pos : 0 < S := init.pos
      have hR0_card_le : R0.card ≤ S := (card_le_card (subset_univ R0)).trans (by simp)
      have hR0_card_le_AS : R0.card ≤ (A (S - 1)).card := by
        have h := hcard_ind (S - 1)
        rwa [min_eq_left (by omega)] at h
      have hAS_eq : A (S - 1) = R0 := eq_of_subset_of_card_le (hA_sub (S - 1)) hR0_card_le_AS
      have hs_mem : s ∈ A (S - 1) := hAS_eq.symm ▸ hs
      have h_ratio : r s ≤ γ ^ (S - 1) * r s₀ := (mem_filter.mp hs_mem).2
      have hmu0_s_pos : 0 < mu0 s := hR0_pos0 s hs
      have hmu0_s0_pos : 0 < mu0 s₀ := hR0_pos0 s₀ hs₀
      dsimp [r] at h_ratio
      have h1 : mu1 s ≤ (γ ^ (S - 1) * (mu1 s₀ / mu0 s₀)) * mu0 s :=
        (div_le_iff₀ hmu0_s_pos).mp h_ratio
      have h2 : mu1 s * mu0 s₀ ≤ ((γ ^ (S - 1) * (mu1 s₀ / mu0 s₀)) * mu0 s) * mu0 s₀ :=
        mul_le_mul_of_nonneg_right h1 hmu0_s0_pos.le
      have h3 : ((γ ^ (S - 1) * (mu1 s₀ / mu0 s₀)) * mu0 s) * mu0 s₀ =
          γ ^ (S - 1) * mu0 s * (mu1 s₀ / mu0 s₀ * mu0 s₀) := by ring
      rw [h3, div_mul_cancel₀ _ hmu0_s0_pos.ne'] at h2
      exact h2
    · rw [hR0_zero0 s hs, hR0_zero1 s hs]
      simp
  · rw [hR0_zero0 s₀ hs₀, hR0_zero1 s₀ hs₀]
    simp

private theorem error_bound_of_pairwise_ratio {S : ℕ} {X : Type*} (D : Detector S X)
    {mu0 mu1 : Fin S → ℝ} {γ : ℝ} (hγ : 1 ≤ γ)
    (hmu0_nonneg : ∀ s, 0 ≤ mu0 s) (hmu0_sum : ∑ s, mu0 s = 1)
    (hmu1_nonneg : ∀ s, 0 ≤ mu1 s) (hmu1_sum : ∑ s, mu1 s = 1)
    (hratio : ∀ s s₀ : Fin S, mu1 s * mu0 s₀ ≤ γ ^ (S - 1) * mu0 s * mu1 s₀) :
    1 / (1 + Real.sqrt (γ ^ (S - 1))) ≤
      max (∑ s : Fin S, if D.decide s ≠ 0 then mu0 s else 0)
          (∑ s : Fin S, if D.decide s ≠ 1 then mu1 s else 0) := by
  let E0 : ℝ := ∑ s : Fin S, if D.decide s ≠ 0 then mu0 s else 0
  let E1 : ℝ := ∑ s : Fin S, if D.decide s ≠ 1 then mu1 s else 0
  have h1_sub_E0 : 1 - E0 = ∑ s : Fin S, if D.decide s ≠ 1 then mu0 s else 0 := by
    have h : E0 + ∑ s : Fin S, (if D.decide s ≠ 1 then mu0 s else 0) = 1 := by
      dsimp [E0]; rw [← sum_add_distrib, ← hmu0_sum]
      refine sum_congr rfl fun s _ ↦ ?_
      generalize D.decide s = hd; fin_cases hd <;> simp
    linarith
  have h1_sub_E1 : 1 - E1 = ∑ s : Fin S, if D.decide s ≠ 0 then mu1 s else 0 := by
    have h : E1 + ∑ s : Fin S, (if D.decide s ≠ 0 then mu1 s else 0) = 1 := by
      dsimp [E1]; rw [← sum_add_distrib, ← hmu1_sum]
      refine sum_congr rfl fun s _ ↦ ?_
      generalize D.decide s = hd; fin_cases hd <;> simp
    linarith
  have h_prod_bound : (1 - E1) * (1 - E0) ≤ γ ^ (S - 1) * E0 * E1 := by
    rw [h1_sub_E1, h1_sub_E0]; dsimp [E0, E1]
    rw [mul_assoc, sum_mul, sum_mul, mul_sum]
    refine sum_le_sum fun s _ ↦ ?_
    rw [mul_sum, mul_sum, mul_sum]
    refine sum_le_sum fun s₀ _ ↦ ?_
    split_ifs <;> linarith [hratio s s₀]
  let E : ℝ := max E0 E1
  have hE0_nonneg : 0 ≤ E0 := sum_nonneg fun s _ ↦ by split_ifs; exacts [hmu0_nonneg s, le_rfl]
  have hE1_nonneg : 0 ≤ E1 := sum_nonneg fun s _ ↦ by split_ifs; exacts [hmu1_nonneg s, le_rfl]
  have h1_E0_nonneg : 0 ≤ 1 - E0 := by
    rw [h1_sub_E0]; exact sum_nonneg fun s _ ↦ by split_ifs; exacts [hmu0_nonneg s, le_rfl]
  have h1_E1_nonneg : 0 ≤ 1 - E1 := by
    rw [h1_sub_E1]; exact sum_nonneg fun s _ ↦ by split_ifs; exacts [hmu1_nonneg s, le_rfl]
  have hE_le_one : E ≤ 1 := max_le (by linarith) (by linarith)
  have hE_nonneg : 0 ≤ E := hE0_nonneg.trans (le_max_left E0 E1)
  have h_sq_le : (1 - E) ^ 2 ≤ (Real.sqrt (γ ^ (S - 1)) * E) ^ 2 := by
    have hγ_pow_nonneg : 0 ≤ γ ^ (S - 1) := pow_nonneg (by linarith) (S - 1)
    calc
      (1 - E) ^ 2 = (1 - E) * (1 - E) := sq (1 - E)
      _ ≤ (1 - E1) * (1 - E0) :=
        mul_le_mul (by linarith [le_max_right E0 E1]) (by linarith [le_max_left E0 E1])
          (by linarith) h1_E1_nonneg
      _ ≤ γ ^ (S - 1) * E0 * E1 := h_prod_bound
      _ ≤ γ ^ (S - 1) * E * E := by
        have h1 := mul_le_mul (le_max_left E0 E1) (le_max_right E0 E1) hE1_nonneg hE_nonneg
        nlinarith
      _ = (Real.sqrt (γ ^ (S - 1)) * E) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hγ_pow_nonneg, sq]; ring
  have h_lin : 1 - E ≤ Real.sqrt (γ ^ (S - 1)) * E := by
    have : 0 ≤ Real.sqrt (γ ^ (S - 1)) * E := mul_nonneg (Real.sqrt_nonneg _) hE_nonneg
    nlinarith
  rw [div_le_iff₀ (by linarith [Real.sqrt_nonneg (γ ^ (S - 1))])]; linarith

/-! ### Section 4: Abel-to-Cesàro Comparison and Converse Lower Bounds -/

private theorem abelError_eq_tsum_stepErrorProb {S : ℕ} {X : Type*} [Fintype X]
    (D : Detector S X) {P : Set (X → ℝ)} (hP : P ⊆ probSimplex X) (A : AdvStrategy S X P)
    (hyp : Fin 2) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (∑ s : Fin S, if D.decide s ≠ hyp then abelStateProb D A ε s else 0) =
      ε * ∑' k : ℕ, (1 - ε) ^ k * stepErrorProb D A hyp k := by
  unfold abelStateProb
  simp only [stepErrorProb_def]
  have h_ite : (∑ s : Fin S, if D.decide s ≠ hyp then
        ε * ∑' k : ℕ, (1 - ε) ^ k * stateProb D A k s else 0) =
      ε * ∑ s : Fin S, ∑' k : ℕ,
        (1 - ε) ^ k * (if D.decide s ≠ hyp then stateProb D A k s else 0) := by
    rw [mul_sum]
    refine sum_congr rfl fun s _ ↦ ?_
    by_cases h : D.decide s = hyp <;> simp [h]
  rw [h_ite]; congr 1
  rw [← Summable.tsum_finsetSum]
  · congr 1; ext k; rw [mul_sum]
  · intro s _
    by_cases h : D.decide s = hyp <;> simp [h, summable_abelStateProb_term D hP A hε0 hε1 s]

private theorem abelError_le_of_eventually_cesaro_le {S : ℕ} {X : Type*} [Fintype X]
    (D : Detector S X) {P : Set (X → ℝ)} (hP : P ⊆ probSimplex X) (A : AdvStrategy S X P)
    (hyp : Fin 2) {M : ℝ} (hM : 0 ≤ M) {N₀ : ℕ}
    (hces : ∀ n ≥ N₀, cesaroErrorProb D A hyp n ≤ M)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (∑ s : Fin S, if D.decide s ≠ hyp then abelStateProb D A ε s else 0) ≤
      M + ε * ((N₀ : ℝ) + 1) := by
  rw [abelError_eq_tsum_stepErrorProb D hP A hyp hε0 hε1]
  let a : ℕ → ℝ := fun k ↦ stepErrorProb D A hyp k
  let S_part : ℕ → ℝ := fun n ↦ ∑ i ∈ Icc 1 n, a i
  let r : ℝ := 1 - ε
  have hr0 : 0 < r := by dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hr_norm : ‖r‖ < 1 := by rw [Real.norm_of_nonneg hr0.le]; exact hr1
  have ha_nonneg : ∀ k, 0 ≤ a k := fun k ↦ stepErrorProb_nonneg D hP A hyp k
  have ha_le_one : ∀ k, a k ≤ 1 := fun k ↦ stepErrorProb_le_one D hP A hyp k
  have hS_zero : S_part 0 = 0 := by dsimp [S_part]; simp
  have hS_succ : ∀ k : ℕ, S_part (k + 1) = S_part k + a (k + 1) := fun k ↦ by
    dsimp [S_part]
    have hIcc : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
      ext i; simp only [mem_Icc, mem_insert]; omega
    rw [hIcc, sum_insert (by simp), add_comm]
  have hS_nonneg : ∀ n, 0 ≤ S_part n := fun n ↦ sum_nonneg fun i _ ↦ ha_nonneg i
  have hS_le_nat : ∀ n, S_part n ≤ (n : ℝ) := fun n ↦
    (sum_le_sum fun i _ ↦ ha_le_one i).trans (by simp)
  have hS_bound : ∀ n : ℕ, S_part n ≤ M * (n : ℝ) + (N₀ : ℝ) := fun n ↦ by
    by_cases hn0 : n = 0
    · subst hn0; rw [hS_zero]; positivity
    · by_cases hn : N₀ ≤ n
      · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
        have h_eq : S_part n = (n : ℝ) * cesaroErrorProb D A hyp n := by
          rw [cesaroErrorProb_def]; dsimp [S_part, a]
          rw [← mul_assoc, mul_one_div_cancel hn_ne, one_mul]
        calc
          S_part n = (n : ℝ) * cesaroErrorProb D A hyp n := h_eq
          _ ≤ (n : ℝ) * M := mul_le_mul_of_nonneg_left (hces n hn) (Nat.cast_nonneg n)
          _ ≤ M * (n : ℝ) + (N₀ : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) N₀]
      · have hle : (n : ℝ) ≤ (N₀ : ℝ) := Nat.cast_le.mpr (by omega)
        linarith [hS_le_nat n, mul_nonneg hM (Nat.cast_nonneg (α := ℝ) n)]
  have hsum_geom : Summable fun k : ℕ ↦ r ^ k := summable_geometric_of_lt_one hr0.le hr1
  have hsum_nat_geom : Summable fun k : ℕ ↦ (k : ℝ) * r ^ k :=
    (hasSum_coe_mul_geometric_of_norm_lt_one hr_norm).summable
  have hsum_S : Summable fun k : ℕ ↦ r ^ k * S_part k := by
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (pow_nonneg hr0.le k) (hS_nonneg k)) (fun k ↦ ?_) hsum_nat_geom
    calc
      r ^ k * S_part k ≤ r ^ k * (k : ℝ) :=
        mul_le_mul_of_nonneg_left (hS_le_nat k) (pow_nonneg hr0.le k)
      _ = (k : ℝ) * r ^ k := mul_comm _ _
  have hsum_a' : Summable fun k : ℕ ↦ r ^ k * a k :=
    Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (pow_nonneg hr0.le k) (ha_nonneg k))
      (fun k ↦ mul_le_of_le_one_right (pow_nonneg hr0.le k) (ha_le_one k)) hsum_geom
  have h_shift_S : (∑' k : ℕ, r ^ (k + 1) * S_part (k + 1)) = ∑' k : ℕ, r ^ k * S_part k := by
    have h := hsum_S.tsum_eq_zero_add
    rw [hS_zero, mul_zero, zero_add] at h; exact h.symm
  have h_tsum_a : (∑' k : ℕ, r ^ k * a k) = a 0 + ε * ∑' k : ℕ, r ^ k * S_part k := by
    rw [hsum_a'.tsum_eq_zero_add, pow_zero, one_mul]; congr 1
    have h_diff : (fun k : ℕ ↦ r ^ (k + 1) * a (k + 1)) =
        fun k : ℕ ↦ r ^ (k + 1) * S_part (k + 1) - r * (r ^ k * S_part k) := by
      ext k; rw [hS_succ k, pow_succ']; ring
    have hsum_S_succ : Summable fun k : ℕ ↦ r ^ (k + 1) * S_part (k + 1) :=
      (summable_nat_add_iff 1).mpr hsum_S
    rw [h_diff, hsum_S_succ.tsum_sub (hsum_S.mul_left r), tsum_mul_left, h_shift_S]
    dsimp [r]; ring
  have h_tsum_S_le : (∑' k : ℕ, r ^ k * S_part k) ≤
      M * (r / ε ^ 2) + (N₀ : ℝ) * (1 / ε) := by
    have h_major : Summable fun k : ℕ ↦ M * ((k : ℝ) * r ^ k) + (N₀ : ℝ) * r ^ k :=
      (hsum_nat_geom.mul_left M).add (hsum_geom.mul_left (N₀ : ℝ))
    calc
      (∑' k : ℕ, r ^ k * S_part k)
        ≤ ∑' k : ℕ, (M * ((k : ℝ) * r ^ k) + (N₀ : ℝ) * r ^ k) := by
          refine hsum_S.tsum_le_tsum (fun k ↦ ?_) h_major
          calc
            r ^ k * S_part k ≤ r ^ k * (M * (k : ℝ) + (N₀ : ℝ)) :=
              mul_le_mul_of_nonneg_left (hS_bound k) (pow_nonneg hr0.le k)
            _ = M * ((k : ℝ) * r ^ k) + (N₀ : ℝ) * r ^ k := by ring
      _ = M * (∑' k : ℕ, (k : ℝ) * r ^ k) + (N₀ : ℝ) * (∑' k : ℕ, r ^ k) := by
        rw [(hsum_nat_geom.mul_left M).tsum_add (hsum_geom.mul_left (N₀ : ℝ)),
          tsum_mul_left, tsum_mul_left]
      _ = M * (r / ε ^ 2) + (N₀ : ℝ) * (1 / ε) := by
        have h1 : 1 - r = ε := by dsimp [r]; ring
        rw [tsum_coe_mul_geometric_of_norm_lt_one hr_norm,
          tsum_geometric_of_lt_one hr0.le hr1, h1, inv_eq_one_div]
  have hε_ne : ε ≠ 0 := hε0.ne'
  have h_alg : ε * 1 + ε ^ 2 * (M * (r / ε ^ 2) + (N₀ : ℝ) * (1 / ε)) =
      M * (1 - ε) + ε * ((N₀ : ℝ) + 1) := by dsimp [r]; field_simp; ring
  calc
    ε * ∑' k : ℕ, r ^ k * a k
      = ε * a 0 + ε ^ 2 * ∑' k : ℕ, r ^ k * S_part k := by rw [h_tsum_a]; ring
    _ ≤ ε * 1 + ε ^ 2 * (M * (r / ε ^ 2) + (N₀ : ℝ) * (1 / ε)) :=
      add_le_add (mul_le_mul_of_nonneg_left (ha_le_one 0) hε0.le)
        (mul_le_mul_of_nonneg_left h_tsum_S_le (sq_nonneg ε))
    _ = M * (1 - ε) + ε * ((N₀ : ℝ) + 1) := h_alg
    _ ≤ M + ε * ((N₀ : ℝ) + 1) := by nlinarith

private theorem asymptoticErrorProb_constAdvStrategy_congr {S : ℕ} {X : Type*} [Fintype X]
    (D : Detector S X) {P0 P1 Q0 Q1 : Set (X → ℝ)} {p q : X → ℝ}
    (hpP : p ∈ P0) (hqP : q ∈ P1) (hpQ : p ∈ Q0) (hqQ : q ∈ Q1) :
    asymptoticErrorProb D (constAdvStrategy S p hpP) (constAdvStrategy S q hqP) =
      asymptoticErrorProb D (constAdvStrategy S p hpQ) (constAdvStrategy S q hqQ) := by
  have h_traj : ∀ {R0 R1 : Set (X → ℝ)} {r : X → ℝ} (hr0 : r ∈ R0) (hr1 : r ∈ R1)
      (n : ℕ) (h : History S X n),
      trajectoryProb D (constAdvStrategy S r hr0) n h =
        trajectoryProb D (constAdvStrategy S r hr1) n h := by
    intro R0 R1 r hr0 hr1 n
    induction n with
    | zero => intro h; simp [trajectoryProb_zero]
    | succ n ih => intro h; simp [trajectoryProb_succ, ih (historyInit h)]
  have h_ces0 : cesaroErrorProb D (constAdvStrategy S p hpP) 0 =
      cesaroErrorProb D (constAdvStrategy S p hpQ) 0 := by
    ext n; simp [cesaroErrorProb_def, stepErrorProb_def, stateProb_def, h_traj hpP hpQ]
  have h_ces1 : cesaroErrorProb D (constAdvStrategy S q hqP) 1 =
      cesaroErrorProb D (constAdvStrategy S q hqQ) 1 := by
    ext n; simp [cesaroErrorProb_def, stepErrorProb_def, stateProb_def, h_traj hqP hqQ]
  simp [asymptoticErrorProb_def, branchAsymptoticError_def, h_ces0, h_ces1]

private theorem one_le_asymptoticErrorProb_of_S_eq_one {X : Type*} [Fintype X]
    (D : Detector 1 X) {P0 P1 : Set (X → ℝ)} (hP0 : P0 ⊆ probSimplex X)
    (hP1 : P1 ⊆ probSimplex X) (A0 : AdvStrategy 1 X P0) (A1 : AdvStrategy 1 X P1) :
    1 ≤ asymptoticErrorProb D A0 A1 := by
  have hall_eq : ∀ s : Fin 1, s = D.init := fun s ↦ Fin.ext (by omega)
  have h_branch_one : ∀ {P : Set (X → ℝ)} (hP : P ⊆ probSimplex X) (A : AdvStrategy 1 X P)
      (hyp : Fin 2), D.decide D.init ≠ hyp → 1 ≤ branchAsymptoticError D A hyp := by
    intro P hP A hyp hne
    refine le_branchAsymptoticError_of_eventually_le D hP A hyp ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hstep : ∀ i : ℕ, stepErrorProb D A hyp i = 1 := fun i ↦ by
      rw [stepErrorProb_def, ← sum_stateProb_eq_one D hP A i]
      exact sum_congr rfl fun s _ ↦ by simp [hall_eq s, hne]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [cesaroErrorProb_def]
    simp only [hstep, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one,
      one_div_mul_cancel hn_ne, le_rfl]
  rw [asymptoticErrorProb_def]
  by_cases hd0 : D.decide D.init = 0
  · have h1 : D.decide D.init ≠ 1 := by rw [hd0]; decide
    exact (h_branch_one hP1 A1 1 h1).trans (le_max_right _ _)
  · exact (h_branch_one hP0 A0 0 hd0).trans (le_max_left _ _)

private theorem hellmanCover_converse_detector_of_ne_top {S : ℕ} {X : Type*} [Fintype X]
    (D : Detector S X) {p q : X → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    (hfin : gammaHC p q ≠ ⊤) :
    1 / (1 + Real.sqrt ((gammaHC p q).toReal ^ (S - 1))) ≤
      asymptoticErrorProb D (constAdvStrategy S p (Set.mem_singleton p))
        (constAdvStrategy S q (Set.mem_singleton q)) := by
  let A0 : AdvStrategy S X {p} := constAdvStrategy S p (Set.mem_singleton p)
  let A1 : AdvStrategy S X {q} := constAdvStrategy S q (Set.mem_singleton q)
  have hP0_sub : ({p} : Set (X → ℝ)) ⊆ probSimplex X := Set.singleton_subset_iff.mpr hp
  have hP1_sub : ({q} : Set (X → ℝ)) ⊆ probSimplex X := Set.singleton_subset_iff.mpr hq
  obtain ⟨l₁, l₂, hl₁, hl₂, hprod, hpq, hqp⟩ :=
    finite_likelihood_bounds_of_gammaHC_ne_top hp hq hfin
  have hγ_ge1 : 1 ≤ l₁ * l₂ := by nlinarith
  by_contra h_lt
  push Not at h_lt
  let B : ℝ := 1 / (1 + Real.sqrt ((gammaHC p q).toReal ^ (S - 1)))
  let Pe : ℝ := asymptoticErrorProb D A0 A1
  let δ : ℝ := B - Pe
  have hδ_pos : 0 < δ := sub_pos.mpr h_lt
  let M : ℝ := Pe + δ / 2
  have hPe_nonneg : 0 ≤ Pe := asymptoticErrorProb_nonneg D hP0_sub A0 A1
  have hM_nonneg : 0 ≤ M := by dsimp [M]; linarith
  have hPe_def : Pe = max (branchAsymptoticError D A0 0) (branchAsymptoticError D A1 1) :=
    asymptoticErrorProb_def D A0 A1
  have h0_lt_M : Filter.limsup (fun n : ℕ ↦ cesaroErrorProb D A0 0 n) atTop < M := by
    rw [← branchAsymptoticError_def]; dsimp [M]
    linarith [hPe_def, le_max_left (branchAsymptoticError D A0 0) (branchAsymptoticError D A1 1)]
  have h1_lt_M : Filter.limsup (fun n : ℕ ↦ cesaroErrorProb D A1 1 n) atTop < M := by
    rw [← branchAsymptoticError_def]; dsimp [M]
    linarith [hPe_def, le_max_right (branchAsymptoticError D A0 0) (branchAsymptoticError D A1 1)]
  have hev0 := eventually_lt_of_limsup_lt h0_lt_M (isBoundedUnder_le_cesaroErrorProb D hP0_sub A0 0)
  have hev1 := eventually_lt_of_limsup_lt h1_lt_M (isBoundedUnder_le_cesaroErrorProb D hP1_sub A1 1)
  rcases Filter.eventually_atTop.mp hev0 with ⟨N₀, hN₀⟩
  rcases Filter.eventually_atTop.mp hev1 with ⟨N₁, hN₁⟩
  let Nmax : ℝ := max (N₀ : ℝ) (N₁ : ℝ) + 1
  have hNmax_pos : 0 < Nmax := by
    dsimp [Nmax]; linarith [le_trans (Nat.cast_nonneg (α := ℝ) N₀) (le_max_left (N₀ : ℝ) (N₁ : ℝ))]
  let ε : ℝ := min (1 / 2) (δ / (4 * Nmax))
  have hε0 : 0 < ε := lt_min (by norm_num) (div_pos hδ_pos (by linarith))
  have hε1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have h_abel_lower :
      B ≤ max (∑ s : Fin S, if D.decide s ≠ 0 then abelStateProb D A0 ε s else 0)
              (∑ s : Fin S, if D.decide s ≠ 1 then abelStateProb D A1 ε s else 0) := by
    have hratio := stationary_pairwise_ratio_bound (init := D.init) (ε := ε)
      (lMax := l₁) (lMinInv := l₂) hε0 hl₁ hl₂
      (fun s ↦ abelStateProb_nonneg D hP0_sub A0 hε0 hε1 s)
      (sum_abelStateProb_eq_one D hP0_sub A0 hε0 hε1)
      (fun t ↦ abelStateProb_stationary D hP0_sub p (Set.mem_singleton p) hε0 hε1 t)
      (fun s t ↦ pertTransMat_nonneg D hp hε0 hε1 s t)
      (fun s ↦ sum_pertTransMat_eq_one D hp ε s)
      (fun s ↦ eps_le_pertTransMat_init D hp hε1 s)
      (fun s ↦ abelStateProb_nonneg D hP1_sub A1 hε0 hε1 s)
      (fun t ↦ abelStateProb_stationary D hP1_sub q (Set.mem_singleton q) hε0 hε1 t)
      (fun s t ↦ pertTransMat_nonneg D hq hε0 hε1 s t)
      (fun s ↦ sum_pertTransMat_eq_one D hq ε s)
      (fun s ↦ eps_le_pertTransMat_init D hq hε1 s)
      (fun s t ↦ pertTransMat_le_mul D hl₁ hpq hε0 hε1 s t)
      (fun s t ↦ pertTransMat_le_mul D hl₂ hqp hε0 hε1 s t)
    dsimp [B]; rw [hprod]
    exact error_bound_of_pairwise_ratio D hγ_ge1
      (fun s ↦ abelStateProb_nonneg D hP0_sub A0 hε0 hε1 s)
      (sum_abelStateProb_eq_one D hP0_sub A0 hε0 hε1)
      (fun s ↦ abelStateProb_nonneg D hP1_sub A1 hε0 hε1 s)
      (sum_abelStateProb_eq_one D hP1_sub A1 hε0 hε1) hratio
  have hN0_le : (N₀ : ℝ) + 1 ≤ Nmax := by dsimp [Nmax]; linarith [le_max_left (N₀ : ℝ) (N₁ : ℝ)]
  have hN1_le : (N₁ : ℝ) + 1 ≤ Nmax := by dsimp [Nmax]; linarith [le_max_right (N₀ : ℝ) (N₁ : ℝ)]
  have h_abel0_upper :
      (∑ s : Fin S, if D.decide s ≠ 0 then abelStateProb D A0 ε s else 0) ≤ M + δ / 4 := by
    have h1 := abelError_le_of_eventually_cesaro_le D hP0_sub A0 0 hM_nonneg
      (fun n hn ↦ (hN₀ n hn).le) hε0 hε1
    have h2 : ε * ((N₀ : ℝ) + 1) ≤ δ / 4 := by
      calc
        ε * ((N₀ : ℝ) + 1) ≤ (δ / (4 * Nmax)) * Nmax :=
          mul_le_mul (min_le_right _ _) hN0_le (by positivity) (div_pos hδ_pos (by linarith)).le
        _ = δ / 4 := by field_simp
    linarith
  have h_abel1_upper :
      (∑ s : Fin S, if D.decide s ≠ 1 then abelStateProb D A1 ε s else 0) ≤ M + δ / 4 := by
    have h1 := abelError_le_of_eventually_cesaro_le D hP1_sub A1 1 hM_nonneg
      (fun n hn ↦ (hN₁ n hn).le) hε0 hε1
    have h2 : ε * ((N₁ : ℝ) + 1) ≤ δ / 4 := by
      calc
        ε * ((N₁ : ℝ) + 1) ≤ (δ / (4 * Nmax)) * Nmax :=
          mul_le_mul (min_le_right _ _) hN1_le (by positivity) (div_pos hδ_pos (by linarith)).le
        _ = δ / 4 := by field_simp
    linarith
  have h_max_upper := max_le h_abel0_upper h_abel1_upper
  dsimp [M, δ] at h_max_upper; linarith

/-- Simple-vs-simple Hellman-Cover converse lower bound for any `S`-state FSM detector `D` against
stationary memoryless strategies `(p, q)` for arbitrary probability distributions `p, q ∈ Δ(X)`. -/
theorem hellmanCover_converse_detector {S : ℕ} {X : Type*} [Fintype X]
    (D : Detector S X) {P0 P1 : Set (X → ℝ)} {p q : X → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) (hp_mem : p ∈ P0) (hq_mem : q ∈ P1) :
    ((1 + (gammaHC p q) ^ (((S - 1 : ℕ) : ℝ) / 2))⁻¹).toReal ≤
      asymptoticErrorProb D (constAdvStrategy S p hp_mem) (constAdvStrategy S q hq_mem) := by
  let A0 : AdvStrategy S X {p} := constAdvStrategy S p (Set.mem_singleton p)
  let A1 : AdvStrategy S X {q} := constAdvStrategy S q (Set.mem_singleton q)
  have hP0_sub : ({p} : Set (X → ℝ)) ⊆ probSimplex X := Set.singleton_subset_iff.mpr hp
  have hP1_sub : ({q} : Set (X → ℝ)) ⊆ probSimplex X := Set.singleton_subset_iff.mpr hq
  rw [asymptoticErrorProb_constAdvStrategy_congr D hp_mem hq_mem
    (Set.mem_singleton p) (Set.mem_singleton q)]
  have hS_pos : 0 < S := D.pos
  by_cases hS1 : S = 1
  · subst hS1
    have h_inv_le_one : (1 + (gammaHC p q) ^ (((1 - 1 : ℕ) : ℝ) / 2))⁻¹ ≤ 1 :=
      ENNReal.inv_le_one.mpr le_self_add
    have h_lhs_le_one :
        ((1 + (gammaHC p q) ^ (((1 - 1 : ℕ) : ℝ) / 2))⁻¹).toReal ≤ 1 :=
      ENNReal.toReal_one ▸ ENNReal.toReal_mono ENNReal.one_ne_top h_inv_le_one
    exact h_lhs_le_one.trans (one_le_asymptoticErrorProb_of_S_eq_one D hP0_sub hP1_sub A0 A1)
  · have hS2 : 2 ≤ S := by omega
    by_cases htop : gammaHC p q = ⊤
    · have hexp_pos : 0 < ((S - 1 : ℕ) : ℝ) / 2 := by
        have hsub_pos : (0 : ℝ) < ((S - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        linarith
      rw [htop, ENNReal.top_rpow_of_pos hexp_pos, add_top, ENNReal.inv_top, ENNReal.toReal_zero]
      exact asymptoticErrorProb_nonneg D hP0_sub A0 A1
    · rw [inv_one_add_rpow_toReal_eq_sqrt htop S]
      exact hellmanCover_converse_detector_of_ne_top D hp hq htop

/-- Finite-`γ_HC` real companion to `hellmanCover_converse_detector`. -/
theorem hellmanCover_converse_detector_real {S : ℕ} {X : Type*} [Fintype X]
    (D : Detector S X) {P0 P1 : Set (X → ℝ)} {p q : X → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) (hp_mem : p ∈ P0) (hq_mem : q ∈ P1)
    (hfin : gammaHC p q ≠ ⊤) :
    1 / (1 + Real.sqrt ((gammaHC p q).toReal ^ (S - 1))) ≤
      asymptoticErrorProb D (constAdvStrategy S p hp_mem) (constAdvStrategy S q hq_mem) := by
  rw [← inv_one_add_rpow_toReal_eq_sqrt hfin S]
  exact hellmanCover_converse_detector D hp hq hp_mem hq_mem

/-- Lower bound on the worst-case adversarial risk `detectorRisk D P0 P1` of a fixed detector `D`
induced by any distribution pair `(p, q) ∈ P₀ × P₁`. -/
theorem hellmanCover_converse_detectorRisk {S : ℕ} {X : Type*} [Fintype X]
    (D : Detector S X) {P0 P1 : Set (X → ℝ)}
    (hP0 : P0 ⊆ probSimplex X) (hP1 : P1 ⊆ probSimplex X)
    {p q : X → ℝ} (hp : p ∈ P0) (hq : q ∈ P1) :
    ((1 + (gammaHC p q) ^ (((S - 1 : ℕ) : ℝ) / 2))⁻¹).toReal ≤ detectorRisk D P0 P1 :=
  (hellmanCover_converse_detector D (hP0 hp) (hP1 hq) hp hq).trans
    (le_detectorRisk D hP0 hP1 (constAdvStrategy S p hp) (constAdvStrategy S q hq))

/-- Worst-case pair Hellman-Cover converse lower bound on the asymptotic minimax risk
`minimaxRisk P0 P1 S` for arbitrary hypothesis sets `P₀, P₁ ⊆ Δ(X)`. -/
theorem hellmanCover_converse_minimaxRisk {X : Type*} [Fintype X]
    {P0 P1 : Set (X → ℝ)} (hP0 : IsHypothesisSet P0) (hP1 : IsHypothesisSet P1)
    {S : ℕ} (hS : 0 < S) :
    ((1 + (gammaBar P0 P1) ^ (((S - 1 : ℕ) : ℝ) / 2))⁻¹).toReal ≤ minimaxRisk P0 P1 S := by
  by_cases hS1 : S = 1
  · subst hS1
    rcases hP0.nonempty with ⟨p, hp⟩
    rcases hP1.nonempty with ⟨q, hq⟩
    refine le_minimaxRisk hS fun D ↦ ?_
    have hexp0 : (((1 - 1 : ℕ) : ℝ) / 2) = 0 := by norm_num
    have h_eq : ((1 + (gammaBar P0 P1) ^ (((1 - 1 : ℕ) : ℝ) / 2))⁻¹).toReal =
        ((1 + (gammaHC p q) ^ (((1 - 1 : ℕ) : ℝ) / 2))⁻¹).toReal := by
      rw [hexp0, ENNReal.rpow_zero, ENNReal.rpow_zero]
    rw [h_eq]
    exact hellmanCover_converse_detectorRisk D hP0.subset_probSimplex hP1.subset_probSimplex hp hq
  · have hS2 : 2 ≤ S := by omega
    let r : ℝ := ((S - 1 : ℕ) : ℝ) / 2
    have hr_pos : 0 < r := by
      dsimp [r]
      have hsub_pos : (0 : ℝ) < ((S - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      linarith
    by_cases htop : gammaBar P0 P1 = ⊤
    · change ((1 + (gammaBar P0 P1) ^ r)⁻¹).toReal ≤ minimaxRisk P0 P1 S
      rw [htop, ENNReal.top_rpow_of_pos hr_pos, add_top, ENNReal.inv_top, ENNReal.toReal_zero]
      exact minimaxRisk_nonneg hP0.nonempty hP1.nonempty hP0.subset_probSimplex
        hP1.subset_probSimplex hS
    · change ((1 + (gammaBar P0 P1) ^ r)⁻¹).toReal ≤ minimaxRisk P0 P1 S
      rw [inv_one_add_rpow_toReal_eq_rpow htop hr_pos.le]
      let g₀ : ℝ := (gammaBar P0 P1).toReal
      have hg₀_ge1 : 1 ≤ g₀ := ENNReal.toReal_one ▸ ENNReal.toReal_mono htop
        (one_le_gammaBar hP0.subset_probSimplex hP1.subset_probSimplex)
      refine le_minimaxRisk hS fun D ↦ ?_
      let f : ℝ → ℝ := fun t ↦ 1 / (1 + t ^ r)
      have h_above : ∀ t : ℝ, g₀ < t → f t ≤ detectorRisk D P0 P1 := by
        intro t ht
        have ht_pos : 0 < t := by linarith
        have hbar_lt : gammaBar P0 P1 < ENNReal.ofReal t := by
          rw [← ENNReal.ofReal_toReal htop]
          exact (ENNReal.ofReal_lt_ofReal_iff ht_pos).mpr ht
        rw [gammaBar_def, iInf_lt_iff] at hbar_lt
        rcases hbar_lt with ⟨p, hbar_lt⟩
        rw [iInf_lt_iff] at hbar_lt
        rcases hbar_lt with ⟨hp, hq_lt⟩
        rw [iInf_lt_iff] at hq_lt
        rcases hq_lt with ⟨q, hq_lt⟩
        rw [iInf_lt_iff] at hq_lt
        rcases hq_lt with ⟨hq, hpq_lt⟩
        have hpq_ne_top : gammaHC p q ≠ ⊤ := (hpq_lt.trans_le le_top).ne_top
        have hpq_toReal_le : (gammaHC p q).toReal ≤ t :=
          ENNReal.toReal_le_of_le_ofReal ht_pos.le hpq_lt.le
        have hrpow_le : (gammaHC p q).toReal ^ r ≤ t ^ r :=
          Real.rpow_le_rpow ENNReal.toReal_nonneg hpq_toReal_le hr_pos.le
        have hden_pos : 0 < 1 + (gammaHC p q).toReal ^ r := by
          linarith [Real.rpow_nonneg (x := (gammaHC p q).toReal) ENNReal.toReal_nonneg r]
        have hf_le : f t ≤ 1 / (1 + (gammaHC p q).toReal ^ r) :=
          one_div_le_one_div_of_le hden_pos (by linarith)
        rw [← inv_one_add_rpow_toReal_eq_rpow hpq_ne_top hr_pos.le] at hf_le
        exact hf_le.trans
          (hellmanCover_converse_detectorRisk D hP0.subset_probSimplex hP1.subset_probSimplex hp hq)
      have hcont : ContinuousAt f g₀ :=
        continuousAt_const.div
          (continuousAt_const.add (Real.continuousAt_rpow_const g₀ r (Or.inl (by linarith))))
          (by linarith [Real.rpow_nonneg (by linarith : 0 ≤ g₀) r])
      by_contra h_lt; push Not at h_lt
      let η : ℝ := f g₀ - detectorRisk D P0 P1
      obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuousAt_iff.mp hcont η (sub_pos.mpr h_lt)
      let t : ℝ := g₀ + δ / 2
      have hdist : dist t g₀ < δ := by
        dsimp [t]; rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]; linarith
      have hf_dist := hδ_ball hdist
      rw [Real.dist_eq] at hf_dist
      have hf_gt : detectorRisk D P0 P1 < f t := by
        have h1 := (abs_lt.mp hf_dist).1; dsimp [η] at h1; linarith
      exact not_le_of_gt hf_gt (h_above t (by dsimp [t]; linarith))

/-- Finite-`γ̄` real companion to `hellmanCover_converse_minimaxRisk`. -/
theorem hellmanCover_converse_minimaxRisk_real {X : Type*} [Fintype X]
    {P0 P1 : Set (X → ℝ)} (hP0 : IsHypothesisSet P0) (hP1 : IsHypothesisSet P1)
    {S : ℕ} (hS : 0 < S) (hfin : gammaBar P0 P1 ≠ ⊤) :
    1 / (1 + (gammaBar P0 P1).toReal ^ (((S - 1 : ℕ) : ℝ) / 2)) ≤ minimaxRisk P0 P1 S := by
  rw [← inv_one_add_rpow_toReal_eq_rpow hfin (by positivity)]
  exact hellmanCover_converse_minimaxRisk hP0 hP1 hS

end Papers.arxiv_2605_12063

end

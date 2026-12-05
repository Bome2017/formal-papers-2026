module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mashkoor Ali, "Gelation and Positivity of
   Solutions to the Discrete Oort--Hulst--Safronov Coagulation Equation", arXiv:2607.26167,
   https://arxiv.org/abs/2607.26167. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2607_26167.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Positivity of Solutions to the Discrete OHS Equation

This module formalizes the variation-of-constants representation and half-line positivity
characterization for solutions to the discrete Oort--Hulst--Safronov (OHS) coagulation system
under a strictly positive kernel $\Lambda_{i,j} > 0$:
$$
  \mathcal{J}(t) := \{ i \in \mathbb{N}_+ : \omega_i(t) > 0 \}
  = \{ i \in \mathbb{N}_+ : i \ge p^* \},
  \qquad p^* := \min \{ i \in \mathbb{N}_+ : \omega_i^{\mathrm{in}} > 0 \},
$$
valid for every positive time $t > 0$.

## Main declarations

* `Papers.arxiv_2607_26167.StrictlyPositiveKernel`: strict positivity $\Lambda_{i,j} > 0$
  for all $i, j \in \mathbb{N}_+$.
* `Papers.arxiv_2607_26167.positivitySet`, `Papers.arxiv_2607_26167.initialSupport`,
  `Papers.arxiv_2607_26167.minInitialClusterSize`: the active cluster support $\mathcal{J}(t)$,
  initial support $P$, and minimal initial cluster size $p^* = \min P$.
* `Papers.arxiv_2607_26167.totalLossRate`, `Papers.arxiv_2607_26167.gainRate`,
  `Papers.arxiv_2607_26167.integratingFactor`,
  `Papers.arxiv_2607_26167.variation_of_constants`: first-order linear ODE decomposition
  $\dot{\omega}_i(t) = R_i(t) - \varphi_i(t)\,\omega_i(t)$ and the variation-of-constants
  identity $\omega_i(t)\,E_i(t) = \omega_i^{\mathrm{in}} + \int_0^t E_i(s)\,R_i(s)\,ds$.
* `Papers.arxiv_2607_26167.gainRate_pos_iff`: sequential production equivalence
  $R_i(t) > 0 \iff \omega_{i-1}(t) > 0$ for $i > 1$.
* `Papers.arxiv_2607_26167.positivitySet_mono`,
  `Papers.arxiv_2607_26167.eq_zero_of_lt_minInitialClusterSize`,
  `Papers.arxiv_2607_26167.pos_of_ge_minInitialClusterSize`,
  `Papers.arxiv_2607_26167.positivitySet_eq_Ici`,
  `Papers.arxiv_2607_26167.positivitySet_infinite`: monotonicity of positivity in time,
  vanishing below $p^*$, propagation to all $i \ge p^*$ for $t > 0$, and the half-line
  characterization $\mathcal{J}(t) = [p^*, \infty)$.

## Source correspondence

* `MA-DOHS-25JUL26.tex` (`arXiv:2607.26167`):
  * Section 5:
    * Equation `\label{eq:pos-kernel}`: `StrictlyPositiveKernel`.
    * Definitions of $\mathcal{J}(t)$, $P$, $p^*$: `positivitySet`, `initialSupport`,
      `minInitialClusterSize`.
    * Equations `\label{eq:phi-R}` and `\label{eq:variation}`: `totalLossRate`, `gainRate`,
      `integratingFactor`, `variation_of_constants`.
    * Equivalence `\label{eq:Ri-equiv}`: `gainRate_pos_iff`.
    * Lemma 5.1: `positivitySet_mono`.
    * Lemma 5.2: `eq_zero_of_lt_minInitialClusterSize`.
    * Lemma 5.3: `pos_of_ge_minInitialClusterSize`.
    * Theorem 5.4: `positivitySet_eq_Ici`, `positivitySet_infinite`.

## Formalization Notes

* Section 5 (`\label{eq:variation}`, lines 1192–1194): the source states that
  $E_i(t) = \exp(\int_0^t \varphi_i(s)\,ds) < \infty$ follows from Definition 2.1, overlooking that
  Definition 2.1 only assumes local integrability of $\omega_i(s)\,\varphi_i(s)$, which vanishes
  identically whenever $\omega_i(s) = 0$. `not_summable_totalLossRate_of_def21` constructs a
  solution satisfying all analytical requirements of Definition 2.1 for which the series defining
  $\varphi_1(t)$ diverges for all $t \ge 0$, and `variation_of_constants`, `positivitySet_mono`,
  `pos_of_ge_minInitialClusterSize`, `positivitySet_eq_Ici`, and `positivitySet_infinite` include
  the required local integrability hypothesis on `totalLossRate`. See
  `README.md#formalization-notes` §3.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2607_26167

/-! ### Strictly Positive Kernels and Positivity Sets -/

/-- A coagulation kernel $\Lambda : \mathbb{N}_+ \to \mathbb{N}_+ \to \mathbb{R}$ is strictly
positive if $\Lambda_{i,j} > 0$ for all $i, j \in \mathbb{N}_+$. -/
def StrictlyPositiveKernel (Λ : ℕ+ → ℕ+ → ℝ) : Prop :=
  ∀ i j : ℕ+, 0 < Λ i j

/-- Definitional unfolding of `StrictlyPositiveKernel`. -/
lemma strictlyPositiveKernel_def (Λ : ℕ+ → ℕ+ → ℝ) :
    StrictlyPositiveKernel Λ ↔ ∀ i j : ℕ+, 0 < Λ i j := Iff.rfl

@[simp]
lemma strictlyPositiveKernel_iff (Λ : ℕ+ → ℕ+ → ℝ) :
    StrictlyPositiveKernel Λ ↔ ∀ i j : ℕ+, 0 < Λ i j := Iff.rfl

lemma StrictlyPositiveKernel.pos {Λ : ℕ+ → ℕ+ → ℝ} (hΛ : StrictlyPositiveKernel Λ)
    (i j : ℕ+) : 0 < Λ i j := hΛ i j

lemma StrictlyPositiveKernel.toSymmetricNonneg {Λ : ℕ+ → ℕ+ → ℝ}
    (hΛ : StrictlyPositiveKernel Λ) (hsymm : ∀ i j : ℕ+, Λ i j = Λ j i) :
    IsSymmetricNonnegKernel Λ :=
  ⟨fun i j ↦ le_of_lt (hΛ i j), hsymm⟩

/-- The positivity set $\mathcal{J}(t) = \{ i \in \mathbb{N}_+ : \omega_i(t) > 0 \}$ of active
cluster sizes at time $t$. -/
def positivitySet (ω : ℕ+ → ℝ → ℝ) (t : ℝ) : Set ℕ+ :=
  { i : ℕ+ | 0 < ω i t }

/-- Definitional unfolding of `positivitySet`. -/
lemma positivitySet_def (ω : ℕ+ → ℝ → ℝ) (t : ℝ) :
    positivitySet ω t = { i : ℕ+ | 0 < ω i t } := rfl

@[simp]
lemma mem_positivitySet_iff (ω : ℕ+ → ℝ → ℝ) (t : ℝ) (i : ℕ+) :
    i ∈ positivitySet ω t ↔ 0 < ω i t := Iff.rfl

/-- The initial support $P = \{ i \in \mathbb{N}_+ : \omega_i^{\mathrm{in}} > 0 \}$ of cluster
sizes present at $t = 0$. -/
def initialSupport (ωIn : ℕ+ → ℝ) : Set ℕ+ :=
  { i : ℕ+ | 0 < ωIn i }

/-- Definitional unfolding of `initialSupport`. -/
lemma initialSupport_def (ωIn : ℕ+ → ℝ) :
    initialSupport ωIn = { i : ℕ+ | 0 < ωIn i } := rfl

@[simp]
lemma mem_initialSupport_iff (ωIn : ℕ+ → ℝ) (i : ℕ+) :
    i ∈ initialSupport ωIn ↔ 0 < ωIn i := Iff.rfl

/-- The minimal initial cluster size $p^* = \min P$ for nontrivial initial data. -/
noncomputable def minInitialClusterSize (ωIn : ℕ+ → ℝ)
    (hne : (initialSupport ωIn).Nonempty) : ℕ+ :=
  WellFounded.min wellFounded_lt (initialSupport ωIn) hne

/-- The minimal initial cluster size belongs to the initial support: $p^* \in P$. -/
lemma minInitialClusterSize_mem (ωIn : ℕ+ → ℝ) (hne : (initialSupport ωIn).Nonempty) :
    minInitialClusterSize ωIn hne ∈ initialSupport ωIn :=
  WellFounded.min_mem wellFounded_lt (initialSupport ωIn) hne

/-- Every element of the initial support is at least the minimal initial cluster size:
$p^* \le i$ for all $i \in P$. -/
lemma minInitialClusterSize_le (ωIn : ℕ+ → ℝ) (hne : (initialSupport ωIn).Nonempty)
    {i : ℕ+} (hi : i ∈ initialSupport ωIn) :
    minInitialClusterSize ωIn hne ≤ i :=
  not_lt.mp fun hlt ↦ WellFounded.not_lt_min wellFounded_lt (initialSupport ωIn) hi hlt

/-! ### Loss Rate, Gain Rate, and Variation-of-Constants Representation -/

/-- The total loss rate
$\varphi_i(t) = \sum_{j=1}^i j\,\Lambda_{i,j}\,\omega_j(t) +
\sum_{j=i}^\infty \Lambda_{i,j}\,\omega_j(t)$
governing the linear damping of cluster size $i$ at time $t$. -/
noncomputable def totalLossRate (Λ : ℕ+ → ℕ+ → ℝ) (ω : ℕ+ → ℝ → ℝ) (i : ℕ+) (t : ℝ) : ℝ :=
  (∑ j ∈ Finset.Icc (1 : ℕ+) i, ((j : ℕ) : ℝ) * Λ i j * ω j t) +
    (∑' j : ℕ+, if i ≤ j then Λ i j * ω j t else 0)

/-- Definitional unfolding of `totalLossRate`. -/
lemma totalLossRate_def (Λ : ℕ+ → ℕ+ → ℝ) (ω : ℕ+ → ℝ → ℝ) (i : ℕ+) (t : ℝ) :
    totalLossRate Λ ω i t =
      (∑ j ∈ Finset.Icc (1 : ℕ+) i, ((j : ℕ) : ℝ) * Λ i j * ω j t) +
        (∑' j : ℕ+, if i ≤ j then Λ i j * ω j t else 0) := rfl

@[simp]
lemma totalLossRate_apply (Λ : ℕ+ → ℕ+ → ℝ) (ω : ℕ+ → ℝ → ℝ) (i : ℕ+) (t : ℝ) :
    totalLossRate Λ ω i t =
      (∑ j ∈ Finset.Icc (1 : ℕ+) i, ((j : ℕ) : ℝ) * Λ i j * ω j t) +
        (∑' j : ℕ+, if i ≤ j then Λ i j * ω j t else 0) := rfl

/-- The gain rate $R_i(t) = \omega_{i-1}(t)\sum_{j=1}^{i-1} j\,\Lambda_{i-1,j}\,\omega_j(t)$
for $i > 1$ (and $R_1(t) = 0$) producing cluster size $i$ at time $t$. -/
def gainRate (Λ : ℕ+ → ℕ+ → ℝ) (ω : ℕ+ → ℝ → ℝ) (i : ℕ+) (t : ℝ) : ℝ :=
  gainSum Λ (fun k ↦ ω k t) i

/-- Definitional unfolding of `gainRate`. -/
lemma gainRate_def (Λ : ℕ+ → ℕ+ → ℝ) (ω : ℕ+ → ℝ → ℝ) (i : ℕ+) (t : ℝ) :
    gainRate Λ ω i t = gainSum Λ (fun k ↦ ω k t) i := rfl

@[simp]
lemma gainRate_apply (Λ : ℕ+ → ℕ+ → ℝ) (ω : ℕ+ → ℝ → ℝ) (i : ℕ+) (t : ℝ) :
    gainRate Λ ω i t = gainSum Λ (fun k ↦ ω k t) i := rfl

/-- The integrating factor $E_i(t) = \exp\!\bigl(\int_0^t \varphi_i(s)\,ds\bigr)$ associated with
the total loss rate $\varphi_i$. -/
noncomputable def integratingFactor (Λ : ℕ+ → ℕ+ → ℝ) (ω : ℕ+ → ℝ → ℝ)
    (i : ℕ+) (t : ℝ) : ℝ :=
  Real.exp (∫ s in (0 : ℝ)..t, totalLossRate Λ ω i s)

/-- Definitional unfolding of `integratingFactor`. -/
lemma integratingFactor_def (Λ : ℕ+ → ℕ+ → ℝ) (ω : ℕ+ → ℝ → ℝ) (i : ℕ+) (t : ℝ) :
    integratingFactor Λ ω i t = Real.exp (∫ s in (0 : ℝ)..t, totalLossRate Λ ω i s) := rfl

@[simp]
lemma integratingFactor_apply (Λ : ℕ+ → ℕ+ → ℝ) (ω : ℕ+ → ℝ → ℝ) (i : ℕ+) (t : ℝ) :
    integratingFactor Λ ω i t = Real.exp (∫ s in (0 : ℝ)..t, totalLossRate Λ ω i s) := rfl

lemma integratingFactor_zero (Λ : ℕ+ → ℕ+ → ℝ) (ω : ℕ+ → ℝ → ℝ) (i : ℕ+) :
    integratingFactor Λ ω i 0 = 1 := by
  simp [integratingFactor]

lemma integratingFactor_pos (Λ : ℕ+ → ℕ+ → ℝ) (ω : ℕ+ → ℝ → ℝ) (i : ℕ+) (t : ℝ) :
    0 < integratingFactor Λ ω i t :=
  Real.exp_pos _

private lemma gainRate_of_one_lt (Λ : ℕ+ → ℕ+ → ℝ) (ω : ℕ+ → ℝ → ℝ)
    {i : ℕ+} (hi : 1 < i) (t : ℝ) :
    gainRate Λ ω i t =
      let m := pnatPred i hi
      ω m t * ∑ j ∈ Finset.Icc (1 : ℕ+) m, ((j : ℕ) : ℝ) * Λ m j * ω j t := by
  dsimp only
  rw [gainRate_apply]
  conv_lhs => rw [← pnatPred_succ_eq i hi]
  exact gainSum_add_one Λ (fun k ↦ ω k t) (pnatPred i hi)

private lemma gainRate_of_not_one_lt (Λ : ℕ+ → ℕ+ → ℝ) (ω : ℕ+ → ℝ → ℝ)
    {i : ℕ+} (hi : ¬(1 < i)) (t : ℝ) :
    gainRate Λ ω i t = 0 := by
  have hi1 : i = 1 := by
    apply PNat.eq
    have := i.pos
    have : ¬(1 < (i : ℕ)) := hi
    change (i : ℕ) = 1
    omega
  rw [gainRate_apply, hi1, gainSum_one]

private lemma gainRate_nonneg {Λ : ℕ+ → ℕ+ → ℝ} {ωIn : ℕ+ → ℝ} {ω : ℕ+ → ℝ → ℝ}
    (hΛ : IsSymmetricNonnegKernel Λ) (hω : IsSolution Λ ωIn ω) (i : ℕ+) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ gainRate Λ ω i t := by
  by_cases h1 : 1 < i
  · rw [gainRate_of_one_lt Λ ω h1]
    dsimp only
    refine mul_nonneg (hω.nonneg (pnatPred i h1) t ht) (Finset.sum_nonneg fun j _ ↦ ?_)
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hΛ.nonneg (pnatPred i h1) j))
      (hω.nonneg j t ht)
  · rw [gainRate_of_not_one_lt Λ ω h1]

private lemma mul_totalLossRate_eq {Λ : ℕ+ → ℕ+ → ℝ} {ωIn : ℕ+ → ℝ} {ω : ℕ+ → ℝ → ℝ}
    (hω : IsSolution Λ ωIn ω) (i : ℕ+) {t : ℝ} (ht : 0 ≤ t) :
    ω i t * totalLossRate Λ ω i t =
      mergeLossSum Λ (fun k ↦ ω k t) i + fragLossSum Λ (fun k ↦ ω k t) i := by
  rw [totalLossRate_apply, mul_add, mergeLossSum_apply, fragLossSum_apply]
  congr 1
  rw [← (hω.summable_frag i t ht).tsum_mul_left]
  refine tsum_congr fun j ↦ ?_
  split_ifs <;> ring

private lemma ohsRhs_eq_gainRate_sub {Λ : ℕ+ → ℕ+ → ℝ} {ωIn : ℕ+ → ℝ} {ω : ℕ+ → ℝ → ℝ}
    (hω : IsSolution Λ ωIn ω) (i : ℕ+) {t : ℝ} (ht : 0 ≤ t) :
    ohsRhs Λ ω i t = gainRate Λ ω i t - ω i t * totalLossRate Λ ω i t := by
  rw [ohsRhs_apply, gainRate_apply, mul_totalLossRate_eq hω i ht]
  ring

private lemma integratingFactor_absolutelyContinuousOnInterval {Λ : ℕ+ → ℕ+ → ℝ}
    {ω : ℕ+ → ℝ → ℝ} (i : ℕ+) {t : ℝ} (ht : 0 ≤ t)
    (hint : IntegrableOn (totalLossRate Λ ω i) (Set.Icc 0 t)) :
    AbsolutelyContinuousOnInterval (integratingFactor Λ ω i) 0 t := by
  have hint' : IntervalIntegrable (totalLossRate Λ ω i) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr hint
  have hFac : AbsolutelyContinuousOnInterval
      (fun s ↦ ∫ u in (0 : ℝ)..s, totalLossRate Λ ω i u) 0 t :=
    hint'.absolutelyContinuousOnInterval_intervalIntegral' Set.left_mem_uIcc
  exact hFac.comp_of_contDiffAt (φ := Real.exp) (fun _ _ ↦ Real.contDiff_exp.contDiffAt)

private lemma integratingFactor_continuousOn {Λ : ℕ+ → ℕ+ → ℝ} {ω : ℕ+ → ℝ → ℝ}
    (i : ℕ+) {t : ℝ} (ht : 0 ≤ t)
    (hint : IntegrableOn (totalLossRate Λ ω i) (Set.Icc 0 t)) :
    ContinuousOn (integratingFactor Λ ω i) (Set.Icc 0 t) := by
  have h := (integratingFactor_absolutelyContinuousOnInterval i ht hint).continuousOn
  rwa [Set.uIcc_of_le ht] at h

private lemma integratingFactor_ae_hasDerivAt {Λ : ℕ+ → ℕ+ → ℝ} {ω : ℕ+ → ℝ → ℝ}
    (i : ℕ+) {t : ℝ} (ht : 0 ≤ t)
    (hint : IntegrableOn (totalLossRate Λ ω i) (Set.Icc 0 t)) :
    ∀ᵐ s, s ∈ Set.uIoc 0 t →
      HasDerivAt (integratingFactor Λ ω i)
        (integratingFactor Λ ω i s * totalLossRate Λ ω i s) s := by
  have hint' : IntervalIntegrable (totalLossRate Λ ω i) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr hint
  filter_upwards [hint'.ae_hasDerivAt_integral] with s hs hmem
  have hd : HasDerivAt (fun x ↦ ∫ u in (0 : ℝ)..x, totalLossRate Λ ω i u)
      (totalLossRate Λ ω i s) s :=
    hs (Set.uIoc_subset_uIcc hmem) 0 Set.left_mem_uIcc
  exact hd.exp.congr_deriv (by simp [integratingFactor, mul_comm])

/-- **Variation-of-constants identity**: for every $i \in \mathbb{N}_+$ and $t \ge 0$ for which
the total loss rate $\varphi_i$ is integrable on $[0, t]$,
$$
  \omega_i(t)\,E_i(t) = \omega_i^{\mathrm{in}} + \int_0^t E_i(s)\,R_i(s)\,ds.
$$ -/
theorem variation_of_constants {Λ : ℕ+ → ℕ+ → ℝ} {ωIn : ℕ+ → ℝ} {ω : ℕ+ → ℝ → ℝ}
    (hΛ : IsSymmetricNonnegKernel Λ) (hω : IsSolution Λ ωIn ω)
    (i : ℕ+) {t : ℝ} (ht : 0 ≤ t)
    (hint : IntegrableOn (totalLossRate Λ ω i) (Set.Icc 0 t)) :
    ω i t * integratingFactor Λ ω i t =
      ωIn i + ∫ s in (0 : ℝ)..t, integratingFactor Λ ω i s * gainRate Λ ω i s := by
  have hu_ac : AbsolutelyContinuousOnInterval (ω i) 0 t := hω.loc_ac i t ht
  have hv_ac : AbsolutelyContinuousOnInterval (integratingFactor Λ ω i) 0 t :=
    integratingFactor_absolutelyContinuousOnInterval i ht hint
  have hu_deriv : ∀ᵐ s, s ∈ Set.uIoc 0 t → HasDerivAt (ω i) (ohsRhs Λ ω i s) s := by
    rw [Set.uIoc_of_le ht]
    have h1 := ae_restrict_iff' measurableSet_Ici |>.mp (hω.ae_hasDerivAt i)
    filter_upwards [h1] with s hs hmem
    exact hs (le_of_lt hmem.1)
  have hv_deriv := integratingFactor_ae_hasDerivAt i ht hint
  have hibp := hu_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hv_ac hu_deriv hv_deriv
  have hint_prod : IntervalIntegrable
      (fun s ↦ ω i s * (integratingFactor Λ ω i s * totalLossRate Λ ω i s)) volume 0 t :=
    (hv_ac.intervalIntegrable_of_ae_hasDerivAt hv_deriv).continuousOn_mul hu_ac.continuousOn
  have hint_rhs : IntervalIntegrable
      (fun s ↦ ohsRhs Λ ω i s * integratingFactor Λ ω i s) volume 0 t :=
    (hu_ac.intervalIntegrable_of_ae_hasDerivAt hu_deriv).mul_continuousOn hv_ac.continuousOn
  have heq_fn :
      (fun s ↦ integratingFactor Λ ω i s * gainRate Λ ω i s) =
      (fun s ↦ ohsRhs Λ ω i s * integratingFactor Λ ω i s +
        ω i s * (integratingFactor Λ ω i s * totalLossRate Λ ω i s)) := by
    ext s
    by_cases hs : 0 ≤ s
    · rw [ohsRhs_eq_gainRate_sub hω i hs]
      ring
    · have _ := hΛ
      simp only [gainRate_apply, ohsRhs_apply, mergeLossSum_apply, fragLossSum_apply,
        totalLossRate_apply]
      have htsum : (∑' j : ℕ+, if i ≤ j then Λ i j * ω i s * ω j s else 0) =
          ω i s * (∑' j : ℕ+, if i ≤ j then Λ i j * ω j s else 0) := by
        by_cases hwi : ω i s = 0
        · simp [hwi]
        · by_cases hsum : Summable (fun j : ℕ+ ↦ if i ≤ j then Λ i j * ω j s else 0)
          · rw [← hsum.tsum_mul_left]
            refine tsum_congr fun j ↦ ?_
            split_ifs <;> ring
          · have hnot : ¬Summable (fun j : ℕ+ ↦ if i ≤ j then Λ i j * ω i s * ω j s else 0) := by
              intro hsum2
              have h2 := hsum2.mul_left (ω i s)⁻¹
              apply hsum
              refine h2.congr fun j ↦ ?_
              split_ifs
              · field_simp [hwi]
              · simp
            rw [tsum_eq_zero_of_not_summable hsum, tsum_eq_zero_of_not_summable hnot, mul_zero]
      rw [htsum]
      ring
  rw [heq_fn, intervalIntegral.integral_add hint_rhs hint_prod, hibp, hω.initial i,
    integratingFactor_zero]
  ring

/-! ### Sequential Gain Equivalence and Half-Line Positivity -/

/-- **Sequential gain equivalence**: under a strictly positive kernel $\Lambda_{i,j} > 0$,
for every $i > 1$ and $t \ge 0$, $R_i(t) > 0$ if and only if $\omega_{i-1}(t) > 0$. -/
theorem gainRate_pos_iff {Λ : ℕ+ → ℕ+ → ℝ} {ωIn : ℕ+ → ℝ} {ω : ℕ+ → ℝ → ℝ}
    (hΛ : StrictlyPositiveKernel Λ) (hω : IsSolution Λ ωIn ω)
    {i : ℕ+} (hi : 1 < i) {t : ℝ} (ht : 0 ≤ t) :
    0 < gainRate Λ ω i t ↔ 0 < ω (pnatPred i hi) t := by
  let m := pnatPred i hi
  have hgain : gainRate Λ ω i t =
      ω m t * ∑ j ∈ Finset.Icc (1 : ℕ+) m, ((j : ℕ) : ℝ) * Λ m j * ω j t :=
    gainRate_of_one_lt Λ ω hi t
  rw [hgain]
  constructor
  · intro hpos
    by_contra hle
    push Not at hle
    have h0 : ω m t = 0 := le_antisymm hle (hω.nonneg m t ht)
    rw [h0, zero_mul] at hpos
    exact lt_irrefl 0 hpos
  · intro hm_pos
    have hm_mem : m ∈ Finset.Icc (1 : ℕ+) m := Finset.right_mem_Icc.mpr one_le
    have hterm_pos : 0 < ((m : ℕ) : ℝ) * Λ m m * ω m t :=
      mul_pos (mul_pos (Nat.cast_pos.mpr m.pos) (hΛ.pos m m)) hm_pos
    have hsum_pos : 0 < ∑ j ∈ Finset.Icc (1 : ℕ+) m, ((j : ℕ) : ℝ) * Λ m j * ω j t := by
      refine lt_of_lt_of_le hterm_pos ?_
      refine Finset.single_le_sum
        (f := fun j : ℕ+ ↦ ((j : ℕ) : ℝ) * Λ m j * ω j t) (fun j _ ↦ ?_) hm_mem
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hΛ.pos m j))) (hω.nonneg j t ht)
    exact mul_pos hm_pos hsum_pos

private lemma integrableOn_integratingFactor_mul_gainRate {Λ : ℕ+ → ℕ+ → ℝ} {ωIn : ℕ+ → ℝ}
    {ω : ℕ+ → ℝ → ℝ} (hΛ : IsSymmetricNonnegKernel Λ) (hω : IsSolution Λ ωIn ω)
    (i : ℕ+) {t : ℝ} (ht : 0 ≤ t)
    (hint : IntegrableOn (totalLossRate Λ ω i) (Set.Icc 0 t)) :
    IntervalIntegrable (fun s ↦ integratingFactor Λ ω i s * gainRate Λ ω i s) volume 0 t := by
  have hint_gain : IntervalIntegrable (gainRate Λ ω i) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr (hω.integrableOn_gainSum hΛ i ht)
  have hcont_E : ContinuousOn (integratingFactor Λ ω i) (Set.uIcc 0 t) := by
    rw [Set.uIcc_of_le ht]
    exact integratingFactor_continuousOn i ht hint
  exact hint_gain.continuousOn_mul hcont_E

/-- **Monotonicity of the positivity set**: for all $0 \le \tau \le t$,
$\mathcal{J}(\tau) \subseteq \mathcal{J}(t)$. -/
theorem positivitySet_mono {Λ : ℕ+ → ℕ+ → ℝ} {ωIn : ℕ+ → ℝ} {ω : ℕ+ → ℝ → ℝ}
    (hΛ : IsSymmetricNonnegKernel Λ) (hω : IsSolution Λ ωIn ω)
    (hloss : ∀ (i : ℕ+) (T : ℝ), 0 ≤ T → IntegrableOn (totalLossRate Λ ω i) (Set.Icc 0 T))
    {τ t : ℝ} (hτ : 0 ≤ τ) (hτt : τ ≤ t) :
    positivitySet ω τ ⊆ positivitySet ω t := by
  intro i hi
  rw [mem_positivitySet_iff] at hi ⊢
  have ht : 0 ≤ t := le_trans hτ hτt
  have hvoc_t := variation_of_constants hΛ hω i ht (hloss i t ht)
  have hvoc_τ := variation_of_constants hΛ hω i hτ (hloss i τ hτ)
  have hint_t := integrableOn_integratingFactor_mul_gainRate hΛ hω i ht (hloss i t ht)
  have hint_τ : IntervalIntegrable
      (fun s ↦ integratingFactor Λ ω i s * gainRate Λ ω i s) volume 0 τ :=
    hint_t.mono_set (by
      rw [Set.uIcc_of_le hτ, Set.uIcc_of_le ht]
      exact Set.Icc_subset_Icc_right hτt)
  have hint_τt : IntervalIntegrable
      (fun s ↦ integratingFactor Λ ω i s * gainRate Λ ω i s) volume τ t :=
    hint_t.mono_set (by
      rw [Set.uIcc_of_le hτt, Set.uIcc_of_le ht]
      exact Set.Icc_subset_Icc_left hτ)
  have hnonneg_int :
      0 ≤ ∫ s in τ..t, integratingFactor Λ ω i s * gainRate Λ ω i s := by
    refine intervalIntegral.integral_nonneg hτt fun s hs ↦ ?_
    exact mul_nonneg (le_of_lt (integratingFactor_pos Λ ω i s))
      (gainRate_nonneg hΛ hω i (le_trans hτ hs.1))
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hint_τ hint_τt
  have hprod_le : ω i τ * integratingFactor Λ ω i τ ≤ ω i t * integratingFactor Λ ω i t := by
    linarith [hvoc_t, hvoc_τ, hsplit, hnonneg_int]
  have hprod_pos : 0 < ω i τ * integratingFactor Λ ω i τ :=
    mul_pos hi (integratingFactor_pos Λ ω i τ)
  have hprod_t_pos : 0 < ω i t * integratingFactor Λ ω i t :=
    lt_of_lt_of_le hprod_pos hprod_le
  by_contra hle
  push Not at hle
  have h0 : ω i t = 0 := le_antisymm hle (hω.nonneg i t ht)
  rw [h0, zero_mul] at hprod_t_pos
  exact lt_irrefl 0 hprod_t_pos

/-- **Vanishing below the minimal initial cluster size**: for every $i < p^*$ and every
$t \ge 0$, $\omega_i(t) = 0$. -/
theorem eq_zero_of_lt_minInitialClusterSize {Λ : ℕ+ → ℕ+ → ℝ} {ωIn : ℕ+ → ℝ} {ω : ℕ+ → ℝ → ℝ}
    (hΛ : IsSymmetricNonnegKernel Λ) (hω : IsSolution Λ ωIn ω)
    (hne : (initialSupport ωIn).Nonempty)
    {i : ℕ+} (hi : i < minInitialClusterSize ωIn hne) {t : ℝ} (ht : 0 ≤ t) :
    ω i t = 0 := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (i : ℕ) = n := ⟨i, rfl⟩
  induction n using Nat.strong_induction_on generalizing i t with
  | ind n ih =>
    have hnotmem : i ∉ initialSupport ωIn :=
      fun hmem ↦ WellFounded.not_lt_min wellFounded_lt (initialSupport ωIn) hmem hi
    rw [mem_initialSupport_iff, not_lt] at hnotmem
    have hinit0 : ωIn i = 0 := le_antisymm hnotmem (hω.initial_nonneg i)
    have hgain0 : ∀ s : ℝ, 0 ≤ s → gainRate Λ ω i s = 0 := by
      intro s hs
      by_cases h1 : 1 < i
      · rw [gainRate_of_one_lt Λ ω h1]
        dsimp only
        let m := pnatPred i h1
        have hm_lt_i : m < i := by
          change (i : ℕ) - 1 < (i : ℕ)
          have := i.pos
          omega
        have hm_val : (m : ℕ) < n := by
          change (i : ℕ) - 1 < n
          have := i.pos
          omega
        have hm0 : ω m s = 0 := ih (m : ℕ) hm_val (lt_trans hm_lt_i hi) hs rfl
        simp [m, hm0]
      · exact gainRate_of_not_one_lt Λ ω h1 s
    have hrhs_nonpos : ∀ s ∈ Set.Icc 0 t, ohsRhs Λ ω i s ≤ 0 := by
      intro s hs
      rw [ohsRhs_apply, ← gainRate_apply, hgain0 s hs.1, zero_sub]
      have hmerge : 0 ≤ mergeLossSum Λ (fun k ↦ ω k s) i := by
        refine mul_nonneg (hω.nonneg i s hs.1) (Finset.sum_nonneg fun j _ ↦ ?_)
        exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hΛ.nonneg i j)) (hω.nonneg j s hs.1)
      have hfrag : 0 ≤ fragLossSum Λ (fun k ↦ ω k s) i := by
        refine tsum_nonneg fun j ↦ ?_
        split_ifs
        · exact mul_nonneg (mul_nonneg (hΛ.nonneg i j) (hω.nonneg i s hs.1)) (hω.nonneg j s hs.1)
        · exact le_rfl
      linarith
    have hint_nonpos : ∫ s in (0 : ℝ)..t, ohsRhs Λ ω i s ≤ 0 := by
      have hneg : 0 ≤ ∫ s in (0 : ℝ)..t, -ohsRhs Λ ω i s :=
        intervalIntegral.integral_nonneg ht fun s hs ↦ neg_nonneg.mpr (hrhs_nonpos s hs)
      rw [intervalIntegral.integral_neg] at hneg
      linarith
    have heq := hω.eq_initial_add_integral i ht
    rw [hinit0, zero_add] at heq
    exact le_antisymm (heq ▸ hint_nonpos) (hω.nonneg i t ht)

private lemma gainRate_continuousOn {Λ : ℕ+ → ℕ+ → ℝ} {ωIn : ℕ+ → ℝ} {ω : ℕ+ → ℝ → ℝ}
    (hω : IsSolution Λ ωIn ω) (i : ℕ+) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousOn (gainRate Λ ω i) (Set.Icc 0 t) := by
  by_cases h1 : 1 < i
  · let m := pnatPred i h1
    have heq : gainRate Λ ω i =
        fun s ↦ ω m s * ∑ j ∈ Finset.Icc (1 : ℕ+) m, ((j : ℕ) : ℝ) * Λ m j * ω j s := by
      ext s
      exact gainRate_of_one_lt Λ ω h1 s
    rw [heq]
    refine (hω.continuousOn m ht).mul ?_
    refine continuousOn_finset_sum_pnat _ _ fun j _ ↦ ?_
    exact continuousOn_const.mul (hω.continuousOn j ht)
  · have heq : gainRate Λ ω i = fun _ ↦ (0 : ℝ) := by
      ext s
      exact gainRate_of_not_one_lt Λ ω h1 s
    rw [heq]
    exact continuousOn_const

/-- **Positivity propagation along the chain**: under a strictly positive kernel
$\Lambda_{i,j} > 0$, $\omega_i(t) > 0$ for every $i \ge p^*$ and every $t > 0$. -/
theorem pos_of_ge_minInitialClusterSize {Λ : ℕ+ → ℕ+ → ℝ} {ωIn : ℕ+ → ℝ} {ω : ℕ+ → ℝ → ℝ}
    (hΛ : IsSymmetricNonnegKernel Λ) (hΛpos : StrictlyPositiveKernel Λ)
    (hω : IsSolution Λ ωIn ω)
    (hloss : ∀ (i : ℕ+) (T : ℝ), 0 ≤ T → IntegrableOn (totalLossRate Λ ω i) (Set.Icc 0 T))
    (hne : (initialSupport ωIn).Nonempty)
    {i : ℕ+} (hi : minInitialClusterSize ωIn hne ≤ i) {t : ℝ} (ht : 0 < t) :
    0 < ω i t := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (i : ℕ) = n := ⟨i, rfl⟩
  induction n using Nat.strong_induction_on generalizing i t with
  | ind n ih =>
    rcases eq_or_lt_of_le hi with rfl | hlt
    · have hmem : minInitialClusterSize ωIn hne ∈ initialSupport ωIn :=
        minInitialClusterSize_mem ωIn hne
      rw [mem_initialSupport_iff] at hmem
      have ht0 : 0 ≤ t := le_of_lt ht
      have hvoc := variation_of_constants hΛ hω (minInitialClusterSize ωIn hne) ht0
        (hloss (minInitialClusterSize ωIn hne) t ht0)
      have hint_nonneg : 0 ≤ ∫ s in (0 : ℝ)..t,
          integratingFactor Λ ω (minInitialClusterSize ωIn hne) s *
            gainRate Λ ω (minInitialClusterSize ωIn hne) s := by
        refine intervalIntegral.integral_nonneg ht0 fun s hs ↦ ?_
        exact mul_nonneg (le_of_lt (integratingFactor_pos Λ ω _ s))
          (gainRate_nonneg hΛ hω _ hs.1)
      have hprod_pos :
          0 < ω (minInitialClusterSize ωIn hne) t *
            integratingFactor Λ ω (minInitialClusterSize ωIn hne) t := by
        linarith [hvoc, hmem, hint_nonneg]
      by_contra hle
      push Not at hle
      have h0 : ω (minInitialClusterSize ωIn hne) t = 0 := le_antisymm hle (hω.nonneg _ t ht0)
      rw [h0, zero_mul] at hprod_pos
      exact lt_irrefl 0 hprod_pos
    · have h1 : 1 < i := lt_of_le_of_lt one_le hlt
      let m := pnatPred i h1
      have hm_val : (m : ℕ) < n := by
        change (i : ℕ) - 1 < n
        have := i.pos
        omega
      have hm_ge : minInitialClusterSize ωIn hne ≤ m := by
        change (minInitialClusterSize ωIn hne : ℕ) ≤ (i : ℕ) - 1
        have hlt_nat : (minInitialClusterSize ωIn hne : ℕ) < (i : ℕ) := hlt
        omega
      have ht0 : 0 ≤ t := le_of_lt ht
      have hcont : ContinuousOn
          (fun s ↦ integratingFactor Λ ω i s * gainRate Λ ω i s) (Set.Icc 0 t) :=
        (integratingFactor_continuousOn i ht0 (hloss i t ht0)).mul (gainRate_continuousOn hω i ht0)
      have hnonneg : ∀ s ∈ Set.Ioc 0 t,
          0 ≤ integratingFactor Λ ω i s * gainRate Λ ω i s := by
        intro s hs
        exact mul_nonneg (le_of_lt (integratingFactor_pos Λ ω i s))
          (gainRate_nonneg hΛ hω i (le_of_lt hs.1))
      have hmid_mem : t / 2 ∈ Set.Icc 0 t := ⟨by linarith, by linarith⟩
      have hmid_pos : 0 < integratingFactor Λ ω i (t / 2) * gainRate Λ ω i (t / 2) := by
        have hm_pos : 0 < ω m (t / 2) := ih (m : ℕ) hm_val hm_ge (half_pos ht) rfl
        have hgain_pos : 0 < gainRate Λ ω i (t / 2) :=
          (gainRate_pos_iff hΛpos hω h1 (by linarith)).mpr hm_pos
        exact mul_pos (integratingFactor_pos Λ ω i (t / 2)) hgain_pos
      have hint_pos :
          0 < ∫ s in (0 : ℝ)..t, integratingFactor Λ ω i s * gainRate Λ ω i s :=
        intervalIntegral.integral_pos ht hcont hnonneg ⟨t / 2, hmid_mem, hmid_pos⟩
      have hvoc := variation_of_constants hΛ hω i ht0 (hloss i t ht0)
      have hprod_pos : 0 < ω i t * integratingFactor Λ ω i t := by
        linarith [hvoc, hω.initial_nonneg i, hint_pos]
      by_contra hle
      push Not at hle
      have h0 : ω i t = 0 := le_antisymm hle (hω.nonneg i t ht0)
      rw [h0, zero_mul] at hprod_pos
      exact lt_irrefl 0 hprod_pos

/-- **Half-line positivity theorem**: under a strictly positive kernel $\Lambda_{i,j} > 0$
and nontrivial initial data, for every $t > 0$ the positivity set is the discrete half-line
$$
  \mathcal{J}(t) = \{ i \in \mathbb{N}_+ : i \ge p^* \}.
$$ -/
theorem positivitySet_eq_Ici {Λ : ℕ+ → ℕ+ → ℝ} {ωIn : ℕ+ → ℝ} {ω : ℕ+ → ℝ → ℝ}
    (hΛ : IsSymmetricNonnegKernel Λ) (hΛpos : StrictlyPositiveKernel Λ)
    (hω : IsSolution Λ ωIn ω)
    (hloss : ∀ (i : ℕ+) (T : ℝ), 0 ≤ T → IntegrableOn (totalLossRate Λ ω i) (Set.Icc 0 T))
    (hne : (initialSupport ωIn).Nonempty)
    {t : ℝ} (ht : 0 < t) :
    positivitySet ω t = Set.Ici (minInitialClusterSize ωIn hne) := by
  ext i
  rw [mem_positivitySet_iff, Set.mem_Ici]
  constructor
  · intro hi
    by_contra hlt
    push Not at hlt
    have h0 := eq_zero_of_lt_minInitialClusterSize hΛ hω hne hlt (le_of_lt ht)
    linarith
  · intro hi
    exact pos_of_ge_minInitialClusterSize hΛ hΛpos hω hloss hne hi ht

/-- **Infinitude of the positivity set**: under a strictly positive kernel and nontrivial
initial data, $\mathcal{J}(t)$ is infinite for every $t > 0$. -/
theorem positivitySet_infinite {Λ : ℕ+ → ℕ+ → ℝ} {ωIn : ℕ+ → ℝ} {ω : ℕ+ → ℝ → ℝ}
    (hΛ : IsSymmetricNonnegKernel Λ) (hΛpos : StrictlyPositiveKernel Λ)
    (hω : IsSolution Λ ωIn ω)
    (hloss : ∀ (i : ℕ+) (T : ℝ), 0 ≤ T → IntegrableOn (totalLossRate Λ ω i) (Set.Icc 0 T))
    (hne : (initialSupport ωIn).Nonempty)
    {t : ℝ} (ht : 0 < t) :
    (positivitySet ω t).Infinite := by
  rw [positivitySet_eq_Ici hΛ hΛpos hω hloss hne ht]
  let pStar := minInitialClusterSize ωIn hne
  refine Set.infinite_of_injective_forall_mem
    (f := fun k : ℕ ↦ pStar + ⟨k + 1, Nat.succ_pos k⟩) ?_ ?_
  · intro a b hab
    have hv : (pStar : ℕ) + (a + 1) = (pStar : ℕ) + (b + 1) := congrArg PNat.val hab
    omega
  · intro k
    rw [Set.mem_Ici]
    change (pStar : ℕ) ≤ (pStar : ℕ) + (k + 1)
    omega

/-! ### Counterexample to Local Integrability of $\varphi_i$ under Definition 2.1 Alone -/

/-- Counterexample showing that Definition 2.1 alone does not guarantee
convergence or local integrability of the unweighted total loss rate $\varphi_i(t)$ in
`\label{eq:variation}`: take $\Lambda_{1,j} = \Lambda_{j,1} = 2^j$ for $j \ge 2$ (and $0$
otherwise) and the stationary monomer-free profile $\omega_1(t) \equiv 0$,
$\omega_j(t) \equiv 2^{-j}$ ($j \ge 2$). Every analytical condition of Definition 2.1 holds with
$M_1^{\mathrm{in}} < \infty$ because $\omega_1(s)\,\varphi_1(s) \equiv 0$, yet the series defining
$\varphi_1(t) = \sum_{j=1}^\infty \Lambda_{1,j}\,\omega_j(t)$ has term $1$ for every $j \ge 2$ and
diverges for all $t \ge 0$. -/
theorem not_summable_totalLossRate_of_def21 :
    let Λ : ℕ+ → ℕ+ → ℝ := fun i j ↦
      if i = 1 ∧ 1 < j then (2 : ℝ) ^ (j : ℕ)
      else if j = 1 ∧ 1 < i then (2 : ℝ) ^ (i : ℕ)
      else 0
    let ωIn : ℕ+ → ℝ := fun i ↦ if i = 1 then 0 else ((2 : ℝ) ^ (i : ℕ))⁻¹
    let ω : ℕ+ → ℝ → ℝ := fun i _ ↦ ωIn i
    IsSymmetricNonnegKernel Λ ∧
      FiniteMass ωIn ∧
      (∀ i t, 0 ≤ t → 0 ≤ ω i t) ∧
      (∀ i T, 0 ≤ T → AbsolutelyContinuousOnInterval (ω i) 0 T) ∧
      (∀ i T, 0 ≤ T →
        IntegrableOn (fun s ↦ mergeLossSum Λ (fun k ↦ ω k s) i +
          fragLossSum Λ (fun k ↦ ω k s) i) (Set.Icc 0 T)) ∧
      (∀ i, ∀ᵐ t ∂(volume.restrict (Set.Ici (0 : ℝ))),
        HasDerivAt (ω i) (ohsRhs Λ ω i t) t) ∧
      (∀ t : ℝ, 0 ≤ t → ¬Summable (fun j : ℕ+ ↦ Λ 1 j * ω j t)) := by
  intro Λ ωIn ω
  have h1ne : ∀ j : ℕ+, 1 < j → j ≠ 1 := fun j hj h ↦ by subst h; exact lt_irrefl 1 hj
  have hΛ_symm : ∀ i j : ℕ+, Λ i j = Λ j i := by
    intro i j
    dsimp only [Λ]
    by_cases hi1 : i = 1 <;> by_cases hj1 : j = 1
    · subst hi1; subst hj1; simp
    · have hjgt : 1 < j := lt_of_le_of_ne one_le (Ne.symm hj1)
      simp [hi1, hj1, hjgt]
    · have higt : 1 < i := lt_of_le_of_ne one_le (Ne.symm hi1)
      simp [hi1, hj1, higt]
    · simp [hi1, hj1]
  have hΛ_nonneg : ∀ i j : ℕ+, 0 ≤ Λ i j := by
    intro i j
    dsimp only [Λ]
    split_ifs <;> positivity
  have hω1 : ∀ s : ℝ, ω 1 s = 0 := fun _ ↦ by simp [ω, ωIn]
  have hloss_zero : ∀ (i : ℕ+) (s : ℝ),
      mergeLossSum Λ (fun k ↦ ω k s) i + fragLossSum Λ (fun k ↦ ω k s) i = 0 := by
    intro i s
    by_cases hi1 : i = 1
    · subst hi1
      simp [mergeLossSum_apply, fragLossSum_apply, hω1]
    · have higt : 1 < i := lt_of_le_of_ne one_le (Ne.symm hi1)
      have hmerge : mergeLossSum Λ (fun k ↦ ω k s) i = 0 := by
        rw [mergeLossSum_apply]
        have hsum0 : ∑ j ∈ Finset.Icc (1 : ℕ+) i, ((j : ℕ) : ℝ) * Λ i j * ω j s = 0 := by
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          by_cases hj1 : j = 1
          · subst hj1; simp [hω1]
          · simp [Λ, hi1, hj1]
        rw [hsum0, mul_zero]
      have hfrag : fragLossSum Λ (fun k ↦ ω k s) i = 0 := by
        rw [fragLossSum_apply]
        have hfn : (fun j : ℕ+ ↦ if i ≤ j then Λ i j * ω i s * ω j s else 0) = 0 := by
          ext j
          split_ifs with hij
          · have hj1 : j ≠ 1 := h1ne j (lt_of_lt_of_le higt hij)
            simp [Λ, hi1, hj1]
          · rfl
        rw [hfn]
        exact tsum_zero
      rw [hmerge, hfrag, add_zero]
  have hrhs_zero : ∀ (i : ℕ+) (s : ℝ), ohsRhs Λ ω i s = 0 := by
    intro i s
    rw [ohsRhs_apply]
    have hgain : gainSum Λ (fun k ↦ ω k s) i = 0 := by
      by_cases h1 : 1 < i
      · rw [← gainRate_apply, gainRate_of_one_lt Λ ω h1 s]
        dsimp only
        by_cases hm1 : pnatPred i h1 = 1
        · have hval : ω (pnatPred i h1) s = 0 := by
            rw [hm1]
            exact hω1 s
          rw [hval, zero_mul]
        · have hsum0 : ∑ j ∈ Finset.Icc (1 : ℕ+) (pnatPred i h1),
              ((j : ℕ) : ℝ) * Λ (pnatPred i h1) j * ω j s = 0 := by
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            by_cases hj1 : j = 1
            · subst hj1; simp [hω1]
            · simp [Λ, hm1, hj1]
          rw [hsum0, mul_zero]
      · exact gainRate_of_not_one_lt Λ ω h1 s
    have hl := hloss_zero i s
    linarith
  refine ⟨⟨hΛ_nonneg, hΛ_symm⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hnat_le : ∀ n : ℕ, (n : ℝ) ≤ (3 / 2 : ℝ) ^ n := by
      intro n
      induction n with
      | zero => norm_num
      | succ k ih =>
        rcases k with _ | _ | m
        · norm_num
        · norm_num
        · rw [Nat.cast_add, Nat.cast_one, pow_succ]
          have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          have hpow_ge : (2 : ℝ) ≤ (3 / 2 : ℝ) ^ (m + 2) := by
            have : ((m + 2 : ℕ) : ℝ) ≤ (3 / 2 : ℝ) ^ (m + 2) := ih
            push_cast at this
            linarith
          nlinarith
    have hgeom : Summable (fun n : ℕ ↦ (3 / 4 : ℝ) ^ n) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    refine (hgeom.comp_injective PNat.coe_injective).of_nonneg_of_le
      (fun i ↦ mul_nonneg (Nat.cast_nonneg _) (by dsimp [ωIn]; split_ifs <;> positivity))
      fun i ↦ ?_
    dsimp only [Function.comp_apply, ωIn]
    split_ifs
    · rw [mul_zero]
      exact pow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) (i : ℕ)
    · calc ((i : ℕ) : ℝ) * ((2 : ℝ) ^ (i : ℕ))⁻¹
          ≤ (3 / 2 : ℝ) ^ (i : ℕ) * ((2 : ℝ) ^ (i : ℕ))⁻¹ :=
            mul_le_mul_of_nonneg_right (hnat_le _) (by positivity)
        _ = (3 / 4 : ℝ) ^ (i : ℕ) := by
            rw [← inv_pow, ← mul_pow]
            norm_num
  · intro i _ _
    dsimp only [ω, ωIn]
    split_ifs <;> positivity
  · intro i _ _
    exact (contDiffOn_const (c := ωIn i)).absolutelyContinuousOnInterval
  · intro i T _
    simp_rw [hloss_zero]
    exact integrableOn_zero
  · intro i
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t _
    rw [hrhs_zero]
    exact hasDerivAt_const t (ωIn i)
  · intro t _ hsum
    have ht0 : Tendsto (fun n : ℕ ↦ Λ 1 (Nat.succPNat (n + 1)) * ω (Nat.succPNat (n + 1)) t)
        atTop (𝓝 0) :=
      (hsum.comp_injective fun a b h ↦ by
        have hv := Nat.succPNat_inj.mp h
        omega).tendsto_atTop_zero
    have hconst : (fun n : ℕ ↦ Λ 1 (Nat.succPNat (n + 1)) * ω (Nat.succPNat (n + 1)) t) =
        fun _ ↦ (1 : ℝ) := by
      ext n
      have hgt : (1 : ℕ+) < Nat.succPNat (n + 1) := by
        change 1 < n + 2
        omega
      have hne : Nat.succPNat (n + 1) ≠ 1 := h1ne _ hgt
      dsimp only [Λ, ω, ωIn]
      simp only [hgt, hne, and_self, ↓reduceIte]
      exact mul_inv_cancel₀ (pow_ne_zero _ two_ne_zero)
    rw [hconst] at ht0
    exact zero_ne_one (tendsto_nhds_unique ht0 tendsto_const_nhds)

end Papers.arxiv_2607_26167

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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.PNat.Interval
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Preliminaries and Finite-Truncation Identity for the Discrete OHS Equation

This module establishes the foundational definitions and finite-truncation weak identity for the
discrete Oort--Hulst--Safronov (Safronov--Dubovskii) coagulation equations on cluster sizes
$i \in \mathbb{N}_+$:
$$
  \frac{d\omega_i(t)}{dt}
  = \omega_{i-1}(t) \sum_{j=1}^{i-1} j\,\Lambda_{i-1,j}\,\omega_j(t)
  - \omega_i(t) \sum_{j=1}^{i} j\,\Lambda_{i,j}\,\omega_j(t)
  - \sum_{j=i}^{\infty} \Lambda_{i,j}\,\omega_i(t)\,\omega_j(t),
  \qquad \omega_i(0) = \omega_i^{\mathrm{in}}.
$$

## Main declarations

* `Papers.arxiv_2607_26167.moment`, `Papers.arxiv_2607_26167.totalMass`,
  `Papers.arxiv_2607_26167.totalClusterNumber`, `Papers.arxiv_2607_26167.FiniteMass`:
  $k$-th moment $M_k[\omega] = \sum_{i=1}^\infty i^k \omega_i$, total mass $M_1$, total cluster
  number $M_0$, and finite-mass summability.
* `Papers.arxiv_2607_26167.IsSymmetricNonnegKernel`, `Papers.arxiv_2607_26167.ohsRhs`,
  `Papers.arxiv_2607_26167.IsSolution`: symmetric nonnegative coagulation kernels, the right-hand
  side operator of the discrete OHS system, and locally absolutely continuous solutions on
  $[0, \infty)$.
* `Papers.arxiv_2607_26167.fluxCoeff`, `Papers.arxiv_2607_26167.IsSolution.partial_sum_eq`,
  `Papers.arxiv_2607_26167.fluxCoeff_asym_example`: the asymmetric discrete flux coefficient
  $\Phi_\psi(i, j) = (\psi_{i+1} - \psi_i) j - \psi_j$, the finite-truncation weak identity, and
  asymmetry of $\Phi_\psi$.
* `Papers.arxiv_2607_26167.exists_nondegenerate_isSolution`: concrete non-trivial solution witness
  confirming non-vacuity of the solution concept.

## Source correspondence

* `MA-DOHS-25JUL26.tex` (`arXiv:2607.26167v1`):
  * Section 2: `moment`, `totalMass`, `totalClusterNumber`.
  * Definition 2.1 (equations (1.1)–(1.2)): `ohsRhs`, `IsSolution`.
  * Lemma 2.1 (equation (2.2)): `fluxCoeff`, `IsSolution.partial_sum_eq` (see
    `WeakFormulation.lean` and `README.md#formalization-notes` for the integrability condition in
    Lemma 2.1).
  * Remark 2.1: `fluxCoeff_asym_example`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2607_26167

/-! ### Moments and Coagulation Kernels -/

/-- The $k$-th moment $M_k[\omega] = \sum_{i=1}^\infty i^k \omega_i$ of a cluster distribution
$\omega : \mathbb{N}_+ \to \mathbb{R}$. -/
noncomputable def moment (k : ℝ) (ω : ℕ+ → ℝ) : ℝ :=
  ∑' i : ℕ+, ((i : ℕ) : ℝ) ^ k * ω i

/-- Definitional unfolding of `moment`. -/
lemma moment_def (k : ℝ) (ω : ℕ+ → ℝ) :
    moment k ω = ∑' i : ℕ+, ((i : ℕ) : ℝ) ^ k * ω i := rfl

@[simp]
lemma moment_apply (k : ℝ) (ω : ℕ+ → ℝ) :
    moment k ω = ∑' i : ℕ+, ((i : ℕ) : ℝ) ^ k * ω i := rfl

/-- The total mass $M_1[\omega] = \sum_{i=1}^\infty i\,\omega_i$. -/
noncomputable def totalMass (ω : ℕ+ → ℝ) : ℝ :=
  ∑' i : ℕ+, ((i : ℕ) : ℝ) * ω i

/-- Definitional unfolding of `totalMass`. -/
lemma totalMass_def (ω : ℕ+ → ℝ) :
    totalMass ω = ∑' i : ℕ+, ((i : ℕ) : ℝ) * ω i := rfl

@[simp]
lemma totalMass_apply (ω : ℕ+ → ℝ) :
    totalMass ω = ∑' i : ℕ+, ((i : ℕ) : ℝ) * ω i := rfl

/-- The total cluster number $M_0[\omega] = \sum_{i=1}^\infty \omega_i$. -/
noncomputable def totalClusterNumber (ω : ℕ+ → ℝ) : ℝ :=
  ∑' i : ℕ+, ω i

/-- Definitional unfolding of `totalClusterNumber`. -/
lemma totalClusterNumber_def (ω : ℕ+ → ℝ) :
    totalClusterNumber ω = ∑' i : ℕ+, ω i := rfl

@[simp]
lemma totalClusterNumber_apply (ω : ℕ+ → ℝ) :
    totalClusterNumber ω = ∑' i : ℕ+, ω i := rfl

/-- Finiteness of the total mass $M_1[\omega] < \infty$ expressed via summability. -/
def FiniteMass (ω : ℕ+ → ℝ) : Prop :=
  Summable (fun i : ℕ+ ↦ ((i : ℕ) : ℝ) * ω i)

/-- Definitional unfolding of `FiniteMass`. -/
lemma finiteMass_def (ω : ℕ+ → ℝ) :
    FiniteMass ω ↔ Summable (fun i : ℕ+ ↦ ((i : ℕ) : ℝ) * ω i) := Iff.rfl

@[simp]
lemma finiteMass_iff (ω : ℕ+ → ℝ) :
    FiniteMass ω ↔ Summable (fun i : ℕ+ ↦ ((i : ℕ) : ℝ) * ω i) := Iff.rfl

/-- Finiteness of the second moment $M_2[\omega] < \infty$ expressed via summability. -/
def FiniteSecondMoment (ω : ℕ+ → ℝ) : Prop :=
  Summable (fun i : ℕ+ ↦ ((i : ℕ) : ℝ) ^ (2 : ℕ) * ω i)

/-- Definitional unfolding of `FiniteSecondMoment`. -/
lemma finiteSecondMoment_def (ω : ℕ+ → ℝ) :
    FiniteSecondMoment ω ↔ Summable (fun i : ℕ+ ↦ ((i : ℕ) : ℝ) ^ (2 : ℕ) * ω i) := Iff.rfl

@[simp]
lemma finiteSecondMoment_iff (ω : ℕ+ → ℝ) :
    FiniteSecondMoment ω ↔ Summable (fun i : ℕ+ ↦ ((i : ℕ) : ℝ) ^ (2 : ℕ) * ω i) := Iff.rfl

/-- A coagulation kernel $\Lambda : \mathbb{N}_+ \to \mathbb{N}_+ \to \mathbb{R}$ is symmetric
and nonnegative if $\Lambda_{i,j} \ge 0$ and $\Lambda_{i,j} = \Lambda_{j,i}$ for all
$i, j \in \mathbb{N}_+$. -/
def IsSymmetricNonnegKernel (Λ : ℕ+ → ℕ+ → ℝ) : Prop :=
  (∀ i j : ℕ+, 0 ≤ Λ i j) ∧ (∀ i j : ℕ+, Λ i j = Λ j i)

/-- Definitional unfolding of `IsSymmetricNonnegKernel`. -/
lemma isSymmetricNonnegKernel_def (Λ : ℕ+ → ℕ+ → ℝ) :
    IsSymmetricNonnegKernel Λ ↔ (∀ i j : ℕ+, 0 ≤ Λ i j) ∧ (∀ i j : ℕ+, Λ i j = Λ j i) := Iff.rfl

@[simp]
lemma isSymmetricNonnegKernel_iff (Λ : ℕ+ → ℕ+ → ℝ) :
    IsSymmetricNonnegKernel Λ ↔ (∀ i j : ℕ+, 0 ≤ Λ i j) ∧ (∀ i j : ℕ+, Λ i j = Λ j i) := Iff.rfl

lemma IsSymmetricNonnegKernel.nonneg {Λ : ℕ+ → ℕ+ → ℝ} (hΛ : IsSymmetricNonnegKernel Λ)
    (i j : ℕ+) : 0 ≤ Λ i j := hΛ.1 i j

lemma IsSymmetricNonnegKernel.symm {Λ : ℕ+ → ℕ+ → ℝ} (hΛ : IsSymmetricNonnegKernel Λ)
    (i j : ℕ+) : Λ i j = Λ j i := hΛ.2 i j

/-! ### Discrete Oort--Hulst--Safronov Dynamics and Solution Concept -/

/-- Predecessor in $\mathbb{N}_+$ for $i > 1$. -/
def pnatPred (i : ℕ+) (h : 1 < i) : ℕ+ :=
  ⟨(i : ℕ) - 1, Nat.sub_pos_of_lt h⟩

@[simp]
lemma pnatPred_add_one (k : ℕ+) (h : 1 < k + 1) :
    pnatPred (k + 1) h = k := by
  apply PNat.eq
  simp [pnatPred]

@[simp]
lemma pnatPred_succ_eq (i : ℕ+) (h : 1 < i) :
    pnatPred i h + 1 = i := by
  apply PNat.eq
  have hi : 1 < (i : ℕ) := h
  change (i : ℕ) - 1 + 1 = (i : ℕ)
  omega

/-- Gain term $\omega_{i-1} \sum_{j=1}^{i-1} j\,\Lambda_{i-1,j}\,\omega_j$ for $i \ge 2$,
vanishing at $i = 1$. -/
def gainSum (Λ : ℕ+ → ℕ+ → ℝ) (ω : ℕ+ → ℝ) (i : ℕ+) : ℝ :=
  if h : 1 < i then
    let m := pnatPred i h
    ω m * ∑ j ∈ Finset.Icc (1 : ℕ+) m, ((j : ℕ) : ℝ) * Λ m j * ω j
  else 0

@[simp]
lemma gainSum_one (Λ : ℕ+ → ℕ+ → ℝ) (ω : ℕ+ → ℝ) :
    gainSum Λ ω 1 = 0 := by
  simp [gainSum]

@[simp]
lemma gainSum_add_one (Λ : ℕ+ → ℕ+ → ℝ) (ω : ℕ+ → ℝ) (k : ℕ+) :
    gainSum Λ ω (k + 1) =
      ω k * ∑ j ∈ Finset.Icc (1 : ℕ+) k, ((j : ℕ) : ℝ) * Λ k j * ω j := by
  have hk : (1 : ℕ+) < k + 1 := by
    change 1 < (k : ℕ) + 1
    have := k.pos
    omega
  simp [gainSum, hk]

/-- Loss term $\omega_i \sum_{j=1}^{i} j\,\Lambda_{i,j}\,\omega_j$ due to an $i$-mer absorbing
a monomer from a fragmenting $j$-mer with $j \le i$. -/
def mergeLossSum (Λ : ℕ+ → ℕ+ → ℝ) (ω : ℕ+ → ℝ) (i : ℕ+) : ℝ :=
  ω i * ∑ j ∈ Finset.Icc (1 : ℕ+) i, ((j : ℕ) : ℝ) * Λ i j * ω j

@[simp]
lemma mergeLossSum_apply (Λ : ℕ+ → ℕ+ → ℝ) (ω : ℕ+ → ℝ) (i : ℕ+) :
    mergeLossSum Λ ω i =
      ω i * ∑ j ∈ Finset.Icc (1 : ℕ+) i, ((j : ℕ) : ℝ) * Λ i j * ω j := rfl

/-- Fragmentation loss term $\sum_{j=i}^\infty \Lambda_{i,j}\,\omega_i\,\omega_j$ due to an
$i$-mer colliding with a larger $j$-mer ($j \ge i$). -/
noncomputable def fragLossSum (Λ : ℕ+ → ℕ+ → ℝ) (ω : ℕ+ → ℝ) (i : ℕ+) : ℝ :=
  ∑' j : ℕ+, if i ≤ j then Λ i j * ω i * ω j else 0

@[simp]
lemma fragLossSum_apply (Λ : ℕ+ → ℕ+ → ℝ) (ω : ℕ+ → ℝ) (i : ℕ+) :
    fragLossSum Λ ω i = ∑' j : ℕ+, if i ≤ j then Λ i j * ω i * ω j else 0 := rfl

/-- Right-hand side of the discrete Oort--Hulst--Safronov equation for cluster size $i$ at
time $t$. -/
noncomputable def ohsRhs (Λ : ℕ+ → ℕ+ → ℝ) (ω : ℕ+ → ℝ → ℝ) (i : ℕ+) (t : ℝ) : ℝ :=
  gainSum Λ (fun k ↦ ω k t) i - mergeLossSum Λ (fun k ↦ ω k t) i -
    fragLossSum Λ (fun k ↦ ω k t) i

@[simp]
lemma ohsRhs_apply (Λ : ℕ+ → ℕ+ → ℝ) (ω : ℕ+ → ℝ → ℝ) (i : ℕ+) (t : ℝ) :
    ohsRhs Λ ω i t =
      gainSum Λ (fun k ↦ ω k t) i - mergeLossSum Λ (fun k ↦ ω k t) i -
        fragLossSum Λ (fun k ↦ ω k t) i := rfl

/-- A family $(\omega_i(t))_{i \in \mathbb{N}_+,\, t \ge 0}$ of nonnegative real numbers is a
solution to the discrete Oort--Hulst--Safronov coagulation equations with kernel $\Lambda$ and
initial data $\omega^{\mathrm{in}}$ if each $t \mapsto \omega_i(t)$ is locally absolutely
continuous on $[0, \infty)$, the loss terms are locally integrable on $[0, T]$ for every $T \ge 0$,
the differential equation holds Lebesgue-a.e. on $[0, \infty)$, and
$\omega_i(0) = \omega_i^{\mathrm{in}}$. -/
structure IsSolution (Λ : ℕ+ → ℕ+ → ℝ) (ωIn : ℕ+ → ℝ) (ω : ℕ+ → ℝ → ℝ) : Prop where
  /-- Nonnegativity of cluster concentrations for all $i \in \mathbb{N}_+$ and $t \ge 0$. -/
  nonneg : ∀ (i : ℕ+) (t : ℝ), 0 ≤ t → 0 ≤ ω i t
  /-- Local absolute continuity of $t \mapsto \omega_i(t)$ on $[0, T]$ for every $T \ge 0$. -/
  loc_ac : ∀ (i : ℕ+) (T : ℝ), 0 ≤ T → AbsolutelyContinuousOnInterval (ω i) 0 T
  /-- Summability of the fragmentation tail series for every $i \in \mathbb{N}_+$ and $t \ge 0$. -/
  summable_frag : ∀ (i : ℕ+) (t : ℝ), 0 ≤ t →
    Summable (fun j : ℕ+ ↦ if i ≤ j then Λ i j * ω j t else 0)
  /-- Local integrability of the combined loss terms on $[0, T]$ for every $i \in \mathbb{N}_+$
  and $T \ge 0$. -/
  loc_integrable : ∀ (i : ℕ+) (T : ℝ), 0 ≤ T →
    IntegrableOn (fun s ↦ mergeLossSum Λ (fun k ↦ ω k s) i +
      fragLossSum Λ (fun k ↦ ω k s) i) (Set.Icc 0 T)
  /-- The discrete OHS differential equation holds for Lebesgue-a.e. $t \in [0, \infty)$. -/
  ae_hasDerivAt : ∀ i : ℕ+, ∀ᵐ t ∂(volume.restrict (Set.Ici (0 : ℝ))),
    HasDerivAt (ω i) (ohsRhs Λ ω i t) t
  /-- Initial condition $\omega_i(0) = \omega_i^{\mathrm{in}}$ for all $i \in \mathbb{N}_+$. -/
  initial : ∀ i : ℕ+, ω i 0 = ωIn i

lemma continuousOn_finset_sum_pnat {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    {t : Set ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | @insert a s ha ih =>
    have h1 : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x
      rw [Finset.sum_insert ha]
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

lemma IsSolution.initial_nonneg {Λ : ℕ+ → ℕ+ → ℝ} {ωIn : ℕ+ → ℝ} {ω : ℕ+ → ℝ → ℝ}
    (hω : IsSolution Λ ωIn ω) (i : ℕ+) : 0 ≤ ωIn i := by
  rw [← hω.initial i]
  exact hω.nonneg i 0 le_rfl

lemma IsSolution.continuousOn {Λ : ℕ+ → ℕ+ → ℝ} {ωIn : ℕ+ → ℝ} {ω : ℕ+ → ℝ → ℝ}
    (hω : IsSolution Λ ωIn ω) (i : ℕ+) {T : ℝ} (hT : 0 ≤ T) :
    ContinuousOn (ω i) (Set.Icc 0 T) := by
  have h := (hω.loc_ac i T hT).continuousOn
  rwa [Set.uIcc_of_le hT] at h

lemma IsSolution.summable_fragLoss {Λ : ℕ+ → ℕ+ → ℝ} {ωIn : ℕ+ → ℝ} {ω : ℕ+ → ℝ → ℝ}
    (hω : IsSolution Λ ωIn ω) (i : ℕ+) {t : ℝ} (ht : 0 ≤ t) :
    Summable (fun j : ℕ+ ↦ if i ≤ j then Λ i j * ω i t * ω j t else 0) := by
  have hs := (hω.summable_frag i t ht).mul_left (ω i t)
  refine hs.congr fun j ↦ ?_
  split_ifs <;> ring

lemma IsSolution.integrableOn_mergeLoss {Λ : ℕ+ → ℕ+ → ℝ} {ωIn : ℕ+ → ℝ} {ω : ℕ+ → ℝ → ℝ}
    (hΛ : IsSymmetricNonnegKernel Λ) (hω : IsSolution Λ ωIn ω) (i : ℕ+) {T : ℝ} (hT : 0 ≤ T) :
    IntegrableOn (fun s ↦ mergeLossSum Λ (fun k ↦ ω k s) i) (Set.Icc 0 T) := by
  have htot := hω.loc_integrable i T hT
  have hm : AEStronglyMeasurable (fun s ↦ mergeLossSum Λ (fun k ↦ ω k s) i)
      (volume.restrict (Set.Icc 0 T)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Icc
    refine (hω.continuousOn i hT).mul (continuousOn_finset_sum_pnat _ _ fun j _ ↦ ?_)
    exact continuousOn_const.mul (hω.continuousOn j hT)
  refine htot.mono' hm ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  have h1 : 0 ≤ mergeLossSum Λ (fun k ↦ ω k s) i := by
    refine mul_nonneg (hω.nonneg i s hs.1) (Finset.sum_nonneg fun j _ ↦ ?_)
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hΛ.nonneg i j)) (hω.nonneg j s hs.1)
  have h2 : 0 ≤ fragLossSum Λ (fun k ↦ ω k s) i := by
    refine tsum_nonneg fun j ↦ ?_
    split_ifs
    · exact mul_nonneg (mul_nonneg (hΛ.nonneg i j) (hω.nonneg i s hs.1)) (hω.nonneg j s hs.1)
    · exact le_rfl
  rw [Real.norm_of_nonneg h1]
  linarith

lemma IsSolution.integrableOn_fragLoss {Λ : ℕ+ → ℕ+ → ℝ} {ωIn : ℕ+ → ℝ} {ω : ℕ+ → ℝ → ℝ}
    (hΛ : IsSymmetricNonnegKernel Λ) (hω : IsSolution Λ ωIn ω) (i : ℕ+) {T : ℝ} (hT : 0 ≤ T) :
    IntegrableOn (fun s ↦ fragLossSum Λ (fun k ↦ ω k s) i) (Set.Icc 0 T) := by
  have htot := hω.loc_integrable i T hT
  have hmerge := hω.integrableOn_mergeLoss hΛ i hT
  exact (htot.sub hmerge).congr_fun (fun s _ ↦ add_sub_cancel_left _ _) measurableSet_Icc

lemma IsSolution.integrableOn_gainSum {Λ : ℕ+ → ℕ+ → ℝ} {ωIn : ℕ+ → ℝ} {ω : ℕ+ → ℝ → ℝ}
    (hΛ : IsSymmetricNonnegKernel Λ) (hω : IsSolution Λ ωIn ω) (i : ℕ+) {T : ℝ} (hT : 0 ≤ T) :
    IntegrableOn (fun s ↦ gainSum Λ (fun k ↦ ω k s) i) (Set.Icc 0 T) := by
  by_cases hi : 1 < i
  · have heq : (fun s ↦ gainSum Λ (fun k ↦ ω k s) i) =
        (fun s ↦ mergeLossSum Λ (fun k ↦ ω k s) (pnatPred i hi)) := by
      ext s
      simp [gainSum, hi]
    rw [heq]
    exact hω.integrableOn_mergeLoss hΛ (pnatPred i hi) hT
  · have heq : (fun s ↦ gainSum Λ (fun k ↦ ω k s) i) = fun _ ↦ (0 : ℝ) := by
      ext s
      simp [gainSum, hi]
    rw [heq]
    exact integrableOn_zero

lemma IsSolution.intervalIntegrable_ohsRhs {Λ : ℕ+ → ℕ+ → ℝ} {ωIn : ℕ+ → ℝ} {ω : ℕ+ → ℝ → ℝ}
    (hΛ : IsSymmetricNonnegKernel Λ) (hω : IsSolution Λ ωIn ω) (i : ℕ+) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (ohsRhs Λ ω i) volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht]
  exact ((hω.integrableOn_gainSum hΛ i ht).sub (hω.integrableOn_mergeLoss hΛ i ht)).sub
    (hω.integrableOn_fragLoss hΛ i ht)

/-- Integral form of the coordinate ODE: for every $i \in \mathbb{N}_+$ and $t \ge 0$,
$\omega_i(t) = \omega_i^{\mathrm{in}} + \int_0^t \mathrm{RHS}_i(s)\,ds$. -/
theorem IsSolution.eq_initial_add_integral {Λ : ℕ+ → ℕ+ → ℝ} {ωIn : ℕ+ → ℝ} {ω : ℕ+ → ℝ → ℝ}
    (hω : IsSolution Λ ωIn ω) (i : ℕ+) {t : ℝ} (ht : 0 ≤ t) :
    ω i t = ωIn i + ∫ s in (0 : ℝ)..t, ohsRhs Λ ω i s := by
  have hac := hω.loc_ac i t ht
  have hae : ∀ᵐ s, s ∈ Set.uIoc 0 t → HasDerivAt (ω i) (ohsRhs Λ ω i s) s := by
    rw [Set.uIoc_of_le ht]
    have h1 := ae_restrict_iff' measurableSet_Ici |>.mp (hω.ae_hasDerivAt i)
    filter_upwards [h1] with s hs hmem
    exact hs (le_of_lt hmem.1)
  have hftc := hac.integral_eq_sub_of_ae_hasDerivAt hae
  rw [hftc, hω.initial i]
  ring

/-! ### Discrete Flux Coefficient and Finite-Truncation Identity -/

/-- The discrete flux coefficient $\Phi_\psi(i, j) = (\psi_{i+1} - \psi_i)\,j - \psi_j$
for $i, j \in \mathbb{N}_+$. -/
def fluxCoeff (ψ : ℕ+ → ℝ) (i j : ℕ+) : ℝ :=
  (ψ (i + 1) - ψ i) * ((j : ℕ) : ℝ) - ψ j

/-- Definitional unfolding of `fluxCoeff`. -/
lemma fluxCoeff_def (ψ : ℕ+ → ℝ) (i j : ℕ+) :
    fluxCoeff ψ i j = (ψ (i + 1) - ψ i) * ((j : ℕ) : ℝ) - ψ j := rfl

@[simp]
lemma fluxCoeff_apply (ψ : ℕ+ → ℝ) (i j : ℕ+) :
    fluxCoeff ψ i j = (ψ (i + 1) - ψ i) * ((j : ℕ) : ℝ) - ψ j := rfl

/-- Asymmetry of the discrete flux coefficient: $\Phi_\psi(2, 1) \ne \Phi_\psi(1, 2)$ in general,
in contrast to the symmetric Smoluchowski flux $\psi(x+y) - \psi(x) - \psi(y)$. -/
theorem fluxCoeff_asym_example :
    let ψ : ℕ+ → ℝ := fun i ↦ if i = 1 then 1 else 0
    fluxCoeff ψ 2 1 ≠ fluxCoeff ψ 1 2 := by
  intro ψ
  have h21 : fluxCoeff ψ 2 1 = -1 := by
    have h3 : (2 + 1 : ℕ+) ≠ 1 := by decide
    have h2 : (2 : ℕ+) ≠ 1 := by decide
    simp [fluxCoeff, ψ, h3, h2]
  have h12 : fluxCoeff ψ 1 2 = -2 := by
    have h2 : (1 + 1 : ℕ+) ≠ 1 := by decide
    have h12' : (2 : ℕ+) ≠ 1 := by decide
    simp [fluxCoeff, ψ, h2, h12']
  rw [h21, h12]
  norm_num

/-! #### Series Helpers over `ℕ+` -/

lemma summable_and_tsum_le_of_sum_Icc_le {f : ℕ+ → ℝ} (hf : ∀ j : ℕ+, 0 ≤ f j)
    {C : ℝ} (hC : ∀ M : ℕ+, ∑ j ∈ Finset.Icc (1 : ℕ+) M, f j ≤ C) :
    Summable f ∧ ∑' j : ℕ+, f j ≤ C := by
  let g : ℕ → ℝ := fun n ↦ if h : 0 < n then f ⟨n, h⟩ else 0
  have hg_nonneg : ∀ n : ℕ, 0 ≤ g n := by
    intro n
    dsimp only [g]
    split_ifs with h
    · exact hf ⟨n, h⟩
    · exact le_rfl
  have hg_bound : ∀ n : ℕ, ∑ k ∈ Finset.range n, g k ≤ C := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [Finset.range_zero, Finset.sum_empty]
      have h1 := hC 1
      have h0 : 0 ≤ ∑ j ∈ Finset.Icc (1 : ℕ+) 1, f j := Finset.sum_nonneg fun j _ ↦ hf j
      linarith
    · let M : ℕ+ := ⟨n, hn⟩
      have hsum : ∑ k ∈ Finset.range n, g k ≤ ∑ j ∈ Finset.Icc (1 : ℕ+) M, f j := by
        rcases n with _ | m
        · omega
        · rw [Finset.sum_range_succ']
          have hg0 : g 0 = 0 := by simp [g]
          rw [hg0, add_zero]
          have hsub : (Finset.range m).image Nat.succPNat ⊆ Finset.Icc (1 : ℕ+) M := by
            intro x hx
            rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
            rw [Finset.mem_range] at hk
            rw [Finset.mem_Icc]
            refine ⟨one_le, ?_⟩
            change k + 1 ≤ m + 1
            omega
          calc ∑ k ∈ Finset.range m, g (k + 1)
              = ∑ x ∈ (Finset.range m).image Nat.succPNat, f x := by
                rw [Finset.sum_image (fun a _ b _ h ↦ Nat.succPNat_inj.mp h)]
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                have hk : (⟨k + 1, Nat.succ_pos k⟩ : ℕ+) = Nat.succPNat k := PNat.eq rfl
                simp [g, hk]
            _ ≤ ∑ j ∈ Finset.Icc (1 : ℕ+) M, f j :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ hf j
      exact le_trans hsum (hC M)
  have hg_sum : Summable g := summable_of_sum_range_le hg_nonneg hg_bound
  have hg_le : ∑' n : ℕ, g n ≤ C := hg_sum.tsum_le_of_sum_range_le hg_bound
  have hequiv : (fun j : ℕ+ ↦ g (j : ℕ)) = f := by
    ext j
    have hj : (⟨(j : ℕ), j.pos⟩ : ℕ+) = j := PNat.eq rfl
    simp [g, j.pos, hj]
  have hf_sum : Summable f := by
    rw [← hequiv]
    exact hg_sum.comp_injective PNat.coe_injective
  have hf_le : ∑' j : ℕ+, f j ≤ C := by
    rw [← hequiv]
    calc ∑' j : ℕ+, g (j : ℕ) ≤ ∑' n : ℕ, g n :=
          tsum_comp_le_tsum_of_inj hg_sum hg_nonneg PNat.coe_injective
      _ ≤ C := hg_le
  exact ⟨hf_sum, hf_le⟩

lemma tendsto_sum_Icc_pnat {f : ℕ+ → ℝ} (hf : Summable f) :
    Tendsto (fun M : ℕ+ ↦ ∑ j ∈ Finset.Icc (1 : ℕ+) M, f j) atTop (𝓝 (∑' j : ℕ+, f j)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨s, hs⟩ := Metric.tendsto_atTop.mp hf.hasSum (ε / 2) (half_pos hε)
  let M : ℕ+ := s.sup id
  refine ⟨M, fun N hN ↦ ?_⟩
  have hsub : s ⊆ Finset.Icc (1 : ℕ+) N := by
    intro x hx
    rw [Finset.mem_Icc]
    exact ⟨one_le, le_trans (Finset.le_sup (f := id) hx) hN⟩
  have h1 := hs (Finset.Icc (1 : ℕ+) N) hsub
  linarith [half_lt_self hε]

private lemma integrableOn_finset_sum_pnat {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    {E : Set ℝ} (hf : ∀ i ∈ s, IntegrableOn (f i) E) :
    IntegrableOn (fun x ↦ ∑ i ∈ s, f i x) E := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x
      rw [Finset.sum_insert ha]
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma setIntegral_finset_sum_pnat {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    {E : Set ℝ} (hf : ∀ i ∈ s, IntegrableOn (f i) E) :
    ∫ x in E, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in E, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrableOn_finset_sum_pnat s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]
    rw [ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-! #### Algebraic Rearrangement and Finite-Truncation Identity -/

private lemma partial_sum_ohsRhs_eq {Λ : ℕ+ → ℕ+ → ℝ} (hΛ : IsSymmetricNonnegKernel Λ)
    {ω : ℕ+ → ℝ}
    (hfrag : ∀ i : ℕ+, Summable (fun j : ℕ+ ↦ if i ≤ j then Λ i j * ω i * ω j else 0))
    (ψ : ℕ+ → ℝ) (N : ℕ+) :
    ∑ i ∈ Finset.Icc (1 : ℕ+) N, ψ i *
        (gainSum Λ ω i - mergeLossSum Λ ω i - fragLossSum Λ ω i) =
      (∑ i ∈ Finset.Ico (1 : ℕ+) N, ∑ j ∈ Finset.Icc (1 : ℕ+) i,
          fluxCoeff ψ i j * Λ i j * ω i * ω j) -
        ψ N * mergeLossSum Λ ω N -
        ∑ i ∈ Finset.Icc (1 : ℕ+) N, ψ i *
          (∑' j : ℕ+, if N ≤ j then Λ i j * ω i * ω j else 0) := by
  have hsplit :
      ∑ i ∈ Finset.Icc (1 : ℕ+) N, ψ i *
          (gainSum Λ ω i - mergeLossSum Λ ω i - fragLossSum Λ ω i) =
        (∑ i ∈ Finset.Icc (1 : ℕ+) N, ψ i * gainSum Λ ω i) -
        (∑ i ∈ Finset.Icc (1 : ℕ+) N, ψ i * mergeLossSum Λ ω i) -
        (∑ i ∈ Finset.Icc (1 : ℕ+) N, ψ i * fragLossSum Λ ω i) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  have hgain :
      ∑ i ∈ Finset.Icc (1 : ℕ+) N, ψ i * gainSum Λ ω i =
        ∑ i ∈ Finset.Ico (1 : ℕ+) N, ψ (i + 1) * mergeLossSum Λ ω i := by
    have h1 : (1 : ℕ+) ∈ Finset.Icc (1 : ℕ+) N := Finset.left_mem_Icc.mpr one_le
    rw [← Finset.add_sum_erase _ _ h1, gainSum_one, mul_zero, zero_add]
    refine Finset.sum_bij (fun i hi ↦ pnatPred i (by
        have hmem := Finset.mem_Icc.mp (Finset.mem_of_mem_erase hi)
        have hne : (i : ℕ) ≠ 1 := by exact_mod_cast Finset.ne_of_mem_erase hi
        have h1le : 1 ≤ (i : ℕ) := hmem.1
        change 1 < (i : ℕ)
        omega)) ?_ ?_ ?_ ?_
    · intro i hi
      have hmem := Finset.mem_Icc.mp (Finset.mem_of_mem_erase hi)
      have hne : (i : ℕ) ≠ 1 := by exact_mod_cast Finset.ne_of_mem_erase hi
      rw [Finset.mem_Ico]
      refine ⟨one_le, ?_⟩
      change (i : ℕ) - 1 < (N : ℕ)
      have h1le : 1 ≤ (i : ℕ) := hmem.1
      have hiN : (i : ℕ) ≤ (N : ℕ) := hmem.2
      omega
    · intro i₁ hi₁ i₂ hi₂ h
      have h1le₁ : 1 ≤ (i₁ : ℕ) := (Finset.mem_Icc.mp (Finset.mem_of_mem_erase hi₁)).1
      have hne₁ : (i₁ : ℕ) ≠ 1 := by exact_mod_cast Finset.ne_of_mem_erase hi₁
      have h1le₂ : 1 ≤ (i₂ : ℕ) := (Finset.mem_Icc.mp (Finset.mem_of_mem_erase hi₂)).1
      have hne₂ : (i₂ : ℕ) ≠ 1 := by exact_mod_cast Finset.ne_of_mem_erase hi₂
      have hv : (i₁ : ℕ) - 1 = (i₂ : ℕ) - 1 := congrArg PNat.val h
      apply PNat.eq
      omega
    · intro k hk
      rw [Finset.mem_Ico] at hk
      refine ⟨k + 1, Finset.mem_erase.mpr ⟨?_, Finset.mem_Icc.mpr ⟨one_le, ?_⟩⟩, ?_⟩
      · intro heq
        have hv : (k : ℕ) + 1 = 1 := congrArg PNat.val heq
        have := k.pos
        omega
      · change (k : ℕ) + 1 ≤ (N : ℕ)
        have hkN : (k : ℕ) < (N : ℕ) := hk.2
        omega
      · exact pnatPred_add_one k _
    · intro i hi
      have hmem := Finset.mem_Icc.mp (Finset.mem_of_mem_erase hi)
      have hne : (i : ℕ) ≠ 1 := by exact_mod_cast Finset.ne_of_mem_erase hi
      have h1le : 1 ≤ (i : ℕ) := hmem.1
      have hlt : (1 : ℕ+) < i := by
        change 1 < (i : ℕ)
        omega
      simp only [gainSum, hlt, dite_true, pnatPred_succ_eq, mergeLossSum_apply]
  have hmerge :
      ∑ i ∈ Finset.Icc (1 : ℕ+) N, ψ i * mergeLossSum Λ ω i =
        (∑ i ∈ Finset.Ico (1 : ℕ+) N, ψ i * mergeLossSum Λ ω i) + ψ N * mergeLossSum Λ ω N := by
    have hN : N ∈ Finset.Icc (1 : ℕ+) N := Finset.right_mem_Icc.mpr one_le
    rw [← Finset.sum_erase_add _ _ hN]
    congr 1
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext x
    simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_Ico]
    exact ⟨fun ⟨hne, h1, hle⟩ ↦ ⟨h1, lt_of_le_of_ne hle hne⟩,
      fun ⟨h1, hlt⟩ ↦ ⟨ne_of_lt hlt, h1, le_of_lt hlt⟩⟩
  have hcomb :
      (∑ i ∈ Finset.Ico (1 : ℕ+) N, ψ (i + 1) * mergeLossSum Λ ω i) -
        (∑ i ∈ Finset.Ico (1 : ℕ+) N, ψ i * mergeLossSum Λ ω i) =
      (∑ i ∈ Finset.Ico (1 : ℕ+) N, ∑ j ∈ Finset.Icc (1 : ℕ+) i,
          fluxCoeff ψ i j * Λ i j * ω i * ω j) +
        ∑ i ∈ Finset.Ico (1 : ℕ+) N, ∑ j ∈ Finset.Icc (1 : ℕ+) i,
          ψ j * Λ i j * ω i * ω j := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    simp only [mergeLossSum_apply, Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [fluxCoeff_apply]
    ring
  have hswap :
      (∑ i ∈ Finset.Ico (1 : ℕ+) N, ∑ j ∈ Finset.Icc (1 : ℕ+) i,
          ψ j * Λ i j * ω i * ω j) =
      ∑ i ∈ Finset.Ico (1 : ℕ+) N, ∑ j ∈ Finset.Ico i N,
          ψ i * Λ i j * ω i * ω j := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_Icc] at hp ⊢
      exact ⟨⟨hp.2.1, lt_of_le_of_lt hp.2.2 hp.1.2⟩, ⟨hp.2.2, hp.1.2⟩⟩
    · intro p₁ _ p₂ _ h
      have h1 : p₁.2 = p₂.2 := congrArg Sigma.fst h
      have h2 : p₁.1 = p₂.1 := congrArg Sigma.snd h
      exact Sigma.ext h2 (heq_of_eq h1)
    · intro q hq
      simp only [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_Icc] at hq ⊢
      exact ⟨⟨q.2, q.1⟩, ⟨⟨le_trans hq.1.1 hq.2.1, hq.2.2⟩, ⟨hq.1.1, hq.2.1⟩⟩, rfl⟩
    · intro p _
      dsimp only
      rw [hΛ.symm p.2 p.1]
      ring
  have hfragSplit :
      (∑ i ∈ Finset.Icc (1 : ℕ+) N, ψ i * fragLossSum Λ ω i) =
        (∑ i ∈ Finset.Ico (1 : ℕ+) N, ∑ j ∈ Finset.Ico i N,
          ψ i * Λ i j * ω i * ω j) +
        ∑ i ∈ Finset.Icc (1 : ℕ+) N, ψ i *
          (∑' j : ℕ+, if N ≤ j then Λ i j * ω i * ω j else 0) := by
    have h1 :
        ∑ i ∈ Finset.Icc (1 : ℕ+) N, ψ i * fragLossSum Λ ω i =
          (∑ i ∈ Finset.Icc (1 : ℕ+) N, ψ i *
            (∑ j ∈ Finset.Ico i N, Λ i j * ω i * ω j)) +
          ∑ i ∈ Finset.Icc (1 : ℕ+) N, ψ i *
            (∑' j : ℕ+, if N ≤ j then Λ i j * ω i * ω j else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hiN : i ≤ N := (Finset.mem_Icc.mp hi).2
      rw [← mul_add]
      congr 1
      have hsum := (hfrag i).sum_add_tsum_compl (s := Finset.Ico i N)
      rw [fragLossSum_apply, ← hsum]
      congr 1
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hij := (Finset.mem_Ico.mp hj).1
        split_ifs
        rfl
      · have hcompl := tsum_subtype (Finset.Ico i N : Set ℕ+)ᶜ
          (fun j ↦ if i ≤ j then Λ i j * ω i * ω j else 0)
        rw [hcompl]
        refine tsum_congr fun j ↦ ?_
        by_cases hj : j ∈ Finset.Ico i N
        · rw [Finset.mem_Ico] at hj
          have hnotNj : ¬(N ≤ j) := not_le.mpr hj.2
          have hnotmem : j ∉ (Finset.Ico i N : Set ℕ+)ᶜ := by simp [hj]
          rw [Set.indicator_of_notMem hnotmem]
          split_ifs
          rfl
        · have hmem : j ∈ (Finset.Ico i N : Set ℕ+)ᶜ := hj
          rw [Set.indicator_of_mem hmem]
          rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hj
          rcases hj with hij | hNj
          · have hnotNj : ¬(N ≤ j) := not_le.mpr (lt_of_lt_of_le hij hiN)
            have hnotij : ¬(i ≤ j) := not_le.mpr hij
            split_ifs
            rfl
          · have hij : i ≤ j := le_trans hiN hNj
            split_ifs
            rfl
    rw [h1]
    congr 1
    have hN : N ∈ Finset.Icc (1 : ℕ+) N := Finset.right_mem_Icc.mpr one_le
    rw [← Finset.sum_erase_add _ _ hN]
    simp only [Finset.Ico_self, Finset.sum_empty, mul_zero, add_zero]
    refine Finset.sum_congr ?_ (fun _ _ ↦ by simp only [Finset.mul_sum, mul_assoc])
    ext x
    simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_Ico]
    exact ⟨fun ⟨hne, h1, hle⟩ ↦ ⟨h1, lt_of_le_of_ne hle hne⟩,
      fun ⟨h1, hlt⟩ ↦ ⟨ne_of_lt hlt, h1, le_of_lt hlt⟩⟩
  rw [hsplit, hgain, hmerge, hfragSplit]
  rw [← sub_sub, ← sub_sub, hcomb, hswap]
  ring

/-- **Finite-truncation weak identity**: for every $N \in \mathbb{N}_+$, arbitrary test weights
$\psi : \mathbb{N}_+ \to \mathbb{R}$, and $t \ge 0$,
$$
  \sum_{i=1}^N \psi_i \omega_i(t) - \sum_{i=1}^N \psi_i \omega_i^{\mathrm{in}}
  = \int_0^t \left(
    \sum_{1 \le j \le i < N} \Phi_\psi(i,j)\,\Lambda_{i,j}\,\omega_i(s)\,\omega_j(s)
    - \psi_N\,\omega_N(s)\sum_{j=1}^N j\,\Lambda_{N,j}\,\omega_j(s)
    - \sum_{i=1}^N \psi_i \sum_{j=N}^\infty \Lambda_{i,j}\,\omega_i(s)\,\omega_j(s)
  \right) ds.
$$
This identity requires no integrability beyond Definition 2.1 and underlies both mass bounds
and the full weak formulation. -/
theorem IsSolution.partial_sum_eq {Λ : ℕ+ → ℕ+ → ℝ} {ωIn : ℕ+ → ℝ} {ω : ℕ+ → ℝ → ℝ}
    (hΛ : IsSymmetricNonnegKernel Λ) (hω : IsSolution Λ ωIn ω) (ψ : ℕ+ → ℝ) (N : ℕ+)
    {t : ℝ} (ht : 0 ≤ t) :
    (∑ i ∈ Finset.Icc (1 : ℕ+) N, ψ i * ω i t) -
      (∑ i ∈ Finset.Icc (1 : ℕ+) N, ψ i * ωIn i) =
    ∫ s in (0 : ℝ)..t,
      ((∑ i ∈ Finset.Ico (1 : ℕ+) N, ∑ j ∈ Finset.Icc (1 : ℕ+) i,
          fluxCoeff ψ i j * Λ i j * ω i s * ω j s) -
        ψ N * mergeLossSum Λ (fun k ↦ ω k s) N -
        ∑ i ∈ Finset.Icc (1 : ℕ+) N, ψ i *
          (∑' j : ℕ+, if N ≤ j then Λ i j * ω i s * ω j s else 0)) := by
  have hcoord :
      (∑ i ∈ Finset.Icc (1 : ℕ+) N, ψ i * ω i t) -
        (∑ i ∈ Finset.Icc (1 : ℕ+) N, ψ i * ωIn i) =
      ∑ i ∈ Finset.Icc (1 : ℕ+) N, ∫ s in (0 : ℝ)..t, ψ i * ohsRhs Λ ω i s := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hω.eq_initial_add_integral i ht, intervalIntegral.integral_const_mul]
    ring
  simp_rw [intervalIntegral.integral_of_le ht] at hcoord ⊢
  rw [hcoord, ← setIntegral_finset_sum_pnat _ _ fun i _ ↦
    (((hω.intervalIntegrable_ohsRhs hΛ i ht).const_mul (ψ i)).1)]
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
  simp only [ohsRhs_apply]
  exact partial_sum_ohsRhs_eq hΛ (fun i ↦ hω.summable_fragLoss i (le_of_lt hs.1)) ψ N

/-! ### Non-Vacuity Witness: Exact Solution for Dimer-Forming Monomer Kernel -/

/-- Concrete coagulation kernel $\Lambda_{1,1} = 1$ and $\Lambda_{i,j} = 0$ otherwise. -/
def monomerKernel (i j : ℕ+) : ℝ :=
  if i = 1 ∧ j = 1 then 1 else 0

/-- Exact solution $\omega_1(t) = (1 + 2t)^{-1}$, $\omega_2(t) = t(1 + 2t)^{-1}$, and
$\omega_i(t) = 0$ ($i \ge 3$) for `monomerKernel` with initial monomer concentration
$\omega_1^{\mathrm{in}} = 1$. -/
noncomputable def monomerSolution (i : ℕ+) (t : ℝ) : ℝ :=
  if i = 1 then 1 / (1 + 2 * t)
  else if i = 2 then t / (1 + 2 * t)
  else 0

/-- Non-vacuity witness: `monomerSolution` is a genuine time-dependent `IsSolution` for
`monomerKernel` with finite positive initial mass $M_1^{\mathrm{in}} = 1$. -/
theorem exists_nondegenerate_isSolution :
    ∃ (Λ : ℕ+ → ℕ+ → ℝ) (ωIn : ℕ+ → ℝ) (ω : ℕ+ → ℝ → ℝ),
      IsSymmetricNonnegKernel Λ ∧
      IsSolution Λ ωIn ω ∧
      FiniteMass ωIn ∧
      totalMass ωIn = 1 ∧
      ω 1 1 ≠ ωIn 1 := by
  refine ⟨monomerKernel, fun i ↦ monomerSolution i 0, monomerSolution, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
    · dsimp only [monomerKernel]
      split_ifs <;> norm_num
    · dsimp only [monomerKernel]
      by_cases h1 : i = 1 <;> by_cases h2 : j = 1 <;> simp [h1, h2]
  · refine ⟨?_, ?_, ?_, ?_, ?_, fun _ ↦ rfl⟩
    · intro i t ht
      dsimp only [monomerSolution]
      split_ifs
      · positivity
      · positivity
      · exact le_rfl
    · intro i T hT
      by_cases hi1 : i = 1
      · have hfun : monomerSolution i = fun x ↦ 1 / (1 + 2 * x) := by
          ext x; simp [monomerSolution, hi1]
        rw [hfun]
        refine ContDiffOn.absolutelyContinuousOnInterval ?_
        refine (contDiffOn_const.div (contDiffOn_const.add (contDiffOn_const.mul contDiffOn_id))
          fun x hx ↦ ?_)
        rw [Set.uIcc_of_le hT] at hx
        linarith [hx.1]
      · by_cases hi2 : i = 2
        · have hfun : monomerSolution i = fun x ↦ x / (1 + 2 * x) := by
            ext x; simp [monomerSolution, hi2]
          rw [hfun]
          refine ContDiffOn.absolutelyContinuousOnInterval ?_
          refine (contDiffOn_id.div (contDiffOn_const.add (contDiffOn_const.mul contDiffOn_id))
            fun x hx ↦ ?_)
          rw [Set.uIcc_of_le hT] at hx
          linarith [hx.1]
        · have hfun : monomerSolution i = fun _ ↦ (0 : ℝ) := by
            ext x; simp [monomerSolution, hi1, hi2]
          rw [hfun]
          exact (contDiffOn_const (c := (0 : ℝ))).absolutelyContinuousOnInterval
    · intro i t _
      refine summable_of_ne_finset_zero (s := {(1 : ℕ+)}) fun j hj ↦ ?_
      rw [Finset.mem_singleton] at hj
      simp [monomerKernel, hj]
    · intro i T hT
      refine ContinuousOn.integrableOn_Icc ?_
      have hcont : ∀ (k : ℕ+), ContinuousOn (monomerSolution k) (Set.Icc 0 T) := by
        intro k
        by_cases hk1 : k = 1
        · have hfun : monomerSolution k = fun x ↦ 1 / (1 + 2 * x) := by
            ext x; simp [monomerSolution, hk1]
          rw [hfun]
          refine continuousOn_const.div
            (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
            fun x hx ↦ by linarith [hx.1]
        · by_cases hk2 : k = 2
          · have hfun : monomerSolution k = fun x ↦ x / (1 + 2 * x) := by
              ext x; simp [monomerSolution, hk2]
            rw [hfun]
            refine continuousOn_id.div
              (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
              fun x hx ↦ by linarith [hx.1]
          · have hfun : monomerSolution k = fun _ ↦ (0 : ℝ) := by
              ext x; simp [monomerSolution, hk1, hk2]
            rw [hfun]
            exact continuousOn_const
      refine ((hcont i).mul (continuousOn_finset_sum_pnat _ _ fun j _ ↦
        continuousOn_const.mul (hcont j))).add ?_
      have hfrag_eq : (fun s ↦ fragLossSum monomerKernel (fun k ↦ monomerSolution k s) i) =
          fun s ↦ if i ≤ 1 then
            monomerKernel i 1 * monomerSolution i s * monomerSolution 1 s else 0 := by
        ext s
        rw [fragLossSum_apply, tsum_eq_single (1 : ℕ+)]
        intro j hj
        simp [monomerKernel, hj]
      rw [hfrag_eq]
      split_ifs
      · exact (continuousOn_const.mul (hcont i)).mul (hcont 1)
      · exact continuousOn_const
    · intro i
      filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      have hden : 1 + 2 * t ≠ 0 := by linarith [show (0 : ℝ) ≤ t from ht]
      have h2 : (2 : ℕ+) ≠ 1 := by decide
      by_cases hi1 : i = 1
      · subst hi1
        have hfun : monomerSolution 1 = fun s ↦ (1 + 2 * s)⁻¹ := by
          ext s
          simp [monomerSolution]
        have hrhs : ohsRhs monomerKernel monomerSolution 1 t = -2 / (1 + 2 * t) ^ 2 := by
          rw [ohsRhs_apply, gainSum_one, zero_sub, mergeLossSum_apply, fragLossSum_apply]
          have hIcc : Finset.Icc (1 : ℕ+) 1 = {(1 : ℕ+)} := Finset.Icc_self 1
          rw [hIcc, Finset.sum_singleton, tsum_eq_single (1 : ℕ+)]
          · simp only [monomerKernel, monomerSolution, and_self, ↓reduceIte, PNat.val_ofNat,
              Nat.cast_one, one_mul, le_refl]
            field_simp
            ring
          · intro j hj
            simp [monomerKernel, hj]
        rw [hfun, hrhs]
        have hd1 : HasDerivAt (fun s : ℝ ↦ 1 + 2 * s) 2 t := by
          simpa using (hasDerivAt_id t |>.const_mul (2 : ℝ)).const_add (1 : ℝ)
        have hd2 := hd1.fun_inv hden
        convert hd2 using 1
      · by_cases hi2 : i = 2
        · subst hi2
          have hfun : monomerSolution 2 = fun s ↦ s / (1 + 2 * s) := by
            ext s
            simp [monomerSolution, h2]
          have hrhs : ohsRhs monomerKernel monomerSolution 2 t = 1 / (1 + 2 * t) ^ 2 := by
            have h2eq : (2 : ℕ+) = 1 + 1 := by apply PNat.eq; simp
            rw [ohsRhs_apply, h2eq, gainSum_add_one, mergeLossSum_apply, fragLossSum_apply]
            have hIcc1 : Finset.Icc (1 : ℕ+) 1 = {(1 : ℕ+)} := Finset.Icc_self 1
            rw [hIcc1, Finset.sum_singleton, tsum_eq_single (1 : ℕ+)]
            · rw [← h2eq]
              have hsum0 : ∑ j ∈ Finset.Icc (1 : ℕ+) 2,
                  ((j : ℕ) : ℝ) * monomerKernel 2 j * monomerSolution j t = 0 :=
                Finset.sum_eq_zero fun j _ ↦ by simp [monomerKernel, h2]
              rw [hsum0]
              have hnotle : ¬((2 : ℕ+) ≤ 1) := by decide
              simp [monomerKernel, monomerSolution, h2, hnotle]
              field_simp
            · intro j hj
              simp [monomerKernel, hj]
          rw [hfun, hrhs]
          have hd1 : HasDerivAt (fun s : ℝ ↦ 1 + 2 * s) 2 t := by
            simpa using (hasDerivAt_id t |>.const_mul (2 : ℝ)).const_add (1 : ℝ)
          have hd2 := (hasDerivAt_id' t).fun_div hd1 hden
          convert hd2 using 1
          field_simp
          ring
        · have hfun : monomerSolution i = fun _ ↦ (0 : ℝ) := by
            ext s
            simp [monomerSolution, hi1, hi2]
          have h1lt : 1 < i := by
            have := i.pos
            have hne1 : (i : ℕ) ≠ 1 := by exact_mod_cast hi1
            change 1 < (i : ℕ)
            omega
          have hm1 : pnatPred i h1lt ≠ 1 := by
            intro hm
            have hv : (i : ℕ) - 1 = 1 := congrArg PNat.val hm
            have h2i : (i : ℕ) = 2 := by omega
            exact hi2 (PNat.eq h2i)
          have hrhs : ohsRhs monomerKernel monomerSolution i t = 0 := by
            rw [ohsRhs_apply, mergeLossSum_apply, fragLossSum_apply]
            have hgain0 : gainSum monomerKernel (fun k ↦ monomerSolution k t) i = 0 := by
              simp only [gainSum, h1lt, dite_true]
              have hsum0 : ∑ j ∈ Finset.Icc (1 : ℕ+) (pnatPred i h1lt),
                  ((j : ℕ) : ℝ) * monomerKernel (pnatPred i h1lt) j * monomerSolution j t = 0 :=
                Finset.sum_eq_zero fun j _ ↦ by simp [monomerKernel, hm1]
              rw [hsum0, mul_zero]
            have hi0 : monomerSolution i t = 0 := by simp [monomerSolution, hi1, hi2]
            rw [hgain0, hi0, zero_mul]
            simp [tsum_zero]
          rw [hfun, hrhs]
          exact hasDerivAt_const t (0 : ℝ)
  · refine summable_of_ne_finset_zero (s := {(1 : ℕ+)}) fun i hi ↦ ?_
    rw [Finset.mem_singleton] at hi
    by_cases hi2 : i = 2 <;> simp [monomerSolution, hi, hi2]
  · rw [totalMass_apply, tsum_eq_single (1 : ℕ+)]
    · simp [monomerSolution]
    · intro i hi
      by_cases hi2 : i = 2 <;> simp [monomerSolution, hi, hi2]
  · simp [monomerSolution]

end Papers.arxiv_2607_26167

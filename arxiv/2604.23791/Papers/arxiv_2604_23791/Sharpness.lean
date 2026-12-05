module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chatchawan Panraksa, "Finite-sample
   Borel--Cantelli inequalities under mixing conditions", arXiv:2604.23791,
   https://arxiv.org/abs/2604.23791, DOI: https://doi.org/10.1016/j.spl.2026.110902. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_23791.FirstOrderMixingBounds
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure

import Mathlib.Probability.Independence.InfinitePi

/-!
# Optimality of the Exponential Spacing Coefficients

This module formalizes Section 3.4 ("Sharpness of the spacing constant") of
Chatchawan Panraksa, *Finite-sample Borel--Cantelli inequalities under mixing conditions*
(`arXiv:2604.23791v3`, `manuscript.tex`):

- **Universal $m$-dependent spacing constant $c_m^*$** (Proposition 3.5, `prop:sharp`):
  the supremum `sharpnessMDepConst m` of all constants $c > 0$ admitting the universal
  zero-residual lower bound $\mathbb{P}(\bigcup_{k=1}^N A_k) \ge 1 - \exp(-c S_N)$ across all
  $m$-dependent event sequences.
- **Repeated-block i.i.d. Bernoulli construction** (Proposition 3.5, `prop:sharp`): on
  $\Omega = \mathbb{N} \to \mathrm{Bool}$ equipped with the product $\mathrm{Bernoulli}(p)$ measure
  `iidBernoulliMeasure`, the $(m+1)$-repeated block sequence
  $A_{(j-1)(m+1)+r} = \{\omega_j = \mathrm{true}\}$ is $m$-dependent with cumulative marginal mass
  $S_{(m+1)q} = (m+1)qp$ and union probability $1 - (1 - p)^q$.
- **Sharpness of $c_m^* = 1/(m+1)$** (Proposition 3.5, `prop:sharp`): matching
  upper and lower bounds establishing $c_m^* = 1/(m+1)$.
- **Supplemental asymptotic Poisson attainment**: convergence of
  both the exact union probability $1 - (1 - p_n)^{q_n}$ and the $m$-dependent bound
  $1 - \exp(-S_{(m+1)q_n}/(m+1))$ to $1 - e^{-\lambda}$ as $p_n \downarrow 0$ with
  $q_n p_n \to \lambda$.
- **Zero-residual sharpness under $\varphi$-mixing and $\alpha$-mixing** (Corollary 3.6,
  `cor:sharpmix`): no strictly larger spacing constant $c > 1/(L+1)$ holds universally even on the
  zero-residual subfamilies $\varphi(L+1) = 0$ or $\alpha(L+1) = 0$.

## Main declarations

- `Papers.«arxiv-2604.23791».IsAdmissibleMDepConst`,
  `Papers.«arxiv-2604.23791».sharpnessMDepConst`,
  `Papers.«arxiv-2604.23791».isAdmissibleMDepConst_one_div_add_one`,
  `Papers.«arxiv-2604.23791».bddAbove_isAdmissibleMDepConst`,
  `Papers.«arxiv-2604.23791».one_div_add_one_le_sharpnessMDepConst`,
  `Papers.«arxiv-2604.23791».sharpnessMDepConst_le_one_div_add_one`,
  `Papers.«arxiv-2604.23791».sharpnessMDepConst_eq`.
- `Papers.«arxiv-2604.23791».iidBernoulliMeasure`,
  `Papers.«arxiv-2604.23791».mDepBlockEvent`,
  `Papers.«arxiv-2604.23791».measurableSet_mDepBlockEvent`,
  `Papers.«arxiv-2604.23791».isPastFutureMDependent_mDepBlockEvent`,
  `Papers.«arxiv-2604.23791».iidBernoulliMeasure_real_mDepBlockEvent`,
  `Papers.«arxiv-2604.23791».eventMassSum_mDepBlockEvent`,
  `Papers.«arxiv-2604.23791».biUnion_Icc_mDepBlockEvent`,
  `Papers.«arxiv-2604.23791».iidBernoulliMeasure_real_biUnion_mDepBlockEvent`.
- `Papers.«arxiv-2604.23791».tendsto_mDepBlockEvent_union_and_bound`.
- `Papers.«arxiv-2604.23791».not_universal_phiMixing_zeroResidual_const_gt`,
  `Papers.«arxiv-2604.23791».not_universal_alphaMixing_zeroResidual_const_gt`.

## Source correspondence

Corresponds to `manuscript.tex` (`arXiv:2604.23791v3`, Section 3.4):

- Proposition 3.5 (`prop:sharp`): `IsAdmissibleMDepConst`, `sharpnessMDepConst`,
  `iidBernoulliMeasure`, `mDepBlockEvent`, `measurableSet_mDepBlockEvent`,
  `isPastFutureMDependent_mDepBlockEvent`, `eventMassSum_mDepBlockEvent`,
  `iidBernoulliMeasure_real_biUnion_mDepBlockEvent`, `one_div_add_one_le_sharpnessMDepConst`,
  `sharpnessMDepConst_eq`.
- Corollary 3.6 (`cor:sharpmix`):
  `not_universal_phiMixing_zeroResidual_const_gt`,
  `not_universal_alphaMixing_zeroResidual_const_gt`.
- Supplemental asymptotic Poisson attainment: `tendsto_mDepBlockEvent_union_and_bound`.
-/

public section

namespace Papers.arxiv_2604_23791

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

/-! ### 1. Universal $m$-dependent spacing constant $c_m^*$ -/

section AdmissibleConstant

/-- Admissibility of an exponential spacing constant $c \in \mathbb{R}$ for $m$-dependent
sequences (`\label{eq:cm-star}`, eq. (15)): on every probability space $(\Omega, \mathbb{P})$ and
for every measurable $m$-dependent sequence $(A_k)_{k \ge 1}$ and horizon $N$,
$1 - \exp(-c S_N) \le \mathbb{P}(\bigcup_{k=1}^N A_k)$. -/
def IsAdmissibleMDepConst (m : ℕ) (c : ℝ) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (A : ℕ → Set Ω),
    (∀ k, MeasurableSet (A k)) → IsPastFutureMDependent m A P → ∀ N : ℕ,
      1 - Real.exp (-c * eventMassSum P A N) ≤ P.real (⋃ k ∈ Finset.Icc 1 N, A k)

/-- Definitional expansion of `IsAdmissibleMDepConst`. -/
theorem isAdmissibleMDepConst_def (m : ℕ) (c : ℝ) :
    IsAdmissibleMDepConst m c ↔
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (A : ℕ → Set Ω),
        (∀ k, MeasurableSet (A k)) → IsPastFutureMDependent m A P → ∀ N : ℕ,
          1 - Real.exp (-c * eventMassSum P A N) ≤ P.real (⋃ k ∈ Finset.Icc 1 N, A k) :=
  Iff.rfl

/-- The universal $m$-dependent exponential spacing constant $c_m^*$ from Proposition 3.5
(`prop:sharp`). -/
noncomputable def sharpnessMDepConst (m : ℕ) : ℝ :=
  sSup {c : ℝ | 0 < c ∧ IsAdmissibleMDepConst m c}

/-- Definitional expansion of `sharpnessMDepConst`. -/
theorem sharpnessMDepConst_def (m : ℕ) :
    sharpnessMDepConst m = sSup {c : ℝ | 0 < c ∧ IsAdmissibleMDepConst m c} := by
  unfold sharpnessMDepConst
  rfl

/-- Every $m$-dependent sequence satisfies the lower bound with constant $c = 1 / (m + 1)$
by `mDependent_union_ge`. -/
theorem isAdmissibleMDepConst_one_div_add_one (m : ℕ) :
    IsAdmissibleMDepConst m (1 / ((m : ℝ) + 1)) := by
  intro Ω _ P _ A hA hm N
  have h := mDependent_union_ge N (fun k _ ↦ hA k) hm
  have heq : -(1 / ((m : ℝ) + 1)) * eventMassSum P A N =
      -(eventMassSum P A N / ((m : ℝ) + 1)) := by
    ring
  rwa [heq]

end AdmissibleConstant

/-! ### 2. Repeated-block i.i.d. Bernoulli construction -/

section BlockBernoulli

/-- The i.i.d. $\mathrm{Bernoulli}(p)$ product probability measure on $\Omega = \mathbb{N} \to
\mathrm{Bool}$ for $p \in [0, 1]$. -/
noncomputable def iidBernoulliMeasure (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure true false ⟨p, ⟨hp0, hp1⟩⟩

/-- Definitional expansion of `iidBernoulliMeasure`. -/
theorem iidBernoulliMeasure_def (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    iidBernoulliMeasure p hp0 hp1 =
      Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure true false ⟨p, ⟨hp0, hp1⟩⟩ := by
  unfold iidBernoulliMeasure
  rfl

/-- `iidBernoulliMeasure p hp0 hp1` is a probability measure on `ℕ → Bool`. -/
instance instIsProbabilityMeasureIidBernoulliMeasure (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (iidBernoulliMeasure p hp0 hp1) := by
  rw [iidBernoulliMeasure_def]
  infer_instance

/-- The $(m + 1)$-repeated block event sequence (`\label{eq:sharpness-example}`, eq. (16)):
for $k \ge 1$, $A_k = \{\omega : \omega(\lfloor (k - 1) / (m + 1) \rfloor) = \mathrm{true}\}$,
and $A_0 = \emptyset$. -/
def mDepBlockEvent (m : ℕ) (k : ℕ) : Set (ℕ → Bool) :=
  if k = 0 then ∅ else {ω : ℕ → Bool | ω ((k - 1) / (m + 1)) = true}

/-- Definitional expansion of `mDepBlockEvent`. -/
theorem mDepBlockEvent_def (m : ℕ) (k : ℕ) :
    mDepBlockEvent m k =
      if k = 0 then ∅ else {ω : ℕ → Bool | ω ((k - 1) / (m + 1)) = true} := by
  unfold mDepBlockEvent
  rfl

/-- At index $k = 0$, `mDepBlockEvent m 0 = ∅`. -/
@[simp, grind =] theorem mDepBlockEvent_zero (m : ℕ) :
    mDepBlockEvent m 0 = ∅ := by
  simp [mDepBlockEvent_def]

/-- For $k \ne 0$, `mDepBlockEvent m k` is the cylinder event $\{\omega(\lfloor (k - 1)/(m + 1)
\rfloor) = \mathrm{true}\}$. -/
@[simp] theorem mDepBlockEvent_of_ne_zero (m : ℕ) {k : ℕ} (hk : k ≠ 0) :
    mDepBlockEvent m k = {ω : ℕ → Bool | ω ((k - 1) / (m + 1)) = true} := by
  simp [mDepBlockEvent_def, hk]

/-- Every event `mDepBlockEvent m k` is measurable in the product $\sigma$-algebra on
`ℕ → Bool`. -/
theorem measurableSet_mDepBlockEvent (m k : ℕ) :
    MeasurableSet (mDepBlockEvent m k) := by
  by_cases hk : k = 0
  · simp [hk]
  · rw [mDepBlockEvent_of_ne_zero m hk]
    exact (measurableSet_singleton true).preimage (measurable_pi_apply ((k - 1) / (m + 1)))

private lemma blockIndex_le_of_le {m j k : ℕ} (hjk : j ≤ k) :
    (j - 1) / (m + 1) ≤ (k - 1) / (m + 1) :=
  Nat.div_le_div_right (Nat.sub_le_sub_right hjk 1)

private lemma blockIndex_lt_of_add_lt {m k n j : ℕ} (hk : 1 ≤ k) (hmn : m < n) (hj : k + n ≤ j) :
    (k - 1) / (m + 1) < (j - 1) / (m + 1) := by
  have h1 : (k - 1) + (m + 1) ≤ j - 1 := by omega
  calc
    (k - 1) / (m + 1) < (k - 1) / (m + 1) + 1 := Nat.lt_succ_self _
    _ = ((k - 1) + (m + 1)) / (m + 1) := (Nat.add_div_right (k - 1) (Nat.succ_pos m)).symm
    _ ≤ (j - 1) / (m + 1) := Nat.div_le_div_right h1

/-- The repeated-block sequence `mDepBlockEvent m` is past--future $m$-dependent under
`iidBernoulliMeasure p hp0 hp1`. -/
theorem isPastFutureMDependent_mDepBlockEvent (m : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsPastFutureMDependent m (mDepBlockEvent m) (iidBernoulliMeasure p hp0 hp1) := by
  intro k n hk hmn
  let r₀ : ℕ := (k - 1) / (m + 1)
  let coordSigma : ℕ → MeasurableSpace (ℕ → Bool) :=
    fun r ↦ MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω r) inferInstance
  have h_le : ∀ r : ℕ, coordSigma r ≤ (inferInstance : MeasurableSpace (ℕ → Bool)) :=
    fun r ↦ (measurable_pi_apply r).comap_le
  have hindep_coord : iIndep coordSigma (iidBernoulliMeasure p hp0 hp1) := by
    rw [iidBernoulliMeasure_def]
    exact iIndepFun_infinitePi (fun _ ↦ measurable_id)
  have hdisj : Disjoint (Set.Iic r₀) (Set.Ioi r₀) := by
    rw [Set.disjoint_left]
    intro r hr1 hr2
    simp only [Set.mem_Iic, Set.mem_Ioi] at hr1 hr2
    omega
  have hsup_indep :
      Indep (⨆ r ∈ Set.Iic r₀, coordSigma r) (⨆ r ∈ Set.Ioi r₀, coordSigma r)
        (iidBernoulliMeasure p hp0 hp1) :=
    indep_iSup_of_disjoint h_le hindep_coord hdisj
  have hpast_le : pastEventSigma (mDepBlockEvent m) 1 k ≤ ⨆ r ∈ Set.Iic r₀, coordSigma r := by
    refine eventSigma_le fun j hj ↦ ?_
    rcases Set.mem_Icc.mp hj with ⟨hj1, hjk⟩
    have hj0 : j ≠ 0 := by omega
    rw [mDepBlockEvent_of_ne_zero m hj0]
    have hr_mem : (j - 1) / (m + 1) ∈ Set.Iic r₀ :=
      Set.mem_Iic.mpr (blockIndex_le_of_le hjk)
    refine le_iSup₂ (f := fun r (_ : r ∈ Set.Iic r₀) ↦ coordSigma r)
      ((j - 1) / (m + 1)) hr_mem _ ?_
    exact ⟨{true}, measurableSet_singleton true, rfl⟩
  have hfut_le : futureEventSigma (mDepBlockEvent m) (k + n) ≤ ⨆ r ∈ Set.Ioi r₀, coordSigma r := by
    refine eventSigma_le fun j hj ↦ ?_
    have hknj : k + n ≤ j := Set.mem_Ici.mp hj
    have hj0 : j ≠ 0 := by omega
    rw [mDepBlockEvent_of_ne_zero m hj0]
    have hr_mem : (j - 1) / (m + 1) ∈ Set.Ioi r₀ :=
      Set.mem_Ioi.mpr (blockIndex_lt_of_add_lt hk hmn hknj)
    refine le_iSup₂ (f := fun r (_ : r ∈ Set.Ioi r₀) ↦ coordSigma r)
      ((j - 1) / (m + 1)) hr_mem _ ?_
    exact ⟨{true}, measurableSet_singleton true, rfl⟩
  exact fun s t hs ht ↦ hsup_indep s t (hpast_le s hs) (hfut_le t ht)

/-- Marginal probability of each block event $A_k$ ($k \ge 1$) under `iidBernoulliMeasure`:
$\mathbb{P}(A_k) = p$. -/
theorem iidBernoulliMeasure_real_mDepBlockEvent (m : ℕ) {k : ℕ} (hk : 1 ≤ k)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (iidBernoulliMeasure p hp0 hp1).real (mDepBlockEvent m k) = p := by
  have hk0 : k ≠ 0 := by omega
  let r : ℕ := (k - 1) / (m + 1)
  let q : unitInterval := ⟨p, ⟨hp0, hp1⟩⟩
  rw [mDepBlockEvent_of_ne_zero m hk0, measureReal_def, iidBernoulliMeasure_def]
  have hmap : (Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure true false q).map
      (fun ω : ℕ → Bool ↦ ω r) = bernoulliMeasure true false q :=
    Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ bernoulliMeasure true false q) r
  have heval : (Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure true false q)
      ((fun ω : ℕ → Bool ↦ ω r) ⁻¹' {true}) =
      bernoulliMeasure true false q {true} := by
    conv_rhs => rw [← hmap]
    rw [Measure.map_apply (measurable_pi_apply r) (measurableSet_singleton true)]
  change ((Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure true false q)
    ((fun ω : ℕ → Bool ↦ ω r) ⁻¹' {true})).toReal = p
  rw [heval]
  exact bernoulliMeasure_real_apply_of_mem_of_notMem q (measurableSet_singleton true) rfl
    Bool.false_ne_true

/-- Cumulative marginal event mass over the first $(m + 1)q$ block events
(`\label{eq:sharpness-example}`, eq. (17)): $S_{(m+1)q} = (m + 1) q p$. -/
theorem eventMassSum_mDepBlockEvent (m q : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    eventMassSum (iidBernoulliMeasure p hp0 hp1) (mDepBlockEvent m) ((m + 1) * q) =
      ((m + 1 : ℝ) * (q : ℝ)) * p := by
  rw [eventMassSum_def]
  have hcongr : ∑ k ∈ Finset.Icc 1 ((m + 1) * q),
      (iidBernoulliMeasure p hp0 hp1).real (mDepBlockEvent m k) =
      ∑ _k ∈ Finset.Icc 1 ((m + 1) * q), p := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    exact iidBernoulliMeasure_real_mDepBlockEvent m (Finset.mem_Icc.mp hk).1 hp0 hp1
  rw [hcongr, Finset.sum_const, Nat.card_Icc]
  simp only [Nat.add_sub_cancel, nsmul_eq_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one]

/-- The union of the first $(m + 1)q$ block events coincides with the union of the first $q$
coordinate success events $\bigcup_{j < q} \{\omega_j = \mathrm{true}\}$. -/
theorem biUnion_Icc_mDepBlockEvent (m q : ℕ) :
    (⋃ k ∈ Finset.Icc 1 ((m + 1) * q), mDepBlockEvent m k) =
      ⋃ j ∈ Finset.range q, {ω : ℕ → Bool | ω j = true} := by
  ext ω
  simp only [Set.mem_iUnion, Finset.mem_Icc, Finset.mem_range, exists_prop]
  constructor
  · rintro ⟨k, ⟨hk1, hkq⟩, hω⟩
    have hk0 : k ≠ 0 := by omega
    rw [mDepBlockEvent_of_ne_zero m hk0] at hω
    have hlt : k - 1 < (m + 1) * q := by omega
    refine ⟨(k - 1) / (m + 1), ?_, hω⟩
    rw [Nat.div_lt_iff_lt_mul (Nat.succ_pos m), Nat.mul_comm]
    exact hlt
  · rintro ⟨j, hjq, hω⟩
    refine ⟨j * (m + 1) + 1, ⟨by omega, ?_⟩, ?_⟩
    · have hj1 : j + 1 ≤ q := hjq
      calc
        j * (m + 1) + 1 ≤ (j + 1) * (m + 1) := by ring_nf; omega
        _ ≤ q * (m + 1) := Nat.mul_le_mul_right (m + 1) hj1
        _ = (m + 1) * q := Nat.mul_comm q (m + 1)
    · have hk0 : j * (m + 1) + 1 ≠ 0 := by omega
      rw [mDepBlockEvent_of_ne_zero m hk0]
      have hdiv : ((j * (m + 1) + 1) - 1) / (m + 1) = j := by
        rw [Nat.add_sub_cancel, Nat.mul_div_cancel j (Nat.succ_pos m)]
      change ω (((j * (m + 1) + 1) - 1) / (m + 1)) = true
      rwa [hdiv]

/-- Exact union probability of the first $(m + 1)q$ repeated-block events
(`\label{eq:sharpness-example}`, eq. (17)):
$\mathbb{P}(\bigcup_{k=1}^{(m+1)q} A_k) = 1 - (1 - p)^q$. -/
theorem iidBernoulliMeasure_real_biUnion_mDepBlockEvent (m q : ℕ) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (iidBernoulliMeasure p hp0 hp1).real (⋃ k ∈ Finset.Icc 1 ((m + 1) * q), mDepBlockEvent m k) =
      1 - (1 - p) ^ q := by
  rw [biUnion_Icc_mDepBlockEvent]
  let u : unitInterval := ⟨p, ⟨hp0, hp1⟩⟩
  let U : Set (ℕ → Bool) := ⋃ j ∈ Finset.range q, {ω : ℕ → Bool | ω j = true}
  have hU_meas : MeasurableSet U :=
    Finset.measurableSet_biUnion (Finset.range q) fun j _ ↦
      (measurableSet_singleton true).preimage (measurable_pi_apply j)
  have hcompl_eq : Uᶜ = Set.pi (Finset.range q : Set ℕ) (fun _ ↦ ({false} : Set Bool)) := by
    ext ω
    simp only [U, Set.mem_compl_iff, Set.mem_iUnion, Finset.mem_range, exists_prop,
      not_exists, not_and, Set.mem_pi, Finset.mem_coe, Set.mem_singleton_iff]
    refine forall₂_congr fun i _ ↦ ?_
    cases h : ω i <;> simp [h]
  have hcompl_real : (iidBernoulliMeasure p hp0 hp1).real Uᶜ = (1 - p) ^ q := by
    rw [measureReal_def, hcompl_eq, iidBernoulliMeasure_def,
      Measure.infinitePi_pi (μ := fun _ : ℕ ↦ bernoulliMeasure true false u)
        (fun j _ ↦ measurableSet_singleton false)]
    simp only [Finset.prod_const, Finset.card_range, ENNReal.toReal_pow]
    congr 1
    exact bernoulliMeasure_real_apply_of_notMem_of_mem u (measurableSet_singleton false)
      (by decide) rfl
  have hprob := probReal_compl_eq_one_sub (μ := iidBernoulliMeasure p hp0 hp1) hU_meas
  linarith

end BlockBernoulli

/-! ### 3. Proposition 3.5 (`prop:sharp`): Sharpness of $c_m^* = 1 / (m + 1)$ -/

section SharpnessMDep

private lemma not_isAdmissibleMDepConst_of_gt (m : ℕ) {c : ℝ} (hc : 1 / ((m : ℝ) + 1) < c) :
    ¬ IsAdmissibleMDepConst m c := by
  intro hadm
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hcm1_gt1 : 1 < c * ((m : ℝ) + 1) := (div_lt_iff₀ hm1_pos).mp hc
  have hcm1_pos : 0 < c * ((m : ℝ) + 1) := zero_lt_one.trans hcm1_gt1
  let p : ℝ := (1 - 1 / (c * ((m : ℝ) + 1))) / 2
  have hinv_pos : 0 < 1 / (c * ((m : ℝ) + 1)) := div_pos zero_lt_one hcm1_pos
  have hinv_lt1 : 1 / (c * ((m : ℝ) + 1)) < 1 := (div_lt_one hcm1_pos).mpr hcm1_gt1
  have hp_pos : 0 < p := by dsimp only [p]; linarith
  have hp_lt1 : p < 1 := by dsimp only [p]; linarith
  have h1mp_pos : 0 < 1 - p := sub_pos.mpr hp_lt1
  have h_prod_gt1 : 1 < c * ((m : ℝ) + 1) * (1 - p) := by
    have h1mp_eq : 1 - p = (1 + 1 / (c * ((m : ℝ) + 1))) / 2 := by dsimp only [p]; ring
    rw [h1mp_eq]
    have hmul_inv : c * ((m : ℝ) + 1) * (1 / (c * ((m : ℝ) + 1))) = 1 :=
      mul_one_div_cancel hcm1_pos.ne'
    have h_alg : c * ((m : ℝ) + 1) * ((1 + 1 / (c * ((m : ℝ) + 1))) / 2) =
        (c * ((m : ℝ) + 1) + c * ((m : ℝ) + 1) * (1 / (c * ((m : ℝ) + 1)))) / 2 := by ring
    rw [h_alg, hmul_inv]
    linarith
  have hx_lt : p / (1 - p) < c * ((m : ℝ) + 1) * p := by
    rw [div_lt_iff₀ h1mp_pos]
    calc
      p = 1 * p := (one_mul p).symm
      _ < (c * ((m : ℝ) + 1) * (1 - p)) * p := mul_lt_mul_of_pos_right h_prod_gt1 hp_pos
      _ = c * ((m : ℝ) + 1) * p * (1 - p) := by ring
  have hexp_le : Real.exp (-(p / (1 - p))) ≤ 1 - p := by
    have hadd : 1 / (1 - p) ≤ Real.exp (p / (1 - p)) := by
      have h1 : p / (1 - p) + 1 = 1 / (1 - p) := by field_simp; ring
      linarith [Real.add_one_le_exp (p / (1 - p))]
    rw [Real.exp_neg]
    calc
      (Real.exp (p / (1 - p)))⁻¹ ≤ (1 / (1 - p))⁻¹ := inv_anti₀ (by positivity) hadd
      _ = 1 - p := by rw [one_div, inv_inv]
  have hexp_lt : Real.exp (-c * (((m : ℝ) + 1) * p)) < 1 - p := by
    have hneg_lt : -c * (((m : ℝ) + 1) * p) < -(p / (1 - p)) := by linarith
    exact (Real.exp_lt_exp.mpr hneg_lt).trans_le hexp_le
  have hbound := hadm (ℕ → Bool) (iidBernoulliMeasure p hp_pos.le hp_lt1.le)
    (mDepBlockEvent m) (measurableSet_mDepBlockEvent m)
    (isPastFutureMDependent_mDepBlockEvent m hp_pos.le hp_lt1.le) ((m + 1) * 1)
  rw [eventMassSum_mDepBlockEvent m 1 hp_pos.le hp_lt1.le,
    iidBernoulliMeasure_real_biUnion_mDepBlockEvent m 1 hp_pos.le hp_lt1.le] at hbound
  simp only [Nat.cast_one, mul_one, pow_one] at hbound
  linarith

/-- The set of admissible constants `{c > 0 : IsAdmissibleMDepConst m c}` is bounded above
by `1 / (m + 1)`. -/
theorem bddAbove_isAdmissibleMDepConst (m : ℕ) :
    BddAbove {c : ℝ | 0 < c ∧ IsAdmissibleMDepConst m c} := by
  refine ⟨1 / ((m : ℝ) + 1), ?_⟩
  rintro c ⟨_, hadm⟩
  by_contra hnotle
  exact not_isAdmissibleMDepConst_of_gt m (lt_of_not_ge hnotle) hadm

/-- Lower bound $1 / (m + 1) \le c_m^*$ in Proposition 3.5 (`prop:sharp`). -/
theorem one_div_add_one_le_sharpnessMDepConst (m : ℕ) :
    1 / ((m : ℝ) + 1) ≤ sharpnessMDepConst m := by
  rw [sharpnessMDepConst_def]
  exact le_csSup (bddAbove_isAdmissibleMDepConst m)
    ⟨by positivity, isAdmissibleMDepConst_one_div_add_one m⟩

/-- Upper bound $c_m^* \le 1 / (m + 1)$ in Proposition 3.5 (`prop:sharp`). -/
theorem sharpnessMDepConst_le_one_div_add_one (m : ℕ) :
    sharpnessMDepConst m ≤ 1 / ((m : ℝ) + 1) := by
  rw [sharpnessMDepConst_def]
  refine csSup_le ⟨1 / ((m : ℝ) + 1), by positivity, isAdmissibleMDepConst_one_div_add_one m⟩ ?_
  rintro c ⟨_, hadm⟩
  by_contra hnotle
  exact not_isAdmissibleMDepConst_of_gt m (lt_of_not_ge hnotle) hadm

/-- Proposition 3.5 (`prop:sharp`): for every integer $m \ge 0$, the
universal exponential spacing constant for $m$-dependent event sequences equals
$c_m^* = 1 / (m + 1)$. -/
theorem sharpnessMDepConst_eq (m : ℕ) :
    sharpnessMDepConst m = 1 / ((m : ℝ) + 1) :=
  le_antisymm (sharpnessMDepConst_le_one_div_add_one m) (one_div_add_one_le_sharpnessMDepConst m)

end SharpnessMDep

/-! ### 4. Remark 3.14: Asymptotic Poisson attainment -/

section AsymptoticSharpness

private lemma log_one_sub_le_neg {x : ℝ} (hx : x < 1) :
    Real.log (1 - x) ≤ -x := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx
  have hexp : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have hlog := Real.log_le_log h1x hexp
  rwa [Real.log_exp] at hlog

private lemma neg_div_one_sub_le_log_one_sub {x : ℝ} (hx : x < 1) :
    -(x / (1 - x)) ≤ Real.log (1 - x) := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx
  have hadd : 1 / (1 - x) ≤ Real.exp (x / (1 - x)) := by
    have h1 : x / (1 - x) + 1 = 1 / (1 - x) := by field_simp; ring
    linarith [Real.add_one_le_exp (x / (1 - x))]
  have hexp : Real.exp (-(x / (1 - x))) ≤ 1 - x := by
    rw [Real.exp_neg]
    calc
      (Real.exp (x / (1 - x)))⁻¹ ≤ (1 / (1 - x))⁻¹ := inv_anti₀ (by positivity) hadd
      _ = 1 - x := by rw [one_div, inv_inv]
  have hlog := Real.log_le_log (Real.exp_pos _) hexp
  rwa [Real.log_exp] at hlog

/-- Remark 3.14 (`\label{rem:asymptotic-sharp}`): in the Poisson regime $p_n \in (0, 1)$,
$p_n \to 0$, and $q_n p_n \to \lambda$ as $n \to \infty$, both the exact repeated-block union
probability $\mathbb{P}(\bigcup_{k=1}^{(m+1)q_n} A_k^{(n)}) = 1 - (1 - p_n)^{q_n}$ and the
$m$-dependent exponential lower bound $1 - \exp(-S_{(m+1)q_n}^{(n)} / (m + 1))$ converge to
$1 - e^{-\lambda}$. -/
theorem tendsto_mDepBlockEvent_union_and_bound (m : ℕ) (lam : ℝ) (p : ℕ → ℝ) (q : ℕ → ℕ)
    (hp : ∀ n, p n ∈ Set.Ioo (0 : ℝ) 1)
    (hp0 : Tendsto p atTop (nhds 0))
    (hqp : Tendsto (fun n ↦ (q n : ℝ) * p n) atTop (nhds lam)) :
    Tendsto
        (fun n ↦ (iidBernoulliMeasure (p n) (hp n).1.le (hp n).2.le).real
          (⋃ k ∈ Finset.Icc 1 ((m + 1) * q n), mDepBlockEvent m k))
        atTop (nhds (1 - Real.exp (-lam))) ∧
      Tendsto
        (fun n ↦ 1 - Real.exp (-((1 / ((m : ℝ) + 1)) *
          eventMassSum (iidBernoulliMeasure (p n) (hp n).1.le (hp n).2.le)
            (mDepBlockEvent m) ((m + 1) * q n))))
        atTop (nhds (1 - Real.exp (-lam))) := by
  have h_upper : Tendsto (fun n ↦ -((q n : ℝ) * p n)) atTop (nhds (-lam)) := hqp.neg
  have h_one_sub_p : Tendsto (fun n ↦ 1 - p n) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub hp0
  have h_lower : Tendsto (fun n ↦ -((q n : ℝ) * p n) / (1 - p n)) atTop (nhds (-lam)) := by
    simpa [Pi.div_def] using h_upper.div h_one_sub_p one_ne_zero
  have h_qlog : Tendsto (fun n ↦ (q n : ℝ) * Real.log (1 - p n)) atTop (nhds (-lam)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h_lower h_upper (fun n ↦ ?_) (fun n ↦ ?_)
    · have hq0 : (0 : ℝ) ≤ (q n : ℝ) := Nat.cast_nonneg (q n)
      have h1 := mul_le_mul_of_nonneg_left (neg_div_one_sub_le_log_one_sub (hp n).2) hq0
      have h_alg : (q n : ℝ) * -(p n / (1 - p n)) = -((q n : ℝ) * p n) / (1 - p n) := by ring
      rwa [h_alg] at h1
    · have hq0 : (0 : ℝ) ≤ (q n : ℝ) := Nat.cast_nonneg (q n)
      have h1 := mul_le_mul_of_nonneg_left (log_one_sub_le_neg (hp n).2) hq0
      have h_alg : (q n : ℝ) * -p n = -((q n : ℝ) * p n) := by ring
      rwa [h_alg] at h1
  have h_pow : Tendsto (fun n ↦ (1 - p n) ^ (q n)) atTop (nhds (Real.exp (-lam))) := by
    have h_eq : (fun n ↦ (1 - p n) ^ (q n)) =
        fun n ↦ Real.exp ((q n : ℝ) * Real.log (1 - p n)) := by
      ext n
      rw [← Real.rpow_natCast (1 - p n) (q n), Real.rpow_def_of_pos (sub_pos.mpr (hp n).2),
        mul_comm]
    rw [h_eq]
    exact (Real.continuous_exp.tendsto (-lam)).comp h_qlog
  refine ⟨?_, ?_⟩
  · have h_union_eq :
        (fun n ↦ (iidBernoulliMeasure (p n) (hp n).1.le (hp n).2.le).real
          (⋃ k ∈ Finset.Icc 1 ((m + 1) * q n), mDepBlockEvent m k)) =
        fun n ↦ 1 - (1 - p n) ^ (q n) := by
      ext n
      exact iidBernoulliMeasure_real_biUnion_mDepBlockEvent m (q n) (hp n).1.le (hp n).2.le
    rw [h_union_eq]
    exact tendsto_const_nhds.sub h_pow
  · have h_bound_eq :
        (fun n ↦ 1 - Real.exp (-((1 / ((m : ℝ) + 1)) *
          eventMassSum (iidBernoulliMeasure (p n) (hp n).1.le (hp n).2.le)
            (mDepBlockEvent m) ((m + 1) * q n)))) =
        fun n ↦ 1 - Real.exp (-((q n : ℝ) * p n)) := by
      ext n
      rw [eventMassSum_mDepBlockEvent m (q n) (hp n).1.le (hp n).2.le]
      have hm1_ne : ((m : ℝ) + 1) ≠ 0 := by positivity
      have h_alg : -((1 / ((m : ℝ) + 1)) * (((m + 1 : ℝ) * (q n : ℝ)) * p n)) =
          -((q n : ℝ) * p n) := by
        field_simp
      rw [h_alg]
    rw [h_bound_eq]
    exact tendsto_const_nhds.sub ((Real.continuous_exp.tendsto (-lam)).comp h_upper)

end AsymptoticSharpness

/-! ### 5. Corollary 3.6 (`cor:sharpmix`): Sharpness of the spacing constant under $\varphi$-
and $\alpha$-mixing -/

section MixingSharpness

/-- Corollary 3.6 (`cor:sharpmix`, $\varphi$-mixing case): for every integer
$L \ge 0$ and every strictly larger spacing constant $c > 1 / (L + 1)$, there exists a
probability space $(\Omega, \mathbb{P})$ and a measurable event sequence $(A_k)_{k \ge 1}$ with
$\varphi(L + 1) = 0$ (and $\varphi^{(N)}(L + 1) = 0$ for all $N$) violating
$\mathbb{P}(\bigcup_{k=1}^N A_k) \ge 1 - \exp(-c S_N)$ at some horizon $N$. -/
theorem not_universal_phiMixing_zeroResidual_const_gt (L : ℕ) {c : ℝ}
    (hc : 1 / ((L : ℝ) + 1) < c) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (A : ℕ → Set Ω),
      (∀ k, MeasurableSet (A k)) ∧
      seqPhiMixing A P (L + 1) = 0 ∧
      (∀ N : ℕ, finPhiMixing A P N (L + 1) = 0) ∧
      ∃ N : ℕ, P.real (⋃ k ∈ Finset.Icc 1 N, A k) < 1 - Real.exp (-c * eventMassSum P A N) := by
  have hnotadm := not_isAdmissibleMDepConst_of_gt L hc
  unfold IsAdmissibleMDepConst at hnotadm
  push Not at hnotadm
  obtain ⟨Ω, mΩ, P, hP, A, hA, hm, N, hlt⟩ := hnotadm
  refine ⟨Ω, mΩ, P, hP, A, hA,
    seqPhiMixing_eq_zero_of_isMDependent hm (Nat.lt_succ_self L),
    fun N' ↦ finPhiMixing_eq_zero_of_isMDependent hm (Nat.lt_succ_self L) N',
    N, hlt⟩

/-- Corollary 3.6 (`cor:sharpmix`, $\alpha$-mixing case): for every integer
$L \ge 0$ and every strictly larger spacing constant $c > 1 / (L + 1)$, there exists a
probability space $(\Omega, \mathbb{P})$ and a measurable event sequence $(A_k)_{k \ge 1}$ with
$\alpha(L + 1) = 0$ (and $\alpha^{(N)}(L + 1) = 0$ for all $N$) violating
$\mathbb{P}(\bigcup_{k=1}^N A_k) \ge 1 - \exp(-c S_N)$ at some horizon $N$. -/
theorem not_universal_alphaMixing_zeroResidual_const_gt (L : ℕ) {c : ℝ}
    (hc : 1 / ((L : ℝ) + 1) < c) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (A : ℕ → Set Ω),
      (∀ k, MeasurableSet (A k)) ∧
      seqAlphaMixing A P (L + 1) = 0 ∧
      (∀ N : ℕ, finAlphaMixing A P N (L + 1) = 0) ∧
      ∃ N : ℕ, P.real (⋃ k ∈ Finset.Icc 1 N, A k) < 1 - Real.exp (-c * eventMassSum P A N) := by
  have hnotadm := not_isAdmissibleMDepConst_of_gt L hc
  unfold IsAdmissibleMDepConst at hnotadm
  push Not at hnotadm
  obtain ⟨Ω, mΩ, P, hP, A, hA, hm, N, hlt⟩ := hnotadm
  refine ⟨Ω, mΩ, P, hP, A, hA,
    seqAlphaMixing_eq_zero_of_isMDependent hm (Nat.lt_succ_self L),
    fun N' ↦ finAlphaMixing_eq_zero_of_isMDependent hm (Nat.lt_succ_self L) N',
    N, hlt⟩

end MixingSharpness

end Papers.arxiv_2604_23791

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathieu Gaudreault, "Approximate
   thermodynamics of the two-dimensional Ising model in an external magnetic field",
   arXiv:2607.16735 (v1), https://arxiv.org/abs/2607.16735v1, DOI:
   https://doi.org/10.1088/1751-8121/adcd32. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_16735.BKLSpinClasses
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import TauCeti.Probability.Distributions.Relations

/-!
# BKL Class Counts, Two-Stage Sampling, and Exponential Clocks

Class site sets, class counts $N_c(\omega)$, exact reconstruction of total magnetization and
Hamiltonian from BKL class counts, cumulative-rate class selection $Q_k \le u_1 Q_{\max} <
Q_{k + 1}$, uniform within-class spin sampling, exponential holding-time update $\Delta t =
-\ln(u_2) / Q_{\max}$, and the competing exponential clocks minimum law for `arXiv:2607.16735v1`
(`manuscript_v6.0.tex`).

## Main declarations

- **Class counts & observable reconstruction**: `bklClassSites`, `bklClassCount`,
  `bklClassCount_pos_self`, `sum_bklClassCount`, `sum_comp_cls_eq_sum_bklClassCount`,
  `sum_isingSpin_eq_bklClassCount`, `isingHamiltonian_neighborCouplingMatrix_eq_bklClassCount`.
- **Cumulative-rate selection & two-stage sampling**: `bklCumRate`, `bklTotalRate`,
  `bklInClassInterval`, `pos_of_bklInClassInterval`, `bklInClassInterval_unique`,
  `existsUnique_bklInClassInterval`, `bklSelectClass`, `setOf_bklInClassInterval_eq_Ico`,
  `restrict_Icc_zero_one_eq_uniformMeasure`, `uniformMeasure_real_bklInClassInterval`,
  `measureReal_restrict_Icc_bklInClassInterval`, `sum_bklClassProb_mul_uniformOfFinset`.
- **Holding-time update & competing clocks**: `bklTimeIncrement`, `lt_bklTimeIncrement_iff`,
  `bklTimeIncrement_le_iff`, `map_bklTimeIncrement_uniformMeasure`,
  `map_bklTimeIncrement_restrict_Icc`, `uniformMeasure_real_lt_bklTimeIncrement`,
  `integral_bklTimeIncrement_uniformMeasure`, `hasLaw_inf_expMeasure`.

## Source correspondence

In `manuscript_v6.0.tex`:
- Section IV (`\label{sec:simulation}`, `lines 373–387`) & Supplementary Material
  (`lines 863–875`): observable reconstruction from BKL class counts
  (`sum_isingSpin_eq_bklClassCount`, `isingHamiltonian_neighborCouplingMatrix_eq_bklClassCount`).
- Table I (`\label{tab:transition}`, `lines 600–629`) & Table S1 (`\label{tab:transition_1D}`,
  `lines 938–964`): BKL cumulative rates $Q_i$, unique class selection
  $Q_{k - 1} \le u_1 Q_{\max} < Q_k$, uniform within-class selection, and exponential time update
  $\Delta t = -\ln(u_2) / Q_{\max}$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_16735

open ProbabilityTheory Finset Matrix MeasureTheory Filter
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. Class site sets, counts, and observable reconstruction -/

section BKLClassCounts

/-- Finite set of sites $v \in V$ belonging to class $j \in \mathrm{Fin}\, m$ under `cls`. -/
def bklClassSites {V : Type*} [Fintype V] {m : ℕ} (cls : V → Fin m) (j : Fin m) : Finset V :=
  Finset.univ.filter fun v ↦ cls v = j
theorem bklClassSites_def {V : Type*} [Fintype V] {m : ℕ} (cls : V → Fin m) (j : Fin m) :
    bklClassSites cls j = Finset.univ.filter (fun v ↦ cls v = j) := rfl
@[simp, grind =] theorem mem_bklClassSites {V : Type*} [Fintype V] {m : ℕ} (cls : V → Fin m)
    (j : Fin m) (v : V) :
    v ∈ bklClassSites cls j ↔ cls v = j := by simp [bklClassSites_def]

/-- Number of spins $N_j = |\{v \in V : \mathrm{cls}(v) = j\}|$ in class $j$. -/
def bklClassCount {V : Type*} [Fintype V] {m : ℕ} (cls : V → Fin m) (j : Fin m) : ℕ :=
  (bklClassSites cls j).card
theorem bklClassCount_def {V : Type*} [Fintype V] {m : ℕ} (cls : V → Fin m) (j : Fin m) :
    bklClassCount cls j = (bklClassSites cls j).card := rfl

/-- Every site's own class has strictly positive `bklClassCount`. -/
theorem bklClassCount_pos_self {V : Type*} [Fintype V] {m : ℕ} (cls : V → Fin m) (v : V) :
    0 < bklClassCount cls (cls v) :=
  Finset.card_pos.mpr ⟨v, (mem_bklClassSites cls (cls v) v).mpr rfl⟩

/-- The class counts $N_j$ partition the total number of lattice sites: $\sum_j N_j = |V|$. -/
theorem sum_bklClassCount {V : Type*} [Fintype V] {m : ℕ} (cls : V → Fin m) :
    ∑ j : Fin m, bklClassCount cls j = Fintype.card V := by
  simpa [bklClassCount_def, bklClassSites_def] using
    (Finset.card_eq_sum_card_fiberwise
      (f := cls) (s := (Finset.univ : Finset V)) (t := (Finset.univ : Finset (Fin m)))
      (fun v _ ↦ Finset.mem_univ (cls v))).symm

/-- Fiberwise summation identity $\sum_{v \in V} f(\mathrm{cls}(v)) = \sum_j N_j f(j)$. -/
theorem sum_comp_cls_eq_sum_bklClassCount {V : Type*} [Fintype V] {m : ℕ} (cls : V → Fin m)
    (f : Fin m → ℝ) :
    ∑ v : V, f (cls v) = ∑ j : Fin m, (bklClassCount cls j : ℝ) * f j := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := cls) (t := Finset.univ)
    (fun v _ ↦ Finset.mem_univ (cls v))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact (Finset.sum_congr rfl fun v hv ↦ by rw [(Finset.mem_filter.mp hv).2]).trans
    (by simp [bklClassCount_def, bklClassSites_def])

/-- **Exact magnetization reconstruction from BKL class counts**: the total spin $\sum_{v \in V}
s(\omega_v)$ is determined purely by the BKL class histogram $(N_c(\omega))_c$. -/
theorem sum_isingSpin_eq_bklClassCount {V : Type*} [Fintype V] {d : ℕ} (nbr : V → Fin d → V)
    (ω : V → Bool) :
    ∑ v : V, isingSpin (ω v) =
      ∑ c : Fin (2 * (d + 1)),
        (bklClassCount (bklSiteClass nbr ω) c : ℝ) * isingSpin ((bklClassEquiv d).symm c).1 := by
  have hsite : ∀ v : V, isingSpin (ω v) =
      (fun c : Fin (2 * (d + 1)) ↦ isingSpin ((bklClassEquiv d).symm c).1)
        (bklSiteClass nbr ω v) := fun v ↦ by dsimp only; rw [bklClassEquiv_symm_bklSiteClass]
  simp_rw [hsite]
  exact sum_comp_cls_eq_sum_bklClassCount (bklSiteClass nbr ω)
    (fun c ↦ isingSpin ((bklClassEquiv d).symm c).1)

/-- **Exact Hamiltonian reconstruction from BKL class counts**: the exact Ising Hamiltonian
$H_{J, H}(\omega)$ is a linear combination of the BKL class counts $N_c(\omega)$ with per-class
energy weights $-\frac{1}{2} J s(b_c)(2 m_c - d) - H s(b_c)$. -/
theorem isingHamiltonian_neighborCouplingMatrix_eq_bklClassCount {V : Type*} [Fintype V]
    [DecidableEq V] {d : ℕ} (nbr : V → Fin d → V) (J H : ℝ) (ω : V → Bool) :
    isingHamiltonian (neighborCouplingMatrix nbr J) (fun _ ↦ H) ω =
      ∑ c : Fin (2 * (d + 1)),
        (bklClassCount (bklSiteClass nbr ω) c : ℝ) *
          (-(J / 2) * isingSpin ((bklClassEquiv d).symm c).1 *
              (2 * (((bklClassEquiv d).symm c).2.val : ℝ) - (d : ℝ)) -
            H * isingSpin ((bklClassEquiv d).symm c).1) := by
  rw [isingHamiltonian_neighborCouplingMatrix]
  let g : Fin (2 * (d + 1)) → ℝ := fun c ↦
    -(J / 2) * isingSpin ((bklClassEquiv d).symm c).1 *
        (2 * (((bklClassEquiv d).symm c).2.val : ℝ) - (d : ℝ)) -
      H * isingSpin ((bklClassEquiv d).symm c).1
  have hlocal : ∀ v : V,
      -(J / 2) * (∑ k : Fin d, isingSpin (ω v) * isingSpin (ω (nbr v k))) - H * isingSpin (ω v) =
        g (bklSiteClass nbr ω v) := fun v ↦ by
    dsimp only [g]
    rw [← Finset.mul_sum, sum_isingSpin_neighbors, bklClassEquiv_symm_bklSiteClass]; ring
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    Finset.sum_congr rfl fun v _ ↦ hlocal v]
  exact sum_comp_cls_eq_sum_bklClassCount (bklSiteClass nbr ω) g

end BKLClassCounts

/-! ### 2. Exact BKL cumulative-rate class selection and two-stage site sampling -/

section BKLSampling

variable {V : Type*} [Fintype V] {m : ℕ}

/-- Cumulative BKL rate $Q_i = \sum_{j < i} N_j P_j$ across the first $i$ spin classes. -/
def bklCumRate (cls : V → Fin m) (P : Fin m → ℝ) (i : ℕ) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.val < i), (bklClassCount cls j : ℝ) * P j
theorem bklCumRate_def (cls : V → Fin m) (P : Fin m → ℝ) (i : ℕ) :
    bklCumRate cls P i =
      ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.val < i), (bklClassCount cls j : ℝ) * P j := rfl
@[simp, grind =] theorem bklCumRate_zero (cls : V → Fin m) (P : Fin m → ℝ) :
    bklCumRate cls P 0 = 0 := by simp [bklCumRate_def]

/-- One-step recurrence $Q_{k + 1} = Q_k + N_k P_k$ for $k \in \mathrm{Fin}\, m$. -/
theorem bklCumRate_succ (cls : V → Fin m) (P : Fin m → ℝ) (k : Fin m) :
    bklCumRate cls P (k.val + 1) = bklCumRate cls P k.val + (bklClassCount cls k : ℝ) * P k := by
  rw [bklCumRate_def, bklCumRate_def]
  have hfilt : Finset.univ.filter (fun j : Fin m ↦ j.val < k.val + 1) =
      insert k (Finset.univ.filter (fun j : Fin m ↦ j.val < k.val)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
  rw [hfilt, Finset.sum_insert (by simp), add_comm]

/-- Total BKL escape rate $Q_{\max} = \sum_{j \in \mathrm{Fin}\, m} N_j P_j$. -/
def bklTotalRate (cls : V → Fin m) (P : Fin m → ℝ) : ℝ :=
  ∑ j : Fin m, (bklClassCount cls j : ℝ) * P j
theorem bklTotalRate_def (cls : V → Fin m) (P : Fin m → ℝ) :
    bklTotalRate cls P = ∑ j : Fin m, (bklClassCount cls j : ℝ) * P j := rfl
@[simp, grind =] theorem bklCumRate_eq_bklTotalRate (cls : V → Fin m) (P : Fin m → ℝ) :
    bklCumRate cls P m = bklTotalRate cls P := by
  rw [bklCumRate_def, bklTotalRate_def]
  have hfilt : Finset.univ.filter (fun j : Fin m ↦ j.val < m) = Finset.univ := by ext j; simp
  rw [hfilt]

/-- `bklTotalRate cls P` equals the sitewise sum of rates $\sum_{v \in V} P(\mathrm{cls}(v))$. -/
theorem bklTotalRate_eq_sum_sites (cls : V → Fin m) (P : Fin m → ℝ) :
    bklTotalRate cls P = ∑ v : V, P (cls v) := (sum_comp_cls_eq_sum_bklClassCount cls P).symm

/-- For nonnegative class rates $P_j \ge 0$, `bklCumRate cls P` is monotone nondecreasing in $i$. -/
theorem monotone_bklCumRate {cls : V → Fin m} {P : Fin m → ℝ} (hP : ∀ j, 0 ≤ P j) :
    Monotone (bklCumRate cls P) := fun _ _ hab ↦ by
  rw [bklCumRate_def, bklCumRate_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_)
    (fun j _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (hP j))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega

/-- For nonnegative class rates $P_j \ge 0$, $0 \le Q_i \le Q_{\max}$ for $i \le m$. -/
theorem bklCumRate_bounds {cls : V → Fin m} {P : Fin m → ℝ} (hP : ∀ j, 0 ≤ P j) (i : ℕ)
    (hi : i ≤ m) : 0 ≤ bklCumRate cls P i ∧ bklCumRate cls P i ≤ bklTotalRate cls P :=
  ⟨by simpa only [bklCumRate_zero] using monotone_bklCumRate hP (Nat.zero_le i),
    by simpa only [bklCumRate_eq_bklTotalRate] using monotone_bklCumRate hP hi⟩

/-- For nonnegative class rates $P_j \ge 0$, `bklTotalRate cls P` is nonnegative. -/
theorem bklTotalRate_nonneg {cls : V → Fin m} {P : Fin m → ℝ} (hP : ∀ j, 0 ≤ P j) :
    0 ≤ bklTotalRate cls P := Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (hP j)

/-- For $P_j \ge 0$, $Q_{\max} > 0$ iff at least one site has strictly positive class rate. -/
theorem bklTotalRate_pos_iff {cls : V → Fin m} {P : Fin m → ℝ} (hP : ∀ j, 0 ≤ P j) :
    0 < bklTotalRate cls P ↔ ∃ v : V, 0 < P (cls v) := by
  rw [bklTotalRate_eq_sum_sites, Finset.sum_pos_iff_of_nonneg fun v _ ↦ hP (cls v)]; simp

/-- BKL threshold condition $Q_k \le u_1 Q_{\max} < Q_{k + 1}$ identifying class $k$. -/
def bklInClassInterval (cls : V → Fin m) (P : Fin m → ℝ) (k : Fin m) (u₁ : ℝ) : Prop :=
  bklCumRate cls P k.val ≤ u₁ * bklTotalRate cls P ∧
    u₁ * bklTotalRate cls P < bklCumRate cls P (k.val + 1)
@[simp, grind =] theorem bklInClassInterval_iff (cls : V → Fin m) (P : Fin m → ℝ) (k : Fin m)
    (u₁ : ℝ) :
    bklInClassInterval cls P k u₁ ↔
      bklCumRate cls P k.val ≤ u₁ * bklTotalRate cls P ∧
        u₁ * bklTotalRate cls P < bklCumRate cls P (k.val + 1) := Iff.rfl

/-- **Rejection-free property of BKL class selection**: whenever $P_j \ge 0$ and class $k$ satisfies
`bklInClassInterval cls P k u₁`, necessarily $N_k > 0$ and $P_k > 0$. -/
theorem pos_of_bklInClassInterval {cls : V → Fin m} {P : Fin m → ℝ} (hP : ∀ j, 0 ≤ P j)
    {k : Fin m} {u₁ : ℝ} (hk : bklInClassInterval cls P k u₁) :
    0 < bklClassCount cls k ∧ 0 < P k := by
  have hprod : 0 < (bklClassCount cls k : ℝ) * P k := by
    linarith [bklCumRate_succ cls P k, hk.1, hk.2]
  refine ⟨?_, ?_⟩
  · by_contra h0; rw [Nat.eq_zero_of_not_pos h0, Nat.cast_zero, zero_mul] at hprod
    exact lt_irrefl 0 hprod
  · by_contra h0; rw [le_antisymm (not_lt.mp h0) (hP k), mul_zero] at hprod
    exact lt_irrefl 0 hprod

/-- At most one class $k \in \mathrm{Fin}\, m$ can satisfy `bklInClassInterval cls P k u₁` when
$P_j \ge 0$. -/
theorem bklInClassInterval_unique {cls : V → Fin m} {P : Fin m → ℝ} (hP : ∀ j, 0 ≤ P j)
    {k₁ k₂ : Fin m} {u₁ : ℝ} (h₁ : bklInClassInterval cls P k₁ u₁)
    (h₂ : bklInClassInterval cls P k₂ u₁) : k₁ = k₂ := by
  rcases lt_trichotomy k₁.val k₂.val with hlt | heq | hgt
  · linarith [monotone_bklCumRate (cls := cls) hP (Nat.succ_le_of_lt hlt), h₁.2, h₂.1]
  · exact Fin.ext heq
  · linarith [monotone_bklCumRate (cls := cls) hP (Nat.succ_le_of_lt hgt), h₂.2, h₁.1]

/-- **Exact existence and uniqueness of BKL class selection**: for $P_j \ge 0$, $Q_{\max} > 0$,
and any $u_1 \in [0, 1)$, there exists a unique class $k \in \mathrm{Fin}\, m$ with
$Q_k \le u_1 Q_{\max} < Q_{k + 1}$. -/
theorem existsUnique_bklInClassInterval {cls : V → Fin m} {P : Fin m → ℝ} (hP : ∀ j, 0 ≤ P j)
    (hQ : 0 < bklTotalRate cls P) {u₁ : ℝ} (hu₁ : u₁ ∈ Set.Ico (0 : ℝ) 1) :
    ∃! k : Fin m, bklInClassInterval cls P k u₁ := by
  have hm : 0 < m := by
    by_contra hm0
    have hz : m = 0 := Nat.eq_zero_of_not_pos hm0; subst hz
    have h0 : bklTotalRate cls P = 0 := by
      rw [bklTotalRate_def]; exact Finset.sum_eq_zero fun j _ ↦ Fin.elim0 j
    linarith
  let S : Finset (Fin m) :=
    Finset.univ.filter fun k : Fin m ↦ u₁ * bklTotalRate cls P < bklCumRate cls P (k.val + 1)
  have hS : S.Nonempty := ⟨⟨m - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    dsimp only; rw [show m - 1 + 1 = m by omega, bklCumRate_eq_bklTotalRate]; nlinarith [hu₁.2]⟩⟩
  let k₀ : Fin m := S.min' hS
  have hk₀_upper : u₁ * bklTotalRate cls P < bklCumRate cls P (k₀.val + 1) :=
    (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
  have hk₀_lower : bklCumRate cls P k₀.val ≤ u₁ * bklTotalRate cls P := by
    rcases eq_or_ne k₀.val 0 with h0 | hpos
    · rw [h0, bklCumRate_zero]; exact mul_nonneg hu₁.1 hQ.le
    · let k' : Fin m := ⟨k₀.val - 1, by omega⟩
      have hk'_not : k' ∉ S := fun hmem ↦ by
        have hle : k₀ ≤ k' := Finset.min'_le S k' hmem
        change k₀.val ≤ k₀.val - 1 at hle; omega
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk'_not
      simpa [k', show k₀.val - 1 + 1 = k₀.val by omega] using hk'_not
  exact ⟨k₀, ⟨hk₀_lower, hk₀_upper⟩, fun k hk ↦
    bklInClassInterval_unique hP hk ⟨hk₀_lower, hk₀_upper⟩⟩

/-- Canonical BKL class selector returning the unique class $k \in \mathrm{Fin}\, m$ with
$Q_k \le u_1 Q_{\max} < Q_{k + 1}$ for $u_1 \in [0, 1)$ and $Q_{\max} > 0$. -/
noncomputable def bklSelectClass {cls : V → Fin m} {P : Fin m → ℝ} (hP : ∀ j, 0 ≤ P j)
    (hQ : 0 < bklTotalRate cls P) {u₁ : ℝ} (hu₁ : u₁ ∈ Set.Ico (0 : ℝ) 1) : Fin m :=
  (existsUnique_bklInClassInterval hP hQ hu₁).choose
theorem bklSelectClass_spec {cls : V → Fin m} {P : Fin m → ℝ} (hP : ∀ j, 0 ≤ P j)
    (hQ : 0 < bklTotalRate cls P) {u₁ : ℝ} (hu₁ : u₁ ∈ Set.Ico (0 : ℝ) 1) :
    bklInClassInterval cls P (bklSelectClass hP hQ hu₁) u₁ :=
  (existsUnique_bklInClassInterval hP hQ hu₁).choose_spec.1
theorem bklSelectClass_eq {cls : V → Fin m} {P : Fin m → ℝ} (hP : ∀ j, 0 ≤ P j)
    (hQ : 0 < bklTotalRate cls P) {u₁ : ℝ} (hu₁ : u₁ ∈ Set.Ico (0 : ℝ) 1) {k : Fin m}
    (hk : bklInClassInterval cls P k u₁) : bklSelectClass hP hQ hu₁ = k :=
  ((existsUnique_bklInClassInterval hP hQ hu₁).choose_spec.2 k hk).symm
theorem bklSelectClass_pos {cls : V → Fin m} {P : Fin m → ℝ} (hP : ∀ j, 0 ≤ P j)
    (hQ : 0 < bklTotalRate cls P) {u₁ : ℝ} (hu₁ : u₁ ∈ Set.Ico (0 : ℝ) 1) :
    0 < bklClassCount cls (bklSelectClass hP hQ hu₁) ∧ 0 < P (bklSelectClass hP hQ hu₁) :=
  pos_of_bklInClassInterval hP (bklSelectClass_spec hP hQ hu₁)

/-- For $Q_{\max} > 0$, `{u₁ | bklInClassInterval cls P k u₁}` equals
$[Q_k / Q_{\max},\, Q_{k + 1} / Q_{\max})$. -/
theorem setOf_bklInClassInterval_eq_Ico (cls : V → Fin m) (P : Fin m → ℝ)
    (hQ : 0 < bklTotalRate cls P) (k : Fin m) :
    {u₁ : ℝ | bklInClassInterval cls P k u₁} =
      Set.Ico (bklCumRate cls P k.val / bklTotalRate cls P)
        (bklCumRate cls P (k.val + 1) / bklTotalRate cls P) := by
  ext u₁; change bklInClassInterval cls P k u₁ ↔ _
  rw [bklInClassInterval_iff, Set.mem_Ico, div_le_iff₀ hQ, lt_div_iff₀ hQ]

/-- Lebesgue restriction of `volume` to `[0, 1]` coincides with `TauCeti.Probability.uniformMeasure
0 1` (since `{0}` has Lebesgue measure zero). -/
theorem restrict_Icc_zero_one_eq_uniformMeasure :
    volume.restrict (Set.Icc (0 : ℝ) 1) = TauCeti.Probability.uniformMeasure 0 1 := by
  ext s hs
  rw [Measure.restrict_apply hs, TauCeti.Probability.uniformMeasure_apply, sub_zero,
    ENNReal.ofReal_one, inv_one, one_mul]
  refine le_antisymm ?_ (measure_mono (Set.inter_subset_inter_right s Set.Ioc_subset_Icc_self))
  have hsub : s ∩ Set.Icc (0 : ℝ) 1 ⊆ (s ∩ Set.Ioc (0 : ℝ) 1) ∪ {0} := fun x ⟨hxs, hx0, hx1⟩ ↦ by
    rcases eq_or_lt_of_le hx0 with rfl | hpos
    · exact Or.inr (Set.mem_singleton 0)
    · exact Or.inl ⟨hxs, hpos, hx1⟩
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans_eq (by simp))

/-- **Exact BKL class-selection probability under `uniformMeasure 0 1`**: for $P_j \ge 0$ and
$Q_{\max} > 0$, drawing $u_1$ uniformly on $[0, 1]$ selects class $k \in \mathrm{Fin}\, m$ with
exact probability $(N_k P_k) / Q_{\max}$. -/
theorem uniformMeasure_real_bklInClassInterval {cls : V → Fin m} {P : Fin m → ℝ}
    (hP : ∀ j, 0 ≤ P j) (hQ : 0 < bklTotalRate cls P) (k : Fin m) :
    (TauCeti.Probability.uniformMeasure 0 1).real {u₁ | bklInClassInterval cls P k u₁} =
      ((bklClassCount cls k : ℝ) * P k) / bklTotalRate cls P := by
  set Qmax := bklTotalRate cls P
  set a := bklCumRate cls P k.val / Qmax
  set b := bklCumRate cls P (k.val + 1) / Qmax
  have ha0 : 0 ≤ a := div_nonneg (bklCumRate_bounds hP k.val k.isLt.le).1 hQ.le
  have hb1 : b ≤ 1 := (div_le_one hQ).mpr (bklCumRate_bounds hP (k.val + 1) k.isLt).2
  have hba : b - a = ((bklClassCount cls k : ℝ) * P k) / Qmax := by
    dsimp only [a, b]; rw [bklCumRate_succ, ← sub_div]; ring
  rw [setOf_bklInClassInterval_eq_Ico cls P hQ k, measureReal_def,
    TauCeti.Probability.uniformMeasure_apply, sub_zero, ENNReal.ofReal_one, inv_one, one_mul]
  have hvol : volume (Set.Ico a b ∩ Set.Ioc (0 : ℝ) 1) = ENNReal.ofReal (b - a) := by
    rcases le_or_gt b a with hle | hlt
    · rw [Set.Ico_eq_empty (not_lt.mpr hle), Set.empty_inter, measure_empty,
        ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr hle)]
    · exact le_antisymm ((measure_mono Set.inter_subset_left).trans_eq Real.volume_Ico)
        (Real.volume_Ioo.symm.trans_le (measure_mono fun x hx ↦
          ⟨⟨hx.1.le, hx.2⟩, ⟨lt_of_le_of_lt ha0 hx.1, hx.2.le.trans hb1⟩⟩))
  rw [hvol, hba, ENNReal.toReal_ofReal (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hP k)) hQ.le)]

/-- **Exact BKL class-selection probability on `[0, 1]`** under `volume.restrict (Set.Icc 0 1)`. -/
theorem measureReal_restrict_Icc_bklInClassInterval {cls : V → Fin m} {P : Fin m → ℝ}
    (hP : ∀ j, 0 ≤ P j) (hQ : 0 < bklTotalRate cls P) (k : Fin m) :
    (volume.restrict (Set.Icc (0 : ℝ) 1)).real {u₁ | bklInClassInterval cls P k u₁} =
      ((bklClassCount cls k : ℝ) * P k) / bklTotalRate cls P := by
  rw [restrict_Icc_zero_one_eq_uniformMeasure]; exact uniformMeasure_real_bklInClassInterval hP hQ k

/-- **Two-stage BKL site-selection law** (Table I, Steps 4–5): choosing class $k$ via
`bklInClassInterval` under $u_1 \sim \mathrm{Uniform}[0, 1]$ and then choosing a spin uniformly from
`bklClassSites cls k` via `Measure.uniformOfFinset` selects each individual site $v \in V$ with
exact probability $P(\mathrm{cls}(v)) / Q_{\max}$. -/
theorem sum_bklClassProb_mul_uniformOfFinset [MeasurableSpace V] [MeasurableSingletonClass V]
    {cls : V → Fin m} {P : Fin m → ℝ} (hP : ∀ j, 0 ≤ P j) (hQ : 0 < bklTotalRate cls P) (v : V) :
    (∑ k : Fin m,
        (TauCeti.Probability.uniformMeasure 0 1).real {u₁ | bklInClassInterval cls P k u₁} *
          (Measure.uniformOfFinset (bklClassSites cls k)).real {v}) =
      P (cls v) / bklTotalRate cls P := by
  rw [Finset.sum_eq_single (cls v)]
  · rw [uniformMeasure_real_bklInClassInterval hP hQ (cls v), measureReal_def,
      Measure.uniformOfFinset_apply_singleton_of_mem ((mem_bklClassSites cls (cls v) v).mpr rfl),
      ← bklClassCount_def, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    have hN : (bklClassCount cls (cls v) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (bklClassCount_pos_self cls v).ne'
    field_simp [hN]
  · intro k _ hne
    have hnot : v ∉ bklClassSites cls k := by rw [mem_bklClassSites]; exact hne.symm
    have hz : (Measure.uniformOfFinset (bklClassSites cls k)).real {v} = 0 := by
      rw [measureReal_def, Measure.uniformOfFinset_apply_singleton_of_notMem hnot,
        ENNReal.toReal_zero]
    rw [hz, mul_zero]
  · intro hv; exact (hv (Finset.mem_univ _)).elim

end BKLSampling

/-! ### 3. Exponential holding-time update and competing exponential clocks -/

section BKLHoldingTime

/-- Continuous simulation time increment $\Delta t = -\ln(u_2) / Q_{\max}$ of the BKL algorithm. -/
noncomputable def bklTimeIncrement (Qmax u₂ : ℝ) : ℝ := -Real.log u₂ / Qmax
theorem bklTimeIncrement_def (Qmax u₂ : ℝ) :
    bklTimeIncrement Qmax u₂ = -Real.log u₂ / Qmax := rfl
@[simp, grind =] theorem bklTimeIncrement_one (Qmax : ℝ) : bklTimeIncrement Qmax 1 = 0 := by
  simp [bklTimeIncrement_def]

/-- For $Q_{\max} > 0$ and $u_2 \in (0, 1]$, `bklTimeIncrement Qmax u₂ ≥ 0`. -/
theorem bklTimeIncrement_nonneg {Qmax u₂ : ℝ} (hQ : 0 < Qmax) (hu₂ : u₂ ∈ Set.Ioc (0 : ℝ) 1) :
    0 ≤ bklTimeIncrement Qmax u₂ :=
  div_nonneg (neg_nonneg.mpr (Real.log_nonpos hu₂.1.le hu₂.2)) hQ.le

/-- For $Q_{\max} > 0$ and $u_2 \in (0, 1)$, `bklTimeIncrement Qmax u₂ > 0`. -/
theorem bklTimeIncrement_pos {Qmax u₂ : ℝ} (hQ : 0 < Qmax) (hu₂ : u₂ ∈ Set.Ioo (0 : ℝ) 1) :
    0 < bklTimeIncrement Qmax u₂ :=
  div_pos (neg_pos.mpr (Real.log_neg hu₂.1 hu₂.2)) hQ

/-- Threshold inversion for `bklTimeIncrement`: when $Q_{\max} > 0$ and $u_2 > 0$,
$t < -\ln(u_2) / Q_{\max} \iff u_2 < \exp(-Q_{\max} t)$. -/
theorem lt_bklTimeIncrement_iff {Qmax u₂ : ℝ} (hQ : 0 < Qmax) (hu₂ : 0 < u₂) (t : ℝ) :
    t < bklTimeIncrement Qmax u₂ ↔ u₂ < Real.exp (-(Qmax * t)) := by
  rw [bklTimeIncrement_def, lt_div_iff₀ hQ,
    show (t * Qmax < -Real.log u₂) ↔ (Real.log u₂ < -(Qmax * t)) by
      constructor <;> intro h <;> linarith,
    Real.log_lt_iff_lt_exp hu₂]

/-- Upper-threshold inversion: when $Q_{\max} > 0$ and $u_2 > 0$,
$-\ln(u_2) / Q_{\max} \le t \iff \exp(-Q_{\max} t) \le u_2$. -/
theorem bklTimeIncrement_le_iff {Qmax u₂ : ℝ} (hQ : 0 < Qmax) (hu₂ : 0 < u₂) (t : ℝ) :
    bklTimeIncrement Qmax u₂ ≤ t ↔ Real.exp (-(Qmax * t)) ≤ u₂ := by
  rw [← not_lt, lt_bklTimeIncrement_iff hQ hu₂, not_lt]

private lemma measurable_bklTimeIncrement (Qmax : ℝ) : Measurable (bklTimeIncrement Qmax) := by
  rw [show bklTimeIncrement Qmax = fun u₂ ↦ -Real.log u₂ / Qmax from rfl]; fun_prop

/-- **Exact exponential law of the BKL time step**: for $Q_{\max} > 0$, pushing
`TauCeti.Probability.uniformMeasure 0 1` forward along `u₂ ↦ -Real.log u₂ / Qmax` yields
`ProbabilityTheory.expMeasure Qmax` ($\mathrm{Exp}(Q_{\max})$). -/
theorem map_bklTimeIncrement_uniformMeasure {Qmax : ℝ} (hQ : 0 < Qmax) :
    (TauCeti.Probability.uniformMeasure 0 1).map (bklTimeIncrement Qmax) = expMeasure Qmax := by
  have hmeas := measurable_bklTimeIncrement Qmax
  let _ : IsProbabilityMeasure (expMeasure Qmax) := isProbabilityMeasure_expMeasure hQ
  let _ : IsProbabilityMeasure
      ((TauCeti.Probability.uniformMeasure 0 1).map (bklTimeIncrement Qmax)) :=
    ⟨by rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  apply Measure.eq_of_cdf; ext x
  rw [cdf_eq_real, map_measureReal_apply hmeas measurableSet_Iic, cdf_expMeasure_eq hQ x,
    measureReal_def, TauCeti.Probability.uniformMeasure_apply, sub_zero, ENNReal.ofReal_one,
    inv_one, one_mul]
  by_cases hx : 0 ≤ x
  · have hexp_le : Real.exp (-(Qmax * x)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hset : bklTimeIncrement Qmax ⁻¹' Set.Iic x ∩ Set.Ioc (0 : ℝ) 1 =
        Set.Icc (Real.exp (-(Qmax * x))) 1 := by
      ext u₂
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioc, Set.mem_Icc]
      refine ⟨fun ⟨hle, hu0, hu1⟩ ↦ ⟨(bklTimeIncrement_le_iff hQ hu0 x).mp hle, hu1⟩,
        fun ⟨hlo, hu1⟩ ↦ ?_⟩
      have hu0 : 0 < u₂ := lt_of_lt_of_le (Real.exp_pos _) hlo
      exact ⟨(bklTimeIncrement_le_iff hQ hu0 x).mpr hlo, hu0, hu1⟩
    rw [hset, Real.volume_Icc, ite_eq_left hx, ENNReal.toReal_ofReal (sub_nonneg.mpr hexp_le)]
  · have hexp_gt : 1 < Real.exp (-(Qmax * x)) :=
      Real.one_lt_exp_iff.mpr (by nlinarith [not_le.mp hx])
    have hempty : bklTimeIncrement Qmax ⁻¹' Set.Iic x ∩ Set.Ioc (0 : ℝ) 1 = ∅ := by
      ext u₂
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioc,
        Set.mem_empty_iff_false, iff_false, not_and]
      intro hle hu0 _; linarith [(bklTimeIncrement_le_iff hQ hu0 x).mp hle]
    rw [hempty, measure_empty, ENNReal.toReal_zero, ite_eq_right hx]

/-- Pushing `volume.restrict (Set.Icc 0 1)` forward along `bklTimeIncrement Qmax` ($Q_{\max} > 0$)
yields `expMeasure Qmax`. -/
theorem map_bklTimeIncrement_restrict_Icc {Qmax : ℝ} (hQ : 0 < Qmax) :
    (volume.restrict (Set.Icc (0 : ℝ) 1)).map (bklTimeIncrement Qmax) = expMeasure Qmax := by
  rw [restrict_Icc_zero_one_eq_uniformMeasure]; exact map_bklTimeIncrement_uniformMeasure hQ

/-- **Survival function of the BKL time increment**: for $Q_{\max} > 0$,
$\mathbb{P}_{u_2 \sim \mathrm{Unif}(0, 1]}(\Delta t > t) = \exp(-Q_{\max} t)$ for $t \ge 0$. -/
theorem uniformMeasure_real_lt_bklTimeIncrement {Qmax : ℝ} (hQ : 0 < Qmax) (t : ℝ) :
    (TauCeti.Probability.uniformMeasure 0 1).real {u₂ | t < bklTimeIncrement Qmax u₂} =
      if 0 ≤ t then Real.exp (-(Qmax * t)) else 1 := by
  have hmeas := measurable_bklTimeIncrement Qmax
  change (TauCeti.Probability.uniformMeasure 0 1).real (bklTimeIncrement Qmax ⁻¹' Set.Ioi t) = _
  rw [← map_measureReal_apply hmeas measurableSet_Ioi, map_bklTimeIncrement_uniformMeasure hQ,
    TauCeti.Probability.measureReal_Ioi_expMeasure hQ t]

/-- **Expected BKL time increment**: for $Q_{\max} > 0$,
$\mathbb{E}_{u_2 \sim \mathrm{Unif}(0, 1]}[-\ln(u_2) / Q_{\max}] = Q_{\max}^{-1}$. -/
theorem integral_bklTimeIncrement_uniformMeasure {Qmax : ℝ} (hQ : 0 < Qmax) :
    ∫ u₂, bklTimeIncrement Qmax u₂ ∂(TauCeti.Probability.uniformMeasure 0 1) = Qmax⁻¹ := by
  have hmeas := measurable_bklTimeIncrement Qmax
  rw [← TauCeti.Probability.integral_id_expMeasure hQ, ← map_bklTimeIncrement_uniformMeasure hQ]
  exact (integral_map hmeas.aemeasurable aestronglyMeasurable_id).symm

/-- **Competing independent exponential clocks**: for any nonempty finite family of independent
exponential clocks $T_i \sim \mathrm{Exp}(r_i)$ ($r_i > 0$), the first transition time
$\min_{i \in \iota} T_i$ has exact exponential law $\mathrm{Exp}(\sum_{i \in \iota} r_i)$. -/
theorem hasLaw_inf_expMeasure {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    {P : Measure Ω} {r : ι → ℝ} {T : ι → Ω → ℝ} (hr : ∀ i, 0 < r i)
    (hindep : iIndepFun T P) (hlaw : ∀ i, HasLaw (T i) (expMeasure (r i)) P) :
    HasLaw (fun ω ↦ Finset.univ.inf' Finset.univ_nonempty fun i ↦ T i ω)
      (expMeasure (∑ i : ι, r i)) P := by
  have hsum : 0 < ∑ i : ι, r i := Finset.sum_pos (fun i _ ↦ hr i) Finset.univ_nonempty
  let _ : ∀ i, IsProbabilityMeasure (expMeasure (r i)) :=
    fun i ↦ isProbabilityMeasure_expMeasure (hr i)
  let _ : IsProbabilityMeasure (expMeasure (∑ i : ι, r i)) := isProbabilityMeasure_expMeasure hsum
  let _ : IsProbabilityMeasure P := (hlaw (Classical.arbitrary ι)).isProbabilityMeasure
  have hmin : AEMeasurable (fun ω ↦ Finset.univ.inf' Finset.univ_nonempty fun i ↦ T i ω) P := by
    simp_rw [Finset.inf'_univ_eq_ciInf]; exact AEMeasurable.iInf fun i ↦ (hlaw i).aemeasurable
  refine ⟨hmin, Measure.eq_of_cdf _ _ ?_⟩; ext x
  rw [TauCeti.Probability.cdf_min_indep hindep hlaw x, cdf_expMeasure_eq hsum x]
  by_cases hx : 0 ≤ x
  · have hterm : ∀ i : ι, 1 - cdf (expMeasure (r i)) x = Real.exp (-(r i * x)) := fun i ↦ by
      rw [cdf_expMeasure_eq (hr i) x, ite_eq_left hx]; ring
    simp_rw [hterm]; rw [← Real.exp_sum, ite_eq_left hx]
    congr 2; rw [Finset.sum_neg_distrib, ← Finset.sum_mul]
  · have hterm : ∀ i : ι, 1 - cdf (expMeasure (r i)) x = 1 := fun i ↦ by
      rw [cdf_expMeasure_eq (hr i) x, ite_eq_right hx, sub_zero]
    simp_rw [hterm]; rw [Finset.prod_const_one, sub_self, ite_eq_right hx]

end BKLHoldingTime

end Papers.arxiv_2607_16735

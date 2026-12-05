module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brieuc Le roux Tardif, "Price Information
   Is Not Enough: Ordering and Decision Rules in Storage Bidding", arXiv:2608.08377 (v1),
   https://arxiv.org/abs/2608.08377. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Sort
public import Papers.arxiv_2608_08377.FeasibleSet
public import Papers.arxiv_2608_08377.PhysicalAsset

/-!
# Relaxed Storage Feasible Set and Energy Transport Decomposition

This module formalizes the intra-day state-of-charge relaxation $\tilde X \supseteq X$ of
Section IV.C and the energy transport decomposition and continuous-knapsack greedy pairing
machinery of Appendix B of Brieuc Le Roux-Tardif, *Price Information Is Not Enough: Ordering and
Decision Rules in Storage Bidding* (`arXiv:2608.08377v1`), verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_08377.relaxedStorageSet`: relaxed feasible schedule set
  $\tilde X \subseteq \mathbb{R}^n$ keeping per-interval power caps, daily discharge budget $B$,
  and efficiency-balanced daily energy while dropping intra-day state-of-charge bounds, together
  with inclusions `physicalStorageSet_subset_relaxedStorageSet` and
  `physicalStorageSetWithExclusion_subset_relaxedStorageSet`, compactness, and throughput bound.
* `Papers.arxiv_2608_08377.IsValidTransport`, `Papers.arxiv_2608_08377.transportSchedule`:
  energy transport plans $m_{ij} \ge 0$, separable revenue representation
  `revenue_transportSchedule`, and marginal realizability
  `exists_isValidTransport_transportSchedule_eq`.
* `Papers.arxiv_2608_08377.maxTradedMass`, `Papers.arxiv_2608_08377.pairCellCap`,
  `Papers.arxiv_2608_08377.greedyPairTransport`, `Papers.arxiv_2608_08377.greedyPairSchedule`,
  `Papers.arxiv_2608_08377.canonicalGreedySchedule`: continuous-knapsack slot masses, greedy
  sorted-pairing schedule, rank/monotone invariance properties, and sorted-spread upper bounds
  preparing Proposition 3.
-/

public section

open Set PaperLib
open scoped BigOperators

namespace Papers.arxiv_2608_08377

/-! ### Section IV.C & Appendix B.1: Relaxed feasible set $\tilde X$ -/

section RelaxedStorageSet

variable {n : ℕ}

/-- Relaxed storage feasible set $\tilde X \subseteq \mathbb{R}^n$ keeping per-interval power
caps $0 \le c_t, d_t \le P_{\max} \Delta t$, daily discharge budget $\sum_t d_t \le B$, and
efficiency-balanced daily energy $\sum_t \eta c_t = \sum_t d_t / \eta$ while dropping intra-day
state-of-charge trajectory bounds (Section IV.C, lines 340–346 & Appendix B, lines 904–908). -/
def relaxedStorageSet (Pmax Δt η B : ℝ) : Set (Fin n → ℝ) :=
  {x : Fin n → ℝ | ∃ c d : Fin n → ℝ,
    x = d - c ∧
    (∀ t : Fin n, 0 ≤ c t ∧ c t ≤ Pmax * Δt) ∧
    (∀ t : Fin n, 0 ≤ d t ∧ d t ≤ Pmax * Δt) ∧
    ∑ t : Fin n, d t ≤ B ∧
    ∑ t : Fin n, η * c t = ∑ t : Fin n, d t / η}

/-- Definitional unfolding of `relaxedStorageSet`. -/
theorem relaxedStorageSet_def (Pmax Δt η B : ℝ) :
    relaxedStorageSet (n := n) Pmax Δt η B =
      {x : Fin n → ℝ | ∃ c d : Fin n → ℝ,
        x = d - c ∧ (∀ t : Fin n, 0 ≤ c t ∧ c t ≤ Pmax * Δt) ∧
        (∀ t : Fin n, 0 ≤ d t ∧ d t ≤ Pmax * Δt) ∧
        ∑ t : Fin n, d t ≤ B ∧ ∑ t : Fin n, η * c t = ∑ t : Fin n, d t / η} := by rfl

/-- Membership characterization for `relaxedStorageSet`. -/
@[simp, grind =]
theorem mem_relaxedStorageSet_iff {Pmax Δt η B : ℝ} {x : Fin n → ℝ} :
    x ∈ relaxedStorageSet Pmax Δt η B ↔
      ∃ c d : Fin n → ℝ,
        x = d - c ∧ (∀ t : Fin n, 0 ≤ c t ∧ c t ≤ Pmax * Δt) ∧
        (∀ t : Fin n, 0 ≤ d t ∧ d t ≤ Pmax * Δt) ∧
        ∑ t : Fin n, d t ≤ B ∧ ∑ t : Fin n, η * c t = ∑ t : Fin n, d t / η := Iff.rfl

/-- Inclusion $X \subseteq \tilde X$ of the physical storage feasible set inside its intra-day
state-of-charge relaxation (Section IV.C, line 340). -/
theorem physicalStorageSet_subset_relaxedStorageSet (Pmax Δt Emax e₀ η B : ℝ) :
    physicalStorageSet (n := n) Pmax Δt Emax e₀ η B ⊆ relaxedStorageSet Pmax Δt η B := by
  intro x hx
  rw [mem_physicalStorageSet_iff] at hx
  rcases hx with ⟨c, d, hx_eq, hc, hd, _, hdB, hlast⟩
  rw [socTrajectory_last_eq_init_iff] at hlast
  exact ⟨c, d, hx_eq, hc, hd, hdB, hlast⟩

/-- Inclusion $X_{\mathrm{excl}} \subseteq \tilde X$ of the physical storage feasible set with
simultaneous charge/discharge exclusion inside `relaxedStorageSet`. -/
theorem physicalStorageSetWithExclusion_subset_relaxedStorageSet (Pmax Δt Emax e₀ η B : ℝ) :
    physicalStorageSetWithExclusion (n := n) Pmax Δt Emax e₀ η B ⊆
      relaxedStorageSet Pmax Δt η B :=
  (physicalStorageSetWithExclusion_subset Pmax Δt Emax e₀ η B).trans
    (physicalStorageSet_subset_relaxedStorageSet Pmax Δt Emax e₀ η B)

/-- Membership of the idle zero schedule in `relaxedStorageSet`. -/
theorem zero_mem_relaxedStorageSet {Pmax Δt η B : ℝ} (hP : 0 ≤ Pmax * Δt) (hB : 0 ≤ B) :
    (0 : Fin n → ℝ) ∈ relaxedStorageSet (n := n) Pmax Δt η B :=
  ⟨0, 0, by simp, fun _ ↦ ⟨le_rfl, hP⟩, fun _ ↦ ⟨le_rfl, hP⟩, by simp [hB], by simp⟩

/-- Nonemptiness of `relaxedStorageSet` under nonnegative power and budget bounds. -/
theorem relaxedStorageSet_nonempty {Pmax Δt η B : ℝ} (hP : 0 ≤ Pmax * Δt) (hB : 0 ≤ B) :
    (relaxedStorageSet (n := n) Pmax Δt η B).Nonempty :=
  ⟨0, zero_mem_relaxedStorageSet hP hB⟩

/-- Every schedule in `relaxedStorageSet` obeys the cycle-budget $\ell_1$ throughput bound
$\|x\|_1 \le (1 + 1/\eta^2) B$. -/
theorem l1Norm_le_of_mem_relaxedStorageSet {Pmax Δt η B : ℝ} (hη : 0 < η)
    {x : Fin n → ℝ} (hx : x ∈ relaxedStorageSet Pmax Δt η B) :
    Optimization.l1Norm x ≤ (1 + 1 / η ^ 2) * B := by
  rcases hx with ⟨c, d, rfl, hc, hd, hdB, hbal⟩
  have hsum_c : ∑ t : Fin n, c t = (1 / η ^ 2) * ∑ t : Fin n, d t := by
    have h1 : η * ∑ t : Fin n, c t = (∑ t : Fin n, d t) / η := by
      rw [Finset.mul_sum, hbal, Finset.sum_div]
    have hη_ne : η ≠ 0 := hη.ne'
    calc ∑ t : Fin n, c t = (η * ∑ t : Fin n, c t) / η := by field_simp
      _ = ((∑ t : Fin n, d t) / η) / η := by rw [h1]
      _ = (1 / η ^ 2) * ∑ t : Fin n, d t := by field_simp
  calc Optimization.l1Norm (d - c) = ∑ t : Fin n, |d t - c t| :=
        Optimization.l1Norm_def (d - c)
    _ ≤ ∑ t : Fin n, (|d t| + |c t|) := Finset.sum_le_sum fun t _ ↦ abs_sub (d t) (c t)
    _ = ∑ t : Fin n, d t + ∑ t : Fin n, c t := by
        rw [Finset.sum_add_distrib]
        congr 1
        · exact Finset.sum_congr rfl fun t _ ↦ abs_of_nonneg (hd t).1
        · exact Finset.sum_congr rfl fun t _ ↦ abs_of_nonneg (hc t).1
    _ = (1 + 1 / η ^ 2) * ∑ t : Fin n, d t := by rw [hsum_c]; ring
    _ ≤ (1 + 1 / η ^ 2) * B := mul_le_mul_of_nonneg_left hdB (by positivity)

/-- At lossless efficiency $\eta = 1$, a schedule belongs to `relaxedStorageSet` if and only if
its daily net energy sums to zero, its $\ell_1$ throughput is at most $2B$, and each coordinate is
bounded by $P_{\max} \Delta t$. -/
theorem mem_relaxedStorageSet_one_iff {Pmax Δt B : ℝ} {x : Fin n → ℝ} :
    x ∈ relaxedStorageSet Pmax Δt 1 B ↔
      ∑ t : Fin n, x t = 0 ∧ Optimization.l1Norm x ≤ 2 * B ∧
      ∀ t : Fin n, |x t| ≤ Pmax * Δt := by
  constructor
  · rintro ⟨c, d, rfl, hc, hd, hdB, hbal⟩
    have hcd : ∑ t : Fin n, c t = ∑ t : Fin n, d t := by simpa using hbal
    refine ⟨?_, ?_, fun t ↦ ?_⟩
    · simp [Finset.sum_sub_distrib, hcd]
    · have hl1 := l1Norm_le_of_mem_relaxedStorageSet (n := n) (Pmax := Pmax) (Δt := Δt)
        (η := 1) (B := B) one_pos ⟨c, d, rfl, hc, hd, hdB, hbal⟩
      linarith
    · rw [Pi.sub_apply, abs_le]
      exact ⟨by linarith [(hd t).1, (hc t).2], by linarith [(hc t).1, (hd t).2]⟩
  · rintro ⟨hsum, hl1, hinf⟩
    let c : Fin n → ℝ := fun t ↦ max (-x t) 0
    let d : Fin n → ℝ := fun t ↦ max (x t) 0
    have hsplit : ∀ t : Fin n, d t - c t = x t := fun t ↦ by
      dsimp [c, d]
      rcases le_total (x t) 0 with ht | ht
      · rw [max_eq_right ht, max_eq_left (neg_nonneg.mpr ht)]; ring
      · rw [max_eq_left ht, max_eq_right (neg_nonpos.mpr ht)]; ring
    have habs : ∀ t : Fin n, d t + c t = |x t| := fun t ↦ by
      dsimp [c, d]
      rcases le_total (x t) 0 with ht | ht
      · rw [max_eq_right ht, max_eq_left (neg_nonneg.mpr ht), abs_of_nonpos ht]; ring
      · rw [max_eq_left ht, max_eq_right (neg_nonpos.mpr ht), abs_of_nonneg ht]; ring
    have hsum_dc : ∑ t : Fin n, d t = ∑ t : Fin n, c t := by
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
      simpa [hsplit] using hsum
    have hsum_abs : ∑ t : Fin n, d t + ∑ t : Fin n, c t = Optimization.l1Norm x := by
      rw [← Finset.sum_add_distrib, Optimization.l1Norm_def]
      exact Finset.sum_congr rfl fun t _ ↦ habs t
    refine ⟨c, d, by ext t; exact (hsplit t).symm, fun t ↦ ?_, fun t ↦ ?_, ?_, ?_⟩
    · exact ⟨le_max_right _ _, max_le ((neg_le_abs (x t)).trans (hinf t))
        ((abs_nonneg (x t)).trans (hinf t))⟩
    · exact ⟨le_max_right _ _, max_le ((le_abs_self (x t)).trans (hinf t))
        ((abs_nonneg (x t)).trans (hinf t))⟩
    · linarith
    · simpa using hsum_dc.symm

/-- Compactness of `relaxedStorageSet` in $\mathbb{R}^n$. -/
theorem isCompact_relaxedStorageSet (Pmax Δt η B : ℝ) :
    IsCompact (relaxedStorageSet (n := n) Pmax Δt η B) := by
  let K : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
    (univ.pi (fun _ : Fin n ↦ Icc 0 (Pmax * Δt)) ×ˢ
        univ.pi (fun _ : Fin n ↦ Icc 0 (Pmax * Δt))) ∩
      {p : (Fin n → ℝ) × (Fin n → ℝ) | ∑ t : Fin n, p.2 t ≤ B} ∩
      {p : (Fin n → ℝ) × (Fin n → ℝ) | ∑ t : Fin n, η * p.1 t = ∑ t : Fin n, p.2 t / η}
  have hbox : IsCompact (univ.pi (fun _ : Fin n ↦ Icc 0 (Pmax * Δt)) ×ˢ
      univ.pi (fun _ : Fin n ↦ Icc 0 (Pmax * Δt))) :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hK_closed : IsClosed K :=
    ((hbox.isClosed).inter (isClosed_le (by fun_prop) continuous_const)).inter
      (isClosed_eq (by fun_prop) (by fun_prop))
  have hK_comp : IsCompact K := hbox.of_isClosed_subset hK_closed (fun _ hp ↦ hp.1.1)
  have himg : relaxedStorageSet (n := n) Pmax Δt η B =
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ p.2 - p.1) '' K := by
    ext x
    simp only [relaxedStorageSet, K, mem_inter_iff, mem_prod, mem_univ_pi, mem_Icc,
      mem_ofPred_eq, mem_image, Prod.exists]
    exact ⟨fun ⟨c, d, hx, h1, h2, h3, h4⟩ ↦ ⟨c, d, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, hx.symm⟩,
      fun ⟨c, d, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, hx⟩ ↦ ⟨c, d, hx.symm, h1, h2, h3, h4⟩⟩
  rw [himg]
  exact hK_comp.image (continuous_snd.sub continuous_fst)

/-- Analytical daily throughput bound $L(\tilde X) \le (1 + 1/\eta^2) B$ on
`relaxedStorageSet`. -/
theorem throughput_relaxedStorageSet_le {Pmax Δt η B : ℝ}
    (hP : 0 ≤ Pmax * Δt) (hη : 0 < η) (hB : 0 ≤ B) :
    throughput (relaxedStorageSet (n := n) Pmax Δt η B) ≤ (1 + 1 / η ^ 2) * B := by
  rw [throughput_def]
  refine csSup_le ((relaxedStorageSet_nonempty hP hB).image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact l1Norm_le_of_mem_relaxedStorageSet hη hx

end RelaxedStorageSet

/-! ### Appendix B.2: Energy transport decomposition and marginal realizability -/

section TransportDecomposition

variable {n : ℕ}

/-- Feasibility predicate for an energy transport matrix $m : \mathrm{Fin}\,n \to \mathrm{Fin}\,n
\to \mathbb{R}$, where $m_{ij} \ge 0$ denotes grid-delivered energy sold in interval $j$ whose
stored energy was purchased in interval $i$, subject to budget $\sum_{i,j} m_{ij} \le B$,
discharge cap $\sum_i m_{ij} \le P_{\max} \Delta t$, and charge cap
$\sum_j m_{ij} \le \eta^2 P_{\max} \Delta t$ (Appendix B, lines 915–920). -/
def IsValidTransport (Pmax Δt η B : ℝ) (m : Fin n → Fin n → ℝ) : Prop :=
  (∀ i j : Fin n, 0 ≤ m i j) ∧ (∑ i : Fin n, ∑ j : Fin n, m i j ≤ B) ∧
  (∀ j : Fin n, ∑ i : Fin n, m i j ≤ Pmax * Δt) ∧
  (∀ i : Fin n, ∑ j : Fin n, m i j ≤ η ^ 2 * (Pmax * Δt))

/-- Definitional unfolding of `IsValidTransport`. -/
theorem isValidTransport_def (Pmax Δt η B : ℝ) (m : Fin n → Fin n → ℝ) :
    IsValidTransport Pmax Δt η B m =
      ((∀ i j : Fin n, 0 ≤ m i j) ∧ (∑ i : Fin n, ∑ j : Fin n, m i j ≤ B) ∧
      (∀ j : Fin n, ∑ i : Fin n, m i j ≤ Pmax * Δt) ∧
      (∀ i : Fin n, ∑ j : Fin n, m i j ≤ η ^ 2 * (Pmax * Δt))) := by rfl

/-- Characterization of `IsValidTransport`. -/
@[simp, grind =]
theorem isValidTransport_iff {Pmax Δt η B : ℝ} {m : Fin n → Fin n → ℝ} :
    IsValidTransport Pmax Δt η B m ↔
      (∀ i j : Fin n, 0 ≤ m i j) ∧ (∑ i : Fin n, ∑ j : Fin n, m i j ≤ B) ∧
      (∀ j : Fin n, ∑ i : Fin n, m i j ≤ Pmax * Δt) ∧
      (∀ i : Fin n, ∑ j : Fin n, m i j ≤ η ^ 2 * (Pmax * Δt)) := Iff.rfl

/-- Validity of the zero transport matrix under nonnegative bounds. -/
theorem zero_isValidTransport {Pmax Δt η B : ℝ} (hP : 0 ≤ Pmax * Δt) (hB : 0 ≤ B) :
    IsValidTransport (n := n) Pmax Δt η B 0 :=
  ⟨fun _ _ ↦ le_rfl, by simp [hB], fun _ ↦ by simp [hP],
    fun _ ↦ by simp [mul_nonneg (sq_nonneg η) hP]⟩

/-- Net grid schedule $x_t = \sum_i m_{it} - (\sum_j m_{tj}) / \eta^2$ induced by transport plan
$m$ under one-way efficiency $\eta$ (Appendix B, lines 910–914). -/
noncomputable def transportSchedule (η : ℝ) (m : Fin n → Fin n → ℝ) : Fin n → ℝ :=
  fun t ↦ (∑ i : Fin n, m i t) - (∑ j : Fin n, m t j) / η ^ 2

/-- Definitional unfolding of `transportSchedule`. -/
theorem transportSchedule_def (η : ℝ) (m : Fin n → Fin n → ℝ) :
    transportSchedule η m = fun t ↦ (∑ i : Fin n, m i t) - (∑ j : Fin n, m t j) / η ^ 2 := by
  rfl

/-- Coordinate evaluation of `transportSchedule`. -/
@[simp, grind =]
theorem transportSchedule_apply (η : ℝ) (m : Fin n → Fin n → ℝ) (t : Fin n) :
    transportSchedule η m t = (∑ i : Fin n, m i t) - (∑ j : Fin n, m t j) / η ^ 2 := by rfl

/-- The zero transport matrix induces the zero schedule. -/
@[simp]
theorem transportSchedule_zero (η : ℝ) :
    transportSchedule η (0 : Fin n → Fin n → ℝ) = 0 := by
  ext t
  simp

/-- Every valid transport plan $m$ induces a feasible schedule in `relaxedStorageSet`. -/
theorem transportSchedule_mem_relaxedStorageSet {Pmax Δt η B : ℝ} (hη : 0 < η)
    {m : Fin n → Fin n → ℝ} (hm : IsValidTransport Pmax Δt η B m) :
    transportSchedule η m ∈ relaxedStorageSet Pmax Δt η B := by
  rcases hm with ⟨hnonneg, hB, hd_cap, hc_cap⟩
  have hη2 : 0 < η ^ 2 := sq_pos_of_pos hη
  have hη_ne : η ≠ 0 := hη.ne'
  refine ⟨fun t ↦ (∑ j : Fin n, m t j) / η ^ 2, fun t ↦ ∑ i : Fin n, m i t,
    by ext t; simp [transportSchedule_apply],
    fun t ↦ ⟨div_nonneg (Finset.sum_nonneg fun j _ ↦ hnonneg t j) hη2.le,
      (div_le_iff₀' hη2).mpr (hc_cap t)⟩,
    fun t ↦ ⟨Finset.sum_nonneg fun i _ ↦ hnonneg i t, hd_cap t⟩,
    by rw [Finset.sum_comm]; exact hB, ?_⟩
  calc ∑ t : Fin n, η * ((∑ j : Fin n, m t j) / η ^ 2)
      = ∑ t : Fin n, (∑ j : Fin n, m t j) / η :=
          Finset.sum_congr rfl fun t _ ↦ by field_simp
    _ = (∑ t : Fin n, ∑ j : Fin n, m t j) / η := by rw [Finset.sum_div]
    _ = (∑ t : Fin n, ∑ i : Fin n, m i t) / η := by rw [Finset.sum_comm]
    _ = ∑ t : Fin n, (∑ i : Fin n, m i t) / η := by rw [Finset.sum_div]

/-- **Objective separability** (Appendix B, lines 916 & 922–925): the settlement revenue of
`transportSchedule η m` against price vector $p$ decomposes into the separable pairwise sum
$\sum_{i,j} m_{ij} (p_j - p_i / \eta^2)$. -/
theorem revenue_transportSchedule (η : ℝ) (m : Fin n → Fin n → ℝ) (p : Fin n → ℝ) :
    revenue (transportSchedule η m) p =
      ∑ i : Fin n, ∑ j : Fin n, m i j * (p j - p i / η ^ 2) := by
  rw [revenue_eq_sum]
  simp_rw [transportSchedule_apply, sub_mul]
  rw [Finset.sum_sub_distrib]
  have h1 : ∑ t : Fin n, (∑ i : Fin n, m i t) * p t =
      ∑ i : Fin n, ∑ j : Fin n, m i j * p j := by
    simp_rw [Finset.sum_mul]; exact Finset.sum_comm
  have h2 : ∑ t : Fin n, ((∑ j : Fin n, m t j) / η ^ 2) * p t =
      ∑ i : Fin n, ∑ j : Fin n, m i j * (p i / η ^ 2) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [div_mul_eq_mul_div, Finset.sum_mul, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ ↦ mul_div_assoc (m i j) (p i) (η ^ 2)
  rw [h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ (mul_sub (m i j) (p j) (p i / η ^ 2)).symm

/-- Marginal representation of transport revenue:
$\langle x(m), p \rangle = \sum_j p_j D_j - \frac{1}{\eta^2} \sum_i p_i C_i$ where
$D_j = \sum_i m_{ij}$ and $C_i = \sum_j m_{ij}$ (Appendix B, lines 923–930). -/
theorem revenue_transportSchedule_eq_marginals (η : ℝ) (m : Fin n → Fin n → ℝ) (p : Fin n → ℝ) :
    revenue (transportSchedule η m) p =
      (∑ j : Fin n, p j * ∑ i : Fin n, m i j) -
        (1 / η ^ 2) * ∑ i : Fin n, p i * ∑ j : Fin n, m i j := by
  rw [revenue_eq_sum]
  simp_rw [transportSchedule_apply, sub_mul]
  rw [Finset.sum_sub_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ (p j)
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Marginal realizability** (Appendix B, lines 925–927): any pair of nonnegative charge and
discharge marginals $(C, D)$ with equal total mass $\sum_i C_i = \sum_j D_j \le B$ satisfying the
per-interval caps $C_i \le \eta^2 P_{\max} \Delta t$ and $D_j \le P_{\max} \Delta t$ is realized
by an explicit nonnegative transport plan $m_{ij}$. -/
theorem exists_transport_of_marginals {Pmax Δt η B : ℝ} {C D : Fin n → ℝ}
    (hC : ∀ i : Fin n, 0 ≤ C i ∧ C i ≤ η ^ 2 * (Pmax * Δt))
    (hD : ∀ j : Fin n, 0 ≤ D j ∧ D j ≤ Pmax * Δt)
    (hsum : ∑ i : Fin n, C i = ∑ j : Fin n, D j)
    (hB : ∑ j : Fin n, D j ≤ B) :
    ∃ m : Fin n → Fin n → ℝ,
      IsValidTransport Pmax Δt η B m ∧
      (∀ i : Fin n, ∑ j : Fin n, m i j = C i) ∧
      (∀ j : Fin n, ∑ i : Fin n, m i j = D j) := by
  let M : ℝ := ∑ j : Fin n, D j
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun j _ ↦ (hD j).1
  rcases eq_or_lt_of_le hM_nonneg with hM0 | hM_pos
  · have hD_zero : ∀ j : Fin n, D j = 0 := fun j ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ (hD k).1).mp hM0.symm j (Finset.mem_univ j)
    have hC_zero : ∀ i : Fin n, C i = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ (hC k).1).mp (hsum.trans hM0.symm) i
        (Finset.mem_univ i)
    refine ⟨fun _ _ ↦ 0, ⟨fun _ _ ↦ le_rfl, by simpa [M, ← hM0] using hB,
      fun j ↦ by simpa using (hD j).1.trans (hD j).2,
      fun i ↦ by simpa using (hC i).1.trans (hC i).2⟩,
      fun i ↦ by simp [hC_zero i], fun j ↦ by simp [hD_zero j]⟩
  · have hM_ne : M ≠ 0 := hM_pos.ne'
    let m : Fin n → Fin n → ℝ := fun i j ↦ C i * D j / M
    have hrow : ∀ i : Fin n, ∑ j : Fin n, m i j = C i := fun i ↦ by
      simp only [m, ← Finset.sum_div, ← Finset.mul_sum]
      exact mul_div_cancel_right₀ (C i) hM_ne
    have hcol : ∀ j : Fin n, ∑ i : Fin n, m i j = D j := fun j ↦ by
      simp only [m, ← Finset.sum_div, ← Finset.sum_mul, hsum]
      exact mul_div_cancel_left₀ (D j) hM_ne
    refine ⟨m, ⟨fun i j ↦ div_nonneg (mul_nonneg (hC i).1 (hD j).1) hM_pos.le,
      by simp_rw [hrow, hsum]; exact hB,
      fun j ↦ (hcol j).le.trans (hD j).2, fun i ↦ (hrow i).le.trans (hC i).2⟩, hrow, hcol⟩

/-- Every schedule $x \in \tilde X$ arises as `transportSchedule η m` for a valid transport plan
$m$ (Appendix B, lines 910–927). -/
theorem exists_isValidTransport_transportSchedule_eq {Pmax Δt η B : ℝ} (hη : 0 < η)
    {x : Fin n → ℝ} (hx : x ∈ relaxedStorageSet Pmax Δt η B) :
    ∃ m : Fin n → Fin n → ℝ, IsValidTransport Pmax Δt η B m ∧ transportSchedule η m = x := by
  rcases hx with ⟨c, d, rfl, hc, hd, hdB, hbal⟩
  have hη_ne : η ≠ 0 := hη.ne'
  have hη2_pos : 0 < η ^ 2 := sq_pos_of_pos hη
  let C : Fin n → ℝ := fun i ↦ η ^ 2 * c i
  have hC : ∀ i : Fin n, 0 ≤ C i ∧ C i ≤ η ^ 2 * (Pmax * Δt) := fun i ↦
    ⟨mul_nonneg hη2_pos.le (hc i).1, mul_le_mul_of_nonneg_left (hc i).2 hη2_pos.le⟩
  have hsum : ∑ i : Fin n, C i = ∑ j : Fin n, d j := by
    calc ∑ i : Fin n, η ^ 2 * c i
        = η * ∑ i : Fin n, η * c i := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = η * ∑ j : Fin n, d j / η := by rw [hbal]
      _ = ∑ j : Fin n, d j := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ mul_div_cancel₀ (d j) hη_ne
  obtain ⟨m, hm, hrow, hcol⟩ := exists_transport_of_marginals hC hd hsum hdB
  refine ⟨m, hm, ?_⟩
  ext t
  rw [transportSchedule_apply, hcol t, hrow t, Pi.sub_apply]
  simp [C, mul_div_cancel_left₀ _ hη2_pos.ne']

/-- Exact characterization of `relaxedStorageSet` as the image of valid transport plans under
`transportSchedule η`. -/
theorem relaxedStorageSet_eq_image_transportSchedule {Pmax Δt η B : ℝ} (hη : 0 < η) :
    relaxedStorageSet (n := n) Pmax Δt η B =
      transportSchedule η '' {m : Fin n → Fin n → ℝ | IsValidTransport Pmax Δt η B m} := by
  ext x
  simp only [mem_image, mem_ofPred_eq]
  exact ⟨exists_isValidTransport_transportSchedule_eq hη,
    fun ⟨m, hm, hx⟩ ↦ hx ▸ transportSchedule_mem_relaxedStorageSet hη hm⟩

end TransportDecomposition

/-! ### Section IV.C & Appendix B.3: Sorting, slot capacities, and greedy transport -/

section GreedyTransport

variable {n : ℕ}

/-- `SortDesc p σ` states that $\sigma$ orders intervals in non-increasing (dearest-first) order
of $p$: $a \le b \implies p(\sigma(b)) \le p(\sigma(a))$. -/
def SortDesc (p : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ a b : Fin n, a ≤ b → p (σ b) ≤ p (σ a)

/-- `SortAsc p τ` states that $\tau$ orders intervals in non-decreasing (cheapest-first) order of
$p$: $a \le b \implies p(\tau(a)) \le p(\tau(b))$. -/
def SortAsc (p : Fin n → ℝ) (τ : Equiv.Perm (Fin n)) : Prop :=
  ∀ a b : Fin n, a ≤ b → p (τ a) ≤ p (τ b)

/-- Definitional unfolding of `SortDesc`. -/
theorem sortDesc_def (p : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    SortDesc p σ = (∀ a b : Fin n, a ≤ b → p (σ b) ≤ p (σ a)) := by rfl

/-- Characterization of `SortDesc`. -/
@[simp, grind =]
theorem sortDesc_iff {p : Fin n → ℝ} {σ : Equiv.Perm (Fin n)} :
    SortDesc p σ ↔ ∀ a b : Fin n, a ≤ b → p (σ b) ≤ p (σ a) := Iff.rfl

/-- Definitional unfolding of `SortAsc`. -/
theorem sortAsc_def (p : Fin n → ℝ) (τ : Equiv.Perm (Fin n)) :
    SortAsc p τ = (∀ a b : Fin n, a ≤ b → p (τ a) ≤ p (τ b)) := by rfl

/-- Characterization of `SortAsc`. -/
@[simp, grind =]
theorem sortAsc_iff {p : Fin n → ℝ} {τ : Equiv.Perm (Fin n)} :
    SortAsc p τ ↔ ∀ a b : Fin n, a ≤ b → p (τ a) ≤ p (τ b) := Iff.rfl

/-- `Tuple.sortDesc p` sorts `p` in descending order. -/
theorem sortDesc_tupleSortDesc (p : Fin n → ℝ) : SortDesc p (Tuple.sortDesc p) :=
  fun _ _ hab ↦ Tuple.antitone_sortDesc p hab

/-- `Tuple.sort p` sorts `p` in ascending order. -/
theorem sortAsc_tupleSort (p : Fin n → ℝ) : SortAsc p (Tuple.sort p) :=
  fun _ _ hab ↦ Tuple.monotone_sort p hab

/-- Existence of a descending sorting permutation for any price vector `p`. -/
theorem exists_sortDesc (p : Fin n → ℝ) : ∃ σ : Equiv.Perm (Fin n), SortDesc p σ :=
  ⟨Tuple.sortDesc p, sortDesc_tupleSortDesc p⟩

/-- Existence of an ascending sorting permutation for any price vector `p`. -/
theorem exists_sortAsc (p : Fin n → ℝ) : ∃ τ : Equiv.Perm (Fin n), SortAsc p τ :=
  ⟨Tuple.sort p, sortAsc_tupleSort p⟩

/-- Two price vectors inducing the same total preorder have the exact same canonical ascending
sorting permutation `Tuple.sort`. -/
theorem tupleSort_eq_of_le_iff {p q : Fin n → ℝ}
    (h_ord : ∀ i j : Fin n, p i ≤ p j ↔ q i ≤ q j) :
    Tuple.sort p = Tuple.sort q := by
  rw [Tuple.eq_sort_iff]
  refine ⟨fun a b hab ↦ (h_ord _ _).mp (Tuple.monotone_sort p hab), fun a b hab hq ↦ ?_⟩
  have hp : p (Tuple.sort p a) = p (Tuple.sort p b) :=
    le_antisymm ((h_ord _ _).mpr hq.le) ((h_ord _ _).mpr hq.symm.le)
  exact Tuple.isStable_sort p hab hp

/-- Two price vectors inducing the same total preorder have the exact same canonical descending
sorting permutation `Tuple.sortDesc`. -/
theorem tupleSortDesc_eq_of_le_iff {p q : Fin n → ℝ}
    (h_ord : ∀ i j : Fin n, p i ≤ p j ↔ q i ≤ q j) :
    Tuple.sortDesc p = Tuple.sortDesc q := by
  rw [Tuple.eq_sortDesc_iff]
  refine ⟨fun a b hab ↦ (h_ord _ _).mp (Tuple.antitone_sortDesc p hab), fun a b hab hq ↦ ?_⟩
  have hp : p (Tuple.sortDesc p a) = p (Tuple.sortDesc p b) :=
    le_antisymm ((h_ord _ _).mpr hq.le) ((h_ord _ _).mpr hq.symm.le)
  exact Tuple.isStable_sortDesc p hab hp

/-- Strictly monotone transformations preserve `Tuple.sort`. -/
theorem tupleSort_comp_strictMono {f : ℝ → ℝ} (hf : StrictMono f) (p : Fin n → ℝ) :
    Tuple.sort (f ∘ p) = Tuple.sort p :=
  tupleSort_eq_of_le_iff fun _ _ ↦ hf.le_iff_le

/-- Strictly monotone transformations preserve `Tuple.sortDesc`. -/
theorem tupleSortDesc_comp_strictMono {f : ℝ → ℝ} (hf : StrictMono f) (p : Fin n → ℝ) :
    Tuple.sortDesc (f ∘ p) = Tuple.sortDesc p :=
  tupleSortDesc_eq_of_le_iff fun _ _ ↦ hf.le_iff_le

private theorem sum_fin_sub {m : ℕ} (f : ℕ → ℝ) :
    ∑ k : Fin m, (f (k.val + 1) - f k.val) = f m - f 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    ring

/-- Cumulative capacity $\min(M, k u)$ allocated across the first $k$ sorted slots of width $u$
up to total mass $M$. -/
def slotCumCap (u M : ℝ) (k : ℕ) : ℝ := min M ((k : ℝ) * u)

/-- Definitional unfolding of `slotCumCap`. -/
theorem slotCumCap_def (u M : ℝ) : slotCumCap u M = fun k : ℕ ↦ min M ((k : ℝ) * u) := by rfl

/-- Evaluation of `slotCumCap` at slot boundary `k`. -/
@[simp, grind =]
theorem slotCumCap_apply (u M : ℝ) (k : ℕ) : slotCumCap u M k = min M ((k : ℝ) * u) := by rfl

/-- Continuous-knapsack mass `slotMass u M k` allocated to the $k$-th sorted slot of capacity $u$
when total mass is $M$. -/
def slotMass (u M : ℝ) (k : ℕ) : ℝ := slotCumCap u M (k + 1) - slotCumCap u M k

/-- Definitional unfolding of `slotMass`. -/
theorem slotMass_def (u M : ℝ) :
    slotMass u M = fun k : ℕ ↦ slotCumCap u M (k + 1) - slotCumCap u M k := by rfl

/-- Evaluation of `slotMass` at slot index `k`. -/
theorem slotMass_apply (u M : ℝ) (k : ℕ) :
    slotMass u M k = slotCumCap u M (k + 1) - slotCumCap u M k := by rfl

private theorem slotCumCap_mono {u : ℝ} (hu : 0 ≤ u) (M : ℝ) {k l : ℕ} (hkl : k ≤ l) :
    slotCumCap u M k ≤ slotCumCap u M l :=
  min_le_min_left M (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkl) hu)

/-- Nonnegativity of `slotMass u M k` when `0 ≤ u`. -/
theorem slotMass_nonneg {u : ℝ} (hu : 0 ≤ u) (M : ℝ) (k : ℕ) : 0 ≤ slotMass u M k :=
  sub_nonneg.mpr (slotCumCap_mono hu M (Nat.le_succ k))

/-- Per-slot capacity bound `slotMass u M k ≤ u` when `0 ≤ u`. -/
theorem slotMass_le {u : ℝ} (hu : 0 ≤ u) (M : ℝ) (k : ℕ) : slotMass u M k ≤ u := by
  rw [slotMass_apply, slotCumCap_apply, slotCumCap_apply]
  have hstep : ((k + 1 : ℕ) : ℝ) * u = (k : ℝ) * u + u := by push_cast; ring
  rw [hstep]
  rcases le_total M ((k : ℝ) * u) with h1 | h1
  · rw [min_eq_left (by linarith), min_eq_left h1]; linarith
  · rw [min_eq_right h1]; linarith [min_le_right M ((k : ℝ) * u + u)]

/-- Total mass of `slotMass u M` across `Fin n` equals `M` when `0 ≤ M ≤ n * u`. -/
theorem sum_slotMass {u M : ℝ} (hM0 : 0 ≤ M) (hMn : M ≤ (n : ℝ) * u) :
    ∑ k : Fin n, slotMass u M k.val = M := by
  simp_rw [slotMass_apply]
  rw [sum_fin_sub]
  simp [slotCumCap_apply, min_eq_left hMn, min_eq_right hM0]

/-- Continuous knapsack optimality in descending order (Appendix B, lines 934–936): saturating the
dearest slots up to total mass $M$ maximizes $\sum_b D_b p_b$ subject to $0 \le D_b \le u$ and
$\sum_b D_b = M$. -/
theorem sum_mul_le_sum_slotMass_sortDesc {u M : ℝ} (hu : 0 ≤ u)
    {D p : Fin n → ℝ} (hD : ∀ b : Fin n, 0 ≤ D b ∧ D b ≤ u) (hM : ∑ b : Fin n, D b = M)
    {σ : Equiv.Perm (Fin n)} (hσ : SortDesc p σ) :
    ∑ b : Fin n, D b * p b ≤ ∑ j : Fin n, slotMass u M j.val * p (σ j) := by
  have hM0 : 0 ≤ M := hM ▸ Finset.sum_nonneg fun b _ ↦ (hD b).1
  have hMn : M ≤ (n : ℝ) * u := by
    rw [← hM]
    exact (Finset.sum_le_sum fun b _ ↦ (hD b).2).trans (by simp)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hk₀_ex : ∃ k₀ : Fin n,
        (k₀.val : ℝ) * u ≤ M ∧ M ≤ ((k₀.val + 1 : ℕ) : ℝ) * u := by
      rcases eq_or_lt_of_le hu with rfl | hu_pos
      · exact ⟨⟨0, hn⟩, by linarith, by linarith⟩
      · rcases eq_or_lt_of_le hMn with hM_eq | hM_lt
        · refine ⟨⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩, ?_, ?_⟩
          · rw [hM_eq]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le n 1)) hu
          · rw [hM_eq, Nat.sub_add_cancel hn]
        · let k := ⌊M / u⌋₊
          have hk_lt : k < n :=
            (Nat.floor_lt (div_nonneg hM0 hu_pos.le)).mpr ((div_lt_iff₀ hu_pos).mpr hM_lt)
          refine ⟨⟨k, hk_lt⟩, (le_div_iff₀ hu_pos).mp (Nat.floor_le (div_nonneg hM0 hu_pos.le)),
            ?_⟩
          push_cast
          exact (div_le_iff₀ hu_pos).mp (Nat.lt_floor_add_one (M / u)).le
    obtain ⟨k₀, hk₀_lo, hk₀_hi⟩ := hk₀_ex
    rw [← Equiv.sum_comp σ (fun b ↦ D b * p b)]
    have hDσ_sum : ∑ j : Fin n, D (σ j) = M := by rw [Equiv.sum_comp σ D, hM]
    have hterm_nonneg : ∀ j : Fin n,
        0 ≤ (slotMass u M j.val - D (σ j)) * (p (σ j) - p (σ k₀)) := by
      intro j
      rcases lt_trichotomy j k₀ with hjk | rfl | hkj
      · have hj1 : ((j.val + 1 : ℕ) : ℝ) * u ≤ M :=
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hjk) hu).trans hk₀_lo
        have hj0 : (j.val : ℝ) * u ≤ M :=
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ j.val)) hu).trans hj1
        have hslot : slotMass u M j.val = u := by
          rw [slotMass_apply, slotCumCap_apply, slotCumCap_apply,
            min_eq_right hj1, min_eq_right hj0]
          push_cast; ring
        rw [hslot]
        exact mul_nonneg (sub_nonneg.mpr (hD (σ j)).2) (sub_nonneg.mpr (hσ j k₀ hjk.le))
      · simp
      · have hj0 : M ≤ (j.val : ℝ) * u :=
          hk₀_hi.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkj) hu)
        have hj1 : M ≤ ((j.val + 1 : ℕ) : ℝ) * u :=
          hj0.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ j.val)) hu)
        have hslot : slotMass u M j.val = 0 := by
          rw [slotMass_apply, slotCumCap_apply, slotCumCap_apply,
            min_eq_left hj1, min_eq_left hj0, sub_self]
        rw [hslot, zero_sub]
        exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (hD (σ j)).1)
          (sub_nonpos.mpr (hσ k₀ j hkj.le))
    have hsum_nonneg :
        0 ≤ ∑ j : Fin n, (slotMass u M j.val - D (σ j)) * (p (σ j) - p (σ k₀)) :=
      Finset.sum_nonneg fun j _ ↦ hterm_nonneg j
    have hexpand : ∑ j : Fin n, (slotMass u M j.val - D (σ j)) * (p (σ j) - p (σ k₀)) =
        (∑ j : Fin n, slotMass u M j.val * p (σ j)) - (∑ j : Fin n, D (σ j) * p (σ j)) -
        ((∑ j : Fin n, slotMass u M j.val) - (∑ j : Fin n, D (σ j))) * p (σ k₀) := by
      simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [hexpand, sum_slotMass hM0 hMn, hDσ_sum, sub_self, zero_mul, sub_zero] at hsum_nonneg
    exact sub_nonneg.mp hsum_nonneg

/-- Continuous knapsack optimality in ascending order (Appendix B, lines 934–936): saturating the
cheapest slots up to total mass $M$ minimizes $\sum_a C_a p_a$ subject to $0 \le C_a \le u$ and
$\sum_a C_a = M$. -/
theorem sum_slotMass_sortAsc_le_sum_mul {u M : ℝ} (hu : 0 ≤ u)
    {C p : Fin n → ℝ} (hC : ∀ a : Fin n, 0 ≤ C a ∧ C a ≤ u) (hM : ∑ a : Fin n, C a = M)
    {τ : Equiv.Perm (Fin n)} (hτ : SortAsc p τ) :
    ∑ i : Fin n, slotMass u M i.val * p (τ i) ≤ ∑ a : Fin n, C a * p a := by
  have hdesc : SortDesc (-p) τ := fun a b hab ↦ neg_le_neg (hτ a b hab)
  have hle := sum_mul_le_sum_slotMass_sortDesc hu hC hM hdesc
  simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib] at hle
  linarith

private theorem max_zero_min_sub_max_eq {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    max 0 (min b d - max a c) = min b (max a d) - min b (max a c) := by
  rcases le_or_gt d a with hda | had
  · have hca : c ≤ a := hcd.trans hda
    have hbd : min b d ≤ max a c := (min_le_right b d).trans (hda.trans (le_max_left a c))
    rw [max_eq_left (sub_nonpos.mpr hbd), max_eq_left hda, max_eq_left hca, sub_self]
  · rcases le_or_gt b c with hbc | hcb
    · have had' : a ≤ d := hab.trans (hbc.trans hcd)
      have hac : a ≤ c := hab.trans hbc
      have hbd : min b d ≤ max a c := (min_le_left b d).trans (hbc.trans (le_max_right a c))
      rw [max_eq_left (sub_nonpos.mpr hbd), max_eq_right had', max_eq_right hac,
        min_eq_left (hbc.trans hcd), min_eq_left hbc, sub_self]
    · have hle : max a c ≤ min b d := max_le (le_min hab had.le) (le_min hcb.le hcd)
      rw [max_eq_right had.le, min_eq_right (max_le hab hcb.le),
        max_eq_right (sub_nonneg.mpr hle)]

private theorem max_zero_min_sub_min_mono {M₁ M₂ L U : ℝ} (hM : M₁ ≤ M₂) :
    max 0 (min M₁ U - min M₁ L) ≤ max 0 (min M₂ U - min M₂ L) := by
  rcases le_or_gt U L with hUL | hLU
  · rw [max_eq_left (sub_nonpos.mpr (min_le_min_left M₁ hUL))]; exact le_max_left 0 _
  · rcases le_or_gt M₁ L with hML | hLM
    · rw [min_eq_left (hML.trans hLU.le), min_eq_left hML, sub_self, max_self]
      exact le_max_left 0 _
    · rw [min_eq_right hLM.le, min_eq_right (hLM.le.trans hM)]
      exact max_le_max_left 0 (sub_le_sub_right (min_le_min_right U hM) L)

/-- Maximum total grid-discharged mass
$M_{\max} = \min(B, \min(n P_{\max}\Delta t, n \eta^2 P_{\max}\Delta t))$ compatible with daily
budget $B$ and the $n$ interval caps. -/
def maxTradedMass (n : ℕ) (Pmax Δt η B : ℝ) : ℝ :=
  min B (min ((n : ℝ) * (Pmax * Δt)) ((n : ℝ) * (η ^ 2 * (Pmax * Δt))))

/-- Definitional unfolding of `maxTradedMass`. -/
theorem maxTradedMass_def (n : ℕ) (Pmax Δt η B : ℝ) :
    maxTradedMass n Pmax Δt η B =
      min B (min ((n : ℝ) * (Pmax * Δt)) ((n : ℝ) * (η ^ 2 * (Pmax * Δt)))) := by rfl

/-- Every valid transport plan has total traded mass at most `maxTradedMass`. -/
theorem totalMass_le_maxTradedMass {Pmax Δt η B : ℝ} {m : Fin n → Fin n → ℝ}
    (hm : IsValidTransport Pmax Δt η B m) :
    ∑ i : Fin n, ∑ j : Fin n, m i j ≤ maxTradedMass n Pmax Δt η B := by
  rcases hm with ⟨_, hB, hD, hC⟩
  have hMD : ∑ i : Fin n, ∑ j : Fin n, m i j ≤ (n : ℝ) * (Pmax * Δt) := by
    rw [Finset.sum_comm]
    exact (Finset.sum_le_sum fun j _ ↦ hD j).trans (by simp)
  have hMC : ∑ i : Fin n, ∑ j : Fin n, m i j ≤ (n : ℝ) * (η ^ 2 * (Pmax * Δt)) :=
    (Finset.sum_le_sum fun i _ ↦ hC i).trans (by simp)
  exact le_min hB (le_min hMD hMC)

/-- Overlap mass $w_{i,j}(M)$ at total traded mass $M$ between the $i$-th sorted charging slot
$[i \eta^2 P_{\max}\Delta t, (i+1) \eta^2 P_{\max}\Delta t] \cap [0, M]$ and the $j$-th sorted
discharging slot $[j P_{\max}\Delta t, (j+1) P_{\max}\Delta t] \cap [0, M]$ (Appendix B,
lines 937–940). -/
def pairCellCap (Pmax Δt η M : ℝ) (i j : Fin n) : ℝ :=
  let uD := Pmax * Δt
  let uC := η ^ 2 * (Pmax * Δt)
  max 0 (min (slotCumCap uC M (i.val + 1)) (slotCumCap uD M (j.val + 1)) -
    max (slotCumCap uC M i.val) (slotCumCap uD M j.val))

/-- Coordinate evaluation of `pairCellCap`. -/
theorem pairCellCap_apply (Pmax Δt η M : ℝ) (i j : Fin n) :
    pairCellCap Pmax Δt η M i j =
      max 0 (min (slotCumCap (η ^ 2 * (Pmax * Δt)) M (i.val + 1))
          (slotCumCap (Pmax * Δt) M (j.val + 1)) -
        max (slotCumCap (η ^ 2 * (Pmax * Δt)) M i.val) (slotCumCap (Pmax * Δt) M j.val)) := by
  rfl

/-- Nonnegativity of `pairCellCap`. -/
theorem pairCellCap_nonneg (Pmax Δt η M : ℝ) (i j : Fin n) :
    0 ≤ pairCellCap Pmax Δt η M i j :=
  le_max_left 0 _

/-- Monotonicity of `pairCellCap` with respect to total traded mass `M`. -/
theorem pairCellCap_mono_mass {Pmax Δt η M₁ M₂ : ℝ} (hM : M₁ ≤ M₂) (i j : Fin n) :
    pairCellCap Pmax Δt η M₁ i j ≤ pairCellCap Pmax Δt η M₂ i j := by
  let uD := Pmax * Δt
  let uC := η ^ 2 * (Pmax * Δt)
  have hmin (M : ℝ) : min (slotCumCap uC M (i.val + 1)) (slotCumCap uD M (j.val + 1)) =
      min M (min (((i.val + 1 : ℕ) : ℝ) * uC) (((j.val + 1 : ℕ) : ℝ) * uD)) := by
    simp only [slotCumCap_apply]
    rcases le_total (((i.val + 1 : ℕ) : ℝ) * uC) (((j.val + 1 : ℕ) : ℝ) * uD) with h | h
    · rw [min_eq_left h, min_eq_left (min_le_min_left M h)]
    · rw [min_eq_right h, min_eq_right (min_le_min_left M h)]
  have hmax (M : ℝ) : max (slotCumCap uC M i.val) (slotCumCap uD M j.val) =
      min M (max ((i.val : ℝ) * uC) ((j.val : ℝ) * uD)) := by
    simp only [slotCumCap_apply]
    rcases le_total ((i.val : ℝ) * uC) ((j.val : ℝ) * uD) with h | h
    · rw [max_eq_right h, max_eq_right (min_le_min_left M h)]
    · rw [max_eq_left h, max_eq_left (min_le_min_left M h)]
  rw [pairCellCap_apply, pairCellCap_apply]
  change max 0 (min (slotCumCap uC M₁ (i.val + 1)) (slotCumCap uD M₁ (j.val + 1)) -
      max (slotCumCap uC M₁ i.val) (slotCumCap uD M₁ j.val)) ≤
    max 0 (min (slotCumCap uC M₂ (i.val + 1)) (slotCumCap uD M₂ (j.val + 1)) -
      max (slotCumCap uC M₂ i.val) (slotCumCap uD M₂ j.val))
  rw [hmin M₁, hmax M₁, hmin M₂, hmax M₂]
  exact max_zero_min_sub_min_mono hM

/-- Column marginal of `pairCellCap` equals the discharging slot mass
`slotMass (Pmax * Δt) M j`. -/
theorem sum_pairCellCap_left {Pmax Δt η M : ℝ} (hP : 0 ≤ Pmax * Δt)
    (hM0 : 0 ≤ M) (hMC : M ≤ (n : ℝ) * (η ^ 2 * (Pmax * Δt))) (j : Fin n) :
    ∑ i : Fin n, pairCellCap Pmax Δt η M i j = slotMass (Pmax * Δt) M j.val := by
  let uD := Pmax * Δt
  let uC := η ^ 2 * (Pmax * Δt)
  have huC : 0 ≤ uC := mul_nonneg (sq_nonneg η) hP
  let a := slotCumCap uD M j.val
  let b := slotCumCap uD M (j.val + 1)
  have hab : a ≤ b := slotCumCap_mono hP M (Nat.le_succ j.val)
  have hterm : ∀ i : Fin n, pairCellCap Pmax Δt η M i j =
      min b (max a (slotCumCap uC M (i.val + 1))) - min b (max a (slotCumCap uC M i.val)) := by
    intro i
    rw [pairCellCap_apply]
    change max 0 (min (slotCumCap uC M (i.val + 1)) b - max (slotCumCap uC M i.val) a) = _
    rw [min_comm (slotCumCap uC M (i.val + 1)), max_comm (slotCumCap uC M i.val)]
    exact max_zero_min_sub_max_eq hab (slotCumCap_mono huC M (Nat.le_succ i.val))
  simp_rw [hterm]
  rw [sum_fin_sub (fun k ↦ min b (max a (slotCumCap uC M k)))]
  have ha0 : 0 ≤ a := le_min hM0 (mul_nonneg (Nat.cast_nonneg j.val) hP)
  have hbM : b ≤ M := min_le_left M _
  have hc0 : slotCumCap uC M 0 = 0 := by simp [slotCumCap_apply, min_eq_right hM0]
  have hcn : slotCumCap uC M n = M := min_eq_left hMC
  rw [hc0, hcn, max_eq_left ha0, min_eq_right hab, max_eq_right (hab.trans hbM), min_eq_left hbM]
  rfl

/-- Row marginal of `pairCellCap` equals the charging slot mass
`slotMass (η ^ 2 * (Pmax * Δt)) M i`. -/
theorem sum_pairCellCap_right {Pmax Δt η M : ℝ} (hP : 0 ≤ Pmax * Δt)
    (hM0 : 0 ≤ M) (hMD : M ≤ (n : ℝ) * (Pmax * Δt)) (i : Fin n) :
    ∑ j : Fin n, pairCellCap Pmax Δt η M i j = slotMass (η ^ 2 * (Pmax * Δt)) M i.val := by
  let uD := Pmax * Δt
  let uC := η ^ 2 * (Pmax * Δt)
  have huC : 0 ≤ uC := mul_nonneg (sq_nonneg η) hP
  let a := slotCumCap uC M i.val
  let b := slotCumCap uC M (i.val + 1)
  have hab : a ≤ b := slotCumCap_mono huC M (Nat.le_succ i.val)
  have hterm : ∀ j : Fin n, pairCellCap Pmax Δt η M i j =
      min b (max a (slotCumCap uD M (j.val + 1))) - min b (max a (slotCumCap uD M j.val)) := by
    intro j
    rw [pairCellCap_apply]
    exact max_zero_min_sub_max_eq hab (slotCumCap_mono hP M (Nat.le_succ j.val))
  simp_rw [hterm]
  rw [sum_fin_sub (fun k ↦ min b (max a (slotCumCap uD M k)))]
  have ha0 : 0 ≤ a := le_min hM0 (mul_nonneg (Nat.cast_nonneg i.val) huC)
  have hbM : b ≤ M := min_le_left M _
  have hd0 : slotCumCap uD M 0 = 0 := by simp [slotCumCap_apply, min_eq_right hM0]
  have hdn : slotCumCap uD M n = M := min_eq_left hMD
  rw [hd0, hdn, max_eq_left ha0, min_eq_right hab, max_eq_right (hab.trans hbM), min_eq_left hbM]
  rfl

/-- At lossless efficiency $\eta = 1$, charging and discharging slots have identical capacity
$P_{\max} \Delta t$, so `pairCellCap` vanishes off the diagonal $i = j$ and pairs the $k$-th
cheapest interval directly with the $k$-th dearest interval (Section IV.C, lines 349–352). -/
theorem pairCellCap_eta_one_of_ne {Pmax Δt : ℝ} (hP : 0 ≤ Pmax * Δt) (M : ℝ)
    {i j : Fin n} (hij : i ≠ j) :
    pairCellCap Pmax Δt 1 M i j = 0 := by
  rw [pairCellCap_apply]
  simp only [slotCumCap_apply, one_pow, one_mul]
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hle : ((i.val + 1 : ℕ) : ℝ) * (Pmax * Δt) ≤ (j.val : ℝ) * (Pmax * Δt) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlt) hP
    exact max_eq_left (sub_nonpos.mpr
      ((min_le_left _ _).trans ((min_le_min_left M hle).trans (le_max_right _ _))))
  · have hle : ((j.val + 1 : ℕ) : ℝ) * (Pmax * Δt) ≤ (i.val : ℝ) * (Pmax * Δt) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hgt) hP
    exact max_eq_left (sub_nonpos.mpr
      ((min_le_right _ _).trans ((min_le_min_left M hle).trans (le_max_left _ _))))

/-- Greedy sorted-pairing transport plan $m^\star_{a,b}$ induced by descending permutation
$\sigma$, ascending permutation $\tau$, and price vector $p$, executing each overlap cell
$(\tau(i), \sigma(j))$ at full capacity `pairCellCap` if and only if its efficiency-adjusted
margin $p_b - p_a / \eta^2 > 0$ is strictly positive (Appendix B, lines 934–947). -/
noncomputable def greedyPairTransport (Pmax Δt η B : ℝ)
    (σ τ : Equiv.Perm (Fin n)) (p : Fin n → ℝ) : Fin n → Fin n → ℝ :=
  let Mmax := maxTradedMass n Pmax Δt η B
  fun a b ↦
    if 0 < p b - p a / η ^ 2 then pairCellCap Pmax Δt η Mmax (τ.symm a) (σ.symm b) else 0

/-- Definitional unfolding of `greedyPairTransport`. -/
theorem greedyPairTransport_def (Pmax Δt η B : ℝ) (σ τ : Equiv.Perm (Fin n)) (p : Fin n → ℝ) :
    greedyPairTransport Pmax Δt η B σ τ p =
      fun a b ↦ if 0 < p b - p a / η ^ 2
        then pairCellCap Pmax Δt η (maxTradedMass n Pmax Δt η B) (τ.symm a) (σ.symm b)
        else 0 := by rfl

/-- Coordinate evaluation of `greedyPairTransport`. -/
theorem greedyPairTransport_apply (Pmax Δt η B : ℝ) (σ τ : Equiv.Perm (Fin n))
    (p : Fin n → ℝ) (a b : Fin n) :
    greedyPairTransport Pmax Δt η B σ τ p a b =
      if 0 < p b - p a / η ^ 2
      then pairCellCap Pmax Δt η (maxTradedMass n Pmax Δt η B) (τ.symm a) (σ.symm b)
      else 0 := by rfl

/-- Greedy sorted-pairing schedule $x^\star \in \tilde X$ induced by `greedyPairTransport`
(Proposition 3, ). -/
noncomputable def greedyPairSchedule (Pmax Δt η B : ℝ)
    (σ τ : Equiv.Perm (Fin n)) (p : Fin n → ℝ) : Fin n → ℝ :=
  transportSchedule η (greedyPairTransport Pmax Δt η B σ τ p)

/-- Definitional unfolding of `greedyPairSchedule`. -/
theorem greedyPairSchedule_def (Pmax Δt η B : ℝ) (σ τ : Equiv.Perm (Fin n)) (p : Fin n → ℝ) :
    greedyPairSchedule Pmax Δt η B σ τ p =
      transportSchedule η (greedyPairTransport Pmax Δt η B σ τ p) := by rfl

/-- Canonical greedy sorted-pairing schedule using the canonical stable sorting permutations
`Tuple.sortDesc p` and `Tuple.sort p`. -/
noncomputable def canonicalGreedySchedule (Pmax Δt η B : ℝ) (p : Fin n → ℝ) : Fin n → ℝ :=
  greedyPairSchedule Pmax Δt η B (Tuple.sortDesc p) (Tuple.sort p) p

/-- Definitional unfolding of `canonicalGreedySchedule`. -/
theorem canonicalGreedySchedule_def (Pmax Δt η B : ℝ) (p : Fin n → ℝ) :
    canonicalGreedySchedule Pmax Δt η B p =
      greedyPairSchedule Pmax Δt η B (Tuple.sortDesc p) (Tuple.sort p) p := by rfl

/-- `greedyPairTransport` satisfies all transport feasibility constraints `IsValidTransport`. -/
theorem isValidTransport_greedyPairTransport {Pmax Δt η B : ℝ}
    (hP : 0 ≤ Pmax * Δt) (hB : 0 ≤ B)
    (σ τ : Equiv.Perm (Fin n)) (p : Fin n → ℝ) :
    IsValidTransport Pmax Δt η B (greedyPairTransport Pmax Δt η B σ τ p) := by
  let Mmax := maxTradedMass n Pmax Δt η B
  have hM0 : 0 ≤ Mmax := le_min hB (le_min (mul_nonneg (Nat.cast_nonneg n) hP)
    (mul_nonneg (Nat.cast_nonneg n) (mul_nonneg (sq_nonneg η) hP)))
  have hMB : Mmax ≤ B := min_le_left _ _
  have hMD : Mmax ≤ (n : ℝ) * (Pmax * Δt) := (min_le_right _ _).trans (min_le_left _ _)
  have hMC : Mmax ≤ (n : ℝ) * (η ^ 2 * (Pmax * Δt)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hle_cap : ∀ a b : Fin n,
      greedyPairTransport Pmax Δt η B σ τ p a b ≤
        pairCellCap Pmax Δt η Mmax (τ.symm a) (σ.symm b) := by
    intro a b
    rw [greedyPairTransport_apply]
    split_ifs
    · exact le_rfl
    · exact pairCellCap_nonneg Pmax Δt η Mmax (τ.symm a) (σ.symm b)
  refine ⟨fun a b ↦ by
    rw [greedyPairTransport_apply]
    split_ifs
    · exact pairCellCap_nonneg Pmax Δt η Mmax (τ.symm a) (σ.symm b)
    · exact le_rfl, ?_, ?_, ?_⟩
  · calc ∑ a : Fin n, ∑ b : Fin n, greedyPairTransport Pmax Δt η B σ τ p a b
        ≤ ∑ a : Fin n, ∑ b : Fin n, pairCellCap Pmax Δt η Mmax (τ.symm a) (σ.symm b) :=
          Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ hle_cap a b
      _ = ∑ i : Fin n, ∑ j : Fin n, pairCellCap Pmax Δt η Mmax i j := by
          rw [← Equiv.sum_comp τ]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Equiv.sum_comp σ]; simp
      _ = ∑ i : Fin n, slotMass (η ^ 2 * (Pmax * Δt)) Mmax i.val :=
          Finset.sum_congr rfl fun i _ ↦ sum_pairCellCap_right hP hM0 hMD i
      _ = Mmax := sum_slotMass hM0 hMC
      _ ≤ B := hMB
  · intro b
    calc ∑ a : Fin n, greedyPairTransport Pmax Δt η B σ τ p a b
        ≤ ∑ a : Fin n, pairCellCap Pmax Δt η Mmax (τ.symm a) (σ.symm b) :=
          Finset.sum_le_sum fun a _ ↦ hle_cap a b
      _ = ∑ i : Fin n, pairCellCap Pmax Δt η Mmax i (σ.symm b) := by
          rw [← Equiv.sum_comp τ]; simp
      _ = slotMass (Pmax * Δt) Mmax (σ.symm b).val :=
          sum_pairCellCap_left hP hM0 hMC (σ.symm b)
      _ ≤ Pmax * Δt := slotMass_le hP Mmax (σ.symm b).val
  · intro a
    calc ∑ b : Fin n, greedyPairTransport Pmax Δt η B σ τ p a b
        ≤ ∑ b : Fin n, pairCellCap Pmax Δt η Mmax (τ.symm a) (σ.symm b) :=
          Finset.sum_le_sum fun b _ ↦ hle_cap a b
      _ = ∑ j : Fin n, pairCellCap Pmax Δt η Mmax (τ.symm a) j := by
          rw [← Equiv.sum_comp σ]; simp
      _ = slotMass (η ^ 2 * (Pmax * Δt)) Mmax (τ.symm a).val :=
          sum_pairCellCap_right hP hM0 hMD (τ.symm a)
      _ ≤ η ^ 2 * (Pmax * Δt) :=
          slotMass_le (mul_nonneg (sq_nonneg η) hP) Mmax (τ.symm a).val

/-- Feasibility of `greedyPairSchedule` in `relaxedStorageSet`. -/
theorem greedyPairSchedule_mem_relaxedStorageSet {Pmax Δt η B : ℝ}
    (hP : 0 ≤ Pmax * Δt) (hη : 0 < η) (hB : 0 ≤ B)
    (σ τ : Equiv.Perm (Fin n)) (p : Fin n → ℝ) :
    greedyPairSchedule Pmax Δt η B σ τ p ∈ relaxedStorageSet Pmax Δt η B :=
  transportSchedule_mem_relaxedStorageSet hη (isValidTransport_greedyPairTransport hP hB σ τ p)

/-- Feasibility of `canonicalGreedySchedule` in `relaxedStorageSet`. -/
theorem canonicalGreedySchedule_mem_relaxedStorageSet {Pmax Δt η B : ℝ}
    (hP : 0 ≤ Pmax * Δt) (hη : 0 < η) (hB : 0 ≤ B) (p : Fin n → ℝ) :
    canonicalGreedySchedule Pmax Δt η B p ∈ relaxedStorageSet Pmax Δt η B :=
  greedyPairSchedule_mem_relaxedStorageSet hP hη hB (Tuple.sortDesc p) (Tuple.sort p) p

/-- Invariance of `greedyPairSchedule` under any transformation of the price vector preserving the
set of strictly profitable pairs $p_b - p_a / \eta^2 > 0$ at fixed sorting permutations. -/
theorem greedyPairSchedule_congr_profitable (Pmax Δt η B : ℝ) (σ τ : Equiv.Perm (Fin n))
    {p q : Fin n → ℝ}
    (hprof : ∀ a b : Fin n, 0 < p b - p a / η ^ 2 ↔ 0 < q b - q a / η ^ 2) :
    greedyPairSchedule Pmax Δt η B σ τ p = greedyPairSchedule Pmax Δt η B σ τ q := by
  rw [greedyPairSchedule_def, greedyPairSchedule_def]
  congr 1
  ext a b
  rw [greedyPairTransport_apply, greedyPairTransport_apply]
  simp only [hprof a b]

/-- Congruence of `canonicalGreedySchedule` for any two price vectors inducing the same interval
ordering and the same set of strictly profitable pairs. -/
theorem canonicalGreedySchedule_congr (Pmax Δt η B : ℝ) {p q : Fin n → ℝ}
    (h_ord : ∀ i j : Fin n, p i ≤ p j ↔ q i ≤ q j)
    (h_prof : ∀ i j : Fin n, 0 < p j - p i / η ^ 2 ↔ 0 < q j - q i / η ^ 2) :
    canonicalGreedySchedule Pmax Δt η B p = canonicalGreedySchedule Pmax Δt η B q := by
  rw [canonicalGreedySchedule_def, canonicalGreedySchedule_def,
    tupleSortDesc_eq_of_le_iff h_ord, tupleSort_eq_of_le_iff h_ord]
  exact greedyPairSchedule_congr_profitable Pmax Δt η B (Tuple.sortDesc q) (Tuple.sort q) h_prof

/-- Invariance of `canonicalGreedySchedule` under any strictly increasing transformation $f$
preserving the set of profitable pairs $p_b - p_a / \eta^2 > 0$. -/
theorem canonicalGreedySchedule_comp_strictMono_of_profitable_iff (Pmax Δt η B : ℝ)
    {f : ℝ → ℝ} (hf : StrictMono f) (p : Fin n → ℝ)
    (h_prof : ∀ a b : Fin n, 0 < f (p b) - f (p a) / η ^ 2 ↔ 0 < p b - p a / η ^ 2) :
    canonicalGreedySchedule Pmax Δt η B (f ∘ p) = canonicalGreedySchedule Pmax Δt η B p :=
  canonicalGreedySchedule_congr Pmax Δt η B (fun _ _ ↦ hf.le_iff_le) h_prof

/-- Unconditional invariance of `canonicalGreedySchedule` under arbitrary strictly increasing
transformations at lossless efficiency $\eta = 1$, where profitability reduces to pure price
ordering $p_a < p_b$. -/
theorem canonicalGreedySchedule_one_comp_strictMono (Pmax Δt B : ℝ)
    {f : ℝ → ℝ} (hf : StrictMono f) (p : Fin n → ℝ) :
    canonicalGreedySchedule Pmax Δt 1 B (f ∘ p) = canonicalGreedySchedule Pmax Δt 1 B p :=
  canonicalGreedySchedule_comp_strictMono_of_profitable_iff Pmax Δt 1 B hf p fun a b ↦ by
    simp only [one_pow, div_one, sub_pos, hf.lt_iff_lt]

/-- Positive homogeneity (scale invariance) of `canonicalGreedySchedule`: multiplying prices by
any strictly positive scalar $c > 0$ leaves the canonical greedy schedule unchanged. -/
theorem canonicalGreedySchedule_smul (Pmax Δt η B : ℝ) {c : ℝ} (hc : 0 < c) (p : Fin n → ℝ) :
    canonicalGreedySchedule Pmax Δt η B (c • p) = canonicalGreedySchedule Pmax Δt η B p := by
  have hmono : StrictMono (fun x : ℝ ↦ c * x) := fun _ _ h ↦ mul_lt_mul_of_pos_left h hc
  refine canonicalGreedySchedule_comp_strictMono_of_profitable_iff Pmax Δt η B hmono p
    fun a b ↦ ?_
  have hmul : c * p b - c * p a / η ^ 2 = c * (p b - p a / η ^ 2) := by ring
  rw [hmul, mul_pos_iff_of_pos_left hc]

/-- Sorted-pair formula for the revenue of `greedyPairSchedule`. -/
theorem revenue_greedyPairSchedule (Pmax Δt η B : ℝ) (σ τ : Equiv.Perm (Fin n)) (p : Fin n → ℝ) :
    revenue (greedyPairSchedule Pmax Δt η B σ τ p) p =
      ∑ i : Fin n, ∑ j : Fin n,
        (if 0 < p (σ j) - p (τ i) / η ^ 2
          then pairCellCap Pmax Δt η (maxTradedMass n Pmax Δt η B) i j else 0) *
          (p (σ j) - p (τ i) / η ^ 2) := by
  rw [greedyPairSchedule_def, revenue_transportSchedule, ← Equiv.sum_comp τ]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [greedyPairTransport_apply]
  simp only [Equiv.symm_apply_apply]

/-- Optimality preparation: for any valid transport plan `m` of total mass `M`, the settlement
revenue `revenue (transportSchedule η m) p` is bounded above by the sorted overlap pairing at
mass `M`. -/
theorem revenue_transportSchedule_le_sorted_pairCellCap {Pmax Δt η B : ℝ}
    (hP : 0 ≤ Pmax * Δt) (hη : 0 < η) {m : Fin n → Fin n → ℝ}
    (hm : IsValidTransport Pmax Δt η B m) {p : Fin n → ℝ} {σ τ : Equiv.Perm (Fin n)}
    (hσ : SortDesc p σ) (hτ : SortAsc p τ) :
    revenue (transportSchedule η m) p ≤
      ∑ i : Fin n, ∑ j : Fin n,
        pairCellCap Pmax Δt η (∑ a : Fin n, ∑ b : Fin n, m a b) i j *
          (p (σ j) - p (τ i) / η ^ 2) := by
  rcases hm with ⟨hm_nonneg, _, hm_D, hm_C⟩
  have huC : 0 ≤ η ^ 2 * (Pmax * Δt) := mul_nonneg (sq_nonneg η) hP
  let D : Fin n → ℝ := fun b ↦ ∑ a : Fin n, m a b
  let C : Fin n → ℝ := fun a ↦ ∑ b : Fin n, m a b
  let M : ℝ := ∑ a : Fin n, ∑ b : Fin n, m a b
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ hm_nonneg a b
  have hD_sum : ∑ b : Fin n, D b = M := Finset.sum_comm
  have hC_sum : ∑ a : Fin n, C a = M := rfl
  have hMD : M ≤ (n : ℝ) * (Pmax * Δt) := by
    rw [← hD_sum]; exact (Finset.sum_le_sum fun b _ ↦ hm_D b).trans (by simp)
  have hMC : M ≤ (n : ℝ) * (η ^ 2 * (Pmax * Δt)) :=
    (Finset.sum_le_sum fun a _ ↦ hm_C a).trans (by simp)
  have hD_bounds : ∀ b : Fin n, 0 ≤ D b ∧ D b ≤ Pmax * Δt := fun b ↦
    ⟨Finset.sum_nonneg fun a _ ↦ hm_nonneg a b, hm_D b⟩
  have hC_bounds : ∀ a : Fin n, 0 ≤ C a ∧ C a ≤ η ^ 2 * (Pmax * Δt) := fun a ↦
    ⟨Finset.sum_nonneg fun b _ ↦ hm_nonneg a b, hm_C a⟩
  have hknap_D :
      ∑ b : Fin n, p b * D b ≤ ∑ j : Fin n, slotMass (Pmax * Δt) M j.val * p (σ j) := by
    simpa only [mul_comm (p _)] using sum_mul_le_sum_slotMass_sortDesc hP hD_bounds hD_sum hσ
  have hknap_C :
      ∑ i : Fin n, slotMass (η ^ 2 * (Pmax * Δt)) M i.val * p (τ i) ≤ ∑ a : Fin n, p a * C a := by
    simpa only [mul_comm (p _)] using sum_slotMass_sortAsc_le_sum_mul huC hC_bounds hC_sum hτ
  have hstep1 : revenue (transportSchedule η m) p ≤
      (∑ j : Fin n, slotMass (Pmax * Δt) M j.val * p (σ j)) -
        (1 / η ^ 2) * ∑ i : Fin n, slotMass (η ^ 2 * (Pmax * Δt)) M i.val * p (τ i) := by
    rw [revenue_transportSchedule_eq_marginals]
    exact sub_le_sub hknap_D (mul_le_mul_of_nonneg_left hknap_C (by positivity))
  have hstep2 : (∑ j : Fin n, slotMass (Pmax * Δt) M j.val * p (σ j)) -
        (1 / η ^ 2) * ∑ i : Fin n, slotMass (η ^ 2 * (Pmax * Δt)) M i.val * p (τ i) =
      ∑ i : Fin n, ∑ j : Fin n, pairCellCap Pmax Δt η M i j * (p (σ j) - p (τ i) / η ^ 2) := by
    have h1 : ∑ j : Fin n, slotMass (Pmax * Δt) M j.val * p (σ j) =
        ∑ i : Fin n, ∑ j : Fin n, pairCellCap Pmax Δt η M i j * p (σ j) := by
      simp_rw [← sum_pairCellCap_left hP hM0 hMC, Finset.sum_mul]; exact Finset.sum_comm
    have h2 : (1 / η ^ 2) * ∑ i : Fin n, slotMass (η ^ 2 * (Pmax * Δt)) M i.val * p (τ i) =
        ∑ i : Fin n, ∑ j : Fin n, pairCellCap Pmax Δt η M i j * (p (τ i) / η ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← sum_pairCellCap_right hP hM0 hMD, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ (mul_sub _ _ _).symm
  exact hstep1.trans_eq hstep2

/-- Optimality upper bound on valid transport plans: every valid transport plan earns at most the
revenue of `greedyPairSchedule Pmax Δt η B σ τ p` for any descending/ascending sorting
permutations `σ, τ` of `p`. -/
theorem revenue_transportSchedule_le_greedyPairSchedule {Pmax Δt η B : ℝ}
    (hP : 0 ≤ Pmax * Δt) (hη : 0 < η) {m : Fin n → Fin n → ℝ}
    (hm : IsValidTransport Pmax Δt η B m) {p : Fin n → ℝ} {σ τ : Equiv.Perm (Fin n)}
    (hσ : SortDesc p σ) (hτ : SortAsc p τ) :
    revenue (transportSchedule η m) p ≤ revenue (greedyPairSchedule Pmax Δt η B σ τ p) p := by
  have hM_le_max : ∑ a : Fin n, ∑ b : Fin n, m a b ≤ maxTradedMass n Pmax Δt η B :=
    totalMass_le_maxTradedMass hm
  have h1 := revenue_transportSchedule_le_sorted_pairCellCap hP hη hm hσ hτ
  have h2 :
      ∑ i : Fin n, ∑ j : Fin n,
        pairCellCap Pmax Δt η (∑ a : Fin n, ∑ b : Fin n, m a b) i j *
          (p (σ j) - p (τ i) / η ^ 2) ≤
      ∑ i : Fin n, ∑ j : Fin n,
        (if 0 < p (σ j) - p (τ i) / η ^ 2
          then pairCellCap Pmax Δt η (maxTradedMass n Pmax Δt η B) i j else 0) *
          (p (σ j) - p (τ i) / η ^ 2) := by
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    split_ifs with hpos
    · exact mul_le_mul_of_nonneg_right (pairCellCap_mono_mass hM_le_max i j) hpos.le
    · rw [zero_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (pairCellCap_nonneg Pmax Δt η _ i j) (not_lt.mp hpos)
  exact h1.trans (h2.trans_eq (revenue_greedyPairSchedule Pmax Δt η B σ τ p).symm)

end GreedyTransport

end Papers.arxiv_2608_08377

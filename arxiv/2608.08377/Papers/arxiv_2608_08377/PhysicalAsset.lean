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

public import Papers.arxiv_2608_08377.FeasibleSet
public import PaperLib.Optimization.Minimax.OrthantL1Decomposition.Basic

/-!
# Physical Storage Feasible Sets, Exclusion Non-Convexity, and Asset Calibration

This module formalizes Assumption 1 and the physical battery calibration
of Section V.A of Brieuc Le Roux-Tardif, *Price Information Is Not Enough: Ordering and Decision
Rules in Storage Bidding* (`arXiv:2608.08377v1`), verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_08377.socTrajectory`: discrete state-of-charge trajectory $e_k$ with
  one-way efficiency $\eta$.
* `Papers.arxiv_2608_08377.physicalStorageSet`,
  `Papers.arxiv_2608_08377.physicalStorageSetWithExclusion`: physical storage schedule sets with
  and without simultaneous charge/discharge exclusion, compactness, strict inclusion, non-convexity
  under exclusion, analytical throughput bound $L(X) \le (1 + 1/\eta^2) B$, positivity of
  throughput, and the exact calibration $L(X) = 111/17 \in (6.529, 6.530)$ for the studied
  $1\,\mathrm{MW} / 2\,\mathrm{MWh}$ battery at $85\%$ round-trip efficiency.
-/

public section

open MeasureTheory Set Filter PaperLib
open scoped ENNReal NNReal Topology BigOperators Matrix

namespace Papers.arxiv_2608_08377

/-! ### Assumption 1: Physical storage feasible sets, exclusion non-convexity, and calibration -/

section PhysicalStorageSet

variable {n : ℕ}

/-- State-of-charge trajectory $e_k$ ($k \in \{0, \dots, n\}$) induced by initial energy $e_0$,
one-way efficiency $\eta$, per-interval grid charging energy $c_t$, and per-interval grid
discharging energy $d_t$: $e_{k} = e_0 + \sum_{t < k} (\eta c_t - d_t / \eta)$. -/
noncomputable def socTrajectory (η e₀ : ℝ) (c d : Fin n → ℝ) (k : Fin (n + 1)) : ℝ :=
  e₀ + ∑ t : Fin n, if t.val < k.val then η * c t - d t / η else 0

/-- Definitional evaluation of `socTrajectory` at step `k`. -/
theorem socTrajectory_apply (η e₀ : ℝ) (c d : Fin n → ℝ) (k : Fin (n + 1)) :
    socTrajectory η e₀ c d k =
      e₀ + ∑ t : Fin n, if t.val < k.val then η * c t - d t / η else 0 := by rfl

/-- Initial value of `socTrajectory` at step `0`. -/
@[simp, grind =]
theorem socTrajectory_zero (η e₀ : ℝ) (c d : Fin n → ℝ) :
    socTrajectory η e₀ c d 0 = e₀ := by
  simp [socTrajectory]

/-- Final value of `socTrajectory` at step `Fin.last n`. -/
theorem socTrajectory_last (η e₀ : ℝ) (c d : Fin n → ℝ) :
    socTrajectory η e₀ c d (Fin.last n) = e₀ + ∑ t : Fin n, (η * c t - d t / η) := by
  simp [socTrajectory, Fin.last, Fin.is_lt]

/-- Periodic state-of-charge return $e_n = e_0$ holds if and only if total stored energy balances
total withdrawn energy: $\sum_t \eta c_t = \sum_t d_t / \eta$. -/
theorem socTrajectory_last_eq_init_iff (η e₀ : ℝ) (c d : Fin n → ℝ) :
    socTrajectory η e₀ c d (Fin.last n) = e₀ ↔
      ∑ t : Fin n, η * c t = ∑ t : Fin n, d t / η := by
  rw [socTrajectory_last, add_eq_left, Finset.sum_sub_distrib, sub_eq_zero]

/-- Physical storage feasible schedule set $X \subset \mathbb{R}^n$ of Assumption 1
(, Section III.A, lines 187–192), encoding per-interval power limits
$0 \le c_t, d_t \le P_{\max} \Delta t$, state-of-charge energy bounds
$0 \le e_k \le E_{\max}$, state-of-charge dynamics with one-way efficiency $\eta$, daily discharge
cycle budget $\sum_t d_t \le B$, and periodic state-of-charge return $e_n = e_0$. -/
def physicalStorageSet (Pmax Δt Emax e₀ η B : ℝ) : Set (Fin n → ℝ) :=
  {x : Fin n → ℝ | ∃ c d : Fin n → ℝ,
    x = d - c ∧
    (∀ t : Fin n, 0 ≤ c t ∧ c t ≤ Pmax * Δt) ∧
    (∀ t : Fin n, 0 ≤ d t ∧ d t ≤ Pmax * Δt) ∧
    (∀ k : Fin (n + 1), 0 ≤ socTrajectory η e₀ c d k ∧ socTrajectory η e₀ c d k ≤ Emax) ∧
    ∑ t : Fin n, d t ≤ B ∧
    socTrajectory η e₀ c d (Fin.last n) = e₀}

/-- Membership characterization for `physicalStorageSet`. -/
@[simp, grind =]
theorem mem_physicalStorageSet_iff {Pmax Δt Emax e₀ η B : ℝ} {x : Fin n → ℝ} :
    x ∈ physicalStorageSet Pmax Δt Emax e₀ η B ↔
      ∃ c d : Fin n → ℝ,
        x = d - c ∧
        (∀ t : Fin n, 0 ≤ c t ∧ c t ≤ Pmax * Δt) ∧
        (∀ t : Fin n, 0 ≤ d t ∧ d t ≤ Pmax * Δt) ∧
        (∀ k : Fin (n + 1), 0 ≤ socTrajectory η e₀ c d k ∧ socTrajectory η e₀ c d k ≤ Emax) ∧
        ∑ t : Fin n, d t ≤ B ∧
        socTrajectory η e₀ c d (Fin.last n) = e₀ := Iff.rfl

/-- Membership of the idle zero schedule in `physicalStorageSet`. -/
theorem zero_mem_physicalStorageSet {Pmax Δt Emax e₀ η B : ℝ}
    (hP : 0 ≤ Pmax * Δt) (he₀ : 0 ≤ e₀) (he_max : e₀ ≤ Emax) (hB : 0 ≤ B) :
    (0 : Fin n → ℝ) ∈ physicalStorageSet (n := n) Pmax Δt Emax e₀ η B := by
  refine ⟨0, 0, by simp, fun _ ↦ ⟨le_rfl, hP⟩, fun _ ↦ ⟨le_rfl, hP⟩, fun k ↦ ?_, by simp [hB], ?_⟩
  · simp [socTrajectory, he₀, he_max]
  · simp [socTrajectory]

/-- Nonemptiness of `physicalStorageSet` under nonnegative parameter bounds. -/
theorem physicalStorageSet_nonempty {Pmax Δt Emax e₀ η B : ℝ}
    (hP : 0 ≤ Pmax * Δt) (he₀ : 0 ≤ e₀) (he_max : e₀ ≤ Emax) (hB : 0 ≤ B) :
    (physicalStorageSet (n := n) Pmax Δt Emax e₀ η B).Nonempty :=
  ⟨0, zero_mem_physicalStorageSet hP he₀ he_max hB⟩

/-- Every schedule $x = d - c$ in `physicalStorageSet` satisfies the analytical daily throughput
bound $\|x\|_1 \le (1 + 1/\eta^2) B$ determined purely by the daily cycle budget $B$ and one-way
efficiency $\eta > 0$ (Section III.A, lines 206–208). -/
theorem l1Norm_le_of_mem_physicalStorageSet {Pmax Δt Emax e₀ η B : ℝ} (hη : 0 < η)
    {x : Fin n → ℝ} (hx : x ∈ physicalStorageSet Pmax Δt Emax e₀ η B) :
    Optimization.l1Norm x ≤ (1 + 1 / η ^ 2) * B := by
  rcases hx with ⟨c, d, rfl, hc, hd, _, hdB, hbal⟩
  rw [socTrajectory_last_eq_init_iff] at hbal
  have hsum_c : ∑ t : Fin n, c t = (1 / η ^ 2) * ∑ t : Fin n, d t := by
    have h1 : η * ∑ t : Fin n, c t = (∑ t : Fin n, d t) / η := by
      rw [Finset.mul_sum, hbal, Finset.sum_div]
    have hη_ne : η ≠ 0 := hη.ne'
    calc ∑ t : Fin n, c t = (η * ∑ t : Fin n, c t) / η := by field_simp
      _ = ((∑ t : Fin n, d t) / η) / η := by rw [h1]
      _ = (1 / η ^ 2) * ∑ t : Fin n, d t := by field_simp
  calc Optimization.l1Norm (d - c) = ∑ t : Fin n, |d t - c t| := by rfl
    _ ≤ ∑ t : Fin n, (|d t| + |c t|) := Finset.sum_le_sum fun t _ ↦ abs_sub (d t) (c t)
    _ = ∑ t : Fin n, d t + ∑ t : Fin n, c t := by
        rw [Finset.sum_add_distrib]
        congr 1
        · exact Finset.sum_congr rfl fun t _ ↦ abs_of_nonneg (hd t).1
        · exact Finset.sum_congr rfl fun t _ ↦ abs_of_nonneg (hc t).1
    _ = (1 + 1 / η ^ 2) * ∑ t : Fin n, d t := by rw [hsum_c]; ring
    _ ≤ (1 + 1 / η ^ 2) * B := mul_le_mul_of_nonneg_left hdB (by positivity)

private lemma continuous_socTrajectory_pair (η e₀ : ℝ) (k : Fin (n + 1)) :
    Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ socTrajectory η e₀ p.1 p.2 k) := by
  have heq : (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ socTrajectory η e₀ p.1 p.2 k) =
      fun p ↦ e₀ + ∑ t : Fin n,
        (if t.val < k.val then (1 : ℝ) else 0) * (η * p.1 t - p.2 t / η) := by
    ext p
    simp [socTrajectory]
  rw [heq]
  fun_prop

/-- Compactness of `physicalStorageSet` in $\mathbb{R}^n$, confirming Assumption 1 on the
physical storage asset. -/
theorem isCompact_physicalStorageSet (Pmax Δt Emax e₀ η B : ℝ) :
    IsCompact (physicalStorageSet (n := n) Pmax Δt Emax e₀ η B) := by
  let K : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
    (univ.pi (fun _ : Fin n ↦ Icc 0 (Pmax * Δt)) ×ˢ
        univ.pi (fun _ : Fin n ↦ Icc 0 (Pmax * Δt))) ∩
      (⋂ k : Fin (n + 1),
        {p : (Fin n → ℝ) × (Fin n → ℝ) | 0 ≤ socTrajectory η e₀ p.1 p.2 k ∧
          socTrajectory η e₀ p.1 p.2 k ≤ Emax}) ∩
      {p : (Fin n → ℝ) × (Fin n → ℝ) | ∑ t : Fin n, p.2 t ≤ B} ∩
      {p : (Fin n → ℝ) × (Fin n → ℝ) | socTrajectory η e₀ p.1 p.2 (Fin.last n) = e₀}
  have hbox : IsCompact (univ.pi (fun _ : Fin n ↦ Icc 0 (Pmax * Δt)) ×ˢ
      univ.pi (fun _ : Fin n ↦ Icc 0 (Pmax * Δt))) :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hK_closed : IsClosed K := by
    refine (((hbox.isClosed).inter
      (isClosed_iInter fun k ↦
        (isClosed_le continuous_const (continuous_socTrajectory_pair η e₀ k)).inter
        (isClosed_le (continuous_socTrajectory_pair η e₀ k) continuous_const))).inter
      (isClosed_le (by fun_prop) continuous_const)).inter
      (isClosed_eq (continuous_socTrajectory_pair η e₀ (Fin.last n)) continuous_const)
  have hK_comp : IsCompact K := hbox.of_isClosed_subset hK_closed fun _ hp ↦ hp.1.1.1
  have himg : physicalStorageSet (n := n) Pmax Δt Emax e₀ η B =
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ p.2 - p.1) '' K := by
    ext x
    simp only [physicalStorageSet, K, mem_inter_iff, mem_prod, mem_univ_pi, mem_Icc,
      mem_iInter, mem_ofPred_eq, mem_image, Prod.exists]
    exact ⟨fun ⟨c, d, hx, h1, h2, h3, h4, h5⟩ ↦ ⟨c, d, ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, hx.symm⟩,
      fun ⟨c, d, ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, hx⟩ ↦ ⟨c, d, hx.symm, h1, h2, h3, h4, h5⟩⟩
  rw [himg]
  exact hK_comp.image (continuous_snd.sub continuous_fst)

/-- Analytical upper bound on the daily throughput of `physicalStorageSet`:
$L(X) \le (1 + 1/\eta^2) B$ (Section III.A, lines 206–208). -/
theorem throughput_physicalStorageSet_le {Pmax Δt Emax e₀ η B : ℝ}
    (hP : 0 ≤ Pmax * Δt) (he₀ : 0 ≤ e₀) (he_max : e₀ ≤ Emax) (hη : 0 < η) (hB : 0 ≤ B) :
    throughput (physicalStorageSet (n := n) Pmax Δt Emax e₀ η B) ≤ (1 + 1 / η ^ 2) * B := by
  rw [throughput_def]
  refine csSup_le ((physicalStorageSet_nonempty hP he₀ he_max hB).image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact l1Norm_le_of_mem_physicalStorageSet hη hx

/-- Physical storage feasible set with simultaneous charge/discharge exclusion
$\forall t,\, c_t = 0 \lor d_t = 0$ (Section III.A, lines 194–199). -/
def physicalStorageSetWithExclusion (Pmax Δt Emax e₀ η B : ℝ) : Set (Fin n → ℝ) :=
  {x : Fin n → ℝ | ∃ c d : Fin n → ℝ,
    x = d - c ∧
    (∀ t : Fin n, 0 ≤ c t ∧ c t ≤ Pmax * Δt) ∧
    (∀ t : Fin n, 0 ≤ d t ∧ d t ≤ Pmax * Δt) ∧
    (∀ t : Fin n, c t = 0 ∨ d t = 0) ∧
    (∀ k : Fin (n + 1), 0 ≤ socTrajectory η e₀ c d k ∧ socTrajectory η e₀ c d k ≤ Emax) ∧
    ∑ t : Fin n, d t ≤ B ∧
    socTrajectory η e₀ c d (Fin.last n) = e₀}

/-- Membership characterization for `physicalStorageSetWithExclusion`. -/
@[simp, grind =]
theorem mem_physicalStorageSetWithExclusion_iff {Pmax Δt Emax e₀ η B : ℝ} {x : Fin n → ℝ} :
    x ∈ physicalStorageSetWithExclusion Pmax Δt Emax e₀ η B ↔
      ∃ c d : Fin n → ℝ,
        x = d - c ∧
        (∀ t : Fin n, 0 ≤ c t ∧ c t ≤ Pmax * Δt) ∧
        (∀ t : Fin n, 0 ≤ d t ∧ d t ≤ Pmax * Δt) ∧
        (∀ t : Fin n, c t = 0 ∨ d t = 0) ∧
        (∀ k : Fin (n + 1), 0 ≤ socTrajectory η e₀ c d k ∧ socTrajectory η e₀ c d k ≤ Emax) ∧
        ∑ t : Fin n, d t ≤ B ∧
        socTrajectory η e₀ c d (Fin.last n) = e₀ := Iff.rfl

/-- `physicalStorageSetWithExclusion` is a subset of `physicalStorageSet`. -/
theorem physicalStorageSetWithExclusion_subset (Pmax Δt Emax e₀ η B : ℝ) :
    physicalStorageSetWithExclusion (n := n) Pmax Δt Emax e₀ η B ⊆
      physicalStorageSet (n := n) Pmax Δt Emax e₀ η B := by
  rintro x ⟨c, d, hx, hc, hd, _, hsoc, hdB, hbal⟩
  exact ⟨c, d, hx, hc, hd, hsoc, hdB, hbal⟩

/-- Membership of the idle zero schedule in `physicalStorageSetWithExclusion`. -/
theorem zero_mem_physicalStorageSetWithExclusion {Pmax Δt Emax e₀ η B : ℝ}
    (hP : 0 ≤ Pmax * Δt) (he₀ : 0 ≤ e₀) (he_max : e₀ ≤ Emax) (hB : 0 ≤ B) :
    (0 : Fin n → ℝ) ∈ physicalStorageSetWithExclusion (n := n) Pmax Δt Emax e₀ η B := by
  refine ⟨0, 0, by simp, fun _ ↦ ⟨le_rfl, hP⟩, fun _ ↦ ⟨le_rfl, hP⟩, fun _ ↦ Or.inl rfl,
    fun k ↦ ?_, by simp [hB], ?_⟩
  · simp [socTrajectory, he₀, he_max]
  · simp [socTrajectory]

/-- Nonemptiness of `physicalStorageSetWithExclusion` under nonnegative parameter bounds. -/
theorem physicalStorageSetWithExclusion_nonempty {Pmax Δt Emax e₀ η B : ℝ}
    (hP : 0 ≤ Pmax * Δt) (he₀ : 0 ≤ e₀) (he_max : e₀ ≤ Emax) (hB : 0 ≤ B) :
    (physicalStorageSetWithExclusion (n := n) Pmax Δt Emax e₀ η B).Nonempty :=
  ⟨0, zero_mem_physicalStorageSetWithExclusion hP he₀ he_max hB⟩

/-- Compactness of `physicalStorageSetWithExclusion` in $\mathbb{R}^n$, confirming Assumption 1
even with the non-convex charge/discharge exclusion constraint. -/
theorem isCompact_physicalStorageSetWithExclusion (Pmax Δt Emax e₀ η B : ℝ) :
    IsCompact (physicalStorageSetWithExclusion (n := n) Pmax Δt Emax e₀ η B) := by
  let K : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
    (univ.pi (fun _ : Fin n ↦ Icc 0 (Pmax * Δt)) ×ˢ
        univ.pi (fun _ : Fin n ↦ Icc 0 (Pmax * Δt))) ∩
      (⋂ t : Fin n, {p : (Fin n → ℝ) × (Fin n → ℝ) | p.1 t = 0 ∨ p.2 t = 0}) ∩
      (⋂ k : Fin (n + 1),
        {p : (Fin n → ℝ) × (Fin n → ℝ) | 0 ≤ socTrajectory η e₀ p.1 p.2 k ∧
          socTrajectory η e₀ p.1 p.2 k ≤ Emax}) ∩
      {p : (Fin n → ℝ) × (Fin n → ℝ) | ∑ t : Fin n, p.2 t ≤ B} ∩
      {p : (Fin n → ℝ) × (Fin n → ℝ) | socTrajectory η e₀ p.1 p.2 (Fin.last n) = e₀}
  have hbox : IsCompact (univ.pi (fun _ : Fin n ↦ Icc 0 (Pmax * Δt)) ×ˢ
      univ.pi (fun _ : Fin n ↦ Icc 0 (Pmax * Δt))) :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hexcl_closed : IsClosed
      (⋂ t : Fin n, {p : (Fin n → ℝ) × (Fin n → ℝ) | p.1 t = 0 ∨ p.2 t = 0}) := by
    refine isClosed_iInter fun t ↦ ?_
    exact (isClosed_eq ((continuous_apply t).comp continuous_fst) continuous_const).union
      (isClosed_eq ((continuous_apply t).comp continuous_snd) continuous_const)
  have hK_closed : IsClosed K := by
    refine ((((hbox.isClosed.inter hexcl_closed).inter
      (isClosed_iInter fun k ↦
        (isClosed_le continuous_const (continuous_socTrajectory_pair η e₀ k)).inter
        (isClosed_le (continuous_socTrajectory_pair η e₀ k) continuous_const))).inter
      (isClosed_le (by fun_prop) continuous_const)).inter
      (isClosed_eq (continuous_socTrajectory_pair η e₀ (Fin.last n)) continuous_const))
  have hK_comp : IsCompact K := hbox.of_isClosed_subset hK_closed fun _ hp ↦ hp.1.1.1.1
  have himg : physicalStorageSetWithExclusion (n := n) Pmax Δt Emax e₀ η B =
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ p.2 - p.1) '' K := by
    ext x
    simp only [physicalStorageSetWithExclusion, K, mem_inter_iff, mem_prod, mem_univ_pi,
      mem_Icc, mem_iInter, mem_ofPred_eq, mem_image, Prod.exists]
    exact ⟨fun ⟨c, d, hx, h1, h2, hex, h3, h4, h5⟩ ↦
        ⟨c, d, ⟨⟨⟨⟨⟨h1, h2⟩, hex⟩, h3⟩, h4⟩, h5⟩, hx.symm⟩,
      fun ⟨c, d, ⟨⟨⟨⟨⟨h1, h2⟩, hex⟩, h3⟩, h4⟩, h5⟩, hx⟩ ↦
        ⟨c, d, hx.symm, h1, h2, hex, h3, h4, h5⟩⟩
  rw [himg]
  exact hK_comp.image (continuous_snd.sub continuous_fst)

/-- Analytical $\ell_1$ norm bound for schedules in `physicalStorageSetWithExclusion`. -/
theorem l1Norm_le_of_mem_physicalStorageSetWithExclusion {Pmax Δt Emax e₀ η B : ℝ}
    (hη : 0 < η) {x : Fin n → ℝ}
    (hx : x ∈ physicalStorageSetWithExclusion Pmax Δt Emax e₀ η B) :
    Optimization.l1Norm x ≤ (1 + 1 / η ^ 2) * B :=
  l1Norm_le_of_mem_physicalStorageSet hη (physicalStorageSetWithExclusion_subset _ _ _ _ _ _ hx)

/-- Analytical upper bound on the daily throughput of `physicalStorageSetWithExclusion`:
$L(X_{\mathrm{excl}}) \le (1 + 1/\eta^2) B$. -/
theorem throughput_physicalStorageSetWithExclusion_le {Pmax Δt Emax e₀ η B : ℝ}
    (hP : 0 ≤ Pmax * Δt) (he₀ : 0 ≤ e₀) (he_max : e₀ ≤ Emax) (hη : 0 < η) (hB : 0 ≤ B) :
    throughput (physicalStorageSetWithExclusion (n := n) Pmax Δt Emax e₀ η B) ≤
      (1 + 1 / η ^ 2) * B :=
  (throughput_mono (isCompact_physicalStorageSet _ _ _ _ _ _)
    (physicalStorageSetWithExclusion_nonempty hP he₀ he_max hB)
    (physicalStorageSetWithExclusion_subset _ _ _ _ _ _)).trans
    (throughput_physicalStorageSet_le hP he₀ he_max hη hB)

private lemma neg_three_eighths_not_mem_exclusion :
    (fun _ : Fin 2 ↦ -(3 / 8 : ℝ)) ∉
      physicalStorageSetWithExclusion (n := 2) 1 1 2 1 (1 / 2) 1 := by
  rintro ⟨c, d, hx, hc, hd, hexcl, _, _, hbal⟩
  have hd_zero : ∀ t : Fin 2, d t = 0 := by
    intro t
    have hxt : d t - c t = -(3 / 8 : ℝ) := congrFun hx t |>.symm
    rcases hexcl t with hc0 | hd0
    · linarith [(hd t).1]
    · exact hd0
  have hc_pos : ∀ t : Fin 2, c t = 3 / 8 := by
    intro t
    have hxt : d t - c t = -(3 / 8 : ℝ) := congrFun hx t |>.symm
    linarith [hd_zero t]
  rw [socTrajectory_last_eq_init_iff] at hbal
  simp only [Fin.sum_univ_two, hd_zero, hc_pos, zero_div, add_zero] at hbal
  norm_num at hbal

/-- Strict inclusion of `physicalStorageSetWithExclusion` in `physicalStorageSet` when $\eta < 1$:
simultaneous charging and discharging can reduce net energy to a strictly negative schedule
$(-3/8, -3/8)$ unattainable under mutual exclusion. -/
theorem exists_mem_physicalStorageSet_not_mem_exclusion :
    ∃ x : Fin 2 → ℝ,
      x ∈ physicalStorageSet (n := 2) 1 1 2 1 (1 / 2) 1 ∧
      x ∉ physicalStorageSetWithExclusion (n := 2) 1 1 2 1 (1 / 2) 1 := by
  refine ⟨fun _ ↦ -(3 / 8 : ℝ), ?_, neg_three_eighths_not_mem_exclusion⟩
  refine ⟨fun _ ↦ 1 / 2, fun _ ↦ 1 / 8, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext t; norm_num
  · intro _; norm_num
  · intro _; norm_num
  · intro k
    have hsoc : socTrajectory (1 / 2 : ℝ) 1 (fun _ : Fin 2 ↦ 1 / 2)
        (fun _ : Fin 2 ↦ 1 / 8) k = 1 := by
      simp [socTrajectory]; norm_num
    rw [hsoc]
    norm_num
  · rw [Fin.sum_univ_two]; norm_num
  · rw [socTrajectory_last, Fin.sum_univ_two]
    norm_num

/-- Non-convexity of `physicalStorageSetWithExclusion` (Section III.A, lines 194–195): two feasible
schedules `![-1, 1/4]` and `![1/4, -1]` have midpoint `(-3/8, -3/8)` outside the exclusion set. -/
theorem not_convex_physicalStorageSetWithExclusion :
    ¬ Convex ℝ (physicalStorageSetWithExclusion (n := 2) 1 1 2 1 (1 / 2) 1) := by
  intro hconv
  let x : Fin 2 → ℝ := ![-1, 1 / 4]
  let y : Fin 2 → ℝ := ![1 / 4, -1]
  have hx : x ∈ physicalStorageSetWithExclusion (n := 2) 1 1 2 1 (1 / 2) 1 := by
    refine ⟨![1, 0], ![0, 1 / 4], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext t; fin_cases t <;> simp [x]
    · intro t; fin_cases t <;> norm_num
    · intro t; fin_cases t <;> norm_num
    · intro t; fin_cases t <;> simp
    · intro k; fin_cases k <;> simp [socTrajectory, Fin.sum_univ_two] <;> norm_num
    · rw [Fin.sum_univ_two]; norm_num
    · rw [socTrajectory_last, Fin.sum_univ_two]
      simp; norm_num
  have hy : y ∈ physicalStorageSetWithExclusion (n := 2) 1 1 2 1 (1 / 2) 1 := by
    refine ⟨![0, 1], ![1 / 4, 0], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext t; fin_cases t <;> simp [y]
    · intro t; fin_cases t <;> norm_num
    · intro t; fin_cases t <;> norm_num
    · intro t; fin_cases t <;> simp
    · intro k; fin_cases k <;> simp [socTrajectory, Fin.sum_univ_two] <;> norm_num
    · rw [Fin.sum_univ_two]; norm_num
    · rw [socTrajectory_last, Fin.sum_univ_two]
      simp; norm_num
  have hmid : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈
      physicalStorageSetWithExclusion (n := 2) 1 1 2 1 (1 / 2) 1 :=
    hconv hx hy (by norm_num) (by norm_num) (by norm_num)
  have hmid_eq : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y = fun _ : Fin 2 ↦ -(3 / 8 : ℝ) := by
    ext t
    fin_cases t <;> simp [x, y] <;> norm_num
  rw [hmid_eq] at hmid
  exact neg_three_eighths_not_mem_exclusion hmid

/-- Strictly positive daily throughput of `physicalStorageSetWithExclusion` for any non-degenerate
storage asset with at least two intervals (`2 ≤ n`), positive power limit, interior initial state
of charge, positive efficiency, and positive cycle budget. -/
theorem throughput_physicalStorageSetWithExclusion_pos {Pmax Δt Emax e₀ η B : ℝ}
    (hn : 2 ≤ n) (hP : 0 < Pmax * Δt) (he₀ : 0 < e₀) (he_max : e₀ < Emax)
    (hη : 0 < η) (hB : 0 < B) :
    0 < throughput (physicalStorageSetWithExclusion (n := n) Pmax Δt Emax e₀ η B) := by
  let δ : ℝ :=
    min (Pmax * Δt) (min ((Pmax * Δt) / η ^ 2) (min ((Emax - e₀) / η) (B / η ^ 2)))
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    exact lt_min hP (lt_min (div_pos hP (sq_pos_of_pos hη))
      (lt_min (div_pos (sub_pos.mpr he_max) hη) (div_pos hB (sq_pos_of_pos hη))))
  have hδ_P : δ ≤ Pmax * Δt := min_le_left _ _
  have hδ_P2 : δ ≤ (Pmax * Δt) / η ^ 2 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hδ_E : δ ≤ (Emax - e₀) / η :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_B : δ ≤ B / η ^ 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let c : Fin n → ℝ := fun t ↦ if t.val = 0 then δ else 0
  let d : Fin n → ℝ := fun t ↦ if t.val = 1 then η ^ 2 * δ else 0
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hη_ne : η ≠ 0 := hη.ne'
  have hsum_c : ∀ k : Fin (n + 1), (∑ t : Fin n, if t.val < k.val then η * c t else 0) =
      if 0 < k.val then η * δ else 0 := by
    intro k
    have : (fun t : Fin n ↦ if t.val < k.val then η * c t else 0) =
        fun t ↦ if t = i0 then (if 0 < k.val then η * δ else 0) else 0 := by
      ext t
      by_cases ht : t = i0
      · subst ht; simp [c, i0]
      · have ht0 : t.val ≠ 0 := fun h ↦ ht (Fin.ext h)
        simp [c, ht, ht0]
    rw [this, Finset.sum_ite_eq']
    simp
  have hsum_d : ∀ k : Fin (n + 1), (∑ t : Fin n, if t.val < k.val then d t / η else 0) =
      if 1 < k.val then η * δ else 0 := by
    intro k
    have : (fun t : Fin n ↦ if t.val < k.val then d t / η else 0) =
        fun t ↦ if t = i1 then (if 1 < k.val then η * δ else 0) else 0 := by
      ext t
      by_cases ht : t = i1
      · subst ht
        have hd1 : d i1 / η = η * δ := by simp [d, i1]; field_simp
        by_cases hk : 1 < k.val <;> simp [i1, hk, hd1]
      · have ht1 : t.val ≠ 1 := fun h ↦ ht (Fin.ext h)
        simp [d, ht, ht1]
    rw [this, Finset.sum_ite_eq']
    simp
  have hsoc_eq : ∀ k : Fin (n + 1), socTrajectory η e₀ c d k =
      e₀ + (if 0 < k.val then η * δ else 0) - (if 1 < k.val then η * δ else 0) := by
    intro k
    rw [socTrajectory_apply]
    have hsplit : (∑ t : Fin n, if t.val < k.val then η * c t - d t / η else 0) =
        (∑ t : Fin n, if t.val < k.val then η * c t else 0) -
        (∑ t : Fin n, if t.val < k.val then d t / η else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      split_ifs <;> ring
    rw [hsplit, hsum_c k, hsum_d k]
    ring
  have hmem : (d - c) ∈ physicalStorageSetWithExclusion (n := n) Pmax Δt Emax e₀ η B := by
    refine ⟨c, d, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t
      dsimp [c]
      split_ifs
      · exact ⟨hδ_pos.le, hδ_P⟩
      · exact ⟨le_rfl, hP.le⟩
    · intro t
      dsimp [d]
      split_ifs
      · exact ⟨mul_nonneg (sq_nonneg η) hδ_pos.le, (le_div_iff₀' (sq_pos_of_pos hη)).mp hδ_P2⟩
      · exact ⟨le_rfl, hP.le⟩
    · intro t
      by_cases ht : t.val = 0
      · right; simp [d, ht]
      · left; simp [c, ht]
    · intro k
      rw [hsoc_eq k]
      by_cases h0 : 0 < k.val <;> by_cases h1 : 1 < k.val
      · simp [h0, h1, he₀.le, he_max.le]
      · simp only [h0, h1, ↓reduceIte]
        have hηδ_le : η * δ ≤ Emax - e₀ := (le_div_iff₀' hη).mp hδ_E
        exact ⟨by linarith [mul_pos hη hδ_pos], by linarith⟩
      · omega
      · simp [h0, h1, he₀.le, he_max.le]
    · have hd_sum : ∑ t : Fin n, d t = η ^ 2 * δ := by
        have : (fun t : Fin n ↦ d t) = fun t ↦ if t = i1 then η ^ 2 * δ else 0 := by
          ext t
          by_cases ht : t = i1
          · subst ht; simp [d, i1]
          · have ht1 : t.val ≠ 1 := fun h ↦ ht (Fin.ext h)
            simp [d, ht, ht1]
        rw [this, Finset.sum_ite_eq']
        simp
      rw [hd_sum]
      exact (le_div_iff₀' (sq_pos_of_pos hη)).mp hδ_B
    · rw [hsoc_eq (Fin.last n), Fin.val_last]
      split_ifs <;> first | omega | ring
  have hl1_pos : 0 < Optimization.l1Norm (d - c) := by
    have h0_le : δ ≤ Optimization.l1Norm (d - c) := by
      have hi0 : |d i0 - c i0| ≤ ∑ t : Fin n, |d t - c t| :=
        Finset.single_le_sum (fun t _ ↦ abs_nonneg (d t - c t)) (Finset.mem_univ i0)
      have hc0 : |d i0 - c i0| = δ := by
        simp [c, d, i0, abs_of_pos hδ_pos]
      simpa [Optimization.l1Norm_def, hc0] using hi0
    exact hδ_pos.trans_le h0_le
  exact hl1_pos.trans_le
    (l1Norm_le_throughput (isCompact_physicalStorageSetWithExclusion _ _ _ _ _ _) hmem)

private lemma ite_lt_succ_split (a b : ℕ) (x : ℝ) :
    (if a < b + 1 then x else 0) = (if a < b then x else 0) + (if a = b then x else 0) := by
  split_ifs <;> first | omega | ring

private lemma ite_true_eq {α : Type*} {c : Prop} [Decidable c] (a b : α) (hc : c) :
    (if c then a else b) = a := by
  split_ifs; rfl

private lemma ite_false_eq {α : Type*} {c : Prop} [Decidable c] (a b : α) (hc : ¬c) :
    (if c then a else b) = b := by
  split_ifs; rfl

private lemma paperAsset_partial_sum (k : ℕ) :
    (∑ t : Fin 24, if t.val < k then
        Real.sqrt (17 / 20) * (if t.val < 12 ∧ t.val % 2 = 0 then (10 / 17 : ℝ) else 0) -
        (if t.val < 12 ∧ t.val % 2 = 1 then (1 / 2 : ℝ) else 0) / Real.sqrt (17 / 20)
      else 0) =
      if k < 12 ∧ k % 2 = 1 then Real.sqrt (17 / 20) * (10 / 17 : ℝ) else 0 := by
  have hη_pos : 0 < Real.sqrt (17 / 20 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hsq : Real.sqrt (17 / 20 : ℝ) * Real.sqrt (17 / 20) = 17 / 20 :=
    Real.mul_self_sqrt (by norm_num)
  have hbal_step :
      (1 / 2 : ℝ) / Real.sqrt (17 / 20) = Real.sqrt (17 / 20) * (10 / 17 : ℝ) := by
    rw [div_eq_iff hη_pos.ne', mul_assoc, mul_comm (10 / 17 : ℝ) _, ← mul_assoc, hsq]
    norm_num
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : ∀ t : Fin 24, (if t.val < k + 1 then
          Real.sqrt (17 / 20) * (if t.val < 12 ∧ t.val % 2 = 0 then (10 / 17 : ℝ) else 0) -
          (if t.val < 12 ∧ t.val % 2 = 1 then (1 / 2 : ℝ) else 0) / Real.sqrt (17 / 20)
        else 0) =
        (if t.val < k then
          Real.sqrt (17 / 20) * (if t.val < 12 ∧ t.val % 2 = 0 then (10 / 17 : ℝ) else 0) -
          (if t.val < 12 ∧ t.val % 2 = 1 then (1 / 2 : ℝ) else 0) / Real.sqrt (17 / 20)
        else 0) +
        (if t.val = k then
          Real.sqrt (17 / 20) * (if t.val < 12 ∧ t.val % 2 = 0 then (10 / 17 : ℝ) else 0) -
          (if t.val < 12 ∧ t.val % 2 = 1 then (1 / 2 : ℝ) else 0) / Real.sqrt (17 / 20)
        else 0) :=
      fun t ↦ ite_lt_succ_split t.val k _
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, ih]
    by_cases hk24 : k < 24
    · let tk : Fin 24 := ⟨k, hk24⟩
      have hterm : (∑ t : Fin 24, if t.val = k then
            Real.sqrt (17 / 20) * (if t.val < 12 ∧ t.val % 2 = 0 then (10 / 17 : ℝ) else 0) -
            (if t.val < 12 ∧ t.val % 2 = 1 then (1 / 2 : ℝ) else 0) / Real.sqrt (17 / 20)
          else 0) =
          Real.sqrt (17 / 20) * (if k < 12 ∧ k % 2 = 0 then (10 / 17 : ℝ) else 0) -
          (if k < 12 ∧ k % 2 = 1 then (1 / 2 : ℝ) else 0) / Real.sqrt (17 / 20) := by
        have : (fun t : Fin 24 ↦ if t.val = k then
              Real.sqrt (17 / 20) * (if t.val < 12 ∧ t.val % 2 = 0 then (10 / 17 : ℝ) else 0) -
              (if t.val < 12 ∧ t.val % 2 = 1 then (1 / 2 : ℝ) else 0) / Real.sqrt (17 / 20)
            else 0) =
            fun t : Fin 24 ↦ if t = tk then
              Real.sqrt (17 / 20) * (if k < 12 ∧ k % 2 = 0 then (10 / 17 : ℝ) else 0) -
              (if k < 12 ∧ k % 2 = 1 then (1 / 2 : ℝ) else 0) / Real.sqrt (17 / 20)
            else 0 := by
          ext t
          by_cases ht : t = tk
          · subst ht; simp [tk]
          · have htv : t.val ≠ k := fun h ↦ ht (Fin.ext h)
            simp [ht, htv]
        rw [this, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
      rw [hterm]
      by_cases hk12 : k < 12
      · by_cases hmod : k % 2 = 0
        · have h1 : ¬ (k < 12 ∧ k % 2 = 1) := by omega
          have h2 : k < 12 ∧ k % 2 = 0 := ⟨hk12, hmod⟩
          have h3 : k + 1 < 12 ∧ (k + 1) % 2 = 1 := by omega
          rw [ite_false_eq _ _ h1, ite_true_eq _ _ h2, ite_false_eq _ _ h1, ite_true_eq _ _ h3]
          ring
        · have h1 : k < 12 ∧ k % 2 = 1 := ⟨hk12, by omega⟩
          have h2 : ¬ (k < 12 ∧ k % 2 = 0) := by omega
          have h3 : ¬ (k + 1 < 12 ∧ (k + 1) % 2 = 1) := by omega
          rw [ite_true_eq _ _ h1, ite_false_eq _ _ h2, ite_true_eq _ _ h1, ite_false_eq _ _ h3]
          linarith [hbal_step]
      · have h1 : ¬ (k < 12 ∧ k % 2 = 1) := by omega
        have h2 : ¬ (k < 12 ∧ k % 2 = 0) := by omega
        have h3 : ¬ (k + 1 < 12 ∧ (k + 1) % 2 = 1) := by omega
        rw [ite_false_eq _ _ h1, ite_false_eq _ _ h2, ite_false_eq _ _ h1, ite_false_eq _ _ h3]
        ring
    · have hzero : (∑ t : Fin 24, if t.val = k then
            Real.sqrt (17 / 20) * (if t.val < 12 ∧ t.val % 2 = 0 then (10 / 17 : ℝ) else 0) -
            (if t.val < 12 ∧ t.val % 2 = 1 then (1 / 2 : ℝ) else 0) / Real.sqrt (17 / 20)
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun t _ ↦ ?_
        have : t.val ≠ k := by omega
        simp only [this, ↓reduceIte]
      have h1 : ¬ (k < 12 ∧ k % 2 = 1) := by omega
      have h2 : ¬ (k + 1 < 12 ∧ (k + 1) % 2 = 1) := by omega
      rw [hzero, ite_false_eq _ _ h1, ite_false_eq _ _ h2, add_zero]

private lemma paperAsset_witness_mem_exclusion :
    let c : Fin 24 → ℝ := fun t ↦ if t.val < 12 ∧ t.val % 2 = 0 then 10 / 17 else 0
    let d : Fin 24 → ℝ := fun t ↦ if t.val < 12 ∧ t.val % 2 = 1 then 1 / 2 else 0
    (d - c) ∈ physicalStorageSetWithExclusion (n := 24) 1 1 2 1 (Real.sqrt (17 / 20)) 3 ∧
      Optimization.l1Norm (d - c) = 111 / 17 := by
  intro c d
  have hη_le : Real.sqrt (17 / 20 : ℝ) * (10 / 17 : ℝ) ≤ 1 := by
    have h1 : Real.sqrt (17 / 20 : ℝ) ≤ 1 := Real.sqrt_le_one.mpr (by norm_num)
    nlinarith [Real.sqrt_nonneg (17 / 20 : ℝ)]
  have hsum_d : ∑ t : Fin 24, d t = 3 := by
    have hcard :
        (Finset.univ.filter fun t : Fin 24 ↦ t.val < 12 ∧ t.val % 2 = 1).card = 6 := by
      decide
    have hrewrite : ∑ t : Fin 24, d t =
        ((Finset.univ.filter fun t : Fin 24 ↦ t.val < 12 ∧ t.val % 2 = 1).card : ℝ) *
          (1 / 2 : ℝ) := by
      simp only [d, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    rw [hrewrite, hcard]
    norm_num
  have hsum_c : ∑ t : Fin 24, c t = 60 / 17 := by
    have hcard :
        (Finset.univ.filter fun t : Fin 24 ↦ t.val < 12 ∧ t.val % 2 = 0).card = 6 := by
      decide
    have hrewrite : ∑ t : Fin 24, c t =
        ((Finset.univ.filter fun t : Fin 24 ↦ t.val < 12 ∧ t.val % 2 = 0).card : ℝ) *
          (10 / 17 : ℝ) := by
      simp only [c, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    rw [hrewrite, hcard]
    norm_num
  refine ⟨⟨c, d, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro t
    dsimp [c]
    split_ifs <;> norm_num
  · intro t
    dsimp [d]
    split_ifs <;> norm_num
  · intro t
    by_cases h : t.val < 12 ∧ t.val % 2 = 0
    · right; simp [d, h.2]
    · left; simp [c, h]
  · intro k
    rw [socTrajectory_apply, paperAsset_partial_sum k.val]
    split_ifs <;> constructor <;> linarith [Real.sqrt_nonneg (17 / 20 : ℝ)]
  · exact hsum_d.le
  · rw [socTrajectory_apply, paperAsset_partial_sum (Fin.last 24).val, Fin.val_last]
    split_ifs <;> first | omega | ring
  · rw [Optimization.l1Norm_def]
    have habs : ∀ t : Fin 24, |d t - c t| = d t + c t := by
      intro t
      dsimp [c, d]
      split_ifs <;> first | omega | norm_num
    simp_rw [Pi.sub_apply, habs, Finset.sum_add_distrib]
    rw [hsum_d, hsum_c]
    norm_num

/-- Exact daily throughput $L(X_{\mathrm{excl}}) = 111 / 17$ for the paper's studied asset
($1\,\mathrm{MW}$, $2\,\mathrm{MWh}$, $85\%$ round-trip efficiency, $1.5$ cycles/day, $50\%$
initial/final state of charge, with simultaneous charge/discharge exclusion; Section III.A,
lines 207–208 and Section V.A, lines 404–406). -/
theorem throughput_paperAsset_exclusion_eq :
    throughput
        (physicalStorageSetWithExclusion (n := 24) 1 1 2 1 (Real.sqrt (17 / 20)) 3) =
      111 / 17 := by
  have hη_pos : 0 < Real.sqrt (17 / 20 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hη_sq : (Real.sqrt (17 / 20 : ℝ)) ^ 2 = 17 / 20 := Real.sq_sqrt (by norm_num)
  have hup : throughput
      (physicalStorageSetWithExclusion (n := 24) 1 1 2 1 (Real.sqrt (17 / 20)) 3) ≤ 111 / 17 := by
    have hle := throughput_physicalStorageSetWithExclusion_le (n := 24)
      (Pmax := 1) (Δt := 1) (Emax := 2) (e₀ := 1) (η := Real.sqrt (17 / 20)) (B := 3)
      (by norm_num) (by norm_num) (by norm_num) hη_pos (by norm_num)
    rw [hη_sq] at hle
    linarith
  obtain ⟨hmem, hl1⟩ := paperAsset_witness_mem_exclusion
  have hlo : (111 / 17 : ℝ) ≤ throughput
      (physicalStorageSetWithExclusion (n := 24) 1 1 2 1 (Real.sqrt (17 / 20)) 3) := by
    rw [← hl1]
    exact l1Norm_le_throughput (isCompact_physicalStorageSetWithExclusion _ _ _ _ _ _) hmem
  exact le_antisymm hup hlo

/-- Exact daily throughput $L(X) = 111 / 17$ for the paper's studied asset without exclusion
(Section III.A, lines 207–208 and Section V.A, lines 404–406). -/
theorem throughput_paperAsset_eq :
    throughput (physicalStorageSet (n := 24) 1 1 2 1 (Real.sqrt (17 / 20)) 3) = 111 / 17 := by
  have hη_pos : 0 < Real.sqrt (17 / 20 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hη_sq : (Real.sqrt (17 / 20 : ℝ)) ^ 2 = 17 / 20 := Real.sq_sqrt (by norm_num)
  have hup : throughput
      (physicalStorageSet (n := 24) 1 1 2 1 (Real.sqrt (17 / 20)) 3) ≤ 111 / 17 := by
    have hle := throughput_physicalStorageSet_le (n := 24)
      (Pmax := 1) (Δt := 1) (Emax := 2) (e₀ := 1) (η := Real.sqrt (17 / 20)) (B := 3)
      (by norm_num) (by norm_num) (by norm_num) hη_pos (by norm_num)
    rw [hη_sq] at hle
    linarith
  obtain ⟨hmem, hl1⟩ := paperAsset_witness_mem_exclusion
  have hlo : (111 / 17 : ℝ) ≤ throughput
      (physicalStorageSet (n := 24) 1 1 2 1 (Real.sqrt (17 / 20)) 3) := by
    rw [← hl1]
    exact l1Norm_le_throughput (isCompact_physicalStorageSet _ _ _ _ _ _)
      (physicalStorageSetWithExclusion_subset _ _ _ _ _ _ hmem)
  exact le_antisymm hup hlo

/-- Confirmation that the paper's rounded throughput cap `6.53` matches the exact rational
calibration $111 / 17 \in (6.529, 6.530)$. -/
theorem paperAsset_throughput_mem_Ioo :
    throughput (physicalStorageSet (n := 24) 1 1 2 1 (Real.sqrt (17 / 20)) 3) ∈
      Set.Ioo (6.529 : ℝ) 6.530 := by
  rw [throughput_paperAsset_eq]
  constructor <;> norm_num

end PhysicalStorageSet

end Papers.arxiv_2608_08377

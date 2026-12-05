module

public import Papers.arxiv_2604_13089.NonstandardModel

/-!
# Branch Model Tree Spaces `𝒞` and `𝒟`

This module formalizes the continuous-branch tree space $\mathcal{C}$ and the finite-support branch
space $\mathcal{D}$ from Section 1.4 (`main.tex:232–247`) of Alexander Shnirelman's paper *On the
Structure of Asymptotic Space of the Lobachevsky Plane* (`arXiv:2604.13089v1`):

- `Papers.«arxiv-2604.13089».ContinuousBranchPoint`: elements $(f, a)$ of $\mathcal{C}$, moment of
  separation `sepMoment` `(1.3)`, distance `branchDist` `(1.2)`, and its canonical `MetricSpace`
  instance (`main.tex:244`).
- `Papers.«arxiv-2604.13089».FiniteSupportBranchPoint`,
  `Papers.«arxiv-2604.13089».FiniteSupportBranchSpace`: elements $(f, a)$ of $\mathcal{D}$,
  `PseudoMetricSpace` structure, separation quotient `MetricSpace`, and the compiling
  non-definiteness witness `finiteSupportBranchPoint_branchDist_eq_zero_ne`.

## Source correspondence

- `main.tex`, Section 1.4 (`lines 232–247`), equations `(1.2)–(1.3)`.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Papers.arxiv_2604_13089

/-- Element of the continuous-branch space $\mathcal{C}$ (`main.tex:232`): a pair $(f, a)$ with
$a \ge 0$ and $f : \mathbb{R} \to \mathbb{R}$ continuous on $[0, a]$, vanishing at $0$ and off
$(0, a]$. -/
@[ext]
structure ContinuousBranchPoint where
  /-- Length parameter $a \ge 0$. -/
  len : ℝ
  /-- Proof that $0 \le \mathrm{len}$. -/
  len_nonneg : 0 ≤ len
  /-- Branch profile function on $\mathbb{R}$. -/
  fn : ℝ → ℝ
  /-- Continuity on $[0, a]$. -/
  continuousOn_Icc : ContinuousOn fn (Set.Icc 0 len)
  /-- Boundary condition $f(0) = 0$. -/
  fn_zero : fn 0 = 0
  /-- Normalization $f(x) = 0$ for $x \notin [0, a]$. -/
  fn_eq_zero_of_notMem : ∀ x : ℝ, x ∉ Set.Icc 0 len → fn x = 0

/-- Moment of separation $c(\alpha, \beta) = \sup\{s \in [0, \min(a, b)] \mid \forall x \in [0, s],
f(x) = g(x)\}$ from equation `(1.3)` (`main.tex:241`). -/
noncomputable def ContinuousBranchPoint.sepMoment (α β : ContinuousBranchPoint) : ℝ :=
  sSup { s : ℝ | s ∈ Set.Icc 0 (min α.len β.len) ∧ ∀ x ∈ Set.Icc 0 s, α.fn x = β.fn x }

/-- Distance $d_{\mathcal{C}}(\alpha, \beta) = (a - c) + (b - c)$ from equation `(1.2)`
(`main.tex:235`). -/
noncomputable def ContinuousBranchPoint.branchDist (α β : ContinuousBranchPoint) : ℝ :=
  (α.len - α.sepMoment β) + (β.len - α.sepMoment β)

namespace ContinuousBranchPoint

private lemma sepMomentSet_nonempty (α β : ContinuousBranchPoint) :
    { s : ℝ | s ∈ Set.Icc 0 (min α.len β.len) ∧ ∀ x ∈ Set.Icc 0 s, α.fn x = β.fn x }.Nonempty :=
  ⟨0, ⟨le_rfl, le_min α.len_nonneg β.len_nonneg⟩, fun x hx ↦ by
    have hx0 : x = 0 := le_antisymm hx.2 hx.1
    rw [hx0, α.fn_zero, β.fn_zero]⟩

private lemma sepMomentSet_bddAbove (α β : ContinuousBranchPoint) :
    BddAbove { s : ℝ | s ∈ Set.Icc 0 (min α.len β.len) ∧
      ∀ x ∈ Set.Icc 0 s, α.fn x = β.fn x } :=
  ⟨min α.len β.len, fun _ hs ↦ hs.1.2⟩

theorem sepMoment_nonneg (α β : ContinuousBranchPoint) : 0 ≤ α.sepMoment β :=
  le_csSup (sepMomentSet_bddAbove α β) (sepMomentSet_nonempty α β).some_mem |>.trans'
    (sepMomentSet_nonempty α β).some_mem.1.1

theorem sepMoment_le_min (α β : ContinuousBranchPoint) :
    α.sepMoment β ≤ min α.len β.len :=
  csSup_le (sepMomentSet_nonempty α β) fun _ hs ↦ hs.1.2

theorem sepMoment_le_left (α β : ContinuousBranchPoint) : α.sepMoment β ≤ α.len :=
  (sepMoment_le_min α β).trans (min_le_left _ _)

theorem sepMoment_le_right (α β : ContinuousBranchPoint) : α.sepMoment β ≤ β.len :=
  (sepMoment_le_min α β).trans (min_le_right _ _)

theorem sepMoment_comm (α β : ContinuousBranchPoint) :
    α.sepMoment β = β.sepMoment α := by
  dsimp [sepMoment]
  congr 1
  ext s
  simp only [Set.mem_ofPred_eq, min_comm]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun x hx ↦ (h2 x hx).symm⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, fun x hx ↦ (h2 x hx).symm⟩⟩

theorem sepMoment_self (α : ContinuousBranchPoint) : α.sepMoment α = α.len := by
  refine le_antisymm (sepMoment_le_left α α) ?_
  refine le_csSup (sepMomentSet_bddAbove α α) ?_
  exact ⟨⟨α.len_nonneg, by simp⟩, fun _ _ ↦ rfl⟩

theorem eq_on_Ico_sepMoment (α β : ContinuousBranchPoint) {x : ℝ}
    (hx0 : 0 ≤ x) (hxc : x < α.sepMoment β) : α.fn x = β.fn x := by
  obtain ⟨s, hs, hxs⟩ := exists_lt_of_lt_csSup (sepMomentSet_nonempty α β) hxc
  exact hs.2 x ⟨hx0, hxs.le⟩

theorem eq_on_Icc_sepMoment (α β : ContinuousBranchPoint) {x : ℝ}
    (hx : x ∈ Set.Icc 0 (α.sepMoment β)) : α.fn x = β.fn x := by
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · rcases eq_or_lt_of_le (sepMoment_nonneg α β) with hc0 | hc_pos
    · rw [← hc0, α.fn_zero, β.fn_zero]
    · let u : ℕ → ℝ := fun n ↦ α.sepMoment β * (1 - ((n : ℝ) + 2)⁻¹)
      have hu_lt : ∀ n : ℕ, 0 ≤ u n ∧ u n < α.sepMoment β := by
        intro n
        have hn2 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hpos2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have hinv_pos : 0 < ((n : ℝ) + 2)⁻¹ := inv_pos.mpr hpos2
        have hinv_lt : ((n : ℝ) + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hn2
        constructor
        · exact mul_nonneg hc_pos.le (sub_nonneg.mpr hinv_lt.le)
        · calc α.sepMoment β * (1 - ((n : ℝ) + 2)⁻¹)
              < α.sepMoment β * 1 := mul_lt_mul_of_pos_left (by linarith) hc_pos
            _ = α.sepMoment β := mul_one _
      have hu_eq : α.fn ∘ u = β.fn ∘ u :=
        funext fun n ↦ eq_on_Ico_sepMoment α β (hu_lt n).1 (hu_lt n).2
      have hu_tendsto : Filter.Tendsto u Filter.atTop (𝓝 (α.sepMoment β)) := by
        have hinv : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) Filter.atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp
            (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
        simpa [u] using Filter.Tendsto.const_mul (α.sepMoment β)
          ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv)
      have hc_mem_a : α.sepMoment β ∈ Set.Icc 0 α.len :=
        ⟨hc_pos.le, sepMoment_le_left α β⟩
      have hc_mem_b : α.sepMoment β ∈ Set.Icc 0 β.len :=
        ⟨hc_pos.le, sepMoment_le_right α β⟩
      have hu_a : Filter.Tendsto u Filter.atTop (nhdsWithin (α.sepMoment β) (Set.Icc 0 α.len)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_tendsto
          (Eventually.of_forall fun n ↦
            ⟨(hu_lt n).1, (hu_lt n).2.le.trans (sepMoment_le_left α β)⟩)
      have hu_b : Filter.Tendsto u Filter.atTop (nhdsWithin (α.sepMoment β) (Set.Icc 0 β.len)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_tendsto
          (Eventually.of_forall fun n ↦
            ⟨(hu_lt n).1, (hu_lt n).2.le.trans (sepMoment_le_right α β)⟩)
      have hta := (α.continuousOn_Icc (α.sepMoment β) hc_mem_a).tendsto.comp hu_a
      have htb := (β.continuousOn_Icc (α.sepMoment β) hc_mem_b).tendsto.comp hu_b
      rw [hu_eq] at hta
      exact tendsto_nhds_unique hta htb
  · exact eq_on_Ico_sepMoment α β hx.1 hlt

theorem min_sepMoment_le (α β γ : ContinuousBranchPoint) :
    min (α.sepMoment β) (β.sepMoment γ) ≤ α.sepMoment γ := by
  refine le_csSup (sepMomentSet_bddAbove α γ) ?_
  refine ⟨⟨le_min (sepMoment_nonneg α β) (sepMoment_nonneg β γ),
    le_min ((min_le_left _ _).trans (sepMoment_le_left α β))
      ((min_le_right _ _).trans (sepMoment_le_right β γ))⟩, ?_⟩
  intro x hx
  have h1 : α.fn x = β.fn x :=
    eq_on_Icc_sepMoment α β ⟨hx.1, hx.2.trans (min_le_left _ _)⟩
  have h2 : β.fn x = γ.fn x :=
    eq_on_Icc_sepMoment β γ ⟨hx.1, hx.2.trans (min_le_right _ _)⟩
  exact h1.trans h2

theorem branchDist_nonneg (α β : ContinuousBranchPoint) : 0 ≤ α.branchDist β := by
  dsimp [branchDist]
  have h1 := sepMoment_le_left α β
  have h2 := sepMoment_le_right α β
  linarith

theorem branchDist_self (α : ContinuousBranchPoint) : α.branchDist α = 0 := by
  simp [branchDist, sepMoment_self]

theorem branchDist_comm (α β : ContinuousBranchPoint) :
    α.branchDist β = β.branchDist α := by
  dsimp [branchDist]
  rw [sepMoment_comm α β]
  ring

theorem branchDist_triangle (α β γ : ContinuousBranchPoint) :
    α.branchDist γ ≤ α.branchDist β + β.branchDist γ := by
  dsimp [branchDist]
  have hmin := min_sepMoment_le α β γ
  have h1 := sepMoment_le_right α β
  have h2 := sepMoment_le_left β γ
  rcases le_total (α.sepMoment β) (β.sepMoment γ) with hle | hle
  · rw [min_eq_left hle] at hmin
    linarith
  · rw [min_eq_right hle] at hmin
    linarith

theorem eq_of_branchDist_eq_zero {α β : ContinuousBranchPoint} (h : α.branchDist β = 0) :
    α = β := by
  have h1 : α.sepMoment β ≤ α.len := sepMoment_le_left α β
  have h2 : α.sepMoment β ≤ β.len := sepMoment_le_right α β
  dsimp [branchDist] at h
  have ha : α.len = α.sepMoment β := by linarith
  have hb : β.len = α.sepMoment β := by linarith
  ext x
  · exact ha.trans hb.symm
  · by_cases hx : x ∈ Set.Icc 0 (α.sepMoment β)
    · exact eq_on_Icc_sepMoment α β hx
    · have hxa : x ∉ Set.Icc 0 α.len := by rwa [ha]
      have hxb : x ∉ Set.Icc 0 β.len := by rwa [hb]
      rw [α.fn_eq_zero_of_notMem x hxa, β.fn_eq_zero_of_notMem x hxb]

/-- Canonical `MetricSpace` instance on `ContinuousBranchPoint` ($\mathcal{C}$, `main.tex:244`). -/
noncomputable instance instMetricSpaceContinuousBranchPoint :
    MetricSpace ContinuousBranchPoint where
  dist := branchDist
  dist_self := branchDist_self
  dist_comm := branchDist_comm
  dist_triangle := branchDist_triangle
  eq_of_dist_eq_zero := eq_of_branchDist_eq_zero

theorem dist_eq (α β : ContinuousBranchPoint) : dist α β = α.branchDist β := rfl

end ContinuousBranchPoint

/-- Element of the finite-support branch space $\mathcal{D}$ (`main.tex:246`): a pair $(f, a)$
with $a \ge 0$ and $f : \mathbb{R} \to \mathbb{R}$ supported on a finite subset of $[0, a]$. -/
@[ext]
structure FiniteSupportBranchPoint where
  /-- Length parameter $a \ge 0$. -/
  len : ℝ
  /-- Proof that $0 \le \mathrm{len}$. -/
  len_nonneg : 0 ≤ len
  /-- Finitely supported branch function on $\mathbb{R}$. -/
  fn : ℝ → ℝ
  /-- Finiteness of the support $\{x \mid f(x) \ne 0\}$. -/
  finite_support : { x : ℝ | fn x ≠ 0 }.Finite
  /-- Support contained in $[0, a]$. -/
  fn_eq_zero_of_notMem : ∀ x : ℝ, x ∉ Set.Icc 0 len → fn x = 0

/-- Moment of separation for `FiniteSupportBranchPoint` (`main.tex:241, 246`). -/
noncomputable def FiniteSupportBranchPoint.sepMoment (α β : FiniteSupportBranchPoint) : ℝ :=
  sSup { s : ℝ | s ∈ Set.Icc 0 (min α.len β.len) ∧ ∀ x ∈ Set.Icc 0 s, α.fn x = β.fn x }

/-- Distance $d_{\mathcal{D}}(\alpha, \beta) = (a - c) + (b - c)$ (`main.tex:235, 246`). -/
noncomputable def FiniteSupportBranchPoint.branchDist (α β : FiniteSupportBranchPoint) : ℝ :=
  (α.len - α.sepMoment β) + (β.len - α.sepMoment β)

namespace FiniteSupportBranchPoint

private lemma sepMomentSet_bddAbove (α β : FiniteSupportBranchPoint) :
    BddAbove { s : ℝ | s ∈ Set.Icc 0 (min α.len β.len) ∧
      ∀ x ∈ Set.Icc 0 s, α.fn x = β.fn x } :=
  ⟨min α.len β.len, fun _ hs ↦ hs.1.2⟩

theorem sepMoment_nonneg (α β : FiniteSupportBranchPoint) : 0 ≤ α.sepMoment β := by
  dsimp [sepMoment]
  by_cases hne : { s : ℝ | s ∈ Set.Icc 0 (min α.len β.len) ∧
      ∀ x ∈ Set.Icc 0 s, α.fn x = β.fn x }.Nonempty
  · exact Real.sSup_nonneg fun _ hs ↦ hs.1.1
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

theorem sepMoment_le_min (α β : FiniteSupportBranchPoint) :
    α.sepMoment β ≤ min α.len β.len := by
  dsimp [sepMoment]
  by_cases hne : { s : ℝ | s ∈ Set.Icc 0 (min α.len β.len) ∧
      ∀ x ∈ Set.Icc 0 s, α.fn x = β.fn x }.Nonempty
  · exact csSup_le hne fun _ hs ↦ hs.1.2
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact le_min α.len_nonneg β.len_nonneg

theorem sepMoment_le_left (α β : FiniteSupportBranchPoint) : α.sepMoment β ≤ α.len :=
  (sepMoment_le_min α β).trans (min_le_left _ _)

theorem sepMoment_le_right (α β : FiniteSupportBranchPoint) : α.sepMoment β ≤ β.len :=
  (sepMoment_le_min α β).trans (min_le_right _ _)

theorem sepMoment_comm (α β : FiniteSupportBranchPoint) :
    α.sepMoment β = β.sepMoment α := by
  dsimp [sepMoment]
  congr 1
  ext s
  simp only [Set.mem_ofPred_eq, min_comm]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun x hx ↦ (h2 x hx).symm⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, fun x hx ↦ (h2 x hx).symm⟩⟩

theorem sepMoment_self (α : FiniteSupportBranchPoint) : α.sepMoment α = α.len := by
  refine le_antisymm (sepMoment_le_left α α) ?_
  refine le_csSup (sepMomentSet_bddAbove α α) ?_
  exact ⟨⟨α.len_nonneg, by simp⟩, fun _ _ ↦ rfl⟩

theorem eq_on_Ico_sepMoment (α β : FiniteSupportBranchPoint) {x : ℝ}
    (hx0 : 0 ≤ x) (hxc : x < α.sepMoment β) : α.fn x = β.fn x := by
  have hne : { s : ℝ | s ∈ Set.Icc 0 (min α.len β.len) ∧
      ∀ x ∈ Set.Icc 0 s, α.fn x = β.fn x }.Nonempty := by
    by_contra hemp
    have h0 : α.sepMoment β = 0 := by
      dsimp [sepMoment]; rw [Set.not_nonempty_iff_eq_empty.mp hemp, Real.sSup_empty]
    linarith
  obtain ⟨s, hs, hxs⟩ := exists_lt_of_lt_csSup hne hxc
  exact hs.2 x ⟨hx0, hxs.le⟩

theorem min_sepMoment_le (α β γ : FiniteSupportBranchPoint) :
    min (α.sepMoment β) (β.sepMoment γ) ≤ α.sepMoment γ := by
  set m := min (α.sepMoment β) (β.sepMoment γ)
  rcases le_or_gt m 0 with hm0 | hm_pos
  · exact hm0.trans (sepMoment_nonneg α γ)
  · by_contra hlt
    push Not at hlt
    let s := (α.sepMoment γ + m) / 2
    have hs0 : 0 ≤ s := by
      dsimp [s]
      have hnn := sepMoment_nonneg α γ
      linarith
    have hsm : s < m := by dsimp [s]; linarith
    have hs_ag : s ≤ α.sepMoment γ := by
      refine le_csSup (sepMomentSet_bddAbove α γ) ?_
      refine ⟨⟨hs0, hsm.le.trans (le_min
        ((min_le_left _ _).trans (sepMoment_le_left α β))
        ((min_le_right _ _).trans (sepMoment_le_right β γ)))⟩, ?_⟩
      intro x hx
      have hx_ab : x < α.sepMoment β :=
        hx.2.trans_lt (hsm.trans_le (min_le_left _ _))
      have hx_bc : x < β.sepMoment γ :=
        hx.2.trans_lt (hsm.trans_le (min_le_right _ _))
      exact (eq_on_Ico_sepMoment α β hx.1 hx_ab).trans (eq_on_Ico_sepMoment β γ hx.1 hx_bc)
    dsimp [s] at hs_ag
    linarith

theorem branchDist_nonneg (α β : FiniteSupportBranchPoint) : 0 ≤ α.branchDist β := by
  dsimp [branchDist]
  have h1 := sepMoment_le_left α β
  have h2 := sepMoment_le_right α β
  linarith

theorem branchDist_self (α : FiniteSupportBranchPoint) : α.branchDist α = 0 := by
  simp [branchDist, sepMoment_self]

theorem branchDist_comm (α β : FiniteSupportBranchPoint) :
    α.branchDist β = β.branchDist α := by
  dsimp [branchDist]
  rw [sepMoment_comm α β]
  ring

theorem branchDist_triangle (α β γ : FiniteSupportBranchPoint) :
    α.branchDist γ ≤ α.branchDist β + β.branchDist γ := by
  dsimp [branchDist]
  have hmin := min_sepMoment_le α β γ
  have h1 := sepMoment_le_right α β
  have h2 := sepMoment_le_left β γ
  rcases le_total (α.sepMoment β) (β.sepMoment γ) with hle | hle
  · rw [min_eq_left hle] at hmin
    linarith
  · rw [min_eq_right hle] at hmin
    linarith

/-- Canonical `PseudoMetricSpace` instance on `FiniteSupportBranchPoint` ($\mathcal{D}$,
`main.tex:246`). -/
noncomputable instance instPseudoMetricSpaceFiniteSupportBranchPoint :
    PseudoMetricSpace FiniteSupportBranchPoint where
  dist := branchDist
  dist_self := branchDist_self
  dist_comm := branchDist_comm
  dist_triangle := branchDist_triangle

theorem dist_eq (α β : FiniteSupportBranchPoint) : dist α β = α.branchDist β := rfl

end FiniteSupportBranchPoint

/-- Metric separation quotient of `FiniteSupportBranchPoint` ($\mathcal{D}$, `main.tex:246`),
carrying the canonical `SeparationQuotient` `MetricSpace` instance. -/
abbrev FiniteSupportBranchSpace : Type := SeparationQuotient FiniteSupportBranchPoint

/-- Counterexample showing that formulas `(1.2)–(1.3)` on raw `FiniteSupportBranchPoint`
(`main.tex:246`) define only a `PseudoMetricSpace` and not a definite metric without separating
right-endpoint / $x = 0$ discrepancies or taking `FiniteSupportBranchSpace`: `len = 1` elements
differing only at `x = 1` are distinct yet have `branchDist = 0`. -/
theorem finiteSupportBranchPoint_branchDist_eq_zero_ne :
    ∃ α β : FiniteSupportBranchPoint, α ≠ β ∧ α.branchDist β = 0 := by
  let α : FiniteSupportBranchPoint :=
    { len := 1
      len_nonneg := zero_le_one
      fn := fun x ↦ if x = 1 then 1 else 0
      finite_support := by
        refine (Set.finite_singleton 1).subset ?_
        intro x hx
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at hx ⊢
        by_contra hne
        simp [hne] at hx
      fn_eq_zero_of_notMem := fun x hx ↦ by
        have hne : x ≠ 1 := fun h1 ↦ hx (h1.symm ▸ ⟨zero_le_one, le_rfl⟩)
        simp [hne] }
  let β : FiniteSupportBranchPoint :=
    { len := 1
      len_nonneg := zero_le_one
      fn := fun _ ↦ 0
      finite_support := by simp
      fn_eq_zero_of_notMem := fun _ _ ↦ rfl }
  refine ⟨α, β, ?_, ?_⟩
  · intro h
    have h1 := congrArg (fun p : FiniteSupportBranchPoint ↦ p.fn 1) h
    simp [α, β] at h1
  · have hsep : α.sepMoment β = 1 := by
      refine le_antisymm ?_ ?_
      · exact (FiniteSupportBranchPoint.sepMoment_le_left α β)
      · by_contra hlt
        push Not at hlt
        let s := (max 0 (α.sepMoment β) + 1) / 2
        have hs_nn : 0 ≤ s := by
          dsimp [s]
          have := FiniteSupportBranchPoint.sepMoment_nonneg α β
          linarith [le_max_left 0 (α.sepMoment β)]
        have hs_lt : s < 1 := by
          dsimp [s]
          linarith [max_lt zero_lt_one hlt]
        have hs_le_sep : s ≤ α.sepMoment β := by
          refine le_csSup (FiniteSupportBranchPoint.sepMomentSet_bddAbove α β) ?_
          refine ⟨⟨hs_nn, by simpa [α, β] using hs_lt.le⟩, fun x hx ↦ ?_⟩
          have hx1 : x ≠ 1 := (hx.2.trans_lt hs_lt).ne
          simp [α, β, hx1]
        have hlt_s : α.sepMoment β < s := by
          dsimp [s]
          linarith [le_max_right 0 (α.sepMoment β)]
        linarith
    simp [FiniteSupportBranchPoint.branchDist, α, β, hsep]

end Papers.arxiv_2604_13089

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renan J.S. Isneri, Piero Montecchiari,
   "Prescribed–energy connecting orbits for quasilinear conservative systems", arXiv:2606.22031,
   https://arxiv.org/abs/2606.22031, DOI: https://doi.org/10.1016/j.jde.2026.114667. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_22031.GlobalOrbits

/-!
# Double-Well Potential Systems

Double-well potential hypotheses `(V₁)–(V₂)` (`IsDoubleWellPotential`), well-separation
threshold `c*` (`doubleWellThreshold`), strict positivity and asymptotic bound `c* ∈ (0, ν₀]`,
sublevel separation `(V_c)` and bounded minimization `(J_c)` for
`c ∈ [0, c*)`, minimal `c`-connection existence, entire and regular-value brake-orbit weak
solutions, and
positive/negative witnesses for Section 4.1 of
`Piero-Renan_2026_.tex`.

## Main declarations

* `Papers.arxiv_2606_22031.IsDoubleWellPotential`,
  `Papers.arxiv_2606_22031.exists_pos_le_of_isDoubleWellPotential`:
  double-well potential hypotheses `(V₁)–(V₂)`.
* `Papers.arxiv_2606_22031.doubleWellThreshold`,
  `Papers.arxiv_2606_22031.doubleWellThreshold_pos`,
  `Papers.arxiv_2606_22031.doubleWellThreshold_le_liminf`:
  threshold `c* ∈ (0, ν₀]`.
* `Papers.arxiv_2606_22031.isSublevelSeparated_doubleWell_of_lt`,
  `Papers.arxiv_2606_22031.isCompact_doubleWell_left`,
  `Papers.arxiv_2606_22031.isCompact_doubleWell_right`,
  `Papers.arxiv_2606_22031.doubleWell_sublevel_zero`,
  `Papers.arxiv_2606_22031.hasBoundedMinimization_doubleWell_of_lt`.
* `Papers.arxiv_2606_22031.exists_doubleWell_minimalCConnection_bounded`,
  `Papers.arxiv_2606_22031.exists_doubleWell_minimalCConnection`,
  `Papers.arxiv_2606_22031.exists_doubleWell_minimalCConnection_zero`,
  `Papers.arxiv_2606_22031.exists_doubleWell_entire_connectingOrbit`,
  `Papers.arxiv_2606_22031.exists_doubleWell_brakeOrbit_of_regularValue`.
* `Papers.arxiv_2606_22031.isDoubleWellPotential_quartic_witness`,
  `Papers.arxiv_2606_22031.doubleWell_quartic_minimalCConnection_witness`,
  `Papers.arxiv_2606_22031.doubleWell_quartic_entire_and_brake_witness`,
  `Papers.arxiv_2606_22031.not_isDoubleWellPotential_singleWell`: witnesses.

## Source correspondence

* `(V_1)`, `(V_2)`, `\label{p:doublewell-connection}`:
  Section 4.1.

## Formalization Notes

None.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set Topology TopologicalSpace
open scoped ENNReal

namespace Papers.arxiv_2606_22031

/-! ### Section 4.1a: Double-well hypotheses `(V₁)–(V₂)` and threshold `c*` -/

section DoubleWellPotential

/-- Double-well potential hypotheses `(V₁)–(V₂)`: `V` vanishes at distinct wells `aMinus ≠ aPlus`,
is strictly positive elsewhere, and has strictly positive `EReal` lower limit along
`cocompact E`. -/
def IsDoubleWellPotential {E : Type*} [NormedAddCommGroup E] (V : E → ℝ)
    (aMinus aPlus : E) : Prop :=
  aMinus ≠ aPlus ∧ V aMinus = 0 ∧ V aPlus = 0 ∧
    (∀ x, x ≠ aMinus → x ≠ aPlus → 0 < V x) ∧
    0 < liminf (fun x : E ↦ (V x : EReal)) (cocompact E)

theorem isDoubleWellPotential_def {E : Type*} [NormedAddCommGroup E] (V : E → ℝ)
    (aMinus aPlus : E) :
    IsDoubleWellPotential V aMinus aPlus =
      (aMinus ≠ aPlus ∧ V aMinus = 0 ∧ V aPlus = 0 ∧
        (∀ x, x ≠ aMinus → x ≠ aPlus → 0 < V x) ∧
        0 < liminf (fun x : E ↦ (V x : EReal)) (cocompact E)) :=
  rfl

@[simp, grind =]
theorem isDoubleWellPotential_iff {E : Type*} [NormedAddCommGroup E] {V : E → ℝ}
    {aMinus aPlus : E} :
    IsDoubleWellPotential V aMinus aPlus ↔
      aMinus ≠ aPlus ∧ V aMinus = 0 ∧ V aPlus = 0 ∧
        (∀ x, x ≠ aMinus → x ≠ aPlus → 0 < V x) ∧
        0 < liminf (fun x : E ↦ (V x : EReal)) (cocompact E) :=
  Iff.rfl

namespace IsDoubleWellPotential

variable {E : Type*} [NormedAddCommGroup E] {V : E → ℝ} {aMinus aPlus : E}

theorem ne (h : IsDoubleWellPotential V aMinus aPlus) : aMinus ≠ aPlus := h.1

theorem left_eq_zero (h : IsDoubleWellPotential V aMinus aPlus) : V aMinus = 0 := h.2.1

theorem right_eq_zero (h : IsDoubleWellPotential V aMinus aPlus) : V aPlus = 0 := h.2.2.1

theorem pos_of_ne (h : IsDoubleWellPotential V aMinus aPlus) {x : E}
    (hm : x ≠ aMinus) (hp : x ≠ aPlus) : 0 < V x :=
  h.2.2.2.1 x hm hp

theorem liminf_pos (h : IsDoubleWellPotential V aMinus aPlus) :
    0 < liminf (fun x : E ↦ (V x : EReal)) (cocompact E) :=
  h.2.2.2.2

/-- Symmetry of `IsDoubleWellPotential` under exchanging the two wells. -/
theorem symm (h : IsDoubleWellPotential V aMinus aPlus) :
    IsDoubleWellPotential V aPlus aMinus :=
  ⟨h.ne.symm, h.right_eq_zero, h.left_eq_zero, fun _ hx1 hx2 ↦ h.pos_of_ne hx2 hx1, h.liminf_pos⟩

/-- Every double-well potential is everywhere nonnegative. -/
theorem nonneg (h : IsDoubleWellPotential V aMinus aPlus) (x : E) : 0 ≤ V x := by
  by_cases hm : x = aMinus
  · simp [hm, h.left_eq_zero]
  by_cases hp : x = aPlus
  · simp [hp, h.right_eq_zero]
  exact (h.pos_of_ne hm hp).le

theorem eq_zero_iff (h : IsDoubleWellPotential V aMinus aPlus) {x : E} :
    V x = 0 ↔ x = aMinus ∨ x = aPlus := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · by_contra hne; push Not at hne
    exact (h.pos_of_ne hne.1 hne.2).ne' hx
  · rintro (rfl | rfl)
    · exact h.left_eq_zero
    · exact h.right_eq_zero

/-- Zero sublevel set of a double-well potential equals `{aMinus, aPlus}`. -/
theorem sublevel_zero (h : IsDoubleWellPotential V aMinus aPlus) :
    sublevel V 0 = {aMinus, aPlus} := by
  ext x
  rw [mem_sublevel_iff, mem_insert_iff, mem_singleton_iff, ← h.eq_zero_iff]
  exact ⟨fun hx ↦ le_antisymm hx (h.nonneg x), fun hx ↦ hx.le⟩

end IsDoubleWellPotential

private lemma exists_add_pos_eventually_le_of_lt_liminf {E : Type*} [TopologicalSpace E]
    {V : E → ℝ} {c : ℝ}
    (hc : (c : EReal) < liminf (fun x : E ↦ (V x : EReal)) (cocompact E)) :
    ∃ μ > 0, ∀ᶠ x in cocompact E, c + μ ≤ V x := by
  obtain ⟨μ, hμ, hμ_lt⟩ :
      ∃ μ > 0, ((c + μ : ℝ) : EReal) < liminf (fun x : E ↦ (V x : EReal)) (cocompact E) := by
    cases hL : liminf (fun x : E ↦ (V x : EReal)) (cocompact E) using EReal.rec with
    | bot =>
      rw [hL] at hc
      exact absurd hc not_lt_bot
    | coe L =>
      rw [hL, EReal.coe_lt_coe_iff] at hc
      exact ⟨(L - c) / 2, by linarith, EReal.coe_lt_coe_iff.2 (by linarith)⟩
    | top => exact ⟨1, zero_lt_one, EReal.coe_lt_top _⟩
  refine ⟨μ, hμ, ?_⟩
  filter_upwards [eventually_lt_of_lt_liminf hμ_lt] with x hx
  exact (EReal.coe_lt_coe_iff.1 hx).le

/-- Asymptotic positivity along `cocompact E` extracted from `IsDoubleWellPotential`. -/
theorem exists_pos_le_of_isDoubleWellPotential {E : Type*} [NormedAddCommGroup E]
    {V : E → ℝ} {aMinus aPlus : E} (hdw : IsDoubleWellPotential V aMinus aPlus) :
    ∃ ν > 0, ∀ᶠ x in cocompact E, ν ≤ V x := by
  obtain ⟨ν, hν, hev⟩ := exists_add_pos_eventually_le_of_lt_liminf
    (by rw [EReal.coe_zero]; exact hdw.liminf_pos)
  exact ⟨ν, hν, by simpa only [zero_add] using hev⟩

private lemma exists_add_pos_norm_ge_le_of_lt_liminf {E : Type*} [NormedAddCommGroup E]
    {V : E → ℝ} {c : ℝ}
    (hc : (c : EReal) < liminf (fun x : E ↦ (V x : EReal)) (cocompact E)) :
    ∃ μ > 0, ∃ R > 0, ∀ x : E, R ≤ ‖x‖ → c + μ ≤ V x := by
  obtain ⟨μ, hμ, hev⟩ := exists_add_pos_eventually_le_of_lt_liminf hc
  obtain ⟨K, hK_compact, hK_sub⟩ := Filter.hasBasis_cocompact.eventually_iff.1 hev
  obtain ⟨R₀, hR₀⟩ := hK_compact.isBounded.subset_closedBall (0 : E)
  refine ⟨μ, hμ, max R₀ 0 + 1, by positivity, fun x hx ↦ hK_sub fun hxK ↦ ?_⟩
  have hxb := Metric.mem_closedBall.1 (hR₀ hxK)
  rw [dist_zero_right] at hxb
  linarith [le_max_left R₀ 0]

/-- Uniform positivity outside a ball of radius `R > 0` extracted from `IsDoubleWellPotential`. -/
theorem exists_pos_norm_ge_le_of_isDoubleWellPotential {E : Type*} [NormedAddCommGroup E]
    {V : E → ℝ} {aMinus aPlus : E} (hdw : IsDoubleWellPotential V aMinus aPlus) :
    ∃ ν > 0, ∃ R > 0, ∀ x : E, R ≤ ‖x‖ → ν ≤ V x := by
  obtain ⟨ν, hν, R, hR, hge⟩ := exists_add_pos_norm_ge_le_of_lt_liminf
    (by rw [EReal.coe_zero]; exact hdw.liminf_pos)
  exact ⟨ν, hν, R, hR, fun x hx ↦ by simpa only [zero_add] using hge x hx⟩

/-- Double-well separation threshold `c* = inf {V x | x ∉ B_{r̄}(aMinus) ∪ B_{r̄}(aPlus)}`
with `r̄ = dist aMinus aPlus / 2`. -/
def doubleWellThreshold {E : Type*} [NormedAddCommGroup E] (V : E → ℝ)
    (aMinus aPlus : E) : ℝ :=
  sInf (V '' (Metric.ball aMinus (dist aMinus aPlus / 2) ∪
    Metric.ball aPlus (dist aMinus aPlus / 2))ᶜ)

theorem doubleWellThreshold_def {E : Type*} [NormedAddCommGroup E] (V : E → ℝ)
    (aMinus aPlus : E) :
    doubleWellThreshold V aMinus aPlus =
      sInf (V '' (Metric.ball aMinus (dist aMinus aPlus / 2) ∪
        Metric.ball aPlus (dist aMinus aPlus / 2))ᶜ) :=
  rfl

/-- Symmetry of `doubleWellThreshold` under exchanging the two wells. -/
theorem doubleWellThreshold_symm {E : Type*} [NormedAddCommGroup E] (V : E → ℝ)
    (aMinus aPlus : E) :
    doubleWellThreshold V aPlus aMinus = doubleWellThreshold V aMinus aPlus := by
  rw [doubleWellThreshold_def, doubleWellThreshold_def, dist_comm, union_comm]

/-- Nonnegativity of `doubleWellThreshold` for any double-well potential. -/
theorem doubleWellThreshold_nonneg {E : Type*} [NormedAddCommGroup E] {V : E → ℝ}
    {aMinus aPlus : E} (hdw : IsDoubleWellPotential V aMinus aPlus) :
    0 ≤ doubleWellThreshold V aMinus aPlus := by
  rw [doubleWellThreshold_def]
  exact Real.sInf_nonneg fun _ ⟨x, _, hx⟩ ↦ hx ▸ hdw.nonneg x

/-- Any point outside the union of the two half-distance balls satisfies `c* ≤ V x`. -/
theorem doubleWellThreshold_le {E : Type*} [NormedAddCommGroup E] {V : E → ℝ}
    {aMinus aPlus : E} (hdw : IsDoubleWellPotential V aMinus aPlus) {x : E}
    (hx : x ∈ (Metric.ball aMinus (dist aMinus aPlus / 2) ∪
      Metric.ball aPlus (dist aMinus aPlus / 2))ᶜ) :
    doubleWellThreshold V aMinus aPlus ≤ V x := by
  rw [doubleWellThreshold_def]
  exact csInf_le ⟨0, fun _ ⟨y, _, hy⟩ ↦ hy ▸ hdw.nonneg y⟩ ⟨x, hx, rfl⟩

/-- Strict positivity of the double-well threshold: `0 < c*`. -/
theorem doubleWellThreshold_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : E → ℝ} (hV : Continuous V) {aMinus aPlus : E}
    (hdw : IsDoubleWellPotential V aMinus aPlus) :
    0 < doubleWellThreshold V aMinus aPlus := by
  let r := dist aMinus aPlus / 2
  let S : Set E := (Metric.ball aMinus r ∪ Metric.ball aPlus r)ᶜ
  have hd : 0 < dist aMinus aPlus := dist_pos.2 hdw.ne
  have hr : 0 < r := div_pos hd zero_lt_two
  have hS_ne : S.Nonempty := by
    let x₀ : E := (2 : ℝ) • aPlus - aMinus
    refine ⟨x₀, fun hmem ↦ ?_⟩
    rcases hmem with hm | hp
    · rw [Metric.mem_ball, dist_eq_norm] at hm
      have hx : x₀ - aMinus = (2 : ℝ) • (aPlus - aMinus) := by dsimp [x₀]; module
      rw [hx, norm_smul, Real.norm_of_nonneg zero_le_two, ← dist_eq_norm, dist_comm] at hm
      dsimp [r] at hm
      linarith
    · rw [Metric.mem_ball, dist_eq_norm] at hp
      have hx : x₀ - aPlus = aPlus - aMinus := by dsimp [x₀]; module
      rw [hx, ← dist_eq_norm, dist_comm] at hp
      dsimp [r] at hp
      linarith
  obtain ⟨ν, hν, hev⟩ := exists_pos_le_of_isDoubleWellPotential hdw
  obtain ⟨K, hK_compact, hK_sub⟩ := Filter.hasBasis_cocompact.eventually_iff.1 hev
  have hS_closed : IsClosed S := (Metric.isOpen_ball.union Metric.isOpen_ball).isClosed_compl
  have hKS_compact : IsCompact (K ∩ S) := hK_compact.inter_right hS_closed
  rcases (K ∩ S).eq_empty_or_nonempty with hemp | hKS_ne
  · refine lt_of_lt_of_le hν ?_
    rw [doubleWellThreshold_def]
    refine le_csInf (hS_ne.image V) ?_
    rintro _ ⟨x, hxS, rfl⟩
    refine hK_sub fun hxK ↦ ?_
    have hmem : x ∈ (∅ : Set E) := hemp ▸ ⟨hxK, hxS⟩
    exact hmem
  · obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := hKS_compact.exists_isMinOn hKS_ne hV.continuousOn
    have hx₀_neM : x₀ ≠ aMinus := fun h ↦ by
      subst h
      exact hx₀_mem.2 (Or.inl (Metric.mem_ball_self hr))
    have hx₀_neP : x₀ ≠ aPlus := fun h ↦ by
      subst h
      exact hx₀_mem.2 (Or.inr (Metric.mem_ball_self hr))
    have hVx₀ : 0 < V x₀ := hdw.pos_of_ne hx₀_neM hx₀_neP
    refine lt_of_lt_of_le (lt_min hν hVx₀) ?_
    rw [doubleWellThreshold_def]
    refine le_csInf (hS_ne.image V) ?_
    rintro _ ⟨x, hxS, rfl⟩
    by_cases hxK : x ∈ K
    · exact (min_le_right _ _).trans (isMinOn_iff.1 hx₀_min x ⟨hxK, hxS⟩)
    · exact (min_le_left _ _).trans (hK_sub hxK)

/-- Upper bound `c* ≤ liminf_{x → ∞} V(x)`. -/
theorem doubleWellThreshold_le_liminf {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {V : E → ℝ} {aMinus aPlus : E} (hdw : IsDoubleWellPotential V aMinus aPlus) :
    (doubleWellThreshold V aMinus aPlus : EReal) ≤
      liminf (fun x : E ↦ (V x : EReal)) (cocompact E) := by
  let r := dist aMinus aPlus / 2
  let K : Set E := Metric.closedBall aMinus r ∪ Metric.closedBall aPlus r
  let S : Set E := (Metric.ball aMinus r ∪ Metric.ball aPlus r)ᶜ
  have hK_compact : IsCompact K := (isCompact_closedBall _ _).union (isCompact_closedBall _ _)
  have hKS : Kᶜ ⊆ S := by
    intro x hx hmem
    apply hx
    rcases hmem with hm | hp
    · exact Or.inl (Metric.ball_subset_closedBall hm)
    · exact Or.inr (Metric.ball_subset_closedBall hp)
  have hS_mem : S ∈ cocompact E := mem_of_superset hK_compact.compl_mem_cocompact hKS
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [hS_mem] with x hx
  exact EReal.coe_le_coe_iff.2 (doubleWellThreshold_le hdw hx)

end DoubleWellPotential

/-! ### Section 4.1b: Sublevel separation and bounded minimization -/

section SublevelAndCoercivity

private lemma disjoint_ball_half_dist {E : Type*} [PseudoMetricSpace E] (aMinus aPlus : E) :
    Disjoint (Metric.ball aMinus (dist aMinus aPlus / 2))
      (Metric.ball aPlus (dist aMinus aPlus / 2)) := by
  refine disjoint_left.2 fun x hxM hxP ↦ ?_
  rw [Metric.mem_ball] at hxM hxP
  have htri := dist_triangle aMinus x aPlus
  rw [dist_comm aMinus x] at htri
  linarith

private lemma doubleWell_sublevel_subset_balls {E : Type*} [NormedAddCommGroup E]
    {V : E → ℝ} {aMinus aPlus : E} (hdw : IsDoubleWellPotential V aMinus aPlus) {c : ℝ}
    (hc : c < doubleWellThreshold V aMinus aPlus) :
    sublevel V c ⊆ Metric.ball aMinus (dist aMinus aPlus / 2) ∪
      Metric.ball aPlus (dist aMinus aPlus / 2) := by
  intro x hx
  by_contra hnot
  have hle := doubleWellThreshold_le hdw hnot
  rw [mem_sublevel_iff] at hx
  linarith

/-- Left sublevel component `V_c ∩ B_{r̄}(aMinus)` is compact for `c < c*` (`\label{l31}`(a)). -/
theorem isCompact_doubleWell_left {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {V : E → ℝ} (hV : Continuous V) {aMinus aPlus : E}
    (hdw : IsDoubleWellPotential V aMinus aPlus) {c : ℝ}
    (hc : c < doubleWellThreshold V aMinus aPlus) :
    IsCompact (sublevel V c ∩ Metric.ball aMinus (dist aMinus aPlus / 2)) := by
  let r := dist aMinus aPlus / 2
  have heq : sublevel V c ∩ Metric.ball aMinus r = sublevel V c ∩ (Metric.ball aPlus r)ᶜ := by
    ext x
    refine ⟨fun ⟨hxV, hxM⟩ ↦ ⟨hxV, (disjoint_ball_half_dist aMinus aPlus).notMem_of_mem_left hxM⟩,
      fun ⟨hxV, hxP⟩ ↦ ⟨hxV, ?_⟩⟩
    exact (doubleWell_sublevel_subset_balls hdw hc hxV).resolve_right hxP
  have hclosed : IsClosed (sublevel V c ∩ Metric.ball aMinus r) := by
    rw [heq]
    exact (isClosed_sublevel hV c).inter Metric.isOpen_ball.isClosed_compl
  exact (isCompact_closedBall aMinus r).of_isClosed_subset hclosed
    (inter_subset_right.trans Metric.ball_subset_closedBall)

/-- Right sublevel component `V_c ∩ B_{r̄}(aPlus)` is compact for `c < c*` (`\label{l31}`(a)). -/
theorem isCompact_doubleWell_right {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {V : E → ℝ} (hV : Continuous V) {aMinus aPlus : E}
    (hdw : IsDoubleWellPotential V aMinus aPlus) {c : ℝ}
    (hc : c < doubleWellThreshold V aMinus aPlus) :
    IsCompact (sublevel V c ∩ Metric.ball aPlus (dist aMinus aPlus / 2)) := by
  have hc' : c < doubleWellThreshold V aPlus aMinus := by rwa [doubleWellThreshold_symm]
  simpa only [dist_comm aPlus aMinus] using isCompact_doubleWell_left hV hdw.symm hc'

/-- Well-separation condition `(V_c)` holds for every `c ∈ [0, c*)` (`\label{l31}`(a)). -/
theorem isSublevelSeparated_doubleWell_of_lt {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {V : E → ℝ} (hV : Continuous V) {aMinus aPlus : E}
    (hdw : IsDoubleWellPotential V aMinus aPlus) {c : ℝ}
    (hc : c ∈ Ico 0 (doubleWellThreshold V aMinus aPlus)) :
    IsSublevelSeparated V c (sublevel V c ∩ Metric.ball aMinus (dist aMinus aPlus / 2))
      (sublevel V c ∩ Metric.ball aPlus (dist aMinus aPlus / 2)) := by
  let r := dist aMinus aPlus / 2
  let VcMinus := sublevel V c ∩ Metric.ball aMinus r
  let VcPlus := sublevel V c ∩ Metric.ball aPlus r
  have hr : 0 < r := div_pos (dist_pos.2 hdw.ne) zero_lt_two
  have hc_lt : c < doubleWellThreshold V aMinus aPlus := hc.2
  have hcompM : IsCompact VcMinus := isCompact_doubleWell_left hV hdw hc_lt
  have hcompP : IsCompact VcPlus := isCompact_doubleWell_right hV hdw hc_lt
  have hclosedM : IsClosed VcMinus := hcompM.isClosed
  have hclosedP : IsClosed VcPlus := hcompP.isClosed
  have hneM : VcMinus.Nonempty := ⟨aMinus, by
    rw [mem_inter_iff, mem_sublevel_iff, hdw.left_eq_zero]
    exact ⟨hc.1, Metric.mem_ball_self hr⟩⟩
  have hneP : VcPlus.Nonempty := ⟨aPlus, by
    rw [mem_inter_iff, mem_sublevel_iff, hdw.right_eq_zero]
    exact ⟨hc.1, Metric.mem_ball_self hr⟩⟩
  have hunion : VcMinus ∪ VcPlus = sublevel V c := by
    rw [← inter_union_distrib_left,
      inter_eq_left.2 (doubleWell_sublevel_subset_balls hdw hc_lt)]
  have hdisj : Disjoint VcMinus VcPlus :=
    (disjoint_ball_half_dist aMinus aPlus).mono inter_subset_right inter_subset_right
  have hdist_pos : 0 < setDist VcMinus VcPlus := by
    obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := hcompM.exists_isMinOn hneM
      (Metric.continuous_infDist_pt VcPlus).continuousOn
    have hx₀_notP : x₀ ∉ VcPlus := hdisj.notMem_of_mem_left hx₀_mem
    have hinf_pos : 0 < Metric.infDist x₀ VcPlus :=
      (hclosedP.notMem_iff_infDist_pos hneP).1 hx₀_notP
    refine lt_of_lt_of_le hinf_pos ((le_setDist_iff hneM hneP).2 fun x hx y hy ↦ ?_)
    exact (isMinOn_iff.1 hx₀_min x hx).trans (Metric.infDist_le_dist_of_mem hy)
  exact isSublevelSeparated_iff.2 ⟨hclosedM, hclosedP, hneM, hneP, hunion, hdist_pos⟩

/-- At level `c = 0`, the separated double-well components collapse to `{aMinus}` and `{aPlus}`
(`\label{l31}`(a)). -/
theorem doubleWell_sublevel_zero {E : Type*} [NormedAddCommGroup E]
    {V : E → ℝ} {aMinus aPlus : E} (hdw : IsDoubleWellPotential V aMinus aPlus) :
    sublevel V 0 ∩ Metric.ball aMinus (dist aMinus aPlus / 2) = {aMinus} ∧
      sublevel V 0 ∩ Metric.ball aPlus (dist aMinus aPlus / 2) = {aPlus} := by
  have hr : 0 < dist aMinus aPlus / 2 := div_pos (dist_pos.2 hdw.ne) zero_lt_two
  refine ⟨?_, ?_⟩
  · ext x
    rw [mem_inter_iff, mem_sublevel_iff, mem_singleton_iff]
    refine ⟨fun ⟨hx0, hxB⟩ ↦ ?_, ?_⟩
    · rcases hdw.eq_zero_iff.1 (le_antisymm hx0 (hdw.nonneg x)) with rfl | rfl
      · rfl
      · rw [Metric.mem_ball, dist_comm] at hxB
        linarith
    · rintro rfl
      exact ⟨hdw.left_eq_zero.le, Metric.mem_ball_self hr⟩
  · ext x
    rw [mem_inter_iff, mem_sublevel_iff, mem_singleton_iff]
    refine ⟨fun ⟨hx0, hxB⟩ ↦ ?_, ?_⟩
    · rcases hdw.eq_zero_iff.1 (le_antisymm hx0 (hdw.nonneg x)) with rfl | rfl
      · rw [Metric.mem_ball] at hxB
        linarith
      · rfl
    · rintro rfl
      exact ⟨hdw.right_eq_zero.le, Metric.mem_ball_self hr⟩

private lemma tendsto_actionCoercivityFunc_atTop {ϕ : ℝ → ℝ} {ℓ m : ℝ}
    (hϕ : IsQuasilinearProfile ϕ ℓ m) :
    Tendsto (actionCoercivityFunc ϕ ℓ m) atTop atTop := by
  have hΦ := hϕ.isNFunction.tendsto_atTop
  have h1 : Tendsto (fun s ↦ nFunctionOfDensity ϕ s ^ (1 / ℓ)) atTop atTop :=
    (tendsto_rpow_atTop (one_div_pos.2 hϕ.left_pos)).comp hΦ
  have h2 : Tendsto (fun s ↦ nFunctionOfDensity ϕ s ^ (1 / m)) atTop atTop :=
    (tendsto_rpow_atTop (one_div_pos.2 hϕ.right_pos)).comp hΦ
  rw [Filter.tendsto_atTop]
  intro B
  filter_upwards [Filter.tendsto_atTop.1 h1 B, Filter.tendsto_atTop.1 h2 B] with s hs1 hs2
  rw [actionCoercivityFunc_def]
  exact le_min hs1 hs2

/-- Coercivity `(J_c)` holds for every `c ∈ [0, c*)` (`\label{l31}`(b)). -/
theorem hasBoundedMinimization_doubleWell_of_lt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] {ϕ : ℝ → ℝ} {ℓ m : ℝ}
    (hϕ : IsQuasilinearProfile ϕ ℓ m) {V : E → ℝ} (hV : Continuous V) {aMinus aPlus : E}
    (hdw : IsDoubleWellPotential V aMinus aPlus) {c : ℝ}
    (hc : c ∈ Ico 0 (doubleWellThreshold V aMinus aPlus)) :
    ∃ R > 0, HasBoundedMinimization (actionFun ϕ V c)
      (admissibleSet ϕ V c (sublevel V c ∩ Metric.ball aMinus (dist aMinus aPlus / 2))
        (sublevel V c ∩ Metric.ball aPlus (dist aMinus aPlus / 2))) R := by
  let VcMinus := sublevel V c ∩ Metric.ball aMinus (dist aMinus aPlus / 2)
  let VcPlus := sublevel V c ∩ Metric.ball aPlus (dist aMinus aPlus / 2)
  have hsep : IsSublevelSeparated V c VcMinus VcPlus :=
    isSublevelSeparated_doubleWell_of_lt hV hdw hc
  have hmc_lt : minAction ϕ V c VcMinus VcPlus < ⊤ := minAction_lt_top hϕ hV hsep
  let S₀ : ℝ≥0∞ := minAction ϕ V c VcMinus VcPlus + 1
  have hS₀_lt : S₀ < ⊤ := ENNReal.add_lt_top.2 ⟨hmc_lt, ENNReal.one_lt_top⟩
  let M : ℝ := S₀.toReal
  have hM_eq : ENNReal.ofReal M = S₀ := ENNReal.ofReal_toReal hS₀_lt.ne
  have hc_lim : (c : EReal) < liminf (fun x : E ↦ (V x : EReal)) (cocompact E) :=
    lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 hc.2) (doubleWellThreshold_le_liminf hdw)
  obtain ⟨μ, hμ, R₀, hR₀, hV_ge⟩ := exists_add_pos_norm_ge_le_of_lt_liminf hc_lim
  let R₁ : ℝ := R₀ + 1
  have hR₁ : 0 < R₁ := by linarith
  have hcoeff : 0 < actionCoercivityCoeff ℓ m μ := actionCoercivityCoeff_pos hμ
  have htend : Tendsto (fun d ↦ actionCoercivityCoeff ℓ m μ * actionCoercivityFunc ϕ ℓ m d)
      atTop atTop :=
    (tendsto_actionCoercivityFunc_atTop hϕ).const_mul_atTop hcoeff
  obtain ⟨D₀, hD₀⟩ := eventually_atTop.1 (Filter.tendsto_atTop.1 htend (M + 1))
  let D : ℝ := max D₀ 1
  have hD : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_right D₀ 1)
  have hMD : M < actionCoercivityCoeff ℓ m μ * actionCoercivityFunc ϕ ℓ m D :=
    lt_of_lt_of_le (lt_add_one M) (hD₀ D (le_max_left D₀ 1))
  let R : ℝ := R₁ + D
  have hR : 0 < R := add_pos hR₁ hD
  have hbd_of_le : ∀ q ∈ admissibleSet ϕ V c VcMinus VcPlus,
      actionFun ϕ V c q ≤ S₀ → ∀ t : ℝ, ‖q t‖ ≤ R := fun q hq hq_act t₀ ↦ by
    by_contra hgt; push Not at hgt
    have hfreq := (mem_admissibleSet_iff_frequently.1 hq).2.1 1 zero_lt_one
    obtain ⟨s₁, hs₁_le, hs₁_dist⟩ := frequently_atBot.1 hfreq t₀
    obtain ⟨y, hyM, hy_dist⟩ := (Metric.infDist_lt_iff hsep.nonempty_left).1 hs₁_dist
    have hy_norm : ‖y‖ < R₀ := by
      by_contra hge; push Not at hge
      have hyc : V y ≤ c := (mem_sublevel_iff.1 (hsep.subset_sublevel_left hyM))
      linarith [hV_ge y hge]
    have hs₁_norm : ‖q s₁‖ < R₁ := by
      have htri : ‖q s₁‖ ≤ ‖y‖ + dist (q s₁) y := by
        calc ‖q s₁‖ = ‖(q s₁ - y) + y‖ := by congr 1; abel
          _ ≤ ‖q s₁ - y‖ + ‖y‖ := norm_add_le _ _
          _ = ‖y‖ + dist (q s₁) y := by rw [dist_eq_norm, add_comm]
      linarith
    obtain ⟨σ, τ, _, hστ, _, hσ_eq, hτ_eq, hmid⟩ := exists_crossing_up_Icc hs₁_le
      hq.1.1.continuous.norm.continuousOn hs₁_norm.le hgt.le (by linarith : R₁ < R)
    have hpot : ∀ t ∈ Ioo σ τ, μ ≤ V (q t) - c := fun t ht ↦ by
      have ht_ge : R₀ ≤ ‖q t‖ := by linarith [(hmid t ht).1]
      linarith [hV_ge (q t) ht_ge]
    have hdisp : D ≤ ‖q τ - q σ‖ := by
      have hsub := abs_norm_sub_norm_le (q τ) (q σ)
      rw [hτ_eq, hσ_eq, show R - R₁ = D by dsimp [R]; ring, abs_of_pos hD] at hsub
      exact hsub
    have hcoerc := (actionOn_Ioo_ge_of_sub_potential_ge hϕ hq.1.1 hστ hμ hpot).2
    have hmono : actionCoercivityCoeff ℓ m μ * actionCoercivityFunc ϕ ℓ m D ≤
        actionCoercivityCoeff ℓ m μ * actionCoercivityFunc ϕ ℓ m ‖q τ - q σ‖ :=
      mul_le_mul_of_nonneg_left
        ((actionCoercivityFunc_monoOn hϕ) hD.le (norm_nonneg _) hdisp) hcoeff.le
    have hbad : ENNReal.ofReal (actionCoercivityCoeff ℓ m μ * actionCoercivityFunc ϕ ℓ m D) ≤
        ENNReal.ofReal M :=
      (ENNReal.ofReal_le_ofReal hmono).trans
        (hcoerc.trans ((actionOn_le_actionFun _ _).trans (hq_act.trans_eq hM_eq.symm)))
    rw [ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at hbad
    linarith
  refine ⟨R, hR, hasBoundedMinimization_iff_forall_lt.2 ⟨hR, fun S hS ↦ ?_⟩⟩
  have hmc_lt_S₀ : minAction ϕ V c VcMinus VcPlus < S₀ :=
    ENNReal.lt_add_right hmc_lt.ne one_ne_zero
  rw [← minAction_def] at hS
  have hlt : minAction ϕ V c VcMinus VcPlus < min S S₀ := lt_min hS hmc_lt_S₀
  rw [minAction_def] at hlt
  simp_rw [iInf_lt_iff, exists_prop] at hlt
  obtain ⟨q, hq_mem, hq_lt⟩ := hlt
  exact ⟨q, hq_mem, hbd_of_le q hq_mem (hq_lt.le.trans (min_le_right _ _)),
    hq_lt.trans_le (min_le_left _ _)⟩

end SublevelAndCoercivity

/-! ### Section 4.1c: Existence of minimal `c`-connections -/

section DoubleWellConnections

/-- Existence of a bounded minimal `c`-connection between the separated sublevel components for
any double-well potential and `c ∈ [0, c*)`. -/
theorem exists_doubleWell_minimalCConnection_bounded {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {ϕ : ℝ → ℝ} {ℓ m : ℝ}
    (hϕ : IsQuasilinearProfile ϕ ℓ m) {V : E → ℝ} (hV : ContDiff ℝ 1 V)
    {aMinus aPlus : E} (hdw : IsDoubleWellPotential V aMinus aPlus) {c : ℝ}
    (hc : c ∈ Ico 0 (doubleWellThreshold V aMinus aPlus)) :
    ∃ R > 0, ∃ α ω : EReal, ∃ q : ℝ → E,
      IsMinimalCConnection ϕ V c
        (sublevel V c ∩ Metric.ball aMinus (dist aMinus aPlus / 2))
        (sublevel V c ∩ Metric.ball aPlus (dist aMinus aPlus / 2)) α ω q ∧
        ∀ t ∈ closedInterval α ω, ‖q t‖ ≤ R := by
  have hsep := isSublevelSeparated_doubleWell_of_lt hV.continuous hdw hc
  obtain ⟨R, hR, hJ⟩ := hasBoundedMinimization_doubleWell_of_lt hϕ hV.continuous hdw hc
  obtain ⟨α, ω, q, hmin, hbdd⟩ := exists_minimalCConnection_bounded hϕ hV hsep hJ
  exact ⟨R, hR, α, ω, q, hmin, hbdd⟩

/-- Existence of a minimal `c`-connection between the separated sublevel components for any
double-well potential and `c ∈ [0, c*)`. -/
theorem exists_doubleWell_minimalCConnection {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {ϕ : ℝ → ℝ} {ℓ m : ℝ}
    (hϕ : IsQuasilinearProfile ϕ ℓ m) {V : E → ℝ} (hV : ContDiff ℝ 1 V)
    {aMinus aPlus : E} (hdw : IsDoubleWellPotential V aMinus aPlus) {c : ℝ}
    (hc : c ∈ Ico 0 (doubleWellThreshold V aMinus aPlus)) :
    ∃ α ω : EReal, ∃ q : ℝ → E,
      IsMinimalCConnection ϕ V c
        (sublevel V c ∩ Metric.ball aMinus (dist aMinus aPlus / 2))
        (sublevel V c ∩ Metric.ball aPlus (dist aMinus aPlus / 2)) α ω q := by
  obtain ⟨_, _, α, ω, q, hmin, _⟩ := exists_doubleWell_minimalCConnection_bounded hϕ hV hdw hc
  exact ⟨α, ω, q, hmin⟩

/-- At energy level `c = 0`, any double-well potential admits a minimal `0`-connection between
`{aMinus}` and `{aPlus}`. -/
theorem exists_doubleWell_minimalCConnection_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {ϕ : ℝ → ℝ} {ℓ m : ℝ}
    (hϕ : IsQuasilinearProfile ϕ ℓ m) {V : E → ℝ} (hV : ContDiff ℝ 1 V)
    {aMinus aPlus : E} (hdw : IsDoubleWellPotential V aMinus aPlus) :
    ∃ α ω : EReal, ∃ q : ℝ → E, IsMinimalCConnection ϕ V 0 {aMinus} {aPlus} α ω q := by
  have hc0 : (0 : ℝ) ∈ Ico 0 (doubleWellThreshold V aMinus aPlus) :=
    ⟨le_rfl, doubleWellThreshold_pos hV.continuous hdw⟩
  obtain ⟨α, ω, q, hmin⟩ := exists_doubleWell_minimalCConnection hϕ hV hdw hc0
  obtain ⟨hm, hp⟩ := doubleWell_sublevel_zero hdw
  rw [hm, hp] at hmin
  exact ⟨α, ω, q, hmin⟩

/-- Every double-well potential and energy `c ∈ [0, c*)` admits a bounded entire `C¹` weak
solution `q_c : ℝ → E` of `(ϕ(‖q'‖) q')' = ∇V(q)` with constant energy `-c` connecting the two
separated sublevel components (Section 4.1). -/
theorem exists_doubleWell_entire_connectingOrbit {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {ϕ : ℝ → ℝ} {ℓ m : ℝ}
    (hϕ : IsQuasilinearProfile ϕ ℓ m) {V : E → ℝ} (hV : ContDiff ℝ 1 V)
    {aMinus aPlus : E} (hdw : IsDoubleWellPotential V aMinus aPlus) {c : ℝ}
    (hc : c ∈ Ico 0 (doubleWellThreshold V aMinus aPlus)) :
    let VcMinus := sublevel V c ∩ Metric.ball aMinus (dist aMinus aPlus / 2)
    let VcPlus := sublevel V c ∩ Metric.ball aPlus (dist aMinus aPlus / 2)
    ∃ q_c : ℝ → E,
      ContDiff ℝ 1 q_c ∧
      IsW1PhiCurve ϕ q_c ∧
      IsWeakEulerLagrangeOn ϕ V ⊤ q_c (deriv q_c) ∧
      (∀ t : ℝ, energy ϕ V q_c (deriv q_c) t = -c) ∧
      (∀ t : ℝ, c ≤ V (q_c t)) ∧
      (∃ R > 0, ∀ t : ℝ, ‖q_c t‖ ≤ R) ∧
      (∀ ε > 0, ∃ t : ℝ, Metric.infDist (q_c t) VcMinus < ε) ∧
      (∀ ε > 0, ∃ t : ℝ, Metric.infDist (q_c t) VcPlus < ε) := by
  intro VcMinus VcPlus
  have hsep := isSublevelSeparated_doubleWell_of_lt hV.continuous hdw hc
  obtain ⟨R, hR, α, ω, q, hmin, hbdd⟩ := exists_doubleWell_minimalCConnection_bounded hϕ hV hdw hc
  obtain ⟨hcd1, hW, hEL, hen, hpot, hM_prop, hdm, hdp⟩ :=
    hmin.1.entireConnectingOrbit_properties hϕ hV hsep
  exact ⟨entireConnectingOrbit α ω q, hcd1, hW, hEL, hen, hpot,
    ⟨R, hR, hM_prop fun t ht ↦ hbdd t (openInterval_subset_closedInterval α ω ht)⟩, hdm, hdp⟩

/-- If `c ∈ [0, c*)` is a regular value of a double-well potential `V`, the generated entire weak
solution is a bounded periodic brake orbit (`\label{R:cregular}`, Section 4.1). -/
theorem exists_doubleWell_brakeOrbit_of_regularValue {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {ϕ : ℝ → ℝ} {ℓ m : ℝ}
    (hϕ : IsQuasilinearProfile ϕ ℓ m) {V : E → ℝ} (hV : ContDiff ℝ 1 V)
    {aMinus aPlus : E} (hdw : IsDoubleWellPotential V aMinus aPlus) {c : ℝ}
    (hc : c ∈ Ico 0 (doubleWellThreshold V aMinus aPlus))
    (hreg : ∀ x : E, V x = c → gradient V x ≠ 0) :
    let VcMinus := sublevel V c ∩ Metric.ball aMinus (dist aMinus aPlus / 2)
    let VcPlus := sublevel V c ∩ Metric.ball aPlus (dist aMinus aPlus / 2)
    ∃ a b : ℝ, ∃ q_c : ℝ → E, a < b ∧
      Function.Periodic q_c (2 * (b - a)) ∧
      ContDiff ℝ 1 q_c ∧
      IsW1PhiCurve ϕ q_c ∧
      IsWeakEulerLagrangeOn ϕ V ⊤ q_c (deriv q_c) ∧
      (∀ t : ℝ, energy ϕ V q_c (deriv q_c) t = -c) ∧
      (∃ R > 0, ∀ t : ℝ, ‖q_c t‖ ≤ R) ∧
      q_c a ∈ VcMinus ∧ q_c b ∈ VcPlus ∧ deriv q_c a = 0 ∧ deriv q_c b = 0 ∧
      (∀ t : ℝ, q_c (a - t) = q_c (a + t)) ∧ (∀ t : ℝ, q_c (b - t) = q_c (b + t)) := by
  intro VcMinus VcPlus
  have hsep := isSublevelSeparated_doubleWell_of_lt hV.continuous hdw hc
  obtain ⟨R, hR, hJ⟩ := hasBoundedMinimization_doubleWell_of_lt hϕ hV.continuous hdw hc
  obtain ⟨a, b, q_c, hab, hper, hcd1, hW, hEL, hen, hbdd, hqa, hqb, hda, hdb, hsymL, hsymR⟩ :=
    exists_entire_brakeOrbit_of_regularValue hϕ hV hsep hJ hreg
  exact ⟨a, b, q_c, hab, hper, hcd1, hW, hEL, hen, ⟨R, hR, hbdd⟩, hqa, hqb, hda, hdb, hsymL, hsymR⟩

end DoubleWellConnections

/-! ### Section 4.1d: Positive and negative witnesses -/

section Witnesses

/-- Positive witness: the quartic potential `V(x) = ‖x - e₀‖² ‖x + e₀‖²` on
`EuclideanSpace ℝ (Fin d)` (`d ≥ 1`) satisfies `IsDoubleWellPotential` (`(V₁)–(V₂)`). -/
theorem isDoubleWellPotential_quartic_witness (d : ℕ) [NeZero d] :
    let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single 0 1
    IsDoubleWellPotential (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x - e₀‖ ^ 2 * ‖x + e₀‖ ^ 2)
      (-e₀) e₀ := by
  intro e₀
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  refine isDoubleWellPotential_iff.2 ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h2 : (2 : ℝ) • e₀ = 0 := by
      calc (2 : ℝ) • e₀ = e₀ - (-e₀) := by module
        _ = 0 := by rw [h, sub_self]
    have hn := congrArg norm h2
    rw [norm_smul, Real.norm_of_nonneg zero_le_two, he₀, norm_zero] at hn
    norm_num at hn
  · simp
  · simp
  · intro x hxm hxp
    have h1 : x - e₀ ≠ 0 := sub_ne_zero.2 hxp
    have h2 : x + e₀ ≠ 0 := fun h ↦ hxm (eq_neg_of_add_eq_zero_left h)
    exact mul_pos (sq_pos_of_pos (norm_pos_iff.2 h1)) (sq_pos_of_pos (norm_pos_iff.2 h2))
  · refine lt_of_lt_of_le (by norm_num : (0 : EReal) < 1) ?_
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [(isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 2).compl_mem_cocompact]
      with x hx
    rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx
    have h1 : 1 ≤ ‖x - e₀‖ := by linarith [norm_sub_norm_le x e₀]
    have h2 : 1 ≤ ‖x + e₀‖ := by
      have h := norm_sub_norm_le x (-e₀)
      rw [sub_neg_eq_add, norm_neg, he₀] at h
      linarith
    have hprod : 1 ≤ ‖x - e₀‖ ^ 2 * ‖x + e₀‖ ^ 2 :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ h1) (one_le_pow₀ h2)
    exact EReal.coe_le_coe_iff.2 hprod

/-- Negative witness: the single-well potential `V(x) = ‖x‖²` fails `IsDoubleWellPotential`
for every pair of candidate wells on `EuclideanSpace ℝ (Fin d)`. -/
theorem not_isDoubleWellPotential_singleWell (d : ℕ)
    (aMinus aPlus : EuclideanSpace ℝ (Fin d)) :
    ¬ IsDoubleWellPotential (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) aMinus aPlus := by
  intro h
  have hm : aMinus = 0 := norm_eq_zero.1 (sq_eq_zero_iff.1 h.left_eq_zero)
  have hp : aPlus = 0 := norm_eq_zero.1 (sq_eq_zero_iff.1 h.right_eq_zero)
  exact h.ne (hm.trans hp.symm)

/-- Negative witness: `V(x) = ‖x - e₀‖² ‖x + e₀‖² / (1 + ‖x‖⁶)` satisfies `(V₁)` at
`(-e₀, e₀)` on `EuclideanSpace ℝ (Fin d)` (`d ≥ 1`) yet fails `(V₂)` (`IsDoubleWellPotential`). -/
theorem not_isDoubleWellPotential_decaying (d : ℕ) [NeZero d] :
    let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single 0 1
    ¬ IsDoubleWellPotential
        (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x - e₀‖ ^ 2 * ‖x + e₀‖ ^ 2 / (1 + ‖x‖ ^ 6))
        (-e₀) e₀ := by
  intro e₀ hdw
  obtain ⟨ν, hν, R₀, _, hV_ge⟩ := exists_pos_norm_ge_le_of_isDoubleWellPotential hdw
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let R : ℝ := max (max R₀ 2) (16 / ν) + 1
  have hR2 : 2 < R := by
    dsimp [R]; linarith [le_max_right R₀ 2, le_max_left (max R₀ 2) (16 / ν)]
  have hR_pos : 0 < R := by linarith
  let x : EuclideanSpace ℝ (Fin d) := R • e₀
  have hx_norm : ‖x‖ = R := by
    rw [norm_smul, Real.norm_of_nonneg hR_pos.le, he₀, mul_one]
  have hle : ν ≤ ‖x - e₀‖ ^ 2 * ‖x + e₀‖ ^ 2 / (1 + ‖x‖ ^ 6) := by
    refine hV_ge x ?_
    rw [hx_norm]
    dsimp [R]
    linarith [le_max_left R₀ 2, le_max_left (max R₀ 2) (16 / ν)]
  have h1 : ‖x - e₀‖ ≤ 2 * R := by
    have h := norm_sub_le x e₀
    linarith [hx_norm, he₀, hR2]
  have h2 : ‖x + e₀‖ ≤ 2 * R := by
    have h := norm_add_le x e₀
    linarith [hx_norm, he₀, hR2]
  have hnum : ‖x - e₀‖ ^ 2 * ‖x + e₀‖ ^ 2 ≤ 16 * R ^ 4 := by
    have ha : ‖x - e₀‖ ^ 2 ≤ (2 * R) ^ 2 := by nlinarith [norm_nonneg (x - e₀)]
    have hb : ‖x + e₀‖ ^ 2 ≤ (2 * R) ^ 2 := by nlinarith [norm_nonneg (x + e₀)]
    nlinarith
  have hden_pos : 0 < 1 + ‖x‖ ^ 6 := by positivity
  have hupper : ‖x - e₀‖ ^ 2 * ‖x + e₀‖ ^ 2 / (1 + ‖x‖ ^ 6) ≤ 16 / R ^ 2 := by
    rw [div_le_div_iff₀ hden_pos (by positivity)]
    have hden : R ^ 6 ≤ 1 + ‖x‖ ^ 6 := by rw [hx_norm]; linarith
    calc ‖x - e₀‖ ^ 2 * ‖x + e₀‖ ^ 2 * R ^ 2 ≤ (16 * R ^ 4) * R ^ 2 := by nlinarith
      _ = 16 * R ^ 6 := by ring
      _ ≤ 16 * (1 + ‖x‖ ^ 6) := by linarith
  have hR_nu : 16 / ν < R := by dsimp [R]; linarith [le_max_right (max R₀ 2) (16 / ν)]
  have h16_lt : 16 / R ^ 2 < ν := by
    rw [div_lt_iff₀ (by positivity)]
    have h1 : 1 < R := by linarith
    have hR1 : R < R ^ 2 := by nlinarith
    have h16 : 16 < R * ν := (div_lt_iff₀ hν).1 hR_nu
    nlinarith
  linarith

/-- Active witness: for `ϕ(s) = 1 + s²` and quartic double-well potential
`V(x) = ‖x - e₀‖² ‖x + e₀‖²` on `EuclideanSpace ℝ (Fin d)` (`d ≥ 1`),
`exists_doubleWell_minimalCConnection` yields a minimal `0`-connection between `{-e₀}` and
`{e₀}`. -/
theorem doubleWell_quartic_minimalCConnection_witness (d : ℕ) [NeZero d] :
    let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single 0 1
    let V : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ‖x - e₀‖ ^ 2 * ‖x + e₀‖ ^ 2
    ∃ α ω : EReal, ∃ q : ℝ → EuclideanSpace ℝ (Fin d),
      IsMinimalCConnection (fun s ↦ 1 + s ^ 2) V 0 {-e₀} {e₀} α ω q := by
  intro e₀ V
  have hϕ : IsQuasilinearProfile (fun s ↦ 1 + s ^ 2) 2 4 := isQuasilinearProfile_one_add_sq
  have hdw : IsDoubleWellPotential V (-e₀) e₀ := isDoubleWellPotential_quartic_witness d
  have hV_cd : ContDiff ℝ 1 V :=
    (((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).mul
      ((contDiff_norm_sq ℝ).comp (contDiff_id.add contDiff_const))).of_le le_top
  have hc0 : (0 : ℝ) ∈ Ico 0 (doubleWellThreshold V (-e₀) e₀) :=
    ⟨le_rfl, doubleWellThreshold_pos hV_cd.continuous hdw⟩
  obtain ⟨α, ω, q, hmin⟩ := exists_doubleWell_minimalCConnection hϕ hV_cd hdw hc0
  obtain ⟨hm, hp⟩ := doubleWell_sublevel_zero hdw
  rw [hm, hp] at hmin
  exact ⟨α, ω, q, hmin⟩

/-- Active witness: for `ϕ(s) = 1 + s²` and quartic double-well `V(x) = ‖x - e₀‖² ‖x + e₀‖²`
on `EuclideanSpace ℝ (Fin d)` (`d ≥ 1`), `exists_doubleWell_entire_connectingOrbit` yields an entire
`0`-energy weak solution and `exists_doubleWell_brakeOrbit_of_regularValue` yields a periodic
brake-orbit solution at the regular level `c = 1 / 4`. -/
theorem doubleWell_quartic_entire_and_brake_witness (d : ℕ) [NeZero d] :
    let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single 0 1
    let V : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ‖x - e₀‖ ^ 2 * ‖x + e₀‖ ^ 2
    (∃ q₀ : ℝ → EuclideanSpace ℝ (Fin d),
      ContDiff ℝ 1 q₀ ∧ IsWeakEulerLagrangeOn (fun s ↦ 1 + s ^ 2) V ⊤ q₀ (deriv q₀) ∧
      ∀ t : ℝ, energy (fun s ↦ 1 + s ^ 2) V q₀ (deriv q₀) t = 0) ∧
    (∃ a b : ℝ, ∃ q₁ : ℝ → EuclideanSpace ℝ (Fin d), a < b ∧
      Function.Periodic q₁ (2 * (b - a)) ∧ ContDiff ℝ 1 q₁ ∧
      IsWeakEulerLagrangeOn (fun s ↦ 1 + s ^ 2) V ⊤ q₁ (deriv q₁) ∧
      ∀ t : ℝ, energy (fun s ↦ 1 + s ^ 2) V q₁ (deriv q₁) t = -(1 / 4)) := by
  intro e₀ V
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hϕ : IsQuasilinearProfile (fun s ↦ 1 + s ^ 2) 2 4 := isQuasilinearProfile_one_add_sq
  have hdw : IsDoubleWellPotential V (-e₀) e₀ := isDoubleWellPotential_quartic_witness d
  have hV_cd : ContDiff ℝ 1 V :=
    (((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).mul
      ((contDiff_norm_sq ℝ).comp (contDiff_id.add contDiff_const))).of_le le_top
  have hc0 : (0 : ℝ) ∈ Ico 0 (doubleWellThreshold V (-e₀) e₀) :=
    ⟨le_rfl, doubleWellThreshold_pos hV_cd.continuous hdw⟩
  have hdist2 : dist (-e₀) e₀ = 2 := by
    rw [dist_eq_norm, show -e₀ - e₀ = (-2 : ℝ) • e₀ by module, norm_smul, Real.norm_eq_abs, he₀]
    norm_num
  have hthresh : 1 ≤ doubleWellThreshold V (-e₀) e₀ := by
    rw [doubleWellThreshold_def]
    refine le_csInf ?_ ?_
    · refine ⟨V 0, 0, fun hmem ↦ ?_, rfl⟩
      rw [hdist2] at hmem
      rcases hmem with hmem | hmem <;> simp [Metric.mem_ball, dist_eq_norm, he₀] at hmem
    · rintro _ ⟨x, hx, rfl⟩
      rw [hdist2, show (2 : ℝ) / 2 = 1 by norm_num, mem_compl_iff, mem_union, not_or] at hx
      have h1 : 1 ≤ ‖x + e₀‖ := by
        simpa [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add] using hx.1
      have h2 : 1 ≤ ‖x - e₀‖ := by simpa [Metric.mem_ball, dist_eq_norm] using hx.2
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ h2) (one_le_pow₀ h1)
  have hreg : ∀ x : EuclideanSpace ℝ (Fin d), V x = (1 / 4 : ℝ) → gradient V x ≠ 0 := by
    have hgrad : ∀ x : EuclideanSpace ℝ (Fin d), gradient V x =
        (2 * ‖x + e₀‖ ^ 2) • (x - e₀) + (2 * ‖x - e₀‖ ^ 2) • (x + e₀) := fun x ↦ by
      have hf1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y - e₀‖ ^ 2)
          (InnerProductSpace.toDual ℝ _ ((2 : ℝ) • (x - e₀))) x := by
        refine ((hasStrictFDerivAt_norm_sq (x - e₀)).hasFDerivAt.comp x
          ((hasFDerivAt_id x).sub_const e₀)).congr_fderiv ?_
        ext v; simp [InnerProductSpace.toDual_apply_apply]
      have hf2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y + e₀‖ ^ 2)
          (InnerProductSpace.toDual ℝ _ ((2 : ℝ) • (x + e₀))) x := by
        refine ((hasStrictFDerivAt_norm_sq (x + e₀)).hasFDerivAt.comp x
          ((hasFDerivAt_id x).add_const e₀)).congr_fderiv ?_
        ext v; simp [InnerProductSpace.toDual_apply_apply]
      refine (hasGradientAt_iff_hasFDerivAt.2 ((hf1.mul hf2).congr_fderiv ?_)).gradient
      ext v
      simp only [add_apply, smul_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul,
        inner_add_left, real_inner_smul_left]
      ring
    intro x hVx hg0
    rw [hgrad x] at hg0
    set a : ℝ := ‖x - e₀‖ ^ 2; set b : ℝ := ‖x + e₀‖ ^ 2
    have ha_nn : 0 ≤ a := sq_nonneg _; have hb_nn : 0 ≤ b := sq_nonneg _
    have hsum : 0 < a + b := by nlinarith [sq_nonneg (a - b), show a * b = 1 / 4 from hVx]
    have hcomb : (2 * (a + b)) • x + (2 * (a - b)) • e₀ = 0 := by rw [← hg0]; module
    let t : ℝ := (b - a) / (a + b)
    have hx_eq : x = t • e₀ := by
      have h2 : (2 * (a + b)) • x = (2 * (b - a)) • e₀ := by
        rw [eq_neg_of_add_eq_zero_left hcomb, ← neg_smul]; congr 1; ring
      have h2ab : 2 * (a + b) ≠ 0 := by positivity
      calc x = (2 * (a + b))⁻¹ • ((2 * (a + b)) • x) := by
            rw [smul_smul, inv_mul_cancel₀ h2ab, one_smul]
        _ = t • e₀ := by rw [h2, smul_smul]; congr 1; dsimp [t]; field_simp [hsum.ne']
    have ha_eq : a = (t - 1) ^ 2 := by
      rw [show a = ‖x - e₀‖ ^ 2 from rfl, hx_eq, show t • e₀ - e₀ = (t - 1) • e₀ by module,
        norm_smul, Real.norm_eq_abs, he₀, mul_one, sq_abs]
    have hb_eq : b = (t + 1) ^ 2 := by
      rw [show b = ‖x + e₀‖ ^ 2 from rfl, hx_eq, show t • e₀ + e₀ = (t + 1) • e₀ by module,
        norm_smul, Real.norm_eq_abs, he₀, mul_one, sq_abs]
    have ht_eq : (a + b) * t = b - a := by dsimp [t]; field_simp [hsum.ne']
    change a * b = 1 / 4 at hVx
    rw [ha_eq, hb_eq] at ht_eq hVx
    rcases mul_eq_zero.1 (by linarith : t * (t ^ 2 - 1) = 0) with ht0 | ht1
    · rw [ht0] at hVx; norm_num at hVx
    · have hsq : t ^ 2 = 1 := sub_eq_zero.1 ht1
      have hV1 : (t - 1) ^ 2 * (t + 1) ^ 2 = (t ^ 2 - 1) ^ 2 := by ring
      rw [hV1, hsq] at hVx; norm_num at hVx
  obtain ⟨q₀, hcd1_0, _, hEL_0, hen_0, _⟩ :=
    exists_doubleWell_entire_connectingOrbit hϕ hV_cd hdw hc0
  obtain ⟨a, b, q₁, hab, hper_1, hcd1_1, _, hEL_1, hen_1, _⟩ :=
    exists_doubleWell_brakeOrbit_of_regularValue hϕ hV_cd hdw ⟨by norm_num, by linarith⟩ hreg
  exact ⟨⟨q₀, hcd1_0, hEL_0, fun t ↦ by simpa using hen_0 t⟩,
    ⟨a, b, q₁, hab, hper_1, hcd1_1, hEL_1, hen_1⟩⟩

end Witnesses

end Papers.arxiv_2606_22031

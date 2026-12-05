module

/- Source paper attribution (adapted work):
   Adapted from: Alban Kryeziu, Stuart X. Zhu, and Evrim Ursavas, "From Product Evidence to
   Access Rights: Auditing and Routing Non-Firm Grid Connections", arXiv:2610.15510,
   https://arxiv.org/abs/2610.15510. Original paper copyright (c) 2026 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: AI-generated Lean 4
   formalization adapted from the source preprint; no endorsement by the original authors or
   licensors is implied. See README.md.
-/

public import PaperLib.Optimization.BigM.IntervalIndicator
public import Papers.arxiv_2610_15510.Defs

import Mathlib.Tactic.Linarith

/-!
# Non-Firm Grid Access: Stage-C Contract Routing, Queue Precedence, and Deliverability

Stage-C access menus and pool partitions, horizon-stable route assignment from the Stage-B ledger
and nominal PTDF screen, within-province energization-queue precedence, MILP award feasibility and
pool-linearization theorems, shared capacity pools, and route deliverability factors.

## Main declarations

- **Menus and pools**: `menuRoutes`, `menuPoolRoutes`, `mem_menuRoutes_iff`,
  `mem_menuPoolRoutes_iff`, `fa_mem_menuRoutes`, `menuPoolRoutes_disjoint`, `menuPoolRoutes_union`.
- **Horizon-stable routing**: `operatingHorizon`, `supportedRoute`, `routedRoute`, `routeGate`,
  `routeGate_binary`, `routeGate_zero_of_not_eligible`, `routeGate_independent_of_year`,
  `supportedRoute_eq_nfk_iff`, `supportedRoute_eq_nfr_iff`, `routedRoute_eq_nfc_iff`,
  `routeGate_evidenceSupported_le_evidenceRouted_strong`.
- **Queue precedence**: `priorityYear`, `energizationQueueKey`, `energizationQueueLt`,
  `energizationQueueLt_irrefl`, `energizationQueueLt_trans`,
  `instIsStrictOrderEnergizationQueueLt`.
- **Awards, linearization, precedence, pools**: `cumulAwardCap`, `activeIndicator`,
  `activeIndicator_binary`, `activeOpCap`, `aggActiveOpCap`, `cumulPoolAwardYear`,
  `IsStageCAwardFeasible`, `IsStageCPoolLinearized`, `IsStageCPrecedenceFeasible`,
  `availablePoolCap`, `IsStageCPoolFeasible`, `awardCap_eq_mul_of_feasible`,
  `cumulAwardCap_fa_mul_nfc_eq_zero`, `poolSel_binary_and_sum_le_one`, `poolAwardYear_eq_mul`,
  `award_year_mono_of_precedence`, `precedence_ineq_of_poolSel_eq_zero`.
- **Deliverability, recourse, objectives, and backlog**: `routeDeliverability`,
  `routeDeliverability_mem_Icc`, `deliverableCapacity`, `IsStaticRecourseFeasible`,
  `fixedServiceBill`, `repairedRoutePremium`, `fallbackCostAdjustment`,
  `repairedRoutePremium_eq_zero_of_no_nfr`, `fallbackCostAdjustment_eq_zero_of_scale_one`,
  `policyPackageObjective`, `targetFreeObjective`,
  `targetFreeObjective_eq_policyPackageObjective_of_zero_terminal_slack`, `backlogExposure`,
  `backlogReliefIndex`, `backlogExposure_eq_sum_accepted`,
  `routeGate_evidenceRouted_eq_blindFallback_of_no_strong_route`.
- **Non-vacuity and separation witnesses**: `stageC_feasible_exists`,
  `routeGate_not_eligible_witness`.

## Source correspondence

Corresponds to `MAIN.tex` (`arXiv:2610.15510`),
 and –.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_15510

/-! ### 1. Access menus and pool partitions -/

section AccessMenus

/-- Admissible contractual routes `\mathcal{X}^r` for Stage-C access menu `r`. -/
def menuRoutes : AccessMenu → Finset Route
  | .firm => {.fa} | .unscreened => {.fa, .td} | .evidenceSupported => {.fa, .nfk, .nfr}
  | .ptdfSupported => {.fa, .td} | .evidenceRouted => {.fa, .nfk, .nfr, .nfc}
  | .blindFallback => {.fa, .nfc}

lemma menuRoutes_def (r : AccessMenu) : menuRoutes r = match r with
    | .firm => {.fa} | .unscreened => {.fa, .td}
    | .evidenceSupported => {.fa, .nfk, .nfr} | .ptdfSupported => {.fa, .td}
    | .evidenceRouted => {.fa, .nfk, .nfr, .nfc} | .blindFallback => {.fa, .nfc} := by
  cases r <;> rfl

@[simp, grind =]
lemma mem_menuRoutes_iff (r : AccessMenu) (X : Route) : X ∈ menuRoutes r ↔
    X = .fa ∨ (X = .td ∧ (r = .unscreened ∨ r = .ptdfSupported)) ∨
      ((X = .nfk ∨ X = .nfr) ∧ (r = .evidenceSupported ∨ r = .evidenceRouted)) ∨
      (X = .nfc ∧ (r = .evidenceRouted ∨ r = .blindFallback)) := by
  cases r <;> cases X <;> simp [menuRoutes_def]

@[simp 1100] lemma fa_mem_menuRoutes (r : AccessMenu) : .fa ∈ menuRoutes r := by simp

/-- Pool-restricted route set `\mathcal{X}^{r,p}` (`\mathcal{X}^r \cap \{\FA\}` for `firm` and
`\mathcal{X}^r \setminus \{\FA\}` for `nonFirm`). -/
def menuPoolRoutes (r : AccessMenu) : Pool → Finset Route
  | .firm => menuRoutes r ∩ {.fa} | .nonFirm => menuRoutes r \ {.fa}

lemma menuPoolRoutes_def (r : AccessMenu) (p : Pool) : menuPoolRoutes r p =
    match p with | .firm => menuRoutes r ∩ {.fa} | .nonFirm => menuRoutes r \ {.fa} := by
  cases p <;> rfl

@[simp, grind =]
lemma mem_menuPoolRoutes_iff (r : AccessMenu) (p : Pool) (X : Route) : X ∈ menuPoolRoutes r p ↔
    (p = .firm ∧ X = .fa) ∨ (p = .nonFirm ∧ X ∈ menuRoutes r ∧ X ≠ .fa) := by
  cases p <;> simp [menuPoolRoutes_def]

@[simp]
theorem menuPoolRoutes_disjoint (r : AccessMenu) :
    Disjoint (menuPoolRoutes r .firm) (menuPoolRoutes r .nonFirm) := by
  rw [Finset.disjoint_left]; intro X hF hN; rw [mem_menuPoolRoutes_iff] at hF hN
  rcases hF with ⟨_, rfl⟩ | ⟨habs, _⟩
  · rcases hN with ⟨habs, _⟩ | ⟨_, _, hne⟩ <;> [cases habs; exact hne rfl]
  · cases habs

@[simp]
theorem menuPoolRoutes_union (r : AccessMenu) :
    menuPoolRoutes r .firm ∪ menuPoolRoutes r .nonFirm = menuRoutes r := by
  ext X; rw [Finset.mem_union, mem_menuPoolRoutes_iff, mem_menuPoolRoutes_iff]
  constructor
  · rintro ((⟨_, rfl⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨_, hm, _⟩)) <;>
      first | exact fa_mem_menuRoutes r | exact hm | cases h
  · intro hm; by_cases hfa : X = .fa
    · exact Or.inl (Or.inl ⟨rfl, hfa⟩)
    · exact Or.inr (Or.inr ⟨rfl, hm, hfa⟩)

/-- Every pool-restricted route set `menuPoolRoutes r p` is a subset of `menuRoutes r`. -/
theorem menuPoolRoutes_subset (r : AccessMenu) (p : Pool) :
    menuPoolRoutes r p ⊆ menuRoutes r := by
  intro X hX; rw [mem_menuPoolRoutes_iff] at hX
  rcases hX with ⟨_, rfl⟩ | ⟨_, hm, _⟩ <;> [exact fa_mem_menuRoutes r; exact hm]

end AccessMenus

/-! ### 2. Horizon-stable route assignment -/

section HorizonStableRouting

variable {𝒩 𝒴 ℐ𝒟 : Type*} [Fintype 𝒴] [Preorder 𝒴]

/-- Operating horizon `\mathcal{Y}_g^{\mathrm{op}} = \{y \in \mathcal{Y} : t_g \le y\}`. -/
noncomputable def operatingHorizon (t_g : 𝒴) : Finset 𝒴 := by
  classical
  exact Finset.univ.filter fun y ↦ t_g ≤ y

@[simp, grind =]
lemma mem_operatingHorizon_iff (t_g y : 𝒴) : y ∈ operatingHorizon t_g ↔ t_g ≤ y := by
  classical
  simp [operatingHorizon]

lemma self_mem_operatingHorizon (t_g : 𝒴) : t_g ∈ operatingHorizon t_g := by simp

/-- The operating horizon `\mathcal{Y}_g^{\mathrm{op}}` always contains at least `t_g`. -/
theorem operatingHorizon_nonempty (t_g : 𝒴) : (operatingHorizon t_g).Nonempty :=
  ⟨t_g, self_mem_operatingHorizon t_g⟩

/-- Horizon-stable evidence-supported route `X_g^{\mathrm{sup}}`. -/
noncomputable def supportedRoute (ledger : 𝒩 → 𝒴 → Direction → Option EvidenceState)
    (g : GridApplicant 𝒩 𝒴 ℐ𝒟) : Option Route := by
  classical
  exact
    if ∀ y ∈ operatingHorizon g.energYear, ∀ d ∈ g.dirs.toFinset,
        ledger g.prov y d = some .approveFixed then some .nfk
    else if ∀ y ∈ operatingHorizon g.energYear, ∀ d ∈ g.dirs.toFinset,
        ledger g.prov y d = some .approveFixed ∨
          ledger g.prov y d = some .approveRepairable then some .nfr
    else none

/-- Characterization of when `supportedRoute` certifies fixed-calendar access (`some .nfk`). -/
theorem supportedRoute_eq_nfk_iff (ledger : 𝒩 → 𝒴 → Direction → Option EvidenceState)
    (g : GridApplicant 𝒩 𝒴 ℐ𝒟) : supportedRoute ledger g = some .nfk ↔
      ∀ y ∈ operatingHorizon g.energYear, ∀ d ∈ g.dirs.toFinset,
        ledger g.prov y d = some .approveFixed := by
  classical
  dsimp only [supportedRoute]; split_ifs with h1 h2
  · exact iff_of_true rfl h1
  all_goals exact iff_of_false (by simp) h1

/-- Characterization of when `supportedRoute` certifies repaired-calendar access (`some .nfr`). -/
theorem supportedRoute_eq_nfr_iff (ledger : 𝒩 → 𝒴 → Direction → Option EvidenceState)
    (g : GridApplicant 𝒩 𝒴 ℐ𝒟) : supportedRoute ledger g = some .nfr ↔
      (∀ y ∈ operatingHorizon g.energYear, ∀ d ∈ g.dirs.toFinset,
        ledger g.prov y d = some .approveFixed ∨
          ledger g.prov y d = some .approveRepairable) ∧
      ∃ y ∈ operatingHorizon g.energYear, ∃ d ∈ g.dirs.toFinset,
        ledger g.prov y d = some .approveRepairable := by
  classical
  dsimp only [supportedRoute]; split_ifs with h1 h2
  · refine iff_of_false (by simp) fun ⟨_, y, hy, d, hd, hrep⟩ ↦ ?_
    have hfix := h1 y hy d hd; rw [hrep] at hfix; cases hfix
  · refine iff_of_true rfl ⟨h2, ?_⟩; by_contra hnone; push Not at hnone
    exact h1 fun y hy d hd ↦ (h2 y hy d hd).resolve_right (hnone y hy d hd)
  · exact iff_of_false (by simp) fun ⟨hall, _⟩ ↦ h2 hall

/-- Characterization of when `supportedRoute` certifies no strong route (`none`). -/
theorem supportedRoute_eq_none_iff (ledger : 𝒩 → 𝒴 → Direction → Option EvidenceState)
    (g : GridApplicant 𝒩 𝒴 ℐ𝒟) : supportedRoute ledger g = none ↔
      ∃ y ∈ operatingHorizon g.energYear, ∃ d ∈ g.dirs.toFinset,
        ledger g.prov y d ≠ some .approveFixed ∧
          ledger g.prov y d ≠ some .approveRepairable := by
  classical
  dsimp only [supportedRoute]; split_ifs with h1 h2
  · exact iff_of_false (by simp) fun ⟨y, hy, d, hd, hne, _⟩ ↦ hne (h1 y hy d hd)
  · exact iff_of_false (by simp) fun ⟨y, hy, d, hd, h1', h2'⟩ ↦ (h2 y hy d hd).elim h1' h2'
  · refine iff_of_true rfl ?_; by_contra hnone; push Not at hnone; apply h2; intro y hy d hd
    by_cases hfix : ledger g.prov y d = some .approveFixed
    · exact Or.inl hfix
    · exact Or.inr (hnone y hy d hd hfix)

/-- Any strong route returned by `supportedRoute` is either `.nfk` or `.nfr`. -/
theorem supportedRoute_eq_some_mem {ledger : 𝒩 → 𝒴 → Direction → Option EvidenceState}
    {g : GridApplicant 𝒩 𝒴 ℐ𝒟} {X : Route} (h : supportedRoute ledger g = some X) :
    X = .nfk ∨ X = .nfr := by
  classical
  dsimp only [supportedRoute] at h; split_ifs at h <;> cases h <;> simp

/-- Routed-policy non-firm route `X_g^{\mathrm{rout}}`. -/
noncomputable def routedRoute (ledger : 𝒩 → 𝒴 → Direction → Option EvidenceState)
    (g : GridApplicant 𝒩 𝒴 ℐ𝒟) : Option Route :=
  if !g.isEligible then none
  else match supportedRoute ledger g with | some X => some X | none => some .nfc

/-- Characterization of when `routedRoute` returns `none` (exogenous ineligibility). -/
theorem routedRoute_eq_none_iff (ledger : 𝒩 → 𝒴 → Direction → Option EvidenceState)
    (g : GridApplicant 𝒩 𝒴 ℐ𝒟) : routedRoute ledger g = none ↔ g.isEligible = false := by
  dsimp only [routedRoute]; cases g.isEligible <;> [simp; cases supportedRoute ledger g <;> simp]

/-- Characterization of when `routedRoute` assigns the fallback route (`some .nfc`). -/
theorem routedRoute_eq_nfc_iff (ledger : 𝒩 → 𝒴 → Direction → Option EvidenceState)
    (g : GridApplicant 𝒩 𝒴 ℐ𝒟) : routedRoute ledger g = some .nfc ↔
      g.isEligible = true ∧ supportedRoute ledger g = none := by
  dsimp only [routedRoute]; cases g.isEligible
  · simp
  · cases hsup : supportedRoute ledger g with
    | none => simp
    | some X => rcases supportedRoute_eq_some_mem hsup with rfl | rfl <;> simp

/-- Horizon-stable Stage-C route gate `\zeta^{rX}_{gy} \in \{0, 1\}`. -/
noncomputable def routeGate (r : AccessMenu) (X : Route) (g : GridApplicant 𝒩 𝒴 ℐ𝒟)
    (ledger : 𝒩 → 𝒴 → Direction → Option EvidenceState)
    (ptdfNominalPass : 𝒩 → 𝒴 → Direction → Option Bool) : 𝒴 → ℝ := by
  classical
  exact fun _ ↦
    match X with
    | .fa => 1
    | .td => if g.isEligible = true ∧ (r = .unscreened ∨ (r = .ptdfSupported ∧
        ∀ y ∈ operatingHorizon g.energYear, ∀ d ∈ g.dirs.toFinset,
          ptdfNominalPass g.prov y d = some true)) then 1 else 0
    | .nfk => if g.isEligible = true ∧ (r = .evidenceSupported ∨ r = .evidenceRouted) ∧
        supportedRoute ledger g = some .nfk then 1 else 0
    | .nfr => if g.isEligible = true ∧ (r = .evidenceSupported ∨ r = .evidenceRouted) ∧
        supportedRoute ledger g = some .nfr then 1 else 0
    | .nfc => if g.isEligible = true ∧ (r = .blindFallback ∨
        (r = .evidenceRouted ∧ routedRoute ledger g = some .nfc)) then 1 else 0

variable (r : AccessMenu) (X : Route) (g : GridApplicant 𝒩 𝒴 ℐ𝒟)
  (ledger : 𝒩 → 𝒴 → Direction → Option EvidenceState)
  (ptdfNominalPass : 𝒩 → 𝒴 → Direction → Option Bool) (y : 𝒴)

@[simp, grind =] lemma routeGate_fa : routeGate r .fa g ledger ptdfNominalPass y = 1 := by
  classical
  rfl

/-- Every route gate `\zeta^{rX}_{gy}` is binary (`0` or `1`). -/
theorem routeGate_binary : Optimization.IsBinary (routeGate r X g ledger ptdfNominalPass y) := by
  classical
  dsimp only [routeGate]; cases X
  · exact Optimization.isBinary_one
  all_goals exact Optimization.isBinary_ite _

/-- Any non-firm route gate (`X ≠ .fa`) closes (`= 0`) when the applicant is not eligible. -/
theorem routeGate_zero_of_not_eligible {X : Route} (hX : X ≠ .fa) {g : GridApplicant 𝒩 𝒴 ℐ𝒟}
    (hg : g.isEligible = false) : routeGate r X g ledger ptdfNominalPass y = 0 := by
  classical
  dsimp only [routeGate]; cases X
  · exact absurd rfl hX
  all_goals simp [hg]

/-- Any route gate outside the admissible menu `menuRoutes r` is identically `0`. -/
theorem routeGate_zero_of_not_mem {r : AccessMenu} {X : Route} (hX : X ∉ menuRoutes r) :
    routeGate r X g ledger ptdfNominalPass y = 0 := by
  classical
  rw [mem_menuRoutes_iff] at hX; dsimp only [routeGate]; cases X
  · exact absurd (Or.inl rfl) hX
  · have hr : ¬ (r = .unscreened ∨ r = .ptdfSupported) := fun h ↦ hX (Or.inr (Or.inl ⟨rfl, h⟩))
    simp only [not_or] at hr; simp [hr.1, hr.2]
  · have hr : ¬ (r = .evidenceSupported ∨ r = .evidenceRouted) :=
      fun h ↦ hX (Or.inr (Or.inr (Or.inl ⟨Or.inl rfl, h⟩)))
    simp [hr]
  · have hr : ¬ (r = .evidenceSupported ∨ r = .evidenceRouted) :=
      fun h ↦ hX (Or.inr (Or.inr (Or.inl ⟨Or.inr rfl, h⟩)))
    simp [hr]
  · have hr : ¬ (r = .evidenceRouted ∨ r = .blindFallback) :=
      fun h ↦ hX (Or.inr (Or.inr (Or.inr ⟨rfl, h⟩)))
    simp only [not_or] at hr; simp [hr.1, hr.2]

/-- Horizon stability of the route gate: `\zeta^{rX}_{gy}` is independent of the award year `y`. -/
theorem routeGate_independent_of_year (y₁ y₂ : 𝒴) :
    routeGate r X g ledger ptdfNominalPass y₁ = routeGate r X g ledger ptdfNominalPass y₂ := rfl

/-- Under `.ptdfSupported`, `.td` opens if and only if `g.isEligible = true` and every
`(y', d) ∈ \mathcal{Y}_g^{\mathrm{op}} × \mathcal{D}_g` has
`ptdfNominalPass g.prov y' d = some true`. -/
theorem routeGate_ptdfSupported_td_eq_one_iff :
    routeGate .ptdfSupported .td g ledger ptdfNominalPass y = 1 ↔
      g.isEligible = true ∧ ∀ y' ∈ operatingHorizon g.energYear, ∀ d ∈ g.dirs.toFinset,
        ptdfNominalPass g.prov y' d = some true := by
  classical
  dsimp only [routeGate]; simp

/-- The `.evidenceRouted` gate dominates the `.evidenceSupported` gate on every route `X`. -/
theorem routeGate_evidenceSupported_le_evidenceRouted_strong :
    routeGate .evidenceSupported X g ledger ptdfNominalPass y ≤
      routeGate .evidenceRouted X g ledger ptdfNominalPass y := by
  classical
  cases X
  · simp
  · dsimp only [routeGate]; simp
  · dsimp only [routeGate]; simp
  · dsimp only [routeGate]; simp
  · have h0 : routeGate .evidenceSupported .nfc g ledger ptdfNominalPass y = 0 := by
      dsimp only [routeGate]; simp
    rw [h0]; exact (routeGate_binary .evidenceRouted .nfc g ledger ptdfNominalPass y).nonneg

/-- On strong non-firm routes (`X = .nfk` or `X = .nfr`), `.evidenceSupported` and `.evidenceRouted`
assign identical route gates. -/
theorem routeGate_evidenceSupported_eq_evidenceRouted_of_strong {X : Route}
    (hX : X = .nfk ∨ X = .nfr) :
    routeGate .evidenceSupported X g ledger ptdfNominalPass y =
      routeGate .evidenceRouted X g ledger ptdfNominalPass y := by
  classical
  dsimp only [routeGate]; rcases hX with rfl | rfl <;> simp

end HorizonStableRouting

/-! ### 3. Priority year and within-province energization queue -/

section EnergizationQueue

/-- Earliest consideration year `p_g(H) = \max\{y_{\min}, t_g - H s_g\}`. -/
def priorityYear (yMin : ℤ) (H : ℕ) (t_gInt : ℤ) (s_g : Bool) : ℤ :=
  max yMin (t_gInt - if s_g then (H : ℤ) else 0)

lemma priorityYear_def (yMin : ℤ) (H : ℕ) (t_gInt : ℤ) (s_g : Bool) :
    priorityYear yMin H t_gInt s_g = max yMin (t_gInt - if s_g then (H : ℤ) else 0) := rfl

@[simp, grind =] lemma priorityYear_false (yMin : ℤ) (H : ℕ) (t_gInt : ℤ) :
    priorityYear yMin H t_gInt false = max yMin t_gInt := by simp [priorityYear_def]

@[simp, grind =] lemma priorityYear_true (yMin : ℤ) (H : ℕ) (t_gInt : ℤ) :
    priorityYear yMin H t_gInt true = max yMin (t_gInt - (H : ℤ)) := by simp [priorityYear_def]

/-- The priority year is always bounded below by `yMin`. -/
theorem le_priorityYear (yMin : ℤ) (H : ℕ) (t_gInt : ℤ) (s_g : Bool) :
    yMin ≤ priorityYear yMin H t_gInt s_g := le_max_left _ _

/-- Whenever `yMin ≤ t_gInt`, the priority year satisfies `p_g(H) ≤ t_gInt`. -/
theorem priorityYear_le_energYear {yMin t_gInt : ℤ} (h : yMin ≤ t_gInt) (H : ℕ) (s_g : Bool) :
    priorityYear yMin H t_gInt s_g ≤ t_gInt := by
  rw [priorityYear_def]; refine max_le h ?_; cases s_g <;> simp

/-- Increasing the priority horizon `H₁ ≤ H₂` never increases `priorityYear`. -/
theorem priorityYear_antitone_horizon (yMin t_gInt : ℤ) (s_g : Bool) {H₁ H₂ : ℕ}
    (hH : H₁ ≤ H₂) : priorityYear yMin H₂ t_gInt s_g ≤ priorityYear yMin H₁ t_gInt s_g := by
  cases s_g
  · simp
  · simp only [priorityYear_true]; exact max_le_max_left _ (sub_le_sub_left (Int.ofNat_le.mpr hH) _)

variable {𝒩 𝒴 ℐ𝒟 : Type*} (yMin : ℤ) (H : ℕ) (yearOf : 𝒴 → ℤ)

/-- Lexicographic within-province energization-queue key `(p_g(H), \bar{b}_g, \mathrm{ID}_g)`. -/
def energizationQueueKey (g : GridApplicant 𝒩 𝒴 ℐ𝒟) : ℤ × ℝ × ℐ𝒟 :=
  (priorityYear yMin H (yearOf g.energYear) g.socialPriority, g.baseRank, g.applicantId)

/-- Within-province strict energization-queue order `i \prec_H j` on
`(p_g(H), \bar{b}_g, \mathrm{ID}_g)`. -/
def energizationQueueLt [LT ℐ𝒟] (i j : GridApplicant 𝒩 𝒴 ℐ𝒟) : Prop :=
  let ki := energizationQueueKey yMin H yearOf i
  let kj := energizationQueueKey yMin H yearOf j
  i.prov = j.prov ∧
    (ki.1 < kj.1 ∨ (ki.1 = kj.1 ∧ (ki.2.1 < kj.2.1 ∨ (ki.2.1 = kj.2.1 ∧ ki.2.2 < kj.2.2))))

lemma energizationQueueLt_iff [LT ℐ𝒟] (i j : GridApplicant 𝒩 𝒴 ℐ𝒟) :
    energizationQueueLt yMin H yearOf i j ↔
      let ki := energizationQueueKey yMin H yearOf i
      let kj := energizationQueueKey yMin H yearOf j
      i.prov = j.prov ∧ (ki.1 < kj.1 ∨ (ki.1 = kj.1 ∧
        (ki.2.1 < kj.2.1 ∨ (ki.2.1 = kj.2.1 ∧ ki.2.2 < kj.2.2)))) := Iff.rfl

/-- Any pair ordered by `energizationQueueLt` belongs to the same province. -/
theorem energizationQueueLt_prov_eq {yMin : ℤ} {H : ℕ} {yearOf : 𝒴 → ℤ} [LT ℐ𝒟]
    {i j : GridApplicant 𝒩 𝒴 ℐ𝒟} (h : energizationQueueLt yMin H yearOf i j) :
    i.prov = j.prov := h.1

/-- `energizationQueueLt` is irreflexive whenever `<` on `ℐ𝒟` is irreflexive. -/
theorem energizationQueueLt_irrefl [LT ℐ𝒟] [Std.Irrefl (· < · : ℐ𝒟 → ℐ𝒟 → Prop)]
    (g : GridApplicant 𝒩 𝒴 ℐ𝒟) : ¬ energizationQueueLt yMin H yearOf g g := by
  rintro ⟨_, h1 | ⟨_, h2 | ⟨_, h3⟩⟩⟩ <;> [exact lt_irrefl _ h1; exact lt_irrefl _ h2;
    exact irrefl_of (· < ·) _ h3]

/-- `energizationQueueLt` is transitive whenever `<` on `ℐ𝒟` is transitive. -/
theorem energizationQueueLt_trans [LT ℐ𝒟] [IsTrans ℐ𝒟 (· < ·)]
    {i j k : GridApplicant 𝒩 𝒴 ℐ𝒟} (hij : energizationQueueLt yMin H yearOf i j)
    (hjk : energizationQueueLt yMin H yearOf j k) :
    energizationQueueLt yMin H yearOf i k := by
  rw [energizationQueueLt_iff] at hij hjk ⊢; refine ⟨hij.1.trans hjk.1, ?_⟩
  rcases hij.2 with h1 | ⟨e1, h2 | ⟨e2, h3⟩⟩
  · rcases hjk.2 with h1' | ⟨e1', _⟩ <;> [exact Or.inl (lt_trans h1 h1'); exact Or.inl (e1' ▸ h1)]
  · rcases hjk.2 with h1' | ⟨e1', h2' | ⟨e2', _⟩⟩
    · exact Or.inl (e1.symm ▸ h1')
    · exact Or.inr ⟨e1.trans e1', Or.inl (lt_trans h2 h2')⟩
    · exact Or.inr ⟨e1.trans e1', Or.inl (e2' ▸ h2)⟩
  · rcases hjk.2 with h1' | ⟨e1', h2' | ⟨e2', h3'⟩⟩
    · exact Or.inl (e1.symm ▸ h1')
    · exact Or.inr ⟨e1.trans e1', Or.inl (e2.symm ▸ h2')⟩
    · exact Or.inr ⟨e1.trans e1', Or.inr ⟨e2.trans e2', trans_of (· < ·) h3 h3'⟩⟩

/-- `energizationQueueLt` defines a strict partial order (`IsStrictOrder`) on applicants. -/
instance instIsStrictOrderEnergizationQueueLt [LT ℐ𝒟] [IsStrictOrder ℐ𝒟 (· < ·)] :
    IsStrictOrder (GridApplicant 𝒩 𝒴 ℐ𝒟) (energizationQueueLt yMin H yearOf) where
  irrefl := energizationQueueLt_irrefl yMin H yearOf
  trans _ _ _ := energizationQueueLt_trans yMin H yearOf

end EnergizationQueue

/-! ### 4. Stage-C awards, pool linearization, queue precedence, and shared pools -/

section StageCFeasibility

variable {𝒢 𝒜 𝒩 𝒴 𝒬 «Σ» ℐ𝒟 : Type*}

/-- Pool-selection and Fortet conjunction-linearization conditions for Stage-C allocations. -/
def IsStageCPoolLinearized (r : AccessMenu) (alloc : StageCAllocation 𝒢 𝒜 𝒩 𝒴 𝒬 «Σ») : Prop :=
  (∀ (g : 𝒢) (p : Pool), alloc.poolSel g p = ∑ X ∈ menuPoolRoutes r p, alloc.routeSel g X) ∧
  (∀ (g : 𝒢) (p : Pool) (y : 𝒴), Optimization.IsBinary (alloc.poolAwardYear g p y)) ∧
  (∀ (g : 𝒢) (p : Pool) (y : 𝒴),
    Optimization.IsConjLinearized (alloc.awardYear g y) (alloc.poolSel g p)
      (alloc.poolAwardYear g p y))

/-- Available pool capacity `K^p_{ny}(x) = \bar{K}^p_{ny} + \sum_a \chi_{ay} \Delta^p_{an} x_a`. -/
def availablePoolCap [Fintype 𝒜] (econ : StageCEconomics 𝒜 𝒩 𝒴)
    (alloc : StageCAllocation 𝒢 𝒜 𝒩 𝒴 𝒬 «Σ») (p : Pool) (n : 𝒩) (y : 𝒴) : ℝ :=
  econ.basePoolCap p n y +
    ∑ a : 𝒜, econ.interAvail a y * econ.capCredit p a n * alloc.intervene a

/-- When all interventions are inactive (`alloc.intervene = 0`), `availablePoolCap` equals the
baseline capacity `\bar{K}^p_{ny}`. -/
theorem availablePoolCap_zero_intervene [Fintype 𝒜] (econ : StageCEconomics 𝒜 𝒩 𝒴)
    (alloc : StageCAllocation 𝒢 𝒜 𝒩 𝒴 𝒬 «Σ») (h0 : alloc.intervene = 0)
    (p : Pool) (n : 𝒩) (y : 𝒴) :
    availablePoolCap econ alloc p n y = econ.basePoolCap p n y := by
  simp [availablePoolCap, h0]

section OrderedYears

variable [Fintype 𝒴] [Preorder 𝒴]

/-- Cumulative awarded capacity `A^X_{gy} = \sum_{\tau \le y} a_{g\tau X}`. -/
noncomputable def cumulAwardCap (alloc : StageCAllocation 𝒢 𝒜 𝒩 𝒴 𝒬 «Σ»)
    (g : 𝒢) (y : 𝒴) (X : Route) : ℝ := by
  classical
  exact ∑ τ ∈ Finset.univ.filter (fun τ ↦ τ ≤ y), alloc.awardCap g τ X

/-- Cumulative active-applicant indicator `E_{gy} = \sum_{\tau \le y} w_{g\tau}`. -/
noncomputable def activeIndicator (alloc : StageCAllocation 𝒢 𝒜 𝒩 𝒴 𝒬 «Σ»)
    (g : 𝒢) (y : 𝒴) : ℝ := by
  classical
  exact ∑ τ ∈ Finset.univ.filter (fun τ ↦ τ ≤ y), alloc.awardYear g τ

/-- Active operational capacity `C^{\mathrm{op}, X}_{gy} = A^X_{gy}`. -/
noncomputable def activeOpCap (alloc : StageCAllocation 𝒢 𝒜 𝒩 𝒴 𝒬 «Σ»)
    (g : 𝒢) (y : 𝒴) (X : Route) : ℝ := cumulAwardCap alloc g y X

@[simp, grind =] lemma activeOpCap_eq_cumulAwardCap (alloc : StageCAllocation 𝒢 𝒜 𝒩 𝒴 𝒬 «Σ»)
    (g : 𝒢) (y : 𝒴) (X : Route) : activeOpCap alloc g y X = cumulAwardCap alloc g y X := rfl

/-- Aggregate active operational capacity `C_{ny\sigma X}` in province `n` and signature `\sigma`.
-/
noncomputable def aggActiveOpCap [Fintype 𝒢] (applicant : 𝒢 → GridApplicant 𝒩 𝒴 ℐ𝒟)
    (sig : 𝒢 → «Σ») (alloc : StageCAllocation 𝒢 𝒜 𝒩 𝒴 𝒬 «Σ»)
    (n : 𝒩) (y : 𝒴) (σ : «Σ») (X : Route) : ℝ := by
  classical
  exact ∑ g ∈ Finset.univ.filter (fun g ↦ (applicant g).prov = n ∧ sig g = σ),
    activeOpCap alloc g y X

/-- Cumulative linearized pool-award indicator `\sum_{\tau \le y} w^p_{g\tau}`. -/
noncomputable def cumulPoolAwardYear (alloc : StageCAllocation 𝒢 𝒜 𝒩 𝒴 𝒬 «Σ»)
    (g : 𝒢) (p : Pool) (y : 𝒴) : ℝ := by
  classical
  exact ∑ τ ∈ Finset.univ.filter (fun τ ↦ τ ≤ y), alloc.poolAwardYear g p τ

/-- Stage-C award feasibility constraints for access menu `r`. -/
noncomputable def IsStageCAwardFeasible (r : AccessMenu) (yearOf : 𝒴 → ℤ)
    (applicant : 𝒢 → GridApplicant 𝒩 𝒴 ℐ𝒟)
    (ledger : 𝒩 → 𝒴 → Direction → Option EvidenceState)
    (ptdfNominalPass : 𝒩 → 𝒴 → Direction → Option Bool)
    (econ : StageCEconomics 𝒜 𝒩 𝒴) (alloc : StageCAllocation 𝒢 𝒜 𝒩 𝒴 𝒬 «Σ») : Prop :=
  (∀ (g : 𝒢) (X : Route), Optimization.IsBinary (alloc.routeSel g X)) ∧
  (∀ (g : 𝒢) (y : 𝒴), Optimization.IsBinary (alloc.awardYear g y)) ∧
  (∀ (g : 𝒢) (y : 𝒴) (X : Route), 0 ≤ alloc.awardCap g y X) ∧
  (∀ g : 𝒢, ∑ X ∈ menuRoutes r, alloc.routeSel g X = ∑ y : 𝒴, alloc.awardYear g y) ∧
  (∀ g : 𝒢, ∑ y : 𝒴, alloc.awardYear g y ≤ 1) ∧
  (∀ (g : 𝒢) (X : Route), X ∉ menuRoutes r → alloc.routeSel g X = 0) ∧
  (∀ (g : 𝒢) (y : 𝒴),
    ∑ X ∈ menuRoutes r, alloc.awardCap g y X = (applicant g).req * alloc.awardYear g y) ∧
  (∀ (g : 𝒢) (y : 𝒴) (X : Route), X ∉ menuRoutes r → alloc.awardCap g y X = 0) ∧
  (∀ (g : 𝒢) (y : 𝒴) (X : Route),
    alloc.awardCap g y X ≤ (applicant g).req * alloc.routeSel g X) ∧
  (∀ (g : 𝒢) (y : 𝒴), ∀ X ∈ menuPoolRoutes r .nonFirm,
    alloc.awardCap g y X ≤
      (applicant g).req * routeGate r X (applicant g) ledger ptdfNominalPass y) ∧
  (∀ (g : 𝒢) (y : 𝒴),
    ¬ (priorityYear econ.minYear econ.horizon (yearOf (applicant g).energYear)
          (applicant g).socialPriority ≤ yearOf y ∧
        yearOf y ≤ yearOf (applicant g).energYear) →
      alloc.awardYear g y = 0)

private lemma sum_eq_one_imp_eq_zero_of_ne {α : Type*} {s : Finset α} {f : α → ℝ}
    (hnonneg : ∀ x ∈ s, 0 ≤ f x) (hsum : ∑ x ∈ s, f x ≤ 1)
    {x₀ : α} (hx₀ : x₀ ∈ s) (hfx₀ : f x₀ = 1) {x : α} (hx : x ∈ s) (hne : x ≠ x₀) :
    f x = 0 := by
  classical
  have hle : f x₀ + f x ≤ ∑ y ∈ s, f y := by
    have hsub : ({x₀, x} : Finset α) ⊆ s := fun y hy ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl <;> assumption
    have hle' := Finset.sum_le_sum_of_subset_of_nonneg hsub fun y hy _ ↦ hnonneg y hy
    rwa [Finset.sum_pair hne.symm] at hle'
  linarith [hnonneg x hx]

section AwardConsequences

variable {r : AccessMenu} {yearOf : 𝒴 → ℤ} {applicant : 𝒢 → GridApplicant 𝒩 𝒴 ℐ𝒟}
  {ledger : 𝒩 → 𝒴 → Direction → Option EvidenceState}
  {ptdfNominalPass : 𝒩 → 𝒴 → Direction → Option Bool}
  {econ : StageCEconomics 𝒜 𝒩 𝒴} {alloc : StageCAllocation 𝒢 𝒜 𝒩 𝒴 𝒬 «Σ»}

/-- Under `IsStageCAwardFeasible`, awarded capacity satisfies
`a_{gyX} = R_g * \delta_{gX} * w_{gy}` everywhere and vanishes off `\mathcal{X}^r`. -/
theorem awardCap_eq_mul_of_feasible
    (hfeas : IsStageCAwardFeasible r yearOf applicant ledger ptdfNominalPass econ alloc)
    (g : 𝒢) (y : 𝒴) (X : Route) :
    alloc.awardCap g y X = (applicant g).req * alloc.routeSel g X * alloc.awardYear g y ∧
      (X ∉ menuRoutes r → alloc.awardCap g y X = 0) := by
  rcases hfeas with ⟨hbinδ, hbinw, ha0, hsumEq, hsumw1, hδOff, hsumA, haOff, haLeδ, _, _⟩
  refine ⟨?_, haOff g y X⟩
  by_cases hXmem : X ∈ menuRoutes r
  · rcases hbinw g y with hw0 | hw1
    · have hsum0 : ∑ X' ∈ menuRoutes r, alloc.awardCap g y X' = 0 := by
        rw [hsumA g y, hw0, mul_zero]
      rw [(Finset.sum_eq_zero_iff_of_nonneg fun X' _ ↦ ha0 g y X').mp hsum0 X hXmem, hw0, mul_zero]
    · rcases hbinδ g X with hδ0 | hδ1
      · rw [le_antisymm (by simpa [hδ0] using haLeδ g y X) (ha0 g y X), hδ0, mul_zero, zero_mul]
      · have hsumδ1 : ∑ X' ∈ menuRoutes r, alloc.routeSel g X' ≤ 1 := by
          rw [hsumEq g]; exact hsumw1 g
        have haOtherZero : ∀ X' ∈ menuRoutes r, X' ≠ X → alloc.awardCap g y X' = 0 := by
          intro X' h' hne
          have hδ' := sum_eq_one_imp_eq_zero_of_ne (fun X'' _ ↦ (hbinδ g X'').nonneg)
            hsumδ1 hXmem hδ1 h' hne
          exact le_antisymm (by simpa [hδ'] using haLeδ g y X') (ha0 g y X')
        have hsumSingle := Finset.sum_eq_single X
          (fun X' h' hne ↦ haOtherZero X' h' hne) fun hnot ↦ absurd hXmem hnot
        have haEq : alloc.awardCap g y X = (applicant g).req := by
          rw [← hsumSingle, hsumA g y, hw1, mul_one]
        rw [haEq, hδ1, hw1, mul_one, mul_one]
  · rw [haOff g y X hXmem, hδOff g X hXmem, mul_zero, zero_mul]

/-- An applicant's cumulative active indicator `E_{gy} = \sum_{\tau \le y} w_{g\tau}` is binary. -/
theorem activeIndicator_binary
    (hfeas : IsStageCAwardFeasible r yearOf applicant ledger ptdfNominalPass econ alloc)
    (g : 𝒢) (y : 𝒴) : Optimization.IsBinary (activeIndicator alloc g y) := by
  classical
  have hbin := hfeas.2.1 g; have hsum := hfeas.2.2.2.2.1 g
  by_cases hex : ∃ τ ∈ Finset.univ.filter (fun τ ↦ τ ≤ y), alloc.awardYear g τ = 1
  · rcases hex with ⟨τ₀, hτ₀, hw1⟩
    have hle1 : activeIndicator alloc g y ≤ 1 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun τ _ _ ↦ (hbin τ).nonneg).trans hsum
    have hge1 : 1 ≤ activeIndicator alloc g y := by
      simpa [activeIndicator, hw1] using Finset.single_le_sum (fun τ _ ↦ (hbin τ).nonneg) hτ₀
    exact Or.inr (le_antisymm hle1 hge1)
  · push Not at hex
    exact Or.inl (Finset.sum_eq_zero fun τ hτ ↦ (hbin τ).eq_zero_of_ne_one (hex τ hτ))

/-- No awarded MW is simultaneously counted on firm access and the fallback route:
`A^{\FA}_{gy} * A^{\NFC}_{gy} = 0`. -/
theorem cumulAwardCap_fa_mul_nfc_eq_zero
    (hfeas : IsStageCAwardFeasible r yearOf applicant ledger ptdfNominalPass econ alloc)
    (g : 𝒢) (y : 𝒴) :
    cumulAwardCap alloc g y .fa * cumulAwardCap alloc g y .nfc = 0 := by
  classical
  rcases hfeas with ⟨hbinδ, _, ha0, hsumEq, hsumw1, _, _, haOff, haLeδ, _, _⟩
  by_cases hnfc : .nfc ∈ menuRoutes r
  · have hdisj : ({Route.fa, Route.nfc} : Finset Route) ⊆ menuRoutes r := fun X hX ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hX
      rcases hX with rfl | rfl <;> [exact fa_mem_menuRoutes r; exact hnfc]
    have hpair : alloc.routeSel g .fa + alloc.routeSel g .nfc ≤ 1 := by
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hdisj fun X _ _ ↦ (hbinδ g X).nonneg
      rw [Finset.sum_pair (by decide), hsumEq g] at hle; exact hle.trans (hsumw1 g)
    have hzero : alloc.routeSel g .fa = 0 ∨ alloc.routeSel g .nfc = 0 := by
      rcases hbinδ g .fa with hfa0 | hfa1
      · exact Or.inl hfa0
      · rcases hbinδ g .nfc with hnfc0 | hnfc1 <;> [exact Or.inr hnfc0; (exfalso; linarith)]
    rcases hzero with hfa0 | hnfc0
    · simp [cumulAwardCap, fun τ ↦ le_antisymm (by simpa [hfa0] using haLeδ g τ .fa)
        (ha0 g τ .fa)]
    · simp [cumulAwardCap, fun τ ↦ le_antisymm (by simpa [hnfc0] using haLeδ g τ .nfc)
        (ha0 g τ .nfc)]
  · simp [cumulAwardCap, fun τ ↦ haOff g τ .nfc hnfc]

/-- Under `IsStageCAwardFeasible` and `IsStageCPoolLinearized`, each pool indicator `\Delta^p_g`
is binary and `\Delta^F_g + \Delta^N_g \le 1`. -/
theorem poolSel_binary_and_sum_le_one
    (hfeas : IsStageCAwardFeasible r yearOf applicant ledger ptdfNominalPass econ alloc)
    (hlin : IsStageCPoolLinearized r alloc) (g : 𝒢) :
    (∀ p : Pool, Optimization.IsBinary (alloc.poolSel g p)) ∧
      alloc.poolSel g .firm + alloc.poolSel g .nonFirm ≤ 1 := by
  rcases hfeas with ⟨hbinδ, _, _, hsumEq, hsumw1, _⟩; rcases hlin with ⟨hpool, _, _⟩
  have hsumδ1 : ∑ X ∈ menuRoutes r, alloc.routeSel g X ≤ 1 := by rw [hsumEq g]; exact hsumw1 g
  have hsumPools : alloc.poolSel g .firm + alloc.poolSel g .nonFirm =
      ∑ X ∈ menuRoutes r, alloc.routeSel g X := by
    rw [hpool g .firm, hpool g .nonFirm, ← Finset.sum_union (menuPoolRoutes_disjoint r),
      menuPoolRoutes_union]
  refine ⟨fun p ↦ ?_, hsumPools.le.trans hsumδ1⟩
  rw [hpool g p]
  by_cases hex : ∃ X ∈ menuPoolRoutes r p, alloc.routeSel g X = 1
  · rcases hex with ⟨X₀, hX₀, hδ1⟩
    have hle1 : ∑ X ∈ menuPoolRoutes r p, alloc.routeSel g X ≤ 1 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (menuPoolRoutes_subset r p)
        fun X _ _ ↦ (hbinδ g X).nonneg).trans hsumδ1
    have hge1 : 1 ≤ ∑ X ∈ menuPoolRoutes r p, alloc.routeSel g X := by
      simpa [hδ1] using Finset.single_le_sum (fun X _ ↦ (hbinδ g X).nonneg) hX₀
    exact Or.inr (le_antisymm hle1 hge1)
  · push Not at hex
    exact Or.inl (Finset.sum_eq_zero fun X hX ↦ (hbinδ g X).eq_zero_of_ne_one (hex X hX))

/-- Exactness of the pool-award linearization: `w^p_{gy} = w_{gy} * \Delta^p_g`. -/
theorem poolAwardYear_eq_mul
    (hfeas : IsStageCAwardFeasible r yearOf applicant ledger ptdfNominalPass econ alloc)
    (hlin : IsStageCPoolLinearized r alloc) (g : 𝒢) (p : Pool) (y : 𝒴) :
    alloc.poolAwardYear g p y = alloc.awardYear g y * alloc.poolSel g p :=
  (Optimization.isConjLinearized_iff_eq_mul (hfeas.2.1 g y)
    ((poolSel_binary_and_sum_le_one hfeas hlin g).1 p) (hlin.2.1 g p y)).mp (hlin.2.2 g p y)

end AwardConsequences

/-- Separate per-pool queue-precedence constraints for an arbitrary precedence relation `prec`. -/
noncomputable def IsStageCPrecedenceFeasible (prec : 𝒢 → 𝒢 → Prop)
    (alloc : StageCAllocation 𝒢 𝒜 𝒩 𝒴 𝒬 «Σ») : Prop :=
  ∀ (i j : 𝒢), prec i j → ∀ (p : Pool) (y : 𝒴),
    cumulPoolAwardYear alloc j p y ≤ cumulPoolAwardYear alloc i p y + 1 - alloc.poolSel i p

/-- Monotonicity of award years among selected applicants in the same pool: if `prec i j` and
both `i` and `j` are selected in pool `p` with award years `y_i` and `y_j`, then `y_i \le y_j`. -/
theorem award_year_mono_of_precedence
    {r : AccessMenu} {yearOf : 𝒴 → ℤ} {applicant : 𝒢 → GridApplicant 𝒩 𝒴 ℐ𝒟}
    {ledger : 𝒩 → 𝒴 → Direction → Option EvidenceState}
    {ptdfNominalPass : 𝒩 → 𝒴 → Direction → Option Bool}
    {econ : StageCEconomics 𝒜 𝒩 𝒴} {alloc : StageCAllocation 𝒢 𝒜 𝒩 𝒴 𝒬 «Σ»}
    {prec : 𝒢 → 𝒢 → Prop}
    (hfeas : IsStageCAwardFeasible r yearOf applicant ledger ptdfNominalPass econ alloc)
    (hlin : IsStageCPoolLinearized r alloc) (hprec : IsStageCPrecedenceFeasible prec alloc)
    {i j : 𝒢} (hij : prec i j) {p : Pool} (hiPool : alloc.poolSel i p = 1)
    (hjPool : alloc.poolSel j p = 1) {y_i y_j : 𝒴}
    (hiYear : alloc.awardYear i y_i = 1) (hjYear : alloc.awardYear j y_j = 1) :
    y_i ≤ y_j := by
  classical
  by_contra hnot
  have hprecAt := hprec i j hij p y_j
  have hwjge : 1 ≤ cumulPoolAwardYear alloc j p y_j := by
    dsimp only [cumulPoolAwardYear]
    have hmem : y_j ∈ Finset.univ.filter (fun τ ↦ τ ≤ y_j) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
    have hsingle := Finset.single_le_sum (fun τ _ ↦ (hlin.2.1 j p τ).nonneg) hmem
    have hval : alloc.poolAwardYear j p y_j = 1 := by
      rw [poolAwardYear_eq_mul hfeas hlin, hjYear, hjPool, mul_one]
    linarith
  have hsumi0 : cumulPoolAwardYear alloc i p y_j = 0 := by
    dsimp only [cumulPoolAwardYear]; refine Finset.sum_eq_zero fun τ hτ ↦ ?_
    have hwτ := sum_eq_one_imp_eq_zero_of_ne (fun τ' _ ↦ (hfeas.2.1 i τ').nonneg)
      (hfeas.2.2.2.2.1 i) (Finset.mem_univ y_i) hiYear (Finset.mem_univ τ)
      fun heq ↦ hnot (heq ▸ (Finset.mem_filter.mp hτ).2)
    rw [poolAwardYear_eq_mul hfeas hlin, hwτ, zero_mul]
  rw [hsumi0, hiPool] at hprecAt; linarith

/-- If predecessor `i` is not selected in pool `p` (`\Delta_i^p = 0`), the precedence constraint
has `1` slack (`\sum_{\tau \le y} w^p_{i\tau} + 1 - \Delta_i^p = 1`) and holds automatically. -/
theorem precedence_ineq_of_poolSel_eq_zero
    {r : AccessMenu} {yearOf : 𝒴 → ℤ} {applicant : 𝒢 → GridApplicant 𝒩 𝒴 ℐ𝒟}
    {ledger : 𝒩 → 𝒴 → Direction → Option EvidenceState}
    {ptdfNominalPass : 𝒩 → 𝒴 → Direction → Option Bool}
    {econ : StageCEconomics 𝒜 𝒩 𝒴} {alloc : StageCAllocation 𝒢 𝒜 𝒩 𝒴 𝒬 «Σ»}
    (hfeas : IsStageCAwardFeasible r yearOf applicant ledger ptdfNominalPass econ alloc)
    (hlin : IsStageCPoolLinearized r alloc)
    {i : 𝒢} {p : Pool} (hiPool : alloc.poolSel i p = 0) (j : 𝒢) (y : 𝒴) :
    cumulPoolAwardYear alloc i p y + 1 - alloc.poolSel i p = 1 ∧
      cumulPoolAwardYear alloc j p y ≤
        cumulPoolAwardYear alloc i p y + 1 - alloc.poolSel i p := by
  classical
  have hsumi0 : cumulPoolAwardYear alloc i p y = 0 := by
    dsimp only [cumulPoolAwardYear]
    exact Finset.sum_eq_zero fun τ _ ↦ by rw [poolAwardYear_eq_mul hfeas hlin, hiPool, mul_zero]
  have hrhs : cumulPoolAwardYear alloc i p y + 1 - alloc.poolSel i p = 1 := by
    rw [hsumi0, hiPool]; ring
  refine ⟨hrhs, ?_⟩; rw [hrhs]
  have hle1 : cumulPoolAwardYear alloc j p y ≤
      ∑ τ ∈ Finset.univ.filter (fun τ ↦ τ ≤ y), alloc.awardYear j τ := by
    dsimp only [cumulPoolAwardYear]; refine Finset.sum_le_sum fun τ _ ↦ ?_
    rw [poolAwardYear_eq_mul hfeas hlin]
    exact mul_le_of_le_one_right (hfeas.2.1 j τ).nonneg
      ((poolSel_binary_and_sum_le_one hfeas hlin j).1 p).le_one
  have hle2 : ∑ τ ∈ Finset.univ.filter (fun τ ↦ τ ≤ y), alloc.awardYear j τ ≤
      ∑ τ : 𝒴, alloc.awardYear j τ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun τ _ _ ↦ (hfeas.2.1 j τ).nonneg
  exact (hle1.trans hle2).trans (hfeas.2.2.2.2.1 j)

/-- Stage-C shared pool-capacity feasibility. -/
noncomputable def IsStageCPoolFeasible [Fintype 𝒢] [Fintype 𝒜]
    (r : AccessMenu) (applicant : 𝒢 → GridApplicant 𝒩 𝒴 ℐ𝒟)
    (econ : StageCEconomics 𝒜 𝒩 𝒴) (alloc : StageCAllocation 𝒢 𝒜 𝒩 𝒴 𝒬 «Σ») : Prop := by
  classical
  exact ∀ (p : Pool) (n : 𝒩) (y : 𝒴),
    ∑ g ∈ Finset.univ.filter (fun g ↦ (applicant g).prov = n),
      ∑ X ∈ menuPoolRoutes r p, cumulAwardCap alloc g y X ≤
        availablePoolCap econ alloc p n y

/-- Summing `aggActiveOpCap` over all signatures `\sigma` equals the provincial sum of cumulative
awarded capacities `cumulAwardCap`. -/
theorem sum_aggActiveOpCap_eq_sum_cumulAwardCap [Fintype 𝒢] [Fintype «Σ»] [DecidableEq 𝒩]
    (applicant : 𝒢 → GridApplicant 𝒩 𝒴 ℐ𝒟) (sig : 𝒢 → «Σ»)
    (alloc : StageCAllocation 𝒢 𝒜 𝒩 𝒴 𝒬 «Σ») (n : 𝒩) (y : 𝒴) (X : Route) :
    ∑ σ : «Σ», aggActiveOpCap applicant sig alloc n y σ X =
      ∑ g ∈ Finset.univ.filter (fun g ↦ (applicant g).prov = n),
        cumulAwardCap alloc g y X := by
  classical
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ.filter (fun g : 𝒢 ↦ (applicant g).prov = n))
    (t := (Finset.univ : Finset «Σ»)) (g := sig) (fun _ _ ↦ Finset.mem_univ _)
    fun g ↦ cumulAwardCap alloc g y X
  rw [← hfib]; refine Finset.sum_congr rfl fun σ _ ↦ ?_; dsimp only [aggActiveOpCap]
  refine Finset.sum_congr (Finset.ext fun g ↦ by simp) fun g _ ↦
    activeOpCap_eq_cumulAwardCap alloc g y X

end OrderedYears

end StageCFeasibility

/-! ### 5. Route deliverability -/

section Deliverability

variable {𝒩 𝒴 𝒬 : Type*}
variable (zSub zRep : 𝒩 → 𝒴 → Direction → 𝒬 → Fin 168 → ℝ)
  (δC : ℝ) (n : 𝒩) (y : 𝒴) (q : 𝒬) (k : Fin 168) (d : Direction)

/-- Directional Stage-C route deliverability `\alpha^d_{nyqk,X}`. -/
def routeDeliverability : Route → ℝ
  | .fa => 1 | .td => 1 - zSub n y d q k | .nfk => 1 - zSub n y d q k
  | .nfr => 1 - zRep n y d q k | .nfc => δC

@[simp, grind =] lemma routeDeliverability_fa :
    routeDeliverability zSub zRep δC n y q k d .fa = 1 := rfl
@[simp, grind =] lemma routeDeliverability_td :
    routeDeliverability zSub zRep δC n y q k d .td = 1 - zSub n y d q k := rfl
@[simp, grind =] lemma routeDeliverability_nfk :
    routeDeliverability zSub zRep δC n y q k d .nfk = 1 - zSub n y d q k := rfl
@[simp, grind =] lemma routeDeliverability_nfr :
    routeDeliverability zSub zRep δC n y q k d .nfr = 1 - zRep n y d q k := rfl
@[simp, grind =] lemma routeDeliverability_nfc :
    routeDeliverability zSub zRep δC n y q k d .nfc = δC := rfl

/-- When `zSub` and `zRep` are binary (`{0, 1}`) and `\delta_C \in [0, 1]`, route deliverability
always lies in `[0, 1]`. -/
theorem routeDeliverability_mem_Icc
    {zSub zRep : 𝒩 → 𝒴 → Direction → 𝒬 → Fin 168 → ℝ} {δC : ℝ}
    {n : 𝒩} {y : 𝒴} {q : 𝒬} {k : Fin 168} {d : Direction}
    (hzSub : Optimization.IsBinary (zSub n y d q k))
    (hzRep : Optimization.IsBinary (zRep n y d q k))
    (hδ : δC ∈ Set.Icc (0 : ℝ) 1) (X : Route) :
    routeDeliverability zSub zRep δC n y q k d X ∈ Set.Icc (0 : ℝ) 1 := by
  cases X
  · exact ⟨zero_le_one, le_rfl⟩
  · exact hzSub.one_sub.mem_Icc
  · exact hzSub.one_sub.mem_Icc
  · exact hzRep.one_sub.mem_Icc
  · exact hδ

end Deliverability

/-! ### 6. Operating recourse, billing terms, objectives, and backlog -/

section RecourseAndObjectives

variable {𝒢 𝒜 𝒩 𝒴 𝒬 «Σ» ℐ𝒟 : Type*}

/-- Directional deliverable capacity
`D^d_{nyqk\sigma} = \sum_{X \in \mathcal{X}^r} \alpha^d_{nyqk,X} C_{ny\sigma X}` for menu `r`. -/
noncomputable def deliverableCapacity [Fintype 𝒢] [Fintype 𝒴] [Preorder 𝒴]
    (r : AccessMenu) (zSub zRep : 𝒩 → 𝒴 → Direction → 𝒬 → Fin 168 → ℝ) (δC : ℝ)
    (applicant : 𝒢 → GridApplicant 𝒩 𝒴 ℐ𝒟) (sig : 𝒢 → «Σ»)
    (alloc : StageCAllocation 𝒢 𝒜 𝒩 𝒴 𝒬 «Σ»)
    (n : 𝒩) (y : 𝒴) (q : 𝒬) (k : Fin 168) (σ : «Σ») (d : Direction) : ℝ :=
  ∑ X ∈ menuRoutes r,
    routeDeliverability zSub zRep δC n y q k d X * aggActiveOpCap applicant sig alloc n y σ X

/-- Static-signature operating recourse bounds `0 \le u^d_{nyqk\sigma} \le
\varphi_{nyqk\sigma} D^d_{nyqk\sigma}`. -/
noncomputable def IsStaticRecourseFeasible [Fintype 𝒢] [Fintype 𝒴] [Preorder 𝒴]
    (r : AccessMenu) (zSub zRep : 𝒩 → 𝒴 → Direction → 𝒬 → Fin 168 → ℝ) (δC : ℝ)
    (applicant : 𝒢 → GridApplicant 𝒩 𝒴 ℐ𝒟) (sig : 𝒢 → «Σ»)
    (availFactor : 𝒩 → 𝒴 → 𝒬 → Fin 168 → «Σ» → ℝ)
    (alloc : StageCAllocation 𝒢 𝒜 𝒩 𝒴 𝒬 «Σ») : Prop :=
  ∀ (n : 𝒩) (y : 𝒴) (q : 𝒬) (k : Fin 168) (σ : «Σ») (d : Direction),
    0 ≤ alloc.staticServed n y q k σ d ∧
      alloc.staticServed n y q k σ d ≤
        availFactor n y q k σ *
          deliverableCapacity r zSub zRep δC applicant sig alloc n y q k σ d

/-- Annual fixed service and firm contracted-capacity bill `\Psi^{\mathrm{fix},r}`. -/
noncomputable def fixedServiceBill [Fintype 𝒢] [Fintype 𝒴] [Preorder 𝒴]
    (applicant : 𝒢 → GridApplicant 𝒩 𝒴 ℐ𝒟) (econ : StageCEconomics 𝒜 𝒩 𝒴)
    (alloc : StageCAllocation 𝒢 𝒜 𝒩 𝒴 𝒬 «Σ») : ℝ :=
  ∑ g : 𝒢, ∑ y : 𝒴, econ.discount y *
    (econ.fixedCharge (applicant g).prov y * activeIndicator alloc g y +
      econ.firmContractCharge (applicant g).prov y * activeOpCap alloc g y .fa)

/-- Repaired-route premium `\Pi^{R,r} = \lambda_R^r \sum_{g,y} \varrho_y \tau^{\mathrm{MWc}}_{n(g)y}
a_{gy,\NFR}`. -/
def repairedRoutePremium [Fintype 𝒢] [Fintype 𝒴]
    (applicant : 𝒢 → GridApplicant 𝒩 𝒴 ℐ𝒟) (econ : StageCEconomics 𝒜 𝒩 𝒴)
    (alloc : StageCAllocation 𝒢 𝒜 𝒩 𝒴 𝒬 «Σ») : ℝ :=
  econ.repairPremiumRate * ∑ g : 𝒢, ∑ y : 𝒴,
    econ.discount y * econ.firmContractCharge (applicant g).prov y * alloc.awardCap g y .nfr

/-- When no `\NFR` capacity is awarded, the repaired-route premium `\Pi^{R,r}` vanishes. -/
theorem repairedRoutePremium_eq_zero_of_no_nfr [Fintype 𝒢] [Fintype 𝒴]
    (applicant : 𝒢 → GridApplicant 𝒩 𝒴 ℐ𝒟) (econ : StageCEconomics 𝒜 𝒩 𝒴)
    (alloc : StageCAllocation 𝒢 𝒜 𝒩 𝒴 𝒬 «Σ») (hno : ∀ g y, alloc.awardCap g y .nfr = 0) :
    repairedRoutePremium applicant econ alloc = 0 := by
  simp [repairedRoutePremium, hno]

/-- Fallback cost adjustment `\Pi^{C,r} = (s_C^{\mathrm{cost}} - 1) \sum_{g,y} \varrho_y
\tau^{\mathrm{MWc}}_{n(g)y} C^{\mathrm{op},\NFC}_{gy}`. -/
noncomputable def fallbackCostAdjustment [Fintype 𝒢] [Fintype 𝒴] [Preorder 𝒴]
    (applicant : 𝒢 → GridApplicant 𝒩 𝒴 ℐ𝒟) (econ : StageCEconomics 𝒜 𝒩 𝒴)
    (alloc : StageCAllocation 𝒢 𝒜 𝒩 𝒴 𝒬 «Σ») : ℝ :=
  (econ.fallbackCostScale - 1) * ∑ g : 𝒢, ∑ y : 𝒴,
    econ.discount y * econ.firmContractCharge (applicant g).prov y * activeOpCap alloc g y .nfc

/-- When `s_C^{\mathrm{cost}} = 1` (`econ.fallbackCostScale = 1`), `\Pi^{C,r}` vanishes. -/
theorem fallbackCostAdjustment_eq_zero_of_scale_one [Fintype 𝒢] [Fintype 𝒴] [Preorder 𝒴]
    (applicant : 𝒢 → GridApplicant 𝒩 𝒴 ℐ𝒟) (econ : StageCEconomics 𝒜 𝒩 𝒴)
    (alloc : StageCAllocation 𝒢 𝒜 𝒩 𝒴 𝒬 «Σ») (h1 : econ.fallbackCostScale = 1) :
    fallbackCostAdjustment applicant econ alloc = 0 := by
  simp [fallbackCostAdjustment, h1]

/-- Experiment-Set-I policy-package objective scalarization `J_{\mathrm{PP}}^r`. -/
noncomputable def policyPackageObjective [Fintype 𝒢] [Fintype 𝒴] [Preorder 𝒴]
    (applicant : 𝒢 → GridApplicant 𝒩 𝒴 ℐ𝒟) (econ : StageCEconomics 𝒜 𝒩 𝒴)
    (alloc : StageCAllocation 𝒢 𝒜 𝒩 𝒴 𝒬 «Σ»)
    (capex recourseCost projectVal connScore slackPenalty : ℝ) : ℝ :=
  capex + fixedServiceBill applicant econ alloc + econ.recWeight * recourseCost +
    repairedRoutePremium applicant econ alloc + fallbackCostAdjustment applicant econ alloc -
    econ.valWeight * projectVal - econ.connWeight * connScore + slackPenalty

/-- Experiment-Set-II target-free objective scalarization `J_{\mathrm{TF}}^r`. -/
noncomputable def targetFreeObjective [Fintype 𝒢] [Fintype 𝒴] [Preorder 𝒴]
    (applicant : 𝒢 → GridApplicant 𝒩 𝒴 ℐ𝒟) (econ : StageCEconomics 𝒜 𝒩 𝒴)
    (alloc : StageCAllocation 𝒢 𝒜 𝒩 𝒴 𝒬 «Σ»)
    (capex recourseCost projectVal : ℝ) : ℝ :=
  capex + fixedServiceBill applicant econ alloc + econ.recWeight * recourseCost +
    repairedRoutePremium applicant econ alloc + fallbackCostAdjustment applicant econ alloc -
    econ.valWeight * projectVal

/-- When `\lambda_{\mathrm{conn}} = 0` and `\Pi^{\mathrm{slack},r} = 0`, `J_{\mathrm{TF}}^r`
coincides with `J_{\mathrm{PP}}^r`. -/
theorem targetFreeObjective_eq_policyPackageObjective_of_zero_terminal_slack
    [Fintype 𝒢] [Fintype 𝒴] [Preorder 𝒴]
    (applicant : 𝒢 → GridApplicant 𝒩 𝒴 ℐ𝒟) (econ : StageCEconomics 𝒜 𝒩 𝒴)
    (alloc : StageCAllocation 𝒢 𝒜 𝒩 𝒴 𝒬 «Σ»)
    (capex recourseCost projectVal connScore : ℝ) (hconn : econ.connWeight = 0) :
    targetFreeObjective applicant econ alloc capex recourseCost projectVal =
      policyPackageObjective applicant econ alloc capex recourseCost projectVal connScore 0 := by
  simp [targetFreeObjective, policyPackageObjective, hconn]

/-- Post-energization backlog exposure `B^r = \sum_{g, y \ge t_g} (R_g - \sum_X A^X_{gy})`. -/
noncomputable def backlogExposure [Fintype 𝒢] [Fintype 𝒴] [Preorder 𝒴]
    (r : AccessMenu) (applicant : 𝒢 → GridApplicant 𝒩 𝒴 ℐ𝒟)
    (alloc : StageCAllocation 𝒢 𝒜 𝒩 𝒴 𝒬 «Σ») : ℝ := by
  classical
  exact ∑ g : 𝒢, ∑ y ∈ operatingHorizon (applicant g).energYear,
    ((applicant g).req - ∑ X ∈ menuRoutes r, cumulAwardCap alloc g y X)

/-- Backlog-relief index `\mathrm{BRI}^r = (B^{\mathrm{firm}} - B^r) /
(B^{\mathrm{firm}} - B^{\mathrm{un}})`. -/
noncomputable def backlogReliefIndex (bFirm bUn bMenu : ℝ) : ℝ :=
  (bFirm - bMenu) / (bFirm - bUn)

/-- Pre-energization award-year invariance of backlog: under `IsStageCAwardFeasible`, whenever
every award occurs at or before the applicant's energization year (`w_{g\tau} = 1 → \tau \le t_g`),
`backlogExposure` depends only on whether each applicant is accepted (`\sum_\tau w_{g\tau}`),
not on which pre-energization year `\tau \le t_g` was chosen. -/
theorem backlogExposure_eq_sum_accepted [Fintype 𝒢] [Fintype 𝒴] [Preorder 𝒴]
    {r : AccessMenu} {yearOf : 𝒴 → ℤ} {applicant : 𝒢 → GridApplicant 𝒩 𝒴 ℐ𝒟}
    {ledger : 𝒩 → 𝒴 → Direction → Option EvidenceState}
    {ptdfNominalPass : 𝒩 → 𝒴 → Direction → Option Bool}
    {econ : StageCEconomics 𝒜 𝒩 𝒴} {alloc : StageCAllocation 𝒢 𝒜 𝒩 𝒴 𝒬 «Σ»}
    (hfeas : IsStageCAwardFeasible r yearOf applicant ledger ptdfNominalPass econ alloc)
    (hpre : ∀ (g : 𝒢) (τ : 𝒴), alloc.awardYear g τ = 1 → τ ≤ (applicant g).energYear) :
    backlogExposure r applicant alloc =
      ∑ g : 𝒢, ∑ _ ∈ operatingHorizon (applicant g).energYear,
        (applicant g).req * (1 - ∑ τ : 𝒴, alloc.awardYear g τ) := by
  classical
  dsimp only [backlogExposure]
  refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun y hy ↦ ?_
  have hty : (applicant g).energYear ≤ y := (mem_operatingHorizon_iff _ _).mp hy
  have hswap : ∑ X ∈ menuRoutes r, cumulAwardCap alloc g y X =
      ∑ τ ∈ Finset.univ.filter (fun τ : 𝒴 ↦ τ ≤ y),
        ∑ X ∈ menuRoutes r, alloc.awardCap g τ X := by
    dsimp only [cumulAwardCap]; exact Finset.sum_comm
  have hsum_filter : ∑ τ ∈ Finset.univ.filter (fun τ : 𝒴 ↦ τ ≤ y), alloc.awardYear g τ =
      ∑ τ : 𝒴, alloc.awardYear g τ := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun τ _ hnot ↦ ?_
    rcases hfeas.2.1 g τ with h0 | h1
    · exact h0
    · exfalso; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hpre g τ h1).trans hty⟩)
  rw [hswap, Finset.sum_congr rfl fun τ _ ↦ hfeas.2.2.2.2.2.2.1 g τ, ← Finset.mul_sum,
    hsum_filter]
  ring

/-- Target-free mechanism equivalence on route gates: whenever an applicant `g` has no strong
evidence-supported route (`supportedRoute ledger g = none`), `.evidenceRouted` and
`.blindFallback` assign identical route gates for every contractual route `X`. -/
theorem routeGate_evidenceRouted_eq_blindFallback_of_no_strong_route
    [Fintype 𝒴] [Preorder 𝒴] (X : Route) (g : GridApplicant 𝒩 𝒴 ℐ𝒟)
    (ledger : 𝒩 → 𝒴 → Direction → Option EvidenceState)
    (ptdfNominalPass : 𝒩 → 𝒴 → Direction → Option Bool) (y : 𝒴)
    (hnone : supportedRoute ledger g = none) :
    routeGate .evidenceRouted X g ledger ptdfNominalPass y =
      routeGate .blindFallback X g ledger ptdfNominalPass y := by
  classical
  cases X
  · rfl
  · dsimp only [routeGate]; simp
  · dsimp only [routeGate]; simp [hnone]
  · dsimp only [routeGate]; simp [hnone]
  · dsimp only [routeGate]; dsimp only [routedRoute]; simp [hnone]

end RecourseAndObjectives

/-! ### 7. Non-vacuity and separation witnesses -/

section Witnesses

private def witnessApps : Fin 2 → GridApplicant Unit (Fin 2) ℕ
  | 0 => ⟨(), 100, 0, some 1, .unidir .imp, false, 1, 0⟩
  | 1 => ⟨(), 150, 1, some 1, .unidir .imp, false, 2, 1⟩

private def witnessEcon : StageCEconomics Unit Unit (Fin 2) where
  horizon := 0; minYear := 2025; fallbackDeliv := 0.85; fallbackCostScale := 1
  repairPremiumRate := 0.25; discount := 1; fixedCharge := 0; firmContractCharge := 0
  interAvail := 0; capCredit := 0; basePoolCap := 200; recWeight := 1; valWeight := 1
  connWeight := 1

private def witnessAlloc : StageCAllocation (Fin 2) Unit Unit (Fin 2) Unit Unit where
  routeSel := fun g X ↦ match g, X with | 0, .fa => 1 | 1, .nfc => 1 | _, _ => 0
  awardYear := fun g y ↦ if g = y then 1 else 0
  awardCap := fun g y X ↦ match g, y, X with | 0, 0, .fa => 100 | 1, 1, .nfc => 150 | _, _, _ => 0
  poolSel := fun g p ↦ match g, p with | 0, .firm => 1 | 1, .nonFirm => 1 | _, _ => 0
  poolAwardYear := fun g p y ↦
    match g, p, y with | 0, .firm, 0 => 1 | 1, .nonFirm, 1 => 1 | _, _, _ => 0
  intervene := 0; staticServed := 0; storageCharge := 0; storageDischarge := 0; storageSoc := 0

private lemma witness_menuRoutes : menuRoutes .evidenceRouted = {.fa, .nfk, .nfr, .nfc} := rfl
private lemma witness_pool_firm : menuPoolRoutes .evidenceRouted .firm = {.fa} := by decide
private lemma witness_pool_nonFirm :
    menuPoolRoutes .evidenceRouted .nonFirm = {.nfk, .nfr, .nfc} := by decide

private lemma witness_cumulAwardCap_eq (g y : Fin 2) (X : Route) :
    cumulAwardCap witnessAlloc g y X =
      (if (0 : Fin 2) ≤ y then witnessAlloc.awardCap g 0 X else 0) +
        if (1 : Fin 2) ≤ y then witnessAlloc.awardCap g 1 X else 0 := by
  unfold cumulAwardCap; rw [Finset.sum_filter, Fin.sum_univ_two]
  congr 1 <;> split_ifs <;> rfl

private lemma witness_cumulPool_eq (g : Fin 2) (p : Pool) (y : Fin 2) :
    cumulPoolAwardYear witnessAlloc g p y =
      (if (0 : Fin 2) ≤ y then witnessAlloc.poolAwardYear g p 0 else 0) +
        if (1 : Fin 2) ≤ y then witnessAlloc.poolAwardYear g p 1 else 0 := by
  unfold cumulPoolAwardYear; rw [Finset.sum_filter, Fin.sum_univ_two]
  congr 1 <;> split_ifs <;> rfl

private lemma witness_awardCap_le_gate (y g : Fin 2) {X : Route}
    (hX : X ∈ menuPoolRoutes .evidenceRouted .nonFirm) :
    witnessAlloc.awardCap g y X ≤
      (witnessApps g).req * routeGate .evidenceRouted X (witnessApps g)
        (fun _ _ _ ↦ some .unsupported) (fun _ _ _ ↦ none) y := by
  by_cases hhit : g = 1 ∧ y = 1 ∧ X = .nfc
  · rcases hhit with ⟨rfl, rfl, rfl⟩
    have hel : (witnessApps 1).isEligible = true := by rw [GridApplicant.isEligible_iff]; rfl
    have hsup : supportedRoute (fun _ _ _ ↦ some .unsupported) (witnessApps 1) = none := by
      rw [supportedRoute_eq_none_iff]
      exact ⟨1, by simp [witnessApps], .imp, by simp [witnessApps], by simp, by simp⟩
    have hgate1 : routeGate .evidenceRouted .nfc (witnessApps 1)
        (fun _ _ _ ↦ some .unsupported) (fun _ _ _ ↦ none) 1 = 1 := by
      dsimp only [routeGate]; simp [hel, (routedRoute_eq_nfc_iff _ _).mpr ⟨hel, hsup⟩]
    rw [hgate1]; norm_num [witnessAlloc, witnessApps]
  · have hne : X ≠ .fa := by
      rw [mem_menuPoolRoutes_iff] at hX
      rcases hX with ⟨habs, _⟩ | ⟨_, _, hne⟩
      · cases habs
      · exact hne
    have hz : witnessAlloc.awardCap g y X = 0 := by
      fin_cases g <;> fin_cases y <;> cases X <;> simp_all [witnessAlloc]
    rw [hz]
    exact mul_nonneg (by fin_cases g <;> norm_num [witnessApps])
      (routeGate_binary .evidenceRouted X (witnessApps g)
        (fun _ _ _ ↦ some .unsupported) (fun _ _ _ ↦ none) y).nonneg

private lemma witness_pool_feasible :
    IsStageCPoolFeasible .evidenceRouted witnessApps witnessEcon witnessAlloc := by
  unfold IsStageCPoolFeasible
  intro p n y; cases n
  have hf : @Finset.filter (Fin 2) (fun g ↦ (witnessApps g).prov = ())
      (Classical.decPred _) Finset.univ = Finset.univ := by
    ext g; fin_cases g <;> simp [witnessApps]
  rw [hf, Fin.sum_univ_two]; clear hf
  have hav : availablePoolCap witnessEcon witnessAlloc p () y = 200 := by
    dsimp [availablePoolCap]; norm_num [witnessEcon, witnessAlloc]
  rw [hav]; clear hav
  cases p
  · rw [witness_pool_firm, Finset.sum_singleton, Finset.sum_singleton,
      witness_cumulAwardCap_eq, witness_cumulAwardCap_eq]
    fin_cases y <;> dsimp [witnessAlloc] <;> norm_num
  · have hsumNF : ∀ g, ∑ X ∈ menuPoolRoutes .evidenceRouted .nonFirm,
        cumulAwardCap witnessAlloc g y X =
        cumulAwardCap witnessAlloc g y .nfk + cumulAwardCap witnessAlloc g y .nfr +
          cumulAwardCap witnessAlloc g y .nfc := fun g ↦ by
      rw [witness_pool_nonFirm, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_singleton]
      ring
    rw [hsumNF, hsumNF]
    simp only [witness_cumulAwardCap_eq]
    fin_cases y <;> dsimp [witnessAlloc] <;> norm_num

/-- Joint non-vacuity witness on two strictly ordered applicants over two years under
`.evidenceRouted` with unsupported ledger evidence: applicant `0` receives `.fa` in year `0` and
applicant `1` receives `.nfc` in year `1`. -/
theorem stageC_feasible_exists :
    ∃ (applicant : Fin 2 → GridApplicant Unit (Fin 2) ℕ)
      (econ : StageCEconomics Unit Unit (Fin 2))
      (alloc : StageCAllocation (Fin 2) Unit Unit (Fin 2) Unit Unit),
      energizationQueueLt 2025 0 (fun y : Fin 2 ↦ 2025 + (y : ℤ)) (applicant 0) (applicant 1) ∧
        IsStageCAwardFeasible .evidenceRouted (fun y : Fin 2 ↦ 2025 + (y : ℤ))
          applicant (fun _ _ _ ↦ some .unsupported) (fun _ _ _ ↦ none) econ alloc ∧
        IsStageCPoolLinearized .evidenceRouted alloc ∧
        IsStageCPrecedenceFeasible
          (fun i j ↦ energizationQueueLt 2025 0 (fun y : Fin 2 ↦ 2025 + (y : ℤ))
            (applicant i) (applicant j)) alloc ∧
        IsStageCPoolFeasible .evidenceRouted applicant econ alloc := by
  let yearOf : Fin 2 → ℤ := fun y ↦ 2025 + (y : ℤ)
  have hlt : energizationQueueLt 2025 0 yearOf (witnessApps 0) (witnessApps 1) := by
    rw [energizationQueueLt_iff]; refine ⟨rfl, Or.inl ?_⟩
    simp [energizationQueueKey, witnessApps, priorityYear, yearOf]
  have hfeas : IsStageCAwardFeasible .evidenceRouted yearOf witnessApps
      (fun _ _ _ ↦ some .unsupported) (fun _ _ _ ↦ none) witnessEcon witnessAlloc := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro g X; fin_cases g <;> cases X <;> simp [witnessAlloc, Optimization.isBinary_iff]
    · intro g y; fin_cases g <;> fin_cases y <;> simp [witnessAlloc, Optimization.isBinary_iff]
    · intro g y X; fin_cases g <;> fin_cases y <;> cases X <;> norm_num [witnessAlloc]
    · intro g; fin_cases g <;> rw [witness_menuRoutes] <;> simp [witnessAlloc]
    · intro g; fin_cases g <;> simp [witnessAlloc]
    · intro g X hX; rw [witness_menuRoutes] at hX
      have : X = .td := by cases X <;> simp_all
      subst this; fin_cases g <;> rfl
    · intro g y; fin_cases g <;> fin_cases y <;> rw [witness_menuRoutes] <;>
        simp [witnessAlloc, witnessApps]
    · intro g y X hX; rw [witness_menuRoutes] at hX
      have : X = .td := by cases X <;> simp_all
      subst this; fin_cases g <;> fin_cases y <;> rfl
    · intro g y X
      fin_cases g <;> fin_cases y <;> cases X <;> norm_num [witnessAlloc, witnessApps]
    · intro g y X hX; exact witness_awardCap_le_gate y g hX
    · intro g y hy; fin_cases g <;> fin_cases y <;> first | rfl |
        (exfalso; apply hy; norm_num [witnessApps, witnessEcon, priorityYear, yearOf])
  have hlin : IsStageCPoolLinearized .evidenceRouted witnessAlloc := by
    refine ⟨?_, ?_, ?_⟩
    · intro g p; fin_cases g <;> cases p <;>
        first | (rw [witness_pool_firm]; simp [witnessAlloc])
              | (rw [witness_pool_nonFirm]; simp [witnessAlloc])
    · intro g p y; fin_cases g <;> cases p <;> fin_cases y <;>
        simp [witnessAlloc, Optimization.isBinary_iff]
    · intro g p y; fin_cases g <;> cases p <;> fin_cases y <;>
        (rw [Optimization.isConjLinearized_iff]; dsimp [witnessAlloc]; norm_num)
  have hprec : IsStageCPrecedenceFeasible
      (fun i j ↦ energizationQueueLt 2025 0 yearOf (witnessApps i) (witnessApps j))
      witnessAlloc := by
    intro i j hij p y; rw [witness_cumulPool_eq, witness_cumulPool_eq]
    fin_cases i <;> fin_cases j
    · exfalso; exact energizationQueueLt_irrefl 2025 0 yearOf (witnessApps 0) hij
    · cases p <;> fin_cases y <;> simp [witnessAlloc]
    · exfalso; exact energizationQueueLt_irrefl 2025 0 yearOf (witnessApps 0)
        (energizationQueueLt_trans 2025 0 yearOf hlt hij)
    · exfalso; exact energizationQueueLt_irrefl 2025 0 yearOf (witnessApps 1) hij
  exact ⟨witnessApps, witnessEcon, witnessAlloc, hlt, hfeas, hlin, hprec, witness_pool_feasible⟩

/-- Negative separation witness: an applicant with missing/null eligibility (`eligFlag = none`) is
excluded from all non-firm routes across all menus while keeping firm access (`= 1`) open. -/
theorem routeGate_not_eligible_witness {𝒩 𝒴 ℐ𝒟 : Type*} [Fintype 𝒴] [Preorder 𝒴]
    (r : AccessMenu) (ledger : 𝒩 → 𝒴 → Direction → Option EvidenceState)
    (ptdfNominalPass : 𝒩 → 𝒴 → Direction → Option Bool)
    (g : GridApplicant 𝒩 𝒴 ℐ𝒟) (hnone : g.eligFlag = none) (y : 𝒴) :
    routeGate r .fa g ledger ptdfNominalPass y = 1 ∧
      ∀ X : Route, X ≠ .fa → routeGate r X g ledger ptdfNominalPass y = 0 := by
  have hg : g.isEligible = false := by rw [GridApplicant.isEligible_eq_false_iff, hnone]; simp
  exact ⟨routeGate_fa r g ledger ptdfNominalPass y,
    fun _ hX ↦ routeGate_zero_of_not_eligible r ledger ptdfNominalPass y hX hg⟩

end Witnesses

end Papers.arxiv_2610_15510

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

public import PaperLib.Combinatorics.ElectricalNetwork.SusceptancePTDF
public import PaperLib.Optimization.IntegerProgramming.UnitCommitment.MatrixSum
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Data.Finset.Max

/-!
# Non-Firm Grid Access: Domain Types, Stage A, PTDF Networks, and Stage C Carriers

Shared domain enumerations, Stage-A calendarization and normalization primitives,
aggregation-aware PTDF network carriers connected to `ElectricalNetwork`, and Stage-C
applicant, economic, and allocation carriers for the three-stage evidence-to-access framework.

## Main declarations

- **Domain enumerations**: `Direction`, `EvidenceComponent`, `EvidenceState`, `Route`,
  `AccessMenu`, `Pool`, `ApplicantDirections`, `RepairStatus`.
- **Canonical policy domain and Stage A**: `CanonicalCell`, `cellOccupancy`, `cellMass`,
  `liftCalendar`, `minMaxNorm`, `residualLoad`, `directionalPressure`, `normalizedPressure`,
  `constructionScore`, `annualBudget`, `IsJointCalendarFeasible`, `stageAObjective`,
  `exists_stageA_optimal`, `lifted_nonoverlap_and_budget_of_feasible`.
- **PTDF network carrier**: `PTDFNetwork`, `PTDFNetwork.IsWellPosed`, `PTDFNetwork.provinceBuses`,
  `PTDFNetwork.provinceBuses_nonempty_of_wellPosed`, `PTDFNetwork.ofSusceptanceNetwork`,
  `PTDFNetwork.assignmentMatrix_mulVec_eq_sum_provinceBuses`.
- **Stage C carriers**: `GridApplicant`, `GridApplicant.isEligible`, `StageCEconomics`,
  `StageCAllocation`.

## Source correspondence

Corresponds to `MAIN.tex` (`arXiv:2610.15510`):

- , –:
  `CanonicalCell`, `cellOccupancy`, `cellMass`, `liftCalendar`, `minMaxNorm`, `residualLoad`,
  `directionalPressure`, `normalizedPressure`, `constructionScore`, `annualBudget`,
  `IsJointCalendarFeasible`, `stageAObjective`, `exists_stageA_optimal`,
  `lifted_nonoverlap_and_budget_of_feasible`.
- , : `EvidenceComponent`,
  `EvidenceState`, `RepairStatus`, `PTDFNetwork`, `PTDFNetwork.IsWellPosed`,
  `PTDFNetwork.provinceBuses`, `PTDFNetwork.ofSusceptanceNetwork`,
  `PTDFNetwork.assignmentMatrix_mulVec_eq_sum_provinceBuses`.
- , , ,
  , , ,
  , , ,
  , ,
  : `Route`, `AccessMenu`, `Pool`, `ApplicantDirections`,
  `GridApplicant`, `StageCEconomics`, `StageCAllocation`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix
open PaperLib

namespace Papers.arxiv_2610_15510

/-! ### 1. Canonical domain enumerations -/

/-- Directional access type: import/withdrawal (`imp`) or export/injection (`exp`). -/
inductive Direction : Type | imp | exp deriving DecidableEq, Repr

instance : Fintype Direction := ⟨{.imp, .exp}, fun d ↦ by cases d <;> simp⟩

@[simp] lemma card_direction : Fintype.card Direction = 2 := by decide

namespace Direction

/-- Returns the opposite access direction (`imp` ↔ `exp`). -/
def other : Direction → Direction
  | .imp => .exp
  | .exp => .imp

@[simp, grind =] lemma other_imp : Direction.other .imp = .exp := rfl
@[simp, grind =] lemma other_exp : Direction.other .exp = .imp := rfl
@[simp, grind =] lemma other_other (d : Direction) : d.other.other = d := by cases d <;> rfl

end Direction

/-- Sum of a function over both access directions `Direction` equals `f .imp + f .exp`. -/
theorem sum_direction {M : Type*} [AddCommMonoid M] (f : Direction → M) :
    ∑ d : Direction, f d = f .imp + f .exp := by
  change ∑ d ∈ ({Direction.imp, Direction.exp} : Finset Direction), f d = f .imp + f .exp
  exact Finset.sum_pair (by decide)

/-- Core Stage-B evidence components: provincial residual load (`rl`) and national day-ahead
price timing (`priceTiming`). -/
inductive EvidenceComponent : Type | rl | priceTiming deriving DecidableEq, Repr

instance : Fintype EvidenceComponent := ⟨{.rl, .priceTiming}, fun m ↦ by cases m <;> simp⟩

@[simp] lemma card_evidenceComponent : Fintype.card EvidenceComponent = 2 := by decide

/-- Primary directional evidence state exported by Stage B. -/
inductive EvidenceState : Type
  | approveFixed | approveRepairable | noMaterialProduct | noEvidence | unsupported
  deriving DecidableEq, Repr

instance : Fintype EvidenceState :=
  ⟨{.approveFixed, .approveRepairable, .noMaterialProduct, .noEvidence, .unsupported},
    fun s ↦ by cases s <;> simp⟩

@[simp] lemma card_evidenceState : Fintype.card EvidenceState = 5 := by decide

/-- Contractual access routes available in Stage C: firm (`fa`), unscreened/PTDF generic
time-dependent (`td`), fixed-calendar (`nfk`), repaired-calendar (`nfr`), and fallback (`nfc`). -/
inductive Route : Type | fa | td | nfk | nfr | nfc deriving DecidableEq, Repr

instance : Fintype Route := ⟨{.fa, .td, .nfk, .nfr, .nfc}, fun r ↦ by cases r <;> simp⟩

@[simp] lemma card_route : Fintype.card Route = 5 := by decide

/-- Stage-C access menus evaluated across Experiment Sets I and II. -/
inductive AccessMenu : Type
  | firm | unscreened | evidenceSupported | ptdfSupported | evidenceRouted | blindFallback
  deriving DecidableEq, Repr

instance : Fintype AccessMenu :=
  ⟨{.firm, .unscreened, .evidenceSupported, .ptdfSupported, .evidenceRouted, .blindFallback},
    fun m ↦ by cases m <;> simp⟩

@[simp] lemma card_accessMenu : Fintype.card AccessMenu = 6 := by decide

/-- Queue capacity pools in Stage C: `firm` and `nonFirm`. -/
inductive Pool : Type | firm | nonFirm deriving DecidableEq, Repr

instance : Fintype Pool := ⟨{.firm, .nonFirm}, fun p ↦ by cases p <;> simp⟩

@[simp] lemma card_pool : Fintype.card Pool = 2 := by decide

/-- Relevant access directions for an applicant: unidirectional (`unidir d`) or bidirectional
(`bidir`). -/
inductive ApplicantDirections : Type
  | unidir (d : Direction)
  | bidir
  deriving DecidableEq, Repr

instance : Fintype ApplicantDirections :=
  ⟨{.unidir .imp, .unidir .exp, .bidir},
    fun ad ↦ by cases ad with | unidir d => cases d <;> simp | bidir => simp⟩

@[simp] lemma card_applicantDirections : Fintype.card ApplicantDirections = 3 := by decide

namespace ApplicantDirections

/-- The finite set of relevant directions `\mathcal{D}_g` for an applicant direction profile. -/
def toFinset : ApplicantDirections → Finset Direction
  | .unidir d => {d}
  | .bidir => Finset.univ

@[simp, grind =]
lemma toFinset_unidir (d : Direction) : (ApplicantDirections.unidir d).toFinset = {d} := rfl

@[simp, grind =]
lemma toFinset_bidir : ApplicantDirections.bidir.toFinset = Finset.univ := rfl

@[simp, grind =]
lemma mem_toFinset_iff (ad : ApplicantDirections) (d : Direction) :
    d ∈ ad.toFinset ↔ ad = .unidir d ∨ ad = .bidir := by
  cases ad <;> simp [eq_comm]

/-- Every applicant direction profile has at least one relevant direction. -/
theorem toFinset_nonempty (ad : ApplicantDirections) : ad.toFinset.Nonempty := by
  cases ad with
  | unidir d => exact ⟨d, by simp⟩
  | bidir => exact ⟨.imp, by simp⟩

end ApplicantDirections

/-- Solver certification status for the bounded common-repair problem in Stage B. -/
inductive RepairStatus : Type | pass | fail | unresolved deriving DecidableEq, Repr

instance : Fintype RepairStatus := ⟨{.pass, .fail, .unresolved}, fun s ↦ by cases s <;> simp⟩

@[simp] lemma card_repairStatus : Fintype.card RepairStatus = 3 := by decide

/-! ### 2. Canonical policy domain and Stage A -/

/-- Canonical week policy cell `(q, k) ∈ 𝒬 × Fin 168`, pairing a season with an hour of week. -/
abbrev CanonicalCell (𝒬 : Type*) := 𝒬 × Fin 168

section CanonicalDomain

variable {ℋ 𝒬 : Type*}

/-- Annual occupancy `o_{yqk}` of canonical cell `j = (q, k)` in physical-hour set `ℋ`. -/
def cellOccupancy [Fintype ℋ] [DecidableEq 𝒬]
    (q : ℋ → 𝒬) (φ : ℋ → Fin 168) (j : CanonicalCell 𝒬) : ℕ :=
  (Finset.univ.filter fun t : ℋ ↦ (q t, φ t) = j).card

lemma cellOccupancy_def [Fintype ℋ] [DecidableEq 𝒬]
    (q : ℋ → 𝒬) (φ : ℋ → Fin 168) (j : CanonicalCell 𝒬) :
    cellOccupancy q φ j = (Finset.univ.filter fun t : ℋ ↦ (q t, φ t) = j).card := rfl

/-- Total occupancy across all canonical cells equals `Fintype.card ℋ`. -/
theorem sum_cellOccupancy_eq_card [Fintype ℋ] [Fintype 𝒬] [DecidableEq 𝒬]
    (q : ℋ → 𝒬) (φ : ℋ → Fin 168) :
    ∑ j : CanonicalCell 𝒬, cellOccupancy q φ j = Fintype.card ℋ := by
  simpa [cellOccupancy_def] using
    (Finset.card_eq_sum_card_fiberwise (f := fun t : ℋ ↦ (q t, φ t))
      (s := (Finset.univ : Finset ℋ)) (t := (Finset.univ : Finset (CanonicalCell 𝒬)))
      fun t _ ↦ Finset.mem_univ _).symm

/-- Total hourly score or evidence mass mapped to canonical cell `j`. -/
def cellMass {R : Type*} [Fintype ℋ] [DecidableEq 𝒬] [AddCommMonoid R]
    (q : ℋ → 𝒬) (φ : ℋ → Fin 168) (s : ℋ → R) (j : CanonicalCell 𝒬) : R :=
  ∑ t : ℋ with (q t, φ t) = j, s t

lemma cellMass_def {R : Type*} [Fintype ℋ] [DecidableEq 𝒬] [AddCommMonoid R]
    (q : ℋ → 𝒬) (φ : ℋ → Fin 168) (s : ℋ → R) (j : CanonicalCell 𝒬) :
    cellMass q φ s j = ∑ t : ℋ with (q t, φ t) = j, s t := rfl

@[simp]
lemma cellMass_const {R : Type*} [Fintype ℋ] [DecidableEq 𝒬] [AddCommMonoid R]
    (q : ℋ → 𝒬) (φ : ℋ → Fin 168) (c : R) (j : CanonicalCell 𝒬) :
    cellMass q φ (fun _ ↦ c) j = cellOccupancy q φ j • c := by
  simp [cellMass_def, cellOccupancy_def]

/-- Physical-hour lift `w_t = z_{q(t), φ(t)}` of a canonical-cell schedule `z`. -/
def liftCalendar {α : Type*} (q : ℋ → 𝒬) (φ : ℋ → Fin 168)
    (z : CanonicalCell 𝒬 → α) (t : ℋ) : α :=
  z (q t, φ t)

lemma liftCalendar_def {α : Type*} (q : ℋ → 𝒬) (φ : ℋ → Fin 168)
    (z : CanonicalCell 𝒬 → α) (t : ℋ) : liftCalendar q φ z t = z (q t, φ t) := rfl

@[simp, grind =]
lemma liftCalendar_apply {α : Type*} (q : ℋ → 𝒬) (φ : ℋ → Fin 168)
    (z : CanonicalCell 𝒬 → α) (t : ℋ) : liftCalendar q φ z t = z (q t, φ t) := rfl

/-- Summing `liftCalendar q φ z t * s t` over physical hours equals the canonical-cell sum of
`z j * cellMass q φ s j`. -/
theorem sum_liftCalendar_mul {R : Type*} [Fintype ℋ] [Fintype 𝒬] [DecidableEq 𝒬]
    [NonUnitalNonAssocSemiring R] (q : ℋ → 𝒬) (φ : ℋ → Fin 168)
    (z : CanonicalCell 𝒬 → R) (s : ℋ → R) :
    ∑ t : ℋ, liftCalendar q φ z t * s t = ∑ j : CanonicalCell 𝒬, z j * cellMass q φ s j := by
  have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset ℋ))
    (t := (Finset.univ : Finset (CanonicalCell 𝒬))) (g := fun t : ℋ ↦ (q t, φ t))
    (fun t _ ↦ Finset.mem_univ _) (fun t ↦ liftCalendar q φ z t * s t)
  rw [← hfib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [cellMass_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t ht ↦ by simp [(Finset.mem_filter.mp ht).2]

/-- Summing a lifted canonical-week schedule over physical hours equals the occupancy-weighted
sum over canonical cells. -/
theorem sum_liftCalendar_eq_sum_cellOccupancy {R : Type*} [Fintype ℋ] [Fintype 𝒬]
    [DecidableEq 𝒬] [AddCommMonoid R] (q : ℋ → 𝒬) (φ : ℋ → Fin 168)
    (z : CanonicalCell 𝒬 → R) :
    ∑ t : ℋ, liftCalendar q φ z t = ∑ j : CanonicalCell 𝒬, cellOccupancy q φ j • z j := by
  have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset ℋ))
    (t := (Finset.univ : Finset (CanonicalCell 𝒬))) (g := fun t : ℋ ↦ (q t, φ t))
    (fun t _ ↦ Finset.mem_univ _) (fun t ↦ liftCalendar q φ z t)
  rw [← hfib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcongr : ∑ t ∈ Finset.univ.filter (fun t : ℋ ↦ (q t, φ t) = j), liftCalendar q φ z t =
      ∑ _ ∈ Finset.univ.filter (fun t : ℋ ↦ (q t, φ t) = j), z j :=
    Finset.sum_congr rfl fun t ht ↦ by simp [(Finset.mem_filter.mp ht).2]
  rw [hcongr, Finset.sum_const, cellOccupancy_def]

/-- Summing `liftCalendar q φ z t * c` against a constant `c` equals the occupancy-weighted sum
scaled by `c`. -/
theorem sum_liftCalendar_const {R : Type*} [Fintype ℋ] [Fintype 𝒬] [DecidableEq 𝒬]
    [NonUnitalNonAssocSemiring R] (q : ℋ → 𝒬) (φ : ℋ → Fin 168)
    (z : CanonicalCell 𝒬 → R) (c : R) :
    ∑ t : ℋ, liftCalendar q φ z t * c =
      ∑ j : CanonicalCell 𝒬, z j * (cellOccupancy q φ j • c) := by
  rw [sum_liftCalendar_mul]; simp only [cellMass_const]

end CanonicalDomain

section MinMaxNormalization

variable {ℋ : Type*} [Fintype ℋ] [Nonempty ℋ]

/-- Min--max normalization on a nonempty finite domain `ℋ`, returning `0` when `x` is constant. -/
noncomputable def minMaxNorm (x : ℋ → ℝ) (t : ℋ) : ℝ :=
  let xmin := Finset.univ.inf' Finset.univ_nonempty x
  let xmax := Finset.univ.sup' Finset.univ_nonempty x
  if xmax ≤ xmin then 0 else (x t - xmin) / (xmax - xmin)

lemma minMaxNorm_def (x : ℋ → ℝ) (t : ℋ) :
    minMaxNorm x t =
      let xmin := Finset.univ.inf' Finset.univ_nonempty x
      let xmax := Finset.univ.sup' Finset.univ_nonempty x
      if xmax ≤ xmin then 0 else (x t - xmin) / (xmax - xmin) := rfl

private lemma inf'_add_const (x : ℋ → ℝ) (c : ℝ) :
    Finset.univ.inf' Finset.univ_nonempty (fun s ↦ x s + c) =
      Finset.univ.inf' Finset.univ_nonempty x + c :=
  le_antisymm
    (sub_le_iff_le_add.mp <| Finset.le_inf' _ _ fun _ hs ↦
      sub_le_iff_le_add.mpr (Finset.inf'_le (fun s ↦ x s + c) hs))
    (Finset.le_inf' _ _ fun _ hs ↦ add_le_add (Finset.inf'_le x hs) le_rfl)

private lemma sup'_add_const (x : ℋ → ℝ) (c : ℝ) :
    Finset.univ.sup' Finset.univ_nonempty (fun s ↦ x s + c) =
      Finset.univ.sup' Finset.univ_nonempty x + c :=
  le_antisymm
    (Finset.sup'_le _ _ fun _ hs ↦ add_le_add (Finset.le_sup' x hs) le_rfl)
    (le_sub_iff_add_le.mp <| Finset.sup'_le _ _ fun _ hs ↦
      le_sub_iff_add_le.mpr (Finset.le_sup' (fun s ↦ x s + c) hs))

private lemma inf'_smul_pos {c : ℝ} (hc : 0 < c) (x : ℋ → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty (c • x) =
      c * Finset.univ.inf' Finset.univ_nonempty x :=
  le_antisymm
    ((inv_mul_le_iff₀ hc).mp <| Finset.le_inf' _ _ fun _ hs ↦
      (inv_mul_le_iff₀ hc).mpr (Finset.inf'_le (c • x) hs))
    (Finset.le_inf' _ _ fun _ hs ↦ mul_le_mul_of_nonneg_left (Finset.inf'_le x hs) hc.le)

private lemma sup'_smul_pos {c : ℝ} (hc : 0 < c) (x : ℋ → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty (c • x) =
      c * Finset.univ.sup' Finset.univ_nonempty x :=
  le_antisymm
    (Finset.sup'_le _ _ fun _ hs ↦ mul_le_mul_of_nonneg_left (Finset.le_sup' x hs) hc.le)
    ((le_inv_mul_iff₀ hc).mp <| Finset.sup'_le _ _ fun _ hs ↦
      (le_inv_mul_iff₀ hc).mpr (Finset.le_sup' (c • x) hs))

/-- Min--max normalized values are nonnegative. -/
theorem minMaxNorm_nonneg (x : ℋ → ℝ) (t : ℋ) : 0 ≤ minMaxNorm x t := by
  rw [minMaxNorm_def]; dsimp only
  split_ifs with h
  · exact le_rfl
  · exact div_nonneg (sub_nonneg.mpr (Finset.inf'_le x (Finset.mem_univ t)))
      (sub_pos.mpr (lt_of_not_ge h)).le

/-- Min--max normalized values are at most `1`. -/
theorem minMaxNorm_le_one (x : ℋ → ℝ) (t : ℋ) : minMaxNorm x t ≤ 1 := by
  rw [minMaxNorm_def]; dsimp only
  split_ifs with h
  · exact zero_le_one
  · rw [div_le_one (sub_pos.mpr (lt_of_not_ge h))]
    exact sub_le_sub_right (Finset.le_sup' x (Finset.mem_univ t)) _

/-- Min--max normalized values lie in `[0, 1]`. -/
theorem minMaxNorm_mem_Icc (x : ℋ → ℝ) (t : ℋ) : minMaxNorm x t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨minMaxNorm_nonneg x t, minMaxNorm_le_one x t⟩

/-- Min--max normalization vanishes identically on constant signals. -/
@[simp]
theorem minMaxNorm_const (c : ℝ) (t : ℋ) : minMaxNorm (fun _ : ℋ ↦ c) t = 0 := by
  rw [minMaxNorm_def]; dsimp only; rw [Finset.inf'_const, Finset.sup'_const]; simp

/-- Min--max normalization returns `0` at any index attaining the global minimum. -/
theorem minMaxNorm_eq_zero_of_eq_inf' {x : ℋ → ℝ} {t : ℋ}
    (ht : x t = Finset.univ.inf' Finset.univ_nonempty x) : minMaxNorm x t = 0 := by
  rw [minMaxNorm_def]; dsimp only; split_ifs <;> simp [ht]

/-- Min--max normalization returns `1` at any index attaining the global maximum on a nonconstant
signal (`inf' < sup'`). -/
theorem minMaxNorm_eq_one_of_eq_sup' {x : ℋ → ℝ} {t : ℋ}
    (hnonconst : Finset.univ.inf' Finset.univ_nonempty x < Finset.univ.sup' Finset.univ_nonempty x)
    (ht : x t = Finset.univ.sup' Finset.univ_nonempty x) : minMaxNorm x t = 1 := by
  rw [minMaxNorm_def]; dsimp only
  split_ifs with h
  · exact absurd h (not_le_of_gt hnonconst)
  · rw [ht, div_self (sub_ne_zero.mpr hnonconst.ne')]

/-- Min--max normalization is invariant under adding a uniform constant. -/
theorem minMaxNorm_add_const (x : ℋ → ℝ) (c : ℝ) (t : ℋ) :
    minMaxNorm (fun s ↦ x s + c) t = minMaxNorm x t := by
  rw [minMaxNorm_def, minMaxNorm_def]; dsimp only
  rw [inf'_add_const, sup'_add_const]
  simp only [add_le_add_iff_right, add_sub_add_right_eq_sub]

/-- Min--max normalization is invariant under scaling by a strictly positive constant `c > 0`. -/
theorem minMaxNorm_smul_pos {c : ℝ} (hc : 0 < c) (x : ℋ → ℝ) (t : ℋ) :
    minMaxNorm (c • x) t = minMaxNorm x t := by
  rw [minMaxNorm_def, minMaxNorm_def]; dsimp only
  rw [inf'_smul_pos hc, sup'_smul_pos hc]
  simp only [mul_le_mul_iff_right₀ hc, Pi.smul_apply, smul_eq_mul]
  split_ifs with h
  · rfl
  · rw [← mul_sub, ← mul_sub, mul_div_mul_left _ _ hc.ne']

/-- Pointwise multiplication version of `minMaxNorm_smul_pos`. -/
theorem minMaxNorm_mul_pos {c : ℝ} (hc : 0 < c) (x : ℋ → ℝ) (t : ℋ) :
    minMaxNorm (fun s ↦ c * x s) t = minMaxNorm x t :=
  minMaxNorm_smul_pos hc x t

/-- Min--max normalization is idempotent. -/
@[simp]
theorem minMaxNorm_idem (x : ℋ → ℝ) (t : ℋ) : minMaxNorm (minMaxNorm x) t = minMaxNorm x t := by
  by_cases hconst :
      Finset.univ.sup' Finset.univ_nonempty x ≤ Finset.univ.inf' Finset.univ_nonempty x
  · have hy : minMaxNorm x = fun _ ↦ 0 := funext fun _ ↦ by
      rw [minMaxNorm_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hconst h
    rw [hy, minMaxNorm_const]
  · have hlt : Finset.univ.inf' Finset.univ_nonempty x <
        Finset.univ.sup' Finset.univ_nonempty x := lt_of_not_ge hconst
    obtain ⟨tMin, _, htMin⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty x
    obtain ⟨tMax, _, htMax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty x
    have hinf : Finset.univ.inf' Finset.univ_nonempty (minMaxNorm x) = 0 :=
      le_antisymm
        (minMaxNorm_eq_zero_of_eq_inf' htMin.symm ▸
          Finset.inf'_le (minMaxNorm x) (Finset.mem_univ tMin))
        (Finset.le_inf' _ _ fun s _ ↦ minMaxNorm_nonneg x s)
    have hsup : Finset.univ.sup' Finset.univ_nonempty (minMaxNorm x) = 1 :=
      le_antisymm
        (Finset.sup'_le _ _ fun s _ ↦ minMaxNorm_le_one x s)
        (minMaxNorm_eq_one_of_eq_sup' hlt htMax.symm ▸
          Finset.le_sup' (minMaxNorm x) (Finset.mem_univ tMax))
    rw [minMaxNorm_def]; dsimp only; rw [hinf, hsup]; simp

end MinMaxNormalization

/-- Provincial residual load `RL^0 = D - W^{on} - W^{off} - PV`. -/
def residualLoad (demand windOn windOff pv : ℝ) : ℝ :=
  demand - windOn - windOff - pv

lemma residualLoad_def (demand windOn windOff pv : ℝ) :
    residualLoad demand windOn windOff pv = demand - windOn - windOff - pv := rfl

/-- Directional residual-load pressure: `max rl 0` for import (`imp`, withdrawal pressure `R^-`)
and `max (-rl) 0` for export (`exp`, surplus pressure `R^+`). -/
def directionalPressure (d : Direction) (rl : ℝ) : ℝ :=
  match d with
  | .imp => max rl 0
  | .exp => max (-rl) 0

lemma directionalPressure_def (d : Direction) (rl : ℝ) :
    directionalPressure d rl = match d with | .imp => max rl 0 | .exp => max (-rl) 0 := rfl

@[simp, grind =]
lemma directionalPressure_imp (rl : ℝ) : directionalPressure .imp rl = max rl 0 := rfl

@[simp, grind =]
lemma directionalPressure_exp (rl : ℝ) : directionalPressure .exp rl = max (-rl) 0 := rfl

/-- Directional residual-load pressure is always nonnegative. -/
theorem directionalPressure_nonneg (d : Direction) (rl : ℝ) : 0 ≤ directionalPressure d rl := by
  cases d <;> simp

/-- Import and export directional pressures are complementary: their product is zero. -/
theorem directionalPressure_imp_mul_exp (rl : ℝ) :
    directionalPressure .imp rl * directionalPressure .exp rl = 0 := by
  simp only [directionalPressure_imp, directionalPressure_exp]
  rcases le_total rl 0 with h | h
  · simp [max_eq_right h]
  · simp [max_eq_right (neg_nonpos.mpr h)]

/-- The difference between import pressure `R^-` and export pressure `R^+` recovers `rl`. -/
theorem directionalPressure_imp_sub_exp (rl : ℝ) :
    directionalPressure .imp rl - directionalPressure .exp rl = rl := by
  simp only [directionalPressure_imp, directionalPressure_exp]
  rcases le_total rl 0 with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring

section ConstructionScores

variable {ℋ : Type*} [Fintype ℋ] [Nonempty ℋ]

/-- Province--year min--max normalized directional residual-load pressure `r^\pm_{nyt}`. -/
noncomputable def normalizedPressure (d : Direction) (rl : ℋ → ℝ) (t : ℋ) : ℝ :=
  minMaxNorm (fun s ↦ directionalPressure d (rl s)) t

lemma normalizedPressure_def (d : Direction) (rl : ℋ → ℝ) (t : ℋ) :
    normalizedPressure d rl t = minMaxNorm (fun s ↦ directionalPressure d (rl s)) t := rfl

/-- Stage-A directional construction score `S^\pm_{nyt}` combining normalized directional pressure
with the price-timing weight `1 + \eta_p p^{norm}` (shortage/import) or
`1 + \eta_p (1 - p^{norm})` (surplus/export). -/
noncomputable def constructionScore (d : Direction) (rl priceNorm : ℋ → ℝ) (ηp : ℝ)
    (t : ℋ) : ℝ :=
  minMaxNorm (fun s ↦ normalizedPressure d rl s *
    match d with | .imp => 1 + ηp * priceNorm s | .exp => 1 + ηp * (1 - priceNorm s)) t

lemma constructionScore_def (d : Direction) (rl priceNorm : ℋ → ℝ) (ηp : ℝ) (t : ℋ) :
    constructionScore d rl priceNorm ηp t =
      minMaxNorm (fun s ↦ normalizedPressure d rl s *
        match d with | .imp => 1 + ηp * priceNorm s | .exp => 1 + ηp * (1 - priceNorm s)) t := rfl

/-- Stage-A construction scores always lie in `[0, 1]`. -/
theorem constructionScore_mem_Icc (d : Direction) (rl priceNorm : ℋ → ℝ) (ηp : ℝ) (t : ℋ) :
    constructionScore d rl priceNorm ηp t ∈ Set.Icc (0 : ℝ) 1 := minMaxNorm_mem_Icc _ t

/-- When directional pressure vanishes at hour `t`, the normalized pressure at `t` also vanishes. -/
theorem normalizedPressure_eq_zero_of_pressure_zero {d : Direction} {rl : ℋ → ℝ} {t : ℋ}
    (h0 : directionalPressure d (rl t) = 0) : normalizedPressure d rl t = 0 := by
  rw [normalizedPressure_def]
  refine minMaxNorm_eq_zero_of_eq_inf' (le_antisymm ?_
    (Finset.inf'_le (fun s ↦ directionalPressure d (rl s)) (Finset.mem_univ t)))
  rw [h0]; exact Finset.le_inf' _ _ fun s _ ↦ directionalPressure_nonneg d (rl s)

/-- Whenever `normalizedPressure d rl t = 0` under nonnegative price weight (`0 ≤ ηp` and
`priceNorm s ∈ [0, 1]`), the Stage-A construction score at `t` vanishes. -/
theorem constructionScore_eq_zero_of_normalizedPressure_zero {d : Direction}
    {rl priceNorm : ℋ → ℝ} {ηp : ℝ} (hη : 0 ≤ ηp)
    (hp : ∀ s, priceNorm s ∈ Set.Icc (0 : ℝ) 1) {t : ℋ}
    (h0 : normalizedPressure d rl t = 0) : constructionScore d rl priceNorm ηp t = 0 := by
  rw [constructionScore_def]
  apply minMaxNorm_eq_zero_of_eq_inf'
  have hwNonneg : ∀ s, 0 ≤ match d with
      | .imp => 1 + ηp * priceNorm s | .exp => 1 + ηp * (1 - priceNorm s) := fun s ↦ by
    cases d
    · exact add_nonneg zero_le_one (mul_nonneg hη (hp s).1)
    · exact add_nonneg zero_le_one (mul_nonneg hη (sub_nonneg.mpr (hp s).2))
  apply le_antisymm
  · rw [h0, zero_mul]
    exact Finset.le_inf' _ _ fun s _ ↦ mul_nonneg (minMaxNorm_nonneg _ s) (hwNonneg s)
  · exact Finset.inf'_le _ (Finset.mem_univ t)

/-- Price cannot activate an inactive residual-load direction: if
`directionalPressure d (rl t) = 0`, `0 ≤ ηp`, and `priceNorm s ∈ [0, 1]` everywhere, then
`constructionScore d rl priceNorm ηp t = 0`. -/
theorem constructionScore_eq_zero_of_pressure_zero {d : Direction} {rl priceNorm : ℋ → ℝ}
    {ηp : ℝ} (hη : 0 ≤ ηp) (hp : ∀ s, priceNorm s ∈ Set.Icc (0 : ℝ) 1) {t : ℋ}
    (h0 : directionalPressure d (rl t) = 0) : constructionScore d rl priceNorm ηp t = 0 :=
  constructionScore_eq_zero_of_normalizedPressure_zero hη hp
    (normalizedPressure_eq_zero_of_pressure_zero h0)

/-- Setting `ηp = 0` reduces `constructionScore` to the residual-load-only `normalizedPressure`. -/
@[simp]
theorem constructionScore_eta_zero (d : Direction) (rl priceNorm : ℋ → ℝ) (t : ℋ) :
    constructionScore d rl priceNorm 0 t = normalizedPressure d rl t := by
  cases d <;> simp [constructionScore_def, normalizedPressure_def]

end ConstructionScores

/-- Annual restriction-hour budget `K_y = \lceil \alpha |\mathcal{H}_y| \rceil`. -/
noncomputable def annualBudget (α : ℝ) (hcard : ℕ) : ℕ := Nat.ceil (α * (hcard : ℝ))

lemma annualBudget_def (α : ℝ) (hcard : ℕ) :
    annualBudget α hcard = Nat.ceil (α * (hcard : ℝ)) := rfl

/-- Stage-A objective `\sum_{(q,k)} (v^-_{nyqk} z^-_{nyqk} + v^+_{nyqk} z^+_{nyqk})`. -/
def stageAObjective {𝒬 : Type*} [Fintype 𝒬]
    (vImp vExp zImp zExp : CanonicalCell 𝒬 → ℝ) : ℝ :=
  ∑ j : CanonicalCell 𝒬, (vImp j * zImp j + vExp j * zExp j)

lemma stageAObjective_def {𝒬 : Type*} [Fintype 𝒬]
    (vImp vExp zImp zExp : CanonicalCell 𝒬 → ℝ) :
    stageAObjective vImp vExp zImp zExp =
      ∑ j : CanonicalCell 𝒬, (vImp j * zImp j + vExp j * zExp j) := rfl

section StageAOptimization

variable {ℋ 𝒬 : Type*} [Fintype ℋ] [Fintype 𝒬] [DecidableEq 𝒬]

/-- Joint Stage-A feasibility of directional canonical-week binary schedules `(zImp, zExp)`:
both schedules are binary, non-overlapping per canonical cell (`zImp j + zExp j ≤ 1`), and
respect the shared occupancy-weighted annual restriction-hour budget `K_y`. -/
def IsJointCalendarFeasible (q : ℋ → 𝒬) (φ : ℋ → Fin 168) (α : ℝ)
    (zImp zExp : CanonicalCell 𝒬 → ℝ) : Prop :=
  UnitCommitment.IsBinaryVec zImp ∧
  UnitCommitment.IsBinaryVec zExp ∧
  (∀ j : CanonicalCell 𝒬, zImp j + zExp j ≤ 1) ∧
  ∑ j : CanonicalCell 𝒬, (cellOccupancy q φ j : ℝ) * (zImp j + zExp j) ≤
    (annualBudget α (Fintype.card ℋ) : ℝ)

lemma isJointCalendarFeasible_def (q : ℋ → 𝒬) (φ : ℋ → Fin 168) (α : ℝ)
    (zImp zExp : CanonicalCell 𝒬 → ℝ) :
    IsJointCalendarFeasible q φ α zImp zExp =
      (UnitCommitment.IsBinaryVec zImp ∧ UnitCommitment.IsBinaryVec zExp ∧
       (∀ j : CanonicalCell 𝒬, zImp j + zExp j ≤ 1) ∧
       ∑ j : CanonicalCell 𝒬, (cellOccupancy q φ j : ℝ) * (zImp j + zExp j) ≤
         (annualBudget α (Fintype.card ℋ) : ℝ)) := rfl

lemma isJointCalendarFeasible_iff (q : ℋ → 𝒬) (φ : ℋ → Fin 168) (α : ℝ)
    (zImp zExp : CanonicalCell 𝒬 → ℝ) :
    IsJointCalendarFeasible q φ α zImp zExp ↔
      UnitCommitment.IsBinaryVec zImp ∧ UnitCommitment.IsBinaryVec zExp ∧
      (∀ j : CanonicalCell 𝒬, zImp j + zExp j ≤ 1) ∧
      ∑ j : CanonicalCell 𝒬, (cellOccupancy q φ j : ℝ) * (zImp j + zExp j) ≤
        (annualBudget α (Fintype.card ℋ) : ℝ) := Iff.rfl

/-- The zero calendar pair `(0, 0)` is always jointly feasible. -/
theorem isJointCalendarFeasible_zero (q : ℋ → 𝒬) (φ : ℋ → Fin 168) (α : ℝ) :
    IsJointCalendarFeasible q φ α 0 0 := by
  refine ⟨fun _ ↦ Or.inl rfl, fun _ ↦ Or.inl rfl, fun _ ↦ by norm_num, ?_⟩
  simp [Nat.cast_nonneg]

/-- Every Stage-A candidate-calendar optimization problem attains a global maximum over the
jointly feasible binary calendar domain. -/
theorem exists_stageA_optimal (q : ℋ → 𝒬) (φ : ℋ → Fin 168) (α : ℝ)
    (vImp vExp : CanonicalCell 𝒬 → ℝ) :
    ∃ zImpStar zExpStar : CanonicalCell 𝒬 → ℝ,
      IsJointCalendarFeasible q φ α zImpStar zExpStar ∧
        ∀ zImp zExp : CanonicalCell 𝒬 → ℝ,
          IsJointCalendarFeasible q φ α zImp zExp →
            stageAObjective vImp vExp zImp zExp ≤
              stageAObjective vImp vExp zImpStar zExpStar := by
  let P : Matrix Direction (CanonicalCell 𝒬) ℝ → Prop := fun A ↦
    IsJointCalendarFeasible q φ α (A .imp) (A .exp)
  have hP : ∀ A, P A → UnitCommitment.IsBinaryMatrix A := by
    intro A hA d j
    cases d
    · exact hA.1 j
    · exact hA.2.1 j
  have hne : ∃ A₀, P A₀ := ⟨0, isJointCalendarFeasible_zero q φ α⟩
  obtain ⟨AStar, hAStar, hmax⟩ := UnitCommitment.exists_max_of_finite_binary hP hne
    fun A ↦ stageAObjective vImp vExp (A .imp) (A .exp)
  exact ⟨AStar .imp, AStar .exp, hAStar, fun zImp zExp hz ↦
    hmax (Matrix.of fun d j ↦ match d with | .imp => zImp j | .exp => zExp j) hz⟩

/-- Lifting a jointly feasible canonical-cell calendar to physical hours preserves directional
non-overlap at every physical hour `t` and satisfies the annual restriction-hour budget. -/
theorem lifted_nonoverlap_and_budget_of_feasible {q : ℋ → 𝒬} {φ : ℋ → Fin 168} {α : ℝ}
    {zImp zExp : CanonicalCell 𝒬 → ℝ}
    (hfeas : IsJointCalendarFeasible q φ α zImp zExp) :
    (∀ t : ℋ, liftCalendar q φ zImp t + liftCalendar q φ zExp t ≤ 1) ∧
      ∑ t : ℋ, (liftCalendar q φ zImp t + liftCalendar q φ zExp t) ≤
        (annualBudget α (Fintype.card ℋ) : ℝ) := by
  refine ⟨fun t ↦ hfeas.2.2.1 (q t, φ t), ?_⟩
  have hsum : ∑ t : ℋ, (liftCalendar q φ zImp t + liftCalendar q φ zExp t) =
      ∑ t : ℋ, liftCalendar q φ (fun j ↦ zImp j + zExp j) t :=
    Finset.sum_congr rfl fun _ _ ↦ rfl
  rw [hsum, sum_liftCalendar_eq_sum_cellOccupancy]
  simpa only [nsmul_eq_mul] using hfeas.2.2.2

end StageAOptimization

/-! ### 3. PTDF network carrier -/

/-- Province-mapped Power Transfer Distribution Factor (PTDF) network carrying the bus-to-province
assignment `prov`, PTDF matrix `ptdf`, branch thermal ratings `rating`, and province-to-bus
disaggregation weights `weights`. -/
@[ext]
structure PTDFNetwork (ℬ 𝒩 ℒ : Type*) where
  /-- Assignment of each electrical bus to its province. -/
  prov : ℬ → 𝒩
  /-- PTDF matrix mapping bus injections to branch flows. -/
  ptdf : Matrix ℒ ℬ ℝ
  /-- Thermal rating `\bar{f}_\ell` for each branch `\ell`. -/
  rating : ℒ → ℝ
  /-- Province-to-bus disaggregation weights `W_{bn}`. -/
  weights : Matrix ℬ 𝒩 ℝ

namespace PTDFNetwork

section

variable {ℬ 𝒩 ℒ : Type*} [Fintype ℬ] (net : PTDFNetwork ℬ 𝒩 ℒ)

/-- Well-posedness conditions on a `PTDFNetwork`: strictly positive branch ratings, weights
supported on each province's own buses, nonnegative weights, and unit column sums per province. -/
def IsWellPosed : Prop :=
  (∀ ℓ : ℒ, 0 < net.rating ℓ) ∧
  (∀ (b : ℬ) (n : 𝒩), net.prov b ≠ n → net.weights b n = 0) ∧
  (∀ (b : ℬ) (n : 𝒩), 0 ≤ net.weights b n) ∧
  (∀ n : 𝒩, ∑ b : ℬ, net.weights b n = 1)

lemma isWellPosed_def :
    net.IsWellPosed =
      ((∀ ℓ : ℒ, 0 < net.rating ℓ) ∧
       (∀ (b : ℬ) (n : 𝒩), net.prov b ≠ n → net.weights b n = 0) ∧
       (∀ (b : ℬ) (n : 𝒩), 0 ≤ net.weights b n) ∧ (∀ n : 𝒩, ∑ b : ℬ, net.weights b n = 1)) := rfl

@[simp, grind =]
lemma isWellPosed_iff :
    net.IsWellPosed ↔
      (∀ ℓ : ℒ, 0 < net.rating ℓ) ∧
      (∀ (b : ℬ) (n : 𝒩), net.prov b ≠ n → net.weights b n = 0) ∧
      (∀ (b : ℬ) (n : 𝒩), 0 ≤ net.weights b n) ∧ (∀ n : 𝒩, ∑ b : ℬ, net.weights b n = 1) := Iff.rfl

/-- Set of electrical buses `\mathcal{B}_n` assigned to province `n`. -/
def provinceBuses [DecidableEq 𝒩] (n : 𝒩) : Finset ℬ :=
  Finset.univ.filter fun b : ℬ ↦ net.prov b = n

lemma provinceBuses_def [DecidableEq 𝒩] (n : 𝒩) :
    net.provinceBuses n = Finset.univ.filter fun b : ℬ ↦ net.prov b = n := rfl

@[simp, grind =]
lemma mem_provinceBuses_iff [DecidableEq 𝒩] (n : 𝒩) (b : ℬ) :
    b ∈ net.provinceBuses n ↔ net.prov b = n := by simp [provinceBuses_def]

/-- Every province in a well-posed `PTDFNetwork` has at least one assigned bus. -/
theorem provinceBuses_nonempty_of_wellPosed [DecidableEq 𝒩] {net : PTDFNetwork ℬ 𝒩 ℒ}
    (h : net.IsWellPosed) (n : 𝒩) : (net.provinceBuses n).Nonempty := by
  by_contra hEmpty
  have hzero : ∀ b : ℬ, net.weights b n = 0 := fun b ↦
    h.2.1 b n fun hEq ↦ hEmpty ⟨b, (mem_provinceBuses_iff net n b).mpr hEq⟩
  have hsum : ∑ b : ℬ, net.weights b n = 0 := Finset.sum_eq_zero fun b _ ↦ hzero b
  linarith [h.2.2.2 n]

/-- Applying `ElectricalNetwork.assignmentMatrix net.prov` to a bus vector `x` sums `x` over
`net.provinceBuses n` for each province `n`. -/
theorem assignmentMatrix_mulVec_eq_sum_provinceBuses [DecidableEq 𝒩] (x : ℬ → ℝ) (n : 𝒩) :
    (ElectricalNetwork.assignmentMatrix net.prov *ᵥ x) n =
      ∑ b ∈ net.provinceBuses n, x b := by
  simp [Matrix.mulVec, dotProduct, provinceBuses_def, Finset.sum_filter]

end

section SusceptanceBridge

variable {ℬ 𝒩 ℒ : Type*} [Fintype ℬ] [Fintype ℒ] [DecidableEq ℬ] [DecidableEq ℒ]

/-- Constructs a `PTDFNetwork` from a directed branch-susceptance network via
`ElectricalNetwork.slackReducedPTDF`. -/
noncomputable def ofSusceptanceNetwork (fromNode toNode : ℒ → ℬ) (b : ℒ → ℝ) (s : ℬ)
    (prov : ℬ → 𝒩) (rating : ℒ → ℝ) (weights : Matrix ℬ 𝒩 ℝ) : PTDFNetwork ℬ 𝒩 ℒ where
  prov := prov
  ptdf := ElectricalNetwork.slackReducedPTDF fromNode toNode b s
  rating := rating
  weights := weights

section
variable (fromNode toNode : ℒ → ℬ) (b : ℒ → ℝ) (s : ℬ)
  (prov : ℬ → 𝒩) (rating : ℒ → ℝ) (weights : Matrix ℬ 𝒩 ℝ)

lemma ofSusceptanceNetwork_def :
    ofSusceptanceNetwork fromNode toNode b s prov rating weights =
      ⟨prov, ElectricalNetwork.slackReducedPTDF fromNode toNode b s, rating, weights⟩ := rfl
@[simp, grind =] lemma ofSusceptanceNetwork_prov :
    (ofSusceptanceNetwork fromNode toNode b s prov rating weights).prov = prov := rfl
@[simp, grind =] lemma ofSusceptanceNetwork_ptdf :
    (ofSusceptanceNetwork fromNode toNode b s prov rating weights).ptdf =
      ElectricalNetwork.slackReducedPTDF fromNode toNode b s := rfl
@[simp, grind =] lemma ofSusceptanceNetwork_rating :
    (ofSusceptanceNetwork fromNode toNode b s prov rating weights).rating = rating := rfl
@[simp, grind =] lemma ofSusceptanceNetwork_weights :
    (ofSusceptanceNetwork fromNode toNode b s prov rating weights).weights = weights := rfl
end

end SusceptanceBridge

end PTDFNetwork

/-! ### 4. Stage C carriers -/

/-- Connection queue applicant record `g` carrying province, requested MW, energization year,
exogenous non-firm eligibility indicator, access direction profile, social priority, baseline
rank, and unique identifier. -/
@[ext]
structure GridApplicant (𝒩 𝒴 ℐ𝒟 : Type*) where
  /-- Province `n(g)` of the applicant. -/
  prov : 𝒩
  /-- Requested connection capacity `R_g` in MW. -/
  req : ℝ
  /-- Requested energization year `t_g`. -/
  energYear : 𝒴
  /-- Exogenous eligibility flag `e_g` (`some 1` means eligible; otherwise invalid/ineligible). -/
  eligFlag : Option ℤ
  /-- Relevant access direction set `\mathcal{D}_g`. -/
  dirs : ApplicantDirections
  /-- Social-priority indicator `s_g`. -/
  socialPriority : Bool
  /-- Baseline queue rank `\bar{b}_g`. -/
  baseRank : ℝ
  /-- Applicant identifier `\mathrm{ID}_g`. -/
  applicantId : ℐ𝒟

namespace GridApplicant

variable {𝒩 𝒴 ℐ𝒟 : Type*} (g : GridApplicant 𝒩 𝒴 ℐ𝒟)

/-- Common exogenous non-firm eligibility predicate: `true` if and only if `eligFlag = some 1`. -/
def isEligible : Bool := g.eligFlag == some 1

lemma isEligible_def : g.isEligible = (g.eligFlag == some 1) := rfl

@[simp, grind =]
lemma isEligible_iff : g.isEligible = true ↔ g.eligFlag = some 1 := by simp [isEligible_def]

@[simp, grind =]
lemma isEligible_eq_false_iff : g.isEligible = false ↔ g.eligFlag ≠ some 1 := by
  simp [isEligible_def]

end GridApplicant

/-- Economic, queue-horizon, intervention-capacity, and objective-weight parameters for Stage C. -/
@[ext]
structure StageCEconomics (𝒜 𝒩 𝒴 : Type*) where
  /-- Priority horizon `H` in years. -/
  horizon : ℕ
  /-- Earliest modeled planning year `y_{\min}`. -/
  minYear : ℤ
  /-- Uniformly derated fallback deliverability coefficient `\delta_C`. -/
  fallbackDeliv : ℝ
  /-- Fallback cost adjustment multiplier `s_C^{\mathrm{cost}}`. -/
  fallbackCostScale : ℝ
  /-- Repaired-route premium rate `\lambda_R^r`. -/
  repairPremiumRate : ℝ
  /-- Annual discount factor `\varrho_y`. -/
  discount : 𝒴 → ℝ
  /-- Annual fixed service charge `F_{ny}`. -/
  fixedCharge : 𝒩 → 𝒴 → ℝ
  /-- Annual contracted-capacity tariff coefficient `\tau^{\mathrm{MWc}}_{ny}`. -/
  firmContractCharge : 𝒩 → 𝒴 → ℝ
  /-- Binary availability indicator `\chi_{ay}` of intervention `a` in year `y`. -/
  interAvail : 𝒜 → 𝒴 → ℝ
  /-- Capacity credit `\Delta^p_{an}` of intervention `a` for pool `p` in province `n`. -/
  capCredit : Pool → 𝒜 → 𝒩 → ℝ
  /-- Baseline capacity envelope `\bar{K}^p_{ny}` in pool `p`, province `n`, year `y`. -/
  basePoolCap : Pool → 𝒩 → 𝒴 → ℝ
  /-- Operating recourse objective weight `\gamma_{\mathrm{rec}}`. -/
  recWeight : ℝ
  /-- Declared project value objective weight `\gamma_{\mathrm{val}}`. -/
  valWeight : ℝ
  /-- Terminal connection score objective weight `\lambda_{\mathrm{conn}}`. -/
  connWeight : ℝ

/-- Decision variables of a Stage-C contract routing, queue allocation, intervention, and
operating-recourse plan. -/
@[ext]
structure StageCAllocation (𝒢 𝒜 𝒩 𝒴 𝒬 «Σ» : Type*) where
  /-- Route selection indicator `\delta_{gX}`. -/
  routeSel : 𝒢 → Route → ℝ
  /-- Award-year indicator `w_{gy}`. -/
  awardYear : 𝒢 → 𝒴 → ℝ
  /-- Awarded capacity `a_{gyX}` in MW. -/
  awardCap : 𝒢 → 𝒴 → Route → ℝ
  /-- Pool selection indicator `\Delta^p_g`. -/
  poolSel : 𝒢 → Pool → ℝ
  /-- Linearized pool-award indicator `w^p_{gy}`. -/
  poolAwardYear : 𝒢 → Pool → 𝒴 → ℝ
  /-- Intervention selection variable `x_a`. -/
  intervene : 𝒜 → ℝ
  /-- Static-signature served quantity `u^d_{nyqk\sigma}`. -/
  staticServed : 𝒩 → 𝒴 → 𝒬 → Fin 168 → «Σ» → Direction → ℝ
  /-- Storage charging variable at province, year, canonical cell, and signature. -/
  storageCharge : 𝒩 → 𝒴 → 𝒬 → Fin 168 → «Σ» → ℝ
  /-- Storage discharging variable at province, year, canonical cell, and signature. -/
  storageDischarge : 𝒩 → 𝒴 → 𝒬 → Fin 168 → «Σ» → ℝ
  /-- Storage state-of-charge variable at province, year, canonical cell, and signature. -/
  storageSoc : 𝒩 → 𝒴 → 𝒬 → Fin 168 → «Σ» → ℝ

end Papers.arxiv_2610_15510

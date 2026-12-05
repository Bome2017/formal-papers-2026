module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. D. Khanh, V. V. H. Khoa, T. H. Mo,
   "Algebraic Farkas Lemma and Strong Duality for Perturbed Conic Linear Programming",
   arXiv:2601.10390, https://arxiv.org/abs/2601.10390. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2601_10390/README.md.
-/

public import Papers.arxiv_2601_10390.Perturbed

/-!
# Perturbed Farkas Lemmas and Algebraic Strong Duality (`arXiv:2601.10390v1`, Section 4)

This module formalizes Section 4 of `arXiv:2601.10390v1` under standard Lean axioms: the perturbed
and unperturbed Farkas lemmas, and the perturbed and unperturbed strong duality theorems,
together with the global Condition `(D)` and `(D^*)` equivalences.

## Main declarations

* `Papers.arxiv_2601_10390.ConicLP.farkas1_perturbed_iff`, `farkas1_iff`,
  `farkas2_perturbed_iff`, `farkas2_iff`.
* `Papers.arxiv_2601_10390.ConicLP.strongDuality1_perturbed_iff`, `strongDuality1_iff`,
  `strongDuality2_perturbed_iff`, `strongDuality2_iff`.
* `Papers.arxiv_2601_10390.ConicLP.conditionD_iff_forall_farkas1`,
  `conditionDStar_iff_forall_farkas2`, `conditionD_iff_forall_strongDuality1`,
  `conditionDStar_iff_forall_strongDuality2`.

## Source correspondence

`add-motivation-N.tex` (Section 4):
* `\label{theo:fixz}`: `ConicLP.farkas1_perturbed_iff`.
* `\label{Farkas1ILP}`: `ConicLP.farkas1_iff`.
* `\label{theo:fixy}`: `ConicLP.farkas2_perturbed_iff`.
* `\label{Farkas2ILP}`: `ConicLP.farkas2_iff`.
* `\label{strongduality1-z}`: `ConicLP.strongDuality1_perturbed_iff`.
* `\label{strongduality1}`: `ConicLP.strongDuality1_iff`.
* `\label{strongduality2-y}`: `ConicLP.strongDuality2_perturbed_iff`.
* `\label{strongduality2}`: `ConicLP.strongDuality2_iff`.

## Formalization Notes

None.
-/

@[expose] public section

open Set

namespace Papers.arxiv_2601_10390

namespace ConicLP

section FarkasAndDuality

variable {X Y Z W : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  [AddCommGroup Z] [Module ℝ Z] [AddCommGroup W] [Module ℝ W]
  (lp : ConicLP X Y Z W)

/-! ### Auxiliary slice predicates -/

/-- The `z`-perturbed primal feasible set `{x ∈ P | A x - b - z ∈ Q}`. -/
def perturbedPrimalFeasible (z : Z) : Set X :=
  {x : X | x ∈ lp.P ∧ lp.A x - lp.b - z ∈ lp.Q}

/-- The `y`-perturbed dual feasible set `{w ∈ Q^* | -A^* w + c - y ∈ P^*}`. -/
def perturbedDualFeasible (y : Y) : Set W :=
  {w : W | w ∈ lp.dualConeQ ∧ -lp.A_adj w + lp.c - y ∈ lp.dualConeP}

@[simp, grind =] lemma mem_perturbedPrimalFeasible_iff {z : Z} {x : X} :
    x ∈ lp.perturbedPrimalFeasible z ↔ x ∈ lp.P ∧ lp.A x - lp.b - z ∈ lp.Q := .rfl

@[simp, grind =] lemma mem_perturbedDualFeasible_iff {y : Y} {w : W} :
    w ∈ lp.perturbedDualFeasible y ↔ w ∈ lp.dualConeQ ∧ -lp.A_adj w + lp.c - y ∈ lp.dualConeP :=
  .rfl

@[simp] lemma perturbedPrimalFeasible_zero : lp.perturbedPrimalFeasible 0 = lp.primalFeasible := by
  ext x
  simp only [mem_perturbedPrimalFeasible_iff, sub_zero, mem_primalFeasible_iff]

@[simp] lemma perturbedDualFeasible_zero : lp.perturbedDualFeasible 0 = lp.dualFeasible := by
  ext w
  simp only [mem_perturbedDualFeasible_iff, sub_zero, mem_dualFeasible_iff]

/-- Slice equality `\mathcal{H} ∩ ({z} × ℝ) = \mathcal{N} ∩ ({z} × ℝ)`. -/
def sliceHEqN (z : Z) : Prop :=
  {r : ℝ | (z, r) ∈ lp.primalEpigraphH} = {r : ℝ | (z, r) ∈ lp.epigraphN}

/-- Slice equality `\mathcal{K} ∩ ({y} × ℝ) = \mathcal{M} ∩ ({y} × ℝ)`. -/
def sliceKEqM (y : Y) : Prop :=
  {r : ℝ | (y, r) ∈ lp.dualHypographK} = {r : ℝ | (y, r) ∈ lp.hypographM}

lemma sliceHEqN_iff_inter_eq {z : Z} :
    lp.sliceHEqN z ↔
      lp.primalEpigraphH ∩ (({z} : Set Z) ×ˢ (univ : Set ℝ)) =
        lp.epigraphN ∩ (({z} : Set Z) ×ˢ (univ : Set ℝ)) := by
  constructor
  · intro h
    ext ⟨z', r⟩
    simp only [mem_inter_iff, mem_prod, mem_singleton_iff, mem_univ, and_true, and_congr_left_iff]
    rintro rfl
    have := congrArg (r ∈ ·) h
    simpa using this
  · intro h
    ext r
    have := congrArg ((z, r) ∈ ·) h
    simpa using this

lemma sliceKEqM_iff_inter_eq {y : Y} :
    lp.sliceKEqM y ↔
      lp.dualHypographK ∩ (({y} : Set Y) ×ˢ (univ : Set ℝ)) =
        lp.hypographM ∩ (({y} : Set Y) ×ˢ (univ : Set ℝ)) := by
  constructor
  · intro h
    ext ⟨y', r⟩
    simp only [mem_inter_iff, mem_prod, mem_singleton_iff, mem_univ, and_true, and_congr_left_iff]
    rintro rfl
    have := congrArg (r ∈ ·) h
    simpa using this
  · intro h
    ext r
    have := congrArg ((y, r) ∈ ·) h
    simpa using this

/-! ### Algebraic perturbed Farkas lemmas -/

/-- **Perturbed Farkas lemma 1**: for a fixed `z : Z`, the slice identity
`\mathcal{H} ∩ ({z} × ℝ) = \mathcal{N} ∩ ({z} × ℝ)` holds iff for every `α : ℝ`, dual upper bound
`∀ w ∈ F(D), ⟨b + z, w⟩ ≤ α` is equivalent to perturbed primal attainment
`∃ x ∈ P, A x - b - z ∈ Q ∧ ⟨x, c⟩ ≤ α`. -/
theorem farkas1_perturbed_iff (z : Z) :
    lp.sliceHEqN z ↔
      ∀ α : ℝ,
        (∀ w ∈ lp.dualFeasible, lp.zw.pairing (lp.b + z) w ≤ α) ↔
          ∃ x ∈ lp.P, lp.A x - lp.b - z ∈ lp.Q ∧ lp.xy.pairing x lp.c ≤ α := by
  have hb_imp_a : ∀ α : ℝ,
      (∃ x ∈ lp.P, lp.A x - lp.b - z ∈ lp.Q ∧ lp.xy.pairing x lp.c ≤ α) →
        ∀ w ∈ lp.dualFeasible, lp.zw.pairing (lp.b + z) w ≤ α := by
    rintro α ⟨x, hx, hAx, hxc⟩ w hw
    have hmemH : (z, α) ∈ lp.primalEpigraphH :=
      ⟨x, hx, lp.A x - lp.b - z, hAx, sub_sub_cancel _ _, hxc⟩
    exact (lp.mem_epigraphN_iff_forall_dualFeasible.mp
      (lp.primalEpigraphH_subset_epigraphN hmemH)) w hw
  constructor
  · intro hslice α
    refine ⟨fun hbd ↦ ?_, hb_imp_a α⟩
    have hmemN : (z, α) ∈ lp.epigraphN :=
      lp.mem_epigraphN_iff_forall_dualFeasible.mpr hbd
    have hmemH : (z, α) ∈ lp.primalEpigraphH := by
      have : α ∈ {r : ℝ | (z, r) ∈ lp.epigraphN} := hmemN
      rw [← hslice] at this
      exact this
    obtain ⟨x, hx, q, hq, hz, hxc⟩ := hmemH
    refine ⟨x, hx, ?_, hxc⟩
    have hsub : lp.A x - lp.b - z = q := by
      calc lp.A x - lp.b - z = lp.A x - lp.b - (lp.A x - lp.b - q) := by rw [hz]
        _ = q := by abel
    rwa [hsub]
  · intro hfa
    ext α
    refine ⟨fun hH ↦ lp.primalEpigraphH_subset_epigraphN hH, fun hN ↦ ?_⟩
    have hbd := lp.mem_epigraphN_iff_forall_dualFeasible.mp hN
    obtain ⟨x, hx, hAx, hxc⟩ := (hfa α).mp hbd
    exact ⟨x, hx, lp.A x - lp.b - z, hAx, sub_sub_cancel _ _, hxc⟩

/-- **Farkas lemma 1** (`z = 0`): `\mathcal{H} ∩ ({0} × ℝ) = \mathcal{N} ∩ ({0} × ℝ)` iff for
every `α : ℝ`, `∀ w ∈ F(D), ⟨b, w⟩ ≤ α` is equivalent to `∃ x ∈ F(P), ⟨x, c⟩ ≤ α`. -/
theorem farkas1_iff :
    lp.sliceHEqN 0 ↔
      ∀ α : ℝ,
        (∀ w ∈ lp.dualFeasible, lp.zw.pairing lp.b w ≤ α) ↔
          ∃ x ∈ lp.primalFeasible, lp.xy.pairing x lp.c ≤ α := by
  simpa [add_zero, and_assoc] using lp.farkas1_perturbed_iff 0

/-- **Perturbed Farkas lemma 2**: for a fixed `y : Y`, the slice identity
`\mathcal{K} ∩ ({y} × ℝ) = \mathcal{M} ∩ ({y} × ℝ)` holds iff for every `α : ℝ`, primal lower
bound `∀ x ∈ F(P), α ≤ ⟨x, c - y⟩` is equivalent to perturbed dual attainment
`∃ w ∈ Q^*, -A^* w + c - y ∈ P^* ∧ α ≤ ⟨b, w⟩`. -/
theorem farkas2_perturbed_iff (y : Y) :
    lp.sliceKEqM y ↔
      ∀ α : ℝ,
        (∀ x ∈ lp.primalFeasible, α ≤ lp.xy.pairing x (lp.c - y)) ↔
          ∃ w ∈ lp.dualConeQ, -lp.A_adj w + lp.c - y ∈ lp.dualConeP ∧
            α ≤ lp.zw.pairing lp.b w := by
  have hb_imp_a : ∀ α : ℝ,
      (∃ w ∈ lp.dualConeQ, -lp.A_adj w + lp.c - y ∈ lp.dualConeP ∧ α ≤ lp.zw.pairing lp.b w) →
        ∀ x ∈ lp.primalFeasible, α ≤ lp.xy.pairing x (lp.c - y) := by
    rintro α ⟨w, hw, hp, hbw⟩ x hx
    have hmemK : (y, α) ∈ lp.dualHypographK :=
      ⟨w, hw, -lp.A_adj w + lp.c - y, hp, sub_sub_cancel _ _, hbw⟩
    exact (lp.mem_hypographM_iff_forall_primalFeasible.mp
      (lp.dualHypographK_subset_hypographM hmemK)) x hx
  constructor
  · intro hslice α
    refine ⟨fun hbd ↦ ?_, hb_imp_a α⟩
    have hmemM : (y, α) ∈ lp.hypographM :=
      lp.mem_hypographM_iff_forall_primalFeasible.mpr hbd
    have hmemK : (y, α) ∈ lp.dualHypographK := by
      have : α ∈ {r : ℝ | (y, r) ∈ lp.hypographM} := hmemM
      rw [← hslice] at this
      exact this
    obtain ⟨w, hw, p, hp, hy, hbw⟩ := hmemK
    refine ⟨w, hw, ?_, hbw⟩
    have hsub : -lp.A_adj w + lp.c - y = p := by
      calc -lp.A_adj w + lp.c - y = -lp.A_adj w + lp.c - (-lp.A_adj w + lp.c - p) := by rw [hy]
        _ = p := by abel
    rwa [hsub]
  · intro hfa
    ext α
    refine ⟨fun hK ↦ lp.dualHypographK_subset_hypographM hK, fun hM ↦ ?_⟩
    have hbd := lp.mem_hypographM_iff_forall_primalFeasible.mp hM
    obtain ⟨w, hw, hp, hbw⟩ := (hfa α).mp hbd
    exact ⟨w, hw, -lp.A_adj w + lp.c - y, hp, sub_sub_cancel _ _, hbw⟩

/-- **Farkas lemma 2** (`y = 0`): `\mathcal{K} ∩ ({0} × ℝ) = \mathcal{M} ∩ ({0} × ℝ)` iff for
every `α : ℝ`, `∀ x ∈ F(P), α ≤ ⟨x, c⟩` is equivalent to `∃ w ∈ F(D), α ≤ ⟨b, w⟩`. -/
theorem farkas2_iff :
    lp.sliceKEqM 0 ↔
      ∀ α : ℝ,
        (∀ x ∈ lp.primalFeasible, α ≤ lp.xy.pairing x lp.c) ↔
          ∃ w ∈ lp.dualFeasible, α ≤ lp.zw.pairing lp.b w := by
  simpa [sub_zero, and_assoc] using lp.farkas2_perturbed_iff 0

lemma conditionD_iff_forall_sliceHEqN : lp.ConditionD ↔ ∀ z : Z, lp.sliceHEqN z := by
  constructor
  · intro hD z
    ext r
    have := congrArg ((z, r) ∈ ·) hD
    simpa using this
  · intro h
    ext ⟨z, r⟩
    have := congrArg (r ∈ ·) (h z)
    simpa using this

lemma conditionDStar_iff_forall_sliceKEqM : lp.ConditionDStar ↔ ∀ y : Y, lp.sliceKEqM y := by
  constructor
  · intro hDs y
    ext r
    have := congrArg ((y, r) ∈ ·) hDs
    simpa using this
  · intro h
    ext ⟨y, r⟩
    have := congrArg (r ∈ ·) (h y)
    simpa using this

/-- Global Condition `(D)` equivalence for Perturbed Farkas Lemma 1. -/
theorem conditionD_iff_forall_farkas1 :
    lp.ConditionD ↔
      ∀ (z : Z) (α : ℝ),
        (∀ w ∈ lp.dualFeasible, lp.zw.pairing (lp.b + z) w ≤ α) ↔
          ∃ x ∈ lp.P, lp.A x - lp.b - z ∈ lp.Q ∧ lp.xy.pairing x lp.c ≤ α := by
  rw [lp.conditionD_iff_forall_sliceHEqN]
  exact forall_congr' fun z ↦ lp.farkas1_perturbed_iff z

/-- Global Condition `(D^*)` equivalence for Perturbed Farkas Lemma 2. -/
theorem conditionDStar_iff_forall_farkas2 :
    lp.ConditionDStar ↔
      ∀ (y : Y) (α : ℝ),
        (∀ x ∈ lp.primalFeasible, α ≤ lp.xy.pairing x (lp.c - y)) ↔
          ∃ w ∈ lp.dualConeQ, -lp.A_adj w + lp.c - y ∈ lp.dualConeP ∧
            α ≤ lp.zw.pairing lp.b w := by
  rw [lp.conditionDStar_iff_forall_sliceKEqM]
  exact forall_congr' fun y ↦ lp.farkas2_perturbed_iff y

/-! ### Algebraic perturbed strong duality -/

/-- Attainment and zero-gap predicate for `z`-perturbed strong duality 1:
`min_{x ∈ P, Ax - b - z ∈ Q} ⟨x, c⟩ = sup_{w ∈ F(D)} ⟨b + z, w⟩` (with finite common real value
attained by some `xbar ∈ P` satisfying `Axbar - b - z ∈ Q`). -/
def PerturbedStrongDuality1 (z : Z) : Prop :=
  ∃ xbar ∈ lp.perturbedPrimalFeasible z,
    (∀ x ∈ lp.perturbedPrimalFeasible z, lp.xy.pairing xbar lp.c ≤ lp.xy.pairing x lp.c) ∧
      (lp.xy.pairing xbar lp.c : EReal) = lp.perturbedDualVal z

/-- Dual-attainment and zero-gap predicate for `y`-perturbed strong duality 2:
`inf_{x ∈ F(P)} ⟨x, c - y⟩ = max_{w ∈ Q^*, -A^* w + c - y ∈ P^*} ⟨b, w⟩` (with finite common real
value attained by some `wbar ∈ Q^*` satisfying `-A^* wbar + c - y ∈ P^*`). -/
def PerturbedStrongDuality2 (y : Y) : Prop :=
  ∃ wbar ∈ lp.perturbedDualFeasible y,
    (∀ w ∈ lp.perturbedDualFeasible y, lp.zw.pairing lp.b w ≤ lp.zw.pairing lp.b wbar) ∧
      lp.perturbedPrimalVal y = (lp.zw.pairing lp.b wbar : EReal)

/-- **Perturbed strong duality 1**: under dual consistency `F(\mathcal{D}).Nonempty`, for any
fixed `z : Z`, `{r | (z, r) ∈ \mathcal{H}}` is nonempty and equals `{r | (z, r) ∈ \mathcal{N}}`
if and only if the `z`-perturbed primal problem attains its minimum and equals
`v_{\mathcal{D}}(z)`. -/
theorem strongDuality1_perturbed_iff (hD : lp.dualFeasible.Nonempty) (z : Z) :
    ({r : ℝ | (z, r) ∈ lp.primalEpigraphH}.Nonempty ∧ lp.sliceHEqN z) ↔
      lp.PerturbedStrongDuality1 z := by
  constructor
  · rintro ⟨⟨r₀, hr₀⟩, hslice⟩
    have hx₀_ne : (lp.perturbedPrimalFeasible z).Nonempty := by
      obtain ⟨x, hx, q, hq, hz, _⟩ := hr₀
      refine ⟨x, hx, ?_⟩
      have hsub : lp.A x - lp.b - z = q := by
        calc lp.A x - lp.b - z = lp.A x - lp.b - (lp.A x - lp.b - q) := by rw [hz]
          _ = q := by abel
      rwa [hsub]
    have hweak : ∀ x ∈ lp.perturbedPrimalFeasible z,
        lp.perturbedDualVal z ≤ (lp.xy.pairing x lp.c : EReal) := by
      intro x hx
      rw [lp.perturbedDualVal_le_iff]
      intro w hw
      rw [EReal.coe_le_coe_iff]
      exact (lp.mem_epigraphN_iff_forall_dualFeasible.mp
        (lp.primalEpigraphH_subset_epigraphN ⟨x, hx.1, lp.A x - lp.b - z, hx.2,
          sub_sub_cancel _ _, le_rfl⟩)) w hw
    have hbot : ⊥ < lp.perturbedDualVal z := lp.bot_lt_perturbedDualVal_of_nonempty hD z
    obtain ⟨x₀, hx₀⟩ := hx₀_ne
    have htop : lp.perturbedDualVal z < ⊤ :=
      (hweak x₀ hx₀).trans_lt (EReal.coe_lt_top _)
    let α : ℝ := (lp.perturbedDualVal z).toReal
    have hα : lp.perturbedDualVal z = (α : EReal) := (EReal.coe_toReal htop.ne hbot.ne').symm
    have hbd : ∀ w ∈ lp.dualFeasible, lp.zw.pairing (lp.b + z) w ≤ α := by
      intro w hw
      exact EReal.coe_le_coe_iff.mp ((lp.le_perturbedDualVal_of_mem hw).trans hα.le)
    obtain ⟨xbar, hxbarP, hAxbar, hle_α⟩ := ((lp.farkas1_perturbed_iff z).mp hslice α).mp hbd
    have hge_α : α ≤ lp.xy.pairing xbar lp.c := by
      exact EReal.coe_le_coe_iff.mp (hα ▸ hweak xbar ⟨hxbarP, hAxbar⟩)
    have hval_eq : lp.xy.pairing xbar lp.c = α := le_antisymm hle_α hge_α
    refine ⟨xbar, ⟨hxbarP, hAxbar⟩, fun x hx ↦ ?_, by rw [hval_eq, hα]⟩
    exact EReal.coe_le_coe_iff.mp (hval_eq.symm ▸ hα ▸ hweak x hx)
  · rintro ⟨xbar, hxbar, hmin, heq⟩
    have hne : {r : ℝ | (z, r) ∈ lp.primalEpigraphH}.Nonempty :=
      ⟨lp.xy.pairing xbar lp.c, xbar, hxbar.1, lp.A xbar - lp.b - z, hxbar.2,
        sub_sub_cancel _ _, le_rfl⟩
    refine ⟨hne, (lp.farkas1_perturbed_iff z).mpr fun α ↦ ⟨fun hbd ↦ ?_, ?_⟩⟩
    · have hle_val : lp.perturbedDualVal z ≤ (α : EReal) :=
        lp.perturbedDualVal_le_iff.mpr fun w hw ↦ EReal.coe_le_coe_iff.mpr (hbd w hw)
      have hxbar_le : lp.xy.pairing xbar lp.c ≤ α :=
        EReal.coe_le_coe_iff.mp (heq.symm ▸ hle_val)
      exact ⟨xbar, hxbar.1, hxbar.2, hxbar_le⟩
    · rintro ⟨x, hx, hAx, hxc⟩ w hw
      have hmem : (z, lp.xy.pairing x lp.c) ∈ lp.primalEpigraphH :=
        ⟨x, hx, lp.A x - lp.b - z, hAx, sub_sub_cancel _ _, le_rfl⟩
      exact ((lp.mem_epigraphN_iff_forall_dualFeasible.mp
        (lp.primalEpigraphH_subset_epigraphN hmem)) w hw).trans hxc

/-- **Strong duality 1** (`z = 0`): under primal and dual consistency `F(\mathcal{P}).Nonempty`
and `F(\mathcal{D}).Nonempty`, `\mathcal{H} ∩ ({0} × ℝ) = \mathcal{N} ∩ ({0} × ℝ)` if and only if
`min_{x ∈ F(P)} ⟨x, c⟩ = sup_{w ∈ F(D)} ⟨b, w⟩` (the primal attains its minimum and zero duality
gap holds). -/
theorem strongDuality1_iff (hP : lp.primalFeasible.Nonempty) (hD : lp.dualFeasible.Nonempty) :
    lp.sliceHEqN 0 ↔
      ∃ xbar ∈ lp.primalFeasible, lp.IsPrimalOptimal xbar ∧
        (lp.xy.pairing xbar lp.c : EReal) = lp.dualVal := by
  have hne : {r : ℝ | ((0 : Z), r) ∈ lp.primalEpigraphH}.Nonempty := by
    obtain ⟨x, hx⟩ := hP
    exact ⟨lp.xy.pairing x lp.c, x, hx.1, lp.A x - lp.b, hx.2, sub_self _, le_rfl⟩
  have h := lp.strongDuality1_perturbed_iff hD 0
  rw [and_iff_right hne] at h
  refine h.trans ⟨?_, ?_⟩
  · rintro ⟨xbar, hxbar, hmin, heq⟩
    rw [perturbedPrimalFeasible_zero] at hxbar hmin
    rw [perturbedDualVal_zero] at heq
    exact ⟨xbar, hxbar, ⟨hxbar, hmin⟩, heq⟩
  · rintro ⟨xbar, hxbar, hopt, heq⟩
    refine ⟨xbar, ?_, ?_, ?_⟩
    · rwa [perturbedPrimalFeasible_zero]
    · intro x hx
      rw [perturbedPrimalFeasible_zero] at hx
      exact hopt.2 x hx
    · rwa [perturbedDualVal_zero]

/-- **Perturbed strong duality 2**: under primal consistency `F(\mathcal{P}).Nonempty`, for any
fixed `y : Y`, `{r | (y, r) ∈ \mathcal{K}}` is nonempty and equals `{r | (y, r) ∈ \mathcal{M}}`
if and only if the `y`-perturbed dual problem attains its maximum and equals
`v_{\mathcal{P}}(y)`. -/
theorem strongDuality2_perturbed_iff (hP : lp.primalFeasible.Nonempty) (y : Y) :
    ({r : ℝ | (y, r) ∈ lp.dualHypographK}.Nonempty ∧ lp.sliceKEqM y) ↔
      lp.PerturbedStrongDuality2 y := by
  constructor
  · rintro ⟨⟨r₀, hr₀⟩, hslice⟩
    have hw₀_ne : (lp.perturbedDualFeasible y).Nonempty := by
      obtain ⟨w, hw, p, hp, hy, _⟩ := hr₀
      refine ⟨w, hw, ?_⟩
      have hsub : -lp.A_adj w + lp.c - y = p := by
        calc -lp.A_adj w + lp.c - y = -lp.A_adj w + lp.c - (-lp.A_adj w + lp.c - p) := by rw [hy]
          _ = p := by abel
      rwa [hsub]
    have hweak : ∀ w ∈ lp.perturbedDualFeasible y,
        (lp.zw.pairing lp.b w : EReal) ≤ lp.perturbedPrimalVal y := by
      intro w hw
      rw [lp.le_perturbedPrimalVal_iff]
      intro x hx
      rw [EReal.coe_le_coe_iff]
      exact (lp.mem_hypographM_iff_forall_primalFeasible.mp
        (lp.dualHypographK_subset_hypographM ⟨w, hw.1, -lp.A_adj w + lp.c - y, hw.2,
          sub_sub_cancel _ _, le_rfl⟩)) x hx
    have htop : lp.perturbedPrimalVal y < ⊤ := lp.perturbedPrimalVal_lt_top_of_nonempty hP y
    obtain ⟨w₀, hw₀⟩ := hw₀_ne
    have hbot : ⊥ < lp.perturbedPrimalVal y :=
      (EReal.bot_lt_coe _).trans_le (hweak w₀ hw₀)
    let α : ℝ := (lp.perturbedPrimalVal y).toReal
    have hα : lp.perturbedPrimalVal y = (α : EReal) := (EReal.coe_toReal htop.ne hbot.ne').symm
    have hbd : ∀ x ∈ lp.primalFeasible, α ≤ lp.xy.pairing x (lp.c - y) := by
      intro x hx
      exact EReal.coe_le_coe_iff.mp (hα.symm ▸ lp.perturbedPrimalVal_le_of_mem hx)
    obtain ⟨wbar, hwbarQ, hAwbar, hge_α⟩ := ((lp.farkas2_perturbed_iff y).mp hslice α).mp hbd
    have hle_α : lp.zw.pairing lp.b wbar ≤ α := by
      exact EReal.coe_le_coe_iff.mp (hα ▸ hweak wbar ⟨hwbarQ, hAwbar⟩)
    have hval_eq : lp.zw.pairing lp.b wbar = α := le_antisymm hle_α hge_α
    refine ⟨wbar, ⟨hwbarQ, hAwbar⟩, fun w hw ↦ ?_, by rw [hval_eq, hα]⟩
    exact EReal.coe_le_coe_iff.mp (hval_eq.symm ▸ hα ▸ hweak w hw)
  · rintro ⟨wbar, hwbar, hmax, heq⟩
    have hne : {r : ℝ | (y, r) ∈ lp.dualHypographK}.Nonempty :=
      ⟨lp.zw.pairing lp.b wbar, wbar, hwbar.1, -lp.A_adj wbar + lp.c - y, hwbar.2,
        sub_sub_cancel _ _, le_rfl⟩
    refine ⟨hne, (lp.farkas2_perturbed_iff y).mpr fun α ↦ ⟨fun hbd ↦ ?_, ?_⟩⟩
    · have hle_val : (α : EReal) ≤ lp.perturbedPrimalVal y :=
        lp.le_perturbedPrimalVal_iff.mpr fun x hx ↦ EReal.coe_le_coe_iff.mpr (hbd x hx)
      have hα_le : α ≤ lp.zw.pairing lp.b wbar :=
        EReal.coe_le_coe_iff.mp (heq ▸ hle_val)
      exact ⟨wbar, hwbar.1, hwbar.2, hα_le⟩
    · rintro ⟨w, hw, hp, hbw⟩ x hx
      have hmem : (y, lp.zw.pairing lp.b w) ∈ lp.dualHypographK :=
        ⟨w, hw, -lp.A_adj w + lp.c - y, hp, sub_sub_cancel _ _, le_rfl⟩
      exact hbw.trans ((lp.mem_hypographM_iff_forall_primalFeasible.mp
        (lp.dualHypographK_subset_hypographM hmem)) x hx)

/-- **Strong duality 2** (`y = 0`): under primal and dual consistency `F(\mathcal{P}).Nonempty`
and `F(\mathcal{D}).Nonempty`, `\mathcal{K} ∩ ({0} × ℝ) = \mathcal{M} ∩ ({0} × ℝ)` if and only if
`inf_{x ∈ F(P)} ⟨x, c⟩ = max_{w ∈ F(D)} ⟨b, w⟩` (the dual attains its maximum and zero duality
gap holds). -/
theorem strongDuality2_iff (hP : lp.primalFeasible.Nonempty) (hD : lp.dualFeasible.Nonempty) :
    lp.sliceKEqM 0 ↔
      ∃ wbar ∈ lp.dualFeasible, lp.IsDualOptimal wbar ∧
        lp.primalVal = (lp.zw.pairing lp.b wbar : EReal) := by
  have hne : {r : ℝ | ((0 : Y), r) ∈ lp.dualHypographK}.Nonempty := by
    obtain ⟨w, hw⟩ := hD
    exact ⟨lp.zw.pairing lp.b w, w, hw.1, -lp.A_adj w + lp.c, hw.2, sub_self _, le_rfl⟩
  have h := lp.strongDuality2_perturbed_iff hP 0
  rw [and_iff_right hne] at h
  refine h.trans ⟨?_, ?_⟩
  · rintro ⟨wbar, hwbar, hmax, heq⟩
    rw [perturbedDualFeasible_zero] at hwbar hmax
    rw [perturbedPrimalVal_zero] at heq
    exact ⟨wbar, hwbar, ⟨hwbar, hmax⟩, heq⟩
  · rintro ⟨wbar, hwbar, hopt, heq⟩
    refine ⟨wbar, ?_, ?_, ?_⟩
    · rwa [perturbedDualFeasible_zero]
    · intro w hw
      rw [perturbedDualFeasible_zero] at hw
      exact hopt.2 w hw
    · rwa [perturbedPrimalVal_zero]

/-- Global Condition `(D)` characterization of perturbed strong duality 1: assuming
`F(\mathcal{D}).Nonempty`, Condition `(D)` holds iff for every `z ∈ dom v_{\mathcal{D}}`,
perturbed strong duality 1 holds at `z`. -/
theorem conditionD_iff_forall_strongDuality1 (hD : lp.dualFeasible.Nonempty) :
    lp.ConditionD ↔
      ∀ z ∈ lp.domPerturbedDualVal, lp.PerturbedStrongDuality1 z := by
  rw [lp.conditionD_iff_forall_sliceHEqN]
  constructor
  · intro h z hz
    have hbot : ⊥ < lp.perturbedDualVal z := lp.bot_lt_perturbedDualVal_of_nonempty hD z
    let r₀ : ℝ := (lp.perturbedDualVal z).toReal
    have hr₀ : (z, r₀) ∈ lp.epigraphN := by
      rw [mem_epigraphN_iff, EReal.coe_toReal hz.ne hbot.ne']
    have hr₀H : (z, r₀) ∈ lp.primalEpigraphH := by
      have : r₀ ∈ {r : ℝ | (z, r) ∈ lp.epigraphN} := hr₀
      rw [← h z] at this
      exact this
    exact (lp.strongDuality1_perturbed_iff hD z).mp ⟨⟨r₀, hr₀H⟩, h z⟩
  · intro h z
    ext r
    refine ⟨fun hH ↦ lp.primalEpigraphH_subset_epigraphN hH, fun hN ↦ ?_⟩
    have hz : z ∈ lp.domPerturbedDualVal := (lp.mem_epigraphN_iff_mem_dom.mp hN).1
    have hslice := ((lp.strongDuality1_perturbed_iff hD z).mpr (h z hz)).2
    have : r ∈ {r : ℝ | (z, r) ∈ lp.epigraphN} := hN
    rwa [← hslice] at this

/-- Global Condition `(D^*)` characterization of perturbed strong duality 2: assuming
`F(\mathcal{P}).Nonempty`, Condition `(D^*)` holds iff for every `y ∈ dom v_{\mathcal{P}}`,
perturbed strong duality 2 holds at `y`. -/
theorem conditionDStar_iff_forall_strongDuality2 (hP : lp.primalFeasible.Nonempty) :
    lp.ConditionDStar ↔
      ∀ y ∈ lp.domPerturbedPrimalVal, lp.PerturbedStrongDuality2 y := by
  rw [lp.conditionDStar_iff_forall_sliceKEqM]
  constructor
  · intro h y hy
    have htop : lp.perturbedPrimalVal y < ⊤ := lp.perturbedPrimalVal_lt_top_of_nonempty hP y
    let r₀ : ℝ := (lp.perturbedPrimalVal y).toReal
    have hr₀ : (y, r₀) ∈ lp.hypographM := by
      rw [mem_hypographM_iff, EReal.coe_toReal htop.ne hy.ne']
    have hr₀K : (y, r₀) ∈ lp.dualHypographK := by
      have : r₀ ∈ {r : ℝ | (y, r) ∈ lp.hypographM} := hr₀
      rw [← h y] at this
      exact this
    exact (lp.strongDuality2_perturbed_iff hP y).mp ⟨⟨r₀, hr₀K⟩, h y⟩
  · intro h y
    ext r
    refine ⟨fun hK ↦ lp.dualHypographK_subset_hypographM hK, fun hM ↦ ?_⟩
    have hy : y ∈ lp.domPerturbedPrimalVal := (lp.mem_hypographM_iff_mem_dom.mp hM).1
    have hslice := ((lp.strongDuality2_perturbed_iff hP y).mpr (h y hy)).2
    have : r ∈ {r : ℝ | (y, r) ∈ lp.hypographM} := hM
    rwa [← hslice] at this

end FarkasAndDuality

end ConicLP

end Papers.arxiv_2601_10390

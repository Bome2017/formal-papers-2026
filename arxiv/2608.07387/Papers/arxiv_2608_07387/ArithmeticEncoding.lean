module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander W. Kocurek, James Walsh, Yale
   Weiss, "Stalnaker's logical problem of conditionals is unsolvable", arXiv:2608.07387,
   https://arxiv.org/abs/2608.07387v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_07387.WorldAndDomainOrders
public import Mathlib.Order.Hom.Basic
import Mathlib.Order.WellFounded

/-!
# Encoding First-Order Arithmetic in Weakly Stalnakerian Models

This module formalizes the second half of Section 3 (`\label{sec:proof}`, lines 624–780) of
Kocurek, Walsh, and Weiss, *Stalnaker's logical problem of conditionals is unsolvable*
(`arXiv:2608.07387v1`), under standard Lean axioms:

- **Zero and Successor Formulas (lines 629–632)**: `ZForm`, `SForm` (binding fresh `x + 1` and
  `max x y + 1`), semantic extensions `ZwSet`, `SwRel`, and quotient successor `SwQuotRel`.
- **Axioms `(Ax1)`–`(Ax3)` & Lemma 7
  (`\label{lem:nat}`, lines 634–671)**: `nwQuotOrderIsoNat : NwQuot hF w ≃o ℕ`, `<`-minimum class
  `zeroQuot`, and identification of `SwQuotRel` / `SwRel` with natural-number successor.
- **Axioms `(Ax4)`–`(Ax8)`, `axConj`, and Lemma 8 (lines 674–780)**: semantic ternary
  relations `AwRel` and `MwRel`, together with `awRel_iff_add` and `mwRel_iff_mul`.
-/

public section

namespace Papers.arxiv_2608_07387

open ConditionalLogic

universe u v

/-! ### 1. Syntactic Definitions for Zero and Successor -/

/-- Syntactic zero predicate $Z(x) \coloneqq N(x) \land \neg \exists y\, (y < x)$, binding fresh
variable `x + 1` so no capture occurs for any `x : ℕ`. -/
def ZForm (x : ℕ) : CondFormula := (NForm x).and (.neg (.ex (x + 1) (ltForm (x + 1) x)))
theorem ZForm_def (x : ℕ) :
    ZForm x = (NForm x).and (.neg (.ex (x + 1) (ltForm (x + 1) x))) := by rfl

/-- Syntactic successor predicate
$S(x, y) \coloneqq x < y \land \neg \exists z\, (x < z \land z < y)$, binding fresh variable
`max x y + 1` so no capture occurs for any `x, y : ℕ`. -/
def SForm (x y : ℕ) : CondFormula :=
  let z := max x y + 1
  (ltForm x y).and (.neg (.ex z ((ltForm x z).and (ltForm z y))))
theorem SForm_def (x y : ℕ) : SForm x y = (ltForm x y).and
    (.neg (.ex (max x y + 1) ((ltForm x (max x y + 1)).and (ltForm (max x y + 1) y)))) := by rfl

@[simp] theorem occursFree_ZForm (x v : ℕ) : (ZForm x).occursFree v = (x == v) := by
  rw [ZForm_def]
  simp only [CondFormula.occursFree_and, CondFormula.occursFree_neg, CondFormula.occursFree_ex,
    occursFree_NForm, occursFree_ltForm]
  split_ifs with hxv
  · simp [beq_eq_false_iff_ne.mpr (show x ≠ v by omega)]
  · simp [beq_eq_false_iff_ne.mpr hxv]

@[simp] theorem occursFree_SForm (x y v : ℕ) :
    (SForm x y).occursFree v = ((x == v) || (y == v)) := by
  rw [SForm_def]
  simp only [CondFormula.occursFree_and, CondFormula.occursFree_neg, CondFormula.occursFree_ex,
    occursFree_ltForm]
  split_ifs with hzv
  · simp [beq_eq_false_iff_ne.mpr (show x ≠ v by omega),
      beq_eq_false_iff_ne.mpr (show y ≠ v by omega)]
  · simp only [beq_eq_false_iff_ne.mpr hzv, Bool.or_false, Bool.false_or]
    cases (x == v) <;> cases (y == v) <;> rfl

@[simp] theorem usesOnlyPreds_ZForm (x : ℕ) (S : Set (ℕ × ℕ)) :
    (ZForm x).UsesOnlyPreds S ↔ (1, 0) ∈ S := by rw [ZForm_def]; simp
@[simp] theorem usesOnlyPreds_SForm (x y : ℕ) (S : Set (ℕ × ℕ)) :
    (SForm x y).UsesOnlyPreds S ↔ (1, 0) ∈ S := by rw [SForm_def]; simp

/-- Satisfaction of `ZForm x` at `w` when `g x ∈ M.frame.localDomain w`. -/
theorem satisfies_ZForm_iff {M : SelectionStructure.{u, v}} {w : M.frame.World}
    {g : ℕ → M.frame.Domain} {x : ℕ} (hx : g x ∈ M.frame.localDomain w) :
    (ZForm x).Satisfies M w g ↔
      g x ∈ NwSet M w ∧ ∀ b ∈ M.frame.localDomain w, ¬ domLt M w b (g x) := by
  rw [ZForm_def, CondFormula.satisfies_and, satisfies_NForm_iff_mem_NwSet hx,
    CondFormula.satisfies_neg, CondFormula.satisfies_ex, not_exists]
  refine and_congr_right fun _ ↦ forall_congr' fun b ↦ ?_
  rw [not_and]; refine forall_congr' fun hb ↦ not_congr ?_
  have hne : x ≠ x + 1 := by omega
  have hgx : Function.update g (x + 1) b x = g x := Function.update_of_ne hne b g
  have hgb : Function.update g (x + 1) b (x + 1) = b := Function.update_self (x + 1) b g
  rw [satisfies_ltForm_iff_domLt (by rw [hgb]; exact hb) (by rw [hgx]; exact hx), hgb, hgx]

/-- Satisfaction of `SForm x y` at `w` when `g x, g y ∈ M.frame.localDomain w`. -/
theorem satisfies_SForm_iff {M : SelectionStructure.{u, v}} {w : M.frame.World}
    {g : ℕ → M.frame.Domain} {x y : ℕ}
    (hx : g x ∈ M.frame.localDomain w) (hy : g y ∈ M.frame.localDomain w) :
    (SForm x y).Satisfies M w g ↔ domLt M w (g x) (g y) ∧
      ∀ c ∈ M.frame.localDomain w, ¬ (domLt M w (g x) c ∧ domLt M w c (g y)) := by
  set z := max x y + 1; have hxz : x ≠ z := (by omega); have hyz : y ≠ z := (by omega)
  rw [SForm_def, CondFormula.satisfies_and, satisfies_ltForm_iff_domLt hx hy,
    CondFormula.satisfies_neg, CondFormula.satisfies_ex, not_exists]
  refine and_congr_right fun _ ↦ forall_congr' fun c ↦ ?_
  rw [not_and]; refine forall_congr' fun hc ↦ not_congr ?_
  have hgx : Function.update g z c x = g x := Function.update_of_ne hxz c g
  have hgy : Function.update g z c y = g y := Function.update_of_ne hyz c g
  have hgz : Function.update g z c z = c := Function.update_self z c g
  rw [CondFormula.satisfies_and,
    satisfies_ltForm_iff_domLt (by rw [hgx]; exact hx) (by rw [hgz]; exact hc),
    satisfies_ltForm_iff_domLt (by rw [hgz]; exact hc) (by rw [hgy]; exact hy), hgx, hgy, hgz]

/-! ### 2. Semantic Extensions `ZwSet`, `SwRel`, and Quotient Successor `SwQuotRel` -/

/-- Semantic zero extension $Z_w = \{a \in d(w) \mid \mathcal{M}, w \Vdash Z(a)\}$. -/
def ZwSet (M : SelectionStructure.{u, v}) (w : M.frame.World) : Set M.frame.Domain :=
  {a ∈ M.frame.localDomain w | a ∈ NwSet M w ∧ ∀ b ∈ M.frame.localDomain w, ¬ domLt M w b a}
theorem ZwSet_def (M : SelectionStructure.{u, v}) (w : M.frame.World) : ZwSet M w =
    {a ∈ M.frame.localDomain w |
      a ∈ NwSet M w ∧ ∀ b ∈ M.frame.localDomain w, ¬ domLt M w b a} := by rfl
/-- Semantic successor relation $S_w(a, b)$ on `M.frame.localDomain w`. -/
def SwRel (M : SelectionStructure.{u, v}) (w : M.frame.World) (a b : M.frame.Domain) : Prop :=
  a ∈ M.frame.localDomain w ∧ b ∈ M.frame.localDomain w ∧ domLt M w a b ∧
    ∀ c ∈ M.frame.localDomain w, ¬ (domLt M w a c ∧ domLt M w c b)
theorem SwRel_def (M : SelectionStructure.{u, v}) (w : M.frame.World) (a b : M.frame.Domain) :
    SwRel M w a b = (a ∈ M.frame.localDomain w ∧ b ∈ M.frame.localDomain w ∧ domLt M w a b ∧
      ∀ c ∈ M.frame.localDomain w, ¬ (domLt M w a c ∧ domLt M w c b)) := by rfl
/-- Quotient successor relation $S_w^* = \{\langle a_\equiv, b_\equiv \rangle \mid S_w(a, b)\}$
on `NwQuot hF w`. -/
def SwQuotRel {M : SelectionStructure.{u, v}} (hF : M.frame.IsWeaklyStalnakerian)
    (w : M.frame.World) (q₁ q₂ : NwQuot hF w) : Prop :=
  ∃ a b : NwSet M w, nwQuotMk hF w a = q₁ ∧ nwQuotMk hF w b = q₂ ∧ SwRel M w a.1 b.1
theorem SwQuotRel_def {M : SelectionStructure.{u, v}} (hF : M.frame.IsWeaklyStalnakerian)
    (w : M.frame.World) (q₁ q₂ : NwQuot hF w) : SwQuotRel hF w q₁ q₂ =
      ∃ a b : NwSet M w, nwQuotMk hF w a = q₁ ∧ nwQuotMk hF w b = q₂ ∧ SwRel M w a.1 b.1 := by rfl

section ZeroAndSuccSemantics
variable {M : SelectionStructure.{u, v}}

@[simp] theorem mem_ZwSet_iff {w : M.frame.World} {a : M.frame.Domain} :
    a ∈ ZwSet M w ↔ a ∈ M.frame.localDomain w ∧ a ∈ NwSet M w ∧
      ∀ b ∈ M.frame.localDomain w, ¬ domLt M w b a := by rfl
theorem ZwSet_subset_NwSet (w : M.frame.World) : ZwSet M w ⊆ NwSet M w := fun _ ha ↦ ha.2.1
theorem ZwSet_subset_localDomain (w : M.frame.World) : ZwSet M w ⊆ M.frame.localDomain w :=
  fun _ ha ↦ ha.1
theorem mem_ZwSet_iff_forall_NwSet {w : M.frame.World} {a : M.frame.Domain} :
    a ∈ ZwSet M w ↔ a ∈ NwSet M w ∧ ∀ b : NwSet M w, ¬ domLt M w b.1 a := by
  rw [mem_ZwSet_iff]
  exact ⟨fun ⟨_, haN, hno⟩ ↦ ⟨haN, fun b ↦ hno b.1 (NwSet_subset_localDomain M w b.2)⟩,
    fun ⟨haN, hno⟩ ↦ ⟨NwSet_subset_localDomain M w haN, haN,
      fun b _ hba ↦ hno ⟨b, hba.left_mem_NwSet⟩ hba⟩⟩
theorem satisfies_ZForm_iff_mem_ZwSet {w : M.frame.World} {g : ℕ → M.frame.Domain} {x : ℕ}
    (hx : g x ∈ M.frame.localDomain w) : (ZForm x).Satisfies M w g ↔ g x ∈ ZwSet M w := by
  rw [satisfies_ZForm_iff hx, mem_ZwSet_iff]; exact ⟨fun h ↦ ⟨hx, h⟩, fun h ↦ h.2⟩

@[simp] theorem swRel_iff {w : M.frame.World} {a b : M.frame.Domain} :
    SwRel M w a b ↔ a ∈ M.frame.localDomain w ∧ b ∈ M.frame.localDomain w ∧ domLt M w a b ∧
      ∀ c ∈ M.frame.localDomain w, ¬ (domLt M w a c ∧ domLt M w c b) := by rfl
theorem SwRel.domLt {w : M.frame.World} {a b : M.frame.Domain} (h : SwRel M w a b) :
    domLt M w a b := h.2.2.1
theorem SwRel.left_mem_NwSet {w : M.frame.World} {a b : M.frame.Domain} (h : SwRel M w a b) :
    a ∈ NwSet M w := h.domLt.left_mem_NwSet
theorem SwRel.right_mem_NwSet {w : M.frame.World} {a b : M.frame.Domain} (h : SwRel M w a b) :
    b ∈ NwSet M w := h.domLt.right_mem_NwSet
theorem SwRel.left_mem_localDomain {w : M.frame.World} {a b : M.frame.Domain}
    (h : SwRel M w a b) : a ∈ M.frame.localDomain w := h.1
theorem SwRel.right_mem_localDomain {w : M.frame.World} {a b : M.frame.Domain}
    (h : SwRel M w a b) : b ∈ M.frame.localDomain w := h.2.1
theorem satisfies_SForm_iff_SwRel {w : M.frame.World} {g : ℕ → M.frame.Domain} {x y : ℕ}
    (hx : g x ∈ M.frame.localDomain w) (hy : g y ∈ M.frame.localDomain w) :
    (SForm x y).Satisfies M w g ↔ SwRel M w (g x) (g y) := by
  rw [satisfies_SForm_iff hx hy, swRel_iff]; exact ⟨fun h ↦ ⟨hx, hy, h⟩, fun h ↦ h.2.2⟩
/-- Congruence of `SwRel` with respect to `domEquiv` in any weakly Stalnakerian model. -/
theorem swRel_congr (hF : M.frame.IsWeaklyStalnakerian) {w : M.frame.World}
    {a a' b b' : M.frame.Domain} (ha : domEquiv M w a a') (hb : domEquiv M w b b') :
    SwRel M w a b ↔ SwRel M w a' b' := by
  rw [swRel_iff, swRel_iff]
  refine ⟨fun ⟨_, _, hab, hmid⟩ ↦ ⟨ha.right_mem_localDomain, hb.right_mem_localDomain,
      (domLt_congr hF ha hb).mp hab, fun c hc ⟨ha'c, hcb'⟩ ↦ ?_⟩,
    fun ⟨_, _, ha'b', hmid⟩ ↦ ⟨ha.left_mem_localDomain, hb.left_mem_localDomain,
      (domLt_congr hF ha hb).mpr ha'b', fun c hc ⟨hac, hcb⟩ ↦ ?_⟩⟩
  · have hc_eq : domEquiv M w c c := domEquiv_refl hF ha'c.right_mem_NwSet
    exact hmid c hc ⟨(domLt_congr hF ha hc_eq).mpr ha'c, (domLt_congr hF hc_eq hb).mpr hcb'⟩
  · have hc_eq : domEquiv M w c c := domEquiv_refl hF hac.right_mem_NwSet
    exact hmid c hc ⟨(domLt_congr hF ha hc_eq).mp hac, (domLt_congr hF hc_eq hb).mp hcb⟩
/-- `SwQuotRel` is independent of the choice of equivalence-class representatives. -/
@[simp] theorem swQuotRel_mk_iff (hF : M.frame.IsWeaklyStalnakerian) (w : M.frame.World)
    (a b : NwSet M w) :
    SwQuotRel hF w (nwQuotMk hF w a) (nwQuotMk hF w b) ↔ SwRel M w a.1 b.1 := by
  rw [SwQuotRel_def]
  exact ⟨fun ⟨a', b', ha', hb', hS⟩ ↦ (swRel_congr hF ((nwQuotMk_eq_iff hF w a' a).mp ha')
    ((nwQuotMk_eq_iff hF w b' b).mp hb')).mp hS, fun hS ↦ ⟨a, b, rfl, rfl, hS⟩⟩
/-- `SwQuotRel` coincides with the immediate-successor relation of `<` on `NwQuot hF w`. -/
theorem swQuotRel_iff_lt_and_forall_not_lt (hF : M.frame.IsWeaklyStalnakerian) (w : M.frame.World)
    (q₁ q₂ : NwQuot hF w) :
    SwQuotRel hF w q₁ q₂ ↔ q₁ < q₂ ∧ ∀ r : NwQuot hF w, ¬ (q₁ < r ∧ r < q₂) := by
  rcases exists_nwQuotMk_eq hF w q₁ with ⟨a, rfl⟩
  rcases exists_nwQuotMk_eq hF w q₂ with ⟨b, rfl⟩
  rw [swQuotRel_mk_iff, nwQuotMk_lt_iff, swRel_iff]
  refine ⟨fun ⟨_, _, hab, hmid⟩ ↦ ⟨hab, fun r ↦ ?_⟩, fun ⟨hab, hmid⟩ ↦
    ⟨NwSet_subset_localDomain M w a.2, NwSet_subset_localDomain M w b.2, hab,
      fun c _ ⟨hac, hcb⟩ ↦ ?_⟩⟩
  · rcases exists_nwQuotMk_eq hF w r with ⟨c, rfl⟩
    rw [nwQuotMk_lt_iff, nwQuotMk_lt_iff]; exact hmid c.1 (NwSet_subset_localDomain M w c.2)
  · let c' : NwSet M w := ⟨c, hac.right_mem_NwSet⟩
    exact hmid (nwQuotMk hF w c')
      ⟨(nwQuotMk_lt_iff hF w a c').mpr hac, (nwQuotMk_lt_iff hF w c' b).mpr hcb⟩
/-- Right-uniqueness of `SwQuotRel` on `NwQuot hF w`. -/
theorem swQuotRel_unique_right (hF : M.frame.IsWeaklyStalnakerian) (w : M.frame.World)
    {q r₁ r₂ : NwQuot hF w} (h₁ : SwQuotRel hF w q r₁) (h₂ : SwQuotRel hF w q r₂) : r₁ = r₂ := by
  rcases (swQuotRel_iff_lt_and_forall_not_lt hF w q r₁).mp h₁ with ⟨hqr₁, hno₁⟩
  rcases (swQuotRel_iff_lt_and_forall_not_lt hF w q r₂).mp h₂ with ⟨hqr₂, hno₂⟩
  rcases lt_trichotomy r₁ r₂ with hlt | heq | hgt
  exacts [False.elim (hno₂ r₁ ⟨hqr₁, hlt⟩), heq, False.elim (hno₁ r₂ ⟨hqr₂, hgt⟩)]
end ZeroAndSuccSemantics

/-! ### 3. Axioms `(Ax1)`–`(Ax3)` and Order Isomorphism with `ℕ` -/

/-- Existence axiom $\exists x\, N(x)$. -/
def ax1Zero : CondFormula := .ex 0 (NForm 0)
theorem ax1Zero_def : ax1Zero = .ex 0 (NForm 0) := by rfl
/-- Successor-existence axiom $\forall x\, (N(x) \to \exists y\, S(x, y))$. -/
def ax2Succ : CondFormula := .all 0 ((NForm 0).imp (.ex 1 (SForm 0 1)))
theorem ax2Succ_def : ax2Succ = .all 0 ((NForm 0).imp (.ex 1 (SForm 0 1))) := by rfl
/-- Predecessor-existence axiom $\forall x\, ((N(x) \land \neg Z(x)) \to \exists y\, S(y, x))$. -/
def ax3Pred : CondFormula := .all 0 (((NForm 0).and (ZForm 0).neg).imp (.ex 1 (SForm 1 0)))
theorem ax3Pred_def :
    ax3Pred = .all 0 (((NForm 0).and (ZForm 0).neg).imp (.ex 1 (SForm 1 0))) := by rfl
/-- Conjunction of `ax1Zero`, `ax2Succ`, and `ax3Pred`. -/
def axZeroSuccPred : CondFormula := ax1Zero.and (ax2Succ.and ax3Pred)
theorem axZeroSuccPred_def : axZeroSuccPred = ax1Zero.and (ax2Succ.and ax3Pred) := by rfl

@[simp] theorem occursFree_ax1Zero (v : ℕ) : ax1Zero.occursFree v = false := by
  rw [ax1Zero_def, CondFormula.occursFree_ex, occursFree_NForm]; split_ifs with h <;> simp [h]
@[simp] theorem occursFree_ax2Succ (v : ℕ) : ax2Succ.occursFree v = false := by
  rw [ax2Succ_def]
  simp only [CondFormula.occursFree_all, CondFormula.occursFree_imp, CondFormula.occursFree_ex,
    occursFree_NForm, occursFree_SForm]
  split_ifs with h0 h1 <;> simp_all
@[simp] theorem occursFree_ax3Pred (v : ℕ) : ax3Pred.occursFree v = false := by
  rw [ax3Pred_def]
  simp only [CondFormula.occursFree_all, CondFormula.occursFree_imp, CondFormula.occursFree_and,
    CondFormula.occursFree_neg, CondFormula.occursFree_ex, occursFree_NForm, occursFree_ZForm,
    occursFree_SForm]
  split_ifs with h0 h1 <;> simp_all
@[simp] theorem occursFree_axZeroSuccPred (v : ℕ) : axZeroSuccPred.occursFree v = false := by
  rw [axZeroSuccPred_def]; simp

@[simp] theorem usesOnlyPreds_ax1Zero (S : Set (ℕ × ℕ)) :
    ax1Zero.UsesOnlyPreds S ↔ (1, 0) ∈ S := by rw [ax1Zero_def]; simp
@[simp] theorem usesOnlyPreds_ax2Succ (S : Set (ℕ × ℕ)) :
    ax2Succ.UsesOnlyPreds S ↔ (1, 0) ∈ S := by rw [ax2Succ_def]; simp
@[simp] theorem usesOnlyPreds_ax3Pred (S : Set (ℕ × ℕ)) :
    ax3Pred.UsesOnlyPreds S ↔ (1, 0) ∈ S := by rw [ax3Pred_def]; simp
@[simp] theorem usesOnlyPreds_axZeroSuccPred (S : Set (ℕ × ℕ)) :
    axZeroSuccPred.UsesOnlyPreds S ↔ (1, 0) ∈ S := by rw [axZeroSuccPred_def]; simp

section NatIsomorphism
variable {M : SelectionStructure.{u, v}}

private theorem worldSatisfies_trans {w : M.frame.World} {φ : CondFormula} {P Q : Prop}
    (h₁ : ∀ g : ℕ → M.frame.Domain, φ.Satisfies M w g ↔ P) (h₂ : P ↔ Q) :
    φ.WorldSatisfies M w ↔ Q := by
  rw [CondFormula.worldSatisfies_iff]
  exact ⟨fun hsat ↦ h₂.mp ((h₁ (fun _ ↦ M.frame.nonemptyDomain.some)).mp (hsat _)),
    fun hq g ↦ (h₁ g).mpr (h₂.mpr hq)⟩

theorem worldSatisfies_ax1Zero_iff {w : M.frame.World} :
    ax1Zero.WorldSatisfies M w ↔ (NwSet M w).Nonempty := by
  apply worldSatisfies_trans _ Iff.rfl
  intro g; rw [ax1Zero_def, CondFormula.satisfies_ex]
  refine ⟨fun ⟨a, haD, haN⟩ ↦ ⟨a, (satisfies_NForm_iff_mem_NwSet haD).mp haN⟩, fun ⟨a, ha⟩ ↦ ?_⟩
  have haD := NwSet_subset_localDomain M w ha
  exact ⟨a, haD, (satisfies_NForm_iff_mem_NwSet haD).mpr ha⟩

theorem worldSatisfies_ax2Succ_iff {w : M.frame.World} :
    ax2Succ.WorldSatisfies M w ↔
      ∀ a ∈ NwSet M w, ∃ b ∈ M.frame.localDomain w, SwRel M w a b := by
  apply worldSatisfies_trans (P := ∀ a ∈ M.frame.localDomain w,
    a ∈ NwSet M w → ∃ b ∈ M.frame.localDomain w, SwRel M w a b)
  · intro g; rw [ax2Succ_def, CondFormula.satisfies_all]
    refine forall₂_congr fun a haD ↦ ?_
    rw [CondFormula.satisfies_imp, satisfies_NForm_iff_mem_NwSet haD, CondFormula.satisfies_ex]
    exact imp_congr_right fun _ ↦ exists_congr fun b ↦ and_congr_right fun hbD ↦
      satisfies_SForm_iff_SwRel haD hbD
  · exact ⟨fun h a ha ↦ h a (NwSet_subset_localDomain M w ha) ha, fun h a _ ha ↦ h a ha⟩

theorem worldSatisfies_ax3Pred_iff {w : M.frame.World} :
    ax3Pred.WorldSatisfies M w ↔
      ∀ a ∈ NwSet M w, a ∉ ZwSet M w → ∃ b ∈ M.frame.localDomain w, SwRel M w b a := by
  apply worldSatisfies_trans (P := ∀ a ∈ M.frame.localDomain w,
    a ∈ NwSet M w ∧ a ∉ ZwSet M w → ∃ b ∈ M.frame.localDomain w, SwRel M w b a)
  · intro g; rw [ax3Pred_def, CondFormula.satisfies_all]
    refine forall₂_congr fun a haD ↦ ?_
    rw [CondFormula.satisfies_imp, CondFormula.satisfies_and, satisfies_NForm_iff_mem_NwSet haD,
      CondFormula.satisfies_neg, satisfies_ZForm_iff_mem_ZwSet haD, CondFormula.satisfies_ex]
    exact imp_congr_right fun _ ↦ exists_congr fun b ↦ and_congr_right fun hbD ↦
      satisfies_SForm_iff_SwRel hbD haD
  · exact ⟨fun h a ha haZ ↦ h a (NwSet_subset_localDomain M w ha) ⟨ha, haZ⟩,
      fun h a _ ⟨ha, haZ⟩ ↦ h a ha haZ⟩

theorem worldSatisfies_axZeroSuccPred_iff {w : M.frame.World} :
    axZeroSuccPred.WorldSatisfies M w ↔
      ax1Zero.WorldSatisfies M w ∧ ax2Succ.WorldSatisfies M w ∧ ax3Pred.WorldSatisfies M w := by
  simp only [axZeroSuccPred_def, CondFormula.worldSatisfies_iff, CondFormula.satisfies_and,
    forall_and]

private theorem nonempty_univ_nwQuot (hF : M.frame.IsWeaklyStalnakerian) {w : M.frame.World}
    (hAx13 : axZeroSuccPred.WorldSatisfies M w) : (Set.univ : Set (NwQuot hF w)).Nonempty := by
  rcases worldSatisfies_ax1Zero_iff.mp (worldSatisfies_axZeroSuccPred_iff.mp hAx13).1 with ⟨a, ha⟩
  exact ⟨nwQuotMk hF w ⟨a, ha⟩, Set.mem_univ _⟩
/-- The unique `<`-minimal equivalence class $Z_w \in N_w / {\equiv_w}$ when `axZeroSuccPred`
holds at `w`. -/
noncomputable def zeroQuot (hF : M.frame.IsWeaklyStalnakerian) {w : M.frame.World}
    (hAx13 : axZeroSuccPred.WorldSatisfies M w) : NwQuot hF w :=
  ((quotLt_wellFounded hF w).has_min Set.univ (nonempty_univ_nwQuot hF hAx13)).choose
theorem not_lt_zeroQuot (hF : M.frame.IsWeaklyStalnakerian) {w : M.frame.World}
    (hAx13 : axZeroSuccPred.WorldSatisfies M w) (q : NwQuot hF w) : ¬ q < zeroQuot hF hAx13 :=
  fun hlt ↦ ((quotLt_wellFounded hF w).has_min Set.univ
    (nonempty_univ_nwQuot hF hAx13)).choose_spec.2 q (Set.mem_univ q)
    ((nwQuot_lt_iff_quotLt hF w q _).mp hlt)
theorem zeroQuot_le (hF : M.frame.IsWeaklyStalnakerian) {w : M.frame.World}
    (hAx13 : axZeroSuccPred.WorldSatisfies M w) (q : NwQuot hF w) :
    zeroQuot hF hAx13 ≤ q := not_lt.mp (not_lt_zeroQuot hF hAx13 q)

/-- `ZwSet M w` forms the single equivalence class `zeroQuot hF hAx13` inside `NwSet M w`. -/
theorem mem_ZwSet_iff_nwQuotMk_eq_zeroQuot (hF : M.frame.IsWeaklyStalnakerian) {w : M.frame.World}
    (hAx13 : axZeroSuccPred.WorldSatisfies M w) (a : NwSet M w) :
    a.1 ∈ ZwSet M w ↔ nwQuotMk hF w a = zeroQuot hF hAx13 := by
  rw [mem_ZwSet_iff_forall_NwSet]
  refine ⟨fun ⟨_, hno⟩ ↦ le_antisymm ?_ (zeroQuot_le hF hAx13 _), fun heq ↦ ⟨a.2, fun b hba ↦ ?_⟩⟩
  · rcases exists_nwQuotMk_eq hF w (zeroQuot hF hAx13) with ⟨z, hz⟩
    rw [← hz]; exact not_lt.mp fun hlt ↦ hno z ((nwQuotMk_lt_iff hF w z a).mp hlt)
  · exact not_lt_zeroQuot hF hAx13 (nwQuotMk hF w b) (heq ▸ (nwQuotMk_lt_iff hF w b a).mpr hba)
theorem nonempty_ZwSet (hF : M.frame.IsWeaklyStalnakerian) {w : M.frame.World}
    (hAx13 : axZeroSuccPred.WorldSatisfies M w) : (ZwSet M w).Nonempty := by
  rcases exists_nwQuotMk_eq hF w (zeroQuot hF hAx13) with ⟨z, hz⟩
  exact ⟨z.1, (mem_ZwSet_iff_nwQuotMk_eq_zeroQuot hF hAx13 z).mpr hz⟩
/-- Under any order isomorphism `σ : NwQuot hF w ≃o ℕ`, `zeroQuot hF hAx13` maps to `0`. -/
@[simp] theorem apply_zeroQuot_eq_zero (hF : M.frame.IsWeaklyStalnakerian) {w : M.frame.World}
    (hAx13 : axZeroSuccPred.WorldSatisfies M w) (σ : NwQuot hF w ≃o ℕ) :
    σ (zeroQuot hF hAx13) = 0 := σ.map_bot' (zeroQuot_le hF hAx13) Nat.zero_le
/-- Under any order isomorphism `σ : NwQuot hF w ≃o ℕ`, `a ∈ ZwSet M w` iff `σ (a_≡) = 0`. -/
theorem mem_ZwSet_iff_apply_eq_zero (hF : M.frame.IsWeaklyStalnakerian) {w : M.frame.World}
    (σ : NwQuot hF w ≃o ℕ) (a : NwSet M w) : a.1 ∈ ZwSet M w ↔ σ (nwQuotMk hF w a) = 0 := by
  rw [mem_ZwSet_iff_forall_NwSet]
  refine ⟨fun ⟨_, hno⟩ ↦ ?_, fun h0 ↦ ⟨a.2, fun b hba ↦ ?_⟩⟩
  · by_contra hne
    rcases exists_nwQuotMk_eq hF w (σ.symm 0) with ⟨z, hz⟩
    have hlt : nwQuotMk hF w z < nwQuotMk hF w a := by
      rw [← σ.lt_iff_lt, hz, σ.apply_symm_apply]; exact Nat.pos_of_ne_zero hne
    exact hno z ((nwQuotMk_lt_iff hF w z a).mp hlt)
  · have hlt := σ.lt_iff_lt.mpr ((nwQuotMk_lt_iff hF w b a).mpr hba); omega
/-- Under any order isomorphism `σ : NwQuot hF w ≃o ℕ`, `SwQuotRel` coincides with natural-number
successor `σ q₂ = σ q₁ + 1`. -/
theorem swQuotRel_iff_succ (hF : M.frame.IsWeaklyStalnakerian) {w : M.frame.World}
    (σ : NwQuot hF w ≃o ℕ) (q₁ q₂ : NwQuot hF w) : SwQuotRel hF w q₁ q₂ ↔ σ q₂ = σ q₁ + 1 := by
  rw [swQuotRel_iff_lt_and_forall_not_lt]
  refine ⟨fun ⟨hlt, hno⟩ ↦ ?_, fun hsucc ↦ ⟨σ.lt_iff_lt.mp (by omega), fun r ⟨h₁, h₂⟩ ↦ ?_⟩⟩
  · have hlt' : σ q₁ < σ q₂ := σ.lt_iff_lt.mpr hlt
    by_contra hne
    have hmid : σ q₁ < σ q₁ + 1 ∧ σ q₁ + 1 < σ q₂ := by omega
    exact hno (σ.symm (σ q₁ + 1))
      ⟨σ.lt_symm_apply.mpr hmid.1, by rw [← σ.lt_iff_lt, σ.apply_symm_apply]; exact hmid.2⟩
  · have := σ.lt_iff_lt.mpr h₁; have := σ.lt_iff_lt.mpr h₂; omega
/-- Representative-level form of `swQuotRel_iff_succ` for `a, b : NwSet M w`. -/
theorem swRel_iff_succ (hF : M.frame.IsWeaklyStalnakerian) {w : M.frame.World}
    (σ : NwQuot hF w ≃o ℕ) (a b : NwSet M w) :
    SwRel M w a.1 b.1 ↔ σ (nwQuotMk hF w b) = σ (nwQuotMk hF w a) + 1 := by
  rw [← swQuotRel_mk_iff hF w a b, swQuotRel_iff_succ hF σ]

private theorem exists_swQuotRel_succ (hF : M.frame.IsWeaklyStalnakerian) {w : M.frame.World}
    (hAx13 : axZeroSuccPred.WorldSatisfies M w) (q : NwQuot hF w) :
    ∃ r : NwQuot hF w, SwQuotRel hF w q r := by
  rcases exists_nwQuotMk_eq hF w q with ⟨a, rfl⟩
  rcases worldSatisfies_ax2Succ_iff.mp (worldSatisfies_axZeroSuccPred_iff.mp hAx13).2.1 a.1 a.2
    with ⟨b, _, hS⟩
  exact ⟨nwQuotMk hF w ⟨b, hS.right_mem_NwSet⟩, (swQuotRel_mk_iff hF w a _).mpr hS⟩
private noncomputable def succQuot (hF : M.frame.IsWeaklyStalnakerian) {w : M.frame.World}
    (hAx13 : axZeroSuccPred.WorldSatisfies M w) (q : NwQuot hF w) : NwQuot hF w :=
  (exists_swQuotRel_succ hF hAx13 q).choose
private theorem swQuotRel_succQuot (hF : M.frame.IsWeaklyStalnakerian) {w : M.frame.World}
    (hAx13 : axZeroSuccPred.WorldSatisfies M w) (q : NwQuot hF w) :
    SwQuotRel hF w q (succQuot hF hAx13 q) := (exists_swQuotRel_succ hF hAx13 q).choose_spec
private noncomputable def natToNwQuot (hF : M.frame.IsWeaklyStalnakerian) {w : M.frame.World}
    (hAx13 : axZeroSuccPred.WorldSatisfies M w) : ℕ → NwQuot hF w
  | 0 => zeroQuot hF hAx13
  | n + 1 => succQuot hF hAx13 (natToNwQuot hF hAx13 n)
private theorem strictMono_aux {α : Type*} [Preorder α] {f : ℕ → α} (hf : ∀ n, f n < f (n + 1)) :
    ∀ a k : ℕ, a < k → f a < f k
  | _, 0, h => absurd h (Nat.not_lt_zero _)
  | a, k + 1, h => (Nat.lt_succ_iff_lt_or_eq.mp h).elim
      (fun hlt ↦ (strictMono_aux hf a k hlt).trans (hf k)) (fun heq ↦ heq ▸ hf a)
private theorem strictMono_natToNwQuot (hF : M.frame.IsWeaklyStalnakerian) {w : M.frame.World}
    (hAx13 : axZeroSuccPred.WorldSatisfies M w) : StrictMono (natToNwQuot hF hAx13) :=
  fun ⦃a b⦄ hab ↦ strictMono_aux
    (fun n ↦ ((swQuotRel_iff_lt_and_forall_not_lt hF w _ _).mp
      (swQuotRel_succQuot hF hAx13 (natToNwQuot hF hAx13 n))).1) a b hab
private theorem surjective_natToNwQuot (hF : M.frame.IsWeaklyStalnakerian) {w : M.frame.World}
    (hAx13 : axZeroSuccPred.WorldSatisfies M w) : Function.Surjective (natToNwQuot hF hAx13) := by
  intro q; by_contra hq
  let S : Set (NwQuot hF w) := {r | ¬ ∃ n : ℕ, natToNwQuot hF hAx13 n = r}
  rcases (quotLt_wellFounded hF w).has_min S ⟨q, hq⟩ with ⟨m, hmS, hmin⟩
  have hm_ne_zero : m ≠ zeroQuot hF hAx13 := fun heq ↦ hmS ⟨0, heq.symm⟩
  rcases exists_nwQuotMk_eq hF w m with ⟨a, ha⟩
  have haZ : a.1 ∉ ZwSet M w := fun hz ↦
    hm_ne_zero (ha.symm.trans ((mem_ZwSet_iff_nwQuotMk_eq_zeroQuot hF hAx13 a).mp hz))
  rcases worldSatisfies_ax3Pred_iff.mp (worldSatisfies_axZeroSuccPred_iff.mp hAx13).2.2
    a.1 a.2 haZ with ⟨b, _, hSba⟩
  let p : NwQuot hF w := nwQuotMk hF w ⟨b, hSba.left_mem_NwSet⟩
  have hSpm : SwQuotRel hF w p m :=
    ha ▸ (swQuotRel_mk_iff hF w ⟨b, hSba.left_mem_NwSet⟩ a).mpr hSba
  have hpm : p < m := ((swQuotRel_iff_lt_and_forall_not_lt hF w p m).mp hSpm).1
  have hp_not_S : p ∉ S := fun hpS ↦ hmin p hpS ((nwQuot_lt_iff_quotLt hF w p m).mp hpm)
  rcases Classical.not_not.mp hp_not_S with ⟨n, hn⟩
  exact hmS ⟨n + 1, swQuotRel_unique_right hF w
    (hn ▸ swQuotRel_succQuot hF hAx13 (natToNwQuot hF hAx13 n)) hSpm⟩

/-- Canonical order isomorphism between `NwQuot hF w` and `ℕ` when `M` is weakly Stalnakerian and
`axZeroSuccPred` holds at `w`. -/
noncomputable def nwQuotOrderIsoNat (hF : M.frame.IsWeaklyStalnakerian) {w : M.frame.World}
    (hAx13 : axZeroSuccPred.WorldSatisfies M w) : NwQuot hF w ≃o ℕ :=
  (OrderIso.ofSurjective
    (OrderEmbedding.ofStrictMono (natToNwQuot hF hAx13) (strictMono_natToNwQuot hF hAx13))
    (surjective_natToNwQuot hF hAx13)).symm
theorem nonempty_nwQuot_orderIso_nat (hF : M.frame.IsWeaklyStalnakerian) {w : M.frame.World}
    (hAx13 : axZeroSuccPred.WorldSatisfies M w) : Nonempty (NwQuot hF w ≃o ℕ) :=
  ⟨nwQuotOrderIsoNat hF hAx13⟩
end NatIsomorphism

/-! ### 4. Axioms `(Ax4)`–`(Ax8)`, `axConj`, and Encoding of Addition and Multiplication -/

/-- Congruence axiom for `A` and `M` with respect to `equivForm`. -/
def ax4Cong : CondFormula := .all 0 (.all 1 (.all 2 (.all 3 (.all 4 (.all 5
  (((equivForm 0 3).and ((equivForm 1 4).and (equivForm 2 5))).imp
    (((AAtom 0 1 2).iff (AAtom 3 4 5)).and ((MAtom 0 1 2).iff (MAtom 3 4 5)))))))))
theorem ax4Cong_def : ax4Cong = .all 0 (.all 1 (.all 2 (.all 3 (.all 4 (.all 5
    (((equivForm 0 3).and ((equivForm 1 4).and (equivForm 2 5))).imp
      (((AAtom 0 1 2).iff (AAtom 3 4 5)).and ((MAtom 0 1 2).iff (MAtom 3 4 5))))))))) := by rfl
/-- Functionality axiom for `A` and `M` up to `equivForm`. -/
def ax5Func : CondFormula := .all 0 (.all 1 (.all 2 (.all 3
  ((((AAtom 0 1 2).and (AAtom 0 1 3)).imp (equivForm 2 3)).and
    (((MAtom 0 1 2).and (MAtom 0 1 3)).imp (equivForm 2 3))))))
theorem ax5Func_def : ax5Func = .all 0 (.all 1 (.all 2 (.all 3
    ((((AAtom 0 1 2).and (AAtom 0 1 3)).imp (equivForm 2 3)).and
      (((MAtom 0 1 2).and (MAtom 0 1 3)).imp (equivForm 2 3)))))) := by rfl
/-- Base-case unit/annihilator axiom
$\forall x y\, ((N(x) \land Z(y)) \to (A(x, y, x) \land M(x, y, y)))$. -/
def ax6Unit : CondFormula :=
  .all 0 (.all 1 (((NForm 0).and (ZForm 1)).imp ((AAtom 0 1 0).and (MAtom 0 1 1))))
theorem ax6Unit_def : ax6Unit =
    .all 0 (.all 1 (((NForm 0).and (ZForm 1)).imp ((AAtom 0 1 0).and (MAtom 0 1 1)))) := by rfl
/-- Successor-step addition axiom
$\forall x y y' z z'\, ((S(y, y') \land S(z, z')) \to (A(x, y, z) \to A(x, y', z')))$. -/
def ax7Add : CondFormula := .all 0 (.all 1 (.all 2 (.all 3 (.all 4
  (((SForm 1 2).and (SForm 3 4)).imp ((AAtom 0 1 3).imp (AAtom 0 2 4)))))))
theorem ax7Add_def : ax7Add = .all 0 (.all 1 (.all 2 (.all 3 (.all 4
    (((SForm 1 2).and (SForm 3 4)).imp ((AAtom 0 1 3).imp (AAtom 0 2 4))))))) := by rfl
/-- Successor-step multiplication axiom
$\forall x y y' z u\, ((S(y, y') \land A(z, x, u)) \to (M(x, y, z) \to M(x, y', u)))$. -/
def ax8Prod : CondFormula := .all 0 (.all 1 (.all 2 (.all 3 (.all 4
  (((SForm 1 2).and (AAtom 3 0 4)).imp ((MAtom 0 1 3).imp (MAtom 0 2 4)))))))
theorem ax8Prod_def : ax8Prod = .all 0 (.all 1 (.all 2 (.all 3 (.all 4
    (((SForm 1 2).and (AAtom 3 0 4)).imp ((MAtom 0 1 3).imp (MAtom 0 2 4))))))) := by rfl
/-- Full arithmetic axiom conjunction $\mathrm{AX}$ combining all eight axioms. -/
def axConj : CondFormula := ax1Zero.and (ax2Succ.and (ax3Pred.and (ax4Cong.and
  (ax5Func.and (ax6Unit.and (ax7Add.and ax8Prod))))))
theorem axConj_def : axConj = ax1Zero.and (ax2Succ.and (ax3Pred.and (ax4Cong.and
    (ax5Func.and (ax6Unit.and (ax7Add.and ax8Prod)))))) := by rfl

@[simp] theorem occursFree_ax4Cong (v : ℕ) : ax4Cong.occursFree v = false := by
  rw [ax4Cong_def]; simp only [CondFormula.occursFree_all]
  split_ifs with h0 h1 h2 h3 h4 h5 <;> simp_all
@[simp] theorem occursFree_ax5Func (v : ℕ) : ax5Func.occursFree v = false := by
  rw [ax5Func_def]; simp only [CondFormula.occursFree_all]
  split_ifs with h0 h1 h2 h3 <;> simp_all
@[simp] theorem occursFree_ax6Unit (v : ℕ) : ax6Unit.occursFree v = false := by
  rw [ax6Unit_def]; simp only [CondFormula.occursFree_all]
  split_ifs with h0 h1 <;> simp_all
@[simp] theorem occursFree_ax7Add (v : ℕ) : ax7Add.occursFree v = false := by
  rw [ax7Add_def]; simp only [CondFormula.occursFree_all]
  split_ifs with h0 h1 h2 h3 h4 <;> simp_all
@[simp] theorem occursFree_ax8Prod (v : ℕ) : ax8Prod.occursFree v = false := by
  rw [ax8Prod_def]; simp only [CondFormula.occursFree_all]
  split_ifs with h0 h1 h2 h3 h4 <;> simp_all
@[simp] theorem occursFree_axConj (v : ℕ) : axConj.occursFree v = false := by
  rw [axConj_def]; simp
@[simp] theorem usesOnlyPreds_ax4Cong (S : Set (ℕ × ℕ)) :
    ax4Cong.UsesOnlyPreds S ↔ (1, 0) ∈ S ∧ (3, 0) ∈ S ∧ (3, 1) ∈ S := by
  rw [ax4Cong_def]; simp only [CondFormula.usesOnlyPreds_all, CondFormula.usesOnlyPreds_imp,
    CondFormula.usesOnlyPreds_and, CondFormula.usesOnlyPreds_iff, usesOnlyPreds_equivForm,
    usesOnlyPreds_AAtom, usesOnlyPreds_MAtom]; tauto
@[simp] theorem usesOnlyPreds_ax5Func (S : Set (ℕ × ℕ)) :
    ax5Func.UsesOnlyPreds S ↔ (1, 0) ∈ S ∧ (3, 0) ∈ S ∧ (3, 1) ∈ S := by
  rw [ax5Func_def]; simp only [CondFormula.usesOnlyPreds_all, CondFormula.usesOnlyPreds_imp,
    CondFormula.usesOnlyPreds_and, usesOnlyPreds_equivForm, usesOnlyPreds_AAtom,
    usesOnlyPreds_MAtom]; tauto
@[simp] theorem usesOnlyPreds_ax6Unit (S : Set (ℕ × ℕ)) :
    ax6Unit.UsesOnlyPreds S ↔ (1, 0) ∈ S ∧ (3, 0) ∈ S ∧ (3, 1) ∈ S := by
  rw [ax6Unit_def]; simp only [CondFormula.usesOnlyPreds_all, CondFormula.usesOnlyPreds_imp,
    CondFormula.usesOnlyPreds_and, usesOnlyPreds_NForm, usesOnlyPreds_ZForm,
    usesOnlyPreds_AAtom, usesOnlyPreds_MAtom]; tauto
@[simp] theorem usesOnlyPreds_ax7Add (S : Set (ℕ × ℕ)) :
    ax7Add.UsesOnlyPreds S ↔ (1, 0) ∈ S ∧ (3, 0) ∈ S := by
  rw [ax7Add_def]; simp only [CondFormula.usesOnlyPreds_all, CondFormula.usesOnlyPreds_imp,
    CondFormula.usesOnlyPreds_and, usesOnlyPreds_SForm, usesOnlyPreds_AAtom]; tauto
@[simp] theorem usesOnlyPreds_ax8Prod (S : Set (ℕ × ℕ)) :
    ax8Prod.UsesOnlyPreds S ↔ (1, 0) ∈ S ∧ (3, 0) ∈ S ∧ (3, 1) ∈ S := by
  rw [ax8Prod_def]; simp only [CondFormula.usesOnlyPreds_all, CondFormula.usesOnlyPreds_imp,
    CondFormula.usesOnlyPreds_and, usesOnlyPreds_SForm, usesOnlyPreds_AAtom,
    usesOnlyPreds_MAtom]; tauto
@[simp] theorem usesOnlyPreds_axConj (S : Set (ℕ × ℕ)) :
    axConj.UsesOnlyPreds S ↔ (1, 0) ∈ S ∧ (3, 0) ∈ S ∧ (3, 1) ∈ S := by
  rw [axConj_def]; simp only [CondFormula.usesOnlyPreds_and, usesOnlyPreds_ax1Zero,
    usesOnlyPreds_ax2Succ, usesOnlyPreds_ax3Pred, usesOnlyPreds_ax4Cong, usesOnlyPreds_ax5Func,
    usesOnlyPreds_ax6Unit, usesOnlyPreds_ax7Add, usesOnlyPreds_ax8Prod]; tauto
theorem axConj_usesOnlyPreds_arith : axConj.UsesOnlyPreds {(1, 0), (3, 0), (3, 1)} := by simp

/-- Semantic ternary addition relation $A_w(a, b, c)$ on `M.frame.localDomain w`. -/
def AwRel (M : SelectionStructure.{u, v}) (w : M.frame.World) (a b c : M.frame.Domain) : Prop :=
  a ∈ M.frame.localDomain w ∧ b ∈ M.frame.localDomain w ∧ c ∈ M.frame.localDomain w ∧
    ![a, b, c] ∈ M.interp 3 0 w
theorem AwRel_def (M : SelectionStructure.{u, v}) (w : M.frame.World) (a b c : M.frame.Domain) :
    AwRel M w a b c = (a ∈ M.frame.localDomain w ∧ b ∈ M.frame.localDomain w ∧
      c ∈ M.frame.localDomain w ∧ ![a, b, c] ∈ M.interp 3 0 w) := by rfl
/-- Semantic ternary multiplication relation $M_w(a, b, c)$ on `M.frame.localDomain w`. -/
def MwRel (M : SelectionStructure.{u, v}) (w : M.frame.World) (a b c : M.frame.Domain) : Prop :=
  a ∈ M.frame.localDomain w ∧ b ∈ M.frame.localDomain w ∧ c ∈ M.frame.localDomain w ∧
    ![a, b, c] ∈ M.interp 3 1 w
theorem MwRel_def (M : SelectionStructure.{u, v}) (w : M.frame.World) (a b c : M.frame.Domain) :
    MwRel M w a b c = (a ∈ M.frame.localDomain w ∧ b ∈ M.frame.localDomain w ∧
      c ∈ M.frame.localDomain w ∧ ![a, b, c] ∈ M.interp 3 1 w) := by rfl

section AddAndMulEncoding
variable {M : SelectionStructure.{u, v}}

@[simp] theorem awRel_iff {w : M.frame.World} {a b c : M.frame.Domain} :
    AwRel M w a b c ↔ a ∈ M.frame.localDomain w ∧ b ∈ M.frame.localDomain w ∧
      c ∈ M.frame.localDomain w ∧ ![a, b, c] ∈ M.interp 3 0 w := by rfl
@[simp] theorem mwRel_iff {w : M.frame.World} {a b c : M.frame.Domain} :
    MwRel M w a b c ↔ a ∈ M.frame.localDomain w ∧ b ∈ M.frame.localDomain w ∧
      c ∈ M.frame.localDomain w ∧ ![a, b, c] ∈ M.interp 3 1 w := by rfl
theorem satisfies_AAtom_iff_AwRel {w : M.frame.World} {g : ℕ → M.frame.Domain} {x y z : ℕ}
    (hx : g x ∈ M.frame.localDomain w) (hy : g y ∈ M.frame.localDomain w)
    (hz : g z ∈ M.frame.localDomain w) :
    (AAtom x y z).Satisfies M w g ↔ AwRel M w (g x) (g y) (g z) := by
  rw [satisfies_AAtom, awRel_iff]; exact ⟨fun h ↦ ⟨hx, hy, hz, h⟩, fun h ↦ h.2.2.2⟩
theorem satisfies_MAtom_iff_MwRel {w : M.frame.World} {g : ℕ → M.frame.Domain} {x y z : ℕ}
    (hx : g x ∈ M.frame.localDomain w) (hy : g y ∈ M.frame.localDomain w)
    (hz : g z ∈ M.frame.localDomain w) :
    (MAtom x y z).Satisfies M w g ↔ MwRel M w (g x) (g y) (g z) := by
  rw [satisfies_MAtom, mwRel_iff]; exact ⟨fun h ↦ ⟨hx, hy, hz, h⟩, fun h ↦ h.2.2.2⟩

theorem worldSatisfies_axConj_iff {w : M.frame.World} :
    axConj.WorldSatisfies M w ↔ ax1Zero.WorldSatisfies M w ∧ ax2Succ.WorldSatisfies M w ∧
      ax3Pred.WorldSatisfies M w ∧ ax4Cong.WorldSatisfies M w ∧ ax5Func.WorldSatisfies M w ∧
      ax6Unit.WorldSatisfies M w ∧ ax7Add.WorldSatisfies M w ∧ ax8Prod.WorldSatisfies M w := by
  simp only [axConj_def, CondFormula.worldSatisfies_iff, CondFormula.satisfies_and, forall_and]
theorem worldSatisfies_axZeroSuccPred_of_axConj {w : M.frame.World}
    (hAx : axConj.WorldSatisfies M w) : axZeroSuccPred.WorldSatisfies M w := by
  rcases worldSatisfies_axConj_iff.mp hAx with ⟨h1, h2, h3, _⟩
  exact worldSatisfies_axZeroSuccPred_iff.mpr ⟨h1, h2, h3⟩
theorem worldSatisfies_ax4Cong_iff {w : M.frame.World} :
    ax4Cong.WorldSatisfies M w ↔ ∀ x₁ x₂ x₃ y₁ y₂ y₃ : M.frame.Domain,
      domEquiv M w x₁ y₁ → domEquiv M w x₂ y₂ → domEquiv M w x₃ y₃ →
        ((AwRel M w x₁ x₂ x₃ ↔ AwRel M w y₁ y₂ y₃) ∧
          (MwRel M w x₁ x₂ x₃ ↔ MwRel M w y₁ y₂ y₃)) := by
  let D := M.frame.localDomain w
  apply worldSatisfies_trans (P := ∀ x₁ ∈ D, ∀ x₂ ∈ D, ∀ x₃ ∈ D, ∀ y₁ ∈ D, ∀ y₂ ∈ D, ∀ y₃ ∈ D,
    domEquiv M w x₁ y₁ ∧ domEquiv M w x₂ y₂ ∧ domEquiv M w x₃ y₃ →
      ((AwRel M w x₁ x₂ x₃ ↔ AwRel M w y₁ y₂ y₃) ∧ (MwRel M w x₁ x₂ x₃ ↔ MwRel M w y₁ y₂ y₃)))
  · intro g; rw [ax4Cong_def]; simp only [CondFormula.satisfies_all]
    refine forall₂_congr fun x₁ hx₁ ↦ forall₂_congr fun x₂ hx₂ ↦ forall₂_congr fun x₃ hx₃ ↦
      forall₂_congr fun y₁ hy₁ ↦ forall₂_congr fun y₂ hy₂ ↦ forall₂_congr fun y₃ hy₃ ↦ ?_
    rw [CondFormula.satisfies_imp, CondFormula.satisfies_and, CondFormula.satisfies_and,
      satisfies_equivForm_iff_domEquiv hx₁ hy₁, satisfies_equivForm_iff_domEquiv hx₂ hy₂,
      satisfies_equivForm_iff_domEquiv hx₃ hy₃, CondFormula.satisfies_and,
      CondFormula.satisfies_iff, CondFormula.satisfies_iff,
      satisfies_AAtom_iff_AwRel hx₁ hx₂ hx₃, satisfies_AAtom_iff_AwRel hy₁ hy₂ hy₃,
      satisfies_MAtom_iff_MwRel hx₁ hx₂ hx₃, satisfies_MAtom_iff_MwRel hy₁ hy₂ hy₃]; rfl
  · exact ⟨fun h x₁ x₂ x₃ y₁ y₂ y₃ he₁ he₂ he₃ ↦ h x₁ he₁.left_mem_localDomain
        x₂ he₂.left_mem_localDomain x₃ he₃.left_mem_localDomain y₁ he₁.right_mem_localDomain
        y₂ he₂.right_mem_localDomain y₃ he₃.right_mem_localDomain ⟨he₁, he₂, he₃⟩,
      fun h x₁ _ x₂ _ x₃ _ y₁ _ y₂ _ y₃ _ ⟨he₁, he₂, he₃⟩ ↦ h x₁ x₂ x₃ y₁ y₂ y₃ he₁ he₂ he₃⟩
theorem worldSatisfies_ax5Func_iff {w : M.frame.World} :
    ax5Func.WorldSatisfies M w ↔
      (∀ x y z z' : M.frame.Domain, AwRel M w x y z → AwRel M w x y z' → domEquiv M w z z') ∧
      (∀ x y z z' : M.frame.Domain, MwRel M w x y z → MwRel M w x y z' → domEquiv M w z z') := by
  let D := M.frame.localDomain w
  apply worldSatisfies_trans (P := ∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, ∀ z' ∈ D,
    (AwRel M w x y z ∧ AwRel M w x y z' → domEquiv M w z z') ∧
      (MwRel M w x y z ∧ MwRel M w x y z' → domEquiv M w z z'))
  · intro g; rw [ax5Func_def]; simp only [CondFormula.satisfies_all]
    refine forall₂_congr fun x hx ↦ forall₂_congr fun y hy ↦ forall₂_congr fun z hz ↦
      forall₂_congr fun z' hz' ↦ ?_
    rw [CondFormula.satisfies_and, CondFormula.satisfies_imp, CondFormula.satisfies_imp,
      CondFormula.satisfies_and, CondFormula.satisfies_and,
      satisfies_AAtom_iff_AwRel hx hy hz, satisfies_AAtom_iff_AwRel hx hy hz',
      satisfies_MAtom_iff_MwRel hx hy hz, satisfies_MAtom_iff_MwRel hx hy hz',
      satisfies_equivForm_iff_domEquiv hz hz']; rfl
  · exact ⟨fun h ↦ ⟨fun x y z z' h₁ h₂ ↦ (h x h₁.1 y h₁.2.1 z h₁.2.2.1 z' h₂.2.2.1).1 ⟨h₁, h₂⟩,
        fun x y z z' h₁ h₂ ↦ (h x h₁.1 y h₁.2.1 z h₁.2.2.1 z' h₂.2.2.1).2 ⟨h₁, h₂⟩⟩,
      fun ⟨hA, hM⟩ x _ y _ z _ z' _ ↦
        ⟨fun ⟨h₁, h₂⟩ ↦ hA x y z z' h₁ h₂, fun ⟨h₁, h₂⟩ ↦ hM x y z z' h₁ h₂⟩⟩
theorem worldSatisfies_ax6Unit_iff {w : M.frame.World} :
    ax6Unit.WorldSatisfies M w ↔ ∀ x y : M.frame.Domain, x ∈ NwSet M w → y ∈ ZwSet M w →
      AwRel M w x y x ∧ MwRel M w x y y := by
  let D := M.frame.localDomain w
  apply worldSatisfies_trans (P := ∀ x ∈ D, ∀ y ∈ D,
    x ∈ NwSet M w ∧ y ∈ ZwSet M w → AwRel M w x y x ∧ MwRel M w x y y)
  · intro g; rw [ax6Unit_def]; simp only [CondFormula.satisfies_all]
    refine forall₂_congr fun x hx ↦ forall₂_congr fun y hy ↦ ?_
    rw [CondFormula.satisfies_imp, CondFormula.satisfies_and, CondFormula.satisfies_and,
      satisfies_NForm_iff_mem_NwSet hx, satisfies_ZForm_iff_mem_ZwSet hy,
      satisfies_AAtom_iff_AwRel hx hy hx, satisfies_MAtom_iff_MwRel hx hy hy]; rfl
  · exact ⟨fun h x y hxN hyZ ↦ h x (NwSet_subset_localDomain M w hxN) y hyZ.1 ⟨hxN, hyZ⟩,
      fun h x _ y _ ⟨hxN, hyZ⟩ ↦ h x y hxN hyZ⟩
theorem worldSatisfies_ax7Add_iff {w : M.frame.World} :
    ax7Add.WorldSatisfies M w ↔ ∀ x y y' z z' : M.frame.Domain,
      SwRel M w y y' → SwRel M w z z' → AwRel M w x y z → AwRel M w x y' z' := by
  let D := M.frame.localDomain w
  apply worldSatisfies_trans (P := ∀ x ∈ D, ∀ y ∈ D, ∀ y' ∈ D, ∀ z ∈ D, ∀ z' ∈ D,
    SwRel M w y y' ∧ SwRel M w z z' → AwRel M w x y z → AwRel M w x y' z')
  · intro g; rw [ax7Add_def]; simp only [CondFormula.satisfies_all]
    refine forall₂_congr fun x hx ↦ forall₂_congr fun y hy ↦ forall₂_congr fun y' hy' ↦
      forall₂_congr fun z hz ↦ forall₂_congr fun z' hz' ↦ ?_
    rw [CondFormula.satisfies_imp, CondFormula.satisfies_and, CondFormula.satisfies_imp,
      satisfies_SForm_iff_SwRel hy hy', satisfies_SForm_iff_SwRel hz hz',
      satisfies_AAtom_iff_AwRel hx hy hz, satisfies_AAtom_iff_AwRel hx hy' hz']; rfl
  · exact ⟨fun h x y y' z z' hSy hSz hA ↦
        h x hA.1 y hSy.1 y' hSy.2.1 z hSz.1 z' hSz.2.1 ⟨hSy, hSz⟩ hA,
      fun h x _ y _ y' _ z _ z' _ ⟨hSy, hSz⟩ hA ↦ h x y y' z z' hSy hSz hA⟩
theorem worldSatisfies_ax8Prod_iff {w : M.frame.World} :
    ax8Prod.WorldSatisfies M w ↔ ∀ x y y' z u : M.frame.Domain,
      SwRel M w y y' → AwRel M w z x u → MwRel M w x y z → MwRel M w x y' u := by
  let D := M.frame.localDomain w
  apply worldSatisfies_trans (P := ∀ x ∈ D, ∀ y ∈ D, ∀ y' ∈ D, ∀ z ∈ D, ∀ u ∈ D,
    SwRel M w y y' ∧ AwRel M w z x u → MwRel M w x y z → MwRel M w x y' u)
  · intro g; rw [ax8Prod_def]; simp only [CondFormula.satisfies_all]
    refine forall₂_congr fun x hx ↦ forall₂_congr fun y hy ↦ forall₂_congr fun y' hy' ↦
      forall₂_congr fun z hz ↦ forall₂_congr fun u hu ↦ ?_
    rw [CondFormula.satisfies_imp, CondFormula.satisfies_and, CondFormula.satisfies_imp,
      satisfies_SForm_iff_SwRel hy hy', satisfies_AAtom_iff_AwRel hz hx hu,
      satisfies_MAtom_iff_MwRel hx hy hz, satisfies_MAtom_iff_MwRel hx hy' hu]; rfl
  · exact ⟨fun h x y y' z u hSy hA hM ↦
        h x hA.2.1 y hSy.1 y' hSy.2.1 z hA.1 u hA.2.2.1 ⟨hSy, hA⟩ hM,
      fun h x _ y _ y' _ z _ u _ ⟨hSy, hA⟩ hM ↦ h x y y' z u hSy hA hM⟩

/-- Semantic encoding of addition: in any weakly Stalnakerian model satisfying `axConj` at `w`,
for any `σ : NwQuot hF w ≃o ℕ` and `a, b, c : NwSet M w`,
$A_w(a, b, c) \iff \sigma(a_\equiv) + \sigma(b_\equiv) = \sigma(c_\equiv)$. -/
theorem awRel_iff_add (hF : M.frame.IsWeaklyStalnakerian) {w : M.frame.World}
    (hAx : axConj.WorldSatisfies M w) (σ : NwQuot hF w ≃o ℕ) (a b c : NwSet M w) :
    AwRel M w a.1 b.1 c.1 ↔
      σ (nwQuotMk hF w a) + σ (nwQuotMk hF w b) = σ (nwQuotMk hF w c) := by
  rcases worldSatisfies_axConj_iff.mp hAx with ⟨_, _, h3, h4, h5, h6, h7, _⟩
  have hPred := worldSatisfies_ax3Pred_iff.mp h3; have hCg := worldSatisfies_ax4Cong_iff.mp h4
  have hFn := (worldSatisfies_ax5Func_iff.mp h5).1; have hUn := worldSatisfies_ax6Unit_iff.mp h6
  have hAdd := worldSatisfies_ax7Add_iff.mp h7
  suffices ∀ (n : ℕ) (b c : NwSet M w), σ (nwQuotMk hF w b) = n → (AwRel M w a.1 b.1 c.1 ↔
      σ (nwQuotMk hF w a) + σ (nwQuotMk hF w b) = σ (nwQuotMk hF w c)) from
    this (σ (nwQuotMk hF w b)) b c rfl
  intro n; induction n with
  | zero =>
    intro b c hb0
    have hbZ : b.1 ∈ ZwSet M w := (mem_ZwSet_iff_apply_eq_zero hF σ b).mpr hb0
    have haba : AwRel M w a.1 b.1 a.1 := (hUn a.1 b.1 a.2 hbZ).1
    refine ⟨fun habc ↦ ?_, fun hsum ↦ ?_⟩
    · have hca := (nwQuotMk_eq_iff hF w c a).mpr (hFn a.1 b.1 c.1 a.1 habc haba)
      rw [hb0, Nat.add_zero, hca]
    · have hac_eq : nwQuotMk hF w a = nwQuotMk hF w c :=
        σ.injective (by rw [hb0, Nat.add_zero] at hsum; exact hsum)
      exact (hCg a.1 b.1 a.1 a.1 b.1 c.1 (domEquiv_refl hF a.2) (domEquiv_refl hF b.2)
        ((nwQuotMk_eq_iff hF w a c).mp hac_eq)).1.mp haba
  | succ n ih =>
    intro b' c' hb'
    rcases exists_nwQuotMk_eq hF w (σ.symm n) with ⟨b, hb_mk⟩
    have hb : σ (nwQuotMk hF w b) = n := by rw [hb_mk, σ.apply_symm_apply]
    have hSbb' : SwRel M w b.1 b'.1 := (swRel_iff_succ hF σ b b').mpr (by omega)
    have h_of_eq : ∀ d' : NwSet M w,
        σ (nwQuotMk hF w a) + σ (nwQuotMk hF w b') = σ (nwQuotMk hF w d') →
          AwRel M w a.1 b'.1 d'.1 := fun d' hd' ↦ by
      have hd'Z : d'.1 ∉ ZwSet M w :=
        mt (mem_ZwSet_iff_apply_eq_zero hF σ d').mp (show σ (nwQuotMk hF w d') ≠ 0 by omega)
      rcases hPred d'.1 d'.2 hd'Z with ⟨c₀, _, hScd'⟩
      let c : NwSet M w := ⟨c₀, hScd'.left_mem_NwSet⟩
      have hc_succ := (swRel_iff_succ hF σ c d').mp hScd'
      exact hAdd a.1 b.1 b'.1 c.1 d'.1 hSbb' hScd' ((ih b c hb).mpr (by omega))
    refine ⟨fun hab'c' ↦ ?_, h_of_eq c'⟩
    rcases exists_nwQuotMk_eq hF w (σ.symm (σ (nwQuotMk hF w a) + σ (nwQuotMk hF w b')))
      with ⟨d', hd'_mk⟩
    have hd'_eq : σ (nwQuotMk hF w a) + σ (nwQuotMk hF w b') = σ (nwQuotMk hF w d') := by
      rw [hd'_mk, σ.apply_symm_apply]
    rw [(nwQuotMk_eq_iff hF w c' d').mpr (hFn a.1 b'.1 c'.1 d'.1 hab'c' (h_of_eq d' hd'_eq)),
      hd'_eq]

/-- Semantic encoding of multiplication: in any weakly Stalnakerian model satisfying `axConj` at
`w`, for any `σ : NwQuot hF w ≃o ℕ` and `a, b, c : NwSet M w`,
$M_w(a, b, c) \iff \sigma(a_\equiv) \times \sigma(b_\equiv) = \sigma(c_\equiv)$. -/
theorem mwRel_iff_mul (hF : M.frame.IsWeaklyStalnakerian) {w : M.frame.World}
    (hAx : axConj.WorldSatisfies M w) (σ : NwQuot hF w ≃o ℕ) (a b c : NwSet M w) :
    MwRel M w a.1 b.1 c.1 ↔
      σ (nwQuotMk hF w a) * σ (nwQuotMk hF w b) = σ (nwQuotMk hF w c) := by
  rcases worldSatisfies_axConj_iff.mp hAx with ⟨_, _, _, h4, h5, h6, _, h8⟩
  have hCg := worldSatisfies_ax4Cong_iff.mp h4; have hFn := (worldSatisfies_ax5Func_iff.mp h5).2
  have hUn := worldSatisfies_ax6Unit_iff.mp h6; have hProd := worldSatisfies_ax8Prod_iff.mp h8
  suffices ∀ (n : ℕ) (b c : NwSet M w), σ (nwQuotMk hF w b) = n → (MwRel M w a.1 b.1 c.1 ↔
      σ (nwQuotMk hF w a) * σ (nwQuotMk hF w b) = σ (nwQuotMk hF w c)) from
    this (σ (nwQuotMk hF w b)) b c rfl
  intro n; induction n with
  | zero =>
    intro b c hb0
    have hbZ : b.1 ∈ ZwSet M w := (mem_ZwSet_iff_apply_eq_zero hF σ b).mpr hb0
    have hmabb : MwRel M w a.1 b.1 b.1 := (hUn a.1 b.1 a.2 hbZ).2
    refine ⟨fun hmabc ↦ ?_, fun hprod ↦ ?_⟩
    · have hcb := (nwQuotMk_eq_iff hF w c b).mpr (hFn a.1 b.1 c.1 b.1 hmabc hmabb)
      rw [hb0, Nat.mul_zero, hcb, hb0]
    · have hbc_eq : nwQuotMk hF w b = nwQuotMk hF w c :=
        σ.injective (by rw [hb0, Nat.mul_zero] at hprod; rw [hb0]; exact hprod)
      exact (hCg a.1 b.1 b.1 a.1 b.1 c.1 (domEquiv_refl hF a.2) (domEquiv_refl hF b.2)
        ((nwQuotMk_eq_iff hF w b c).mp hbc_eq)).2.mp hmabb
  | succ n ih =>
    intro b' c' hb'
    rcases exists_nwQuotMk_eq hF w (σ.symm n) with ⟨b, hb_mk⟩
    have hb : σ (nwQuotMk hF w b) = n := by rw [hb_mk, σ.apply_symm_apply]
    have hSbb' : SwRel M w b.1 b'.1 := (swRel_iff_succ hF σ b b').mpr (by omega)
    have h_of_eq : ∀ u : NwSet M w,
        σ (nwQuotMk hF w a) * σ (nwQuotMk hF w b') = σ (nwQuotMk hF w u) →
          MwRel M w a.1 b'.1 u.1 := fun u hu ↦ by
      rcases exists_nwQuotMk_eq hF w (σ.symm (σ (nwQuotMk hF w a) * n)) with ⟨d, hd_mk⟩
      have hd : σ (nwQuotMk hF w d) = σ (nwQuotMk hF w a) * n := by
        rw [hd_mk, σ.apply_symm_apply]
      have hsum : σ (nwQuotMk hF w d) + σ (nwQuotMk hF w a) = σ (nwQuotMk hF w u) := by
        rw [hd, ← Nat.mul_add_one, ← hb', hu]
      exact hProd a.1 b.1 b'.1 d.1 u.1 hSbb' ((awRel_iff_add hF hAx σ d a u).mpr hsum)
        ((ih b d hb).mpr (by rw [hb, hd]))
    refine ⟨fun hmab'c' ↦ ?_, h_of_eq c'⟩
    rcases exists_nwQuotMk_eq hF w (σ.symm (σ (nwQuotMk hF w a) * σ (nwQuotMk hF w b')))
      with ⟨d', hd'_mk⟩
    have hd'_eq : σ (nwQuotMk hF w a) * σ (nwQuotMk hF w b') = σ (nwQuotMk hF w d') := by
      rw [hd'_mk, σ.apply_symm_apply]
    rw [(nwQuotMk_eq_iff hF w c' d').mpr (hFn a.1 b'.1 c'.1 d'.1 hmab'c' (h_of_eq d' hd'_eq)),
      hd'_eq]
end AddAndMulEncoding
end Papers.arxiv_2608_07387

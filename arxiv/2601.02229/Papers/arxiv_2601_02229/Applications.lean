module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas H Hamel, "Extended real number
   arithmetics via Dedekind cuts", arXiv:2601.02229, https://arxiv.org/abs/2601.02229. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Data.EReal.Lattice
public import PaperLib.Data.EReal.Scaling
public import Mathlib.Analysis.Convex.Cone.InnerDual
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2601_02229.Addition

import Mathlib.Data.EReal.Operations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Data.EReal.Operations

/-!
# Applications to Extended-Real Convex Analysis and Set Optimization

This module formalizes Section 8 of Andreas H. Hamel, *Extended real number arithmetics via
Dedekind cuts* (`arXiv:2601.02229`):

- **Epigraph convexity and Jensen's inequality with inf-addition (Theorem 8.1)**: equivalence of
  epigraph convexity of
  $f \colon X \to \overline{\mathbb{R}}$ and Jensen's inequality
  $f(\alpha x + (1 - \alpha) y) \leq \alpha f(x) \isum (1 - \alpha) f(y)$ for all $x, y \in X$
  and $\alpha \in (0, 1)$, counterexample for sup-addition $\ssum$, and the symmetric hypograph
  equivalence under $\ssum$ (Remark 8.2).
- **Pointwise inf-addition and infimal convolution of convex functions (Theorem 8.3)**:
  preservation of epigraph convexity under pointwise inf-addition
  $(f_1 \isum f_2)(x) = f_1(x) \isum f_2(x)$ and infimal convolution
  $(f_1 \square f_2)(x) = \inf \{f_1(x_1) \isum f_2(x_2) \mid x_1 + x_2 = x\}$, plus the
  counterexample for sup-addition.
- **Set-valued convex functions and improper scalarizations (Subsection 8.2, Example 8.5)**:
  $C$-convexity, upper cone extension $f^\triup$, upper
  closed convex sets $\mathcal{G}(E, C)$, dual cone $C^+$, support-type scalarizations
  $\varphi^\triup_{f, w}(x) = \inf_{z \in f^\triup(x)} \langle w, z \rangle$, and Hamel–Schrage's
  planar example of a $C$-proper $C$-convex set-valued function whose proper scalarizations fail
  to recover $f(0) = C$.

## Main declarations

- `Papers.arxiv_2601_02229.erealEpigraph`, `Papers.arxiv_2601_02229.erealHypograph`,
  `Papers.arxiv_2601_02229.convex_erealEpigraph_iff_infAdd_jensen`,
  `Papers.arxiv_2601_02229.supAdd_jensen_counterexample`,
  `Papers.arxiv_2601_02229.convex_erealHypograph_iff_supAdd_jensen`,
  `Papers.arxiv_2601_02229.erealInfConv`, `Papers.arxiv_2601_02229.convex_erealEpigraph_infAdd`,
  `Papers.arxiv_2601_02229.convex_erealEpigraph_infConv`,
  `Papers.arxiv_2601_02229.supAdd_functOperations_counterexample`
- `Papers.arxiv_2601_02229.IsConeConvex`, `Papers.arxiv_2601_02229.upperConeExt`,
  `Papers.arxiv_2601_02229.UpperClosedConvexSets`, `Papers.arxiv_2601_02229.dualConeSet`,
  `Papers.arxiv_2601_02229.upperScalarization`,
  `Papers.arxiv_2601_02229.exSetValuedFn_upperScalarization_proper_iff`,
  `Papers.arxiv_2601_02229.exSetValuedFn_upperScalarization_nonCollinear`,
  `Papers.arxiv_2601_02229.exSetValuedFn_properScalarizations_recover_halfspace`

## Source correspondence

From `ExtendedDedekind01-26.tex`:

- `\label{ThmConvexity}`, Remark 8.2: `erealEpigraph`, `erealHypograph`,
  `convex_erealEpigraph_iff_infAdd_jensen`, `supAdd_jensen_counterexample`,
  `convex_erealHypograph_iff_supAdd_jensen`
- `\label{ThmFunctOperations}`: `erealInfConv`, `convex_erealEpigraph_infAdd`,
  `convex_erealEpigraph_infConv`, `supAdd_functOperations_counterexample`
- `\label{EqJensenIneqSet}`, `\label{ExImproperScalarization}`: `IsConeConvex`, `upperConeExt`,
  `UpperClosedConvexSets`, `dualConeSet`, `upperScalarization`, `exVecV`, `exConeC`,
  `exHalfspaceHPlus`, `exSetValuedFn`, `exNonCollinearW`, `exConeC_isClosed_convex_cone`,
  `exSetValuedFn_eq_upperConeExt`, `exSetValuedFn_mem_upperClosedConvexSets`,
  `exSetValuedFn_isConeConvex`, `exSetValuedFn_proper`,
  `exSetValuedFn_upperScalarization_proper_iff`, `exSetValuedFn_upperScalarization_nonCollinear`,
  `exSetValuedFn_properScalarizations_recover_halfspace`
-/

@[expose] public section

namespace Papers.arxiv_2601_02229

open Set
open scoped Pointwise

noncomputable section

/-! ### Subsection 8.1: Convex extended-real-valued functions -/

section ExtendedRealConvexity

/-- The epigraph $\mathrm{epi}\, f = \{(x, r) \in X \times \mathbb{R} \mid f(x) \leq r\}$ of an
extended-real-valued function $f \colon X \to \overline{\mathbb{R}}$. -/
def erealEpigraph {X : Type*} (f : X → EReal) : Set (X × ℝ) := {p : X × ℝ | f p.1 ≤ (p.2 : EReal)}

/-- The hypograph $\mathrm{hypo}\, f = \{(x, r) \in X \times \mathbb{R} \mid r \leq f(x)\}$ of an
extended-real-valued function $f \colon X \to \overline{\mathbb{R}}$. -/
def erealHypograph {X : Type*} (f : X → EReal) : Set (X × ℝ) := {p : X × ℝ | (p.2 : EReal) ≤ f p.1}

@[simp]
theorem mem_erealEpigraph {X : Type*} {f : X → EReal} {p : X × ℝ} :
    p ∈ erealEpigraph f ↔ f p.1 ≤ (p.2 : EReal) := Iff.rfl

@[simp]
theorem mem_erealHypograph {X : Type*} {f : X → EReal} {p : X × ℝ} :
    p ∈ erealHypograph f ↔ (p.2 : EReal) ≤ f p.1 := Iff.rfl

private theorem infAdd_eq_neg_add_neg (x y : EReal) : infAdd x y = -((-x) + (-y)) := rfl

private theorem eq_bot_of_forall_coe_ge {z : EReal} (h : ∀ r : ℝ, z ≤ (r : EReal)) : z = ⊥ := by
  induction z using EReal.rec with
  | bot => rfl
  | coe s =>
    have hlt : s ≤ s - 1 := EReal.coe_le_coe_iff.1 (h (s - 1))
    linarith
  | top => exact (lt_irrefl (⊤ : EReal) (lt_of_le_of_lt (h 0) (EReal.coe_lt_top 0))).elim

private theorem eq_bot_of_forall_affine_ge {z : EReal} {α c : ℝ} (hα : 0 < α)
    (h : ∀ r : ℝ, z ≤ ((α * r + c : ℝ) : EReal)) : z = ⊥ := by
  refine eq_bot_of_forall_coe_ge fun t ↦ ?_
  have heq : α * ((t - c) / α) + c = t := by field_simp [hα.ne']; ring
  simpa [heq] using h ((t - c) / α)

private theorem le_coe_of_forall_pos_le_coe_add {z : EReal} {t : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → z ≤ ((t + ε : ℝ) : EReal)) : z ≤ (t : EReal) := by
  induction z using EReal.rec with
  | bot => exact bot_le
  | coe s =>
    refine EReal.coe_le_coe_iff.2 (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    exact EReal.coe_le_coe_iff.1 (h ε hε)
  | top =>
    exact (lt_irrefl (⊤ : EReal)
      (lt_of_le_of_lt (h 1 zero_lt_one) (EReal.coe_lt_top (t + 1)))).elim

private theorem coe_mul_infAdd_of_nonneg {c : ℝ} (hc : 0 ≤ c) (u v : EReal) :
    (c : EReal) * infAdd u v = infAdd ((c : EReal) * u) ((c : EReal) * v) := by
  rw [infAdd_eq_neg_add_neg, infAdd_eq_neg_add_neg, mul_neg]
  congr 1
  rw [EReal.left_distrib_of_nonneg_of_ne_top
    (EReal.coe_nonneg.2 hc) (EReal.coe_ne_top c) (-u) (-v), mul_neg, mul_neg]

/-- Theorem `\label{ThmConvexity}`: on any real vector space $X$, a
function $f \colon X \to \overline{\mathbb{R}}$ has convex epigraph if and only if
$f(\alpha x + (1 - \alpha) y) \leq \alpha f(x) \isum (1 - \alpha) f(y)$ for all $x, y \in X$ and
$\alpha \in (0, 1)$. -/
theorem convex_erealEpigraph_iff_infAdd_jensen
    {X : Type*} [AddCommGroup X] [Module ℝ X] (f : X → EReal) :
    Convex ℝ (erealEpigraph f) ↔
      ∀ (x y : X) (α : ℝ), 0 < α → α < 1 →
        f (α • x + (1 - α) • y) ≤
          infAdd ((α : EReal) * f x) (((1 - α : ℝ) : EReal) * f y) := by
  refine ⟨fun hconv x y α hα0 hα1 ↦ ?_, fun hjensen p hp q hq a b ha hb hab ↦ ?_⟩
  · have hβ0 : 0 < 1 - α := sub_pos.2 hα1
    have hsum : α + (1 - α) = 1 := add_sub_cancel α 1
    rcases eq_or_ne (f x) ⊤ with hfx_top | hfx_ne_top
    · rw [hfx_top, EReal.coe_mul_top_of_pos hα0, top_infAdd]; exact le_top
    rcases eq_or_ne (f y) ⊤ with hfy_top | hfy_ne_top
    · rw [hfy_top, EReal.coe_mul_top_of_pos hβ0, infAdd_top]; exact le_top
    rcases eq_or_ne (f x) ⊥ with hfx_bot | hfx_ne_bot
    · rcases eq_or_ne (f y) ⊥ with hfy_bot | hfy_ne_bot
      · have hbot : f (α • x + (1 - α) • y) = ⊥ := by
          refine eq_bot_of_forall_coe_ge fun r ↦ ?_
          have hcomb := hconv (x := (x, r)) (y := (y, r))
            (by simp [hfx_bot]) (by simp [hfy_bot]) hα0.le hβ0.le hsum
          simp only [mem_erealEpigraph, Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add,
            smul_eq_mul] at hcomb
          have hrr : α * r + (1 - α) * r = r := by ring
          rwa [hrr] at hcomb
        rw [hbot]; exact bot_le
      · set s := (f y).toReal
        have hs : (s : EReal) = f y := EReal.coe_toReal hfy_ne_top hfy_ne_bot
        have hbot : f (α • x + (1 - α) • y) = ⊥ := by
          refine eq_bot_of_forall_affine_ge (c := (1 - α) * s) hα0 fun r ↦ ?_
          have hcomb := hconv (x := (x, r)) (y := (y, s))
            (by simp [hfx_bot]) (by simp [hs]) hα0.le hβ0.le hsum
          simpa [mem_erealEpigraph, smul_eq_mul] using hcomb
        rw [hbot]; exact bot_le
    · set r := (f x).toReal
      have hr : (r : EReal) = f x := EReal.coe_toReal hfx_ne_top hfx_ne_bot
      rcases eq_or_ne (f y) ⊥ with hfy_bot | hfy_ne_bot
      · have hbot : f (α • x + (1 - α) • y) = ⊥ := by
          refine eq_bot_of_forall_affine_ge (c := α * r) hβ0 fun s ↦ ?_
          have hcomb := hconv (x := (x, r)) (y := (y, s))
            (by simp [hr]) (by simp [hfy_bot]) hα0.le hβ0.le hsum
          simp only [mem_erealEpigraph, Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add,
            smul_eq_mul] at hcomb
          rwa [add_comm ((1 - α) * s)]
        rw [hbot]; exact bot_le
      · set s := (f y).toReal
        have hs : (s : EReal) = f y := EReal.coe_toReal hfy_ne_top hfy_ne_bot
        have hcomb := hconv (x := (x, r)) (y := (y, s))
          (by simp [hr]) (by simp [hs]) hα0.le hβ0.le hsum
        simp only [mem_erealEpigraph, Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add,
          smul_eq_mul] at hcomb
        rw [← hr, ← hs, ← EReal.coe_mul, ← EReal.coe_mul, infAdd_coe_coe]; exact hcomb
  · rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa using hq
    rcases eq_or_lt_of_le hb with rfl | hb_pos
    · have ha1 : a = 1 := by linarith
      subst ha1; simpa using hp
    have hb_eq : b = 1 - a := by linarith
    have ha1 : a < 1 := by linarith
    simp only [mem_erealEpigraph, Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add,
      smul_eq_mul] at hp hq ⊢
    rw [hb_eq]
    calc f (a • p.1 + (1 - a) • q.1)
        ≤ infAdd ((a : EReal) * f p.1) (((1 - a : ℝ) : EReal) * f q.1) :=
          hjensen p.1 q.1 a ha_pos ha1
      _ ≤ infAdd ((a : EReal) * (p.2 : EReal)) (((1 - a : ℝ) : EReal) * (q.2 : EReal)) :=
          infAdd_le_infAdd ((EReal.coe_mul_le_coe_mul_iff ha_pos _ _).2 hp)
            ((EReal.coe_mul_le_coe_mul_iff (sub_pos.2 ha1) _ _).2 hq)
      _ = ((a * p.2 + (1 - a) * q.2 : ℝ) : EReal) := by
          rw [← EReal.coe_mul, ← EReal.coe_mul, infAdd_coe_coe]

private def stepCounterexampleFn (x : ℝ) : EReal :=
  if x < 0 then ⊤ else if x = 0 then 0 else ⊥

private theorem mem_erealEpigraph_stepCounterexampleFn {p : ℝ × ℝ} :
    p ∈ erealEpigraph stepCounterexampleFn ↔ (p.1 = 0 ∧ 0 ≤ p.2) ∨ 0 < p.1 := by
  simp only [mem_erealEpigraph, stepCounterexampleFn]
  rcases lt_trichotomy p.1 0 with hlt | heq | hgt
  · simp [hlt, not_lt_of_gt hlt, hlt.ne]
  · simp [heq]
  · simp [hgt, not_lt_of_gt hgt, hgt.ne']

private theorem convex_erealEpigraph_stepCounterexampleFn :
    Convex ℝ (erealEpigraph stepCounterexampleFn) := by
  intro p hp q hq a b ha hb hab
  rw [mem_erealEpigraph_stepCounterexampleFn] at hp hq ⊢
  simp only [Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add, smul_eq_mul]
  have hp1 : 0 ≤ p.1 := by rcases hp with ⟨h0, _⟩ | hpos <;> linarith
  have hq1 : 0 ≤ q.1 := by rcases hq with ⟨h0, _⟩ | hpos <;> linarith
  have hcomb1 : 0 ≤ a * p.1 + b * q.1 := add_nonneg (mul_nonneg ha hp1) (mul_nonneg hb hq1)
  rcases eq_or_lt_of_le hcomb1 with hzero | hpos
  · have hterm : ∀ {z : ℝ × ℝ} {c : ℝ},
        ((z.1 = 0 ∧ 0 ≤ z.2) ∨ 0 < z.1) → 0 ≤ c → c * z.1 = 0 → 0 ≤ c * z.2 := by
      intro z c hz hc hcz
      rcases mul_eq_zero.1 hcz with rfl | hz0
      · simp
      · rcases hz with ⟨_, hz2⟩ | hgt
        · exact mul_nonneg hc hz2
        · linarith
    have hap : a * p.1 = 0 := by linarith [mul_nonneg ha hp1, mul_nonneg hb hq1]
    have hbq : b * q.1 = 0 := by linarith
    exact Or.inl ⟨hzero.symm, add_nonneg (hterm hp ha hap) (hterm hq hb hbq)⟩
  · exact Or.inr hpos

/-- Counterexample in Section 8.1: for $f(x) = +\infty$ ($x < 0$), $0$ ($x = 0$), $-\infty$
($x > 0$), $\mathrm{epi}\, f$ is convex (so Jensen's inequality holds with $\isum$), whereas
$\tfrac{1}{2} f(-1) \ssum \tfrac{1}{2} f(1) = -\infty < 0 = f(\tfrac{1}{2}(-1) + \tfrac{1}{2}(1))$.
-/
theorem supAdd_jensen_counterexample :
    let f : ℝ → EReal := fun x ↦ if x < 0 then ⊤ else if x = 0 then 0 else ⊥
    Convex ℝ (erealEpigraph f) ∧
      ((1 / 2 : ℝ) : EReal) * f (-1) + ((1 / 2 : ℝ) : EReal) * f 1 <
        f ((1 / 2 : ℝ) • (-1 : ℝ) + (1 - 1 / 2 : ℝ) • (1 : ℝ)) := by
  intro f
  have hf_eq : f = stepCounterexampleFn := rfl
  refine ⟨hf_eq ▸ convex_erealEpigraph_stepCounterexampleFn, ?_⟩
  have hfm1 : f (-1) = ⊤ := by simp [f]
  have hf1 : f 1 = ⊥ := by
    dsimp [f]
    rw [ite_eq_right_iff.mpr (by norm_num), ite_eq_right_iff.mpr (by norm_num)]
  have hmid : (1 / 2 : ℝ) • (-1 : ℝ) + (1 - 1 / 2 : ℝ) • (1 : ℝ) = 0 := by norm_num
  have hf0 : f 0 = 0 := by simp [f]
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  rw [hfm1, hf1, hmid, hf0, EReal.coe_mul_top_of_pos hhalf, EReal.coe_mul_bot_of_pos hhalf,
    EReal.add_bot]
  exact EReal.bot_lt_coe 0

private theorem convex_erealHypograph_imp_epigraph_neg
    {X : Type*} [AddCommGroup X] [Module ℝ X] {f : X → EReal}
    (h : Convex ℝ (erealHypograph f)) : Convex ℝ (erealEpigraph fun x ↦ -f x) := by
  intro p hp q hq a b ha hb hab
  have hp' : (p.1, -p.2) ∈ erealHypograph f := by
    rw [mem_erealHypograph, EReal.coe_neg, ← EReal.neg_le_neg_iff, neg_neg]; exact hp
  have hq' : (q.1, -q.2) ∈ erealHypograph f := by
    rw [mem_erealHypograph, EReal.coe_neg, ← EReal.neg_le_neg_iff, neg_neg]; exact hq
  have hcomb := h hp' hq' ha hb hab
  simp only [mem_erealHypograph, Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add,
    smul_eq_mul] at hcomb
  have hneg_eq : a * -p.2 + b * -q.2 = -(a * p.2 + b * q.2) := by ring
  rw [hneg_eq, EReal.coe_neg, ← EReal.neg_le_neg_iff, neg_neg] at hcomb
  exact hcomb

/-- Remark 8.2 (concavity counterpart to Theorem `\label{ThmConvexity}`): on any real vector
space $X$, a function $f \colon X \to \overline{\mathbb{R}}$ has convex hypograph if and only if
$\alpha f(x) \ssum (1 - \alpha) f(y) \leq f(\alpha x + (1 - \alpha) y)$ for all $x, y \in X$ and
$\alpha \in (0, 1)$. -/
theorem convex_erealHypograph_iff_supAdd_jensen
    {X : Type*} [AddCommGroup X] [Module ℝ X] (f : X → EReal) :
    Convex ℝ (erealHypograph f) ↔
      ∀ (x y : X) (α : ℝ), 0 < α → α < 1 →
        ((α : EReal) * f x) + (((1 - α : ℝ) : EReal) * f y) ≤
          f (α • x + (1 - α) • y) := by
  let g : X → EReal := fun x ↦ -f x
  have hconv_iff : Convex ℝ (erealHypograph f) ↔ Convex ℝ (erealEpigraph g) := by
    refine ⟨convex_erealHypograph_imp_epigraph_neg, fun h p hp q hq a b ha hb hab ↦ ?_⟩
    have hpt_mem : ∀ z : X × ℝ, z ∈ erealHypograph f → (z.1, -z.2) ∈ erealEpigraph g := by
      intro z hz
      change -f z.1 ≤ ((-z.2 : ℝ) : EReal); rw [EReal.coe_neg]; exact EReal.neg_le_neg_iff.2 hz
    have hcomb := h (hpt_mem p hp) (hpt_mem q hq) ha hb hab
    simp only [mem_erealEpigraph, g, Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add,
      smul_eq_mul] at hcomb
    have hneg_eq : a * -p.2 + b * -q.2 = -(a * p.2 + b * q.2) := by ring
    rw [hneg_eq, EReal.coe_neg, EReal.neg_le_neg_iff] at hcomb; exact hcomb
  rw [hconv_iff, convex_erealEpigraph_iff_infAdd_jensen g]
  refine forall₅_congr fun x y α _ _ ↦ ?_
  dsimp [g]; rw [infAdd_eq_neg_add_neg, mul_neg, mul_neg, neg_neg, neg_neg, EReal.neg_le_neg_iff]

/-- The infimal convolution
$(f_1 \square f_2)(x) = \inf \{f_1(x_1) \isum f_2(x_2) \mid x_1 + x_2 = x\}$ of two
extended-real-valued functions $f_1, f_2 \colon X \to \overline{\mathbb{R}}$. -/
def erealInfConv {X : Type*} [AddCommGroup X] (f₁ f₂ : X → EReal) (x : X) : EReal :=
  sInf {v : EReal | ∃ x₁ x₂ : X, x₁ + x₂ = x ∧ v = infAdd (f₁ x₁) (f₂ x₂)}

/-- Theorem `\label{ThmFunctOperations}` (a): if $f_1, f_2 \colon X \to \overline{\mathbb{R}}$
have convex epigraphs, then their pointwise inf-sum $x \mapsto f_1(x) \isum f_2(x)$ has convex
epigraph. -/
theorem convex_erealEpigraph_infAdd
    {X : Type*} [AddCommGroup X] [Module ℝ X] {f₁ f₂ : X → EReal}
    (hf₁ : Convex ℝ (erealEpigraph f₁)) (hf₂ : Convex ℝ (erealEpigraph f₂)) :
    Convex ℝ (erealEpigraph (fun x ↦ infAdd (f₁ x) (f₂ x))) := by
  rw [convex_erealEpigraph_iff_infAdd_jensen] at hf₁ hf₂ ⊢
  intro x y α hα0 hα1
  have hβ0 : 0 ≤ 1 - α := (sub_pos.2 hα1).le
  calc infAdd (f₁ (α • x + (1 - α) • y)) (f₂ (α • x + (1 - α) • y))
      ≤ infAdd (infAdd ((α : EReal) * f₁ x) (((1 - α : ℝ) : EReal) * f₁ y))
          (infAdd ((α : EReal) * f₂ x) (((1 - α : ℝ) : EReal) * f₂ y)) :=
        infAdd_le_infAdd (hf₁ x y α hα0 hα1) (hf₂ x y α hα0 hα1)
    _ = infAdd (infAdd ((α : EReal) * f₁ x) ((α : EReal) * f₂ x))
          (infAdd (((1 - α : ℝ) : EReal) * f₁ y) (((1 - α : ℝ) : EReal) * f₂ y)) := by
        simp only [infAdd_assoc]; congr 1
        rw [← infAdd_assoc, infAdd_comm (((1 - α : ℝ) : EReal) * f₁ y), infAdd_assoc]
    _ = infAdd ((α : EReal) * infAdd (f₁ x) (f₂ x))
          (((1 - α : ℝ) : EReal) * infAdd (f₁ y) (f₂ y)) := by
        rw [← coe_mul_infAdd_of_nonneg hα0.le, ← coe_mul_infAdd_of_nonneg hβ0]

private theorem exists_infAdd_le_add_eps {X : Type*} [AddCommGroup X]
    {f₁ f₂ : X → EReal} {x : X} {r ε : ℝ}
    (hx : erealInfConv f₁ f₂ x ≤ (r : EReal)) (hε : 0 < ε) :
    ∃ x₁ x₂ : X, x₁ + x₂ = x ∧ infAdd (f₁ x₁) (f₂ x₂) ≤ ((r + ε : ℝ) : EReal) := by
  have hlt : erealInfConv f₁ f₂ x < ((r + ε : ℝ) : EReal) :=
    hx.trans_lt (EReal.coe_lt_coe_iff.2 (lt_add_of_pos_right r hε))
  by_contra! hall
  have hle : ((r + ε : ℝ) : EReal) ≤ erealInfConv f₁ f₂ x := by
    refine le_sInf ?_
    rintro v ⟨x₁, x₂, hx₁₂, rfl⟩
    exact le_of_lt (hall x₁ x₂ hx₁₂)
  exact not_lt_of_ge hle hlt

/-- Theorem `\label{ThmFunctOperations}` (b): if $f_1, f_2 \colon X \to \overline{\mathbb{R}}$
have convex epigraphs, then their infimal convolution $f_1 \square f_2$ has convex epigraph. -/
theorem convex_erealEpigraph_infConv
    {X : Type*} [AddCommGroup X] [Module ℝ X] {f₁ f₂ : X → EReal}
    (hf₁ : Convex ℝ (erealEpigraph f₁)) (hf₂ : Convex ℝ (erealEpigraph f₂)) :
    Convex ℝ (erealEpigraph (erealInfConv f₁ f₂)) := by
  have hj₁ := (convex_erealEpigraph_iff_infAdd_jensen f₁).1 hf₁
  have hj₂ := (convex_erealEpigraph_iff_infAdd_jensen f₂).1 hf₂
  intro p hp q hq a b ha hb hab
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; simpa using hq
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    subst ha1; simpa using hp
  have hb_eq : b = 1 - a := by linarith
  have ha1 : a < 1 := by linarith
  simp only [mem_erealEpigraph, Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add,
    smul_eq_mul] at hp hq ⊢
  refine le_coe_of_forall_pos_le_coe_add fun ε hε ↦ ?_
  obtain ⟨x₁, x₂, hx₁₂, hrx⟩ := exists_infAdd_le_add_eps hp hε
  obtain ⟨y₁, y₂, hy₁₂, hsy⟩ := exists_infAdd_le_add_eps hq hε
  have hsum_z : (a • x₁ + b • y₁) + (a • x₂ + b • y₂) = a • p.1 + b • q.1 := by
    calc (a • x₁ + b • y₁) + (a • x₂ + b • y₂)
        = (a • x₁ + a • x₂) + (b • y₁ + b • y₂) := by abel
      _ = a • (x₁ + x₂) + b • (y₁ + y₂) := by rw [← smul_add, ← smul_add]
      _ = a • p.1 + b • q.1 := by rw [hx₁₂, hy₁₂]
  have hinf_le : erealInfConv f₁ f₂ (a • p.1 + b • q.1) ≤
      infAdd (f₁ (a • x₁ + b • y₁)) (f₂ (a • x₂ + b • y₂)) :=
    sInf_le ⟨a • x₁ + b • y₁, a • x₂ + b • y₂, hsum_z, rfl⟩
  have h1 : f₁ (a • x₁ + b • y₁) ≤ infAdd ((a : EReal) * f₁ x₁) ((b : EReal) * f₁ y₁) := by
    rw [hb_eq]; exact hj₁ x₁ y₁ a ha_pos ha1
  have h2 : f₂ (a • x₂ + b • y₂) ≤ infAdd ((a : EReal) * f₂ x₂) ((b : EReal) * f₂ y₂) := by
    rw [hb_eq]; exact hj₂ x₂ y₂ a ha_pos ha1
  calc erealInfConv f₁ f₂ (a • p.1 + b • q.1)
      ≤ infAdd (f₁ (a • x₁ + b • y₁)) (f₂ (a • x₂ + b • y₂)) := hinf_le
    _ ≤ infAdd (infAdd ((a : EReal) * f₁ x₁) ((b : EReal) * f₁ y₁))
          (infAdd ((a : EReal) * f₂ x₂) ((b : EReal) * f₂ y₂)) := infAdd_le_infAdd h1 h2
    _ = infAdd (infAdd ((a : EReal) * f₁ x₁) ((a : EReal) * f₂ x₂))
          (infAdd ((b : EReal) * f₁ y₁) ((b : EReal) * f₂ y₂)) := by
        simp only [infAdd_assoc]; congr 1
        rw [← infAdd_assoc, infAdd_comm ((b : EReal) * f₁ y₁), infAdd_assoc]
    _ = infAdd ((a : EReal) * infAdd (f₁ x₁) (f₂ x₂))
          ((b : EReal) * infAdd (f₁ y₁) (f₂ y₂)) := by
        rw [← coe_mul_infAdd_of_nonneg ha_pos.le, ← coe_mul_infAdd_of_nonneg hb_pos.le]
    _ ≤ infAdd ((a : EReal) * ((p.2 + ε : ℝ) : EReal))
          ((b : EReal) * ((q.2 + ε : ℝ) : EReal)) :=
        infAdd_le_infAdd ((EReal.coe_mul_le_coe_mul_iff ha_pos _ _).2 hrx)
          ((EReal.coe_mul_le_coe_mul_iff hb_pos _ _).2 hsy)
    _ = (((a * p.2 + b * q.2) + ε : ℝ) : EReal) := by
        rw [← EReal.coe_mul, ← EReal.coe_mul, infAdd_coe_coe]
        congr 1
        calc a * (p.2 + ε) + b * (q.2 + ε) = (a * p.2 + b * q.2) + (a + b) * ε := by ring
          _ = (a * p.2 + b * q.2) + ε := by rw [hab, one_mul]

/-- Counterexample in Section 8.1 (after Theorem `\label{ThmFunctOperations}`): taking $f_1$ as
in `supAdd_jensen_counterexample` and $f_2(x) = f_1(-x)$, both $f_1$ and $f_2$ have convex
epigraphs, yet their pointwise sup-sum $x \mapsto f_1(x) \ssum f_2(x)$ equals $0$ at $x = 0$ and
$-\infty$ elsewhere, so its epigraph is not convex. -/
theorem supAdd_functOperations_counterexample :
    let f₁ : ℝ → EReal := fun x ↦ if x < 0 then ⊤ else if x = 0 then 0 else ⊥
    let f₂ : ℝ → EReal := fun x ↦ f₁ (-x)
    Convex ℝ (erealEpigraph f₁) ∧ Convex ℝ (erealEpigraph f₂) ∧
      ¬ Convex ℝ (erealEpigraph (fun x ↦ f₁ x + f₂ x)) := by
  intro f₁ f₂
  have hf₁_eq : f₁ = stepCounterexampleFn := rfl
  have hf₁ : Convex ℝ (erealEpigraph f₁) := hf₁_eq ▸ convex_erealEpigraph_stepCounterexampleFn
  have hf₂ : Convex ℝ (erealEpigraph f₂) := by
    intro p hp q hq a b ha hb hab
    have hcomb := hf₁ (x := (-p.1, p.2)) (y := (-q.1, q.2)) hp hq ha hb hab
    simp only [mem_erealEpigraph, f₂, Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add,
      smul_eq_mul] at hcomb ⊢
    convert hcomb using 2; ring
  refine ⟨hf₁, hf₂, fun hconv ↦ ?_⟩
  have hf₁_m1 : f₁ (-1) = ⊤ := by simp [f₁]
  have hf₁_1 : f₁ 1 = ⊥ := by
    dsimp [f₁]
    rw [ite_eq_right_iff.mpr (by norm_num), ite_eq_right_iff.mpr (by norm_num)]
  have hf₁_0 : f₁ 0 = 0 := by simp [f₁]
  have hcomb := hconv
    (show ((-1 : ℝ), (-1 : ℝ)) ∈ erealEpigraph (fun x ↦ f₁ x + f₂ x) by
      simp [mem_erealEpigraph, f₂, hf₁_m1, hf₁_1])
    (show ((1 : ℝ), (-1 : ℝ)) ∈ erealEpigraph (fun x ↦ f₁ x + f₂ x) by
      simp [mem_erealEpigraph, f₂, hf₁_m1, hf₁_1])
    (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have hpt : (1 / 2 : ℝ) • ((-1 : ℝ), (-1 : ℝ)) + (1 / 2 : ℝ) • ((1 : ℝ), (-1 : ℝ)) =
      ((0 : ℝ), (-1 : ℝ)) := by ext <;> norm_num
  rw [hpt] at hcomb
  simp only [mem_erealEpigraph, f₂, neg_zero, hf₁_0, add_zero] at hcomb
  linarith [EReal.coe_le_coe_iff.1 hcomb]

end ExtendedRealConvexity

/-! ### Subsection 8.2: Set-valued convex functions and improper scalarizations -/

section SetValuedConvexity

/-- A set-valued function $f \colon X \to \mathcal{P}(E)$ is $C$-convex
if $\alpha f(x) + (1 - \alpha) f(y) \subseteq f(\alpha x + (1 - \alpha) y) + C$ for all $x, y \in X$
and $\alpha \in (0, 1)$. -/
def IsConeConvex {X E : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup E] [Module ℝ E]
    (C : Set E) (f : X → Set E) : Prop :=
  ∀ (x y : X) (α : ℝ), 0 < α → α < 1 →
    α • f x + (1 - α) • f y ⊆ f (α • x + (1 - α) • y) + C

/-- The upper cone extension $f^\triup \colon X \to \mathcal{P}(E)$ defined by
$f^\triup(x) = \mathrm{cl}(f(x) + C)$ when $f(x) \neq \emptyset$ and $\emptyset$ otherwise. -/
def upperConeExt {X E : Type*} [Add E] [TopologicalSpace E]
    (C : Set E) (f : X → Set E) (x : X) : Set E := by
  classical exact if (f x).Nonempty then closure (f x + C) else ∅

/-- The family $\mathcal{G}(E, C) = \{A \subseteq E \mid A = \mathrm{cl}\,\mathrm{co}(A + C)\}$
of upper closed convex subsets of $E$ with respect to $C$. -/
def UpperClosedConvexSets (E : Type*) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (C : Set E) : Set (Set E) :=
  {A : Set E | A = closure (convexHull ℝ (A + C))}

/-- The positive dual cone $C^+ = \{w \in E \mid \forall z \in C,\ 0 \leq \langle w, z \rangle\}$.
-/
def dualConeSet {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (C : Set E) : Set E :=
  {w : E | ∀ z ∈ C, 0 ≤ inner ℝ w z}

/-- The support-type scalarization
$\varphi^\triup_{f, w}(x) = \inf_{z \in f^\triup(x)} \langle w, z \rangle \in \overline{\mathbb{R}}$
of a set-valued function $f$ in direction $w$. -/
def upperScalarization {X E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (C : Set E) (f : X → Set E) (w : E) (x : X) : EReal :=
  ⨅ z ∈ upperConeExt C f x, ((inner ℝ w z : ℝ) : EReal)

/-- Direction $v = (0, 1)^\top \in \mathbb{R}^2$ in Example `\label{ExImproperScalarization}`. -/
def exVecV : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]

/-- Ordering cone $C = \{s v \mid s \geq 0\} \subseteq \mathbb{R}^2$ in Example
`\label{ExImproperScalarization}`. -/
def exConeC : Set (EuclideanSpace ℝ (Fin 2)) := {z | ∃ s : ℝ, 0 ≤ s ∧ z = s • exVecV}

/-- Closed upper halfspace $H^+(v) = \{z \in \mathbb{R}^2 \mid \langle v, z \rangle \geq 0\}$ in
Example `\label{ExImproperScalarization}`. -/
def exHalfspaceHPlus : Set (EuclideanSpace ℝ (Fin 2)) := {z | 0 ≤ inner ℝ exVecV z}

/-- The set-valued function $f \colon \mathbb{R} \to \mathcal{P}(\mathbb{R}^2)$ in Example
`\label{ExImproperScalarization}`, mapping $x > 0$ to $H^+(v)$, $x = 0$ to $C$, and $x < 0$ to
$\emptyset$. -/
def exSetValuedFn : ℝ → Set (EuclideanSpace ℝ (Fin 2)) :=
  fun x ↦ if 0 < x then exHalfspaceHPlus else if x = 0 then exConeC else ∅

/-- Non-collinear direction $w = (1, 1)^\top \in C^+$ in Example
`\label{ExImproperScalarization}`. -/
def exNonCollinearW : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]

private theorem exVecV_zero : exVecV 0 = 0 := rfl
private theorem exVecV_one : exVecV 1 = 1 := rfl

private theorem inner_euclidean2 (w z : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ w z = w 0 * z 0 + w 1 * z 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [RCLike.inner_apply, mul_comm]

private theorem mem_exConeC_iff {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ exConeC ↔ z 0 = 0 ∧ 0 ≤ z 1 := by
  refine ⟨?_, fun ⟨hz0, hz1⟩ ↦ ⟨z 1, hz1, ?_⟩⟩
  · rintro ⟨s, hs, rfl⟩; simp [exVecV_zero, exVecV_one, hs]
  · ext i; fin_cases i <;> simp [exVecV_zero, exVecV_one, hz0]

private theorem mem_exHalfspaceHPlus_iff {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ exHalfspaceHPlus ↔ 0 ≤ z 1 := by
  simp [exHalfspaceHPlus, inner_euclidean2, exVecV_zero, exVecV_one]

private theorem exConeC_subset_exHalfspaceHPlus : exConeC ⊆ exHalfspaceHPlus := fun _ hz ↦
  mem_exHalfspaceHPlus_iff.2 (mem_exConeC_iff.1 hz).2

private theorem exSetValuedFn_subset_exHalfspaceHPlus (x : ℝ) :
    exSetValuedFn x ⊆ exHalfspaceHPlus := by
  simp only [exSetValuedFn]
  split_ifs
  · exact Subset.rfl
  · exact exConeC_subset_exHalfspaceHPlus
  · exact empty_subset _

private theorem exHalfspaceHPlus_isClosed : IsClosed exHalfspaceHPlus := by
  have hiff : exHalfspaceHPlus = {z : EuclideanSpace ℝ (Fin 2) | 0 ≤ z 1} := by
    ext z; exact mem_exHalfspaceHPlus_iff
  rw [hiff]
  exact isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)

private theorem exHalfspaceHPlus_convex : Convex ℝ exHalfspaceHPlus := by
  intro x hx y hy a b ha hb _
  rw [mem_exHalfspaceHPlus_iff] at hx hy ⊢
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)

private theorem exHalfspaceHPlus_add_exConeC : exHalfspaceHPlus + exConeC = exHalfspaceHPlus := by
  apply Subset.antisymm
  · rintro _ ⟨x, hx, c, hc, rfl⟩
    rw [mem_exHalfspaceHPlus_iff] at hx ⊢
    have hc1 : 0 ≤ c 1 := (mem_exConeC_iff.1 hc).2
    simp only [PiLp.add_apply]; linarith
  · intro x hx; exact ⟨x, hx, 0, mem_exConeC_iff.2 ⟨rfl, le_rfl⟩, add_zero x⟩

/-- Example `\label{ExImproperScalarization}` (cone properties): $C = \{s v \mid s \geq 0\}$ is a
closed convex cone in $\mathbb{R}^2$ with $C \neq \emptyset$ and $C \neq \mathbb{R}^2$. -/
theorem exConeC_isClosed_convex_cone :
    IsClosed exConeC ∧ Convex ℝ exConeC ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ exConeC ∧
      (∀ s : ℝ, 0 ≤ s → ∀ z ∈ exConeC, s • z ∈ exConeC) ∧
      (∀ z₁ ∈ exConeC, ∀ z₂ ∈ exConeC, z₁ + z₂ ∈ exConeC) ∧
      exConeC ≠ ∅ ∧ exConeC ≠ Set.univ := by
  have hcone_eq : exConeC =
      {z : EuclideanSpace ℝ (Fin 2) | z 0 = 0} ∩ {z : EuclideanSpace ℝ (Fin 2) | 0 ≤ z 1} := by
    ext z; exact mem_exConeC_iff
  have hclosed : IsClosed exConeC := by
    rw [hcone_eq]
    exact IsClosed.inter
      (isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0) continuous_const)
      (isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1))
  have hconv : Convex ℝ exConeC := by
    intro x hx y hy a b ha hb _
    rcases mem_exConeC_iff.1 hx with ⟨hx0, hx1⟩; rcases mem_exConeC_iff.1 hy with ⟨hy0, hy1⟩
    refine mem_exConeC_iff.2 ⟨by simp [hx0, hy0], ?_⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha hx1) (mul_nonneg hb hy1)
  have hzero : (0 : EuclideanSpace ℝ (Fin 2)) ∈ exConeC := mem_exConeC_iff.2 ⟨rfl, le_rfl⟩
  have hsmul : ∀ s : ℝ, 0 ≤ s → ∀ z ∈ exConeC, s • z ∈ exConeC := by
    intro s hs z hz; rcases mem_exConeC_iff.1 hz with ⟨hz0, hz1⟩
    refine mem_exConeC_iff.2 ⟨by simp [hz0], ?_⟩
    simp only [PiLp.smul_apply, smul_eq_mul]; exact mul_nonneg hs hz1
  have hadd : ∀ z₁ ∈ exConeC, ∀ z₂ ∈ exConeC, z₁ + z₂ ∈ exConeC := by
    intro z₁ hz₁ z₂ hz₂
    rcases mem_exConeC_iff.1 hz₁ with ⟨h10, h11⟩; rcases mem_exConeC_iff.1 hz₂ with ⟨h20, h21⟩
    refine mem_exConeC_iff.2 ⟨by simp [h10, h20], ?_⟩
    simp only [PiLp.add_apply]; exact add_nonneg h11 h21
  have hne_univ : exConeC ≠ Set.univ := by
    intro huniv
    have h0 := (mem_exConeC_iff.1 (huniv ▸ Set.mem_univ (WithLp.toLp 2 ![1, 0]))).1
    change (1 : ℝ) = 0 at h0; norm_num at h0
  exact ⟨hclosed, hconv, hzero, hsmul, hadd, Set.nonempty_iff_ne_empty.1 ⟨0, hzero⟩, hne_univ⟩

private theorem exConeC_add_exConeC : exConeC + exConeC = exConeC := by
  rcases exConeC_isClosed_convex_cone with ⟨_, _, hzero, _, hadd, _, _⟩
  apply Subset.antisymm
  · rintro _ ⟨z₁, hz₁, z₂, hz₂, rfl⟩; exact hadd z₁ hz₁ z₂ hz₂
  · intro z hz; exact ⟨z, hz, 0, hzero, add_zero z⟩

/-- Example `\label{ExImproperScalarization}` (coincidence with upper cone extension):
$f(x) = f^\triup(x)$ for every $x \in \mathbb{R}$. -/
theorem exSetValuedFn_eq_upperConeExt (x : ℝ) :
    exSetValuedFn x = upperConeExt exConeC exSetValuedFn x := by
  rcases exConeC_isClosed_convex_cone with ⟨_, _, hzero, _, _, _, _⟩
  rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
  · have hfx : exSetValuedFn x = ∅ := by simp [exSetValuedFn, not_lt_of_gt hx_neg, hx_neg.ne]
    simp [upperConeExt, hfx]
  · have hfx : exSetValuedFn 0 = exConeC := by simp [exSetValuedFn]
    have hne : exConeC.Nonempty := ⟨0, hzero⟩
    simp [upperConeExt, hfx, hne, exConeC_add_exConeC]
  · have hfx : exSetValuedFn x = exHalfspaceHPlus := by simp [exSetValuedFn, hx_pos]
    have hne : exHalfspaceHPlus.Nonempty := ⟨0, exConeC_subset_exHalfspaceHPlus hzero⟩
    simp [upperConeExt, hfx, hne, exHalfspaceHPlus_add_exConeC,
      exHalfspaceHPlus_isClosed.closure_eq]

/-- Example `\label{ExImproperScalarization}` (values in $\mathcal{G}(\mathbb{R}^2, C)$):
$f(x) \in \mathcal{G}(\mathbb{R}^2, C)$ for every $x \in \mathbb{R}$. -/
theorem exSetValuedFn_mem_upperClosedConvexSets (x : ℝ) :
    exSetValuedFn x ∈ UpperClosedConvexSets (EuclideanSpace ℝ (Fin 2)) exConeC := by
  rcases exConeC_isClosed_convex_cone with ⟨hC_closed, hC_conv, _, _, _, _, _⟩
  simp only [UpperClosedConvexSets, Set.mem_ofPred_eq, exSetValuedFn]
  split_ifs with hx_pos hx_eq
  · rw [exHalfspaceHPlus_add_exConeC, exHalfspaceHPlus_convex.convexHull_eq,
      exHalfspaceHPlus_isClosed.closure_eq]
  · rw [exConeC_add_exConeC, hC_conv.convexHull_eq, hC_closed.closure_eq]
  · simp

/-- Example `\label{ExImproperScalarization}` ($C$-convexity): $f$ is $C$-convex on $\mathbb{R}$. -/
theorem exSetValuedFn_isConeConvex : IsConeConvex exConeC exSetValuedFn := by
  intro x y α hα0 hα1
  have hβ0 : 0 < 1 - α := sub_pos.2 hα1
  have hsum : α + (1 - α) = 1 := add_sub_cancel α 1
  rcases lt_or_ge x 0 with hx_neg | hx_nonneg
  · have hfx : exSetValuedFn x = ∅ := by simp [exSetValuedFn, not_lt_of_gt hx_neg, hx_neg.ne]
    simp [hfx]
  rcases lt_or_ge y 0 with hy_neg | hy_nonneg
  · have hfy : exSetValuedFn y = ∅ := by simp [exSetValuedFn, not_lt_of_gt hy_neg, hy_neg.ne]
    simp [hfy]
  by_cases hxy0 : x = 0 ∧ y = 0
  · rcases hxy0 with ⟨rfl, rfl⟩
    have hcomb0 : α • (0 : ℝ) + (1 - α) • (0 : ℝ) = 0 := by simp
    have hf0 : exSetValuedFn 0 = exConeC := by simp [exSetValuedFn]
    rw [hcomb0, hf0, exConeC_add_exConeC]
    rcases exConeC_isClosed_convex_cone with ⟨_, hC_conv, _, _, _, _, _⟩
    rintro _ ⟨u, ⟨a, ha, rfl⟩, v, ⟨b, hb, rfl⟩, rfl⟩
    exact hC_conv ha hb hα0.le hβ0.le hsum
  · have hcomb_pos : 0 < α • x + (1 - α) • y := by
      simp only [smul_eq_mul]
      rcases eq_or_lt_of_le hx_nonneg with rfl | hx_pos
      · have hy_pos : 0 < y := lt_of_le_of_ne hy_nonneg fun hy0 ↦ hxy0 ⟨rfl, hy0.symm⟩
        linarith [mul_pos hβ0 hy_pos]
      · linarith [mul_pos hα0 hx_pos, mul_nonneg hβ0.le hy_nonneg]
    have hfc : exSetValuedFn (α • x + (1 - α) • y) = exHalfspaceHPlus :=
      ite_eq_left_iff.mpr fun h ↦ (h hcomb_pos).elim
    rw [hfc, exHalfspaceHPlus_add_exConeC]
    rintro _ ⟨u, ⟨a, ha, rfl⟩, v, ⟨b, hb, rfl⟩, rfl⟩
    exact exHalfspaceHPlus_convex (exSetValuedFn_subset_exHalfspaceHPlus x ha)
      (exSetValuedFn_subset_exHalfspaceHPlus y hb) hα0.le hβ0.le hsum

/-- Example `\label{ExImproperScalarization}` ($C$-properness):
$\mathrm{dom}\, f = \{x \in \mathbb{R} \mid f(x) \neq \emptyset\} \neq \emptyset$ and
$f(x) \neq \mathbb{R}^2$ for all $x \in \mathbb{R}$. -/
theorem exSetValuedFn_proper :
    {x : ℝ | (exSetValuedFn x).Nonempty}.Nonempty ∧ ∀ x : ℝ, exSetValuedFn x ≠ Set.univ := by
  rcases exConeC_isClosed_convex_cone with ⟨_, _, hzero, _, _, _, _⟩
  have hf0 : exSetValuedFn 0 = exConeC := by simp [exSetValuedFn]
  refine ⟨⟨0, by rw [Set.mem_ofPred_eq, hf0]; exact ⟨0, hzero⟩⟩, fun x huniv ↦ ?_⟩
  have hmem : WithLp.toLp 2 ![0, -1] ∈ exHalfspaceHPlus :=
    exSetValuedFn_subset_exHalfspaceHPlus x (huniv ▸ Set.mem_univ _)
  have hnonneg : (0 : ℝ) ≤ -1 := mem_exHalfspaceHPlus_iff.1 hmem
  linarith

private theorem mem_dualConeSet_exConeC_iff {w : EuclideanSpace ℝ (Fin 2)} :
    w ∈ dualConeSet exConeC ↔ 0 ≤ w 1 := by
  refine ⟨fun hw ↦ ?_, fun hw1 z hz ↦ ?_⟩
  · have hinner := hw exVecV (mem_exConeC_iff.2 ⟨rfl, zero_le_one⟩)
    rwa [inner_euclidean2, exVecV_zero, exVecV_one, mul_zero, zero_add, mul_one] at hinner
  · rcases mem_exConeC_iff.1 hz with ⟨hz0, hz1⟩
    rw [inner_euclidean2, hz0, mul_zero, zero_add]
    exact mul_nonneg hw1 hz1

private theorem upperScalarization_exSetValuedFn_of_neg {w : EuclideanSpace ℝ (Fin 2)}
    {x : ℝ} (hx : x < 0) : upperScalarization exConeC exSetValuedFn w x = ⊤ := by
  rw [upperScalarization, ← exSetValuedFn_eq_upperConeExt]
  have hfx : exSetValuedFn x = ∅ := by simp [exSetValuedFn, not_lt_of_gt hx, hx.ne]
  rw [hfx]; simp

private theorem upperScalarization_exSetValuedFn_zero {w : EuclideanSpace ℝ (Fin 2)}
    (hw : w ∈ dualConeSet exConeC) : upperScalarization exConeC exSetValuedFn w 0 = 0 := by
  rw [upperScalarization, ← exSetValuedFn_eq_upperConeExt]
  have hf0 : exSetValuedFn 0 = exConeC := by simp [exSetValuedFn]
  rw [hf0]
  apply le_antisymm
  · rcases exConeC_isClosed_convex_cone with ⟨_, _, hzero, _, _, _, _⟩
    refine iInf_le_of_le 0 (iInf_le_of_le hzero ?_); simp
  · exact le_iInf₂ fun z hz ↦ EReal.coe_nonneg.2 (hw z hz)

private theorem upperScalarization_exSetValuedFn_pos_of_w0_eq_zero
    {w : EuclideanSpace ℝ (Fin 2)} (hw : w ∈ dualConeSet exConeC) (hw0 : w 0 = 0)
    {x : ℝ} (hx : 0 < x) : upperScalarization exConeC exSetValuedFn w x = 0 := by
  rw [upperScalarization, ← exSetValuedFn_eq_upperConeExt]
  have hfx : exSetValuedFn x = exHalfspaceHPlus := by simp [exSetValuedFn, hx]
  rw [hfx]
  apply le_antisymm
  · refine iInf_le_of_le 0 (iInf_le_of_le (mem_exHalfspaceHPlus_iff.2 le_rfl) ?_); simp
  · refine le_iInf₂ fun z hz ↦ EReal.coe_nonneg.2 ?_
    rw [inner_euclidean2, hw0, zero_mul, zero_add]
    exact mul_nonneg (mem_dualConeSet_exConeC_iff.1 hw) (mem_exHalfspaceHPlus_iff.1 hz)

private theorem upperScalarization_exSetValuedFn_pos_of_w0_ne_zero
    {w : EuclideanSpace ℝ (Fin 2)} (hw0 : w 0 ≠ 0) {x : ℝ} (hx : 0 < x) :
    upperScalarization exConeC exSetValuedFn w x = ⊥ := by
  rw [upperScalarization, ← exSetValuedFn_eq_upperConeExt]
  have hfx : exSetValuedFn x = exHalfspaceHPlus := by simp [exSetValuedFn, hx]
  rw [hfx]
  refine eq_bot_of_forall_coe_ge fun r ↦ ?_
  let zr : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(r - 1) / w 0, 0]
  have hzr_mem : zr ∈ exHalfspaceHPlus := by
    rw [mem_exHalfspaceHPlus_iff]; change (0 : ℝ) ≤ 0; exact le_rfl
  have hinner : inner ℝ w zr = r - 1 := by
    rw [inner_euclidean2]; change w 0 * ((r - 1) / w 0) + w 1 * 0 = r - 1; field_simp [hw0]; ring
  calc ⨅ z ∈ exHalfspaceHPlus, ((inner ℝ w z : ℝ) : EReal)
      ≤ ((inner ℝ w zr : ℝ) : EReal) := iInf_le_of_le zr (iInf_le_of_le hzr_mem le_rfl)
    _ = ((r - 1 : ℝ) : EReal) := by rw [hinner]
    _ ≤ (r : EReal) := EReal.coe_le_coe_iff.2 (by linarith)

/-- Example `\label{ExImproperScalarization}` (characterization of proper scalarizations): for
$w \in C^+$, the scalarization $\varphi^\triup_{f, w}$ is proper ($\varphi^\triup_{f, w}(x) \neq
-\infty$ for all $x \in \mathbb{R}$ and $\mathrm{dom}\,\varphi^\triup_{f, w} \neq \emptyset$) if
and only if $w_1 = 0$, i.e., $w$ is collinear with $v = (0, 1)^\top$. -/
theorem exSetValuedFn_upperScalarization_proper_iff
    {w : EuclideanSpace ℝ (Fin 2)} (hw : w ∈ dualConeSet exConeC) :
    ((∀ x : ℝ, upperScalarization exConeC exSetValuedFn w x ≠ ⊥) ∧
        (∃ x : ℝ, upperScalarization exConeC exSetValuedFn w x ≠ ⊤)) ↔ w 0 = 0 := by
  refine ⟨fun ⟨hno_bot, _⟩ ↦ ?_, fun hw0 ↦ ⟨fun x ↦ ?_, ⟨0, ?_⟩⟩⟩
  · by_contra hw0
    exact hno_bot 1 (upperScalarization_exSetValuedFn_pos_of_w0_ne_zero hw0 zero_lt_one)
  · rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
    · rw [upperScalarization_exSetValuedFn_of_neg hx_neg]; exact top_ne_bot
    · rw [upperScalarization_exSetValuedFn_zero hw]; exact EReal.coe_ne_bot 0
    · rw [upperScalarization_exSetValuedFn_pos_of_w0_eq_zero hw hw0 hx_pos]
      exact EReal.coe_ne_bot 0
  · rw [upperScalarization_exSetValuedFn_zero hw]; exact EReal.coe_ne_top 0

/-- Example `\label{ExImproperScalarization}` (explicit improper scalarization): for
$w = (1, 1)^\top \in C^+$, $\varphi^\triup_{f, w}(x)$ equals $-\infty$ for $x > 0$, $0$ for
$x = 0$, and $+\infty$ for $x < 0$. -/
theorem exSetValuedFn_upperScalarization_nonCollinear :
    exNonCollinearW ∈ dualConeSet exConeC ∧
      ∀ x : ℝ, upperScalarization exConeC exSetValuedFn exNonCollinearW x =
        if 0 < x then ⊥ else if x = 0 then 0 else ⊤ := by
  have hw_mem : exNonCollinearW ∈ dualConeSet exConeC := by
    rw [mem_dualConeSet_exConeC_iff]; change (0 : ℝ) ≤ 1; exact zero_le_one
  refine ⟨hw_mem, fun x ↦ ?_⟩
  rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
  · simp [not_lt_of_gt hx_neg, hx_neg.ne, upperScalarization_exSetValuedFn_of_neg hx_neg]
  · simp [upperScalarization_exSetValuedFn_zero hw_mem]
  · simp [hx_pos, upperScalarization_exSetValuedFn_pos_of_w0_ne_zero
      (show exNonCollinearW 0 ≠ 0 by change (1 : ℝ) ≠ 0; exact one_ne_zero) hx_pos]

/-- Example `\label{ExImproperScalarization}` (failure of proper-scalarization recovery): the
intersection of the supporting halfspaces at $x = 0$ over all $w \in C^+$ whose scalarization
$\varphi^\triup_{f, w}$ is proper equals $H^+(v)$, which strictly contains $f(0) = C$. -/
theorem exSetValuedFn_properScalarizations_recover_halfspace :
    {z : EuclideanSpace ℝ (Fin 2) |
      ∀ w ∈ dualConeSet exConeC,
        (∀ x : ℝ, upperScalarization exConeC exSetValuedFn w x ≠ ⊥) →
        upperScalarization exConeC exSetValuedFn w 0 ≤ ((inner ℝ w z : ℝ) : EReal)} =
      exHalfspaceHPlus ∧ exConeC ⊂ exHalfspaceHPlus := by
  refine ⟨?_, ⟨exConeC_subset_exHalfspaceHPlus, fun hsub ↦ ?_⟩⟩
  · ext z
    simp only [Set.mem_ofPred_eq]
    refine ⟨fun hz ↦ ?_, fun hz w hw hprop ↦ ?_⟩
    · have hv_dual : exVecV ∈ dualConeSet exConeC := by
        rw [mem_dualConeSet_exConeC_iff, exVecV_one]; exact zero_le_one
      have hle := hz exVecV hv_dual
        ((exSetValuedFn_upperScalarization_proper_iff hv_dual).2 exVecV_zero).1
      rw [upperScalarization_exSetValuedFn_zero hv_dual] at hle; exact EReal.coe_le_coe_iff.1 hle
    · have hw0 : w 0 = 0 := (exSetValuedFn_upperScalarization_proper_iff hw).1
        ⟨hprop, ⟨0, by rw [upperScalarization_exSetValuedFn_zero hw]; exact EReal.coe_ne_top 0⟩⟩
      rw [upperScalarization_exSetValuedFn_zero hw]
      refine EReal.coe_nonneg.2 ?_
      rw [inner_euclidean2, hw0, zero_mul, zero_add]
      exact mul_nonneg (mem_dualConeSet_exConeC_iff.1 hw) (mem_exHalfspaceHPlus_iff.1 hz)
  · have hp0 := (mem_exConeC_iff.1 (hsub (show WithLp.toLp 2 ![1, 0] ∈ exHalfspaceHPlus by
        rw [mem_exHalfspaceHPlus_iff]; change (0 : ℝ) ≤ 0; exact le_rfl))).1
    change (1 : ℝ) = 0 at hp0; norm_num at hp0

end SetValuedConvexity

end

end Papers.arxiv_2601_02229

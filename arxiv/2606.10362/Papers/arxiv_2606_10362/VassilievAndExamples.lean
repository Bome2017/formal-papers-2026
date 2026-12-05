/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haocong Chen, Jiacheng An, Fengling Li,
   "Coloring-allowed Invariants and the 4-phases Functions of Knotoids", arXiv:2606.10362 (v1),
   https://arxiv.org/abs/2606.10362. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_10362.FourPhasesInvariance
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Vassiliev Order-1 Property of `B_D(x, v)` and Computations for Examples 3.5, 4.1, and 4.2

This module formalizes **Theorem 4.4** and **Examples 3.5, 4.1, and 4.2** of Chen–An–Li
(`arXiv:2606.10362v1`):

1. **Theorem 4.4(1)** (`fourPhaseB_twoSingular_eq_zero`): for every 2-singular knotoid diagram
   `D : TwoSingularDiagram n`, `vassilievOrder2Diff fourPhaseB D = 0`.
2. **Theorem 4.4(2)** (`fourPhaseB_singularD0_ne_zero`): on the 1-singular planar diagram resolving
   to `singularD0Pos` (Reidemeister-II equivalent to the empty knotoid, so `fourPhaseB = 0`) and
   `singularD0Neg` (Table 3, where `fourPhaseB = x⁻¹ - x`), the first Vassiliev difference is
   nonzero, so `fourPhaseB` is a Vassiliev invariant of order 1.
3. **Examples 3.5 and 4.1 (`exampleFig13`)**: planarity (`IsPlanarKnotoid`), all entries of Table 1
   and Table 2 (`u`, `d`, `d₁`, `d₂`, `d₃`, `i`, `g_c^1`, `g_c^2`, `g_c^3`, `g_c`, `h_c`,
   `\widetilde{g}_c`, `\widetilde{h}_c`), and exact formulas for `polyF`, `polyG`, `polyH`, `polyM`,
   `fourPhaseB`, `fourPhaseC`, `fourPhaseTildeB`, and `fourPhaseTildeC`.
4. **Example 4.2 and chirality**: diagram-level non-vanishing of `fourPhaseTildeC exampleFig13`
   and asymmetry of `fourPhaseTildeB exampleFig13`, plus faithful chirality
   (`¬ IsAmphicheiral exampleFig13`) via `fourPhaseB_verticalMirror`.
5. **Non-vacuity** (`vassilievAndExamples_nonvacuous`).
-/

public section

namespace Papers.arxiv_2606_10362

open scoped BigOperators
open TauCeti TauCeti.BasedOrientedGaussCode KnotTheory.GaussCode

variable {n : ℕ}

/-! ### Part 1: Theorem 4.4 — `fourPhaseB` is a Vassiliev Invariant of Order 1 -/

section Vassiliev

/-- A 1-singular knotoid diagram encoded by its positive resolution `base` (`D⁺`) and the
distinguished singularized crossing `c₁`. -/
@[ext]
structure OneSingularDiagram (n : ℕ) where
  /-- Positive resolution `D⁺`. -/
  base : BasedOrientedGaussCode n
  /-- Singularized crossing `c₁`. -/
  c₁ : Fin n

/-- Positive resolution `D⁺` of a 1-singular diagram. -/
@[expose] def OneSingularDiagram.resolvePos (D : OneSingularDiagram n) :
    BasedOrientedGaussCode n := D.base

theorem OneSingularDiagram.resolvePos_def (D : OneSingularDiagram n) :
    D.resolvePos = D.base := rfl

/-- Negative resolution `D⁻` of a 1-singular diagram, obtained by flipping `c₁`. -/
@[expose] def OneSingularDiagram.resolveNeg (D : OneSingularDiagram n) :
    BasedOrientedGaussCode n := D.base.flipCrossing D.c₁

theorem OneSingularDiagram.resolveNeg_def (D : OneSingularDiagram n) :
    D.resolveNeg = D.base.flipCrossing D.c₁ := rfl

/-- A 2-singular knotoid diagram encoded by its `(+, +)` resolution `base` (`D⁺⁺`) and two
distinct singularized crossings `c₁ ≠ c₂`. -/
@[ext]
structure TwoSingularDiagram (n : ℕ) where
  /-- `(+, +)` resolution `D⁺⁺`. -/
  base : BasedOrientedGaussCode n
  /-- First singularized crossing `c₁`. -/
  c₁ : Fin n
  /-- Second singularized crossing `c₂`. -/
  c₂ : Fin n
  /-- The two singularized crossings are distinct. -/
  hne : c₁ ≠ c₂

/-- Resolution `D⁺⁺`. -/
@[expose] def TwoSingularDiagram.pp (D : TwoSingularDiagram n) : BasedOrientedGaussCode n :=
  D.base

theorem TwoSingularDiagram.pp_def (D : TwoSingularDiagram n) : D.pp = D.base := rfl

/-- Resolution `D⁻⁺`. -/
@[expose] def TwoSingularDiagram.mp (D : TwoSingularDiagram n) : BasedOrientedGaussCode n :=
  D.base.flipCrossing D.c₁

theorem TwoSingularDiagram.mp_def (D : TwoSingularDiagram n) :
    D.mp = D.base.flipCrossing D.c₁ := rfl

/-- Resolution `D⁺⁻`. -/
@[expose] def TwoSingularDiagram.pm (D : TwoSingularDiagram n) : BasedOrientedGaussCode n :=
  D.base.flipCrossing D.c₂

theorem TwoSingularDiagram.pm_def (D : TwoSingularDiagram n) :
    D.pm = D.base.flipCrossing D.c₂ := rfl

/-- Resolution `D⁻⁻`. -/
@[expose] def TwoSingularDiagram.mm (D : TwoSingularDiagram n) : BasedOrientedGaussCode n :=
  (D.base.flipCrossing D.c₁).flipCrossing D.c₂

theorem TwoSingularDiagram.mm_def (D : TwoSingularDiagram n) :
    D.mm = (D.base.flipCrossing D.c₁).flipCrossing D.c₂ := rfl

/-- First-order Vassiliev skein difference `inv D⁺ - inv D⁻`. -/
@[expose] noncomputable def vassilievOrder1Diff {M : Type*} [AddCommGroup M]
    (inv : ∀ {n : ℕ}, BasedOrientedGaussCode n → M) {n : ℕ}
    (D : OneSingularDiagram n) : M :=
  inv D.resolvePos - inv D.resolveNeg

theorem vassilievOrder1Diff_def {M : Type*} [AddCommGroup M]
    (inv : ∀ {n : ℕ}, BasedOrientedGaussCode n → M) {n : ℕ} (D : OneSingularDiagram n) :
    vassilievOrder1Diff inv D = inv D.resolvePos - inv D.resolveNeg := rfl

/-- Second-order Vassiliev skein difference `inv D⁺⁺ - inv D⁻⁺ - inv D⁺⁻ + inv D⁻⁻`. -/
@[expose] noncomputable def vassilievOrder2Diff {M : Type*} [AddCommGroup M]
    (inv : ∀ {n : ℕ}, BasedOrientedGaussCode n → M) {n : ℕ}
    (D : TwoSingularDiagram n) : M :=
  inv D.pp - inv D.mp - inv D.pm + inv D.mm

theorem vassilievOrder2Diff_def {M : Type*} [AddCommGroup M]
    (inv : ∀ {n : ℕ}, BasedOrientedGaussCode n → M) {n : ℕ} (D : TwoSingularDiagram n) :
    vassilievOrder2Diff inv D = inv D.pp - inv D.mp - inv D.pm + inv D.mm := rfl

private theorem over_eq_of_visit_of_overVisit {A B : BasedOrientedGaussCode n}
    (hv : A.visit = B.visit) (ho : ∀ c, A.overVisit c = B.overVisit c) : A.over = B.over := by
  funext i; rw [Bool.eq_iff_iff]
  have hA : A.over i = true ↔ i = A.overVisit (A.visit i) := by
    rw [eq_overVisit_iff]; exact ⟨fun h => ⟨rfl, h⟩, fun h => h.2⟩
  have hB : B.over i = true ↔ i = B.overVisit (B.visit i) := by
    rw [eq_overVisit_iff]; exact ⟨fun h => ⟨rfl, h⟩, fun h => h.2⟩
  rw [hA, hB, hv, ho]

private theorem flipCrossing_comm (G : BasedOrientedGaussCode n) (c₁ c₂ : Fin n) :
    (G.flipCrossing c₁).flipCrossing c₂ = (G.flipCrossing c₂).flipCrossing c₁ := by
  by_cases h12 : c₁ = c₂
  · subst h12; rfl
  have hv : ((G.flipCrossing c₁).flipCrossing c₂).visit =
      ((G.flipCrossing c₂).flipCrossing c₁).visit := by simp only [visit_flipCrossing]
  refine BasedOrientedGaussCode.ext hv (over_eq_of_visit_of_overVisit hv fun c => ?_) ?_
  · simp only [overVisit_flipCrossing, underVisit_flipCrossing]
    split_ifs with h1 h2 h3 <;> simp_all
  · funext c; simp only [sign_flipCrossing]
    split_ifs with h1 h2 h3 <;> simp_all

private noncomputable def bTerm (G : BasedOrientedGaussCode n) (c : Fin n) :
    AddMonoidAlgebra ℤ PhaseValue :=
  coloringNumber G c • AddMonoidAlgebra.single (ofPhaseRing (G.gIndex c)) (1 : ℤ)

private theorem bTerm_flipCrossing_ne (G : BasedOrientedGaussCode n) {c₀ c : Fin n} (hc : c ≠ c₀) :
    bTerm (G.flipCrossing c₀) c = bTerm G c := by
  simp only [bTerm, coloringNumber_flipCrossing, G.gIndex_flipCrossing_ne hc,
    ofPhaseRing_phaseRingCast]

/-- **Theorem 4.4(1)**: for every 2-singular knotoid diagram `D`, the second Vassiliev difference
of `fourPhaseB` vanishes identically. -/
theorem fourPhaseB_twoSingular_eq_zero {n : ℕ} (D : TwoSingularDiagram n) :
    vassilievOrder2Diff fourPhaseB D = 0 := by
  rw [vassilievOrder2Diff_def, fourPhaseB_eq_sum, fourPhaseB_eq_sum, fourPhaseB_eq_sum,
    fourPhaseB_eq_sum]
  change (∑ c : Fin n, bTerm D.pp c) - (∑ c : Fin n, bTerm D.mp c) -
      (∑ c : Fin n, bTerm D.pm c) + (∑ c : Fin n, bTerm D.mm c) = 0
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun c _ => ?_
  by_cases h1 : c = D.c₁
  · have h2 : c ≠ D.c₂ := h1 ▸ D.hne
    have hpm : bTerm D.pm c = bTerm D.pp c := bTerm_flipCrossing_ne D.base h2
    have hmm : bTerm D.mm c = bTerm D.mp c := bTerm_flipCrossing_ne D.mp h2
    rw [hpm, hmm]; abel
  · have hmp : bTerm D.mp c = bTerm D.pp c := bTerm_flipCrossing_ne D.base h1
    have hmm : bTerm D.mm c = bTerm D.pm c := by
      rw [TwoSingularDiagram.mm_def, flipCrossing_comm]; exact bTerm_flipCrossing_ne D.pm h1
    rw [hmp, hmm]; abel

/-! #### Theorem 4.4(2): Explicit 1-Singular Witness `(singularD0Pos, singularD0Neg)` -/

private def singularD0PartnerFun : Fin 4 → Fin 4 := ![2, 3, 0, 1]

/-- Positive resolution `D₀(c⁺)` from Figure 22 / Table 3 (`n = 2`). -/
def singularD0Pos : BasedOrientedGaussCode 2 where
  visit := ![1, 0, 1, 0]
  over := ![false, false, true, true]
  sign := ![-1, 1]
  partner := ⟨⟨singularD0PartnerFun, singularD0PartnerFun,
    fun i => by revert i; decide, fun i => by revert i; decide⟩,
    isPerfectMatching_iff.mpr ⟨fun i => by revert i; decide, by decide⟩⟩
  visit_eq_iff := by decide
  over_partner := by decide

/-- Negative resolution `D₀(c⁻)` from Figure 22 / Table 3 (`n = 2`), obtained from `D₀(c⁺)` by
flipping crossing `1`. -/
@[expose] def singularD0Neg : BasedOrientedGaussCode 2 := singularD0Pos.flipCrossing 1

theorem singularD0Neg_def : singularD0Neg = singularD0Pos.flipCrossing 1 := rfl

private def singularD0NegCode : BasedOrientedGaussCode 2 where
  visit := ![1, 0, 1, 0]
  over := ![true, false, false, true]
  sign := ![-1, -1]
  partner := ⟨⟨singularD0PartnerFun, singularD0PartnerFun,
    fun i => by revert i; decide, fun i => by revert i; decide⟩,
    isPerfectMatching_iff.mpr ⟨fun i => by revert i; decide, by decide⟩⟩
  visit_eq_iff := by decide
  over_partner := by decide

private theorem singularD0Neg_eq_code : singularD0Neg = singularD0NegCode := by
  have hv : singularD0Neg.visit = singularD0NegCode.visit := by
    rw [singularD0Neg_def, visit_flipCrossing]; rfl
  refine BasedOrientedGaussCode.ext hv (over_eq_of_visit_of_overVisit hv fun c => ?_) ?_
  · rw [singularD0Neg_def, overVisit_flipCrossing]
    fin_cases c
    · simp only [Fin.isValue, Fin.zero_eta, Fin.reduceEq, ↓reduceIte]
      rw [overVisit_eq_of_visit_of_over (D := singularD0Pos) (i := 3) (c := 0) (by decide)
        (by decide), overVisit_eq_of_visit_of_over (D := singularD0NegCode) (i := 3) (c := 0)
        (by decide) (by decide)]
    · simp only [Fin.isValue, Fin.mk_one, ↓reduceIte]
      rw [underVisit_eq_of_visit_of_not_over (D := singularD0Pos) (i := 0) (c := 1) (by decide)
        (by decide), overVisit_eq_of_visit_of_over (D := singularD0NegCode) (i := 0) (c := 1)
        (by decide) (by decide)]
  · funext c; rw [singularD0Neg_def, sign_flipCrossing]; fin_cases c <;> decide

private theorem isPlanarKnotoid_of_cycles_le {n : ℕ} (M : ℕ) (hn : 0 < n)
    (D : BasedOrientedGaussCode n) (rep : Fin (n + 1) → Fin (4 * n) ⊕ Bool)
    (len : Fin (n + 1) → ℕ) (hlen : ∀ i, 0 < len i) (hle : ∀ i, len i ≤ M)
    (hper : ∀ i : Fin (n + 1), (fastFacePermFun hn D)^[len i] (rep i) = rep i)
    (hdisj : ∀ i j : Fin (n + 1), ∀ k : Fin M, k.val < len j →
      (fastFacePermFun hn D)^[k.val] (rep j) = rep i → i = j)
    (hcov1 : ∀ u : Fin (4 * n), ∃ i : Fin (n + 1), ∃ k : Fin M,
      k.val < len i ∧ (fastFacePermFun hn D)^[k.val] (rep i) = .inl u)
    (hcov2 : ∀ b : Bool, ∃ i : Fin (n + 1), ∃ k : Fin M,
      k.val < len i ∧ (fastFacePermFun hn D)^[k.val] (rep i) = .inr b) :
    IsPlanarKnotoid D := by
  refine isPlanarKnotoid_of_fastCycles hn D rep len hlen hper
    (fun i j k hk h => hdisj i j ⟨k, lt_of_lt_of_le hk (hle j)⟩ hk h) ?_
  rintro (u | b)
  · obtain ⟨i, k, hk, h⟩ := hcov1 u; exact ⟨i, k.val, hk, h⟩
  · obtain ⟨i, k, hk, h⟩ := hcov2 b; exact ⟨i, k.val, hk, h⟩

private def singularD0Rep : Fin 3 → Fin 8 ⊕ Bool := ![.inl 0, .inl 1, .inl 2]
private def singularD0Len : Fin 3 → ℕ := ![4, 4, 2]

/-- `singularD0Pos` is a planar knotoid diagram (`knotoidFaceCount = 3`). -/
theorem isPlanarKnotoid_singularD0Pos : IsPlanarKnotoid singularD0Pos :=
  isPlanarKnotoid_of_cycles_le 4 (by decide) singularD0Pos singularD0Rep singularD0Len
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- `singularD0Neg` is a planar knotoid diagram (`knotoidFaceCount = 3`). -/
theorem isPlanarKnotoid_singularD0Neg : IsPlanarKnotoid singularD0Neg := by
  rw [singularD0Neg_eq_code]
  exact isPlanarKnotoid_of_cycles_le 4 (by decide) singularD0NegCode singularD0Rep singularD0Len
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Explicit `Ω₂a` witness from the empty knotoid to `singularD0Pos`. -/
def omega2aWitness_empty_singularD0Pos :
    Omega2aWitness BasedOrientedGaussCode.empty singularD0Pos where
  crossEmb := ⟨Fin.elim0, fun a => Fin.elim0 a⟩
  visitEmb := ⟨⟨Fin.elim0, fun a => Fin.elim0 a⟩, fun {a} => Fin.elim0 a⟩
  c₁ := 1
  c₂ := 0
  c₁_ne_c₂ := by decide
  c₁_notMem := by rintro ⟨a, _⟩; exact Fin.elim0 a
  c₂_notMem := by rintro ⟨a, _⟩; exact Fin.elim0 a
  sign_c₂ := by decide
  p := 2
  q := 0
  hp := by decide
  hq := by decide
  disjoint_pq := by decide
  visit_p := by decide
  visit_p1 := by decide
  over_p := by decide
  over_p1 := by decide
  visit_q := by decide
  visit_q1 := by decide
  over_q := by decide
  over_q1 := by decide
  visit_emb := fun i => Fin.elim0 i
  over_emb := fun i => Fin.elim0 i
  sign_emb := fun c => Fin.elim0 c

/-- `singularD0Pos` is obtained from the empty knotoid by one `Ω₂a` move. -/
theorem omega2aStep_empty_singularD0Pos :
    Omega2aStep BasedOrientedGaussCode.empty singularD0Pos :=
  ⟨omega2aWitness_empty_singularD0Pos⟩

/-- `singularD0Pos` is Reidemeister-equivalent to the empty knotoid. -/
theorem reidemeisterEquiv_empty_singularD0Pos :
    ReidemeisterEquiv BasedOrientedGaussCode.empty singularD0Pos :=
  Relation.EqvGen.rel _ _
    (PlanarReidemeisterStep.omega2a isPlanarKnotoid_empty isPlanarKnotoid_singularD0Pos
      omega2aStep_empty_singularD0Pos)

/-- `fourPhaseB` vanishes on `singularD0Pos`. -/
theorem fourPhaseB_singularD0Pos : fourPhaseB singularD0Pos = 0 := by
  rw [← fourPhaseB_eq_of_reidemeisterEquiv reidemeisterEquiv_empty_singularD0Pos,
    fourPhaseB_eq_sum]
  simp

private def finSum {α : Type*} [Add α] [Zero α] : ∀ (k : ℕ), (Fin k → α) → α
  | 0, _ => 0
  | k + 1, f => finSum k (fun i => f i.castSucc) + f (Fin.last k)

private theorem sum_eq_finSum {α : Type*} [AddCommMonoid α] (k : ℕ) (f : Fin k → α) :
    ∑ i : Fin k, f i = finSum k f := by
  induction k with
  | zero => simp [finSum]
  | succ k ih => rw [Fin.sum_univ_castSucc, ih]; rfl

private def cIsLeadLeft (ov uv : Fin n → Fin (2 * n)) (c : Fin n) : Bool := decide (ov c < uv c)
private def cPtsInLead (ov uv : Fin n → Fin (2 * n)) (c e : Fin n) : Bool :=
  decide ((min (ov c) (uv c) < ov e ∧ ov e < max (ov c) (uv c)) ∧
    (uv e < min (ov c) (uv c) ∨ max (ov c) (uv c) < uv e))
private def cPtsOutLead (ov uv : Fin n → Fin (2 * n)) (c e : Fin n) : Bool :=
  decide ((ov e < min (ov c) (uv c) ∨ max (ov c) (uv c) < ov e) ∧
    (min (ov c) (uv c) < uv e ∧ uv e < max (ov c) (uv c)))
private def cPtsRight (ov uv : Fin n → Fin (2 * n)) (c e : Fin n) : Bool :=
  if cIsLeadLeft ov uv c then cPtsOutLead ov uv c e else cPtsInLead ov uv c e
private def cPtsLeft (ov uv : Fin n → Fin (2 * n)) (c e : Fin n) : Bool :=
  if cIsLeadLeft ov uv c then cPtsInLead ov uv c e else cPtsOutLead ov uv c e
private def cDegree (ov uv : Fin n → Fin (2 * n)) (sgn : Fin n → ℤˣ) (c : Fin n) : ℤ :=
  finSum n fun e => ((if cPtsRight ov uv c e then ((sgn e : ℤˣ) : ℤ) else 0) -
    if cPtsLeft ov uv c e then ((sgn e : ℤˣ) : ℤ) else 0)
private def cIdx (ov uv : Fin n → Fin (2 * n)) (sgn : Fin n → ℤˣ) (c : Fin n) : ℤ :=
  finSum n fun e => ((if cPtsOutLead ov uv c e then ((sgn e : ℤˣ) : ℤ) else 0) -
    if cPtsInLead ov uv c e then ((sgn e : ℤˣ) : ℤ) else 0)
private def cColNum (ov uv : Fin n → Fin (2 * n)) (sgn : Fin n → ℤˣ) (c : Fin n) : ℤ :=
  cDegree ov uv sgn c * (sgn c : ℤ)
private def cNthDegree (ov uv : Fin n → Fin (2 * n)) (sgn : Fin n → ℤˣ) (k : ℕ)
    (c : Fin n) : ℤ :=
  finSum n fun e =>
    ((if cPtsRight ov uv c e ∧ Int.gcd (cDegree ov uv sgn c) (cDegree ov uv sgn e) = k then
      ((sgn e : ℤˣ) : ℤ) else 0) -
     if cPtsLeft ov uv c e ∧ Int.gcd (cDegree ov uv sgn c) (cDegree ov uv sgn e) = k then
      ((sgn e : ℤˣ) : ℤ) else 0)

private theorem pointsIntoLead_iff_c {D : BasedOrientedGaussCode n} {ov uv : Fin n → Fin (2 * n)}
    (hov : ∀ c, D.overVisit c = ov c) (huv : ∀ c, D.underVisit c = uv c) (c e : Fin n) :
    D.pointsIntoLead c e ↔ cPtsInLead ov uv c e = true := by
  simp [pointsIntoLead_def, inInterior_def, inExterior_def, firstVisit_def, secondVisit_def,
    cPtsInLead, hov, huv]
private theorem pointsOutOfLead_iff_c {D : BasedOrientedGaussCode n} {ov uv : Fin n → Fin (2 * n)}
    (hov : ∀ c, D.overVisit c = ov c) (huv : ∀ c, D.underVisit c = uv c) (c e : Fin n) :
    D.pointsOutOfLead c e ↔ cPtsOutLead ov uv c e = true := by
  simp [pointsOutOfLead_def, inInterior_def, inExterior_def, firstVisit_def, secondVisit_def,
    cPtsOutLead, hov, huv]
private theorem pointsRight_iff_c {D : BasedOrientedGaussCode n} {ov uv : Fin n → Fin (2 * n)}
    (hov : ∀ c, D.overVisit c = ov c) (huv : ∀ c, D.underVisit c = uv c) (c e : Fin n) :
    D.pointsRight c e ↔ cPtsRight ov uv c e = true := by
  have hl : D.isLeadLeft c = cIsLeadLeft ov uv c := by simp [isLeadLeft_def, cIsLeadLeft, hov, huv]
  simp only [pointsRight_def, cPtsRight, hl, pointsOutOfLead_iff_c hov huv,
    pointsIntoLead_iff_c hov huv]
  cases cIsLeadLeft ov uv c <;> simp
private theorem pointsLeft_iff_c {D : BasedOrientedGaussCode n} {ov uv : Fin n → Fin (2 * n)}
    (hov : ∀ c, D.overVisit c = ov c) (huv : ∀ c, D.underVisit c = uv c) (c e : Fin n) :
    D.pointsLeft c e ↔ cPtsLeft ov uv c e = true := by
  have hl : D.isLeadLeft c = cIsLeadLeft ov uv c := by simp [isLeadLeft_def, cIsLeadLeft, hov, huv]
  simp only [pointsLeft_def, cPtsLeft, hl, pointsOutOfLead_iff_c hov huv,
    pointsIntoLead_iff_c hov huv]
  cases cIsLeadLeft ov uv c <;> simp
private theorem degree_eq_c {D : BasedOrientedGaussCode n} {ov uv : Fin n → Fin (2 * n)}
    (hov : ∀ c, D.overVisit c = ov c) (huv : ∀ c, D.underVisit c = uv c) (c : Fin n) :
    D.degree c = cDegree ov uv D.sign c := by
  rw [D.degree_eq_sum_sign, rightFinset_def, leftFinset_def, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_sub_distrib, sum_eq_finSum, cDegree]
  congr 1; funext e; simp [pointsRight_iff_c hov huv, pointsLeft_iff_c hov huv]
private theorem intersectionIndex_eq_c {D : BasedOrientedGaussCode n}
    {ov uv : Fin n → Fin (2 * n)} (hov : ∀ c, D.overVisit c = ov c)
    (huv : ∀ c, D.underVisit c = uv c) (c : Fin n) :
    D.intersectionIndex c = cIdx ov uv D.sign c := by
  rw [D.intersectionIndex_def, leadOutFinset_def, leadInFinset_def, Finset.sum_filter,
    Finset.sum_filter, ← Finset.sum_sub_distrib, sum_eq_finSum, cIdx]
  congr 1; funext e; simp [pointsOutOfLead_iff_c hov huv, pointsIntoLead_iff_c hov huv]
private theorem coloringNumber_eq_c {D : BasedOrientedGaussCode n} {ov uv : Fin n → Fin (2 * n)}
    (hov : ∀ c, D.overVisit c = ov c) (huv : ∀ c, D.underVisit c = uv c) (c : Fin n) :
    coloringNumber D c = cColNum ov uv D.sign c := by
  rw [coloringNumber_eq_degree_mul_sign, degree_eq_c hov huv, cColNum]
private theorem nthDegree_eq_c {D : BasedOrientedGaussCode n} {ov uv : Fin n → Fin (2 * n)}
    (hov : ∀ c, D.overVisit c = ov c) (huv : ∀ c, D.underVisit c = uv c) (k : ℕ) (c : Fin n) :
    D.nthDegree k c = cNthDegree ov uv D.sign k c := by
  rw [D.nthDegree_def, nthRightFinset_def, nthLeftFinset_def, Finset.sum_filter,
    Finset.sum_filter, ← Finset.sum_sub_distrib, sum_eq_finSum, cNthDegree]
  congr 1; funext e; simp [pointsRight_iff_c hov huv, pointsLeft_iff_c hov huv, degree_eq_c hov huv]

private def sD0NegOv : Fin 2 → Fin 4 := ![3, 0]
private def sD0NegUv : Fin 2 → Fin 4 := ![1, 2]

private theorem sD0Neg_ov (c : Fin 2) : singularD0Neg.overVisit c = sD0NegOv c := by
  rw [singularD0Neg_eq_code]
  exact overVisit_eq_of_visit_of_over (by revert c; decide) (by revert c; decide)
private theorem sD0Neg_uv (c : Fin 2) : singularD0Neg.underVisit c = sD0NegUv c := by
  rw [singularD0Neg_eq_code]
  exact underVisit_eq_of_visit_of_not_over (by revert c; decide) (by revert c; decide)
private theorem phaseVar_zmod_one (k : ℤ) : (phaseVar k : PhaseRing 1) = 1 :=
  phaseVar_eq_one_of_dvd (one_dvd k)

/-- Table 3 crossing coloring numbers `u(c)` on `singularD0Neg`: `u(0) = -1`, `u(1) = 1`. -/
theorem coloringNumber_singularD0Neg :
    coloringNumber singularD0Neg 0 = -1 ∧ coloringNumber singularD0Neg 1 = 1 := by
  simp_rw [coloringNumber_eq_c sD0Neg_ov sD0Neg_uv, singularD0Neg_eq_code]; decide

/-- Table 3 chord degrees `d(c)` on `singularD0Neg`: `d(0) = 1`, `d(1) = -1`. -/
theorem degree_singularD0Neg :
    singularD0Neg.degree 0 = 1 ∧ singularD0Neg.degree 1 = -1 := by
  simp_rw [degree_eq_c sD0Neg_ov sD0Neg_uv, singularD0Neg_eq_code]; decide

/-- Table 3 chord index functions on `singularD0Neg`: `g_0(v) = 1` and `g_1(v) = -1`. -/
theorem ofPhaseRing_gIndex_singularD0Neg :
    ofPhaseRing (singularD0Neg.gIndex 0) = ofInt 1 ∧
      ofPhaseRing (singularD0Neg.gIndex 1) = ofInt (-1) := by
  have hd := degree_singularD0Neg
  have hpr0 : ¬ singularD0Neg.pointsRight 0 1 ∧ singularD0Neg.pointsLeft 0 1 := by
    rw [pointsRight_iff_c sD0Neg_ov sD0Neg_uv, pointsLeft_iff_c sD0Neg_ov sD0Neg_uv]; decide
  have hpr1 : singularD0Neg.pointsRight 1 0 ∧ ¬ singularD0Neg.pointsLeft 1 0 := by
    rw [pointsRight_iff_c sD0Neg_ov sD0Neg_uv, pointsLeft_iff_c sD0Neg_ov sD0Neg_uv]; decide
  have hs0 : singularD0Neg.sign 0 = -1 := by rw [singularD0Neg_eq_code]; decide
  have hs1 : singularD0Neg.sign 1 = -1 := by rw [singularD0Neg_eq_code]; decide
  constructor
  · have hnat : (singularD0Neg.degree 0).natAbs = 1 := by rw [hd.1]; rfl
    rw [← ofPhaseRing_phaseRingCast hnat, gIndex_def, rightFinset_def, leftFinset_def,
      Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [not_pointsRight_self, not_pointsLeft_self, hpr0.1, hpr0.2, ↓reduceIte,
      add_zero, zero_sub, hs1, Units.val_neg, Units.val_one, map_neg, map_add, map_zero,
      phaseRingCast_phaseVar, phaseVar_zmod_one, neg_one_zsmul]
    rw [zero_add, neg_neg, ← map_one (algebraMap ℤ (PhaseRing 1)), ofPhaseRing_algebraMap]
  · have hnat : (singularD0Neg.degree 1).natAbs = 1 := by rw [hd.2]; rfl
    rw [← ofPhaseRing_phaseRingCast hnat, gIndex_def, rightFinset_def, leftFinset_def,
      Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [not_pointsRight_self, not_pointsLeft_self, hpr1.1, hpr1.2, ↓reduceIte,
      add_zero, sub_zero, hs0, Units.val_neg, Units.val_one, neg_one_zsmul]
    rw [map_neg, phaseRingCast_phaseVar, phaseVar_zmod_one,
      ← map_one (algebraMap ℤ (PhaseRing 1)), ← map_neg (algebraMap ℤ (PhaseRing 1)),
      ofPhaseRing_algebraMap]

/-- Exact Table 3 formula: `B_{D₀(c⁻)}(x, v) = x⁻¹ - x`. -/
theorem fourPhaseB_singularD0Neg :
    fourPhaseB singularD0Neg =
      AddMonoidAlgebra.single (ofInt (-1)) (1 : ℤ) -
        AddMonoidAlgebra.single (ofInt 1) (1 : ℤ) := by
  rw [fourPhaseB_eq_sum, Fin.sum_univ_two, coloringNumber_singularD0Neg.1,
    coloringNumber_singularD0Neg.2, ofPhaseRing_gIndex_singularD0Neg.1,
    ofPhaseRing_gIndex_singularD0Neg.2]
  simp [sub_eq_add_neg, add_comm]

/-- **Theorem 4.4(2)**: `fourPhaseB` has a non-vanishing first-order Vassiliev difference on the
1-singular planar diagram resolving to `(singularD0Pos, singularD0Neg)`. -/
theorem fourPhaseB_singularD0_ne_zero :
    vassilievOrder1Diff fourPhaseB ⟨singularD0Pos, 1⟩ ≠ 0 := by
  intro h
  rw [vassilievOrder1Diff_def, OneSingularDiagram.resolvePos_def, OneSingularDiagram.resolveNeg_def,
    ← singularD0Neg_def, fourPhaseB_singularD0Pos, fourPhaseB_singularD0Neg, zero_sub] at h
  have hc := congrArg (fun p : AddMonoidAlgebra ℤ PhaseValue => p.coeff (ofInt (-1))) h
  have hne : (ofInt 1 : PhaseValue) ≠ ofInt (-1) := fun heq => by
    have := ofInt_injective heq; omega
  simp [AddMonoidAlgebra.coeff_single, hne] at hc

end Vassiliev

/-! ### Part 2: Examples 3.5, 4.1, and 4.2 (`exampleFig13`, Tables 1 and 2) -/

section Examples

private def exampleFig13PartnerFun : Fin 12 → Fin 12 :=
  ![8, 6, 4, 11, 2, 10, 1, 9, 0, 7, 5, 3]

/-- The 6-crossing planar knotoid diagram from Figure 13 / Examples 3.5, 4.1, and 4.2
(with 0-indexed crossings `0, 1, 2, 3, 4, 5` corresponding to `c₄, c₅, c₆, c₁, c₂, c₃` of
Figure 13, so traversal from the leg encounters `c₁, c₂, c₃, c₄, c₃, c₅, c₂, c₆, c₁, c₆, c₅,
  c₄`). -/
def exampleFig13 : BasedOrientedGaussCode 6 where
  visit := ![3, 4, 5, 0, 5, 1, 4, 2, 3, 2, 1, 0]
  over := ![false, true, false, true, true, false, false, false, true, true, true, false]
  sign := ![-1, 1, 1, -1, 1, -1]
  partner := ⟨⟨exampleFig13PartnerFun, exampleFig13PartnerFun,
    fun i => by revert i; decide, fun i => by revert i; decide⟩,
    isPerfectMatching_iff.mpr ⟨fun i => by revert i; decide, by decide⟩⟩
  visit_eq_iff := by decide
  over_partner := by decide

private def fig13Rep : Fin 7 → Fin 24 ⊕ Bool :=
  ![.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]
private def fig13Len : Fin 7 → ℕ := ![4, 3, 4, 4, 4, 3, 4]

/-- `exampleFig13` is a planar knotoid diagram (`knotoidFaceCount = 7`). -/
theorem isPlanarKnotoid_exampleFig13 : IsPlanarKnotoid exampleFig13 :=
  isPlanarKnotoid_of_cycles_le 4 (by decide) exampleFig13 fig13Rep fig13Len
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private def fig13Ov : Fin 6 → Fin 12 := ![3, 10, 9, 8, 1, 4]
private def fig13Uv : Fin 6 → Fin 12 := ![11, 5, 7, 0, 6, 2]
private theorem fig13_ov (c : Fin 6) : exampleFig13.overVisit c = fig13Ov c :=
  overVisit_eq_of_visit_of_over (by revert c; decide) (by revert c; decide)
private theorem fig13_uv (c : Fin 6) : exampleFig13.underVisit c = fig13Uv c :=
  underVisit_eq_of_visit_of_not_over (by revert c; decide) (by revert c; decide)

/-- Table 1 coloring numbers `u(c)` for `exampleFig13` (`(c₄, c₅, c₆, c₁, c₂, c₃)`):
`[-3, -2, -1, 3, 2, 1]`. -/
theorem coloringNumber_exampleFig13 :
    (fun c => coloringNumber exampleFig13 c) = ![-3, -2, -1, 3, 2, 1] := by
  funext c; rw [coloringNumber_eq_c fig13_ov fig13_uv]; revert c; decide

private theorem fig13_u (c : Fin 6) :
    coloringNumber exampleFig13 c = (![-3, -2, -1, 3, 2, 1] : Fin 6 → ℤ) c :=
  congrFun coloringNumber_exampleFig13 c

/-- Table 1 chord degrees `d(c)` for `exampleFig13` (`(c₄, c₅, c₆, c₁, c₂, c₃)`):
`[3, -2, -1, -3, 2, -1]`. -/
theorem degree_exampleFig13 : exampleFig13.degree = ![3, -2, -1, -3, 2, -1] := by
  funext c; rw [degree_eq_c fig13_ov fig13_uv]; revert c; decide

/-- Table 1 intersection indices `i(c)` for `exampleFig13` (`(c₄, c₅, c₆, c₁, c₂, c₃)`):
`[3, 2, 1, 3, 2, 1]`. -/
theorem intersectionIndex_exampleFig13 : exampleFig13.intersectionIndex = ![3, 2, 1, 3, 2, 1] := by
  funext c; rw [intersectionIndex_eq_c fig13_ov fig13_uv]; revert c; decide

/-- Table 1 first-order degrees `d₁(c)` for `exampleFig13` (`(c₄, c₅, c₆, c₁, c₂, c₃)`):
`[2, -1, -1, -2, 1, -1]`. -/
theorem nthDegree_one_exampleFig13 : exampleFig13.nthDegree 1 = ![2, -1, -1, -2, 1, -1] := by
  funext c; rw [nthDegree_eq_c fig13_ov fig13_uv]; revert c; decide

/-- Table 1 second-order degrees `d₂(c)` for `exampleFig13` (`(c₄, c₅, c₆, c₁, c₂, c₃)`):
`[0, -1, 0, 0, 1, 0]`. -/
theorem nthDegree_two_exampleFig13 : exampleFig13.nthDegree 2 = ![0, -1, 0, 0, 1, 0] := by
  funext c; rw [nthDegree_eq_c fig13_ov fig13_uv]; revert c; decide

/-- Table 1 third-order degrees `d₃(c)` for `exampleFig13` (`(c₄, c₅, c₆, c₁, c₂, c₃)`):
`[1, 0, 0, -1, 0, 0]`. -/
theorem nthDegree_three_exampleFig13 : exampleFig13.nthDegree 3 = ![1, 0, 0, -1, 0, 0] := by
  funext c; rw [nthDegree_eq_c fig13_ov fig13_uv]; revert c; decide

private theorem fig13_nthDegree_zero (c : Fin 6) : exampleFig13.nthDegree 0 c = 0 := by
  rw [nthDegree_eq_c fig13_ov fig13_uv]; revert c; decide
private theorem fig13_pr (c e : Fin 6) :
    exampleFig13.pointsRight c e ↔ cPtsRight fig13Ov fig13Uv c e = true :=
  pointsRight_iff_c fig13_ov fig13_uv c e
private theorem fig13_pl (c e : Fin 6) :
    exampleFig13.pointsLeft c e ↔ cPtsLeft fig13Ov fig13Uv c e = true :=
  pointsLeft_iff_c fig13_ov fig13_uv c e
private theorem fig13_isLeadLeft (c : Fin 6) :
    exampleFig13.isLeadLeft c = cIsLeadLeft fig13Ov fig13Uv c := by
  simp [isLeadLeft_def, cIsLeadLeft, fig13_ov, fig13_uv]
private theorem fig13_gcd_lt_four (c e : Fin 6) :
    Int.gcd (exampleFig13.degree c) (exampleFig13.degree e) < 4 := by
  rw [degree_exampleFig13]; revert c e; decide
private theorem fig13_gcd_ne_zero (c e : Fin 6) :
    Int.gcd (exampleFig13.degree c) (exampleFig13.degree e) ≠ 0 := by
  rw [degree_exampleFig13]; revert c e; decide

private theorem fig13_nthDegree_ge_four {k : ℕ} (hk : 4 ≤ k) (c : Fin 6) :
    exampleFig13.nthDegree k c = 0 := by
  rw [nthDegree_def]
  have hre : exampleFig13.nthRightFinset k c = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro e he; rw [mem_nthRightFinset] at he
    have := fig13_gcd_lt_four c e; omega
  have hle : exampleFig13.nthLeftFinset k c = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro e he; rw [mem_nthLeftFinset] at he
    have := fig13_gcd_lt_four c e; omega
  rw [hre, hle]; simp

private theorem fig13_nthGIndex_zero (c : Fin 6) : exampleFig13.nthGIndex 0 c = 0 := by
  rw [nthGIndex_def]
  have hre : exampleFig13.nthRightFinset 0 c = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro e he; rw [mem_nthRightFinset] at he
    exact fig13_gcd_ne_zero c e he.2
  have hle : exampleFig13.nthLeftFinset 0 c = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro e he; rw [mem_nthLeftFinset] at he
    exact fig13_gcd_ne_zero c e he.2
  rw [hre, hle]; simp

private theorem fig13_nthGIndex_ge_four {k : ℕ} (hk : 4 ≤ k) (c : Fin 6) :
    exampleFig13.nthGIndex k c = 0 := by
  rw [nthGIndex_def]
  have hre : exampleFig13.nthRightFinset k c = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro e he; rw [mem_nthRightFinset] at he
    have := fig13_gcd_lt_four c e; omega
  have hle : exampleFig13.nthLeftFinset k c = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro e he; rw [mem_nthLeftFinset] at he
    have := fig13_gcd_lt_four c e; omega
  rw [hre, hle]; simp

private theorem phaseVar_mod3_neg2 : (phaseVar (-2) : PhaseRing 3) = phaseVar 1 :=
  phaseVar_add_mul_natAbs (d := 3) (-2) 1 ▸ rfl
private theorem phaseVar_mod3_neg1 : (phaseVar (-1) : PhaseRing 3) = phaseVar 2 :=
  phaseVar_add_mul_natAbs (d := 3) (-1) 1 ▸ rfl
private theorem phaseVar_mod2_neg1 : (phaseVar (-1) : PhaseRing 2) = phaseVar 1 :=
  phaseVar_add_mul_natAbs (d := 2) (-1) 1 ▸ rfl

private theorem zmod3_01 : (0 : ZMod 3) ≠ 1 := by decide
private theorem zmod3_21 : (2 : ZMod 3) ≠ 1 := by decide
private theorem zmod3_12 : (1 : ZMod 3) ≠ 2 := by decide
private theorem zmod3_02 : (0 : ZMod 3) ≠ 2 := by decide
private theorem zmod2_01 : (0 : ZMod 2) ≠ 1 := by decide

private theorem coeff_phaseRing3 (c₀ c₁ c₂ : ℤ) (a : ZMod 3) :
    (c₀ • (1 : PhaseRing 3) + c₁ • phaseVar 1 + c₂ • phaseVar 2).coeff a =
      if a = 0 then c₀ else if a = 1 then c₁ else c₂ := by
  rw [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_smul,
    AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.one_def,
    phaseVar_def, phaseVar_def, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
    AddMonoidAlgebra.coeff_single]
  rcases (by decide : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2) a with rfl | rfl | rfl <;>
    simp [zmod3_01.symm, zmod3_21.symm, zmod3_12.symm, zmod3_02.symm]

private theorem coeff_phaseRing2 (c₀ c₁ : ℤ) (a : ZMod 2) :
    (c₀ • (1 : PhaseRing 2) + c₁ • phaseVar 1).coeff a =
      if a = 0 then c₀ else c₁ := by
  rw [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_smul,
    AddMonoidAlgebra.one_def, phaseVar_def, AddMonoidAlgebra.coeff_single,
    AddMonoidAlgebra.coeff_single]
  rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) a with rfl | rfl <;>
    simp [zmod2_01.symm]

private def fig13Deg : Fin 6 → ℤ := ![3, -2, -1, -3, 2, -1]
private def fig13Idx : Fin 6 → ℤ := ![3, 2, 1, 3, 2, 1]

private def cPhaseCoeff (m : ℕ) (pR pL : Fin n → Bool) (sgn : Fin n → ℤˣ) (idx : Fin n → ℤ)
    (a : ZMod m) : ℤ :=
  finSum n fun e =>
    ((if pR e then (if (idx e : ZMod m) = a then ((sgn e : ℤˣ) : ℤ) else 0) else 0) -
      if pL e then (if (-idx e : ZMod m) = a then ((sgn e : ℤˣ) : ℤ) else 0) else 0)

private theorem coeff_phaseRingCast_sum_sub {m₁ m₂ : ℕ} (hm : m₁ = m₂)
    (pR pL : Fin n → Bool) (sgn : Fin n → ℤˣ) (idx : Fin n → ℤ) (a : ZMod m₂) :
    (phaseRingCast hm (m₁ := m₁) (m₂ := m₂)
      (∑ e ∈ Finset.univ.filter (fun e => pR e = true), ((sgn e : ℤˣ) : ℤ) • phaseVar (idx e) -
        ∑ e ∈ Finset.univ.filter (fun e => pL e = true),
          ((sgn e : ℤˣ) : ℤ) • phaseVar (-idx e))).coeff a =
      cPhaseCoeff m₂ pR pL sgn idx a := by
  subst hm
  rw [phaseRingCast_refl, RingEquiv.coe_refl, id_eq, Finset.sum_filter, Finset.sum_filter,
    AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_sum,
    Finsupp.sub_apply, Finsupp.coe_finsetSum, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finset.sum_apply, ← Finset.sum_sub_distrib, sum_eq_finSum, cPhaseCoeff]
  congr 1; funext e
  by_cases hR : pR e = true <;> by_cases hL : pL e = true <;>
    simp [hR, hL, phaseVar_def, AddMonoidAlgebra.coeff_single, Int.cast_neg, Finsupp.single_apply]

private theorem fig13_nat (c : Fin 6) :
    (exampleFig13.degree c).natAbs = (![3, 2, 1, 3, 2, 1] : Fin 6 → ℕ) c := by
  rw [degree_exampleFig13]; fin_cases c <;> rfl

private theorem phaseRingCast_eq_poly3 {m : ℕ} (hm : m = 3) (x : PhaseRing m)
    (pR pL : Fin 6 → Bool) (idx : Fin 6 → ℤ) (q : PhaseRing 3) (c₀ c₁ c₂ : ℤ)
    (hx : ∀ a : ZMod 3,
      (phaseRingCast hm x).coeff a = cPhaseCoeff 3 pR pL exampleFig13.sign idx a)
    (hq : q = c₀ • 1 + c₁ • phaseVar 1 + c₂ • phaseVar 2)
    (hc : ∀ a : ZMod 3,
      cPhaseCoeff 3 pR pL exampleFig13.sign idx a =
        if a = 0 then c₀ else if a = 1 then c₁ else c₂) :
    ofPhaseRing x = ofPhaseRing q := by
  rw [← ofPhaseRing_phaseRingCast hm]; congr 1; ext a
  rw [hx a, hc a, hq, coeff_phaseRing3]

private theorem phaseRingCast_eq_poly2 {m : ℕ} (hm : m = 2) (x : PhaseRing m)
    (pR pL : Fin 6 → Bool) (idx : Fin 6 → ℤ) (q : PhaseRing 2) (c₀ c₁ : ℤ)
    (hx : ∀ a : ZMod 2,
      (phaseRingCast hm x).coeff a = cPhaseCoeff 2 pR pL exampleFig13.sign idx a)
    (hq : q = c₀ • 1 + c₁ • phaseVar 1)
    (hc : ∀ a : ZMod 2,
      cPhaseCoeff 2 pR pL exampleFig13.sign idx a = if a = 0 then c₀ else c₁) :
    ofPhaseRing x = ofPhaseRing q := by
  rw [← ofPhaseRing_phaseRingCast hm]; congr 1; ext a
  rw [hx a, hc a, hq, coeff_phaseRing2]

private theorem phaseRingCast_eq_int {m₁ : ℕ} (m₂ : ℕ) (hm : m₁ = m₂) (x : PhaseRing m₁)
    (pR pL : Fin 6 → Bool) (idx : Fin 6 → ℤ) (r : ℤ)
    (hx : ∀ a : ZMod m₂,
      (phaseRingCast hm x).coeff a = cPhaseCoeff m₂ pR pL exampleFig13.sign idx a)
    (hc : ∀ a : ZMod m₂,
      cPhaseCoeff m₂ pR pL exampleFig13.sign idx a = if (0 : ZMod m₂) = a then r else 0) :
    ofPhaseRing x = ofInt r := by
  rw [← ofPhaseRing_phaseRingCast hm, ← ofPhaseRing_algebraMap m₂ r]; congr 1; ext a
  rw [hx a, hc a, AddMonoidAlgebra.coe_algebraMap, Function.comp_apply, Algebra.algebraMap_self,
    RingHom.id_apply, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

private theorem fig13_coeff_gIndex {m : ℕ} (c : Fin 6) (hm : (exampleFig13.degree c).natAbs = m)
    (a : ZMod m) :
    (phaseRingCast hm (exampleFig13.gIndex c)).coeff a =
      cPhaseCoeff m (cPtsRight fig13Ov fig13Uv c) (cPtsLeft fig13Ov fig13Uv c)
        exampleFig13.sign fig13Deg a := by
  rw [gIndex_def, rightFinset_def, leftFinset_def]
  simp_rw [fig13_pr, fig13_pl, show exampleFig13.degree = fig13Deg from degree_exampleFig13]
  exact coeff_phaseRingCast_sum_sub hm _ _ _ _ a

private theorem fig13_coeff_tildeGIndex {m : ℕ} (c : Fin 6)
    (hm : (exampleFig13.degree c).natAbs = m) (a : ZMod m) :
    (phaseRingCast hm (tildeGIndex exampleFig13 c)).coeff a =
      cPhaseCoeff m (cPtsRight fig13Ov fig13Uv c) (cPtsLeft fig13Ov fig13Uv c)
        exampleFig13.sign fig13Idx a := by
  rw [tildeGIndex_def, rightFinset_def, leftFinset_def]
  simp_rw [fig13_pr, fig13_pl,
    show exampleFig13.intersectionIndex = fig13Idx from intersectionIndex_exampleFig13]
  exact coeff_phaseRingCast_sum_sub hm _ _ _ _ a

private def cNthRight (k : ℕ) (c e : Fin 6) : Bool :=
  cPtsRight fig13Ov fig13Uv c e && decide (Int.gcd (fig13Deg c) (fig13Deg e) = k)

private def cNthLeft (k : ℕ) (c e : Fin 6) : Bool :=
  cPtsLeft fig13Ov fig13Uv c e && decide (Int.gcd (fig13Deg c) (fig13Deg e) = k)

private theorem fig13_coeff_nthGIndex {m : ℕ} (k : ℕ) (c : Fin 6)
    (hm : (exampleFig13.degree c).natAbs = m) (a : ZMod m) :
    (phaseRingCast hm (exampleFig13.nthGIndex k c)).coeff a =
      cPhaseCoeff m (cNthRight k c) (cNthLeft k c) exampleFig13.sign fig13Deg a := by
  rw [nthGIndex_def, nthRightFinset_def, nthLeftFinset_def]
  have hr : ∀ e, (exampleFig13.pointsRight c e ∧
      Int.gcd (exampleFig13.degree c) (exampleFig13.degree e) = k) ↔
      cNthRight k c e = true := fun e => by
    simp [cNthRight, fig13_pr, show exampleFig13.degree = fig13Deg from degree_exampleFig13]
  have hl : ∀ e, (exampleFig13.pointsLeft c e ∧
      Int.gcd (exampleFig13.degree c) (exampleFig13.degree e) = k) ↔
      cNthLeft k c e = true := fun e => by
    simp [cNthLeft, fig13_pl, show exampleFig13.degree = fig13Deg from degree_exampleFig13]
  simp_rw [Finset.filter_congr (fun e _ => hr e), Finset.filter_congr (fun e _ => hl e),
    show exampleFig13.degree = fig13Deg from degree_exampleFig13]
  exact coeff_phaseRingCast_sum_sub hm _ _ _ _ a

/-- Table 1 evaluations of `g_c^1(v)` (under `ofPhaseRing`) for `exampleFig13`
(`(c₄, c₅, c₆, c₁, c₂, c₃)`): `[v² + v, -v, -1, -v² - v, v, -1]`. -/
theorem ofPhaseRing_nthGIndex_one_exampleFig13 :
    ofPhaseRing (exampleFig13.nthGIndex 1 0) = ofPhaseRing (phaseVar 2 + phaseVar 1 : PhaseRing 3) ∧
    ofPhaseRing (exampleFig13.nthGIndex 1 1) = ofPhaseRing (-phaseVar 1 : PhaseRing 2) ∧
    ofPhaseRing (exampleFig13.nthGIndex 1 2) = ofInt (-1) ∧
    ofPhaseRing (exampleFig13.nthGIndex 1 3) =
      ofPhaseRing (-phaseVar 2 - phaseVar 1 : PhaseRing 3) ∧
    ofPhaseRing (exampleFig13.nthGIndex 1 4) = ofPhaseRing (phaseVar 1 : PhaseRing 2) ∧
    ofPhaseRing (exampleFig13.nthGIndex 1 5) = ofInt (-1) :=
  ⟨phaseRingCast_eq_poly3 (fig13_nat 0) _ _ _ _ _ 0 1 1
      (fig13_coeff_nthGIndex 1 0 _) (by module) (by decide),
    phaseRingCast_eq_poly2 (fig13_nat 1) _ _ _ _ _ 0 (-1)
      (fig13_coeff_nthGIndex 1 1 _) (by module) (by decide),
    phaseRingCast_eq_int 1 (fig13_nat 2) _ _ _ _ (-1) (fig13_coeff_nthGIndex 1 2 _) (by decide),
    phaseRingCast_eq_poly3 (fig13_nat 3) _ _ _ _ _ 0 (-1) (-1)
      (fig13_coeff_nthGIndex 1 3 _) (by module) (by decide),
    phaseRingCast_eq_poly2 (fig13_nat 4) _ _ _ _ _ 0 1
      (fig13_coeff_nthGIndex 1 4 _) (by module) (by decide),
    phaseRingCast_eq_int 1 (fig13_nat 5) _ _ _ _ (-1) (fig13_coeff_nthGIndex 1 5 _) (by decide)⟩

/-- Table 1 evaluations of `g_c^2(v)` (under `ofPhaseRing`) for `exampleFig13`:
`[0, -1, 0, 0, 1, 0]`. -/
theorem ofPhaseRing_nthGIndex_two_exampleFig13 :
    ofPhaseRing (exampleFig13.nthGIndex 2 0) = ofInt 0 ∧
    ofPhaseRing (exampleFig13.nthGIndex 2 1) = ofInt (-1) ∧
    ofPhaseRing (exampleFig13.nthGIndex 2 2) = ofInt 0 ∧
    ofPhaseRing (exampleFig13.nthGIndex 2 3) = ofInt 0 ∧
    ofPhaseRing (exampleFig13.nthGIndex 2 4) = ofInt 1 ∧
    ofPhaseRing (exampleFig13.nthGIndex 2 5) = ofInt 0 :=
  ⟨phaseRingCast_eq_int 3 (fig13_nat 0) _ _ _ _ 0 (fig13_coeff_nthGIndex 2 0 _) (by decide),
    phaseRingCast_eq_int 2 (fig13_nat 1) _ _ _ _ (-1) (fig13_coeff_nthGIndex 2 1 _) (by decide),
    phaseRingCast_eq_int 1 (fig13_nat 2) _ _ _ _ 0 (fig13_coeff_nthGIndex 2 2 _) (by decide),
    phaseRingCast_eq_int 3 (fig13_nat 3) _ _ _ _ 0 (fig13_coeff_nthGIndex 2 3 _) (by decide),
    phaseRingCast_eq_int 2 (fig13_nat 4) _ _ _ _ 1 (fig13_coeff_nthGIndex 2 4 _) (by decide),
    phaseRingCast_eq_int 1 (fig13_nat 5) _ _ _ _ 0 (fig13_coeff_nthGIndex 2 5 _) (by decide)⟩

/-- Table 1 evaluations of `g_c^3(v)` (under `ofPhaseRing`) for `exampleFig13`:
`[1, 0, 0, -1, 0, 0]`. -/
theorem ofPhaseRing_nthGIndex_three_exampleFig13 :
    ofPhaseRing (exampleFig13.nthGIndex 3 0) = ofInt 1 ∧
    ofPhaseRing (exampleFig13.nthGIndex 3 1) = ofInt 0 ∧
    ofPhaseRing (exampleFig13.nthGIndex 3 2) = ofInt 0 ∧
    ofPhaseRing (exampleFig13.nthGIndex 3 3) = ofInt (-1) ∧
    ofPhaseRing (exampleFig13.nthGIndex 3 4) = ofInt 0 ∧
    ofPhaseRing (exampleFig13.nthGIndex 3 5) = ofInt 0 :=
  ⟨phaseRingCast_eq_int 3 (fig13_nat 0) _ _ _ _ 1 (fig13_coeff_nthGIndex 3 0 _) (by decide),
    phaseRingCast_eq_int 2 (fig13_nat 1) _ _ _ _ 0 (fig13_coeff_nthGIndex 3 1 _) (by decide),
    phaseRingCast_eq_int 1 (fig13_nat 2) _ _ _ _ 0 (fig13_coeff_nthGIndex 3 2 _) (by decide),
    phaseRingCast_eq_int 3 (fig13_nat 3) _ _ _ _ (-1) (fig13_coeff_nthGIndex 3 3 _) (by decide),
    phaseRingCast_eq_int 2 (fig13_nat 4) _ _ _ _ 0 (fig13_coeff_nthGIndex 3 4 _) (by decide),
    phaseRingCast_eq_int 1 (fig13_nat 5) _ _ _ _ 0 (fig13_coeff_nthGIndex 3 5 _) (by decide)⟩

/-- Table 2 evaluations of `g_c(v)` (under `ofPhaseRing`) for `exampleFig13`
(`(c₄, c₅, c₆, c₁, c₂, c₃)`): `[v² + v + 1, -v - 1, -1, -v² - v - 1, v + 1, -1]`. -/
theorem ofPhaseRing_gIndex_exampleFig13 :
    ofPhaseRing (exampleFig13.gIndex 0) = ofPhaseRing (phaseVar 2 + phaseVar 1 + 1 : PhaseRing 3) ∧
    ofPhaseRing (exampleFig13.gIndex 1) = ofPhaseRing (-phaseVar 1 - 1 : PhaseRing 2) ∧
    ofPhaseRing (exampleFig13.gIndex 2) = ofInt (-1) ∧
    ofPhaseRing (exampleFig13.gIndex 3) =
      ofPhaseRing (-phaseVar 2 - phaseVar 1 - 1 : PhaseRing 3) ∧
    ofPhaseRing (exampleFig13.gIndex 4) = ofPhaseRing (phaseVar 1 + 1 : PhaseRing 2) ∧
    ofPhaseRing (exampleFig13.gIndex 5) = ofInt (-1) :=
  ⟨phaseRingCast_eq_poly3 (fig13_nat 0) _ _ _ _ _ 1 1 1
      (fig13_coeff_gIndex 0 _) (by module) (by decide),
    phaseRingCast_eq_poly2 (fig13_nat 1) _ _ _ _ _ (-1) (-1)
      (fig13_coeff_gIndex 1 _) (by module) (by decide),
    phaseRingCast_eq_int 1 (fig13_nat 2) _ _ _ _ (-1) (fig13_coeff_gIndex 2 _) (by decide),
    phaseRingCast_eq_poly3 (fig13_nat 3) _ _ _ _ _ (-1) (-1) (-1)
      (fig13_coeff_gIndex 3 _) (by module) (by decide),
    phaseRingCast_eq_poly2 (fig13_nat 4) _ _ _ _ _ 1 1
      (fig13_coeff_gIndex 4 _) (by module) (by decide),
    phaseRingCast_eq_int 1 (fig13_nat 5) _ _ _ _ (-1) (fig13_coeff_gIndex 5 _) (by decide)⟩

/-- Table 2 evaluations of `\widetilde{g}_c(v)` (under `ofPhaseRing`) for `exampleFig13`
(`(c₄, c₅, c₆, c₁, c₂, c₃)`): `[2v² + 1, -v - 1, -1, -v² - v - 1, v + 1, -1]`. -/
theorem ofPhaseRing_tildeGIndex_exampleFig13 :
    ofPhaseRing (tildeGIndex exampleFig13 0) =
      ofPhaseRing ((2 : ℤ) • phaseVar 2 + 1 : PhaseRing 3) ∧
    ofPhaseRing (tildeGIndex exampleFig13 1) = ofPhaseRing (-phaseVar 1 - 1 : PhaseRing 2) ∧
    ofPhaseRing (tildeGIndex exampleFig13 2) = ofInt (-1) ∧
    ofPhaseRing (tildeGIndex exampleFig13 3) =
      ofPhaseRing (-phaseVar 2 - phaseVar 1 - 1 : PhaseRing 3) ∧
    ofPhaseRing (tildeGIndex exampleFig13 4) = ofPhaseRing (phaseVar 1 + 1 : PhaseRing 2) ∧
    ofPhaseRing (tildeGIndex exampleFig13 5) = ofInt (-1) :=
  ⟨phaseRingCast_eq_poly3 (fig13_nat 0) _ _ _ _ _ 1 0 2
      (fig13_coeff_tildeGIndex 0 _) (by module) (by decide),
    phaseRingCast_eq_poly2 (fig13_nat 1) _ _ _ _ _ (-1) (-1)
      (fig13_coeff_tildeGIndex 1 _) (by module) (by decide),
    phaseRingCast_eq_int 1 (fig13_nat 2) _ _ _ _ (-1) (fig13_coeff_tildeGIndex 2 _) (by decide),
    phaseRingCast_eq_poly3 (fig13_nat 3) _ _ _ _ _ (-1) (-1) (-1)
      (fig13_coeff_tildeGIndex 3 _) (by module) (by decide),
    phaseRingCast_eq_poly2 (fig13_nat 4) _ _ _ _ _ 1 1
      (fig13_coeff_tildeGIndex 4 _) (by module) (by decide),
    phaseRingCast_eq_int 1 (fig13_nat 5) _ _ _ _ (-1) (fig13_coeff_tildeGIndex 5 _) (by decide)⟩

private theorem ofPhaseRing_neg_phaseRingInv {m : ℕ} (p : PhaseRing m) :
    ofPhaseRing (-phaseRingInvEquiv m p) = phaseValueNeg (phaseValueInv (ofPhaseRing p)) := rfl

/-- Table 2 evaluations of `h_c(v)` (under `ofPhaseRing`) for `exampleFig13`:
`[v² + v + 1, v + 1, 1, v² + v + 1, v + 1, 1]`. -/
theorem ofPhaseRing_hIndex_exampleFig13 :
    ofPhaseRing (hIndex exampleFig13 0) = ofPhaseRing (phaseVar 2 + phaseVar 1 + 1 : PhaseRing 3) ∧
    ofPhaseRing (hIndex exampleFig13 1) = ofPhaseRing (phaseVar 1 + 1 : PhaseRing 2) ∧
    ofPhaseRing (hIndex exampleFig13 2) = ofInt 1 ∧
    ofPhaseRing (hIndex exampleFig13 3) = ofPhaseRing (phaseVar 2 + phaseVar 1 + 1 : PhaseRing 3) ∧
    ofPhaseRing (hIndex exampleFig13 4) = ofPhaseRing (phaseVar 1 + 1 : PhaseRing 2) ∧
    ofPhaseRing (hIndex exampleFig13 5) = ofInt 1 := by
  have hg := ofPhaseRing_gIndex_exampleFig13
  have hl0 : exampleFig13.isLeadLeft 0 = true := by rw [fig13_isLeadLeft]; decide
  have hl1 : exampleFig13.isLeadLeft 1 = false := by rw [fig13_isLeadLeft]; decide
  have hl2 : exampleFig13.isLeadLeft 2 = false := by rw [fig13_isLeadLeft]; decide
  have hl3 : exampleFig13.isLeadLeft 3 = false := by rw [fig13_isLeadLeft]; decide
  have hl4 : exampleFig13.isLeadLeft 4 = true := by rw [fig13_isLeadLeft]; decide
  have hl5 : exampleFig13.isLeadLeft 5 = false := by rw [fig13_isLeadLeft]; decide
  simp only [hIndex_eq_if_isLeadLeft, hl0, hl1, hl2, hl3, hl4, hl5, ↓reduceIte,
    Bool.false_eq_true, ofPhaseRing_neg_phaseRingInv, hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1,
    hg.2.2.2.2.1, hg.2.2.2.2.2, true_and]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change ofPhaseRing (-phaseRingInvEquiv 2 (-phaseVar 1 - 1)) = _
    simp only [map_sub, map_neg, phaseRingInvEquiv_phaseVar, map_one, phaseVar_mod2_neg1]; ring_nf
  · rw [← ofPhaseRing_algebraMap 1 (-1), ← ofPhaseRing_algebraMap 1 1,
      phaseValueInv_ofPhaseRing, phaseValueNeg_ofPhaseRing]
    simp only [map_neg, map_one, neg_neg]
  · change ofPhaseRing (-phaseRingInvEquiv 3 (-phaseVar 2 - phaseVar 1 - 1)) = _
    simp only [map_sub, map_neg, phaseRingInvEquiv_phaseVar, map_one, phaseVar_mod3_neg2,
      phaseVar_mod3_neg1]; ring_nf
  · rw [← ofPhaseRing_algebraMap 1 (-1), ← ofPhaseRing_algebraMap 1 1,
      phaseValueInv_ofPhaseRing, phaseValueNeg_ofPhaseRing]
    simp only [map_neg, map_one, neg_neg]

/-- Table 2 evaluations of `\widetilde{h}_c(v)` (under `ofPhaseRing`) for `exampleFig13`
(`(c₄, c₅, c₆, c₁, c₂, c₃)`): `[2v² + 1, v + 1, 1, v² + v + 1, v + 1, 1]`. -/
theorem ofPhaseRing_tildeHIndex_exampleFig13 :
    ofPhaseRing (tildeHIndex exampleFig13 0) =
      ofPhaseRing ((2 : ℤ) • phaseVar 2 + 1 : PhaseRing 3) ∧
    ofPhaseRing (tildeHIndex exampleFig13 1) = ofPhaseRing (phaseVar 1 + 1 : PhaseRing 2) ∧
    ofPhaseRing (tildeHIndex exampleFig13 2) = ofInt 1 ∧
    ofPhaseRing (tildeHIndex exampleFig13 3) =
      ofPhaseRing (phaseVar 2 + phaseVar 1 + 1 : PhaseRing 3) ∧
    ofPhaseRing (tildeHIndex exampleFig13 4) = ofPhaseRing (phaseVar 1 + 1 : PhaseRing 2) ∧
    ofPhaseRing (tildeHIndex exampleFig13 5) = ofInt 1 := by
  have hg := ofPhaseRing_tildeGIndex_exampleFig13
  have hl0 : exampleFig13.isLeadLeft 0 = true := by rw [fig13_isLeadLeft]; decide
  have hl1 : exampleFig13.isLeadLeft 1 = false := by rw [fig13_isLeadLeft]; decide
  have hl2 : exampleFig13.isLeadLeft 2 = false := by rw [fig13_isLeadLeft]; decide
  have hl3 : exampleFig13.isLeadLeft 3 = false := by rw [fig13_isLeadLeft]; decide
  have hl4 : exampleFig13.isLeadLeft 4 = true := by rw [fig13_isLeadLeft]; decide
  have hl5 : exampleFig13.isLeadLeft 5 = false := by rw [fig13_isLeadLeft]; decide
  simp only [tildeHIndex_eq_if_isLeadLeft, hl0, hl1, hl2, hl3, hl4, hl5, ↓reduceIte,
    Bool.false_eq_true, ofPhaseRing_neg_phaseRingInv, hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1,
    hg.2.2.2.2.1, hg.2.2.2.2.2, true_and]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change ofPhaseRing (-phaseRingInvEquiv 2 (-phaseVar 1 - 1)) = _
    simp only [map_sub, map_neg, phaseRingInvEquiv_phaseVar, map_one, phaseVar_mod2_neg1]; ring_nf
  · rw [← ofPhaseRing_algebraMap 1 (-1), ← ofPhaseRing_algebraMap 1 1,
      phaseValueInv_ofPhaseRing, phaseValueNeg_ofPhaseRing]
    simp only [map_neg, map_one, neg_neg]
  · change ofPhaseRing (-phaseRingInvEquiv 3 (-phaseVar 2 - phaseVar 1 - 1)) = _
    simp only [map_sub, map_neg, phaseRingInvEquiv_phaseVar, map_one, phaseVar_mod3_neg2,
      phaseVar_mod3_neg1]; ring_nf
  · rw [← ofPhaseRing_algebraMap 1 (-1), ← ofPhaseRing_algebraMap 1 1,
      phaseValueInv_ofPhaseRing, phaseValueNeg_ofPhaseRing]
    simp only [map_neg, map_one, neg_neg]

/-! #### Example 3.5 Polynomials (`polyF`, `polyG`, `polyH`, `polyM`) -/

/-- **Example 3.5 (`𝒜^F`)**:
`𝒜_{fig13}^F(x) = 3 x⁻³ - 3 x³ + 2 x² - 2 x⁻²`. -/
theorem polyF_exampleFig13 :
    polyF exampleFig13 =
      (3 : ℤ) • AddMonoidAlgebra.single (-3 : ℤ) (1 : ℤ) -
        (3 : ℤ) • AddMonoidAlgebra.single (3 : ℤ) (1 : ℤ) +
        (2 : ℤ) • AddMonoidAlgebra.single (2 : ℤ) (1 : ℤ) -
        (2 : ℤ) • AddMonoidAlgebra.single (-2 : ℤ) (1 : ℤ) := by
  rw [polyF_def, coloringAllowedInvariant_def, Fin.sum_univ_six,
    fig13_u, fig13_u, fig13_u, fig13_u, fig13_u, fig13_u, degree_exampleFig13]
  norm_num; abel

/-- **Example 3.5 (`𝒜^F ≠ 0`)**. -/
theorem polyF_exampleFig13_ne_zero : polyF exampleFig13 ≠ 0 := by
  intro h
  have hc := congrArg (fun p : AddMonoidAlgebra ℤ ℤ => p.coeff (-3 : ℤ)) h
  rw [polyF_exampleFig13] at hc; simp [AddMonoidAlgebra.coeff_single] at hc

/-- **Example 3.5 (`𝒜^G`)**: `𝒜_{fig13}^G(x) = 0`. -/
theorem polyG_exampleFig13 : polyG exampleFig13 = 0 := by
  rw [polyG_def, coloringAllowedInvariant_def, Fin.sum_univ_six,
    fig13_u, fig13_u, fig13_u, fig13_u, fig13_u, fig13_u, intersectionIndex_exampleFig13]
  norm_num; abel

/-- **Example 3.5 (`𝒜^H`)**: exact 8-term bivariate phase polynomial for `exampleFig13`. -/
theorem polyH_exampleFig13 :
    polyH exampleFig13 =
      ((3 : ℤ) • AddMonoidAlgebra.single
          (ofPhaseRing (-phaseVar 2 - phaseVar 1 : PhaseRing 3), (1 : ℕ)) (1 : ℤ) -
        (3 : ℤ) • AddMonoidAlgebra.single
          (ofPhaseRing (phaseVar 2 + phaseVar 1 : PhaseRing 3), (1 : ℕ)) (1 : ℤ) +
        (2 : ℤ) • AddMonoidAlgebra.single
          (ofPhaseRing (phaseVar 1 : PhaseRing 2), (1 : ℕ)) (1 : ℤ) -
        (2 : ℤ) • AddMonoidAlgebra.single
          (ofPhaseRing (-phaseVar 1 : PhaseRing 2), (1 : ℕ)) (1 : ℤ)) +
      ((2 : ℤ) • AddMonoidAlgebra.single (ofInt 1, (2 : ℕ)) (1 : ℤ) -
        (2 : ℤ) • AddMonoidAlgebra.single (ofInt (-1), (2 : ℕ)) (1 : ℤ)) +
      ((3 : ℤ) • AddMonoidAlgebra.single (ofInt (-1), (3 : ℕ)) (1 : ℤ) -
        (3 : ℤ) • AddMonoidAlgebra.single (ofInt 1, (3 : ℕ)) (1 : ℤ)) := by
  have hdegB : degreeBound exampleFig13 = 13 := by
    rw [degreeBound_def, Fin.sum_univ_six, degree_exampleFig13]; decide
  rw [polyH_def, hdegB]
  have hsum : ∀ N : ℕ, (∑ k ∈ Finset.range (N + 4),
      coloringAllowedInvariant
        (fun G c => AddMonoidAlgebra.single (ofPhaseRing (G.nthGIndex k c), k) (1 : ℤ))
        exampleFig13) =
      ∑ k ∈ Finset.range 4, coloringAllowedInvariant
        (fun G c => AddMonoidAlgebra.single (ofPhaseRing (G.nthGIndex k c), k) (1 : ℤ))
        exampleFig13 := by
    intro N; induction N with
    | zero => rfl
    | succ N ih =>
      rw [Nat.add_right_comm, Finset.sum_range_succ, ih]
      have hzero : coloringAllowedInvariant
          (fun G c => AddMonoidAlgebra.single (ofPhaseRing (G.nthGIndex (N + 4) c), N + 4) (1 : ℤ))
          exampleFig13 = 0 := by
        rw [coloringAllowedInvariant_def]
        have ht : ∀ c : Fin 6, AddMonoidAlgebra.single
            (ofPhaseRing (exampleFig13.nthGIndex (N + 4) c), N + 4) (1 : ℤ) =
            AddMonoidAlgebra.single (ofInt 0, N + 4) (1 : ℤ) := fun c => by
          rw [fig13_nthGIndex_ge_four (by omega) c, ofPhaseRing_zero]
        simp_rw [ht, ← Finset.sum_smul, sum_coloringNumber_eq_zero, zero_smul]
      rw [hzero, add_zero]
  rw [show (13 : ℕ) = 9 + 4 by rfl, hsum 9, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  have hk0 : coloringAllowedInvariant
      (fun G c => AddMonoidAlgebra.single (ofPhaseRing (G.nthGIndex 0 c), (0 : ℕ)) (1 : ℤ))
      exampleFig13 = 0 := by
    rw [coloringAllowedInvariant_def]
    have ht : ∀ c : Fin 6, AddMonoidAlgebra.single
        (ofPhaseRing (exampleFig13.nthGIndex 0 c), (0 : ℕ)) (1 : ℤ) =
        AddMonoidAlgebra.single (ofInt 0, (0 : ℕ)) (1 : ℤ) := fun c => by
      rw [fig13_nthGIndex_zero c, ofPhaseRing_zero]
    simp_rw [ht, ← Finset.sum_smul, sum_coloringNumber_eq_zero, zero_smul]
  have h1 := ofPhaseRing_nthGIndex_one_exampleFig13
  have h2 := ofPhaseRing_nthGIndex_two_exampleFig13
  have h3 := ofPhaseRing_nthGIndex_three_exampleFig13
  rw [hk0, zero_add]
  simp only [coloringAllowedInvariant_def, Fin.sum_univ_six, fig13_u,
    h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2,
    h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2.1, h2.2.2.2.2.2,
    h3.1, h3.2.1, h3.2.2.1, h3.2.2.2.1, h3.2.2.2.2.1, h3.2.2.2.2.2]
  norm_num; abel

/-- **Example 3.5 (`𝒜^H ≠ 0`)**. -/
theorem polyH_exampleFig13_ne_zero : polyH exampleFig13 ≠ 0 := by
  intro h
  have hc := congrArg (fun p : AddMonoidAlgebra ℤ (PhaseValue × ℕ) =>
    p.coeff (ofInt 1, (2 : ℕ))) h
  rw [polyH_exampleFig13] at hc
  have h1 : (ofInt (-1) : PhaseValue) ≠ ofInt 1 := fun heq => by
    have := ofInt_injective heq; omega
  simp [AddMonoidAlgebra.coeff_single, h1] at hc

private noncomputable def fig13Mon0 : ℕ →₀ ℤ := Finsupp.single 1 2 + Finsupp.single 3 1
private noncomputable def fig13Mon1 : ℕ →₀ ℤ := -(Finsupp.single 1 1 + Finsupp.single 2 1)
private noncomputable def fig13Mon2 : ℕ →₀ ℤ := -Finsupp.single 1 1
private noncomputable def fig13Mon3 : ℕ →₀ ℤ := -(Finsupp.single 1 2 + Finsupp.single 3 1)
private noncomputable def fig13Mon4 : ℕ →₀ ℤ := Finsupp.single 1 1 + Finsupp.single 2 1
private noncomputable def fig13Mon5 : ℕ →₀ ℤ := -Finsupp.single 1 1

private theorem monomialM_exampleFig13_eq :
    monomialM exampleFig13 0 = fig13Mon0 ∧ monomialM exampleFig13 1 = fig13Mon1 ∧
    monomialM exampleFig13 2 = fig13Mon2 ∧ monomialM exampleFig13 3 = fig13Mon3 ∧
    monomialM exampleFig13 4 = fig13Mon4 ∧ monomialM exampleFig13 5 = fig13Mon5 := by
  have hd0 := fig13_nthDegree_zero; have hd1 := nthDegree_one_exampleFig13
  have hd2 := nthDegree_two_exampleFig13; have hd3 := nthDegree_three_exampleFig13
  have hmk : ∀ (c : Fin 6) (m : ℕ →₀ ℤ),
      (∀ k ≤ 3, exampleFig13.nthDegree k c = m k) → (∀ k ≥ 4, m k = 0) →
      monomialM exampleFig13 c = m := by
    intro c m hle hge; ext k; rw [monomialM_apply]
    by_cases hk : k ≤ 3
    · exact hle k hk
    · rw [fig13_nthDegree_ge_four (by omega) c, hge k (by omega)]
  refine ⟨hmk 0 fig13Mon0 ?_ ?_, hmk 1 fig13Mon1 ?_ ?_, hmk 2 fig13Mon2 ?_ ?_,
    hmk 3 fig13Mon3 ?_ ?_, hmk 4 fig13Mon4 ?_ ?_, hmk 5 fig13Mon5 ?_ ?_⟩
  all_goals first
    | (intro k hk; interval_cases k <;>
        simp [hd0, hd1, hd2, hd3, fig13Mon0, fig13Mon1, fig13Mon2, fig13Mon3, fig13Mon4,
          fig13Mon5])
    | (intro k hk;
        simp [fig13Mon0, fig13Mon1, fig13Mon2, fig13Mon3, fig13Mon4, fig13Mon5,
          show (1 : ℕ) ≠ k by omega, show (2 : ℕ) ≠ k by omega, show (3 : ℕ) ≠ k by omega])

/-- **Example 3.5 (`𝒜^M`)**:
`𝒜_{fig13}^M = 3 x₁⁻² x₃⁻¹ - 3 x₁² x₃ + 2 x₁ x₂ - 2 x₁⁻¹ x₂⁻¹`. -/
theorem polyM_exampleFig13 :
    polyM exampleFig13 =
      (3 : ℤ) • AddMonoidAlgebra.single (-(Finsupp.single 1 2 + Finsupp.single 3 1)) (1 : ℤ) -
        (3 : ℤ) • AddMonoidAlgebra.single (Finsupp.single 1 2 + Finsupp.single 3 1) (1 : ℤ) +
        (2 : ℤ) • AddMonoidAlgebra.single (Finsupp.single 1 1 + Finsupp.single 2 1) (1 : ℤ) -
        (2 : ℤ) • AddMonoidAlgebra.single (-(Finsupp.single 1 1 + Finsupp.single 2 1)) (1 : ℤ) := by
  have hm := monomialM_exampleFig13_eq
  rw [polyM_def, coloringAllowedInvariant_def, Fin.sum_univ_six,
    fig13_u, fig13_u, fig13_u, fig13_u, fig13_u, fig13_u,
    hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2]
  dsimp [fig13Mon0, fig13Mon1, fig13Mon2, fig13Mon3, fig13Mon4, fig13Mon5]
  norm_num; abel

/-- **Example 3.5 (`𝒜^M ≠ 0`)**. -/
theorem polyM_exampleFig13_ne_zero : polyM exampleFig13 ≠ 0 := by
  intro h
  have hc := congrArg (fun p : AddMonoidAlgebra ℤ (ℕ →₀ ℤ) => p.coeff fig13Mon0) h
  rw [polyM_exampleFig13] at hc
  have h01 : fig13Mon3 ≠ fig13Mon0 := fun heq => by
    have := congrArg (fun f : ℕ →₀ ℤ => f 1) heq; simp [fig13Mon3, fig13Mon0] at this
  have h02 : fig13Mon4 ≠ fig13Mon0 := fun heq => by
    have := congrArg (fun f : ℕ →₀ ℤ => f 1) heq; simp [fig13Mon4, fig13Mon0] at this
  have h03 : fig13Mon1 ≠ fig13Mon0 := fun heq => by
    have := congrArg (fun f : ℕ →₀ ℤ => f 1) heq; simp [fig13Mon1, fig13Mon0] at this
  change ((3 : ℤ) • AddMonoidAlgebra.single fig13Mon3 (1 : ℤ) -
      (3 : ℤ) • AddMonoidAlgebra.single fig13Mon0 (1 : ℤ) +
      (2 : ℤ) • AddMonoidAlgebra.single fig13Mon4 (1 : ℤ) -
      (2 : ℤ) • AddMonoidAlgebra.single fig13Mon1 (1 : ℤ)).coeff fig13Mon0 = 0 at hc
  simp [AddMonoidAlgebra.coeff_single, h01, h02, h03] at hc

/-! #### Example 4.1 & Example 4.2 (`B`, `C`, `\widetilde{B}`, `\widetilde{C}`, Chirality) -/

/-- **Example 4.1 (`B`-function)**:
`B_{fig13}(x, v) = 3 x^{-v² - v - 1} - 3 x^{v² + v + 1} + 2 x^{v + 1} - 2 x^{-v - 1}`. -/
theorem fourPhaseB_exampleFig13 :
    fourPhaseB exampleFig13 =
      (3 : ℤ) • AddMonoidAlgebra.single
          (ofPhaseRing (-phaseVar 2 - phaseVar 1 - 1 : PhaseRing 3)) (1 : ℤ) -
        (3 : ℤ) • AddMonoidAlgebra.single
          (ofPhaseRing (phaseVar 2 + phaseVar 1 + 1 : PhaseRing 3)) (1 : ℤ) +
        (2 : ℤ) • AddMonoidAlgebra.single
          (ofPhaseRing (phaseVar 1 + 1 : PhaseRing 2)) (1 : ℤ) -
        (2 : ℤ) • AddMonoidAlgebra.single
          (ofPhaseRing (-phaseVar 1 - 1 : PhaseRing 2)) (1 : ℤ) := by
  have hg := ofPhaseRing_gIndex_exampleFig13
  rw [fourPhaseB_eq_sum, Fin.sum_univ_six, fig13_u, fig13_u, fig13_u, fig13_u, fig13_u, fig13_u,
    hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2.1, hg.2.2.2.2.2]
  norm_num; abel

/-- **Example 4.1 (`C`-function)**: `C_{fig13}(x, v) = 0`. -/
theorem fourPhaseC_exampleFig13 : fourPhaseC exampleFig13 = 0 := by
  have hh := ofPhaseRing_hIndex_exampleFig13
  rw [fourPhaseC_eq_sum, Fin.sum_univ_six, fig13_u, fig13_u, fig13_u, fig13_u, fig13_u, fig13_u,
    hh.1, hh.2.1, hh.2.2.1, hh.2.2.2.1, hh.2.2.2.2.1, hh.2.2.2.2.2]
  norm_num; abel

/-- **Example 4.1 (`\widetilde{B}`-function)**:
`\widetilde{B}_{fig13}(x, v) = 3 x^{-v² - v - 1} - 3 x^{2v² + 1} + 2 x^{v + 1} - 2 x^{-v - 1}`. -/
theorem fourPhaseTildeB_exampleFig13 :
    fourPhaseTildeB exampleFig13 =
      (3 : ℤ) • AddMonoidAlgebra.single
          (ofPhaseRing (-phaseVar 2 - phaseVar 1 - 1 : PhaseRing 3)) (1 : ℤ) -
        (3 : ℤ) • AddMonoidAlgebra.single
          (ofPhaseRing ((2 : ℤ) • phaseVar 2 + 1 : PhaseRing 3)) (1 : ℤ) +
        (2 : ℤ) • AddMonoidAlgebra.single
          (ofPhaseRing (phaseVar 1 + 1 : PhaseRing 2)) (1 : ℤ) -
        (2 : ℤ) • AddMonoidAlgebra.single
          (ofPhaseRing (-phaseVar 1 - 1 : PhaseRing 2)) (1 : ℤ) := by
  have hg := ofPhaseRing_tildeGIndex_exampleFig13
  rw [fourPhaseTildeB_eq_sum, Fin.sum_univ_six,
    fig13_u, fig13_u, fig13_u, fig13_u, fig13_u, fig13_u,
    hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2.1, hg.2.2.2.2.2]
  norm_num; abel

/-- **Example 4.1 (`\widetilde{C}`-function)**:
`\widetilde{C}_{fig13}(x, v) = 3 x^{v² + v + 1} - 3 x^{2v² + 1}`. -/
theorem fourPhaseTildeC_exampleFig13 :
    fourPhaseTildeC exampleFig13 =
      (3 : ℤ) • AddMonoidAlgebra.single
          (ofPhaseRing (phaseVar 2 + phaseVar 1 + 1 : PhaseRing 3)) (1 : ℤ) -
        (3 : ℤ) • AddMonoidAlgebra.single
          (ofPhaseRing ((2 : ℤ) • phaseVar 2 + 1 : PhaseRing 3)) (1 : ℤ) := by
  have hh := ofPhaseRing_tildeHIndex_exampleFig13
  rw [fourPhaseTildeC_eq_sum, Fin.sum_univ_six,
    fig13_u, fig13_u, fig13_u, fig13_u, fig13_u, fig13_u,
    hh.1, hh.2.1, hh.2.2.1, hh.2.2.2.1, hh.2.2.2.2.1, hh.2.2.2.2.2]
  norm_num; abel

private theorem ofPhaseRing_ne_of_ne_const {m₁ m₂ : ℕ} {p₁ : PhaseRing m₁} {p₂ : PhaseRing m₂}
    (hm : m₁ ≠ m₂) (h1 : ∀ k : ℤ, p₁ ≠ algebraMap ℤ (PhaseRing m₁) k) :
    ofPhaseRing p₁ ≠ ofPhaseRing p₂ := by
  intro h; rcases Quotient.exact h with ⟨k, hk1, _⟩ | heq
  · exact h1 k hk1
  · exact hm (congrArg Sigma.fst heq)

private theorem phaseRing3_ne_const_of_coeff_one {p : PhaseRing 3}
    (hp : p.coeff (1 : ZMod 3) ≠ 0) : ∀ k : ℤ, p ≠ algebraMap ℤ (PhaseRing 3) k := by
  intro k heq; apply hp; rw [heq, AddMonoidAlgebra.coe_algebraMap]
  simp [Function.comp_apply, AddMonoidAlgebra.coeff_single]

private theorem phaseRing3_ofPhaseRing_ne_of_coeff_ne {p q : PhaseRing 3} (a : ZMod 3)
    (hne : p.coeff a ≠ q.coeff a) : ofPhaseRing p ≠ ofPhaseRing q :=
  fun heq => hne (congrArg (fun r : PhaseRing 3 => r.coeff a) (ofPhaseRing_injective 3 heq))

/-- **Example 4.1 / 4.2**: `\widetilde{C}_{fig13}(x, v) ≠ 0`. -/
theorem fourPhaseTildeC_exampleFig13_ne_zero : fourPhaseTildeC exampleFig13 ≠ 0 := by
  intro h
  let e1 : PhaseValue := ofPhaseRing (phaseVar 2 + phaseVar 1 + 1 : PhaseRing 3)
  let e2 : PhaseValue := ofPhaseRing ((2 : ℤ) • phaseVar 2 + 1 : PhaseRing 3)
  have hne : e2 ≠ e1 := phaseRing3_ofPhaseRing_ne_of_coeff_ne (1 : ZMod 3) (by
    rw [show ((2 : ℤ) • phaseVar 2 + 1 : PhaseRing 3) =
        (1 : ℤ) • 1 + (0 : ℤ) • phaseVar 1 + (2 : ℤ) • phaseVar 2 by module,
      show (phaseVar 2 + phaseVar 1 + 1 : PhaseRing 3) =
        (1 : ℤ) • 1 + (1 : ℤ) • phaseVar 1 + (1 : ℤ) • phaseVar 2 by module,
      coeff_phaseRing3, coeff_phaseRing3]
    decide)
  have hc := congrArg (fun p : AddMonoidAlgebra ℤ PhaseValue => p.coeff e1) h
  rw [fourPhaseTildeC_exampleFig13] at hc
  change ((3 : ℤ) • AddMonoidAlgebra.single e1 (1 : ℤ) -
      (3 : ℤ) • AddMonoidAlgebra.single e2 (1 : ℤ)).coeff e1 = 0 at hc
  simp [AddMonoidAlgebra.coeff_single, hne] at hc

/-- **Example 4.2 (diagram-level `\widetilde{B}` asymmetry)**:
`\widetilde{B}_{fig13}(x, v) ≠ \widetilde{B}_{fig13}(x⁻¹, v)`. -/
theorem fourPhaseTildeB_exampleFig13_ne_neg :
    fourPhaseTildeB exampleFig13 ≠ mapExponent phaseValueNeg (fourPhaseTildeB exampleFig13) := by
  let t1 : PhaseValue := ofPhaseRing (-phaseVar 2 - phaseVar 1 - 1 : PhaseRing 3)
  let t2 : PhaseValue := ofPhaseRing ((2 : ℤ) • phaseVar 2 + 1 : PhaseRing 3)
  let t3 : PhaseValue := ofPhaseRing (phaseVar 1 + 1 : PhaseRing 2)
  let t4 : PhaseValue := ofPhaseRing (-phaseVar 1 - 1 : PhaseRing 2)
  have ht1_eq : (-phaseVar 2 - phaseVar 1 - 1 : PhaseRing 3) =
      (-1 : ℤ) • 1 + (-1 : ℤ) • phaseVar 1 + (-1 : ℤ) • phaseVar 2 := by module
  have ht2_eq : ((2 : ℤ) • phaseVar 2 + 1 : PhaseRing 3) =
      (1 : ℤ) • 1 + (0 : ℤ) • phaseVar 1 + (2 : ℤ) • phaseVar 2 := by module
  have ht1_coeff : (-phaseVar 2 - phaseVar 1 - 1 : PhaseRing 3).coeff (1 : ZMod 3) ≠ 0 := by
    rw [ht1_eq, coeff_phaseRing3]; decide
  have h21 : t2 ≠ t1 := phaseRing3_ofPhaseRing_ne_of_coeff_ne (1 : ZMod 3) (by
    rw [ht2_eq, ht1_eq, coeff_phaseRing3, coeff_phaseRing3]; decide)
  have h31 : t3 ≠ t1 :=
    (ofPhaseRing_ne_of_ne_const (by decide) (phaseRing3_ne_const_of_coeff_one ht1_coeff)).symm
  have h41 : t4 ≠ t1 :=
    (ofPhaseRing_ne_of_ne_const (by decide) (phaseRing3_ne_const_of_coeff_one ht1_coeff)).symm
  have hn1 : phaseValueNeg t1 ≠ t1 := phaseRing3_ofPhaseRing_ne_of_coeff_ne (1 : ZMod 3) (by
    change (-(-phaseVar 2 - phaseVar 1 - 1 : PhaseRing 3)).coeff 1 ≠ _
    rw [show -(-phaseVar 2 - phaseVar 1 - 1 : PhaseRing 3) =
        (1 : ℤ) • 1 + (1 : ℤ) • phaseVar 1 + (1 : ℤ) • phaseVar 2 by module,
      ht1_eq, coeff_phaseRing3, coeff_phaseRing3]; decide)
  have hn2 : phaseValueNeg t2 ≠ t1 := phaseRing3_ofPhaseRing_ne_of_coeff_ne (2 : ZMod 3) (by
    change (-((2 : ℤ) • phaseVar 2 + 1 : PhaseRing 3)).coeff 2 ≠ _
    rw [show -((2 : ℤ) • phaseVar 2 + 1 : PhaseRing 3) =
        (-1 : ℤ) • 1 + (0 : ℤ) • phaseVar 1 + (-2 : ℤ) • phaseVar 2 by module,
      ht1_eq, coeff_phaseRing3, coeff_phaseRing3]; decide)
  have hn3 : phaseValueNeg t3 ≠ t1 :=
    (ofPhaseRing_ne_of_ne_const (by decide) (phaseRing3_ne_const_of_coeff_one ht1_coeff)).symm
  have hn4 : phaseValueNeg t4 ≠ t1 :=
    (ofPhaseRing_ne_of_ne_const (by decide) (phaseRing3_ne_const_of_coeff_one ht1_coeff)).symm
  intro heq
  have hc := congrArg (fun p : AddMonoidAlgebra ℤ PhaseValue => p.coeff t1) heq
  rw [fourPhaseTildeB_exampleFig13, map_sub, map_add, map_sub,
    mapExponent_zsmul, mapExponent_zsmul, mapExponent_zsmul, mapExponent_zsmul,
    mapExponent_single, mapExponent_single, mapExponent_single, mapExponent_single] at hc
  change ((3 : ℤ) • AddMonoidAlgebra.single t1 (1 : ℤ) -
      (3 : ℤ) • AddMonoidAlgebra.single t2 (1 : ℤ) +
      (2 : ℤ) • AddMonoidAlgebra.single t3 (1 : ℤ) -
      (2 : ℤ) • AddMonoidAlgebra.single t4 (1 : ℤ)).coeff t1 =
    ((3 : ℤ) • AddMonoidAlgebra.single (phaseValueNeg t1) (1 : ℤ) -
      (3 : ℤ) • AddMonoidAlgebra.single (phaseValueNeg t2) (1 : ℤ) +
      (2 : ℤ) • AddMonoidAlgebra.single (phaseValueNeg t3) (1 : ℤ) -
      (2 : ℤ) • AddMonoidAlgebra.single (phaseValueNeg t4) (1 : ℤ)).coeff t1 at hc
  simp [AddMonoidAlgebra.coeff_single, h21, h31, h41, hn1, hn2, hn3, hn4] at hc

private theorem fourPhaseB_verticalMirror_local (D : BasedOrientedGaussCode n) :
    fourPhaseB D.verticalMirror = mapExponent (phaseValueInv ∘ phaseValueNeg) (fourPhaseB D) := by
  rw [fourPhaseB_eq_sum, fourPhaseB_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [coloringNumber_verticalMirror, mapExponent_zsmul, mapExponent_single, D.gIndex_verticalMirror,
    ofPhaseRing_phaseRingCast]
  change _ • AddMonoidAlgebra.single (ofPhaseRing (-phaseRingInvEquiv _ (D.gIndex c))) 1 =
    _ • AddMonoidAlgebra.single (phaseValueInv (phaseValueNeg (ofPhaseRing (D.gIndex c)))) 1
  simp [map_neg]

private theorem fourPhaseB_eq_of_isAmphicheiral_local {D : BasedOrientedGaussCode n}
    (hA : IsAmphicheiral D) :
    fourPhaseB D = mapExponent (phaseValueInv ∘ phaseValueNeg) (fourPhaseB D) := by
  rw [← fourPhaseB_verticalMirror_local]
  exact fourPhaseB_eq_of_reidemeisterEquiv hA

/-- **Example 4.2 (mirror asymmetry of `B`)**:
`B_{fig13}(x, v) ≠ B_{fig13}(x⁻¹, v⁻¹)`. -/
theorem fourPhaseB_exampleFig13_ne_inv_neg :
    fourPhaseB exampleFig13 ≠
      mapExponent (phaseValueInv ∘ phaseValueNeg) (fourPhaseB exampleFig13) := by
  let b1 : PhaseValue := ofPhaseRing (-phaseVar 2 - phaseVar 1 - 1 : PhaseRing 3)
  let b2 : PhaseValue := ofPhaseRing (phaseVar 2 + phaseVar 1 + 1 : PhaseRing 3)
  let b3 : PhaseValue := ofPhaseRing (phaseVar 1 + 1 : PhaseRing 2)
  let b4 : PhaseValue := ofPhaseRing (-phaseVar 1 - 1 : PhaseRing 2)
  have hb1_eq : (-phaseVar 2 - phaseVar 1 - 1 : PhaseRing 3) =
      (-1 : ℤ) • 1 + (-1 : ℤ) • phaseVar 1 + (-1 : ℤ) • phaseVar 2 := by module
  have hb2_eq : (phaseVar 2 + phaseVar 1 + 1 : PhaseRing 3) =
      (1 : ℤ) • 1 + (1 : ℤ) • phaseVar 1 + (1 : ℤ) • phaseVar 2 := by module
  have hb1_coeff : (-phaseVar 2 - phaseVar 1 - 1 : PhaseRing 3).coeff (1 : ZMod 3) ≠ 0 := by
    rw [hb1_eq, coeff_phaseRing3]; decide
  have hb21 : b2 ≠ b1 := phaseRing3_ofPhaseRing_ne_of_coeff_ne (1 : ZMod 3) (by
    rw [hb2_eq, hb1_eq, coeff_phaseRing3, coeff_phaseRing3]; decide)
  have hb31 : b3 ≠ b1 :=
    (ofPhaseRing_ne_of_ne_const (by decide) (phaseRing3_ne_const_of_coeff_one hb1_coeff)).symm
  have hb41 : b4 ≠ b1 :=
    (ofPhaseRing_ne_of_ne_const (by decide) (phaseRing3_ne_const_of_coeff_one hb1_coeff)).symm
  have hinv1 : (phaseValueInv ∘ phaseValueNeg) b1 = b2 := by
    change ofPhaseRing (phaseRingInvEquiv 3 (-(-phaseVar 2 - phaseVar 1 - 1))) = _
    simp only [map_neg, map_sub, phaseRingInvEquiv_phaseVar, map_one, phaseVar_mod3_neg2,
      phaseVar_mod3_neg1]; congr 1; abel
  have hinv2 : (phaseValueInv ∘ phaseValueNeg) b2 = b1 := by
    change ofPhaseRing (phaseRingInvEquiv 3 (-(phaseVar 2 + phaseVar 1 + 1))) = _
    simp only [map_neg, map_add, phaseRingInvEquiv_phaseVar, map_one, phaseVar_mod3_neg2,
      phaseVar_mod3_neg1]; congr 1; abel
  have hinv3 : (phaseValueInv ∘ phaseValueNeg) b3 ≠ b1 :=
    (ofPhaseRing_ne_of_ne_const (by decide) (phaseRing3_ne_const_of_coeff_one hb1_coeff)).symm
  have hinv4 : (phaseValueInv ∘ phaseValueNeg) b4 ≠ b1 :=
    (ofPhaseRing_ne_of_ne_const (by decide) (phaseRing3_ne_const_of_coeff_one hb1_coeff)).symm
  intro heq
  have hc := congrArg (fun p : AddMonoidAlgebra ℤ PhaseValue => p.coeff b1) heq
  rw [fourPhaseB_exampleFig13, map_sub, map_add, map_sub,
    mapExponent_zsmul, mapExponent_zsmul, mapExponent_zsmul, mapExponent_zsmul,
    mapExponent_single, mapExponent_single, mapExponent_single, mapExponent_single,
    hinv1, hinv2] at hc
  change ((3 : ℤ) • AddMonoidAlgebra.single b1 (1 : ℤ) -
      (3 : ℤ) • AddMonoidAlgebra.single b2 (1 : ℤ) +
      (2 : ℤ) • AddMonoidAlgebra.single b3 (1 : ℤ) -
      (2 : ℤ) • AddMonoidAlgebra.single b4 (1 : ℤ)).coeff b1 =
    ((3 : ℤ) • AddMonoidAlgebra.single b2 (1 : ℤ) -
      (3 : ℤ) • AddMonoidAlgebra.single b1 (1 : ℤ) +
      (2 : ℤ) • AddMonoidAlgebra.single ((phaseValueInv ∘ phaseValueNeg) b3) (1 : ℤ) -
      (2 : ℤ) • AddMonoidAlgebra.single ((phaseValueInv ∘ phaseValueNeg) b4) (1 : ℤ)).coeff
        b1 at hc
  simp only [Function.comp_apply] at hinv3 hinv4
  simp [AddMonoidAlgebra.coeff_single, hb21, hb31, hb41, hinv3, hinv4] at hc

/-- **Example 4.2 (chirality)**: `exampleFig13` is genuinely chiral
(`¬ IsAmphicheiral exampleFig13`), proved faithfully via `fourPhaseB` and `Corollary 4.2(1)`. -/
theorem not_isAmphicheiral_exampleFig13 : ¬ IsAmphicheiral exampleFig13 :=
  fun h => fourPhaseB_exampleFig13_ne_inv_neg (fourPhaseB_eq_of_isAmphicheiral_local h)

/-- Non-vacuity witness for `TwoSingularDiagram`, `OneSingularDiagram`, and `exampleFig13`:
non-degenerate planar knotoid diagrams with non-vanishing invariants. -/
theorem vassilievAndExamples_nonvacuous :
    (∃ D : TwoSingularDiagram 6,
      IsPlanarKnotoid D.base ∧ vassilievOrder2Diff fourPhaseB D = 0) ∧
    (∃ D : OneSingularDiagram 2, IsPlanarKnotoid D.resolvePos ∧ IsPlanarKnotoid D.resolveNeg ∧
      vassilievOrder1Diff fourPhaseB D ≠ 0) ∧
    (IsPlanarKnotoid exampleFig13 ∧ fourPhaseB exampleFig13 ≠ 0 ∧ polyF exampleFig13 ≠ 0 ∧
      polyH exampleFig13 ≠ 0 ∧ polyM exampleFig13 ≠ 0) := by
  refine ⟨⟨⟨exampleFig13, 0, 1, by decide⟩, isPlanarKnotoid_exampleFig13,
      fourPhaseB_twoSingular_eq_zero _⟩,
    ⟨⟨singularD0Pos, 1⟩, isPlanarKnotoid_singularD0Pos, isPlanarKnotoid_singularD0Neg,
      fourPhaseB_singularD0_ne_zero⟩,
    isPlanarKnotoid_exampleFig13, ?_, polyF_exampleFig13_ne_zero, polyH_exampleFig13_ne_zero,
    polyM_exampleFig13_ne_zero⟩
  intro h0
  apply polyF_exampleFig13_ne_zero
  rw [← mapExponent_phaseValueEvalOne_fourPhaseB, h0, map_zero]

end Examples

end Papers.arxiv_2606_10362

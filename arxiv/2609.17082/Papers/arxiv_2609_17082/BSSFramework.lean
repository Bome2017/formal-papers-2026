module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manon Blanc, Prateek Dwivedi, Magnus Rahbek
   Dalgaard Hansen, Nutan Limaye, Meena Mahajan, "Tight Lower Bounds for Algebraic Communication
   and Applications", arXiv:2609.17082, https://arxiv.org/abs/2609.17082. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_17082.Framework

import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounded-Time BSS Symbolic Execution and Boundary Containment (§8.1–§8.3, Claim 8.7)

This module formalizes symbolic rational execution of bounded-time BSS computation trees and
protocols, proving **Claim 8.7** (`claim_subset_bss_case`, `main.tex:2495-2499`) under standard Lean
axioms.
-/

public section

namespace Papers.arxiv_2609_17082

open scoped BigOperators Matrix Topology ENNReal
open Set Filter Polynomial MvPolynomial

/-! ### Section 8: Bounded-Time BSS Machines and BSS Lower Bound Framework (`main.tex:2237-2592`) -/

private theorem exists_coprime_reduction_ufd {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] (N : R) {D : R} (hD : D ≠ 0) :
    ∃ g N_red D_red : R,
      g ≠ 0 ∧ D_red ≠ 0 ∧ N = g * N_red ∧ D = g * D_red ∧
      ∀ q : R, Irreducible q → ¬ (q ∣ N_red ∧ q ∣ D_red) := by
  classical
  suffices ∀ k : ℕ, ∀ (N₀ D₀ : R), D₀ ≠ 0 → (UniqueFactorizationMonoid.factors D₀).card ≤ k →
      ∃ g N_red D_red : R,
        g ≠ 0 ∧ D_red ≠ 0 ∧ N₀ = g * N_red ∧ D₀ = g * D_red ∧
        ∀ q : R, Irreducible q → ¬ (q ∣ N_red ∧ q ∣ D_red) by
    exact this (UniqueFactorizationMonoid.factors D).card N D hD le_rfl
  intro k
  induction k with
  | zero =>
    intro N₀ D₀ hD₀ hcard
    rw [Nat.le_zero, Multiset.card_eq_zero] at hcard
    have hunit : IsUnit D₀ := by
      have ha := UniqueFactorizationMonoid.factors_prod hD₀
      rw [hcard, Multiset.prod_zero] at ha
      rcases ha with ⟨u, hu⟩
      rw [← hu, one_mul]
      exact u.isUnit
    refine ⟨1, N₀, D₀, one_ne_zero, hD₀, (one_mul N₀).symm, (one_mul D₀).symm,
      fun q hq ⟨_, hqD⟩ ↦ hq.not_isUnit (isUnit_of_dvd_unit hqD hunit)⟩
  | succ k ih =>
    intro N₀ D₀ hD₀ hcard
    by_cases hcom : ∃ p : R, Irreducible p ∧ p ∣ N₀ ∧ p ∣ D₀
    · obtain ⟨p, hp, ⟨N₁, hN₁⟩, ⟨D₁, hD₁⟩⟩ := hcom
      have hD₁_ne : D₁ ≠ 0 := fun h0 ↦ hD₀ (by rw [hD₁, h0, mul_zero])
      have hfac := UniqueFactorizationMonoid.factors_mul hp.ne_zero hD₁_ne
      rw [← hD₁] at hfac
      have hp_card := UniqueFactorizationMonoid.card_factors_of_irreducible hp
      have hcard_eq : (UniqueFactorizationMonoid.factors D₀).card =
          1 + (UniqueFactorizationMonoid.factors D₁).card := by
        have := Multiset.card_eq_card_of_rel hfac
        rwa [Multiset.card_add, hp_card] at this
      obtain ⟨g', N_red, D_red, hg', hDr, hN1_eq, hD1_eq, hcop⟩ :=
        ih N₁ D₁ hD₁_ne (by linarith [hcard, hcard_eq])
      refine ⟨p * g', N_red, D_red, mul_ne_zero hp.ne_zero hg', hDr,
        by rw [hN₁, hN1_eq, mul_assoc], by rw [hD₁, hD1_eq, mul_assoc], hcop⟩
    · push Not at hcom
      exact ⟨1, N₀, D₀, one_ne_zero, hD₀, (one_mul N₀).symm, (one_mul D₀).symm,
        fun q hq ⟨hqN, hqD⟩ ↦ hcom q hq hqN hqD⟩

/-- Reduce a bipartite polynomial fraction `(N, D)` over `ℝ[X, Y]` (with `D ≠ 0`) into a common
factor and a coprime reduced pair `(g, N_red, D_red)` satisfying `N = g * N_red` and
`D = g * D_red`, returning `(1, 0, 1)` when `D = 0`. -/
noncomputable def reduceBipartiteFrac {n : ℕ}
    (N D : MvPolynomial (Fin n ⊕ Fin n) ℝ) :
    MvPolynomial (Fin n ⊕ Fin n) ℝ × MvPolynomial (Fin n ⊕ Fin n) ℝ ×
      MvPolynomial (Fin n ⊕ Fin n) ℝ :=
  @dite _ (D ≠ 0) (Classical.propDecidable _)
    (fun hD ↦
      let ex := exists_coprime_reduction_ufd N hD
      (ex.choose, ex.choose_spec.choose, ex.choose_spec.choose_spec.choose))
    (fun _ ↦ (1, 0, 1))

theorem reduceBipartiteFrac_spec {n : ℕ}
    (N : MvPolynomial (Fin n ⊕ Fin n) ℝ) {D : MvPolynomial (Fin n ⊕ Fin n) ℝ} (hD : D ≠ 0) :
    let r := reduceBipartiteFrac N D
    r.1 ≠ 0 ∧ r.2.2 ≠ 0 ∧ N = r.1 * r.2.1 ∧ D = r.1 * r.2.2 ∧
      ∀ q : MvPolynomial (Fin n ⊕ Fin n) ℝ, Irreducible q → ¬ (q ∣ r.2.1 ∧ q ∣ r.2.2) := by
  dsimp only [reduceBipartiteFrac]
  split_ifs
  exact (exists_coprime_reduction_ufd N hD).choose_spec.choose_spec.choose_spec

private def BSSArithOp.applyFrac {R : Type*} [CommRing R] :
    BSSArithOp → R × R → R × R → R × R
  | .add, (n₁, d₁), (n₂, d₂) => (n₁ * d₂ + n₂ * d₁, d₁ * d₂)
  | .sub, (n₁, d₁), (n₂, d₂) => (n₁ * d₂ - n₂ * d₁, d₁ * d₂)
  | .mul, (n₁, d₁), (n₂, d₂) => (n₁ * n₂, d₁ * d₂)
  | .div, (n₁, d₁), (n₂, d₂) => (n₁ * d₂, d₁ * n₂)

/-- Root-to-leaf path in a `BSSTree numRegs` (`main.tex:2262, 2470-2475`). -/
inductive BSSTreePath : ∀ {numRegs : ℕ}, BSSTree numRegs → Type
  | output {numRegs : ℕ} {reg : Fin numRegs} : BSSTreePath (.output reg)
  | compute {numRegs : ℕ} {op : BSSArithOp} {dst s1 s2 : Fin numRegs} {next : BSSTree numRegs}
      (sub : BSSTreePath next) : BSSTreePath (.compute op dst s1 s2 next)
  | branchLt {numRegs : ℕ} {reg : Fin numRegs} {ltC eqC gtC : BSSTree numRegs}
      (sub : BSSTreePath ltC) : BSSTreePath (.branch reg ltC eqC gtC)
  | branchEq {numRegs : ℕ} {reg : Fin numRegs} {ltC eqC gtC : BSSTree numRegs}
      (sub : BSSTreePath eqC) : BSSTreePath (.branch reg ltC eqC gtC)
  | branchGt {numRegs : ℕ} {reg : Fin numRegs} {ltC eqC gtC : BSSTree numRegs}
      (sub : BSSTreePath gtC) : BSSTreePath (.branch reg ltC eqC gtC)

/-- Exhaustive finite list of all root-to-leaf paths in a `BSSTree`. -/
def BSSTreePath.all : ∀ {numRegs : ℕ} (T : BSSTree numRegs), List (BSSTreePath T)
  | _, .output _ => [.output]
  | _, .compute _ _ _ _ next => (BSSTreePath.all next).map .compute
  | _, .branch _ ltC eqC gtC =>
    (BSSTreePath.all ltC).map .branchLt ++
      (BSSTreePath.all eqC).map .branchEq ++
      (BSSTreePath.all gtC).map .branchGt

private theorem BSSTreePath.mem_all :
    ∀ {numRegs : ℕ} {T : BSSTree numRegs} (π : BSSTreePath T), π ∈ BSSTreePath.all T
  | _, .output _, .output => by simp [BSSTreePath.all]
  | _, .compute _ _ _ _ _, .compute sub => by
    simp only [BSSTreePath.all, List.mem_map]
    exact ⟨sub, BSSTreePath.mem_all sub, rfl⟩
  | _, .branch _ _ _ _, .branchLt sub => by
    simp only [BSSTreePath.all, List.mem_append, List.mem_map]
    exact Or.inl (Or.inl ⟨sub, BSSTreePath.mem_all sub, rfl⟩)
  | _, .branch _ _ _ _, .branchEq sub => by
    simp only [BSSTreePath.all, List.mem_append, List.mem_map]
    exact Or.inl (Or.inr ⟨sub, BSSTreePath.mem_all sub, rfl⟩)
  | _, .branch _ _ _ _, .branchGt sub => by
    simp only [BSSTreePath.all, List.mem_append, List.mem_map]
    exact Or.inr ⟨sub, BSSTreePath.mem_all sub, rfl⟩

/-- Unique `BSSTreePath` followed by a real register configuration `regs`. -/
noncomputable def BSSTree.pathOf {numRegs : ℕ} :
    ∀ (T : BSSTree numRegs), (Fin numRegs → ℝ) → BSSTreePath T
  | .output _, _ => .output
  | .compute op dst s1 s2 next, regs =>
    .compute (next.pathOf (Function.update regs dst (op.eval (regs s1) (regs s2))))
  | .branch reg ltC eqC gtC, regs =>
    if regs reg < 0 then .branchLt (ltC.pathOf regs)
    else if regs reg = 0 then .branchEq (eqC.pathOf regs)
    else .branchGt (gtC.pathOf regs)

/-- Symbolic execution of a `BSSTreePath` over a commutative ring `R`, returning `(outFrac,
branchFracs, nonZeroDenoms)` where `branchFracs` collects `(num, den)` at every branch node and
`nonZeroDenoms` collects every division numerator, branch denominator, and output denominator. -/
def BSSTreePath.symExec {R : Type*} [CommRing R] :
    ∀ {numRegs : ℕ} {T : BSSTree numRegs}, BSSTreePath T →
      (Fin numRegs → R × R) → (R × R) × List (R × R) × List R
  | _, .output reg, .output, symRegs => (symRegs reg, [], [(symRegs reg).2])
  | _, .compute op dst s1 s2 _, .compute sub, symRegs =>
    let res := sub.symExec (Function.update symRegs dst (op.applyFrac (symRegs s1) (symRegs s2)))
    match op with
    | .div => (res.1, res.2.1, (symRegs s2).1 :: res.2.2)
    | .add | .sub | .mul => res
  | _, .branch reg _ _ _, .branchLt sub, symRegs =>
    let res := sub.symExec symRegs
    (res.1, symRegs reg :: res.2.1, (symRegs reg).2 :: res.2.2)
  | _, .branch reg _ _ _, .branchEq sub, symRegs =>
    let res := sub.symExec symRegs
    (res.1, symRegs reg :: res.2.1, (symRegs reg).2 :: res.2.2)
  | _, .branch reg _ _ _, .branchGt sub, symRegs =>
    let res := sub.symExec symRegs
    (res.1, symRegs reg :: res.2.1, (symRegs reg).2 :: res.2.2)

private theorem same_strict_sign_div {a b c d : ℝ} (hb : b ≠ 0) (_hd : d ≠ 0)
    (h_b_pos : 0 < b → 0 < d) (h_b_neg : b < 0 → d < 0)
    (ha_ne : a ≠ 0) (h_a_pos : 0 < a → 0 < c) (h_a_neg : a < 0 → c < 0) :
    (a / b < 0 → c / d < 0) ∧ (0 < a / b → 0 < c / d) := by
  rcases lt_or_gt_of_ne ha_ne with ha_lt | ha_gt <;>
    rcases lt_or_gt_of_ne hb with hb_lt | hb_gt
  · have hc_lt := h_a_neg ha_lt
    have hd_lt := h_b_neg hb_lt
    have hab : 0 < a / b := div_pos_of_neg_of_neg ha_lt hb_lt
    have hcd : 0 < c / d := div_pos_of_neg_of_neg hc_lt hd_lt
    exact ⟨fun h ↦ absurd h (not_lt.mpr hab.le), fun _ ↦ hcd⟩
  · have hc_lt := h_a_neg ha_lt
    have hd_gt := h_b_pos hb_gt
    have hab : a / b < 0 := div_neg_of_neg_of_pos ha_lt hb_gt
    have hcd : c / d < 0 := div_neg_of_neg_of_pos hc_lt hd_gt
    exact ⟨fun _ ↦ hcd, fun h ↦ absurd h (not_lt.mpr hab.le)⟩
  · have hc_gt := h_a_pos ha_gt
    have hd_lt := h_b_neg hb_lt
    have hab : a / b < 0 := div_neg_of_pos_of_neg ha_gt hb_lt
    have hcd : c / d < 0 := div_neg_of_pos_of_neg hc_gt hd_lt
    exact ⟨fun _ ↦ hcd, fun h ↦ absurd h (not_lt.mpr hab.le)⟩
  · have hc_gt := h_a_pos ha_gt
    have hd_gt := h_b_pos hb_gt
    have hab : 0 < a / b := div_pos ha_gt hb_gt
    have hcd : 0 < c / d := div_pos hc_gt hd_gt
    exact ⟨fun h ↦ absurd h (not_lt.mpr hab.le), fun _ ↦ hcd⟩

private theorem applyFrac_eval_of_ne_div {R : Type*} [CommRing R] (ψ : R →+* ℝ)
    {op : BSSArithOp} (hop : op ≠ .div) {p₁ p₂ : R × R} {v₁ v₂ : ℝ}
    (hd1 : ψ p₁.2 ≠ 0) (hv1 : v₁ = ψ p₁.1 / ψ p₁.2)
    (hd2 : ψ p₂.2 ≠ 0) (hv2 : v₂ = ψ p₂.1 / ψ p₂.2) :
    ψ (op.applyFrac p₁ p₂).2 ≠ 0 ∧
      op.eval v₁ v₂ = ψ (op.applyFrac p₁ p₂).1 / ψ (op.applyFrac p₁ p₂).2 := by
  cases op with
  | add =>
    simp only [BSSArithOp.applyFrac, BSSArithOp.eval_add, map_add, map_mul, hv1, hv2]
    exact ⟨mul_ne_zero hd1 hd2, by field_simp⟩
  | sub =>
    simp only [BSSArithOp.applyFrac, BSSArithOp.eval_sub, map_sub, map_mul, hv1, hv2]
    exact ⟨mul_ne_zero hd1 hd2, by field_simp⟩
  | mul =>
    simp only [BSSArithOp.applyFrac, BSSArithOp.eval_mul, map_mul, hv1, hv2]
    exact ⟨mul_ne_zero hd1 hd2, by field_simp⟩
  | div => exact absurd rfl hop

/-- Exact evaluation, non-vanishing denominator, and open-neighborhood path-stability invariant for
`BSSTreePath.symExec` along `T.pathOf regs` when `T.noDivByZero regs` holds. -/
private theorem BSSTree.symExec_pathOf_spec {R : Type*} [CommRing R] (φ : R →+* ℝ) :
    ∀ {numRegs : ℕ} (T : BSSTree numRegs) (regs : Fin numRegs → ℝ)
      (symRegs : Fin numRegs → R × R),
      T.noDivByZero regs →
      (∀ r, φ (symRegs r).2 ≠ 0 ∧ regs r = φ (symRegs r).1 / φ (symRegs r).2) →
      let res := (T.pathOf regs).symExec symRegs
      φ res.1.2 ≠ 0 ∧ T.evalRegs regs = φ res.1.1 / φ res.1.2 ∧
        (∀ p ∈ res.2.1, φ p.2 ≠ 0) ∧
        (∀ d ∈ res.2.2, φ d ≠ 0) ∧
        ∀ (ψ : R →+* ℝ) (regs' : Fin numRegs → ℝ),
          (∀ r, ψ (symRegs r).2 ≠ 0 ∧ regs' r = ψ (symRegs r).1 / ψ (symRegs r).2) →
          (∀ d ∈ res.2.2, ψ d ≠ 0) →
          (∀ p ∈ res.2.1,
            (0 < φ p.2 → 0 < ψ p.2) ∧ (φ p.2 < 0 → ψ p.2 < 0) ∧
            (p.1 ≠ 0 → φ p.1 ≠ 0 ∧ (0 < φ p.1 → 0 < ψ p.1) ∧ (φ p.1 < 0 → ψ p.1 < 0))) →
          T.noDivByZero regs' ∧ T.pathOf regs' = T.pathOf regs ∧
            ψ res.1.2 ≠ 0 ∧ T.evalRegs regs' = ψ res.1.1 / ψ res.1.2
  | _, .output reg, regs, symRegs, _, hinv => by
    simp only [BSSTree.pathOf, BSSTreePath.symExec, BSSTree.evalRegs_output]
    exact ⟨(hinv reg).1, (hinv reg).2, by simp, by simp [(hinv reg).1],
      fun ψ regs' hinv' _ _ ↦ ⟨trivial, trivial, (hinv' reg).1, (hinv' reg).2⟩⟩
  | _, .compute op dst s1 s2 next, regs, symRegs, ⟨hdiv, hnext_safe⟩, hinv => by
    let symRegs1 := Function.update symRegs dst (op.applyFrac (symRegs s1) (symRegs s2))
    let regs1 := Function.update regs dst (op.eval (regs s1) (regs s2))
    obtain ⟨hd1, hr1⟩ := hinv s1
    obtain ⟨hd2, hr2⟩ := hinv s2
    have hstep_φ :
        φ (op.applyFrac (symRegs s1) (symRegs s2)).2 ≠ 0 ∧
          op.eval (regs s1) (regs s2) =
            φ (op.applyFrac (symRegs s1) (symRegs s2)).1 /
              φ (op.applyFrac (symRegs s1) (symRegs s2)).2 := by
      by_cases hop : op = .div
      · subst hop
        have hs2_ne : regs s2 ≠ 0 := hdiv rfl
        have hn2_ne : φ (symRegs s2).1 ≠ 0 := fun h0 ↦ hs2_ne (by rw [hr2, h0, zero_div])
        simp only [BSSArithOp.applyFrac, BSSArithOp.eval_div, map_mul, hr1, hr2]
        exact ⟨mul_ne_zero hd1 hn2_ne, by field_simp⟩
      · exact applyFrac_eval_of_ne_div φ hop hd1 hr1 hd2 hr2
    have hinv1 (r : Fin _) :
        φ (symRegs1 r).2 ≠ 0 ∧ regs1 r = φ (symRegs1 r).1 / φ (symRegs1 r).2 := by
      by_cases hrd : r = dst
      · subst hrd; simpa [symRegs1, regs1] using hstep_φ
      · simpa [symRegs1, regs1, hrd] using hinv r
    obtain ⟨hout_d, hout_ev, hbr_d, hdiv_d, hstab⟩ :=
      BSSTree.symExec_pathOf_spec φ next regs1 symRegs1 hnext_safe hinv1
    by_cases hop : op = .div
    · subst hop
      have hn2_φ : φ (symRegs s2).1 ≠ 0 := fun h0 ↦ (hdiv rfl) (by rw [hr2, h0, zero_div])
      simp only [BSSTree.pathOf, BSSTreePath.symExec, BSSTree.evalRegs_compute,
        BSSTree.noDivByZero_compute]
      refine ⟨hout_d, hout_ev, hbr_d, ?_, fun ψ regs' hinv' hdivs' hbrs' ↦ ?_⟩
      · intro d hd
        rcases List.mem_cons.mp hd with rfl | hd_rest
        · exact hn2_φ
        · exact hdiv_d d hd_rest
      · obtain ⟨hd1', hr1'⟩ := hinv' s1
        obtain ⟨hd2', hr2'⟩ := hinv' s2
        have hn2_ψ : ψ (symRegs s2).1 ≠ 0 := hdivs' (symRegs s2).1 List.mem_cons_self
        have hs2'_ne : regs' s2 ≠ 0 := by rw [hr2']; exact div_ne_zero hn2_ψ hd2'
        have hdivs_sub : ∀ d ∈ ((next.pathOf regs1).symExec symRegs1).2.2, ψ d ≠ 0 :=
          fun d hd ↦ hdivs' d (List.mem_cons_of_mem _ hd)
        have hinv_u (r : Fin _) :
            ψ (symRegs1 r).2 ≠ 0 ∧
              Function.update regs' dst (BSSArithOp.div.eval (regs' s1) (regs' s2)) r =
                ψ (symRegs1 r).1 / ψ (symRegs1 r).2 := by
          by_cases hrd : r = dst
          · subst hrd
            simp only [symRegs1, Function.update_self, BSSArithOp.applyFrac, BSSArithOp.eval_div,
              map_mul, hr1', hr2']
            exact ⟨mul_ne_zero hd1' hn2_ψ, by field_simp⟩
          · simpa [symRegs1, hrd] using hinv' r
        obtain ⟨hs_u, hp_u, hd_u, hev_u⟩ := hstab ψ _ hinv_u hdivs_sub hbrs'
        exact ⟨⟨fun _ ↦ hs2'_ne, hs_u⟩, congrArg BSSTreePath.compute hp_u, hd_u, hev_u⟩
    · have hsym_eq :
          ((BSSTree.compute op dst s1 s2 next).pathOf regs).symExec symRegs =
            (next.pathOf regs1).symExec symRegs1 := by
        cases op with
        | add | sub | mul => simp only [BSSTree.pathOf, BSSTreePath.symExec, regs1, symRegs1]
        | div => exact absurd rfl hop
      dsimp only
      rw [hsym_eq]
      simp only [BSSTree.evalRegs_compute, BSSTree.noDivByZero_compute]
      refine ⟨hout_d, hout_ev, hbr_d, hdiv_d, fun ψ regs' hinv' hdivs' hbrs' ↦ ?_⟩
      obtain ⟨hd1', hr1'⟩ := hinv' s1
      obtain ⟨hd2', hr2'⟩ := hinv' s2
      have hinv_u (r : Fin _) :
          ψ (symRegs1 r).2 ≠ 0 ∧
            Function.update regs' dst (op.eval (regs' s1) (regs' s2)) r =
              ψ (symRegs1 r).1 / ψ (symRegs1 r).2 := by
        by_cases hrd : r = dst
        · subst hrd
          simpa [symRegs1] using applyFrac_eval_of_ne_div ψ hop hd1' hr1' hd2' hr2'
        · simpa [symRegs1, hrd] using hinv' r
      obtain ⟨hs_u, hp_u, hd_u, hev_u⟩ := hstab ψ _ hinv_u hdivs' hbrs'
      exact ⟨⟨fun h ↦ absurd h hop, hs_u⟩, congrArg BSSTreePath.compute hp_u, hd_u, hev_u⟩
  | _, .branch reg ltC eqC gtC, regs, symRegs, hsafe, hinv => by
    obtain ⟨hd_reg, hr_reg⟩ := hinv reg
    by_cases hlt : regs reg < 0
    · simp only [BSSTree.noDivByZero_branch, hlt, ↓reduceIte] at hsafe
      obtain ⟨hout_d, hout_ev, hbr_d, hdiv_d, hstab⟩ :=
        BSSTree.symExec_pathOf_spec φ ltC regs symRegs hsafe hinv
      simp only [BSSTree.pathOf, BSSTree.evalRegs_branch, hlt, ↓reduceIte, BSSTreePath.symExec]
      refine ⟨hout_d, hout_ev, ?_, ?_, fun ψ regs' hinv' hdivs' hbrs' ↦ ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp_rest
        · exact hd_reg
        · exact hbr_d p hp_rest
      · intro d hd
        rcases List.mem_cons.mp hd with rfl | hd_rest
        · exact hd_reg
        · exact hdiv_d d hd_rest
      · have hn_ne : (symRegs reg).1 ≠ 0 := by
          intro h0; rw [hr_reg, h0, map_zero, zero_div] at hlt; exact lt_irrefl 0 hlt
        obtain ⟨hb_pos, hb_neg, ha_info⟩ := hbrs' (symRegs reg) List.mem_cons_self
        obtain ⟨ha_ne, ha_pos, ha_neg⟩ := ha_info hn_ne
        obtain ⟨hd_reg', hr_reg'⟩ := hinv' reg
        have hlt' : regs' reg < 0 := by
          rw [hr_reg']
          exact (same_strict_sign_div hd_reg hd_reg' hb_pos hb_neg ha_ne ha_pos ha_neg).1
            (hr_reg ▸ hlt)
        obtain ⟨hs_u, hp_u, hd_u, hev_u⟩ := hstab ψ regs' hinv'
          (fun d hd ↦ hdivs' d (List.mem_cons_of_mem _ hd))
          (fun p hp ↦ hbrs' p (List.mem_cons_of_mem _ hp))
        simp only [BSSTree.noDivByZero_branch, hlt', ↓reduceIte]
        exact ⟨hs_u, congrArg BSSTreePath.branchLt hp_u, hd_u, hev_u⟩
    · by_cases heq0 : regs reg = 0
      · simp only [BSSTree.noDivByZero_branch, hlt, ↓reduceIte] at hsafe
        simp only [heq0, ↓reduceIte] at hsafe
        obtain ⟨hout_d, hout_ev, hbr_d, hdiv_d, hstab⟩ :=
          BSSTree.symExec_pathOf_spec φ eqC regs symRegs hsafe hinv
        simp only [BSSTree.pathOf, BSSTree.evalRegs_branch, hlt, ↓reduceIte]
        simp only [heq0, ↓reduceIte, BSSTreePath.symExec]
        refine ⟨hout_d, hout_ev, ?_, ?_, fun ψ regs' hinv' hdivs' hbrs' ↦ ?_⟩
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp_rest
          · exact hd_reg
          · exact hbr_d p hp_rest
        · intro d hd
          rcases List.mem_cons.mp hd with rfl | hd_rest
          · exact hd_reg
          · exact hdiv_d d hd_rest
        · obtain ⟨_, hr_reg'⟩ := hinv' reg
          have heq0' : regs' reg = 0 := by
            by_cases hn0 : (symRegs reg).1 = 0
            · rw [hr_reg', hn0, map_zero, zero_div]
            · exfalso
              obtain ⟨_, _, ha_info⟩ := hbrs' (symRegs reg) List.mem_cons_self
              have hφ_ne := (ha_info hn0).1
              have hφ0 : φ (symRegs reg).1 = 0 := by
                have := hr_reg.symm.trans heq0
                exact (div_eq_zero_iff.mp this).resolve_right hd_reg
              exact hφ_ne hφ0
          have hnlt' : ¬ regs' reg < 0 := by rw [heq0']; exact lt_irrefl 0
          obtain ⟨hs_u, hp_u, hd_u, hev_u⟩ := hstab ψ regs' hinv'
            (fun d hd ↦ hdivs' d (List.mem_cons_of_mem _ hd))
            (fun p hp ↦ hbrs' p (List.mem_cons_of_mem _ hp))
          simp only [BSSTree.noDivByZero_branch, hnlt', ↓reduceIte]
          simp only [heq0', ↓reduceIte]
          exact ⟨hs_u, congrArg BSSTreePath.branchEq hp_u, hd_u, hev_u⟩
      · have hgt : 0 < regs reg := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq0)
        simp only [BSSTree.noDivByZero_branch, hlt, ↓reduceIte] at hsafe
        simp only [heq0, ↓reduceIte] at hsafe
        obtain ⟨hout_d, hout_ev, hbr_d, hdiv_d, hstab⟩ :=
          BSSTree.symExec_pathOf_spec φ gtC regs symRegs hsafe hinv
        simp only [BSSTree.pathOf, BSSTree.evalRegs_branch, hlt, ↓reduceIte]
        simp only [heq0, ↓reduceIte, BSSTreePath.symExec]
        refine ⟨hout_d, hout_ev, ?_, ?_, fun ψ regs' hinv' hdivs' hbrs' ↦ ?_⟩
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp_rest
          · exact hd_reg
          · exact hbr_d p hp_rest
        · intro d hd
          rcases List.mem_cons.mp hd with rfl | hd_rest
          · exact hd_reg
          · exact hdiv_d d hd_rest
        · have hn_ne : (symRegs reg).1 ≠ 0 := by
            intro h0; rw [hr_reg, h0, map_zero, zero_div] at hgt; exact lt_irrefl 0 hgt
          obtain ⟨hb_pos, hb_neg, ha_info⟩ := hbrs' (symRegs reg) List.mem_cons_self
          obtain ⟨ha_ne, ha_pos, ha_neg⟩ := ha_info hn_ne
          obtain ⟨hd_reg', hr_reg'⟩ := hinv' reg
          have hgt' : 0 < regs' reg := by
            rw [hr_reg']
            exact (same_strict_sign_div hd_reg hd_reg' hb_pos hb_neg ha_ne ha_pos ha_neg).2
              (hr_reg ▸ hgt)
          have hnlt' : ¬ regs' reg < 0 := not_lt.mpr hgt'.le
          have hneq0' : regs' reg ≠ 0 := ne_of_gt hgt'
          obtain ⟨hs_u, hp_u, hd_u, hev_u⟩ := hstab ψ regs' hinv'
            (fun d hd ↦ hdivs' d (List.mem_cons_of_mem _ hd))
            (fun p hp ↦ hbrs' p (List.mem_cons_of_mem _ hp))
          simp only [BSSTree.noDivByZero_branch, hnlt', ↓reduceIte]
          simp only [hneq0', ↓reduceIte]
          exact ⟨hs_u, congrArg BSSTreePath.branchGt hp_u, hd_u, hev_u⟩

private theorem applyFrac_hom_of_ne_div {R₁ R₂ K : Type*} [CommRing R₁] [CommRing R₂] [Field K]
    (ev : R₁ →+* K) (ι : R₂ →+* K) {op : BSSArithOp} (hop : op ≠ .div)
    {p₁ p₂ : R₁ × R₁} {q₁ q₂ : R₂ × R₂}
    (he1 : ev p₁.2 ≠ 0) (hi1 : ι q₁.2 ≠ 0) (hq1 : ev p₁.1 / ev p₁.2 = ι q₁.1 / ι q₁.2)
    (he2 : ev p₂.2 ≠ 0) (hi2 : ι q₂.2 ≠ 0) (hq2 : ev p₂.1 / ev p₂.2 = ι q₂.1 / ι q₂.2) :
    ev (op.applyFrac p₁ p₂).2 ≠ 0 ∧ ι (op.applyFrac q₁ q₂).2 ≠ 0 ∧
      ev (op.applyFrac p₁ p₂).1 / ev (op.applyFrac p₁ p₂).2 =
        ι (op.applyFrac q₁ q₂).1 / ι (op.applyFrac q₁ q₂).2 := by
  cases op with
  | add =>
    simp only [BSSArithOp.applyFrac, map_add, map_mul]
    refine ⟨mul_ne_zero he1 he2, mul_ne_zero hi1 hi2, ?_⟩
    rw [show (ev p₁.1 * ev p₂.2 + ev p₂.1 * ev p₁.2) / (ev p₁.2 * ev p₂.2) =
      ev p₁.1 / ev p₁.2 + ev p₂.1 / ev p₂.2 by field_simp, hq1, hq2]
    field_simp
  | sub =>
    simp only [BSSArithOp.applyFrac, map_sub, map_mul]
    refine ⟨mul_ne_zero he1 he2, mul_ne_zero hi1 hi2, ?_⟩
    rw [show (ev p₁.1 * ev p₂.2 - ev p₂.1 * ev p₁.2) / (ev p₁.2 * ev p₂.2) =
      ev p₁.1 / ev p₁.2 - ev p₂.1 / ev p₂.2 by field_simp, hq1, hq2]
    field_simp
  | mul =>
    simp only [BSSArithOp.applyFrac, map_mul]
    refine ⟨mul_ne_zero he1 he2, mul_ne_zero hi1 hi2, ?_⟩
    rw [mul_div_mul_comm, hq1, hq2, mul_div_mul_comm]
  | div => exact absurd rfl hop

/-- Homomorphism compatibility for `BSSTreePath.symExec`: if `ev : R₁ →+* K` and `ι : R₂ →+* K`
map into a field `K` and agree as fractions on initial registers, while along `π` all `R₂`
denominators in `res₂.2.2` map to nonzero elements of `K`, then `ev` of every `R₁` denominator is
nonzero in `K` and every branch/output fraction agrees in `K`! -/
private theorem BSSTreePath.symExec_hom_eq {R₁ R₂ K : Type*} [CommRing R₁] [CommRing R₂]
    [Field K] (ev : R₁ →+* K) (ι : R₂ →+* K) :
    ∀ {numRegs : ℕ} {T : BSSTree numRegs} (π : BSSTreePath T)
      (regs₁ : Fin numRegs → R₁ × R₁) (regs₂ : Fin numRegs → R₂ × R₂),
      (∀ r, ev (regs₁ r).2 ≠ 0 ∧ ι (regs₂ r).2 ≠ 0 ∧
        ev (regs₁ r).1 / ev (regs₁ r).2 = ι (regs₂ r).1 / ι (regs₂ r).2) →
      (∀ d ∈ (π.symExec regs₂).2.2, ι d ≠ 0) →
      (∀ pair ∈ (π.symExec regs₁).2.1.zip (π.symExec regs₂).2.1,
        ev pair.1.2 ≠ 0 ∧ ι pair.2.2 ≠ 0 ∧
          ev pair.1.1 / ev pair.1.2 = ι pair.2.1 / ι pair.2.2) ∧
      (π.symExec regs₁).2.1.length = (π.symExec regs₂).2.1.length ∧
      ev (π.symExec regs₁).1.2 ≠ 0 ∧ ι (π.symExec regs₂).1.2 ≠ 0 ∧
      ev (π.symExec regs₁).1.1 / ev (π.symExec regs₁).1.2 =
        ι (π.symExec regs₂).1.1 / ι (π.symExec regs₂).1.2
  | _, .output reg, .output, regs₁, regs₂, hinit, _ => by
    obtain ⟨h1, h2, h3⟩ := hinit reg
    simp only [BSSTreePath.symExec]
    exact ⟨by simp, rfl, h1, h2, h3⟩
  | _, .compute op dst s1 s2 _, .compute sub, regs₁, regs₂, hinit, hdivs => by
    obtain ⟨he1, hi1, hq1⟩ := hinit s1
    obtain ⟨he2, hi2, hq2⟩ := hinit s2
    by_cases hop : op = .div
    · subst hop
      have hin2 : ι (regs₂ s2).1 ≠ 0 := hdivs _ (by simp [BSSTreePath.symExec])
      have hq2_ne : ev (regs₁ s2).1 / ev (regs₁ s2).2 ≠ 0 := by
        rw [hq2]; exact div_ne_zero hin2 hi2
      have hen2 : ev (regs₁ s2).1 ≠ 0 := fun h0 ↦ hq2_ne (by rw [h0, zero_div])
      have hdivs_sub : ∀ d ∈ (sub.symExec (Function.update regs₂ dst
          (BSSArithOp.div.applyFrac (regs₂ s1) (regs₂ s2)))).2.2, ι d ≠ 0 :=
        fun d hd ↦ hdivs d (by simp [BSSTreePath.symExec, hd])
      have hinit' (r : Fin _) :
          ev (Function.update regs₁ dst (BSSArithOp.div.applyFrac (regs₁ s1) (regs₁ s2)) r).2 ≠ 0 ∧
          ι (Function.update regs₂ dst (BSSArithOp.div.applyFrac (regs₂ s1) (regs₂ s2)) r).2 ≠ 0 ∧
          ev (Function.update regs₁ dst (BSSArithOp.div.applyFrac (regs₁ s1) (regs₁ s2)) r).1 /
            ev (Function.update regs₁ dst (BSSArithOp.div.applyFrac (regs₁ s1) (regs₁ s2)) r).2 =
          ι (Function.update regs₂ dst (BSSArithOp.div.applyFrac (regs₂ s1) (regs₂ s2)) r).1 /
            ι (Function.update regs₂ dst (BSSArithOp.div.applyFrac (regs₂ s1) (regs₂ s2)) r).2 := by
        by_cases hrd : r = dst
        · subst hrd
          simp only [Function.update_self, BSSArithOp.applyFrac, map_mul]
          refine ⟨mul_ne_zero he1 hen2, mul_ne_zero hi1 hin2, ?_⟩
          rw [show (ev (regs₁ s1).1 * ev (regs₁ s2).2) / (ev (regs₁ s1).2 * ev (regs₁ s2).1) =
            (ev (regs₁ s1).1 / ev (regs₁ s1).2) / (ev (regs₁ s2).1 / ev (regs₁ s2).2) by
              field_simp,
            hq1, hq2]
          field_simp
        · simpa [hrd] using hinit r
      simp only [BSSTreePath.symExec]
      exact BSSTreePath.symExec_hom_eq ev ι sub _ _ hinit' hdivs_sub
    · let u₁ := Function.update regs₁ dst (op.applyFrac (regs₁ s1) (regs₁ s2))
      let u₂ := Function.update regs₂ dst (op.applyFrac (regs₂ s1) (regs₂ s2))
      have hsym₁ :
          (BSSTreePath.compute (op := op) (dst := dst) (s1 := s1) (s2 := s2) sub).symExec regs₁ =
            sub.symExec u₁ := by
        cases op with
        | add | sub | mul => simp only [BSSTreePath.symExec, u₁]
        | div => exact absurd rfl hop
      have hsym₂ :
          (BSSTreePath.compute (op := op) (dst := dst) (s1 := s1) (s2 := s2) sub).symExec regs₂ =
            sub.symExec u₂ := by
        cases op with
        | add | sub | mul => simp only [BSSTreePath.symExec, u₂]
        | div => exact absurd rfl hop
      rw [hsym₁, hsym₂]
      rw [hsym₂] at hdivs
      have hinit' (r : Fin _) :
          ev (u₁ r).2 ≠ 0 ∧ ι (u₂ r).2 ≠ 0 ∧
            ev (u₁ r).1 / ev (u₁ r).2 = ι (u₂ r).1 / ι (u₂ r).2 := by
        by_cases hrd : r = dst
        · subst hrd
          simpa [u₁, u₂] using applyFrac_hom_of_ne_div ev ι hop he1 hi1 hq1 he2 hi2 hq2
        · simpa [u₁, u₂, hrd] using hinit r
      exact BSSTreePath.symExec_hom_eq ev ι sub u₁ u₂ hinit' hdivs
  | _, .branch reg _ _ _, .branchLt sub, regs₁, regs₂, hinit, hdivs => by
    obtain ⟨hz, hlen, ho1, ho2, ho3⟩ := BSSTreePath.symExec_hom_eq ev ι sub regs₁ regs₂ hinit
      (fun d hd ↦ hdivs d (by simp [BSSTreePath.symExec, hd]))
    simp only [BSSTreePath.symExec]
    refine ⟨?_, by simp [hlen], ho1, ho2, ho3⟩
    intro pair hp
    simp only [List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp_rest
    · exact hinit reg
    · exact hz pair hp_rest
  | _, .branch reg _ _ _, .branchEq sub, regs₁, regs₂, hinit, hdivs => by
    obtain ⟨hz, hlen, ho1, ho2, ho3⟩ := BSSTreePath.symExec_hom_eq ev ι sub regs₁ regs₂ hinit
      (fun d hd ↦ hdivs d (by simp [BSSTreePath.symExec, hd]))
    simp only [BSSTreePath.symExec]
    refine ⟨?_, by simp [hlen], ho1, ho2, ho3⟩
    intro pair hp
    simp only [List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp_rest
    · exact hinit reg
    · exact hz pair hp_rest
  | _, .branch reg _ _ _, .branchGt sub, regs₁, regs₂, hinit, hdivs => by
    obtain ⟨hz, hlen, ho1, ho2, ho3⟩ := BSSTreePath.symExec_hom_eq ev ι sub regs₁ regs₂ hinit
      (fun d hd ↦ hdivs d (by simp [BSSTreePath.symExec, hd]))
    simp only [BSSTreePath.symExec]
    refine ⟨?_, by simp [hlen], ho1, ho2, ho3⟩
    intro pair hp
    simp only [List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp_rest
    · exact hinit reg
    · exact hz pair hp_rest

/-- Symbolic initial register state of `M : BSSMachine m` over `MvPolynomial (Fin m) ℝ`. -/
private noncomputable def BSSMachine.symInitRegs {m : ℕ} (M : BSSMachine m) :
    Fin (m + M.numAux) → MvPolynomial (Fin m) ℝ × MvPolynomial (Fin m) ℝ :=
  Fin.append (fun i ↦ (MvPolynomial.X i, 1)) (fun k ↦ (MvPolynomial.C (M.initAux k), 1))

private theorem BSSMachine.symInitRegs_spec {m : ℕ} (M : BSSMachine m) (x : Fin m → ℝ)
    (r : Fin (m + M.numAux)) :
    MvPolynomial.eval x (M.symInitRegs r).2 ≠ 0 ∧
      M.initRegs x r = MvPolynomial.eval x (M.symInitRegs r).1 /
        MvPolynomial.eval x (M.symInitRegs r).2 := by
  refine Fin.addCases (m := m) (n := M.numAux) (fun i ↦ ?_) (fun k ↦ ?_) r
  · simp [BSSMachine.symInitRegs]
  · simp [BSSMachine.symInitRegs]

/-- Chronological bipartite rational transcript prefix of length `m = r₁ + r₂` (§8.3). -/
structure BSSRatPrefix (n m : ℕ) where
  /-- Number of Alice rational messages in the prefix. -/
  r₁ : ℕ
  /-- Number of Bob rational messages in the prefix. -/
  r₂ : ℕ
  /-- Prefix length identity `r₁ + r₂ = m`. -/
  sum_eq : r₁ + r₂ = m
  /-- Alice's unreduced message fractions in `ℝ[X] × ℝ[X]`. -/
  aPair : Fin r₁ → MvPolynomial (Fin n) ℝ × MvPolynomial (Fin n) ℝ
  /-- Bob's unreduced message fractions in `ℝ[Y] × ℝ[Y]`. -/
  bPair : Fin r₂ → MvPolynomial (Fin n) ℝ × MvPolynomial (Fin n) ℝ
  /-- Chronological index routing into `Fin r₁ ⊕ Fin r₂`. -/
  idx : Fin m → Fin r₁ ⊕ Fin r₂

/-- Empty `BSSRatPrefix` at the root (`m = 0`). -/
@[expose] def BSSRatPrefix.empty (n : ℕ) : BSSRatPrefix n 0 where
  r₁ := 0
  r₂ := 0
  sum_eq := rfl
  aPair := Fin.elim0
  bPair := Fin.elim0
  idx := Fin.elim0

/-- Append a party's rational message fraction to a `BSSRatPrefix`. -/
def BSSRatPrefix.snoc {n m : ℕ} (pref : BSSRatPrefix n m) (sp : Party)
    (msgPair : MvPolynomial (Fin n) ℝ × MvPolynomial (Fin n) ℝ) :
    BSSRatPrefix n (m + 1) :=
  match sp with
  | .alice =>
    { r₁ := pref.r₁ + 1
      r₂ := pref.r₂
      sum_eq := by have := pref.sum_eq; omega
      aPair := Fin.snoc pref.aPair msgPair
      bPair := pref.bPair
      idx := Fin.snoc
        (fun k ↦ match pref.idx k with
          | Sum.inl i => Sum.inl i.castSucc
          | Sum.inr j => Sum.inr j)
        (Sum.inl (Fin.last pref.r₁)) }
  | .bob =>
    { r₁ := pref.r₁
      r₂ := pref.r₂ + 1
      sum_eq := by have := pref.sum_eq; omega
      aPair := pref.aPair
      bPair := Fin.snoc pref.bPair msgPair
      idx := Fin.snoc
        (fun k ↦ match pref.idx k with
          | Sum.inl i => Sum.inl i
          | Sum.inr j => Sum.inr j.castSucc)
        (Sum.inr (Fin.last pref.r₂)) }

/-- Bipartite unreduced fraction tuple `Fin m → ℝ[X, Y] × ℝ[X, Y]` of `pref`. -/
noncomputable def BSSRatPrefix.xyTuple {n m : ℕ} (pref : BSSRatPrefix n m) :
    Fin m → MvPolynomial (Fin n ⊕ Fin n) ℝ × MvPolynomial (Fin n ⊕ Fin n) ℝ :=
  fun k ↦ Sum.elim
    (fun i ↦ (MvPolynomial.rename Sum.inl (pref.aPair i).1,
      MvPolynomial.rename Sum.inl (pref.aPair i).2))
    (fun j ↦ (MvPolynomial.rename Sum.inr (pref.bPair j).1,
      MvPolynomial.rename Sum.inr (pref.bPair j).2))
    (pref.idx k)

private theorem BSSRatPrefix.xyTuple_snoc_castSucc {n m : ℕ} (pref : BSSRatPrefix n m)
    (sp : Party) (msgPair : MvPolynomial (Fin n) ℝ × MvPolynomial (Fin n) ℝ) (k : Fin m) :
    (pref.snoc sp msgPair).xyTuple k.castSucc = pref.xyTuple k := by
  cases sp <;> rcases hidx : pref.idx k with i | j <;>
    simp [BSSRatPrefix.snoc, BSSRatPrefix.xyTuple, hidx]

private theorem BSSRatPrefix.xyTuple_snoc_last {n m : ℕ} (pref : BSSRatPrefix n m)
    (sp : Party) (msgPair : MvPolynomial (Fin n) ℝ × MvPolynomial (Fin n) ℝ) :
    (pref.snoc sp msgPair).xyTuple (Fin.last m) =
      match sp with
      | .alice => (MvPolynomial.rename Sum.inl msgPair.1, MvPolynomial.rename Sum.inl msgPair.2)
      | .bob => (MvPolynomial.rename Sum.inr msgPair.1, MvPolynomial.rename Sum.inr msgPair.2) := by
  cases sp <;> simp [BSSRatPrefix.snoc, BSSRatPrefix.xyTuple]

/-- Alice's rational messages in `FractionRing (MvPolynomial (Fin n) ℝ)`. -/
noncomputable def BSSRatPrefix.aRat {n m : ℕ} (pref : BSSRatPrefix n m) :
    Fin pref.r₁ → FractionRing (MvPolynomial (Fin n) ℝ) :=
  fun i ↦ algebraMap _ _ (pref.aPair i).1 / algebraMap _ _ (pref.aPair i).2

/-- Bob's rational messages in `FractionRing (MvPolynomial (Fin n) ℝ)`. -/
noncomputable def BSSRatPrefix.bRat {n m : ℕ} (pref : BSSRatPrefix n m) :
    Fin pref.r₂ → FractionRing (MvPolynomial (Fin n) ℝ) :=
  fun j ↦ algebraMap _ _ (pref.bPair j).1 / algebraMap _ _ (pref.bPair j).2

/-- Complete trace $\tau$ of a `BSSProtocolTree` (`main.tex:2470-2476`): an outer root-to-leaf path
together with computation paths through every encountered party message machine and referee
transcript-testing machine. -/
inductive BSSOuterTrace {n : ℕ} : ∀ {m : ℕ}, BSSProtocolTree n m → Type
  | leaf {m : ℕ} {acc : Bool} : BSSOuterTrace (.leaf (m := m) acc)
  | nodeLt {m : ℕ} {sp : Party} {msg : BSSMachine n} {test : BSSMachine (m + 1)}
      {ltC eqC gtC : BSSProtocolTree n (m + 1)}
      (msgPath : BSSTreePath msg.tree) (testPath : BSSTreePath test.tree)
      (sub : BSSOuterTrace ltC) :
      BSSOuterTrace (.node sp msg test ltC eqC gtC)
  | nodeEq {m : ℕ} {sp : Party} {msg : BSSMachine n} {test : BSSMachine (m + 1)}
      {ltC eqC gtC : BSSProtocolTree n (m + 1)}
      (msgPath : BSSTreePath msg.tree) (testPath : BSSTreePath test.tree)
      (sub : BSSOuterTrace eqC) :
      BSSOuterTrace (.node sp msg test ltC eqC gtC)
  | nodeGt {m : ℕ} {sp : Party} {msg : BSSMachine n} {test : BSSMachine (m + 1)}
      {ltC eqC gtC : BSSProtocolTree n (m + 1)}
      (msgPath : BSSTreePath msg.tree) (testPath : BSSTreePath test.tree)
      (sub : BSSOuterTrace gtC) :
      BSSOuterTrace (.node sp msg test ltC eqC gtC)

/-- Exhaustive finite list of all `BSSOuterTrace`s of a `BSSProtocolTree` (`main.tex:2493`). -/
def BSSOuterTrace.all {n : ℕ} : ∀ {m : ℕ} (T : BSSProtocolTree n m), List (BSSOuterTrace T)
  | _, .leaf _ => [.leaf]
  | _, .node _ msg test ltC eqC gtC =>
    (BSSTreePath.all msg.tree).flatMap fun mp ↦
      (BSSTreePath.all test.tree).flatMap fun tp ↦
        (BSSOuterTrace.all ltC).map (BSSOuterTrace.nodeLt mp tp) ++
          (BSSOuterTrace.all eqC).map (BSSOuterTrace.nodeEq mp tp) ++
          (BSSOuterTrace.all gtC).map (BSSOuterTrace.nodeGt mp tp)

theorem BSSOuterTrace.mem_all {n : ℕ} :
    ∀ {m : ℕ} {T : BSSProtocolTree n m} (τ : BSSOuterTrace T), τ ∈ BSSOuterTrace.all T
  | _, .leaf _, .leaf => List.mem_singleton_self _
  | _, .node _ _ _ _ _ _, .nodeLt mp tp sub => by
    simp only [BSSOuterTrace.all, List.mem_flatMap, List.mem_append, List.mem_map]
    exact ⟨mp, BSSTreePath.mem_all mp, tp, BSSTreePath.mem_all tp,
      Or.inl (Or.inl ⟨sub, BSSOuterTrace.mem_all sub, rfl⟩)⟩
  | _, .node _ _ _ _ _ _, .nodeEq mp tp sub => by
    simp only [BSSOuterTrace.all, List.mem_flatMap, List.mem_append, List.mem_map]
    exact ⟨mp, BSSTreePath.mem_all mp, tp, BSSTreePath.mem_all tp,
      Or.inl (Or.inr ⟨sub, BSSOuterTrace.mem_all sub, rfl⟩)⟩
  | _, .node _ _ _ _ _ _, .nodeGt mp tp sub => by
    simp only [BSSOuterTrace.all, List.mem_flatMap, List.mem_append, List.mem_map]
    exact ⟨mp, BSSTreePath.mem_all mp, tp, BSSTreePath.mem_all tp,
      Or.inr ⟨sub, BSSOuterTrace.mem_all sub, rfl⟩⟩

/-- Unique `BSSOuterTrace` followed from transcript prefix `tr` on input `u`. -/
noncomputable def BSSProtocolTree.traceOf {n : ℕ} :
    ∀ {m : ℕ} (T : BSSProtocolTree n m), (Fin m → ℝ) → (Fin n → ℝ) × (Fin n → ℝ) →
      BSSOuterTrace T
  | _, .leaf _, _, _ => .leaf
  | _, .node sp msg test ltC eqC gtC, tr, u =>
    let partyIn := match sp with | .alice => u.1 | .bob => u.2
    let mp := msg.tree.pathOf (msg.initRegs partyIn)
    let h := msg.eval partyIn
    let tr' := Fin.snoc tr h
    let tp := test.tree.pathOf (test.initRegs tr')
    let tval := test.eval tr'
    if tval < 0 then .nodeLt mp tp (ltC.traceOf tr' u)
    else if tval = 0 then .nodeEq mp tp (eqC.traceOf tr' u)
    else .nodeGt mp tp (gtC.traceOf tr' u)

/-- Unique trace $\tau_C(u)$ followed by input $u \in \mathbb{R}^n \times \mathbb{R}^n$ in a
deterministic BSS protocol `C` (`main.tex:2503`). -/
@[expose] noncomputable def BSSDetProtocol.traceOf {n : ℕ} (C : BSSDetProtocol n)
    (u : (Fin n → ℝ) × (Fin n → ℝ)) : BSSOuterTrace C.tree :=
  C.tree.traceOf Fin.elim0 u

/-- Set $\mathrm{Tr}(C)$ of **realizable traces** of `C` (`main.tex:2464, 2476`). -/
@[expose] def BSSDetProtocol.RealizableTrace {n : ℕ} (C : BSSDetProtocol n) :
    Set (BSSOuterTrace C.tree) :=
  {τ | ∃ u : (Fin n → ℝ) × (Fin n → ℝ), C.traceOf u = τ}

/-- Symbolic execution of an outer trace `τ : BSSOuterTrace T` from `pref : BSSRatPrefix n m`,
returning `(branchTests, nonZeroDenoms)` where `branchTests` collects every unreduced `(num, den)`
branch test (party internal branches, referee internal branches, and the outer node's referee
output test!) and `nonZeroDenoms` collects all safety denominators. -/
noncomputable def BSSOuterTrace.symExec {n : ℕ} :
    ∀ {m : ℕ} {T : BSSProtocolTree n m}, BSSOuterTrace T → BSSRatPrefix n m →
      List (MvPolynomial (Fin n ⊕ Fin n) ℝ × MvPolynomial (Fin n ⊕ Fin n) ℝ) ×
        List (MvPolynomial (Fin n ⊕ Fin n) ℝ)
  | _, .leaf _, .leaf, _ => ([], [])
  | m, .node sp msg test _ _ _, .nodeLt mp tp sub, pref =>
    let msgRes := mp.symExec msg.symInitRegs
    let ren : MvPolynomial (Fin n) ℝ →+* MvPolynomial (Fin n ⊕ Fin n) ℝ :=
      match sp with
      | .alice => (MvPolynomial.rename Sum.inl).toRingHom
      | .bob => (MvPolynomial.rename Sum.inr).toRingHom
    let msgBranches := msgRes.2.1.map fun p ↦ (ren p.1, ren p.2)
    let msgDivs := msgRes.2.2.map ren
    let pref' := pref.snoc sp msgRes.1
    let testInitXY : Fin ((m + 1) + test.numAux) →
        MvPolynomial (Fin n ⊕ Fin n) ℝ × MvPolynomial (Fin n ⊕ Fin n) ℝ :=
      Fin.append pref'.xyTuple (fun k ↦ (MvPolynomial.C (test.initAux k), 1))
    let testRes := tp.symExec testInitXY
    let subRes := sub.symExec pref'
    (msgBranches ++ testRes.2.1 ++ [testRes.1] ++ subRes.1,
      msgDivs ++ testRes.2.2 ++ subRes.2)
  | m, .node sp msg test _ _ _, .nodeEq mp tp sub, pref =>
    let msgRes := mp.symExec msg.symInitRegs
    let ren : MvPolynomial (Fin n) ℝ →+* MvPolynomial (Fin n ⊕ Fin n) ℝ :=
      match sp with
      | .alice => (MvPolynomial.rename Sum.inl).toRingHom
      | .bob => (MvPolynomial.rename Sum.inr).toRingHom
    let msgBranches := msgRes.2.1.map fun p ↦ (ren p.1, ren p.2)
    let msgDivs := msgRes.2.2.map ren
    let pref' := pref.snoc sp msgRes.1
    let testInitXY : Fin ((m + 1) + test.numAux) →
        MvPolynomial (Fin n ⊕ Fin n) ℝ × MvPolynomial (Fin n ⊕ Fin n) ℝ :=
      Fin.append pref'.xyTuple (fun k ↦ (MvPolynomial.C (test.initAux k), 1))
    let testRes := tp.symExec testInitXY
    let subRes := sub.symExec pref'
    (msgBranches ++ testRes.2.1 ++ [testRes.1] ++ subRes.1,
      msgDivs ++ testRes.2.2 ++ subRes.2)
  | m, .node sp msg test _ _ _, .nodeGt mp tp sub, pref =>
    let msgRes := mp.symExec msg.symInitRegs
    let ren : MvPolynomial (Fin n) ℝ →+* MvPolynomial (Fin n ⊕ Fin n) ℝ :=
      match sp with
      | .alice => (MvPolynomial.rename Sum.inl).toRingHom
      | .bob => (MvPolynomial.rename Sum.inr).toRingHom
    let msgBranches := msgRes.2.1.map fun p ↦ (ren p.1, ren p.2)
    let msgDivs := msgRes.2.2.map ren
    let pref' := pref.snoc sp msgRes.1
    let testInitXY : Fin ((m + 1) + test.numAux) →
        MvPolynomial (Fin n ⊕ Fin n) ℝ × MvPolynomial (Fin n ⊕ Fin n) ℝ :=
      Fin.append pref'.xyTuple (fun k ↦ (MvPolynomial.C (test.initAux k), 1))
    let testRes := tp.symExec testInitXY
    let subRes := sub.symExec pref'
    (msgBranches ++ testRes.2.1 ++ [testRes.1] ++ subRes.1,
      msgDivs ++ testRes.2.2 ++ subRes.2)

/-- List of all nonzero reduced branch-test numerators along trace $\tau$ of `C`. -/
@[expose] noncomputable def BSSDetProtocol.traceNumList {n : ℕ} (C : BSSDetProtocol n)
    (τ : BSSOuterTrace C.tree) : List (MvPolynomial (Fin n ⊕ Fin n) ℝ) :=
  ((τ.symExec (BSSRatPrefix.empty n)).1.map fun p ↦ (reduceBipartiteFrac p.1 p.2).2.1).foldr
    (fun q acc ↦ @ite _ (q ≠ 0) (Classical.propDecidable _) (q :: acc) acc) []

theorem BSSDetProtocol.mem_traceNumList_iff {n : ℕ} (C : BSSDetProtocol n)
    (τ : BSSOuterTrace C.tree) {q : MvPolynomial (Fin n ⊕ Fin n) ℝ} :
    q ∈ C.traceNumList τ ↔
      (∃ p ∈ (τ.symExec (BSSRatPrefix.empty n)).1, (reduceBipartiteFrac p.1 p.2).2.1 = q) ∧
        q ≠ 0 := by
  have hfold (L : List (MvPolynomial (Fin n ⊕ Fin n) ℝ)) :
      q ∈ L.foldr (fun r acc ↦ @ite _ (r ≠ 0) (Classical.propDecidable _) (r :: acc) acc) [] ↔
        q ∈ L ∧ q ≠ 0 := by
    induction L with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.foldr_cons]
      split_ifs with hhd
      · simp only [List.mem_cons, ih]
        constructor
        · rintro (rfl | ⟨hmem, hne⟩)
          · exact ⟨Or.inl rfl, hhd⟩
          · exact ⟨Or.inr hmem, hne⟩
        · rintro ⟨rfl | hmem, hne⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hmem, hne⟩
      · push Not at hhd
        simp only [List.mem_cons, ih]
        constructor
        · rintro ⟨hmem, hne⟩
          exact ⟨Or.inr hmem, hne⟩
        · rintro ⟨rfl | hmem, hne⟩
          · exact absurd hhd hne
          · exact ⟨hmem, hne⟩
  dsimp [BSSDetProtocol.traceNumList]
  rw [hfold, List.mem_map]

/-- Product $P_{C, \tau} = \prod_i N_{C, \tau, i} \in \mathbb{R}[X, Y]$ of all nonzero reduced
branch-test numerators along trace $\tau$ of `C` (`main.tex:2485-2488`). -/
@[expose] noncomputable def BSSDetProtocol.traceNumProd {n : ℕ} (C : BSSDetProtocol n)
    (τ : BSSOuterTrace C.tree) : MvPolynomial (Fin n ⊕ Fin n) ℝ :=
  (C.traceNumList τ).prod

private noncomputable def Party.renameXY {n : ℕ} :
    Party → MvPolynomial (Fin n) ℝ →+* MvPolynomial (Fin n ⊕ Fin n) ℝ
  | .alice => (MvPolynomial.rename Sum.inl).toRingHom
  | .bob => (MvPolynomial.rename Sum.inr).toRingHom

private def Party.pick {α : Type*} : Party → α × α → α
  | .alice, u => u.1
  | .bob, u => u.2

private theorem Party.evalXY_renameXY {n : ℕ} (sp : Party) (w : (Fin n → ℝ) × (Fin n → ℝ))
    (q : MvPolynomial (Fin n) ℝ) :
    evalXY (sp.renameXY q) w = MvPolynomial.eval (sp.pick w) q := by
  cases sp <;> simp [Party.renameXY, Party.pick]

private theorem Party.renameXY_injective {n : ℕ} (sp : Party) :
    Function.Injective (sp.renameXY (n := n)) := by
  cases sp
  · exact MvPolynomial.rename_injective _ Sum.inl_injective
  · exact MvPolynomial.rename_injective _ Sum.inr_injective

private theorem Party.renameXY_inl_or_inr {n : ℕ} (sp : Party) (q : MvPolynomial (Fin n) ℝ) :
    (∃ A, sp.renameXY q = MvPolynomial.rename Sum.inl A) ∨
      (∃ B, sp.renameXY q = MvPolynomial.rename Sum.inr B) := by
  cases sp
  · exact Or.inl ⟨q, rfl⟩
  · exact Or.inr ⟨q, rfl⟩

private theorem BSSProtocolTree.SafeFrom_node_pick {n m : ℕ} (sp : Party) (msg : BSSMachine n)
    (test : BSSMachine (m + 1)) (ltC eqC gtC : BSSProtocolTree n (m + 1))
    (tr : Fin m → ℝ) (u : (Fin n → ℝ) × (Fin n → ℝ)) :
    (BSSProtocolTree.node sp msg test ltC eqC gtC).SafeFrom tr u =
      (msg.SafeAt (sp.pick u) ∧
        test.SafeAt (Fin.snoc (α := fun _ ↦ ℝ) tr (msg.eval (sp.pick u))) ∧
        if test.eval (Fin.snoc (α := fun _ ↦ ℝ) tr (msg.eval (sp.pick u))) < 0 then
          ltC.SafeFrom (Fin.snoc (α := fun _ ↦ ℝ) tr (msg.eval (sp.pick u))) u
        else if test.eval (Fin.snoc (α := fun _ ↦ ℝ) tr (msg.eval (sp.pick u))) = 0 then
          eqC.SafeFrom (Fin.snoc (α := fun _ ↦ ℝ) tr (msg.eval (sp.pick u))) u
        else gtC.SafeFrom (Fin.snoc (α := fun _ ↦ ℝ) tr (msg.eval (sp.pick u))) u) := by
  cases sp <;> exact BSSProtocolTree.SafeFrom_node _ _ _ _ _ _ _ _

private theorem BSSProtocolTree.traceOf_node_pick {n m : ℕ} (sp : Party) (msg : BSSMachine n)
    (test : BSSMachine (m + 1)) (ltC eqC gtC : BSSProtocolTree n (m + 1))
    (tr : Fin m → ℝ) (u : (Fin n → ℝ) × (Fin n → ℝ)) :
    (BSSProtocolTree.node sp msg test ltC eqC gtC).traceOf tr u =
      (let mp := msg.tree.pathOf (msg.initRegs (sp.pick u))
       let tr' : Fin (m + 1) → ℝ := Fin.snoc (α := fun _ ↦ ℝ) tr (msg.eval (sp.pick u))
       let tp := test.tree.pathOf (test.initRegs tr')
       let tval := test.eval tr'
       if tval < 0 then .nodeLt mp tp (ltC.traceOf tr' u)
       else if tval = 0 then .nodeEq mp tp (eqC.traceOf tr' u)
       else .nodeGt mp tp (gtC.traceOf tr' u)) := by
  cases sp <;> rfl

private theorem BSSProtocolTree.evalFrom_node_pick {n m : ℕ} (sp : Party) (msg : BSSMachine n)
    (test : BSSMachine (m + 1)) (ltC eqC gtC : BSSProtocolTree n (m + 1))
    (tr : Fin m → ℝ) (u : (Fin n → ℝ) × (Fin n → ℝ)) :
    (BSSProtocolTree.node sp msg test ltC eqC gtC).evalFrom tr u =
      (let tr' : Fin (m + 1) → ℝ := Fin.snoc (α := fun _ ↦ ℝ) tr (msg.eval (sp.pick u))
       let tval := test.eval tr'
       if tval < 0 then ltC.evalFrom tr' u
       else if tval = 0 then eqC.evalFrom tr' u
       else gtC.evalFrom tr' u) := by
  cases sp <;> rfl

private theorem BSSOuterTrace.symExec_nodeLt_eq {n m : ℕ} (sp : Party) (msg : BSSMachine n)
    (test : BSSMachine (m + 1)) {ltC eqC gtC : BSSProtocolTree n (m + 1)}
    (mp : BSSTreePath msg.tree) (tp : BSSTreePath test.tree) (sub : BSSOuterTrace ltC)
    (pref : BSSRatPrefix n m) :
    (BSSOuterTrace.nodeLt (sp := sp) (eqC := eqC) (gtC := gtC) mp tp sub).symExec pref =
      (let msgRes := mp.symExec msg.symInitRegs
       let pref' := pref.snoc sp msgRes.1
       let testInitXY : Fin ((m + 1) + test.numAux) →
           MvPolynomial (Fin n ⊕ Fin n) ℝ × MvPolynomial (Fin n ⊕ Fin n) ℝ :=
         Fin.append pref'.xyTuple (fun k ↦ (MvPolynomial.C (test.initAux k), 1))
       let testRes := tp.symExec testInitXY
       ((msgRes.2.1.map fun q ↦ (sp.renameXY q.1, sp.renameXY q.2)) ++ testRes.2.1 ++ [testRes.1] ++
           (sub.symExec pref').1,
         (msgRes.2.2.map sp.renameXY) ++ testRes.2.2 ++ (sub.symExec pref').2)) := by
  cases sp <;> rfl

private theorem BSSOuterTrace.symExec_nodeEq_eq {n m : ℕ} (sp : Party) (msg : BSSMachine n)
    (test : BSSMachine (m + 1)) {ltC eqC gtC : BSSProtocolTree n (m + 1)}
    (mp : BSSTreePath msg.tree) (tp : BSSTreePath test.tree) (sub : BSSOuterTrace eqC)
    (pref : BSSRatPrefix n m) :
    (BSSOuterTrace.nodeEq (sp := sp) (ltC := ltC) (gtC := gtC) mp tp sub).symExec pref =
      (let msgRes := mp.symExec msg.symInitRegs
       let pref' := pref.snoc sp msgRes.1
       let testInitXY : Fin ((m + 1) + test.numAux) →
           MvPolynomial (Fin n ⊕ Fin n) ℝ × MvPolynomial (Fin n ⊕ Fin n) ℝ :=
         Fin.append pref'.xyTuple (fun k ↦ (MvPolynomial.C (test.initAux k), 1))
       let testRes := tp.symExec testInitXY
       ((msgRes.2.1.map fun q ↦ (sp.renameXY q.1, sp.renameXY q.2)) ++ testRes.2.1 ++ [testRes.1] ++
           (sub.symExec pref').1,
         (msgRes.2.2.map sp.renameXY) ++ testRes.2.2 ++ (sub.symExec pref').2)) := by
  cases sp <;> rfl

private theorem BSSOuterTrace.symExec_nodeGt_eq {n m : ℕ} (sp : Party) (msg : BSSMachine n)
    (test : BSSMachine (m + 1)) {ltC eqC gtC : BSSProtocolTree n (m + 1)}
    (mp : BSSTreePath msg.tree) (tp : BSSTreePath test.tree) (sub : BSSOuterTrace gtC)
    (pref : BSSRatPrefix n m) :
    (BSSOuterTrace.nodeGt (sp := sp) (ltC := ltC) (eqC := eqC) mp tp sub).symExec pref =
      (let msgRes := mp.symExec msg.symInitRegs
       let pref' := pref.snoc sp msgRes.1
       let testInitXY : Fin ((m + 1) + test.numAux) →
           MvPolynomial (Fin n ⊕ Fin n) ℝ × MvPolynomial (Fin n ⊕ Fin n) ℝ :=
         Fin.append pref'.xyTuple (fun k ↦ (MvPolynomial.C (test.initAux k), 1))
       let testRes := tp.symExec testInitXY
       ((msgRes.2.1.map fun q ↦ (sp.renameXY q.1, sp.renameXY q.2)) ++ testRes.2.1 ++ [testRes.1] ++
           (sub.symExec pref').1,
         (msgRes.2.2.map sp.renameXY) ++ testRes.2.2 ++ (sub.symExec pref').2)) := by
  cases sp <;> rfl

private theorem BSSRatPrefix.xyTuple_snoc_last_renameXY {n m : ℕ} (pref : BSSRatPrefix n m)
    (sp : Party) (msgPair : MvPolynomial (Fin n) ℝ × MvPolynomial (Fin n) ℝ) :
    (pref.snoc sp msgPair).xyTuple (Fin.last m) =
      (sp.renameXY msgPair.1, sp.renameXY msgPair.2) := by
  cases sp <;> simp [BSSRatPrefix.snoc, BSSRatPrefix.xyTuple, Party.renameXY]

/-- Key invariant of `BSSOuterTrace.symExec` along a safe realized trace `T.traceOf tr u`:
(1) every safety denominator and branch denominator is nonzero at `u`;
(2) any `z` preserving the nonvanishing of `nonZeroDenoms` and the strict signs of nonzero
`branchTests` evaluates `T` to the exact same `Bool` as `u`;
(3) every `(num, den) ∈ branchTests` is either an Alice polynomial in `X`, a Bob polynomial in `Y`,
or a referee transcript test admitting a `RatEvalRepr` of cost `≤ m + T.cost`. -/
theorem BSSProtocolTree.symExec_traceOf_spec {n : ℕ} :
    ∀ {m : ℕ} (T : BSSProtocolTree n m) (pref : BSSRatPrefix n m)
      (tr : Fin m → ℝ) (u : (Fin n → ℝ) × (Fin n → ℝ)),
      T.SafeFrom tr u →
      (∀ k : Fin m, evalXY (pref.xyTuple k).2 u ≠ 0 ∧
        tr k = evalXY (pref.xyTuple k).1 u / evalXY (pref.xyTuple k).2 u) →
      let res := (T.traceOf tr u).symExec pref
      (∀ p ∈ res.1, evalXY p.2 u ≠ 0) ∧
      (∀ d ∈ res.2, evalXY d u ≠ 0) ∧
      (∀ (tr' : Fin m → ℝ) (z : (Fin n → ℝ) × (Fin n → ℝ)),
        (∀ k : Fin m, evalXY (pref.xyTuple k).2 z ≠ 0 ∧
          tr' k = evalXY (pref.xyTuple k).1 z / evalXY (pref.xyTuple k).2 z) →
        (∀ d ∈ res.2, evalXY d z ≠ 0) →
        (∀ p ∈ res.1,
          (0 < evalXY p.2 u → 0 < evalXY p.2 z) ∧ (evalXY p.2 u < 0 → evalXY p.2 z < 0) ∧
          (p.1 ≠ 0 → evalXY p.1 u ≠ 0 ∧
            (0 < evalXY p.1 u → 0 < evalXY p.1 z) ∧ (evalXY p.1 u < 0 → evalXY p.1 z < 0))) →
        T.evalFrom tr' z = T.evalFrom tr u) ∧
      (∀ p ∈ res.1,
        (∃ A : MvPolynomial (Fin n) ℝ, p.1 = MvPolynomial.rename Sum.inl A) ∨
        (∃ B : MvPolynomial (Fin n) ℝ, p.1 = MvPolynomial.rename Sum.inr B) ∨
        (∃ r₁ r₂ : ℕ, r₁ + r₂ ≤ m + T.cost ∧
          Nonempty (RatEvalRepr
            (algebraMap (MvPolynomial (Fin n ⊕ Fin n) ℝ)
                (FractionRing (MvPolynomial (Fin n ⊕ Fin n) ℝ)) p.1 /
              algebraMap _ _ p.2) r₁ r₂)))
  | _, .leaf _, _, _, _, _, _ =>
    ⟨by simp [BSSProtocolTree.traceOf, BSSOuterTrace.symExec],
     by simp [BSSProtocolTree.traceOf, BSSOuterTrace.symExec],
     fun _ _ _ _ _ ↦ rfl,
     by simp [BSSProtocolTree.traceOf, BSSOuterTrace.symExec]⟩
  | m, .node sp msg test ltC eqC gtC, pref, tr, u, hsafe, hpref => by
    rw [BSSProtocolTree.SafeFrom_node_pick] at hsafe
    rcases hsafe with ⟨hmsgSafe, htestSafe, hchildSafe⟩
    obtain ⟨hmsg_out_d, hmsg_out_ev, hmsg_br_d, hmsg_div_d, hmsg_stab⟩ :=
      BSSTree.symExec_pathOf_spec (MvPolynomial.eval (sp.pick u)) msg.tree
        (msg.initRegs (sp.pick u)) msg.symInitRegs hmsgSafe (msg.symInitRegs_spec (sp.pick u))
    let mp := msg.tree.pathOf (msg.initRegs (sp.pick u))
    let msgRes := mp.symExec msg.symInitRegs
    let pref' := pref.snoc sp msgRes.1
    let tr_u1 : Fin (m + 1) → ℝ := Fin.snoc (α := fun _ ↦ ℝ) tr (msg.eval (sp.pick u))
    have hpref' (k : Fin (m + 1)) :
        evalXY (pref'.xyTuple k).2 u ≠ 0 ∧
          tr_u1 k = evalXY (pref'.xyTuple k).1 u / evalXY (pref'.xyTuple k).2 u := by
      rcases Fin.eq_castSucc_or_eq_last k with ⟨k₀, rfl⟩ | rfl
      · simpa only [pref', tr_u1, BSSRatPrefix.xyTuple_snoc_castSucc, Fin.snoc_castSucc] using
          hpref k₀
      · simp only [pref', tr_u1, BSSRatPrefix.xyTuple_snoc_last_renameXY, Fin.snoc_last,
          Party.evalXY_renameXY, msg.eval_eq_evalRegs_of_eq _ rfl]
        exact ⟨hmsg_out_d, hmsg_out_ev⟩
    let testInitXY : Fin ((m + 1) + test.numAux) →
        MvPolynomial (Fin n ⊕ Fin n) ℝ × MvPolynomial (Fin n ⊕ Fin n) ℝ :=
      Fin.append pref'.xyTuple (fun k ↦ (MvPolynomial.C (test.initAux k), 1))
    have htestInit_u (r : Fin ((m + 1) + test.numAux)) :
        evalXY (testInitXY r).2 u ≠ 0 ∧
          test.initRegs tr_u1 r = evalXY (testInitXY r).1 u / evalXY (testInitXY r).2 u := by
      refine Fin.addCases (m := m + 1) (n := test.numAux) (fun k ↦ ?_) (fun l ↦ ?_) r
      · simp only [testInitXY, Fin.append_left, BSSMachine.initRegs_castAdd]; exact hpref' k
      · simp [testInitXY]
    obtain ⟨htest_out_d, htest_out_ev, htest_br_d, htest_div_d, htest_stab⟩ :=
      BSSTree.symExec_pathOf_spec (MvPolynomial.eval (Sum.elim u.1 u.2)) test.tree
        (test.initRegs tr_u1) testInitXY htestSafe htestInit_u
    let tp := test.tree.pathOf (test.initRegs tr_u1)
    let testRes := tp.symExec testInitXY
    let R_XY := MvPolynomial (Fin n ⊕ Fin n) ℝ
    let K := FractionRing R_XY
    let R_AB := MvPolynomial (Fin pref'.r₁ ⊕ Fin pref'.r₂) ℝ
    let evAB : R_AB →+* K := (evalRatTuple pref'.aRat pref'.bRat).toRingHom
    let testInitAB : Fin ((m + 1) + test.numAux) → R_AB × R_AB :=
      Fin.append (fun k ↦ (MvPolynomial.X (pref'.idx k), 1))
        (fun l ↦ (MvPolynomial.C (test.initAux l), 1))
    have hAB_XY_init (r : Fin ((m + 1) + test.numAux)) :
        evAB (testInitAB r).2 ≠ 0 ∧
          algebraMap R_XY K (testInitXY r).2 ≠ 0 ∧
          evAB (testInitAB r).1 / evAB (testInitAB r).2 =
            algebraMap R_XY K (testInitXY r).1 / algebraMap R_XY K (testInitXY r).2 := by
      dsimp [testInitAB, testInitXY]
      refine Fin.addCases (m := m + 1) (n := test.numAux) (fun k ↦ ?_) (fun l ↦ ?_) r
      · simp only [Fin.append_left, map_one, one_ne_zero, not_false_eq_true, div_one, true_and]
        have hd_ne : (pref'.xyTuple k).2 ≠ 0 :=
          fun h0 ↦ (hpref' k).1 (by rw [h0, evalXY_zero])
        have hK_ne : algebraMap R_XY K (pref'.xyTuple k).2 ≠ 0 :=
          fun h0 ↦ hd_ne (IsFractionRing.injective R_XY K (h0.trans (map_zero _).symm))
        refine ⟨hK_ne, ?_⟩
        rcases hidx : pref'.idx k with i | j
        · simp only [BSSRatPrefix.xyTuple, hidx, Sum.elim_inl]
          change evalRatTuple pref'.aRat pref'.bRat (MvPolynomial.X (Sum.inl i)) = _
          rw [evalRatTuple_X_inl, BSSRatPrefix.aRat, map_div₀, inlRatHom_algebraMap,
            inlRatHom_algebraMap]
        · simp only [BSSRatPrefix.xyTuple, hidx, Sum.elim_inr]
          change evalRatTuple pref'.aRat pref'.bRat (MvPolynomial.X (Sum.inr j)) = _
          rw [evalRatTuple_X_inr, BSSRatPrefix.bRat, map_div₀, inrRatHom_algebraMap,
            inrRatHom_algebraMap]
      · simp only [Fin.append_right, map_one, one_ne_zero, not_false_eq_true, div_one, true_and]
        change evalRatTuple pref'.aRat pref'.bRat (MvPolynomial.C (test.initAux l)) =
          algebraMap (MvPolynomial (Fin n ⊕ Fin n) ℝ)
            (FractionRing (MvPolynomial (Fin n ⊕ Fin n) ℝ)) (MvPolynomial.C (test.initAux l))
        rw [evalRatTuple_C, ← MvPolynomial.algebraMap_eq,
          ← IsScalarTower.algebraMap_apply ℝ (MvPolynomial (Fin n ⊕ Fin n) ℝ)
            (FractionRing (MvPolynomial (Fin n ⊕ Fin n) ℝ))]
    have htest_divs_K : ∀ d ∈ testRes.2.2, algebraMap R_XY K d ≠ 0 := by
      intro d hd h0
      have hd0 : d = 0 := IsFractionRing.injective R_XY K (h0.trans (map_zero _).symm)
      exact htest_div_d d hd (by rw [hd0, map_zero])
    obtain ⟨hzip_eq, hzip_len, houtAB_d, _, houtAB_eq⟩ :=
      BSSTreePath.symExec_hom_eq evAB (algebraMap R_XY K) tp testInitAB testInitXY
        hAB_XY_init htest_divs_K
    have hrep_of_test (p : R_XY × R_XY) (hp : p ∈ testRes.2.1 ++ [testRes.1]) :
        ∃ r₁ r₂ : ℕ, r₁ + r₂ ≤ m + (BSSProtocolTree.node sp msg test ltC eqC gtC).cost ∧
          Nonempty (RatEvalRepr (algebraMap R_XY K p.1 / algebraMap R_XY K p.2) r₁ r₂) := by
      have hcost_bound : pref'.r₁ + pref'.r₂ ≤
          m + (BSSProtocolTree.node sp msg test ltC eqC gtC).cost := by
        rw [pref'.sum_eq]; simp [BSSProtocolTree.cost_node]
      rcases List.mem_append.mp hp with hp_br | hp_out
      · obtain ⟨idx, hidx_lt2, hp_get⟩ := List.mem_iff_getElem.mp hp_br
        have hidx_lt1 : idx < (tp.symExec testInitAB).2.1.length := by
          rwa [hzip_len]
        let qAB := (tp.symExec testInitAB).2.1[idx]
        have hmem_zip : (qAB, p) ∈ (tp.symExec testInitAB).2.1.zip testRes.2.1 := by
          rw [List.mem_iff_getElem]
          refine ⟨idx, by simp [hidx_lt1, hidx_lt2], ?_⟩
          simp [qAB, hp_get]
        obtain ⟨hqAB_d, _, hqAB_eq⟩ := hzip_eq (qAB, p) hmem_zip
        exact ⟨pref'.r₁, pref'.r₂, hcost_bound,
          ⟨{ a := pref'.aRat, b := pref'.bRat, QNum := qAB.1, QDen := qAB.2,
             den_ne_zero := hqAB_d, eq_comp := hqAB_eq.symm }⟩⟩
      · simp only [List.mem_singleton] at hp_out
        subst hp_out
        exact ⟨pref'.r₁, pref'.r₂, hcost_bound,
          ⟨{ a := pref'.aRat, b := pref'.bRat,
             QNum := (tp.symExec testInitAB).1.1, QDen := (tp.symExec testInitAB).1.2,
             den_ne_zero := houtAB_d, eq_comp := houtAB_eq.symm }⟩⟩
    let tval := test.eval tr_u1
    have htval_eq : tval = evalXY testRes.1.1 u / evalXY testRes.1.2 u := htest_out_ev
    have hcommon_p_den (subBrs : List (R_XY × R_XY))
        (hsub : ∀ p ∈ subBrs, evalXY p.2 u ≠ 0) :
        ∀ p ∈ (msgRes.2.1.map fun q ↦ (sp.renameXY q.1, sp.renameXY q.2)) ++ testRes.2.1 ++
            [testRes.1] ++ subBrs,
          evalXY p.2 u ≠ 0 := by
      intro p hp
      simp only [List.mem_append, List.mem_map, List.mem_singleton] at hp
      rcases hp with ((⟨q, hq, rfl⟩ | hp_t) | rfl) | hp_s
      · rw [Party.evalXY_renameXY]; exact hmsg_br_d q hq
      · exact htest_br_d p hp_t
      · exact htest_out_d
      · exact hsub p hp_s
    have hcommon_d_den (subDivs : List R_XY)
        (hsub : ∀ d ∈ subDivs, evalXY d u ≠ 0) :
        ∀ d ∈ (msgRes.2.2.map sp.renameXY) ++ testRes.2.2 ++ subDivs, evalXY d u ≠ 0 := by
      intro d hd
      simp only [List.mem_append, List.mem_map] at hd
      rcases hd with (⟨q, hq, rfl⟩ | hd_t) | hd_s
      · rw [Party.evalXY_renameXY]; exact hmsg_div_d q hq
      · exact htest_div_d d hd_t
      · exact hsub d hd_s
    have hcommon_origin (child : BSSProtocolTree n (m + 1))
        (hle_c : child.cost + 1 ≤ (BSSProtocolTree.node sp msg test ltC eqC gtC).cost)
        (subBrs : List (R_XY × R_XY))
        (hsub : ∀ p ∈ subBrs,
          (∃ A, p.1 = MvPolynomial.rename Sum.inl A) ∨
          (∃ B, p.1 = MvPolynomial.rename Sum.inr B) ∨
          (∃ r₁ r₂, r₁ + r₂ ≤ (m + 1) + child.cost ∧
            Nonempty (RatEvalRepr (algebraMap R_XY K p.1 / algebraMap R_XY K p.2) r₁ r₂))) :
        ∀ p ∈ (msgRes.2.1.map fun q ↦ (sp.renameXY q.1, sp.renameXY q.2)) ++ testRes.2.1 ++
            [testRes.1] ++ subBrs,
          (∃ A, p.1 = MvPolynomial.rename Sum.inl A) ∨
          (∃ B, p.1 = MvPolynomial.rename Sum.inr B) ∨
          (∃ r₁ r₂, r₁ + r₂ ≤ m + (BSSProtocolTree.node sp msg test ltC eqC gtC).cost ∧
            Nonempty (RatEvalRepr (algebraMap R_XY K p.1 / algebraMap R_XY K p.2) r₁ r₂)) := by
      intro p hp
      have hp' : p ∈ (msgRes.2.1.map fun q ↦ (sp.renameXY q.1, sp.renameXY q.2)) ∨
          p ∈ testRes.2.1 ++ [testRes.1] ∨ p ∈ subBrs := by
        simp only [List.mem_append] at hp ⊢; tauto
      rcases hp' with hp_m | hp_t | hp_s
      · rcases List.mem_map.mp hp_m with ⟨q, _, rfl⟩
        rcases sp.renameXY_inl_or_inr q.1 with hA | hB
        · exact Or.inl hA
        · exact Or.inr (Or.inl hB)
      · exact Or.inr (Or.inr (hrep_of_test p hp_t))
      · rcases hsub p hp_s with hA | hB | ⟨r₁, r₂, hr, hrep⟩
        · exact Or.inl hA
        · exact Or.inr (Or.inl hB)
        · exact Or.inr (Or.inr ⟨r₁, r₂, by omega, hrep⟩)
    have hstep_z (subBrs : List (R_XY × R_XY)) (subDivs : List R_XY)
        (tr' : Fin m → ℝ) (z : (Fin n → ℝ) × (Fin n → ℝ))
        (htr' : ∀ k : Fin m, evalXY (pref.xyTuple k).2 z ≠ 0 ∧
          tr' k = evalXY (pref.xyTuple k).1 z / evalXY (pref.xyTuple k).2 z)
        (hdivs_z : ∀ d ∈ (msgRes.2.2.map sp.renameXY) ++ testRes.2.2 ++ subDivs, evalXY d z ≠ 0)
        (hbrs_z : ∀ p ∈ (msgRes.2.1.map fun q ↦ (sp.renameXY q.1, sp.renameXY q.2)) ++
            testRes.2.1 ++ [testRes.1] ++ subBrs,
          (0 < evalXY p.2 u → 0 < evalXY p.2 z) ∧ (evalXY p.2 u < 0 → evalXY p.2 z < 0) ∧
          (p.1 ≠ 0 → evalXY p.1 u ≠ 0 ∧
            (0 < evalXY p.1 u → 0 < evalXY p.1 z) ∧ (evalXY p.1 u < 0 → evalXY p.1 z < 0))) :
        let tr_z1 : Fin (m + 1) → ℝ := Fin.snoc (α := fun _ ↦ ℝ) tr' (msg.eval (sp.pick z))
        (∀ k : Fin (m + 1), evalXY (pref'.xyTuple k).2 z ≠ 0 ∧
          tr_z1 k = evalXY (pref'.xyTuple k).1 z / evalXY (pref'.xyTuple k).2 z) ∧
        evalXY testRes.1.2 z ≠ 0 ∧
        test.eval tr_z1 = evalXY testRes.1.1 z / evalXY testRes.1.2 z := by
      have hmsg_z := hmsg_stab (MvPolynomial.eval (sp.pick z)) (msg.initRegs (sp.pick z))
        (msg.symInitRegs_spec (sp.pick z))
        (fun d hd ↦ by
          have := hdivs_z (sp.renameXY d)
            (by
              simp only [List.append_assoc, List.mem_append, List.mem_map]
              exact Or.inl ⟨d, hd, rfl⟩)
          rwa [Party.evalXY_renameXY] at this)
        (fun q hq ↦ by
          have hmem : (sp.renameXY q.1, sp.renameXY q.2) ∈
              (msgRes.2.1.map fun q ↦ (sp.renameXY q.1, sp.renameXY q.2)) ++ testRes.2.1 ++
                [testRes.1] ++ subBrs := by
            simp only [List.mem_append, List.mem_map]
            exact Or.inl (Or.inl (Or.inl ⟨q, hq, rfl⟩))
          obtain ⟨h1, h2, h3⟩ := hbrs_z (sp.renameXY q.1, sp.renameXY q.2) hmem
          simp only [Party.evalXY_renameXY] at h1 h2 h3
          refine ⟨h1, h2, fun hq1 ↦
            h3 (fun hr0 ↦ hq1 (sp.renameXY_injective (hr0.trans (map_zero sp.renameXY).symm)))⟩)
      obtain ⟨_, _, hmsg_z_d, hmsg_z_ev⟩ := hmsg_z
      let tr_z1 : Fin (m + 1) → ℝ := Fin.snoc (α := fun _ ↦ ℝ) tr' (msg.eval (sp.pick z))
      have hpref'_z (k : Fin (m + 1)) :
          evalXY (pref'.xyTuple k).2 z ≠ 0 ∧
            tr_z1 k = evalXY (pref'.xyTuple k).1 z / evalXY (pref'.xyTuple k).2 z := by
        rcases Fin.eq_castSucc_or_eq_last k with ⟨k₀, rfl⟩ | rfl
        · simpa only [pref', tr_z1, BSSRatPrefix.xyTuple_snoc_castSucc, Fin.snoc_castSucc] using
            htr' k₀
        · simp only [pref', tr_z1, BSSRatPrefix.xyTuple_snoc_last_renameXY, Fin.snoc_last,
            Party.evalXY_renameXY, msg.eval_eq_evalRegs_of_eq _ rfl]
          exact ⟨hmsg_z_d, hmsg_z_ev⟩
      have htestInit_z (r : Fin ((m + 1) + test.numAux)) :
          evalXY (testInitXY r).2 z ≠ 0 ∧
            test.initRegs tr_z1 r = evalXY (testInitXY r).1 z / evalXY (testInitXY r).2 z := by
        refine Fin.addCases (m := m + 1) (n := test.numAux) (fun k ↦ ?_) (fun l ↦ ?_) r
        · simp only [testInitXY, Fin.append_left, BSSMachine.initRegs_castAdd]; exact hpref'_z k
        · simp [testInitXY]
      obtain ⟨_, _, htest_z_d, htest_z_ev⟩ :=
        htest_stab (MvPolynomial.eval (Sum.elim z.1 z.2)) (test.initRegs tr_z1) htestInit_z
          (fun d hd ↦ hdivs_z d (by simp only [List.mem_append]; exact Or.inl (Or.inr hd)))
          (fun p hp ↦ hbrs_z p (by simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inr hp))))
      exact ⟨hpref'_z, htest_z_d, htest_z_ev⟩
    by_cases hlt : tval < 0
    · simp only [tval, tr_u1] at hlt
      simp only [hlt, ↓reduceIte] at hchildSafe
      obtain ⟨hsub_p, hsub_d, hsub_stab, hsub_orig⟩ :=
        BSSProtocolTree.symExec_traceOf_spec ltC pref' tr_u1 u hchildSafe hpref'
      dsimp only
      rw [BSSProtocolTree.traceOf_node_pick]
      simp only [hlt, ↓reduceIte]
      rw [BSSOuterTrace.symExec_nodeLt_eq]
      refine ⟨hcommon_p_den _ hsub_p, hcommon_d_den _ hsub_d,
        fun tr' z htr' hdivs_z hbrs_z ↦ ?_,
        hcommon_origin ltC (by simp [BSSProtocolTree.cost_node]; omega) _ hsub_orig⟩
      obtain ⟨hpref'_z, htest_z_d, htest_z_ev⟩ := hstep_z _ _ tr' z htr' hdivs_z hbrs_z
      have hout_mem : testRes.1 ∈
          (msgRes.2.1.map fun q ↦ (sp.renameXY q.1, sp.renameXY q.2)) ++ testRes.2.1 ++
            [testRes.1] ++ ((ltC.traceOf tr_u1 u).symExec pref').1 := by
        simp
      obtain ⟨hb_pos, hb_neg, ha_info⟩ := hbrs_z testRes.1 hout_mem
      have hn_ne : testRes.1.1 ≠ 0 := by
        intro h0
        have hlt' : evalXY testRes.1.1 u / evalXY testRes.1.2 u < 0 := htval_eq ▸ hlt
        rw [h0, evalXY_zero, zero_div] at hlt'
        exact lt_irrefl 0 hlt'
      obtain ⟨ha_ne, ha_pos, ha_neg⟩ := ha_info hn_ne
      have hlt_z : test.eval (Fin.snoc (α := fun _ ↦ ℝ) tr' (msg.eval (sp.pick z))) < 0 := by
        rw [htest_z_ev]
        exact (same_strict_sign_div htest_out_d htest_z_d hb_pos hb_neg ha_ne ha_pos ha_neg).1
          (htval_eq ▸ hlt)
      rw [BSSProtocolTree.evalFrom_node_pick, BSSProtocolTree.evalFrom_node_pick]
      simp only [hlt_z, hlt, ↓reduceIte]
      exact hsub_stab _ z hpref'_z
        (fun d hd ↦ hdivs_z d (List.mem_append_right _ hd))
        (fun p hp ↦ hbrs_z p (List.mem_append_right _ hp))
    · by_cases heq0 : tval = 0
      · simp only [tval, tr_u1] at hlt heq0
        simp only [hlt, ↓reduceIte] at hchildSafe
        simp only [heq0, ↓reduceIte] at hchildSafe
        obtain ⟨hsub_p, hsub_d, hsub_stab, hsub_orig⟩ :=
          BSSProtocolTree.symExec_traceOf_spec eqC pref' tr_u1 u hchildSafe hpref'
        dsimp only
        rw [BSSProtocolTree.traceOf_node_pick]
        simp only [hlt, ↓reduceIte]
        simp only [heq0, ↓reduceIte]
        rw [BSSOuterTrace.symExec_nodeEq_eq]
        refine ⟨hcommon_p_den _ hsub_p, hcommon_d_den _ hsub_d,
          fun tr' z htr' hdivs_z hbrs_z ↦ ?_,
          hcommon_origin eqC (by simp [BSSProtocolTree.cost_node]; omega) _ hsub_orig⟩
        obtain ⟨hpref'_z, _, htest_z_ev⟩ := hstep_z _ _ tr' z htr' hdivs_z hbrs_z
        have hout_mem : testRes.1 ∈
            (msgRes.2.1.map fun q ↦ (sp.renameXY q.1, sp.renameXY q.2)) ++ testRes.2.1 ++
              [testRes.1] ++ ((eqC.traceOf tr_u1 u).symExec pref').1 := by
          simp
        have heq0_z : test.eval (Fin.snoc (α := fun _ ↦ ℝ) tr' (msg.eval (sp.pick z))) = 0 := by
          by_cases hn0 : testRes.1.1 = 0
          · rw [htest_z_ev, hn0, evalXY_zero, zero_div]
          · exfalso
            obtain ⟨_, _, ha_info⟩ := hbrs_z testRes.1 hout_mem
            have hne_u := (ha_info hn0).1
            have hu0 : evalXY testRes.1.1 u = 0 :=
              (div_eq_zero_iff.mp (htval_eq.symm.trans heq0)).resolve_right htest_out_d
            exact hne_u hu0
        have hnlt_z : ¬ test.eval (Fin.snoc (α := fun _ ↦ ℝ) tr' (msg.eval (sp.pick z))) < 0 := by
          rw [heq0_z]; exact lt_irrefl 0
        rw [BSSProtocolTree.evalFrom_node_pick, BSSProtocolTree.evalFrom_node_pick]
        simp only [hnlt_z, hlt, ↓reduceIte]
        simp only [heq0_z, heq0, ↓reduceIte]
        exact hsub_stab _ z hpref'_z
          (fun d hd ↦ hdivs_z d (List.mem_append_right _ hd))
          (fun p hp ↦ hbrs_z p (List.mem_append_right _ hp))
      · have hgt : 0 < tval := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq0)
        simp only [tval, tr_u1] at hlt heq0 hgt
        simp only [hlt, ↓reduceIte] at hchildSafe
        simp only [heq0, ↓reduceIte] at hchildSafe
        obtain ⟨hsub_p, hsub_d, hsub_stab, hsub_orig⟩ :=
          BSSProtocolTree.symExec_traceOf_spec gtC pref' tr_u1 u hchildSafe hpref'
        dsimp only
        rw [BSSProtocolTree.traceOf_node_pick]
        simp only [hlt, ↓reduceIte]
        simp only [heq0, ↓reduceIte]
        rw [BSSOuterTrace.symExec_nodeGt_eq]
        refine ⟨hcommon_p_den _ hsub_p, hcommon_d_den _ hsub_d,
          fun tr' z htr' hdivs_z hbrs_z ↦ ?_,
          hcommon_origin gtC (by simp [BSSProtocolTree.cost_node]; omega) _ hsub_orig⟩
        obtain ⟨hpref'_z, htest_z_d, htest_z_ev⟩ := hstep_z _ _ tr' z htr' hdivs_z hbrs_z
        have hout_mem : testRes.1 ∈
            (msgRes.2.1.map fun q ↦ (sp.renameXY q.1, sp.renameXY q.2)) ++ testRes.2.1 ++
              [testRes.1] ++ ((gtC.traceOf tr_u1 u).symExec pref').1 := by
          simp
        obtain ⟨hb_pos, hb_neg, ha_info⟩ := hbrs_z testRes.1 hout_mem
        have hn_ne : testRes.1.1 ≠ 0 := by
          intro h0
          have hgt' : 0 < evalXY testRes.1.1 u / evalXY testRes.1.2 u := htval_eq ▸ hgt
          rw [h0, evalXY_zero, zero_div] at hgt'
          exact lt_irrefl 0 hgt'
        obtain ⟨ha_ne, ha_pos, ha_neg⟩ := ha_info hn_ne
        have hgt_z : 0 < test.eval (Fin.snoc (α := fun _ ↦ ℝ) tr' (msg.eval (sp.pick z))) := by
          rw [htest_z_ev]
          exact (same_strict_sign_div htest_out_d htest_z_d hb_pos hb_neg ha_ne ha_pos ha_neg).2
            (htval_eq ▸ hgt)
        have hnlt_z : ¬ test.eval (Fin.snoc (α := fun _ ↦ ℝ) tr' (msg.eval (sp.pick z))) < 0 :=
          not_lt.mpr hgt_z.le
        have hneq0_z : test.eval (Fin.snoc (α := fun _ ↦ ℝ) tr' (msg.eval (sp.pick z))) ≠ 0 :=
          ne_of_gt hgt_z
        rw [BSSProtocolTree.evalFrom_node_pick, BSSProtocolTree.evalFrom_node_pick]
        simp only [hnlt_z, hlt, ↓reduceIte]
        simp only [hneq0_z, heq0, ↓reduceIte]
        exact hsub_stab _ z hpref'_z
          (fun d hd ↦ hdivs_z d (List.mem_append_right _ hd))
          (fun p hp ↦ hbrs_z p (List.mem_append_right _ hp))

/-- **Claim 8.7 (`claim:subset-bss-case`, `main.tex:2495-2499`)**: for any bounded-error
probabilistic BSS communication protocol `P` recognizing $S \subseteq \mathbb{R}^n \times
\mathbb{R}^n$,
$\partial S \subseteq \bigcup_{i} \bigcup_{\tau \in \mathrm{Tr}(C_i)} V(P_{C_i, \tau})$. -/
theorem claim_subset_bss_case {n : ℕ} {S : Set ((Fin n → ℝ) × (Fin n → ℝ))}
    {P : BSSProbProtocol n} (hP : P.recognizesBoundedError S) :
    euclideanBoundaryXY S ⊆
      ⋃ (i : Fin P.numProtocols)
        (τ ∈ BSSDetProtocol.RealizableTrace (P.protocols i)),
        zeroSetXY (BSSDetProtocol.traceNumProd (P.protocols i) τ) := by
  intro u hu
  by_contra hnot
  have hnot_own (i : Fin P.numProtocols) :
      evalXY (BSSDetProtocol.traceNumProd (P.protocols i) ((P.protocols i).traceOf u)) u ≠ 0 := by
    intro hz
    apply hnot
    exact mem_iUnion.mpr ⟨i, mem_iUnion₂.mpr ⟨(P.protocols i).traceOf u, ⟨u, rfl⟩, hz⟩⟩
  have hev_const (i : Fin P.numProtocols) :
      ∀ᶠ z in 𝓝 u, (P.protocols i).eval z = (P.protocols i).eval u := by
    let C := P.protocols i
    obtain ⟨hp_den, hd_den, hstab, _⟩ :=
      BSSProtocolTree.symExec_traceOf_spec C.tree (BSSRatPrefix.empty n) Fin.elim0 u
        (C.safe u) (fun k ↦ Fin.elim0 k)
    let res := (C.traceOf u).symExec (BSSRatPrefix.empty n)
    have hev_list_ne : ∀ L : List (MvPolynomial (Fin n ⊕ Fin n) ℝ),
        (∀ d ∈ L, evalXY d u ≠ 0) → ∀ᶠ z in 𝓝 u, ∀ d ∈ L, evalXY d z ≠ 0 := by
      intro L
      induction L with
      | nil => exact fun _ ↦ Filter.Eventually.of_forall fun _ _ hd ↦ by cases hd
      | cons d tl ih =>
        intro hL
        have h1 : ∀ᶠ z in 𝓝 u, evalXY d z ≠ 0 :=
          (isOpen_ne_fun (continuous_evalXY d) continuous_const).mem_nhds
            (hL d List.mem_cons_self)
        filter_upwards [h1, ih (fun q hq ↦ hL q (List.mem_cons_of_mem _ hq))]
          with z hz1 hz2 q hq
        rcases List.mem_cons.mp hq with rfl | hq_tl
        · exact hz1
        · exact hz2 q hq_tl
    have hp1_ne_u (p : MvPolynomial (Fin n ⊕ Fin n) ℝ × MvPolynomial (Fin n ⊕ Fin n) ℝ)
        (hp : p ∈ res.1) (hp1 : p.1 ≠ 0) : evalXY p.1 u ≠ 0 := by
      have hp2_u : evalXY p.2 u ≠ 0 := hp_den p hp
      have hp2_ne : p.2 ≠ 0 := fun h0 ↦ hp2_u (by rw [h0, evalXY_zero])
      obtain ⟨_, _, hp1_eq, hp2_eq, _⟩ := reduceBipartiteFrac_spec p.1 hp2_ne
      let r := reduceBipartiteFrac p.1 p.2
      have hNred_ne : r.2.1 ≠ 0 := fun h0 ↦ hp1 (by rw [hp1_eq, h0, mul_zero])
      have hmem_filt : r.2.1 ∈ C.traceNumList (C.traceOf u) :=
        (C.mem_traceNumList_iff (C.traceOf u)).mpr ⟨⟨p, hp, rfl⟩, hNred_ne⟩
      have hdvd_prod : r.2.1 ∣ C.traceNumProd (C.traceOf u) :=
        List.dvd_prod hmem_filt
      have hNred_u : evalXY r.2.1 u ≠ 0 := by
        intro h0
        apply hnot_own i
        rcases hdvd_prod with ⟨Q, hQ⟩
        rw [hQ, evalXY_mul, h0, zero_mul]
      have hg_u : evalXY r.1 u ≠ 0 := by
        intro h0
        apply hp2_u
        rw [hp2_eq, evalXY_mul, h0, zero_mul]
      rw [hp1_eq, evalXY_mul]
      exact mul_ne_zero hg_u hNred_u
    have hev_sign (q : MvPolynomial (Fin n ⊕ Fin n) ℝ) (hqu : evalXY q u ≠ 0) :
        ∀ᶠ z in 𝓝 u, (0 < evalXY q u → 0 < evalXY q z) ∧ (evalXY q u < 0 → evalXY q z < 0) := by
      rcases lt_or_gt_of_ne hqu with hlt | hgt
      · filter_upwards [(isOpen_lt (continuous_evalXY q) continuous_const).mem_nhds hlt]
          with z hz
        exact ⟨fun hp ↦ absurd hp (not_lt.mpr hlt.le), fun _ ↦ hz⟩
      · filter_upwards [(isOpen_lt continuous_const (continuous_evalXY q)).mem_nhds hgt]
          with z hz
        exact ⟨fun _ ↦ hz, fun hn ↦ absurd hn (not_lt.mpr hgt.le)⟩
    have hev_brs : ∀ L : List (MvPolynomial (Fin n ⊕ Fin n) ℝ × MvPolynomial (Fin n ⊕ Fin n) ℝ),
        (∀ p ∈ L, evalXY p.2 u ≠ 0) →
        (∀ p ∈ L, p.1 ≠ 0 → evalXY p.1 u ≠ 0) →
        ∀ᶠ z in 𝓝 u, ∀ p ∈ L,
          (0 < evalXY p.2 u → 0 < evalXY p.2 z) ∧ (evalXY p.2 u < 0 → evalXY p.2 z < 0) ∧
          (p.1 ≠ 0 → evalXY p.1 u ≠ 0 ∧
            (0 < evalXY p.1 u → 0 < evalXY p.1 z) ∧ (evalXY p.1 u < 0 → evalXY p.1 z < 0)) := by
      intro L
      induction L with
      | nil => exact fun _ _ ↦ Filter.Eventually.of_forall fun _ _ hp ↦ by cases hp
      | cons p tl ih =>
        intro hdenL hnumL
        have hden_p := hev_sign p.2 (hdenL p List.mem_cons_self)
        have hnum_p : ∀ᶠ z in 𝓝 u, p.1 ≠ 0 → evalXY p.1 u ≠ 0 ∧
            (0 < evalXY p.1 u → 0 < evalXY p.1 z) ∧ (evalXY p.1 u < 0 → evalXY p.1 z < 0) := by
          by_cases hp1 : p.1 = 0
          · exact Filter.Eventually.of_forall fun _ h ↦ absurd hp1 h
          · have hpu := hnumL p List.mem_cons_self hp1
            filter_upwards [hev_sign p.1 hpu] with z hz _
            exact ⟨hpu, hz.1, hz.2⟩
        have htl := ih (fun q hq ↦ hdenL q (List.mem_cons_of_mem _ hq))
          (fun q hq ↦ hnumL q (List.mem_cons_of_mem _ hq))
        filter_upwards [hden_p, hnum_p, htl] with z hzp2 hzp1 hztl q hq
        rcases List.mem_cons.mp hq with rfl | hq_tl
        · exact ⟨hzp2.1, hzp2.2, hzp1⟩
        · exact hztl q hq_tl
    filter_upwards [hev_list_ne res.2 hd_den, hev_brs res.1 hp_den hp1_ne_u] with z hzd hzb
    exact hstab Fin.elim0 z (fun k ↦ Fin.elim0 k) hzd hzb
  have hev_all : ∀ᶠ z in 𝓝 u, ∀ i : Fin P.numProtocols,
      (P.protocols i).eval z = (P.protocols i).eval u :=
    eventually_all.mpr hev_const
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hev_all
  have heucl_sub : euclBallXY u r ⊆ Metric.ball u r := by
    intro v hv
    rw [mem_euclBallXY] at hv
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    have hs1 : 0 ≤ ∑ k : Fin n, (v.1 k - u.1 k) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hs2 : 0 ≤ ∑ l : Fin n, (v.2 l - u.2 l) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    refine ⟨(dist_pi_lt_iff hr).mpr fun i ↦ ?_, (dist_pi_lt_iff hr).mpr fun j ↦ ?_⟩
    · have hle : (v.1 i - u.1 i) ^ 2 ≤
          (∑ k, (v.1 k - u.1 k) ^ 2) + ∑ l, (v.2 l - u.2 l) ^ 2 :=
        le_add_of_le_of_nonneg
          (Finset.single_le_sum (f := fun k : Fin n ↦ (v.1 k - u.1 k) ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)) hs2
      have habs : |v.1 i - u.1 i| ≤
          Real.sqrt ((∑ k, (v.1 k - u.1 k) ^ 2) + ∑ l, (v.2 l - u.2 l) ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hle
      simpa [Real.dist_eq] using habs.trans_lt hv
    · have hle : (v.2 j - u.2 j) ^ 2 ≤
          (∑ k, (v.1 k - u.1 k) ^ 2) + ∑ l, (v.2 l - u.2 l) ^ 2 :=
        le_add_of_nonneg_of_le hs1
          (Finset.single_le_sum (f := fun l : Fin n ↦ (v.2 l - u.2 l) ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j))
      have habs : |v.2 j - u.2 j| ≤
          Real.sqrt ((∑ k, (v.1 k - u.1 k) ^ 2) + ∑ l, (v.2 l - u.2 l) ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hle
      simpa [Real.dist_eq] using habs.trans_lt hv
  obtain ⟨⟨zIn, hzInB, hzInS⟩, ⟨zOut, hzOutB, hzOutSc⟩⟩ := hu r hr
  have hIn_eq := hball (heucl_sub hzInB)
  have hOut_eq := hball (heucl_sub hzOutB)
  have hprob_in : (2 : ℝ) / 3 ≤
      ∑ i : Fin P.numProtocols, if (P.protocols i).eval u = true then P.weights i else 0 := by
    refine (hP zIn).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
    simp only [iff_true_right hzInS, hIn_eq i]
  have hprob_out : (2 : ℝ) / 3 ≤
      ∑ i : Fin P.numProtocols, if (P.protocols i).eval u = false then P.weights i else 0 := by
    refine (hP zOut).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
    have hzOut_not : zOut ∉ S := hzOutSc
    simp only [iff_false_right hzOut_not, Bool.not_eq_true, hOut_eq i]
  have hsum1 :
      (∑ i : Fin P.numProtocols, if (P.protocols i).eval u = true then P.weights i else 0) +
        (∑ i : Fin P.numProtocols, if (P.protocols i).eval u = false then P.weights i else 0) =
      1 := by
    rw [← Finset.sum_add_distrib, ← P.sum_weights]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    cases (P.protocols i).eval u <;> simp
  linarith


end Papers.arxiv_2609_17082

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dudley Stark, "Poisson approximations of
   the number of fixed points in random multiset permutations", arXiv:2608.00710,
   https://arxiv.org/abs/2608.00710. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2608_00710.Derangements
public import Papers.arxiv_2608_00710.MeanVariance

import PaperLib.Probability.SteinMethod.ChenStein.MonotoneCoupling
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Poisson Approximation Upper Bounds for Multiset Fixed Points

Formalization of Section 3, Equation `\label{chen}`, the abstract Poisson
convergence headline (`c ≥ 1` and total-variation convergence to `Po(c)` whenever `λ → c`), and the
Section 3 `sqrtExampleSeq` convergence rate from Dudley Stark, *Poisson approximations of the
number of fixed points in random multiset permutations* (`arXiv:2608.00710`).

## Main declarations

- **Canonical monotone coupling for multiset permutations**:
  - `Papers.arxiv_2608_00710.multisetCouplingSpace`,
    `Papers.arxiv_2608_00710.multisetCouplingMeasure`,
    `Papers.arxiv_2608_00710.multisetCoupledPerm`: the switching coupling on
    `MultisetPerm a × ((α : MultisetPos a) → Fin (a α.1))` from Theorem `\label{mythm}`.
- **Main Poisson approximation bounds**:
  - `Papers.arxiv_2608_00710.tvDist_map_fixedPointCount_poissonMeasure_div_two_le`:
    Theorem `\label{mythm}`, explicit magic-factor total-variation bound.
  - `Papers.arxiv_2608_00710.tvDist_map_fixedPointCount_ones_poissonMeasure_one_div_two_le`,
    `Papers.arxiv_2608_00710.tvDist_perm_fixedPointCount_poissonMeasure_one_div_two_le`:
    Equation `\label{chen}`, `d_TV(L(W), Po(1)) ≤ 2(1 - e^{-1})/n` for `n ≥ 1`.
  - `Papers.arxiv_2608_00710.tvDist_map_fixedPointCount_poissonMeasure_div_two_le_sum_cube`,
    `Papers.arxiv_2608_00710.isBigO_tvDist_fixedPointCount_sum_cube`,
    `Papers.arxiv_2608_00710.isBigO_tvDist_fixedPointCount_maxBlock_mul_mean`,
    `Papers.arxiv_2608_00710.isBigO_tvDist_fixedPointCount_mean_rpow`:
    Corollary `\label{rate}`.
- **Poisson convergence and `sqrtExampleSeq` rate**:
  - `Papers.arxiv_2608_00710.tvDist_poissonMeasure_div_two_le_abs_sub`: total-variation
    continuity of `poissonMeasure` in the rate parameter.
  - `Papers.arxiv_2608_00710.tendsto_tvDist_fixedPointCount_zero_of_isLittleO`,
    `Papers.arxiv_2608_00710.ge_one_and_tendsto_tvDist_fixedPointCount_const`:
    `λ = o(n^{2/3})` convergence and the abstract theorem (`λ → c ⇒ c ≥ 1 ∧ d_TV(W_n, Po(c)) → 0`).
  - `Papers.arxiv_2608_00710.isBigO_sum_cube_div_sq_sqrtExampleSeq_sub`,
    `Papers.arxiv_2608_00710.isBigO_tvDist_sqrtExampleSeq_rpow_neg_half`:
    `O(n^{-1/2})` upper bound for `sqrtExampleSeq c` (`c > 1`).

## Source correspondence

- `multiset_fixed-f2.tex` (`arXiv:2608.00710`):
  - Abstract (`lines 198–200`), Eq. `\label{chen}` (`lines 234–236`), Section 3 Theorem
    `\label{mythm}` / `\label{mybound}` (`lines 557–593`), Corollary `\label{rate}` /
    `\label{corbound}` (`lines 595–619`), and `lines 621–633`.

## Formalization Notes

- Eq. `\label{mono}` (`lines 537–538`, `arXiv:2608.00710`) prints $I_\alpha$ rather than
  $I_\beta$ on the right-hand side (`J_{βα} ≥ I_α` / `J_{βα} ≤ I_α`); the literal-inequality
  counterexample on `Fin 18` is proved in `Papers.arxiv_2608_00710.PoissonErratum`.
-/

@[expose] public section

namespace Papers.arxiv_2608_00710

open Filter MeasureTheory ProbabilityTheory Set
open scoped Asymptotics BigOperators ENNReal Finset NNReal Nat Topology Papers.arxiv_2608_00710

section CouplingConstruction

/-- Probability space `Ω = MultisetPerm a × ((α : MultisetPos a) → Fin (a α.1))` supporting the
uniform multiset permutation and independent uniform switch choices at every position `α`. -/
abbrev multisetCouplingSpace {k : ℕ} (a : Fin k → ℕ) : Type :=
  MultisetPerm a × ((α : MultisetPos a) → Fin (a α.1))

local instance instNonemptyMultisetCouplingSpace {k : ℕ} (a : Fin k → ℕ) :
    Nonempty (multisetCouplingSpace a) :=
  ⟨⟨MultisetPerm.original a, fun α ↦ α.2⟩⟩

/-- Uniform probability measure on `multisetCouplingSpace a`. -/
noncomputable def multisetCouplingMeasure {k : ℕ} (a : Fin k → ℕ) :
    Measure (multisetCouplingSpace a) :=
  uniformOn Set.univ

/-- Definitional unfolding of `Papers.arxiv_2608_00710.multisetCouplingMeasure`. -/
theorem multisetCouplingMeasure_def {k : ℕ} (a : Fin k → ℕ) :
    multisetCouplingMeasure a = uniformOn Set.univ := rfl

instance instIsProbabilityMeasureMultisetCouplingMeasure {k : ℕ} (a : Fin k → ℕ) :
    IsProbabilityMeasure (multisetCouplingMeasure a) := by
  rw [multisetCouplingMeasure_def]; infer_instance

/-- Canonical switching map for Theorem `\label{mythm}`: if `w α = α.1`, keep `w`; otherwise swap
position `α` with the `r`-th position (in lexicographic order) carrying letter `α.1`. -/
noncomputable def multisetCoupledPerm {k : ℕ} (a : Fin k → ℕ) (α : MultisetPos a)
    (w : MultisetPerm a) (r : Fin (a α.1)) : MultisetPerm a :=
  if w α = α.1 then w
  else
    let S : Finset (MultisetPos a) := Finset.univ.filter (fun p : MultisetPos a ↦ w p = α.1)
    let q : MultisetPos a := (S.orderIsoOfFin (w.card_filter α.1) r).1
    Equiv.swap α q • w

/-- Definitional unfolding of `Papers.arxiv_2608_00710.multisetCoupledPerm`. -/
theorem multisetCoupledPerm_def {k : ℕ} (a : Fin k → ℕ) (α : MultisetPos a)
    (w : MultisetPerm a) (r : Fin (a α.1)) :
    multisetCoupledPerm a α w r =
      if w α = α.1 then w
      else
        let S : Finset (MultisetPos a) := Finset.univ.filter (fun p : MultisetPos a ↦ w p = α.1)
        let q : MultisetPos a := (S.orderIsoOfFin (w.card_filter α.1) r).1
        Equiv.swap α q • w := rfl

/-- When position `α` is already fixed (`w α = α.1`), `multisetCoupledPerm` leaves `w` unchanged. -/
@[simp]
theorem multisetCoupledPerm_of_eq {k : ℕ} (a : Fin k → ℕ) (α : MultisetPos a)
    {w : MultisetPerm a} (hw : w α = α.1) (r : Fin (a α.1)) :
    multisetCoupledPerm a α w r = w :=
  ite_eq_left hw

private lemma multisetCoupledPerm_pos_of_ne {k : ℕ} (a : Fin k → ℕ) (α : MultisetPos a)
    {w : MultisetPerm a} (hw : w α ≠ α.1) (r : Fin (a α.1)) :
    let S : Finset (MultisetPos a) := Finset.univ.filter (fun p : MultisetPos a ↦ w p = α.1)
    let q : MultisetPos a := (S.orderIsoOfFin (w.card_filter α.1) r).1
    multisetCoupledPerm a α w r = Equiv.swap α q • w ∧ w q = α.1 ∧ q ≠ α := by
  intro S q
  have hmem : q ∈ S := (S.orderIsoOfFin (w.card_filter α.1) r).2
  have hwq : w q = α.1 := (Finset.mem_filter.mp hmem).2
  have hqne : q ≠ α := fun h ↦ hw (h ▸ hwq)
  refine ⟨?_, hwq, hqne⟩
  dsimp only [multisetCoupledPerm]
  rw [ite_eq_right hw]

/-- `multisetCoupledPerm a α w r` always fixes position `α`:
`(multisetCoupledPerm a α w r) α = α.1`. -/
@[simp]
theorem multisetCoupledPerm_at_alpha {k : ℕ} (a : Fin k → ℕ) (α : MultisetPos a)
    (w : MultisetPerm a) (r : Fin (a α.1)) :
    multisetCoupledPerm a α w r α = α.1 := by
  by_cases hw : w α = α.1
  · rw [multisetCoupledPerm_of_eq a α hw, hw]
  · obtain ⟨heq, hwq, _⟩ := multisetCoupledPerm_pos_of_ne a α hw r
    rw [heq, MultisetPerm.smul_apply, Equiv.swap_inv, Equiv.swap_apply_left]
    exact hwq

private lemma multisetCoupledPerm_at_ne {k : ℕ} (a : Fin k → ℕ) (α : MultisetPos a)
    {w : MultisetPerm a} (hw : w α ≠ α.1) (r : Fin (a α.1)) :
    let S : Finset (MultisetPos a) := Finset.univ.filter (fun p : MultisetPos a ↦ w p = α.1)
    let q : MultisetPos a := (S.orderIsoOfFin (w.card_filter α.1) r).1
    multisetCoupledPerm a α w r q = w α ∧
      ∀ β : MultisetPos a, β ≠ α → β ≠ q → multisetCoupledPerm a α w r β = w β := by
  intro S q
  obtain ⟨heq, _, _⟩ := multisetCoupledPerm_pos_of_ne a α hw r
  refine ⟨?_, fun β hβα hβq ↦ ?_⟩
  · rw [heq, MultisetPerm.smul_apply, Equiv.swap_inv, Equiv.swap_apply_right]
  · rw [heq, MultisetPerm.smul_apply, Equiv.swap_inv, Equiv.swap_apply_of_ne_of_ne hβα hβq]

private lemma multisetCoupledPerm_symm_apply {k : ℕ} (a : Fin k → ℕ) (α : MultisetPos a)
    {w σ : MultisetPerm a} {q : MultisetPos a}
    (hw_rec : Equiv.swap α q • σ = w)
    (hq_mem : q ∈ Finset.univ.filter (fun p : MultisetPos a ↦ (Equiv.swap α q • σ) p = α.1))
    (r : Fin (a α.1))
    (hr : ((Finset.univ.filter (fun p : MultisetPos a ↦ w p = α.1)).orderIsoOfFin
        (w.card_filter α.1) r).1 = q) :
    ((Finset.univ.filter (fun p : MultisetPos a ↦ (Equiv.swap α q • σ) p = α.1)).orderIsoOfFin
      ((Equiv.swap α q • σ).card_filter α.1)).symm ⟨q, hq_mem⟩ = r := by
  subst hw_rec
  have hsub :
      ((Finset.univ.filter (fun p : MultisetPos a ↦ (Equiv.swap α q • σ) p = α.1)).orderIsoOfFin
        ((Equiv.swap α q • σ).card_filter α.1)) r = ⟨q, hq_mem⟩ := Subtype.ext hr
  rw [← hsub, OrderIso.symm_apply_apply]

private lemma card_pair_coupledPerm_eq_sum {k : ℕ} (a : Fin k → ℕ) (α : MultisetPos a)
    {σ : MultisetPerm a} (hσ : σ α = α.1) :
    (Finset.univ.filter (fun p : MultisetPerm a × Fin (a α.1) ↦
      multisetCoupledPerm a α p.1 p.2 = σ)).card = ∑ i : Fin k, a i := by
  classical
  let A : Finset (MultisetPerm a × Fin (a α.1)) :=
    Finset.univ.filter (fun p ↦ p.1 α = α.1 ∧ multisetCoupledPerm a α p.1 p.2 = σ)
  let B : Finset (MultisetPerm a × Fin (a α.1)) :=
    Finset.univ.filter (fun p ↦ p.1 α ≠ α.1 ∧ multisetCoupledPerm a α p.1 p.2 = σ)
  have hsplit :
      Finset.univ.filter (fun p : MultisetPerm a × Fin (a α.1) ↦
        multisetCoupledPerm a α p.1 p.2 = σ) = A ∪ B := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, A, B]
    by_cases hp : p.1 α = α.1 <;> simp [hp]
  have hdisj : Disjoint A B :=
    Finset.disjoint_left.mpr fun p hA hB ↦
      (Finset.mem_filter.mp hB).2.1 (Finset.mem_filter.mp hA).2.1
  have hA_eq : A = (Finset.univ : Finset (Fin (a α.1))).image (fun r ↦ (σ, r)) := by
    ext ⟨w, r⟩
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨hw, hc⟩
      have hws : w = σ := by simpa [multisetCoupledPerm, hw] using hc
      exact ⟨r, hws.symm, rfl⟩
    · rintro ⟨r', rfl, rfl⟩
      exact ⟨hσ, by simp [multisetCoupledPerm, hσ]⟩
  have hA_card : A.card = a α.1 := by
    rw [hA_eq, Finset.card_image_of_injective _ (fun r₁ r₂ h ↦ by cases h; rfl),
      Finset.card_univ, Fintype.card_fin]
  let T : Finset (MultisetPos a) := Finset.univ.filter (fun q : MultisetPos a ↦ σ q ≠ α.1)
  have hT_card : T.card = (∑ i : Fin k, a i) - a α.1 := by
    have hsplit_pos := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (MultisetPos a))) (fun q : MultisetPos a ↦ σ q = α.1)
    rw [Finset.card_univ, card_multisetPos a, σ.card_filter α.1] at hsplit_pos
    change a α.1 + T.card = ∑ i : Fin k, a i at hsplit_pos
    omega
  let psi : T → MultisetPerm a × Fin (a α.1) := fun q ↦
    let w : MultisetPerm a := Equiv.swap α q.1 • σ
    let S : Finset (MultisetPos a) := Finset.univ.filter (fun p : MultisetPos a ↦ w p = α.1)
    (w, (S.orderIsoOfFin (w.card_filter α.1)).symm
      ⟨q.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        change (Equiv.swap α q.1 • σ) q.1 = α.1
        rw [MultisetPerm.smul_apply, Equiv.swap_inv, Equiv.swap_apply_right]
        exact hσ⟩⟩)
  have hB_card : B.card = T.card := by
    rw [← Fintype.card_coe T, ← Finset.card_univ]
    symm
    refine Finset.card_bij (fun q _ ↦ psi q)
      (fun q _ ↦ by
        have hqne_val : σ q.1 ≠ α.1 := (Finset.mem_filter.mp q.2).2
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
        let w : MultisetPerm a := Equiv.swap α q.1 • σ
        have hw_alpha : w α ≠ α.1 := by
          change (Equiv.swap α q.1 • σ) α ≠ α.1
          rw [MultisetPerm.smul_apply, Equiv.swap_inv, Equiv.swap_apply_left]
          exact hqne_val
        refine ⟨hw_alpha, ?_⟩
        dsimp only [psi, multisetCoupledPerm]
        rw [ite_eq_right hw_alpha]
        let S : Finset (MultisetPos a) := Finset.univ.filter (fun p : MultisetPos a ↦ w p = α.1)
        have hq_mem : q.1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          change (Equiv.swap α q.1 • σ) q.1 = α.1
          rw [MultisetPerm.smul_apply, Equiv.swap_inv, Equiv.swap_apply_right]
          exact hσ⟩
        have heq_q :
            ((S.orderIsoOfFin (w.card_filter α.1))
              ((S.orderIsoOfFin (w.card_filter α.1)).symm ⟨q.1, hq_mem⟩)).1 = q.1 := by
          rw [OrderIso.apply_symm_apply]
        change Equiv.swap α ((S.orderIsoOfFin (w.card_filter α.1))
          ((S.orderIsoOfFin (w.card_filter α.1)).symm ⟨q.1, hq_mem⟩)).1 • w = σ
        rw [heq_q]
        dsimp [w]
        rw [← mul_smul, Equiv.swap_mul_self, one_smul])
      (fun q₁ _ q₂ _ h ↦ by
        have hq1 : σ q₁.1 ≠ α.1 := (Finset.mem_filter.mp q₁.2).2
        by_contra hne
        have hne_val : q₁.1 ≠ q₂.1 := fun hq ↦ hne (Subtype.ext hq)
        have hne_α1 : q₁.1 ≠ α := fun h' ↦ hq1 (h' ▸ hσ)
        have h2 := congrArg (fun p : MultisetPerm a × Fin (a α.1) ↦ p.1 q₁.1) h
        dsimp only [psi] at h2
        rw [MultisetPerm.smul_apply, MultisetPerm.smul_apply, Equiv.swap_inv, Equiv.swap_inv,
          Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hne_α1 hne_val] at h2
        exact hq1 (h2.symm.trans hσ))
      (fun ⟨w, r⟩ hp ↦ by
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        obtain ⟨hw_ne, hcoup⟩ := hp
        obtain ⟨hswap, _, _⟩ := multisetCoupledPerm_pos_of_ne a α hw_ne r
        let S : Finset (MultisetPos a) :=
          Finset.univ.filter (fun p : MultisetPos a ↦ w p = α.1)
        let q : MultisetPos a := (S.orderIsoOfFin (w.card_filter α.1) r).1
        have hσ_eq : σ = Equiv.swap α q • w := hcoup.symm.trans hswap
        have hσq : σ q = w α := by
          rw [hσ_eq, MultisetPerm.smul_apply, Equiv.swap_inv, Equiv.swap_apply_right]
        have hqT : q ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσq ▸ hw_ne⟩
        refine ⟨⟨q, hqT⟩, Finset.mem_univ _, ?_⟩
        have hw_rec : Equiv.swap α q • σ = w := by
          rw [hσ_eq, ← mul_smul, Equiv.swap_mul_self, one_smul]
        refine Prod.ext hw_rec ?_
        dsimp only [psi]
        have hq_mem : q ∈ Finset.univ.filter (fun p : MultisetPos a ↦
            (Equiv.swap α q • σ) p = α.1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [MultisetPerm.smul_apply, Equiv.swap_inv, Equiv.swap_apply_right]
            exact hσ⟩
        exact multisetCoupledPerm_symm_apply a α hw_rec hq_mem r rfl)
  have ha_le : a α.1 ≤ ∑ i : Fin k, a i :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ α.1)
  rw [hsplit, Finset.card_union_of_disjoint hdisj, hA_card, hB_card, hT_card]
  omega

private lemma card_coupledPerm_fiber_eq {k : ℕ} (a : Fin k → ℕ) (α : MultisetPos a)
    {σ : MultisetPerm a} (hσ : σ α = α.1) :
    (Finset.univ.filter (fun ω : multisetCouplingSpace a ↦
      multisetCoupledPerm a α ω.1 (ω.2 α) = σ)).card =
      (∑ i : Fin k, a i) *
        Fintype.card ((β : {β : MultisetPos a // β ≠ α}) → Fin (a β.1.1)) := by
  classical
  let Rest := (β : {β : MultisetPos a // β ≠ α}) → Fin (a β.1.1)
  let e : multisetCouplingSpace a ≃ (MultisetPerm a × Fin (a α.1)) × Rest :=
    { toFun := fun ω ↦ ((ω.1, ω.2 α), fun β ↦ ω.2 β.1)
      invFun := fun z ↦ (z.1.1, fun β ↦ if h : β = α then h ▸ z.1.2 else z.2 ⟨β, h⟩)
      left_inv := fun ⟨w, g⟩ ↦ Prod.ext rfl (funext fun β ↦ by
        dsimp only
        by_cases h : β = α
        · subst h; simp
        · rw [dite_eq_right h])
      right_inv := fun ⟨⟨w, r⟩, f⟩ ↦ Prod.ext (Prod.ext rfl (by simp)) (funext fun β ↦ by
        dsimp only
        rw [dite_eq_right β.2]) }
  have hfilt :
      (Finset.univ.filter (fun ω : multisetCouplingSpace a ↦
        multisetCoupledPerm a α ω.1 (ω.2 α) = σ)).card =
        (Finset.univ.filter (fun z : (MultisetPerm a × Fin (a α.1)) × Rest ↦
          multisetCoupledPerm a α z.1.1 z.1.2 = σ)).card := by
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.subtypeEquiv e fun ω ↦ Iff.rfl)
  rw [hfilt]
  have hprod :
      Finset.univ.filter (fun z : (MultisetPerm a × Fin (a α.1)) × Rest ↦
        multisetCoupledPerm a α z.1.1 z.1.2 = σ) =
        (Finset.univ.filter (fun p : MultisetPerm a × Fin (a α.1) ↦
          multisetCoupledPerm a α p.1 p.2 = σ)) ×ˢ (Finset.univ : Finset Rest) := by
    ext ⟨p, f⟩; simp
  rw [hprod, Finset.card_product, Finset.card_univ, card_pair_coupledPerm_eq_sum a α hσ]

private lemma card_multisetCouplingSpace {k : ℕ} (a : Fin k → ℕ) (α : MultisetPos a) :
    Fintype.card (multisetCouplingSpace a) =
      Fintype.card (MultisetPerm a) * a α.1 *
        Fintype.card ((β : {β : MultisetPos a // β ≠ α}) → Fin (a β.1.1)) := by
  classical
  let Rest := (β : {β : MultisetPos a // β ≠ α}) → Fin (a β.1.1)
  let e : ((β : MultisetPos a) → Fin (a β.1)) ≃ Fin (a α.1) × Rest :=
    { toFun := fun g ↦ (g α, fun β ↦ g β.1)
      invFun := fun z β ↦ if h : β = α then h ▸ z.1 else z.2 ⟨β, h⟩
      left_inv := fun g ↦ funext fun β ↦ by
        dsimp only
        by_cases h : β = α
        · subst h; simp
        · rw [dite_eq_right h]
      right_inv := fun ⟨r, f⟩ ↦ Prod.ext (by simp) (funext fun β ↦ by
        dsimp only
        rw [dite_eq_right β.2]) }
  rw [Fintype.card_prod, Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin, mul_assoc]

private lemma map_fst_multisetCouplingMeasure {k : ℕ} (a : Fin k → ℕ) :
    (multisetCouplingMeasure a).map Prod.fst = multisetUniformMeasure a := by
  classical
  apply Measure.ext_of_singleton
  intro w₀
  have hm_lhs : ((multisetCouplingMeasure a).map Prod.fst) {w₀} ≠ ⊤ := measure_ne_top _ _
  have hm_rhs : (multisetUniformMeasure a) {w₀} ≠ ⊤ := measure_ne_top _ _
  rw [← ENNReal.ofReal_toReal hm_lhs, ← ENNReal.ofReal_toReal hm_rhs]
  congr 1
  change ((multisetCouplingMeasure a).map Prod.fst).real {w₀} = (multisetUniformMeasure a).real {w₀}
  rw [multisetCouplingMeasure_def, multisetUniformMeasure_def,
    ← Finset.coe_univ (α := multisetCouplingSpace a),
    Finset.measureReal_map_uniformOn_finset_apply _ _ (measurableSet_singleton w₀),
    ← Finset.coe_singleton w₀, Finset.uniformOn_univ_real_finset,
    Finset.card_singleton, Nat.cast_one, Finset.card_univ]
  let e : {ω : multisetCouplingSpace a // ω.1 ∈ (({w₀} : Finset (MultisetPerm a)) : Set _)} ≃
      ((α : MultisetPos a) → Fin (a α.1)) :=
    { toFun := fun ω ↦ ω.1.2
      invFun := fun g ↦ ⟨⟨w₀, g⟩, Finset.mem_singleton_self w₀⟩
      left_inv := fun ⟨⟨w, g⟩, hw⟩ ↦
        Subtype.ext (Prod.ext ((Finset.mem_singleton.mp hw).symm) rfl)
      right_inv := fun _ ↦ rfl }
  have hcard :
      (Finset.univ.filter (fun ω : multisetCouplingSpace a ↦
        ω.1 = w₀)).card =
        Fintype.card ((α : MultisetPos a) → Fin (a α.1)) := by
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.trans (Equiv.subtypeEquivRight fun ω ↦ by simp) e)
  have hf_ne : (Fintype.card ((α : MultisetPos a) → Fin (a α.1)) : ℝ) ≠ 0 := by
    rw [Nat.cast_ne_zero]
    exact Fintype.card_pos_iff.mpr ⟨fun α ↦ α.2⟩ |>.ne'
  simp only [Finset.mem_coe, Finset.mem_singleton]
  rw [hcard, Fintype.card_prod, Nat.cast_mul, div_mul_cancel_right₀ hf_ne, one_div]

private lemma map_coupledPerm_eq_cond {k : ℕ} (a : Fin k → ℕ) (α : MultisetPos a) :
    (multisetCouplingMeasure a).map (fun ω ↦ multisetCoupledPerm a α ω.1 (ω.2 α)) =
      (multisetUniformMeasure a)[|{w : MultisetPerm a | w α = α.1}] := by
  classical
  have hα_pos : 0 < a α.1 := α.2.pos
  have hsum_pos : 0 < ∑ i : Fin k, a i :=
    lt_of_lt_of_le hα_pos (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ α.1))
  have hE_prob : (multisetUniformMeasure a).real {w : MultisetPerm a | w α = α.1} =
      (a α.1 : ℝ) / (∑ i : Fin k, a i : ℝ) :=
    multisetUniformMeasure_real_eval_eq a α α.1
  apply Measure.ext_of_singleton
  intro σ
  have hm_top_lhs :
      ((multisetCouplingMeasure a).map (fun ω ↦ multisetCoupledPerm a α ω.1 (ω.2 α))) {σ} ≠ ⊤ :=
    measure_ne_top _ _
  have hm_top_rhs :
      ((multisetUniformMeasure a)[|{w : MultisetPerm a | w α = α.1}]) {σ} ≠ ⊤ :=
    measure_ne_top _ _
  rw [← ENNReal.ofReal_toReal hm_top_lhs, ← ENNReal.ofReal_toReal hm_top_rhs]
  congr 1
  change ((multisetCouplingMeasure a).map
      (fun ω ↦ multisetCoupledPerm a α ω.1 (ω.2 α))).real {σ} =
    ((multisetUniformMeasure a)[|{w : MultisetPerm a | w α = α.1}]).real {σ}
  rw [multisetCouplingMeasure_def, ← Finset.coe_univ (α := multisetCouplingSpace a),
    Finset.measureReal_map_uniformOn_finset_apply _ _ (measurableSet_singleton σ)]
  simp only [Set.mem_singleton_iff]
  by_cases hσ : σ α = α.1
  · rw [Finset.card_univ, card_coupledPerm_fiber_eq a α hσ, card_multisetCouplingSpace a α]
    have hc1 : (Fintype.card ((β : {β : MultisetPos a // β ≠ α}) → Fin (a β.1.1)) : ℝ) ≠ 0 := by
      rw [Nat.cast_ne_zero]
      exact (Fintype.card_pos_iff.mpr ⟨fun β ↦ β.1.2⟩).ne'
    have hc2 : (a α.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hα_pos.ne'
    have hc3 : (Fintype.card (MultisetPerm a) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by rw [card_multisetPerm]; exact (Nat.multinomial_pos _ _).ne')
    have hc4 : (∑ i : Fin k, (a i : ℝ)) ≠ 0 := by exact_mod_cast hsum_pos.ne'
    have hlhs :
        (((∑ i : Fin k, a i) *
            Fintype.card ((β : {β : MultisetPos a // β ≠ α}) → Fin (a β.1.1)) : ℕ) : ℝ) /
          ((Fintype.card (MultisetPerm a) * a α.1 *
            Fintype.card ((β : {β : MultisetPos a // β ≠ α}) → Fin (a β.1.1)) : ℕ) : ℝ) =
        ((∑ i : Fin k, (a i : ℝ)) / (a α.1 : ℝ)) *
          (1 / (Fintype.card (MultisetPerm a) : ℝ)) := by
      push_cast; field_simp
    have hrhs :
        ((multisetUniformMeasure a)[|{w : MultisetPerm a | w α = α.1}]).real {σ} =
          ((∑ i : Fin k, (a i : ℝ)) / (a α.1 : ℝ)) *
            (1 / (Fintype.card (MultisetPerm a) : ℝ)) := by
      have hsing : (multisetUniformMeasure a).real {σ} =
          1 / (Fintype.card (MultisetPerm a) : ℝ) := by
        rw [multisetUniformMeasure_def, ← Finset.coe_singleton, Finset.uniformOn_univ_real_finset,
          Finset.card_singleton, Nat.cast_one]
      have hinter : {w : MultisetPerm a | w α = α.1} ∩ {σ} = {σ} :=
        Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hσ)
      rw [measureReal_def, cond_apply (MeasurableSet.of_discrete), hinter, ENNReal.toReal_mul,
        ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, hE_prob, hsing, inv_div]
    exact hlhs.trans hrhs.symm
  · have hfilt : Finset.univ.filter (fun ω : multisetCouplingSpace a ↦
        multisetCoupledPerm a α ω.1 (ω.2 α) = σ) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro ω _ hω
      exact hσ (hω ▸ multisetCoupledPerm_at_alpha a α ω.1 (ω.2 α))
    rw [hfilt, Finset.card_empty, Nat.cast_zero, zero_div, measureReal_def,
      cond_apply (MeasurableSet.of_discrete),
      Set.inter_comm, Set.singleton_inter_eq_empty.mpr (by simpa using hσ),
      measure_empty, mul_zero, ENNReal.toReal_zero]

private lemma coupled_ind_mono {k : ℕ} (a : Fin k → ℕ) (α β : MultisetPos a)
    (w : MultisetPerm a) (r : Fin (a α.1)) :
    (β.1 ≠ α.1 → fixedInd a β w ≤ fixedInd a β (multisetCoupledPerm a α w r)) ∧
      (β.1 = α.1 → β ≠ α → fixedInd a β (multisetCoupledPerm a α w r) ≤ fixedInd a β w) := by
  by_cases hw : w α = α.1
  · simp [multisetCoupledPerm, hw]
  · let S : Finset (MultisetPos a) := Finset.univ.filter (fun p : MultisetPos a ↦ w p = α.1)
    let q : MultisetPos a := (S.orderIsoOfFin (w.card_filter α.1) r).1
    obtain ⟨_, hwq, _⟩ := multisetCoupledPerm_pos_of_ne a α hw r
    have ⟨hat_q, hat_other⟩ := multisetCoupledPerm_at_ne a α hw r
    constructor
    · intro hne
      by_cases hβq : β = q
      · subst hβq
        have hfix0 : w q ≠ q.1 := fun h ↦ hne (hwq.symm.trans h).symm
        simp [fixedInd_def, hfix0]
      · have hβα : β ≠ α := fun h ↦ hne (congrArg MultisetPos.fst h)
        have hat := hat_other β hβα hβq
        simp [fixedInd_def, hat]
    · intro heq hβα
      by_cases hβq : β = q
      · subst hβq
        have hfix0 : multisetCoupledPerm a α w r q ≠ q.1 := by
          rw [hat_q]; exact fun h ↦ hw (h.trans heq)
        simp [fixedInd_def, hfix0]
      · have hat := hat_other β hβα hβq
        simp [fixedInd_def, hat]

end CouplingConstruction

section MainUpperBounds

/-- **Theorem `\label{mythm}`**: Monotone-coupling Poisson approximation bound
for the number of fixed points `W = MultisetPerm.fixedPointCount` under `multisetUniformMeasure a`:
$$\mathrm{d}_{\mathrm{TV}}(\mathcal{L}(W), \mathrm{Po}(\lambda)) \le
\frac{1 - e^{-\lambda}}{\lambda}
\left(\sum_{i=1}^k \frac{a_i^3}{n^2} +
\sum_{i=1}^k \frac{a_i^2(a_i - 1)}{n(n - 1)}\left(1 - \frac{a_i}{n}\right) +
\frac{2}{n^2(n - 1)}\sum_{i < j} a_i^2 a_j^2\right).$$ -/
theorem tvDist_map_fixedPointCount_poissonMeasure_div_two_le {k : ℕ} (a : Fin k → ℕ) :
    let n : ℝ := ∑ i : Fin k, (a i : ℝ)
    let lam : ℝ := multisetFixedMean a
    tvDist ((multisetUniformMeasure a).map MultisetPerm.fixedPointCount)
        (poissonMeasure lam.toNNReal) / 2 ≤
      ((1 - Real.exp (-lam)) / lam) *
        (∑ i : Fin k, (a i : ℝ) ^ 3 / n ^ 2 +
          ∑ i : Fin k, ((a i : ℝ) ^ 2 * ((a i : ℝ) - 1) / (n * (n - 1))) *
            (1 - (a i : ℝ) / n) +
          (2 / (n ^ 2 * (n - 1))) *
            ∑ i : Fin k, ∑ j ∈ Finset.Ioi i, (a i : ℝ) ^ 2 * (a j : ℝ) ^ 2) := by
  intro n lam
  by_cases ha0 : ∑ i : Fin k, a i = 0
  · have hlam0 : lam = 0 := multisetFixedMean_eq_zero_of_sum_eq_zero ha0
    have h0 : ∀ i : Fin k, a i = 0 := fun i ↦ Nat.eq_zero_of_le_zero
      (ha0 ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
    have hW0 : (MultisetPerm.fixedPointCount : MultisetPerm a → ℕ) = fun _ ↦ 0 := funext fun w ↦ by
      rw [MultisetPerm.fixedPointCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro p _
      exact absurd p.2.pos (by simp [h0 p.1])
    rw [hW0, Measure.map_const, measure_univ, one_smul, hlam0, Real.toNNReal_zero,
      TauCeti.Probability.poissonMeasure_zero, tvDist_self, zero_div, div_zero, zero_mul]
  have ha_pos : 0 < ∑ i : Fin k, a i := Nat.pos_of_ne_zero ha0
  have hn_pos : 0 < n := by dsimp [n]; exact_mod_cast ha_pos
  let P : Measure (multisetCouplingSpace a) := multisetCouplingMeasure a
  let I : MultisetPos a → multisetCouplingSpace a → ℕ := fun α ω ↦ fixedInd a α ω.1
  let J : MultisetPos a → MultisetPos a → multisetCouplingSpace a → ℕ :=
    fun β α ω ↦ fixedInd a β (multisetCoupledPerm a α ω.1 (ω.2 α))
  let ΓNeg : MultisetPos a → Finset (MultisetPos a) :=
    fun α ↦ Finset.univ.filter (fun β : MultisetPos a ↦ β.1 = α.1 ∧ β ≠ α)
  let ΓPos : MultisetPos a → Finset (MultisetPos a) :=
    fun α ↦ Finset.univ.filter (fun β : MultisetPos a ↦ β.1 ≠ α.1)
  let ΓZero : MultisetPos a → Finset (MultisetPos a) := fun _ ↦ ∅
  have hpart_union (α : MultisetPos a) :
      ΓNeg α ∪ ΓPos α ∪ ΓZero α = Finset.univ.erase α := by
    ext β
    simp only [ΓNeg, ΓPos, ΓZero, Finset.union_empty, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_erase]
    by_cases h1 : β.1 = α.1 <;> by_cases h2 : β = α <;> simp [h1, h2]
  have hpart_disj1 (α : MultisetPos a) : Disjoint (ΓNeg α) (ΓPos α) :=
    Finset.disjoint_left.mpr fun β h1 h2 ↦
      (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2.1
  have hpart_disj2 (α : MultisetPos a) : Disjoint (ΓNeg α ∪ ΓPos α) (ΓZero α) :=
    Finset.disjoint_empty_right _
  have hmono_neg (α : MultisetPos a) (β : MultisetPos a) (hβ : β ∈ ΓNeg α) :
      ∀ᵐ ω ∂P, J β α ω ≤ I β ω := by
    have hmem := (Finset.mem_filter.mp hβ).2
    exact Filter.Eventually.of_forall fun ω ↦ (coupled_ind_mono a α β ω.1 (ω.2 α)).2 hmem.1 hmem.2
  have hmono_pos (α : MultisetPos a) (β : MultisetPos a) (hβ : β ∈ ΓPos α) :
      ∀ᵐ ω ∂P, I β ω ≤ J β α ω := by
    have hmem := (Finset.mem_filter.mp hβ).2
    exact Filter.Eventually.of_forall fun ω ↦ (coupled_ind_mono a α β ω.1 (ω.2 α)).1 hmem
  have hcoupling (α : MultisetPos a) (_ : P {ω | I α ω = 1} ≠ 0) :
      P.map (fun ω β ↦ J β α ω) = (P[|{ω | I α ω = 1}]).map (fun ω β ↦ I β ω) := by
    let F : MultisetPerm a → (MultisetPos a → ℕ) := fun w β ↦ fixedInd a β w
    have hF_meas : Measurable F := .of_discrete
    have hcoup := map_coupledPerm_eq_cond a α
    have hlhs : P.map (fun ω β ↦ J β α ω) =
        (P.map (fun ω ↦ multisetCoupledPerm a α ω.1 (ω.2 α))).map F := by
      rw [Measure.map_map hF_meas .of_discrete]; rfl
    have hcond_eq : (P[|{ω | I α ω = 1}]).map Prod.fst =
        (multisetUniformMeasure a)[|{w : MultisetPerm a | w α = α.1}] := by
      let E₀ : Set (MultisetPerm a) := {w : MultisetPerm a | w α = α.1}
      have hpre : {ω : multisetCouplingSpace a | I α ω = 1} = Prod.fst ⁻¹' E₀ := by
        ext ⟨w, g⟩; simp [I, E₀]
      have hcond_pre : (P[|Prod.fst ⁻¹' E₀]).map Prod.fst =
          ((P.map Prod.fst)[|E₀]) := by
        ext s hs
        rw [Measure.map_apply Measurable.of_discrete hs,
          cond_apply (MeasurableSet.of_discrete),
          cond_apply (MeasurableSet.of_discrete),
          Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
          Measure.map_apply Measurable.of_discrete (MeasurableSet.of_discrete.inter hs),
          Set.preimage_inter]
      rw [hpre, hcond_pre, map_fst_multisetCouplingMeasure]
    have hrhs : (P[|{ω | I α ω = 1}]).map (fun ω β ↦ I β ω) =
        ((P[|{ω | I α ω = 1}]).map Prod.fst).map F := by
      rw [Measure.map_map hF_meas .of_discrete]; rfl
    rw [hlhs, hcoup, hrhs, hcond_eq]
  have hbound := tvDist_map_sum_indicator_poissonMeasure_div_two_le_of_monotoneCoupling
    (fun _ ↦ .of_discrete) (fun α ω ↦ fixedInd_eq_zero_or_one a α ω.1)
    (fun _ _ ↦ .of_discrete) hcoupling hpart_union hpart_disj1 hpart_disj2 hmono_neg hmono_pos
  have hW_law : P.map (fun ω ↦ ∑ α, I α ω) =
      (multisetUniformMeasure a).map MultisetPerm.fixedPointCount := by
    have hfun : (fun ω : multisetCouplingSpace a ↦ ∑ α, I α ω) =
        MultisetPerm.fixedPointCount ∘ Prod.fst := funext fun ω ↦ by
      simp [I, fixedPointCount_eq_sum_fixedInd]
    rw [hfun, ← Measure.map_map .of_discrete .of_discrete, map_fst_multisetCouplingMeasure]
  have hpi (α : MultisetPos a) : ∫ ω, (I α ω : ℝ) ∂P = (a α.1 : ℝ) / n := by
    have hm := congrArg (fun μ : Measure (MultisetPerm a) ↦
      ∫ w : MultisetPerm a, (fixedInd a α w : ℝ) ∂μ) (map_fst_multisetCouplingMeasure a)
    rw [integral_map .of_discrete .of_discrete] at hm
    simpa [I, n] using hm.trans (integral_fixedInd a α)
  have hlam_eq : (∑ α : MultisetPos a, ∫ ω, (I α ω : ℝ) ∂P) = lam := by
    simp_rw [hpi]
    rw [Fintype.sum_equiv (multisetPosEquivSigma a) _
      (fun x : (i : Fin k) × Fin (a i) ↦ (a x.1 : ℝ) / n) (fun _ ↦ by simp),
      Fintype.sum_sigma]
    dsimp [lam]; rw [multisetFixedMean_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, n]; ring
  have hcov_eq (α β : MultisetPos a) :
      cov[fun ω ↦ (I α ω : ℝ), fun ω ↦ (I β ω : ℝ); P] =
        cov[fun w ↦ (fixedInd a α w : ℝ), fun w ↦ (fixedInd a β w : ℝ);
          multisetUniformMeasure a] := by
    let g : MultisetPerm a → ℝ := fun w ↦ (fixedInd a α w : ℝ)
    let h : MultisetPerm a → ℝ := fun w ↦ (fixedInd a β w : ℝ)
    have h1 : P.map Prod.fst = multisetUniformMeasure a := map_fst_multisetCouplingMeasure a
    have hI : cov[fun ω ↦ g ω.1, fun ω ↦ h ω.1; P] =
        cov[g, h; P.map Prod.fst] :=
      (covariance_map (X := g) (Y := h) (μ := P) (Z := Prod.fst)
        .of_discrete .of_discrete .of_discrete).symm
    simpa [I, g, h, h1] using hI
  have hS1 : (∑ α : MultisetPos a, (∫ ω, (I α ω : ℝ) ∂P) ^ 2) =
      ∑ i : Fin k, (a i : ℝ) ^ 3 / n ^ 2 := by
    simp_rw [hpi]
    rw [Fintype.sum_equiv (multisetPosEquivSigma a) _
      (fun x : (i : Fin k) × Fin (a i) ↦ ((a x.1 : ℝ) / n) ^ 2) (fun _ ↦ by simp),
      Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hS2 :
      (∑ α : MultisetPos a, ∑ β ∈ ΓNeg α,
        |cov[fun ω ↦ (I α ω : ℝ), fun ω ↦ (I β ω : ℝ); P]|) =
      ∑ i : Fin k, ((a i : ℝ) ^ 2 * ((a i : ℝ) - 1) / (n * (n - 1))) *
        (1 - (a i : ℝ) / n) := by
    have hcov_same (α β : MultisetPos a) (hβ : β ∈ ΓNeg α) :
        |cov[fun ω ↦ (I α ω : ℝ), fun ω ↦ (I β ω : ℝ); P]| =
          -cov[fun w ↦ (fixedInd a α w : ℝ), fun w ↦ (fixedInd a β w : ℝ);
            multisetUniformMeasure a] := by
      have hmem := (Finset.mem_filter.mp hβ).2
      rw [hcov_eq, covariance_fixedInd_same_block a hmem.2.symm hmem.1.symm]
      have hle : (a α.1 : ℝ) / n ≤ 1 := div_le_one_of_le₀
        (Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ α.1)) hn_pos.le
      have hn1_pos : (0 : ℝ) < n - 1 := by
        have hgt : 1 < ∑ i : Fin k, a i := by
          have ha2 : 2 ≤ a α.1 := by
            have hne : (hmem.1 ▸ β.2 : Fin (a α.1)) ≠ α.2 :=
              fun h ↦ hmem.2 (MultisetPos.ext hmem.1 h)
            exact (Finset.card_pair hne) ▸
              (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
          exact lt_of_lt_of_le ha2
            (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ α.1))
        dsimp [n]; linarith [show (1 : ℝ) < (∑ i : Fin k, (a i : ℝ)) from by exact_mod_cast hgt]
      rw [neg_mul, abs_neg, abs_of_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _)
        (mul_nonneg hn_pos.le hn1_pos.le)) (sub_nonneg.mpr hle))]
      simp [n]
    have hrew (α : MultisetPos a) :
        (∑ β ∈ ΓNeg α, |cov[fun ω ↦ (I α ω : ℝ), fun ω ↦ (I β ω : ℝ); P]|) =
          -∑ β ∈ ΓNeg α, cov[fun w ↦ (fixedInd a α w : ℝ), fun w ↦ (fixedInd a β w : ℝ);
            multisetUniformMeasure a] := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun β hβ ↦ hcov_same α β hβ
    simp_rw [hrew, Finset.sum_neg_distrib]
    rw [Fintype.sum_equiv (multisetPosEquivSigma a) _ (fun x ↦ ∑ β ∈ ΓNeg ⟨x.1, x.2⟩,
      cov[fun w ↦ (fixedInd a ⟨x.1, x.2⟩ w : ℝ), fun w ↦ (fixedInd a β w : ℝ);
        multisetUniformMeasure a]) (fun _ ↦ by simp), Fintype.sum_sigma]
    have heach (i : Fin k) (j₁ : Fin (a i)) :
        (∑ β ∈ ΓNeg ⟨i, j₁⟩, cov[fun w ↦ (fixedInd a ⟨i, j₁⟩ w : ℝ),
          fun w ↦ (fixedInd a β w : ℝ); multisetUniformMeasure a]) =
        ∑ j₂ ∈ Finset.univ.erase j₁, cov[fun w ↦ (fixedInd a ⟨i, j₁⟩ w : ℝ),
          fun w ↦ (fixedInd a ⟨i, j₂⟩ w : ℝ); multisetUniformMeasure a] := by
      symm
      refine Finset.sum_bij (fun j₂ _ ↦ (⟨i, j₂⟩ : MultisetPos a))
        (fun j₂ hj₂ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, fun h ↦ by
          exact (Finset.mem_erase.mp hj₂).1 (by cases h; rfl)⟩)
        (fun j₂ _ j₂' _ h ↦ by cases h; rfl)
        (fun β hβ ↦ by
          have hmem := (Finset.mem_filter.mp hβ).2
          have h1 : β.1 = i := hmem.1
          let j₂ : Fin (a i) := h1 ▸ β.2
          refine ⟨j₂, Finset.mem_erase.mpr ⟨fun heq ↦ hmem.2 ?_, Finset.mem_univ _⟩, ?_⟩
          · exact MultisetPos.ext h1 (by simp [j₂, heq])
          · exact (MultisetPos.ext h1 (by simp [j₂])).symm)
        (fun _ _ ↦ rfl)
    simp_rw [heach]
    rw [sum_covariance_fixedInd_same_block a, neg_neg]
  have hS3 :
      (∑ α : MultisetPos a, ∑ β ∈ ΓPos α,
        cov[fun ω ↦ (I α ω : ℝ), fun ω ↦ (I β ω : ℝ); P]) =
      (2 / (n ^ 2 * (n - 1))) *
        ∑ i : Fin k, ∑ j ∈ Finset.Ioi i, (a i : ℝ) ^ 2 * (a j : ℝ) ^ 2 := by
    have hcov_ne (α β : MultisetPos a) :
        cov[fun ω ↦ (I α ω : ℝ), fun ω ↦ (I β ω : ℝ); P] =
          cov[fun w ↦ (fixedInd a α w : ℝ), fun w ↦ (fixedInd a β w : ℝ);
            multisetUniformMeasure a] := hcov_eq α β
    simp_rw [hcov_ne]
    rw [Fintype.sum_equiv (multisetPosEquivSigma a) _ (fun x ↦ ∑ β ∈ ΓPos ⟨x.1, x.2⟩,
      cov[fun w ↦ (fixedInd a ⟨x.1, x.2⟩ w : ℝ), fun w ↦ (fixedInd a β w : ℝ);
        multisetUniformMeasure a]) (fun _ ↦ by simp), Fintype.sum_sigma]
    have heach (i₁ : Fin k) (j₁ : Fin (a i₁)) :
        (∑ β ∈ ΓPos ⟨i₁, j₁⟩, cov[fun w ↦ (fixedInd a ⟨i₁, j₁⟩ w : ℝ),
          fun w ↦ (fixedInd a β w : ℝ); multisetUniformMeasure a]) =
        ∑ i₂ ∈ Finset.univ.erase i₁, ∑ j₂ : Fin (a i₂),
          cov[fun w ↦ (fixedInd a ⟨i₁, j₁⟩ w : ℝ),
            fun w ↦ (fixedInd a ⟨i₂, j₂⟩ w : ℝ); multisetUniformMeasure a] := by
      let f : MultisetPos a → ℝ := fun β ↦
        cov[fun w ↦ (fixedInd a ⟨i₁, j₁⟩ w : ℝ),
          fun w ↦ (fixedInd a β w : ℝ); multisetUniformMeasure a]
      have hsub1 : (∑ β ∈ ΓPos ⟨i₁, j₁⟩, f β) =
          ∑ β : MultisetPos a, if β.1 ≠ i₁ then f β else 0 := by
        dsimp [ΓPos]; rw [← Finset.sum_filter]
      have hsub2 : (∑ β : MultisetPos a, if β.1 ≠ i₁ then f β else 0) =
          ∑ x : (i₂ : Fin k) × Fin (a i₂), if x.1 ≠ i₁ then f ⟨x.1, x.2⟩ else 0 :=
        Fintype.sum_equiv (multisetPosEquivSigma a) _
          (fun x ↦ if x.1 ≠ i₁ then f ⟨x.1, x.2⟩ else 0) (fun β ↦ rfl)
      rw [show (∑ β ∈ ΓPos ⟨i₁, j₁⟩, cov[fun w ↦ (fixedInd a ⟨i₁, j₁⟩ w : ℝ),
          fun w ↦ (fixedInd a β w : ℝ); multisetUniformMeasure a]) = ∑ β ∈ ΓPos ⟨i₁, j₁⟩, f β
        from rfl, hsub1, hsub2, Fintype.sum_sigma]
      have hrew_i (i₂ : Fin k) :
          (∑ j₂ : Fin (a i₂), if i₂ ≠ i₁ then f ⟨i₂, j₂⟩ else 0) =
            if i₂ ∈ Finset.univ.erase i₁ then ∑ j₂ : Fin (a i₂), f ⟨i₂, j₂⟩ else 0 := by
        by_cases hi : i₂ = i₁
        · simp [hi]
        · simp [hi, Finset.mem_erase]
      simp_rw [hrew_i, ← Finset.sum_filter]
      congr 1; ext x; simp
    simp_rw [heach]
    have hcomm :
        (∑ i₁ : Fin k, ∑ j₁ : Fin (a i₁), ∑ i₂ ∈ Finset.univ.erase i₁, ∑ j₂ : Fin (a i₂),
            cov[fun w ↦ (fixedInd a ⟨i₁, j₁⟩ w : ℝ),
              fun w ↦ (fixedInd a ⟨i₂, j₂⟩ w : ℝ); multisetUniformMeasure a]) =
          ∑ i₁ : Fin k, ∑ i₂ ∈ Finset.univ.erase i₁, ∑ j₁ : Fin (a i₁), ∑ j₂ : Fin (a i₂),
            cov[fun w ↦ (fixedInd a ⟨i₁, j₁⟩ w : ℝ),
              fun w ↦ (fixedInd a ⟨i₂, j₂⟩ w : ℝ); multisetUniformMeasure a] :=
      Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_comm
    rw [hcomm, sum_covariance_fixedInd_ne_block a]
  have hS0 :
      (∑ α : MultisetPos a, ∑ β ∈ ΓZero α,
        ((∫ ω, (I α ω : ℝ) ∂P) * (∫ ω, (I β ω : ℝ) ∂P) +
          ∫ ω, (I α ω : ℝ) * (I β ω : ℝ) ∂P)) = 0 := by
    simp [ΓZero]
  dsimp only at hbound
  rw [hW_law, hlam_eq, hS1, hS2, hS3, hS0, add_zero] at hbound
  exact hbound

/-- **Equation `\label{chen}` (multiset ones specialization)**: for ordinary permutations
realized on `MultisetPerm (fun _ : Fin n ↦ 1)` (`n ≥ 1`),
`tvDist ((multisetUniformMeasure _).map MultisetPerm.fixedPointCount) (poissonMeasure 1) / 2 ≤
2 * (1 - Real.exp (-1)) / n`. -/
theorem tvDist_map_fixedPointCount_ones_poissonMeasure_one_div_two_le
    {n : ℕ} (hn : 1 ≤ n) :
    tvDist ((multisetUniformMeasure (fun _ : Fin n ↦ 1)).map MultisetPerm.fixedPointCount)
        (poissonMeasure 1) / 2 ≤
      2 * (1 - Real.exp (-1)) / (n : ℝ) := by
  have hbound := tvDist_map_fixedPointCount_poissonMeasure_div_two_le (fun _ : Fin n ↦ 1)
  dsimp only at hbound
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn_eq : (∑ _i : Fin n, ((1 : ℕ) : ℝ)) = (n : ℝ) := by simp
  have hlam : multisetFixedMean (fun _ : Fin n ↦ 1) = 1 := by
    rw [multisetFixedMean_def]; simp [hn_pos.ne']
  rw [hn_eq, hlam, Real.toNNReal_one] at hbound
  have hS3 :
      (∑ i : Fin n, ∑ j ∈ Finset.Ioi i, (1 : ℝ) ^ 2 * (1 : ℝ) ^ 2) =
        (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    simp only [one_pow, mul_one, Finset.sum_const, nsmul_eq_mul]
    have hs : (∑ i : Fin n, (Finset.Ioi i).card) = n * (n - 1) / 2 := by
      have htwice : 2 * ∑ i : Fin n, (Finset.Ioi i).card = n * (n - 1) := by
        have hsum_erase : (∑ i : Fin n, (Finset.univ.erase i).card) = n * (n - 1) := by
          simp [Finset.card_erase_of_mem]
        have hsplit (i : Fin n) :
            (Finset.univ.erase i).card = (Finset.Ioi i).card + (Finset.Iio i).card := by
          rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h1 h2 ↦
            lt_asymm (Finset.mem_Ioi.mp h1) (Finset.mem_Iio.mp h2))]
          congr 1; ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true,
            Finset.mem_union, Finset.mem_Ioi, Finset.mem_Iio, ne_comm]; exact ne_iff_lt_or_gt
        have hIio : (∑ i : Fin n, (Finset.Iio i).card) = ∑ i : Fin n, (Finset.Ioi i).card :=
          calc (∑ i : Fin n, (Finset.Iio i).card)
              = ∑ i : Fin n, ∑ j : Fin n, if j < i then 1 else 0 :=
                  Finset.sum_congr rfl fun i _ ↦ by
                    rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
                    congr 1; ext j; simp
            _ = ∑ j : Fin n, ∑ i : Fin n, if j < i then 1 else 0 := Finset.sum_comm
            _ = ∑ j : Fin n, (Finset.Ioi j).card :=
                  Finset.sum_congr rfl fun j _ ↦ by
                    rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
                    congr 1; ext i; simp
        simp_rw [hsplit, Finset.sum_add_distrib, hIio] at hsum_erase
        omega
      rw [← htwice, Nat.mul_div_cancel_left _ two_pos]
    have hsR : (∑ x : Fin n, ((Finset.Ioi x).card : ℝ)) = ((n * (n - 1) / 2 : ℕ) : ℝ) := by
      exact_mod_cast hs
    have hdvd : 2 ∣ n * (n - 1) := by
      have hev := (Nat.even_mul_pred_self n).two_dvd
      simpa [Nat.mul_comm] using hev
    rw [hsR, Nat.cast_div hdvd (by norm_num), Nat.cast_mul, Nat.cast_sub hn, Nat.cast_one]
    ring
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp only [Nat.cast_one, sub_self, mul_zero, div_zero, zero_mul, add_zero,
      one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      one_mul, div_one] at hbound ⊢
    have hnonneg : 0 ≤ 1 - Real.exp (-1) := sub_nonneg.mpr (by linarith [Real.exp_neg_one_lt_half])
    linarith
  · have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn2
      linarith
    simp only [Nat.cast_one, one_pow, sub_self, mul_zero, zero_div] at hbound
    simp only [one_pow, mul_one] at hS3 hbound
    rw [hS3] at hbound
    have hrhs : (∑ _i : Fin n, (1 : ℝ) / (n : ℝ) ^ 2) +
        (∑ _i : Fin n, (0 : ℝ) * (1 - 1 / (n : ℝ))) +
        2 / ((n : ℝ) ^ 2 * ((n : ℝ) - 1)) * ((n : ℝ) * ((n : ℝ) - 1) / 2) = 2 / (n : ℝ) := by
      simp only [zero_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_zero, add_zero]
      field_simp; ring
    rw [hrhs] at hbound
    simpa [div_one, mul_div_assoc', mul_comm (1 - Real.exp (-1)) 2] using hbound

/-- **Equation `\label{chen}` (ordinary permutations `Equiv.Perm (Fin n)`)**:
for `n ≥ 1`, `tvDist ((uniformOn Set.univ).map Equiv.Perm.fixedPointCount) (poissonMeasure 1) / 2 ≤
2 * (1 - Real.exp (-1)) / n`. -/
theorem tvDist_perm_fixedPointCount_poissonMeasure_one_div_two_le {n : ℕ} (hn : 1 ≤ n) :
    tvDist ((uniformOn (Set.univ : Set (Equiv.Perm (Fin n)))).map Equiv.Perm.fixedPointCount)
        (poissonMeasure 1) / 2 ≤
      2 * (1 - Real.exp (-1)) / (n : ℝ) := by
  rw [← map_fixedPointCount_uniformOn_multisetPerm_ones n]
  exact tvDist_map_fixedPointCount_ones_poissonMeasure_one_div_two_le hn

private lemma multiset_coupling_rhs_le_four_mul_sum_cube {k : ℕ} {a : Fin k → ℕ}
    (ha : 1 < ∑ i : Fin k, a i) :
    let n : ℝ := ∑ i : Fin k, (a i : ℝ)
    0 ≤ ∑ i : Fin k, (a i : ℝ) ^ 3 / n ^ 2 +
        ∑ i : Fin k, ((a i : ℝ) ^ 2 * ((a i : ℝ) - 1) / (n * (n - 1))) *
          (1 - (a i : ℝ) / n) +
        (2 / (n ^ 2 * (n - 1))) *
          ∑ i : Fin k, ∑ j ∈ Finset.Ioi i, (a i : ℝ) ^ 2 * (a j : ℝ) ^ 2 ∧
      ∑ i : Fin k, (a i : ℝ) ^ 3 / n ^ 2 +
        ∑ i : Fin k, ((a i : ℝ) ^ 2 * ((a i : ℝ) - 1) / (n * (n - 1))) *
          (1 - (a i : ℝ) / n) +
        (2 / (n ^ 2 * (n - 1))) *
          ∑ i : Fin k, ∑ j ∈ Finset.Ioi i, (a i : ℝ) ^ 2 * (a j : ℝ) ^ 2 ≤
        4 * ∑ i : Fin k, (a i : ℝ) ^ 3 / n ^ 2 := by
  intro n
  have hn_ge2 : (2 : ℝ) ≤ n := by dsimp [n]; exact_mod_cast Nat.succ_le_of_lt ha
  have hn_pos : 0 < n := by linarith
  have hn1_pos : 0 < n - 1 := by linarith
  have hS2_le :
      ∑ i : Fin k, ((a i : ℝ) ^ 2 * ((a i : ℝ) - 1) / (n * (n - 1))) * (1 - (a i : ℝ) / n) ≤
        ∑ i : Fin k, (a i : ℝ) ^ 3 / n ^ 2 := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rcases Nat.eq_zero_or_pos (a i) with hi0 | hi_pos
    · simp [hi0]
    · have hai1 : (1 : ℝ) ≤ a i := by exact_mod_cast hi_pos
      have hai_le : (a i : ℝ) ≤ n :=
        Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ i)
      have hfac1 : ((a i : ℝ) - 1) / (n - 1) ≤ (a i : ℝ) / n := by
        rw [div_le_div_iff₀ hn1_pos hn_pos]; nlinarith
      have hfac2 : (1 - (a i : ℝ) / n) ≤ 1 := sub_le_self _ (by positivity)
      have hrew : ((a i : ℝ) ^ 2 * ((a i : ℝ) - 1) / (n * (n - 1))) =
          ((a i : ℝ) ^ 2 / n) * (((a i : ℝ) - 1) / (n - 1)) := by
        field_simp
      calc ((a i : ℝ) ^ 2 * ((a i : ℝ) - 1) / (n * (n - 1))) * (1 - (a i : ℝ) / n)
          ≤ ((a i : ℝ) ^ 2 * ((a i : ℝ) - 1) / (n * (n - 1))) * 1 :=
              mul_le_mul_of_nonneg_left hfac2 (div_nonneg (mul_nonneg (sq_nonneg _) (by linarith))
                (mul_nonneg hn_pos.le hn1_pos.le))
        _ = ((a i : ℝ) ^ 2 / n) * (((a i : ℝ) - 1) / (n - 1)) := by rw [mul_one, hrew]
        _ ≤ ((a i : ℝ) ^ 2 / n) * ((a i : ℝ) / n) :=
              mul_le_mul_of_nonneg_left hfac1 (by positivity)
        _ = (a i : ℝ) ^ 3 / n ^ 2 := by ring
  have hS3_le :
      (2 / (n ^ 2 * (n - 1))) *
          ∑ i : Fin k, ∑ j ∈ Finset.Ioi i, (a i : ℝ) ^ 2 * (a j : ℝ) ^ 2 ≤
        2 * ∑ i : Fin k, (a i : ℝ) ^ 3 / n ^ 2 := by
    have hdiag : (∑ i : Fin k, (a i : ℝ) ^ 2) ^ 2 =
        ∑ i : Fin k, (a i : ℝ) ^ 4 +
          ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, (a i : ℝ) ^ 2 * (a j : ℝ) ^ 2 := by
      rw [sq, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]; ring
    have hIoi :
        (∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, (a i : ℝ) ^ 2 * (a j : ℝ) ^ 2) =
          2 * ∑ i : Fin k, ∑ j ∈ Finset.Ioi i, (a i : ℝ) ^ 2 * (a j : ℝ) ^ 2 := by
      have hsplit : ∀ x : Fin k, ∑ y ∈ Finset.univ.erase x, (a x : ℝ) ^ 2 * (a y : ℝ) ^ 2 =
          ∑ y ∈ Finset.Ioi x, (a x : ℝ) ^ 2 * (a y : ℝ) ^ 2 +
            ∑ y ∈ Finset.Iio x, (a x : ℝ) ^ 2 * (a y : ℝ) ^ 2 := fun x ↦ by
        rw [← Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦
          lt_asymm (Finset.mem_Ioi.mp h1) (Finset.mem_Iio.mp h2))]
        congr 1; ext y; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
          Finset.mem_Ioi, Finset.mem_Iio, ne_comm]; exact ne_iff_lt_or_gt
      have hIio :
          (∑ x : Fin k, ∑ y ∈ Finset.Iio x, (a x : ℝ) ^ 2 * (a y : ℝ) ^ 2) =
            ∑ x : Fin k, ∑ y ∈ Finset.Ioi x, (a x : ℝ) ^ 2 * (a y : ℝ) ^ 2 :=
        calc _ = ∑ x : Fin k, ∑ y : Fin k,
                if y < x then (a x : ℝ) ^ 2 * (a y : ℝ) ^ 2 else 0 :=
                Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.sum_filter]; congr 1; ext; simp
          _ = ∑ y : Fin k, ∑ x : Fin k,
                if y < x then (a y : ℝ) ^ 2 * (a x : ℝ) ^ 2 else 0 := by
                rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦
                  Finset.sum_congr rfl fun _ _ ↦ by ring_nf
          _ = _ := Finset.sum_congr rfl fun _ _ ↦ by
                rw [← Finset.sum_filter]; congr 1; ext; simp
      simp_rw [hsplit, Finset.sum_add_distrib, hIio]; ring
    have h4 : 0 ≤ ∑ i : Fin k, (a i : ℝ) ^ 4 := Finset.sum_nonneg fun _ _ ↦ by positivity
    have h2prod : 2 * ∑ i : Fin k, ∑ j ∈ Finset.Ioi i, (a i : ℝ) ^ 2 * (a j : ℝ) ^ 2 ≤
        (∑ i : Fin k, (a i : ℝ) ^ 2) ^ 2 := by linarith
    have hcheb : (∑ i : Fin k, (a i : ℝ) ^ 2) ^ 2 ≤
        (∑ i : Fin k, (a i : ℝ)) * ∑ i : Fin k, (a i : ℝ) ^ 3 := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun i : Fin k ↦ Real.sqrt (a i : ℝ)) (fun i : Fin k ↦ (a i : ℝ) ^ (3 / 2 : ℝ))
      have hl : (∑ i : Fin k, Real.sqrt (a i : ℝ) * (a i : ℝ) ^ (3 / 2 : ℝ)) =
          ∑ i : Fin k, (a i : ℝ) ^ 2 := Finset.sum_congr rfl fun i _ ↦ by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add' (Nat.cast_nonneg _) (by norm_num)]
        norm_num
      have hr1 : (∑ i : Fin k, (Real.sqrt (a i : ℝ)) ^ 2) = ∑ i : Fin k, (a i : ℝ) :=
        Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (Nat.cast_nonneg _)
      have hr2 : (∑ i : Fin k, ((a i : ℝ) ^ (3 / 2 : ℝ)) ^ 2) = ∑ i : Fin k, (a i : ℝ) ^ 3 :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg _)]
          norm_num
      rwa [hl, hr1, hr2] at hcs
    have hratio : n / (n - 1) ≤ 2 := by
      rw [div_le_iff₀ hn1_pos]; linarith
    have hsplit_eq : (n * ∑ i : Fin k, (a i : ℝ) ^ 3) / (n ^ 2 * (n - 1)) =
        (n / (n - 1)) * ∑ i : Fin k, (a i : ℝ) ^ 3 / n ^ 2 := by
      rw [← Finset.sum_div]; field_simp
    calc (2 / (n ^ 2 * (n - 1))) *
          ∑ i : Fin k, ∑ j ∈ Finset.Ioi i, (a i : ℝ) ^ 2 * (a j : ℝ) ^ 2
        = (2 * ∑ i : Fin k, ∑ j ∈ Finset.Ioi i, (a i : ℝ) ^ 2 * (a j : ℝ) ^ 2) /
            (n ^ 2 * (n - 1)) := by ring
      _ ≤ (∑ i : Fin k, (a i : ℝ) ^ 2) ^ 2 / (n ^ 2 * (n - 1)) :=
            div_le_div_of_nonneg_right h2prod (by positivity)
      _ ≤ (n * ∑ i : Fin k, (a i : ℝ) ^ 3) / (n ^ 2 * (n - 1)) :=
            div_le_div_of_nonneg_right hcheb (by positivity)
      _ = (n / (n - 1)) * ∑ i : Fin k, (a i : ℝ) ^ 3 / n ^ 2 := hsplit_eq
      _ ≤ 2 * ∑ i : Fin k, (a i : ℝ) ^ 3 / n ^ 2 :=
            mul_le_mul_of_nonneg_right hratio (Finset.sum_nonneg fun _ _ ↦ by positivity)
  refine ⟨?_, by linarith⟩
  refine add_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) ?_) ?_
  · refine Finset.sum_nonneg fun i _ ↦ ?_
    rcases Nat.eq_zero_or_pos (a i) with hi0 | hi_pos
    · simp [hi0]
    · have hai1 : (1 : ℝ) ≤ a i := by exact_mod_cast hi_pos
      have hai_le : (a i : ℝ) ≤ n :=
        Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ i)
      have h1sub : 0 ≤ 1 - (a i : ℝ) / n := sub_nonneg.mpr (div_le_one_of_le₀ hai_le hn_pos.le)
      exact mul_nonneg (div_nonneg (mul_nonneg (by positivity) (by linarith))
        (mul_nonneg hn_pos.le hn1_pos.le)) h1sub
  · exact mul_nonneg (div_nonneg zero_le_two (mul_nonneg (sq_nonneg _) hn1_pos.le))
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)

/-- **Corollary `\label{rate}` (finite-$n$ polynomial bound)**:
for all `a : Fin k → ℕ` with $1 < \sum_i a_i$,
$\mathrm{d}_{\mathrm{TV}}(\mathcal{L}(W), \mathrm{Po}(\lambda)) \le 4 \sum_{i=1}^k a_i^3 / n^2$. -/
theorem tvDist_map_fixedPointCount_poissonMeasure_div_two_le_sum_cube {k : ℕ} {a : Fin k → ℕ}
    (ha : 1 < ∑ i : Fin k, a i) :
    let n : ℝ := ∑ i : Fin k, (a i : ℝ)
    let lam : ℝ := multisetFixedMean a
    tvDist ((multisetUniformMeasure a).map MultisetPerm.fixedPointCount)
        (poissonMeasure lam.toNNReal) / 2 ≤
      4 * ∑ i : Fin k, (a i : ℝ) ^ 3 / n ^ 2 := by
  intro n lam
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one
    (one_le_multisetFixedMean (lt_trans zero_lt_one ha))
  have hmagic : (1 - Real.exp (-lam)) / lam ≤ 1 := by
    rw [div_le_one hlam_pos]
    linarith [Real.exp_pos (-lam), show (1 : ℝ) ≤ lam from one_le_multisetFixedMean (by omega)]
  obtain ⟨hrhs_nn, hrhs_le⟩ := multiset_coupling_rhs_le_four_mul_sum_cube ha
  have htv := tvDist_map_fixedPointCount_poissonMeasure_div_two_le a
  dsimp only at htv hrhs_nn hrhs_le
  exact htv.trans ((mul_le_mul hmagic hrhs_le hrhs_nn zero_le_one).trans_eq (one_mul _))

/-- Finite-$n$ bound using the magic factor
$(1 - e^{-\lambda}) / \lambda \le \lambda^{-1}$:
$\mathrm{d}_{\mathrm{TV}}(\mathcal{L}(W), \mathrm{Po}(\lambda)) \le 4 \theta / n$
for $1 < \sum_i a_i$. -/
theorem tvDist_map_fixedPointCount_poissonMeasure_div_two_le_four_maxBlock_div
    {k : ℕ} {a : Fin k → ℕ} (ha : 1 < ∑ i : Fin k, a i) :
    let n : ℝ := ∑ i : Fin k, (a i : ℝ)
    let lam : ℝ := multisetFixedMean a
    tvDist ((multisetUniformMeasure a).map MultisetPerm.fixedPointCount)
        (poissonMeasure lam.toNNReal) / 2 ≤
      4 * (multisetMaxBlock a : ℝ) / n := by
  intro n lam
  have hn_pos : 0 < n := by dsimp [n]; exact_mod_cast (by omega : 0 < ∑ i : Fin k, a i)
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one
    (one_le_multisetFixedMean (lt_trans zero_lt_one ha))
  have hmagic : (1 - Real.exp (-lam)) / lam ≤ 1 / lam :=
    div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-lam)]) hlam_pos.le
  obtain ⟨hrhs_nn, hrhs_le⟩ := multiset_coupling_rhs_le_four_mul_sum_cube ha
  have htv := tvDist_map_fixedPointCount_poissonMeasure_div_two_le a
  dsimp only at htv hrhs_nn hrhs_le
  have hlam_eq : ∑ i : Fin k, (a i : ℝ) ^ 2 = n * lam := by
    dsimp [lam]; rw [multisetFixedMean_def, ← Finset.sum_div, mul_div_cancel₀ _ hn_pos.ne']
  have hcube_le : ∑ i : Fin k, (a i : ℝ) ^ 3 / n ^ 2 ≤
      (multisetMaxBlock a : ℝ) * lam / n := by
    rw [← Finset.sum_div, div_le_div_iff₀ (sq_pos_of_pos hn_pos) hn_pos]
    calc (∑ i : Fin k, (a i : ℝ) ^ 3) * n
        ≤ (∑ i : Fin k, (multisetMaxBlock a : ℝ) * (a i : ℝ) ^ 2) * n :=
            mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ by
              have hle : (a i : ℝ) ≤ multisetMaxBlock a := by exact_mod_cast le_multisetMaxBlock a i
              calc (a i : ℝ) ^ 3 = (a i : ℝ) * (a i : ℝ) ^ 2 := by ring
                _ ≤ (multisetMaxBlock a : ℝ) * (a i : ℝ) ^ 2 :=
                    mul_le_mul_of_nonneg_right hle (sq_nonneg _)) hn_pos.le
      _ = (multisetMaxBlock a : ℝ) * (∑ i : Fin k, (a i : ℝ) ^ 2) * n := by
            rw [← Finset.mul_sum]
      _ = (multisetMaxBlock a : ℝ) * (n * lam) * n := by rw [hlam_eq]
      _ = (multisetMaxBlock a : ℝ) * lam * n ^ 2 := by ring
  have hcombine : (1 / lam) * (4 * ((multisetMaxBlock a : ℝ) * lam / n)) =
      4 * (multisetMaxBlock a : ℝ) / n := by
    field_simp
  calc tvDist ((multisetUniformMeasure a).map MultisetPerm.fixedPointCount)
        (poissonMeasure lam.toNNReal) / 2
      ≤ ((1 - Real.exp (-lam)) / lam) * _ := htv
    _ ≤ (1 / lam) * (4 * ∑ i : Fin k, (a i : ℝ) ^ 3 / n ^ 2) :=
          mul_le_mul hmagic hrhs_le hrhs_nn (div_nonneg zero_le_one hlam_pos.le)
    _ ≤ (1 / lam) * (4 * ((multisetMaxBlock a : ℝ) * lam / n)) := by gcongr
    _ = 4 * (multisetMaxBlock a : ℝ) / n := hcombine

end MainUpperBounds

section CorollaryRates

/-- Helper inequality: $\sum_{i=1}^k a_i^3 / n^2 \le \theta \lambda / n$. -/
theorem sum_cube_div_sq_le_maxBlock_mul_mean {k : ℕ} {a : Fin k → ℕ}
    (ha : 0 < ∑ i : Fin k, a i) :
    ∑ i : Fin k, (a i : ℝ) ^ 3 / (∑ j : Fin k, (a j : ℝ)) ^ 2 ≤
      (multisetMaxBlock a : ℝ) * multisetFixedMean a / (∑ j : Fin k, (a j : ℝ)) := by
  let n : ℝ := ∑ j : Fin k, (a j : ℝ)
  have hn_pos : 0 < n := by dsimp [n]; exact_mod_cast ha
  rw [multisetFixedMean_def, ← Finset.sum_div, ← Finset.sum_div, mul_div_assoc',
    div_div]
  change (∑ i : Fin k, (a i : ℝ) ^ 3) / n ^ 2 ≤
    ((multisetMaxBlock a : ℝ) * ∑ i : Fin k, (a i : ℝ) ^ 2) / (n * n)
  rw [← sq, div_le_div_iff_of_pos_right (sq_pos_of_pos hn_pos), Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ by
    have hle : (a i : ℝ) ≤ multisetMaxBlock a := by exact_mod_cast le_multisetMaxBlock a i
    calc (a i : ℝ) ^ 3 = (a i : ℝ) * (a i : ℝ) ^ 2 := by ring
      _ ≤ (multisetMaxBlock a : ℝ) * (a i : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hle (sq_nonneg _)

/-- Helper inequality: $\theta \lambda / n \le \lambda^{3/2} n^{-1/2}$. -/
theorem maxBlock_mul_mean_div_le_mean_rpow {k : ℕ} {a : Fin k → ℕ} (ha : 0 < ∑ i : Fin k, a i) :
    (multisetMaxBlock a : ℝ) * multisetFixedMean a / (∑ j : Fin k, (a j : ℝ)) ≤
      (multisetFixedMean a) ^ (3 / 2 : ℝ) * (∑ j : Fin k, (a j : ℝ)) ^ (-(1 / 2 : ℝ)) := by
  let n : ℝ := ∑ j : Fin k, (a j : ℝ)
  have hn_pos : 0 < n := by dsimp [n]; exact_mod_cast ha
  have hlam_nn : 0 ≤ multisetFixedMean a := multisetFixedMean_nonneg a
  have hθ := multisetMaxBlock_le_sqrt_sum_mul_mean a
  have hlam_pow : multisetFixedMean a ^ (3 / 2 : ℝ) =
      Real.sqrt (multisetFixedMean a) * multisetFixedMean a := by
    rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num, Real.rpow_add_one' hlam_nn (by norm_num),
      Real.sqrt_eq_rpow]
  have hn_pow : n ^ (-(1 / 2 : ℝ)) = Real.sqrt n / n := by
    rw [show (-(1 / 2 : ℝ)) = (1 / 2 : ℝ) - 1 by norm_num, Real.rpow_sub hn_pos, Real.rpow_one,
      Real.sqrt_eq_rpow]
  calc (multisetMaxBlock a : ℝ) * multisetFixedMean a / n
      ≤ Real.sqrt (n * multisetFixedMean a) * multisetFixedMean a / n :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hθ hlam_nn) hn_pos.le
    _ = (Real.sqrt (multisetFixedMean a) * multisetFixedMean a) * (Real.sqrt n / n) := by
          rw [Real.sqrt_mul hn_pos.le]; ring
    _ = multisetFixedMean a ^ (3 / 2 : ℝ) * n ^ (-(1 / 2 : ℝ)) := by rw [← hlam_pow, ← hn_pow]

/-- **Corollary `\label{rate}` (`\label{corbound}`, part 1)**:
$\mathrm{d}_{\mathrm{TV}}(\mathcal{L}(W), \mathrm{Po}(\lambda)) = O(\sum_i a_i^3 / n^2)$. -/
theorem isBigO_tvDist_fixedPointCount_sum_cube {k : ℕ → ℕ} {a : ∀ n, Fin (k n) → ℕ}
    (hsum : ∀ᶠ n in Filter.atTop, ∑ i : Fin (k n), a n i = n) :
    (fun n ↦ tvDist ((multisetUniformMeasure (a n)).map MultisetPerm.fixedPointCount)
        (poissonMeasure (multisetFixedMean (a n)).toNNReal) / 2) =O[Filter.atTop]
      (fun n ↦ ∑ i : Fin (k n), (a n i : ℝ) ^ 3 / (n : ℝ) ^ 2) := by
  refine Asymptotics.isBigO_iff.mpr ⟨4, ?_⟩
  filter_upwards [hsum, Filter.eventually_ge_atTop 2] with n hsn hn2
  have h1 : 1 < ∑ i : Fin (k n), a n i := by omega
  have hbound := tvDist_map_fixedPointCount_poissonMeasure_div_two_le_sum_cube h1
  dsimp only at hbound
  have hsnR : (∑ i : Fin (k n), (a n i : ℝ)) = (n : ℝ) := by exact_mod_cast hsn
  rw [hsnR] at hbound
  rw [Real.norm_of_nonneg (div_nonneg tvDist_nonneg zero_le_two),
    Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)]
  exact hbound

/-- **Corollary `\label{rate}` (`\label{corbound}`, part 2)**:
$\sum_i a_i^3 / n^2 = O(\theta \lambda / n)$, hence
$\mathrm{d}_{\mathrm{TV}}(\mathcal{L}(W), \mathrm{Po}(\lambda)) = O(\theta \lambda / n)$. -/
theorem isBigO_sum_cube_maxBlock_mul_mean {k : ℕ → ℕ} {a : ∀ n, Fin (k n) → ℕ}
    (hsum : ∀ᶠ n in Filter.atTop, ∑ i : Fin (k n), a n i = n) :
    (fun n ↦ ∑ i : Fin (k n), (a n i : ℝ) ^ 3 / (n : ℝ) ^ 2) =O[Filter.atTop]
      (fun n ↦ (multisetMaxBlock (a n) : ℝ) * multisetFixedMean (a n) / (n : ℝ)) := by
  refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
  filter_upwards [hsum, Filter.eventually_ge_atTop 1] with n hsn hn1
  have hpos : 0 < ∑ i : Fin (k n), a n i := by omega
  have hle := sum_cube_div_sq_le_maxBlock_mul_mean hpos
  have hsnR : (∑ i : Fin (k n), (a n i : ℝ)) = (n : ℝ) := by exact_mod_cast hsn
  rw [hsnR] at hle
  rw [one_mul, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity),
    Real.norm_of_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (multisetFixedMean_nonneg _)) (Nat.cast_nonneg _))]
  exact hle

/-- **Corollary `\label{rate}` (`\label{corbound}`, part 2, TV form)**:
$\mathrm{d}_{\mathrm{TV}}(\mathcal{L}(W), \mathrm{Po}(\lambda)) = O(\theta \lambda / n)$. -/
theorem isBigO_tvDist_fixedPointCount_maxBlock_mul_mean {k : ℕ → ℕ} {a : ∀ n, Fin (k n) → ℕ}
    (hsum : ∀ᶠ n in Filter.atTop, ∑ i : Fin (k n), a n i = n) :
    (fun n ↦ tvDist ((multisetUniformMeasure (a n)).map MultisetPerm.fixedPointCount)
        (poissonMeasure (multisetFixedMean (a n)).toNNReal) / 2) =O[Filter.atTop]
      (fun n ↦ (multisetMaxBlock (a n) : ℝ) * multisetFixedMean (a n) / (n : ℝ)) :=
  (isBigO_tvDist_fixedPointCount_sum_cube hsum).trans (isBigO_sum_cube_maxBlock_mul_mean hsum)

/-- **Corollary `\label{rate}` (`\label{corbound}`, part 3)**:
$\mathrm{d}_{\mathrm{TV}}(\mathcal{L}(W), \mathrm{Po}(\lambda)) = O(\lambda^{3/2} n^{-1/2})$. -/
theorem isBigO_tvDist_fixedPointCount_mean_rpow {k : ℕ → ℕ} {a : ∀ n, Fin (k n) → ℕ}
    (hsum : ∀ᶠ n in Filter.atTop, ∑ i : Fin (k n), a n i = n) :
    (fun n ↦ tvDist ((multisetUniformMeasure (a n)).map MultisetPerm.fixedPointCount)
        (poissonMeasure (multisetFixedMean (a n)).toNNReal) / 2) =O[Filter.atTop]
      (fun n ↦ multisetFixedMean (a n) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
  have hle : (fun n ↦ (multisetMaxBlock (a n) : ℝ) * multisetFixedMean (a n) / (n : ℝ))
      =O[Filter.atTop]
      (fun n ↦ multisetFixedMean (a n) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
    refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards [hsum, Filter.eventually_ge_atTop 1] with n hsn hn1
    have hpos : 0 < ∑ i : Fin (k n), a n i := by omega
    have hm := maxBlock_mul_mean_div_le_mean_rpow hpos
    have hsnR : (∑ i : Fin (k n), (a n i : ℝ)) = (n : ℝ) := by exact_mod_cast hsn
    rw [hsnR] at hm
    rw [one_mul, Real.norm_of_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (multisetFixedMean_nonneg _)) (Nat.cast_nonneg _)),
      Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (multisetFixedMean_nonneg _) _)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _))]
    exact hm
  exact (isBigO_tvDist_fixedPointCount_maxBlock_mul_mean hsum).trans hle

/-- Paper remark (`line 618`): if $\lambda = o(n)$, then
$\lambda^2 / (n - 1) = o(\lambda^{3/2} n^{-1/2})$. -/
theorem mean_sq_div_sub_one_isLittleO_mean_rpow {k : ℕ → ℕ} {a : ∀ n, Fin (k n) → ℕ}
    (hsum : ∀ᶠ n in Filter.atTop, ∑ i : Fin (k n), a n i = n)
    (hlam : (fun n ↦ multisetFixedMean (a n)) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ))) :
    (fun n : ℕ ↦ multisetFixedMean (a n) ^ 2 / ((n : ℝ) - 1)) =o[Filter.atTop]
      (fun n : ℕ ↦ multisetFixedMean (a n) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
  rw [Asymptotics.isLittleO_iff] at hlam ⊢
  intro c hc
  filter_upwards [hsum, Filter.eventually_ge_atTop 2, hlam (by positivity : 0 < (c / 2) ^ 2)]
    with n hsn hn2 hln
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hlam_pos : 0 < multisetFixedMean (a n) :=
    lt_of_lt_of_le zero_lt_one (one_le_multisetFixedMean (by omega))
  rw [Real.norm_of_nonneg hlam_pos.le, Real.norm_of_nonneg hn_pos.le] at hln
  rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hn1_pos.le),
    Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hlam_pos.le _)
      (Real.rpow_nonneg hn_pos.le _))]
  have hsqrt : Real.sqrt (multisetFixedMean (a n)) ≤ (c / 2) * Real.sqrt (n : ℝ) := by
    calc Real.sqrt (multisetFixedMean (a n))
        ≤ Real.sqrt ((c / 2) ^ 2 * (n : ℝ)) := Real.sqrt_le_sqrt hln
      _ = (c / 2) * Real.sqrt (n : ℝ) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hratio : Real.sqrt (multisetFixedMean (a n)) / ((n : ℝ) - 1) ≤
      c * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have hn_half : (n : ℝ) ^ (-(1 / 2 : ℝ)) = Real.sqrt (n : ℝ) / (n : ℝ) := by
      rw [show (-(1 / 2 : ℝ)) = (1 / 2 : ℝ) - 1 by norm_num, Real.rpow_sub hn_pos, Real.rpow_one,
        Real.sqrt_eq_rpow]
    rw [hn_half]
    have hrew : ((c / 2) * Real.sqrt (n : ℝ)) / ((n : ℝ) - 1) =
        c * (Real.sqrt (n : ℝ) / (2 * ((n : ℝ) - 1))) := by
      field_simp
    calc Real.sqrt (multisetFixedMean (a n)) / ((n : ℝ) - 1)
        ≤ ((c / 2) * Real.sqrt (n : ℝ)) / ((n : ℝ) - 1) :=
            div_le_div_of_nonneg_right hsqrt hn1_pos.le
      _ = c * (Real.sqrt (n : ℝ) / (2 * ((n : ℝ) - 1))) := hrew
      _ ≤ c * (Real.sqrt (n : ℝ) / (n : ℝ)) := by
            refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (Real.sqrt_nonneg _)
              hn_pos (by linarith)) hc.le
  have hpow2 : multisetFixedMean (a n) ^ 2 =
      multisetFixedMean (a n) ^ (3 / 2 : ℝ) * Real.sqrt (multisetFixedMean (a n)) := by
    rw [← Real.rpow_natCast _ 2, Real.sqrt_eq_rpow, ← Real.rpow_add hlam_pos]
    congr 1; norm_num
  rw [hpow2, mul_div_assoc]
  calc multisetFixedMean (a n) ^ (3 / 2 : ℝ) *
        (Real.sqrt (multisetFixedMean (a n)) / ((n : ℝ) - 1))
      ≤ multisetFixedMean (a n) ^ (3 / 2 : ℝ) * (c * (n : ℝ) ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hratio (Real.rpow_nonneg hlam_pos.le _)
    _ = c * (multisetFixedMean (a n) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))) := by ring

end CorollaryRates

section PoissonConvergence

private lemma tvDist_poissonMeasure_div_two_le_of_le {a b : ℝ≥0} (hab : a ≤ b) :
    tvDist (poissonMeasure a) (poissonMeasure b) / 2 ≤ (b : ℝ) - a := by
  obtain ⟨d, hd⟩ := exists_add_of_le hab
  subst hd
  have hconv : poissonMeasure (a + d) = poissonMeasure a ∗ poissonMeasure d :=
    (poissonMeasure_conv_poissonMeasure a d).symm
  have hmass_prod : ∀ A : Set ℕ,
      ((poissonMeasure a).prod (poissonMeasure d)) {p : ℕ × ℕ | p.1 ∈ A} =
        poissonMeasure a A := fun A ↦ by
    have hpre : {p : ℕ × ℕ | p.1 ∈ A} = A ×ˢ (Set.univ : Set ℕ) := by ext ⟨x, y⟩; simp
    rw [hpre, Measure.prod_prod, measure_univ, mul_one]
  have hmass_conv : ∀ A : Set ℕ,
      ((poissonMeasure a).prod (poissonMeasure d)) {p : ℕ × ℕ | p.1 + p.2 ∈ A} =
        poissonMeasure (a + d) A := fun A ↦ by
    rw [hconv, Measure.conv, Measure.map_apply measurable_add .of_discrete]
    rfl
  have hexcess : ∀ A : Set ℕ,
      (poissonMeasure a).real A - (poissonMeasure (a + d)).real A ≤ 1 - Real.exp (-(d : ℝ)) := by
    intro A
    let P : Measure (ℕ × ℕ) := (poissonMeasure a).prod (poissonMeasure d)
    have hP_prob : IsProbabilityMeasure P := inferInstance
    let S₁ : Set (ℕ × ℕ) := {p : ℕ × ℕ | p.1 ∈ A}
    let S₂ : Set (ℕ × ℕ) := {p : ℕ × ℕ | p.1 + p.2 ∈ A}
    let D : Set (ℕ × ℕ) := {p : ℕ × ℕ | p.2 ≠ 0}
    have hsub : S₁ ⊆ S₂ ∪ D := by
      rintro ⟨x, y⟩ hx
      by_cases hy : y = 0
      · left; simpa [S₁, S₂, hy] using hx
      · right; exact hy
    have hle : P S₁ ≤ P S₂ + P D := (measure_mono hsub).trans (measure_union_le S₂ D)
    have hD_eq : P D = ENNReal.ofReal (1 - Real.exp (-(d : ℝ))) := by
      have hD_prod : D = (Set.univ : Set ℕ) ×ˢ ({0} : Set ℕ)ᶜ := by
        ext ⟨x, y⟩; simp [D]
      have hexp_pos : 0 ≤ Real.exp (-(d : ℝ)) := (Real.exp_pos _).le
      rw [hD_prod, Measure.prod_prod, measure_univ, one_mul,
        measure_compl (measurableSet_singleton 0) (measure_ne_top _ _), measure_univ,
        poissonMeasure_singleton]
      simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
      rw [← ENNReal.ofReal_one, ENNReal.ofReal_sub 1 hexp_pos]
    have hreal : P.real S₁ ≤ P.real S₂ + (1 - Real.exp (-(d : ℝ))) := by
      have h0 : 0 ≤ 1 - Real.exp (-(d : ℝ)) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr d.coe_nonneg))
      have hr := ENNReal.toReal_mono (by finiteness) hle
      rw [ENNReal.toReal_add (measure_ne_top P S₂) (measure_ne_top P D),
        ← measureReal_def, ← measureReal_def, hD_eq, ENNReal.toReal_ofReal h0] at hr
      exact hr
    have hr1 : P.real S₁ = (poissonMeasure a).real A := by
      rw [measureReal_def, hmass_prod, measureReal_def]
    have hr2 : P.real S₂ = (poissonMeasure (a + d)).real A := by
      rw [measureReal_def, hmass_conv, measureReal_def]
    linarith
  have habs_le : ∀ A : Set ℕ,
      |(poissonMeasure a).real A - (poissonMeasure (a + d)).real A| ≤ 1 - Real.exp (-(d : ℝ)) :=
    fun A ↦ by
      refine abs_sub_le_iff.mpr ⟨hexcess A, ?_⟩
      have hc := hexcess Aᶜ
      rw [measureReal_compl .of_discrete, measureReal_compl .of_discrete, probReal_univ,
        probReal_univ] at hc
      linarith
  have h1exp : 1 - Real.exp (-(d : ℝ)) ≤ (d : ℝ) := by linarith [Real.add_one_le_exp (-(d : ℝ))]
  rw [tvDist_div_two_eq_iSup_abs_measureReal]
  exact (ciSup_le fun A ↦ habs_le A).trans (h1exp.trans (by simp))

/-- Total-variation continuity of `poissonMeasure` with respect to the rate parameter:
`tvDist (poissonMeasure r₁) (poissonMeasure r₂) / 2 ≤ |(r₁ : ℝ) - r₂|`. -/
theorem tvDist_poissonMeasure_div_two_le_abs_sub (r₁ r₂ : ℝ≥0) :
    tvDist (poissonMeasure r₁) (poissonMeasure r₂) / 2 ≤ |(r₁ : ℝ) - r₂| := by
  rcases le_total r₁ r₂ with h | h
  · have hle := tvDist_poissonMeasure_div_two_le_of_le h
    rwa [abs_of_nonpos (sub_nonpos.mpr (NNReal.coe_le_coe.mpr h)), neg_sub]
  · have hle := tvDist_poissonMeasure_div_two_le_of_le h
    rw [tvDist_comm] at hle
    rwa [abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr h))]

/-- Section 3 (`line 621`): if $\sum_{i} a_n(i) = n$ eventually and $\lambda(a_n) = o(n^{2/3})$,
then $\mathrm{d}_{\mathrm{TV}}(\mathcal{L}(W_n), \mathrm{Po}(\lambda_n)) \to 0$.
(Uses the magic factor $(1 - e^{-\lambda}) / \lambda \le \lambda^{-1}$, giving
$\mathrm{d}_{\mathrm{TV}} \le 4\theta / n \to 0$ whenever $\lambda = o(n)$.) -/
theorem tendsto_tvDist_fixedPointCount_zero_of_isLittleO {k : ℕ → ℕ} {a : ∀ n, Fin (k n) → ℕ}
    (hsum : ∀ᶠ n in Filter.atTop, ∑ i : Fin (k n), a n i = n)
    (hlam : (fun n ↦ multisetFixedMean (a n)) =o[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (2 / 3 : ℝ))) :
    Filter.Tendsto (fun n ↦
        tvDist ((multisetUniformMeasure (a n)).map MultisetPerm.fixedPointCount)
          (poissonMeasure (multisetFixedMean (a n)).toNNReal) / 2)
      Filter.atTop (𝓝 0) := by
  have hlam_n : (fun n ↦ multisetFixedMean (a n)) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := by
    refine hlam.trans_isBigO ?_
    refine Asymptotics.isBigO_iff.mpr ⟨1, Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
      Real.norm_of_nonneg (by positivity)]
    exact (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (2 / 3 : ℝ) ≤ 1)).trans_eq
      (Real.rpow_one _)
  have hθ := multisetMaxBlock_isLittleO_of_mean_isLittleO hsum hlam_n
  have hθ_div0 : Filter.Tendsto (fun n ↦ 4 * (multisetMaxBlock (a n) : ℝ) / (n : ℝ))
      Filter.atTop (𝓝 0) := by
    have hdiv := hθ.tendsto_div_nhds_zero
    simpa [mul_div_assoc] using hdiv.const_mul 4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hθ_div0
    (Filter.Eventually.of_forall fun _ ↦ div_nonneg tvDist_nonneg zero_le_two) ?_
  filter_upwards [hsum, Filter.eventually_ge_atTop 2] with n hsn hn2
  have hbound := tvDist_map_fixedPointCount_poissonMeasure_div_two_le_four_maxBlock_div
    (by omega : 1 < ∑ i : Fin (k n), a n i)
  dsimp only at hbound
  have hsnR : (∑ i : Fin (k n), (a n i : ℝ)) = (n : ℝ) := by exact_mod_cast hsn
  rwa [hsnR] at hbound

/-- **Abstract Headline Theorem (`lines 198–200`)**:
given a sequence of multisets on $n$ letters ($\sum_i a_n(i) = n$ eventually) whose expected
number of fixed points $\lambda_n$ converges to a constant $c$, we must have $c \ge 1$ and
$\mathrm{d}_{\mathrm{TV}}(\mathcal{L}(W_n), \mathrm{Po}(c)) \to 0$ as $n \to \infty$. -/
theorem ge_one_and_tendsto_tvDist_fixedPointCount_const {k : ℕ → ℕ} {a : ∀ n, Fin (k n) → ℕ}
    (hsum : ∀ᶠ n in Filter.atTop, ∑ i : Fin (k n), a n i = n) {c : ℝ}
    (hc : Filter.Tendsto (fun n ↦ multisetFixedMean (a n)) Filter.atTop (𝓝 c)) :
    1 ≤ c ∧
      Filter.Tendsto (fun n ↦
          tvDist ((multisetUniformMeasure (a n)).map MultisetPerm.fixedPointCount)
            (poissonMeasure c.toNNReal) / 2)
        Filter.atTop (𝓝 0) := by
  have hc1 : 1 ≤ c := ge_of_tendsto hc (by
    filter_upwards [hsum, Filter.eventually_ge_atTop 1] with n hsn hn1
    exact one_le_multisetFixedMean (by omega))
  refine ⟨hc1, ?_⟩
  have h1 : Filter.Tendsto (fun n ↦
      tvDist ((multisetUniformMeasure (a n)).map MultisetPerm.fixedPointCount)
        (poissonMeasure (multisetFixedMean (a n)).toNNReal) / 2)
      Filter.atTop (𝓝 0) := by
    refine tendsto_tvDist_fixedPointCount_zero_of_isLittleO hsum ?_
    have ho : (1 : ℕ → ℝ) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (2 / 3 : ℝ)) := by
      refine Asymptotics.isLittleO_of_tendsto'
        (Filter.eventually_atTop.mpr ⟨1, fun _ hn h0 ↦ absurd h0 (by positivity)⟩) ?_
      have ht := (_root_.tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp
        tendsto_natCast_atTop_atTop
      exact ht.congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ by
        simp [Real.rpow_neg (Nat.cast_nonneg n)]⟩)
    exact (hc.isBigO_one ℝ).trans_isLittleO ho
  have h2 : Filter.Tendsto (fun n ↦
      tvDist (poissonMeasure (multisetFixedMean (a n)).toNNReal) (poissonMeasure c.toNNReal) / 2)
      Filter.atTop (𝓝 0) := by
    have hsub : Filter.Tendsto (fun n ↦
        |((multisetFixedMean (a n)).toNNReal : ℝ) - (c.toNNReal : ℝ)|) Filter.atTop (𝓝 0) := by
      have hev : ∀ᶠ n in Filter.atTop,
          |((multisetFixedMean (a n)).toNNReal : ℝ) - (c.toNNReal : ℝ)| =
            |multisetFixedMean (a n) - c| := Filter.Eventually.of_forall fun n ↦ by
        rw [Real.coe_toNNReal _ (multisetFixedMean_nonneg _), Real.coe_toNNReal _ (by linarith)]
      have ht : Filter.Tendsto (fun n ↦ |multisetFixedMean (a n) - c|) Filter.atTop (𝓝 0) := by
        simpa using (hc.sub_const c).abs
      exact ht.congr' (hev.mono fun _ h ↦ h.symm)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsub
      (fun _ ↦ div_nonneg tvDist_nonneg zero_le_two)
      (fun n ↦ tvDist_poissonMeasure_div_two_le_abs_sub _ _)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using h1.add h2) (fun _ ↦ div_nonneg tvDist_nonneg zero_le_two) (fun n ↦ ?_)
  have htri : tvDist ((multisetUniformMeasure (a n)).map MultisetPerm.fixedPointCount)
        (poissonMeasure c.toNNReal) ≤
      tvDist ((multisetUniformMeasure (a n)).map MultisetPerm.fixedPointCount)
        (poissonMeasure (multisetFixedMean (a n)).toNNReal) +
      tvDist (poissonMeasure (multisetFixedMean (a n)).toNNReal) (poissonMeasure c.toNNReal) :=
    tvDist_triangle _ _ _
  linarith

end PoissonConvergence

section SectionThreeExample

private lemma sqrtExample_bounds' {c : ℝ} (hc : 1 < c) :
    ∀ᶠ (n : ℕ) in Filter.atTop,
      1 ≤ Nat.ceil (Real.sqrt ((c - 1) * n)) ∧ Nat.ceil (Real.sqrt ((c - 1) * n)) ≤ n := by
  have hc1 : 0 < c - 1 := sub_pos.mpr hc
  let N : ℕ := Nat.ceil (max 1 (c - 1))
  have hNc : c - 1 ≤ (N : ℝ) := le_trans (le_max_right 1 (c - 1)) (Nat.le_ceil _)
  refine Filter.eventually_atTop.mpr ⟨max N 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  refine ⟨Nat.one_le_ceil_iff.mpr (Real.sqrt_pos.mpr (mul_pos hc1 hn_pos)), ?_⟩
  rw [Nat.ceil_le]; apply Real.sqrt_le_iff.mpr; refine ⟨by positivity, ?_⟩
  have hnR : c - 1 ≤ (n : ℝ) := le_trans hNc (by exact_mod_cast le_trans (le_max_left _ _) hn)
  nlinarith

/-- Section 3 (`line 627`): for `sqrtExampleSeq c` ($c > 1$),
$\sum_i a_i^3 / n^2 = (c - 1)^{3/2} n^{-1/2} + O(n^{-1})$. -/
theorem isBigO_sum_cube_div_sq_sqrtExampleSeq_sub {c : ℝ} (hc : 1 < c) :
    (fun n : ℕ ↦ (∑ i : Fin (sqrtExampleDim c n), (sqrtExampleSeq c n i : ℝ) ^ 3 / (n : ℝ) ^ 2) -
        (c - 1) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹) := by
  have hc1 : 0 < c - 1 := sub_pos.mpr hc
  refine Asymptotics.isBigO_iff.mpr ⟨7 * (c - 1) + 9, ?_⟩
  filter_upwards [sqrtExample_bounds' hc, sum_sqrtExampleSeq hc,
    Filter.eventually_ge_atTop 1] with n ⟨_, hmn⟩ hsum hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  let r : ℝ := Real.sqrt ((c - 1) * (n : ℝ))
  let m : ℕ := Nat.ceil r
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hm_ge : r ≤ (m : ℝ) := Nat.le_ceil _
  have hm_lt : (m : ℝ) < r + 1 := Nat.ceil_lt_add_one hr0
  have hsum_cube :
      (∑ i : Fin (sqrtExampleDim c n), (sqrtExampleSeq c n i : ℝ) ^ 3) =
        (m : ℝ) ^ 3 + ((n : ℝ) - (m : ℝ)) := by
    change (∑ i : Fin (n - m + 1), ((if i.1 = 0 then m else 1 : ℕ) : ℝ) ^ 3) = _
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, Nat.cast_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    rw [Nat.cast_sub hmn]
  have hr3 : r ^ 3 = (c - 1) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) := by
    have hr_eq : r = (c - 1) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := by
      simp [r, Real.sqrt_mul hc1.le, Real.sqrt_eq_rpow]
    rw [hr_eq, mul_pow, ← Real.rpow_natCast _ 3, ← Real.rpow_natCast _ 3,
      ← Real.rpow_mul hc1.le, ← Real.rpow_mul hn_pos.le]
    norm_num
  have hr3_div : r ^ 3 / (n : ℝ) ^ 2 = (c - 1) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [hr3, mul_div_assoc, ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_sub hn_pos]
    norm_num
  have hdiff_eq :
      (∑ i : Fin (sqrtExampleDim c n), (sqrtExampleSeq c n i : ℝ) ^ 3 / (n : ℝ) ^ 2) -
          (c - 1) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) =
        (((m : ℝ) ^ 3 - r ^ 3) + ((n : ℝ) - (m : ℝ))) / (n : ℝ) ^ 2 := by
    rw [← Finset.sum_div, hsum_cube, ← hr3_div]; ring
  have hm_cube : 0 ≤ (m : ℝ) ^ 3 - r ^ 3 ∧ (m : ℝ) ^ 3 - r ^ 3 ≤ 3 * (r + 1) ^ 2 := by
    have h1 : 0 ≤ (m : ℝ) - r := sub_nonneg.mpr hm_ge
    have h2 : (m : ℝ) - r ≤ 1 := by linarith
    have hfac : (m : ℝ) ^ 3 - r ^ 3 = ((m : ℝ) - r) * ((m : ℝ) ^ 2 + (m : ℝ) * r + r ^ 2) := by
      ring
    rw [hfac]
    refine ⟨mul_nonneg h1 (by positivity), ?_⟩
    have hquad : (m : ℝ) ^ 2 + (m : ℝ) * r + r ^ 2 ≤ 3 * (r + 1) ^ 2 := by nlinarith
    calc ((m : ℝ) - r) * ((m : ℝ) ^ 2 + (m : ℝ) * r + r ^ 2)
        ≤ 1 * (3 * (r + 1) ^ 2) := mul_le_mul h2 hquad (by positivity) zero_le_one
      _ = 3 * (r + 1) ^ 2 := one_mul _
  have hr_sq : r ^ 2 = (c - 1) * (n : ℝ) := Real.sq_sqrt (by positivity)
  have hr1_sq : (r + 1) ^ 2 ≤ 2 * r ^ 2 + 2 := by nlinarith [sq_nonneg (r - 1)]
  have hnum_le : |((m : ℝ) ^ 3 - r ^ 3) + ((n : ℝ) - (m : ℝ))| ≤ (7 * (c - 1) + 9) * (n : ℝ) := by
    have hn_m : 0 ≤ (n : ℝ) - (m : ℝ) := sub_nonneg.mpr (by exact_mod_cast hmn)
    have hmn_le : (n : ℝ) - (m : ℝ) ≤ (n : ℝ) := sub_le_self _ (Nat.cast_nonneg _)
    rw [abs_of_nonneg (add_nonneg hm_cube.1 hn_m)]
    nlinarith
  rw [hdiff_eq, Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos hn_pos),
    Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le),
    div_le_iff₀ (sq_pos_of_pos hn_pos)]
  calc |((m : ℝ) ^ 3 - r ^ 3) + ((n : ℝ) - (m : ℝ))|
      ≤ (7 * (c - 1) + 9) * (n : ℝ) := hnum_le
    _ = (7 * (c - 1) + 9) * (n : ℝ)⁻¹ * (n : ℝ) ^ 2 := by field_simp

/-- Section 3 (`lines 625–633`): for `sqrtExampleSeq c` ($c > 1$),
$\mathrm{d}_{\mathrm{TV}}(\mathcal{L}(W_n), \mathrm{Po}(\lambda_n)) = O(n^{-1/2})$. -/
theorem isBigO_tvDist_sqrtExampleSeq_rpow_neg_half {c : ℝ} (hc : 1 < c) :
    (fun n : ℕ ↦ tvDist ((multisetUniformMeasure (sqrtExampleSeq c n)).map
          MultisetPerm.fixedPointCount)
        (poissonMeasure (multisetFixedMean (sqrtExampleSeq c n)).toNNReal) / 2) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
  have hcube := isBigO_tvDist_fixedPointCount_sum_cube (sum_sqrtExampleSeq hc)
  have hsub := isBigO_sum_cube_div_sq_sqrtExampleSeq_sub hc
  have hinv : (fun n : ℕ ↦ (n : ℝ)⁻¹) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
    refine Asymptotics.isBigO_iff.mpr ⟨1, Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [one_mul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le),
      Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _), ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le h1n (by norm_num)
  have hlead : (fun n : ℕ ↦ (c - 1) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ))) :=
    (Asymptotics.isBigO_refl _ _).const_mul_left _
  have hsum_big :
      (fun n : ℕ ↦ ∑ i : Fin (sqrtExampleDim c n), (sqrtExampleSeq c n i : ℝ) ^ 3 / (n : ℝ) ^ 2)
        =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
    have heq : (fun n : ℕ ↦
        ∑ i : Fin (sqrtExampleDim c n), (sqrtExampleSeq c n i : ℝ) ^ 3 / (n : ℝ) ^ 2) =
        (fun n ↦ (∑ i : Fin (sqrtExampleDim c n),
            (sqrtExampleSeq c n i : ℝ) ^ 3 / (n : ℝ) ^ 2 -
            (c - 1) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))) +
          (c - 1) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
      funext n; ring
    rw [heq]
    exact (hsub.trans hinv).add hlead
  exact hcube.trans hsum_big

end SectionThreeExample

end Papers.arxiv_2608_00710

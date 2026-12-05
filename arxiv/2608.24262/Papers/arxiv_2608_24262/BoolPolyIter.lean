module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olle Torstensson, "Weighted Alternating
   Tree Automata", arXiv:2608.24262, https://arxiv.org/abs/2608.24262, DOI:
   https://doi.org/10.4204/EPTCS.451.20. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_24262.Defs
public import Papers.arxiv_2608_24262.BoolPolyGrowth
public import Papers.arxiv_2608_24262.BoolPolyIterAux

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Degree Trichotomy for Iterated Polynomial Systems over `BoolPoly`

This module proves the main iterated growth-rate trichotomy needed for Proposition 5.3 of Olle
Torstensson, *Weighted Alternating Tree Automata* (`arXiv:2608.24262`, Section 5.2, proving
Grabolle 2023, Proposition 5.3 unconditionally under standard Lean axioms):

## Main results

- `boolPoly_iter_trichotomy`: for any finite polynomial system `F : Q → MvPolynomial Q BoolPoly`,
  there exists an arithmetic progression `J + t * P` (`P ≥ 1`) on which every coordinate satisfies
  the Zero / Superlinear / Affine trichotomy (`SatisfiesTrichotomy`).
-/

public section

namespace Papers.arxiv_2608_24262

universe q

/-- Main growth-rate trichotomy for finite polynomial systems over `BoolPoly`: there exists an
arithmetic progression `J + t * P` (`P ≥ 1`) along which every coordinate `r : Q` is either
identically zero, superlinear in `polyHi`, or simultaneously affine in `polyHi` and `polyLo`. -/
theorem boolPoly_iter_trichotomy {Q : Type q} [Finite Q]
    (F : Q → MvPolynomial Q BoolPoly) (w₀ : Q → BoolPoly) :
    ∃ (J P : ℕ), 1 ≤ P ∧
      ∀ r : Q, SatisfiesTrichotomy (fun t ↦ iterPolyVec F w₀ (J + t * P) r) := by
  classical
  have : Fintype Q := Fintype.ofFinite Q
  -- Step 1: Stabilize the 3-element classification `classifyPoly (w j r)` via pigeonhole.
  let c : ℕ → (Q → Fin 3) := fun j r ↦ classifyPoly (iterPolyVec F w₀ j r)
  have hc_step : ∀ j₁ j₂ : ℕ, c j₁ = c j₂ → c (j₁ + 1) = c (j₂ + 1) := by
    intro j₁ j₂ h
    funext r
    dsimp only [c]
    rw [iterPolyVec_succ, iterPolyVec_succ]
    exact classifyPoly_eval_congr (F r) (fun s ↦ congrFun h s)
  let N₃ : ℕ := Fintype.card (Q → Fin 3)
  have hlt : Fintype.card (Q → Fin 3) < Fintype.card (Fin (N₃ + 1)) := by simp [N₃]
  rcases Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (N₃ + 1) ↦ c i.1) hlt with
    ⟨i₁, i₂, hne, heq⟩
  have hper0 : ∃ j₀ P₁ : ℕ, 1 ≤ P₁ ∧ c (j₀ + P₁) = c j₀ := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt' | hgt'
    · refine ⟨i₁.1, i₂.1 - i₁.1, by omega, ?_⟩
      have : i₁.1 + (i₂.1 - i₁.1) = i₂.1 := by omega
      rw [this]; exact heq.symm
    · refine ⟨i₂.1, i₁.1 - i₂.1, by omega, ?_⟩
      have : i₂.1 + (i₁.1 - i₂.1) = i₁.1 := by omega
      rw [this]; exact heq
  rcases hper0 with ⟨j₀, P₁, hP₁_pos, hc_per⟩
  have hc_shift : ∀ k : ℕ, c (j₀ + P₁ + k) = c (j₀ + k) := by
    intro k
    induction k with
    | zero => simpa using hc_per
    | succ k ih => exact hc_step _ _ ih
  have hc_prog : ∀ m : ℕ, c (j₀ + m * P₁) = c j₀ := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hidx : j₀ + (m + 1) * P₁ = j₀ + P₁ + m * P₁ := by rw [Nat.add_mul, one_mul]; omega
      rw [hidx, hc_shift (m * P₁), ih]
  -- Partition `Q` into `Z₀`, `Z₁`, `Zpos` according to `c j₀`.
  let Z₀ : Finset Q := Finset.univ.filter (fun r ↦ c j₀ r = 0)
  let Zpos : Finset Q := Finset.univ.filter (fun r ↦ c j₀ r = 2)
  have hprog_props : ∀ (m₀ R : ℕ), 1 ≤ R →
      let J := j₀ + m₀ * P₁
      let P := R * P₁
      ∀ t : ℕ,
        (∀ r, r ∈ Z₀ ↔ iterPolyVec F w₀ (J + t * P) r = 0) ∧
        (∀ r, r ∈ Zpos ↔ iterPolyVec F w₀ (J + t * P) r ≠ 0 ∧
          1 ≤ polyHi (iterPolyVec F w₀ (J + t * P) r)) ∧
        (∀ r, r ∉ Z₀ → r ∉ Zpos → iterPolyVec F w₀ (J + t * P) r = 1) := by
    intro m₀ R _ J P t
    have hidx : J + t * P = j₀ + (m₀ + t * R) * P₁ := by
      dsimp only [J, P]; rw [Nat.add_mul, Nat.mul_assoc]; omega
    have hc_eq : ∀ r, c (J + t * P) r = c j₀ r := fun r ↦ by
      rw [hidx, hc_prog (m₀ + t * R)]
    refine ⟨fun r ↦ ?_, fun r ↦ ?_, fun r hr0 hrpos ↦ ?_⟩
    · rw [← classifyPoly_eq_zero_iff]
      change r ∈ Z₀ ↔ c (J + t * P) r = 0
      rw [hc_eq r]; simp [Z₀]
    · rw [← classifyPoly_eq_two_iff]
      change r ∈ Zpos ↔ c (J + t * P) r = 2
      rw [hc_eq r]; simp [Zpos]
    · rw [← classifyPoly_eq_one_iff]
      change c (J + t * P) r = 1
      rw [hc_eq r]
      have h0 : c j₀ r ≠ 0 := fun h ↦ hr0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have h2 : c j₀ r ≠ 2 := fun h ↦ hrpos (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hlt3 := (c j₀ r).2
      apply Fin.ext
      have h0' : (c j₀ r).1 ≠ 0 := fun h ↦ h0 (Fin.ext h)
      have h2' : (c j₀ r).1 ≠ 2 := fun h ↦ h2 (Fin.ext h)
      omega
  -- Step 2: Iterative SCC classification on `Zpos` by strong induction on `|Zpos \ Cl|`.
  suffices hinv : ∀ (rem : ℕ) (m₀ R : ℕ) (Cl : Finset Q),
      1 ≤ R → Cl ⊆ Zpos → (Zpos \ Cl).card = rem →
      (∀ u ∈ Cl, ∀ v, DepRel (iterPoly F (R * P₁)) Z₀ Zpos u v → v ∈ Cl) →
      (∀ r ∈ Cl,
        IsSuperlinearSeq (fun t ↦ iterPolyVec F w₀ (j₀ + m₀ * P₁ + t * (R * P₁)) r) ∨
        IsAffineSeq (fun t ↦ iterPolyVec F w₀ (j₀ + m₀ * P₁ + t * (R * P₁)) r)) →
      ∃ (m' R' : ℕ), 1 ≤ R' ∧
        ∀ r ∈ Zpos,
          IsSuperlinearSeq (fun t ↦ iterPolyVec F w₀ (j₀ + m' * P₁ + t * (R' * P₁)) r) ∨
          IsAffineSeq (fun t ↦ iterPolyVec F w₀ (j₀ + m' * P₁ + t * (R' * P₁)) r) by
    rcases hinv Zpos.card 0 1 ∅ (le_refl 1) (Finset.empty_subset _) (by simp)
      (by intro u hu; exact absurd hu (Finset.notMem_empty _))
      (by intro r hr; exact absurd hr (Finset.notMem_empty _)) with ⟨m', R', hR', hZpos_done⟩
    refine ⟨j₀ + m' * P₁, R' * P₁, Nat.mul_pos hR' hP₁_pos, fun r ↦ ?_⟩
    rw [satisfiesTrichotomy_iff]
    by_cases hr0 : r ∈ Z₀
    · exact Or.inl ((isZeroSeq_iff _).mpr fun t ↦ ((hprog_props m' R' hR' t).1 r).mp hr0)
    · by_cases hrpos : r ∈ Zpos
      · exact Or.inr (hZpos_done r hrpos)
      · refine Or.inr (Or.inr ((isAffineSeq_iff _).mpr ⟨0, 0, 0, 0, fun t ↦ ?_⟩))
        have h1 : iterPolyVec F w₀ (j₀ + m' * P₁ + t * (R' * P₁)) r = 1 :=
          (hprog_props m' R' hR' t).2.2 r hr0 hrpos
        rw [h1]
        exact ⟨one_ne_zero, by simp [polyHi_one], by simp [polyLo_one]⟩
  intro rem
  induction rem using Nat.strong_induction_on with
  | _ rem ih =>
    intro m₀ R Cl hR hCl_sub hrem hCl_closed hCl_done
    let J := j₀ + m₀ * P₁
    let P := R * P₁
    let H := iterPoly F P
    let W : ℕ → Q → BoolPoly := fun t r ↦ iterPolyVec F w₀ (J + t * P) r
    have hP_pos : 1 ≤ P := Nat.mul_pos hR hP₁_pos
    have hW_step : ∀ t r, W (t + 1) r = MvPolynomial.eval (W t) (H r) := by
      intro t r
      dsimp only [W, H]
      rw [eval_iterPoly]
      congr 1
      rw [Nat.add_mul, one_mul]; omega
    have hpres : ∀ r, classifyPoly (MvPolynomial.eval (W 0) (H r)) = classifyPoly (W 0 r) := by
      intro r
      rw [← hW_step 0 r]
      change c (J + 1 * P) r = c (J + 0 * P) r
      have h1 : J + 1 * P = j₀ + (m₀ + R) * P₁ := by dsimp only [J, P]; rw [Nat.add_mul]; omega
      have h0 : J + 0 * P = j₀ + m₀ * P₁ := by dsimp only [J]; simp
      rw [h1, h0, hc_prog, hc_prog]
    by_cases hrem0 : rem = 0
    · have hU_empty : Zpos \ Cl = ∅ := Finset.card_eq_zero.mp (hrem.trans hrem0)
      have hsub : Zpos ⊆ Cl := Finset.sdiff_eq_empty_iff_subset.mp hU_empty
      exact ⟨m₀, R, hR, fun r hr ↦ hCl_done r (hsub hr)⟩
    · -- `U := Zpos \ Cl` is nonempty; pick a minimal SCC `C ⊆ U`.
      let U : Finset Q := Zpos \ Cl
      have hU_ne : U.Nonempty := Finset.card_pos.mp (by dsimp only [U]; omega)
      let Reach : Q → Q → Prop := Relation.ReflTransGen (DepRel H Z₀ Zpos)
      let reachSet (u : Q) : Finset Q := Zpos.filter (fun v ↦ Reach u v)
      rcases Finset.exists_min_image U (fun u ↦ (reachSet u).card) hU_ne with
        ⟨qStar, hqStar_U, hmin⟩
      have hqStar_Zpos : qStar ∈ Zpos := (Finset.mem_sdiff.mp hqStar_U).1
      let C : Finset Q := Zpos.filter (fun v ↦ Reach qStar v ∧ Reach v qStar)
      have hqStar_C : qStar ∈ C :=
        Finset.mem_filter.mpr ⟨hqStar_Zpos, Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
      have hC_sub_U : C ⊆ U := by
        intro v hv
        have hv' := Finset.mem_filter.mp hv
        refine Finset.mem_sdiff.mpr ⟨hv'.1, fun hvCl ↦ ?_⟩
        have hCl_reach : ∀ {a b : Q}, Reach a b → a ∈ Cl → b ∈ Cl := by
          intro a b hab
          induction hab with
          | refl => exact id
          | tail _ hstep ih' => intro ha; exact hCl_closed _ (ih' ha) _ hstep
        exact (Finset.mem_sdiff.mp hqStar_U).2 (hCl_reach hv'.2.2 hvCl)
      have hC_sub_Zpos : C ⊆ Zpos := fun v hv ↦ (Finset.mem_filter.mp hv).1
      have hC_edges : ∀ u ∈ C, ∀ v, DepRel H Z₀ Zpos u v → v ∈ C ∨ v ∈ Cl := by
        intro u hu v huv
        have hu' := Finset.mem_filter.mp hu
        have hv_Zpos : v ∈ Zpos := ((depRel_iff H Z₀ Zpos u v).mp huv).2.1
        by_cases hvCl : v ∈ Cl
        · exact Or.inr hvCl
        · left
          have hvU : v ∈ U := Finset.mem_sdiff.mpr ⟨hv_Zpos, hvCl⟩
          have hqStar_v : Reach qStar v := Relation.ReflTransGen.tail hu'.2.1 huv
          have hsub_reach : reachSet v ⊆ reachSet qStar := by
            intro w hw
            have hw' := Finset.mem_filter.mp hw
            exact Finset.mem_filter.mpr ⟨hw'.1, Relation.ReflTransGen.trans hqStar_v hw'.2⟩
          have hcard_le : (reachSet qStar).card ≤ (reachSet v).card := hmin v hvU
          have heq_reach : reachSet v = reachSet qStar :=
            Finset.eq_of_subset_of_card_le hsub_reach hcard_le
          have hqStar_in : qStar ∈ reachSet v := by
            rw [heq_reach]
            exact Finset.mem_filter.mpr ⟨hqStar_Zpos, Relation.ReflTransGen.refl⟩
          exact Finset.mem_filter.mpr ⟨hv_Zpos, hqStar_v, (Finset.mem_filter.mp hqStar_in).2⟩
      have hClC_sub : Cl ∪ C ⊆ Zpos := Finset.union_subset hCl_sub hC_sub_Zpos
      have hClC_closed : ∀ u ∈ Cl ∪ C, ∀ v, DepRel H Z₀ Zpos u v → v ∈ Cl ∪ C := by
        intro u hu v huv
        rcases Finset.mem_union.mp hu with huCl | huC
        · exact Finset.mem_union_left _ (hCl_closed u huCl v huv)
        · rcases hC_edges u huC v huv with hvC | hvCl
          · exact Finset.mem_union_right _ hvC
          · exact Finset.mem_union_left _ hvCl
      have hrem_lt : (Zpos \ (Cl ∪ C)).card < rem := by
        rw [← hrem]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun v hv ↦ Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hv).1, fun hvCl ↦
            (Finset.mem_sdiff.mp hv).2 (Finset.mem_union_left _ hvCl)⟩, fun heq ↦ ?_⟩
        have hmem : qStar ∈ Zpos \ (Cl ∪ C) := by rw [heq]; exact hqStar_U
        exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_union_right _ hqStar_C)
      -- Helper: for `u ∈ Zpos`, `activeMonomials H Z₀ u` is nonempty and drives `polyHi`/`polyLo`.
      have hact_ne : ∀ u ∈ Zpos, (activeMonomials H Z₀ u).Nonempty := by
        intro u hu
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have h0 : W 1 u = 0 := by
          rw [hW_step 0 u, eval_mvPoly_eq_sum_active H u (W 0) Z₀ (hprog_props m₀ R hR 0).1,
            hemp, Finset.sum_empty]
        exact ((hprog_props m₀ R hR 1).2.1 u).mp hu |>.1 h0
      have hW_hi_step : ∀ u ∈ Zpos, ∀ t : ℕ,
          polyHi (W (t + 1) u) = (activeMonomials H Z₀ u).sup
            (fun μ ↦ polyHi ((H u).coeff μ) + ∑ s ∈ μ.support, μ s * polyHi (W t s)) := by
        intro u _ t
        rw [hW_step t u, eval_mvPoly_eq_sum_active H u (W t) Z₀ (hprog_props m₀ R hR t).1,
          polyHi_sum_eq_sup]
        refine Finset.sup_congr rfl fun μ hμ ↦ ?_
        have hμ' := (mem_activeMonomials_iff H Z₀ u μ).mp hμ
        have hμ_nz : ∀ s ∈ μ.support, W t s ≠ 0 := fun s hs h0 ↦
          hμ'.2 s hs (((hprog_props m₀ R hR t).1 s).mpr h0)
        exact polyHi_monomial_eval hμ'.1 hμ_nz
      have hW_lo_step : ∀ u (hu : u ∈ Zpos), ∀ t : ℕ,
          polyLo (W (t + 1) u) = (activeMonomials H Z₀ u).inf' (hact_ne u hu)
            (fun μ ↦ polyLo ((H u).coeff μ) + ∑ s ∈ μ.support, μ s * polyLo (W t s)) := by
        intro u hu t
        rw [hW_step t u, eval_mvPoly_eq_sum_active H u (W t) Z₀ (hprog_props m₀ R hR t).1]
        rw [polyLo_sum_eq_inf' (activeMonomials H Z₀ u) (hact_ne u hu) _ (fun μ hμ ↦ by
          have hμ' := (mem_activeMonomials_iff H Z₀ u μ).mp hμ
          exact monomial_eval_ne_zero hμ'.1 (fun s hs h0 ↦
            hμ'.2 s hs (((hprog_props m₀ R hR t).1 s).mpr h0)))]
        refine Finset.inf'_congr (hact_ne u hu) rfl fun μ hμ ↦ ?_
        have hμ' := (mem_activeMonomials_iff H Z₀ u μ).mp hμ
        have hμ_nz : ∀ s ∈ μ.support, W t s ≠ 0 := fun s hs h0 ↦
          hμ'.2 s hs (((hprog_props m₀ R hR t).1 s).mpr h0)
        exact polyLo_monomial_eval hμ'.1 hμ_nz
      have hreach_le : ∀ {u v : Q}, Reach u v →
          ∃ d : ℕ, ∀ t : ℕ, polyHi (W t v) ≤ polyHi (W (t + d) u) := by
        intro u v huv
        induction huv with
        | refl => exact ⟨0, fun _ ↦ le_refl _⟩
        | @tail b c _ hbc ih' =>
          rcases ih' with ⟨d, hd⟩
          refine ⟨d + 1, fun t ↦ ?_⟩
          rcases (depRel_iff H Z₀ Zpos b c).mp hbc with ⟨hbpos, _, μ, hμ, hcμ⟩
          have h1 : polyHi (W t c) ≤ polyHi (W (t + 1) b) := by
            rw [hW_hi_step b hbpos t]
            have hc_pos : 1 ≤ μ c := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hcμ)
            have hle_sum : polyHi (W t c) ≤ ∑ s ∈ μ.support, μ s * polyHi (W t s) :=
              le_trans (Nat.le_mul_of_pos_left _ hc_pos)
                (Finset.single_le_sum (f := fun s ↦ μ s * polyHi (W t s))
                  (fun _ _ ↦ Nat.zero_le _) hcμ)
            exact le_trans (le_trans hle_sum (Nat.le_add_left _ _))
              (Finset.le_sup
                (f := fun μ ↦ polyHi ((H b).coeff μ) + ∑ s ∈ μ.support, μ s * polyHi (W t s)) hμ)
          have h2 := hd (t + 1)
          have hidx : t + 1 + d = t + (d + 1) := by omega
          rw [hidx] at h2
          exact le_trans h1 h2
      -- Define the Superlinear trigger predicate on `C`.
      let HasTrigger : Prop :=
        ∃ q₀ ∈ C, ∃ μ₀ ∈ activeMonomials H Z₀ q₀,
          (∃ r ∈ μ₀.support, r ∈ Cl ∧ IsSuperlinearSeq (fun t ↦ W t r)) ∨
          (2 ≤ ∑ r ∈ C, μ₀ r) ∨
          (∃ r ∈ C, r ∈ μ₀.support ∧ ∃ s ∈ μ₀.support, s ∈ Cl ∧
            ∃ aH bH aL bL : ℕ, 1 ≤ aH ∧
              ∀ t, W t s ≠ 0 ∧ polyHi (W t s) = aH * t + bH ∧ polyLo (W t s) = aL * t + bL)
      by_cases htrig : HasTrigger
      · -- Subcase A: Superlinear trigger — every `q ∈ C` is `Superlinear` on `(J, P)`!
        have hq₀_super : ∃ q₀ ∈ C, IsSuperlinearSeq (fun t ↦ W t q₀) := by
          rcases htrig with ⟨q₀, hq₀C, μ₀, hμ₀, hT1 | hT2 | hT3⟩
          · -- Trigger 1: depends on a superlinear `r ∈ Cl`.
            rcases hT1 with ⟨r, hrμ, _, hrSup⟩
            refine ⟨q₀, hq₀C, (isSuperlinearSeq_iff _).mpr fun K ↦ ?_⟩
            rcases (isSuperlinearSeq_iff _).mp hrSup (2 * K + 1) with ⟨T₁, hT₁⟩
            refine ⟨max (T₁ + 1) 2, fun t ht ↦ ?_⟩
            have hq_ne : W t q₀ ≠ 0 := ((hprog_props m₀ R hR t).2.1 q₀).mp (hC_sub_Zpos hq₀C) |>.1
            refine ⟨hq_ne, ?_⟩
            have ht1 : T₁ ≤ t - 1 := by omega
            have hgt := (hT₁ (t - 1) ht1).2
            have hr_pos : 1 ≤ μ₀ r := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hrμ)
            have hle : polyHi (W (t - 1) r) ≤ polyHi (W t q₀) := by
              have hts : t = (t - 1) + 1 := by omega
              rw [hts, hW_hi_step q₀ (hC_sub_Zpos hq₀C) (t - 1)]
              have hsum := Finset.single_le_sum (f := fun s ↦ μ₀ s * polyHi (W (t - 1) s))
                (fun _ _ ↦ Nat.zero_le _) hrμ
              exact le_trans (le_trans (Nat.le_mul_of_pos_left _ hr_pos) hsum)
                (le_trans (Nat.le_add_left _ _) (Finset.le_sup
                  (f := fun μ ↦ polyHi ((H q₀).coeff μ) +
                    ∑ s ∈ μ.support, μ s * polyHi (W (t - 1) s)) hμ₀))
            have hle_t : t ≤ 2 * (t - 1) := by omega
            nlinarith
          · -- Trigger 2: `∑ r ∈ C, μ₀ r ≥ 2` → exponential growth `2 ^ k ≤ polyHi (W t q₀)`.
            have hex_pair : ∃ r₁ ∈ C, ∃ r₂ ∈ C,
                ∀ t, polyHi (W t r₁) + polyHi (W t r₂) ≤ polyHi (W (t + 1) q₀) := by
              by_cases hex2 : ∃ r₁ ∈ C, 2 ≤ μ₀ r₁
              · rcases hex2 with ⟨r₁, hr₁C, h2⟩
                refine ⟨r₁, hr₁C, r₁, hr₁C, fun t ↦ ?_⟩
                rw [hW_hi_step q₀ (hC_sub_Zpos hq₀C) t]
                have hr₁_supp : r₁ ∈ μ₀.support := Finsupp.mem_support_iff.mpr (by omega)
                have h1 : polyHi (W t r₁) + polyHi (W t r₁) ≤ μ₀ r₁ * polyHi (W t r₁) := by
                  calc polyHi (W t r₁) + polyHi (W t r₁) = 2 * polyHi (W t r₁) := by omega
                    _ ≤ μ₀ r₁ * polyHi (W t r₁) := Nat.mul_le_mul_right _ h2
                have h2' := Finset.single_le_sum (f := fun s ↦ μ₀ s * polyHi (W t s))
                  (fun _ _ ↦ Nat.zero_le _) hr₁_supp
                exact le_trans (le_trans h1 h2') (le_trans (Nat.le_add_left _ _)
                  (Finset.le_sup (f := fun μ ↦ polyHi ((H q₀).coeff μ) +
                    ∑ s ∈ μ.support, μ s * polyHi (W t s)) hμ₀))
              · push Not at hex2
                have hcard2 : 2 ≤ (C.filter (fun r ↦ μ₀ r ≠ 0)).card := by
                  have hsum_le : (∑ r ∈ C, μ₀ r) ≤ (C.filter (fun r ↦ μ₀ r ≠ 0)).card := by
                    rw [← Finset.sum_filter_ne_zero]
                    calc ∑ r ∈ C.filter (fun r ↦ μ₀ r ≠ 0), μ₀ r
                        ≤ ∑ _r ∈ C.filter (fun r ↦ μ₀ r ≠ 0), 1 :=
                          Finset.sum_le_sum fun r hr ↦ by
                            have := hex2 r (Finset.mem_filter.mp hr).1; omega
                      _ = (C.filter (fun r ↦ μ₀ r ≠ 0)).card := by simp
                  omega
                rcases Finset.one_lt_card.mp (by omega : 1 < (C.filter (fun r ↦ μ₀ r ≠ 0)).card)
                  with ⟨r₁, hr₁, r₂, hr₂, hne⟩
                have hr₁C : r₁ ∈ C := (Finset.mem_filter.mp hr₁).1
                have hr₂C : r₂ ∈ C := (Finset.mem_filter.mp hr₂).1
                have hr₁_supp : r₁ ∈ μ₀.support :=
                  Finsupp.mem_support_iff.mpr (Finset.mem_filter.mp hr₁).2
                have hr₂_supp : r₂ ∈ μ₀.support :=
                  Finsupp.mem_support_iff.mpr (Finset.mem_filter.mp hr₂).2
                refine ⟨r₁, hr₁C, r₂, hr₂C, fun t ↦ ?_⟩
                rw [hW_hi_step q₀ (hC_sub_Zpos hq₀C) t]
                have hsub2 : ({r₁, r₂} : Finset Q) ⊆ μ₀.support := by
                  intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
                  · exact hr₁_supp
                  · rw [Finset.mem_singleton.mp hx']; exact hr₂_supp
                have hsum2 : μ₀ r₁ * polyHi (W t r₁) + μ₀ r₂ * polyHi (W t r₂) ≤
                    ∑ s ∈ μ₀.support, μ₀ s * polyHi (W t s) := by
                  have hpair : ∑ s ∈ ({r₁, r₂} : Finset Q), μ₀ s * polyHi (W t s) =
                      μ₀ r₁ * polyHi (W t r₁) + μ₀ r₂ * polyHi (W t r₂) := by
                    rw [Finset.sum_pair hne]
                  rw [← hpair]
                  exact Finset.sum_le_sum_of_subset hsub2
                have h1 : polyHi (W t r₁) ≤ μ₀ r₁ * polyHi (W t r₁) :=
                  Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (Finset.mem_filter.mp hr₁).2)
                have h2' : polyHi (W t r₂) ≤ μ₀ r₂ * polyHi (W t r₂) :=
                  Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (Finset.mem_filter.mp hr₂).2)
                exact le_trans (Nat.add_le_add h1 h2')
                  (le_trans hsum2 (le_trans (Nat.le_add_left _ _)
                    (Finset.le_sup (f := fun μ ↦ polyHi ((H q₀).coeff μ) +
                      ∑ s ∈ μ.support, μ s * polyHi (W t s)) hμ₀)))
            rcases hex_pair with ⟨r₁, hr₁C, r₂, hr₂C, hpair_le⟩
            have hreach1 : Reach r₁ q₀ := Relation.ReflTransGen.trans
              (Finset.mem_filter.mp hr₁C).2.2 (Finset.mem_filter.mp hq₀C).2.1
            have hreach2 : Reach r₂ q₀ := Relation.ReflTransGen.trans
              (Finset.mem_filter.mp hr₂C).2.2 (Finset.mem_filter.mp hq₀C).2.1
            rcases hreach_le hreach1 with ⟨d₁, hd₁⟩
            rcases hreach_le hreach2 with ⟨d₂, hd₂⟩
            let M : ℕ := max d₁ d₂ + 1
            have hexp_lb : ∀ k t : ℕ, k * M ≤ t → 2 ^ k ≤ polyHi (W t q₀) := by
              intro k
              induction k with
              | zero =>
                intro t _
                simpa using ((hprog_props m₀ R hR t).2.1 q₀).mp (hC_sub_Zpos hq₀C) |>.2
              | succ k ihk =>
                intro t ht
                have ht' : k * M + M ≤ t := by rwa [Nat.add_mul, one_mul] at ht
                have h1 : k * M ≤ t - 1 - d₁ := by dsimp only [M] at *; omega
                have h2 : k * M ≤ t - 1 - d₂ := by dsimp only [M] at *; omega
                have hstep1 : 2 ^ k ≤ polyHi (W (t - 1) r₁) := by
                  have := hd₁ (t - 1 - d₁)
                  have heq : t - 1 - d₁ + d₁ = t - 1 := by dsimp only [M] at *; omega
                  rw [heq] at this
                  exact le_trans (ihk _ h1) this
                have hstep2 : 2 ^ k ≤ polyHi (W (t - 1) r₂) := by
                  have := hd₂ (t - 1 - d₂)
                  have heq : t - 1 - d₂ + d₂ = t - 1 := by dsimp only [M] at *; omega
                  rw [heq] at this
                  exact le_trans (ihk _ h2) this
                have hts : t = (t - 1) + 1 := by dsimp only [M] at *; omega
                have hsum := hpair_le (t - 1)
                rw [← hts] at hsum
                calc 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; omega
                  _ ≤ polyHi (W (t - 1) r₁) + polyHi (W (t - 1) r₂) := Nat.add_le_add hstep1 hstep2
                  _ ≤ polyHi (W t q₀) := hsum
            refine ⟨q₀, hq₀C, (isSuperlinearSeq_iff _).mpr fun K ↦ ?_⟩
            rcases exists_pow_two_gt_linear K M with ⟨k₀, hk₀⟩
            refine ⟨k₀ * M, fun t ht ↦ ?_⟩
            have hq_ne : W t q₀ ≠ 0 := ((hprog_props m₀ R hR t).2.1 q₀).mp (hC_sub_Zpos hq₀C) |>.1
            refine ⟨hq_ne, ?_⟩
            let k := t / M
            have hM_pos : 0 < M := by dsimp only [M]; omega
            have hk_ge : k₀ ≤ k := (Nat.le_div_iff_mul_le hM_pos).mpr ht
            have hkt_le : k * M ≤ t := Nat.div_mul_le_self t M
            have ht_lt : t < (k + 1) * M := by
              rw [Nat.add_mul, one_mul]
              have hdm := Nat.div_add_mod t M
              have hmlt := Nat.mod_lt t hM_pos
              rw [mul_comm] at hdm
              dsimp only [k]; omega
            have hK_lt : K * t ≤ K * ((k + 1) * M) := Nat.mul_le_mul_left K (le_of_lt ht_lt)
            exact lt_of_le_of_lt hK_lt (lt_of_lt_of_le (hk₀ k hk_ge) (hexp_lb k t hkt_le))
          · -- Trigger 3: `r ∈ C` + lower `Affine` `s ∈ Cl` with `aH ≥ 1` → quadratic growth!
            rcases hT3 with ⟨r, hrC, hrμ, s, hsμ, hsCl, aH, bH, aL, bL, haH, hsAff⟩
            have hrs_ne : r ≠ s := fun heq ↦ by
              subst heq; exact (Finset.mem_sdiff.mp (hC_sub_U hrC)).2 hsCl
            have hstep_le : ∀ t, polyHi (W t r) + t ≤ polyHi (W (t + 1) q₀) := by
              intro t
              rw [hW_hi_step q₀ (hC_sub_Zpos hq₀C) t]
              have hsub2 : ({r, s} : Finset Q) ⊆ μ₀.support := by
                intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
                · exact hrμ
                · rw [Finset.mem_singleton.mp hx']; exact hsμ
              have hsum2 : μ₀ r * polyHi (W t r) + μ₀ s * polyHi (W t s) ≤
                  ∑ u ∈ μ₀.support, μ₀ u * polyHi (W t u) := by
                have hpair : ∑ u ∈ ({r, s} : Finset Q), μ₀ u * polyHi (W t u) =
                    μ₀ r * polyHi (W t r) + μ₀ s * polyHi (W t s) := Finset.sum_pair hrs_ne
                rw [← hpair]
                exact Finset.sum_le_sum_of_subset hsub2
              have h1 : polyHi (W t r) ≤ μ₀ r * polyHi (W t r) :=
                Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hrμ))
              have h2 : t ≤ μ₀ s * polyHi (W t s) := by
                have hs_eq := (hsAff t).2.1
                have hs_pos : 1 ≤ μ₀ s := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hsμ)
                have ht_le : t ≤ polyHi (W t s) := by
                  rw [hs_eq]
                  calc t = 1 * t := (one_mul t).symm
                    _ ≤ aH * t := Nat.mul_le_mul_right t haH
                    _ ≤ aH * t + bH := Nat.le_add_right _ _
                exact le_trans ht_le (Nat.le_mul_of_pos_left _ hs_pos)
              exact le_trans (Nat.add_le_add h1 h2)
                (le_trans hsum2 (le_trans (Nat.le_add_left _ _)
                  (Finset.le_sup (f := fun μ ↦ polyHi ((H q₀).coeff μ) +
                    ∑ u ∈ μ.support, μ u * polyHi (W t u)) hμ₀)))
            have hreach_r : Reach r q₀ := Relation.ReflTransGen.trans
              (Finset.mem_filter.mp hrC).2.2 (Finset.mem_filter.mp hq₀C).2.1
            rcases hreach_le hreach_r with ⟨d₁, hd₁⟩
            let M : ℕ := d₁ + 1
            have hquad_lb : ∀ k t : ℕ, k * M ≤ t → k * (k - 1) ≤ 2 * polyHi (W t q₀) := by
              intro k
              induction k with
              | zero => intro _ _; simp
              | succ k ihk =>
                intro t ht
                have ht' : k * M + M ≤ t := by rwa [Nat.add_mul, one_mul] at ht
                have h1 : k * M ≤ t - 1 - d₁ := by dsimp only [M] at *; omega
                have h2 : k ≤ t - 1 := by
                  have : k * M ≤ t - 1 := by dsimp only [M] at *; omega
                  have : k ≤ k * M := Nat.le_mul_of_pos_right k (by dsimp only [M]; omega)
                  omega
                have hstep1 : k * (k - 1) ≤ 2 * polyHi (W (t - 1) r) := by
                  have hle := hd₁ (t - 1 - d₁)
                  have heq : t - 1 - d₁ + d₁ = t - 1 := by dsimp only [M] at *; omega
                  rw [heq] at hle
                  exact le_trans (ihk _ h1) (Nat.mul_le_mul_left 2 hle)
                have hts : t = (t - 1) + 1 := by dsimp only [M] at *; omega
                have hsum := hstep_le (t - 1)
                rw [← hts] at hsum
                have hmul : (k + 1) * k = k * (k - 1) + 2 * k := by
                  cases k with
                  | zero => simp
                  | succ k' => simp only [Nat.add_sub_cancel]; ring
                simp only [Nat.add_sub_cancel]
                omega
            refine ⟨q₀, hq₀C, (isSuperlinearSeq_iff _).mpr fun K ↦ ?_⟩
            let k₀ : ℕ := 2 * (K + 1) * M + 2
            refine ⟨k₀ * M, fun t ht ↦ ?_⟩
            have hq_ne : W t q₀ ≠ 0 := ((hprog_props m₀ R hR t).2.1 q₀).mp (hC_sub_Zpos hq₀C) |>.1
            refine ⟨hq_ne, ?_⟩
            let k := t / M
            have hM_pos : 0 < M := by dsimp only [M]; omega
            have hk_ge : k₀ ≤ k := (Nat.le_div_iff_mul_le hM_pos).mpr ht
            have hkt_le : k * M ≤ t := Nat.div_mul_le_self t M
            have ht_lt : t < (k + 1) * M := by
              rw [Nat.add_mul, one_mul]
              have hdm := Nat.div_add_mod t M
              have hmlt := Nat.mod_lt t hM_pos
              rw [mul_comm] at hdm
              dsimp only [k]; omega
            have hlb := hquad_lb k t hkt_le
            have h1 : 2 * (K * t) < k * (k - 1) := by
              have h2 : K * t ≤ K * ((k + 1) * M) := Nat.mul_le_mul_left K (le_of_lt ht_lt)
              have hk1 : 2 * (K + 1) * M + 1 ≤ k - 1 := by dsimp only [k₀] at hk_ge; omega
              have h3 : (2 * (K + 1) * M + 1) * k ≤ (k - 1) * k := Nat.mul_le_mul_right k hk1
              have hKM : 2 * K * M < k := by
                have hle : 2 * K * M ≤ 2 * (K + 1) * M := by
                  calc 2 * K * M = (2 * K) * M := rfl
                    _ ≤ (2 * (K + 1)) * M := Nat.mul_le_mul_right M (by omega)
                dsimp only [k₀] at hk_ge; omega
              calc 2 * (K * t) ≤ 2 * (K * ((k + 1) * M)) := Nat.mul_le_mul_left 2 h2
                _ = 2 * K * M * k + 2 * K * M := by ring
                _ < 2 * K * M * k + k := by omega
                _ ≤ 2 * K * M * k + 2 * M * k + k := by omega
                _ = (2 * (K + 1) * M + 1) * k := by ring
                _ ≤ (k - 1) * k := h3
                _ = k * (k - 1) := mul_comm _ _
            omega
        -- Propagate superlinearity from `q₀ ∈ C` to every `q ∈ C`!
        rcases hq₀_super with ⟨q₀, hq₀C, hq₀Sup⟩
        have hC_super : ∀ q ∈ C, IsSuperlinearSeq (fun t ↦ W t q) := by
          intro q hqC
          rw [isSuperlinearSeq_iff]
          intro K
          have hreach : Reach q q₀ := Relation.ReflTransGen.trans
            (Finset.mem_filter.mp hqC).2.2 (Finset.mem_filter.mp hq₀C).2.1
          rcases hreach_le hreach with ⟨d, hd⟩
          rcases (isSuperlinearSeq_iff _).mp hq₀Sup (2 * K + 1) with ⟨T₁, hT₁⟩
          refine ⟨max (T₁ + d) (2 * d), fun t ht ↦ ?_⟩
          have hq_ne : W t q ≠ 0 := ((hprog_props m₀ R hR t).2.1 q).mp (hC_sub_Zpos hqC) |>.1
          refine ⟨hq_ne, ?_⟩
          have hgt := (hT₁ (t - d) (by omega)).2
          have hle := hd (t - d)
          have heq : t - d + d = t := by omega
          rw [heq] at hle
          have hle_t : t ≤ 2 * (t - d) := by omega
          nlinarith
        exact ih (Zpos \ (Cl ∪ C)).card hrem_lt m₀ R (Cl ∪ C) hR hClC_sub rfl hClC_closed
          (fun r hr ↦ by
            rcases Finset.mem_union.mp hr with hrCl | hrC
            · exact hCl_done r hrCl
            · exact Or.inl (hC_super r hrC))
      · -- Subcase B: No superlinear trigger in `C` — pure max-plus / min-plus linear SCC!
        have hno_sup : ∀ q ∈ C, ∀ μ ∈ activeMonomials H Z₀ q,
            ∀ r ∈ μ.support, r ∈ Cl → IsAffineSeq (fun t ↦ W t r) := by
          intro q hq μ hμ r hrμ hrCl
          rcases hCl_done r hrCl with hSup | hAff
          · exfalso; exact htrig ⟨q, hq, μ, hμ, Or.inl ⟨r, hrμ, hrCl, hSup⟩⟩
          · exact hAff
        have hdeg_le_one : ∀ q ∈ C, ∀ μ ∈ activeMonomials H Z₀ q, ∑ r ∈ C, μ r ≤ 1 := by
          intro q hq μ hμ
          by_contra hgt
          exact htrig ⟨q, hq, μ, hμ, Or.inr (Or.inl (by omega))⟩
        let isAffCl (s : Q) : Prop := s ∈ Cl ∧ IsAffineSeq (fun t ↦ W t s)
        have haff_ex : ∀ s : Q, ∃ p : ℕ × ℕ × ℕ × ℕ,
            isAffCl s → ∀ t, W t s ≠ 0 ∧ polyHi (W t s) = p.1 * t + p.2.1 ∧
              polyLo (W t s) = p.2.2.1 * t + p.2.2.2 := by
          intro s
          by_cases h : isAffCl s
          · rcases (isAffineSeq_iff _).mp h.2 with ⟨aH, bH, aL, bL, hfit⟩
            exact ⟨(aH, bH, aL, bL), fun _ ↦ hfit⟩
          · exact ⟨(0, 0, 0, 0), fun h' ↦ absurd h' h⟩
        choose affP haffP using haff_ex
        let aH : Q → ℕ := fun s ↦ (affP s).1
        let bH : Q → ℕ := fun s ↦ (affP s).2.1
        let aL : Q → ℕ := fun s ↦ (affP s).2.2.1
        let bL : Q → ℕ := fun s ↦ (affP s).2.2.2
        have haL_le_aH : ∀ s, isAffCl s → aL s ≤ aH s := by
          intro s hs
          by_contra hgt
          have h1 := haffP s hs (bH s + 1)
          have hle := polyLo_le_polyHi (W (bH s + 1) s)
          rw [h1.2.1, h1.2.2] at hle
          nlinarith
        have hsupp_part : ∀ q ∈ C, ∀ μ ∈ activeMonomials H Z₀ q, ∀ s ∈ μ.support,
            s ∈ C ∨ isAffCl s ∨ (s ∉ Z₀ ∧ s ∉ Zpos) := by
          intro q hq μ hμ s hsμ
          have hs0 : s ∉ Z₀ := ((mem_activeMonomials_iff H Z₀ q μ).mp hμ).2 s hsμ
          by_cases hspos : s ∈ Zpos
          · have hdep : DepRel H Z₀ Zpos q s :=
              (depRel_iff H Z₀ Zpos q s).mpr ⟨hC_sub_Zpos hq, hspos, μ, hμ, hsμ⟩
            rcases hC_edges q hq s hdep with hsC | hsCl
            · exact Or.inl hsC
            · exact Or.inr (Or.inl ⟨hsCl, hno_sup q hq μ hμ s hsμ hsCl⟩)
          · exact Or.inr (Or.inr ⟨hs0, hspos⟩)
        have hlin_zero_slope : ∀ q ∈ C, ∀ μ ∈ activeMonomials H Z₀ q,
            ∀ r ∈ C, r ∈ μ.support → ∀ s ∈ μ.support, s ∈ Cl → aH s = 0 ∧ aL s = 0 := by
          intro q hq μ hμ r hrC hrμ s hsμ hsCl
          have hsAff : isAffCl s := ⟨hsCl, hno_sup q hq μ hμ s hsμ hsCl⟩
          have haH0 : aH s = 0 := by
            by_contra hne
            exact htrig ⟨q, hq, μ, hμ, Or.inr (Or.inr
              ⟨r, hrC, hrμ, s, hsμ, hsCl, aH s, bH s, aL s, bL s, by omega, haffP s hsAff⟩)⟩
          have haL0 : aL s = 0 := by have := haL_le_aH s hsAff; omega
          exact ⟨haH0, haL0⟩
        -- Build the finite max-plus / min-plus graph on `V := {q // q ∈ C} ⊕ SrcIdx`.
        let srcFinset : Finset (Σ q : {x // x ∈ C}, (Q →₀ ℕ)) :=
          Finset.univ.sigma fun q : {x // x ∈ C} ↦
            (activeMonomials H Z₀ q.1).filter (fun μ ↦ ∀ r ∈ C, r ∉ μ.support)
        let SrcIdx := { p : Σ q : {x // x ∈ C}, (Q →₀ ℕ) // p ∈ srcFinset }
        have hsrc_act : ∀ src : SrcIdx, src.1.2 ∈ activeMonomials H Z₀ src.1.1.1 := fun src ↦
          (Finset.mem_filter.mp (Finset.mem_sigma.mp src.2).2).1
        have hsrc_notC : ∀ src : SrcIdx, ∀ r ∈ C, r ∉ src.1.2.support := fun src ↦
          (Finset.mem_filter.mp (Finset.mem_sigma.mp src.2).2).2
        let mkSrc (q : {x // x ∈ C}) (μ : Q →₀ ℕ) (hμ : μ ∈ activeMonomials H Z₀ q.1)
            (hno : ∀ r ∈ C, r ∉ μ.support) : SrcIdx :=
          ⟨⟨q, μ⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ q, Finset.mem_filter.mpr ⟨hμ, hno⟩⟩⟩
        let V := {q // q ∈ C} ⊕ SrcIdx
        let N_V : ℕ := Fintype.card V
        let eV : V ≃ Fin N_V := Fintype.equivFin V
        let wHi1 (q : Q) (μ : Q →₀ ℕ) : ℕ :=
          polyHi ((H q).coeff μ) + ∑ s ∈ μ.support.filter (fun s ↦ s ∈ Cl), μ s * bH s
        let wLo1 (q : Q) (μ : Q →₀ ℕ) : ℕ :=
          polyLo ((H q).coeff μ) + ∑ s ∈ μ.support.filter (fun s ↦ s ∈ Cl), μ s * bL s
        let srcAH (src : SrcIdx) : ℕ :=
          ∑ s ∈ src.1.2.support.filter (fun s ↦ s ∈ Cl), src.1.2 s * aH s
        let srcBH (src : SrcIdx) : ℕ :=
          polyHi ((H src.1.1.1).coeff src.1.2) +
            ∑ s ∈ src.1.2.support.filter (fun s ↦ s ∈ Cl), src.1.2 s * bH s
        let srcAL (src : SrcIdx) : ℕ :=
          ∑ s ∈ src.1.2.support.filter (fun s ↦ s ∈ Cl), src.1.2 s * aL s
        let srcBL (src : SrcIdx) : ℕ :=
          polyLo ((H src.1.1.1).coeff src.1.2) +
            ∑ s ∈ src.1.2.support.filter (fun s ↦ s ∈ Cl), src.1.2 s * bL s
        let type1Set (q r : {q // q ∈ C}) : Finset (Q →₀ ℕ) :=
          (activeMonomials H Z₀ q.1).filter (fun μ ↦ r.1 ∈ μ.support)
        let AdjV : V → V → Prop
          | Sum.inl q, Sum.inl r => (type1Set q r).Nonempty
          | Sum.inl q, Sum.inr src => src.1.1 = q
          | Sum.inr _, Sum.inl _ => False
          | Sum.inr src₁, Sum.inr src₂ => src₁ = src₂
        let WMaxV : V → V → ℕ
          | Sum.inl q, Sum.inl r => (type1Set q r).sup (fun μ ↦ wHi1 q.1 μ)
          | Sum.inl _, Sum.inr _ => 0
          | Sum.inr _, Sum.inl _ => 0
          | Sum.inr src₁, Sum.inr _ => srcAH src₁
        let WMinV : V → V → ℕ
          | Sum.inl q, Sum.inl r =>
              if h : (type1Set q r).Nonempty then
                (type1Set q r).inf' h (fun μ ↦ wLo1 q.1 μ)
              else 0
          | Sum.inl _, Sum.inr _ => 0
          | Sum.inr _, Sum.inl _ => 0
          | Sum.inr src₁, Sum.inr _ => srcAL src₁
        let initMaxV : V → ℕ
          | Sum.inl q => polyHi (W 0 q.1)
          | Sum.inr src => srcBH src
        let initMinV : V → ℕ
          | Sum.inl q => polyLo (W 0 q.1)
          | Sum.inr src => srcBL src
        let Adj : Fin N_V → Fin N_V → Prop := fun u v ↦ AdjV (eV.symm u) (eV.symm v)
        let W_max : Fin N_V → Fin N_V → ℕ := fun u v ↦ WMaxV (eV.symm u) (eV.symm v)
        let W_min : Fin N_V → Fin N_V → ℕ := fun u v ↦ WMinV (eV.symm u) (eV.symm v)
        let init_max : Fin N_V → ℕ := fun u ↦ initMaxV (eV.symm u)
        let init_min : Fin N_V → ℕ := fun u ↦ initMinV (eV.symm u)
        have hOutV : ∀ x : V, ∃ y : V, AdjV x y := by
          rintro (q | src)
          · rcases hact_ne q.1 (hC_sub_Zpos q.2) with ⟨μ, hμ⟩
            by_cases hex : ∃ r ∈ C, r ∈ μ.support
            · rcases hex with ⟨r, hrC, hrμ⟩
              exact ⟨Sum.inl ⟨r, hrC⟩, ⟨μ, Finset.mem_filter.mpr ⟨hμ, hrμ⟩⟩⟩
            · push Not at hex
              exact ⟨Sum.inr (mkSrc q μ hμ hex), rfl⟩
          · exact ⟨Sum.inr src, rfl⟩
        have hOut : ∀ u : Fin N_V, ∃ v : Fin N_V, Adj u v := fun u ↦ by
          rcases hOutV (eV.symm u) with ⟨y, hy⟩
          exact ⟨eV y, by simpa [Adj] using hy⟩
        have htype1_eval : ∀ (q r : {q // q ∈ C}) (μ : Q →₀ ℕ), μ ∈ type1Set q r → ∀ t : ℕ,
            (polyHi ((H q.1).coeff μ) + ∑ s ∈ μ.support, μ s * polyHi (W t s) =
              wHi1 q.1 μ + polyHi (W t r.1)) ∧
            (polyLo ((H q.1).coeff μ) + ∑ s ∈ μ.support, μ s * polyLo (W t s) =
              wLo1 q.1 μ + polyLo (W t r.1)) := by
          intro q r μ hμ t
          have hμ_act : μ ∈ activeMonomials H Z₀ q.1 := (Finset.mem_filter.mp hμ).1
          have hr_supp : r.1 ∈ μ.support := (Finset.mem_filter.mp hμ).2
          have hμ_r_eq1 : μ r.1 = 1 := by
            have hge1 : 1 ≤ μ r.1 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hr_supp)
            have hle1 : μ r.1 ≤ ∑ x ∈ C, μ x :=
              Finset.single_le_sum (f := fun x ↦ μ x) (fun _ _ ↦ Nat.zero_le _) r.2
            have hsum1 := hdeg_le_one q.1 q.2 μ hμ_act
            omega
          have hother_notC : ∀ s ∈ μ.support.erase r.1, s ∉ C := by
            intro s hs hsC
            have hne : s ≠ r.1 := Finset.ne_of_mem_erase hs
            have hs_supp : s ∈ μ.support := Finset.mem_of_mem_erase hs
            have hs_pos : 1 ≤ μ s := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hs_supp)
            have hsub2 : ({r.1, s} : Finset Q) ⊆ C := by
              intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact r.2
              · rw [Finset.mem_singleton.mp hx']; exact hsC
            have hge2 : 2 ≤ ∑ x ∈ C, μ x := by
              have hle := Finset.sum_le_sum_of_subset (f := fun x ↦ μ x) hsub2
              rw [Finset.sum_pair (Ne.symm hne)] at hle
              omega
            have hsum1 := hdeg_le_one q.1 q.2 μ hμ_act
            omega
          have hr_notCl : r.1 ∉ Cl := (Finset.mem_sdiff.mp (hC_sub_U r.2)).2
          have hsplit_hi : (∑ s ∈ μ.support, μ s * polyHi (W t s)) =
              (∑ s ∈ μ.support.filter (fun s ↦ s ∈ Cl), μ s * bH s) + polyHi (W t r.1) := by
            rw [← Finset.sum_erase_add _ _ hr_supp, hμ_r_eq1, one_mul]
            congr 1
            have hfilt_sub : μ.support.filter (fun s ↦ s ∈ Cl) ⊆ μ.support.erase r.1 := by
              intro s hs
              have hs' := Finset.mem_filter.mp hs
              exact Finset.mem_erase.mpr ⟨fun heq ↦ hr_notCl (heq ▸ hs'.2), hs'.1⟩
            rw [← Finset.sum_subset hfilt_sub]
            · refine Finset.sum_congr rfl fun s hs ↦ ?_
              have hs' := Finset.mem_filter.mp hs
              have hsAff : isAffCl s := ⟨hs'.2, hno_sup q.1 q.2 μ hμ_act s hs'.1 hs'.2⟩
              have hslope := hlin_zero_slope q.1 q.2 μ hμ_act r.1 r.2 hr_supp s hs'.1 hs'.2
              dsimp only [aH, bH] at hslope ⊢
              rw [(haffP s hsAff t).2.1, hslope.1, zero_mul, zero_add]
            · intro s hs hnot
              have hs_supp : s ∈ μ.support := Finset.mem_of_mem_erase hs
              have hs_notC := hother_notC s hs
              have hs_notCl : s ∉ Cl := fun hCl ↦ hnot (Finset.mem_filter.mpr ⟨hs_supp, hCl⟩)
              rcases hsupp_part q.1 q.2 μ hμ_act s hs_supp with hC | hAff | ⟨hs0, hspos⟩
              · exact absurd hC hs_notC
              · exact absurd hAff.1 hs_notCl
              · dsimp only [W, J, P]
                rw [(hprog_props m₀ R hR t).2.2 s hs0 hspos, polyHi_one, mul_zero]
          have hsplit_lo : (∑ s ∈ μ.support, μ s * polyLo (W t s)) =
              (∑ s ∈ μ.support.filter (fun s ↦ s ∈ Cl), μ s * bL s) + polyLo (W t r.1) := by
            rw [← Finset.sum_erase_add _ _ hr_supp, hμ_r_eq1, one_mul]
            congr 1
            have hfilt_sub : μ.support.filter (fun s ↦ s ∈ Cl) ⊆ μ.support.erase r.1 := by
              intro s hs
              have hs' := Finset.mem_filter.mp hs
              exact Finset.mem_erase.mpr ⟨fun heq ↦ hr_notCl (heq ▸ hs'.2), hs'.1⟩
            rw [← Finset.sum_subset hfilt_sub]
            · refine Finset.sum_congr rfl fun s hs ↦ ?_
              have hs' := Finset.mem_filter.mp hs
              have hsAff : isAffCl s := ⟨hs'.2, hno_sup q.1 q.2 μ hμ_act s hs'.1 hs'.2⟩
              have hslope := hlin_zero_slope q.1 q.2 μ hμ_act r.1 r.2 hr_supp s hs'.1 hs'.2
              dsimp only [aL, bL] at hslope ⊢
              rw [(haffP s hsAff t).2.2, hslope.2, zero_mul, zero_add]
            · intro s hs hnot
              have hs_supp : s ∈ μ.support := Finset.mem_of_mem_erase hs
              have hs_notC := hother_notC s hs
              have hs_notCl : s ∉ Cl := fun hCl ↦ hnot (Finset.mem_filter.mpr ⟨hs_supp, hCl⟩)
              rcases hsupp_part q.1 q.2 μ hμ_act s hs_supp with hC | hAff | ⟨hs0, hspos⟩
              · exact absurd hC hs_notC
              · exact absurd hAff.1 hs_notCl
              · dsimp only [W, J, P]
                rw [(hprog_props m₀ R hR t).2.2 s hs0 hspos, polyLo_one, mul_zero]
          constructor
          · rw [hsplit_hi]; dsimp only [wHi1]; omega
          · rw [hsplit_lo]; dsimp only [wLo1]; omega
        have htype2_eval : ∀ (src : SrcIdx) (t : ℕ),
            (polyHi ((H src.1.1.1).coeff src.1.2) +
                ∑ s ∈ src.1.2.support, src.1.2 s * polyHi (W t s) = srcAH src * t + srcBH src) ∧
            (polyLo ((H src.1.1.1).coeff src.1.2) +
                ∑ s ∈ src.1.2.support, src.1.2 s * polyLo (W t s) = srcAL src * t + srcBL src) := by
          intro src t
          have hhi : (∑ s ∈ src.1.2.support, src.1.2 s * polyHi (W t s)) =
              srcAH src * t +
                ∑ s ∈ src.1.2.support.filter (fun s ↦ s ∈ Cl), src.1.2 s * bH s := by
            rw [← Finset.sum_subset (Finset.filter_subset (fun s ↦ s ∈ Cl) src.1.2.support)]
            · dsimp only [srcAH, aH, bH]
              rw [Finset.sum_mul, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun s hs ↦ ?_
              have hs' := Finset.mem_filter.mp hs
              have hsAff : isAffCl s :=
                ⟨hs'.2, hno_sup src.1.1.1 src.1.1.2 src.1.2 (hsrc_act src) s hs'.1 hs'.2⟩
              rw [(haffP s hsAff t).2.1, Nat.mul_add, Nat.mul_assoc]
            · intro s hs hnot
              have hs_notC : s ∉ C := fun hsC ↦ hsrc_notC src s hsC hs
              have hs_notCl : s ∉ Cl := fun hCl ↦ hnot (Finset.mem_filter.mpr ⟨hs, hCl⟩)
              rcases hsupp_part src.1.1.1 src.1.1.2 src.1.2 (hsrc_act src) s hs with
                hC | hAff | ⟨hs0, hspos⟩
              · exact absurd hC hs_notC
              · exact absurd hAff.1 hs_notCl
              · dsimp only [W, J, P]
                rw [(hprog_props m₀ R hR t).2.2 s hs0 hspos, polyHi_one, mul_zero]
          have hlo : (∑ s ∈ src.1.2.support, src.1.2 s * polyLo (W t s)) =
              srcAL src * t +
                ∑ s ∈ src.1.2.support.filter (fun s ↦ s ∈ Cl), src.1.2 s * bL s := by
            rw [← Finset.sum_subset (Finset.filter_subset (fun s ↦ s ∈ Cl) src.1.2.support)]
            · dsimp only [srcAL, aL, bL]
              rw [Finset.sum_mul, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun s hs ↦ ?_
              have hs' := Finset.mem_filter.mp hs
              have hsAff : isAffCl s :=
                ⟨hs'.2, hno_sup src.1.1.1 src.1.1.2 src.1.2 (hsrc_act src) s hs'.1 hs'.2⟩
              rw [(haffP s hsAff t).2.2, Nat.mul_add, Nat.mul_assoc]
            · intro s hs hnot
              have hs_notC : s ∉ C := fun hsC ↦ hsrc_notC src s hsC hs
              have hs_notCl : s ∉ Cl := fun hCl ↦ hnot (Finset.mem_filter.mpr ⟨hs, hCl⟩)
              rcases hsupp_part src.1.1.1 src.1.1.2 src.1.2 (hsrc_act src) s hs with
                hC | hAff | ⟨hs0, hspos⟩
              · exact absurd hC hs_notC
              · exact absurd hAff.1 hs_notCl
              · dsimp only [W, J, P]
                rw [(hprog_props m₀ R hR t).2.2 s hs0 hspos, polyLo_one, mul_zero]
          constructor
          · rw [hhi]; dsimp only [srcBH]; omega
          · rw [hlo]; dsimp only [srcBL]; omega
        have hwalk_eq : ∀ t : ℕ,
            (∀ q : {q // q ∈ C},
              maxWalk Adj W_max init_max (eV (Sum.inl q)) t = polyHi (W t q.1) ∧
              minWalk Adj hOut W_min init_min (eV (Sum.inl q)) t = polyLo (W t q.1)) ∧
            (∀ src : SrcIdx,
              maxWalk Adj W_max init_max (eV (Sum.inr src)) t = srcAH src * t + srcBH src ∧
              minWalk Adj hOut W_min init_min (eV (Sum.inr src)) t =
                srcAL src * t + srcBL src) := by
          intro t
          induction t with
          | zero =>
            refine ⟨fun q ↦ ⟨?_, ?_⟩, fun src ↦ ⟨?_, ?_⟩⟩
            · rw [maxWalk_zero]; simp [init_max, initMaxV]
            · rw [minWalk_zero]; simp [init_min, initMinV]
            · rw [maxWalk_zero]; simp [init_max, initMaxV]
            · rw [minWalk_zero]; simp [init_min, initMinV]
          | succ t iht =>
            have hsrc_step : ∀ src : SrcIdx,
                maxWalk Adj W_max init_max (eV (Sum.inr src)) (t + 1) =
                  srcAH src * (t + 1) + srcBH src ∧
                minWalk Adj hOut W_min init_min (eV (Sum.inr src)) (t + 1) =
                  srcAL src * (t + 1) + srcBL src := by
              intro src
              have hadj_iff : ∀ v : Fin N_V, Adj (eV (Sum.inr src)) v ↔ v = eV (Sum.inr src) := by
                intro v
                dsimp only [Adj]; rw [Equiv.symm_apply_apply]
                cases hv : eV.symm v with
                | inl _ =>
                  simp only [AdjV, false_iff]
                  intro heq; subst heq; simp at hv
                | inr src' =>
                  simp only [AdjV]
                  constructor
                  · intro h; subst h; exact eV.symm_apply_eq.mp hv
                  · intro h; subst h; simp only [Equiv.symm_apply_apply] at hv
                    exact Sum.inr.inj hv
              have hself : Adj (eV (Sum.inr src)) (eV (Sum.inr src)) := (hadj_iff _).mpr rfl
              constructor
              · apply le_antisymm
                · refine maxWalk_succ_le fun v hv ↦ ?_
                  rw [(hadj_iff v).mp hv]
                  dsimp only [W_max]; rw [Equiv.symm_apply_apply]
                  change srcAH src + maxWalk Adj W_max init_max (eV (Sum.inr src)) t ≤ _
                  rw [(iht.2 src).1, Nat.mul_add, mul_one]; omega
                · have hle := le_maxWalk_succ (W := W_max) (init := init_max) hself t
                  have hW0 : W_max (eV (Sum.inr src)) (eV (Sum.inr src)) = srcAH src := by
                    dsimp only [W_max]; rw [Equiv.symm_apply_apply]
                  rw [hW0, (iht.2 src).1] at hle
                  rw [Nat.mul_add, mul_one]; omega
              · apply le_antisymm
                · have hle := minWalk_succ_le (hOut := hOut) (W := W_min) (init := init_min)
                    hself t
                  have hW0 : W_min (eV (Sum.inr src)) (eV (Sum.inr src)) = srcAL src := by
                    dsimp only [W_min]; rw [Equiv.symm_apply_apply]
                  rw [hW0, (iht.2 src).2] at hle
                  rw [Nat.mul_add, mul_one]; omega
                · refine le_minWalk_succ fun v hv ↦ ?_
                  rw [(hadj_iff v).mp hv]
                  dsimp only [W_min]; rw [Equiv.symm_apply_apply]
                  change _ ≤ srcAL src + minWalk Adj hOut W_min init_min (eV (Sum.inr src)) t
                  rw [(iht.2 src).2, Nat.mul_add, mul_one]; omega
            refine ⟨fun q ↦ ⟨?_, ?_⟩, hsrc_step⟩
            · -- `maxWalk` at `Sum.inl q`:
              rw [hW_hi_step q.1 (hC_sub_Zpos q.2) t]
              apply le_antisymm
              · refine maxWalk_succ_le fun v hv ↦ ?_
                have hadj : AdjV (Sum.inl q) (eV.symm v) := by simpa [Adj] using hv
                cases hv_eq : eV.symm v with
                | inl r =>
                  rw [hv_eq] at hadj
                  have hv_is : v = eV (Sum.inl r) := eV.symm_apply_eq.mp hv_eq
                  subst hv_is
                  dsimp only [W_max]; rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
                  change (type1Set q r).sup (fun μ ↦ wHi1 q.1 μ) +
                      maxWalk Adj W_max init_max (eV (Sum.inl r)) t ≤ _
                  rw [(iht.1 r).1]
                  rcases Finset.exists_mem_eq_sup (type1Set q r) hadj (fun μ ↦ wHi1 q.1 μ) with
                    ⟨μ, hμ, hsup⟩
                  rw [hsup, ← (htype1_eval q r μ hμ t).1]
                  exact Finset.le_sup
                    (f := fun μ ↦ polyHi ((H q.1).coeff μ) + ∑ s ∈ μ.support, μ s * polyHi (W t s))
                    (Finset.mem_filter.mp hμ).1
                | inr src =>
                  rw [hv_eq] at hadj
                  have hv_is : v = eV (Sum.inr src) := eV.symm_apply_eq.mp hv_eq
                  subst hv_is
                  dsimp only [W_max]; rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
                  change 0 + maxWalk Adj W_max init_max (eV (Sum.inr src)) t ≤ _
                  rw [zero_add, (iht.2 src).1, ← (htype2_eval src t).1]
                  have hq_eq : src.1.1 = q := hadj
                  rw [hq_eq]
                  exact Finset.le_sup
                    (f := fun μ ↦ polyHi ((H q.1).coeff μ) + ∑ s ∈ μ.support, μ s * polyHi (W t s))
                    (hq_eq ▸ hsrc_act src)
              · refine Finset.sup_le fun μ hμ ↦ ?_
                by_cases hex : ∃ r ∈ C, r ∈ μ.support
                · rcases hex with ⟨r, hrC, hrμ⟩
                  let r' : {x // x ∈ C} := ⟨r, hrC⟩
                  have hμ_t1 : μ ∈ type1Set q r' := Finset.mem_filter.mpr ⟨hμ, hrμ⟩
                  rw [(htype1_eval q r' μ hμ_t1 t).1, ← (iht.1 r').1]
                  have hle1 : wHi1 q.1 μ ≤ W_max (eV (Sum.inl q)) (eV (Sum.inl r')) := by
                    dsimp only [W_max]; rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
                    exact Finset.le_sup (f := fun μ ↦ wHi1 q.1 μ) hμ_t1
                  have hadj : Adj (eV (Sum.inl q)) (eV (Sum.inl r')) := by
                    dsimp only [Adj]; rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
                    exact ⟨μ, hμ_t1⟩
                  exact le_trans (Nat.add_le_add_right hle1 _) (le_maxWalk_succ hadj t)
                · push Not at hex
                  let src : SrcIdx := mkSrc q μ hμ hex
                  rw [(htype2_eval src t).1, ← (iht.2 src).1]
                  have hadj : Adj (eV (Sum.inl q)) (eV (Sum.inr src)) := by
                    dsimp only [Adj]; rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
                  have h0 : W_max (eV (Sum.inl q)) (eV (Sum.inr src)) = 0 := by
                    dsimp only [W_max]; rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
                  rw [← zero_add (maxWalk Adj W_max init_max (eV (Sum.inr src)) t), ← h0]
                  exact le_maxWalk_succ hadj t
            · -- `minWalk` at `Sum.inl q`:
              rw [hW_lo_step q.1 (hC_sub_Zpos q.2) t]
              apply le_antisymm
              · refine Finset.le_inf' (hact_ne q.1 (hC_sub_Zpos q.2)) _ fun μ hμ ↦ ?_
                by_cases hex : ∃ r ∈ C, r ∈ μ.support
                · rcases hex with ⟨r, hrC, hrμ⟩
                  let r' : {x // x ∈ C} := ⟨r, hrC⟩
                  have hμ_t1 : μ ∈ type1Set q r' := Finset.mem_filter.mpr ⟨hμ, hrμ⟩
                  rw [(htype1_eval q r' μ hμ_t1 t).2, ← (iht.1 r').2]
                  have hne_t1 : (type1Set q r').Nonempty := ⟨μ, hμ_t1⟩
                  have hle1 : W_min (eV (Sum.inl q)) (eV (Sum.inl r')) ≤ wLo1 q.1 μ := by
                    dsimp only [W_min]; rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
                    dsimp only [WMinV]; simp only [hne_t1, ↓reduceDIte]
                    exact Finset.inf'_le (f := fun μ ↦ wLo1 q.1 μ) hμ_t1
                  have hadj : Adj (eV (Sum.inl q)) (eV (Sum.inl r')) := by
                    dsimp only [Adj]; rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
                    exact hne_t1
                  exact le_trans (minWalk_succ_le hadj t) (Nat.add_le_add_right hle1 _)
                · push Not at hex
                  let src : SrcIdx := mkSrc q μ hμ hex
                  rw [(htype2_eval src t).2, ← (iht.2 src).2]
                  have hadj : Adj (eV (Sum.inl q)) (eV (Sum.inr src)) := by
                    dsimp only [Adj]; rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
                  have h0 : W_min (eV (Sum.inl q)) (eV (Sum.inr src)) = 0 := by
                    dsimp only [W_min]; rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
                  rw [← zero_add (minWalk Adj hOut W_min init_min (eV (Sum.inr src)) t), ← h0]
                  exact minWalk_succ_le hadj t
              · refine le_minWalk_succ fun v hv ↦ ?_
                have hadj : AdjV (Sum.inl q) (eV.symm v) := by simpa [Adj] using hv
                cases hv_eq : eV.symm v with
                | inl r =>
                  rw [hv_eq] at hadj
                  have hv_is : v = eV (Sum.inl r) := eV.symm_apply_eq.mp hv_eq
                  subst hv_is
                  have hne_t1 : (type1Set q r).Nonempty := hadj
                  dsimp only [W_min]; rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
                  dsimp only [WMinV]; simp only [hne_t1, ↓reduceDIte]
                  rw [(iht.1 r).2]
                  rcases Finset.exists_mem_eq_inf' hne_t1 (fun μ ↦ wLo1 q.1 μ) with ⟨μ, hμ, hinf⟩
                  rw [hinf, ← (htype1_eval q r μ hμ t).2]
                  exact Finset.inf'_le
                    (f := fun μ ↦ polyLo ((H q.1).coeff μ) + ∑ s ∈ μ.support, μ s * polyLo (W t s))
                    (Finset.mem_filter.mp hμ).1
                | inr src =>
                  rw [hv_eq] at hadj
                  have hv_is : v = eV (Sum.inr src) := eV.symm_apply_eq.mp hv_eq
                  subst hv_is
                  dsimp only [W_min]; rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
                  change _ ≤ 0 + minWalk Adj hOut W_min init_min (eV (Sum.inr src)) t
                  rw [zero_add, (iht.2 src).2, ← (htype2_eval src t).2]
                  have hq_eq : src.1.1 = q := hadj
                  rw [hq_eq]
                  exact Finset.inf'_le
                    (f := fun μ ↦ polyLo ((H q.1).coeff μ) + ∑ s ∈ μ.support, μ s * polyLo (W t s))
                    (hq_eq ▸ hsrc_act src)
        -- Apply `maxWalk_and_minWalk_eventually_quasilinear` on `Adj, W_max, W_min`.
        rcases maxWalk_and_minWalk_eventually_quasilinear Adj hOut W_max W_min init_max init_min
          with ⟨T₀, hQL⟩
        let K_fac : ℕ := N_V.factorial
        have hK_pos : 1 ≤ K_fac := Nat.factorial_pos N_V
        let m₁ : ℕ := m₀ + T₀ * R
        let R₁ : ℕ := R * K_fac
        have hR₁_pos : 1 ≤ R₁ := Nat.mul_pos hR hK_pos
        have hidx_sub : ∀ m : ℕ,
            j₀ + m₁ * P₁ + m * (R₁ * P₁) = J + (T₀ + 0 + m * K_fac) * P := by
          intro m
          dsimp only [m₁, R₁, J, P]
          ring
        have hClC_closed' : ∀ u ∈ Cl ∪ C, ∀ v,
            DepRel (iterPoly F (R₁ * P₁)) Z₀ Zpos u v → v ∈ Cl ∪ C := by
          intro u hu v huv
          have hiter_eq : iterPoly F (R₁ * P₁) = iterPoly H K_fac := by
            funext r
            dsimp only [R₁, H, P]
            rw [show R * K_fac * P₁ = R * P₁ * K_fac by ring]
            exact iterPoly_mul F (R * P₁) K_fac r
          rw [hiter_eq] at huv
          have hreach := depRel_iterPoly_subset H (W 0) Z₀ Zpos (hprog_props m₀ R hR 0).1
            (hprog_props m₀ R hR 0).2.1 hpres K_fac huv
          clear huv
          induction hreach with
          | refl => exact hu
          | tail _ hstep ih' => exact hClC_closed _ ih' _ hstep
        have hClC_done' : ∀ r ∈ Cl ∪ C,
            IsSuperlinearSeq (fun m ↦ iterPolyVec F w₀ (j₀ + m₁ * P₁ + m * (R₁ * P₁)) r) ∨
            IsAffineSeq (fun m ↦ iterPolyVec F w₀ (j₀ + m₁ * P₁ + m * (R₁ * P₁)) r) := by
          intro r hr
          rcases Finset.mem_union.mp hr with hrCl | hrC
          · rcases hCl_done r hrCl with hSup | hAff
            · left
              rw [isSuperlinearSeq_iff]
              intro K_target
              rcases (isSuperlinearSeq_iff _).mp hSup K_target with ⟨T₁, hT₁⟩
              refine ⟨T₁, fun m hm ↦ ?_⟩
              rw [hidx_sub m]
              have hge : T₁ ≤ T₀ + 0 + m * K_fac := by
                have hm_le : m ≤ m * K_fac := Nat.le_mul_of_pos_right m hK_pos
                omega
              have hboth := hT₁ (T₀ + 0 + m * K_fac) hge
              refine ⟨hboth.1, ?_⟩
              have hle : K_target * m ≤ K_target * (T₀ + 0 + m * K_fac) :=
                Nat.mul_le_mul_left K_target (by
                  have : m ≤ m * K_fac := Nat.le_mul_of_pos_right m hK_pos; omega)
              exact lt_of_le_of_lt hle hboth.2
            · right
              rw [isAffineSeq_iff]
              rcases (isAffineSeq_iff _).mp hAff with ⟨a, b, c', d', hfit⟩
              refine ⟨a * K_fac, a * T₀ + b, c' * K_fac, c' * T₀ + d', fun m ↦ ?_⟩
              rw [hidx_sub m]
              have hboth := hfit (T₀ + 0 + m * K_fac)
              refine ⟨hboth.1, ?_, ?_⟩
              · rw [hboth.2.1]; ring
              · rw [hboth.2.2]; ring
          · right
            rw [isAffineSeq_iff]
            rcases hQL (eV (Sum.inl ⟨r, hrC⟩)) ⟨0, hK_pos⟩ with ⟨aMax, bMax, aMin, bMin, hfit⟩
            refine ⟨aMax, bMax, aMin, bMin, fun m ↦ ?_⟩
            rw [hidx_sub m]
            have hne := ((hprog_props m₁ R₁ hR₁_pos m).2.1 r).mp (hC_sub_Zpos hrC) |>.1
            rw [hidx_sub m] at hne
            have hweq := (hwalk_eq (T₀ + 0 + m * K_fac)).1 ⟨r, hrC⟩
            have hqlm := hfit m
            exact ⟨hne, hweq.1.symm.trans hqlm.1, hweq.2.symm.trans hqlm.2⟩
        exact ih (Zpos \ (Cl ∪ C)).card hrem_lt m₁ R₁ (Cl ∪ C) hR₁_pos hClC_sub rfl
          hClC_closed' hClC_done'

end Papers.arxiv_2608_24262

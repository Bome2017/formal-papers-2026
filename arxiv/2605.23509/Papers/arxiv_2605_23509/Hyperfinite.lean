module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akash Kumar, Abhiruk Lahiri, C. Seshadhri,
   "Reducing the Randomness in Partition Oracles for Bounded Degree Minor-Free Graphs",
   arXiv:2605.23509, https://arxiv.org/abs/2605.23509. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor
public import Papers.arxiv_2605_23509.BalancedSeparator
public import Papers.arxiv_2605_23509.TruncatedDiffusion
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hyperfinite Partitions, Return Mass, and Huber–Bregman Energy Drop

This module gives a self-contained, unconditional proof (under standard Lean axioms, with zero
external `megatheorem`s) of Theorem `thm:enough_h_t` of Kumar, Lahiri, and Seshadhri
(`arXiv:2605.23509`, originally Kumar–Seshadhri–Stolman, FOCS 2021):

1. **Hyperfinite Partition** (`hyperfinite_partition_of_not_isMinor`): recursive application
   of our self-contained Plotkin–Rao–Smith balanced separator theorem
   (`exists_finset_isBalancedSep_of_not_isMinor`) produces a partition of any `K_r`-minor-free
   `d`-bounded-degree graph into parts of size `≤ s` with at most `1560 r² d n / s^{1/4}`
   crossing arcs.
2. **Confinement + Truncation Return Mass** (`sum_truncWalk_return_in_part_ge`): combines the PSD
   return lower bound `lazyWalk_return_ge`, escape loss across hyperfinite part boundaries, and
   `restrictedWalk_sub_truncWalk_l1_le` to show that
   `∑_{v ∈ F} ∑_{u ∈ F ∩ C(v)} p_{v,t}(u) ≥ (3/4) β |F|`.
3. **Huber–Bregman Potential & Cheeger Sweep Cut** (`huber_truncStep_drop`,
   `cheeger_sweep_cut_levelSet`): elementary Bregman monotonicity of the Huber potential under
   truncated lazy diffusion gives a `≤ 2 J` Dirichlet energy budget across `J` dyadic scales,
   and Abel summation + Cauchy–Schwarz extracts a low-conductance prefix `levelSet G d ρ L v t k'`
   containing every maximizer of the clipped vector.
4. **Main Isoperimetric Guarantee** (`theorem_isoperimetric_guarantee`): dyadic scale + bucket
   pigeonhole produces a power-of-two threshold `k = 2^q ≤ 1 / ρ` and dense `(v, t)` pairs where
   `levelSet G d ρ L v (t + 1) k'` has conductance `≤ φ` and dense intersection with `F`.
-/

namespace Papers.arxiv_2605_23509

open Finset SimpleGraph

public section

/-! ### 1. Hyperfinite Partition from Plotkin–Rao–Smith Separators -/

private noncomputable def qRoot (m : ℕ) : ℝ :=
  Real.sqrt (Real.sqrt (m : ℝ))

private theorem qRoot_nonneg (m : ℕ) : 0 ≤ qRoot m :=
  Real.sqrt_nonneg _

private theorem qRoot_pos {m : ℕ} (hm : 1 ≤ m) : 0 < qRoot m :=
  Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < m)))

private theorem qRoot_mono {a b : ℕ} (h : a ≤ b) : qRoot a ≤ qRoot b :=
  Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (by exact_mod_cast h))

private theorem qRoot_pow_four (m : ℕ) : (qRoot m) ^ 4 = (m : ℝ) := by
  unfold qRoot
  have h1 : Real.sqrt (Real.sqrt (m : ℝ)) ^ 2 = Real.sqrt (m : ℝ) :=
    Real.sq_sqrt (Real.sqrt_nonneg _)
  calc
    (Real.sqrt (Real.sqrt (m : ℝ))) ^ 4 = ((Real.sqrt (Real.sqrt (m : ℝ))) ^ 2) ^ 2 := by ring
    _ = (Real.sqrt (m : ℝ)) ^ 2 := by rw [h1]
    _ = (m : ℝ) := Real.sq_sqrt (by positivity)

private theorem qRoot_cube_eq_div {m : ℕ} (hm : 1 ≤ m) :
    Real.sqrt (m : ℝ) * qRoot m = (m : ℝ) / qRoot m := by
  have hpos : 0 < qRoot m := qRoot_pos hm
  rw [eq_div_iff (ne_of_gt hpos)]
  have h1 : qRoot m * qRoot m = Real.sqrt (m : ℝ) := Real.mul_self_sqrt (Real.sqrt_nonneg _)
  have h2 : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) := Real.mul_self_sqrt (by positivity)
  calc
    Real.sqrt (m : ℝ) * qRoot m * qRoot m = Real.sqrt (m : ℝ) * (qRoot m * qRoot m) := by ring
    _ = Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) := by rw [h1]
    _ = (m : ℝ) := h2

private noncomputable def astPot (r s m : ℕ) : ℝ :=
  if m ≤ s then 0
  else 780 * (r : ℝ) ^ 2 * (m : ℝ) / qRoot s - 715 * (r : ℝ) ^ 2 * ((m : ℝ) / qRoot m)

private theorem astPot_le_linear (r : ℕ) {s : ℕ} (_hs : 1 ≤ s) (m : ℕ) :
    astPot r s m ≤ 780 * (r : ℝ) ^ 2 * (m : ℝ) / qRoot s := by
  unfold astPot
  split_ifs
  · have : 0 ≤ qRoot s := qRoot_nonneg s; positivity
  · have : 0 ≤ 715 * (r : ℝ) ^ 2 * ((m : ℝ) / qRoot m) := by
      have := qRoot_nonneg m; positivity
    linarith

private theorem astPot_step (r : ℕ) {s m k : ℕ} (hs : 1 ≤ s) (hsm : s < m)
    (hkm : (k : ℝ) ≤ 2 * (m : ℝ) / 3) :
    astPot r s k ≤
      780 * (r : ℝ) ^ 2 * (k : ℝ) / qRoot s -
      780 * (r : ℝ) ^ 2 * (k : ℝ) / qRoot m := by
  have hs_pos : 0 < qRoot s := qRoot_pos hs
  have hm_pos : 0 < qRoot m := qRoot_pos (by omega)
  have hq_le : qRoot s ≤ qRoot m := qRoot_mono (le_of_lt hsm)
  have hr2_nn : (0 : ℝ) ≤ (r : ℝ) ^ 2 := by positivity
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := by positivity
  unfold astPot
  split_ifs with hks
  · have hdiv : 780 / qRoot m ≤ 780 / qRoot s :=
      div_le_div_of_nonneg_left (by norm_num) hs_pos hq_le
    have hmul := mul_le_mul_of_nonneg_left hdiv (mul_nonneg hr2_nn hk_nn)
    have h1 : 780 * (r : ℝ) ^ 2 * (k : ℝ) / qRoot s =
        ((r : ℝ) ^ 2 * (k : ℝ)) * (780 / qRoot s) := by ring
    have h2 : 780 * (r : ℝ) ^ 2 * (k : ℝ) / qRoot m =
        ((r : ℝ) ^ 2 * (k : ℝ)) * (780 / qRoot m) := by ring
    linarith
  · push Not at hks
    have hk_pos : 0 < qRoot k := qRoot_pos (by omega)
    have hq_ratio : qRoot k ≤ (11 / 12 : ℝ) * qRoot m := by
      have h4 : (qRoot k) ^ 4 ≤ ((11 / 12 : ℝ) * qRoot m) ^ 4 := by
        rw [qRoot_pow_four, mul_pow, qRoot_pow_four]
        have hconst : (2 / 3 : ℝ) ≤ (11 / 12 : ℝ) ^ 4 := by norm_num
        nlinarith
      have h2 : (qRoot k) ^ 2 ≤ ((11 / 12 : ℝ) * qRoot m) ^ 2 := by
        have hsq : ((qRoot k) ^ 2) ^ 2 ≤ (((11 / 12 : ℝ) * qRoot m) ^ 2) ^ 2 := by linarith
        exact le_of_sq_le_sq hsq (by positivity)
      exact le_of_sq_le_sq h2 (by positivity)
    have hinv : 780 / qRoot m ≤ 715 / qRoot k := by
      rw [div_le_div_iff₀ hm_pos hk_pos]
      linarith
    have hmul := mul_le_mul_of_nonneg_left hinv (mul_nonneg hr2_nn hk_nn)
    have h1 : 780 * (r : ℝ) ^ 2 * (k : ℝ) / qRoot m =
        ((r : ℝ) ^ 2 * (k : ℝ)) * (780 / qRoot m) := by ring
    have h2 : 715 * (r : ℝ) ^ 2 * ((k : ℝ) / qRoot k) =
        ((r : ℝ) ^ 2 * (k : ℝ)) * (715 / qRoot k) := by ring
    linarith

private theorem exists_separator_small_components {n r s : ℕ} (hs : 1 ≤ s)
    (G : SimpleGraph (Fin n)) (hfree : ¬ SimpleGraph.IsMinor (completeGraph (Fin r)) G) :
    ∀ (N_bound : ℕ) (U : Finset (Fin n)), #U ≤ N_bound →
      ∃ R : Finset (Fin n), R ⊆ U ∧ (#R : ℝ) ≤ astPot r s (#U) ∧
        ∀ C : (G.induce ((U \ R : Finset (Fin n)) : Set (Fin n))).ConnectedComponent,
          Nat.card C.supp ≤ s := by
  classical
  intro N_bound
  induction N_bound with
  | zero =>
      intro U hU
      have hU0 : U = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hU)
      subst hU0
      refine ⟨∅, Subset.rfl, by simp [astPot], fun C => ?_⟩
      exfalso
      obtain ⟨⟨v, hv⟩, _⟩ := C.nonempty_supp
      simp at hv
  | succ N_bound ih =>
      intro U hU
      by_cases hsmall : #U ≤ s
      · refine ⟨∅, empty_subset U, by simp [astPot, hsmall], fun C => ?_⟩
        have hsub : Nat.card C.supp ≤ Fintype.card ((U \ ∅ : Finset (Fin n)) : Set (Fin n)) := by
          rw [← Nat.card_eq_fintype_card]
          exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
        have hcard : Fintype.card ((U \ ∅ : Finset (Fin n)) : Set (Fin n)) = #U := by simp
        omega
      · push Not at hsmall
        let H : SimpleGraph U := G.induce (U : Set (Fin n))
        have hfreeH : ¬ SimpleGraph.IsMinor (completeGraph (Fin r)) H := fun h =>
          hfree (h.trans (SimpleGraph.IsMinor.of_injective_of_adj
            Subtype.val_injective (fun _ _ hadj => hadj)))
        obtain ⟨Ssub, hbal, hScard⟩ := exists_finset_isBalancedSep_of_not_isMinor H r hfreeH
        let S : Finset (Fin n) := Ssub.image Subtype.val
        have hSsubU : S ⊆ U := by
          intro v hv; rcases mem_image.mp hv with ⟨x, _, rfl⟩; exact x.2
        have hScard_eq : #S = #Ssub :=
          Finset.card_image_of_injective Ssub Subtype.val_injective
        let Comp := (H.induce (Ssub : Set U)ᶜ).ConnectedComponent
        have hfinComp : Fintype Comp := Fintype.ofFinite Comp
        let compSet : Comp → Finset (Fin n) := fun C =>
          (U \ S).filter fun v =>
            ∃ (hvU : v ∈ U) (hvS : (⟨v, hvU⟩ : U) ∈ (Ssub : Set U)ᶜ),
              (H.induce (Ssub : Set U)ᶜ).connectedComponentMk ⟨⟨v, hvU⟩, hvS⟩ = C
        have hcomp_card : ∀ C : Comp, (#(compSet C) : ℝ) ≤ 2 * (#U : ℝ) / 3 := by
          intro C
          have hnc := hbal C
          have hcard_U : Fintype.card U = #U := Fintype.card_coe U
          rw [hcard_U] at hnc
          have hbij : #(compSet C) = Nat.card C.supp := by
            have e : compSet C ≃ C.supp :=
              { toFun := fun x =>
                  have hx := (mem_filter.mp x.2).2
                  ⟨⟨⟨x.1, hx.choose⟩, hx.choose_spec.choose⟩, hx.choose_spec.choose_spec⟩
                invFun := fun y =>
                  ⟨y.1.1.1, mem_filter.mpr ⟨mem_sdiff.mpr ⟨y.1.1.2, fun hmem => by
                    rcases mem_image.mp hmem with ⟨z, hzS, hzv⟩
                    have hzeq : z = y.1.1 := Subtype.ext hzv
                    exact y.1.2 (hzeq ▸ hzS)⟩, y.1.1.2, y.1.2, y.2⟩⟩
                left_inv := fun _ => Subtype.ext rfl
                right_inv := fun _ => Subtype.ext (Subtype.ext (Subtype.ext rfl)) }
            rw [← Fintype.card_coe, Fintype.card_congr e, Nat.card_eq_fintype_card]
          rw [hbij]
          exact hnc
        have hcomp_lt : ∀ C : Comp, #(compSet C) ≤ N_bound := by
          intro C
          have hle := hcomp_card C
          have hm2 : (2 : ℝ) ≤ (#U : ℝ) := by exact_mod_cast (by omega : 2 ≤ #U)
          have hstrict : (#(compSet C) : ℝ) < (#U : ℝ) := by linarith
          have hnat : #(compSet C) < #U := by exact_mod_cast hstrict
          omega
        have hrec : ∀ C : Comp, ∃ R_C : Finset (Fin n),
            R_C ⊆ compSet C ∧ (#R_C : ℝ) ≤ astPot r s (#(compSet C)) ∧
            ∀ K : (G.induce ((compSet C \ R_C : Finset (Fin n)) : Set (Fin n))).ConnectedComponent,
              Nat.card K.supp ≤ s :=
          fun C => ih (compSet C) (hcomp_lt C)
        let R_of : Comp → Finset (Fin n) := fun C => (hrec C).choose
        have hR_sub : ∀ C, R_of C ⊆ compSet C := fun C => (hrec C).choose_spec.1
        have hR_card : ∀ C, (#(R_of C) : ℝ) ≤ astPot r s (#(compSet C)) :=
          fun C => (hrec C).choose_spec.2.1
        have hR_comp : ∀ C (K :
            (G.induce ((compSet C \ R_of C : Finset (Fin n)) : Set (Fin n))).ConnectedComponent),
            Nat.card K.supp ≤ s := fun C => (hrec C).choose_spec.2.2
        let R : Finset (Fin n) := S ∪ univ.biUnion R_of
        have hRU : R ⊆ U := by
          intro v hv
          rcases mem_union.mp hv with h1 | h2
          · exact hSsubU h1
          · rcases mem_biUnion.mp h2 with ⟨C, _, hC⟩
            exact (mem_sdiff.mp (mem_filter.mp (hR_sub C hC)).1).1
        have hdisj : Set.PairwiseDisjoint (univ : Finset Comp) compSet := by
          intro C₁ _ C₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro v hv₁ hv₂
          rcases (mem_filter.mp hv₁).2 with ⟨hvU₁, hvS₁, hmk₁⟩
          rcases (mem_filter.mp hv₂).2 with ⟨hvU₂, hvS₂, hmk₂⟩
          exact hne (hmk₁.symm.trans hmk₂)
        have hsum_comp : ∑ C : Comp, #(compSet C) = #(U \ S) := by
          rw [← Finset.card_biUnion hdisj]
          congr 1
          ext v
          simp only [mem_biUnion, mem_univ, true_and, compSet, mem_filter, mem_sdiff]
          constructor
          · rintro ⟨_, h, _⟩; exact h
          · intro hv
            have hvS : (⟨v, hv.1⟩ : U) ∈ (Ssub : Set U)ᶜ := by
              intro hmem
              exact hv.2 (mem_image.mpr ⟨⟨v, hv.1⟩, hmem, rfl⟩)
            exact ⟨_, hv, hv.1, hvS, rfl⟩
        have hsum_le_U : (∑ C : Comp, (#(compSet C) : ℝ)) ≤ (#U : ℝ) := by
          have h1 : #(U \ S) ≤ #U := Finset.card_le_card sdiff_subset
          have h2 : ∑ C : Comp, #(compSet C) ≤ #U := hsum_comp ▸ h1
          exact_mod_cast h2
        have hR_bound : (#R : ℝ) ≤ astPot r s (#U) := by
          have hcard_R_nat : #R ≤ #S + ∑ C : Comp, #(R_of C) :=
            (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _)
          have hcard_R : (#R : ℝ) ≤ (#S : ℝ) + ∑ C : Comp, (#(R_of C) : ℝ) := by
            exact_mod_cast hcard_R_nat
          have hS_le : (#S : ℝ) ≤ 65 * (r : ℝ) ^ 2 * ((#U : ℝ) / qRoot (#U)) := by
            rw [hScard_eq]
            have h1 : (#Ssub : ℝ) ≤ 65 * (r : ℝ) ^ 2 * Real.sqrt (#U : ℝ) * qRoot (#U) := by
              simpa [Fintype.card_coe, qRoot] using hScard
            have h2 := qRoot_cube_eq_div (by omega : 1 ≤ #U)
            calc
              (#Ssub : ℝ) ≤ 65 * (r : ℝ) ^ 2 * (Real.sqrt (#U : ℝ) * qRoot (#U)) := by linarith
              _ = 65 * (r : ℝ) ^ 2 * ((#U : ℝ) / qRoot (#U)) := by rw [h2]
          have hsum_pot : ∑ C : Comp, (#(R_of C) : ℝ) ≤
              (780 * (r : ℝ) ^ 2 / qRoot s - 780 * (r : ℝ) ^ 2 / qRoot (#U)) *
                (∑ C : Comp, (#(compSet C) : ℝ)) := by
            calc
              ∑ C : Comp, (#(R_of C) : ℝ)
                  ≤ ∑ C : Comp, astPot r s (#(compSet C)) :=
                    Finset.sum_le_sum fun C _ => hR_card C
              _ ≤ ∑ C : Comp, (780 * (r : ℝ) ^ 2 * (#(compSet C) : ℝ) / qRoot s -
                    780 * (r : ℝ) ^ 2 * (#(compSet C) : ℝ) / qRoot (#U)) :=
                    Finset.sum_le_sum fun C _ => astPot_step r hs hsmall (hcomp_card C)
              _ = (780 * (r : ℝ) ^ 2 / qRoot s - 780 * (r : ℝ) ^ 2 / qRoot (#U)) *
                    (∑ C : Comp, (#(compSet C) : ℝ)) := by
                    rw [Finset.mul_sum]
                    apply Finset.sum_congr rfl; intro C _; ring
          have hcoeff_nn : 0 ≤ 780 * (r : ℝ) ^ 2 / qRoot s - 780 * (r : ℝ) ^ 2 / qRoot (#U) := by
            have hs_pos : 0 < qRoot s := qRoot_pos hs
            have hle := qRoot_mono (le_of_lt hsmall)
            have h1 : 780 / qRoot (#U) ≤ 780 / qRoot s :=
              div_le_div_of_nonneg_left (by norm_num) hs_pos hle
            have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (r : ℝ) ^ 2)
            have ha : 780 * (r : ℝ) ^ 2 / qRoot s = (r : ℝ) ^ 2 * (780 / qRoot s) := by ring
            have hb : 780 * (r : ℝ) ^ 2 / qRoot (#U) = (r : ℝ) ^ 2 * (780 / qRoot (#U)) := by ring
            linarith
          have hsum_le_rhs := mul_le_mul_of_nonneg_left hsum_le_U hcoeff_nn
          have hnotle : ¬ (#U ≤ s) := by omega
          unfold astPot
          simp only [hnotle, ↓reduceIte]
          have hsimp : (780 * (r : ℝ) ^ 2 / qRoot s - 780 * (r : ℝ) ^ 2 / qRoot (#U)) * (#U : ℝ) =
              780 * (r : ℝ) ^ 2 * (#U : ℝ) / qRoot s -
                780 * (r : ℝ) ^ 2 * ((#U : ℝ) / qRoot (#U)) := by ring
          linarith
        -- Connected components of `G.induce (U \ R)` stay inside a single `compSet C \ R_of C`
        refine ⟨R, hRU, hR_bound, fun K => ?_⟩
        obtain ⟨⟨v₀, hv₀⟩, hv₀K⟩ := K.nonempty_supp
        have hv₀_mem : v₀ ∈ U \ R := by simpa using hv₀
        have hv₀U : v₀ ∈ U := (mem_sdiff.mp hv₀_mem).1
        have hv₀NotR : v₀ ∉ R := (mem_sdiff.mp hv₀_mem).2
        have hv₀NotS : v₀ ∉ S := fun h => hv₀NotR (mem_union_left _ h)
        have hv₀Ssub : (⟨v₀, hv₀U⟩ : U) ∈ (Ssub : Set U)ᶜ := by
          intro hmem; exact hv₀NotS (mem_image.mpr ⟨⟨v₀, hv₀U⟩, hmem, rfl⟩)
        let C₀ : Comp := (H.induce (Ssub : Set U)ᶜ).connectedComponentMk ⟨⟨v₀, hv₀U⟩, hv₀Ssub⟩
        have hlift_walk : ∀ (x y : ((U \ R : Finset (Fin n)) : Set (Fin n))),
            (G.induce ((U \ R : Finset (Fin n)) : Set (Fin n))).Reachable x y →
            ∀ (hxC : x.1 ∈ compSet C₀ \ R_of C₀),
              ∃ (hyC : y.1 ∈ compSet C₀ \ R_of C₀),
                (G.induce ((compSet C₀ \ R_of C₀ : Finset (Fin n)) : Set (Fin n))).Reachable
                  ⟨x.1, hxC⟩ ⟨y.1, hyC⟩ := by
          intro x y hreach
          obtain ⟨p⟩ := hreach
          induction p with
          | nil =>
              intro hxC
              exact ⟨hxC, SimpleGraph.Reachable.refl _⟩
          | @cons a b c hab p ihp =>
              intro haC
              have hb_mem : b.1 ∈ U \ R := b.2
              have hbU : b.1 ∈ U := (mem_sdiff.mp hb_mem).1
              have hbNotR : b.1 ∉ R := (mem_sdiff.mp hb_mem).2
              have hbNotS : b.1 ∉ S := fun h => hbNotR (mem_union_left _ h)
              have hbSsub : (⟨b.1, hbU⟩ : U) ∈ (Ssub : Set U)ᶜ := by
                intro hmem; exact hbNotS (mem_image.mpr ⟨⟨b.1, hbU⟩, hmem, rfl⟩)
              have ha_in_comp := (mem_sdiff.mp haC).1
              rcases (mem_filter.mp ha_in_comp).2 with ⟨haU, haSsub, hamk⟩
              have hadj_H : (H.induce (Ssub : Set U)ᶜ).Adj
                  ⟨⟨a.1, haU⟩, haSsub⟩ ⟨⟨b.1, hbU⟩, hbSsub⟩ := hab
              have hbmk : (H.induce (Ssub : Set U)ᶜ).connectedComponentMk
                  ⟨⟨b.1, hbU⟩, hbSsub⟩ = C₀ := by
                rw [← hamk]
                exact (SimpleGraph.ConnectedComponent.eq.mpr hadj_H.reachable).symm
              have hbC : b.1 ∈ compSet C₀ \ R_of C₀ := by
                rw [mem_sdiff]
                refine ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨hbU, hbNotS⟩, hbU, hbSsub, hbmk⟩, ?_⟩
                intro hmem
                exact hbNotR (mem_union_right _ (mem_biUnion.mpr ⟨C₀, mem_univ C₀, hmem⟩))
              obtain ⟨hcC, hbc⟩ := ihp hbC
              exact ⟨hcC, SimpleGraph.Reachable.trans
                (SimpleGraph.Adj.reachable (show (G.induce _).Adj ⟨a.1, haC⟩ ⟨b.1, hbC⟩ from hab))
                hbc⟩
        have hv₀C : v₀ ∈ compSet C₀ \ R_of C₀ := by
          rw [mem_sdiff]
          refine ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨hv₀U, hv₀NotS⟩, hv₀U, hv₀Ssub, rfl⟩, ?_⟩
          intro hmem
          exact hv₀NotR (mem_union_right _ (mem_biUnion.mpr ⟨C₀, mem_univ C₀, hmem⟩))
        let K₀ :
            (G.induce ((compSet C₀ \ R_of C₀ : Finset (Fin n)) : Set (Fin n))).ConnectedComponent :=
          (G.induce ((compSet C₀ \ R_of C₀ : Finset (Fin n)) : Set (Fin n))).connectedComponentMk
            ⟨v₀, hv₀C⟩
        let emb : K.supp → K₀.supp := fun x =>
          let hreach : (G.induce _).Reachable ⟨v₀, hv₀⟩ x.1 :=
            SimpleGraph.ConnectedComponent.eq.mp (hv₀K.trans x.2.symm)
          let h := hlift_walk ⟨v₀, hv₀⟩ x.1 hreach hv₀C
          ⟨⟨x.1.1, h.1⟩, (SimpleGraph.ConnectedComponent.eq.mpr h.2).symm⟩
        have hemb_inj : Function.Injective emb := by
          intro x y hxy
          apply Subtype.ext
          apply Subtype.ext
          exact congrArg (fun z : K₀.supp => z.1.1) hxy
        exact (Nat.card_le_card_of_injective emb hemb_inj).trans (hR_comp C₀ K₀)

/-- **Hyperfinite Partition**: every `K_r`-minor-free `d`-bounded-degree graph `G` on `Fin n`
admits a partition `part : Fin n → Finset (Fin n)` into equivalence classes of size `≤ s` whose
total crossing-arc count is at most `1560 r² d n / s^{1/4}`. -/
theorem hyperfinite_partition_of_not_isMinor {n d r s : ℕ} (hs : 1 ≤ s)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ v : Fin n, G.degree v ≤ d)
    (hfree : ¬ SimpleGraph.IsMinor (completeGraph (Fin r)) G) :
    ∃ part : Fin n → Finset (Fin n),
      (∀ v, v ∈ part v) ∧
      (∀ u v, u ∈ part v → part u = part v) ∧
      (∀ v, #(part v) ≤ s) ∧
      (∑ u : Fin n, (#((G.neighborFinset u).filter fun w => w ∉ part u) : ℝ)) ≤
        1560 * (r : ℝ) ^ 2 * (d : ℝ) * (n : ℝ) / Real.sqrt (Real.sqrt (s : ℝ)) := by
  classical
  obtain ⟨R, _, hRcard, hRcomp⟩ :=
    exists_separator_small_components hs G hfree n univ (by simp)
  let Urem : Finset (Fin n) := univ \ R
  let part : Fin n → Finset (Fin n) := fun v =>
    if hv : v ∈ R then {v}
    else
      have hv' : v ∈ Urem := mem_sdiff.mpr ⟨mem_univ v, hv⟩
      univ.filter fun u =>
        ∃ hu : u ∈ Urem, (G.induce (Urem : Set (Fin n))).Reachable ⟨u, hu⟩ ⟨v, hv'⟩
  refine ⟨part, ?_, ?_, ?_, ?_⟩
  · intro v
    simp only [part]
    split_ifs with hv
    · exact mem_singleton_self v
    · exact mem_filter.mpr
        ⟨mem_univ v, mem_sdiff.mpr ⟨mem_univ v, hv⟩, SimpleGraph.Reachable.refl _⟩
  · intro u v huv
    simp only [part] at huv ⊢
    by_cases hv : v ∈ R
    · simp only [hv, ↓reduceDIte, mem_singleton] at huv
      subst huv
      simp [hv]
    · simp only [hv, ↓reduceDIte, mem_filter, mem_univ, true_and] at huv
      rcases huv with ⟨huU, hreach⟩
      have huNotR : u ∉ R := (mem_sdiff.mp huU).2
      simp only [huNotR, hv, ↓reduceDIte]
      ext w
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨hwU, hwu⟩; exact ⟨hwU, hwu.trans hreach⟩
      · rintro ⟨hwU, hwv⟩; exact ⟨hwU, hwv.trans hreach.symm⟩
  · intro v
    simp only [part]
    by_cases hv : v ∈ R
    · simp only [hv, ↓reduceDIte, Finset.card_singleton]; exact hs
    · simp only [hv, ↓reduceDIte]
      have hv' : v ∈ Urem := mem_sdiff.mpr ⟨mem_univ v, hv⟩
      let C := (G.induce (Urem : Set (Fin n))).connectedComponentMk ⟨v, hv'⟩
      have hcard_eq : #(univ.filter fun u =>
          ∃ hu : u ∈ Urem, (G.induce (Urem : Set (Fin n))).Reachable ⟨u, hu⟩ ⟨v, hv'⟩) =
          Nat.card C.supp := by
        let Sfin := univ.filter fun u =>
          ∃ hu : u ∈ Urem, (G.induce (Urem : Set (Fin n))).Reachable ⟨u, hu⟩ ⟨v, hv'⟩
        have hbij : Sfin ≃ C.supp :=
          { toFun := fun x =>
              have hx := (mem_filter.mp x.2).2
              ⟨⟨x.1, hx.choose⟩, SimpleGraph.ConnectedComponent.eq.mpr hx.choose_spec⟩
            invFun := fun y =>
              ⟨y.1.1, mem_filter.mpr ⟨mem_univ _, y.1.2,
                SimpleGraph.ConnectedComponent.eq.mp y.2⟩⟩
            left_inv := fun _ => Subtype.ext rfl
            right_inv := fun _ => Subtype.ext (Subtype.ext rfl) }
        rw [← Fintype.card_coe, Fintype.card_congr hbij, Nat.card_eq_fintype_card]
      rw [hcard_eq]
      exact hRcomp C
  · -- Every crossing arc `(u, w)` has `u ∈ R ∨ w ∈ R`
    let crossArcs : Finset (Fin n × Fin n) :=
      univ.filter fun p => G.Adj p.1 p.2 ∧ p.2 ∉ part p.1
    have hsum_eq :
        ∑ u : Fin n, #((G.neighborFinset u).filter fun w => w ∉ part u) = #crossArcs := by
      have hbij : crossArcs = univ.biUnion fun u =>
          ((G.neighborFinset u).filter fun w => w ∉ part u).image fun w => (u, w) := by
        ext ⟨u, w⟩
        simp only [crossArcs, mem_filter, mem_univ, true_and, mem_biUnion, mem_image,
          SimpleGraph.mem_neighborFinset, Prod.mk.injEq]
        constructor
        · rintro ⟨hadj, hnot⟩; exact ⟨u, w, ⟨hadj, hnot⟩, rfl, rfl⟩
        · rintro ⟨_, _, ⟨hadj, hnot⟩, rfl, rfl⟩; exact ⟨hadj, hnot⟩
      rw [hbij, Finset.card_biUnion]
      · apply Finset.sum_congr rfl
        intro u _
        rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2)]
      · intro u₁ _ u₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        rintro ⟨a, b⟩ h₁ h₂
        rcases mem_image.mp h₁ with ⟨_, _, heq₁⟩
        rcases mem_image.mp h₂ with ⟨_, _, heq₂⟩
        exact hne ((Prod.mk.inj heq₁).1.trans (Prod.mk.inj heq₂).1.symm)
    have hsub : crossArcs ⊆
        (R.biUnion fun u => (G.neighborFinset u).image fun w => (u, w)) ∪
        (R.biUnion fun w => (G.neighborFinset w).image fun u => (u, w)) := by
      rintro ⟨u, w⟩ hp
      simp only [crossArcs, mem_filter, mem_univ, true_and] at hp
      obtain ⟨hadj, hnot⟩ := hp
      by_cases huR : u ∈ R
      · exact mem_union_left _ (mem_biUnion.mpr ⟨u, huR,
          mem_image.mpr ⟨w, (SimpleGraph.mem_neighborFinset G u w).mpr hadj, rfl⟩⟩)
      · by_cases hwR : w ∈ R
        · exact mem_union_right _ (mem_biUnion.mpr ⟨w, hwR,
            mem_image.mpr ⟨u, (SimpleGraph.mem_neighborFinset G w u).mpr hadj.symm, rfl⟩⟩)
        · exfalso
          apply hnot
          simp only [part, huR, ↓reduceDIte, mem_filter, mem_univ, true_and]
          have hwU : w ∈ Urem := mem_sdiff.mpr ⟨mem_univ w, hwR⟩
          have huU : u ∈ Urem := mem_sdiff.mpr ⟨mem_univ u, huR⟩
          exact ⟨hwU,
            SimpleGraph.Adj.reachable (show (G.induce _).Adj ⟨w, hwU⟩ ⟨u, huU⟩ from hadj.symm)⟩
    have hcard_le_nat : #crossArcs ≤ 2 * #R * d := by
      have h1 : #(R.biUnion fun u => (G.neighborFinset u).image fun w => (u, w)) ≤ #R * d := by
        calc
          #(R.biUnion fun u => (G.neighborFinset u).image fun w => (u, w))
              ≤ ∑ u ∈ R, #((G.neighborFinset u).image fun w => (u, w)) := Finset.card_biUnion_le
          _ ≤ ∑ u ∈ R, #(G.neighborFinset u) := Finset.sum_le_sum fun _ _ => Finset.card_image_le
          _ = ∑ u ∈ R, G.degree u := by simp [SimpleGraph.card_neighborFinset_eq_degree]
          _ ≤ ∑ _u ∈ R, d := Finset.sum_le_sum fun u _ => hdeg u
          _ = #R * d := by simp
      have h2 : #(R.biUnion fun w => (G.neighborFinset w).image fun u => (u, w)) ≤ #R * d := by
        calc
          #(R.biUnion fun w => (G.neighborFinset w).image fun u => (u, w))
              ≤ ∑ w ∈ R, #((G.neighborFinset w).image fun u => (u, w)) := Finset.card_biUnion_le
          _ ≤ ∑ w ∈ R, #(G.neighborFinset w) := Finset.sum_le_sum fun _ _ => Finset.card_image_le
          _ = ∑ w ∈ R, G.degree w := by simp [SimpleGraph.card_neighborFinset_eq_degree]
          _ ≤ ∑ _w ∈ R, d := Finset.sum_le_sum fun w _ => hdeg w
          _ = #R * d := by simp
      have h3 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h4 : 2 * #R * d = #R * d + #R * d := by ring
      omega
    have hR_le : (#R : ℝ) ≤ 780 * (r : ℝ) ^ 2 * (n : ℝ) / qRoot s := by
      have hUcard : #(univ : Finset (Fin n)) = n := by simp
      rw [hUcard] at hRcard
      exact hRcard.trans (astPot_le_linear r hs n)
    have hsum_cast : (∑ u : Fin n, (#((G.neighborFinset u).filter fun w => w ∉ part u) : ℝ)) =
        (#crossArcs : ℝ) := by exact_mod_cast hsum_eq
    rw [hsum_cast]
    have hle_real : (#crossArcs : ℝ) ≤ 2 * (#R : ℝ) * (d : ℝ) := by exact_mod_cast hcard_le_nat
    change (#crossArcs : ℝ) ≤ 1560 * (r : ℝ) ^ 2 * (d : ℝ) * (n : ℝ) / qRoot s
    calc
      (#crossArcs : ℝ) ≤ 2 * (#R : ℝ) * (d : ℝ) := hle_real
      _ ≤ 2 * (780 * (r : ℝ) ^ 2 * (n : ℝ) / qRoot s) * (d : ℝ) := by
            have h0 : 0 ≤ (2 : ℝ) * (d : ℝ) := by positivity
            nlinarith
      _ = 1560 * (r : ℝ) ^ 2 * (d : ℝ) * (n : ℝ) / qRoot s := by ring

/-! ### 2. Confinement Loss and Truncated Return Mass Inside Partition Parts -/

private theorem restrictedWalk_nonneg {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d) (S : Finset (Fin n)) :
    ∀ (t : ℕ) {x : Fin n → ℝ}, (∀ u, 0 ≤ x u) → ∀ v, 0 ≤ restrictedWalk G d S t x v
  | 0, _, hx, v => by rw [restrictedWalk_zero]; split_ifs <;> [exact hx v; exact le_rfl]
  | t + 1, x, hx, v => by
      rw [restrictedWalk_succ]
      split_ifs
      · exact Finset.sum_nonneg fun u _ =>
          mul_nonneg (lazyWalkMatrix_nonneg G hd hdeg v u)
            (restrictedWalk_nonneg G hd hdeg S t hx u)
      · exact le_rfl

private theorem restrictedWalk_le_lazyWalk {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d) (S : Finset (Fin n)) :
    ∀ (t : ℕ) {x : Fin n → ℝ}, (∀ u, 0 ≤ x u) → ∀ v,
      restrictedWalk G d S t x v ≤ lazyWalk G d t x v
  | 0, x, hx, v => by
      rw [restrictedWalk_zero, lazyWalk_zero]
      split_ifs
      · exact le_rfl
      · exact hx v
  | t + 1, x, hx, v => by
      rw [lazyWalk_succ, restrictedWalk_succ]
      split_ifs
      · rw [lazyStep_apply]
        calc
          ∑ u ∈ S, lazyWalkMatrix G d v u * restrictedWalk G d S t x u
              ≤ ∑ u ∈ S, lazyWalkMatrix G d v u * lazyWalk G d t x u :=
                Finset.sum_le_sum fun u _ =>
                  mul_le_mul_of_nonneg_left (restrictedWalk_le_lazyWalk G hd hdeg S t hx u)
                    (lazyWalkMatrix_nonneg G hd hdeg v u)
          _ ≤ ∑ u : Fin n, lazyWalkMatrix G d v u * lazyWalk G d t x u :=
                Finset.sum_le_univ_sum_of_nonneg fun u =>
                  mul_nonneg (lazyWalkMatrix_nonneg G hd hdeg v u)
                    (lazyWalk_nonneg G hd hdeg t hx u)
      · exact lazyStep_nonneg G hd hdeg (lazyWalk_nonneg G hd hdeg t hx) v

private theorem restrictedWalk_zero_of_not_mem {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) (S : Finset (Fin n)) :
    ∀ (t : ℕ) (x : Fin n → ℝ) {v : Fin n}, v ∉ S → restrictedWalk G d S t x v = 0
  | 0, _, _, hv => by rw [restrictedWalk_zero]; simp [hv]
  | _ + 1, _, _, hv => by rw [restrictedWalk_succ]; simp [hv]

private theorem sum_lazyWalkMatrix_sub_part {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {d : ℕ} (hd : 1 ≤ d) (C : Finset (Fin n)) {w : Fin n} (hw : w ∈ C) :
    1 - ∑ u ∈ C, lazyWalkMatrix G d u w =
      (#((G.neighborFinset w).filter fun a => a ∉ C) : ℝ) / (2 * (d : ℝ)) := by
  rw [← sum_lazyWalkMatrix_left G hd w]
  have hsplit : ∑ u : Fin n, lazyWalkMatrix G d u w =
      (∑ u ∈ C, lazyWalkMatrix G d u w) + ∑ u ∈ univ \ C, lazyWalkMatrix G d u w := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff)]
    congr 1; ext u; simp
  rw [hsplit, add_sub_cancel_left]
  have hval : ∀ u ∈ univ \ C, lazyWalkMatrix G d u w =
      if u ∈ (G.neighborFinset w).filter (fun a => a ∉ C) then (1 : ℝ) / (2 * (d : ℝ)) else 0 := by
    intro u hu
    have huC : u ∉ C := (mem_sdiff.mp hu).2
    have hne : u ≠ w := fun h => huC (h ▸ hw)
    by_cases hadj : G.Adj w u
    · have hmem : u ∈ (G.neighborFinset w).filter (fun a => a ∉ C) :=
        mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset G w u).mpr hadj, huC⟩
      simp only [hmem, ↓reduceIte, lazyWalkMatrix_of_adj G d hadj.symm]
    · have hnot : u ∉ (G.neighborFinset w).filter (fun a => a ∉ C) := by
        simp [SimpleGraph.mem_neighborFinset, hadj]
      have hadj' : ¬ G.Adj u w := fun h => hadj h.symm
      simp only [hnot, ↓reduceIte, lazyWalkMatrix_of_not_adj_ne G d hadj' hne]
  rw [Finset.sum_congr rfl hval, Finset.sum_ite_mem]
  have hinter : (univ \ C) ∩ ((G.neighborFinset w).filter fun a => a ∉ C) =
      (G.neighborFinset w).filter fun a => a ∉ C := by
    ext a; simp only [mem_inter, mem_sdiff, mem_univ, true_and, mem_filter]; tauto
  rw [hinter, Finset.sum_const, nsmul_eq_mul]
  ring

private theorem sum_confinement_loss_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d)
    (part : Fin n → Finset (Fin n))
    (hself : ∀ v, v ∈ part v) (hequiv : ∀ u v, u ∈ part v → part u = part v) :
    ∀ t : ℕ,
      ∑ v : Fin n, (1 - ∑ u : Fin n, restrictedWalk G d (part v) t (indicatorVec v) u) ≤
        (t : ℝ) * ∑ w : Fin n,
          (#((G.neighborFinset w).filter fun a => a ∉ part w) : ℝ) / (2 * (d : ℝ)) := by
  intro t
  induction t with
  | zero =>
      have h0 : ∀ v : Fin n,
          ∑ u : Fin n, restrictedWalk G d (part v) 0 (indicatorVec v) u = 1 := by
        intro v
        have hpt : ∀ u : Fin n,
            restrictedWalk G d (part v) 0 (indicatorVec v) u = indicatorVec v u := by
          intro u
          rw [restrictedWalk_zero, indicatorVec_apply]
          by_cases huv : u = v
          · subst huv; simp [hself u]
          · simp [huv]
        rw [Finset.sum_congr rfl fun u _ => hpt u, sum_indicatorVec]
      simp [h0]
  | succ t ih =>
      have hstep_loss : ∀ v : Fin n,
          (∑ u : Fin n, restrictedWalk G d (part v) t (indicatorVec v) u) -
          (∑ u : Fin n, restrictedWalk G d (part v) (t + 1) (indicatorVec v) u) =
            ∑ w ∈ part v,
              ((#((G.neighborFinset w).filter fun a => a ∉ part v) : ℝ) / (2 * (d : ℝ))) *
                restrictedWalk G d (part v) t (indicatorVec v) w := by
        intro v
        let C := part v
        let q := restrictedWalk G d C t (indicatorVec v)
        have hq_supp : ∑ u : Fin n, q u = ∑ w ∈ C, q w := by
          symm
          apply Finset.sum_subset (subset_univ C)
          intro u _ huC
          exact restrictedWalk_zero_of_not_mem G d C t (indicatorVec v) huC
        have hq_next : ∑ u : Fin n, restrictedWalk G d C (t + 1) (indicatorVec v) u =
            ∑ w ∈ C, (∑ u ∈ C, lazyWalkMatrix G d u w) * q w := by
          calc
            ∑ u : Fin n, restrictedWalk G d C (t + 1) (indicatorVec v) u
                = ∑ u ∈ C, ∑ w ∈ C, lazyWalkMatrix G d u w * q w := by
                  simp_rw [restrictedWalk_succ]
                  rw [Finset.sum_ite_mem, Finset.univ_inter]
            _ = ∑ w ∈ C, ∑ u ∈ C, lazyWalkMatrix G d u w * q w := Finset.sum_comm
            _ = ∑ w ∈ C, (∑ u ∈ C, lazyWalkMatrix G d u w) * q w := by
                  apply Finset.sum_congr rfl; intro w _; rw [← Finset.sum_mul]
        rw [hq_supp, hq_next, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro w hw
        have hdiff : q w - (∑ u ∈ C, lazyWalkMatrix G d u w) * q w =
            (1 - ∑ u ∈ C, lazyWalkMatrix G d u w) * q w := by ring
        rw [hdiff, sum_lazyWalkMatrix_sub_part G hd C hw]
      have htot_step :
          ∑ v : Fin n,
            ((∑ u : Fin n, restrictedWalk G d (part v) t (indicatorVec v) u) -
              (∑ u : Fin n, restrictedWalk G d (part v) (t + 1) (indicatorVec v) u)) ≤
          ∑ w : Fin n,
            (#((G.neighborFinset w).filter fun a => a ∉ part w) : ℝ) / (2 * (d : ℝ)) := by
        rw [Finset.sum_congr rfl fun v _ => hstep_loss v]
        have hrewrite :
            ∑ v : Fin n, ∑ w ∈ part v,
              ((#((G.neighborFinset w).filter fun a => a ∉ part v) : ℝ) / (2 * (d : ℝ))) *
                restrictedWalk G d (part v) t (indicatorVec v) w =
            ∑ w : Fin n,
              ((#((G.neighborFinset w).filter fun a => a ∉ part w) : ℝ) / (2 * (d : ℝ))) *
                ∑ v ∈ part w, restrictedWalk G d (part w) t (indicatorVec v) w := by
          have h1 : ∀ v : Fin n,
              ∑ w ∈ part v,
                ((#((G.neighborFinset w).filter fun a => a ∉ part v) : ℝ) / (2 * (d : ℝ))) *
                  restrictedWalk G d (part v) t (indicatorVec v) w =
              ∑ w : Fin n,
                if w ∈ part v then
                  ((#((G.neighborFinset w).filter fun a => a ∉ part w) : ℝ) / (2 * (d : ℝ))) *
                    restrictedWalk G d (part w) t (indicatorVec v) w
                else 0 := by
            intro v
            rw [Finset.sum_ite_mem, Finset.univ_inter]
            apply Finset.sum_congr rfl
            intro w hw
            rw [hequiv w v hw]
          rw [Finset.sum_congr rfl fun v _ => h1 v, Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro w _
          have hsym_mem : ∀ v : Fin n, (w ∈ part v) ↔ (v ∈ part w) := fun v =>
            ⟨fun h => (hequiv w v h) ▸ hself v, fun h => (hequiv v w h) ▸ hself w⟩
          simp_rw [hsym_mem, Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
        rw [hrewrite]
        apply Finset.sum_le_sum
        intro w _
        have hcol_le : ∑ v ∈ part w, restrictedWalk G d (part w) t (indicatorVec v) w ≤ 1 := by
          calc
            ∑ v ∈ part w, restrictedWalk G d (part w) t (indicatorVec v) w
                = ∑ v ∈ part w, restrictedWalk G d (part w) t (indicatorVec w) v :=
                  Finset.sum_congr rfl fun v _ => restrictedWalk_indicator_symm G d (part w) t v w
            _ ≤ ∑ v ∈ part w, lazyWalk G d t (indicatorVec w) v :=
                  Finset.sum_le_sum fun v _ =>
                    restrictedWalk_le_lazyWalk G hd hdeg (part w) t (indicatorVec_nonneg w) v
            _ ≤ ∑ v : Fin n, lazyWalk G d t (indicatorVec w) v :=
                  Finset.sum_le_univ_sum_of_nonneg fun v =>
                    lazyWalk_nonneg G hd hdeg t (indicatorVec_nonneg w) v
            _ = 1 := by rw [sum_lazyWalk G hd t, sum_indicatorVec]
        have hcoeff : 0 ≤ (#((G.neighborFinset w).filter fun a => a ∉ part w) : ℝ) /
            (2 * (d : ℝ)) := by positivity
        nlinarith
      have hdecomp :
          ∑ v : Fin n, (1 - ∑ u : Fin n, restrictedWalk G d (part v) (t + 1) (indicatorVec v) u) =
          ∑ v : Fin n, (1 - ∑ u : Fin n, restrictedWalk G d (part v) t (indicatorVec v) u) +
          ∑ v : Fin n,
            ((∑ u : Fin n, restrictedWalk G d (part v) t (indicatorVec v) u) -
              (∑ u : Fin n, restrictedWalk G d (part v) (t + 1) (indicatorVec v) u)) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro v _; ring
      rw [hdecomp]
      push_cast
      linarith

/-- Truncated return mass inside hyperfinite parts: under `β * n ≤ #F`,
`780 * r² * ℓ / s^{1/4} ≤ β² / 8`, and `ℓ * s * ρ ≤ β / 8`, every timestep `t ≤ ℓ` retains at
least `(3 / 4) * β * #F` truncated mass inside `F ∩ part v`. -/
theorem sum_truncWalk_return_in_part_ge {n d r s ℓ : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) (_hs : 1 ≤ s)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d)
    (part : Fin n → Finset (Fin n))
    (hself : ∀ v, v ∈ part v) (hequiv : ∀ u v, u ∈ part v → part u = part v)
    (hsize : ∀ v, #(part v) ≤ s)
    (hcross : (∑ u : Fin n, (#((G.neighborFinset u).filter fun w => w ∉ part u) : ℝ)) ≤
      1560 * (r : ℝ) ^ 2 * (d : ℝ) * (n : ℝ) / Real.sqrt (Real.sqrt (s : ℝ)))
    {β ρ : ℝ} (hβ : 0 < β) (hρ : 0 ≤ ρ)
    (F : Finset (Fin n)) (hF : β * (n : ℝ) ≤ (#F : ℝ))
    (hconf : 780 * (r : ℝ) ^ 2 * (ℓ : ℝ) / Real.sqrt (Real.sqrt (s : ℝ)) ≤ β ^ 2 / 8)
    (htrunc : (ℓ : ℝ) * (s : ℝ) * ρ ≤ β / 8)
    {t : ℕ} (ht : t ≤ ℓ) :
    (3 / 4 : ℝ) * β * (#F : ℝ) ≤
      ∑ v ∈ F, ∑ u ∈ F.filter (fun u => u ∈ part v), truncWalk G d ρ t (indicatorVec v) u := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hret_full := lazyWalk_return_ge hn G hd hdeg F t
  have hret_beta : β * (#F : ℝ) ≤
      ∑ v ∈ F, ∑ u ∈ F, lazyWalk G d t (indicatorVec v) u := by
    have h1 : β * (#F : ℝ) * (n : ℝ) ≤ (#F : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_right hF (by positivity : (0 : ℝ) ≤ (#F : ℝ))
      linarith
    have h2 : β * (#F : ℝ) ≤ (#F : ℝ) ^ 2 / (n : ℝ) := (le_div_iff₀ hn_pos).mpr h1
    exact h2.trans hret_full
  have hpt_bound : ∀ v ∈ F,
      ∑ u ∈ F, lazyWalk G d t (indicatorVec v) u ≤
        (∑ u ∈ F.filter (fun u => u ∈ part v), truncWalk G d ρ t (indicatorVec v) u) +
        (1 - ∑ u : Fin n, restrictedWalk G d (part v) t (indicatorVec v) u) +
        (t : ℝ) * (#(part v) : ℝ) * ρ := by
    intro v _
    have h1 : ∑ u ∈ F, lazyWalk G d t (indicatorVec v) u =
        (∑ u ∈ F, restrictedWalk G d (part v) t (indicatorVec v) u) +
        ∑ u ∈ F, (lazyWalk G d t (indicatorVec v) u -
          restrictedWalk G d (part v) t (indicatorVec v) u) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro u _; ring
    have h2 : ∑ u ∈ F, (lazyWalk G d t (indicatorVec v) u -
        restrictedWalk G d (part v) t (indicatorVec v) u) ≤
        1 - ∑ u : Fin n, restrictedWalk G d (part v) t (indicatorVec v) u := by
      calc
        ∑ u ∈ F, (lazyWalk G d t (indicatorVec v) u -
            restrictedWalk G d (part v) t (indicatorVec v) u)
            ≤ ∑ u : Fin n, (lazyWalk G d t (indicatorVec v) u -
                restrictedWalk G d (part v) t (indicatorVec v) u) :=
              Finset.sum_le_univ_sum_of_nonneg fun u =>
                sub_nonneg.mpr (restrictedWalk_le_lazyWalk G hd hdeg (part v) t
                  (indicatorVec_nonneg v) u)
        _ = (∑ u : Fin n, lazyWalk G d t (indicatorVec v) u) -
              ∑ u : Fin n, restrictedWalk G d (part v) t (indicatorVec v) u :=
              Finset.sum_sub_distrib _ _
        _ = 1 - ∑ u : Fin n, restrictedWalk G d (part v) t (indicatorVec v) u := by
              rw [sum_lazyWalk G hd t, sum_indicatorVec]
    have h3 : ∑ u ∈ F, restrictedWalk G d (part v) t (indicatorVec v) u =
        ∑ u ∈ F.filter (fun u => u ∈ part v), restrictedWalk G d (part v) t (indicatorVec v) u := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ F)
      intro u huF huNot
      have huNotP : u ∉ part v := fun hp => huNot (mem_filter.mpr ⟨huF, hp⟩)
      exact restrictedWalk_zero_of_not_mem G d (part v) t (indicatorVec v) huNotP
    have h4 : ∑ u ∈ F.filter (fun u => u ∈ part v),
          restrictedWalk G d (part v) t (indicatorVec v) u ≤
        (∑ u ∈ F.filter (fun u => u ∈ part v), truncWalk G d ρ t (indicatorVec v) u) +
        (t : ℝ) * (#(part v) : ℝ) * ρ := by
      have herr := restrictedWalk_sub_truncWalk_l1_le G hd hdeg (part v) hρ
        (indicatorVec_nonneg v) t
      have hdiff : ∑ u ∈ F.filter (fun u => u ∈ part v),
            (restrictedWalk G d (part v) t (indicatorVec v) u -
              truncWalk G d ρ t (indicatorVec v) u) ≤
          (t : ℝ) * (#(part v) : ℝ) * ρ := by
        calc
          ∑ u ∈ F.filter (fun u => u ∈ part v),
              (restrictedWalk G d (part v) t (indicatorVec v) u -
                truncWalk G d ρ t (indicatorVec v) u)
              ≤ ∑ u ∈ F.filter (fun u => u ∈ part v),
                  max (restrictedWalk G d (part v) t (indicatorVec v) u -
                    truncWalk G d ρ t (indicatorVec v) u) 0 :=
                Finset.sum_le_sum fun _ _ => le_max_left _ _
          _ ≤ ∑ u : Fin n, max (restrictedWalk G d (part v) t (indicatorVec v) u -
                  truncWalk G d ρ t (indicatorVec v) u) 0 :=
                Finset.sum_le_univ_sum_of_nonneg fun _ => le_max_right _ _
          _ ≤ (t : ℝ) * (#(part v) : ℝ) * ρ := herr
      rw [Finset.sum_sub_distrib] at hdiff
      linarith
    linarith
  have hsum_main := Finset.sum_le_sum hpt_bound
  simp only [Finset.sum_add_distrib] at hsum_main
  have hconf_sum : ∑ v ∈ F, (1 - ∑ u : Fin n, restrictedWalk G d (part v) t (indicatorVec v) u) ≤
      (β / 8) * (#F : ℝ) := by
    have hnn_term : ∀ v : Fin n,
        0 ≤ 1 - ∑ u : Fin n, restrictedWalk G d (part v) t (indicatorVec v) u := by
      intro v
      have hle : ∑ u : Fin n, restrictedWalk G d (part v) t (indicatorVec v) u ≤ 1 := by
        calc
          ∑ u : Fin n, restrictedWalk G d (part v) t (indicatorVec v) u
              ≤ ∑ u : Fin n, lazyWalk G d t (indicatorVec v) u :=
                Finset.sum_le_sum fun u _ =>
                  restrictedWalk_le_lazyWalk G hd hdeg (part v) t (indicatorVec_nonneg v) u
          _ = 1 := by rw [sum_lazyWalk G hd t, sum_indicatorVec]
      linarith
    have h1 := Finset.sum_le_univ_sum_of_nonneg (s := F) hnn_term
    have h2 := sum_confinement_loss_le G hd hdeg part hself hequiv t
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have h3 : ∑ w : Fin n,
        (#((G.neighborFinset w).filter fun a => a ∉ part w) : ℝ) / (2 * (d : ℝ)) ≤
        780 * (r : ℝ) ^ 2 * (n : ℝ) / Real.sqrt (Real.sqrt (s : ℝ)) := by
      rw [← Finset.sum_div]
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (d : ℝ))]
      calc
        ∑ w : Fin n, (#((G.neighborFinset w).filter fun a => a ∉ part w) : ℝ)
            ≤ 1560 * (r : ℝ) ^ 2 * (d : ℝ) * (n : ℝ) / Real.sqrt (Real.sqrt (s : ℝ)) := hcross
        _ = (780 * (r : ℝ) ^ 2 * (n : ℝ) / Real.sqrt (Real.sqrt (s : ℝ))) * (2 * (d : ℝ)) := by ring
    have ht_le : (t : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast ht
    have h4 : (t : ℝ) * (780 * (r : ℝ) ^ 2 * (n : ℝ) / Real.sqrt (Real.sqrt (s : ℝ))) ≤
        (780 * (r : ℝ) ^ 2 * (ℓ : ℝ) / Real.sqrt (Real.sqrt (s : ℝ))) * (n : ℝ) := by
      have hmul : (t : ℝ) * (780 * (r : ℝ) ^ 2 * (n : ℝ) / Real.sqrt (Real.sqrt (s : ℝ))) ≤
          (ℓ : ℝ) * (780 * (r : ℝ) ^ 2 * (n : ℝ) / Real.sqrt (Real.sqrt (s : ℝ))) :=
        mul_le_mul_of_nonneg_right ht_le (by positivity)
      have heq : (ℓ : ℝ) * (780 * (r : ℝ) ^ 2 * (n : ℝ) / Real.sqrt (Real.sqrt (s : ℝ))) =
          (780 * (r : ℝ) ^ 2 * (ℓ : ℝ) / Real.sqrt (Real.sqrt (s : ℝ))) * (n : ℝ) := by ring
      linarith
    have h5 : (780 * (r : ℝ) ^ 2 * (ℓ : ℝ) / Real.sqrt (Real.sqrt (s : ℝ))) * (n : ℝ) ≤
        (β / 8) * (#F : ℝ) := by
      have ha : (780 * (r : ℝ) ^ 2 * (ℓ : ℝ) / Real.sqrt (Real.sqrt (s : ℝ))) * (n : ℝ) ≤
          (β ^ 2 / 8) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right hconf (le_of_lt hn_pos)
      have hb : (β ^ 2 / 8) * (n : ℝ) = (β / 8) * (β * (n : ℝ)) := by ring
      have hc : (β / 8) * (β * (n : ℝ)) ≤ (β / 8) * (#F : ℝ) :=
        mul_le_mul_of_nonneg_left hF (by positivity)
      linarith
    have h23 : (t : ℝ) * ∑ w : Fin n,
        (#((G.neighborFinset w).filter fun a => a ∉ part w) : ℝ) / (2 * (d : ℝ)) ≤
        (t : ℝ) * (780 * (r : ℝ) ^ 2 * (n : ℝ) / Real.sqrt (Real.sqrt (s : ℝ))) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    linarith
  have htrunc_sum : ∑ v ∈ F, (t : ℝ) * (#(part v) : ℝ) * ρ ≤ (β / 8) * (#F : ℝ) := by
    have ht_le : (t : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast ht
    calc
      ∑ v ∈ F, (t : ℝ) * (#(part v) : ℝ) * ρ
          ≤ ∑ _v ∈ F, (ℓ : ℝ) * (s : ℝ) * ρ := by
            apply Finset.sum_le_sum
            intro v _
            have hsz : (#(part v) : ℝ) ≤ (s : ℝ) := by exact_mod_cast hsize v
            have h1 : (t : ℝ) * (#(part v) : ℝ) ≤ (ℓ : ℝ) * (s : ℝ) :=
              mul_le_mul ht_le hsz (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_right h1 hρ
      _ ≤ ∑ _v ∈ F, (β / 8) := Finset.sum_le_sum fun _ _ => htrunc
      _ = (β / 8) * (#F : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  linarith

/-! ### 3. Huber–Bregman Potential and Cheeger Sweep Cut -/

/-- Clipped ramp `z ↦ min (max (z - a) 0) (b - a)` with values in `[0, b - a]`. -/
@[expose] def clipFun (a b z : ℝ) : ℝ :=
  min (max (z - a) 0) (b - a)

/-- Piecewise-quadratic Huber potential whose derivative is `2 * clipFun a b z`. -/
noncomputable def huberFun (a b z : ℝ) : ℝ :=
  if z ≤ a then 0
  else if z ≤ b then (z - a) ^ 2
  else (b - a) ^ 2 + 2 * (b - a) * (z - b)

/-- Normalized Dirichlet energy `(1 / (4 d)) ∑_{u ~ w} (y u - y w)^2`. -/
@[expose] noncomputable def dirichletEnergy {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) (y : Fin n → ℝ) : ℝ :=
  ((1 : ℝ) / (4 * (d : ℝ))) *
    ∑ u : Fin n, ∑ w : Fin n, if G.Adj u w then (y u - y w) ^ 2 else 0

/-- `clipFun a b z` is nonnegative whenever `a ≤ b`. -/
theorem clipFun_nonneg {a b : ℝ} (hab : a ≤ b) (z : ℝ) : 0 ≤ clipFun a b z := by
  unfold clipFun; exact le_min (le_max_right _ _) (by linarith)

/-- `clipFun a b` is monotone in its argument. -/
theorem clipFun_mono {a b : ℝ} {z₁ z₂ : ℝ} (h : z₁ ≤ z₂) :
    clipFun a b z₁ ≤ clipFun a b z₂ := by
  unfold clipFun
  exact min_le_min_right _ (max_le_max_right _ (by linarith))

/-- `clipFun a b z` saturates at `b - a` when `b ≤ z`. -/
theorem clipFun_eq_sub_of_ge {a b z : ℝ} (hab : a ≤ b) (hz : b ≤ z) :
    clipFun a b z = b - a := by
  unfold clipFun
  rw [max_eq_left (by linarith), min_eq_right (by linarith)]

/-- `clipFun a b z` vanishes when `z ≤ a`. -/
theorem clipFun_eq_zero_of_le {a b z : ℝ} (hab : a ≤ b) (hz : z ≤ a) :
    clipFun a b z = 0 := by
  unfold clipFun
  rw [max_eq_right (by linarith), min_eq_left (by linarith)]

/-- `clipFun a b z` is bounded above by `b - a`. -/
theorem clipFun_le_sub (a b z : ℝ) : clipFun a b z ≤ b - a :=
  min_le_right _ _

/-- `dirichletEnergy` is always nonnegative. -/
theorem dirichletEnergy_nonneg {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) (y : Fin n → ℝ) : 0 ≤ dirichletEnergy G d y := by
  unfold dirichletEnergy
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)

/-- Clearing the `1 / (4 d)` normalization factor in `dirichletEnergy` for `d ≥ 1`. -/
theorem four_mul_dirichletEnergy_eq_sum {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {d : ℕ} (hd : 1 ≤ d) (y : Fin n → ℝ) :
    4 * (d : ℝ) * dirichletEnergy G d y =
      ∑ u : Fin n, ∑ w : Fin n, if G.Adj u w then (y u - y w) ^ 2 else 0 := by
  unfold dirichletEnergy
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  field_simp [ne_of_gt hd_pos]

private theorem huberFun_nonneg {a b : ℝ} (hab : a ≤ b) (z : ℝ) : 0 ≤ huberFun a b z := by
  unfold huberFun; split_ifs <;> nlinarith

private theorem huberFun_mono {a b : ℝ} (hab : a ≤ b) {z₁ z₂ : ℝ} (h : z₁ ≤ z₂) :
    huberFun a b z₁ ≤ huberFun a b z₂ := by
  unfold huberFun; split_ifs <;> nlinarith

private theorem huberFun_le_two_mul_b {a b z : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hz : 0 ≤ z) :
    huberFun a b z ≤ 2 * b * z := by
  unfold huberFun; split_ifs <;> nlinarith

/-- Elementary 3×3 Bregman inequality for `huberFun`:
`(clip a b x - clip a b z)² ≤ huber a b x - huber a b z - 2 * clip a b z * (x - z)`. -/
theorem huberFun_bregman {a b : ℝ} (hab : a ≤ b) (x z : ℝ) :
    (clipFun a b x - clipFun a b z) ^ 2 ≤
      huberFun a b x - huberFun a b z - 2 * clipFun a b z * (x - z) := by
  unfold huberFun clipFun
  simp only [min_def, max_def]
  split_ifs <;> nlinarith

/-- One-step Huber–Bregman drop under `truncStep`:
`∑ u, huber a b (p u) - ∑ u, huber a b (truncStep p u) ≥ dirichletEnergy (clip a b ∘ p)`. -/
theorem huber_truncStep_drop {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d)
    {ρ a b : ℝ} (hab : a ≤ b) {p : Fin n → ℝ} (hp : ∀ u, 0 ≤ p u) :
    dirichletEnergy G d (fun u => clipFun a b (p u)) ≤
      (∑ u : Fin n, huberFun a b (p u)) -
      (∑ u : Fin n, huberFun a b (truncStep G d ρ p u)) := by
  let q : Fin n → ℝ := lazyStep G d p
  let y : Fin n → ℝ := fun u => clipFun a b (p u)
  have htrunc_le : ∑ u : Fin n, huberFun a b (truncStep G d ρ p u) ≤
      ∑ u : Fin n, huberFun a b (q u) := by
    apply Finset.sum_le_sum
    intro u _
    exact huberFun_mono hab (truncStep_le_lazyStep G hd hdeg ρ hp u)
  have hpt : ∀ u : Fin n,
      ((1 : ℝ) / (4 * (d : ℝ))) * (∑ w : Fin n, if G.Adj u w then (y u - y w) ^ 2 else 0) ≤
        (∑ w : Fin n, lazyWalkMatrix G d u w * huberFun a b (p w)) - huberFun a b (q u) := by
    intro u
    let cu : ℝ := clipFun a b (q u)
    have hbreg : ∑ w : Fin n, lazyWalkMatrix G d u w * (y w - cu) ^ 2 ≤
        (∑ w : Fin n, lazyWalkMatrix G d u w * huberFun a b (p w)) - huberFun a b (q u) := by
      have h1 : ∑ w : Fin n, lazyWalkMatrix G d u w * (y w - cu) ^ 2 ≤
          ∑ w : Fin n, lazyWalkMatrix G d u w *
            (huberFun a b (p w) - huberFun a b (q u) - 2 * cu * (p w - q u)) :=
        Finset.sum_le_sum fun w _ =>
          mul_le_mul_of_nonneg_left (huberFun_bregman hab (p w) (q u))
            (lazyWalkMatrix_nonneg G hd hdeg u w)
      have hlin : ∑ w : Fin n, lazyWalkMatrix G d u w * (p w - q u) = 0 := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
          sum_lazyWalkMatrix_right G hd u, one_mul, ← lazyStep_apply G d p u]
        simp [q]
      have hexp : ∑ w : Fin n, lazyWalkMatrix G d u w *
            (huberFun a b (p w) - huberFun a b (q u) - 2 * cu * (p w - q u)) =
          (∑ w : Fin n, lazyWalkMatrix G d u w * huberFun a b (p w)) - huberFun a b (q u) := by
        have hrew : ∀ w : Fin n, lazyWalkMatrix G d u w *
              (huberFun a b (p w) - huberFun a b (q u) - 2 * cu * (p w - q u)) =
            lazyWalkMatrix G d u w * huberFun a b (p w) -
            lazyWalkMatrix G d u w * huberFun a b (q u) -
            (2 * cu) * (lazyWalkMatrix G d u w * (p w - q u)) := fun w => by ring
        rw [Finset.sum_congr rfl fun w _ => hrew w, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
          ← Finset.sum_mul, sum_lazyWalkMatrix_right G hd u, one_mul, ← Finset.mul_sum, hlin,
          mul_zero, sub_zero]
      linarith
    have hsplit : ∑ w : Fin n, lazyWalkMatrix G d u w * (y w - cu) ^ 2 =
        lazyWalkMatrix G d u u * (y u - cu) ^ 2 +
        ((1 : ℝ) / (2 * (d : ℝ))) * ∑ w : Fin n, if G.Adj u w then (y w - cu) ^ 2 else 0 := by
      have hterm : ∀ w : Fin n, lazyWalkMatrix G d u w * (y w - cu) ^ 2 =
          (if w = u then lazyWalkMatrix G d u u * (y u - cu) ^ 2 else 0) +
          ((1 : ℝ) / (2 * (d : ℝ))) * (if G.Adj u w then (y w - cu) ^ 2 else 0) := by
        intro w
        by_cases hadj : G.Adj u w
        · have hne : w ≠ u := hadj.ne.symm
          simp [lazyWalkMatrix_of_adj G d hadj, hadj, hne]
        · by_cases heq : u = w
          · subst heq; simp
          · have hne : w ≠ u := Ne.symm heq
            simp [lazyWalkMatrix_of_not_adj_ne G d hadj heq, hadj, hne]
      rw [Finset.sum_congr rfl fun w _ => hterm w, Finset.sum_add_distrib,
        Finset.sum_ite_eq' univ u, ← Finset.mul_sum]
      simp
    have hdiag_ge : ((1 : ℝ) / (2 * (d : ℝ))) *
          (∑ w : Fin n, if G.Adj u w then (y u - cu) ^ 2 else 0) ≤
        lazyWalkMatrix G d u u * (y u - cu) ^ 2 := by
      have hsum_deg : (∑ w : Fin n, if G.Adj u w then (y u - cu) ^ 2 else 0) =
          (G.degree u : ℝ) * (y u - cu) ^ 2 := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        congr 1
        have hcard : #(univ.filter fun w => G.Adj u w) = G.degree u := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          congr 1; ext w; simp [SimpleGraph.mem_neighborFinset]
        exact_mod_cast hcard
      rw [hsum_deg]
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      have hdeg_le : (G.degree u : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdeg u
      have hhalf := lazyWalkMatrix_diag_ge_half G hd hdeg u
      have h1 : ((1 : ℝ) / (2 * (d : ℝ))) * (G.degree u : ℝ) ≤ 1 / 2 := by
        have hdiv : (G.degree u : ℝ) / (2 * (d : ℝ)) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
        have heq : ((1 : ℝ) / (2 * (d : ℝ))) * (G.degree u : ℝ) =
            (G.degree u : ℝ) / (2 * (d : ℝ)) := by ring
        linarith
      have h2 : ((1 : ℝ) / (2 * (d : ℝ))) * (G.degree u : ℝ) ≤ lazyWalkMatrix G d u u :=
        h1.trans hhalf
      have hmul := mul_le_mul_of_nonneg_right h2 (sq_nonneg (y u - cu))
      linarith
    have htri : ((1 : ℝ) / (4 * (d : ℝ))) *
          (∑ w : Fin n, if G.Adj u w then (y u - y w) ^ 2 else 0) ≤
        ((1 : ℝ) / (2 * (d : ℝ))) * (∑ w : Fin n, if G.Adj u w then (y u - cu) ^ 2 else 0) +
        ((1 : ℝ) / (2 * (d : ℝ))) * (∑ w : Fin n, if G.Adj u w then (y w - cu) ^ 2 else 0) := by
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      rw [← mul_add, ← Finset.sum_add_distrib]
      have hpw : ∀ w : Fin n,
          (if G.Adj u w then (y u - y w) ^ 2 else 0) ≤
          2 * ((if G.Adj u w then (y u - cu) ^ 2 else 0) +
            (if G.Adj u w then (y w - cu) ^ 2 else 0)) := by
        intro w; split_ifs <;> nlinarith [sq_nonneg ((y u - cu) + (y w - cu))]
      have hsum_le := Finset.sum_le_sum fun w (_ : w ∈ univ) => hpw w
      rw [← Finset.mul_sum] at hsum_le
      have hcoeff : ((1 : ℝ) / (4 * (d : ℝ))) * 2 = (1 : ℝ) / (2 * (d : ℝ)) := by field_simp; ring
      have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ 1 / (4 * (d : ℝ)))
      rw [← mul_assoc, hcoeff] at hmul
      exact hmul
    linarith
  have hsum_pt := Finset.sum_le_sum fun u (_ : u ∈ univ) => hpt u
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_pt
  have hleft : ∑ u : Fin n, ∑ w : Fin n, lazyWalkMatrix G d u w * huberFun a b (p w) =
      ∑ w : Fin n, huberFun a b (p w) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro w _
    rw [← Finset.sum_mul, sum_lazyWalkMatrix_left G hd w, one_mul]
  rw [hleft] at hsum_pt
  change dirichletEnergy G d y ≤ _
  unfold dirichletEnergy
  linarith

/-- Telescoping Huber–Bregman bound: the summed Dirichlet energy of clipped truncated-diffusion
vectors over `ℓ` steps is at most `2 * b`. -/
theorem sum_dirichletEnergy_huber_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d)
    {ρ a b : ℝ} (hρ : 0 ≤ ρ) (ha : 0 ≤ a) (hab : a ≤ b) (v : Fin n) (ℓ : ℕ) :
    ∑ t ∈ Finset.range ℓ,
      dirichletEnergy G d (fun u => clipFun a b (truncWalk G d ρ (t + 1) (indicatorVec v) u)) ≤
      2 * b := by
  let F : ℕ → ℝ := fun s => ∑ u : Fin n, huberFun a b (truncWalk G d ρ s (indicatorVec v) u)
  have hstep : ∀ s : ℕ,
      dirichletEnergy G d (fun u => clipFun a b (truncWalk G d ρ s (indicatorVec v) u)) ≤
        F s - F (s + 1) := fun s => by
    have h := huber_truncStep_drop G hd hdeg (ρ := ρ) hab
      (truncWalk_nonneg G d hρ s (indicatorVec_nonneg v))
    simpa only [F, truncWalk_succ] using h
  have htele : ∀ m : ℕ, ∑ t ∈ Finset.range m, (F (t + 1) - F (t + 2)) = F 1 - F (m + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ihm => rw [Finset.sum_range_succ, ihm]; ring
  have hF1_le_F0 : F 1 ≤ F 0 := by
    have h0 := hstep 0
    have henn : 0 ≤ dirichletEnergy G d
        (fun u => clipFun a b (truncWalk G d ρ 0 (indicatorVec v) u)) := by
      unfold dirichletEnergy
      exact mul_nonneg (by positivity)
        (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun w _ => by split_ifs <;> positivity)
    linarith
  have hF0_le : F 0 ≤ 2 * b := by
    calc
      F 0 = ∑ u : Fin n, huberFun a b (indicatorVec v u) := by simp only [F, truncWalk_zero]
      _ ≤ ∑ u : Fin n, 2 * b * indicatorVec v u :=
          Finset.sum_le_sum fun u _ => huberFun_le_two_mul_b ha hab (indicatorVec_nonneg v u)
      _ = 2 * b * ∑ u : Fin n, indicatorVec v u := (Finset.mul_sum ..).symm
      _ = 2 * b := by rw [sum_indicatorVec, mul_one]
  have hF_nn : 0 ≤ F (ℓ + 1) :=
    Finset.sum_nonneg fun u _ => huberFun_nonneg hab _
  calc
    ∑ t ∈ Finset.range ℓ,
        dirichletEnergy G d (fun u => clipFun a b (truncWalk G d ρ (t + 1) (indicatorVec v) u))
        ≤ ∑ t ∈ Finset.range ℓ, (F (t + 1) - F (t + 2)) :=
          Finset.sum_le_sum fun t _ => hstep (t + 1)
    _ = F 1 - F (ℓ + 1) := htele ℓ
    _ ≤ 2 * b := by linarith


end

end Papers.arxiv_2605_23509

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shi-Qiang Chen, "On a problem of Nathanson
   related to strongly minimal asymptotic bases of order $h$", arXiv:2609.38865,
   https://arxiv.org/abs/2609.38865. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2609_38865.BlockParameters
public import Papers.arxiv_2609_38865.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Pointwise.Finset.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Papers.arxiv_2609_38865.OrderTwoSieve

/-!
# Order-Two Window Covering and Essential Representation Construction

This module formalizes the order-two (`h = 2`, `p = 1`) residual window covering and essential
sumset isolation step from Section 3 of Shi-Qiang Chen's preprint `arXiv:2609.38865` under
standard Lean axioms, building on the sieve-pair, interior-subinterval, block-structure, and
tail-collision estimates in `Papers.arxiv_2609_38865.OrderTwoSieve`:

* **Sieved residue classes and complementary binary lifts**: selects two-element sieve sets
  `H_i = {c_i, ρ_i}` and shifted sets `B_i = H_i - β_i ⊆ (ZMod q_i) \ {0}`, partitions
  `J₀ ∩ (t + q_j ℤ)` into `G` (and `q_{k+1}`-filtered `G_0`) and its complement, and solves
  binary equations `x + y = n` in `K_C × K_{O_0}` via Chinese remainder lifts so that
  `(X_c + Y_c) ∩ G = ∅`.
* **Order-two sumset rigidity and essential representations**: combines exterior mixed-sum
  exclusion, block-interval sumset rigidity at `h = 2`, prefix-residue isolation modulo `q_j`,
  and a modulo-`q_j` shift separation over `u, v ∈ {0, 1, 2}` to show that
  `P_a = (J₁ ∩ G_0) \ (X_t + Y_t)` consists exclusively of `2`-fold sums from `A_1` that
  require `e_j`.
* **Sieve lower bound and tail-collision control**: combines the `Q`-block tiling lower bound
  on `#(J₁ ∩ G)` with the quadratic tail-collision bound on `#(G \ G_0)` to establish
  `#P_a ≥ c_P * (T / q_j)` with uniform constants depending only on `θ` and the fixed
  parameters.

## Main declarations

* `Papers.arxiv_2609_38865.lem36`: uniform order-two (`h = 2`) construction of residue-avoiding
  block subsets `D_r ⊆ B_H(L)`, `X ⊆ B_C(L)`, `Y ⊆ B_{O_0}(L)` and essential-sumset witness
  `P_a ⊆ J₁` of cardinality at least `c_P * (T / q_j)`.

## Source correspondence

Corresponds to `Chen20260930.tex`, lines 2847–3795:

*  (–): `lem36`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_38865

open scoped Finset Pointwise

/-! ### Uniform Order-Two Interior-Window Summand Construction (`lem36`) -/

/-- Uniform order-two (`h = 2`) interior-window summand construction and essential binary
representation estimate: given `1 / 2 < θ ≤ 1` and fixed parameters satisfying
`FixedParamBounds 2 b ρ R σ ζ η q₀ Cstar`, there exist positive constants `L₀, C_D, c_P` depending
only on `θ` and the fixed parameters such that for every `L ≥ L₀`, every admissible prime/residue
step configuration, every exterior set `E_L`, every off-congruence pair `(D_o, H_o0)`, and every
isolated window decomposition `(J₀, J₁, V, U₀)`, there exist finite integer sets
`D_r ⊆ B_H(L)`, `X ⊆ B_C(L)`, `Y ⊆ B_{O_0}(L)`, and `P_a ⊆ J₁` satisfying
`#D_r + #X + #Y ≤ C_D * T`, prefix-residue avoidance on `D_r ∪ X ∪ Y`, target congruence covering
`J₀ ∩ (t + q_j ℤ) ⊆ ({e_j} + D_r) ∪ (X + Y)`, `#P_a ≥ c_P * (T / q_j)`, and essential binary
representations `P_a ⊆ 2 • A₁ \ 2 • (A₁.erase e_j)`. -/
theorem lem36 {b : ℕ} {θ ρ R σ ζ η q₀ Cstar : ℝ}
    (hθ_lo : 1 / 2 < θ) (hθ_hi : θ ≤ 1)
    (hbounds : FixedParamBounds 2 b ρ R σ ζ η q₀ Cstar) :
    ∃ L₀ > (0 : ℝ), ∃ C_D > (0 : ℝ), ∃ c_P > (0 : ℝ), ∀ L : ℝ, L₀ ≤ L →
      let T : ℕ := ⌊σ * L ^ θ⌋₊
      ∀ (N j : ℕ) (e q : ℕ → ℕ) (A₀ : Finset ℕ),
        1 ≤ N → (∀ a ∈ A₀, (a : ℝ) ≤ L / R) → (primeProd q 1 : ℝ) ≤ η * (T : ℝ) →
        PrimeGrowthSeq 2 q₀ Cstar N q → PairwiseResidueIsolated N e q A₀ →
        let k : ℕ := maxProdIndex N q (η * (T : ℝ))
        j ∈ Finset.Icc 1 k → (e j : ℝ) ≤ ρ * (T : ℝ) / 10 →
        (q j : ℝ) ≤ L ^ (2 * θ - 1) →
        ∀ (r t : ℤ), r ≡ (e j : ℤ) + 2 * (shiftBase 2 : ℤ) [ZMOD (q j : ℤ)] →
        t ≡ (e j : ℤ) + r [ZMOD (q j : ℤ)] →
        ∀ (E_L D_o H_o0 V U_0 : Finset ℤ) (uJ₀ vJ₀ uJ₁ vJ₁ : ℤ),
          E_L ⊆ intInterval (paramDelta R * L) L →
          (∀ x ∈ E_L, AvoidsPrefixResidues N k e q L x) →
          (∀ C_set : Finset ℤ,
            C_set ⊆ intInterval 0 (paramTau ρ * L) ∪
              (blockSet 2 b).biUnion (blockIntInterval 2 b ρ L) →
            (∀ x ∈ C_set ∩ (blockSet 2 b).biUnion (blockIntInterval 2 b ρ L),
              (((x - (e j : ℤ)) : ℤ) : ZMod (q j)) ∈ resRq 2 (q j)) →
            ∀ s ∈ Finset.Icc 1 2, ∀ n ∈ windowK ρ L,
              n ≡ t [ZMOD (q j : ℤ)] → n ∉ s • E_L + (2 - s) • C_set) →
          D_o ⊆ intInterval (paramDelta R * L) (ρ * L) →
          H_o0 ⊆ blockIntInterval 2 b ρ L (blockH 2 b) →
          (∀ x ∈ D_o, AvoidsPrefixResidues N k e q L x) →
          (∀ x ∈ H_o0, AvoidsPrefixResidues N k e q L x) →
          (∀ x ∈ H_o0, x ≡ r [ZMOD (q j : ℤ)]) →
          let J₀ : Finset ℤ := Finset.Icc uJ₀ vJ₀
          let J₁ : Finset ℤ := Finset.Icc uJ₁ vJ₁
          uJ₀ ≤ uJ₁ → uJ₁ ≤ vJ₁ → vJ₁ ≤ vJ₀ → J₀ ⊆ windowK ρ L →
          V ⊆ blockIntInterval 2 b ρ L (blockC 2 b) →
          U_0 ⊆ blockIntInterval 2 b ρ L (blockO 2 b 0) →
          Disjoint J₁ (V + U_0) →
          (∀ x ∈ V, AvoidsPrefixResidues N k e q L x) →
          (∀ x ∈ U_0, AvoidsPrefixResidues N k e q L x) →
          (∀ x ∈ V, x ≡ (e j : ℤ) + (shiftBase 2 : ℤ) [ZMOD (q j : ℤ)]) →
          (∀ x ∈ U_0, x ≡ (e j : ℤ) + (shiftBase 2 : ℤ) [ZMOD (q j : ℤ)]) →
          (#J₀ : ℝ) ≤ ζ * (T : ℝ) + 1 →
          (ζ / 2) * (T : ℝ) ≤ (#J₁ : ℝ) →
          ∃ (D_r X Y P_a : Finset ℤ),
            D_r ⊆ blockIntInterval 2 b ρ L (blockH 2 b) ∧
            X ⊆ blockIntInterval 2 b ρ L (blockC 2 b) ∧
            Y ⊆ blockIntInterval 2 b ρ L (blockO 2 b 0) ∧
            ((#D_r + #X + #Y : ℕ) : ℝ) ≤ C_D * (T : ℝ) ∧
            (∀ z ∈ D_r ∪ X ∪ Y, AvoidsPrefixResidues N k e q L z) ∧
            (∀ n ∈ J₀, n ≡ t [ZMOD (q j : ℤ)] →
              n ∈ ({(e j : ℤ)} + D_r) ∪ (X + Y)) ∧
            let A₁ : Finset ℤ := toIntFinset A₀ ∪ E_L ∪ D_o ∪ H_o0 ∪ V ∪ U_0 ∪ D_r ∪ X ∪ Y
            P_a ⊆ J₁ ∧ c_P * ((T : ℝ) / (q j : ℝ)) ≤ (#P_a : ℝ) ∧
            P_a ⊆ 2 • A₁ \ 2 • (A₁.erase (e j : ℤ)) := by
  classical
  have hfb := fixedParamBounds_iff.mp hbounds
  have hρ_pos : 0 < ρ := hfb.2.1
  have hζ_pos : 0 < ζ := hfb.2.2.2.2.2.2.1
  obtain ⟨L₀, hL₀_pos, hL₀_scale⟩ := orderTwo_scale_bounds hθ_lo hθ_hi hbounds
  let C_D : ℝ := 2 * ζ + 2
  let c_P : ℝ := ζ / 16
  refine ⟨L₀, hL₀_pos, C_D, by positivity, c_P, by positivity, fun L hL ↦ ?_⟩
  obtain ⟨hL1, hρL, hT1, hTL⟩ := hL₀_scale L hL
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  intro T N j e q A₀ hN hA₀ hQ1 hq hA₀_iso k hj hej _ r t hr ht
    E_L D_o H_o0 V U_0 uJ₀ vJ₀ uJ₁ vJ₁
    _ hEL_av hEL_sep hDo_sub hHo_sub hDo_av hHo_av hHo_mod
    J₀ J₁ huJ₀_uJ₁ huJ₁_vJ₁ hvJ₁_vJ₀ hJ₀_sub_K
    hV_sub hU_sub hdisj_J₁_VU hV_av hU_av hV_mod hU_mod hJ₀_card hJ₁_card
  obtain ⟨hk1, hkN, hQT, _, _⟩ := maxProdIndex_spec hN hQ1
  obtain ⟨_, _, hq8000, _⟩ := orderTwo_prime_facts hbounds hq
  have hsub_kN : Finset.Icc 1 k ⊆ Finset.Icc 1 N := Finset.Icc_subset_Icc_right hkN
  have hqj8 : 8000 < q j := hq8000 j (hsub_kN hj)
  have ht_2ej : t ≡ 2 * (e j : ℤ) + 2 * (shiftBase 2 : ℤ) [ZMOD (q j : ℤ)] := by
    simpa only [show (e j : ℤ) + ((e j : ℤ) + 2 * (shiftBase 2 : ℤ)) =
      2 * (e j : ℤ) + 2 * (shiftBase 2 : ℤ) by ring] using ht.trans (hr.add_left (e j : ℤ))
  have hJ₁_sub_J₀ : J₁ ⊆ J₀ := Finset.Icc_subset_Icc huJ₀_uJ₁ hvJ₁_vJ₀
  -- 1. Sieve pairs `(H_sieve i, B_sieve i)` for `i ∈ (Finset.Icc 1 k).erase j`
  let c_res : (i : ℕ) → ZMod (q i) := fun i ↦ (((e j : ℤ) - (e i : ℤ) : ℤ) : ZMod (q i))
  have hsieve_ex : ∀ i : ℕ, ∃ ρ₀ β₀ : ZMod (q i),
      i ∈ (Finset.Icc 1 k).erase j →
        β₀ ≠ 0 ∧ (0 : ZMod (q i)) ∉ ({c_res i - β₀, ρ₀ - β₀} : Finset (ZMod (q i))) ∧
        #({c_res i, ρ₀} : Finset (ZMod (q i))) = 2 ∧
        #({c_res i - β₀, ρ₀ - β₀} : Finset (ZMod (q i))) = 2 ∧
        ∀ b₀ ∈ ({c_res i - β₀, ρ₀ - β₀} : Finset (ZMod (q i))),
          β₀ + b₀ ∈ ({c_res i, ρ₀} : Finset (ZMod (q i))) := by
    intro i
    by_cases hi : i ∈ (Finset.Icc 1 k).erase j
    · have hqi6 : 6 < q i := by have := hq8000 i (hsub_kN (Finset.mem_of_mem_erase hi)); omega
      obtain ⟨ρ₀, β₀, _, _, hβ0, _, _, h0B, hHc, hBc, hsumB⟩ :=
        exists_sieve_pair_zmod hqi6 (c_res i)
      exact ⟨ρ₀, β₀, fun _ ↦ ⟨hβ0, h0B, hHc, hBc, hsumB⟩⟩
    · exact ⟨0, 0, fun h ↦ (hi h).elim⟩
  choose ρ_sieve β_sieve hsieve using hsieve_ex
  let H_sieve : (i : ℕ) → Finset (ZMod (q i)) := fun i ↦ {c_res i, ρ_sieve i}
  let B_sieve : (i : ℕ) → Finset (ZMod (q i)) := fun i ↦
    {c_res i - β_sieve i, ρ_sieve i - β_sieve i}
  let hatG_pred : ℤ → Prop := fun n ↦
    n ≡ t [ZMOD (q j : ℤ)] ∧
      ∀ i ∈ (Finset.Icc 1 k).erase j,
        (((n - 2 * (e i : ℤ)) : ℤ) : ZMod (q i)) ∉ H_sieve i
  let I_t : Finset ℤ := J₀.filter (fun n ↦ n ≡ t [ZMOD (q j : ℤ)])
  let G : Finset ℤ := J₀.filter hatG_pred
  let G_0 : Finset ℤ :=
    if k < N ∧ (q (k + 1) : ℝ) ≤ 2 * L then
      G.filter (fun n ↦ ¬ (n - (e j : ℤ) ≡ (e (k + 1) : ℤ) [ZMOD (q (k + 1) : ℤ)]))
    else G
  let I_comp : Finset ℤ := I_t \ G
  let G_tail : Finset ℤ := G \ G_0
  have hG_sub_It : G ⊆ I_t := by
    intro x hx; simp only [G, I_t, Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.1⟩
  have hG0_sub_G : G_0 ⊆ G := by dsimp [G_0]; split_ifs <;> simp [Finset.filter_subset]
  -- 2. Complementary binary lifts `(X_c, Y_c)` on `I_comp = I_t \ G`
  have hcomp_lift : ∀ n ∈ I_comp, ∃ x ∈ subintervalKd b ρ L (blockC 2 b),
      ∃ y ∈ subintervalKd b ρ L (blockO 2 b 0),
        x + y = n ∧
        x ≡ (e j : ℤ) + (shiftBase 2 : ℤ) + 1 [ZMOD (q j : ℤ)] ∧
        y ≡ (e j : ℤ) + (shiftBase 2 : ℤ) - 1 [ZMOD (q j : ℤ)] ∧
        (∃ i₀ ∈ (Finset.Icc 1 k).erase j,
          (((x - (e i₀ : ℤ)) : ℤ) : ZMod (q i₀)) = β_sieve i₀) ∧
        (∀ i ∈ (Finset.Icc 1 k).erase j,
          (((y - (e i : ℤ)) : ℤ) : ZMod (q i)) ∈ B_sieve i) ∧
        AvoidsPrefixResidues N k e q L x ∧ AvoidsPrefixResidues N k e q L y := by
    intro n hn
    obtain ⟨hn_It, hn_notG⟩ := Finset.mem_sdiff.mp hn
    obtain ⟨hn_J₀, hn_t⟩ := Finset.mem_filter.mp hn_It
    have hn_bad : ∃ i₀ ∈ (Finset.Icc 1 k).erase j,
        (((n - 2 * (e i₀ : ℤ)) : ℤ) : ZMod (q i₀)) ∈ H_sieve i₀ := by
      by_contra hnone; push Not at hnone
      exact hn_notG (Finset.mem_filter.mpr ⟨hn_J₀, hn_t, hnone⟩)
    obtain ⟨i₀, hi₀, hi₀_memH⟩ := hn_bad
    have hi₀_ne_j : i₀ ≠ j := (Finset.mem_erase.mp hi₀).1
    have hother_b : ∀ ν : ℕ, ∃ bν : ZMod (q ν),
        ν ∈ (Finset.Icc 1 k).erase j →
          bν ∈ B_sieve ν ∧ bν ≠ (((n - 2 * (e ν : ℤ)) : ℤ) : ZMod (q ν)) := by
      intro ν
      by_cases hν : ν ∈ (Finset.Icc 1 k).erase j
      · let sν : ZMod (q ν) := (((n - 2 * (e ν : ℤ)) : ℤ) : ZMod (q ν))
        have hcardB : #(B_sieve ν) = 2 := (hsieve ν hν).2.2.2.1
        have hne_sdiff : (B_sieve ν \ {sν}).Nonempty := by
          rw [← Finset.card_pos, Finset.card_sdiff]
          have hle : #({sν} ∩ B_sieve ν) ≤ #{sν} := Finset.card_le_card Finset.inter_subset_left
          rw [Finset.card_singleton] at hle; omega
        obtain ⟨bν, hbν⟩ := hne_sdiff
        obtain ⟨hbB, hb_ne⟩ := Finset.mem_sdiff.mp hbν
        exact ⟨bν, fun _ ↦ ⟨hbB, Finset.notMem_singleton.mp hb_ne⟩⟩
      · exact ⟨0, fun h ↦ (hν h).elim⟩
    choose b_pick hb_pick using hother_b
    let x_res : (ν : ℕ) → ZMod (q ν) := fun ν ↦
      if ν = j then (((e ν : ℤ) + (shiftBase 2 : ℤ) + 1 : ℤ) : ZMod (q ν))
      else if ν = i₀ then ((e ν : ℤ) : ZMod (q ν)) + β_sieve ν
      else ((e ν : ℤ) : ZMod (q ν)) +
        ((((n - 2 * (e ν : ℤ)) : ℤ) : ZMod (q ν)) - b_pick ν)
    let y_res : (ν : ℕ) → ZMod (q ν) := fun ν ↦
      if ν = j then (((e ν : ℤ) + (shiftBase 2 : ℤ) - 1 : ℤ) : ZMod (q ν))
      else if ν = i₀ then ((e ν : ℤ) : ZMod (q ν)) +
        ((((n - 2 * (e ν : ℤ)) : ℤ) : ZMod (q ν)) - β_sieve ν)
      else ((e ν : ℤ) : ZMod (q ν)) + b_pick ν
    have hsum_xy : ∀ ν ∈ Finset.Icc 1 k, x_res ν + y_res ν = (n : ZMod (q ν)) := by
      intro ν hν
      by_cases hνj : ν = j
      · subst hνj; simp only [x_res, y_res, ↓reduceIte]
        have hnt_z := (ZMod.intCast_eq_intCast_iff _ _ (q ν)).mpr (hn_t.trans ht_2ej)
        rw [hnt_z]; push_cast; ring
      · by_cases hνi : ν = i₀
        · subst hνi; simp only [x_res, y_res, hνj, ↓reduceIte]; push_cast; ring
        · simp only [x_res, y_res, hνj, hνi, ↓reduceIte]; push_cast; ring
    have hx_av : ∀ ν ∈ Finset.Icc 1 k, x_res ν ≠ ((e ν : ℤ) : ZMod (q ν)) := by
      intro ν hν
      by_cases hνj : ν = j
      · subst hνj; simp only [x_res, ↓reduceIte, add_assoc]
        exact intCast_add_ne_self_zmod (by rw [shiftBase_def]; omega)
          (by rw [shiftBase_def]; omega)
      · have hν_er : ν ∈ (Finset.Icc 1 k).erase j := Finset.mem_erase.mpr ⟨hνj, hν⟩
        by_cases hνi : ν = i₀
        · subst hνi; simp only [x_res, hνj, ↓reduceIte, ne_eq, add_eq_left]
          exact (hsieve ν hν_er).1
        · simp only [x_res, hνj, hνi, ↓reduceIte, ne_eq, add_eq_left, sub_eq_zero]
          exact (hb_pick ν hν_er).2.symm
    have hy_memB : ∀ ν ∈ (Finset.Icc 1 k).erase j,
        y_res ν - ((e ν : ℤ) : ZMod (q ν)) ∈ B_sieve ν := by
      intro ν hν_er
      have hνj : ν ≠ j := (Finset.mem_erase.mp hν_er).1
      by_cases hνi : ν = i₀
      · subst hνi; simp only [y_res, hνj, ↓reduceIte, add_sub_cancel_left]
        rcases Finset.mem_insert.mp hi₀_memH with h1 | h2
        · rw [h1]; exact Finset.mem_insert_self _ _
        · rw [Finset.mem_singleton.mp h2]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      · simp only [y_res, hνj, hνi, ↓reduceIte, add_sub_cancel_left]
        exact (hb_pick ν hν_er).1
    have hy_av : ∀ ν ∈ Finset.Icc 1 k, y_res ν ≠ ((e ν : ℤ) : ZMod (q ν)) := by
      intro ν hν
      by_cases hνj : ν = j
      · subst hνj; simp only [y_res, ↓reduceIte]
        rw [show (e ν : ℤ) + (shiftBase 2 : ℤ) - 1 =
          (e ν : ℤ) + ((shiftBase 2 : ℤ) - 1) by ring]
        exact intCast_add_ne_self_zmod (by rw [shiftBase_def]; omega)
          (by rw [shiftBase_def]; omega)
      · have hν_er : ν ∈ (Finset.Icc 1 k).erase j := Finset.mem_erase.mpr ⟨hνj, hν⟩
        intro heq
        have h0B := hy_memB ν hν_er
        rw [heq, sub_self] at h0B
        exact (hsieve ν hν_er).2.1 h0B
    obtain ⟨x, hxK, y, hyK, hxy_n, hxy_res, hx_apr, hy_apr⟩ :=
      exists_binary_lift_subintervalKd hbounds hk1 hkN hq hL_pos hρL hTL hQT
        (hJ₀_sub_K hn_J₀) x_res y_res hsum_xy hx_av hy_av
    refine ⟨x, hxK, y, hyK, hxy_n, ?_, ?_, ⟨i₀, hi₀, ?_⟩, fun i hi ↦ ?_, hx_apr, hy_apr⟩
    · have hxj := (hxy_res j hj).1; simp only [x_res, ↓reduceIte] at hxj
      exact (ZMod.intCast_eq_intCast_iff _ _ (q j)).mp hxj
    · have hyj := (hxy_res j hj).2; simp only [y_res, ↓reduceIte] at hyj
      exact (ZMod.intCast_eq_intCast_iff _ _ (q j)).mp hyj
    · have hxi₀ := (hxy_res i₀ (Finset.mem_of_mem_erase hi₀)).1
      simp only [x_res, hi₀_ne_j, ↓reduceIte] at hxi₀
      rw [Int.cast_sub, hxi₀, add_sub_cancel_left]
    · have hyi := (hxy_res i (Finset.mem_of_mem_erase hi)).2
      rw [Int.cast_sub, hyi]; exact hy_memB i hi
  have hcomp_ex : ∀ n : ℤ, ∃ x y : ℤ, n ∈ I_comp →
      x ∈ subintervalKd b ρ L (blockC 2 b) ∧ y ∈ subintervalKd b ρ L (blockO 2 b 0) ∧
      x + y = n ∧
      x ≡ (e j : ℤ) + (shiftBase 2 : ℤ) + 1 [ZMOD (q j : ℤ)] ∧
      y ≡ (e j : ℤ) + (shiftBase 2 : ℤ) - 1 [ZMOD (q j : ℤ)] ∧
      (∃ i₀ ∈ (Finset.Icc 1 k).erase j,
        (((x - (e i₀ : ℤ)) : ℤ) : ZMod (q i₀)) = β_sieve i₀) ∧
      (∀ i ∈ (Finset.Icc 1 k).erase j,
        (((y - (e i : ℤ)) : ℤ) : ZMod (q i)) ∈ B_sieve i) ∧
      AvoidsPrefixResidues N k e q L x ∧ AvoidsPrefixResidues N k e q L y := by
    intro n
    by_cases hn : n ∈ I_comp
    · obtain ⟨x, hx, y, hy, hrest⟩ := hcomp_lift n hn
      exact ⟨x, y, fun _ ↦ ⟨hx, hy, hrest⟩⟩
    · exact ⟨0, 0, fun h ↦ (hn h).elim⟩
  choose x_c y_c hxy_c using hcomp_ex
  let X_c : Finset ℤ := I_comp.image x_c
  let Y_c : Finset ℤ := I_comp.image y_c
  have hdisj_XcYc_G : Disjoint (X_c + Y_c) G := by
    rw [Finset.disjoint_left]
    intro w hw_sum hw_G
    obtain ⟨xc, hxc, yc, hyc, rfl⟩ := Finset.mem_add.mp hw_sum
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hxc
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hyc
    obtain ⟨i₀, hi₀, hxi₀⟩ := (hxy_c n hn).2.2.2.2.2.1
    have hyi₀ := (hxy_c m hm).2.2.2.2.2.2.1 i₀ hi₀
    have hmemH := (hsieve i₀ hi₀).2.2.2.2 _ hyi₀
    have hsum_eq : (((x_c n + y_c m - 2 * (e i₀ : ℤ)) : ℤ) : ZMod (q i₀)) =
        β_sieve i₀ + (((y_c m - (e i₀ : ℤ)) : ℤ) : ZMod (q i₀)) := by
      rw [← hxi₀]; push_cast; ring
    exact (Finset.mem_filter.mp hw_G).2.2 i₀ hi₀ (hsum_eq ▸ hmemH)
  -- 3. Direct translates `D_r` on `G_0` and tail binary lifts `(X_t, Y_t)` on `G_tail`
  let D_r : Finset ℤ := G_0.image (fun n ↦ n - (e j : ℤ))
  have hDr_sub : D_r ⊆ blockIntInterval 2 b ρ L (blockH 2 b) := by
    intro d hd
    obtain ⟨n, hn_G0, rfl⟩ := Finset.mem_image.mp hd
    have hn_J₀ : n ∈ J₀ := (Finset.mem_filter.mp (hG0_sub_G hn_G0)).1
    exact subintervalKd_subset_blockIntInterval hρ_pos.le hL_pos.le _
      (sub_mem_subintervalKd_blockH hbounds hL_pos hTL hej (hJ₀_sub_K hn_J₀))
  have hDr_mod : ∀ d ∈ D_r, d ≡ r [ZMOD (q j : ℤ)] := by
    intro d hd
    obtain ⟨n, hn_G0, rfl⟩ := Finset.mem_image.mp hd
    have hn_t : n ≡ t [ZMOD (q j : ℤ)] := (Finset.mem_filter.mp (hG0_sub_G hn_G0)).2.1
    simpa only [add_sub_cancel_left] using (hn_t.trans ht).sub_right (e j : ℤ)
  have hDr_av : ∀ d ∈ D_r, AvoidsPrefixResidues N k e q L d := by
    intro d hd
    obtain ⟨n, hn_G0, rfl⟩ := Finset.mem_image.mp hd
    have hn_G := hG0_sub_G hn_G0
    obtain ⟨_, _, hn_sieve⟩ := Finset.mem_filter.mp hn_G
    refine avoidsPrefixResidues_iff.mpr ⟨fun i hi hmod ↦ ?_, fun hk_lt hq2L ↦ ?_⟩
    · by_cases hij : i = j
      · subst hij
        have hdr := (hDr_mod _ hd).trans hr
        exact not_modEq_self_of_modEq_add hdr (by rw [shiftBase_def]; omega)
          (by rw [shiftBase_def]; omega) hmod
      · have hi_er : i ∈ (Finset.Icc 1 k).erase j := Finset.mem_erase.mpr ⟨hij, hi⟩
        have hsub_mod : n - 2 * (e i : ℤ) ≡ (e j : ℤ) - (e i : ℤ) [ZMOD (q i : ℤ)] := by
          have h1 := hmod.add_right ((e j : ℤ) - 2 * (e i : ℤ))
          have hL_eq : n - (e j : ℤ) + ((e j : ℤ) - 2 * (e i : ℤ)) = n - 2 * (e i : ℤ) := by
            ring
          have hR_eq : (e i : ℤ) + ((e j : ℤ) - 2 * (e i : ℤ)) = (e j : ℤ) - (e i : ℤ) := by
            ring
          simpa only [hL_eq, hR_eq] using h1
        have hcast := (ZMod.intCast_eq_intCast_iff _ _ (q i)).mpr hsub_mod
        exact hn_sieve i hi_er (hcast ▸ Finset.mem_insert_self (c_res i) _)
    · have hk_cond : k < N ∧ (q (k + 1) : ℝ) ≤ 2 * L := ⟨hk_lt, hq2L⟩
      have hn_filt : n ∈ G.filter
          (fun m ↦ ¬ (m - (e j : ℤ) ≡ (e (k + 1) : ℤ) [ZMOD (q (k + 1) : ℤ)])) := by
        simpa [G_0, hk_cond] using hn_G0
      exact (Finset.mem_filter.mp hn_filt).2
  have htail_ex : ∀ n : ℤ, ∃ x y : ℤ, n ∈ G_tail →
      x ∈ subintervalKd b ρ L (blockC 2 b) ∧ y ∈ subintervalKd b ρ L (blockO 2 b 0) ∧
      x + y = n ∧
      x ≡ (e j : ℤ) + (shiftBase 2 : ℤ) + 2 [ZMOD (q j : ℤ)] ∧
      y ≡ (e j : ℤ) + (shiftBase 2 : ℤ) - 2 [ZMOD (q j : ℤ)] ∧
      AvoidsPrefixResidues N k e q L x ∧ AvoidsPrefixResidues N k e q L y := by
    intro n
    by_cases hn : n ∈ G_tail
    · obtain ⟨hn_G, _⟩ := Finset.mem_sdiff.mp hn
      obtain ⟨hn_J₀, hn_t, _⟩ := Finset.mem_filter.mp hn_G
      have hu_ex : ∀ ν : ℕ, ∃ uν : ZMod (q ν),
          ν ∈ (Finset.Icc 1 k).erase j →
            uν ≠ ((e ν : ℤ) : ZMod (q ν)) ∧ uν ≠ (((n - (e ν : ℤ)) : ℤ) : ZMod (q ν)) := by
        intro ν
        by_cases hν : ν ∈ (Finset.Icc 1 k).erase j
        · have hqν8 := hq8000 ν (hsub_kN (Finset.mem_of_mem_erase hν))
          have : NeZero (q ν) := ⟨by omega⟩
          let bad : Finset (ZMod (q ν)) :=
            {((e ν : ℤ) : ZMod (q ν)), (((n - (e ν : ℤ)) : ℤ) : ZMod (q ν))}
          have hbad_le : #bad ≤ 2 := Finset.card_le_two
          have hne_u : ((Finset.univ : Finset (ZMod (q ν))) \ bad).Nonempty := by
            rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
              ZMod.card]
            omega
          obtain ⟨uν, huν⟩ := hne_u
          have hunot := (Finset.mem_sdiff.mp huν).2
          exact ⟨uν, fun _ ↦ ⟨fun h ↦ hunot (by simp [bad, h]),
            fun h ↦ hunot (by simp [bad, h])⟩⟩
        · exact ⟨0, fun h ↦ (hν h).elim⟩
      choose u_pick hu_pick using hu_ex
      let x_res' : (ν : ℕ) → ZMod (q ν) := fun ν ↦
        if ν = j then (((e ν : ℤ) + (shiftBase 2 : ℤ) + 2 : ℤ) : ZMod (q ν)) else u_pick ν
      let y_res' : (ν : ℕ) → ZMod (q ν) := fun ν ↦
        if ν = j then (((e ν : ℤ) + (shiftBase 2 : ℤ) - 2 : ℤ) : ZMod (q ν))
        else (n : ZMod (q ν)) - u_pick ν
      have hsum' : ∀ ν ∈ Finset.Icc 1 k, x_res' ν + y_res' ν = (n : ZMod (q ν)) := by
        intro ν hν
        by_cases hνj : ν = j
        · subst hνj; simp only [x_res', y_res', ↓reduceIte]
          have hnt_z := (ZMod.intCast_eq_intCast_iff _ _ (q ν)).mpr (hn_t.trans ht_2ej)
          rw [hnt_z]; push_cast; ring
        · simp only [x_res', y_res', hνj, ↓reduceIte, add_sub_cancel]
      have hx_av' : ∀ ν ∈ Finset.Icc 1 k, x_res' ν ≠ ((e ν : ℤ) : ZMod (q ν)) := by
        intro ν hν
        by_cases hνj : ν = j
        · subst hνj; simp only [x_res', ↓reduceIte, add_assoc]
          exact intCast_add_ne_self_zmod (by rw [shiftBase_def]; omega)
            (by rw [shiftBase_def]; omega)
        · simp only [x_res', hνj, ↓reduceIte]
          exact (hu_pick ν (Finset.mem_erase.mpr ⟨hνj, hν⟩)).1
      have hy_av' : ∀ ν ∈ Finset.Icc 1 k, y_res' ν ≠ ((e ν : ℤ) : ZMod (q ν)) := by
        intro ν hν
        by_cases hνj : ν = j
        · subst hνj; simp only [y_res', ↓reduceIte]
          rw [show (e ν : ℤ) + (shiftBase 2 : ℤ) - 2 =
            (e ν : ℤ) + ((shiftBase 2 : ℤ) - 2) by ring]
          exact intCast_add_ne_self_zmod (by rw [shiftBase_def]; omega)
            (by rw [shiftBase_def]; omega)
        · simp only [y_res', hνj, ↓reduceIte]
          intro heq
          apply (hu_pick ν (Finset.mem_erase.mpr ⟨hνj, hν⟩)).2
          push_cast at heq ⊢; linear_combination -heq
      obtain ⟨x, hxK, y, hyK, hxy_n, hxy_res, hx_apr, hy_apr⟩ :=
        exists_binary_lift_subintervalKd hbounds hk1 hkN hq hL_pos hρL hTL hQT
          (hJ₀_sub_K hn_J₀) x_res' y_res' hsum' hx_av' hy_av'
      have hxj := (hxy_res j hj).1; simp only [x_res', ↓reduceIte] at hxj
      have hyj := (hxy_res j hj).2; simp only [y_res', ↓reduceIte] at hyj
      exact ⟨x, y, fun _ ↦ ⟨hxK, hyK, hxy_n,
        (ZMod.intCast_eq_intCast_iff _ _ (q j)).mp hxj,
        (ZMod.intCast_eq_intCast_iff _ _ (q j)).mp hyj, hx_apr, hy_apr⟩⟩
    · exact ⟨0, 0, fun h ↦ (hn h).elim⟩
  choose x_t y_t hxy_t using htail_ex
  let X_t : Finset ℤ := G_tail.image x_t
  let Y_t : Finset ℤ := G_tail.image y_t
  let X : Finset ℤ := X_c ∪ X_t
  let Y : Finset ℤ := Y_c ∪ Y_t
  let P_a : Finset ℤ := (J₁ ∩ G_0) \ (X_t + Y_t)
  -- 4. Subset, cardinality, avoidance, and covering verifications
  have hXc_sub : X_c ⊆ blockIntInterval 2 b ρ L (blockC 2 b) := fun z hz ↦ by
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hz
    exact subintervalKd_subset_blockIntInterval hρ_pos.le hL_pos.le _ (hxy_c n hn).1
  have hXt_sub : X_t ⊆ blockIntInterval 2 b ρ L (blockC 2 b) := fun z hz ↦ by
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hz
    exact subintervalKd_subset_blockIntInterval hρ_pos.le hL_pos.le _ (hxy_t n hn).1
  have hYc_sub : Y_c ⊆ blockIntInterval 2 b ρ L (blockO 2 b 0) := fun z hz ↦ by
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hz
    exact subintervalKd_subset_blockIntInterval hρ_pos.le hL_pos.le _ (hxy_c n hn).2.1
  have hYt_sub : Y_t ⊆ blockIntInterval 2 b ρ L (blockO 2 b 0) := fun z hz ↦ by
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hz
    exact subintervalKd_subset_blockIntInterval hρ_pos.le hL_pos.le _ (hxy_t n hn).2.1
  have hX_sub : X ⊆ blockIntInterval 2 b ρ L (blockC 2 b) := Finset.union_subset hXc_sub hXt_sub
  have hY_sub : Y ⊆ blockIntInterval 2 b ρ L (blockO 2 b 0) := Finset.union_subset hYc_sub hYt_sub
  have hDXY_av : ∀ z ∈ D_r ∪ X ∪ Y, AvoidsPrefixResidues N k e q L z := by
    intro z hz
    simp only [X, Y, Finset.mem_union] at hz
    rcases hz with ((hzDr | (hzXc | hzXt)) | (hzYc | hzYt))
    · exact hDr_av z hzDr
    · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hzXc; exact (hxy_c n hn).2.2.2.2.2.2.2.1
    · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hzXt; exact (hxy_t n hn).2.2.2.2.2.1
    · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hzYc; exact (hxy_c n hn).2.2.2.2.2.2.2.2
    · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hzYt; exact (hxy_t n hn).2.2.2.2.2.2
  have hcard_DXY : ((#D_r + #X + #Y : ℕ) : ℝ) ≤ C_D * (T : ℝ) := by
    have hDr_le : #D_r ≤ #G_0 := Finset.card_image_le
    have hX_le : #X ≤ #I_comp + #G_tail :=
      (Finset.card_union_le X_c X_t).trans
        (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
    have hY_le : #Y ≤ #I_comp + #G_tail :=
      (Finset.card_union_le Y_c Y_t).trans
        (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
    have hpart1 : #G_tail + #G_0 = #G := Finset.card_sdiff_add_card_eq_card hG0_sub_G
    have hpart2 : #I_comp + #G = #I_t := Finset.card_sdiff_add_card_eq_card hG_sub_It
    have hIt_le : #I_t ≤ #J₀ := Finset.card_filter_le _ _
    have hnat_le : #D_r + #X + #Y ≤ 2 * #J₀ := by omega
    have hreal_le : ((#D_r + #X + #Y : ℕ) : ℝ) ≤ 2 * (#J₀ : ℝ) := by exact_mod_cast hnat_le
    have hT1_real : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT1
    dsimp [C_D]; linarith only [hreal_le, hJ₀_card, hT1_real]
  have hcov : ∀ n ∈ J₀, n ≡ t [ZMOD (q j : ℤ)] → n ∈ ({(e j : ℤ)} + D_r) ∪ (X + Y) := by
    intro n hnJ₀ hnt
    have hnIt : n ∈ I_t := Finset.mem_filter.mpr ⟨hnJ₀, hnt⟩
    by_cases hnG : n ∈ G
    · by_cases hnG0 : n ∈ G_0
      · refine Finset.mem_union_left _ ?_
        rw [show n = (e j : ℤ) + (n - (e j : ℤ)) by ring]
        exact Finset.add_mem_add (Finset.mem_singleton_self _)
          (Finset.mem_image_of_mem _ hnG0)
      · have hnGt : n ∈ G_tail := Finset.mem_sdiff.mpr ⟨hnG, hnG0⟩
        refine Finset.mem_union_right _ ?_
        rw [← (hxy_t n hnGt).2.2.1]
        exact Finset.add_mem_add (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hnGt))
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hnGt))
    · have hnIc : n ∈ I_comp := Finset.mem_sdiff.mpr ⟨hnIt, hnG⟩
      refine Finset.mem_union_right _ ?_
      rw [← (hxy_c n hnIc).2.2.1]
      exact Finset.add_mem_add (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hnIc))
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hnIc))
  refine ⟨D_r, X, Y, P_a, hDr_sub, hX_sub, hY_sub, hcard_DXY, hDXY_av, hcov, ?_⟩
  let A₁ : Finset ℤ := toIntFinset A₀ ∪ E_L ∪ D_o ∪ H_o0 ∪ V ∪ U_0 ∪ D_r ∪ X ∪ Y
  refine ⟨Finset.sdiff_subset.trans Finset.inter_subset_left, ?_, ?_⟩
  -- 5. Sieve lower bound `c_P * (T / q j) ≤ #P_a`
  · have hJ₁G_eq : J₁ ∩ G = J₁.filter hatG_pred := by
      ext z; simp only [Finset.mem_inter, Finset.mem_filter, G]
      exact ⟨fun ⟨hz1, _, hzh⟩ ↦ ⟨hz1, hzh⟩, fun ⟨hz1, hzh⟩ ↦ ⟨hz1, hJ₁_sub_J₀ hz1, hzh⟩⟩
    have hJ₁G_lb : (ζ / 8) * ((T : ℝ) / (q j : ℝ)) ≤ (#(J₁ ∩ G) : ℝ) := by
      rw [hJ₁G_eq]
      exact sieve_window_lower_bound hbounds hT1 hk1 hkN hj hq hQT H_sieve
        (fun i hi ↦ (hsieve i hi).2.2.1) hJ₁_card
    have hG0_mem : ∀ x : ℤ, x ∈ G_0 ↔
        x ∈ G ∧ (k < N ∧ (q (k + 1) : ℝ) ≤ 2 * L →
          ¬ (x - (e j : ℤ) ≡ (e (k + 1) : ℤ) [ZMOD (q (k + 1) : ℤ)])) := by
      intro x; dsimp [G_0]; split_ifs with hk_cond
      · simp [Finset.mem_filter, hk_cond]
      · exact ⟨fun hxG ↦ ⟨hxG, fun h ↦ (hk_cond h).elim⟩, fun h ↦ h.1⟩
    have htail_ub : (#G_tail : ℝ) + (#G_tail : ℝ) ^ 2 ≤ (ζ / 16) * ((T : ℝ) / (q j : ℝ)) :=
      tail_collision_upper_bound (L := L) (e := e) hbounds hN hT1 hQ1 hq hj hJ₀_card
        hG_sub_It hG0_mem
    have hsub_Pa : (J₁ ∩ G) \ (G_tail ∪ (X_t + Y_t)) ⊆ P_a := by
      intro z hz
      simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union, P_a, G_tail] at hz ⊢
      exact ⟨⟨hz.1.1, by by_contra hnot; exact hz.2 (Or.inl ⟨hz.1.2, hnot⟩)⟩,
        fun hsum ↦ hz.2 (Or.inr hsum)⟩
    have hXtYt_le : #(X_t + Y_t) ≤ #G_tail ^ 2 := by
      rw [sq]
      exact (Finset.card_add_le (s := X_t) (t := Y_t)).trans
        (Nat.mul_le_mul Finset.card_image_le Finset.card_image_le)
    have hJ₁G_le_nat : #(J₁ ∩ G) ≤ #P_a + (#G_tail + #G_tail ^ 2) := by
      have hcov_sdiff : J₁ ∩ G ⊆ ((J₁ ∩ G) \ (G_tail ∪ (X_t + Y_t))) ∪ (G_tail ∪ (X_t + Y_t)) :=
        fun z hz ↦ by by_cases h : z ∈ G_tail ∪ (X_t + Y_t) <;> simp [hz, h]
      have hc1 := (Finset.card_le_card hcov_sdiff).trans (Finset.card_union_le _ _)
      have hc2 := Finset.card_le_card hsub_Pa
      have hc3 := (Finset.card_union_le G_tail (X_t + Y_t)).trans (Nat.add_le_add_left hXtYt_le _)
      omega
    have hJ₁G_le_real : (#(J₁ ∩ G) : ℝ) ≤ (#P_a : ℝ) + ((#G_tail : ℝ) + (#G_tail : ℝ) ^ 2) := by
      have hc : (#(J₁ ∩ G) : ℝ) ≤ ((#P_a + (#G_tail + #G_tail ^ 2) : ℕ) : ℝ) := by
        exact_mod_cast hJ₁G_le_nat
      push_cast at hc; exact hc
    dsimp [c_P]; linarith
  -- 6. Essential binary representations `P_a ⊆ 2 • A₁ \ 2 • (A₁.erase (e j : ℤ))`
  · have hXc_mod : ∀ z ∈ X_c, z ≡ (e j : ℤ) + (shiftBase 2 : ℤ) + 1 [ZMOD (q j : ℤ)] := by
      intro z hz; obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hz; exact (hxy_c n hn).2.2.2.1
    have hXt_mod : ∀ z ∈ X_t, z ≡ (e j : ℤ) + (shiftBase 2 : ℤ) + 2 [ZMOD (q j : ℤ)] := by
      intro z hz; obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hz; exact (hxy_t n hn).2.2.2.1
    have hYc_mod : ∀ z ∈ Y_c, z ≡ (e j : ℤ) + (shiftBase 2 : ℤ) - 1 [ZMOD (q j : ℤ)] := by
      intro z hz; obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hz; exact (hxy_c n hn).2.2.2.2.1
    have hYt_mod : ∀ z ∈ Y_t, z ≡ (e j : ℤ) + (shiftBase 2 : ℤ) - 2 [ZMOD (q j : ℤ)] := by
      intro z hz; obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hz; exact (hxy_t n hn).2.2.2.2.1
    obtain ⟨⟨hej_A₁, hA₁_uniq⟩, hC_sub, hC_resRq, hC_modH, hC_subVX, hC_subUY⟩ :=
      orderTwo_complement_structure hbounds hL_pos hkN hj hA₀ hA₀_iso hr hEL_av
        hDo_sub hDo_av hHo_sub hHo_av hHo_mod hV_sub hV_av hV_mod hU_sub hU_av hU_mod
        hDr_sub hDr_mod hXc_sub hXc_mod hXt_sub hXt_mod hYc_sub hYc_mod hYt_sub hYt_mod hDXY_av
    intro n hn_Pa
    obtain ⟨hn_J₁G0, hn_not_XtYt⟩ := Finset.mem_sdiff.mp hn_Pa
    obtain ⟨hn_J₁, hn_G0⟩ := Finset.mem_inter.mp hn_J₁G0
    have hn_G : n ∈ G := hG0_sub_G hn_G0
    have hn_t : n ≡ t [ZMOD (q j : ℤ)] := (Finset.mem_filter.mp hn_G).2.1
    have hn_K : n ∈ windowK ρ L := hJ₀_sub_K (hJ₁_sub_J₀ hn_J₁)
    have hn_J : n ∈ windowJ ρ L := windowK_subset_windowJ hρ_pos.le hL_pos.le hn_K
    have hn_2A₁ : n ∈ 2 • A₁ := by
      rw [two_nsmul, show n = (e j : ℤ) + (n - (e j : ℤ)) by ring]
      have hd_A₁ : n - (e j : ℤ) ∈ A₁ := by
        have hd_Dr : n - (e j : ℤ) ∈ D_r := Finset.mem_image_of_mem _ hn_G0
        simp only [A₁, Finset.mem_union]; exact Or.inl (Or.inl (Or.inr hd_Dr))
      exact Finset.add_mem_add hej_A₁ hd_A₁
    refine Finset.mem_sdiff.mpr ⟨hn_2A₁, fun hn_erase ↦ ?_⟩
    let B : Finset ℤ := A₁.erase (e j : ℤ)
    let C_set : Finset ℤ := A₁ \ E_L
    rw [two_nsmul] at hn_erase
    obtain ⟨x, hxB, y, hyB, hxy_eq⟩ := Finset.mem_add.mp hn_erase
    have hxA₁ : x ∈ A₁ := Finset.mem_of_mem_erase hxB
    have hyA₁ : y ∈ A₁ := Finset.mem_of_mem_erase hyB
    have hxC : x ∈ C_set := by
      refine Finset.mem_sdiff.mpr ⟨hxA₁, fun hxE ↦ ?_⟩
      by_cases hyE : y ∈ E_L
      · apply hEL_sep C_set hC_sub hC_resRq 2 (by decide) n hn_K hn_t
        rw [Nat.sub_self, zero_nsmul, two_nsmul, ← hxy_eq, ← add_zero (x + y)]
        exact Finset.add_mem_add (Finset.add_mem_add hxE hyE) Finset.zero_mem_zero
      · apply hEL_sep C_set hC_sub hC_resRq 1 (by decide) n hn_K hn_t
        rw [show 2 - 1 = 1 by rfl, one_nsmul, one_nsmul, ← hxy_eq]
        exact Finset.add_mem_add hxE (Finset.mem_sdiff.mpr ⟨hyA₁, hyE⟩)
    have hyC : y ∈ C_set := by
      refine Finset.mem_sdiff.mpr ⟨hyA₁, fun hyE ↦ ?_⟩
      apply hEL_sep C_set hC_sub hC_resRq 1 (by decide) n hn_K hn_t
      rw [show 2 - 1 = 1 by rfl, one_nsmul, one_nsmul, ← hxy_eq, add_comm x y]
      exact Finset.add_mem_add hyE hxC
    let yv : Fin 2 → ℤ := fun i ↦ if i = 0 then x else y
    have hyv_C : ∀ i : Fin 2, yv i ∈ C_set := fun i ↦ by dsimp [yv]; split_ifs <;> assumption
    have hyv_B : ∀ i : Fin 2, yv i ∈ B := fun i ↦ by dsimp [yv]; split_ifs <;> assumption
    have hyv_sum : ∑ i : Fin 2, yv i = n := by rw [Fin.sum_univ_two]; exact hxy_eq
    have hd_ex : ∀ i : Fin 2, ∃ d ∈ insert 0 (blockSet 2 b),
        yv i ∈ if d = 0 then intInterval 0 (paramTau ρ * L)
          else blockIntInterval 2 b ρ L d := fun i ↦ by
      rcases Finset.mem_union.mp (hC_sub (hyv_C i)) with hi0 | hid
      · exact ⟨0, Finset.mem_insert_self 0 _, by simp [hi0]⟩
      · obtain ⟨d, hd_mem, hid_int⟩ := Finset.mem_biUnion.mp hid
        have hd_ne0 : d ≠ 0 := (le_blockH_of_mem_blockSet le_rfl hfb.1 hd_mem).1.ne'
        exact ⟨d, Finset.mem_insert_of_mem hd_mem, by simp [hd_ne0, hid_int]⟩
    choose d hd_mem hd_int using hd_ex
    have hd_sum : ∑ i : Fin 2, d i = blockZ 2 b :=
      ((lem32_int le_rfl hfb.1 hρ_pos hfb.2.2.1 hL_pos).2.2 d yv hd_mem hd_int
        (hyv_sum ▸ hn_J)).1
    rcases lem31_sum_cases le_rfl hfb.1 hd_mem hd_sum yv with
      ⟨ν₀, _, hd_H, hsum_split⟩ | ⟨νC, νO, hd_C, hd_O, _, _, _, hsum_split⟩
    · let ν₁ : Fin 2 := if ν₀ = 0 then 1 else 0
      have hν1_ne : ν₁ ≠ ν₀ := by dsimp [ν₁]; split_ifs with h0 <;> [rw [h0]; skip] <;> omega
      have hpair_sum : yv ν₀ + yv ν₁ = n := by
        rw [← hyv_sum, Fin.sum_univ_two]
        dsimp [ν₁]; split_ifs with h0
        · rw [h0]
        · have h1 : ν₀ = 1 := by omega
          rw [h1, add_comm]
      have hH_ne0 : blockH 2 b ≠ 0 :=
        (le_blockH_of_mem_blockSet le_rfl hfb.1 (mem_blockSet.mpr (Or.inl rfl))).1.ne'
      have hyv1_BH : yv ν₁ ∈ blockIntInterval 2 b ρ L (blockH 2 b) := by
        have h1 := hd_int ν₁
        rwa [hd_H ν₁ hν1_ne, ite_eq_right_iff.mpr fun h0 ↦ (hH_ne0 h0).elim] at h1
      have hyv1_r : yv ν₁ ≡ r [ZMOD (q j : ℤ)] :=
        hC_modH (yv ν₁) (Finset.mem_inter.mpr ⟨hyv_C ν₁, hyv1_BH⟩)
      have hyv0_ej : yv ν₀ ≡ (e j : ℤ) [ZMOD (q j : ℤ)] := by
        have htot : yv ν₀ + yv ν₁ ≡ (e j : ℤ) + r [ZMOD (q j : ℤ)] :=
          (hpair_sum ▸ hn_t).trans ht
        simpa only [add_sub_cancel_right] using htot.sub hyv1_r
      obtain ⟨hyv0_ne, hyv0_A₁⟩ := Finset.mem_erase.mp (hyv_B ν₀)
      exact hyv0_ne (hA₁_uniq (yv ν₀) hyv0_A₁ hyv0_ej)
    · have hC_ne0 : blockC 2 b ≠ 0 := (lem31 le_rfl hfb.1).1.1.ne'
      have hO_ne0 : blockO 2 b 0 ≠ 0 :=
        (le_blockH_of_mem_blockSet le_rfl hfb.1
          (mem_blockSet.mpr (Or.inr (Or.inr ⟨0, by decide, rfl⟩)))).1.ne'
      let i₀ : Fin (2 - 1) := ⟨0, by decide⟩
      let x' : ℤ := yv νC
      let y' : ℤ := yv (νO i₀)
      have hx'y'_eq : x' + y' = n := by
        have hs1 : ∑ i : Fin (2 - 1), yv (νO i) = y' := Fin.sum_univ_one _
        rw [← hyv_sum, hsum_split, hs1]
      have hx'_BC : x' ∈ blockIntInterval 2 b ρ L (blockC 2 b) := by
        have h1 := hd_int νC
        rwa [hd_C, ite_eq_right_iff.mpr fun h0 ↦ (hC_ne0 h0).elim] at h1
      have hy'_BO : y' ∈ blockIntInterval 2 b ρ L (blockO 2 b 0) := by
        have h1 := hd_int (νO i₀)
        rwa [hd_O i₀, ite_eq_right_iff.mpr fun h0 ↦ (hO_ne0 h0).elim] at h1
      have hx'_VX : x' ∈ V ∪ X_c ∪ X_t := hC_subVX (Finset.mem_inter.mpr ⟨hyv_C νC, hx'_BC⟩)
      have hy'_UY : y' ∈ U_0 ∪ Y_c ∪ Y_t :=
        hC_subUY (Finset.mem_inter.mpr ⟨hyv_C (νO i₀), hy'_BO⟩)
      have huv_eq : ∀ {u v : ℤ}, 0 ≤ u → u ≤ 2 → 0 ≤ v → v ≤ 2 →
          x' ≡ (e j : ℤ) + (shiftBase 2 : ℤ) + u [ZMOD (q j : ℤ)] →
          y' ≡ (e j : ℤ) + (shiftBase 2 : ℤ) - v [ZMOD (q j : ℤ)] → u = v := by
        intro u v hu0 hu2 hv0 hv2 hxm hym
        by_contra huv
        have hsum_uv : x' + y' ≡ t + (u - v) [ZMOD (q j : ℤ)] := by
          have h1 := hxm.add hym
          have h2 : (e j : ℤ) + (shiftBase 2 : ℤ) + u + ((e j : ℤ) + (shiftBase 2 : ℤ) - v) =
              2 * (e j : ℤ) + 2 * (shiftBase 2 : ℤ) + (u - v) := by ring
          rw [h2] at h1
          exact h1.trans (ht_2ej.symm.add_right (u - v))
        exact not_modEq_self_of_modEq_add hsum_uv (sub_ne_zero.mpr huv) (by omega)
          (hx'y'_eq ▸ hn_t)
      have hx'_cases : (x' ∈ V ∧ x' ≡ (e j : ℤ) + (shiftBase 2 : ℤ) + 0 [ZMOD (q j : ℤ)]) ∨
          (x' ∈ X_c ∧ x' ≡ (e j : ℤ) + (shiftBase 2 : ℤ) + 1 [ZMOD (q j : ℤ)]) ∨
          (x' ∈ X_t ∧ x' ≡ (e j : ℤ) + (shiftBase 2 : ℤ) + 2 [ZMOD (q j : ℤ)]) := by
        rcases Finset.mem_union.mp hx'_VX with hxVX0 | hxXt
        · rcases Finset.mem_union.mp hxVX0 with hxV | hxXc
          · exact Or.inl ⟨hxV, by simpa using hV_mod x' hxV⟩
          · exact Or.inr (Or.inl ⟨hxXc, hXc_mod x' hxXc⟩)
        · exact Or.inr (Or.inr ⟨hxXt, hXt_mod x' hxXt⟩)
      have hy'_cases : (y' ∈ U_0 ∧ y' ≡ (e j : ℤ) + (shiftBase 2 : ℤ) - 0 [ZMOD (q j : ℤ)]) ∨
          (y' ∈ Y_c ∧ y' ≡ (e j : ℤ) + (shiftBase 2 : ℤ) - 1 [ZMOD (q j : ℤ)]) ∨
          (y' ∈ Y_t ∧ y' ≡ (e j : ℤ) + (shiftBase 2 : ℤ) - 2 [ZMOD (q j : ℤ)]) := by
        rcases Finset.mem_union.mp hy'_UY with hyUY0 | hyYt
        · rcases Finset.mem_union.mp hyUY0 with hyU | hyYc
          · exact Or.inl ⟨hyU, by simpa using hU_mod y' hyU⟩
          · exact Or.inr (Or.inl ⟨hyYc, hYc_mod y' hyYc⟩)
        · exact Or.inr (Or.inr ⟨hyYt, hYt_mod y' hyYt⟩)
      rcases hx'_cases with ⟨hxV, hxm⟩ | ⟨hxXc, hxm⟩ | ⟨hxXt, hxm⟩ <;>
        rcases hy'_cases with ⟨hyU, hym⟩ | ⟨hyYc, hym⟩ | ⟨hyYt, hym⟩
      · exact Finset.disjoint_left.mp hdisj_J₁_VU hn_J₁ (hx'y'_eq ▸ Finset.add_mem_add hxV hyU)
      · exact absurd (huv_eq (by decide) (by decide) (by decide) (by decide) hxm hym) (by decide)
      · exact absurd (huv_eq (by decide) (by decide) (by decide) (by decide) hxm hym) (by decide)
      · exact absurd (huv_eq (by decide) (by decide) (by decide) (by decide) hxm hym) (by decide)
      · exact Finset.disjoint_left.mp hdisj_XcYc_G (hx'y'_eq ▸ Finset.add_mem_add hxXc hyYc) hn_G
      · exact absurd (huv_eq (by decide) (by decide) (by decide) (by decide) hxm hym) (by decide)
      · exact absurd (huv_eq (by decide) (by decide) (by decide) (by decide) hxm hym) (by decide)
      · exact absurd (huv_eq (by decide) (by decide) (by decide) (by decide) hxm hym) (by decide)
      · exact hn_not_XtYt (hx'y'_eq ▸ Finset.add_mem_add hxXt hyYt)

end Papers.arxiv_2609_38865

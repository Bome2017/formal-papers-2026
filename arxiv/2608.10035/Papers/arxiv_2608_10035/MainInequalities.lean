module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Tărnăuceanu, "Two new functions
   related to the sum of element orders of a finite group", arXiv:2608.10035,
   https://arxiv.org/abs/2608.10035, DOI: https://doi.org/10.1142/s0219498828500314. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_10035.Defs
public import Papers.arxiv_2608_10035.BreakingPoint
public import PaperLib.GroupTheory.Solvable.DerivedLength
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

import PaperLib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Inequalities, Metabelian Bounds, and Concrete Examples

Formalization of Theorem 1.1, Corollary 1.2, the coset decomposition and sandwich bounds (eqs.
(5)–(6)), and the concrete examples $(C_p \times C_p, C_p \times 0)$, $(D_8, Z(D_8))$, and
$(Q_8, Z(Q_8))$ from Marius Tărnăuceanu, *"Two new functions related to the sum of element orders
of a finite group"* (`arXiv:2608.10035`, 2026), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_10035.elementOrderSum_eq_add_sum_cosets`: coset decomposition of
  $\psi(G)$ into $\psi(H)$ plus coset sums over non-trivial cosets (eq. (5)).
* `Papers.arxiv_2608_10035.coset_orderOf_sum_bounds`: min/max and quotient-order sandwich
  bounds on each non-trivial coset sum (eq. (6)).
* `Papers.arxiv_2608_10035.card_mul_quotient_sub_one_le_elementOrderSum_sub`,
  `Papers.arxiv_2608_10035.elementOrderSum_sub_le_card_sq_mul_quotient_sub_one`,
  `Papers.arxiv_2608_10035.elementOrderSum_sub_eq_lower_iff`,
  `Papers.arxiv_2608_10035.elementOrderSum_sub_eq_upper_iff`: integer sandwich inequalities
  for $\psi(G) - \psi(H)$ and their equality characterizations.
* `Papers.arxiv_2608_10035.theorem_1_1_relAvgElementOrder_ge`,
  `Papers.arxiv_2608_10035.theorem_1_1_relQuadNormElementOrderSum_le`,
  `Papers.arxiv_2608_10035.theorem_1_1_relAvgElementOrder_eq_iff`,
  `Papers.arxiv_2608_10035.theorem_1_1_relQuadNormElementOrderSum_eq_iff`,
  `Papers.arxiv_2608_10035.theorem_1_1`: **Theorem 1.1** (inequalities (1) and (2) and both
  equality characterizations).
* `Papers.arxiv_2608_10035.elementOrderSum_bounds_of_normal`,
  `Papers.arxiv_2608_10035.elementOrderSum_eq_lower_bound_iff`,
  `Papers.arxiv_2608_10035.elementOrderSum_eq_upper_bound_iff`,
  `Papers.arxiv_2608_10035.corollary_1_2`: **Corollary 1.2** and general normal-subgroup
  element-order-sum bounds with equality criteria.
* `Papers.arxiv_2608_10035.example_elemAbelian_pair_isEqualOrderPair_and_isIsolated`,
  `Papers.arxiv_2608_10035.example_dihedral8_center_isEqualOrderPair_and_not_isIsolated`,
  `Papers.arxiv_2608_10035.example_quaternion8_center_isEqualOrderPair_not_isIsolated_and_eq_two`,
  `Papers.arxiv_2608_10035.corollary_1_2_dihedral6_witness`: concrete examples from Section 2
  and a non-abelian metabelian witness for Corollary 1.2.

## Source correspondence

* `paper.tex`, Section 1 (Theorem 1.1, lines 79–88; Corollary 1.2,
  lines 95–100) and Section 2 (examples at line 158; proofs of Theorem 1.1 and Corollary 1.2,
  lines 212–267).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_10035

/-! ### 1. Private Helpers -/

section Helpers

private lemma natCard_eq_mul_quotient {G : Type*} [Group G]
    (H : Subgroup G) :
    Nat.card G = Nat.card H * Nat.card (G ⧸ H) := by
  have hmul := H.card_mul_index
  have hidx : H.index = Nat.card (G ⧸ H) := Subgroup.index_eq_card H
  rw [← hidx, hmul]

private lemma one_lt_natCard_quotient_of_ne_top {G : Type*} [Group G] [Finite G]
    {H : Subgroup G} (htop : H ≠ ⊤) :
    1 < Nat.card (G ⧸ H) := by
  have hidx : H.index = Nat.card (G ⧸ H) := Subgroup.index_eq_card H
  rw [← hidx]
  have hpos : 0 < H.index := Nat.pos_of_ne_zero H.index_ne_zero_of_finite
  have hne1 : H.index ≠ 1 := fun h1 ↦ htop (Subgroup.index_eq_one.mp h1)
  omega

private lemma one_le_elementOrderSum {M : Type*} [Monoid M] [Finite M] :
    1 ≤ Monoid.elementOrderSum M :=
  Monoid.elementOrderSum_pos M

private lemma quotient_orderOf_sum_erase_one {G : Type*} [Group G]
    (H : Subgroup G) [H.Normal] [Fintype (G ⧸ H)] [DecidableEq (G ⧸ H)] :
    ∑ q ∈ Finset.univ.erase (1 : G ⧸ H), orderOf q =
      Monoid.elementOrderSum (G ⧸ H) - 1 := by
  have hsum : Monoid.elementOrderSum (G ⧸ H) = ∑ q : G ⧸ H, orderOf q :=
    Monoid.elementOrderSum_eq_sum (G ⧸ H)
  have hsplit :
      orderOf (1 : G ⧸ H) + ∑ q ∈ Finset.univ.erase (1 : G ⧸ H), orderOf q =
        ∑ q : G ⧸ H, orderOf q :=
    Finset.add_sum_erase Finset.univ (fun q : G ⧸ H ↦ orderOf q) (Finset.mem_univ 1)
  rw [orderOf_one] at hsplit
  omega

private lemma orderOf_quotientMk_le_orderOf {G : Type*} [Group G] [Finite G]
    (H : Subgroup G) [H.Normal] (x : G) :
    orderOf (x : G ⧸ H) ≤ orderOf x := by
  rw [← Subgroup.relOrder_eq_orderOf_quotientMk H x]
  exact Subgroup.relOrder_le_orderOf_of_finite H x

private lemma satisfiesQuotientOrderEq_imp_isEqualOrderPair {G : Type*} [Group G]
    {H : Subgroup G} [H.Normal]
    (h3 : ∀ x : G, x ∉ H → orderOf x = orderOf (x : G ⧸ H)) :
    IsEqualOrderPair H := by
  rw [isEqualOrderPair_iff]
  intro x hx h hh
  have hxh : x * h ∉ H := fun hmem ↦ hx (by
    have := H.mul_mem hmem (H.inv_mem hh)
    simpa using this)
  have hq : ((x * h : G) : G ⧸ H) = (x : G ⧸ H) := by
    rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff h).mpr hh, mul_one]
  rw [h3 (x * h) hxh, hq, ← h3 x hx]

private lemma sum_eq_sum_iff_forall_eq_of_le {ι : Type*} (s : Finset ι) (f g : ι → ℕ)
    (hle : ∀ i ∈ s, f i ≤ g i) :
    ∑ i ∈ s, f i = ∑ i ∈ s, g i ↔ ∀ i ∈ s, f i = g i := by
  constructor
  · intro heq i hi
    by_contra hne
    have hlt : f i < g i := lt_of_le_of_ne (hle i hi) hne
    have hsumlt : ∑ j ∈ s, f j < ∑ j ∈ s, g j :=
      Finset.sum_lt_sum hle ⟨i, hi, hlt⟩
    exact hsumlt.ne heq
  · intro hall
    exact Finset.sum_congr rfl hall

end Helpers

/-! ### 2. Coset Decomposition and Sandwich Bounds (Equations (5) and (6)) -/

section CosetDecomposition

variable {G : Type*} [Group G]

/-- For a finite group $G$ and normal subgroup $H \unlhd G$, every element $x \in G$ satisfies
$o(x) \le o(xH) |H|$. -/
theorem orderOf_le_orderOf_quotientMk_mul_card [Finite G] (H : Subgroup G) [H.Normal] (x : G) :
    orderOf x ≤ orderOf (x : G ⧸ H) * Nat.card H := by
  have hrel := Subgroup.relOrder_mul_natCard_zpowers_inf H x
  rw [Subgroup.relOrder_eq_orderOf_quotientMk H x] at hrel
  rw [← hrel]
  exact Nat.mul_le_mul_left _
    (Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le inf_le_right))

/-- **Coset decomposition (eq. (5))**: for a finite group $G$, normal subgroup $H \unlhd G$, and
any choice of coset representatives `rep : G ⧸ H → G`,
$\psi(G) = \psi(H) + \sum_{q \ne 1} \sum_{h \in H} o(\mathrm{rep}(q) h)$. -/
theorem elementOrderSum_eq_add_sum_cosets [Finite G] (H : Subgroup G) [H.Normal]
    [Fintype (G ⧸ H)] [Fintype H] [DecidableEq (G ⧸ H)]
    (rep : G ⧸ H → G) (hrep : ∀ q : G ⧸ H, (rep q : G ⧸ H) = q) :
    Monoid.elementOrderSum G =
      Monoid.elementOrderSum H +
        ∑ q ∈ Finset.univ.erase (1 : G ⧸ H), ∑ h : H, orderOf (rep q * (h : G)) := by
  classical
  let _ := Fintype.ofFinite G
  let e : (G ⧸ H) × H ≃ G :=
    { toFun := fun p ↦ rep p.1 * (p.2 : G)
      invFun := fun g ↦
        ( (g : G ⧸ H),
          ⟨(rep (g : G ⧸ H))⁻¹ * g, by
            rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
              hrep (g : G ⧸ H), inv_mul_cancel]⟩ )
      left_inv := fun ⟨q, h⟩ ↦ by
        have hq : ((rep q * (h : G) : G) : G ⧸ H) = q := by
          rw [QuotientGroup.mk_mul, hrep q, (QuotientGroup.eq_one_iff (h : G)).mpr h.2, mul_one]
        apply Prod.ext
        · exact hq
        · apply Subtype.ext
          dsimp only
          rw [hq, inv_mul_cancel_left]
      right_inv := fun g ↦ mul_inv_cancel_left _ _ }
  have htotal :
      Monoid.elementOrderSum G = ∑ q : G ⧸ H, ∑ h : H, orderOf (rep q * (h : G)) := by
    rw [Monoid.elementOrderSum_eq_sum]
    calc ∑ g : G, orderOf g
        = ∑ p : (G ⧸ H) × H, orderOf (e p) := (Equiv.sum_comp e (fun g : G ↦ orderOf g)).symm
      _ = ∑ q : G ⧸ H, ∑ h : H, orderOf (rep q * (h : G)) := Fintype.sum_prod_type _
  have h1 : ∑ h : H, orderOf (rep 1 * (h : G)) = Monoid.elementOrderSum H := by
    have hrep1 : rep 1 ∈ H := (QuotientGroup.eq_one_iff (rep 1)).mp (hrep 1)
    let r1 : H := ⟨rep 1, hrep1⟩
    rw [Monoid.elementOrderSum_eq_sum]
    have hord : ∀ h : H, orderOf (rep 1 * (h : G)) = orderOf (r1 * h) := fun h ↦ by
      rw [← Subgroup.orderOf_coe (r1 * h)]
      rfl
    simp_rw [hord]
    exact Equiv.sum_comp (Equiv.mulLeft r1) (fun h : H ↦ orderOf h)
  rw [htotal, ← Finset.add_sum_erase Finset.univ
    (fun q : G ⧸ H ↦ ∑ h : H, orderOf (rep q * (h : G))) (Finset.mem_univ 1), h1]

/-- **Coset min/max and quotient-order sandwich bounds (eq. (6) per coset)**: on any coset $xH$,
if $y, z \in xH$ minimize and maximize the element order in $xH$, then
$o(xH) |H| \le o(y) |H| \le \sum_{h \in H} o(xh) \le o(z) |H| \le o(xH) |H|^2$. -/
theorem coset_orderOf_sum_bounds [Finite G] (H : Subgroup G) [H.Normal] [Fintype H] (x : G) :
    ∃ y z : H,
      orderOf (x : G ⧸ H) * Nat.card H ≤ orderOf (x * (y : G)) * Nat.card H ∧
      orderOf (x * (y : G)) * Nat.card H ≤ ∑ h : H, orderOf (x * (h : G)) ∧
      ∑ h : H, orderOf (x * (h : G)) ≤ orderOf (x * (z : G)) * Nat.card H ∧
      orderOf (x * (z : G)) * Nat.card H ≤ orderOf (x : G ⧸ H) * (Nat.card H) ^ 2 := by
  have hne : (Finset.univ : Finset H).Nonempty := ⟨1, Finset.mem_univ 1⟩
  obtain ⟨y, _, hymin⟩ :=
    Finset.exists_min_image Finset.univ (fun h : H ↦ orderOf (x * (h : G))) hne
  obtain ⟨z, _, hzmax⟩ :=
    Finset.exists_max_image Finset.univ (fun h : H ↦ orderOf (x * (h : G))) hne
  have hcardH : (Finset.univ : Finset H).card = Nat.card H := by
    rw [Finset.card_univ, Nat.card_eq_fintype_card]
  have hqy : ((x * (y : G) : G) : G ⧸ H) = (x : G ⧸ H) := by
    rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff (y : G)).mpr y.2, mul_one]
  have hqz : ((x * (z : G) : G) : G ⧸ H) = (x : G ⧸ H) := by
    rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff (z : G)).mpr z.2, mul_one]
  refine ⟨y, z, ?_, ?_, ?_, ?_⟩
  · have hle : orderOf (x : G ⧸ H) ≤ orderOf (x * (y : G)) := by
      rw [← hqy]
      exact orderOf_quotientMk_le_orderOf H (x * (y : G))
    exact Nat.mul_le_mul_right _ hle
  · calc orderOf (x * (y : G)) * Nat.card H
        = ∑ _h : H, orderOf (x * (y : G)) := by
          rw [Finset.sum_const, smul_eq_mul, hcardH, mul_comm]
      _ ≤ ∑ h : H, orderOf (x * (h : G)) :=
          Finset.sum_le_sum fun h _ ↦ hymin h (Finset.mem_univ h)
  · calc ∑ h : H, orderOf (x * (h : G))
        ≤ ∑ _h : H, orderOf (x * (z : G)) :=
          Finset.sum_le_sum fun h _ ↦ hzmax h (Finset.mem_univ h)
      _ = orderOf (x * (z : G)) * Nat.card H := by
          rw [Finset.sum_const, smul_eq_mul, hcardH, mul_comm]
  · have hle : orderOf (x * (z : G)) ≤ orderOf (x : G ⧸ H) * Nat.card H := by
      rw [← hqz]
      exact orderOf_le_orderOf_quotientMk_mul_card H (x * (z : G))
    calc orderOf (x * (z : G)) * Nat.card H
        ≤ (orderOf (x : G ⧸ H) * Nat.card H) * Nat.card H := Nat.mul_le_mul_right _ hle
      _ = orderOf (x : G ⧸ H) * (Nat.card H) ^ 2 := by ring

/-- Lower sandwich bound for $\psi(G) - \psi(H)$ (from eq. (6)):
$|H| (\psi(G/H) - 1) \le \psi(G) - \psi(H)$. -/
theorem card_mul_quotient_sub_one_le_elementOrderSum_sub [Finite G]
    (H : Subgroup G) [H.Normal] :
    Nat.card H * (Monoid.elementOrderSum (G ⧸ H) - 1) ≤
      Monoid.elementOrderSum G - Monoid.elementOrderSum H :=
  Subgroup.card_mul_quotient_sub_one_le_elementOrderSum_sub

/-- Upper sandwich bound for $\psi(G) - \psi(H)$ (from eq. (6)):
$\psi(G) - \psi(H) \le |H|^2 (\psi(G/H) - 1)$. -/
theorem elementOrderSum_sub_le_card_sq_mul_quotient_sub_one [Finite G]
    (H : Subgroup G) [H.Normal] :
    Monoid.elementOrderSum G - Monoid.elementOrderSum H ≤
      (Nat.card H) ^ 2 * (Monoid.elementOrderSum (G ⧸ H) - 1) := by
  classical
  let _ := Fintype.ofFinite G
  let _ := Fintype.ofFinite (G ⧸ H)
  let _ := Fintype.ofFinite H
  let rep : G ⧸ H → G := fun q ↦ Quotient.out q
  have hrep : ∀ q : G ⧸ H, (rep q : G ⧸ H) = q := fun q ↦ Quotient.out_eq q
  have hdecomp := elementOrderSum_eq_add_sum_cosets H rep hrep
  have hsub : Monoid.elementOrderSum G - Monoid.elementOrderSum H =
      ∑ q ∈ Finset.univ.erase (1 : G ⧸ H), ∑ h : H, orderOf (rep q * (h : G)) := by
    omega
  rw [hsub, ← quotient_orderOf_sum_erase_one H, Finset.mul_sum]
  refine Finset.sum_le_sum fun q _ ↦ ?_
  obtain ⟨_, _, _, _, h3, h4⟩ := coset_orderOf_sum_bounds H (rep q)
  have hle := le_trans h3 h4
  rwa [hrep q, mul_comm] at hle

/-- Equality in the lower sandwich bound holds if and only if $(G, H)$ is an equal order pair
with $H$ an isolated subgroup. -/
theorem elementOrderSum_sub_eq_lower_iff [Finite G] (H : Subgroup G) [H.Normal] :
    Monoid.elementOrderSum G - Monoid.elementOrderSum H =
      Nat.card H * (Monoid.elementOrderSum (G ⧸ H) - 1) ↔
      IsEqualOrderPair H ∧ H.IsIsolated := by
  rw [Subgroup.elementOrderSum_sub_eq_card_mul_quotient_sub_one_iff,
    ← Subgroup.isIsolated_iff_inf_eq_bot_of_notMem]
  refine ⟨fun hiso ↦ ⟨?_, hiso⟩, fun h ↦ h.2⟩
  exact satisfiesQuotientOrderEq_imp_isEqualOrderPair
    ((satisfiesQuotientOrderEq_iff_isIsolated H).mpr hiso)

/-- Equality in the upper sandwich bound holds if and only if $(G, H)$ is an equal order pair
satisfying equation (4), $o(x) = o(xH) |H|$ for all $x \notin H$. -/
theorem elementOrderSum_sub_eq_upper_iff [Finite G] (H : Subgroup G) [H.Normal] :
    Monoid.elementOrderSum G - Monoid.elementOrderSum H =
      (Nat.card H) ^ 2 * (Monoid.elementOrderSum (G ⧸ H) - 1) ↔
      IsEqualOrderPair H ∧ ∀ x : G, x ∉ H → orderOf x = orderOf (x : G ⧸ H) * Nat.card H := by
  classical
  let _ := Fintype.ofFinite G
  let _ := Fintype.ofFinite (G ⧸ H)
  let _ := Fintype.ofFinite H
  let rep : G ⧸ H → G := fun q ↦ Quotient.out q
  have hrep : ∀ q : G ⧸ H, (rep q : G ⧸ H) = q := fun q ↦ Quotient.out_eq q
  have hdecomp := elementOrderSum_eq_add_sum_cosets H rep hrep
  have hsub : Monoid.elementOrderSum G - Monoid.elementOrderSum H =
      ∑ q ∈ Finset.univ.erase (1 : G ⧸ H), ∑ h : H, orderOf (rep q * (h : G)) := by
    omega
  have hcardH : (Finset.univ : Finset H).card = Nat.card H := by
    rw [Finset.card_univ, Nat.card_eq_fintype_card]
  have hupper_coset : ∀ q : G ⧸ H,
      ∑ h : H, orderOf (rep q * (h : G)) ≤ (Nat.card H) ^ 2 * orderOf q := fun q ↦ by
    obtain ⟨_, _, _, _, h3, h4⟩ := coset_orderOf_sum_bounds H (rep q)
    have hle := le_trans h3 h4
    rwa [hrep q, mul_comm] at hle
  have hrhs : (Nat.card H) ^ 2 * (Monoid.elementOrderSum (G ⧸ H) - 1) =
      ∑ q ∈ Finset.univ.erase (1 : G ⧸ H), (Nat.card H) ^ 2 * orderOf q := by
    rw [← quotient_orderOf_sum_erase_one H, Finset.mul_sum]
  rw [hsub, hrhs, sum_eq_sum_iff_forall_eq_of_le _ _ _ (fun q _ ↦ hupper_coset q)]
  constructor
  · intro hcoset
    have h4 : ∀ x : G, x ∉ H → orderOf x = orderOf (x : G ⧸ H) * Nat.card H := by
      intro x hx
      set q : G ⧸ H := (x : G ⧸ H)
      have hq1 : q ≠ 1 := fun h1 ↦ hx ((QuotientGroup.eq_one_iff x).mp h1)
      have hmem : q ∈ Finset.univ.erase (1 : G ⧸ H) :=
        Finset.mem_erase.mpr ⟨hq1, Finset.mem_univ q⟩
      have hsum_eq : ∑ h : H, orderOf (rep q * (h : G)) =
          ∑ _h : H, (orderOf q * Nat.card H) := by
        rw [hcoset q hmem, Finset.sum_const, smul_eq_mul, hcardH]
        ring
      have hle_each : ∀ h ∈ (Finset.univ : Finset H),
          orderOf (rep q * (h : G)) ≤ orderOf q * Nat.card H := fun h _ ↦ by
        have hqh : ((rep q * (h : G) : G) : G ⧸ H) = q := by
          rw [QuotientGroup.mk_mul, hrep q, (QuotientGroup.eq_one_iff (h : G)).mpr h.2, mul_one]
        have hle := orderOf_le_orderOf_quotientMk_mul_card H (rep q * (h : G))
        rwa [hqh] at hle
      have hall := (sum_eq_sum_iff_forall_eq_of_le Finset.univ _ _ hle_each).mp hsum_eq
      let k : H := ⟨(rep q)⁻¹ * x, by
        rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hrep q]
        exact inv_mul_cancel q⟩
      have hkx : rep q * (k : G) = x := mul_inv_cancel_left (rep q) x
      have hk_eq := hall k (Finset.mem_univ k)
      rwa [hkx] at hk_eq
    exact ⟨satisfiesEqFour_imp_isEqualOrderPair h4, h4⟩
  · rintro ⟨_, h4⟩ q hq
    have hq1 : q ≠ 1 := (Finset.mem_erase.mp hq).1
    have hterm : ∀ h : H, orderOf (rep q * (h : G)) = orderOf q * Nat.card H := fun h ↦ by
      have hqh : ((rep q * (h : G) : G) : G ⧸ H) = q := by
        rw [QuotientGroup.mk_mul, hrep q, (QuotientGroup.eq_one_iff (h : G)).mpr h.2, mul_one]
      have hnot : rep q * (h : G) ∉ H := fun hmem ↦
        hq1 (hqh.symm.trans ((QuotientGroup.eq_one_iff _).mpr hmem))
      rw [h4 _ hnot, hqh]
    simp_rw [hterm]
    rw [Finset.sum_const, smul_eq_mul, hcardH]
    ring

end CosetDecomposition

/-! ### 3. Theorem 1.1 -/

section Theorem11

variable {G : Type*} [Group G]

private lemma relAvgElementOrder_sub_eq_mul {H : Subgroup G} :
    ((Nat.card G : ℚ) - (Nat.card H : ℚ)) =
      (Nat.card H : ℚ) * ((Nat.card (G ⧸ H) : ℚ) - 1) := by
  have hcard := natCard_eq_mul_quotient H
  have hcast : (Nat.card G : ℚ) = (Nat.card H : ℚ) * (Nat.card (G ⧸ H) : ℚ) := by
    exact_mod_cast hcard
  rw [hcast]
  ring

private lemma relQuad_sub_eq_mul {H : Subgroup G} :
    ((Nat.card G : ℚ) ^ 2 - (Nat.card H : ℚ) ^ 2) =
      (Nat.card H : ℚ) ^ 2 * ((Nat.card (G ⧸ H) : ℚ) ^ 2 - 1) := by
  have hcard := natCard_eq_mul_quotient H
  have hcast : (Nat.card G : ℚ) = (Nat.card H : ℚ) * (Nat.card (G ⧸ H) : ℚ) := by
    exact_mod_cast hcard
  rw [hcast]
  ring

private lemma relAvgElementOrder_ge_iff_nat [Finite G] {H : Subgroup G} [H.Normal]
    (htop : H ≠ ⊤) :
    relAvgElementOrder (G ⧸ H) ⊥ ≤ relAvgElementOrder G H ↔
      Nat.card H * (Monoid.elementOrderSum (G ⧸ H) - 1) ≤
        Monoid.elementOrderSum G - Monoid.elementOrderSum H := by
  rw [relAvgElementOrder_bot, relAvgElementOrder_eq, relAvgElementOrder_sub_eq_mul]
  have hHpos : (0 : ℚ) < Nat.card H := by exact_mod_cast (Nat.card_pos (α := H))
  have hQgt : (1 : ℚ) < Nat.card (G ⧸ H) := by
    exact_mod_cast one_lt_natCard_quotient_of_ne_top htop
  have hQsub : (0 : ℚ) < (Nat.card (G ⧸ H) : ℚ) - 1 := sub_pos.mpr hQgt
  have hsum_le : Monoid.elementOrderSum H ≤ Monoid.elementOrderSum G :=
    Monoid.elementOrderSum_le_of_subgroup H
  have h1le : 1 ≤ Monoid.elementOrderSum (G ⧸ H) := one_le_elementOrderSum
  have hdiv :
      ((Monoid.elementOrderSum (G ⧸ H) : ℚ) - 1) / ((Nat.card (G ⧸ H) : ℚ) - 1) ≤
        ((Monoid.elementOrderSum G : ℚ) - (Monoid.elementOrderSum H : ℚ)) /
          ((Nat.card H : ℚ) * ((Nat.card (G ⧸ H) : ℚ) - 1)) ↔
      (Nat.card H : ℚ) * ((Monoid.elementOrderSum (G ⧸ H) : ℚ) - 1) ≤
        (Monoid.elementOrderSum G : ℚ) - (Monoid.elementOrderSum H : ℚ) := by
    rw [div_le_div_iff₀ hQsub (mul_pos hHpos hQsub)]
    constructor
    · intro h
      nlinarith
    · intro h
      nlinarith
  rw [hdiv]
  have hcast1 : ((Nat.card H * (Monoid.elementOrderSum (G ⧸ H) - 1) : ℕ) : ℚ) =
      (Nat.card H : ℚ) * ((Monoid.elementOrderSum (G ⧸ H) : ℚ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub h1le, Nat.cast_one]
  have hcast2 : ((Monoid.elementOrderSum G - Monoid.elementOrderSum H : ℕ) : ℚ) =
      (Monoid.elementOrderSum G : ℚ) - (Monoid.elementOrderSum H : ℚ) := by
    rw [Nat.cast_sub hsum_le]
  rw [← hcast1, ← hcast2, Nat.cast_le]

private lemma relAvgElementOrder_eq_iff_nat [Finite G] {H : Subgroup G} [H.Normal]
    (htop : H ≠ ⊤) :
    relAvgElementOrder G H = relAvgElementOrder (G ⧸ H) ⊥ ↔
      Monoid.elementOrderSum G - Monoid.elementOrderSum H =
        Nat.card H * (Monoid.elementOrderSum (G ⧸ H) - 1) := by
  rw [relAvgElementOrder_eq, relAvgElementOrder_bot, relAvgElementOrder_sub_eq_mul]
  have hHpos : (0 : ℚ) < Nat.card H := by exact_mod_cast (Nat.card_pos (α := H))
  have hQgt : (1 : ℚ) < Nat.card (G ⧸ H) := by
    exact_mod_cast one_lt_natCard_quotient_of_ne_top htop
  have hQsub : (0 : ℚ) < (Nat.card (G ⧸ H) : ℚ) - 1 := sub_pos.mpr hQgt
  have hsum_le : Monoid.elementOrderSum H ≤ Monoid.elementOrderSum G :=
    Monoid.elementOrderSum_le_of_subgroup H
  have h1le : 1 ≤ Monoid.elementOrderSum (G ⧸ H) := one_le_elementOrderSum
  have hdiv :
      ((Monoid.elementOrderSum G : ℚ) - (Monoid.elementOrderSum H : ℚ)) /
          ((Nat.card H : ℚ) * ((Nat.card (G ⧸ H) : ℚ) - 1)) =
        ((Monoid.elementOrderSum (G ⧸ H) : ℚ) - 1) / ((Nat.card (G ⧸ H) : ℚ) - 1) ↔
      (Monoid.elementOrderSum G : ℚ) - (Monoid.elementOrderSum H : ℚ) =
        (Nat.card H : ℚ) * ((Monoid.elementOrderSum (G ⧸ H) : ℚ) - 1) := by
    rw [div_eq_div_iff (mul_pos hHpos hQsub).ne' hQsub.ne']
    constructor
    · intro h
      have h' : ((Monoid.elementOrderSum G : ℚ) - (Monoid.elementOrderSum H : ℚ)) *
          ((Nat.card (G ⧸ H) : ℚ) - 1) =
          ((Nat.card H : ℚ) * ((Monoid.elementOrderSum (G ⧸ H) : ℚ) - 1)) *
            ((Nat.card (G ⧸ H) : ℚ) - 1) := by linarith
      exact mul_right_cancel₀ hQsub.ne' h'
    · intro h
      rw [h]
      ring
  rw [hdiv]
  have hcast1 : ((Nat.card H * (Monoid.elementOrderSum (G ⧸ H) - 1) : ℕ) : ℚ) =
      (Nat.card H : ℚ) * ((Monoid.elementOrderSum (G ⧸ H) : ℚ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub h1le, Nat.cast_one]
  have hcast2 : ((Monoid.elementOrderSum G - Monoid.elementOrderSum H : ℕ) : ℚ) =
      (Monoid.elementOrderSum G : ℚ) - (Monoid.elementOrderSum H : ℚ) := by
    rw [Nat.cast_sub hsum_le]
  rw [← hcast1, ← hcast2, Nat.cast_inj]

private lemma relQuadNormElementOrderSum_le_iff_nat [Finite G] {H : Subgroup G} [H.Normal]
    (htop : H ≠ ⊤) :
    relQuadNormElementOrderSum G H ≤ relQuadNormElementOrderSum (G ⧸ H) ⊥ ↔
      Monoid.elementOrderSum G - Monoid.elementOrderSum H ≤
        (Nat.card H) ^ 2 * (Monoid.elementOrderSum (G ⧸ H) - 1) := by
  rw [relQuadNormElementOrderSum_eq, relQuadNormElementOrderSum_bot, relQuad_sub_eq_mul]
  have hHpos : (0 : ℚ) < (Nat.card H : ℚ) ^ 2 := by
    have h1 : (0 : ℚ) < Nat.card H := by exact_mod_cast (Nat.card_pos (α := H))
    positivity
  have hQgt : (1 : ℚ) < Nat.card (G ⧸ H) := by
    exact_mod_cast one_lt_natCard_quotient_of_ne_top htop
  have hQsq : (0 : ℚ) < (Nat.card (G ⧸ H) : ℚ) ^ 2 - 1 := by nlinarith
  have hsum_le : Monoid.elementOrderSum H ≤ Monoid.elementOrderSum G :=
    Monoid.elementOrderSum_le_of_subgroup H
  have h1le : 1 ≤ Monoid.elementOrderSum (G ⧸ H) := one_le_elementOrderSum
  have hdiv :
      ((Monoid.elementOrderSum G : ℚ) - (Monoid.elementOrderSum H : ℚ)) /
          ((Nat.card H : ℚ) ^ 2 * ((Nat.card (G ⧸ H) : ℚ) ^ 2 - 1)) ≤
        ((Monoid.elementOrderSum (G ⧸ H) : ℚ) - 1) / ((Nat.card (G ⧸ H) : ℚ) ^ 2 - 1) ↔
      (Monoid.elementOrderSum G : ℚ) - (Monoid.elementOrderSum H : ℚ) ≤
        (Nat.card H : ℚ) ^ 2 * ((Monoid.elementOrderSum (G ⧸ H) : ℚ) - 1) := by
    rw [div_le_div_iff₀ (mul_pos hHpos hQsq) hQsq]
    constructor
    · intro h
      nlinarith
    · intro h
      nlinarith
  rw [hdiv]
  have hcast1 : (((Nat.card H) ^ 2 * (Monoid.elementOrderSum (G ⧸ H) - 1) : ℕ) : ℚ) =
      (Nat.card H : ℚ) ^ 2 * ((Monoid.elementOrderSum (G ⧸ H) : ℚ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub h1le, Nat.cast_one]
  have hcast2 : ((Monoid.elementOrderSum G - Monoid.elementOrderSum H : ℕ) : ℚ) =
      (Monoid.elementOrderSum G : ℚ) - (Monoid.elementOrderSum H : ℚ) := by
    rw [Nat.cast_sub hsum_le]
  rw [← hcast1, ← hcast2, Nat.cast_le]

private lemma relQuadNormElementOrderSum_eq_iff_nat [Finite G] {H : Subgroup G} [H.Normal]
    (htop : H ≠ ⊤) :
    relQuadNormElementOrderSum G H = relQuadNormElementOrderSum (G ⧸ H) ⊥ ↔
      Monoid.elementOrderSum G - Monoid.elementOrderSum H =
        (Nat.card H) ^ 2 * (Monoid.elementOrderSum (G ⧸ H) - 1) := by
  rw [relQuadNormElementOrderSum_eq, relQuadNormElementOrderSum_bot, relQuad_sub_eq_mul]
  have hHpos : (0 : ℚ) < (Nat.card H : ℚ) ^ 2 := by
    have h1 : (0 : ℚ) < Nat.card H := by exact_mod_cast (Nat.card_pos (α := H))
    positivity
  have hQgt : (1 : ℚ) < Nat.card (G ⧸ H) := by
    exact_mod_cast one_lt_natCard_quotient_of_ne_top htop
  have hQsq : (0 : ℚ) < (Nat.card (G ⧸ H) : ℚ) ^ 2 - 1 := by nlinarith
  have hsum_le : Monoid.elementOrderSum H ≤ Monoid.elementOrderSum G :=
    Monoid.elementOrderSum_le_of_subgroup H
  have h1le : 1 ≤ Monoid.elementOrderSum (G ⧸ H) := one_le_elementOrderSum
  have hdiv :
      ((Monoid.elementOrderSum G : ℚ) - (Monoid.elementOrderSum H : ℚ)) /
          ((Nat.card H : ℚ) ^ 2 * ((Nat.card (G ⧸ H) : ℚ) ^ 2 - 1)) =
        ((Monoid.elementOrderSum (G ⧸ H) : ℚ) - 1) / ((Nat.card (G ⧸ H) : ℚ) ^ 2 - 1) ↔
      (Monoid.elementOrderSum G : ℚ) - (Monoid.elementOrderSum H : ℚ) =
        (Nat.card H : ℚ) ^ 2 * ((Monoid.elementOrderSum (G ⧸ H) : ℚ) - 1) := by
    rw [div_eq_div_iff (mul_pos hHpos hQsq).ne' hQsq.ne']
    constructor
    · intro h
      have h' : ((Monoid.elementOrderSum G : ℚ) - (Monoid.elementOrderSum H : ℚ)) *
          ((Nat.card (G ⧸ H) : ℚ) ^ 2 - 1) =
          ((Nat.card H : ℚ) ^ 2 * ((Monoid.elementOrderSum (G ⧸ H) : ℚ) - 1)) *
            ((Nat.card (G ⧸ H) : ℚ) ^ 2 - 1) := by linarith
      exact mul_right_cancel₀ hQsq.ne' h'
    · intro h
      rw [h]
      ring
  rw [hdiv]
  have hcast1 : (((Nat.card H) ^ 2 * (Monoid.elementOrderSum (G ⧸ H) - 1) : ℕ) : ℚ) =
      (Nat.card H : ℚ) ^ 2 * ((Monoid.elementOrderSum (G ⧸ H) : ℚ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub h1le, Nat.cast_one]
  have hcast2 : ((Monoid.elementOrderSum G - Monoid.elementOrderSum H : ℕ) : ℚ) =
      (Monoid.elementOrderSum G : ℚ) - (Monoid.elementOrderSum H : ℚ) := by
    rw [Nat.cast_sub hsum_le]
  rw [← hcast1, ← hcast2, Nat.cast_inj]

/-- **Theorem 1.1, inequality (1)**: for any finite group $G$ and proper normal subgroup
$H \lhd G$, $o(G, H) \ge o(G/H, 1)$. -/
theorem theorem_1_1_relAvgElementOrder_ge [Finite G] {H : Subgroup G} [H.Normal]
    (htop : H ≠ ⊤) :
    relAvgElementOrder (G ⧸ H) ⊥ ≤ relAvgElementOrder G H :=
  (relAvgElementOrder_ge_iff_nat htop).mpr (card_mul_quotient_sub_one_le_elementOrderSum_sub H)

/-- **Theorem 1.1, inequality (2)**: for any finite group $G$ and proper normal subgroup
$H \lhd G$, $\psi''(G, H) \le \psi''(G/H, 1)$. -/
theorem theorem_1_1_relQuadNormElementOrderSum_le [Finite G] {H : Subgroup G} [H.Normal]
    (htop : H ≠ ⊤) :
    relQuadNormElementOrderSum G H ≤ relQuadNormElementOrderSum (G ⧸ H) ⊥ :=
  (relQuadNormElementOrderSum_le_iff_nat htop).mpr
    (elementOrderSum_sub_le_card_sq_mul_quotient_sub_one H)

/-- **Theorem 1.1, equality in (1)**: for a finite group $G$ and proper normal subgroup
$H \lhd G$, $o(G, H) = o(G/H, 1)$ if and only if $(G, H)$ is an equal order pair with $H$ an
isolated subgroup. -/
theorem theorem_1_1_relAvgElementOrder_eq_iff [Finite G] {H : Subgroup G} [H.Normal]
    (htop : H ≠ ⊤) :
    relAvgElementOrder G H = relAvgElementOrder (G ⧸ H) ⊥ ↔
      IsEqualOrderPair H ∧ H.IsIsolated :=
  (relAvgElementOrder_eq_iff_nat htop).trans (elementOrderSum_sub_eq_lower_iff H)

/-- **Theorem 1.1, equality in (2)**: for a finite group $G$ and proper non-trivial normal
subgroup $H \lhd G$, $\psi''(G, H) = \psi''(G/H, 1)$ if and only if either
$G \cong C_{p^n}$ ($p$ prime, $n \ge 2$) and $H = p^{n-i} G \cong C_{p^i}$ ($1 \le i < n$),
or $G \cong Q_{2^n}$ ($n \ge 3$) and $H = Z(G) \cong C_2$. -/
theorem theorem_1_1_relQuadNormElementOrderSum_eq_iff [Finite G] {H : Subgroup G} [H.Normal]
    (hbot : H ≠ ⊥) (htop : H ≠ ⊤) :
    relQuadNormElementOrderSum G H = relQuadNormElementOrderSum (G ⧸ H) ⊥ ↔
      (∃ p n i : ℕ, p.Prime ∧ 2 ≤ n ∧ 1 ≤ i ∧ i < n ∧
        Nonempty (G ≃* Multiplicative (ZMod (p ^ n))) ∧
        (H : Set G) = Set.range (fun g : G ↦ g ^ (p ^ (n - i))) ∧
        Nonempty (H ≃* Multiplicative (ZMod (p ^ i)))) ∨
      (∃ n : ℕ, 3 ≤ n ∧
        Nonempty (G ≃* QuaternionGroup (2 ^ (n - 2))) ∧
        H = Subgroup.center G ∧
        Nonempty (H ≃* Multiplicative (ZMod 2))) :=
  ((relQuadNormElementOrderSum_eq_iff_nat htop).trans
    (elementOrderSum_sub_eq_upper_iff H)).trans (lemma_2_2 hbot htop)

/-- **Theorem 1.1** of `arXiv:2608.10035`: combined statement of inequalities (1) and (2) and
both equality characterizations for a proper normal subgroup $H \lhd G$ of a finite group $G$. -/
theorem theorem_1_1 [Finite G] {H : Subgroup G} [H.Normal] (htop : H ≠ ⊤) :
    relAvgElementOrder (G ⧸ H) ⊥ ≤ relAvgElementOrder G H ∧
    relQuadNormElementOrderSum G H ≤ relQuadNormElementOrderSum (G ⧸ H) ⊥ ∧
    (H ≠ ⊥ →
      (relAvgElementOrder G H = relAvgElementOrder (G ⧸ H) ⊥ ↔
        IsEqualOrderPair H ∧ H.IsIsolated)) ∧
    (H ≠ ⊥ →
      (relQuadNormElementOrderSum G H = relQuadNormElementOrderSum (G ⧸ H) ⊥ ↔
        (∃ p n i : ℕ, p.Prime ∧ 2 ≤ n ∧ 1 ≤ i ∧ i < n ∧
          Nonempty (G ≃* Multiplicative (ZMod (p ^ n))) ∧
          (H : Set G) = Set.range (fun g : G ↦ g ^ (p ^ (n - i))) ∧
          Nonempty (H ≃* Multiplicative (ZMod (p ^ i)))) ∨
        (∃ n : ℕ, 3 ≤ n ∧
          Nonempty (G ≃* QuaternionGroup (2 ^ (n - 2))) ∧
          H = Subgroup.center G ∧
          Nonempty (H ≃* Multiplicative (ZMod 2))))) :=
  ⟨theorem_1_1_relAvgElementOrder_ge htop,
   theorem_1_1_relQuadNormElementOrderSum_le htop,
   fun _ ↦ theorem_1_1_relAvgElementOrder_eq_iff htop,
   fun hbot ↦ theorem_1_1_relQuadNormElementOrderSum_eq_iff hbot htop⟩

end Theorem11

/-! ### 4. General Normal-Subgroup Bounds and Corollary 1.2 -/

section Corollary12

variable {G : Type*} [Group G]

/-- Element-order-sum bounds for any normal subgroup $H \unlhd G$ of a finite group $G$:
$\psi(H) + |H|(\psi(G/H) - 1) \le \psi(G) \le \psi(H) + |H|^2 (\psi(G/H) - 1)$,
derived from Theorem 1.1 when $H \ne \top$ and holding with equality when $H = \top$. -/
theorem elementOrderSum_bounds_of_normal [Finite G] (H : Subgroup G) [H.Normal] :
    Monoid.elementOrderSum H + Nat.card H * (Monoid.elementOrderSum (G ⧸ H) - 1) ≤
      Monoid.elementOrderSum G ∧
    Monoid.elementOrderSum G ≤
      Monoid.elementOrderSum H + (Nat.card H) ^ 2 * (Monoid.elementOrderSum (G ⧸ H) - 1) := by
  by_cases htop : H = ⊤
  · subst htop
    have hsum : Monoid.elementOrderSum (⊤ : Subgroup G) = Monoid.elementOrderSum G :=
      Monoid.elementOrderSum_congr Subgroup.topEquiv
    have hq : Monoid.elementOrderSum (G ⧸ (⊤ : Subgroup G)) = 1 := by
      have hcard1 : Nat.card (G ⧸ (⊤ : Subgroup G)) = 1 := by
        rw [← Subgroup.index_eq_card, Subgroup.index_top]
      have hsub : Subsingleton (G ⧸ (⊤ : Subgroup G)) :=
        (Nat.card_eq_one_iff_unique.mp hcard1).1
      let _ : Unique (G ⧸ (⊤ : Subgroup G)) := Unique.mk' _
      rw [Monoid.elementOrderSum_eq_sum]
      simp [Subsingleton.elim (default : G ⧸ (⊤ : Subgroup G)) 1]
    rw [hsum, hq]
    omega
  · have hsum_le : Monoid.elementOrderSum H ≤ Monoid.elementOrderSum G :=
      Monoid.elementOrderSum_le_of_subgroup H
    have hlow := (relAvgElementOrder_ge_iff_nat htop).mp (theorem_1_1_relAvgElementOrder_ge htop)
    have hup := (relQuadNormElementOrderSum_le_iff_nat htop).mp
      (theorem_1_1_relQuadNormElementOrderSum_le htop)
    omega

/-- Equality in the lower element-order-sum bound holds if and only if $(G, H)$ is an equal
order pair with $H$ isolated. -/
theorem elementOrderSum_eq_lower_bound_iff [Finite G] (H : Subgroup G) [H.Normal] :
    Monoid.elementOrderSum G =
      Monoid.elementOrderSum H + Nat.card H * (Monoid.elementOrderSum (G ⧸ H) - 1) ↔
      IsEqualOrderPair H ∧ H.IsIsolated := by
  have hsum_le : Monoid.elementOrderSum H ≤ Monoid.elementOrderSum G :=
    Monoid.elementOrderSum_le_of_subgroup H
  rw [← elementOrderSum_sub_eq_lower_iff H]
  omega

/-- Equality in the upper element-order-sum bound holds if and only if $(G, H)$ is an equal
order pair satisfying equation (4). -/
theorem elementOrderSum_eq_upper_bound_iff [Finite G] (H : Subgroup G) [H.Normal] :
    Monoid.elementOrderSum G =
      Monoid.elementOrderSum H + (Nat.card H) ^ 2 * (Monoid.elementOrderSum (G ⧸ H) - 1) ↔
      IsEqualOrderPair H ∧ ∀ x : G, x ∉ H → orderOf x = orderOf (x : G ⧸ H) * Nat.card H := by
  have hsum_le : Monoid.elementOrderSum H ≤ Monoid.elementOrderSum G :=
    Monoid.elementOrderSum_le_of_subgroup H
  rw [← elementOrderSum_sub_eq_upper_iff H]
  omega

/-- **Corollary 1.2** of `arXiv:2608.10035` (general normal-subgroup form, matching the paper's
proof): for any finite group $G$ and normal subgroup $H \unlhd G$ (in particular, for any finite
metabelian group $G$ and abelian normal subgroup $H \unlhd G$ with $G/H$ abelian),
$\psi(H) + |H|(\psi(G/H) - 1) \le \psi(G) \le \psi(H) + |H|^2 (\psi(G/H) - 1)$. -/
theorem corollary_1_2 [Finite G] (H : Subgroup G) [H.Normal] :
    Monoid.elementOrderSum H + Nat.card H * (Monoid.elementOrderSum (G ⧸ H) - 1) ≤
      Monoid.elementOrderSum G ∧
    Monoid.elementOrderSum G ≤
      Monoid.elementOrderSum H + (Nat.card H) ^ 2 * (Monoid.elementOrderSum (G ⧸ H) - 1) :=
  elementOrderSum_bounds_of_normal H

/-- **Corollary 1.2 (metabelian existence form)**: every finite metabelian group $G$ admits an
abelian normal subgroup $H \unlhd G$ (namely the commutator subgroup $[G, G]$) with $G / H$
abelian satisfying $\psi(H) + |H|(\psi(G/H) - 1) \le \psi(G) \le \psi(H) + |H|^2 (\psi(G/H) - 1)$.
-/
theorem corollary_1_2_of_isMetabelian [Finite G] [Group.IsMetabelian G] :
    ∃ (H : Subgroup G) (_ : H.Normal), IsMulCommutative H ∧ IsMulCommutative (G ⧸ H) ∧
      Monoid.elementOrderSum H + Nat.card H * (Monoid.elementOrderSum (G ⧸ H) - 1) ≤
        Monoid.elementOrderSum G ∧
      Monoid.elementOrderSum G ≤
        Monoid.elementOrderSum H + (Nat.card H) ^ 2 * (Monoid.elementOrderSum (G ⧸ H) - 1) := by
  refine ⟨_root_.commutator G, inferInstance, inferInstance, ?_, ?_⟩
  · have hq : Group.derivedLength (G ⧸ _root_.commutator G) ≤ 1 := by
      rw [Group.derivedLength_le_iff]
      exact (Subgroup.derivedSeries_quotient_eq_bot_iff (_root_.commutator G) 1).mpr
        (by rw [Subgroup.derivedSeries_one])
    exact Group.derivedLength_le_one_iff_isMulCommutative.mp hq
  · exact corollary_1_2 (_root_.commutator G)

end Corollary12

/-! ### 5. Concrete Examples from Section 2 and Metabelian Witness -/

section Section2Examples

/-- **Section 2 example 1**: for any prime $p$, $(C_p \times C_p, C_p \times 0)$ is an equal
order pair with $C_p \times 0$ isolated, and equality holds in inequality (1). -/
theorem example_elemAbelian_pair_isEqualOrderPair_and_isIsolated {p : ℕ} (hp : p.Prime) :
    let G := Multiplicative (ZMod p) × Multiplicative (ZMod p)
    let H : Subgroup G := Subgroup.prod ⊤ ⊥
    IsEqualOrderPair H ∧ H.IsIsolated ∧
      relAvgElementOrder G H = relAvgElementOrder (G ⧸ H) ⊥ := by
  have : Fact p.Prime := ⟨hp⟩
  dsimp only
  set G := Multiplicative (ZMod p) × Multiplicative (ZMod p)
  set H : Subgroup G := Subgroup.prod ⊤ ⊥
  have htop : H ≠ ⊤ := by
    intro h
    have hmem : ((1 : Multiplicative (ZMod p)), Multiplicative.ofAdd (1 : ZMod p)) ∈ H := by
      rw [h]
      exact Subgroup.mem_top _
    have h1 : Multiplicative.ofAdd (1 : ZMod p) = 1 := hmem.2
    have h10 : (1 : ZMod p) = 0 := congrArg Multiplicative.toAdd h1
    exact one_ne_zero h10
  have hpow : ∀ g : G, g ^ p = 1 := fun ⟨a, b⟩ ↦ by
    apply Prod.ext
    · change Multiplicative.ofAdd (p • Multiplicative.toAdd a) = 1
      rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
      rfl
    · change Multiplicative.ofAdd (p • Multiplicative.toAdd b) = 1
      rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
      rfl
  have h3 : ∀ x : G, x ∉ H → orderOf x = orderOf (x : G ⧸ H) := by
    intro x hx
    have hx1 : x ≠ 1 := fun h1 ↦ hx (h1 ▸ H.one_mem)
    have hq1 : (x : G ⧸ H) ≠ 1 := fun h1 ↦ hx ((QuotientGroup.eq_one_iff x).mp h1)
    have hxord : orderOf x = p := by
      have hdvd : orderOf x ∣ p := orderOf_dvd_of_pow_eq_one (hpow x)
      have hne1 : orderOf x ≠ 1 := fun h1 ↦ hx1 (orderOf_eq_one_iff.mp h1)
      exact (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left hne1
    have hqpow : (x : G ⧸ H) ^ p = 1 := by
      rw [← QuotientGroup.mk_pow, hpow x, QuotientGroup.mk_one]
    have hqord : orderOf (x : G ⧸ H) = p := by
      have hdvd : orderOf (x : G ⧸ H) ∣ p := orderOf_dvd_of_pow_eq_one hqpow
      have hne1 : orderOf (x : G ⧸ H) ≠ 1 := fun h1 ↦ hq1 (orderOf_eq_one_iff.mp h1)
      exact (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left hne1
    rw [hxord, hqord]
  have hiso : H.IsIsolated := (satisfiesQuotientOrderEq_iff_isIsolated H).mp h3
  have hEO : IsEqualOrderPair H := satisfiesQuotientOrderEq_imp_isEqualOrderPair h3
  exact ⟨hEO, hiso, (theorem_1_1_relAvgElementOrder_eq_iff htop).mpr ⟨hEO, hiso⟩⟩

private lemma mem_center_dihedral8_iff (x : DihedralGroup 4) :
    x ∈ Subgroup.center (DihedralGroup 4) ↔
      x = DihedralGroup.r 0 ∨ x = DihedralGroup.r 2 := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro hx
    cases x with
    | r i =>
      fin_cases i
      · exact Or.inl rfl
      · exfalso
        have h := hx (DihedralGroup.sr 0)
        change DihedralGroup.sr (0 : ZMod 4) * DihedralGroup.r 1 =
          DihedralGroup.r 1 * DihedralGroup.sr 0 at h
        rw [DihedralGroup.sr_mul_r, DihedralGroup.r_mul_sr] at h
        exact (by decide : ((0 : ZMod 4) + 1) ≠ (0 - 1)) (DihedralGroup.sr.inj h)
      · exact Or.inr rfl
      · exfalso
        have h := hx (DihedralGroup.sr 0)
        change DihedralGroup.sr (0 : ZMod 4) * DihedralGroup.r 3 =
          DihedralGroup.r 3 * DihedralGroup.sr 0 at h
        rw [DihedralGroup.sr_mul_r, DihedralGroup.r_mul_sr] at h
        exact (by decide : ((0 : ZMod 4) + 3) ≠ (0 - 3)) (DihedralGroup.sr.inj h)
    | sr i =>
      exfalso
      have h := hx (DihedralGroup.r 1)
      rw [DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r] at h
      have hi := DihedralGroup.sr.inj h
      have h2 : (2 : ZMod 4) = 0 := by
        have hsub : (i - 1) - (i + 1) = (0 : ZMod 4) := by rw [hi, sub_self]
        ring_nf at hsub
        exact neg_eq_zero.mp (by simpa using hsub)
      exact (by decide : (2 : ZMod 4) ≠ 0) h2
  · rintro (rfl | rfl) g
    · simp [DihedralGroup.r_zero]
    · cases g with
      | r j =>
        simp [DihedralGroup.r_mul_r, add_comm]
      | sr j =>
        simp only [DihedralGroup.sr_mul_r, DihedralGroup.r_mul_sr]
        congr 1
        fin_cases j <;> decide

private lemma orderOf_dihedral8_r1 : orderOf (DihedralGroup.r (1 : ZMod 4)) = 4 := by
  have h4 : (DihedralGroup.r (1 : ZMod 4)) ^ 4 = 1 := by
    rw [DihedralGroup.r_pow, DihedralGroup.one_def]
    congr 1
  have h2 : (DihedralGroup.r (1 : ZMod 4)) ^ 2 ≠ 1 := by
    rw [DihedralGroup.r_pow, DihedralGroup.one_def]
    intro h
    exact (by decide : (2 : ZMod 4) ≠ 0) (DihedralGroup.r.inj h)
  have hdvd : orderOf (DihedralGroup.r (1 : ZMod 4)) ∣ 4 := orderOf_dvd_of_pow_eq_one h4
  have hpos : 0 < orderOf (DihedralGroup.r (1 : ZMod 4)) := orderOf_pos _
  have hle : orderOf (DihedralGroup.r (1 : ZMod 4)) ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd
  have hne1 : orderOf (DihedralGroup.r (1 : ZMod 4)) ≠ 1 := by
    intro h1
    have := orderOf_eq_one_iff.mp h1
    rw [DihedralGroup.one_def] at this
    exact (by decide : (1 : ZMod 4) ≠ 0) (DihedralGroup.r.inj this)
  have hne2 : orderOf (DihedralGroup.r (1 : ZMod 4)) ≠ 2 := by
    intro h2'
    exact h2 (h2' ▸ pow_orderOf_eq_one _)
  rcases hdvd with ⟨k, hk⟩
  have hk_le : k ≤ 4 := by nlinarith
  interval_cases k <;> omega

private lemma orderOf_dihedral8_r3 : orderOf (DihedralGroup.r (3 : ZMod 4)) = 4 := by
  have hinv : (DihedralGroup.r (1 : ZMod 4))⁻¹ = DihedralGroup.r (3 : ZMod 4) := by
    apply inv_eq_of_mul_eq_one_right
    rw [DihedralGroup.r_mul_r, DihedralGroup.one_def]
    exact congrArg DihedralGroup.r (by decide)
  rw [← hinv, orderOf_inv, orderOf_dihedral8_r1]

private lemma orderOf_dihedral8_sr (i : ZMod 4) : orderOf (DihedralGroup.sr i) = 2 := by
  have h2 : (DihedralGroup.sr i) ^ 2 = 1 := by
    rw [sq, DihedralGroup.sr_mul_sr, sub_self, DihedralGroup.one_def]
  have hne1 : DihedralGroup.sr i ≠ 1 := by
    rw [DihedralGroup.one_def]
    intro h
    cases h
  have hdvd : orderOf (DihedralGroup.sr i) ∣ 2 := orderOf_dvd_of_pow_eq_one h2
  have hne : orderOf (DihedralGroup.sr i) ≠ 1 := fun h1 ↦ hne1 (orderOf_eq_one_iff.mp h1)
  exact (Nat.prime_two.eq_one_or_self_of_dvd _ hdvd).resolve_left hne

/-- **Section 2 example 2**: $(D_8, Z(D_8))$ is an equal order pair whose center $Z(D_8)$ is not
isolated (so it does not satisfy equation (3)). -/
theorem example_dihedral8_center_isEqualOrderPair_and_not_isIsolated :
    IsEqualOrderPair (Subgroup.center (DihedralGroup 4)) ∧
    ¬ (Subgroup.center (DihedralGroup 4)).IsIsolated := by
  constructor
  · rw [isEqualOrderPair_iff]
    intro x hx h hh
    rcases (mem_center_dihedral8_iff h).mp hh with rfl | rfl
    · rw [← DihedralGroup.one_def, mul_one]
    · cases x with
      | r i =>
        fin_cases i
        · exact absurd ((mem_center_dihedral8_iff _).mpr (Or.inl rfl)) hx
        · change orderOf (DihedralGroup.r (1 : ZMod 4) * DihedralGroup.r 2) =
            orderOf (DihedralGroup.r 1)
          rw [DihedralGroup.r_mul_r]
          have h12 : (1 : ZMod 4) + 2 = 3 := by decide
          rw [h12, orderOf_dihedral8_r3, orderOf_dihedral8_r1]
        · exact absurd ((mem_center_dihedral8_iff _).mpr (Or.inr rfl)) hx
        · change orderOf (DihedralGroup.r (3 : ZMod 4) * DihedralGroup.r 2) =
            orderOf (DihedralGroup.r 3)
          rw [DihedralGroup.r_mul_r]
          have h32 : (3 : ZMod 4) + 2 = 1 := by decide
          rw [h32, orderOf_dihedral8_r1, orderOf_dihedral8_r3]
      | sr i =>
        rw [DihedralGroup.sr_mul_r, orderOf_dihedral8_sr, orderOf_dihedral8_sr]
  · intro hiso
    have hnot : DihedralGroup.r (1 : ZMod 4) ∉ Subgroup.center (DihedralGroup 4) := by
      rw [mem_center_dihedral8_iff]
      rintro (h | h)
      · exact (by decide : (1 : ZMod 4) ≠ 0) (DihedralGroup.r.inj h)
      · exact (by decide : (1 : ZMod 4) ≠ 2) (DihedralGroup.r.inj h)
    have hinf := Subgroup.isIsolated_iff_inf_eq_bot_of_notMem.mp hiso
      (DihedralGroup.r 1) hnot
    have hmem_z : DihedralGroup.r (2 : ZMod 4) ∈
        Subgroup.zpowers (DihedralGroup.r (1 : ZMod 4)) := by
      refine Subgroup.mem_zpowers_iff.mpr ⟨(2 : ℤ), ?_⟩
      rw [zpow_two, DihedralGroup.r_mul_r]
      exact congrArg DihedralGroup.r (by decide)
    have hmem_c : DihedralGroup.r (2 : ZMod 4) ∈ Subgroup.center (DihedralGroup 4) :=
      (mem_center_dihedral8_iff _).mpr (Or.inr rfl)
    have hmem_bot : DihedralGroup.r (2 : ZMod 4) ∈ (⊥ : Subgroup (DihedralGroup 4)) := by
      rw [← hinf]
      exact ⟨hmem_z, hmem_c⟩
    have h20 : DihedralGroup.r (2 : ZMod 4) = 1 := Subgroup.mem_bot.mp hmem_bot
    rw [DihedralGroup.one_def] at h20
    exact (by decide : (2 : ZMod 4) ≠ 0) (DihedralGroup.r.inj h20)

/-- **Section 2 example 3**: $(Q_8, Z(Q_8))$ is an equal order pair whose center $Z(Q_8)$ is not
isolated (so it does not satisfy equation (3)), and equality holds in inequality (2). -/
theorem example_quaternion8_center_isEqualOrderPair_not_isIsolated_and_eq_two :
    IsEqualOrderPair (Subgroup.center (QuaternionGroup 2)) ∧
    ¬ (Subgroup.center (QuaternionGroup 2)).IsIsolated ∧
    relQuadNormElementOrderSum (QuaternionGroup 2) (Subgroup.center (QuaternionGroup 2)) =
      relQuadNormElementOrderSum (QuaternionGroup 2 ⧸ Subgroup.center (QuaternionGroup 2)) ⊥ := by
  set Z := Subgroup.center (QuaternionGroup 2)
  have hcardZ : Nat.card Z = 2 := QuaternionGroup.natCard_center (by norm_num)
  have hcardQ : Nat.card (QuaternionGroup 2) = 8 := by
    rw [QuaternionGroup.nat_card]
  have hbot : Z ≠ ⊥ := by
    intro hb
    rw [hb, Subgroup.card_bot] at hcardZ
    omega
  have htop : Z ≠ ⊤ := by
    intro ht
    have h8 : Nat.card Z = 8 := by
      rw [ht, ← hcardQ]
      exact Nat.card_congr Subgroup.topEquiv.toEquiv
    omega
  have hZcyc : IsCyclic Z := isCyclic_of_prime_card (p := 2) hcardZ
  have hZequiv : Nonempty (Z ≃* Multiplicative (ZMod 2)) := by
    refine ⟨(zmodCyclicMulEquiv hZcyc).symm.trans ?_⟩
    rw [hcardZ]
  have hclass :
      (∃ p n i : ℕ, p.Prime ∧ 2 ≤ n ∧ 1 ≤ i ∧ i < n ∧
        Nonempty (QuaternionGroup 2 ≃* Multiplicative (ZMod (p ^ n))) ∧
        (Z : Set (QuaternionGroup 2)) =
          Set.range (fun g : QuaternionGroup 2 ↦ g ^ (p ^ (n - i))) ∧
        Nonempty (Z ≃* Multiplicative (ZMod (p ^ i)))) ∨
      (∃ n : ℕ, 3 ≤ n ∧
        Nonempty (QuaternionGroup 2 ≃* QuaternionGroup (2 ^ (n - 2))) ∧
        Z = Subgroup.center (QuaternionGroup 2) ∧
        Nonempty (Z ≃* Multiplicative (ZMod 2))) :=
    Or.inr ⟨3, by norm_num, ⟨MulEquiv.refl _⟩, rfl, hZequiv⟩
  have hpair4 := (lemma_2_2 hbot htop).mpr hclass
  have heq2 : relQuadNormElementOrderSum (QuaternionGroup 2) Z =
      relQuadNormElementOrderSum (QuaternionGroup 2 ⧸ Z) ⊥ :=
    (theorem_1_1_relQuadNormElementOrderSum_eq_iff hbot htop).mpr hclass
  have hnot_iso : ¬ Z.IsIsolated := by
    intro hiso
    have h3 := (satisfiesQuotientOrderEq_iff_isIsolated Z).mpr hiso
    obtain ⟨x, hx⟩ : ∃ x : QuaternionGroup 2, x ∉ Z := by
      by_contra hall
      push Not at hall
      exact htop (eq_top_iff.mpr fun y _ ↦ hall y)
    have hord1 := h3 x hx
    have hord2 := hpair4.2 x hx
    have hqpos : 0 < orderOf (x : QuaternionGroup 2 ⧸ Z) := orderOf_pos _
    rw [hcardZ] at hord2
    omega
  exact ⟨hpair4.1, hnot_iso, heq2⟩

/-- **Non-vacuity witness for Corollary 1.2**: $D_6 = \mathrm{DihedralGroup}\ 3$ is a finite
non-abelian metabelian group with abelian normal commutator subgroup $H = [D_6, D_6]$
(proper and non-trivial) and abelian quotient $D_6 / H$, satisfying Corollary 1.2. -/
theorem corollary_1_2_dihedral6_witness :
    let H : Subgroup (DihedralGroup 3) := _root_.commutator (DihedralGroup 3)
    Group.IsMetabelian (DihedralGroup 3) ∧
    ¬ IsMulCommutative (DihedralGroup 3) ∧
    H ≠ ⊥ ∧
    H ≠ ⊤ ∧
    H.Normal ∧
    IsMulCommutative H ∧
    IsMulCommutative (DihedralGroup 3 ⧸ H) ∧
    Monoid.elementOrderSum H + Nat.card H * (Monoid.elementOrderSum (DihedralGroup 3 ⧸ H) - 1) ≤
      Monoid.elementOrderSum (DihedralGroup 3) ∧
    Monoid.elementOrderSum (DihedralGroup 3) ≤
      Monoid.elementOrderSum H +
        (Nat.card H) ^ 2 * (Monoid.elementOrderSum (DihedralGroup 3 ⧸ H) - 1) := by
  dsimp only
  set H : Subgroup (DihedralGroup 3) := _root_.commutator (DihedralGroup 3)
  have hmeta : Group.IsMetabelian (DihedralGroup 3) := DihedralGroup.isMetabelian_three
  have hnonab : ¬ IsMulCommutative (DihedralGroup 3) := DihedralGroup.not_isMulCommutative_three
  have hHnorm : H.Normal := inferInstance
  have hHcomm : IsMulCommutative H :=
    Group.IsMetabelian.isMulCommutative_commutator (G := DihedralGroup 3)
  have hQcomm : IsMulCommutative (DihedralGroup 3 ⧸ H) := by
    have hder1 : Subgroup.derivedSeries (DihedralGroup 3 ⧸ H) 1 = ⊥ := by
      rw [Subgroup.derivedSeries_quotient_eq_bot_iff, Subgroup.derivedSeries_one]
    exact Group.derivedLength_le_one_iff_isMulCommutative.mp
      (Group.derivedLength_le_iff.mpr hder1)
  have hbot : H ≠ ⊥ := by
    change _root_.commutator (DihedralGroup 3) ≠ ⊥
    rw [← Subgroup.derivedSeries_one]
    exact (Group.lt_derivedLength_iff (G := DihedralGroup 3) (n := 1)).mp
      (by rw [DihedralGroup.derivedLength_three]; norm_num)
  have htop : H ≠ ⊤ := by
    intro ht
    have hder : Subgroup.derivedSeries (DihedralGroup 3) 2 = ⊥ :=
      hmeta.derivedSeries_two_eq_bot
    have h1 : Subgroup.derivedSeries (DihedralGroup 3) 1 = ⊤ := by
      rw [Subgroup.derivedSeries_one]
      exact ht
    have h2 : Subgroup.derivedSeries (DihedralGroup 3) 2 = ⊤ := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, Subgroup.derivedSeries_succ, h1, ← commutator_def]
      exact ht
    rw [h2] at hder
    exact hbot (ht.trans hder)
  have hbounds := corollary_1_2 H
  exact ⟨hmeta, hnonab, hbot, htop, hHnorm, hHcomm, hQcomm, hbounds.1, hbounds.2⟩

end Section2Examples

end Papers.arxiv_2608_10035
end

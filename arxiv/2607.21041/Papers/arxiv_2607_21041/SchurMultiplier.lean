module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Vaughan-Lee, "The exponents of
   $p$-groups of maximal class and their Schur multipliers", arXiv:2607.21041,
   https://arxiv.org/abs/2607.21041. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.GroupExtension.SchurMultiplier
public import Papers.arxiv_2607_21041.Prelims

import PaperLib.GroupTheory.Commutator.HallPetrescu
import PaperLib.GroupTheory.GroupExtension.GaneaSequence
import PaperLib.GroupTheory.PGroup.Frattini
import Mathlib.Data.Nat.Choose.Dvd

/-!
# Exponent Bounds for Schur Multipliers of Maximal-Class $p$-Groups (`arXiv:2607.21041`, Section 4)

This module formalizes Section 4 (*Proof of Theorem 2*) and Theorem 2 of Michael Vaughan-Lee,
*"The exponents of $p$-groups of maximal class and their Schur multipliers"* (`arXiv:2607.21041`).

Given an odd prime $p > 2$ and a maximal-class $p$-group $P$ of order $p^n$ ($n \ge 3$), let
$\pi \colon F \to P$ be a surjective presentation from the free group $F = \mathrm{FreeGroup}(2)$
with kernel $R = \ker(\pi)$. By Hopf's formula (`Group.SchurMultiplier.hopfFreeAddEquiv`), the
Schur multiplier $\mathcal{M}(P)$ is isomorphic to $(R \cap [F, F]) / [F, R]$. We prove:

1. **Schur cover containment**: $R \cap [F, F] \le \gamma_2(F) \vee [F, R]$ (`0`-indexed
   `lowerCentralSeries`, i.e. $\gamma_3(F/[R, F])$ in $1$-indexed paper notation) and
   $\gamma_n(F) \le [F, R]$.
2. **Small-order regime ($n \le p + 1$)**: pulling back Proposition 3.3.2 of Leedham-Green and
   McKay ($x^p \in \gamma_{n-2}(P)$) along $\pi$ and descending via Hall--Petrescu yields
   $\gamma_2(F)^p \le [F, R]$, so $\exp(\mathcal{M}(P)) \mid p$.
3. **Large-order regime ($n > p + 1$)**: the maximal-class quotient $P / \gamma_p(P)$ of order
   $p^{p+1}$ gives $x^p \in \gamma_{p-1}(P)$, whence Hall--Petrescu descent gives
   $\gamma_d(P)^p \le \gamma_{d+p-1}(P)$ ($d \ge 1$) and $\gamma_m(F)^p \le \gamma_{m+p-1}(F) \vee
   [F, R]$ ($m \ge 2$), so $\gamma_2(F)^{p^k} \le [F, R]$ for $k = \lceil (n - 2)/(p - 1) \rceil$.

## Main declarations

* `Papers.arxiv_2607_21041.exponent_schurMultiplier_dvd_prime_of_le_prime_add_one`: when
  $n \le p + 1$, $\exp(\mathcal{M}(P)) \mid p$ (`maxclassexp.tex:172-189`).
* `Papers.arxiv_2607_21041.exponent_schurMultiplier_dvd` and
  `Papers.arxiv_2607_21041.exponent_schurMultiplier_le`: Theorem 2 divisibility and upper bound
  for $\exp(\mathcal{M}(P))$ (`maxclassexp.tex:46-50, 166-214`).
* `Papers.arxiv_2607_21041.exponent_schurMultiplier_heisenbergGroup_dvd` and
  `Papers.arxiv_2607_21041.exponent_schurMultiplier_unipotentShiftFiveThree_dvd`: concrete
  non-vacuity specializations.

## Source correspondence

* `maxclassexp.tex`, Theorem 2 (lines 46–50) and Section 4
  (lines 164–214).

## Formalization Notes

* None in this module. (In `maxclassexp.tex:173`, the proof prose informally writes
  "$\mathcal{M}(P)$ has exponent $p$" when establishing $\gamma_3(F)^p \le [R, F]$, i.e., exponent
  dividing (hence at most) $p$, matching the statement of Theorem 2.)
-/

public section

namespace Papers.arxiv_2607_21041

open Subgroup
open scoped commutatorElement

/-! ### 1. Hall--Petrescu Descent Along the Lower Central Series -/

private lemma closure_pair_lowerCentralSeries_le {G : Type*} [Group G] {x y : G} {d : ℕ}
    (hx : x ∈ (⊤ : Subgroup G).lowerCentralSeries d) :
    ∀ {m : ℕ}, 1 ≤ m → (Subgroup.closure ({x, y} : Set G)).lowerCentralSeries m ≤
      (⊤ : Subgroup G).lowerCentralSeries (d + m) := fun {m} hm ↦
  Nat.le_induction
    (by rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_zero]
        refine Subgroup.commutator_closure_pair_le_of_normal ?_
        rw [Subgroup.lowerCentralSeries_succ]
        exact Subgroup.commutator_mem_commutator hx (Subgroup.mem_top y))
    (fun k _ ih ↦ by
      rw [Subgroup.lowerCentralSeries_succ, show d + (k + 1) = (d + k) + 1 by omega,
        Subgroup.lowerCentralSeries_succ]
      exact Subgroup.commutator_mono ih le_top) m hm

private lemma hallPetrescu_prod_mem_of_lowerCentralSeries {G : Type*} [Group G] {p d : ℕ}
    (hp : p.Prime) (hp2 : 2 ≤ p) {M : Subgroup G}
    (hbot : (⊤ : Subgroup G).lowerCentralSeries (d + p - 1) ≤ M)
    (hih : ∀ z ∈ (⊤ : Subgroup G).lowerCentralSeries (d + 1), z ^ p ∈ M)
    {x y : G} (hx : x ∈ (⊤ : Subgroup G).lowerCentralSeries d) {c : ℕ → G}
    (hc : ∀ k, 2 ≤ k → k ≤ p →
      c k ∈ (Subgroup.closure ({x, y} : Set G)).lowerCentralSeries (k - 1)) :
    ((List.range' 2 (p - 1)).map fun k ↦ c k ^ p.choose k).prod ∈ M := by
  refine list_prod_mem fun z hz ↦ ?_
  obtain ⟨k, hk_mem, rfl⟩ := List.mem_map.mp hz
  obtain ⟨i, hi_lt, rfl⟩ := List.mem_range'.mp hk_mem
  set k := 2 + 1 * i
  have hkp : k ≤ p := by omega
  have hck := closure_pair_lowerCentralSeries_le hx (by omega : 1 ≤ k - 1) (hc k (by omega) hkp)
  rcases eq_or_lt_of_le hkp with hk_eq | hk_lt
  · exact pow_mem (hbot (by rwa [show d + p - 1 = d + (k - 1) by omega])) _
  · obtain ⟨q, hq⟩ := hp.dvd_choose_self (by omega) hk_lt
    rw [hq, pow_mul]
    exact pow_mem (hih (c k) ((⊤ : Subgroup G).lowerCentralSeries_antitone (by omega) hck)) q

private def powPrimeMemSubgroup {G : Type*} [Group G] {p d : ℕ} (hp : p.Prime) (hp2 : 2 ≤ p)
    (M : Subgroup G) (hbot : (⊤ : Subgroup G).lowerCentralSeries (d + p - 1) ≤ M)
    (hih : ∀ z ∈ (⊤ : Subgroup G).lowerCentralSeries (d + 1), z ^ p ∈ M) : Subgroup G where
  carrier := { z : G | z ∈ (⊤ : Subgroup G).lowerCentralSeries d ∧ z ^ p ∈ M }
  one_mem' := ⟨one_mem _, by rw [one_pow]; exact one_mem _⟩
  mul_mem' := fun {x y} hx hy ↦ by
    obtain ⟨c, hc, hhp⟩ := Group.exists_hallPetrescu x y p
    refine ⟨mul_mem hx.1 hy.1, ?_⟩
    rw [eq_mul_inv_of_mul_eq hhp.symm]
    exact mul_mem (mul_mem hx.2 hy.2)
      (inv_mem (hallPetrescu_prod_mem_of_lowerCentralSeries hp hp2 hbot hih hx.1 hc))
  inv_mem' := fun {x} hx ↦ ⟨inv_mem hx.1, by rw [inv_pow]; exact inv_mem hx.2⟩

private lemma lowerCentralSeries_pow_prime_mem_of_comm_right {G : Type*} [Group G] {p d : ℕ}
    (hp : p.Prime) (hp2 : 2 ≤ p) (hd : 1 ≤ d) {M : Subgroup G}
    (hbot : (⊤ : Subgroup G).lowerCentralSeries (d + p - 1) ≤ M)
    (hih : ∀ z ∈ (⊤ : Subgroup G).lowerCentralSeries (d + 1), z ^ p ∈ M)
    (hcomm : ∀ u ∈ (⊤ : Subgroup G).lowerCentralSeries (d - 1), ∀ a : G, ⁅u, a ^ p⁆ ∈ M) :
    ∀ z ∈ (⊤ : Subgroup G).lowerCentralSeries d, z ^ p ∈ M := by
  have hlcs_le : (⊤ : Subgroup G).lowerCentralSeries d ≤
      powPrimeMemSubgroup hp hp2 M hbot hih := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega]
    rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_le]
    intro u hu a _
    have hua : ⁅u, a⁆ ∈ (⊤ : Subgroup G).lowerCentralSeries d := by
      rw [show d = (d - 1) + 1 by omega, Subgroup.lowerCentralSeries_succ]
      exact Subgroup.commutator_mem_commutator hu (Subgroup.mem_top a)
    obtain ⟨c, hc, hhp⟩ := Group.exists_commutator_pow_hallPetrescu u a p
    refine ⟨hua, ?_⟩
    rw [eq_mul_inv_of_mul_eq hhp.symm]
    exact mul_mem (hcomm u hu a)
      (inv_mem (hallPetrescu_prod_mem_of_lowerCentralSeries hp hp2 hbot hih hua hc))
  exact fun z hz ↦ (hlcs_le hz).2

private lemma lowerCentralSeries_pow_prime_mem_of_comm_left {G : Type*} [Group G] {p d : ℕ}
    (hp : p.Prime) (hp2 : 2 ≤ p) (hd : 1 ≤ d) {M : Subgroup G}
    (hbot : (⊤ : Subgroup G).lowerCentralSeries (d + p - 1) ≤ M)
    (hih : ∀ z ∈ (⊤ : Subgroup G).lowerCentralSeries (d + 1), z ^ p ∈ M)
    (hcomm : ∀ u ∈ (⊤ : Subgroup G).lowerCentralSeries (d - 1), ∀ a : G, ⁅u ^ p, a⁆ ∈ M) :
    ∀ z ∈ (⊤ : Subgroup G).lowerCentralSeries d, z ^ p ∈ M := by
  have hlcs_le : (⊤ : Subgroup G).lowerCentralSeries d ≤
      powPrimeMemSubgroup hp hp2 M hbot hih := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega]
    rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_comm, Subgroup.commutator_le]
    intro a _ u hu
    have hau : ⁅a, u⁆ ∈ (⊤ : Subgroup G).lowerCentralSeries d := by
      rw [show d = (d - 1) + 1 by omega, Subgroup.lowerCentralSeries_succ,
        Subgroup.commutator_comm]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top a) hu
    obtain ⟨c, hc, hhp⟩ := Group.exists_commutator_pow_hallPetrescu a u p
    have haup : ⁅a, u ^ p⁆ ∈ M := by rw [← commutatorElement_inv]; exact inv_mem (hcomm u hu a)
    refine ⟨hau, ?_⟩
    rw [eq_mul_inv_of_mul_eq hhp.symm]
    exact mul_mem haup
      (inv_mem (hallPetrescu_prod_mem_of_lowerCentralSeries hp hp2 hbot hih hau hc))
  exact fun z hz ↦ (hlcs_le hz).2

/-! ### 2. Free Rank-2 Presentation and Schur Cover Containment -/

private lemma mem_lowerCentralSeries_sup_ker_of_surjective {F P : Type*} [Group F] [Group P]
    {π : F →* P} (hπ : Function.Surjective π) {m : ℕ} {w : F}
    (hw : π w ∈ (⊤ : Subgroup P).lowerCentralSeries m) :
    w ∈ (⊤ : Subgroup F).lowerCentralSeries m ⊔ π.ker := by
  have hmap : ((⊤ : Subgroup F).lowerCentralSeries m).map π =
      (⊤ : Subgroup P).lowerCentralSeries m := by
    rw [Subgroup.map_lowerCentralSeries, Subgroup.map_top_of_surjective π hπ]
  rw [← hmap] at hw
  obtain ⟨u, hu, hu_eq⟩ := hw
  have hr : u⁻¹ * w ∈ π.ker := by rw [MonoidHom.mem_ker, map_mul, map_inv, hu_eq, inv_mul_cancel]
  rw [show w = u * (u⁻¹ * w) from (mul_inv_cancel_left u w).symm]
  exact Subgroup.mul_mem_sup hu hr

private lemma pow_mem_of_mem_sup_normal {G : Type*} [Group G] {H N : Subgroup G} [N.Normal]
    {q : ℕ} (hH : ∀ u ∈ H, u ^ q ∈ N) {z : G} (hz : z ∈ H ⊔ N) : z ^ q ∈ N := by
  let πN := QuotientGroup.mk' N
  have hle : H ⊔ N ≤ (H.map πN).comap πN :=
    sup_le (Subgroup.le_comap_map πN H) fun x hx ↦ Subgroup.mem_comap.mpr
      (by rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).mpr hx]; exact one_mem _)
  obtain ⟨u, hu, hu_eq⟩ := Subgroup.mem_comap.mp (hle hz)
  have hq : πN (z ^ q) = 1 := by
    rw [map_pow, ← hu_eq, ← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    exact hH u hu
  rwa [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hq

private lemma commutator_sup_le_of_normal {G : Type*} [Group G] {A B₁ B₂ N : Subgroup G}
    [N.Normal] (h₁ : ⁅A, B₁⁆ ≤ N) (h₂ : ⁅A, B₂⁆ ≤ N) : ⁅A, B₁ ⊔ B₂⁆ ≤ N := by
  have hsup : B₁ ⊔ B₂ = Subgroup.closure ((B₁ : Set G) ∪ (B₂ : Set G)) := by
    rw [Subgroup.closure_union, Subgroup.closure_eq, Subgroup.closure_eq]
  rw [hsup]
  refine Subgroup.commutator_closure_le_of_normal fun a ha b hb ↦ ?_
  rcases hb with hb₁ | hb₂
  · exact h₁ (Subgroup.commutator_mem_commutator ha hb₁)
  · exact h₂ (Subgroup.commutator_mem_commutator ha hb₂)

private lemma mem_commutator_decomp_of_closure_pair_eq_top {G : Type*} [Group G] {a b : G}
    (hab : Subgroup.closure ({a, b} : Set G) = ⊤) {w : G} (hw : w ∈ commutator G) :
    ∃ u ∈ (⊤ : Subgroup G).lowerCentralSeries 2, ∃ m : ℤ, w = u * ⁅a, b⁆ ^ m := by
  let N₂ := (⊤ : Subgroup G).lowerCentralSeries 2
  let c := ⁅a, b⁆
  have hc₁ : c ∈ (⊤ : Subgroup G).lowerCentralSeries 1 := by
    rw [Subgroup.top_lowerCentralSeries_one]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
  let S : Subgroup G :=
    { carrier := { g : G | ∃ u ∈ N₂, ∃ m : ℤ, g = u * c ^ m }
      one_mem' := ⟨1, one_mem N₂, 0, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨u₁, hu₁, m₁, rfl⟩ ⟨u₂, hu₂, m₂, rfl⟩
        refine ⟨u₁ * (c ^ m₁ * u₂ * (c ^ m₁)⁻¹),
          mul_mem hu₁ ((inferInstance : N₂.Normal).conj_mem u₂ hu₂ (c ^ m₁)), m₁ + m₂, ?_⟩
        rw [zpow_add]; group
      inv_mem' := by
        rintro _ ⟨u, hu, m, rfl⟩
        refine ⟨c ^ (-m) * u⁻¹ * (c ^ (-m))⁻¹,
          (inferInstance : N₂.Normal).conj_mem u⁻¹ (inv_mem hu) (c ^ (-m)), -m, by group⟩ }
  have hS_norm : S.Normal := ⟨by
    rintro _ ⟨u, hu, m, rfl⟩ g
    have hw₁ : u * c ^ m ∈ (⊤ : Subgroup G).lowerCentralSeries 1 :=
      mul_mem ((⊤ : Subgroup G).lowerCentralSeries_antitone (by decide : 1 ≤ 2) hu) (zpow_mem hc₁ m)
    have hcomm : ⁅g, u * c ^ m⁆ ∈ N₂ := by
      rw [← commutatorElement_inv]; refine inv_mem ?_
      change ⁅u * c ^ m, g⁆ ∈ (⊤ : Subgroup G).lowerCentralSeries 2
      rw [Subgroup.lowerCentralSeries_succ]
      exact Subgroup.commutator_mem_commutator hw₁ (Subgroup.mem_top g)
    exact ⟨⁅g, u * c ^ m⁆ * u, mul_mem hcomm hu, m, by simp [commutatorElement_def, mul_assoc]⟩⟩
  have hle : commutator G ≤ S := by
    change ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ ≤ S; rw [← hab]
    exact Subgroup.commutator_closure_pair_le_of_normal ⟨1, one_mem N₂, 1, by simp [c]⟩
  exact hle hw

private lemma pow_commutatorElement_mul_inv_mem_lowerCentralSeries_two {G : Type*} [Group G]
    (a b : G) (m : ℕ) : ⁅a, b⁆ ^ m * ⁅a ^ m, b⁆⁻¹ ∈ (⊤ : Subgroup G).lowerCentralSeries 2 := by
  let N₂ := (⊤ : Subgroup G).lowerCentralSeries 2
  let q := QuotientGroup.mk' N₂
  have hcent : ∀ c ∈ commutator G, ∀ g : G, q c * q g = q g * q c := fun c hc g ↦ by
    rw [← commutatorElement_eq_one_iff_mul_comm, ← map_commutatorElement, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff]
    change ⁅c, g⁆ ∈ (⊤ : Subgroup G).lowerCentralSeries 2
    rw [Subgroup.lowerCentralSeries_succ, Subgroup.top_lowerCentralSeries_one]
    exact Subgroup.commutator_mem_commutator hc (Subgroup.mem_top g)
  have hqm : ∀ k : ℕ, q ⁅a ^ k, b⁆ = (q ⁅a, b⁆) ^ k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hmul : ⁅a * a ^ k, b⁆ = a * ⁅a ^ k, b⁆ * a⁻¹ * ⁅a, b⁆ := by
        simp [commutatorElement_def, mul_assoc]
      have hcomm_mem : ⁅a ^ k, b⁆ ∈ commutator G :=
        Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
      have hconj : q a * q ⁅a ^ k, b⁆ * (q a)⁻¹ = q ⁅a ^ k, b⁆ := by
        rw [← hcent ⁅a ^ k, b⁆ hcomm_mem a, mul_assoc, mul_inv_cancel, mul_one]
      rw [pow_succ', hmul, map_mul, map_mul, map_mul, map_inv, hconj, ih, ← pow_succ]
  have hq1 : q (⁅a, b⁆ ^ m * ⁅a ^ m, b⁆⁻¹) = 1 := by
    rw [map_mul, map_pow, map_inv, hqm m, mul_inv_cancel]
  rwa [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hq1

private lemma freeTwo_closure_pair_eq_top :
    Subgroup.closure ({FreeGroup.of (0 : Fin 2), FreeGroup.of (1 : Fin 2)} :
      Set (FreeGroup (Fin 2))) = ⊤ := by
  have hrange : Set.range (FreeGroup.of : Fin 2 → FreeGroup (Fin 2)) =
      {FreeGroup.of 0, FreeGroup.of 1} := by ext w; simp [Fin.exists_fin_two, eq_comm]
  rw [← hrange, FreeGroup.closure_range_of]

private lemma exists_rank_two_presentation {p : ℕ} [Fact p.Prime] {P : Type*} [Group P]
    (hP : IsMaximalClassPGroup p P) : ∃ π : FreeGroup (Fin 2) →* P, Function.Surjective π := by
  classical
  have : Group.FG P := hP.fg
  obtain ⟨S, hScard, hScl⟩ := Group.rank_spec P
  rw [hP.rank_eq_two, Finset.card_eq_two] at hScard
  obtain ⟨x, y, -, hS_eq⟩ := hScard
  rw [hS_eq] at hScl
  simp only [Finset.coe_insert, Finset.coe_singleton] at hScl
  let π : FreeGroup (Fin 2) →* P := FreeGroup.lift fun i ↦ if i = 0 then x else y
  refine ⟨π, MonoidHom.range_eq_top.mp (eq_top_iff.mpr ?_)⟩
  rw [← hScl, Subgroup.closure_le]
  rintro g (rfl | hg)
  · exact ⟨FreeGroup.of 0, by simp [π]⟩
  · rw [Set.mem_singleton_iff.mp hg]; exact ⟨FreeGroup.of 1, by simp [π]⟩

private lemma lowerCentralSeries_le_mutualCommutator {p : ℕ} [Fact p.Prime] {P : Type*} [Group P]
    (hP : IsMaximalClassPGroup p P) {n : ℕ} (hcard : Nat.card P = p ^ n)
    {F : Type*} [Group F] (π : F →* P) :
    (⊤ : Subgroup F).lowerCentralSeries n ≤ ⁅(⊤ : Subgroup F), π.ker⁆ := by
  have hn3 : 3 ≤ n := hP.three_le_of_natCard_eq_pow hcard
  have hcl : Group.nilpotencyClass P = n - 1 := hP.nilpotencyClass_eq_of_natCard_eq_pow hcard
  have : Group.IsNilpotent P := hP.isNilpotent
  have hbotP : (⊤ : Subgroup P).lowerCentralSeries (n - 1) = ⊥ :=
    Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr hcl.le
  have hle_ker : (⊤ : Subgroup F).lowerCentralSeries (n - 1) ≤ π.ker := fun w hw ↦ by
    have h1 := Subgroup.mem_map_of_mem π hw; rw [Subgroup.map_lowerCentralSeries] at h1
    have hm : π w ∈ (⊤ : Subgroup P).lowerCentralSeries (n - 1) :=
      Subgroup.lowerCentralSeries_mono (n - 1) le_top h1
    rwa [hbotP, Subgroup.mem_bot] at hm
  rw [show n = (n - 1) + 1 by omega, Subgroup.lowerCentralSeries_succ, Subgroup.commutator_comm]
  exact Subgroup.commutator_mono le_rfl hle_ker

private lemma ker_inf_commutator_le_lowerCentralSeries_two_sup {p : ℕ} [Fact p.Prime]
    (hp2 : 2 < p) {P : Type*} [Group P] (hP : IsMaximalClassPGroup p P) {n : ℕ}
    (hcard : Nat.card P = p ^ n) {π : FreeGroup (Fin 2) →* P} (hπ : Function.Surjective π) :
    π.ker ⊓ commutator (FreeGroup (Fin 2)) ≤
      (⊤ : Subgroup (FreeGroup (Fin 2))).lowerCentralSeries 2 ⊔
        ⁅(⊤ : Subgroup (FreeGroup (Fin 2))), π.ker⁆ := by
  have hp : p.Prime := Fact.out
  have hn3 : 3 ≤ n := hP.three_le_of_natCard_eq_pow hcard
  have : Finite P := hP.finite
  let F := FreeGroup (Fin 2)
  let x₀ : F := FreeGroup.of 0
  let x₁ : F := FreeGroup.of 1
  let M₀ : Subgroup F := (⊤ : Subgroup F).lowerCentralSeries 2 ⊔ ⁅(⊤ : Subgroup F), π.ker⁆
  have hx₀p_P : π (x₀ ^ p) ∈ (⊤ : Subgroup P).lowerCentralSeries 1 := by
    rw [map_pow, Subgroup.top_lowerCentralSeries_one, ← hP.frattini_eq_commutator]
    exact hP.isPGroup.top_agemo_one_le_frattini
      (by simpa using Subgroup.pow_mem_agemo (p := p) (k := 1) (Subgroup.mem_top (π x₀)))
  have hx₀p_F := mem_lowerCentralSeries_sup_ker_of_surjective hπ hx₀p_P
  have hcomm_x₀p : ⁅x₀ ^ p, x₁⁆ ∈ M₀ := by
    have hle : ⁅(⊤ : Subgroup F), (⊤ : Subgroup F).lowerCentralSeries 1 ⊔ π.ker⁆ ≤ M₀ := by
      refine commutator_sup_le_of_normal ?_ le_sup_right
      rw [Subgroup.commutator_comm, ← Subgroup.lowerCentralSeries_succ]; exact le_sup_left
    rw [← commutatorElement_inv]
    exact inv_mem (hle (Subgroup.commutator_mem_commutator (Subgroup.mem_top x₁) hx₀p_F))
  have hcomm_pow_p : ⁅x₀, x₁⁆ ^ p ∈ M₀ := by
    have hdiff : ⁅x₀, x₁⁆ ^ p * ⁅x₀ ^ p, x₁⁆⁻¹ ∈ M₀ :=
      Subgroup.mem_sup_left (pow_commutatorElement_mul_inv_mem_lowerCentralSeries_two x₀ x₁ p)
    simpa only [inv_mul_cancel_right] using mul_mem hdiff hcomm_x₀p
  have hgenP : Subgroup.closure ({π x₀, π x₁} : Set P) = ⊤ := by
    have hmap : (Subgroup.closure ({x₀, x₁} : Set F)).map π = ⊤ := by
      rw [freeTwo_closure_pair_eq_top]; exact Subgroup.map_top_of_surjective π hπ
    rwa [MonoidHom.map_closure, Set.image_pair] at hmap
  intro z ⟨hz_ker, hz_comm⟩
  obtain ⟨u, hu, m, rfl⟩ :=
    mem_commutator_decomp_of_closure_pair_eq_top freeTwo_closure_pair_eq_top hz_comm
  have hπu_mem : π u ∈ (⊤ : Subgroup P).lowerCentralSeries 2 := by
    have hm := Subgroup.mem_map_of_mem π hu; rw [Subgroup.map_lowerCentralSeries] at hm
    exact Subgroup.lowerCentralSeries_mono 2 le_top hm
  have hxy_zpow : ⁅π x₀, π x₁⁆ ^ m ∈ (⊤ : Subgroup P).lowerCentralSeries 2 := by
    have h1 : π u * ⁅π x₀, π x₁⁆ ^ m = 1 := by
      simpa [map_mul, map_zpow, map_commutatorElement] using hz_ker
    rw [eq_inv_of_mul_eq_one_right h1]; exact inv_mem hπu_mem
  have hdvd_m : (p : ℤ) ∣ m := by
    let H₁ := (⊤ : Subgroup P).lowerCentralSeries 1
    let K₂ := ((⊤ : Subgroup P).lowerCentralSeries 2).subgroupOf H₁
    have hcard_fac : Nat.card (↥H₁ ⧸ K₂) = p :=
      hP.natCard_lowerCentralSeries_factor hcard le_rfl (by omega)
    have hxy_H₁ : ⁅π x₀, π x₁⁆ ∈ H₁ := by
      change ⁅π x₀, π x₁⁆ ∈ (⊤ : Subgroup P).lowerCentralSeries 1
      rw [Subgroup.top_lowerCentralSeries_one]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    let g : ↥H₁ ⧸ K₂ := QuotientGroup.mk ⟨⁅π x₀, π x₁⁆, hxy_H₁⟩
    have hg_ne : g ≠ 1 := fun hg1 ↦ by
      have hxy_mem2 : ⁅π x₀, π x₁⁆ ∈ (⊤ : Subgroup P).lowerCentralSeries 2 :=
        (QuotientGroup.eq_one_iff (⟨⁅π x₀, π x₁⁆, hxy_H₁⟩ : ↥H₁)).mp hg1
      have hH₁_le : H₁ ≤ (⊤ : Subgroup P).lowerCentralSeries 2 := by
        change (⊤ : Subgroup P).lowerCentralSeries 1 ≤ _
        rw [Subgroup.top_lowerCentralSeries_one]
        change ⁅(⊤ : Subgroup P), (⊤ : Subgroup P)⁆ ≤ _
        conv_lhs => rw [← hgenP]
        exact Subgroup.commutator_closure_pair_le_of_normal hxy_mem2
      have : Unique (↥H₁ ⧸ K₂) := ⟨⟨1⟩, fun q ↦ by
        obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
        exact (QuotientGroup.eq_one_iff a).mpr (hH₁_le a.2)⟩
      have h1 : Nat.card (↥H₁ ⧸ K₂) = 1 := Nat.card_unique
      omega
    have hord_eq : orderOf g = p :=
      (hp.eq_one_or_self_of_dvd _ (hcard_fac ▸ orderOf_dvd_natCard g)).resolve_left
        (orderOf_eq_one_iff.not.mpr hg_ne)
    have hgm : g ^ m = 1 := by
      rw [← QuotientGroup.mk_zpow, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf,
        Subgroup.coe_zpow]; exact hxy_zpow
    exact hord_eq ▸ orderOf_dvd_iff_zpow_eq_one.mpr hgm
  obtain ⟨q, rfl⟩ := hdvd_m
  refine mul_mem (Subgroup.mem_sup_left hu) ?_
  rw [zpow_mul, zpow_natCast]; exact zpow_mem hcomm_pow_p q

private lemma exponent_schurMultiplier_dvd_of_lowerCentralSeries_two_pow
    {p : ℕ} [Fact p.Prime] (hp2 : 2 < p) {P : Type*} [Group P]
    (hP : IsMaximalClassPGroup p P) {n k : ℕ} (hcard : Nat.card P = p ^ n)
    {π : FreeGroup (Fin 2) →* P} (hπ : Function.Surjective π)
    (hpow : ∀ z ∈ (⊤ : Subgroup (FreeGroup (Fin 2))).lowerCentralSeries 2,
      z ^ (p ^ k) ∈ ⁅(⊤ : Subgroup (FreeGroup (Fin 2))), π.ker⁆) :
    AddMonoid.exponent (Group.SchurMultiplier P) ∣ p ^ k := by
  let F := FreeGroup (Fin 2)
  let R := π.ker
  have hcont := ker_inf_commutator_le_lowerCentralSeries_two_sup hp2 hP hcard hπ
  let e := Group.SchurMultiplier.hopfFreeAddEquiv π hπ
  refine AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero fun x ↦ e.injective ?_
  rw [map_nsmul, map_zero]
  obtain ⟨r, hr⟩ := QuotientGroup.mk_surjective (e x).toMul
  have hex : e x = Additive.ofMul (QuotientGroup.mk r) := by rw [hr]; rfl
  rw [hex, ← ofMul_pow, ofMul_eq_zero, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff,
    Subgroup.mem_subgroupOf, Subgroup.coe_pow]
  exact pow_mem_of_mem_sup_normal hpow (hcont r.2)

/-! ### 3. Small-Order Regime ($n \le p + 1$, `maxclassexp.tex:172-189`) -/

/-- Section 4 (`maxclassexp.tex:172-189`): for a maximal-class $p$-group $P$ of order $p^n$ with
$p > 2$ and $n \le p + 1$, the Schur multiplier $\mathcal{M}(P)$ has exponent dividing $p$. -/
theorem exponent_schurMultiplier_dvd_prime_of_le_prime_add_one
    {p : ℕ} [Fact p.Prime] (hp2 : 2 < p) {P : Type*} [Group P]
    (hP : IsMaximalClassPGroup p P) {n : ℕ} (hcard : Nat.card P = p ^ n) (hn_le : n ≤ p + 1) :
    AddMonoid.exponent (Group.SchurMultiplier P) ∣ p := by
  have hp : p.Prime := Fact.out
  have hn3 : 3 ≤ n := hP.three_le_of_natCard_eq_pow hcard
  obtain ⟨π, hπ⟩ := exists_rank_two_presentation hP
  let F := FreeGroup (Fin 2)
  let R := π.ker
  let M := ⁅(⊤ : Subgroup F), R⁆
  have hγn : (⊤ : Subgroup F).lowerCentralSeries n ≤ M :=
    lowerCentralSeries_le_mutualCommutator hP hcard π
  obtain ⟨hallP, -⟩ := exponent_quotient_last_eq_prime_of_le_prime_add_one hp2 hP hcard hn_le
  have hallF : ∀ a : F, a ^ p ∈ (⊤ : Subgroup F).lowerCentralSeries (n - 2) ⊔ R := fun a ↦
    mem_lowerCentralSeries_sup_ker_of_surjective hπ (by simpa [map_pow] using hallP (π a))
  have hdesc : ∀ s : ℕ, s ≤ n - 2 →
      ∀ z ∈ (⊤ : Subgroup F).lowerCentralSeries (n - s), z ^ p ∈ M := fun s ↦ by
    induction s with
    | zero => intro _ z hz; rw [Nat.sub_zero] at hz; exact pow_mem (hγn hz) p
    | succ s ih =>
      intro hs
      let d := n - (s + 1)
      have hbot : (⊤ : Subgroup F).lowerCentralSeries (d + p - 1) ≤ M :=
        ((⊤ : Subgroup F).lowerCentralSeries_antitone (by omega : n ≤ d + p - 1)).trans hγn
      have hih : ∀ z ∈ (⊤ : Subgroup F).lowerCentralSeries (d + 1), z ^ p ∈ M := by
        rw [show d + 1 = n - s by omega]; exact ih (by omega)
      refine lowerCentralSeries_pow_prime_mem_of_comm_right hp (by omega) (by omega) hbot hih
        fun u hu a ↦ ?_
      have hle : ⁅(⊤ : Subgroup F).lowerCentralSeries (d - 1),
          (⊤ : Subgroup F).lowerCentralSeries (n - 2) ⊔ R⁆ ≤ M :=
        commutator_sup_le_of_normal
          ((Subgroup.commutator_lowerCentralSeries_le (d - 1) (n - 2)).trans
            (((⊤ : Subgroup F).lowerCentralSeries_antitone (by omega)).trans hγn))
          (Subgroup.commutator_mono le_top le_rfl)
      exact hle (Subgroup.commutator_mem_commutator hu (hallF a))
  have hγ2 : ∀ z ∈ (⊤ : Subgroup F).lowerCentralSeries 2, z ^ (p ^ 1) ∈ M := fun z hz ↦ by
    rw [pow_one]; exact hdesc (n - 2) le_rfl z (by rwa [show n - (n - 2) = 2 by omega])
  simpa only [pow_one] using
    exponent_schurMultiplier_dvd_of_lowerCentralSeries_two_pow hp2 hP hcard hπ hγ2

/-! ### 4. Large-Order Regime ($n > p + 1$, `maxclassexp.tex:190-213`) and Theorem 2 -/

private lemma pow_prime_mem_lowerCentralSeries_pred_of_prime_add_one_lt
    {p : ℕ} [Fact p.Prime] (hp2 : 2 < p) {P : Type*} [Group P]
    (hP : IsMaximalClassPGroup p P) {n : ℕ} (hcard : Nat.card P = p ^ n) (hn_gt : p + 1 < n)
    (x : P) : x ^ p ∈ (⊤ : Subgroup P).lowerCentralSeries (p - 1) := by
  let Np := (⊤ : Subgroup P).lowerCentralSeries p
  let Qp := P ⧸ Np
  have hQp : IsMaximalClassPGroup p Qp :=
    hP.quotient_lowerCentralSeries hcard (by omega) (by omega)
  have hcardQp : Nat.card Qp = p ^ (p + 1) :=
    hP.natCard_quotient_lowerCentralSeries hcard (by omega) (by omega)
  obtain ⟨hallQ, -⟩ :=
    exponent_quotient_last_eq_prime_of_le_prime_add_one hp2 hQp hcardQp le_rfl
  let q := QuotientGroup.mk' Np
  have hqx : q (x ^ p) ∈ (⊤ : Subgroup Qp).lowerCentralSeries (p - 1) := by
    rw [map_pow]
    simpa [show p + 1 - 2 = p - 1 by omega] using hallQ (q x)
  have hmem := mem_lowerCentralSeries_sup_ker_of_surjective (QuotientGroup.mk'_surjective Np) hqx
  rw [QuotientGroup.ker_mk'] at hmem
  have hsup : (⊤ : Subgroup P).lowerCentralSeries (p - 1) ⊔ Np =
      (⊤ : Subgroup P).lowerCentralSeries (p - 1) :=
    sup_eq_left.mpr ((⊤ : Subgroup P).lowerCentralSeries_antitone (by omega : p - 1 ≤ p))
  rwa [hsup] at hmem

private lemma lowerCentralSeries_pow_prime_mem_of_prime_add_one_lt
    {p : ℕ} [Fact p.Prime] (hp2 : 2 < p) {P : Type*} [Group P]
    (hP : IsMaximalClassPGroup p P) {n : ℕ} (hcard : Nat.card P = p ^ n) (hn_gt : p + 1 < n)
    {d : ℕ} (hd1 : 1 ≤ d) {y : P} (hy : y ∈ (⊤ : Subgroup P).lowerCentralSeries d) :
    y ^ p ∈ (⊤ : Subgroup P).lowerCentralSeries (d + p - 1) := by
  have hp : p.Prime := Fact.out
  have hcl : Group.nilpotencyClass P = n - 1 := hP.nilpotencyClass_eq_of_natCard_eq_pow hcard
  have : Group.IsNilpotent P := hP.isNilpotent
  have hbotP : (⊤ : Subgroup P).lowerCentralSeries (n - 1) = ⊥ :=
    Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr hcl.le
  have hpowP := pow_prime_mem_lowerCentralSeries_pred_of_prime_add_one_lt hp2 hP hcard hn_gt
  have hdesc : ∀ s : ℕ, s ≤ n - 2 →
      ∀ z ∈ (⊤ : Subgroup P).lowerCentralSeries (n - 1 - s),
        z ^ p ∈ (⊤ : Subgroup P).lowerCentralSeries (n - 1 - s + p - 1) := fun s ↦ by
    induction s with
    | zero => intro _ z hz; rw [Nat.sub_zero, hbotP, Subgroup.mem_bot] at hz; simp [hz]
    | succ s ih =>
      intro hs
      let m := n - 1 - (s + 1)
      have hih : ∀ z ∈ (⊤ : Subgroup P).lowerCentralSeries (m + 1),
          z ^ p ∈ (⊤ : Subgroup P).lowerCentralSeries (m + p - 1) := fun z hz ↦ by
        rw [show m + 1 = n - 1 - s by omega] at hz
        exact (⊤ : Subgroup P).lowerCentralSeries_antitone (by omega) (ih (by omega) z hz)
      refine lowerCentralSeries_pow_prime_mem_of_comm_right hp (by omega) (by omega) le_rfl hih
        fun u hu a ↦ ?_
      have hcomm := Subgroup.commutator_lowerCentralSeries_le (G := P) (m - 1) (p - 1)
      rw [show m - 1 + (p - 1) + 1 = m + p - 1 by omega] at hcomm
      exact hcomm (Subgroup.commutator_mem_commutator hu (hpowP a))
  by_cases hdn : n - 1 ≤ d
  · have hy1 := (⊤ : Subgroup P).lowerCentralSeries_antitone hdn hy
    rw [hbotP, Subgroup.mem_bot] at hy1; simp [hy1]
  · rw [show d = n - 1 - (n - 1 - d) by omega] at hy ⊢
    exact hdesc (n - 1 - d) (by omega) y hy

private lemma free_lowerCentralSeries_pow_prime_mem_of_prime_add_one_lt
    {p : ℕ} [Fact p.Prime] (hp2 : 2 < p) {P : Type*} [Group P]
    (hP : IsMaximalClassPGroup p P) {n : ℕ} (hcard : Nat.card P = p ^ n) (hn_gt : p + 1 < n)
    {F : Type*} [Group F] {π : F →* P} (hπ : Function.Surjective π) {m : ℕ} (hm2 : 2 ≤ m)
    {z : F} (hz : z ∈ (⊤ : Subgroup F).lowerCentralSeries m) :
    z ^ p ∈ (⊤ : Subgroup F).lowerCentralSeries (m + p - 1) ⊔ ⁅(⊤ : Subgroup F), π.ker⁆ := by
  have hp : p.Prime := Fact.out
  let R := π.ker
  let M_RF := ⁅(⊤ : Subgroup F), R⁆
  have hγn := lowerCentralSeries_le_mutualCommutator hP hcard π
  have hpowF : ∀ {d : ℕ}, 1 ≤ d → ∀ x ∈ (⊤ : Subgroup F).lowerCentralSeries d,
      x ^ p ∈ (⊤ : Subgroup F).lowerCentralSeries (d + p - 1) ⊔ R := fun {d} hd1 x hx ↦ by
    have hπx : π x ∈ (⊤ : Subgroup P).lowerCentralSeries d := by
      have hm := Subgroup.mem_map_of_mem π hx; rw [Subgroup.map_lowerCentralSeries] at hm
      exact Subgroup.lowerCentralSeries_mono d le_top hm
    have hpow := lowerCentralSeries_pow_prime_mem_of_prime_add_one_lt hp2 hP hcard hn_gt hd1 hπx
    exact mem_lowerCentralSeries_sup_ker_of_surjective hπ (by simpa [map_pow] using hpow)
  have hcommF : ∀ {d : ℕ}, 1 ≤ d → ∀ x ∈ (⊤ : Subgroup F).lowerCentralSeries d, ∀ y : F,
      ⁅x ^ p, y⁆ ∈ (⊤ : Subgroup F).lowerCentralSeries (d + p) ⊔ M_RF := fun {d} hd1 x hx y ↦ by
    have hle : ⁅(⊤ : Subgroup F), (⊤ : Subgroup F).lowerCentralSeries (d + p - 1) ⊔ R⁆ ≤
        (⊤ : Subgroup F).lowerCentralSeries (d + p) ⊔ M_RF := by
      refine commutator_sup_le_of_normal ?_ le_sup_right
      rw [Subgroup.commutator_comm, ← Subgroup.lowerCentralSeries_succ,
        show d + p - 1 + 1 = d + p by omega]; exact le_sup_left
    rw [← commutatorElement_inv]
    exact inv_mem (hle (Subgroup.commutator_mem_commutator (Subgroup.mem_top y) (hpowF hd1 x hx)))
  have hdesc : ∀ s : ℕ, s ≤ n - 2 →
      ∀ w ∈ (⊤ : Subgroup F).lowerCentralSeries (n - s),
        w ^ p ∈ (⊤ : Subgroup F).lowerCentralSeries (n - s + p - 1) ⊔ M_RF := fun s ↦ by
    induction s with
    | zero =>
      intro _ w hw; rw [Nat.sub_zero] at hw; exact Subgroup.mem_sup_right (pow_mem (hγn hw) p)
    | succ s ih =>
      intro hs
      let d := n - (s + 1)
      let M_d := (⊤ : Subgroup F).lowerCentralSeries (d + p - 1) ⊔ M_RF
      have hih : ∀ w ∈ (⊤ : Subgroup F).lowerCentralSeries (d + 1), w ^ p ∈ M_d := fun w hw ↦ by
        rw [show d + 1 = n - s by omega] at hw
        have hle_d : (⊤ : Subgroup F).lowerCentralSeries (n - s + p - 1) ⊔ M_RF ≤ M_d :=
          sup_le_sup_right ((⊤ : Subgroup F).lowerCentralSeries_antitone (by omega)) M_RF
        exact hle_d (ih (by omega) w hw)
      refine lowerCentralSeries_pow_prime_mem_of_comm_left hp (by omega) (by omega) le_sup_left hih
        fun x hx y ↦ ?_
      simpa [M_d, show d - 1 + p = d + p - 1 by omega] using hcommF (by omega : 1 ≤ d - 1) x hx y
  by_cases hmn : n ≤ m
  · exact Subgroup.mem_sup_right
      (pow_mem (hγn ((⊤ : Subgroup F).lowerCentralSeries_antitone hmn hz)) p)
  · rw [show m = n - (n - m) by omega] at hz ⊢; exact hdesc (n - m) (by omega) z hz

private lemma exponent_schurMultiplier_dvd_of_prime_add_one_lt
    {p : ℕ} [Fact p.Prime] (hp2 : 2 < p) {P : Type*} [Group P]
    (hP : IsMaximalClassPGroup p P) {n : ℕ} (hcard : Nat.card P = p ^ n) (hn_gt : p + 1 < n) :
    AddMonoid.exponent (Group.SchurMultiplier P) ∣ p ^ Nat.ceil ((n - 2 : ℚ) / (p - 1)) := by
  obtain ⟨π, hπ⟩ := exists_rank_two_presentation hP
  let F := FreeGroup (Fin 2)
  let M_RF := ⁅(⊤ : Subgroup F), π.ker⁆
  have hγn := lowerCentralSeries_le_mutualCommutator hP hcard π
  have hiter : ∀ (j : ℕ) {z : F}, z ∈ (⊤ : Subgroup F).lowerCentralSeries 2 →
      z ^ (p ^ j) ∈ (⊤ : Subgroup F).lowerCentralSeries (2 + j * (p - 1)) ⊔ M_RF := fun j ↦ by
    induction j with
    | zero => intro z hz; simpa using Subgroup.mem_sup_left (T := M_RF) hz
    | succ j ih =>
      intro z hz
      let m := 2 + j * (p - 1)
      let N_next := (⊤ : Subgroup F).lowerCentralSeries (2 + (j + 1) * (p - 1)) ⊔ M_RF
      have hle_sup : (⊤ : Subgroup F).lowerCentralSeries m ⊔ M_RF ≤
          (⊤ : Subgroup F).lowerCentralSeries m ⊔ N_next := sup_le_sup_left le_sup_right _
      have hH : ∀ u ∈ (⊤ : Subgroup F).lowerCentralSeries m, u ^ p ∈ N_next := fun u hu ↦ by
        simpa [N_next, m, show 2 + j * (p - 1) + p - 1 = 2 + (j + 1) * (p - 1) by
          rw [Nat.succ_mul]; omega] using
          free_lowerCentralSeries_pow_prime_mem_of_prime_add_one_lt hp2 hP hcard hn_gt hπ
            (by omega : 2 ≤ m) hu
      rw [pow_succ, pow_mul]; exact pow_mem_of_mem_sup_normal hH (hle_sup (ih hz))
  set k := Nat.ceil ((n - 2 : ℚ) / (p - 1))
  have hnk : n ≤ 2 + k * (p - 1) := by
    have hp_pos : (0 : ℚ) < (p : ℚ) - 1 := sub_pos.mpr (by exact_mod_cast (show 1 < p by omega))
    have hnat : ((n - 2 : ℕ) : ℚ) ≤ ((k * (p - 1) : ℕ) : ℚ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_sub (by omega)]
      exact (div_le_iff₀ hp_pos).mp (Nat.le_ceil _)
    have hle := Nat.cast_le.mp hnat; omega
  refine exponent_schurMultiplier_dvd_of_lowerCentralSeries_two_pow hp2 hP hcard hπ fun z hz ↦ ?_
  have hsup : (⊤ : Subgroup F).lowerCentralSeries (2 + k * (p - 1)) ⊔ M_RF = M_RF :=
    sup_eq_right.mpr (((⊤ : Subgroup F).lowerCentralSeries_antitone hnk).trans hγn)
  simpa only [hsup] using hiter k hz

/-- **Theorem 2 (divisibility form)** (`maxclassexp.tex:46-50, 166-214`): for a maximal-class
$p$-group $P$ of order $p^n$ with $p, n > 2$, the exponent of the Schur multiplier $\mathcal{M}(P)$
divides $p^k$, where $k = \lceil (n - 2) / (p - 1) \rceil$. -/
theorem exponent_schurMultiplier_dvd
    {p : ℕ} [Fact p.Prime] (hp2 : 2 < p) {P : Type*} [Group P]
    (hP : IsMaximalClassPGroup p P) {n : ℕ} (hcard : Nat.card P = p ^ n) :
    AddMonoid.exponent (Group.SchurMultiplier P) ∣ p ^ Nat.ceil ((n - 2 : ℚ) / (p - 1)) := by
  have hn3 : 3 ≤ n := hP.three_le_of_natCard_eq_pow hcard
  rcases le_or_gt n (p + 1) with hn_le | hn_gt
  · have hceil_eq : Nat.ceil ((n - 2 : ℚ) / (p - 1)) = 1 := by
      have hp_pos : (0 : ℚ) < (p : ℚ) - 1 := sub_pos.mpr (by exact_mod_cast (show 1 < p by omega))
      have hn_pos : (0 : ℚ) < (n : ℚ) - 2 := sub_pos.mpr (by exact_mod_cast (show 2 < n by omega))
      have hn_le_p : (n : ℚ) - 2 ≤ (p : ℚ) - 1 := by
        have h : ((n - 2 : ℕ) : ℚ) ≤ ((p - 1 : ℕ) : ℚ) := by
          exact_mod_cast (by omega : n - 2 ≤ p - 1)
        rwa [Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at h
      rw [Nat.ceil_eq_iff (by decide : 1 ≠ 0)]
      exact ⟨by simpa using div_pos hn_pos hp_pos, by simpa using (div_le_one hp_pos).mpr hn_le_p⟩
    rw [hceil_eq, pow_one]
    exact exponent_schurMultiplier_dvd_prime_of_le_prime_add_one hp2 hP hcard hn_le
  · exact exponent_schurMultiplier_dvd_of_prime_add_one_lt hp2 hP hcard hn_gt

/-- **Theorem 2** (`maxclassexp.tex:46-50`): for a maximal-class $p$-group $P$ of order $p^n$ with
$p, n > 2$, the Schur multiplier $\mathcal{M}(P)$ has exponent at most $p^k$, where
$k = \lceil (n - 2) / (p - 1) \rceil$. -/
theorem exponent_schurMultiplier_le
    {p : ℕ} [Fact p.Prime] (hp2 : 2 < p) {P : Type*} [Group P]
    (hP : IsMaximalClassPGroup p P) {n : ℕ} (hcard : Nat.card P = p ^ n) :
    AddMonoid.exponent (Group.SchurMultiplier P) ≤ p ^ Nat.ceil ((n - 2 : ℚ) / (p - 1)) :=
  Nat.le_of_dvd (pow_pos (Fact.out : p.Prime).pos _) (exponent_schurMultiplier_dvd hp2 hP hcard)

/-! ### 5. Intended-Domain Non-Vacuity Specializations -/

/-- Intended-domain specialization at $n = 3$: for every prime $p > 2$, the Heisenberg group
`TauCeti.HeisenbergGroup (ZMod p)` is a maximal-class $p$-group of order $p^3$ whose Schur
multiplier has exponent dividing $p$. -/
theorem exponent_schurMultiplier_heisenbergGroup_dvd {p : ℕ} [Fact p.Prime] (hp2 : 2 < p) :
    IsMaximalClassPGroup p (TauCeti.HeisenbergGroup (ZMod p)) ∧
      Nat.card (TauCeti.HeisenbergGroup (ZMod p)) = p ^ 3 ∧
      AddMonoid.exponent (Group.SchurMultiplier (TauCeti.HeisenbergGroup (ZMod p))) ∣ p := by
  have hP := isMaximalClassPGroup_heisenbergGroup_zmod (p := p)
  have hcard : Nat.card (TauCeti.HeisenbergGroup (ZMod p)) = p ^ 3 := by
    rw [TauCeti.HeisenbergGroup.card_eq, Nat.card_zmod]
  exact ⟨hP, hcard, exponent_schurMultiplier_dvd_prime_of_le_prime_add_one hp2 hP hcard (by omega)⟩

/-- Intended-domain specialization at $(p, n) = (5, 4)$: `Group.UnipotentShiftFiveThree` is a
maximal-class $5$-group of order $5^4$ whose Schur multiplier has exponent dividing and at most
$5 = 5^{\lceil (4 - 2) / (5 - 1) \rceil}$. -/
theorem exponent_schurMultiplier_unipotentShiftFiveThree_dvd :
    IsMaximalClassPGroup 5 Group.UnipotentShiftFiveThree ∧
      Nat.card Group.UnipotentShiftFiveThree = 5 ^ 4 ∧
      AddMonoid.exponent (Group.SchurMultiplier Group.UnipotentShiftFiveThree) ∣ 5 ∧
      AddMonoid.exponent (Group.SchurMultiplier Group.UnipotentShiftFiveThree) ≤ 5 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hceil : Nat.ceil ((4 - 2 : ℚ) / (5 - 1)) = 1 := by
    rw [Nat.ceil_eq_iff (by decide : 1 ≠ 0)]; norm_num
  have hP := Group.isMaximalClassPGroup_five_unipotentShiftFiveThree
  have hcard := Group.natCard_unipotentShiftFiveThree
  exact ⟨hP, hcard, by simpa [hceil] using exponent_schurMultiplier_dvd (by decide) hP hcard,
    by simpa [hceil] using exponent_schurMultiplier_le (by decide) hP hcard⟩

end Papers.arxiv_2607_21041
end

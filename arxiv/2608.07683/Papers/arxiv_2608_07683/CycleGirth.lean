module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ran J. Tessler, Elad Tzalik, "The Structure
   of Cycles in Projective Geometry over $\mathbb{F}_q$", arXiv:2608.07683,
   https://arxiv.org/abs/2608.07683. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_07683.LowDimCycles
public import Papers.arxiv_2608_07683.RelativeTwoCycle

import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cycle Girth Classification and Quotient-Link Defect Estimates

This module completes the determination of the cycle girth $\gamma_d(V; K)$ in all degrees
$1 \le d < \dim_{\mathbb{F}_q} V$ over a field $K$ satisfying $(q + 1) 1_K = 0$, and establishes
the quotient-link defect identity and non-neighbor bound for cycles in degree $d \ge 4$.

## Main declarations

- **Higher-degree minimum support and sharpness**: `cycle_support_ge_of_three_le`,
  `boundaryMap_basisChain_mem_cycles`, `boundaryMap_basisChain_support`,
  `boundaryMap_basisChain_support_card`, `boundaryMap_basisChain_ne_zero`, `cycleGirth_ge_three`.
- **Low-dimensional and general cycle girth classification**: `low_dimensional_cycles`,
  `cycleGirth_classification`, `cycleGirth_fin_classification`.
- **Quotient-link defect**: `quotient_link_defect_identity`, `qInt_succ_div_pow_le`,
  `quotient_link_defect_bound`, `quotient_link_defect_card_le`.

## Source correspondence

- `support.tex` (minimum support for $d \ge 3$): `cycle_support_ge_of_three_le`,
  `boundaryMap_basisChain_mem_cycles`, `boundaryMap_basisChain_support`,
  `boundaryMap_basisChain_support_card`, `boundaryMap_basisChain_ne_zero`, `cycleGirth_ge_three`.
- `support.tex`: `low_dimensional_cycles`.
- `intro.tex`: `cycleGirth_classification`,
  `cycleGirth_fin_classification`.
- `support.tex`: `quotient_link_defect_identity`.
- `support.tex`: `qInt_succ_div_pow_le`,
  `quotient_link_defect_bound`, `quotient_link_defect_card_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_07683

/-! ### 1. Arithmetic and Subspace Intersection Helpers -/

section Helpers

private lemma two_le_natCard_field (Fq : Type*) [Field Fq] [Finite Fq] :
    2 ≤ Nat.card Fq := by
  cases nonempty_fintype Fq
  rw [Nat.card_eq_fintype_card]
  exact Fintype.one_lt_card

private lemma finrank_inf_lt_of_ne {Fq V : Type*} [Field Fq] [AddCommGroup V] [Module Fq V]
    {d : ℕ} {U₀ U : Grassmannian Fq d V} (hne : U ≠ U₀) :
    Module.finrank Fq ↥(U₀.submodule ⊓ U.submodule) < d := by
  have hlt : U₀.submodule ⊓ U.submodule < U₀.submodule := by
    refine lt_of_le_of_ne inf_le_left fun heq ↦ hne (Grassmannian.ext ?_)
    have hle : U₀.submodule ≤ U.submodule := inf_eq_left.mp heq
    exact (Submodule.eq_of_le_of_finrank_eq hle
      (U₀.finrank_submodule.trans U.finrank_submodule.symm)).symm
  exact (Submodule.finrank_lt_finrank_of_lt hlt).trans_eq U₀.finrank_submodule

private lemma finrank_inf_le_pred_of_ne {Fq V : Type*} [Field Fq] [AddCommGroup V] [Module Fq V]
    {d : ℕ} {U₀ U : Grassmannian Fq d V} (hne : U ≠ U₀) :
    Module.finrank Fq ↥(U₀.submodule ⊓ U.submodule) ≤ d - 1 := by
  have hlt := finrank_inf_lt_of_ne hne
  omega

end Helpers

/-! ### 2. Minimum Support Bound in Degrees Three and Higher -/

section HigherDegreeSupport

private lemma cycle_support_ge_add_three {Fq K : Type*} [Field Fq] [Finite Fq] [CommRing K]
    (hq : (Nat.card Fq : K) + 1 = 0) :
    ∀ (k : ℕ) {V : Type*} [AddCommGroup V] [Module Fq V] [FiniteDimensional Fq V]
      {α : Chain Fq K V (k + 3)}, α ≠ 0 → α ∈ cycles Fq K V (k + 3) →
      qInt (Nat.card Fq) (k + 4) ≤ α.support.card
  | 0, V, _, _, _, α, hα0, hα => three_cycle_support_ge hq hα0 hα
  | k + 1, V, _, _, _, α, hα0, hα => by
    classical
    let q := Nat.card Fq
    let d := k + 3
    obtain ⟨U₀, hU₀⟩ := Finsupp.support_nonempty_iff.mpr hα0
    have hlink_ge : ∀ ℓ ∈ subFinset U₀.submodule 1,
        qInt q (d + 1) ≤ (quotientLink α ℓ).support.card := fun ℓ hℓ ↦ by
      have hℓU₀ : ℓ.submodule ≤ U₀.submodule := mem_subFinset.mp hℓ
      have hlink0 : quotientLink α ℓ ≠ 0 :=
        quotientLink_ne_zero (by omega : 1 ≤ d + 1) ⟨U₀, hU₀, hℓU₀⟩
      have hlinkcyc : quotientLink α ℓ ∈ cycles Fq K (V ⧸ ℓ.submodule) d :=
        quotientLink_mem_cycles (by omega : 2 ≤ d + 1) ℓ hα
      exact cycle_support_ge_add_three hq k hlink0 hlinkcyc
    have hsub_card : (subFinset U₀.submodule 1).card = qInt q (d + 1) := by
      rw [card_subFinset, U₀.finrank_submodule, ← qInt_eq_qBinom]
    have hsum_ge : qInt q (d + 1) * qInt q (d + 1) ≤
        ∑ ℓ ∈ subFinset U₀.submodule 1, (quotientLink α ℓ).support.card := by
      calc qInt q (d + 1) * qInt q (d + 1)
          = ∑ _ℓ ∈ subFinset U₀.submodule 1, qInt q (d + 1) := by
              rw [Finset.sum_const, hsub_card, smul_eq_mul]
        _ ≤ ∑ ℓ ∈ subFinset U₀.submodule 1, (quotientLink α ℓ).support.card :=
              Finset.sum_le_sum hlink_ge
    have hcount := sum_quotientLink_support_card (by omega : 2 ≤ d + 1) α hU₀
    have hinf_le :
        ∑ U ∈ α.support.erase U₀,
            qInt q (Module.finrank Fq ↥(U₀.submodule ⊓ U.submodule)) ≤
          (α.support.card - 1) * qInt q d := by
      calc ∑ U ∈ α.support.erase U₀,
              qInt q (Module.finrank Fq ↥(U₀.submodule ⊓ U.submodule))
          ≤ ∑ _U ∈ α.support.erase U₀, qInt q d := by
              refine Finset.sum_le_sum fun U hU ↦ qInt_mono q ?_
              have hne : U ≠ U₀ := (Finset.mem_erase.mp hU).1
              have hle := finrank_inf_le_pred_of_ne hne
              simpa [d] using hle
        _ = (α.support.card - 1) * qInt q d := by
              rw [Finset.sum_const, Finset.card_erase_of_mem hU₀, smul_eq_mul]
    have hcomb : qInt q (d + 1) * qInt q (d + 1) ≤
        qInt q (d + 1) + (α.support.card - 1) * qInt q d := by
      calc qInt q (d + 1) * qInt q (d + 1)
          ≤ ∑ ℓ ∈ subFinset U₀.submodule 1, (quotientLink α ℓ).support.card := hsum_ge
        _ = qInt q (d + 1) +
              ∑ U ∈ α.support.erase U₀,
                qInt q (Module.finrank Fq ↥(U₀.submodule ⊓ U.submodule)) := hcount
        _ ≤ qInt q (d + 1) + (α.support.card - 1) * qInt q d := Nat.add_le_add_left hinf_le _
    have hdecomp : qInt q (d + 1) * qInt q (d + 1) =
        qInt q (d + 1) + q * qInt q (d + 1) * qInt q d := by
      conv_lhs => rhs; rw [qInt_succ']
      ring
    rw [hdecomp] at hcomb
    have hmul : (q * qInt q (d + 1)) * qInt q d ≤ (α.support.card - 1) * qInt q d := by
      omega
    have hdiv : q * qInt q (d + 1) ≤ α.support.card - 1 :=
      Nat.le_of_mul_le_mul_right hmul (qInt_pos q (by omega : 0 < d))
    have hpos : 1 ≤ α.support.card := Finset.card_pos.mpr ⟨U₀, hU₀⟩
    have hstep : qInt q (d + 2) = 1 + q * qInt q (d + 1) := qInt_succ' q (d + 1)
    change qInt q (d + 2) ≤ α.support.card
    omega

/-- Over any commutative ring $K$ satisfying $(q + 1) 1_K = 0$, every nonzero $d$-cycle
$\alpha \in Z_d(V; K)$ with $d \ge 3$ has support size at least $[d + 1]_q$. -/
theorem cycle_support_ge_of_three_le {Fq K V : Type*} [Field Fq] [Finite Fq] [CommRing K]
    [AddCommGroup V] [Module Fq V] [FiniteDimensional Fq V]
    {d : ℕ} (hd : 3 ≤ d) (hq : (Nat.card Fq : K) + 1 = 0)
    {α : Chain Fq K V d} (hα0 : α ≠ 0) (hα : α ∈ cycles Fq K V d) :
    qInt (Nat.card Fq) (d + 1) ≤ α.support.card := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  exact cycle_support_ge_add_three hq k hα0 hα

end HigherDegreeSupport

/-! ### 3. Boundary of a $(d + 1)$-Subspace and Cycle Girth in Degrees $\ge 3$ -/

section BoundarySharpness

variable {Fq K V : Type*} [Field Fq] [Finite Fq] [CommRing K]
  [AddCommGroup V] [Module Fq V] [FiniteDimensional Fq V]

/-- Whenever $(q + 1) 1_K = 0$, the boundary $\partial_{d+1}[E]$ of any $(d + 1)$-subspace $E$
is a $d$-cycle. -/
theorem boundaryMap_basisChain_mem_cycles (hq : (Nat.card Fq : K) + 1 = 0)
    {d : ℕ} (E : Grassmannian Fq (d + 1) V) :
    (boundaryMap (d + 1) (basisChain E : Chain Fq K V (d + 1))) ∈ cycles Fq K V d :=
  mem_cycles_iff.mpr (boundaryMap_comp_boundaryMap hq d (basisChain E))

/-- Over any nontrivial commutative ring $K$, the support of $\partial_{d+1}[E]$ is precisely
the set of $d$-dimensional subspaces of $E$. -/
theorem boundaryMap_basisChain_support [Nontrivial K] {d : ℕ}
    (E : Grassmannian Fq (d + 1) V) :
    (boundaryMap (d + 1) (basisChain E : Chain Fq K V (d + 1))).support =
      subFinset E.submodule d := by
  classical
  rw [Finset.ext_iff]
  intro (W₀ : Grassmannian Fq d V)
  rw [Finsupp.mem_support_iff, boundaryMap_basisChain, Finset.sum_apply']
  by_cases hW₀ : W₀ ∈ subFinset E.submodule d
  · have hsum : (∑ W ∈ subFinset E.submodule d, (basisChain W : Chain Fq K V d) W₀) = 1 := by
      rw [Finset.sum_eq_single W₀]
      · exact basisChain_apply_self W₀
      · intro W _ hne; exact basisChain_apply_of_ne hne
      · intro hnot; exact (hnot hW₀).elim
    rw [hsum]
    simp [hW₀, one_ne_zero]
  · have hsum : (∑ W ∈ subFinset E.submodule d, (basisChain W : Chain Fq K V d) W₀) = 0 :=
      Finset.sum_eq_zero fun W hW ↦
        basisChain_apply_of_ne fun heq ↦ hW₀ (heq ▸ hW)
    rw [hsum]
    simp [hW₀]

/-- Over any nontrivial commutative ring $K$, the support size of $\partial_{d+1}[E]$ equals
$[d + 1]_q$. -/
theorem boundaryMap_basisChain_support_card [Nontrivial K] {d : ℕ}
    (E : Grassmannian Fq (d + 1) V) :
    (boundaryMap (d + 1) (basisChain E : Chain Fq K V (d + 1))).support.card =
      qInt (Nat.card Fq) (d + 1) := by
  rw [boundaryMap_basisChain_support, card_subFinset, E.finrank_submodule,
    ← qBinom_symm (Nat.card Fq) (Nat.le_succ d), show d + 1 - d = 1 by omega, ← qInt_eq_qBinom]

/-- Over any nontrivial commutative ring $K$, $\partial_{d+1}[E]$ is nonzero. -/
theorem boundaryMap_basisChain_ne_zero [Nontrivial K] {d : ℕ}
    (E : Grassmannian Fq (d + 1) V) :
    (boundaryMap (d + 1) (basisChain E : Chain Fq K V (d + 1))) ≠ 0 := by
  rw [← Finsupp.support_nonempty_iff, ← Finset.card_pos, boundaryMap_basisChain_support_card]
  exact qInt_pos (Nat.card Fq) (Nat.succ_pos d)

/-- For $3 \le d < \dim_{\mathbb{F}_q} V$ and a nontrivial commutative ring $K$ satisfying
$(q + 1) 1_K = 0$, the cycle girth $\gamma_d(V; K)$ equals $[d + 1]_q$. -/
theorem cycleGirth_ge_three [Nontrivial K] {d : ℕ} (hd : 3 ≤ d)
    (hdV : d < Module.finrank Fq V) (hq : (Nat.card Fq : K) + 1 = 0) :
    cycleGirth Fq K V d = qInt (Nat.card Fq) (d + 1) := by
  obtain ⟨Esub, -, hEdim⟩ :=
    Submodule.exists_le_and_finrank_eq (⊤ : Submodule Fq V) (h := d + 1)
      (by rw [finrank_top]; exact hdV)
  let E : Grassmannian Fq (d + 1) V := ⟨Esub, inferInstance, hEdim⟩
  let β : Chain Fq K V d := boundaryMap (d + 1) (basisChain E)
  have hβ0 : β ≠ 0 := boundaryMap_basisChain_ne_zero E
  have hβcyc : β ∈ cycles Fq K V d := boundaryMap_basisChain_mem_cycles hq E
  have hβcard : β.support.card = qInt (Nat.card Fq) (d + 1) :=
    boundaryMap_basisChain_support_card E
  refine le_antisymm ?_ ?_
  · rw [← hβcard]; exact cycleGirth_le hβ0 hβcyc
  · exact le_cycleGirth ⟨β, hβ0, hβcyc⟩ fun α hα0 hαcyc ↦
      cycle_support_ge_of_three_le hd hq hα0 hαcyc

end BoundarySharpness

/-! ### 4. Complete Classification of Cycle Girth -/

section CycleGirthClassification

/-- Combined classification of low-dimensional cycles (`d = 1` and `d = 2`) over a finite field
$\mathbb{F}_q$ and any nontrivial commutative ring $K$ satisfying $(q + 1) 1_K = 0$:
$Z_1(V; K) = 0$ for $\dim V \le 1$ and $\gamma_1(V; K) = 2$ for $\dim V \ge 2$;
$Z_2(V; K) = 0$ for $\dim V \le 2$, $\gamma_2(V; K) = [3]_q$ for $\dim V = 3$, and
$\gamma_2(V; K) = 2(q + 1)$ for $\dim V \ge 4$. -/
theorem low_dimensional_cycles {Fq K V : Type*} [Field Fq] [Finite Fq] [CommRing K]
    [Nontrivial K] [AddCommGroup V] [Module Fq V] [FiniteDimensional Fq V]
    (hq : (Nat.card Fq : K) + 1 = 0) :
    (Module.finrank Fq V ≤ 1 → cycles Fq K V 1 = ⊥) ∧
    (2 ≤ Module.finrank Fq V → cycleGirth Fq K V 1 = 2) ∧
    (Module.finrank Fq V ≤ 2 → cycles Fq K V 2 = ⊥) ∧
    (Module.finrank Fq V = 3 → cycleGirth Fq K V 2 = qInt (Nat.card Fq) 3) ∧
    (4 ≤ Module.finrank Fq V → cycleGirth Fq K V 2 = 2 * (Nat.card Fq + 1)) :=
  ⟨cycles_one_eq_bot_of_finrank_le_one, cycleGirth_one,
    cycles_two_eq_bot_of_finrank_le_two, fun h ↦ cycleGirth_two_finrank_three h hq,
    fun h ↦ cycleGirth_two_ge_four h hq⟩

/-- Complete classification of the cycle girth $\gamma_d(V; K)$ over a finite field $\mathbb{F}_q$
and a field $K$ satisfying $(q + 1) 1_K = 0$ for $1 \le d < \dim_{\mathbb{F}_q} V$, together with
the fact that for $d \ge 3$ every $(d + 1)$-space $E$ has boundary $\partial_{d+1}[E]$ attaining
the minimum. -/
theorem cycleGirth_classification {Fq K V : Type*} [Field Fq] [Finite Fq] [Field K]
    [AddCommGroup V] [Module Fq V] [FiniteDimensional Fq V] {n d : ℕ}
    (hq : (Nat.card Fq : K) + 1 = 0) (hn : Module.finrank Fq V = n)
    (hd1 : 1 ≤ d) (hdn : d < n) :
    (cycleGirth Fq K V d =
      if d = 1 then 2
      else if d = 2 ∧ n = 3 then qInt (Nat.card Fq) 3
      else if d = 2 ∧ 4 ≤ n then 2 * (Nat.card Fq + 1)
      else qInt (Nat.card Fq) (d + 1)) ∧
    (3 ≤ d → ∀ E : Grassmannian Fq (d + 1) V,
      (boundaryMap (d + 1) (basisChain E : Chain Fq K V (d + 1))) ≠ 0 ∧
      (boundaryMap (d + 1) (basisChain E : Chain Fq K V (d + 1))) ∈ cycles Fq K V d ∧
      (boundaryMap (d + 1) (basisChain E : Chain Fq K V (d + 1))).support.card =
        cycleGirth Fq K V d) := by
  have hval : cycleGirth Fq K V d =
      if d = 1 then 2
      else if d = 2 ∧ n = 3 then qInt (Nat.card Fq) 3
      else if d = 2 ∧ 4 ≤ n then 2 * (Nat.card Fq + 1)
      else qInt (Nat.card Fq) (d + 1) := by
    by_cases hd_one : d = 1
    · subst hd_one
      simp only [↓reduceIte]
      exact cycleGirth_one (by rw [hn]; omega)
    · by_cases hd_two : d = 2
      · subst hd_two
        by_cases hn3 : n = 3
        · simp only [hn3, OfNat.ofNat_ne_one, ↓reduceIte, and_self]
          exact cycleGirth_two_finrank_three (hn.trans hn3) hq
        · have hn4 : 4 ≤ n := by omega
          simp only [OfNat.ofNat_ne_one, ↓reduceIte, true_and, hn3, hn4, and_self]
          exact cycleGirth_two_ge_four (by rw [hn]; exact hn4) hq
      · have hd3 : 3 ≤ d := by omega
        simp only [hd_one, ↓reduceIte, hd_two, false_and]
        exact cycleGirth_ge_three hd3 (hn.symm ▸ hdn) hq
  refine ⟨hval, fun hd3 E ↦ ?_⟩
  refine ⟨boundaryMap_basisChain_ne_zero E, boundaryMap_basisChain_mem_cycles hq E, ?_⟩
  rw [boundaryMap_basisChain_support_card, cycleGirth_ge_three hd3 (hn.symm ▸ hdn) hq]

/-- Specialization of `cycleGirth_classification` to the coordinate space $\mathbb{F}_q^n$. -/
theorem cycleGirth_fin_classification {Fq K : Type*} [Field Fq] [Finite Fq] [Field K]
    {n d : ℕ} (hq : (Nat.card Fq : K) + 1 = 0) (hd1 : 1 ≤ d) (hdn : d < n) :
    (cycleGirth Fq K (Fin n → Fq) d =
      if d = 1 then 2
      else if d = 2 ∧ n = 3 then qInt (Nat.card Fq) 3
      else if d = 2 ∧ 4 ≤ n then 2 * (Nat.card Fq + 1)
      else qInt (Nat.card Fq) (d + 1)) ∧
    (3 ≤ d → ∀ E : Grassmannian Fq (d + 1) (Fin n → Fq),
      (boundaryMap (d + 1) (basisChain E : Chain Fq K (Fin n → Fq) (d + 1))) ≠ 0 ∧
      (boundaryMap (d + 1) (basisChain E : Chain Fq K (Fin n → Fq) (d + 1))) ∈
        cycles Fq K (Fin n → Fq) d ∧
      (boundaryMap (d + 1) (basisChain E : Chain Fq K (Fin n → Fq) (d + 1))).support.card =
        cycleGirth Fq K (Fin n → Fq) d) :=
  cycleGirth_classification hq (Module.finrank_fin_fun Fq) hd1 hdn

end CycleGirthClassification

/-! ### 5. Quotient-Link Defect Identity and Non-Neighbor Bound -/

section QuotientLinkDefect

variable {Fq K V : Type*} [Field Fq] [Finite Fq] [CommRing K]
  [AddCommGroup V] [Module Fq V] [FiniteDimensional Fq V]

/-- Quotient-link defect identity for $d \ge 4$: for any nonzero $d$-cycle $\alpha$ and
$U_0 \in \mathrm{supp}(\alpha)$, letting $\delta = |\alpha| - [d + 1]_q \ge 0$, we have
$\delta [d - 1]_q = \sum_{U \in \mathrm{supp}(\alpha) \setminus \{U_0\}}
([d - 1]_q - [\dim(U_0 \sqcap U)]_q) + \sum_{\ell \in \mathrm{Gr}_1(U_0)}
(|\alpha_\ell| - [d]_q)$. -/
theorem quotient_link_defect_identity {d : ℕ} (hd : 4 ≤ d)
    (hq : (Nat.card Fq : K) + 1 = 0) {α : Chain Fq K V d} (hα0 : α ≠ 0)
    (hα : α ∈ cycles Fq K V d) {U₀ : Grassmannian Fq d V} (hU₀ : U₀ ∈ α.support)
    [DecidableEq (Grassmannian Fq d V)] :
    (α.support.card - qInt (Nat.card Fq) (d + 1)) * qInt (Nat.card Fq) (d - 1) =
      (∑ U ∈ α.support.erase U₀,
        (qInt (Nat.card Fq) (d - 1) -
          qInt (Nat.card Fq) (Module.finrank Fq ↥(U₀.submodule ⊓ U.submodule)))) +
      ∑ ℓ ∈ subFinset U₀.submodule 1,
        ((quotientLink α ℓ).support.card - qInt (Nat.card Fq) d) := by
  classical
  let q := Nat.card Fq
  have hge_supp : qInt q (d + 1) ≤ α.support.card :=
    cycle_support_ge_of_three_le (by omega) hq hα0 hα
  have hpos_supp : 1 ≤ α.support.card := Finset.card_pos.mpr ⟨U₀, hU₀⟩
  have hge_inf : ∀ U ∈ α.support.erase U₀,
      qInt q (Module.finrank Fq ↥(U₀.submodule ⊓ U.submodule)) ≤ qInt q (d - 1) :=
    fun U hU ↦ qInt_mono q (finrank_inf_le_pred_of_ne (Finset.mem_erase.mp hU).1)
  have hge_link : ∀ ℓ ∈ subFinset U₀.submodule 1,
      qInt q d ≤ (quotientLink α ℓ).support.card := fun ℓ hℓ ↦ by
    have hℓU₀ : ℓ.submodule ≤ U₀.submodule := mem_subFinset.mp hℓ
    have hlink0 : quotientLink α ℓ ≠ 0 :=
      quotientLink_ne_zero (by omega : 1 ≤ d) ⟨U₀, hU₀, hℓU₀⟩
    have hlinkcyc : quotientLink α ℓ ∈ cycles Fq K (V ⧸ ℓ.submodule) (d - 1) :=
      quotientLink_mem_cycles (by omega : 2 ≤ d) ℓ hα
    have hbound := cycle_support_ge_of_three_le (by omega : 3 ≤ d - 1) hq hlink0 hlinkcyc
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ d)] at hbound
  have hcount := sum_quotientLink_support_card (by omega : 2 ≤ d) α hU₀
  have hsub_card : (subFinset U₀.submodule 1).card = qInt q d := by
    rw [card_subFinset, U₀.finrank_submodule, ← qInt_eq_qBinom]
  refine Nat.cast_injective (R := ℤ) ?_
  have hL :
      ((∑ ℓ ∈ subFinset U₀.submodule 1,
          ((quotientLink α ℓ).support.card - qInt q d) : ℕ) : ℤ) =
        ((∑ ℓ ∈ subFinset U₀.submodule 1, (quotientLink α ℓ).support.card : ℕ) : ℤ) -
          (qInt q d : ℤ) * (qInt q d : ℤ) := by
    rw [Nat.cast_sum]
    have hterm : ∀ ℓ ∈ subFinset U₀.submodule 1,
        (((quotientLink α ℓ).support.card - qInt q d : ℕ) : ℤ) =
          ((quotientLink α ℓ).support.card : ℤ) - (qInt q d : ℤ) :=
      fun ℓ hℓ ↦ Nat.cast_sub (hge_link ℓ hℓ)
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, hsub_card,
      nsmul_eq_mul, Nat.cast_sum]
  have hUsum :
      ((∑ U ∈ α.support.erase U₀,
          (qInt q (d - 1) -
            qInt q (Module.finrank Fq ↥(U₀.submodule ⊓ U.submodule))) : ℕ) : ℤ) =
        ((α.support.card : ℤ) - 1) * (qInt q (d - 1) : ℤ) -
          ((∑ U ∈ α.support.erase U₀,
            qInt q (Module.finrank Fq ↥(U₀.submodule ⊓ U.submodule)) : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    have hterm : ∀ U ∈ α.support.erase U₀,
        ((qInt q (d - 1) -
            qInt q (Module.finrank Fq ↥(U₀.submodule ⊓ U.submodule)) : ℕ) : ℤ) =
          (qInt q (d - 1) : ℤ) -
            (qInt q (Module.finrank Fq ↥(U₀.submodule ⊓ U.submodule)) : ℤ) :=
      fun U hU ↦ Nat.cast_sub (hge_inf U hU)
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_erase_of_mem hU₀, nsmul_eq_mul, Nat.cast_sub hpos_supp, Nat.cast_one,
      Nat.cast_sum]
  have hcountZ :
      ((∑ ℓ ∈ subFinset U₀.submodule 1, (quotientLink α ℓ).support.card : ℕ) : ℤ) =
        (qInt q d : ℤ) +
          ((∑ U ∈ α.support.erase U₀,
            qInt q (Module.finrank Fq ↥(U₀.submodule ⊓ U.submodule)) : ℕ) : ℤ) := by
    exact_mod_cast hcount
  have hq1 : (qInt q (d + 1) : ℤ) = 1 + (q : ℤ) * (qInt q d : ℤ) := by
    exact_mod_cast qInt_succ' q d
  have hq0 : (qInt q d : ℤ) = 1 + (q : ℤ) * (qInt q (d - 1) : ℤ) := by
    have h := qInt_succ' q (d - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ d)] at h
    exact_mod_cast h
  dsimp only [q] at hge_supp hL hUsum hcountZ hq1 hq0
  rw [Nat.cast_mul, Nat.cast_sub hge_supp, Nat.cast_add, hUsum, hL, hcountZ, hq1, hq0]
  ring

/-- For $q \ge 2$ and every $m \in \mathbb{N}$, $[m + 1]_q / q^m \le 1 + 2 / q$. -/
theorem qInt_succ_div_pow_le {q : ℕ} (hq : 2 ≤ q) (m : ℕ) :
    (qInt q (m + 1) : ℝ) / (q : ℝ) ^ m ≤ 1 + 2 / (q : ℝ) := by
  have hnat_mul : qInt q (m + 1) * q * (q - 1) ≤ (q + 2) * q ^ m * (q - 1) := by
    have htel : qInt q (m + 1) * (q - 1) = q ^ (m + 1) - 1 := qInt_mul_sub_one q (m + 1)
    have h1 : qInt q (m + 1) * q * (q - 1) ≤ q ^ m * (q * q) := by
      calc qInt q (m + 1) * q * (q - 1)
          = qInt q (m + 1) * (q - 1) * q := by ring
        _ = (q ^ (m + 1) - 1) * q := by rw [htel]
        _ ≤ q ^ (m + 1) * q := Nat.mul_le_mul_right q (Nat.sub_le _ 1)
        _ = q ^ m * (q * q) := by rw [pow_succ]; ring
    have h2 : q * q ≤ (q + 2) * (q - 1) := by
      have hZ : ((q : ℤ) * (q : ℤ)) ≤ ((q : ℤ) + 2) * ((q : ℤ) - 1) := by
        have hqZ : (2 : ℤ) ≤ (q : ℤ) := Int.ofNat_le.mpr hq
        nlinarith
      exact_mod_cast (by
        have : (((q + 2) * (q - 1) : ℕ) : ℤ) = ((q : ℤ) + 2) * ((q : ℤ) - 1) := by
          rw [Nat.cast_mul, Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
          simp
        omega)
    calc qInt q (m + 1) * q * (q - 1)
        ≤ q ^ m * (q * q) := h1
      _ ≤ q ^ m * ((q + 2) * (q - 1)) := Nat.mul_le_mul_left (q ^ m) h2
      _ = (q + 2) * q ^ m * (q - 1) := by ring
  have hnat : qInt q (m + 1) * q ≤ (q + 2) * q ^ m :=
    Nat.le_of_mul_le_mul_right hnat_mul (by omega : 0 < q - 1)
  have hreal : (qInt q (m + 1) : ℝ) * (q : ℝ) ≤ ((q : ℝ) + 2) * (q : ℝ) ^ m := by
    exact_mod_cast hnat
  have hqR : (0 : ℝ) < (q : ℝ) := by positivity
  have hpowR : (0 : ℝ) < (q : ℝ) ^ m := pow_pos hqR m
  rw [div_le_iff₀ hpowR]
  have hmul : (qInt q (m + 1) : ℝ) ≤ (1 + 2 / (q : ℝ)) * (q : ℝ) ^ m := by
    have hq0 : (q : ℝ) ≠ 0 := hqR.ne'
    have h1_add : (1 + 2 / (q : ℝ)) * (q : ℝ) = (q : ℝ) + 2 := by
      field_simp [hq0]
    nlinarith [hreal, h1_add]
  exact hmul

/-- Non-neighbor bound from the quotient-link defect identity: for $d \ge 4$,
$0 \ne \alpha \in Z_d(V; K)$, and $U_0 \in \mathrm{supp}(\alpha)$, letting
$\delta = |\alpha| - [d + 1]_q$, the number of $U \in \mathrm{supp}(\alpha) \setminus \{U_0\}$
with $\dim(U_0 \sqcap U) \le d - 2$ is at most $\delta [d - 1]_q / q^{d - 2} \le
(1 + 2 / q) \delta$. -/
theorem quotient_link_defect_bound {d : ℕ} (hd : 4 ≤ d)
    (hq : (Nat.card Fq : K) + 1 = 0) {α : Chain Fq K V d} (hα0 : α ≠ 0)
    (hα : α ∈ cycles Fq K V d) {U₀ : Grassmannian Fq d V} (hU₀ : U₀ ∈ α.support)
    [DecidableEq (Grassmannian Fq d V)] :
    (((α.support.erase U₀).filter
        (fun U ↦ Module.finrank Fq ↥(U₀.submodule ⊓ U.submodule) ≤ d - 2)).card : ℝ) ≤
      ((α.support.card - qInt (Nat.card Fq) (d + 1) : ℕ) : ℝ) *
        (qInt (Nat.card Fq) (d - 1) : ℝ) / (Nat.card Fq : ℝ) ^ (d - 2) ∧
    ((α.support.card - qInt (Nat.card Fq) (d + 1) : ℕ) : ℝ) *
        (qInt (Nat.card Fq) (d - 1) : ℝ) / (Nat.card Fq : ℝ) ^ (d - 2) ≤
      (1 + 2 / (Nat.card Fq : ℝ)) *
        ((α.support.card - qInt (Nat.card Fq) (d + 1) : ℕ) : ℝ) := by
  let q := Nat.card Fq
  let M := (α.support.erase U₀).filter
    (fun U ↦ Module.finrank Fq ↥(U₀.submodule ⊓ U.submodule) ≤ d - 2)
  have hq2 : 2 ≤ q := two_le_natCard_field Fq
  have hid := quotient_link_defect_identity hd hq hα0 hα hU₀
  have hterm : ∀ U ∈ M,
      q ^ (d - 2) ≤
        qInt q (d - 1) - qInt q (Module.finrank Fq ↥(U₀.submodule ⊓ U.submodule)) := by
    intro U hU
    have hdim : Module.finrank Fq ↥(U₀.submodule ⊓ U.submodule) ≤ d - 2 :=
      (Finset.mem_filter.mp hU).2
    have hmono : qInt q (Module.finrank Fq ↥(U₀.submodule ⊓ U.submodule)) ≤ qInt q (d - 2) :=
      qInt_mono q hdim
    have hsucc : qInt q (d - 1) = qInt q (d - 2) + q ^ (d - 2) := by
      have h := qInt_succ q (d - 2)
      rwa [show d - 2 + 1 = d - 1 by omega] at h
    omega
  have hsumM : M.card * q ^ (d - 2) ≤
      ∑ U ∈ M, (qInt q (d - 1) - qInt q (Module.finrank Fq ↥(U₀.submodule ⊓ U.submodule))) :=
    calc M.card * q ^ (d - 2)
        = ∑ _U ∈ M, q ^ (d - 2) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ U ∈ M,
            (qInt q (d - 1) - qInt q (Module.finrank Fq ↥(U₀.submodule ⊓ U.submodule))) :=
          Finset.sum_le_sum hterm
  have hsum_all :
      ∑ U ∈ M, (qInt q (d - 1) - qInt q (Module.finrank Fq ↥(U₀.submodule ⊓ U.submodule))) ≤
        ∑ U ∈ α.support.erase U₀,
          (qInt q (d - 1) - qInt q (Module.finrank Fq ↥(U₀.submodule ⊓ U.submodule))) :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hnat : M.card * q ^ (d - 2) ≤
      (α.support.card - qInt q (d + 1)) * qInt q (d - 1) := by
    calc M.card * q ^ (d - 2)
        ≤ ∑ U ∈ α.support.erase U₀,
            (qInt q (d - 1) - qInt q (Module.finrank Fq ↥(U₀.submodule ⊓ U.submodule))) :=
          hsumM.trans hsum_all
      _ ≤ (∑ U ∈ α.support.erase U₀,
            (qInt q (d - 1) - qInt q (Module.finrank Fq ↥(U₀.submodule ⊓ U.submodule)))) +
          ∑ ℓ ∈ subFinset U₀.submodule 1, ((quotientLink α ℓ).support.card - qInt q d) :=
          Nat.le_add_right _ _
      _ = (α.support.card - qInt q (d + 1)) * qInt q (d - 1) := hid.symm
  have hreal_mul : (M.card : ℝ) * (q : ℝ) ^ (d - 2) ≤
      ((α.support.card - qInt q (d + 1) : ℕ) : ℝ) * (qInt q (d - 1) : ℝ) := by
    exact_mod_cast hnat
  have hqR : (0 : ℝ) < (q : ℝ) := by positivity
  have hpowR : (0 : ℝ) < (q : ℝ) ^ (d - 2) := pow_pos hqR (d - 2)
  refine ⟨(le_div_iff₀ hpowR).mpr hreal_mul, ?_⟩
  have hdiv : (qInt q (d - 1) : ℝ) / (q : ℝ) ^ (d - 2) ≤ 1 + 2 / (q : ℝ) := by
    have h := qInt_succ_div_pow_le hq2 (d - 2)
    rwa [show d - 2 + 1 = d - 1 by omega] at h
  have hδ : (0 : ℝ) ≤ ((α.support.card - qInt q (d + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
  calc ((α.support.card - qInt q (d + 1) : ℕ) : ℝ) *
          (qInt q (d - 1) : ℝ) / (q : ℝ) ^ (d - 2)
      = ((qInt q (d - 1) : ℝ) / (q : ℝ) ^ (d - 2)) *
          ((α.support.card - qInt q (d + 1) : ℕ) : ℝ) := by ring
    _ ≤ (1 + 2 / (q : ℝ)) * ((α.support.card - qInt q (d + 1) : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right hdiv hδ

/-- Direct non-neighbor cardinality bound $|\mathcal{M}(U_0)| \le (1 + 2 / q) \delta$ from
`quotient_link_defect_bound`. -/
theorem quotient_link_defect_card_le {d : ℕ} (hd : 4 ≤ d)
    (hq : (Nat.card Fq : K) + 1 = 0) {α : Chain Fq K V d} (hα0 : α ≠ 0)
    (hα : α ∈ cycles Fq K V d) {U₀ : Grassmannian Fq d V} (hU₀ : U₀ ∈ α.support)
    [DecidableEq (Grassmannian Fq d V)] :
    (((α.support.erase U₀).filter
        (fun U ↦ Module.finrank Fq ↥(U₀.submodule ⊓ U.submodule) ≤ d - 2)).card : ℝ) ≤
      (1 + 2 / (Nat.card Fq : ℝ)) *
        ((α.support.card - qInt (Nat.card Fq) (d + 1) : ℕ) : ℝ) :=
  let h := quotient_link_defect_bound hd hq hα0 hα hU₀
  h.1.trans h.2

end QuotientLinkDefect

end Papers.arxiv_2608_07683

end

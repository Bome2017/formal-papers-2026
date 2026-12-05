module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wen Xu, Vinayak Jagadish, "Convexity and
   non-Markovianity of Weyl Maps", arXiv:2605.23852 (v1), https://arxiv.org/abs/2605.23852.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorSpace.LindbladGenerator
public import PaperLib.GroupTheory.SpecificGroups.WeylHeisenbergTorsion.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2605_23852.PhaseSpaceSubgroups
public import Papers.arxiv_2605_23852.WeylMaps
public import Papers.arxiv_2605_23852.Semigroups
public import Papers.arxiv_2605_23852.SemigroupMixtures

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Qutrit Weyl Semigroup Mixtures, Mutually Unbiased Bases, and Generalized Pauli Maps

Formalization of Section V of Xu and Jagadish, *Convexity and non-Markovianity of Weyl Maps*
(`arXiv:2605.23852v1`), specializing the phase-space subgroup and Weyl-mixture theory to qutrit
dimension $d = 3$:

1. Single-index encoding $\alpha = 3i + j \in \mathrm{Fin}\;9$ and the four self-dual order-$3$
   subgroups $G_1, G_2, G_3, G_4 \le \mathbb{Z}_3 \times \mathbb{Z}_3$, verifying pairwise
   trivial intersection, full phase-space coverage, and subgroup count $\mathcal{N}(3) = 4$.
2. Section V.A ($N = 2, 3$): uncovered GKLS decay-rate formula, eternal non-Markovianity for
   two-way and three-way mixtures of distinct qutrit subgroups, and the explicit three-way mixture
   of Remark 6 ($G_1, G_2, G_4$, $x_k = 1/3$, $c = 3c'$) with generators $\mathcal{L}^{(k)}$.
3. Section V.B ($N = 4$): decay-rate formula under full coverage, Markovianity at $x_k = 1/4$ and
   on an open box $|x_k - 1/4| < 1/200$, strict subadditivity on $\sum_{j \neq k} f(x_j)$, and a
   concrete non-uniform non-Markovian four-way mixture.
4. Section V.C: qutrit mutually unbiased bases $\mathcal{B}_1, \dots, \mathcal{B}_4$,
   orthonormality, unbiasedness, MUB unitaries $V_\alpha$ as Weyl operators up to phase,
   generalized Pauli channels as Weyl maps, and the two-way four-negative-rate regime.

## Main declarations

- Order-$3$ subgroups (`QutritSubgroups`): `qutritIndexEquiv`, `qutritSubgroup`,
  `qutritSubgroup_card`, `qutritSubgroup_selfDual`, `qutritSubgroup_disjoint`,
  `qutritSubgroup_injective`, `qutritSubgroup_cover`, `subgroupCount_three_three`.
- $N = 2, 3$ ENM and Remark 6 (`TwoAndThreeWayENM`): `qutrit_uncovered_decayRate`,
  `qutrit_two_way_ENM`, `qutrit_three_way_ENM`, `remark6Subgroups`, `remark6Generator`,
  `remark6_decayRates`, `remark6_generators`, `remark6_erratum_witness`.
- $N = 4$ mixtures (`FourWayMixtures`): `qutrit_four_way_decayRate`,
  `qutrit_four_way_uniform_decayRate`, `qutrit_four_way_uniform_markovian`,
  `qutrit_four_way_neighborhood_markovian`, `qutrit_four_way_rest_strict_ineq`,
  `qutrit_four_way_nonuniform_nonMarkovian`.
- MUBs and generalized Pauli maps (`QutritMUBAndGenPauli`): `qutritMUB`, `qutritMUB_orthonormal`,
  `qutritMUB_unbiased`, `qutritMUBUnitary`, `qutritMUBUnitary_eq_weylOp`, `qutritMUBSuperop`,
  `qutritGenPauliMap`, `qutritGenPauliWeights`, `qutritGenPauliMap_eq_weylMap`,
  `qutritGenPauli_two_way_four_negative_rates`.

## Source correspondence

Corresponds to `Final.tex` (`arXiv:2605.23852v1`, Section V):
- Section V preamble: `QutritSubgroups`; Section V.A
  (`\eqref{d=3_reduce-decay-rate}`, Remark 6): `TwoAndThreeWayENM`.
- Section V.B (`\eqref{four-way-mixing}`, items (1)–(2), rest-weight display): `FourWayMixtures`;
  Section V.C (`\eqref{GPC}`–`\eqref{d=3-GPC}`): `QutritMUBAndGenPauli`.

## Formalization Notes

- In `arXiv:2605.23852v1` (Section V.A, Remark 6), for the uniform three-way mixture with
  $x_k = 1/3$ ($k = 1, 2, 3$) and $c = 3c'$ ($c' > 0$), the uncovered decay rates $\gamma_4(t) =
  \gamma_8(t)$ are printed as $-\frac{2c'}{3}\frac{e^{2c't} - e^{c't}}{e^{2c't} + 2e^{c't}}$.
  Direct evaluation of Eq. `\eqref{d=3_reduce-decay-rate}` gives
  $\frac{1}{9}(3c' - 3 f(1/3)) = -\frac{2c'}{3}\frac{e^{3c't} - 1}{e^{3c't} + 2}$
  (`remark6_decayRates`), which differs strictly from the printed expression whenever $c' > 0$
  and $t > 0$ (`remark6_erratum_witness`).
-/

@[expose] public section

namespace Papers.arxiv_2605_23852

open Matrix

/-! ### 1. Qutrit phase-space indexing and self-dual order-3 subgroups -/

section QutritSubgroups

/-- Single-index encoding $\alpha = 3i + j \in \mathrm{Fin}\; 9$ for the qutrit discrete phase
space $\mathbb{Z}_3 \times \mathbb{Z}_3$. -/
def qutritIndexEquiv : Fin 9 ≃ PhaseSpace 3 where
  toFun α := (((α.1 / 3 : ℕ) : ZMod 3), ((α.1 % 3 : ℕ) : ZMod 3))
  invFun u := ⟨3 * u.1.val + u.2.val, by
    have h1 := ZMod.val_lt u.1; have h2 := ZMod.val_lt u.2; omega⟩
  left_inv α := by
    ext; simp only [ZMod.val_natCast]
    have h1 : α.1 / 3 < 3 := by omega
    have h2 : α.1 % 3 < 3 := Nat.mod_lt _ (by decide)
    rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]; omega
  right_inv u := by
    have h2 : u.2.val < 3 := ZMod.val_lt u.2
    have hdiv : (3 * u.1.val + u.2.val) / 3 = u.1.val := by omega
    have hmod : (3 * u.1.val + u.2.val) % 3 = u.2.val := by omega
    ext <;> simp [hdiv, hmod]

/-- Definitional expansion of `qutritIndexEquiv`. -/
theorem qutritIndexEquiv_def (α : Fin 9) :
    qutritIndexEquiv α = (((α.1 / 3 : ℕ) : ZMod 3), ((α.1 % 3 : ℕ) : ZMod 3)) := rfl

/-- Evaluation of `qutritIndexEquiv` on an index `α : Fin 9`. -/
@[simp, grind =]
theorem qutritIndexEquiv_apply (α : Fin 9) :
    qutritIndexEquiv α = (((α.1 / 3 : ℕ) : ZMod 3), ((α.1 % 3 : ℕ) : ZMod 3)) := rfl

/-- Evaluation of `qutritIndexEquiv.symm` on a phase-space pair `u : PhaseSpace 3`. -/
@[simp, grind =]
theorem qutritIndexEquiv_symm_apply (u : PhaseSpace 3) :
    (qutritIndexEquiv.symm u).1 = 3 * u.1.val + u.2.val := rfl

/-- At index `0`, `qutritIndexEquiv 0 = 0`. -/
theorem qutritIndexEquiv_zero : qutritIndexEquiv 0 = 0 := by decide

/-- Equivalence characterizing `qutritIndexEquiv α = 0`. -/
theorem qutritIndexEquiv_eq_zero_iff (α : Fin 9) : qutritIndexEquiv α = 0 ↔ α = 0 := by
  fin_cases α <;> decide

private lemma fin4_eq_cases (k : Fin 4) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
  fin_cases k <;> decide

private lemma phaseSpace3_eq_cases (u : PhaseSpace 3) :
    u = (0, 0) ∨ u = (0, 1) ∨ u = (0, 2) ∨ u = (1, 0) ∨ u = (1, 1) ∨ u = (1, 2) ∨
      u = (2, 0) ∨ u = (2, 1) ∨ u = (2, 2) := by
  rcases u with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> decide

/-- The four distinct additive subgroups of order $3$ in $\mathbb{Z}_3 \times \mathbb{Z}_3$:
$G_1 = \langle (0, 1) \rangle$, $G_2 = \langle (1, 0) \rangle$, $G_3 = \langle (1, 1) \rangle$,
and $G_4 = \langle (1, 2) \rangle$. -/
def qutritSubgroup : Fin 4 → AddSubgroup (PhaseSpace 3)
  | 0 => AddSubgroup.zmultiples ((0 : ZMod 3), (1 : ZMod 3))
  | 1 => AddSubgroup.zmultiples ((1 : ZMod 3), (0 : ZMod 3))
  | 2 => AddSubgroup.zmultiples ((1 : ZMod 3), (1 : ZMod 3))
  | 3 => AddSubgroup.zmultiples ((1 : ZMod 3), (2 : ZMod 3))

/-- Definitional values of `qutritSubgroup`. -/
theorem qutritSubgroup_def :
    qutritSubgroup 0 = AddSubgroup.zmultiples ((0 : ZMod 3), (1 : ZMod 3)) ∧
    qutritSubgroup 1 = AddSubgroup.zmultiples ((1 : ZMod 3), (0 : ZMod 3)) ∧
    qutritSubgroup 2 = AddSubgroup.zmultiples ((1 : ZMod 3), (1 : ZMod 3)) ∧
    qutritSubgroup 3 = AddSubgroup.zmultiples ((1 : ZMod 3), (2 : ZMod 3)) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Membership characterization for `qutritSubgroup 0`: `u ∈ qutritSubgroup 0 ↔ u.1 = 0`. -/
@[simp, grind =]
theorem mem_qutritSubgroup_zero (u : PhaseSpace 3) : u ∈ qutritSubgroup 0 ↔ u.1 = 0 := by
  change u ∈ AddSubgroup.zmultiples ((0 : ZMod 3), (1 : ZMod 3)) ↔ u.1 = 0
  rw [AddSubgroup.mem_zmultiples_iff]
  refine ⟨by rintro ⟨k, rfl⟩; simp, fun h ↦ ⟨(u.2.val : ℤ), by
    ext; · simpa [zsmul_eq_mul] using h.symm
    · simp [zsmul_eq_mul]⟩⟩

/-- Membership characterization for `qutritSubgroup 1`: `u ∈ qutritSubgroup 1 ↔ u.2 = 0`. -/
@[simp, grind =]
theorem mem_qutritSubgroup_one (u : PhaseSpace 3) : u ∈ qutritSubgroup 1 ↔ u.2 = 0 := by
  change u ∈ AddSubgroup.zmultiples ((1 : ZMod 3), (0 : ZMod 3)) ↔ u.2 = 0
  rw [AddSubgroup.mem_zmultiples_iff]
  refine ⟨by rintro ⟨k, rfl⟩; simp, fun h ↦ ⟨(u.1.val : ℤ), by
    ext; · simp [zsmul_eq_mul]
    · simpa [zsmul_eq_mul] using h.symm⟩⟩

/-- Membership characterization for `qutritSubgroup 2`: `u ∈ qutritSubgroup 2 ↔ u.1 = u.2`. -/
@[simp, grind =]
theorem mem_qutritSubgroup_two (u : PhaseSpace 3) : u ∈ qutritSubgroup 2 ↔ u.1 = u.2 := by
  change u ∈ AddSubgroup.zmultiples ((1 : ZMod 3), (1 : ZMod 3)) ↔ u.1 = u.2
  rw [AddSubgroup.mem_zmultiples_iff]
  refine ⟨by rintro ⟨k, rfl⟩; simp [zsmul_eq_mul], fun h ↦ ⟨(u.1.val : ℤ), by
    ext <;> simp [zsmul_eq_mul, h]⟩⟩

/-- Membership characterization for `qutritSubgroup 3`:
`u ∈ qutritSubgroup 3 ↔ u.1 + u.2 = 0`. -/
@[simp, grind =]
theorem mem_qutritSubgroup_three (u : PhaseSpace 3) :
    u ∈ qutritSubgroup 3 ↔ u.1 + u.2 = 0 := by
  change u ∈ AddSubgroup.zmultiples ((1 : ZMod 3), (2 : ZMod 3)) ↔ u.1 + u.2 = 0
  rw [AddSubgroup.mem_zmultiples_iff]
  have h3 : (3 : ZMod 3) = 0 := by decide
  refine ⟨?_, fun h ↦ ⟨(u.1.val : ℤ), ?_⟩⟩
  · rintro ⟨k, rfl⟩
    change k • (1 : ZMod 3) + k • (2 : ZMod 3) = 0
    rw [zsmul_eq_mul, zsmul_eq_mul]; linear_combination (k : ZMod 3) * h3
  · ext
    · change (u.1.val : ℤ) • (1 : ZMod 3) = u.1; simp [zsmul_eq_mul]
    · change (u.1.val : ℤ) • (2 : ZMod 3) = u.2
      rw [zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
      linear_combination -h + u.1 * h3

private lemma mem_qutritSubgroup_iff (k : Fin 4) (u : PhaseSpace 3) :
    u ∈ qutritSubgroup k ↔
      match k with | 0 => u.1 = 0 | 1 => u.2 = 0 | 2 => u.1 = u.2 | 3 => u.1 + u.2 = 0 := by
  rcases fin4_eq_cases k with rfl | rfl | rfl | rfl <;> simp

/-- Identification of the four `qutritSubgroup` elements with their canonical Hermite normal form
subgroups `hnfSubgroup 3`. -/
theorem qutritSubgroup_eq_hnfSubgroup :
    qutritSubgroup 0 = hnfSubgroup 3 3 0 1 ∧ qutritSubgroup 1 = hnfSubgroup 3 1 0 3 ∧
    qutritSubgroup 2 = hnfSubgroup 3 1 1 3 ∧ qutritSubgroup 3 = hnfSubgroup 3 1 2 3 := by
  have ht0 : IsHNFType1 3 1 0 3 := (isHNFType1_def 3 1 0 3).mpr (by rw [hnfThreshold_def]; decide)
  have ht1 : IsHNFType1 3 1 1 3 := (isHNFType1_def 3 1 1 3).mpr (by rw [hnfThreshold_def]; decide)
  have ht2 : IsHNFType1 3 1 2 3 := (isHNFType1_def 3 1 2 3).mpr (by rw [hnfThreshold_def]; decide)
  refine ⟨le_antisymm ?_ ?_,
    (hnfSubgroup_eq_zmultiples_of_type1 ((isValidHNF_def 3 1 0 3).mpr (by decide)) ht0).symm,
    (hnfSubgroup_eq_zmultiples_of_type1 ((isValidHNF_def 3 1 1 3).mpr (by decide)) ht1).symm,
    (hnfSubgroup_eq_zmultiples_of_type1 ((isValidHNF_def 3 1 2 3).mpr (by decide)) ht2).symm⟩
  · rw [qutritSubgroup_def.1, AddSubgroup.zmultiples_le, hnfSubgroup_def]
    exact AddSubgroup.subset_closure (by simp)
  · rw [hnfSubgroup_def, AddSubgroup.closure_le]
    rintro z (rfl | rfl)
    · rw [SetLike.mem_coe, mem_qutritSubgroup_zero]; decide
    · rw [SetLike.mem_coe, mem_qutritSubgroup_zero]

/-- Every `qutritSubgroup k` has cardinality `3`. -/
theorem qutritSubgroup_card (k : Fin 4) : Nat.card (qutritSubgroup k) = 3 := by
  rcases fin4_eq_cases k with rfl | rfl | rfl | rfl
  · rw [qutritSubgroup_eq_hnfSubgroup.1,
      card_hnfSubgroup ((isValidHNF_def 3 3 0 1).mpr (by decide))]; decide
  · rw [qutritSubgroup_eq_hnfSubgroup.2.1,
      card_hnfSubgroup ((isValidHNF_def 3 1 0 3).mpr (by decide))]; decide
  · rw [qutritSubgroup_eq_hnfSubgroup.2.2.1,
      card_hnfSubgroup ((isValidHNF_def 3 1 1 3).mpr (by decide))]; decide
  · rw [qutritSubgroup_eq_hnfSubgroup.2.2.2,
      card_hnfSubgroup ((isValidHNF_def 3 1 2 3).mpr (by decide))]; decide

private lemma mem_sympDual_zmultiples {d : ℕ} (g u : PhaseSpace d) :
    u ∈ sympDual (AddSubgroup.zmultiples g) ↔ sympInner g u = 0 := by
  rw [mem_sympDual]
  refine ⟨fun h ↦ h g (AddSubgroup.mem_zmultiples g), fun h v hv ↦ ?_⟩
  rw [AddSubgroup.mem_zmultiples_iff] at hv; obtain ⟨k, rfl⟩ := hv
  rw [sympInner_zsmul_left, h, zsmul_zero]

/-- Every `qutritSubgroup k` is symplectically self-dual: `sympDual (qutritSubgroup k) =
qutritSubgroup k`. -/
theorem qutritSubgroup_selfDual (k : Fin 4) : sympDual (qutritSubgroup k) = qutritSubgroup k := by
  rcases fin4_eq_cases k with rfl | rfl | rfl | rfl <;> ext u
  · rw [mem_qutritSubgroup_zero, qutritSubgroup_def.1, mem_sympDual_zmultiples, sympInner_mk]; simp
  · rw [mem_qutritSubgroup_one, qutritSubgroup_def.2.1, mem_sympDual_zmultiples, sympInner_mk]; simp
  · rw [mem_qutritSubgroup_two, qutritSubgroup_def.2.2.1, mem_sympDual_zmultiples, sympInner_mk]
    simp [sub_eq_zero]
  · rw [mem_qutritSubgroup_three, qutritSubgroup_def.2.2.2, mem_sympDual_zmultiples, sympInner_mk]
    have h3 : (3 : ZMod 3) = 0 := by decide
    exact ⟨fun h ↦ by linear_combination -h + u.1 * h3,
      fun h ↦ by linear_combination -h + u.1 * h3⟩

/-- Any two distinct qutrit subgroups of order $3$ intersect trivially. -/
theorem qutritSubgroup_disjoint {i j : Fin 4} (hij : i ≠ j) :
    qutritSubgroup i ⊓ qutritSubgroup j = ⊥ := by
  ext u
  rw [AddSubgroup.mem_inf, AddSubgroup.mem_bot]
  refine ⟨fun ⟨hi, hj⟩ ↦ ?_, fun h ↦ by subst h; exact ⟨zero_mem _, zero_mem _⟩⟩
  rw [mem_qutritSubgroup_iff] at hi hj
  rcases u with ⟨a, b⟩
  rcases fin4_eq_cases i with rfl | rfl | rfl | rfl <;>
    rcases fin4_eq_cases j with rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl hij | (fin_cases a <;> fin_cases b <;> revert hi hj <;> decide)

/-- Injectivity of the enumeration `qutritSubgroup : Fin 4 → AddSubgroup (PhaseSpace 3)`. -/
theorem qutritSubgroup_injective : Function.Injective qutritSubgroup := by
  intro i j hij
  by_contra hne
  have hbot : qutritSubgroup i = ⊥ := by
    calc qutritSubgroup i = qutritSubgroup i ⊓ qutritSubgroup j := by rw [hij, inf_idem]
      _ = ⊥ := qutritSubgroup_disjoint hne
  have hcard := qutritSubgroup_card i
  rw [hbot, Nat.card_unique] at hcard; omega

/-- The four subgroups `qutritSubgroup k` cover the entire qutrit phase space `PhaseSpace 3`. -/
theorem qutritSubgroup_cover : ∀ u : PhaseSpace 3, ∃ k : Fin 4, u ∈ qutritSubgroup k := by
  intro u; rcases phaseSpace3_eq_cases u with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | (refine ⟨0, (mem_qutritSubgroup_zero _).mpr ?_⟩; decide)
    | (refine ⟨1, (mem_qutritSubgroup_one _).mpr ?_⟩; decide)
    | (refine ⟨2, (mem_qutritSubgroup_two _).mpr ?_⟩; decide)
    | (refine ⟨3, (mem_qutritSubgroup_three _).mpr ?_⟩; decide)

/-- Exact count of additive subgroups of `PhaseSpace 3` of order `3`: $\mathcal{N}(3) = 4$. -/
theorem subgroupCount_three_three : subgroupCount 3 3 = 4 := by
  rw [subgroupCount_self_eq_sum_div 3]; decide

/-- Classification of order-$3$ subgroups of `PhaseSpace 3`: every subgroup `G` with
`Nat.card G = 3` equals `qutritSubgroup k` for some `k : Fin 4`. -/
theorem exists_eq_qutritSubgroup_of_card_three {G : AddSubgroup (PhaseSpace 3)}
    (hG : Nat.card G = 3) : ∃ k : Fin 4, G = qutritSubgroup k := by
  obtain ⟨⟨m, w, n⟩, ⟨hvalid, hp_eq⟩, _⟩ := existsUnique_hnf G
  have hmul := card_hnfSubgroup_mul hvalid
  rw [hp_eq, hG] at hmul
  have hmn : m * n = 3 := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) (hmul.trans (by decide))
  have hw : w < n := ((isValidHNF_def 3 m w n).mp hvalid).2.2.1
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hmn
  have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hmn
  have hm_le : m ≤ 3 := by nlinarith
  have hn_le : n ≤ 3 := by nlinarith
  interval_cases m <;> interval_cases n <;> simp at hmn
  · interval_cases w
    · exact ⟨1, hp_eq.symm.trans qutritSubgroup_eq_hnfSubgroup.2.1.symm⟩
    · exact ⟨2, hp_eq.symm.trans qutritSubgroup_eq_hnfSubgroup.2.2.1.symm⟩
    · exact ⟨3, hp_eq.symm.trans qutritSubgroup_eq_hnfSubgroup.2.2.2.symm⟩
  · interval_cases w; exact ⟨0, hp_eq.symm.trans qutritSubgroup_eq_hnfSubgroup.1.symm⟩

end QutritSubgroups

/-! ### 2. Two-way and three-way mixtures (Section V.A) and Remark 6 -/

section TwoAndThreeWayENM

private lemma qutrit_card_sympDual {H : AddSubgroup (PhaseSpace 3)}
    (hH : Nat.card H = 3) : Nat.card (sympDual H) = 3 := by
  have hm := card_mul_card_sympDual H; rw [hH] at hm; omega

private lemma qutrit_disjoint_of_injective {N : ℕ}
    (G : Fin N → AddSubgroup (PhaseSpace 3)) (hinj : Function.Injective G)
    (hcard : ∀ k : Fin N, Nat.card (G k) = 3) {i j : Fin N} (hij : i ≠ j) :
    G i ⊓ G j = ⊥ := by
  have hdvd : Nat.card (G i ⊓ G j : AddSubgroup (PhaseSpace 3)) ∣ 3 :=
    (AddSubgroup.card_dvd_of_le inf_le_left).trans (hcard i).dvd
  rcases (Nat.dvd_prime Nat.prime_three).mp hdvd with h1 | h3
  · exact AddSubgroup.eq_bot_of_card_eq _ h1
  · exfalso
    have hi : G i ⊓ G j = G i := AddSubgroup.eq_of_le_of_card_ge inf_le_left (by rw [h3, hcard i])
    have hj : G i ⊓ G j = G j :=
      AddSubgroup.eq_of_le_of_card_ge inf_le_right (by rw [h3, hcard j])
    exact hij (hinj (hi.symm.trans hj))

private lemma qutrit_dual_disjoint_of_injective {N : ℕ}
    (G : Fin N → AddSubgroup (PhaseSpace 3)) (hinj : Function.Injective G)
    (hcard : ∀ k : Fin N, Nat.card (G k) = 3) {i j : Fin N} (hij : i ≠ j) :
    sympDual (G i) ⊓ sympDual (G j) = ⊥ := by
  have hdc (k : Fin N) : Nat.card (sympDual (G k)) = 3 := qutrit_card_sympDual (hcard k)
  have hdvd : Nat.card (sympDual (G i) ⊓ sympDual (G j) : AddSubgroup (PhaseSpace 3)) ∣ 3 :=
    (AddSubgroup.card_dvd_of_le inf_le_left).trans (hdc i).dvd
  rcases (Nat.dvd_prime Nat.prime_three).mp hdvd with hbot | h3
  · exact AddSubgroup.eq_bot_of_card_eq _ hbot
  · exfalso
    have hi : sympDual (G i) ⊓ sympDual (G j) = sympDual (G i) :=
      AddSubgroup.eq_of_le_of_card_ge inf_le_left (by rw [h3, hdc i])
    have hj : sympDual (G i) ⊓ sympDual (G j) = sympDual (G j) :=
      AddSubgroup.eq_of_le_of_card_ge inf_le_right (by rw [h3, hdc j])
    exact hij (hinj (by rw [← sympDual_sympDual (G i), hi.symm.trans hj, sympDual_sympDual]))

private lemma qutrit_dualOverlapSet_erase_zero_eq_empty {N : ℕ}
    (G : Fin N → AddSubgroup (PhaseSpace 3)) (hinj : Function.Injective G)
    (hcard : ∀ k : Fin N, Nat.card (G k) = 3) :
    (dualOverlapSet 3 N G).erase 0 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro u hu; obtain ⟨hu0, huov⟩ := Finset.mem_erase.mp hu
  obtain ⟨i, j, hij, hui, huj⟩ := mem_dualOverlapSet.mp huov
  exact hu0 (AddSubgroup.mem_bot.mp
    ((qutrit_dual_disjoint_of_injective G hinj hcard hij) ▸ ⟨hui, huj⟩))

/-- Exact uncovered GKLS decay-rate formula for any convex mixture of $N$ distinct order-$3$
qutrit subgroups: for $\alpha \neq 0$ with $\alpha \notin \bigcup_{k=1}^N G_k$,
$\gamma_\alpha(t) = \frac{1}{9}\left(c - \sum_{k=1}^N f(x_k)\right)$. -/
theorem qutrit_uncovered_decayRate {N : ℕ}
    (G : Fin N → AddSubgroup (PhaseSpace 3)) (hinj : Function.Injective G)
    (hcard : ∀ k : Fin N, Nat.card (G k) = 3) {x : Fin N → ℝ}
    (hx0 : ∀ k : Fin N, 0 ≤ x k) (hx1 : ∑ k : Fin N, x k = 1) (c t : ℝ)
    {α : PhaseSpace 3} (hα : α ≠ 0) (huncov : ∀ k : Fin N, α ∉ G k) :
    decayRate 3 (mixWeights 3 3 N G x c t) (mixWeightsDeriv 3 3 N G x c t) α =
      (1 / 9 : ℝ) * (c - ∑ k : Fin N, rateAuxFunc c t (x k)) := by
  rw [decayRate_mixWeights_uncovered 3 3 N G hx0 hx1 (by decide) hcard c t hα huncov,
    qutrit_dualOverlapSet_erase_zero_eq_empty G hinj hcard, Finset.sum_empty, sub_zero]
  norm_num

private lemma qutrit_uncovered_finset_card_ge {N : ℕ}
    (G : Fin N → AddSubgroup (PhaseSpace 3)) (hcard : ∀ k : Fin N, Nat.card (G k) = 3) :
    ∃ U : Finset (PhaseSpace 3),
      (∀ α ∈ U, α ≠ 0 ∧ ∀ k : Fin N, α ∉ G k) ∧ 8 ≤ N * 2 + U.card := by
  classical
  let S : Finset (PhaseSpace 3) := Finset.univ.biUnion fun k : Fin N ↦ subgroupNonzeroFinset (G k)
  let U : Finset (PhaseSpace 3) :=
    (Finset.univ.erase (0 : PhaseSpace 3)).filter (fun α ↦ ∀ k : Fin N, α ∉ G k)
  have hS_card : S.card ≤ N * 2 := by
    calc S.card ≤ ∑ k : Fin N, (subgroupNonzeroFinset (G k)).card := Finset.card_biUnion_le
      _ = ∑ _k : Fin N, 2 := Finset.sum_congr rfl fun k _ ↦ by
          rw [card_subgroupNonzeroFinset, hcard k]
      _ = N * 2 := by simp
  have huniv : Finset.univ.erase (0 : PhaseSpace 3) ⊆ S ∪ U := by
    intro α hα; have hα0 : α ≠ 0 := (Finset.mem_erase.mp hα).1
    by_cases hex : ∃ k : Fin N, α ∈ G k
    · obtain ⟨k, hk⟩ := hex; exact Finset.mem_union_left U
        (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, mem_subgroupNonzeroFinset.mpr ⟨hk, hα0⟩⟩)
    · push Not at hex; exact Finset.mem_union_right S (Finset.mem_filter.mpr ⟨hα, hex⟩)
  have h8 : (Finset.univ.erase (0 : PhaseSpace 3)).card = 8 := by decide
  have hle := (Finset.card_le_card huniv).trans (Finset.card_union_le S U)
  refine ⟨U, fun α hα ↦ ?_, by omega⟩
  rw [Finset.mem_filter, Finset.mem_erase] at hα; exact ⟨hα.1.1, hα.2⟩

/-- Two-way qutrit eternal non-Markovianity: for any two distinct order-$3$ subgroups of
$\mathbb{Z}_3 \times \mathbb{Z}_3$ with strictly positive normalized weights and $c > 0$, an
uncovered nonzero channel exists, every uncovered channel satisfies
$\gamma_\alpha(t) = \frac{1}{9}(c - \sum_{k=1}^2 f(x_k)) < 0$ for all $t > 0$, and the mixture is
eternally non-Markovian. -/
theorem qutrit_two_way_ENM (G : Fin 2 → AddSubgroup (PhaseSpace 3))
    (hinj : Function.Injective G) (hcard : ∀ k : Fin 2, Nat.card (G k) = 3)
    {x : Fin 2 → ℝ} (hx0 : ∀ k : Fin 2, 0 < x k) (hx1 : ∑ k : Fin 2, x k = 1)
    {c : ℝ} (hc : 0 < c) :
    (∃ α : PhaseSpace 3, α ≠ 0 ∧ ∀ k : Fin 2, α ∉ G k) ∧
    (∀ α : PhaseSpace 3, α ≠ 0 → (∀ k : Fin 2, α ∉ G k) → ∀ t : ℝ, 0 < t →
      decayRate 3 (mixWeights 3 3 2 G x c t) (mixWeightsDeriv 3 3 2 G x c t) α =
        (1 / 9 : ℝ) * (c - ∑ k : Fin 2, rateAuxFunc c t (x k)) ∧
      decayRate 3 (mixWeights 3 3 2 G x c t) (mixWeightsDeriv 3 3 2 G x c t) α < 0) ∧
    IsWeylEternallyNonMarkovian 3 (mixWeights 3 3 2 G x c) := by
  obtain ⟨U, hU, hU_card⟩ := qutrit_uncovered_finset_card_ge G hcard
  obtain ⟨α₀, hα₀⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
  refine ⟨⟨α₀, hU α₀ hα₀⟩, fun α hα huncov t ht ↦ ?_,
    theorem2_of_prime_dim 3 2 Nat.prime_three G hinj hx0 hx1 hcard ⟨le_rfl, by decide⟩ hc⟩
  have heq := qutrit_uncovered_decayRate G hinj hcard (fun k ↦ (hx0 k).le) hx1 c t hα huncov
  exact ⟨heq, by rw [heq]; linarith [sum_rateAuxFunc_gt_of_pos (by decide : 2 ≤ 2) hc ht hx0 hx1]⟩

/-- Three-way qutrit eternal non-Markovianity: for any three distinct order-$3$ subgroups of
$\mathbb{Z}_3 \times \mathbb{Z}_3$ with strictly positive normalized weights and $c > 0$, at
least two distinct uncovered nonzero channels exist, every uncovered channel satisfies
$\gamma_\alpha(t) = \frac{1}{9}(c - \sum_{k=1}^3 f(x_k)) < 0$ for all $t > 0$, and the mixture is
eternally non-Markovian. -/
theorem qutrit_three_way_ENM (G : Fin 3 → AddSubgroup (PhaseSpace 3))
    (hinj : Function.Injective G) (hcard : ∀ k : Fin 3, Nat.card (G k) = 3)
    {x : Fin 3 → ℝ} (hx0 : ∀ k : Fin 3, 0 < x k) (hx1 : ∑ k : Fin 3, x k = 1)
    {c : ℝ} (hc : 0 < c) :
    (∃ α₁ α₂ : PhaseSpace 3, α₁ ≠ α₂ ∧ α₁ ≠ 0 ∧ α₂ ≠ 0 ∧
      (∀ k : Fin 3, α₁ ∉ G k) ∧ (∀ k : Fin 3, α₂ ∉ G k)) ∧
    (∀ α : PhaseSpace 3, α ≠ 0 → (∀ k : Fin 3, α ∉ G k) → ∀ t : ℝ, 0 < t →
      decayRate 3 (mixWeights 3 3 3 G x c t) (mixWeightsDeriv 3 3 3 G x c t) α =
        (1 / 9 : ℝ) * (c - ∑ k : Fin 3, rateAuxFunc c t (x k)) ∧
      decayRate 3 (mixWeights 3 3 3 G x c t) (mixWeightsDeriv 3 3 3 G x c t) α < 0) ∧
    IsWeylEternallyNonMarkovian 3 (mixWeights 3 3 3 G x c) := by
  obtain ⟨U, hU, hU_card⟩ := qutrit_uncovered_finset_card_ge G hcard
  obtain ⟨α₁, hα₁, α₂, hα₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < U.card)
  refine ⟨⟨α₁, α₂, hne, (hU α₁ hα₁).1, (hU α₂ hα₂).1, (hU α₁ hα₁).2, (hU α₂ hα₂).2⟩,
    fun α hα huncov t ht ↦ ?_,
    theorem2_of_prime_dim 3 3 Nat.prime_three G hinj hx0 hx1 hcard ⟨by decide, by decide⟩ hc⟩
  have heq := qutrit_uncovered_decayRate G hinj hcard (fun k ↦ (hx0 k).le) hx1 c t hα huncov
  exact ⟨heq, by rw [heq]; linarith [sum_rateAuxFunc_gt_of_pos (by decide : 2 ≤ 3) hc ht hx0 hx1]⟩

/-- The three subgroups $G_1, G_2, G_4$ of $\mathbb{Z}_3 \times \mathbb{Z}_3$ with nonzero
elements corresponding to single indices $\{1, 2\}$, $\{3, 6\}$, and $\{5, 7\}$. -/
def remark6Subgroups : Fin 3 → AddSubgroup (PhaseSpace 3)
  | 0 => qutritSubgroup 0
  | 1 => qutritSubgroup 1
  | 2 => qutritSubgroup 3

/-- Definitional values of `remark6Subgroups`. -/
theorem remark6Subgroups_def :
    remark6Subgroups 0 = qutritSubgroup 0 ∧
    remark6Subgroups 1 = qutritSubgroup 1 ∧
    remark6Subgroups 2 = qutritSubgroup 3 := ⟨rfl, rfl, rfl⟩

/-- Every `remark6Subgroups k` has cardinality `3`. -/
theorem remark6Subgroups_card (k : Fin 3) : Nat.card (remark6Subgroups k) = 3 := by
  fin_cases k
  · exact qutritSubgroup_card 0
  · exact qutritSubgroup_card 1
  · exact qutritSubgroup_card 3

/-- Injectivity of `remark6Subgroups`. -/
theorem remark6Subgroups_injective : Function.Injective remark6Subgroups := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp only [remark6Subgroups] at hij
  all_goals first | rfl | exact absurd (qutritSubgroup_injective hij) (by decide)

/-- Time-independent GKLS generators $\mathcal{L}^{(k)}$ of the three constituent isotropic
qutrit Weyl semigroups in the explicit three-way mixture ($k \in \{0, 1, 2\}$ corresponding to
$G_1, G_2, G_4$). -/
noncomputable def remark6Generator (k : Fin 3) (c' : ℝ) :
    Module.End ℂ (Matrix (ZMod 3) (ZMod 3) ℂ) := by
  classical
  exact weylGenerator 3 fun α ↦ if α ∈ remark6Subgroups k ∧ α ≠ 0 then c' else 0

/-- Definitional expansion of `remark6Generator`. -/
theorem remark6Generator_def (k : Fin 3) (c' : ℝ) :
    remark6Generator k c' =
      (by classical
        exact weylGenerator 3 fun α ↦ if α ∈ remark6Subgroups k ∧ α ≠ 0 then c' else 0) :=
  rfl

private lemma superopExp_weylGenerator_comm_apply (γ : PhaseSpace 3 → ℝ) (t : ℝ)
    (ρ : Matrix (ZMod 3) (ZMod 3) ℂ) :
    Matrix.superopExp t (weylGenerator 3 γ) (weylGenerator 3 γ ρ) =
      weylGenerator 3 γ (Matrix.superopExp t (weylGenerator 3 γ) ρ) := by
  let ℒ := weylGenerator 3 γ
  have hcomp : (Matrix.superopExp t ℒ).comp ℒ = ℒ.comp (Matrix.superopExp t ℒ) := by
    apply (weylOpBasis 3).ext
    intro v
    obtain ⟨μ, hμ⟩ : ∃ μ : ℂ, ℒ (weylOp 3 v) = μ • weylOp 3 v :=
      ⟨_, weylGenerator_apply_weylOp 3 γ v⟩
    rw [LinearMap.comp_apply, LinearMap.comp_apply, weylOpBasis_apply, hμ, map_smul,
      Matrix.superopExp_apply_of_eq_smul hμ t, map_smul, hμ, smul_comm]
  exact DFunLike.congr_fun hcomp ρ

private lemma ite_true_eq {α : Sort*} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a := by by_cases hp : P <;> simp [h]

private lemma ite_false_eq {α : Sort*} {P : Prop} [Decidable P] {a b : α} (h : ¬ P) :
    (if P then a else b) = b := by by_cases hp : P <;> simp [h]

private lemma weylGenerator_two_nonzero_apply {G : AddSubgroup (PhaseSpace 3)}
    (a b : PhaseSpace 3) (hab : a ≠ b) (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hset : ∀ α : PhaseSpace 3, α ≠ 0 → (α ∈ G ↔ α = a ∨ α = b))
    (c' : ℝ) (ρ : Matrix (ZMod 3) (ZMod 3) ℂ) :
    ((by classical
      exact weylGenerator 3 fun α ↦ if α ∈ G ∧ α ≠ 0 then c' else 0) :
        Module.End ℂ (Matrix (ZMod 3) (ZMod 3) ℂ)) ρ =
      (c' : ℂ) • (weylOp 3 a * ρ * (weylOp 3 a)ᴴ +
        weylOp 3 b * ρ * (weylOp 3 b)ᴴ - (2 : ℂ) • ρ) := by
  classical
  rw [weylGenerator_apply]
  have hsub : ({a, b} : Finset (PhaseSpace 3)) ⊆ Finset.univ.erase 0 := by
    intro α hα; rw [Finset.mem_insert, Finset.mem_singleton] at hα; rw [Finset.mem_erase]
    exact ⟨by rcases hα with rfl | rfl <;> assumption, Finset.mem_univ _⟩
  have hsum : (∑ α ∈ Finset.univ.erase (0 : PhaseSpace 3),
        ((if α ∈ G ∧ α ≠ 0 then c' else 0 : ℝ) : ℂ) •
          (weylOp 3 α * ρ * (weylOp 3 α)ᴴ - ρ)) =
      ∑ α ∈ ({a, b} : Finset (PhaseSpace 3)),
        (c' : ℂ) • (weylOp 3 α * ρ * (weylOp 3 α)ᴴ - ρ) := by
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun α hα ↦ ?_
      have hα0 : α ≠ 0 := (Finset.mem_erase.mp (hsub hα)).1
      have hmem : α ∈ G := (hset α hα0).mpr (by simpa using hα)
      rw [ite_true_eq ⟨hmem, hα0⟩]
    · intro α hα hnot
      have hα0 : α ≠ 0 := (Finset.mem_erase.mp hα).1
      rw [Finset.mem_insert, Finset.mem_singleton] at hnot
      rw [ite_false_eq fun h ↦ hnot ((hset α hα0).mp h.1), Complex.ofReal_zero, zero_smul]
  rw [hsum, Finset.sum_pair hab, ← smul_add]; congr 1; ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- Characterization of the three generators `remark6Generator k c'` as
$c' (U_a \rho U_a^\dagger + U_b \rho U_b^\dagger - 2\rho)$ for $\{a, b\} \in \{\{1, 2\},
\{3, 6\}, \{5, 7\}\}$, together with the semigroup identity $\mathcal{E}_{\mathrm{iso}}^{(k)}(t)
= \exp(t \mathcal{L}^{(k)})$ and master equation. -/
theorem remark6_generators (c' : ℝ) :
    (∀ (k : Fin 3) (t : ℝ),
      isoWeylMap 3 (remark6Subgroups k) (isoSemigroupParam 3 (3 * c')) t =
        Matrix.superopExp t (remark6Generator k c')) ∧
    (∀ (k : Fin 3) (t : ℝ) (ρ : Matrix (ZMod 3) (ZMod 3) ℂ),
      HasDerivAt
        (fun s ↦ isoWeylMap 3 (remark6Subgroups k) (isoSemigroupParam 3 (3 * c')) s ρ)
        (remark6Generator k c'
          (isoWeylMap 3 (remark6Subgroups k) (isoSemigroupParam 3 (3 * c')) t ρ)) t) ∧
    (∀ ρ : Matrix (ZMod 3) (ZMod 3) ℂ,
      remark6Generator 0 c' ρ =
        (c' : ℂ) • (weylOp 3 (qutritIndexEquiv 1) * ρ * (weylOp 3 (qutritIndexEquiv 1))ᴴ +
          weylOp 3 (qutritIndexEquiv 2) * ρ * (weylOp 3 (qutritIndexEquiv 2))ᴴ -
          (2 : ℂ) • ρ)) ∧
    (∀ ρ : Matrix (ZMod 3) (ZMod 3) ℂ,
      remark6Generator 1 c' ρ =
        (c' : ℂ) • (weylOp 3 (qutritIndexEquiv 3) * ρ * (weylOp 3 (qutritIndexEquiv 3))ᴴ +
          weylOp 3 (qutritIndexEquiv 6) * ρ * (weylOp 3 (qutritIndexEquiv 6))ᴴ -
          (2 : ℂ) • ρ)) ∧
    (∀ ρ : Matrix (ZMod 3) (ZMod 3) ℂ,
      remark6Generator 2 c' ρ =
        (c' : ℂ) • (weylOp 3 (qutritIndexEquiv 5) * ρ * (weylOp 3 (qutritIndexEquiv 5))ᴴ +
          weylOp 3 (qutritIndexEquiv 7) * ρ * (weylOp 3 (qutritIndexEquiv 7))ᴴ -
          (2 : ℂ) • ρ)) := by
  classical
  have hgen_eq (k : Fin 3) : remark6Generator k c' =
      weylGenerator 3
        (fun α ↦ if α ∈ remark6Subgroups k ∧ α ≠ 0 then
          (3 * c') / (Nat.card (remark6Subgroups k) : ℝ) else 0) := by
    rw [remark6Generator_def]; congr 1; ext α; rw [remark6Subgroups_card k]
    split_ifs <;> simp_all [mul_div_cancel_left₀]
  have hexp : ∀ (k : Fin 3) (t : ℝ),
      isoWeylMap 3 (remark6Subgroups k) (isoSemigroupParam 3 (3 * c')) t =
        Matrix.superopExp t (remark6Generator k c') := fun k t ↦ by
    have hG : 2 ≤ Nat.card (remark6Subgroups k) := by rw [remark6Subgroups_card]; decide
    rw [hgen_eq k, show isoSemigroupParam 3 (3 * c') =
      isoSemigroupParam (Nat.card (remark6Subgroups k)) (3 * c') by rw [remark6Subgroups_card k]]
    exact isoWeylMap_eq_superopExp 3 hG (3 * c') t
  refine ⟨hexp, fun k t ρ ↦ ?_, fun ρ ↦ ?_, fun ρ ↦ ?_, fun ρ ↦ ?_⟩
  · rw [show (fun s ↦ isoWeylMap 3 (remark6Subgroups k) (isoSemigroupParam 3 (3 * c')) s ρ) =
        fun s ↦ Matrix.superopExp s (remark6Generator k c') ρ from
      funext fun s ↦ hexp k s ▸ rfl, hexp k t, remark6Generator_def,
      ← superopExp_weylGenerator_comm_apply]
    exact Matrix.hasDerivAt_superopExp _ ρ t
  · rw [remark6Generator_def]
    refine weylGenerator_two_nonzero_apply _ _ (by decide) (by decide) (by decide) (fun α h ↦ ?_)
      c' ρ
    rcases phaseSpace3_eq_cases α with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (h rfl).elim
    all_goals simp only [remark6Subgroups_def.1, mem_qutritSubgroup_zero,
      qutritIndexEquiv_apply]; decide
  · rw [remark6Generator_def]
    refine weylGenerator_two_nonzero_apply _ _ (by decide) (by decide) (by decide) (fun α h ↦ ?_)
      c' ρ
    rcases phaseSpace3_eq_cases α with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (h rfl).elim
    all_goals simp only [remark6Subgroups_def.2.1, mem_qutritSubgroup_one,
      qutritIndexEquiv_apply]; decide
  · rw [remark6Generator_def]
    refine weylGenerator_two_nonzero_apply _ _ (by decide) (by decide) (by decide) (fun α h ↦ ?_)
      c' ρ
    rcases phaseSpace3_eq_cases α with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (h rfl).elim
    all_goals simp only [remark6Subgroups_def.2.2, mem_qutritSubgroup_three,
      qutritIndexEquiv_apply]; decide

/-- When `0 ≤ c'`, each `remark6Generator k c'` is a QDS generator. -/
theorem isQDSGenerator_remark6Generator {c' : ℝ} (hc' : 0 ≤ c') (k : Fin 3) :
    Matrix.IsQDSGenerator (remark6Generator k c') := by
  classical
  rw [remark6Generator_def]
  exact isQDSGenerator_weylGenerator 3 fun α _ ↦ by split_ifs <;> [exact hc'; exact le_rfl]

private lemma mem_remark6Subgroups_iff (j : Fin 3) (u : PhaseSpace 3) :
    u ∈ remark6Subgroups j ↔
      match j with | 0 => u.1 = 0 | 1 => u.2 = 0 | 2 => u.1 + u.2 = 0 := by
  fin_cases j <;> simp [remark6Subgroups]

private lemma remark6_covered_decayRate (c' t : ℝ) {α : PhaseSpace 3} (hα : α ≠ 0)
    (k : Fin 3) (huniq : ∀ j : Fin 3, α ∈ remark6Subgroups j ↔ j = k) :
    decayRate 3 (mixWeights 3 3 3 remark6Subgroups (fun _ ↦ 1 / 3) (3 * c') t)
      (mixWeightsDeriv 3 3 3 remark6Subgroups (fun _ ↦ 1 / 3) (3 * c') t) α = c' / 3 := by
  rw [decayRate_mixWeights_unique_covered 3 3 3 remark6Subgroups (fun _ ↦ by norm_num) (by simp)
    (by decide) remark6Subgroups_card (3 * c') t hα k huniq,
    qutrit_dualOverlapSet_erase_zero_eq_empty remark6Subgroups remark6Subgroups_injective
      remark6Subgroups_card,
    Finset.sum_empty, sub_zero, qutrit_card_sympDual (remark6Subgroups_card k)]
  simp [Finset.card_erase_of_mem (Finset.mem_univ k)]; ring

private lemma remark6_uncovered_decayRate (c' t : ℝ) {α : PhaseSpace 3} (hα : α ≠ 0)
    (huncov : ∀ k : Fin 3, α ∉ remark6Subgroups k) :
    decayRate 3 (mixWeights 3 3 3 remark6Subgroups (fun _ ↦ 1 / 3) (3 * c') t)
      (mixWeightsDeriv 3 3 3 remark6Subgroups (fun _ ↦ 1 / 3) (3 * c') t) α =
      -(2 * c' / 3) * ((Real.exp (3 * c' * t) - 1) / (Real.exp (3 * c' * t) + 2)) := by
  rw [qutrit_uncovered_decayRate remark6Subgroups remark6Subgroups_injective
    remark6Subgroups_card (fun _ ↦ by norm_num) (by simp) (3 * c') t hα huncov]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, rateAuxFunc_def]
  have hexp_eq : Real.exp (-(3 * c') * t) = (Real.exp (3 * c' * t))⁻¹ := by
    rw [← Real.exp_neg]; ring_nf
  rw [hexp_eq]; field_simp [(Real.exp_pos _).ne',
    show (1 / 3 : ℝ) + (1 - 1 / 3) * (Real.exp (3 * c' * t))⁻¹ ≠ 0 by positivity,
    show Real.exp (3 * c' * t) + 2 ≠ 0 by positivity]; ring

/-- Exact GKLS decay rates for the explicit three-way mixture ($x_k = 1/3$, $c = 3c'$,
$c' > 0$, $t \ge 0$): $\gamma_\alpha(t) = c' / 3 > 0$ for $\alpha \in \{1, 2, 3, 6, 5, 7\}$, and
$\gamma_\alpha(t) = -\frac{2c'}{3}\frac{e^{3c't} - 1}{e^{3c't} + 2} \le 0$ ($< 0$ for $t > 0$)
for $\alpha \in \{4, 8\}$. -/
theorem remark6_decayRates {c' t : ℝ} (hc' : 0 < c') (ht : 0 ≤ t) :
    (∀ i ∈ ({1, 2, 3, 6, 5, 7} : Finset (Fin 9)),
      decayRate 3 (mixWeights 3 3 3 remark6Subgroups (fun _ ↦ 1 / 3) (3 * c') t)
        (mixWeightsDeriv 3 3 3 remark6Subgroups (fun _ ↦ 1 / 3) (3 * c') t)
        (qutritIndexEquiv i) = c' / 3 ∧
      0 < decayRate 3 (mixWeights 3 3 3 remark6Subgroups (fun _ ↦ 1 / 3) (3 * c') t)
        (mixWeightsDeriv 3 3 3 remark6Subgroups (fun _ ↦ 1 / 3) (3 * c') t)
        (qutritIndexEquiv i)) ∧
    (∀ i ∈ ({4, 8} : Finset (Fin 9)),
      decayRate 3 (mixWeights 3 3 3 remark6Subgroups (fun _ ↦ 1 / 3) (3 * c') t)
        (mixWeightsDeriv 3 3 3 remark6Subgroups (fun _ ↦ 1 / 3) (3 * c') t)
        (qutritIndexEquiv i) =
          -(2 * c' / 3) * ((Real.exp (3 * c' * t) - 1) / (Real.exp (3 * c' * t) + 2)) ∧
      decayRate 3 (mixWeights 3 3 3 remark6Subgroups (fun _ ↦ 1 / 3) (3 * c') t)
        (mixWeightsDeriv 3 3 3 remark6Subgroups (fun _ ↦ 1 / 3) (3 * c') t)
        (qutritIndexEquiv i) ≤ 0 ∧
      (0 < t →
        decayRate 3 (mixWeights 3 3 3 remark6Subgroups (fun _ ↦ 1 / 3) (3 * c') t)
          (mixWeightsDeriv 3 3 3 remark6Subgroups (fun _ ↦ 1 / 3) (3 * c') t)
          (qutritIndexEquiv i) < 0)) := by
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · have hcov : ∃ k : Fin 3, ∀ j : Fin 3, qutritIndexEquiv i ∈ remark6Subgroups j ↔ j = k := by
      fin_cases i <;> first
        | exact absurd hi (by decide)
        | (refine ⟨0, fun j ↦ ?_⟩; rw [mem_remark6Subgroups_iff]; fin_cases j <;> decide)
        | (refine ⟨1, fun j ↦ ?_⟩; rw [mem_remark6Subgroups_iff]; fin_cases j <;> decide)
        | (refine ⟨2, fun j ↦ ?_⟩; rw [mem_remark6Subgroups_iff]; fin_cases j <;> decide)
    have hα : qutritIndexEquiv i ≠ 0 := by
      fin_cases i <;> first | exact absurd hi (by decide) | decide
    obtain ⟨k, hk⟩ := hcov
    have heq := remark6_covered_decayRate c' t hα k hk
    exact ⟨heq, by rw [heq]; positivity⟩
  · have hα : qutritIndexEquiv i ≠ 0 := by
      fin_cases i <;> first | exact absurd hi (by decide) | decide
    have huncov : ∀ k : Fin 3, qutritIndexEquiv i ∉ remark6Subgroups k := fun k ↦ by
      rw [mem_remark6Subgroups_iff]
      fin_cases i <;> first | exact absurd hi (by decide) | (fin_cases k <;> decide)
    have heq := remark6_uncovered_decayRate c' t hα huncov
    have hden_pos : 0 < Real.exp (3 * c' * t) + 2 := by positivity
    refine ⟨heq, ?_, fun ht_pos ↦ ?_⟩
    · rw [heq]
      have := div_nonneg (sub_nonneg.mpr (Real.one_le_exp (by positivity : 0 ≤ 3 * c' * t)))
        hden_pos.le
      nlinarith
    · rw [heq]
      have := div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity : 0 < 3 * c' * t)))
        hden_pos
      nlinarith

/-- Eternal non-Markovianity of the explicit three-way mixture for any `c' > 0`. -/
theorem remark6_ENM {c' : ℝ} (hc' : 0 < c') :
    IsWeylEternallyNonMarkovian 3
      (mixWeights 3 3 3 remark6Subgroups (fun _ ↦ 1 / 3) (3 * c')) :=
  (qutrit_three_way_ENM remark6Subgroups remark6Subgroups_injective remark6Subgroups_card
    (fun _ ↦ by norm_num) (by simp) (by positivity)).2.2

/-- Witness distinguishing the exact uncovered decay rate in the explicit three-way mixture from
the expression $-\frac{2c'}{3}\frac{e^{2c't} - e^{c't}}{e^{2c't} + 2e^{c't}}$ printed in the
source preprint for any $c' > 0$ and $t > 0$. -/
theorem remark6_erratum_witness {c' t : ℝ} (hc' : 0 < c') (ht : 0 < t) :
    decayRate 3 (mixWeights 3 3 3 remark6Subgroups (fun _ ↦ 1 / 3) (3 * c') t)
      (mixWeightsDeriv 3 3 3 remark6Subgroups (fun _ ↦ 1 / 3) (3 * c') t)
      (qutritIndexEquiv 4) <
      -(2 * c' / 3) *
        ((Real.exp (2 * c' * t) - Real.exp (c' * t)) /
          (Real.exp (2 * c' * t) + 2 * Real.exp (c' * t))) := by
  rw [(remark6_decayRates hc' ht.le).2 4 (by simp) |>.1]
  have hlt : Real.exp (c' * t) < Real.exp (3 * c' * t) := Real.exp_lt_exp.mpr (by nlinarith)
  have hsimp : (Real.exp (2 * c' * t) - Real.exp (c' * t)) /
      (Real.exp (2 * c' * t) + 2 * Real.exp (c' * t)) =
      (Real.exp (c' * t) - 1) / (Real.exp (c' * t) + 2) := by
    rw [show Real.exp (2 * c' * t) = Real.exp (c' * t) * Real.exp (c' * t) by
      rw [← Real.exp_add]; congr 1; ring]
    field_simp [(Real.exp_pos (c' * t)).ne', show Real.exp (c' * t) + 2 ≠ 0 by positivity]
  have hsub : (Real.exp (c' * t) - 1) / (Real.exp (c' * t) + 2) <
      (Real.exp (3 * c' * t) - 1) / (Real.exp (3 * c' * t) + 2) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
  rw [hsimp]; nlinarith

end TwoAndThreeWayENM

/-! ### 3. Full-coverage four-way qutrit mixtures (Section V.B) -/

section FourWayMixtures

/-- Exact GKLS decay-rate formula for a four-way mixture of distinct order-$3$ qutrit subgroups:
for $\alpha \in G_k \setminus \{0\}$,
$\gamma_\alpha(t) = \frac{1}{9}\left(c - \sum_{j \neq k} f(x_j) + 2 f(x_k)\right)$. -/
theorem qutrit_four_way_decayRate (G : Fin 4 → AddSubgroup (PhaseSpace 3))
    (hinj : Function.Injective G) (hcard : ∀ k : Fin 4, Nat.card (G k) = 3)
    {x : Fin 4 → ℝ} (hx0 : ∀ k : Fin 4, 0 ≤ x k) (hx1 : ∑ k : Fin 4, x k = 1)
    (c t : ℝ) {α : PhaseSpace 3} (hα : α ≠ 0) (k : Fin 4) (hαk : α ∈ G k) :
    decayRate 3 (mixWeights 3 3 4 G x c t) (mixWeightsDeriv 3 3 4 G x c t) α =
      (1 / 9 : ℝ) *
        (c - ∑ j ∈ Finset.univ.erase k, rateAuxFunc c t (x j) +
          2 * rateAuxFunc c t (x k)) := by
  have huniq : ∀ j : Fin 4, α ∈ G j ↔ j = k := fun j ↦
    ⟨fun hαj ↦ by
      by_contra hne
      exact hα (AddSubgroup.mem_bot.mp
        ((qutrit_disjoint_of_injective G hinj hcard hne) ▸ ⟨hαj, hαk⟩)),
     fun hjk ↦ hjk ▸ hαk⟩
  rw [decayRate_mixWeights_unique_covered 3 3 4 G hx0 hx1 (by decide) hcard c t hα k huniq,
    qutrit_dualOverlapSet_erase_zero_eq_empty G hinj hcard, Finset.sum_empty, sub_zero,
    qutrit_card_sympDual (hcard k)]
  norm_num

/-- Exact decay-rate formula for the uniform four-way mixture ($x_k = 1/4$): for every nonzero
channel $\alpha \neq 0$, $\gamma_\alpha(t) = \frac{c}{3(e^{ct} + 3)}$. -/
theorem qutrit_four_way_uniform_decayRate (c t : ℝ) {α : PhaseSpace 3} (hα : α ≠ 0) :
    decayRate 3 (mixWeights 3 3 4 qutritSubgroup (fun _ ↦ 1 / 4) c t)
      (mixWeightsDeriv 3 3 4 qutritSubgroup (fun _ ↦ 1 / 4) c t) α =
      c / (3 * (Real.exp (c * t) + 3)) := by
  obtain ⟨k, hαk⟩ := qutritSubgroup_cover α
  rw [qutrit_four_way_decayRate qutritSubgroup qutritSubgroup_injective qutritSubgroup_card
    (fun _ ↦ by norm_num) (by simp) c t hα k hαk]
  simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, rateAuxFunc_def, show Real.exp (-c * t) =
      (Real.exp (c * t))⁻¹ by rw [← Real.exp_neg]; ring_nf]
  field_simp [(Real.exp_pos _).ne',
    show (1 / 4 : ℝ) + (1 - 1 / 4) * (Real.exp (c * t))⁻¹ ≠ 0 by positivity,
    show Real.exp (c * t) + 3 ≠ 0 by positivity]; ring

/-- Markovianity of the uniform four-way mixture ($x_k = 1/4$) for all $c \ge 0$. -/
theorem qutrit_four_way_uniform_markovian {c : ℝ} (hc : 0 ≤ c) :
    IsWeylMarkovian 3 (mixWeights 3 3 4 qutritSubgroup (fun _ ↦ 1 / 4) c) := by
  rw [isWeylMarkovian_iff_of_hasDerivAt 3
    (p' := mixWeightsDeriv 3 3 4 qutritSubgroup (fun _ ↦ 1 / 4) c)
    (fun t _ u ↦ hasDerivAt_mixWeights 3 3 4 qutritSubgroup (fun _ ↦ 1 / 4) c t u)]
  intro t _ α hα
  rw [qutrit_four_way_uniform_decayRate c t hα]; exact div_nonneg hc (by positivity)

private lemma rateAuxFunc_le_of_le {c t y₁ y₂ : ℝ} (hc : 0 < c) (ht : 0 ≤ t)
    (hy₁ : 0 ≤ y₁) (hy₂ : 0 ≤ y₂) (hle : y₁ ≤ y₂) :
    rateAuxFunc c t y₁ ≤ rateAuxFunc c t y₂ := by
  have he_pos : 0 < Real.exp (-c * t) := Real.exp_pos _
  have he1 : Real.exp (-c * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  rw [rateAuxFunc_def, rateAuxFunc_def, div_le_div_iff₀ (by nlinarith) (by nlinarith)]
  have hdiff : c * y₂ * (y₁ + (1 - y₁) * Real.exp (-c * t)) -
      c * y₁ * (y₂ + (1 - y₂) * Real.exp (-c * t)) = c * (y₂ - y₁) * Real.exp (-c * t) := by ring
  linarith [mul_nonneg (mul_nonneg hc.le (sub_nonneg.mpr hle)) he_pos.le]

/-- Explicit neighborhood Markovianity around the uniform four-way mixture: if every mixing
weight satisfies $|x_k - 1/4| < 1/200$, $\sum_{k=0}^3 x_k = 1$, and $c > 0$, then the mixture is
Weyl-Markovian. -/
theorem qutrit_four_way_neighborhood_markovian {x : Fin 4 → ℝ}
    (hx : ∀ k : Fin 4, |x k - 1 / 4| < 1 / 200) (hx1 : ∑ k : Fin 4, x k = 1)
    {c : ℝ} (hc : 0 < c) :
    IsWeylMarkovian 3 (mixWeights 3 3 4 qutritSubgroup x c) := by
  have hx_bounds (k : Fin 4) : 49 / 200 ≤ x k ∧ x k ≤ 51 / 200 := by
    have h := abs_lt.mp (hx k); constructor <;> linarith
  have hx0 : ∀ k : Fin 4, 0 ≤ x k := fun k ↦ by linarith [(hx_bounds k).1]
  rw [isWeylMarkovian_iff_of_hasDerivAt 3
    (p' := mixWeightsDeriv 3 3 4 qutritSubgroup x c)
    (fun t _ u ↦ hasDerivAt_mixWeights 3 3 4 qutritSubgroup x c t u)]
  intro t ht α hα; obtain ⟨k, hαk⟩ := qutritSubgroup_cover α
  rw [qutrit_four_way_decayRate qutritSubgroup qutritSubgroup_injective qutritSubgroup_card
    hx0 hx1 c t hα k hαk]
  have herase_card : (Finset.univ.erase k : Finset (Fin 4)).card = 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
  have hsum_le : ∑ j ∈ Finset.univ.erase k, rateAuxFunc c t (x j) ≤
      3 * rateAuxFunc c t (51 / 200) :=
    (Finset.sum_le_sum fun j _ ↦
      rateAuxFunc_le_of_le hc ht (hx0 j) (by norm_num) (hx_bounds j).2).trans_eq
      (by rw [Finset.sum_const, herase_card, nsmul_eq_mul, Nat.cast_ofNat])
  have hxk_ge : rateAuxFunc c t (49 / 200) ≤ rateAuxFunc c t (x k) :=
    rateAuxFunc_le_of_le hc ht (by norm_num) (hx0 k) (hx_bounds k).1
  have hcore_pos : 0 < c - 3 * rateAuxFunc c t (51 / 200) + 2 * rateAuxFunc c t (49 / 200) := by
    let e : ℝ := Real.exp (-c * t); have he_pos : 0 < e := Real.exp_pos _
    have hden_prod : 0 < (51 + 149 * e) * (49 + 151 * e) := by positivity
    have hid : c - 3 * rateAuxFunc c t (51 / 200) + 2 * rateAuxFunc c t (49 / 200) =
        c * e * (6501 + 22499 * e) / ((51 + 149 * e) * (49 + 151 * e)) := by
      simp only [rateAuxFunc_def]
      change c - 3 * (c * (51 / 200) / (51 / 200 + (1 - 51 / 200) * e)) +
          2 * (c * (49 / 200) / (49 / 200 + (1 - 49 / 200) * e)) = _
      field_simp [show (51 / 200 : ℝ) + (1 - 51 / 200) * e ≠ 0 by positivity,
        show (49 / 200 : ℝ) + (1 - 49 / 200) * e ≠ 0 by positivity, hden_prod.ne']; ring
    rw [hid]; exact div_pos (by positivity) hden_prod
  linarith

/-- Strict rest-weight subadditivity inequality for four-way qutrit mixtures: for any
$k \in \mathrm{Fin}\;4$, $c > 0$, $t > 0$, and $x_j > 0$ ($j \neq k$),
$f(\sum_{j \neq k} x_j) < \sum_{j \neq k} f(x_j)$. -/
theorem qutrit_four_way_rest_strict_ineq (k : Fin 4) {c t : ℝ} (hc : 0 < c) (ht : 0 < t)
    {x : Fin 4 → ℝ} (hx0 : ∀ j : Fin 4, j ≠ k → 0 < x j) :
    rateAuxFunc c t (∑ j ∈ Finset.univ.erase k, x j) <
      ∑ j ∈ Finset.univ.erase k, rateAuxFunc c t (x j) := by
  let S : ℝ := ∑ j ∈ Finset.univ.erase k, x j; let e : ℝ := Real.exp (-c * t)
  have he_pos : 0 < e := Real.exp_pos _
  have he_lt1 : e < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hx_nonneg : ∀ j ∈ Finset.univ.erase k, 0 ≤ x j := fun j hj ↦
    (hx0 j (Finset.mem_erase.mp hj).1).le
  have herase_card : (Finset.univ.erase k : Finset (Fin 4)).card = 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
  have hS_pos : 0 < S := by
    obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.erase k).card)
    exact lt_of_lt_of_le (hx0 j₀ (Finset.mem_erase.mp hj₀).1) (Finset.single_le_sum hx_nonneg hj₀)
  have hdenS : 0 < S + (1 - S) * e := by
    rw [show S + (1 - S) * e = e + (1 - e) * S by ring]; nlinarith
  have hterm : ∀ j ∈ Finset.univ.erase k,
      x j * (c / (S + (1 - S) * e)) < rateAuxFunc c t (x j) := by
    intro j hj; have hxj : 0 < x j := hx0 j (Finset.mem_erase.mp hj).1
    obtain ⟨j₁, hj₁, j₂, hj₂, hj12⟩ :=
      Finset.one_lt_card.mp (by omega : 1 < (Finset.univ.erase k).card)
    obtain ⟨j', hj', hjj'⟩ : ∃ j' ∈ Finset.univ.erase k, j' ≠ j := by
      by_cases h1 : j₁ = j
      · exact ⟨j₂, hj₂, fun h ↦ hj12 (h1.trans h.symm)⟩
      · exact ⟨j₁, hj₁, h1⟩
    have hxj' : 0 < x j' := hx0 j' (Finset.mem_erase.mp hj').1
    have hxj_lt_S : x j < S :=
      lt_of_lt_of_le (by linarith) (Finset.add_le_sum hx_nonneg hj hj' hjj'.symm)
    have hdenj : 0 < x j + (1 - x j) * e := by
      rw [show x j + (1 - x j) * e = e + (1 - e) * x j by ring]; nlinarith
    have hden_lt : x j + (1 - x j) * e < S + (1 - S) * e := by
      have : (S + (1 - S) * e) - (x j + (1 - x j) * e) = (S - x j) * (1 - e) := by ring
      nlinarith [mul_pos (sub_pos.mpr hxj_lt_S) (sub_pos.mpr he_lt1)]
    calc x j * (c / (S + (1 - S) * e))
        < x j * (c / (x j + (1 - x j) * e)) :=
          mul_lt_mul_of_pos_left (div_lt_div_of_pos_left hc hdenj hden_lt) hxj
      _ = rateAuxFunc c t (x j) := by rw [rateAuxFunc_def]; dsimp [e]; ring
  calc rateAuxFunc c t S
      = ∑ j ∈ Finset.univ.erase k, x j * (c / (S + (1 - S) * e)) := by
        rw [rateAuxFunc_def, ← Finset.sum_mul]; dsimp [S, e]; ring
    _ < ∑ j ∈ Finset.univ.erase k, rateAuxFunc c t (x j) :=
        Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by omega)) hterm

/-- Concrete non-uniform four-way mixture ($x = (1/20, 19/60, 19/60, 19/60)$, $c = 1$)
exhibiting non-Markovianity (`IsWeylNonMarkovian`). -/
theorem qutrit_four_way_nonuniform_nonMarkovian :
    IsWeylNonMarkovian 3
      (mixWeights 3 3 4 qutritSubgroup (![1 / 20, 19 / 60, 19 / 60, 19 / 60] : Fin 4 → ℝ) 1) := by
  let x : Fin 4 → ℝ := ![1 / 20, 19 / 60, 19 / 60, 19 / 60]
  have hx0 : ∀ k : Fin 4, 0 ≤ x k := fun k ↦ by fin_cases k <;> norm_num [x]
  have hx1 : ∑ k : Fin 4, x k = 1 := by rw [Fin.sum_univ_four]; norm_num [x]
  rw [isWeylNonMarkovian_iff_of_hasDerivAt 3
    (p' := mixWeightsDeriv 3 3 4 qutritSubgroup x 1)
    (fun t _ u ↦ hasDerivAt_mixWeights 3 3 4 qutritSubgroup x 1 t u)]
  refine ⟨1, zero_lt_one, ((0 : ZMod 3), (1 : ZMod 3)), by decide, ?_⟩
  rw [qutrit_four_way_decayRate qutritSubgroup qutritSubgroup_injective qutritSubgroup_card
    hx0 hx1 1 1 (by decide) 0 (by simp)]
  have herase : ∑ j ∈ Finset.univ.erase (0 : Fin 4), rateAuxFunc 1 1 (x j) =
      3 * rateAuxFunc 1 1 (19 / 60) := by
    rw [show (Finset.univ.erase (0 : Fin 4) : Finset (Fin 4)) = {1, 2, 3} by decide]; simp [x]; ring
  rw [herase]; let e : ℝ := Real.exp (-1); have he_pos : 0 < e := Real.exp_pos _
  have he_lt_half : e < 1 / 2 := by
    have hexp1 : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    dsimp [e]; rw [Real.exp_neg, ← one_div]; exact one_div_lt_one_div_of_lt (by norm_num) hexp1
  have hden_pos : 0 < (19 + 41 * e) * (1 + 19 * e) := by positivity
  have hid : (1 / 9 : ℝ) *
      (1 - 3 * rateAuxFunc 1 1 (19 / 60) + 2 * rateAuxFunc 1 1 (1 / 20)) =
      e * (-599 + 779 * e) / (9 * (19 + 41 * e) * (1 + 19 * e)) := by
    simp only [rateAuxFunc_def, show Real.exp (-(1 : ℝ) * 1) = e by simp [e]]
    field_simp [show (19 / 60 : ℝ) + (1 - 19 / 60) * e ≠ 0 by positivity,
      show (1 / 20 : ℝ) + (1 - 1 / 20) * e ≠ 0 by positivity, hden_pos.ne']; ring
  change (1 / 9 : ℝ) * (1 - 3 * rateAuxFunc 1 1 (19 / 60) + 2 * rateAuxFunc 1 1 (x 0)) < 0
  rw [show x 0 = 1 / 20 from rfl, hid]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg he_pos (by linarith)) (by positivity)

end FourWayMixtures

/-! ### 4. Qutrit MUBs, unitary operators, and generalized Pauli channels (Section V.C) -/

section QutritMUBAndGenPauli

/-- The complete set of four mutually unbiased bases $\mathcal{B}_1, \dots, \mathcal{B}_4$ on
$\mathbb{C}^3$ (`Fin 4` indexed $\alpha \in \{0, 1, 2, 3\}$, basis vector $l \in \mathbb{Z}_3$,
coordinate $a \in \mathbb{Z}_3$). -/
noncomputable def qutritMUB (α : Fin 4) (l a : ZMod 3) : ℂ :=
  match α with
  | 0 => ((Real.sqrt 3 : ℝ)⁻¹ : ℂ) * WeylHeisenberg.rootOfUnity (l * a)
  | 1 => if a = l then 1 else 0
  | 2 => ((Real.sqrt 3 : ℝ)⁻¹ : ℂ) * WeylHeisenberg.rootOfUnity (l * a + a ^ 2)
  | 3 => ((Real.sqrt 3 : ℝ)⁻¹ : ℂ) * WeylHeisenberg.rootOfUnity (l * a - a ^ 2)

/-- Definitional expansion of `qutritMUB`. -/
theorem qutritMUB_def (α : Fin 4) (l a : ZMod 3) :
    qutritMUB α l a =
      match α with
      | 0 => ((Real.sqrt 3 : ℝ)⁻¹ : ℂ) * WeylHeisenberg.rootOfUnity (l * a)
      | 1 => if a = l then 1 else 0
      | 2 => ((Real.sqrt 3 : ℝ)⁻¹ : ℂ) * WeylHeisenberg.rootOfUnity (l * a + a ^ 2)
      | 3 => ((Real.sqrt 3 : ℝ)⁻¹ : ℂ) * WeylHeisenberg.rootOfUnity (l * a - a ^ 2) := rfl

private noncomputable def fourierMUB (c l a : ZMod 3) : ℂ :=
  ((Real.sqrt 3 : ℝ)⁻¹ : ℂ) * WeylHeisenberg.rootOfUnity (l * a + c * a ^ 2)

private lemma qutritMUB_zero_eq_fourier : qutritMUB 0 = fourierMUB 0 := by
  ext l a; simp [qutritMUB, fourierMUB]

private lemma qutritMUB_two_eq_fourier : qutritMUB 2 = fourierMUB 1 := by
  ext l a; simp [qutritMUB, fourierMUB]

private lemma qutritMUB_three_eq_fourier : qutritMUB 3 = fourierMUB 2 := by
  ext l a; simp only [qutritMUB, fourierMUB]; congr 2
  have h3 : (3 : ZMod 3) = 0 := by decide
  linear_combination -(a ^ 2) * h3

private lemma sum_rootOfUnity_zmod3_mul (k : ZMod 3) :
    ∑ x : ZMod 3, WeylHeisenberg.rootOfUnity (k * x) = if k = 0 then (3 : ℂ) else 0 := by
  have htr := Matrix.trace_weylHeisenberg (0 : ZMod 3) k
  simpa [Matrix.trace, Matrix.diag_apply, Matrix.weylHeisenberg_apply] using htr

private lemma inv_sqrt3_mul_star :
    ((Real.sqrt 3 : ℝ)⁻¹ : ℂ) * star ((Real.sqrt 3 : ℝ)⁻¹ : ℂ) = (3 : ℂ)⁻¹ := by
  rw [RCLike.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (by norm_num)]
  push_cast; rfl

private lemma fourierMUB_dot (c l m : ZMod 3) :
    star (fourierMUB c l) ⬝ᵥ fourierMUB c m = if l = m then 1 else 0 := by
  simp only [dotProduct, Pi.star_apply, fourierMUB, star_mul', WeylHeisenberg.rootOfUnity_star]
  have hterm : ∀ a : ZMod 3,
      star ((Real.sqrt 3 : ℝ)⁻¹ : ℂ) * WeylHeisenberg.rootOfUnity (-(l * a + c * a ^ 2)) *
        (((Real.sqrt 3 : ℝ)⁻¹ : ℂ) * WeylHeisenberg.rootOfUnity (m * a + c * a ^ 2)) =
      (3 : ℂ)⁻¹ * WeylHeisenberg.rootOfUnity ((m - l) * a) := fun a ↦ by
    calc _ = (((Real.sqrt 3 : ℝ)⁻¹ : ℂ) * star ((Real.sqrt 3 : ℝ)⁻¹ : ℂ)) *
          (WeylHeisenberg.rootOfUnity (-(l * a + c * a ^ 2)) *
            WeylHeisenberg.rootOfUnity (m * a + c * a ^ 2)) := by ring
      _ = (3 : ℂ)⁻¹ * WeylHeisenberg.rootOfUnity ((m - l) * a) := by
          rw [inv_sqrt3_mul_star, ← WeylHeisenberg.rootOfUnity_add]; congr 2; ring
  simp_rw [hterm, ← Finset.mul_sum, sum_rootOfUnity_zmod3_mul]
  by_cases hlm : l = m
  · subst hlm; simp
  · have hsub : m - l ≠ 0 := sub_ne_zero.mpr (Ne.symm hlm); simp [hlm, hsub]

private lemma normSq_eq_re_mul_star (z : ℂ) : ‖z‖ ^ 2 = (z * star z).re := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, RCLike.star_def, Complex.mul_conj,
    Complex.ofReal_re, Complex.normSq_apply]

private lemma fourierMUB_unbiased {c₁ c₂ : ZMod 3} (hc : c₁ ≠ c₂) (l m : ZMod 3) :
    ‖star (fourierMUB c₁ l) ⬝ᵥ fourierMUB c₂ m‖ ^ 2 = (1 / 3 : ℝ) := by
  let S : ℂ := ∑ a : ZMod 3, WeylHeisenberg.rootOfUnity ((m - l) * a + (c₂ - c₁) * a ^ 2)
  have hdot : star (fourierMUB c₁ l) ⬝ᵥ fourierMUB c₂ m = (3 : ℂ)⁻¹ * S := by
    simp only [dotProduct, Pi.star_apply, fourierMUB, star_mul', WeylHeisenberg.rootOfUnity_star,
      S, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    calc _ = (((Real.sqrt 3 : ℝ)⁻¹ : ℂ) * star ((Real.sqrt 3 : ℝ)⁻¹ : ℂ)) *
          (WeylHeisenberg.rootOfUnity (-(l * a + c₁ * a ^ 2)) *
            WeylHeisenberg.rootOfUnity (m * a + c₂ * a ^ 2)) := by ring
      _ = (3 : ℂ)⁻¹ * WeylHeisenberg.rootOfUnity ((m - l) * a + (c₂ - c₁) * a ^ 2) := by
          rw [inv_sqrt3_mul_star, ← WeylHeisenberg.rootOfUnity_add]; congr 2; ring
  have hS_sq : S * star S = 3 := by
    simp only [S, star_sum, WeylHeisenberg.rootOfUnity_star, Finset.sum_mul, Finset.mul_sum]
    have hsub (b : ZMod 3) :
        (∑ a : ZMod 3, WeylHeisenberg.rootOfUnity ((m - l) * a + (c₂ - c₁) * a ^ 2) *
          WeylHeisenberg.rootOfUnity (-((m - l) * b + (c₂ - c₁) * b ^ 2))) =
        ∑ h : ZMod 3, WeylHeisenberg.rootOfUnity ((m - l) * h + (c₂ - c₁) * h ^ 2) *
          WeylHeisenberg.rootOfUnity ((2 * (c₂ - c₁) * h) * b) := by
      let g : ZMod 3 → ℂ := fun a ↦
        WeylHeisenberg.rootOfUnity ((m - l) * a + (c₂ - c₁) * a ^ 2) *
          WeylHeisenberg.rootOfUnity (-((m - l) * b + (c₂ - c₁) * b ^ 2))
      rw [← Fintype.sum_equiv (Equiv.addRight b) (fun h ↦ g (h + b)) g (fun _ ↦ rfl)]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      dsimp only [g]; rw [← WeylHeisenberg.rootOfUnity_add, ← WeylHeisenberg.rootOfUnity_add]
      congr 1; ring
    simp_rw [hsub]; rw [Finset.sum_comm]
    simp_rw [show ∀ h : ZMod 3,
      (∑ b : ZMod 3, WeylHeisenberg.rootOfUnity ((m - l) * h + (c₂ - c₁) * h ^ 2) *
        WeylHeisenberg.rootOfUnity ((2 * (c₂ - c₁) * h) * b)) =
      WeylHeisenberg.rootOfUnity ((m - l) * h + (c₂ - c₁) * h ^ 2) *
        ∑ b : ZMod 3, WeylHeisenberg.rootOfUnity ((2 * (c₂ - c₁) * h) * b) from
      fun _ ↦ by rw [← Finset.mul_sum], sum_rootOfUnity_zmod3_mul]
    have h2c : 2 * (c₂ - c₁) ≠ 0 := mul_ne_zero (by decide) (sub_ne_zero.mpr hc.symm)
    rw [Finset.sum_eq_single (0 : ZMod 3)]
    · simp
    · intro h _ hh; rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (mul_ne_zero h2c hh), mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hS_re : (S * star S).re = 3 := by rw [hS_sq]; norm_num
  rw [hdot, norm_mul, mul_pow, norm_inv, Complex.norm_ofNat, normSq_eq_re_mul_star S, hS_re]
  norm_num

private lemma fourierMUB_std_unbiased (c l b : ZMod 3) :
    ‖star (fourierMUB c l) ⬝ᵥ qutritMUB 1 b‖ ^ 2 = (1 / 3 : ℝ) := by
  have hdot : star (fourierMUB c l) ⬝ᵥ qutritMUB 1 b = star (fourierMUB c l b) := by
    simp [dotProduct, qutritMUB]
  rw [hdot, norm_star]
  simp only [fourierMUB, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg 3)]
  have hnorm1 : ‖WeylHeisenberg.rootOfUnity (l * b + c * b ^ 2)‖ = 1 := by
    rw [WeylHeisenberg.rootOfUnity_def,
      show (2 * (Real.pi : ℂ) * Complex.I * ((l * b + c * b ^ 2).val : ℂ) / ((3 : ℕ) : ℂ)) =
        (((2 * Real.pi * ((l * b + c * b ^ 2).val : ℝ) / 3 : ℝ) : ℂ) * Complex.I) by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  rw [hnorm1, mul_one, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), one_div]

/-- Orthonormality of each of the four qutrit bases `qutritMUB α`:
$\langle \psi_a^{(\alpha)}, \psi_b^{(\alpha)} \rangle = \delta_{ab}$. -/
theorem qutritMUB_orthonormal (α : Fin 4) (a b : ZMod 3) :
    star (qutritMUB α a) ⬝ᵥ qutritMUB α b = if a = b then 1 else 0 := by
  fin_cases α <;> dsimp
  · rw [qutritMUB_zero_eq_fourier]; exact fourierMUB_dot 0 a b
  · simp [dotProduct, qutritMUB]; by_cases hab : a = b <;> simp_all [Ne.symm]
  · rw [qutritMUB_two_eq_fourier]; exact fourierMUB_dot 1 a b
  · rw [qutritMUB_three_eq_fourier]; exact fourierMUB_dot 2 a b

/-- Mutual unbiasedness of distinct qutrit bases `qutritMUB α` and `qutritMUB β`
($\alpha \neq \beta$): $|\langle \psi_a^{(\alpha)}, \psi_b^{(\beta)} \rangle|^2 = 1/3$. -/
theorem qutritMUB_unbiased {α β : Fin 4} (hαβ : α ≠ β) (a b : ZMod 3) :
    ‖star (qutritMUB α a) ⬝ᵥ qutritMUB β b‖ ^ 2 = (1 / 3 : ℝ) := by
  have hsymm (u v : ZMod 3 → ℂ) : ‖star u ⬝ᵥ v‖ = ‖star v ⬝ᵥ u‖ := by
    rw [← norm_star, show star (star u ⬝ᵥ v) = star v ⬝ᵥ u by simp [dotProduct, mul_comm]]
  fin_cases α <;> fin_cases β <;> dsimp <;> try exact absurd rfl hαβ
  · rw [qutritMUB_zero_eq_fourier]; exact fourierMUB_std_unbiased 0 a b
  · rw [qutritMUB_zero_eq_fourier, qutritMUB_two_eq_fourier]
    exact fourierMUB_unbiased (by decide) a b
  · rw [qutritMUB_zero_eq_fourier, qutritMUB_three_eq_fourier]
    exact fourierMUB_unbiased (by decide) a b
  · rw [hsymm, qutritMUB_zero_eq_fourier]; exact fourierMUB_std_unbiased 0 b a
  · rw [hsymm, qutritMUB_two_eq_fourier]; exact fourierMUB_std_unbiased 1 b a
  · rw [hsymm, qutritMUB_three_eq_fourier]; exact fourierMUB_std_unbiased 2 b a
  · rw [qutritMUB_two_eq_fourier, qutritMUB_zero_eq_fourier]
    exact fourierMUB_unbiased (by decide) a b
  · rw [qutritMUB_two_eq_fourier]; exact fourierMUB_std_unbiased 1 a b
  · rw [qutritMUB_two_eq_fourier, qutritMUB_three_eq_fourier]
    exact fourierMUB_unbiased (by decide) a b
  · rw [qutritMUB_three_eq_fourier, qutritMUB_zero_eq_fourier]
    exact fourierMUB_unbiased (by decide) a b
  · rw [qutritMUB_three_eq_fourier]; exact fourierMUB_std_unbiased 2 a b
  · rw [qutritMUB_three_eq_fourier, qutritMUB_two_eq_fourier]
    exact fourierMUB_unbiased (by decide) a b

/-- Unitary operators $V_\alpha = \sum_{l \in \mathbb{Z}_3} \omega^l
|\psi_l^{(\alpha)}\rangle\langle\psi_l^{(\alpha)}|$ constructed from the four qutrit MUBs. -/
noncomputable def qutritMUBUnitary (α : Fin 4) : Matrix (ZMod 3) (ZMod 3) ℂ :=
  ∑ l : ZMod 3,
    WeylHeisenberg.rootOfUnity l • Matrix.vecMulVec (qutritMUB α l) (star (qutritMUB α l))

/-- Definitional expansion of `qutritMUBUnitary`. -/
theorem qutritMUBUnitary_def (α : Fin 4) :
    qutritMUBUnitary α = ∑ l : ZMod 3,
      WeylHeisenberg.rootOfUnity l • Matrix.vecMulVec (qutritMUB α l) (star (qutritMUB α l)) :=
  rfl

/-- Entrywise evaluation of `qutritMUBUnitary`. -/
@[simp, grind =]
theorem qutritMUBUnitary_apply (α : Fin 4) (a b : ZMod 3) :
    qutritMUBUnitary α a b =
      ∑ l : ZMod 3, WeylHeisenberg.rootOfUnity l * (qutritMUB α l a * star (qutritMUB α l b)) := by
  simp [qutritMUBUnitary_def, Matrix.sum_apply, Matrix.vecMulVec_apply]

private lemma fourierMUBUnitary_entry (c a b : ZMod 3) :
    (∑ l : ZMod 3, WeylHeisenberg.rootOfUnity l * (fourierMUB c l a * star (fourierMUB c l b))) =
      if b = a + 1 then WeylHeisenberg.rootOfUnity (c * (a ^ 2 - b ^ 2)) else 0 := by
  have hterm : ∀ l : ZMod 3,
      WeylHeisenberg.rootOfUnity l * (fourierMUB c l a * star (fourierMUB c l b)) =
        (3 : ℂ)⁻¹ * WeylHeisenberg.rootOfUnity (c * (a ^ 2 - b ^ 2)) *
          WeylHeisenberg.rootOfUnity ((1 + a - b) * l) := fun l ↦ by
    simp only [fourierMUB, star_mul', WeylHeisenberg.rootOfUnity_star]
    calc _ = (((Real.sqrt 3 : ℝ)⁻¹ : ℂ) * star ((Real.sqrt 3 : ℝ)⁻¹ : ℂ)) *
          (WeylHeisenberg.rootOfUnity l * (WeylHeisenberg.rootOfUnity (l * a + c * a ^ 2) *
            WeylHeisenberg.rootOfUnity (-(l * b + c * b ^ 2)))) := by ring
      _ = (3 : ℂ)⁻¹ * (WeylHeisenberg.rootOfUnity (c * (a ^ 2 - b ^ 2)) *
            WeylHeisenberg.rootOfUnity ((1 + a - b) * l)) := by
          rw [inv_sqrt3_mul_star, ← WeylHeisenberg.rootOfUnity_add,
            ← WeylHeisenberg.rootOfUnity_add, ← WeylHeisenberg.rootOfUnity_add]
          congr 2; ring
      _ = _ := by ring
  simp_rw [hterm, ← Finset.mul_sum, sum_rootOfUnity_zmod3_mul]
  by_cases h : b = a + 1
  · subst h; have hz : 1 + a - (a + 1) = 0 := by ring
    rw [hz, ite_true_eq rfl, ite_true_eq rfl]; ring
  · have hnz : 1 + a - b ≠ 0 := fun h0 ↦ h (by linear_combination -h0); simp [h, hnz]

/-- Exact Weyl operator identification of the four MUB unitaries:
$V_0 = U_{0,1}$, $V_1 = U_{1,0}$, $V_2 = \omega^2 U_{1,1}$, and $V_3 = \omega U_{2,1}$, where
$\omega = e^{2\pi\mathrm{i}/3}$. -/
theorem qutritMUBUnitary_eq_weylOp :
    qutritMUBUnitary 0 = weylOp 3 (0, 1) ∧
    qutritMUBUnitary 1 = weylOp 3 (1, 0) ∧
    qutritMUBUnitary 2 =
      WeylHeisenberg.rootOfUnity (1 : ZMod 3) ^ 2 • weylOp 3 (1, 1) ∧
    qutritMUBUnitary 3 =
      WeylHeisenberg.rootOfUnity (1 : ZMod 3) • weylOp 3 (2, 1) := by
  have h3 : (3 : ZMod 3) = 0 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext a b; rw [qutritMUBUnitary_apply, qutritMUB_zero_eq_fourier, fourierMUBUnitary_entry,
      weylOp_apply]; split_ifs <;> simp
  · ext a b; rw [qutritMUBUnitary_apply, weylOp_apply]; simp only [qutritMUB, add_zero, one_mul]
    by_cases h : b = a
    · subst h; rw [ite_true_eq rfl, Finset.sum_eq_single b]
      · simp
      · intro l _ hl; simp [Ne.symm hl]
      · intro h0; exact (h0 (Finset.mem_univ _)).elim
    · rw [ite_false_eq h]; refine Finset.sum_eq_zero fun l _ ↦ ?_
      by_cases hla : a = l <;> [subst hla; skip] <;> simp_all
  · ext a b; rw [qutritMUBUnitary_apply, qutritMUB_two_eq_fourier, fourierMUBUnitary_entry,
      Matrix.smul_apply, weylOp_apply, smul_eq_mul, WeylHeisenberg.rootOfUnity_pow]
    split_ifs with h
    · rw [← WeylHeisenberg.rootOfUnity_add]; congr 1; subst h
      simp only [Nat.cast_ofNat, mul_one, one_mul]; linear_combination -(a + 1) * h3
    · simp
  · ext a b; rw [qutritMUBUnitary_apply, qutritMUB_three_eq_fourier, fourierMUBUnitary_entry,
      Matrix.smul_apply, weylOp_apply, smul_eq_mul]
    split_ifs with h
    · rw [← WeylHeisenberg.rootOfUnity_add]; congr 1; subst h; linear_combination -(2 * a + 1) * h3
    · simp

/-- Each MUB unitary `qutritMUBUnitary α` belongs to `Matrix.unitaryGroup (ZMod 3) ℂ`. -/
theorem qutritMUBUnitary_mem_unitaryGroup (α : Fin 4) :
    qutritMUBUnitary α ∈ Matrix.unitaryGroup (ZMod 3) ℂ := by
  have hphase (r : ZMod 3) (u : PhaseSpace 3) :
      WeylHeisenberg.rootOfUnity r • weylOp 3 u ∈ Matrix.unitaryGroup (ZMod 3) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, conjTranspose_smul,
      RCLike.star_def, ← RCLike.star_def, WeylHeisenberg.rootOfUnity_star, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, ← WeylHeisenberg.rootOfUnity_add, add_neg_cancel,
      WeylHeisenberg.rootOfUnity_zero, one_smul, weylOp_mul_conjTranspose_self]
  fin_cases α <;> dsimp
  · rw [qutritMUBUnitary_eq_weylOp.1]; exact weylOp_mem_unitaryGroup 3 (0, 1)
  · rw [qutritMUBUnitary_eq_weylOp.2.1]; exact weylOp_mem_unitaryGroup 3 (1, 0)
  · rw [qutritMUBUnitary_eq_weylOp.2.2.1, WeylHeisenberg.rootOfUnity_pow]; exact hphase _ (1, 1)
  · rw [qutritMUBUnitary_eq_weylOp.2.2.2]; exact hphase _ (2, 1)

/-- Channel summand $\mathbb{V}_\alpha(\rho) = \sum_{k=1}^2 V_\alpha^k \rho (V_\alpha^k)^\dagger$
in the qutrit generalized Pauli map. -/
noncomputable def qutritMUBSuperop (α : Fin 4) :
    Module.End ℂ (Matrix (ZMod 3) (ZMod 3) ℂ) where
  toFun ρ := ∑ k ∈ Finset.Icc (1 : ℕ) 2,
    (qutritMUBUnitary α ^ k) * ρ * (qutritMUBUnitary α ^ k)ᴴ
  map_add' _ _ := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Matrix.mul_add, Matrix.add_mul]
  map_smul' _ _ := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply, Finset.smul_sum]

/-- Definitional expansion of `qutritMUBSuperop`. -/
theorem qutritMUBSuperop_def (α : Fin 4) (ρ : Matrix (ZMod 3) (ZMod 3) ℂ) :
    qutritMUBSuperop α ρ = ∑ k ∈ Finset.Icc (1 : ℕ) 2,
      (qutritMUBUnitary α ^ k) * ρ * (qutritMUBUnitary α ^ k)ᴴ := rfl

/-- Expansion of `qutritMUBSuperop` as $V_\alpha \rho V_\alpha^\dagger + V_\alpha^2 \rho
(V_\alpha^2)^\dagger$. -/
theorem qutritMUBSuperop_apply (α : Fin 4) (ρ : Matrix (ZMod 3) (ZMod 3) ℂ) :
    qutritMUBSuperop α ρ =
      qutritMUBUnitary α * ρ * (qutritMUBUnitary α)ᴴ +
        (qutritMUBUnitary α ^ 2) * ρ * (qutritMUBUnitary α ^ 2)ᴴ := by
  rw [qutritMUBSuperop_def, show (Finset.Icc (1 : ℕ) 2) = {1, 2} by decide,
    Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), pow_one]

private lemma conj_smul_rootOfUnity (r : ZMod 3) (A ρ : Matrix (ZMod 3) (ZMod 3) ℂ) :
    (WeylHeisenberg.rootOfUnity r • A) * ρ * (WeylHeisenberg.rootOfUnity r • A)ᴴ =
      A * ρ * Aᴴ := by
  rw [conjTranspose_smul, RCLike.star_def, ← RCLike.star_def, WeylHeisenberg.rootOfUnity_star,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    ← WeylHeisenberg.rootOfUnity_add, neg_add_cancel, WeylHeisenberg.rootOfUnity_zero, one_smul]

/-- Explicit Weyl-operator expressions for the four superoperators $\mathbb{V}_\alpha$:
$\mathbb{V}_0(\rho) = U_{0,1}\rho U_{0,1}^\dagger + U_{0,2}\rho U_{0,2}^\dagger$,
$\mathbb{V}_1(\rho) = U_{1,0}\rho U_{1,0}^\dagger + U_{2,0}\rho U_{2,0}^\dagger$,
$\mathbb{V}_2(\rho) = U_{1,1}\rho U_{1,1}^\dagger + U_{2,2}\rho U_{2,2}^\dagger$, and
$\mathbb{V}_3(\rho) = U_{1,2}\rho U_{1,2}^\dagger + U_{2,1}\rho U_{2,1}^\dagger$. -/
theorem qutritMUBSuperop_eq_weylOp (ρ : Matrix (ZMod 3) (ZMod 3) ℂ) :
    qutritMUBSuperop 0 ρ =
      weylOp 3 (0, 1) * ρ * (weylOp 3 (0, 1))ᴴ +
        weylOp 3 (0, 2) * ρ * (weylOp 3 (0, 2))ᴴ ∧
    qutritMUBSuperop 1 ρ =
      weylOp 3 (1, 0) * ρ * (weylOp 3 (1, 0))ᴴ +
        weylOp 3 (2, 0) * ρ * (weylOp 3 (2, 0))ᴴ ∧
    qutritMUBSuperop 2 ρ =
      weylOp 3 (1, 1) * ρ * (weylOp 3 (1, 1))ᴴ +
        weylOp 3 (2, 2) * ρ * (weylOp 3 (2, 2))ᴴ ∧
    qutritMUBSuperop 3 ρ =
      weylOp 3 (1, 2) * ρ * (weylOp 3 (1, 2))ᴴ +
        weylOp 3 (2, 1) * ρ * (weylOp 3 (2, 1))ᴴ := by
  have hsq (u : PhaseSpace 3) : weylOp 3 u ^ 2 =
      WeylHeisenberg.rootOfUnity (u.2 * u.1) • weylOp 3 (u + u) := by rw [sq, weylOp_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [qutritMUBSuperop_apply, qutritMUBUnitary_eq_weylOp.1, hsq (0, 1),
      show ((0, 1) : PhaseSpace 3) + (0, 1) = (0, 2) by decide, conj_smul_rootOfUnity]
  · rw [qutritMUBSuperop_apply, qutritMUBUnitary_eq_weylOp.2.1, hsq (1, 0),
      show ((1, 0) : PhaseSpace 3) + (1, 0) = (2, 0) by decide, conj_smul_rootOfUnity]
  · rw [qutritMUBSuperop_apply, qutritMUBUnitary_eq_weylOp.2.2.1, WeylHeisenberg.rootOfUnity_pow,
      conj_smul_rootOfUnity, smul_pow, WeylHeisenberg.rootOfUnity_pow, hsq (1, 1), smul_smul,
      ← WeylHeisenberg.rootOfUnity_add, show ((1, 1) : PhaseSpace 3) + (1, 1) = (2, 2) by decide,
      conj_smul_rootOfUnity]
  · rw [qutritMUBSuperop_apply, qutritMUBUnitary_eq_weylOp.2.2.2, conj_smul_rootOfUnity,
      smul_pow, WeylHeisenberg.rootOfUnity_pow, hsq (2, 1), smul_smul,
      ← WeylHeisenberg.rootOfUnity_add, show ((2, 1) : PhaseSpace 3) + (2, 1) = (1, 2) by decide,
      conj_smul_rootOfUnity, add_comm]

/-- Qutrit generalized Pauli map $\mathcal{E}_{\mathrm{GP}}(\rho) =
q_0 \rho + \frac{1}{2}\sum_{\alpha=1}^4 q_\alpha \mathbb{V}_\alpha(\rho)$ parameterized by
`q : Fin 5 → ℝ`. -/
noncomputable def qutritGenPauliMap (q : Fin 5 → ℝ) :
    Module.End ℂ (Matrix (ZMod 3) (ZMod 3) ℂ) :=
  (q 0 : ℂ) • LinearMap.id +
    (1 / 2 : ℂ) • ∑ α : Fin 4, (q α.succ : ℂ) • qutritMUBSuperop α

/-- Definitional expansion of `qutritGenPauliMap`. -/
theorem qutritGenPauliMap_def (q : Fin 5 → ℝ) :
    qutritGenPauliMap q =
      (q 0 : ℂ) • LinearMap.id +
        (1 / 2 : ℂ) • ∑ α : Fin 4, (q α.succ : ℂ) • qutritMUBSuperop α := rfl

/-- Explicit Weyl-operator expansion of `qutritGenPauliMap q` on a density matrix `ρ`. -/
theorem qutritGenPauliMap_apply (q : Fin 5 → ℝ) (ρ : Matrix (ZMod 3) (ZMod 3) ℂ) :
    qutritGenPauliMap q ρ =
      (q 0 : ℂ) • ρ + (1 / 2 : ℂ) •
          ((q 1 : ℂ) • (weylOp 3 (0, 1) * ρ * (weylOp 3 (0, 1))ᴴ +
              weylOp 3 (0, 2) * ρ * (weylOp 3 (0, 2))ᴴ) +
            (q 2 : ℂ) • (weylOp 3 (1, 0) * ρ * (weylOp 3 (1, 0))ᴴ +
              weylOp 3 (2, 0) * ρ * (weylOp 3 (2, 0))ᴴ) +
            (q 3 : ℂ) • (weylOp 3 (1, 1) * ρ * (weylOp 3 (1, 1))ᴴ +
              weylOp 3 (2, 2) * ρ * (weylOp 3 (2, 2))ᴴ) +
            (q 4 : ℂ) • (weylOp 3 (1, 2) * ρ * (weylOp 3 (1, 2))ᴴ +
              weylOp 3 (2, 1) * ρ * (weylOp 3 (2, 1))ᴴ)) := by
  have h := qutritMUBSuperop_eq_weylOp ρ
  simp only [qutritGenPauliMap_def, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    Fin.sum_univ_four, h.1, h.2.1, h.2.2.1, h.2.2.2]; rfl

/-- Equivalent Weyl-map probability weights on `PhaseSpace 3` corresponding to a qutrit
generalized Pauli parameter vector `q : Fin 5 → ℝ`. -/
noncomputable def qutritGenPauliWeights (q : Fin 5 → ℝ) (u : PhaseSpace 3) : ℝ :=
  if u = 0 then q 0 else if u.1 = 0 then q 1 / 2 else if u.2 = 0 then q 2 / 2
  else if u.1 = u.2 then q 3 / 2 else q 4 / 2

/-- Definitional expansion of `qutritGenPauliWeights`. -/
theorem qutritGenPauliWeights_def (q : Fin 5 → ℝ) (u : PhaseSpace 3) :
    qutritGenPauliWeights q u =
      if u = 0 then q 0 else if u.1 = 0 then q 1 / 2 else if u.2 = 0 then q 2 / 2
      else if u.1 = u.2 then q 3 / 2 else q 4 / 2 := rfl

private lemma qutritGenPauliWeights_eval (q : Fin 5 → ℝ) :
    qutritGenPauliWeights q (0, 0) = q 0 ∧ qutritGenPauliWeights q (0, 1) = q 1 / 2 ∧
    qutritGenPauliWeights q (0, 2) = q 1 / 2 ∧ qutritGenPauliWeights q (1, 0) = q 2 / 2 ∧
    qutritGenPauliWeights q (2, 0) = q 2 / 2 ∧ qutritGenPauliWeights q (1, 1) = q 3 / 2 ∧
    qutritGenPauliWeights q (2, 2) = q 3 / 2 ∧ qutritGenPauliWeights q (2, 1) = q 4 / 2 ∧
    qutritGenPauliWeights q (1, 2) = q 4 / 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [qutritGenPauliWeights_def]
  · exact ite_true_eq (rfl : ((0 : ZMod 3), (0 : ZMod 3)) = (0 : PhaseSpace 3))
  all_goals repeat (first | rw [ite_false_eq (by decide)] | rw [ite_true_eq rfl])

/-- Evaluation of `qutritGenPauliWeights` at `(0, 0)`. -/
@[simp] theorem qutritGenPauliWeights_00 (q : Fin 5 → ℝ) :
    qutritGenPauliWeights q (0, 0) = q 0 := (qutritGenPauliWeights_eval q).1

/-- Evaluation of `qutritGenPauliWeights` at `(0, 1)`. -/
@[simp] theorem qutritGenPauliWeights_01 (q : Fin 5 → ℝ) :
    qutritGenPauliWeights q (0, 1) = q 1 / 2 := (qutritGenPauliWeights_eval q).2.1

/-- Evaluation of `qutritGenPauliWeights` at `(0, 2)`. -/
@[simp] theorem qutritGenPauliWeights_02 (q : Fin 5 → ℝ) :
    qutritGenPauliWeights q (0, 2) = q 1 / 2 := (qutritGenPauliWeights_eval q).2.2.1

/-- Evaluation of `qutritGenPauliWeights` at `(1, 0)`. -/
@[simp] theorem qutritGenPauliWeights_10 (q : Fin 5 → ℝ) :
    qutritGenPauliWeights q (1, 0) = q 2 / 2 := (qutritGenPauliWeights_eval q).2.2.2.1

/-- Evaluation of `qutritGenPauliWeights` at `(2, 0)`. -/
@[simp] theorem qutritGenPauliWeights_20 (q : Fin 5 → ℝ) :
    qutritGenPauliWeights q (2, 0) = q 2 / 2 := (qutritGenPauliWeights_eval q).2.2.2.2.1

/-- Evaluation of `qutritGenPauliWeights` at `(1, 1)`. -/
@[simp] theorem qutritGenPauliWeights_11 (q : Fin 5 → ℝ) :
    qutritGenPauliWeights q (1, 1) = q 3 / 2 := (qutritGenPauliWeights_eval q).2.2.2.2.2.1

/-- Evaluation of `qutritGenPauliWeights` at `(2, 2)`. -/
@[simp] theorem qutritGenPauliWeights_22 (q : Fin 5 → ℝ) :
    qutritGenPauliWeights q (2, 2) = q 3 / 2 := (qutritGenPauliWeights_eval q).2.2.2.2.2.2.1

/-- Evaluation of `qutritGenPauliWeights` at `(2, 1)`. -/
@[simp] theorem qutritGenPauliWeights_21 (q : Fin 5 → ℝ) :
    qutritGenPauliWeights q (2, 1) = q 4 / 2 := (qutritGenPauliWeights_eval q).2.2.2.2.2.2.2.1

/-- Evaluation of `qutritGenPauliWeights` at `(1, 2)`. -/
@[simp] theorem qutritGenPauliWeights_12 (q : Fin 5 → ℝ) :
    qutritGenPauliWeights q (1, 2) = q 4 / 2 := (qutritGenPauliWeights_eval q).2.2.2.2.2.2.2.2

private lemma sum_zmod3 {M : Type*} [AddCommMonoid M] (f : ZMod 3 → M) :
    ∑ x : ZMod 3, f x = f 0 + f 1 + f 2 := by
  have hu : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    add_assoc]

/-- Exact realization of the qutrit generalized Pauli map as a Weyl map:
`qutritGenPauliMap q = weylMap 3 (qutritGenPauliWeights q)`. -/
theorem qutritGenPauliMap_eq_weylMap (q : Fin 5 → ℝ) :
    qutritGenPauliMap q = weylMap 3 (qutritGenPauliWeights q) := by
  ext ρ i j; rw [qutritGenPauliMap_apply, weylMap_apply, Fintype.sum_prod_type]
  have h0 : weylOp 3 (0, 0) * ρ * (weylOp 3 (0, 0))ᴴ = ρ := by
    change weylOp 3 0 * ρ * (weylOp 3 0)ᴴ = ρ
    rw [weylOp_zero, Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mul]
  simp only [sum_zmod3, qutritGenPauliWeights_00, qutritGenPauliWeights_01,
    qutritGenPauliWeights_02, qutritGenPauliWeights_10, qutritGenPauliWeights_20,
    qutritGenPauliWeights_11, qutritGenPauliWeights_22, qutritGenPauliWeights_21,
    qutritGenPauliWeights_12, h0, Complex.ofReal_div, Complex.ofReal_ofNat,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- Necessary and sufficient characterization of when a Weyl map `weylMap 3 p` equals
`qutritGenPauliMap q`. -/
theorem qutritGenPauliMap_eq_weylMap_iff (q : Fin 5 → ℝ) (p : PhaseSpace 3 → ℝ) :
    qutritGenPauliMap q = weylMap 3 p ↔
      p (0, 0) = q 0 ∧ p (0, 1) = q 1 / 2 ∧ p (0, 2) = q 1 / 2 ∧
      p (1, 0) = q 2 / 2 ∧ p (2, 0) = q 2 / 2 ∧
      p (1, 1) = q 3 / 2 ∧ p (2, 2) = q 3 / 2 ∧
      p (2, 1) = q 4 / 2 ∧ p (1, 2) = q 4 / 2 := by
  rw [qutritGenPauliMap_eq_weylMap, weylMap_eq_iff]
  refine ⟨fun h ↦ by subst h; simp, fun h ↦ ?_⟩
  ext u; rcases phaseSpace3_eq_cases u with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp_all

/-- Complete positivity and trace preservation of `qutritGenPauliMap q` when `q` is a
probability distribution on `Fin 5`. -/
theorem qutritGenPauliMap_isCPTP {q : Fin 5 → ℝ} (hq0 : ∀ i : Fin 5, 0 ≤ q i)
    (hq1 : ∑ i : Fin 5, q i = 1) :
    Matrix.IsCPTP (qutritGenPauliMap q) := by
  rw [qutritGenPauliMap_eq_weylMap]; refine weylMap_isCPTP 3 (fun u ↦ ?_) ?_
  · rcases phaseSpace3_eq_cases u with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [div_nonneg, hq0]
  · rw [Fintype.sum_prod_type]
    simp only [sum_zmod3, qutritGenPauliWeights_00, qutritGenPauliWeights_01,
      qutritGenPauliWeights_02, qutritGenPauliWeights_10, qutritGenPauliWeights_20,
      qutritGenPauliWeights_11, qutritGenPauliWeights_22, qutritGenPauliWeights_21,
      qutritGenPauliWeights_12]
    rw [Fin.sum_univ_five] at hq1; linarith

/-- Two-way generalized Pauli mixture with $q_0(t) = 1 - p(t)$, $q_1(t) = x_1 p(t)$,
$q_2(t) = x_2 p(t)$, $q_3(t) = q_4(t) = 0$, $p(t) = \frac{2}{3}(1 - e^{-ct})$, $x_1, x_2 > 0$,
$x_1 + x_2 = 1$, and $c > 0$: the map equals the convex mixture of the $G_1$ and $G_2$ isotropic
Weyl semigroups, is CPTP for all $t \ge 0$, is eternally non-Markovian, and has strictly
negative decay rates $\gamma_\alpha(t) < 0$ for all $t > 0$ on precisely the four channels
$(1, 1), (2, 2), (1, 2), (2, 1)$. -/
theorem qutritGenPauli_two_way_four_negative_rates {x₁ x₂ c : ℝ}
    (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) (hxsum : x₁ + x₂ = 1) (hc : 0 < c) :
    let p : ℝ → ℝ := fun t ↦ (2 / 3 : ℝ) * (1 - Real.exp (-c * t))
    let q : ℝ → Fin 5 → ℝ := fun t ↦ ![1 - p t, x₁ * p t, x₂ * p t, 0, 0]
    let w : ℝ → PhaseSpace 3 → ℝ := fun t ↦ qutritGenPauliWeights (q t)
    (∀ t : ℝ, qutritGenPauliMap (q t) = weylMap 3 (w t)) ∧
    (∀ t : ℝ, 0 ≤ t → Matrix.IsCPTP (qutritGenPauliMap (q t))) ∧
    (∀ t : ℝ, 0 < t → ∀ α : PhaseSpace 3, α ≠ 0 →
      (decayRate 3 (w t) (fun u ↦ deriv (fun s ↦ w s u) t) α < 0 ↔
        α = (1, 1) ∨ α = (2, 2) ∨ α = (1, 2) ∨ α = (2, 1))) ∧
    IsWeylEternallyNonMarkovian 3 w := by
  intro p q w
  let G₂ : Fin 2 → AddSubgroup (PhaseSpace 3) := ![qutritSubgroup 0, qutritSubgroup 1]
  let x₂_vec : Fin 2 → ℝ := ![x₁, x₂]
  have hG₂_card : ∀ k : Fin 2, Nat.card (G₂ k) = 3 := by
    intro k; fin_cases k <;> [exact qutritSubgroup_card 0; exact qutritSubgroup_card 1]
  have hG₂_inj : Function.Injective G₂ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> dsimp [G₂] at hij <;>
      first | rfl | exact absurd (qutritSubgroup_injective hij) (by decide)
  have hx₂_pos : ∀ k : Fin 2, 0 < x₂_vec k := fun k ↦ by fin_cases k <;> simp [x₂_vec, hx₁, hx₂]
  have hx₂_le : ∀ k : Fin 2, 0 ≤ x₂_vec k := fun k ↦ (hx₂_pos k).le
  have hx₂_sum : ∑ k : Fin 2, x₂_vec k = 1 := by
    rw [Fin.sum_univ_two]; simpa [x₂_vec] using hxsum
  have hp_iso (t : ℝ) : p t = isoSemigroupParam 3 c t := by
    rw [isoSemigroupParam_def]; dsimp [p]; norm_num
  have hw_eq : w = mixWeights 3 3 2 G₂ x₂_vec c := by
    ext t u; dsimp [w, q]; rw [Fin.sum_univ_two, ← hp_iso t]; dsimp [G₂, x₂_vec]
    have hnot0 (v : PhaseSpace 3) (hv : v.1 ≠ 0) :
        isoWeights 3 (qutritSubgroup 0) (p t) v = 0 :=
      isoWeights_of_not_mem _ fun hm ↦ hv ((mem_qutritSubgroup_zero v).mp hm)
    have hnot1 (v : PhaseSpace 3) (hv : v.2 ≠ 0) :
        isoWeights 3 (qutritSubgroup 1) (p t) v = 0 :=
      isoWeights_of_not_mem _ fun hm ↦ hv ((mem_qutritSubgroup_one v).mp hm)
    rcases phaseSpace3_eq_cases u with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change qutritGenPauliWeights ![1 - p t, x₁ * p t, x₂ * p t, 0, 0] (0, 0) =
        x₁ * isoWeights 3 (qutritSubgroup 0) (p t) 0 +
          x₂ * isoWeights 3 (qutritSubgroup 1) (p t) 0
      rw [qutritGenPauliWeights_00, isoWeights_zero, isoWeights_zero]
      change 1 - p t = x₁ * (1 - p t) + x₂ * (1 - p t); linear_combination -(1 - p t) * hxsum
    · rw [qutritGenPauliWeights_01, isoWeights_of_mem_ne_zero _ (by simp) (by decide),
        hnot1 (0, 1) (by decide), qutritSubgroup_card 0]; norm_num; ring
    · rw [qutritGenPauliWeights_02, isoWeights_of_mem_ne_zero _ (by simp) (by decide),
        hnot1 (0, 2) (by decide), qutritSubgroup_card 0]; norm_num; ring
    · rw [qutritGenPauliWeights_10, hnot0 (1, 0) (by decide),
        isoWeights_of_mem_ne_zero _ (by simp) (by decide), qutritSubgroup_card 1]; norm_num; ring
    all_goals first
      | (rw [qutritGenPauliWeights_20, hnot0 (2, 0) (by decide),
          isoWeights_of_mem_ne_zero _ (by simp) (by decide), qutritSubgroup_card 1]; norm_num; ring)
      | (rw [hnot0 _ (by decide), hnot1 _ (by decide)]; simp)
  have henm := qutrit_two_way_ENM G₂ hG₂_inj hG₂_card hx₂_pos hx₂_sum hc
  refine ⟨fun t ↦ qutritGenPauliMap_eq_weylMap (q t), fun t ht ↦ ?_, fun t ht α hα ↦ ?_, ?_⟩
  · rw [qutritGenPauliMap_eq_weylMap, show qutritGenPauliWeights (q t) = w t from rfl, hw_eq]
    exact mixWeylMap_isCPTP 3 3 2 G₂ (fun k ↦ by rw [hG₂_card k]; decide) hx₂_le hx₂_sum hc.le ht
  · have hderiv : (fun u ↦ deriv (fun s ↦ mixWeights 3 3 2 G₂ x₂_vec c s u) t) =
        mixWeightsDeriv 3 3 2 G₂ x₂_vec c t :=
      funext fun u ↦ (hasDerivAt_mixWeights 3 3 2 G₂ x₂_vec c t u).deriv
    rw [hw_eq, hderiv]
    have hdual_empty : (dualOverlapSet 3 2 G₂).erase 0 = ∅ :=
      qutrit_dualOverlapSet_erase_zero_eq_empty G₂ hG₂_inj hG₂_card
    have hrate_pos_of_cov (k : Fin 2) (huniq : ∀ j : Fin 2, α ∈ G₂ j ↔ j = k) :
        0 < decayRate 3 (mixWeights 3 3 2 G₂ x₂_vec c t)
          (mixWeightsDeriv 3 3 2 G₂ x₂_vec c t) α := by
      rw [decayRate_mixWeights_unique_covered 3 3 2 G₂ hx₂_le hx₂_sum (by decide) hG₂_card
        c t hα k huniq, hdual_empty, Finset.sum_empty, sub_zero,
        qutrit_card_sympDual (hG₂_card k)]
      have hother_lt : ∀ j : Fin 2, j ≠ k → rateAuxFunc c t (x₂_vec j) < c := fun j hjk ↦ by
        have hx_lt1 : x₂_vec j < 1 := by
          have hk_pos : 0 < x₂_vec k := hx₂_pos k
          have hadd : x₂_vec j + x₂_vec k = 1 := by
            fin_cases j <;> fin_cases k <;> simp at hjk ⊢ <;> simp [x₂_vec, hxsum, add_comm]
          linarith
        rw [rateAuxFunc_def, div_lt_iff₀ (by nlinarith [hx₂_pos j, Real.exp_pos (-c * t)])]
        linarith [mul_pos (mul_pos hc (sub_pos.mpr hx_lt1)) (Real.exp_pos (-c * t))]
      fin_cases k <;> dsimp <;> norm_num
      · have hk0 : 0 ≤ rateAuxFunc c t (x₂_vec 0) :=
          rateAuxFunc_nonneg hc.le t (hx₂_le 0) (by simp [x₂_vec]; linarith)
        linarith [hother_lt 1 (by decide)]
      · have hk1 : 0 ≤ rateAuxFunc c t (x₂_vec 1) :=
          rateAuxFunc_nonneg hc.le t (hx₂_le 1) (by simp [x₂_vec]; linarith)
        linarith [hother_lt 0 (by decide)]
    have hG₂0 (v : PhaseSpace 3) (h0 : v.1 = 0) (h1 : v.2 ≠ 0) : ∀ j : Fin 2, v ∈ G₂ j ↔ j = 0 := by
      intro j; fin_cases j <;> dsimp [G₂]
      · exact ⟨fun _ ↦ rfl, fun _ ↦ (mem_qutritSubgroup_zero v).mpr h0⟩
      · exact ⟨fun hm ↦ (h1 ((mem_qutritSubgroup_one v).mp hm)).elim, fun h ↦ absurd h (by decide)⟩
    have hG₂1 (v : PhaseSpace 3) (h0 : v.1 ≠ 0) (h1 : v.2 = 0) : ∀ j : Fin 2, v ∈ G₂ j ↔ j = 1 := by
      intro j; fin_cases j <;> dsimp [G₂]
      · exact ⟨fun hm ↦ (h0 ((mem_qutritSubgroup_zero v).mp hm)).elim, fun h ↦ absurd h (by decide)⟩
      · exact ⟨fun _ ↦ rfl, fun _ ↦ (mem_qutritSubgroup_one v).mpr h1⟩
    have hnotG₂ (v : PhaseSpace 3) (h0 : v.1 ≠ 0) (h1 : v.2 ≠ 0) : ∀ j : Fin 2, v ∉ G₂ j := by
      intro j hm; fin_cases j <;> dsimp [G₂] at hm
      · exact h0 ((mem_qutritSubgroup_zero v).mp hm)
      · exact h1 ((mem_qutritSubgroup_one v).mp hm)
    have hcov_iff (k : Fin 2) (huniq : ∀ j : Fin 2, α ∈ G₂ j ↔ j = k)
        (hne : ¬(α = (1, 1) ∨ α = (2, 2) ∨ α = (1, 2) ∨ α = (2, 1))) :
        decayRate 3 (mixWeights 3 3 2 G₂ x₂_vec c t)
          (mixWeightsDeriv 3 3 2 G₂ x₂_vec c t) α < 0 ↔
          α = (1, 1) ∨ α = (2, 2) ∨ α = (1, 2) ∨ α = (2, 1) :=
      ⟨fun hlt ↦ (lt_asymm (hrate_pos_of_cov k huniq) hlt).elim, fun h ↦ (hne h).elim⟩
    rcases phaseSpace3_eq_cases α with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hα rfl).elim
    · exact hcov_iff 0 (hG₂0 _ rfl (by decide)) (by decide)
    · exact hcov_iff 0 (hG₂0 _ rfl (by decide)) (by decide)
    · exact hcov_iff 1 (hG₂1 _ (by decide) rfl) (by decide)
    · exact ⟨fun _ ↦ Or.inl rfl,
        fun _ ↦ (henm.2.1 _ (by decide) (hnotG₂ _ (by decide) (by decide)) t ht).2⟩
    · exact ⟨fun _ ↦ Or.inr (Or.inr (Or.inl rfl)),
        fun _ ↦ (henm.2.1 _ (by decide) (hnotG₂ _ (by decide) (by decide)) t ht).2⟩
    · exact hcov_iff 1 (hG₂1 _ (by decide) rfl) (by decide)
    · exact ⟨fun _ ↦ Or.inr (Or.inr (Or.inr rfl)),
        fun _ ↦ (henm.2.1 _ (by decide) (hnotG₂ _ (by decide) (by decide)) t ht).2⟩
    · exact ⟨fun _ ↦ Or.inr (Or.inl rfl),
        fun _ ↦ (henm.2.1 _ (by decide) (hnotG₂ _ (by decide) (by decide)) t ht).2⟩
  · rw [hw_eq]; exact henm.2.2

end QutritMUBAndGenPauli

end Papers.arxiv_2605_23852

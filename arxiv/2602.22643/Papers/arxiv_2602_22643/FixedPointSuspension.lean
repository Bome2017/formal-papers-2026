module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lei Jin, Yixiao Qiao, "Topological entropy,
   mean dimension, and weakly equivalent flows", arXiv:2602.22643 (v1),
   https://arxiv.org/abs/2602.22643. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_22643.FixedPointSubshift
public import Papers.arxiv_2602_22643.TimeReparameterization
public import PaperLib.Dynamics.OrbitEquivalence.FlowEquivalence
public import Mathlib.Topology.Compactification.OnePoint.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Punctured Special Flows, One-Point Compactifications, and Weak Equivalence

This module formalizes Section 6.1c ("The flows and weak equivalence") and the cylinder
neighborhood infrastructure for $(B, \sigma)$ from Lei Jin and Yixiao Qiao, *Topological entropy,
mean dimension, and weakly equivalent flows* (`arXiv:2602.22643v1`), under standard Lean axioms:

- `PuncturedBase` ($A_\star = B \setminus \{\{-1\}^\mathbb{Z}\}$), `puncturedShift`, and clopen
  cylinders `cylQ n` ($Q_n = \{q \in B : q_i = -1 \text{ for } i \in [-n+1, n-1]\}$ for
  $n \ge 1$, $Q_0 = B$) with `iInter_cylQ_eq`;
- `roofCocycle γ`, `roofSetoid γ`, `PuncturedSuspension γ` ($A_\star^\gamma$), openness of `roofMk`,
  `existsUnique_rep_roof`, and the continuous special flow `puncturedFlow γ`;
- `roofToUnitTime`, `unitToRoofTime`, and `puncturedSuspensionEquivUnit : PuncturedSuspension γ ≃ₜ
  puncturedShift.SuspensionSpace` for continuous $\gamma$ bounded below by $c > 0$;
- `CompactifiedSuspension γ` ($A^\gamma$), second countability, metrizability,
  `exists_cylQ_mapsTo_nhds_infty`, `compactifiedFlow γ`, and pairwise weak equivalence across all
  continuous positively lower-bounded roofs (`areWeaklyEquivalent_compactifiedFlow`).

## Source correspondence

Corresponds to Section 6.1 ("The flows and weak equivalence") and the cylinder neighborhoods $Q_n$
of Section 6.3 of `arXiv:2602.22643v1`.

-/

public section

open Filter Function Set Topology
open scoped BigOperators OnePoint

namespace Papers.arxiv_2602_22643

/-! ### 1. Punctured Base $A_\star$, Shift Homeomorphism, and Cylinders $Q_n$ -/

section PuncturedBaseAndCylinders

/-- The punctured base space $A_\star = B \setminus \{\{-1\}^\mathbb{Z}\}$. -/
abbrev PuncturedBase : Type := {q : BaseSubshift // q ≠ baseAllNegOne}

/-- `PuncturedBase` is locally compact as an open subset of `BaseSubshift`. -/
instance instLocallyCompactSpacePuncturedBase : LocallyCompactSpace PuncturedBase :=
  isOpen_compl_singleton.locallyCompactSpace

/-- `PuncturedBase` is second-countable as a subspace of the compact metrizable `BaseSubshift`. -/
instance instSecondCountableTopologyPuncturedBase : SecondCountableTopology PuncturedBase :=
  have : SecondCountableTopology BaseSubshift :=
    IsEmbedding.subtypeVal.secondCountableTopology
  IsEmbedding.subtypeVal.secondCountableTopology

/-- `PuncturedBase` is nonempty. -/
instance instNonemptyPuncturedBase : Nonempty PuncturedBase :=
  let ⟨q, hq, _⟩ := exists_baseSubshift_tail_negOne
  ⟨⟨q, hq⟩⟩

/-- Restriction of `baseShift` to the punctured base $A_\star$. -/
def puncturedShift : PuncturedBase ≃ₜ PuncturedBase where
  toFun x := ⟨baseShift x.1, fun h ↦ x.2 (baseShift.injective
    (h.trans (baseShift_eq_self_iff.mpr rfl).symm))⟩
  invFun x := ⟨baseShift.symm x.1, fun h ↦ x.2 (by
    have h1 := congrArg baseShift h
    rw [baseShift.apply_symm_apply, baseShift_eq_self_iff.mpr rfl] at h1
    exact h1)⟩
  left_inv x := Subtype.ext (baseShift.left_inv x.1)
  right_inv x := Subtype.ext (baseShift.right_inv x.1)
  continuous_toFun := (baseShift.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (baseShift.symm.continuous.comp continuous_subtype_val).subtype_mk _

/-- Coordinate evaluation of `puncturedShift` on `BaseSubshift`. -/
@[simp, grind =]
theorem puncturedShift_apply (x : PuncturedBase) : (puncturedShift x).1 = baseShift x.1 := by rfl

/-- Coordinate evaluation of `puncturedShift.symm` on `BaseSubshift`. -/
@[simp, grind =]
theorem puncturedShift_symm_apply (x : PuncturedBase) :
    (puncturedShift.symm x).1 = baseShift.symm x.1 := by rfl

/-- Action of integer powers `(puncturedShift ^ k) x` in `BaseSubshift`. -/
@[simp]
theorem puncturedShift_zpow_apply (k : ℤ) (x : PuncturedBase) :
    ((puncturedShift ^ k) x).1 = (baseShift ^ k) x.1 := by
  induction k using Int.induction_on generalizing x with
  | zero => simp
  | succ n ih =>
    rw [add_comm (n : ℤ) 1, zpow_add, zpow_one, Homeomorph.mul_apply, puncturedShift_apply, ih,
      zpow_add, zpow_one, Homeomorph.mul_apply]
  | pred n ih =>
    rw [sub_eq_add_neg, add_comm (-(n : ℤ)) (-1), zpow_add, zpow_neg_one, Homeomorph.mul_apply,
      show puncturedShift⁻¹ = puncturedShift.symm from rfl, puncturedShift_symm_apply, ih,
      zpow_add, zpow_neg_one, Homeomorph.mul_apply]
    rfl

/-- Clopen cylinder neighborhoods $Q_n = \{q \in B : q_i = -1 \text{ for }
i \in [-n+1, n-1]\}$ for $n \ge 1$ (with $Q_0 = B$). -/
def cylQ (n : ℕ) : Set BaseSubshift :=
  {q : BaseSubshift |
    ∀ i : ℤ, -((n : ℤ) - 1) ≤ i → i ≤ (n : ℤ) - 1 → (q : FullShiftSpace) i = negOneLetter}

/-- Definitional formula for `cylQ`. -/
theorem cylQ_def (n : ℕ) :
    cylQ n = {q : BaseSubshift |
      ∀ i : ℤ, -((n : ℤ) - 1) ≤ i → i ≤ (n : ℤ) - 1 → (q : FullShiftSpace) i = negOneLetter} := by
  rfl

/-- Membership characterization for `cylQ`. -/
@[simp, grind =]
theorem mem_cylQ_iff {n : ℕ} {q : BaseSubshift} :
    q ∈ cylQ n ↔
      ∀ i : ℤ, -((n : ℤ) - 1) ≤ i → i ≤ (n : ℤ) - 1 → (q : FullShiftSpace) i = negOneLetter :=
  Iff.rfl

/-- `cylQ 0` equals `Set.univ`. -/
@[simp, grind =]
theorem cylQ_zero : cylQ 0 = Set.univ := by
  ext q; simp only [mem_cylQ_iff, CharP.cast_eq_zero, zero_sub, neg_neg, mem_univ, iff_true]
  intro i hi1 hi2; omega

/-- The cylinders `cylQ n` are nested antitonically ($m \le n \implies Q_n \subseteq Q_m$). -/
theorem cylQ_anti : Antitone cylQ := fun m _ hmn _ hq i hi1 hi2 ↦ by
  rcases Nat.eq_zero_or_pos m with rfl | _
  · omega
  · exact hq i (by omega) (by omega)

/-- The fixed point `baseAllNegOne` lies in every cylinder `cylQ n`. -/
theorem baseAllNegOne_mem_cylQ (n : ℕ) : baseAllNegOne ∈ cylQ n := fun i _ _ ↦
  coe_baseAllNegOne_apply i

private lemma cylQ_eq_biInter (n : ℕ) :
    cylQ n = ⋂ i ∈ Finset.Icc (-((n : ℤ) - 1)) ((n : ℤ) - 1),
      (fun q : BaseSubshift ↦ (q : FullShiftSpace) i) ⁻¹' {negOneLetter} := by
  ext q; simp [Finset.mem_Icc]

/-- Each cylinder `cylQ n` is open in `BaseSubshift`. -/
theorem isOpen_cylQ (n : ℕ) : IsOpen (cylQ n) := by
  rw [cylQ_eq_biInter]
  exact isOpen_biInter_finset fun i _ ↦ isOpen_singleton_negOneLetter.preimage
    ((continuous_apply i).comp continuous_subtype_val)

/-- Each cylinder `cylQ n` is closed in `BaseSubshift`. -/
theorem isClosed_cylQ (n : ℕ) : IsClosed (cylQ n) := by
  rw [cylQ_eq_biInter]
  exact isClosed_biInter fun i _ ↦ isClosed_singleton.preimage
    ((continuous_apply i).comp continuous_subtype_val)

/-- Each cylinder `cylQ n` is a neighborhood of `baseAllNegOne` in `BaseSubshift`. -/
theorem cylQ_mem_nhds_baseAllNegOne (n : ℕ) : cylQ n ∈ 𝓝 baseAllNegOne :=
  (isOpen_cylQ n).mem_nhds (baseAllNegOne_mem_cylQ n)

/-- The complement `(cylQ n)ᶜ` is compact in `BaseSubshift`. -/
theorem isCompact_compl_cylQ (n : ℕ) : IsCompact (cylQ n)ᶜ :=
  (isOpen_cylQ n).isClosed_compl.isCompact

/-- The subset `{x : PuncturedBase | x.1 ∉ cylQ m}` is open in `PuncturedBase`. -/
theorem isOpen_notMem_cylQ_punctured (m : ℕ) :
    IsOpen {x : PuncturedBase | x.1 ∉ cylQ m} :=
  (isClosed_cylQ m).isOpen_compl.preimage continuous_subtype_val

/-- The subset `{x : PuncturedBase | x.1 ∉ cylQ m}` is closed in `PuncturedBase`. -/
theorem isClosed_notMem_cylQ_punctured (m : ℕ) :
    IsClosed {x : PuncturedBase | x.1 ∉ cylQ m} :=
  (isOpen_cylQ m).isClosed_compl.preimage continuous_subtype_val

/-- The subset `{x : PuncturedBase | x.1 ∉ cylQ m}` is compact in `PuncturedBase`. -/
theorem isCompact_notMem_cylQ_punctured (m : ℕ) :
    IsCompact {x : PuncturedBase | x.1 ∉ cylQ m} := by
  rw [IsEmbedding.subtypeVal.isCompact_iff]
  have himg : Subtype.val '' {x : PuncturedBase | x.1 ∉ cylQ m} = (cylQ m)ᶜ := by
    ext q; constructor
    · rintro ⟨⟨y, _⟩, hyQ, rfl⟩; exact hyQ
    · intro hq; exact ⟨⟨q, fun heq ↦ hq (heq ▸ baseAllNegOne_mem_cylQ m)⟩, hq, rfl⟩
  rw [himg]; exact isCompact_compl_cylQ m

/-- Forward shift maps `cylQ (n + 1)` into `cylQ n`. -/
theorem puncturedShift_mapsTo_cylQ {n : ℕ} {q : BaseSubshift} (hq : q ∈ cylQ (n + 1)) :
    baseShift q ∈ cylQ n := fun i hi1 hi2 ↦ by
  rcases Nat.eq_zero_or_pos n with rfl | _
  · omega
  · rw [baseShift_apply]; exact hq (i + 1) (by omega) (by omega)

/-- Backward shift maps `cylQ (n + 1)` into `cylQ n`. -/
theorem puncturedShift_symm_mapsTo_cylQ {n : ℕ} {q : BaseSubshift} (hq : q ∈ cylQ (n + 1)) :
    baseShift.symm q ∈ cylQ n := fun i hi1 hi2 ↦ by
  rcases Nat.eq_zero_or_pos n with rfl | _
  · omega
  · rw [baseShift_symm_apply]; exact hq (i - 1) (by omega) (by omega)

/-- The intersection of all cylinders `cylQ n` is `{baseAllNegOne}`. -/
theorem iInter_cylQ_eq : (⋂ n : ℕ, cylQ n) = {baseAllNegOne} := by
  refine Subset.antisymm (fun q hq ↦ ?_) (fun q hq ↦ ?_)
  · rw [mem_iInter] at hq; rw [mem_singleton_iff]
    refine Subtype.ext (funext fun i ↦ ?_)
    simpa [coe_baseAllNegOne_apply] using hq (i.natAbs + 1) i (by omega) (by omega)
  · rw [mem_singleton_iff.mp hq, mem_iInter]; exact baseAllNegOne_mem_cylQ

end PuncturedBaseAndCylinders

/-! ### 2. Roof Cocycle and Punctured Special Flow $(A_\star^\gamma, \xi^\gamma)$ -/

section RoofCocycleAndPuncturedFlow

/-- Birkhoff cocycle of a roof function $\gamma \colon A_\star \to \mathbb{R}$ over
`puncturedShift`. -/
def roofCocycle (γ : PuncturedBase → ℝ) (x : PuncturedBase) (k : ℤ) : ℝ :=
  if 0 ≤ k then ∑ j ∈ Finset.range k.toNat, γ ((puncturedShift ^ (j : ℤ)) x)
  else -(∑ j ∈ Finset.range (-k).toNat, γ ((puncturedShift ^ (k + (j : ℤ))) x))

/-- Definitional formula for `roofCocycle`. -/
theorem roofCocycle_def (γ : PuncturedBase → ℝ) (x : PuncturedBase) (k : ℤ) :
    roofCocycle γ x k =
      if 0 ≤ k then ∑ j ∈ Finset.range k.toNat, γ ((puncturedShift ^ (j : ℤ)) x)
      else -(∑ j ∈ Finset.range (-k).toNat, γ ((puncturedShift ^ (k + (j : ℤ))) x)) := by rfl

/-- Zero value `roofCocycle γ x 0 = 0`. -/
@[simp, grind =]
theorem roofCocycle_zero (γ : PuncturedBase → ℝ) (x : PuncturedBase) :
    roofCocycle γ x 0 = 0 := by simp [roofCocycle]

/-- Unit value `roofCocycle γ x 1 = γ x`. -/
@[simp, grind =]
theorem roofCocycle_one (γ : PuncturedBase → ℝ) (x : PuncturedBase) :
    roofCocycle γ x 1 = γ x := by simp [roofCocycle]

/-- Step-one cocycle identity `roofCocycle γ x (m + 1) = roofCocycle γ x m + γ ((T ^ m) x)`. -/
theorem roofCocycle_add_one (γ : PuncturedBase → ℝ) (x : PuncturedBase) (m : ℤ) :
    roofCocycle γ x (m + 1) = roofCocycle γ x m + γ ((puncturedShift ^ m) x) := by
  dsimp only [roofCocycle]
  by_cases hm : 0 ≤ m
  · have hm1 : 0 ≤ m + 1 := by omega
    simp only [hm, hm1, ↓reduceIte, show (m + 1).toNat = m.toNat + 1 by omega,
      Finset.sum_range_succ, Int.toNat_of_nonneg hm]
  · push Not at hm
    by_cases hm1 : m = -1
    · subst hm1; norm_num
    · simp only [show ¬ (0 ≤ m) by omega, show ¬ (0 ≤ m + 1) by omega, ↓reduceIte,
        show (-m).toNat = (-(m + 1)).toNat + 1 by omega, Finset.sum_range_succ']
      have hsub :
          ∑ j ∈ Finset.range (-(m + 1)).toNat, γ ((puncturedShift ^ (m + ((j + 1 : ℕ) : ℤ))) x) =
            ∑ j ∈ Finset.range (-(m + 1)).toNat,
              γ ((puncturedShift ^ (m + 1 + (j : ℤ))) x) :=
        Finset.sum_congr rfl fun j _ ↦ by congr 3; push_cast; omega
      rw [hsub, Nat.cast_zero, add_zero]; ring

/-- Cocycle additivity `roofCocycle γ x (m + k) = roofCocycle γ x m + roofCocycle γ ((T^m) x) k`.
-/
theorem roofCocycle_add (γ : PuncturedBase → ℝ) (x : PuncturedBase) (m k : ℤ) :
    roofCocycle γ x (m + k) =
      roofCocycle γ x m + roofCocycle γ ((puncturedShift ^ m) x) k := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, roofCocycle_add_one, ih, roofCocycle_add_one, ← Homeomorph.mul_apply,
      ← zpow_add, add_comm (n : ℤ) m]
    ring
  | pred n ih =>
    have h1 := roofCocycle_add_one γ x (m + (-(n : ℤ) - 1))
    have h2 := roofCocycle_add_one γ ((puncturedShift ^ m) x) (-(n : ℤ) - 1)
    rw [show m + (-(n : ℤ) - 1) + 1 = m + -(n : ℤ) by omega] at h1
    rw [show (-(n : ℤ) - 1) + 1 = -(n : ℤ) by omega] at h2
    have hpow : (puncturedShift ^ (-(n : ℤ) - 1)) ((puncturedShift ^ m) x) =
        (puncturedShift ^ (m + (-(n : ℤ) - 1))) x := by
      rw [← Homeomorph.mul_apply, ← zpow_add, add_comm]
    rw [hpow] at h2; linarith

/-- Cocycle negation `roofCocycle γ ((T ^ k) x) (-k) = -roofCocycle γ x k`. -/
theorem roofCocycle_neg (γ : PuncturedBase → ℝ) (x : PuncturedBase) (k : ℤ) :
    roofCocycle γ ((puncturedShift ^ k) x) (-k) = -roofCocycle γ x k := by
  have h := roofCocycle_add γ x k (-k); rw [add_neg_cancel, roofCocycle_zero] at h; linarith

/-- Symmetric cocycle negation `roofCocycle γ x (-k) = -roofCocycle γ ((T ^ (-k)) x) k`. -/
theorem roofCocycle_neg_left (γ : PuncturedBase → ℝ) (x : PuncturedBase) (k : ℤ) :
    roofCocycle γ x (-k) = -roofCocycle γ ((puncturedShift ^ (-k)) x) k := by
  have h := roofCocycle_neg γ ((puncturedShift ^ (-k)) x) k
  rw [← Homeomorph.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, Homeomorph.one_apply] at h
  linarith

/-- Continuity of `x ↦ roofCocycle γ x k` when $\gamma$ is continuous. -/
theorem continuous_roofCocycle {γ : PuncturedBase → ℝ} (hγ : Continuous γ) (k : ℤ) :
    Continuous fun x : PuncturedBase ↦ roofCocycle γ x k := by
  dsimp only [roofCocycle]; split_ifs
  · exact continuous_finsetSum _ fun j _ ↦ hγ.comp (puncturedShift ^ (j : ℤ)).continuous
  · exact Continuous.neg (continuous_finsetSum _ fun j _ ↦
      hγ.comp (puncturedShift ^ (k + (j : ℤ))).continuous)

/-- If $\gamma$ is everywhere positive, then `k ↦ roofCocycle γ x k` is strictly increasing. -/
theorem strictMono_roofCocycle {γ : PuncturedBase → ℝ} (hγ_pos : ∀ x, 0 < γ x)
    (x : PuncturedBase) : StrictMono (roofCocycle γ x) :=
  strictMono_int_of_lt_succ fun m ↦ by
    rw [roofCocycle_add_one]; linarith [hγ_pos ((puncturedShift ^ m) x)]

/-- Linear lower bound `c * k ≤ roofCocycle γ x k` for `0 ≤ k` when `∀ x, c ≤ γ x`. -/
theorem mul_le_roofCocycle_of_nonneg {γ : PuncturedBase → ℝ} {c : ℝ}
    (hγ_lb : ∀ x, c ≤ γ x) (x : PuncturedBase) {k : ℤ} (hk : 0 ≤ k) :
    c * (k : ℝ) ≤ roofCocycle γ x k := by
  dsimp only [roofCocycle]; simp only [hk, ↓reduceIte]
  have hcast : (k : ℝ) = (k.toNat : ℝ) := by exact_mod_cast (Int.toNat_of_nonneg hk).symm
  rw [hcast]
  calc c * (k.toNat : ℝ) = ∑ _j ∈ Finset.range k.toNat, c := by simp [mul_comm]
    _ ≤ ∑ j ∈ Finset.range k.toNat, γ ((puncturedShift ^ (j : ℤ)) x) :=
        Finset.sum_le_sum fun j _ ↦ hγ_lb _

/-- Linear upper bound `roofCocycle γ x k ≤ c * k` for `k ≤ 0` when `∀ x, c ≤ γ x`. -/
theorem roofCocycle_le_mul_of_nonpos {γ : PuncturedBase → ℝ} {c : ℝ}
    (hγ_lb : ∀ x, c ≤ γ x) (x : PuncturedBase) {k : ℤ} (hk : k ≤ 0) :
    roofCocycle γ x k ≤ c * (k : ℝ) := by
  have h := mul_le_roofCocycle_of_nonneg hγ_lb ((puncturedShift ^ k) x) (by omega : 0 ≤ -k)
  rw [roofCocycle_neg] at h; push_cast at h; linarith

/-- Suspension equivalence relation `(x₁, t₁) ~ (x₂, t₂)` generated by the roof cocycle of
$\gamma$. -/
def roofSetoid (γ : PuncturedBase → ℝ) : Setoid (PuncturedBase × ℝ) where
  r p q := ∃ k : ℤ, q.1 = (puncturedShift ^ k) p.1 ∧ q.2 = p.2 - roofCocycle γ p.1 k
  iseqv :=
    ⟨fun _ ↦ ⟨0, by simp⟩,
     fun {_ _} ⟨k, hk1, hk2⟩ ↦
       ⟨-k,
        by rw [hk1, ← Homeomorph.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero,
          Homeomorph.one_apply],
        by rw [hk1, hk2, roofCocycle_neg]; ring⟩,
     fun {_ _ _} ⟨k₁, h1, h2⟩ ⟨k₂, h3, h4⟩ ↦
       ⟨k₁ + k₂,
        by rw [h3, h1, ← Homeomorph.mul_apply, ← zpow_add, add_comm k₁ k₂],
        by rw [h4, h2, h1, roofCocycle_add]; ring⟩⟩

/-- Equivalence characterization for `roofSetoid`. -/
theorem roofSetoid_rel_iff (γ : PuncturedBase → ℝ) {p q : PuncturedBase × ℝ} :
    roofSetoid γ p q ↔
      ∃ k : ℤ, q.1 = (puncturedShift ^ k) p.1 ∧ q.2 = p.2 - roofCocycle γ p.1 k := Iff.rfl

/-- Punctured special-flow space $A_\star^\gamma = (A_\star \times \mathbb{R}) / {\sim_\gamma}$. -/
@[expose]
def PuncturedSuspension (γ : PuncturedBase → ℝ) : Type := Quotient (roofSetoid γ)

/-- Quotient topology on `PuncturedSuspension γ`. -/
instance instTopologicalSpacePuncturedSuspension (γ : PuncturedBase → ℝ) :
    TopologicalSpace (PuncturedSuspension γ) := instTopologicalSpaceQuotient

/-- Canonical quotient projection $A_\star \to \mathbb{R} \to A_\star^\gamma$. -/
def roofMk (γ : PuncturedBase → ℝ) (x : PuncturedBase) (t : ℝ) : PuncturedSuspension γ :=
  Quotient.mk (roofSetoid γ) (x, t)

/-- Definitional formula for `roofMk`. -/
theorem roofMk_def (γ : PuncturedBase → ℝ) (x : PuncturedBase) (t : ℝ) :
    roofMk γ x t = Quotient.mk (roofSetoid γ) (x, t) := by rfl

/-- Equality characterization in `PuncturedSuspension γ`. -/
theorem roofMk_eq_iff {γ : PuncturedBase → ℝ} {x₁ x₂ : PuncturedBase} {t₁ t₂ : ℝ} :
    roofMk γ x₁ t₁ = roofMk γ x₂ t₂ ↔
      ∃ k : ℤ, x₂ = (puncturedShift ^ k) x₁ ∧ t₂ = t₁ - roofCocycle γ x₁ k := Quotient.eq

/-- Surjectivity of the quotient map `(x, t) ↦ roofMk γ x t`. -/
theorem roofMk_surjective (γ : PuncturedBase → ℝ) :
    Function.Surjective (fun p : PuncturedBase × ℝ ↦ roofMk γ p.1 p.2) :=
  Quotient.mk_surjective

/-- Cocycle shift identification `roofMk γ x (t + roofCocycle γ x k) = roofMk γ ((T^k) x) t`. -/
theorem roofMk_add_roofCocycle (γ : PuncturedBase → ℝ) (x : PuncturedBase) (t : ℝ) (k : ℤ) :
    roofMk γ x (t + roofCocycle γ x k) = roofMk γ ((puncturedShift ^ k) x) t :=
  roofMk_eq_iff.mpr ⟨k, rfl, by ring⟩

/-- Unit-step roof identification `roofMk γ x (t + γ x) = roofMk γ (puncturedShift x) t`. -/
@[simp, grind =]
theorem roofMk_add_roof (γ : PuncturedBase → ℝ) (x : PuncturedBase) (t : ℝ) :
    roofMk γ x (t + γ x) = roofMk γ (puncturedShift x) t := by
  simpa using roofMk_add_roofCocycle γ x t 1

/-- Continuity of the quotient projection `PuncturedBase × ℝ → PuncturedSuspension γ`. -/
theorem continuous_roofMk (γ : PuncturedBase → ℝ) :
    Continuous (fun p : PuncturedBase × ℝ ↦ roofMk γ p.1 p.2) := continuous_quotient_mk'

/-- When $\gamma$ is continuous, `Quotient.mk (roofSetoid γ)` is an open map. -/
theorem isOpenMap_roofMk {γ : PuncturedBase → ℝ} (hγ_cont : Continuous γ) :
    IsOpenMap (Quotient.mk (roofSetoid γ)) := by
  intro W hW
  rw [isOpen_coinduced]
  let actHomeo (k : ℤ) : PuncturedBase × ℝ ≃ₜ PuncturedBase × ℝ :=
    { toFun := fun p ↦ ((puncturedShift ^ k) p.1, p.2 - roofCocycle γ p.1 k)
      invFun := fun q ↦ ((puncturedShift ^ (-k)) q.1, q.2 - roofCocycle γ q.1 (-k))
      left_inv := fun p ↦ Prod.ext
        (by dsimp only; rw [← Homeomorph.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero,
          Homeomorph.one_apply])
        (by dsimp only; rw [roofCocycle_neg]; ring)
      right_inv := fun q ↦ Prod.ext
        (by dsimp only; rw [← Homeomorph.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero,
          Homeomorph.one_apply])
        (by dsimp only; rw [roofCocycle_neg_left]; ring)
      continuous_toFun := ((puncturedShift ^ k).continuous.comp continuous_fst).prodMk
        (continuous_snd.sub ((continuous_roofCocycle hγ_cont k).comp continuous_fst))
      continuous_invFun := ((puncturedShift ^ (-k)).continuous.comp continuous_fst).prodMk
        (continuous_snd.sub ((continuous_roofCocycle hγ_cont (-k)).comp continuous_fst)) }
  have hpre : Quotient.mk (roofSetoid γ) ⁻¹' (Quotient.mk (roofSetoid γ) '' W) =
      ⋃ k : ℤ, actHomeo k '' W := by
    ext ⟨x₂, t₂⟩; simp only [mem_preimage, mem_image, mem_iUnion, Prod.exists]
    constructor
    · rintro ⟨x₁, t₁, hmem, heq⟩
      obtain ⟨k, rfl, rfl⟩ := roofMk_eq_iff.mp heq; exact ⟨k, x₁, t₁, hmem, rfl⟩
    · rintro ⟨k, x₁, t₁, hmem, h⟩; injection h with hx ht
      exact ⟨x₁, t₁, hmem, roofMk_eq_iff.mpr ⟨k, hx.symm, ht.symm⟩⟩
  change IsOpen (Quotient.mk (roofSetoid γ) ⁻¹' (Quotient.mk (roofSetoid γ) '' W))
  rw [hpre]; exact isOpen_iUnion fun k ↦ (actHomeo k).isOpenMap W hW

/-- When $\gamma$ is continuous, `Quotient.mk (roofSetoid γ)` is an open quotient map. -/
theorem isOpenQuotientMap_roofMk {γ : PuncturedBase → ℝ} (hγ_cont : Continuous γ) :
    IsOpenQuotientMap (Quotient.mk (roofSetoid γ)) :=
  ⟨Quotient.mk_surjective, continuous_quotient_mk', isOpenMap_roofMk hγ_cont⟩

/-- When $\gamma$ is continuous, `PuncturedSuspension γ` is locally compact. -/
theorem instLocallyCompactSpacePuncturedSuspension {γ : PuncturedBase → ℝ}
    (hγ_cont : Continuous γ) : LocallyCompactSpace (PuncturedSuspension γ) :=
  (isOpenQuotientMap_roofMk hγ_cont).locallyCompactSpace

/-- When $\gamma$ is continuous, `PuncturedSuspension γ` is second-countable. -/
theorem instSecondCountableTopologyPuncturedSuspension {γ : PuncturedBase → ℝ}
    (hγ_cont : Continuous γ) : SecondCountableTopology (PuncturedSuspension γ) :=
  (isOpenQuotientMap_roofMk hγ_cont).secondCountableTopology

/-- Existence and uniqueness of the Birkhoff cocycle slab $k \in \mathbb{Z}$ containing $t$. -/
theorem existsUnique_roofCocycle_interval {γ : PuncturedBase → ℝ} {c : ℝ} (hc : 0 < c)
    (hγ_lb : ∀ x, c ≤ γ x) (x : PuncturedBase) (t : ℝ) :
    ∃! k : ℤ, roofCocycle γ x k ≤ t ∧ t < roofCocycle γ x (k + 1) := by
  have hmono := strictMono_roofCocycle (fun y ↦ hc.trans_le (hγ_lb y)) x
  let N : ℕ := ⌈|t| / c⌉₊ + 1
  have hN_gt : |t| < c * (N : ℝ) := by
    have hN1 : |t| / c < (N : ℝ) := by dsimp [N]; push_cast; linarith [Nat.le_ceil (|t| / c)]
    linarith [(div_lt_iff₀ hc).mp hN1]
  have hlo : roofCocycle γ x (-(N : ℤ)) ≤ t := by
    have h1 := roofCocycle_le_mul_of_nonpos hγ_lb x (k := -(N : ℤ)) (by omega)
    push_cast at h1; linarith [neg_abs_le t]
  have hhi : t < roofCocycle γ x (N : ℤ) :=
    (lt_of_le_of_lt (le_abs_self t) hN_gt).trans_le
      (by simpa using mul_le_roofCocycle_of_nonneg hγ_lb x (k := (N : ℤ)) (by omega))
  let S : Finset ℤ := (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter fun k ↦ roofCocycle γ x k ≤ t
  have hS : S.Nonempty :=
    ⟨-(N : ℤ), Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, hlo⟩⟩
  let k : ℤ := S.max' hS
  have hk_mem := Finset.max'_mem S hS
  rw [Finset.mem_filter, Finset.mem_Icc] at hk_mem
  have hk_lt_N : k < (N : ℤ) :=
    (eq_or_lt_of_le hk_mem.1.2).resolve_left fun heq ↦ hhi.not_ge (heq ▸ hk_mem.2)
  have hk1_lt : t < roofCocycle γ x (k + 1) := by
    by_contra! hle
    have hmem : k + 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hle⟩
    have := Finset.le_max' S (k + 1) hmem
    omega
  refine ⟨k, ⟨hk_mem.2, hk1_lt⟩, fun m ⟨hm1, hm2⟩ ↦ ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [hmono.monotone (by omega : m + 1 ≤ k), hk_mem.2]
  · linarith [hmono.monotone (by omega : k + 1 ≤ m), hk1_lt]

/-- Every point in `PuncturedSuspension γ` has a unique representative `(x, u)` with
`0 ≤ u ∧ u < γ x`. -/
theorem existsUnique_rep_roof (γ : PuncturedBase → ℝ) {c : ℝ} (hc : 0 < c)
    (hγ_lb : ∀ x, c ≤ γ x) (z : PuncturedSuspension γ) :
    ∃! p : PuncturedBase × ℝ, 0 ≤ p.2 ∧ p.2 < γ p.1 ∧ roofMk γ p.1 p.2 = z := by
  induction z using Quotient.inductionOn with | h q =>
  rcases q with ⟨x, t⟩
  obtain ⟨k, ⟨hk1, hk2⟩, _⟩ := existsUnique_roofCocycle_interval hc hγ_lb x t
  have hk2' : t < roofCocycle γ x k + γ ((puncturedShift ^ k) x) := by rwa [← roofCocycle_add_one]
  have hmk : roofMk γ ((puncturedShift ^ k) x) (t - roofCocycle γ x k) = roofMk γ x t := by
    rw [← roofMk_add_roofCocycle γ x (t - roofCocycle γ x k) k, sub_add_cancel]
  refine ⟨((puncturedShift ^ k) x, t - roofCocycle γ x k), ⟨sub_nonneg.mpr hk1, by linarith, hmk⟩,
    ?_⟩
  rintro ⟨y, u⟩ ⟨hu0, huy, hy⟩
  obtain ⟨m, hm1, hm2⟩ := roofMk_eq_iff.mp ((hy : roofMk γ y u = roofMk γ x t).trans hmk.symm)
  have hmono := strictMono_roofCocycle (fun w ↦ hc.trans_le (hγ_lb w)) y
  have hm0 : m = 0 := by
    by_contra hm_ne
    rcases lt_or_gt_of_ne hm_ne with hm_neg | hm_pos
    · have hle : roofCocycle γ y (m + 1) ≤ roofCocycle γ y 0 := hmono.monotone (by omega)
      rw [roofCocycle_add_one, roofCocycle_zero, ← hm1] at hle; linarith
    · have hle : roofCocycle γ y 1 ≤ roofCocycle γ y m := hmono.monotone (by omega)
      rw [roofCocycle_one] at hle; linarith
  subst hm0
  simp only [zpow_zero, Homeomorph.one_apply, roofCocycle_zero, sub_zero] at hm1 hm2
  exact Prod.ext hm1.symm hm2.symm

private def puncturedFlowFun (γ : PuncturedBase → ℝ) (r : ℝ) :
    PuncturedSuspension γ → PuncturedSuspension γ :=
  Quotient.lift (fun p ↦ roofMk γ p.1 (p.2 + r)) fun p₁ p₂ hp ↦ by
    obtain ⟨k, hk1, hk2⟩ : ∃ k : ℤ, p₂.1 = (puncturedShift ^ k) p₁.1 ∧
        p₂.2 = p₁.2 - roofCocycle γ p₁.1 k := hp
    exact roofMk_eq_iff.mpr ⟨k, hk1, by linarith⟩

/-- The continuous special flow $\xi^\gamma$ on `PuncturedSuspension γ` moving at unit speed. -/
def puncturedFlow (γ : PuncturedBase → ℝ) (hγ_cont : Continuous γ) :
    Flow ℝ (PuncturedSuspension γ) where
  toFun := puncturedFlowFun γ
  cont' :=
    (IsOpenQuotientMap.id.prodMap (isOpenQuotientMap_roofMk hγ_cont)).continuous_comp_iff.mp <|
      (continuous_roofMk γ).comp
        ((continuous_fst.comp continuous_snd).prodMk
          ((continuous_snd.comp continuous_snd).add continuous_fst))
  map_add' r₁ r₂ z := by
    induction z using Quotient.inductionOn with | h p =>
    change roofMk γ p.1 (p.2 + (r₁ + r₂)) = roofMk γ p.1 (p.2 + r₂ + r₁); congr 1; ring
  map_zero' z := by
    induction z using Quotient.inductionOn with | h p =>
    change roofMk γ p.1 (p.2 + 0) = roofMk γ p.1 p.2; rw [add_zero]

/-- Action of `puncturedFlow` on quotient classes. -/
@[simp, grind =]
theorem puncturedFlow_roofMk (γ : PuncturedBase → ℝ) (hγ_cont : Continuous γ)
    (r : ℝ) (x : PuncturedBase) (t : ℝ) :
    puncturedFlow γ hγ_cont r (roofMk γ x t) = roofMk γ x (t + r) := by rfl

end RoofCocycleAndPuncturedFlow

/-! ### 3. Canonical Homeomorphism $A_\star^\gamma \simeq_t \Sigma_\sigma$ -/

section UnitSuspensionHomeomorphism

private noncomputable def roofIndex (γ : PuncturedBase → ℝ) (x : PuncturedBase) (t : ℝ) : ℤ :=
  let _ := Classical.propDecidable
  if h : ∃ k : ℤ, roofCocycle γ x k ≤ t ∧ t < roofCocycle γ x (k + 1) then h.choose else 0

private lemma roofIndex_spec {γ : PuncturedBase → ℝ} {c : ℝ} (hc : 0 < c)
    (hγ_lb : ∀ x, c ≤ γ x) (x : PuncturedBase) (t : ℝ) :
    roofCocycle γ x (roofIndex γ x t) ≤ t ∧ t < roofCocycle γ x (roofIndex γ x t + 1) := by
  classical
  have hex := (existsUnique_roofCocycle_interval hc hγ_lb x t).exists
  dsimp only [roofIndex]; rw [dite_eq_left hex]; exact hex.choose_spec

private lemma roofIndex_eq_of_mem_Ico {γ : PuncturedBase → ℝ} {c : ℝ} (hc : 0 < c)
    (hγ_lb : ∀ x, c ≤ γ x) {x : PuncturedBase} {t : ℝ} {k : ℤ}
    (hk1 : roofCocycle γ x k ≤ t) (hk2 : t < roofCocycle γ x (k + 1)) :
    roofIndex γ x t = k :=
  (existsUnique_roofCocycle_interval hc hγ_lb x t).unique (roofIndex_spec hc hγ_lb x t) ⟨hk1, hk2⟩

/-- Piecewise-linear reparametrization of the roof time coordinate `t` into unit-roof time
$\tau_\gamma(x, t) \in \mathbb{R}$, affine on each slab $[S_\gamma(x, k), S_\gamma(x, k+1)]$. -/
noncomputable def roofToUnitTime (γ : PuncturedBase → ℝ) (x : PuncturedBase) (t : ℝ) : ℝ :=
  let k := roofIndex γ x t
  (k : ℝ) + (t - roofCocycle γ x k) / γ ((puncturedShift ^ k) x)

/-- Formula for `roofToUnitTime` on the closed slab $[S_\gamma(x, k), S_\gamma(x, k+1)]$. -/
theorem roofToUnitTime_eq_of_mem_Icc {γ : PuncturedBase → ℝ} {c : ℝ} (hc : 0 < c)
    (hγ_lb : ∀ x, c ≤ γ x) (x : PuncturedBase) (k : ℤ) {t : ℝ}
    (ht1 : roofCocycle γ x k ≤ t) (ht2 : t ≤ roofCocycle γ x (k + 1)) :
    roofToUnitTime γ x t =
      (k : ℝ) + (t - roofCocycle γ x k) / γ ((puncturedShift ^ k) x) := by
  rcases eq_or_lt_of_le ht2 with rfl | hlt
  · have hlt2 : roofCocycle γ x (k + 1) < roofCocycle γ x ((k + 1) + 1) :=
      strictMono_roofCocycle (fun y ↦ hc.trans_le (hγ_lb y)) x (by omega)
    have hidx := roofIndex_eq_of_mem_Ico hc hγ_lb (k := k + 1) le_rfl hlt2
    dsimp only [roofToUnitTime]
    rw [hidx, sub_self, zero_div, add_zero, roofCocycle_add_one, add_sub_cancel_left,
      div_self (hc.trans_le (hγ_lb _)).ne']
    push_cast; ring
  · dsimp only [roofToUnitTime]; rw [roofIndex_eq_of_mem_Ico hc hγ_lb ht1 hlt]

/-- On $0 \le u < \gamma(x)$, `roofToUnitTime γ x u = u / γ x`. -/
theorem roofToUnitTime_of_mem_Ico {γ : PuncturedBase → ℝ} {c : ℝ} (hc : 0 < c)
    (hγ_lb : ∀ x, c ≤ γ x) (x : PuncturedBase) {u : ℝ} (hu0 : 0 ≤ u) (huy : u < γ x) :
    roofToUnitTime γ x u = u / γ x := by
  simpa using roofToUnitTime_eq_of_mem_Icc hc hγ_lb x 0 (by simpa using hu0) (by simpa using huy.le)

/-- At $t = 0$, `roofToUnitTime γ x 0 = 0`. -/
theorem roofToUnitTime_zero {γ : PuncturedBase → ℝ} {c : ℝ} (hc : 0 < c)
    (hγ_lb : ∀ x, c ≤ γ x) (x : PuncturedBase) :
    roofToUnitTime γ x 0 = 0 := by
  rw [roofToUnitTime_of_mem_Ico hc hγ_lb x le_rfl (hc.trans_le (hγ_lb x)), zero_div]

/-- Cocycle equivariance of `roofToUnitTime` under `roofSetoid`. -/
theorem roofToUnitTime_shift {γ : PuncturedBase → ℝ} {c : ℝ} (hc : 0 < c)
    (hγ_lb : ∀ x, c ≤ γ x) (x : PuncturedBase) (m : ℤ) (t : ℝ) :
    roofToUnitTime γ ((puncturedShift ^ m) x) (t - roofCocycle γ x m) =
      roofToUnitTime γ x t - (m : ℝ) := by
  obtain ⟨k, hk1, hk2⟩ := (existsUnique_roofCocycle_interval hc hγ_lb x t).exists
  have hadd := roofCocycle_add γ x m (k - m)
  rw [add_sub_cancel] at hadd
  have hadd1 := roofCocycle_add γ x m (k - m + 1)
  rw [show m + (k - m + 1) = k + 1 by omega] at hadd1
  rw [roofToUnitTime_eq_of_mem_Icc hc hγ_lb x k hk1 hk2.le,
    roofToUnitTime_eq_of_mem_Icc hc hγ_lb ((puncturedShift ^ m) x) (k - m)
      (by linarith) (by linarith)]
  have hpow : (puncturedShift ^ (k - m)) ((puncturedShift ^ m) x) = (puncturedShift ^ k) x := by
    rw [← Homeomorph.mul_apply, ← zpow_add, sub_add_cancel]
  rw [hpow, show t - roofCocycle γ x m - roofCocycle γ ((puncturedShift ^ m) x) (k - m) =
    t - roofCocycle γ x k by linarith]
  push_cast; ring

/-- Inverse piecewise-linear time map $\sigma_\gamma(x, s)$ sending unit-roof time $s$ to roof
time. -/
noncomputable def unitToRoofTime (γ : PuncturedBase → ℝ) (x : PuncturedBase) (s : ℝ) : ℝ :=
  roofCocycle γ x ⌊s⌋ + Int.fract s * γ ((puncturedShift ^ ⌊s⌋) x)

/-- Formula for `unitToRoofTime` on the closed slab $[k, k + 1]$. -/
theorem unitToRoofTime_eq_of_mem_Icc (γ : PuncturedBase → ℝ) (x : PuncturedBase) (k : ℤ)
    {s : ℝ} (hs1 : (k : ℝ) ≤ s) (hs2 : s ≤ (k : ℝ) + 1) :
    unitToRoofTime γ x s =
      roofCocycle γ x k + (s - (k : ℝ)) * γ ((puncturedShift ^ k) x) := by
  rcases eq_or_lt_of_le hs2 with rfl | hlt
  · have hfl : ⌊(k : ℝ) + 1⌋ = k + 1 := by
      rw [show (1 : ℝ) = ((1 : ℤ) : ℝ) by norm_num, ← Int.cast_add, Int.floor_intCast]
    have hfr : Int.fract ((k : ℝ) + 1) = 0 := by
      rw [show (1 : ℝ) = ((1 : ℤ) : ℝ) by norm_num, ← Int.cast_add, Int.fract_intCast]
    dsimp only [unitToRoofTime]; rw [hfl, hfr, zero_mul, add_zero, roofCocycle_add_one]; ring
  · have hfl : ⌊s⌋ = k := Int.floor_eq_iff.mpr ⟨hs1, hlt⟩
    dsimp only [unitToRoofTime]; rw [hfl, Int.fract, hfl]

/-- On $[0, 1)$, `unitToRoofTime γ x s = s * γ x`. -/
@[simp]
theorem unitToRoofTime_of_mem_Ico (γ : PuncturedBase → ℝ) (x : PuncturedBase) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s < 1) : unitToRoofTime γ x s = s * γ x := by
  simpa using unitToRoofTime_eq_of_mem_Icc γ x 0 (by simpa using hs0) (by simpa using hs1.le)

/-- At $s = 0$, `unitToRoofTime γ x 0 = 0`. -/
theorem unitToRoofTime_zero (γ : PuncturedBase → ℝ) (x : PuncturedBase) :
    unitToRoofTime γ x 0 = 0 := by simp [unitToRoofTime]

/-- Cocycle equivariance of `unitToRoofTime` under `Homeomorph.suspensionSetoid`. -/
theorem unitToRoofTime_shift (γ : PuncturedBase → ℝ) (x : PuncturedBase) (k : ℤ) (s : ℝ) :
    unitToRoofTime γ ((puncturedShift ^ (-k)) x) (s + (k : ℝ)) =
      unitToRoofTime γ x s - roofCocycle γ x (-k) := by
  have hfl : ⌊s + (k : ℝ)⌋ = ⌊s⌋ + k := Int.floor_add_intCast s k
  have hfr : Int.fract (s + (k : ℝ)) = Int.fract s := Int.fract_add_intCast s k
  have hpow : (puncturedShift ^ (⌊s⌋ + k)) ((puncturedShift ^ (-k)) x) =
      (puncturedShift ^ ⌊s⌋) x := by
    rw [← Homeomorph.mul_apply, ← zpow_add, add_neg_cancel_right]
  have hadd := roofCocycle_add γ x (-k) (⌊s⌋ + k)
  rw [show -k + (⌊s⌋ + k) = ⌊s⌋ by omega] at hadd
  dsimp only [unitToRoofTime]; rw [hfl, hfr, hpow]; linarith

/-- Left inverse identity `unitToRoofTime γ x (roofToUnitTime γ x t) = t`. -/
theorem unitToRoofTime_roofToUnitTime {γ : PuncturedBase → ℝ} {c : ℝ} (hc : 0 < c)
    (hγ_lb : ∀ x, c ≤ γ x) (x : PuncturedBase) (t : ℝ) :
    unitToRoofTime γ x (roofToUnitTime γ x t) = t := by
  obtain ⟨k, hk1, hk2⟩ := (existsUnique_roofCocycle_interval hc hγ_lb x t).exists
  have hγ_pos : 0 < γ ((puncturedShift ^ k) x) := hc.trans_le (hγ_lb _)
  have hlt : roofCocycle γ x k + γ ((puncturedShift ^ k) x) = roofCocycle γ x (k + 1) :=
    (roofCocycle_add_one γ x k).symm
  have hs1 : (k : ℝ) ≤ roofToUnitTime γ x t := by
    rw [roofToUnitTime_eq_of_mem_Icc hc hγ_lb x k hk1 hk2.le]
    linarith [div_nonneg (sub_nonneg.mpr hk1) hγ_pos.le]
  have hdiv : (t - roofCocycle γ x k) / γ ((puncturedShift ^ k) x) ≤ 1 :=
    (div_le_one hγ_pos).mpr (by linarith)
  have hs2 : roofToUnitTime γ x t ≤ (k : ℝ) + 1 := by
    rw [roofToUnitTime_eq_of_mem_Icc hc hγ_lb x k hk1 hk2.le]; linarith
  rw [unitToRoofTime_eq_of_mem_Icc γ x k hs1 hs2,
    roofToUnitTime_eq_of_mem_Icc hc hγ_lb x k hk1 hk2.le,
    add_sub_cancel_left, div_mul_cancel₀ _ hγ_pos.ne', add_sub_cancel]

/-- Right inverse identity `roofToUnitTime γ x (unitToRoofTime γ x s) = s`. -/
theorem roofToUnitTime_unitToRoofTime {γ : PuncturedBase → ℝ} {c : ℝ} (hc : 0 < c)
    (hγ_lb : ∀ x, c ≤ γ x) (x : PuncturedBase) (s : ℝ) :
    roofToUnitTime γ x (unitToRoofTime γ x s) = s := by
  have hγ_pos : 0 < γ ((puncturedShift ^ ⌊s⌋) x) := hc.trans_le (hγ_lb _)
  have ht1 : roofCocycle γ x ⌊s⌋ ≤ unitToRoofTime γ x s := by
    dsimp only [unitToRoofTime]; linarith [mul_nonneg (Int.fract_nonneg s) hγ_pos.le]
  have ht2 : unitToRoofTime γ x s ≤ roofCocycle γ x (⌊s⌋ + 1) := by
    dsimp only [unitToRoofTime]; rw [roofCocycle_add_one]; nlinarith [Int.fract_lt_one s]
  rw [roofToUnitTime_eq_of_mem_Icc hc hγ_lb x ⌊s⌋ ht1 ht2]
  dsimp only [unitToRoofTime]
  rw [add_sub_cancel_left, mul_div_cancel_right₀ _ hγ_pos.ne', Int.floor_add_fract]

/-- Strict monotonicity of `s ↦ unitToRoofTime γ x s`. -/
theorem strictMono_unitToRoofTime {γ : PuncturedBase → ℝ} {c : ℝ} (hc : 0 < c)
    (hγ_lb : ∀ x, c ≤ γ x) (x : PuncturedBase) :
    StrictMono (unitToRoofTime γ x) := by
  have hγ_pos : ∀ y, 0 < γ y := fun y ↦ hc.trans_le (hγ_lb y)
  have hmono := strictMono_roofCocycle hγ_pos x
  intro s₁ s₂ hlt
  by_cases hfl : ⌊s₁⌋ = ⌊s₂⌋
  · dsimp only [unitToRoofTime]; rw [← hfl]
    have hfr_lt : Int.fract s₁ < Int.fract s₂ := by dsimp only [Int.fract]; rw [hfl]; linarith
    linarith [mul_lt_mul_of_pos_right hfr_lt (hγ_pos ((puncturedShift ^ ⌊s₁⌋) x))]
  · have hfl_lt : ⌊s₁⌋ < ⌊s₂⌋ := lt_of_le_of_ne (Int.floor_mono hlt.le) hfl
    have h1 : unitToRoofTime γ x s₁ < roofCocycle γ x (⌊s₁⌋ + 1) := by
      dsimp only [unitToRoofTime]; rw [roofCocycle_add_one]
      nlinarith [Int.fract_lt_one s₁, hγ_pos ((puncturedShift ^ ⌊s₁⌋) x)]
    have h2 : roofCocycle γ x (⌊s₁⌋ + 1) ≤ roofCocycle γ x ⌊s₂⌋ := hmono.monotone (by omega)
    have h3 : roofCocycle γ x ⌊s₂⌋ ≤ unitToRoofTime γ x s₂ := by
      dsimp only [unitToRoofTime]
      linarith [mul_nonneg (Int.fract_nonneg s₂) (hγ_pos ((puncturedShift ^ ⌊s₂⌋) x)).le]
    linarith

/-- Surjectivity of `s ↦ unitToRoofTime γ x s`. -/
theorem surjective_unitToRoofTime {γ : PuncturedBase → ℝ} {c : ℝ} (hc : 0 < c)
    (hγ_lb : ∀ x, c ≤ γ x) (x : PuncturedBase) :
    Surjective (unitToRoofTime γ x) := fun t ↦
  ⟨roofToUnitTime γ x t, unitToRoofTime_roofToUnitTime hc hγ_lb x t⟩

/-- Strict monotonicity of `t ↦ roofToUnitTime γ x t`. -/
theorem strictMono_roofToUnitTime {γ : PuncturedBase → ℝ} {c : ℝ} (hc : 0 < c)
    (hγ_lb : ∀ x, c ≤ γ x) (x : PuncturedBase) :
    StrictMono (roofToUnitTime γ x) := fun _ _ hlt ↦ by
  by_contra! hle
  have h := (strictMono_unitToRoofTime hc hγ_lb x).monotone hle
  rw [unitToRoofTime_roofToUnitTime hc hγ_lb, unitToRoofTime_roofToUnitTime hc hγ_lb] at h
  linarith

/-- Surjectivity of `t ↦ roofToUnitTime γ x t`. -/
theorem surjective_roofToUnitTime {γ : PuncturedBase → ℝ} {c : ℝ} (hc : 0 < c)
    (hγ_lb : ∀ x, c ≤ γ x) (x : PuncturedBase) :
    Surjective (roofToUnitTime γ x) := fun s ↦
  ⟨unitToRoofTime γ x s, roofToUnitTime_unitToRoofTime hc hγ_lb x s⟩

/-- Joint continuity of `(x, s) ↦ unitToRoofTime γ x s` when $\gamma$ is continuous. -/
theorem continuous_unitToRoofTime {γ : PuncturedBase → ℝ} (hγ_cont : Continuous γ) :
    Continuous (fun p : PuncturedBase × ℝ ↦ unitToRoofTime γ p.1 p.2) := by
  rw [continuous_iff_continuousAt]; rintro ⟨x₀, s₀⟩
  let m : ℤ := ⌊s₀⌋ - 1
  have hs₀_lo : (m : ℝ) < s₀ := by dsimp [m]; push_cast; linarith [Int.floor_le s₀]
  have hs₀_hi : s₀ < (m : ℝ) + 2 := by dsimp [m]; push_cast; linarith [Int.lt_floor_add_one s₀]
  let g : PuncturedBase × ℝ → ℝ := fun p ↦
    if p.2 ≤ (m : ℝ) + 1 then
      roofCocycle γ p.1 m + (p.2 - (m : ℝ)) * γ ((puncturedShift ^ m) p.1)
    else
      roofCocycle γ p.1 (m + 1) + (p.2 - ((m : ℝ) + 1)) * γ ((puncturedShift ^ (m + 1)) p.1)
  have hg_cont : Continuous g := by
    refine Continuous.if_le ?_ ?_ continuous_snd continuous_const fun p hp ↦ ?_
    · exact ((continuous_roofCocycle hγ_cont m).comp continuous_fst).add
        ((continuous_snd.sub continuous_const).mul
          ((hγ_cont.comp (puncturedShift ^ m).continuous).comp continuous_fst))
    · exact ((continuous_roofCocycle hγ_cont (m + 1)).comp continuous_fst).add
        ((continuous_snd.sub continuous_const).mul
          ((hγ_cont.comp (puncturedShift ^ (m + 1)).continuous).comp continuous_fst))
    · rw [hp, roofCocycle_add_one]; ring
  refine ContinuousAt.congr hg_cont.continuousAt ?_
  filter_upwards [(isOpen_univ.prod (isOpen_Ioo (a := (m : ℝ)) (b := (m : ℝ) + 2))).mem_nhds
    ⟨trivial, hs₀_lo, hs₀_hi⟩] with p ⟨_, hs_lo, hs_hi⟩
  dsimp only [g]
  by_cases hs1 : p.2 ≤ (m : ℝ) + 1
  · simp only [hs1, ↓reduceIte]
    exact (unitToRoofTime_eq_of_mem_Icc γ p.1 m hs_lo.le hs1).symm
  · push Not at hs1; simp only [show ¬ (p.2 ≤ (m : ℝ) + 1) by linarith, ↓reduceIte]
    have h1 : ((m + 1 : ℤ) : ℝ) ≤ p.2 := by push_cast; linarith
    have h2 : p.2 ≤ ((m + 1 : ℤ) : ℝ) + 1 := by push_cast; linarith
    rw [unitToRoofTime_eq_of_mem_Icc γ p.1 (m + 1) h1 h2]; push_cast; ring

/-- Joint continuity of `(x, t) ↦ roofToUnitTime γ x t` when $\gamma$ is continuous and bounded
below by $c > 0$. -/
theorem continuous_roofToUnitTime {γ : PuncturedBase → ℝ} (hγ_cont : Continuous γ) {c : ℝ}
    (hc : 0 < c) (hγ_lb : ∀ x, c ≤ γ x) :
    Continuous (fun p : PuncturedBase × ℝ ↦ roofToUnitTime γ p.1 p.2) := by
  rw [continuous_iff_continuousAt]; rintro ⟨x₀, t₀⟩
  obtain ⟨k₀, hk1, hk2⟩ := (existsUnique_roofCocycle_interval hc hγ_lb x₀ t₀).exists
  let m : ℤ := k₀ - 1
  have hγ_pos : ∀ w, 0 < γ w := fun w ↦ hc.trans_le (hγ_lb w)
  have hm_lt : roofCocycle γ x₀ m < t₀ :=
    (strictMono_roofCocycle hγ_pos x₀ (by omega : m < k₀)).trans_le hk1
  have hm2_gt : t₀ < roofCocycle γ x₀ (m + 2) := by rwa [show m + 2 = k₀ + 1 by omega]
  let g : PuncturedBase × ℝ → ℝ := fun p ↦
    if p.2 ≤ roofCocycle γ p.1 (m + 1) then
      (m : ℝ) + (p.2 - roofCocycle γ p.1 m) / γ ((puncturedShift ^ m) p.1)
    else
      ((m + 1 : ℤ) : ℝ) +
        (p.2 - roofCocycle γ p.1 (m + 1)) / γ ((puncturedShift ^ (m + 1)) p.1)
  have hg_cont : Continuous g := by
    refine Continuous.if_le ?_ ?_ continuous_snd ((continuous_roofCocycle hγ_cont (m + 1)).comp
      continuous_fst) fun p hp ↦ ?_
    · exact continuous_const.add ((continuous_snd.sub
        ((continuous_roofCocycle hγ_cont m).comp continuous_fst)).div
        ((hγ_cont.comp (puncturedShift ^ m).continuous).comp continuous_fst)
        fun _ ↦ (hγ_pos _).ne')
    · exact continuous_const.add ((continuous_snd.sub
        ((continuous_roofCocycle hγ_cont (m + 1)).comp continuous_fst)).div
        ((hγ_cont.comp (puncturedShift ^ (m + 1)).continuous).comp continuous_fst)
        fun _ ↦ (hγ_pos _).ne')
    · rw [hp, roofCocycle_add_one, add_sub_cancel_left, div_self (hγ_pos _).ne', sub_self,
        zero_div, add_zero]; push_cast; ring
  let U : Set (PuncturedBase × ℝ) :=
    {p : PuncturedBase × ℝ | roofCocycle γ p.1 m < p.2 ∧ p.2 < roofCocycle γ p.1 (m + 2)}
  have hU_open : IsOpen U :=
    (isOpen_lt ((continuous_roofCocycle hγ_cont m).comp continuous_fst) continuous_snd).inter
      (isOpen_lt continuous_snd ((continuous_roofCocycle hγ_cont (m + 2)).comp continuous_fst))
  refine ContinuousAt.congr hg_cont.continuousAt ?_
  filter_upwards [hU_open.mem_nhds ⟨hm_lt, hm2_gt⟩] with p ⟨hp_lo, hp_hi⟩
  dsimp only [g]
  by_cases hp1 : p.2 ≤ roofCocycle γ p.1 (m + 1)
  · simp only [hp1, ↓reduceIte]
    exact (roofToUnitTime_eq_of_mem_Icc hc hγ_lb p.1 m hp_lo.le hp1).symm
  · push Not at hp1; simp only [show ¬ (p.2 ≤ roofCocycle γ p.1 (m + 1)) by linarith, ↓reduceIte]
    rw [show m + 2 = (m + 1) + 1 by omega] at hp_hi
    exact (roofToUnitTime_eq_of_mem_Icc hc hγ_lb p.1 (m + 1) hp1.le hp_hi.le).symm

private lemma isOpenQuotientMap_suspensionMk :
    IsOpenQuotientMap (fun p : PuncturedBase × ℝ ↦ puncturedShift.suspensionMk p.1 p.2) := by
  have h : (fun p : PuncturedBase × ℝ ↦ puncturedShift.suspensionMk p.1 p.2) =
      Quotient.mk puncturedShift.suspensionSetoid :=
    funext fun p ↦ Homeomorph.suspensionMk_def _ _ _
  rw [h]
  exact ⟨Quotient.mk_surjective, continuous_quotient_mk',
    puncturedShift.isOpenMap_quotientMk_suspension⟩

private noncomputable def unitToRoofMap (γ : PuncturedBase → ℝ) :
    puncturedShift.SuspensionSpace → PuncturedSuspension γ :=
  Quotient.lift (fun q ↦ roofMk γ q.1 (unitToRoofTime γ q.1 q.2)) fun q₁ q₂ hq ↦ by
    obtain ⟨k, hk1, hk2⟩ := Homeomorph.suspensionSetoid_rel_iff.mp hq
    exact roofMk_eq_iff.mpr ⟨-k, hk1, by rw [hk1, hk2, unitToRoofTime_shift]⟩

/-- Canonical homeomorphism `PuncturedSuspension γ ≃ₜ puncturedShift.SuspensionSpace` between the
punctured special flow space and the unit-roof suspension. -/
noncomputable def puncturedSuspensionEquivUnit (γ : PuncturedBase → ℝ) (hγ_cont : Continuous γ)
    {c : ℝ} (hc : 0 < c) (hγ_lb : ∀ x, c ≤ γ x) :
    PuncturedSuspension γ ≃ₜ puncturedShift.SuspensionSpace where
  toFun := Quotient.lift
    (fun p ↦ puncturedShift.suspensionMk p.1 (roofToUnitTime γ p.1 p.2)) fun p₁ p₂ hp ↦ by
      obtain ⟨k, hk1, hk2⟩ : ∃ k : ℤ, p₂.1 = (puncturedShift ^ k) p₁.1 ∧
          p₂.2 = p₁.2 - roofCocycle γ p₁.1 k := hp
      rw [Homeomorph.suspensionMk_eq_iff]
      refine ⟨-k, by simpa using hk1, ?_⟩
      rw [hk1, hk2, roofToUnitTime_shift hc hγ_lb]; push_cast; ring
  invFun := unitToRoofMap γ
  left_inv z := by
    induction z using Quotient.inductionOn with | h p =>
    change unitToRoofMap γ (puncturedShift.suspensionMk p.1 (roofToUnitTime γ p.1 p.2)) =
      roofMk γ p.1 p.2
    rw [Homeomorph.suspensionMk_def]
    change roofMk γ p.1 (unitToRoofTime γ p.1 (roofToUnitTime γ p.1 p.2)) = roofMk γ p.1 p.2
    rw [unitToRoofTime_roofToUnitTime hc hγ_lb]
  right_inv w := by
    induction w using Quotient.inductionOn with | h q =>
    rcases q with ⟨x, s⟩
    change puncturedShift.suspensionMk x (roofToUnitTime γ x (unitToRoofTime γ x s)) =
      Quotient.mk puncturedShift.suspensionSetoid (x, s)
    rw [roofToUnitTime_unitToRoofTime hc hγ_lb, Homeomorph.suspensionMk_def]
  continuous_toFun :=
    (isOpenQuotientMap_roofMk hγ_cont).continuous_comp_iff.mp <|
      isOpenQuotientMap_suspensionMk.continuous.comp
        (continuous_fst.prodMk (continuous_roofToUnitTime hγ_cont hc hγ_lb))
  continuous_invFun := by
    refine isOpenQuotientMap_suspensionMk.continuous_comp_iff.mp ?_
    have hcomp : (unitToRoofMap γ ∘ fun p : PuncturedBase × ℝ ↦
        puncturedShift.suspensionMk p.1 p.2) =
      fun p : PuncturedBase × ℝ ↦ roofMk γ p.1 (unitToRoofTime γ p.1 p.2) := by
      ext p; simp only [Homeomorph.suspensionMk_def]; rfl
    rw [hcomp]
    exact (continuous_roofMk γ).comp (continuous_fst.prodMk (continuous_unitToRoofTime hγ_cont))

/-- Action of `puncturedSuspensionEquivUnit` on `roofMk`. -/
@[simp, grind =]
theorem puncturedSuspensionEquivUnit_roofMk (γ : PuncturedBase → ℝ) (hγ_cont : Continuous γ)
    {c : ℝ} (hc : 0 < c) (hγ_lb : ∀ x, c ≤ γ x) (x : PuncturedBase) (t : ℝ) :
    puncturedSuspensionEquivUnit γ hγ_cont hc hγ_lb (roofMk γ x t) =
      puncturedShift.suspensionMk x (roofToUnitTime γ x t) := by
  dsimp only [puncturedSuspensionEquivUnit]; rfl

/-- Action of `(puncturedSuspensionEquivUnit).symm` on `suspensionMk`. -/
@[simp, grind =]
theorem puncturedSuspensionEquivUnit_symm_suspensionMk (γ : PuncturedBase → ℝ)
    (hγ_cont : Continuous γ) {c : ℝ} (hc : 0 < c) (hγ_lb : ∀ x, c ≤ γ x)
    (x : PuncturedBase) (s : ℝ) :
    (puncturedSuspensionEquivUnit γ hγ_cont hc hγ_lb).symm
        (puncturedShift.suspensionMk x s) =
      roofMk γ x (unitToRoofTime γ x s) := by
  change unitToRoofMap γ (puncturedShift.suspensionMk x s) = roofMk γ x (unitToRoofTime γ x s)
  rw [Homeomorph.suspensionMk_def]; rfl

/-- When $\gamma$ is continuous and bounded below by $c > 0$, `PuncturedSuspension γ` is
Hausdorff (`T2Space`). -/
theorem t2Space_puncturedSuspension {γ : PuncturedBase → ℝ} (hγ_cont : Continuous γ) {c : ℝ}
    (hc : 0 < c) (hγ_lb : ∀ x, c ≤ γ x) : T2Space (PuncturedSuspension γ) :=
  (puncturedSuspensionEquivUnit γ hγ_cont hc hγ_lb).isEmbedding.t2Space

end UnitSuspensionHomeomorphism

/-! ### 4. Compactified Flow $(A^\gamma, \xi^\gamma)$, Metrizability, and Weak Equivalence -/

section CompactifiedFlowAndWeakEquiv

/-- One-point compactification $A^\gamma = A_\star^\gamma \cup \{\ast\}$ of `PuncturedSuspension γ`.
-/
abbrev CompactifiedSuspension (γ : PuncturedBase → ℝ) : Type :=
  OnePoint (PuncturedSuspension γ)

/-- When $\gamma$ is continuous and bounded below by $c > 0$, `CompactifiedSuspension γ` is
Hausdorff (`T2Space`). -/
theorem t2Space_compactifiedSuspension {γ : PuncturedBase → ℝ} (hγ_cont : Continuous γ) {c : ℝ}
    (hc : 0 < c) (hγ_lb : ∀ x, c ≤ γ x) : T2Space (CompactifiedSuspension γ) := by
  let _ := instLocallyCompactSpacePuncturedSuspension hγ_cont
  let _ := t2Space_puncturedSuspension hγ_cont hc hγ_lb
  exact inferInstance

private noncomputable def unitSuspCompactSlab (m : ℕ) : Set puncturedShift.SuspensionSpace :=
  (fun p : PuncturedBase × ℝ ↦ puncturedShift.suspensionMk p.1 p.2) ''
    ({x : PuncturedBase | x.1 ∉ cylQ (m + 2)} ×ˢ Icc (-1 / 2 : ℝ) (3 / 2))

private noncomputable def unitSuspOpenSlab (m : ℕ) : Set puncturedShift.SuspensionSpace :=
  (fun p : PuncturedBase × ℝ ↦ puncturedShift.suspensionMk p.1 p.2) ''
    ({x : PuncturedBase | x.1 ∉ cylQ m} ×ˢ Ioo (-1 / 2 : ℝ) (3 / 2))

private lemma isCompact_unitSuspCompactSlab (m : ℕ) : IsCompact (unitSuspCompactSlab m) :=
  ((isCompact_notMem_cylQ_punctured (m + 2)).prod isCompact_Icc).image
    isOpenQuotientMap_suspensionMk.continuous

private lemma isClosed_unitSuspCompactSlab (m : ℕ) : IsClosed (unitSuspCompactSlab m) :=
  (isCompact_unitSuspCompactSlab m).isClosed

private lemma isOpen_unitSuspOpenSlab (m : ℕ) : IsOpen (unitSuspOpenSlab m) :=
  isOpenQuotientMap_suspensionMk.isOpenMap _ ((isOpen_notMem_cylQ_punctured m).prod isOpen_Ioo)

private lemma unitSuspOpenSlab_mono : Monotone unitSuspOpenSlab := fun _ _ hmn z hz ↦ by
  rcases hz with ⟨p, hp, rfl⟩
  exact ⟨p, ⟨fun hq ↦ hp.1 (cylQ_anti hmn hq), hp.2⟩, rfl⟩

private lemma iUnion_unitSuspOpenSlab_eq_univ : (⋃ m : ℕ, unitSuspOpenSlab m) = Set.univ := by
  refine Subset.antisymm (subset_univ _) fun z _ ↦ ?_
  obtain ⟨⟨x, u⟩, ⟨⟨hu0, hu1⟩, rfl⟩, _⟩ := puncturedShift.existsUnique_rep_Ico z
  have hx_nmem : ∃ m : ℕ, x.1 ∉ cylQ m := by
    by_contra! hall
    have hmem : x.1 ∈ ⋂ m : ℕ, cylQ m := mem_iInter.mpr hall
    rw [iInter_cylQ_eq, mem_singleton_iff] at hmem; exact x.2 hmem
  obtain ⟨m, hm⟩ := hx_nmem
  exact mem_iUnion.mpr ⟨m, ⟨(x, u), ⟨hm, by linarith, by linarith⟩, rfl⟩⟩

private lemma exists_subset_unitSuspCompactSlab {K : Set puncturedShift.SuspensionSpace}
    (hK : IsCompact K) : ∃ m : ℕ, K ⊆ unitSuspCompactSlab m := by
  have hcov : K ⊆ ⋃ m : ℕ, unitSuspOpenSlab m := iUnion_unitSuspOpenSlab_eq_univ ▸ subset_univ K
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover unitSuspOpenSlab isOpen_unitSuspOpenSlab hcov
  let m : ℕ := s.sup id
  refine ⟨m, hs.trans (iUnion₂_subset fun i hi ↦ ?_)⟩
  refine (unitSuspOpenSlab_mono (Finset.le_sup (f := id) hi)).trans fun z hz ↦ ?_
  rcases hz with ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
  exact ⟨(x, t), ⟨fun hq ↦ hx (cylQ_anti (by omega : m ≤ m + 2) hq), ht.1.le, ht.2.le⟩, rfl⟩

private lemma suspensionMk_notMem_unitSuspCompactSlab {m : ℕ} {x : PuncturedBase}
    (hx : x.1 ∈ cylQ (m + 3)) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    puncturedShift.suspensionMk x u ∉ unitSuspCompactSlab m := by
  rintro ⟨⟨y, t⟩, ⟨hy, ht1, ht2⟩, heq⟩
  obtain ⟨k, hky, hkt⟩ := Homeomorph.suspensionMk_eq_iff.mp heq.symm
  have hk_range : k = -1 ∨ k = 0 ∨ k = 1 := by
    have h1 : (-2 : ℤ) < k := by exact_mod_cast (by norm_num; linarith : ((-2 : ℤ) : ℝ) < k)
    have h2 : k < (2 : ℤ) := by exact_mod_cast (by norm_num; linarith : (k : ℝ) < (2 : ℤ))
    omega
  apply hy
  rcases hk_range with rfl | rfl | rfl
  · rw [hky, neg_neg, zpow_one, puncturedShift_apply]
    exact puncturedShift_mapsTo_cylQ hx
  · rw [hky, neg_zero, zpow_zero, Homeomorph.one_apply]
    exact cylQ_anti (by omega : m + 2 ≤ m + 3) hx
  · rw [hky, zpow_neg_one, show puncturedShift⁻¹ = puncturedShift.symm from rfl,
      puncturedShift_symm_apply]
    exact puncturedShift_symm_mapsTo_cylQ hx

/-- `OnePoint puncturedShift.SuspensionSpace` is second-countable. -/
theorem secondCountableTopology_onePoint_suspensionSpace :
    SecondCountableTopology (OnePoint puncturedShift.SuspensionSpace) := by
  let _ : SecondCountableTopology puncturedShift.SuspensionSpace :=
    isOpenQuotientMap_suspensionMk.secondCountableTopology
  let B₁ := TopologicalSpace.countableBasis puncturedShift.SuspensionSpace
  let hB₁_cnt := TopologicalSpace.countable_countableBasis puncturedShift.SuspensionSpace
  let hB₁_basis := TopologicalSpace.isBasis_countableBasis puncturedShift.SuspensionSpace
  let V : ℕ → Set (OnePoint puncturedShift.SuspensionSpace) :=
    fun m ↦ ((↑) '' unitSuspCompactSlab m : Set (OnePoint puncturedShift.SuspensionSpace))ᶜ
  let B : Set (Set (OnePoint puncturedShift.SuspensionSpace)) :=
    (fun s : Set puncturedShift.SuspensionSpace ↦ ((↑) '' s)) '' B₁ ∪ Set.range V
  have hB_basis : TopologicalSpace.IsTopologicalBasis B := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds (fun u hu ↦ ?_) ?_
    · rcases hu with ⟨s, hs, rfl⟩ | ⟨m, rfl⟩
      · exact OnePoint.isOpen_image_coe.mpr (hB₁_basis.isOpen hs)
      · exact OnePoint.isOpen_compl_image_coe.mpr
          ⟨isClosed_unitSuspCompactSlab m, isCompact_unitSuspCompactSlab m⟩
    · intro z U hz hU
      induction z using OnePoint.rec with
      | infty =>
        have hK := (OnePoint.isOpen_iff_of_mem hz).mp hU
        obtain ⟨m, hm⟩ := exists_subset_unitSuspCompactSlab hK.2
        refine ⟨V m, Or.inr ⟨m, rfl⟩, mem_compl OnePoint.infty_notMem_image_coe, fun w hw ↦ ?_⟩
        induction w using OnePoint.rec with
        | infty => exact hz
        | coe y => by_contra hyU; exact hw ⟨y, hm hyU, rfl⟩
      | coe w =>
        obtain ⟨s, hsB, hws, hsU⟩ := hB₁_basis.exists_subset_of_mem_open (a := w) hz
          (hU.preimage OnePoint.continuous_coe)
        exact ⟨(↑) '' s, Or.inl ⟨s, hsB, rfl⟩, mem_image_of_mem _ hws, image_subset_iff.mpr hsU⟩
  exact hB_basis.secondCountableTopology ((hB₁_cnt.image _).union (Set.countable_range V))

/-- When $\gamma$ is continuous and bounded below by $c > 0$, `CompactifiedSuspension γ` is
second-countable. -/
theorem secondCountableTopology_compactifiedSuspension {γ : PuncturedBase → ℝ}
    (hγ_cont : Continuous γ) {c : ℝ} (hc : 0 < c) (hγ_lb : ∀ x, c ≤ γ x) :
    SecondCountableTopology (CompactifiedSuspension γ) := by
  let _ := secondCountableTopology_onePoint_suspensionSpace
  exact (puncturedSuspensionEquivUnit γ hγ_cont hc hγ_lb).onePointCongr.isEmbedding
    |>.secondCountableTopology

/-- When $\gamma$ is continuous and bounded below by $c > 0$, `CompactifiedSuspension γ` is
metrizable. -/
theorem metrizableSpace_compactifiedSuspension {γ : PuncturedBase → ℝ}
    (hγ_cont : Continuous γ) {c : ℝ} (hc : 0 < c) (hγ_lb : ∀ x, c ≤ γ x) :
    TopologicalSpace.MetrizableSpace (CompactifiedSuspension γ) := by
  let _ := instLocallyCompactSpacePuncturedSuspension hγ_cont
  let _ := t2Space_puncturedSuspension hγ_cont hc hγ_lb
  let _ := secondCountableTopology_compactifiedSuspension hγ_cont hc hγ_lb
  exact inferInstance

/-- Any compact subset $K \subseteq A_\star^\gamma$ is disjoint from the image of
$Q_M \times [0, \gamma(x))$ for $M$ sufficiently large. -/
theorem exists_cylQ_disjoint_of_isCompact {γ : PuncturedBase → ℝ} (hγ_cont : Continuous γ)
    {c : ℝ} (hc : 0 < c) (hγ_lb : ∀ x, c ≤ γ x) {K : Set (PuncturedSuspension γ)}
    (hK : IsCompact K) :
    ∃ M : ℕ, ∀ x : PuncturedBase, x.1 ∈ cylQ M →
      ∀ t : ℝ, 0 ≤ t → t < γ x → roofMk γ x t ∉ K := by
  let e := puncturedSuspensionEquivUnit γ hγ_cont hc hγ_lb
  obtain ⟨m, hm⟩ := exists_subset_unitSuspCompactSlab (hK.image e.continuous)
  refine ⟨m + 3, fun x hx t ht0 htγ hmem ↦ ?_⟩
  have he_mem : puncturedSuspensionEquivUnit γ hγ_cont hc hγ_lb (roofMk γ x t) ∈
      unitSuspCompactSlab m := hm ⟨roofMk γ x t, hmem, rfl⟩
  rw [puncturedSuspensionEquivUnit_roofMk] at he_mem
  have hu0 : 0 ≤ roofToUnitTime γ x t := by
    rw [roofToUnitTime_of_mem_Ico hc hγ_lb x ht0 htγ]
    exact div_nonneg ht0 (hc.trans_le (hγ_lb x)).le
  have hu1 : roofToUnitTime γ x t < 1 := by
    rw [roofToUnitTime_of_mem_Ico hc hγ_lb x ht0 htγ, div_lt_one (hc.trans_le (hγ_lb x))]
    exact htγ
  exact suspensionMk_notMem_unitSuspCompactSlab hx hu0 hu1 he_mem

/-- For any neighborhood $W$ of $\infty$ in `CompactifiedSuspension γ`, there exists $M \in
\mathbb{N}$ such that `(roofMk γ x t : CompactifiedSuspension γ) ∈ W` whenever $x \in Q_M$ and
$0 \le t < \gamma(x)$. -/
theorem exists_cylQ_mapsTo_nhds_infty {γ : PuncturedBase → ℝ} (hγ_cont : Continuous γ)
    {c : ℝ} (hc : 0 < c) (hγ_lb : ∀ x, c ≤ γ x) {W : Set (CompactifiedSuspension γ)}
    (hW : W ∈ 𝓝 (∞ : CompactifiedSuspension γ)) :
    ∃ M : ℕ, ∀ x : PuncturedBase, x.1 ∈ cylQ M →
      ∀ t : ℝ, 0 ≤ t → t < γ x → (roofMk γ x t : CompactifiedSuspension γ) ∈ W := by
  obtain ⟨K, ⟨_, hK_comp⟩, hKW⟩ := OnePoint.hasBasis_nhds_infty.mem_iff.mp hW
  obtain ⟨M, hM⟩ := exists_cylQ_disjoint_of_isCompact hγ_cont hc hγ_lb hK_comp
  exact ⟨M, fun x hx t ht0 htγ ↦ hKW (Or.inl ⟨roofMk γ x t, hM x hx t ht0 htγ, rfl⟩)⟩

/-- Continuous extension $\xi^\gamma$ of `puncturedFlow γ` to `CompactifiedSuspension γ` fixing
$\infty$. -/
noncomputable def compactifiedFlow (γ : PuncturedBase → ℝ) (hγ_cont : Continuous γ) {c : ℝ}
    (hc : 0 < c) (hγ_lb : ∀ x, c ≤ γ x) : Flow ℝ (CompactifiedSuspension γ) where
  toFun r := OnePoint.map (puncturedFlow γ hγ_cont r)
  cont' := by
    let ϕ := puncturedFlow γ hγ_cont
    let _ := t2Space_puncturedSuspension hγ_cont hc hγ_lb
    rw [continuous_iff_continuousAt]; rintro ⟨r₀, z₀⟩
    induction z₀ using OnePoint.rec with
    | infty =>
      change Tendsto (fun p : ℝ × CompactifiedSuspension γ ↦ OnePoint.map (ϕ p.1) p.2)
        (𝓝 (r₀, ∞)) (𝓝 (OnePoint.map (ϕ r₀) ∞))
      rw [OnePoint.map_infty, nhds_prod_eq]
      refine Filter.tendsto_iff_forall_eventually_mem.mpr fun W hW ↦ ?_
      obtain ⟨K, ⟨_, hK_comp⟩, hKW⟩ := OnePoint.hasBasis_nhds_infty.mem_iff.mp hW
      let K' : Set (PuncturedSuspension γ) :=
        (fun q : ℝ × PuncturedSuspension γ ↦ ϕ q.1 q.2) '' (Icc (-r₀ - 1) (-r₀ + 1) ×ˢ K)
      have hK'_comp : IsCompact K' :=
        (isCompact_Icc.prod hK_comp).image (ϕ.continuous continuous_fst continuous_snd)
      let V : Set (CompactifiedSuspension γ) := ((↑) '' (K')ᶜ : Set _) ∪ {∞}
      have hV_nhds : V ∈ 𝓝 (∞ : CompactifiedSuspension γ) :=
        OnePoint.hasBasis_nhds_infty.mem_of_mem ⟨hK'_comp.isClosed, hK'_comp⟩
      filter_upwards [Filter.prod_mem_prod (isOpen_Ioo.mem_nhds
        (⟨by linarith, by linarith⟩ : r₀ ∈ Ioo (r₀ - 1) (r₀ + 1))) hV_nhds]
        with ⟨r, z⟩ ⟨hr, hz⟩
      induction z using OnePoint.rec with
      | infty => exact hKW (Or.inr rfl)
      | coe w =>
        rw [OnePoint.map_some]; refine hKW (Or.inl ⟨ϕ r w, fun hmem ↦ ?_, rfl⟩)
        have hwK' : w ∈ K' := ⟨(-r, ϕ r w), ⟨⟨by linarith [hr.1, hr.2], by linarith [hr.1, hr.2]⟩,
          hmem⟩, by simp [ϕ]⟩
        rcases hz with ⟨w', hw'c, heqw⟩ | hinf
        · exact hw'c (OnePoint.coe_injective heqw ▸ hwK')
        · exact OnePoint.coe_ne_infty _ hinf
    | coe w₀ =>
      have hcont : ContinuousAt
          (fun p : ℝ × PuncturedSuspension γ ↦ (ϕ p.1 p.2 : CompactifiedSuspension γ))
          (r₀, w₀) :=
        (OnePoint.continuous_coe.comp (ϕ.continuous continuous_fst continuous_snd)).continuousAt
      have hEmb : Topology.IsOpenEmbedding
          (Prod.map (@id ℝ) ((↑) : PuncturedSuspension γ → CompactifiedSuspension γ)) :=
        Topology.IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe
      exact (hEmb.continuousAt_iff
        (g := fun p : ℝ × CompactifiedSuspension γ ↦ OnePoint.map (ϕ p.1) p.2)).mp hcont
  map_add' r₁ r₂ z := by
    induction z using OnePoint.rec with
    | infty => simp
    | coe w => simp [Flow.map_add]
  map_zero' z := by
    induction z using OnePoint.rec with
    | infty => simp
    | coe w => simp

/-- `compactifiedFlow` fixes the point at infinity `∞`. -/
@[simp, grind =]
theorem compactifiedFlow_infty (γ : PuncturedBase → ℝ) (hγ_cont : Continuous γ) {c : ℝ}
    (hc : 0 < c) (hγ_lb : ∀ x, c ≤ γ x) (r : ℝ) :
    compactifiedFlow γ hγ_cont hc hγ_lb r ∞ = ∞ := by rfl

/-- Action of `compactifiedFlow` on points of `PuncturedSuspension γ`. -/
@[simp, grind =]
theorem compactifiedFlow_coe (γ : PuncturedBase → ℝ) (hγ_cont : Continuous γ) {c : ℝ}
    (hc : 0 < c) (hγ_lb : ∀ x, c ≤ γ x) (r : ℝ) (z : PuncturedSuspension γ) :
    compactifiedFlow γ hγ_cont hc hγ_lb r (z : CompactifiedSuspension γ) =
      (puncturedFlow γ hγ_cont r z : CompactifiedSuspension γ) := by rfl

/-- Canonical homeomorphism `CompactifiedSuspension γ₁ ≃ₜ CompactifiedSuspension γ₂` induced by
piecewise-linear orbit reparametrization through the unit-roof suspension. -/
noncomputable def compactifiedWeakEquiv (γ₁ γ₂ : PuncturedBase → ℝ)
    (hγ₁_cont : Continuous γ₁) {c₁ : ℝ} (hc₁ : 0 < c₁) (hγ₁_lb : ∀ x, c₁ ≤ γ₁ x)
    (hγ₂_cont : Continuous γ₂) {c₂ : ℝ} (hc₂ : 0 < c₂) (hγ₂_lb : ∀ x, c₂ ≤ γ₂ x) :
    CompactifiedSuspension γ₁ ≃ₜ CompactifiedSuspension γ₂ :=
  Homeomorph.onePointCongr
    ((puncturedSuspensionEquivUnit γ₁ hγ₁_cont hc₁ hγ₁_lb).trans
      (puncturedSuspensionEquivUnit γ₂ hγ₂_cont hc₂ hγ₂_lb).symm)

/-- `compactifiedWeakEquiv` fixes `∞`. -/
@[simp, grind =]
theorem compactifiedWeakEquiv_infty (γ₁ γ₂ : PuncturedBase → ℝ)
    (hγ₁_cont : Continuous γ₁) {c₁ : ℝ} (hc₁ : 0 < c₁) (hγ₁_lb : ∀ x, c₁ ≤ γ₁ x)
    (hγ₂_cont : Continuous γ₂) {c₂ : ℝ} (hc₂ : 0 < c₂) (hγ₂_lb : ∀ x, c₂ ≤ γ₂ x) :
    compactifiedWeakEquiv γ₁ γ₂ hγ₁_cont hc₁ hγ₁_lb hγ₂_cont hc₂ hγ₂_lb ∞ = ∞ := by rfl

/-- Action of `compactifiedWeakEquiv` on quotient classes `roofMk γ₁ x u`. -/
@[simp, grind =]
theorem compactifiedWeakEquiv_roofMk (γ₁ γ₂ : PuncturedBase → ℝ)
    (hγ₁_cont : Continuous γ₁) {c₁ : ℝ} (hc₁ : 0 < c₁) (hγ₁_lb : ∀ x, c₁ ≤ γ₁ x)
    (hγ₂_cont : Continuous γ₂) {c₂ : ℝ} (hc₂ : 0 < c₂) (hγ₂_lb : ∀ x, c₂ ≤ γ₂ x)
    (x : PuncturedBase) (u : ℝ) :
    compactifiedWeakEquiv γ₁ γ₂ hγ₁_cont hc₁ hγ₁_lb hγ₂_cont hc₂ hγ₂_lb
        (roofMk γ₁ x u : CompactifiedSuspension γ₁) =
      (roofMk γ₂ x (unitToRoofTime γ₂ x (roofToUnitTime γ₁ x u)) :
        CompactifiedSuspension γ₂) := by
  simp [compactifiedWeakEquiv]

/-- `compactifiedWeakEquiv` is an orientation-preserving flow equivalence between
`compactifiedFlow γ₁` and `compactifiedFlow γ₂`. -/
theorem isFlowEquivalence_compactifiedWeakEquiv (γ₁ γ₂ : PuncturedBase → ℝ)
    (hγ₁_cont : Continuous γ₁) {c₁ : ℝ} (hc₁ : 0 < c₁) (hγ₁_lb : ∀ x, c₁ ≤ γ₁ x)
    (hγ₂_cont : Continuous γ₂) {c₂ : ℝ} (hc₂ : 0 < c₂) (hγ₂_lb : ∀ x, c₂ ≤ γ₂ x) :
    Flow.IsFlowEquivalence
      (compactifiedWeakEquiv γ₁ γ₂ hγ₁_cont hc₁ hγ₁_lb hγ₂_cont hc₂ hγ₂_lb)
      (compactifiedFlow γ₁ hγ₁_cont hc₁ hγ₁_lb)
      (compactifiedFlow γ₂ hγ₂_cont hc₂ hγ₂_lb) := by
  classical
  let rep : PuncturedSuspension γ₁ → PuncturedBase × ℝ := fun z ↦ (roofMk_surjective γ₁ z).choose
  have hrep : ∀ z : PuncturedSuspension γ₁, roofMk γ₁ (rep z).1 (rep z).2 = z := fun z ↦
    (roofMk_surjective γ₁ z).choose_spec
  let ρ : ℝ → CompactifiedSuspension γ₁ → ℝ := fun t z ↦
    z.elim t fun w ↦
      unitToRoofTime γ₂ (rep w).1 (roofToUnitTime γ₁ (rep w).1 ((rep w).2 + t)) -
        unitToRoofTime γ₂ (rep w).1 (roofToUnitTime γ₁ (rep w).1 (rep w).2)
  refine ⟨ρ, fun z ↦ ?_, fun z ↦ ?_, fun t z ↦ ?_⟩
  · induction z using OnePoint.rec with
    | infty => intro _ _ h; simpa [ρ] using h
    | coe w =>
      intro a b hlt; dsimp only [ρ, OnePoint.elim_some]
      have hab : (rep w).2 + a < (rep w).2 + b := by linarith
      have h1 := strictMono_unitToRoofTime hc₂ hγ₂_lb (rep w).1
        (strictMono_roofToUnitTime hc₁ hγ₁_lb (rep w).1 hab)
      linarith
  · induction z using OnePoint.rec with
    | infty => intro y; exact ⟨y, by simp [ρ]⟩
    | coe w =>
      intro s
      obtain ⟨r, hr⟩ := (surjective_unitToRoofTime hc₂ hγ₂_lb (rep w).1).comp
        (surjective_roofToUnitTime hc₁ hγ₁_lb (rep w).1)
        (s + unitToRoofTime γ₂ (rep w).1 (roofToUnitTime γ₁ (rep w).1 (rep w).2))
      refine ⟨r - (rep w).2, ?_⟩
      dsimp only [ρ, OnePoint.elim_some]; rw [add_sub_cancel]
      dsimp only [Function.comp_apply] at hr; rw [hr]; ring
  · induction z using OnePoint.rec with
    | infty => simp [ρ]
    | coe w =>
      dsimp only [ρ, OnePoint.elim_some]
      let x := (rep w).1
      let u := (rep w).2
      have hw : w = roofMk γ₁ x u := (hrep w).symm
      calc compactifiedWeakEquiv γ₁ γ₂ hγ₁_cont hc₁ hγ₁_lb hγ₂_cont hc₂ hγ₂_lb
            (compactifiedFlow γ₁ hγ₁_cont hc₁ hγ₁_lb t (w : CompactifiedSuspension γ₁))
          = (roofMk γ₂ x (unitToRoofTime γ₂ x (roofToUnitTime γ₁ x (u + t))) :
              CompactifiedSuspension γ₂) := by rw [hw]; simp
        _ = compactifiedFlow γ₂ hγ₂_cont hc₂ hγ₂_lb
              (unitToRoofTime γ₂ x (roofToUnitTime γ₁ x (u + t)) -
                unitToRoofTime γ₂ x (roofToUnitTime γ₁ x u))
              (compactifiedWeakEquiv γ₁ γ₂ hγ₁_cont hc₁ hγ₁_lb hγ₂_cont hc₂ hγ₂_lb
                (w : CompactifiedSuspension γ₁)) := by
            rw [hw]
            simp only [compactifiedWeakEquiv_roofMk, compactifiedFlow_coe, puncturedFlow_roofMk]
            congr 2
            ring

/-- Any two continuous positively lower-bounded roof functions $\gamma_1, \gamma_2 : A_\star \to
(0, \infty)$ induce weakly equivalent flows $(A^{\gamma_1}, \xi^{\gamma_1})$ and
$(A^{\gamma_2}, \xi^{\gamma_2})$. -/
theorem areWeaklyEquivalent_compactifiedFlow (γ₁ γ₂ : PuncturedBase → ℝ)
    (hγ₁_cont : Continuous γ₁) {c₁ : ℝ} (hc₁ : 0 < c₁) (hγ₁_lb : ∀ x, c₁ ≤ γ₁ x)
    (hγ₂_cont : Continuous γ₂) {c₂ : ℝ} (hc₂ : 0 < c₂) (hγ₂_lb : ∀ x, c₂ ≤ γ₂ x) :
    AreWeaklyEquivalent
      (compactifiedFlow γ₁ hγ₁_cont hc₁ hγ₁_lb)
      (compactifiedFlow γ₂ hγ₂_cont hc₂ hγ₂_lb) :=
  ⟨compactifiedWeakEquiv γ₁ γ₂ hγ₁_cont hc₁ hγ₁_lb hγ₂_cont hc₂ hγ₂_lb,
    isFlowEquivalence_compactifiedWeakEquiv γ₁ γ₂ hγ₁_cont hc₁ hγ₁_lb hγ₂_cont hc₂ hγ₂_lb⟩

end CompactifiedFlowAndWeakEquiv

end Papers.arxiv_2602_22643

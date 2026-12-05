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

public import PaperLib.GroupTheory.ElementOrderSum.Basic
public import PaperLib.GroupTheory.ElementOrderSum.Relative
public import PaperLib.GroupTheory.Subgroup.Isolated
public import TauCeti.RepresentationTheory.FrobeniusGroup.Basic

import Mathlib.Tactic.Positivity

/-!
# Core Relative Order Invariants, Equal Order Pairs, Camina Pairs, and Frobenius Kernels

Core definitions and foundational APIs for Marius Tărnăuceanu, *"Two new functions related to
the sum of element orders of a finite group"* (`arXiv:2608.10035`, 2026), built on canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_10035.relAvgElementOrder`,
  `Papers.arxiv_2608_10035.relQuadNormElementOrderSum`: the two relative order-sum functions
  $o(G, H) = \frac{\psi(G) - \psi(H)}{|G| - |H|}$ and
  $\psi''(G, H) = \frac{\psi(G) - \psi(H)}{|G|^2 - |H|^2}$ (evaluating to $0$ on infinite groups
  or at $H = \top$), together with `_def`, `_eq`, `_bot`, `_of_infinite`, positivity, and
  isomorphism invariance lemmas.
* `Papers.arxiv_2608_10035.IsEqualOrderPair`: equal order pairs $(G, H)$, meaning all
  elements of each coset $xH$ ($x \notin H$) have order $o(x)$.
* `Papers.arxiv_2608_10035.IsCaminaPair`: Camina pairs $(G, H)$, meaning $H$ is a proper
  nontrivial normal subgroup of $G$ such that every element of $xH$ ($x \notin H$) is conjugate
  to $x$.
* `Papers.arxiv_2608_10035.IsFrobeniusKernel`: $G$ is a Frobenius group with Frobenius kernel
  $H$, defined via `TauCeti.IsFrobeniusComplement` and `TauCeti.frobeniusKernel`, together with
  its fixed-point-free complement recognition lemma and the implications
  `IsFrobeniusKernel` → `IsCaminaPair` → `IsEqualOrderPair`.
* `Papers.arxiv_2608_10035.IsCyclicBreakingPoint`: breaking points in the poset of cyclic
  subgroups of $G$, plus the quotient-order isolation characterization
  `satisfiesQuotientOrderEq_iff_isIsolated`.

## Source correspondence

* `paper.tex` Section 1 (eqs. at lines 74, 90–91) and Section 2
  (eqs. (3)–(4), lines 148–157, 202–204).
-/

public section

namespace Papers.arxiv_2608_10035

/-! ### 1. Relative Average Order and Relative Quadratic-Normalized Sum -/

section RelativeFunctions

/-- The relative average element order
$o(G, H) = \frac{\psi(G) - \psi(H)}{|G| - |H|}$ of a finite group $G$ relative to a subgroup
$H \le G$ (taking the value $0$ if $G$ is infinite or $H = \top$). -/
noncomputable def relAvgElementOrder (G : Type*) [Group G] (H : Subgroup G) : ℚ :=
  @ite ℚ (Finite G) (Classical.propDecidable (Finite G))
    (((Monoid.elementOrderSum G : ℚ) - (Monoid.elementOrderSum H : ℚ)) /
      ((Nat.card G : ℚ) - (Nat.card H : ℚ)))
    0

/-- Definitional formula for `relAvgElementOrder`. -/
theorem relAvgElementOrder_def (G : Type*) [Group G] (H : Subgroup G) :
    relAvgElementOrder G H =
      @ite ℚ (Finite G) (Classical.propDecidable (Finite G))
        (((Monoid.elementOrderSum G : ℚ) - (Monoid.elementOrderSum H : ℚ)) /
          ((Nat.card G : ℚ) - (Nat.card H : ℚ)))
        0 := by
  rfl

/-- Evaluation formula for `relAvgElementOrder` on a finite group $G$. -/
theorem relAvgElementOrder_eq (G : Type*) [Group G] [Finite G] (H : Subgroup G) :
    relAvgElementOrder G H =
      ((Monoid.elementOrderSum G : ℚ) - (Monoid.elementOrderSum H : ℚ)) /
        ((Nat.card G : ℚ) - (Nat.card H : ℚ)) := by
  rw [relAvgElementOrder_def]
  simp [‹Finite G›]

/-- The relative quadratic-normalized element-order sum
$\psi''(G, H) = \frac{\psi(G) - \psi(H)}{|G|^2 - |H|^2}$ of a finite group $G$ relative to a
subgroup $H \le G$ (taking the value $0$ if $G$ is infinite or $H = \top$). -/
noncomputable def relQuadNormElementOrderSum (G : Type*) [Group G] (H : Subgroup G) : ℚ :=
  @ite ℚ (Finite G) (Classical.propDecidable (Finite G))
    (((Monoid.elementOrderSum G : ℚ) - (Monoid.elementOrderSum H : ℚ)) /
      (((Nat.card G : ℚ) ^ 2) - ((Nat.card H : ℚ) ^ 2)))
    0

/-- Definitional formula for `relQuadNormElementOrderSum`. -/
theorem relQuadNormElementOrderSum_def (G : Type*) [Group G] (H : Subgroup G) :
    relQuadNormElementOrderSum G H =
      @ite ℚ (Finite G) (Classical.propDecidable (Finite G))
        (((Monoid.elementOrderSum G : ℚ) - (Monoid.elementOrderSum H : ℚ)) /
          (((Nat.card G : ℚ) ^ 2) - ((Nat.card H : ℚ) ^ 2)))
        0 := by
  rfl

/-- Evaluation formula for `relQuadNormElementOrderSum` on a finite group $G$. -/
theorem relQuadNormElementOrderSum_eq (G : Type*) [Group G] [Finite G] (H : Subgroup G) :
    relQuadNormElementOrderSum G H =
      ((Monoid.elementOrderSum G : ℚ) - (Monoid.elementOrderSum H : ℚ)) /
        (((Nat.card G : ℚ) ^ 2) - ((Nat.card H : ℚ) ^ 2)) := by
  rw [relQuadNormElementOrderSum_def]
  simp [‹Finite G›]

/-- Specialization of `relAvgElementOrder` at the trivial subgroup $\bot$ on a finite group $G$:
$o(G, 1) = \frac{\psi(G) - 1}{|G| - 1}$. -/
@[simp, grind =]
theorem relAvgElementOrder_bot (G : Type*) [Group G] [Finite G] :
    relAvgElementOrder G (⊥ : Subgroup G) =
      ((Monoid.elementOrderSum G : ℚ) - 1) / ((Nat.card G : ℚ) - 1) := by
  rw [relAvgElementOrder_eq, Monoid.elementOrderSum_bot, Subgroup.card_bot]
  norm_num

/-- Specialization of `relQuadNormElementOrderSum` at the trivial subgroup $\bot$ on a finite
group $G$: $\psi''(G, 1) = \frac{\psi(G) - 1}{|G|^2 - 1}$. -/
@[simp, grind =]
theorem relQuadNormElementOrderSum_bot (G : Type*) [Group G] [Finite G] :
    relQuadNormElementOrderSum G (⊥ : Subgroup G) =
      ((Monoid.elementOrderSum G : ℚ) - 1) / (((Nat.card G : ℚ) ^ 2) - 1) := by
  rw [relQuadNormElementOrderSum_eq, Monoid.elementOrderSum_bot, Subgroup.card_bot]
  norm_num

/-- On an infinite group $G$, `relAvgElementOrder G H = 0`. -/
@[simp, grind =]
theorem relAvgElementOrder_of_infinite (G : Type*) [Group G] [Infinite G] (H : Subgroup G) :
    relAvgElementOrder G H = 0 := by
  rw [relAvgElementOrder_def]
  simp [not_finite_iff_infinite.mpr ‹Infinite G›]

/-- On an infinite group $G$, `relQuadNormElementOrderSum G H = 0`. -/
@[simp, grind =]
theorem relQuadNormElementOrderSum_of_infinite (G : Type*) [Group G] [Infinite G]
    (H : Subgroup G) : relQuadNormElementOrderSum G H = 0 := by
  rw [relQuadNormElementOrderSum_def]
  simp [not_finite_iff_infinite.mpr ‹Infinite G›]

/-- At the whole group $\top$, `relAvgElementOrder G ⊤ = 0`. -/
@[simp, grind =]
theorem relAvgElementOrder_top (G : Type*) [Group G] :
    relAvgElementOrder G (⊤ : Subgroup G) = 0 := by
  by_cases hG : Finite G
  · have hsum : Monoid.elementOrderSum (⊤ : Subgroup G) = Monoid.elementOrderSum G :=
      Monoid.elementOrderSum_congr Subgroup.topEquiv
    rw [relAvgElementOrder_eq, hsum, sub_self, zero_div]
  · have : Infinite G := not_finite_iff_infinite.mp hG
    exact relAvgElementOrder_of_infinite G ⊤

/-- At the whole group $\top$, `relQuadNormElementOrderSum G ⊤ = 0`. -/
@[simp, grind =]
theorem relQuadNormElementOrderSum_top (G : Type*) [Group G] :
    relQuadNormElementOrderSum G (⊤ : Subgroup G) = 0 := by
  by_cases hG : Finite G
  · have hsum : Monoid.elementOrderSum (⊤ : Subgroup G) = Monoid.elementOrderSum G :=
      Monoid.elementOrderSum_congr Subgroup.topEquiv
    rw [relQuadNormElementOrderSum_eq, hsum, sub_self, zero_div]
  · have : Infinite G := not_finite_iff_infinite.mp hG
    exact relQuadNormElementOrderSum_of_infinite G ⊤

section ImplicitGroup

variable {G : Type*} [Group G]

/-- For a proper subgroup $H < \top$ of a finite group $G$, $|H| < |G|$ so the denominator
$|G| - |H|$ is strictly positive. -/
theorem card_subgroup_lt_card [Finite G] {H : Subgroup G} (hH : H < ⊤) :
    Nat.card H < Nat.card G := by
  have hmul := H.card_mul_index
  have hidx : 1 < H.index := by
    have hpos : 0 < H.index := Nat.pos_of_ne_zero H.index_ne_zero_of_finite
    have hne1 : H.index ≠ 1 := fun h1 ↦ hH.ne (Subgroup.index_eq_one.mp h1)
    omega
  have hHpos : 0 < Nat.card H := Nat.card_pos
  nlinarith

/-- For a proper subgroup $H < \top$ of a finite group $G$, $\psi(H) < \psi(G)$. -/
theorem elementOrderSum_subgroup_lt [Finite G] {H : Subgroup G} (hH : H < ⊤) :
    Monoid.elementOrderSum H < Monoid.elementOrderSum G := by
  classical
  let _ := Fintype.ofFinite G
  rw [Monoid.elementOrderSum_eq_subgroup_add_sum_compl H]
  obtain ⟨x, hx⟩ : ∃ x : G, x ∉ H := by
    by_contra hall
    push Not at hall
    exact hH.ne (eq_top_iff.mpr fun y _ ↦ hall y)
  have hxpos : 0 < orderOf x := orderOf_pos x
  have hsumpos : 0 < ∑ y ∈ Finset.univ.filter (· ∉ H), orderOf y := by
    refine lt_of_lt_of_le hxpos ?_
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)
  omega

/-- For a proper subgroup $H < \top$ of a finite group $G$, `0 < relAvgElementOrder G H`. -/
theorem relAvgElementOrder_pos [Finite G] {H : Subgroup G} (hH : H < ⊤) :
    0 < relAvgElementOrder G H := by
  rw [relAvgElementOrder_eq]
  have hnum : (0 : ℚ) < (Monoid.elementOrderSum G : ℚ) - (Monoid.elementOrderSum H : ℚ) := by
    have := elementOrderSum_subgroup_lt hH
    exact sub_pos.mpr (Nat.cast_lt.mpr this)
  have hden : (0 : ℚ) < (Nat.card G : ℚ) - (Nat.card H : ℚ) := by
    have := card_subgroup_lt_card hH
    exact sub_pos.mpr (Nat.cast_lt.mpr this)
  exact div_pos hnum hden

/-- For a proper subgroup $H < \top$ of a finite group $G$,
`0 < relQuadNormElementOrderSum G H`. -/
theorem relQuadNormElementOrderSum_pos [Finite G] {H : Subgroup G} (hH : H < ⊤) :
    0 < relQuadNormElementOrderSum G H := by
  rw [relQuadNormElementOrderSum_eq]
  have hnum : (0 : ℚ) < (Monoid.elementOrderSum G : ℚ) - (Monoid.elementOrderSum H : ℚ) := by
    have := elementOrderSum_subgroup_lt hH
    exact sub_pos.mpr (Nat.cast_lt.mpr this)
  have hlt : Nat.card H < Nat.card G := card_subgroup_lt_card hH
  have hsq : (Nat.card H : ℚ) ^ 2 < (Nat.card G : ℚ) ^ 2 := by
    have h1 : (Nat.card H : ℚ) < (Nat.card G : ℚ) := Nat.cast_lt.mpr hlt
    have h0 : (0 : ℚ) ≤ Nat.card H := Nat.cast_nonneg _
    nlinarith
  exact div_pos hnum (sub_pos.mpr hsq)

/-- Group isomorphism invariance for `relAvgElementOrder`. -/
@[simp, grind =]
theorem relAvgElementOrder_map_mulEquiv {G' : Type*} [Group G'] (e : G ≃* G') (H : Subgroup G) :
    relAvgElementOrder G' (H.map (e : G →* G')) = relAvgElementOrder G H := by
  by_cases hG : Finite G
  · have : Finite G' := Finite.of_equiv G e.toEquiv
    rw [relAvgElementOrder_eq, relAvgElementOrder_eq, Monoid.elementOrderSum_congr e.symm,
      Monoid.elementOrderSum_congr (Subgroup.equivMapOfInjective H (e : G →* G') e.injective).symm,
      Nat.card_congr e.toEquiv,
      Nat.card_congr (Subgroup.equivMapOfInjective H (e : G →* G') e.injective).toEquiv]
  · have : Infinite G := not_finite_iff_infinite.mp hG
    have : Infinite G' := (Equiv.infinite_iff e.toEquiv).mp inferInstance
    simp

/-- Group isomorphism invariance for `relQuadNormElementOrderSum`. -/
@[simp, grind =]
theorem relQuadNormElementOrderSum_map_mulEquiv {G' : Type*} [Group G']
    (e : G ≃* G') (H : Subgroup G) :
    relQuadNormElementOrderSum G' (H.map (e : G →* G')) = relQuadNormElementOrderSum G H := by
  by_cases hG : Finite G
  · have : Finite G' := Finite.of_equiv G e.toEquiv
    rw [relQuadNormElementOrderSum_eq, relQuadNormElementOrderSum_eq,
      Monoid.elementOrderSum_congr e.symm,
      Monoid.elementOrderSum_congr (Subgroup.equivMapOfInjective H (e : G →* G') e.injective).symm,
      Nat.card_congr e.toEquiv,
      Nat.card_congr (Subgroup.equivMapOfInjective H (e : G →* G') e.injective).toEquiv]
  · have : Infinite G := not_finite_iff_infinite.mp hG
    have : Infinite G' := (Equiv.infinite_iff e.toEquiv).mp inferInstance
    simp

end ImplicitGroup

end RelativeFunctions

/-! ### 2. Equal Order Pairs, Camina Pairs, Frobenius Kernels, and Breaking Points -/

section PairPredicates

variable {G : Type*} [Group G]

/-- A pair `(G, H)` is an **equal order pair** if for every $x \in G \setminus H$, every
element of the coset $xH$ has the same order as $x$. -/
def IsEqualOrderPair (H : Subgroup G) : Prop :=
  ∀ x : G, x ∉ H → ∀ h ∈ H, orderOf (x * h) = orderOf x

/-- Definitional unfolding for `IsEqualOrderPair`. -/
theorem isEqualOrderPair_def (H : Subgroup G) :
    IsEqualOrderPair H = (∀ x : G, x ∉ H → ∀ h ∈ H, orderOf (x * h) = orderOf x) := by
  rfl

/-- Characterization of `IsEqualOrderPair`. -/
@[simp, grind =]
theorem isEqualOrderPair_iff {H : Subgroup G} :
    IsEqualOrderPair H ↔ ∀ x : G, x ∉ H → ∀ h ∈ H, orderOf (x * h) = orderOf x := Iff.rfl

/-- Alternative characterization of `IsEqualOrderPair`: any two elements in the same coset
outside $H$ have equal order. -/
theorem isEqualOrderPair_iff_coset_eq {H : Subgroup G} :
    IsEqualOrderPair H ↔ ∀ x y : G, x ∉ H → x⁻¹ * y ∈ H → orderOf y = orderOf x := by
  refine ⟨fun hEO x y hx hxy ↦ ?_, fun h x hx k hk ↦ ?_⟩
  · have heq := hEO x hx (x⁻¹ * y) hxy
    rwa [mul_inv_cancel_left] at heq
  · exact h x (x * k) hx (by simpa using hk)

/-- Group isomorphism invariance for `IsEqualOrderPair`. -/
@[grind =]
theorem isEqualOrderPair_map_mulEquiv_iff {G' : Type*} [Group G'] (e : G ≃* G')
    {H : Subgroup G} :
    IsEqualOrderPair (H.map (e : G →* G')) ↔ IsEqualOrderPair H := by
  rw [isEqualOrderPair_iff, isEqualOrderPair_iff]
  refine ⟨fun h x hx k hk ↦ ?_, fun h y hy k' hk' ↦ ?_⟩
  · have hex : e x ∉ H.map (e : G →* G') := by
      rintro ⟨z, hz, hzx⟩
      exact hx (e.injective hzx ▸ hz)
    have hord := h (e x) hex (e k) (Subgroup.mem_map_of_mem _ hk)
    rwa [← map_mul, e.orderOf_eq, e.orderOf_eq] at hord
  · obtain ⟨x, rfl⟩ := e.surjective y
    obtain ⟨k, hk, rfl⟩ := Subgroup.mem_map.mp hk'
    have hx : x ∉ H := fun hxH ↦ hy (Subgroup.mem_map_of_mem _ hxH)
    have hord := h x hx k hk
    change orderOf (e x * e k) = orderOf (e x)
    rwa [← map_mul, e.orderOf_eq, e.orderOf_eq]

/-- A pair `(G, H)` is a **Camina pair** if $H$ is a proper nontrivial normal subgroup of $G$
such that for every $x \in G \setminus H$, every element of the coset $xH$ is conjugate to
$x$. -/
def IsCaminaPair (H : Subgroup G) : Prop :=
  H.Normal ∧ H ≠ ⊥ ∧ H ≠ ⊤ ∧ ∀ x : G, x ∉ H → ∀ h ∈ H, IsConj x (x * h)

/-- Definitional unfolding for `IsCaminaPair`. -/
theorem isCaminaPair_def (H : Subgroup G) :
    IsCaminaPair H =
      (H.Normal ∧ H ≠ ⊥ ∧ H ≠ ⊤ ∧ ∀ x : G, x ∉ H → ∀ h ∈ H, IsConj x (x * h)) := by
  rfl

/-- Characterization of `IsCaminaPair`. -/
@[simp, grind =]
theorem isCaminaPair_iff {H : Subgroup G} :
    IsCaminaPair H ↔
      H.Normal ∧ H ≠ ⊥ ∧ H ≠ ⊤ ∧ ∀ x : G, x ∉ H → ∀ h ∈ H, IsConj x (x * h) := Iff.rfl

/-- Every Camina pair is an equal order pair. -/
theorem IsCaminaPair.isEqualOrderPair {H : Subgroup G} (hC : IsCaminaPair H) :
    IsEqualOrderPair H := by
  intro x hx h hh
  obtain ⟨c, hc⟩ := isConj_iff.mp (hC.2.2.2 x hx h hh)
  rw [← hc]
  exact (MulAut.conj c).orderOf_eq x

/-- Group isomorphism invariance for `IsCaminaPair`. -/
@[grind =]
theorem isCaminaPair_map_mulEquiv_iff {G' : Type*} [Group G'] (e : G ≃* G')
    {H : Subgroup G} :
    IsCaminaPair (H.map (e : G →* G')) ↔ IsCaminaPair H := by
  rw [isCaminaPair_iff, isCaminaPair_iff]
  refine ⟨fun ⟨hN, hbot, htop, hc⟩ ↦ ⟨?_, ?_, ?_, ?_⟩,
    fun ⟨hN, hbot, htop, hc⟩ ↦ ⟨?_, ?_, ?_, ?_⟩⟩
  · have hmap := hN.comap (e : G →* G')
    rwa [Subgroup.comap_map_eq_self_of_injective e.injective] at hmap
  · intro h
    apply hbot
    rw [h, Subgroup.map_bot]
  · intro h
    apply htop
    rw [h, Subgroup.map_top_of_surjective _ e.surjective]
  · intro x hx k hk
    have hex : e x ∉ H.map (e : G →* G') := by
      rintro ⟨z, hz, hzx⟩
      exact hx (e.injective hzx ▸ hz)
    have hconj := hc (e x) hex (e k) (Subgroup.mem_map_of_mem _ hk)
    rw [← map_mul] at hconj
    obtain ⟨c, hc'⟩ := isConj_iff.mp hconj
    refine isConj_iff.mpr ⟨e.symm c, e.injective ?_⟩
    simpa [SemiconjBy] using hc'
  · exact Subgroup.Normal.map hN (e : G →* G') e.surjective
  · intro h
    apply hbot
    exact Subgroup.map_injective e.injective (h.trans (Subgroup.map_bot (e : G →* G')).symm)
  · intro h
    apply htop
    have htop' : H.map (e : G →* G') = (⊤ : Subgroup G).map (e : G →* G') := by
      rw [h, Subgroup.map_top_of_surjective _ e.surjective]
    exact Subgroup.map_injective e.injective htop'
  · intro y hy k' hk'
    obtain ⟨x, rfl⟩ := e.surjective y
    obtain ⟨k, hk, rfl⟩ := Subgroup.mem_map.mp hk'
    have hx : x ∉ H := fun hxH ↦ hy (Subgroup.mem_map_of_mem _ hxH)
    obtain ⟨c, hc'⟩ := isConj_iff.mp (hc x hx k hk)
    refine isConj_iff.mpr ⟨e c, ?_⟩
    simpa [SemiconjBy] using congrArg e hc'

/-- $G$ is a **Frobenius group with kernel $H$** if $G$ admits a Frobenius complement $K$
(`TauCeti.IsFrobeniusComplement K`) whose Frobenius kernel `TauCeti.frobeniusKernel K` equals
the carrier of $H$. -/
def IsFrobeniusKernel (H : Subgroup G) : Prop :=
  ∃ K : Subgroup G, TauCeti.IsFrobeniusComplement K ∧ (H : Set G) = TauCeti.frobeniusKernel K

/-- Definitional unfolding for `IsFrobeniusKernel`. -/
theorem isFrobeniusKernel_def (H : Subgroup G) :
    IsFrobeniusKernel H =
      (∃ K : Subgroup G,
        TauCeti.IsFrobeniusComplement K ∧ (H : Set G) = TauCeti.frobeniusKernel K) := by
  rfl

/-- Characterization of `IsFrobeniusKernel`. -/
@[simp, grind =]
theorem isFrobeniusKernel_iff {H : Subgroup G} :
    IsFrobeniusKernel H ↔
      ∃ K : Subgroup G,
        TauCeti.IsFrobeniusComplement K ∧ (H : Set G) = TauCeti.frobeniusKernel K := Iff.rfl

/-- On a finite group, a Frobenius kernel is a normal proper nontrivial subgroup. -/
theorem IsFrobeniusKernel.normal_ne_bot_ne_top [Finite G] {H : Subgroup G}
    (hF : IsFrobeniusKernel H) : H.Normal ∧ H ≠ ⊥ ∧ H ≠ ⊤ := by
  obtain ⟨K, hK, hHK⟩ := hF
  have heq : H = TauCeti.frobeniusKernelSubgroup hK.isTISubgroup :=
    SetLike.coe_injective (hHK.trans (TauCeti.coe_frobeniusKernelSubgroup hK.isTISubgroup).symm)
  subst heq
  exact ⟨TauCeti.frobeniusKernelSubgroup_normal hK.isTISubgroup,
    TauCeti.frobeniusKernelSubgroup_ne_bot hK.isTISubgroup hK.ne_top,
    TauCeti.frobeniusKernelSubgroup_ne_top hK.isTISubgroup hK.ne_bot⟩

/-- **Recognition of Frobenius kernels via fixed-point-free complements**: on a finite group $G$,
$H$ is the Frobenius kernel of a Frobenius complement $K$ if and only if $H$ is proper nontrivial
normal and admits a complement $K$ acting fixed-point-freely on $H \setminus \{1\}$ by
conjugation. -/
theorem isFrobeniusKernel_iff_exists_isComplement'_fixedPointFree [Finite G] {H : Subgroup G} :
    IsFrobeniusKernel H ↔
      H.Normal ∧ H ≠ ⊥ ∧ H ≠ ⊤ ∧
        ∃ K : Subgroup G, H.IsComplement' K ∧
          ∀ k ∈ K, k ≠ 1 → ∀ h ∈ H, h ≠ 1 → k * h * k⁻¹ ≠ h := by
  refine ⟨fun hF ↦ ?_, fun ⟨hN, hbot, htop, K, hNH, hfpf⟩ ↦ ?_⟩
  · obtain ⟨hN, hbot, htop⟩ := hF.normal_ne_bot_ne_top
    obtain ⟨K, hK, hHK⟩ := hF
    have heq : H = TauCeti.frobeniusKernelSubgroup hK.isTISubgroup :=
      SetLike.coe_injective (hHK.trans (TauCeti.coe_frobeniusKernelSubgroup hK.isTISubgroup).symm)
    refine ⟨hN, hbot, htop, K, heq ▸ TauCeti.frobeniusKernel_isComplement' hK.isTISubgroup,
      fun k hk hk1 h hh hh1 ↦ ?_⟩
    exact hK.isTISubgroup.conj_ne_self_of_mem_frobeniusKernel hk hk1 (hHK ▸ hh) hh1
  · have hKbot : K ≠ ⊥ := by
      intro hKb
      have hmul := hNH.index_eq_card
      rw [hKb, Subgroup.index_bot] at hmul
      exact htop (Subgroup.eq_top_of_card_eq H hmul.symm)
    have hKtop : K ≠ ⊤ := by
      intro hKt
      have hdisj := hNH.disjoint
      rw [hKt, disjoint_top] at hdisj
      exact hbot hdisj
    have hK : TauCeti.IsFrobeniusComplement K := by
      refine TauCeti.isFrobeniusComplement_of_isComplement'_of_fixedPointFree hNH hKbot hKtop ?_
      intro k hk h hfix
      by_contra h1
      have hfix' : (k : G) * (h : G) * (k : G)⁻¹ = (h : G) := by
        simpa [MulAut.conjNormal_apply] using congrArg Subtype.val hfix
      exact hfpf k.1 k.2 (fun hk1 ↦ hk (Subtype.ext hk1)) h.1 h.2
        (fun hh1 ↦ h1 (Subtype.ext hh1)) hfix'
    exact ⟨K, hK, hK.isTISubgroup.coe_eq_frobeniusKernel_of_isComplement' hNH⟩

/-- **Every finite Frobenius group is a Camina pair** with respect to its Frobenius kernel. -/
theorem IsFrobeniusKernel.isCaminaPair [Finite G] {H : Subgroup G} (hF : IsFrobeniusKernel H) :
    IsCaminaPair H := by
  classical
  obtain ⟨hN, hbot, htop⟩ := hF.normal_ne_bot_ne_top
  obtain ⟨K, hK, hHK⟩ := hF
  refine ⟨hN, hbot, htop, fun x hx h hh ↦ ?_⟩
  have hxnot : x ∉ TauCeti.frobeniusKernel K := by rwa [← hHK]
  obtain ⟨_, g, hgK⟩ := TauCeti.notMem_frobeniusKernel_iff.mp hxnot
  have hgK1 : g⁻¹ * x * g ≠ 1 := fun h1 ↦ hx (by
    have hx1 : x = 1 := by
      calc x = g * (g⁻¹ * x * g) * g⁻¹ := by group
        _ = 1 := by rw [h1, mul_one, mul_inv_cancel]
    exact hx1 ▸ H.one_mem)
  have hcent : ∀ y : G, y ∈ H → y * x * y⁻¹ = x → y = 1 := fun y hy hyx ↦ by
    by_contra hy1
    have hy' : g⁻¹ * y * g ∈ TauCeti.frobeniusKernel K := by
      rw [← hHK]
      have hrw : g⁻¹ * y * g = g⁻¹ * y * (g⁻¹)⁻¹ := by group
      rw [hrw]
      exact hN.conj_mem y hy g⁻¹
    have hy'1 : g⁻¹ * y * g ≠ 1 := fun h1 ↦ hy1 (by
      calc y = g * (g⁻¹ * y * g) * g⁻¹ := by group
        _ = 1 := by rw [h1, mul_one, mul_inv_cancel])
    have hyx_eq : x * y = y * x := by
      calc x * y = (y * x * y⁻¹) * y := by rw [hyx]
        _ = y * x := by group
    have hcomm : (g⁻¹ * x * g) * (g⁻¹ * y * g) * (g⁻¹ * x * g)⁻¹ = g⁻¹ * y * g := by
      calc (g⁻¹ * x * g) * (g⁻¹ * y * g) * (g⁻¹ * x * g)⁻¹
          = g⁻¹ * (x * y * x⁻¹) * g := by group
        _ = g⁻¹ * (y * x * x⁻¹) * g := by rw [hyx_eq]
        _ = g⁻¹ * y * g := by group
    exact hK.isTISubgroup.conj_ne_self_of_mem_frobeniusKernel hgK hgK1 hy' hy'1 hcomm
  let f : H → H := fun y ↦
    ⟨x⁻¹ * (y : G) * x * (y : G)⁻¹, by
      have hconj : x⁻¹ * (y : G) * x ∈ H := by
        have hrw : x⁻¹ * (y : G) * x = x⁻¹ * (y : G) * (x⁻¹)⁻¹ := by group
        rw [hrw]
        exact hN.conj_mem y y.2 x⁻¹
      exact H.mul_mem hconj (H.inv_mem y.2)⟩
  have hf_inj : Function.Injective f := by
    intro y₁ y₂ h12
    have h12v : x⁻¹ * (y₁ : G) * x * (y₁ : G)⁻¹ = x⁻¹ * (y₂ : G) * x * (y₂ : G)⁻¹ :=
      congrArg Subtype.val h12
    have hconj : ((y₂ : G)⁻¹ * (y₁ : G)) * x * ((y₂ : G)⁻¹ * (y₁ : G))⁻¹ = x := by
      have h21 : (y₂ : G)⁻¹ * (y₁ : G) * x = x * ((y₂ : G)⁻¹ * (y₁ : G)) := by
        calc (y₂ : G)⁻¹ * (y₁ : G) * x
            = (y₂ : G)⁻¹ * x * (x⁻¹ * (y₁ : G) * x * (y₁ : G)⁻¹) * (y₁ : G) := by group
          _ = (y₂ : G)⁻¹ * x * (x⁻¹ * (y₂ : G) * x * (y₂ : G)⁻¹) * (y₁ : G) := by rw [h12v]
          _ = x * ((y₂ : G)⁻¹ * (y₁ : G)) := by group
      rw [h21]
      group
    have h1eq := hcent ((y₂ : G)⁻¹ * (y₁ : G)) (H.mul_mem (H.inv_mem y₂.2) y₁.2) hconj
    exact Subtype.ext (eq_of_inv_mul_eq_one h1eq).symm
  obtain ⟨y, hy⟩ := Finite.surjective_of_injective hf_inj ⟨h, hh⟩
  refine isConj_iff.mpr ⟨(y : G), ?_⟩
  have hyv : x⁻¹ * (y : G) * x * (y : G)⁻¹ = h := congrArg Subtype.val hy
  calc (y : G) * x * (y : G)⁻¹ = x * (x⁻¹ * (y : G) * x * (y : G)⁻¹) := by group
    _ = x * h := by rw [hyv]

/-- **Quotient-order equality characterization (eq. (3))**: for a normal subgroup $H \unlhd G$,
$o(x) = o(xH)$ for all $x \in G \setminus H$ if and only if $H$ is an isolated subgroup of $G$.
-/
theorem satisfiesQuotientOrderEq_iff_isIsolated (H : Subgroup G) [H.Normal] :
    (∀ x : G, x ∉ H → orderOf x = orderOf (x : G ⧸ H)) ↔ H.IsIsolated := by
  rw [Subgroup.isIsolated_iff_inf_eq_bot_of_notMem]
  refine forall₂_congr fun x _ ↦ ?_
  rw [← Subgroup.relOrder_eq_orderOf_quotientMk H x, eq_comm, Subgroup.relOrder_eq_orderOf_iff]

/-- A subgroup $H \le G$ is a **breaking point in the poset of cyclic subgroups** if every
cyclic subgroup $X \le G$ satisfies $X \le H$ or $H \le X$. -/
def IsCyclicBreakingPoint (H : Subgroup G) : Prop :=
  ∀ x : G, Subgroup.zpowers x ≤ H ∨ H ≤ Subgroup.zpowers x

/-- Definitional unfolding for `IsCyclicBreakingPoint`. -/
theorem isCyclicBreakingPoint_def (H : Subgroup G) :
    IsCyclicBreakingPoint H = (∀ x : G, Subgroup.zpowers x ≤ H ∨ H ≤ Subgroup.zpowers x) := by
  rfl

/-- Characterization of `IsCyclicBreakingPoint` over all cyclic subgroups $X \le G$. -/
theorem isCyclicBreakingPoint_iff_isCyclic {H : Subgroup G} :
    IsCyclicBreakingPoint H ↔ ∀ X : Subgroup G, IsCyclic X → X ≤ H ∨ H ≤ X := by
  refine ⟨fun h X hX ↦ ?_, fun h x ↦ h (Subgroup.zpowers x) inferInstance⟩
  obtain ⟨⟨g, hg⟩, htop⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hX
  have hXeq : X = Subgroup.zpowers g := by
    ext y
    refine ⟨fun hy ↦ ?_, fun hy ↦ Subgroup.zpowers_le.mpr hg hy⟩
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (htop.symm ▸ Subgroup.mem_top (⟨y, hy⟩ : X))
    exact Subgroup.mem_zpowers_iff.mpr ⟨k, congrArg Subtype.val hk⟩
  simpa only [← hXeq] using h g

/-- Characterization of `IsCyclicBreakingPoint` in elementwise form. -/
theorem isCyclicBreakingPoint_iff_notMem_imp {H : Subgroup G} :
    IsCyclicBreakingPoint H ↔ ∀ x : G, x ∉ H → H ≤ Subgroup.zpowers x := by
  refine ⟨fun h x hx ↦ (h x).resolve_left fun hle ↦ hx (hle (Subgroup.mem_zpowers x)),
    fun h x ↦ ?_⟩
  by_cases hx : x ∈ H
  · exact Or.inl (Subgroup.zpowers_le.mpr hx)
  · exact Or.inr (h x hx)

end PairPredicates

end Papers.arxiv_2608_10035
end

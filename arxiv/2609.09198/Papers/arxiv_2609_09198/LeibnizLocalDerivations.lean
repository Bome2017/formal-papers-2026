module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyu Hao, Liangyun Chen, "Local derivations
   is a Lie algebra", arXiv:2609.09198, https://arxiv.org/abs/2609.09198. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_09198/README.md.
-/

public import Papers.arxiv_2609_09198.LocalDerivations
public import Papers.arxiv_2609_09198.LeibnizDefs

/-!
# Prederivations, $N$-Derivations, and Local Leibniz Derivations

Formalization of the prederivation, $f$-Leibniz, $N$-derivation, and local Leibniz derivation
applications in Remark 2.9 (L241, and L226–261) of Zeyu Hao and Liangyun Chen,
*Local derivations is a Lie algebra* (`arXiv:2609.09198`, Israel J. Math., 2026):
- Lie subalgebras and local Lie subalgebras of prederivations $\mathrm{PDer}(L)$, $f$-Leibniz
  derivations $\mathrm{LDer}_f(L)$, and $N$-derivations of Lie algebras, including the
  identification of prederivations with $3$-derivations;
- Lie subalgebras of local $f$-Leibniz, order-$n$ Leibniz, left Leibniz, and right Leibniz
  derivations of finite-dimensional complex nonassociative algebras.

All results in this file are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_09198.preLieDerLieSubalgebra`,
  `Papers.arxiv_2609_09198.localPreLieDerLieSubalgebra`,
  `Papers.arxiv_2609_09198.fNLieDerLieSubalgebra`,
  `Papers.arxiv_2609_09198.nLieDerLieSubalgebra`,
  `Papers.arxiv_2609_09198.localFNLieDerLieSubalgebra`,
  `Papers.arxiv_2609_09198.localNLieDerLieSubalgebra`,
  `Papers.arxiv_2609_09198.preLieDerLieSubalgebra_eq_nLieDerLieSubalgebra_three`
- `Papers.arxiv_2609_09198.localFLeibnizDerLieSubalgebra`,
  `Papers.arxiv_2609_09198.localLeibnizDerLieSubalgebra`,
  `Papers.arxiv_2609_09198.localLeftLeibnizDerLieSubalgebra`,
  `Papers.arxiv_2609_09198.localRightLeibnizDerLieSubalgebra`

## Source correspondence

- `Local_derivations_is_a_Lie_algebra_final.tex`
  (`arXiv:2609.09198`):
  - Remark 2.9 (unlabeled `\begin{rem}`, Section 2.2, L241 and L226–261) —
    `preLieDerLieSubalgebra`, `localPreLieDerLieSubalgebra`, `fNLieDerLieSubalgebra`,
    `nLieDerLieSubalgebra`, `localFNLieDerLieSubalgebra`, `localNLieDerLieSubalgebra`,
    `preLieDerLieSubalgebra_eq_nLieDerLieSubalgebra_three`, `localFLeibnizDerLieSubalgebra`,
    `localLeibnizDerLieSubalgebra`, `localLeftLeibnizDerLieSubalgebra`,
    `localRightLeibnizDerLieSubalgebra`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_09198

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Prederivations, $f$-Leibniz, and $N$-derivations of Lie algebras -/

section PreAndNLieDerivations

/-- The Lie subalgebra $\mathrm{PDer}(L) \subseteq \mathrm{End}_R(L)$ of prederivations
of a Lie algebra `L`. -/
def preLieDerLieSubalgebra (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] :
    LieSubalgebra R (Module.End R L) :=
  multilinearDerLieSubalgebra (fun _ : Unit ↦ lieTripleMultilinear R L)

/-- Underlying submodule of `preLieDerLieSubalgebra`. -/
theorem toSubmodule_preLieDerLieSubalgebra (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] :
    (preLieDerLieSubalgebra R L).toSubmodule = preLieDerSubmodule R L := by
  ext D
  simp only [LieSubalgebra.mem_toSubmodule, preLieDerLieSubalgebra,
    mem_multilinearDerLieSubalgebra_iff, mem_preLieDerSubmodule_iff, isPreLieDer_def]

/-- Membership characterization for `preLieDerLieSubalgebra`. -/
@[simp, grind =]
theorem mem_preLieDerLieSubalgebra_iff {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {D : Module.End R L} :
    D ∈ preLieDerLieSubalgebra R L ↔ IsPreLieDer R L D := by
  rw [← LieSubalgebra.mem_toSubmodule, toSubmodule_preLieDerLieSubalgebra,
    mem_preLieDerSubmodule_iff]

/-- The Lie subalgebra $\mathrm{Ref}_a(\mathrm{PDer}(L)) \subseteq \mathrm{End}_{\mathbb{C}}(L)$
of local prederivations of a finite-dimensional complex Lie algebra `L`. -/
def localPreLieDerLieSubalgebra (L : Type*) [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] : LieSubalgebra ℂ (Module.End ℂ L) :=
  reflexiveHullLieSubalgebra (preLieDerLieSubalgebra ℂ L)

/-- Underlying submodule of `localPreLieDerLieSubalgebra`. -/
theorem toSubmodule_localPreLieDerLieSubalgebra (L : Type*) [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] :
    (localPreLieDerLieSubalgebra L).toSubmodule =
      reflexiveHullSubmodule (preLieDerSubmodule ℂ L) := by
  rw [localPreLieDerLieSubalgebra, toSubmodule_reflexiveHullLieSubalgebra,
    toSubmodule_preLieDerLieSubalgebra]

/-- Membership characterization for `localPreLieDerLieSubalgebra`. -/
@[simp, grind =]
theorem mem_localPreLieDerLieSubalgebra_iff {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] {Δ : Module.End ℂ L} :
    Δ ∈ localPreLieDerLieSubalgebra L ↔
      Δ ∈ reflexiveHullSubmodule (preLieDerSubmodule ℂ L) := by
  rw [← LieSubalgebra.mem_toSubmodule, toSubmodule_localPreLieDerLieSubalgebra]

/-- The Lie subalgebra $\mathrm{LDer}_f(L) \subseteq \mathrm{End}_R(L)$ of $f$-Leibniz
derivations of a Lie algebra `L` for a bracket arrangement `f : BracketArrangement N`. -/
def fNLieDerLieSubalgebra (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
    {N : ℕ} (f : BracketArrangement N) : LieSubalgebra R (Module.End R L) :=
  fLeibnizDerLieSubalgebra R (CommutatorRing L) f

/-- Underlying submodule of `fNLieDerLieSubalgebra`. -/
theorem toSubmodule_fNLieDerLieSubalgebra (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
    {N : ℕ} (f : BracketArrangement N) :
    (fNLieDerLieSubalgebra R L f).toSubmodule = fLeibnizDerSubmodule R (CommutatorRing L) f := by
  rw [fNLieDerLieSubalgebra, NonAssocRing.toSubmodule_fLeibnizDerLieSubalgebra]

/-- Membership characterization for `fNLieDerLieSubalgebra`. -/
@[simp, grind =]
theorem mem_fNLieDerLieSubalgebra_iff {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {N : ℕ} {f : BracketArrangement N} {D : Module.End R L} :
    D ∈ fNLieDerLieSubalgebra R L f ↔ IsFLeibnizDer R (CommutatorRing L) f D := by
  rw [fNLieDerLieSubalgebra]
  exact NonAssocRing.mem_fLeibnizDerLieSubalgebra_iff

/-- The Lie subalgebra of $N$-derivations of a Lie algebra `L` (`N ≥ 1`, using the left-associated
bracket arrangement `leftArrangement hN`). -/
def nLieDerLieSubalgebra (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
    {N : ℕ} (hN : 1 ≤ N) : LieSubalgebra R (Module.End R L) :=
  leftLeibnizDerLieSubalgebra R (CommutatorRing L) hN

/-- Underlying submodule of `nLieDerLieSubalgebra`. -/
theorem toSubmodule_nLieDerLieSubalgebra (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
    {N : ℕ} (hN : 1 ≤ N) :
    (nLieDerLieSubalgebra R L hN).toSubmodule =
      leftLeibnizDerSubmodule R (CommutatorRing L) hN := by
  rw [nLieDerLieSubalgebra, NonAssocRing.toSubmodule_leftLeibnizDerLieSubalgebra]

/-- Membership characterization for `nLieDerLieSubalgebra`. -/
@[simp, grind =]
theorem mem_nLieDerLieSubalgebra_iff {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {N : ℕ} {hN : 1 ≤ N} {D : Module.End R L} :
    D ∈ nLieDerLieSubalgebra R L hN ↔
      IsFLeibnizDer R (CommutatorRing L) (leftArrangement hN) D := by
  rw [nLieDerLieSubalgebra]
  exact NonAssocRing.mem_leftLeibnizDerLieSubalgebra_iff

/-- The Lie subalgebra $\mathrm{Ref}_a(\mathrm{LDer}_f(L)) \subseteq \mathrm{End}_{\mathbb{C}}(L)$
of local $f$-Leibniz derivations of a finite-dimensional complex Lie algebra `L`. -/
def localFNLieDerLieSubalgebra (L : Type*) [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {N : ℕ} (f : BracketArrangement N) : LieSubalgebra ℂ (Module.End ℂ L) :=
  reflexiveHullLieSubalgebra (fNLieDerLieSubalgebra ℂ L f)

/-- Membership characterization for `localFNLieDerLieSubalgebra`. -/
@[simp, grind =]
theorem mem_localFNLieDerLieSubalgebra_iff {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] {N : ℕ} {f : BracketArrangement N} {Δ : Module.End ℂ L} :
    Δ ∈ localFNLieDerLieSubalgebra L f ↔
      Δ ∈ localFLeibnizDerSubmodule ℂ (CommutatorRing L) f := by
  rw [localFNLieDerLieSubalgebra, mem_reflexiveHullLieSubalgebra_iff,
    localFLeibnizDerSubmodule_def]
  constructor
  · intro h
    refine mem_reflexiveHullSubmodule_iff.mpr fun x ↦ ?_
    obtain ⟨D, hD, hx⟩ := mem_reflexiveHullSubmodule_iff.mp h x
    exact ⟨D, (mem_fLeibnizDerSubmodule_iff ℂ (CommutatorRing L) f).mpr
      (mem_fNLieDerLieSubalgebra_iff.mp hD), hx⟩
  · intro h
    refine mem_reflexiveHullSubmodule_iff.mpr fun x ↦ ?_
    obtain ⟨D, hD, hx⟩ := mem_reflexiveHullSubmodule_iff.mp h x
    exact ⟨D, mem_fNLieDerLieSubalgebra_iff.mpr
      ((mem_fLeibnizDerSubmodule_iff ℂ (CommutatorRing L) f).mp hD), hx⟩

/-- Underlying submodule of `localFNLieDerLieSubalgebra`. -/
theorem toSubmodule_localFNLieDerLieSubalgebra (L : Type*) [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] {N : ℕ} (f : BracketArrangement N) :
    (localFNLieDerLieSubalgebra L f).toSubmodule =
      localFLeibnizDerSubmodule ℂ (CommutatorRing L) f := by
  ext Δ
  rw [LieSubalgebra.mem_toSubmodule]
  exact mem_localFNLieDerLieSubalgebra_iff

/-- The Lie subalgebra of local $N$-derivations of a finite-dimensional complex Lie algebra `L`
for any fixed `N ≥ 2` (Remark 2.9, Lian–Chen 2016). -/
def localNLieDerLieSubalgebra (L : Type*) [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {N : ℕ} (hN : 2 ≤ N) : LieSubalgebra ℂ (Module.End ℂ L) :=
  reflexiveHullLieSubalgebra (nLieDerLieSubalgebra ℂ L (by omega : 1 ≤ N))

/-- Membership characterization for `localNLieDerLieSubalgebra`. -/
@[simp, grind =]
theorem mem_localNLieDerLieSubalgebra_iff {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] {N : ℕ} {hN : 2 ≤ N} {Δ : Module.End ℂ L} :
    Δ ∈ localNLieDerLieSubalgebra L hN ↔
      Δ ∈ localLeftLeibnizDerSubmodule ℂ (CommutatorRing L) (by omega : 1 ≤ N) := by
  rw [localNLieDerLieSubalgebra, mem_reflexiveHullLieSubalgebra_iff,
    localLeftLeibnizDerSubmodule_def, localFLeibnizDerSubmodule_def]
  constructor
  · intro h
    refine mem_reflexiveHullSubmodule_iff.mpr fun x ↦ ?_
    obtain ⟨D, hD, hx⟩ := mem_reflexiveHullSubmodule_iff.mp h x
    exact ⟨D, (mem_fLeibnizDerSubmodule_iff ℂ (CommutatorRing L) _).mpr
      (mem_nLieDerLieSubalgebra_iff.mp hD), hx⟩
  · intro h
    refine mem_reflexiveHullSubmodule_iff.mpr fun x ↦ ?_
    obtain ⟨D, hD, hx⟩ := mem_reflexiveHullSubmodule_iff.mp h x
    exact ⟨D, mem_nLieDerLieSubalgebra_iff.mpr
      ((mem_fLeibnizDerSubmodule_iff ℂ (CommutatorRing L) _).mp hD), hx⟩

/-- Underlying submodule of `localNLieDerLieSubalgebra`. -/
theorem toSubmodule_localNLieDerLieSubalgebra (L : Type*) [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] {N : ℕ} (hN : 2 ≤ N) :
    (localNLieDerLieSubalgebra L hN).toSubmodule =
      localLeftLeibnizDerSubmodule ℂ (CommutatorRing L) (by omega : 1 ≤ N) := by
  ext Δ
  rw [LieSubalgebra.mem_toSubmodule]
  exact mem_localNLieDerLieSubalgebra_iff

private theorem bracketArrangement_three_cases (f : BracketArrangement 3) :
    f.tree = .node (.node .leaf .leaf) .leaf ∨
      f.tree = .node .leaf (.node .leaf .leaf) := by
  obtain ⟨t, ht⟩ := f
  cases t with
  | leaf =>
    simp only [NonAssocRing.BracketTree.leaves_leaf] at ht
    omega
  | node l r =>
    cases l with
    | leaf =>
      cases r with
      | leaf =>
        simp only [NonAssocRing.BracketTree.leaves_node,
          NonAssocRing.BracketTree.leaves_leaf] at ht
        omega
      | node rl rr =>
        cases rl with
        | leaf =>
          cases rr with
          | leaf => exact Or.inr rfl
          | node rrl rrr =>
            have h1 := rrl.leaves_pos; have h2 := rrr.leaves_pos
            simp only [NonAssocRing.BracketTree.leaves_node,
              NonAssocRing.BracketTree.leaves_leaf] at ht h1 h2
            omega
        | node rll rlr =>
          have h1 := rll.leaves_pos; have h2 := rlr.leaves_pos; have h3 := rr.leaves_pos
          simp only [NonAssocRing.BracketTree.leaves_node,
            NonAssocRing.BracketTree.leaves_leaf] at ht h1 h2 h3
          omega
    | node ll lr =>
      cases r with
      | leaf =>
        cases ll with
        | leaf =>
          cases lr with
          | leaf => exact Or.inl rfl
          | node lrl lrr =>
            have h1 := lrl.leaves_pos; have h2 := lrr.leaves_pos
            simp only [NonAssocRing.BracketTree.leaves_node,
              NonAssocRing.BracketTree.leaves_leaf] at ht h1 h2
            omega
        | node lll llr =>
          have h1 := lll.leaves_pos; have h2 := llr.leaves_pos; have h3 := lr.leaves_pos
          simp only [NonAssocRing.BracketTree.leaves_node,
            NonAssocRing.BracketTree.leaves_leaf] at ht h1 h2 h3
          omega
      | node rl rr =>
        have h1 := ll.leaves_pos; have h2 := lr.leaves_pos
        have h3 := rl.leaves_pos; have h4 := rr.leaves_pos
        simp only [NonAssocRing.BracketTree.leaves_node] at ht h1 h2 h3 h4
        omega

private theorem eval_three_left {A : Type*} [Mul A] {f : BracketArrangement 3}
    (ht : f.tree = .node (.node .leaf .leaf) .leaf) (x : Fin 3 → A) :
    f.eval x = (x 0 * x 1) * x 2 := by
  obtain ⟨t, h⟩ := f
  have ht' : t = .node (.node .leaf .leaf) .leaf := ht
  subst ht'
  rw [BracketArrangement.eval_def]
  refine (NonAssocRing.BracketTree.eval_node
    (NonAssocRing.BracketTree.node .leaf .leaf) .leaf (x ∘ Fin.cast h)).trans ?_
  refine congrArg₂ HMul.hMul ?_ ((NonAssocRing.BracketTree.eval_leaf _).trans rfl)
  refine (NonAssocRing.BracketTree.eval_node .leaf .leaf _).trans ?_
  exact congrArg₂ HMul.hMul
    ((NonAssocRing.BracketTree.eval_leaf _).trans rfl)
    ((NonAssocRing.BracketTree.eval_leaf _).trans rfl)

private theorem eval_three_right {A : Type*} [Mul A] {f : BracketArrangement 3}
    (ht : f.tree = .node .leaf (.node .leaf .leaf)) (x : Fin 3 → A) :
    f.eval x = x 0 * (x 1 * x 2) := by
  obtain ⟨t, h⟩ := f
  have ht' : t = .node .leaf (.node .leaf .leaf) := ht
  subst ht'
  rw [BracketArrangement.eval_def]
  refine (NonAssocRing.BracketTree.eval_node
    .leaf (NonAssocRing.BracketTree.node .leaf .leaf) (x ∘ Fin.cast h)).trans ?_
  refine congrArg₂ HMul.hMul ((NonAssocRing.BracketTree.eval_leaf _).trans rfl) ?_
  refine (NonAssocRing.BracketTree.eval_node .leaf .leaf _).trans ?_
  exact congrArg₂ HMul.hMul
    ((NonAssocRing.BracketTree.eval_leaf _).trans rfl)
    ((NonAssocRing.BracketTree.eval_leaf _).trans rfl)

private theorem fNLieDerLieSubalgebra_three_eq_preLieDerLieSubalgebra (R L : Type*) [CommRing R]
    [LieRing L] [LieAlgebra R L] (f : BracketArrangement 3) :
    fNLieDerLieSubalgebra R L f = preLieDerLieSubalgebra R L := by
  ext D
  rw [mem_fNLieDerLieSubalgebra_iff, mem_preLieDerLieSubalgebra_iff, isPreLieDer_iff]
  refine Iff.trans (@NonAssocRing.isFLeibnizDer_iff R (CommutatorRing L) _ _ _ 3 f D) ?_
  rcases bracketArrangement_three_cases f with ht | ht
  · constructor
    · intro h x y z
      let v : Fin 3 → CommutatorRing L := ![x, y, z]
      have hx := h v
      rw [Fin.sum_univ_three] at hx
      simp only [eval_three_left (A := CommutatorRing L) ht] at hx
      exact hx
    · intro h x
      rw [Fin.sum_univ_three]
      let y : Fin 3 → L := x
      have h0 := h (y 0) (y 1) (y 2)
      simp only [eval_three_left (A := CommutatorRing L) ht]
      exact h0
  · constructor
    · intro h a b c
      let v : Fin 3 → CommutatorRing L := ![c, a, b]
      have hx := h v
      rw [Fin.sum_univ_three] at hx
      simp only [eval_three_right (A := CommutatorRing L) ht] at hx
      change D ⁅c, ⁅a, b⁆⁆ = ⁅D c, ⁅a, b⁆⁆ + ⁅c, ⁅D a, b⁆⁆ + ⁅c, ⁅a, D b⁆⁆ at hx
      have hneg := congrArg Neg.neg hx
      rw [← map_neg, lie_skew ⁅a, b⁆ c] at hneg
      rw [neg_add, neg_add, lie_skew ⁅a, b⁆ (D c), lie_skew ⁅D a, b⁆ c,
        lie_skew ⁅a, D b⁆ c] at hneg
      simpa only [add_comm, add_left_comm, add_assoc] using hneg
    · intro h x
      rw [Fin.sum_univ_three]
      let y : Fin 3 → L := x
      have h0 := congrArg Neg.neg (h (y 1) (y 2) (y 0))
      rw [← map_neg, ← lie_skew ⁅y 1, y 2⁆ (y 0)] at h0
      rw [neg_add, neg_add, ← lie_skew ⁅D (y 1), y 2⁆ (y 0),
        ← lie_skew ⁅y 1, D (y 2)⁆ (y 0), ← lie_skew ⁅y 1, y 2⁆ (D (y 0))] at h0
      have h1 : D ⁅y 0, ⁅y 1, y 2⁆⁆ =
          ⁅D (y 0), ⁅y 1, y 2⁆⁆ + ⁅y 0, ⁅D (y 1), y 2⁆⁆ + ⁅y 0, ⁅y 1, D (y 2)⁆⁆ := by
        simpa only [neg_neg, add_comm, add_left_comm, add_assoc] using h0
      simp only [eval_three_right (A := CommutatorRing L) ht]
      exact h1

/-- For any Lie algebra `L`, prederivations coincide with `3`-derivations. -/
theorem preLieDerLieSubalgebra_eq_nLieDerLieSubalgebra_three (R L : Type*) [CommRing R]
    [LieRing L] [LieAlgebra R L] :
    preLieDerLieSubalgebra R L = nLieDerLieSubalgebra R L (by omega : 1 ≤ 3) := by
  rw [← fNLieDerLieSubalgebra_three_eq_preLieDerLieSubalgebra R L
    (leftArrangement (by omega : 1 ≤ 3))]
  ext D
  simp only [mem_fNLieDerLieSubalgebra_iff, mem_nLieDerLieSubalgebra_iff]

end PreAndNLieDerivations

/-! ### 2. Local $f$-Leibniz, order-$n$ Leibniz, and left/right Leibniz derivations -/

section LeibnizLocalDerivations

/-- The Lie subalgebra $\mathrm{LocLDer}_f(A) \subseteq \mathrm{End}_{\mathbb{C}}(A)$ of local
$f$-Leibniz derivations for a finite-dimensional complex nonassociative algebra `A`. -/
def localFLeibnizDerLieSubalgebra (A : Type*) [NonUnitalNonAssocRing A] [Module ℂ A]
    [SMulCommClass ℂ A A] [IsScalarTower ℂ A A] [FiniteDimensional ℂ A]
    {n : ℕ} (f : BracketArrangement n) : LieSubalgebra ℂ (Module.End ℂ A) :=
  reflexiveHullLieSubalgebra (fLeibnizDerLieSubalgebra ℂ A f)

/-- Underlying submodule of `localFLeibnizDerLieSubalgebra`. -/
theorem toSubmodule_localFLeibnizDerLieSubalgebra (A : Type*) [NonUnitalNonAssocRing A]
    [Module ℂ A] [SMulCommClass ℂ A A] [IsScalarTower ℂ A A] [FiniteDimensional ℂ A]
    {n : ℕ} (f : BracketArrangement n) :
    (localFLeibnizDerLieSubalgebra A f).toSubmodule = localFLeibnizDerSubmodule ℂ A f := by
  rw [localFLeibnizDerLieSubalgebra, toSubmodule_reflexiveHullLieSubalgebra,
    NonAssocRing.toSubmodule_fLeibnizDerLieSubalgebra, localFLeibnizDerSubmodule_def]

/-- Membership characterization for `localFLeibnizDerLieSubalgebra`. -/
@[simp, grind =]
theorem mem_localFLeibnizDerLieSubalgebra_iff {A : Type*} [NonUnitalNonAssocRing A] [Module ℂ A]
    [SMulCommClass ℂ A A] [IsScalarTower ℂ A A] [FiniteDimensional ℂ A]
    {n : ℕ} {f : BracketArrangement n} {Δ : Module.End ℂ A} :
    Δ ∈ localFLeibnizDerLieSubalgebra A f ↔ Δ ∈ localFLeibnizDerSubmodule ℂ A f := by
  rw [← LieSubalgebra.mem_toSubmodule, toSubmodule_localFLeibnizDerLieSubalgebra]

/-- The Lie subalgebra $\mathrm{LocLDer}_n(A) \subseteq \mathrm{End}_{\mathbb{C}}(A)$ of local
Leibniz derivations of order `n` for a finite-dimensional complex nonassociative algebra `A`. -/
noncomputable def localLeibnizDerLieSubalgebra (A : Type*) [NonUnitalNonAssocRing A] [Module ℂ A]
    [SMulCommClass ℂ A A] [IsScalarTower ℂ A A] [FiniteDimensional ℂ A] (n : ℕ) :
    LieSubalgebra ℂ (Module.End ℂ A) :=
  reflexiveHullLieSubalgebra (leibnizDerLieSubalgebra ℂ A n)

/-- Underlying submodule of `localLeibnizDerLieSubalgebra`. -/
theorem toSubmodule_localLeibnizDerLieSubalgebra (A : Type*) [NonUnitalNonAssocRing A]
    [Module ℂ A] [SMulCommClass ℂ A A] [IsScalarTower ℂ A A] [FiniteDimensional ℂ A] (n : ℕ) :
    (localLeibnizDerLieSubalgebra A n).toSubmodule = localLeibnizDerSubmodule ℂ A n := by
  rw [localLeibnizDerLieSubalgebra, toSubmodule_reflexiveHullLieSubalgebra,
    toSubmodule_leibnizDerLieSubalgebra, localLeibnizDerSubmodule_def]

/-- Membership characterization for `localLeibnizDerLieSubalgebra`. -/
@[simp, grind =]
theorem mem_localLeibnizDerLieSubalgebra_iff {A : Type*} [NonUnitalNonAssocRing A] [Module ℂ A]
    [SMulCommClass ℂ A A] [IsScalarTower ℂ A A] [FiniteDimensional ℂ A]
    {n : ℕ} {Δ : Module.End ℂ A} :
    Δ ∈ localLeibnizDerLieSubalgebra A n ↔ Δ ∈ localLeibnizDerSubmodule ℂ A n := by
  rw [← LieSubalgebra.mem_toSubmodule, toSubmodule_localLeibnizDerLieSubalgebra]

/-- The Lie subalgebra $\mathrm{LocLDer}_{l(n)}(A) \subseteq \mathrm{End}_{\mathbb{C}}(A)$ of
local left Leibniz derivations of order `n ≥ 1`. -/
def localLeftLeibnizDerLieSubalgebra (A : Type*) [NonUnitalNonAssocRing A] [Module ℂ A]
    [SMulCommClass ℂ A A] [IsScalarTower ℂ A A] [FiniteDimensional ℂ A]
    {n : ℕ} (hn : 1 ≤ n) : LieSubalgebra ℂ (Module.End ℂ A) :=
  reflexiveHullLieSubalgebra (leftLeibnizDerLieSubalgebra ℂ A hn)

/-- Underlying submodule of `localLeftLeibnizDerLieSubalgebra`. -/
theorem toSubmodule_localLeftLeibnizDerLieSubalgebra (A : Type*) [NonUnitalNonAssocRing A]
    [Module ℂ A] [SMulCommClass ℂ A A] [IsScalarTower ℂ A A] [FiniteDimensional ℂ A]
    {n : ℕ} (hn : 1 ≤ n) :
    (localLeftLeibnizDerLieSubalgebra A hn).toSubmodule = localLeftLeibnizDerSubmodule ℂ A hn := by
  rw [localLeftLeibnizDerLieSubalgebra, toSubmodule_reflexiveHullLieSubalgebra,
    NonAssocRing.toSubmodule_leftLeibnizDerLieSubalgebra, localLeftLeibnizDerSubmodule_def,
    localFLeibnizDerSubmodule_def, NonAssocRing.leftLeibnizDerSubmodule_def]

/-- Membership characterization for `localLeftLeibnizDerLieSubalgebra`. -/
@[simp, grind =]
theorem mem_localLeftLeibnizDerLieSubalgebra_iff {A : Type*} [NonUnitalNonAssocRing A] [Module ℂ A]
    [SMulCommClass ℂ A A] [IsScalarTower ℂ A A] [FiniteDimensional ℂ A]
    {n : ℕ} {hn : 1 ≤ n} {Δ : Module.End ℂ A} :
    Δ ∈ localLeftLeibnizDerLieSubalgebra A hn ↔ Δ ∈ localLeftLeibnizDerSubmodule ℂ A hn := by
  rw [← LieSubalgebra.mem_toSubmodule, toSubmodule_localLeftLeibnizDerLieSubalgebra]

/-- The Lie subalgebra $\mathrm{LocLDer}_{r(n)}(A) \subseteq \mathrm{End}_{\mathbb{C}}(A)$ of
local right Leibniz derivations of order `n ≥ 1`. -/
def localRightLeibnizDerLieSubalgebra (A : Type*) [NonUnitalNonAssocRing A] [Module ℂ A]
    [SMulCommClass ℂ A A] [IsScalarTower ℂ A A] [FiniteDimensional ℂ A]
    {n : ℕ} (hn : 1 ≤ n) : LieSubalgebra ℂ (Module.End ℂ A) :=
  reflexiveHullLieSubalgebra (rightLeibnizDerLieSubalgebra ℂ A hn)

/-- Underlying submodule of `localRightLeibnizDerLieSubalgebra`. -/
theorem toSubmodule_localRightLeibnizDerLieSubalgebra (A : Type*) [NonUnitalNonAssocRing A]
    [Module ℂ A] [SMulCommClass ℂ A A] [IsScalarTower ℂ A A] [FiniteDimensional ℂ A]
    {n : ℕ} (hn : 1 ≤ n) :
    (localRightLeibnizDerLieSubalgebra A hn).toSubmodule =
      localRightLeibnizDerSubmodule ℂ A hn := by
  rw [localRightLeibnizDerLieSubalgebra, toSubmodule_reflexiveHullLieSubalgebra,
    NonAssocRing.toSubmodule_rightLeibnizDerLieSubalgebra, localRightLeibnizDerSubmodule_def,
    localFLeibnizDerSubmodule_def, NonAssocRing.rightLeibnizDerSubmodule_def]

/-- Membership characterization for `localRightLeibnizDerLieSubalgebra`. -/
@[simp, grind =]
theorem mem_localRightLeibnizDerLieSubalgebra_iff {A : Type*} [NonUnitalNonAssocRing A]
    [Module ℂ A] [SMulCommClass ℂ A A] [IsScalarTower ℂ A A] [FiniteDimensional ℂ A]
    {n : ℕ} {hn : 1 ≤ n} {Δ : Module.End ℂ A} :
    Δ ∈ localRightLeibnizDerLieSubalgebra A hn ↔ Δ ∈ localRightLeibnizDerSubmodule ℂ A hn := by
  rw [← LieSubalgebra.mem_toSubmodule, toSubmodule_localRightLeibnizDerLieSubalgebra]

end LeibnizLocalDerivations

end Papers.arxiv_2609_09198

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose C. Martin, "Dynamics of self-maps in
   their primal topologies", arXiv:2601.15264, https://arxiv.org/abs/2601.15264. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_15264.PrimalDynamics

import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Primal-Topology Examples and Spine Conjugacy

Formalizes Examples 9 and 10 of Section 4 (`sec-prim`, lines 248–267) of José C. Martín,
*"Dynamics of self-maps in their primal topologies"* (`arXiv:2601.15264`), together with a
general tree-grafting component conjugacy theorem for surjective $n$-to-one maps with an invariant
spine, under standard Lean axioms.

## Main declarations

- **Example 9 ($\mathbb{Z} \times \mathbb{N}$)**: `shiftDivMap`, `shiftDivMap_iterate`,
  `shiftDivMapFiberEquiv`, `ncard_preimage_singleton_shiftDivMap`, `surjective_shiftDivMap`,
  `connectedSpace_primalTopology_shiftDivMap`, `nonwanderingSet_primalTopology_shiftDivMap`,
  `periodicPts_shiftDivMap`, `recurrentSet_primalTopology_shiftDivMap`,
  `omegaSet_primalTopology_shiftDivMap`, `not_isMinimalSubset_primalTopology_shiftDivMap`,
  `isLyapunovStable_primalTopology_shiftDivMap`, and `not_isAYChaotic_primalTopology_shiftDivMap`.
- **Example 10 ($\mathrm{ZMod}\,m \times \mathbb{N}$)**: `modShiftDivMap`,
  `modShiftDivMap_iterate`, `modShiftDivMapFiberEquiv`,
  `ncard_preimage_singleton_modShiftDivMap`, `surjective_modShiftDivMap`,
  `connectedSpace_primalTopology_modShiftDivMap`, `nonwanderingSet_primalTopology_modShiftDivMap`,
  `zero_mem_periodicPts_modShiftDivMap`, `minimalPeriod_modShiftDivMap_zero`,
  `orbit_modShiftDivMap_zero`, `recurrentSet_primalTopology_modShiftDivMap`,
  `recurrentSet_primalTopology_modShiftDivMap_eq_prod`, `omegaSet_primalTopology_modShiftDivMap`,
  `omegaSet_primalTopology_modShiftDivMap_eq_prod`,
  `isMinimalSubset_primalTopology_modShiftDivMap_iff`,
  `isMinimalSubset_primalTopology_modShiftDivMap_iff_eq_prod`,
  `isLyapunovStable_primalTopology_modShiftDivMap`, and
  `not_isAYChaotic_primalTopology_modShiftDivMap`.
- **Unified spine conjugacy**: `exists_equiv_prod_nat_conj_of_spine`,
  `exists_homeomorph_prod_nat_primalTopology_of_spine`, `exists_homeomorph_shiftDivMap_of_spine`,
  and `exists_homeomorph_modShiftDivMap_of_spine`.

## Source correspondence

- Lines 249–257 (Example 9): `shiftDivMap`, `shiftDivMap_def`, `shiftDivMap_apply`,
  `shiftDivMap_iterate`, `shiftDivMapFiberEquiv`, `ncard_preimage_singleton_shiftDivMap`,
  `surjective_shiftDivMap`, `connectedSpace_primalTopology_shiftDivMap`,
  `nonwanderingSet_primalTopology_shiftDivMap`, `periodicPts_shiftDivMap`,
  `recurrentSet_primalTopology_shiftDivMap`, `omegaSet_primalTopology_shiftDivMap`,
  `not_isMinimalSubset_primalTopology_shiftDivMap`, `isLyapunovStable_primalTopology_shiftDivMap`,
  and `not_isAYChaotic_primalTopology_shiftDivMap`.
- Lines 259–267 (Example 10): `modShiftDivMap`, `modShiftDivMap_def`, `modShiftDivMap_apply`,
  `modShiftDivMap_iterate`, `modShiftDivMapFiberEquiv`,
  `ncard_preimage_singleton_modShiftDivMap`, `surjective_modShiftDivMap`,
  `connectedSpace_primalTopology_modShiftDivMap`, `nonwanderingSet_primalTopology_modShiftDivMap`,
  `zero_mem_periodicPts_modShiftDivMap`, `minimalPeriod_modShiftDivMap_zero`,
  `orbit_modShiftDivMap_zero`, `recurrentSet_primalTopology_modShiftDivMap`,
  `recurrentSet_primalTopology_modShiftDivMap_eq_prod`, `omegaSet_primalTopology_modShiftDivMap`,
  `omegaSet_primalTopology_modShiftDivMap_eq_prod`,
  `isMinimalSubset_primalTopology_modShiftDivMap_iff`,
  `isMinimalSubset_primalTopology_modShiftDivMap_iff_eq_prod`,
  `isLyapunovStable_primalTopology_modShiftDivMap`, and
  `not_isAYChaotic_primalTopology_modShiftDivMap`.
- Component-conjugacy engine: `exists_equiv_prod_nat_conj_of_spine`,
  `exists_homeomorph_prod_nat_primalTopology_of_spine`, `exists_homeomorph_shiftDivMap_of_spine`,
  and `exists_homeomorph_modShiftDivMap_of_spine`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_15264

open Set Function

section ExampleOne

/-- The self-map $f_{0,n} : \mathbb{Z} \times \mathbb{N} \to \mathbb{Z} \times \mathbb{N}$
defined by $f_{0,n}(i, j) = (i + 1, \lfloor j / n \rfloor)$. -/
def shiftDivMap (n : ℕ) (p : ℤ × ℕ) : ℤ × ℕ := (p.1 + 1, p.2 / n)

/-- Definitional unfolding of `shiftDivMap`. -/
lemma shiftDivMap_def (n : ℕ) : shiftDivMap n = fun p ↦ (p.1 + 1, p.2 / n) := rfl

/-- Evaluation of `shiftDivMap` on a pair $p \in \mathbb{Z} \times \mathbb{N}$. -/
@[simp]
lemma shiftDivMap_apply (n : ℕ) (p : ℤ × ℕ) : shiftDivMap n p = (p.1 + 1, p.2 / n) := rfl

/-- Explicit formula for the $k$-th iterate of `shiftDivMap`:
$f_{0,n}^{[k]}(i, j) = (i + k, \lfloor j / n^k \rfloor)$. -/
theorem shiftDivMap_iterate (n k : ℕ) (i : ℤ) (j : ℕ) :
    (shiftDivMap n)^[k] (i, j) = (i + k, j / n ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, shiftDivMap_apply]
    refine Prod.ext ?_ ?_
    · dsimp only; push_cast; omega
    · dsimp only; rw [Nat.div_div_eq_div_mul, pow_succ]

/-- For $n > 0$, the fiber of `shiftDivMap` $n$ over any $p \in \mathbb{Z} \times \mathbb{N}$ is
in bijection with $\mathrm{Fin}\,n$ via $r \mapsto (p.1 - 1, n \cdot p.2 + r)$. -/
def shiftDivMapFiberEquiv {n : ℕ} (hn : 0 < n) (p : ℤ × ℕ) :
    Fin n ≃ {q : ℤ × ℕ // shiftDivMap n q = p} where
  toFun r :=
    ⟨(p.1 - 1, n * p.2 + r.1), Prod.ext (by rw [shiftDivMap_apply]; exact sub_add_cancel p.1 1)
      (by rw [shiftDivMap_apply]; dsimp only
          rw [Nat.mul_add_div hn, Nat.div_eq_of_lt r.2, add_zero])⟩
  invFun q := ⟨q.1.2 % n, Nat.mod_lt q.1.2 hn⟩
  left_inv r := Fin.ext (by dsimp only; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.2])
  right_inv q := by
    obtain ⟨⟨a, b⟩, hab⟩ := q
    rw [shiftDivMap_apply] at hab
    have h1 : a + 1 = p.1 := congrArg Prod.fst hab
    have h2 : b / n = p.2 := congrArg Prod.snd hab
    refine Subtype.ext (Prod.ext ?_ ?_)
    · change p.1 - 1 = a; rw [← h1, add_sub_cancel_right]
    · change n * p.2 + b % n = b; rw [← h2, Nat.div_add_mod]

/-- Every singleton preimage under `shiftDivMap` $n$ ($n > 0$) has cardinality $n$. -/
theorem ncard_preimage_singleton_shiftDivMap {n : ℕ} (hn : 0 < n) (p : ℤ × ℕ) :
    {q : ℤ × ℕ | shiftDivMap n q = p}.ncard = n := by
  let e : {q : ℤ × ℕ // shiftDivMap n q = p} ≃ ↑{q : ℤ × ℕ | shiftDivMap n q = p} :=
    ⟨fun q ↦ ⟨q.1, q.2⟩, fun q ↦ ⟨q.1, q.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr ((shiftDivMapFiberEquiv hn p).trans e), Nat.card_fin]

/-- For $n > 0$, `shiftDivMap` $n$ is surjective on $\mathbb{Z} \times \mathbb{N}$. -/
theorem surjective_shiftDivMap {n : ℕ} (hn : 0 < n) : Function.Surjective (shiftDivMap n) :=
  fun p ↦ ⟨(shiftDivMapFiberEquiv hn p ⟨0, hn⟩).1, (shiftDivMapFiberEquiv hn p ⟨0, hn⟩).2⟩

private lemma funcGraphRel_shiftDivMap {n : ℕ} (hn : 2 ≤ n) (p q : ℤ × ℕ) :
    Dynamics.FuncGraphRel (shiftDivMap n) p q := by
  let M : ℤ := max p.1 q.1
  let k : ℕ := max p.2 q.2 + 1
  let a : ℕ := (M - p.1).toNat + k
  let b : ℕ := (M - q.1).toNat + k
  have h1n : 1 < n := by omega
  have ha_pow : p.2 < n ^ a := lt_of_lt_of_le (by omega) (Nat.lt_pow_self h1n).le
  have hb_pow : q.2 < n ^ b := lt_of_lt_of_le (by omega) (Nat.lt_pow_self h1n).le
  refine ⟨a, b, ?_⟩
  rw [← Prod.eta p, ← Prod.eta q, shiftDivMap_iterate, shiftDivMap_iterate]
  refine Prod.ext ?_ ?_
  · have hp : p.1 + ((M - p.1).toNat : ℤ) = M := by
      rw [Int.toNat_of_nonneg (sub_nonneg.mpr (le_max_left _ _))]; omega
    have hq : q.1 + ((M - q.1).toNat : ℤ) = M := by
      rw [Int.toNat_of_nonneg (sub_nonneg.mpr (le_max_right _ _))]; omega
    dsimp only [a, b]; push_cast; rw [← add_assoc, hp, ← add_assoc, hq]
  · dsimp only; rw [Nat.div_eq_of_lt ha_pow, Nat.div_eq_of_lt hb_pow]

/-- For $n \ge 2$, $\mathbb{Z} \times \mathbb{N}$ is connected in `primalTopology`
(`shiftDivMap` $n$). -/
theorem connectedSpace_primalTopology_shiftDivMap {n : ℕ} (hn : 2 ≤ n) :
    @ConnectedSpace (ℤ × ℕ) (primalTopology (shiftDivMap n)) := by
  let : TopologicalSpace (ℤ × ℕ) := primalTopology (shiftDivMap n)
  have hcomp : Dynamics.funcGraphComp (shiftDivMap n) (0, 0) = Set.univ :=
    Set.eq_univ_of_forall (funcGraphRel_shiftDivMap hn (0, 0))
  have hconn := isConnected_funcGraphComp_primalTopology (shiftDivMap n) (0, 0)
  rw [hcomp] at hconn
  exact connectedSpace_iff_univ.mpr hconn

/-- For $n > 0$, every point of $\mathbb{Z} \times \mathbb{N}$ is non-wandering for
`shiftDivMap` $n$ in its primal topology. -/
theorem nonwanderingSet_primalTopology_shiftDivMap {n : ℕ} (hn : 0 < n) :
    @nonwanderingSet (ℤ × ℕ) (primalTopology (shiftDivMap n)) (shiftDivMap n) = Set.univ := by
  rw [nonwanderingSet_primalTopology_eq_limitSet, Dynamics.limitSet_eq_univ_iff_surjective]
  exact surjective_shiftDivMap hn

/-- `shiftDivMap` $n$ has no periodic points on $\mathbb{Z} \times \mathbb{N}$. -/
theorem periodicPts_shiftDivMap (n : ℕ) : Function.periodicPts (shiftDivMap n) = ∅ := by
  ext ⟨i, j⟩
  simp only [Function.mem_periodicPts, Function.IsPeriodicPt, Function.IsFixedPt,
    Set.mem_empty_iff_false, iff_false]
  rintro ⟨k, hk, hfix⟩
  rw [shiftDivMap_iterate] at hfix
  have hf : i + (k : ℤ) = i := congrArg Prod.fst hfix
  omega

/-- The recurrent locus of `shiftDivMap` $n$ in its primal topology is empty. -/
theorem recurrentSet_primalTopology_shiftDivMap (n : ℕ) :
    @Dynamics.recurrentSet (ℤ × ℕ) (primalTopology (shiftDivMap n)) (shiftDivMap n) = ∅ :=
  (recurrentSet_primalTopology_eq_periodicPts (shiftDivMap n)).trans (periodicPts_shiftDivMap n)

/-- Every point $x \in \mathbb{Z} \times \mathbb{N}$ has empty $\omega$-limit set under
`shiftDivMap` $n$ in its primal topology. -/
theorem omegaSet_primalTopology_shiftDivMap (n : ℕ) (x : ℤ × ℕ) :
    @omegaSet (ℤ × ℕ) (primalTopology (shiftDivMap n)) (shiftDivMap n) x = ∅ := by
  have hdisj : Disjoint (Dynamics.funcGraphComp (shiftDivMap n) x)
      (Function.periodicPts (shiftDivMap n)) := by
    rw [periodicPts_shiftDivMap]; exact disjoint_empty _
  exact omegaSet_primalTopology_eq_empty_of_disjoint_periodicPts ⟨x, rfl⟩ hdisj x
    (Dynamics.self_mem_funcGraphComp (shiftDivMap n) x)

/-- `shiftDivMap` $n$ admits no minimal closed forward-invariant subsets in its primal topology. -/
theorem not_isMinimalSubset_primalTopology_shiftDivMap (n : ℕ) (Λ : Set (ℤ × ℕ)) :
    ¬ @Dynamics.IsMinimalSubset (ℤ × ℕ) (primalTopology (shiftDivMap n)) (shiftDivMap n) Λ := by
  rw [isMinimalSubset_primalTopology_iff, periodicPts_shiftDivMap]
  rintro ⟨_, hx, _⟩
  exact hx

/-- `shiftDivMap` $n$ is Lyapunov stable under every compatible quasi-uniformity on its primal
topology. -/
theorem isLyapunovStable_primalTopology_shiftDivMap (n : ℕ)
    {𝒰 : Set (Set ((ℤ × ℕ) × (ℤ × ℕ)))}
    (h𝒰 : @QuasiUniformity.IsCompatibleQuasiUniformity (ℤ × ℕ)
      (primalTopology (shiftDivMap n)) 𝒰) :
    @IsLyapunovStable (ℤ × ℕ) (primalTopology (shiftDivMap n)) 𝒰 (shiftDivMap n) :=
  let : TopologicalSpace (ℤ × ℕ) := primalTopology (shiftDivMap n)
  let : AlexandrovDiscrete (ℤ × ℕ) := alexandrovDiscrete_primalTopology (shiftDivMap n)
  isLyapunovStable_of_alexandrovDiscrete (continuous_self_primalTopology (shiftDivMap n)) h𝒰

/-- `shiftDivMap` $n$ is not Auslander--Yorke chaotic under any compatible quasi-uniformity on its
primal topology. -/
theorem not_isAYChaotic_primalTopology_shiftDivMap (n : ℕ)
    {𝒰 : Set (Set ((ℤ × ℕ) × (ℤ × ℕ)))}
    (h𝒰 : @QuasiUniformity.IsCompatibleQuasiUniformity (ℤ × ℕ)
      (primalTopology (shiftDivMap n)) 𝒰) :
    ¬ @IsAYChaotic (ℤ × ℕ) (primalTopology (shiftDivMap n)) 𝒰 (shiftDivMap n) :=
  let : TopologicalSpace (ℤ × ℕ) := primalTopology (shiftDivMap n)
  (isLyapunovStable_primalTopology_shiftDivMap n h𝒰).not_isAYChaotic

end ExampleOne

section ExampleTwo

/-- The self-map $f_{m,n} : \mathrm{ZMod}\,m \times \mathbb{N} \to \mathrm{ZMod}\,m \times
\mathbb{N}$ defined by $f_{m,n}(i, j) = (i + 1, \lfloor j / n \rfloor)$. -/
def modShiftDivMap (m n : ℕ) (p : ZMod m × ℕ) : ZMod m × ℕ := (p.1 + 1, p.2 / n)

/-- Definitional unfolding of `modShiftDivMap`. -/
lemma modShiftDivMap_def (m n : ℕ) : modShiftDivMap m n = fun p ↦ (p.1 + 1, p.2 / n) := rfl

/-- Evaluation of `modShiftDivMap` on a pair $p \in \mathrm{ZMod}\,m \times \mathbb{N}$. -/
@[simp]
lemma modShiftDivMap_apply (m n : ℕ) (p : ZMod m × ℕ) :
    modShiftDivMap m n p = (p.1 + 1, p.2 / n) := rfl

/-- Explicit formula for the $k$-th iterate of `modShiftDivMap`:
$f_{m,n}^{[k]}(i, j) = (i + k, \lfloor j / n^k \rfloor)$. -/
theorem modShiftDivMap_iterate (m n k : ℕ) (i : ZMod m) (j : ℕ) :
    (modShiftDivMap m n)^[k] (i, j) = (i + k, j / n ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, modShiftDivMap_apply]
    refine Prod.ext ?_ ?_
    · dsimp only; push_cast; ring
    · dsimp only; rw [Nat.div_div_eq_div_mul, pow_succ]

/-- For $n > 0$, the fiber of `modShiftDivMap` $m$ $n$ over any $p \in \mathrm{ZMod}\,m \times
\mathbb{N}$ is in bijection with $\mathrm{Fin}\,n$. -/
def modShiftDivMapFiberEquiv {m n : ℕ} (hn : 0 < n) (p : ZMod m × ℕ) :
    Fin n ≃ {q : ZMod m × ℕ // modShiftDivMap m n q = p} where
  toFun r :=
    ⟨(p.1 - 1, n * p.2 + r.1), Prod.ext (by rw [modShiftDivMap_apply]; exact sub_add_cancel p.1 1)
      (by rw [modShiftDivMap_apply]; dsimp only
          rw [Nat.mul_add_div hn, Nat.div_eq_of_lt r.2, add_zero])⟩
  invFun q := ⟨q.1.2 % n, Nat.mod_lt q.1.2 hn⟩
  left_inv r := Fin.ext (by dsimp only; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.2])
  right_inv q := by
    obtain ⟨⟨a, b⟩, hab⟩ := q
    rw [modShiftDivMap_apply] at hab
    have h1 : a + 1 = p.1 := congrArg Prod.fst hab
    have h2 : b / n = p.2 := congrArg Prod.snd hab
    refine Subtype.ext (Prod.ext ?_ ?_)
    · change p.1 - 1 = a; rw [← h1, add_sub_cancel_right]
    · change n * p.2 + b % n = b; rw [← h2, Nat.div_add_mod]

/-- Every singleton preimage under `modShiftDivMap` $m$ $n$ ($n > 0$) has cardinality $n$. -/
theorem ncard_preimage_singleton_modShiftDivMap {m n : ℕ} (hn : 0 < n) (p : ZMod m × ℕ) :
    {q : ZMod m × ℕ | modShiftDivMap m n q = p}.ncard = n := by
  let e : {q : ZMod m × ℕ // modShiftDivMap m n q = p} ≃
      ↑{q : ZMod m × ℕ | modShiftDivMap m n q = p} :=
    ⟨fun q ↦ ⟨q.1, q.2⟩, fun q ↦ ⟨q.1, q.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr ((modShiftDivMapFiberEquiv hn p).trans e),
    Nat.card_fin]

/-- For $n > 0$, `modShiftDivMap` $m$ $n$ is surjective on $\mathrm{ZMod}\,m \times \mathbb{N}$. -/
theorem surjective_modShiftDivMap {m n : ℕ} (hn : 0 < n) :
    Function.Surjective (modShiftDivMap m n) :=
  fun p ↦ ⟨(modShiftDivMapFiberEquiv hn p ⟨0, hn⟩).1,
    (modShiftDivMapFiberEquiv hn p ⟨0, hn⟩).2⟩

private lemma exists_iterate_modShiftDivMap_eq_zero {m n : ℕ} (hm : 0 < m) (hn : 2 ≤ n)
    (p : ZMod m × ℕ) : ∃ k : ℕ, (modShiftDivMap m n)^[k] p = (0, 0) := by
  let : NeZero m := ⟨hm.ne'⟩
  let k : ℕ := (-p.1).val + m * (p.2 + 1)
  have hjk : p.2 < k := by
    have hm1 : p.2 + 1 ≤ m * (p.2 + 1) := Nat.le_mul_of_pos_left (p.2 + 1) hm
    omega
  have hk_pow : p.2 < n ^ k := lt_trans hjk (Nat.lt_pow_self (by omega))
  refine ⟨k, ?_⟩
  rw [← Prod.eta p, modShiftDivMap_iterate]
  refine Prod.ext ?_ (Nat.div_eq_of_lt hk_pow)
  dsimp only [k]
  push_cast
  rw [ZMod.natCast_zmod_val, ZMod.natCast_self, zero_mul, add_zero, add_neg_cancel]

/-- For $m > 0$ and $n \ge 2$, $\mathrm{ZMod}\,m \times \mathbb{N}$ is connected in
`primalTopology` (`modShiftDivMap` $m$ $n$). -/
theorem connectedSpace_primalTopology_modShiftDivMap {m n : ℕ} (hm : 0 < m) (hn : 2 ≤ n) :
    @ConnectedSpace (ZMod m × ℕ) (primalTopology (modShiftDivMap m n)) := by
  let : TopologicalSpace (ZMod m × ℕ) := primalTopology (modShiftDivMap m n)
  have hcomp : Dynamics.funcGraphComp (modShiftDivMap m n) (0, 0) = Set.univ :=
    Set.eq_univ_of_forall fun p ↦
      let ⟨k, hk⟩ := exists_iterate_modShiftDivMap_eq_zero hm hn p
      ⟨0, k, hk.symm⟩
  have hconn := isConnected_funcGraphComp_primalTopology (modShiftDivMap m n) (0, 0)
  rw [hcomp] at hconn
  exact connectedSpace_iff_univ.mpr hconn

/-- For $n > 0$, every point of $\mathrm{ZMod}\,m \times \mathbb{N}$ is non-wandering for
`modShiftDivMap` $m$ $n$ in its primal topology. -/
theorem nonwanderingSet_primalTopology_modShiftDivMap (m : ℕ) {n : ℕ} (hn : 0 < n) :
    @nonwanderingSet (ZMod m × ℕ) (primalTopology (modShiftDivMap m n))
      (modShiftDivMap m n) = Set.univ := by
  rw [nonwanderingSet_primalTopology_eq_limitSet, Dynamics.limitSet_eq_univ_iff_surjective]
  exact surjective_modShiftDivMap hn

/-- For $m > 0$, $((0 : \mathrm{ZMod}\,m), 0)$ is a periodic point of `modShiftDivMap` $m$ $n$. -/
theorem zero_mem_periodicPts_modShiftDivMap {m : ℕ} (hm : 0 < m) (n : ℕ) :
    ((0 : ZMod m), 0) ∈ Function.periodicPts (modShiftDivMap m n) := by
  refine ⟨m, hm, ?_⟩
  change (modShiftDivMap m n)^[m] ((0 : ZMod m), 0) = (0, 0)
  rw [modShiftDivMap_iterate]
  exact Prod.ext (by simp) (Nat.zero_div _)

/-- For $m, n \in \mathbb{N}$, the minimal period of $((0 : \mathrm{ZMod}\,m), 0)$ under
`modShiftDivMap` $m$ $n$ equals $m$. -/
theorem minimalPeriod_modShiftDivMap_zero (m n : ℕ) :
    Function.minimalPeriod (modShiftDivMap m n) ((0 : ZMod m), 0) = m := by
  refine Nat.dvd_antisymm ?_ ?_
  · refine Function.IsPeriodicPt.minimalPeriod_dvd ?_
    change (modShiftDivMap m n)^[m] ((0 : ZMod m), 0) = (0, 0)
    rw [modShiftDivMap_iterate]
    exact Prod.ext (by simp) (Nat.zero_div _)
  · have hfix : Function.IsPeriodicPt (modShiftDivMap m n)
        (Function.minimalPeriod (modShiftDivMap m n) ((0 : ZMod m), 0)) ((0 : ZMod m), 0) :=
      Function.isPeriodicPt_minimalPeriod _ _
    change (modShiftDivMap m n)^[_] ((0 : ZMod m), 0) = (0, 0) at hfix
    rw [modShiftDivMap_iterate] at hfix
    have hf : (0 : ZMod m) +
        (Function.minimalPeriod (modShiftDivMap m n) ((0 : ZMod m), 0) : ℕ) = 0 :=
      congrArg Prod.fst hfix
    rw [zero_add] at hf
    exact (ZMod.natCast_eq_zero_iff _ m).mp hf

/-- For $m > 0$, the forward orbit of $((0 : \mathrm{ZMod}\,m), 0)$ under `modShiftDivMap` $m$
$n$ is $\mathrm{Set.univ} \times^{\mathrm{s}} \{0\}$. -/
theorem orbit_modShiftDivMap_zero {m : ℕ} (hm : 0 < m) (n : ℕ) :
    orbit (modShiftDivMap m n) ((0 : ZMod m), 0) = Set.univ ×ˢ {0} := by
  let : NeZero m := ⟨hm.ne'⟩
  ext ⟨i, j⟩
  simp only [mem_orbit_iff, Set.mem_prod, Set.mem_univ, Set.mem_singleton_iff, true_and]
  constructor
  · rintro ⟨k, hk⟩
    rw [modShiftDivMap_iterate] at hk
    have hsnd := congrArg Prod.snd hk
    dsimp only at hsnd
    rw [Nat.zero_div] at hsnd
    exact hsnd.symm
  · rintro rfl
    refine ⟨i.val, ?_⟩
    rw [modShiftDivMap_iterate]
    exact Prod.ext (by simp) (Nat.zero_div _)

/-- For $m > 0$ and $n \ge 2$, the recurrent locus of `modShiftDivMap` $m$ $n$ in its primal
topology equals the orbit of $(0, 0)$. -/
theorem recurrentSet_primalTopology_modShiftDivMap {m n : ℕ} (hm : 0 < m) (hn : 2 ≤ n) :
    @Dynamics.recurrentSet (ZMod m × ℕ) (primalTopology (modShiftDivMap m n))
      (modShiftDivMap m n) = orbit (modShiftDivMap m n) ((0 : ZMod m), 0) := by
  let : TopologicalSpace (ZMod m × ℕ) := primalTopology (modShiftDivMap m n)
  have hcomp : Dynamics.funcGraphComp (modShiftDivMap m n) (0, 0) = Set.univ :=
    Set.eq_univ_of_forall fun p ↦
      let ⟨k, hk⟩ := exists_iterate_modShiftDivMap_eq_zero hm hn p
      ⟨0, k, hk.symm⟩
  have hr : Set.univ ∈ Set.range (Dynamics.funcGraphComp (modShiftDivMap m n)) :=
    ⟨(0, 0), hcomp⟩
  rw [recurrentSet_primalTopology_eq_iUnion_omegaSet]
  ext y
  simp only [Set.mem_iUnion]
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun hy ↦ ⟨(0, 0), ?_⟩⟩
  · rwa [omegaSet_primalTopology_eq_orbit_of_mem_funcGraphComp hr (Set.mem_univ _)
      (zero_mem_periodicPts_modShiftDivMap hm n) x (Set.mem_univ _)] at hx
  · rwa [omegaSet_primalTopology_eq_orbit_of_mem_funcGraphComp hr (Set.mem_univ _)
      (zero_mem_periodicPts_modShiftDivMap hm n) (0, 0) (Set.mem_univ _)]

/-- For $m > 0$ and $n \ge 2$, the recurrent locus of `modShiftDivMap` $m$ $n$ in its primal
topology equals $\mathrm{Set.univ} \times^{\mathrm{s}} \{0\}$. -/
theorem recurrentSet_primalTopology_modShiftDivMap_eq_prod {m n : ℕ} (hm : 0 < m) (hn : 2 ≤ n) :
    @Dynamics.recurrentSet (ZMod m × ℕ) (primalTopology (modShiftDivMap m n))
      (modShiftDivMap m n) = Set.univ ×ˢ {0} :=
  (recurrentSet_primalTopology_modShiftDivMap hm hn).trans (orbit_modShiftDivMap_zero hm n)

/-- For $m > 0$ and $n \ge 2$, every point $x \in \mathrm{ZMod}\,m \times \mathbb{N}$ has
$\omega$-limit set equal to $\mathcal{O}(0, 0)$ under `modShiftDivMap` $m$ $n$ in its primal
topology. -/
theorem omegaSet_primalTopology_modShiftDivMap {m n : ℕ} (hm : 0 < m) (hn : 2 ≤ n)
    (x : ZMod m × ℕ) :
    @omegaSet (ZMod m × ℕ) (primalTopology (modShiftDivMap m n)) (modShiftDivMap m n) x =
      orbit (modShiftDivMap m n) ((0 : ZMod m), 0) := by
  have hcomp : Dynamics.funcGraphComp (modShiftDivMap m n) (0, 0) = Set.univ :=
    Set.eq_univ_of_forall fun p ↦
      let ⟨k, hk⟩ := exists_iterate_modShiftDivMap_eq_zero hm hn p
      ⟨0, k, hk.symm⟩
  exact omegaSet_primalTopology_eq_orbit_of_mem_funcGraphComp ⟨(0, 0), hcomp⟩ (Set.mem_univ _)
    (zero_mem_periodicPts_modShiftDivMap hm n) x (Set.mem_univ _)

/-- For $m > 0$ and $n \ge 2$, every point $x \in \mathrm{ZMod}\,m \times \mathbb{N}$ has
$\omega$-limit set equal to $\mathrm{Set.univ} \times^{\mathrm{s}} \{0\}$ under
`modShiftDivMap` $m$ $n$ in its primal topology. -/
theorem omegaSet_primalTopology_modShiftDivMap_eq_prod {m n : ℕ} (hm : 0 < m) (hn : 2 ≤ n)
    (x : ZMod m × ℕ) :
    @omegaSet (ZMod m × ℕ) (primalTopology (modShiftDivMap m n)) (modShiftDivMap m n) x =
      Set.univ ×ˢ {0} :=
  (omegaSet_primalTopology_modShiftDivMap hm hn x).trans (orbit_modShiftDivMap_zero hm n)

/-- For $m > 0$ and $n \ge 2$, $\mathcal{O}(0, 0)$ is the unique minimal closed forward-invariant
subset of `modShiftDivMap` $m$ $n$ in its primal topology. -/
theorem isMinimalSubset_primalTopology_modShiftDivMap_iff {m n : ℕ} (hm : 0 < m) (hn : 2 ≤ n)
    (Λ : Set (ZMod m × ℕ)) :
    @Dynamics.IsMinimalSubset (ZMod m × ℕ) (primalTopology (modShiftDivMap m n))
      (modShiftDivMap m n) Λ ↔ Λ = orbit (modShiftDivMap m n) ((0 : ZMod m), 0) := by
  have hcomp : Dynamics.funcGraphComp (modShiftDivMap m n) (0, 0) = Set.univ :=
    Set.eq_univ_of_forall fun p ↦
      let ⟨k, hk⟩ := exists_iterate_modShiftDivMap_eq_zero hm hn p
      ⟨0, k, hk.symm⟩
  rw [isMinimalSubset_primalTopology_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact orbit_eq_of_mem_funcGraphComp_of_mem_periodicPts ⟨(0, 0), hcomp⟩
      (Set.mem_univ _) (Set.mem_univ _) hx (zero_mem_periodicPts_modShiftDivMap hm n)
  · rintro rfl
    exact ⟨((0 : ZMod m), 0), zero_mem_periodicPts_modShiftDivMap hm n, rfl⟩

/-- Product-set version of `isMinimalSubset_primalTopology_modShiftDivMap_iff`. -/
theorem isMinimalSubset_primalTopology_modShiftDivMap_iff_eq_prod {m n : ℕ} (hm : 0 < m)
    (hn : 2 ≤ n) (Λ : Set (ZMod m × ℕ)) :
    @Dynamics.IsMinimalSubset (ZMod m × ℕ) (primalTopology (modShiftDivMap m n))
      (modShiftDivMap m n) Λ ↔ Λ = Set.univ ×ˢ {0} := by
  rw [isMinimalSubset_primalTopology_modShiftDivMap_iff hm hn, orbit_modShiftDivMap_zero hm n]

/-- `modShiftDivMap` $m$ $n$ is Lyapunov stable under every compatible quasi-uniformity on its
primal topology. -/
theorem isLyapunovStable_primalTopology_modShiftDivMap (m n : ℕ)
    {𝒰 : Set (Set ((ZMod m × ℕ) × (ZMod m × ℕ)))}
    (h𝒰 : @QuasiUniformity.IsCompatibleQuasiUniformity (ZMod m × ℕ)
      (primalTopology (modShiftDivMap m n)) 𝒰) :
    @IsLyapunovStable (ZMod m × ℕ) (primalTopology (modShiftDivMap m n)) 𝒰
      (modShiftDivMap m n) :=
  let : TopologicalSpace (ZMod m × ℕ) := primalTopology (modShiftDivMap m n)
  let : AlexandrovDiscrete (ZMod m × ℕ) := alexandrovDiscrete_primalTopology (modShiftDivMap m n)
  isLyapunovStable_of_alexandrovDiscrete (continuous_self_primalTopology (modShiftDivMap m n)) h𝒰

/-- `modShiftDivMap` $m$ $n$ is not Auslander--Yorke chaotic under any compatible quasi-uniformity
on its primal topology. -/
theorem not_isAYChaotic_primalTopology_modShiftDivMap (m n : ℕ)
    {𝒰 : Set (Set ((ZMod m × ℕ) × (ZMod m × ℕ)))}
    (h𝒰 : @QuasiUniformity.IsCompatibleQuasiUniformity (ZMod m × ℕ)
      (primalTopology (modShiftDivMap m n)) 𝒰) :
    ¬ @IsAYChaotic (ZMod m × ℕ) (primalTopology (modShiftDivMap m n)) 𝒰
      (modShiftDivMap m n) :=
  let : TopologicalSpace (ZMod m × ℕ) := primalTopology (modShiftDivMap m n)
  (isLyapunovStable_primalTopology_modShiftDivMap m n h𝒰).not_isAYChaotic

end ExampleTwo

section SpineConjugacy

private noncomputable def spineTreeMap {C I : Type*} {g : C → C} {n' : ℕ} (hn : 2 ≤ n' + 1)
    (hfiber : ∀ c : C, Nonempty (Fin (n' + 1) ≃ {q : C // g q = c}))
    {L₀ : Set C} (e₀ : I ≃ L₀) (σ : Equiv.Perm I)
    (he₀ : ∀ i : I, g (e₀ i).1 = (e₀ (σ i)).1) : ℕ → I → C
  | 0, i => (e₀ i).1
  | j₁ + 1, i =>
    if hq : (j₁ + 1) / (n' + 1) = 0 then
      let E := Classical.choice (hfiber (e₀ (σ i)).1)
      let r₀ : Fin (n' + 1) := E.symm ⟨(e₀ i).1, he₀ i⟩
      have hj₁ : j₁ < n' := by
        by_contra hge
        have : 1 ≤ (j₁ + 1) / (n' + 1) := Nat.div_pos (by omega) (Nat.succ_pos n')
        omega
      (E (r₀.succAbove ⟨j₁, hj₁⟩)).1
    else
      let E := Classical.choice (hfiber (spineTreeMap hn hfiber e₀ σ he₀
        ((j₁ + 1) / (n' + 1)) (σ i)))
      (E ⟨(j₁ + 1) % (n' + 1), Nat.mod_lt (j₁ + 1) (Nat.succ_pos n')⟩).1
termination_by j => j
decreasing_by exact Nat.div_lt_self (Nat.succ_pos j₁) hn

private lemma spineTreeMap_zero {C I : Type*} {g : C → C} {n' : ℕ} (hn : 2 ≤ n' + 1)
    (hfiber : ∀ c : C, Nonempty (Fin (n' + 1) ≃ {q : C // g q = c}))
    {L₀ : Set C} (e₀ : I ≃ L₀) (σ : Equiv.Perm I)
    (he₀ : ∀ i : I, g (e₀ i).1 = (e₀ (σ i)).1) (i : I) :
    spineTreeMap hn hfiber e₀ σ he₀ 0 i = (e₀ i).1 := by
  rw [spineTreeMap]

private lemma spineTreeMap_succ_of_div_eq_zero {C I : Type*} {g : C → C} {n' : ℕ}
    (hn : 2 ≤ n' + 1) (hfiber : ∀ c : C, Nonempty (Fin (n' + 1) ≃ {q : C // g q = c}))
    {L₀ : Set C} (e₀ : I ≃ L₀) (σ : Equiv.Perm I)
    (he₀ : ∀ i : I, g (e₀ i).1 = (e₀ (σ i)).1) {j₁ : ℕ}
    (hq : (j₁ + 1) / (n' + 1) = 0) (hj₁ : j₁ < n') (i : I) :
    spineTreeMap hn hfiber e₀ σ he₀ (j₁ + 1) i =
      (Classical.choice (hfiber (e₀ (σ i)).1)
        ((Classical.choice (hfiber (e₀ (σ i)).1)).symm ⟨(e₀ i).1, he₀ i⟩ |>.succAbove
          ⟨j₁, hj₁⟩)).1 := by
  rw [spineTreeMap, dite_eq_left hq]

private lemma spineTreeMap_succ_of_div_ne_zero {C I : Type*} {g : C → C} {n' : ℕ}
    (hn : 2 ≤ n' + 1) (hfiber : ∀ c : C, Nonempty (Fin (n' + 1) ≃ {q : C // g q = c}))
    {L₀ : Set C} (e₀ : I ≃ L₀) (σ : Equiv.Perm I)
    (he₀ : ∀ i : I, g (e₀ i).1 = (e₀ (σ i)).1) {j₁ : ℕ}
    (hq : (j₁ + 1) / (n' + 1) ≠ 0) (i : I) :
    spineTreeMap hn hfiber e₀ σ he₀ (j₁ + 1) i =
      (Classical.choice (hfiber (spineTreeMap hn hfiber e₀ σ he₀
          ((j₁ + 1) / (n' + 1)) (σ i)))
        ⟨(j₁ + 1) % (n' + 1), Nat.mod_lt (j₁ + 1) (Nat.succ_pos n')⟩).1 := by
  rw [spineTreeMap, dite_eq_right hq]

private lemma spineTreeMap_apply_map {C I : Type*} {g : C → C} {n' : ℕ} (hn : 2 ≤ n' + 1)
    (hfiber : ∀ c : C, Nonempty (Fin (n' + 1) ≃ {q : C // g q = c}))
    {L₀ : Set C} (e₀ : I ≃ L₀) (σ : Equiv.Perm I)
    (he₀ : ∀ i : I, g (e₀ i).1 = (e₀ (σ i)).1) (j : ℕ) (i : I) :
    g (spineTreeMap hn hfiber e₀ σ he₀ j i) =
      spineTreeMap hn hfiber e₀ σ he₀ (j / (n' + 1)) (σ i) := by
  cases j with
  | zero =>
    rw [Nat.zero_div, spineTreeMap_zero, spineTreeMap_zero]
    exact he₀ i
  | succ j₁ =>
    by_cases hq : (j₁ + 1) / (n' + 1) = 0
    · have hj₁ : j₁ < n' := by
        by_contra hge
        have : 1 ≤ (j₁ + 1) / (n' + 1) := Nat.div_pos (by omega) (Nat.succ_pos n')
        omega
      rw [spineTreeMap_succ_of_div_eq_zero hn hfiber e₀ σ he₀ hq hj₁, hq, spineTreeMap_zero]
      exact (Classical.choice (hfiber (e₀ (σ i)).1) _).2
    · rw [spineTreeMap_succ_of_div_ne_zero hn hfiber e₀ σ he₀ hq]
      exact (Classical.choice (hfiber _) _).2

private lemma spineTreeMap_notMem_of_pos {C I : Type*} {g : C → C} {n' : ℕ} (hn : 2 ≤ n' + 1)
    (hfiber : ∀ c : C, Nonempty (Fin (n' + 1) ≃ {q : C // g q = c}))
    {L₀ : Set C} (hL₀_inv : Set.MapsTo g L₀ L₀) (e₀ : I ≃ L₀) (σ : Equiv.Perm I)
    (he₀ : ∀ i : I, g (e₀ i).1 = (e₀ (σ i)).1) :
    ∀ (j : ℕ) (i : I), 0 < j → spineTreeMap hn hfiber e₀ σ he₀ j i ∉ L₀ := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro i hj hmem
    obtain ⟨j₁, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    by_cases hq : (j₁ + 1) / (n' + 1) = 0
    · have hj₁ : j₁ < n' := by
        by_contra hge
        have : 1 ≤ (j₁ + 1) / (n' + 1) := Nat.div_pos (by omega) (Nat.succ_pos n')
        omega
      let E := Classical.choice (hfiber (e₀ (σ i)).1)
      let r₀ : Fin (n' + 1) := E.symm ⟨(e₀ i).1, he₀ i⟩
      have hval : spineTreeMap hn hfiber e₀ σ he₀ (j₁ + 1) i =
          (E (r₀.succAbove ⟨j₁, hj₁⟩)).1 :=
        spineTreeMap_succ_of_div_eq_zero hn hfiber e₀ σ he₀ hq hj₁ i
      let i' : I := e₀.symm ⟨spineTreeMap hn hfiber e₀ σ he₀ (j₁ + 1) i, hmem⟩
      have hi' : (e₀ i').1 = spineTreeMap hn hfiber e₀ σ he₀ (j₁ + 1) i :=
        congrArg Subtype.val (e₀.apply_symm_apply _)
      have hgi' : (e₀ (σ i')).1 = (e₀ (σ i)).1 := by
        rw [← he₀ i', hi', spineTreeMap_apply_map hn hfiber e₀ σ he₀, hq, spineTreeMap_zero]
      have hii' : i' = i := σ.injective (e₀.injective (Subtype.ext hgi'))
      have heq_sub : E (r₀.succAbove ⟨j₁, hj₁⟩) = E r₀ := Subtype.ext (by
        rw [← hval, ← hi', hii', E.apply_symm_apply])
      exact Fin.succAbove_ne r₀ ⟨j₁, hj₁⟩ (E.injective heq_sub)
    · have hq_pos : 0 < (j₁ + 1) / (n' + 1) := Nat.pos_of_ne_zero hq
      have hq_lt : (j₁ + 1) / (n' + 1) < j₁ + 1 := Nat.div_lt_self (Nat.succ_pos j₁) hn
      have hnot := ih _ hq_lt (σ i) hq_pos
      have hmem_img : g (spineTreeMap hn hfiber e₀ σ he₀ (j₁ + 1) i) ∈ L₀ := hL₀_inv hmem
      rw [spineTreeMap_apply_map hn hfiber e₀ σ he₀] at hmem_img
      exact hnot hmem_img

private lemma spineTreeMap_injective {C I : Type*} {g : C → C} {n' : ℕ} (hn : 2 ≤ n' + 1)
    (hfiber : ∀ c : C, Nonempty (Fin (n' + 1) ≃ {q : C // g q = c}))
    {L₀ : Set C} (hL₀_inv : Set.MapsTo g L₀ L₀) (e₀ : I ≃ L₀) (σ : Equiv.Perm I)
    (he₀ : ∀ i : I, g (e₀ i).1 = (e₀ (σ i)).1) :
    Function.Injective (fun p : I × ℕ ↦ spineTreeMap hn hfiber e₀ σ he₀ p.2 p.1) := by
  suffices h : ∀ (j₁ j₂ : ℕ) (i₁ i₂ : I),
      spineTreeMap hn hfiber e₀ σ he₀ j₁ i₁ = spineTreeMap hn hfiber e₀ σ he₀ j₂ i₂ →
      i₁ = i₂ ∧ j₁ = j₂ by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
    obtain ⟨hi, hj⟩ := h j₁ j₂ i₁ i₂ heq
    exact Prod.ext hi hj
  intro j₁
  induction j₁ using Nat.strong_induction_on with
  | ind j₁ ih =>
    intro j₂ i₁ i₂ heq
    cases j₁ with
    | zero =>
      cases j₂ with
      | zero =>
        rw [spineTreeMap_zero, spineTreeMap_zero] at heq
        exact ⟨e₀.injective (Subtype.ext heq), rfl⟩
      | succ k₂ =>
        have hmem : spineTreeMap hn hfiber e₀ σ he₀ (k₂ + 1) i₂ ∈ L₀ := by
          rw [← heq, spineTreeMap_zero]; exact (e₀ i₁).2
        exact False.elim (spineTreeMap_notMem_of_pos hn hfiber hL₀_inv e₀ σ he₀
          (k₂ + 1) i₂ (Nat.succ_pos k₂) hmem)
    | succ k₁ =>
      cases j₂ with
      | zero =>
        have hmem : spineTreeMap hn hfiber e₀ σ he₀ (k₁ + 1) i₁ ∈ L₀ := by
          rw [heq, spineTreeMap_zero]; exact (e₀ i₂).2
        exact False.elim (spineTreeMap_notMem_of_pos hn hfiber hL₀_inv e₀ σ he₀
          (k₁ + 1) i₁ (Nat.succ_pos k₁) hmem)
      | succ k₂ =>
        have hmap : spineTreeMap hn hfiber e₀ σ he₀ ((k₁ + 1) / (n' + 1)) (σ i₁) =
            spineTreeMap hn hfiber e₀ σ he₀ ((k₂ + 1) / (n' + 1)) (σ i₂) := by
          rw [← spineTreeMap_apply_map hn hfiber e₀ σ he₀,
            ← spineTreeMap_apply_map hn hfiber e₀ σ he₀, heq]
        have hlt : (k₁ + 1) / (n' + 1) < k₁ + 1 := Nat.div_lt_self (Nat.succ_pos k₁) hn
        obtain ⟨hσ, hq⟩ := ih _ hlt _ (σ i₁) (σ i₂) hmap
        obtain rfl : i₁ = i₂ := σ.injective hσ
        refine ⟨rfl, ?_⟩
        by_cases hq0 : (k₁ + 1) / (n' + 1) = 0
        · have hq0' : (k₂ + 1) / (n' + 1) = 0 := hq.symm.trans hq0
          have hk₁ : k₁ < n' := by
            by_contra hge
            have : 1 ≤ (k₁ + 1) / (n' + 1) := Nat.div_pos (by omega) (Nat.succ_pos n')
            omega
          have hk₂ : k₂ < n' := by
            by_contra hge
            have : 1 ≤ (k₂ + 1) / (n' + 1) := Nat.div_pos (by omega) (Nat.succ_pos n')
            omega
          rw [spineTreeMap_succ_of_div_eq_zero hn hfiber e₀ σ he₀ hq0 hk₁,
            spineTreeMap_succ_of_div_eq_zero hn hfiber e₀ σ he₀ hq0' hk₂] at heq
          let E := Classical.choice (hfiber (e₀ (σ i₁)).1)
          let r₀ : Fin (n' + 1) := E.symm ⟨(e₀ i₁).1, he₀ i₁⟩
          have hfin := Fin.succAbove_right_injective (E.injective (Subtype.ext heq))
          have hk : k₁ = k₂ := congrArg Fin.val hfin
          omega
        · have hq0' : (k₂ + 1) / (n' + 1) ≠ 0 := fun h ↦ hq0 (hq.trans h)
          rw [spineTreeMap_succ_of_div_ne_zero hn hfiber e₀ σ he₀ hq0,
            spineTreeMap_succ_of_div_ne_zero hn hfiber e₀ σ he₀ hq0'] at heq
          have hq' : (k₂ + 1) / (n' + 1) = (k₁ + 1) / (n' + 1) := hq.symm
          have heq' :
              (Classical.choice (hfiber (spineTreeMap hn hfiber e₀ σ he₀
                  ((k₁ + 1) / (n' + 1)) (σ i₁)))
                ⟨(k₁ + 1) % (n' + 1), Nat.mod_lt _ (Nat.succ_pos n')⟩).1 =
              (Classical.choice (hfiber (spineTreeMap hn hfiber e₀ σ he₀
                  ((k₁ + 1) / (n' + 1)) (σ i₁)))
                ⟨(k₂ + 1) % (n' + 1), Nat.mod_lt _ (Nat.succ_pos n')⟩).1 := by
            refine heq.trans ?_
            generalize (k₂ + 1) / (n' + 1) = q₂ at hq' ⊢
            subst hq'; rfl
          let E := Classical.choice (hfiber (spineTreeMap hn hfiber e₀ σ he₀
            ((k₁ + 1) / (n' + 1)) (σ i₁)))
          have hmod : (k₁ + 1) % (n' + 1) = (k₂ + 1) % (n' + 1) :=
            congrArg Fin.val (E.injective (Subtype.ext heq'))
          calc k₁ + 1 = (n' + 1) * ((k₁ + 1) / (n' + 1)) + (k₁ + 1) % (n' + 1) :=
              (Nat.div_add_mod _ _).symm
            _ = (n' + 1) * ((k₂ + 1) / (n' + 1)) + (k₂ + 1) % (n' + 1) := by rw [hq, hmod]
            _ = k₂ + 1 := Nat.div_add_mod _ _

private lemma spineTreeMap_surjective {C I : Type*} {g : C → C} {n' : ℕ} (hn : 2 ≤ n' + 1)
    (hfiber : ∀ c : C, Nonempty (Fin (n' + 1) ≃ {q : C // g q = c}))
    {L₀ : Set C} (e₀ : I ≃ L₀) (σ : Equiv.Perm I)
    (he₀ : ∀ i : I, g (e₀ i).1 = (e₀ (σ i)).1)
    (hreach : ∀ z : C, ∃ d : ℕ, g^[d] z ∈ L₀) :
    Function.Surjective (fun p : I × ℕ ↦ spineTreeMap hn hfiber e₀ σ he₀ p.2 p.1) := by
  have hdepth : ∀ (d : ℕ) (z : C), g^[d] z ∈ L₀ →
      ∃ p : I × ℕ, spineTreeMap hn hfiber e₀ σ he₀ p.2 p.1 = z := by
    intro d
    induction d with
    | zero =>
      intro z hz
      refine ⟨(e₀.symm ⟨z, hz⟩, 0), ?_⟩
      rw [spineTreeMap_zero]
      exact congrArg Subtype.val (e₀.apply_symm_apply ⟨z, hz⟩)
    | succ d ih =>
      intro z hz
      by_cases hzL : z ∈ L₀
      · refine ⟨(e₀.symm ⟨z, hzL⟩, 0), ?_⟩
        rw [spineTreeMap_zero]
        exact congrArg Subtype.val (e₀.apply_symm_apply ⟨z, hzL⟩)
      · have hgzL : g^[d] (g z) ∈ L₀ := by rwa [← Function.iterate_succ_apply]
        rcases ih (g z) hgzL with ⟨⟨i', j'⟩, hgz⟩
        dsimp only at hgz
        let i : I := σ.symm i'
        have hi' : σ i = i' := σ.apply_symm_apply i'
        rw [← hi'] at hgz
        cases j' with
        | zero =>
          rw [spineTreeMap_zero] at hgz
          let E := Classical.choice (hfiber (e₀ (σ i)).1)
          let r₀ : Fin (n' + 1) := E.symm ⟨(e₀ i).1, he₀ i⟩
          let r₁ : Fin (n' + 1) := E.symm ⟨z, hgz.symm⟩
          have hrne : r₁ ≠ r₀ := fun heq ↦ by
            have hEz : (E r₁).1 = (E r₀).1 := congrArg (fun r ↦ (E r).1) heq
            rw [E.apply_symm_apply, E.apply_symm_apply] at hEz
            dsimp only at hEz
            exact hzL (hEz ▸ (e₀ i).2)
          rcases Fin.exists_succAbove_eq hrne with ⟨r, hr⟩
          have hq0 : (r.1 + 1) / (n' + 1) = 0 := Nat.div_eq_of_lt (Nat.succ_lt_succ r.2)
          refine ⟨(i, r.1 + 1), ?_⟩
          dsimp only
          rw [spineTreeMap_succ_of_div_eq_zero hn hfiber e₀ σ he₀ hq0 r.2]
          have heq_r : (⟨r.1, r.2⟩ : Fin n') = r := rfl
          rw [heq_r, hr]
          exact congrArg Subtype.val (E.apply_symm_apply ⟨z, hgz.symm⟩)
        | succ k' =>
          let j' := k' + 1
          let E := Classical.choice (hfiber (spineTreeMap hn hfiber e₀ σ he₀ j' (σ i)))
          let r : Fin (n' + 1) := E.symm ⟨z, hgz.symm⟩
          let m : ℕ := (n' + 1) * j' + r.1
          have hm_pos : 0 < m := by
            have : n' + 1 ≤ (n' + 1) * j' := Nat.le_mul_of_pos_right _ (Nat.succ_pos k')
            omega
          obtain ⟨m₁, hm₁⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
          have hm₁' : m₁ + 1 = m := hm₁.symm
          have hdiv : (m₁ + 1) / (n' + 1) = j' := by
            rw [hm₁']; dsimp only [m]
            rw [Nat.mul_add_div (Nat.succ_pos n'), Nat.div_eq_of_lt r.2, add_zero]
          have hmod : (m₁ + 1) % (n' + 1) = r.1 := by
            rw [hm₁']; dsimp only [m]
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.2]
          have hdiv_ne : (m₁ + 1) / (n' + 1) ≠ 0 := by rw [hdiv]; exact Nat.succ_ne_zero k'
          refine ⟨(i, m), ?_⟩
          dsimp only
          rw [← hm₁', spineTreeMap_succ_of_div_ne_zero hn hfiber e₀ σ he₀ hdiv_ne]
          have hrew :
              (Classical.choice (hfiber (spineTreeMap hn hfiber e₀ σ he₀
                  ((m₁ + 1) / (n' + 1)) (σ i)))
                ⟨(m₁ + 1) % (n' + 1), Nat.mod_lt _ (Nat.succ_pos n')⟩).1 =
              (E r).1 := by
            have hfin : (⟨(m₁ + 1) % (n' + 1), Nat.mod_lt _ (Nat.succ_pos n')⟩ :
                Fin (n' + 1)) = r := Fin.ext hmod
            rw [hfin]
            generalize (m₁ + 1) / (n' + 1) = q at hdiv ⊢
            subst hdiv; rfl
          rw [hrew]
          exact congrArg Subtype.val (E.apply_symm_apply ⟨z, hgz.symm⟩)
  intro z
  rcases hreach z with ⟨d, hd⟩
  exact hdepth d z hd

/-- Any surjective self-map $g : C \to C$ with uniform finite fiber size $n \ge 2$ and an
invariant bijective spine $L_0 \simeq I$ hit by every forward orbit is conjugate to
$(i, j) \mapsto (\sigma(i), j / n)$ on $I \times \mathbb{N}$. -/
theorem exists_equiv_prod_nat_conj_of_spine
    {C I : Type*} {g : C → C} {n : ℕ} (hn : 2 ≤ n)
    (hfiber : ∀ c : C, Nonempty (Fin n ≃ {q : C // g q = c}))
    {L₀ : Set C} (hL₀_inv : Set.MapsTo g L₀ L₀)
    (e₀ : I ≃ L₀) (σ : Equiv.Perm I)
    (he₀ : ∀ i : I, g (e₀ i).1 = (e₀ (σ i)).1)
    (hreach : ∀ z : C, ∃ d : ℕ, g^[d] z ∈ L₀) :
    ∃ e : C ≃ I × ℕ, ∀ z : C, e (g z) = (σ (e z).1, (e z).2 / n) := by
  classical
  obtain ⟨n', hn'⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  subst hn'
  let ψ : I × ℕ → C := fun p ↦ spineTreeMap hn hfiber e₀ σ he₀ p.2 p.1
  have hbij : Function.Bijective ψ :=
    ⟨spineTreeMap_injective hn hfiber hL₀_inv e₀ σ he₀,
      spineTreeMap_surjective hn hfiber e₀ σ he₀ hreach⟩
  let e : C ≃ I × ℕ := (Equiv.ofBijective ψ hbij).symm
  refine ⟨e, fun z ↦ ?_⟩
  have hz : ψ (e z) = z := (Equiv.ofBijective ψ hbij).apply_symm_apply z
  have hgz : g z = ψ (σ (e z).1, (e z).2 / (n' + 1)) := by
    conv_lhs => rw [← hz]
    exact spineTreeMap_apply_map hn hfiber e₀ σ he₀ (e z).2 (e z).1
  rw [hgz]
  exact (Equiv.ofBijective ψ hbij).symm_apply_apply (σ (e z).1, (e z).2 / (n' + 1))

/-- Homeomorphic primal-topology version of `exists_equiv_prod_nat_conj_of_spine`. -/
theorem exists_homeomorph_prod_nat_primalTopology_of_spine
    {C I : Type*} {g : C → C} {n : ℕ} (hn : 2 ≤ n)
    (hfiber : ∀ c : C, Nonempty (Fin n ≃ {q : C // g q = c}))
    {L₀ : Set C} (hL₀_inv : Set.MapsTo g L₀ L₀)
    (e₀ : I ≃ L₀) (σ : Equiv.Perm I)
    (he₀ : ∀ i : I, g (e₀ i).1 = (e₀ (σ i)).1)
    (hreach : ∀ z : C, ∃ d : ℕ, g^[d] z ∈ L₀) :
    ∃ e : @Homeomorph C (I × ℕ) (primalTopology g)
      (primalTopology (fun p : I × ℕ ↦ (σ p.1, p.2 / n))),
      ∀ z : C, e (g z) = (σ (e z).1, (e z).2 / n) := by
  rcases exists_equiv_prod_nat_conj_of_spine hn hfiber hL₀_inv e₀ σ he₀ hreach with ⟨e, he⟩
  exact ⟨homeomorph_primalTopology_of_conj e he, he⟩

/-- Specialization of `exists_homeomorph_prod_nat_primalTopology_of_spine` to an infinite
$\mathbb{Z}$-spine, yielding topological conjugacy to `shiftDivMap` $n$ in primal topology. -/
theorem exists_homeomorph_shiftDivMap_of_spine
    {C : Type*} {g : C → C} {n : ℕ} (hn : 2 ≤ n)
    (hfiber : ∀ c : C, Nonempty (Fin n ≃ {q : C // g q = c}))
    {L₀ : Set C} (hL₀_inv : Set.MapsTo g L₀ L₀)
    (e₀ : ℤ ≃ L₀)
    (he₀ : ∀ i : ℤ, g (e₀ i).1 = (e₀ (i + 1)).1)
    (hreach : ∀ z : C, ∃ d : ℕ, g^[d] z ∈ L₀) :
    ∃ e : @Homeomorph C (ℤ × ℕ) (primalTopology g) (primalTopology (shiftDivMap n)),
      ∀ z : C, e (g z) = shiftDivMap n (e z) :=
  exists_homeomorph_prod_nat_primalTopology_of_spine hn hfiber hL₀_inv e₀
    (Equiv.addRight (1 : ℤ)) he₀ hreach

/-- Specialization of `exists_homeomorph_prod_nat_primalTopology_of_spine` to a finite
$\mathrm{ZMod}\,m$-spine, yielding topological conjugacy to `modShiftDivMap` $m$ $n$ in primal
topology. -/
theorem exists_homeomorph_modShiftDivMap_of_spine
    {C : Type*} {g : C → C} {m n : ℕ} (hn : 2 ≤ n)
    (hfiber : ∀ c : C, Nonempty (Fin n ≃ {q : C // g q = c}))
    {L₀ : Set C} (hL₀_inv : Set.MapsTo g L₀ L₀)
    (e₀ : ZMod m ≃ L₀)
    (he₀ : ∀ i : ZMod m, g (e₀ i).1 = (e₀ (i + 1)).1)
    (hreach : ∀ z : C, ∃ d : ℕ, g^[d] z ∈ L₀) :
    ∃ e : @Homeomorph C (ZMod m × ℕ) (primalTopology g) (primalTopology (modShiftDivMap m n)),
      ∀ z : C, e (g z) = modShiftDivMap m n (e z) :=
  exists_homeomorph_prod_nat_primalTopology_of_spine hn hfiber hL₀_inv e₀
    (Equiv.addRight (1 : ZMod m)) he₀ hreach

end SpineConjugacy

end Papers.arxiv_2601_15264

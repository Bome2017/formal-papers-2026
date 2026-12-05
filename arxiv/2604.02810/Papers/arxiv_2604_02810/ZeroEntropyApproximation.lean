module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Crisóstomo Parejas and Richard Javier
   Cubas Becerra, "Invariant measures with full support and approximation by zero-entropy systems
   in the $C^0$-Gromov--Hausdorff topology", arXiv:2604.02810 (v1),
   https://arxiv.org/abs/2604.02810v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Dynamics.PeriodicPts.Defs
public import Papers.arxiv_2604_02810.Preliminaries

import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Approximation by Zero-Entropy Systems in the $C^0$-Gromov--Hausdorff Topology

This module formalizes Section 3 (together with the first main theorem of the Introduction) of Jorge
Crisóstomo and Richard Cubas (`arXiv:2604.02810v1`) under standard Lean axioms, together with
Birkhoff's transitivity theorem and the single-cycle periodic $C^0$-Gromov--Hausdorff approximation
for topologically transitive homeomorphisms:

- **Finite cycle-block phase space and metric approximation engine**: given orbit-block basepoints
  $a_0, \dots, a_{r - 1} \in X$ and block lengths $N_0 + 1, \dots, N_{r - 1} + 1$, we construct the
  finite phase space `CycleBlockSpace N` in universe `u`, the orbit evaluation map `cycleBlockEval`
  sending $(i, k)$ to $f^k(a_i)$, the cyclic permutation `cycleBlockPerm` closing each block into a
  periodic cycle, the perturbed pullback metric `cycleBlockMetricSpace` with $\alpha > 0$, the
  induced homeomorphism `cycleBlockHomeomorph`, and the general $d_{GH^0}$-approximation engine
  `exists_finite_periodic_c0GH_lt_of_cycle_blocks_eval` and
  `exists_finite_periodic_c0GH_lt_of_cycle_blocks`.
- **Zero-entropy and periodic $d_{GH^0}$ approximation under an invariant measure of full support**:
  combining uniform continuity of $f$, finite $\alpha$-nets on compact $X$, positive-measure ergodic
  component extraction (`exists_ergodic_component_measure_pos`), and dense positive orbits on
  ergodic supports (`exists_dense_orbit_support_of_ergodic`), we prove
  `exists_c0GH_lt_and_periodic_and_coverEntropy_zero_of_full_support` and
  `exists_c0GH_lt_and_coverEntropy_zero_of_full_support`, together with measure-argument wrappers
  and sequential `IsC0GHApproximatedBy` corollaries.
- **Birkhoff transitivity and transitive single-cycle periodic $d_{GH^0}$ approximation**: via Baire
  category on compact metric spaces we prove `exists_dense_orbit_of_isTopologicallyTransitive` and
  apply the $r = 1$ cycle-block engine to obtain
  `exists_c0GH_lt_and_periodic_of_isTopologicallyTransitive`.

## Main declarations

- `Papers.arxiv_2604_02810.CycleBlockSpace`, `Papers.arxiv_2604_02810.cycleBlockEval`,
  `Papers.arxiv_2604_02810.cycleBlockPerm`, `Papers.arxiv_2604_02810.cycleBlockDist`,
  `Papers.arxiv_2604_02810.cycleBlockMetricSpace`,
  `Papers.arxiv_2604_02810.cycleBlockHomeomorph`: finite disjoint-cycle dynamical model and
  perturbed pullback metric.
- `Papers.arxiv_2604_02810.exists_finite_periodic_c0GH_lt_of_cycle_blocks_eval`,
  `Papers.arxiv_2604_02810.exists_finite_periodic_c0GH_lt_of_cycle_blocks`: reusable finite
  periodic $d_{GH^0}$-approximation engine from nearly closing orbit blocks.
- `Papers.arxiv_2604_02810.exists_c0GH_lt_and_periodic_and_coverEntropy_zero_of_full_support`,
  `Papers.arxiv_2604_02810.exists_c0GH_lt_and_coverEntropy_zero_of_full_support`,
  `Papers.arxiv_2604_02810.isC0GHApproximatedBy_zeroEntropyHomeomorphs_of_full_support`:
  periodic and zero-entropy $C^0$-Gromov--Hausdorff approximation of homeomorphisms admitting an
  invariant Borel probability measure with full support.
- `Papers.arxiv_2604_02810.exists_dense_orbit_of_isTopologicallyTransitive`,
  `Papers.arxiv_2604_02810.exists_c0GH_lt_and_periodic_of_isTopologicallyTransitive`:
  dense forward orbits and single-cycle periodic zero-entropy $d_{GH^0}$ approximation for
  topologically transitive homeomorphisms of compact metric spaces.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2604.02810v1`, Introduction
Theorem 1.1 and Section 3):

- Finite cycle-block construction (`main.tex`, lines 431–621): `CycleBlockSpace`, `cycleBlockEval`,
  `cycleBlockNext`, `cycleBlockPrev`, `cycleBlockPerm`, `cycleBlockDist`, `cycleBlockMetricSpace`,
  `cycleBlockHomeomorph`, `exists_finite_periodic_c0GH_lt_of_cycle_blocks_eval`,
  `exists_finite_periodic_c0GH_lt_of_cycle_blocks`.
- Proposition 3.2 (`\label{prop:periodic_version}`, lines 626–636) and Remark 3.3
  (`\label{rem:single_cycle}`, lines 638–640):
  `exists_c0GH_lt_and_periodic_and_coverEntropy_zero_of_full_support`,
  `exists_c0GH_lt_and_periodic_and_coverEntropy_zero_of_measure_full_support`,
  `isC0GHApproximatedBy_periodicHomeomorphs_of_full_support`.
- Theorem 3.1 (`\label{thm:main}`, lines 345–622) & Introduction Theorem 1.1 (lines 81–88):
  `exists_c0GH_lt_and_coverEntropy_zero_of_full_support`,
  `exists_c0GH_lt_and_coverEntropy_zero_of_measure_full_support`,
  `isC0GHApproximatedBy_zeroEntropyHomeomorphs_of_full_support`,
  `isC0GHApproximatedBy_zeroEntropyHomeomorphs_of_measure_full_support`.
- Transitive periodic $d_{GH^0}$ approximation prerequisite (`\cite{cubas2018propriedades}`, cited
  in Introduction line 75 and Section 4.4 line 839):
  `exists_dense_orbit_of_isTopologicallyTransitive`,
  `exists_c0GH_lt_and_periodic_of_isTopologicallyTransitive`,
  `isC0GHApproximatedBy_zeroEntropyHomeomorphs_of_isTopologicallyTransitive`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_02810

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

universe u v

/-! ### Section 3.1: Finite cycle-block phase space and metric approximation engine -/

section CycleBlockEngine

/-- Finite disjoint-union phase space
$Y = \{(i, k) : i \in \mathrm{Fin}\,r,\ 0 \le k \le N_i\}$ lifted to universe `u`, representing $r$
finite orbit blocks of lengths $N_i + 1$. -/
@[ext]
structure CycleBlockSpace {r : ℕ} (N : Fin r → ℕ) : Type u where
  /-- Underlying universe-lifted dependent pair `⟨i, k⟩` with `i : Fin r` and
  `k : Fin (N i + 1)`. -/
  raw : ULift.{u} (Σ i : Fin r, Fin (N i + 1))

/-- Canonical constructor placing block index `i : Fin r` and intra-block step `k : Fin (N i + 1)`
into `CycleBlockSpace N`. -/
def CycleBlockSpace.mkPair {r : ℕ} {N : Fin r → ℕ} (i : Fin r) (k : Fin (N i + 1)) :
    CycleBlockSpace.{u} N :=
  ⟨ULift.up ⟨i, k⟩⟩

/-- Block index $i \in \mathrm{Fin}\,r$ of a point in `CycleBlockSpace N`. -/
def CycleBlockSpace.block {r : ℕ} {N : Fin r → ℕ} (u : CycleBlockSpace.{u} N) : Fin r :=
  u.raw.down.1

/-- Intra-block coordinate $k \in \mathrm{Fin}(N_i + 1)$ of a point in `CycleBlockSpace N`. -/
def CycleBlockSpace.pos {r : ℕ} {N : Fin r → ℕ} (u : CycleBlockSpace.{u} N) :
    Fin (N u.block + 1) :=
  u.raw.down.2

/-- Block projection of `CycleBlockSpace.mkPair i k`. -/
@[simp, grind =]
theorem CycleBlockSpace.block_mkPair {r : ℕ} {N : Fin r → ℕ} (i : Fin r) (k : Fin (N i + 1)) :
    (CycleBlockSpace.mkPair (N := N) i k : CycleBlockSpace.{u} N).block = i :=
  rfl

/-- Intra-block coordinate projection of `CycleBlockSpace.mkPair i k`. -/
@[simp, grind =]
theorem CycleBlockSpace.pos_mkPair {r : ℕ} {N : Fin r → ℕ} (i : Fin r) (k : Fin (N i + 1)) :
    (CycleBlockSpace.mkPair (N := N) i k : CycleBlockSpace.{u} N).pos = k :=
  rfl

/-- Reassembling `u.block` and `u.pos` via `CycleBlockSpace.mkPair` recovers `u`. -/
@[simp]
theorem CycleBlockSpace.mkPair_block_pos {r : ℕ} {N : Fin r → ℕ} (u : CycleBlockSpace.{u} N) :
    CycleBlockSpace.mkPair u.block u.pos = u := by
  cases u with
  | mk raw =>
    cases raw with
    | up p =>
      cases p
      rfl

/-- Canonical equivalence between `CycleBlockSpace N` and `ULift.{u} (Σ i : Fin r, Fin (N i + 1))`.
-/
def cycleBlockEquiv {r : ℕ} (N : Fin r → ℕ) :
    CycleBlockSpace.{u} N ≃ ULift.{u} (Σ i : Fin r, Fin (N i + 1)) where
  toFun u := u.raw
  invFun p := ⟨p⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance {r : ℕ} (N : Fin r → ℕ) : DecidableEq (CycleBlockSpace.{u} N) :=
  fun u v ↦ decidable_of_iff (u.raw = v.raw) CycleBlockSpace.ext_iff.symm

instance {r : ℕ} (N : Fin r → ℕ) : Fintype (CycleBlockSpace.{u} N) :=
  Fintype.ofEquiv _ (cycleBlockEquiv N).symm

instance {r : ℕ} [NeZero r] (N : Fin r → ℕ) : Nonempty (CycleBlockSpace.{u} N) :=
  ⟨CycleBlockSpace.mkPair 0 ⟨0, Nat.zero_lt_succ _⟩⟩

/-- Nonemptiness of `CycleBlockSpace N` when $r > 0$. -/
theorem cycleBlockSpace_nonempty {r : ℕ} (hr : 0 < r) (N : Fin r → ℕ) :
    Nonempty (CycleBlockSpace.{u} N) :=
  ⟨CycleBlockSpace.mkPair ⟨0, hr⟩ ⟨0, Nat.zero_lt_succ _⟩⟩

/-- Orbit-block evaluation map $q : Y_\delta \to X$ sending $(i, k)$ to $f^k(a_i)$. -/
def cycleBlockEval {X : Type v} {r : ℕ} (f : X → X) (a : Fin r → X) {N : Fin r → ℕ}
    (u : CycleBlockSpace.{u} N) : X :=
  f^[u.pos.1] (a u.block)

/-- Definitional unfolding of `cycleBlockEval`. -/
theorem cycleBlockEval_def {X : Type v} {r : ℕ} (f : X → X) (a : Fin r → X) {N : Fin r → ℕ}
    (u : CycleBlockSpace.{u} N) :
    cycleBlockEval f a u = f^[u.pos.1] (a u.block) :=
  rfl

/-- Evaluation of `cycleBlockEval` on `CycleBlockSpace.mkPair i k`. -/
@[simp, grind =]
theorem cycleBlockEval_mkPair {X : Type v} {r : ℕ} (f : X → X) (a : Fin r → X) {N : Fin r → ℕ}
    (i : Fin r) (k : Fin (N i + 1)) :
    cycleBlockEval f a (CycleBlockSpace.mkPair (N := N) i k : CycleBlockSpace.{u} N) =
      f^[k.1] (a i) :=
  rfl

/-- Every basepoint $a_i$ lies in the range of `cycleBlockEval f a`. -/
theorem range_subset_range_cycleBlockEval {X : Type v} {r : ℕ} (f : X → X) (a : Fin r → X)
    (N : Fin r → ℕ) :
    Set.range a ⊆ Set.range (cycleBlockEval f a (N := N) : CycleBlockSpace.{u} N → X) := by
  rintro _ ⟨i, rfl⟩
  exact ⟨CycleBlockSpace.mkPair i ⟨0, Nat.zero_lt_succ (N i)⟩, rfl⟩

/-- Forward cyclic transition on `CycleBlockSpace N`, sending $(i, k)$ to $(i, k + 1)$ when
$k < N_i$ and closing $(i, N_i)$ to $(i, 0)$. -/
def cycleBlockNext {r : ℕ} {N : Fin r → ℕ} (u : CycleBlockSpace.{u} N) : CycleBlockSpace.{u} N :=
  if h : u.pos.1 + 1 < N u.block + 1 then
    CycleBlockSpace.mkPair u.block ⟨u.pos.1 + 1, h⟩
  else
    CycleBlockSpace.mkPair u.block ⟨0, Nat.zero_lt_succ (N u.block)⟩

/-- Backward cyclic transition on `CycleBlockSpace N`, sending $(i, 0)$ to $(i, N_i)$ and $(i, k)$
to $(i, k - 1)$ when $k > 0$. -/
def cycleBlockPrev {r : ℕ} {N : Fin r → ℕ} (u : CycleBlockSpace.{u} N) : CycleBlockSpace.{u} N :=
  if hk : u.pos.1 = 0 then
    CycleBlockSpace.mkPair u.block ⟨N u.block, Nat.lt_succ_self (N u.block)⟩
  else
    CycleBlockSpace.mkPair u.block ⟨u.pos.1 - 1, by
      have hlt := u.pos.2
      omega⟩

private lemma cycleBlockNext_mkPair_of_lt {r : ℕ} {N : Fin r → ℕ} (i : Fin r) (k : Fin (N i + 1))
    (hk : k.1 + 1 < N i + 1) :
    cycleBlockNext (CycleBlockSpace.mkPair (N := N) i k : CycleBlockSpace.{u} N) =
      CycleBlockSpace.mkPair i ⟨k.1 + 1, hk⟩ := by
  simp only [cycleBlockNext, CycleBlockSpace.mkPair, CycleBlockSpace.block, CycleBlockSpace.pos,
    hk, ↓reduceDIte]

private lemma cycleBlockNext_mkPair_of_not_lt {r : ℕ} {N : Fin r → ℕ} (i : Fin r)
    (k : Fin (N i + 1)) (hk : ¬ (k.1 + 1 < N i + 1)) :
    cycleBlockNext (CycleBlockSpace.mkPair (N := N) i k : CycleBlockSpace.{u} N) =
      CycleBlockSpace.mkPair i ⟨0, Nat.zero_lt_succ (N i)⟩ := by
  simp only [cycleBlockNext, CycleBlockSpace.mkPair, CycleBlockSpace.block, CycleBlockSpace.pos,
    hk, ↓reduceDIte]

private lemma cycleBlockPrev_mkPair_of_eq_zero {r : ℕ} {N : Fin r → ℕ} (i : Fin r)
    (k : Fin (N i + 1)) (hk : k.1 = 0) :
    cycleBlockPrev (CycleBlockSpace.mkPair (N := N) i k : CycleBlockSpace.{u} N) =
      CycleBlockSpace.mkPair i ⟨N i, Nat.lt_succ_self (N i)⟩ := by
  simp only [cycleBlockPrev, CycleBlockSpace.mkPair, CycleBlockSpace.block, CycleBlockSpace.pos,
    hk, ↓reduceDIte]

private lemma cycleBlockPrev_mkPair_of_ne_zero {r : ℕ} {N : Fin r → ℕ} (i : Fin r)
    (k : Fin (N i + 1)) (hk : k.1 ≠ 0) :
    cycleBlockPrev (CycleBlockSpace.mkPair (N := N) i k : CycleBlockSpace.{u} N) =
      CycleBlockSpace.mkPair i ⟨k.1 - 1, by
        have hlt := k.2
        omega⟩ := by
  simp only [cycleBlockPrev, CycleBlockSpace.mkPair, CycleBlockSpace.block, CycleBlockSpace.pos,
    hk, ↓reduceDIte]

private lemma cycleBlockPrev_cycleBlockNext {r : ℕ} {N : Fin r → ℕ} (u : CycleBlockSpace.{u} N) :
    cycleBlockPrev (cycleBlockNext u) = u := by
  rcases u with ⟨⟨⟨i, k⟩⟩⟩
  change cycleBlockPrev (cycleBlockNext (CycleBlockSpace.mkPair i k)) = CycleBlockSpace.mkPair i k
  by_cases h : k.1 + 1 < N i + 1
  · rw [cycleBlockNext_mkPair_of_lt i k h,
      cycleBlockPrev_mkPair_of_ne_zero i ⟨k.1 + 1, h⟩ (Nat.succ_ne_zero k.1)]
    rfl
  · rw [cycleBlockNext_mkPair_of_not_lt i k h,
      cycleBlockPrev_mkPair_of_eq_zero i ⟨0, Nat.zero_lt_succ (N i)⟩ rfl]
    apply congrArg (CycleBlockSpace.mkPair i)
    apply Fin.ext
    change N i = k.1
    have hk := k.2
    omega

private lemma cycleBlockNext_cycleBlockPrev {r : ℕ} {N : Fin r → ℕ} (u : CycleBlockSpace.{u} N) :
    cycleBlockNext (cycleBlockPrev u) = u := by
  rcases u with ⟨⟨⟨i, k⟩⟩⟩
  change cycleBlockNext (cycleBlockPrev (CycleBlockSpace.mkPair i k)) = CycleBlockSpace.mkPair i k
  by_cases hk : k.1 = 0
  · rw [cycleBlockPrev_mkPair_of_eq_zero i k hk,
      cycleBlockNext_mkPair_of_not_lt i ⟨N i, Nat.lt_succ_self (N i)⟩ (lt_irrefl _)]
    exact congrArg (CycleBlockSpace.mkPair i) (Fin.ext hk.symm)
  · rw [cycleBlockPrev_mkPair_of_ne_zero i k hk]
    have hlt : (k.1 - 1) + 1 < N i + 1 := by
      have hk2 := k.2
      omega
    rw [cycleBlockNext_mkPair_of_lt i ⟨k.1 - 1, _⟩ hlt]
    apply congrArg (CycleBlockSpace.mkPair i)
    apply Fin.ext
    change (k.1 - 1) + 1 = k.1
    omega

/-- Cyclic block permutation on `CycleBlockSpace N` advancing each block coordinate modulo
$N_i + 1$. -/
def cycleBlockPerm {r : ℕ} (N : Fin r → ℕ) : Equiv.Perm (CycleBlockSpace.{u} N) where
  toFun := cycleBlockNext
  invFun := cycleBlockPrev
  left_inv := by exact cycleBlockPrev_cycleBlockNext
  right_inv := by exact cycleBlockNext_cycleBlockPrev

/-- Forward application of `cycleBlockPerm N` equals `cycleBlockNext`. -/
@[simp, grind =]
theorem cycleBlockPerm_apply {r : ℕ} {N : Fin r → ℕ} (u : CycleBlockSpace.{u} N) :
    cycleBlockPerm N u = cycleBlockNext u :=
  rfl

/-- Inverse application of `cycleBlockPerm N` equals `cycleBlockPrev`. -/
@[simp, grind =]
theorem cycleBlockPerm_symm_apply {r : ℕ} {N : Fin r → ℕ} (u : CycleBlockSpace.{u} N) :
    (cycleBlockPerm N).symm u = cycleBlockPrev u :=
  rfl

private lemma iterate_cycleBlockNext_mkPair_of_add_le {r : ℕ} {N : Fin r → ℕ} (i : Fin r) :
    ∀ (m k : ℕ) (hk : k < N i + 1) (hkm : k + m ≤ N i),
      (cycleBlockNext : CycleBlockSpace.{u} N → CycleBlockSpace.{u} N)^[m]
        (CycleBlockSpace.mkPair i ⟨k, hk⟩) =
        CycleBlockSpace.mkPair i ⟨k + m, Nat.lt_succ_of_le hkm⟩
  | 0, k, hk, _ => by simp
  | m + 1, k, hk, hkm => by
    have hkm0 : k + m ≤ N i := by omega
    have hlt : (k + m) + 1 < N i + 1 := by omega
    rw [Function.iterate_succ_apply', iterate_cycleBlockNext_mkPair_of_add_le i m k hk hkm0,
      cycleBlockNext_mkPair_of_lt i ⟨k + m, Nat.lt_succ_of_le hkm0⟩ hlt]
    exact congrArg (CycleBlockSpace.mkPair i) (Fin.ext (Nat.add_assoc k m 1))

/-- Every point $u \in \mathrm{CycleBlockSpace}(N)$ is periodic of period $N_{u.\mathrm{block}} + 1$
under `cycleBlockPerm N`. -/
theorem isPeriodicPt_cycleBlockPerm {r : ℕ} {N : Fin r → ℕ} (u : CycleBlockSpace.{u} N) :
    Function.IsPeriodicPt (⇑(cycleBlockPerm N)) (N u.block + 1) u := by
  rcases u with ⟨⟨⟨i, k⟩⟩⟩
  change (cycleBlockNext : CycleBlockSpace.{u} N → CycleBlockSpace.{u} N)^[N i + 1]
    (CycleBlockSpace.mkPair i k) = CycleBlockSpace.mkPair i k
  have hk := k.2
  have hsplit : N i + 1 = k.1 + (1 + (N i - k.1)) := by omega
  have hle1 : k.1 + (N i - k.1) ≤ N i := by omega
  have htop : k.1 + (N i - k.1) = N i := by omega
  have hle2 : 0 + k.1 ≤ N i := by omega
  rw [hsplit, Function.iterate_add_apply, Function.iterate_add_apply,
    iterate_cycleBlockNext_mkPair_of_add_le i (N i - k.1) k.1 k.2 hle1]
  have hmk :
      (CycleBlockSpace.mkPair (N := N) i ⟨k.1 + (N i - k.1), Nat.lt_succ_of_le hle1⟩ :
        CycleBlockSpace.{u} N) =
      CycleBlockSpace.mkPair i ⟨N i, Nat.lt_succ_self (N i)⟩ :=
    congrArg (CycleBlockSpace.mkPair i) (Fin.ext htop)
  rw [hmk, Function.iterate_one,
    cycleBlockNext_mkPair_of_not_lt i ⟨N i, Nat.lt_succ_self (N i)⟩ (lt_irrefl _),
    iterate_cycleBlockNext_mkPair_of_add_le i k.1 0 (Nat.zero_lt_succ (N i)) hle2]
  exact congrArg (CycleBlockSpace.mkPair i) (Fin.ext (Nat.zero_add k.1))

/-- Every point of `CycleBlockSpace N` belongs to `Function.periodicPts (⇑(cycleBlockPerm N))`. -/
theorem mem_periodicPts_cycleBlockPerm {r : ℕ} {N : Fin r → ℕ} (u : CycleBlockSpace.{u} N) :
    u ∈ Function.periodicPts (⇑(cycleBlockPerm N)) :=
  Function.mk_mem_periodicPts (Nat.succ_pos _) (isPeriodicPt_cycleBlockPerm u)

/-- Perturbed pullback distance $\rho(u, v) = d(q(u), q(v)) + \alpha\,\eta(u, v)$ on
`CycleBlockSpace N`, equal to $0$ when $u = v$ and $d(q(u), q(v)) + \alpha$ when $u \ne v$. -/
def cycleBlockDist {X : Type v} [Dist X] {r : ℕ} (f : X → X) (a : Fin r → X) (α : ℝ)
    {N : Fin r → ℕ} (u v : CycleBlockSpace.{u} N) : ℝ :=
  if u = v then 0 else dist (cycleBlockEval f a u) (cycleBlockEval f a v) + α

/-- Definitional unfolding of `cycleBlockDist`. -/
theorem cycleBlockDist_def {X : Type v} [Dist X] {r : ℕ} (f : X → X) (a : Fin r → X) (α : ℝ)
    {N : Fin r → ℕ} (u v : CycleBlockSpace.{u} N) :
    cycleBlockDist f a α u v =
      if u = v then 0 else dist (cycleBlockEval f a u) (cycleBlockEval f a v) + α :=
  rfl

/-- Self-distance under `cycleBlockDist` vanishes. -/
@[simp, grind =]
theorem cycleBlockDist_self {X : Type v} [Dist X] {r : ℕ} (f : X → X) (a : Fin r → X) (α : ℝ)
    {N : Fin r → ℕ} (u : CycleBlockSpace.{u} N) :
    cycleBlockDist f a α u u = 0 := by
  simp [cycleBlockDist]

/-- For distinct points $u \ne v$, `cycleBlockDist` equals $d(q(u), q(v)) + \alpha$. -/
theorem cycleBlockDist_of_ne {X : Type v} [Dist X] {r : ℕ} (f : X → X) (a : Fin r → X) (α : ℝ)
    {N : Fin r → ℕ} {u v : CycleBlockSpace.{u} N} (huv : u ≠ v) :
    cycleBlockDist f a α u v = dist (cycleBlockEval f a u) (cycleBlockEval f a v) + α := by
  simp only [cycleBlockDist]
  split_ifs with h
  · exact absurd h huv
  · rfl

private lemma cycleBlockDist_nonneg {X : Type v} [PseudoMetricSpace X] {r : ℕ} (f : X → X)
    (a : Fin r → X) {α : ℝ} (hα : 0 < α) {N : Fin r → ℕ} (u v : CycleBlockSpace.{u} N) :
    0 ≤ cycleBlockDist f a α u v := by
  simp only [cycleBlockDist]
  split_ifs
  · exact le_rfl
  · linarith [dist_nonneg (x := cycleBlockEval f a u) (y := cycleBlockEval f a v)]

private lemma dist_cycleBlockEval_le_cycleBlockDist {X : Type v} [PseudoMetricSpace X] {r : ℕ}
    (f : X → X) (a : Fin r → X) {α : ℝ} (hα : 0 < α) {N : Fin r → ℕ}
    (u v : CycleBlockSpace.{u} N) :
    dist (cycleBlockEval f a u) (cycleBlockEval f a v) ≤ cycleBlockDist f a α u v := by
  simp only [cycleBlockDist]
  split_ifs with huv
  · subst huv
    simp
  · linarith

private lemma cycleBlockDist_le_dist_cycleBlockEval_add {X : Type v} [PseudoMetricSpace X] {r : ℕ}
    (f : X → X) (a : Fin r → X) {α : ℝ} (hα : 0 < α) {N : Fin r → ℕ}
    (u v : CycleBlockSpace.{u} N) :
    cycleBlockDist f a α u v ≤ dist (cycleBlockEval f a u) (cycleBlockEval f a v) + α := by
  simp only [cycleBlockDist]
  split_ifs with huv
  · subst huv
    linarith [dist_self (cycleBlockEval f a u)]
  · exact le_rfl

private lemma abs_dist_cycleBlockEval_sub_cycleBlockDist_le {X : Type v} [PseudoMetricSpace X]
    {r : ℕ} (f : X → X) (a : Fin r → X) {α : ℝ} (hα : 0 < α) {N : Fin r → ℕ}
    (u v : CycleBlockSpace.{u} N) :
    |dist (cycleBlockEval f a u) (cycleBlockEval f a v) - cycleBlockDist f a α u v| ≤ α := by
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith [cycleBlockDist_le_dist_cycleBlockEval_add f a hα u v]
  · linarith [dist_cycleBlockEval_le_cycleBlockDist f a hα u v]

/-- Metric space structure on `CycleBlockSpace N` induced by the perturbed pullback distance
`cycleBlockDist f a α` for $\alpha > 0$. -/
@[instance_reducible]
noncomputable def cycleBlockMetricSpace {X : Type v} [MetricSpace X] {r : ℕ} (f : X → X)
    (a : Fin r → X) {α : ℝ} (hα : 0 < α) (N : Fin r → ℕ) :
    MetricSpace (CycleBlockSpace.{u} N) where
  dist := cycleBlockDist f a α
  dist_self := cycleBlockDist_self f a α
  dist_comm u v := by
    by_cases huv : u = v
    · subst huv
      rfl
    · rw [cycleBlockDist_of_ne f a α huv, cycleBlockDist_of_ne f a α (Ne.symm huv), dist_comm]
  dist_triangle u v w := by
    by_cases huw : u = w
    · subst huw
      rw [cycleBlockDist_self]
      exact add_nonneg (cycleBlockDist_nonneg f a hα u v) (cycleBlockDist_nonneg f a hα v u)
    · rw [cycleBlockDist_of_ne f a α huw]
      by_cases huv : u = v
      · subst huv
        rw [cycleBlockDist_self, zero_add, cycleBlockDist_of_ne f a α huw]
      · by_cases hvw : v = w
        · subst hvw
          rw [cycleBlockDist_self, add_zero, cycleBlockDist_of_ne f a α huv]
        · rw [cycleBlockDist_of_ne f a α huv, cycleBlockDist_of_ne f a α hvw]
          linarith [dist_triangle (cycleBlockEval f a u) (cycleBlockEval f a v)
            (cycleBlockEval f a w)]
  edist u v := ENNReal.ofReal (cycleBlockDist f a α u v)
  edist_dist _ _ := rfl
  eq_of_dist_eq_zero {u v} h := by
    by_contra huv
    rw [cycleBlockDist_of_ne f a α huv] at h
    linarith [dist_nonneg (x := cycleBlockEval f a u) (y := cycleBlockEval f a v)]

/-- The metric space `cycleBlockMetricSpace f a hα N` induces the discrete topology on
`CycleBlockSpace N`. -/
theorem discreteTopology_cycleBlockMetricSpace {X : Type v} [MetricSpace X] {r : ℕ} (f : X → X)
    (a : Fin r → X) {α : ℝ} (hα : 0 < α) (N : Fin r → ℕ) :
    @DiscreteTopology (CycleBlockSpace.{u} N)
      (cycleBlockMetricSpace f a hα N).toUniformSpace.toTopologicalSpace := by
  let _ : MetricSpace (CycleBlockSpace.{u} N) := cycleBlockMetricSpace f a hα N
  refine discreteTopology_iff_isOpen_singleton.mpr fun u ↦ ?_
  have hball : Metric.ball u α = {u} := by
    ext v
    simp only [Metric.mem_ball, Set.mem_singleton_iff]
    change cycleBlockDist f a α v u < α ↔ v = u
    simp only [cycleBlockDist]
    split_ifs with hvu
    · exact ⟨fun _ ↦ hvu, fun _ ↦ hα⟩
    · refine ⟨fun hlt ↦ absurd hlt (not_lt.mpr ?_), fun h ↦ absurd h hvu⟩
      linarith [dist_nonneg (x := cycleBlockEval f a v) (y := cycleBlockEval f a u)]
  rw [← hball]
  exact Metric.isOpen_ball

/-- Homeomorphism $g_\delta : Y_\delta \simeq_t Y_\delta$ on `CycleBlockSpace N` (equipped with
`cycleBlockMetricSpace f a hα N`) induced by `cycleBlockPerm N`. -/
noncomputable def cycleBlockHomeomorph {X : Type v} [MetricSpace X] {r : ℕ} (f : X → X)
    (a : Fin r → X) {α : ℝ} (hα : 0 < α) (N : Fin r → ℕ) :
    @Homeomorph (CycleBlockSpace.{u} N) (CycleBlockSpace.{u} N)
      (cycleBlockMetricSpace f a hα N).toUniformSpace.toTopologicalSpace
      (cycleBlockMetricSpace f a hα N).toUniformSpace.toTopologicalSpace := by
  let _ : MetricSpace (CycleBlockSpace.{u} N) := cycleBlockMetricSpace f a hα N
  have _ : DiscreteTopology (CycleBlockSpace.{u} N) :=
    discreteTopology_cycleBlockMetricSpace f a hα N
  exact
    { toEquiv := cycleBlockPerm N
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }

/-- Every point $u \in \mathrm{CycleBlockSpace}(N)$ is periodic of period $N_{u.\mathrm{block}} + 1$
under `cycleBlockHomeomorph f a hα N`. -/
theorem isPeriodicPt_cycleBlockHomeomorph {X : Type v} [MetricSpace X] {r : ℕ} (f : X → X)
    (a : Fin r → X) {α : ℝ} (hα : 0 < α) {N : Fin r → ℕ} (u : CycleBlockSpace.{u} N) :
    Function.IsPeriodicPt (⇑(cycleBlockHomeomorph f a hα N)) (N u.block + 1) u :=
  isPeriodicPt_cycleBlockPerm u

/-- Every point of `CycleBlockSpace N` belongs to
`Function.periodicPts` of `cycleBlockHomeomorph f a hα N`. -/
theorem mem_periodicPts_cycleBlockHomeomorph {X : Type v} [MetricSpace X] {r : ℕ} (f : X → X)
    (a : Fin r → X) {α : ℝ} (hα : 0 < α) {N : Fin r → ℕ} (u : CycleBlockSpace.{u} N) :
    u ∈ Function.periodicPts (⇑(cycleBlockHomeomorph f a hα N)) :=
  mem_periodicPts_cycleBlockPerm u

private lemma dist_cycleBlockEval_perm_lt {X : Type v} [MetricSpace X] {r : ℕ} (f : X → X)
    (a : Fin r → X) {N : Fin r → ℕ} {ε : ℝ} (hε : 0 < ε)
    (hclose : ∀ i : Fin r, dist (f^[N i + 1] (a i)) (a i) < ε) (u : CycleBlockSpace.{u} N) :
    dist (cycleBlockEval f a (cycleBlockPerm N u)) (f (cycleBlockEval f a u)) < ε := by
  rcases u with ⟨⟨⟨i, k⟩⟩⟩
  change dist (cycleBlockEval f a (cycleBlockPerm N (CycleBlockSpace.mkPair i k)))
    (f (cycleBlockEval f a (CycleBlockSpace.mkPair i k))) < ε
  rw [cycleBlockPerm_apply]
  by_cases h : k.1 + 1 < N i + 1
  · rw [cycleBlockNext_mkPair_of_lt i k h, cycleBlockEval_mkPair, cycleBlockEval_mkPair,
      Function.iterate_succ_apply', dist_self]
    exact hε
  · rw [cycleBlockNext_mkPair_of_not_lt i k h, cycleBlockEval_mkPair, cycleBlockEval_mkPair]
    have hk_eq : k.1 = N i := by
      have hk := k.2
      omega
    rw [Function.iterate_zero, id_eq, hk_eq, ← Function.iterate_succ_apply' f (N i) (a i),
      dist_comm]
    exact hclose i

private lemma hausdorffDist_univ_lt_of_subset {Z : Type*} [MetricSpace Z] [CompactSpace Z]
    {A B : Set Z} {c : ℝ} (hA : A.Nonempty) (hAB : A ⊆ B)
    (hlt : Metric.hausdorffDist A Set.univ < c) :
    Metric.hausdorffDist B Set.univ < c := by
  have hhd_nonneg : 0 ≤ Metric.hausdorffDist A Set.univ := Metric.hausdorffDist_nonneg
  set m : ℝ := (Metric.hausdorffDist A Set.univ + c) / 2 with hm_def
  have hm_nonneg : 0 ≤ m := by linarith [hm_def]
  have hA_lt_m : Metric.hausdorffDist A Set.univ < m := by linarith [hm_def]
  have hm_lt_c : m < c := by linarith [hm_def]
  obtain ⟨z₀, hz₀⟩ := hA
  have hfin : Metric.hausdorffEDist A Set.univ ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded ⟨z₀, hz₀⟩ ⟨z₀, Set.mem_univ z₀⟩
      (isCompact_univ.isBounded.subset (Set.subset_univ A)) isCompact_univ.isBounded
  refine (Metric.hausdorffDist_le_of_mem_dist hm_nonneg
    (fun b _ ↦ ⟨b, Set.mem_univ b, by simpa only [dist_self] using hm_nonneg⟩)
    fun z _ ↦ ?_).trans_lt hm_lt_c
  obtain ⟨w, hwA, hwz⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt' (Set.mem_univ z) hA_lt_m hfin
  rw [dist_comm] at hwz
  exact ⟨w, hAB hwA, hwz.le⟩

/-- General finite cycle-block $d_{GH^0}$-approximation engine: if $r > 0$ finite orbit blocks
$\{f^k(a_i) : 0 \le k \le N_i\}$ jointly cover $X$ within Hausdorff distance $2\alpha$ and each
block nearly closes with $d(f^{N_i + 1}(a_i), a_i) < \delta / 3$ at uniform-continuity scale
$\beta > 2\alpha$ and $0 < \alpha < \delta / 9$, then the finite disjoint-cycle homeomorphism
$g_\delta : Y_\delta \simeq_t Y_\delta$ satisfies $d_{GH^0}(f, g_\delta) < \delta$, has all points
periodic, and has zero topological entropy. -/
theorem exists_finite_periodic_c0GH_lt_of_cycle_blocks_eval {X : Type u} [MetricSpace X]
    [CompactSpace X] [Nonempty X] (f : X ≃ₜ X) {δ β α : ℝ} (hδ : 0 < δ) (hα : 0 < α)
    (hαδ : α < δ / 9) (hαβ : α < β / 2)
    (hβ : ∀ x y : X, dist x y < β → dist (f x) (f y) < δ / 3) {r : ℕ} (hr : 0 < r)
    (a : Fin r → X) (N : Fin r → ℕ)
    (hdense :
      Metric.hausdorffDist
        (Set.range (cycleBlockEval (⇑f) a (N := N) : CycleBlockSpace.{u} N → X)) Set.univ < 2 * α)
    (hclose : ∀ i : Fin r, dist ((⇑f)^[N i + 1] (a i)) (a i) < δ / 3) :
    ∃ (Y : Type u) (_ : MetricSpace Y) (_ : CompactSpace Y) (_ : Nonempty Y) (_ : Finite Y)
      (g : Y ≃ₜ Y),
      c0GromovHausdorffDist (⇑f) (⇑g) < δ ∧
        (∀ y : Y, y ∈ Function.periodicPts (⇑g)) ∧
        Dynamics.coverEntropy (⇑g) Set.univ = 0 := by
  let Y : Type u := CycleBlockSpace.{u} N
  let _ : MetricSpace Y := cycleBlockMetricSpace (⇑f) a hα N
  have _ : Nonempty Y := cycleBlockSpace_nonempty hr N
  let g : Y ≃ₜ Y := cycleBlockHomeomorph (⇑f) a hα N
  let q : Y → X := cycleBlockEval (⇑f) a
  have hq_2α : IsDeltaIsometry (2 * α) q :=
    isDeltaIsometry_of_bounds hdense (by linarith) fun u v ↦
      abs_dist_cycleBlockEval_sub_cycleBlockDist_le (⇑f) a hα u v
  have hq_iso : IsDeltaIsometry δ q := hq_2α.mono (by linarith)
  have hqg_pt : ∀ u : Y, dist (q (g u)) (f (q u)) < δ / 3 :=
    dist_cycleBlockEval_perm_lt (⇑f) a (by positivity) hclose
  have hqg : uniformDist (q ∘ ⇑g) (⇑f ∘ q) < δ :=
    uniformDist_lt_of_forall_le_of_lt (fun u ↦ (hqg_pt u).le) (by linarith)
  choose jX hjX using fun x : X ↦ hq_2α.exists_dist_lt x
  have hjX_hd : Metric.hausdorffDist (Set.range jX) Set.univ < δ := by
    refine (Metric.hausdorffDist_le_of_mem_dist (by linarith : 0 ≤ 3 * α)
      (fun u _ ↦ ⟨u, Set.mem_univ u, by simpa only [dist_self] using (by linarith : 0 ≤ 3 * α)⟩)
      fun y _ ↦ ⟨jX (q y), Set.mem_range_self (q y), ?_⟩).trans_lt (by linarith)
    have hρ : dist y (jX (q y)) ≤ dist (q y) (q (jX (q y))) + α :=
      cycleBlockDist_le_dist_cycleBlockEval_add (⇑f) a hα y (jX (q y))
    linarith [hjX (q y)]
  have hjX_iso : IsDeltaIsometry δ jX := by
    refine isDeltaIsometry_of_bounds hjX_hd (by linarith : 5 * α < δ) fun x x' ↦ ?_
    have hρ : |dist (jX x) (jX x') - dist (q (jX x)) (q (jX x'))| ≤ α := by
      rw [abs_sub_comm]
      exact abs_dist_cycleBlockEval_sub_cycleBlockDist_le (⇑f) a hα (jX x) (jX x')
    have hρ' := abs_le.mp hρ
    have ht1 : dist (q (jX x)) (q (jX x')) ≤
        dist (q (jX x)) x + dist x x' + dist x' (q (jX x')) :=
      dist_triangle4 (q (jX x)) x x' (q (jX x'))
    have ht2 : dist x x' ≤
        dist x (q (jX x)) + dist (q (jX x)) (q (jX x')) + dist (q (jX x')) x' :=
      dist_triangle4 x (q (jX x)) (q (jX x')) x'
    rw [dist_comm (q (jX x)) x] at ht1
    rw [dist_comm (q (jX x')) x'] at ht2
    refine abs_le.mpr ⟨?_, ?_⟩
    · linarith [hρ'.1, ht2, hjX x, hjX x']
    · linarith [hρ'.2, ht1, hjX x, hjX x']
  have hgjX : uniformDist (⇑g ∘ jX) (jX ∘ ⇑f) < δ := by
    refine uniformDist_lt_of_forall_le_of_lt (C := 3 * α + 2 * δ / 3) (fun x ↦ ?_) (by linarith)
    change dist (g (jX x)) (jX (f x)) ≤ 3 * α + 2 * δ / 3
    have hρ : dist (g (jX x)) (jX (f x)) ≤ dist (q (g (jX x))) (q (jX (f x))) + α :=
      cycleBlockDist_le_dist_cycleBlockEval_add (⇑f) a hα (g (jX x)) (jX (f x))
    have ht : dist (q (g (jX x))) (q (jX (f x))) ≤
        dist (q (g (jX x))) (f (q (jX x))) + dist (f (q (jX x))) (f x) +
          dist (f x) (q (jX (f x))) :=
      dist_triangle4 (q (g (jX x))) (f (q (jX x))) (f x) (q (jX (f x)))
    have hqx : dist (q (jX x)) x < β := by
      rw [dist_comm]
      linarith [hjX x]
    have hfx : dist (f (q (jX x))) (f x) < δ / 3 := hβ (q (jX x)) x hqx
    linarith [hqg_pt (jX x), hjX (f x)]
  refine ⟨Y, inferInstance, inferInstance, inferInstance, inferInstance, g, ?_, ?_, ?_⟩
  · exact c0GromovHausdorffDist_lt_iff.mpr ⟨jX, q, hjX_iso, hq_iso, hgjX, hqg⟩
  · exact mem_periodicPts_cycleBlockHomeomorph (⇑f) a hα
  · exact coverEntropy_univ_eq_zero_of_finite (⇑g)

/-- Finite cycle-block $d_{GH^0}$-approximation engine from $2\alpha$-dense block basepoints:
if $a : \mathrm{Fin}\,r \to X$ ($r > 0$) has $d_H(\mathrm{range}(a), X) < 2\alpha$ and each orbit
block satisfies $d(f^{N_i + 1}(a_i), a_i) < \delta / 3$ with $0 < \alpha < \min(\delta / 9,
\beta / 2)$, then there exists a nonempty finite compact metric space $Y$ and a homeomorphism
$g : Y \simeq_t Y$ with $d_{GH^0}(f, g) < \delta$, all points periodic, and zero topological
entropy. -/
theorem exists_finite_periodic_c0GH_lt_of_cycle_blocks {X : Type u} [MetricSpace X]
    [CompactSpace X] [Nonempty X] (f : X ≃ₜ X) {δ β α : ℝ} (hδ : 0 < δ) (hα : 0 < α)
    (hαδ : α < δ / 9) (hαβ : α < β / 2)
    (hβ : ∀ x y : X, dist x y < β → dist (f x) (f y) < δ / 3) {r : ℕ} (hr : 0 < r)
    (a : Fin r → X) (ha : Metric.hausdorffDist (Set.range a) Set.univ < 2 * α)
    (N : Fin r → ℕ) (hclose : ∀ i : Fin r, dist ((⇑f)^[N i + 1] (a i)) (a i) < δ / 3) :
    ∃ (Y : Type u) (_ : MetricSpace Y) (_ : CompactSpace Y) (_ : Nonempty Y) (_ : Finite Y)
      (g : Y ≃ₜ Y),
      c0GromovHausdorffDist (⇑f) (⇑g) < δ ∧
        (∀ y : Y, y ∈ Function.periodicPts (⇑g)) ∧
        Dynamics.coverEntropy (⇑g) Set.univ = 0 := by
  have _ : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have hdense :
      Metric.hausdorffDist
        (Set.range (cycleBlockEval (⇑f) a (N := N) : CycleBlockSpace.{u} N → X)) Set.univ <
        2 * α :=
    hausdorffDist_univ_lt_of_subset (Set.range_nonempty a)
      (range_subset_range_cycleBlockEval (⇑f) a N) ha
  exact exists_finite_periodic_c0GH_lt_of_cycle_blocks_eval f hδ hα hαδ hαβ hβ hr a N hdense hclose

end CycleBlockEngine

/-! ### Section 3.2: Zero-entropy and periodic $d_{GH^0}$ approximation under full support -/

section FullSupportApproximation

private def homeomorphIterate {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X) : ℕ → (X ≃ₜ X)
  | 0 => Homeomorph.refl X
  | n + 1 => (homeomorphIterate f n).trans f

private lemma coe_homeomorphIterate {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X) :
    ∀ n : ℕ, (⇑(homeomorphIterate f n) : X → X) = (⇑f)^[n]
  | 0 => rfl
  | n + 1 => by
    ext x
    change f (homeomorphIterate f n x) = (⇑f)^[n + 1] x
    rw [Function.iterate_succ_apply', ← coe_homeomorphIterate f n]

private lemma image_support_homeomorphIterate {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] (f : X ≃ₜ X) {μ : Measure X} (hμ : MeasurePreserving (⇑f) μ μ) :
    ∀ n : ℕ, (⇑f)^[n] '' μ.support = μ.support
  | 0 => by simp
  | n + 1 => by
    rw [Function.iterate_succ', Set.image_comp, image_support_homeomorphIterate f hμ n,
      image_support_eq_of_homeomorph f hμ]

private lemma range_iterate_shift_eq_image {X : Type*} (f : X → X) (z : X) (ℓ : ℕ) :
    (Set.range fun n : ℕ ↦ f^[n] (f^[ℓ] z)) = f^[ℓ] '' Set.range (fun n : ℕ ↦ f^[n] z) := by
  ext y
  simp only [Set.mem_range, Set.mem_image, exists_exists_eq_and]
  refine ⟨fun ⟨n, hn⟩ ↦ ⟨n, ?_⟩, fun ⟨n, hn⟩ ↦ ⟨n, ?_⟩⟩
  · rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply]
    exact hn
  · rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply]
    exact hn

private lemma exists_fin_net_le_of_compact {X : Type u} [MetricSpace X] [CompactSpace X]
    [Nonempty X] {α : ℝ} (hα : 0 < α) :
    ∃ (r : ℕ) (_ : 0 < r) (x : Fin r → X) (c : ℝ),
      0 ≤ c ∧ c < α ∧ ∀ z : X, ∃ i : Fin r, dist z (x i) ≤ c := by
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun z : X ↦ Metric.ball z α)
    (fun _ ↦ Metric.isOpen_ball) (fun z _ ↦ Set.mem_iUnion.mpr ⟨z, Metric.mem_ball_self hα⟩)
  obtain ⟨z₀⟩ := ‹Nonempty X›
  have ht_ne : t.Nonempty := by
    have hz₀ := ht (Set.mem_univ z₀)
    obtain ⟨w, hw_mem⟩ := Set.mem_iUnion.mp hz₀
    obtain ⟨hw_t, _⟩ := Set.mem_iUnion.mp hw_mem
    exact ⟨w, hw_t⟩
  let r : ℕ := t.card
  have hr : 0 < r := Finset.card_pos.mpr ht_ne
  let e : Fin r ≃ ↥t := t.equivFin.symm
  let x : Fin r → X := fun i ↦ (e i).1
  have hcover : ∀ z : X, ∃ i : Fin r, dist z (x i) < α := fun z ↦ by
    have hz := ht (Set.mem_univ z)
    obtain ⟨w, hw_mem⟩ := Set.mem_iUnion.mp hz
    obtain ⟨hw_t, hz_ball⟩ := Set.mem_iUnion.mp hw_mem
    refine ⟨e.symm ⟨w, hw_t⟩, ?_⟩
    simpa only [x, Equiv.apply_symm_apply, Metric.mem_ball] using hz_ball
  have _ : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  obtain ⟨z_max, -, hz_max⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (Metric.continuous_infDist_pt (Set.range x)).continuousOn
  let c : ℝ := Metric.infDist z_max (Set.range x)
  have hc_nonneg : 0 ≤ c := Metric.infDist_nonneg
  obtain ⟨i_max, hi_max⟩ := hcover z_max
  have hc_lt : c < α :=
    (Metric.infDist_le_dist_of_mem (Set.mem_range_self i_max)).trans_lt hi_max
  refine ⟨r, hr, x, c, hc_nonneg, hc_lt, fun z ↦ ?_⟩
  obtain ⟨_, ⟨i, rfl⟩, hdist_eq⟩ := (Set.finite_range x).isCompact.exists_infDist_eq_dist
    (Set.range_nonempty x) z
  refine ⟨i, ?_⟩
  rw [← hdist_eq]
  exact isMaxOn_iff.mp hz_max z (Set.mem_univ z)

private lemma nonempty_of_exists_prob {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] : Nonempty X := by
  by_contra! h
  have hempty : (Set.univ : Set X) = ∅ := Set.eq_empty_of_isEmpty Set.univ
  have h1 : μ Set.univ = 1 := measure_univ
  rw [hempty, measure_empty] at h1
  exact zero_ne_one h1

/-- Periodic zero-entropy $C^0$-Gromov--Hausdorff approximation of homeomorphisms admitting an
invariant Borel probability measure with full support: for every $\delta > 0$, there exist a
nonempty finite compact metric space $Y_\delta$ and a homeomorphism
$g_\delta : Y_\delta \simeq_t Y_\delta$ such that $d_{GH^0}(f, g_\delta) < \delta$, every point of
$Y_\delta$ is periodic for $g_\delta$, and $h_{\mathrm{top}}(g_\delta) = 0$. -/
theorem exists_c0GH_lt_and_periodic_and_coverEntropy_zero_of_full_support {X : Type u}
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] (f : X ≃ₜ X)
    (hμ : ∃ μ : Measure X, IsProbabilityMeasure μ ∧ MeasurePreserving (⇑f) μ μ ∧
      μ.support = Set.univ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (Y : Type u) (_ : MetricSpace Y) (_ : CompactSpace Y) (_ : Nonempty Y) (_ : Finite Y)
      (g : Y ≃ₜ Y),
      c0GromovHausdorffDist (⇑f) (⇑g) < δ ∧
        (∀ y : Y, y ∈ Function.periodicPts (⇑g)) ∧
        Dynamics.coverEntropy (⇑g) Set.univ = 0 := by
  obtain ⟨μ, hprob, hmp, hsupp⟩ := hμ
  let _ : IsProbabilityMeasure μ := hprob
  have _ : Nonempty X := nonempty_of_exists_prob μ
  have _ : μ.IsOpenPosMeasure := (support_eq_univ_iff_isOpenPosMeasure μ).mp hsupp
  obtain ⟨β, hβ_pos, hβ_uc⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) (δ / 3) (by positivity)
  have hβ : ∀ x y : X, dist x y < β → dist (f x) (f y) < δ / 3 := fun _ _ hxy ↦ hβ_uc hxy
  have hmin_pos : 0 < min (δ / 9) (β / 2) := lt_min (by positivity) (by positivity)
  let α : ℝ := min (δ / 9) (β / 2) / 2
  have hα : 0 < α := half_pos hmin_pos
  have hαδ : α < δ / 9 := (half_lt_self hmin_pos).trans_le (min_le_left _ _)
  have hαβ : α < β / 2 := (half_lt_self hmin_pos).trans_le (min_le_right _ _)
  obtain ⟨r, hr, x, c, hc_nonneg, hc_lt, hx_net⟩ := exists_fin_net_le_of_compact (X := X) hα
  have hex_block : ∀ i : Fin r, ∃ (a_i : X) (N_i : ℕ),
      dist a_i (x i) < α ∧ dist ((⇑f)^[N_i + 1] a_i) a_i < δ / 3 := fun i ↦ by
    have hball_pos : 0 < μ (Metric.ball (x i) α) :=
      Metric.isOpen_ball.measure_pos μ ⟨x i, Metric.mem_ball_self hα⟩
    obtain ⟨μ_i, hprob_i, herg_i, hpos_i⟩ :=
      exists_ergodic_component_measure_pos hmp Metric.isOpen_ball.measurableSet hball_pos
    let _ : IsProbabilityMeasure μ_i := hprob_i
    have hball_supp : (Metric.ball (x i) α ∩ μ_i.support).Nonempty := by
      by_contra hnot
      rw [Set.not_nonempty_iff_eq_empty] at hnot
      have hsub : Metric.ball (x i) α ⊆ (μ_i.support)ᶜ := fun y hy ↦ fun hys ↦ by
        have hmem : y ∈ (∅ : Set X) := hnot ▸ ⟨hy, hys⟩
        exact hmem.elim
      exact hpos_i.ne' (measure_mono_null hsub (ae_iff.mp μ_i.support_mem_ae))
    obtain ⟨w, hw_ball, hw_supp⟩ := hball_supp
    obtain ⟨z_i, hz_supp, hz_cl⟩ := exists_dense_orbit_support_of_ergodic f.continuous herg_i
    obtain ⟨_, hℓ_ball, ℓ, rfl⟩ :=
      mem_closure_iff.mp (hz_cl.symm ▸ hw_supp) (Metric.ball (x i) α) Metric.isOpen_ball hw_ball
    let a_i : X := (⇑f)^[ℓ] z_i
    have ha_supp : a_i ∈ μ_i.support :=
      (mapsTo_support_of_measurePreserving f.continuous herg_i.toMeasurePreserving).iterate ℓ
        hz_supp
    have ha_cl : closure (Set.range fun n : ℕ ↦ (⇑f)^[n] a_i) = μ_i.support := by
      calc
        closure (Set.range fun n : ℕ ↦ (⇑f)^[n] a_i)
          = closure (⇑(homeomorphIterate f ℓ) '' Set.range (fun n : ℕ ↦ (⇑f)^[n] z_i)) := by
            rw [coe_homeomorphIterate, range_iterate_shift_eq_image]
        _ = ⇑(homeomorphIterate f ℓ) '' closure (Set.range (fun n : ℕ ↦ (⇑f)^[n] z_i)) :=
            ((homeomorphIterate f ℓ).image_closure _).symm
        _ = (⇑f)^[ℓ] '' μ_i.support := by rw [hz_cl, coe_homeomorphIterate]
        _ = μ_i.support := image_support_homeomorphIterate f herg_i.toMeasurePreserving ℓ
    have hsymm_supp : f.symm a_i ∈ μ_i.support :=
      symm_mem_support_of_homeomorph herg_i.toMeasurePreserving ha_supp
    obtain ⟨_, ⟨N_i, rfl⟩, hdist_symm⟩ :=
      Metric.mem_closure_iff.mp (ha_cl.symm ▸ hsymm_supp) β hβ_pos
    rw [dist_comm] at hdist_symm
    have hclose_i : dist ((⇑f)^[N_i + 1] a_i) a_i < δ / 3 := by
      have hstep := hβ ((⇑f)^[N_i] a_i) (f.symm a_i) hdist_symm
      rwa [← Function.iterate_succ_apply' (⇑f) N_i a_i, f.apply_symm_apply] at hstep
    exact ⟨a_i, N_i, Metric.mem_ball.mp hℓ_ball, hclose_i⟩
  choose a N ha_ball hclose using hex_block
  have ha_hd : Metric.hausdorffDist (Set.range a) Set.univ < 2 * α := by
    refine (Metric.hausdorffDist_le_of_mem_dist (by linarith : 0 ≤ c + α)
      (fun u _ ↦ ⟨u, Set.mem_univ u, by simpa only [dist_self] using (by linarith : 0 ≤ c + α)⟩)
      fun z _ ↦ ?_).trans_lt (by linarith)
    obtain ⟨i, hzi⟩ := hx_net z
    refine ⟨a i, Set.mem_range_self i, ?_⟩
    have hxa : dist (x i) (a i) < α := by
      rw [dist_comm]
      exact ha_ball i
    linarith [dist_triangle z (x i) (a i)]
  exact exists_finite_periodic_c0GH_lt_of_cycle_blocks f hδ hα hαδ hαβ hβ hr a ha_hd N hclose

/-- Convenience wrapper for `exists_c0GH_lt_and_periodic_and_coverEntropy_zero_of_full_support`
taking a specific invariant Borel probability measure $\mu$ with $\mathrm{supp}(\mu) = X$. -/
theorem exists_c0GH_lt_and_periodic_and_coverEntropy_zero_of_measure_full_support {X : Type u}
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] (f : X ≃ₜ X)
    (μ : Measure X) [IsProbabilityMeasure μ] (hμ_inv : MeasurePreserving (⇑f) μ μ)
    (hμ_supp : μ.support = Set.univ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (Y : Type u) (_ : MetricSpace Y) (_ : CompactSpace Y) (_ : Nonempty Y) (_ : Finite Y)
      (g : Y ≃ₜ Y),
      c0GromovHausdorffDist (⇑f) (⇑g) < δ ∧
        (∀ y : Y, y ∈ Function.periodicPts (⇑g)) ∧
        Dynamics.coverEntropy (⇑g) Set.univ = 0 :=
  exists_c0GH_lt_and_periodic_and_coverEntropy_zero_of_full_support f
    ⟨μ, inferInstance, hμ_inv, hμ_supp⟩ hδ

/-- Every homeomorphism $f : X \simeq_t X$ of a compact metric space admitting an invariant Borel
probability measure with full support can be approximated at any scale $\delta > 0$ in the
$C^0$-Gromov--Hausdorff distance by a homeomorphism $g_\delta : Y_\delta \simeq_t Y_\delta$ of a
nonempty compact metric space with zero topological entropy. -/
theorem exists_c0GH_lt_and_coverEntropy_zero_of_full_support {X : Type u} [MetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] (f : X ≃ₜ X)
    (hμ : ∃ μ : Measure X, IsProbabilityMeasure μ ∧ MeasurePreserving (⇑f) μ μ ∧
      μ.support = Set.univ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (Y : Type u) (_ : MetricSpace Y) (_ : CompactSpace Y) (_ : Nonempty Y) (g : Y ≃ₜ Y),
      c0GromovHausdorffDist (⇑f) (⇑g) < δ ∧ Dynamics.coverEntropy (⇑g) Set.univ = 0 := by
  obtain ⟨Y, instM, instC, instN, _, g, hgh, _, hent⟩ :=
    exists_c0GH_lt_and_periodic_and_coverEntropy_zero_of_full_support f hμ hδ
  exact ⟨Y, instM, instC, instN, g, hgh, hent⟩

/-- Convenience wrapper for `exists_c0GH_lt_and_coverEntropy_zero_of_full_support` taking a specific
invariant Borel probability measure $\mu$ with $\mathrm{supp}(\mu) = X$. -/
theorem exists_c0GH_lt_and_coverEntropy_zero_of_measure_full_support {X : Type u} [MetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] (f : X ≃ₜ X) (μ : Measure X)
    [IsProbabilityMeasure μ] (hμ_inv : MeasurePreserving (⇑f) μ μ)
    (hμ_supp : μ.support = Set.univ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (Y : Type u) (_ : MetricSpace Y) (_ : CompactSpace Y) (_ : Nonempty Y) (g : Y ≃ₜ Y),
      c0GromovHausdorffDist (⇑f) (⇑g) < δ ∧ Dynamics.coverEntropy (⇑g) Set.univ = 0 :=
  exists_c0GH_lt_and_coverEntropy_zero_of_full_support f ⟨μ, inferInstance, hμ_inv, hμ_supp⟩ hδ

/-- Sequential $C^0$-Gromov--Hausdorff approximation by finite periodic zero-entropy homeomorphisms
for any homeomorphism admitting an invariant Borel probability measure with full support. -/
theorem isC0GHApproximatedBy_periodicHomeomorphs_of_full_support {X : Type u} [MetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] (f : X ≃ₜ X)
    (hμ : ∃ μ : Measure X, IsProbabilityMeasure μ ∧ MeasurePreserving (⇑f) μ μ ∧
      μ.support = Set.univ) :
    IsC0GHApproximatedBy
      {M : CompactMetricMap.{u} |
        (∃ e : M.Carrier ≃ₜ M.Carrier, M.toContinuousMap = (e : C(M.Carrier, M.Carrier))) ∧
          Finite M.Carrier ∧
          (∀ y : M.Carrier, y ∈ Function.periodicPts M.toContinuousMap) ∧
          Dynamics.coverEntropy M.toContinuousMap Set.univ = 0}
      (⇑f) := by
  obtain ⟨μ₀, hprob₀, hmp₀, hsupp₀⟩ := hμ
  let _ : IsProbabilityMeasure μ₀ := hprob₀
  have _ : Nonempty X := nonempty_of_exists_prob μ₀
  refine isC0GHApproximatedBy_iff_forall_pos.mpr fun δ hδ ↦ ?_
  obtain ⟨Y, instM, instC, instN, instF, g, hgh, hper, hent⟩ :=
    exists_c0GH_lt_and_periodic_and_coverEntropy_zero_of_full_support f
      ⟨μ₀, hprob₀, hmp₀, hsupp₀⟩ hδ
  let _ : MetricSpace Y := instM
  let _ : CompactSpace Y := instC
  let _ : Nonempty Y := instN
  exact ⟨⟨Y, (g : C(Y, Y))⟩, ⟨⟨g, rfl⟩, instF, hper, hent⟩, hgh⟩

/-- Sequential $C^0$-Gromov--Hausdorff approximation by zero-entropy homeomorphisms for any
homeomorphism admitting an invariant Borel probability measure with full support. -/
theorem isC0GHApproximatedBy_zeroEntropyHomeomorphs_of_full_support {X : Type u} [MetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] (f : X ≃ₜ X)
    (hμ : ∃ μ : Measure X, IsProbabilityMeasure μ ∧ MeasurePreserving (⇑f) μ μ ∧
      μ.support = Set.univ) :
    IsC0GHApproximatedBy
      {M : CompactMetricMap.{u} |
        (∃ e : M.Carrier ≃ₜ M.Carrier, M.toContinuousMap = (e : C(M.Carrier, M.Carrier))) ∧
          Dynamics.coverEntropy M.toContinuousMap Set.univ = 0}
      (⇑f) := by
  obtain ⟨μ₀, hprob₀, hmp₀, hsupp₀⟩ := hμ
  let _ : IsProbabilityMeasure μ₀ := hprob₀
  have _ : Nonempty X := nonempty_of_exists_prob μ₀
  refine isC0GHApproximatedBy_iff_forall_pos.mpr fun δ hδ ↦ ?_
  obtain ⟨Y, instM, instC, instN, g, hgh, hent⟩ :=
    exists_c0GH_lt_and_coverEntropy_zero_of_full_support f ⟨μ₀, hprob₀, hmp₀, hsupp₀⟩ hδ
  let _ : MetricSpace Y := instM
  let _ : CompactSpace Y := instC
  let _ : Nonempty Y := instN
  exact ⟨⟨Y, (g : C(Y, Y))⟩, ⟨⟨g, rfl⟩, hent⟩, hgh⟩

/-- Convenience wrapper for `isC0GHApproximatedBy_zeroEntropyHomeomorphs_of_full_support` taking a
specific invariant Borel probability measure $\mu$ with $\mathrm{supp}(\mu) = X$. -/
theorem isC0GHApproximatedBy_zeroEntropyHomeomorphs_of_measure_full_support {X : Type u}
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] (f : X ≃ₜ X)
    (μ : Measure X) [IsProbabilityMeasure μ] (hμ_inv : MeasurePreserving (⇑f) μ μ)
    (hμ_supp : μ.support = Set.univ) :
    IsC0GHApproximatedBy
      {M : CompactMetricMap.{u} |
        (∃ e : M.Carrier ≃ₜ M.Carrier, M.toContinuousMap = (e : C(M.Carrier, M.Carrier))) ∧
          Dynamics.coverEntropy M.toContinuousMap Set.univ = 0}
      (⇑f) :=
  isC0GHApproximatedBy_zeroEntropyHomeomorphs_of_full_support f ⟨μ, inferInstance, hμ_inv, hμ_supp⟩

end FullSupportApproximation

/-! ### Section 3.3: Birkhoff transitivity and single-cycle periodic $d_{GH^0}$ approximation -/

section TransitivePeriodicApproximation

/-- Birkhoff's transitivity theorem for continuous self-maps of nonempty compact metric spaces:
every topologically transitive continuous map $f : X \to X$ admits a point $z \in X$ with dense
forward orbit $\{f^n(z) : n \in \mathbb{N}\}$. -/
theorem exists_dense_orbit_of_continuous_isTopologicallyTransitive {X : Type u} [MetricSpace X]
    [CompactSpace X] [Nonempty X] {f : X → X} (hf : Continuous f)
    (htrans : Dynamics.IsTopologicallyTransitive f) :
    ∃ z : X, Dense (Set.range fun n : ℕ ↦ f^[n] z) := by
  let ℬ : Set (Set X) := TopologicalSpace.countableBasis X
  have hℬ_count : ℬ.Countable := TopologicalSpace.countable_countableBasis X
  have hℬ_basis : TopologicalSpace.IsTopologicalBasis ℬ :=
    TopologicalSpace.isBasis_countableBasis X
  let ℬ' : Set (Set X) := {B ∈ ℬ | B.Nonempty}
  have hℬ'_count : ℬ'.Countable := hℬ_count.mono fun _ h ↦ h.1
  let G : Set X → Set X := fun B ↦ ⋃ n : ℕ, f^[n] ⁻¹' B
  have hG_open : ∀ B ∈ ℬ', IsOpen (G B) := fun B hB ↦
    isOpen_iUnion fun n ↦ (hℬ_basis.isOpen hB.1).preimage (hf.iterate n)
  have hG_dense : ∀ B ∈ ℬ', Dense (G B) := fun B hB ↦ by
    refine dense_iff_inter_open.mpr fun U hU hUne ↦ ?_
    obtain ⟨n, x, hxU, hxnB⟩ :=
      Dynamics.isTopologicallyTransitive_iff_preimage.mp htrans U B hU hUne
        (hℬ_basis.isOpen hB.1) hB.2
    exact ⟨x, hxU, Set.mem_iUnion.mpr ⟨n, hxnB⟩⟩
  have h_inter_dense : Dense (⋂ B ∈ ℬ', G B) :=
    dense_biInter_of_isOpen hG_open hℬ'_count hG_dense
  obtain ⟨z, -, hz⟩ := h_inter_dense.inter_open_nonempty Set.univ isOpen_univ Set.univ_nonempty
  refine ⟨z, dense_iff_inter_open.mpr fun U hU ⟨y, hyU⟩ ↦ ?_⟩
  obtain ⟨B, hB_mem, hyB, hBU⟩ := hℬ_basis.exists_subset_of_mem_open hyU hU
  have hzB : z ∈ G B := Set.mem_iInter₂.mp hz B ⟨hB_mem, y, hyB⟩
  obtain ⟨n, hnB⟩ := Set.mem_iUnion.mp hzB
  exact ⟨f^[n] z, hBU hnB, n, rfl⟩

/-- Birkhoff's transitivity theorem for homeomorphisms of nonempty compact metric spaces: every
topologically transitive homeomorphism $f : X \simeq_t X$ admits a point $z \in X$ whose forward
orbit $\{f^n(z) : n \in \mathbb{N}\}$ is dense in $X$. -/
theorem exists_dense_orbit_of_isTopologicallyTransitive {X : Type u} [MetricSpace X]
    [CompactSpace X] [Nonempty X] {f : X ≃ₜ X}
    (htrans : Dynamics.IsTopologicallyTransitive (⇑f)) :
    ∃ z : X, Dense (Set.range fun n : ℕ ↦ (⇑f)^[n] z) :=
  exists_dense_orbit_of_continuous_isTopologicallyTransitive f.continuous htrans

/-- Every topologically transitive homeomorphism of a nonempty compact metric space is
point-transitive (`Dynamics.IsPointTransitive`). -/
theorem isPointTransitive_of_isTopologicallyTransitive {X : Type u} [MetricSpace X]
    [CompactSpace X] [Nonempty X] {f : X ≃ₜ X}
    (htrans : Dynamics.IsTopologicallyTransitive (⇑f)) :
    Dynamics.IsPointTransitive (⇑f) := by
  rw [Dynamics.isPointTransitive_iff]
  simpa only [Dynamics.isTransitivePoint_iff] using
    exists_dense_orbit_of_isTopologicallyTransitive htrans

/-- Single-cycle periodic zero-entropy $C^0$-Gromov--Hausdorff approximation of topologically
transitive homeomorphisms: for any topologically transitive homeomorphism $f : X \simeq_t X$ of a
nonempty compact metric space and every $\delta > 0$, there exist a nonempty finite compact metric
space $Y_\delta$ and a homeomorphism $g_\delta : Y_\delta \simeq_t Y_\delta$ with
$d_{GH^0}(f, g_\delta) < \delta$, all points of $Y_\delta$ periodic, and
$h_{\mathrm{top}}(g_\delta) = 0$. -/
theorem exists_c0GH_lt_and_periodic_of_isTopologicallyTransitive {X : Type u} [MetricSpace X]
    [CompactSpace X] [Nonempty X] (f : X ≃ₜ X)
    (htrans : Dynamics.IsTopologicallyTransitive (⇑f)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (Y : Type u) (_ : MetricSpace Y) (_ : CompactSpace Y) (_ : Nonempty Y) (_ : Finite Y)
      (g : Y ≃ₜ Y),
      c0GromovHausdorffDist (⇑f) (⇑g) < δ ∧
        (∀ y : Y, y ∈ Function.periodicPts (⇑g)) ∧
        Dynamics.coverEntropy (⇑g) Set.univ = 0 := by
  obtain ⟨z, hz_dense⟩ := exists_dense_orbit_of_isTopologicallyTransitive htrans
  obtain ⟨β, hβ_pos, hβ_uc⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) (δ / 3) (by positivity)
  have hβ : ∀ x y : X, dist x y < β → dist (f x) (f y) < δ / 3 := fun _ _ hxy ↦ hβ_uc hxy
  have hmin_pos : 0 < min (δ / 9) (β / 2) := lt_min (by positivity) (by positivity)
  let α : ℝ := min (δ / 9) (β / 2) / 2
  have hα : 0 < α := half_pos hmin_pos
  have hαδ : α < δ / 9 := (half_lt_self hmin_pos).trans_le (min_le_left _ _)
  have hαβ : α < β / 2 := (half_lt_self hmin_pos).trans_le (min_le_right _ _)
  obtain ⟨r₀, _, x, c, _, hc_lt, hx_net⟩ := exists_fin_net_le_of_compact (X := X) hα
  have hex_m : ∀ j : Fin r₀, ∃ m : ℕ, dist ((⇑f)^[m] z) (x j) < α - c := fun j ↦ by
    obtain ⟨_, ⟨hdist, m, rfl⟩⟩ := Metric.dense_iff.mp hz_dense (x j) (α - c) (sub_pos.mpr hc_lt)
    exact ⟨m, Metric.mem_ball.mp hdist⟩
  choose m hm using hex_m
  let M : ℕ := Finset.univ.sup m
  have hSM_hd :
      Metric.hausdorffDist (Set.range fun p : Fin (M + 1) ↦ (⇑f)^[p.1] z) Set.univ < 2 * α := by
    refine (Metric.hausdorffDist_le_of_mem_dist hα.le
      (fun u _ ↦ ⟨u, Set.mem_univ u, by simpa only [dist_self] using hα.le⟩)
      fun w _ ↦ ?_).trans_lt (by linarith)
    obtain ⟨j, hwj⟩ := hx_net w
    have hmj_le : m j ≤ M := Finset.le_sup (Finset.mem_univ j)
    refine ⟨(⇑f)^[m j] z, ⟨⟨m j, Nat.lt_succ_of_le hmj_le⟩, rfl⟩, ?_⟩
    have hxj : dist (x j) ((⇑f)^[m j] z) < α - c := by
      rw [dist_comm]
      exact hm j
    linarith [dist_triangle w (x j) ((⇑f)^[m j] z)]
  have htail_dense : Dense (Set.range fun k : ℕ ↦ (⇑f)^[M + k] z) := by
    have heq : (Set.range fun k : ℕ ↦ (⇑f)^[M + k] z) =
        ⇑(homeomorphIterate f M) '' Set.range (fun k : ℕ ↦ (⇑f)^[k] z) := by
      ext y
      simp only [coe_homeomorphIterate, Set.mem_range, Set.mem_image, exists_exists_eq_and,
        Function.iterate_add_apply]
    rw [heq, dense_iff_closure_eq, ← (homeomorphIterate f M).image_closure, hz_dense.closure_eq,
      Set.image_univ, (homeomorphIterate f M).surjective.range_eq]
  obtain ⟨_, ⟨hk_ball, k, rfl⟩⟩ := Metric.dense_iff.mp htail_dense (f.symm z) β hβ_pos
  have hclose_z : dist ((⇑f)^[(M + k) + 1] z) z < δ / 3 := by
    have hstep := hβ ((⇑f)^[M + k] z) (f.symm z) (Metric.mem_ball.mp hk_ball)
    rwa [← Function.iterate_succ_apply' (⇑f) (M + k) z, f.apply_symm_apply] at hstep
  let a : Fin 1 → X := fun _ ↦ z
  let N : Fin 1 → ℕ := fun _ ↦ M + k
  have hsub :
      (Set.range fun p : Fin (M + 1) ↦ (⇑f)^[p.1] z) ⊆
        Set.range (cycleBlockEval (⇑f) a (N := N) : CycleBlockSpace.{u} N → X) := by
    rintro _ ⟨p, rfl⟩
    refine ⟨CycleBlockSpace.mkPair 0 ⟨p.1, ?_⟩, rfl⟩
    have hp := p.2
    change p.1 < (M + k) + 1
    omega
  have hdense_eval :
      Metric.hausdorffDist
        (Set.range (cycleBlockEval (⇑f) a (N := N) : CycleBlockSpace.{u} N → X)) Set.univ <
        2 * α :=
    hausdorffDist_univ_lt_of_subset (Set.range_nonempty _) hsub hSM_hd
  exact exists_finite_periodic_c0GH_lt_of_cycle_blocks_eval f hδ hα hαδ hαβ hβ Nat.one_pos a N
    hdense_eval (fun _ ↦ hclose_z)

/-- Sequential $C^0$-Gromov--Hausdorff approximation by zero-entropy homeomorphisms for any
topologically transitive homeomorphism of a nonempty compact metric space. -/
theorem isC0GHApproximatedBy_zeroEntropyHomeomorphs_of_isTopologicallyTransitive {X : Type u}
    [MetricSpace X] [CompactSpace X] [Nonempty X] (f : X ≃ₜ X)
    (htrans : Dynamics.IsTopologicallyTransitive (⇑f)) :
    IsC0GHApproximatedBy
      {M : CompactMetricMap.{u} |
        (∃ e : M.Carrier ≃ₜ M.Carrier, M.toContinuousMap = (e : C(M.Carrier, M.Carrier))) ∧
          Dynamics.coverEntropy M.toContinuousMap Set.univ = 0}
      (⇑f) := by
  refine isC0GHApproximatedBy_iff_forall_pos.mpr fun δ hδ ↦ ?_
  obtain ⟨Y, instM, instC, instN, _, g, hgh, _, hent⟩ :=
    exists_c0GH_lt_and_periodic_of_isTopologicallyTransitive f htrans hδ
  let _ : MetricSpace Y := instM
  let _ : CompactSpace Y := instC
  let _ : Nonempty Y := instN
  exact ⟨⟨Y, (g : C(Y, Y))⟩, ⟨⟨g, rfl⟩, hent⟩, hgh⟩

end TransitivePeriodicApproximation

end Papers.arxiv_2604_02810

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoang Ta, "Non-Adaptive Learning of Sparse
   Erdős--Rényi Graphs via Affine Splitting", arXiv:2609.33704 (v1),
   https://arxiv.org/abs/2609.33704v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

import Mathlib.NumberTheory.Bertrand

/-!
# Affine Test Design and Collision Laws (`arXiv:2609.33704v1`)

Formalization of the affine query design, collision geometry, and distributional properties
from Hoang Ta, *Non-Adaptive Learning of Sparse Erdős--Rényi Graphs via Affine Splitting*
(`arXiv:2609.33704v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_33704.C1Const`, `Papers.arxiv_2609_33704.designPrime`,
  `Papers.arxiv_2609_33704.designPrime_prime`, `Papers.arxiv_2609_33704.designPrime_ge`,
  `Papers.arxiv_2609_33704.designPrime_lt_two_mul_ceil`,
  `Papers.arxiv_2609_33704.designPrime_lt`: prime field size selection and Bertrand's
  postulate upper and lower bounds.
- `Papers.arxiv_2609_33704.AffineFamily`, `Papers.arxiv_2609_33704.affineFamilyMeasure`,
  `Papers.arxiv_2609_33704.affineEval`, `Papers.arxiv_2609_33704.collisionPoint`,
  `Papers.arxiv_2609_33704.collisionPointSym2`, `Papers.arxiv_2609_33704.firstCoord`,
  `Papers.arxiv_2609_33704.firstCoordSym2`, `Papers.arxiv_2609_33704.memCollision`,
  `Papers.arxiv_2609_33704.memCollisionSym2`: random affine maps over $\mathbb{F}_p$,
  unique collision points for distinct slopes, and query membership predicates.
- `Papers.arxiv_2609_33704.example_affine_zmod5`: concrete collision illustration over
  $\mathbb{F}_5$ for $g = 8$ blocks.
- `Papers.arxiv_2609_33704.one_point_iIndepFun`, `Papers.arxiv_2609_33704.one_point_hasLaw`,
  `Papers.arxiv_2609_33704.two_point_hasLaw`: one-point independence and uniformity across
  blocks and two-point uniformity at distinct abscissae for a fixed block.
- `Papers.arxiv_2609_33704.prob_collisionPoint_eq_some`,
  `Papers.arxiv_2609_33704.collision_composition_endpoints`,
  `Papers.arxiv_2609_33704.collision_composition_iIndepFun`,
  `Papers.arxiv_2609_33704.collision_composition_bernoulli`,
  `Papers.arxiv_2609_33704.collision_composition_map_eq`: conditional distribution of query
  membership given a collision point.
- `Papers.arxiv_2609_33704.collision_first_coord_hasLaw`,
  `Papers.arxiv_2609_33704.collision_first_coord_indep_disjoint`,
  `Papers.arxiv_2609_33704.collision_first_coord_indep_shared`,
  `Papers.arxiv_2609_33704.prob_collision_first_coord_eq_le`,
  `Papers.arxiv_2609_33704.prob_collision_first_coord_eq_le_of_ne`: conditional uniformity,
  independence for disjoint and shared-block pairs, and collision abscissa coincidence bound.

## Source correspondence

- `\label{sec:testdesign}`, `\label{eq:p-range}`: `C1Const`, `designPrime`, `designPrime_prime`,
  `designPrime_ge`, `designPrime_lt_two_mul_ceil`, `designPrime_lt`.
- `\label{eq:affine-query}`, `\label{eq:collision-point}`: `AffineFamily`,
  `affineFamilyMeasure`, `affineEval`, `collisionPoint`, `collisionPoint_def`,
  `collisionPoint_symm`, `collisionPoint_eq_some_iff`, `collisionPointSym2`, `firstCoord`,
  `firstCoord_def`, `firstCoordSym2`, `memCollision`, `memCollision_def`, `memCollisionSym2`.
- `\label{ex:affine}`: `example_affine_zmod5`.
- `\label{sec:dist}`, `\label{prop:one-point}`: `one_point_iIndepFun`, `one_point_hasLaw`.
- `\label{prop:two-point}`: `two_point_hasLaw`.
- `\label{prop:composition}`: `prob_collisionPoint_eq_some`, `prob_collisionPoint_eq_some_pos`,
  `collision_composition_endpoints`, `collision_composition_iIndepFun`,
  `collision_composition_bernoulli`, `collision_composition_map_eq`.
- `\label{prop:first_cordinate}`: `collision_first_coord_hasLaw`,
  `collision_first_coord_indep_disjoint`, `collision_first_coord_indep_shared`,
  `prob_collision_first_coord_eq_le`, `prob_collision_first_coord_eq_le_of_ne`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Measure ProbabilityTheory
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_2609_33704

/-! ### Prime Selection -/

/-- Constant $C_1 = 2000$ scaling the prime field size relative to $\sqrt{\bar{k}}$. -/
def C1Const : ℕ := 2000

/-- Smallest prime $p \ge \lceil C_1 \sqrt{\bar{k}} \rceil$. -/
noncomputable def designPrime (kbar : ℝ) : ℕ :=
  Nat.find (Nat.exists_infinite_primes ⌈(C1Const : ℝ) * √kbar⌉₊)

/-- The selected field size `designPrime kbar` is prime. -/
theorem designPrime_prime (kbar : ℝ) : Nat.Prime (designPrime kbar) :=
  (Nat.find_spec (Nat.exists_infinite_primes ⌈(C1Const : ℝ) * √kbar⌉₊)).2

/-- Scoped `Fact` instance witnessing primality of `designPrime kbar`. -/
scoped instance instFactPrimeDesignPrime (kbar : ℝ) : Fact (Nat.Prime (designPrime kbar)) :=
  ⟨designPrime_prime kbar⟩

/-- Lower bound $C_1 \sqrt{\bar{k}} \le p$ on the selected prime. -/
theorem designPrime_ge (kbar : ℝ) : (C1Const : ℝ) * √kbar ≤ (designPrime kbar : ℝ) :=
  (Nat.le_ceil _).trans (Nat.cast_le.mpr
    (Nat.find_spec (Nat.exists_infinite_primes ⌈(C1Const : ℝ) * √kbar⌉₊)).1)

/-- Intermediate Bertrand upper bound $p < 2 \lceil C_1 \sqrt{\bar{k}} \rceil$ for
$\bar{k} \ge 1$. -/
theorem designPrime_lt_two_mul_ceil {kbar : ℝ} (hk : 1 ≤ kbar) :
    (designPrime kbar : ℝ) < 2 * (⌈(C1Const : ℝ) * √kbar⌉₊ : ℝ) := by
  set N : ℕ := ⌈(C1Const : ℝ) * √kbar⌉₊
  have hsqrt : (1 : ℝ) ≤ √kbar := Real.one_le_sqrt.mpr hk
  have hmul : (2000 : ℝ) ≤ (C1Const : ℝ) * √kbar := by
    have hc : (C1Const : ℝ) = 2000 := rfl; nlinarith
  have hN_ge : 2000 ≤ N := by exact_mod_cast hmul.trans (Nat.le_ceil _)
  obtain ⟨q, hq_prime, hq_gt, hq_le⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (N - 1) (by omega)
  have hfind_le : designPrime kbar ≤ q :=
    Nat.find_min' (Nat.exists_infinite_primes N) ⟨by omega, hq_prime⟩
  exact_mod_cast (by omega : designPrime kbar < 2 * N)

/-- Upper bound $p < 2 C_1 \sqrt{\bar{k}} + 2$ on the selected prime for $\bar{k} \ge 1$. -/
theorem designPrime_lt {kbar : ℝ} (hk : 1 ≤ kbar) :
    (designPrime kbar : ℝ) < 2 * (C1Const : ℝ) * √kbar + 2 := by
  have h1 := designPrime_lt_two_mul_ceil hk
  have hceil : (⌈(C1Const : ℝ) * √kbar⌉₊ : ℝ) < (C1Const : ℝ) * √kbar + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  linarith

/-! ### Affine Family and Collision Structure -/

/-- An affine query family over $\mathbb{F}_p$ for $g$ blocks, assigning a slope-intercept pair
$(a_u, b_u) \in \mathbb{F}_p^2$ to each block $u \in \mathrm{Fin}\,g$. -/
abbrev AffineFamily (g p : ℕ) : Type := Fin g → ZMod p × ZMod p

/-- Any prime $p$ is nonzero, providing scoped `NeZero p` for `ZMod p` finiteness. -/
scoped instance instNeZeroOfFactPrime (p : ℕ) [hp : Fact (Nat.Prime p)] : NeZero p :=
  ⟨hp.out.ne_zero⟩

local instance instIsProbabilityMeasureUniformOfFinsetUniv {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] :
    IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset α)) := by
  refine ⟨?_⟩; rw [Measure.uniformOfFinset, _root_.sum_apply]
  simp only [_root_.smul_apply, smul_eq_mul, measure_univ, mul_one, Finset.sum_const, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    (ENNReal.natCast_ne_top _)

/-- Uniform probability measure on `AffineFamily g p` for nonzero $p$. -/
noncomputable def affineFamilyMeasure (g p : ℕ) [NeZero p] : Measure (AffineFamily g p) :=
  Measure.uniformOfFinset (Finset.univ : Finset (AffineFamily g p))

/-- Definitional unfolding of `affineFamilyMeasure`. -/
theorem affineFamilyMeasure_def (g p : ℕ) [NeZero p] :
    affineFamilyMeasure g p = Measure.uniformOfFinset (Finset.univ : Finset (AffineFamily g p)) :=
  rfl

/-- `affineFamilyMeasure g p` is a probability measure. -/
instance instIsProbabilityMeasureAffineFamily (g p : ℕ) [NeZero p] :
    IsProbabilityMeasure (affineFamilyMeasure g p) := by
  rw [affineFamilyMeasure_def]; infer_instance

/-- Evaluation $P_u(r) = a_u r + b_u$ of the affine map of block $u$ at $r \in \mathbb{F}_p$. -/
def affineEval {g p : ℕ} (ω : AffineFamily g p) (u : Fin g) (r : ZMod p) : ZMod p :=
  (ω u).1 * r + (ω u).2

/-- Definitional unfolding of `affineEval`. -/
theorem affineEval_def {g p : ℕ} (ω : AffineFamily g p) (u : Fin g) (r : ZMod p) :
    affineEval ω u r = (ω u).1 * r + (ω u).2 := rfl

/-- Unique collision grid point $T_{uv} = (r_{uv}^*, s_{uv}^*)$ for blocks $u, v$ when
$a_u \ne a_v$, and `none` ($\dagger$) when $a_u = a_v$. -/
def collisionPoint {g p : ℕ} (ω : AffineFamily g p) (u v : Fin g) :
    Option (ZMod p × ZMod p) :=
  if (ω u).1 = (ω v).1 then none
  else
    let r := ((ω v).2 - (ω u).2) * ((ω u).1 - (ω v).1)⁻¹
    some (r, (ω u).1 * r + (ω u).2)

/-- Definitional unfolding of `collisionPoint`. -/
theorem collisionPoint_def {g p : ℕ} (ω : AffineFamily g p) (u v : Fin g) :
    collisionPoint ω u v =
      if (ω u).1 = (ω v).1 then none
      else
        let r := ((ω v).2 - (ω u).2) * ((ω u).1 - (ω v).1)⁻¹
        some (r, (ω u).1 * r + (ω u).2) := rfl

/-- Characterization of `collisionPoint ω u v = some (r, s)` as distinct slopes with common
evaluation $P_u(r) = P_v(r) = s$. -/
theorem collisionPoint_eq_some_iff {g p : ℕ} [Fact (Nat.Prime p)]
    (ω : AffineFamily g p) (u v : Fin g) (r s : ZMod p) :
    collisionPoint ω u v = some (r, s) ↔
      (ω u).1 ≠ (ω v).1 ∧ affineEval ω u r = s ∧ affineEval ω v r = s := by
  rw [collisionPoint, affineEval_def, affineEval_def]
  split_ifs with h
  · simp [h]
  · have hsub : (ω u).1 - (ω v).1 ≠ 0 := sub_ne_zero.mpr h
    constructor
    · intro hsome
      simp only [Option.some.injEq, Prod.mk.injEq] at hsome
      rcases hsome with ⟨rfl, rfl⟩
      refine ⟨h, rfl, ?_⟩
      have hmul : ((ω u).1 - (ω v).1) *
          (((ω v).2 - (ω u).2) * ((ω u).1 - (ω v).1)⁻¹) = (ω v).2 - (ω u).2 := by
        rw [mul_comm ((ω v).2 - (ω u).2), ← mul_assoc, mul_inv_cancel₀ hsub, one_mul]
      calc
        (ω v).1 * (((ω v).2 - (ω u).2) * ((ω u).1 - (ω v).1)⁻¹) + (ω v).2
          = (ω u).1 * (((ω v).2 - (ω u).2) * ((ω u).1 - (ω v).1)⁻¹) + (ω u).2 -
              ((ω u).1 - (ω v).1) * (((ω v).2 - (ω u).2) * ((ω u).1 - (ω v).1)⁻¹) +
              ((ω v).2 - (ω u).2) := by ring
        _ = (ω u).1 * (((ω v).2 - (ω u).2) * ((ω u).1 - (ω v).1)⁻¹) + (ω u).2 := by
              rw [hmul]; ring
    · rintro ⟨_, hu, hv⟩
      have hmul : ((ω u).1 - (ω v).1) * r = (ω v).2 - (ω u).2 := by
        calc ((ω u).1 - (ω v).1) * r =
            ((ω u).1 * r + (ω u).2) - ((ω v).1 * r + (ω v).2) + ((ω v).2 - (ω u).2) := by ring
          _ = s - s + ((ω v).2 - (ω u).2) := by rw [hu, hv]
          _ = (ω v).2 - (ω u).2 := by ring
      have hr : ((ω v).2 - (ω u).2) * ((ω u).1 - (ω v).1)⁻¹ = r := by
        rw [← hmul, mul_comm ((ω u).1 - (ω v).1) r, mul_assoc, mul_inv_cancel₀ hsub, mul_one]
      simp only [Option.some.injEq, Prod.mk.injEq]
      exact ⟨hr, by rw [hr]; exact hu⟩

/-- `collisionPoint ω u v = none` if and only if blocks $u$ and $v$ have equal slopes. -/
theorem collisionPoint_eq_none_iff {g p : ℕ} (ω : AffineFamily g p) (u v : Fin g) :
    collisionPoint ω u v = none ↔ (ω u).1 = (ω v).1 := by
  rw [collisionPoint]; split_ifs with h <;> simp [h]

/-- `(collisionPoint ω u v).isSome` if and only if blocks $u$ and $v$ have distinct slopes. -/
theorem collisionPoint_isSome_iff {g p : ℕ} (ω : AffineFamily g p) (u v : Fin g) :
    (collisionPoint ω u v).isSome ↔ (ω u).1 ≠ (ω v).1 := by
  rw [collisionPoint]; split_ifs with h <;> simp [h]

/-- Symmetry of the collision point $T_{uv} = T_{vu}$ over $\mathbb{F}_p$. -/
theorem collisionPoint_symm {g p : ℕ} [Fact (Nat.Prime p)]
    (ω : AffineFamily g p) (u v : Fin g) :
    collisionPoint ω u v = collisionPoint ω v u := by
  cases h : collisionPoint ω u v with
  | none =>
    rw [collisionPoint_eq_none_iff] at h
    exact (collisionPoint_eq_none_iff ω v u).mpr h.symm |>.symm
  | some rs =>
    rcases rs with ⟨r, s⟩; rw [collisionPoint_eq_some_iff] at h
    exact (collisionPoint_eq_some_iff ω v u r s).mpr ⟨h.1.symm, h.2.2, h.2.1⟩ |>.symm

/-- Collision point lifted to unordered pairs `Sym2 (Fin g)`. -/
def collisionPointSym2 {g p : ℕ} [Fact (Nat.Prime p)]
    (ω : AffineFamily g p) (e : Sym2 (Fin g)) : Option (ZMod p × ZMod p) :=
  Sym2.lift ⟨collisionPoint ω, collisionPoint_symm ω⟩ e

/-- Evaluation of `collisionPointSym2` on `s(u, v)`. -/
@[simp, grind =]
theorem collisionPointSym2_mk {g p : ℕ} [Fact (Nat.Prime p)]
    (ω : AffineFamily g p) (u v : Fin g) :
    collisionPointSym2 ω s(u, v) = collisionPoint ω u v := rfl

/-- First coordinate $r_{uv}^*$ of the collision point (defaulting to $0$ when $a_u = a_v$). -/
def firstCoord {g p : ℕ} (ω : AffineFamily g p) (u v : Fin g) : ZMod p :=
  ((collisionPoint ω u v).map Prod.fst).getD 0

/-- Definitional unfolding of `firstCoord`. -/
theorem firstCoord_def {g p : ℕ} (ω : AffineFamily g p) (u v : Fin g) :
    firstCoord ω u v = ((collisionPoint ω u v).map Prod.fst).getD 0 := rfl

/-- Symmetry of the collision first coordinate $r_{uv}^* = r_{vu}^*$. -/
theorem firstCoord_symm {g p : ℕ} [Fact (Nat.Prime p)]
    (ω : AffineFamily g p) (u v : Fin g) :
    firstCoord ω u v = firstCoord ω v u := by
  rw [firstCoord, collisionPoint_symm, ← firstCoord]

/-- First coordinate $r_e^*$ of the collision point for an unordered pair $e \in \binom{[g]}{2}$. -/
def firstCoordSym2 {g p : ℕ} [Fact (Nat.Prime p)]
    (ω : AffineFamily g p) (e : Sym2 (Fin g)) : ZMod p :=
  ((collisionPointSym2 ω e).map Prod.fst).getD 0

/-- Evaluation of `firstCoordSym2` on `s(u, v)`. -/
@[simp, grind =]
theorem firstCoordSym2_mk {g p : ℕ} [Fact (Nat.Prime p)]
    (ω : AffineFamily g p) (u v : Fin g) :
    firstCoordSym2 ω s(u, v) = firstCoord ω u v := rfl

/-- Membership predicate $\{w \in T_{uv}\}$, holding when $T_{uv} = (r, s)$ and $P_w(r) = s$. -/
def memCollision {g p : ℕ} (ω : AffineFamily g p) (u v w : Fin g) : Prop :=
  match collisionPoint ω u v with
  | none => False
  | some (r, s) => affineEval ω w r = s

/-- Definitional unfolding of `memCollision`. -/
theorem memCollision_def {g p : ℕ} (ω : AffineFamily g p) (u v w : Fin g) :
    memCollision ω u v w ↔
      match collisionPoint ω u v with
      | none => False
      | some (r, s) => affineEval ω w r = s := Iff.rfl

/-- Existential characterization of `memCollision ω u v w`. -/
theorem memCollision_iff {g p : ℕ} (ω : AffineFamily g p) (u v w : Fin g) :
    memCollision ω u v w ↔ ∃ r s, collisionPoint ω u v = some (r, s) ∧ affineEval ω w r = s := by
  cases h : collisionPoint ω u v with
  | none => simp [memCollision, h]
  | some rs => rcases rs with ⟨r, s⟩; simp [memCollision, h, eq_comm]

/-- Membership in a known collision point `some (r, s)`. -/
theorem memCollision_of_eq_some {g p : ℕ} {ω : AffineFamily g p} {u v w : Fin g} {r s : ZMod p}
    (h : collisionPoint ω u v = some (r, s)) :
    memCollision ω u v w ↔ affineEval ω w r = s := by
  change (match collisionPoint ω u v with | none => False | some (r, s) => affineEval ω w r = s) ↔ _
  rw [h]

/-- Symmetry of `memCollision ω u v w` in $(u, v)$. -/
theorem memCollision_symm {g p : ℕ} [Fact (Nat.Prime p)]
    (ω : AffineFamily g p) (u v w : Fin g) :
    memCollision ω u v w ↔ memCollision ω v u w := by
  rw [memCollision, collisionPoint_symm, ← memCollision]

/-- Membership predicate $\{w \in T_e\}$ for an unordered pair $e$. -/
def memCollisionSym2 {g p : ℕ} [Fact (Nat.Prime p)]
    (ω : AffineFamily g p) (e : Sym2 (Fin g)) (w : Fin g) : Prop :=
  match collisionPointSym2 ω e with
  | none => False
  | some (r, s) => affineEval ω w r = s

/-- Evaluation of `memCollisionSym2` on `s(u, v)`. -/
@[simp, grind =]
theorem memCollisionSym2_mk {g p : ℕ} [Fact (Nat.Prime p)]
    (ω : AffineFamily g p) (u v w : Fin g) :
    memCollisionSym2 ω s(u, v) w ↔ memCollision ω u v w := Iff.rfl

/-- Concrete collision example over $\mathbb{F}_5$ with $g = 8$: for $P_0(r) = 2r + 1$ and
$P_1(r) = 4r + 3$, the collision point is $(4, 4)$ and $P_0(r) = P_1(r) \iff r = 4$. -/
theorem example_affine_zmod5 (ω : AffineFamily 8 5)
    (h0 : ω 0 = (2, 1)) (h1 : ω 1 = (4, 3)) :
    collisionPoint ω 0 1 = some (4, 4) ∧
      ∀ r : ZMod 5, affineEval ω 0 r = affineEval ω 1 r ↔ r = 4 := by
  have hp : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [collisionPoint_eq_some_iff]
  simp only [affineEval_def, h0, h1]
  refine ⟨⟨by decide, by decide, by decide⟩, ?_⟩
  decide

/-! ### Coordinate-Block Independence and Finite Counting Helpers -/

private lemma prime_two_le (p : ℕ) [hp : Fact (Nat.Prime p)] : 2 ≤ p := hp.out.two_le
private lemma prime_one_lt (p : ℕ) [hp : Fact (Nat.Prime p)] : 1 < p := hp.out.one_lt
private lemma prime_pos (p : ℕ) [hp : Fact (Nat.Prime p)] : 0 < p := hp.out.pos
private lemma prime_ne_zero (p : ℕ) [hp : Fact (Nat.Prime p)] : p ≠ 0 := hp.out.ne_zero

private lemma card_zmod_pair_ne (p : ℕ) [NeZero p] :
    (Finset.univ.filter (fun q : ZMod p × ZMod p ↦ q.1 ≠ q.2)).card = p * p - p := by
  have hfilt : Finset.univ.filter (fun q : ZMod p × ZMod p ↦ q.1 ≠ q.2) =
      Finset.univ \ Finset.univ.image (fun a : ZMod p ↦ (a, a)) := by
    ext ⟨a₁, a₂⟩; simp [eq_comm]
  rw [hfilt, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_prod, ZMod.card,
    Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.fst h),
    Finset.card_univ, ZMod.card]

private lemma ennreal_inv_div_mul_div_sq {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (((a : ℝ≥0∞) / b)⁻¹ * ((a : ℝ≥0∞) / (b * b))) = (b : ℝ≥0∞)⁻¹ := by
  have ha0 : (a : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr ha
  have hatop : (a : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top a
  have hb0 : (b : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hb
  have hbtop : (b : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top b
  simp_rw [div_eq_mul_inv]
  rw [ENNReal.mul_inv (Or.inl ha0) (Or.inl hatop), inv_inv,
    ENNReal.mul_inv (Or.inl hb0) (Or.inl hbtop)]
  calc ((a : ℝ≥0∞)⁻¹ * b) * (a * ((b : ℝ≥0∞)⁻¹ * (b : ℝ≥0∞)⁻¹))
      = ((a : ℝ≥0∞)⁻¹ * a) * ((b : ℝ≥0∞) * (b : ℝ≥0∞)⁻¹) * (b : ℝ≥0∞)⁻¹ := by ring
    _ = (b : ℝ≥0∞)⁻¹ := by
        rw [ENNReal.inv_mul_cancel ha0 hatop, ENNReal.mul_inv_cancel hb0 hbtop, one_mul, one_mul]

private lemma measure_inter_eq_mul_cond {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (A B : Set Ω) (hA : MeasurableSet A) :
    P (A ∩ B) = P A * P[| A] B := by
  by_cases hPA0 : P A = 0
  · rw [measure_mono_null Set.inter_subset_left hPA0, hPA0, zero_mul]
  · rw [cond_apply hA, ← mul_assoc, ENNReal.mul_inv_cancel hPA0 (measure_ne_top P A), one_mul]

/-- A set of affine families depends only on a coordinate subset `S : Finset (Fin g)`. -/
private def DependsOnSet {g p : ℕ} (S : Finset (Fin g)) (A : Set (AffineFamily g p)) : Prop :=
  ∀ ω ω' : AffineFamily g p, (∀ k ∈ S, ω k = ω' k) → (ω ∈ A ↔ ω' ∈ A)

/-- A function of affine families depends only on a coordinate subset `S : Finset (Fin g)`. -/
private def FunDependsOnSet {g p : ℕ} {β : Type*}
    (S : Finset (Fin g)) (X : AffineFamily g p → β) : Prop :=
  ∀ ω ω' : AffineFamily g p, (∀ k ∈ S, ω k = ω' k) → X ω = X ω'

private lemma dependsOnSet_preimage {g p : ℕ} {β : Type*} {S : Finset (Fin g)}
    {X : AffineFamily g p → β} (hX : FunDependsOnSet S X) (T : Set β) :
    DependsOnSet S (X ⁻¹' T) := fun ω ω' hω ↦ by simp only [Set.mem_preimage, hX ω ω' hω]

private lemma dependsOnSet_inter {g p : ℕ} {S : Finset (Fin g)}
    {A B : Set (AffineFamily g p)} (hA : DependsOnSet S A) (hB : DependsOnSet S B) :
    DependsOnSet S (A ∩ B) := fun ω ω' hω ↦ and_congr (hA ω ω' hω) (hB ω ω' hω)

private lemma dependsOnSet_biInter {g p : ℕ} {ι : Type*} (s : Finset ι)
    (B : ι → Finset (Fin g)) (A : ι → Set (AffineFamily g p))
    (hA : ∀ i ∈ s, DependsOnSet (B i) (A i)) :
    DependsOnSet (s.biUnion B) (⋂ i ∈ s, A i) := fun ω ω' hω ↦ by
  simp only [Set.mem_iInter]
  exact forall₂_congr fun i hi ↦ hA i hi ω ω' fun k hk ↦ hω k (Finset.mem_biUnion.mpr ⟨i, hi, hk⟩)

private lemma uniformOfFinset_univ_apply_eq {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (s : Set α) [DecidablePred (· ∈ s)] :
    (Measure.uniformOfFinset (Finset.univ : Finset α)) s =
      ((Finset.univ.filter (· ∈ s)).card : ℝ≥0∞) / (Fintype.card α : ℝ≥0∞) := by
  classical
  rw [Measure.uniformOfFinset_apply, Finset.card_univ]
  refine congrArg (· / (Fintype.card α : ℝ≥0∞)) (congrArg Nat.cast (congrArg Finset.card ?_))
  ext x; simp

private lemma hasLaw_uniformOfFinset_of_preimage_eq {Ω α : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype α] {X : Ω → α} {μ : Measure Ω}
    (hX : Measurable X) (hprob : ∀ a : α, μ (X ⁻¹' {a}) = (Fintype.card α : ℝ≥0∞)⁻¹) :
    HasLaw X (Measure.uniformOfFinset (Finset.univ : Finset α)) μ where
  aemeasurable := hX.aemeasurable
  map_eq := by
    refine Measure.ext_of_singleton fun a ↦ ?_
    rw [Measure.map_apply hX (measurableSet_singleton a), hprob a,
      Measure.uniformOfFinset_apply_singleton, Finset.card_univ]
    simp [Finset.mem_univ]

private lemma hasLaw_bernoulli_of_preimage_eq {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ] (q : unitInterval)
    (hX : Measurable X) (h01 : ∀ ω, X ω = 1 ∨ X ω = 0)
    (h1 : μ (X ⁻¹' {1}) = unitInterval.toNNReal q) :
    HasLaw X Ber((1 : ℝ), 0, q) μ := by
  refine ⟨hX.aemeasurable, eq_bernoulliMeasure ?_ ?_ ?_ ?_⟩
  · intro T hT ha hb
    have huniv : X ⁻¹' T = Set.univ := by
      ext ω; rcases h01 ω with h | h <;> simp [h, ha, hb]
    rw [Measure.map_apply hX hT, huniv, measure_univ]
  · intro T hT ha hb
    have hpre : X ⁻¹' T = X ⁻¹' {1} := by
      ext ω; rcases h01 ω with h | h <;> simp [h, ha, hb]
    rw [Measure.map_apply hX hT, hpre, h1]
  · intro T hT ha hb
    have hpre : X ⁻¹' T = (X ⁻¹' {1})ᶜ := by
      ext ω; rcases h01 ω with h | h <;> simp [h, ha, hb]
    rw [Measure.map_apply hX hT, hpre,
      measure_compl (hX (measurableSet_singleton 1)) (measure_ne_top _ _), measure_univ, h1,
      ENNReal.coe_nnreal_eq, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (NNReal.coe_nonneg _),
      ← ENNReal.ofReal_coe_nnreal]; rfl
  · intro T hT ha hb
    have hempty : X ⁻¹' T = ∅ := by
      ext ω; rcases h01 ω with h | h <;> simp [h, ha, hb]
    rw [Measure.map_apply hX hT, hempty, measure_empty]

/-- Unified coordinate-block counting lemma: for any coordinate subset `U : Finset (Fin g)`
and `S : Finset (U → ZMod p × ZMod p)`, the probability that `ω|_U ∈ S` is
`S.card / (p * p) ^ U.card`. -/
private lemma prob_block_mem {g p : ℕ} [NeZero p] (U : Finset (Fin g))
    (S : Finset (U → ZMod p × ZMod p)) :
    affineFamilyMeasure g p {ω | (fun k : U ↦ ω k.1) ∈ S} =
      (S.card : ℝ≥0∞) / (((p * p) ^ U.card : ℕ) : ℝ≥0∞) := by
  classical
  let R : Finset (Fin g) := Finset.univ \ U
  let β := ZMod p × ZMod p
  let Φ : AffineFamily g p ≃ (U → β) × (R → β) :=
    { toFun := fun ω ↦ (fun k ↦ ω k.1, fun k ↦ ω k.1)
      invFun := fun pr k ↦ if hk : k ∈ U then pr.1 ⟨k, hk⟩ else
        pr.2 ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hk⟩⟩
      left_inv := fun ω ↦ by ext k : 1; dsimp only; by_cases hk : k ∈ U <;> simp [hk]
      right_inv := fun ⟨f, r⟩ ↦ Prod.ext (funext fun k ↦ by dsimp only; rw [dite_eq_left k.2])
        (funext fun k ↦ by dsimp only; rw [dite_eq_right (Finset.mem_sdiff.mp k.2).2]) }
  rw [affineFamilyMeasure_def, uniformOfFinset_univ_apply_eq]
  have hcard_num : (Finset.univ.filter (fun ω : AffineFamily g p ↦
      ω ∈ {ω | (fun k : U ↦ ω k.1) ∈ S})).card = S.card * Fintype.card (R → β) := by
    have hbij : (Finset.univ.filter (fun ω : AffineFamily g p ↦
        ω ∈ {ω | (fun k : U ↦ ω k.1) ∈ S})).card =
        (S ×ˢ (Finset.univ : Finset (R → β))).card := by
      refine Finset.card_bij (fun ω _ ↦ Φ ω)
        (fun ω hω ↦ Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hω).2, Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ Φ.injective h) fun pr hpr ↦ ?_
      rw [Finset.mem_product] at hpr
      refine ⟨Φ.symm pr, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Φ.apply_symm_apply pr⟩
      have h1 : (fun k : U ↦ (Φ.symm pr) k.1) = pr.1 := by
        ext k : 1; simp only [Φ, Equiv.coe_fn_symm_mk, dite_eq_left k.2]
      simpa [h1] using hpr.1
    rw [hbij, Finset.card_product, Finset.card_univ]
  have hcard_den : Fintype.card (AffineFamily g p) =
      (p * p) ^ U.card * Fintype.card (R → β) := by
    rw [Fintype.card_congr Φ, Fintype.card_prod, Fintype.card_fun, Fintype.card_prod,
      ZMod.card, Fintype.card_coe]
  rw [hcard_num, hcard_den]; push_cast
  exact ENNReal.mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    (ENNReal.natCast_ne_top _)

private lemma prob_single_block_mem {g p : ℕ} [NeZero p] (u : Fin g)
    (S : Finset (ZMod p × ZMod p)) :
    affineFamilyMeasure g p {ω | ω u ∈ S} = (S.card : ℝ≥0∞) / ((p * p : ℕ) : ℝ≥0∞) := by
  classical
  let inj : (ZMod p × ZMod p) → (({u} : Finset (Fin g)) → ZMod p × ZMod p) := fun xy _ ↦ xy
  have hinj : Function.Injective inj := fun _ _ h ↦
    congrArg (fun f ↦ f ⟨u, Finset.mem_singleton_self u⟩) h
  have hset : {ω : AffineFamily g p | ω u ∈ S} =
      {ω | (fun k : ({u} : Finset (Fin g)) ↦ ω k.1) ∈ S.image inj} := by
    ext ω; simp only [Set.mem_ofPred_eq, Finset.mem_image]
    refine ⟨fun h ↦ ⟨ω u, h, by ext k : 1; dsimp only [inj]; rw [Finset.mem_singleton.mp k.2]⟩,
      fun ⟨xy, hxy, h⟩ ↦ ?_⟩
    simpa [inj, congrArg (fun f ↦ f ⟨u, Finset.mem_singleton_self u⟩) h] using hxy
  rw [hset, prob_block_mem {u} (S.image inj), Finset.card_image_of_injective _ hinj,
    Finset.card_singleton, pow_one]

private lemma prob_two_blocks_mem {g p : ℕ} [NeZero p] {u v : Fin g} (huv : u ≠ v)
    (S : Finset ((ZMod p × ZMod p) × (ZMod p × ZMod p))) :
    affineFamilyMeasure g p {ω | (ω u, ω v) ∈ S} = (S.card : ℝ≥0∞) / ((p ^ 4 : ℕ) : ℝ≥0∞) := by
  classical
  let inj : ((ZMod p × ZMod p) × (ZMod p × ZMod p)) →
      (({u, v} : Finset (Fin g)) → ZMod p × ZMod p) := fun pr k ↦ if k.1 = u then pr.1 else pr.2
  have hinj : Function.Injective inj := fun pr₁ pr₂ h ↦ by
    have h1 := congrArg (fun f ↦ f ⟨u, Finset.mem_insert_self u {v}⟩) h
    have h2 := congrArg (fun f ↦ f ⟨v, Finset.mem_insert_of_mem (Finset.mem_singleton_self v)⟩) h
    simp only [inj, ↓reduceIte, huv.symm] at h1 h2; exact Prod.ext h1 h2
  have hset : {ω : AffineFamily g p | (ω u, ω v) ∈ S} =
      {ω | (fun k : ({u, v} : Finset (Fin g)) ↦ ω k.1) ∈ S.image inj} := by
    ext ω; simp only [Set.mem_ofPred_eq, Finset.mem_image]
    refine ⟨fun h ↦ ⟨(ω u, ω v), h, by
      ext k : 1; rcases Finset.mem_insert.mp k.2 with hk | hk
      · simp [inj, hk]
      · rw [Finset.mem_singleton] at hk; simp [inj, hk, huv.symm]⟩, fun ⟨pr, hpr, h⟩ ↦ ?_⟩
    have h1 := congrArg (fun f ↦ f ⟨u, Finset.mem_insert_self u {v}⟩) h
    have h2 := congrArg (fun f ↦ f ⟨v, Finset.mem_insert_of_mem (Finset.mem_singleton_self v)⟩) h
    simp only [inj, ↓reduceIte, huv.symm] at h1 h2
    rwa [show (ω u, ω v) = pr from Prod.ext h1.symm h2.symm]
  rw [hset, prob_block_mem {u, v} (S.image inj), Finset.card_image_of_injective _ hinj,
    Finset.card_pair huv, show (p * p) ^ 2 = p ^ 4 by ring]

/-- Pairwise product formula: if `U` and `V` are disjoint subsets of `Fin g`, `A` depends only
on `U`, and `C` depends only on `V`, then `P (A ∩ C) = P A * P C`. -/
private lemma prob_inter_of_disjoint_dependsOn {g p : ℕ} [NeZero p]
    {U V : Finset (Fin g)} (hUV : Disjoint U V)
    {A C : Set (AffineFamily g p)} (hA : DependsOnSet U A) (hC : DependsOnSet V C) :
    affineFamilyMeasure g p (A ∩ C) =
      affineFamilyMeasure g p A * affineFamilyMeasure g p C := by
  classical
  let β := ZMod p × ZMod p
  let Φ_UV : ((U ∪ V : Finset (Fin g)) → β) ≃ (U → β) × (V → β) :=
    { toFun := fun f ↦ (fun k ↦ f ⟨k.1, Finset.mem_union_left V k.2⟩,
        fun k ↦ f ⟨k.1, Finset.mem_union_right U k.2⟩)
      invFun := fun pr k ↦ if hk : k.1 ∈ U then pr.1 ⟨k.1, hk⟩ else
        pr.2 ⟨k.1, (Finset.mem_union.mp k.2).resolve_left hk⟩
      left_inv := fun f ↦ by ext k : 1; dsimp only; split_ifs <;> rfl
      right_inv := fun ⟨fU, fV⟩ ↦ Prod.ext (funext fun k ↦ by dsimp only; rw [dite_eq_left k.2])
        (funext fun k ↦ by dsimp only; rw [dite_eq_right (Finset.disjoint_right.mp hUV k.2)]) }
  let S_U : Finset (U → β) := Finset.univ.filter
    (fun f ↦ (fun k : Fin g ↦ if hk : k ∈ U then f ⟨k, hk⟩ else (0, 0)) ∈ A)
  let S_V : Finset (V → β) := Finset.univ.filter
    (fun f ↦ (fun k : Fin g ↦ if hk : k ∈ V then f ⟨k, hk⟩ else (0, 0)) ∈ C)
  have hA_eq : A = {ω : AffineFamily g p | (fun k : U ↦ ω k.1) ∈ S_U} := by
    ext ω; simp only [Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ, true_and, S_U]
    exact hA ω _ (fun k hk ↦ by simp [hk])
  have hC_eq : C = {ω : AffineFamily g p | (fun k : V ↦ ω k.1) ∈ S_V} := by
    ext ω; simp only [Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ, true_and, S_V]
    exact hC ω _ (fun k hk ↦ by simp [hk])
  let S_UV : Finset ((U ∪ V : Finset (Fin g)) → β) := (S_U ×ˢ S_V).map Φ_UV.symm.toEmbedding
  have hAC_eq : A ∩ C = {ω : AffineFamily g p |
      (fun k : (U ∪ V : Finset (Fin g)) ↦ ω k.1) ∈ S_UV} := by
    ext ω; rw [Set.mem_inter_iff, hA_eq, hC_eq]
    simp only [Set.mem_ofPred_eq, Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_product, S_UV]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨(fun k : U ↦ ω k.1, fun k : V ↦ ω k.1), ⟨h1, h2⟩,
      by ext k : 1; dsimp only [Φ_UV]; by_cases hk : k.1 ∈ U <;> simp [hk]⟩,
      fun ⟨⟨fU, fV⟩, ⟨h1, h2⟩, h3⟩ ↦ ?_⟩
    have hU_eq : (fun k : U ↦ ω k.1) = fU := by
      ext k : 1; simpa [Φ_UV, k.2] using (congrArg (fun g : (U ∪ V : Finset (Fin g)) → β ↦
        g ⟨k.1, Finset.mem_union_left V k.2⟩) h3).symm
    have hV_eq : (fun k : V ↦ ω k.1) = fV := by
      ext k : 1; have hkU : k.1 ∉ U := Finset.disjoint_right.mp hUV k.2
      simpa [Φ_UV, hkU] using (congrArg (fun g : (U ∪ V : Finset (Fin g)) → β ↦
        g ⟨k.1, Finset.mem_union_right U k.2⟩) h3).symm
    exact ⟨hU_eq ▸ h1, hV_eq ▸ h2⟩
  rw [hAC_eq, hA_eq, hC_eq, prob_block_mem (U ∪ V) S_UV, prob_block_mem U S_U,
    prob_block_mem V S_V, Finset.card_map, Finset.card_product, Finset.card_union_of_disjoint hUV,
    pow_add]
  have hp0 : ((p : ℝ≥0∞) * p) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr NeZero.out) (Nat.cast_ne_zero.mpr NeZero.out)
  have hptop : ((p : ℝ≥0∞) * p) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top p) (ENNReal.natCast_ne_top p)
  push_cast; simp_rw [div_eq_mul_inv]
  rw [ENNReal.mul_inv (Or.inl (pow_ne_zero _ hp0)) (Or.inl (ENNReal.pow_ne_top hptop))]; ring

/-- Product formula for `affineFamilyMeasure` over events depending on pairwise disjoint
coordinate blocks `B : ι → Finset (Fin g)`. -/
private lemma prob_iInter_of_dependsOn {g p : ℕ} [NeZero p] {ι : Type*} [Fintype ι]
    (B : ι → Finset (Fin g)) (hB : Pairwise fun i j ↦ Disjoint (B i) (B j))
    (A : ι → Set (AffineFamily g p)) (hA : ∀ i, DependsOnSet (B i) (A i)) :
    affineFamilyMeasure g p (⋂ i, A i) = ∏ i, affineFamilyMeasure g p (A i) := by
  classical
  have hind : ∀ s : Finset ι,
      affineFamilyMeasure g p (⋂ i ∈ s, A i) = ∏ i ∈ s, affineFamilyMeasure g p (A i) := by
    intro s; induction s using Finset.induction with
    | empty => simp
    | insert i s hi ih =>
      have hins : (⋂ j ∈ insert i s, A j) = A i ∩ ⋂ j ∈ s, A j := by ext ω; simp
      have hdisj : Disjoint (B i) (s.biUnion B) := by
        rw [Finset.disjoint_biUnion_right]; exact fun j hj ↦ hB (ne_of_mem_of_not_mem hj hi).symm
      rw [hins, Finset.prod_insert hi, ← ih]
      exact prob_inter_of_disjoint_dependsOn hdisj (hA i)
        (dependsOnSet_biInter s B A (fun j _ ↦ hA j))
  simpa using hind Finset.univ

/-- Conditional independence and marginal preservation for random variables depending on disjoint
coordinate blocks `B (some i)` under conditioning on `C ∩ ⋂ i, E i` where `C` depends on
`B none` and each `E i` depends on `B (some i)`. -/
private lemma cond_iIndepFun_and_map_of_dependsOn {g p : ℕ} [NeZero p] {ι : Type*} [Finite ι]
    (B : Option ι → Finset (Fin g))
    (hB : Pairwise fun i j ↦ Disjoint (B i) (B j))
    (C : Set (AffineFamily g p)) (hC_dep : DependsOnSet (B none) C)
    (hC_pos : affineFamilyMeasure g p C ≠ 0)
    (E : ι → Set (AffineFamily g p)) (hE_dep : ∀ i, DependsOnSet (B (some i)) (E i))
    (hE_pos : ∀ i, affineFamilyMeasure g p (E i) ≠ 0)
    {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    (X : ∀ i, AffineFamily g p → β i) (hX_dep : ∀ i, FunDependsOnSet (B (some i)) (X i))
    (hX_meas : ∀ i, Measurable (X i)) :
    let μ := (affineFamilyMeasure g p)[| C ∩ ⋂ i, E i]
    iIndepFun X μ ∧ ∀ i, μ.map (X i) = ((affineFamilyMeasure g p)[| E i]).map (X i) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  let P := affineFamilyMeasure g p
  let Ω₀ : Set (AffineFamily g p) := C ∩ ⋂ i, E i
  let μ := P[| Ω₀]
  have hΩ₀_eq : Ω₀ = ⋂ x : Option ι, Option.elim x C E := by ext ω; simp [Ω₀, Option.forall]
  have hΩ₀_dep : ∀ x : Option ι, DependsOnSet (B x) (Option.elim x C E)
    | none => hC_dep
    | some i => hE_dep i
  have hP_Ω₀ : P Ω₀ = P C * ∏ i, P (E i) := by
    rw [hΩ₀_eq, prob_iInter_of_dependsOn B hB _ hΩ₀_dep, Fintype.prod_option]; rfl
  have hΩ₀_pos : P Ω₀ ≠ 0 := by
    rw [hP_Ω₀]; exact mul_ne_zero hC_pos (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hE_pos i)
  have hΩ₀_meas : MeasurableSet Ω₀ := (Set.toFinite Ω₀).measurableSet
  have hrect : ∀ (S : Finset ι) (T : ∀ i, Set (β i)),
      μ (⋂ i ∈ S, X i ⁻¹' T i) = ∏ i ∈ S, P[X i ⁻¹' T i | E i] := by
    intro S T
    let F : ι → Set (AffineFamily g p) := fun i ↦ if i ∈ S then E i ∩ X i ⁻¹' T i else E i
    have hF_dep : ∀ i, DependsOnSet (B (some i)) (F i) := fun i ↦ by
      dsimp only [F]; split_ifs with hi
      · exact dependsOnSet_inter (hE_dep i) (dependsOnSet_preimage (hX_dep i) (T i))
      · exact hE_dep i
    have hinter_eq : Ω₀ ∩ (⋂ i ∈ S, X i ⁻¹' T i) = ⋂ x : Option ι, Option.elim x C F := by
      ext ω; simp only [Ω₀, Set.mem_inter_iff, Set.mem_iInter, Option.forall]
      constructor
      · rintro ⟨⟨hωC, hωE⟩, hωT⟩
        refine ⟨hωC, fun i ↦ ?_⟩; by_cases hi : i ∈ S <;> simp [F, hi, hωE i, hωT]
      · rintro ⟨hωC, hωF⟩
        refine ⟨⟨hωC, fun i ↦ ?_⟩, fun i hi ↦ ?_⟩
        · have hfi := hωF i; by_cases hi : i ∈ S <;> simp_all [F]
        · have hfi := hωF i; simp_all [F]
    have hP_inter : P (Ω₀ ∩ (⋂ i ∈ S, X i ⁻¹' T i)) = P C * ∏ i, P (F i) := by
      rw [hinter_eq, prob_iInter_of_dependsOn B hB _ (fun x ↦ match x with
        | none => hC_dep | some i => hF_dep i), Fintype.prod_option]; rfl
    rw [cond_apply hΩ₀_meas, hP_inter, hP_Ω₀]
    have hC_top : P C ≠ ⊤ := measure_ne_top P C
    have hE_top : ∀ i, P (E i) ≠ ⊤ := fun i ↦ measure_ne_top P (E i)
    rw [ENNReal.mul_inv (Or.inl hC_pos) (Or.inl hC_top), mul_mul_mul_comm,
      ENNReal.inv_mul_cancel hC_pos hC_top, one_mul,
      ENNReal.prod_inv_distrib (fun i _ _ _ _ ↦ Or.inl (hE_pos i)),
      ← Finset.prod_mul_distrib, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ S)]
    have hrest : (∏ x ∈ Finset.univ.filter (· ∉ S), (P (E x))⁻¹ * P (F x)) = 1 := by
      refine Finset.prod_eq_one fun i hi ↦ ?_
      have hi' : i ∉ S := (Finset.mem_filter.mp hi).2
      simp only [F, hi', ↓reduceIte]; exact ENNReal.inv_mul_cancel (hE_pos i) (hE_top i)
    rw [hrest, mul_one, Finset.filter_mem_eq_inter, Finset.univ_inter]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    simp only [F, hi, ↓reduceIte]; rw [cond_apply (Set.toFinite (E i)).measurableSet]
  have hmap : ∀ i, μ.map (X i) = (P[| E i]).map (X i) := fun i ↦ by
    ext T hT; rw [Measure.map_apply (hX_meas i) hT, Measure.map_apply (hX_meas i) hT]
    simpa using hrect {i} (fun j ↦ if h : j = i then h ▸ T else Set.univ)
  refine ⟨?_, hmap⟩
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S T hT; rw [hrect S T]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [← Measure.map_apply (hX_meas i) (hT i hi), ← hmap i,
    Measure.map_apply (hX_meas i) (hT i hi)]

/-! ### Distributional Properties of the Affine Family -/

/-- **One-point independence**: for every fixed $r \in \mathbb{F}_p$, the evaluations
$(P_u(r))_{u \in \mathrm{Fin}\,g}$ are mutually independent under `affineFamilyMeasure g p`. -/
theorem one_point_iIndepFun (g p : ℕ) [Fact (Nat.Prime p)] (r : ZMod p) :
    iIndepFun (fun u : Fin g ↦ fun ω : AffineFamily g p ↦ affineEval ω u r)
      (affineFamilyMeasure g p) := by
  let B : Option (Fin g) → Finset (Fin g)
    | none => ∅
    | some u => {u}
  have hB : Pairwise fun x y ↦ Disjoint (B x) (B y) := by
    intro x y hxy; rcases x with _ | u <;> rcases y with _ | v
    · exact (hxy rfl).elim
    · simp [B]
    · simp [B]
    · simp only [B, Finset.disjoint_singleton]; exact fun h ↦ hxy (congrArg some h)
  have hres := cond_iIndepFun_and_map_of_dependsOn B hB
    Set.univ (fun _ _ _ ↦ Iff.rfl) (by simp)
    (fun _ ↦ Set.univ) (fun _ _ _ _ ↦ Iff.rfl) (fun _ ↦ by simp)
    (fun u ω ↦ affineEval ω u r)
    (fun u ω ω' hω ↦ by simp [affineEval_def, hω u (Finset.mem_singleton_self u)])
    (fun _ ↦ measurable_of_finite _)
  have hcond_univ : (affineFamilyMeasure g p)[| Set.univ ∩ ⋂ _ : Fin g, Set.univ] =
      affineFamilyMeasure g p := by simp
  rw [hcond_univ] at hres; exact hres.1

/-- **One-point uniformity**: for every block $u \in \mathrm{Fin}\,g$ and every
$r \in \mathbb{F}_p$, $P_u(r)$ is uniformly distributed on $\mathbb{F}_p$. -/
theorem one_point_hasLaw (g p : ℕ) [Fact (Nat.Prime p)] (u : Fin g) (r : ZMod p) :
    HasLaw (fun ω : AffineFamily g p ↦ affineEval ω u r)
      (Measure.uniformOfFinset (Finset.univ : Finset (ZMod p)))
      (affineFamilyMeasure g p) := by
  refine hasLaw_uniformOfFinset_of_preimage_eq (measurable_of_finite _) fun s ↦ ?_
  let S : Finset (ZMod p × ZMod p) := Finset.univ.image (fun a : ZMod p ↦ (a, s - a * r))
  have hpre : (fun ω : AffineFamily g p ↦ affineEval ω u r) ⁻¹' {s} = {ω | ω u ∈ S} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq,
      Finset.mem_image, Finset.mem_univ, true_and, S, affineEval_def]
    refine ⟨fun h ↦ ⟨(ω u).1, Prod.ext rfl (by rw [← h]; ring)⟩, fun ⟨a, ha⟩ ↦ ?_⟩
    rw [congrArg Prod.fst ha.symm, congrArg Prod.snd ha.symm]; ring
  have hcard : S.card = p := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.fst h),
      Finset.card_univ, ZMod.card]
  rw [hpre, prob_single_block_mem u S, hcard, ZMod.card]
  have hp0 : (p : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (prime_ne_zero p)
  have hptop : (p : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top p
  push_cast
  calc ((p : ℝ≥0∞) / (p * p)) = (1 * (p : ℝ≥0∞)) / (p * p) := by rw [one_mul]
    _ = 1 / (p : ℝ≥0∞) := ENNReal.mul_div_mul_right 1 (p : ℝ≥0∞) hp0 hptop
    _ = (p : ℝ≥0∞)⁻¹ := one_div (p : ℝ≥0∞)

/-- **Two-point uniformity**: for every block $w \in \mathrm{Fin}\,g$ and distinct abscissae
$r \ne r'$ in $\mathbb{F}_p$, $(P_w(r), P_w(r'))$ is uniformly distributed on $\mathbb{F}_p^2$. -/
theorem two_point_hasLaw (g p : ℕ) [Fact (Nat.Prime p)] (w : Fin g)
    {r r' : ZMod p} (hrr' : r ≠ r') :
    HasLaw (fun ω : AffineFamily g p ↦ (affineEval ω w r, affineEval ω w r'))
      (Measure.uniformOfFinset (Finset.univ : Finset (ZMod p × ZMod p)))
      (affineFamilyMeasure g p) := by
  refine hasLaw_uniformOfFinset_of_preimage_eq (measurable_of_finite _) fun ss' ↦ ?_
  rcases ss' with ⟨s, s'⟩
  have hsub : r - r' ≠ 0 := sub_ne_zero.mpr hrr'
  let a₀ : ZMod p := (s - s') * (r - r')⁻¹
  let b₀ : ZMod p := s - a₀ * r
  let S : Finset (ZMod p × ZMod p) := {(a₀, b₀)}
  have hpre : (fun ω : AffineFamily g p ↦ (affineEval ω w r, affineEval ω w r')) ⁻¹' {(s, s')} =
      {ω | ω w ∈ S} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, Set.mem_ofPred_eq,
      Finset.mem_singleton, S, affineEval_def]
    constructor
    · rintro ⟨hr, hr'⟩
      have hmul : (ω w).1 * (r - r') = s - s' := by
        calc (ω w).1 * (r - r') = ((ω w).1 * r + (ω w).2) - ((ω w).1 * r' + (ω w).2) := by ring
          _ = s - s' := by rw [hr, hr']
      have ha : (ω w).1 = a₀ := by
        dsimp only [a₀]; rw [← hmul, mul_assoc, mul_inv_cancel₀ hsub, mul_one]
      have hb : (ω w).2 = b₀ := by dsimp only [b₀]; rw [← hr, ha]; ring
      exact Prod.ext ha hb
    · intro h
      have ha : (ω w).1 = a₀ := congrArg Prod.fst h
      have hb : (ω w).2 = b₀ := congrArg Prod.snd h
      refine ⟨by rw [ha, hb]; ring, ?_⟩
      calc (ω w).1 * r' + (ω w).2 = s - a₀ * (r - r') := by rw [ha, hb]; ring
        _ = s - (s - s') := by dsimp only [a₀]; rw [mul_assoc, inv_mul_cancel₀ hsub, mul_one]
        _ = s' := by ring
  rw [hpre, prob_single_block_mem w S, Finset.card_singleton, Fintype.card_prod, ZMod.card]
  simp [one_div]

private lemma prob_collisionPoint_eq_some_ennreal (g p : ℕ) [Fact (Nat.Prime p)]
    {u v : Fin g} (huv : u ≠ v) (r s : ZMod p) :
    affineFamilyMeasure g p {ω | collisionPoint ω u v = some (r, s)} =
      ((p * p - p : ℕ) : ℝ≥0∞) / ((p ^ 4 : ℕ) : ℝ≥0∞) := by
  let S : Finset ((ZMod p × ZMod p) × (ZMod p × ZMod p)) :=
    (Finset.univ.filter (fun q : ZMod p × ZMod p ↦ q.1 ≠ q.2)).image
      (fun q ↦ ((q.1, s - q.1 * r), (q.2, s - q.2 * r)))
  have hset : {ω : AffineFamily g p | collisionPoint ω u v = some (r, s)} =
      {ω | (ω u, ω v) ∈ S} := by
    ext ω
    simp only [Set.mem_ofPred_eq, collisionPoint_eq_some_iff, affineEval_def,
      Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, S]
    constructor
    · rintro ⟨hne, hu, hv⟩
      exact ⟨((ω u).1, (ω v).1), hne, Prod.ext (Prod.ext rfl (by rw [← hu]; ring))
        (Prod.ext rfl (by rw [← hv]; ring))⟩
    · rintro ⟨⟨a₁, a₂⟩, hne, h⟩
      rw [Prod.ext_iff, Prod.ext_iff, Prod.ext_iff] at h
      rcases h with ⟨⟨rfl, h2⟩, ⟨rfl, h4⟩⟩
      exact ⟨hne, by rw [← h2]; ring, by rw [← h4]; ring⟩
  have hinj : Function.Injective
      (fun q : ZMod p × ZMod p ↦ ((q.1, s - q.1 * r), (q.2, s - q.2 * r))) := fun _ _ h ↦
    Prod.ext (congrArg (Prod.fst ∘ Prod.fst) h) (congrArg (Prod.fst ∘ Prod.snd) h)
  rw [hset, prob_two_blocks_mem huv S, Finset.card_image_of_injective _ hinj, card_zmod_pair_ne]

/-- Exact probability of realizing a given collision point $(r, s)$ for distinct blocks $u \ne v$:
$\mathbb{P}[T_{uv} = (r, s)] = (p - 1) / p^3$. -/
theorem prob_collisionPoint_eq_some (g p : ℕ) [Fact (Nat.Prime p)]
    {u v : Fin g} (huv : u ≠ v) (r s : ZMod p) :
    (affineFamilyMeasure g p).real {ω | collisionPoint ω u v = some (r, s)} =
      ((p : ℝ) - 1) / (p : ℝ) ^ 3 := by
  rw [Measure.real_def, prob_collisionPoint_eq_some_ennreal g p huv r s, ENNReal.toReal_div]
  simp only [ENNReal.toReal_natCast]
  rw [Nat.cast_sub (Nat.le_mul_self p)]
  push_cast
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (prime_ne_zero p)
  field_simp

/-- Positivity of the collision point probability $\mathbb{P}[T_{uv} = (r, s)] > 0$ for
distinct blocks $u \ne v$. -/
theorem prob_collisionPoint_eq_some_pos (g p : ℕ) [Fact (Nat.Prime p)]
    {u v : Fin g} (huv : u ≠ v) (r s : ZMod p) :
    0 < (affineFamilyMeasure g p) {ω | collisionPoint ω u v = some (r, s)} := by
  rw [prob_collisionPoint_eq_some_ennreal g p huv r s]
  have hp2 : 2 ≤ p := prime_two_le p
  exact ENNReal.div_pos (Nat.cast_ne_zero.mpr (Nat.sub_ne_zero_of_lt (by nlinarith)))
    (ENNReal.natCast_ne_top _)

private lemma prob_collisionPoint_eq_some_ne_zero (g p : ℕ) [Fact (Nat.Prime p)]
    {u v : Fin g} (huv : u ≠ v) (r s : ZMod p) :
    (affineFamilyMeasure g p) {ω | collisionPoint ω u v = some (r, s)} ≠ 0 :=
  (prob_collisionPoint_eq_some_pos g p huv r s).ne'

/-- **Collision test composition (endpoints)**: conditional on $T_{uv} = (r, s)$, both $u$ and
$v$ belong to the collision test almost surely. -/
theorem collision_composition_endpoints (g p : ℕ) [Fact (Nat.Prime p)]
    (u v : Fin g) (r s : ZMod p) :
    ∀ᵐ ω ∂(affineFamilyMeasure g p)[| {ω | collisionPoint ω u v = some (r, s)}],
      memCollision ω u v u ∧ memCollision ω u v v := by
  refine ae_cond_of_forall_mem (Set.toFinite _).measurableSet fun ω hω ↦ ?_
  rw [Set.mem_ofPred_eq] at hω
  have hspec := (collisionPoint_eq_some_iff ω u v r s).mp hω
  exact ⟨(memCollision_of_eq_some hω).mpr hspec.2.1,
    (memCollision_of_eq_some hω).mpr hspec.2.2⟩

private lemma collision_composition_indep_and_law (g p : ℕ) [Fact (Nat.Prime p)]
    {u v : Fin g} (huv : u ≠ v) (r s : ZMod p) :
    let μ := (affineFamilyMeasure g p)[| {ω | collisionPoint ω u v = some (r, s)}]
    let X : {w : Fin g // w ≠ u ∧ w ≠ v} → AffineFamily g p → ℝ :=
      fun w ω ↦ if affineEval ω w.1 r = s then (1 : ℝ) else 0
    iIndepFun X μ ∧ ∀ w, HasLaw (X w) Ber((1 : ℝ), 0, ⟨1 / (p : ℝ),
      by positivity, div_le_self zero_le_one (by exact_mod_cast (prime_one_lt p).le)⟩) μ := by
  classical
  let ι := {w : Fin g // w ≠ u ∧ w ≠ v}
  let B : Option ι → Finset (Fin g)
    | none => {u, v}
    | some w => {w.1}
  have hB : Pairwise fun x y ↦ Disjoint (B x) (B y) := by
    intro x y hxy; rcases x with _ | w₁ <;> rcases y with _ | w₂
    · exact (hxy rfl).elim
    · simp only [B, Finset.disjoint_singleton_right, Finset.mem_insert, Finset.mem_singleton,
        not_or]
      exact w₂.2
    · simp only [B, Finset.disjoint_singleton_left, Finset.mem_insert, Finset.mem_singleton,
        not_or]
      exact w₁.2
    · simp only [B, Finset.disjoint_singleton]; exact fun h ↦ hxy (congrArg some (Subtype.ext h))
  let C : Set (AffineFamily g p) := {ω | collisionPoint ω u v = some (r, s)}
  have hC_dep : DependsOnSet (B none) C := fun ω ω' hω ↦ by
    simp only [C, Set.mem_ofPred_eq, collisionPoint_eq_some_iff, affineEval_def]
    rw [hω u (Finset.mem_insert_self u {v}),
      hω v (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))]
  let X : ι → AffineFamily g p → ℝ :=
    fun w ω ↦ if affineEval ω w.1 r = s then (1 : ℝ) else 0
  have hX_dep : ∀ w : ι, FunDependsOnSet (B (some w)) (X w) := fun w ω ω' hω ↦ by
    have heval : affineEval ω w.1 r = affineEval ω' w.1 r := by
      simp [affineEval_def, hω w.1 (Finset.mem_singleton_self w.1)]
    dsimp only [X]
    by_cases h1 : affineEval ω w.1 r = s
    · have h2 : affineEval ω' w.1 r = s := heval ▸ h1; simp [h1, h2]
    · have h2 : affineEval ω' w.1 r ≠ s := fun h ↦ h1 (heval.trans h); simp [h1, h2]
  have hres := cond_iIndepFun_and_map_of_dependsOn B hB C hC_dep
    (prob_collisionPoint_eq_some_ne_zero g p huv r s)
    (fun _ ↦ Set.univ) (fun _ _ _ _ ↦ Iff.rfl) (fun _ ↦ by simp)
    X hX_dep (fun _ ↦ measurable_of_finite _)
  have hcond_eq : (affineFamilyMeasure g p)[| C ∩ ⋂ _ : ι, Set.univ] =
      (affineFamilyMeasure g p)[| C] := by simp
  rw [hcond_eq] at hres
  refine ⟨hres.1, fun w ↦ ?_⟩
  let q : unitInterval := ⟨1 / (p : ℝ),
    by positivity, div_le_self zero_le_one (by exact_mod_cast (prime_one_lt p).le)⟩
  have hprob : IsProbabilityMeasure ((affineFamilyMeasure g p)[| C]) :=
    cond_isProbabilityMeasure (prob_collisionPoint_eq_some_ne_zero g p huv r s)
  refine hasLaw_bernoulli_of_preimage_eq q (measurable_of_finite _) (fun ω ↦ by
    dsimp only [X]; split_ifs <;> simp) ?_
  have hw_map : ((affineFamilyMeasure g p)[| C]).map (X w) =
      (affineFamilyMeasure g p).map (X w) := by simpa [cond_univ] using hres.2 w
  have h_apply := congrArg (fun ν : Measure ℝ ↦ ν {1}) hw_map
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton 1),
    Measure.map_apply (measurable_of_finite _) (measurableSet_singleton 1)] at h_apply
  have hpre : X w ⁻¹' {1} = (fun ω : AffineFamily g p ↦ affineEval ω w.1 r) ⁻¹' {s} := by
    ext ω; simp only [X, Set.mem_preimage, Set.mem_singleton_iff]; split_ifs with h <;> simp [h]
  have hlaw1 : (affineFamilyMeasure g p)
      ((fun ω : AffineFamily g p ↦ affineEval ω w.1 r) ⁻¹' {s}) =
      (Measure.uniformOfFinset (Finset.univ : Finset (ZMod p))) {s} :=
    (one_point_hasLaw g p w.1 r).measure_eq (measurableSet_singleton s)
  rw [h_apply, hpre, hlaw1, Measure.uniformOfFinset_apply_singleton, Finset.card_univ, ZMod.card]
  simp only [Finset.mem_univ, ↓reduceIte, ← ENNReal.ofReal_coe_nnreal]
  change (p : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / (p : ℝ))
  rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr (prime_pos p)), ENNReal.ofReal_one,
    ENNReal.ofReal_natCast, one_div]

/-- **Collision test composition (mutual independence)**: conditional on $T_{uv} = (r, s)$,
the membership indicators of blocks $w \notin \{u, v\}$ are mutually independent. -/
theorem collision_composition_iIndepFun (g p : ℕ) [Fact (Nat.Prime p)]
    {u v : Fin g} (huv : u ≠ v) (r s : ZMod p) :
    iIndepFun
      (fun w : {w : Fin g // w ≠ u ∧ w ≠ v} ↦
        fun ω : AffineFamily g p ↦ if affineEval ω w.1 r = s then (1 : ℝ) else 0)
      ((affineFamilyMeasure g p)[| {ω | collisionPoint ω u v = some (r, s)}]) :=
  (collision_composition_indep_and_law g p huv r s).1

/-- **Collision test composition (Bernoulli marginals)**: conditional on $T_{uv} = (r, s)$,
each block $w \notin \{u, v\}$ belongs to the collision test with probability $1 / p$. -/
theorem collision_composition_bernoulli (g p : ℕ) [Fact (Nat.Prime p)]
    {u v : Fin g} (huv : u ≠ v) (r s : ZMod p)
    (w : {w : Fin g // w ≠ u ∧ w ≠ v}) :
    HasLaw
      (fun ω : AffineFamily g p ↦ if affineEval ω w.1 r = s then (1 : ℝ) else 0)
      Ber((1 : ℝ), 0, ⟨1 / (p : ℝ),
        by positivity, div_le_self zero_le_one (by exact_mod_cast (prime_one_lt p).le)⟩)
      ((affineFamilyMeasure g p)[| {ω | collisionPoint ω u v = some (r, s)}]) :=
  (collision_composition_indep_and_law g p huv r s).2 w

/-- **Collision test composition (invariance in $(r, s)$)**: conditional on $T_{uv} = (r, s)$,
the joint law of the membership indicators outside $\{u, v\}$ is independent of $(r, s)$. -/
theorem collision_composition_map_eq (g p : ℕ) [Fact (Nat.Prime p)]
    {u v : Fin g} (huv : u ≠ v) (r₁ s₁ r₂ s₂ : ZMod p) :
    ((affineFamilyMeasure g p)[| {ω | collisionPoint ω u v = some (r₁, s₁)}]).map
      (fun ω (w : {w : Fin g // w ≠ u ∧ w ≠ v}) ↦
        if affineEval ω w.1 r₁ = s₁ then (1 : ℝ) else 0) =
    ((affineFamilyMeasure g p)[| {ω | collisionPoint ω u v = some (r₂, s₂)}]).map
      (fun ω (w : {w : Fin g // w ≠ u ∧ w ≠ v}) ↦
        if affineEval ω w.1 r₂ = s₂ then (1 : ℝ) else 0) := by
  let q : unitInterval := ⟨1 / (p : ℝ),
    by positivity, div_le_self zero_le_one (by exact_mod_cast (prime_one_lt p).le)⟩
  have hpi : ∀ r s : ZMod p,
      ((affineFamilyMeasure g p)[| {ω | collisionPoint ω u v = some (r, s)}]).map
        (fun ω (w : {w : Fin g // w ≠ u ∧ w ≠ v}) ↦
          if affineEval ω w.1 r = s then (1 : ℝ) else 0) =
      Measure.pi (fun _ : {w : Fin g // w ≠ u ∧ w ≠ v} ↦ Ber((1 : ℝ), 0, q)) := by
    intro r s
    rw [(collision_composition_iIndepFun g p huv r s).map_fun_eq_pi_map
      (fun _ ↦ (measurable_of_finite _).aemeasurable)]
    congr 1; funext w; exact (collision_composition_bernoulli g p huv r s w).map_eq
  rw [hpi r₁ s₁, hpi r₂ s₂]

/-! ### First Coordinate Distribution and Separation Bound -/

private lemma prob_slope_ne {g p : ℕ} [Fact (Nat.Prime p)] {u v : Fin g} (huv : u ≠ v) :
    affineFamilyMeasure g p {ω | (ω u).1 ≠ (ω v).1} =
      ((p * p - p : ℕ) : ℝ≥0∞) / ((p * p : ℕ) : ℝ≥0∞) := by
  let S : Finset ((ZMod p × ZMod p) × (ZMod p × ZMod p)) :=
    Finset.univ.filter (fun pr ↦ pr.1.1 ≠ pr.2.1)
  have hset : {ω : AffineFamily g p | (ω u).1 ≠ (ω v).1} = {ω | (ω u, ω v) ∈ S} := by
    ext ω; simp [S]
  have hcard : S.card = (p * p - p) * (p * p) := by
    let Φ : ((ZMod p × ZMod p) × (ZMod p × ZMod p)) ≃
        (ZMod p × ZMod p) × (ZMod p × ZMod p) :=
      { toFun := fun pr ↦ ((pr.1.1, pr.2.1), (pr.1.2, pr.2.2))
        invFun := fun pr ↦ ((pr.1.1, pr.2.1), (pr.1.2, pr.2.2))
        left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
    let D : Finset (ZMod p × ZMod p) := Finset.univ.filter (fun q : ZMod p × ZMod p ↦ q.1 ≠ q.2)
    have hbij : S.card = (D ×ˢ (Finset.univ : Finset (ZMod p × ZMod p))).card := by
      refine Finset.card_bij (fun pr _ ↦ Φ pr) ?_ ?_ ?_
      · intro pr hpr
        exact Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hpr).2⟩,
            Finset.mem_univ _⟩
      · exact fun _ _ _ _ h ↦ Φ.injective h
      · intro pr hpr
        rw [Finset.mem_product, Finset.mem_filter] at hpr
        exact ⟨Φ.symm pr, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpr.1.2⟩,
          Φ.apply_symm_apply pr⟩
    rw [hbij, Finset.card_product, card_zmod_pair_ne, Finset.card_univ, Fintype.card_prod,
      ZMod.card]
  rw [hset, prob_two_blocks_mem huv S, hcard]
  have hp2 : (p ^ 4 : ℕ) = (p * p) * (p * p) := by ring
  rw [hp2, Nat.cast_mul, Nat.cast_mul (p * p) (p * p)]
  exact ENNReal.mul_div_mul_right _ _
    (Nat.cast_ne_zero.mpr (mul_ne_zero (prime_ne_zero p) (prime_ne_zero p)))
    (ENNReal.natCast_ne_top _)

private lemma prob_slope_ne_ne_zero {g p : ℕ} [Fact (Nat.Prime p)] {u v : Fin g} (huv : u ≠ v) :
    affineFamilyMeasure g p {ω | (ω u).1 ≠ (ω v).1} ≠ 0 := by
  rw [prob_slope_ne huv]
  have hp2 : 2 ≤ p := prime_two_le p
  exact ENNReal.div_ne_zero.mpr
    ⟨Nat.cast_ne_zero.mpr (Nat.sub_ne_zero_of_lt (by nlinarith)), ENNReal.natCast_ne_top _⟩

/-- **First collision coordinate uniformity**: for distinct blocks $u \ne v$, conditional on
$\mathcal{C}_{uv} = \{a_u \ne a_v\}$, the first coordinate $r_{uv}^*$ is uniform on
$\mathbb{F}_p$. -/
theorem collision_first_coord_hasLaw (g p : ℕ) [Fact (Nat.Prime p)]
    {u v : Fin g} (huv : u ≠ v) :
    HasLaw (fun ω : AffineFamily g p ↦ firstCoord ω u v)
      (Measure.uniformOfFinset (Finset.univ : Finset (ZMod p)))
      ((affineFamilyMeasure g p)[| {ω | (ω u).1 ≠ (ω v).1}]) := by
  refine hasLaw_uniformOfFinset_of_preimage_eq (measurable_of_finite _) fun r ↦ ?_
  let E : Set (AffineFamily g p) := {ω | (ω u).1 ≠ (ω v).1}
  rw [cond_apply (Set.toFinite E).measurableSet]
  let S : Finset ((ZMod p × ZMod p) × (ZMod p × ZMod p)) :=
    ((Finset.univ.filter (fun q : ZMod p × ZMod p ↦ q.1 ≠ q.2)) ×ˢ
      (Finset.univ : Finset (ZMod p))).image
      (fun x ↦ ((x.1.1, x.2), (x.1.2, x.2 + (x.1.1 - x.1.2) * r)))
  have hinter : E ∩ (fun ω : AffineFamily g p ↦ firstCoord ω u v) ⁻¹' {r} =
      {ω | (ω u, ω v) ∈ S} := by
    ext ω
    simp only [E, firstCoord, collisionPoint, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff, Set.mem_ofPred_eq, Finset.mem_image, Finset.mem_product,
      Finset.mem_filter, Finset.mem_univ, true_and, S]
    constructor
    · rintro ⟨hne, hr⟩
      simp only [hne, ↓reduceIte, Option.map_some, Option.getD_some] at hr
      have hsub : (ω u).1 - (ω v).1 ≠ 0 := sub_ne_zero.mpr hne
      have hmul : ((ω u).1 - (ω v).1) * r = (ω v).2 - (ω u).2 := by
        rw [← hr, mul_comm ((ω v).2 - (ω u).2), ← mul_assoc, mul_inv_cancel₀ hsub, one_mul]
      refine ⟨(((ω u).1, (ω v).1), (ω u).2), ⟨hne, trivial⟩,
        Prod.ext (Prod.ext rfl rfl) (Prod.ext rfl ?_)⟩
      dsimp only; rw [hmul]; ring
    · rintro ⟨⟨⟨a₁, a₂⟩, b₁⟩, ⟨hne, _⟩, h⟩
      rw [Prod.ext_iff, Prod.ext_iff, Prod.ext_iff] at h
      rcases h with ⟨⟨rfl, rfl⟩, ⟨rfl, h4⟩⟩
      refine ⟨hne, ?_⟩
      simp only [hne, ↓reduceIte, Option.map_some, Option.getD_some]
      have hsub : (ω u).1 - (ω v).1 ≠ 0 := sub_ne_zero.mpr hne
      have hdiff : (ω v).2 - (ω u).2 = ((ω u).1 - (ω v).1) * r := by rw [← h4]; ring
      rw [hdiff, mul_comm ((ω u).1 - (ω v).1) r, mul_assoc, mul_inv_cancel₀ hsub, mul_one]
  have hinj : Function.Injective
      (fun x : (ZMod p × ZMod p) × ZMod p ↦
        ((x.1.1, x.2), (x.1.2, x.2 + (x.1.1 - x.1.2) * r))) := by
    rintro ⟨⟨a₁, a₂⟩, b₁⟩ ⟨⟨a₁', a₂'⟩, b₁'⟩ h
    simp only [Prod.mk.injEq] at h; rcases h with ⟨⟨rfl, rfl⟩, ⟨rfl, _⟩⟩; rfl
  have hcard : S.card = (p * p - p) * p := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_product, card_zmod_pair_ne,
      Finset.card_univ, ZMod.card]
  rw [hinter, prob_two_blocks_mem huv S, hcard, prob_slope_ne huv, ZMod.card]
  have hp2 : 2 ≤ p := prime_two_le p
  have hp4 : (p ^ 4 : ℕ) = (p * p) * (p * p) := by ring
  rw [hp4, Nat.cast_mul (p * p - p) p, Nat.cast_mul (p * p) (p * p)]
  set d : ℝ≥0∞ := ((p * p - p : ℕ) : ℝ≥0∞)
  set q : ℝ≥0∞ := ((p * p : ℕ) : ℝ≥0∞)
  have hd0 : d ≠ 0 := Nat.cast_ne_zero.mpr (Nat.sub_ne_zero_of_lt (by nlinarith))
  have hdtop : d ≠ ⊤ := ENNReal.natCast_ne_top _
  have hq0 : q ≠ 0 := Nat.cast_ne_zero.mpr (mul_ne_zero (prime_ne_zero p) (prime_ne_zero p))
  have hqtop : q ≠ ⊤ := ENNReal.natCast_ne_top _
  have hp0 : (p : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (prime_ne_zero p)
  have hptop : (p : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top p
  simp_rw [div_eq_mul_inv]
  rw [ENNReal.mul_inv (Or.inl hq0) (Or.inl hqtop)]
  calc (d * q⁻¹)⁻¹ * (d * p * (q⁻¹ * q⁻¹))
      = ((d * q⁻¹)⁻¹ * (d * q⁻¹)) * (p * q⁻¹) := by ring
    _ = 1 * (p * q⁻¹) := by
        rw [ENNReal.inv_mul_cancel (mul_ne_zero hd0 (ENNReal.inv_ne_zero.mpr hqtop))
          (ENNReal.mul_ne_top hdtop (ENNReal.inv_ne_top.mpr hq0))]
    _ = (p : ℝ≥0∞)⁻¹ := by
        rw [one_mul, show q = (p : ℝ≥0∞) * p from Nat.cast_mul p p,
          ENNReal.mul_inv (Or.inl hp0) (Or.inl hptop), ← mul_assoc,
          ENNReal.mul_inv_cancel hp0 hptop, one_mul]

private lemma first_coord_disjoint_aux (g p : ℕ) [Fact (Nat.Prime p)]
    {u v u' v' : Fin g} (huv : u ≠ v) (huv' : u' ≠ v')
    (hdisj : Disjoint ({u, v} : Finset (Fin g)) {u', v'}) :
    let μ := (affineFamilyMeasure g p)[| {ω | (ω u).1 ≠ (ω v).1 ∧ (ω u').1 ≠ (ω v').1}]
    IndepFun (fun ω : AffineFamily g p ↦ firstCoord ω u v)
      (fun ω : AffineFamily g p ↦ firstCoord ω u' v') μ ∧
    HasLaw (fun ω : AffineFamily g p ↦ firstCoord ω u v)
      (Measure.uniformOfFinset (Finset.univ : Finset (ZMod p))) μ ∧
    HasLaw (fun ω : AffineFamily g p ↦ firstCoord ω u' v')
      (Measure.uniformOfFinset (Finset.univ : Finset (ZMod p))) μ := by
  let B : Option (Fin 2) → Finset (Fin g)
    | none => ∅ | some 0 => {u, v} | some 1 => {u', v'}
  have hB : Pairwise fun x y ↦ Disjoint (B x) (B y) := by
    intro x y hxy; rcases x with _ | x <;> rcases y with _ | y
    · exact (hxy rfl).elim
    · simp [B]
    · simp [B]
    · fin_cases x <;> fin_cases y
      · exact (hxy rfl).elim
      · exact hdisj
      · exact hdisj.symm
      · exact (hxy rfl).elim
  let E : Fin 2 → Set (AffineFamily g p)
    | 0 => {ω | (ω u).1 ≠ (ω v).1} | 1 => {ω | (ω u').1 ≠ (ω v').1}
  have hE_dep : ∀ i : Fin 2, DependsOnSet (B (some i)) (E i) := fun i ω ω' hω ↦ by
    fin_cases i
    · simp only [E, Set.mem_ofPred_eq, hω u (Finset.mem_insert_self u {v}),
        hω v (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))]
    · simp only [E, Set.mem_ofPred_eq, hω u' (Finset.mem_insert_self u' {v'}),
        hω v' (Finset.mem_insert_of_mem (Finset.mem_singleton_self v'))]
  have hE_pos : ∀ i : Fin 2, affineFamilyMeasure g p (E i) ≠ 0 := fun i ↦ by
    fin_cases i
    · exact prob_slope_ne_ne_zero huv
    · exact prob_slope_ne_ne_zero huv'
  let X : Fin 2 → AffineFamily g p → ZMod p
    | 0 => fun ω ↦ firstCoord ω u v | 1 => fun ω ↦ firstCoord ω u' v'
  have hX_dep : ∀ i : Fin 2, FunDependsOnSet (B (some i)) (X i) := fun i ω ω' hω ↦ by
    fin_cases i
    · simp only [X, firstCoord, collisionPoint, hω u (Finset.mem_insert_self u {v}),
        hω v (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))]
    · simp only [X, firstCoord, collisionPoint, hω u' (Finset.mem_insert_self u' {v'}),
        hω v' (Finset.mem_insert_of_mem (Finset.mem_singleton_self v'))]
  have hres := cond_iIndepFun_and_map_of_dependsOn B hB
    Set.univ (fun _ _ _ ↦ Iff.rfl) (by simp) E hE_dep hE_pos
    X hX_dep (fun _ ↦ measurable_of_finite _)
  have hcond_eq : (affineFamilyMeasure g p)[| Set.univ ∩ ⋂ i : Fin 2, E i] =
      (affineFamilyMeasure g p)[| {ω | (ω u).1 ≠ (ω v).1 ∧ (ω u').1 ≠ (ω v').1}] := by
    congr 1; ext ω; simp [E, Fin.forall_fin_two]
  rw [hcond_eq] at hres
  refine ⟨hres.1.indepFun (by decide : (0 : Fin 2) ≠ 1),
    ⟨(measurable_of_finite _).aemeasurable,
      hres.2 0 ▸ (collision_first_coord_hasLaw g p huv).map_eq⟩,
    ⟨(measurable_of_finite _).aemeasurable,
      hres.2 1 ▸ (collision_first_coord_hasLaw g p huv').map_eq⟩⟩

/-- **First collision coordinate independence (disjoint pairs)**: for disjoint pairs $\{u, v\}$
and $\{u', v'\}$, $r_{uv}^*$ and $r_{u'v'}^*$ are independent conditional on
$\mathcal{C}_{uv} \cap \mathcal{C}_{u'v'}$. -/
theorem collision_first_coord_indep_disjoint (g p : ℕ) [Fact (Nat.Prime p)]
    {u v u' v' : Fin g} (huv : u ≠ v) (huv' : u' ≠ v')
    (hdisj : Disjoint ({u, v} : Finset (Fin g)) {u', v'}) :
    IndepFun (fun ω : AffineFamily g p ↦ firstCoord ω u v)
      (fun ω : AffineFamily g p ↦ firstCoord ω u' v')
      ((affineFamilyMeasure g p)[| {ω | (ω u).1 ≠ (ω v).1 ∧ (ω u').1 ≠ (ω v').1}]) :=
  (first_coord_disjoint_aux g p huv huv' hdisj).1

/-- Marginal uniform law of $r_{uv}^*$ for disjoint pairs $\{u, v\}$ and $\{u', v'\}$ conditional
on $\mathcal{C}_{uv} \cap \mathcal{C}_{u'v'}$. -/
theorem collision_first_coord_hasLaw_disjoint_left (g p : ℕ) [Fact (Nat.Prime p)]
    {u v u' v' : Fin g} (huv : u ≠ v) (huv' : u' ≠ v')
    (hdisj : Disjoint ({u, v} : Finset (Fin g)) {u', v'}) :
    HasLaw (fun ω : AffineFamily g p ↦ firstCoord ω u v)
      (Measure.uniformOfFinset (Finset.univ : Finset (ZMod p)))
      ((affineFamilyMeasure g p)[| {ω | (ω u).1 ≠ (ω v).1 ∧ (ω u').1 ≠ (ω v').1}]) :=
  (first_coord_disjoint_aux g p huv huv' hdisj).2.1

/-- Marginal uniform law of $r_{u'v'}^*$ for disjoint pairs $\{u, v\}$ and $\{u', v'\}$
conditional on $\mathcal{C}_{uv} \cap \mathcal{C}_{u'v'}$. -/
theorem collision_first_coord_hasLaw_disjoint_right (g p : ℕ) [Fact (Nat.Prime p)]
    {u v u' v' : Fin g} (huv : u ≠ v) (huv' : u' ≠ v')
    (hdisj : Disjoint ({u, v} : Finset (Fin g)) {u', v'}) :
    HasLaw (fun ω : AffineFamily g p ↦ firstCoord ω u' v')
      (Measure.uniformOfFinset (Finset.univ : Finset (ZMod p)))
      ((affineFamilyMeasure g p)[| {ω | (ω u).1 ≠ (ω v).1 ∧ (ω u').1 ≠ (ω v').1}]) :=
  (first_coord_disjoint_aux g p huv huv' hdisj).2.2

private lemma prob_single_slope_ne_const {g p : ℕ} [Fact (Nat.Prime p)]
    (v : Fin g) (a₁ : ZMod p) :
    affineFamilyMeasure g p {ω | (ω v).1 ≠ a₁} = ((p - 1 : ℕ) : ℝ≥0∞) / (p : ℝ≥0∞) := by
  let S : Finset (ZMod p × ZMod p) := Finset.univ.filter (fun q : ZMod p × ZMod p ↦ q.1 ≠ a₁)
  have hset : {ω : AffineFamily g p | (ω v).1 ≠ a₁} = {ω | ω v ∈ S} := by ext ω; simp [S]
  have hcard : S.card = (p - 1) * p := by
    have hfilt : S = (Finset.univ.erase a₁) ×ˢ (Finset.univ : Finset (ZMod p)) := by
      ext ⟨x, y⟩; simp [S, Finset.mem_erase]
    rw [hfilt, Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ a₁),
      Finset.card_univ, ZMod.card]
  rw [hset, prob_single_block_mem v S, hcard, Nat.cast_mul, Nat.cast_mul p p]
  exact ENNReal.mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr (prime_ne_zero p))
    (ENNReal.natCast_ne_top p)

private lemma prob_single_slope_ne_const_ne_zero {g p : ℕ} [Fact (Nat.Prime p)]
    (v : Fin g) (a₁ : ZMod p) :
    affineFamilyMeasure g p {ω | (ω v).1 ≠ a₁} ≠ 0 := by
  rw [prob_single_slope_ne_const v a₁]; have hp2 : 2 ≤ p := prime_two_le p
  exact ENNReal.div_ne_zero.mpr ⟨Nat.cast_ne_zero.mpr (by omega), ENNReal.natCast_ne_top p⟩

private lemma hasLaw_single_block_first_coord {g p : ℕ} [Fact (Nat.Prime p)]
    (v : Fin g) (c : ZMod p × ZMod p) :
    HasLaw (fun ω : AffineFamily g p ↦ ((ω v).2 - c.2) * (c.1 - (ω v).1)⁻¹)
      (Measure.uniformOfFinset (Finset.univ : Finset (ZMod p)))
      ((affineFamilyMeasure g p)[| {ω | (ω v).1 ≠ c.1}]) := by
  refine hasLaw_uniformOfFinset_of_preimage_eq (measurable_of_finite _) fun r ↦ ?_
  let E : Set (AffineFamily g p) := {ω | (ω v).1 ≠ c.1}
  rw [cond_apply (Set.toFinite E).measurableSet]
  let S : Finset (ZMod p × ZMod p) :=
    (Finset.univ.erase c.1).image (fun a : ZMod p ↦ (a, c.2 + (c.1 - a) * r))
  have hinter : E ∩
      (fun ω : AffineFamily g p ↦ ((ω v).2 - c.2) * (c.1 - (ω v).1)⁻¹) ⁻¹' {r} =
      {ω | ω v ∈ S} := by
    ext ω
    simp only [E, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
      Set.mem_ofPred_eq, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, S]
    constructor
    · rintro ⟨hne, hr⟩
      have hsub : c.1 - (ω v).1 ≠ 0 := sub_ne_zero.mpr hne.symm
      have hmul : (c.1 - (ω v).1) * r = (ω v).2 - c.2 := by
        rw [← hr, mul_comm ((ω v).2 - c.2), ← mul_assoc, mul_inv_cancel₀ hsub, one_mul]
      exact ⟨(ω v).1, hne, Prod.ext rfl (by rw [hmul]; ring)⟩
    · rintro ⟨a, hne, h⟩
      rw [Prod.ext_iff] at h; rcases h with ⟨rfl, h2⟩
      refine ⟨hne, ?_⟩
      have hsub : c.1 - (ω v).1 ≠ 0 := sub_ne_zero.mpr hne.symm
      have hdiff : (ω v).2 - c.2 = (c.1 - (ω v).1) * r := by rw [← h2]; ring
      rw [hdiff, mul_comm (c.1 - (ω v).1) r, mul_assoc, mul_inv_cancel₀ hsub, mul_one]
  have hcard : S.card = p - 1 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.fst h),
      Finset.card_erase_of_mem (Finset.mem_univ c.1), Finset.card_univ, ZMod.card]
  rw [hinter, prob_single_block_mem v S, hcard, prob_single_slope_ne_const v c.1, ZMod.card,
    Nat.cast_mul p p]
  have hp2 : 2 ≤ p := prime_two_le p
  exact ennreal_inv_div_mul_div_sq (by omega) (prime_ne_zero p)

private lemma first_coord_shared_aux (g p : ℕ) [Fact (Nat.Prime p)]
    {u v v' : Fin g} (huv : u ≠ v) (huv' : u ≠ v') (hvv' : v ≠ v') (c : ZMod p × ZMod p) :
    let μ := (affineFamilyMeasure g p)[|
      {ω | (ω u).1 ≠ (ω v).1 ∧ (ω u).1 ≠ (ω v').1 ∧ ω u = c}]
    IndepFun (fun ω : AffineFamily g p ↦ firstCoord ω u v)
      (fun ω : AffineFamily g p ↦ firstCoord ω u v') μ ∧
    HasLaw (fun ω : AffineFamily g p ↦ firstCoord ω u v)
      (Measure.uniformOfFinset (Finset.univ : Finset (ZMod p))) μ ∧
    HasLaw (fun ω : AffineFamily g p ↦ firstCoord ω u v')
      (Measure.uniformOfFinset (Finset.univ : Finset (ZMod p))) μ := by
  let B : Option (Fin 2) → Finset (Fin g)
    | none => {u} | some 0 => {v} | some 1 => {v'}
  have hB : Pairwise fun x y ↦ Disjoint (B x) (B y) := by
    intro x y hxy; rcases x with _ | x <;> rcases y with _ | y
    · exact (hxy rfl).elim
    · fin_cases y
      · simpa [B] using huv
      · simpa [B] using huv'
    · fin_cases x
      · simpa [B] using huv.symm
      · simpa [B] using huv'.symm
    · fin_cases x <;> fin_cases y
      · exact (hxy rfl).elim
      · simpa [B] using hvv'
      · simpa [B] using hvv'.symm
      · exact (hxy rfl).elim
  let C : Set (AffineFamily g p) := {ω | ω u = c}
  have hC_dep : DependsOnSet (B none) C := fun ω ω' hω ↦ by
    simp only [C, Set.mem_ofPred_eq, hω u (Finset.mem_singleton_self u)]
  have hC_pos : affineFamilyMeasure g p C ≠ 0 := by
    have hset : C = {ω | ω u ∈ ({c} : Finset (ZMod p × ZMod p))} := by ext ω; simp [C]
    rw [hset, prob_single_block_mem u {c}, Finset.card_singleton, Nat.cast_one]
    exact ENNReal.div_ne_zero.mpr ⟨one_ne_zero, ENNReal.natCast_ne_top _⟩
  let E : Fin 2 → Set (AffineFamily g p)
    | 0 => {ω | (ω v).1 ≠ c.1} | 1 => {ω | (ω v').1 ≠ c.1}
  have hE_dep : ∀ i : Fin 2, DependsOnSet (B (some i)) (E i) := fun i ω ω' hω ↦ by
    fin_cases i
    · simp only [E, Set.mem_ofPred_eq, hω v (Finset.mem_singleton_self v)]
    · simp only [E, Set.mem_ofPred_eq, hω v' (Finset.mem_singleton_self v')]
  have hE_pos : ∀ i : Fin 2, affineFamilyMeasure g p (E i) ≠ 0 := fun i ↦ by
    fin_cases i
    · exact prob_single_slope_ne_const_ne_zero v c.1
    · exact prob_single_slope_ne_const_ne_zero v' c.1
  let X : Fin 2 → AffineFamily g p → ZMod p
    | 0 => fun ω ↦ ((ω v).2 - c.2) * (c.1 - (ω v).1)⁻¹
    | 1 => fun ω ↦ ((ω v').2 - c.2) * (c.1 - (ω v').1)⁻¹
  have hX_dep : ∀ i : Fin 2, FunDependsOnSet (B (some i)) (X i) := fun i ω ω' hω ↦ by
    fin_cases i
    · simp only [X, hω v (Finset.mem_singleton_self v)]
    · simp only [X, hω v' (Finset.mem_singleton_self v')]
  have hres := cond_iIndepFun_and_map_of_dependsOn B hB C hC_dep hC_pos
    E hE_dep hE_pos X hX_dep (fun _ ↦ measurable_of_finite _)
  let S : Set (AffineFamily g p) :=
    {ω | (ω u).1 ≠ (ω v).1 ∧ (ω u).1 ≠ (ω v').1 ∧ ω u = c}
  have hS_eq : C ∩ ⋂ i : Fin 2, E i = S := by
    ext ω
    simp only [C, E, S, Set.mem_inter_iff, Set.mem_iInter, Fin.forall_fin_two, Set.mem_ofPred_eq]
    exact ⟨fun ⟨hu, hv, hv'⟩ ↦ ⟨hu ▸ hv.symm, hu ▸ hv'.symm, hu⟩,
      fun ⟨hv, hv', hu⟩ ↦ ⟨hu, hu ▸ hv.symm, hu ▸ hv'.symm⟩⟩
  rw [hS_eq] at hres
  let μ := (affineFamilyMeasure g p)[| S]
  have hS_meas : MeasurableSet S := (Set.toFinite S).measurableSet
  have hae0 : X 0 =ᵐ[μ] (fun ω ↦ firstCoord ω u v) :=
    ae_cond_of_forall_mem hS_meas fun ω hω ↦ by
      dsimp only [S] at hω; rcases hω with ⟨h1, _, rfl⟩; simp [X, firstCoord, collisionPoint, h1]
  have hae1 : X 1 =ᵐ[μ] (fun ω ↦ firstCoord ω u v') :=
    ae_cond_of_forall_mem hS_meas fun ω hω ↦ by
      dsimp only [S] at hω; rcases hω with ⟨_, h2, rfl⟩; simp [X, firstCoord, collisionPoint, h2]
  refine ⟨(hres.1.indepFun (by decide : (0 : Fin 2) ≠ 1)).congr hae0 hae1,
    HasLaw.congr ⟨(measurable_of_finite _).aemeasurable,
      hres.2 0 ▸ (hasLaw_single_block_first_coord v c).map_eq⟩ hae0.symm,
    HasLaw.congr ⟨(measurable_of_finite _).aemeasurable,
      hres.2 1 ▸ (hasLaw_single_block_first_coord v' c).map_eq⟩ hae1.symm⟩

/-- **First collision coordinate independence (shared block)**: for pairs $\{u, v\}$ and
$\{u, v'\}$ sharing a block $u$ with $v \ne v'$, $r_{uv}^*$ and $r_{uv'}^*$ are independent
conditional on $\mathcal{C}_{uv} \cap \mathcal{C}_{uv'}$ and the coefficients $(a_u, b_u) = c$
of the shared block. -/
theorem collision_first_coord_indep_shared (g p : ℕ) [Fact (Nat.Prime p)]
    {u v v' : Fin g} (huv : u ≠ v) (huv' : u ≠ v') (hvv' : v ≠ v') (c : ZMod p × ZMod p) :
    IndepFun (fun ω : AffineFamily g p ↦ firstCoord ω u v)
      (fun ω : AffineFamily g p ↦ firstCoord ω u v')
      ((affineFamilyMeasure g p)[|
        {ω | (ω u).1 ≠ (ω v).1 ∧ (ω u).1 ≠ (ω v').1 ∧ ω u = c}]) :=
  (first_coord_shared_aux g p huv huv' hvv' c).1

/-- Marginal uniform law of $r_{uv}^*$ for shared-block pairs $\{u, v\}$ and $\{u, v'\}$
conditional on $\mathcal{C}_{uv} \cap \mathcal{C}_{uv'} \cap \{P_u = c\}$. -/
theorem collision_first_coord_hasLaw_shared_left (g p : ℕ) [Fact (Nat.Prime p)]
    {u v v' : Fin g} (huv : u ≠ v) (huv' : u ≠ v') (hvv' : v ≠ v') (c : ZMod p × ZMod p) :
    HasLaw (fun ω : AffineFamily g p ↦ firstCoord ω u v)
      (Measure.uniformOfFinset (Finset.univ : Finset (ZMod p)))
      ((affineFamilyMeasure g p)[|
        {ω | (ω u).1 ≠ (ω v).1 ∧ (ω u).1 ≠ (ω v').1 ∧ ω u = c}]) :=
  (first_coord_shared_aux g p huv huv' hvv' c).2.1

/-- Marginal uniform law of $r_{uv'}^*$ for shared-block pairs $\{u, v\}$ and $\{u, v'\}$
conditional on $\mathcal{C}_{uv} \cap \mathcal{C}_{uv'} \cap \{P_u = c\}$. -/
theorem collision_first_coord_hasLaw_shared_right (g p : ℕ) [Fact (Nat.Prime p)]
    {u v v' : Fin g} (huv : u ≠ v) (huv' : u ≠ v') (hvv' : v ≠ v') (c : ZMod p × ZMod p) :
    HasLaw (fun ω : AffineFamily g p ↦ firstCoord ω u v')
      (Measure.uniformOfFinset (Finset.univ : Finset (ZMod p)))
      ((affineFamilyMeasure g p)[|
        {ω | (ω u).1 ≠ (ω v).1 ∧ (ω u).1 ≠ (ω v').1 ∧ ω u = c}]) :=
  (first_coord_shared_aux g p huv huv' hvv' c).2.2

private lemma prob_eq_of_indepFun_uniform {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    [Fact (Nat.Prime p)] {μ : Measure Ω} {X Y : Ω → ZMod p}
    (hXm : Measurable X) (hYm : Measurable Y) (hindep : IndepFun X Y μ)
    (hX : HasLaw X (Measure.uniformOfFinset (Finset.univ : Finset (ZMod p))) μ)
    (hY : HasLaw Y (Measure.uniformOfFinset (Finset.univ : Finset (ZMod p))) μ) :
    μ {ω | X ω = Y ω} = (p : ℝ≥0∞)⁻¹ := by
  have hdecomp : {ω | X ω = Y ω} = ⋃ r : ZMod p, (X ⁻¹' {r} ∩ Y ⁻¹' {r}) := by
    ext ω; simp [eq_comm]
  have hdisj : Pairwise fun r₁ r₂ : ZMod p ↦ Disjoint (X ⁻¹' {r₁} ∩ Y ⁻¹' {r₁})
      (X ⁻¹' {r₂} ∩ Y ⁻¹' {r₂}) := fun r₁ r₂ hr ↦ by
    dsimp only; rw [Set.disjoint_left]; intro ω h1 h2; exact hr (h1.1.symm.trans h2.1)
  have hmeas : ∀ r : ZMod p, MeasurableSet (X ⁻¹' {r} ∩ Y ⁻¹' {r}) := fun r ↦
    (hXm (measurableSet_singleton r)).inter (hYm (measurableSet_singleton r))
  rw [hdecomp, measure_iUnion hdisj hmeas]
  have hprob_eq : ∀ {Z : Ω → ZMod p},
      HasLaw Z (Measure.uniformOfFinset (Finset.univ : Finset (ZMod p))) μ →
      ∀ r : ZMod p, μ (Z ⁻¹' {r}) = (p : ℝ≥0∞)⁻¹ := @fun Z hZ r ↦ by
    have h1 : μ (Z ⁻¹' {r}) = (Measure.uniformOfFinset (Finset.univ : Finset (ZMod p))) {r} :=
      hZ.measure_eq (measurableSet_singleton r)
    rw [Measure.uniformOfFinset_apply_singleton, Finset.card_univ, ZMod.card] at h1
    simpa using h1
  have hterm : ∀ r : ZMod p, μ (X ⁻¹' {r} ∩ Y ⁻¹' {r}) = (p : ℝ≥0∞)⁻¹ * (p : ℝ≥0∞)⁻¹ := fun r ↦ by
    rw [hindep.measure_inter_preimage_eq_mul _ _
      (measurableSet_singleton r) (measurableSet_singleton r), hprob_eq hX r, hprob_eq hY r]
  rw [tsum_fintype, Finset.sum_congr rfl (fun r _ ↦ hterm r), Finset.sum_const, Finset.card_univ,
    ZMod.card, nsmul_eq_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (prime_ne_zero p)) (ENNReal.natCast_ne_top p),
    one_mul]

private lemma prob_collision_first_coord_eq_le_shared (g p : ℕ) [Fact (Nat.Prime p)]
    {a b b' : Fin g} (hab : a ≠ b) (hab' : a ≠ b') (hbb' : b ≠ b') :
    affineFamilyMeasure g p
      {ω | (collisionPoint ω a b).isSome ∧ (collisionPoint ω a b').isSome ∧
        firstCoord ω a b = firstCoord ω a b'} ≤ (p : ℝ≥0∞)⁻¹ := by
  let P := affineFamilyMeasure g p
  let A_c : ZMod p × ZMod p → Set (AffineFamily g p) :=
    fun c ↦ {ω | (ω a).1 ≠ (ω b).1 ∧ (ω a).1 ≠ (ω b').1 ∧ ω a = c}
  let B : Set (AffineFamily g p) := {ω | firstCoord ω a b = firstCoord ω a b'}
  have hdecomp : {ω : AffineFamily g p | (collisionPoint ω a b).isSome ∧
      (collisionPoint ω a b').isSome ∧ firstCoord ω a b = firstCoord ω a b'} =
      ⋃ c : ZMod p × ZMod p, (A_c c ∩ B) := by
    ext ω; simp only [collisionPoint_isSome_iff, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_ofPred_eq, A_c, B]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨ω a, ⟨h1, h2, rfl⟩, h3⟩, fun ⟨c, ⟨h1, h2, _⟩, h3⟩ ↦ ⟨h1, h2, h3⟩⟩
  have hdisj_c : Pairwise fun c₁ c₂ : ZMod p × ZMod p ↦
      Disjoint (A_c c₁ ∩ B) (A_c c₂ ∩ B) := fun c₁ c₂ hc ↦ by
    dsimp only; rw [Set.disjoint_left]; intro ω h1 h2; exact hc (h1.1.2.2.symm.trans h2.1.2.2)
  rw [hdecomp, measure_iUnion hdisj_c (fun _ ↦ (Set.toFinite _).measurableSet)]
  have hterm : ∀ c : ZMod p × ZMod p, P (A_c c ∩ B) = P (A_c c) * (p : ℝ≥0∞)⁻¹ := fun c ↦ by
    have hpack := first_coord_shared_aux g p hab hab' hbb' c
    have hcond_val : P[| A_c c] B = (p : ℝ≥0∞)⁻¹ := prob_eq_of_indepFun_uniform
      (measurable_of_finite _) (measurable_of_finite _) hpack.1 hpack.2.1 hpack.2.2
    rw [measure_inter_eq_mul_cond P (A_c c) B (Set.toFinite _).measurableSet, hcond_val]
  rw [tsum_fintype, Finset.sum_congr rfl (fun c _ ↦ hterm c), ← Finset.sum_mul]
  have hdisj_A : Pairwise fun c₁ c₂ : ZMod p × ZMod p ↦ Disjoint (A_c c₁) (A_c c₂) :=
    fun c₁ c₂ hc ↦ by
      dsimp only; rw [Set.disjoint_left]; intro ω h1 h2; exact hc (h1.2.2.symm.trans h2.2.2)
  have hsum_le : ∑ c : ZMod p × ZMod p, P (A_c c) ≤ 1 := by
    rw [← measure_biUnion_finset (fun c₁ _ c₂ _ hc ↦ hdisj_A hc)
      (fun _ _ ↦ (Set.toFinite _).measurableSet)]
    exact prob_le_one
  calc (∑ c : ZMod p × ZMod p, P (A_c c)) * (p : ℝ≥0∞)⁻¹ ≤ 1 * (p : ℝ≥0∞)⁻¹ := by gcongr
    _ = (p : ℝ≥0∞)⁻¹ := one_mul _

private lemma collision_first_coord_event_symm_left (g p : ℕ) [Fact (Nat.Prime p)]
    (u v u' v' : Fin g) :
    {ω : AffineFamily g p | (collisionPoint ω u v).isSome ∧ (collisionPoint ω u' v').isSome ∧
      firstCoord ω u v = firstCoord ω u' v'} =
    {ω | (collisionPoint ω v u).isSome ∧ (collisionPoint ω u' v').isSome ∧
      firstCoord ω v u = firstCoord ω u' v'} := by
  ext ω; simp only [Set.mem_ofPred_eq, collisionPoint_symm ω u v, firstCoord_symm ω u v]

private lemma collision_first_coord_event_symm_right (g p : ℕ) [Fact (Nat.Prime p)]
    (u v u' v' : Fin g) :
    {ω : AffineFamily g p | (collisionPoint ω u v).isSome ∧ (collisionPoint ω u' v').isSome ∧
      firstCoord ω u v = firstCoord ω u' v'} =
    {ω | (collisionPoint ω u v).isSome ∧ (collisionPoint ω v' u').isSome ∧
      firstCoord ω u v = firstCoord ω v' u'} := by
  ext ω; simp only [Set.mem_ofPred_eq, collisionPoint_symm ω u' v', firstCoord_symm ω u' v']

/-- **Collision abscissa coincidence bound (ordered pairs)**: for distinct unordered pairs
$\{u, v\} \ne \{u', v'\}$, the probability that both collisions occur and share the same first
coordinate is at most $1 / p$. -/
theorem prob_collision_first_coord_eq_le_of_ne (g p : ℕ) [Fact (Nat.Prime p)]
    {u v u' v' : Fin g} (huv : u ≠ v) (huv' : u' ≠ v')
    (hne : ({u, v} : Finset (Fin g)) ≠ {u', v'}) :
    (affineFamilyMeasure g p).real
      {ω | (collisionPoint ω u v).isSome ∧ (collisionPoint ω u' v').isSome ∧
        firstCoord ω u v = firstCoord ω u' v'} ≤ 1 / (p : ℝ) := by
  let P := affineFamilyMeasure g p
  let E : Set (AffineFamily g p) :=
    {ω | (collisionPoint ω u v).isSome ∧ (collisionPoint ω u' v').isSome ∧
      firstCoord ω u v = firstCoord ω u' v'}
  have hE_ennreal : P E ≤ (p : ℝ≥0∞)⁻¹ := by
    by_cases hdisj : Disjoint ({u, v} : Finset (Fin g)) {u', v'}
    · let A : Set (AffineFamily g p) := {ω | (ω u).1 ≠ (ω v).1 ∧ (ω u').1 ≠ (ω v').1}
      have hE_eq : E = A ∩ {ω | firstCoord ω u v = firstCoord ω u' v'} := by
        ext ω; simp [E, A, collisionPoint_isSome_iff, and_assoc]
      have hpack := first_coord_disjoint_aux g p huv huv' hdisj
      have hcond_val : P[| A] {ω | firstCoord ω u v = firstCoord ω u' v'} = (p : ℝ≥0∞)⁻¹ :=
        prob_eq_of_indepFun_uniform (measurable_of_finite _) (measurable_of_finite _)
          hpack.1 hpack.2.1 hpack.2.2
      rw [hE_eq, measure_inter_eq_mul_cond P A _ (Set.toFinite A).measurableSet, hcond_val]
      calc P A * (p : ℝ≥0∞)⁻¹ ≤ 1 * (p : ℝ≥0∞)⁻¹ := by gcongr; exact prob_le_one
        _ = (p : ℝ≥0∞)⁻¹ := one_mul _
    · rw [Finset.not_disjoint_iff] at hdisj
      rcases hdisj with ⟨w, hw1, hw2⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw1 hw2
      rcases hw1 with rfl | rfl <;> rcases hw2 with rfl | rfl
      · exact prob_collision_first_coord_eq_le_shared g p huv huv' (fun h ↦ hne (by subst h; rfl))
      · rw [show E = _ from collision_first_coord_event_symm_right g p w v u' w]
        exact prob_collision_first_coord_eq_le_shared g p huv huv'.symm
          (fun h ↦ hne (by subst h; rw [Finset.pair_comm]))
      · rw [show E = _ from collision_first_coord_event_symm_left g p u w w v']
        exact prob_collision_first_coord_eq_le_shared g p huv.symm huv'
          (fun h ↦ hne (by subst h; rw [Finset.pair_comm]))
      · rw [show E = _ from (collision_first_coord_event_symm_left g p u w u' w).trans
          (collision_first_coord_event_symm_right g p w u u' w)]
        exact prob_collision_first_coord_eq_le_shared g p huv.symm huv'.symm
          (fun h ↦ hne (by subst h; rfl))
  rw [Measure.real_def]
  have hp_inv_real : ((p : ℝ≥0∞)⁻¹).toReal = 1 / (p : ℝ) := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]
  rw [← hp_inv_real]
  exact ENNReal.toReal_mono
    (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (prime_ne_zero p))) hE_ennreal

/-- **Collision abscissa coincidence bound (unordered pairs)**: for distinct non-diagonal
unordered pairs $e \ne f$ in $\binom{[g]}{2}$, the probability that both collisions occur and
share the same first coordinate is at most $1 / p$. -/
theorem prob_collision_first_coord_eq_le (g p : ℕ) [Fact (Nat.Prime p)]
    {e f : Sym2 (Fin g)} (hef : e ≠ f) (he : ¬ e.IsDiag) (hf : ¬ f.IsDiag) :
    (affineFamilyMeasure g p).real
      {ω | (collisionPointSym2 ω e).isSome ∧ (collisionPointSym2 ω f).isSome ∧
        (collisionPointSym2 ω e).map Prod.fst =
          (collisionPointSym2 ω f).map Prod.fst} ≤ 1 / (p : ℝ) := by
  induction e using Sym2.ind with
  | _ u v =>
    induction f using Sym2.ind with
    | _ u' v' =>
      rw [Sym2.mk_isDiag_iff] at he hf
      have hne : ({u, v} : Finset (Fin g)) ≠ {u', v'} := fun h ↦ by
        have hu' : u' ∈ ({u, v} : Finset (Fin g)) := h ▸ Finset.mem_insert_self u' {v'}
        have hv' : v' ∈ ({u, v} : Finset (Fin g)) :=
          h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v')
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu' hv'
        rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
        · exact hf rfl
        · exact hef rfl
        · exact hef Sym2.eq_swap
        · exact hf rfl
      have hset : {ω : AffineFamily g p | (collisionPointSym2 ω s(u, v)).isSome ∧
          (collisionPointSym2 ω s(u', v')).isSome ∧
          (collisionPointSym2 ω s(u, v)).map Prod.fst =
            (collisionPointSym2 ω s(u', v')).map Prod.fst} =
          {ω : AffineFamily g p | (collisionPoint ω u v).isSome ∧
            (collisionPoint ω u' v').isSome ∧ firstCoord ω u v = firstCoord ω u' v'} := by
        ext ω; simp only [collisionPointSym2_mk, Set.mem_ofPred_eq, and_congr_right_iff]
        intro h1 h2; rw [Option.isSome_iff_exists] at h1 h2
        rcases h1 with ⟨⟨r₁, s₁⟩, h1⟩; rcases h2 with ⟨⟨r₂, s₂⟩, h2⟩; simp [firstCoord, h1, h2]
      rw [hset]; exact prob_collision_first_coord_eq_le_of_ne g p he hf hne

end Papers.arxiv_2609_33704

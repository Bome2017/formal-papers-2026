module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroshi Hirai, "Horospherically convex
   optimization for fractional subspace packing and its applications", arXiv:2608.13972,
   https://arxiv.org/abs/2608.13972. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13972.Hadamard
public import Papers.arxiv_2608_13972.LinearAlgebra
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid

/-!
# Euclidean Building `B(K^n)` as a Hadamard Space

Formalizes the Hadamard space structure on the Euclidean building `B(K^n)` from Section 2.4 of
Hiroshi Hirai, *Horospherically convex optimization for fractional subspace packing and its
applications* (`arXiv:2608.13972`, `main.tex:514-563`) unconditionally under standard Lean axioms:

* Quotient construction `EuclideanBuilding K n` of pairs `(p, X)` with `p ∈ ℝⁿ_↓` and complete
  flag `X`, modulo `(p, X) ~ (q, Y) ↔ p = q ∧ ∀ i, p_i > p_{i+1} → X_i = Y_i`.
* Exact closed-form metric `d(x, y)² = ‖p‖² + ‖q‖² - 2 ⟨x, y⟩_B` via the subspace pairing
  `⟨x, y⟩_B = ∑_{i,j} (p_i - p_{i+1})(q_j - q_{j+1}) dim (X_i ∩ Y_j)`.
* Matroid-basis formula for the subspace pairing on any apartment `A(b) ≃ ℝⁿ`, yielding concavity,
  coordinate monotonicity, the CAT(0) CN inequality, triangle inequality (`MetricSpace`), and
  completeness (`Cslib.CompleteCAT0Space (EuclideanBuilding K n)`).

Busemann functions, their subgradients (Lemmas 2.5–2.6), and the closed convex box `[0, c K^n]`
(Lemma 2.7) are formalized in `Papers.arxiv_2608_13972.BuildingBusemann`.

## Main definitions

* `Papers.arxiv_2608_13972.BuildingRep`, `EuclideanBuilding`: points of `B(K^n)`.
* `Papers.arxiv_2608_13972.subspacePairing`: exact pairing `⟨S, x⟩_B`.
* `Papers.arxiv_2608_13972.apartmentMap`: isometric apartment embedding `ℝⁿ ↪ B(K^n)`.

## Main results

* `Papers.arxiv_2608_13972.EuclideanBuilding.isometry_apartmentMap`: apartment isometry.
* `Papers.arxiv_2608_13972.EuclideanBuilding.subspacePairing_apartmentMap_mono`: monotonicity.
* `Papers.arxiv_2608_13972.EuclideanBuilding.instCompleteCAT0SpaceEuclideanBuilding`:
  `B(K^n)` is a Hadamard space (`Cslib.CompleteCAT0Space`).
-/

public section

namespace Papers.arxiv_2608_13972

open Submodule Finset Filter Topology
open scoped InnerProductSpace

/-! ### Summation by parts and descending sorting -/

/-- Forward difference `p_i - p_{i+1}` with convention `p_{n+1} = 0` (`main.tex:538-540`). -/
def vecDelta {n : ℕ} (p : Fin n → ℝ) (i : Fin n) : ℝ :=
  if h : i.val + 1 < n then p i - p ⟨i.val + 1, h⟩ else p i

theorem vecDelta_nonneg_of_antitone {n : ℕ} {p : Fin n → ℝ} (hp : Antitone p)
    {i : Fin n} (h : i.val + 1 < n) : 0 ≤ vecDelta p i := by
  simp only [vecDelta, h, ↓reduceDIte]
  exact sub_nonneg.mpr (hp (Fin.le_def.mpr (Nat.le_succ i.val)))

/-- Tail sum of `vecDelta`: `∑_{j ≥ i} vecDelta p j = p i`. -/
theorem sum_vecDelta_ge {n : ℕ} (p : Fin n → ℝ) (i : Fin n) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin n => i ≤ j), vecDelta p j = p i := by
  -- Backward induction on `n - 1 - i.val`.
  suffices ∀ (k : ℕ) (i : Fin n), n - 1 - i.val = k →
      ∑ j ∈ Finset.univ.filter (fun j : Fin n => i ≤ j), vecDelta p j = p i from
    this (n - 1 - i.val) i rfl
  intro k
  induction k with
  | zero =>
    intro i hi
    have hnot : ¬ (i.val + 1 < n) := by omega
    have hfilt : Finset.univ.filter (fun j : Fin n => i ≤ j) = {i} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hle => Fin.ext (by omega), fun heq => heq ▸ le_rfl⟩
    rw [hfilt, Finset.sum_singleton]
    simp only [vecDelta, hnot, ↓reduceDIte]
  | succ k ih =>
    intro i hi
    have hlt : i.val + 1 < n := by omega
    let i' : Fin n := ⟨i.val + 1, hlt⟩
    have hsplit : Finset.univ.filter (fun j : Fin n => i ≤ j) =
        insert i (Finset.univ.filter (fun j : Fin n => i' ≤ j)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.le_def, Fin.ext_iff, i']
      omega
    have hnotMem : i ∉ Finset.univ.filter (fun j : Fin n => i' ≤ j) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, i']
      omega
    rw [hsplit, Finset.sum_insert hnotMem, ih i' (by simp [i']; omega)]
    simp only [vecDelta, hlt, ↓reduceDIte]
    ring

/-- Summation by parts (`eqn:expression` / `main.tex:764`):
for any `g : Fin (n + 1) → ℝ` with `g 0 = 0`,
`∑ i, vecDelta p i * g i.succ = ∑ i, p i * (g i.succ - g i.castSucc)`. -/
theorem sum_vecDelta_mul {n : ℕ} (p : Fin n → ℝ) {g : Fin (n + 1) → ℝ} (hg0 : g 0 = 0) :
    ∑ i : Fin n, vecDelta p i * g i.succ =
      ∑ i : Fin n, p i * (g i.succ - g i.castSucc) := by
  have htele : ∀ (m : ℕ) (hm : m < n),
      g ⟨m + 1, Nat.succ_lt_succ hm⟩ =
        ∑ r ∈ Finset.univ.filter (fun r : Fin n => r.val ≤ m), (g r.succ - g r.castSucc) := by
    intro m
    induction m with
    | zero =>
      intro hm
      have hfilt : Finset.univ.filter (fun r : Fin n => r.val ≤ 0) = {⟨0, hm⟩} := by
        ext r; simp [Fin.ext_iff]
      rw [hfilt, Finset.sum_singleton]
      have h0 : (⟨0, hm⟩ : Fin n).castSucc = 0 := Fin.ext rfl
      rw [h0, hg0, sub_zero]
      rfl
    | succ m ih =>
      intro hm
      let i' : Fin n := ⟨m + 1, hm⟩
      have hsplit : Finset.univ.filter (fun r : Fin n => r.val ≤ m + 1) =
          insert i' (Finset.univ.filter (fun r : Fin n => r.val ≤ m)) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, i']
        omega
      have hnotMem : i' ∉ Finset.univ.filter (fun r : Fin n => r.val ≤ m) := by simp [i']
      rw [hsplit, Finset.sum_insert hnotMem, ← ih (Nat.lt_of_succ_lt hm)]
      have hcs : i'.castSucc = ⟨m + 1, Nat.succ_lt_succ (Nat.lt_of_succ_lt hm)⟩ := Fin.ext rfl
      have hsc : i'.succ = ⟨m + 2, Nat.succ_lt_succ hm⟩ := Fin.ext rfl
      rw [hcs, hsc]
      ring
  calc ∑ i : Fin n, vecDelta p i * g i.succ
      = ∑ i : Fin n, vecDelta p i *
          ∑ r ∈ Finset.univ.filter (fun r : Fin n => r ≤ i), (g r.succ - g r.castSucc) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        have h := htele i.val i.isLt
        rw [show i.succ = ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ from Fin.ext rfl, h]
        rfl
    _ = ∑ i : Fin n, ∑ r : Fin n,
          if r ≤ i then vecDelta p i * (g r.succ - g r.castSucc) else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.sum_filter]
    _ = ∑ r : Fin n, ∑ i : Fin n,
          if r ≤ i then vecDelta p i * (g r.succ - g r.castSucc) else 0 := Finset.sum_comm
    _ = ∑ r : Fin n,
          (∑ i ∈ Finset.univ.filter (fun i : Fin n => r ≤ i), vecDelta p i) *
            (g r.succ - g r.castSucc) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_mul, Finset.sum_filter]
    _ = ∑ r : Fin n, p r * (g r.succ - g r.castSucc) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [sum_vecDelta_ge p r]

/-- A permutation sorting a vector `a : Fin n → ℝ` into nonincreasing order. -/
noncomputable def sortDescPerm {n : ℕ} (a : Fin n → ℝ) : Equiv.Perm (Fin n) :=
  Tuple.sort (fun i : Fin n => OrderDual.toDual (a i))

theorem antitone_comp_sortDescPerm {n : ℕ} (a : Fin n → ℝ) :
    Antitone (a ∘ sortDescPerm a) := by
  intro i j hij
  exact Tuple.monotone_sort (fun r : Fin n => OrderDual.toDual (a r)) hij

/-! ### Representatives, equivalence relation, and quotient `EuclideanBuilding K n` -/

/-- A representative `(p, X)` of a point in the Euclidean building `B(K^n)` (`main.tex:518-522`),
consisting of a nonincreasing vector `p ∈ ℝⁿ_↓` and a complete flag `X` of `Kⁿ`. -/
@[ext]
structure BuildingRep (K : Type*) [Field K] (n : ℕ) where
  /-- Nonincreasing coordinate vector `p₁ ≥ p₂ ≥ ⋯ ≥ pₙ`. -/
  vec : Fin n → ℝ
  /-- Antitonicity `p_i ≥ p_j` for `i ≤ j`. -/
  antitone : Antitone vec
  /-- Complete flag `X` of `Kⁿ`. -/
  flag : CompleteFlag K n

/-- Equivalence relation `(p, X) ~ (q, Y) ↔ p = q ∧ ∀ i, p_i > p_{i+1} → X_i = Y_i`
(`main.tex:520-521`). -/
@[expose]
def BuildingRel {K : Type*} [Field K] {n : ℕ} (x y : BuildingRep K n) : Prop :=
  x.vec = y.vec ∧
    ∀ (i : Fin n) (h : i.val + 1 < n),
      x.vec ⟨i.val + 1, h⟩ < x.vec i → x.flag.subspace i.succ = y.flag.subspace i.succ

/-- `Setoid` instance on `BuildingRep K n`. -/
def buildingSetoid (K : Type*) [Field K] (n : ℕ) : Setoid (BuildingRep K n) where
  r := BuildingRel
  iseqv :=
    ⟨fun _ => ⟨rfl, fun _ _ _ => rfl⟩,
     fun ⟨hv, hf⟩ => ⟨hv.symm, fun i h hlt => (hf i h (hv ▸ hlt)).symm⟩,
     fun ⟨hv1, hf1⟩ ⟨hv2, hf2⟩ => ⟨hv1.trans hv2, fun i h hlt =>
       (hf1 i h hlt).trans (hf2 i h (hv1 ▸ hlt))⟩⟩

/-- The Euclidean building `B(K^n)` of complete flags of `Kⁿ` (`main.tex:518-522`). -/
def EuclideanBuilding (K : Type*) [Field K] (n : ℕ) : Type _ :=
  Quotient (buildingSetoid K n)

namespace EuclideanBuilding

section Core

variable {K : Type*} [Field K] {n : ℕ}

/-- Canonical projection from representatives `(p, X)` to `B(K^n)`. -/
def mk (r : BuildingRep K n) : EuclideanBuilding K n :=
  Quotient.mk (buildingSetoid K n) r

/-- Induction principle on `EuclideanBuilding K n` from representatives. -/
theorem ind {motive : EuclideanBuilding K n → Prop} (h : ∀ r : BuildingRep K n, motive (mk r)) :
    ∀ x : EuclideanBuilding K n, motive x :=
  Quotient.ind h

/-- Two-variable induction principle on `EuclideanBuilding K n` from representatives. -/
theorem ind₂ {motive : EuclideanBuilding K n → EuclideanBuilding K n → Prop}
    (h : ∀ r₁ r₂ : BuildingRep K n, motive (mk r₁) (mk r₂)) :
    ∀ x y : EuclideanBuilding K n, motive x y :=
  Quotient.ind₂ h

/-- Quotient soundness on `EuclideanBuilding K n`. -/
theorem mk_eq_mk_of_rel {r₁ r₂ : BuildingRep K n} (h : BuildingRel r₁ r₂) : mk r₁ = mk r₂ :=
  Quotient.sound h

/-- Lift a relation-invariant function on representatives to `EuclideanBuilding K n`. -/
def lift {α : Sort*} (f : BuildingRep K n → α)
    (h : ∀ r₁ r₂ : BuildingRep K n, BuildingRel r₁ r₂ → f r₁ = f r₂)
    (x : EuclideanBuilding K n) : α := Quotient.liftOn x f h

@[simp] theorem lift_mk {α : Sort*} (f : BuildingRep K n → α)
    (h : ∀ r₁ r₂ : BuildingRep K n, BuildingRel r₁ r₂ → f r₁ = f r₂) (r : BuildingRep K n) :
    lift f h (mk r) = f r := by rfl

/-- Convenience constructor from `(p, hp, X)`. -/
def ofPair (p : Fin n → ℝ) (hp : Antitone p) (X : CompleteFlag K n) : EuclideanBuilding K n :=
  mk ⟨p, hp, X⟩

theorem ofPair_eq (p : Fin n → ℝ) (hp : Antitone p) (X : CompleteFlag K n) :
    ofPair p hp X = mk ⟨p, hp, X⟩ := by rfl

/-- The well-defined nonincreasing vector `p ∈ ℝⁿ_↓` of a building point. -/
def vec (x : EuclideanBuilding K n) : Fin n → ℝ :=
  Quotient.liftOn x BuildingRep.vec fun _ _ h => h.1

@[simp] theorem vec_mk (r : BuildingRep K n) : (mk r).vec = r.vec := by rfl
@[simp] theorem vec_ofPair (p : Fin n → ℝ) (hp : Antitone p) (X : CompleteFlag K n) :
    (ofPair p hp X).vec = p := by rfl
theorem vec_antitone (x : EuclideanBuilding K n) : Antitone x.vec :=
  EuclideanBuilding.ind (motive := fun z => Antitone z.vec) (fun r => r.antitone) x
end Core

/-- The origin `0 = (0, X_std) ∈ B(K^n)`. -/
noncomputable def zero (K : Type*) [Field K] (n : ℕ) : EuclideanBuilding K n :=
  ofPair 0 (fun _ _ _ => le_rfl) (CompleteFlag.standard K n)

section MetricAndApartments
variable {K : Type*} [Field K] {n : ℕ}

theorem zero_eq : zero K n = ofPair 0 (fun _ _ _ => le_rfl) (CompleteFlag.standard K n) := by rfl

@[simp] theorem vec_zero (i : Fin n) : (zero K n).vec i = 0 := by rfl

noncomputable instance : Inhabited (EuclideanBuilding K n) := ⟨zero K n⟩

/-- Subspace pairing on a representative:
`⟨S, (p, X)⟩_B = ∑_i (p_i - p_{i+1}) dim(S ∩ X_i) = ∑_i p_i (dim(S ∩ X_i) - dim(S ∩ X_{i-1}))`. -/
noncomputable def repSubspacePairing (S : Submodule K (Fin n → K)) (r : BuildingRep K n) : ℝ :=
  ∑ i : Fin n, vecDelta r.vec i *
    (Module.finrank K (S ⊓ r.flag.subspace i.succ : Submodule K (Fin n → K)) : ℝ)

theorem repSubspacePairing_eq_sum_diff (S : Submodule K (Fin n → K)) (r : BuildingRep K n) :
    repSubspacePairing S r =
      ∑ i : Fin n, r.vec i *
        ((Module.finrank K (S ⊓ r.flag.subspace i.succ : Submodule K (Fin n → K)) : ℝ) -
         (Module.finrank K (S ⊓ r.flag.subspace i.castSucc : Submodule K (Fin n → K)) : ℝ)) := by
  unfold repSubspacePairing
  exact sum_vecDelta_mul r.vec (g := fun k =>
    (Module.finrank K (S ⊓ r.flag.subspace k : Submodule K (Fin n → K)) : ℝ))
    (by simp)

private theorem repSubspacePairing_congr (S : Submodule K (Fin n → K))
    {x y : BuildingRep K n} (h : BuildingRel x y) :
    repSubspacePairing S x = repSubspacePairing S y := by
  unfold repSubspacePairing
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h.1]
  by_cases hlt : i.val + 1 < n
  · simp only [vecDelta, hlt, ↓reduceDIte]
    have hle : y.vec ⟨i.val + 1, hlt⟩ ≤ y.vec i := y.antitone (Fin.le_def.mpr (Nat.le_succ i.val))
    rcases eq_or_lt_of_le hle with heq | hstrict
    · rw [heq, sub_self, zero_mul, zero_mul]
    · rw [h.2 i hlt (h.1 ▸ hstrict)]
  · have hlast : i.succ = Fin.last n := Fin.ext (by simp; omega)
    rw [hlast, x.flag.subspace_last, y.flag.subspace_last]

/-- Well-defined subspace pairing `⟨S, x⟩_B` on `EuclideanBuilding K n` (equals `-b_S(x)`). -/
noncomputable def subspacePairing (S : Submodule K (Fin n → K)) (x : EuclideanBuilding K n) : ℝ :=
  Quotient.liftOn x (repSubspacePairing S) fun _ _ h => repSubspacePairing_congr S h

@[simp] theorem subspacePairing_mk (S : Submodule K (Fin n → K)) (r : BuildingRep K n) :
    subspacePairing S (mk r) = repSubspacePairing S r := by rfl

theorem subspacePairing_top (x : EuclideanBuilding K n) :
    subspacePairing ⊤ x = ∑ i : Fin n, x.vec i := by
  induction x using EuclideanBuilding.ind with
  | h r =>
    rw [subspacePairing_mk, repSubspacePairing_eq_sum_diff]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [top_inf_eq, top_inf_eq, r.flag.finrank_eq i.succ, r.flag.finrank_eq i.castSucc, vec_mk]
    simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    ring

theorem subspacePairing_bot (x : EuclideanBuilding K n) :
    subspacePairing ⊥ x = 0 := by
  induction x using EuclideanBuilding.ind with
  | h r =>
    rw [subspacePairing_mk, repSubspacePairing]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [bot_inf_eq, finrank_bot, Nat.cast_zero, mul_zero]

/-- Bilinear building pairing on representatives:
`⟨(p, X), (q, Y)⟩_B = ∑_{i, j} (p_i - p_{i+1})(q_j - q_{j+1}) dim(X_i ∩ Y_j)`. -/
noncomputable def repInner (x y : BuildingRep K n) : ℝ :=
  ∑ i : Fin n, vecDelta x.vec i * repSubspacePairing (x.flag.subspace i.succ) y

private theorem repInner_comm (x y : BuildingRep K n) : repInner x y = repInner y x := by
  unfold repInner repSubspacePairing
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [inf_comm]
  ring

private theorem repInner_congr_right (x : BuildingRep K n) {y y' : BuildingRep K n}
    (hy : BuildingRel y y') : repInner x y = repInner x y' := by
  unfold repInner
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [repSubspacePairing_congr _ hy]

private theorem repInner_congr {x x' y y' : BuildingRep K n}
    (hx : BuildingRel x x') (hy : BuildingRel y y') : repInner x y = repInner x' y' := by
  calc repInner x y = repInner x y' := repInner_congr_right x hy
    _ = repInner y' x := repInner_comm x y'
    _ = repInner y' x' := repInner_congr_right y' hx
    _ = repInner x' y' := repInner_comm y' x'

/-- Exact evaluation of `repInner` in a common apartment `(b, σ)`:
`repInner x y = ∑ r, x.vec r * y.vec (σ r)`. -/
private theorem repInner_eq_sum_perm {x y : BuildingRep K n}
    {b : Module.Basis (Fin n) K (Fin n → K)} {σ : Equiv.Perm (Fin n)}
    (hX : CompleteFlag.ofBasis b = x.flag)
    (hY : ∀ j : Fin (n + 1),
      y.flag.subspace j = Submodule.span K (b '' {r : Fin n | (σ r).castSucc < j})) :
    repInner x y = ∑ r : Fin n, x.vec r * y.vec (σ r) := by
  -- First compute `dim (X_{i+1} ∩ Y_{j+1}) = #{r | r ≤ i ∧ σ r ≤ j}`.
  have hdim_inter : ∀ i j : Fin n,
      Module.finrank K (x.flag.subspace i.succ ⊓ y.flag.subspace j.succ : Submodule K (Fin n → K)) =
        (Finset.univ.filter fun r : Fin n => r ≤ i ∧ σ r ≤ j).card := by
    intro i j
    have hXi : x.flag.subspace i.succ = Submodule.span K (b '' {r : Fin n | r ≤ i}) := by
      rw [← hX, CompleteFlag.ofBasis_subspace, Module.Basis.flag]
      congr 2; ext r
      simp only [Set.mem_ofPred_eq, Fin.lt_def, Fin.val_castSucc, Fin.val_succ, Fin.le_def]
      omega
    have hYj : y.flag.subspace j.succ = Submodule.span K (b '' {r : Fin n | σ r ≤ j}) := by
      rw [hY j.succ]
      congr 2; ext r
      simp only [Set.mem_ofPred_eq, Fin.lt_def, Fin.val_castSucc, Fin.val_succ, Fin.le_def]
      omega
    have hinter : x.flag.subspace i.succ ⊓ y.flag.subspace j.succ =
        Submodule.span K (b '' {r : Fin n | r ≤ i ∧ σ r ≤ j}) := by
      rw [hXi, hYj]
      apply le_antisymm
      · intro v ⟨hv1, hv2⟩
        have hv1' : ∀ r : Fin n, ¬ (r ≤ i) → b.repr v r = 0 := by
          intro r hr
          have hmem : v ∈ b.flag i.succ := by
            rw [← CompleteFlag.ofBasis_subspace, hX, hXi]; exact hv1
          exact (Module.Basis.mem_flag_iff_repr_eq_zero b).mp hmem r
            (by simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ] at hr ⊢; omega)
        have hv2' : ∀ r : Fin n, ¬ (σ r ≤ j) → b.repr v r = 0 := by
          intro r hr
          rw [SetLike.mem_coe, Finsupp.mem_span_image_iff_linearCombination] at hv2
          obtain ⟨l, hl, hlv⟩ := hv2
          have hrepr : b.repr v r = l r := by
            rw [← hlv, b.repr_linearCombination]
          rw [hrepr]
          by_contra hne
          exact hr (hl (Finsupp.mem_support_iff.mpr hne))
        have hdecomp : v = ∑ r ∈ Finset.univ.filter (fun r : Fin n => r ≤ i ∧ σ r ≤ j),
            b.repr v r • b r := by
          conv_lhs => rw [← b.sum_repr v]
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or] at hr
          rcases hr with hr1 | hr2
          · simp [hv1' r hr1]
          · simp [hv2' r hr2]
        rw [hdecomp]
        exact Submodule.sum_mem _ fun r hr =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, (Finset.mem_filter.mp hr).2, rfl⟩)
      · exact le_inf
          (Submodule.span_mono (Set.image_mono fun r hr => hr.1))
          (Submodule.span_mono (Set.image_mono fun r hr => hr.2))
    rw [hinter]
    have hli : LinearIndependent K (fun r : {r : Fin n // r ≤ i ∧ σ r ≤ j} => b r.1) :=
      b.linearIndependent.comp Subtype.val Subtype.val_injective
    have hrange : Set.range (fun r : {r : Fin n // r ≤ i ∧ σ r ≤ j} => b r.1) =
        b '' {r : Fin n | r ≤ i ∧ σ r ≤ j} := by ext v; simp
    rw [← hrange, finrank_span_eq_card hli, Fintype.card_subtype]
  unfold repInner repSubspacePairing
  simp_rw [hdim_inter, Finset.mul_sum]
  calc ∑ i : Fin n, ∑ j : Fin n,
        vecDelta x.vec i * (vecDelta y.vec j *
          ((Finset.univ.filter fun r : Fin n => r ≤ i ∧ σ r ≤ j).card : ℝ))
      = ∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin n,
          if r ≤ i ∧ σ r ≤ j then vecDelta x.vec i * vecDelta y.vec j else 0 := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        ring
    _ = ∑ r : Fin n, ∑ i : Fin n, ∑ j : Fin n,
          if r ≤ i ∧ σ r ≤ j then vecDelta x.vec i * vecDelta y.vec j else 0 := by
        conv_lhs =>
          arg 2; ext i; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
    _ = ∑ r : Fin n,
          (∑ i ∈ Finset.univ.filter (fun i : Fin n => r ≤ i), vecDelta x.vec i) *
          (∑ j ∈ Finset.univ.filter (fun j : Fin n => σ r ≤ j), vecDelta y.vec j) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_filter, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : r ≤ i
        · simp only [hi, true_and, ↓reduceIte, Finset.mul_sum, Finset.sum_filter, mul_ite, mul_zero]
        · simp only [hi, false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero]
    _ = ∑ r : Fin n, x.vec r * y.vec (σ r) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [sum_vecDelta_ge x.vec r, sum_vecDelta_ge y.vec (σ r)]

/-- Squared distance on representatives: `‖p‖² + ‖q‖² - 2 ⟨(p, X), (q, Y)⟩_B`. -/
noncomputable def repDistSq (x y : BuildingRep K n) : ℝ :=
  (∑ i : Fin n, x.vec i ^ 2) + (∑ i : Fin n, y.vec i ^ 2) - 2 * repInner x y

private theorem repDistSq_eq_sum_sq_perm {x y : BuildingRep K n}
    {b : Module.Basis (Fin n) K (Fin n → K)} {σ : Equiv.Perm (Fin n)}
    (hX : CompleteFlag.ofBasis b = x.flag)
    (hY : ∀ j : Fin (n + 1),
      y.flag.subspace j = Submodule.span K (b '' {r : Fin n | (σ r).castSucc < j})) :
    repDistSq x y = ∑ r : Fin n, (x.vec r - y.vec (σ r)) ^ 2 := by
  unfold repDistSq
  rw [repInner_eq_sum_perm hX hY]
  have hy_perm : ∑ r : Fin n, y.vec (σ r) ^ 2 = ∑ i : Fin n, y.vec i ^ 2 :=
    Equiv.sum_comp σ (fun i => y.vec i ^ 2)
  rw [← hy_perm, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => by ring

private theorem repDistSq_nonneg (x y : BuildingRep K n) : 0 ≤ repDistSq x y := by
  obtain ⟨b, σ, hX, hY⟩ := exists_common_apartment_basis_perm x.flag y.flag
  rw [repDistSq_eq_sum_sq_perm hX hY]
  exact Finset.sum_nonneg fun r _ => sq_nonneg _

private theorem repDistSq_eq_zero_iff (x y : BuildingRep K n) :
    repDistSq x y = 0 ↔ BuildingRel x y := by
  constructor
  · intro h0
    obtain ⟨b, σ, hX, hY⟩ := exists_common_apartment_basis_perm x.flag y.flag
    rw [repDistSq_eq_sum_sq_perm hX hY] at h0
    have hcoord : ∀ r : Fin n, x.vec r = y.vec (σ r) := fun r => by
      have hsq := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).mp h0 r
        (Finset.mem_univ r)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    -- Two antitone vectors that are permutations of each other are equal!
    have hvec : x.vec = y.vec := by
      -- For every `t : ℝ`, `#{r | x.vec r ≥ t} = #{r | y.vec (σ r) ≥ t} = #{j | y.vec j ≥ t}`.
      funext i
      by_contra hne
      have hcard_ge : ∀ t : ℝ, (Finset.univ.filter fun r : Fin n => t ≤ x.vec r).card =
          (Finset.univ.filter fun j : Fin n => t ≤ y.vec j).card := by
        intro t
        refine Finset.card_bij (fun r _ => σ r) ?_ (fun _ _ _ _ h => σ.injective h) ?_
        · intro r hr
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
          rwa [← hcoord r]
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          refine ⟨σ.symm j, ?_, by simp⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcoord, Equiv.apply_symm_apply]
          exact hj
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · -- `x.vec i < y.vec i`: count indices with `y.vec i ≤ ·`.
        have h1 : (Finset.univ.filter fun r : Fin n => y.vec i ≤ x.vec r).card ≤ i.val := by
          have hsub : Finset.univ.filter (fun r : Fin n => y.vec i ≤ x.vec r) ⊆
              Finset.univ.filter (fun r : Fin n => r.val < i.val) := by
            intro r hr
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
            by_contra hge
            have hle : x.vec r ≤ x.vec i := x.antitone (Fin.le_def.mpr (not_lt.mp hge))
            linarith
          have hcard := Finset.card_le_card hsub
          have hlt_card : (Finset.univ.filter fun r : Fin n => r.val < i.val).card = i.val := by
            refine (Finset.card_bij (fun r _ => r.val)
              (fun r hr => Finset.mem_range.mpr (Finset.mem_filter.mp hr).2)
              (fun _ _ _ _ h => Fin.ext h)
              (fun m hm => ⟨⟨m, lt_trans (Finset.mem_range.mp hm) i.isLt⟩,
                by simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                   exact Finset.mem_range.mp hm,
                rfl⟩)).trans (Finset.card_range i.val)
          omega
        have h2 : i.val + 1 ≤ (Finset.univ.filter fun j : Fin n => y.vec i ≤ y.vec j).card := by
          have hsub : Finset.univ.filter (fun j : Fin n => j.val ≤ i.val) ⊆
              Finset.univ.filter (fun j : Fin n => y.vec i ≤ y.vec j) := by
            intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            exact y.antitone (Fin.le_def.mpr hj)
          have hcard := Finset.card_le_card hsub
          have hle_card : (Finset.univ.filter fun j : Fin n => j.val ≤ i.val).card = i.val + 1 := by
            refine (Finset.card_bij (fun j _ => j.val)
              (fun j hj => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2))
              (fun _ _ _ _ h => Fin.ext h)
              (fun m hm => ⟨⟨m, by have := Finset.mem_range.mp hm; omega⟩,
                by simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                   have := Finset.mem_range.mp hm; omega,
                rfl⟩)).trans (Finset.card_range (i.val + 1))
          omega
        rw [hcard_ge (y.vec i)] at h1; omega
      · -- `y.vec i < x.vec i`: symmetric!
        have h1 : (Finset.univ.filter fun j : Fin n => x.vec i ≤ y.vec j).card ≤ i.val := by
          have hsub : Finset.univ.filter (fun j : Fin n => x.vec i ≤ y.vec j) ⊆
              Finset.univ.filter (fun j : Fin n => j.val < i.val) := by
            intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            by_contra hge
            have hle : y.vec j ≤ y.vec i := y.antitone (Fin.le_def.mpr (not_lt.mp hge))
            linarith
          have hcard := Finset.card_le_card hsub
          have hlt_card : (Finset.univ.filter fun r : Fin n => r.val < i.val).card = i.val := by
            refine (Finset.card_bij (fun r _ => r.val)
              (fun r hr => Finset.mem_range.mpr (Finset.mem_filter.mp hr).2)
              (fun _ _ _ _ h => Fin.ext h)
              (fun m hm => ⟨⟨m, lt_trans (Finset.mem_range.mp hm) i.isLt⟩,
                by simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                   exact Finset.mem_range.mp hm,
                rfl⟩)).trans (Finset.card_range i.val)
          omega
        have h2 : i.val + 1 ≤ (Finset.univ.filter fun r : Fin n => x.vec i ≤ x.vec r).card := by
          have hsub : Finset.univ.filter (fun r : Fin n => r.val ≤ i.val) ⊆
              Finset.univ.filter (fun r : Fin n => x.vec i ≤ x.vec r) := by
            intro r hr
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
            exact x.antitone (Fin.le_def.mpr hr)
          have hcard := Finset.card_le_card hsub
          have hle_card : (Finset.univ.filter fun j : Fin n => j.val ≤ i.val).card = i.val + 1 := by
            refine (Finset.card_bij (fun j _ => j.val)
              (fun j hj => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2))
              (fun _ _ _ _ h => Fin.ext h)
              (fun m hm => ⟨⟨m, by have := Finset.mem_range.mp hm; omega⟩,
                by simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                   have := Finset.mem_range.mp hm; omega,
                rfl⟩)).trans (Finset.card_range (i.val + 1))
          omega
        rw [← hcard_ge (x.vec i)] at h1; omega
    refine ⟨hvec, fun i h hlt => ?_⟩
    -- At a strict jump `x.vec (i+1) < x.vec i`, `r ≤ i ↔ σ r ≤ i`, so `X_{i+1} = Y_{i+1}`.
    have hset : {r : Fin n | r.castSucc < i.succ} = {r : Fin n | (σ r).castSucc < i.succ} := by
      ext r
      simp only [Set.mem_ofPred_eq, Fin.lt_def, Fin.val_castSucc, Fin.val_succ, Nat.lt_succ_iff]
      constructor
      · intro hri
        by_contra hgt
        have hge : (⟨i.val + 1, h⟩ : Fin n) ≤ σ r := Fin.le_def.mpr (by simp; omega)
        have h1 : y.vec (σ r) ≤ y.vec ⟨i.val + 1, h⟩ := y.antitone hge
        have h2 : x.vec i ≤ x.vec r := x.antitone (Fin.le_def.mpr hri)
        rw [← hcoord r, ← hvec] at h1
        linarith
      · intro hσri
        by_contra hgt
        have hge : (⟨i.val + 1, h⟩ : Fin n) ≤ r := Fin.le_def.mpr (by simp; omega)
        have h1 : x.vec r ≤ x.vec ⟨i.val + 1, h⟩ := x.antitone hge
        have h2 : y.vec i ≤ y.vec (σ r) := y.antitone (Fin.le_def.mpr hσri)
        rw [← hcoord r, ← hvec] at h2
        linarith
    rw [← hX, CompleteFlag.ofBasis_subspace, Module.Basis.flag, hY i.succ, hset]
  · intro hrel
    have hself : repDistSq x y = repDistSq x x := by
      unfold repDistSq
      rw [hrel.1, repInner_congr ((buildingSetoid K n).iseqv.1 x)
        ((buildingSetoid K n).iseqv.2 hrel)]
    rw [hself]
    obtain ⟨b, hb⟩ := x.flag.exists_basis
    have hY : ∀ j : Fin (n + 1),
        x.flag.subspace j =
          Submodule.span K (b '' {r : Fin n | ((Equiv.refl (Fin n)) r).castSucc < j}) := by
      intro j; rw [← hb, CompleteFlag.ofBasis_subspace, Module.Basis.flag]; rfl
    rw [repDistSq_eq_sum_sq_perm hb hY]
    simp

/-- Distance function on `EuclideanBuilding K n`. -/
noncomputable def buildingDist (x y : EuclideanBuilding K n) : ℝ :=
  Real.sqrt (Quotient.liftOn₂ x y repDistSq fun _ _ _ _ h1 h2 => by
    unfold repDistSq; rw [h1.1, h2.1, repInner_congr h1 h2])

theorem buildingDist_mk (x y : BuildingRep K n) :
    buildingDist (mk x) (mk y) = Real.sqrt (repDistSq x y) := by rfl

theorem buildingDist_sq_mk (x y : BuildingRep K n) :
    buildingDist (mk x) (mk y) ^ 2 = repDistSq x y :=
  Real.sq_sqrt (repDistSq_nonneg x y)

/-! ### Apartment map `A(b) ≃ ℝⁿ` and matroid-basis formula -/

/-- The point of `B(K^n)` with `A(b)`-coordinate `a ∈ EuclideanSpace ℝ (Fin n)`
(`eqn:correspondence`, `main.tex:551-558`). -/
noncomputable def apartmentMap (b : Module.Basis (Fin n) K (Fin n → K))
    (a : EuclideanSpace ℝ (Fin n)) : EuclideanBuilding K n :=
  let π := sortDescPerm (fun i => a i)
  ofPair (fun r => a (π r)) (antitone_comp_sortDescPerm (fun i => a i))
    (CompleteFlag.ofBasis (b.reindex π.symm))

/-- Invariance of `apartmentMap` under any permutation `π` sorting `a` in nonincreasing order. -/
theorem apartmentMap_eq_of_antitone (b : Module.Basis (Fin n) K (Fin n → K))
    (a : EuclideanSpace ℝ (Fin n)) {π : Equiv.Perm (Fin n)} (hπ : Antitone (fun r => a (π r))) :
    apartmentMap b a = ofPair (fun r => a (π r)) hπ (CompleteFlag.ofBasis (b.reindex π.symm)) := by
  unfold apartmentMap ofPair
  apply Quotient.sound
  set π₀ := sortDescPerm (fun i => a i)
  have hπ₀ : Antitone (fun r => a (π₀ r)) := antitone_comp_sortDescPerm (fun i => a i)
  have hzero : repDistSq
      ⟨fun r => a (π₀ r), hπ₀, CompleteFlag.ofBasis (b.reindex π₀.symm)⟩
      ⟨fun r => a (π r), hπ, CompleteFlag.ofBasis (b.reindex π.symm)⟩ = 0 := by
    let b' := b.reindex π₀.symm
    let σ : Equiv.Perm (Fin n) := π₀.trans π.symm
    have hX : CompleteFlag.ofBasis b' = CompleteFlag.ofBasis (b.reindex π₀.symm) := rfl
    have hY : ∀ j : Fin (n + 1),
        (CompleteFlag.ofBasis (b.reindex π.symm)).subspace j =
          Submodule.span K (b' '' {r : Fin n | (σ r).castSucc < j}) := by
      intro j
      simp only [CompleteFlag.ofBasis_subspace, Module.Basis.flag]
      congr 1
      ext v
      simp only [Set.mem_image, Set.mem_ofPred_eq, b', Module.Basis.reindex_apply, Equiv.symm_symm]
      constructor
      · rintro ⟨s, hs, rfl⟩
        refine ⟨π₀.symm (π s), ?_, by simp⟩
        simpa [σ] using hs
      · rintro ⟨r, hr, rfl⟩
        exact ⟨σ r, hr, by simp [σ]⟩
    rw [repDistSq_eq_sum_sq_perm hX hY]
    refine Finset.sum_eq_zero fun r _ => ?_
    simp [σ]
  exact (repDistSq_eq_zero_iff _ _).mp hzero

/-- `apartmentMap b` preserves Euclidean distances:
`buildingDist (apartmentMap b a₁) (apartmentMap b a₂) = dist a₁ a₂`. -/
theorem buildingDist_apartmentMap (b : Module.Basis (Fin n) K (Fin n → K))
    (a₁ a₂ : EuclideanSpace ℝ (Fin n)) :
    buildingDist (apartmentMap b a₁) (apartmentMap b a₂) = dist a₁ a₂ := by
  set π₁ := sortDescPerm (fun i => a₁ i)
  set π₂ := sortDescPerm (fun i => a₂ i)
  let b₁ := b.reindex π₁.symm
  let σ : Equiv.Perm (Fin n) := π₁.trans π₂.symm
  have hY : ∀ j : Fin (n + 1),
      (CompleteFlag.ofBasis (b.reindex π₂.symm)).subspace j =
        Submodule.span K (b₁ '' {r : Fin n | (σ r).castSucc < j}) := by
    intro j
    simp only [CompleteFlag.ofBasis_subspace, Module.Basis.flag]
    congr 1; ext v
    simp only [Set.mem_image, Set.mem_ofPred_eq, b₁, Module.Basis.reindex_apply, Equiv.symm_symm]
    constructor
    · rintro ⟨s, hs, rfl⟩; exact ⟨π₁.symm (π₂ s), by simpa [σ] using hs, by simp⟩
    · rintro ⟨r, hr, rfl⟩; exact ⟨σ r, hr, by simp [σ]⟩
  unfold apartmentMap ofPair
  rw [buildingDist_mk, repDistSq_eq_sum_sq_perm rfl hY]
  have hsum : ∑ r : Fin n, (a₁ (π₁ r) - a₂ (π₂ (σ r))) ^ 2 = ∑ j : Fin n, (a₁ j - a₂ j) ^ 2 := by
    have h1 : ∀ r : Fin n, (a₁ (π₁ r) - a₂ (π₂ (σ r))) ^ 2 = (a₁ (π₁ r) - a₂ (π₁ r)) ^ 2 := by
      intro r; simp [σ]
    simp_rw [h1]
    exact Equiv.sum_comp π₁ (fun j => (a₁ j - a₂ j) ^ 2)
  rw [hsum, EuclideanSpace.dist_eq]
  congr 1
  refine Finset.sum_congr rfl fun j _ => by rw [Real.dist_eq, sq_abs]

/-- Any two points of `B(K^n)` lie in a common apartment `A(b)` (`main.tex:559`). -/
theorem exists_apartment_containing_two (x y : EuclideanBuilding K n) :
    ∃ (b : Module.Basis (Fin n) K (Fin n → K)) (a₁ a₂ : EuclideanSpace ℝ (Fin n)),
      apartmentMap b a₁ = x ∧ apartmentMap b a₂ = y := by
  induction x, y using EuclideanBuilding.ind₂ with
  | h rx ry =>
    obtain ⟨b, σ, hX, hY⟩ := exists_common_apartment_basis_perm rx.flag ry.flag
    let a₁ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 rx.vec
    let a₂ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun r => ry.vec (σ r))
    refine ⟨b, a₁, a₂, ?_, ?_⟩
    · rw [apartmentMap_eq_of_antitone b a₁ (π := Equiv.refl _) rx.antitone]
      apply mk_eq_mk_of_rel
      exact ⟨rfl, fun i _ _ => by simp [hX]⟩
    · have hπ₂ : Antitone (fun r => a₂ (σ.symm r)) := by
        intro i j hij; simpa [a₂] using ry.antitone hij
      rw [apartmentMap_eq_of_antitone b a₂ (π := σ.symm) hπ₂]
      apply mk_eq_mk_of_rel
      refine ⟨funext fun r => by simp [a₂], fun i _ _ => ?_⟩
      simp only [CompleteFlag.ofBasis_subspace, Module.Basis.flag, hY i.succ]
      congr 1; ext v
      simp only [Set.mem_image, Set.mem_ofPred_eq, Module.Basis.reindex_apply, Equiv.symm_symm]
      constructor
      · rintro ⟨s, hs, rfl⟩; exact ⟨σ.symm s, by simpa using hs, rfl⟩
      · rintro ⟨r, hr, rfl⟩; exact ⟨σ r, hr, by simp⟩

/-- Matroid bases of a subspace `S` with respect to a basis `b` of `Kⁿ`: subsets `B ⊆ Fin n` of
size `dim S` such that `S ∩ span {b j | j ∉ B} = ⊥`. -/
@[expose]
noncomputable def subspaceMatroidBases (b : Module.Basis (Fin n) K (Fin n → K))
    (S : Submodule K (Fin n → K)) : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun B : Finset (Fin n) =>
    B.card = Module.finrank K S ∧
      S ⊓ Submodule.span K (b '' {j : Fin n | j ∉ B}) = ⊥

/-- **Matroid-basis minimum formula** for `subspacePairing S` on an apartment `A(b)`:
`⟨S, apartmentMap b a⟩_B` equals `min_{B ∈ subspaceMatroidBases b S} ∑_{j ∈ B} a_j`
(showing `subspaceMatroidBases b S` is nonempty and every `B` gives an upper bound, attained by
the greedy basis!). -/
theorem subspacePairing_apartmentMap_eq_min (b : Module.Basis (Fin n) K (Fin n → K))
    (S : Submodule K (Fin n → K)) (a : EuclideanSpace ℝ (Fin n)) :
    (∃ B ∈ subspaceMatroidBases b S,
      subspacePairing S (apartmentMap b a) = ∑ j ∈ B, a j) ∧
    (∀ B ∈ subspaceMatroidBases b S,
      subspacePairing S (apartmentMap b a) ≤ ∑ j ∈ B, a j) := by
  classical
  set π := sortDescPerm (fun i => a i)
  have hπ : Antitone (fun r => a (π r)) := antitone_comp_sortDescPerm (fun i => a i)
  let b' := b.reindex π.symm
  let X := CompleteFlag.ofBasis b'
  have hpair : subspacePairing S (apartmentMap b a) =
      ∑ r : Fin n, a (π r) *
        ((Module.finrank K (S ⊓ X.subspace r.succ : Submodule K (Fin n → K)) : ℝ) -
         (Module.finrank K (S ⊓ X.subspace r.castSucc : Submodule K (Fin n → K)) : ℝ)) := by
    unfold apartmentMap ofPair
    rw [subspacePairing_mk, repSubspacePairing_eq_sum_diff]
  -- Define the greedy basis `B*` of indices `π r` where `dim (S ∩ X_{r+1}) > dim (S ∩ X_r)`.
  let jump (r : Fin n) : Prop :=
    Module.finrank K (S ⊓ X.subspace r.castSucc : Submodule K (Fin n → K)) <
      Module.finrank K (S ⊓ X.subspace r.succ : Submodule K (Fin n → K))
  let BStar : Finset (Fin n) := (Finset.univ.filter jump).image π
  have hjump_diff : ∀ r : Fin n,
      ((Module.finrank K (S ⊓ X.subspace r.succ : Submodule K (Fin n → K)) : ℝ) -
       (Module.finrank K (S ⊓ X.subspace r.castSucc : Submodule K (Fin n → K)) : ℝ)) =
        if jump r then 1 else 0 := by
    intro r
    have hle : Module.finrank K (S ⊓ X.subspace r.castSucc : Submodule K (Fin n → K)) ≤
        Module.finrank K (S ⊓ X.subspace r.succ : Submodule K (Fin n → K)) :=
      X.finrank_inf_mono S (Fin.castSucc_le_succ r)
    have hstep := X.finrank_inf_succ_le S r
    by_cases hj : jump r
    · simp only [hj, ↓reduceIte]
      have heq : Module.finrank K (S ⊓ X.subspace r.succ : Submodule K (Fin n → K)) =
          Module.finrank K (S ⊓ X.subspace r.castSucc : Submodule K (Fin n → K)) + 1 := by
        dsimp [jump] at hj; omega
      rw [heq]; push_cast; ring
    · simp only [hj, ↓reduceIte]
      have heq : Module.finrank K (S ⊓ X.subspace r.succ : Submodule K (Fin n → K)) =
          Module.finrank K (S ⊓ X.subspace r.castSucc : Submodule K (Fin n → K)) := by
        dsimp [jump] at hj; omega
      rw [heq, sub_self]
  have hcount_prefix : ∀ k : Fin (n + 1),
      ((Finset.univ.filter fun r : Fin n => r.castSucc < k ∧ jump r).card : ℝ) =
        (Module.finrank K (S ⊓ X.subspace k : Submodule K (Fin n → K)) : ℝ) := by
    intro k
    induction k using Fin.induction with
    | zero =>
      have hemp : Finset.univ.filter (fun r : Fin n => r.castSucc < 0 ∧ jump r) = ∅ := by
        ext r; simp
      rw [hemp, X.subspace_zero, inf_bot_eq, finrank_bot]; simp
    | succ r ih =>
      have hsplit : Finset.univ.filter (fun s : Fin n => s.castSucc < r.succ ∧ jump s) =
          (Finset.univ.filter fun s : Fin n => s.castSucc < r.castSucc ∧ jump s) ∪
          (if jump r then {r} else ∅) := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        by_cases hj : jump r
        · simp only [hj, ↓reduceIte, Finset.mem_singleton, Fin.lt_def, Fin.val_castSucc,
            Fin.val_succ]
          constructor
          · rintro ⟨hlt, hjs⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | h2
            · exact Or.inl ⟨h1, hjs⟩
            · exact Or.inr (Fin.ext h2)
          · rintro (⟨h1, hjs⟩ | rfl)
            · exact ⟨Nat.lt_succ_of_lt h1, hjs⟩
            · exact ⟨Nat.lt_succ_self _, hj⟩
        · simp only [hj, ↓reduceIte, Finset.notMem_empty, or_false, Fin.lt_def, Fin.val_castSucc,
            Fin.val_succ]
          constructor
          · rintro ⟨hlt, hjs⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | h2
            · exact ⟨h1, hjs⟩
            · exact (hj (Fin.ext h2 ▸ hjs)).elim
          · rintro ⟨h1, hjs⟩; exact ⟨Nat.lt_succ_of_lt h1, hjs⟩
      have hdisj : Disjoint (Finset.univ.filter fun s : Fin n => s.castSucc < r.castSucc ∧ jump s)
          (if jump r then {r} else ∅) := by
        split_ifs
        · simp
        · exact Finset.disjoint_empty_right _
      rw [hsplit, Finset.card_union_of_disjoint hdisj, Nat.cast_add, ih]
      have hjd := hjump_diff r
      by_cases hj : jump r
      · simp only [hj, ↓reduceIte, Finset.card_singleton, Nat.cast_one] at hjd ⊢
        linarith
      · simp only [hj, ↓reduceIte, Finset.card_empty, Nat.cast_zero] at hjd ⊢
        linarith
  -- Verify `BStar ∈ subspaceMatroidBases b S`.
  have hBStar_card : BStar.card = Module.finrank K S := by
    have hcard : BStar.card = (Finset.univ.filter jump).card :=
      Finset.card_image_of_injective _ π.injective
    rw [hcard]
    have hlast := hcount_prefix (Fin.last n)
    have hfilt : Finset.univ.filter (fun r : Fin n => r.castSucc < Fin.last n ∧ jump r) =
        Finset.univ.filter jump := by ext r; simp [Fin.castSucc_lt_last]
    rw [hfilt, X.subspace_last, inf_top_eq] at hlast
    exact_mod_cast hlast
  have hrepr_reindex : ∀ (v : Fin n → K) (r : Fin n), b'.repr v r = b.repr v (π r) := fun v r => by
    simp [b']
  have hBStar_inf : S ⊓ Submodule.span K (b '' {j : Fin n | j ∉ BStar}) = ⊥ := by
    rw [eq_bot_iff]
    intro v ⟨hvS, hvSpan⟩
    by_contra hv0
    have hne : (Finset.univ.filter fun r : Fin n => b'.repr v r ≠ 0).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      apply hv0
      rw [← b'.sum_repr v]
      refine Finset.sum_eq_zero fun r _ => ?_
      have h0 : b'.repr v r = 0 := by
        by_contra hne'
        have : r ∈ (∅ : Finset (Fin n)) := hemp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne'⟩
        simp at this
      simp [h0]
    let rMax := (Finset.univ.filter fun r : Fin n => b'.repr v r ≠ 0).max' hne
    have hrMax_ne : b'.repr v rMax ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2
    have hrMax_top : ∀ s : Fin n, rMax < s → b'.repr v s = 0 := by
      intro s hs
      by_contra hne'
      have hle := Finset.le_max' (Finset.univ.filter fun r : Fin n => b'.repr v r ≠ 0) s
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne'⟩)
      exact (not_le_of_gt hs) hle
    have hv_in_succ : v ∈ X.subspace rMax.succ := by
      rw [CompleteFlag.ofBasis_subspace, Module.Basis.mem_flag_iff_repr_eq_zero]
      intro s hs
      exact hrMax_top s
        (by simp only [Fin.le_def, Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hs ⊢; omega)
    have hv_not_cast : v ∉ X.subspace rMax.castSucc := by
      intro hmem
      rw [CompleteFlag.ofBasis_subspace, Module.Basis.mem_flag_iff_repr_eq_zero] at hmem
      exact hrMax_ne (hmem rMax le_rfl)
    have hjump_rMax : jump rMax :=
      Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne
        (inf_le_inf_left S (X.mono (Fin.castSucc_le_succ rMax)))
        fun heq => hv_not_cast
          (show v ∈ S ⊓ X.subspace rMax.castSucc from
            heq.symm ▸ (⟨hvS, hv_in_succ⟩ : v ∈ S ⊓ X.subspace rMax.succ)).2)
    have hmem_BStar : π rMax ∈ BStar :=
      Finset.mem_image.mpr ⟨rMax, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjump_rMax⟩, rfl⟩
    rw [SetLike.mem_coe, Finsupp.mem_span_image_iff_linearCombination] at hvSpan
    obtain ⟨l, hl, hlv⟩ := hvSpan
    have hrepr0 : b.repr v (π rMax) = 0 := by
      rw [← hlv, b.repr_linearCombination]
      by_contra hne'
      exact hl (Finsupp.mem_support_iff.mpr hne') hmem_BStar
    exact hrMax_ne ((hrepr_reindex v rMax).trans hrepr0)
  have hBStar_mem : BStar ∈ subspaceMatroidBases b S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBStar_card, hBStar_inf⟩
  have hBStar_eq : subspacePairing S (apartmentMap b a) = ∑ j ∈ BStar, a j := by
    rw [hpair]
    simp_rw [hjump_diff, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
    symm
    exact Finset.sum_image (fun _ _ _ _ h => π.injective h)
  refine ⟨⟨BStar, hBStar_mem, hBStar_eq⟩, fun B hB => ?_⟩
  obtain ⟨hB_card, hB_inf⟩ := (Finset.mem_filter.mp hB).2
  have hprefix_le : ∀ k : Fin (n + 1),
      Module.finrank K (S ⊓ X.subspace k : Submodule K (Fin n → K)) ≤
        (Finset.univ.filter fun r : Fin n => r.castSucc < k ∧ π r ∈ B).card := by
    intro k
    let I := Finset.univ.filter fun r : Fin n => r.castSucc < k ∧ π r ∈ B
    let proj : (S ⊓ X.subspace k : Submodule K (Fin n → K)) →ₗ[K] (I → K) :=
      { toFun := fun v r => b'.repr v.1 r.1
        map_add' := fun u v => by ext r; simp
        map_smul' := fun c v => by ext r; simp }
    have hinj : Function.Injective proj := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro v hv
      rw [LinearMap.mem_ker] at hv
      have hcoord0 : ∀ r : Fin n, π r ∈ B → b'.repr v.1 r = 0 := by
        intro r hrB
        by_cases hrk : r.castSucc < k
        · exact congrFun hv ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrk, hrB⟩⟩
        · exact (Module.Basis.mem_flag_iff_repr_eq_zero b').mp
            (by simpa [X, CompleteFlag.ofBasis_subspace] using v.2.2) r (not_lt.mp hrk)
      have hv_span : v.1 ∈ Submodule.span K (b '' {j : Fin n | j ∉ B}) := by
        rw [← b.sum_repr v.1]
        refine Submodule.sum_mem _ fun j _ => ?_
        by_cases hjB : j ∈ B
        · have h0 : b.repr v.1 j = 0 := by
            have h1 := hrepr_reindex v.1 (π.symm j)
            rw [Equiv.apply_symm_apply] at h1
            exact h1.symm.trans (hcoord0 (π.symm j) (by simpa using hjB))
          simp [h0]
        · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hjB, rfl⟩)
      have hv0 : v.1 = 0 := (Submodule.eq_bot_iff _).mp hB_inf v.1 ⟨v.2.1, hv_span⟩
      exact Subtype.ext hv0
    have hdim := LinearMap.finrank_le_finrank_of_injective hinj
    simpa [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] using hdim
  -- Step 2: Abel summation!
  have hsumB : ∑ j ∈ B, a j = ∑ r : Fin n, a (π r) * (if π r ∈ B then (1 : ℝ) else 0) := by
    simp_rw [mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun r _ => π r) ?_ (fun _ _ _ _ h => π.injective h) ?_ (fun _ _ => rfl)
    · intro r hr; exact (Finset.mem_filter.mp hr).2
    · intro j hj
      exact ⟨π.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hj⟩, by simp⟩
  let gB : Fin (n + 1) → ℝ := fun k =>
    ((Finset.univ.filter fun r : Fin n => r.castSucc < k ∧ π r ∈ B).card : ℝ)
  have hgB0 : gB 0 = 0 := by
    have hemp : Finset.univ.filter (fun r : Fin n => r.castSucc < 0 ∧ π r ∈ B) = ∅ := by
      ext r; simp
    dsimp only [gB]; rw [hemp]; simp
  have hgB_diff : ∀ r : Fin n, gB r.succ - gB r.castSucc = if π r ∈ B then 1 else 0 := by
    intro r
    have hsplit : Finset.univ.filter (fun s : Fin n => s.castSucc < r.succ ∧ π s ∈ B) =
        (Finset.univ.filter fun s : Fin n => s.castSucc < r.castSucc ∧ π s ∈ B) ∪
        (if π r ∈ B then {r} else ∅) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      by_cases hB' : π r ∈ B
      · simp only [hB', ↓reduceIte, Finset.mem_singleton, Fin.lt_def, Fin.val_castSucc,
          Fin.val_succ]
        constructor
        · rintro ⟨hlt, hsB⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | h2
          · exact Or.inl ⟨h1, hsB⟩
          · exact Or.inr (Fin.ext h2)
        · rintro (⟨h1, hsB⟩ | rfl)
          · exact ⟨Nat.lt_succ_of_lt h1, hsB⟩
          · exact ⟨Nat.lt_succ_self _, hB'⟩
      · simp only [hB', ↓reduceIte, Finset.notMem_empty, or_false, Fin.lt_def, Fin.val_castSucc,
          Fin.val_succ]
        constructor
        · rintro ⟨hlt, hsB⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | h2
          · exact ⟨h1, hsB⟩
          · exact (hB' (Fin.ext h2 ▸ hsB)).elim
        · rintro ⟨h1, hsB⟩; exact ⟨Nat.lt_succ_of_lt h1, hsB⟩
    have hdisj : Disjoint (Finset.univ.filter fun s : Fin n => s.castSucc < r.castSucc ∧ π s ∈ B)
        (if π r ∈ B then {r} else ∅) := by
      split_ifs
      · simp
      · exact Finset.disjoint_empty_right _
    dsimp only [gB]
    rw [hsplit, Finset.card_union_of_disjoint hdisj, Nat.cast_add]
    split_ifs <;> simp
  have hsumB_delta : ∑ j ∈ B, a j = ∑ r : Fin n, vecDelta (fun i => a (π i)) r * gB r.succ := by
    rw [sum_vecDelta_mul _ hgB0, hsumB]
    refine Finset.sum_congr rfl fun r _ => by rw [hgB_diff r]
  rw [hsumB_delta]
  unfold apartmentMap ofPair
  rw [subspacePairing_mk, repSubspacePairing]
  refine Finset.sum_le_sum fun r _ => ?_
  by_cases hlt : r.val + 1 < n
  · refine mul_le_mul_of_nonneg_left ?_ (vecDelta_nonneg_of_antitone hπ hlt)
    exact Nat.cast_le.mpr (hprefix_le r.succ)
  · have hlast : r.succ = Fin.last n := Fin.ext (by simp; omega)
    have hEq : gB (Fin.last n) = (Module.finrank K S : ℝ) := by
      dsimp only [gB]
      have hfilt : (Finset.univ.filter fun s : Fin n => s.castSucc < Fin.last n ∧ π s ∈ B).card =
          B.card := by
        refine Finset.card_bij (fun s _ => π s) ?_ (fun _ _ _ _ h => π.injective h) ?_
        · intro s hs; exact (Finset.mem_filter.mp hs).2.2
        · intro j hj
          exact ⟨π.symm j, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Fin.castSucc_lt_last _, by simpa using hj⟩, by simp⟩
      rw [hfilt, hB_card]
    rw [hlast, X.subspace_last, inf_top_eq, hEq]

/-- Concavity of `a ↦ subspacePairing S (apartmentMap b a)` on every apartment `A(b)`. -/
theorem subspacePairing_apartmentMap_concave (b : Module.Basis (Fin n) K (Fin n → K))
    (S : Submodule K (Fin n → K)) (a₁ a₂ : EuclideanSpace ℝ (Fin n)) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) * subspacePairing S (apartmentMap b a₁) +
      t * subspacePairing S (apartmentMap b a₂) ≤
      subspacePairing S (apartmentMap b ((1 - t) • a₁ + t • a₂)) := by
  obtain ⟨⟨B, hB, hEq⟩, _⟩ :=
    subspacePairing_apartmentMap_eq_min b S ((1 - t) • a₁ + t • a₂)
  have h1 := (subspacePairing_apartmentMap_eq_min b S a₁).2 B hB
  have h2 := (subspacePairing_apartmentMap_eq_min b S a₂).2 B hB
  rw [hEq]
  have hlin : ∑ j ∈ B, ((1 - t) • a₁ + t • a₂) j =
      (1 - t) * (∑ j ∈ B, a₁ j) + t * (∑ j ∈ B, a₂ j) := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
  rw [hlin]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr ht1))
    (mul_le_mul_of_nonneg_left h2 ht0)

/-- Coordinatewise monotonicity of `a ↦ subspacePairing S (apartmentMap b a)` on every apartment.
This implies monotonicity of `-b_S` under coordinate increases (used in Lemma 3.4). -/
theorem subspacePairing_apartmentMap_mono (b : Module.Basis (Fin n) K (Fin n → K))
    (S : Submodule K (Fin n → K)) {a₁ a₂ : EuclideanSpace ℝ (Fin n)}
    (hle : ∀ j : Fin n, a₁ j ≤ a₂ j) :
    subspacePairing S (apartmentMap b a₁) ≤ subspacePairing S (apartmentMap b a₂) := by
  obtain ⟨⟨B, hB, hEq⟩, _⟩ := subspacePairing_apartmentMap_eq_min b S a₂
  have h1 := (subspacePairing_apartmentMap_eq_min b S a₁).2 B hB
  rw [hEq]
  exact h1.trans (Finset.sum_le_sum fun j _ => hle j)

/-! ### CAT(0) CN inequality, `MetricSpace`, and `CompleteCAT0Space` instances -/

/-- Exact CAT(0) inequality along any apartment segment:
`d(z, m_t)² ≤ (1 - t) d(z, x)² + t d(z, y)² - t(1 - t) d(x, y)²` for `t ∈ [0, 1]`. -/
private theorem buildingDist_sq_cat0_apartment (b : Module.Basis (Fin n) K (Fin n → K))
    (a₁ a₂ : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (z : EuclideanBuilding K n) :
    buildingDist z (apartmentMap b ((1 - t) • a₁ + t • a₂)) ^ 2 ≤
      (1 - t) * buildingDist z (apartmentMap b a₁) ^ 2 +
      t * buildingDist z (apartmentMap b a₂) ^ 2 -
      t * (1 - t) * buildingDist (apartmentMap b a₁) (apartmentMap b a₂) ^ 2 := by
  set m := (1 - t) • a₁ + t • a₂
  -- Helper: `∑ (apartmentMap b a).vec i ^ 2 = ∑ j, a j ^ 2`.
  have hnorm_eq : ∀ a : EuclideanSpace ℝ (Fin n),
      ∑ i : Fin n, (apartmentMap b a).vec i ^ 2 = ∑ j : Fin n, a j ^ 2 := fun a =>
    Equiv.sum_comp (sortDescPerm fun i => a i) (fun j => a j ^ 2)
  have hdist_expand : ∀ (rz : BuildingRep K n) (a : EuclideanSpace ℝ (Fin n)),
      buildingDist (mk rz) (apartmentMap b a) ^ 2 =
        (∑ i : Fin n, rz.vec i ^ 2) + (∑ j : Fin n, a j ^ 2) -
          2 * ∑ i : Fin n,
            vecDelta rz.vec i * subspacePairing (rz.flag.subspace i.succ) (apartmentMap b a) := by
    intro rz a
    unfold apartmentMap ofPair
    rw [buildingDist_sq_mk, repDistSq, repInner]
    have hnorm := Equiv.sum_comp (sortDescPerm fun i => a i) (fun j => a j ^ 2)
    rw [hnorm]
    rfl
  induction z using EuclideanBuilding.ind with
  | h rz =>
    rw [hdist_expand rz m, hdist_expand rz a₁, hdist_expand rz a₂,
      buildingDist_apartmentMap b a₁ a₂]
    have hnorm_id : ∑ j : Fin n, m j ^ 2 =
        (1 - t) * (∑ j : Fin n, a₁ j ^ 2) + t * (∑ j : Fin n, a₂ j ^ 2) -
          t * (1 - t) * dist a₁ a₂ ^ 2 := by
      have hdist_sq : dist a₁ a₂ ^ 2 = ∑ j : Fin n, (a₁ j - a₂ j) ^ 2 := by
        rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        refine Finset.sum_congr rfl fun j _ => by rw [Real.dist_eq, sq_abs]
      rw [hdist_sq, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [m, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hconc :
        (1 - t) * (∑ i : Fin n,
            vecDelta rz.vec i * subspacePairing (rz.flag.subspace i.succ) (apartmentMap b a₁)) +
        t * (∑ i : Fin n,
            vecDelta rz.vec i * subspacePairing (rz.flag.subspace i.succ) (apartmentMap b a₂)) ≤
        ∑ i : Fin n,
            vecDelta rz.vec i * subspacePairing (rz.flag.subspace i.succ) (apartmentMap b m) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hlt : i.val + 1 < n
      · have h0 := vecDelta_nonneg_of_antitone rz.antitone hlt
        have hc := subspacePairing_apartmentMap_concave b (rz.flag.subspace i.succ) a₁ a₂ ht0 ht1
        have h1 := mul_le_mul_of_nonneg_left hc h0
        linarith
      · have hlast : i.succ = Fin.last n := Fin.ext (by simp; omega)
        rw [hlast, rz.flag.subspace_last, subspacePairing_top, subspacePairing_top,
          subspacePairing_top]
        have hsum_top : ∀ a : EuclideanSpace ℝ (Fin n),
            ∑ j : Fin n, (apartmentMap b a).vec j = ∑ j : Fin n, a j := fun a =>
          Equiv.sum_comp (sortDescPerm fun j => a j) (fun j => a j)
        rw [hsum_top a₁, hsum_top a₂, hsum_top m]
        have hlin : ∑ j : Fin n, m j =
            (1 - t) * (∑ j : Fin n, a₁ j) + t * (∑ j : Fin n, a₂ j) := by
          simp only [m, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum]
        rw [hlin]; ring_nf; exact le_rfl
    linarith

/-- Triangle inequality for `buildingDist`, deduced directly from the CAT(0) inequality. -/
theorem buildingDist_triangle (x y z : EuclideanBuilding K n) :
    buildingDist x z ≤ buildingDist x y + buildingDist y z := by
  have hsymm : ∀ p q : EuclideanBuilding K n, buildingDist p q = buildingDist q p := by
    intro p q
    induction p, q using EuclideanBuilding.ind₂ with
    | h rp rq =>
      simp only [buildingDist_mk, repDistSq, repInner_comm rp rq]
      congr 1; ring
  have hnn : ∀ p q : EuclideanBuilding K n, 0 ≤ buildingDist p q := fun p q => Real.sqrt_nonneg _
  set u := buildingDist y x
  set v := buildingDist y z
  set w := buildingDist x z
  have hu : 0 ≤ u := hnn y x
  have hv : 0 ≤ v := hnn y z
  have hw : 0 ≤ w := hnn x z
  rw [hsymm x y]
  rcases hu.eq_or_lt with hu0 | hu_pos
  · have hxy : y = x := by
      have h0 : buildingDist y x = 0 := hu0.symm
      induction y, x using EuclideanBuilding.ind₂ with
      | h ry rx =>
        apply mk_eq_mk_of_rel
        have hsq : repDistSq ry rx = 0 := by
          have h1 := buildingDist_sq_mk ry rx
          rw [h0] at h1; linarith
        exact (repDistSq_eq_zero_iff ry rx).mp hsq
    change w ≤ u + v
    rw [← hu0, zero_add]
    simp only [v, w, hxy, le_rfl]
  rcases hv.eq_or_lt with hv0 | hv_pos
  · have hyz : y = z := by
      have h0 : buildingDist y z = 0 := hv0.symm
      induction y, z using EuclideanBuilding.ind₂ with
      | h ry rz =>
        apply mk_eq_mk_of_rel
        have hsq : repDistSq ry rz = 0 := by
          have h1 := buildingDist_sq_mk ry rz
          rw [h0] at h1; linarith
        exact (repDistSq_eq_zero_iff ry rz).mp hsq
    change w ≤ u + v
    rw [← hv0, add_zero]
    simp only [u, w, ← hyz, hsymm x y, le_rfl]
  -- Both `u > 0` and `v > 0`: plug `t = u / (u + v)` into `buildingDist_sq_cat0_apartment`.
  obtain ⟨b, a₁, a₂, ha₁, ha₂⟩ := exists_apartment_containing_two x z
  set t := u / (u + v)
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hcat := buildingDist_sq_cat0_apartment b a₁ a₂ ht0 ht1 y
  rw [ha₁, ha₂] at hcat
  have h0 : 0 ≤ (1 - t) * u ^ 2 + t * v ^ 2 - t * (1 - t) * w ^ 2 :=
    (sq_nonneg _).trans hcat
  have halg : (1 - t) * u ^ 2 + t * v ^ 2 - t * (1 - t) * w ^ 2 =
      (u * v / (u + v) ^ 2) * ((u + v) ^ 2 - w ^ 2) := by
    simp only [t]; field_simp [(by positivity : u + v ≠ 0)]; ring
  rw [halg] at h0
  have hfac : 0 < u * v / (u + v) ^ 2 := by positivity
  have hwsq : w ^ 2 ≤ (u + v) ^ 2 := by nlinarith
  exact (pow_le_pow_iff_left₀ hw (by positivity) two_ne_zero).mp hwsq

/-- `EuclideanBuilding K n` is a genuine `MetricSpace`. -/
noncomputable instance instMetricSpaceEuclideanBuilding : MetricSpace (EuclideanBuilding K n) where
  dist := buildingDist
  dist_self x := by
    induction x using EuclideanBuilding.ind with
    | h rx =>
      rw [buildingDist_mk, (repDistSq_eq_zero_iff rx rx).mpr ((buildingSetoid K n).iseqv.1 rx),
        Real.sqrt_zero]
  dist_comm x y := by
    induction x, y using EuclideanBuilding.ind₂ with
    | h rx ry =>
      simp only [buildingDist_mk, repDistSq, repInner_comm rx ry]
      congr 1; ring
  dist_triangle := buildingDist_triangle
  eq_of_dist_eq_zero {x y} h := by
    induction x, y using EuclideanBuilding.ind₂ with
    | h rx ry =>
      apply mk_eq_mk_of_rel
      have hsq : repDistSq rx ry = 0 := by
        have h1 := buildingDist_sq_mk rx ry
        rw [h] at h1; linarith
      exact (repDistSq_eq_zero_iff rx ry).mp hsq

/-- `apartmentMap b` is an isometry `EuclideanSpace ℝ (Fin n) → EuclideanBuilding K n`. -/
theorem isometry_apartmentMap (b : Module.Basis (Fin n) K (Fin n → K)) :
    Isometry (apartmentMap b) :=
  Isometry.of_dist_eq (buildingDist_apartmentMap b)

/-- Every apartment segment satisfies `Cslib.CAT0.IsPointAt` in `EuclideanBuilding K n`. -/
theorem isPointAt_apartmentMap (b : Module.Basis (Fin n) K (Fin n → K))
    (a₁ a₂ : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Cslib.CAT0.IsPointAt (apartmentMap b a₁) (apartmentMap b a₂) t
      (apartmentMap b ((1 - t) • a₁ + t • a₂)) :=
  fun z => buildingDist_sq_cat0_apartment b a₁ a₂ ht0 ht1 z

/-- Rearrangement lower bound: `∑ (x.vec i - y.vec i)² ≤ dist x y ^ 2`. -/
theorem sum_vec_sub_sq_le_dist_sq (x y : EuclideanBuilding K n) :
    ∑ i : Fin n, (x.vec i - y.vec i) ^ 2 ≤ dist x y ^ 2 := by
  induction x, y using EuclideanBuilding.ind₂ with
  | h rx ry =>
    obtain ⟨b, σ, hX, hY⟩ := exists_common_apartment_basis_perm rx.flag ry.flag
    change ∑ i : Fin n, (rx.vec i - ry.vec i) ^ 2 ≤ buildingDist (mk rx) (mk ry) ^ 2
    rw [buildingDist_sq_mk, repDistSq_eq_sum_sq_perm hX hY]
    have hrearr : ∑ r : Fin n, rx.vec r * ry.vec (σ r) ≤ ∑ r : Fin n, rx.vec r * ry.vec r := by
      let g₁ : Fin (n + 1) → ℝ := fun k =>
        ∑ r ∈ Finset.univ.filter (fun r : Fin n => r.castSucc < k), ry.vec (σ r)
      let g₂ : Fin (n + 1) → ℝ := fun k =>
        ∑ r ∈ Finset.univ.filter (fun r : Fin n => r.castSucc < k), ry.vec r
      have hg10 : g₁ 0 = 0 := by
        have hemp : Finset.univ.filter (fun r : Fin n => r.castSucc < 0) = ∅ := by ext r; simp
        dsimp only [g₁]; rw [hemp]; simp
      have hg20 : g₂ 0 = 0 := by
        have hemp : Finset.univ.filter (fun r : Fin n => r.castSucc < 0) = ∅ := by ext r; simp
        dsimp only [g₂]; rw [hemp]; simp
      have hdiff1 : ∀ r : Fin n, g₁ r.succ - g₁ r.castSucc = ry.vec (σ r) := by
        intro r
        have hsplit : Finset.univ.filter (fun s : Fin n => s.castSucc < r.succ) =
            insert r (Finset.univ.filter fun s : Fin n => s.castSucc < r.castSucc) := by
          ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.lt_def, Fin.val_castSucc, Fin.val_succ, Fin.ext_iff]; omega
        have hnot : r ∉ Finset.univ.filter (fun s : Fin n => s.castSucc < r.castSucc) := by simp
        dsimp only [g₁]; rw [hsplit, Finset.sum_insert hnot]; ring
      have hdiff2 : ∀ r : Fin n, g₂ r.succ - g₂ r.castSucc = ry.vec r := by
        intro r
        have hsplit : Finset.univ.filter (fun s : Fin n => s.castSucc < r.succ) =
            insert r (Finset.univ.filter fun s : Fin n => s.castSucc < r.castSucc) := by
          ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.lt_def, Fin.val_castSucc, Fin.val_succ, Fin.ext_iff]; omega
        have hnot : r ∉ Finset.univ.filter (fun s : Fin n => s.castSucc < r.castSucc) := by simp
        dsimp only [g₂]; rw [hsplit, Finset.sum_insert hnot]; ring
      have hsum1 : ∑ r : Fin n, rx.vec r * ry.vec (σ r) =
          ∑ r : Fin n, vecDelta rx.vec r * g₁ r.succ := by
        rw [sum_vecDelta_mul rx.vec hg10]; exact Finset.sum_congr rfl fun r _ => by rw [hdiff1]
      have hsum2 : ∑ r : Fin n, rx.vec r * ry.vec r =
          ∑ r : Fin n, vecDelta rx.vec r * g₂ r.succ := by
        rw [sum_vecDelta_mul rx.vec hg20]; exact Finset.sum_congr rfl fun r _ => by rw [hdiff2]
      rw [hsum1, hsum2]
      refine Finset.sum_le_sum fun r _ => ?_
      by_cases hlt : r.val + 1 < n
      · refine mul_le_mul_of_nonneg_left ?_ (vecDelta_nonneg_of_antitone rx.antitone hlt)
        set S := Finset.univ.filter fun s : Fin n => s.castSucc < r.succ
        set T := S.image σ
        have hcard : T.card = S.card := Finset.card_image_of_injective S σ.injective
        have hg1_eq : g₁ r.succ = ∑ j ∈ T, ry.vec j :=
          (Finset.sum_image (fun _ _ _ _ h => σ.injective h)).symm
        rw [hg1_eq]
        have hcard_diff : (T \ S).card = (S \ T).card := by
          have h1 := Finset.card_sdiff_add_card_inter T S
          have h2 := Finset.card_sdiff_add_card_inter S T
          rw [Finset.inter_comm] at h2
          omega
        have hT_split : ∑ j ∈ T, ry.vec j =
            (∑ j ∈ T \ S, ry.vec j) + ∑ j ∈ T ∩ S, ry.vec j := by
          rw [← Finset.sum_union (Finset.disjoint_sdiff_inter T S), Finset.sdiff_union_inter]
        have hS_split : ∑ s ∈ S, ry.vec s =
            (∑ s ∈ S \ T, ry.vec s) + ∑ s ∈ S ∩ T, ry.vec s := by
          rw [← Finset.sum_union (Finset.disjoint_sdiff_inter S T), Finset.sdiff_union_inter]
        dsimp only [g₂]
        change ∑ j ∈ T, ry.vec j ≤ ∑ s ∈ S, ry.vec s
        rw [hT_split, hS_split, Finset.inter_comm T S]
        have h1 : ∑ j ∈ T \ S, ry.vec j ≤ ((T \ S).card : ℝ) * ry.vec r := by
          calc ∑ j ∈ T \ S, ry.vec j ≤ ∑ _j ∈ T \ S, ry.vec r :=
                Finset.sum_le_sum fun j hj => ry.antitone <| by
                  have hnotS := (Finset.mem_sdiff.mp hj).2
                  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def,
                    Fin.val_castSucc, Fin.val_succ, not_lt] at hnotS
                  exact Fin.le_def.mpr (by omega)
            _ = ((T \ S).card : ℝ) * ry.vec r := by simp
        have h2 : ((S \ T).card : ℝ) * ry.vec r ≤ ∑ s ∈ S \ T, ry.vec s := by
          calc ((S \ T).card : ℝ) * ry.vec r = ∑ _s ∈ S \ T, ry.vec r := by simp
            _ ≤ ∑ s ∈ S \ T, ry.vec s :=
                Finset.sum_le_sum fun s hs => ry.antitone <| by
                  have hmemS := (Finset.mem_sdiff.mp hs).1
                  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def,
                    Fin.val_castSucc, Fin.val_succ] at hmemS
                  exact Fin.le_def.mpr (by omega)
        rw [hcard_diff] at h1
        linarith
      · have hlast : r.succ = Fin.last n := Fin.ext (by simp; omega)
        rw [hlast]
        have hfilt : Finset.univ.filter (fun s : Fin n => s.castSucc < Fin.last n) =
            Finset.univ := by ext s; simp [Fin.castSucc_lt_last]
        have heq : g₁ (Fin.last n) = g₂ (Fin.last n) := by
          dsimp only [g₁, g₂]; rw [hfilt]; exact Equiv.sum_comp σ ry.vec
        rw [heq]
    have hy_perm : ∑ r : Fin n, ry.vec (σ r) ^ 2 = ∑ r : Fin n, ry.vec r ^ 2 :=
      Equiv.sum_comp σ (fun i => ry.vec i ^ 2)
    have h1 : ∑ r : Fin n, (rx.vec r - ry.vec r) ^ 2 =
        (∑ r : Fin n, rx.vec r ^ 2) + (∑ r : Fin n, ry.vec r ^ 2) -
          2 * ∑ r : Fin n, rx.vec r * ry.vec r := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun r _ => by ring
    have h2 : ∑ r : Fin n, (rx.vec r - ry.vec (σ r)) ^ 2 =
        (∑ r : Fin n, rx.vec r ^ 2) + (∑ r : Fin n, ry.vec (σ r) ^ 2) -
          2 * ∑ r : Fin n, rx.vec r * ry.vec (σ r) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun r _ => by ring
    rw [h1, h2, hy_perm]
    linarith

/-- Completeness of `EuclideanBuilding K n` over an arbitrary field `K` (`main.tex:532`). -/
instance instCompleteSpaceEuclideanBuilding : CompleteSpace (EuclideanBuilding K n) := by
  classical
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  -- Step 1: The coordinate vectors `u k ↦ (u k).vec` form a Cauchy sequence in `Fin n → ℝ`.
  have hvec_cauchy : ∀ i : Fin n, CauchySeq (fun k => (u k).vec i) := by
    intro i
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun k hk l hl => ?_⟩
    have hd := hN k hk l hl
    have hsq := sum_vec_sub_sq_le_dist_sq (u k) (u l)
    have hterm : ((u k).vec i - (u l).vec i) ^ 2 ≤ ∑ j : Fin n, ((u k).vec j - (u l).vec j) ^ 2 :=
      Finset.single_le_sum (f := fun j => ((u k).vec j - (u l).vec j) ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    rw [Real.dist_eq]
    have hle : |(u k).vec i - (u l).vec i| ≤ dist (u k) (u l) :=
      (pow_le_pow_iff_left₀ (abs_nonneg _) dist_nonneg two_ne_zero).mp
        (by rw [sq_abs]; exact hterm.trans hsq)
    exact hle.trans_lt hd
  choose pStar hpStar using fun i => cauchySeq_tendsto_of_complete (hvec_cauchy i)
  have hpStar_anti : Antitone pStar := fun i j hij =>
    le_of_tendsto_of_tendsto (hpStar j) (hpStar i)
      (Eventually.of_forall fun k => (u k).vec_antitone hij)
  -- Pick representatives `r k` with `mk (r k) = u k`.
  have hrep : ∀ k : ℕ, ∃ rep : BuildingRep K n, mk rep = u k := fun k => Quotient.exists_rep (u k)
  choose r hr using hrep
  -- Look at the finite set of strict jump indices of `pStar`.
  let jumps := Finset.univ.filter fun i : Fin n =>
    ∃ h : i.val + 1 < n, pStar ⟨i.val + 1, h⟩ < pStar i
  -- Find an index `N₀` after which the subspaces at all strict jumps stabilize.
  have hstab : ∃ N₀ : ℕ, ∀ k ≥ N₀, ∀ (i : Fin n) (h : i.val + 1 < n),
      pStar ⟨i.val + 1, h⟩ < pStar i →
        (r k).flag.subspace i.succ = (r N₀).flag.subspace i.succ := by
    by_cases hemp : jumps.Nonempty
    · let gap (i : Fin n) : ℝ :=
        if h : i.val + 1 < n then pStar i - pStar ⟨i.val + 1, h⟩ else 1
      obtain ⟨i₀, hi₀, hmin⟩ := jumps.exists_min_image gap hemp
      set δ := gap i₀
      have hδ_pos : 0 < δ := by
        obtain ⟨h, hlt⟩ := (Finset.mem_filter.mp hi₀).2
        simp only [δ, gap, h, ↓reduceDIte]
        linarith
      -- Choose `N₁` so `|(r k).vec i - pStar i| < δ / 4` and `N₂` so `dist (u k) (u l) < δ / 4`.
      have hclose_vec : ∃ N₁ : ℕ, ∀ k ≥ N₁, ∀ i : Fin n, |(r k).vec i - pStar i| < δ / 4 := by
        have hall : ∀ i : Fin n, ∃ N : ℕ, ∀ k ≥ N, |(r k).vec i - pStar i| < δ / 4 := fun i => by
          obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (hpStar i)) (δ / 4) (by positivity)
          exact ⟨N, fun k hk => by simpa [Real.dist_eq, ← hr k] using hN k hk⟩
        choose Nf hNf using hall
        exact ⟨Finset.univ.sup Nf,
          fun k hk i => hNf i k ((Finset.le_sup (Finset.mem_univ i)).trans hk)⟩
      obtain ⟨N₁, hN₁⟩ := hclose_vec
      obtain ⟨N₂, hN₂⟩ := (Metric.cauchySeq_iff.mp hu) (δ / 4) (by positivity)
      refine ⟨max N₁ N₂, fun k hk i h hlt => ?_⟩
      set N₀ := max N₁ N₂
      have hk1 : N₁ ≤ k := (le_max_left _ _).trans hk
      have hk2 : N₂ ≤ k := (le_max_right _ _).trans hk
      have hN01 : N₁ ≤ N₀ := le_max_left _ _
      have hN02 : N₂ ≤ N₀ := le_max_right _ _
      have hδ_le : δ ≤ pStar i - pStar ⟨i.val + 1, h⟩ := by
        have hmem : i ∈ jumps := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hlt⟩
        have := hmin i hmem
        simpa [gap, h] using this
      obtain ⟨b, σ, hX, hY⟩ := exists_common_apartment_basis_perm (r k).flag (r N₀).flag
      -- If the subspaces differ at `i.succ`, some `s ≤ i` must have `σ s > i`.
      by_contra hne
      have hex_cross : ∃ s : Fin n, s ≤ i ∧ i < σ s := by
        by_contra hall
        push Not at hall
        -- Then `σ` maps `{s | s ≤ i}` into `{s | s ≤ i}`, hence onto it, so the two spans agree!
        have hset : {s : Fin n | s.castSucc < i.succ} = {s : Fin n | (σ s).castSucc < i.succ} := by
          have hfin_sub : (Finset.univ.filter fun s : Fin n => s.castSucc < i.succ) ⊆
              Finset.univ.filter fun s : Fin n => (σ s).castSucc < i.succ := by
            intro s hs
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.val_castSucc,
              Fin.val_succ, Nat.lt_succ_iff] at hs ⊢
            exact hall s (Fin.le_def.mpr hs)
          have hcard_eq : (Finset.univ.filter fun s : Fin n => s.castSucc < i.succ).card =
              (Finset.univ.filter fun s : Fin n => (σ s).castSucc < i.succ).card := by
            refine Finset.card_bij (fun s _ => σ.symm s) ?_ (fun _ _ _ _ h => σ.symm.injective h) ?_
            · intro s hs
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢; simpa using hs
            · intro s hs; exact ⟨σ s, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (Finset.mem_filter.mp hs).2⟩, by simp⟩
          have heq_fin := Finset.eq_of_subset_of_card_le hfin_sub hcard_eq.ge
          ext s
          have := Finset.ext_iff.mp heq_fin s
          simpa using this
        exact hne (by rw [← hX, CompleteFlag.ofBasis_subspace, Module.Basis.flag, hY i.succ, hset])
      obtain ⟨s, hsi, hiσs⟩ := hex_cross
      have hge1 : pStar i - δ / 4 < (r k).vec s := by
        have h1 := (r k).antitone hsi
        have h2 := (abs_lt.mp (hN₁ k hk1 i)).1
        linarith
      have hle2 : (r N₀).vec (σ s) < pStar ⟨i.val + 1, h⟩ + δ / 4 := by
        have hle_idx : (⟨i.val + 1, h⟩ : Fin n) ≤ σ s := Fin.le_def.mpr (Nat.succ_le_of_lt hiσs)
        have h1 := (r N₀).antitone hle_idx
        have h2 := (abs_lt.mp (hN₁ N₀ hN01 ⟨i.val + 1, h⟩)).2
        linarith
      have hgap : δ / 2 < (r k).vec s - (r N₀).vec (σ s) := by linarith
      have hd_sq : ((r k).vec s - (r N₀).vec (σ s)) ^ 2 ≤ dist (u k) (u N₀) ^ 2 := by
        rw [← hr k, ← hr N₀]
        change ((r k).vec s - (r N₀).vec (σ s)) ^ 2 ≤ buildingDist (mk (r k)) (mk (r N₀)) ^ 2
        rw [buildingDist_sq_mk, repDistSq_eq_sum_sq_perm hX hY]
        exact Finset.single_le_sum (f := fun j => ((r k).vec j - (r N₀).vec (σ j)) ^ 2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ s)
      have hd_lt : dist (u k) (u N₀) < δ / 4 := hN₂ k hk2 N₀ hN02
      nlinarith [dist_nonneg (x := u k) (y := u N₀)]
    · refine ⟨0, fun _ _ i h hlt => ?_⟩
      exact (hemp ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hlt⟩⟩).elim
  obtain ⟨N₀, hN₀⟩ := hstab
  let limitPt : EuclideanBuilding K n := ofPair pStar hpStar_anti (r N₀).flag
  refine ⟨limitPt, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- For `k ≥ N₀`, `dist (u k) limitPt ^ 2 = ∑_i ((r k).vec i - pStar i) ^ 2`!
  have hdist_eq_tail : ∀ k ≥ N₀,
      dist (u k) limitPt ^ 2 = ∑ i : Fin n, ((r k).vec i - pStar i) ^ 2 := by
    intro k hk
    rw [← hr k]
    change buildingDist (mk (r k)) (mk ⟨pStar, hpStar_anti, (r N₀).flag⟩) ^ 2 = _
    rw [buildingDist_sq_mk]
    obtain ⟨b, σ, hX, hY⟩ := exists_common_apartment_basis_perm (r k).flag (r N₀).flag
    rw [repDistSq_eq_sum_sq_perm (x := r k) (y := ⟨pStar, hpStar_anti, (r N₀).flag⟩) hX hY]
    have hex_jump_between : ∀ a b' : Fin n, pStar b' < pStar a →
        ∃ (i : Fin n) (h : i.val + 1 < n), a ≤ i ∧ i < b' ∧ pStar ⟨i.val + 1, h⟩ < pStar i := by
      intro a b' hab
      have ha_lt : a.val < b'.val := by
        by_contra hge; exact (not_le_of_gt hab) (hpStar_anti (Fin.le_def.mpr (not_lt.mp hge)))
      by_contra hnone
      push Not at hnone
      have hconst : ∀ (m : ℕ) (hm : m < n), a.val ≤ m → m ≤ b'.val → pStar a ≤ pStar ⟨m, hm⟩ := by
        intro m
        induction m with
        | zero => intro hm h1 _; have : a = ⟨0, hm⟩ := Fin.ext (by simp; omega); rw [this]
        | succ m ih =>
          intro hm h1 h2
          rcases eq_or_lt_of_le h1 with heq | hlt'
          · have : a = ⟨m + 1, hm⟩ := Fin.ext heq; rw [this]
          · have hprev := ih (Nat.lt_of_succ_lt hm) (by omega) (by omega)
            have hstep := hnone ⟨m, Nat.lt_of_succ_lt hm⟩ hm
              (Fin.le_def.mpr (by simp; omega)) (Fin.lt_def.mpr (by simp; omega))
            linarith
      linarith [hconst b'.val b'.isLt (le_of_lt ha_lt) le_rfl]
    have hpStar_inv : ∀ s : Fin n, pStar (σ s) = pStar s := by
      intro s
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · obtain ⟨i, h, hsi, hiσs, hjump⟩ := hex_jump_between s (σ s) hlt
        have hsub_eq := hN₀ k hk i h hjump
        have hbs_mem : b s ∈ (r N₀).flag.subspace i.succ := by
          rw [← hsub_eq, ← hX, CompleteFlag.ofBasis_subspace]
          exact Module.Basis.self_mem_flag b
            (by simp only [Fin.lt_def, Fin.le_def, Fin.val_castSucc, Fin.val_succ] at hsi ⊢; omega)
        rw [hY i.succ, Finsupp.mem_span_image_iff_linearCombination] at hbs_mem
        obtain ⟨l, hl, hlv⟩ := hbs_mem
        have h1 : l s = 1 := by
          have := congrArg (fun v => b.repr v s) hlv
          simpa [b.repr_linearCombination, b.repr_self] using this
        have hmem_supp : s ∈ l.support :=
          Finsupp.mem_support_iff.mpr (by rw [h1]; exact one_ne_zero)
        have hlt_i : (σ s).castSucc < i.succ := hl hmem_supp
        simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hlt_i
        have : i.val < (σ s).val := hiσs
        omega
      · obtain ⟨i, h, hσsi, his, hjump⟩ := hex_jump_between (σ s) s hgt
        have hsub_eq := hN₀ k hk i h hjump
        have hbs_mem : b s ∈ (r k).flag.subspace i.succ := by
          rw [hsub_eq, hY i.succ]
          exact Submodule.subset_span ⟨s, show (σ s).castSucc < i.succ from
            Fin.lt_def.mpr (by simp only [Fin.val_castSucc, Fin.val_succ]
                               have : (σ s).val ≤ i.val := hσsi; omega), rfl⟩
        rw [← hX, CompleteFlag.ofBasis_subspace, Module.Basis.self_mem_flag_iff] at hbs_mem
        simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hbs_mem
        have : i.val < s.val := his
        omega
    refine Finset.sum_congr rfl fun s _ => by dsimp only; rw [hpStar_inv s]
  -- Now choose `N ≥ N₀` so `∑ ((r k).vec i - pStar i)² < ε²`.
  have hsum_tendsto : Tendsto (fun k => ∑ i : Fin n, ((r k).vec i - pStar i) ^ 2) atTop (𝓝 0) := by
    have hterm : ∀ i : Fin n, Tendsto (fun k => ((r k).vec i - pStar i) ^ 2) atTop (𝓝 0) := by
      intro i
      have h0 : Tendsto (fun k => ((u k).vec i - pStar i) ^ 2) atTop
          (𝓝 ((pStar i - pStar i) ^ 2)) := ((hpStar i).sub tendsto_const_nhds).pow 2
      simpa [← hr] using h0
    have hfin : ∀ s : Finset (Fin n),
        Tendsto (fun k => ∑ i ∈ s, ((r k).vec i - pStar i) ^ 2) atTop (𝓝 0) := fun s =>
      Finset.cons_induction (by simp)
        (fun a s _ ih => by simp only [Finset.sum_cons]; simpa using (hterm a).add ih) s
    exact hfin Finset.univ
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hsum_tendsto) (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨max N₀ N₁, fun k hk => ?_⟩
  have h1 := hdist_eq_tail k ((le_max_left _ _).trans hk)
  have h2 := hN₁ k ((le_max_right _ _).trans hk)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h2
  exact (pow_lt_pow_iff_left₀ dist_nonneg hε.le two_ne_zero).mp (h1.symm ▸ h2)

/-- **The Euclidean building `B(K^n)` is a Hadamard space (`Cslib.CompleteCAT0Space`)**
(`main.tex:532`). -/
instance instCompleteCAT0SpaceEuclideanBuilding :
    Cslib.CompleteCAT0Space (EuclideanBuilding K n) where
  exists_mid x y := by
    obtain ⟨b, a₁, a₂, rfl, rfl⟩ := exists_apartment_containing_two x y
    exact ⟨apartmentMap b ((1 - (1 / 2 : ℝ)) • a₁ + (1 / 2 : ℝ) • a₂),
      isPointAt_apartmentMap b a₁ a₂ (by norm_num) (by norm_num)⟩

end MetricAndApartments

end EuclideanBuilding

end Papers.arxiv_2608_13972

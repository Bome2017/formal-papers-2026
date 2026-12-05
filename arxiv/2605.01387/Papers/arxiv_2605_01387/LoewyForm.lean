module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ma\l{}gorzata Nowak-K\k{e}pczyk, "Stack
   Constructions and Equality Cases for Laffey's Bound for Maximal Commutative Matrix Algebras",
   arXiv:2605.01387 (v4), https://arxiv.org/abs/2605.01387v4. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4 (licensed
   under Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2605_01387/README.md.
-/

public import PaperLib.RingTheory.Nilpotent.UpperTriangular
public import Papers.arxiv_2605_01387.Preliminaries

import Mathlib.RingTheory.Artinian.Ring
import TauCeti.RingTheory.Artinian.Subalgebra

/-!
# Loewy Filtration, Loewy Signature, and Loewy Form Structure

Formalizes the Loewy filtration, Loewy signature invariants, adapted-basis lower block triangular
realization (Loewy form), and the socle-plus-complement structure proposition of Ma\l{}gorzata
Nowak-K\k{e}pczyk's preprint
*Stack Constructions and Equality Cases for Laffey's Bound for Maximal Commutative Matrix Algebras*
(`arXiv:2605.01387v4`, `Stack_simplified.tex`, Section 2.1,
lines 281--370):

1. Intrinsic Loewy filtration `Subalgebra.loewySubmodule`, minimal vanishing index
   `Subalgebra.nilpotencyDegree`, and `loewySubmodule A k = ⊥ ↔ Ring.jacobson A ^ k = ⊥`.
2. Loewy signature `Subalgebra.loewySig`, positivity, `∑ i, loewySig A i = n`, complement
   dimension invariance (`Subalgebra.finrank_complement_eq_loewySig`), and conjugation invariance.
3. Block triangularity by signature (`Matrix.blockOfSig`, `Matrix.IsLowerBlockTriangularBySig`,
   `Matrix.IsStrictlyLowerBlockTriangularBySig`), `M ^ r = 0`, and `Matrix.socleBlockSubmodule`.
4. `Subalgebra.IsInLoewyForm`, adapted-basis realization
   (`Subalgebra.exists_linearEquiv_isInLoewyForm`, `_of_bijective`, `_of_isAlgClosed`), and the
   full bottom-left block proposition (`Subalgebra.socleBlockSubmodule_le_map_jacobson`,
   `Subalgebra.exists_loewyForm_decomposition`).
5. The $1 \times 1$ / $r = 1$ boundary and a $2 \times 2$ / $r = 2$ non-vacuity witness.

## Main declarations

- `Subalgebra.loewySubmodule`, `Subalgebra.loewySubmodule_zero`, `Subalgebra.loewySubmodule_succ`,
  `Subalgebra.loewySubmodule_antitone`, `Subalgebra.mem_loewySubmodule_succ_iff`,
  `Subalgebra.loewySubmodule_eq_bot_iff_jacobson_pow_eq_bot`.
- `Subalgebra.nilpotencyDegree`, `Subalgebra.nilpotencyDegree_pos`,
  `Subalgebra.nilpotencyDegree_pos_of_neZero`, `Subalgebra.loewySubmodule_nilpotencyDegree_eq_bot`,
  `Subalgebra.jacobson_pow_nilpotencyDegree_eq_bot`, `Subalgebra.loewySubmodule_ne_bot_of_lt`,
  `Subalgebra.loewySubmodule_strictAnti_of_le`, `Subalgebra.nilpotencyDegree_eq_iff`.
- `Subalgebra.loewySig`, `Subalgebra.one_le_loewySig`, `Subalgebra.sum_loewySig_eq`,
  `Subalgebra.finrank_complement_eq_loewySig`, `Subalgebra.finrank_eq_loewySig_of_isCompl`,
  `Subalgebra.isInternal_of_loewy_complements`,
  `Subalgebra.loewySubmodule_map_algEquivOfLinearEquiv`,
  `Subalgebra.nilpotencyDegree_map_algEquivOfLinearEquiv`,
  `Subalgebra.loewySig_map_algEquivOfLinearEquiv`.
- `Matrix.blockOfSig`, `Matrix.blockOfSig_blockIndexEquiv`, `Matrix.IsLowerBlockTriangularBySig`,
  `Matrix.isLowerBlockTriangularBySig_iff`, `Matrix.IsStrictlyLowerBlockTriangularBySig`,
  `Matrix.isStrictlyLowerBlockTriangularBySig_iff`,
  `Matrix.pow_eq_zero_of_isStrictlyLowerBlockTriangularBySig`, `Matrix.socleBlockSubmodule`,
  `Matrix.mem_socleBlockSubmodule_iff`, `Matrix.finrank_socleBlockSubmodule`,
  `Matrix.mul_eq_zero_of_mem_socleBlockSubmodule`,
  `Matrix.mul_eq_zero_of_isStrictlyLowerBlockTriangularBySig`.
- `Subalgebra.IsInLoewyForm`, `Subalgebra.isInLoewyForm_iff`,
  `Subalgebra.exists_linearEquiv_isInLoewyForm`,
  `Subalgebra.exists_linearEquiv_isInLoewyForm_of_bijective`,
  `Subalgebra.exists_linearEquiv_isInLoewyForm_of_isAlgClosed`,
  `Subalgebra.socleBlockSubmodule_le_map_jacobson`,
  `Subalgebra.socleBlockSubmodule_le_map_jacobson_of_isAlgClosed`,
  `Subalgebra.exists_loewyForm_decomposition`,
  `Subalgebra.exists_loewyForm_decomposition_of_isAlgClosed`,
  `Subalgebra.fin_one_top_loewy_boundary`, `Subalgebra.fin_two_lower_loewy_witness`.

## Source correspondence

Corresponds to `Stack_simplified.tex` (`arXiv:2605.01387v4`):
- Lines 283--306 (Definition, Loewy signature): `Subalgebra.loewySubmodule`,
  `Subalgebra.nilpotencyDegree`, `Subalgebra.loewySig`,
  `Subalgebra.finrank_complement_eq_loewySig`, conjugation invariance.
- Lines 308--327 (Loewy form): `Matrix.IsLowerBlockTriangularBySig`,
  `Matrix.IsStrictlyLowerBlockTriangularBySig`, `Subalgebra.IsInLoewyForm`,
  `Subalgebra.exists_linearEquiv_isInLoewyForm`.
- Lines 330--370 (Proposition, Full bottom-left block):
  `Matrix.socleBlockSubmodule`, `Subalgebra.socleBlockSubmodule_le_map_jacobson`,
  `Subalgebra.exists_loewyForm_decomposition`.
-/

@[expose] public section

namespace Papers.arxiv_2605_01387

open _root_.Subalgebra _root_.Matrix _root_.IsLocalRing
open scoped Matrix

/-! ### 1. Intrinsic Loewy Filtration and Invariants -/

namespace Subalgebra

section LoewyFiltration

variable {K : Type*} [Field K] {n : ℕ}

/-- The `k`-th Loewy submodule $J^k K^n$ of `Fin n → K` associated with `A ≤ M_n(K)`. -/
def loewySubmodule (A : Subalgebra K (Matrix (Fin n) (Fin n) K)) : ℕ → Submodule K (Fin n → K)
  | 0 => ⊤
  | k + 1 => Submodule.span K
      { (R : Matrix (Fin n) (Fin n) K) *ᵥ v | (R ∈ Ring.jacobson A) (v ∈ loewySubmodule A k) }

@[simp]
theorem loewySubmodule_zero (A : Subalgebra K (Matrix (Fin n) (Fin n) K)) :
    loewySubmodule A 0 = ⊤ := rfl

theorem loewySubmodule_succ (A : Subalgebra K (Matrix (Fin n) (Fin n) K)) (k : ℕ) :
    loewySubmodule A (k + 1) = Submodule.span K
      { (R : Matrix (Fin n) (Fin n) K) *ᵥ v |
        (R ∈ Ring.jacobson A) (v ∈ loewySubmodule A k) } := rfl

/-- For `R ∈ Ring.jacobson A` and `v ∈ loewySubmodule A k`, `R *ᵥ v ∈ loewySubmodule A (k + 1)`. -/
theorem mulVec_mem_loewySubmodule_succ (A : Subalgebra K (Matrix (Fin n) (Fin n) K))
    {k : ℕ} {R : A} (hR : R ∈ Ring.jacobson A) {v : Fin n → K} (hv : v ∈ loewySubmodule A k) :
    (R : Matrix (Fin n) (Fin n) K) *ᵥ v ∈ loewySubmodule A (k + 1) :=
  Submodule.subset_span ⟨R, hR, v, hv, rfl⟩

/-- Each Loewy submodule is contained in the previous one. -/
theorem loewySubmodule_succ_le (A : Subalgebra K (Matrix (Fin n) (Fin n) K)) (k : ℕ) :
    loewySubmodule A (k + 1) ≤ loewySubmodule A k := by
  induction k with
  | zero => exact le_top
  | succ k ih =>
      rw [loewySubmodule_succ, Submodule.span_le]
      rintro _ ⟨R, hR, v, hv, rfl⟩
      exact mulVec_mem_loewySubmodule_succ A hR (ih hv)

/-- The Loewy filtration is antitone in `k`. -/
theorem loewySubmodule_antitone (A : Subalgebra K (Matrix (Fin n) (Fin n) K)) :
    Antitone (loewySubmodule A) := antitone_nat_of_succ_le (loewySubmodule_succ_le A)

theorem mem_loewySubmodule_succ_iff (A : Subalgebra K (Matrix (Fin n) (Fin n) K))
    (k : ℕ) (w : Fin n → K) :
    w ∈ loewySubmodule A (k + 1) ↔
      ∃ (m : ℕ) (R : Fin m → A) (v : Fin m → Fin n → K), (∀ i, R i ∈ Ring.jacobson A) ∧
        (∀ i, v i ∈ loewySubmodule A k) ∧ ∑ i, (R i : Matrix (Fin n) (Fin n) K) *ᵥ v i = w := by
  refine ⟨fun hw ↦ ?_, fun ⟨m, R, v, hR, hv, hsum⟩ ↦
    hsum ▸ Submodule.sum_mem _ fun i _ ↦ mulVec_mem_loewySubmodule_succ A (hR i) (hv i)⟩
  rw [loewySubmodule_succ] at hw
  induction hw using Submodule.span_induction with
  | mem _ hx => rcases hx with ⟨R, hR, v, hv, rfl⟩; exact ⟨1, fun _ ↦ R, fun _ ↦ v,
      fun _ ↦ hR, fun _ ↦ hv, by simp⟩
  | zero => exact ⟨0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, by simp⟩
  | add _ _ _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨m₁, R₁, v₁, hR₁, hv₁, rfl⟩; rcases ih₂ with ⟨m₂, R₂, v₂, hR₂, hv₂, rfl⟩
      exact ⟨m₁ + m₂, Fin.addCases R₁ R₂, Fin.addCases v₁ v₂,
        Fin.addCases (fun j ↦ by simpa using hR₁ j) (fun j ↦ by simpa using hR₂ j),
        Fin.addCases (fun j ↦ by simpa using hv₁ j) (fun j ↦ by simpa using hv₂ j),
        by rw [Fin.sum_univ_add]; simp⟩
  | smul c _ _ ih =>
      rcases ih with ⟨m, R, v, hR, hv, rfl⟩
      refine ⟨m, fun i ↦ c • R i, v, fun i ↦ ?_, hv, ?_⟩
      · dsimp only; rw [Algebra.smul_def]; exact Ideal.mul_mem_left _ _ (hR i)
      · rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        change ((c • R i : A) : Matrix (Fin n) (Fin n) K) *ᵥ v i =
          c • ((R i : Matrix (Fin n) (Fin n) K) *ᵥ v i)
        rw [SetLike.val_smul, Matrix.smul_mulVec]

/-- The `k`-th Loewy submodule equals the span of `R *ᵥ v` for `R ∈ (Ring.jacobson A) ^ k`. -/
theorem loewySubmodule_eq_span_jacobson_pow (A : Subalgebra K (Matrix (Fin n) (Fin n) K)) (k : ℕ) :
    loewySubmodule A k = Submodule.span K
      { (R : Matrix (Fin n) (Fin n) K) *ᵥ v | (R ∈ Ring.jacobson A ^ k) (v : Fin n → K) } := by
  induction k with
  | zero =>
      rw [loewySubmodule_zero, eq_comm, Submodule.eq_top_iff']
      exact fun v ↦ Submodule.subset_span
        ⟨1, by rw [Submodule.pow_zero, Ideal.one_eq_top]; trivial, v, by simp⟩
  | succ k ih =>
      refine le_antisymm ?_ ?_
      · rw [loewySubmodule_succ, Submodule.span_le]; rintro _ ⟨R, hR, v, hv, rfl⟩; rw [ih] at hv
        induction hv using Submodule.span_induction with
        | mem _ hxv =>
            rcases hxv with ⟨S, hS, u, rfl⟩
            rw [Matrix.mulVec_mulVec, ← Subalgebra.coe_mul]
            refine Submodule.subset_span ⟨R * S, ?_, u, rfl⟩
            rw [show k + 1 = 1 + k by omega, Ideal.IsTwoSided.pow_add, Submodule.pow_one]
            exact Ideal.mul_mem_mul hR hS
        | zero => simp
        | add _ _ _ _ hx hy => rw [Matrix.mulVec_add]; exact Submodule.add_mem _ hx hy
        | smul c _ _ hx => rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ c hx
      · rw [Submodule.span_le]; rintro _ ⟨T, hT, u, rfl⟩
        rw [show k + 1 = 1 + k by omega, Ideal.IsTwoSided.pow_add, Submodule.pow_one] at hT
        refine Submodule.mul_induction_on hT ?_ ?_
        · intro r hr s hs
          change ((r * s : A) : Matrix (Fin n) (Fin n) K) *ᵥ u ∈ loewySubmodule A (k + 1)
          rw [Subalgebra.coe_mul, ← Matrix.mulVec_mulVec]
          exact mulVec_mem_loewySubmodule_succ A hr (ih ▸ Submodule.subset_span ⟨s, hs, u, rfl⟩)
        · intro x y hx hy
          change ((x + y : A) : Matrix (Fin n) (Fin n) K) *ᵥ u ∈ loewySubmodule A (k + 1)
          rw [Subalgebra.coe_add, Matrix.add_mulVec]; exact Submodule.add_mem _ hx hy

theorem loewySubmodule_eq_bot_iff_jacobson_pow_eq_bot
    (A : Subalgebra K (Matrix (Fin n) (Fin n) K)) (k : ℕ) :
    loewySubmodule A k = ⊥ ↔ Ring.jacobson A ^ k = ⊥ := by
  rw [loewySubmodule_eq_span_jacobson_pow, Submodule.span_eq_bot]
  refine ⟨fun h ↦ eq_bot_iff.mpr fun R hR ↦ (Submodule.mem_bot _).mpr (Subtype.ext (by
      ext i j
      simpa [Matrix.mulVec_single_one] using congrFun (h _ ⟨R, hR, Pi.single j 1, rfl⟩) i)),
    fun h _ ⟨R, hR, v, hv⟩ ↦ by rw [h, Submodule.mem_bot] at hR; simp [← hv, hR]⟩

private lemma exists_loewySubmodule_eq_bot (A : Subalgebra K (Matrix (Fin n) (Fin n) K)) :
    ∃ k : ℕ, loewySubmodule A k = ⊥ := by
  have hArt : IsArtinianRing A := Subalgebra.isArtinianRing A
  obtain ⟨k, hk⟩ := IsArtinianRing.isNilpotent_jacobson A
  exact ⟨k, (loewySubmodule_eq_bot_iff_jacobson_pow_eq_bot A k).mpr
    (by simpa only [Ideal.zero_eq_bot] using hk)⟩

/-- The nilpotency degree of `A ≤ M_n(K)`: the least `k` with `loewySubmodule A k = ⊥`. -/
noncomputable def nilpotencyDegree (A : Subalgebra K (Matrix (Fin n) (Fin n) K)) : ℕ := by
  classical exact if h : ∃ k : ℕ, loewySubmodule A k = ⊥ then Nat.find h else 0

theorem nilpotencyDegree_def (A : Subalgebra K (Matrix (Fin n) (Fin n) K)) :
    nilpotencyDegree A =
      by classical exact if h : ∃ k : ℕ, loewySubmodule A k = ⊥ then Nat.find h else 0 := rfl

/-- At `nilpotencyDegree A`, the Loewy filtration reaches `⊥`. -/
theorem loewySubmodule_nilpotencyDegree_eq_bot (A : Subalgebra K (Matrix (Fin n) (Fin n) K)) :
    loewySubmodule A (nilpotencyDegree A) = ⊥ := by
  classical
  have h := exists_loewySubmodule_eq_bot A
  rw [nilpotencyDegree_def, dite_eq_left h]; exact Nat.find_spec h

/-- `(Ring.jacobson A) ^ (nilpotencyDegree A) = ⊥`. -/
theorem jacobson_pow_nilpotencyDegree_eq_bot (A : Subalgebra K (Matrix (Fin n) (Fin n) K)) :
    Ring.jacobson A ^ nilpotencyDegree A = ⊥ :=
  (loewySubmodule_eq_bot_iff_jacobson_pow_eq_bot A _).mp (loewySubmodule_nilpotencyDegree_eq_bot A)

/-- Below `nilpotencyDegree A`, every Loewy submodule is nonzero. -/
theorem loewySubmodule_ne_bot_of_lt (A : Subalgebra K (Matrix (Fin n) (Fin n) K))
    {k : ℕ} (hk : k < nilpotencyDegree A) : loewySubmodule A k ≠ ⊥ := by
  classical
  have h := exists_loewySubmodule_eq_bot A
  rw [nilpotencyDegree_def, dite_eq_left h] at hk; exact Nat.find_min h hk

theorem nilpotencyDegree_eq_iff (A : Subalgebra K (Matrix (Fin n) (Fin n) K)) {r : ℕ} :
    nilpotencyDegree A = r ↔ loewySubmodule A r = ⊥ ∧ ∀ k < r, loewySubmodule A k ≠ ⊥ := by
  classical
  have h := exists_loewySubmodule_eq_bot A
  rw [nilpotencyDegree_def, dite_eq_left h]; exact Nat.find_eq_iff h

theorem nilpotencyDegree_eq_succ_iff (A : Subalgebra K (Matrix (Fin n) (Fin n) K)) {r : ℕ} :
    nilpotencyDegree A = r + 1 ↔ loewySubmodule A (r + 1) = ⊥ ∧ loewySubmodule A r ≠ ⊥ := by
  rw [nilpotencyDegree_eq_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2 r (Nat.lt_succ_self r)⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun k hk hbot ↦
    h2 (eq_bot_iff.mpr (hbot ▸ loewySubmodule_antitone A (Nat.lt_succ_iff.mp hk)))⟩⟩

/-- For `0 < n`, any matrix subalgebra `A ≤ M_n(K)` has positive nilpotency degree. -/
theorem nilpotencyDegree_pos (A : Subalgebra K (Matrix (Fin n) (Fin n) K)) (hn : 0 < n) :
    0 < nilpotencyDegree A := by
  by_contra! h0
  have hbot : (⊤ : Submodule K (Fin n → K)) = ⊥ := by
    simpa [Nat.le_zero.mp h0] using loewySubmodule_nilpotencyDegree_eq_bot A
  have hnt : Nontrivial (Fin n → K) :=
    nontrivial_of_ne 0 (fun _ ↦ 1) fun h01 ↦ zero_ne_one (congrFun h01 ⟨0, hn⟩)
  exact top_ne_bot hbot

/-- For `[NeZero n]`, any matrix subalgebra `A ≤ M_n(K)` has positive nilpotency degree. -/
theorem nilpotencyDegree_pos_of_neZero (A : Subalgebra K (Matrix (Fin n) (Fin n) K)) [NeZero n] :
    0 < nilpotencyDegree A := nilpotencyDegree_pos A (NeZero.pos n)

/-- Every Loewy inclusion below `nilpotencyDegree A` is strict at one step. -/
theorem loewySubmodule_succ_lt_of_lt (A : Subalgebra K (Matrix (Fin n) (Fin n) K))
    {k : ℕ} (hk : k < nilpotencyDegree A) : loewySubmodule A (k + 1) < loewySubmodule A k := by
  refine lt_of_le_of_ne (loewySubmodule_succ_le A k) fun heq ↦ ?_
  have hstab : ∀ m : ℕ, loewySubmodule A (k + m) = loewySubmodule A k := fun m ↦ by
    induction m with
    | zero => rfl
    | succ m ih => rw [← add_assoc, loewySubmodule_succ, ih]; exact heq
  have hbot : loewySubmodule A (k + nilpotencyDegree A) = ⊥ := eq_bot_iff.mpr
    ((loewySubmodule_antitone A (Nat.le_add_left _ _)).trans
      (loewySubmodule_nilpotencyDegree_eq_bot A).le)
  exact loewySubmodule_ne_bot_of_lt A hk ((hstab (nilpotencyDegree A)).symm.trans hbot)

/-- The Loewy filtration is strictly antitone up to `nilpotencyDegree A`. -/
theorem loewySubmodule_strictAnti_of_le (A : Subalgebra K (Matrix (Fin n) (Fin n) K))
    {i j : ℕ} (hij : i < j) (hj : j ≤ nilpotencyDegree A) :
    loewySubmodule A j < loewySubmodule A i :=
  (loewySubmodule_antitone A hij).trans_lt (loewySubmodule_succ_lt_of_lt A (hij.trans_le hj))

/-- The Loewy signature $(n_1, \dots, n_r)$ of `A ≤ M_n(K)`. -/
noncomputable def loewySig (A : Subalgebra K (Matrix (Fin n) (Fin n) K)) :
    Fin (nilpotencyDegree A) → ℕ := fun i ↦ Module.finrank K
  (loewySubmodule A i.1 ⧸ (loewySubmodule A (i.1 + 1)).comap (loewySubmodule A i.1).subtype)

theorem loewySig_def (A : Subalgebra K (Matrix (Fin n) (Fin n) K)) (i : Fin (nilpotencyDegree A)) :
    loewySig A i = Module.finrank K (loewySubmodule A i.1 ⧸
      (loewySubmodule A (i.1 + 1)).comap (loewySubmodule A i.1).subtype) := rfl

private lemma finrank_loewySubmodule_step (A : Subalgebra K (Matrix (Fin n) (Fin n) K)) (k : ℕ) :
    Module.finrank K (loewySubmodule A k ⧸
        (loewySubmodule A (k + 1)).comap (loewySubmodule A k).subtype) +
      Module.finrank K (loewySubmodule A (k + 1)) = Module.finrank K (loewySubmodule A k) := by
  have hsub := (Submodule.comapSubtypeEquivOfLe (loewySubmodule_succ_le A k)).finrank_eq
  have hq := Submodule.finrank_quotient_add_finrank
    ((loewySubmodule A (k + 1)).comap (loewySubmodule A k).subtype)
  omega

/-- Every entry of the Loewy signature is at least `1`. -/
theorem one_le_loewySig (A : Subalgebra K (Matrix (Fin n) (Fin n) K))
    (i : Fin (nilpotencyDegree A)) : 1 ≤ loewySig A i := by
  have hlt := loewySubmodule_succ_lt_of_lt A i.isLt
  have hne : (loewySubmodule A (i.1 + 1)).comap (loewySubmodule A i.1).subtype ≠ ⊤ :=
    fun htop ↦ hlt.not_ge (Submodule.comap_subtype_eq_top.mp htop)
  exact Module.finrank_pos_iff.mpr (Submodule.Quotient.nontrivial_iff.mpr hne)

/-- The sum of the Loewy signature entries equals the ambient matrix size `n`. -/
theorem sum_loewySig_eq (A : Subalgebra K (Matrix (Fin n) (Fin n) K)) :
    ∑ i : Fin (nilpotencyDegree A), loewySig A i = n := by
  have hpartial : ∀ k ≤ nilpotencyDegree A,
      (∑ i : Fin k, Module.finrank K (loewySubmodule A i.1 ⧸
        (loewySubmodule A (i.1 + 1)).comap (loewySubmodule A i.1).subtype)) +
      Module.finrank K (loewySubmodule A k) = n := fun k hk ↦ by
    induction k with
    | zero => rw [Fin.sum_univ_zero, zero_add, loewySubmodule_zero, _root_.finrank_top,
        Module.finrank_fin_fun]
    | succ k ih =>
        rw [Fin.sum_univ_castSucc]
        have hstep := finrank_loewySubmodule_step A k
        have ih' := ih (Nat.le_of_succ_le hk)
        simp only [Fin.val_castSucc, Fin.val_last]; omega
  have hfull := hpartial (nilpotencyDegree A) le_rfl
  rw [loewySubmodule_nilpotencyDegree_eq_bot A, _root_.finrank_bot, add_zero] at hfull
  exact hfull

/-- Any complement `V` to `loewySubmodule A (i.1 + 1)` inside `loewySubmodule A i.1` has
dimension `loewySig A i`. -/
theorem finrank_complement_eq_loewySig (A : Subalgebra K (Matrix (Fin n) (Fin n) K))
    (V : Submodule K (Fin n → K)) (i : Fin (nilpotencyDegree A))
    (hdisj : V ⊓ loewySubmodule A (i.1 + 1) = ⊥)
    (hsup : V ⊔ loewySubmodule A (i.1 + 1) = loewySubmodule A i.1) :
    Module.finrank K V = loewySig A i := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq V (loewySubmodule A (i.1 + 1))
  rw [hsup, hdisj, _root_.finrank_bot, add_zero] at h1
  have hstep := finrank_loewySubmodule_step A i.1
  rw [loewySig_def]; omega

/-- Any complement inside `loewySubmodule A i.1` to `(loewySubmodule A (i.1 + 1)).comap ...`
has dimension `loewySig A i`. -/
theorem finrank_eq_loewySig_of_isCompl (A : Subalgebra K (Matrix (Fin n) (Fin n) K))
    (i : Fin (nilpotencyDegree A)) (V : Submodule K (loewySubmodule A i.1))
    (hV : IsCompl V ((loewySubmodule A (i.1 + 1)).comap (loewySubmodule A i.1).subtype)) :
    Module.finrank K V = loewySig A i :=
  (Submodule.quotientEquivOfIsCompl _ _ hV.symm).symm.finrank_eq

/-- Any family of complements `V i` satisfying $J^{i-1} K^n = V_i \oplus J^i K^n$ gives an
internal direct sum decomposition $K^n = \bigoplus_i V_i$. -/
theorem isInternal_of_loewy_complements (A : Subalgebra K (Matrix (Fin n) (Fin n) K))
    (V : Fin (nilpotencyDegree A) → Submodule K (Fin n → K))
    (hdisj : ∀ i, V i ⊓ loewySubmodule A (i.1 + 1) = ⊥)
    (hsup : ∀ i, V i ⊔ loewySubmodule A (i.1 + 1) = loewySubmodule A i.1) :
    DirectSum.IsInternal V := by
  have hV_le : ∀ i, V i ≤ loewySubmodule A i.1 := fun i ↦ le_sup_left.trans (hsup i).le
  have hspan : ⨆ i, V i = ⊤ := eq_top_iff.mpr <| by
    have hdown : ∀ m ≤ nilpotencyDegree A,
        loewySubmodule A (nilpotencyDegree A - m) ≤ ⨆ i, V i := fun m hm ↦ by
      induction m with
      | zero => rw [Nat.sub_zero, loewySubmodule_nilpotencyDegree_eq_bot]; exact bot_le
      | succ m ih =>
          have hk : nilpotencyDegree A - (m + 1) < nilpotencyDegree A := by omega
          have hsub : nilpotencyDegree A - m = nilpotencyDegree A - (m + 1) + 1 := by omega
          rw [← hsup ⟨nilpotencyDegree A - (m + 1), hk⟩]
          exact sup_le (le_iSup V ⟨nilpotencyDegree A - (m + 1), hk⟩)
            (hsub ▸ ih (Nat.le_of_succ_le hm))
    simpa [loewySubmodule_zero] using hdown (nilpotencyDegree A) le_rfl
  have hindep : iSupIndep V := by
    rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
    intro s v hv hvsum i hi; classical
    let w : Fin (nilpotencyDegree A) → Fin n → K := fun j ↦ if j ∈ s then v j else 0
    have hw_mem : ∀ j, w j ∈ V j := fun j ↦ by by_cases hj : j ∈ s <;> simp [w, hj, hv]
    have hw_sum : ∑ j, w j = 0 := by
      dsimp only [w]; rw [Finset.sum_ite_mem, Finset.univ_inter]; exact hvsum
    have hw_zero : ∀ k : ℕ, ∀ j : Fin (nilpotencyDegree A), j.1 = k → w j = 0 := fun k ↦ by
      induction k using Nat.strong_induction_on with
      | ind k ih =>
          rintro j rfl
          have hpart : ∑ l, w l =
              w j + ∑ l ∈ Finset.univ.filter (fun l : Fin (nilpotencyDegree A) ↦ j.1 < l.1),
                w l := by
            rw [← Finset.add_sum_erase Finset.univ w (Finset.mem_univ j)]; congr 1
            symm; refine Finset.sum_subset (fun l hl ↦ ?_) (fun l hl hnot ↦ ?_)
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
              exact Finset.mem_erase.mpr ⟨Fin.ne_of_gt hl, Finset.mem_univ l⟩
            · simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter,
                true_and] at hl hnot
              exact ih l.1 (lt_of_le_of_ne (not_lt.mp hnot) (mt Fin.ext hl)) l rfl
          rw [hw_sum] at hpart
          have hmem_succ : w j ∈ loewySubmodule A (j.1 + 1) := by
            rw [eq_neg_of_add_eq_zero_left hpart.symm]
            refine Submodule.neg_mem _ (Submodule.sum_mem _ fun l hl ↦ ?_)
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
            exact loewySubmodule_antitone A (Nat.succ_le_of_lt hl) (hV_le l (hw_mem l))
          exact (Submodule.mem_bot K).mp (hdisj j ▸ ⟨hw_mem j, hmem_succ⟩)
    simpa [w, hi] using hw_zero i.1 i rfl
  exact DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hindep hspan

section ConjugationInvariance

variable {m : ℕ}

private lemma mem_jacobson_map_algEquivOfLinearEquiv_iff
    (A : Subalgebra K (Matrix (Fin n) (Fin n) K)) (e : (Fin n → K) ≃ₗ[K] (Fin m → K)) (R : A) :
    (Matrix.algEquivOfLinearEquiv e).subalgebraMap A R ∈
        Ring.jacobson (A.map (Matrix.algEquivOfLinearEquiv e).toAlgHom) ↔ R ∈ Ring.jacobson A := by
  let φ := (Matrix.algEquivOfLinearEquiv e).subalgebraMap A
  have : RingHomSurjective φ.toRingHom := ⟨φ.surjective⟩
  have hker : RingHom.ker φ.toRingHom ≤ Ring.jacobson A := fun x hx ↦ by
    have hx0 : x = 0 := φ.injective (by simpa [RingHom.mem_ker] using hx)
    rw [hx0]; exact (Ring.jacobson A).zero_mem
  have hmap := Ring.map_jacobson_of_ker_le (f := φ.toRingHom) hker
  rw [← hmap]
  exact ⟨fun ⟨x, hx, hxe⟩ ↦ (φ.injective hxe) ▸ hx, fun hR ↦ Submodule.mem_map_of_mem hR⟩

/-- Conjugating `A` by `Matrix.algEquivOfLinearEquiv e` transports each Loewy submodule via `e`. -/
theorem loewySubmodule_map_algEquivOfLinearEquiv
    (A : Subalgebra K (Matrix (Fin n) (Fin n) K)) (e : (Fin n → K) ≃ₗ[K] (Fin m → K)) (k : ℕ) :
    loewySubmodule (A.map (Matrix.algEquivOfLinearEquiv e).toAlgHom) k =
      (loewySubmodule A k).map e.toLinearMap := by
  let φ := (Matrix.algEquivOfLinearEquiv e).subalgebraMap A
  induction k with
  | zero => simp [loewySubmodule_zero, Submodule.map_top, LinearMap.range_eq_top.mpr e.surjective]
  | succ k ih =>
      rw [loewySubmodule_succ, loewySubmodule_succ, Submodule.map_span]
      congr 1; ext w; constructor
      · rintro ⟨S, hS, u, hu, rfl⟩; obtain ⟨R, rfl⟩ := φ.surjective S
        rw [mem_jacobson_map_algEquivOfLinearEquiv_iff] at hS
        rw [ih, Submodule.mem_map] at hu; rcases hu with ⟨v, hv, rfl⟩
        exact ⟨_, ⟨R, hS, v, hv, rfl⟩, (Matrix.algEquivOfLinearEquiv_mulVec e _ v).symm⟩
      · rintro ⟨_, ⟨R, hR, v, hv, rfl⟩, rfl⟩
        exact ⟨φ R, (mem_jacobson_map_algEquivOfLinearEquiv_iff A e R).mpr hR,
          e v, ih ▸ Submodule.mem_map_of_mem hv, Matrix.algEquivOfLinearEquiv_mulVec e _ v⟩

/-- The nilpotency degree is invariant under conjugation by `Matrix.algEquivOfLinearEquiv e`. -/
theorem nilpotencyDegree_map_algEquivOfLinearEquiv
    (A : Subalgebra K (Matrix (Fin n) (Fin n) K)) (e : (Fin n → K) ≃ₗ[K] (Fin m → K)) :
    nilpotencyDegree (A.map (Matrix.algEquivOfLinearEquiv e).toAlgHom) = nilpotencyDegree A := by
  rw [nilpotencyDegree_eq_iff]; refine ⟨?_, fun k hk hbot ↦ ?_⟩
  · rw [loewySubmodule_map_algEquivOfLinearEquiv, loewySubmodule_nilpotencyDegree_eq_bot,
      Submodule.map_bot]
  · rw [loewySubmodule_map_algEquivOfLinearEquiv] at hbot
    exact loewySubmodule_ne_bot_of_lt A hk
      (Submodule.map_injective_of_injective e.injective (by simpa using hbot))

/-- **Uniqueness of the Loewy signature under basis change.** Conjugating `A` by
`Matrix.algEquivOfLinearEquiv e` preserves the Loewy signature entrywise. -/
theorem loewySig_map_algEquivOfLinearEquiv
    (A : Subalgebra K (Matrix (Fin n) (Fin n) K)) (e : (Fin n → K) ≃ₗ[K] (Fin m → K))
    (i : Fin (nilpotencyDegree (A.map (Matrix.algEquivOfLinearEquiv e).toAlgHom))) :
    loewySig (A.map (Matrix.algEquivOfLinearEquiv e).toAlgHom) i =
      loewySig A (i.cast (nilpotencyDegree_map_algEquivOfLinearEquiv A e)) := by
  have hf (k : ℕ) : Module.finrank K
      (loewySubmodule (A.map (Matrix.algEquivOfLinearEquiv e).toAlgHom) k) =
      Module.finrank K (loewySubmodule A k) := by
    rw [loewySubmodule_map_algEquivOfLinearEquiv]
    exact (e.submoduleMap (loewySubmodule A k)).symm.finrank_eq
  have h1 : Subalgebra.loewySig (A.map (Matrix.algEquivOfLinearEquiv e).toAlgHom) i +
      Module.finrank K (Subalgebra.loewySubmodule A (i.1 + 1)) =
      Module.finrank K (Subalgebra.loewySubmodule A i.1) := by
    have hs := finrank_loewySubmodule_step (A.map (Matrix.algEquivOfLinearEquiv e).toAlgHom) i.1
    rw [hf (i.1 + 1), hf i.1] at hs; exact hs
  have h2 : Subalgebra.loewySig A (i.cast (nilpotencyDegree_map_algEquivOfLinearEquiv A e)) +
      Module.finrank K (Subalgebra.loewySubmodule A (i.1 + 1)) =
      Module.finrank K (Subalgebra.loewySubmodule A i.1) := finrank_loewySubmodule_step A i.1
  exact Nat.add_right_cancel (h1.trans h2.symm)

end ConjugationInvariance

end LoewyFiltration

end Subalgebra

/-! ### 2. Block-Partition Loewy Triangularity and Socle Block -/

namespace Matrix

section BlockTriangularBySig

variable {r : ℕ}

/-- Maps a coordinate `x : Fin (∑ i, sig i)` to its block index in `Fin r`. -/
def blockOfSig (sig : Fin r → ℕ) (x : Fin (∑ i, sig i)) : Fin r :=
  ((BlockScalar.blockIndexEquiv sig).symm x).1

theorem blockOfSig_def (sig : Fin r → ℕ) (x : Fin (∑ i, sig i)) :
    blockOfSig sig x = ((BlockScalar.blockIndexEquiv sig).symm x).1 := rfl

@[simp, grind =]
theorem blockOfSig_blockIndexEquiv (sig : Fin r → ℕ) (x : Σ i : Fin r, Fin (sig i)) :
    blockOfSig sig (BlockScalar.blockIndexEquiv sig x) = x.1 := by simp [blockOfSig_def]

section Zero

variable {R : Type*} [Zero R] {sig : Fin r → ℕ}
  {M N : Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) R}

/-- Lower block triangularity with respect to `sig`. -/
def IsLowerBlockTriangularBySig (sig : Fin r → ℕ)
    (M : Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) R) : Prop :=
  M.BlockTriangular (OrderDual.toDual ∘ blockOfSig sig)

theorem isLowerBlockTriangularBySig_def (sig : Fin r → ℕ)
    (M : Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) R) :
    IsLowerBlockTriangularBySig sig M = M.BlockTriangular (OrderDual.toDual ∘ blockOfSig sig) := rfl

@[simp, grind =]
theorem isLowerBlockTriangularBySig_iff :
    IsLowerBlockTriangularBySig sig M ↔
      ∀ ⦃i j : Fin (∑ k, sig k)⦄, blockOfSig sig i < blockOfSig sig j → M i j = 0 := Iff.rfl

/-- Strict lower block triangularity with respect to `sig`. -/
def IsStrictlyLowerBlockTriangularBySig (sig : Fin r → ℕ)
    (M : Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) R) : Prop :=
  M.IsStrictlyBlockTriangular (OrderDual.toDual ∘ blockOfSig sig)

theorem isStrictlyLowerBlockTriangularBySig_def (sig : Fin r → ℕ)
    (M : Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) R) :
    IsStrictlyLowerBlockTriangularBySig sig M =
      M.IsStrictlyBlockTriangular (OrderDual.toDual ∘ blockOfSig sig) := rfl

@[simp, grind =]
theorem isStrictlyLowerBlockTriangularBySig_iff :
    IsStrictlyLowerBlockTriangularBySig sig M ↔
      ∀ ⦃i j : Fin (∑ k, sig k)⦄, blockOfSig sig i ≤ blockOfSig sig j → M i j = 0 := by
  rw [isStrictlyLowerBlockTriangularBySig_def, isStrictlyBlockTriangular_iff]
  simp [OrderDual.toDual_lt_toDual]

/-- Every strictly lower block-triangular matrix is lower block-triangular. -/
theorem IsStrictlyLowerBlockTriangularBySig.isLowerBlockTriangularBySig
    (hM : IsStrictlyLowerBlockTriangularBySig sig M) : IsLowerBlockTriangularBySig sig M :=
  IsStrictlyBlockTriangular.blockTriangular hM

/-- Every nonzero entry of a strictly lower block-triangular matrix has
`blockOfSig sig j < blockOfSig sig i`. -/
theorem IsStrictlyLowerBlockTriangularBySig.lt_of_ne_zero
    (hM : IsStrictlyLowerBlockTriangularBySig sig M) {i j : Fin (∑ k, sig k)} (hne : M i j ≠ 0) :
    blockOfSig sig j < blockOfSig sig i := IsStrictlyBlockTriangular.lt_of_ne_zero hM hne

/-- The zero matrix is lower block triangular for `sig`. -/
theorem isLowerBlockTriangularBySig_zero (sig : Fin r → ℕ) :
    IsLowerBlockTriangularBySig sig (0 : Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) R) :=
  blockTriangular_zero

/-- The zero matrix is strictly lower block triangular for `sig`. -/
theorem isStrictlyLowerBlockTriangularBySig_zero (sig : Fin r → ℕ) :
    IsStrictlyLowerBlockTriangularBySig sig
      (0 : Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) R) := isStrictlyBlockTriangular_zero _

/-- Diagonal matrices are lower block triangular for `sig`. -/
theorem isLowerBlockTriangularBySig_diagonal (sig : Fin r → ℕ) (d : Fin (∑ i, sig i) → R) :
    IsLowerBlockTriangularBySig sig (diagonal d) := blockTriangular_diagonal d

end Zero

/-- The identity matrix is lower block triangular for `sig`. -/
theorem isLowerBlockTriangularBySig_one {R : Type*} [Zero R] [One R] (sig : Fin r → ℕ) :
    IsLowerBlockTriangularBySig sig (1 : Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) R) :=
  blockTriangular_one

/-- Lower block-triangular matrices are closed under negation. -/
protected theorem IsLowerBlockTriangularBySig.neg {R : Type*} [NegZeroClass R] {sig : Fin r → ℕ}
    {M : Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) R}
    (hM : IsLowerBlockTriangularBySig sig M) : IsLowerBlockTriangularBySig sig (-M) :=
  BlockTriangular.neg hM

/-- Lower block-triangular matrices are closed under addition. -/
protected theorem IsLowerBlockTriangularBySig.add {R : Type*} [AddZeroClass R] {sig : Fin r → ℕ}
    {M N : Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) R}
    (hM : IsLowerBlockTriangularBySig sig M) (hN : IsLowerBlockTriangularBySig sig N) :
    IsLowerBlockTriangularBySig sig (M + N) := BlockTriangular.add hM hN

/-- Lower block-triangular matrices are closed under subtraction. -/
protected theorem IsLowerBlockTriangularBySig.sub {R : Type*} [SubNegZeroMonoid R]
    {sig : Fin r → ℕ} {M N : Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) R}
    (hM : IsLowerBlockTriangularBySig sig M) (hN : IsLowerBlockTriangularBySig sig N) :
    IsLowerBlockTriangularBySig sig (M - N) := BlockTriangular.sub hM hN

/-- Lower block-triangular matrices are closed under scalar multiplication. -/
protected theorem IsLowerBlockTriangularBySig.smul {S R : Type*} [Zero R] [SMulZeroClass S R]
    {sig : Fin r → ℕ} {M : Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) R} (c : S)
    (hM : IsLowerBlockTriangularBySig sig M) : IsLowerBlockTriangularBySig sig (c • M) :=
  fun i j hij ↦ by simp [hM hij]

/-- Lower block-triangular matrices are closed under multiplication. -/
protected theorem IsLowerBlockTriangularBySig.mul {R : Type*} [NonUnitalNonAssocSemiring R]
    {sig : Fin r → ℕ} {M N : Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) R}
    (hM : IsLowerBlockTriangularBySig sig M) (hN : IsLowerBlockTriangularBySig sig N) :
    IsLowerBlockTriangularBySig sig (M * N) := BlockTriangular.mul hM hN

/-- Lower block-triangular matrices are closed under powers. -/
protected theorem IsLowerBlockTriangularBySig.pow {R : Type*} [Semiring R] {sig : Fin r → ℕ}
    {M : Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) R}
    (hM : IsLowerBlockTriangularBySig sig M) (k : ℕ) :
    IsLowerBlockTriangularBySig sig (M ^ k) :=
  BlockTriangular.pow hM k

/-- Strictly lower block-triangular matrices are closed under negation. -/
protected theorem IsStrictlyLowerBlockTriangularBySig.neg {R : Type*} [NegZeroClass R]
    {sig : Fin r → ℕ} {M : Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) R}
    (hM : IsStrictlyLowerBlockTriangularBySig sig M) :
    IsStrictlyLowerBlockTriangularBySig sig (-M) := IsStrictlyBlockTriangular.neg hM

/-- Strictly lower block-triangular matrices are closed under addition. -/
protected theorem IsStrictlyLowerBlockTriangularBySig.add {R : Type*} [AddZeroClass R]
    {sig : Fin r → ℕ} {M N : Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) R}
    (hM : IsStrictlyLowerBlockTriangularBySig sig M)
    (hN : IsStrictlyLowerBlockTriangularBySig sig N) :
    IsStrictlyLowerBlockTriangularBySig sig (M + N) := IsStrictlyBlockTriangular.add hM hN

/-- Strictly lower block-triangular matrices are closed under subtraction. -/
protected theorem IsStrictlyLowerBlockTriangularBySig.sub {R : Type*} [SubNegZeroMonoid R]
    {sig : Fin r → ℕ} {M N : Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) R}
    (hM : IsStrictlyLowerBlockTriangularBySig sig M)
    (hN : IsStrictlyLowerBlockTriangularBySig sig N) :
    IsStrictlyLowerBlockTriangularBySig sig (M - N) := IsStrictlyBlockTriangular.sub hM hN

/-- Strictly lower block-triangular matrices are closed under scalar multiplication. -/
protected theorem IsStrictlyLowerBlockTriangularBySig.smul {S R : Type*} [Zero R]
    [SMulZeroClass S R] {sig : Fin r → ℕ} {M : Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) R}
    (c : S) (hM : IsStrictlyLowerBlockTriangularBySig sig M) :
    IsStrictlyLowerBlockTriangularBySig sig (c • M) := IsStrictlyBlockTriangular.smul c hM

/-- Strictly lower block-triangular matrices are closed under multiplication. -/
protected theorem IsStrictlyLowerBlockTriangularBySig.mul {R : Type*}
    [NonUnitalNonAssocSemiring R] {sig : Fin r → ℕ}
    {M N : Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) R}
    (hM : IsStrictlyLowerBlockTriangularBySig sig M)
    (hN : IsStrictlyLowerBlockTriangularBySig sig N) :
    IsStrictlyLowerBlockTriangularBySig sig (M * N) := IsStrictlyBlockTriangular.mul hM hN

/-- Left multiplication by a lower block-triangular matrix preserves strict lower block
triangularity. -/
theorem IsStrictlyLowerBlockTriangularBySig.mul_left {R : Type*} [NonUnitalNonAssocSemiring R]
    {sig : Fin r → ℕ} {A M : Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) R}
    (hA : IsLowerBlockTriangularBySig sig A) (hM : IsStrictlyLowerBlockTriangularBySig sig M) :
    IsStrictlyLowerBlockTriangularBySig sig (A * M) := IsStrictlyBlockTriangular.mul_left hA hM

/-- Right multiplication by a lower block-triangular matrix preserves strict lower block
triangularity. -/
theorem IsStrictlyLowerBlockTriangularBySig.mul_right {R : Type*} [NonUnitalNonAssocSemiring R]
    {sig : Fin r → ℕ} {M B : Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) R}
    (hM : IsStrictlyLowerBlockTriangularBySig sig M) (hB : IsLowerBlockTriangularBySig sig B) :
    IsStrictlyLowerBlockTriangularBySig sig (M * B) := IsStrictlyBlockTriangular.mul_right hM hB

/-- Any strictly lower block-triangular matrix with `r` blocks satisfies `M ^ r = 0`. -/
theorem pow_eq_zero_of_isStrictlyLowerBlockTriangularBySig {R : Type*} [Semiring R]
    {sig : Fin r → ℕ} {M : Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) R}
    (hM : IsStrictlyLowerBlockTriangularBySig sig M) : M ^ r = 0 := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · ext i; exact i.elim0
  · ext i j; rw [Matrix.zero_apply]; by_contra hne
    obtain ⟨c, -, -, hstep⟩ :=
      IsStrictlyBlockTriangular.exists_strictChain_of_pow_apply_ne_zero hM hr hne
    have hmono : StrictMono ((OrderDual.toDual ∘ blockOfSig sig) ∘ c) :=
      Fin.strictMono_iff_lt_succ.mpr hstep
    have hinj : Function.Injective (blockOfSig sig ∘ c) := fun _ _ hxy ↦
      hmono.injective (congrArg OrderDual.toDual hxy)
    have hle := Fintype.card_le_of_injective (blockOfSig sig ∘ c) hinj
    simp only [Fintype.card_fin] at hle; omega

end BlockTriangularBySig

section SocleBlock

variable {K : Type*} [Field K] {r : ℕ}

/-- The bottom-left socle block submodule $M_{n_r \times n_1}(K)$ inside $M_{\sum_i n_i}(K)$. -/
def socleBlockSubmodule (sig : Fin r → ℕ) :
    Submodule K (Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) K) where
  carrier := { M | ∀ i j, M i j ≠ 0 → (blockOfSig sig i).1 + 1 = r ∧ (blockOfSig sig j).1 = 0 }
  zero_mem' := fun _ _ h ↦ (h rfl).elim
  add_mem' := fun {M N} hM hN i j hne ↦ by
    by_cases hm0 : M i j = 0
    · by_cases hn0 : N i j = 0
      · exact (hne (by simp [hm0, hn0])).elim
      · exact hN i j hn0
    · exact hM i j hm0
  smul_mem' := fun c {M} hM i j hne ↦ hM i j fun h0 ↦ hne (by simp [h0])

@[simp, grind =]
theorem mem_socleBlockSubmodule_iff {sig : Fin r → ℕ}
    {M : Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) K} :
    M ∈ socleBlockSubmodule (K := K) sig ↔
      ∀ i j, M i j ≠ 0 → (blockOfSig sig i).1 + 1 = r ∧ (blockOfSig sig j).1 = 0 := Iff.rfl

theorem mem_socleBlockSubmodule_iff_of_pos (sig : Fin r → ℕ) (hr : 0 < r)
    {M : Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) K} :
    M ∈ socleBlockSubmodule (K := K) sig ↔
      ∀ i j, M i j ≠ 0 →
        blockOfSig sig i = ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ ∧ blockOfSig sig j = ⟨0, hr⟩ := by
  simp only [mem_socleBlockSubmodule_iff, Fin.ext_iff]
  refine forall₂_congr fun i j ↦ imp_congr_right fun _ ↦ and_congr ?_ Iff.rfl
  omega

/-- Linear equivalence between `Matrix.socleBlockSubmodule sig` and `M_{sig(r-1) × sig(0)}(K)`. -/
def socleBlockLinearEquiv (sig : Fin r → ℕ) (hr : 0 < r) :
    socleBlockSubmodule (K := K) sig ≃ₗ[K]
      Matrix (Fin (sig ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩)) (Fin (sig ⟨0, hr⟩)) K :=
  let firstIdx : Fin r := ⟨0, hr⟩
  let lastIdx : Fin r := ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩
  let e := BlockScalar.blockIndexEquiv sig
  { toFun := fun M ↦ Matrix.of fun a b ↦ M.1 (e ⟨lastIdx, a⟩) (e ⟨firstIdx, b⟩)
    invFun := fun B ↦
      ⟨Matrix.of fun i j ↦
          if hi : (e.symm i).1 = lastIdx then
            if hj : (e.symm j).1 = firstIdx then
              B ⟨(e.symm i).2.1, lt_of_lt_of_eq (e.symm i).2.2 (congrArg sig hi)⟩
                ⟨(e.symm j).2.1, lt_of_lt_of_eq (e.symm j).2.2 (congrArg sig hj)⟩
            else 0
          else 0,
        by
          rw [mem_socleBlockSubmodule_iff_of_pos (K := K) sig hr]
          intro i j hne; dsimp only [Matrix.of_apply] at hne
          split_ifs at hne with hi hj
          · exact ⟨hi, hj⟩
          · exact (hne rfl).elim
          · exact (hne rfl).elim⟩
    left_inv := fun M ↦ by
      ext i j; dsimp only [Matrix.of_apply]; split_ifs with hi hj
      · obtain ⟨⟨bi, ai⟩, rfl⟩ := e.surjective i; obtain ⟨⟨bj, aj⟩, rfl⟩ := e.surjective j
        simp only [Equiv.symm_apply_apply] at hi hj ⊢; subst hi; subst hj
        have hs : ∀ (k : Fin r) (x : Fin (sig k)) (hk : (e.symm (e ⟨k, x⟩)).1 = k),
            (⟨(e.symm (e ⟨k, x⟩)).2.1,
              lt_of_lt_of_eq (e.symm (e ⟨k, x⟩)).2.2 (congrArg sig hk)⟩ : Fin (sig k)) = x :=
          fun k x _ ↦ Fin.ext
            (congrArg (fun p : Σ j, Fin (sig j) ↦ p.2.1) (e.symm_apply_apply ⟨k, x⟩))
        rw [hs lastIdx ai hi, hs firstIdx aj hj]
      · by_contra hne
        exact hj ((mem_socleBlockSubmodule_iff_of_pos (K := K) sig hr).mp M.2 i j
          (Ne.symm hne)).2
      · by_contra hne
        exact hi ((mem_socleBlockSubmodule_iff_of_pos (K := K) sig hr).mp M.2 i j
          (Ne.symm hne)).1
    right_inv := fun B ↦ by
      ext a b; dsimp only [Matrix.of_apply]
      have hs1 := e.symm_apply_apply ⟨lastIdx, a⟩
      have hs2 := e.symm_apply_apply ⟨firstIdx, b⟩
      split_ifs with hi hj
      · congr 1
        · exact Fin.ext (congrArg (fun p : Σ k, Fin (sig k) ↦ p.2.1) hs1)
        · exact Fin.ext (congrArg (fun p : Σ k, Fin (sig k) ↦ p.2.1) hs2)
      · exact absurd (congrArg Sigma.fst hs2) hj
      · exact absurd (congrArg Sigma.fst hs1) hi
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }

/-- When `0 < r`, the dimension of `Matrix.socleBlockSubmodule sig` is `sig 0 * sig (r - 1)`. -/
theorem finrank_socleBlockSubmodule (sig : Fin r → ℕ) (hr : 0 < r) :
    Module.finrank K (socleBlockSubmodule (K := K) sig) =
      sig ⟨0, hr⟩ * sig ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ := by
  rw [(socleBlockLinearEquiv (K := K) sig hr).finrank_eq]
  simp [Module.finrank_matrix, mul_comm]

/-- For `2 ≤ r`, every matrix in `Matrix.socleBlockSubmodule sig` is strictly lower block
triangular. -/
theorem isStrictlyLowerBlockTriangularBySig_of_mem_socleBlockSubmodule {sig : Fin r → ℕ}
    (hr : 2 ≤ r) {S : Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) K}
    (hS : S ∈ socleBlockSubmodule (K := K) sig) :
    IsStrictlyLowerBlockTriangularBySig sig S := by
  rw [isStrictlyLowerBlockTriangularBySig_iff]; intro i j hij; by_contra hne
  obtain ⟨hi, hj⟩ := (mem_socleBlockSubmodule_iff (K := K)).mp hS i j hne
  have hle : (blockOfSig sig i).1 ≤ (blockOfSig sig j).1 := hij; omega

/-- Multiplying `S ∈ socleBlockSubmodule sig` on the right by a strictly lower block-triangular
matrix gives `0`. -/
theorem mul_eq_zero_of_mem_socleBlockSubmodule {sig : Fin r → ℕ}
    {S N : Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) K}
    (hS : S ∈ socleBlockSubmodule (K := K) sig)
    (hN : IsStrictlyLowerBlockTriangularBySig sig N) : S * N = 0 := by
  ext i j; rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  by_cases hSl : S i l = 0
  · simp [hSl]
  · have hl0 := ((mem_socleBlockSubmodule_iff (K := K)).mp hS i l hSl).2
    have hNl : N l j = 0 := (isStrictlyLowerBlockTriangularBySig_iff).mp hN
      (show (blockOfSig sig l).1 ≤ (blockOfSig sig j).1 by omega)
    simp [hNl]

/-- Multiplying a strictly lower block-triangular matrix on the right by
`S ∈ socleBlockSubmodule sig` gives `0`. -/
theorem mul_eq_zero_of_isStrictlyLowerBlockTriangularBySig {sig : Fin r → ℕ}
    {N S : Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) K}
    (hN : IsStrictlyLowerBlockTriangularBySig sig N)
    (hS : S ∈ socleBlockSubmodule (K := K) sig) : N * S = 0 := by
  ext i j; rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  by_cases hSl : S l j = 0
  · simp [hSl]
  · have hlr := ((mem_socleBlockSubmodule_iff (K := K)).mp hS l j hSl).1
    have hi_lt := (blockOfSig sig i).isLt
    have hNl : N i l = 0 := (isStrictlyLowerBlockTriangularBySig_iff).mp hN
      (show (blockOfSig sig i).1 ≤ (blockOfSig sig l).1 by omega)
    simp [hNl]

end SocleBlock

end Matrix

/-! ### 3. Loewy Form Realization and Structure Proposition -/

namespace Subalgebra

section LoewyForm

variable {K : Type*} [Field K]

/-- A matrix subalgebra `A ≤ M_{∑_i sig i}(K)` is in **Loewy form** with signature `sig`. -/
def IsInLoewyForm {r : ℕ} (sig : Fin r → ℕ)
    (A : Subalgebra K (Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) K)) : Prop :=
  (∀ i, 1 ≤ sig i) ∧ IsLocalRing A ∧
    ∃ hdeg : nilpotencyDegree A = r,
      (∀ i : Fin r, loewySig A (Fin.cast hdeg.symm i) = sig i) ∧
      (∀ R ∈ Ring.jacobson A, Matrix.IsStrictlyLowerBlockTriangularBySig sig
        (R : Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) K))

theorem isInLoewyForm_def {r : ℕ} (sig : Fin r → ℕ)
    (A : Subalgebra K (Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) K)) :
    Subalgebra.IsInLoewyForm sig A =
      ((∀ i, 1 ≤ sig i) ∧ IsLocalRing A ∧ ∃ hdeg : nilpotencyDegree A = r,
        (∀ i : Fin r, loewySig A (Fin.cast hdeg.symm i) = sig i) ∧
        (∀ R ∈ Ring.jacobson A, Matrix.IsStrictlyLowerBlockTriangularBySig sig
          (R : Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) K))) := rfl

@[simp, grind =]
theorem isInLoewyForm_iff {r : ℕ} (sig : Fin r → ℕ)
    (A : Subalgebra K (Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) K)) :
    Subalgebra.IsInLoewyForm sig A ↔
      (∀ i, 1 ≤ sig i) ∧ IsLocalRing A ∧ ∃ hdeg : nilpotencyDegree A = r,
        (∀ i : Fin r, loewySig A (Fin.cast hdeg.symm i) = sig i) ∧
        (∀ R ∈ Ring.jacobson A, Matrix.IsStrictlyLowerBlockTriangularBySig sig
          (R : Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) K)) := Iff.rfl

/-- Every block size in a Loewy-form algebra is positive. -/
theorem IsInLoewyForm.one_le_sig {r : ℕ} {sig : Fin r → ℕ}
    {A : Subalgebra K (Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) K)}
    (h : Subalgebra.IsInLoewyForm sig A) (i : Fin r) : 1 ≤ sig i := h.1 i

/-- Every Loewy-form algebra is a local ring. -/
theorem IsInLoewyForm.isLocalRing {r : ℕ} {sig : Fin r → ℕ}
    {A : Subalgebra K (Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) K)}
    (h : Subalgebra.IsInLoewyForm sig A) : IsLocalRing A := h.2.1

/-- The nilpotency degree of a Loewy-form algebra with `r` blocks equals `r`. -/
theorem IsInLoewyForm.nilpotencyDegree_eq {r : ℕ} {sig : Fin r → ℕ}
    {A : Subalgebra K (Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) K)}
    (h : Subalgebra.IsInLoewyForm sig A) : nilpotencyDegree A = r := h.2.2.choose

/-- The Loewy signature entries of a Loewy-form algebra agree with `sig`. -/
theorem IsInLoewyForm.loewySig_eq {r : ℕ} {sig : Fin r → ℕ}
    {A : Subalgebra K (Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) K)}
    (h : Subalgebra.IsInLoewyForm sig A) (i : Fin r) :
    loewySig A (Fin.cast h.nilpotencyDegree_eq.symm i) = sig i := h.2.2.choose_spec.1 i

/-- Every radical element of a Loewy-form algebra is strictly lower block triangular. -/
theorem IsInLoewyForm.isStrictlyLowerBlockTriangularBySig {r : ℕ} {sig : Fin r → ℕ}
    {A : Subalgebra K (Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) K)}
    (h : Subalgebra.IsInLoewyForm sig A) {R : A} (hR : R ∈ Ring.jacobson A) :
    Matrix.IsStrictlyLowerBlockTriangularBySig sig
      (R : Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) K) := h.2.2.choose_spec.2 R hR

section AdaptedBasis

private lemma loewySubmodule_le_iSup_from {n : ℕ} (A : Subalgebra K (Matrix (Fin n) (Fin n) K))
    (V : Fin (nilpotencyDegree A) → Submodule K (Fin n → K))
    (hsup : ∀ i, V i ⊔ loewySubmodule A (i.1 + 1) = loewySubmodule A i.1)
    {k : ℕ} (hk : k ≤ nilpotencyDegree A) :
    loewySubmodule A k ≤ ⨆ m : Fin (nilpotencyDegree A), if k ≤ m.1 then V m else ⊥ := by
  have hdown : ∀ d ≤ nilpotencyDegree A, loewySubmodule A (nilpotencyDegree A - d) ≤
      ⨆ m : Fin (nilpotencyDegree A), if nilpotencyDegree A - d ≤ m.1 then V m else ⊥ := by
    intro d hd
    induction d with
    | zero => rw [Nat.sub_zero, loewySubmodule_nilpotencyDegree_eq_bot]; exact bot_le
    | succ d ih =>
        have hk_lt : nilpotencyDegree A - (d + 1) < nilpotencyDegree A := by omega
        have hsucc : nilpotencyDegree A - d = nilpotencyDegree A - (d + 1) + 1 := by omega
        rw [← hsup ⟨nilpotencyDegree A - (d + 1), hk_lt⟩]
        refine sup_le (le_iSup_of_le ⟨nilpotencyDegree A - (d + 1), hk_lt⟩ (by simp)) ?_
        refine (hsucc ▸ ih (Nat.le_of_succ_le hd)).trans (iSup_le fun m ↦ ?_)
        split_ifs with hm
        · exact le_iSup_of_le m (by
            simp only [show nilpotencyDegree A - (d + 1) ≤ m.1 by omega, ↓reduceIte]
            exact le_rfl)
        · exact bot_le
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' hk
  have hkeq : k = nilpotencyDegree A - d := by omega
  simpa [hkeq] using hdown d (by omega)

private lemma basis_repr_eq_zero_of_mem_iSup {r n : ℕ} (sig : Fin r → ℕ)
    (V : Fin r → Submodule K (Fin n → K)) (hV_int : DirectSum.IsInternal V)
    (b : ∀ i : Fin r, Module.Basis (Fin (sig i)) K (V i))
    {k : ℕ} {w : Fin n → K} (hw : w ∈ ⨆ m : Fin r, if k ≤ m.1 then V m else ⊥)
    {i : Fin (∑ j, sig j)} (hi : (Matrix.blockOfSig sig i).1 < k) :
    ((hV_int.collectedBasis b).reindex
      (Matrix.BlockScalar.blockIndexEquiv sig)).repr w i = 0 := by
  let B₀ := hV_int.collectedBasis b
  let σ := Matrix.BlockScalar.blockIndexEquiv sig
  change B₀.repr w (σ.symm i) = 0
  induction hw using Submodule.iSup_induction' with
  | mem m x hx =>
      split_ifs at hx with hm
      · have hne : m ≠ (σ.symm i).1 := fun heq ↦ by
          have hlt : (Matrix.blockOfSig sig i).1 < k := hi
          rw [Matrix.blockOfSig_def, ← heq] at hlt; omega
        exact hV_int.collectedBasis_repr_of_mem_ne b hne hx
      · rw [Submodule.mem_bot] at hx; simp [hx]
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]

/-- **Basis realization of Loewy form.** Any local matrix subalgebra `A ≤ M_n(K)` is conjugate via
`e : (Fin n → K) ≃ₗ[K] (Fin (∑ i, loewySig A i) → K)` to Loewy form `IsInLoewyForm (loewySig A)`. -/
theorem exists_linearEquiv_isInLoewyForm {n : ℕ}
    (A : Subalgebra K (Matrix (Fin n) (Fin n) K)) [IsLocalRing A] :
    ∃ e : (Fin n → K) ≃ₗ[K] (Fin (∑ i, loewySig A i) → K),
      Subalgebra.IsInLoewyForm (loewySig A)
        (A.map (Matrix.algEquivOfLinearEquiv e).toAlgHom) := by
  let r := nilpotencyDegree A; let sig := loewySig A
  choose W hW using fun i : Fin r ↦
    Submodule.exists_isCompl ((loewySubmodule A (i.1 + 1)).comap (loewySubmodule A i.1).subtype)
  let V : Fin r → Submodule K (Fin n → K) := fun i ↦ (W i).map (loewySubmodule A i.1).subtype
  have hdisj : ∀ i, V i ⊓ loewySubmodule A (i.1 + 1) = ⊥ := fun i ↦ by
    rw [eq_bot_iff]; rintro x ⟨⟨y, hyW, rfl⟩, hx⟩
    have hy0 : y ∈ (loewySubmodule A (i.1 + 1)).comap (loewySubmodule A i.1).subtype ⊓ W i :=
      ⟨hx, hyW⟩
    rw [(hW i).disjoint.eq_bot, Submodule.mem_bot] at hy0; simp [hy0]
  have hsup : ∀ i, V i ⊔ loewySubmodule A (i.1 + 1) = loewySubmodule A i.1 := fun i ↦ by
    refine le_antisymm (sup_le (Submodule.map_subtype_le _ _) (loewySubmodule_succ_le A i.1)) ?_
    intro x hx
    have hxtop : (⟨x, hx⟩ : loewySubmodule A i.1) ∈
        (loewySubmodule A (i.1 + 1)).comap (loewySubmodule A i.1).subtype ⊔ W i :=
      (hW i).codisjoint.eq_top ▸ Submodule.mem_top
    obtain ⟨y₁, hy₁, y₂, hy₂, hy⟩ := Submodule.mem_sup.mp hxtop
    have hcoe : y₂.1 + y₁.1 = x := by rw [add_comm]; exact congrArg Subtype.val hy
    exact hcoe ▸ Submodule.add_mem_sup (Submodule.mem_map_of_mem hy₂) hy₁
  have hV_int : DirectSum.IsInternal V := isInternal_of_loewy_complements A V hdisj hsup
  let b : ∀ i : Fin r, Module.Basis (Fin (sig i)) K (V i) := fun i ↦
    (Module.finBasis K (V i)).reindex (finCongr (finrank_complement_eq_loewySig A (V i) i
      (hdisj i) (hsup i)))
  let B₀ := hV_int.collectedBasis b
  let B := B₀.reindex (Matrix.BlockScalar.blockIndexEquiv sig)
  let e : (Fin n → K) ≃ₗ[K] (Fin (∑ i, sig i) → K) := B.equivFun
  refine ⟨e, ?_⟩
  let A' := A.map (Matrix.algEquivOfLinearEquiv e).toAlgHom
  let φ := (Matrix.algEquivOfLinearEquiv e).subalgebraMap A
  have hnt' : Nontrivial A' := φ.injective.nontrivial
  have hloc : IsLocalRing A' := IsLocalRing.of_surjective' φ.toRingHom φ.surjective
  have hdeg : nilpotencyDegree A' = r := nilpotencyDegree_map_algEquivOfLinearEquiv A e
  have hsig : ∀ i : Fin r, loewySig A' (Fin.cast hdeg.symm i) = sig i := fun i ↦ by
    simpa [r, sig] using loewySig_map_algEquivOfLinearEquiv A e (Fin.cast hdeg.symm i)
  have he_single (j : Fin (∑ i, sig i)) : e.symm (Pi.single j 1) = B j := by
    apply e.injective; rw [e.apply_symm_apply]; ext z; simp [e, Pi.single_apply, eq_comm]
  have hrad : ∀ R ∈ Ring.jacobson A',
      Matrix.IsStrictlyLowerBlockTriangularBySig sig
        (R : Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) K) := by
    intro R hR; obtain ⟨R₀, rfl⟩ := φ.surjective R
    rw [mem_jacobson_map_algEquivOfLinearEquiv_iff] at hR
    rw [Matrix.isStrictlyLowerBlockTriangularBySig_iff]; intro i j hij
    have hmat : ((φ R₀ : A') : Matrix (Fin (∑ k, sig k)) (Fin (∑ k, sig k)) K) i j =
        B.repr ((R₀ : Matrix (Fin n) (Fin n) K) *ᵥ B j) i := by
      change (Matrix.algEquivOfLinearEquiv e (R₀ : Matrix (Fin n) (Fin n) K)) i j = _
      rw [Matrix.algEquivOfLinearEquiv_apply, LinearMap.toMatrix'_apply,
        LinearEquiv.conj_apply_apply, he_single, Matrix.toLin'_apply]; rfl
    rw [hmat]
    have hBj_mem : B j ∈ loewySubmodule A (Matrix.blockOfSig sig j).1 := by
      have hB₀ : B j = B₀ ((Matrix.BlockScalar.blockIndexEquiv sig).symm j) := by simp [B]
      rw [hB₀]; exact le_sup_left.trans (hsup _).le (hV_int.collectedBasis_mem b _)
    have hprod_mem := mulVec_mem_loewySubmodule_succ A hR hBj_mem
    have hle_iSup := loewySubmodule_le_iSup_from A V hsup
      (Nat.succ_le_of_lt (Matrix.blockOfSig sig j).isLt)
    exact basis_repr_eq_zero_of_mem_iSup sig V hV_int b (hle_iSup hprod_mem)
      (Nat.lt_succ_of_le hij)
  exact ⟨one_le_loewySig A, hloc, hdeg, hsig, hrad⟩

section BijectiveResidue

open scoped IsMulCommutative

/-- Every matrix in a commutative Loewy-form algebra with `K ≃+* ResidueField A` splits as a
scalar matrix plus a strictly lower block-triangular radical matrix. -/
theorem IsInLoewyForm.exists_scalar_add_strictlyLower_of_bijective {r : ℕ} {sig : Fin r → ℕ}
    {A : Subalgebra K (Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) K)}
    [IsMulCommutative A] [IsLocalRing A] (hloewy : Subalgebra.IsInLoewyForm sig A)
    (hbij : Function.Bijective (algebraMap K (IsLocalRing.ResidueField A)))
    {M : Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) K} (hM : M ∈ A) :
    ∃ c : K, ∃ R ∈ Ring.jacobson A,
      M = c • (1 : Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) K) +
          (R : Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) K) ∧
        Matrix.IsStrictlyLowerBlockTriangularBySig sig
          (R : Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) K) := by
  obtain ⟨⟨c, R⟩, ⟨hRJ, hdecomp⟩, -⟩ := existsUnique_scalar_add_mem_jacobson hbij ⟨M, hM⟩
  refine ⟨c, R, hRJ, ?_, hloewy.isStrictlyLowerBlockTriangularBySig hRJ⟩
  simpa [Algebra.algebraMap_eq_smul_one] using congrArg Subtype.val hdecomp

/-- Every matrix in a commutative Loewy-form algebra with `K ≃+* ResidueField A` is lower block
triangular with respect to `sig`. -/
theorem IsInLoewyForm.isLowerBlockTriangularBySig_of_bijective {r : ℕ} {sig : Fin r → ℕ}
    {A : Subalgebra K (Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) K)}
    [IsMulCommutative A] [IsLocalRing A] (hloewy : Subalgebra.IsInLoewyForm sig A)
    (hbij : Function.Bijective (algebraMap K (IsLocalRing.ResidueField A)))
    {M : Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) K} (hM : M ∈ A) :
    Matrix.IsLowerBlockTriangularBySig sig M := by
  obtain ⟨c, _, _, rfl, hstrict⟩ := hloewy.exists_scalar_add_strictlyLower_of_bijective hbij hM
  exact ((Matrix.isLowerBlockTriangularBySig_one (R := K) sig).smul c).add
    hstrict.isLowerBlockTriangularBySig

/-- Adapted-basis Loewy realization with scalar-plus-strictly-lower decomposition when
`algebraMap K (IsLocalRing.ResidueField A)` is bijective. -/
theorem exists_linearEquiv_isInLoewyForm_of_bijective {n : ℕ}
    (A : Subalgebra K (Matrix (Fin n) (Fin n) K)) [IsMulCommutative A] [IsLocalRing A]
    (hbij : Function.Bijective (algebraMap K (IsLocalRing.ResidueField A))) :
    ∃ e : (Fin n → K) ≃ₗ[K] (Fin (∑ i, loewySig A i) → K),
      Subalgebra.IsInLoewyForm (loewySig A)
          (A.map (Matrix.algEquivOfLinearEquiv e).toAlgHom) ∧
        ∀ M ∈ A.map (Matrix.algEquivOfLinearEquiv e).toAlgHom,
          ∃ c : K, Matrix.IsStrictlyLowerBlockTriangularBySig (loewySig A) (M - c • 1) := by
  obtain ⟨e, he⟩ := exists_linearEquiv_isInLoewyForm A
  refine ⟨e, he, fun M hM ↦ ?_⟩
  let A' := A.map (Matrix.algEquivOfLinearEquiv e).toAlgHom
  let φ := (Matrix.algEquivOfLinearEquiv e).subalgebraMap A
  have hcomm' : IsMulCommutative A' := φ.surjective.isMulCommutative
  have hloc' : IsLocalRing A' := he.isLocalRing
  have hbij' : Function.Bijective (algebraMap K (IsLocalRing.ResidueField A')) := by
    let ψ : IsLocalRing.ResidueField A ≃ₐ[K] IsLocalRing.ResidueField A' :=
      IsLocalRing.ResidueField.mapAlgEquiv φ
    have hcomp : algebraMap K (IsLocalRing.ResidueField A') = ψ.toRingHom.comp (algebraMap K _) :=
      RingHom.ext fun c ↦ (ψ.commutes c).symm
    rw [hcomp]; exact ψ.bijective.comp hbij
  obtain ⟨c, R, _, hMR, hstrict⟩ := he.exists_scalar_add_strictlyLower_of_bijective hbij' hM
  exact ⟨c, by rwa [show M - c • 1 = (R : Matrix _ _ K) from sub_eq_of_eq_add' hMR]⟩

/-- Over an algebraically closed field `K`, any commutative local matrix subalgebra `A ≤ M_n(K)`
is conjugate to Loewy form with scalar diagonal blocks. -/
theorem exists_linearEquiv_isInLoewyForm_of_isAlgClosed [IsAlgClosed K] {n : ℕ}
    (A : Subalgebra K (Matrix (Fin n) (Fin n) K)) [IsMulCommutative A] [IsLocalRing A] :
    ∃ e : (Fin n → K) ≃ₗ[K] (Fin (∑ i, loewySig A i) → K),
      Subalgebra.IsInLoewyForm (loewySig A)
          (A.map (Matrix.algEquivOfLinearEquiv e).toAlgHom) ∧
        ∀ M ∈ A.map (Matrix.algEquivOfLinearEquiv e).toAlgHom,
          ∃ c : K, Matrix.IsStrictlyLowerBlockTriangularBySig (loewySig A) (M - c • 1) :=
  exists_linearEquiv_isInLoewyForm_of_bijective A
    (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K) (K := IsLocalRing.ResidueField A))

end BijectiveResidue

end AdaptedBasis

section StructureProposition

section BijectiveProp

open scoped IsMulCommutative

/-- **Loewy form socle inclusion.** For a maximal commutative algebra `A` in Loewy form with
`2 ≤ r` blocks and `K ≃+* ResidueField A`, `Matrix.socleBlockSubmodule sig` lies in
`Ring.jacobson A`. -/
theorem socleBlockSubmodule_le_map_jacobson {r : ℕ} {sig : Fin r → ℕ}
    {A : Subalgebra K (Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) K)}
    [IsMulCommutative A] [IsLocalRing A] (hr : 2 ≤ r)
    (hmax : Subalgebra.IsMaximalCommutative A) (hloewy : Subalgebra.IsInLoewyForm sig A)
    (hbij : Function.Bijective (algebraMap K (IsLocalRing.ResidueField A))) :
    Matrix.socleBlockSubmodule sig ≤
      ((Ring.jacobson A).restrictScalars K).map A.val.toLinearMap := by
  intro S hS
  have hSA : S ∈ A := by
    rw [← hmax.2, mem_centralizer_iff]; intro a ha
    obtain ⟨c, R, _, rfl, hRstrict⟩ :=
      hloewy.exists_scalar_add_strictlyLower_of_bijective hbij ha
    have hSR := Matrix.mul_eq_zero_of_mem_socleBlockSubmodule hS hRstrict
    have hRS := Matrix.mul_eq_zero_of_isStrictlyLowerBlockTriangularBySig hRstrict hS
    rw [Matrix.mul_add, Matrix.add_mul, hSR, hRS, add_zero, add_zero,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
  have hSstrict := Matrix.isStrictlyLowerBlockTriangularBySig_of_mem_socleBlockSubmodule hr hS
  have hSsq : S * S = 0 := Matrix.mul_eq_zero_of_mem_socleBlockSubmodule hS hSstrict
  have hnt : Nontrivial A := by
    have hpos : 0 < ∑ i : Fin r, sig i := lt_of_lt_of_le (hloewy.one_le_sig ⟨0, by omega⟩)
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨0, by omega⟩ : Fin r)))
    exact nontrivial_of_ne 0 1 fun h01 ↦
      zero_ne_one (congrFun (congrFun (congrArg Subtype.val h01) ⟨0, hpos⟩) ⟨0, hpos⟩)
  have hsA_nil : IsNilpotent (⟨S, hSA⟩ : A) := ⟨2, Subtype.ext (by simpa [sq] using hSsq)⟩
  have hsA_rad : (⟨S, hSA⟩ : A) ∈ Ring.jacobson A := by
    rw [← IsLocalRing.maximalIdeal_eq_jacobson, IsLocalRing.mem_maximalIdeal]
    exact hsA_nil.not_isUnit
  exact ⟨⟨S, hSA⟩, hsA_rad, rfl⟩

/-- Elementwise version of `Subalgebra.socleBlockSubmodule_le_map_jacobson`. -/
theorem exists_mem_jacobson_eq_of_mem_socleBlockSubmodule {r : ℕ} {sig : Fin r → ℕ}
    {A : Subalgebra K (Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) K)}
    [IsMulCommutative A] [IsLocalRing A] (hr : 2 ≤ r)
    (hmax : Subalgebra.IsMaximalCommutative A) (hloewy : Subalgebra.IsInLoewyForm sig A)
    (hbij : Function.Bijective (algebraMap K (IsLocalRing.ResidueField A)))
    {S : Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) K}
    (hS : S ∈ Matrix.socleBlockSubmodule sig) :
    ∃ R ∈ Ring.jacobson A, (R : Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) K) = S :=
  socleBlockSubmodule_le_map_jacobson hr hmax hloewy hbij hS

/-- **Proposition `\ref{prop:full-bottom-left-block}` (Full bottom-left block, universal complement
form).** Let `A` be a local maximal commutative matrix algebra in Loewy form with `2 ≤ r` blocks
and `K ≃+* ResidueField A`. Then `Σ = Matrix.socleBlockSubmodule sig` lies in `rad(A)`, and for
any `K`-subspace `Λ ≤ rad(A)` complementary to `Σ` (`Λ ⊓ Σ = ⊥` and `rad(A) ≤ Λ ⊔ Σ`, in
particular any `Λ` with `Λ ⊔ Σ = rad(A)`), `Λ ⊔ Σ = rad(A)`, `A = K·I ⊕ Λ ⊕ Σ` with `Λ` strictly
lower block-triangular, and `finrank K A = 1 + finrank K Λ + sig 0 * sig (r - 1)`. -/
theorem loewyForm_decomposition_of_isCompl {r : ℕ} {sig : Fin r → ℕ}
    {A : Subalgebra K (Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) K)}
    [IsMulCommutative A] [IsLocalRing A] (hr : 2 ≤ r)
    (hmax : Subalgebra.IsMaximalCommutative A) (hloewy : Subalgebra.IsInLoewyForm sig A)
    (hbij : Function.Bijective (algebraMap K (IsLocalRing.ResidueField A)))
    (Λ : Submodule K (Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) K))
    (hΛ_le : Λ ≤ ((Ring.jacobson A).restrictScalars K).map A.val.toLinearMap)
    (hΛ_disj : Λ ⊓ Matrix.socleBlockSubmodule sig = ⊥)
    (hJ_le : ((Ring.jacobson A).restrictScalars K).map A.val.toLinearMap ≤
      Λ ⊔ Matrix.socleBlockSubmodule sig) :
    Matrix.socleBlockSubmodule sig ≤
        ((Ring.jacobson A).restrictScalars K).map A.val.toLinearMap ∧
      Λ ⊔ Matrix.socleBlockSubmodule sig =
        ((Ring.jacobson A).restrictScalars K).map A.val.toLinearMap ∧
      (⊥ : Subalgebra K (Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) K)).toSubmodule ⊓
          (Λ ⊔ Matrix.socleBlockSubmodule sig) = ⊥ ∧
      (⊥ : Subalgebra K (Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) K)).toSubmodule ⊔
          Λ ⊔ Matrix.socleBlockSubmodule sig = A.toSubmodule ∧
      (∀ M ∈ Λ, Matrix.IsStrictlyLowerBlockTriangularBySig sig M) ∧
      Module.finrank K A =
        1 + Module.finrank K Λ + sig ⟨0, by omega⟩ * sig ⟨r - 1, by omega⟩ := by
  let J_mat := ((Ring.jacobson A).restrictScalars K).map A.val.toLinearMap
  have hsoc_le : Matrix.socleBlockSubmodule sig ≤ J_mat :=
    socleBlockSubmodule_le_map_jacobson hr hmax hloewy hbij
  have hΛ_sup : Λ ⊔ Matrix.socleBlockSubmodule sig = J_mat :=
    le_antisymm (sup_le hΛ_le hsoc_le) hJ_le
  have hsplit := isCompl_bot_jacobson hbij
  have hbot_map : ((⊥ : Subalgebra K A).toSubmodule).map A.val.toLinearMap =
      (⊥ : Subalgebra K (Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) K)).toSubmodule := by
    ext M; simp only [Submodule.mem_map, Subalgebra.mem_toSubmodule, Algebra.mem_bot,
      Set.mem_range, AlgHom.toLinearMap_apply, Subalgebra.coe_val]
    exact ⟨fun ⟨_, ⟨c, rfl⟩, h⟩ ↦ ⟨c, h⟩, fun ⟨c, h⟩ ↦ ⟨algebraMap K A c, ⟨c, rfl⟩, h⟩⟩
  have htop_map : (⊤ : Submodule K A).map A.val.toLinearMap = A.toSubmodule := by
    ext M; simp only [Submodule.mem_map, Submodule.mem_top, true_and, AlgHom.toLinearMap_apply,
      Subalgebra.coe_val, Subalgebra.mem_toSubmodule]
    exact ⟨fun ⟨a, ha⟩ ↦ ha ▸ a.2, fun hM ↦ ⟨⟨M, hM⟩, rfl⟩⟩
  have hbot_disj :
      (⊥ : Subalgebra K (Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) K)).toSubmodule ⊓
          (Λ ⊔ Matrix.socleBlockSubmodule sig) = ⊥ := by
    rw [hΛ_sup, ← hbot_map, eq_bot_iff]; rintro M ⟨hM₁, hM₂⟩
    obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.mp hM₁
    obtain ⟨b, hb, hab⟩ := Submodule.mem_map.mp hM₂
    obtain rfl : a = b := Subtype.ext hab.symm
    have ha0 : a = 0 := by rw [← Submodule.mem_bot K, ← hsplit.disjoint.eq_bot]; exact ⟨ha, hb⟩
    simp [ha0]
  have hbot_sup :
      (⊥ : Subalgebra K (Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) K)).toSubmodule ⊔
          Λ ⊔ Matrix.socleBlockSubmodule sig = A.toSubmodule := by
    rw [sup_assoc, hΛ_sup, ← hbot_map, ← Submodule.map_sup, hsplit.codisjoint.eq_top, htop_map]
  have hstrict : ∀ M ∈ Λ, Matrix.IsStrictlyLowerBlockTriangularBySig sig M := fun M hM ↦ by
    obtain ⟨R, hR, rfl⟩ := hΛ_le hM; exact hloewy.isStrictlyLowerBlockTriangularBySig hR
  have hdim_J : Module.finrank K J_mat = Module.finrank K ((Ring.jacobson A).restrictScalars K) :=
    (Submodule.equivMapOfInjective A.val.toLinearMap Subtype.val_injective
      ((Ring.jacobson A).restrictScalars K)).symm.finrank_eq
  have hdim_sum := Submodule.finrank_sup_add_finrank_inf_eq Λ (Matrix.socleBlockSubmodule sig)
  rw [hΛ_sup, hΛ_disj, _root_.finrank_bot, add_zero] at hdim_sum
  have hdim_soc := Matrix.finrank_socleBlockSubmodule (K := K) sig (by omega)
  have hdim_A := finrank_eq_one_add_finrank_jacobson hbij
  exact ⟨hsoc_le, hΛ_sup, hbot_disj, hbot_sup, hstrict, by omega⟩

/-- **Proposition (Loewy form structure).** Existence of a strictly lower block-triangular
complement `Λ` of `Σ = Matrix.socleBlockSubmodule sig` in `rad(A)` with `A = K·I ⊕ Λ ⊕ Σ` and
`finrank K A = 1 + finrank K Λ + sig 0 * sig (r - 1)`. -/
theorem exists_loewyForm_decomposition {r : ℕ} {sig : Fin r → ℕ}
    {A : Subalgebra K (Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) K)}
    [IsMulCommutative A] [IsLocalRing A] (hr : 2 ≤ r)
    (hmax : Subalgebra.IsMaximalCommutative A) (hloewy : Subalgebra.IsInLoewyForm sig A)
    (hbij : Function.Bijective (algebraMap K (IsLocalRing.ResidueField A))) :
    ∃ Λ : Submodule K (Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) K),
      Λ ≤ ((Ring.jacobson A).restrictScalars K).map A.val.toLinearMap ∧
        Λ ⊓ Matrix.socleBlockSubmodule sig = ⊥ ∧
        Λ ⊔ Matrix.socleBlockSubmodule sig =
          ((Ring.jacobson A).restrictScalars K).map A.val.toLinearMap ∧
        (⊥ : Subalgebra K (Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) K)).toSubmodule ⊓
            (Λ ⊔ Matrix.socleBlockSubmodule sig) = ⊥ ∧
        (⊥ : Subalgebra K (Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) K)).toSubmodule ⊔
            Λ ⊔ Matrix.socleBlockSubmodule sig = A.toSubmodule ∧
        (∀ M ∈ Λ, Matrix.IsStrictlyLowerBlockTriangularBySig sig M) ∧
        Module.finrank K A =
          1 + Module.finrank K Λ + sig ⟨0, by omega⟩ * sig ⟨r - 1, by omega⟩ := by
  let J_mat := ((Ring.jacobson A).restrictScalars K).map A.val.toLinearMap
  obtain ⟨Λ₀, hΛ₀⟩ :=
    Submodule.exists_isCompl ((Matrix.socleBlockSubmodule sig).comap J_mat.subtype)
  let Λ : Submodule K (Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) K) := Λ₀.map J_mat.subtype
  have hΛ_le : Λ ≤ J_mat := Submodule.map_subtype_le J_mat Λ₀
  have hΛ_disj : Λ ⊓ Matrix.socleBlockSubmodule sig = ⊥ := by
    rw [eq_bot_iff]; rintro X ⟨⟨x, hxΛ₀, rfl⟩, hxS⟩
    have hx_bot : x ∈ (Matrix.socleBlockSubmodule sig).comap J_mat.subtype ⊓ Λ₀ := ⟨hxS, hxΛ₀⟩
    rw [hΛ₀.disjoint.eq_bot, Submodule.mem_bot] at hx_bot; simp [hx_bot]
  have hJ_le : J_mat ≤ Λ ⊔ Matrix.socleBlockSubmodule sig := fun X hX ↦ by
    have hx_top : (⟨X, hX⟩ : J_mat) ∈
        (Matrix.socleBlockSubmodule sig).comap J_mat.subtype ⊔ Λ₀ :=
      hΛ₀.codisjoint.eq_top ▸ Submodule.mem_top
    obtain ⟨y₁, hy₁, y₂, hy₂, hy⟩ := Submodule.mem_sup.mp hx_top
    have hcoe : y₂.1 + y₁.1 = X := by rw [add_comm]; exact congrArg Subtype.val hy
    exact hcoe ▸ Submodule.add_mem_sup (Submodule.mem_map_of_mem hy₂) hy₁
  obtain ⟨_, hΛ_sup, hbot_disj, hbot_sup, hstrict, hdim⟩ :=
    loewyForm_decomposition_of_isCompl hr hmax hloewy hbij Λ hΛ_le hΛ_disj hJ_le
  exact ⟨Λ, hΛ_le, hΛ_disj, hΛ_sup, hbot_disj, hbot_sup, hstrict, hdim⟩

end BijectiveProp

/-- Specialization of `Subalgebra.socleBlockSubmodule_le_map_jacobson` to algebraically closed
fields `K`. -/
theorem socleBlockSubmodule_le_map_jacobson_of_isAlgClosed [IsAlgClosed K] {r : ℕ}
    {sig : Fin r → ℕ} {A : Subalgebra K (Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) K)}
    (hr : 2 ≤ r) (hmax : Subalgebra.IsMaximalCommutative A)
    (hloewy : Subalgebra.IsInLoewyForm sig A) :
    Matrix.socleBlockSubmodule sig ≤
      ((Ring.jacobson A).restrictScalars K).map A.val.toLinearMap := by
  have hcomm : IsMulCommutative A := hmax.1
  have hloc : IsLocalRing A := hloewy.isLocalRing
  open scoped IsMulCommutative in
  exact socleBlockSubmodule_le_map_jacobson hr hmax hloewy
    (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K) (K := IsLocalRing.ResidueField A))

/-- Specialization of `Subalgebra.loewyForm_decomposition_of_isCompl` to algebraically closed
fields `K`. -/
theorem loewyForm_decomposition_of_isCompl_of_isAlgClosed [IsAlgClosed K] {r : ℕ}
    {sig : Fin r → ℕ} {A : Subalgebra K (Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) K)}
    (hr : 2 ≤ r) (hmax : Subalgebra.IsMaximalCommutative A)
    (hloewy : Subalgebra.IsInLoewyForm sig A)
    (Λ : Submodule K (Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) K))
    (hΛ_le : Λ ≤ ((Ring.jacobson A).restrictScalars K).map A.val.toLinearMap)
    (hΛ_disj : Λ ⊓ Matrix.socleBlockSubmodule sig = ⊥)
    (hJ_le : ((Ring.jacobson A).restrictScalars K).map A.val.toLinearMap ≤
      Λ ⊔ Matrix.socleBlockSubmodule sig) :
    Matrix.socleBlockSubmodule sig ≤
        ((Ring.jacobson A).restrictScalars K).map A.val.toLinearMap ∧
      Λ ⊔ Matrix.socleBlockSubmodule sig =
        ((Ring.jacobson A).restrictScalars K).map A.val.toLinearMap ∧
      (⊥ : Subalgebra K (Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) K)).toSubmodule ⊓
          (Λ ⊔ Matrix.socleBlockSubmodule sig) = ⊥ ∧
      (⊥ : Subalgebra K (Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) K)).toSubmodule ⊔
          Λ ⊔ Matrix.socleBlockSubmodule sig = A.toSubmodule ∧
      (∀ M ∈ Λ, Matrix.IsStrictlyLowerBlockTriangularBySig sig M) ∧
      Module.finrank K A =
        1 + Module.finrank K Λ + sig ⟨0, by omega⟩ * sig ⟨r - 1, by omega⟩ := by
  have hcomm : IsMulCommutative A := hmax.1
  have hloc : IsLocalRing A := hloewy.isLocalRing
  open scoped IsMulCommutative in
  exact loewyForm_decomposition_of_isCompl hr hmax hloewy
    (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K) (K := IsLocalRing.ResidueField A))
    Λ hΛ_le hΛ_disj hJ_le

/-- Specialization of `Subalgebra.exists_loewyForm_decomposition` to algebraically closed
fields `K`. -/
theorem exists_loewyForm_decomposition_of_isAlgClosed [IsAlgClosed K] {r : ℕ} {sig : Fin r → ℕ}
    {A : Subalgebra K (Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) K)}
    (hr : 2 ≤ r) (hmax : Subalgebra.IsMaximalCommutative A)
    (hloewy : Subalgebra.IsInLoewyForm sig A) :
    ∃ Λ : Submodule K (Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) K),
      Λ ≤ ((Ring.jacobson A).restrictScalars K).map A.val.toLinearMap ∧
        Λ ⊓ Matrix.socleBlockSubmodule sig = ⊥ ∧
        Λ ⊔ Matrix.socleBlockSubmodule sig =
          ((Ring.jacobson A).restrictScalars K).map A.val.toLinearMap ∧
        (⊥ : Subalgebra K (Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) K)).toSubmodule ⊓
            (Λ ⊔ Matrix.socleBlockSubmodule sig) = ⊥ ∧
        (⊥ : Subalgebra K (Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) K)).toSubmodule ⊔
            Λ ⊔ Matrix.socleBlockSubmodule sig = A.toSubmodule ∧
        (∀ M ∈ Λ, Matrix.IsStrictlyLowerBlockTriangularBySig sig M) ∧
        Module.finrank K A =
          1 + Module.finrank K Λ + sig ⟨0, by omega⟩ * sig ⟨r - 1, by omega⟩ := by
  have hcomm : IsMulCommutative A := hmax.1
  have hloc : IsLocalRing A := hloewy.isLocalRing
  open scoped IsMulCommutative in
  exact exists_loewyForm_decomposition hr hmax hloewy
    (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K) (K := IsLocalRing.ResidueField A))

end StructureProposition

end LoewyForm

/-! ### 4. Boundary Lemma at `n = 1` / `r = 1` and Non-Vacuity Witness at `r = 2` -/

section Witnesses

/-- **Boundary at `n = 1` / `r = 1`.** The full matrix algebra $M_1(K)$ is local and maximal
commutative with zero Jacobson radical, nilpotency degree `1`, Loewy signature `![1]`, and
dimension `1` (showing why `2 ≤ r` is required for `1 + d + n_1 * n_r`). -/
theorem fin_one_top_loewy_boundary (K : Type*) [Field K] :
    IsLocalRing (⊤ : Subalgebra K (Matrix (Fin 1) (Fin 1) K)) ∧
      Subalgebra.IsMaximalCommutative (⊤ : Subalgebra K (Matrix (Fin 1) (Fin 1) K)) ∧
      Ring.jacobson (⊤ : Subalgebra K (Matrix (Fin 1) (Fin 1) K)) = ⊥ ∧
      (∃ hdeg : nilpotencyDegree (⊤ : Subalgebra K (Matrix (Fin 1) (Fin 1) K)) = 1,
        ∀ i : Fin 1,
          loewySig (⊤ : Subalgebra K (Matrix (Fin 1) (Fin 1) K)) (Fin.cast hdeg.symm i) =
            ![1] i) ∧
      Module.finrank K (⊤ : Subalgebra K (Matrix (Fin 1) (Fin 1) K)) = 1 := by
  let T : Subalgebra K (Matrix (Fin 1) (Fin 1) K) := ⊤
  obtain ⟨hloc, hmax, hrank⟩ := Matrix.fin_one_top_isLocalRing_isMaximalCommutative (K := K)
  have hjac : Ring.jacobson T = ⊥ := by
    rw [eq_bot_iff]; intro x hx; rw [Submodule.mem_bot]; by_contra hx0
    have hx_entry : x.1 0 0 ≠ 0 := fun h0 ↦ hx0 (Subtype.ext (by
      ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; exact h0))
    have hxeq : x = algebraMap K T (x.1 0 0) := Subtype.ext (by
      ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simp [Algebra.algebraMap_eq_smul_one])
    exact (Ring.jacobson_lt_top T).ne (Ideal.eq_top_of_isUnit_mem _ hx
      (hxeq ▸ (IsUnit.mk0 (x.1 0 0) hx_entry).map (algebraMap K T)))
  have hdeg : nilpotencyDegree T = 1 := (nilpotencyDegree_eq_succ_iff T).mpr
    ⟨(loewySubmodule_eq_bot_iff_jacobson_pow_eq_bot T 1).mpr
      (by rw [Submodule.pow_one]; exact hjac), by rw [loewySubmodule_zero]; exact top_ne_bot⟩
  have hsig : ∀ i : Fin 1, loewySig T (Fin.cast hdeg.symm i) = ![1] i := fun i ↦ by
    rw [Fin.eq_zero i]
    have hsum := sum_loewySig_eq T
    have h1 : ∀ j : Fin (nilpotencyDegree T), j = Fin.cast hdeg.symm 0 := fun j ↦
      Fin.ext (by have := j.isLt; omega)
    rw [Finset.sum_eq_single (Fin.cast hdeg.symm 0) (fun j _ hj ↦ absurd (h1 j) hj)
      (fun h ↦ absurd (Finset.mem_univ _) h)] at hsum
    simpa using hsum
  exact ⟨hloc, hmax, hjac, ⟨hdeg, hsig⟩, hrank⟩

private lemma isUnit_scalar_add_smul_of_sq_zero {K n : Type*} [Field K] [Fintype n] [DecidableEq n]
    {E : Matrix n n K} (hE : E * E = 0) {a b : K} (ha : a ≠ 0) :
    IsUnit (a • (1 : Matrix n n K) + b • E) := by
  have hmul (x y z w : K) (hx : x * z = 1) (hy : x * w + y * z = 0) :
      (x • (1 : Matrix n n K) + y • E) * (z • (1 : Matrix n n K) + w • E) = 1 := by
    simp only [mul_add, add_mul, smul_mul_smul, one_mul, mul_one, hE, smul_zero, add_zero]
    rw [hx, one_smul, add_assoc, ← add_smul, add_comm (y * z), hy, zero_smul, add_zero]
  have h1 : a * a⁻¹ = 1 := mul_inv_cancel₀ ha
  have h2 : a⁻¹ * a = 1 := inv_mul_cancel₀ ha
  have h3 : a * (-(a⁻¹ * a⁻¹ * b)) + b * a⁻¹ = 0 := by field_simp; ring
  have h4 : a⁻¹ * b + (-(a⁻¹ * a⁻¹ * b)) * a = 0 := by field_simp; ring
  exact ⟨⟨a • 1 + b • E, a⁻¹ • 1 + (-(a⁻¹ * a⁻¹ * b)) • E,
    hmul a b a⁻¹ (-(a⁻¹ * a⁻¹ * b)) h1 h3, hmul a⁻¹ (-(a⁻¹ * a⁻¹ * b)) a b h2 h4⟩, rfl⟩

/-- **Joint non-vacuity witness at `r = 2`, `n = 2`.** Over any field `K`, the subalgebra of
`2 × 2` lower-triangular Toeplitz matrices is local, maximal commutative, in Loewy form with
signature `![1, 1]`, and satisfies `Function.Bijective (algebraMap K (ResidueField A))`. -/
theorem fin_two_lower_loewy_witness (K : Type*) [Field K] :
    ∃ A : Subalgebra K (Matrix (Fin (∑ i : Fin 2, ![1, 1] i))
        (Fin (∑ i : Fin 2, ![1, 1] i)) K),
      Subalgebra.IsMaximalCommutative A ∧ Subalgebra.IsInLoewyForm ![1, 1] A ∧
        (∀ [IsMulCommutative A] [IsLocalRing A],
          open scoped IsMulCommutative in
          Function.Bijective (algebraMap K (IsLocalRing.ResidueField A))) ∧
        Module.finrank K A = 2 := by
  classical
  let sig : Fin 2 → ℕ := ![1, 1]
  have hN : ∑ i : Fin 2, sig i = 2 := by simp [sig]
  let e : Fin 2 ≃ Fin (∑ i : Fin 2, sig i) := finCongr hN.symm
  let E : Matrix (Fin (∑ i : Fin 2, sig i)) (Fin (∑ i : Fin 2, sig i)) K :=
    Matrix.single (e 1) (e 0) 1
  let A : Subalgebra K (Matrix (Fin (∑ i : Fin 2, sig i)) (Fin (∑ i : Fin 2, sig i)) K) :=
    Algebra.adjoin K {E}
  have hE_sq : E * E = 0 :=
    Matrix.single_mul_single_of_ne (1 : K) (e 1) (e 0) (e 1) (e.injective.ne (by decide)) 1
  have hmem_iff (M : Matrix (Fin (∑ i : Fin 2, sig i)) (Fin (∑ i : Fin 2, sig i)) K) :
      M ∈ A ↔ ∃ a b : K, M = a • 1 + b • E := by
    refine ⟨fun hM ↦ ?_, fun ⟨a, b, hM⟩ ↦ hM ▸
      A.add_mem (A.smul_mem A.one_mem a) (A.smul_mem (Algebra.subset_adjoin rfl) b)⟩
    have hsub : A ≤
        { carrier := { X | ∃ a b : K, X = a • 1 + b • E }
          mul_mem' := by
            rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
            refine ⟨a₁ * a₂, a₁ * b₂ + b₁ * a₂, ?_⟩
            simp only [mul_add, add_mul, smul_mul_smul, one_mul, mul_one, hE_sq, smul_zero,
              add_zero]
            module
          one_mem' := ⟨1, 0, by simp⟩
          add_mem' := fun ⟨a₁, b₁, h₁⟩ ⟨a₂, b₂, h₂⟩ ↦ ⟨a₁ + a₂, b₁ + b₂, by rw [h₁, h₂]; module⟩
          zero_mem' := ⟨0, 0, by simp⟩
          algebraMap_mem' := fun c ↦ ⟨c, 0, by simp [Algebra.algebraMap_eq_smul_one]⟩ } :=
      Algebra.adjoin_le (Set.singleton_subset_iff.mpr ⟨0, 1, by simp⟩)
    exact hsub hM
  have hcomm : IsMulCommutative A := Algebra.isMulCommutative_adjoin K (Set.pairwise_singleton _ _)
  have hcent : centralizer K (A : Set _) = A := by
    refine le_antisymm ?_ fun x hx ↦ (mem_centralizer_iff K).mpr fun y hy ↦ setLike_mul_comm hy hx
    intro X hX
    have hXE : E * X = X * E := (mem_centralizer_iff K).mp hX E (Algebra.subset_adjoin rfl)
    have h01 : X (e 0) (e 1) = 0 := by
      have h := congrFun (congrFun hXE (e 1)) (e 1)
      simpa [E, Matrix.single_mul_apply_same, Matrix.mul_single_apply_of_ne] using h
    have hdiag : X (e 0) (e 0) = X (e 1) (e 1) := by
      have h := congrFun (congrFun hXE (e 1)) (e 0)
      simpa [E, Matrix.single_mul_apply_same, Matrix.mul_single_apply_same] using h
    refine (hmem_iff X).mpr ⟨X (e 0) (e 0), X (e 1) (e 0), ?_⟩
    ext i j; obtain ⟨i₀, rfl⟩ := e.surjective i; obtain ⟨j₀, rfl⟩ := e.surjective j
    fin_cases i₀ <;> fin_cases j₀ <;> simp [E, e.injective.eq_iff, h01, hdiag]
  have hloc : IsLocalRing A := by
    rw [isLocalRing_iff_forall_isUnit_or_isNilpotent]; refine ⟨by omega, fun M hM ↦ ?_⟩
    obtain ⟨a, b, rfl⟩ := (hmem_iff M).mp hM
    by_cases ha : a = 0
    · exact Or.inr ⟨2, by simp [ha, sq, hE_sq]⟩
    · exact Or.inl (isUnit_scalar_add_smul_of_sq_zero hE_sq ha)
  have hE_rad : (⟨E, Algebra.subset_adjoin rfl⟩ : A) ∈ Ring.jacobson A := by
    open scoped IsMulCommutative in
    rw [← IsLocalRing.maximalIdeal_eq_jacobson, IsLocalRing.mem_maximalIdeal]
    exact IsNilpotent.not_isUnit ⟨2, Subtype.ext (by simp [sq, hE_sq])⟩
  have hrad_iff (R : A) : R ∈ Ring.jacobson A ↔ ∃ b : K, (R : Matrix _ _ K) = b • E := by
    constructor
    · intro hR; obtain ⟨a, b, hab⟩ := (hmem_iff R.1).mp R.2
      by_cases ha : a = 0
      · exact ⟨b, by simpa [ha] using hab⟩
      · have hunit : IsUnit R := (isUnit_coe_iff_isUnit A R).mp
          (hab ▸ isUnit_scalar_add_smul_of_sq_zero hE_sq ha)
        exact absurd (Ideal.eq_top_of_isUnit_mem _ hR hunit) (Ring.jacobson_lt_top A).ne
    · rintro ⟨b, hb⟩
      have hEq : R = b • ⟨E, Algebra.subset_adjoin rfl⟩ := Subtype.ext hb
      rw [hEq, Algebra.smul_def]; exact Ideal.mul_mem_left _ _ hE_rad
  have hloewy_2 : loewySubmodule A 2 = ⊥ := by
    rw [loewySubmodule_eq_bot_iff_jacobson_pow_eq_bot, eq_bot_iff]; intro x hx; rw [sq] at hx
    refine Submodule.mul_induction_on hx ?_ (fun _ _ hx' hy' ↦ Submodule.add_mem _ hx' hy')
    intro r hr s hs
    obtain ⟨b₁, hb₁⟩ := (hrad_iff r).mp hr; obtain ⟨b₂, hb₂⟩ := (hrad_iff s).mp hs
    exact (Submodule.mem_bot _).mpr (Subtype.ext (by simp [hb₁, hb₂, hE_sq]))
  have hloewy_1_ne : loewySubmodule A 1 ≠ ⊥ := fun hbot ↦ by
    have hmem := mulVec_mem_loewySubmodule_succ A hE_rad (k := 0) (v := Pi.single (e 0) 1)
      Submodule.mem_top
    rw [hbot, Submodule.mem_bot] at hmem; simpa [E] using congrFun hmem (e 1)
  have hdeg : nilpotencyDegree A = 2 := (nilpotencyDegree_eq_succ_iff A).mpr ⟨hloewy_2, hloewy_1_ne⟩
  have hsig : ∀ i : Fin 2, loewySig A (Fin.cast hdeg.symm i) = sig i := fun i ↦ by
    have hsum : Subalgebra.loewySig A (Fin.cast hdeg.symm 0) +
        Subalgebra.loewySig A (Fin.cast hdeg.symm 1) = 2 := by
      have hs := (sum_loewySig_eq A).trans hN
      rw [← Equiv.sum_comp (finCongr hdeg.symm), Fin.sum_univ_two] at hs; exact hs
    have h0 := one_le_loewySig A (Fin.cast hdeg.symm 0)
    have h1 := one_le_loewySig A (Fin.cast hdeg.symm 1)
    fin_cases i <;> dsimp only [sig] <;> simp <;> omega
  have hblk0 : Matrix.blockOfSig sig (e 0) = 0 := by
    have hv : Matrix.BlockScalar.blockIndexEquiv sig ⟨0, ⟨0, by simp [sig]⟩⟩ = e 0 :=
      Fin.ext (by simp [Matrix.BlockScalar.val_blockIndexEquiv, e])
    rw [← hv, Matrix.blockOfSig_blockIndexEquiv]
  have hblk1 : Matrix.blockOfSig sig (e 1) = 1 := by
    have hv : Matrix.BlockScalar.blockIndexEquiv sig ⟨1, ⟨0, by simp [sig]⟩⟩ = e 1 := by
      apply Fin.ext
      simp only [Matrix.BlockScalar.val_blockIndexEquiv, Matrix.BlockScalar.blockStart_def,
        add_zero, e, finCongr_apply, Fin.val_cast]
      rw [show Finset.univ.filter (· < (1 : Fin 2)) = {0} by decide]
      simp [sig]
    rw [← hv, Matrix.blockOfSig_blockIndexEquiv]
  have hrad_tri : ∀ R ∈ Ring.jacobson A,
      Matrix.IsStrictlyLowerBlockTriangularBySig sig (R : Matrix _ _ K) := fun R hR ↦ by
    obtain ⟨b, hb⟩ := (hrad_iff R).mp hR
    rw [hb, Matrix.isStrictlyLowerBlockTriangularBySig_iff]; intro i j hij
    obtain ⟨i₀, rfl⟩ := e.surjective i; obtain ⟨j₀, rfl⟩ := e.surjective j
    fin_cases i₀ <;> fin_cases j₀ <;> simp [E, e.injective.eq_iff, hblk0, hblk1] at hij ⊢
  have hbij : ∀ [IsMulCommutative A] [IsLocalRing A],
      open scoped IsMulCommutative in
      Function.Bijective (algebraMap K (IsLocalRing.ResidueField A)) := by
    intro _ _; open scoped IsMulCommutative in
    refine ⟨(algebraMap K (IsLocalRing.ResidueField A)).injective, fun y ↦ ?_⟩
    obtain ⟨R, rfl⟩ := IsLocalRing.residue_surjective y
    obtain ⟨a, b, hab⟩ := (hmem_iff R.1).mp R.2; refine ⟨a, ?_⟩
    have hdiff : R - algebraMap K A a ∈ Ring.jacobson A :=
      (hrad_iff _).mpr ⟨b, by simp [hab, Algebra.algebraMap_eq_smul_one]⟩
    rw [← IsLocalRing.maximalIdeal_eq_jacobson] at hdiff
    change IsLocalRing.residue A (algebraMap K A a) = IsLocalRing.residue A R
    rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
    simpa using (IsLocalRing.maximalIdeal A).neg_mem hdiff
  have hrank : Module.finrank K A = 2 := by
    have heq : A.toSubmodule = Submodule.span K ({1, E} : Set (Matrix _ _ K)) := by
      ext M; rw [Subalgebra.mem_toSubmodule, hmem_iff, Submodule.mem_span_pair]
      simp only [eq_comm]
    rw [← Subalgebra.finrank_toSubmodule, heq]
    have hlin : LinearIndependent K ![ (1 : Matrix (Fin (∑ i : Fin 2, sig i)) _ K), E ] := by
      rw [Fintype.linearIndependent_iff]; intro c hc i
      have h00 := congrFun (congrFun hc (e 0)) (e 0)
      have h10 := congrFun (congrFun hc (e 1)) (e 0)
      simp only [Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.zero_apply, E] at h00 h10
      fin_cases i
      · simpa [e.injective.eq_iff] using h00
      · simpa [e.injective.eq_iff] using h10
    have hsp : Submodule.span K ({1, E} : Set (Matrix (Fin (∑ i : Fin 2, sig i)) _ K)) =
        Submodule.span K (Set.range ![1, E]) := by
      congr 1; ext x; simp [Set.mem_insert_iff, Set.mem_singleton_iff, or_comm]
    rw [hsp, finrank_span_eq_card hlin, Fintype.card_fin]
  exact ⟨A, ⟨hcomm, hcent⟩, ⟨fun i ↦ by fin_cases i <;> simp, hloc, hdeg, hsig, hrad_tri⟩,
    hbij, hrank⟩

end Witnesses

end Subalgebra

end Papers.arxiv_2605_01387

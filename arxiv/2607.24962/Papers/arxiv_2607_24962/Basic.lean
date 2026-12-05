module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob A. Siehler, "Some Central Digraphs
   and their Automorphisms", arXiv:2607.24962, https://arxiv.org/abs/2607.24962. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.ExpanderMixing
public import Mathlib.Algebra.Order.Group.End
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.Ring

/-!
# Central Digraphs and Metacyclic Central Digraphs

This module establishes the foundational definitions and basic invariants for central digraphs and
the parametrized family of metacyclic central digraphs $G(k, c, w)$ on vertex set
$(\mathbb{Z}/k\mathbb{Z}) \times (\mathbb{Z}/k\mathbb{Z})$.

## Main declarations

- `Papers.arxiv_2607_24962.IsCentral`: unique two-step link characterization of central digraphs.
- `Papers.arxiv_2607_24962.isCentral_iff_adjMatrix_sq_eq_ones`: equivalence with `A^2 = J` for
  finite digraphs.
- `Papers.arxiv_2607_24962.IsCentral.card_and_degrees`: for any nonempty finite central digraph,
  there exists `k > 0` with `|V| = k^2`, `|E| = k^3`, all out- and in-degrees equal to `k`, and
  exactly `k` idempotent (looped) vertices.
- `Papers.arxiv_2607_24962.unitZModPow`: well-defined exponentiation `w^j` for
  `w : (ZMod k)ˣ` and `j : ZMod k` when `orderOf w ∣ k`.
- `Papers.arxiv_2607_24962.metacyclicCentralDigraph`: the directed graph $G(k, c, w)$ on
  `ZMod k × ZMod k` with edges `(p, i) → (p + w^j i, j)`.

## Source correspondence

- `plain-central-digraphs.tex` (`arXiv:2607.24962`):
  - Introduction (lines 83–94): central digraph definition (`IsCentral`), adjacency-matrix squaring
    to all-ones (`isCentral_iff_adjMatrix_sq_eq_ones`), and basic finite central digraph invariants
    (`IsCentral.card_and_degrees`).
  - Definition `\label{def:GraphDef}` (lines 98–102): `metacyclicCentralDigraph`, `unitZModPow`.
  - Lines 125 and 251: idempotent characterization `metacyclicCentralDigraph_adj_self_iff` and
    out-neighborhood of idempotents `metacyclicCentralDigraph_adj_idempotent_iff`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2607_24962

section CentralDigraph

variable {V W : Type*}

/-- A directed graph `D` is *central* if for every pair of vertices `x` and `z` (not necessarily
distinct), there is a unique vertex `y` (the *link* from `x` to `z`) such that `D.Adj x y` and
`D.Adj y z`. -/
def IsCentral (D : Digraph V) : Prop :=
  ∀ x z : V, ∃! y : V, D.Adj x y ∧ D.Adj y z

lemma isCentral_def (D : Digraph V) :
    IsCentral D = ∀ x z : V, ∃! y : V, D.Adj x y ∧ D.Adj y z := by
  rfl

@[simp]
theorem isCentral_iff {D : Digraph V} :
    IsCentral D ↔ ∀ x z : V, ∃! y : V, D.Adj x y ∧ D.Adj y z := by
  rfl

/-- Digraph isomorphisms preserve and reflect centrality. -/
theorem isCentral_iff_of_iso {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    IsCentral D ↔ IsCentral E := by
  refine ⟨fun h x' z' ↦ ?_, fun h x z ↦ ?_⟩
  · obtain ⟨y, ⟨hxy, hyz⟩, hyu⟩ := h (φ.symm x') (φ.symm z')
    refine ⟨φ y, ⟨?_, ?_⟩, fun y' ⟨hx'y', hy'z'⟩ ↦ ?_⟩
    · simpa [RelIso.apply_symm_apply] using φ.map_rel_iff.mpr hxy
    · simpa [RelIso.apply_symm_apply] using φ.map_rel_iff.mpr hyz
    · have h1 := φ.symm.map_rel_iff.mpr hx'y'
      have h2 := φ.symm.map_rel_iff.mpr hy'z'
      have := hyu (φ.symm y') ⟨h1, h2⟩
      exact (φ.apply_symm_apply y').symm.trans (congrArg φ this)
  · obtain ⟨y', ⟨hxy', hy'z⟩, hyu'⟩ := h (φ x) (φ z)
    refine ⟨φ.symm y', ⟨?_, ?_⟩, fun y ⟨hxy, hyz⟩ ↦ ?_⟩
    · simpa [RelIso.symm_apply_apply] using φ.symm.map_rel_iff.mpr hxy'
    · simpa [RelIso.symm_apply_apply] using φ.symm.map_rel_iff.mpr hy'z
    · have := hyu' (φ y) ⟨φ.map_rel_iff.mpr hxy, φ.map_rel_iff.mpr hyz⟩
      exact (φ.symm_apply_apply y).symm.trans (congrArg φ.symm this)

section FiniteCentral

variable [Fintype V]

private lemma adjMatrix_mul_self_apply {R : Type*} [Semiring R] (D : Digraph V)
    [DecidableRel D.Adj] (x z : V) :
    (D.adjMatrix R * D.adjMatrix R) x z =
      ∑ y : V, if D.Adj x y ∧ D.Adj y z then (1 : R) else 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases h1 : D.Adj x y <;> by_cases h2 : D.Adj y z <;> simp [Digraph.adjMatrix_apply, h1, h2]

private lemma card_filter_eq_one_iff {α : Type*} (s : Finset α) (p : α → Prop)
    [DecidablePred p] :
    (∑ a ∈ s, if p a then (1 : ℕ) else 0) = 1 ↔ ∃! a, a ∈ s ∧ p a := by
  rw [Finset.sum_boole, Nat.cast_id, Finset.card_eq_one]
  constructor
  · rintro ⟨a, ha⟩
    have ha' : a ∈ s ∧ p a := by
      have hmem : a ∈ s.filter p := ha ▸ Finset.mem_singleton_self a
      simpa using hmem
    refine ⟨a, ha', fun b hb ↦ ?_⟩
    have hmem : b ∈ s.filter p := Finset.mem_filter.mpr hb
    rw [ha, Finset.mem_singleton] at hmem
    exact hmem
  · rintro ⟨a, ha, hau⟩
    refine ⟨a, Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr ha, fun b hb ↦ ?_⟩⟩
    exact hau b (Finset.mem_filter.mp hb)

/-- A finite digraph `D` is central if and only if the product of its `(0, 1)`-adjacency matrix
with itself over `ℕ` is the all-ones matrix. -/
theorem isCentral_iff_adjMatrix_mul_self_eq_ones (D : Digraph V) :
    IsCentral D ↔ D.adjMatrix ℕ * D.adjMatrix ℕ = Matrix.of (fun _ _ ↦ 1) := by
  classical
  constructor
  · intro h
    ext x z
    rw [adjMatrix_mul_self_apply, Matrix.of_apply, card_filter_eq_one_iff]
    obtain ⟨y, hy, hyu⟩ := h x z
    exact ⟨y, ⟨Finset.mem_univ y, hy⟩, fun b ⟨_, hb⟩ ↦ hyu b hb⟩
  · intro h x z
    have hx := congr_fun₂ h x z
    rw [adjMatrix_mul_self_apply, Matrix.of_apply, card_filter_eq_one_iff] at hx
    obtain ⟨y, ⟨_, hy⟩, hyu⟩ := hx
    exact ⟨y, hy, fun b hb ↦ hyu b ⟨Finset.mem_univ b, hb⟩⟩

/-- A finite digraph `D` (with decidable vertex equality) is central if and only if the square of
its `(0, 1)`-adjacency matrix over `ℕ` is the all-ones matrix. -/
theorem isCentral_iff_adjMatrix_sq_eq_ones [DecidableEq V] (D : Digraph V) :
    IsCentral D ↔ D.adjMatrix ℕ ^ 2 = Matrix.of (fun _ _ ↦ 1) := by
  rw [sq, isCentral_iff_adjMatrix_mul_self_eq_ones]

/-- For a finite central digraph, the square of its `(0, 1)`-adjacency matrix over any semiring `R`
is the all-ones matrix. -/
theorem IsCentral.adjMatrix_sq_eq_ones [DecidableEq V] {D : Digraph V} (hD : IsCentral D)
    (R : Type*) [Semiring R] :
    D.adjMatrix R ^ 2 = Matrix.of (fun _ _ ↦ (1 : R)) := by
  classical
  ext x z
  rw [sq, adjMatrix_mul_self_apply, Matrix.of_apply]
  obtain ⟨y, hy, hyu⟩ := hD x z
  have hsub : Finset.univ.filter (fun b : V ↦ D.Adj x b ∧ D.Adj b z) = {y} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩,
      fun b hb ↦ hyu b (Finset.mem_filter.mp hb).2⟩
  rw [← Finset.sum_filter, hsub, Finset.sum_singleton]

/-- In any finite central digraph, every vertex has the same out-degree as every vertex's
in-degree. -/
theorem IsCentral.outDegree_eq_inDegree {D : Digraph V} (hD : IsCentral D) (u v : V) :
    D.outDegree u = D.inDegree v := by
  classical
  let A := D.adjMatrix ℚ
  let J : Matrix V V ℚ := Matrix.of (fun _ _ ↦ 1)
  have hsq : A ^ 2 = J := hD.adjMatrix_sq_eq_ones ℚ
  have hcomm : A * J = J * A := by
    rw [← hsq, ← pow_succ', ← pow_succ]
  have hent := congr_fun₂ hcomm u v
  simp only [Matrix.mul_apply, J, Matrix.of_apply, mul_one, one_mul, A,
    Digraph.sum_adjMatrix_row, Digraph.sum_adjMatrix_col] at hent
  exact Nat.cast_injective hent

/-- **Fundamental invariants of finite central digraphs** (Knuth 1970; Curtis–Drew–Li–Pragel
2004): for any nonempty finite central digraph `D`, there is a positive integer `k` such that
`|V| = k^2`, every vertex has out-degree and in-degree `k`, `D` has `k^3` directed edges, and `D`
has exactly `k` idempotent (looped) vertices. -/
theorem IsCentral.card_and_degrees [Nonempty V] {D : Digraph V} (hD : IsCentral D) :
    ∃ k : ℕ, 0 < k ∧ Fintype.card V = k ^ 2 ∧ D.arcCount = k ^ 3 ∧
      (∀ v : V, D.outDegree v = k ∧ D.inDegree v = k) ∧
      Nat.card {v : V // D.Adj v v} = k := by
  classical
  let v₀ : V := Classical.arbitrary V
  let k : ℕ := D.outDegree v₀
  have hdeg : ∀ v : V, D.outDegree v = k ∧ D.inDegree v = k := fun v ↦
    ⟨(hD.outDegree_eq_inDegree v v₀).trans (hD.outDegree_eq_inDegree v₀ v₀).symm,
      (hD.outDegree_eq_inDegree v₀ v).symm⟩
  have hkpos : 0 < k := by
    rw [Digraph.outDegree_pos_iff]
    obtain ⟨y, hy, _⟩ := hD v₀ v₀
    exact ⟨y, hy.1⟩
  let A := D.adjMatrix ℚ
  let J : Matrix V V ℚ := Matrix.of (fun _ _ ↦ 1)
  have hsq : A ^ 2 = J := hD.adjMatrix_sq_eq_ones ℚ
  have hAJ : A * J = (k : ℚ) • J := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, J, Matrix.of_apply, mul_one, A,
      Digraph.sum_adjMatrix_row, (hdeg i).1]
  have hJA : J * A = (k : ℚ) • J := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, J, Matrix.of_apply, mul_one,
      one_mul, A, Digraph.sum_adjMatrix_col, (hdeg j).2]
  have hcardQ : (Fintype.card V : ℚ) = (k : ℚ) ^ 2 := by
    have hrow : ∑ j : V, (A ^ 2) v₀ j = (Fintype.card V : ℚ) := by
      simp [hsq, J]
    have hrow2 : ∑ j : V, (A ^ 2) v₀ j = (k : ℚ) ^ 2 := by
      calc
        ∑ j : V, (A ^ 2) v₀ j = ∑ j : V, ∑ y : V, A v₀ y * A y j := by
          simp [sq, Matrix.mul_apply]
        _ = ∑ y : V, A v₀ y * ∑ j : V, A y j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ ↦ (Finset.mul_sum _ _ _).symm
        _ = ∑ y : V, A v₀ y * (k : ℚ) := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [Digraph.sum_adjMatrix_row, (hdeg y).1]
        _ = (∑ y : V, A v₀ y) * (k : ℚ) := (Finset.sum_mul _ _ _).symm
        _ = (k : ℚ) ^ 2 := by
          rw [Digraph.sum_adjMatrix_row]
          simp [k, sq]
    exact hrow.symm.trans hrow2
  have hcard : Fintype.card V = k ^ 2 := by exact_mod_cast hcardQ
  have harc : D.arcCount = k ^ 3 := by
    rw [← D.sum_outDegree_eq_arcCount]
    calc
      ∑ v : V, D.outDegree v = ∑ _ : V, k := Finset.sum_congr rfl fun v _ ↦ (hdeg v).1
      _ = Fintype.card V * k := by simp
      _ = k ^ 2 * k := by rw [hcard]
      _ = k ^ 3 := by ring
  have hJJ : J * J = ((k : ℚ) ^ 2) • J := by
    ext i j
    simp [Matrix.mul_apply, J, hcardQ]
  let N : Matrix V V ℚ := (k : ℚ) • A - J
  have hNsq : N ^ 2 = 0 := by
    have hexp : N ^ 2 = ((k : ℚ) * (k : ℚ)) • (A ^ 2) - (k : ℚ) • (A * J) -
        (k : ℚ) • (J * A) + J * J := by
      rw [sq, sq]
      simp only [N, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      abel
    rw [hexp, hsq, hAJ, hJA, hJJ]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.zero_apply, J, Matrix.of_apply]
    ring
  have hNnil : IsNilpotent N := ⟨2, hNsq⟩
  have htrN : Matrix.trace N = 0 := (Matrix.isNilpotent_trace_of_isNilpotent hNnil).eq_zero
  have htrA : (k : ℚ) * Matrix.trace A = (k : ℚ) ^ 2 := by
    have htr : Matrix.trace N = (k : ℚ) * Matrix.trace A - Matrix.trace J := by
      simp [N, Matrix.trace_sub, Matrix.trace_smul]
    rw [htrN] at htr
    have htrJ : Matrix.trace J = (k : ℚ) ^ 2 := by
      simp [Matrix.trace, J, hcardQ]
    linarith
  have htrAq : Matrix.trace A = (k : ℚ) := by
    have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hkpos.ne'
    exact mul_left_cancel₀ hk0 (htrA.trans (sq (k : ℚ)))
  have hloop : Nat.card {v : V // D.Adj v v} = k := by
    rw [Nat.card_eq_fintype_card]
    have htr_sum : Matrix.trace A = (Fintype.card {v : V // D.Adj v v} : ℚ) := by
      rw [Matrix.trace, Fintype.card_subtype]
      simp only [Matrix.diag_apply, A, Digraph.adjMatrix_apply]
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      split_ifs <;> simp
    exact_mod_cast htr_sum.symm.trans htrAq
  exact ⟨k, hkpos, hcard, harc, hdeg, hloop⟩

end FiniteCentral

end CentralDigraph

section ZModUnitPow

/-- Exponentiation of a unit `w : (ZMod k)ˣ` by an element `j : ZMod k`, defined via the
canonical residue `j.val : ℕ` and coerced to `ZMod k`. When `0 < k` and `orderOf w ∣ k`, this is
independent of the integer representative of `j`. -/
def unitZModPow {k : ℕ} (w : (ZMod k)ˣ) (j : ZMod k) : ZMod k :=
  ((w ^ j.val : (ZMod k)ˣ) : ZMod k)

lemma unitZModPow_def {k : ℕ} (w : (ZMod k)ˣ) (j : ZMod k) :
    unitZModPow w j = ((w ^ j.val : (ZMod k)ˣ) : ZMod k) := by
  rfl

@[simp]
theorem unitZModPow_zero {k : ℕ} (w : (ZMod k)ˣ) : unitZModPow w 0 = 1 := by
  simp [unitZModPow]

@[simp]
theorem unitZModPow_one_left {k : ℕ} (j : ZMod k) : unitZModPow (1 : (ZMod k)ˣ) j = 1 := by
  simp [unitZModPow]

theorem unitZModPow_one {k : ℕ} (w : (ZMod k)ˣ) (hk : 1 < k) :
    unitZModPow w 1 = (w : ZMod k) := by
  have : NeZero k := ⟨by omega⟩
  rw [unitZModPow, ZMod.val_one'' hk.ne', pow_one]

theorem unitZModPow_eq_zpow {k : ℕ} [NeZero k] {w : (ZMod k)ˣ} (hw : orderOf w ∣ k) (n : ℤ) :
    ((w ^ n : (ZMod k)ˣ) : ZMod k) = unitZModPow w (n : ZMod k) := by
  rw [unitZModPow]
  have hmod : n ≡ ((n : ZMod k).val : ℤ) [ZMOD (orderOf w : ℤ)] := by
    rw [ZMod.val_intCast]
    have hk : n ≡ n % (k : ℤ) [ZMOD (k : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      exact ⟨-(n / k), by linarith [Int.emod_add_mul_ediv n k]⟩
    exact hk.of_dvd (Int.natCast_dvd_natCast.mpr hw)
  rw [zpow_eq_zpow_iff_modEq.mpr hmod, zpow_natCast]

theorem unitZModPow_natCast {k : ℕ} [NeZero k] {w : (ZMod k)ˣ} (hw : orderOf w ∣ k) (n : ℕ) :
    unitZModPow w (n : ZMod k) = ((w ^ n : (ZMod k)ˣ) : ZMod k) := by
  simpa [zpow_natCast] using (unitZModPow_eq_zpow hw (n : ℤ)).symm

theorem unitZModPow_add {k : ℕ} [NeZero k] {w : (ZMod k)ˣ} (hw : orderOf w ∣ k)
    (a b : ZMod k) :
    unitZModPow w (a + b) = unitZModPow w a * unitZModPow w b := by
  obtain ⟨m, rfl⟩ := ZMod.intCast_surjective a
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective b
  rw [← Int.cast_add, ← unitZModPow_eq_zpow hw (m + n), ← unitZModPow_eq_zpow hw m,
    ← unitZModPow_eq_zpow hw n, zpow_add, Units.val_mul]

theorem isUnit_unitZModPow {k : ℕ} (w : (ZMod k)ˣ) (j : ZMod k) :
    IsUnit (unitZModPow w j) :=
  (w ^ j.val).isUnit

/-- The unit `(w : (ZMod k)ˣ) ^ j.val` in `(ZMod k)ˣ`. -/
def unitZModPowUnit {k : ℕ} (w : (ZMod k)ˣ) (j : ZMod k) : (ZMod k)ˣ :=
  w ^ j.val

@[simp]
theorem coe_unitZModPowUnit {k : ℕ} (w : (ZMod k)ˣ) (j : ZMod k) :
    (unitZModPowUnit w j : ZMod k) = unitZModPow w j := by
  rfl

theorem unitZModPow_neg_mul {k : ℕ} [NeZero k] {w : (ZMod k)ˣ} (hw : orderOf w ∣ k)
    (j : ZMod k) :
    unitZModPow w (-j) * unitZModPow w j = 1 := by
  rw [← unitZModPow_add hw, neg_add_cancel, unitZModPow_zero]

theorem unitZModPow_mul_neg {k : ℕ} [NeZero k] {w : (ZMod k)ˣ} (hw : orderOf w ∣ k)
    (j : ZMod k) :
    unitZModPow w j * unitZModPow w (-j) = 1 := by
  rw [mul_comm, unitZModPow_neg_mul hw]

theorem unitZModPow_sub {k : ℕ} [NeZero k] {w : (ZMod k)ˣ} (hw : orderOf w ∣ k)
    (a b : ZMod k) :
    unitZModPow w (a - b) = unitZModPow w a * unitZModPow w (-b) := by
  rw [sub_eq_add_neg, unitZModPow_add hw]

theorem unitZModPow_orderOf {k : ℕ} [NeZero k] {w : (ZMod k)ˣ} (hw : orderOf w ∣ k) :
    unitZModPow w (orderOf w : ZMod k) = 1 := by
  rw [unitZModPow_natCast hw, pow_orderOf_eq_one, Units.val_one]

/-- When `orderOf w ∣ k`, `unitZModPow w j = 1` if and only if `j` reduces to `0` modulo
`orderOf w`. -/
theorem unitZModPow_eq_one_iff {k : ℕ} [NeZero k] {w : (ZMod k)ˣ} (hw : orderOf w ∣ k)
    (j : ZMod k) :
    unitZModPow w j = 1 ↔ ZMod.castHom hw (ZMod (orderOf w)) j = 0 := by
  rw [unitZModPow, ← Units.val_one, Units.val_inj, ← orderOf_dvd_iff_pow_eq_one,
    ← ZMod.natCast_eq_zero_iff, ← map_natCast (ZMod.castHom hw (ZMod (orderOf w))),
    ZMod.natCast_zmod_val]

/-- When `orderOf w ∣ k`, `unitZModPow w i = unitZModPow w j` if and only if `i` and `j` are
congruent modulo `orderOf w`. -/
theorem unitZModPow_eq_iff {k : ℕ} [NeZero k] {w : (ZMod k)ˣ} (hw : orderOf w ∣ k)
    (i j : ZMod k) :
    unitZModPow w i = unitZModPow w j ↔
      ZMod.castHom hw (ZMod (orderOf w)) i = ZMod.castHom hw (ZMod (orderOf w)) j := by
  constructor
  · intro h
    have h1 : unitZModPow w (i - j) = 1 := by
      rw [unitZModPow_sub hw, h, unitZModPow_mul_neg hw]
    rw [unitZModPow_eq_one_iff hw, map_sub, sub_eq_zero] at h1
    exact h1
  · intro h
    have h1 : unitZModPow w (i - j) = 1 := by
      rw [unitZModPow_eq_one_iff hw, map_sub, h, sub_self]
    calc
      unitZModPow w i = unitZModPow w (i - j + j) := by rw [sub_add_cancel]
      _ = unitZModPow w (i - j) * unitZModPow w j := unitZModPow_add hw (i - j) j
      _ = unitZModPow w j := by rw [h1, one_mul]

end ZModUnitPow

section MetacyclicCentralDigraph

/-- The metacyclic central digraph $G(k, c, w)$ of Siehler: vertex set `ZMod k × ZMod k` with
directed edges `(p, i) → (p + w^j * i, j)` for `p, i, j : ZMod k` (where `w : (ZMod k)ˣ` has
multiplicative order `c` dividing `k`). -/
def metacyclicCentralDigraph (k : ℕ) (w : (ZMod k)ˣ) : Digraph (ZMod k × ZMod k) where
  Adj u v := v.1 = u.1 + unitZModPow w v.2 * u.2

lemma metacyclicCentralDigraph_def (k : ℕ) (w : (ZMod k)ˣ) :
    metacyclicCentralDigraph k w =
      ⟨fun u v ↦ v.1 = u.1 + unitZModPow w v.2 * u.2⟩ := by
  rfl

@[simp]
theorem metacyclicCentralDigraph_adj {k : ℕ} {w : (ZMod k)ˣ} {u v : ZMod k × ZMod k} :
    (metacyclicCentralDigraph k w).Adj u v ↔ v.1 = u.1 + unitZModPow w v.2 * u.2 := by
  rfl

/-- Decidability of adjacency in `metacyclicCentralDigraph k w`. -/
instance instDecidableRelAdjMetacyclicCentralDigraph (k : ℕ) (w : (ZMod k)ˣ) :
    DecidableRel (metacyclicCentralDigraph k w).Adj :=
  fun u v ↦ decidable_of_iff (v.1 = u.1 + unitZModPow w v.2 * u.2)
    metacyclicCentralDigraph_adj.symm

/-- Alternative integer-exponent characterization of edges in `metacyclicCentralDigraph k w` when
`0 < k` and `orderOf w ∣ k`. -/
theorem metacyclicCentralDigraph_adj_of_int {k : ℕ} [NeZero k] {w : (ZMod k)ˣ}
    (hw : orderOf w ∣ k) (p i : ZMod k) (q : ZMod k) (j : ℤ) :
    (metacyclicCentralDigraph k w).Adj (p, i) (q, (j : ZMod k)) ↔
      q = p + ((w ^ j : (ZMod k)ˣ) : ZMod k) * i := by
  rw [metacyclicCentralDigraph_adj, unitZModPow_eq_zpow hw j]

@[simp]
theorem unitZModPow_mul_eq_zero_iff {k : ℕ} (w : (ZMod k)ˣ) (j x : ZMod k) :
    unitZModPow w j * x = 0 ↔ x = 0 :=
  (isUnit_unitZModPow w j).mul_right_eq_zero

/-- A vertex `(p, i)` of `metacyclicCentralDigraph k w` has a self-loop (is *idempotent*) if
and only if its index coordinate `i` is `0`. -/
theorem metacyclicCentralDigraph_adj_self_iff {k : ℕ} {w : (ZMod k)ˣ} (u : ZMod k × ZMod k) :
    (metacyclicCentralDigraph k w).Adj u u ↔ u.2 = 0 := by
  simp [metacyclicCentralDigraph_adj]

/-- Out-edges from an idempotent vertex `(p, 0)` go to all vertices `(p, j)` with the same block
number `p`. -/
theorem metacyclicCentralDigraph_adj_idempotent_iff {k : ℕ} {w : (ZMod k)ˣ} (p : ZMod k)
    (v : ZMod k × ZMod k) :
    (metacyclicCentralDigraph k w).Adj (p, 0) v ↔ v.1 = p := by
  simp [metacyclicCentralDigraph_adj]

/-- Every vertex `(p, i)` in `metacyclicCentralDigraph k w` is the unique link from `(p, 0)` to
`(p + i, 0)`. -/
theorem metacyclicCentralDigraph_unique_link_idempotent {k : ℕ} {w : (ZMod k)ˣ}
    (p i : ZMod k) :
    (metacyclicCentralDigraph k w).Adj (p, 0) (p, i) ∧
      (metacyclicCentralDigraph k w).Adj (p, i) (p + i, 0) ∧
      ∀ y : ZMod k × ZMod k,
        (metacyclicCentralDigraph k w).Adj (p, 0) y →
        (metacyclicCentralDigraph k w).Adj y (p + i, 0) → y = (p, i) := by
  refine ⟨by simp, by simp, fun y hy1 hy2 ↦ ?_⟩
  rw [metacyclicCentralDigraph_adj_idempotent_iff] at hy1
  rw [metacyclicCentralDigraph_adj] at hy2
  ext
  · exact hy1
  · simp only [unitZModPow_zero, one_mul, hy1] at hy2
    exact (add_left_cancel hy2).symm

end MetacyclicCentralDigraph

end Papers.arxiv_2607_24962

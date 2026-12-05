module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khallil Berrekkal, Joanna A.
   Ellis-Monaghan, Merijn Moody, "A Hypergraph Tutte Polynomial", arXiv:2607.16334,
   https://arxiv.org/abs/2607.16334. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_16334.AssociatedPolymatroid
public import Papers.arxiv_2607_16334.Convolution
import Mathlib.Algebra.Field.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Universality Theorem and Convolution for Uniform Hypergraphs

This module formalizes Subsection 4.2 (`sec: Hypergraphs`, lines 1355–1596) of Berrekkal,
Ellis-Monaghan, and Moody (`arXiv:2607.16334v1`) under standard Lean axioms.

## Main declarations
- `kPolyUniversalPoly_sum`, `hyperSimpleUniversalPoly`, `hyperSimpleUniversalPoly_rec`,
  `hyperSimpleUniversal_unique`, `eval₂_hyperSimpleUniversalPoly_eq_hyperTuttePoly`,
  `hyperSimpleUniversalPoly_disjointUnion`, `hyperSimpleUniversalPoly_vertexJoin`: simplified
  universal polynomial `U'` on `(k + 1)`-uniform hypergraphs and its multiplicativity.
- `hyperUniversalPoly`, `hyperUniversalPoly_rec`, `hyperUniversal_unique`,
  `eval₂_hyperUniversalPoly_eq_hyperTuttePoly`, `hyperUniversalPoly_ones`,
  `hyperTuttePoly_shifted_unique`, `hyperUniversalPoly_disjointUnion`,
  `eval₂_hyperUniversalPoly_vertexJoin_alpha_one`: full `5`-variable universal polynomial `U` on
  `(k + 1)`-uniform hypergraphs, `(1, 1, 1)` shift identity, and multiplicativity.
- `Hypergraph.IsKBridge`, `Hypergraph.IsKLoop`, `hyperUniversalPoly_of_isKBridge`,
  `eval₂_hyperUniversalPoly_of_isKBridge_field`, `hyperUniversalPoly_of_isKLoop`: `k`-bridge and
  `k`-loop factorizations.
- `Hypergraph.contractEdges`, `hyperCharPoly`, `hyperDualCharPoly`, `hyperTuttePoly_conv_odd`,
  `hyperTuttePoly_conv_even_dualChar`, `hyperTuttePoly_conv_even_char`,
  `uniformUniversality_nonvacuity`: subset contraction `H / A`, chromatic/characteristic
  evaluations `χ(H; x)` and `χ^*(H; y)`, odd/even convolution formulas, and non-vacuity witnesses.

## Source correspondence
- `lem: recipe-univ-hyper-simple`, `rem: multip` (`paper_axv.tex`, lines 1366–1402):
  `kPolyUniversalPoly_sum`, `hyperSimpleUniversalPoly`, `hyperSimpleUniversalPoly_rec`,
  `hyperSimpleUniversal_unique`, `eval₂_hyperSimpleUniversalPoly_eq_hyperTuttePoly`,
  `hyperSimpleUniversalPoly_disjointUnion`, `hyperSimpleUniversalPoly_vertexJoin`.
- `thm: univers-unif-hyper`, Corollaries L1484 & L1495, `cor: bridges-loops` (`paper_axv.tex`,
  lines 1410–1565): `hyperUniversalPoly`, `hyperUniversalPoly_rec`, `hyperUniversal_unique`,
  `eval₂_hyperUniversalPoly_eq_hyperTuttePoly`, `hyperUniversalPoly_ones`,
  `hyperTuttePoly_shifted_unique`, `hyperUniversalPoly_disjointUnion`,
  `eval₂_hyperUniversalPoly_vertexJoin_alpha_one`, `Hypergraph.IsKBridge`, `Hypergraph.IsKLoop`,
  `hyperUniversalPoly_of_isKBridge`, `eval₂_hyperUniversalPoly_of_isKBridge_field`,
  `hyperUniversalPoly_of_isKLoop`.
- `thm: conv hyper` (`paper_axv.tex`, lines 1571–1596): `Hypergraph.contractEdges`,
  `hyperCharPoly`, `hyperDualCharPoly`, `hyperTuttePoly_conv_odd`,
  `hyperTuttePoly_conv_even_dualChar`, `hyperTuttePoly_conv_even_char`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2607_16334

open MvPolynomial (X eval₂ eval₂Hom)
open scoped BigOperators Finset
universe u v u₁ v₁ u₂ v₂
variable {V : Type u} {E : Type v} {V₁ : Type u₁} {E₁ : Type v₁} {V₂ : Type u₂} {E₂ : Type v₂}

/-! ### 1. Simplified Universal Polynomial `U'` and Multiplicativity -/

private lemma eval₂_subst {m n : ℕ} {R : Type*} [CommRing R] (f : Fin n → R)
    (g : Fin m → MvPolynomial (Fin n) ℤ) (P : MvPolynomial (Fin m) ℤ) :
    eval₂ (Int.castRingHom R) f (eval₂ MvPolynomial.C g P) =
      eval₂ (Int.castRingHom R) (fun i ↦ eval₂ (Int.castRingHom R) f (g i)) P := by
  induction P using MvPolynomial.induction_on with
  | C z => simp only [MvPolynomial.eval₂_C]
  | add p q hp hq => simp [MvPolynomial.eval₂_add, hp, hq]
  | mul_X p i hp => simp [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, hp]
private lemma mvPolyC_eq_intCast {n : ℕ} : (MvPolynomial.C : ℤ →+* MvPolynomial (Fin n) ℤ) =
    Int.castRingHom (MvPolynomial (Fin n) ℤ) := by ext z; simp

/-- Multiplicativity of `kPolyUniversalPoly k` on external direct sums `P₁.sum P₂`. -/
theorem kPolyUniversalPoly_sum {α β : Type*} {k : ℕ} {P₁ : Polymatroid α} {P₂ : Polymatroid β}
    (h₁ : P₁.IsKPolymatroid k) (h₂ : P₂.IsKPolymatroid k) :
    kPolyUniversalPoly k (P₁.sum P₂) = kPolyUniversalPoly k P₁ * kPolyUniversalPoly k P₂ := by
  classical
  have hg : groundFinset (P₁.sum P₂) = (groundFinset P₁).disjSum (groundFinset P₂) := by
    ext x; cases x <;> simp [Polymatroid.sum_ground]
  let sp (A : Finset (α ⊕ β)) := (A.preimage Sum.inl Sum.inl_injective.injOn,
    A.preimage Sum.inr Sum.inr_injective.injOn)
  rw [kPolyUniversalPoly_def, kPolyUniversalPoly_def, kPolyUniversalPoly_def, hg, Finset.sum_mul]
  simp_rw [Finset.mul_sum]; rw [← Finset.sum_product']; refine Finset.sum_bij (fun A _ ↦ sp A)
    (fun A hA ↦ Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr fun x hx ↦ by
        simp only [sp, Finset.mem_preimage] at hx; simpa using Finset.mem_powerset.mp hA hx,
      Finset.mem_powerset.mpr fun y hy ↦ by
        simp only [sp, Finset.mem_preimage] at hy; simpa using Finset.mem_powerset.mp hA hy⟩)
    (fun A₁ _ A₂ _ hEq ↦ by ext x; cases x with
      | inl a => simpa [sp] using congrArg (a ∈ Prod.fst ·) hEq
      | inr b => simpa [sp] using congrArg (b ∈ Prod.snd ·) hEq)
    (fun p hp ↦ ⟨p.1.disjSum p.2, Finset.mem_powerset.mpr (Finset.disjSum_mono
      (Finset.mem_powerset.mp (Finset.mem_product.mp hp).1)
      (Finset.mem_powerset.mp (Finset.mem_product.mp hp).2)), by ext x <;> simp [sp]⟩)
    fun A hA ↦ ?_
  have hsubA := Finset.mem_powerset.mp hA
  have hA₁ : (sp A).1 ⊆ groundFinset P₁ := fun x hx ↦ by
    simp only [sp, Finset.mem_preimage] at hx; simpa using hsubA hx
  have hA₂ : (sp A).2 ⊆ groundFinset P₂ := fun y hy ↦ by
    simp only [sp, Finset.mem_preimage] at hy; simpa using hsubA hy
  have hcard : A.card = #(sp A).1 + #(sp A).2 := by
    have hds : (sp A).1.disjSum (sp A).2 = A := by ext x; cases x <;> simp [sp]
    conv_lhs => rw [← hds, Finset.card_disjSum]
  set r₁ := P₁.rk ((sp A).1 : Set α); set r₂ := P₂.rk ((sp A).2 : Set β)
  have hr := Polymatroid.sum_r P₁ P₂; have hrk : (P₁.sum P₂).rk (A : Set (α ⊕ β)) = r₁ + r₂ := by
    rw [Polymatroid.sum_rk]; congr 1 <;> congr 1 <;> ext x <;> simp [sp]
  have hle1 : r₁ ≤ P₁.r := P₁.rk_le_r _; have hle2 : r₂ ≤ P₂.r := P₂.rk_le_r _
  have hk1 : r₁ ≤ k * #(sp A).1 := rk_le_mul_card h₁ (sp A).1
  have hk2 : r₂ ≤ k * #(sp A).2 := rk_le_mul_card h₂ (sp A).2
  have hd1 := r_sub_rk_le_k_mul_card_sdiff h₁ hA₁; have hd2 := r_sub_rk_le_k_mul_card_sdiff h₂ hA₂
  have hc1 := Finset.card_le_card hA₁; have hc2 := Finset.card_le_card hA₂
  rw [Finset.card_disjSum, hcard, hr, hrk,
    show #(groundFinset P₁) + #(groundFinset P₂) - (#(sp A).1 + #(sp A).2) =
      (#(groundFinset P₁) - #(sp A).1) + (#(groundFinset P₂) - #(sp A).2) by omega, Nat.mul_add,
    show k * (#(groundFinset P₁) - #(sp A).1) + k * (#(groundFinset P₂) - #(sp A).2) -
      (P₁.r + P₂.r - (r₁ + r₂)) = (k * (#(groundFinset P₁) - #(sp A).1) - (P₁.r - r₁)) +
      (k * (#(groundFinset P₂) - #(sp A).2) - (P₂.r - r₂)) by omega,
    show P₁.r + P₂.r - (r₁ + r₂) = (P₁.r - r₁) + (P₂.r - r₂) by omega, Nat.mul_add,
    show k * #(sp A).1 + k * #(sp A).2 - (r₁ + r₂) =
      (k * #(sp A).1 - r₁) + (k * #(sp A).2 - r₂) by omega,
    pow_add, pow_add, pow_add, pow_add]; ring

/-- Simplified `4`-variable universal invariant `U'(H; x, y, a, b)` (`X 0..X 3`) via `P_H`. -/
noncomputable def hyperSimpleUniversalPoly (k : ℕ) (H : Hypergraph V E) :
    MvPolynomial (Fin 4) ℤ := kPolyUniversalPoly k H.associatedPolymatroid
lemma hyperSimpleUniversalPoly_def (k : ℕ) (H : Hypergraph V E) :
    hyperSimpleUniversalPoly k H = kPolyUniversalPoly k H.associatedPolymatroid := by rfl
/-- Explicit subset-sum expansion of `hyperSimpleUniversalPoly k H` over `H.edges.powerset`. -/
theorem hyperSimpleUniversalPoly_eq_sum (k : ℕ) (H : Hypergraph V E) :
    hyperSimpleUniversalPoly k H = ∑ A ∈ H.edges.powerset,
      (X 2) ^ (k * (H.size - A.card) - (H.compCount A - H.totalCompCount)) *
        (X 3) ^ (H.order - H.compCount A) * (X 0) ^ (H.compCount A - H.totalCompCount) *
        (X 1) ^ (k * A.card - (H.order - H.compCount A)) := by
  rw [hyperSimpleUniversalPoly_def, kPolyUniversalPoly_def, H.groundFinset_associatedPolymatroid,
    ← H.size_def, H.associatedPolymatroid_r]; refine Finset.sum_congr rfl fun A hA ↦ ?_
  have hkA := H.totalCompCount_le_compCount (Finset.mem_powerset.mp hA)
  have hord := H.compCount_le_order A
  rw [H.associatedPolymatroid_rk A, show (H.order - H.totalCompCount) -
    (H.order - H.compCount A) = H.compCount A - H.totalCompCount by omega]
lemma eval₂_hyperSimpleUniversalPoly {R : Type*} [CommRing R] (k : ℕ) (H : Hypergraph V E)
    (x y a b : R) : eval₂ (Int.castRingHom R) ![x, y, a, b] (hyperSimpleUniversalPoly k H) =
      ∑ A ∈ H.edges.powerset, a ^ (k * (H.size - A.card) - (H.compCount A - H.totalCompCount)) *
        b ^ (H.order - H.compCount A) * x ^ (H.compCount A - H.totalCompCount) *
        y ^ (k * A.card - (H.order - H.compCount A)) := by
  rw [hyperSimpleUniversalPoly_eq_sum]; change (eval₂Hom (Int.castRingHom R) ![x, y, a, b]) _ = _
  rw [map_sum]; exact Finset.sum_congr rfl fun A _ ↦ by simp
/-- On any edgeless hypergraph (`H.edges = ∅`), `hyperSimpleUniversalPoly k H = 1`. -/
@[simp] theorem hyperSimpleUniversalPoly_of_edges_eq_empty {k : ℕ} {H : Hypergraph V E}
    (hE : H.edges = ∅) : hyperSimpleUniversalPoly k H = 1 :=
  hyperSimpleUniversalPoly_def k H ▸ kPolyUniversalPoly_of_ground_eq_empty
    (by rw [H.associatedPolymatroid_ground, hE, Finset.coe_empty])
/-- Deletion-contraction recurrence for `hyperSimpleUniversalPoly k` on `(k + 1)`-uniform `H`. -/
theorem hyperSimpleUniversalPoly_rec {k : ℕ} {H : Hypergraph V E} (hH : H.IsUniform (k + 1))
    {e : E} (he : e ∈ H.edges) : hyperSimpleUniversalPoly k H =
      (X 2) ^ (k - H.delta e) * (X 0) ^ H.delta e * hyperSimpleUniversalPoly k (H.deleteEdge e) +
      (X 3) ^ (k - H.multiplicity e) * (X 1) ^ H.multiplicity e *
        hyperSimpleUniversalPoly k (H.contractEdge e) := by
  have heP : e ∈ H.associatedPolymatroid.E := H.associatedPolymatroid_ground ▸ he
  rw [hyperSimpleUniversalPoly_def,
    kPolyUniversalPoly_rec (H.isKPolymatroid_associatedPolymatroid hH) heP,
    H.polyDelta_associatedPolymatroid e, H.polyMult_associatedPolymatroid hH he,
    ← H.associatedPolymatroid_deleteEdge e, ← H.associatedPolymatroid_contractEdge e,
    ← hyperSimpleUniversalPoly_def, ← hyperSimpleUniversalPoly_def]

/-- Polymatroid-rank specialization of `hyperSimpleUniversalPoly k H` to `hyperTuttePoly H`. -/
theorem eval₂_hyperSimpleUniversalPoly_eq_hyperTuttePoly_r {R : Type*} [CommRing R] {k : ℕ}
    {H : Hypergraph V E} (hH : H.IsUniform (k + 1)) {x y a b aInv bInv : R}
    (ha : a * aInv = 1) (hb : b * bInv = 1) :
    eval₂ (Int.castRingHom R) ![x, y, a, b] (hyperSimpleUniversalPoly k H) =
      a ^ (k * H.size - H.associatedPolymatroid.r) * b ^ H.associatedPolymatroid.r *
        eval₂ (Int.castRingHom R) ![x * bInv + 1, y * aInv + 1] (hyperTuttePoly H) := by
  rw [hyperSimpleUniversalPoly_def,
    eval₂_kPolyUniversalPoly_eq_kPolyTutte (H.isKPolymatroid_associatedPolymatroid hH) ha hb,
    H.card_ground_associatedPolymatroid, hyperTuttePoly_eq_kPolyTutte_of_isUniform hH,
    show (x + b) * bInv = x * bInv + 1 by rw [add_mul, hb],
    show (y + a) * aInv = y * aInv + 1 by rw [add_mul, ha]]
/-- Hypergraph-parameter specialization of `hyperSimpleUniversalPoly k H` to `hyperTuttePoly`. -/
theorem eval₂_hyperSimpleUniversalPoly_eq_hyperTuttePoly {R : Type*} [CommRing R] {k : ℕ}
    {H : Hypergraph V E} (hH : H.IsUniform (k + 1)) {x y a b aInv bInv : R}
    (ha : a * aInv = 1) (hb : b * bInv = 1) :
    eval₂ (Int.castRingHom R) ![x, y, a, b] (hyperSimpleUniversalPoly k H) =
      a ^ (k * H.size + H.totalCompCount - H.order) * b ^ (H.order - H.totalCompCount) *
        eval₂ (Int.castRingHom R) ![x * bInv + 1, y * aInv + 1] (hyperTuttePoly H) := by
  rw [eval₂_hyperSimpleUniversalPoly_eq_hyperTuttePoly_r hH ha hb, H.associatedPolymatroid_r]
  have hord : H.totalCompCount ≤ H.order := H.totalCompCount_def ▸ H.compCount_le_order H.edges
  have hr_le : H.order - H.totalCompCount ≤ k * H.size := by
    have h := (H.isKPolymatroid_associatedPolymatroid hH).r_le_mul_ncard
    rwa [H.associatedPolymatroid_r, H.card_ground_associatedPolymatroid] at h
  rw [show k * H.size - (H.order - H.totalCompCount) =
    k * H.size + H.totalCompCount - H.order by omega]
/-- Field specialization of `hyperSimpleUniversalPoly k H` for `a ≠ 0` and `b ≠ 0`. -/
theorem eval₂_hyperSimpleUniversalPoly_eq_hyperTuttePoly_field {K : Type*} [Field K] {k : ℕ}
    {H : Hypergraph V E} (hH : H.IsUniform (k + 1)) {x y a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    eval₂ (Int.castRingHom K) ![x, y, a, b] (hyperSimpleUniversalPoly k H) =
      a ^ (k * H.size + H.totalCompCount - H.order) * b ^ (H.order - H.totalCompCount) *
        eval₂ (Int.castRingHom K) ![x / b + 1, y / a + 1] (hyperTuttePoly H) := by
  rw [eval₂_hyperSimpleUniversalPoly_eq_hyperTuttePoly hH
    (mul_inv_cancel₀ ha) (mul_inv_cancel₀ hb), ← div_eq_mul_inv, ← div_eq_mul_inv]

/-- Multiplicativity of `hyperSimpleUniversalPoly k` over disjoint unions. -/
theorem hyperSimpleUniversalPoly_disjointUnion {k : ℕ} {H₁ : Hypergraph V₁ E₁}
    {H₂ : Hypergraph V₂ E₂} (h₁ : H₁.IsUniform (k + 1)) (h₂ : H₂.IsUniform (k + 1)) :
    hyperSimpleUniversalPoly k (H₁.disjointUnion H₂) =
      hyperSimpleUniversalPoly k H₁ * hyperSimpleUniversalPoly k H₂ := by
  rw [hyperSimpleUniversalPoly_def, H₁.associatedPolymatroid_disjointUnion H₂,
    kPolyUniversalPoly_sum (H₁.isKPolymatroid_associatedPolymatroid h₁)
      (H₂.isKPolymatroid_associatedPolymatroid h₂),
    ← hyperSimpleUniversalPoly_def, ← hyperSimpleUniversalPoly_def]
/-- Multiplicativity of `hyperSimpleUniversalPoly k` over one-vertex joins. -/
theorem hyperSimpleUniversalPoly_vertexJoin {k : ℕ} {H₁ : Hypergraph V₁ E₁}
    {H₂ : Hypergraph V₂ E₂} (h₁ : H₁.IsUniform (k + 1)) (h₂ : H₂.IsUniform (k + 1))
    {v₁ : V₁} {v₂ : V₂} (hv₁ : v₁ ∈ H₁.verts) (hv₂ : v₂ ∈ H₂.verts) :
    hyperSimpleUniversalPoly k (H₁.vertexJoin H₂ v₁ v₂) =
      hyperSimpleUniversalPoly k H₁ * hyperSimpleUniversalPoly k H₂ := by
  rw [hyperSimpleUniversalPoly_def, H₁.associatedPolymatroid_vertexJoin hv₁ hv₂,
    kPolyUniversalPoly_sum (H₁.isKPolymatroid_associatedPolymatroid h₁)
      (H₂.isKPolymatroid_associatedPolymatroid h₂),
    ← hyperSimpleUniversalPoly_def, ← hyperSimpleUniversalPoly_def]

/-! ### 2. Full `5`-Variable Universal Polynomial `U`, Uniqueness, and Corollaries -/

/-- The `5`-variable universal `(k + 1)`-uniform hypergraph polynomial `U(H; x, y, α, a, b)`
(`X 0..X 4`), defined by `α ^ κ(H) * U'(H; α x, y, a, b)`. -/
noncomputable def hyperUniversalPoly (k : ℕ) (H : Hypergraph V E) : MvPolynomial (Fin 5) ℤ :=
  (X 2) ^ H.totalCompCount *
    eval₂ MvPolynomial.C ![X 2 * X 0, X 1, X 3, X 4] (hyperSimpleUniversalPoly k H)
lemma hyperUniversalPoly_def (k : ℕ) (H : Hypergraph V E) :
    hyperUniversalPoly k H = (X 2) ^ H.totalCompCount *
      eval₂ MvPolynomial.C ![X 2 * X 0, X 1, X 3, X 4] (hyperSimpleUniversalPoly k H) := by rfl
/-- Explicit subset-sum expansion of `hyperUniversalPoly k H` over `H.edges.powerset`. -/
theorem hyperUniversalPoly_eq_sum (k : ℕ) (H : Hypergraph V E) :
    hyperUniversalPoly k H = ∑ A ∈ H.edges.powerset, (X 2) ^ H.compCount A *
      (X 3) ^ (k * (H.size - A.card) - (H.compCount A - H.totalCompCount)) *
      (X 4) ^ (H.order - H.compCount A) * (X 0) ^ (H.compCount A - H.totalCompCount) *
      (X 1) ^ (k * A.card - (H.order - H.compCount A)) := by
  rw [hyperUniversalPoly_def, hyperSimpleUniversalPoly_eq_sum, MvPolynomial.eval₂_sum,
    Finset.mul_sum]; refine Finset.sum_congr rfl fun A hA ↦ ?_
  have hkA := H.totalCompCount_le_compCount (Finset.mem_powerset.mp hA)
  simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hα : (X 2 : MvPolynomial (Fin 5) ℤ) ^ H.totalCompCount *
      (X 2) ^ (H.compCount A - H.totalCompCount) = (X 2) ^ H.compCount A := by
    rw [← pow_add, Nat.add_sub_of_le hkA]
  rw [mul_pow, ← hα]; ring
private lemma eval₂_hyperUniversalPoly_eq_simple {R : Type*} [CommRing R] (k : ℕ)
    (H : Hypergraph V E) (x y α a b : R) :
    eval₂ (Int.castRingHom R) ![x, y, α, a, b] (hyperUniversalPoly k H) = α ^ H.totalCompCount *
      eval₂ (Int.castRingHom R) ![α * x, y, a, b] (hyperSimpleUniversalPoly k H) := by
  rw [hyperUniversalPoly_def, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_pow,
    MvPolynomial.eval₂_X, Matrix.cons_val_two, eval₂_subst]; congr 2; ext i; fin_cases i <;> simp
lemma eval₂_hyperUniversalPoly {R : Type*} [CommRing R] (k : ℕ) (H : Hypergraph V E)
    (x y α a b : R) : eval₂ (Int.castRingHom R) ![x, y, α, a, b] (hyperUniversalPoly k H) =
      ∑ A ∈ H.edges.powerset, α ^ H.compCount A *
        a ^ (k * (H.size - A.card) - (H.compCount A - H.totalCompCount)) *
        b ^ (H.order - H.compCount A) * x ^ (H.compCount A - H.totalCompCount) *
        y ^ (k * A.card - (H.order - H.compCount A)) := by
  rw [hyperUniversalPoly_eq_sum]; change (eval₂Hom (Int.castRingHom R) ![x, y, α, a, b]) _ = _
  rw [map_sum]; exact Finset.sum_congr rfl fun A _ ↦ by simp
/-- On an edgeless hypergraph (`H.edges = ∅`), `hyperUniversalPoly k H = α ^ v(H)`. -/
@[simp] theorem hyperUniversalPoly_of_edges_eq_empty {k : ℕ} {H : Hypergraph V E}
    (hE : H.edges = ∅) : hyperUniversalPoly k H = (X 2) ^ H.order := by
  rw [hyperUniversalPoly_def, hyperSimpleUniversalPoly_of_edges_eq_empty hE,
    H.totalCompCount_def, hE, H.compCount_empty, MvPolynomial.eval₂_one, mul_one]
/-- Deletion-contraction recurrence for `hyperUniversalPoly k` on `(k + 1)`-uniform `H`. -/
theorem hyperUniversalPoly_rec {k : ℕ} {H : Hypergraph V E} (hH : H.IsUniform (k + 1))
    {e : E} (he : e ∈ H.edges) : hyperUniversalPoly k H =
      (X 3) ^ (k - H.delta e) * (X 0) ^ H.delta e * hyperUniversalPoly k (H.deleteEdge e) +
      (X 4) ^ (k - H.multiplicity e) * (X 1) ^ H.multiplicity e *
        hyperUniversalPoly k (H.contractEdge e) := by
  rw [hyperUniversalPoly_def, hyperUniversalPoly_def, hyperUniversalPoly_def,
    hyperSimpleUniversalPoly_rec hH he]
  simp only [MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_pow,
    MvPolynomial.eval₂_X, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [mul_pow, ← H.delta_add_totalCompCount e, H.contractEdge_totalCompCount he, pow_add]; ring
private lemma eval₂_hyperUniversalPoly_rec {R : Type*} [CommRing R] {k : ℕ} {H : Hypergraph V E}
    (hH : H.IsUniform (k + 1)) {e : E} (he : e ∈ H.edges) (x y α a b : R) :
    eval₂ (Int.castRingHom R) ![x, y, α, a, b] (hyperUniversalPoly k H) =
      a ^ (k - H.delta e) * x ^ H.delta e *
        eval₂ (Int.castRingHom R) ![x, y, α, a, b] (hyperUniversalPoly k (H.deleteEdge e)) +
      b ^ (k - H.multiplicity e) * y ^ H.multiplicity e *
        eval₂ (Int.castRingHom R) ![x, y, α, a, b] (hyperUniversalPoly k (H.contractEdge e)) := by
  change (eval₂Hom (Int.castRingHom R) ![x, y, α, a, b]) _ = _; rw [hyperUniversalPoly_rec hH he]
  simp

/-- Uniqueness of invariants with `U(H) = α ^ v(H)` on `H.edges = ∅` and `(Δ, m)` recurrence. -/
theorem hyperUniversal_unique {k : ℕ} {C : ∀ {W : Type u}, Hypergraph W E → Prop}
    (hC_del : ∀ {W} {H : Hypergraph W E}, C H → ∀ e ∈ H.edges, C (H.deleteEdge e))
    (hC_con : ∀ {W} {H : Hypergraph W E}, C H → ∀ e ∈ H.edges, C (H.contractEdge e))
    {R : Type*} [CommRing R] {x y α a b : R} (U₁ U₂ : ∀ {W : Type u}, Hypergraph W E → R)
    (h₁_emp : ∀ {W} {H : Hypergraph W E}, C H → H.edges = ∅ → U₁ H = α ^ H.order)
    (h₂_emp : ∀ {W} {H : Hypergraph W E}, C H → H.edges = ∅ → U₂ H = α ^ H.order)
    (h₁_rec : ∀ {W} {H : Hypergraph W E}, C H → ∀ e ∈ H.edges,
      U₁ H = a ^ (k - H.delta e) * x ^ H.delta e * U₁ (H.deleteEdge e) +
        b ^ (k - H.multiplicity e) * y ^ H.multiplicity e * U₁ (H.contractEdge e))
    (h₂_rec : ∀ {W} {H : Hypergraph W E}, C H → ∀ e ∈ H.edges,
      U₂ H = a ^ (k - H.delta e) * x ^ H.delta e * U₂ (H.deleteEdge e) +
        b ^ (k - H.multiplicity e) * y ^ H.multiplicity e * U₂ (H.contractEdge e)) :
    ∀ {W} {H : Hypergraph W E}, C H → U₁ H = U₂ H := by
  suffices h : ∀ (n : ℕ) {W} (H : Hypergraph W E), C H → H.size = n → U₁ H = U₂ H from
    fun {W H} hCH ↦ h H.size H hCH rfl; intro n; induction n with
  | zero => intro W H hCH hsz; have hE : H.edges = ∅ := Finset.card_eq_zero.mp (H.size_def ▸ hsz)
            exact (h₁_emp hCH hE).trans (h₂_emp hCH hE).symm
  | succ m ih =>
    intro W H hCH hsz; obtain ⟨e, he⟩ := Finset.card_pos.mp (by rw [← H.size_def, hsz]; omega)
    rw [h₁_rec hCH e he, h₂_rec hCH e he,
      ih _ (hC_del hCH e he) (by have := H.deleteEdge_size he; omega),
      ih _ (hC_con hCH e he) (by have := H.contractEdge_size he; omega)]
/-- Uniqueness of invariants with edgeless value `1` and `(Δ(e), m(e))` recurrence on `C`. -/
theorem hyperSimpleUniversal_unique {k : ℕ} {C : ∀ {W : Type u}, Hypergraph W E → Prop}
    (hC_del : ∀ {W} {H : Hypergraph W E}, C H → ∀ e ∈ H.edges, C (H.deleteEdge e))
    (hC_con : ∀ {W} {H : Hypergraph W E}, C H → ∀ e ∈ H.edges, C (H.contractEdge e))
    {R : Type*} [CommRing R] {x y a b : R} (U₁ U₂ : ∀ {W : Type u}, Hypergraph W E → R)
    (h₁_emp : ∀ {W} {H : Hypergraph W E}, C H → H.edges = ∅ → U₁ H = 1)
    (h₂_emp : ∀ {W} {H : Hypergraph W E}, C H → H.edges = ∅ → U₂ H = 1)
    (h₁_rec : ∀ {W} {H : Hypergraph W E}, C H → ∀ e ∈ H.edges,
      U₁ H = a ^ (k - H.delta e) * x ^ H.delta e * U₁ (H.deleteEdge e) +
        b ^ (k - H.multiplicity e) * y ^ H.multiplicity e * U₁ (H.contractEdge e))
    (h₂_rec : ∀ {W} {H : Hypergraph W E}, C H → ∀ e ∈ H.edges,
      U₂ H = a ^ (k - H.delta e) * x ^ H.delta e * U₂ (H.deleteEdge e) +
        b ^ (k - H.multiplicity e) * y ^ H.multiplicity e * U₂ (H.contractEdge e)) :
    ∀ {W} {H : Hypergraph W E}, C H → U₁ H = U₂ H :=
  hyperUniversal_unique (α := 1) hC_del hC_con U₁ U₂ (fun hCH hE ↦ by rw [h₁_emp hCH hE, one_pow])
    (fun hCH hE ↦ by rw [h₂_emp hCH hE, one_pow]) h₁_rec h₂_rec
/-- Polynomial universality of `hyperSimpleUniversalPoly k` on a minor-closed uniform class. -/
theorem hyperSimpleUniversalPoly_unique {k : ℕ} {C : ∀ {W : Type u}, Hypergraph W E → Prop}
    (hC_unif : ∀ {W} {H : Hypergraph W E}, C H → H.IsUniform (k + 1))
    (hC_del : ∀ {W} {H : Hypergraph W E}, C H → ∀ e ∈ H.edges, C (H.deleteEdge e))
    (hC_con : ∀ {W} {H : Hypergraph W E}, C H → ∀ e ∈ H.edges, C (H.contractEdge e))
    (U : ∀ {W : Type u}, Hypergraph W E → MvPolynomial (Fin 4) ℤ)
    (h_emp : ∀ {W} {H : Hypergraph W E}, C H → H.edges = ∅ → U H = 1)
    (h_rec : ∀ {W} {H : Hypergraph W E}, C H → ∀ e ∈ H.edges,
      U H = (X 2) ^ (k - H.delta e) * (X 0) ^ H.delta e * U (H.deleteEdge e) +
        (X 3) ^ (k - H.multiplicity e) * (X 1) ^ H.multiplicity e * U (H.contractEdge e)) :
    ∀ {W} {H : Hypergraph W E}, C H → U H = hyperSimpleUniversalPoly k H :=
  hyperSimpleUniversal_unique hC_del hC_con U (fun H ↦ hyperSimpleUniversalPoly k H) h_emp
    (fun _ hE ↦ hyperSimpleUniversalPoly_of_edges_eq_empty hE)
    h_rec (fun hCH _ he ↦ hyperSimpleUniversalPoly_rec (hC_unif hCH) he)
/-- Recipe form of full universality on a minor-closed `(k + 1)`-uniform hypergraph class `C`. -/
theorem eq_eval₂_hyperUniversalPoly {k : ℕ} {C : ∀ {W : Type u}, Hypergraph W E → Prop}
    (hC_unif : ∀ {W} {H : Hypergraph W E}, C H → H.IsUniform (k + 1))
    (hC_del : ∀ {W} {H : Hypergraph W E}, C H → ∀ e ∈ H.edges, C (H.deleteEdge e))
    (hC_con : ∀ {W} {H : Hypergraph W E}, C H → ∀ e ∈ H.edges, C (H.contractEdge e))
    {R : Type*} [CommRing R] {x y α a b : R} (U : ∀ {W : Type u}, Hypergraph W E → R)
    (h_emp : ∀ {W} {H : Hypergraph W E}, C H → H.edges = ∅ → U H = α ^ H.order)
    (h_rec : ∀ {W} {H : Hypergraph W E}, C H → ∀ e ∈ H.edges,
      U H = a ^ (k - H.delta e) * x ^ H.delta e * U (H.deleteEdge e) +
        b ^ (k - H.multiplicity e) * y ^ H.multiplicity e * U (H.contractEdge e)) :
    ∀ {W} {H : Hypergraph W E}, C H →
      U H = eval₂ (Int.castRingHom R) ![x, y, α, a, b] (hyperUniversalPoly k H) :=
  hyperUniversal_unique hC_del hC_con U
    (fun H ↦ eval₂ (Int.castRingHom R) ![x, y, α, a, b] (hyperUniversalPoly k H)) h_emp
    (fun _ hE ↦ by rw [hyperUniversalPoly_of_edges_eq_empty hE]; simp)
    h_rec (fun hCH _ he ↦ eval₂_hyperUniversalPoly_rec (hC_unif hCH) he x y α a b)
/-- Polynomial universality of `hyperUniversalPoly k` on a minor-closed uniform class `C`. -/
theorem hyperUniversalPoly_unique {k : ℕ} {C : ∀ {W : Type u}, Hypergraph W E → Prop}
    (hC_unif : ∀ {W} {H : Hypergraph W E}, C H → H.IsUniform (k + 1))
    (hC_del : ∀ {W} {H : Hypergraph W E}, C H → ∀ e ∈ H.edges, C (H.deleteEdge e))
    (hC_con : ∀ {W} {H : Hypergraph W E}, C H → ∀ e ∈ H.edges, C (H.contractEdge e))
    (U : ∀ {W : Type u}, Hypergraph W E → MvPolynomial (Fin 5) ℤ)
    (h_emp : ∀ {W} {H : Hypergraph W E}, C H → H.edges = ∅ → U H = (X 2) ^ H.order)
    (h_rec : ∀ {W} {H : Hypergraph W E}, C H → ∀ e ∈ H.edges,
      U H = (X 3) ^ (k - H.delta e) * (X 0) ^ H.delta e * U (H.deleteEdge e) +
        (X 4) ^ (k - H.multiplicity e) * (X 1) ^ H.multiplicity e * U (H.contractEdge e)) :
    ∀ {W} {H : Hypergraph W E}, C H → U H = hyperUniversalPoly k H :=
  hyperUniversal_unique hC_del hC_con U (fun H ↦ hyperUniversalPoly k H) h_emp
    (fun _ hE ↦ hyperUniversalPoly_of_edges_eq_empty hE)
    h_rec (fun hCH _ he ↦ hyperUniversalPoly_rec (hC_unif hCH) he)

/-- Closed-form Tutte specialization of `hyperUniversalPoly k H` for invertible `a, b` in `R`. -/
theorem eval₂_hyperUniversalPoly_eq_hyperTuttePoly {R : Type*} [CommRing R] {k : ℕ}
    {H : Hypergraph V E} (hH : H.IsUniform (k + 1)) {x y α a b aInv bInv : R}
    (ha : a * aInv = 1) (hb : b * bInv = 1) :
    eval₂ (Int.castRingHom R) ![x, y, α, a, b] (hyperUniversalPoly k H) =
      α ^ H.totalCompCount * a ^ (k * H.size + H.totalCompCount - H.order) *
        b ^ (H.order - H.totalCompCount) *
        eval₂ (Int.castRingHom R) ![α * x * bInv + 1, y * aInv + 1] (hyperTuttePoly H) := by
  rw [eval₂_hyperUniversalPoly_eq_simple,
    eval₂_hyperSimpleUniversalPoly_eq_hyperTuttePoly hH ha hb]; ring
/-- Field version of the closed-form Tutte specialization of `hyperUniversalPoly k H`. -/
theorem eval₂_hyperUniversalPoly_eq_hyperTuttePoly_field {K : Type*} [Field K] {k : ℕ}
    {H : Hypergraph V E} (hH : H.IsUniform (k + 1)) {x y α a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    eval₂ (Int.castRingHom K) ![x, y, α, a, b] (hyperUniversalPoly k H) =
      α ^ H.totalCompCount * a ^ (k * H.size + H.totalCompCount - H.order) *
        b ^ (H.order - H.totalCompCount) *
        eval₂ (Int.castRingHom K) ![α * x / b + 1, y / a + 1] (hyperTuttePoly H) := by
  rw [eval₂_hyperUniversalPoly_eq_hyperTuttePoly hH
    (mul_inv_cancel₀ ha) (mul_inv_cancel₀ hb), ← div_eq_mul_inv, ← div_eq_mul_inv]
/-- Specialization of `hyperUniversalPoly k H` at `(α, a, b) = (1, 1, 1)` in `R`. -/
theorem eval₂_hyperUniversalPoly_ones {R : Type*} [CommRing R] {k : ℕ} {H : Hypergraph V E}
    (hH : H.IsUniform (k + 1)) (x y : R) :
    eval₂ (Int.castRingHom R) ![x, y, 1, 1, 1] (hyperUniversalPoly k H) =
      eval₂ (Int.castRingHom R) ![x + 1, y + 1] (hyperTuttePoly H) := by
  simpa using eval₂_hyperUniversalPoly_eq_hyperTuttePoly hH (x := x) (y := y) (α := 1)
    (mul_one (1 : R)) (mul_one (1 : R))
/-- Polynomial specialization `U(H; x, y, 1, 1, 1) = T_HG(H; x + 1, y + 1)` on uniform `H`. -/
theorem hyperUniversalPoly_ones {k : ℕ} {H : Hypergraph V E} (hH : H.IsUniform (k + 1)) :
    eval₂ MvPolynomial.C ![X₂, Y₂, 1, 1, 1] (hyperUniversalPoly k H) =
      eval₂ MvPolynomial.C ![X₂ + 1, Y₂ + 1] (hyperTuttePoly H) := by
  simpa only [mvPolyC_eq_intCast] using eval₂_hyperUniversalPoly_ones hH X₂ Y₂
/-- Uniqueness characterization of `T_HG(H; x + 1, y + 1)` via the `(1, 1, 1)` reduction rules. -/
theorem hyperTuttePoly_shifted_unique {k : ℕ} {C : ∀ {W : Type u}, Hypergraph W E → Prop}
    (hC_unif : ∀ {W} {H : Hypergraph W E}, C H → H.IsUniform (k + 1))
    (hC_del : ∀ {W} {H : Hypergraph W E}, C H → ∀ e ∈ H.edges, C (H.deleteEdge e))
    (hC_con : ∀ {W} {H : Hypergraph W E}, C H → ∀ e ∈ H.edges, C (H.contractEdge e))
    {R : Type*} [CommRing R] {x y : R} (U : ∀ {W : Type u}, Hypergraph W E → R)
    (h_emp : ∀ {W} {H : Hypergraph W E}, C H → H.edges = ∅ → U H = 1)
    (h_rec : ∀ {W} {H : Hypergraph W E}, C H → ∀ e ∈ H.edges,
      U H = x ^ H.delta e * U (H.deleteEdge e) + y ^ H.multiplicity e * U (H.contractEdge e)) :
    ∀ {W} {H : Hypergraph W E}, C H →
      U H = eval₂ (Int.castRingHom R) ![x + 1, y + 1] (hyperTuttePoly H) := fun {W H} hCH ↦ by
  rw [eq_eval₂_hyperUniversalPoly (k := k) hC_unif hC_del hC_con (x := x) (y := y) (α := 1)
    (a := 1) (b := 1) U (fun hC hE ↦ by rw [h_emp hC hE, one_pow])
    (fun hC e he ↦ by simp [h_rec hC e he]) hCH, eval₂_hyperUniversalPoly_ones (hC_unif hCH)]
/-- Multiplicativity of `hyperUniversalPoly k` over disjoint unions of uniform hypergraphs. -/
theorem hyperUniversalPoly_disjointUnion {k : ℕ} {H₁ : Hypergraph V₁ E₁} {H₂ : Hypergraph V₂ E₂}
    (h₁ : H₁.IsUniform (k + 1)) (h₂ : H₂.IsUniform (k + 1)) :
    hyperUniversalPoly k (H₁.disjointUnion H₂) =
      hyperUniversalPoly k H₁ * hyperUniversalPoly k H₂ := by
  rw [hyperUniversalPoly_def, hyperUniversalPoly_def, hyperUniversalPoly_def,
    H₁.disjointUnion_totalCompCount H₂, pow_add,
    hyperSimpleUniversalPoly_disjointUnion h₁ h₂, MvPolynomial.eval₂_mul]; ring
/-- At `α = 1`, `hyperUniversalPoly k` is multiplicative over one-vertex joins in `R`. -/
theorem eval₂_hyperUniversalPoly_vertexJoin_alpha_one {R : Type*} [CommRing R] {k : ℕ}
    {H₁ : Hypergraph V₁ E₁} {H₂ : Hypergraph V₂ E₂}
    (h₁ : H₁.IsUniform (k + 1)) (h₂ : H₂.IsUniform (k + 1))
    {v₁ : V₁} {v₂ : V₂} (hv₁ : v₁ ∈ H₁.verts) (hv₂ : v₂ ∈ H₂.verts) (x y a b : R) :
    eval₂ (Int.castRingHom R) ![x, y, 1, a, b] (hyperUniversalPoly k (H₁.vertexJoin H₂ v₁ v₂)) =
      eval₂ (Int.castRingHom R) ![x, y, 1, a, b] (hyperUniversalPoly k H₁) *
        eval₂ (Int.castRingHom R) ![x, y, 1, a, b] (hyperUniversalPoly k H₂) := by
  simp only [eval₂_hyperUniversalPoly_eq_simple, one_pow, one_mul]
  change (eval₂Hom (Int.castRingHom R) ![x, y, a, b]) _ = _
  rw [hyperSimpleUniversalPoly_vertexJoin h₁ h₂ hv₁ hv₂, map_mul]; rfl

/-! ### 3. `k`-Bridges and `k`-Loops on Uniform Hypergraphs -/

namespace Hypergraph
/-- An active hyperedge `e ∈ E(H)` is a `k`-bridge of `H` if `Δ(e) = k`. -/
def IsKBridge (k : ℕ) (H : Hypergraph V E) (e : E) : Prop := e ∈ H.edges ∧ H.delta e = k
@[simp] lemma isKBridge_iff (k : ℕ) (H : Hypergraph V E) (e : E) :
    H.IsKBridge k e ↔ e ∈ H.edges ∧ H.delta e = k := by rfl
/-- An active hyperedge `e ∈ E(H)` is a `k`-loop of `H` if `m(e) = k`. -/
def IsKLoop (k : ℕ) (H : Hypergraph V E) (e : E) : Prop := e ∈ H.edges ∧ H.multiplicity e = k
@[simp] lemma isKLoop_iff (k : ℕ) (H : Hypergraph V E) (e : E) :
    H.IsKLoop k e ↔ e ∈ H.edges ∧ H.multiplicity e = k := by rfl
/-- On any `(k + 1)`-uniform hypergraph `H` and `e ∈ H.edges`, `Δ(e) + m(e) ≤ k`. -/
theorem delta_add_multiplicity_le_of_isUniform {k : ℕ} {H : Hypergraph V E}
    (hH : H.IsUniform (k + 1)) {e : E} (he : e ∈ H.edges) : H.delta e + H.multiplicity e ≤ k := by
  let P := H.associatedPolymatroid; have heP : e ∈ P.E := H.associatedPolymatroid_ground ▸ he
  have hP : P.IsKPolymatroid k := H.isKPolymatroid_associatedPolymatroid hH
  have hsub : P.r ≤ P.rk (P.E \ {e}) + P.rk {e} := by
    have h := P.rk_union_le_add (P.E \ {e}) {e}
    rwa [Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr heP), P.rk_ground] at h
  have hdel := polyDelta_eq P e; have hmul := polyMult_def k P e; have hrk_le := hP e heP
  rw [← H.polyDelta_associatedPolymatroid e, ← H.polyMult_associatedPolymatroid hH he]
  change polyDelta P e + polyMult k P e ≤ k; omega
/-- On a `(k + 1)`-uniform hypergraph, `e` is a `k`-bridge iff it has type `(k, 0)`. -/
theorem isKBridge_iff_type {k : ℕ} {H : Hypergraph V E} (hH : H.IsUniform (k + 1)) (e : E) :
    H.IsKBridge k e ↔ e ∈ H.edges ∧ H.delta e = k ∧ H.multiplicity e = 0 := by
  rw [isKBridge_iff]; refine ⟨fun ⟨he, hd⟩ ↦ ⟨he, hd, ?_⟩, fun ⟨he, hd, _⟩ ↦ ⟨he, hd⟩⟩
  have := H.delta_add_multiplicity_le_of_isUniform hH he; omega
/-- On a `(k + 1)`-uniform hypergraph, `e` is a `k`-loop iff it has type `(0, k)`. -/
theorem isKLoop_iff_type {k : ℕ} {H : Hypergraph V E} (hH : H.IsUniform (k + 1)) (e : E) :
    H.IsKLoop k e ↔ e ∈ H.edges ∧ H.delta e = 0 ∧ H.multiplicity e = k := by
  rw [isKLoop_iff]; refine ⟨fun ⟨he, hm⟩ ↦ ⟨he, ?_, hm⟩, fun ⟨he, _, hm⟩ ↦ ⟨he, hm⟩⟩
  have := H.delta_add_multiplicity_le_of_isUniform hH he; omega
end Hypergraph

private lemma deleteEdge_associatedPolymatroid_eq {k : ℕ} {H : Hypergraph V E}
    (hH : H.IsUniform (k + 1)) {e : E}
    (h : IsKLoop k H.associatedPolymatroid e ∨ IsKColoop k H.associatedPolymatroid e) :
    (H.deleteEdge e).associatedPolymatroid = (H.contractEdge e).associatedPolymatroid := by
  rw [H.associatedPolymatroid_deleteEdge, H.associatedPolymatroid_contractEdge]
  exact delete_eq_contract_of_isKLoop_or_isKColoop (H.isKPolymatroid_associatedPolymatroid hH) h
/-- Deleting vs. contracting a `k`-bridge in `hyperUniversalPoly`: `U(H \ e) = α^k * U(H / e)`. -/
theorem hyperUniversalPoly_deleteEdge_of_isKBridge {k : ℕ} {H : Hypergraph V E}
    (hH : H.IsUniform (k + 1)) {e : E} (hb : H.IsKBridge k e) :
    hyperUniversalPoly k (H.deleteEdge e) =
      (X 2) ^ k * hyperUniversalPoly k (H.contractEdge e) := by
  obtain ⟨he, hdel, hmul⟩ := (H.isKBridge_iff_type hH e).mp hb
  have hP := deleteEdge_associatedPolymatroid_eq hH (Or.inr ⟨H.associatedPolymatroid_ground ▸ he,
    (H.polyDelta_associatedPolymatroid e).trans hdel,
    (H.polyMult_associatedPolymatroid hH he).trans hmul⟩)
  have htot : (H.deleteEdge e).totalCompCount = k + H.totalCompCount := by
    rw [← H.delta_add_totalCompCount e, hdel]
  rw [hyperUniversalPoly_def, hyperUniversalPoly_def, hyperSimpleUniversalPoly_def,
    hyperSimpleUniversalPoly_def, hP, htot, H.contractEdge_totalCompCount he, pow_add, mul_assoc]
/-- Polynomial `k`-bridge identity: `α ^ k * U(H) = ((α * x) ^ k + b ^ k) * U(H \ e)`. -/
theorem hyperUniversalPoly_of_isKBridge {k : ℕ} {H : Hypergraph V E}
    (hH : H.IsUniform (k + 1)) {e : E} (hb : H.IsKBridge k e) :
    (X 2) ^ k * hyperUniversalPoly k H =
      ((X 2 * X 0) ^ k + (X 4) ^ k) * hyperUniversalPoly k (H.deleteEdge e) := by
  obtain ⟨he, hdel, hmul⟩ := (H.isKBridge_iff_type hH e).mp hb
  rw [hyperUniversalPoly_rec hH he, hdel, hmul, Nat.sub_self, Nat.sub_zero, pow_zero, pow_zero,
    one_mul, mul_one, mul_add]
  calc (X 2) ^ k * ((X 0) ^ k * hyperUniversalPoly k (H.deleteEdge e)) +
        (X 2) ^ k * ((X 4) ^ k * hyperUniversalPoly k (H.contractEdge e))
      = (X 2 * X 0) ^ k * hyperUniversalPoly k (H.deleteEdge e) +
          (X 4) ^ k * ((X 2) ^ k * hyperUniversalPoly k (H.contractEdge e)) := by
          rw [mul_pow]; ring
    _ = _ := by rw [← hyperUniversalPoly_deleteEdge_of_isKBridge hH hb, add_mul]
/-- Ring evaluation of `hyperUniversalPoly k H` at a `k`-bridge when `α * αInv = 1`. -/
theorem eval₂_hyperUniversalPoly_of_isKBridge {R : Type*} [CommRing R] {k : ℕ}
    {H : Hypergraph V E} (hH : H.IsUniform (k + 1)) {e : E} (hb : H.IsKBridge k e)
    {x y α αInv a b : R} (hα : α * αInv = 1) :
    eval₂ (Int.castRingHom R) ![x, y, α, a, b] (hyperUniversalPoly k H) =
      (x ^ k + (b * αInv) ^ k) *
        eval₂ (Int.castRingHom R) ![x, y, α, a, b] (hyperUniversalPoly k (H.deleteEdge e)) := by
  have h : α ^ k * eval₂ (Int.castRingHom R) ![x, y, α, a, b] (hyperUniversalPoly k H) =
      ((α * x) ^ k + b ^ k) *
        eval₂ (Int.castRingHom R) ![x, y, α, a, b] (hyperUniversalPoly k (H.deleteEdge e)) := by
    simpa [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_add, MvPolynomial.eval₂_pow,
      MvPolynomial.eval₂_X] using congrArg (eval₂ (Int.castRingHom R) ![x, y, α, a, b])
      (hyperUniversalPoly_of_isKBridge hH hb)
  have hc : αInv ^ k * α ^ k = 1 := by rw [← mul_pow, mul_comm, hα, one_pow]
  calc eval₂ (Int.castRingHom R) ![x, y, α, a, b] (hyperUniversalPoly k H) = αInv ^ k * (α ^ k *
        eval₂ (Int.castRingHom R) ![x, y, α, a, b] (hyperUniversalPoly k H)) := by
          rw [← mul_assoc, hc, one_mul]
    _ = (αInv ^ k * ((α * x) ^ k + b ^ k)) * eval₂ (Int.castRingHom R) ![x, y, α, a, b]
          (hyperUniversalPoly k (H.deleteEdge e)) := by rw [h, mul_assoc]
    _ = _ := by rw [mul_add, mul_pow, ← mul_assoc (αInv ^ k), hc, one_mul,
          mul_comm (αInv ^ k), ← mul_pow]
/-- Field evaluation of `hyperUniversalPoly k H` at a `k`-bridge for `α ≠ 0`. -/
theorem eval₂_hyperUniversalPoly_of_isKBridge_field {K : Type*} [Field K] {k : ℕ}
    {H : Hypergraph V E} (hH : H.IsUniform (k + 1)) {e : E} (hb : H.IsKBridge k e)
    {x y α a b : K} (hα : α ≠ 0) :
    eval₂ (Int.castRingHom K) ![x, y, α, a, b] (hyperUniversalPoly k H) = (x ^ k + (b / α) ^ k) *
      eval₂ (Int.castRingHom K) ![x, y, α, a, b] (hyperUniversalPoly k (H.deleteEdge e)) := by
  rw [eval₂_hyperUniversalPoly_of_isKBridge hH hb (mul_inv_cancel₀ hα), ← div_eq_mul_inv]
/-- Polynomial `k`-loop identity: `U(H) = (y ^ k + a ^ k) * U(H / e)`. -/
theorem hyperUniversalPoly_of_isKLoop {k : ℕ} {H : Hypergraph V E} (hH : H.IsUniform (k + 1))
    {e : E} (hl : H.IsKLoop k e) : hyperUniversalPoly k H =
      ((X 1) ^ k + (X 3) ^ k) * hyperUniversalPoly k (H.contractEdge e) := by
  obtain ⟨he, hdel, hmul⟩ := (H.isKLoop_iff_type hH e).mp hl
  have hP := deleteEdge_associatedPolymatroid_eq hH (Or.inl ⟨H.associatedPolymatroid_ground ▸ he,
    (H.polyDelta_associatedPolymatroid e).trans hdel,
    (H.polyMult_associatedPolymatroid hH he).trans hmul⟩)
  have htot : (H.deleteEdge e).totalCompCount = H.totalCompCount := by
    have := H.delta_add_totalCompCount e; omega
  have hU : hyperUniversalPoly k (H.deleteEdge e) = hyperUniversalPoly k (H.contractEdge e) := by
    rw [hyperUniversalPoly_def, hyperUniversalPoly_def, hyperSimpleUniversalPoly_def,
      hyperSimpleUniversalPoly_def, hP, htot, H.contractEdge_totalCompCount he]
  rw [hyperUniversalPoly_rec hH he, hU, hdel, hmul, Nat.sub_zero, Nat.sub_self, pow_zero,
    pow_zero, mul_one, one_mul]; ring
/-- Ring-evaluated `k`-loop identity for `hyperUniversalPoly k H`. -/
theorem eval₂_hyperUniversalPoly_of_isKLoop {R : Type*} [CommRing R] {k : ℕ}
    {H : Hypergraph V E} (hH : H.IsUniform (k + 1)) {e : E} (hl : H.IsKLoop k e) (x y α a b : R) :
    eval₂ (Int.castRingHom R) ![x, y, α, a, b] (hyperUniversalPoly k H) = (y ^ k + a ^ k) *
      eval₂ (Int.castRingHom R) ![x, y, α, a, b] (hyperUniversalPoly k (H.contractEdge e)) := by
  change (eval₂Hom (Int.castRingHom R) ![x, y, α, a, b]) _ = _
  rw [hyperUniversalPoly_of_isKLoop hH hl]; simp

/-! ### 4. Subset Contraction, Characteristic Polynomials, and Convolution -/

namespace Hypergraph
/-- Vertex equivalence relation for contracting a subset `A` of hyperedges. -/
def contractEdgesRel (H : Hypergraph V E) (A : Finset E) (u v : V) : Prop :=
  Relation.ReflTransGen (H.toMultiHypergraph.edgeSub (A : Set E)).Adj u v
lemma contractEdgesRel_def (H : Hypergraph V E) (A : Finset E) (u v : V) :
    H.contractEdgesRel A u v ↔
      Relation.ReflTransGen (H.toMultiHypergraph.edgeSub (A : Set E)).Adj u v := by rfl
/-- Subset contraction `H / A` identifying vertices connected via `A` and deleting `A`. -/
noncomputable def contractEdges (H : Hypergraph V E) (A : Finset E) :
    Hypergraph (Quot (H.contractEdgesRel A)) E where
  verts := @Finset.image V (Quot (H.contractEdgesRel A)) (Classical.decEq _)
    (Quot.mk (H.contractEdgesRel A)) H.verts
  edges := @Finset.filter E (· ∉ A) (Classical.decPred _) H.edges
  inc f := @ite _ (f ∈ A) (Classical.dec _) 0 ((H.inc f).map (Quot.mk (H.contractEdgesRel A)))
  inc_subset_verts f hf z hz := by
    classical
    have hf' := (@Finset.mem_filter E (· ∉ A) (Classical.decPred _) H.edges f).mp hf
    rw [Subsingleton.elim (Classical.dec (f ∈ A)) inferInstance,
      ite_eq_right_iff.mpr fun h ↦ (hf'.2 h).elim, Multiset.mem_map] at hz
    obtain ⟨v, hv, rfl⟩ := hz
    change Quot.mk _ v ∈ @Finset.image V _ (Classical.decEq _) _ H.verts
    rw [Subsingleton.elim (Classical.decEq _) inferInstance]
    exact Finset.mem_image_of_mem _ (H.inc_subset_verts hf'.1 hv)
  inc_eq_zero_of_notMem f hf := by
    classical
    rw [Subsingleton.elim (Classical.dec (f ∈ A)) inferInstance]
    by_cases hfA : f ∈ A
    · exact ite_eq_left_iff.mpr fun h ↦ (h hfA).elim
    · rw [ite_eq_right_iff.mpr fun h ↦ (hfA h).elim, H.inc_eq_zero_of_notMem fun heE ↦ hf
        ((@Finset.mem_filter E (· ∉ A) (Classical.decPred _) H.edges f).mpr ⟨heE, hfA⟩),
        Multiset.map_zero]
lemma contractEdges_verts (H : Hypergraph V E) (A : Finset E) :
    (H.contractEdges A).verts = @Finset.image V (Quot (H.contractEdgesRel A))
      (Classical.decEq _) (Quot.mk (H.contractEdgesRel A)) H.verts := by rfl
@[simp] lemma mem_contractEdges_edges_iff {H : Hypergraph V E} {A : Finset E} {f : E} :
    f ∈ (H.contractEdges A).edges ↔ f ∈ H.edges ∧ f ∉ A := by
  exact @Finset.mem_filter E (· ∉ A) (Classical.decPred _) H.edges f
@[simp] lemma contractEdges_inc_of_notMem {H : Hypergraph V E} {A : Finset E} {f : E}
    (hf : f ∉ A) :
    (H.contractEdges A).inc f = (H.inc f).map (Quot.mk (H.contractEdgesRel A)) := by
  classical
  change @ite _ (f ∈ A) (Classical.dec _) 0 _ = _
  rw [Subsingleton.elim (Classical.dec (f ∈ A)) inferInstance,
    ite_eq_right_iff.mpr fun h ↦ (hf h).elim]
@[simp] lemma contractEdges_edgeDeg_of_notMem {H : Hypergraph V E} {A : Finset E} {f : E}
    (hf : f ∉ A) : (H.contractEdges A).edgeDeg f = H.edgeDeg f := by
  rw [edgeDeg_def, contractEdges_inc_of_notMem hf, Multiset.card_map, edgeDeg_def]
/-- Subset contraction preserves `m`-uniformity. -/
theorem contractEdges_isUniform {H : Hypergraph V E} {m : ℕ} (hH : H.IsUniform m) (A : Finset E) :
    (H.contractEdges A).IsUniform m := fun f hf ↦ by
  obtain ⟨hfE, hfA⟩ := mem_contractEdges_edges_iff.mp hf
  rw [contractEdges_edgeDeg_of_notMem hfA]; exact hH f hfE
private lemma componentOf_eq_of_contractEdgesRel {H : Hypergraph V E} {A : Finset E} {S : Set E}
    (hAS : (A : Set E) ⊆ S) {u v : V} (h : H.contractEdgesRel A u v) :
    (H.toMultiHypergraph.edgeSub S).componentOf u =
      (H.toMultiHypergraph.edgeSub S).componentOf v := by
  let G := H.toMultiHypergraph.edgeSub S; rw [contractEdgesRel_def] at h; induction h with
  | refl => rfl
  | @tail x y _ hadj ih =>
    obtain ⟨s, hs, hx, hy⟩ := hadj
    simp only [MultiHypergraph.edgeSub_edgeSet, toMultiHypergraph_edges, toMultiHypergraph_inc,
      Set.mem_image, Set.mem_inter_iff] at hs; obtain ⟨f, ⟨hfA, hfE⟩, rfl⟩ := hs
    have hfG : (H.support f : Set V) ∈ G.edgeSet :=
      MultiHypergraph.edgeSub_edgeSet _ _ ▸ ⟨f, ⟨hAS hfA, hfE⟩, rfl⟩
    exact ih.trans ((G.componentOf_eq_componentOf_iff (G.mem_vertexSet_of_mem_edgeSet hfG hx)).mpr
      (_root_.Hypergraph.VertReachable.of_mem_edgeSet hfG hx hy))
private lemma contractEdges_edgeCompCount {H : Hypergraph V E} {A : Finset E} {S : Set E}
    (hS : S ⊆ (H.edges : Set E) \ (A : Set E)) :
    (H.contractEdges A).toMultiHypergraph.edgeCompCount S =
      H.toMultiHypergraph.edgeCompCount (S ∪ (A : Set E)) := by
  let π := Quot.mk (H.contractEdgesRel A); let G := H.toMultiHypergraph.edgeSub (S ∪ (A : Set E))
  let G' := (H.contractEdges A).toMultiHypergraph.edgeSub S
  let ψ : Quot (H.contractEdgesRel A) → Set V := Quot.lift G.componentOf
    fun _ _ hr ↦ componentOf_eq_of_contractEdgesRel Set.subset_union_right hr
  have hverts' : G'.vertexSet = π '' (H.verts : Set V) := by simp [G', contractEdges_verts, π]
  have hinc_coe : ∀ {f : E}, f ∉ A →
      (((H.contractEdges A).support f : Finset (Quot (H.contractEdgesRel A))) :
        Set (Quot (H.contractEdgesRel A))) = π '' (H.support f : Set V) := fun hfA ↦ by
    ext q; simp [contractEdges_inc_of_notMem hfA, π]
  have hψ_adj : ∀ {q₁ q₂}, Relation.ReflTransGen G'.Adj q₁ q₂ → ψ q₁ = ψ q₂ := by
    intro q₁ q₂ hr; induction hr with
    | refl => rfl
    | @tail a b _ hadj ih =>
      obtain ⟨s, hs, ha, hb⟩ := hadj
      simp only [G', MultiHypergraph.edgeSub_edgeSet, toMultiHypergraph_edges,
        toMultiHypergraph_inc, Set.mem_image, Set.mem_inter_iff] at hs
      obtain ⟨f, ⟨hfS, hfE'⟩, rfl⟩ := hs
      have hf' := mem_contractEdges_edges_iff.mp (by simpa using hfE')
      rw [hinc_coe hf'.2] at ha hb; obtain ⟨x, hxf, rfl⟩ := ha; obtain ⟨y, hyf, rfl⟩ := hb
      have hfG : (H.support f : Set V) ∈ G.edgeSet :=
        MultiHypergraph.edgeSub_edgeSet _ _ ▸ ⟨f, ⟨Or.inl hfS, hf'.1⟩, rfl⟩
      exact ih.trans ((G.componentOf_eq_componentOf_iff
        (G.mem_vertexSet_of_mem_edgeSet hfG hxf)).mpr
          (_root_.Hypergraph.VertReachable.of_mem_edgeSet hfG hxf hyf))
  have hfwd : ∀ {u v : V}, G.VertReachable u v → G'.VertReachable (π u) (π v) := by
    rintro u v ⟨hu, hv, hrel⟩; refine ⟨hverts' ▸ Set.mem_image_of_mem π (by simpa [G] using hu),
      hverts' ▸ Set.mem_image_of_mem π (by simpa [G] using hv), ?_⟩; clear hv; induction hrel with
    | refl => exact .refl
    | @tail x y _ hadj ih =>
      obtain ⟨s, hs, hxf, hyf⟩ := hadj
      simp only [G, MultiHypergraph.edgeSub_edgeSet, toMultiHypergraph_edges,
        toMultiHypergraph_inc, Set.mem_image, Set.mem_inter_iff] at hs
      obtain ⟨f, ⟨hfSA, hfE⟩, rfl⟩ := hs; rcases hfSA with hfS | hfA
      · have hfnotA : f ∉ A := (hS hfS).2
        have hfG' : (π '' (H.support f : Set V)) ∈ G'.edgeSet :=
          MultiHypergraph.edgeSub_edgeSet _ _ ▸ ⟨f, ⟨hfS, by simpa using ⟨hfE, hfnotA⟩⟩, by
            dsimp only; rw [toMultiHypergraph_inc, hinc_coe hfnotA]⟩
        exact ih.tail ⟨_, hfG', Set.mem_image_of_mem π hxf, Set.mem_image_of_mem π hyf⟩
      · have hfG₀ : (H.support f : Set V) ∈ (H.toMultiHypergraph.edgeSub (A : Set E)).edgeSet :=
          MultiHypergraph.edgeSub_edgeSet _ _ ▸ ⟨f, ⟨hfA, hfE⟩, rfl⟩
        have hpi : π x = π y := Quot.sound (Relation.ReflTransGen.single ⟨_, hfG₀, hxf, hyf⟩)
        rwa [← hpi]
  have himg_comp : ∀ u ∈ H.verts, π '' G.componentOf u = G'.componentOf (π u) := fun u hu ↦ by
    ext q; simp only [Set.mem_image, _root_.Hypergraph.mem_componentOf_iff]
    refine ⟨fun ⟨v, hv, hq⟩ ↦ hq ▸ hfwd hv, fun hr ↦ ?_⟩
    obtain ⟨v, _, rfl⟩ := hverts' ▸ hr.mem_right
    exact ⟨v, (G.componentOf_eq_componentOf_iff (by simpa [G] using hu)).mp (hψ_adj hr.2.2), rfl⟩
  have hcomp_eq : G'.components = (fun C : Set V ↦ π '' C) '' G.components := by
    ext D; simp only [_root_.Hypergraph.mem_components_iff, Set.mem_image]
    refine ⟨fun ⟨q, hq, hD⟩ ↦ ?_, fun ⟨_, ⟨u, hu, rfl⟩, hD⟩ ↦ ?_⟩
    · obtain ⟨u, hu, rfl⟩ := hverts' ▸ hq
      exact ⟨G.componentOf u, ⟨u, by simpa [G] using hu, rfl⟩, (himg_comp u hu).trans hD⟩
    · have huV : u ∈ H.verts := by simpa [G] using hu
      exact ⟨π u, hverts' ▸ Set.mem_image_of_mem π huV, (himg_comp u huV).symm.trans hD⟩
  have hinj_comp : Set.InjOn (fun C : Set V ↦ π '' C) G.components := by
    rintro _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩ heq
    have hu₁V : u₁ ∈ H.verts := by simpa [G] using hu₁
    have hu₂V : u₂ ∈ H.verts := by simpa [G] using hu₂
    dsimp only at heq; rw [himg_comp u₁ hu₁V, himg_comp u₂ hu₂V] at heq
    exact hψ_adj ((G'.componentOf_eq_componentOf_iff
      (hverts' ▸ Set.mem_image_of_mem π hu₁V)).mp heq).2.2
  rw [MultiHypergraph.edgeCompCount_def, MultiHypergraph.edgeCompCount_def,
    _root_.Hypergraph.componentCount_def, _root_.Hypergraph.componentCount_def,
    hcomp_eq, hinj_comp.ncard_image]
/-- The vertex count of `H / A` equals `κ_H(A)`: `v(H / A) = κ_H(A)`. -/
@[simp] theorem contractEdges_order (H : Hypergraph V E) (A : Finset E) :
    (H.contractEdges A).order = H.compCount A := by
  rw [← (H.contractEdges A).compCount_empty, compCount_def, Finset.coe_empty,
    contractEdges_edgeCompCount (Set.empty_subset _), Set.empty_union, ← compCount_def]
/-- Total component count is preserved by contracting any subset `A ⊆ H.edges`. -/
theorem contractEdges_totalCompCount {H : Hypergraph V E} {A : Finset E} (hA : A ⊆ H.edges) :
    (H.contractEdges A).totalCompCount = H.totalCompCount := by
  have hcoe : ((H.contractEdges A).edges : Set E) = (H.edges : Set E) \ (A : Set E) := by
    ext f; simp
  rw [totalCompCount_def, compCount_def, contractEdges_edgeCompCount (by rw [hcoe]), hcoe,
    Set.sdiff_union_of_subset (Finset.coe_subset.mpr hA), totalCompCount_def, compCount_def]
/-- Subset contraction compatibility: `P_{H / A} = P_H / A`. -/
@[simp] theorem associatedPolymatroid_contractEdges (H : Hypergraph V E) (A : Finset E) :
    (H.contractEdges A).associatedPolymatroid = H.associatedPolymatroid.contract (A : Set E) := by
  refine Polymatroid.ext (by ext f; simp) fun S hS ↦ ?_; rw [associatedPolymatroid_ground] at hS
  rw [associatedPolymatroid_rk_set, contractEdges_order,
    contractEdges_edgeCompCount (fun f hf ↦ by simpa using hS hf),
    Polymatroid.contract_rk, associatedPolymatroid_rk_set, associatedPolymatroid_rk]
  have hle1 : H.toMultiHypergraph.edgeCompCount (S ∪ (A : Set E)) ≤ H.compCount A :=
    H.compCount_def A ▸ H.toMultiHypergraph.edgeCompCount_antitone Set.subset_union_right
  have hle2 := H.compCount_le_order A; omega
/-- Single-hyperedge compatibility on associated polymatroids. -/
theorem associatedPolymatroid_contractEdges_singleton (H : Hypergraph V E) (e : E) :
    (H.contractEdges {e}).associatedPolymatroid = (H.contractEdge e).associatedPolymatroid := by
  rw [H.associatedPolymatroid_contractEdges {e}, Finset.coe_singleton,
    H.associatedPolymatroid_contractEdge e]
lemma contractEdges_singleton_order {H : Hypergraph V E} {e : E} (he : e ∈ H.edges)
    (hd : 1 ≤ H.edgeDeg e) : (H.contractEdges {e}).order = (H.contractEdge e).order := by
  have hv1 := H.one_le_distinctDeg_of_one_le_edgeDeg hd
  have hv_le : H.distinctDeg e ≤ H.order := Finset.card_le_card (H.support_subset_verts he)
  have hord := H.contractEdge_order_add_distinctDeg he hv1
  have hrk := H.associatedPolymatroid_rk_singleton he
  rw [← Finset.coe_singleton, H.associatedPolymatroid_rk] at hrk
  have hc_le := H.compCount_le_order {e}; rw [contractEdges_order]; omega
end Hypergraph

/-- Single-hyperedge Tutte compatibility: `T_HG(H.contractEdges {e}) = T_HG(H.contractEdge e)`. -/
theorem hyperTuttePoly_contractEdges_singleton {H : Hypergraph V E} {e : E}
    (he : e ∈ H.edges) (hd : 1 ≤ H.edgeDeg e) :
    hyperTuttePoly (H.contractEdges {e}) = hyperTuttePoly (H.contractEdge e) := by
  have hedges : (H.contractEdges {e}).edges = (H.contractEdge e).edges := by
    ext f; simp [and_comm]
  have hord := H.contractEdges_singleton_order he hd
  have htot : (H.contractEdges {e}).totalCompCount = (H.contractEdge e).totalCompCount := by
    rw [H.contractEdges_totalCompCount (Finset.singleton_subset_iff.mpr he),
      H.contractEdge_totalCompCount he]
  rw [hyperTuttePoly_def, hyperTuttePoly_def, hedges, hord, htot]
  refine Finset.sum_congr rfl fun B hB ↦ ?_; have heB : e ∉ B := fun h ↦
    (Hypergraph.mem_contractEdge_edges_iff.mp (Finset.mem_powerset.mp hB h)).1 rfl
  have hdeg : (H.contractEdges {e}).subDeg B = (H.contractEdge e).subDeg B := by
    rw [Hypergraph.subDeg_def, Hypergraph.subDeg_def]; refine Finset.sum_congr rfl fun f hf ↦ ?_
    have hne : f ≠ e := fun h ↦ heB (h ▸ hf)
    rw [H.contractEdges_edgeDeg_of_notMem (Finset.notMem_singleton.mpr hne),
      H.contractEdge_edgeDeg_of_ne hne]
  have hrk := congrArg (fun P : Polymatroid E ↦ P.rk (B : Set E))
    (H.associatedPolymatroid_contractEdges_singleton e)
  rw [Hypergraph.associatedPolymatroid_rk, Hypergraph.associatedPolymatroid_rk, hord] at hrk
  have hle1 := hord ▸ (H.contractEdges {e}).compCount_le_order B
  have hle2 := (H.contractEdge e).compCount_le_order B
  rw [hdeg, show (H.contractEdges {e}).compCount B = (H.contractEdge e).compCount B by omega]

/-- The characteristic polynomial `χ(H; x) = ∑ B ⊆ E(H), (-1)^|B| • X^(κ_H(B) - κ(H))`. -/
noncomputable def hyperCharPoly (H : Hypergraph V E) : Polynomial ℤ :=
  ∑ B ∈ H.edges.powerset, (-1 : ℤ) ^ B.card • Polynomial.X ^ (H.compCount B - H.totalCompCount)
lemma hyperCharPoly_def (H : Hypergraph V E) : hyperCharPoly H = ∑ B ∈ H.edges.powerset,
    (-1 : ℤ) ^ B.card • Polynomial.X ^ (H.compCount B - H.totalCompCount) := by rfl
/-- Dual characteristic polynomial `χ^*(H; x)` with exponent `k(|E| - |B|) + κ_H(E\B) - v(H)`. -/
noncomputable def hyperDualCharPoly (k : ℕ) (H : Hypergraph V E) : Polynomial ℤ := by
  classical
  exact ∑ B ∈ H.edges.powerset, (-1 : ℤ) ^ B.card •
    Polynomial.X ^ (k * (H.size - B.card) + H.compCount (H.edges \ B) - H.order)
lemma hyperDualCharPoly_def [inst : DecidableEq E] (k : ℕ) (H : Hypergraph V E) :
    hyperDualCharPoly k H = ∑ B ∈ H.edges.powerset, (-1 : ℤ) ^ B.card •
      Polynomial.X ^ (k * (H.size - B.card) + H.compCount (H.edges \ B) - H.order) := by
  cases Subsingleton.elim inst (Classical.decEq E); rfl
/-- `hyperCharPoly H` coincides with `polyCharPoly H.associatedPolymatroid`. -/
theorem hyperCharPoly_eq_polyCharPoly (H : Hypergraph V E) :
    hyperCharPoly H = polyCharPoly H.associatedPolymatroid := by
  rw [hyperCharPoly_def, polyCharPoly_def, H.groundFinset_associatedPolymatroid,
    H.associatedPolymatroid_r]; refine Finset.sum_congr rfl fun B hB ↦ ?_
  have hkB := H.totalCompCount_le_compCount (Finset.mem_powerset.mp hB)
  have hord := H.compCount_le_order B
  rw [H.associatedPolymatroid_rk B, show (H.order - H.totalCompCount) -
    (H.order - H.compCount B) = H.compCount B - H.totalCompCount by omega]
/-- On `(k + 1)`-uniform `H`, `hyperDualCharPoly k H` equals `polyCharPoly (P_H.kDual _)`. -/
theorem hyperDualCharPoly_eq_polyCharPoly_kDual {k : ℕ} {H : Hypergraph V E}
    (hH : H.IsUniform (k + 1)) : hyperDualCharPoly k H = polyCharPoly
      (H.associatedPolymatroid.kDual (H.isKPolymatroid_associatedPolymatroid hH)) := by
  classical
  let P := H.associatedPolymatroid; let hP := H.isKPolymatroid_associatedPolymatroid hH
  have hg : groundFinset (P.kDual hP) = H.edges := by ext e; simp [P]
  rw [hyperDualCharPoly_def, polyCharPoly_def, hg]; refine Finset.sum_congr rfl fun B hB ↦ ?_
  have hBE := Finset.mem_powerset.mp hB
  have hB_set : (B : Set E) ⊆ P.E := H.associatedPolymatroid_ground ▸ Finset.coe_subset.mpr hBE
  have hsdiff : P.E \ (B : Set E) = ((H.edges \ B : Finset E) : Set E) := by
    rw [H.associatedPolymatroid_ground, Finset.coe_sdiff]
  have hr_dual := H.card_ground_associatedPolymatroid ▸ P.kDual_r_add_r hP
  have hrk_dual := P.kDual_rk_add_r hP (B : Set E)
  rw [Set.inter_eq_self_of_subset_left hB_set, Set.ncard_coe_finset, hsdiff,
    H.associatedPolymatroid_rk] at hrk_dual
  have hc_le : B.card ≤ H.size := H.size_def ▸ Finset.card_le_card hBE
  have hord_sdiff := H.compCount_le_order (H.edges \ B)
  have hk_sdiff : H.order - H.compCount (H.edges \ B) ≤ k * (H.size - B.card) := by
    have h := rk_le_mul_card hP (H.edges \ B)
    rwa [H.associatedPolymatroid_rk, Finset.card_sdiff_of_subset hBE, ← H.size_def] at h
  have hrk_le := (P.kDual hP).rk_le_r (B : Set E)
  have hmul : k * (H.size - B.card) + k * B.card = k * H.size := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hc_le]
  rw [show (P.kDual hP).r - (P.kDual hP).rk (B : Set E) =
    k * (H.size - B.card) + H.compCount (H.edges \ B) - H.order by omega]
private lemma kDual_congr {α : Type*} {k : ℕ} {P₁ P₂ : Polymatroid α} (hEq : P₁ = P₂)
    (h₁ : P₁.IsKPolymatroid k) (h₂ : P₂.IsKPolymatroid k) : P₁.kDual h₁ = P₂.kDual h₂ := by
  subst hEq; rfl

/-- Odd-`k` convolution formula for `hyperTuttePoly` evaluated in any commutative ring `R`. -/
theorem eval₂_hyperTuttePoly_conv_odd {k : ℕ} (hk : Odd k) {H : Hypergraph V E}
    (hH : H.IsUniform (k + 1)) {R : Type*} [CommRing R] (x y : R) :
    eval₂ (Int.castRingHom R) ![x + 1, y + 1] (hyperTuttePoly H) = ∑ A ∈ H.edges.powerset,
      eval₂ (Int.castRingHom R) ![0, y + 1] (hyperTuttePoly (H.subHypergraph A)) *
        eval₂ (Int.castRingHom R) ![x + 1, 0] (hyperTuttePoly (H.contractEdges A)) := by
  rw [hyperTuttePoly_eq_kPolyTutte_of_isUniform hH,
    eval₂_kPolyTutte_conv_odd hk (H.isKPolymatroid_associatedPolymatroid hH) x y,
    H.groundFinset_associatedPolymatroid]; refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [hyperTuttePoly_eq_kPolyTutte_of_isUniform (H.subHypergraph_isUniform hH A),
    H.associatedPolymatroid_subHypergraph A,
    hyperTuttePoly_eq_kPolyTutte_of_isUniform (H.contractEdges_isUniform hH A),
    H.associatedPolymatroid_contractEdges A]
/-- Odd-`k` convolution formula for `hyperTuttePoly` in `MvPolynomial (Fin 2) ℤ`. -/
theorem hyperTuttePoly_conv_odd {k : ℕ} (hk : Odd k) {H : Hypergraph V E}
    (hH : H.IsUniform (k + 1)) :
    eval₂ MvPolynomial.C ![X₂ + 1, Y₂ + 1] (hyperTuttePoly H) = ∑ A ∈ H.edges.powerset,
      eval₂ MvPolynomial.C ![0, Y₂ + 1] (hyperTuttePoly (H.subHypergraph A)) *
        eval₂ MvPolynomial.C ![X₂ + 1, 0] (hyperTuttePoly (H.contractEdges A)) := by
  simpa only [mvPolyC_eq_intCast] using eval₂_hyperTuttePoly_conv_odd hk hH X₂ Y₂
/-- First even-`k` convolution formula for `hyperTuttePoly` evaluated in `R` (`χ^*(H|_A; -y)`). -/
theorem eval₂_hyperTuttePoly_conv_even_dualChar {k : ℕ} (hk : Even k) {H : Hypergraph V E}
    (hH : H.IsUniform (k + 1)) {R : Type*} [CommRing R] (x y : R) :
    eval₂ (Int.castRingHom R) ![x + 1, y + 1] (hyperTuttePoly H) = ∑ A ∈ H.edges.powerset,
      (-1 : R) ^ (H.order - H.compCount A) *
        Polynomial.eval₂ (Int.castRingHom R) (-y) (hyperDualCharPoly k (H.subHypergraph A)) *
        eval₂ (Int.castRingHom R) ![x + 1, 0] (hyperTuttePoly (H.contractEdges A)) := by
  let hP := H.isKPolymatroid_associatedPolymatroid hH
  rw [hyperTuttePoly_eq_kPolyTutte_of_isUniform hH, eval₂_kPolyTutte_conv_even_kDual hk hP x y,
    H.groundFinset_associatedPolymatroid]; refine Finset.sum_congr rfl fun A _ ↦ ?_
  have hr : (H.associatedPolymatroid.restrict (A : Set E)).r = H.order - H.compCount A := by
    rw [← H.associatedPolymatroid_subHypergraph A, Hypergraph.associatedPolymatroid_r,
      Hypergraph.subHypergraph_order, Hypergraph.subHypergraph_totalCompCount]
  have hdual : polyCharPoly
        ((H.associatedPolymatroid.restrict (A : Set E)).kDual (hP.restrict (A : Set E))) =
      hyperDualCharPoly k (H.subHypergraph A) := by
    rw [hyperDualCharPoly_eq_polyCharPoly_kDual (H.subHypergraph_isUniform hH A),
      kDual_congr (H.associatedPolymatroid_subHypergraph A).symm]
  rw [hr, hdual, hyperTuttePoly_eq_kPolyTutte_of_isUniform (H.contractEdges_isUniform hH A),
    H.associatedPolymatroid_contractEdges A]
/-- First even-`k` convolution formula for `hyperTuttePoly` in `MvPolynomial (Fin 2) ℤ`. -/
theorem hyperTuttePoly_conv_even_dualChar {k : ℕ} (hk : Even k) {H : Hypergraph V E}
    (hH : H.IsUniform (k + 1)) :
    eval₂ MvPolynomial.C ![X₂ + 1, Y₂ + 1] (hyperTuttePoly H) = ∑ A ∈ H.edges.powerset,
      (-1 : MvPolynomial (Fin 2) ℤ) ^ (H.order - H.compCount A) *
        Polynomial.eval₂ MvPolynomial.C (-Y₂) (hyperDualCharPoly k (H.subHypergraph A)) *
        eval₂ MvPolynomial.C ![X₂ + 1, 0] (hyperTuttePoly (H.contractEdges A)) := by
  simpa only [mvPolyC_eq_intCast] using eval₂_hyperTuttePoly_conv_even_dualChar hk hH X₂ Y₂
/-- Second even-`k` convolution formula for `hyperTuttePoly` evaluated in `R` (`χ(H / A; -x)`). -/
theorem eval₂_hyperTuttePoly_conv_even_char {k : ℕ} (hk : Even k) {H : Hypergraph V E}
    (hH : H.IsUniform (k + 1)) {R : Type*} [CommRing R] (x y : R) :
    eval₂ (Int.castRingHom R) ![x + 1, y + 1] (hyperTuttePoly H) = ∑ A ∈ H.edges.powerset,
      (-1 : R) ^ ((H.contractEdges A).order - (H.contractEdges A).totalCompCount) *
        eval₂ (Int.castRingHom R) ![0, y + 1] (hyperTuttePoly (H.subHypergraph A)) *
        Polynomial.eval₂ (Int.castRingHom R) (-x) (hyperCharPoly (H.contractEdges A)) := by
  let hP := H.isKPolymatroid_associatedPolymatroid hH
  rw [hyperTuttePoly_eq_kPolyTutte_of_isUniform hH,
    eval₂_kPolyTutte_conv_even_contract hk hP x y, H.groundFinset_associatedPolymatroid]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  have hr : (H.associatedPolymatroid.contract (A : Set E)).r =
      (H.contractEdges A).order - (H.contractEdges A).totalCompCount := by
    rw [← H.associatedPolymatroid_contractEdges A, Hypergraph.associatedPolymatroid_r]
  rw [hr, hyperTuttePoly_eq_kPolyTutte_of_isUniform (H.subHypergraph_isUniform hH A),
    H.associatedPolymatroid_subHypergraph A, hyperCharPoly_eq_polyCharPoly,
    H.associatedPolymatroid_contractEdges A]
/-- Second even-`k` convolution formula for `hyperTuttePoly` in `MvPolynomial (Fin 2) ℤ`. -/
theorem hyperTuttePoly_conv_even_char {k : ℕ} (hk : Even k) {H : Hypergraph V E}
    (hH : H.IsUniform (k + 1)) :
    eval₂ MvPolynomial.C ![X₂ + 1, Y₂ + 1] (hyperTuttePoly H) = ∑ A ∈ H.edges.powerset,
      (-1 : MvPolynomial (Fin 2) ℤ) ^
          ((H.contractEdges A).order - (H.contractEdges A).totalCompCount) *
        eval₂ MvPolynomial.C ![0, Y₂ + 1] (hyperTuttePoly (H.subHypergraph A)) *
        Polynomial.eval₂ MvPolynomial.C (-X₂) (hyperCharPoly (H.contractEdges A)) := by
  simpa only [mvPolyC_eq_intCast] using eval₂_hyperTuttePoly_conv_even_char hk hH X₂ Y₂

/-! ### 5. Non-Vacuity Verification on `3`-Uniform and `4`-Uniform Hypergraphs -/

/-- Connected `3`-uniform hypergraph (`k = 2`) on `4` vertices with edges `{0,1,2}`, `{1,2,3}`. -/
def threeUniformTheta : Hypergraph (Fin 4) (Fin 2) :=
  ⟨Finset.univ, Finset.univ, fun | 0 => 0 ::ₘ 1 ::ₘ 2 ::ₘ 0 | 1 => 1 ::ₘ 2 ::ₘ 3 ::ₘ 0,
    fun _ _ _ _ ↦ Finset.mem_univ _, fun e he ↦ (he (Finset.mem_univ e)).elim⟩
/-- Connected `4`-uniform hypergraph (`k = 3`) on `4` vertices with a `3`-bridge and `3`-loop. -/
def fourUniformWitness : Hypergraph (Fin 4) (Fin 2) :=
  ⟨Finset.univ, Finset.univ,
    fun | 0 => 0 ::ₘ 1 ::ₘ 2 ::ₘ 3 ::ₘ 0 | 1 => 0 ::ₘ 0 ::ₘ 0 ::ₘ 0 ::ₘ 0,
    fun _ _ _ _ ↦ Finset.mem_univ _, fun e he ↦ (he (Finset.mem_univ e)).elim⟩
private lemma hyperUniversalPoly_ne_zero {W F : Type*} {k : ℕ} {H : Hypergraph W F}
    (hH : H.IsUniform (k + 1)) : hyperUniversalPoly k H ≠ 0 := by
  intro h0; have hev := eval₂_hyperUniversalPoly_ones hH (1 : ℤ) 1
  rw [h0, MvPolynomial.eval₂_zero, eval₂_hyperTuttePoly] at hev
  have h1 : ∀ A ∈ H.edges.powerset, (1 + 1 - 1 : ℤ) ^ (H.compCount A - H.totalCompCount) *
      (1 + 1 - 1 : ℤ) ^ (H.subDeg A + H.compCount A - (H.order + A.card)) = 1 :=
    fun _ _ ↦ by norm_num
  rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_powerset, nsmul_eq_mul,
    mul_one] at hev; exact absurd hev.symm (by positivity)
private lemma fourUniformWitness_isKBridge_and_isKLoop :
    fourUniformWitness.IsKBridge 3 0 ∧ fourUniformWitness.IsKLoop 3 1 := by
  have hsupp0 : fourUniformWitness.support 0 = Finset.univ := by
    ext v; rw [Hypergraph.mem_support_iff]; fin_cases v <;> simp [fourUniformWitness]
  have hsupp1 : fourUniformWitness.support 1 = {0} := by
    ext v; rw [Hypergraph.mem_support_iff]; fin_cases v <;> simp [fourUniformWitness]
  refine ⟨⟨Finset.mem_univ 0, ?_⟩, ⟨Finset.mem_univ 1, ?_⟩⟩
  · have hord : fourUniformWitness.order = 4 := rfl
    have hrk0 := fourUniformWitness.associatedPolymatroid_rk_singleton (Finset.mem_univ 0)
    rw [← Finset.coe_singleton, Hypergraph.associatedPolymatroid_rk, hord,
      Hypergraph.distinctDeg_def, hsupp0, Finset.card_univ, Fintype.card_fin] at hrk0
    have hc0 := fourUniformWitness.compCount_le_order {0}
    have htot := fourUniformWitness.totalCompCount_le_compCount (Finset.subset_univ {0})
    have hge : 1 ≤ fourUniformWitness.totalCompCount :=
      fourUniformWitness.toMultiHypergraph.one_le_edgeCompCount_of_nonempty
        ⟨0, Finset.mem_univ 0⟩ _
    have hrk1 := fourUniformWitness.associatedPolymatroid_rk_singleton (Finset.mem_univ 1)
    rw [← Finset.coe_singleton, Hypergraph.associatedPolymatroid_rk, hord,
      Hypergraph.distinctDeg_def, hsupp1, Finset.card_singleton] at hrk1
    have hc1 := fourUniformWitness.compCount_le_order {1}
    have hedges1 : (fourUniformWitness.deleteEdge 0).edges = {1} := by
      ext e; fin_cases e <;> simp [fourUniformWitness]
    have hdel : (fourUniformWitness.deleteEdge 0).totalCompCount =
        fourUniformWitness.compCount {1} := by
      rw [Hypergraph.totalCompCount_def, hedges1]
      exact fourUniformWitness.deleteEdge_compCount (by simp)
    rw [Hypergraph.delta_def, hdel]; omega
  · have hd : fourUniformWitness.edgeDeg 1 = 4 := rfl
    rw [Hypergraph.multiplicity_def, hd, Hypergraph.distinctDeg_def, hsupp1]; rfl
/-- Non-vacuity check on `threeUniformTheta` (`k = 2`) and `fourUniformWitness` (`k = 3`). -/
theorem uniformUniversality_nonvacuity :
    threeUniformTheta.IsUniform 3 ∧ threeUniformTheta.size = 2 ∧
      hyperUniversalPoly 2 threeUniformTheta ≠ 0 ∧
      fourUniformWitness.IsUniform 4 ∧ fourUniformWitness.size = 2 ∧
      fourUniformWitness.IsKBridge 3 0 ∧ fourUniformWitness.IsKLoop 3 1 ∧
      hyperUniversalPoly 3 fourUniformWitness ≠ 0 ∧
      eval₂ MvPolynomial.C ![X₂ + 1, Y₂ + 1] (hyperTuttePoly fourUniformWitness) =
        ∑ A ∈ fourUniformWitness.edges.powerset,
          eval₂ MvPolynomial.C ![0, Y₂ + 1]
            (hyperTuttePoly (fourUniformWitness.subHypergraph A)) *
          eval₂ MvPolynomial.C ![X₂ + 1, 0]
            (hyperTuttePoly (fourUniformWitness.contractEdges A)) ∧
      eval₂ MvPolynomial.C ![X₂ + 1, Y₂ + 1] (hyperTuttePoly threeUniformTheta) =
        ∑ A ∈ threeUniformTheta.edges.powerset, (-1 : MvPolynomial (Fin 2) ℤ) ^
            (threeUniformTheta.order - threeUniformTheta.compCount A) *
          Polynomial.eval₂ MvPolynomial.C (-Y₂)
            (hyperDualCharPoly 2 (threeUniformTheta.subHypergraph A)) *
          eval₂ MvPolynomial.C ![X₂ + 1, 0]
            (hyperTuttePoly (threeUniformTheta.contractEdges A)) := by
  have h3 : threeUniformTheta.IsUniform 3 := fun e _ ↦ by fin_cases e <;> rfl
  have h4 : fourUniformWitness.IsUniform 4 := fun e _ ↦ by fin_cases e <;> rfl
  exact ⟨h3, rfl, hyperUniversalPoly_ne_zero h3, h4, rfl,
    fourUniformWitness_isKBridge_and_isKLoop.1, fourUniformWitness_isKBridge_and_isKLoop.2,
    hyperUniversalPoly_ne_zero h4, hyperTuttePoly_conv_odd ⟨1, rfl⟩ h4,
    hyperTuttePoly_conv_even_dualChar ⟨1, rfl⟩ h3⟩

end Papers.arxiv_2607_16334

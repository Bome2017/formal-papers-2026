module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shahram Khazaei, "Separating Abelian and
   Homomorphic Entropy Cones", arXiv:2608.09543 (v1), https://arxiv.org/abs/2608.09543v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_09543.EntropyCones
public import Papers.arxiv_2608_09543.SixCross

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Local Join Error, Defect Lifting, and the Sixteen-Variable Abelian Inequality

Formalization of Sections 3.3–3.5 and Appendix B of Shahram Khazaei's *Separating Abelian and
Homomorphic Entropy Cones* (`arXiv:2608.09543v1`, `CC BY 4.0`):
- **Local join error (`lem:local-defect`)**: `subgroupLocalDefect`, information-theoretic
  identifications, normal-join vanishing, and `localDefect_sub_delta_eq`.
- **Propagation and lifting (`lem:propagation`, `thm:defect-lift`, `fig:expression-tree`)**:
  `LatticeTerm`, `exactEval`, `approxEval`, `subgroupDelta_approxEval_exactEval_le`, and
  `lifting_subgroupRho_le`.
- **Sixteen-variable Abelian inequality (`thm:abelian-ineq`, `cor:abelian-cone`)**:
  `abelianSepFunctional`, `abelianSepFunctional16`, and nonnegativity on Abelian GC tuples,
  `abelianEntropyCone`, and `mixedLinearEntropyCone`.
- **Expanded 54-term functional (`app:coefficients`, Table 2)**: `coeff54List`, `coeff54`,
  count (`54`) and histogram (`35`, `3`, `16`), and `abelianSepFunctional_eq_sum_coeff54`.

All theorems are proved under the standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2608_09543

open scoped BigOperators Pointwise

/-! ## Section 3.3: Local Join Error -/

section LocalDefect

/-- Local join error `Δ(V; X, Y) = H(V | X) + H(V | Y) + I(X; Y | V)` at an auxiliary
subgroup `W` approximating the join of `K_X` and `K_Y`. -/
noncomputable def subgroupLocalDefect {G : Type*} [Group G] (W K_X K_Y : Subgroup G) : ℝ :=
  subgroupRho K_X W + subgroupRho K_Y W +
    (subgroupRho W K_X + subgroupRho W K_Y - subgroupRho W (K_X ⊓ K_Y))

/-- Definitional expansion of `subgroupLocalDefect`. -/
theorem subgroupLocalDefect_def {G : Type*} [Group G] (W K_X K_Y : Subgroup G) :
    subgroupLocalDefect W K_X K_Y = subgroupRho K_X W + subgroupRho K_Y W +
      (subgroupRho W K_X + subgroupRho W K_Y - subgroupRho W (K_X ⊓ K_Y)) := by rfl

/-- Symmetry of `subgroupLocalDefect` in its two child subgroups. -/
theorem subgroupLocalDefect_comm {G : Type*} [Group G] (W K_X K_Y : Subgroup G) :
    subgroupLocalDefect W K_X K_Y = subgroupLocalDefect W K_Y K_X := by
  simp only [subgroupLocalDefect_def, inf_comm]; ring

/-- Identification of `subgroupLocalDefect` with the information-theoretic local join error
`H(V | X) + H(V | Y) + I(X; Y | V)` for coset random variables on a finite group. -/
theorem subgroupLocalDefect_eq_gcLocalJoinError (G : Type*) [Group G] [Fintype G]
    [MeasurableSpace G] [DiscreteMeasurableSpace G] (W K_X K_Y : Subgroup G)
    [Fintype (G ⧸ W)] [MeasurableSpace (G ⧸ W)] [DiscreteMeasurableSpace (G ⧸ W)]
    [Fintype (G ⧸ K_X)] [MeasurableSpace (G ⧸ K_X)] [DiscreteMeasurableSpace (G ⧸ K_X)]
    [Fintype (G ⧸ K_Y)] [MeasurableSpace (G ⧸ K_Y)] [DiscreteMeasurableSpace (G ⧸ K_Y)] :
    subgroupLocalDefect W K_X K_Y =
      InformationTheory.condEntropyRVReal (fun g : G ↦ (g : G ⧸ W))
          (fun g : G ↦ (g : G ⧸ K_X)) (PMF.uniformFintype G).toMeasure +
        InformationTheory.condEntropyRVReal (fun g : G ↦ (g : G ⧸ W))
          (fun g : G ↦ (g : G ⧸ K_Y)) (PMF.uniformFintype G).toMeasure +
        InformationTheory.condMutualInfoRVReal (fun g : G ↦ (g : G ⧸ K_X))
          (fun g : G ↦ (g : G ⧸ K_Y)) (fun g : G ↦ (g : G ⧸ W))
          (PMF.uniformFintype G).toMeasure := by
  rw [subgroupLocalDefect_def, gcCondEntropy_eq G W K_X, gcCondEntropy_eq G W K_Y,
    gcCondMutualInfo_eq G K_X K_Y W]
  simp only [subgroupRho_def]

/-- Nonnegativity of `subgroupLocalDefect` in any finite group. -/
theorem subgroupLocalDefect_nonneg {G : Type*} [Group G] [Finite G] (W K_X K_Y : Subgroup G) :
    0 ≤ subgroupLocalDefect W K_X K_Y := by
  let _ : Fintype G := Fintype.ofFinite G; let _ : MeasurableSpace G := ⊤
  let _ : Fintype (G ⧸ W) := Subgroup.fintypeQuotientOfFiniteIndex (H := W)
  let _ : Fintype (G ⧸ K_X) := Subgroup.fintypeQuotientOfFiniteIndex (H := K_X)
  let _ : Fintype (G ⧸ K_Y) := Subgroup.fintypeQuotientOfFiniteIndex (H := K_Y)
  let _ : MeasurableSpace (G ⧸ W) := ⊤; let _ : MeasurableSpace (G ⧸ K_X) := ⊤
  let _ : MeasurableSpace (G ⧸ K_Y) := ⊤
  rw [subgroupLocalDefect_eq_gcLocalJoinError G W K_X K_Y]
  linarith [InformationTheory.condEntropyRVReal_nonneg (fun g : G ↦ (g : G ⧸ W))
      (fun g : G ↦ (g : G ⧸ K_X)) (PMF.uniformFintype G).toMeasure,
    InformationTheory.condEntropyRVReal_nonneg (fun g : G ↦ (g : G ⧸ W))
      (fun g : G ↦ (g : G ⧸ K_Y)) (PMF.uniformFintype G).toMeasure,
    InformationTheory.condMutualInfoRVReal_nonneg (U := fun g : G ↦ (g : G ⧸ K_X))
      (V := fun g : G ↦ (g : G ⧸ K_Y)) (W := fun g : G ↦ (g : G ⧸ W))
      (P := (PMF.uniformFintype G).toMeasure) Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable]

/-- Simplification of `subgroupLocalDefect` when `(K_X ⊓ W) * (K_Y ⊓ W)` equals their join. -/
theorem subgroupLocalDefect_eq_of_mul_eq_sup {G : Type*} [Group G] [Finite G]
    (W K_X K_Y : Subgroup G)
    (hprod : ((K_X ⊓ W : Subgroup G) : Set G) * ((K_Y ⊓ W : Subgroup G) : Set G) =
      ↑((K_X ⊓ W) ⊔ (K_Y ⊓ W))) :
    subgroupLocalDefect W K_X K_Y =
      subgroupRho K_X W + subgroupRho K_Y W + subgroupRho W ((K_X ⊓ W) ⊔ (K_Y ⊓ W)) := by
  let _ : Fintype G := Fintype.ofFinite G; let _ : MeasurableSpace G := ⊤
  let _ : Fintype (G ⧸ W) := Subgroup.fintypeQuotientOfFiniteIndex (H := W)
  let _ : Fintype (G ⧸ K_X) := Subgroup.fintypeQuotientOfFiniteIndex (H := K_X)
  let _ : Fintype (G ⧸ K_Y) := Subgroup.fintypeQuotientOfFiniteIndex (H := K_Y)
  let _ : MeasurableSpace (G ⧸ W) := ⊤; let _ : MeasurableSpace (G ⧸ K_X) := ⊤
  let _ : MeasurableSpace (G ⧸ K_Y) := ⊤
  rw [subgroupLocalDefect_eq_gcLocalJoinError G W K_X K_Y, gcCondEntropy_eq G W K_X,
    gcCondEntropy_eq G W K_Y, gcCondMutualInfo_eq_relIndex_sup G K_X K_Y W hprod]
  simp only [subgroupRho_def]

private lemma mul_coe_eq_sup_of_normal {G : Type*} [Group G] (H K : Subgroup G) [H.Normal] :
    (H : Set G) * (K : Set G) = ↑(H ⊔ K) := by
  let M : Subgroup G :=
    { carrier := (H : Set G) * (K : Set G)
      one_mem' := ⟨1, H.one_mem, 1, K.one_mem, mul_one 1⟩
      mul_mem' := by
        rintro _ _ ⟨h₁, hh₁, k₁, hk₁, rfl⟩ ⟨h₂, hh₂, k₂, hk₂, rfl⟩
        refine ⟨h₁ * (k₁ * h₂ * k₁⁻¹), H.mul_mem hh₁ (‹H.Normal›.conj_mem h₂ hh₂ k₁),
          k₁ * k₂, K.mul_mem hk₁ hk₂, ?_⟩; group
      inv_mem' := by
        rintro _ ⟨h, hh, k, hk, rfl⟩
        refine ⟨k⁻¹ * h⁻¹ * k, by simpa using ‹H.Normal›.conj_mem h⁻¹ (H.inv_mem hh) k⁻¹,
          k⁻¹, K.inv_mem hk, ?_⟩; group }
  have hM : H ⊔ K = M := le_antisymm
    (sup_le (fun h hh ↦ ⟨h, hh, 1, K.one_mem, mul_one h⟩)
      (fun k hk ↦ ⟨1, H.one_mem, k, hk, one_mul k⟩))
    (fun _ ⟨_, hh, _, hk, hxk⟩ ↦
      hxk ▸ Subgroup.mul_mem _ ((le_sup_left : H ≤ H ⊔ K) hh) ((le_sup_right : K ≤ H ⊔ K) hk))
  exact congrArg SetLike.coe hM.symm

/-- For normal subgroups `H` and `K` of a finite group, `subgroupLocalDefect (H ⊔ K) H K = 0`. -/
theorem subgroupLocalDefect_sup_normal_eq_zero {G : Type*} [Group G] [Finite G]
    (H K : Subgroup G) [H.Normal] :
    subgroupLocalDefect (H ⊔ K) H K = 0 := by
  have h1 : H ⊓ (H ⊔ K) = H := inf_of_le_left le_sup_left
  have h2 : K ⊓ (H ⊔ K) = K := inf_of_le_left le_sup_right
  have hprod : ((H ⊓ (H ⊔ K) : Subgroup G) : Set G) * ((K ⊓ (H ⊔ K) : Subgroup G) : Set G) =
      ↑((H ⊓ (H ⊔ K)) ⊔ (K ⊓ (H ⊔ K))) := by rw [h1, h2]; exact mul_coe_eq_sup_of_normal H K
  rw [subgroupLocalDefect_eq_of_mul_eq_sup (H ⊔ K) H K hprod, h1, h2,
    subgroupRho_eq_zero_of_le le_sup_left, subgroupRho_eq_zero_of_le le_sup_right,
    subgroupRho_self]; ring

/-- Reusing the left child as the auxiliary collapses `subgroupLocalDefect W W K` to
`subgroupRho K W`. -/
@[simp] theorem subgroupLocalDefect_self_left {G : Type*} [Group G] (W K : Subgroup G) :
    subgroupLocalDefect W W K = subgroupRho K W := by
  have hrel : (W ⊓ K).relIndex W = K.relIndex W := by rw [inf_comm, Subgroup.inf_relIndex_right]
  rw [subgroupLocalDefect_def, subgroupRho_self, subgroupRho_def W (W ⊓ K), hrel,
    ← subgroupRho_def W K]; ring

/-- Reusing the right child as the auxiliary collapses `subgroupLocalDefect W K W` to
`subgroupRho K W`. -/
@[simp] theorem subgroupLocalDefect_self_right {G : Type*} [Group G] (W K : Subgroup G) :
    subgroupLocalDefect W K W = subgroupRho K W := by
  rw [subgroupLocalDefect_comm, subgroupLocalDefect_self_left]

/-- Exact Abelian defect-vs-distance identity (`lem:local-defect`, `eq:local-identity`):
`Δ(W; K_X, K_Y) - δ(W, K_X ⊔ K_Y) = log |K_X ∩ K_Y : K_X ∩ K_Y ∩ W| + 2 log |W ∩ S : P|`. -/
theorem localDefect_sub_delta_eq {A : Type*} [CommGroup A] [Finite A] (W K_X K_Y : Subgroup A) :
    subgroupLocalDefect W K_X K_Y - subgroupDelta W (K_X ⊔ K_Y) =
      Real.log ((W.relIndex (K_X ⊓ K_Y) : ℕ) : ℝ) +
        2 * Real.log ((((K_X ⊓ W) ⊔ (K_Y ⊓ W)).relIndex (W ⊓ (K_X ⊔ K_Y)) : ℕ) : ℝ) := by
  set S : Subgroup A := K_X ⊔ K_Y; set P : Subgroup A := (K_X ⊓ W) ⊔ (K_Y ⊓ W)
  have hprod : ((K_X ⊓ W : Subgroup A) : Set A) * ((K_Y ⊓ W : Subgroup A) : Set A) = ↑P :=
    mul_coe_eq_sup_of_normal (K_X ⊓ W) (K_Y ⊓ W)
  have hPW : W ⊓ P = P := inf_of_le_right (sup_le inf_le_right inf_le_right)
  have hPS : P ≤ W ⊓ S := le_inf (sup_le inf_le_right inf_le_right)
    (sup_le (inf_le_left.trans le_sup_left) (inf_le_left.trans le_sup_right))
  have hWSP : (W ⊓ S) ⊓ P = P := inf_of_le_right hPS
  have hSW : S ⊓ W = W ⊓ S := inf_comm S W
  have hcardS : Real.log (Nat.card S : ℝ) + Real.log (Nat.card (K_X ⊓ K_Y : Subgroup A) : ℝ) =
      Real.log (Nat.card K_X : ℝ) + Real.log (Nat.card K_Y : ℝ) := by
    linarith [subgroupRho_eq_log_card_sub K_X K_Y, subgroupRho_eq_log_sup_card_sub K_X K_Y]
  have hinfKW : (K_X ⊓ W) ⊓ (K_Y ⊓ W) = (K_X ⊓ K_Y) ⊓ W := by ac_rfl
  have hcardP : Real.log (Nat.card P : ℝ) +
      Real.log (Nat.card ((K_X ⊓ K_Y) ⊓ W : Subgroup A) : ℝ) =
      Real.log (Nat.card (K_X ⊓ W : Subgroup A) : ℝ) +
        Real.log (Nat.card (K_Y ⊓ W : Subgroup A) : ℝ) := by
    have h1 := subgroupRho_eq_log_card_sub (K_X ⊓ W) (K_Y ⊓ W); rw [hinfKW] at h1
    linarith [subgroupRho_eq_log_sup_card_sub (K_X ⊓ W) (K_Y ⊓ W)]
  have hr1 : Real.log ((W.relIndex (K_X ⊓ K_Y) : ℕ) : ℝ) =
      Real.log (Nat.card (K_X ⊓ K_Y : Subgroup A) : ℝ) -
        Real.log (Nat.card ((K_X ⊓ K_Y) ⊓ W : Subgroup A) : ℝ) := by
    rw [← subgroupRho_def (K_X ⊓ K_Y) W, subgroupRho_eq_log_card_sub]
  have hr2 : Real.log ((P.relIndex (W ⊓ S) : ℕ) : ℝ) =
      Real.log (Nat.card (W ⊓ S : Subgroup A) : ℝ) - Real.log (Nat.card P : ℝ) := by
    rw [← subgroupRho_def (W ⊓ S) P, subgroupRho_eq_log_card_sub, hWSP]
  rw [subgroupLocalDefect_eq_of_mul_eq_sup W K_X K_Y hprod, subgroupDelta_def,
    subgroupRho_eq_log_card_sub K_X W, subgroupRho_eq_log_card_sub K_Y W,
    subgroupRho_eq_log_card_sub W P, subgroupRho_eq_log_card_sub W S,
    subgroupRho_eq_log_card_sub S W, hPW, hSW, hr1, hr2]; linarith

/-- Symmetric subgroup distance bound (`lem:local-defect`): `δ(W, K_X ⊔ K_Y) ≤ Δ(W; K_X, K_Y)`. -/
theorem subgroupDelta_le_localDefect {A : Type*} [CommGroup A] [Finite A]
    (W K_X K_Y : Subgroup A) : subgroupDelta W (K_X ⊔ K_Y) ≤ subgroupLocalDefect W K_X K_Y := by
  have hid := localDefect_sub_delta_eq W K_X K_Y
  have h1 : 0 ≤ Real.log ((W.relIndex (K_X ⊓ K_Y) : ℕ) : ℝ) := by
    rw [← subgroupRho_def (K_X ⊓ K_Y) W]; exact subgroupRho_nonneg _ _
  have h2 : 0 ≤ Real.log ((((K_X ⊓ W) ⊔ (K_Y ⊓ W)).relIndex (W ⊓ (K_X ⊔ K_Y)) : ℕ) : ℝ) := by
    rw [← subgroupRho_def (W ⊓ (K_X ⊔ K_Y)) ((K_X ⊓ W) ⊔ (K_Y ⊓ W))]; exact subgroupRho_nonneg _ _
  linarith

end LocalDefect

/-! ## Section 3.4: Error Propagation and Lifting -/

section PropagationAndLifting

/-- Subgroup lattice expression tree with base leaf labels `α` and formal join labels `β`. -/
inductive LatticeTerm (α β : Type*) : Type _
  | leaf (a : α) | inf (l r : LatticeTerm α β) | sup (b : β) (l r : LatticeTerm α β)
  deriving DecidableEq

/-- Exact lattice evaluation `K̂_t` interpreting `inf` as `⊓` and `sup` as `⊔`. -/
def exactEval {G : Type*} [Group G] {α β : Type*} (val : α → Subgroup G) :
    LatticeTerm α β → Subgroup G
  | .leaf a => val a
  | .inf l r => exactEval val l ⊓ exactEval val r
  | .sup _ l r => exactEval val l ⊔ exactEval val r

@[simp] theorem exactEval_leaf {G α β : Type*} [Group G] (val : α → Subgroup G) (a : α) :
    exactEval val (.leaf a : LatticeTerm α β) = val a := by rfl
@[simp] theorem exactEval_inf {G α β : Type*} [Group G] (val : α → Subgroup G)
    (l r : LatticeTerm α β) : exactEval val (.inf l r) = exactEval val l ⊓ exactEval val r := by rfl
@[simp] theorem exactEval_sup {G α β : Type*} [Group G] (val : α → Subgroup G) (b : β)
    (l r : LatticeTerm α β) : exactEval val (.sup b l r) = exactEval val l ⊔ exactEval val r := by
  rfl

/-- Approximate evaluation `K_t` keeping meets exact and using `aux b` at each join vertex `b`. -/
def approxEval {G α β : Type*} [Group G] (val : α → Subgroup G) (aux : β → Subgroup G) :
    LatticeTerm α β → Subgroup G
  | .leaf a => val a
  | .inf l r => approxEval val aux l ⊓ approxEval val aux r
  | .sup b _ _ => aux b

@[simp] theorem approxEval_leaf {G α β : Type*} [Group G] (val : α → Subgroup G)
    (aux : β → Subgroup G) (a : α) : approxEval val aux (.leaf a : LatticeTerm α β) = val a := by
  rfl
@[simp] theorem approxEval_inf {G α β : Type*} [Group G] (val : α → Subgroup G)
    (aux : β → Subgroup G) (l r : LatticeTerm α β) :
    approxEval val aux (.inf l r) = approxEval val aux l ⊓ approxEval val aux r := by rfl
@[simp] theorem approxEval_sup {G α β : Type*} [Group G] (val : α → Subgroup G)
    (aux : β → Subgroup G) (b : β) (l r : LatticeTerm α β) :
    approxEval val aux (.sup b l r) = aux b := by rfl

/-- List `J(t)` of all join vertices `(b, l, r)` occurring in an expression tree `t`. -/
def LatticeTerm.sumVertices {α β : Type*} :
    LatticeTerm α β → List (β × LatticeTerm α β × LatticeTerm α β)
  | .leaf _ => []
  | .inf l r => l.sumVertices ++ r.sumVertices
  | .sup b l r => (b, l, r) :: (l.sumVertices ++ r.sumVertices)

@[simp] theorem LatticeTerm.sumVertices_leaf {α β : Type*} (a : α) :
    (.leaf a : LatticeTerm α β).sumVertices = [] := by rfl
@[simp] theorem LatticeTerm.sumVertices_inf {α β : Type*} (l r : LatticeTerm α β) :
    (.inf l r : LatticeTerm α β).sumVertices = l.sumVertices ++ r.sumVertices := by rfl
@[simp] theorem LatticeTerm.sumVertices_sup {α β : Type*} (b : β) (l r : LatticeTerm α β) :
    (.sup b l r : LatticeTerm α β).sumVertices = (b, l, r) :: (l.sumVertices ++ r.sumVertices) := by
  rfl

/-- Accumulated local join error `∑_{v ∈ J(t)} Δ_v` over all join vertices of `t`. -/
noncomputable def accumulatedDefect {G α β : Type*} [Group G] (val : α → Subgroup G)
    (aux : β → Subgroup G) : LatticeTerm α β → ℝ
  | .leaf _ => 0
  | .inf l r => accumulatedDefect val aux l + accumulatedDefect val aux r
  | .sup b l r =>
      subgroupLocalDefect (aux b) (approxEval val aux l) (approxEval val aux r) +
        accumulatedDefect val aux l + accumulatedDefect val aux r

@[simp] theorem accumulatedDefect_leaf {G α β : Type*} [Group G] (val : α → Subgroup G)
    (aux : β → Subgroup G) (a : α) :
    accumulatedDefect val aux (.leaf a : LatticeTerm α β) = 0 := by rfl
@[simp] theorem accumulatedDefect_inf {G α β : Type*} [Group G] (val : α → Subgroup G)
    (aux : β → Subgroup G) (l r : LatticeTerm α β) :
    accumulatedDefect val aux (.inf l r) =
      accumulatedDefect val aux l + accumulatedDefect val aux r := by rfl
@[simp] theorem accumulatedDefect_sup {G α β : Type*} [Group G] (val : α → Subgroup G)
    (aux : β → Subgroup G) (b : β) (l r : LatticeTerm α β) :
    accumulatedDefect val aux (.sup b l r) =
      subgroupLocalDefect (aux b) (approxEval val aux l) (approxEval val aux r) +
        accumulatedDefect val aux l + accumulatedDefect val aux r := by rfl

/-- Equivalence between `accumulatedDefect` and summing local join errors over `sumVertices`. -/
theorem accumulatedDefect_eq_sumVertices {G : Type*} [Group G] {α β : Type*}
    (val : α → Subgroup G) (aux : β → Subgroup G) (t : LatticeTerm α β) :
    accumulatedDefect val aux t =
      (t.sumVertices.map fun v ↦
        subgroupLocalDefect (aux v.1) (approxEval val aux v.2.1)
          (approxEval val aux v.2.2)).sum := by
  induction t with
  | leaf _ => simp
  | inf l r ihl ihr => simp [ihl, ihr]
  | sup b l r ihl ihr => simp [ihl, ihr, add_assoc]

/-- Expression tree of `((U + V) ∩ W) + (Y ∩ Z)` from Figure 1 (`fig:expression-tree`). -/
def fig1Term : LatticeTerm (Fin 5) (Fin 2) :=
  .sup 1 (.inf (.sup 0 (.leaf 0) (.leaf 1)) (.leaf 2)) (.inf (.leaf 3) (.leaf 4))

/-- Sanity check on Figure 1: `((U + V) ∩ W) + (Y ∩ Z)` contains two join vertices. -/
theorem fig1Term_sumVertices_length : fig1Term.sumVertices.length = 2 := by rfl

/-- **Propagation lemma** (`lem:propagation`): `δ(K_t, K̂_t) ≤ ∑_{v ∈ J(t)} Δ_v`. -/
theorem subgroupDelta_approxEval_exactEval_le {α β : Type*} {A : Type*} [CommGroup A] [Finite A]
    (val : α → Subgroup A) (aux : β → Subgroup A) (t : LatticeTerm α β) :
    subgroupDelta (approxEval val aux t) (exactEval val t) ≤ accumulatedDefect val aux t := by
  induction t with
  | leaf a => simp
  | inf l r ihl ihr =>
    simp only [approxEval_inf, exactEval_inf, accumulatedDefect_inf]
    have htri := subgroupDelta_triangle (approxEval val aux l ⊓ approxEval val aux r)
      (exactEval val l ⊓ approxEval val aux r) (exactEval val l ⊓ exactEval val r)
    have h1 := subgroupDelta_inf_le (approxEval val aux l) (exactEval val l) (approxEval val aux r)
    have h2 : subgroupDelta (exactEval val l ⊓ approxEval val aux r)
        (exactEval val l ⊓ exactEval val r) ≤
        subgroupDelta (approxEval val aux r) (exactEval val r) := by
      rw [inf_comm (exactEval val l), inf_comm (exactEval val l)]
      exact subgroupDelta_inf_le (approxEval val aux r) (exactEval val r) (exactEval val l)
    linarith
  | sup b l r ihl ihr =>
    simp only [approxEval_sup, exactEval_sup, accumulatedDefect_sup]
    have hloc := subgroupDelta_le_localDefect (aux b) (approxEval val aux l) (approxEval val aux r)
    have htri1 := subgroupDelta_triangle (aux b) (approxEval val aux l ⊔ approxEval val aux r)
      (exactEval val l ⊔ exactEval val r)
    have htri2 := subgroupDelta_triangle (approxEval val aux l ⊔ approxEval val aux r)
      (exactEval val l ⊔ approxEval val aux r) (exactEval val l ⊔ exactEval val r)
    have h1 := subgroupDelta_sup_le (approxEval val aux l) (exactEval val l) (approxEval val aux r)
    have h2 : subgroupDelta (exactEval val l ⊔ approxEval val aux r)
        (exactEval val l ⊔ exactEval val r) ≤
        subgroupDelta (approxEval val aux r) (exactEval val r) := by
      rw [sup_comm (exactEval val l), sup_comm (exactEval val l)]
      exact subgroupDelta_sup_le (approxEval val aux r) (exactEval val r) (exactEval val l)
    linarith

/-- Pointwise lifting bound from a subgroup containment `exactEval val r ≤ exactEval val ℓ`. -/
theorem lifting_subgroupRho_le_of_le {α β : Type*} {A : Type*} [CommGroup A] [Finite A]
    (r ℓ : LatticeTerm α β) (val : α → Subgroup A) (aux : β → Subgroup A)
    (hvalid : exactEval val r ≤ exactEval val ℓ) :
    subgroupRho (approxEval val aux r) (approxEval val aux ℓ) ≤
      accumulatedDefect val aux r + accumulatedDefect val aux ℓ := by
  linarith [subgroupRho_le_add_of_le (U := approxEval val aux r) (W := approxEval val aux ℓ) hvalid,
    subgroupDelta_approxEval_exactEval_le val aux r,
    subgroupDelta_approxEval_exactEval_le val aux ℓ]

/-- **Lifting theorem** (`thm:defect-lift`): any subgroup-lattice containment `r ≤ ℓ` valid in
every finite Abelian group lifts to an entropy-defect bound for arbitrary auxiliary subgroups. -/
theorem lifting_subgroupRho_le.{u} {α β : Type*} (r ℓ : LatticeTerm α β)
    (hvalid : ∀ (A : Type u) [CommGroup A] [Finite A] (val : α → Subgroup A),
      exactEval val r ≤ exactEval val ℓ)
    {A : Type u} [CommGroup A] [Finite A] (val : α → Subgroup A) (aux : β → Subgroup A) :
    subgroupRho (approxEval val aux r) (approxEval val aux ℓ) ≤
      accumulatedDefect val aux r + accumulatedDefect val aux ℓ :=
  lifting_subgroupRho_le_of_le r ℓ val aux (hvalid A val)

/-- Variable-identification corollary of `lifting_subgroupRho_le` when formal base and auxiliary
labels are mapped via `f` and `g` into a shared family `S : γ → Subgroup A`. -/
theorem lifting_subgroupRho_le_identify.{u} {α β γ : Type*} (r ℓ : LatticeTerm α β)
    (hvalid : ∀ (A : Type u) [CommGroup A] [Finite A] (val : α → Subgroup A),
      exactEval val r ≤ exactEval val ℓ)
    {A : Type u} [CommGroup A] [Finite A] (S : γ → Subgroup A) (f : α → γ) (g : β → γ) :
    subgroupRho (approxEval (S ∘ f) (S ∘ g) r) (approxEval (S ∘ f) (S ∘ g) ℓ) ≤
      accumulatedDefect (S ∘ f) (S ∘ g) r + accumulatedDefect (S ∘ f) (S ∘ g) ℓ :=
  lifting_subgroupRho_le r ℓ hvalid (S ∘ f) (S ∘ g)

end PropagationAndLifting

/-! ## Section 3.5: Sixteen-Variable Abelian Entropy Inequality -/

section AbelianInequality

/-- Evaluation linear functional `h ↦ h(S)` (with `h(∅) = 0`) on `EntropyVec ι`. -/
noncomputable def evalEntropy {ι : Type*} (S : Finset ι) : EntropyVec ι →ₗ[ℝ] ℝ where
  toFun h := if hS : S.Nonempty then h ⟨S, hS⟩ else 0
  map_add' _ _ := by split_ifs <;> simp
  map_smul' _ _ := by split_ifs <;> simp

theorem evalEntropy_def {ι : Type*} (S : Finset ι) (h : EntropyVec ι) :
    evalEntropy S h = if hS : S.Nonempty then h ⟨S, hS⟩ else 0 := by rfl
@[simp] theorem evalEntropy_of_nonempty {ι : Type*} {S : Finset ι} (hS : S.Nonempty)
    (h : EntropyVec ι) : evalEntropy S h = h ⟨S, hS⟩ := dite_eq_left hS
@[simp] theorem evalEntropy_empty {ι : Type*} (h : EntropyVec ι) :
    evalEntropy (∅ : Finset ι) h = 0 := by simp [evalEntropy_def]

theorem evalEntropy_gcEntropyVector {ι : Type*} (G : Type*) [Group G] [Fintype G]
    (F : ι → Subgroup G) (S : Finset ι) :
    evalEntropy S (gcEntropyVector G F) = Real.log (((⨅ i ∈ S, F i).index : ℕ) : ℝ) := by
  by_cases hS : S.Nonempty
  · rw [evalEntropy_of_nonempty hS, gcEntropyVector_apply]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, evalEntropy_empty]; simp

/-- Conditional entropy linear functional `H(A | B) = h(A ∪ B) - h(B)` on `EntropyVec ι`. -/
noncomputable def condEntropyLin {ι : Type*} [DecidableEq ι] (A B : Finset ι) :
    EntropyVec ι →ₗ[ℝ] ℝ := evalEntropy (A ∪ B) - evalEntropy B

theorem condEntropyLin_def {ι : Type*} [DecidableEq ι] (A B : Finset ι) :
    condEntropyLin A B = evalEntropy (A ∪ B) - evalEntropy B := by rfl
@[simp] theorem condEntropyLin_apply {ι : Type*} [DecidableEq ι] (A B : Finset ι)
    (h : EntropyVec ι) : condEntropyLin A B h = evalEntropy (A ∪ B) h - evalEntropy B h := by rfl

private lemma iInf_union_subgroup {ι G : Type*} [DecidableEq ι] [Group G] (F : ι → Subgroup G)
    (A B : Finset ι) : (⨅ i ∈ A ∪ B, F i) = (⨅ i ∈ A, F i) ⊓ (⨅ i ∈ B, F i) := by
  ext g; simp only [Subgroup.mem_iInf, Finset.mem_union, Subgroup.mem_inf]
  exact ⟨fun h ↦ ⟨fun i hi ↦ h i (Or.inl hi), fun i hi ↦ h i (Or.inr hi)⟩,
    fun ⟨hA, hB⟩ i hi ↦ hi.elim (hA i) (hB i)⟩

theorem condEntropyLin_gcEntropyVector {ι : Type*} [DecidableEq ι] (G : Type*) [Group G]
    [Fintype G] (F : ι → Subgroup G) (A B : Finset ι) :
    condEntropyLin A B (gcEntropyVector G F) = subgroupRho (⨅ i ∈ B, F i) (⨅ i ∈ A, F i) := by
  rw [condEntropyLin_apply, evalEntropy_gcEntropyVector, evalEntropy_gcEntropyVector,
    iInf_union_subgroup]
  set K_A : Subgroup G := ⨅ i ∈ A, F i; set K_B : Subgroup G := ⨅ i ∈ B, F i
  have hidx : K_A.relIndex K_B * K_B.index = (K_A ⊓ K_B).index := by
    rw [← Subgroup.inf_relIndex_right]; exact Subgroup.relIndex_mul_index inf_le_right
  have h1 : ((K_A.relIndex K_B : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (@Subgroup.relIndex_ne_zero G _ K_A K_B
      Subgroup.isFiniteRelIndex_of_finiteIndex)
  have h2 : ((K_B.index : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Subgroup.FiniteIndex.index_ne_zero
  rw [subgroupRho_def, ← hidx, Nat.cast_mul, Real.log_mul h1 h2]; ring

/-- Conditional mutual information linear functional `I(A; B | V)` on `EntropyVec ι`. -/
noncomputable def condMutualInfoLin {ι : Type*} [DecidableEq ι] (A B V : Finset ι) :
    EntropyVec ι →ₗ[ℝ] ℝ :=
  evalEntropy (A ∪ V) + evalEntropy (B ∪ V) - evalEntropy (A ∪ B ∪ V) - evalEntropy V

theorem condMutualInfoLin_def {ι : Type*} [DecidableEq ι] (A B V : Finset ι) :
    condMutualInfoLin A B V =
      evalEntropy (A ∪ V) + evalEntropy (B ∪ V) - evalEntropy (A ∪ B ∪ V) - evalEntropy V := by
  rfl
@[simp] theorem condMutualInfoLin_apply {ι : Type*} [DecidableEq ι] (A B V : Finset ι)
    (h : EntropyVec ι) : condMutualInfoLin A B V h =
      evalEntropy (A ∪ V) h + evalEntropy (B ∪ V) h - evalEntropy (A ∪ B ∪ V) h -
        evalEntropy V h := by rfl

theorem condMutualInfoLin_gcEntropyVector {ι : Type*} [DecidableEq ι] (G : Type*) [Group G]
    [Fintype G] (F : ι → Subgroup G) (A B V : Finset ι) :
    condMutualInfoLin A B V (gcEntropyVector G F) =
      subgroupRho (⨅ i ∈ V, F i) (⨅ i ∈ A, F i) + subgroupRho (⨅ i ∈ V, F i) (⨅ i ∈ B, F i) -
        subgroupRho (⨅ i ∈ V, F i) ((⨅ i ∈ A, F i) ⊓ (⨅ i ∈ B, F i)) := by
  have hcm : condMutualInfoLin A B V =
      condEntropyLin A V + condEntropyLin B V - condEntropyLin (A ∪ B) V := by
    ext h; simp [condEntropyLin_apply, condMutualInfoLin_apply]; ring
  rw [hcm]; simp only [LinearMap.sub_apply, LinearMap.add_apply,
    condEntropyLin_gcEntropyVector, iInf_union_subgroup]

/-- Local join error linear functional `Δ(V; P, Q) = H(V | P) + H(V | Q) + I(P; Q | V)`. -/
noncomputable def localDefectLin {ι : Type*} [DecidableEq ι] (V P Q : Finset ι) :
    EntropyVec ι →ₗ[ℝ] ℝ := condEntropyLin V P + condEntropyLin V Q + condMutualInfoLin P Q V

theorem localDefectLin_def {ι : Type*} [DecidableEq ι] (V P Q : Finset ι) :
    localDefectLin V P Q = condEntropyLin V P + condEntropyLin V Q + condMutualInfoLin P Q V := by
  rfl
@[simp] theorem localDefectLin_apply {ι : Type*} [DecidableEq ι] (V P Q : Finset ι)
    (h : EntropyVec ι) : localDefectLin V P Q h =
      condEntropyLin V P h + condEntropyLin V Q h + condMutualInfoLin P Q V h := by rfl

theorem localDefectLin_gcEntropyVector {ι : Type*} [DecidableEq ι] (G : Type*) [Group G]
    [Fintype G] (F : ι → Subgroup G) (V P Q : Finset ι) :
    localDefectLin V P Q (gcEntropyVector G F) =
      subgroupLocalDefect (⨅ i ∈ V, F i) (⨅ i ∈ P, F i) (⨅ i ∈ Q, F i) := by
  rw [localDefectLin_apply, condEntropyLin_gcEntropyVector, condEntropyLin_gcEntropyVector,
    condMutualInfoLin_gcEntropyVector, subgroupLocalDefect_def]

/-- Sixteen-variable separating linear functional (`eq:compact-ineq`, RHS minus LHS). -/
noncomputable def abelianSepFunctional : EntropyVec Label16 →ₗ[ℝ] ℝ :=
  localDefectLin {.q12} {.x1, .y2} {.y1, .x2} + localDefectLin {.q34} {.x3, .y4} {.y3, .x4} +
  localDefectLin {.q13} {.x1, .y3} {.y1, .x3} + localDefectLin {.q24} {.x2, .y4} {.y2, .x4} +
  localDefectLin {.q23} {.x2, .y3} {.y2, .x3} + localDefectLin {.c} {.q12, .q34} {.q13, .q24} +
  localDefectLin {.d} {.c, .q23} {.x4, .y1} + localDefectLin {.a23} {.x2, .y2} {.x3, .y3} +
  condEntropyLin {.a23} {.x4, .y4} + condEntropyLin {.x1} {.y1, .a23} -
  condEntropyLin {.x1} {.d, .y4}

theorem abelianSepFunctional_def :
    abelianSepFunctional =
      localDefectLin {.q12} {.x1, .y2} {.y1, .x2} + localDefectLin {.q34} {.x3, .y4} {.y3, .x4} +
      localDefectLin {.q13} {.x1, .y3} {.y1, .x3} + localDefectLin {.q24} {.x2, .y4} {.y2, .x4} +
      localDefectLin {.q23} {.x2, .y3} {.y2, .x3} + localDefectLin {.c} {.q12, .q34} {.q13, .q24} +
      localDefectLin {.d} {.c, .q23} {.x4, .y1} + localDefectLin {.a23} {.x2, .y2} {.x3, .y3} +
      condEntropyLin {.a23} {.x4, .y4} + condEntropyLin {.x1} {.y1, .a23} -
      condEntropyLin {.x1} {.d, .y4} := by rfl

@[simp] theorem abelianSepFunctional_apply (h : EntropyVec Label16) :
    abelianSepFunctional h =
      localDefectLin {.q12} {.x1, .y2} {.y1, .x2} h +
      localDefectLin {.q34} {.x3, .y4} {.y3, .x4} h +
      localDefectLin {.q13} {.x1, .y3} {.y1, .x3} h +
      localDefectLin {.q24} {.x2, .y4} {.y2, .x4} h +
      localDefectLin {.q23} {.x2, .y3} {.y2, .x3} h +
      localDefectLin {.c} {.q12, .q34} {.q13, .q24} h +
      localDefectLin {.d} {.c, .q23} {.x4, .y1} h +
      localDefectLin {.a23} {.x2, .y2} {.x3, .y3} h +
      condEntropyLin {.a23} {.x4, .y4} h + condEntropyLin {.x1} {.y1, .a23} h -
      condEntropyLin {.x1} {.d, .y4} h := by rfl

/-- Reindexed sixteen-variable separating linear functional on `EntropyVec (Fin 16)`. -/
noncomputable def abelianSepFunctional16 : EntropyVec (Fin 16) →ₗ[ℝ] ℝ :=
  abelianSepFunctional.comp
    (reindexEntropyVec Label16.equivFin16.symm : EntropyVec (Fin 16) →ₗ[ℝ] EntropyVec Label16)

theorem abelianSepFunctional16_def :
    abelianSepFunctional16 = abelianSepFunctional.comp
      (reindexEntropyVec Label16.equivFin16.symm :
        EntropyVec (Fin 16) →ₗ[ℝ] EntropyVec Label16) := by rfl
@[simp] theorem abelianSepFunctional16_apply (h : EntropyVec (Fin 16)) :
    abelianSepFunctional16 h =
      abelianSepFunctional (reindexEntropyVec Label16.equivFin16.symm h) := by rfl

private lemma iInf_singleton_subgroup {ι G : Type*} [Group G] (F : ι → Subgroup G) (a : ι) :
    (⨅ i ∈ ({a} : Finset ι), F i) = F a := by ext g; simp

private lemma iInf_pair_subgroup {ι G : Type*} [DecidableEq ι] [Group G] (F : ι → Subgroup G)
    (a b : ι) : (⨅ i ∈ ({a, b} : Finset ι), F i) = F a ⊓ F b := by ext g; simp

/-- Group-theoretic evaluation of `abelianSepFunctional` on any finite group `G`. -/
theorem abelianSepFunctional_gcEntropyVector (G : Type*) [Group G] [Fintype G]
    (S : Label16 → Subgroup G) :
    abelianSepFunctional (gcEntropyVector G S) =
      subgroupLocalDefect (S .q12) (S .x1 ⊓ S .y2) (S .y1 ⊓ S .x2) +
      subgroupLocalDefect (S .q34) (S .x3 ⊓ S .y4) (S .y3 ⊓ S .x4) +
      subgroupLocalDefect (S .q13) (S .x1 ⊓ S .y3) (S .y1 ⊓ S .x3) +
      subgroupLocalDefect (S .q24) (S .x2 ⊓ S .y4) (S .y2 ⊓ S .x4) +
      subgroupLocalDefect (S .q23) (S .x2 ⊓ S .y3) (S .y2 ⊓ S .x3) +
      subgroupLocalDefect (S .c) (S .q12 ⊓ S .q34) (S .q13 ⊓ S .q24) +
      subgroupLocalDefect (S .d) (S .c ⊓ S .q23) (S .x4 ⊓ S .y1) +
      subgroupLocalDefect (S .a23) (S .x2 ⊓ S .y2) (S .x3 ⊓ S .y3) +
      subgroupRho (S .x4 ⊓ S .y4) (S .a23) + subgroupRho (S .y1 ⊓ S .a23) (S .x1) -
      subgroupRho (S .d ⊓ S .y4) (S .x1) := by
  rw [abelianSepFunctional_apply]
  simp only [localDefectLin_gcEntropyVector, condEntropyLin_gcEntropyVector,
    iInf_singleton_subgroup, iInf_pair_subgroup]

/-- Base-2 (bit-valued) scaling of `abelianSepFunctional` on `gcEntropyVectorBase2`. -/
theorem abelianSepFunctional_gcEntropyVectorBase2 (G : Type*) [Group G] [Fintype G]
    (S : Label16 → Subgroup G) :
    abelianSepFunctional (gcEntropyVectorBase2 G S) =
      (Real.log 2)⁻¹ * abelianSepFunctional (gcEntropyVector G S) := by
  rw [gcEntropyVectorBase2_def, LinearMap.map_smul, smul_eq_mul]

/-- Evaluation of `abelianSepFunctional16` on a `Fin 16`-indexed GC entropy vector. -/
theorem abelianSepFunctional16_gcEntropyVector (G : Type*) [Group G] [Fintype G]
    (S : Fin 16 → Subgroup G) :
    abelianSepFunctional16 (gcEntropyVector G S) =
      abelianSepFunctional (gcEntropyVector G (S ∘ Label16.equivFin16)) := by
  rw [abelianSepFunctional16_apply, gcEntropyVector_reindex, Equiv.symm_symm]

/-- Eight base variable labels of the six-cross expression. -/
inductive EightBase : Type | x1 | x2 | x3 | x4 | y1 | y2 | y3 | y4 deriving DecidableEq

/-- Canonical embedding of `EightBase` into `Label16`. -/
def EightBase.toLabel16 : EightBase → Label16
  | .x1 => .x1 | .x2 => .x2 | .x3 => .x3 | .x4 => .x4
  | .y1 => .y1 | .y2 => .y2 | .y3 => .y3 | .y4 => .y4

/-- Ten formal join vertex labels of the six-cross inequality. -/
inductive AuxLabel : Type | q12 | q34 | q13 | q24 | q23 | c | d | a23 | a234 | rhs
  deriving DecidableEq

/-- Variable-identification map assigning sixteen `Label16` variables to the ten formal joins,
reusing `a23` at `a234` and `x1` at `rhs`. -/
def AuxLabel.toLabel16 : AuxLabel → Label16
  | .q12 => .q12 | .q34 => .q34 | .q13 => .q13 | .q24 => .q24 | .q23 => .q23
  | .c => .c | .d => .d | .a23 => .a23 | .a234 => .a23 | .rhs => .x1

private def qTerm (xi yj yi xj : EightBase) (b : AuxLabel) : LatticeTerm EightBase AuxLabel :=
  .sup b (.inf (.leaf xi) (.leaf yj)) (.inf (.leaf yi) (.leaf xj))

/-- Left-hand expression tree `d ∩ y₄` of the order-dual six-cross containment. -/
def sixCrossLhsTerm : LatticeTerm EightBase AuxLabel :=
  .inf (.sup .d (.inf (.sup .c
    (.inf (qTerm .x1 .y2 .y1 .x2 .q12) (qTerm .x3 .y4 .y3 .x4 .q34))
    (.inf (qTerm .x1 .y3 .y1 .x3 .q13) (qTerm .x2 .y4 .y2 .x4 .q24)))
    (qTerm .x2 .y3 .y2 .x3 .q23)) (.inf (.leaf .x4) (.leaf .y1))) (.leaf .y4)

/-- Right-hand expression tree `x₁ + (y₁ ∩ a₂₃₄)` of the order-dual six-cross containment. -/
def sixCrossRhsTerm : LatticeTerm EightBase AuxLabel :=
  .sup .rhs (.leaf .x1) (.inf (.leaf .y1) (.sup .a234
    (.sup .a23 (.inf (.leaf .x2) (.leaf .y2)) (.inf (.leaf .x3) (.leaf .y3)))
    (.inf (.leaf .x4) (.leaf .y4))))

private lemma exactEval_sixCrossLhsTerm {G : Type*} [Group G] (val : EightBase → Subgroup G) :
    exactEval val sixCrossLhsTerm =
      sixCrossD (val .x1) (val .x2) (val .x3) (val .x4) (val .y1) (val .y2) (val .y3) (val .y4) ⊓
        val .y4 := by simp [sixCrossLhsTerm, qTerm, sixCrossD_def, sixCrossC_def, sixCrossQ_def]

private lemma exactEval_sixCrossRhsTerm {G : Type*} [Group G] (val : EightBase → Subgroup G) :
    exactEval val sixCrossRhsTerm = val .x1 ⊔
      (val .y1 ⊓ sixCrossA234 (val .x2) (val .x3) (val .x4) (val .y2) (val .y3) (val .y4)) := by
  simp [sixCrossRhsTerm, sixCrossA234_def, sixCrossA23_def]

private lemma approxEval_sixCrossLhsTerm {G : Type*} [Group G] (S : Label16 → Subgroup G) :
    approxEval (S ∘ EightBase.toLabel16) (S ∘ AuxLabel.toLabel16) sixCrossLhsTerm =
      S .d ⊓ S .y4 := by simp [sixCrossLhsTerm, EightBase.toLabel16, AuxLabel.toLabel16]

private lemma approxEval_sixCrossRhsTerm {G : Type*} [Group G] (S : Label16 → Subgroup G) :
    approxEval (S ∘ EightBase.toLabel16) (S ∘ AuxLabel.toLabel16) sixCrossRhsTerm = S .x1 := by
  simp [sixCrossRhsTerm, AuxLabel.toLabel16]

private lemma accumulatedDefect_sixCross_add {G : Type*} [Group G] (S : Label16 → Subgroup G) :
    accumulatedDefect (S ∘ EightBase.toLabel16) (S ∘ AuxLabel.toLabel16) sixCrossLhsTerm +
        accumulatedDefect (S ∘ EightBase.toLabel16) (S ∘ AuxLabel.toLabel16) sixCrossRhsTerm =
      subgroupLocalDefect (S .q12) (S .x1 ⊓ S .y2) (S .y1 ⊓ S .x2) +
      subgroupLocalDefect (S .q34) (S .x3 ⊓ S .y4) (S .y3 ⊓ S .x4) +
      subgroupLocalDefect (S .q13) (S .x1 ⊓ S .y3) (S .y1 ⊓ S .x3) +
      subgroupLocalDefect (S .q24) (S .x2 ⊓ S .y4) (S .y2 ⊓ S .x4) +
      subgroupLocalDefect (S .q23) (S .x2 ⊓ S .y3) (S .y2 ⊓ S .x3) +
      subgroupLocalDefect (S .c) (S .q12 ⊓ S .q34) (S .q13 ⊓ S .q24) +
      subgroupLocalDefect (S .d) (S .c ⊓ S .q23) (S .x4 ⊓ S .y1) +
      subgroupLocalDefect (S .a23) (S .x2 ⊓ S .y2) (S .x3 ⊓ S .y3) +
      subgroupRho (S .x4 ⊓ S .y4) (S .a23) + subgroupRho (S .y1 ⊓ S .a23) (S .x1) := by
  simp only [sixCrossLhsTerm, sixCrossRhsTerm, qTerm, accumulatedDefect_inf,
    accumulatedDefect_sup, accumulatedDefect_leaf, approxEval_inf, approxEval_sup,
    approxEval_leaf, Function.comp_apply, EightBase.toLabel16, AuxLabel.toLabel16,
    subgroupLocalDefect_self_left]; ring

/-- **Sixteen-variable Abelian entropy inequality** (`thm:abelian-ineq`): `abelianSepFunctional`
is nonnegative on every finite Abelian GC tuple. -/
theorem abelianSepFunctional_nonneg_of_commGroup (A : Type*) [CommGroup A] [Fintype A]
    (S : Label16 → Subgroup A) : 0 ≤ abelianSepFunctional (gcEntropyVector A S) := by
  have hlift := lifting_subgroupRho_le_identify sixCrossLhsTerm sixCrossRhsTerm
    (fun B _ _ val ↦ by
      rw [exactEval_sixCrossLhsTerm, exactEval_sixCrossRhsTerm]
      exact palfy_szabo_six_cross _ _ _ _ _ _ _ _) S EightBase.toLabel16 AuxLabel.toLabel16
  rw [approxEval_sixCrossLhsTerm, approxEval_sixCrossRhsTerm,
    accumulatedDefect_sixCross_add] at hlift
  rw [abelianSepFunctional_gcEntropyVector]; linarith

/-- Reindexed sixteen-variable Abelian entropy inequality on `Fin 16`. -/
theorem abelianSepFunctional16_nonneg_of_commGroup (A : Type*) [CommGroup A] [Fintype A]
    (S : Fin 16 → Subgroup A) : 0 ≤ abelianSepFunctional16 (gcEntropyVector A S) := by
  rw [abelianSepFunctional16_gcEntropyVector]
  exact abelianSepFunctional_nonneg_of_commGroup A (S ∘ Label16.equivFin16)

/-- **Corollary `cor:abelian-cone`**: `abelianSepFunctional` is nonnegative on
`abelianEntropyCone`. -/
theorem abelianSepFunctional_nonneg_on_abelianCone :
    ∀ h ∈ abelianEntropyCone Label16, 0 ≤ abelianSepFunctional h :=
  nonneg_on_abelianEntropyCone_of_nonneg_on_abelianEntropySet abelianSepFunctional fun h hh ↦ by
    obtain ⟨A, _, _, S, rfl⟩ := (mem_abelianEntropySet_iff).mp hh
    exact abelianSepFunctional_nonneg_of_commGroup A S

/-- **Corollary `cor:abelian-cone`**: `abelianSepFunctional` is nonnegative on
`mixedLinearEntropyCone`. -/
theorem abelianSepFunctional_nonneg_on_mixedLinearCone :
    ∀ h ∈ mixedLinearEntropyCone Label16, 0 ≤ abelianSepFunctional h := fun h hh ↦
  abelianSepFunctional_nonneg_on_abelianCone h (mixedLinearEntropyCone_le_abelianEntropyCone _ hh)

/-- `Fin 16` version of `cor:abelian-cone` on `abelianEntropyCone (Fin 16)`. -/
theorem abelianSepFunctional16_nonneg_on_abelianCone :
    ∀ h ∈ abelianEntropyCone (Fin 16), 0 ≤ abelianSepFunctional16 h := fun h hh ↦
  abelianSepFunctional_nonneg_on_abelianCone (reindexEntropyVec Label16.equivFin16.symm h)
    ((mem_abelianEntropyCone_reindex_iff Label16.equivFin16.symm h).mpr hh)

/-- `Fin 16` version of `cor:abelian-cone` on `mixedLinearEntropyCone (Fin 16)`. -/
theorem abelianSepFunctional16_nonneg_on_mixedLinearCone :
    ∀ h ∈ mixedLinearEntropyCone (Fin 16), 0 ≤ abelianSepFunctional16 h := fun h hh ↦
  abelianSepFunctional16_nonneg_on_abelianCone h (mixedLinearEntropyCone_le_abelianEntropyCone _ hh)

end AbelianInequality

/-! ## Appendix B: Expanded 54-Term Functional -/

section ExpandedCoefficients

/-- Explicit list of the 54 nonzero `(scope, coefficient)` pairs from Table 2
(`tab:coefficients`, RHS minus LHS). -/
def coeff54List : List (Finset Label16 × ℤ) :=
  [ ({.a23}, -1), ({.x2, .y2}, -1), ({.x1, .y2, .q12}, 2), ({.c}, -1), ({.x2, .y3}, -1),
    ({.x1, .y3, .q13}, 2), ({.d}, -1), ({.x2, .y4}, -1), ({.x1, .y4, .d}, -1), ({.q12}, -1),
    ({.x3, .y1}, -1), ({.x2, .y1, .q12}, 2), ({.q13}, -1), ({.x3, .y2}, -1),
    ({.x2, .y2, .a23}, 2), ({.q23}, -1), ({.x3, .y3}, -1), ({.x2, .y3, .q23}, 2), ({.q24}, -1),
    ({.x3, .y4}, -1), ({.x2, .y4, .q24}, 2), ({.q34}, -1), ({.x4, .y1}, -1),
    ({.x3, .y1, .q13}, 2), ({.q12, .q34}, -1), ({.x4, .y2}, -1), ({.x3, .y2, .q23}, 2),
    ({.q13, .q24}, -1), ({.x4, .y3}, -1), ({.x3, .y3, .a23}, 2), ({.q23, .c}, -1),
    ({.x4, .y4}, -1), ({.x3, .y4, .q34}, 2), ({.x1, .y2}, -1), ({.y1, .a23}, -1),
    ({.x4, .y1, .d}, 2), ({.x1, .y3}, -1), ({.y4, .d}, 1), ({.x4, .y2, .q24}, 2),
    ({.x2, .y1}, -1), ({.q12, .q34, .c}, 2), ({.x4, .y3, .q34}, 2), ({.q13, .q24, .c}, 2),
    ({.q23, .c, .d}, 2), ({.x4, .y4, .a23}, 1), ({.x1, .y1, .a23}, 1),
    ({.q12, .q34, .q13, .q24, .c}, -1), ({.x1, .x2, .y1, .y2, .q12}, -1),
    ({.x1, .x3, .y1, .y3, .q13}, -1), ({.x2, .x3, .y2, .y3, .a23}, -1),
    ({.x2, .x3, .y2, .y3, .q23}, -1), ({.x2, .x4, .y2, .y4, .q24}, -1),
    ({.x3, .x4, .y3, .y4, .q34}, -1), ({.x4, .y1, .q23, .c, .d}, -1) ]

/-- Coefficient `κ_S` of `H(X_S)` in the expanded form of `abelianSepFunctional`. -/
def coeff54 (S : NonemptySubsets Label16) : ℤ :=
  ((coeff54List.find? (fun p ↦ p.1 == S.1)).map Prod.snd).getD 0

theorem coeff54_def (S : NonemptySubsets Label16) :
    coeff54 S = ((coeff54List.find? (fun p ↦ p.1 == S.1)).map Prod.snd).getD 0 := by rfl

private lemma coeff54List_length : coeff54List.length = 54 := by decide
private lemma coeff54List_nonempty : ∀ p ∈ coeff54List, p.1.Nonempty := by decide
private lemma coeff54List_pairwise_ne : coeff54List.Pairwise (fun a b ↦ a.1 ≠ b.1) := by decide

private lemma pairwise_ne_fst_unique : ∀ {l : List (Finset Label16 × ℤ)},
    l.Pairwise (fun a b ↦ a.1 ≠ b.1) → ∀ {p q : Finset Label16 × ℤ},
    p ∈ l → q ∈ l → q.1 = p.1 → q = p
  | [], _, _, _, hp, _, _ => nomatch hp
  | _ :: _, hpw, p, q, hp, hq, hqp => by
    rw [List.pairwise_cons] at hpw
    rcases List.mem_cons.mp hp with rfl | hp' <;> rcases List.mem_cons.mp hq with rfl | hq'
    · rfl
    · exact absurd hqp.symm (hpw.1 q hq')
    · exact absurd hqp (hpw.1 p hp')
    · exact pairwise_ne_fst_unique hpw.2 hp' hq' hqp

private lemma coeff54_eq_of_mem {p : Finset Label16 × ℤ} (hp : p ∈ coeff54List)
    (hne : p.1.Nonempty) : coeff54 ⟨p.1, hne⟩ = p.2 := by
  rw [coeff54_def]
  cases hfind : coeff54List.find? (fun q ↦ q.1 == p.1) with
  | none => have hfalse := List.find?_eq_none.mp hfind p hp; simp at hfalse
  | some q =>
    have hqp := pairwise_ne_fst_unique coeff54List_pairwise_ne hp
      (List.mem_of_find?_eq_some hfind) (by simpa using List.find?_some hfind)
    simp [hqp]

private lemma exists_mem_of_coeff54_ne_zero {S : NonemptySubsets Label16} (hS : coeff54 S ≠ 0) :
    ∃ p ∈ coeff54List, p.1 = S.1 ∧ p.2 = coeff54 S := by
  rw [coeff54_def] at hS ⊢
  cases hfind : coeff54List.find? (fun q ↦ q.1 == S.1) with
  | none => simp [hfind] at hS
  | some q =>
    exact ⟨q, List.mem_of_find?_eq_some hfind, by simpa using List.find?_some hfind, by simp⟩

private def filterSuppList (P : Finset Label16 × ℤ → Bool) : List (NonemptySubsets Label16) :=
  (coeff54List.filter P).attach.map
    fun ⟨p, hp⟩ ↦ ⟨p.1, coeff54List_nonempty p (List.mem_of_mem_filter hp)⟩

private lemma filterSuppList_nodup (P : Finset Label16 × ℤ → Bool) : (filterSuppList P).Nodup := by
  refine List.Nodup.of_map Subtype.val ?_
  have hmap : (filterSuppList P).map Subtype.val = (coeff54List.filter P).map Prod.fst := by
    rw [filterSuppList, List.map_map, ← List.attach_map_val (l := coeff54List.filter P)]; rfl
  rw [hmap]; exact List.pairwise_map.mpr (coeff54List_pairwise_ne.sublist List.filter_sublist)

private lemma filter_coeff54_eq_toFinset {Q : ℤ → Bool} (hQ0 : Q 0 = false) :
    Finset.univ.filter (fun S : NonemptySubsets Label16 ↦ Q (coeff54 S)) =
      (filterSuppList fun p ↦ Q p.2).toFinset := by
  ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset,
    filterSuppList, List.mem_map, List.mem_attach, true_and, Subtype.exists, List.mem_filter]
  refine ⟨fun hS ↦ ?_, fun ⟨p, ⟨hp, hQp⟩, hS⟩ ↦ by subst hS; rwa [coeff54_eq_of_mem hp]⟩
  obtain ⟨p, hp, hp1, hp2⟩ := exists_mem_of_coeff54_ne_zero fun h0 ↦ by
    rw [h0, hQ0] at hS; exact Bool.false_ne_true hS
  exact ⟨p, ⟨hp, hp2 ▸ hS⟩, Subtype.ext hp1⟩

private lemma filter_coeff54_card {Q : ℤ → Bool} (hQ0 : Q 0 = false) :
    (Finset.univ.filter (fun S : NonemptySubsets Label16 ↦ Q (coeff54 S))).card =
      (coeff54List.filter fun p ↦ Q p.2).length := by
  rw [filter_coeff54_eq_toFinset hQ0, List.toFinset_card_of_nodup (filterSuppList_nodup _)]
  simp [filterSuppList]

/-- Exactly 54 coefficients of the expanded functional are nonzero (`app:coefficients`). -/
theorem coeff54_nonzero_count :
    (Finset.univ.filter fun S : NonemptySubsets Label16 ↦ coeff54 S ≠ 0).card = 54 := by
  have h := filter_coeff54_card (Q := fun x ↦ x != 0) rfl
  simp only [bne_iff_ne] at h; exact h.trans (by decide)

/-- Coefficient histogram of Table 2 (`app:coefficients`): counts of `-1`, `1`, and `2`. -/
theorem coeff54_hist :
    (Finset.univ.filter fun S : NonemptySubsets Label16 ↦ coeff54 S = -1).card = 35 ∧
    (Finset.univ.filter fun S : NonemptySubsets Label16 ↦ coeff54 S = 1).card = 3 ∧
    (Finset.univ.filter fun S : NonemptySubsets Label16 ↦ coeff54 S = 2).card = 16 := by
  have h1 := filter_coeff54_card (Q := fun x ↦ x == -1) rfl
  have h2 := filter_coeff54_card (Q := fun x ↦ x == 1) rfl
  have h3 := filter_coeff54_card (Q := fun x ↦ x == 2) rfl
  simp only [beq_iff_eq] at h1 h2 h3
  exact ⟨h1.trans (by decide), h2.trans (by decide), h3.trans (by decide)⟩

private noncomputable def evalTermList (ts : List (Finset Label16 × ℤ)) (h : EntropyVec Label16) :
    ℝ := (ts.map fun p ↦ (p.2 : ℝ) * evalEntropy p.1 h).sum

private lemma evalTermList_append (ts₁ ts₂ : List (Finset Label16 × ℤ)) (h : EntropyVec Label16) :
    evalTermList (ts₁ ++ ts₂) h = evalTermList ts₁ h + evalTermList ts₂ h := by
  simp [evalTermList, List.map_append, List.sum_append]

private def localDefectTerms (V P Q : Finset Label16) : List (Finset Label16 × ℤ) :=
  [(V, -1), (P, -1), (Q, -1), (P ∪ V, 2), (Q ∪ V, 2), (P ∪ Q ∪ V, -1)]

private lemma localDefectLin_eq_evalTermList (V P Q : Finset Label16) (h : EntropyVec Label16) :
    localDefectLin V P Q h = evalTermList (localDefectTerms V P Q) h := by
  rw [localDefectLin_apply, condEntropyLin_apply, condEntropyLin_apply, condMutualInfoLin_apply,
    Finset.union_comm V P, Finset.union_comm V Q]
  simp [evalTermList, localDefectTerms]; ring

private def abelianSepRawList : List (Finset Label16 × ℤ) :=
  [localDefectTerms {.q12} {.x1, .y2} {.y1, .x2}, localDefectTerms {.q34} {.x3, .y4} {.y3, .x4},
   localDefectTerms {.q13} {.x1, .y3} {.y1, .x3}, localDefectTerms {.q24} {.x2, .y4} {.y2, .x4},
   localDefectTerms {.q23} {.x2, .y3} {.y2, .x3}, localDefectTerms {.c} {.q12, .q34} {.q13, .q24},
   localDefectTerms {.d} {.c, .q23} {.x4, .y1}, localDefectTerms {.a23} {.x2, .y2} {.x3, .y3},
   [({.a23, .x4, .y4}, 1), ({.x4, .y4}, -1), ({.x1, .y1, .a23}, 1), ({.y1, .a23}, -1),
    ({.x1, .d, .y4}, -1), ({.d, .y4}, 1)]].flatten

private lemma abelianSepFunctional_eq_evalTermList_raw (h : EntropyVec Label16) :
    abelianSepFunctional h = evalTermList abelianSepRawList h := by
  rw [abelianSepFunctional_apply]
  simp only [abelianSepRawList, List.flatten_cons, List.flatten_nil, List.append_nil,
    evalTermList_append, localDefectLin_eq_evalTermList]
  have hu1 : ({.a23} ∪ {.x4, .y4} : Finset Label16) = {.a23, .x4, .y4} := by decide
  have hu2 : ({.x1} ∪ {.y1, .a23} : Finset Label16) = {.x1, .y1, .a23} := by decide
  have hu3 : ({.x1} ∪ {.d, .y4} : Finset Label16) = {.x1, .d, .y4} := by decide
  simp only [condEntropyLin_apply, hu1, hu2, hu3, evalTermList, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil]; ring

private lemma abelianSepRawList_length : abelianSepRawList.length = 54 := by decide
private lemma abelianSepRawList_pairwise_ne :
    abelianSepRawList.Pairwise (fun a b ↦ a.1 ≠ b.1) := by decide
private lemma abelianSepRawList_subset : ∀ p ∈ abelianSepRawList, p ∈ coeff54List := by decide

/-- Equivalence between `abelianSepFunctional` and the explicit 54-term sum from Table 2
(`app:coefficients`). -/
theorem abelianSepFunctional_eq_sum_coeff54 (h : EntropyVec Label16) :
    abelianSepFunctional h = ∑ S : NonemptySubsets Label16, (coeff54 S : ℝ) * h S := by
  have hnodup_raw : abelianSepRawList.Nodup :=
    abelianSepRawList_pairwise_ne.imp fun hne hpe ↦ hne (congrArg Prod.fst hpe)
  have hnodup_c : coeff54List.Nodup :=
    coeff54List_pairwise_ne.imp fun hne hpe ↦ hne (congrArg Prod.fst hpe)
  have hfin_eq : abelianSepRawList.toFinset = coeff54List.toFinset := by
    refine Finset.eq_of_subset_of_card_le (fun p hp ↦ List.mem_toFinset.mpr
      (abelianSepRawList_subset p (List.mem_toFinset.mp hp))) ?_
    rw [List.toFinset_card_of_nodup hnodup_raw, List.toFinset_card_of_nodup hnodup_c,
      abelianSepRawList_length, coeff54List_length]
  have hfl : coeff54List.filter (fun p ↦ p.2 != 0) = coeff54List := by decide
  have hsupp_eq : Finset.univ.filter (fun S : NonemptySubsets Label16 ↦ coeff54 S ≠ 0) =
      (filterSuppList fun p ↦ p.2 != 0).toFinset := by
    have h1 := filter_coeff54_eq_toFinset (Q := fun x ↦ x != 0) rfl
    simp only [bne_iff_ne] at h1; exact h1
  have hsupp_list : filterSuppList (fun p ↦ p.2 != 0) =
      coeff54List.attach.map fun ⟨p, hp⟩ ↦ ⟨p.1, coeff54List_nonempty p hp⟩ :=
    List.ext_getElem (by simp [filterSuppList, hfl]) fun _ _ _ ↦
      Subtype.ext (by simp [filterSuppList, hfl])
  have hrhs : (∑ S : NonemptySubsets Label16, (coeff54 S : ℝ) * h S) =
      evalTermList coeff54List h := by
    rw [← Finset.sum_subset (Finset.subset_univ (filterSuppList fun p ↦ p.2 != 0).toFinset) ?_]
    · rw [List.sum_toFinset _ (filterSuppList_nodup _), hsupp_list, evalTermList,
        ← List.attach_map_val (l := coeff54List), List.map_map]
      refine congrArg List.sum (List.map_congr_left fun ⟨p, hp⟩ _ ↦ ?_)
      simp only [Function.comp_def, coeff54_eq_of_mem hp (coeff54List_nonempty p hp),
        evalEntropy_of_nonempty (coeff54List_nonempty p hp)]
    · intro S _ hSnot; simp [show coeff54 S = 0 by
        by_contra hne; exact hSnot (hsupp_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ S, hne⟩)]
  rw [abelianSepFunctional_eq_evalTermList_raw, evalTermList, ← List.sum_toFinset _ hnodup_raw,
    hfin_eq, List.sum_toFinset _ hnodup_c, ← evalTermList, hrhs]

end ExpandedCoefficients

end Papers.arxiv_2608_09543

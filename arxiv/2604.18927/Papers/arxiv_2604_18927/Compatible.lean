module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sofiane Bouarroudj, Jiefeng Liu, Liwen
   Zhang, "Hyper relative differential operators on Lie algebras", arXiv:2604.18927,
   https://arxiv.org/abs/2604.18927v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_18927.DualNijenhuis

/-!
# KN-Structures and Compatible $\mathcal{O}$-Operators

Formalization of the second part of Section 3.2 of Sofiane Bouarroudj, Jiefeng Liu, and Liwen
Zhang, *Hyper relative differential operators on Lie algebras*, `arXiv:2604.18927v1`:

1. **Pre-Lie and $\mathcal{O}$-operator brackets**: `oOpMul`, `isLeftSymmetric_oOpMul`,
   `oOpBracket`, `isLieBracket_oOpBracket`, `oOpBracketHom`, `deformedOOpBracket`, and
   `dualNijOOpBracket`.
2. **KN-structures**: `IsKNStructure`, the characteristic-free coincidence of $[\cdot, \cdot]^T_S$,
   $\{\cdot, \cdot\}_{\varrho}^T$, and $[\cdot, \cdot]^{N \circ T}$, Nijenhuis integrability of
   $S$ on $(V, [\cdot, \cdot]^T)$, the deformed $\mathcal{O}$-operator theorems (`pro:TS1`), and
   the linear-combination power law (`IsKNStructure.pow_linearCombo`).
3. **Compatible $\mathcal{O}$-operators and hyper-RDO KN-structures**: `AreCompatibleOOperators`,
   the sum equivalence `areCompatibleOOperators_iff_add`, the hierarchy $(N^k \circ T, N^l \circ T)$
   (`IsKNStructure.areCompatible_pow`), the KD-to-KN construction (`IsKDStructure.toKNStructure`),
   and hyper-RDO KN-structures and compatible $\mathcal{O}$-operators (`thm:hyper-KN`,
   `IsHyperRDO.areCompatible_inv`).

## Main declarations

- `Papers.arxiv_2604_18927.oOpMul`, `Papers.arxiv_2604_18927.oOpBracket`,
  `Papers.arxiv_2604_18927.oOpBracketHom`,
  `Papers.arxiv_2604_18927.deformedOOpBracket`,
  `Papers.arxiv_2604_18927.dualNijOOpBracket`
- `Papers.arxiv_2604_18927.IsKNStructure`,
  `Papers.arxiv_2604_18927.IsKNStructure.deformedOOpBracket_eq_dualNijOOpBracket`,
  `Papers.arxiv_2604_18927.IsKNStructure.nijenhuisTorsion_oOpBracket_eq_zero`,
  `Papers.arxiv_2604_18927.IsKNStructure.isNijenhuisOp_oOpBracket`,
  `Papers.arxiv_2604_18927.IsKNStructure.isKupershmidtOOperator_deformed`,
  `Papers.arxiv_2604_18927.IsKNStructure.isKupershmidtOOperator_comp`,
  `Papers.arxiv_2604_18927.IsKNStructure.pow_linearCombo`,
  `Papers.arxiv_2604_18927.IsKNStructure.isKNStructure_pow`,
  `Papers.arxiv_2604_18927.IsKNStructure.areCompatible_pow`
- `Papers.arxiv_2604_18927.AreCompatibleOOperators`,
  `Papers.arxiv_2604_18927.areCompatibleOOperators_iff_add`,
  `Papers.arxiv_2604_18927.IsKDStructure.toKNStructure`,
  `Papers.arxiv_2604_18927.IsHyperRDO.isKNStructure_of_ne`,
  `Papers.arxiv_2604_18927.IsHyperRDO.areCompatible_comp_of_ne`,
  `Papers.arxiv_2604_18927.IsHyperRDO.areCompatible_inv`

## Source correspondence

Formalizes Section 3.2 (`pro:TS1`, `pro:hierarchy`, `pro:hyper-KN`, `thm:hyper-KN`, and the
final corollary) of
`Hyper-differential-operators0120-2.tex` (`arXiv:2604.18927v1`) in
standard Lean axioms over arbitrary commutative rings.

## Formalization Notes

None for Section 3. Every result (including Nijenhuis integrability of $S$ on
$(V, [\cdot, \cdot]^T)$ and the compatible hierarchy $(N^k \circ T, N^l \circ T)$) holds without
assuming characteristic different from $2$.
-/

@[expose] public section

namespace Papers.arxiv_2604_18927

open PaperLib

private lemma zmod3_sub_one_ne_self_compat (i : ZMod 3) : i - 1 ≠ i := by
  have h : ∀ a : ZMod 3, a - 1 ≠ a := by decide
  exact h i

private lemma zmod3_add_one_ne_self_compat (i : ZMod 3) : i + 1 ≠ i := by
  have h : ∀ a : ZMod 3, a + 1 ≠ a := by decide
  exact h i

private lemma zmod3_ne_cases_compat {i j : ZMod 3} (hij : i ≠ j) : j = i + 1 ∨ j = i - 1 := by
  have h : ∀ a b : ZMod 3, a ≠ b → b = a + 1 ∨ b = a - 1 := by decide
  exact h i j hij

private lemma zmod3_sub_one_ne_add_one_compat (i : ZMod 3) : i - 1 ≠ i + 1 := by
  have h : ∀ a : ZMod 3, a - 1 ≠ a + 1 := by decide
  exact h i

private lemma zmod3_add_one_add_one_compat (i : ZMod 3) : i + 1 + 1 = i - 1 := by
  fin_cases i <;> decide

private lemma zmod3_add_sub_one_compat (i : ZMod 3) : i + 1 - 1 = i := by ring

private lemma end_pow_succ_apply_c {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (A : Module.End R M) (k : ℕ) (x : M) : (A ^ (k + 1)) x = A ((A ^ k) x) := by
  rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply]

/-! ### 1. Pre-Lie Multiplication and Sub-Adjacent $\mathcal{O}$-Operator Brackets -/

section OOpBrackets

variable {R L V : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup V] [Module R V] [LieRingModule L V] [LieModule R L V]

/-- The multiplication $u \star^T v = \rho(Tu)v$ on $V$ induced by a linear map $T : V \to L$. -/
def oOpMul (T : V →ₗ[R] L) : V →ₗ[R] V →ₗ[R] V :=
  LinearMap.mk₂ R (fun u v ↦ ⁅T u, v⁆)
    (fun _ _ _ ↦ by simp only [map_add, add_lie])
    (fun _ _ _ ↦ by simp only [map_smul, smul_lie])
    (fun _ _ _ ↦ by simp only [lie_add])
    (fun _ _ _ ↦ by simp only [lie_smul])

/-- Definitional unfolding of `oOpMul`. -/
theorem oOpMul_def (T : V →ₗ[R] L) (u v : V) : oOpMul T u v = ⁅T u, v⁆ := rfl

/-- Pointwise evaluation of `oOpMul`. -/
@[simp, grind =]
theorem oOpMul_apply (T : V →ₗ[R] L) (u v : V) : oOpMul T u v = ⁅T u, v⁆ := rfl

/-- When $T$ is a Kupershmidt $\mathcal{O}$-operator, $u \star^T v = \rho(Tu)v$ defines a
left-symmetric (pre-Lie) algebra structure on $V$. -/
theorem isLeftSymmetric_oOpMul {T : V →ₗ[R] L} (hT : LieModule.IsKupershmidtOOperator T) :
    LinearMap.IsLeftSymmetric (oOpMul T) := by
  intro u v w
  simp only [LinearMap.mulAssociator_apply, oOpMul_apply]
  have h1 := LieModule.isKupershmidtOOperator_iff.mp hT u v
  have hjac := congrArg (fun x : L ↦ ⁅x, w⁆) h1
  rw [lie_lie] at hjac
  apply sub_eq_zero.mp
  calc (⁅T ⁅T u, v⁆, w⁆ - ⁅T u, ⁅T v, w⁆⁆) - (⁅T ⁅T v, u⁆, w⁆ - ⁅T v, ⁅T u, w⁆⁆)
      = ⁅T (⁅T u, v⁆ - ⁅T v, u⁆), w⁆ - (⁅T u, ⁅T v, w⁆⁆ - ⁅T v, ⁅T u, w⁆⁆) := by
        rw [map_sub, sub_lie]; abel
    _ = 0 := by rw [← hjac, sub_self]

/-- The sub-adjacent bracket $[u, v]^T = \rho(Tu)v - \rho(Tv)u$ on $V$ induced by $T : V \to L$. -/
def oOpBracket (T : V →ₗ[R] L) : V →ₗ[R] V →ₗ[R] V :=
  LinearMap.commBracket (oOpMul T)

/-- Definitional unfolding of `oOpBracket`. -/
theorem oOpBracket_def (T : V →ₗ[R] L) : oOpBracket T = LinearMap.commBracket (oOpMul T) := rfl

/-- Pointwise evaluation of `oOpBracket`. -/
@[simp, grind =]
theorem oOpBracket_apply (T : V →ₗ[R] L) (u v : V) :
    oOpBracket T u v = ⁅T u, v⁆ - ⁅T v, u⁆ := rfl

/-- Alternating property $[u, u]^T = 0$ of `oOpBracket T`. -/
theorem oOpBracket_self (T : V →ₗ[R] L) (u : V) : oOpBracket T u u = 0 :=
  LinearMap.commBracket_self (oOpMul T) u

/-- Skew-symmetry $[v, u]^T = -[u, v]^T$ of `oOpBracket T`. -/
theorem oOpBracket_skew (T : V →ₗ[R] L) (u v : V) : oOpBracket T v u = -oOpBracket T u v :=
  LinearMap.commBracket_swap (oOpMul T) v u

/-- For a Kupershmidt $\mathcal{O}$-operator $T$, `oOpBracket T` satisfies the cyclic Jacobi
identity. -/
theorem isLieBracket_oOpBracket {T : V →ₗ[R] L} (hT : LieModule.IsKupershmidtOOperator T) :
    LinearMap.IsLieBracket (oOpBracket T) :=
  (isLeftSymmetric_oOpMul hT).isLieAdmissible.isLieBracket_commBracket

/-- `LieRing` instance on `LinearMap.BilinLie (oOpBracket T)` for an $\mathcal{O}$-operator
$T$. -/
@[instance_reducible]
def oOpLieRing {T : V →ₗ[R] L} (hT : LieModule.IsKupershmidtOOperator T) :
    LieRing (LinearMap.BilinLie (oOpBracket T)) :=
  LinearMap.BilinLie.lieRing (oOpBracket_self T) (isLieBracket_oOpBracket hT).2

/-- `LieAlgebra` instance on `LinearMap.BilinLie (oOpBracket T)` for an $\mathcal{O}$-operator
$T$. -/
@[instance_reducible]
def oOpLieAlgebra {T : V →ₗ[R] L} (hT : LieModule.IsKupershmidtOOperator T) :
    @LieAlgebra R (LinearMap.BilinLie (oOpBracket T)) _ (oOpLieRing hT) :=
  LinearMap.BilinLie.lieAlgebra (oOpBracket_self T) (isLieBracket_oOpBracket hT).2

/-- Fact-keyed `LieRing` instance on `LinearMap.BilinLie (oOpBracket T)`. -/
instance instLieRingBilinLieOOpBracket (T : V →ₗ[R] L)
    [hT : Fact (LieModule.IsKupershmidtOOperator T)] :
    LieRing (LinearMap.BilinLie (oOpBracket T)) :=
  oOpLieRing hT.out

/-- Fact-keyed `LieAlgebra` instance on `LinearMap.BilinLie (oOpBracket T)`. -/
instance instLieAlgebraBilinLieOOpBracket (T : V →ₗ[R] L)
    [hT : Fact (LieModule.IsKupershmidtOOperator T)] :
    LieAlgebra R (LinearMap.BilinLie (oOpBracket T)) :=
  oOpLieAlgebra hT.out

/-- A Kupershmidt $\mathcal{O}$-operator $T$ is a Lie algebra morphism
$(V, [\cdot, \cdot]^T) \to L$. -/
def oOpBracketHom (T : V →ₗ[R] L) [hT : Fact (LieModule.IsKupershmidtOOperator T)] :
    LinearMap.BilinLie (oOpBracket T) →ₗ⁅R⁆ L where
  toFun u := T u.val
  map_add' u v := map_add T u.val v.val
  map_smul' r u := map_smul T r u.val
  map_lie' {u v} := (LieModule.isKupershmidtOOperator_iff.mp hT.out u.val v.val).symm

/-- Pointwise evaluation of `oOpBracketHom`. -/
@[simp, grind =]
theorem oOpBracketHom_apply (T : V →ₗ[R] L) [Fact (LieModule.IsKupershmidtOOperator T)]
    (u : LinearMap.BilinLie (oOpBracket T)) : oOpBracketHom T u = T u.val := rfl

/-- The deformed bracket $[u, v]^T_S = [Su, v]^T + [u, Sv]^T - S[u, v]^T$ on $V$. -/
def deformedOOpBracket (T : V →ₗ[R] L) (S : Module.End R V) : V →ₗ[R] V →ₗ[R] V :=
  LinearMap.mk₂ R (fun u v ↦ oOpBracket T (S u) v + oOpBracket T u (S v) - S (oOpBracket T u v))
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, smul_add, smul_sub])
    (fun _ _ _ ↦ by simp only [map_add]; abel)
    (fun _ _ _ ↦ by simp only [map_smul, smul_add, smul_sub])

/-- Definitional unfolding of `deformedOOpBracket`. -/
theorem deformedOOpBracket_def (T : V →ₗ[R] L) (S : Module.End R V) (u v : V) :
    deformedOOpBracket T S u v =
      oOpBracket T (S u) v + oOpBracket T u (S v) - S (oOpBracket T u v) := rfl

/-- Pointwise evaluation of `deformedOOpBracket`. -/
@[simp, grind =]
theorem deformedOOpBracket_apply (T : V →ₗ[R] L) (S : Module.End R V) (u v : V) :
    deformedOOpBracket T S u v =
      oOpBracket T (S u) v + oOpBracket T u (S v) - S (oOpBracket T u v) := rfl

/-- The bracket $\{u, v\}_{\varrho}^T = \varrho(Tu)v - \varrho(Tv)u$ on $V$ induced by the
deformed representation `dualNijAction N S`. -/
def dualNijOOpBracket (T : V →ₗ[R] L) (N : Module.End R L) (S : Module.End R V) :
    V →ₗ[R] V →ₗ[R] V :=
  LinearMap.mk₂ R (fun u v ↦ dualNijAction N S (T u) v - dualNijAction N S (T v) u)
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, smul_sub])
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, smul_sub])

/-- Definitional unfolding of `dualNijOOpBracket`. -/
theorem dualNijOOpBracket_def (T : V →ₗ[R] L) (N : Module.End R L) (S : Module.End R V) (u v : V) :
    dualNijOOpBracket T N S u v =
      dualNijAction N S (T u) v - dualNijAction N S (T v) u := rfl

/-- Pointwise evaluation of `dualNijOOpBracket`. -/
@[simp, grind =]
theorem dualNijOOpBracket_apply (T : V →ₗ[R] L) (N : Module.End R L) (S : Module.End R V)
    (u v : V) :
    dualNijOOpBracket T N S u v =
      dualNijAction N S (T u) v - dualNijAction N S (T v) u := rfl

end OOpBrackets

/-! ### 2. KN-Structures and Deformed $\mathcal{O}$-Operators -/

section KNStructures

variable {R L V : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup V] [Module R V] [LieRingModule L V] [LieModule R L V]

/-- A triple $(T, S, N)$ consisting of an $\mathcal{O}$-operator $T : V \to L$ and a
dual-Nijenhuis pair $(N, S)$ is a *Kupershmidt-dual-Nijenhuis structure (KN-structure)* if
$N \circ T = T \circ S$ and $[\cdot, \cdot]^T_S = [\cdot, \cdot]^{N \circ T}$. -/
def IsKNStructure (T : V →ₗ[R] L) (S : Module.End R V) (N : Module.End R L) : Prop :=
  LieModule.IsKupershmidtOOperator T ∧ IsDualNijenhuisPair N S ∧
    N ∘ₗ T = T ∘ₗ S ∧ deformedOOpBracket T S = oOpBracket (N ∘ₗ T)

/-- Definitional unfolding of `IsKNStructure`. -/
theorem isKNStructure_def (T : V →ₗ[R] L) (S : Module.End R V) (N : Module.End R L) :
    IsKNStructure T S N =
      (LieModule.IsKupershmidtOOperator T ∧ IsDualNijenhuisPair N S ∧
        N ∘ₗ T = T ∘ₗ S ∧ deformedOOpBracket T S = oOpBracket (N ∘ₗ T)) := rfl

/-- Pointwise characterization of `IsKNStructure`. -/
@[simp, grind =]
theorem isKNStructure_iff {T : V →ₗ[R] L} {S : Module.End R V} {N : Module.End R L} :
    IsKNStructure T S N ↔
      LieModule.IsKupershmidtOOperator T ∧ IsDualNijenhuisPair N S ∧
        N ∘ₗ T = T ∘ₗ S ∧ deformedOOpBracket T S = oOpBracket (N ∘ₗ T) := Iff.rfl

/-- Projection to the $\mathcal{O}$-operator hypothesis of a KN-structure. -/
theorem IsKNStructure.isKupershmidtOOperator {T : V →ₗ[R] L} {S : Module.End R V}
    {N : Module.End R L} (h : IsKNStructure T S N) :
    LieModule.IsKupershmidtOOperator T := h.1

/-- Projection to the dual-Nijenhuis pair hypothesis of a KN-structure. -/
theorem IsKNStructure.isDualNijenhuisPair {T : V →ₗ[R] L} {S : Module.End R V}
    {N : Module.End R L} (h : IsKNStructure T S N) : IsDualNijenhuisPair N S := h.2.1

/-- Commutation relation $N \circ T = T \circ S$ of a KN-structure. -/
theorem IsKNStructure.comp_eq {T : V →ₗ[R] L} {S : Module.End R V} {N : Module.End R L}
    (h : IsKNStructure T S N) : N ∘ₗ T = T ∘ₗ S := h.2.2.1

/-- Bracket relation $[\cdot, \cdot]^T_S = [\cdot, \cdot]^{N \circ T}$ of a KN-structure. -/
theorem IsKNStructure.deformedOOpBracket_eq {T : V →ₗ[R] L} {S : Module.End R V}
    {N : Module.End R L} (h : IsKNStructure T S N) :
    deformedOOpBracket T S = oOpBracket (N ∘ₗ T) := h.2.2.2

/-- Key pointwise identity $S([u, v]^T) = \rho(Tu)(Sv) - \rho(Tv)(Su)$ of a KN-structure. -/
theorem IsKNStructure.apply_oOpBracket {T : V →ₗ[R] L} {S : Module.End R V} {N : Module.End R L}
    (h : IsKNStructure T S N) (u v : V) :
    S (oOpBracket T u v) = ⁅T u, S v⁆ - ⁅T v, S u⁆ := by
  have heq := LinearMap.congr_fun (LinearMap.congr_fun h.2.2.2 u) v
  simp only [deformedOOpBracket_apply, oOpBracket_apply, LinearMap.comp_apply] at heq
  have hTS : ∀ w : V, N (T w) = T (S w) := fun w ↦ LinearMap.congr_fun h.2.2.1 w
  rw [hTS u, hTS v] at heq
  apply sub_eq_zero.mp
  calc S (oOpBracket T u v) - (⁅T u, S v⁆ - ⁅T v, S u⁆)
      = (⁅T (S u), v⁆ - ⁅T (S v), u⁆) -
          (⁅T (S u), v⁆ - ⁅T v, S u⁆ + (⁅T u, S v⁆ - ⁅T (S v), u⁆) -
            S (⁅T u, v⁆ - ⁅T v, u⁆)) := by
          simp only [oOpBracket_apply]; abel
    _ = 0 := by rw [heq, sub_self]

/-- Helper constructing `IsKNStructure` from `comp_eq` and `apply_oOpBracket`. -/
private theorem isKNStructure_of_apply_oOpBracket {T : V →ₗ[R] L} {S : Module.End R V}
    {N : Module.End R L} (hT : LieModule.IsKupershmidtOOperator T)
    (hNS : IsDualNijenhuisPair N S) (hcomp : N ∘ₗ T = T ∘ₗ S)
    (hSbr : ∀ u v : V, S (oOpBracket T u v) = ⁅T u, S v⁆ - ⁅T v, S u⁆) :
    IsKNStructure T S N := by
  refine ⟨hT, hNS, hcomp, ?_⟩
  ext u v
  have hTS : ∀ w : V, N (T w) = T (S w) := fun w ↦ LinearMap.congr_fun hcomp w
  have hs := hSbr u v
  simp only [oOpBracket_apply] at hs
  simp only [deformedOOpBracket_apply, oOpBracket_apply, LinearMap.comp_apply, hTS, hs]
  abel

/-- Negating both $S$ and $N$ preserves KN-structures. -/
theorem IsKNStructure.neg {T : V →ₗ[R] L} {S : Module.End R V} {N : Module.End R L}
    (h : IsKNStructure T S N) : IsKNStructure T (-S) (-N) := by
  refine isKNStructure_of_apply_oOpBracket h.1 h.2.1.neg ?_ fun u v ↦ ?_
  · simp only [LinearMap.neg_comp, LinearMap.comp_neg, h.2.2.1]
  · simp only [LinearMap.neg_apply, lie_neg, h.apply_oOpBracket u v]; abel

/-- Scaling the $\mathcal{O}$-operator preserves KN-structures. -/
theorem IsKNStructure.smul_oOp (c : R) {T : V →ₗ[R] L} {S : Module.End R V} {N : Module.End R L}
    (h : IsKNStructure T S N) : IsKNStructure (c • T) S N := by
  refine isKNStructure_of_apply_oOpBracket (h.1.smul c) h.2.1 ?_ fun u v ↦ ?_
  · simp only [LinearMap.comp_smul, LinearMap.smul_comp, h.2.2.1]
  · have hs := h.apply_oOpBracket u v
    simp only [oOpBracket_apply, LinearMap.smul_apply, smul_lie] at hs ⊢
    rw [← smul_sub, map_smul, hs, smul_sub]

/-- Negating the $\mathcal{O}$-operator preserves KN-structures. -/
theorem IsKNStructure.neg_oOp {T : V →ₗ[R] L} {S : Module.End R V} {N : Module.End R L}
    (h : IsKNStructure T S N) : IsKNStructure (-T) S N := by
  simpa only [neg_one_smul] using h.smul_oOp (-1)

/-- In any KN-structure $(T, S, N)$, all three brackets $[\cdot, \cdot]^T_S$,
$\{\cdot, \cdot\}_{\varrho}^T$, and $[\cdot, \cdot]^{N \circ T}$ coincide. -/
theorem IsKNStructure.deformedOOpBracket_eq_dualNijOOpBracket {T : V →ₗ[R] L}
    {S : Module.End R V} {N : Module.End R L} (h : IsKNStructure T S N) :
    deformedOOpBracket T S = dualNijOOpBracket T N S := by
  ext u v
  have hTS : ∀ w : V, N (T w) = T (S w) := fun w ↦ LinearMap.congr_fun h.2.2.1 w
  have hs : S ⁅T u, v⁆ - S ⁅T v, u⁆ = ⁅T u, S v⁆ - ⁅T v, S u⁆ := by
    simpa only [oOpBracket_apply, map_sub] using h.apply_oOpBracket u v
  simp only [deformedOOpBracket_apply, dualNijOOpBracket_apply, dualNijAction_apply,
    oOpBracket_apply, map_sub, hTS]
  apply sub_eq_zero.mp
  calc (⁅T (S u), v⁆ - ⁅T v, S u⁆ + (⁅T u, S v⁆ - ⁅T (S v), u⁆) - (S ⁅T u, v⁆ - S ⁅T v, u⁆)) -
        (⁅T (S u), v⁆ + S ⁅T u, v⁆ - ⁅T u, S v⁆ - (⁅T (S v), u⁆ + S ⁅T v, u⁆ - ⁅T v, S u⁆))
      = ((⁅T u, S v⁆ - ⁅T v, S u⁆) - (S ⁅T u, v⁆ - S ⁅T v, u⁆)) +
          ((⁅T u, S v⁆ - ⁅T v, S u⁆) - (S ⁅T u, v⁆ - S ⁅T v, u⁆)) := by abel
    _ = 0 := by rw [hs, sub_self, add_zero]

/-- Coincidence $\{ \cdot, \cdot \}_{\varrho}^T = [\cdot, \cdot]^{N \circ T}$ in any
KN-structure $(T, S, N)$. -/
theorem IsKNStructure.dualNijOOpBracket_eq {T : V →ₗ[R] L} {S : Module.End R V}
    {N : Module.End R L} (h : IsKNStructure T S N) :
    dualNijOOpBracket T N S = oOpBracket (N ∘ₗ T) :=
  h.deformedOOpBracket_eq_dualNijOOpBracket.symm.trans h.deformedOOpBracket_eq

/-- Power law $S^k([u, v]^T) = \rho(Tu)(S^k v) - \rho(Tv)(S^k u)$ in any KN-structure
$(T, S, N)$, for all $k \in \mathbb{N}$. -/
theorem IsKNStructure.apply_oOpBracket_pow {T : V →ₗ[R] L} {S : Module.End R V}
    {N : Module.End R L} (h : IsKNStructure T S N) (k : ℕ) (u v : V) :
    (S ^ k) (oOpBracket T u v) = ⁅T u, (S ^ k) v⁆ - ⁅T v, (S ^ k) u⁆ := by
  induction k generalizing u v with
  | zero => simp [oOpBracket_apply]
  | succ k ih =>
    have hSkT : ∀ w : V, T ((S ^ k) w) = (N ^ k) (T w) := fun w ↦ by
      clear ih
      induction k generalizing w with
      | zero => rfl
      | succ k ihk =>
        calc T ((S ^ (k + 1)) w) = T ((S ^ k) (S w)) := by
              rw [pow_succ, Module.End.mul_eq_comp, LinearMap.comp_apply]
          _ = (N ^ k) (T (S w)) := ihk (S w)
          _ = (N ^ k) (N (T w)) := by
              have hTS : N (T w) = T (S w) := LinearMap.congr_fun h.2.2.1 w
              rw [← hTS]
          _ = (N ^ (k + 1)) (T w) := by
              rw [pow_succ, Module.End.mul_eq_comp, LinearMap.comp_apply]
    have hstep1 : S ⁅T u, (S ^ k) v⁆ - ⁅T u, S ((S ^ k) v)⁆ =
        S ⁅T ((S ^ k) v), u⁆ - ⁅T ((S ^ k) v), S u⁆ := by
      have hs := h.apply_oOpBracket u ((S ^ k) v)
      simp only [oOpBracket_apply] at hs
      apply sub_eq_zero.mp
      calc S ⁅T u, (S ^ k) v⁆ - ⁅T u, S ((S ^ k) v)⁆ -
            (S ⁅T ((S ^ k) v), u⁆ - ⁅T ((S ^ k) v), S u⁆)
          = S (⁅T u, (S ^ k) v⁆ - ⁅T ((S ^ k) v), u⁆) -
              (⁅T u, S ((S ^ k) v)⁆ - ⁅T ((S ^ k) v), S u⁆) := by
            rw [map_sub]; abel
        _ = 0 := sub_eq_zero.mpr hs
    have hstep2 : S ⁅(N ^ k) (T v), u⁆ - ⁅(N ^ k) (T v), S u⁆ =
        S ⁅T v, (S ^ k) u⁆ - ⁅T v, S ((S ^ k) u)⁆ := by
      have hco := toEnd_pow_comm_pow_apply h.2.1 k 1 (T v) u
      simp only [pow_one] at hco
      apply sub_eq_zero.mp
      calc S ⁅(N ^ k) (T v), u⁆ - ⁅(N ^ k) (T v), S u⁆ -
            (S ⁅T v, (S ^ k) u⁆ - ⁅T v, S ((S ^ k) u)⁆)
          = (S ⁅(N ^ k) (T v), u⁆ + ⁅T v, S ((S ^ k) u)⁆ - S ⁅T v, (S ^ k) u⁆) -
              ⁅(N ^ k) (T v), S u⁆ := by abel
        _ = 0 := by rw [← hco, sub_self]
    rw [end_pow_succ_apply_c, ih u v, map_sub, end_pow_succ_apply_c S k v,
      end_pow_succ_apply_c S k u]
    rw [hSkT v] at hstep1
    have hcomb := hstep1.trans hstep2
    apply sub_eq_zero.mp
    calc S ⁅T u, (S ^ k) v⁆ - S ⁅T v, (S ^ k) u⁆ - (⁅T u, S ((S ^ k) v)⁆ - ⁅T v, S ((S ^ k) u)⁆)
        = (S ⁅T u, (S ^ k) v⁆ - ⁅T u, S ((S ^ k) v)⁆) -
            (S ⁅T v, (S ^ k) u⁆ - ⁅T v, S ((S ^ k) u)⁆) := by abel
      _ = 0 := sub_eq_zero.mpr hcomb

private lemma apply_deformedOOpBracket_eq {T : V →ₗ[R] L} {S : Module.End R V} {N : Module.End R L}
    (h : IsKNStructure T S N) (u v : V) :
    S (deformedOOpBracket T S u v) = oOpBracket T (S u) (S v) := by
  have hdef := LinearMap.congr_fun (LinearMap.congr_fun h.2.2.2 u) v
  simp only [oOpBracket_apply, LinearMap.comp_apply] at hdef
  have hTS : ∀ w : V, N (T w) = T (S w) := fun w ↦ LinearMap.congr_fun h.2.2.1 w
  rw [hTS u, hTS v] at hdef
  have hc1 := h.2.1.2 (T u) v
  have hc2 := h.2.1.2 (T v) u
  rw [hTS u] at hc1
  rw [hTS v] at hc2
  have hS1 := h.apply_oOpBracket u v
  have hS2 : S (S (oOpBracket T u v)) = ⁅T u, S (S v)⁆ - ⁅T v, S (S u)⁆ := by
    simpa only [pow_two, Module.End.mul_eq_comp, LinearMap.comp_apply] using
      h.apply_oOpBracket_pow 2 u v
  rw [oOpBracket_apply] at hS1 hS2
  rw [hdef, map_sub, oOpBracket_apply]
  apply sub_eq_zero.mp
  calc (S ⁅T (S u), v⁆ - S ⁅T (S v), u⁆) - (⁅T (S u), S v⁆ - ⁅T (S v), S u⁆)
      = (S ⁅T (S u), v⁆ - ⁅T (S u), S v⁆) - (S ⁅T (S v), u⁆ - ⁅T (S v), S u⁆) := by abel
    _ = (S ⁅T u, S v⁆ - ⁅T u, S (S v)⁆) - (S ⁅T v, S u⁆ - ⁅T v, S (S u)⁆) := by
        rw [hc1, hc2]; abel
    _ = S (⁅T u, S v⁆ - ⁅T v, S u⁆) - (⁅T u, S (S v)⁆ - ⁅T v, S (S u)⁆) := by
        rw [map_sub]; abel
    _ = 0 := by rw [← hS1, ← hS2, sub_self]

/-- In any KN-structure $(T, S, N)$, $S$ has vanishing Nijenhuis torsion with respect to the
sub-adjacent Lie bracket $[\cdot, \cdot]^T$. -/
theorem IsKNStructure.nijenhuisTorsion_oOpBracket_eq_zero {T : V →ₗ[R] L}
    {S : Module.End R V} {N : Module.End R L} (h : IsKNStructure T S N) :
    LinearMap.nijenhuisTorsion (oOpBracket T) S = 0 := by
  ext u v
  simp only [LinearMap.nijenhuisTorsion_apply, LinearMap.zero_apply]
  have hcalc := (apply_deformedOOpBracket_eq h u v).symm
  simp only [deformedOOpBracket_apply, map_sub, map_add] at hcalc
  apply sub_eq_zero.mp
  calc (oOpBracket T (S u) (S v) - S (oOpBracket T (S u) v) - S (oOpBracket T u (S v)) +
          S (S (oOpBracket T u v))) - 0
      = oOpBracket T (S u) (S v) -
          (S (oOpBracket T (S u) v) + S (oOpBracket T u (S v)) - S (S (oOpBracket T u v))) := by
        abel
    _ = 0 := sub_eq_zero.mpr hcalc

/-- In any KN-structure $(T, S, N)$, conjugating $S$ to `LinearMap.BilinLie (oOpBracket T)` yields
a Nijenhuis operator `IsNijenhuisOp`. -/
theorem IsKNStructure.isNijenhuisOp_oOpBracket {T : V →ₗ[R] L} {S : Module.End R V}
    {N : Module.End R L} (h : IsKNStructure T S N) :
    @IsNijenhuisOp R (LinearMap.BilinLie (oOpBracket T)) _ (oOpLieRing h.1) (oOpLieAlgebra h.1)
      ((LinearMap.toBilinLie (oOpBracket T)).toLinearMap ∘ₗ S ∘ₗ
        (LinearMap.ofBilinLie (oOpBracket T)).toLinearMap) := by
  let S' : Module.End R (LinearMap.BilinLie (oOpBracket T)) :=
    (LinearMap.toBilinLie (oOpBracket T)).toLinearMap ∘ₗ S ∘ₗ
      (LinearMap.ofBilinLie (oOpBracket T)).toLinearMap
  change @IsNijenhuisOp R (LinearMap.BilinLie (oOpBracket T)) _ (oOpLieRing h.1)
    (oOpLieAlgebra h.1) S'
  rw [@isNijenhuisOp_iff R (LinearMap.BilinLie (oOpBracket T)) _ (oOpLieRing h.1)
    (oOpLieAlgebra h.1)]
  intro u v
  ext
  have htor := LinearMap.congr_fun
    (LinearMap.congr_fun h.nijenhuisTorsion_oOpBracket_eq_zero u.val) v.val
  simp only [LinearMap.nijenhuisTorsion_apply, LinearMap.zero_apply] at htor
  have hS' : ∀ w : LinearMap.BilinLie (oOpBracket T), (S' w).val = S w.val := fun _ ↦ rfl
  simp only [@LinearMap.BilinLie.lie_val, @LinearMap.BilinLie.add_val,
    @LinearMap.BilinLie.sub_val, hS', map_sub, map_add]
  apply sub_eq_zero.mp
  calc oOpBracket T (S u.val) (S v.val) -
        (S (oOpBracket T (S u.val) v.val) + S (oOpBracket T u.val (S v.val)) -
          S (S (oOpBracket T u.val v.val)))
      = oOpBracket T (S u.val) (S v.val) - S (oOpBracket T (S u.val) v.val) -
          S (oOpBracket T u.val (S v.val)) + S (S (oOpBracket T u.val v.val)) := by abel
    _ = 0 := htor

end KNStructures

section DualNijOOpMap

variable {R L V : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup V] [Module R V]

/-- Helper bundling the linear map $V \to (L, [\cdot, \cdot]_N)$ from `DualNijModule N S`. -/
def dualNijOOpMap (T : V →ₗ[R] L) (N : Module.End R L) (S : Module.End R V) :
    DualNijModule N S →ₗ[R] LinearMap.BilinLie (deformedBracket N) :=
  (LinearMap.toBilinLie (deformedBracket N)).toLinearMap ∘ₗ T ∘ₗ
    (DualNijModule.equiv R N S).toLinearMap

/-- Pointwise evaluation of `dualNijOOpMap`. -/
@[simp, grind =]
theorem dualNijOOpMap_val (T : V →ₗ[R] L) (N : Module.End R L) (S : Module.End R V)
    (u : DualNijModule N S) : (dualNijOOpMap T N S u).val = T u.toMod := rfl

end DualNijOOpMap

section KNStructuresDeformed

variable {R L V : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup V] [Module R V] [LieRingModule L V] [LieModule R L V]

/-- In any KN-structure $(T, S, N)$, $T$ is an $\mathcal{O}$-operator on the deformed Lie algebra
$(L, [\cdot, \cdot]_N)$ with respect to the deformed representation `(DualNijModule N S)`. -/
theorem IsKNStructure.isKupershmidtOOperator_deformed {T : V →ₗ[R] L} {S : Module.End R V}
    {N : Module.End R L} (h : IsKNStructure T S N) :
    @LieModule.IsKupershmidtOOperator R (LinearMap.BilinLie (deformedBracket N))
      (DualNijModule N S) _ h.2.1.isNijenhuisOp.deformedLieRing _ _ _
      h.2.1.dualNijLieRingModule (dualNijOOpMap T N S) := by
  rw [@LieModule.isKupershmidtOOperator_iff R (LinearMap.BilinLie (deformedBracket N))
    (DualNijModule N S) _ h.2.1.isNijenhuisOp.deformedLieRing _ _ _ h.2.1.dualNijLieRingModule]
  intro u v
  ext
  change deformedBracket N (T u.toMod) (T v.toMod) =
    T (dualNijAction N S (T u.toMod) v.toMod - dualNijAction N S (T v.toMod) u.toMod)
  have hTS : ∀ w : V, N (T w) = T (S w) := fun w ↦ LinearMap.congr_fun h.2.2.1 w
  have hT := LieModule.isKupershmidtOOperator_iff.mp h.1
  have hTuSv := hT u.toMod (S v.toMod)
  have hTSuv := hT (S u.toMod) v.toMod
  have hNTuv : N ⁅T u.toMod, T v.toMod⁆ =
      T (S ⁅T u.toMod, v.toMod⁆ - S ⁅T v.toMod, u.toMod⁆) := by
    rw [hT u.toMod v.toMod, ← LinearMap.comp_apply (g := T), h.2.2.1]
    simp only [LinearMap.comp_apply, map_sub]
  have hSbr : S ⁅T u.toMod, v.toMod⁆ - S ⁅T v.toMod, u.toMod⁆ =
      ⁅T u.toMod, S v.toMod⁆ - ⁅T v.toMod, S u.toMod⁆ := by
    simpa only [oOpBracket_apply, map_sub] using h.apply_oOpBracket u.toMod v.toMod
  rw [deformedBracket_apply, hTS u.toMod, hTS v.toMod, hTuSv, hTSuv, hNTuv, hSbr,
    ← map_add, ← map_sub]
  congr 1
  simp only [dualNijAction_apply, hTS]
  apply sub_eq_zero.mp
  calc (⁅T (S u.toMod), v.toMod⁆ - ⁅T v.toMod, S u.toMod⁆ +
          (⁅T u.toMod, S v.toMod⁆ - ⁅T (S v.toMod), u.toMod⁆) -
          (⁅T u.toMod, S v.toMod⁆ - ⁅T v.toMod, S u.toMod⁆)) -
        (⁅T (S u.toMod), v.toMod⁆ + S ⁅T u.toMod, v.toMod⁆ - ⁅T u.toMod, S v.toMod⁆ -
          (⁅T (S v.toMod), u.toMod⁆ + S ⁅T v.toMod, u.toMod⁆ - ⁅T v.toMod, S u.toMod⁆))
      = (⁅T u.toMod, S v.toMod⁆ - ⁅T v.toMod, S u.toMod⁆) -
          (S ⁅T u.toMod, v.toMod⁆ - S ⁅T v.toMod, u.toMod⁆) := by abel
    _ = 0 := by rw [hSbr, sub_self]

/-- Fact-keyed version of the deformed $\mathcal{O}$-operator theorem for a KN-structure. -/
theorem IsKNStructure.isKupershmidtOOperator_deformed_fact {T : V →ₗ[R] L} {S : Module.End R V}
    {N : Module.End R L} (h : IsKNStructure T S N)
    [Fact (IsNijenhuisOp N)] [Fact (IsDualNijenhuisPair N S)] :
    LieModule.IsKupershmidtOOperator (dualNijOOpMap T N S) := by
  rw [LieModule.isKupershmidtOOperator_iff]
  intro u v
  have h0 := h.isKupershmidtOOperator_deformed
  rw [@LieModule.isKupershmidtOOperator_iff R (LinearMap.BilinLie (deformedBracket N))
    (DualNijModule N S) _ h.2.1.isNijenhuisOp.deformedLieRing _ _ _ h.2.1.dualNijLieRingModule]
    at h0
  exact LinearMap.BilinLie.ext (congrArg LinearMap.BilinLie.val (h0 u v))

/-- In any KN-structure $(T, S, N)$, $N \circ T$ is an $\mathcal{O}$-operator on $L$ with respect
to $V$. -/
theorem IsKNStructure.isKupershmidtOOperator_comp {T : V →ₗ[R] L} {S : Module.End R V}
    {N : Module.End R L} (h : IsKNStructure T S N) :
    LieModule.IsKupershmidtOOperator (N ∘ₗ T) := by
  rw [LieModule.isKupershmidtOOperator_iff]
  intro u v
  have hdef := h.isKupershmidtOOperator_deformed
  rw [@LieModule.isKupershmidtOOperator_iff R (LinearMap.BilinLie (deformedBracket N))
    (DualNijModule N S) _ h.2.1.isNijenhuisOp.deformedLieRing _ _ _ h.2.1.dualNijLieRingModule]
    at hdef
  have hval := congrArg (fun z : LinearMap.BilinLie (deformedBracket N) ↦ N z.val)
    (hdef ⟨u⟩ ⟨v⟩)
  change N (deformedBracket N (T u) (T v)) =
    N (T (dualNijAction N S (T u) v - dualNijAction N S (T v) u)) at hval
  have hNmap : N (deformedBracket N (T u) (T v)) = ⁅N (T u), N (T v)⁆ :=
    h.2.1.1.map_deformedBracket (T u) (T v)
  have hrhs : dualNijAction N S (T u) v - dualNijAction N S (T v) u =
      oOpBracket (N ∘ₗ T) u v :=
    LinearMap.congr_fun (LinearMap.congr_fun h.dualNijOOpBracket_eq u) v
  rw [hNmap, hrhs, oOpBracket_apply] at hval
  simpa only [LinearMap.comp_apply] using hval

/-- The deformed bracket `deformedOOpBracket T S` of a KN-structure is a Lie bracket. -/
theorem IsKNStructure.isLieBracket_deformedOOpBracket {T : V →ₗ[R] L} {S : Module.End R V}
    {N : Module.End R L} (h : IsKNStructure T S N) :
    LinearMap.IsLieBracket (deformedOOpBracket T S) := by
  rw [h.deformedOOpBracket_eq]
  exact isLieBracket_oOpBracket h.isKupershmidtOOperator_comp

/-- The deformed representation bracket `dualNijOOpBracket T N S` of a KN-structure is a Lie
bracket. -/
theorem IsKNStructure.isLieBracket_dualNijOOpBracket {T : V →ₗ[R] L} {S : Module.End R V}
    {N : Module.End R L} (h : IsKNStructure T S N) :
    LinearMap.IsLieBracket (dualNijOOpBracket T N S) := by
  rw [h.dualNijOOpBracket_eq]
  exact isLieBracket_oOpBracket h.isKupershmidtOOperator_comp

/-- For any KN-structure $(T, S, N)$ and any $a, b \in R$, $k, l \in \mathbb{N}$, the triple
$(T, a \cdot S^k + b \cdot S^l, a \cdot N^k + b \cdot N^l)$ is again a KN-structure. -/
theorem IsKNStructure.pow_linearCombo {T : V →ₗ[R] L} {S : Module.End R V} {N : Module.End R L}
    (h : IsKNStructure T S N) (a b : R) (k l : ℕ) :
    IsKNStructure T (a • S ^ k + b • S ^ l) (a • N ^ k + b • N ^ l) := by
  have hpow : ∀ (m : ℕ) (w : V), (N ^ m) (T w) = T ((S ^ m) w) := fun m w ↦ by
    induction m generalizing w with
    | zero => rfl
    | succ m ih =>
      have hTS : N (T w) = T (S w) := LinearMap.congr_fun h.2.2.1 w
      calc (N ^ (m + 1)) (T w) = (N ^ m) (N (T w)) := by
            rw [pow_succ, Module.End.mul_eq_comp, LinearMap.comp_apply]
        _ = (N ^ m) (T (S w)) := by rw [hTS]
        _ = T ((S ^ m) (S w)) := ih (S w)
        _ = T ((S ^ (m + 1)) w) := by
            rw [pow_succ, Module.End.mul_eq_comp, LinearMap.comp_apply]
  refine isKNStructure_of_apply_oOpBracket h.1 (h.2.1.pow_linearCombo a b k l) ?_ fun u v ↦ ?_
  · ext w
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,
      hpow k w, hpow l w]
  · have hk := h.apply_oOpBracket_pow k u v
    have hl := h.apply_oOpBracket_pow l u v
    simp only [LinearMap.add_apply, LinearMap.smul_apply, hk, hl, smul_sub, lie_add, lie_smul]
    abel

/-- Scaling both $S$ and $N$ by a scalar $c \in R$ preserves KN-structures. -/
theorem IsKNStructure.smul_nij (c : R) {T : V →ₗ[R] L} {S : Module.End R V} {N : Module.End R L}
    (h : IsKNStructure T S N) : IsKNStructure T (c • S) (c • N) := by
  simpa only [pow_one, zero_smul, add_zero] using h.pow_linearCombo c 0 1 0

/-- In a KN-structure $(T, S, N)$, $((N^k) \circ T, S, N)$ is a KN-structure for all
$k \in \mathbb{N}$. -/
theorem IsKNStructure.isKNStructure_pow {T : V →ₗ[R] L} {S : Module.End R V} {N : Module.End R L}
    (h : IsKNStructure T S N) (k : ℕ) : IsKNStructure ((N ^ k) ∘ₗ T) S N := by
  induction k with
  | zero => simpa only [pow_zero, Module.End.one_eq_id, LinearMap.id_comp] using h
  | succ k ih =>
    have hpow : (N ^ (k + 1)) ∘ₗ T = N ∘ₗ ((N ^ k) ∘ₗ T) := by
      rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_assoc]
    rw [hpow]
    refine isKNStructure_of_apply_oOpBracket ih.isKupershmidtOOperator_comp h.2.1 ?_ fun u v ↦ ?_
    · rw [LinearMap.comp_assoc, ih.2.2.1, ← LinearMap.comp_assoc]
    · have happly := apply_deformedOOpBracket_eq ih u v
      rw [ih.deformedOOpBracket_eq] at happly
      have hTS : ∀ w : V, ((N ^ k) ∘ₗ T) (S w) = (N ∘ₗ ((N ^ k) ∘ₗ T)) w := fun w ↦
        (LinearMap.congr_fun ih.2.2.1 w).symm
      rw [happly, oOpBracket_apply, hTS u, hTS v]

/-- In a KN-structure $(T, S, N)$, every $(N^k) \circ T$ ($k \in \mathbb{N}$) is an
$\mathcal{O}$-operator. -/
theorem IsKNStructure.isKupershmidtOOperator_pow {T : V →ₗ[R] L} {S : Module.End R V}
    {N : Module.End R L} (h : IsKNStructure T S N) (k : ℕ) :
    LieModule.IsKupershmidtOOperator ((N ^ k) ∘ₗ T) :=
  (h.isKNStructure_pow k).1

end KNStructuresDeformed

/-! ### 3. Compatible $\mathcal{O}$-Operators and Hyper-RDO Reductions -/

section CompatibleDefs

variable {R L V : Type*} [CommRing R] [LieRing L] [Module R L]
  [AddCommGroup V] [Module R V] [LieRingModule L V]

/-- Two Kupershmidt $\mathcal{O}$-operators $T_1, T_2 : V \to L$ are *compatible* if
$k_1 T_1 + k_2 T_2$ is an $\mathcal{O}$-operator for all positive integers
$k_1, k_2 \in \mathbb{Z}_+$. -/
def AreCompatibleOOperators (T₁ T₂ : V →ₗ[R] L) : Prop :=
  LieModule.IsKupershmidtOOperator T₁ ∧ LieModule.IsKupershmidtOOperator T₂ ∧
    ∀ k₁ k₂ : ℕ, 0 < k₁ → 0 < k₂ → LieModule.IsKupershmidtOOperator (k₁ • T₁ + k₂ • T₂)

/-- Definitional unfolding of `AreCompatibleOOperators`. -/
theorem areCompatibleOOperators_def (T₁ T₂ : V →ₗ[R] L) :
    AreCompatibleOOperators T₁ T₂ =
      (LieModule.IsKupershmidtOOperator T₁ ∧ LieModule.IsKupershmidtOOperator T₂ ∧
        ∀ k₁ k₂ : ℕ, 0 < k₁ → 0 < k₂ → LieModule.IsKupershmidtOOperator (k₁ • T₁ + k₂ • T₂)) :=
  rfl

/-- Pointwise characterization of `AreCompatibleOOperators`. -/
@[simp, grind =]
theorem areCompatibleOOperators_iff {T₁ T₂ : V →ₗ[R] L} :
    AreCompatibleOOperators T₁ T₂ ↔
      LieModule.IsKupershmidtOOperator T₁ ∧ LieModule.IsKupershmidtOOperator T₂ ∧
        ∀ k₁ k₂ : ℕ, 0 < k₁ → 0 < k₂ → LieModule.IsKupershmidtOOperator (k₁ • T₁ + k₂ • T₂) :=
  Iff.rfl

private lemma cross_eq_of_add {T₁ T₂ : V →ₗ[R] L}
    (h₁ : LieModule.IsKupershmidtOOperator T₁) (h₂ : LieModule.IsKupershmidtOOperator T₂)
    (hadd : LieModule.IsKupershmidtOOperator (T₁ + T₂)) (u v : V) :
    ⁅T₁ u, T₂ v⁆ + ⁅T₂ u, T₁ v⁆ =
      T₁ (⁅T₂ u, v⁆ - ⁅T₂ v, u⁆) + T₂ (⁅T₁ u, v⁆ - ⁅T₁ v, u⁆) := by
  have h1 := LieModule.isKupershmidtOOperator_iff.mp h₁ u v
  have h2 := LieModule.isKupershmidtOOperator_iff.mp h₂ u v
  have hsum := LieModule.isKupershmidtOOperator_iff.mp hadd u v
  simp only [LinearMap.add_apply, add_lie, lie_add, map_sub, map_add] at h1 h2 hsum
  simp only [map_sub]
  apply sub_eq_zero.mp
  calc (⁅T₁ u, T₂ v⁆ + ⁅T₂ u, T₁ v⁆) -
        (T₁ ⁅T₂ u, v⁆ - T₁ ⁅T₂ v, u⁆ + (T₂ ⁅T₁ u, v⁆ - T₂ ⁅T₁ v, u⁆))
      = (⁅T₁ u, T₁ v⁆ + ⁅T₂ u, T₁ v⁆ + (⁅T₁ u, T₂ v⁆ + ⁅T₂ u, T₂ v⁆) -
          (T₁ ⁅T₁ u, v⁆ + T₁ ⁅T₂ u, v⁆ + (T₂ ⁅T₁ u, v⁆ + T₂ ⁅T₂ u, v⁆) -
            (T₁ ⁅T₁ v, u⁆ + T₁ ⁅T₂ v, u⁆ + (T₂ ⁅T₁ v, u⁆ + T₂ ⁅T₂ v, u⁆)))) -
          ((⁅T₁ u, T₁ v⁆ - (T₁ ⁅T₁ u, v⁆ - T₁ ⁅T₁ v, u⁆)) +
            (⁅T₂ u, T₂ v⁆ - (T₂ ⁅T₂ u, v⁆ - T₂ ⁅T₂ v, u⁆))) := by abel
    _ = 0 := by rw [hsum, h1, h2]; abel

/-- Cross-term identity $[T_1 u, T_2 v] + [T_2 u, T_1 v] =
T_1(\rho(T_2 u)v - \rho(T_2 v)u) + T_2(\rho(T_1 u)v - \rho(T_1 v)u)$ for compatible
$\mathcal{O}$-operators $T_1, T_2$. -/
theorem AreCompatibleOOperators.cross_eq {T₁ T₂ : V →ₗ[R] L}
    (h : AreCompatibleOOperators T₁ T₂) (u v : V) :
    ⁅T₁ u, T₂ v⁆ + ⁅T₂ u, T₁ v⁆ =
      T₁ (⁅T₂ u, v⁆ - ⁅T₂ v, u⁆) + T₂ (⁅T₁ u, v⁆ - ⁅T₁ v, u⁆) :=
  cross_eq_of_add h.1 h.2.1 (by simpa only [one_nsmul] using h.2.2 1 1 Nat.one_pos Nat.one_pos) u v

/-- Compatibility of $\mathcal{O}$-operators is symmetric. -/
theorem AreCompatibleOOperators.symm {T₁ T₂ : V →ₗ[R] L} (h : AreCompatibleOOperators T₁ T₂) :
    AreCompatibleOOperators T₂ T₁ :=
  ⟨h.2.1, h.1, fun k₁ k₂ hk₁ hk₂ ↦ add_comm (k₂ • T₁) (k₁ • T₂) ▸ h.2.2 k₂ k₁ hk₂ hk₁⟩

end CompatibleDefs

section CompatibleProps

variable {R L V : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup V] [Module R V] [LieRingModule L V] [LieModule R L V]

private lemma isKupershmidtOOperator_smul_add_of_cross {T₁ T₂ : V →ₗ[R] L}
    (h₁ : LieModule.IsKupershmidtOOperator T₁) (h₂ : LieModule.IsKupershmidtOOperator T₂)
    (hcross : ∀ u v : V, ⁅T₁ u, T₂ v⁆ + ⁅T₂ u, T₁ v⁆ =
      T₁ (⁅T₂ u, v⁆ - ⁅T₂ v, u⁆) + T₂ (⁅T₁ u, v⁆ - ⁅T₁ v, u⁆))
    (a b : R) : LieModule.IsKupershmidtOOperator (a • T₁ + b • T₂) := by
  rw [LieModule.isKupershmidtOOperator_iff]
  intro u v
  have h1 := LieModule.isKupershmidtOOperator_iff.mp h₁ u v
  have h2 := LieModule.isKupershmidtOOperator_iff.mp h₂ u v
  have hc := hcross u v
  have haa : a • (a • ⁅T₁ u, T₁ v⁆) =
      a • (a • (T₁ ⁅T₁ u, v⁆ - T₁ ⁅T₁ v, u⁆)) := by
    rw [← map_sub, h1]
  have hbb : b • (b • ⁅T₂ u, T₂ v⁆) =
      b • (b • (T₂ ⁅T₂ u, v⁆ - T₂ ⁅T₂ v, u⁆)) := by
    rw [← map_sub, h2]
  have hab : a • (b • (⁅T₁ u, T₂ v⁆ + ⁅T₂ u, T₁ v⁆)) =
      a • (b • ((T₁ ⁅T₂ u, v⁆ - T₁ ⁅T₂ v, u⁆) + (T₂ ⁅T₁ u, v⁆ - T₂ ⁅T₁ v, u⁆))) := by
    rw [← map_sub, ← map_sub, hc]
  simp only [smul_add, smul_sub] at haa hbb hab
  simp only [LinearMap.add_apply, LinearMap.smul_apply, add_lie, lie_add, smul_lie, lie_smul,
    map_sub, map_add, map_smul, smul_add, smul_comm b a]
  calc a • a • ⁅T₁ u, T₁ v⁆ + a • b • ⁅T₂ u, T₁ v⁆ +
        (a • b • ⁅T₁ u, T₂ v⁆ + b • b • ⁅T₂ u, T₂ v⁆)
      = a • a • ⁅T₁ u, T₁ v⁆ + (a • b • ⁅T₁ u, T₂ v⁆ + a • b • ⁅T₂ u, T₁ v⁆) +
          b • b • ⁅T₂ u, T₂ v⁆ := by abel
    _ = (a • a • T₁ ⁅T₁ u, v⁆ - a • a • T₁ ⁅T₁ v, u⁆) +
          (a • b • T₁ ⁅T₂ u, v⁆ - a • b • T₁ ⁅T₂ v, u⁆ +
            (a • b • T₂ ⁅T₁ u, v⁆ - a • b • T₂ ⁅T₁ v, u⁆)) +
          (b • b • T₂ ⁅T₂ u, v⁆ - b • b • T₂ ⁅T₂ v, u⁆) := by
        rw [haa, hbb, hab]
    _ = _ := by abel

/-- Two $\mathcal{O}$-operators $T_1, T_2$ are compatible if and only if $T_1$, $T_2$, and
$T_1 + T_2$ are $\mathcal{O}$-operators. -/
theorem areCompatibleOOperators_iff_add {T₁ T₂ : V →ₗ[R] L} :
    AreCompatibleOOperators T₁ T₂ ↔
      LieModule.IsKupershmidtOOperator T₁ ∧ LieModule.IsKupershmidtOOperator T₂ ∧
        LieModule.IsKupershmidtOOperator (T₁ + T₂) := by
  refine ⟨fun h ↦ ⟨h.1, h.2.1, ?_⟩, fun ⟨h₁, h₂, hadd⟩ ↦ ⟨h₁, h₂, fun k₁ k₂ _ _ ↦ ?_⟩⟩
  · simpa only [one_nsmul] using h.2.2 1 1 Nat.one_pos Nat.one_pos
  · have hnat : k₁ • T₁ + k₂ • T₂ = (k₁ : R) • T₁ + (k₂ : R) • T₂ := by
      simp only [Nat.cast_smul_eq_nsmul]
    rw [hnat]
    exact isKupershmidtOOperator_smul_add_of_cross h₁ h₂ (cross_eq_of_add h₁ h₂ hadd) (k₁ : R)
      (k₂ : R)

/-- Any $R$-linear combination $a \cdot T_1 + b \cdot T_2$ of compatible $\mathcal{O}$-operators
is an $\mathcal{O}$-operator. -/
theorem AreCompatibleOOperators.isKupershmidtOOperator_smul_add {T₁ T₂ : V →ₗ[R] L}
    (h : AreCompatibleOOperators T₁ T₂) (a b : R) :
    LieModule.IsKupershmidtOOperator (a • T₁ + b • T₂) :=
  isKupershmidtOOperator_smul_add_of_cross h.1 h.2.1 h.cross_eq a b

/-- Scaling the left $\mathcal{O}$-operator preserves compatibility. -/
theorem AreCompatibleOOperators.smul_left (c : R) {T₁ T₂ : V →ₗ[R] L}
    (h : AreCompatibleOOperators T₁ T₂) : AreCompatibleOOperators (c • T₁) T₂ := by
  rw [areCompatibleOOperators_iff_add]
  exact ⟨h.1.smul c, h.2.1, by simpa only [one_smul] using h.isKupershmidtOOperator_smul_add c 1⟩

/-- Scaling the right $\mathcal{O}$-operator preserves compatibility. -/
theorem AreCompatibleOOperators.smul_right (c : R) {T₁ T₂ : V →ₗ[R] L}
    (h : AreCompatibleOOperators T₁ T₂) : AreCompatibleOOperators T₁ (c • T₂) :=
  (h.symm.smul_left c).symm

/-- Every $\mathcal{O}$-operator is compatible with itself. -/
theorem AreCompatibleOOperators.refl {T : V →ₗ[R] L} (hT : LieModule.IsKupershmidtOOperator T) :
    AreCompatibleOOperators T T :=
  ⟨hT, hT, fun k₁ k₂ _ _ ↦ by
    simpa only [← add_nsmul, Nat.cast_smul_eq_nsmul] using hT.smul ((k₁ + k₂ : ℕ) : R)⟩

/-- In a KN-structure $(T, S, N)$, $(N^k) \circ T$ and $(N^l) \circ T$ are compatible
$\mathcal{O}$-operators for all $k, l \in \mathbb{N}$. -/
theorem IsKNStructure.areCompatible_pow {T : V →ₗ[R] L} {S : Module.End R V} {N : Module.End R L}
    (h : IsKNStructure T S N) (k l : ℕ) :
    AreCompatibleOOperators ((N ^ k) ∘ₗ T) ((N ^ l) ∘ₗ T) := by
  refine ⟨h.isKupershmidtOOperator_pow k, h.isKupershmidtOOperator_pow l, fun k₁ k₂ _ _ ↦ ?_⟩
  have ho := (h.pow_linearCombo (k₁ : R) (k₂ : R) k l).isKupershmidtOOperator_comp
  have heq : k₁ • ((N ^ k) ∘ₗ T) + k₂ • ((N ^ l) ∘ₗ T) =
      ((k₁ : R) • N ^ k + (k₂ : R) • N ^ l) ∘ₗ T := by
    ext v
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      Nat.cast_smul_eq_nsmul]
  rwa [heq]

/-- Every KD-structure $(T, d)$ gives rise to a KN-structure $(T, d \circ T, T \circ d)$. -/
theorem IsKDStructure.toKNStructure {T : V →ₗ[R] L} {d : L →ₗ[R] V} (h : IsKDStructure T d) :
    IsKNStructure T (d ∘ₗ T) (T ∘ₗ d) := by
  refine isKNStructure_of_apply_oOpBracket h.1 ⟨h.toDNStructure.2.1, fun x v ↦ ?_⟩
    (LinearMap.comp_assoc T d T) fun u v ↦ ?_
  · have hT := LieModule.isKupershmidtOOperator_iff.mp h.1
    have hd : ∀ a b : L, d ⁅a, b⁆ = ⁅a, d b⁆ - ⁅b, d a⁆ := isRelativeDiffOp_iff.mp h.2.1
    have hcomp : ∀ a b : L, d (T (d ⁅a, b⁆)) = ⁅a, d (T (d b))⁆ - ⁅b, d (T (d a))⁆ :=
      fun a b ↦ by simpa only [LinearMap.comp_apply] using isRelativeDiffOp_iff.mp h.2.2 a b
    have he1 : d (T ⁅T v, d x⁆) - d (T ⁅T (d x), v⁆) =
        ⁅T v, d (T (d x))⁆ - ⁅T (d x), d (T v)⁆ := by
      have h0 := congrArg d (hT v (d x))
      rw [map_sub, map_sub] at h0
      rw [← h0, hd (T v) (T (d x))]
    have he2 : d (T ⁅x, d (T v)⁆) - d (T ⁅T v, d x⁆) =
        ⁅x, d (T (d (T v)))⁆ - ⁅T v, d (T (d x))⁆ := by
      have h0 := hcomp x (T v)
      rw [hd x (T v), map_sub, map_sub] at h0
      exact h0
    simp only [LinearMap.comp_apply]
    apply sub_eq_zero.mp
    calc ⁅T (d x), d (T v)⁆ - (d (T ⁅T (d x), v⁆) + ⁅x, d (T (d (T v)))⁆ - d (T ⁅x, d (T v)⁆))
        = (d (T ⁅x, d (T v)⁆) - d (T ⁅T v, d x⁆) -
            (⁅x, d (T (d (T v)))⁆ - ⁅T v, d (T (d x))⁆)) +
            (d (T ⁅T v, d x⁆) - d (T ⁅T (d x), v⁆) -
              (⁅T v, d (T (d x))⁆ - ⁅T (d x), d (T v)⁆)) := by abel
      _ = 0 := by rw [he2, sub_self, he1, sub_self, add_zero]
  · have hT := LieModule.isKupershmidtOOperator_iff.mp h.1 u v
    have hd := isRelativeDiffOp_iff.mp h.2.1 (T u) (T v)
    simp only [oOpBracket_apply, LinearMap.comp_apply]
    rw [← hT, hd]

/-- Every $\varepsilon$-hyper relative differential operator induces KN-structures $(T_i, S_k, N_k)$
for all $i \neq k \in \mathbb{Z}_3$. -/
theorem IsHyperRDO.isKNStructure_of_ne {ε : ZMod 3 → R} {d : ZMod 3 → L ≃ₗ[R] V}
    (h : IsHyperRDO ε d) {i k : ZMod 3} (hik : i ≠ k) :
    IsKNStructure (d i).symm.toLinearMap (dualNijOp d k) (nijOp d k) := by
  rcases zmod3_ne_cases_compat hik with rfl | rfl
  · have hkd := h.isKDStructure_of_ne (zmod3_sub_one_ne_self_compat i).symm
    have hkn := hkd.toKNStructure
    have hS : (d (i - 1)).toLinearMap ∘ₗ (d i).symm.toLinearMap = dualNijOp d (i + 1) := by
      rw [dualNijOp_def, zmod3_add_one_add_one_compat, zmod3_add_sub_one_compat]
    have hN : (d i).symm.toLinearMap ∘ₗ (d (i - 1)).toLinearMap = nijOp d (i + 1) := by
      rw [nijOp_def, zmod3_add_sub_one_compat, zmod3_add_one_add_one_compat]
    rwa [hS, hN] at hkn
  · have hkd := h.isKDStructure_of_ne (zmod3_add_one_ne_self_compat i).symm
    have hkn := hkd.toKNStructure
    have hne1 : i ≠ i + 1 := (zmod3_add_one_ne_self_compat i).symm
    have hne2 : i ≠ i - 1 := (zmod3_sub_one_ne_self_compat i).symm
    have hc_eq : (d (i + 1)).toLinearMap ∘ₗ (d i).symm.toLinearMap =
        ε (i - 1) • dualNijOp d (i - 1) := by
      have h' := h.comp_inv_eq (i + 1) i
      rw [zmod3_add_one_add_one_compat] at h'
      simp only [hne1, hne2, ↓reduceIte] at h'
      exact h'
    have hi_eq : (d i).symm.toLinearMap ∘ₗ (d (i + 1)).toLinearMap =
        ε (i - 1) • nijOp d (i - 1) := by
      have h' := h.inv_comp_eq i (i + 1)
      rw [zmod3_add_one_add_one_compat] at h'
      simp only [hne1, hne2, ↓reduceIte] at h'
      exact h'
    rw [hc_eq, hi_eq] at hkn
    have hsc := hkn.smul_nij (ε (i - 1))
    rw [smul_smul, smul_smul, h.eps_mul_self (i - 1), one_smul, one_smul] at hsc
    exact hsc

/-- For every $\varepsilon$-hyper relative differential operator and all $i \neq k$,
$N_k \circ T_i$ and $T_i$ are compatible $\mathcal{O}$-operators. -/
theorem IsHyperRDO.areCompatible_comp_of_ne {ε : ZMod 3 → R} {d : ZMod 3 → L ≃ₗ[R] V}
    (h : IsHyperRDO ε d) {i k : ZMod 3} (hik : i ≠ k) :
    AreCompatibleOOperators (nijOp d k ∘ₗ (d i).symm.toLinearMap) (d i).symm.toLinearMap := by
  have hkn : IsKNStructure (d i).symm.toLinearMap (dualNijOp d k) (nijOp d k) :=
    h.isKNStructure_of_ne hik
  simpa only [pow_one, pow_zero, Module.End.one_eq_id, LinearMap.id_comp] using
    hkn.areCompatible_pow 1 0

/-- For every $\varepsilon$-hyper relative differential operator, $T_i$ and $T_j$ are compatible
$\mathcal{O}$-operators for all $i, j \in \mathbb{Z}_3$. -/
theorem IsHyperRDO.areCompatible_inv {ε : ZMod 3 → R} {d : ZMod 3 → L ≃ₗ[R] V}
    (h : IsHyperRDO ε d) (i j : ZMod 3) :
    AreCompatibleOOperators (d i).symm.toLinearMap (d j).symm.toLinearMap := by
  by_cases hij : i = j
  · subst hij; exact AreCompatibleOOperators.refl (h.isKupershmidtOOperator i)
  · rcases zmod3_ne_cases_compat hij with rfl | rfl
    · have hc := h.areCompatible_comp_of_ne (zmod3_sub_one_ne_self_compat i).symm
      rw [(inv_comp_dualNijOp_sub_one d i).2] at hc
      exact hc.symm
    · have hc := h.areCompatible_comp_of_ne (zmod3_add_one_ne_self_compat i).symm
      rw [(h.inv_comp_dualNijOp_add_one i).2] at hc
      have hc' := hc.smul_left (ε (i + 1))
      rw [smul_smul, h.eps_mul_self (i + 1), one_smul] at hc'
      exact hc'.symm

end CompatibleProps

end Papers.arxiv_2604_18927
